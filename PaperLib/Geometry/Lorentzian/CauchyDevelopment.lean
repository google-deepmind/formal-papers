module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.CauchyHorizon

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Future, Past, and Total Cauchy Developments in Lorentzian Geometry

This module develops the intrinsic causal theory of piecewise-smooth future, past, and total Cauchy
developments (domains of dependence) on time-oriented smooth manifolds under standard Lean axioms,
relates them to the canonical locally Lipschitz domains of dependence in
`PaperLib.Geometry.Lorentzian.CauchyHorizon`, and establishes exact benchmarks and a strict
separation witness on two-dimensional Minkowski space:

* **Future, past, and total Cauchy developments**: `Lorentzian.futureCauchyDevelopment`,
  `Lorentzian.pastCauchyDevelopment`, and `Lorentzian.cauchyDevelopment`, defined via intersection
  with all inextendible future-pointing causal curves
  (`TauCeti.Manifold.IsInextendibleFutureCausalCurve`), together with comparison inclusions
  (`futureCauchyDev_subset_futureCauchyDevelopment`,
  `pastCauchyDev_subset_pastCauchyDevelopment`, `cauchyDev_subset_cauchyDevelopment`) from the
  canonical locally Lipschitz domains of dependence (`Manifold.futureCauchyDev`,
  `Manifold.pastCauchyDev`, `Manifold.cauchyDev`).
* **Single-curve characterization and closure properties**: origin-parameter characterizations
  (`mem_futureCauchyDevelopment_iff_zero`, `mem_pastCauchyDevelopment_iff_zero`), equivalence of
  membership in $D(B) = D^+(B) \cup D^-(B)$ with meeting every inextendible future-pointing causal
  curve at some parameter (`mem_cauchyDevelopment_iff_exists`), extensivity (`B ⊆ D^±(B)`),
  monotonicity, idempotence (`D^+(D^+(B)) = D^+(B)`, `D^-(D^-(B)) = D^-(B)`, `D(D(B)) = D(B)`),
  vanishing on `∅`, and global predictability `D(S) = univ` and `D^+(S) ∩ D^-(S) = S` for any
  Cauchy surface `S`.
* **Two-dimensional Minkowski benchmarks (`minkowskiMetric2`, `minkowskiTimeOrientation2`)**:
  unified locally Lipschitz and piecewise-smooth evaluations showing coincidence of the Lipschitz
  and piecewise-smooth Cauchy developments on constant-time slices `univ ×ˢ {t₀}`, spatial
  intervals `[-R, R] ×ˢ {0}` (the closed causal diamond `{p : ℝ × ℝ | |p.1| + |p.2| ≤ R}`), and
  timelike worldline segments `{x₀} ×ˢ [a, b]`, together with a strict-inclusion witness
  `exists_futureCauchyDev_ssubset_futureCauchyDevelopment_minkowski2` demonstrating that
  `Manifold.futureCauchyDev` can be strictly smaller than `Lorentzian.futureCauchyDevelopment` on
  general subsets of `ℝ × ℝ`.

## Main declarations

* `Lorentzian.futureCauchyDevelopment`, `Lorentzian.pastCauchyDevelopment`,
  `Lorentzian.cauchyDevelopment`
* `Lorentzian.futureCauchyDev_subset_futureCauchyDevelopment`,
  `Lorentzian.pastCauchyDev_subset_pastCauchyDevelopment`,
  `Lorentzian.cauchyDev_subset_cauchyDevelopment`
* `Lorentzian.mem_futureCauchyDevelopment_iff`, `Lorentzian.mem_pastCauchyDevelopment_iff`,
  `Lorentzian.mem_cauchyDevelopment_iff`, `Lorentzian.mem_cauchyDevelopment_iff_exists`
* `Lorentzian.subset_futureCauchyDevelopment`, `Lorentzian.subset_pastCauchyDevelopment`,
  `Lorentzian.subset_cauchyDevelopment`
* `Lorentzian.futureCauchyDevelopment_mono`, `Lorentzian.pastCauchyDevelopment_mono`,
  `Lorentzian.cauchyDevelopment_mono`
* `Lorentzian.futureCauchyDevelopment_idem`, `Lorentzian.pastCauchyDevelopment_idem`,
  `Lorentzian.cauchyDevelopment_idem`
* `Lorentzian.cauchyDevelopment_eq_univ_of_isCauchySurface`,
  `Lorentzian.futureCauchyDevelopment_inter_pastCauchyDevelopment_of_isCauchySurface`
* `Lorentzian.futureCauchyDevelopment_empty_of_exists_inextendible`,
  `Lorentzian.pastCauchyDevelopment_empty_of_exists_inextendible`,
  `Lorentzian.cauchyDevelopment_empty_of_exists_inextendible`
* `Lorentzian.isLipCauchySurface_minkowski2_timeSlice`,
  `Lorentzian.isCauchySurface_minkowski2_timeSlice`,
  `Lorentzian.futureCauchyDev_minkowski2_timeSlice`,
  `Lorentzian.pastCauchyDev_minkowski2_timeSlice`,
  `Lorentzian.futureCauchyDevelopment_minkowski2_timeSlice`,
  `Lorentzian.pastCauchyDevelopment_minkowski2_timeSlice`
* `Lorentzian.futureCauchyDev_minkowski2_spatialIcc`,
  `Lorentzian.pastCauchyDev_minkowski2_spatialIcc`,
  `Lorentzian.cauchyDev_minkowski2_spatialIcc`,
  `Lorentzian.futureCauchyDevelopment_minkowski2_spatialIcc`,
  `Lorentzian.pastCauchyDevelopment_minkowski2_spatialIcc`,
  `Lorentzian.cauchyDevelopment_minkowski2_spatialIcc`,
  `Lorentzian.mem_cauchyDevelopment_minkowski2_spatialIcc_iff`,
  `Lorentzian.notMem_cauchyDevelopment_minkowski2_spatialIcc_of_lt`
* `Lorentzian.cauchyDev_minkowski2_timelikeIcc`,
  `Lorentzian.cauchyDevelopment_minkowski2_timelikeIcc`
* `Lorentzian.exists_futureCauchyDev_ssubset_futureCauchyDevelopment_minkowski2`

## References

* Patrick Fischer, Claudio F. Paganini, *Causal Fermion Systems: Spacetime as the web of
  correlations of a many-body quantum system*, arXiv:2504.19272 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Lorentzian

open Filter MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-! ### 1. Future, Past, and Total Cauchy Developments -/

/-- The **future Cauchy development** (future domain of dependence) $D^+(B)$ of `B : Set X` with
respect to `τ`: points `p : X` such that every inextendible future-pointing causal curve `γ`
passing through `p` at parameter `t₀` meets `B` at some parameter `t ≤ t₀`. -/
def futureCauchyDevelopment (τ : TimeOrientation g) (B : Set X) : Set X :=
  {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
    ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t ≤ t₀ ∧ γ t ∈ B}

/-- The **past Cauchy development** (past domain of dependence) $D^-(B)$ of `B : Set X` with
respect to `τ`: points `p : X` such that every inextendible future-pointing causal curve `γ`
passing through `p` at parameter `t₀` meets `B` at some parameter `t` with `t₀ ≤ t`. -/
def pastCauchyDevelopment (τ : TimeOrientation g) (B : Set X) : Set X :=
  {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
    ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t₀ ≤ t ∧ γ t ∈ B}

/-- The **total Cauchy development** (domain of dependence) $D(B) = D^+(B) \cup D^-(B)$ of
`B : Set X` with respect to `τ`. -/
def cauchyDevelopment (τ : TimeOrientation g) (B : Set X) : Set X :=
  futureCauchyDevelopment τ B ∪ pastCauchyDevelopment τ B

theorem futureCauchyDevelopment_def (τ : TimeOrientation g) (B : Set X) :
    futureCauchyDevelopment τ B = {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t ≤ t₀ ∧ γ t ∈ B} := by rfl

theorem pastCauchyDevelopment_def (τ : TimeOrientation g) (B : Set X) :
    pastCauchyDevelopment τ B = {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t₀ ≤ t ∧ γ t ∈ B} := by rfl

theorem cauchyDevelopment_def (τ : TimeOrientation g) (B : Set X) :
    cauchyDevelopment τ B = futureCauchyDevelopment τ B ∪ pastCauchyDevelopment τ B := by rfl

theorem mem_futureCauchyDevelopment_iff (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ futureCauchyDevelopment τ B ↔ ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t ≤ t₀ ∧ γ t ∈ B := by rfl

theorem mem_pastCauchyDevelopment_iff (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ pastCauchyDevelopment τ B ↔ ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t₀ ≤ t ∧ γ t ∈ B := by rfl

@[simp, grind =]
theorem mem_cauchyDevelopment_iff (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ cauchyDevelopment τ B ↔
      p ∈ futureCauchyDevelopment τ B ∨ p ∈ pastCauchyDevelopment τ B := by rfl

/-- The future Cauchy development is contained in the total Cauchy development. -/
theorem futureCauchyDevelopment_subset_cauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    futureCauchyDevelopment τ B ⊆ cauchyDevelopment τ B := by exact subset_union_left

/-- The past Cauchy development is contained in the total Cauchy development. -/
theorem pastCauchyDevelopment_subset_cauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    pastCauchyDevelopment τ B ⊆ cauchyDevelopment τ B := by exact subset_union_right

/-- **Comparison with canonical locally Lipschitz future domain of dependence.**
`Manifold.futureCauchyDev τ B` is contained in `futureCauchyDevelopment τ B`. -/
theorem futureCauchyDev_subset_futureCauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    Manifold.futureCauchyDev τ B ⊆ futureCauchyDevelopment τ B :=
  Manifold.futureCauchyDev_subset_piecewiseSmooth τ B

/-- **Comparison with canonical locally Lipschitz past domain of dependence.**
`Manifold.pastCauchyDev τ B` is contained in `pastCauchyDevelopment τ B`. -/
theorem pastCauchyDev_subset_pastCauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    Manifold.pastCauchyDev τ B ⊆ pastCauchyDevelopment τ B :=
  Manifold.pastCauchyDev_subset_piecewiseSmooth τ B

/-- **Comparison with canonical locally Lipschitz total domain of dependence.**
`Manifold.cauchyDev τ B` is contained in `cauchyDevelopment τ B`. -/
theorem cauchyDev_subset_cauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    Manifold.cauchyDev τ B ⊆ cauchyDevelopment τ B := by
  rw [Manifold.cauchyDev_def, cauchyDevelopment_def]
  exact union_subset_union (futureCauchyDev_subset_futureCauchyDevelopment τ B)
    (pastCauchyDev_subset_pastCauchyDevelopment τ B)

/-! ### 2. Reparametrization, Curve Gluing, and Single-Curve Characterization -/

private theorem isInextendibleFutureCausalCurve_comp_add_const {τ : TimeOrientation g}
    {γ : ℝ → X} (hγ : IsInextendibleFutureCausalCurve τ γ) (c : ℝ) :
    IsInextendibleFutureCausalCurve τ (fun t ↦ γ (t + c)) := by
  rw [isInextendibleFutureCausalCurve_iff] at hγ ⊢
  refine ⟨fun a b hab ↦ ?_, fun ⟨q, hq⟩ ↦ hγ.2.1 ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ hγ.2.2 ⟨q, ?_⟩⟩
  · have h := (hγ.1 (a + c) (b + c) (by linarith)).comp_add_const (c := c)
    rwa [add_sub_cancel_right, add_sub_cancel_right] at h
  · exact (hq.comp (tendsto_atTop_add_const_right atTop (-c) tendsto_id)).congr fun _ ↦ by
      dsimp; ring_nf
  · exact (hq.comp (tendsto_atBot_add_const_right atBot (-c) tendsto_id)).congr fun _ ↦ by
      dsimp; ring_nf

private theorem isInextendibleFutureCausalCurve_piecewise {τ : TimeOrientation g}
    {γ₁ γ₂ : ℝ → X} {t₀ s₀ : ℝ}
    (hγ₁ : IsInextendibleFutureCausalCurve τ γ₁) (hγ₂ : IsInextendibleFutureCausalCurve τ γ₂)
    (hjoin : γ₁ t₀ = γ₂ s₀) :
    IsInextendibleFutureCausalCurve τ (fun t ↦ if t ≤ t₀ then γ₁ t else γ₂ (t + (s₀ - t₀))) := by
  classical
  set δ : ℝ → X := fun t ↦ if t ≤ t₀ then γ₁ t else γ₂ (t + (s₀ - t₀))
  set γ₂' : ℝ → X := fun t ↦ γ₂ (t + (s₀ - t₀))
  have hγ₂' := isInextendibleFutureCausalCurve_comp_add_const hγ₂ (s₀ - t₀)
  rw [isInextendibleFutureCausalCurve_iff] at hγ₁ hγ₂' ⊢
  have hleft : ∀ {a b : ℝ}, b ≤ t₀ → EqOn δ γ₁ (Icc a b) := fun hb t ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ (hnot (ht.2.trans hb)).elim
  have hright : ∀ {a b : ℝ}, t₀ ≤ a → EqOn δ γ₂' (Icc a b) := fun ha t ht ↦
    (ha.trans ht.1).eq_or_lt.elim
      (fun heq ↦ by
        subst heq; simp only [δ, le_rfl, ↓reduceIte, γ₂', add_sub_cancel]; exact hjoin)
      fun hlt ↦ ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hlt hle).elim
  refine ⟨fun a b hab ↦ ?_, fun ⟨q, hq⟩ ↦ hγ₂'.2.1 ⟨q, hq.congr' ?_⟩,
    fun ⟨q, hq⟩ ↦ hγ₁.2.2 ⟨q, hq.congr' ?_⟩⟩
  · rcases le_or_gt b t₀ with hbt | htb
    · exact (hγ₁.1 a b hab).congr (hleft hbt)
    rcases le_or_gt t₀ a with hat | hta
    · exact (hγ₂'.1 a b hab).congr (hright hat)
    · exact ((hγ₁.1 a t₀ hta).congr (hleft le_rfl)).trans
        ((hγ₂'.1 t₀ b htb).congr (hright le_rfl))
  · filter_upwards [Filter.eventually_gt_atTop t₀] with t ht
    exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr ht hle).elim
  · filter_upwards [Filter.eventually_le_atBot t₀] with t ht
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim

/-- Origin-parameter characterization of `futureCauchyDevelopment`: it suffices to check
inextendible future-pointing causal curves passing through `p` at parameter `0`. -/
theorem mem_futureCauchyDevelopment_iff_zero (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ futureCauchyDevelopment τ B ↔
      ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → γ 0 = p → ∃ t ≤ 0, γ t ∈ B := by
  refine ⟨fun hp γ hγ h0 ↦ hp γ hγ 0 h0, fun hp γ hγ t₀ ht₀ ↦ ?_⟩
  obtain ⟨s, hs0, hsB⟩ := hp (fun s ↦ γ (s + t₀))
    (isInextendibleFutureCausalCurve_comp_add_const hγ t₀) (by simpa only [zero_add] using ht₀)
  exact ⟨s + t₀, by linarith, hsB⟩

/-- Origin-parameter characterization of `pastCauchyDevelopment`: it suffices to check
inextendible future-pointing causal curves passing through `p` at parameter `0`. -/
theorem mem_pastCauchyDevelopment_iff_zero (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ pastCauchyDevelopment τ B ↔
      ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → γ 0 = p → ∃ t ≥ 0, γ t ∈ B := by
  refine ⟨fun hp γ hγ h0 ↦ hp γ hγ 0 h0, fun hp γ hγ t₀ ht₀ ↦ ?_⟩
  obtain ⟨s, hs0, hsB⟩ := hp (fun s ↦ γ (s + t₀))
    (isInextendibleFutureCausalCurve_comp_add_const hγ t₀) (by simpa only [zero_add] using ht₀)
  exact ⟨s + t₀, by linarith, hsB⟩

/-- **Single-curve characterization of the total Cauchy development.** A point `p` belongs to
`cauchyDevelopment τ B` if and only if every inextendible future-pointing causal curve through `p`
meets `B` at some parameter value. -/
theorem mem_cauchyDevelopment_iff_exists (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ cauchyDevelopment τ B ↔ ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, γ t ∈ B := by
  constructor
  · rintro (hp | hp) γ hγ t₀ ht₀ <;> obtain ⟨t, -, htB⟩ := hp γ hγ t₀ ht₀ <;> exact ⟨t, htB⟩
  · intro hall
    classical
    by_contra hnot
    rw [mem_cauchyDevelopment_iff, not_or, mem_futureCauchyDevelopment_iff,
      mem_pastCauchyDevelopment_iff] at hnot
    rcases hnot with ⟨hnot_fut, hnot_past⟩
    push Not at hnot_fut hnot_past
    obtain ⟨γ₁, hγ₁, t₀, ht₀, hmiss₁⟩ := hnot_fut
    obtain ⟨γ₂, hγ₂, s₀, hs₀, hmiss₂⟩ := hnot_past
    let δ : ℝ → X := fun t ↦ if t ≤ t₀ then γ₁ t else γ₂ (t + (s₀ - t₀))
    have hδ := isInextendibleFutureCausalCurve_piecewise hγ₁ hγ₂ (ht₀.trans hs₀.symm)
    obtain ⟨t, htB⟩ := hall δ hδ t₀ (by simp [δ, ht₀])
    by_cases hle : t ≤ t₀
    · simp only [δ, hle, ↓reduceIte] at htB; exact hmiss₁ t hle htB
    · simp only [δ, hle, ↓reduceIte] at htB; exact hmiss₂ (t + (s₀ - t₀)) (by linarith) htB

/-! ### 3. Extensivity, Monotonicity, Idempotence, Empty Set, and Cauchy Surfaces -/

/-- Every subset `B` is contained in `futureCauchyDevelopment τ B`. -/
theorem subset_futureCauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    B ⊆ futureCauchyDevelopment τ B := by
  intro _ hp _ _ t₀ ht₀; exact ⟨t₀, le_rfl, ht₀ ▸ hp⟩

/-- Every subset `B` is contained in `pastCauchyDevelopment τ B`. -/
theorem subset_pastCauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    B ⊆ pastCauchyDevelopment τ B := by
  intro _ hp _ _ t₀ ht₀; exact ⟨t₀, le_rfl, ht₀ ▸ hp⟩

/-- Every subset `B` is contained in `cauchyDevelopment τ B`. -/
theorem subset_cauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    B ⊆ cauchyDevelopment τ B :=
  (subset_futureCauchyDevelopment τ B).trans
    (futureCauchyDevelopment_subset_cauchyDevelopment τ B)

@[simp]
theorem futureCauchyDevelopment_univ (τ : TimeOrientation g) :
    futureCauchyDevelopment τ univ = univ :=
  eq_univ_of_univ_subset (subset_futureCauchyDevelopment τ univ)

@[simp]
theorem pastCauchyDevelopment_univ (τ : TimeOrientation g) :
    pastCauchyDevelopment τ univ = univ :=
  eq_univ_of_univ_subset (subset_pastCauchyDevelopment τ univ)

@[simp]
theorem cauchyDevelopment_univ (τ : TimeOrientation g) : cauchyDevelopment τ univ = univ :=
  eq_univ_of_univ_subset (subset_cauchyDevelopment τ univ)

/-- Monotonicity of `futureCauchyDevelopment` with respect to set inclusion. -/
theorem futureCauchyDevelopment_mono {τ : TimeOrientation g} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    futureCauchyDevelopment τ B₁ ⊆ futureCauchyDevelopment τ B₂ := by
  intro _ hp γ hγ t₀ ht₀; obtain ⟨t, hle, htB⟩ := hp γ hγ t₀ ht₀; exact ⟨t, hle, h htB⟩

/-- Monotonicity of `pastCauchyDevelopment` with respect to set inclusion. -/
theorem pastCauchyDevelopment_mono {τ : TimeOrientation g} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    pastCauchyDevelopment τ B₁ ⊆ pastCauchyDevelopment τ B₂ := by
  intro _ hp γ hγ t₀ ht₀; obtain ⟨t, hle, htB⟩ := hp γ hγ t₀ ht₀; exact ⟨t, hle, h htB⟩

/-- Monotonicity of `cauchyDevelopment` with respect to set inclusion. -/
theorem cauchyDevelopment_mono {τ : TimeOrientation g} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    cauchyDevelopment τ B₁ ⊆ cauchyDevelopment τ B₂ := by
  rw [cauchyDevelopment_def, cauchyDevelopment_def]
  exact union_subset_union (futureCauchyDevelopment_mono h) (pastCauchyDevelopment_mono h)

/-- Idempotence of the future Cauchy development: $D^+(D^+(B)) = D^+(B)$. -/
@[simp]
theorem futureCauchyDevelopment_idem (τ : TimeOrientation g) (B : Set X) :
    futureCauchyDevelopment τ (futureCauchyDevelopment τ B) = futureCauchyDevelopment τ B := by
  refine Subset.antisymm (fun _ hp γ hγ t₀ ht₀ ↦ ?_)
    (futureCauchyDevelopment_mono (subset_futureCauchyDevelopment τ B))
  obtain ⟨t₁, ht₁₀, ht₁⟩ := hp γ hγ t₀ ht₀
  obtain ⟨t₂, ht₂₁, ht₂B⟩ := ht₁ γ hγ t₁ rfl
  exact ⟨t₂, ht₂₁.trans ht₁₀, ht₂B⟩

/-- Idempotence of the past Cauchy development: $D^-(D^-(B)) = D^-(B)$. -/
@[simp]
theorem pastCauchyDevelopment_idem (τ : TimeOrientation g) (B : Set X) :
    pastCauchyDevelopment τ (pastCauchyDevelopment τ B) = pastCauchyDevelopment τ B := by
  refine Subset.antisymm (fun _ hp γ hγ t₀ ht₀ ↦ ?_)
    (pastCauchyDevelopment_mono (subset_pastCauchyDevelopment τ B))
  obtain ⟨t₁, ht₀₁, ht₁⟩ := hp γ hγ t₀ ht₀
  obtain ⟨t₂, ht₁₂, ht₂B⟩ := ht₁ γ hγ t₁ rfl
  exact ⟨t₂, ht₀₁.trans ht₁₂, ht₂B⟩

/-- Idempotence of the total Cauchy development: $D(D(B)) = D(B)$. -/
@[simp]
theorem cauchyDevelopment_idem (τ : TimeOrientation g) (B : Set X) :
    cauchyDevelopment τ (cauchyDevelopment τ B) = cauchyDevelopment τ B := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (cauchyDevelopment_mono (subset_cauchyDevelopment τ B))
  rw [mem_cauchyDevelopment_iff_exists] at hp ⊢
  intro γ hγ t₀ ht₀; obtain ⟨t₁, ht₁⟩ := hp γ hγ t₀ ht₀
  exact (mem_cauchyDevelopment_iff_exists τ B (γ t₁)).mp ht₁ γ hγ t₁ rfl

/-- If through every point of `X` there passes an inextendible future-pointing causal curve, then
`futureCauchyDevelopment τ ∅ = ∅`. -/
theorem futureCauchyDevelopment_empty_of_exists_inextendible {τ : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    futureCauchyDevelopment τ ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p; obtain ⟨_, -, ht⟩ := hp γ hγ t₀ rfl; exact ht

/-- If through every point of `X` there passes an inextendible future-pointing causal curve, then
`pastCauchyDevelopment τ ∅ = ∅`. -/
theorem pastCauchyDevelopment_empty_of_exists_inextendible {τ : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    pastCauchyDevelopment τ ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p; obtain ⟨_, -, ht⟩ := hp γ hγ t₀ rfl; exact ht

/-- If through every point of `X` there passes an inextendible future-pointing causal curve, then
`cauchyDevelopment τ ∅ = ∅`. -/
theorem cauchyDevelopment_empty_of_exists_inextendible {τ : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    cauchyDevelopment τ ∅ = ∅ := by
  rw [cauchyDevelopment_def, futureCauchyDevelopment_empty_of_exists_inextendible hex,
    pastCauchyDevelopment_empty_of_exists_inextendible hex, union_self]

/-- **Total Cauchy development of a Cauchy surface.** If `S` is a Cauchy surface with respect to
`τ`, then `cauchyDevelopment τ S = univ`. -/
theorem cauchyDevelopment_eq_univ_of_isCauchySurface {τ : TimeOrientation g}
    {S : Set X} (hS : IsCauchySurface τ S) : cauchyDevelopment τ S = univ := by
  rw [isCauchySurface_iff] at hS
  exact eq_univ_iff_forall.mpr fun p ↦
    (mem_cauchyDevelopment_iff_exists τ S p).mpr fun γ hγ _ _ ↦ (hS γ hγ).exists

/-- For a Cauchy surface `S` in a spacetime where every point lies on an inextendible
future-pointing causal curve, $D^+(S) \cap D^-(S) = S$. -/
theorem futureCauchyDevelopment_inter_pastCauchyDevelopment_of_isCauchySurface
    {τ : TimeOrientation g} {S : Set X} (hS : IsCauchySurface τ S)
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    futureCauchyDevelopment τ S ∩ pastCauchyDevelopment τ S = S := by
  rw [isCauchySurface_iff] at hS
  refine Subset.antisymm (fun p ⟨hfut, hpast⟩ ↦ ?_)
    (subset_inter (subset_futureCauchyDevelopment τ S) (subset_pastCauchyDevelopment τ S))
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p
  obtain ⟨t₁, ht₁₀, ht₁S⟩ := hfut γ hγ t₀ rfl
  obtain ⟨t₂, ht₀₂, ht₂S⟩ := hpast γ hγ t₀ rfl
  obtain ⟨_, -, huniq⟩ := hS γ hγ
  have heq : t₁ = t₂ := (huniq t₁ ht₁S).trans (huniq t₂ ht₂S).symm
  exact (le_antisymm ht₁₀ (heq ▸ ht₀₂)) ▸ ht₁S

end General

/-! ### 4. Concrete Two-Dimensional Minkowski Benchmarks and Strict Separation -/

section Minkowski2

private theorem minkowski2_lip_clm_integral_eq {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hloc : IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) γ (Icc a b)) (L : ℝ × ℝ →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (L ∘ γ) a b ∧
      ∫ t in a..b, deriv (L ∘ γ) t = L (γ b) - L (γ a) := by
  obtain ⟨K, hK⟩ := hloc.lipschitzOnWith_comp (hf := L.contDiff.contMDiff.of_le le_top)
  rw [← uIcc_of_le hab.le] at hK
  exact ⟨hK.absolutelyContinuousOnInterval, hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub⟩

private theorem minkowski2_lip_time_lt_and_abs_fst_sub_le {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn minkowskiTimeOrientation2 γ a b) :
    (γ a).2 < (γ b).2 ∧ |(γ b).1 - (γ a).1| ≤ (γ b).2 - (γ a).2 := by
  rw [isLipFutureCausalCurveOn_iff] at hγ
  rcases hγ with ⟨hab, hloc, hvel⟩
  have hpt : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      DifferentiableAt ℝ γ t ∧ 0 < (deriv γ t).2 ∧ |(deriv γ t).1| ≤ (deriv γ t).2 := by
    filter_upwards [hvel] with t ⟨hmd, hfc⟩
    rw [mdifferentiableAt_iff_differentiableAt] at hmd
    rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, curveVelocity_eq_deriv] at hfc
    exact ⟨hmd, by linarith [hfc.2], abs_le.mpr ⟨by nlinarith [hfc.1], by nlinarith [hfc.1]⟩⟩
  have hclm_le : ∀ L : ℝ × ℝ →L[ℝ] ℝ,
      (∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ γ t → 0 ≤ L (deriv γ t)) →
      L (γ a) ≤ L (γ b) := fun L hnn ↦ by
    obtain ⟨_, hint⟩ := minkowski2_lip_clm_integral_eq hab hloc L
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc a b)), 0 ≤ deriv (L ∘ γ) t := by
      filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hpt,
        ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hnn] with t ⟨hd, _, _⟩ hL
      rw [(L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]
      exact hL hd
    have hnonneg : 0 ≤ ∫ t in a..b, deriv (L ∘ γ) t := by
      rw [intervalIntegral.integral_of_le hab.le]
      exact integral_nonneg_of_ae hae
    linarith
  have hstrict : (γ a).2 < (γ b).2 := by
    let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    obtain ⟨hAC, hint⟩ := minkowski2_lip_clm_integral_eq hab hloc L₂
    have hae_pos : ∀ᵐ t ∂(volume.restrict (Ioc a b)), 0 < deriv (L₂ ∘ γ) t := by
      filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hpt] with t
        ⟨hd, hpos, _⟩
      rw [(L₂.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]
      exact hpos
    have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (uIoc a b)] deriv (L₂ ∘ γ) := by
      rw [uIoc_of_le hab.le]
      exact hae_pos.mono fun _ h ↦ h.le
    have hmeas : 0 < volume (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b) := by
      have hsub : Ioc a b \ (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b) ⊆
          {t | ¬ (t ∈ Ioc a b → 0 < deriv (L₂ ∘ γ) t)} := fun t ht h ↦
        ht.2 ⟨ne_of_gt (h ht.1), ht.1⟩
      have hzero : volume (Ioc a b \ (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b)) = 0 :=
        measure_mono_null hsub ((ae_restrict_iff' measurableSet_Ioc).mp hae_pos)
      have hle : volume (Ioc a b) ≤ volume (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b) := by
        calc volume (Ioc a b)
            ≤ volume ((Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b) ∪
                (Ioc a b \ (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b))) :=
              measure_mono (fun t ht ↦ by
                by_cases h : t ∈ Function.support (deriv (L₂ ∘ γ))
                · exact Or.inl ⟨h, ht⟩
                · exact Or.inr ⟨ht, fun hc ↦ h hc.1⟩)
          _ ≤ volume (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b) +
                volume (Ioc a b \ (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b)) :=
              measure_union_le _ _
          _ = volume (Function.support (deriv (L₂ ∘ γ)) ∩ Ioc a b) := by
              rw [hzero, add_zero]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le (by rwa [← Real.volume_Ioc])
    have hpos_int : 0 < ∫ t in a..b, deriv (L₂ ∘ γ) t :=
      (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hae_nn
        hAC.intervalIntegrable_deriv).mpr ⟨hab, hmeas⟩
    change (γ a).2 < (γ b).2
    have : L₂ (γ a) < L₂ (γ b) := by linarith
    exact this
  have hplus := hclm_le (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) <| by
    filter_upwards [hpt] with t ⟨_, _, habs⟩ _
    change 0 ≤ (deriv γ t).2 + (deriv γ t).1; linarith [(abs_le.mp habs).1]
  have hminus := hclm_le (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) <| by
    filter_upwards [hpt] with t ⟨_, _, habs⟩ _
    change 0 ≤ (deriv γ t).2 - (deriv γ t).1; linarith [(abs_le.mp habs).2]
  change (γ a).2 + (γ a).1 ≤ (γ b).2 + (γ b).1 at hplus
  change (γ a).2 - (γ a).1 ≤ (γ b).2 - (γ b).1 at hminus
  exact ⟨hstrict, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem minkowski2_lip_past_time_lt_and_abs_fst_sub_le {η : ℝ → ℝ × ℝ} {a b : ℝ}
    (hη : IsLipPastCausalCurveOn minkowskiTimeOrientation2 η a b) :
    (η b).2 < (η a).2 ∧ |(η a).1 - (η b).1| ≤ (η a).2 - (η b).2 := by
  simpa only [add_sub_cancel_left, add_sub_cancel_right] using
    minkowski2_lip_time_lt_and_abs_fst_sub_le hη.reverse

private theorem isInextendibleFutureCausalCurve_minkowski2_line (p : ℝ × ℝ) {v₁ : ℝ}
    (hv₁ : |v₁| ≤ 1) :
    IsInextendibleFutureCausalCurve minkowskiTimeOrientation2
      (fun s ↦ (p.1 + v₁ * s, p.2 + s)) := by
  rw [isInextendibleFutureCausalCurve_iff]
  set γ : ℝ → ℝ × ℝ := fun s ↦ (p.1 + v₁ * s, p.2 + s)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
      (contDiff_const.add contDiff_id)).contMDiff
  refine ⟨fun a b hab ↦ .of_contMDiffOn hab hsm.contMDiffOn fun s hs ↦ ?_, ?_, ?_⟩
  · let L : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (v₁, (1 : ℝ))
    have hγL : γ = (fun _ : ℝ ↦ p) + ⇑L := by ext r <;> simp [γ, L, mul_comm]
    have h0 := ((hasDerivAt_const s p).add (L.hasDerivAt (x := s))).hasDerivWithinAt
      (s := Icc a b)
    have hderiv : derivWithin γ (Icc a b) s = (v₁, 1) := by
      rw [hγL, h0.derivWithin (uniqueDiffOn_Icc hab s hs)]; simp [L]
    rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hderiv]
    exact ⟨by nlinarith [abs_le.mp hv₁], by norm_num⟩
  · rintro ⟨q, hq⟩
    have hq2 : Tendsto (fun s : ℝ ↦ p.2 + s) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq2.eventually (Iio_mem_nhds (lt_add_one q.2)))
    linarith [hN (max N (q.2 + 1 - p.2)) (le_max_left _ _), le_max_right N (q.2 + 1 - p.2)]
  · rintro ⟨q, hq⟩
    have hq2 : Tendsto (fun s : ℝ ↦ p.2 + s) atBot (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    obtain ⟨N, hN⟩ := Filter.eventually_atBot.mp
      (hq2.eventually (Ioi_mem_nhds (sub_lt_self q.2 zero_lt_one)))
    linarith [hN (min N (q.2 - 1 - p.2)) (min_le_left _ _), min_le_right N (q.2 - 1 - p.2)]

/-- Through every point `p : ℝ × ℝ` of `2`-dimensional Minkowski space passes an inextendible
future-pointing causal curve. -/
theorem exists_inextendibleFutureCausalCurve_minkowski2 (p : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, IsInextendibleFutureCausalCurve minkowskiTimeOrientation2 γ ∧ p ∈ range γ :=
  ⟨fun s ↦ (p.1 + 0 * s, p.2 + s),
    isInextendibleFutureCausalCurve_minkowski2_line p (by norm_num), 0, by simp⟩

private theorem minkowski2_lip_future_unbounded {p : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : Manifold.IsFutureInextendibleLipCausalFrom minkowskiTimeOrientation2 p γ) :
    ∀ M : ℝ, ∃ s ≥ 0, M < (γ s).2 := by
  intro M
  by_contra hle; push Not at hle
  let u : ℝ → ℝ := fun s ↦ if 0 ≤ s then (γ s).2 + (γ s).1 else (γ 0).2 + (γ 0).1
  let v : ℝ → ℝ := fun s ↦ if 0 ≤ s then (γ s).2 - (γ s).1 else (γ 0).2 - (γ 0).1
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (γ a).2 + (γ a).1 ≤ (γ b).2 + (γ b).1 ∧ (γ a).2 - (γ a).1 ≤ (γ b).2 - (γ b).1 := by
    intro a b ha hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have h := (abs_le.mp (minkowski2_lip_time_lt_and_abs_fst_sub_le
        (hγ.isLipFutureCausalCurveOn ha hlt)).2)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hu_mono : Monotone u := fun a b hab ↦ by
    dsimp only [u]; split_ifs with ha hb hb
    · exact (hstep ha hab).1
    · linarith
    · exact (hstep le_rfl hb).1
    · exact le_rfl
  have hv_mono : Monotone v := fun a b hab ↦ by
    dsimp only [v]; split_ifs with ha hb hb
    · exact (hstep ha hab).2
    · linarith
    · exact (hstep le_rfl hb).2
    · exact le_rfl
  have hu_bdd : BddAbove (range u) := ⟨max (u 0) (2 * M - v 0), by
    rintro _ ⟨s, rfl⟩
    by_cases hs : 0 ≤ s
    · have hv0 : v 0 ≤ v s := hv_mono hs
      have hsum : u s + v s ≤ 2 * M := by simp only [u, v, hs, ↓reduceIte]; linarith [hle s hs]
      exact (by linarith : u s ≤ 2 * M - v 0).trans (le_max_right _ _)
    · exact (hu_mono (le_of_not_ge hs)).trans (le_max_left _ _)⟩
  have hv_bdd : BddAbove (range v) := ⟨max (v 0) (2 * M - u 0), by
    rintro _ ⟨s, rfl⟩
    by_cases hs : 0 ≤ s
    · have hu0 : u 0 ≤ u s := hu_mono hs
      have hsum : u s + v s ≤ 2 * M := by simp only [u, v, hs, ↓reduceIte]; linarith [hle s hs]
      exact (by linarith : v s ≤ 2 * M - u 0).trans (le_max_right _ _)
    · exact (hv_mono (le_of_not_ge hs)).trans (le_max_left _ _)⟩
  have hu_lim := tendsto_atTop_ciSup hu_mono hu_bdd
  have hv_lim := tendsto_atTop_ciSup hv_mono hv_bdd
  refine hγ.not_tendsto ⟨(((⨆ s, u s) - ⨆ s, v s) / 2, ((⨆ s, u s) + ⨆ s, v s) / 2), ?_⟩
  refine (((hu_lim.sub hv_lim).div_const 2).prodMk_nhds
    ((hu_lim.add hv_lim).div_const 2)).congr' (eventually_atTop.mpr ⟨0, fun s hs ↦ ?_⟩)
  ext <;> simp only [u, v, hs, ↓reduceIte] <;> ring

private theorem minkowski2_lip_past_unbounded {p : ℝ × ℝ} {η : ℝ → ℝ × ℝ}
    (hη : Manifold.IsPastInextendibleLipCausalFrom minkowskiTimeOrientation2 p η) :
    ∀ m : ℝ, ∃ s ≥ 0, (η s).2 < m := by
  intro m
  by_contra hge; push Not at hge
  let u : ℝ → ℝ := fun s ↦ if 0 ≤ s then -((η s).2 + (η s).1) else -((η 0).2 + (η 0).1)
  let v : ℝ → ℝ := fun s ↦ if 0 ≤ s then -((η s).2 - (η s).1) else -((η 0).2 - (η 0).1)
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      -((η a).2 + (η a).1) ≤ -((η b).2 + (η b).1) ∧
        -((η a).2 - (η a).1) ≤ -((η b).2 - (η b).1) := by
    intro a b ha hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have h := abs_le.mp (minkowski2_lip_past_time_lt_and_abs_fst_sub_le
        (hη.isLipPastCausalCurveOn ha hlt)).2
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hu_mono : Monotone u := fun a b hab ↦ by
    dsimp only [u]; split_ifs with ha hb hb
    · exact (hstep ha hab).1
    · linarith
    · exact (hstep le_rfl hb).1
    · exact le_rfl
  have hv_mono : Monotone v := fun a b hab ↦ by
    dsimp only [v]; split_ifs with ha hb hb
    · exact (hstep ha hab).2
    · linarith
    · exact (hstep le_rfl hb).2
    · exact le_rfl
  have hu_bdd : BddAbove (range u) := ⟨max (u 0) (-(2 * m) - v 0), by
    rintro _ ⟨s, rfl⟩
    by_cases hs : 0 ≤ s
    · have hv0 : v 0 ≤ v s := hv_mono hs
      have hsum : u s + v s ≤ -(2 * m) := by simp only [u, v, hs, ↓reduceIte]; linarith [hge s hs]
      exact (by linarith : u s ≤ -(2 * m) - v 0).trans (le_max_right _ _)
    · exact (hu_mono (le_of_not_ge hs)).trans (le_max_left _ _)⟩
  have hv_bdd : BddAbove (range v) := ⟨max (v 0) (-(2 * m) - u 0), by
    rintro _ ⟨s, rfl⟩
    by_cases hs : 0 ≤ s
    · have hu0 : u 0 ≤ u s := hu_mono hs
      have hsum : u s + v s ≤ -(2 * m) := by simp only [u, v, hs, ↓reduceIte]; linarith [hge s hs]
      exact (by linarith : v s ≤ -(2 * m) - u 0).trans (le_max_right _ _)
    · exact (hv_mono (le_of_not_ge hs)).trans (le_max_left _ _)⟩
  have hu_lim := tendsto_atTop_ciSup hu_mono hu_bdd
  have hv_lim := tendsto_atTop_ciSup hv_mono hv_bdd
  refine hη.not_tendsto ⟨(((⨆ s, v s) - ⨆ s, u s) / 2, -(((⨆ s, u s) + ⨆ s, v s) / 2)), ?_⟩
  refine (((hv_lim.sub hu_lim).div_const 2).prodMk_nhds
    (((hu_lim.add hv_lim).div_const 2).neg)).congr' (eventually_atTop.mpr ⟨0, fun s hs ↦ ?_⟩)
  ext <;> simp only [u, v, hs, ↓reduceIte] <;> ring

/-- Every constant-time slice `univ ×ˢ {t₀}` (`t = t₀`) in `2`-dimensional Minkowski space
`(ℝ × ℝ, dx² - dt², ∂_t)` is a Lipschitz Cauchy surface. -/
theorem isLipCauchySurface_minkowski2_timeSlice (t₀ : ℝ) :
    IsLipCauchySurface minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) := by
  rw [isLipCauchySurface_iff]; intro γ hγ
  have hγ' := (isInextendibleLipFutureCausalCurve_iff _ _).mp hγ
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦
    (hγ'.1 (s - 1) (s + 1) (by linarith)).continuousOn.continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hstrict : StrictMono (fun s ↦ (γ s).2) := fun a b hab ↦
    (minkowski2_lip_time_lt_and_abs_fst_sub_le (hγ'.1 a b hab)).1
  obtain ⟨r₁, _, hr₁⟩ := minkowski2_lip_past_unbounded
    (Manifold.isPastInextendibleLipCausalFrom_sub_of_isInextendibleLip hγ 0) t₀
  obtain ⟨r₂, _, hr₂⟩ := minkowski2_lip_future_unbounded
    (Manifold.isFutureInextendibleLipCausalFrom_add_of_isInextendibleLip hγ 0) t₀
  simp only [zero_sub, zero_add] at hr₁ hr₂
  have hle : -r₁ ≤ r₂ := le_of_lt (hstrict.lt_iff_lt.mp (hr₁.trans hr₂))
  obtain ⟨s, -, hs_eq⟩ := intermediate_value_Icc hle hcont.snd.continuousOn ⟨hr₁.le, hr₂.le⟩
  exact ⟨s, ⟨trivial, hs_eq⟩, fun s' hs' ↦ hstrict.injective (hs'.2.trans hs_eq.symm)⟩

/-- Every constant-time slice `univ ×ˢ {t₀}` (`t = t₀`) in `2`-dimensional Minkowski space
`(ℝ × ℝ, dx² - dt², ∂_t)` is a Cauchy surface. -/
theorem isCauchySurface_minkowski2_timeSlice (t₀ : ℝ) :
    IsCauchySurface minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) :=
  (isLipCauchySurface_minkowski2_timeSlice t₀).isCauchySurface

private theorem futureCauchyDev_minkowski2_timeSlice_superset (t₀ : ℝ) :
    {p : ℝ × ℝ | t₀ ≤ p.2} ⊆
      Manifold.futureCauchyDev minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) := by
  intro p hp
  rw [Manifold.mem_futureCauchyDev_iff]
  intro η hη
  obtain ⟨s₁, hs₁_nn, hs₁_lt⟩ := minkowski2_lip_past_unbounded hη t₀
  have hcont : ContinuousOn (fun s ↦ (η s).2) (Icc 0 s₁) :=
    continuous_snd.comp_continuousOn (hη.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hs₁_nn hcont
    ⟨hs₁_lt.le, hη.zero_eq.symm ▸ hp⟩
  exact ⟨s, hs_mem.1, trivial, hs_eq⟩

private theorem futureCauchyDevelopment_minkowski2_timeSlice_subset (t₀ : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) ⊆
      {p : ℝ × ℝ | t₀ ≤ p.2} := by
  intro p hp
  have hline := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 0) (by norm_num)
  obtain ⟨s, hs0, -, hs_eq⟩ := hp _ hline 0 (by simp)
  simp only [mem_singleton_iff] at hs_eq; exact show t₀ ≤ p.2 by linarith

/-- The canonical locally Lipschitz future domain of dependence of `univ ×ˢ {t₀}` in
`2`-dimensional Minkowski space is `{p : ℝ × ℝ | t₀ ≤ p.2}`. -/
theorem futureCauchyDev_minkowski2_timeSlice (t₀ : ℝ) :
    Manifold.futureCauchyDev minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) =
      {p : ℝ × ℝ | t₀ ≤ p.2} :=
  Subset.antisymm
    ((futureCauchyDev_subset_futureCauchyDevelopment _ _).trans
      (futureCauchyDevelopment_minkowski2_timeSlice_subset t₀))
    (futureCauchyDev_minkowski2_timeSlice_superset t₀)

/-- The future Cauchy development of the constant-time Cauchy surface `univ ×ˢ {t₀}` in
`2`-dimensional Minkowski space is the upper causal half-plane `{p : ℝ × ℝ | t₀ ≤ p.2}`. -/
theorem futureCauchyDevelopment_minkowski2_timeSlice (t₀ : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) =
      {p : ℝ × ℝ | t₀ ≤ p.2} :=
  Subset.antisymm (futureCauchyDevelopment_minkowski2_timeSlice_subset t₀)
    ((futureCauchyDev_minkowski2_timeSlice_superset t₀).trans
      (futureCauchyDev_subset_futureCauchyDevelopment _ _))

private theorem pastCauchyDev_minkowski2_timeSlice_superset (t₀ : ℝ) :
    {p : ℝ × ℝ | p.2 ≤ t₀} ⊆
      Manifold.pastCauchyDev minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) := by
  intro p hp
  rw [Manifold.mem_pastCauchyDev_iff]
  intro γ hγ
  obtain ⟨s₁, hs₁_nn, hs₁_gt⟩ := minkowski2_lip_future_unbounded hγ t₀
  have hcont : ContinuousOn (fun s ↦ (γ s).2) (Icc 0 s₁) :=
    continuous_snd.comp_continuousOn (hγ.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hs₁_nn hcont
    ⟨hγ.zero_eq.symm ▸ hp, hs₁_gt.le⟩
  exact ⟨s, hs_mem.1, trivial, hs_eq⟩

private theorem pastCauchyDevelopment_minkowski2_timeSlice_subset (t₀ : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) ⊆
      {p : ℝ × ℝ | p.2 ≤ t₀} := by
  intro p hp
  have hline := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 0) (by norm_num)
  obtain ⟨s, hs0, -, hs_eq⟩ := hp _ hline 0 (by simp)
  simp only [mem_singleton_iff] at hs_eq; exact show p.2 ≤ t₀ by linarith

/-- The canonical locally Lipschitz past domain of dependence of `univ ×ˢ {t₀}` in
`2`-dimensional Minkowski space is `{p : ℝ × ℝ | p.2 ≤ t₀}`. -/
theorem pastCauchyDev_minkowski2_timeSlice (t₀ : ℝ) :
    Manifold.pastCauchyDev minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) =
      {p : ℝ × ℝ | p.2 ≤ t₀} :=
  Subset.antisymm
    ((pastCauchyDev_subset_pastCauchyDevelopment _ _).trans
      (pastCauchyDevelopment_minkowski2_timeSlice_subset t₀))
    (pastCauchyDev_minkowski2_timeSlice_superset t₀)

/-- The past Cauchy development of the constant-time Cauchy surface `univ ×ˢ {t₀}` in
`2`-dimensional Minkowski space is the lower causal half-plane `{p : ℝ × ℝ | p.2 ≤ t₀}`. -/
theorem pastCauchyDevelopment_minkowski2_timeSlice (t₀ : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) =
      {p : ℝ × ℝ | p.2 ≤ t₀} :=
  Subset.antisymm (pastCauchyDevelopment_minkowski2_timeSlice_subset t₀)
    ((pastCauchyDev_minkowski2_timeSlice_superset t₀).trans
      (pastCauchyDev_subset_pastCauchyDevelopment _ _))

private theorem futureCauchyDev_minkowski2_spatialIcc_superset (R : ℝ) :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R} ⊆
      Manifold.futureCauchyDev minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) := by
  rintro p ⟨hp2, hdiam⟩
  rw [Manifold.mem_futureCauchyDev_iff]
  intro η hη
  have hmeet := (Manifold.mem_futureCauchyDev_iff ..).mp
    (futureCauchyDev_minkowski2_timeSlice_superset 0 hp2) η hη
  obtain ⟨s, hs_nn, -, hs_t⟩ := hmeet
  simp only [mem_singleton_iff] at hs_t
  refine ⟨s, hs_nn, ⟨?_, hs_t⟩⟩
  rcases hs_nn.eq_or_lt with rfl | hlt
  · rw [hη.zero_eq]
    have hp20 : p.2 = 0 := hη.zero_eq ▸ hs_t
    exact abs_le.mp (by linarith)
  · have hlip := (minkowski2_lip_past_time_lt_and_abs_fst_sub_le
      (hη.isLipPastCausalCurveOn le_rfl hlt)).2
    rw [hη.zero_eq, hs_t, sub_zero] at hlip
    exact ⟨by linarith [neg_le_abs p.1, (abs_le.mp hlip).2],
      by linarith [le_abs_self p.1, (abs_le.mp hlip).1]⟩

private theorem futureCauchyDevelopment_minkowski2_spatialIcc_subset (R : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) ⊆
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R} := by
  intro p hp
  have hplus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 1) (by norm_num)
  have hminus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := -1) (by norm_num)
  obtain ⟨s₁, hs₁0, hs₁x, hs₁t⟩ := hp _ hplus 0 (by simp)
  obtain ⟨s₂, -, hs₂x, hs₂t⟩ := hp _ hminus 0 (by simp)
  simp only [mem_singleton_iff, one_mul, neg_one_mul] at hs₁t hs₂t hs₁x hs₂x
  refine ⟨by linarith, ?_⟩
  rcases le_total 0 p.1 with hp1 | hp1
  · rw [abs_of_nonneg hp1]; linarith [hs₂x.2, hs₂t]
  · rw [abs_of_nonpos hp1]; linarith [hs₁x.1, hs₁t]

/-- The canonical locally Lipschitz future domain of dependence of `Icc (-R) R ×ˢ {0}` in
`2`-dimensional Minkowski space is `{p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R}`. -/
theorem futureCauchyDev_minkowski2_spatialIcc (R : ℝ) :
    Manifold.futureCauchyDev minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R} :=
  Subset.antisymm
    ((futureCauchyDev_subset_futureCauchyDevelopment _ _).trans
      (futureCauchyDevelopment_minkowski2_spatialIcc_subset R))
    (futureCauchyDev_minkowski2_spatialIcc_superset R)

/-- **Future Cauchy development of a spatial interval in `2`-dimensional Minkowski space.**
For `Icc (-R) R ×ˢ {0}` on `t = 0` in `(ℝ × ℝ, dx² - dt², ∂_t)`, `futureCauchyDevelopment` is
the future causal triangle `{p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R}`. -/
theorem futureCauchyDevelopment_minkowski2_spatialIcc (R : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R} :=
  Subset.antisymm (futureCauchyDevelopment_minkowski2_spatialIcc_subset R)
    ((futureCauchyDev_minkowski2_spatialIcc_superset R).trans
      (futureCauchyDev_subset_futureCauchyDevelopment _ _))

private theorem pastCauchyDev_minkowski2_spatialIcc_superset (R : ℝ) :
    {p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R} ⊆
      Manifold.pastCauchyDev minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) := by
  rintro p ⟨hp2, hdiam⟩
  rw [Manifold.mem_pastCauchyDev_iff]
  intro γ hγ
  have hmeet := (Manifold.mem_pastCauchyDev_iff ..).mp
    (pastCauchyDev_minkowski2_timeSlice_superset 0 hp2) γ hγ
  obtain ⟨s, hs_nn, -, hs_t⟩ := hmeet
  simp only [mem_singleton_iff] at hs_t
  refine ⟨s, hs_nn, ⟨?_, hs_t⟩⟩
  rcases hs_nn.eq_or_lt with rfl | hlt
  · rw [hγ.zero_eq]
    have hp20 : p.2 = 0 := hγ.zero_eq ▸ hs_t
    exact abs_le.mp (by linarith)
  · have hlip := (minkowski2_lip_time_lt_and_abs_fst_sub_le
      (hγ.isLipFutureCausalCurveOn le_rfl hlt)).2
    rw [hγ.zero_eq, hs_t, zero_sub] at hlip
    exact ⟨by linarith [neg_le_abs p.1, (abs_le.mp hlip).1],
      by linarith [le_abs_self p.1, (abs_le.mp hlip).2]⟩

private theorem pastCauchyDevelopment_minkowski2_spatialIcc_subset (R : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) ⊆
      {p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R} := by
  intro p hp
  have hplus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 1) (by norm_num)
  have hminus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := -1) (by norm_num)
  obtain ⟨s₁, hs₁0, hs₁x, hs₁t⟩ := hp _ hplus 0 (by simp)
  obtain ⟨s₂, -, hs₂x, hs₂t⟩ := hp _ hminus 0 (by simp)
  simp only [mem_singleton_iff, one_mul, neg_one_mul] at hs₁t hs₂t hs₁x hs₂x
  refine ⟨by linarith, ?_⟩
  rcases le_total 0 p.1 with hp1 | hp1
  · rw [abs_of_nonneg hp1]; linarith [hs₁x.2, hs₁t]
  · rw [abs_of_nonpos hp1]; linarith [hs₂x.1, hs₂t]

/-- The canonical locally Lipschitz past domain of dependence of `Icc (-R) R ×ˢ {0}` in
`2`-dimensional Minkowski space is `{p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R}`. -/
theorem pastCauchyDev_minkowski2_spatialIcc (R : ℝ) :
    Manifold.pastCauchyDev minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R} :=
  Subset.antisymm
    ((pastCauchyDev_subset_pastCauchyDevelopment _ _).trans
      (pastCauchyDevelopment_minkowski2_spatialIcc_subset R))
    (pastCauchyDev_minkowski2_spatialIcc_superset R)

/-- **Past Cauchy development of a spatial interval in `2`-dimensional Minkowski space.**
For `Icc (-R) R ×ˢ {0}` on `t = 0` in `(ℝ × ℝ, dx² - dt², ∂_t)`, `pastCauchyDevelopment` is
the past causal triangle `{p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R}`. -/
theorem pastCauchyDevelopment_minkowski2_spatialIcc (R : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R} :=
  Subset.antisymm (pastCauchyDevelopment_minkowski2_spatialIcc_subset R)
    ((pastCauchyDev_minkowski2_spatialIcc_superset R).trans
      (pastCauchyDev_subset_pastCauchyDevelopment _ _))

/-- The canonical locally Lipschitz two-sided domain of dependence of `Icc (-R) R ×ˢ {0}` in
`2`-dimensional Minkowski space is the closed causal diamond `{p : ℝ × ℝ | |p.1| + |p.2| ≤ R}`. -/
theorem cauchyDev_minkowski2_spatialIcc (R : ℝ) :
    Manifold.cauchyDev minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | |p.1| + |p.2| ≤ R} := by
  rw [Manifold.cauchyDev_def, futureCauchyDev_minkowski2_spatialIcc,
    pastCauchyDev_minkowski2_spatialIcc]
  ext p; simp only [mem_union, mem_ofPred_eq]
  rcases le_total 0 p.2 with hp2 | hp2
  · rw [abs_of_nonneg hp2]
    exact ⟨fun h ↦ h.elim And.right fun ⟨_, hle⟩ ↦ by linarith, fun h ↦ Or.inl ⟨hp2, h⟩⟩
  · rw [abs_of_nonpos hp2]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ by linarith) fun ⟨_, hle⟩ ↦ by linarith,
      fun h ↦ Or.inr ⟨hp2, by linarith⟩⟩

/-- **Causal-diamond theorem for `2`-dimensional Minkowski space.**
The total Cauchy development of the spatial interval `Icc (-R) R ×ˢ {0}` on `t = 0` in
`(ℝ × ℝ, dx² - dt², ∂_t)` is the closed causal diamond `{p : ℝ × ℝ | |p.1| + |p.2| ≤ R}`. -/
theorem cauchyDevelopment_minkowski2_spatialIcc (R : ℝ) :
    cauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | |p.1| + |p.2| ≤ R} := by
  rw [cauchyDevelopment_def, futureCauchyDevelopment_minkowski2_spatialIcc,
    pastCauchyDevelopment_minkowski2_spatialIcc, ← futureCauchyDev_minkowski2_spatialIcc,
    ← pastCauchyDev_minkowski2_spatialIcc, ← Manifold.cauchyDev_def,
    cauchyDev_minkowski2_spatialIcc]

/-- Pointwise membership criterion for the total Cauchy development of `Icc (-R) R ×ˢ {0}` in
`2`-dimensional Minkowski space. -/
theorem mem_cauchyDevelopment_minkowski2_spatialIcc_iff (R : ℝ) (p : ℝ × ℝ) :
    p ∈ cauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) ↔
      |p.1| + |p.2| ≤ R := by
  rw [cauchyDevelopment_minkowski2_spatialIcc, mem_ofPred_eq]

/-- Every point outside the closed causal diamond (`R < |p.1| + |p.2|`) lies outside the total
Cauchy development of `Icc (-R) R ×ˢ {0}` in `2`-dimensional Minkowski space. -/
theorem notMem_cauchyDevelopment_minkowski2_spatialIcc_of_lt (R : ℝ) {p : ℝ × ℝ}
    (hp : R < |p.1| + |p.2|) :
    p ∉ cauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) := by
  rw [mem_cauchyDevelopment_minkowski2_spatialIcc_iff]; exact not_le.mpr hp

/-- **Timelike worldline contrast.** For any timelike segment `{x₀} ×ˢ Icc a b` along `x = x₀` in
`2`-dimensional Minkowski space, the total Cauchy development collapses to `{x₀} ×ˢ Icc a b`. -/
theorem cauchyDevelopment_minkowski2_timelikeIcc (x₀ a b : ℝ) :
    cauchyDevelopment minkowskiTimeOrientation2 (({x₀} : Set ℝ) ×ˢ Icc a b) =
      ({x₀} : Set ℝ) ×ˢ Icc a b := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (subset_cauchyDevelopment minkowskiTimeOrientation2 _)
  rw [mem_cauchyDevelopment_iff_exists] at hp
  have hvert := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 0) (by norm_num)
  obtain ⟨_, hpx, -⟩ := hp _ hvert 0 (by simp)
  simp only [zero_mul, add_zero, mem_singleton_iff] at hpx
  have hnull := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 1) (by norm_num)
  obtain ⟨s, hsx, hst⟩ := hp _ hnull 0 (by simp)
  simp only [one_mul, mem_singleton_iff, hpx] at hsx
  have hs0 : s = 0 := by linarith
  rw [hs0, add_zero] at hst; exact ⟨hpx, hst⟩

/-- The canonical locally Lipschitz two-sided domain of dependence of `{x₀} ×ˢ Icc a b` in
`2`-dimensional Minkowski space equals `{x₀} ×ˢ Icc a b`. -/
theorem cauchyDev_minkowski2_timelikeIcc (x₀ a b : ℝ) :
    Manifold.cauchyDev minkowskiTimeOrientation2 (({x₀} : Set ℝ) ×ˢ Icc a b) =
      ({x₀} : Set ℝ) ×ˢ Icc a b :=
  Subset.antisymm ((cauchyDev_subset_cauchyDevelopment _ _).trans_eq
    (cauchyDevelopment_minkowski2_timelikeIcc x₀ a b)) (Manifold.subset_cauchyDev _ _)

/-- The future Cauchy development of `{x₀} ×ˢ Icc a b` in `2`-dimensional Minkowski space equals
`{x₀} ×ˢ Icc a b`. -/
theorem futureCauchyDevelopment_minkowski2_timelikeIcc (x₀ a b : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (({x₀} : Set ℝ) ×ˢ Icc a b) =
      ({x₀} : Set ℝ) ×ˢ Icc a b :=
  Subset.antisymm ((futureCauchyDevelopment_subset_cauchyDevelopment _ _).trans_eq
    (cauchyDevelopment_minkowski2_timelikeIcc x₀ a b)) (subset_futureCauchyDevelopment _ _)

/-- The past Cauchy development of `{x₀} ×ˢ Icc a b` in `2`-dimensional Minkowski space equals
`{x₀} ×ˢ Icc a b`. -/
theorem pastCauchyDevelopment_minkowski2_timelikeIcc (x₀ a b : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (({x₀} : Set ℝ) ×ˢ Icc a b) =
      ({x₀} : Set ℝ) ×ˢ Icc a b :=
  Subset.antisymm ((pastCauchyDevelopment_subset_cauchyDevelopment _ _).trans_eq
    (cauchyDevelopment_minkowski2_timelikeIcc x₀ a b)) (subset_pastCauchyDevelopment _ _)

private noncomputable def oscPhi (s : ℝ) : ℝ :=
  if 0 < s ∧ s ≤ 1 then s ^ 2 * Real.sin (Real.pi / s) else 0

private lemma hasDerivAt_oscPhi_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt oscPhi (2 * s * Real.sin (Real.pi / s) - Real.pi * Real.cos (Real.pi / s)) s := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    convert hasDerivAt_pow 2 s using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi / t) (-Real.pi / s ^ 2) s := by
    have hinv : HasDerivAt (fun t : ℝ ↦ Real.pi * t⁻¹) (Real.pi * -(s ^ 2)⁻¹) s :=
      (hasDerivAt_inv hs0).const_mul Real.pi
    simpa only [div_eq_mul_inv] using
      hinv.congr_deriv (show Real.pi * -(s ^ 2)⁻¹ = -Real.pi * (s ^ 2)⁻¹ by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi / t))
      (Real.cos (Real.pi / s) * (-Real.pi / s ^ 2)) s :=
    (Real.hasDerivAt_sin (Real.pi / s)).comp s h2
  have hprod : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.sin (Real.pi / t))
      (2 * s * Real.sin (Real.pi / s) - Real.pi * Real.cos (Real.pi / s)) s := by
    have hp := h1.mul h3
    convert hp using 1
    field_simp [hs0]
    ring
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  simp only [oscPhi, ht.1, ht.2.le, and_self, ↓reduceIte]

private lemma continuous_oscPhi : Continuous oscPhi := by
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  rcases lt_trichotomy s 0 with hs_lt | rfl | hs_pos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hs_lt] with t ht
    simp only [oscPhi, ht.not_gt, false_and, ↓reduceIte]
  · rw [ContinuousAt, show oscPhi 0 = 0 by simp [oscPhi]]
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa only [zero_pow two_ne_zero] using
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto)
    simp only [oscPhi, Real.norm_eq_abs]
    split_ifs with ht
    · rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_sin_le_one _)
    · simp [sq_nonneg t]
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · exact (hasDerivAt_oscPhi_of_mem_Ioo ⟨hs_pos, hs1⟩).continuousAt
    · rw [ContinuousAt, show oscPhi 1 = 0 by simp [oscPhi, div_one, Real.sin_pi]]
      let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then |t ^ 2 * Real.sin (Real.pi / t)| else 0
      refine squeeze_zero_norm (a := g) (fun t ↦ ?_) ?_
      · simp only [oscPhi, g, Real.norm_eq_abs]
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 h1.2).elim
        · rw [abs_zero]; exact abs_nonneg _
        · rw [abs_zero]
      · have hcont : ContinuousAt (fun t : ℝ ↦ |t ^ 2 * Real.sin (Real.pi / t)|) 1 :=
          (((continuous_pow 2).continuousAt.mul
            ((Real.continuous_sin.continuousAt).comp
              (continuousAt_const.div continuousAt_id one_ne_zero)))).abs
        have hlim : Tendsto (fun t : ℝ ↦ |t ^ 2 * Real.sin (Real.pi / t)|) (𝓝 1) (𝓝 0) := by
          simpa only [one_pow, one_mul, div_one, Real.sin_pi, abs_zero] using hcont.tendsto
        refine squeeze_zero (fun t ↦ by dsimp only [g]; split_ifs <;> positivity)
          (fun t ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hlim
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hs1] with t ht
      simp only [oscPhi, ht.not_ge, and_false, ↓reduceIte]

private lemma abs_oscPhi_sub_le (x y : ℝ) :
    |oscPhi y - oscPhi x| ≤ (2 + Real.pi) * |y - x| := by
  have hpi : (0 : ℝ) < 2 + Real.pi := by linarith [Real.pi_pos]
  have hIcc : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |oscPhi v - oscPhi u| ≤ (2 + Real.pi) * (v - u) := by
    intro u v hu huv hv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope oscPhi _ hlt
        (continuous_oscPhi.continuousOn)
        (fun t ht ↦ hasDerivAt_oscPhi_of_mem_Ioo ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩)
      have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans_lt hc.1, hc.2.trans_le hv⟩
      have hbd : |2 * c * Real.sin (Real.pi / c) - Real.pi * Real.cos (Real.pi / c)| ≤
          2 + Real.pi := by
        calc |2 * c * Real.sin (Real.pi / c) - Real.pi * Real.cos (Real.pi / c)|
            ≤ |2 * c * Real.sin (Real.pi / c)| + |Real.pi * Real.cos (Real.pi / c)| :=
              abs_sub _ _
          _ = 2 * c * |Real.sin (Real.pi / c)| + Real.pi * |Real.cos (Real.pi / c)| := by
              rw [abs_mul, abs_of_pos (by linarith [hc1.1] : 0 < 2 * c),
                abs_mul, abs_of_pos Real.pi_pos]
          _ ≤ 2 * 1 * 1 + Real.pi * 1 := by
              gcongr
              · exact hc1.2.le
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = 2 + Real.pi := by ring
      have hmul : |oscPhi v - oscPhi u| =
          |2 * c * Real.sin (Real.pi / c) - Real.pi * Real.cos (Real.pi / c)| * (v - u) := by
        rw [hce, abs_div, abs_of_pos (sub_pos.mpr hlt), div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hbd (sub_pos.mpr hlt).le
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_eq : ∀ t : ℝ, oscPhi (clamp t) = oscPhi t := fun t ↦ by
    dsimp only [clamp, oscPhi]
    rcases le_or_gt t 0 with ht | ht
    · have hmin : min 1 t = t := min_eq_right (ht.trans zero_le_one)
      rw [hmin, max_eq_left ht]; simp [ht.not_gt]
    · rcases le_or_gt t 1 with ht1 | ht1
      · rw [min_eq_right ht1, max_eq_right ht.le]
      · rw [min_eq_left ht1.le, max_eq_right zero_le_one]
        simp [ht1.not_ge, div_one, Real.sin_pi]
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_dist : |clamp y - clamp x| ≤ |y - x| := by
    have h1 : |min 1 y - min 1 x| ≤ |y - x| :=
      (abs_min_sub_min_le_max 1 y 1 x).trans_eq (by simp)
    exact (abs_max_sub_max_le_max 0 (min 1 y) 0 (min 1 x)).trans (by simpa using h1)
  rw [← hclamp_eq x, ← hclamp_eq y]
  rcases le_total (clamp x) (clamp y) with hxy | hyx
  · refine (hIcc _ _ (hclamp_mem x).1 hxy (hclamp_mem y).2).trans ?_
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact mul_le_mul_of_nonneg_left hclamp_dist hpi.le
  · rw [abs_sub_comm]
    refine (hIcc _ _ (hclamp_mem y).1 hyx (hclamp_mem x).2).trans ?_
    rw [← abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hclamp_dist hpi.le

private lemma not_differentiableAt_abs_oscPhi {k : ℕ} (hk : 2 ≤ k) :
    ¬ DifferentiableAt ℝ (fun s ↦ (2 + Real.pi)⁻¹ * |oscPhi s|) ((1 : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsk_mem : (1 : ℝ) / k ∈ Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hk_pos, (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : 1 < k))⟩
  have hpi_div : Real.pi / ((1 : ℝ) / k) = (k : ℝ) * Real.pi := by
    field_simp [hk_pos.ne']
  have hphi0 : oscPhi ((1 : ℝ) / k) = 0 := by
    simp only [oscPhi, hsk_mem.1, hsk_mem.2.le, and_self, ↓reduceIte, hpi_div,
      Real.sin_nat_mul_pi, mul_zero]
  have hd_phi := hasDerivAt_oscPhi_of_mem_Ioo hsk_mem
  set d : ℝ := 2 * ((1 : ℝ) / k) * Real.sin (Real.pi / ((1 : ℝ) / k)) -
    Real.pi * Real.cos (Real.pi / ((1 : ℝ) / k))
  have hd_abs : |d| = Real.pi := by
    dsimp only [d]
    rw [hpi_div, Real.sin_nat_mul_pi, mul_zero, zero_sub, abs_neg, abs_mul,
      abs_of_pos Real.pi_pos, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  intro hdiff
  set L : ℝ := deriv (fun s ↦ (2 + Real.pi)⁻¹ * |oscPhi s|) ((1 : ℝ) / k)
  have hL : HasDerivAt (fun s ↦ (2 + Real.pi)⁻¹ * |oscPhi s|) L ((1 : ℝ) / k) :=
    hdiff.hasDerivAt
  have hslope_phi : Tendsto (fun t ↦ |oscPhi t| / |t - (1 : ℝ) / k|)
      (𝓝[≠] ((1 : ℝ) / k)) (𝓝 Real.pi) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hd_phi).abs
    rw [hd_abs] at ht
    refine ht.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp only [slope_def_field, hphi0, sub_zero, abs_div]
  have hslope_h : Tendsto (fun t ↦ ((2 + Real.pi)⁻¹ * |oscPhi t|) / (t - (1 : ℝ) / k))
      (𝓝[≠] ((1 : ℝ) / k)) (𝓝 L) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hL).congr'
      (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp only [slope_def_field, hphi0, abs_zero, mul_zero, sub_zero]
  have hright : L = (2 + Real.pi)⁻¹ * Real.pi := by
    have hsub : Ioi ((1 : ℝ) / k) ⊆ ({(1 : ℝ) / k} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
    have h1 := hslope_h.mono_left (nhdsWithin_mono _ hsub)
    have h2 : Tendsto (fun t ↦ ((2 + Real.pi)⁻¹ * |oscPhi t|) / (t - (1 : ℝ) / k))
        (𝓝[>] ((1 : ℝ) / k)) (𝓝 ((2 + Real.pi)⁻¹ * Real.pi)) := by
      refine ((hslope_phi.mono_left (nhdsWithin_mono _ hsub)).const_mul (2 + Real.pi)⁻¹).congr'
        (eventually_nhdsWithin_of_forall fun t (ht : (1 : ℝ) / k < t) ↦ ?_)
      dsimp only
      rw [abs_of_pos (sub_pos.mpr ht), ← mul_div_assoc]
    exact tendsto_nhds_unique h1 h2
  have hleft : L = -((2 + Real.pi)⁻¹ * Real.pi) := by
    have hsub : Iio ((1 : ℝ) / k) ⊆ ({(1 : ℝ) / k} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_lt ht
    have h1 := hslope_h.mono_left (nhdsWithin_mono _ hsub)
    have h2 : Tendsto (fun t ↦ ((2 + Real.pi)⁻¹ * |oscPhi t|) / (t - (1 : ℝ) / k))
        (𝓝[<] ((1 : ℝ) / k)) (𝓝 (-((2 + Real.pi)⁻¹ * Real.pi))) := by
      refine (((hslope_phi.mono_left (nhdsWithin_mono _ hsub)).const_mul
        (2 + Real.pi)⁻¹).neg).congr'
        (eventually_nhdsWithin_of_forall fun t (ht : t < (1 : ℝ) / k) ↦ ?_)
      dsimp only
      rw [abs_of_neg (sub_neg.mpr ht), div_neg, mul_neg, neg_neg, ← mul_div_assoc]
    exact tendsto_nhds_unique h1 h2
  have hpos : (0 : ℝ) < (2 + Real.pi)⁻¹ * Real.pi :=
    mul_pos (inv_pos.mpr (by linarith [Real.pi_pos])) Real.pi_pos
  linarith

/-- **Strict separation of locally Lipschitz and piecewise-smooth future Cauchy developments.**
On `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)`, there exists a subset `B ⊆ ℝ × ℝ`
whose locally Lipschitz future domain of dependence `Manifold.futureCauchyDev` is strictly
contained in its piecewise-smooth future Cauchy development `futureCauchyDevelopment`. -/
theorem exists_futureCauchyDev_ssubset_futureCauchyDevelopment_minkowski2 :
    ∃ B : Set (ℝ × ℝ),
      Manifold.futureCauchyDev minkowskiTimeOrientation2 B ⊂
        futureCauchyDevelopment minkowskiTimeOrientation2 B := by
  let h : ℝ → ℝ := fun s ↦ (2 + Real.pi)⁻¹ * |oscPhi s|
  let η₀ : ℝ → ℝ × ℝ := fun s ↦ (h s, -s)
  let B : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < 0} \ (η₀ '' Ioi 0)
  have hpi : (0 : ℝ) < 2 + Real.pi := by linarith [Real.pi_pos]
  have hlip_h : LipschitzWith 1 h := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    dsimp only [h]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpi)]
    exact (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans
      (abs_oscPhi_sub_le y x)) (inv_nonneg.mpr hpi.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul, abs_sub_comm])
  have hlip_η : LipschitzWith 1 η₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    refine max_le (by simpa only [NNReal.coe_one, one_mul] using hlip_h.dist_le_mul x y) ?_
    rw [Real.dist_eq, Real.dist_eq, show -x - -y = -(x - y) by ring, abs_neg]
  have hη₀_inext :
      Manifold.IsPastInextendibleLipCausalFrom minkowskiTimeOrientation2 (0, 0) η₀ := by
    rw [Manifold.isPastInextendibleLipCausalFrom_iff]
    refine ⟨by simp [η₀, h, oscPhi], fun a b ha hab ↦ ?_, ?_⟩
    · rw [isLipPastCausalCurveOn_iff]
      refine ⟨hab, ?_, ?_⟩
      · rw [isLocalLipschitzCurveOn_iff]
        refine ⟨hlip_η.continuous.continuousOn, fun t₀ _ ↦
          ⟨Icc a b, 1, self_mem_nhdsWithin, fun _ _ ↦ by
            simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ],
            fun x _ y _ ↦ by
            simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_apply,
              id_eq] using hlip_η x y⟩⟩
      · let Z : Set ℝ := ({0, 1} : Set ℝ) ∪ range (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℕ))
        have hZ : volume Z = 0 :=
          ((Set.to_countable _).union (countable_range _)).measure_zero volume
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
        have hcompl : ∀ᵐ t : ℝ, t ∉ Z := by
          rw [ae_iff]
          simpa only [Classical.not_not, ofPred_mem_eq] using hZ
        filter_upwards [hcompl] with t htZ ht
        have ht_pos : 0 < t := ha.trans_lt ht.1
        have hhd_h : ∃ d : ℝ, HasDerivAt h d t ∧ |d| ≤ 1 := by
          rcases lt_or_gt_of_ne (fun ht1 : t = 1 ↦ htZ (Or.inl (Or.inr ht1))) with ht1 | ht1
          · have hsin_ne : Real.sin (Real.pi / t) ≠ 0 := by
              intro hsin0
              obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
              have hm_eq : (m : ℝ) = 1 / t := by
                have hmul : (m : ℝ) * Real.pi = (1 / t) * Real.pi := by
                  rw [hm, one_div, mul_comm, div_eq_mul_inv]
                exact mul_right_cancel₀ Real.pi_ne_zero hmul
              have hm_pos : (0 : ℤ) < m := by
                have : (0 : ℝ) < m := hm_eq.symm ▸ one_div_pos.mpr ht_pos
                exact_mod_cast this
              obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k + 1 : ℕ) :=
                ⟨(m - 1).toNat, by omega⟩
              refine htZ (Or.inr ⟨k, ?_⟩)
              have hk_pos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) = t := by
                rw [div_eq_iff hk_pos]
                field_simp [ht_pos.ne'] at hm_eq
                exact hm_eq.symm.trans (mul_comm _ _)
              exact this
            have hphi_ne : oscPhi t ≠ 0 := by
              simp only [oscPhi, ht_pos, ht1.le, and_self, ↓reduceIte]
              exact mul_ne_zero (pow_ne_zero 2 ht_pos.ne') hsin_ne
            have hdp := hasDerivAt_oscPhi_of_mem_Ioo ⟨ht_pos, ht1⟩
            set dp : ℝ := 2 * t * Real.sin (Real.pi / t) - Real.pi * Real.cos (Real.pi / t)
            have hdp_bd : |dp| ≤ 2 + Real.pi := by
              calc |dp|
                  ≤ |2 * t * Real.sin (Real.pi / t)| + |Real.pi * Real.cos (Real.pi / t)| :=
                    abs_sub _ _
                _ = 2 * t * |Real.sin (Real.pi / t)| + Real.pi * |Real.cos (Real.pi / t)| := by
                    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * t),
                      abs_mul, abs_of_pos Real.pi_pos]
                _ ≤ 2 * 1 * 1 + Real.pi * 1 := by
                    gcongr
                    · exact Real.abs_sin_le_one _
                    · exact Real.abs_cos_le_one _
                _ = 2 + Real.pi := by ring
            rcases lt_or_gt_of_ne hphi_ne with hneg | hpos
            · refine ⟨-((2 + Real.pi)⁻¹ * dp), ?_, ?_⟩
              · have hev : h =ᶠ[𝓝 t] fun s ↦ -((2 + Real.pi)⁻¹ * oscPhi s) := by
                  filter_upwards [continuous_oscPhi.continuousAt.eventually (Iio_mem_nhds hneg)]
                    with s hs
                  simp only [h, abs_of_neg hs, mul_neg]
                exact ((hdp.const_mul (2 + Real.pi)⁻¹).neg).congr_of_eventuallyEq hev
              · rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hpi)]
                exact (mul_le_mul_of_nonneg_left hdp_bd (inv_nonneg.mpr hpi.le)).trans_eq
                  (inv_mul_cancel₀ hpi.ne')
            · refine ⟨(2 + Real.pi)⁻¹ * dp, ?_, ?_⟩
              · have hev : h =ᶠ[𝓝 t] fun s ↦ (2 + Real.pi)⁻¹ * oscPhi s := by
                  filter_upwards [continuous_oscPhi.continuousAt.eventually (Ioi_mem_nhds hpos)]
                    with s hs
                  simp only [h, abs_of_pos hs]
                exact (hdp.const_mul (2 + Real.pi)⁻¹).congr_of_eventuallyEq hev
              · rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
                exact (mul_le_mul_of_nonneg_left hdp_bd (inv_nonneg.mpr hpi.le)).trans_eq
                  (inv_mul_cancel₀ hpi.ne')
          · refine ⟨0, ?_, by norm_num⟩
            have hev : h =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds ht1] with s hs
              simp [h, oscPhi, hs.not_ge]
            exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
        obtain ⟨d, hd, hdbd⟩ := hhd_h
        have hη_d : HasDerivAt η₀ (d, -1) t := hd.prodMk (hasDerivAt_id t).neg
        refine ⟨mdifferentiableAt_iff_differentiableAt.mpr hη_d.differentiableAt, ?_⟩
        rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
          minkowskiTimeOrientation2_apply, curveVelocity_eq_deriv, hη_d.deriv]
        exact ⟨by
          change (-d) * (-d) - (-(-1 : ℝ)) * (-(-1 : ℝ)) ≤ 0
          nlinarith [abs_le.mp hdbd],
          by
          change (0 : ℝ) * (-d) - 1 * (-(-1 : ℝ)) < 0
          norm_num⟩
    · rintro ⟨q, hq⟩
      have hq2 : Tendsto (fun s : ℝ ↦ -s) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hq2.eventually (Ioi_mem_nhds (sub_lt_self q.2 zero_lt_one)))
      linarith [hN (max N (1 - q.2)) (le_max_left _ _), le_max_right N (1 - q.2)]
  refine ⟨B, ssubset_iff_subset_ne.mpr ⟨futureCauchyDev_subset_futureCauchyDevelopment _ _,
    fun heq ↦ ?_⟩⟩
  have hnot : (0, 0) ∉ Manifold.futureCauchyDev minkowskiTimeOrientation2 B := by
    intro hmem
    rw [Manifold.mem_futureCauchyDev_iff] at hmem
    obtain ⟨s, hs_nn, hs_B⟩ := hmem η₀ hη₀_inext
    rcases hs_nn.eq_or_lt with rfl | hs_pos
    · exact (lt_irrefl (0 : ℝ)) (by simpa [η₀] using hs_B.1)
    · exact hs_B.2 ⟨s, hs_pos, rfl⟩
  have hmem : (0, 0) ∈ futureCauchyDevelopment minkowskiTimeOrientation2 B := by
    intro γ hγ t₀ ht₀
    by_contra hmiss; push Not at hmiss
    have hseg := ((isInextendibleFutureCausalCurve_iff _ _).mp hγ).1 (t₀ - 1) t₀ (by linarith)
    have hlast : ∃ a < t₀, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (Icc a t₀) ∧
        ∀ t ∈ Icc a t₀, IsFutureCausalVector minkowskiTimeOrientation2 (γ t)
          (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ (Icc a t₀) t) :=
      hseg.induction_on
        (fun u v huv hsm hvel ↦ ⟨u, huv, hsm, hvel⟩)
        (fun _ _ _ _ _ _ hvw ↦ hvw)
    obtain ⟨a, ha_lt, hsm, hvel⟩ := hlast
    have hfc_on : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ a t₀ :=
      .of_contMDiffOn ha_lt hsm hvel
    have ha_neg : (γ a).2 < 0 := by
      have := (minkowski2_lip_time_lt_and_abs_fst_sub_le hfc_on.isLipFutureCausalCurveOn).1
      rwa [ht₀] at this
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-(γ a).2))
    let m : ℕ := max 2 (n + 1)
    have hm2 : 2 ≤ m := le_max_left _ _
    have hm_pos : (0 : ℝ) < m := by positivity
    have hsk_lt : (1 : ℝ) / m < -(γ a).2 := by
      have hm_gt : 1 / (-(γ a).2) < m :=
        hn.trans_le (by exact_mod_cast (Nat.le_succ n).trans (le_max_right 2 (n + 1)))
      rw [div_lt_iff₀ hm_pos]
      have hpos_a : 0 < -(γ a).2 := neg_pos.mpr ha_neg
      have := (div_lt_iff₀ hpos_a).mp hm_gt
      linarith
    have hcont_neg : ContinuousOn (fun t ↦ -(γ t).2) (Icc a t₀) :=
      continuous_snd.neg.comp_continuousOn hfc_on.continuousOn
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' ha_lt.le hcont_neg
      ⟨by simp only [ht₀, neg_zero]; exact one_div_nonneg.mpr hm_pos.le, hsk_lt.le⟩
    dsimp only at ht₁_eq
    have ht₁_a : a < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦ by
      rw [← h] at ht₁_eq; linarith
    have ht₁_t₀ : t₁ < t₀ := lt_of_le_of_ne ht₁_mem.2 fun h ↦ by
      rw [h, ht₀] at ht₁_eq
      simp only [neg_zero] at ht₁_eq
      exact (one_div_pos.mpr hm_pos).ne ht₁_eq
    have hcd : ContDiffAt ℝ ∞ γ t₁ :=
      (contMDiffOn_iff_contDiffOn.mp hsm).contDiffAt (Icc_mem_nhds ht₁_a ht₁_t₀)
    have hinf_ne : (∞ : WithTop ℕ∞) ≠ 0 := by decide
    have hγ_diff : DifferentiableAt ℝ γ t₁ := hcd.differentiableAt hinf_ne
    have hneg_sd : HasStrictDerivAt (fun t ↦ -(γ t).2) (-(deriv γ t₁).2) t₁ := by
      have hsd := hcd.hasStrictDerivAt hγ_diff.hasDerivAt hinf_ne
      have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.comp_hasStrictDerivAt t₁ hsd
      exact this.neg
    have hv₂_pos : 0 < (deriv γ t₁).2 := by
      have hfc := hvel t₁ ht₁_mem
      rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin,
        derivWithin_of_mem_nhds (Icc_mem_nhds ht₁_a ht₁_t₀)] at hfc
      linarith [hfc.2]
    have hv₂_ne : -(deriv γ t₁).2 ≠ 0 := (neg_lt_zero.mpr hv₂_pos).ne
    let ψ := hneg_sd.localInverse (fun t ↦ -(γ t).2) (-(deriv γ t₁).2) t₁ hv₂_ne
    have hψ_sd : HasStrictDerivAt ψ (-(deriv γ t₁).2)⁻¹ (-(γ t₁).2) :=
      hneg_sd.to_localInverse hv₂_ne
    have hψ_at : ψ (-(γ t₁).2) = t₁ :=
      (hneg_sd.eventually_left_inverse hv₂_ne).self_of_nhds
    have hψ_mem : ∀ᶠ s in 𝓝 (-(γ t₁).2), ψ s ∈ Ioo a t₀ :=
      hψ_sd.hasDerivAt.continuousAt.eventually
        (by rw [hψ_at]; exact isOpen_Ioo.mem_nhds ⟨ht₁_a, ht₁_t₀⟩)
    have h_eq : h =ᶠ[𝓝 (-(γ t₁).2)] fun s ↦ (γ (ψ s)).1 := by
      filter_upwards [hneg_sd.eventually_right_inverse hv₂_ne, hψ_mem] with s hs_inv hs_ioo
      have hlt_t₀ : (γ (ψ s)).2 < 0 := by
        have := (minkowski2_lip_time_lt_and_abs_fst_sub_le
          (hfc_on.mono hs_ioo.1.le hs_ioo.2 le_rfl).isLipFutureCausalCurveOn).1
        rwa [ht₀] at this
      have hnotB := hmiss (ψ s) hs_ioo.2.le
      have hin : γ (ψ s) ∈ η₀ '' Ioi 0 := by
        by_contra hnot_in
        exact hnotB ⟨hlt_t₀, hnot_in⟩
      obtain ⟨r, _, hr_eq⟩ := hin
      have hr2 : -r = (γ (ψ s)).2 := congrArg Prod.snd hr_eq
      have hr1 : h r = (γ (ψ s)).1 := congrArg Prod.fst hr_eq
      have hr_s : r = s := by linarith [hs_inv, hr2]
      exact hr_s ▸ hr1
    have hdiff_h : DifferentiableAt ℝ h ((1 : ℝ) / m) := by
      rw [← ht₁_eq]
      have hcomp : DifferentiableAt ℝ (fun s ↦ (γ (ψ s)).1) (-(γ t₁).2) :=
        DifferentiableAt.comp (f := ψ) (g := fun t ↦ (γ t).1) (-(γ t₁).2)
          (by rw [hψ_at]; exact hγ_diff.fst) hψ_sd.hasDerivAt.differentiableAt
      exact hcomp.congr_of_eventuallyEq h_eq
    exact not_differentiableAt_abs_oscPhi hm2 hdiff_h
  rw [← heq] at hmem
  exact hnot hmem

end Minkowski2

end Lorentzian
