/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.CausalGeometry
public import PaperLib.Geometry.Lorentzian.TimeSeparation
public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.CausalHierarchy

import PaperLib.Geometry.Lorentzian.NullWickComparison
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Achronal Sets, Cauchy Horizons, Lorentzian Time Separation, and Minkowski Witnesses

Achronal and acausal subsets, future/past/full Cauchy developments (`D⁺`, `D⁻`, `D`), Cauchy
horizons (`H⁺`, `H⁻`) and their achronality, Lorentzian arc length and time separation with
positivity equivalence (`0 < d(x, y) ↔ x ≪ y`) and the reverse triangle inequality, together with
concrete `2`-dimensional Minkowski spacetime witnesses.

## Main declarations

* `PaperLib.LorentzianSpacetime.IsAchronal`, `PaperLib.LorentzianSpacetime.IsAcausal`,
  `PaperLib.LorentzianSpacetime.FutureCauchyDevelopment`,
  `PaperLib.LorentzianSpacetime.PastCauchyDevelopment`,
  `PaperLib.LorentzianSpacetime.CauchyDevelopment`,
  `PaperLib.LorentzianSpacetime.FutureCauchyHorizon`,
  `PaperLib.LorentzianSpacetime.PastCauchyHorizon`.
* `PaperLib.LorentzianSpacetime.isAchronal_futureCauchyHorizon`,
  `PaperLib.LorentzianSpacetime.isAchronal_pastCauchyHorizon`.
* `PaperLib.LorentzianSpacetime.lorentzianELength`,
  `PaperLib.LorentzianSpacetime.timeSeparation`,
  `PaperLib.LorentzianSpacetime.timeSeparation_pos_iff_chronoLt`,
  `PaperLib.LorentzianSpacetime.timeSeparation_reverse_triangle`.
* `PaperLib.LorentzianSpacetime.chronoLt_minkowski2_iff`,
  `PaperLib.LorentzianSpacetime.isStronglyCausal_minkowski2`,
  `PaperLib.LorentzianSpacetime.le_timeSeparation_minkowski2`.

## References

* I. A. Galyaev, Yu. L. Sachkov, *Lorentzian problems on the Heisenberg group*, arXiv:2407.07379
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Lorentzian Manifold MeasureTheory Metric Set TauCeti.Manifold
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold Topology

namespace PaperLib.LorentzianSpacetime

/-! ### 4. Achronal/Acausal Sets, Cauchy Developments, and Cauchy Horizons -/

section AchronalHorizons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- A subset `S ⊆ X` is **achronal** if no two points of `S` are chronologically related. -/
def IsAchronal (τ : TimeOrientation g) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ ChronoLt τ x y

theorem isAchronal_def (τ : TimeOrientation g) (S : Set X) :
    IsAchronal τ S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ ChronoLt τ x y := Iff.rfl

@[grind =] theorem isAchronal_iff (τ : TimeOrientation g) (S : Set X) :
    IsAchronal τ S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ ChronoLt τ x y := Iff.rfl

theorem isAchronal_iff_disjoint_chronologicalFutureSet (τ : TimeOrientation g) (S : Set X) :
    IsAchronal τ S ↔ Disjoint S (chronoFutureSet τ S) := by
  rw [Set.disjoint_left]; refine ⟨fun hS y hy hm ↦ ?_, fun hS x hx y hy hxy ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (mem_chronoFutureSet_iff τ S y).mp hm; exact hS x hx y hy hxy
  · exact hS hy ((mem_chronoFutureSet_iff τ S y).mpr ⟨x, hx, hxy⟩)

/-- A subset `S ⊆ X` is **acausal** if no future-pointing causal curve starts & ends in `S`. -/
def IsAcausal (τ : TimeOrientation g) (S : Set X) : Prop :=
  ∀ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b → γ a ∈ S → γ b ∉ S

theorem isAcausal_def (τ : TimeOrientation g) (S : Set X) : IsAcausal τ S ↔
    ∀ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b → γ a ∈ S → γ b ∉ S := Iff.rfl

@[grind =] theorem isAcausal_iff (τ : TimeOrientation g) (S : Set X) : IsAcausal τ S ↔
    ∀ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b → γ a ∈ S → γ b ∉ S := Iff.rfl

/-- Every acausal subset is achronal. -/
theorem IsAcausal.isAchronal {τ : TimeOrientation g} {S : Set X} (hS : IsAcausal τ S) :
    IsAchronal τ S := fun _ hx _ hy h ↦ by
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := (chronoLt_iff _ _ _).mp h
  exact hS γ a b hγ.isFutureCausalCurveOn (ha ▸ hx) (hb ▸ hy)

/-- In a causal spacetime, `S` is acausal iff no two distinct points of `S` are causally related. -/
theorem isAcausal_iff_eq_of_causalLe {τ : TimeOrientation g} (hc : IsCausalSpacetime τ)
    (S : Set X) : IsAcausal τ S ↔ ∀ x ∈ S, ∀ y ∈ S, CausalLe τ x y → x = y := by
  refine ⟨fun hS x hx y hy hxy ↦ ?_, fun hS γ a b hγ ha hb ↦ ?_⟩
  · rcases (causalLe_iff τ x y).mp hxy with rfl | ⟨γ, a, b, hγ, ha, hb⟩
    · rfl
    · exact (hS γ a b hγ (ha ▸ hx) (hb ▸ hy)).elim
  · exact (isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hc γ a b hγ
      (hS (γ a) ha (γ b) hb ((causalLe_iff τ _ _).mpr (Or.inr ⟨γ, a, b, hγ, rfl, rfl⟩)))

/-- A curve `γ : ℝ → X` is **past-inextendible future-pointing causal ending at `p` at `b`** if it
is future-pointing causal on every `[a, b]` (`a < b`), `γ b = p`, and `γ` has no limit at `-∞`. -/
def IsPastInextendibleFutureCausalCurveAt (τ : TimeOrientation g) (γ : ℝ → X) (p : X)
    (b : ℝ) : Prop :=
  γ b = p ∧ (∀ a : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧ ¬ ∃ q : X, Tendsto γ atBot (𝓝 q)

theorem isPastInextendibleFutureCausalCurveAt_def (τ : TimeOrientation g) (γ : ℝ → X) (p : X)
    (b : ℝ) : IsPastInextendibleFutureCausalCurveAt τ γ p b ↔ γ b = p ∧
      (∀ a : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧ ¬ ∃ q : X, Tendsto γ atBot (𝓝 q) :=
  Iff.rfl

@[grind =] theorem isPastInextendibleFutureCausalCurveAt_iff (τ : TimeOrientation g)
    (γ : ℝ → X) (p : X) (b : ℝ) : IsPastInextendibleFutureCausalCurveAt τ γ p b ↔ γ b = p ∧
      (∀ a : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧ ¬ ∃ q : X, Tendsto γ atBot (𝓝 q) :=
  Iff.rfl

/-- A curve `γ : ℝ → X` is **future-inextendible future-pointing causal starting at `p` at `a`**
if it is future-pointing causal on every `[a, b]` (`a < b`), `γ a = p`, and has no limit at `+∞`. -/
def IsFutureInextendibleFutureCausalCurveFrom (τ : TimeOrientation g) (γ : ℝ → X) (p : X)
    (a : ℝ) : Prop :=
  γ a = p ∧ (∀ b : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧ ¬ ∃ q : X, Tendsto γ atTop (𝓝 q)

theorem isFutureInextendibleFutureCausalCurveFrom_def (τ : TimeOrientation g) (γ : ℝ → X) (p : X)
    (a : ℝ) : IsFutureInextendibleFutureCausalCurveFrom τ γ p a ↔ γ a = p ∧
      (∀ b : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧ ¬ ∃ q : X, Tendsto γ atTop (𝓝 q) :=
  Iff.rfl

@[grind =] theorem isFutureInextendibleFutureCausalCurveFrom_iff (τ : TimeOrientation g)
    (γ : ℝ → X) (p : X) (a : ℝ) : IsFutureInextendibleFutureCausalCurveFrom τ γ p a ↔ γ a = p ∧
      (∀ b : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧ ¬ ∃ q : X, Tendsto γ atTop (𝓝 q) :=
  Iff.rfl

/-- The **future Cauchy development** `D⁺(S)` of `S ⊆ X`. -/
def FutureCauchyDevelopment (τ : TimeOrientation g) (S : Set X) : Set X :=
  {p : X | ∀ (γ : ℝ → X) (b : ℝ),
    IsPastInextendibleFutureCausalCurveAt τ γ p b → ∃ t ≤ b, γ t ∈ S}

theorem futureCauchyDevelopment_def (τ : TimeOrientation g) (S : Set X) :
    FutureCauchyDevelopment τ S = {p : X | ∀ (γ : ℝ → X) (b : ℝ),
      IsPastInextendibleFutureCausalCurveAt τ γ p b → ∃ t ≤ b, γ t ∈ S} := by rfl

@[grind =] theorem mem_futureCauchyDevelopment_iff (τ : TimeOrientation g) (S : Set X)
    (p : X) : p ∈ FutureCauchyDevelopment τ S ↔ ∀ (γ : ℝ → X) (b : ℝ),
      IsPastInextendibleFutureCausalCurveAt τ γ p b → ∃ t ≤ b, γ t ∈ S := Iff.rfl

/-- The **past Cauchy development** `D⁻(S)` of `S ⊆ X`. -/
def PastCauchyDevelopment (τ : TimeOrientation g) (S : Set X) : Set X :=
  {p : X | ∀ (γ : ℝ → X) (a : ℝ),
    IsFutureInextendibleFutureCausalCurveFrom τ γ p a → ∃ t ≥ a, γ t ∈ S}

theorem pastCauchyDevelopment_def (τ : TimeOrientation g) (S : Set X) :
    PastCauchyDevelopment τ S = {p : X | ∀ (γ : ℝ → X) (a : ℝ),
      IsFutureInextendibleFutureCausalCurveFrom τ γ p a → ∃ t ≥ a, γ t ∈ S} := by rfl

@[grind =] theorem mem_pastCauchyDevelopment_iff (τ : TimeOrientation g) (S : Set X)
    (p : X) : p ∈ PastCauchyDevelopment τ S ↔ ∀ (γ : ℝ → X) (a : ℝ),
      IsFutureInextendibleFutureCausalCurveFrom τ γ p a → ∃ t ≥ a, γ t ∈ S := Iff.rfl

/-- The **Cauchy development** (domain of dependence) `D(S) = D⁺(S) ∪ D⁻(S)` of `S ⊆ X`. -/
def CauchyDevelopment (τ : TimeOrientation g) (S : Set X) : Set X :=
  FutureCauchyDevelopment τ S ∪ PastCauchyDevelopment τ S

theorem cauchyDevelopment_def (τ : TimeOrientation g) (S : Set X) :
    CauchyDevelopment τ S = FutureCauchyDevelopment τ S ∪ PastCauchyDevelopment τ S := by rfl

@[simp, grind =] theorem mem_cauchyDevelopment_iff (τ : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ CauchyDevelopment τ S ↔
      p ∈ FutureCauchyDevelopment τ S ∨ p ∈ PastCauchyDevelopment τ S := Iff.rfl

/-- The **future Cauchy horizon** `H⁺(S) = closure (D⁺(S)) \ I⁻(D⁺(S))`. -/
def FutureCauchyHorizon (τ : TimeOrientation g) (S : Set X) : Set X :=
  closure (FutureCauchyDevelopment τ S) \ chronoPastSet τ (FutureCauchyDevelopment τ S)

theorem futureCauchyHorizon_def (τ : TimeOrientation g) (S : Set X) :
    FutureCauchyHorizon τ S = closure (FutureCauchyDevelopment τ S) \
      chronoPastSet τ (FutureCauchyDevelopment τ S) := by rfl

@[grind =] theorem mem_futureCauchyHorizon_iff (τ : TimeOrientation g) (S : Set X)
    (p : X) : p ∈ FutureCauchyHorizon τ S ↔ p ∈ closure (FutureCauchyDevelopment τ S) ∧
      p ∉ chronoPastSet τ (FutureCauchyDevelopment τ S) := Iff.rfl

/-- The **past Cauchy horizon** `H⁻(S) = closure (D⁻(S)) \ I⁺(D⁻(S))`. -/
def PastCauchyHorizon (τ : TimeOrientation g) (S : Set X) : Set X :=
  closure (PastCauchyDevelopment τ S) \ chronoFutureSet τ (PastCauchyDevelopment τ S)

theorem pastCauchyHorizon_def (τ : TimeOrientation g) (S : Set X) :
    PastCauchyHorizon τ S = closure (PastCauchyDevelopment τ S) \
      chronoFutureSet τ (PastCauchyDevelopment τ S) := by rfl

@[grind =] theorem mem_pastCauchyHorizon_iff (τ : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ PastCauchyHorizon τ S ↔ p ∈ closure (PastCauchyDevelopment τ S) ∧
      p ∉ chronoFutureSet τ (PastCauchyDevelopment τ S) := Iff.rfl

theorem subset_futureCauchyDevelopment (τ : TimeOrientation g) (S : Set X) :
    S ⊆ FutureCauchyDevelopment τ S := fun _ hp _ b hγ ↦ ⟨b, le_rfl, hγ.1.symm ▸ hp⟩

theorem subset_pastCauchyDevelopment (τ : TimeOrientation g) (S : Set X) :
    S ⊆ PastCauchyDevelopment τ S := fun _ hp _ a hγ ↦ ⟨a, le_rfl, hγ.1.symm ▸ hp⟩

theorem subset_cauchyDevelopment (τ : TimeOrientation g) (S : Set X) :
    S ⊆ CauchyDevelopment τ S := (subset_futureCauchyDevelopment τ S).trans subset_union_left

/-- Any inextendible future-pointing causal curve passing through `D(S)` meets `S`. -/
theorem mem_cauchyDevelopment_meets_inextendible {τ : TimeOrientation g} {S : Set X} {p : X}
    {γ : ℝ → X} (hp : p ∈ CauchyDevelopment τ S) (hγ : IsInextendibleFutureCausalCurve τ γ)
    (hmem : p ∈ range γ) : ∃ t : ℝ, γ t ∈ S := by
  obtain ⟨t₀, ht₀⟩ := hmem; rw [isInextendibleFutureCausalCurve_iff] at hγ
  rcases hp with h | h
  · obtain ⟨t, -, htS⟩ := h γ t₀ ⟨ht₀, fun a ha ↦ hγ.1 a t₀ ha, hγ.2.2⟩; exact ⟨t, htS⟩
  · obtain ⟨t, -, htS⟩ := h γ t₀ ⟨ht₀, fun b hb ↦ hγ.1 t₀ b hb, hγ.2.1⟩; exact ⟨t, htS⟩

/-- The future Cauchy horizon `H⁺(S)` is achronal on any boundaryless time-oriented manifold. -/
theorem isAchronal_futureCauchyHorizon [I.Boundaryless] (τ : TimeOrientation g) (S : Set X) :
    IsAchronal τ (FutureCauchyHorizon τ S) := by
  rintro x ⟨_, hx⟩ y ⟨hy, _⟩ hxy
  obtain ⟨z, hz_f, hz_D⟩ := _root_.mem_closure_iff.mp hy (chronoFuture τ x)
    (isOpen_chronoFuture_of_boundaryless τ x) ((mem_chronoFuture_iff τ x y).mpr hxy)
  exact hx ((mem_chronoPastSet_iff τ (FutureCauchyDevelopment τ S) x).mpr
    ⟨z, hz_D, (mem_chronoFuture_iff τ x z).mp hz_f⟩)

/-- The past Cauchy horizon `H⁻(S)` is achronal on any boundaryless time-oriented manifold. -/
theorem isAchronal_pastCauchyHorizon [I.Boundaryless] (τ : TimeOrientation g) (S : Set X) :
    IsAchronal τ (PastCauchyHorizon τ S) := by
  rintro x ⟨hx, _⟩ y ⟨_, hy⟩ hxy
  obtain ⟨z, hz_p, hz_D⟩ := _root_.mem_closure_iff.mp hx (chronoPast τ y)
    (isOpen_chronoPast_of_boundaryless τ y) ((mem_chronoPast_iff τ y x).mpr hxy)
  exact hy ((mem_chronoFutureSet_iff τ (PastCauchyDevelopment τ S) y).mpr
    ⟨z, hz_D, (mem_chronoPast_iff τ y z).mp hz_p⟩)

end AchronalHorizons

/-! ### 5. Lorentzian Arc Length, Time Separation, and the Reverse Triangle Inequality -/

section TimeSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- The **Lorentzian arc length** `L_g(γ; a, b) : ℝ≥0∞` of a curve `γ : ℝ → X` on `[a, b]`.
Defined as an abbreviation for the canonical `Lorentzian.lorentzianLength`. -/
abbrev lorentzianELength (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  lorentzianLength g γ a b

theorem lorentzianELength_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) : lorentzianELength g γ a b = ∫⁻ t in Ioo a b,
      ENNReal.ofReal (Real.sqrt (-(g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))) :=
  lorentzianLength_eq_lintegral_Ioo g γ a b

theorem lorentzianELength_of_le (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) {a b : ℝ} (hba : b ≤ a) : lorentzianELength g γ a b = 0 :=
  lorentzianLength_of_le g γ hba

theorem lorentzianELength_add (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    lorentzianELength g γ a c + lorentzianELength g γ c b = lorentzianELength g γ a b :=
  lorentzianLength_add g γ hac hcb

theorem lorentzianELength_congr (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {γ δ : ℝ → X} {a b : ℝ} (h : EqOn δ γ (Ioo a b)) :
    lorentzianELength g δ a b = lorentzianELength g γ a b :=
  lorentzianLength_congr_Ioo h

theorem lorentzianELength_comp_add_const (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b c : ℝ) :
    lorentzianELength g (fun t ↦ γ (t + c)) (a - c) (b - c) = lorentzianELength g γ a b :=
  lorentzianLength_comp_add_const g γ a b c

/-- Every piecewise-smooth future-pointing timelike curve has strictly positive Lorentzian arc
length. -/
theorem lorentzianELength_pos_of_isFutureTimelikeCurveOn {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (hγ : IsPiecewiseFutureTimelikeOn τ γ a b) :
    0 < lorentzianELength g γ a b :=
  hγ.lorentzianLength_pos

private theorem exists_subinterval_futureTimelike_of_contMDiffOn {τ : TimeOrientation g}
    {γ : ℝ → X} {u v t₀ : ℝ} (ht₀ : t₀ ∈ Ioo u v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v))
    (htl : IsFutureTimelikeVector τ (γ t₀) (curveVelocity I γ t₀)) :
    ∃ u' v' c : ℝ, u < u' ∧ u' < v' ∧ v' < v ∧ 0 < c ∧ IsPiecewiseFutureTimelikeOn τ γ u' v' ∧
      ∀ t ∈ Ioo u' v', c ≤ -(g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) := by
  let e := extChartAt I (γ t₀); let triv := trivializationAt E (TangentSpace I) (γ t₀)
  let S : Set ℝ := Ioo u v ∩ γ ⁻¹' e.source
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht ↦ inter_mem (isOpen_Ioo.mem_nhds ht.1)
    (((hsm.continuousOn t (Ioo_subset_Icc_self ht.1)).continuousAt
      (Icc_mem_nhds ht.1.1 ht.1.2)).preimage_mem_nhds
      ((isOpen_extChartAt_source (γ t₀)).mem_nhds ht.2))
  have ht₀_S : t₀ ∈ S := ⟨ht₀, mem_extChartAt_source (I := I) (γ t₀)⟩
  let w : ℝ → E := fun t ↦ (triv (curveVelocityLift I γ t)).2
  let T : ℝ → E := fun t ↦ (triv ⟨γ t, τ (γ t)⟩).2
  have hγ_c : ContinuousOn γ S :=
    hsm.continuousOn.mono (inter_subset_left.trans Ioo_subset_Icc_self)
  have hsrc : ∀ t ∈ S, γ t ∈ triv.baseSet := fun t ht ↦ by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact ht.2
  have hw_c : ContinuousAt w t₀ := ((triv.continuousOn.comp
    ((ContMDiffOn.continuousOn_curveVelocityLift
      ((hsm.mono Ioo_subset_Icc_self).of_le (by simp)) isOpen_Ioo).mono inter_subset_left)
    fun t ht ↦ triv.mem_source.mpr
      (by simpa only [curveVelocityLift_proj] using hsrc t ht)).snd).continuousAt
    (hS_open.mem_nhds ht₀_S)
  have hT_c : ContinuousAt T t₀ := ((triv.continuousOn.comp
    (τ.contMDiff.continuous.continuousOn.comp hγ_c (mapsTo_univ _ _))
    fun t ht ↦ triv.mem_source.mpr (hsrc t ht)).snd).continuousAt (hS_open.mem_nhds ht₀_S)
  have hB_c : ContinuousAt (fun t ↦ g.chartMetric (γ t₀) (e (γ t))) t₀ :=
    ((g.contDiffOn_chartMetric (γ t₀)).continuousOn _
      (e.map_source (mem_extChartAt_source (I := I) (γ t₀)))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuousOn_extChartAt (γ t₀)).comp hγ_c inter_subset_right).continuousAt
          (hS_open.mem_nhds ht₀_S))
        (Filter.eventually_of_mem (hS_open.mem_nhds ht₀_S) fun t ht ↦ e.map_source ht.2))
  have hval : ∀ t ∈ S, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) =
      g.chartMetric (γ t₀) (e (γ t)) (w t) (w t) ∧
      g (γ t) (τ (γ t)) (curveVelocity I γ t) = g.chartMetric (γ t₀) (e (γ t)) (T t) (w t) :=
    fun t ht ↦ by
      have hm := e.map_source ht.2; have hb := hsrc t ht
      have h1 : triv.symm (γ t) (w t) = curveVelocity I γ t := by
        simpa only [w, curveVelocityLift_apply] using triv.symm_apply_apply_mk hb _
      have h2 : triv.symm (γ t) (T t) = τ (γ t) := triv.symm_apply_apply_mk hb (τ (γ t))
      exact ⟨by rw [g.chartMetric_apply hm, e.left_inv ht.2, h1],
        by rw [g.chartMetric_apply hm, e.left_inv ht.2, h1, h2]⟩
  obtain ⟨hg1, hg2⟩ := (isFutureTimelikeVector_iff τ _ _).mp htl
  rw [(hval t₀ ht₀_S).1] at hg1; rw [(hval t₀ ht₀_S).2] at hg2
  let c : ℝ := -(g.chartMetric (γ t₀) (e (γ t₀)) (w t₀) (w t₀)) / 2
  have hc : 0 < c := half_pos (neg_pos.mpr hg1)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp <| inter_mem (hS_open.mem_nhds ht₀_S)
    (inter_mem (((hB_c.clm_apply hw_c).clm_apply hw_c)
      (Iic_mem_nhds (show g.chartMetric (γ t₀) (e (γ t₀)) (w t₀) (w t₀) < -c by
        dsimp only [c]; linarith)))
      (((hB_c.clm_apply hT_c).clm_apply hw_c) (gt_mem_nhds hg2)))
  let u' := t₀ - δ / 2; let v' := t₀ + δ / 2
  have hu'v' : u' < v' := by dsimp [u', v']; linarith
  have hball : ∀ t ∈ Icc u' v', t ∈ ball t₀ δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [u'] at ht; linarith [ht.1], by dsimp [v'] at ht; linarith [ht.2]⟩
  have hIcc_S : Icc u' v' ⊆ S := fun t ht ↦ (hδ_sub (hball t ht)).1
  have hsub_uv : Icc u' v' ⊆ Icc u v := hIcc_S.trans (inter_subset_left.trans Ioo_subset_Icc_self)
  refine ⟨u', v', c, (hIcc_S (left_mem_Icc.mpr hu'v'.le)).1.1, hu'v',
    (hIcc_S (right_mem_Icc.mpr hu'v'.le)).1.2, hc,
    .of_contMDiffOn hu'v' (hsm.mono hsub_uv) fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨htS, h1, h2⟩ := hδ_sub (hball t ht)
    have hcv : curveVelocityWithin I γ (Icc u' v') t = curveVelocity I γ t := by
      rw [curveVelocityWithin_subset hsub_uv (uniqueDiffOn_Icc hu'v' t ht)
          (hsm.mdifferentiableOn (by simp) t (Ioo_subset_Icc_self htS.1)),
        curveVelocityWithin_of_mem_nhds (Icc_mem_nhds htS.1.1 htS.1.2)]
    rw [hcv, isFutureTimelikeVector_iff, (hval t htS).1, (hval t htS).2]
    change g.chartMetric (γ t₀) (e (γ t)) (w t) (w t) ≤ -c at h1
    exact ⟨h1.trans_lt (by dsimp only [c]; linarith), h2⟩
  · obtain ⟨htS, h1, -⟩ := hδ_sub (hball t (Ioo_subset_Icc_self ht))
    change g.chartMetric (γ t₀) (e (γ t)) (w t) (w t) ≤ -c at h1
    rw [(hval t htS).1]; linarith

/-- The **Lorentzian time separation** (Lorentzian distance) `d(x, y) : ℝ≥0∞`. -/
def timeSeparation (τ : TimeOrientation g) (x y : X) : ℝ≥0∞ :=
  ⨆ c : {c : (ℝ → X) × ℝ × ℝ //
      IsFutureCausalCurveOn τ c.1 c.2.1 c.2.2 ∧ c.1 c.2.1 = x ∧ c.1 c.2.2 = y},
    lorentzianELength g c.val.1 c.val.2.1 c.val.2.2

theorem timeSeparation_def (τ : TimeOrientation g) (x y : X) :
    timeSeparation τ x y = ⨆ c : {c : (ℝ → X) × ℝ × ℝ //
        IsFutureCausalCurveOn τ c.1 c.2.1 c.2.2 ∧ c.1 c.2.1 = x ∧ c.1 c.2.2 = y},
      lorentzianELength g c.val.1 c.val.2.1 c.val.2.2 := by rfl

theorem timeSeparation_eq_zero_of_not_causalLe {τ : TimeOrientation g} {x y : X}
    (h : ¬ CausalLe τ x y) : timeSeparation τ x y = 0 := by
  have : IsEmpty {c : (ℝ → X) × ℝ × ℝ //
      IsFutureCausalCurveOn τ c.1 c.2.1 c.2.2 ∧ c.1 c.2.1 = x ∧ c.1 c.2.2 = y} :=
    ⟨fun c ↦ h ((causalLe_iff τ x y).mpr (Or.inr ⟨c.val.1, c.val.2.1, c.val.2.2, c.property⟩))⟩
  rw [timeSeparation_def, iSup_of_empty, bot_eq_zero]

theorem le_timeSeparation {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ} {x y : X}
    (hγ : IsFutureCausalCurveOn τ γ a b) (ha : γ a = x) (hb : γ b = y) :
    lorentzianELength g γ a b ≤ timeSeparation τ x y :=
  le_iSup (fun c : {c : (ℝ → X) × ℝ × ℝ //
      IsFutureCausalCurveOn τ c.1 c.2.1 c.2.2 ∧ c.1 c.2.1 = x ∧ c.1 c.2.2 = y} ↦
    lorentzianELength g c.val.1 c.val.2.1 c.val.2.2) ⟨(γ, a, b), hγ, ha, hb⟩

/-- Time separation `timeSeparation τ x y` is strictly positive iff `x ≪ y`. -/
theorem timeSeparation_pos_iff_chronoLt [I.Boundaryless] {τ : TimeOrientation g} {x y : X} :
    0 < timeSeparation τ x y ↔ ChronoLt τ x y := by
  refine ⟨fun hpos ↦ ?_, fun h ↦ by
    obtain ⟨γ, a, b, hγ, ha, hb⟩ := (chronoLt_iff _ _ _).mp h
    exact (lorentzianELength_pos_of_isFutureTimelikeCurveOn hγ).trans_le
      (le_timeSeparation hγ.isFutureCausalCurveOn ha hb)⟩
  rw [timeSeparation_def, lt_iSup_iff] at hpos
  obtain ⟨⟨⟨γ, a, b⟩, hγ, rfl, rfl⟩, hlen⟩ := hpos
  refine (hγ.induction_on (P := fun u v ↦ IsFutureCausalCurveOn τ γ u v ∧
      (0 < lorentzianELength g γ u v → ChronoLt τ (γ u) (γ v))) ?_ ?_).2 hlen
  · intro u v huv hsm hvel
    refine ⟨.of_contMDiffOn huv hsm hvel, fun hlv ↦ ?_⟩
    obtain ⟨t₀, ht₀, hlt0⟩ : ∃ t₀ ∈ Ioo u v,
        g (γ t₀) (curveVelocity I γ t₀) (curveVelocity I γ t₀) < 0 := by
      by_contra hno; push Not at hno
      exact hlv.ne' (by rw [lorentzianELength_def, setLIntegral_congr_fun measurableSet_Ioo
        (g := fun _ ↦ 0) fun t ht ↦ by
          rw [ENNReal.ofReal_eq_zero]; exact (Real.sqrt_eq_zero'.mpr (by linarith [hno t ht])).le,
        lintegral_zero])
    have hcv := (curveVelocityWithin_of_mem_nhds (I := I) (γ := γ) (Icc_mem_nhds ht₀.1 ht₀.2)).symm
    have htl : IsFutureTimelikeVector τ (γ t₀) (curveVelocity I γ t₀) := by
      rw [isFutureTimelikeVector_iff, hcv]
      exact ⟨by rwa [← hcv], ((isFutureCausalVector_iff τ _ _).mp
        (hvel t₀ (Ioo_subset_Icc_self ht₀))).2⟩
    obtain ⟨u', v', -, huu', hu'v', hv'v, -, hft, -⟩ :=
      exists_subinterval_futureTimelike_of_contMDiffOn ht₀ hsm htl
    have hc1 : CausalLe τ (γ u) (γ u') := (causalLe_iff τ _ _).mpr (Or.inr ⟨γ, u, u',
      (IsFutureCausalCurveOn.of_contMDiffOn huv hsm hvel).mono le_rfl huu'
        (hu'v'.trans hv'v).le, rfl, rfl⟩)
    have hc2 : CausalLe τ (γ v') (γ v) := (causalLe_iff τ _ _).mpr (Or.inr ⟨γ, v', v,
      (IsFutureCausalCurveOn.of_contMDiffOn huv hsm hvel).mono (huu'.trans hu'v').le hv'v le_rfl,
      rfl, rfl⟩)
    exact chronoLt_trans_causalLe
      (causalLe_trans_chronoLt hc1 ((chronoLt_iff _ _ _).mpr ⟨γ, u', v', hft, rfl, rfl⟩)) hc2
  · intro u m v hum hmv ⟨hc1, ih1⟩ ⟨hc2, ih2⟩
    refine ⟨hc1.trans hc2, fun hlen ↦ ?_⟩
    rw [← lorentzianELength_add g γ hum.le hmv.le] at hlen
    by_cases h1 : lorentzianELength g γ u m = 0
    · rw [h1, zero_add] at hlen
      exact causalLe_trans_chronoLt ((causalLe_iff τ _ _).mpr (Or.inr ⟨γ, u, m, hc1, rfl, rfl⟩))
        (ih2 hlen)
    · exact chronoLt_trans_causalLe (ih1 (pos_iff_ne_zero.mpr h1))
        ((causalLe_iff τ _ _).mpr (Or.inr ⟨γ, m, v, hc2, rfl, rfl⟩))

/-- **Lorentzian reverse triangle inequality**. -/
theorem timeSeparation_reverse_triangle {τ : TimeOrientation g} {x y z : X}
    (hxy : CausalLe τ x y) (hyz : CausalLe τ y z) :
    timeSeparation τ x y + timeSeparation τ y z ≤ timeSeparation τ x z := by
  by_cases h1 : Nonempty {c : (ℝ → X) × ℝ × ℝ //
      IsFutureCausalCurveOn τ c.1 c.2.1 c.2.2 ∧ c.1 c.2.1 = x ∧ c.1 c.2.2 = y}
  swap
  · have hxy_eq : x = y := by
      rcases (causalLe_iff τ x y).mp hxy with rfl | ⟨γ, a, b, hγ, ha, hb⟩
      · rfl
      · exact (h1 ⟨⟨(γ, a, b), hγ, ha, hb⟩⟩).elim
    have := not_nonempty_iff.mp h1
    rw [timeSeparation_def, iSup_of_empty, bot_eq_zero, zero_add, hxy_eq]
  by_cases h2 : Nonempty {c : (ℝ → X) × ℝ × ℝ //
      IsFutureCausalCurveOn τ c.1 c.2.1 c.2.2 ∧ c.1 c.2.1 = y ∧ c.1 c.2.2 = z}
  swap
  · have hyz_eq : y = z := by
      rcases (causalLe_iff τ y z).mp hyz with rfl | ⟨γ, a, b, hγ, ha, hb⟩
      · rfl
      · exact (h2 ⟨⟨(γ, a, b), hγ, ha, hb⟩⟩).elim
    have := not_nonempty_iff.mp h2
    rw [timeSeparation_def (x := y), iSup_of_empty, bot_eq_zero, add_zero, hyz_eq]
  rw [timeSeparation_def, timeSeparation_def, ENNReal.iSup_add]
  refine iSup_le fun ⟨⟨γ₁, a₁, b₁⟩, hγ₁, ha₁, hb₁⟩ ↦ ?_
  rw [ENNReal.add_iSup]; refine iSup_le fun ⟨⟨γ₂, a₂, b₂⟩, hγ₂, ha₂, hb₂⟩ ↦ ?_
  obtain ⟨γ, hγ, heq₁, heq₂, hga, _, hgc⟩ :=
    exists_isFutureCausalCurveOn_concat_mid hγ₁ hγ₂ (hb₁.trans ha₂.symm)
  have hlen₂ : lorentzianELength g γ₂ a₂ b₂ = lorentzianELength g γ b₁ (b₁ + (b₂ - a₂)) := by
    rw [← lorentzianELength_comp_add_const g γ₂ a₂ b₂ (a₂ - b₁), sub_sub_cancel,
      show b₂ - (a₂ - b₁) = b₁ + (b₂ - a₂) by ring]
    exact (lorentzianELength_congr g (heq₂.mono Ioo_subset_Icc_self)).symm
  rw [← lorentzianELength_congr g (heq₁.mono Ioo_subset_Icc_self), hlen₂,
    lorentzianELength_add g γ hγ₁.lt.le (by linarith [hγ₂.lt])]
  exact le_timeSeparation hγ (hga.trans ha₁) (hgc.trans hb₂)

end TimeSeparation

/-! ### 6. 2D Minkowski Witnesses -/

section MinkowskiWitnesses

private theorem minkowski2_line_causal {p q : ℝ × ℝ} (hle : |q.1 - p.1| ≤ q.2 - p.2)
    (hne : p ≠ q) :
    IsFutureCausalCurveOn minkowskiTimeOrientation2 (fun s : ℝ ↦ p + s • (q - p)) 0 1 := by
  refine .of_contMDiffOn zero_lt_one (contMDiffOn_iff_contDiffOn.mpr
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn) fun t ht ↦ ?_
  have hd : derivWithin (fun s : ℝ ↦ p + s • (q - p)) (Icc 0 1) t = q - p :=
    (by simpa using ((hasDerivAt_id' t).smul_const (q - p)).const_add p :
      HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have hpos : 0 < q.2 - p.2 := by
    by_contra hnp
    have h0 : q.2 - p.2 = 0 := le_antisymm (not_lt.mp hnp) ((abs_nonneg _).trans hle)
    exact hne (Prod.ext (by linarith [abs_nonpos_iff.mp (hle.trans h0.le)]) (by linarith)).symm
  rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
    minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hd]
  exact ⟨by simp only [Prod.fst_sub, Prod.snd_sub]; nlinarith [abs_le.mp hle],
    by simp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩

/-- Chronological relation on `2`-dimensional Minkowski space `ℝ × ℝ` (`dx² - dt²`, `∂_t`). -/
theorem chronoLt_minkowski2_iff (p q : ℝ × ℝ) :
    ChronoLt minkowskiTimeOrientation2 p q ↔ |q.1 - p.1| < q.2 - p.2 := by
  rw [chronoLt_iff]
  constructor
  · rintro ⟨γ, a, b, hγ, rfl, rfl⟩
    have hpair : (γ a).2 - (γ a).1 < (γ b).2 - (γ b).1 ∧
        (γ a).2 + (γ a).1 < (γ b).2 + (γ b).1 := by
      refine hγ.induction_on (P := fun u v ↦ (γ u).2 - (γ u).1 < (γ v).2 - (γ v).1 ∧
          (γ u).2 + (γ u).1 < (γ v).2 + (γ v).1) ?_
        (fun _ _ _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩)
      intro u v huv hsm hvel
      have hdiff : DifferentiableOn ℝ γ (Icc u v) :=
        (contMDiffOn_iff_contDiffOn.mp hsm).differentiableOn (by simp)
      have hpos : ∀ t ∈ Ioo u v, 0 < deriv (fun s ↦ (γ s).2 - (γ s).1) t ∧
          0 < deriv (fun s ↦ (γ s).2 + (γ s).1) t := fun t ht ↦ by
        have hnh : Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hda : HasDerivAt γ (deriv γ t) t := by
          have h1 := ((hdiff t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt hnh
          rwa [derivWithin_of_mem_nhds hnh] at h1
        have htl := (isFutureTimelikeVector_iff _ _ _).mp (hvel t (Ioo_subset_Icc_self ht))
        rw [minkowskiMetric2_apply, minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
          curveVelocityWithin_eq_derivWithin, derivWithin_of_mem_nhds hnh] at htl
        have h1 : |(deriv γ t).1| < (deriv γ t).2 := by
          nlinarith [htl.1, htl.2, sq_abs (deriv γ t).1, abs_nonneg (deriv γ t).1]
        have hd1 : deriv (fun s ↦ (γ s).2 - (γ s).1) t = (deriv γ t).2 - (deriv γ t).1 :=
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hda).sub
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hda)).deriv
        have hd2 : deriv (fun s ↦ (γ s).2 + (γ s).1) t = (deriv γ t).2 + (deriv γ t).1 :=
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hda).add
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hda)).deriv
        rw [hd1, hd2]; obtain ⟨hl, hr⟩ := abs_lt.mp h1; exact ⟨by linarith, by linarith⟩
      exact ⟨(strictMonoOn_of_deriv_pos (convex_Icc u v) (hdiff.snd.sub hdiff.fst).continuousOn
          fun t ht ↦ (hpos t (by rwa [interior_Icc] at ht)).1)
          (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv,
        (strictMonoOn_of_deriv_pos (convex_Icc u v) (hdiff.snd.add hdiff.fst).continuousOn
          fun t ht ↦ (hpos t (by rwa [interior_Icc] at ht)).2)
          (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv⟩
    rw [abs_lt]; constructor <;> linarith
  · intro hlt
    refine ⟨fun s : ℝ ↦ p + s • (q - p), 0, 1, .of_contMDiffOn zero_lt_one
      (contMDiffOn_iff_contDiffOn.mpr
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn) fun t ht ↦ ?_,
      by simp, by simp⟩
    have hd : derivWithin (fun s : ℝ ↦ p + s • (q - p)) (Icc 0 1) t = q - p :=
      (by simpa using ((hasDerivAt_id' t).smul_const (q - p)).const_add p :
        HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hd]
    exact ⟨by simp only [Prod.fst_sub, Prod.snd_sub]; nlinarith [abs_lt.mp hlt],
      by simp only [Prod.fst_sub, Prod.snd_sub]; linarith [(abs_nonneg _).trans_lt hlt]⟩

/-- `2`-dimensional Minkowski space is strongly causal. -/
theorem isStronglyCausal_minkowski2 : IsStronglyCausal minkowskiTimeOrientation2 :=
  IsTimeFunction.isStronglyCausal isLorentzianMetric_minkowskiMetric2
    minkowski_snd_isCauchyTimeFunction.isTimeFunction

/-- `2`-dimensional Minkowski space is distinguishing. -/
theorem isDistinguishing_minkowski2 : IsDistinguishing minkowskiTimeOrientation2 :=
  isStronglyCausal_minkowski2.isDistinguishing

/-- `2`-dimensional Minkowski space is chronological. -/
theorem isChronological_minkowski2 : IsChronological minkowskiTimeOrientation2 :=
  isDistinguishing_minkowski2.isChronological

/-- Constant-time slices `{p : ℝ × ℝ | p.2 = t₀}` in `2`D Minkowski space are acausal. -/
theorem isAcausal_minkowski2_slice (t₀ : ℝ) :
    IsAcausal minkowskiTimeOrientation2 {p : ℝ × ℝ | p.2 = t₀} := fun γ a b hγ ha hb ↦ by
  have hlt :=
    minkowski_snd_isCauchyTimeFunction.isTimeFunction.strictMono_of_isLipFutureCausalCurveOn
      hγ.isLipFutureCausalCurveOn (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le) hγ.lt
  change (γ a).2 < (γ b).2 at hlt; change (γ a).2 = t₀ at ha; change (γ b).2 = t₀ at hb; linarith

/-- Constant-time slices `{p : ℝ × ℝ | p.2 = t₀}` in `2`D Minkowski space are achronal. -/
theorem isAchronal_minkowski2_slice (t₀ : ℝ) :
    IsAchronal minkowskiTimeOrientation2 {p : ℝ × ℝ | p.2 = t₀} :=
  (isAcausal_minkowski2_slice t₀).isAchronal

/-- Exact Lorentzian arc length of the segment `[0, 1]` from `p` to `q` in `2`D Minkowski space. -/
theorem lorentzianELength_minkowski2_segment (p q : ℝ × ℝ) :
    lorentzianELength minkowskiMetric2 (fun s : ℝ ↦ p + s • (q - p)) 0 1 =
      ENNReal.ofReal (Real.sqrt ((q.2 - p.2) ^ 2 - (q.1 - p.1) ^ 2)) := by
  have hfun : ∀ t : ℝ, -(minkowskiMetric2 (p + t • (q - p))
      (curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ p + s • (q - p)) t)
      (curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ p + s • (q - p)) t)) =
      (q.2 - p.2) ^ 2 - (q.1 - p.1) ^ 2 := fun t ↦ by
    have hd : deriv (fun s : ℝ ↦ p + s • (q - p)) t = q - p :=
      (by simpa using ((hasDerivAt_id' t).smul_const (q - p)).const_add p :
        HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t).deriv
    rw [minkowskiMetric2_apply, curveVelocity_eq_deriv, hd]
    simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [lorentzianELength_def]; simp_rw [hfun]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Positive time-separation lower bound in `2`-dimensional Minkowski space. -/
theorem le_timeSeparation_minkowski2 (p q : ℝ × ℝ) (hle : |q.1 - p.1| ≤ q.2 - p.2) :
    ENNReal.ofReal (Real.sqrt ((q.2 - p.2) ^ 2 - (q.1 - p.1) ^ 2)) ≤
      timeSeparation minkowskiTimeOrientation2 p q := by
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [← lorentzianELength_minkowski2_segment p q]
    exact le_timeSeparation (minkowski2_line_causal hle hpq) (by simp) (by simp)

/-- Null-separated points in `2`-dimensional Minkowski space have zero time separation. -/
theorem timeSeparation_minkowski2_null_eq_zero (p q : ℝ × ℝ) (hnull : |q.1 - p.1| = q.2 - p.2) :
    timeSeparation minkowskiTimeOrientation2 p q = 0 := by
  by_contra hne
  have hlt := timeSeparation_pos_iff_chronoLt.mp (pos_iff_ne_zero.mpr hne)
  rw [chronoLt_minkowski2_iff] at hlt; linarith

end MinkowskiWitnesses

end PaperLib.LorentzianSpacetime

end
