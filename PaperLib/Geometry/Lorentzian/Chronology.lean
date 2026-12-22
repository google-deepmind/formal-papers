/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CausalGeometry
public import PaperLib.Geometry.Lorentzian.LipschitzCausal
public import PaperLib.Geometry.Lorentzian.TimeFunction

/-!
# Chronological Curves, Chronological Futures and Pasts, and Openness

This module develops piecewise-smooth future-pointing timelike curves, the global and relative
chronological relations `≪` and `≪_U`, chronological futures and pasts, time-orientation
reversal duality, and the openness of chronological futures and pasts on time-oriented smooth
Lorentzian manifolds under standard Lean axioms.

## Main declarations

* `Manifold.IsFutureTimelikeCurveOn`, `Manifold.IsFutureTimelikeCurveOnIn`: piecewise-smooth
  future-pointing timelike curves on `[a, b]` and confined to `U ⊆ X`.
* `Manifold.ChronoLt`, `Manifold.ChronoLtIn`, `Manifold.chronoFuture`, `Manifold.chronoPast`,
  `Manifold.chronoFutureIn`, `Manifold.chronoPastIn`, `Manifold.chronoFutureSet`,
  `Manifold.chronoPastSet`: chronological relations, futures, and pasts.
* `Manifold.reverseTimeOrientation`, `Manifold.isLipPastCausalCurveOn_iff_reverseTimeOrientation`,
  `Manifold.isTimeFunction_reverseTimeOrientation_neg`,
  `Manifold.chronoLtIn_reverseTimeOrientation_iff`,
  `Manifold.chronoLt_reverseTimeOrientation_iff`: time-orientation reversal duality.
* `Manifold.isOpen_chronoFutureIn`, `Manifold.isOpen_chronoPastIn`, `Manifold.isOpen_chronoFuture`,
  `Manifold.isOpen_chronoPast`, `Manifold.isOpen_chronoFutureSet`, `Manifold.isOpen_chronoPastSet`:
  openness of chronological futures and pasts.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Piecewise-Smooth Future-Timelike Curves and Chronological Relation -/

section ChronologyDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- A curve `γ : ℝ → X` is **piecewise-smooth future-pointing timelike on `[a, b]`** if there is a
finite strict partition `a = t₀ < t₁ < ... < t_{k+1} = b` such that on every closed subinterval
`[tᵢ, tᵢ₊₁]`, `γ` is smooth and its within-interval velocity is future-pointing timelike. -/
abbrev IsFutureTimelikeCurveOn (τ_or : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) : Prop :=
  Lorentzian.IsPiecewiseFutureTimelikeOn τ_or γ a b

theorem isFutureTimelikeCurveOn_def (τ_or : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsFutureTimelikeCurveOn τ_or γ a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (p i.castSucc) (p i.succ))) ∧
          ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsFutureTimelikeVector τ_or (γ t)
              (curveVelocityWithin I γ (Icc (p i.castSucc) (p i.succ)) t) :=
  Lorentzian.isPiecewiseFutureTimelikeOn_def τ_or γ a b

theorem isFutureTimelikeCurveOn_iff (τ_or : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsFutureTimelikeCurveOn τ_or γ a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (p i.castSucc) (p i.succ))) ∧
          ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsFutureTimelikeVector τ_or (γ t)
              (curveVelocityWithin I γ (Icc (p i.castSucc) (p i.succ)) t) :=
  Lorentzian.isPiecewiseFutureTimelikeOn_iff τ_or γ a b

/-- A smooth curve on `[a, b]` (`a < b`) whose within-interval velocity is everywhere
future-pointing timelike is a one-piece future-pointing timelike curve on `[a, b]`. -/
theorem IsFutureTimelikeCurveOn.of_contMDiffOn {τ_or : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b,
      IsFutureTimelikeVector τ_or (γ t) (curveVelocityWithin I γ (Icc a b) t)) :
    IsFutureTimelikeCurveOn τ_or γ a b :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.of_contMDiffOn hab hγ hvel

/-- Induction over the smooth future-timelike pieces of a piecewise-smooth future-timelike
curve. -/
theorem IsFutureTimelikeCurveOn.induction_on {τ_or : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    {P : ℝ → ℝ → Prop} (h : IsFutureTimelikeCurveOn τ_or γ a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v) →
      (∀ t ∈ Icc u v, IsFutureTimelikeVector τ_or (γ t) (curveVelocityWithin I γ (Icc u v) t)) →
      P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.induction_on h single join

/-- Every piecewise-smooth future-timelike curve on `[a, b]` is a future-pointing causal curve on
`[a, b]`. -/
theorem IsFutureTimelikeCurveOn.isFutureCausalCurveOn {τ_or : TimeOrientation g} {γ : ℝ → X}
    {a b : ℝ} (h : IsFutureTimelikeCurveOn τ_or γ a b) :
    IsFutureCausalCurveOn τ_or γ a b :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.isFutureCausalCurveOn h

/-- A piecewise-smooth future-timelike curve on `[a, b]` satisfies `a < b`. -/
theorem IsFutureTimelikeCurveOn.lt {τ_or : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsFutureTimelikeCurveOn τ_or γ a b) : a < b :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.lt h

/-- Every piecewise-smooth future-timelike curve on `[a, b]` is continuous on `[a, b]`. -/
theorem IsFutureTimelikeCurveOn.continuousOn {τ_or : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsFutureTimelikeCurveOn τ_or γ a b) : ContinuousOn γ (Icc a b) :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.continuousOn h

/-- Every piecewise-smooth future-timelike curve on `[a, b]` is a locally Lipschitz future-pointing
causal curve on `[a, b]`. -/
theorem IsFutureTimelikeCurveOn.isLipFutureCausalCurveOn {τ_or : TimeOrientation g} {γ : ℝ → X}
    {a b : ℝ} (h : IsFutureTimelikeCurveOn τ_or γ a b) :
    IsLipFutureCausalCurveOn τ_or γ a b :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.isLipFutureCausalCurveOn h

/-- A globally smooth future-pointing timelike curve restricts to a piecewise-smooth
future-timelike curve on every nondegenerate compact interval `[a, b]`. -/
theorem IsFutureTimelikeCurve.isFutureTimelikeCurveOn {τ_or : TimeOrientation g} {γ : ℝ → X}
    (hγ : IsFutureTimelikeCurve τ_or γ) {a b : ℝ} (hab : a < b) :
    IsFutureTimelikeCurveOn τ_or γ a b :=
  Lorentzian.IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn hγ hab

/-- Concatenation of piecewise-smooth future-timelike curves on `[a, b]` and `[b, c]`. -/
theorem IsFutureTimelikeCurveOn.trans {τ_or : TimeOrientation g} {γ : ℝ → X} {a b c : ℝ}
    (h : IsFutureTimelikeCurveOn τ_or γ a b) (h' : IsFutureTimelikeCurveOn τ_or γ b c) :
    IsFutureTimelikeCurveOn τ_or γ a c :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.trans h h'

/-- Restriction of a piecewise-smooth future-timelike curve to a subinterval `[s, t] ⊆ [a, b]`. -/
theorem IsFutureTimelikeCurveOn.mono {τ_or : TimeOrientation g} {γ : ℝ → X} {a b s t : ℝ}
    (h : IsFutureTimelikeCurveOn τ_or γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsFutureTimelikeCurveOn τ_or γ s t :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.mono h has hst htb

/-- Congruence of piecewise-smooth future-timelike curves under `EqOn` on `[a, b]`. -/
theorem IsFutureTimelikeCurveOn.congr {τ_or : TimeOrientation g} {γ δ : ℝ → X} {a b : ℝ}
    (h : IsFutureTimelikeCurveOn τ_or γ a b) (he : EqOn δ γ (Icc a b)) :
    IsFutureTimelikeCurveOn τ_or δ a b :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.congr h he

/-- Parameter translation `t ↦ γ (t + c)` preserves piecewise-smooth future-timelike curves. -/
theorem IsFutureTimelikeCurveOn.comp_add_const {τ_or : TimeOrientation g} {γ : ℝ → X}
    {a b c : ℝ} (h : IsFutureTimelikeCurveOn τ_or γ a b) :
    IsFutureTimelikeCurveOn τ_or (fun t ↦ γ (t + c)) (a - c) (b - c) :=
  Lorentzian.IsPiecewiseFutureTimelikeOn.comp_add_const h

/-- A curve `γ : ℝ → X` is **piecewise-smooth future-timelike on `[a, b]` inside `U`** if it is
piecewise-smooth future-timelike on `[a, b]` and maps `[a, b]` into `U`. -/
def IsFutureTimelikeCurveOnIn (τ_or : TimeOrientation g) (U : Set X) (γ : ℝ → X) (a b : ℝ) : Prop :=
  Lorentzian.IsPiecewiseFutureTimelikeOn τ_or γ a b ∧ MapsTo γ (Icc a b) U

theorem isFutureTimelikeCurveOnIn_def (τ_or : TimeOrientation g) (U : Set X) (γ : ℝ → X)
    (a b : ℝ) : IsFutureTimelikeCurveOnIn τ_or U γ a b ↔
      IsFutureTimelikeCurveOn τ_or γ a b ∧ MapsTo γ (Icc a b) U := Iff.rfl

theorem isFutureTimelikeCurveOnIn_iff (τ_or : TimeOrientation g) (U : Set X) (γ : ℝ → X)
    (a b : ℝ) : IsFutureTimelikeCurveOnIn τ_or U γ a b ↔
      IsFutureTimelikeCurveOn τ_or γ a b ∧ MapsTo γ (Icc a b) U := Iff.rfl

theorem IsFutureTimelikeCurveOnIn.isFutureTimelikeCurveOn {τ_or : TimeOrientation g} {U : Set X}
    {γ : ℝ → X} {a b : ℝ} (h : IsFutureTimelikeCurveOnIn τ_or U γ a b) :
    IsFutureTimelikeCurveOn τ_or γ a b := h.1

theorem IsFutureTimelikeCurveOnIn.mapsTo {τ_or : TimeOrientation g} {U : Set X} {γ : ℝ → X}
    {a b : ℝ} (h : IsFutureTimelikeCurveOnIn τ_or U γ a b) : MapsTo γ (Icc a b) U := h.2

theorem IsFutureTimelikeCurveOnIn.mono_set {τ_or : TimeOrientation g} {U V : Set X} {γ : ℝ → X}
    {a b : ℝ} (h : IsFutureTimelikeCurveOnIn τ_or U γ a b) (hUV : U ⊆ V) :
    IsFutureTimelikeCurveOnIn τ_or V γ a b := ⟨h.1, h.2.mono_right hUV⟩

@[simp, grind =]
theorem IsFutureTimelikeCurveOnIn.univ_iff (τ_or : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsFutureTimelikeCurveOnIn τ_or univ γ a b ↔ IsFutureTimelikeCurveOn τ_or γ a b :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, mapsTo_univ _ _⟩⟩

private theorem exists_isFutureTimelikeCurveOnIn_concat {τ_or : TimeOrientation g} {U : Set X}
    {γ₁ γ₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsFutureTimelikeCurveOnIn τ_or U γ₁ a₁ b₁)
    (h₂ : IsFutureTimelikeCurveOnIn τ_or U γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ (γ : ℝ → X) (a b : ℝ),
      IsFutureTimelikeCurveOnIn τ_or U γ a b ∧ γ a = γ₁ a₁ ∧ γ b = γ₂ b₂ := by
  classical
  set shift : ℝ := a₂ - b₁
  set γ₂' : ℝ → X := fun t ↦ γ₂ (t + shift)
  have h₂' : IsFutureTimelikeCurveOn τ_or γ₂' b₁ (b₂ - shift) := by
    have htmp := h₂.1.comp_add_const (c := shift)
    rwa [show a₂ - shift = b₁ by dsimp only [shift]; ring] at htmp
  set γ : ℝ → X := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
  have hγ₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hγ₂ : EqOn γ γ₂' (Icc b₁ (b₂ - shift)) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [γ, le_rfl, ↓reduceIte, γ₂', shift, add_sub_cancel]; exact hjoin
    · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim
  refine ⟨γ, a₁, b₂ - shift, ⟨(h₁.1.congr hγ₁).trans (h₂'.congr hγ₂), fun t ht ↦ ?_⟩,
    hγ₁ (left_mem_Icc.mpr h₁.1.lt.le), ?_⟩
  · rcases le_or_gt t b₁ with htb | hbt
    · rw [hγ₁ ⟨ht.1, htb⟩]; exact h₁.2 ⟨ht.1, htb⟩
    · rw [hγ₂ ⟨hbt.le, ht.2⟩]
      exact h₂.2 ⟨by dsimp only [shift]; linarith, by dsimp only [shift] at ht ⊢; linarith [ht.2]⟩
  · simpa only [γ₂', shift, sub_add_cancel] using hγ₂ (right_mem_Icc.mpr h₂'.lt.le)

/-- The **chronological relation** `ChronoLt τ_or x y` (`x ≪ y`) holds if there is a
piecewise-smooth future-pointing timelike curve on some `[a, b]` from `x` to `y`. -/
abbrev ChronoLt (τ_or : TimeOrientation g) (x y : X) : Prop :=
  Lorentzian.ChronoLt τ_or x y

theorem chronoLt_def (τ_or : TimeOrientation g) (x y : X) : ChronoLt τ_or x y ↔
    ∃ (γ : ℝ → X) (a b : ℝ), IsFutureTimelikeCurveOn τ_or γ a b ∧ γ a = x ∧ γ b = y :=
  Lorentzian.chronoLt_def τ_or x y

theorem chronoLt_iff (τ_or : TimeOrientation g) (x y : X) : ChronoLt τ_or x y ↔
    ∃ (γ : ℝ → X) (a b : ℝ), IsFutureTimelikeCurveOn τ_or γ a b ∧ γ a = x ∧ γ b = y :=
  Lorentzian.chronoLt_iff τ_or x y

/-- The **relative chronological relation** `ChronoLtIn τ_or U x y` (`x ≪_U y`) holds if there is a
piecewise-smooth future-pointing timelike curve in `U` from `x` to `y`. -/
def ChronoLtIn (τ_or : TimeOrientation g) (U : Set X) (x y : X) : Prop :=
  ∃ (γ : ℝ → X) (a b : ℝ), IsFutureTimelikeCurveOnIn τ_or U γ a b ∧ γ a = x ∧ γ b = y

theorem chronoLtIn_def (τ_or : TimeOrientation g) (U : Set X) (x y : X) : ChronoLtIn τ_or U x y ↔
    ∃ (γ : ℝ → X) (a b : ℝ), IsFutureTimelikeCurveOnIn τ_or U γ a b ∧ γ a = x ∧ γ b = y := Iff.rfl

theorem chronoLtIn_iff (τ_or : TimeOrientation g) (U : Set X) (x y : X) : ChronoLtIn τ_or U x y ↔
    ∃ (γ : ℝ → X) (a b : ℝ), IsFutureTimelikeCurveOnIn τ_or U γ a b ∧ γ a = x ∧ γ b = y := Iff.rfl

theorem ChronoLtIn.chronoLt {τ_or : TimeOrientation g} {U : Set X} {x y : X}
    (h : ChronoLtIn τ_or U x y) : ChronoLt τ_or x y :=
  let ⟨γ, a, b, hγ, ha, hb⟩ := h; (chronoLt_iff τ_or x y).mpr ⟨γ, a, b, hγ.1, ha, hb⟩

theorem ChronoLtIn.mono_set {τ_or : TimeOrientation g} {U V : Set X} {x y : X}
    (h : ChronoLtIn τ_or U x y) (hUV : U ⊆ V) : ChronoLtIn τ_or V x y :=
  let ⟨γ, a, b, hγ, ha, hb⟩ := h; ⟨γ, a, b, hγ.mono_set hUV, ha, hb⟩

@[simp, grind =]
theorem chronoLtIn_univ_iff (τ_or : TimeOrientation g) (x y : X) :
    ChronoLtIn τ_or univ x y ↔ ChronoLt τ_or x y :=
  ⟨ChronoLtIn.chronoLt, fun h ↦
    let ⟨γ, a, b, hγ, ha, hb⟩ := (chronoLt_iff τ_or x y).mp h
    ⟨γ, a, b, ⟨hγ, mapsTo_univ _ _⟩, ha, hb⟩⟩

/-- Transitivity of the relative chronological relation `ChronoLtIn`. -/
theorem ChronoLtIn.trans {τ_or : TimeOrientation g} {U : Set X} {x y z : X}
    (hxy : ChronoLtIn τ_or U x y) (hyz : ChronoLtIn τ_or U y z) : ChronoLtIn τ_or U x z := by
  obtain ⟨γ₁, a₁, b₁, h₁, rfl, h₁b⟩ := hxy
  obtain ⟨γ₂, a₂, b₂, h₂, h₂a, rfl⟩ := hyz
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := exists_isFutureTimelikeCurveOnIn_concat h₁ h₂ (h₁b.trans h₂a.symm)
  exact ⟨γ, a, b, hγ, ha, hb⟩

/-- Transitivity of the chronological relation `ChronoLt`. -/
theorem ChronoLt.trans {τ_or : TimeOrientation g} {x y z : X}
    (hxy : ChronoLt τ_or x y) (hyz : ChronoLt τ_or y z) : ChronoLt τ_or x z :=
  Lorentzian.ChronoLt.trans hxy hyz

/-- Every chronologically related pair is causally related (`x ≪ y → x ≤ y`). -/
theorem ChronoLt.causalLe {τ_or : TimeOrientation g} {x y : X} (h : ChronoLt τ_or x y) :
    CausalLe τ_or x y :=
  Lorentzian.ChronoLt.causalLe h

/-- Every chronologically related pair is Lipschitz causally related. -/
theorem ChronoLt.lipCausalLe {τ_or : TimeOrientation g} {x y : X} (h : ChronoLt τ_or x y) :
    LipCausalLe τ_or x y :=
  Lorentzian.ChronoLt.lipCausalLe h

/-- Every time function strictly increases across chronological pairs (`x ≪ y → τ x < τ y`). -/
theorem IsTimeFunction.lt_of_chronoLt {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) {x y : X} (hxy : ChronoLt τ_or x y) : τ x < τ y := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := (chronoLt_iff τ_or x y).mp hxy
  exact hτ.strictMono_of_isLipFutureCausalCurveOn hγ.isFutureCausalCurveOn.isLipFutureCausalCurveOn
    (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le) hγ.lt

/-- The **chronological future** `I⁺(x)` of a point `x : X`. -/
abbrev chronoFuture (τ_or : TimeOrientation g) (x : X) : Set X :=
  Lorentzian.chronoFuture τ_or x

/-- The **chronological past** `I⁻(x)` of a point `x : X`. -/
abbrev chronoPast (τ_or : TimeOrientation g) (x : X) : Set X :=
  Lorentzian.chronoPast τ_or x

/-- The **relative chronological future** `I⁺(x, U)` of `x` inside `U`. -/
def chronoFutureIn (τ_or : TimeOrientation g) (U : Set X) (x : X) : Set X :=
  {y | ChronoLtIn τ_or U x y}

/-- The **relative chronological past** `I⁻(x, U)` of `x` inside `U`. -/
def chronoPastIn (τ_or : TimeOrientation g) (U : Set X) (x : X) : Set X :=
  {y | ChronoLtIn τ_or U y x}

/-- The **chronological future** `I⁺(S)` of a subset `S ⊆ X`. -/
abbrev chronoFutureSet (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  Lorentzian.chronoFutureSet τ_or S

/-- The **chronological past** `I⁻(S)` of a subset `S ⊆ X`. -/
abbrev chronoPastSet (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  Lorentzian.chronoPastSet τ_or S

theorem chronoFuture_def (τ_or : TimeOrientation g) (x : X) :
    chronoFuture τ_or x = {y | ChronoLt τ_or x y} :=
  Lorentzian.chronoFuture_def τ_or x

theorem chronoPast_def (τ_or : TimeOrientation g) (x : X) :
    chronoPast τ_or x = {y | ChronoLt τ_or y x} :=
  Lorentzian.chronoPast_def τ_or x

theorem chronoFutureIn_def (τ_or : TimeOrientation g) (U : Set X) (x : X) :
    chronoFutureIn τ_or U x = {y | ChronoLtIn τ_or U x y} := by rfl

theorem chronoPastIn_def (τ_or : TimeOrientation g) (U : Set X) (x : X) :
    chronoPastIn τ_or U x = {y | ChronoLtIn τ_or U y x} := by rfl

theorem chronoFutureSet_def (τ_or : TimeOrientation g) (S : Set X) :
    chronoFutureSet τ_or S = {y | ∃ x ∈ S, ChronoLt τ_or x y} := by
  ext y; simp only [Lorentzian.mem_chronoFutureSet_iff, mem_ofPred_eq]

theorem chronoPastSet_def (τ_or : TimeOrientation g) (S : Set X) :
    chronoPastSet τ_or S = {y | ∃ x ∈ S, ChronoLt τ_or y x} := by
  ext y; simp only [Lorentzian.mem_chronoPastSet_iff, mem_ofPred_eq]

@[grind =]
theorem mem_chronoFuture_iff (τ_or : TimeOrientation g) (x y : X) :
    y ∈ chronoFuture τ_or x ↔ ChronoLt τ_or x y :=
  Lorentzian.mem_chronoFuture_iff τ_or x y

@[grind =]
theorem mem_chronoPast_iff (τ_or : TimeOrientation g) (x y : X) :
    y ∈ chronoPast τ_or x ↔ ChronoLt τ_or y x :=
  Lorentzian.mem_chronoPast_iff τ_or x y

@[simp, grind =]
theorem mem_chronoFutureIn_iff (τ_or : TimeOrientation g) (U : Set X) (x y : X) :
    y ∈ chronoFutureIn τ_or U x ↔ ChronoLtIn τ_or U x y := Iff.rfl

@[simp, grind =]
theorem mem_chronoPastIn_iff (τ_or : TimeOrientation g) (U : Set X) (x y : X) :
    y ∈ chronoPastIn τ_or U x ↔ ChronoLtIn τ_or U y x := Iff.rfl

@[simp, grind =]
theorem mem_chronoFutureSet_iff (τ_or : TimeOrientation g) (S : Set X) (y : X) :
    y ∈ chronoFutureSet τ_or S ↔ ∃ x ∈ S, ChronoLt τ_or x y :=
  Lorentzian.mem_chronoFutureSet_iff τ_or S y

@[simp, grind =]
theorem mem_chronoPastSet_iff (τ_or : TimeOrientation g) (S : Set X) (y : X) :
    y ∈ chronoPastSet τ_or S ↔ ∃ x ∈ S, ChronoLt τ_or y x :=
  Lorentzian.mem_chronoPastSet_iff τ_or S y

@[simp]
theorem chronoFutureIn_univ (τ_or : TimeOrientation g) (x : X) :
    chronoFutureIn τ_or univ x = chronoFuture τ_or x := by ext y; simp

@[simp]
theorem chronoPastIn_univ (τ_or : TimeOrientation g) (x : X) :
    chronoPastIn τ_or univ x = chronoPast τ_or x := by ext y; simp

theorem chronoFutureIn_mono (τ_or : TimeOrientation g) {U V : Set X} (hUV : U ⊆ V) (x : X) :
    chronoFutureIn τ_or U x ⊆ chronoFutureIn τ_or V x := fun _ hy ↦ hy.mono_set hUV

theorem chronoPastIn_mono (τ_or : TimeOrientation g) {U V : Set X} (hUV : U ⊆ V) (x : X) :
    chronoPastIn τ_or U x ⊆ chronoPastIn τ_or V x := fun _ hy ↦ hy.mono_set hUV

theorem chronoFutureSet_mono (τ_or : TimeOrientation g) {S T : Set X} (hST : S ⊆ T) :
    chronoFutureSet τ_or S ⊆ chronoFutureSet τ_or T :=
  Lorentzian.chronoFutureSet_mono τ_or hST

theorem chronoPastSet_mono (τ_or : TimeOrientation g) {S T : Set X} (hST : S ⊆ T) :
    chronoPastSet τ_or S ⊆ chronoPastSet τ_or T :=
  Lorentzian.chronoPastSet_mono τ_or hST

theorem chronoFutureSet_eq_biUnion (τ_or : TimeOrientation g) (S : Set X) :
    chronoFutureSet τ_or S = ⋃ x ∈ S, chronoFuture τ_or x :=
  Lorentzian.chronoFutureSet_def τ_or S

theorem chronoPastSet_eq_biUnion (τ_or : TimeOrientation g) (S : Set X) :
    chronoPastSet τ_or S = ⋃ x ∈ S, chronoPast τ_or x :=
  Lorentzian.chronoPastSet_def τ_or S

/-! ### 2. Time-Orientation Reversal Duality -/

/-- The **reversed time orientation** `reverseTimeOrientation τ_or`, obtained by negating the
smooth timelike vector field `τ_or.timeField`. -/
abbrev reverseTimeOrientation (τ_or : TimeOrientation g) : TimeOrientation g :=
  Lorentzian.reverseTimeOrientation τ_or

theorem reverseTimeOrientation_apply (τ_or : TimeOrientation g) (x : X) :
    reverseTimeOrientation τ_or x = -τ_or x :=
  Lorentzian.reverseTimeOrientation_apply τ_or x

theorem isFutureTimelikeVector_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (x : X)
    (v : TangentSpace I x) :
    IsFutureTimelikeVector (reverseTimeOrientation τ_or) x v ↔
      IsFutureTimelikeVector τ_or x (-v) :=
  Lorentzian.isFutureTimelikeVector_reverse_iff τ_or x v

theorem isFutureCausalVector_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (x : X)
    (v : TangentSpace I x) :
    IsFutureCausalVector (reverseTimeOrientation τ_or) x v ↔
      IsFutureCausalVector τ_or x (-v) :=
  Lorentzian.isFutureCausalVector_reverse_iff τ_or x v

theorem isLipPastCausalCurveOn_iff_reverseTimeOrientation (τ_or : TimeOrientation g)
    (η : ℝ → X) (a b : ℝ) :
    IsLipPastCausalCurveOn τ_or η a b ↔
      IsLipFutureCausalCurveOn (reverseTimeOrientation τ_or) η a b := by
  simp only [isLipPastCausalCurveOn_iff, isLipFutureCausalCurveOn_iff,
    isFutureCausalVector_reverseTimeOrientation_iff]

/-- Reversing parameter and time orientation maps a locally Lipschitz future-pointing causal curve
on `[a, b]` to a locally Lipschitz future-pointing causal curve for `reverseTimeOrientation`. -/
theorem isLipFutureCausalCurveOn_reverse_reverseTimeOrientation {τ_or : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsLipFutureCausalCurveOn τ_or γ a b) :
    IsLipFutureCausalCurveOn (reverseTimeOrientation τ_or) (fun t ↦ γ (a + b - t)) a b := by
  have hr := h.reverse
  rw [isLipPastCausalCurveOn_iff] at hr
  rw [isLipFutureCausalCurveOn_iff]
  exact ⟨hr.1, hr.2.1, hr.2.2.mono fun _ ⟨hmd, hfc⟩ ↦
    ⟨hmd, (isFutureCausalVector_reverseTimeOrientation_iff τ_or _ _).mpr hfc⟩⟩

/-- Negating a time function yields a time function for the reversed time orientation. -/
theorem isTimeFunction_reverseTimeOrientation_neg {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) : IsTimeFunction (reverseTimeOrientation τ_or) (-τ) := by
  rw [isTimeFunction_iff]
  refine ⟨hτ.continuous.neg, fun p q hpq hpq_ne ↦ ?_⟩
  rcases (lipCausalLe_iff _ p q).mp hpq with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact (hpq_ne rfl).elim
  · have hpast := (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or γ a b).mpr hγ
    have hqp : LipCausalLe τ_or (γ b) (γ a) :=
      (lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨_, a, b, hpast.reverse, by simp, by simp⟩)
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using hτ.lt_of_lipCausalLe_ne hqp hpq_ne.symm

@[simp]
theorem chronoLtIn_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (U : Set X) (x y : X) :
    ChronoLtIn (reverseTimeOrientation τ_or) U x y ↔ ChronoLtIn τ_or U y x := by
  have hfwd : ∀ (τ' : TimeOrientation g) {p q : X},
      ChronoLtIn τ' U p q → ChronoLtIn (reverseTimeOrientation τ') U q p := by
    rintro τ' p q ⟨γ, a, b, ⟨hγ, hmaps⟩, rfl, rfl⟩
    refine ⟨fun t ↦ γ (a + b - t), a, b, ⟨hγ.reverse, fun t ht ↦ hmaps ⟨by linarith [ht.2],
      by linarith [ht.1]⟩⟩, by simp, by simp⟩
  refine ⟨fun h ↦ ?_, hfwd τ_or⟩
  have h1 := hfwd (reverseTimeOrientation τ_or) h
  dsimp only [reverseTimeOrientation] at h1
  rwa [Lorentzian.reverseTimeOrientation_involutive] at h1

theorem chronoLt_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (x y : X) :
    ChronoLt (reverseTimeOrientation τ_or) x y ↔ ChronoLt τ_or y x :=
  Lorentzian.chronoLt_reverse_iff τ_or x y

end ChronologyDefs

/-! ### 3. Openness of Chronological Futures and Pasts -/

section ChronologyOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

private def chartTimeField (τ_or : TimeOrientation g) (p₀ : X) (z : E) : E :=
  (trivializationAt E (TangentSpace I) p₀
    ⟨(extChartAt I p₀).symm z, τ_or ((extChartAt I p₀).symm z)⟩).2

private theorem continuousOn_chartTimeField (τ_or : TimeOrientation g) (p₀ : X) :
    ContinuousOn (chartTimeField τ_or p₀) (extChartAt I p₀).target := by
  intro z hz
  let triv := trivializationAt E (TangentSpace I) p₀
  have hy_src : (extChartAt I p₀).symm z ∈ (chartAt H p₀).source := by
    simpa [extChartAt_source] using (extChartAt I p₀).map_target hz
  have hmem : TotalSpace.mk' E ((extChartAt I p₀).symm z)
      (τ_or ((extChartAt I p₀).symm z)) ∈ triv.source := by
    rw [triv.mem_source, TangentBundle.trivializationAt_baseSet (I := I) p₀]; exact hy_src
  have hsec : ContinuousWithinAt
      (fun w : E ↦ TotalSpace.mk' E ((extChartAt I p₀).symm w)
        (τ_or ((extChartAt I p₀).symm w))) (extChartAt I p₀).target z :=
    τ_or.contMDiff.continuous.continuousAt.comp_continuousWithinAt
      (continuousOn_extChartAt_symm p₀ z hz)
  exact ContinuousAt.comp_continuousWithinAt (g := fun q : TangentBundle I X ↦ (triv q).2)
    (continuousAt_snd.comp (triv.continuousAt hmem)) hsec

private theorem chartTimeField_symmL (τ_or : TimeOrientation g) (p₀ : X) {z : E}
    (hz : z ∈ (extChartAt I p₀).target) :
    (trivializationAt E (TangentSpace I) p₀).symm ((extChartAt I p₀).symm z)
      (chartTimeField τ_or p₀ z) = τ_or ((extChartAt I p₀).symm z) := by
  let triv := trivializationAt E (TangentSpace I) p₀
  have hy_base : (extChartAt I p₀).symm z ∈ triv.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (I := I) p₀]
    simpa [extChartAt_source] using (extChartAt I p₀).map_target hz
  exact triv.symm_apply_apply_mk hy_base (τ_or ((extChartAt I p₀).symm z))

private theorem isFutureTimelikeCurveOnIn_of_chart_contDiffOn (τ_or : TimeOrientation g)
    {U : Set X} (p₀ : X) {ψ : ℝ → E} {a b : ℝ} (hab : a < b) (hψ : ContDiffOn ℝ ∞ ψ (Icc a b))
    (hmaps : ∀ t ∈ Icc a b, ψ t ∈ (extChartAt I p₀).target ∧ (extChartAt I p₀).symm (ψ t) ∈ U)
    (htl : ∀ t ∈ Icc a b,
      let w := derivWithin ψ (Icc a b) t
      g.chartMetric p₀ (ψ t) w w < 0 ∧
        g.chartMetric p₀ (ψ t) (chartTimeField τ_or p₀ (ψ t)) w < 0) :
    IsFutureTimelikeCurveOnIn τ_or U (fun t ↦ (extChartAt I p₀).symm (ψ t)) a b := by
  let e := extChartAt I p₀
  let triv := trivializationAt E (TangentSpace I) p₀
  let γ : ℝ → X := fun t ↦ e.symm (ψ t)
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) :=
    (contMDiffOn_extChartAt_symm p₀).comp (contMDiffOn_iff_contDiffOn.mpr hψ)
      fun t ht ↦ (hmaps t ht).1
  refine ⟨.of_contMDiffOn hab hγ_sm fun t ht ↦ ?_, fun t ht ↦ (hmaps t ht).2⟩
  have hzt : ψ t ∈ e.target := (hmaps t ht).1
  have hyt_src : γ t ∈ (chartAt H p₀).source := by
    simpa [γ, e, extChartAt_source] using e.map_target hzt
  have hyt_base : γ t ∈ triv.baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) p₀ ▸ hyt_src
  set v : TangentSpace I (γ t) := curveVelocityWithin I γ (Icc a b) t
  have hd_eγ : HasDerivWithinAt (e ∘ γ) (mfderiv I 𝓘(ℝ, E) e (γ t) v) (Icc a b) t :=
    TauCeti.Manifold.hasDerivWithinAt_comp_curve (mdifferentiableAt_extChartAt hyt_src)
      (hasMFDerivWithinAt_curveVelocityWithin (hγ_sm.mdifferentiableOn (by simp) t ht))
  have heq_eγ : EqOn ψ (e ∘ γ) (Icc a b) := fun s hs ↦ (e.right_inv (hmaps s hs).1).symm
  have hw_eq : mfderiv I 𝓘(ℝ, E) e (γ t) v = derivWithin ψ (Icc a b) t :=
    ((hd_eγ.congr heq_eγ (heq_eγ ht)).derivWithin (uniqueDiffOn_Icc hab t ht)).symm
  have hsymm_v : triv.symm (γ t) (derivWithin ψ (Icc a b) t) = v := by
    rw [← hw_eq]
    have hclm : triv.continuousLinearMapAt ℝ (γ t) v = mfderiv I 𝓘(ℝ, E) e (γ t) v :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hyt_src ▸ rfl
    rw [← hclm, ← Trivialization.symmL_apply (R := ℝ) triv hyt_base]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) triv hyt_base v
  obtain ⟨h1, h2⟩ := htl t ht
  rw [g.chartMetric_apply hzt, hsymm_v] at h1
  rw [g.chartMetric_apply hzt, chartTimeField_symmL τ_or p₀ hzt, hsymm_v] at h2
  exact (isFutureTimelikeVector_iff τ_or (γ t) v).mpr ⟨h1, h2⟩

private theorem eventually_chronoLtIn_of_contMDiffOn
    [FiniteDimensional ℝ E] [I.Boundaryless] (τ_or : TimeOrientation g)
    {U : Set X} (hU : IsOpen U) {γ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b,
      IsFutureTimelikeVector τ_or (γ t) (curveVelocityWithin I γ (Icc a b) t))
    (hmaps : MapsTo γ (Icc a b) U) :
    ∀ᶠ y' in 𝓝 (γ b), ChronoLtIn τ_or U (γ a) y' := by
  set y : X := γ b
  let e := extChartAt I y
  let triv := trivializationAt E (TangentSpace I) y
  set z₀ : E := e y
  have hyU : y ∈ U := hmaps (right_mem_Icc.mpr hab.le)
  have hW_nhds : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 z₀ :=
    inter_mem (extChartAt_target_mem_nhds y)
      ((continuousAt_extChartAt_symm y).preimage_mem_nhds
        (hU.mem_nhds (by simpa only [z₀, extChartAt_to_inv] using hyU)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hW_nhds
  have hγ_nhds : γ ⁻¹' (e.source ∩ U) ∩ (e ∘ γ) ⁻¹' Metric.ball z₀ (r / 2) ∈ 𝓝[Icc a b] b := by
    have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
    exact inter_mem ((hsm.continuousOn b hb_mem).preimage_mem_nhdsWithin
        (inter_mem (extChartAt_source_mem_nhds y) (hU.mem_nhds hyU)))
      (((continuousAt_extChartAt y).comp_continuousWithinAt
        (hsm.continuousOn b hb_mem)).preimage_mem_nhdsWithin
        (Metric.ball_mem_nhds z₀ (half_pos hr_pos)))
  obtain ⟨δ_t, hδ_t, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hγ_nhds
  let u : ℝ := max a (b - δ_t / 2)
  have hau : a ≤ u := le_max_left _ _
  have hub : u < b := max_lt hab (by linarith)
  have hu_mem : ∀ t ∈ Icc u b, γ t ∈ e.source ∩ U ∧ e (γ t) ∈ Metric.ball z₀ (r / 2) :=
    fun t ht ↦ hδ_sub ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [le_max_right a (b - δ_t / 2), ht.1]), hau.trans ht.1, ht.2⟩
  suffices h_ub : ∀ᶠ y' in 𝓝 y, ChronoLtIn τ_or U (γ u) y' by
    rcases hau.eq_or_lt with hau_eq | hau_lt
    · rwa [← hau_eq] at h_ub
    · have h_au : ChronoLtIn τ_or U (γ a) (γ u) :=
        ⟨γ, a, u, ⟨(IsFutureTimelikeCurveOn.of_contMDiffOn hab hsm hvel).mono le_rfl hau_lt hub.le,
          hmaps.mono_left (Icc_subset_Icc_right hub.le)⟩, rfl, rfl⟩
      exact h_ub.mono fun y' hy' ↦ h_au.trans hy'
  let ψ : ℝ → E := e ∘ γ
  have hψ_sm : ContDiffOn ℝ ∞ ψ (Icc u b) :=
    contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_extChartAt (x := y)).comp
      (hsm.mono (Icc_subset_Icc_left hau)) fun t ht ↦ by
        simpa only [mem_preimage, ← extChartAt_source (I := I)] using (hu_mem t ht).1.1
  have hψ_deriv_cont : ContinuousOn (derivWithin ψ (Icc u b)) (Icc u b) :=
    hψ_sm.continuousOn_derivWithin (uniqueDiffOn_Icc hub) (by simp)
  have htl0 : ∀ t ∈ Icc u b,
      g.chartMetric y (ψ t) (derivWithin ψ (Icc u b) t) (derivWithin ψ (Icc u b) t) < 0 ∧
      g.chartMetric y (ψ t) (chartTimeField τ_or y (ψ t)) (derivWithin ψ (Icc u b) t) < 0 := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨hau.trans ht.1, ht.2⟩
    have hyt_src : γ t ∈ (chartAt H y).source := by
      simpa [e, extChartAt_source] using (hu_mem t ht).1.1
    have hyt_base : γ t ∈ triv.baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I) y ▸ hyt_src
    have hvel_eq : curveVelocityWithin I γ (Icc u b) t = curveVelocityWithin I γ (Icc a b) t :=
      curveVelocityWithin_subset (Icc_subset_Icc_left hau) (uniqueDiffOn_Icc hub t ht)
        (hsm.mdifferentiableOn (by simp) t ht_ab)
    set v := curveVelocityWithin I γ (Icc u b) t
    obtain ⟨hv_ft1, hv_ft2⟩ := (isFutureTimelikeVector_iff τ_or (γ t) v).mp (hvel_eq ▸ hvel t ht_ab)
    have hd_ψ : HasDerivWithinAt ψ (mfderiv I 𝓘(ℝ, E) e (γ t) v) (Icc u b) t :=
      TauCeti.Manifold.hasDerivWithinAt_comp_curve (mdifferentiableAt_extChartAt hyt_src)
        (hasMFDerivWithinAt_curveVelocityWithin
          ((hsm.mono (Icc_subset_Icc_left hau)).mdifferentiableOn (by simp) t ht))
    have hw_eq : derivWithin ψ (Icc u b) t = mfderiv I 𝓘(ℝ, E) e (γ t) v :=
      hd_ψ.derivWithin (uniqueDiffOn_Icc hub t ht)
    have hsymm_v : triv.symm (γ t) (derivWithin ψ (Icc u b) t) = v := by
      rw [hw_eq]
      have hclm : triv.continuousLinearMapAt ℝ (γ t) v = mfderiv I 𝓘(ℝ, E) e (γ t) v :=
        TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hyt_src ▸ rfl
      rw [← hclm, ← Trivialization.symmL_apply (R := ℝ) triv hyt_base]
      exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) triv hyt_base v
    have hzt_tgt : ψ t ∈ e.target := e.map_source (hu_mem t ht).1.1
    have hleft : e.symm (ψ t) = γ t := e.left_inv (hu_mem t ht).1.1
    refine ⟨?_, ?_⟩
    · rw [g.chartMetric_apply hzt_tgt, hleft, hsymm_v]; exact hv_ft1
    · rw [g.chartMetric_apply hzt_tgt, chartTimeField_symmL τ_or y hzt_tgt, hleft, hsymm_v]
      exact hv_ft2
  let posMap : ℝ × E → E := fun p ↦ ψ p.1 + ((p.1 - u) / (b - u)) • p.2
  let velMap : ℝ × E → E := fun p ↦ derivWithin ψ (Icc u b) p.1 + (b - u)⁻¹ • p.2
  let K_prod : Set (ℝ × E) := Icc u b ×ˢ Metric.closedBall (0 : E) (r / 4)
  have hpos_ball : MapsTo posMap K_prod (Metric.ball z₀ r) := by
    rintro ⟨t, d⟩ ⟨ht, hd⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hψ_dist : ‖ψ t - z₀‖ < r / 2 := by
      have h := (hu_mem t ht).2; rwa [Metric.mem_ball, dist_eq_norm] at h
    have hd_norm : ‖d‖ ≤ r / 4 := by simpa [Metric.mem_closedBall] using hd
    have hcoef_nn : 0 ≤ (t - u) / (b - u) := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hub).le
    have hcoef_le : (t - u) / (b - u) ≤ 1 :=
      (div_le_one (sub_pos.mpr hub)).mpr (sub_le_sub_right ht.2 u)
    calc ‖ψ t + ((t - u) / (b - u)) • d - z₀‖
        = ‖(ψ t - z₀) + ((t - u) / (b - u)) • d‖ := by abel_nf
      _ ≤ ‖ψ t - z₀‖ + ‖((t - u) / (b - u)) • d‖ := norm_add_le _ _
      _ = ‖ψ t - z₀‖ + ((t - u) / (b - u)) * ‖d‖ := by
          rw [norm_smul, Real.norm_of_nonneg hcoef_nn]
      _ ≤ ‖ψ t - z₀‖ + 1 * (r / 4) := by gcongr
      _ < r := by linarith
  have hpos_maps : MapsTo posMap K_prod e.target := fun p hp ↦ (hr_sub (hpos_ball hp)).1
  have hfst_maps : MapsTo Prod.fst K_prod (Icc u b) := fun _ hp ↦ (mem_prod.mp hp).1
  have hpos_cont : ContinuousOn posMap K_prod :=
    (hψ_sm.continuousOn.comp continuousOn_fst hfst_maps).add
      (((continuous_fst.sub continuous_const).div_const (b - u)).continuousOn.smul
        continuousOn_snd)
  have hvel_cont : ContinuousOn velMap K_prod :=
    (hψ_deriv_cont.comp continuousOn_fst hfst_maps).add (continuousOn_const.smul continuousOn_snd)
  have hB_cont : ContinuousOn (fun p : ℝ × E ↦ g.chartMetric y (posMap p)) K_prod :=
    (g.contDiffOn_chartMetric y).continuousOn.comp hpos_cont hpos_maps
  have hT_cont : ContinuousOn (fun p : ℝ × E ↦ chartTimeField τ_or y (posMap p)) K_prod :=
    (continuousOn_chartTimeField τ_or y).comp hpos_cont hpos_maps
  let F₁ : ℝ × E → ℝ := fun p ↦ g.chartMetric y (posMap p) (velMap p) (velMap p)
  let F₂ : ℝ × E → ℝ := fun p ↦
    g.chartMetric y (posMap p) (chartTimeField τ_or y (posMap p)) (velMap p)
  have hF_max_cont : ContinuousOn (fun p : ℝ × E ↦ max (F₁ p) (F₂ p)) K_prod :=
    ((hB_cont.clm_apply hvel_cont).clm_apply hvel_cont).sup
      ((hB_cont.clm_apply hT_cont).clm_apply hvel_cont)
  have h_open_sub : ∃ δ_d > 0, δ_d ≤ r / 4 ∧
      ∀ t ∈ Icc u b, ∀ d : E, ‖d‖ < δ_d → F₁ (t, d) < 0 ∧ F₂ (t, d) < 0 := by
    have hK_comp : IsCompact K_prod := isCompact_Icc.prod (isCompact_closedBall 0 (r / 4))
    let Z : Set (ℝ × E) := {p ∈ K_prod | 0 ≤ max (F₁ p) (F₂ p)}
    have hZ_comp : IsCompact Z := hK_comp.of_isClosed_subset
      (hF_max_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Ici) fun _ hp ↦ hp.1
    have h0_not_mem : (0 : E) ∉ Prod.snd '' Z := by
      rintro ⟨⟨t, d⟩, ⟨⟨ht, _⟩, hmax⟩, hd0⟩
      dsimp only at hd0; subst hd0
      have h0_pos : posMap (t, 0) = ψ t := by simp [posMap]
      have h0_vel : velMap (t, 0) = derivWithin ψ (Icc u b) t := by simp [velMap]
      have hlt : max (F₁ (t, 0)) (F₂ (t, 0)) < 0 :=
        max_lt (by simpa only [F₁, h0_pos, h0_vel] using (htl0 t ht).1)
          (by simpa only [F₂, h0_pos, h0_vel] using (htl0 t ht).2)
      linarith
    obtain ⟨δ₁, hδ₁, hball_disj⟩ := Metric.mem_nhds_iff.mp
      ((hZ_comp.image continuous_snd).isClosed.isOpen_compl.mem_nhds h0_not_mem)
    refine ⟨min δ₁ (r / 4), lt_min hδ₁ (by positivity), min_le_right _ _, fun t ht d hd ↦ ?_⟩
    have hd_closed : d ∈ Metric.closedBall (0 : E) (r / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hd.trans_le (min_le_right _ _)).le
    have hd_ball : d ∈ Metric.ball (0 : E) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hd.trans_le (min_le_left _ _)
    have hlt : max (F₁ (t, d)) (F₂ (t, d)) < 0 :=
      lt_of_not_ge fun hge ↦ hball_disj hd_ball ⟨(t, d), ⟨⟨ht, hd_closed⟩, hge⟩, rfl⟩
    exact ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩
  obtain ⟨δ_d, hδ_d_pos, hδ_d_le, hF_neg⟩ := h_open_sub
  filter_upwards [inter_mem (extChartAt_source_mem_nhds (I := I) y)
    ((continuousAt_extChartAt y).preimage_mem_nhds (Metric.ball_mem_nhds z₀ hδ_d_pos))] with
    y' ⟨hy'_src, hy'_ball⟩
  set d : E := e y' - z₀
  have hd_lt : ‖d‖ < δ_d := by simpa [d, e, Metric.mem_ball, dist_eq_norm] using hy'_ball
  have hd_closed : d ∈ Metric.closedBall (0 : E) (r / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hd_lt.trans_le hδ_d_le).le
  let ψ' : ℝ → E := fun t ↦ posMap (t, d)
  have hψ'_sm : ContDiffOn ℝ ∞ ψ' (Icc u b) :=
    hψ_sm.add (((contDiff_id.sub contDiff_const).div_const (b - u)).smul contDiff_const).contDiffOn
  have hψ'_deriv : ∀ t ∈ Icc u b, derivWithin ψ' (Icc u b) t = velMap (t, d) := fun t ht ↦ by
    have hd1 := (hψ_sm.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - u) / (b - u)) ((b - u)⁻¹) t := by
      simpa only [one_div] using ((hasDerivAt_id' t).sub_const u).div_const (b - u)
    have hd2 : HasDerivWithinAt (fun s : ℝ ↦ ((s - u) / (b - u)) • d)
        ((b - u)⁻¹ • d) (Icc u b) t := by
      simpa only [one_smul] using (hlin.smul_const d).hasDerivWithinAt
    exact (hd1.add hd2).derivWithin (uniqueDiffOn_Icc hub t ht)
  have hcurve := isFutureTimelikeCurveOnIn_of_chart_contDiffOn τ_or y hub hψ'_sm
    (fun t ht ↦ hr_sub (hpos_ball ⟨ht, hd_closed⟩))
    fun t ht ↦ by rw [hψ'_deriv t ht]; exact hF_neg t ht d hd_lt
  refine ⟨fun t ↦ e.symm (ψ' t), u, b, hcurve, ?_, ?_⟩
  · simp only [ψ', posMap, sub_self, zero_div, zero_smul, add_zero, ψ, Function.comp_apply]
    exact e.left_inv (hu_mem u (left_mem_Icc.mpr hub.le)).1.1
  · simp only [ψ', posMap, div_self (sub_pos.mpr hub).ne', one_smul, ψ, Function.comp_apply,
      y, z₀, d, add_sub_cancel]
    exact e.left_inv hy'_src

/-- The relative chronological future `chronoFutureIn τ_or U x` inside an open set `U` is open. -/
theorem isOpen_chronoFutureIn [FiniteDimensional ℝ E] [I.Boundaryless] (τ_or : TimeOrientation g)
    {U : Set X} (hU : IsOpen U) (x : X) : IsOpen (chronoFutureIn τ_or U x) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨γ, a, b, ⟨hγ, hmaps⟩, rfl, rfl⟩
  exact hγ.induction_on
    (P := fun u v ↦ MapsTo γ (Icc u v) U → ∀ᶠ y' in 𝓝 (γ v), ChronoLtIn τ_or U (γ u) y')
    (fun u v huv hsm hvel hm ↦ eventually_chronoLtIn_of_contMDiffOn τ_or hU huv hsm hvel hm)
    (fun u v w huv hvw ih₁ ih₂ hm ↦
      have h_uv : ChronoLtIn τ_or U (γ u) (γ v) :=
        (ih₁ (hm.mono_left (Icc_subset_Icc_right hvw.le))).self_of_nhds
      (ih₂ (hm.mono_left (Icc_subset_Icc_left huv.le))).mono fun _ hy' ↦ h_uv.trans hy')
    hmaps

/-- The relative chronological past `chronoPastIn τ_or U x` inside an open set `U` is open. -/
theorem isOpen_chronoPastIn [FiniteDimensional ℝ E] [I.Boundaryless] (τ_or : TimeOrientation g)
    {U : Set X} (hU : IsOpen U) (x : X) : IsOpen (chronoPastIn τ_or U x) := by
  have heq : chronoPastIn τ_or U x = chronoFutureIn (reverseTimeOrientation τ_or) U x := by
    ext y
    simp only [mem_chronoPastIn_iff, mem_chronoFutureIn_iff,
      chronoLtIn_reverseTimeOrientation_iff]
  rw [heq]; exact isOpen_chronoFutureIn (reverseTimeOrientation τ_or) hU x

/-- The chronological future `chronoFuture τ_or x` of any point `x` is open. -/
theorem isOpen_chronoFuture [FiniteDimensional ℝ E] [I.Boundaryless] (τ_or : TimeOrientation g)
    (x : X) : IsOpen (chronoFuture τ_or x) := by
  rw [← chronoFutureIn_univ]; exact isOpen_chronoFutureIn τ_or isOpen_univ x

/-- The chronological past `chronoPast τ_or x` of any point `x` is open. -/
theorem isOpen_chronoPast [FiniteDimensional ℝ E] [I.Boundaryless] (τ_or : TimeOrientation g)
    (x : X) : IsOpen (chronoPast τ_or x) := by
  rw [← chronoPastIn_univ]; exact isOpen_chronoPastIn τ_or isOpen_univ x

/-- The chronological future `chronoFutureSet τ_or S` of any subset `S` is open. -/
theorem isOpen_chronoFutureSet [FiniteDimensional ℝ E] [I.Boundaryless] (τ_or : TimeOrientation g)
    (S : Set X) : IsOpen (chronoFutureSet τ_or S) := by
  rw [chronoFutureSet_eq_biUnion]; exact isOpen_biUnion fun x _ ↦ isOpen_chronoFuture τ_or x

/-- The chronological past `chronoPastSet τ_or S` of any subset `S` is open. -/
theorem isOpen_chronoPastSet [FiniteDimensional ℝ E] [I.Boundaryless] (τ_or : TimeOrientation g)
    (S : Set X) : IsOpen (chronoPastSet τ_or S) := by
  rw [chronoPastSet_eq_biUnion]; exact isOpen_biUnion fun x _ ↦ isOpen_chronoPast τ_or x

end ChronologyOpen

end Manifold

end
