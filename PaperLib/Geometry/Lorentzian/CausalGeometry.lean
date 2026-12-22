module

public import PaperLib.Geometry.Lorentzian.LocalConeChart

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Lorentzian Causal Geometry: Lightlike Vectors, Causal Relations, Openness, and Push-Up

Foundational causal geometry on time-oriented Lorentzian manifolds, extending
`PaperLib.Geometry.Lorentzian.LocalConeChart` under standard Lean axioms.

## Main declarations

* **Lightlike vectors**: `Lorentzian.IsFutureLightlikeVector`,
  `Lorentzian.IsPastLightlikeVector`, scaling, negation, and time-reversal equivalences.
* **Curve dualities and concatenation**: `Lorentzian.isFutureCausalCurveOn_reverse_iff`,
  `Lorentzian.isPiecewiseFutureTimelikeOn_reverse_iff`,
  `Lorentzian.IsPiecewiseFutureTimelikeOn.continuousOn`,
  `Lorentzian.IsPiecewiseFutureTimelikeOn.isPiecewiseContMDiffOn`,
  `Lorentzian.IsPiecewiseFutureTimelikeOn.trans_contMDiffOn`,
  `Lorentzian.IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn`,
  `Lorentzian.exists_isPiecewiseFutureTimelikeOn_concat`,
  `Lorentzian.exists_isFutureCausalCurveOn_concat_mid`.
* **Chronological and strict causal relations**: `Lorentzian.ChronologicalLt`,
  `Lorentzian.CausalLt`, `Lorentzian.chronoLt_iff_chronologicalLt`,
  `Lorentzian.causalLt_iff_causalLe_and_ne`, `Lorentzian.CausalLt.trans`,
  `Lorentzian.ChronologicalLt.trans`.
* **Futures, pasts, and diamonds**: `Lorentzian.chronologicalFuture`,
  `Lorentzian.chronologicalPast`, `Lorentzian.causalFuture`, `Lorentzian.causalPast`,
  `Lorentzian.causalFutureSet`, `Lorentzian.causalPastSet`,
  `Lorentzian.chronologicalFutureSet`, `Lorentzian.chronologicalPastSet`,
  `Lorentzian.causalDiamond`, `Lorentzian.chronologicalDiamond`, `Lorentzian.chronoFuture`,
  `Lorentzian.chronoPast`, `Lorentzian.chronoFutureSet`, `Lorentzian.chronoPastSet`,
  `Lorentzian.chronoDiamond`, `Lorentzian.isCompact_causalDiamond_of_isGloballyHyperbolic`,
  `Lorentzian.causalFutureSet_causalFutureSet`, `Lorentzian.causalPastSet_causalPastSet`.
* **Openness and push-up**: `Lorentzian.exists_chronoLt_mem_nhds`,
  `Lorentzian.isOpen_chronoFuture_of_boundaryless`,
  `Lorentzian.isOpen_chronoPast_of_boundaryless`,
  `Lorentzian.isOpen_chronoFutureSet`, `Lorentzian.isOpen_chronoPastSet`,
  `Lorentzian.isOpen_chronologicalFuture`, `Lorentzian.isOpen_chronologicalPast`,
  `Lorentzian.isOpen_chronologicalFutureSet`, `Lorentzian.isOpen_chronologicalPastSet`,
  `Lorentzian.causalLe_trans_chronoLt`, `Lorentzian.chronoLt_trans_causalLe`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry: With Applications to Relativity*,
  Academic Press, New York, 1983.
* Roger Penrose, *Techniques of Differential Topology in Relativity*,
  CBMS-NSF Reg. Conf. Ser. Appl. Math., vol. 7, SIAM, Philadelphia, PA, 1972.
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press, Cambridge, 1973.
* John K. Beem, Paul E. Ehrlich, and Kevin L. Easley, *Global Lorentzian Geometry*,
  2nd ed., CRC Press, Boca Raton, FL, 1996.
-/

public section

noncomputable section

namespace Lorentzian

open Bundle Filter Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-! ### 1. Future- and Past-Pointing Lightlike Vectors -/

/-- A tangent vector `v` at `x` is **future-pointing lightlike** for `τ` if it is both lightlike
for `g` and future-pointing causal for `τ`. -/
def IsFutureLightlikeVector (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) : Prop :=
  IsLightlikeVector g x v ∧ IsFutureCausalVector τ x v

/-- Unfolding lemma for `IsFutureLightlikeVector`. -/
theorem isFutureLightlikeVector_def (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureLightlikeVector τ x v ↔ IsLightlikeVector g x v ∧ IsFutureCausalVector τ x v :=
  Iff.rfl

/-- Metric characterization of `IsFutureLightlikeVector`. -/
@[grind =]
theorem isFutureLightlikeVector_iff (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureLightlikeVector τ x v ↔ g x v v = 0 ∧ g x (τ x) v < 0 := by
  rw [isFutureLightlikeVector_def, isLightlikeVector_iff, isFutureCausalVector_iff]
  refine ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun ⟨h0, hlt⟩ ↦ ?_⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp only [map_zero, lt_self_iff_false] at hlt
  exact ⟨⟨h0, hv0⟩, ⟨h0.le, hlt⟩⟩

/-- Characterization of `IsFutureLightlikeVector` in terms of `IsLightlikeVector` and the inner
product with `τ x`. -/
theorem isFutureLightlikeVector_iff_lt (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureLightlikeVector τ x v ↔ IsLightlikeVector g x v ∧ g x (τ x) v < 0 := by
  rw [isFutureLightlikeVector_def, isFutureCausalVector_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩,
    fun ⟨hl, hlt⟩ ↦ ⟨hl, ((isLightlikeVector_iff g x v).mp hl).1.le, hlt⟩⟩

theorem IsFutureLightlikeVector.isLightlikeVector {τ : TimeOrientation g}
    {x : X} {v : TangentSpace I x} (hv : IsFutureLightlikeVector τ x v) :
    IsLightlikeVector g x v := hv.1

theorem IsFutureLightlikeVector.isFutureCausalVector {τ : TimeOrientation g}
    {x : X} {v : TangentSpace I x} (hv : IsFutureLightlikeVector τ x v) :
    IsFutureCausalVector τ x v := hv.2

theorem IsFutureLightlikeVector.ne_zero {τ : TimeOrientation g}
    {x : X} {v : TangentSpace I x} (hv : IsFutureLightlikeVector τ x v) : v ≠ 0 :=
  ((isLightlikeVector_iff g x v).mp hv.1).2

theorem IsFutureLightlikeVector.smul {τ : TimeOrientation g} {x : X}
    {v : TangentSpace I x} {c : ℝ} (hv : IsFutureLightlikeVector τ x v) (hc : 0 < c) :
    IsFutureLightlikeVector τ x (c • v) :=
  ⟨(isLightlikeVector_smul_iff hc.ne' v).mpr hv.1, hv.2.smul hc⟩

theorem IsFutureLightlikeVector.not_neg {τ : TimeOrientation g} {x : X} {v : TangentSpace I x}
    (hv : IsFutureLightlikeVector τ x v) : ¬ IsFutureLightlikeVector τ x (-v) :=
  fun hneg ↦ hv.2.not_neg hneg.2

/-- A vector is future-pointing lightlike for `reverseTimeOrientation τ` if and only if its
negation is future-pointing lightlike for `τ`. -/
theorem isFutureLightlikeVector_reverse_iff (τ : TimeOrientation g) (x : X)
    (v : TangentSpace I x) :
    IsFutureLightlikeVector (reverseTimeOrientation τ) x v ↔
      IsFutureLightlikeVector τ x (-v) := by
  simp [isFutureLightlikeVector_iff]

/-- A tangent vector `v` at `x` is **past-pointing lightlike** for `τ` if it is future-pointing
lightlike for the reversed time orientation `reverseTimeOrientation τ`. -/
def IsPastLightlikeVector (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) : Prop :=
  IsFutureLightlikeVector (reverseTimeOrientation τ) x v

/-- Unfolding lemma for `IsPastLightlikeVector`. -/
theorem isPastLightlikeVector_def (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsPastLightlikeVector τ x v ↔ IsFutureLightlikeVector (reverseTimeOrientation τ) x v :=
  Iff.rfl

/-- Metric characterization of `IsPastLightlikeVector`. -/
@[grind =]
theorem isPastLightlikeVector_iff (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsPastLightlikeVector τ x v ↔ g x v v = 0 ∧ 0 < g x (τ x) v := by
  simp [isPastLightlikeVector_def, isFutureLightlikeVector_iff]

theorem isPastLightlikeVector_iff_neg (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsPastLightlikeVector τ x v ↔ IsFutureLightlikeVector τ x (-v) :=
  isFutureLightlikeVector_reverse_iff τ x v

theorem IsPastLightlikeVector.ne_zero {τ : TimeOrientation g} {x : X} {v : TangentSpace I x}
    (hv : IsPastLightlikeVector τ x v) : v ≠ 0 := IsFutureLightlikeVector.ne_zero hv

theorem IsPastLightlikeVector.isLightlikeVector {τ : TimeOrientation g} {x : X}
    {v : TangentSpace I x} (hv : IsPastLightlikeVector τ x v) : IsLightlikeVector g x v :=
  IsFutureLightlikeVector.isLightlikeVector hv

theorem IsPastLightlikeVector.smul {τ : TimeOrientation g} {x : X} {v : TangentSpace I x} {c : ℝ}
    (hv : IsPastLightlikeVector τ x v) (hc : 0 < c) : IsPastLightlikeVector τ x (c • v) :=
  IsFutureLightlikeVector.smul hv hc

theorem isPastLightlikeVector_reverse_iff (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsPastLightlikeVector (reverseTimeOrientation τ) x v ↔ IsFutureLightlikeVector τ x v := by
  rw [isPastLightlikeVector_def, reverseTimeOrientation_involutive]

/-! ### 2. Parameter-Reversal Dualities, Concatenation, and Timelike Curve Extensions -/

private theorem isFutureCausalCurveOn_neg_param {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsFutureCausalCurveOn τ γ a b) :
    IsFutureCausalCurveOn (reverseTimeOrientation τ) (fun t ↦ γ (-t)) (-b) (-a) := by
  have h1 := (IsFutureCausalCurveOn.reverse h).comp_add_const (c := a + b)
  have h2 := h1.congr (δ := fun t ↦ γ (-t)) fun t _ ↦ by dsimp only; congr 1; ring
  rwa [show a - (a + b) = -b by ring, show b - (a + b) = -a by ring] at h2

/-- Parameter reversal identifies future-pointing causal curves for `reverseTimeOrientation τ` on
`[-b, -a]` with future-pointing causal curves for `τ` on `[a, b]`. -/
@[simp]
theorem isFutureCausalCurveOn_reverse_iff (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsFutureCausalCurveOn (reverseTimeOrientation τ) (fun t ↦ γ (-t)) (-b) (-a) ↔
      IsFutureCausalCurveOn τ γ a b := by
  refine ⟨fun h ↦ ?_, isFutureCausalCurveOn_neg_param⟩
  simpa only [reverseTimeOrientation_involutive, neg_neg] using
    isFutureCausalCurveOn_neg_param h

/-- Every piecewise-smooth future-pointing timelike curve on `[a, b]` is continuous on
`[a, b]`. -/
theorem IsPiecewiseFutureTimelikeOn.continuousOn {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    ContinuousOn γ (Icc a b) :=
  h.isFutureCausalCurveOn.continuousOn

/-- Every piecewise-smooth future-pointing timelike curve on `[a, b]` is piecewise smooth. -/
theorem IsPiecewiseFutureTimelikeOn.isPiecewiseContMDiffOn {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    IsPiecewiseContMDiffOn I ∞ γ a b :=
  h.isFutureCausalCurveOn.isPiecewiseContMDiffOn

/-- Every piecewise-smooth future-pointing timelike curve on `[a, b]` is locally Lipschitz
future-pointing causal on `[a, b]`. -/
theorem IsPiecewiseFutureTimelikeOn.isLipFutureCausalCurveOn {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    IsLipFutureCausalCurveOn τ γ a b :=
  h.isFutureCausalCurveOn.isLipFutureCausalCurveOn

/-- Appending a smooth future-pointing timelike segment `[b, c]` to a piecewise-smooth
future-pointing timelike curve on `[a, b]` yields one on `[a, c]`. -/
theorem IsPiecewiseFutureTimelikeOn.trans_contMDiffOn {τ : TimeOrientation g}
    {γ : ℝ → X} {a b c : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) (hbc : b < c)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc b c))
    (hvel : ∀ t ∈ Icc b c,
      IsFutureTimelikeVector τ (γ t) (curveVelocityWithin I γ (Icc b c) t)) :
    IsPiecewiseFutureTimelikeOn τ γ a c :=
  h.trans (.of_contMDiffOn hbc hsm hvel)

private theorem isPiecewiseFutureTimelikeOn_neg_param {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    IsPiecewiseFutureTimelikeOn (reverseTimeOrientation τ) (fun t ↦ γ (-t)) (-b) (-a) := by
  have h1 := h.reverse.comp_add_const (c := a + b)
  have h2 := h1.congr (δ := fun t ↦ γ (-t)) fun t _ ↦ by dsimp only; congr 1; ring
  rwa [show a - (a + b) = -b by ring, show b - (a + b) = -a by ring] at h2

/-- Parameter reversal identifies piecewise-smooth future-pointing timelike curves for
`reverseTimeOrientation τ` on `[-b, -a]` with those for `τ` on `[a, b]`. -/
theorem isPiecewiseFutureTimelikeOn_reverse_iff (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsPiecewiseFutureTimelikeOn (reverseTimeOrientation τ) (fun t ↦ γ (-t)) (-b) (-a) ↔
      IsPiecewiseFutureTimelikeOn τ γ a b := by
  refine ⟨fun h ↦ ?_, isPiecewiseFutureTimelikeOn_neg_param⟩
  simpa only [reverseTimeOrientation_involutive, neg_neg] using
    isPiecewiseFutureTimelikeOn_neg_param h

/-- A globally smooth future-pointing timelike curve is piecewise-smooth future-pointing timelike
on every nondegenerate compact interval `[a, b]`. -/
theorem IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn {τ : TimeOrientation g}
    {γ : ℝ → X} (hγ : IsFutureTimelikeCurve τ γ) {a b : ℝ} (hab : a < b) :
    IsPiecewiseFutureTimelikeOn τ γ a b := by
  rw [isFutureTimelikeCurve_iff] at hγ
  refine .of_contMDiffOn hab hγ.1.contMDiffOn fun t ht ↦ ?_
  have hvel : curveVelocityWithin I γ (Icc a b) t = curveVelocity I γ t := by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hab t ht)
      (hγ.1.mdifferentiable (by simp) t).mdifferentiableWithinAt
  rw [hvel]; exact hγ.2 t

/-- Concatenating two piecewise-smooth future-pointing timelike curves meeting at a common endpoint
produces a piecewise-smooth future-pointing timelike curve between their outer endpoints. -/
theorem exists_isPiecewiseFutureTimelikeOn_concat {τ : TimeOrientation g} {γ₁ γ₂ : ℝ → X}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsPiecewiseFutureTimelikeOn τ γ₁ a₁ b₁)
    (h₂ : IsPiecewiseFutureTimelikeOn τ γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ (γ : ℝ → X) (a b : ℝ),
      IsPiecewiseFutureTimelikeOn τ γ a b ∧ γ a = γ₁ a₁ ∧ γ b = γ₂ b₂ := by
  classical
  let s := a₂ - b₁
  let γ₂' := fun t ↦ γ₂ (t + s)
  have h₂' : IsPiecewiseFutureTimelikeOn τ γ₂' b₁ (b₂ - s) := by
    simpa only [s, sub_sub_cancel] using h₂.comp_add_const (c := s)
  let γ := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
  have hγ₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hγ₂ : EqOn γ γ₂' (Icc b₁ (b₂ - s)) := fun _ ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by simp only [γ, ← h, le_rfl, ↓reduceIte, γ₂', s, add_sub_cancel, hjoin])
    fun hlt ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim
  exact ⟨γ, a₁, b₂ - s, (h₁.congr hγ₁).trans (h₂'.congr hγ₂), hγ₁ (left_mem_Icc.mpr h₁.lt.le),
    by simpa only [γ₂', s, sub_add_cancel] using hγ₂ (right_mem_Icc.mpr h₂'.lt.le)⟩

/-- Concatenating two future-pointing causal curves meeting at a common endpoint, recording the
midpoint and piecewise equality. -/
theorem exists_isFutureCausalCurveOn_concat_mid {τ : TimeOrientation g}
    {γ₁ γ₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsFutureCausalCurveOn τ γ₁ a₁ b₁)
    (h₂ : IsFutureCausalCurveOn τ γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ γ : ℝ → X, IsFutureCausalCurveOn τ γ a₁ (b₁ + (b₂ - a₂)) ∧ EqOn γ γ₁ (Icc a₁ b₁) ∧
      EqOn γ (fun t ↦ γ₂ (t + (a₂ - b₁))) (Icc b₁ (b₁ + (b₂ - a₂))) ∧
      γ a₁ = γ₁ a₁ ∧ γ b₁ = γ₁ b₁ ∧ γ (b₁ + (b₂ - a₂)) = γ₂ b₂ := by
  classical
  let s := a₂ - b₁
  let γ₂' := fun t ↦ γ₂ (t + s)
  have h₂' : IsFutureCausalCurveOn τ γ₂' b₁ (b₁ + (b₂ - a₂)) := by
    have ht := h₂.comp_add_const (c := s)
    rwa [show a₂ - s = b₁ by dsimp [s]; ring,
      show b₂ - s = b₁ + (b₂ - a₂) by dsimp [s]; ring] at ht
  let γ := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
  have hγ₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hγ₂ : EqOn γ γ₂' (Icc b₁ (b₁ + (b₂ - a₂))) := fun _ ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by simp only [γ, ← h, le_rfl, ↓reduceIte, γ₂', s, add_sub_cancel, hjoin])
    fun hlt ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim
  exact ⟨γ, (h₁.congr hγ₁).trans (h₂'.congr hγ₂), hγ₁, hγ₂, hγ₁ (left_mem_Icc.mpr h₁.lt.le),
    hγ₁ (right_mem_Icc.mpr h₁.lt.le),
    by simpa only [γ₂', s, show b₁ + (b₂ - a₂) + (a₂ - b₁) = b₂ by ring] using
      hγ₂ (right_mem_Icc.mpr h₂'.lt.le)⟩

/-! ### 3. Chronological and Strict Causal Relations -/

/-- The **strict chronological relation** `p ≪ q`: `p ≠ q` and `ChronoLt τ p q`. -/
def ChronologicalLt (τ : TimeOrientation g) (p q : X) : Prop :=
  p ≠ q ∧ ChronoLt τ p q

/-- The **strict causal relation** `p < q`: `p ≠ q` and there exists a piecewise-smooth
future-pointing causal curve on some compact interval `[a, b]` from `p` to `q`. -/
def CausalLt (τ : TimeOrientation g) (p q : X) : Prop :=
  p ≠ q ∧ ∃ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b ∧ γ a = p ∧ γ b = q

theorem chronologicalLt_def (τ : TimeOrientation g) (p q : X) :
    ChronologicalLt τ p q ↔ p ≠ q ∧ ChronoLt τ p q :=
  Iff.rfl

theorem causalLt_def (τ : TimeOrientation g) (p q : X) :
    CausalLt τ p q ↔
      p ≠ q ∧ ∃ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b ∧ γ a = p ∧ γ b = q :=
  Iff.rfl

@[grind =]
theorem chronologicalLt_iff (τ : TimeOrientation g) (p q : X) :
    ChronologicalLt τ p q ↔
      p ≠ q ∧ ∃ (γ : ℝ → X) (a b : ℝ),
        IsPiecewiseFutureTimelikeOn τ γ a b ∧ γ a = p ∧ γ b = q := by
  rw [chronologicalLt_def, chronoLt_iff]

@[grind =]
theorem causalLt_iff (τ : TimeOrientation g) (p q : X) :
    CausalLt τ p q ↔
      p ≠ q ∧ ∃ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b ∧ γ a = p ∧ γ b = q :=
  Iff.rfl

theorem ChronologicalLt.ne {τ : TimeOrientation g} {p q : X} (h : ChronologicalLt τ p q) :
    p ≠ q := h.1

theorem CausalLt.ne {τ : TimeOrientation g} {p q : X} (h : CausalLt τ p q) : p ≠ q := h.1

theorem ChronologicalLt.chronoLt {τ : TimeOrientation g} {p q : X}
    (h : ChronologicalLt τ p q) : ChronoLt τ p q := h.2

theorem ChronologicalLt.causalLt {τ : TimeOrientation g} {p q : X}
    (h : ChronologicalLt τ p q) : CausalLt τ p q := by
  rw [chronologicalLt_iff] at h
  obtain ⟨hne, γ, a, b, hγ, ha, hb⟩ := h
  exact ⟨hne, γ, a, b, hγ.isFutureCausalCurveOn, ha, hb⟩

theorem CausalLt.causalLe {τ : TimeOrientation g} {p q : X} (h : CausalLt τ p q) :
    CausalLe τ p q := (causalLe_iff τ p q).mpr (Or.inr h.2)

theorem ChronologicalLt.causalLe {τ : TimeOrientation g} {p q : X} (h : ChronologicalLt τ p q) :
    CausalLe τ p q := h.chronoLt.causalLe

theorem not_chronologicalLt_self (τ : TimeOrientation g) (p : X) : ¬ ChronologicalLt τ p p :=
  fun h ↦ h.ne rfl

theorem not_causalLt_self (τ : TimeOrientation g) (p : X) : ¬ CausalLt τ p p :=
  fun h ↦ h.ne rfl

/-- The strict causal relation `CausalLt τ p q` holds if and only if `CausalLe τ p q` and
`p ≠ q`. -/
theorem causalLt_iff_causalLe_and_ne (τ : TimeOrientation g) (p q : X) :
    CausalLt τ p q ↔ CausalLe τ p q ∧ p ≠ q := by
  rw [causalLe_iff]
  refine ⟨fun h ↦ ⟨Or.inr h.2, h.ne⟩, ?_⟩
  rintro ⟨rfl | hcurve, hne⟩
  · exact (hne rfl).elim
  · exact ⟨hne, hcurve⟩

/-- In a causal spacetime, `ChronoLt` and `ChronologicalLt` coincide. -/
theorem chronoLt_iff_chronologicalLt {τ : TimeOrientation g} (hc : IsCausalSpacetime τ)
    (p q : X) : ChronoLt τ p q ↔ ChronologicalLt τ p q := by
  refine ⟨fun h ↦ ⟨?_, h⟩, ChronologicalLt.chronoLt⟩
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := (chronoLt_iff τ p q).mp h
  exact (isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hc γ a b
    hγ.isFutureCausalCurveOn

/-- In a causal spacetime, the strict causal relation `CausalLt` is transitive. -/
theorem CausalLt.trans {τ : TimeOrientation g} (hc : IsCausalSpacetime τ) {p q r : X}
    (hpq : CausalLt τ p q) (hqr : CausalLt τ q r) : CausalLt τ p r := by
  rw [isCausalSpacetime_iff] at hc; rw [causalLt_iff_causalLe_and_ne]
  refine ⟨hpq.causalLe.trans hqr.causalLe, fun hpr ↦ ?_⟩
  subst hpr; exact hpq.ne (hc p q hpq.causalLe hqr.causalLe)

/-- In a causal spacetime, the chronological relation `ChronologicalLt` is transitive. -/
theorem ChronologicalLt.trans {τ : TimeOrientation g} (hc : IsCausalSpacetime τ) {p q r : X}
    (hpq : ChronologicalLt τ p q) (hqr : ChronologicalLt τ q r) : ChronologicalLt τ p r := by
  rw [isCausalSpacetime_iff] at hc
  refine ⟨?_, hpq.chronoLt.trans hqr.chronoLt⟩
  rintro rfl
  exact hpq.ne (hc p q hpq.causalLe hqr.causalLe)

/-- Reversing the time orientation reverses the chronological relation. -/
theorem chronologicalLt_reverse_iff (τ : TimeOrientation g) (p q : X) :
    ChronologicalLt (reverseTimeOrientation τ) p q ↔ ChronologicalLt τ q p := by
  rw [chronologicalLt_def, chronologicalLt_def, chronoLt_reverse_iff, ne_comm]

/-- Reversing the time orientation reverses the strict causal relation. -/
theorem causalLt_reverse_iff (τ : TimeOrientation g) (p q : X) :
    CausalLt (reverseTimeOrientation τ) p q ↔ CausalLt τ q p := by
  rw [causalLt_iff_causalLe_and_ne, causalLt_iff_causalLe_and_ne, causalLe_reverse_iff, ne_comm]

/-! ### 4. Chronological and Causal Futures, Pasts, and Diamonds -/

/-- The **chronological future** `I⁺(p) = {q | p ≪ q}` of a point `p`. -/
def chronologicalFuture (τ : TimeOrientation g) (p : X) : Set X := {q : X | ChronologicalLt τ p q}

/-- The **chronological past** `I⁻(p) = {q | q ≪ p}` of a point `p`. -/
def chronologicalPast (τ : TimeOrientation g) (p : X) : Set X := {q : X | ChronologicalLt τ q p}

/-- The **causal future** `J⁺(p) = {q | p ≤ q}` of a point `p`. -/
def causalFuture (τ : TimeOrientation g) (p : X) : Set X := {q : X | CausalLe τ p q}

/-- The **causal past** `J⁻(p) = {q | q ≤ p}` of a point `p`. -/
def causalPast (τ : TimeOrientation g) (p : X) : Set X := {q : X | CausalLe τ q p}

/-- The **causal future of a subset** `J⁺(A) = ⋃ p ∈ A, J⁺(p)`. -/
def causalFutureSet (τ : TimeOrientation g) (A : Set X) : Set X := ⋃ p ∈ A, causalFuture τ p

/-- The **causal past of a subset** `J⁻(A) = ⋃ p ∈ A, J⁻(p)`. -/
def causalPastSet (τ : TimeOrientation g) (A : Set X) : Set X := ⋃ p ∈ A, causalPast τ p

/-- The **chronological future of a subset** `I⁺(A) = ⋃ p ∈ A, I⁺(p)`. -/
def chronologicalFutureSet (τ : TimeOrientation g) (A : Set X) : Set X :=
  ⋃ p ∈ A, chronologicalFuture τ p

/-- The **chronological past of a subset** `I⁻(A) = ⋃ p ∈ A, I⁻(p)`. -/
def chronologicalPastSet (τ : TimeOrientation g) (A : Set X) : Set X :=
  ⋃ p ∈ A, chronologicalPast τ p

/-- The **causal diamond** `J(p, q) = J⁺(p) ∩ J⁻(q)`. -/
def causalDiamond (τ : TimeOrientation g) (p q : X) : Set X := causalFuture τ p ∩ causalPast τ q

/-- The **chronological diamond** `I(p, q) = I⁺(p) ∩ I⁻(q)`. -/
def chronologicalDiamond (τ : TimeOrientation g) (p q : X) : Set X :=
  chronologicalFuture τ p ∩ chronologicalPast τ q

/-- The **curve-based chronological future** `{q | ChronoLt τ p q}` of a point `p`. -/
def chronoFuture (τ : TimeOrientation g) (p : X) : Set X := {q : X | ChronoLt τ p q}

/-- The **curve-based chronological past** `{q | ChronoLt τ q p}` of a point `p`. -/
def chronoPast (τ : TimeOrientation g) (p : X) : Set X := {q : X | ChronoLt τ q p}

/-- The **curve-based chronological future** `⋃ p ∈ A, chronoFuture τ p` of a subset `A`. -/
def chronoFutureSet (τ : TimeOrientation g) (A : Set X) : Set X := ⋃ p ∈ A, chronoFuture τ p

/-- The **curve-based chronological past** `⋃ p ∈ A, chronoPast τ p` of a subset `A`. -/
def chronoPastSet (τ : TimeOrientation g) (A : Set X) : Set X := ⋃ p ∈ A, chronoPast τ p

/-- The **curve-based chronological diamond** `chronoFuture τ p ∩ chronoPast τ q`. -/
def chronoDiamond (τ : TimeOrientation g) (p q : X) : Set X :=
  chronoFuture τ p ∩ chronoPast τ q

theorem chronologicalFuture_def (τ : TimeOrientation g) (p : X) :
    chronologicalFuture τ p = {q : X | ChronologicalLt τ p q} := by rfl

theorem chronologicalPast_def (τ : TimeOrientation g) (p : X) :
    chronologicalPast τ p = {q : X | ChronologicalLt τ q p} := by rfl

theorem causalFuture_def (τ : TimeOrientation g) (p : X) :
    causalFuture τ p = {q : X | CausalLe τ p q} := by rfl

theorem causalPast_def (τ : TimeOrientation g) (p : X) :
    causalPast τ p = {q : X | CausalLe τ q p} := by rfl

theorem causalFutureSet_def (τ : TimeOrientation g) (A : Set X) :
    causalFutureSet τ A = ⋃ p ∈ A, causalFuture τ p := by rfl

theorem causalPastSet_def (τ : TimeOrientation g) (A : Set X) :
    causalPastSet τ A = ⋃ p ∈ A, causalPast τ p := by rfl

theorem chronologicalFutureSet_def (τ : TimeOrientation g) (A : Set X) :
    chronologicalFutureSet τ A = ⋃ p ∈ A, chronologicalFuture τ p := by rfl

theorem chronologicalPastSet_def (τ : TimeOrientation g) (A : Set X) :
    chronologicalPastSet τ A = ⋃ p ∈ A, chronologicalPast τ p := by rfl

theorem causalDiamond_def (τ : TimeOrientation g) (p q : X) :
    causalDiamond τ p q = causalFuture τ p ∩ causalPast τ q := by rfl

theorem chronologicalDiamond_def (τ : TimeOrientation g) (p q : X) :
    chronologicalDiamond τ p q = chronologicalFuture τ p ∩ chronologicalPast τ q := by rfl

theorem chronoFuture_def (τ : TimeOrientation g) (p : X) :
    chronoFuture τ p = {q : X | ChronoLt τ p q} := by rfl

theorem chronoPast_def (τ : TimeOrientation g) (p : X) :
    chronoPast τ p = {q : X | ChronoLt τ q p} := by rfl

theorem chronoFutureSet_def (τ : TimeOrientation g) (A : Set X) :
    chronoFutureSet τ A = ⋃ p ∈ A, chronoFuture τ p := by rfl

theorem chronoPastSet_def (τ : TimeOrientation g) (A : Set X) :
    chronoPastSet τ A = ⋃ p ∈ A, chronoPast τ p := by rfl

theorem chronoDiamond_def (τ : TimeOrientation g) (p q : X) :
    chronoDiamond τ p q = chronoFuture τ p ∩ chronoPast τ q := by rfl

@[simp, grind =]
theorem mem_chronologicalFuture_iff (τ : TimeOrientation g) (p q : X) :
    q ∈ chronologicalFuture τ p ↔ ChronologicalLt τ p q := Iff.rfl

@[simp, grind =]
theorem mem_chronologicalPast_iff (τ : TimeOrientation g) (p q : X) :
    q ∈ chronologicalPast τ p ↔ ChronologicalLt τ q p := Iff.rfl

@[simp, grind =]
theorem mem_causalFuture_iff (τ : TimeOrientation g) (p q : X) :
    q ∈ causalFuture τ p ↔ CausalLe τ p q := Iff.rfl

@[simp, grind =]
theorem mem_causalPast_iff (τ : TimeOrientation g) (p q : X) :
    q ∈ causalPast τ p ↔ CausalLe τ q p := Iff.rfl

@[grind =]
theorem mem_causalFutureSet_iff (τ : TimeOrientation g) (A : Set X) (q : X) :
    q ∈ causalFutureSet τ A ↔ ∃ p ∈ A, CausalLe τ p q := by
  simp only [causalFutureSet_def, mem_iUnion, mem_causalFuture_iff, exists_prop]

@[grind =]
theorem mem_causalPastSet_iff (τ : TimeOrientation g) (A : Set X) (q : X) :
    q ∈ causalPastSet τ A ↔ ∃ p ∈ A, CausalLe τ q p := by
  simp only [causalPastSet_def, mem_iUnion, mem_causalPast_iff, exists_prop]

@[grind =]
theorem mem_chronologicalFutureSet_iff (τ : TimeOrientation g) (A : Set X) (q : X) :
    q ∈ chronologicalFutureSet τ A ↔ ∃ p ∈ A, ChronologicalLt τ p q := by
  simp only [chronologicalFutureSet_def, mem_iUnion, mem_chronologicalFuture_iff, exists_prop]

@[grind =]
theorem mem_chronologicalPastSet_iff (τ : TimeOrientation g) (A : Set X) (q : X) :
    q ∈ chronologicalPastSet τ A ↔ ∃ p ∈ A, ChronologicalLt τ q p := by
  simp only [chronologicalPastSet_def, mem_iUnion, mem_chronologicalPast_iff, exists_prop]

@[grind =]
theorem mem_causalDiamond_iff (τ : TimeOrientation g) (p q x : X) :
    x ∈ causalDiamond τ p q ↔ CausalLe τ p x ∧ CausalLe τ x q := Iff.rfl

@[grind =]
theorem mem_chronologicalDiamond_iff (τ : TimeOrientation g) (p q x : X) :
    x ∈ chronologicalDiamond τ p q ↔ ChronologicalLt τ p x ∧ ChronologicalLt τ x q := Iff.rfl

@[simp, grind =]
theorem mem_chronoFuture_iff (τ : TimeOrientation g) (p q : X) :
    q ∈ chronoFuture τ p ↔ ChronoLt τ p q := Iff.rfl

@[simp, grind =]
theorem mem_chronoPast_iff (τ : TimeOrientation g) (p q : X) :
    q ∈ chronoPast τ p ↔ ChronoLt τ q p := Iff.rfl

@[grind =]
theorem mem_chronoFutureSet_iff (τ : TimeOrientation g) (A : Set X) (q : X) :
    q ∈ chronoFutureSet τ A ↔ ∃ p ∈ A, ChronoLt τ p q := by
  simp only [chronoFutureSet_def, mem_iUnion, mem_chronoFuture_iff, exists_prop]

@[grind =]
theorem mem_chronoPastSet_iff (τ : TimeOrientation g) (A : Set X) (q : X) :
    q ∈ chronoPastSet τ A ↔ ∃ p ∈ A, ChronoLt τ q p := by
  simp only [chronoPastSet_def, mem_iUnion, mem_chronoPast_iff, exists_prop]

@[grind =]
theorem mem_chronoDiamond_iff (τ : TimeOrientation g) (p q x : X) :
    x ∈ chronoDiamond τ p q ↔ ChronoLt τ p x ∧ ChronoLt τ x q := Iff.rfl

theorem self_mem_causalFuture (τ : TimeOrientation g) (p : X) : p ∈ causalFuture τ p := .refl τ p

theorem self_mem_causalPast (τ : TimeOrientation g) (p : X) : p ∈ causalPast τ p := .refl τ p

theorem chronologicalFuture_subset_causalFuture (τ : TimeOrientation g) (p : X) :
    chronologicalFuture τ p ⊆ causalFuture τ p := fun _ h ↦ h.causalLe

theorem chronologicalPast_subset_causalPast (τ : TimeOrientation g) (p : X) :
    chronologicalPast τ p ⊆ causalPast τ p := fun _ h ↦ h.causalLe

theorem chronoFuture_subset_causalFuture (τ : TimeOrientation g) (p : X) :
    chronoFuture τ p ⊆ causalFuture τ p := fun _ h ↦ h.causalLe

theorem chronoPast_subset_causalPast (τ : TimeOrientation g) (p : X) :
    chronoPast τ p ⊆ causalPast τ p := fun _ h ↦ h.causalLe

theorem chronoFutureSet_subset_causalFutureSet (τ : TimeOrientation g) (A : Set X) :
    chronoFutureSet τ A ⊆ causalFutureSet τ A :=
  iUnion₂_mono fun p _ ↦ chronoFuture_subset_causalFuture τ p

theorem chronoPastSet_subset_causalPastSet (τ : TimeOrientation g) (A : Set X) :
    chronoPastSet τ A ⊆ causalPastSet τ A :=
  iUnion₂_mono fun p _ ↦ chronoPast_subset_causalPast τ p

theorem chronoDiamond_subset_causalDiamond (τ : TimeOrientation g) (p q : X) :
    chronoDiamond τ p q ⊆ causalDiamond τ p q :=
  inter_subset_inter (chronoFuture_subset_causalFuture τ p) (chronoPast_subset_causalPast τ q)

theorem chronologicalFuture_subset_chronoFuture (τ : TimeOrientation g) (p : X) :
    chronologicalFuture τ p ⊆ chronoFuture τ p := fun _ h ↦ h.chronoLt

theorem chronologicalPast_subset_chronoPast (τ : TimeOrientation g) (p : X) :
    chronologicalPast τ p ⊆ chronoPast τ p := fun _ h ↦ h.chronoLt

theorem chronologicalFutureSet_subset_chronoFutureSet (τ : TimeOrientation g) (A : Set X) :
    chronologicalFutureSet τ A ⊆ chronoFutureSet τ A :=
  iUnion₂_mono fun p _ ↦ chronologicalFuture_subset_chronoFuture τ p

theorem chronologicalPastSet_subset_chronoPastSet (τ : TimeOrientation g) (A : Set X) :
    chronologicalPastSet τ A ⊆ chronoPastSet τ A :=
  iUnion₂_mono fun p _ ↦ chronologicalPast_subset_chronoPast τ p

theorem chronologicalDiamond_subset_chronoDiamond (τ : TimeOrientation g) (p q : X) :
    chronologicalDiamond τ p q ⊆ chronoDiamond τ p q :=
  inter_subset_inter (chronologicalFuture_subset_chronoFuture τ p)
    (chronologicalPast_subset_chronoPast τ q)

theorem chronologicalFuture_eq_chronoFuture_diff_singleton (τ : TimeOrientation g) (p : X) :
    chronologicalFuture τ p = chronoFuture τ p \ {p} := by
  ext q
  simp only [mem_chronologicalFuture_iff, chronologicalLt_def, Set.mem_sdiff,
    mem_chronoFuture_iff, mem_singleton_iff, ne_comm, and_comm]

theorem chronologicalPast_eq_chronoPast_diff_singleton (τ : TimeOrientation g) (p : X) :
    chronologicalPast τ p = chronoPast τ p \ {p} := by
  ext q
  simp only [mem_chronologicalPast_iff, chronologicalLt_def, Set.mem_sdiff, mem_chronoPast_iff,
    mem_singleton_iff, and_comm]

theorem chronoFuture_eq_chronologicalFuture {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) (p : X) :
    chronoFuture τ p = chronologicalFuture τ p := by
  ext q; simp only [mem_chronoFuture_iff, mem_chronologicalFuture_iff,
    chronoLt_iff_chronologicalLt hc]

theorem chronoPast_eq_chronologicalPast {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) (p : X) :
    chronoPast τ p = chronologicalPast τ p := by
  ext q; simp only [mem_chronoPast_iff, mem_chronologicalPast_iff,
    chronoLt_iff_chronologicalLt hc]

theorem chronoFutureSet_eq_chronologicalFutureSet {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) (A : Set X) :
    chronoFutureSet τ A = chronologicalFutureSet τ A := by
  simp only [chronoFutureSet_def, chronologicalFutureSet_def,
    chronoFuture_eq_chronologicalFuture hc]

theorem chronoPastSet_eq_chronologicalPastSet {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) (A : Set X) :
    chronoPastSet τ A = chronologicalPastSet τ A := by
  simp only [chronoPastSet_def, chronologicalPastSet_def, chronoPast_eq_chronologicalPast hc]

theorem chronoDiamond_eq_chronologicalDiamond {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) (p q : X) :
    chronoDiamond τ p q = chronologicalDiamond τ p q := by
  simp only [chronoDiamond_def, chronologicalDiamond_def, chronoFuture_eq_chronologicalFuture hc,
    chronoPast_eq_chronologicalPast hc]

theorem causalDiamond_eq_causalSegment (τ : TimeOrientation g) (p q : X) :
    causalDiamond τ p q = causalSegment τ p q := by
  ext x; simp only [mem_causalDiamond_iff, mem_causalSegment_iff]

/-- In a globally hyperbolic spacetime, every causal diamond `J⁺(p) ∩ J⁻(q)` is compact. -/
theorem isCompact_causalDiamond_of_isGloballyHyperbolic
    {n : ℕ} {τ : TimeOrientation g} (hgh : IsGloballyHyperbolic n g τ) (p q : X) :
    IsCompact (causalDiamond τ p q) := by
  rw [isGloballyHyperbolic_iff] at hgh; rw [causalDiamond_eq_causalSegment]; exact hgh.2.2 p q

@[simp, grind =]
theorem causalFuture_reverse_eq_causalPast (τ : TimeOrientation g) (p : X) :
    causalFuture (reverseTimeOrientation τ) p = causalPast τ p := by
  ext x; simp only [mem_causalFuture_iff, mem_causalPast_iff, causalLe_reverse_iff]

@[simp, grind =]
theorem causalPast_reverse_eq_causalFuture (τ : TimeOrientation g) (p : X) :
    causalPast (reverseTimeOrientation τ) p = causalFuture τ p := by
  ext x; simp only [mem_causalPast_iff, mem_causalFuture_iff, causalLe_reverse_iff]

@[simp, grind =]
theorem chronologicalFuture_reverse_eq_chronologicalPast (τ : TimeOrientation g) (p : X) :
    chronologicalFuture (reverseTimeOrientation τ) p = chronologicalPast τ p := by
  ext x; simp only [mem_chronologicalFuture_iff, mem_chronologicalPast_iff,
    chronologicalLt_reverse_iff]

@[simp, grind =]
theorem chronologicalPast_reverse_eq_chronologicalFuture (τ : TimeOrientation g) (p : X) :
    chronologicalPast (reverseTimeOrientation τ) p = chronologicalFuture τ p := by
  ext x; simp only [mem_chronologicalPast_iff, mem_chronologicalFuture_iff,
    chronologicalLt_reverse_iff]

@[simp, grind =]
theorem causalDiamond_reverse (τ : TimeOrientation g) (p q : X) :
    causalDiamond (reverseTimeOrientation τ) p q = causalDiamond τ q p := by
  ext x; simp only [mem_causalDiamond_iff, causalLe_reverse_iff, and_comm]

@[simp, grind =]
theorem chronoFuture_reverse_eq_chronoPast (τ : TimeOrientation g) (p : X) :
    chronoFuture (reverseTimeOrientation τ) p = chronoPast τ p := by
  ext x; simp only [mem_chronoFuture_iff, mem_chronoPast_iff, chronoLt_reverse_iff]

@[simp, grind =]
theorem chronoPast_reverse_eq_chronoFuture (τ : TimeOrientation g) (p : X) :
    chronoPast (reverseTimeOrientation τ) p = chronoFuture τ p := by
  ext x; simp only [mem_chronoPast_iff, mem_chronoFuture_iff, chronoLt_reverse_iff]

@[simp, grind =]
theorem chronoFutureSet_reverse_eq_chronoPastSet (τ : TimeOrientation g) (A : Set X) :
    chronoFutureSet (reverseTimeOrientation τ) A = chronoPastSet τ A := by
  ext x; simp only [mem_chronoFutureSet_iff, mem_chronoPastSet_iff, chronoLt_reverse_iff]

@[simp, grind =]
theorem chronoPastSet_reverse_eq_chronoFutureSet (τ : TimeOrientation g) (A : Set X) :
    chronoPastSet (reverseTimeOrientation τ) A = chronoFutureSet τ A := by
  ext x; simp only [mem_chronoPastSet_iff, mem_chronoFutureSet_iff, chronoLt_reverse_iff]

@[simp, grind =]
theorem chronoDiamond_reverse (τ : TimeOrientation g) (p q : X) :
    chronoDiamond (reverseTimeOrientation τ) p q = chronoDiamond τ q p := by
  ext x; simp only [mem_chronoDiamond_iff, chronoLt_reverse_iff, and_comm]

theorem causalFutureSet_mono (τ : TimeOrientation g) {A B : Set X} (hAB : A ⊆ B) :
    causalFutureSet τ A ⊆ causalFutureSet τ B :=
  biUnion_mono hAB fun _ _ ↦ Subset.rfl

theorem causalFutureSet_union (τ : TimeOrientation g) (A B : Set X) :
    causalFutureSet τ (A ∪ B) = causalFutureSet τ A ∪ causalFutureSet τ B :=
  biUnion_union A B (causalFuture τ)

theorem subset_causalFutureSet (τ : TimeOrientation g) (A : Set X) : A ⊆ causalFutureSet τ A :=
  fun p hp ↦ (mem_causalFutureSet_iff τ A p).mpr ⟨p, hp, .refl τ p⟩

theorem causalFutureSet_causalFutureSet (τ : TimeOrientation g) (A : Set X) :
    causalFutureSet τ (causalFutureSet τ A) = causalFutureSet τ A := by
  refine Subset.antisymm ?_ (subset_causalFutureSet τ _)
  intro r hr; rw [mem_causalFutureSet_iff] at hr ⊢
  obtain ⟨q, hq, hqr⟩ := hr; rw [mem_causalFutureSet_iff] at hq
  obtain ⟨p, hp, hpq⟩ := hq; exact ⟨p, hp, hpq.trans hqr⟩

theorem causalPastSet_causalPastSet (τ : TimeOrientation g) (A : Set X) :
    causalPastSet τ (causalPastSet τ A) = causalPastSet τ A := by
  refine Subset.antisymm ?_ (fun p hp ↦ (mem_causalPastSet_iff τ _ p).mpr ⟨p, hp, .refl τ p⟩)
  intro r hr; rw [mem_causalPastSet_iff] at hr ⊢
  obtain ⟨q, hq, hrq⟩ := hr; rw [mem_causalPastSet_iff] at hq
  obtain ⟨p, hp, hqp⟩ := hq; exact ⟨p, hp, hrq.trans hqp⟩

@[simp, grind =]
theorem causalFutureSet_empty (τ : TimeOrientation g) : causalFutureSet τ ∅ = ∅ :=
  biUnion_empty _

@[simp, grind =]
theorem causalFutureSet_singleton (τ : TimeOrientation g) (p : X) :
    causalFutureSet τ {p} = causalFuture τ p := by
  simp only [causalFutureSet_def, biUnion_singleton]

theorem chronoFutureSet_mono (τ : TimeOrientation g) {A B : Set X} (hAB : A ⊆ B) :
    chronoFutureSet τ A ⊆ chronoFutureSet τ B :=
  biUnion_mono hAB fun _ _ ↦ Subset.rfl

theorem chronoPastSet_mono (τ : TimeOrientation g) {A B : Set X} (hAB : A ⊆ B) :
    chronoPastSet τ A ⊆ chronoPastSet τ B :=
  biUnion_mono hAB fun _ _ ↦ Subset.rfl

theorem chronoFutureSet_union (τ : TimeOrientation g) (A B : Set X) :
    chronoFutureSet τ (A ∪ B) = chronoFutureSet τ A ∪ chronoFutureSet τ B :=
  biUnion_union A B (chronoFuture τ)

theorem chronoPastSet_union (τ : TimeOrientation g) (A B : Set X) :
    chronoPastSet τ (A ∪ B) = chronoPastSet τ A ∪ chronoPastSet τ B :=
  biUnion_union A B (chronoPast τ)

@[simp, grind =]
theorem chronoFutureSet_empty (τ : TimeOrientation g) : chronoFutureSet τ ∅ = ∅ :=
  biUnion_empty _

@[simp, grind =]
theorem chronoPastSet_empty (τ : TimeOrientation g) : chronoPastSet τ ∅ = ∅ :=
  biUnion_empty _

@[simp, grind =]
theorem chronoFutureSet_singleton (τ : TimeOrientation g) (p : X) :
    chronoFutureSet τ {p} = chronoFuture τ p := by
  simp only [chronoFutureSet_def, biUnion_singleton]

@[simp, grind =]
theorem chronoPastSet_singleton (τ : TimeOrientation g) (p : X) :
    chronoPastSet τ {p} = chronoPast τ p := by
  simp only [chronoPastSet_def, biUnion_singleton]

/-! ### 5. Local Timelike Perturbation and Openness of Chronological Cones -/

section ChartHelpers

private def chartTime (τ : TimeOrientation g) (z : X) (y : E) : E :=
  (trivializationAt E (TangentSpace I) z ⟨(extChartAt I z).symm y, τ ((extChartAt I z).symm y)⟩).2

private theorem trivializationAt_symm_chartTime (τ : TimeOrientation g) (z : X) {y : E}
    (hy : y ∈ (extChartAt I z).target) :
    (trivializationAt E (TangentSpace I) z).symm ((extChartAt I z).symm y) (chartTime τ z y) =
      τ ((extChartAt I z).symm y) :=
  (trivializationAt E (TangentSpace I) z).symm_apply_apply_mk
    (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I z).map_target hy) _

omit [IsManifold I ∞ X] in
private theorem continuousAt_extChartAt_symm [I.Boundaryless] (z : X) :
    ContinuousAt (extChartAt I z).symm (extChartAt I z z) :=
  ((contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := ∞) z).contMDiffAt
    (extChartAt_target_mem_nhds (I := I) z)).continuousAt

private theorem continuousAt_chartTime [I.Boundaryless] (τ : TimeOrientation g) (z : X) :
    ContinuousAt (chartTime τ z) (extChartAt I z z) := by
  have h := ((FiberBundle.continuousAt_totalSpace E _).mp
    (τ.contMDiff.continuous.continuousAt.comp (continuousAt_extChartAt_symm (I := I) z))).2
  dsimp only [Function.comp_apply] at h
  change ContinuousAt (fun y ↦ (trivializationAt E (TangentSpace I) z
    ⟨(extChartAt I z).symm y, τ ((extChartAt I z).symm y)⟩).2) (extChartAt I z z)
  rwa [(extChartAt I z).left_inv (mem_extChartAt_source z)] at h

private theorem continuousAt_chartMetric [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : X) :
    ContinuousAt (g.chartMetric z) (extChartAt I z z) :=
  (g.contDiffAt_chartMetric (mem_extChartAt_source z)
    (by rw [I.range_eq_univ, interior_univ]; trivial)).continuousAt

private theorem chartMetric_symm (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : X)
    {y : E} (hy : y ∈ (extChartAt I z).target) (a b : E) :
    g.chartMetric z y a b = g.chartMetric z y b a := by
  rw [g.chartMetric_apply hy, g.chartMetric_apply hy]; exact g.apply_comm _ _ _

private theorem mfderiv_extChartAt_symm_eq_symm [I.Boundaryless]
    (z : X) {y : E} (hy : y ∈ (extChartAt I z).target) (u : E) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y u =
      (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm
        ((extChartAt I z).symm y) u := by
  have hsymm := TangentBundle.symmL_trivializationAt (I := I)
    (by simpa only [extChartAt_source] using (extChartAt I z).map_target hy)
  rw [I.range_eq_univ, mfderivWithin_univ, (extChartAt I z).right_inv hy] at hsymm
  exact (DFunLike.congr_fun hsymm.symm u).trans
    (Trivialization.symmL_apply _
      (by simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
        (extChartAt I z).map_target hy) u)

private theorem chart_velocity_cone [I.Boundaryless] {τ : TimeOrientation g}
    (z : X) {γ : ℝ → X} {u v : ℝ} (huv : u < v) (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v))
    (hvel : ∀ t ∈ Icc u v, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc u v) t))
    (hmaps : MapsTo γ (Icc u v) (extChartAt I z).source) :
    let e := extChartAt I z; let φ : ℝ → E := e ∘ γ; let w : ℝ → E := derivWithin φ (Icc u v)
    ∀ t ∈ Icc u v, g.chartMetric z (φ t) (w t) (w t) ≤ 0 ∧
      g.chartMetric z (φ t) (chartTime τ z (φ t)) (w t) < 0 := by
  intro e φ w t ht
  have hm_t : φ t ∈ e.target := e.map_source (hmaps ht)
  have hsymm_t : MDifferentiableAt 𝓘(ℝ, E) I e.symm (φ t) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds hm_t)).mdifferentiableAt (by simp)
  have hφ_sm : ContDiffOn ℝ ∞ φ (Icc u v) := ((contMDiffOn_extChartAt (x := z)).comp hsm
    fun s hs ↦ by rw [← extChartAt_source (I := I) z]; exact hmaps hs).contDiffOn
  have heq_γ : EqOn γ (e.symm ∘ φ) (Icc u v) := fun s hs ↦ (e.left_inv (hmaps hs)).symm
  have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ heq_γ hs) (heq_γ ht)
  have hfc1 : IsFutureCausalVector τ (curveVelocityLiftWithin I γ (Icc u v) t).proj
      (curveVelocityLiftWithin I γ (Icc u v) t).snd := by
    rw [curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd]; exact hvel t ht
  rw [hlift, curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd] at hfc1
  have hvel_u : curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t =
      mfderiv 𝓘(ℝ, E) I e.symm (φ t) (w t) := by
    rw [curveVelocityWithin_map hsymm_t (uniqueDiffOn_Icc huv t ht)
      (hφ_sm.differentiableOn (by simp) t ht).mdifferentiableWithinAt,
      curveVelocityWithin_eq_derivWithin]
  have hfc := (isFutureCausalVector_iff τ _ _).mp hfc1
  refine ⟨?_, ?_⟩
  · have h1 : g (e.symm (φ t)) (curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t)
        (curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t) ≤ 0 := hfc.1
    rwa [hvel_u, mfderiv_extChartAt_symm_eq_symm z hm_t (w t), ← g.chartMetric_apply hm_t] at h1
  · have h2 : g (e.symm (φ t)) (τ (e.symm (φ t)))
        (curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t) < 0 := hfc.2
    rwa [hvel_u, mfderiv_extChartAt_symm_eq_symm z hm_t (w t),
      ← trivializationAt_symm_chartTime τ z hm_t, ← g.chartMetric_apply hm_t] at h2

end ChartHelpers

section ConeOpenness

private theorem exists_futureTimelike_chart_ball [I.Boundaryless]
    (τ : TimeOrientation g) (z : X) {v₀ : TangentSpace I z}
    (hv₀ : IsFutureTimelikeVector τ z v₀) :
    let v₀E : E := (trivializationAt E (TangentSpace I) z ⟨z, v₀⟩).2
    ∃ (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      (∀ y ∈ ball (extChartAt I z z) r, y ∈ (extChartAt I z).target) ∧
      (∀ y ∈ ball (extChartAt I z z) r, ∀ w ∈ ball v₀E δ,
        IsFutureTimelikeVector τ ((extChartAt I z).symm y)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y w)) := by
  let e := extChartAt I z; let triv := trivializationAt E (TangentSpace I) z
  let v₀E : E := (triv ⟨z, v₀⟩).2; let T := chartTime τ z
  have hp₀ : e.symm (e z) = z := e.left_inv (mem_extChartAt_source z)
  have hsymm_v₀ : triv.symm z v₀E = v₀ :=
    triv.symm_apply_apply_mk (FiberBundle.mem_baseSet_trivializationAt' z) v₀
  have hm₀ := mem_of_mem_nhds (extChartAt_target_mem_nhds (I := I) z)
  have hv₀' := (isFutureTimelikeVector_iff τ z v₀).mp hv₀
  have hneg1 : g.chartMetric z (e z) v₀E v₀E < 0 := by
    rw [g.chartMetric_apply hm₀, hp₀, hsymm_v₀]; exact hv₀'.1
  have hneg2 : g.chartMetric z (e z) (T (e z)) v₀E < 0 := by
    rw [g.chartMetric_apply hm₀, trivializationAt_symm_chartTime τ z hm₀, hp₀, hsymm_v₀]
    exact hv₀'.2
  have htgt : ∀ᶠ p : E × E in 𝓝 (e z, v₀E), p.1 ∈ e.target :=
    continuousAt_fst.preimage_mem_nhds (extChartAt_target_mem_nhds (I := I) z)
  have hBf : ContinuousAt (fun p : E × E ↦ g.chartMetric z p.1) (e z, v₀E) :=
    ContinuousAt.comp (g := g.chartMetric z) (f := Prod.fst) (continuousAt_chartMetric g z)
      continuousAt_fst
  have hB1c : ContinuousAt (fun p : E × E ↦ g.chartMetric z p.1 p.2 p.2) (e z, v₀E) :=
    (hBf.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have hB2c : ContinuousAt (fun p : E × E ↦ g.chartMetric z p.1 (T p.1) p.2) (e z, v₀E) :=
    (hBf.clm_apply (ContinuousAt.comp (g := chartTime τ z) (f := Prod.fst)
      (continuousAt_chartTime τ z) continuousAt_fst)).clm_apply continuousAt_snd
  have hev := htgt.and
    ((hB1c.eventually (gt_mem_nhds hneg1)).and (hB2c.eventually (gt_mem_nhds hneg2)))
  rw [nhds_prod_eq] at hev
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨r, hr, hr_b⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.mem_nhds_iff.mp hU₂
  refine ⟨r, δ, hr, hδ, fun y hy ↦ (hU (hr_b hy) (hδ_b (mem_ball_self hδ))).1, fun y hy w hw ↦ ?_⟩
  obtain ⟨hy_t, hprop⟩ := hU (hr_b hy) (hδ_b hw)
  rw [isFutureTimelikeVector_iff, mfderiv_extChartAt_symm_eq_symm z hy_t w,
    ← g.chartMetric_apply hy_t w w, ← trivializationAt_symm_chartTime τ z hy_t,
    ← g.chartMetric_apply hy_t (T y) w]
  exact hprop

private theorem chart_line_chronoLt [I.Boundaryless] (τ : TimeOrientation g) (z : X)
    {y₁ y₂ : E} {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Icc a b,
      let y := y₁ + ((t - a) / (b - a)) • (y₂ - y₁)
      y ∈ (extChartAt I z).target ∧ IsFutureTimelikeVector τ ((extChartAt I z).symm y)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y ((b - a)⁻¹ • (y₂ - y₁)))) :
    ChronoLt τ ((extChartAt I z).symm y₁) ((extChartAt I z).symm y₂) := by
  let e := extChartAt I z; let line : ℝ → E := fun t ↦ y₁ + ((t - a) / (b - a)) • (y₂ - y₁)
  refine (chronoLt_iff _ _ _).mpr ⟨fun t ↦ e.symm (line t), a, b, .of_contMDiffOn hab
    ((contMDiffOn_extChartAt_symm (n := ∞) z).comp
      (contDiff_const.add (((contDiff_id.sub contDiff_const).div_const (b - a)).smul
        contDiff_const)).contMDiff.contMDiffOn fun t ht ↦ (hseg t ht).1) fun t ht ↦ ?_,
    by dsimp only [e, line]; simp,
    by dsimp only [e, line]; simp [div_self (sub_pos.mpr hab).ne']⟩
  have hsymm_at : MDifferentiableAt 𝓘(ℝ, E) I e.symm (line t) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (hseg t ht).1)).mdifferentiableAt (by simp)
  have hline_d : HasDerivAt line ((b - a)⁻¹ • (y₂ - y₁)) t := by
    simpa [line, one_div] using
      ((((hasDerivAt_id t).sub_const a).div_const (b - a)).smul_const (y₂ - y₁)).const_add y₁
  have hcv : curveVelocityWithin I (e.symm ∘ line) (Icc a b) t =
      mfderiv 𝓘(ℝ, E) I e.symm (line t) ((b - a)⁻¹ • (y₂ - y₁)) := by
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hab t ht)
      (hsymm_at.comp t hline_d.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt,
      curveVelocityWithin_univ]
    exact hsymm_at.curveVelocity_comp_mfderiv hline_d
  change IsFutureTimelikeVector τ (e.symm (line t))
    (curveVelocityWithin I (e.symm ∘ line) (Icc a b) t)
  rw [hcv]; exact (hseg t ht).2

/-- Every neighborhood of a point `p` on a boundaryless time-oriented manifold contains a point
in `chronoFuture τ p`. -/
theorem exists_chronoLt_mem_nhds [I.Boundaryless] (τ : TimeOrientation g) (p : X)
    {U : Set X} (hU : U ∈ 𝓝 p) : ∃ q ∈ U, ChronoLt τ p q := by
  obtain ⟨r, δ, hr, hδ, htgt, hft⟩ :=
    exists_futureTimelike_chart_ball τ p (τ.isFutureTimelikeVector_self p)
  let e := extChartAt I p; let T₀ : E := (trivializationAt E (TangentSpace I) p ⟨p, τ p⟩).2
  have hc_cont : Continuous (fun t : ℝ ↦ e p + t • T₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : e p + (0 : ℝ) • T₀ = e p := by rw [zero_smul, add_zero]
  have hpt : e.symm (e p + (0 : ℝ) • T₀) = p := by
    rw [h0]; exact e.left_inv (mem_extChartAt_source p)
  have hcomp_cont : ContinuousAt (fun t : ℝ ↦ e.symm (e p + t • T₀)) 0 :=
    ContinuousAt.comp (by rw [h0]; exact continuousAt_extChartAt_symm p) hc_cont.continuousAt
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp <| inter_mem
    (hcomp_cont.preimage_mem_nhds (by simpa only [hpt] using hU))
    (hc_cont.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (e p) hr))
  let t₁ : ℝ := ε / 2; have ht₁_pos : 0 < t₁ := half_pos hε_pos
  have ht₁_mem : t₁ ∈ ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht₁_pos.le]; exact half_lt_self hε_pos
  have hmaps : MapsTo (fun t : ℝ ↦ e p + t • T₀) (Icc 0 t₁) (ball (e p) r) := fun t ht ↦ by
    have ht₁b : e p + t₁ • T₀ ∈ ball (e p) r := (hε ht₁_mem).2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₁_pos.le] at ht₁b
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt ht₁b
  refine ⟨e.symm (e p + t₁ • T₀), (hε ht₁_mem).1, ?_⟩
  have hcl := chart_line_chronoLt τ p ht₁_pos fun t ht ↦ by
    have hy_eq : e p + ((t - 0) / (t₁ - 0)) • (e p + t₁ • T₀ - e p) = e p + t • T₀ := by
      simp only [sub_zero, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₁_pos.ne']
    have hw_eq : (t₁ - 0)⁻¹ • (e p + t₁ • T₀ - e p) = T₀ := by
      simp only [sub_zero, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht₁_pos.ne', one_smul]
    dsimp only; rw [hy_eq, hw_eq]; exact ⟨htgt _ (hmaps ht), hft _ (hmaps ht) T₀ (mem_ball_self hδ)⟩
  rwa [e.left_inv (mem_extChartAt_source p)] at hcl

private theorem isPiecewiseFutureTimelikeOn_split_last {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (hγ : IsPiecewiseFutureTimelikeOn τ γ a b) :
    ∃ (u : ℝ) (_ : u < b), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u b) ∧
      (∀ t ∈ Icc u b, IsFutureTimelikeVector τ (γ t) (curveVelocityWithin I γ (Icc u b) t)) ∧
      (u = a ∨ IsPiecewiseFutureTimelikeOn τ γ a u) := by
  obtain ⟨k, q, hpa, hpb, hp, hsm, hvel⟩ := (isPiecewiseFutureTimelikeOn_iff _ _ _ _).mp hγ
  cases k with
  | zero => exact ⟨q 0, hpb ▸ hp 0, hpb ▸ hsm 0, hpb ▸ hvel 0, Or.inl hpa⟩
  | succ k' => exact ⟨q (Fin.last (k' + 1)).castSucc, hpb ▸ hp (Fin.last (k' + 1)),
      hpb ▸ hsm (Fin.last (k' + 1)), hpb ▸ hvel (Fin.last (k' + 1)),
      Or.inr ((isPiecewiseFutureTimelikeOn_iff _ _ _ _).mpr ⟨k', fun i ↦ q i.castSucc, hpa, rfl,
        fun i ↦ hp i.castSucc, fun i ↦ hsm i.castSucc, fun i ↦ hvel i.castSucc⟩)⟩

/-- Openness of the curve-based chronological future `chronoFuture τ p` on any boundaryless
time-oriented manifold. -/
theorem isOpen_chronoFuture_of_boundaryless [I.Boundaryless] (τ : TimeOrientation g) (p : X) :
    IsOpen (chronoFuture τ p) := by
  rw [isOpen_iff_forall_mem_open]; rintro y₀ hy₀
  obtain ⟨γ, a, b, hγ, ha, rfl⟩ := (chronoLt_iff _ _ _).mp ((mem_chronoFuture_iff τ p y₀).mp hy₀)
  obtain ⟨u, hub, hsm_last, hvel_last, hprefix⟩ := isPiecewiseFutureTimelikeOn_split_last hγ
  let v₀ := curveVelocityWithin I γ (Icc u b) b
  have hv₀ : IsFutureTimelikeVector τ (γ b) v₀ := hvel_last b (right_mem_Icc.mpr hub.le)
  let v₀E : E := (trivializationAt E (TangentSpace I) (γ b) ⟨γ b, v₀⟩).2
  obtain ⟨r, δ, hr, hδ, htgt, hft⟩ := exists_futureTimelike_chart_ball τ (γ b) hv₀
  let e := extChartAt I (γ b); let φ : ℝ → E := e ∘ γ
  have hv₀_eq : v₀E = (v₀ : E) := by
    have h1 := continuousLinearMapAt_trivializationAt_self (γ b) v₀
    rwa [(trivializationAt E (TangentSpace I) (γ b)).continuousLinearMapAt_apply_of_mem
      ℝ (FiberBundle.mem_baseSet_trivializationAt' (γ b))] at h1
  have hderiv_b : HasDerivWithinAt φ v₀E (Icc u b) b := by
    simpa only [φ, v₀, hv₀_eq] using hasDerivWithinAt_extChartAt_comp_curve
      (hasMFDerivWithinAt_curveVelocityWithin
        (hsm_last.mdifferentiableOn (by simp) b (right_mem_Icc.mpr hub.le)))
  have hslope : Tendsto (fun s : ℝ ↦ (b - s)⁻¹ • (e (γ b) - φ s)) (𝓝[Ico u b] b) (𝓝 v₀E) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv_b).mono_left
      (nhdsWithin_mono b fun _ hs ↦ ⟨Ico_subset_Icc_self hs, hs.2.ne⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [slope_def_module, show (s - b)⁻¹ = -(b - s)⁻¹ by rw [← neg_sub b s, neg_inv],
      show φ s - φ b = -(e (γ b) - φ s) by simp [φ], neg_smul, smul_neg, neg_neg]
  have hsrc_mem : γ ⁻¹' e.source ∈ 𝓝[Ico u b] b := nhdsWithin_mono b Ico_subset_Icc_self <|
    (hsm_last.continuousOn b (right_mem_Icc.mpr hub.le)).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := I) (γ b)).mem_nhds (mem_extChartAt_source (I := I) (γ b)))
  have hball_mem : φ ⁻¹' ball (e (γ b)) (r / 2) ∈ 𝓝[Ico u b] b :=
    (((continuousAt_extChartAt (γ b)).continuousWithinAt.comp
      (hsm_last.continuousOn b (right_mem_Icc.mpr hub.le)) (fun _ _ ↦ mem_univ _)).mono
      Ico_subset_Icc_self).tendsto (Metric.ball_mem_nhds (e (γ b)) (half_pos hr))
  obtain ⟨η, hη, hη_mem⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem hsrc_mem (inter_mem hball_mem (hslope (Metric.ball_mem_nhds v₀E (half_pos hδ)))))
  let s₀ : ℝ := max ((u + b) / 2) (b - η / 2)
  have hs₀_u : u < s₀ := lt_max_iff.mpr (Or.inl (by linarith))
  have hs₀_b : s₀ < b := max_lt (by linarith) (by linarith)
  obtain ⟨hs₀_src, hs₀_ball, hs₀_slope⟩ := hη_mem ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [le_max_right ((u + b) / 2) (b - η / 2)],
      by linarith [le_max_right ((u + b) / 2) (b - η / 2)]⟩, hs₀_u.le, hs₀_b⟩
  let ρ : ℝ := min (r / 2) ((b - s₀) * (δ / 2))
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (mul_pos (sub_pos.mpr hs₀_b) (half_pos hδ))
  refine ⟨e.source ∩ e ⁻¹' ball (e (γ b)) ρ, ?_,
    (continuousOn_extChartAt (γ b)).isOpen_inter_preimage (isOpen_extChartAt_source (γ b))
      isOpen_ball, ⟨mem_extChartAt_source (γ b), by simpa using hρ_pos⟩⟩
  rintro y ⟨hy_src, hy_ball⟩
  let w_q : E := (b - s₀)⁻¹ • (e y - φ s₀)
  have hw_q : w_q ∈ ball v₀E δ := by
    have h1 : ‖w_q - (b - s₀)⁻¹ • (e (γ b) - φ s₀)‖ < δ / 2 := by
      rw [show w_q - (b - s₀)⁻¹ • (e (γ b) - φ s₀) = (b - s₀)⁻¹ • (e y - e (γ b)) by
        simp only [w_q, ← smul_sub, sub_sub_sub_cancel_right], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hs₀_b).le)]
      have hq_d := (Metric.mem_ball.mp hy_ball).trans_le (min_le_right _ _)
      rw [dist_eq_norm] at hq_d
      calc (b - s₀)⁻¹ * ‖e y - e (γ b)‖ < (b - s₀)⁻¹ * ((b - s₀) * (δ / 2)) :=
            mul_lt_mul_of_pos_left hq_d (inv_pos.mpr (sub_pos.mpr hs₀_b))
        _ = δ / 2 := inv_mul_cancel_left₀ (sub_pos.mpr hs₀_b).ne' _
    have h2 : dist ((b - s₀)⁻¹ • (e (γ b) - φ s₀)) v₀E < δ / 2 := hs₀_slope
    have htri := dist_triangle w_q ((b - s₀)⁻¹ • (e (γ b) - φ s₀)) v₀E
    rw [Metric.mem_ball]; simp only [dist_eq_norm] at h2 htri ⊢; linarith
  have hseg_ft : ChronoLt τ (γ s₀) y := by
    have hcl := chart_line_chronoLt τ (γ b) hs₀_b fun t ht ↦ by
      have hsub_r := Metric.ball_subset_ball (half_le_self hr.le) (x := e (γ b))
      have hden : 0 < b - s₀ := sub_pos.mpr hs₀_b
      have hy_mem : φ s₀ + ((t - s₀) / (b - s₀)) • (e y - φ s₀) ∈ ball (e (γ b)) r :=
        (convex_ball (e (γ b)) r).segment_subset (hsub_r hs₀_ball)
          (hsub_r (Metric.ball_subset_ball (min_le_left _ _) hy_ball))
          ⟨1 - (t - s₀) / (b - s₀), (t - s₀) / (b - s₀),
            sub_nonneg.mpr ((div_le_one hden).mpr (by linarith [ht.2])),
            div_nonneg (sub_nonneg.mpr ht.1) hden.le, by ring,
            by simp only [smul_sub, sub_smul, one_smul]; abel⟩
      exact ⟨htgt _ hy_mem, hft _ hy_mem w_q hw_q⟩
    dsimp only [φ, Function.comp_apply, e] at hcl
    rwa [e.left_inv hs₀_src, e.left_inv hy_src] at hcl
  have hmid : IsPiecewiseFutureTimelikeOn τ γ u s₀ :=
    .of_contMDiffOn hs₀_u (hsm_last.mono (Icc_subset_Icc_right hs₀_b.le)) fun t ht ↦ by
      rw [curveVelocityWithin_subset (Icc_subset_Icc_right hs₀_b.le) (uniqueDiffOn_Icc hs₀_u t ht)
        (hsm_last.mdifferentiableOn (by simp) t (Icc_subset_Icc_right hs₀_b.le ht))]
      exact hvel_last t (Icc_subset_Icc_right hs₀_b.le ht)
  have hpre : ChronoLt τ p (γ s₀) := hprefix.elim
    (fun h ↦ (chronoLt_iff _ _ _).mpr ⟨γ, u, s₀, hmid, h ▸ ha, rfl⟩)
    (fun hp ↦ (chronoLt_iff _ _ _).mpr ⟨γ, a, s₀, hp.trans hmid, ha, rfl⟩)
  exact (mem_chronoFuture_iff τ p y).mpr (hpre.trans hseg_ft)

/-- Openness of the curve-based chronological past `chronoPast τ p` on any boundaryless
time-oriented manifold. -/
theorem isOpen_chronoPast_of_boundaryless [I.Boundaryless] (τ : TimeOrientation g) (p : X) :
    IsOpen (chronoPast τ p) := by
  rw [← chronoFuture_reverse_eq_chronoPast]
  exact isOpen_chronoFuture_of_boundaryless (reverseTimeOrientation τ) p

theorem isOpen_chronoFutureSet [I.Boundaryless] (τ : TimeOrientation g) (A : Set X) :
    IsOpen (chronoFutureSet τ A) :=
  isOpen_biUnion fun p _ ↦ isOpen_chronoFuture_of_boundaryless τ p

theorem isOpen_chronoPastSet [I.Boundaryless] (τ : TimeOrientation g) (A : Set X) :
    IsOpen (chronoPastSet τ A) :=
  isOpen_biUnion fun p _ ↦ isOpen_chronoPast_of_boundaryless τ p

/-- Openness of the strict chronological future `I⁺(p)` on any `T₁` boundaryless time-oriented
manifold. -/
theorem isOpen_chronologicalFuture [T1Space X] [I.Boundaryless] (τ : TimeOrientation g)
    (p : X) : IsOpen (chronologicalFuture τ p) := by
  rw [chronologicalFuture_eq_chronoFuture_diff_singleton]
  exact (isOpen_chronoFuture_of_boundaryless τ p).sdiff isClosed_singleton

/-- Openness of the strict chronological past `I⁻(p)` on any `T₁` boundaryless time-oriented
manifold. -/
theorem isOpen_chronologicalPast [T1Space X] [I.Boundaryless] (τ : TimeOrientation g)
    (p : X) : IsOpen (chronologicalPast τ p) := by
  rw [chronologicalPast_eq_chronoPast_diff_singleton]
  exact (isOpen_chronoPast_of_boundaryless τ p).sdiff isClosed_singleton

theorem isOpen_chronologicalFutureSet [T1Space X] [I.Boundaryless] (τ : TimeOrientation g)
    (A : Set X) : IsOpen (chronologicalFutureSet τ A) :=
  isOpen_biUnion fun p _ ↦ isOpen_chronologicalFuture τ p

theorem isOpen_chronologicalPastSet [T1Space X] [I.Boundaryless] (τ : TimeOrientation g)
    (A : Set X) : IsOpen (chronologicalPastSet τ A) :=
  isOpen_biUnion fun p _ ↦ isOpen_chronologicalPast τ p

end ConeOpenness

/-! ### 6. Piecewise-Smooth Lorentzian Push-Up Lemmas -/

section PushUp

private theorem isFutureCausalCurveOn_piece_right {τ : TimeOrientation g}
    {γ : ℝ → X} {a b t₀ : ℝ} (hγ : IsFutureCausalCurveOn τ γ a b) (hat : a ≤ t₀) (htb : t₀ < b) :
    ∃ u₁, t₀ < u₁ ∧ u₁ ≤ b ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc t₀ u₁) ∧
      ∀ t ∈ Icc t₀ u₁,
        IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc t₀ u₁) t) :=
  hγ.induction_on (P := fun u v ↦ ∀ t₀, u ≤ t₀ → t₀ < v → ∃ u₁, t₀ < u₁ ∧ u₁ ≤ v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc t₀ u₁) ∧
      ∀ t ∈ Icc t₀ u₁, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc t₀ u₁) t))
    (fun _ v _ hsm hvel t₀ hut htv ↦ ⟨v, htv, le_rfl, hsm.mono (Icc_subset_Icc_left hut),
      fun t ht ↦ by
        rw [curveVelocityWithin_subset (Icc_subset_Icc_left hut) (uniqueDiffOn_Icc htv t ht)
          (hsm.mdifferentiableOn (by simp) t (Icc_subset_Icc_left hut ht))]
        exact hvel t (Icc_subset_Icc_left hut ht)⟩)
    (fun _ v _ _ hvw ih₁ ih₂ t₀ hut htw ↦ (lt_or_ge t₀ v).elim
      (fun htv ↦ let ⟨u₁, h1, h2, hs, hv⟩ := ih₁ t₀ hut htv; ⟨u₁, h1, h2.trans hvw.le, hs, hv⟩)
      fun hvt ↦ ih₂ t₀ hvt htw) t₀ hat htb

private theorem chart_linear_perturbation_causal
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {T : E → E} {y₀ w₀ e₀ : E} {U_tgt P_past : Set E}
    {u w : ℝ → E} {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) (hU_tgt : U_tgt ∈ 𝓝 y₀)
    (hB_smooth : ContDiffAt ℝ ∞ B y₀) (hT_cont : ContinuousAt T y₀) (hT_y₀ : T y₀ = e₀)
    (hB_symm : ∀ y ∈ U_tgt, ∀ a b : E, B y a b = B y b a)
    (hB_e₀ : B y₀ e₀ e₀ < 0) (hB_w₀ : B y₀ e₀ w₀ < 0)
    (hu_cont : ContinuousOn u (Icc t₀ t₁)) (hu₀ : u t₀ = y₀) (hu_tgt : MapsTo u (Icc t₀ t₁) U_tgt)
    (hw_cont : ContinuousOn w (Icc t₀ t₁)) (hw₀ : w t₀ = w₀)
    (h_causal : ∀ t ∈ Icc t₀ t₁, B (u t) (w t) (w t) ≤ 0) (hP_open : IsOpen P_past)
    (hnear : ∀ δ > 0, ∃ s₁ ∈ Ioo t₀ (min t₁ (t₀ + δ)), u s₁ ∈ P_past) :
    ∃ s₁ ∈ Ioo t₀ t₁, ∃ ε > 0,
      u s₁ + (ε * (s₁ - t₀)) • e₀ ∈ P_past ∧
      ∀ t ∈ Icc t₀ s₁,
        let y := u t + (ε * (t - t₀)) • e₀
        let v := w t + ε • e₀
        y ∈ U_tgt ∧ B y v v < 0 ∧ B y (T y) v < 0 := by
  let m₁ : ℝ := -(B y₀ e₀ w₀) / 2; have hm₁_pos : 0 < m₁ := half_pos (neg_pos.mpr hB_w₀)
  obtain ⟨L_B, U_B, hU_B, hB_lip⟩ := (hB_smooth.of_le (by simp)).exists_lipschitzOnWith
  have hB_e₀_c : ContinuousAt (fun y : E ↦ B y e₀ e₀) y₀ :=
    (hB_smooth.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hB_T_c : ContinuousAt (fun p : E × E ↦ B p.1 (T p.1) p.2) (y₀, w₀) :=
    ((hB_smooth.continuousAt.comp continuousAt_fst).clm_apply
      (hT_cont.comp continuousAt_fst)).clm_apply continuousAt_snd
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hU_tgt hU_B) (hB_e₀_c (gt_mem_nhds hB_e₀)))
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
    (hB_T_c (gt_mem_nhds (show B y₀ (T y₀) w₀ < 0 by rwa [hT_y₀])))
  let r₀ : ℝ := min r₁ r₂; have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht₀₁.le
  have hbw : ContinuousWithinAt (fun t ↦ B (u t) e₀ (w t)) (Icc t₀ t₁) t₀ :=
    (((hu₀ ▸ hB_smooth.continuousAt).comp_continuousWithinAt (hu_cont t₀ ht₀_mem)).clm_apply
      continuousWithinAt_const).clm_apply (hw_cont t₀ ht₀_mem)
  have hu_nhds : u ⁻¹' ball y₀ (r₀ / 2) ∈ 𝓝[Icc t₀ t₁] t₀ :=
    (hu_cont t₀ ht₀_mem) (by rw [hu₀]; exact Metric.ball_mem_nhds y₀ (half_pos hr₀))
  have hbw_nhds : (fun t ↦ B (u t) e₀ (w t)) ⁻¹' Iic (-m₁) ∈ 𝓝[Icc t₀ t₁] t₀ :=
    hbw (Iic_mem_nhds (show B (u t₀) e₀ (w t₀) < -m₁ by rw [hu₀, hw₀]; dsimp [m₁]; linarith))
  have hw_nhds : w ⁻¹' ball w₀ (min (r₀ / 2) 1) ∈ 𝓝[Icc t₀ t₁] t₀ :=
    (hw_cont t₀ ht₀_mem)
    (by rw [hw₀]; exact Metric.ball_mem_nhds w₀ (lt_min (half_pos hr₀) one_pos))
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem hu_nhds (inter_mem hbw_nhds hw_nhds))
  let M_w : ℝ := (‖w₀‖ + 1 + ‖e₀‖) ^ 2 + 1
  let δ_lip : ℝ := m₁ / (((L_B : ℝ) * ‖e₀‖ + 1) * M_w); have hδ_lip_pos : 0 < δ_lip := by positivity
  obtain ⟨s₁, hs₁_ioo, hs₁_P⟩ :=
    hnear (min (η / 2) (δ_lip / 2)) (lt_min (half_pos hη) (half_pos hδ_lip_pos))
  have hs₁_gt : t₀ < s₁ := hs₁_ioo.1
  have hs₁_lt_t₁ : s₁ < t₁ := lt_of_lt_of_le hs₁_ioo.2 (min_le_left _ _)
  let ε_max : ℝ := min 1 (r₀ / (2 * ((s₁ - t₀ + 1) * (‖e₀‖ + 1))))
  have hε_max_pos : 0 < ε_max := by positivity
  obtain ⟨η₃, hη₃, hη₃_sub⟩ := Metric.mem_nhds_iff.mp <|
    (by fun_prop : ContinuousAt (fun ε : ℝ ↦ u s₁ + (ε * (s₁ - t₀)) • e₀) 0).preimage_mem_nhds <|
      by simpa only [zero_mul, zero_smul, add_zero] using hP_open.mem_nhds hs₁_P
  let ε : ℝ := min (ε_max / 2) (η₃ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε_max_pos) (half_pos hη₃)
  have hε_le_one : ε ≤ 1 :=
    (min_le_left _ _).trans ((half_lt_self hε_max_pos).le.trans (min_le_left _ _))
  refine ⟨s₁, ⟨hs₁_gt, hs₁_lt_t₁⟩, ε, hε_pos, hη₃_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hη₃)), fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc t₀ t₁ := ⟨ht.1, ht.2.trans hs₁_lt_t₁.le⟩
  obtain ⟨hu_r2, hw_b, hw_m⟩ := hη_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have : t - t₀ < min (η / 2) (δ_lip / 2) := by
      linarith [ht.2, hs₁_ioo.2, min_le_right t₁ (t₀ + min (η / 2) (δ_lip / 2))]
    linarith [min_le_left (η / 2) (δ_lip / 2)], ht_Icc⟩
  obtain ⟨_, hw_1⟩ := lt_min_iff.mp (Metric.mem_ball.mp hw_m)
  have hε_r0 : ε * ((s₁ - t₀ + 1) * (‖e₀‖ + 1)) < r₀ / 2 := by
    have h1 : ε < r₀ / (2 * ((s₁ - t₀ + 1) * (‖e₀‖ + 1))) := (min_le_left _ _).trans_lt
      ((half_lt_self hε_max_pos).trans_le (min_le_right _ _))
    have hden : 0 < (s₁ - t₀ + 1) * (‖e₀‖ + 1) := by positivity
    exact (mul_lt_mul_of_pos_right h1 hden).trans_eq (by field_simp [hden.ne'])
  have hy_ball : u t + (ε * (t - t₀)) • e₀ ∈ ball y₀ r₀ := by
    have hdiff : dist (u t + (ε * (t - t₀)) • e₀) (u t) < r₀ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hε_pos.le (sub_nonneg.mpr ht.1)), mul_assoc]
      exact lt_of_le_of_lt (by have := ht.2; gcongr <;> linarith) hε_r0
    exact (dist_triangle _ (u t) y₀).trans_lt (add_lt_add hdiff hu_r2 |>.trans_eq (add_halves r₀))
  have hw_ball : w t + ε • e₀ ∈ ball w₀ r₀ := by
    have hdiff : ‖ε • e₀‖ < r₀ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      have h2 : ε * ‖e₀‖ ≤ ε * ((s₁ - t₀ + 1) * (‖e₀‖ + 1)) := by
        rw [← mul_one ‖e₀‖, mul_comm ‖e₀‖ 1]; gcongr <;> linarith [hs₁_gt]
      linarith
    rw [Metric.mem_ball, dist_eq_norm, show w t + ε • e₀ - w₀ = (w t - w₀) + ε • e₀ by abel]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add (by rwa [← dist_eq_norm]) hdiff).trans_eq (add_halves r₀))
  obtain ⟨⟨hy_tgt, hy_U⟩, -⟩ := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy_ball)
  obtain ⟨⟨-, hu_U⟩, hBu_e₀⟩ :=
    hr₁_sub (Metric.ball_subset_ball ((half_le_self hr₀.le).trans (min_le_left _ _)) hu_r2)
  have hp_r2 : (u t + (ε * (t - t₀)) • e₀, w t + ε • e₀) ∈ ball (y₀, w₀) r₂ := by
    rw [Metric.mem_ball, Prod.dist_eq]; dsimp only
    exact max_lt (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hy_ball))
      (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hw_ball))
  refine ⟨hy_tgt, ?_, hr₂_sub hp_r2⟩
  have hexp : B (u t) (w t + ε • e₀) (w t + ε • e₀) ≤ -2 * ε * m₁ := by
    have hw_b' : B (u t) e₀ (w t) ≤ -m₁ := hw_b; have hBu_e₀' : B (u t) e₀ e₀ < 0 := hBu_e₀
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hB_symm (u t) (hu_tgt ht_Icc) (w t) e₀]
    nlinarith [h_causal t ht_Icc, hw_b', hBu_e₀', sq_nonneg ε, hε_pos]
  have hdiff_B :
      ‖B (u t + (ε * (t - t₀)) • e₀) - B (u t)‖ ≤ (L_B : ℝ) * (ε * (s₁ - t₀) * ‖e₀‖) := by
    have hdist := hB_lip.dist_le_mul (u t + (ε * (t - t₀)) • e₀) hy_U (u t) hu_U
    rw [dist_eq_norm (E := E →L[ℝ] E →L[ℝ] ℝ), dist_eq_norm (E := E), add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (mul_nonneg hε_pos.le (sub_nonneg.mpr ht.1))] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (by have := ht.2; gcongr) L_B.coe_nonneg)
  have hv_norm : ‖w t + ε • e₀‖ ≤ ‖w₀‖ + 1 + ‖e₀‖ := by
    rw [dist_eq_norm] at hw_1
    have hw_n : ‖w t‖ ≤ ‖w₀‖ + 1 := by linarith [norm_sub_norm_le (w t) w₀]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]; nlinarith [hw_n, hε_le_one, norm_nonneg e₀])
  have hdiff_val : |(B (u t + (ε * (t - t₀)) • e₀) - B (u t)) (w t + ε • e₀) (w t + ε • e₀)| ≤
      ε * m₁ := by
    have h1 : |(B (u t + (ε * (t - t₀)) • e₀) - B (u t)) (w t + ε • e₀) (w t + ε • e₀)| ≤
        ‖B (u t + (ε * (t - t₀)) • e₀) - B (u t)‖ * M_w := by
      rw [← Real.norm_eq_abs]
      refine ((B (u t + (ε * (t - t₀)) • e₀) - B (u t)).le_opNorm₂
        (w t + ε • e₀) (w t + ε • e₀)).trans ?_
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
      calc ‖w t + ε • e₀‖ * ‖w t + ε • e₀‖ = ‖w t + ε • e₀‖ ^ 2 := (sq _).symm
        _ ≤ (‖w₀‖ + 1 + ‖e₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
        _ ≤ M_w := le_add_of_nonneg_right zero_le_one
    have hs₁_δ : s₁ - t₀ < δ_lip := by
      linarith [hs₁_ioo.2, min_le_right t₁ (t₀ + min (η / 2) (δ_lip / 2)),
        min_le_right (η / 2) (δ_lip / 2), half_lt_self hδ_lip_pos]
    have hden : 0 < ((L_B : ℝ) * ‖e₀‖ + 1) * M_w := by positivity
    have hle : ((L_B : ℝ) * ‖e₀‖ + 1) * M_w * (s₁ - t₀) ≤ m₁ :=
      (mul_le_mul_of_nonneg_left hs₁_δ.le hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
    have hM : 0 ≤ M_w := by positivity
    exact h1.trans ((mul_le_mul_of_nonneg_right hdiff_B hM).trans
      (by nlinarith [hε_pos, sub_nonneg.mpr hs₁_gt.le, mul_nonneg hε_pos.le hM]))
  have hsub_eq : B (u t + (ε * (t - t₀)) • e₀) (w t + ε • e₀) (w t + ε • e₀) =
      B (u t) (w t + ε • e₀) (w t + ε • e₀) +
        (B (u t + (ε * (t - t₀)) • e₀) - B (u t)) (w t + ε • e₀) (w t + ε • e₀) := by
    simp only [sub_apply]; ring
  rw [hsub_eq]; have hle := (abs_le.mp hdiff_val).2; nlinarith [hexp, hε_pos, hm₁_pos]

private theorem exists_chronoLt_of_smooth_piece [I.Boundaryless] {τ : TimeOrientation g}
    {γ : ℝ → X} {t₀ u₁ : ℝ} {z : X} (ht₀u₁ : t₀ < u₁)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc t₀ u₁))
    (hvel : ∀ t ∈ Icc t₀ u₁, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc t₀ u₁) t))
    (hnear : ∀ δ > 0, ∃ s₁ ∈ Ioo t₀ (min u₁ (t₀ + δ)), ChronoLt τ (γ s₁) z) :
    ChronoLt τ (γ t₀) z := by
  let e := extChartAt I (γ t₀); let triv := trivializationAt E (TangentSpace I) (γ t₀)
  let y₀ : E := e (γ t₀); let u : ℝ → E := e ∘ γ; let T := chartTime τ (γ t₀)
  let e₀ : E := T y₀; let v₀ := curveVelocityWithin I γ (Icc t₀ u₁) t₀
  let w₀ : E := (triv ⟨γ t₀, v₀⟩).2
  have hp₀ : e.symm y₀ = γ t₀ := e.left_inv (mem_extChartAt_source (I := I) (γ t₀))
  have hm₀ : y₀ ∈ e.target := mem_of_mem_nhds (extChartAt_target_mem_nhds (I := I) (γ t₀))
  have hz_b : γ t₀ ∈ triv.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
  have hsymm_e₀ : triv.symm (γ t₀) e₀ = τ (γ t₀) :=
    hp₀ ▸ trivializationAt_symm_chartTime τ (γ t₀) hm₀
  have hsymm_w₀ : triv.symm (γ t₀) w₀ = v₀ := triv.symm_apply_apply_mk hz_b v₀
  have hneg_w₀ : g.chartMetric (γ t₀) y₀ e₀ w₀ < 0 := by
    rw [g.chartMetric_apply hm₀, hp₀, hsymm_e₀, hsymm_w₀]
    exact ((isFutureCausalVector_iff τ _ _).mp (hvel t₀ (left_mem_Icc.mpr ht₀u₁.le))).2
  have hneg_e₀ : g.chartMetric (γ t₀) y₀ e₀ e₀ < 0 := by
    rw [g.chartMetric_apply hm₀, hp₀, hsymm_e₀]; exact τ.timelike (γ t₀)
  have hB_smooth : ContDiffAt ℝ ∞ (g.chartMetric (γ t₀)) y₀ := g.contDiffAt_chartMetric
    (mem_extChartAt_source (I := I) (γ t₀)) (by rw [I.range_eq_univ, interior_univ]; trivial)
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (hsm.continuousOn t₀ (left_mem_Icc.mpr ht₀u₁.le)).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := I) (γ t₀)).mem_nhds (mem_extChartAt_source (I := I) (γ t₀)))
  let t₁ : ℝ := t₀ + min (u₁ - t₀) (η₁ / 2)
  have ht₀₁ : t₀ < t₁ := by linarith [lt_min (sub_pos.mpr ht₀u₁) (half_pos hη₁)]
  have hsub_u : Icc t₀ t₁ ⊆ Icc t₀ u₁ :=
    Icc_subset_Icc_right (by linarith [min_le_left (u₁ - t₀) (η₁ / 2)])
  have hmaps_src : MapsTo γ (Icc t₀ t₁) e.source := fun t ht ↦ hη₁_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, min_le_right (u₁ - t₀) (η₁ / 2)], hsub_u ht⟩
  have hu_sm : ContDiffOn ℝ ∞ u (Icc t₀ t₁) := ((contMDiffOn_extChartAt (x := γ t₀)).comp
    (hsm.mono hsub_u) fun t ht ↦ by
      rw [← extChartAt_source (I := I) (γ t₀)]; exact hmaps_src ht).contDiffOn
  let w : ℝ → E := derivWithin u (Icc t₀ t₁)
  have hw₀ : w t₀ = w₀ := by
    have h1 := hasDerivWithinAt_extChartAt_comp_curve (hasMFDerivWithinAt_curveVelocityWithin
      (hsm.mdifferentiableOn (by simp) t₀ (left_mem_Icc.mpr ht₀u₁.le)))
    have hclm : w₀ = (v₀ : E) := by
      have h2 := continuousLinearMapAt_trivializationAt_self (γ t₀) v₀
      rwa [triv.continuousLinearMapAt_apply_of_mem ℝ hz_b] at h2
    exact (by rw [hclm]; exact h1.mono hsub_u : HasDerivWithinAt u w₀ (Icc t₀ t₁) t₀).derivWithin
      (uniqueDiffOn_Icc ht₀₁ t₀ (left_mem_Icc.mpr ht₀₁.le))
  have h_causal : ∀ t ∈ Icc t₀ t₁, g.chartMetric (γ t₀) (u t) (w t) (w t) ≤ 0 := fun t ht ↦
    (chart_velocity_cone (γ t₀) ht₀₁ (hsm.mono hsub_u) (fun s hs ↦ by
      rw [curveVelocityWithin_subset hsub_u (uniqueDiffOn_Icc ht₀₁ s hs)
        (hsm.mdifferentiableOn (by simp) s (hsub_u hs))]
      exact hvel s (hsub_u hs)) hmaps_src t ht).1
  obtain ⟨s₁, hs₁_ioo, ε, _, hε_end, h_pert⟩ := chart_linear_perturbation_causal ht₀₁
    (extChartAt_target_mem_nhds (I := I) (γ t₀)) hB_smooth (continuousAt_chartTime τ (γ t₀)) rfl
    (fun y hy ↦ chartMetric_symm g (γ t₀) hy) hneg_e₀ hneg_w₀ hu_sm.continuousOn rfl
    (fun t ht ↦ e.map_source (hmaps_src ht))
    (hu_sm.continuousOn_derivWithin (uniqueDiffOn_Icc ht₀₁) (by simp)) hw₀ h_causal
    ((contMDiffOn_extChartAt_symm (n := ∞) (γ t₀)).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (γ t₀)) (isOpen_chronoPast_of_boundaryless τ z))
    fun δ hδ ↦ by
      obtain ⟨s₁, hs₁, hlt⟩ := hnear (min (t₁ - t₀) δ) (lt_min (sub_pos.mpr ht₀₁) hδ)
      have hm1 : s₁ < t₁ := by
        linarith [hs₁.2, min_le_right u₁ (t₀ + min (t₁ - t₀) δ), min_le_left (t₁ - t₀) δ]
      have hm2 : s₁ < t₀ + δ := by
        linarith [hs₁.2, min_le_right u₁ (t₀ + min (t₁ - t₀) δ), min_le_right (t₁ - t₀) δ]
      exact ⟨s₁, ⟨hs₁.1, lt_min hm1 hm2⟩, e.map_source (hmaps_src ⟨hs₁.1.le, hm1.le⟩),
        by change ChronoLt τ (e.symm (u s₁)) z
           simpa only [u, Function.comp_apply, e.left_inv (hmaps_src ⟨hs₁.1.le, hm1.le⟩)] using hlt⟩
  let u_pert : ℝ → E := fun t ↦ u t + (ε * (t - t₀)) • e₀
  let γ_pert : ℝ → X := fun t ↦ e.symm (u_pert t)
  have hγ_pert_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ_pert (Icc t₀ s₁) :=
    (contMDiffOn_extChartAt_symm (n := ∞) (γ t₀)).comp
      ((hu_sm.mono (Icc_subset_Icc_right hs₁_ioo.2.le)).add
        ((contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).smul
          contDiffOn_const)).contMDiffOn fun t ht ↦ (h_pert t ht).1
  have hγ_pert_vel : ∀ t ∈ Icc t₀ s₁, IsFutureTimelikeVector τ (γ_pert t)
      (curveVelocityWithin I γ_pert (Icc t₀ s₁) t) := fun t ht ↦ by
    obtain ⟨hm_t, hB1, hB2⟩ := h_pert t ht
    have hd_lin : HasDerivAt (fun s : ℝ ↦ ε * (s - t₀)) ε t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₀).const_mul ε
    have hpert_d : HasDerivWithinAt u_pert (w t + ε • e₀) (Icc t₀ s₁) t :=
      ((hu_sm.differentiableOn (by simp) t ⟨ht.1, ht.2.trans hs₁_ioo.2.le⟩).hasDerivWithinAt.mono
        (Icc_subset_Icc_right hs₁_ioo.2.le)).add (hd_lin.smul_const e₀).hasDerivWithinAt
    have hsymm_at : MDifferentiableAt 𝓘(ℝ, E) I e.symm (u_pert t) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) (γ t₀)).contMDiffAt
        ((isOpen_extChartAt_target (γ t₀)).mem_nhds hm_t)).mdifferentiableAt (by simp)
    have hcv : curveVelocityWithin I γ_pert (Icc t₀ s₁) t =
        mfderiv 𝓘(ℝ, E) I e.symm (u_pert t) (w t + ε • e₀) := by
      change curveVelocityWithin I (e.symm ∘ u_pert) (Icc t₀ s₁) t = _
      rw [curveVelocityWithin_map hsymm_at (uniqueDiffOn_Icc hs₁_ioo.1 t ht)
          hpert_d.differentiableWithinAt.mdifferentiableWithinAt,
        curveVelocityWithin_eq_derivWithin, hpert_d.derivWithin (uniqueDiffOn_Icc hs₁_ioo.1 t ht)]
    rw [isFutureTimelikeVector_iff, hcv, mfderiv_extChartAt_symm_eq_symm (γ t₀) hm_t (w t + ε • e₀)]
    refine ⟨by rw [← g.chartMetric_apply hm_t]; exact hB1, ?_⟩
    change g (e.symm (u_pert t)) (τ (e.symm (u_pert t))) _ < 0
    rw [← trivializationAt_symm_chartTime τ (γ t₀) hm_t, ← g.chartMetric_apply hm_t]; exact hB2
  exact ChronoLt.trans ((chronoLt_iff _ _ _).mpr
    ⟨γ_pert, t₀, s₁, .of_contMDiffOn hs₁_ioo.1 hγ_pert_sm hγ_pert_vel,
      by simp only [γ_pert, u_pert, sub_self, mul_zero, zero_smul, add_zero, u]; exact hp₀,
      rfl⟩) hε_end.2

/-- **Piecewise-smooth push-up lemma (causal then chronological)**: in arbitrary dimension on any
boundaryless time-oriented manifold, `CausalLe τ p q` and `ChronoLt τ q r` imply `ChronoLt τ p r`.
-/
theorem causalLe_trans_chronoLt [I.Boundaryless] {τ : TimeOrientation g} {p q r : X}
    (hpq : CausalLe τ p q) (hqr : ChronoLt τ q r) : ChronoLt τ p r := by
  rcases (causalLe_iff τ p q).mp hpq with rfl | ⟨γ, a, b, hγ, ha, hb⟩
  · exact hqr
  let S : Set ℝ := {t ∈ Icc a b | ChronoLt τ (γ t) r}
  have hbS : b ∈ S := ⟨right_mem_Icc.mpr hγ.lt.le, hb ▸ hqr⟩
  have hbdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩; let t₀ : ℝ := sInf S
  have hat₀ : a ≤ t₀ := le_csInf ⟨b, hbS⟩ fun _ ht ↦ ht.1.1
  have ht₀b : t₀ ≤ b := csInf_le hbdd hbS
  by_cases ht₀_mem : t₀ ∈ S
  · by_cases hat : t₀ = a
    · rw [← ha, ← hat]; exact ht₀_mem.2
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp <|
      (hγ.continuousOn t₀ ht₀_mem.1).preimage_mem_nhdsWithin
        ((isOpen_chronoPast_of_boundaryless τ r).mem_nhds ht₀_mem.2)
    let t' : ℝ := max ((a + t₀) / 2) (t₀ - η / 2)
    have ht'_lt : t' < t₀ := max_lt (by linarith [lt_of_le_of_ne hat₀ (Ne.symm hat)]) (by linarith)
    exact (ht'_lt.not_ge (csInf_le hbdd ⟨⟨(le_max_left _ _).trans' (by linarith),
      ht'_lt.le.trans ht₀b⟩, hη_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [le_max_right ((a + t₀) / 2) (t₀ - η / 2)],
          by linarith [le_max_right ((a + t₀) / 2) (t₀ - η / 2)]⟩,
        ⟨(le_max_left _ _).trans' (by linarith), ht'_lt.le.trans ht₀b⟩⟩⟩)).elim
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀b fun h ↦ ht₀_mem (h ▸ hbS)
  obtain ⟨u₁, ht₀u₁, -, hsm, hvel⟩ := isFutureCausalCurveOn_piece_right hγ hat₀ ht₀_lt
  exfalso; apply ht₀_mem; refine ⟨⟨hat₀, ht₀b⟩, ?_⟩
  refine exists_chronoLt_of_smooth_piece ht₀u₁ hsm hvel fun δ hδ ↦ ?_
  obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ : ∃ s₁ ∈ S, s₁ < t₀ + min (u₁ - t₀) δ := by
    by_contra hno; push Not at hno
    linarith [le_csInf ⟨b, hbS⟩ hno, lt_min (sub_pos.mpr ht₀u₁) hδ]
  have hs₁_gt : t₀ < s₁ := lt_of_le_of_ne (csInf_le hbdd hs₁_mem) fun h ↦ ht₀_mem (h ▸ hs₁_mem)
  exact ⟨s₁, ⟨hs₁_gt, lt_min (by linarith [hs₁_lt, min_le_left (u₁ - t₀) δ])
    (by linarith [hs₁_lt, min_le_right (u₁ - t₀) δ])⟩, hs₁_mem.2⟩

/-- **Piecewise-smooth push-up lemma (chronological then causal)**: in arbitrary dimension on any
boundaryless time-oriented manifold, `ChronoLt τ p q` and `CausalLe τ q r` imply `ChronoLt τ p r`.
-/
theorem chronoLt_trans_causalLe [I.Boundaryless] {τ : TimeOrientation g} {p q r : X}
    (hpq : ChronoLt τ p q) (hqr : CausalLe τ q r) : ChronoLt τ p r := by
  rw [← chronoLt_reverse_iff] at hpq ⊢; rw [← causalLe_reverse_iff] at hqr
  exact causalLe_trans_chronoLt hqr hpq

/-- In a boundaryless causal spacetime, `CausalLe τ p q` and `ChronologicalLt τ q r` imply
`ChronologicalLt τ p r`. -/
theorem IsCausalSpacetime.causalLe_trans_chronologicalLt [I.Boundaryless] {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {p q r : X} (hpq : CausalLe τ p q)
    (hqr : ChronologicalLt τ q r) : ChronologicalLt τ p r :=
  (chronoLt_iff_chronologicalLt hc p r).mp (causalLe_trans_chronoLt hpq hqr.chronoLt)

/-- In a boundaryless causal spacetime, `ChronologicalLt τ p q` and `CausalLe τ q r` imply
`ChronologicalLt τ p r`. -/
theorem IsCausalSpacetime.chronologicalLt_trans_causalLe [I.Boundaryless] {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {p q r : X} (hpq : ChronologicalLt τ p q)
    (hqr : CausalLe τ q r) : ChronologicalLt τ p r :=
  (chronoLt_iff_chronologicalLt hc p r).mp (chronoLt_trans_causalLe hpq.chronoLt hqr)

end PushUp

/-! ### 7. Positive and Negative Examples on `2`-Dimensional Minkowski Space -/

private theorem isPiecewiseFutureTimelikeOn_minkowski2_vertical {a b : ℝ} (hab : a < b) :
    IsPiecewiseFutureTimelikeOn minkowskiTimeOrientation2 (fun t : ℝ ↦ ((0 : ℝ), t)) a b := by
  refine .of_contMDiffOn hab (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    fun t ht ↦ ?_
  have hderiv : derivWithin (fun s : ℝ ↦ ((0 : ℝ), s)) (Icc a b) t = ((0 : ℝ), (1 : ℝ)) :=
    (((hasFDerivAt_const (0 : ℝ) t).prodMk
      (hasFDerivAt_id t)).hasDerivAt).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
    minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hderiv]
  norm_num

private theorem minkowski2_futureCausalCurveOn_time_lt {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ a b) : (γ a).2 < (γ b).2 := by
  refine hγ.induction_on (P := fun u v ↦ (γ u).2 < (γ v).2) ?_
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  intro u v huv hsm hvel
  have hdiff : DifferentiableOn ℝ (fun s ↦ (γ s).2) (Icc u v) :=
    (contMDiffOn_iff_contDiffOn.mp hsm).snd.differentiableOn (by simp)
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc u v) hdiff.continuousOn fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_cc := Ioo_subset_Icc_self ht
    have h := ((isFutureCausalVector_iff _ _ _).mp (hvel t ht_cc)).2
    rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
      curveVelocityWithin_eq_derivWithin] at h
    have hhd2 : HasDerivWithinAt (fun s ↦ (γ s).2) (derivWithin γ (Icc u v) t).2 (Icc u v) t :=
      (hsm.mdifferentiableOn (by simp) t ht_cc).differentiableWithinAt.hasDerivWithinAt.snd
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      hhd2.derivWithin (uniqueDiffOn_Icc huv t ht_cc)]
    linarith
  exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv

-- Positive examples on 2D Minkowski space (`(0, 0) ≪ (0, 2)`, causal diamond, lightlike `(1, 1)`).
example : ChronologicalLt minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (2 : ℝ)) :=
  ⟨by norm_num, (chronoLt_iff _ _ _).mpr ⟨fun t : ℝ ↦ ((0 : ℝ), t), 0, 2,
    isPiecewiseFutureTimelikeOn_minkowski2_vertical (by norm_num), rfl, rfl⟩⟩

example : ((0 : ℝ), (1 : ℝ)) ∈
    causalDiamond minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (2 : ℝ)) := by
  rw [mem_causalDiamond_iff, causalLe_iff, causalLe_iff]
  refine ⟨Or.inr ⟨fun t : ℝ ↦ ((0 : ℝ), t), 0, 1,
      (isPiecewiseFutureTimelikeOn_minkowski2_vertical (by norm_num)).isFutureCausalCurveOn, rfl,
      rfl⟩, Or.inr ⟨fun t : ℝ ↦ ((0 : ℝ), t), 1, 2,
      (isPiecewiseFutureTimelikeOn_minkowski2_vertical (by norm_num)).isFutureCausalCurveOn, rfl,
      rfl⟩⟩

example (x : ℝ × ℝ) : IsFutureLightlikeVector minkowskiTimeOrientation2 x
    (((1 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) := by
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := ((1 : ℝ), (1 : ℝ))
  change IsFutureLightlikeVector minkowskiTimeOrientation2 x v
  rw [isFutureLightlikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
    minkowskiTimeOrientation2_apply]
  change (1 : ℝ) * 1 - 1 * 1 = 0 ∧ (0 : ℝ) * 1 - 1 * 1 < 0; norm_num

-- Negative examples on 2D Minkowski space (spacelike separation and past direction).
example : ¬ ChronologicalLt minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) := by
  rw [chronologicalLt_iff]; rintro ⟨-, γ, a, b, hγ, ha, hb⟩
  have hlt := minkowski2_futureCausalCurveOn_time_lt hγ.isFutureCausalCurveOn
  rw [ha, hb] at hlt; norm_num at hlt

example : ¬ CausalLe minkowskiTimeOrientation2 ((0 : ℝ), (2 : ℝ)) ((0 : ℝ), (0 : ℝ)) := by
  rw [causalLe_iff]; rintro (heq | ⟨γ, a, b, hγ, ha, hb⟩)
  · norm_num at heq
  · have hlt := minkowski2_futureCausalCurveOn_time_lt hγ
    rw [ha, hb] at hlt; norm_num at hlt

end Lorentzian
end
