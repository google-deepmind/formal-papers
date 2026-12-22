/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LipschitzCausal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Flat-Cone Coordinate Charts and Openness of Chronological Cones

On any boundaryless smooth manifold `X` equipped with a Lorentzian metric `g` of signature `(n, 1)`
and time orientation `τ`, diagonalizing `g p` along a future-pointing timelike tangent vector yields
local flat-cone cylinder charts in `EuclideanSpace ℝ (Fin n) × ℝ` in which future-pointing causal
vectors lie strictly inside an outer Euclidean cone of slope `c_out > 1` while straight segments in
an inner Euclidean cone of slope `0 < c_in < 1` push forward to smooth future-pointing timelike
curves.

From these flat-cone charts we deduce openness of chronological futures and pasts
(`Lorentzian.isOpen_chronoFuture`, `Lorentzian.isOpen_chronoPast`) and existence of monotone
chronological past and future sequences converging to every point
(`Lorentzian.exists_chronoLt_past_seq`, `Lorentzian.exists_chronoLt_future_seq`).

## Main declarations

* `Lorentzian.reverseTimeOrientation`, `Lorentzian.IsPiecewiseFutureTimelikeOn`,
  `Lorentzian.ChronoLt`
* `Lorentzian.FlatConeChart`, `Lorentzian.exists_minkowskiLinearEquiv`,
  `Lorentzian.exists_flatConeChart_of_timelike`, `Lorentzian.exists_flatConeChart`
* `Lorentzian.isOpen_chronoFuture`, `Lorentzian.isOpen_chronoPast`,
  `Lorentzian.exists_chronoLt_past_seq`, `Lorentzian.exists_chronoLt_future_seq`
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

/-! ### 1. Time Reversal and Piecewise-Smooth Chronological Relation -/

section ChronoRelation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The reversed time orientation `-τ` of a time orientation `τ`. -/
def reverseTimeOrientation {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) : TimeOrientation g where
  timeField := -τ.timeField
  timelike x := by
    simp only [ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, neg_apply, neg_neg]
    exact τ.timelike x

@[simp]
theorem reverseTimeOrientation_apply {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) :
    reverseTimeOrientation τ x = -τ x := by
  unfold reverseTimeOrientation
  rfl

@[simp]
theorem reverseTimeOrientation_involutive {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    reverseTimeOrientation (reverseTimeOrientation τ) = τ := by
  ext x : 2
  exact neg_neg _

theorem isFutureTimelikeVector_reverse_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureTimelikeVector (reverseTimeOrientation τ) x v ↔ IsFutureTimelikeVector τ x (-v) := by
  simp only [isFutureTimelikeVector_iff, reverseTimeOrientation_apply, map_neg, neg_apply, neg_neg]

theorem isFutureCausalVector_reverse_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureCausalVector (reverseTimeOrientation τ) x v ↔ IsFutureCausalVector τ x (-v) := by
  simp only [isFutureCausalVector_iff, reverseTimeOrientation_apply, map_neg, neg_apply, neg_neg]

/-- A curve `γ : ℝ → X` is **piecewise-smooth future-pointing timelike on `[a, b]`** if there is a
strict partition `a = t₀ < t₁ < ... < t_{k+1} = b` such that on every closed subinterval
`[tᵢ, tᵢ₊₁]`, `γ` is smooth and its within-interval velocity is future-pointing timelike. -/
def IsPiecewiseFutureTimelikeOn {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
    p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (p i.castSucc) (p i.succ))) ∧
      ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
        IsFutureTimelikeVector τ (γ t) (curveVelocityWithin I γ (Icc (p i.castSucc) (p i.succ)) t)

theorem isPiecewiseFutureTimelikeOn_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsPiecewiseFutureTimelikeOn τ γ a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (p i.castSucc) (p i.succ))) ∧
          ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsFutureTimelikeVector τ (γ t)
              (curveVelocityWithin I γ (Icc (p i.castSucc) (p i.succ)) t) :=
  Iff.rfl

@[simp, grind =]
theorem isPiecewiseFutureTimelikeOn_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsPiecewiseFutureTimelikeOn τ γ a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (p i.castSucc) (p i.succ))) ∧
          ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsFutureTimelikeVector τ (γ t)
              (curveVelocityWithin I γ (Icc (p i.castSucc) (p i.succ)) t) :=
  Iff.rfl

theorem IsPiecewiseFutureTimelikeOn.of_contMDiffOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b, IsFutureTimelikeVector τ (γ t) (curveVelocityWithin I γ (Icc a b) t)) :
    IsPiecewiseFutureTimelikeOn τ γ a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 (by simpa), Fin.forall_fin_one.2 (by simpa),
    Fin.forall_fin_one.2 fun t ht ↦ hvel t ht⟩

@[elab_as_elim]
theorem IsPiecewiseFutureTimelikeOn.induction_on
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} {P : ℝ → ℝ → Prop} (h : IsPiecewiseFutureTimelikeOn τ γ a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v) →
      (∀ t ∈ Icc u v, IsFutureTimelikeVector τ (γ t) (curveVelocityWithin I γ (Icc u v) t)) → P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b := by
  obtain ⟨k, p, rfl, rfl, hp, hsm, hvel⟩ := h
  induction k with
  | zero => exact single _ _ (hp 0) (hsm 0) (hvel 0)
  | succ k ih =>
    rw [← Fin.succ_last]
    refine join _ (p (Fin.last (k + 1)).castSucc) _
      (Fin.strictMono_iff_lt_succ.mpr hp (Fin.castSucc_pos Fin.last_pos'))
      (hp (Fin.last (k + 1))) ?_
      (single _ _ (hp (Fin.last (k + 1))) (hsm (Fin.last (k + 1))) (hvel (Fin.last (k + 1))))
    exact ih (fun i ↦ p i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hp i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hsm i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hvel i.castSucc)

theorem IsPiecewiseFutureTimelikeOn.isFutureCausalCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    IsFutureCausalCurveOn τ γ a b :=
  h.induction_on
    (fun _ _ huv hsm hvel ↦ .of_contMDiffOn huv hsm fun t ht ↦ (hvel t ht).isFutureCausalVector)
    fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

theorem IsPiecewiseFutureTimelikeOn.lt
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) : a < b :=
  h.isFutureCausalCurveOn.lt

theorem IsPiecewiseFutureTimelikeOn.trans
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b c : ℝ} (h₁ : IsPiecewiseFutureTimelikeOn τ γ a b)
    (h₂ : IsPiecewiseFutureTimelikeOn τ γ b c) :
    IsPiecewiseFutureTimelikeOn τ γ a c := by
  refine h₂.induction_on
    (P := fun u v ↦ IsPiecewiseFutureTimelikeOn τ γ a u → IsPiecewiseFutureTimelikeOn τ γ a v)
    (fun u v huv hsm hvel h ↦ ?_) (fun _ _ _ _ _ ih₁ ih₂ h ↦ ih₂ (ih₁ h)) h₁
  obtain ⟨k, p, hpa, hpb, hp, hpieces, hvels⟩ := h
  refine ⟨k + 1, Fin.snoc p v, by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hpa,
    Fin.snoc_last _ _,
    fun i ↦ Fin.lastCases (by simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb]
      using huv) (fun j ↦ by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp j) i,
    fun i ↦ Fin.lastCases (by simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb]
      using hsm) (fun j ↦ by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hpieces j) i,
    fun i ↦ Fin.lastCases (by simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb]
      using hvel) (fun j ↦ by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hvels j) i⟩

theorem IsPiecewiseFutureTimelikeOn.mono
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b s t : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsPiecewiseFutureTimelikeOn τ γ s t :=
  h.induction_on
    (P := fun u v ↦ ∀ s t, u ≤ s → s < t → t ≤ v → IsPiecewiseFutureTimelikeOn τ γ s t)
    (fun u v _ hsm hvel s t hus hst htv ↦
      .of_contMDiffOn hst (hsm.mono (Icc_subset_Icc hus htv)) fun r hr ↦ by
        rw [curveVelocityWithin_subset (Icc_subset_Icc hus htv) (uniqueDiffOn_Icc hst r hr)
          (hsm.mdifferentiableOn (by simp) r (Icc_subset_Icc hus htv hr))]
        exact hvel r (Icc_subset_Icc hus htv hr))
    (fun _ v _ _ _ ih₁ ih₂ s t hus hst htw ↦ by
      rcases le_or_gt t v with htv | hvt; · exact ih₁ s t hus hst htv
      rcases le_or_gt v s with hvs | hsv; · exact ih₂ s t hvs hst htw
      exact (ih₁ s v hus hsv le_rfl).trans (ih₂ v t le_rfl hvt htw))
    s t has hst htb

theorem IsPiecewiseFutureTimelikeOn.congr
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ δ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b)
    (he : EqOn δ γ (Icc a b)) : IsPiecewiseFutureTimelikeOn τ δ a b :=
  h.induction_on
    (P := fun u v ↦ EqOn δ γ (Icc u v) → IsPiecewiseFutureTimelikeOn τ δ u v)
    (fun u v huv hsm hvel he ↦
      .of_contMDiffOn huv (hsm.congr fun _ ht ↦ he ht) fun r hr ↦ by
        have hlift : curveVelocityLiftWithin I δ (Icc u v) r =
            curveVelocityLiftWithin I γ (Icc u v) r :=
          Filter.EventuallyEq.curveVelocityLiftWithin_eq
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ he ht) (he hr)
        have h2 : HEq (curveVelocityWithin I δ (Icc u v) r)
            (curveVelocityWithin I γ (Icc u v) r) := by
          rw [← curveVelocityLiftWithin_snd, ← curveVelocityLiftWithin_snd, hlift]; rfl
        have hv' : ∀ (y : X) (_ : δ r = y) (w : TangentSpace I y),
            HEq (curveVelocityWithin I δ (Icc u v) r) w → IsFutureTimelikeVector τ y w →
            IsFutureTimelikeVector τ (δ r) (curveVelocityWithin I δ (Icc u v) r) := by
          rintro _ rfl w hw hft; rwa [eq_of_heq hw]
        exact hv' (γ r) (he hr) (curveVelocityWithin I γ (Icc u v) r) h2 (hvel r hr))
    (fun _ _ _ huv hvw ih₁ ih₂ he ↦
      (ih₁ (he.mono (Icc_subset_Icc le_rfl hvw.le))).trans
        (ih₂ (he.mono (Icc_subset_Icc huv.le le_rfl)))) he

theorem IsPiecewiseFutureTimelikeOn.comp_add_const
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b c : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    IsPiecewiseFutureTimelikeOn τ (fun t ↦ γ (t + c)) (a - c) (b - c) :=
  h.induction_on
    (P := fun u v ↦ IsPiecewiseFutureTimelikeOn τ (fun t ↦ γ (t + c)) (u - c) (v - c))
    (fun u v huv hsm hvel ↦ by
      have huv' : u - c < v - c := sub_lt_sub_right huv c
      have hmaps : MapsTo (fun t : ℝ ↦ t + c) (Icc (u - c) (v - c)) (Icc u v) := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine .of_contMDiffOn huv'
        (hsm.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hmaps) fun t ht ↦ ?_
      have hvc := curveVelocityWithin_comp (I := I) (γ := γ) (φ := fun t : ℝ ↦ t + c)
        (s := Icc u v) (u := Icc (u - c) (v - c)) (t := t) (c := (1 : ℝ))
        ((hasDerivAt_id t).add_const c).hasDerivWithinAt hmaps
        (hsm.mdifferentiableOn (by simp) _ (hmaps ht)) (uniqueDiffOn_Icc huv' t ht)
      rw [one_smul] at hvc
      change IsFutureTimelikeVector τ (γ (t + c))
        (curveVelocityWithin I (γ ∘ fun t : ℝ ↦ t + c) (Icc (u - c) (v - c)) t)
      rw [hvc]
      exact hvel (t + c) (hmaps ht))
    fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

theorem IsPiecewiseFutureTimelikeOn.reverse
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    IsPiecewiseFutureTimelikeOn (reverseTimeOrientation τ) (fun t ↦ γ (a + b - t)) a b := by
  have hsub : IsPiecewiseFutureTimelikeOn (reverseTimeOrientation τ)
      (fun t ↦ γ ((a + b) - t)) ((a + b) - b) ((a + b) - a) :=
    h.induction_on
      (P := fun u v ↦ IsPiecewiseFutureTimelikeOn (reverseTimeOrientation τ)
        (fun t ↦ γ ((a + b) - t)) ((a + b) - v) ((a + b) - u))
      (fun u v huv hsm hvel ↦ by
        have huv' : (a + b) - v < (a + b) - u := sub_lt_sub_left huv (a + b)
        have hmaps : MapsTo (fun t : ℝ ↦ (a + b) - t)
            (Icc ((a + b) - v) ((a + b) - u)) (Icc u v) :=
          fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine .of_contMDiffOn huv'
          (hsm.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps) fun t ht ↦ ?_
        have hvc := curveVelocityWithin_comp (I := I) (γ := γ) (φ := fun t : ℝ ↦ (a + b) - t)
          (s := Icc u v) (u := Icc ((a + b) - v) ((a + b) - u)) (t := t) (c := (-1 : ℝ))
          ((hasDerivAt_id t).const_sub (a + b)).hasDerivWithinAt hmaps
          (hsm.mdifferentiableOn (by simp) _ (hmaps ht)) (uniqueDiffOn_Icc huv' t ht)
        rw [neg_one_smul] at hvc
        rw [isFutureTimelikeVector_reverse_iff]
        change IsFutureTimelikeVector τ (γ ((a + b) - t))
          (-curveVelocityWithin I (γ ∘ fun t : ℝ ↦ (a + b) - t)
            (Icc ((a + b) - v) ((a + b) - u)) t)
        rw [hvc, neg_neg]
        exact hvel ((a + b) - t) (hmaps ht))
      fun _ _ _ _ _ ih₁ ih₂ ↦ ih₂.trans ih₁
  rwa [add_sub_cancel_right, add_sub_cancel_left] at hsub

theorem IsFutureCausalCurveOn.reverse
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsFutureCausalCurveOn τ γ a b) :
    IsFutureCausalCurveOn (reverseTimeOrientation τ) (fun t ↦ γ (a + b - t)) a b := by
  have hsub : IsFutureCausalCurveOn (reverseTimeOrientation τ)
      (fun t ↦ γ ((a + b) - t)) ((a + b) - b) ((a + b) - a) :=
    h.induction_on
      (P := fun u v ↦ IsFutureCausalCurveOn (reverseTimeOrientation τ)
        (fun t ↦ γ ((a + b) - t)) ((a + b) - v) ((a + b) - u))
      (fun u v huv hsm hvel ↦ by
        have huv' : (a + b) - v < (a + b) - u := sub_lt_sub_left huv (a + b)
        have hmaps : MapsTo (fun t : ℝ ↦ (a + b) - t)
            (Icc ((a + b) - v) ((a + b) - u)) (Icc u v) :=
          fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine .of_contMDiffOn huv'
          (hsm.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps) fun t ht ↦ ?_
        have hvc := curveVelocityWithin_comp (I := I) (γ := γ) (φ := fun t : ℝ ↦ (a + b) - t)
          (s := Icc u v) (u := Icc ((a + b) - v) ((a + b) - u)) (t := t) (c := (-1 : ℝ))
          ((hasDerivAt_id t).const_sub (a + b)).hasDerivWithinAt hmaps
          (hsm.mdifferentiableOn (by simp) _ (hmaps ht)) (uniqueDiffOn_Icc huv' t ht)
        rw [neg_one_smul] at hvc
        rw [isFutureCausalVector_reverse_iff]
        change IsFutureCausalVector τ (γ ((a + b) - t))
          (-curveVelocityWithin I (γ ∘ fun t : ℝ ↦ (a + b) - t)
            (Icc ((a + b) - v) ((a + b) - u)) t)
        rw [hvc, neg_neg]
        exact hvel ((a + b) - t) (hmaps ht))
      fun _ _ _ _ _ ih₁ ih₂ ↦ ih₂.trans ih₁
  rwa [add_sub_cancel_right, add_sub_cancel_left] at hsub

/-- The **chronological relation** `ChronoLt τ x y` (`x ≪ y`) holds if there exists a
piecewise-smooth future-pointing timelike curve on some `[a, b]` from `x` to `y`. -/
def ChronoLt {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) : Prop :=
  ∃ (γ : ℝ → X) (a b : ℝ), IsPiecewiseFutureTimelikeOn τ γ a b ∧ γ a = x ∧ γ b = y

theorem chronoLt_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    ChronoLt τ x y ↔
      ∃ (γ : ℝ → X) (a b : ℝ), IsPiecewiseFutureTimelikeOn τ γ a b ∧ γ a = x ∧ γ b = y :=
  Iff.rfl

@[simp, grind =]
theorem chronoLt_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    ChronoLt τ x y ↔
      ∃ (γ : ℝ → X) (a b : ℝ), IsPiecewiseFutureTimelikeOn τ γ a b ∧ γ a = x ∧ γ b = y :=
  Iff.rfl

theorem ChronoLt.causalLe {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x y : X} (h : ChronoLt τ x y) : CausalLe τ x y := by
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := h
  exact (causalLe_iff τ x y).mpr (Or.inr ⟨γ, a, b, hγ.isFutureCausalCurveOn, ha, hb⟩)

theorem ChronoLt.lipCausalLe {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x y : X} (h : ChronoLt τ x y) : LipCausalLe τ x y :=
  h.causalLe.lipCausalLe

theorem ChronoLt.trans {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x y z : X} (h₁ : ChronoLt τ x y) (h₂ : ChronoLt τ y z) :
    ChronoLt τ x z := by
  classical
  obtain ⟨γ₁, a₁, b₁, hγ₁, rfl, h₁b⟩ := h₁
  obtain ⟨γ₂, a₂, b₂, hγ₂, h₂a, rfl⟩ := h₂
  set shift : ℝ := a₂ - b₁
  set γ₂' : ℝ → X := fun t ↦ γ₂ (t + shift)
  have hγ₂' : IsPiecewiseFutureTimelikeOn τ γ₂' b₁ (b₂ - shift) := by
    simpa only [shift, sub_sub_cancel] using hγ₂.comp_add_const (c := shift)
  set γ : ℝ → X := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
  have hβ₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hβ₂ : EqOn γ γ₂' (Icc b₁ (b₂ - shift)) := fun _ ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by
      subst h; simp only [γ, le_rfl, ↓reduceIte, γ₂', shift, add_sub_cancel]
      exact h₁b.trans h₂a.symm)
    fun h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_le.mpr h hn).elim
  refine ⟨γ, a₁, b₂ - shift, (hγ₁.congr hβ₁).trans (hγ₂'.congr hβ₂),
    hβ₁ (left_mem_Icc.mpr hγ₁.lt.le), ?_⟩
  have hle : b₁ ≤ b₂ - shift := by dsimp [shift]; linarith [hγ₂.lt]
  simpa only [γ₂', shift, sub_add_cancel] using hβ₂ (right_mem_Icc.mpr hle)

theorem chronoLt_reverse_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    ChronoLt (reverseTimeOrientation τ) x y ↔ ChronoLt τ y x := by
  refine ⟨fun ⟨γ, a, b, hγ, ha, hb⟩ ↦ ?_, fun ⟨γ, a, b, hγ, ha, hb⟩ ↦ ?_⟩
  · have hrev := hγ.reverse
    rw [reverseTimeOrientation_involutive] at hrev
    exact ⟨fun t ↦ γ (a + b - t), a, b, hrev, by simp [hb], by simp [ha]⟩
  · exact ⟨fun t ↦ γ (a + b - t), a, b, hγ.reverse, by simp [hb], by simp [ha]⟩

theorem causalLe_reverse_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    CausalLe (reverseTimeOrientation τ) x y ↔ CausalLe τ y x := by
  simp only [causalLe_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨γ, a, b, hγ, ha, hb⟩)
    · exact Or.inl rfl
    · have hrev := IsFutureCausalCurveOn.reverse hγ
      rw [reverseTimeOrientation_involutive] at hrev
      exact Or.inr ⟨fun t ↦ γ (a + b - t), a, b, hrev, by simp [hb], by simp [ha]⟩
  · rintro (rfl | ⟨γ, a, b, hγ, ha, hb⟩)
    · exact Or.inl rfl
    · exact Or.inr
        ⟨fun t ↦ γ (a + b - t), a, b, IsFutureCausalCurveOn.reverse hγ, by simp [hb], by simp [ha]⟩

theorem lipCausalLe_reverse_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    LipCausalLe (reverseTimeOrientation τ) x y ↔ LipCausalLe τ y x := by
  have haux : ∀ {τ' : TimeOrientation g} {u v : X},
      LipCausalLe τ' u v → LipCausalLe (reverseTimeOrientation τ') v u := by
    intro τ' u v h
    rcases (lipCausalLe_iff τ' u v).mp h with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
    · exact .refl _ _
    · have hrev : IsLipPastCausalCurveOn τ' (fun t ↦ γ (a + b - t)) a b := hγ.reverse
      rw [isLipPastCausalCurveOn_iff] at hrev
      refine (lipCausalLe_iff (reverseTimeOrientation τ') (γ b) (γ a)).mpr
        (Or.inr ⟨fun t ↦ γ (a + b - t), a, b, ?_, by simp, by simp⟩)
      rw [isLipFutureCausalCurveOn_iff]
      exact ⟨hrev.1, hrev.2.1, hrev.2.2.mono fun t ⟨hmd, hfc⟩ ↦
        ⟨hmd, (isFutureCausalVector_reverse_iff τ' _ _).mpr hfc⟩⟩
  refine ⟨fun h ↦ ?_, haux⟩
  simpa only [reverseTimeOrientation_involutive] using haux h

@[simp]
theorem causalSegment_reverse {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    causalSegment (reverseTimeOrientation τ) x y = causalSegment τ y x := by
  ext z
  simp only [mem_causalSegment_iff, causalLe_reverse_iff, and_comm]

@[simp]
theorem lipCausalSegment_reverse {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    lipCausalSegment (reverseTimeOrientation τ) x y = lipCausalSegment τ y x := by
  ext z
  simp only [mem_lipCausalSegment_iff, lipCausalLe_reverse_iff, and_comm]

end ChronoRelation

/-! ### 2. Minkowski Linear Coordinates and Flat-Cone Cylinder Charts -/

section FlatConeCharts

private theorem exists_orthonormal_linearEquiv {n : ℕ} {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hdim : Module.finrank ℝ K = n) :
    ∃ L : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x y : K, inner ℝ (L x) (L y) = B x y := by
  let _ : InnerProductSpace.Core ℝ K :=
    { inner := fun x y ↦ B x y
      conj_inner_symm := fun x y ↦ by simp [hsymm y x]
      re_inner_nonneg := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; simp
        · exact (hpos x hx).le
      definite := fun x hx ↦ by
        by_contra hne
        exact (hpos x hne).ne' hx
      add_left := fun x y z ↦ by simp [map_add, LinearMap.add_apply]
      smul_left := fun x y r ↦ by simp [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  let _ : NormedAddCommGroup K := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ K := InnerProductSpace.ofCore (𝕜 := ℝ) inferInstance
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr hdim)
  exact ⟨b.repr.toLinearEquiv, fun x y ↦ b.repr.inner_map_map x y⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Minkowski-aligned continuous linear equivalence at a point.**
Given a Lorentzian metric `g` of signature `(n, 1)` and a future-pointing timelike tangent vector
`v₀` at `p : X`, normalizing `u₀ = (-g_p(v₀, v₀))^{-1/2} v₀` produces a continuous linear
equivalence `A : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ` mapping `u₀` to `(0, 1)` such that
`g p v w = ⟪(A v).1, (A w).1⟫ - (A v).2 * (A w).2` and
`g p v₀ v = -Real.sqrt (-g p v₀ v₀) * (A v).2`. -/
theorem exists_minkowskiLinearEquiv {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (p : X) {v₀ : TangentSpace I p}
    (hv₀ : IsFutureTimelikeVector τ p v₀) :
    ∃ A : E ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ),
      A ((Real.sqrt (-g p v₀ v₀))⁻¹ • (v₀ : E)) = (0, 1) ∧
      (∀ v w : E, g p v w = inner ℝ (A v).1 (A w).1 - (A v).2 * (A w).2) ∧
      ∀ v : E, g p v₀ v = -Real.sqrt (-g p v₀ v₀) * (A v).2 := by
  have hv₀_tl : g p v₀ v₀ < 0 := ((isFutureTimelikeVector_iff τ p v₀).mp hv₀).1
  set a₀ : ℝ := -g p v₀ v₀
  have ha₀_pos : 0 < a₀ := neg_pos.mpr hv₀_tl
  have hsa₀_pos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀_pos
  set u₀ : TangentSpace I p := (Real.sqrt a₀)⁻¹ • v₀
  have hu₀_sq : g p u₀ u₀ = -1 := by
    simp only [u₀, map_smul, smul_apply, smul_eq_mul]
    have hsq : ((Real.sqrt a₀)⁻¹) ^ 2 * g p v₀ v₀ = -1 := by
      rw [inv_pow, Real.sq_sqrt ha₀_pos.le]
      have hne : a₀ ≠ 0 := ha₀_pos.ne'
      have hv_eq : g p v₀ v₀ = -a₀ := (neg_neg _).symm
      rw [hv_eq]
      field_simp [hne]
    linarith [show (Real.sqrt a₀)⁻¹ * ((Real.sqrt a₀)⁻¹ * g p v₀ v₀) =
      ((Real.sqrt a₀)⁻¹) ^ 2 * g p v₀ v₀ by ring]
  have hu₀_tl : g p u₀ u₀ < 0 := by linarith
  let f₀ : TangentSpace I p →L[ℝ] ℝ := g p u₀
  have hf₀_u₀ : f₀ u₀ = -1 := hu₀_sq
  let ℓ : TangentSpace I p →ₗ[ℝ] ℝ := f₀.toLinearMap
  let W : Submodule ℝ (TangentSpace I p) := LinearMap.ker ℓ
  have hℓ_surj : Function.Surjective ℓ := fun r ↦
    ⟨(-r) • u₀, by change f₀ ((-r) • u₀) = r; rw [map_smul, smul_eq_mul, hf₀_u₀]; ring⟩
  have hrank_E : Module.finrank ℝ (TangentSpace I p) = n + 1 := by
    let Q := (g p).toBilinForm.toQuadraticMap
    have hnd : Q.Nondegenerate := by
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      refine (g.nondegenerate p).1 v fun w ↦ ?_
      change g p v w = 0
      have hpol : QuadraticMap.polar Q v w = 0 := LinearMap.congr_fun hv.2 w
      have hpol_eq : QuadraticMap.polar Q v w = 2 * g p v w := by
        change Q (v + w) - Q v - Q w = 2 * g p v w
        simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply,
          ContinuousLinearMap.toBilinForm_apply]
        rw [g.apply_comm p w v]
        ring
      linarith
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
    have h1 : sigPos Q = n := by
      rw [← ContMDiffNondegenerateMetric.signature_fst g p, (isLorentzianMetric_iff n g).mp hg p]
    have h2 : sigNeg Q = 1 := by
      rw [← ContMDiffNondegenerateMetric.signature_snd g p, (isLorentzianMetric_iff n g).mp hg p]
    omega
  have hrank_W : Module.finrank ℝ W = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
    have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.mpr hℓ_surj
    rw [hrange, finrank_top, Module.finrank_self, hrank_E] at hrn
    change Module.finrank ℝ (LinearMap.ker ℓ) = n
    omega
  let B_W : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ g p x.val y.val
          map_add' := fun y₁ y₂ ↦ by simp [map_add]
          map_smul' := fun c y ↦ by simp [map_smul] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [map_add, add_apply]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp [map_smul, smul_apply] }
  obtain ⟨L_W, hL_W⟩ := exists_orthonormal_linearEquiv B_W
    (fun x y ↦ g.apply_comm p x.val y.val)
    (fun x hx ↦ hg.pos_of_ortho_timelike hu₀_tl x.property (Subtype.coe_ne_coe.mpr hx))
    hrank_W
  have hproj_mem : ∀ v : TangentSpace I p, v + (f₀ v) • u₀ ∈ W := fun v ↦ by
    change f₀ (v + (f₀ v) • u₀) = 0
    rw [map_add, map_smul, smul_eq_mul, hf₀_u₀]
    ring
  let A_tan_lin : TangentSpace I p ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toFun := fun v ↦ (L_W ⟨v + (f₀ v) • u₀, hproj_mem v⟩, -f₀ v)
      map_add' := fun v₁ v₂ ↦ Prod.ext
        (by
          dsimp only [Prod.fst_add]
          rw [← map_add]; congr 1; apply Subtype.ext
          change (v₁ + v₂) + (f₀ (v₁ + v₂)) • u₀ =
            (v₁ + (f₀ v₁) • u₀) + (v₂ + (f₀ v₂) • u₀)
          rw [map_add, add_smul]; abel)
        (by dsimp only [Prod.snd_add]; rw [map_add]; ring)
      map_smul' := fun c v ↦ Prod.ext
        (by
          dsimp only [Prod.smul_fst, RingHom.id_apply]
          rw [← map_smul]; congr 1; apply Subtype.ext
          change c • v + (f₀ (c • v)) • u₀ = c • (v + (f₀ v) • u₀)
          rw [map_smul, smul_eq_mul, smul_add, mul_smul])
        (by dsimp only [Prod.smul_snd, RingHom.id_apply]; rw [map_smul, smul_eq_mul]; ring)
      invFun := fun z ↦ (L_W.symm z.1).val + z.2 • u₀
      left_inv := fun v ↦ by
        simp only [LinearEquiv.symm_apply_apply]
        rw [neg_smul, add_neg_cancel_right]
      right_inv := fun ⟨x, t⟩ ↦ by
        have hw0 : f₀ (L_W.symm x).val = 0 := (L_W.symm x).property
        have h1 : f₀ ((L_W.symm x).val + t • u₀) = -t := by
          rw [map_add, map_smul, smul_eq_mul, hw0, hf₀_u₀]; ring
        refine Prod.ext ?_ (by dsimp only; linarith)
        dsimp only
        have hsub : (⟨((L_W.symm x).val + t • u₀) +
            (f₀ ((L_W.symm x).val + t • u₀)) • u₀,
            hproj_mem ((L_W.symm x).val + t • u₀)⟩ : W) = L_W.symm x := by
          apply Subtype.ext
          change ((L_W.symm x).val + t • u₀) + (f₀ ((L_W.symm x).val + t • u₀)) • u₀ =
            (L_W.symm x).val
          rw [h1, neg_smul, add_neg_cancel_right]
        rw [hsub, LinearEquiv.apply_symm_apply] }
  let e_id : E ≃ₗ[ℝ] TangentSpace I p :=
    { toFun := fun v ↦ v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let A : E ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (e_id.trans A_tan_lin).toContinuousLinearEquiv
  have hA_eq : ∀ v : E,
      A v = (L_W ⟨e_id v + (f₀ (e_id v)) • u₀, hproj_mem (e_id v)⟩, -f₀ (e_id v)) :=
    fun _ ↦ rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hA_eq ((Real.sqrt a₀)⁻¹ • (v₀ : E))]
    change (L_W ⟨u₀ + (f₀ u₀) • u₀, hproj_mem u₀⟩, -f₀ u₀) = (0, 1)
    refine Prod.ext ?_ (by dsimp only; linarith [hf₀_u₀])
    dsimp only
    have h0 : (⟨u₀ + (f₀ u₀) • u₀, hproj_mem u₀⟩ : W) = 0 := by
      apply Subtype.ext
      change u₀ + (f₀ u₀) • u₀ = 0
      rw [hf₀_u₀, neg_one_smul, add_neg_cancel]
    rw [h0, map_zero]
  · intro v w
    rw [hA_eq v, hA_eq w]
    let v' : TangentSpace I p := v
    let w' : TangentSpace I p := w
    change g p v' w' =
      inner ℝ (L_W ⟨v' + (f₀ v') • u₀, hproj_mem v'⟩) (L_W ⟨w' + (f₀ w') • u₀, hproj_mem w'⟩) -
        (-f₀ v') * (-f₀ w')
    rw [hL_W]
    change g p v' w' =
      g p (v' + (g p u₀ v') • u₀) (w' + (g p u₀ w') • u₀) - (-g p u₀ v') * (-g p u₀ w')
    have hcomm_v : g p v' u₀ = g p u₀ v' := g.apply_comm p v' u₀
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu₀_sq, hcomm_v]
    ring
  · intro v
    rw [hA_eq v]
    let v' : TangentSpace I p := v
    change g p v₀ v' = -Real.sqrt a₀ * (-f₀ v')
    have hv₀_eq : v₀ = Real.sqrt a₀ • u₀ := by
      simp only [u₀, smul_smul, mul_inv_cancel₀ hsa₀_pos.ne', one_smul]
    rw [hv₀_eq, map_smul, smul_apply, smul_eq_mul]
    change Real.sqrt a₀ * f₀ v' = -Real.sqrt a₀ * (-f₀ v')
    ring

end FlatConeCharts

section FlatConeChartDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Local flat-cone cylinder chart around `p : X` with inner timelike slope `c_in` and outer causal
slope `c_out`. -/
structure FlatConeChart (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (n : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (τ : TimeOrientation g)
    (p : X) (c_in c_out : ℝ) where
  /-- Minkowski-aligned linear isomorphism at `p`. -/
  A : E ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ)
  /-- Positive cylinder quarter-radius (`4 * r₀` is the full chart cylinder radius). -/
  r₀ : ℝ
  r₀_pos : 0 < r₀
  /-- Shifted Minkowski chart map sending `p` to `(0, 0)`. -/
  coord : X → EuclideanSpace ℝ (Fin n) × ℝ
  /-- Inverse map from Minkowski coordinates to `X`. -/
  invCoord : EuclideanSpace ℝ (Fin n) × ℝ → X
  /-- Open cylinder domain around `p` corresponding to
  `ball 0 (4 * r₀) ×ˢ Ioo (-4 * r₀) (4 * r₀)`. -/
  dom : Set X
  isOpen_dom : IsOpen dom
  mem_dom_self : p ∈ dom
  dom_subset_source : dom ⊆ (extChartAt I p).source
  coord_eq : ∀ y : X, coord y = A (extChartAt I p y - extChartAt I p p)
  invCoord_eq : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
    invCoord z = (extChartAt I p).symm (extChartAt I p p + A.symm z)
  coord_self : coord p = (0, 0)
  invCoord_zero : invCoord (0, 0) = p
  mapsTo_dom : MapsTo coord dom (Metric.ball 0 (4 * r₀) ×ˢ Ioo (-4 * r₀) (4 * r₀))
  closedCyl_subset_target : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
    ‖z.1‖ ≤ 4 * r₀ → |z.2| ≤ 4 * r₀ → extChartAt I p p + A.symm z ∈ (extChartAt I p).target
  left_inv : ∀ y ∈ dom, invCoord (coord y) = y
  right_inv : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r₀) ×ˢ Ioo (-4 * r₀) (4 * r₀),
    invCoord z ∈ dom ∧ coord (invCoord z) = z
  outer_cone : ∀ y ∈ dom, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
    let w : EuclideanSpace ℝ (Fin n) × ℝ :=
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) coord y v
    0 < w.2 ∧ ‖w.1‖ < c_out * w.2
  inner_cone : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r₀) ×ˢ Ioo (-4 * r₀) (4 * r₀),
    ∀ w : EuclideanSpace ℝ (Fin n) × ℝ, 0 < w.2 → ‖w.1‖ ≤ c_in * w.2 →
      IsFutureTimelikeVector τ (invCoord z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I invCoord z w)

end FlatConeChartDef

section FlatConeCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Purely algebraic flat-cone perturbation bounds on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
private theorem flatCone_perturbation_bounds {n : ℕ}
    {Q Q₀ : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ}
    {L_τ : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ}
    {u_τ : EuclideanSpace ℝ (Fin n) × ℝ} {c_in c_out η_Q η_τ : ℝ}
    (hc_in_pos : 0 < c_in) (hc_in_lt : c_in < 1) (hc_out_gt : 1 < c_out)
    (_hu_τ : ‖u_τ.1‖ < u_τ.2) (hηQ_pos : 0 < η_Q) (hητ_pos : 0 < η_τ)
    (hηQ_in : η_Q ≤ ((1 - c_in ^ 2) / 4) / (1 + c_in ^ 2))
    (hηQ_out : η_Q ≤ (c_out ^ 2 - 1) / (2 * (1 + c_out ^ 2)))
    (hηQ_8 : η_Q ≤ 1 / 8)
    (hητ_in : η_τ ≤ (u_τ.2 - c_in * ‖u_τ.1‖) / (2 * (1 + c_in)))
    (hητ_out : η_τ ≤ (u_τ.2 - ‖u_τ.1‖) / 4)
    (hQ₀ : ∀ w₁ w₂, Q₀ w₁ w₂ = inner ℝ w₁.1 w₂.1 - w₁.2 * w₂.2)
    (hQ_norm : ‖Q - Q₀‖ < η_Q)
    (hLτ_diff : ∀ w, |L_τ w - (inner ℝ u_τ.1 w.1 - u_τ.2 * w.2)| ≤ η_τ * (‖w.1‖ + |w.2|)) :
    (Q (0, 1) (0, 1) < 0 ∧ L_τ (0, 1) < 0) ∧
    (∀ w : EuclideanSpace ℝ (Fin n) × ℝ, w ≠ 0 → Q w w ≤ 0 → Q (0, 1) w < 0 →
      0 < w.2 ∧ ‖w.1‖ < c_out * w.2) ∧
    (∀ w : EuclideanSpace ℝ (Fin n) × ℝ, 0 < w.2 → ‖w.1‖ ≤ c_in * w.2 →
      Q w w < 0 ∧ L_τ w < 0) := by
  have hnorm_prod_sq : ∀ w : EuclideanSpace ℝ (Fin n) × ℝ, ‖w‖ ^ 2 ≤ ‖w.1‖ ^ 2 + w.2 ^ 2 :=
    fun w ↦ by
      have h : ‖w‖ = max ‖w.1‖ ‖w.2‖ := rfl
      rw [h, Real.norm_eq_abs]
      rcases le_total ‖w.1‖ |w.2| with hle | hle
      · rw [max_eq_right hle, sq_abs]; linarith [sq_nonneg ‖w.1‖]
      · rw [max_eq_left hle]; linarith [sq_nonneg w.2]
  have hQ_diff : ∀ w : EuclideanSpace ℝ (Fin n) × ℝ,
      |Q w w - (‖w.1‖ ^ 2 - w.2 ^ 2)| ≤ η_Q * (‖w.1‖ ^ 2 + w.2 ^ 2) := fun w ↦ by
    have h1 : ‖(Q - Q₀) w w‖ ≤ ‖Q - Q₀‖ * ‖w‖ ^ 2 := by
      calc ‖(Q - Q₀) w w‖ ≤ ‖(Q - Q₀) w‖ * ‖w‖ := ((Q - Q₀) w).le_opNorm w
        _ ≤ (‖Q - Q₀‖ * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right ((Q - Q₀).le_opNorm w) (norm_nonneg w)
        _ = ‖Q - Q₀‖ * ‖w‖ ^ 2 := by ring
    have h2 : |Q w w - (‖w.1‖ ^ 2 - w.2 ^ 2)| = ‖(Q - Q₀) w w‖ := by
      rw [Real.norm_eq_abs]; congr 1
      change Q w w - (‖w.1‖ ^ 2 - w.2 ^ 2) = Q w w - Q₀ w w
      rw [hQ₀, real_inner_self_eq_norm_sq, sq w.2]
    rw [h2]
    exact h1.trans ((mul_le_mul_of_nonneg_right hQ_norm.le (sq_nonneg ‖w‖)).trans
      (mul_le_mul_of_nonneg_left (hnorm_prod_sq w) hηQ_pos.le))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have herr0 := (abs_le.mp (hQ_diff (0, 1))).2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      one_pow] at herr0
    linarith
  · have herrτ := (abs_le.mp (hLτ_diff (0, 1))).2
    simp only [inner_zero_right, norm_zero, zero_add, abs_one, mul_one, zero_sub] at herrτ
    linarith [norm_nonneg u_τ.1]
  · intro w hw_ne hQ_le hpair_neg
    have hq_err := (abs_le.mp (hQ_diff w)).1
    have h1_w : (1 - η_Q) * ‖w.1‖ ^ 2 ≤ (1 + η_Q) * w.2 ^ 2 := by linarith
    have h_u_le_t : (7 / 8 : ℝ) * ‖w.1‖ ^ 2 ≤ (9 / 8 : ℝ) * w.2 ^ 2 := by
      have ha : (7 / 8 : ℝ) * ‖w.1‖ ^ 2 ≤ (1 - η_Q) * ‖w.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hb : (1 + η_Q) * w.2 ^ 2 ≤ (9 / 8 : ℝ) * w.2 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact ha.trans (h1_w.trans hb)
    have hw2_ne : w.2 ≠ 0 := fun hw2_0 ↦ hw_ne <| Prod.ext
      (by
        rw [hw2_0] at h_u_le_t
        have h0 : ‖w.1‖ ^ 2 ≤ 0 := by linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
      hw2_0
    have h_cout_sq : ‖w.1‖ ^ 2 < c_out ^ 2 * w.2 ^ 2 := by
      have hpos_w2 : 0 < w.2 ^ 2 := sq_pos_of_ne_zero hw2_ne
      have h2 : 1 + η_Q < c_out ^ 2 * (1 - η_Q) := by
        have hden : (0 : ℝ) < 2 * (1 + c_out ^ 2) := by positivity
        have hmul : η_Q * (2 * (1 + c_out ^ 2)) ≤ c_out ^ 2 - 1 :=
          (le_div_iff₀ hden).mp hηQ_out
        have hgt1 : 1 < c_out ^ 2 := one_lt_pow₀ hc_out_gt two_ne_zero
        have hnn : 0 ≤ η_Q * c_out ^ 2 := mul_nonneg hηQ_pos.le (sq_nonneg c_out)
        have hr1 : η_Q * (2 * (1 + c_out ^ 2)) = 2 * η_Q + 2 * (η_Q * c_out ^ 2) := by ring
        have hr2 : c_out ^ 2 * (1 - η_Q) = c_out ^ 2 - η_Q * c_out ^ 2 := by ring
        linarith
      have h3 : (1 + η_Q) * w.2 ^ 2 < (1 - η_Q) * (c_out ^ 2 * w.2 ^ 2) := by
        calc (1 + η_Q) * w.2 ^ 2
            < (c_out ^ 2 * (1 - η_Q)) * w.2 ^ 2 := mul_lt_mul_of_pos_right h2 hpos_w2
          _ = (1 - η_Q) * (c_out ^ 2 * w.2 ^ 2) := by ring
      exact lt_of_mul_lt_mul_left (h1_w.trans_lt h3) (by linarith)
    have hw2_pos : 0 < w.2 := by
      by_contra hle
      have hw2_neg : w.2 < 0 := lt_of_le_of_ne (not_lt.mp hle) hw2_ne
      have habs_w2 : |w.2| = -w.2 := abs_of_neg hw2_neg
      have hQ01 : Q₀ (0, 1) w = -w.2 := by simp only [hQ₀, inner_zero_left, one_mul, zero_sub]
      have hdiff01 : |Q (0, 1) w - (-w.2)| ≤ η_Q * ‖w‖ := by
        rw [← hQ01, ← Real.norm_eq_abs]
        have h1 := ((Q - Q₀) (0, 1)).le_opNorm w
        have h2 := (Q - Q₀).le_opNorm ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
        have hnorm01 : ‖((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))‖ = 1 := by
          change max ‖(0 : EuclideanSpace ℝ (Fin n))‖ ‖(1 : ℝ)‖ = 1
          simp only [norm_zero, Real.norm_eq_abs, abs_one, max_eq_right zero_le_one]
        rw [hnorm01, mul_one] at h2
        exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans hQ_norm.le) (norm_nonneg w))
      have hnorm_w_le : ‖w‖ ≤ 2 * (-w.2) := by
        change max ‖w.1‖ ‖w.2‖ ≤ 2 * (-w.2)
        rw [Real.norm_eq_abs, habs_w2]
        refine max_le ?_ (by linarith)
        have hsq4 : ‖w.1‖ ^ 2 ≤ (2 * (-w.2)) ^ 2 := by
          have hr : (2 * (-w.2)) ^ 2 = 4 * w.2 ^ 2 := by ring
          rw [hr]; linarith [sq_nonneg ‖w.1‖, sq_nonneg w.2]
        exact (abs_of_nonneg (norm_nonneg w.1)) ▸
          (abs_le_of_sq_le_sq' hsq4 (by linarith)).2
      have h1 := (abs_le.mp hdiff01).1
      have h2 : η_Q * ‖w‖ ≤ (1 / 8) * (2 * (-w.2)) :=
        mul_le_mul hηQ_8 hnorm_w_le (norm_nonneg w) (by norm_num)
      linarith
    have hpos_rhs : 0 < c_out * w.2 := mul_pos (zero_lt_one.trans hc_out_gt) hw2_pos
    exact ⟨hw2_pos, lt_of_pow_lt_pow_left₀ 2 hpos_rhs.le (by rwa [mul_pow])⟩
  · intro w hw_pos hw_cone
    refine ⟨?_, ?_⟩
    · have herr := (abs_le.mp (hQ_diff w)).2
      have hw_sq : ‖w.1‖ ^ 2 ≤ c_in ^ 2 * w.2 ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg w.1) hw_cone 2
        rwa [mul_pow] at h
      have hmul_η : η_Q * (‖w.1‖ ^ 2 + w.2 ^ 2) ≤ ((1 - c_in ^ 2) / 4) * w.2 ^ 2 := by
        calc η_Q * (‖w.1‖ ^ 2 + w.2 ^ 2)
            ≤ (((1 - c_in ^ 2) / 4) / (1 + c_in ^ 2)) * ((c_in ^ 2 + 1) * w.2 ^ 2) :=
              mul_le_mul hηQ_in (by linarith) (by positivity)
                (div_nonneg (div_nonneg (by nlinarith) (by norm_num)) (by positivity))
          _ = ((1 - c_in ^ 2) / 4) * w.2 ^ 2 := by
              have hden : 1 + c_in ^ 2 ≠ 0 := by positivity
              field_simp [hden]; ring
      have hw2_sq_pos : 0 < w.2 ^ 2 := sq_pos_of_pos hw_pos
      have hc_in_sq_lt : c_in ^ 2 < 1 := by nlinarith
      have hneg_main : (c_in ^ 2 - 1) * w.2 ^ 2 + ((1 - c_in ^ 2) / 4) * w.2 ^ 2 < 0 := by
        calc (c_in ^ 2 - 1) * w.2 ^ 2 + ((1 - c_in ^ 2) / 4) * w.2 ^ 2
            = (-(3 / 4) * (1 - c_in ^ 2)) * w.2 ^ 2 := by ring
          _ < 0 := mul_neg_of_neg_of_pos (by linarith) hw2_sq_pos
      linarith
    · have herr := (abs_le.mp (hLτ_diff w)).2
      have hcs : inner ℝ u_τ.1 w.1 ≤ ‖u_τ.1‖ * (c_in * w.2) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw_cone (norm_nonneg _))
      have habs : |w.2| = w.2 := abs_of_pos hw_pos
      have hgap_pos : 0 < u_τ.2 - c_in * ‖u_τ.1‖ := by
        have hle_norm : c_in * ‖u_τ.1‖ ≤ ‖u_τ.1‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hc_in_lt.le
        linarith
      have hmul_η : η_τ * (‖w.1‖ + |w.2|) ≤ ((u_τ.2 - c_in * ‖u_τ.1‖) / 2) * w.2 := by
        rw [habs]
        calc η_τ * (‖w.1‖ + w.2)
            ≤ ((u_τ.2 - c_in * ‖u_τ.1‖) / (2 * (1 + c_in))) * ((1 + c_in) * w.2) :=
              mul_le_mul hητ_in (by linarith) (by positivity) (by positivity)
          _ = ((u_τ.2 - c_in * ‖u_τ.1‖) / 2) * w.2 := by
              have hden : (0 : ℝ) < 1 + c_in := by positivity
              field_simp [hden.ne']
      have hnum_pos : 0 < (u_τ.2 - c_in * ‖u_τ.1‖) * w.2 := mul_pos hgap_pos hw_pos
      linarith

/-- Existence of a `FlatConeChart` around `p : X` aligned with any future-pointing timelike vector
`v₀` at `p`, for arbitrary slopes `0 < c_in < 1 < c_out`. -/
theorem exists_flatConeChart_of_timelike [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (p : X) {v₀ : TangentSpace I p}
    (hv₀ : IsFutureTimelikeVector τ p v₀) {c_in c_out : ℝ}
    (hc_in_pos : 0 < c_in) (hc_in_lt : c_in < 1) (hc_out_gt : 1 < c_out) :
    ∃ C : FlatConeChart I n g τ p c_in c_out,
      C.A ((Real.sqrt (-g p v₀ v₀))⁻¹ • (v₀ : E)) = (0, 1) ∧
      (∀ v w : E, g p v w = inner ℝ (C.A v).1 (C.A w).1 - (C.A v).2 * (C.A w).2) ∧
      ∀ v : E, g p v₀ v = -Real.sqrt (-g p v₀ v₀) * (C.A v).2 := by
  obtain ⟨A, hAu₀, hAg, hAv₀⟩ := exists_minkowskiLinearEquiv hg p hv₀
  let F_prod := EuclideanSpace ℝ (Fin n) × ℝ
  let coord : X → F_prod := fun y ↦ A (extChartAt I p y - extChartAt I p p)
  let invCoord : F_prod → X := fun z ↦ (extChartAt I p).symm (extChartAt I p p + A.symm z)
  let e := trivializationAt E (TangentSpace I) p
  have hp_src : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hp_base : p ∈ e.baseSet := by simp [e]
  have hG_cont : ContinuousAt (g.inCoordinates p) p :=
    (g.contMDiffAt_inCoordinates p hp_base).continuousAt
  have hGp_eq : ∀ u w : E, g.inCoordinates p p u w = g p u w := fun u w ↦ by
    rw [g.inCoordinates_apply p hp_base u w]
    have hsymm : ∀ z : E, e.symm p z = z := fun z ↦ by
      have h1 : e.continuousLinearMapAt ℝ p (z : TangentSpace I p) = z :=
        continuousLinearMapAt_trivializationAt_self (I := I) p z
      have h2 := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hp_base
        (z : TangentSpace I p)
      rw [h1, Trivialization.symmL_apply (R := ℝ) e hp_base] at h2
      exact h2
    rw [hsymm u, hsymm w]
  let T_e : X → E := fun y ↦ (e ⟨y, τ.timeField y⟩).2
  have hTe_cont : ContinuousAt T_e p :=
    (continuousAt_snd.comp (e.continuousAt (by rw [e.mem_source]; exact hp_base))).comp
      τ.contMDiff.continuous.continuousAt
  have hTe0 : T_e p = τ p := by
    change (e (TotalSpace.mk' E p (τ.timeField p))).2 = τ p
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hp_base,
      continuousLinearMapAt_trivializationAt_self]
  have hGT_cont : ContinuousAt (fun y ↦ g.inCoordinates p y (T_e y)) p :=
    hG_cont.clm_apply hTe_cont
  have hGT0 : ∀ u : E, g.inCoordinates p p (T_e p) u = g p (τ p : E) u := fun u ↦ by
    rw [hTe0]
    exact hGp_eq (τ p : E) u
  have hτ_pair_neg : g p v₀ (τ p) < 0 :=
    hg.apply_neg_of_isFutureTimelikeVector hv₀
      (τ.isFutureTimelikeVector_self p).isFutureCausalVector
  have hAτ2_pos : 0 < (A (τ p)).2 := by
    have hv₀_tl : 0 < -g p v₀ v₀ := neg_pos.mpr ((isFutureTimelikeVector_iff τ p v₀).mp hv₀).1
    have h1 := hAv₀ (τ p)
    nlinarith [Real.sqrt_pos.mpr hv₀_tl]
  let S_A : F_prod →L[ℝ] E := A.symm.toContinuousLinearMap
  let Q : X → (F_prod →L[ℝ] F_prod →L[ℝ] ℝ) := fun y ↦
    ((g.inCoordinates p y).comp S_A).flip.comp S_A |>.flip
  have hQ_apply : ∀ y (w₁ w₂ : F_prod), Q y w₁ w₂ = g.inCoordinates p y (A.symm w₁) (A.symm w₂) :=
    fun _ _ _ ↦ rfl
  let Q₀ : F_prod →L[ℝ] F_prod →L[ℝ] ℝ := Q p
  have hQ₀_apply : ∀ w₁ w₂ : F_prod, Q₀ w₁ w₂ = inner ℝ w₁.1 w₂.1 - w₁.2 * w₂.2 := fun w₁ w₂ ↦ by
    change g.inCoordinates p p (A.symm w₁) (A.symm w₂) = _
    rw [hGp_eq, hAg, A.apply_symm_apply w₁, A.apply_symm_apply w₂]
  have hQ_cont : ContinuousAt Q p := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set C_A : ℝ := ‖S_A‖ * ‖S_A‖ + 1
    have hCA_pos : 0 < C_A := by dsimp [C_A]; positivity
    filter_upwards [Metric.tendsto_nhds.mp hG_cont.tendsto (ε / C_A) (div_pos hε hCA_pos)]
      with y hy
    have hG_lt : ‖g.inCoordinates p y - g.inCoordinates p p‖ < ε / C_A := by
      simpa only [dist_eq_norm] using hy
    rw [dist_eq_norm]
    have hQ_norm : ‖Q y - Q p‖ ≤ ‖g.inCoordinates p y - g.inCoordinates p p‖ * (‖S_A‖ * ‖S_A‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_
      change ‖(g.inCoordinates p y - g.inCoordinates p p) (S_A w₁) (S_A w₂)‖ ≤ _
      have h1 := ((g.inCoordinates p y - g.inCoordinates p p) (S_A w₁)).le_opNorm (S_A w₂)
      have h2 := (g.inCoordinates p y - g.inCoordinates p p).le_opNorm (S_A w₁)
      have h3 := S_A.le_opNorm w₁
      have h4 := S_A.le_opNorm w₂
      calc ‖(g.inCoordinates p y - g.inCoordinates p p) (S_A w₁) (S_A w₂)‖
          ≤ ‖(g.inCoordinates p y - g.inCoordinates p p) (S_A w₁)‖ * ‖S_A w₂‖ := h1
        _ ≤ (‖g.inCoordinates p y - g.inCoordinates p p‖ * ‖S_A w₁‖) * (‖S_A‖ * ‖w₂‖) :=
            mul_le_mul h2 h4 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖g.inCoordinates p y - g.inCoordinates p p‖ * (‖S_A‖ * ‖w₁‖)) * (‖S_A‖ * ‖w₂‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖g.inCoordinates p y - g.inCoordinates p p‖ * (‖S_A‖ * ‖S_A‖) * ‖w₁‖ * ‖w₂‖ := by ring
    have hle_CA : ‖S_A‖ * ‖S_A‖ ≤ C_A := by dsimp [C_A]; linarith
    calc ‖Q y - Q p‖
        ≤ ‖g.inCoordinates p y - g.inCoordinates p p‖ * C_A :=
          hQ_norm.trans (mul_le_mul_of_nonneg_left hle_CA (norm_nonneg _))
      _ < (ε / C_A) * C_A := mul_lt_mul_of_pos_right hG_lt hCA_pos
      _ = ε := div_mul_cancel₀ ε hCA_pos.ne'
  let L_τ : X → (F_prod →L[ℝ] ℝ) := fun y ↦ (g.inCoordinates p y (T_e y)).comp S_A
  have hLτ_cont : ContinuousAt L_τ p := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set C_A : ℝ := ‖S_A‖ + 1
    have hCA_pos : 0 < C_A := by dsimp [C_A]; positivity
    filter_upwards [Metric.tendsto_nhds.mp hGT_cont.tendsto (ε / C_A) (div_pos hε hCA_pos)]
      with y hy
    have hGT_lt : ‖g.inCoordinates p y (T_e y) - g.inCoordinates p p (T_e p)‖ < ε / C_A := by
      simpa only [dist_eq_norm] using hy
    rw [dist_eq_norm]
    have hsub_eq : L_τ y - L_τ p =
        (g.inCoordinates p y (T_e y) - g.inCoordinates p p (T_e p)).comp S_A :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rw [hsub_eq]
    have hle_CA : ‖S_A‖ ≤ C_A := by dsimp [C_A]; linarith
    calc ‖(g.inCoordinates p y (T_e y) - g.inCoordinates p p (T_e p)).comp S_A‖
        ≤ ‖g.inCoordinates p y (T_e y) - g.inCoordinates p p (T_e p)‖ * ‖S_A‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖g.inCoordinates p y (T_e y) - g.inCoordinates p p (T_e p)‖ * C_A :=
          mul_le_mul_of_nonneg_left hle_CA (norm_nonneg _)
      _ < (ε / C_A) * C_A := mul_lt_mul_of_pos_right hGT_lt hCA_pos
      _ = ε := div_mul_cancel₀ ε hCA_pos.ne'
  let L_τ0 : F_prod →L[ℝ] ℝ := L_τ p
  have hLτ0_apply : ∀ w : F_prod, L_τ0 w = inner ℝ (A (τ p)).1 w.1 - (A (τ p)).2 * w.2 :=
    fun w ↦ by
      change g.inCoordinates p p (T_e p) (A.symm w) = _
      rw [hGT0, hAg (τ p : E) (A.symm w), A.apply_symm_apply]
  have hAτ_tl : ‖(A (τ p)).1‖ < (A (τ p)).2 := by
    have htl : g p (τ p) (τ p) < 0 := τ.timelike p
    rw [hAg (τ p : E) (τ p : E), real_inner_self_eq_norm_sq] at htl
    nlinarith [norm_nonneg (A (τ p)).1, hAτ2_pos]
  set gap_in : ℝ := (1 - c_in ^ 2) / 4
  have hgap_in : 0 < gap_in := by dsimp only [gap_in]; nlinarith [hc_in_pos, hc_in_lt]
  set gap_out : ℝ := min ((c_out ^ 2 - 1) / (2 * (1 + c_out ^ 2))) (1 / 8)
  have hc_out_sq : 0 < c_out ^ 2 - 1 := by nlinarith [hc_out_gt]
  have hgap_out : 0 < gap_out := lt_min (div_pos hc_out_sq (by positivity)) (by norm_num)
  set gap_τ_in : ℝ := ((A (τ p)).2 - c_in * ‖(A (τ p)).1‖) / (2 * (1 + c_in))
  have hgap_τ_in : 0 < gap_τ_in :=
    div_pos (by nlinarith [hAτ_tl, hc_in_pos, hc_in_lt, norm_nonneg (A (τ p)).1]) (by positivity)
  set gap_τ_out : ℝ := ((A (τ p)).2 - ‖(A (τ p)).1‖) / 4
  have hgap_τ_out : 0 < gap_τ_out := div_pos (sub_pos.mpr hAτ_tl) (by norm_num)
  set η_Q : ℝ := min (gap_in / (1 + c_in ^ 2)) gap_out
  have hηQ_pos : 0 < η_Q := lt_min (div_pos hgap_in (by positivity)) hgap_out
  set η_τ : ℝ := min gap_τ_in gap_τ_out
  have hητ_pos : 0 < η_τ := lt_min hgap_τ_in hgap_τ_out
  have hev_Q : ∀ᶠ y in 𝓝 p, ‖Q y - Q₀‖ < η_Q :=
    (Metric.tendsto_nhds.mp hQ_cont.tendsto η_Q hηQ_pos).mono fun y hy ↦ by
      simpa only [dist_eq_norm] using hy
  have hev_τ : ∀ᶠ y in 𝓝 p, ‖L_τ y - L_τ0‖ < η_τ :=
    (Metric.tendsto_nhds.mp hLτ_cont.tendsto η_τ hητ_pos).mono fun y hy ↦ by
      simpa only [dist_eq_norm] using hy
  let U_good : Set X :=
    (extChartAt I p).source ∩ ({y | ‖Q y - Q₀‖ < η_Q} ∩ {y | ‖L_τ y - L_τ0‖ < η_τ})
  have hU_nhds : U_good ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p) (inter_mem hev_Q hev_τ)
  let ψ_E : F_prod → E := fun z ↦ extChartAt I p p + A.symm z
  have hψ_cont : Continuous ψ_E := continuous_const.add A.symm.continuous
  have hψ0 : ψ_E (0, 0) = extChartAt I p p := by simp [ψ_E]
  have htgt_nhds : (extChartAt I p).target ∈ 𝓝 (ψ_E (0, 0)) := by
    rw [hψ0]; exact extChartAt_target_mem_nhds p
  have hinv_contAt : ContinuousAt invCoord (0, 0) := by
    have hsymm_cont : ContinuousAt (extChartAt I p).symm (ψ_E (0, 0)) := by
      rw [hψ0]
      exact (contMDiffWithinAt_extChartAt_symm_target_self
        (I := I) (n := ∞) p).continuousWithinAt.continuousAt (extChartAt_target_mem_nhds p)
    exact hsymm_cont.comp hψ_cont.continuousAt
  have hinv0 : invCoord (0, 0) = p := by
    simp only [invCoord, Prod.mk_zero_zero, map_zero, add_zero, extChartAt_to_inv]
  have hpre_nhds : ψ_E ⁻¹' (extChartAt I p).target ∩ invCoord ⁻¹' U_good ∈
      𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) :=
    inter_mem (hψ_cont.continuousAt.preimage_mem_nhds htgt_nhds)
      (hinv_contAt.preimage_mem_nhds (hinv0 ▸ hU_nhds))
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  set r₀ : ℝ := R / 8
  have hr₀_pos : 0 < r₀ := by positivity
  have hclosed_ball : ∀ z : F_prod, ‖z.1‖ ≤ 4 * r₀ → |z.2| ≤ 4 * r₀ →
      z ∈ Metric.ball ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) R := fun z hz1 hz2 ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero]
    have h4 : 4 * r₀ < R := by dsimp [r₀]; linarith
    exact max_lt (hz1.trans_lt h4) (hz2.trans_lt h4)
  let cyl_open : Set F_prod := Metric.ball 0 (4 * r₀) ×ˢ Ioo (-4 * r₀) (4 * r₀)
  have hcyl_open : IsOpen cyl_open := isOpen_ball.prod isOpen_Ioo
  let dom : Set X := (extChartAt I p).source ∩ coord ⁻¹' cyl_open
  have hcoord_contOn : ContinuousOn coord (extChartAt I p).source :=
    A.continuous.comp_continuousOn ((continuousOn_extChartAt p).sub continuousOn_const)
  have hisOpen_dom : IsOpen dom :=
    hcoord_contOn.isOpen_inter_preimage (isOpen_extChartAt_source p) hcyl_open
  have hcoord_self : coord p = (0, 0) := by simp [coord]; rfl
  have hmem_dom_self : p ∈ dom :=
    ⟨hp_src, by rw [mem_preimage, hcoord_self]; exact ⟨Metric.mem_ball_self (by positivity),
      by linarith, by linarith⟩⟩
  have hleft_inv : ∀ y ∈ dom, invCoord (coord y) = y := fun y hy ↦ by
    dsimp only [invCoord, coord]
    rw [A.symm_apply_apply, add_sub_cancel, (extChartAt I p).left_inv hy.1]
  have hright_inv : ∀ z ∈ cyl_open, invCoord z ∈ dom ∧ coord (invCoord z) = z := fun z hz ↦ by
    have hz1 : ‖z.1‖ ≤ 4 * r₀ := by
      have h := Metric.mem_ball.mp hz.1; rw [dist_zero_right] at h; exact h.le
    have hz2 : |z.2| ≤ 4 * r₀ := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2.le⟩
    have hz_ball := hclosed_ball z hz1 hz2
    have hztgt : ψ_E z ∈ (extChartAt I p).target := (hR_sub hz_ball).1
    have hsrc : invCoord z ∈ (extChartAt I p).source := (extChartAt I p).map_target hztgt
    have hcz : coord (invCoord z) = z := by
      dsimp only [coord, invCoord]
      rw [(extChartAt I p).right_inv hztgt, add_sub_cancel_left, A.apply_symm_apply]
    exact ⟨⟨hsrc, by rwa [mem_preimage, hcz]⟩, hcz⟩
  have hdom_good : dom ⊆ U_good := fun y hy ↦ by
    have hz_in : coord y ∈ cyl_open := hy.2
    have hz1 : ‖(coord y).1‖ ≤ 4 * r₀ := by
      have h := Metric.mem_ball.mp hz_in.1; rw [dist_zero_right] at h; exact h.le
    have hz2 : |(coord y).2| ≤ 4 * r₀ := abs_le.mpr ⟨by linarith [hz_in.2.1], hz_in.2.2.le⟩
    have hgood : invCoord (coord y) ∈ U_good := (hR_sub (hclosed_ball (coord y) hz1 hz2)).2
    rwa [hleft_inv y hy] at hgood
  have hmf_coord : ∀ y ∈ (extChartAt I p).source, ∀ v : TangentSpace I y,
      e.symm y (A.symm (mfderiv I 𝓘(ℝ, F_prod) coord y v : F_prod)) = v := fun y hy_src v ↦ by
    have hy_base : y ∈ e.baseSet := by simpa [e] using hy_src
    have hcd_sub : HasFDerivAt (fun x : E ↦ A (x - extChartAt I p p)) A.toContinuousLinearMap
        (extChartAt I p y) :=
      A.toContinuousLinearMap.hasFDerivAt.comp (extChartAt I p y)
        ((hasFDerivAt_id (extChartAt I p y)).sub_const (extChartAt I p p))
    have hmfd_sub : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F_prod) (fun x : E ↦ A (x - extChartAt I p p))
        (extChartAt I p y) A.toContinuousLinearMap :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hcd_sub
    have hmfd_coord : HasMFDerivAt I 𝓘(ℝ, F_prod) coord y
        (A.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y)) :=
      hmfd_sub.comp y (mdifferentiableAt_extChartAt (by simpa using hy_src)).hasMFDerivAt
    rw [hmfd_coord.mfderiv]
    let u_E : E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v
    change e.symm y (A.symm (A u_E)) = v
    rw [A.symm_apply_apply]
    have hw_eq : e.continuousLinearMapAt ℝ y v = u_E := by
      dsimp only [e, u_E]
      exact DFunLike.congr_fun
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (by simpa using hy_src)) v
    rw [← hw_eq, ← Trivialization.symmL_apply (R := ℝ) e hy_base]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
  have hmf_invCoord : ∀ z ∈ cyl_open, ∀ w : F_prod,
      mfderiv 𝓘(ℝ, F_prod) I invCoord z w = e.symm (invCoord z) (A.symm w) := fun z hz w ↦ by
    obtain ⟨hy_dom, _⟩ := hright_inv z hz
    have hz1 : ‖z.1‖ ≤ 4 * r₀ := by
      have h := Metric.mem_ball.mp hz.1; rw [dist_zero_right] at h; exact h.le
    have hz2 : |z.2| ≤ 4 * r₀ := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2.le⟩
    have hztgt : ψ_E z ∈ (extChartAt I p).target := (hR_sub (hclosed_ball z hz1 hz2)).1
    have hψ_md : MDifferentiableAt 𝓘(ℝ, F_prod) 𝓘(ℝ, E) ψ_E z :=
      (((contDiff_const (c := extChartAt I p p)).add A.symm.contDiff).contMDiff
        (n := ∞)).mdifferentiableAt (by simp)
    have hcd_inv : MDifferentiableAt 𝓘(ℝ, F_prod) I invCoord z :=
      (((contMDiffWithinAt_extChartAt_symm_target (I := I) (n := 1) p hztgt).contMDiffAt
        (extChartAt_target_mem_nhds' (I := I) hztgt)).mdifferentiableAt one_ne_zero).comp z hψ_md
    have hcd_coord : MDifferentiableAt I 𝓘(ℝ, F_prod) coord (invCoord z) :=
      ((A.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp)).comp (invCoord z)
        ((mdifferentiableAt_extChartAt (by simpa using hy_dom.1)).sub
          ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp)))
    have hev_id : coord ∘ invCoord =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hcyl_open.mem_nhds hz) fun z' hz' ↦ (hright_inv z' hz').2
    have hmfd_id : HasMFDerivAt 𝓘(ℝ, F_prod) 𝓘(ℝ, F_prod) (coord ∘ invCoord) z
        (ContinuousLinearMap.id ℝ F_prod) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id z).congr_of_eventuallyEq hev_id)
    have hcomp_mf : (mfderiv I 𝓘(ℝ, F_prod) coord (invCoord z)
        (mfderiv 𝓘(ℝ, F_prod) I invCoord z w) : F_prod) = w := by
      have h1 := mfderiv_comp_apply z hcd_coord hcd_inv w
      rw [hmfd_id.mfderiv] at h1
      exact h1.symm
    have key := hmf_coord (invCoord z) hy_dom.1 (mfderiv 𝓘(ℝ, F_prod) I invCoord z w)
    rw [hcomp_mf] at key
    exact key.symm
  have hLτ_diff : ∀ {y : X} (_ : y ∈ U_good) (w : F_prod),
      |L_τ y w - (inner ℝ (A (τ p)).1 w.1 - (A (τ p)).2 * w.2)| ≤ η_τ * (‖w.1‖ + |w.2|) :=
    fun {y} hy w ↦ by
      have hnorm_le : ‖w‖ ≤ ‖w.1‖ + |w.2| := by
        change max ‖w.1‖ ‖w.2‖ ≤ ‖w.1‖ + |w.2|
        rw [Real.norm_eq_abs]
        exact max_le (by linarith [abs_nonneg w.2]) (by linarith [norm_nonneg w.1])
      have h1 : ‖(L_τ y - L_τ0) w‖ ≤ ‖L_τ y - L_τ0‖ * ‖w‖ := (L_τ y - L_τ0).le_opNorm w
      have h2 : |L_τ y w - (inner ℝ (A (τ p)).1 w.1 - (A (τ p)).2 * w.2)| =
          ‖(L_τ y - L_τ0) w‖ := by
        rw [Real.norm_eq_abs]; congr 1; rw [← hLτ0_apply]; rfl
      rw [h2]
      exact h1.trans ((mul_le_mul_of_nonneg_right hy.2.2.le (norm_nonneg w)).trans
        (mul_le_mul_of_nonneg_left hnorm_le hητ_pos.le))
  have hbounds : ∀ {y : X}, y ∈ U_good →
      (Q y (0, 1) (0, 1) < 0 ∧ L_τ y (0, 1) < 0) ∧
      (∀ w : F_prod, w ≠ 0 → Q y w w ≤ 0 → Q y (0, 1) w < 0 →
        0 < w.2 ∧ ‖w.1‖ < c_out * w.2) ∧
      (∀ w : F_prod, 0 < w.2 → ‖w.1‖ ≤ c_in * w.2 → Q y w w < 0 ∧ L_τ y w < 0) :=
    fun hy_good ↦ flatCone_perturbation_bounds hc_in_pos hc_in_lt hc_out_gt hAτ_tl hηQ_pos hητ_pos
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _) (min_le_right _ _)
      hQ₀_apply hy_good.2.1 (hLτ_diff hy_good)
  have hTe_symm : ∀ {y : X} (hy_base : y ∈ e.baseSet), e.symm y (T_e y) = τ.timeField y :=
    fun {y} hy_base ↦ by
      rw [← Trivialization.symmL_apply (R := ℝ) e hy_base]
      have h1 : e.continuousLinearMapAt ℝ y (τ.timeField y) = T_e y :=
        Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy_base (τ.timeField y)
      rw [← h1]
      exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base (τ.timeField y)
  have houter : ∀ y ∈ dom, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
      let w : F_prod := mfderiv I 𝓘(ℝ, F_prod) coord y v
      0 < w.2 ∧ ‖w.1‖ < c_out * w.2 := fun y hy v hv ↦ by
    have hy_good : y ∈ U_good := hdom_good hy
    have hy_base : y ∈ e.baseSet := by simpa [e] using hy.1
    obtain ⟨hb0, hb_out, -⟩ := hbounds hy_good
    obtain ⟨w, hw_def⟩ : ∃ w : F_prod, w = mfderiv I 𝓘(ℝ, F_prod) coord y v := ⟨_, rfl⟩
    dsimp only; rw [← hw_def]
    have hw_symm : e.symm y (A.symm w) = v := by rw [hw_def]; exact hmf_coord y hy.1 v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv.ne_zero <| by
      rw [← hw_symm, h0, map_zero, ← Trivialization.symmL_apply (R := ℝ) e hy_base, map_zero]
    have hQ_le : Q y w w ≤ 0 := by
      rw [hQ_apply, g.inCoordinates_apply p hy_base, hw_symm]
      exact ((isFutureCausalVector_iff τ y v).mp hv).1
    have he0_tl : IsFutureTimelikeVector τ y (e.symm y (A.symm (0, 1))) := by
      rw [isFutureTimelikeVector_iff, ← g.inCoordinates_apply p hy_base, ← hQ_apply,
        ← hTe_symm hy_base, ← g.inCoordinates_apply p hy_base]
      exact hb0
    have hpair_neg : Q y (0, 1) w < 0 := by
      rw [hQ_apply, g.inCoordinates_apply p hy_base, hw_symm]
      exact hg.apply_neg_of_isFutureTimelikeVector he0_tl hv
    exact hb_out w hw_ne hQ_le hpair_neg
  have hinner : ∀ z ∈ cyl_open, ∀ w : F_prod, 0 < w.2 → ‖w.1‖ ≤ c_in * w.2 →
      IsFutureTimelikeVector τ (invCoord z) (mfderiv 𝓘(ℝ, F_prod) I invCoord z w) :=
    fun z hz w hw_pos hw_cone ↦ by
      obtain ⟨hy_dom, _⟩ := hright_inv z hz
      have hy_base : invCoord z ∈ e.baseSet := by simpa [e] using hy_dom.1
      rw [hmf_invCoord z hz w, isFutureTimelikeVector_iff, ← g.inCoordinates_apply p hy_base,
        ← hQ_apply, ← hTe_symm hy_base, ← g.inCoordinates_apply p hy_base]
      exact (hbounds (hdom_good hy_dom)).2.2 w hw_pos hw_cone
  let C_chart : FlatConeChart I n g τ p c_in c_out :=
    { A := A
      r₀ := r₀
      r₀_pos := hr₀_pos
      coord := coord
      invCoord := invCoord
      dom := dom
      isOpen_dom := hisOpen_dom
      mem_dom_self := hmem_dom_self
      dom_subset_source := inter_subset_left
      coord_eq := fun _ ↦ rfl
      invCoord_eq := fun _ ↦ rfl
      coord_self := hcoord_self
      invCoord_zero := hinv0
      mapsTo_dom := fun _ hy ↦ hy.2
      closedCyl_subset_target := fun z hz1 hz2 ↦ (hR_sub (hclosed_ball z hz1 hz2)).1
      left_inv := hleft_inv
      right_inv := hright_inv
      outer_cone := houter
      inner_cone := hinner }
  exact ⟨C_chart, hAu₀, hAg, hAv₀⟩

/-- Existence of a `FlatConeChart` around `p : X` aligned with `τ p`. -/
theorem exists_flatConeChart [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (p : X) {c_in c_out : ℝ}
    (hc_in_pos : 0 < c_in) (hc_in_lt : c_in < 1) (hc_out_gt : 1 < c_out) :
    ∃ C : FlatConeChart I n g τ p c_in c_out,
      C.A ((Real.sqrt (-g p (τ p) (τ p)))⁻¹ • (τ p : E)) = (0, 1) ∧
      (∀ v w : E, g p v w = inner ℝ (C.A v).1 (C.A w).1 - (C.A v).2 * (C.A w).2) ∧
      ∀ v : E, g p (τ p) v = -Real.sqrt (-g p (τ p) (τ p)) * (C.A v).2 :=
  exists_flatConeChart_of_timelike hg τ p (τ.isFutureTimelikeVector_self p)
    hc_in_pos hc_in_lt hc_out_gt

omit [FiniteDimensional ℝ E] in
/-- Smoothness of `C.coord` on `C.dom`. -/
theorem FlatConeChart.contMDiffOn_coord {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {p : X} {c_in c_out : ℝ} (C : FlatConeChart I n g τ p c_in c_out) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ C.coord C.dom := by
  have heq : C.coord = fun y ↦ C.A (extChartAt I p y - extChartAt I p p) := funext C.coord_eq
  rw [heq]
  have hsub : C.dom ⊆ (chartAt H p).source := fun y hy ↦ by
    simpa using C.dom_subset_source hy
  exact C.A.contDiff.contMDiff.comp_contMDiffOn
    (((contMDiffOn_extChartAt (I := I) (x := p)).mono hsub).sub contMDiffOn_const)

omit [FiniteDimensional ℝ E] in
/-- Smoothness of `C.invCoord` on `closedBall 0 (4 * r₀) ×ˢ Icc (-4 * r₀) (4 * r₀)`. -/
theorem FlatConeChart.contMDiffOn_invCoord {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {p : X} {c_in c_out : ℝ} (C : FlatConeChart I n g τ p c_in c_out) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I ∞ C.invCoord
      (Metric.closedBall 0 (4 * C.r₀) ×ˢ Icc (-4 * C.r₀) (4 * C.r₀)) := by
  have heq : C.invCoord = fun z ↦ (extChartAt I p).symm (extChartAt I p p + C.A.symm z) :=
    funext C.invCoord_eq
  rw [heq]
  refine (contMDiffOn_extChartAt_symm p).comp
    ((contDiff_const.add C.A.symm.contDiff).contMDiff.contMDiffOn) fun z hz ↦ ?_
  have hz1 : ‖z.1‖ ≤ 4 * C.r₀ := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz.1
  have hz2 : |z.2| ≤ 4 * C.r₀ := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
  exact C.closedCyl_subset_target z hz1 hz2

omit [FiniteDimensional ℝ E] in
/-- Straight coordinate segments inside the `c_in`-cone push forward to smooth future-timelike
curves on `[0, 1]`. -/
theorem FlatConeChart.isPiecewiseFutureTimelikeOn_segment {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {p : X} {c_in c_out : ℝ} (C : FlatConeChart I n g τ p c_in c_out)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz₁ : z₁ ∈ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀))
    (hz₂ : z₂ ∈ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀))
    (ht : z₁.2 < z₂.2) (hcone : ‖z₂.1 - z₁.1‖ ≤ c_in * (z₂.2 - z₁.2)) :
    IsPiecewiseFutureTimelikeOn τ (fun s : ℝ ↦ C.invCoord (z₁ + s • (z₂ - z₁))) 0 1 := by
  let seg : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun s ↦ z₁ + s • (z₂ - z₁)
  have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1,
      seg s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀) :=
    fun s hs ↦ by
      have hconv : Convex ℝ
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀)) :=
        (convex_ball 0 (4 * C.r₀)).prod (convex_Ioo (-4 * C.r₀) (4 * C.r₀))
      have heq_seg : seg s = (1 - s) • z₁ + s • z₂ := by dsimp [seg]; module
      rw [heq_seg]
      exact hconv hz₁ hz₂ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hseg_closed : MapsTo seg (Icc 0 1)
      (Metric.closedBall 0 (4 * C.r₀) ×ˢ Icc (-4 * C.r₀) (4 * C.r₀)) := fun s hs ↦ by
    have hm := hseg_mem s hs
    exact ⟨Metric.ball_subset_closedBall hm.1, Ioo_subset_Icc_self hm.2⟩
  have hseg_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ seg :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  refine .of_contMDiffOn zero_lt_one (C.contMDiffOn_invCoord.comp hseg_sm.contMDiffOn hseg_closed)
    fun s hs ↦ ?_
  have hz_in := hseg_mem s hs
  have hinv_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I ∞ C.invCoord (seg s) :=
    C.contMDiffOn_invCoord.contMDiffAt
      ((isOpen_ball.prod isOpen_Ioo).mem_nhds hz_in |> Filter.mem_of_superset <|
        fun _ h ↦ ⟨Metric.ball_subset_closedBall h.1, Ioo_subset_Icc_self h.2⟩)
  have hseg_deriv : HasDerivAt seg (z₂ - z₁) s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const (z₂ - z₁)).const_add z₁
  have hseg_mfd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) seg s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (z₂ - z₁)) := by
    refine (hasMFDerivAt_iff_hasFDerivAt.mpr hseg_deriv.hasFDerivAt).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun r ↦ ?_
    let r' : ℝ := r
    change r' • (z₂ - z₁) = ((1 : ℝ →L[ℝ] ℝ).smulRight (z₂ - z₁)) r'
    simp [one_apply_eq_self]
  have hcomp_mfd := (hinv_at.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hseg_mfd
  have hvel_eq : curveVelocityWithin I (C.invCoord ∘ seg) (Icc 0 1) s =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I C.invCoord (seg s) (z₂ - z₁) := by
    refine curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_ (uniqueDiffOn_Icc zero_lt_one s hs)
    refine hcomp_mfd.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    let r' : ℝ := r
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I C.invCoord (seg s) (r' • (z₂ - z₁)) =
      r' • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I C.invCoord (seg s) (z₂ - z₁)
    exact map_smul _ r' (z₂ - z₁)
  change IsFutureTimelikeVector τ (C.invCoord (seg s))
    (curveVelocityWithin I (C.invCoord ∘ seg) (Icc 0 1) s)
  rw [hvel_eq]
  exact C.inner_cone (seg s) hz_in (z₂ - z₁) (sub_pos.mpr ht) hcone

omit [FiniteDimensional ℝ E] in
/-- Straight coordinate segments inside the `c_in`-cone witness `ChronoLt`. -/
theorem FlatConeChart.chronoLt_of_mem_cone {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {p : X} {c_in c_out : ℝ} (C : FlatConeChart I n g τ p c_in c_out)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz₁ : z₁ ∈ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀))
    (hz₂ : z₂ ∈ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀))
    (ht : z₁.2 < z₂.2) (hcone : ‖z₂.1 - z₁.1‖ ≤ c_in * (z₂.2 - z₁.2)) :
    ChronoLt τ (C.invCoord z₁) (C.invCoord z₂) :=
  ⟨fun s ↦ C.invCoord (z₁ + s • (z₂ - z₁)), 0, 1,
    C.isPiecewiseFutureTimelikeOn_segment hz₁ hz₂ ht hcone,
    by simp, by simp⟩

/-- **Openness of chronological futures.** For every `x : X`, `{y : X | ChronoLt τ x y}` is open. -/
theorem isOpen_chronoFuture [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (x : X) :
    IsOpen {y : X | ChronoLt τ x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hy
  refine (hγ.induction_on
    (P := fun u v ↦ ChronoLt τ (γ u) (γ v) ∧ {z : X | ChronoLt τ (γ u) z} ∈ 𝓝 (γ v))
    (fun u v huv hsm hvel ↦ ⟨⟨γ, u, v, .of_contMDiffOn huv hsm hvel, rfl, rfl⟩, ?_⟩)
    fun _ _ _ _ _ ih₁ ih₂ ↦
      ⟨ih₁.1.trans ih₂.1, Filter.mem_of_superset ih₂.2 fun _ hz ↦ ih₁.1.trans hz⟩).2
  let v_end : TangentSpace I (γ v) := curveVelocityWithin I γ (Icc u v) v
  have hv_end : IsFutureTimelikeVector τ (γ v) v_end := hvel v (right_mem_Icc.mpr huv.le)
  obtain ⟨C, hAu₀, -, -⟩ := exists_flatConeChart_of_timelike hg τ (γ v) hv_end
    (c_in := 1 / 2) (c_out := 2) (by norm_num) (by norm_num) (by norm_num)
  set a_v : ℝ := Real.sqrt (-g (γ v) v_end v_end)
  have ha_v_pos : 0 < a_v :=
    Real.sqrt_pos.mpr (neg_pos.mpr ((isFutureTimelikeVector_iff τ (γ v) v_end).mp hv_end).1)
  let v_E : E := v_end
  have hAu₀' : C.A (a_v⁻¹ • v_E) = (0, 1) := hAu₀
  have hAv_end : C.A v_E = (0, a_v) := by
    have hsmul : v_E = a_v • (a_v⁻¹ • v_E) := by
      rw [smul_smul, mul_inv_cancel₀ ha_v_pos.ne', one_smul]
    rw [hsmul, map_smul, hAu₀', Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have hmd_v : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc u v) v :=
    hsm.mdifferentiableOn (by simp) v (right_mem_Icc.mpr huv.le)
  have hdw_ext : HasDerivWithinAt (extChartAt I (γ v) ∘ γ) v_E (Icc u v) v :=
    hasDerivWithinAt_extChartAt_comp_curve (hasMFDerivWithinAt_curveVelocityWithin hmd_v)
  have hdw_coord : HasDerivWithinAt (C.coord ∘ γ) (0, a_v) (Icc u v) v := by
    have hsub := hdw_ext.sub_const (extChartAt I (γ v) (γ v))
    have hcomp : HasDerivWithinAt (C.A ∘ fun x ↦ (extChartAt I (γ v) ∘ γ) x -
        extChartAt I (γ v) (γ v)) (C.A v_E) (Icc u v) v :=
      C.A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt v hsub
    rw [hAv_end] at hcomp
    exact hcomp.congr (fun s _ ↦ C.coord_eq (γ s)) (C.coord_eq (γ v))
  have htend_left : Tendsto (fun h : ℝ ↦ v - h) (𝓝[>] (0 : ℝ)) (𝓝[Icc u v \ {v}] v) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto' 0 v (sub_zero v)).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr huv)] with h hh
    exact ⟨⟨by linarith [hh.2], by linarith [hh.1]⟩, by simp; linarith [hh.1]⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hdw_coord).comp htend_left
  have hdom_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), γ (v - h) ∈ C.dom := by
    have hcont_v : ContinuousWithinAt γ (Icc u v) v := hsm.continuousOn v (right_mem_Icc.mpr huv.le)
    have h1 := hcont_v.tendsto (C.isOpen_dom.mem_nhds C.mem_dom_self)
    exact (htend_left.mono_right (nhdsWithin_mono v Set.sdiff_subset)).eventually h1
  obtain ⟨h, hh_oo, hh_dom, hh_slope⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.mpr huv))
    (Filter.Eventually.and hdom_ev
      (Metric.tendsto_nhds.mp hslope (a_v / 4) (by positivity)))).exists
  set s := v - h
  have hs_oo : s ∈ Ioo u v := ⟨by linarith [hh_oo.2], by linarith [hh_oo.1]⟩
  have hsl_eq : slope (C.coord ∘ γ) v s = (-h⁻¹) • C.coord (γ s) := by
    simp only [slope_def_module, Function.comp_apply, C.coord_self, Prod.mk_zero_zero, sub_zero, s]
    have hsub_v : (v - h) - v = -h := by ring
    rw [hsub_v, inv_neg]
  rw [Function.comp_apply, hsl_eq, Prod.dist_eq, Real.dist_eq] at hh_slope
  have hx_bound : ‖(-h⁻¹) • (C.coord (γ s)).1 - 0‖ < a_v / 4 :=
    (le_max_left _ _).trans_lt hh_slope
  have ht_bound : |(-h⁻¹) * (C.coord (γ s)).2 - a_v| < a_v / 4 :=
    (le_max_right _ _).trans_lt hh_slope
  rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hh_oo.1)] at hx_bound
  have ht_neg : (C.coord (γ s)).2 < -(3 / 4) * a_v * h := by
    have h1 := (abs_lt.mp ht_bound).1
    have h2 := mul_lt_mul_of_pos_left h1 hh_oo.1
    have h3 : h * (-h⁻¹ * (C.coord (γ s)).2 - a_v) = -(C.coord (γ s)).2 - a_v * h := by
      field_simp [hh_oo.1.ne']
    linarith
  have hx_le : ‖(C.coord (γ s)).1‖ < (1 / 4) * a_v * h := by
    have h2 := mul_lt_mul_of_pos_left hx_bound hh_oo.1
    have h3 : h * (h⁻¹ * ‖(C.coord (γ s)).1‖) = ‖(C.coord (γ s)).1‖ := by
      field_simp [hh_oo.1.ne']
    rwa [h3, show h * (a_v / 4) = (1 / 4) * a_v * h by ring] at h2
  let U_W : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {w | (C.coord (γ s)).2 < w.2 ∧
      ‖w.1 - (C.coord (γ s)).1‖ < (1 / 2) * (w.2 - (C.coord (γ s)).2)}
  let W : Set X := C.dom ∩ C.coord ⁻¹' U_W
  have hW_open : IsOpen W := by
    have hcont_c : ContinuousOn C.coord C.dom := C.contMDiffOn_coord.continuousOn
    refine hcont_c.isOpen_inter_preimage C.isOpen_dom ?_
    exact isOpen_lt continuous_const continuous_snd |>.inter
      (isOpen_lt (continuous_fst.sub continuous_const).norm
        (continuous_const.mul (continuous_snd.sub continuous_const)))
  have hyv_W : γ v ∈ W := by
    refine ⟨C.mem_dom_self, ?_, ?_⟩
    · rw [C.coord_self]; linarith [mul_pos ha_v_pos hh_oo.1]
    · rw [C.coord_self, zero_sub, norm_neg, zero_sub]
      linarith [ht_neg, hx_le, mul_pos ha_v_pos hh_oo.1]
  refine Filter.mem_of_superset (hW_open.mem_nhds hyv_W) fun z hz ↦ ?_
  have h1 : ChronoLt τ (γ u) (γ s) :=
    ⟨γ, u, s, (IsPiecewiseFutureTimelikeOn.of_contMDiffOn huv hsm hvel).mono le_rfl
      hs_oo.1 hs_oo.2.le, rfl, rfl⟩
  have h2 : ChronoLt τ (γ s) z := by
    have hseg := C.chronoLt_of_mem_cone (C.mapsTo_dom hh_dom) (C.mapsTo_dom hz.1)
      hz.2.1 hz.2.2.le
    rwa [C.left_inv (γ s) hh_dom, C.left_inv z hz.1] at hseg
  exact h1.trans h2

/-- **Openness of chronological pasts.** For every `y : X`, `{x : X | ChronoLt τ x y}` is open. -/
theorem isOpen_chronoPast [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (y : X) :
    IsOpen {x : X | ChronoLt τ x y} := by
  simpa only [chronoLt_reverse_iff] using isOpen_chronoFuture hg (reverseTimeOrientation τ) y

/-- Existence of a chronological past sequence `p_seq m ≪ x` converging to `x` with
`p_seq 0 ≪ p_seq (m + 1)`. -/
theorem exists_chronoLt_past_seq [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (x : X) :
    ∃ p_seq : ℕ → X, (∀ m, ChronoLt τ (p_seq m) x) ∧
      (∀ m, ChronoLt τ (p_seq 0) (p_seq (m + 1))) ∧ Tendsto p_seq atTop (𝓝 x) := by
  obtain ⟨C, -, -, -⟩ := exists_flatConeChart hg τ x
    (c_in := 1 / 2) (c_out := 2) (by norm_num) (by norm_num) (by norm_num)
  have hr₀ : 0 < C.r₀ := C.r₀_pos
  let z_m : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun m ↦ (0, -(C.r₀ / ((m : ℝ) + 1)))
  have hz_mem : ∀ m, z_m m ∈ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀) := fun m ↦ by
    refine ⟨Metric.mem_ball_self (by positivity), ?_, ?_⟩
    · dsimp only [z_m]
      have h1 : C.r₀ / ((m : ℝ) + 1) ≤ C.r₀ :=
        div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    · dsimp only [z_m]
      have hpos : 0 < C.r₀ / ((m : ℝ) + 1) := div_pos hr₀ (by positivity)
      linarith
  let p_seq : ℕ → X := fun m ↦ C.invCoord (z_m m)
  refine ⟨p_seq, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
  · have h0 : (0, 0) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * C.r₀) ×ˢ
        Ioo (-4 * C.r₀) (4 * C.r₀) :=
      ⟨Metric.mem_ball_self (by positivity), by linarith, by linarith⟩
    have hpos : 0 < C.r₀ / ((m : ℝ) + 1) := div_pos hr₀ (by positivity)
    have hlt : (z_m m).2 < (0 : ℝ) := by dsimp [z_m]; linarith
    have hcone : ‖(0 : EuclideanSpace ℝ (Fin n)) - (z_m m).1‖ ≤ (1 / 2) * (0 - (z_m m).2) := by
      dsimp [z_m]; simp only [sub_zero, norm_zero]; linarith
    have hch := C.chronoLt_of_mem_cone (hz_mem m) h0 hlt hcone
    rwa [C.invCoord_zero] at hch
  · have hlt : (z_m 0).2 < (z_m (m + 1)).2 := by
      dsimp [z_m]
      have h1 : C.r₀ / ((m : ℝ) + 1 + 1) < C.r₀ / 1 :=
        div_lt_div_of_pos_left hr₀ zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) m])
      push_cast; linarith
    have hcone : ‖(z_m (m + 1)).1 - (z_m 0).1‖ ≤ (1 / 2) * ((z_m (m + 1)).2 - (z_m 0).2) := by
      have hfst : (z_m (m + 1)).1 - (z_m 0).1 = 0 := sub_self 0
      rw [hfst, norm_zero]; linarith
    exact C.chronoLt_of_mem_cone (hz_mem 0) (hz_mem (m + 1)) hlt hcone
  · have hztend : Tendsto z_m atTop (𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      have hdiv : Tendsto (fun m : ℕ ↦ C.r₀ / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [neg_zero] using hdiv.neg
    have hinv_cont : ContinuousAt C.invCoord (0, 0) :=
      (C.contMDiffOn_invCoord.continuousOn).continuousAt
        (prod_mem_nhds (Metric.closedBall_mem_nhds 0 (by positivity))
          (Icc_mem_nhds (by linarith) (by linarith)))
    rw [← C.invCoord_zero]
    exact hinv_cont.tendsto.comp hztend

/-- Existence of a chronological future sequence `x ≪ q_seq m` converging to `x` with
`q_seq (m + 1) ≪ q_seq 0`. -/
theorem exists_chronoLt_future_seq [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (x : X) :
    ∃ q_seq : ℕ → X, (∀ m, ChronoLt τ x (q_seq m)) ∧
      (∀ m, ChronoLt τ (q_seq (m + 1)) (q_seq 0)) ∧ Tendsto q_seq atTop (𝓝 x) := by
  obtain ⟨q_seq, h1, h2, h3⟩ := exists_chronoLt_past_seq hg (reverseTimeOrientation τ) x
  simp only [chronoLt_reverse_iff] at h1 h2
  exact ⟨q_seq, h1, h2, h3⟩

end FlatConeCharts

/-! ### 3. Non-Vacuity Witness on Minkowski Space -/

-- **Non-vacuity witness**: `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)` admits a
-- `FlatConeChart` at `(0, 0)` with open chronological future and past cones.
example :
    ∃ C : FlatConeChart 𝓘(ℝ, ℝ × ℝ) 1 minkowskiMetric2 minkowskiTimeOrientation2
        (0, 0) (1 / 2) 2,
      0 < C.r₀ ∧ IsOpen {y : ℝ × ℝ | ChronoLt minkowskiTimeOrientation2 (0, 0) y} ∧
        ChronoLt minkowskiTimeOrientation2 (0, -1) (0, 1) := by
  have hlor : IsLorentzianMetric 1 minkowskiMetric2 := isLorentzianMetric_minkowskiMetric2
  obtain ⟨C, -, -, -⟩ := exists_flatConeChart hlor minkowskiTimeOrientation2 (0, 0)
    (c_in := 1 / 2) (c_out := 2) (by norm_num) (by norm_num) (by norm_num)
  have hch : ChronoLt minkowskiTimeOrientation2 (0, -1) (0, 1) := by
    refine ⟨fun t ↦ (0, t), -1, 1, .of_contMDiffOn (by norm_num)
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht ↦ ?_, rfl, rfl⟩
    have hd : HasDerivWithinAt (fun s : ℝ ↦ ((0 : ℝ), s)) (0, 1) (Icc (-1) 1) t :=
      (((hasFDerivAt_const (0 : ℝ) t).prodMk (hasFDerivAt_id t)).hasDerivAt).hasDerivWithinAt
    rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin,
      hd.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    norm_num
  exact ⟨C, C.r₀_pos, isOpen_chronoFuture hlor minkowskiTimeOrientation2 (0, 0), hch⟩

end Lorentzian

end
