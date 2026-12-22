module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Piecewise-Continuous Regulated Spaces on Closed Intervals

This module develops the functional-analytic framework for piecewise-continuous regulated
trajectories on `[a, b]` with finitely many jump discontinuities `J : Finset ℝ`, including
compactness-based uniform boundedness, Bochner integrability on `(a, b]`, and the bundled
Banach space `PC([a, b]; X)` with the uniform supremum norm and isometric embedding of
`C([a, b]; X)`.

## Main declarations

* `TauCeti.Semigroups.IsPiecewiseContinuousOn`: regulated piecewise-continuity predicate on
  `[a, b]` with finite jump set `J : Finset ℝ`, left-continuity at jumps in `(a, b]`, and
  existence of right limits at jumps in `[a, b)`.
* `TauCeti.Semigroups.IsPiecewiseContinuousOn.bddAbove_norm_image`: uniform norm bound on `[a, b]`.
* `TauCeti.Semigroups.IsPiecewiseContinuousOn.integrableOn_Ioc`: Bochner integrability on `(a, b]`.
* `TauCeti.Semigroups.PiecewiseContinuousMap`: bundled Banach space `PC([a, b]; X)` equipped with
  the uniform supremum norm, algebraic and module structure, `CompleteSpace` when `X` is complete,
  and isometric embedding `ContinuousMap.toPiecewiseContinuousMap`.

## References

* Anqi Dong, Xin Mao, Can Chen, *Controllability and Observability of Temporal Hypergraphs*,
  arXiv:2408.12085 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Semigroups

/-! ### Piecewise-continuous functions on a closed interval -/

section IntervalFilters

private lemma nhdsLT_le_nhdsWithin_Icc_diff {a b : ℝ} (J : Finset ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioc a b) (htJ : t ∉ J) :
    𝓝[<] t ≤ 𝓝[Set.Icc a b \ (J : Set ℝ)] t := by
  rw [nhdsWithin_le_iff]
  have h1 : Set.Ioo a t ∈ 𝓝[<] t :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)) self_mem_nhdsWithin
  have h2 : (J : Set ℝ)ᶜ ∈ 𝓝[<] t :=
    mem_nhdsWithin_of_mem_nhds (J.finite_toSet.isClosed.compl_mem_nhds htJ)
  filter_upwards [h1, h2] with s hs hsJ
  exact ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hsJ⟩

private lemma nhdsGT_le_nhdsWithin_Icc_diff {a b : ℝ} (J : Finset ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico a b) (htJ : t ∉ J) :
    𝓝[>] t ≤ 𝓝[Set.Icc a b \ (J : Set ℝ)] t := by
  rw [nhdsWithin_le_iff]
  have h1 : Set.Ioo t b ∈ 𝓝[>] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
  have h2 : (J : Set ℝ)ᶜ ∈ 𝓝[>] t :=
    mem_nhdsWithin_of_mem_nhds (J.finite_toSet.isClosed.compl_mem_nhds htJ)
  filter_upwards [h1, h2] with s hs hsJ
  exact ⟨⟨ht.1.trans hs.1.le, hs.2.le⟩, hsJ⟩

private lemma eventuallyEq_nhdsLT_of_eqOn {X : Type*} {a b : ℝ} {y₁ y₂ : ℝ → X}
    (heq : Set.EqOn y₁ y₂ (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Ioc a b) :
    y₁ =ᶠ[𝓝[<] t] y₂ := by
  have hmem : Set.Ioo a t ∈ 𝓝[<] t :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)) self_mem_nhdsWithin
  filter_upwards [hmem] with s hs
  exact heq ⟨hs.1.le, hs.2.le.trans ht.2⟩

private lemma eventuallyEq_nhdsGT_of_eqOn {X : Type*} {a b : ℝ} {y₁ y₂ : ℝ → X}
    (heq : Set.EqOn y₁ y₂ (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Ico a b) :
    y₁ =ᶠ[𝓝[>] t] y₂ := by
  have hmem : Set.Ioo t b ∈ 𝓝[>] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
  filter_upwards [hmem] with s hs
  exact heq ⟨ht.1.trans hs.1.le, hs.2.le⟩

end IntervalFilters

section IsPiecewiseContinuousOn

variable {X : Type*} [TopologicalSpace X]

/-- Piecewise-continuity of `y : ℝ → X` on `[a, b]` with finite jump set `J : Finset ℝ`:
continuous on `[a, b] \ J`, left-continuous at jumps in `J ∩ (a, b]`, and admitting right-hand
limits at jumps in `J ∩ [a, b)`. -/
def IsPiecewiseContinuousOn (a b : ℝ) (J : Finset ℝ) (y : ℝ → X) : Prop :=
  ContinuousOn y (Set.Icc a b \ (J : Set ℝ)) ∧
    (∀ t ∈ J, t ∈ Set.Ioc a b → Filter.Tendsto y (𝓝[<] t) (𝓝 (y t))) ∧
    (∀ t ∈ J, t ∈ Set.Ico a b → ∃ yR : X, Filter.Tendsto y (𝓝[>] t) (𝓝 yR))

/-- Equational unfolding of `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def (a b : ℝ) (J : Finset ℝ) (y : ℝ → X) :
    IsPiecewiseContinuousOn a b J y =
      (ContinuousOn y (Set.Icc a b \ (J : Set ℝ)) ∧
        (∀ t ∈ J, t ∈ Set.Ioc a b → Filter.Tendsto y (𝓝[<] t) (𝓝 (y t))) ∧
        (∀ t ∈ J, t ∈ Set.Ico a b → ∃ yR : X, Filter.Tendsto y (𝓝[>] t) (𝓝 yR))) := by
  rw [IsPiecewiseContinuousOn]

/-- Logical unfolding of `IsPiecewiseContinuousOn`. -/
@[simp, grind =]
theorem isPiecewiseContinuousOn_iff {a b : ℝ} {J : Finset ℝ} {y : ℝ → X} :
    IsPiecewiseContinuousOn a b J y ↔
      ContinuousOn y (Set.Icc a b \ (J : Set ℝ)) ∧
        (∀ t ∈ J, t ∈ Set.Ioc a b → Filter.Tendsto y (𝓝[<] t) (𝓝 (y t))) ∧
        (∀ t ∈ J, t ∈ Set.Ico a b → ∃ yR : X, Filter.Tendsto y (𝓝[>] t) (𝓝 yR)) :=
  Iff.rfl

/-- Continuity away from the finite jump set `J` extracted from `IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.continuousOn_diff {a b : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) : ContinuousOn y (Set.Icc a b \ (J : Set ℝ)) :=
  hy.1

/-- A piecewise-continuous function on `[a, b]` is left-continuous at every point of `(a, b]`. -/
theorem IsPiecewiseContinuousOn.tendsto_nhdsLT {a b : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) {t : ℝ} (ht : t ∈ Set.Ioc a b) :
    Filter.Tendsto y (𝓝[<] t) (𝓝 (y t)) := by
  by_cases htJ : t ∈ J
  · exact hy.2.1 t htJ ht
  · exact (hy.1 t ⟨Set.Ioc_subset_Icc_self ht, htJ⟩).tendsto.mono_left
      (nhdsLT_le_nhdsWithin_Icc_diff J ht htJ)

/-- A piecewise-continuous function on `[a, b]` admits a right-hand limit at every point of
`[a, b)`. -/
theorem IsPiecewiseContinuousOn.exists_tendsto_nhdsGT {a b : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) {t : ℝ} (ht : t ∈ Set.Ico a b) :
    ∃ yR : X, Filter.Tendsto y (𝓝[>] t) (𝓝 yR) := by
  by_cases htJ : t ∈ J
  · exact hy.2.2 t htJ ht
  · exact ⟨y t, (hy.1 t ⟨Set.Ico_subset_Icc_self ht, htJ⟩).tendsto.mono_left
      (nhdsGT_le_nhdsWithin_Icc_diff J ht htJ)⟩

/-- At any non-jump point `t ∈ [a, b) \ J`, a piecewise-continuous function is right-continuous. -/
theorem IsPiecewiseContinuousOn.tendsto_nhdsGT_of_notMem {a b : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) {t : ℝ} (ht : t ∈ Set.Ico a b) (htJ : t ∉ J) :
    Filter.Tendsto y (𝓝[>] t) (𝓝 (y t)) :=
  (hy.1 t ⟨Set.Ico_subset_Icc_self ht, htJ⟩).tendsto.mono_left
    (nhdsGT_le_nhdsWithin_Icc_diff J ht htJ)

/-- Congruence of `IsPiecewiseContinuousOn` under agreement on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.congr {a b : ℝ} {J : Finset ℝ} {y₁ y₂ : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y₁) (heq : Set.EqOn y₁ y₂ (Set.Icc a b)) :
    IsPiecewiseContinuousOn a b J y₂ := by
  refine ⟨hy.1.congr (fun t ht => (heq ht.1).symm), fun t htJ ht => ?_, fun t htJ ht => ?_⟩
  · rw [← heq (Set.Ioc_subset_Icc_self ht)]
    exact (hy.2.1 t htJ ht).congr' (eventuallyEq_nhdsLT_of_eqOn heq ht)
  · obtain ⟨yR, hyR⟩ := hy.2.2 t htJ ht
    exact ⟨yR, hyR.congr' (eventuallyEq_nhdsGT_of_eqOn heq ht)⟩

/-- Enlarging the finite jump set preserves `IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.mono_set {a b : ℝ} {J₁ J₂ : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J₁ y) (hJ : J₁ ⊆ J₂) :
    IsPiecewiseContinuousOn a b J₂ y :=
  ⟨hy.1.mono (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr hJ)),
    fun _ _ ht => hy.tendsto_nhdsLT ht, fun _ _ ht => hy.exists_tendsto_nhdsGT ht⟩

/-- Restricting the interval `[a', b'] ⊆ [a, b]` preserves `IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.mono_interval {a b a' b' : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) (hsub : Set.Icc a' b' ⊆ Set.Icc a b) :
    IsPiecewiseContinuousOn a' b' J y := by
  refine ⟨hy.1.mono (Set.sdiff_subset_sdiff_left hsub), ?_, ?_⟩
  · intro t htJ ht
    have h : a' ≤ b' := ht.1.le.trans ht.2
    exact hy.2.1 t htJ ⟨(hsub (Set.left_mem_Icc.mpr h)).1.trans_lt ht.1,
      ht.2.trans (hsub (Set.right_mem_Icc.mpr h)).2⟩
  · intro t htJ ht
    have h : a' ≤ b' := ht.1.trans ht.2.le
    exact hy.2.2 t htJ ⟨(hsub (Set.left_mem_Icc.mpr h)).1.trans ht.1,
      ht.2.trans_le (hsub (Set.right_mem_Icc.mpr h)).2⟩

/-- Every function continuous on `[a, b]` is piecewise-continuous on `[a, b]` for any jump set. -/
theorem _root_.ContinuousOn.isPiecewiseContinuousOn {a b : ℝ} (J : Finset ℝ) {y : ℝ → X}
    (hy : ContinuousOn y (Set.Icc a b)) : IsPiecewiseContinuousOn a b J y := by
  refine ⟨hy.mono Set.sdiff_subset, fun t _ ht => ?_, fun t _ ht => ?_⟩
  · refine (hy t (Set.Ioc_subset_Icc_self ht)).tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1))
      self_mem_nhdsWithin) fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
  · refine ⟨y t, (hy t (Set.Ico_subset_Icc_self ht)).tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)⟩
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)))
      fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩

/-- Every globally continuous function is piecewise-continuous on `[a, b]` for any jump set. -/
theorem _root_.Continuous.isPiecewiseContinuousOn (a b : ℝ) (J : Finset ℝ) {y : ℝ → X}
    (hy : Continuous y) : IsPiecewiseContinuousOn a b J y :=
  hy.continuousOn.isPiecewiseContinuousOn J

/-- Constant functions are piecewise-continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_const (a b : ℝ) (J : Finset ℝ) (c : X) :
    IsPiecewiseContinuousOn a b J (fun _ => c) :=
  continuous_const.isPiecewiseContinuousOn a b J

/-- The zero function is piecewise-continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_zero [Zero X] (a b : ℝ) (J : Finset ℝ) :
    IsPiecewiseContinuousOn a b J (0 : ℝ → X) :=
  continuous_const.isPiecewiseContinuousOn a b J

/-- Pointwise sum of two piecewise-continuous functions is piecewise-continuous. -/
theorem IsPiecewiseContinuousOn.add [Add X] [ContinuousAdd X] {a b : ℝ} {J : Finset ℝ}
    {y₁ y₂ : ℝ → X} (h₁ : IsPiecewiseContinuousOn a b J y₁)
    (h₂ : IsPiecewiseContinuousOn a b J y₂) : IsPiecewiseContinuousOn a b J (y₁ + y₂) := by
  refine ⟨h₁.1.add h₂.1, fun t htJ ht => (h₁.2.1 t htJ ht).add (h₂.2.1 t htJ ht),
    fun t htJ ht => ?_⟩
  obtain ⟨yR₁, hyR₁⟩ := h₁.2.2 t htJ ht
  obtain ⟨yR₂, hyR₂⟩ := h₂.2.2 t htJ ht
  exact ⟨yR₁ + yR₂, hyR₁.add hyR₂⟩

/-- Pointwise negation of a piecewise-continuous function is piecewise-continuous. -/
theorem IsPiecewiseContinuousOn.neg [Neg X] [ContinuousNeg X] {a b : ℝ} {J : Finset ℝ}
    {y : ℝ → X} (hy : IsPiecewiseContinuousOn a b J y) : IsPiecewiseContinuousOn a b J (-y) := by
  refine ⟨hy.1.neg, fun t htJ ht => (hy.2.1 t htJ ht).neg, fun t htJ ht => ?_⟩
  obtain ⟨yR, hyR⟩ := hy.2.2 t htJ ht
  exact ⟨-yR, hyR.neg⟩

/-- Pointwise difference of two piecewise-continuous functions is piecewise-continuous. -/
theorem IsPiecewiseContinuousOn.sub [Sub X] [ContinuousSub X] {a b : ℝ} {J : Finset ℝ}
    {y₁ y₂ : ℝ → X} (h₁ : IsPiecewiseContinuousOn a b J y₁)
    (h₂ : IsPiecewiseContinuousOn a b J y₂) : IsPiecewiseContinuousOn a b J (y₁ - y₂) := by
  refine ⟨h₁.1.sub h₂.1, fun t htJ ht => (h₁.2.1 t htJ ht).sub (h₂.2.1 t htJ ht),
    fun t htJ ht => ?_⟩
  obtain ⟨yR₁, hyR₁⟩ := h₁.2.2 t htJ ht
  obtain ⟨yR₂, hyR₂⟩ := h₂.2.2 t htJ ht
  exact ⟨yR₁ - yR₂, hyR₁.sub hyR₂⟩

/-- Constant scalar multiple of a piecewise-continuous function is piecewise-continuous. -/
theorem IsPiecewiseContinuousOn.smul {𝕜 : Type*} [SMul 𝕜 X] [ContinuousConstSMul 𝕜 X]
    {a b : ℝ} {J : Finset ℝ} {y : ℝ → X} (hy : IsPiecewiseContinuousOn a b J y) (c : 𝕜) :
    IsPiecewiseContinuousOn a b J (c • y) := by
  refine ⟨hy.1.const_smul c, fun t htJ ht => (hy.2.1 t htJ ht).const_smul c,
    fun t htJ ht => ?_⟩
  obtain ⟨yR, hyR⟩ := hy.2.2 t htJ ht
  exact ⟨c • yR, hyR.const_smul c⟩

/-- Finite sums of piecewise-continuous functions are piecewise-continuous. -/
theorem isPiecewiseContinuousOn_sum {ι : Type*} [AddCommMonoid X] [ContinuousAdd X]
    {a b : ℝ} {J : Finset ℝ} (s : Finset ι) {y : ι → ℝ → X}
    (hy : ∀ i ∈ s, IsPiecewiseContinuousOn a b J (y i)) :
    IsPiecewiseContinuousOn a b J (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPiecewiseContinuousOn_zero a b J
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hy i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hy j (Finset.mem_insert_of_mem hj))

/-- A single-jump function `t ↦ if τ₀ < t then g t else 0` is piecewise-continuous on `[a, b]`
with jump set `J` whenever `g` is continuous on `[τ₀, ∞)` and either `τ₀ ∈ J` or `τ₀ ∉ [a, b)`.
-/
theorem isPiecewiseContinuousOn_ite_gt [Zero X] {a b : ℝ} {J : Finset ℝ} {τ₀ : ℝ} {g : ℝ → X}
    (hτ : τ₀ ∈ J ∨ τ₀ ∉ Set.Ico a b) (hg : ContinuousOn g (Set.Ici τ₀)) :
    IsPiecewiseContinuousOn a b J (fun t => if τ₀ < t then g t else 0) := by
  refine ⟨fun t ht => ?_, fun t _ ht => ?_, fun t _ ht => ?_⟩
  · rcases lt_trichotomy t τ₀ with hlt | rfl | hgt
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ => (0 : X)) _ t).congr_of_eventuallyEq ?_
        (ite_eq_right_iff.mpr fun h => absurd h hlt.not_gt)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with s hs
      exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (le_of_lt hs))
    · have hnot : t ∉ Set.Ico a b := hτ.elim (fun h => absurd h ht.2) id
      have htb : b ≤ t := not_lt.mp fun hltb => hnot ⟨ht.1.1, hltb⟩
      refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ => (0 : X)) _ t).congr_of_eventuallyEq ?_
        (ite_eq_right_iff.mpr fun h => absurd h (lt_irrefl t))
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (hs.1.2.trans htb))
    · have hgc : ContinuousAt g t := (hg t hgt.le).continuousAt (Ici_mem_nhds hgt)
      refine hgc.continuousWithinAt.congr_of_eventuallyEq ?_
        (ite_eq_left_iff.mpr fun h => absurd hgt h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with s hs
      exact ite_eq_left_iff.mpr fun h => absurd hs h
  · rcases le_or_gt t τ₀ with hle | hgt
    · dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hle)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (hs.le.trans hle))).symm
    · have hgc : ContinuousAt g t := (hg t hgt.le).continuousAt (Ici_mem_nhds hgt)
      dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hgt h]
      refine (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with s hs
      exact (ite_eq_left_iff.mpr fun h => absurd hs h).symm
  · rcases lt_or_ge t τ₀ with hlt | hle
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with s hs
      exact (ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (le_of_lt hs))).symm
    · refine ⟨g t, ((hg t hle).tendsto.mono_left
          (nhdsWithin_mono t (Set.Ioi_subset_Ici hle))).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_left_iff.mpr fun h => absurd (hle.trans_lt hs) h).symm

/-- A step function with a single jump at `τ₀ ∈ J` is piecewise-continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_singleJump [Zero X] {a b : ℝ} {J : Finset ℝ} {τ₀ : ℝ}
    (hτ : τ₀ ∈ J) (v : X) :
    IsPiecewiseContinuousOn a b J (fun t => if τ₀ < t then v else 0) :=
  isPiecewiseContinuousOn_ite_gt (Or.inl hτ) continuousOn_const

end IsPiecewiseContinuousOn

section BoundednessAndIntegrability

variable {X : Type*} [NormedAddCommGroup X]

private lemma IsPiecewiseContinuousOn.exists_local_norm_bound {a b : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Set.Icc a b, |s - t| < δ → ‖y s‖ ≤ C := by
  by_cases htJ : t ∈ J
  · have hleft : ∃ δ₁ > 0, ∀ s ∈ Set.Icc a b, s < t → t - s < δ₁ → ‖y s‖ ≤ ‖y t‖ + 1 := by
      by_cases hlt : a < t
      · obtain ⟨δ₁, hδ₁, hspec⟩ := Metric.eventually_nhds_iff.mp <|
          eventually_nhdsWithin_iff.mp ((hy.2.1 t htJ ⟨hlt, ht.2⟩).norm
            (gt_mem_nhds (lt_add_one _)))
        refine ⟨δ₁, hδ₁, fun s _ hst hdist => (hspec ?_ hst).le⟩
        rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr hst), neg_sub]
      · exact ⟨1, one_pos, fun s hs hst _ => absurd (hs.1.trans_lt hst) hlt⟩
    have hright : ∃ δ₂ > 0, ∃ C₂ : ℝ,
        ∀ s ∈ Set.Icc a b, t < s → s - t < δ₂ → ‖y s‖ ≤ C₂ := by
      by_cases hlt : t < b
      · obtain ⟨yR, hyR⟩ := hy.2.2 t htJ ⟨ht.1, hlt⟩
        obtain ⟨δ₂, hδ₂, hspec⟩ := Metric.eventually_nhds_iff.mp <|
          eventually_nhdsWithin_iff.mp (hyR.norm (gt_mem_nhds (lt_add_one _)))
        refine ⟨δ₂, hδ₂, ‖yR‖ + 1, fun s _ hts hdist => (hspec ?_ hts).le⟩
        rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
      · exact ⟨1, one_pos, 0, fun s hs hts _ => absurd (hts.trans_le hs.2) hlt⟩
    obtain ⟨δ₁, hδ₁, hL⟩ := hleft
    obtain ⟨δ₂, hδ₂, C₂, hR⟩ := hright
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max (‖y t‖ + 1) C₂, fun s hs hdist => ?_⟩
    rcases lt_trichotomy s t with hst | rfl | hts
    · refine (hL s hs hst ?_).trans (le_max_left _ _)
      rw [abs_of_neg (sub_neg.mpr hst), neg_sub] at hdist
      exact hdist.trans_le (min_le_left _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
    · refine (hR s hs hts ?_).trans (le_max_right _ _)
      rw [abs_of_pos (sub_pos.mpr hts)] at hdist
      exact hdist.trans_le (min_le_right _ _)
  · obtain ⟨δ₁, hδ₁, hspec⟩ := Metric.eventually_nhds_iff.mp <|
      eventually_nhdsWithin_iff.mp ((hy.1 t ⟨ht, htJ⟩).norm.tendsto (gt_mem_nhds (lt_add_one _)))
    obtain ⟨δ₂, hδ₂, hJball⟩ := Metric.mem_nhds_iff.mp
      (J.finite_toSet.isClosed.compl_mem_nhds htJ)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ‖y t‖ + 1, fun s hs hdist => ?_⟩
    have hsJ : s ∉ J := fun hmem => hJball
      (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hdist.trans_le (min_le_right _ _))) hmem
    exact (hspec (by rw [Real.dist_eq]; exact hdist.trans_le (min_le_left _ _)) ⟨hs, hsJ⟩).le

/-- **Compactness boundedness**: any piecewise-continuous function on `[a, b]` is uniformly
bounded in norm on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.bddAbove_norm_image {a b : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ‖y t‖ ≤ C := by
  by_cases hab : a ≤ b
  · have hloc : ∀ t : Set.Icc a b,
        ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Set.Icc a b, |s - t| < δ → ‖y s‖ ≤ C :=
      fun t => hy.exists_local_norm_bound t.property
    choose δ hδpos C hC using hloc
    let δ₀ : ℝ → ℝ := fun t => if ht : t ∈ Set.Icc a b then δ ⟨t, ht⟩ else 1
    let C₀ : ℝ → ℝ := fun t => if ht : t ∈ Set.Icc a b then C ⟨t, ht⟩ else 0
    have hδ₀_pos : ∀ t ∈ Set.Icc a b, 0 < δ₀ t := fun t ht => by
      dsimp [δ₀]; rw [dite_eq_left ht]; exact hδpos ⟨t, ht⟩
    obtain ⟨F, hFIcc, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun t _ => Metric.isOpen_ball (x := t) (ε := δ₀ t))
      (fun t ht => Set.mem_biUnion ht (Metric.mem_ball_self (hδ₀_pos t ht)))
    let S : Finset ℝ := insert 0 (hFfin.toFinset.image C₀)
    have hSne : S.Nonempty := Finset.insert_nonempty 0 _
    let Cmax : ℝ := S.max' hSne
    refine ⟨Cmax, Finset.le_max' S 0 (Finset.mem_insert_self 0 _), fun s hs => ?_⟩
    obtain ⟨t, htF, hst⟩ := Set.mem_iUnion₂.mp (hFcov hs)
    have htIcc : t ∈ Set.Icc a b := hFIcc htF
    rw [Metric.mem_ball, Real.dist_eq] at hst
    have hst' : |s - t| < δ ⟨t, htIcc⟩ := by
      dsimp [δ₀] at hst; rwa [dite_eq_left htIcc] at hst
    have h1 : ‖y s‖ ≤ C₀ t := by
      dsimp [C₀]; rw [dite_eq_left htIcc]; exact hC ⟨t, htIcc⟩ s hs hst'
    have h2 : C₀ t ≤ Cmax := Finset.le_max' S (C₀ t)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C₀ (hFfin.mem_toFinset.mpr htF)))
    exact h1.trans h2
  · exact ⟨0, le_rfl, fun t ht => absurd (ht.1.trans ht.2) hab⟩

/-- Every piecewise-continuous function on `[a, b]` is Bochner integrable on `(a, b]`. -/
theorem IsPiecewiseContinuousOn.integrableOn_Ioc {a b : ℝ} {J : Finset ℝ} {y : ℝ → X}
    (hy : IsPiecewiseContinuousOn a b J y) : IntegrableOn y (Set.Ioc a b) volume := by
  obtain ⟨C, _, hC⟩ := hy.bddAbove_norm_image
  have hopen : IsOpen (Set.Ioo a b \ (J : Set ℝ)) := isOpen_Ioo.sdiff J.finite_toSet.isClosed
  have hm1 : AEStronglyMeasurable y (volume.restrict (Set.Ioo a b \ (J : Set ℝ))) :=
    (hy.1.mono (Set.sdiff_subset_sdiff_left Set.Ioo_subset_Icc_self)).aestronglyMeasurable
      hopen.measurableSet
  have hsub : Set.Ioc a b \ (Set.Ioo a b \ (J : Set ℝ)) ⊆ insert b (J : Set ℝ) := by
    intro t ⟨htIoc, htnot⟩
    by_cases htJ : t ∈ (J : Set ℝ)
    · exact Or.inr htJ
    · exact Or.inl (eq_of_le_of_not_lt htIoc.2 fun hlt => htnot ⟨⟨htIoc.1, hlt⟩, htJ⟩)
  have hnull : volume (Set.Ioc a b \ (Set.Ioo a b \ (J : Set ℝ))) = 0 :=
    measure_mono_null hsub ((J.finite_toSet.insert b).measure_zero volume)
  have hae_eq : (Set.Ioo a b \ (J : Set ℝ)) =ᵐ[volume] Set.Ioc a b := by
    rw [ae_eq_set]
    have hsub_empty : (Set.Ioo a b \ (J : Set ℝ)) \ Set.Ioc a b = ∅ :=
      Set.sdiff_eq_empty.mpr (Set.sdiff_subset.trans Set.Ioo_subset_Ioc_self)
    exact ⟨by rw [hsub_empty, measure_empty], hnull⟩
  rw [IntegrableOn, ← Measure.restrict_congr_set hae_eq] at *
  exact IntegrableOn.of_bound ((measure_mono
    (Set.sdiff_subset.trans Set.Ioo_subset_Ioc_self)).trans_lt measure_Ioc_lt_top) hm1 C
    (ae_restrict_of_forall_mem hopen.measurableSet fun t ht =>
      hC t (Set.Ioo_subset_Icc_self ht.1))

end BoundednessAndIntegrability

/-! ### Bundled Banach space `PiecewiseContinuousMap` (`PC([a, b]; X)`) -/

/-- Bundled space `PC([a, b]; X)` of piecewise-continuous regulated functions on `[a, b]` with
possible jump discontinuities confined to a finite set `J : Finset ℝ`. -/
structure PiecewiseContinuousMap (a b : ℝ) (J : Finset ℝ) (X : Type*) [TopologicalSpace X] where
  /-- The underlying function on `[a, b]`. -/
  toFun : Set.Icc a b → X
  /-- Continuity on `[a, b] \ J`. -/
  continuousOn_toFun : ContinuousOn toFun {t : Set.Icc a b | (t : ℝ) ∉ J}
  /-- Left-continuity at jumps in `J ∩ (a, b]`. -/
  tendsto_nhdsLT' : ∀ t ∈ J, ∀ ht : t ∈ Set.Ioc a b,
    Filter.Tendsto toFun (𝓝[<] (⟨t, Set.Ioc_subset_Icc_self ht⟩ : Set.Icc a b))
      (𝓝 (toFun ⟨t, Set.Ioc_subset_Icc_self ht⟩))
  /-- Existence of right limits at jumps in `J ∩ [a, b)`. -/
  tendsto_nhdsGT' : ∀ t ∈ J, ∀ ht : t ∈ Set.Ico a b,
    ∃ yR : X, Filter.Tendsto toFun
      (𝓝[>] (⟨t, Set.Ico_subset_Icc_self ht⟩ : Set.Icc a b)) (𝓝 yR)

namespace PiecewiseContinuousMap

section Topological

variable {a b : ℝ} {J : Finset ℝ} {X : Type*} [TopologicalSpace X]

instance instFunLike : FunLike (PiecewiseContinuousMap a b J X) (Set.Icc a b) X where
  coe := toFun
  coe_injective y₁ y₂ h := by cases y₁; cases y₂; congr

@[ext]
theorem ext {y₁ y₂ : PiecewiseContinuousMap a b J X} (h : ∀ t, y₁ t = y₂ t) : y₁ = y₂ :=
  DFunLike.ext y₁ y₂ h

@[simp]
theorem coe_mk (f : Set.Icc a b → X) (h1 h2 h3) :
    (⟨f, h1, h2, h3⟩ : PiecewiseContinuousMap a b J X) = f :=
  rfl

/-- Continuity away from the jump set `J`. -/
theorem continuousOn (y : PiecewiseContinuousMap a b J X) :
    ContinuousOn y {t : Set.Icc a b | (t : ℝ) ∉ J} :=
  y.continuousOn_toFun

private lemma tendsto_subtype_nhdsLT {a b t : ℝ} (ht : t ∈ Set.Ioc a b) :
    Filter.Tendsto (Subtype.val : Set.Icc a b → ℝ)
      (𝓝[<] (⟨t, Set.Ioc_subset_Icc_self ht⟩ : Set.Icc a b)) (𝓝[<] t) :=
  continuous_subtypeVal.continuousAt.tendsto.inf (tendsto_principal_principal.mpr fun _ hs => hs)

private lemma tendsto_subtype_nhdsGT {a b t : ℝ} (ht : t ∈ Set.Ico a b) :
    Filter.Tendsto (Subtype.val : Set.Icc a b → ℝ)
      (𝓝[>] (⟨t, Set.Ico_subset_Icc_self ht⟩ : Set.Icc a b)) (𝓝[>] t) :=
  continuous_subtypeVal.continuousAt.tendsto.inf (tendsto_principal_principal.mpr fun _ hs => hs)

private lemma tendsto_projIcc_nhdsGT {a b t : ℝ} (ht : t ∈ Set.Ico a b) :
    Filter.Tendsto (Set.projIcc a b (ht.1.trans ht.2.le)) (𝓝[>] t)
      (𝓝[>] (⟨t, Set.Ico_subset_Icc_self ht⟩ : Set.Icc a b)) := by
  have hab : a ≤ b := ht.1.trans ht.2.le
  have hcont : ContinuousAt (Set.projIcc a b hab) t := continuous_projIcc.continuousAt
  have hlim := hcont.tendsto
  rw [Set.projIcc_of_mem hab (Set.Ico_subset_Icc_self ht)] at hlim
  refine tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))] with s hs
  change (⟨t, Set.Ico_subset_Icc_self ht⟩ : Set.Icc a b) < Set.projIcc a b hab s
  rw [← Subtype.coe_lt_coe, Set.coe_projIcc, min_eq_right hs.2.le,
    max_eq_right (ht.1.trans hs.1.le)]
  exact hs.1

private lemma tendsto_projIcc_nhdsLT {a b t : ℝ} (ht : t ∈ Set.Ioc a b) :
    Filter.Tendsto (Set.projIcc a b (ht.1.le.trans ht.2)) (𝓝[<] t)
      (𝓝[<] (⟨t, Set.Ioc_subset_Icc_self ht⟩ : Set.Icc a b)) := by
  have hab : a ≤ b := ht.1.le.trans ht.2
  have hcont : ContinuousAt (Set.projIcc a b hab) t := continuous_projIcc.continuousAt
  have hlim := hcont.tendsto
  rw [Set.projIcc_of_mem hab (Set.Ioc_subset_Icc_self ht)] at hlim
  refine tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1))
    self_mem_nhdsWithin] with s hs
  change Set.projIcc a b hab s < ⟨t, Set.Ioc_subset_Icc_self ht⟩
  rw [← Subtype.coe_lt_coe, Set.coe_projIcc, min_eq_right (hs.2.le.trans ht.2),
    max_eq_right hs.1.le]
  exact hs.2

/-- Construct an element of `PiecewiseContinuousMap a b J X` from a map `y : ℝ → X` satisfying
`IsPiecewiseContinuousOn a b J y`. -/
def ofIsPiecewiseContinuousOn (y : ℝ → X) (hy : IsPiecewiseContinuousOn a b J y) :
    PiecewiseContinuousMap a b J X where
  toFun t := y t
  continuousOn_toFun :=
    (hy.1.comp continuous_subtypeVal.continuousOn fun t ht => ⟨t.property, ht⟩)
  tendsto_nhdsLT' t htJ ht := (hy.2.1 t htJ ht).comp (tendsto_subtype_nhdsLT ht)
  tendsto_nhdsGT' t htJ ht := by
    obtain ⟨yR, hyR⟩ := hy.2.2 t htJ ht
    exact ⟨yR, hyR.comp (tendsto_subtype_nhdsGT ht)⟩

@[simp]
theorem ofIsPiecewiseContinuousOn_apply (y : ℝ → X) (hy : IsPiecewiseContinuousOn a b J y)
    (t : Set.Icc a b) : ofIsPiecewiseContinuousOn y hy t = y t := by
  rw [ofIsPiecewiseContinuousOn]; rfl

/-- Extending a bundled `PiecewiseContinuousMap` by `0` outside `[a, b]` yields an
`IsPiecewiseContinuousOn` function on `ℝ`. -/
theorem isPiecewiseContinuousOn_extend [Zero X] (y : PiecewiseContinuousMap a b J X) :
    IsPiecewiseContinuousOn a b J (fun t => if h : t ∈ Set.Icc a b then y ⟨t, h⟩ else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have htIcc : t ∈ Set.Icc a b := ht.1
    have hab : a ≤ b := htIcc.1.trans htIcc.2
    have hcont : ContinuousWithinAt (fun s => y (Set.projIcc a b hab s))
        (Set.Icc a b \ (J : Set ℝ)) t := by
      have hyc := y.continuousOn ⟨t, htIcc⟩ ht.2
      rw [← Set.projIcc_of_mem hab htIcc] at hyc
      exact hyc.comp continuous_projIcc.continuousWithinAt fun s hs => by
        simpa [Set.projIcc_of_mem hab hs.1] using hs.2
    refine hcont.congr (fun s hs => ?_) ?_
    · rw [dite_eq_left hs.1, Set.projIcc_of_mem hab hs.1]
    · rw [dite_eq_left htIcc, Set.projIcc_of_mem hab htIcc]
  · intro t htJ ht
    dsimp only
    rw [dite_eq_left (Set.Ioc_subset_Icc_self ht)]
    refine ((y.tendsto_nhdsLT' t htJ ht).comp (tendsto_projIcc_nhdsLT ht)).congr' ?_
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1))
      self_mem_nhdsWithin] with s hs
    have hsIcc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [Function.comp_apply, Set.projIcc_of_mem (ht.1.le.trans ht.2) hsIcc,
      dite_eq_left hsIcc]
    rfl
  · intro t htJ ht
    obtain ⟨yR, hyR⟩ := y.tendsto_nhdsGT' t htJ ht
    refine ⟨yR, (hyR.comp (tendsto_projIcc_nhdsGT ht)).congr' ?_⟩
    filter_upwards [inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))] with s hs
    have hsIcc : s ∈ Set.Icc a b := ⟨ht.1.trans hs.1.le, hs.2.le⟩
    rw [Function.comp_apply, Set.projIcc_of_mem (ht.1.trans ht.2.le) hsIcc,
      dite_eq_left hsIcc]
    rfl

end Topological

section ContinuousEmbed

/-- Embed a continuous map `C([a, b], X)` into `PiecewiseContinuousMap a b J X`. -/
def _root_.ContinuousMap.toPiecewiseContinuousMap {a b : ℝ} {X : Type*} [TopologicalSpace X]
    (f : C(Set.Icc a b, X)) (J : Finset ℝ) : PiecewiseContinuousMap a b J X where
  toFun := f
  continuousOn_toFun := f.continuous.continuousOn
  tendsto_nhdsLT' _ _ _ := f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  tendsto_nhdsGT' t _ ht :=
    ⟨f ⟨t, Set.Ico_subset_Icc_self ht⟩,
      f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

@[simp]
theorem _root_.ContinuousMap.toPiecewiseContinuousMap_apply {a b : ℝ} {X : Type*}
    [TopologicalSpace X] (f : C(Set.Icc a b, X)) (J : Finset ℝ) (t : Set.Icc a b) :
    f.toPiecewiseContinuousMap J t = f t := by
  rw [ContinuousMap.toPiecewiseContinuousMap]; rfl

end ContinuousEmbed

section Algebraic

variable {a b : ℝ} {J : Finset ℝ} {X : Type*} [TopologicalSpace X]

instance instZero [Zero X] : Zero (PiecewiseContinuousMap a b J X) :=
  ⟨⟨0, continuousOn_const, fun _ _ _ => tendsto_const_nhds,
    fun _ _ _ => ⟨0, tendsto_const_nhds⟩⟩⟩

@[simp]
theorem zero_apply [Zero X] (t : Set.Icc a b) :
    (0 : PiecewiseContinuousMap a b J X) t = 0 := rfl

instance instAdd [Add X] [ContinuousAdd X] : Add (PiecewiseContinuousMap a b J X) where
  add y₁ y₂ :=
    ⟨y₁ + y₂, y₁.continuousOn_toFun.add y₂.continuousOn_toFun,
      fun t htJ ht => (y₁.tendsto_nhdsLT' t htJ ht).add (y₂.tendsto_nhdsLT' t htJ ht),
      fun t htJ ht =>
        let ⟨r₁, hr₁⟩ := y₁.tendsto_nhdsGT' t htJ ht
        let ⟨r₂, hr₂⟩ := y₂.tendsto_nhdsGT' t htJ ht
        ⟨r₁ + r₂, hr₁.add hr₂⟩⟩

@[simp]
theorem add_apply [Add X] [ContinuousAdd X] (y₁ y₂ : PiecewiseContinuousMap a b J X)
    (t : Set.Icc a b) : (y₁ + y₂) t = y₁ t + y₂ t := rfl

instance instNeg [Neg X] [ContinuousNeg X] : Neg (PiecewiseContinuousMap a b J X) where
  neg y :=
    ⟨-y, y.continuousOn_toFun.neg, fun t htJ ht => (y.tendsto_nhdsLT' t htJ ht).neg,
      fun t htJ ht => let ⟨r, hr⟩ := y.tendsto_nhdsGT' t htJ ht; ⟨-r, hr.neg⟩⟩

@[simp]
theorem neg_apply [Neg X] [ContinuousNeg X] (y : PiecewiseContinuousMap a b J X)
    (t : Set.Icc a b) : (-y) t = -y t := rfl

instance instSub [Sub X] [ContinuousSub X] : Sub (PiecewiseContinuousMap a b J X) where
  sub y₁ y₂ :=
    ⟨y₁ - y₂, y₁.continuousOn_toFun.sub y₂.continuousOn_toFun,
      fun t htJ ht => (y₁.tendsto_nhdsLT' t htJ ht).sub (y₂.tendsto_nhdsLT' t htJ ht),
      fun t htJ ht =>
        let ⟨r₁, hr₁⟩ := y₁.tendsto_nhdsGT' t htJ ht
        let ⟨r₂, hr₂⟩ := y₂.tendsto_nhdsGT' t htJ ht
        ⟨r₁ - r₂, hr₁.sub hr₂⟩⟩

@[simp]
theorem sub_apply [Sub X] [ContinuousSub X] (y₁ y₂ : PiecewiseContinuousMap a b J X)
    (t : Set.Icc a b) : (y₁ - y₂) t = y₁ t - y₂ t := rfl

instance instSMul {𝕜 : Type*} [SMul 𝕜 X] [ContinuousConstSMul 𝕜 X] :
    SMul 𝕜 (PiecewiseContinuousMap a b J X) where
  smul c y :=
    ⟨c • y, y.continuousOn_toFun.const_smul c,
      fun t htJ ht => (y.tendsto_nhdsLT' t htJ ht).const_smul c,
      fun t htJ ht => let ⟨r, hr⟩ := y.tendsto_nhdsGT' t htJ ht; ⟨c • r, hr.const_smul c⟩⟩

@[simp]
theorem smul_apply {𝕜 : Type*} [SMul 𝕜 X] [ContinuousConstSMul 𝕜 X] (c : 𝕜)
    (y : PiecewiseContinuousMap a b J X) (t : Set.Icc a b) : (c • y) t = c • y t := rfl

instance instAddCommGroup [AddCommGroup X] [IsTopologicalAddGroup X] :
    AddCommGroup (PiecewiseContinuousMap a b J X) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModule {𝕜 : Type*} [Semiring 𝕜] [AddCommGroup X] [IsTopologicalAddGroup X]
    [Module 𝕜 X] [ContinuousConstSMul 𝕜 X] : Module 𝕜 (PiecewiseContinuousMap a b J X) :=
  DFunLike.coe_injective.module 𝕜
    { toFun := (⇑), map_zero' := rfl, map_add' := fun _ _ => rfl } (fun _ _ => rfl)

end Algebraic

section Normed

variable {a b : ℝ} {J : Finset ℝ} {X : Type*} [NormedAddCommGroup X]

/-- By compactness of `[a, b]`, the pointwise norms of any `y ∈ PC([a, b]; X)` are bounded
above. -/
theorem bddAbove_range_norm (y : PiecewiseContinuousMap a b J X) :
    BddAbove (Set.range fun t : Set.Icc a b => ‖y t‖) := by
  obtain ⟨C, _, hC⟩ := y.isPiecewiseContinuousOn_extend.bddAbove_norm_image
  exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa [t.property] using hC t.val t.property⟩

instance instNorm : Norm (PiecewiseContinuousMap a b J X) :=
  ⟨fun y => sSup (Set.range fun t : Set.Icc a b => ‖y t‖)⟩

/-- Supremum-norm formula on `PiecewiseContinuousMap a b J X`. -/
theorem norm_def (y : PiecewiseContinuousMap a b J X) :
    ‖y‖ = sSup (Set.range fun t : Set.Icc a b => ‖y t‖) := rfl

/-- Pointwise evaluation is bounded by the supremum norm. -/
theorem norm_apply_le (y : PiecewiseContinuousMap a b J X) (t : Set.Icc a b) : ‖y t‖ ≤ ‖y‖ :=
  le_csSup y.bddAbove_range_norm (Set.mem_range_self t)

/-- Nonnegative characterization of the supremum norm on `PiecewiseContinuousMap a b J X`. -/
theorem norm_le_iff_of_nonneg {y : PiecewiseContinuousMap a b J X} {C : ℝ} (hC : 0 ≤ C) :
    ‖y‖ ≤ C ↔ ∀ t : Set.Icc a b, ‖y t‖ ≤ C := by
  refine ⟨fun h t => (y.norm_apply_le t).trans h, fun h => ?_⟩
  rcases isEmpty_or_nonempty (Set.Icc a b) with hE | hNE
  · rw [norm_def, Set.range_eq_empty, Real.sSup_empty]; exact hC
  · exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 h)

private theorem norm_nonneg' (y : PiecewiseContinuousMap a b J X) : 0 ≤ ‖y‖ := by
  rcases isEmpty_or_nonempty (Set.Icc a b) with hE | hNE
  · rw [norm_def, Set.range_eq_empty, Real.sSup_empty]
  · exact (norm_nonneg (y hNE.some)).trans (y.norm_apply_le hNE.some)

instance instNormedAddCommGroup : NormedAddCommGroup (PiecewiseContinuousMap a b J X) where
  dist y₁ y₂ := ‖y₁ - y₂‖
  dist_self y := by
    simp only [sub_self]
    exact le_antisymm ((norm_le_iff_of_nonneg le_rfl).2 fun _ => by simp) (norm_nonneg' _)
  dist_comm y₁ y₂ := by rw [← neg_sub]; simp only [norm_def, neg_apply, norm_neg]
  dist_triangle y₁ y₂ y₃ := by
    refine (norm_le_iff_of_nonneg (add_nonneg (norm_nonneg' _) (norm_nonneg' _))).2 fun t => ?_
    calc ‖(y₁ - y₃) t‖ = ‖(y₁ - y₂) t + (y₂ - y₃) t‖ := by simp [sub_add_sub_cancel]
      _ ≤ ‖(y₁ - y₂) t‖ + ‖(y₂ - y₃) t‖ := norm_add_le _ _
      _ ≤ ‖y₁ - y₂‖ + ‖y₂ - y₃‖ :=
          add_le_add ((y₁ - y₂).norm_apply_le t) ((y₂ - y₃).norm_apply_le t)
  edist_dist y₁ y₂ := by simp only [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg' (y₁ - y₂))]
  eq_of_dist_eq_zero {y₁ y₂} h := by
    ext t
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (((y₁ - y₂).norm_apply_le t).trans h.le) (norm_nonneg _)))
  dist_eq y₁ y₂ := by
    change ‖y₁ - y₂‖ = ‖-y₁ + y₂‖
    rw [show -y₁ + y₂ = -(y₁ - y₂) by abel]
    simp only [norm_def, neg_apply, norm_neg]

instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    NormedSpace 𝕜 (PiecewiseContinuousMap a b J X) where
  norm_smul_le c y :=
    (norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg y))).2 fun t => by
      rw [smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (y.norm_apply_le t) (norm_nonneg c)

/-- The canonical embedding `C([a, b]; X) → PC([a, b]; X)` is isometric. -/
theorem norm_toPiecewiseContinuousMap (f : C(Set.Icc a b, X)) :
    ‖f.toPiecewiseContinuousMap J‖ = ‖f‖ :=
  le_antisymm
    ((norm_le_iff_of_nonneg (norm_nonneg f)).2 fun t => ContinuousMap.norm_coe_le_norm f t)
    ((ContinuousMap.norm_le f (norm_nonneg (f.toPiecewiseContinuousMap J))).2 fun t =>
      (f.toPiecewiseContinuousMap J).norm_apply_le t)

instance instCompleteSpace [CompleteSpace X] : CompleteSpace (PiecewiseContinuousMap a b J X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun y hy => ?_
  rcases cauchySeq_iff_le_tendsto_0.1 hy with ⟨r, hr0, hr_bound, hr_lim⟩
  have hpt_cau : ∀ t : Set.Icc a b, CauchySeq fun n => y n t := fun t =>
    cauchySeq_iff_le_tendsto_0.2 ⟨r, hr0, fun n m N hn hm => by
      have hb := hr_bound n m N hn hm
      rw [dist_eq_norm] at hb ⊢
      exact ((y n - y m).norm_apply_le t).trans hb, hr_lim⟩
  choose F hF using fun t => cauchySeq_tendsto_of_complete (hpt_cau t)
  have hF_bound : ∀ t N, ‖y N t - F t‖ ≤ r N := fun t N =>
    le_of_tendsto (tendsto_const_nhds.sub (hF t)).norm
      (Filter.eventually_atTop.2 ⟨N, fun n hn => by
        have hb := hr_bound N n N le_rfl hn
        rw [dist_eq_norm] at hb
        exact ((y N - y n).norm_apply_le t).trans hb⟩)
  have hunif : TendstoUniformly (fun n t => y n t) F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    refine ((tendsto_order.1 hr_lim).2 ε hε).mono fun n hn t => ?_
    rw [dist_comm, dist_eq_norm]
    exact (hF_bound t n).trans_lt hn
  have hF_cont : ContinuousOn F {t : Set.Icc a b | (t : ℝ) ∉ J} :=
    hunif.tendstoUniformlyOn.continuousOn
      (Frequently.of_forall fun n => (y n).continuousOn)
  have hF_lt : ∀ t ∈ J, ∀ ht : t ∈ Set.Ioc a b,
      Filter.Tendsto F (𝓝[<] (⟨t, Set.Ioc_subset_Icc_self ht⟩ : Set.Icc a b))
        (𝓝 (F ⟨t, Set.Ioc_subset_Icc_self ht⟩)) := by
    intro t htJ ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hunif) (ε / 3) (by positivity))
    filter_upwards [(Metric.tendsto_nhds.mp ((y N).tendsto_nhdsLT' t htJ ht))
      (ε / 3) (by positivity)] with s hs
    have hs1 : dist (F s) (y N s) < ε / 3 := hN N le_rfl s
    have hs3 : dist (y N ⟨t, Set.Ioc_subset_Icc_self ht⟩) (F ⟨t, Set.Ioc_subset_Icc_self ht⟩) <
        ε / 3 := by rw [dist_comm]; exact hN N le_rfl _
    calc dist (F s) (F ⟨t, Set.Ioc_subset_Icc_self ht⟩)
        ≤ dist (F s) (y N s) + dist (y N s) (y N ⟨t, Set.Ioc_subset_Icc_self ht⟩) +
            dist (y N ⟨t, Set.Ioc_subset_Icc_self ht⟩) (F ⟨t, Set.Ioc_subset_Icc_self ht⟩) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hs1 hs) hs3
      _ = ε := by ring
  have hF_gt : ∀ t ∈ J, ∀ ht : t ∈ Set.Ico a b,
      ∃ yR : X, Filter.Tendsto F (𝓝[>] (⟨t, Set.Ico_subset_Icc_self ht⟩ : Set.Icc a b))
        (𝓝 yR) := by
    intro t htJ ht
    let t₀ : Set.Icc a b := ⟨t, Set.Ico_subset_Icc_self ht⟩
    have hne : Filter.NeBot (𝓝[>] t₀) := (tendsto_projIcc_nhdsGT ht).neBot
    choose L hL using fun n => (y n).tendsto_nhdsGT' t htJ ht
    have hL_cau : CauchySeq L := cauchySeq_iff_le_tendsto_0.2 ⟨r, hr0, fun n m N hn hm => by
      have hle : ∀ᶠ s in 𝓝[>] t₀, dist (y n s) (y m s) ≤ r N := Filter.Eventually.of_forall
        fun s => by
          have hb := hr_bound n m N hn hm
          rw [dist_eq_norm] at hb ⊢
          exact ((y n - y m).norm_apply_le s).trans hb
      exact le_of_tendsto ((hL n).dist (hL m)) hle, hr_lim⟩
    obtain ⟨LR, hLR⟩ := cauchySeq_tendsto_of_complete hL_cau
    refine ⟨LR, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hunif) (ε / 3) (by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hLR (ε / 3) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.mp (hL (max N₁ N₂))) (ε / 3) (by positivity)] with s hs
    calc dist (F s) LR
        ≤ dist (F s) (y (max N₁ N₂) s) + dist (y (max N₁ N₂) s) (L (max N₁ N₂)) +
            dist (L (max N₁ N₂)) LR := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add
          (hN₁ _ (le_max_left _ _) s) hs) (hN₂ _ (le_max_right _ _))
      _ = ε := by ring
  refine ⟨⟨F, hF_cont, hF_lt, hF_gt⟩, tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hr_lim)⟩
  rw [dist_eq_norm]
  exact (norm_le_iff_of_nonneg (hr0 N)).2 fun t => hF_bound t N

end Normed

end PiecewiseContinuousMap

end TauCeti.Semigroups

end
