module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ScaleFunction
public import PaperLib.Probability.LevyProcess.SkorokhodReflection
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided

import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.Basic

/-!
# Two-Sided Exit Theory, Strong Markov Property, and Pistorius Reflected Exit Formulas

Fluctuation theory for real càdlàg Lévy processes:
1. `firstDownCrossing` and càdlàg crossing bounds.
2. `levyFiltration`, `IsRightStoppingTime`, `IsLevyProcess.strongMarkov_integral_mul`, and
   `IsLevyProcess.integral_expNeg_add_of_strongMarkov`.
3. `HasTwoSidedExitFormulas`, `HasTwoSidedExitFormulas.logConcaveOn`, and right-differentiability.
4. Pistorius reflected exit Laplace transforms (`pistorius_inventory_exit_laplace`,
   `pistorius_storage_exit_laplace`).
5. Expected reflected exit times (`r ↓ 0`) and concrete witnesses.

## References

* Kohki Iba, *Conditioning to avoid bounded sets for a one-dimensional L\'{e}vy processes*,
  arXiv:2501.02776 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open BoundedContinuousFunction Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal NNRat Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: First Down-Crossing Time and Càdlàg Crossing Lemmas -/

section FirstDownCrossing

/-- First strict down-crossing time $\tau^-(a) = \inf \{t \ge 0 \mid z(t) < a\} \in [0, \infty]$. -/
def firstDownCrossing (z : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ := firstUpCrossing (fun t ↦ -z t) (-a)

lemma firstDownCrossing_def (z : ℝ → ℝ) :
    firstDownCrossing z = fun a ↦ firstUpCrossing (fun t ↦ -z t) (-a) := rfl

@[simp, grind =] lemma firstDownCrossing_apply (z : ℝ → ℝ) (a : ℝ) :
    firstDownCrossing z a = firstUpCrossing (fun t ↦ -z t) (-a) := rfl

/-- `firstDownCrossing` is antitone in the threshold level `a`. -/
theorem firstDownCrossing_anti_level (z : ℝ → ℝ) : Antitone (firstDownCrossing z) :=
  fun _ _ hab ↦ firstUpCrossing_mono_level (fun t ↦ -z t) (neg_le_neg hab)

/-- `firstDownCrossing` is monotone in the path on `[0, ∞)`. -/
theorem firstDownCrossing_mono_path {z₁ z₂ : ℝ → ℝ} (h : ∀ t ≥ 0, z₁ t ≤ z₂ t) (a : ℝ) :
    firstDownCrossing z₁ a ≤ firstDownCrossing z₂ a :=
  firstUpCrossing_anti_path (fun t ht ↦ neg_le_neg (h t ht)) (-a)

@[simp] theorem firstUpCrossing_neg_eq_firstDownCrossing (z : ℝ → ℝ) (u : ℝ) :
    firstUpCrossing (fun t ↦ -z t) u = firstDownCrossing z (-u) := by simp [firstDownCrossing_apply]

theorem firstDownCrossing_neg_eq_firstUpCrossing (z : ℝ → ℝ) (a : ℝ) :
    firstDownCrossing (fun t ↦ -z t) a = firstUpCrossing z (-a) := by simp [firstDownCrossing_apply]

/-- Shifting a path upward by `c` shifts `firstUpCrossing` threshold down by `c`. -/
theorem firstUpCrossing_add_const (z : ℝ → ℝ) (c u : ℝ) :
    firstUpCrossing (fun t ↦ c + z t) u = firstUpCrossing z (u - c) := by
  simp only [firstUpCrossing_apply, sub_lt_iff_lt_add']

/-- Shifting a path upward by `c` shifts `firstDownCrossing` threshold down by `c`. -/
theorem firstDownCrossing_add_const (z : ℝ → ℝ) (c a : ℝ) :
    firstDownCrossing (fun t ↦ c + z t) a = firstDownCrossing z (a - c) := by
  rw [firstDownCrossing_apply, show (fun t ↦ -(c + z t)) = fun t ↦ -c + (-z t) by ext t; ring,
    firstUpCrossing_add_const, firstDownCrossing_apply]; congr 1; ring

/-- For `t ≥ 0`, `firstDownCrossing z a < ENNReal.ofReal t` iff `z s < a` for some `s ∈ [0, t)`. -/
theorem firstDownCrossing_lt_ofReal_iff (z : ℝ → ℝ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    firstDownCrossing z a < ENNReal.ofReal t ↔ ∃ s ∈ Ico 0 t, z s < a := by
  rw [firstDownCrossing_apply, firstUpCrossing_lt_ofReal_iff _ _ ht]; simp only [neg_lt_neg_iff]

/-- Running-infimum bridge for càdlàg `z` continuous at `t > 0`. -/
theorem sInf_lt_iff_firstDownCrossing_lt {z : ℝ → ℝ} (hz : IsCadlag (fun s : ℝ≥0 ↦ z s))
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousAt z t) (a : ℝ) :
    sInf (z '' Icc 0 t) < a ↔ firstDownCrossing z a < ENNReal.ofReal t := by
  have hneg : (-z) '' Icc 0 t = -(z '' Icc 0 t) := by
    ext y; simp only [mem_image, Set.mem_neg, Pi.neg_apply, neg_eq_iff_eq_neg]
  have hsup := sSup_gt_iff_firstUpCrossing_lt (hz.continuous_comp continuous_neg) ht hcont.neg (-a)
  rw [hneg, Real.sSup_neg, neg_lt_neg_iff] at hsup; exact hsup

/-- The first strict down-crossing time `ω ↦ firstDownCrossing (L · ω) a` is measurable. -/
theorem IsLevyProcess.measurable_firstDownCrossing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (h : IsLevyProcess P L) (a : ℝ) :
    Measurable (fun ω ↦ firstDownCrossing (L · ω) a) :=
  (isLevyProcess_neg h).measurable_firstUpCrossing (-a)

private lemma continuousWithinAt_Ici_cadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici (Real.toNNReal t)) (Real.toNNReal t) :=
    (Ioi_union_left (a := Real.toNNReal t)).symm ▸ continuousWithinAt_union.mpr
      ⟨hf.isRightContinuous _, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private lemma isCadlag_bdd_Icc' {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) : BddAbove (f '' Icc 0 t) ∧ BddBelow (f '' Icc 0 t) := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun s : ℝ≥0 ↦ f (s : ℝ)) '' Icc 0 ⟨t, ht⟩ = f '' Icc 0 t from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.val_nonneg, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd
  exact ⟨hbdd.bddAbove, hbdd.bddBelow⟩

private lemma isCadlag_shift_sub {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsCadlag (fun s : ℝ≥0 ↦ f (t₀ + (s : ℝ)) - f t₀) := by
  refine IsCadlag.sub ⟨fun a ↦ ((hf.isRightContinuous (⟨t₀, ht₀⟩ + a)).comp
    (continuous_const.add continuous_id).continuousWithinAt
    fun _ hb ↦ add_lt_add_right hb _).congr (fun _ _ ↦ rfl) rfl, fun a ↦ ?_⟩ IsCadlag.const
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (⟨t₀, ht₀⟩ + a)
  exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hb ↦ add_lt_add_right hb _⟩)⟩

private lemma le_of_lt_firstUpCrossing {z : ℝ → ℝ} {u s : ℝ} (hs : 0 ≤ s)
    (hlt : ENNReal.ofReal s < firstUpCrossing z u) : z s ≤ u := by
  by_contra hgt; push Not at hgt; let r : ℝ≥0 := ⟨s, hs⟩
  have hle : firstUpCrossing z u ≤ (r : ℝ≥0∞) := firstUpCrossing_apply z u ▸ sInf_le ⟨r, hgt, rfl⟩
  exact not_lt_of_ge hle (by rwa [ENNReal.ofReal_eq_coe_nnreal hs] at hlt)

private lemma ge_of_lt_firstDownCrossing {z : ℝ → ℝ} {a s : ℝ} (hs : 0 ≤ s)
    (hlt : ENNReal.ofReal s < firstDownCrossing z a) : a ≤ z s := by
  linarith [le_of_lt_firstUpCrossing hs hlt]

/-- Right-continuity at a finite first up-crossing time yields `u ≤ z τ.toReal`. -/
theorem le_eval_firstUpCrossing_of_isCadlag {z : ℝ → ℝ} (hz : IsCadlag (fun s : ℝ≥0 ↦ z s))
    {u : ℝ} (hfin : firstUpCrossing z u ≠ ⊤) : u ≤ z (firstUpCrossing z u).toReal := by
  set t₀ : ℝ := (firstUpCrossing z u).toReal; have ht₀ : 0 ≤ t₀ := ENNReal.toReal_nonneg
  have hof : ENNReal.ofReal t₀ = firstUpCrossing z u := ENNReal.ofReal_toReal hfin
  have hex (n : ℕ) : ∃ s : ℝ, t₀ ≤ s ∧ s < t₀ + 1 / ((n : ℝ) + 1) ∧ u < z s := by
    have hlt : firstUpCrossing z u < ENNReal.ofReal (t₀ + 1 / ((n : ℝ) + 1)) := hof ▸
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
    obtain ⟨s, hs, hzs⟩ := (firstUpCrossing_lt_ofReal_iff z u (by positivity)).mp hlt
    exact ⟨s, by_contra fun hlt' ↦ not_lt_of_ge (le_of_lt_firstUpCrossing hs.1 (hof ▸
      (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans_lt (not_le.mp hlt'))).mpr (not_le.mp hlt'))) hzs,
      hs.2, hzs⟩
  choose s hs_ge hs_lt hzs using hex
  exact ge_of_tendsto ((continuousWithinAt_Ici_cadlag hz ht₀).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      hs_ge (fun n ↦ (hs_lt n).le), Eventually.of_forall hs_ge⟩))
    (Eventually.of_forall fun n ↦ (hzs n).le)

/-- Right-continuity at a finite first down-crossing time yields `z τ.toReal ≤ a`. -/
theorem eval_firstDownCrossing_le_of_isCadlag {z : ℝ → ℝ} (hz : IsCadlag (fun s : ℝ≥0 ↦ z s))
    {a : ℝ} (hfin : firstDownCrossing z a ≠ ⊤) : z (firstDownCrossing z a).toReal ≤ a := by
  rw [firstDownCrossing_apply] at hfin ⊢
  linarith [le_eval_firstUpCrossing_of_isCadlag (hz.continuous_comp continuous_neg) (u := -a) hfin]

/-- For càdlàg `z` and `a < u`, finite `firstUpCrossing z u` and `firstDownCrossing z a` differ. -/
theorem firstUpCrossing_ne_firstDownCrossing_of_lt {z : ℝ → ℝ}
    (hz : IsCadlag (fun s : ℝ≥0 ↦ z s)) {a u : ℝ} (hau : a < u)
    (hfin : firstUpCrossing z u ≠ ⊤) : firstUpCrossing z u ≠ firstDownCrossing z a := fun heq ↦ by
  have h2 := eval_firstDownCrossing_le_of_isCadlag hz (heq ▸ hfin); rw [← heq] at h2
  linarith [le_eval_firstUpCrossing_of_isCadlag hz hfin]

end FirstDownCrossing

/-! ### Section 2: Natural Filtration, Right Stopping Times, and Strong Markov Property -/

section StrongMarkov

private abbrev expNegReal (r : ℝ) (t : ℝ≥0∞) : ℝ :=
  ((ENNReal.expNeg (ENNReal.ofReal r * t) : ℝ≥0) : ℝ)

private lemma expNegReal_anti {r : ℝ} {a b : ℝ≥0∞} (h : a ≤ b) :
    expNegReal r b ≤ expNegReal r a :=
  NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (mul_le_mul_right h _))

private lemma norm_indicator_expNegReal_le_one {α : Type*} (A : Set α) (r : ℝ) (τ : α → ℝ≥0∞)
    (x : α) : ‖A.indicator (fun y ↦ expNegReal r (τ y)) x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) x)]
  exact indicator_le' (fun _ _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
    (fun _ _ ↦ zero_le_one) x

private lemma measurableSet_lt_of {α : Type*} {m : MeasurableSpace α} {f g : α → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : MeasurableSet[m] {x | f x < g x} :=
  let _ : MeasurableSpace α := m; measurableSet_lt hf hg

/-- Natural `σ`-algebra generated by the process `L` on the time interval `[0, t]`. -/
@[instance_reducible] def levyFiltration {Ω : Type*} (L : ℝ → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ L s.val ω) inferInstance

lemma levyFiltration_def {Ω : Type*} (L : ℝ → Ω → ℝ) (t : ℝ) : levyFiltration L t =
    MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ L s.val ω) inferInstance := rfl

/-- Monotonicity of `levyFiltration L` in time. -/
theorem levyFiltration_mono {Ω : Type*} (L : ℝ → Ω → ℝ) {s t : ℝ} (hst : s ≤ t) :
    levyFiltration L s ≤ levyFiltration L t := by
  rw [levyFiltration_def, levyFiltration_def,
    show (fun ω (r : Icc (0 : ℝ) s) ↦ L r.val ω) =
      (fun (f : Icc (0 : ℝ) t →
          ℝ) (r : Icc (0 : ℝ) s) ↦ f ⟨r.val, r.property.1, r.property.2.trans hst⟩) ∘
        (fun ω (r : Icc (0 : ℝ) t) ↦ L r.val ω) from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le

/-- Coordinate evaluation `L s` is `levyFiltration L t`-measurable for every `s ∈ [0, t]`. -/
theorem measurable_eval_levyFiltration {Ω : Type*} (L : ℝ → Ω → ℝ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) t) : Measurable[levyFiltration L t] (L s) :=
  (measurable_pi_apply (⟨s, hs⟩ : Icc (0 : ℝ) t)).comp
    (comap_measurable (fun ω (r : Icc (0 : ℝ) t) ↦ L r.val ω))

/-- A random time `τ` is a **right stopping time** for `L` if `{τ < t} ∈ levyFiltration L t`. -/
def IsRightStoppingTime {Ω : Type*} (L : ℝ → Ω → ℝ) (τ : Ω → ℝ≥0∞) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurableSet[levyFiltration L t] {ω | τ ω < ENNReal.ofReal t}

@[simp, grind =] theorem isRightStoppingTime_iff {Ω : Type*} (L : ℝ → Ω → ℝ) (τ : Ω → ℝ≥0∞) :
    IsRightStoppingTime L τ ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurableSet[levyFiltration L t] {ω | τ ω < ENNReal.ofReal t} := Iff.rfl

/-- The minimum of two right stopping times is a right stopping time. -/
theorem isRightStoppingTime_min {Ω : Type*} {L : ℝ → Ω → ℝ} {τ₁ τ₂ : Ω → ℝ≥0∞}
    (h₁ : IsRightStoppingTime L τ₁) (h₂ : IsRightStoppingTime L τ₂) :
    IsRightStoppingTime L (fun ω ↦ min (τ₁ ω) (τ₂ ω)) := fun t ht ↦ by
  rw [show {ω | min (τ₁ ω) (τ₂ ω) < ENNReal.ofReal t} =
      {ω | τ₁ ω < ENNReal.ofReal t} ∪ {ω | τ₂ ω < ENNReal.ofReal t} by ext ω; simp [min_lt_iff]]
  exact (h₁ ht).union (h₂ ht)

/-- An event `A` is **pre-`τ` measurable** if `A ∩ {τ < t} ∈ levyFiltration L t` for all `t ≥ 0`. -/
def IsPreStoppingEvent {Ω : Type*} (L : ℝ → Ω → ℝ) (τ : Ω → ℝ≥0∞) (A : Set Ω) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurableSet[levyFiltration L t] (A ∩ {ω | τ ω < ENNReal.ofReal t})

@[simp, grind =] theorem isPreStoppingEvent_iff {Ω : Type*} (L : ℝ → Ω → ℝ) (τ : Ω → ℝ≥0∞)
    (A : Set Ω) : IsPreStoppingEvent L τ A ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurableSet[levyFiltration L t] (A ∩ {ω | τ ω < ENNReal.ofReal t}) :=
  Iff.rfl

/-- `Set.univ` is a pre-`τ` event for every right stopping time `τ`. -/
theorem IsRightStoppingTime.isPreStoppingEvent_univ {Ω : Type*} {L : ℝ → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    (hτ : IsRightStoppingTime L τ) : IsPreStoppingEvent L τ univ := fun _ ht ↦ by simpa using hτ ht

/-- For any two right stopping times `τ₁` and `τ₂`, `{ω | τ₁ ω < τ₂ ω}` is a pre-`τ₁` event. -/
theorem IsRightStoppingTime.isPreStoppingEvent_lt {Ω : Type*} {L : ℝ → Ω → ℝ} {τ₁ τ₂ : Ω → ℝ≥0∞}
    (h₁ : IsRightStoppingTime L τ₁) (h₂ : IsRightStoppingTime L τ₂) :
    IsPreStoppingEvent L τ₁ {ω | τ₁ ω < τ₂ ω} := fun t ht ↦ by
  rw [show {ω | τ₁ ω < τ₂ ω} ∩ {ω | τ₁ ω < ENNReal.ofReal t} =
      ⋃ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < t},
        ({ω | τ₁ ω < ENNReal.ofReal (q.val : ℝ)} ∩ {ω | τ₂ ω < ENNReal.ofReal (q.val : ℝ)}ᶜ) by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_lt]
    refine ⟨fun ⟨h12, h1t⟩ ↦ ?_, fun ⟨q, h1q, hq2⟩ ↦ ⟨h1q.trans_le hq2,
      h1q.trans ((ENNReal.ofReal_lt_ofReal_iff
          (q.property.1.trans_lt q.property.2)).mpr q.property.2)⟩⟩
    have hm : min (τ₂ ω) (ENNReal.ofReal t) < ⊤ := (min_le_right _ _).trans_lt ENNReal.ofReal_lt_top
    have h1 : τ₁ ω < min (τ₂ ω) (ENNReal.ofReal t) := lt_min h12 h1t
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn ((ENNReal.toReal_lt_toReal (h1.trans hm).ne hm.ne).mpr h1)
    have hq0 : 0 ≤ (q : ℝ) := ENNReal.toReal_nonneg.trans hq1.le
    refine ⟨⟨q, hq0, hq2.trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (min_le_right _ _)).trans_eq (ENNReal.toReal_ofReal ht))⟩,
      ENNReal.ofReal_toReal (h1.trans hm).ne ▸
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hq1)).mpr hq1,
      ((ENNReal.ofReal_toReal hm.ne ▸ (ENNReal.ofReal_lt_ofReal_iff (hq0.trans_lt hq2)).mpr hq2 :
        ENNReal.ofReal (q : ℝ) < min (τ₂ ω) (ENNReal.ofReal t)).trans_le (min_le_left _ _)).le⟩]
  exact MeasurableSet.iUnion fun q ↦ (levyFiltration_mono L q.property.2.le _
      (h₁ q.property.1)).inter
    (levyFiltration_mono L q.property.2.le _ (h₂ q.property.1)).compl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ}

/-- For a Lévy process `L`, `levyFiltration L t` is contained in the ambient `σ`-algebra. -/
theorem IsLevyProcess.levyFiltration_le (h : IsLevyProcess P L) (t : ℝ) :
    levyFiltration L t ≤ ‹MeasurableSpace Ω› :=
  (Measurable.of_eval fun s : Icc (0 : ℝ) t ↦ h.measurable_eval s.property.1).comap_le

omit [MeasurableSpace Ω] in
private lemma set_ne_top_eq_iUnion {τ : Ω → ℝ≥0∞} (A : Set Ω) :
    A ∩ {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, (A ∩ {ω | τ ω < ENNReal.ofReal ((n : ℝ) + 1)}) := by
  ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨hA, hfin⟩ ↦ let ⟨n, hn⟩ := exists_nat_gt (τ ω).toReal
      ⟨n, hA, ENNReal.ofReal_toReal hfin ▸
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)⟩,
    fun ⟨_, hA, hlt⟩ ↦ ⟨hA, (hlt.trans ENNReal.ofReal_lt_top).ne⟩⟩

/-- Every right stopping time of a càdlàg Lévy process is measurable. -/
theorem IsRightStoppingTime.measurable (hL : IsLevyProcess P L) {τ : Ω → ℝ≥0∞}
    (hτ : IsRightStoppingTime L τ) : Measurable τ :=
  measurable_of_Iio fun c ↦ by
    change MeasurableSet {ω | τ ω < c}
    rcases eq_or_ne c 0 with rfl | _; · simp
    rcases eq_or_ne c ⊤ with rfl | hctop
    · have heq := set_ne_top_eq_iUnion (τ := τ) univ
      simp only [univ_inter, ← lt_top_iff_ne_top] at heq
      exact heq ▸ MeasurableSet.iUnion fun _ ↦ hL.levyFiltration_le _ _ (hτ (by positivity))
    · rw [← ENNReal.ofReal_toReal hctop]
      exact hL.levyFiltration_le c.toReal _ (hτ ENNReal.toReal_nonneg)

private lemma exists_nnrat_gt_of_isCadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {s b u : ℝ} (hs : 0 ≤ s) (hsb : s < b)
    (hfs : u < f s) : ∃ q : ℚ≥0, s ≤ (q : ℝ) ∧ (q : ℝ) < b ∧ u < f (q : ℝ) := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp (continuousWithinAt_Ici_cadlag hf hs)
    (f s - u) (sub_pos.mpr hfs)
  obtain ⟨r, hsr, hrlt⟩ := exists_rat_btwn (lt_min hsb (lt_add_of_pos_right s hδ))
  let q : ℚ≥0 := ⟨r, by exact_mod_cast hs.trans hsr.le⟩
  have hqr : (q : ℝ) = (r : ℝ) := by simp [q]
  have hd := hc (show s ≤ (q : ℝ) by linarith) (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ (q : ℝ) - s)]
    linarith [hqr, lt_of_lt_of_le hrlt (min_le_right _ _)])
  rw [Real.dist_eq] at hd
  exact ⟨q, by linarith, lt_of_lt_of_le (hqr.symm ▸ hrlt) (min_le_left _ _),
    by linarith [(abs_lt.mp hd).1]⟩

/-- First strict up-crossing time of `z + L` is a right stopping time. -/
theorem IsLevyProcess.isRightStoppingTime_firstUpCrossing (h : IsLevyProcess P L) (z u : ℝ) :
    IsRightStoppingTime L (fun ω ↦ firstUpCrossing (fun s ↦ z + L s ω) u) := fun t ht ↦ by
  rw [show {ω | firstUpCrossing (fun s ↦ z + L s ω) u < ENNReal.ofReal t} =
      ⋃ q : {q : ℚ≥0 // (q : ℝ) < t}, {ω | u < z + L (q.val : ℝ) ω} by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, firstUpCrossing_lt_ofReal_iff _ _ ht]
    refine ⟨fun ⟨s, hs, hLs⟩ ↦ ?_, fun ⟨q, hLq⟩ ↦ ⟨(q.val : ℝ), ⟨NNRat.cast_nonneg q.val,
        q.property⟩, hLq⟩⟩
    obtain ⟨q, _, hqt, hLq⟩ := exists_nnrat_gt_of_isCadlag (f := fun r ↦ z + L r ω)
      ((IsCadlag.const (c := z)).add (h.isCadlag ω)) hs.1 hs.2 hLs; exact ⟨⟨q, hqt⟩, hLq⟩]
  exact MeasurableSet.iUnion fun q ↦ measurableSet_lt_of measurable_const
    (measurable_const.add
        (measurable_eval_levyFiltration L ⟨NNRat.cast_nonneg q.val, q.property.le⟩))

/-- First strict down-crossing time of `z + L` is a right stopping time. -/
theorem IsLevyProcess.isRightStoppingTime_firstDownCrossing (h : IsLevyProcess P L) (z a : ℝ) :
    IsRightStoppingTime L (fun ω ↦ firstDownCrossing (fun s ↦ z + L s ω) a) := fun t ht ↦ by
  have hfilt : levyFiltration (fun s ω ↦ -L s ω) t ≤ levyFiltration L t := by
    rw [levyFiltration_def, levyFiltration_def, show (fun ω (s : Icc (0 : ℝ) t) ↦ -L s.val ω) =
        (fun f s ↦ -f s) ∘ (fun ω (s : Icc (0 : ℝ) t) ↦ L s.val ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun s ↦ (measurable_pi_apply s).neg).comap_le
  rw [show {ω | firstDownCrossing (fun s ↦ z + L s ω) a < ENNReal.ofReal t} =
      {ω | firstUpCrossing (fun s ↦ -z + (-L s ω)) (-a) < ENNReal.ofReal t} by
    ext ω; simp only [mem_ofPred_eq, firstDownCrossing_apply]
    rw [show (fun s ↦ -(z + L s ω)) = (fun s ↦ -z + (-L s ω)) by ext s; ring]]
  exact hfilt _ ((isLevyProcess_neg h).isRightStoppingTime_firstUpCrossing (-z) (-a) ht)

/-- Rational-skeleton first up-crossing time of Skorokhod reflection at `0` starting from `z`. -/
def reflectedUpCrossingQ (z u : ℝ) (g : ℚ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ (q : ℚ≥0) (_ : u < z + g q ∨ ∃ p : ℚ≥0, p ≤ q ∧ u < g q - g p), ENNReal.ofReal (q : ℝ)

lemma reflectedUpCrossingQ_def (z u : ℝ) (g : ℚ≥0 → ℝ) :
    reflectedUpCrossingQ z u g = ⨅ (q : ℚ≥0)
      (_ : u < z + g q ∨ ∃ p : ℚ≥0, p ≤ q ∧ u < g q - g p), ENNReal.ofReal (q : ℝ) := rfl

private lemma reflectedUpCrossingQ_lt_set (z u : ℝ) (c : ℝ≥0∞) :
    {g : ℚ≥0 → ℝ | reflectedUpCrossingQ z u g < c} =
      ⋃ q : {q : ℚ≥0 // ENNReal.ofReal (q : ℝ) < c}, ({g : ℚ≥0 → ℝ | u < z + g q.val} ∪
        ⋃ p : {p : ℚ≥0 // p ≤ q.val}, {g : ℚ≥0 → ℝ | u < g q.val - g p.val}) := by
  ext g; simp only [mem_ofPred_eq, reflectedUpCrossingQ_def, iInf_lt_iff, mem_iUnion, mem_union,
    exists_prop]
  exact ⟨fun ⟨q, hc, hqc⟩ ↦ ⟨⟨q, hqc⟩, hc.imp id fun ⟨p, hpq, hp⟩ ↦ ⟨⟨p, hpq⟩, hp⟩⟩,
    fun ⟨q, hq⟩ ↦ hq.elim (fun h1 ↦ ⟨q.val, Or.inl h1, q.property⟩)
      (fun ⟨p, hp⟩ ↦ ⟨q.val, Or.inr ⟨p.val, p.property, hp⟩, q.property⟩)⟩

/-- `reflectedUpCrossingQ z u` is measurable on `ℚ≥0 → ℝ`. -/
theorem measurable_reflectedUpCrossingQ (z u : ℝ) : Measurable (reflectedUpCrossingQ z u) :=
  measurable_of_Iio fun c ↦ by
    change MeasurableSet {g : ℚ≥0 → ℝ | reflectedUpCrossingQ z u g < c}
    rw [reflectedUpCrossingQ_lt_set]
    exact MeasurableSet.iUnion fun q ↦
      (measurableSet_lt measurable_const (measurable_const.add (measurable_pi_apply q.val))).union
        (MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const
          ((measurable_pi_apply q.val).sub (measurable_pi_apply p.val)))

private lemma sInf_Icc_eq_sInf_nnrat {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    (q : ℚ≥0) :
    sInf (f '' Icc 0 (q : ℝ)) = sInf ((fun p : {p : ℚ≥0 // p ≤ q} ↦ f (p.val : ℝ)) '' univ) := by
  have hbdd := (isCadlag_bdd_Icc' hf (NNRat.cast_nonneg q)).2
  have hsub : (fun p : {p : ℚ≥0 // p ≤ q} ↦ f (p.val : ℝ)) '' univ ⊆ f '' Icc 0 (q : ℝ) := by
    rintro _ ⟨p, -, rfl⟩; exact ⟨(p.val : ℝ), ⟨NNRat.cast_nonneg p.val, NNRat.cast_le.mpr
        p.property⟩, rfl⟩
  refine le_antisymm (csInf_le_csInf hbdd ⟨f (q : ℝ), ⟨⟨q, le_rfl⟩, trivial, rfl⟩⟩ hsub)
    (le_csInf ((nonempty_Icc.mpr (NNRat.cast_nonneg q)).image f) fun _ ⟨s, ⟨hs0, hsq⟩, h⟩ ↦ h ▸ ?_)
  rcases eq_or_lt_of_le hsq with rfl | hlt
  · exact csInf_le (hbdd.mono hsub) ⟨⟨q, le_rfl⟩, trivial, rfl⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨p, _, hpq, hfp⟩ := exists_nnrat_gt_of_isCadlag (f := fun r ↦ -f r)
      (hf.continuous_comp continuous_neg) hs0 hlt (neg_lt_neg hgt)
    linarith [csInf_le (hbdd.mono hsub) ⟨⟨p, NNRat.cast_le (K := ℝ).mp hpq.le⟩, trivial, rfl⟩]

private lemma skorokhodReflect_gt_iff_nnrat {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (z u : ℝ) (q : ℚ≥0) :
    u < skorokhodReflect z f (q : ℝ) ↔
      u < z + f (q : ℝ) ∨ ∃ p : ℚ≥0, p ≤ q ∧ u < f (q : ℝ) - f (p : ℝ) := by
  let S : Set ℝ := (fun p : {p : ℚ≥0 // p ≤ q} ↦ f (p.val : ℝ)) '' univ
  rw [skorokhodReflect_apply, skorokhodRegulator_apply,
    show z + f (q : ℝ) + max 0 (-(sInf (f '' Icc 0 (q : ℝ)) + z)) =
      max (z + f (q : ℝ)) (f (q : ℝ) - sInf (f '' Icc 0 (q : ℝ))) by
      rcases le_total 0 (-(sInf (f '' Icc 0 (q : ℝ)) + z)) with h | h <;>
        [rw [max_eq_right h, max_eq_right (by linarith)];
         rw [max_eq_left h, max_eq_left (by linarith)]] <;> ring,
    lt_max_iff, sInf_Icc_eq_sInf_nnrat hf q]
  refine ⟨fun h ↦ h.imp id fun h2 ↦ ?_, fun h ↦ h.imp id fun ⟨p, hpq, hp⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨p, _, rfl⟩, hp⟩ := exists_lt_of_csInf_lt
      (⟨f (q : ℝ), ⟨q, le_rfl⟩, mem_univ _, rfl⟩ : S.Nonempty)
      (by linarith : sInf S < f (q : ℝ) - u)
    exact ⟨p.val, p.property, by linarith⟩
  · have hbdd : BddBelow S := (isCadlag_bdd_Icc' hf (NNRat.cast_nonneg q)).2.mono fun _ ⟨r, _, h⟩ ↦
      h ▸ ⟨(r.val : ℝ), ⟨NNRat.cast_nonneg r.val, NNRat.cast_le.mpr r.property⟩, rfl⟩
    linarith [csInf_le hbdd (⟨⟨p, hpq⟩, mem_univ _, rfl⟩ : f (p : ℝ) ∈ S)]

/-- For every càdlàg path `f`, `reflectedUpCrossingQ z u (fun q ↦ f q)` equals
`firstUpCrossing (skorokhodReflect z f) u`. -/
theorem reflectedUpCrossingQ_eq_firstUpCrossing_skorokhodReflect {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (z u : ℝ) :
    reflectedUpCrossingQ z u (fun q ↦ f (q : ℝ)) = firstUpCrossing (skorokhodReflect z f) u := by
  refine le_antisymm (le_sInf fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_) (le_iInf₂ fun q hcond ↦ ?_)
  · simp only [mem_ofPred_eq] at ht; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨q, _, hqlt, hq_gt⟩ := exists_nnrat_gt_of_isCadlag (isCadlag_skorokhodReflect z hf)
      (NNReal.coe_nonneg t) (lt_add_of_pos_right (t : ℝ) (NNReal.coe_pos.mpr hε)) ht
    refine (iInf₂_le q ((skorokhodReflect_gt_iff_nnrat hf z u q).mp hq_gt)).trans ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg q), ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact hqlt.le
  · rw [ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg q), firstUpCrossing_apply]
    exact sInf_le ⟨⟨(q : ℝ), NNRat.cast_nonneg q⟩,
      (skorokhodReflect_gt_iff_nnrat hf z u q).mpr hcond, rfl⟩

/-- First strict up-crossing time of `skorokhodReflect z (L · ω)` is a right stopping time. -/
theorem IsLevyProcess.isRightStoppingTime_firstUpCrossing_skorokhodReflect
    (h : IsLevyProcess P L) (z u : ℝ) :
    IsRightStoppingTime L (fun ω ↦ firstUpCrossing (skorokhodReflect z (L · ω)) u) := fun t _ ↦ by
  rw [show {ω | firstUpCrossing (skorokhodReflect z (L · ω)) u < ENNReal.ofReal t} =
      (fun ω (q : ℚ≥0) ↦ L (q : ℝ) ω) ⁻¹' {g | reflectedUpCrossingQ z u g < ENNReal.ofReal t} by
    ext ω; simp [reflectedUpCrossingQ_eq_firstUpCrossing_skorokhodReflect
      (f := fun s ↦ L s ω) (h.isCadlag ω)], reflectedUpCrossingQ_lt_set, preimage_iUnion]
  refine MeasurableSet.iUnion fun q ↦ ?_
  have hqt : (q.val : ℝ) ≤ t := by_contra fun hlt ↦
    not_lt_of_ge (ENNReal.ofReal_le_ofReal (not_le.mp hlt).le) q.property
  have hev (r : ℚ≥0) (hr : (r : ℝ) ≤ t) :=
    measurable_eval_levyFiltration L ⟨NNRat.cast_nonneg r, hr⟩
  rw [preimage_union, preimage_iUnion]
  exact (measurableSet_lt_of measurable_const (measurable_const.add (hev q.val hqt))).union
    (MeasurableSet.iUnion fun p ↦ measurableSet_lt_of measurable_const
      ((hev q.val hqt).sub (hev p.val ((NNRat.cast_le.mpr p.property).trans hqt))))

/-- The first strict up-crossing time of `skorokhodReflect z (L · ω)` is measurable. -/
theorem IsLevyProcess.measurable_firstUpCrossing_skorokhodReflect (h : IsLevyProcess P L)
    (z u : ℝ) : Measurable (fun ω ↦ firstUpCrossing (skorokhodReflect z (L · ω)) u) :=
  (h.isRightStoppingTime_firstUpCrossing_skorokhodReflect z u).measurable h

private lemma fin_sum_sub_interval {m : ℕ} (a : Fin (m + 1) → ℝ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ i.val ≤ r.val ∧ r.val < j.val),
        (a r.succ - a r.castSucc) = a j - a i := by
  suffices h : ∀ d (hd : i.val + d ≤ m),
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ i.val ≤ r.val ∧ r.val < i.val + d),
          (a r.succ - a r.castSucc) = a ⟨i.val + d, Nat.lt_succ_of_le hd⟩ - a i by
    simpa only [Nat.add_sub_of_le hij] using h (j.val - i.val) (by omega)
  intro d; induction d with
  | zero => intro _; rw [show Finset.univ.filter (fun r : Fin m ↦
      i.val ≤ r.val ∧ r.val < i.val + 0) = ∅ by ext r; simp]; simp
  | succ d ih =>
    intro hd; let r₀ : Fin m := ⟨i.val + d, by omega⟩
    rw [show Finset.univ.filter (fun r : Fin m ↦ i.val ≤ r.val ∧ r.val < i.val + (d + 1)) =
        insert r₀ (Finset.univ.filter (fun r : Fin m ↦ i.val ≤ r.val ∧ r.val < i.val + d)) by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, r₀]; omega,
      Finset.sum_insert (by simp [r₀]), ih (by omega),
      show r₀.succ = ⟨i.val + (d + 1), Nat.lt_succ_of_le hd⟩ by ext; simp [r₀]; omega,
      show r₀.castSucc = ⟨i.val + d, by omega⟩ by ext; simp [r₀]]; ring

private lemma orderEmb_zero_of_zero_mem (S : Finset ℝ≥0) (h0 : (0 : ℝ≥0) ∈ S) :
    ∃ (m : ℕ) (u : Fin (m + 1) ↪o ℝ≥0), Set.range u = (S : Set ℝ≥0) ∧ u 0 = 0 := by
  have hm : S.card = (S.card - 1) + 1 := by have := Finset.one_le_card.mpr ⟨0, h0⟩; omega
  let u : Fin ((S.card - 1) + 1) ↪o ℝ≥0 := S.orderEmbOfFin hm
  obtain ⟨k, hk⟩ : (0 : ℝ≥0) ∈ Set.range u := (Finset.range_orderEmbOfFin S hm) ▸ h0
  exact ⟨S.card - 1, u, Finset.range_orderEmbOfFin S hm,
    le_antisymm (hk ▸ u.monotone (Fin.zero_le k)) bot_le⟩

private lemma sum_subtype_filter_eq {m : ℕ} {B : Finset (Fin m)} {p q : Fin m → Prop}
    [DecidablePred p] [DecidablePred q] (f : Fin m → ℝ)
    (h1 : ∀ r : B, p r.val → q r.val) (h2 : ∀ r : Fin m, q r → r ∈ B ∧ p r) :
    ∑ r : B with p r.val, f r.val = ∑ r ∈ Finset.univ.filter q, f r :=
  Finset.sum_nbij (fun r ↦ r.val)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 r (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun r hr ↦ have ⟨hB, hp⟩ := h2 r (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      ⟨⟨r, hB⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩), rfl⟩)
    (fun _ _ ↦ rfl)

/-- Independence of past coordinates `[0, t]` and future increments `(L (t + s) - L t)_{s ≥ 0}`. -/
theorem IsLevyProcess.indepFun_past_future (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) :
    IndepFun (fun ω (s : Icc (0 : ℝ) t) ↦ L s.val ω) (fun ω (s : ℝ≥0) ↦ L (t + s) ω - L t ω) P := by
  have hP := h.isProbabilityMeasure
  refine IndepFun.process_indepFun_process (fun s ↦ h.measurable_eval s.property.1)
    (fun s ↦ (h.measurable_eval (add_nonneg ht s.val_nonneg)).sub (h.measurable_eval ht))
    fun I J ↦ ?_
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  let S : Finset ℝ≥0 := insert 0 (insert t₀
    ((I.image fun s : Icc (0 : ℝ) t ↦ (⟨s.val, s.property.1⟩ : ℝ≥0)) ∪
        (J.image fun s : ℝ≥0 ↦ t₀ + s)))
  obtain ⟨m, u, hu_range, hu0⟩ := orderEmb_zero_of_zero_mem S (Finset.mem_insert_self _ _)
  obtain ⟨k₀, hk₀⟩ : t₀ ∈ Set.range u := by rw [hu_range]; simp [S]
  choose kI hkI_eq hkI_le using fun i : I ↦ show ∃ k, u k = ⟨i.val.val, i.val.property.1⟩ ∧
      k ≤ k₀ by
    obtain ⟨k, hk⟩ : (⟨i.val.val, i.val.property.1⟩ : ℝ≥0) ∈ Set.range u := hu_range ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩)))
    exact ⟨k, hk, u.le_iff_le.mp (by rw [hk, hk₀]; exact i.val.property.2)⟩
  choose kJ hkJ_eq hkJ_le using fun j : J ↦ show ∃ k, u k = t₀ + j.val ∧ k₀ ≤ k by
    obtain ⟨k, hk⟩ : t₀ + j.val ∈ Set.range u := hu_range ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩)))
    exact ⟨k, hk, u.le_iff_le.mp (by rw [hk, hk₀]; exact le_self_add)⟩
  let B₁ : Finset (Fin m) := Finset.univ.filter fun r ↦ r.val < k₀.val
  let B₂ : Finset (Fin m) := Finset.univ.filter fun r ↦ k₀.val ≤ r.val
  have hind := (h.hasIndepIncrements m u u.monotone).indepFun_finset B₁ B₂
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1)
    fun r ↦ (h.measurable_eval (u r.succ).val_nonneg).sub
      (h.measurable_eval (u r.castSucc).val_nonneg)
  convert hind.comp
    (Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _ :
      Measurable fun (v : B₁ → ℝ) (i : I) ↦ ∑ r : B₁ with r.val.val < (kI i).val, v r)
    (Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _ :
      Measurable fun (v : B₂ → ℝ) (j : J) ↦ ∑ r : B₂ with r.val.val < (kJ j).val, v r) using 1 <;>
    ext ω x <;> simp only [Function.comp_apply]
  · rw [sum_subtype_filter_eq (q :=
      fun r : Fin m ↦ (0 : Fin (m + 1)).val ≤ r.val ∧ r.val < (kI x).val)
        (fun r ↦ L (u r.succ : ℝ) ω - L (u r.castSucc : ℝ) ω) (fun _ hr ↦ ⟨Nat.zero_le _, hr⟩)
        (fun _ hr ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.trans_le (hkI_le x)⟩, hr.2⟩),
      fin_sum_sub_interval (fun k ↦ L (u k : ℝ) ω) (Fin.zero_le _), hu0, hkI_eq x]
    simp [h.zero_apply ω]; rfl
  · rw [sum_subtype_filter_eq (q := fun r : Fin m ↦ k₀.val ≤ r.val ∧ r.val < (kJ x).val)
        (fun r ↦ L (u r.succ : ℝ) ω - L (u r.castSucc : ℝ) ω)
        (fun r hr ↦ ⟨(Finset.mem_filter.mp r.property).2, hr⟩)
        (fun _ hr ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩, hr.2⟩),
      fin_sum_sub_interval (fun k ↦ L (u k : ℝ) ω) (hkJ_le x), hk₀, hkJ_eq x]; rfl

/-- Stationarity of finite-dimensional distributions of post-`t` increments of a Lévy process. -/
theorem IsLevyProcess.identDistrib_future_fin (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t)
    (J : Finset ℝ≥0) :
    IdentDistrib (fun ω (j : J) ↦ L (t + j.val) ω - L t ω) (fun ω (j : J) ↦ L j.val ω) P P := by
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  obtain ⟨m, u, hu_range, hu0⟩ :=
    orderEmb_zero_of_zero_mem (insert 0 J) (Finset.mem_insert_self _ _)
  choose kJ hkJ using fun j : J ↦ show ∃ k, u k = j.val by
    rw [← Set.mem_range, hu_range]; exact Finset.mem_insert_of_mem j.property
  have hlaw (c : ℝ) (hc : 0 ≤ c) (r : Fin m) :
      HasLaw (fun ω ↦ L (c + (u r.succ : ℝ)) ω - L (c + (u r.castSucc : ℝ)) ω)
        (P.map (L ((u r.succ : ℝ) - (u r.castSucc : ℝ)))) P := by
    have hid := h.identDistrib_sub (add_nonneg hc (u r.castSucc).val_nonneg)
      (add_le_add_right (NNReal.coe_le_coe.mpr (u.monotone (Fin.castSucc_le_succ r))) c)
    rw [add_sub_add_left_eq_sub] at hid; exact ⟨hid.aemeasurable_fst, hid.map_eq⟩
  convert (((h.hasIndepIncrements m (fun k ↦ t₀ + u k)
      (fun _ _ hab ↦ add_le_add_right (u.monotone hab) t₀)).hasLaw_pi (hlaw t ht)).identDistrib
    ((h.hasIndepIncrements m u u.monotone).hasLaw_pi fun r ↦ by
      simpa using hlaw 0 le_rfl r)).comp
    (Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _ :
      Measurable fun (v : Fin m → ℝ) (j : J) ↦ ∑ r ∈ Finset.univ.filter
        (fun r : Fin m ↦ (0 : Fin (m + 1)).val ≤ r.val ∧ r.val < (kJ j).val), v r) using 1 <;>
    ext ω j <;> simp only [Function.comp_apply]
  · rw [fin_sum_sub_interval (fun k ↦ L (t + (u k : ℝ)) ω) (Fin.zero_le _), hu0, hkJ j]; simp
  · rw [fin_sum_sub_interval (fun k ↦ L (u k : ℝ) ω) (Fin.zero_le _), hu0, hkJ j]
    simp [h.zero_apply ω]

/-- Post-`τ` rational-time shifted increment path `q ↦ L (τ.toReal + q) - L τ.toReal`. -/
def postShiftQ {Ω : Type*} (L : ℝ → Ω → ℝ) (τ : Ω → ℝ≥0∞) (ω : Ω) (q : ℚ≥0) : ℝ :=
  L ((τ ω).toReal + (q : ℝ)) ω - L ((τ ω).toReal) ω

lemma postShiftQ_def {Ω : Type*} (L : ℝ → Ω → ℝ) (τ : Ω → ℝ≥0∞) (ω : Ω) (q : ℚ≥0) :
    postShiftQ L τ ω q = L ((τ ω).toReal + (q : ℝ)) ω - L ((τ ω).toReal) ω := rfl

private lemma measurable_eval_nonneg (h : IsLevyProcess P L) {s : Ω → ℝ} (hs : Measurable s)
    (hnn : ∀ ω, 0 ≤ s ω) : Measurable (fun ω ↦ L (s ω) ω) :=
  (show (fun ω ↦ L (s ω) ω) = (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) ∘ (fun ω ↦ (ω, s ω)) by
    ext ω; simp [max_eq_left (hnn ω)]) ▸ h.measurable_uncurry.comp (measurable_id.prodMk hs)

/-- Measurability of `postShiftQ L τ : Ω → (ℚ≥0 → ℝ)` for a measurable stopping time `τ`. -/
theorem IsLevyProcess.measurable_postShiftQ (h : IsLevyProcess P L) {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) : Measurable (postShiftQ L τ) :=
  Measurable.of_eval fun q ↦ (measurable_eval_nonneg h (hτ.ennreal_toReal.add_const _) fun _ ↦
    add_nonneg ENNReal.toReal_nonneg (NNRat.cast_nonneg q)).sub
    (measurable_eval_nonneg h hτ.ennreal_toReal fun _ ↦ ENNReal.toReal_nonneg)

/-- **Finite-dimensional Strong Markov Property** at any right stopping time `τ`. -/
theorem IsLevyProcess.strongMarkov_integral_mul_bcf (h : IsLevyProcess P L) {τ : Ω → ℝ≥0∞}
    (hτ : IsRightStoppingTime L τ) {F : Ω → ℝ} {M : ℝ}
    (hF_meas : Measurable F) (hF_bd : ∀ ω, ‖F ω‖ ≤ M)
    (hF_ad : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then F ω else 0))
    (J : Finset ℝ≥0) (g : (J → ℝ) →ᵇ ℝ) :
    ∫ ω in {ω | τ ω ≠ ⊤}, F ω * g (fun j : J ↦ L ((τ ω).toReal + j.val) ω - L (τ ω).toReal ω) ∂P =
      (∫ ω in {ω | τ ω ≠ ⊤}, F ω ∂P) * ∫ ω, g (fun j : J ↦ L j.val ω) ∂P := by
  have hP := h.isProbabilityMeasure; have hτ_meas := hτ.measurable h
  let g_of (t : ℝ) (ω : Ω) : ℝ := g (fun j : J ↦ L (t + j.val) ω - L t ω)
  let tn (n : ℕ) (ω : Ω) : ℝ := ((⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n
  have htn_meas (n : ℕ) : Measurable (tn n) := ((measurable_from_top.comp
    ((measurable_const.mul hτ_meas.ennreal_toReal).nat_floor)).add_const _).div_const _
  let Φ (n : ℕ) (ω : Ω) : ℝ := F ω * g_of (tn n ω) ω
  have hΦ_meas (n : ℕ) : Measurable (Φ n) := hF_meas.mul (g.continuous.measurable.comp
    (Measurable.of_eval fun j ↦ (measurable_eval_nonneg h ((htn_meas n).add_const _)
        fun _ ↦ add_nonneg (by positivity) j.val.val_nonneg).sub
      (measurable_eval_nonneg h (htn_meas n) fun _ ↦ by positivity)))
  have hΦ_bd (n : ℕ) (ω : Ω) : ‖Φ n ω‖ ≤ M * ‖g‖ := (norm_mul _ _).trans_le (mul_le_mul (hF_bd ω)
    (g.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hF_bd ω)))
  have hΦ_eq (n : ℕ) : ∫ ω in {ω | τ ω ≠ ⊤}, Φ n ω ∂P =
      (∫ ω in {ω | τ ω ≠ ⊤}, F ω ∂P) * ∫ ω, g (fun j : J ↦ L j.val ω) ∂P := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let E (m : ℕ) : Set Ω := {ω | τ ω ≠ ⊤ ∧ ⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ = m}
    have hE_eq (m : ℕ) : E m = {ω | τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n)} \
        {ω | τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n)} := by
      ext ω; simp only [E, mem_ofPred_eq, Set.mem_sdiff, not_lt]
      refine ⟨fun ⟨hfin, hfl⟩ ↦ ?_, fun ⟨h2, h1⟩ ↦ ?_⟩
      · rw [← ENNReal.ofReal_toReal hfin]
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((lt_div_iff₀ h2pos).mpr
            (by rw [mul_comm, ← hfl]; exact Nat.lt_floor_add_one _)),
          ENNReal.ofReal_le_ofReal ((div_le_iff₀ h2pos).mpr
            (by rw [mul_comm, ← hfl]; exact Nat.floor_le (by positivity)))⟩
      · have hfin : τ ω ≠ ⊤ := (h2.trans ENNReal.ofReal_lt_top).ne
        rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          div_le_iff₀ h2pos, mul_comm] at h1
        rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity),
          lt_div_iff₀ h2pos, mul_comm] at h2
        exact ⟨hfin, (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩⟩
    have hE_meas (m : ℕ) : MeasurableSet[levyFiltration L (((m : ℝ) + 1) / (2 : ℝ) ^ n)] (E m) :=
      hE_eq m ▸ (hτ (by positivity)).diff
        (levyFiltration_mono L (by gcongr; linarith) _ (hτ (by positivity)))
    have hE_measΩ (m : ℕ) : MeasurableSet (E m) := h.levyFiltration_le _ _ (hE_meas m)
    have hE_disj : Pairwise (Disjoint on E) :=
      fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hE_union : {ω | τ ω ≠ ⊤} = ⋃ m : ℕ, E m := by ext ω; simp [E]
    have hterm (m : ℕ) : ∫ ω in E m, Φ n ω ∂P =
        (∫ ω in E m, F ω ∂P) * ∫ ω, g (fun j : J ↦ L j.val ω) ∂P := by
      set t_m : ℝ := ((m : ℝ) + 1) / (2 : ℝ) ^ n
      have hU_ad : Measurable[levyFiltration L t_m] ((E m).indicator F) :=
        (show (E m).indicator F =
            (E m).indicator (fun ω ↦ if τ ω < ENNReal.ofReal t_m then F ω else 0) by
          ext ω; by_cases hω : ω ∈ E m
          · have hlt : τ ω < ENNReal.ofReal t_m := (hE_eq m ▸ hω).1; simp [indicator_of_mem hω, hlt]
          · simp [indicator_of_notMem hω]) ▸ (hF_ad (by positivity)).indicator (hE_meas m)
      have hind_UV : IndepFun ((E m).indicator F) (g_of t_m) P := indep_of_indep_of_le_left
        ((h.indepFun_past_future (by positivity : 0 ≤ t_m)).comp measurable_id
          (g.continuous.measurable.comp (Measurable.of_eval fun j : J ↦ measurable_pi_apply j.val)))
        hU_ad.comap_le
      rw [← integral_indicator (hE_measΩ m), integral_congr_ae (ae_of_all _ fun ω ↦ by
          by_cases hω : ω ∈ E m <;> [simp [Φ, g_of, indicator_of_mem hω, tn, hω.2, t_m];
            simp [indicator_of_notMem hω]] :
          (E m).indicator (Φ n) =ᵐ[P] fun ω ↦ (E m).indicator F ω * g_of t_m ω),
        hind_UV.integral_fun_mul_eq_mul_integral
          (hU_ad.mono (h.levyFiltration_le t_m) le_rfl).aestronglyMeasurable
          (g.continuous.measurable.comp (Measurable.of_eval fun j ↦
            (h.measurable_eval (add_nonneg (by positivity) j.val.val_nonneg)).sub
              (h.measurable_eval (by positivity)))).aestronglyMeasurable,
        integral_indicator (hE_measΩ m)]
      exact congrArg _ (((h.identDistrib_future_fin (by positivity : 0 ≤ t_m) J).comp
        g.continuous.measurable).integral_eq)
    rw [hE_union, integral_iUnion hE_measΩ hE_disj (hE_union ▸ (Integrable.of_bound
        (hΦ_meas n).aestronglyMeasurable (M * ‖g‖) (ae_of_all _ (hΦ_bd n))).integrableOn),
      integral_iUnion hE_measΩ hE_disj (hE_union ▸ (Integrable.of_bound
        hF_meas.aestronglyMeasurable M (ae_of_all _ hF_bd)).integrableOn)]
    simp_rw [hterm, tsum_mul_right]
  have hlim : Tendsto (fun n ↦ ∫ ω in {ω | τ ω ≠ ⊤}, Φ n ω ∂P) atTop
      (𝓝 (∫ ω in {ω | τ ω ≠ ⊤}, F ω * g_of (τ ω).toReal ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M * ‖g‖)
      (fun n ↦ (hΦ_meas n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ (hΦ_bd n)) (ae_of_all _ fun ω ↦ ?_)
    have hgt (n : ℕ) : (τ ω).toReal ≤ tn n ω :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)
    have htn_lim : Tendsto (fun n ↦ tn n ω) atTop (𝓝[Ici (τ ω).toReal] (τ ω).toReal) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (τ ω).toReal) hgt (fun n ↦ by
          have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hfl := div_le_div_of_nonneg_right (Nat.floor_le (by positivity :
            0 ≤ (2 : ℝ) ^ n * (τ ω).toReal)) h2.le
          rw [mul_div_cancel_left₀ _ h2.ne'] at hfl; simp only [tn, add_div, one_div]; linarith),
        Eventually.of_forall hgt⟩
    refine tendsto_const_nhds.mul ((g.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun j ↦ ?_))
    exact ((continuousWithinAt_Ici_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω)
        (add_nonneg ENNReal.toReal_nonneg j.val.val_nonneg)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_nhdsWithin_iff.mp htn_lim).1.add_const _,
          (tendsto_nhdsWithin_iff.mp htn_lim).2.mono fun _ h ↦ add_le_add_left h _⟩)).sub
      ((continuousWithinAt_Ici_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω)
        ENNReal.toReal_nonneg).tendsto.comp htn_lim)
  simp_rw [hΦ_eq] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **General Strong Markov Expectation Factorization** on the rational skeleton `ℚ≥0 → ℝ`. -/
theorem IsLevyProcess.strongMarkov_integral_mul (h : IsLevyProcess P L) {τ : Ω → ℝ≥0∞}
    (hτ : IsRightStoppingTime L τ) {F : Ω → ℝ} {M : ℝ}
    (hF_meas : Measurable F) (hF_nn : ∀ ω, 0 ≤ F ω) (hF_bd : ∀ ω, ‖F ω‖ ≤ M)
    (hF_ad : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then F ω else 0))
    {H : (ℚ≥0 → ℝ) → ℝ} (hH_meas : Measurable H) :
    ∫ ω in {ω | τ ω ≠ ⊤}, F ω * H (postShiftQ L τ ω) ∂P =
      (∫ ω in {ω | τ ω ≠ ⊤}, F ω ∂P) * ∫ ω, H (fun q : ℚ≥0 ↦ L (q : ℝ) ω) ∂P := by
  have hP := h.isProbabilityMeasure; have hτ_meas := hτ.measurable h
  have hpost_meas := h.measurable_postShiftQ hτ_meas; let Lq (ω : Ω) (q : ℚ≥0) : ℝ := L (q : ℝ) ω
  have hL_meas : Measurable Lq := Measurable.of_eval fun q ↦ h.measurable_eval (NNRat.cast_nonneg q)
  have hfin_meas : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_meas measurable_const).compl
  let F_int : ℝ := ∫ ω in {ω | τ ω ≠ ⊤}, F ω ∂P
  let ν : Measure Ω := (P.restrict {ω | τ ω ≠ ⊤}).withDensity (fun ω ↦ ENNReal.ofReal (F ω))
  have hν_univ : ν univ = ENNReal.ofReal F_int := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hF_meas.aestronglyMeasurable M
        (ae_of_all _ hF_bd)).integrableOn (ae_of_all _ hF_nn)]
  have : IsFiniteMeasure ν := ⟨hν_univ ▸ ENNReal.ofReal_lt_top⟩
  let μ₁ := ν.map (postShiftQ L τ); let μ₂ := ENNReal.ofReal F_int • P.map Lq
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map ν _
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂, Measure.map_apply hL_meas MeasurableSet.univ]⟩
  have hμ₁_int (Φ : (ℚ≥0 → ℝ) → ℝ) (hΦ : Measurable Φ) :
      ∫ x, Φ x ∂μ₁ = ∫ ω in {ω | τ ω ≠ ⊤}, F ω * Φ (postShiftQ L τ ω) ∂P := by
    rw [integral_map hpost_meas.aemeasurable hΦ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hF_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun hfin_meas fun ω _ ↦ by rw [ENNReal.toReal_ofReal (hF_nn ω)]; rfl
  have hμ₂_int (Φ : (ℚ≥0 → ℝ) → ℝ) (hΦ : Measurable Φ) :
      ∫ x, Φ x ∂μ₂ = F_int * ∫ ω, Φ (Lq ω) ∂P := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (setIntegral_nonneg hfin_meas fun ω _ ↦
      hF_nn ω), smul_eq_mul, integral_map hL_meas.aemeasurable hΦ.aestronglyMeasurable]
  have hmap_eq : μ₁ = μ₂ := by
    refine ext_of_generate_finite (squareCylinders fun _ : ℚ≥0 ↦ {s : Set ℝ | MeasurableSet s})
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ _ hs _ ht _ ↦ mem_ofPred_eq.mpr
        ((mem_ofPred_eq.mp hs).inter (mem_ofPred_eq.mp ht))) (by simp)) ?_ (by
          simp [μ₁, μ₂, Measure.map_apply hpost_meas MeasurableSet.univ,
            Measure.map_apply hL_meas MeasurableSet.univ, hν_univ])
    rintro _ ⟨I, s, hs, rfl⟩
    let proj : (ℚ≥0 → ℝ) → (I → ℝ) := fun f i ↦ f i.val
    have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
    have hfin_eq : μ₁.map proj = μ₂.map proj := by
      have : IsFiniteMeasure (μ₁.map proj) := Measure.isFiniteMeasure_map μ₁ proj
      have : IsFiniteMeasure (μ₂.map proj) := Measure.isFiniteMeasure_map μ₂ proj
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
      let e : I → I.image (fun q : ℚ≥0 ↦ (q : ℝ≥0)) :=
          fun i ↦ ⟨_, Finset.mem_image_of_mem _ i.property⟩
      rw [integral_map hproj.aemeasurable g.continuous.aestronglyMeasurable,
        integral_map hproj.aemeasurable g.continuous.aestronglyMeasurable,
        hμ₁_int (fun x ↦ g (proj x)) (g.continuous.measurable.comp hproj),
        hμ₂_int (fun x ↦ g (proj x)) (g.continuous.measurable.comp hproj)]
      exact h.strongMarkov_integral_mul_bcf hτ hF_meas hF_bd hF_ad _
        ⟨⟨fun x ↦ g (fun i : I ↦ x (e i)),
          g.continuous.comp (continuous_pi fun i ↦ continuous_apply (e i))⟩,
         let ⟨C, hC⟩ := g.map_bounded'; ⟨C, fun x y ↦ hC _ _⟩⟩
    have hrect : MeasurableSet (Set.pi (univ : Set I) fun i : I ↦ s i.val) :=
      MeasurableSet.univ_pi fun i ↦ hs i.val (mem_univ _)
    rw [show Set.pi (I : Set ℚ≥0) s = proj ⁻¹' (Set.pi (univ : Set I) fun i : I ↦ s i.val) by
        ext f; simp [proj], ← Measure.map_apply hproj hrect, hfin_eq, Measure.map_apply hproj hrect]
  rw [← hμ₁_int H hH_meas, ← hμ₂_int H hH_meas, hmap_eq]

/-- **Exponential-Discounting Strong Markov Identity** for a right stopping time `τ`, pre-`τ`
event `A`, and measurable rational-skeleton functional `σ_post : (ℚ≥0 → ℝ) → ℝ≥0∞`. -/
theorem IsLevyProcess.integral_expNeg_add_of_strongMarkov (h : IsLevyProcess P L)
    {τ : Ω → ℝ≥0∞} (hτ : IsRightStoppingTime L τ) {A : Set Ω} (hA : IsPreStoppingEvent L τ A)
    {σ_post : (ℚ≥0 → ℝ) → ℝ≥0∞} (hσ : Measurable σ_post) (r : ℝ) :
    ∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
      ((ENNReal.expNeg (ENNReal.ofReal r * (τ ω + σ_post (postShiftQ L τ ω))) : ℝ≥0) : ℝ)) ω ∂P =
      (∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
        ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) ω ∂P) *
      (∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        σ_post (fun q : ℚ≥0 ↦ L (q : ℝ) ω)) : ℝ≥0) : ℝ) ∂P) := by
  have hτ_meas := hτ.measurable h
  have he_meas : Measurable (expNegReal r) := NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
  let B : Set Ω := A ∩ {ω | τ ω ≠ ⊤}
  have hfin_meas : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_meas measurable_const).compl
  have hB_meas : MeasurableSet B := by
    rw [show B = _ from set_ne_top_eq_iUnion A]
    exact MeasurableSet.iUnion fun _ ↦ h.levyFiltration_le _ _ (hA (by positivity))
  let F := B.indicator (fun ω ↦ expNegReal r (τ ω))
  have hF_meas : Measurable F := (he_meas.comp hτ_meas).indicator hB_meas
  have hF_ad : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then F ω else 0) :=
    fun t ht ↦ by
      let At : Set Ω := A ∩ {ω | τ ω < ENNReal.ofReal t}
      have hτ_trunc : Measurable[levyFiltration L t] (fun ω ↦ min (τ ω) (ENNReal.ofReal t)) :=
        measurable_of_Iio fun c ↦ by
          change MeasurableSet[levyFiltration L t] {ω | min (τ ω) (ENNReal.ofReal t) < c}
          rcases le_or_gt c (ENNReal.ofReal t) with hct | htc
          · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = {ω | τ ω < c} by
              ext ω; simp only [mem_ofPred_eq, min_lt_iff]
              exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h' (not_lt_of_ge hct), Or.inl⟩,
              ← ENNReal.ofReal_toReal (hct.trans_lt ENNReal.ofReal_lt_top).ne]
            exact levyFiltration_mono L ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hct).trans_eq
              (ENNReal.toReal_ofReal ht)) _ (hτ ENNReal.toReal_nonneg)
          · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = univ by
              ext ω; simp [(min_le_right _ _).trans_lt htc]]; exact MeasurableSet.univ
      rw [show (fun ω ↦ if τ ω < ENNReal.ofReal t then F ω else 0) =
          At.indicator (fun ω ↦ expNegReal r (min (τ ω) (ENNReal.ofReal t))) by
        ext ω; by_cases hlt : τ ω < ENNReal.ofReal t
        · by_cases hAω : ω ∈ A <;>
            [simp [F, hlt, indicator_of_mem (show ω ∈ At from ⟨hAω, hlt⟩),
              indicator_of_mem (show ω ∈ B from ⟨hAω, (hlt.trans ENNReal.ofReal_lt_top).ne⟩),
              min_eq_left hlt.le];
             simp [F, hlt, indicator_of_notMem (show ω ∉ B from fun h1 ↦ hAω h1.1),
              indicator_of_notMem (show ω ∉ At from fun h1 ↦ hAω h1.1)]]
        · simp [At, hlt]]
      exact (he_meas.comp hτ_trunc).indicator (hA ht)
  have hsm := h.strongMarkov_integral_mul hτ hF_meas
    (fun ω ↦ indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) ω)
    (norm_indicator_expNegReal_le_one B r τ) hF_ad (H := fun g ↦ expNegReal r (σ_post g))
    (he_meas.comp hσ)
  have hset (φ : Ω → ℝ) (hφ : ∀ ω, τ ω = ⊤ → φ ω = 0) :
      ∫ ω, φ ω ∂P = ∫ ω in {ω | τ ω ≠ ⊤}, φ ω ∂P := by
    rw [← integral_indicator hfin_meas]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      by_cases hfin : τ ω ≠ ⊤ <;>
        [exact (indicator_of_mem hfin _).symm;
         rw [indicator_of_notMem hfin, hφ ω (not_ne_iff.mp hfin)]])
  rw [hset _ (fun ω htop ↦ indicator_of_notMem (fun (h1 : ω ∈ B) ↦ h1.2 htop) _),
    hset F (fun ω htop ↦ indicator_of_notMem (fun (h1 : ω ∈ B) ↦ h1.2 htop) _), ← hsm]
  exact setIntegral_congr_fun hfin_meas fun ω hfin ↦ by
    by_cases hAω : ω ∈ A <;>
      [simp only [F, expNegReal, indicator_of_mem (show ω ∈ B from ⟨hAω, hfin⟩), mul_add,
        ENNReal.expNeg_add, NNReal.coe_mul];
       simp [F, indicator_of_notMem (show ω ∉ B from fun h1 ↦ hAω h1.1)]]

end StrongMarkov

/-! ### Section 3: Two-Sided Exit Formulas and Log-Concavity of Scale Functions -/

section TwoSidedExitAndLogConcavity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {r : ℝ} {W : ℝ → ℝ}

/-- A function `W : ℝ → ℝ` satisfies the **two-sided exit formulas** for a real process `L` at
discount rate `r ≥ 0` if `W > 0` on `(0, ∞)`, `W` is continuous on `[0, ∞)`, and for every
`0 ≤ z ≤ u` with `u > 0`, the upper and lower exit Laplace transforms equal `W z / W u` and
`K^{(r)} z - (K^{(r)} u / W u) * W z` respectively. -/
structure HasTwoSidedExitFormulas (P : Measure Ω) (L : ℝ → Ω → ℝ) (r : ℝ) (W : ℝ → ℝ) : Prop where
  /-- The discount rate `r` is nonnegative. -/
  rate_nonneg : 0 ≤ r
  /-- The scale function `W` is strictly positive on `(0, ∞)`. -/
  pos_of_pos : ∀ ⦃u : ℝ⦄, 0 < u → 0 < W u
  /-- The scale function `W` is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn W (Ici 0)
  /-- Upper two-sided exit Laplace transform identity on `[0, u]`. -/
  upper_exit : ∀ ⦃z u : ℝ⦄, 0 ≤ z → z ≤ u → 0 < u →
    ∫ ω, (if firstUpCrossing (fun t ↦ z + L t ω) u < firstDownCrossing (fun t ↦ z + L t ω) 0 then
      ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (fun t ↦ z + L t ω) u) : ℝ≥0) : ℝ) else 0) ∂P = W z / W u
  /-- Lower two-sided exit Laplace transform identity on `[0, u]`. -/
  lower_exit : ∀ ⦃z u : ℝ⦄, 0 ≤ z → z ≤ u → 0 < u →
    ∫ ω, (if firstDownCrossing (fun t ↦ z + L t ω) 0 < firstUpCrossing (fun t ↦ z + L t ω) u then
      ((ENNReal.expNeg (ENNReal.ofReal r *
        firstDownCrossing (fun t ↦ z + L t ω) 0) : ℝ≥0) : ℝ) else 0) ∂P =
      scaleFunctionK r W z - scaleFunctionK r W u / W u * W z

theorem HasTwoSidedExitFormulas.nonneg_of_nonneg (h : HasTwoSidedExitFormulas P L r W) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ W x :=
  (eq_or_lt_of_le hx).elim (fun h0 ↦ h0 ▸ ge_of_tendsto ((h.continuousOn 0 self_mem_Ici).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (eventually_nhdsWithin_of_forall fun _ hy ↦ (h.pos_of_pos hy).le))
    fun hpos ↦ (h.pos_of_pos hpos).le

private lemma integrable_expNeg_ind [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (r : ℝ) :
    Integrable (A.indicator fun ω ↦ expNegReal r (τ ω)) P :=
  Integrable.of_bound ((NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul hτ))).indicator hA).aestronglyMeasurable
    1 (ae_of_all _ (norm_indicator_expNegReal_le_one A r τ))

private lemma integrable_exit_ite [IsProbabilityMeasure P] {τ₁ τ₂ : Ω → ℝ≥0∞}
    (h₁ : Measurable τ₁) (h₂ : Measurable τ₂) (r : ℝ) :
    Integrable (fun ω ↦ if τ₁ ω < τ₂ ω then expNegReal r (τ₁ ω) else 0) P :=
  (integrable_expNeg_ind (P := P) (measurableSet_lt h₁ h₂) h₁ r).congr
    (ae_of_all _ fun _ ↦ Set.indicator_apply _ _ _)

/-- Monotonicity of a scale function satisfying the upper two-sided exit identity on `[0, ∞)`. -/
theorem HasTwoSidedExitFormulas.monotoneOn (hW : HasTwoSidedExitFormulas P L r W)
    (hL : IsLevyProcess P L) : MonotoneOn W (Ici 0) := by
  have hP := hL.isProbabilityMeasure; intro z₁ hz₁ z₂ hz₂ h12
  set u : ℝ := max z₂ 1; have hu : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine (div_le_div_iff_of_pos_right (hW.pos_of_pos hu)).mp ?_
  rw [← hW.upper_exit hz₁ (h12.trans (le_max_left _ _)) hu,
    ← hW.upper_exit hz₂ (le_max_left _ _) hu]
  refine integral_mono
    (integrable_exit_ite ((hL.isRightStoppingTime_firstUpCrossing z₁ u).measurable hL)
      ((hL.isRightStoppingTime_firstDownCrossing z₁ 0).measurable hL) r)
    (integrable_exit_ite ((hL.isRightStoppingTime_firstUpCrossing z₂ u).measurable hL)
      ((hL.isRightStoppingTime_firstDownCrossing z₂ 0).measurable hL) r) fun ω ↦ ?_
  have hup := firstUpCrossing_anti_path (z₁ := fun t ↦ z₁ + L t ω) (z₂ := fun t ↦ z₂ + L t ω)
    (fun _ _ ↦ by linarith) u
  have hdn := firstDownCrossing_mono_path (z₁ := fun t ↦ z₁ + L t ω) (z₂ := fun t ↦ z₂ + L t ω)
    (fun _ _ ↦ by linarith) 0
  split_ifs with h1 h2 h2 <;> [exact expNegReal_anti hup;
    exact absurd (lt_of_le_of_lt hup (lt_of_lt_of_le h1 hdn)) h2; exact NNReal.coe_nonneg _; rfl]

/-- Incremental ratio inequality `W a / W (a + h) ≤ W b / W (b + h)` for `0 < a ≤ b`, `0 ≤ h`. -/
theorem HasTwoSidedExitFormulas.div_le_div_of_le (hW : HasTwoSidedExitFormulas P L r W)
    (hL : IsLevyProcess P L) {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h) :
    W a / W (a + h) ≤ W b / W (b + h) := by
  have hP := hL.isProbabilityMeasure
  rw [← hW.upper_exit ha.le (by linarith) (by linarith),
    ← hW.upper_exit (ha.trans_le hab).le (by linarith) (by linarith)]
  refine integral_mono
    (integrable_exit_ite ((hL.isRightStoppingTime_firstUpCrossing a (a + h)).measurable hL)
      ((hL.isRightStoppingTime_firstDownCrossing a 0).measurable hL) r)
    (integrable_exit_ite ((hL.isRightStoppingTime_firstUpCrossing b (b + h)).measurable hL)
      ((hL.isRightStoppingTime_firstDownCrossing b 0).measurable hL) r) fun ω ↦ ?_
  simp only [firstUpCrossing_add_const, firstDownCrossing_add_const, add_sub_cancel_left, zero_sub]
  have hdn := firstDownCrossing_anti_level (L · ω) (neg_le_neg hab)
  split_ifs with h1 h2 h2 <;> [rfl; exact absurd (lt_of_lt_of_le h1 hdn) h2;
    exact NNReal.coe_nonneg _; rfl]

/-- **Log-concavity of scale functions**: any `W` with `HasTwoSidedExitFormulas` is log-concave. -/
theorem HasTwoSidedExitFormulas.logConcaveOn (hW : HasTwoSidedExitFormulas P L r W)
    (hL : IsLevyProcess P L) : ConcaveOn ℝ (Ioi 0) (Real.log ∘ W) := by
  let f : ℝ → ℝ := Real.log ∘ W
  have hf_mid : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → (f u + f v) / 2 ≤ f ((u + v) / 2) := by
    have hle : ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → (f u + f v) / 2 ≤ f ((u + v) / 2) := fun u v hu huv ↦ by
      have hlog := Real.log_le_log (div_pos (hW.pos_of_pos hu) (hW.pos_of_pos (by linarith)))
        (hW.div_le_div_of_le hL hu (by linarith : u ≤ (u + v) / 2) (by linarith : 0 ≤ (v - u) / 2))
      rw [show u + (v - u) / 2 = (u + v) / 2 by ring, show (u + v) / 2 + (v - u) / 2 = v by ring,
        Real.log_div (hW.pos_of_pos hu).ne' (hW.pos_of_pos (by linarith)).ne',
        Real.log_div (hW.pos_of_pos (by linarith)).ne' (hW.pos_of_pos (by linarith)).ne'] at hlog
      dsimp only [f, Function.comp_apply]; linarith
    exact fun u v hu hv ↦ (le_total u v).elim (hle hu) fun h ↦ by
      rw [add_comm (f u), add_comm u]; exact hle hv h
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  change a * f x + b * f y ≤ f (a * x + b * y)
  let c (t : ℝ) := (1 - t) * x + t * y; let fc (t : ℝ) := (1 - t) * f x + t * f y
  have h2 (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < c t := by
    rcases eq_or_lt_of_le ht.1 with rfl | _ <;> nlinarith [ht.2, hx.out, hy.out]
  have hdyad (n : ℕ) : ∀ (k : ℕ), k ≤ 2 ^ n → fc ((k : ℝ) / 2 ^ n) ≤ f (c ((k : ℝ) / 2 ^ n)) := by
    induction n with
    | zero => intro k hk; interval_cases k <;> simp [c, fc]
    | succ n ih =>
      intro k hk; rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show (((m + m : ℕ) : ℝ) / 2 ^ (n + 1)) = (m : ℝ) / 2 ^ n by push_cast; ring]
        exact ih m (by omega)
      · let t0 := (m : ℝ) / 2 ^ n; let t1 := ((m + 1 : ℕ) : ℝ) / 2 ^ n
        let tm := ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (n + 1)
        have htm : (t0 + t1) / 2 = tm := by dsimp [t0, t1, tm]; push_cast; ring
        have hmid := hf_mid (hpos t0 ⟨by positivity, (div_le_one (h2 n)).mpr (by
            exact_mod_cast (by omega : m ≤ 2 ^ n))⟩) (hpos t1 ⟨by positivity,
            (div_le_one (h2 n)).mpr (by exact_mod_cast (by omega : m + 1 ≤ 2 ^ n))⟩)
        rw [show (c t0 + c t1) / 2 = c tm by dsimp [c]; linear_combination (y - x) * htm] at hmid
        have hfc : fc tm = (fc t0 + fc t1) / 2 := by
          dsimp [fc]; linear_combination (f x - f y) * htm
        linarith [ih m (by omega), ih (m + 1) (by omega)]
  let q (n : ℕ) : ℝ := (⌊(2 : ℝ) ^ n * b⌋₊ : ℝ) / (2 : ℝ) ^ n
  have hq_lim : Tendsto q atTop (𝓝 b) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := b)).sub (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))) tendsto_const_nhds
    (fun n ↦ by rw [le_div_iff₀ (h2 n), sub_mul, inv_mul_cancel₀ (h2 n).ne']
                linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * b)])
    (fun n ↦ by rw [div_le_iff₀ (h2 n), mul_comm]; exact Nat.floor_le (by positivity))
  have hcab : c b = a * x + b * y := by dsimp [c]; linear_combination -x * hab
  have hpt : Tendsto (fun n ↦ c (q n)) atTop (𝓝[Ioi 0] (a * x + b * y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcab ▸ ((tendsto_const_nhds.sub hq_lim).mul_const x).add
      (hq_lim.mul_const y), Eventually.of_forall fun n ↦ hpos (q n) ⟨by positivity,
        (div_le_one (h2 n)).mpr ((Nat.floor_le (by positivity)).trans (by nlinarith [h2 n]))⟩⟩
  have hab_pos : 0 < a * x + b * y := hcab ▸ hpos b ⟨hb, by linarith⟩
  have hlim := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.sub hq_lim).mul_const (f x)).add (hq_lim.mul_const (f y)))
    (((Real.continuousAt_log (hW.pos_of_pos hab_pos).ne').comp_continuousWithinAt
      ((hW.continuousOn.mono Ioi_subset_Ici_self) _ hab_pos)).tendsto.comp hpt)
    (Eventually.of_forall fun n ↦ hdyad n ⌊(2 : ℝ) ^ n * b⌋₊
      (Nat.floor_le_of_le (by push_cast; nlinarith [h2 n])))
  rwa [show 1 - b = a by linarith] at hlim

/-- Right-differentiability of `W` at every `u > 0` from `HasTwoSidedExitFormulas`. -/
theorem HasTwoSidedExitFormulas.hasDerivWithinAt_rightDeriv
    (hW : HasTwoSidedExitFormulas P L r W) (hL : IsLevyProcess P L) {u : ℝ} (hu : 0 < u) :
    HasDerivWithinAt W (rightDeriv W u) (Ici u) u :=
  hasDerivWithinAt_rightDeriv_of_logConcave (fun _ hx ↦ hW.pos_of_pos hx) (hW.logConcaveOn hL) hu

end TwoSidedExitAndLogConcavity

/-! ### Section 4: Pathwise Reflected-Exit Decomposition and Pistorius Exit Formulas -/

section PistoriusReflectedExit

private lemma skorokhodReflect_eq_zero_of_firstDownCrossing {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {z a : ℝ} (ha : z + a ≤ 0)
    (hfin : firstDownCrossing f a ≠ ⊤) :
    skorokhodReflect z f (firstDownCrossing f a).toReal = 0 := by
  set t₀ : ℝ := (firstDownCrossing f a).toReal; have ht₀ : 0 ≤ t₀ := ENNReal.toReal_nonneg
  have hof : ENNReal.ofReal t₀ = firstDownCrossing f a := ENNReal.ofReal_toReal hfin
  have hft₀ : f t₀ ≤ a := eval_firstDownCrossing_le_of_isCadlag hf hfin
  have hinf : sInf (f '' Icc 0 t₀) = f t₀ := le_antisymm
    (csInf_le (isCadlag_bdd_Icc' hf ht₀).2 ⟨t₀, right_mem_Icc.mpr ht₀, rfl⟩)
    (le_csInf ((nonempty_Icc.mpr ht₀).image f) fun _ ⟨r, hr, h⟩ ↦ h ▸
      (eq_or_lt_of_le hr.2).elim (fun h' ↦ h' ▸ le_rfl) fun hrt ↦ by
        linarith [ge_of_lt_firstDownCrossing hr.1 (hof ▸
          (ENNReal.ofReal_lt_ofReal_iff (hr.1.trans_lt hrt)).mpr hrt)])
  rw [skorokhodReflect_apply, skorokhodRegulator_apply, hinf, max_eq_right (by linarith)]; ring

private lemma skorokhodReflect_add_of_eq_zero {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {z t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s)
    (hZ0 : skorokhodReflect z f t₀ = 0) :
    skorokhodReflect z f (t₀ + s) = skorokhodReflect 0 (fun r ↦ f (t₀ + r) - f t₀) s := by
  let f' (r : ℝ) : ℝ := f (t₀ + r) - f t₀
  rw [skorokhodReflect_apply, skorokhodRegulator_apply] at hZ0
  have hzt₀ : z + f t₀ ≤ 0 := by linarith [le_max_left (0 : ℝ) (-(sInf (f '' Icc 0 t₀) + z))]
  have hinf0 : sInf (f '' Icc 0 t₀) = f t₀ := le_antisymm
    (csInf_le (isCadlag_bdd_Icc' hf ht₀).2 ⟨t₀, right_mem_Icc.mpr ht₀, rfl⟩)
    (by linarith [le_max_right (0 : ℝ) (-(sInf (f '' Icc 0 t₀) + z))])
  obtain ⟨m, hm⟩ := (isCadlag_bdd_Icc' hf (add_nonneg ht₀ hs)).2
  have hf'_bdd : BddBelow (f' '' Icc 0 s) := ⟨m - f t₀, fun _ ⟨r, hr, h⟩ ↦ h ▸ by
    linarith [hm ⟨t₀ + r, ⟨add_nonneg ht₀ hr.1, by linarith [hr.2]⟩, rfl⟩]⟩
  have hf'_nonpos : sInf (f' '' Icc 0 s) ≤ 0 :=
    (csInf_le hf'_bdd ⟨0, left_mem_Icc.mpr hs, rfl⟩).trans_eq (by simp [f'])
  have hinf_add : sInf (f '' Icc 0 (t₀ + s)) = f t₀ + sInf (f' '' Icc 0 s) := by
    have hle : sInf (f '' Icc 0 (t₀ + s)) - f t₀ ≤ sInf (f' '' Icc 0 s) :=
      le_csInf ((nonempty_Icc.mpr hs).image f') fun _ ⟨r, hr, h⟩ ↦ h ▸ by
        have := csInf_le (isCadlag_bdd_Icc' hf (add_nonneg ht₀ hs)).2
          ⟨t₀ + r, ⟨add_nonneg ht₀ hr.1, by linarith [hr.2]⟩, rfl⟩; dsimp only [f']; linarith
    refine le_antisymm (by linarith) (le_csInf ((nonempty_Icc.mpr (add_nonneg ht₀ hs)).image f)
      fun _ ⟨r, hr, h⟩ ↦ h ▸ (le_or_gt r t₀).elim
        (fun hrt ↦ by linarith [csInf_le (isCadlag_bdd_Icc' hf ht₀).2 ⟨r, ⟨hr.1, hrt⟩, rfl⟩])
        fun htr ↦ by
          have := csInf_le hf'_bdd ⟨r - t₀, ⟨sub_nonneg.mpr htr.le, by linarith [hr.2]⟩, rfl⟩
          simp only [f', add_sub_cancel] at this; linarith)
  rw [skorokhodReflect_apply, skorokhodRegulator_apply, skorokhodReflect_apply,
    skorokhodRegulator_apply, hinf_add, max_eq_right (by linarith), zero_add, add_zero,
    max_eq_right (by linarith)]; dsimp only [f']; ring

private lemma firstUpCrossing_le_add_shift {g g' : ℝ → ℝ} {t₀ u : ℝ} (ht₀ : 0 ≤ t₀)
    (hshift : ∀ s ≥ 0, g (t₀ + s) = g' s) :
    firstUpCrossing g u ≤ ENNReal.ofReal t₀ + firstUpCrossing g' u := by
  rw [← tsub_le_iff_left, firstUpCrossing_apply (z := g')]
  refine le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ ?_
  rw [tsub_le_iff_left, ENNReal.ofReal_eq_coe_nnreal ht₀, ← ENNReal.coe_add, firstUpCrossing_apply]
  exact sInf_le ⟨⟨t₀, ht₀⟩ + s, show u < g (t₀ + s) from (hshift _ s.val_nonneg).symm ▸ hs, rfl⟩

private lemma firstUpCrossing_eq_add_shift {g g' : ℝ → ℝ} {t₀ u : ℝ} (ht₀ : 0 ≤ t₀)
    (hpre : ∀ s ∈ Icc 0 t₀, g s ≤ u) (hshift : ∀ s ≥ 0, g (t₀ + s) = g' s) :
    firstUpCrossing g u = ENNReal.ofReal t₀ + firstUpCrossing g' u := by
  refine le_antisymm (firstUpCrossing_le_add_shift ht₀ hshift) (le_sInf fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_)
  have hgt : t₀ < t := by_contra fun hle ↦ not_lt_of_ge (hpre t ⟨t.val_nonneg, not_lt.mp hle⟩) ht
  let s : ℝ≥0 := ⟨(t : ℝ) - t₀, sub_nonneg.mpr hgt.le⟩
  dsimp only; rw [show (t : ℝ≥0∞) = ENNReal.ofReal t₀ + (s : ℝ≥0∞) by
      rw [ENNReal.ofReal_eq_coe_nnreal ht₀, ← ENNReal.coe_add]
      exact congrArg _ (Nonneg.ext (by change (t : ℝ) = t₀ + ((t : ℝ) - t₀); ring)),
    firstUpCrossing_apply (z := g')]
  gcongr; exact sInf_le ⟨s, by
    change u < g' ((t : ℝ) - t₀); rwa [← hshift _ (sub_nonneg.mpr hgt.le), add_sub_cancel], rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {r : ℝ} {W : ℝ → ℝ}

private lemma integrable_expNeg_reflected (h : IsLevyProcess P L) (z v r : ℝ) :
    Integrable (fun ω ↦ expNegReal r (firstUpCrossing (skorokhodReflect z (L · ω)) v)) P :=
  let _ := h.isProbabilityMeasure
  (integrable_expNeg_ind (P := P) MeasurableSet.univ
    (h.measurable_firstUpCrossing_skorokhodReflect z v) r).congr
    (ae_of_all _ fun ω ↦ congrFun (indicator_univ _) ω)

private lemma integral_expNeg_postReflected_eq (h : IsLevyProcess P L) {τ₁ τ₂ : Ω → ℝ≥0∞}
    (h₁ : IsRightStoppingTime L τ₁) (h₂ : IsRightStoppingTime L τ₂) (v r : ℝ) :
    let f := ({ω | τ₁ ω < τ₂ ω} ∩ {ω | τ₁ ω ≠ ⊤}).indicator
      fun ω ↦ expNegReal r (τ₁ ω + reflectedUpCrossingQ 0 v (postShiftQ L τ₁ ω))
    Integrable f P ∧ ∫ ω, f ω ∂P = (∫ ω, (if τ₁ ω < τ₂ ω then expNegReal r (τ₁ ω) else 0) ∂P) *
      ∫ ω, expNegReal r (firstUpCrossing (skorokhodReflect 0 (L · ω)) v) ∂P := by
  have hP := h.isProbabilityMeasure
  have hA_eq : {ω | τ₁ ω < τ₂ ω} ∩ {ω | τ₁ ω ≠ ⊤} = {ω | τ₁ ω < τ₂ ω} :=
    inter_eq_left.mpr fun _ hlt ↦ (lt_of_lt_of_le hlt le_top).ne
  refine ⟨integrable_expNeg_ind (P := P)
      ((measurableSet_lt (h₁.measurable h) (h₂.measurable h)).inter
        (measurableSet_eq_fun (h₁.measurable h) (measurable_const (a := (⊤ : ℝ≥0∞)))).compl)
      ((h₁.measurable h).add ((measurable_reflectedUpCrossingQ 0 v).comp
        (h.measurable_postShiftQ (h₁.measurable h)))) r, ?_⟩
  rw [h.integral_expNeg_add_of_strongMarkov h₁ (h₁.isPreStoppingEvent_lt h₂)
    (measurable_reflectedUpCrossingQ 0 v) r]
  exact congrArg₂ (· * ·)
    (integral_congr_ae (ae_of_all _ fun ω ↦ by
      rw [hA_eq]; by_cases hlt : τ₁ ω < τ₂ ω <;> simp [hlt]))
    (integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [reflectedUpCrossingQ_eq_firstUpCrossing_skorokhodReflect
        (f := fun s ↦ L s ω) (h.isCadlag ω) 0 v]))

private lemma integral_expNeg_reflected_decomp (h : IsLevyProcess P L)
    {z u ε r : ℝ} (hu : 0 < u) (hε : 0 ≤ ε) (hr : 0 < r) :
    let τu (ω : Ω) := firstUpCrossing (fun t ↦ z + L t ω) u
    let τd (ω : Ω) := firstDownCrossing (fun t ↦ z + L t ω) (-ε)
    let rhs := (∫ ω, (if τu ω < τd ω then expNegReal r (τu ω) else 0) ∂P) +
      (∫ ω, (if τd ω < τu ω then expNegReal r (τd ω) else 0) ∂P) *
      ∫ ω, expNegReal r (firstUpCrossing (skorokhodReflect 0 (L · ω)) (u + ε)) ∂P
    (∫ ω, expNegReal r (firstUpCrossing (skorokhodReflect z (L · ω)) (u + ε)) ∂P ≤ rhs) ∧
      (ε = 0 →
        ∫ ω, expNegReal r (firstUpCrossing (skorokhodReflect z (L · ω)) (u + ε)) ∂P = rhs) := by
  have hP := h.isProbabilityMeasure
  let τu (ω : Ω) := firstUpCrossing (fun t ↦ z + L t ω) u
  let τd (ω : Ω) := firstDownCrossing (fun t ↦ z + L t ω) (-ε)
  let σ (ω : Ω) := firstUpCrossing (skorokhodReflect z (L · ω)) (u + ε)
  let B : Set Ω := {ω | τd ω < τu ω} ∩ {ω | τd ω ≠ ⊤}
  let post (ω : Ω) : ℝ :=
    B.indicator (fun ω ↦ expNegReal r (τd ω + reflectedUpCrossingQ 0 (u + ε) (postShiftQ L τd ω))) ω
  let R (ω : Ω) : ℝ := (if τu ω < τd ω then expNegReal r (τu ω) else 0) + post ω
  have hτu_st := h.isRightStoppingTime_firstUpCrossing z u
  have hτd_st := h.isRightStoppingTime_firstDownCrossing z (-ε)
  have hint1 := integrable_exit_ite (P := P) (hτu_st.measurable h) (hτd_st.measurable h) r
  have ⟨hint2, hsm⟩ := integral_expNeg_postReflected_eq h hτd_st hτu_st (u + ε) r
  have hreg (ω : Ω) {s : ℝ} (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < τd ω) :
      skorokhodRegulator z (L · ω) s ≤ ε := by
    have hinf : -z - ε ≤ sInf ((L · ω) '' Icc 0 s) := le_csInf ((nonempty_Icc.mpr hs).image _)
      fun _ ⟨t, ht, h⟩ ↦ h ▸ by
        linarith [ge_of_lt_firstDownCrossing ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt)]
    rw [skorokhodRegulator_apply]; exact max_le hε (by linarith)
  have hpt (ω : Ω) : expNegReal r (σ ω) ≤ R ω ∧ (ε = 0 → expNegReal r (σ ω) = R ω) := by
    rcases lt_trichotomy (τu ω) (τd ω) with hlt | heq | hgt
    · have hge : τu ω ≤ σ ω := by
        dsimp only [σ]; rw [firstUpCrossing_apply]; refine le_sInf fun _ ⟨s, hs, hrfl⟩ ↦ hrfl ▸ ?_
        by_contra hlt'; push Not at hlt'
        have hs_u : ENNReal.ofReal (s : ℝ) < τu ω := by rwa [ENNReal.ofReal_coe_nnreal]
        simp only [mem_ofPred_eq, skorokhodReflect_apply] at hs
        have hlu : z + L (s : ℝ) ω ≤ u :=
          le_of_lt_firstUpCrossing (z := fun t ↦ z + L t ω) s.val_nonneg hs_u
        have hlr := hreg ω (NNReal.coe_nonneg s) (hs_u.trans hlt); linarith
      rw [show R ω = expNegReal r (τu ω) by
        simp [R, post, hlt, indicator_of_notMem (show ω ∉ B from fun h1 ↦ not_lt_of_gt hlt h1.1)]]
      refine ⟨expNegReal_anti hge, fun h0 ↦ ?_⟩
      subst h0; simp only [σ, add_zero] at hge ⊢; congr 1
      exact le_antisymm (firstUpCrossing_anti_path (fun t _ ↦ by
        rw [skorokhodReflect_apply]; linarith [skorokhodRegulator_nonneg z (L · ω) t]) u) hge
    · have htop : τu ω = ⊤ := by_contra fun hfin ↦ firstUpCrossing_ne_firstDownCrossing_of_lt
        ((h.isCadlag ω).continuous_comp (continuous_const.add continuous_id)) (by linarith) hfin heq
      have htopd : τd ω = ⊤ := heq.symm.trans htop
      have hσ_top : σ ω = ⊤ := by
        dsimp only [σ]; rw [firstUpCrossing_apply, sInf_eq_top]; rintro _ ⟨s, hs, rfl⟩
        simp only [mem_ofPred_eq, skorokhodReflect_apply] at hs
        have hlu : z + L (s : ℝ) ω ≤ u := le_of_lt_firstUpCrossing (z := fun t ↦ z + L t ω)
          s.val_nonneg (htop ▸ ENNReal.ofReal_lt_top : ENNReal.ofReal (s : ℝ) < τu ω)
        have hlr := hreg ω (NNReal.coe_nonneg s) (htopd ▸ ENNReal.ofReal_lt_top); linarith
      have heq_val : expNegReal r (σ ω) = R ω := by
        simp [R, post, hσ_top, heq, indicator_of_notMem (show ω ∉ B from fun h1 ↦ h1.2 htopd),
          expNegReal, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
      exact ⟨heq_val.le, fun _ ↦ heq_val⟩
    · have hfin : τd ω ≠ ⊤ := (lt_of_lt_of_le hgt le_top).ne
      set t₀ : ℝ := (τd ω).toReal; have ht₀ : 0 ≤ t₀ := ENNReal.toReal_nonneg
      have hof : ENNReal.ofReal t₀ = τd ω := ENNReal.ofReal_toReal hfin
      have hZ0 : skorokhodReflect z (L · ω) t₀ = 0 := by
        have h1 : τd ω = firstDownCrossing (L · ω) (-ε - z) := firstDownCrossing_add_const _ _ _
        simpa [t₀, h1] using skorokhodReflect_eq_zero_of_firstDownCrossing (h.isCadlag ω)
          (by linarith : z + (-ε - z) ≤ 0) (h1 ▸ hfin)
      have hpre : ∀ s ∈ Icc 0 t₀, skorokhodReflect z (L · ω) s ≤ u + ε := fun s hs ↦
        (eq_or_lt_of_le hs.2).elim (fun h' ↦ by rw [h', hZ0]; linarith) fun hst ↦ by
          have hs_d : ENNReal.ofReal s < τd ω :=
            hof ▸ (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans_lt hst)).mpr hst
          rw [skorokhodReflect_apply]
          linarith [le_of_lt_firstUpCrossing (z := fun t ↦ z + L t ω) hs.1 (hs_d.trans hgt),
            hreg ω hs.1 hs_d]
      have heq_val : expNegReal r (σ ω) = R ω := by
        simp only [R, post, ite_eq_right (not_lt_of_gt hgt), zero_add,
          indicator_of_mem (show ω ∈ B from ⟨hgt, hfin⟩)]
        rw [show σ ω = ENNReal.ofReal t₀ + firstUpCrossing (skorokhodReflect 0
            (fun s ↦ L (t₀ + s) ω - L t₀ ω)) (u + ε) from firstUpCrossing_eq_add_shift ht₀ hpre
            (fun s hs ↦ skorokhodReflect_add_of_eq_zero (h.isCadlag ω) ht₀ hs hZ0), hof,
          ← reflectedUpCrossingQ_eq_firstUpCrossing_skorokhodReflect
            (f := fun s ↦ L (t₀ + s) ω - L t₀ ω)
            (isCadlag_shift_sub (f := fun s ↦ L s ω) (h.isCadlag ω) ht₀) 0 (u + ε)]; rfl
      exact ⟨heq_val.le, fun _ ↦ heq_val⟩
  dsimp only; rw [← hsm, ← integral_add hint1 hint2]
  exact ⟨integral_mono (integrable_expNeg_reflected h z (u + ε) r) (hint1.add hint2)
      fun ω ↦ (hpt ω).1,
    fun h0 ↦ integral_congr_ae (ae_of_all _ fun ω ↦ (hpt ω).2 h0)⟩

/-- **Reflected-exit Strong Markov recursion**: one-step renewal equation for
`𝔼[e^{-r τ_{Z_z}(u)}]` splitting on whether `z + L` exits `[0, u]` above `u` or below `0`. -/
theorem IsLevyProcess.integral_expNeg_firstUpCrossing_skorokhodReflect_eq
    (h : IsLevyProcess P L) {z u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (L · ω)) u) : ℝ≥0) : ℝ) ∂P =
      (∫ ω, (if firstUpCrossing (fun t ↦ z + L t ω) u <
          firstDownCrossing (fun t ↦ z + L t ω) 0 then
        ((ENNReal.expNeg (ENNReal.ofReal r *
          firstUpCrossing (fun t ↦ z + L t ω) u) : ℝ≥0) : ℝ) else 0) ∂P) +
      (∫ ω, (if firstDownCrossing (fun t ↦ z + L t ω) 0 <
          firstUpCrossing (fun t ↦ z + L t ω) u then
        ((ENNReal.expNeg (ENNReal.ofReal r *
          firstDownCrossing (fun t ↦ z + L t ω) 0) : ℝ≥0) : ℝ) else 0) ∂P) *
      (∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect 0 (L · ω)) u) : ℝ≥0) : ℝ) ∂P) := by
  simpa using (integral_expNeg_reflected_decomp h (z := z) hu le_rfl hr).2 rfl

/-- **General `ε`-sandwich inequalities** for the reflected exit Laplace transform starting at `0`
of any real càdlàg Lévy process `L`. -/
theorem IsLevyProcess.integral_expNeg_firstUpCrossing_skorokhodReflect_zero_sandwich
    (h : IsLevyProcess P L) {u ε r : ℝ} (hu : 0 < u) (hε : 0 < ε) (hr : 0 < r) :
    let p := ∫ ω, (if firstUpCrossing (L · ω) u < firstDownCrossing (L · ω) (-ε) then
      ((ENNReal.expNeg (ENNReal.ofReal r * firstUpCrossing (L · ω) u) : ℝ≥0) : ℝ) else 0) ∂P
    let q := ∫ ω, (if firstDownCrossing (L · ω) (-ε) < firstUpCrossing (L · ω) u then
      ((ENNReal.expNeg (ENNReal.ofReal r * firstDownCrossing (L · ω) (-ε)) : ℝ≥0) : ℝ) else 0) ∂P
    let h0 (v : ℝ) := ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
      firstUpCrossing (skorokhodReflect 0 (L · ω)) v) : ℝ≥0) : ℝ) ∂P
    p + q * h0 u ≤ h0 u ∧ h0 (u + ε) ≤ p + q * h0 (u + ε) := by
  refine ⟨?_, by simpa using (integral_expNeg_reflected_decomp h (z := 0) hu hε.le hr).1⟩
  have hP := h.isProbabilityMeasure
  let τu (ω : Ω) := firstUpCrossing (L · ω) u; let τe (ω : Ω) := firstDownCrossing (L · ω) (-ε)
  let B : Set Ω := {ω | τe ω < τu ω} ∩ {ω | τe ω ≠ ⊤}
  have hτu_st : IsRightStoppingTime L τu := by
    simpa [τu] using h.isRightStoppingTime_firstUpCrossing 0 u
  have hτe_st : IsRightStoppingTime L τe := by
    simpa [τe] using h.isRightStoppingTime_firstDownCrossing 0 (-ε)
  have hint_ite := integrable_exit_ite (P := P) (hτu_st.measurable h) (hτe_st.measurable h) r
  have ⟨hint_u, hsm_u⟩ := integral_expNeg_postReflected_eq h hτe_st hτu_st u r
  rw [← hsm_u, ← integral_add hint_ite hint_u]
  refine integral_mono (hint_ite.add hint_u) (integrable_expNeg_reflected h 0 u r) fun ω ↦ ?_
  rcases lt_trichotomy (τu ω) (τe ω) with hlt | heq | hgt
  · rw [ite_eq_left hlt, indicator_of_notMem (show ω ∉ B from fun h1 ↦ not_lt_of_gt hlt h1.1),
      add_zero]
    exact expNegReal_anti (firstUpCrossing_anti_path (fun t _ ↦ by
      rw [skorokhodReflect_apply, zero_add]; linarith [skorokhodRegulator_nonneg 0 (L · ω) t]) u)
  · simp [heq]
  · have hfin : τe ω ≠ ⊤ := (lt_of_lt_of_le hgt le_top).ne
    rw [ite_eq_right (not_lt_of_gt hgt), zero_add, indicator_of_mem (show ω ∈ B from ⟨hgt, hfin⟩)]
    have hZ0 := skorokhodReflect_eq_zero_of_firstDownCrossing (h.isCadlag ω)
      (by linarith : (0 : ℝ) + (-ε) ≤ 0) hfin
    refine expNegReal_anti (by
      rw [← ENNReal.ofReal_toReal hfin,
        show postShiftQ L τe ω = fun q : ℚ≥0 ↦ L ((τe ω).toReal + (q : ℝ)) ω - L (τe ω).toReal ω
          from rfl,
        reflectedUpCrossingQ_eq_firstUpCrossing_skorokhodReflect
          (f := fun s ↦ L ((τe ω).toReal + s) ω - L (τe ω).toReal ω)
          (isCadlag_shift_sub (f := fun s ↦ L s ω) (h.isCadlag ω) ENNReal.toReal_nonneg) 0 u]
      exact firstUpCrossing_le_add_shift ENNReal.toReal_nonneg fun s hs ↦
        skorokhodReflect_add_of_eq_zero (h.isCadlag ω) ENNReal.toReal_nonneg hs hZ0)

/-- Right-continuity of `u ↦ 𝔼[e^{-r τ_{Z_z}(u)}]` for any real càdlàg Lévy process `L`. -/
theorem IsLevyProcess.tendsto_integral_expNeg_firstUpCrossing_skorokhodReflect_nhdsGT
    (h : IsLevyProcess P L) (z u r : ℝ) :
    Tendsto (fun ε ↦ ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (L · ω)) (u + ε)) : ℝ≥0) : ℝ) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (L · ω)) u) : ℝ≥0) : ℝ) ∂P)) :=
  let _ := h.isProbabilityMeasure
  tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun ε ↦ (integrable_expNeg_reflected h z (u + ε) r).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
    (integrable_const 1) (ae_of_all _ fun ω ↦
      (NNReal.continuous_coe.tendsto _).comp ((ENNReal.continuous_expNeg.tendsto _).comp
        (ENNReal.Tendsto.const_mul (tendsto_firstUpCrossing_nhdsGT (skorokhodReflect z (L · ω)) u)
          (Or.inr ENNReal.ofReal_ne_top))))

private lemma tendsto_add_nhdsGT (u : ℝ) : Tendsto (fun ε : ℝ ↦ u + ε) (𝓝[>] 0) (𝓝[>] u) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ show u < u + ε by linarith⟩
  simpa using tendsto_const_nhds.add
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))

private lemma tendsto_slope_add {f : ℝ → ℝ} {u f' : ℝ} (h : HasDerivWithinAt f f' (Ici u) u) :
    Tendsto (fun ε : ℝ ↦ (f (u + ε) - f u) / ε) (𝓝[>] 0) (𝓝 f') :=
  (((hasDerivWithinAt_iff_tendsto_slope.mp h).mono_left (nhdsWithin_mono u
      (show Ioi u ⊆ Ici u \ {u} from fun _ hx ↦ ⟨hx.le, hx.ne'⟩))).comp
    (tendsto_add_nhdsGT u)).congr'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [slope_def_field])

private lemma eq_of_tendsto_sandwich {c g h : ℝ → ℝ} {c₀ g₀ u : ℝ}
    (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g₀))
    (hh : Tendsto (fun ε ↦ h (u + ε)) (𝓝[>] 0) (𝓝 (h u)))
    (hsnd : ∀ ε > 0, g ε ≤ c ε * h u ∧ c ε * h (u + ε) ≤ g ε) : c₀ * h u = g₀ :=
  le_antisymm (le_of_tendsto_of_tendsto (hc.mul hh) hg
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hsnd ε hε).2))
    (le_of_tendsto_of_tendsto hg (hc.mul_const (h u))
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hsnd ε hε).1))

/-- **Pistorius inventory reflected exit Laplace transform** (`r > 0`):
`𝔼[exp(-r * firstUpCrossing (skorokhodReflect z L) u)] = K^{(r)}(z) / K^{(r)}(u)`. -/
theorem pistorius_inventory_exit_laplace (hL : IsLevyProcess P L)
    (hW : HasTwoSidedExitFormulas P L r W) (hr : 0 < r) {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u)
    (hu : 0 < u) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (L · ω)) u) : ℝ≥0) : ℝ) ∂P =
      scaleFunctionK r W z / scaleFunctionK r W u := by
  have hP := hL.isProbabilityMeasure
  let K := scaleFunctionK r W; let c (ε : ℝ) : ℝ := -(K ε - 1) / W ε + K (u + ε) / W (u + ε)
  set h0 : ℝ → ℝ := fun v ↦ ∫ ω, expNegReal r (firstUpCrossing (skorokhodReflect 0 (L · ω)) v) ∂P
  have hK_err : Tendsto (fun ε : ℝ ↦ (K ε - 1) / W ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
        div_nonneg (sub_nonneg.mpr (one_le_scaleFunctionK hr.le
          (fun _ hx ↦ hW.nonneg_of_nonneg hx) hε.le)) (hW.pos_of_pos hε).le)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
      (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul r)
    rw [show K ε = 1 + r * scaleFunctionBar W ε from scaleFunctionK_def _ _ _,
      add_sub_cancel_left, div_le_iff₀ (hW.pos_of_pos hε)]
    have hbar : scaleFunctionBar W ε ≤ ε * W ε := by
      rw [scaleFunctionBar_def]
      exact (intervalIntegral.integral_mono_on hε.le ((hW.continuousOn.mono fun _ hy ↦
        (uIcc_of_le hε.le ▸ hy).1).intervalIntegrable) intervalIntegrable_const
        fun y hy ↦ hW.monotoneOn hL hy.1 hε.le hy.2).trans_eq (by simp)
    nlinarith
  have hadd_Ici : Tendsto (fun ε : ℝ ↦ u + ε) (𝓝[>] 0) (𝓝[Ici 0] u) :=
    (tendsto_add_nhdsGT u).mono_right (nhdsWithin_mono _ fun _ hx ↦ hu.le.trans hx.le)
  have hW_u := (hW.continuousOn u hu.le).tendsto.comp hadd_Ici
  have hK_u := (continuousOn_scaleFunctionK r hW.continuousOn u hu.le).tendsto.comp hadd_Ici
  have hcoeff : Tendsto c (𝓝[>] 0) (𝓝 (K u / W u)) := by
    have h1 := (hK_err.neg.congr fun ε ↦ (neg_div (W ε) (K ε - 1)).symm).add
      (hK_u.div hW_u (hW.pos_of_pos hu).ne')
    rw [neg_zero, zero_add] at h1; exact h1.congr fun _ ↦ rfl
  have hprod : K u / W u * h0 u = 1 / W u := eq_of_tendsto_sandwich hcoeff
    (show Tendsto (fun ε ↦ 1 / W (u + ε)) (𝓝[>] 0) (𝓝 (1 / W u)) from
      tendsto_const_nhds.div hW_u (hW.pos_of_pos hu).ne')
    (hL.tendsto_integral_expNeg_firstUpCrossing_skorokhodReflect_nhdsGT 0 u r) fun ε hε ↦ by
    have hsw := hL.integral_expNeg_firstUpCrossing_skorokhodReflect_zero_sandwich hu hε hr
    have hp := hW.upper_exit (z := ε) (u := u + ε) hε.le (by linarith) (by linarith)
    have hq := hW.lower_exit (z := ε) (u := u + ε) hε.le (by linarith) (by linarith)
    simp only [firstUpCrossing_add_const, firstDownCrossing_add_const, add_sub_cancel_right,
      zero_sub] at hp hq; rw [hp, hq] at hsw
    have hWε := hW.pos_of_pos hε
    have halg (v : ℝ) : c ε * v * W ε = (1 - (K ε - K (u + ε) / W (u + ε) * W ε)) * v := by
      dsimp only [c]; field_simp [hWε.ne']; ring
    exact ⟨(mul_le_mul_iff_left₀ hWε).mp (by rw [halg, one_div, inv_mul_eq_div]; linarith [hsw.1]),
      (mul_le_mul_iff_left₀ hWε).mp (by rw [halg, one_div, inv_mul_eq_div]; linarith [hsw.2])⟩
  have hKu := (scaleFunctionK_pos hr.le (fun _ hx ↦ hW.nonneg_of_nonneg hx) hu.le).ne'
  have hWu := (hW.pos_of_pos hu).ne'
  have hh0 : h0 u = 1 / K u := by field_simp [K, hKu, hWu] at hprod ⊢; linarith
  rw [hL.integral_expNeg_firstUpCrossing_skorokhodReflect_eq hu hr,
    hW.upper_exit hz hzu hu, hW.lower_exit hz hzu hu]
  change W z / W u + (K z - K u / W u * W z) * h0 u = K z / K u
  rw [hh0]; field_simp [K, hKu, hWu]; ring

/-- **Pistorius storage reflected exit Laplace transform** (`r > 0`):
`𝔼[exp(-r * firstUpCrossing (skorokhodReflect z (-L)) u)] =
  K^{(r)}(u - z) - r * W(u - z) * W(u) / rightDeriv W u`. -/
theorem pistorius_storage_exit_laplace (hL : IsLevyProcess P L)
    (hW : HasTwoSidedExitFormulas P L r W) (hr : 0 < r) {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u)
    (hu : 0 < u) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u) : ℝ≥0) : ℝ) ∂P =
      scaleFunctionK r W (u - z) - r * W (u - z) * W u / rightDeriv W u := by
  have hP := hL.isProbabilityMeasure
  let K := scaleFunctionK r W
  let dW (ε : ℝ) : ℝ := (W (u + ε) - W u) / ε; let dK (ε : ℝ) : ℝ := (K (u + ε) - K u) / ε
  have hY : IsLevyProcess P (fun t ω ↦ -L t ω) := isLevyProcess_neg hL
  set h0 : ℝ → ℝ := fun v ↦
    ∫ ω, expNegReal r (firstUpCrossing (skorokhodReflect 0 (fun t ↦ -L t ω)) v) ∂P
  have hW_deriv : Tendsto dW (𝓝[>] 0) (𝓝 (rightDeriv W u)) :=
    tendsto_slope_add (hW.hasDerivWithinAt_rightDeriv hL hu)
  have hK_deriv : Tendsto dK (𝓝[>] 0) (𝓝 (r * W u)) :=
    tendsto_slope_add (hasDerivAt_scaleFunctionK r hW.continuousOn hu).hasDerivWithinAt
  have hprod : rightDeriv W u * h0 u = rightDeriv W u * K u - r * W u * W u :=
    eq_of_tendsto_sandwich hW_deriv ((hW_deriv.mul_const (K u)).sub (hK_deriv.mul_const (W u)))
      (hY.tendsto_integral_expNeg_firstUpCrossing_skorokhodReflect_nhdsGT 0 u r) fun ε hε ↦ by
      have hsw := hY.integral_expNeg_firstUpCrossing_skorokhodReflect_zero_sandwich hu hε hr
      have hp := hW.lower_exit hu.le (by linarith : u ≤ u + ε) (by linarith)
      have hq := hW.upper_exit hu.le (by linarith : u ≤ u + ε) (by linarith)
      have h1 (ω : Ω) : firstDownCrossing (fun t ↦ u + L t ω) 0 =
          firstUpCrossing (fun t ↦ -L t ω) u := by
        rw [firstDownCrossing_add_const, firstDownCrossing_apply]; simp
      have h2 (ω : Ω) : firstUpCrossing (fun t ↦ u + L t ω) (u + ε) =
          firstDownCrossing (fun t ↦ -L t ω) (-ε) := by
        rw [firstUpCrossing_add_const, firstDownCrossing_apply]; simp
      simp_rw [h1, h2] at hp hq; rw [hp, hq] at hsw
      have hWue := hW.pos_of_pos (by linarith : 0 < u + ε)
      have hfac : 0 < W (u + ε) / ε := div_pos hWue hε
      have halg1 : (K u - K (u + ε) / W (u + ε) * W u) * (W (u + ε) / ε) =
          dW ε * K u - dK ε * W u := by dsimp only [dW, dK]; field_simp [hWue.ne', hε.ne']; ring
      have halg2 (v : ℝ) : (1 - W u / W (u + ε)) * v * (W (u + ε) / ε) = dW ε * v := by
        dsimp only [dW]; field_simp [hWue.ne', hε.ne']
      exact ⟨by rw [← halg1, ← halg2]; exact (mul_le_mul_iff_left₀ hfac).mpr (by linarith [hsw.1]),
        by rw [← halg1, ← halg2]; exact (mul_le_mul_iff_left₀ hfac).mpr (by linarith [hsw.2])⟩
  have hW'_ne : rightDeriv W u ≠ 0 := fun h0' ↦ by
    rw [h0', zero_mul, zero_mul, zero_sub] at hprod
    linarith [mul_pos (mul_pos hr (hW.pos_of_pos hu)) (hW.pos_of_pos hu)]
  have hh0 : h0 u = K u - r * W u * W u / rightDeriv W u := by
    field_simp [hW'_ne] at hprod ⊢; linarith
  rw [hY.integral_expNeg_firstUpCrossing_skorokhodReflect_eq hu hr]
  simp_rw [show ∀ ω, firstUpCrossing (fun t ↦ z + -L t ω) u =
      firstDownCrossing (fun t ↦ (u - z) + L t ω) 0 from fun ω ↦ by
        rw [firstUpCrossing_add_const, firstUpCrossing_neg_eq_firstDownCrossing,
          firstDownCrossing_add_const, zero_sub],
    show ∀ ω, firstDownCrossing (fun t ↦ z + -L t ω) 0 =
      firstUpCrossing (fun t ↦ (u - z) + L t ω) u from fun ω ↦ by
        rw [firstDownCrossing_add_const, firstDownCrossing_neg_eq_firstUpCrossing,
          firstUpCrossing_add_const]; congr 1; ring]
  rw [hW.lower_exit (sub_nonneg.mpr hzu) (by linarith) hu,
    hW.upper_exit (sub_nonneg.mpr hzu) (by linarith) hu]
  change K (u - z) - K u / W u * W (u - z) + W (u - z) / W u * h0 u = _
  rw [hh0]; field_simp [(hW.pos_of_pos hu).ne', hW'_ne]; ring

end PistoriusReflectedExit

/-! ### Section 5: Expected Reflected Exit Times (`r ↓ 0`) and Concrete Witnesses -/

section ExpectedExitTimesAndWitnesses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {r : ℝ}

/-- **Expected inventory reflected exit time as `r ↓ 0`**. -/
theorem expected_inventory_exit_time_of_twoSidedExit (hL : IsLevyProcess P L)
    {W : ℝ → ℝ → ℝ} {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : 0 < u)
    (hExit : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasTwoSidedExitFormulas P L r (W r))
    (hWbar_z : Tendsto (fun r ↦ scaleFunctionBar (W r) z) (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) z)))
    (hWbar_u : Tendsto (fun r ↦ scaleFunctionBar (W r) u) (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) u))) :
    let τ : Ω → ℝ≥0∞ := fun ω ↦ firstUpCrossing (skorokhodReflect z (L · ω)) u
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω ↦ (τ ω).toReal) P ∧
      ∫ ω, (τ ω).toReal ∂P = scaleFunctionBar (W 0) u - scaleFunctionBar (W 0) z := by
  have hP := hL.isProbabilityMeasure
  refine ae_ne_top_and_integral_eq_of_tendsto_one_sub_expNeg_div
    (hL.measurable_firstUpCrossing_skorokhodReflect z u)
    ((tendsto_one_sub_scaleFunctionK_div_nhdsGT hWbar_z hWbar_u).congr' ?_)
  filter_upwards [hExit, self_mem_nhdsWithin] with r hr hpos
  rw [pistorius_inventory_exit_laplace hL hr hpos hz hzu hu]

/-- **Expected storage reflected exit time as `r ↓ 0`**. -/
theorem expected_storage_exit_time_of_twoSidedExit (hL : IsLevyProcess P L)
    {W : ℝ → ℝ → ℝ} {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : 0 < u)
    (hExit : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasTwoSidedExitFormulas P L r (W r))
    (hW_uz : Tendsto (fun r ↦ W r (u - z)) (𝓝[>] 0) (𝓝 (W 0 (u - z))))
    (hW_u : Tendsto (fun r ↦ W r u) (𝓝[>] 0) (𝓝 (W 0 u)))
    (hW'_u : Tendsto (fun r ↦ rightDeriv (W r) u) (𝓝[>] 0) (𝓝 (rightDeriv (W 0) u)))
    (hW'_ne : rightDeriv (W 0) u ≠ 0)
    (hWbar_uz : Tendsto (fun r ↦ scaleFunctionBar (W r) (u - z))
      (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) (u - z)))) :
    let τ : Ω → ℝ≥0∞ := fun ω ↦ firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω ↦ (τ ω).toReal) P ∧
      ∫ ω, (τ ω).toReal ∂P =
        W 0 (u - z) * (W 0 u / rightDeriv (W 0) u) - scaleFunctionBar (W 0) (u - z) := by
  have hP := hL.isProbabilityMeasure
  refine ae_ne_top_and_integral_eq_of_tendsto_one_sub_expNeg_div
    ((isLevyProcess_neg hL).measurable_firstUpCrossing_skorokhodReflect z u)
    ((tendsto_one_sub_pistoriusStorage_div_nhdsGT hW_uz hW_u hW'_u hW'_ne hWbar_uz).congr' ?_)
  filter_upwards [hExit, self_mem_nhdsWithin] with r hr hpos
  rw [pistorius_storage_exit_laplace hL hr hpos hz hzu hu]

/-- **Positive witness (unit linear drift)**: `W(y) = exp(r y) 1_{[0, ∞)}(y)` satisfies
`HasTwoSidedExitFormulas` for `L t _ = t` on `[Nontrivial]` `(Bool, Measure.dirac true)`. -/
theorem hasTwoSidedExitFormulas_linearDrift_witness {r : ℝ} (hr : 0 ≤ r) :
    HasTwoSidedExitFormulas (Measure.dirac true) (fun t (_ : Bool) ↦ t) r
      (fun y ↦ if 0 ≤ y then Real.exp (r * y) else 0) := by
  have hK (x : ℝ) (hx : 0 ≤ x) :
      scaleFunctionK r (fun y ↦ if 0 ≤ y then Real.exp (r * y) else 0) x = Real.exp (r * x) := by
    rcases eq_or_lt_of_le hr with rfl | hrp; · simp
    rw [scaleFunctionK_def, scaleFunctionBar_def,
      intervalIntegral.integral_congr (g := fun y ↦ Real.exp (r * y))
        (fun y hy ↦ by rw [uIcc_of_le hx] at hy; simp [hy.1]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.exp (r * t) / r)
        (fun y _ ↦ by
          convert (((by simpa using (hasDerivAt_id y).const_mul r :
            HasDerivAt (fun t : ℝ ↦ r * t) r y).exp).div_const r) using 1; field_simp [hrp.ne'])
        ((by fun_prop : Continuous fun t ↦ Real.exp (r * t)).intervalIntegrable 0 x)]
    simp only [mul_zero, Real.exp_zero]; field_simp [hrp.ne']; ring
  have hdn (z : ℝ) (hz : 0 ≤ z) : firstDownCrossing (fun t ↦ z + t) 0 = ⊤ := by
    rw [firstDownCrossing_apply, firstUpCrossing_apply, sInf_eq_top]
    rintro _ ⟨t, ht, rfl⟩; simp only [mem_ofPred_eq] at ht; linarith [NNReal.coe_nonneg t]
  have hup {z u : ℝ} (hzu : z ≤ u) :
      firstUpCrossing (fun t ↦ z + t) u = ENNReal.ofReal (u - z) := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      (le_sInf fun _ ⟨t, ht, hrfl⟩ ↦ by
        simp only [mem_ofPred_eq] at ht
        rw [← hrfl, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hzu), ENNReal.coe_le_coe]
        change u - z ≤ (t : ℝ); linarith)
    let t' : ℝ≥0 := ⟨u - z + (ε : ℝ), add_nonneg (sub_nonneg.mpr hzu) ε.val_nonneg⟩
    refine (show firstUpCrossing (fun t ↦ z + t) u ≤ (t' : ℝ≥0∞) by
      rw [firstUpCrossing_apply]; exact sInf_le ⟨t', by
        change u < z + (u - z + (ε : ℝ)); linarith [NNReal.coe_pos.mpr hε], rfl⟩).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := ε),
      ← ENNReal.ofReal_add (sub_nonneg.mpr hzu) (NNReal.coe_nonneg ε)]; rfl
  refine ⟨hr, fun _ hu ↦ by simp [hu.le, Real.exp_pos],
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (r * y)).continuousOn.congr
      (fun _ hx ↦ ite_eq_left hx), fun z u hz hzu _ ↦ ?_, fun z u hz hzu hu ↦ ?_⟩
  · simp only [integral_dirac, hup hzu, hdn z hz, ENNReal.ofReal_lt_top, ↓reduceIte]
    rw [← ENNReal.ofReal_mul hr, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hr (sub_nonneg.mpr hzu)),
      ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_mk]
    simp only [hz, hz.trans hzu, ↓reduceIte, ← Real.exp_sub]; congr 1; ring
  · simp only [integral_dirac, hup hzu, hdn z hz, not_top_lt, ↓reduceIte, hK z hz, hK u hu.le,
      hz, hu.le, div_self (Real.exp_pos _).ne', one_mul, sub_self]

/-- **Negative witness**: the zero function never satisfies `HasTwoSidedExitFormulas`. -/
theorem not_hasTwoSidedExitFormulas_zero : ¬ HasTwoSidedExitFormulas P L r (fun _ ↦ 0) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.pos_of_pos zero_lt_one)

private lemma not_measurableSet_singleton_true_levyFiltration :
    ¬ MeasurableSet[levyFiltration (fun (t : ℝ) (b : Bool) ↦
      if t < 1 then 0 else if b then 1 else 0) (1 / 2)] {true} := by
  rintro ⟨U, _, hU⟩
  have htf : (fun s : Icc (0 : ℝ) (1 / 2) ↦ if s.val < 1 then (0 : ℝ) else if true then 1 else 0) =
      (fun s ↦ if s.val < 1 then 0 else if false then 1 else 0) :=
    funext fun s ↦ by simp [show s.val < 1 by linarith [s.property.2]]
  exact Bool.false_ne_true ((Set.ext_iff.mp hU false).mp
    (by simp only [mem_preimage]; rw [← htf]; exact (Set.ext_iff.mp hU true).mpr rfl))

/-- **Negative witness**: an anticipating time on `[Nontrivial]` `Bool` is not a right stopping
time. -/
theorem not_isRightStoppingTime_witness :
    ¬ IsRightStoppingTime (fun (t : ℝ) (b : Bool) ↦ if t < 1 then 0 else if b then 1 else 0)
      (fun b ↦ if b then 0 else ⊤) := fun h ↦
  not_measurableSet_singleton_true_levyFiltration <| by
    convert h (t := 1 / 2) (by norm_num) using 1; ext b; cases b <;> simp

/-- **Negative witness**: a future event on `[Nontrivial]` `Bool` is not pre-`τ` measurable even
for the constant stopping time `τ = 0`. -/
theorem not_isPreStoppingEvent_witness :
    ¬ IsPreStoppingEvent (fun (t : ℝ) (b : Bool) ↦ if t < 1 then 0 else if b then 1 else 0)
      (fun _ ↦ 0) {true} := fun h ↦
  not_measurableSet_singleton_true_levyFiltration <| by
    convert h (t := 1 / 2) (by norm_num) using 1; ext b; cases b <;> simp

end ExpectedExitTimesAndWitnesses

end ProbabilityTheory
