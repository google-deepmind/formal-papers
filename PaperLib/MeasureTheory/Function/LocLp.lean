/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Locally $L^p$ Fréchet Spaces on Time Axes

This module defines an axiomatized time axis `MeasureTheory.TimeAxis T` (encompassing both
two-sided time $\mathbb{R}$ and one-sided time $\mathbb{R}_{\ge 0}$ equipped with Lebesgue
measure) and the locally $L^p$ space `MeasureTheory.LocLp E p T` ($1 \le p < \infty$) of
almost-everywhere equivalence classes of strongly measurable functions $f \colon T \to E$
whose restriction to every symmetric box $\mathbb{T}_\ell = \{t \in T \mid |t| \le \ell\}$
($\ell > 0$) has finite $L^p$ norm.

## Main definitions

* `MeasureTheory.TimeAxis`: ordered additive topological Borel time axis embedded closedly into
  $\mathbb{R}$ (instantiated on `ℝ` and `NNReal`), carrying Lebesgue measure
  `TimeAxis.measure` and compact boxes `TimeAxis.box ℓ`.
* `MeasureTheory.LocLp E p T`: the additive subgroup (and $\mathbb{R}$-submodule) of
  `T →ₘ[TimeAxis.measure] E` consisting of functions locally in $L^p$ for $1 \le p < \infty$,
  equipped with the family of seminorms `LocLp.seminorm ℓ f`, the Fréchet metric
  `dist f g = ⨆ n : ℕ, min (seminorm (n + 1) (f - g)) (1 / (n + 1))`, and completeness
  when `E` is complete.
* `MeasureTheory.LocLp.intervalIntegral`: the Bochner integral $\int_a^b f(s)\,ds$ on compact
  intervals $[a, b] \subseteq T$, together with Hölder bounds in terms of `LocLp.seminorm` and
  continuity of primitives.

## References

* David Cheban, *The Integration of Stepanov Remotely Almost Periodic Functions*,
  arXiv:2603.07503 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Time axes (`ℝ` and `ℝ≥0`) -/

/-- A continuous time axis `T` (such as $\mathbb{R}$ or $\mathbb{R}_{\ge 0}$) embedded as a closed
additive submonoid of $\mathbb{R}$ containing $[0, \infty)$. -/
class TimeAxis (T : Type*) extends AddCommMonoid T, LinearOrder T, AddLeftMono T,
    TopologicalSpace T, ContinuousAdd T, OrderTopology T, FirstCountableTopology T,
    MeasurableSpace T, BorelSpace T where
  /-- Canonical order-preserving additive embedding into $\mathbb{R}$. -/
  toReal : T → ℝ
  toReal_zero : toReal 0 = 0
  toReal_add : ∀ s t : T, toReal (s + t) = toReal s + toReal t
  toReal_strictMono : StrictMono toReal
  isClosedEmbedding_toReal : IsClosedEmbedding toReal
  surj_nonneg : ∀ r : ℝ, 0 ≤ r → ∃ t : T, toReal t = r
  twoSided_or_nonneg : (∀ r : ℝ, ∃ t : T, toReal t = r) ∨ (∀ t : T, 0 ≤ toReal t)

namespace TimeAxis

section Basic

/-- Lebesgue measure on the time axis `T`, obtained by pulling back `volume` along `toReal`. -/
noncomputable def measure (T : Type*) [TimeAxis T] : Measure T :=
  Measure.comap toReal volume

/-- The bounded interval $\mathbb{T}_\ell = \{t \in T \mid |\mathrm{toReal}(t)| \le \ell\}$,
which equals $[-\ell, \ell]$ on $\mathbb{R}$ and $[0, \ell]$ on $\mathbb{R}_{\ge 0}$. -/
def box (T : Type*) [TimeAxis T] (ℓ : ℝ) : Set T :=
  {t : T | |toReal t| ≤ ℓ}

variable {T : Type*} [TimeAxis T]

lemma toReal_injective : Function.Injective (toReal (T := T)) :=
  toReal_strictMono.injective

@[simp]
lemma toReal_le_toReal {s t : T} : toReal s ≤ toReal t ↔ s ≤ t :=
  toReal_strictMono.le_iff_le

@[simp]
lemma toReal_lt_toReal {s t : T} : toReal s < toReal t ↔ s < t :=
  toReal_strictMono.lt_iff_lt

@[simp]
lemma toReal_eq_zero {t : T} : toReal t = 0 ↔ t = 0 := by
  rw [← toReal_zero (T := T)]
  exact toReal_injective.eq_iff

lemma measurableEmbedding_toReal : MeasurableEmbedding (toReal (T := T)) :=
  isClosedEmbedding_toReal.measurableEmbedding

lemma measure_apply {s : Set T} (hs : MeasurableSet s) :
    measure T s = volume (toReal '' s) :=
  Measure.comap_apply toReal toReal_injective measurableEmbedding_toReal.measurableSet_image'
    volume hs

@[simp]
lemma mem_box {ℓ : ℝ} {t : T} : t ∈ box T ℓ ↔ |toReal t| ≤ ℓ :=
  Iff.rfl

lemma measurableSet_box (ℓ : ℝ) : MeasurableSet (box T ℓ) :=
  isClosed_le (continuous_abs.comp isClosedEmbedding_toReal.continuous) continuous_const
    |>.measurableSet

lemma box_mono {ℓ₁ ℓ₂ : ℝ} (h : ℓ₁ ≤ ℓ₂) : box T ℓ₁ ⊆ box T ℓ₂ :=
  fun _ ht ↦ le_trans ht h

lemma iUnion_box_nat : (⋃ n : ℕ, box T (n + 1 : ℝ)) = univ := by
  ext t
  simp only [mem_iUnion, mem_box, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge |toReal t|
  exact ⟨n, hn.trans (by linarith)⟩

lemma toReal_image_box_subset (ℓ : ℝ) :
    toReal '' box T ℓ ⊆ Icc (-max ℓ 0) (max ℓ 0) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_box, abs_le] at ht
  refine ⟨?_, ht.2.trans (le_max_left ℓ 0)⟩
  have h1 : -max ℓ 0 ≤ -ℓ := neg_le_neg (le_max_left ℓ 0)
  exact h1.trans ht.1

lemma measure_box_lt_top (ℓ : ℝ) : measure T (box T ℓ) < ∞ := by
  rw [measure_apply (measurableSet_box ℓ)]
  refine lt_of_le_of_lt (measure_mono (toReal_image_box_subset ℓ)) ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

lemma isCompact_box (ℓ : ℝ) : IsCompact (box T ℓ) := by
  have hsub : box T ℓ ⊆ toReal ⁻¹' Icc (-max ℓ 0) (max ℓ 0) := by
    intro t ht
    exact toReal_image_box_subset ℓ ⟨t, ht, rfl⟩
  refine (isClosedEmbedding_toReal.isCompact_preimage isCompact_Icc).of_isClosed_subset ?_ hsub
  exact isClosed_le (continuous_abs.comp isClosedEmbedding_toReal.continuous) continuous_const

instance instSigmaFiniteMeasure : SigmaFinite (measure T) := by
  refine ⟨⟨fun n ↦ box T (n + 1 : ℝ), fun _ ↦ mem_univ _, ?_, iUnion_box_nat⟩⟩
  intro n
  exact measure_box_lt_top (n + 1 : ℝ)

lemma toReal_image_Icc {a b : T} (_hab : a ≤ b) :
    toReal '' Icc a b = Icc (toReal a) (toReal b) := by
  ext r
  simp only [mem_image, mem_Icc]
  refine ⟨?_, fun ⟨hra, hrb⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    exact ⟨toReal_le_toReal.mpr hat, toReal_le_toReal.mpr htb⟩
  · rcases twoSided_or_nonneg (T := T) with h2 | hpos
    · obtain ⟨t, rfl⟩ := h2 r
      exact ⟨t, ⟨toReal_le_toReal.mp hra, toReal_le_toReal.mp hrb⟩, rfl⟩
    · have hr0 : 0 ≤ r := (hpos a).trans hra
      obtain ⟨t, rfl⟩ := surj_nonneg (T := T) r hr0
      exact ⟨t, ⟨toReal_le_toReal.mp hra, toReal_le_toReal.mp hrb⟩, rfl⟩

lemma measure_Icc {a b : T} (hab : a ≤ b) :
    measure T (Icc a b) = ENNReal.ofReal (toReal b - toReal a) := by
  rw [measure_apply measurableSet_Icc, toReal_image_Icc hab, Real.volume_Icc]

lemma measure_singleton (a : T) : measure T {a} = 0 := by
  rw [measure_apply (measurableSet_singleton a), image_singleton, Real.volume_singleton]

lemma box_subset_Icc (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ a b : T, a ≤ b ∧ box T ℓ ⊆ Icc a b := by
  obtain ⟨b, hb⟩ := surj_nonneg (T := T) ℓ hℓ
  rcases twoSided_or_nonneg (T := T) with h2 | hpos
  · obtain ⟨a, ha⟩ := h2 (-ℓ)
    refine ⟨a, b, toReal_le_toReal.mp (by linarith), fun t ht ↦ ?_⟩
    rw [mem_box, abs_le] at ht
    exact ⟨toReal_le_toReal.mp (ha.symm ▸ ht.1), toReal_le_toReal.mp (hb.symm ▸ ht.2)⟩
  · refine ⟨0, b, toReal_le_toReal.mp (by rw [toReal_zero, hb]; exact hℓ), fun t ht ↦ ?_⟩
    rw [mem_box, abs_le] at ht
    refine ⟨toReal_le_toReal.mp ?_, toReal_le_toReal.mp (hb.symm ▸ ht.2)⟩
    rw [toReal_zero]
    exact hpos t

lemma Icc_subset_box {a b : T} (_hab : a ≤ b) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ Icc a b ⊆ box T ℓ := by
  refine ⟨max |toReal a| |toReal b| + 1, by positivity, fun t ⟨hat, htb⟩ ↦ ?_⟩
  rw [mem_box, abs_le]
  have ha : -|toReal a| ≤ toReal t := (neg_abs_le _).trans (toReal_le_toReal.mpr hat)
  have hb : toReal t ≤ |toReal b| := (toReal_le_toReal.mpr htb).trans (le_abs_self _)
  constructor
  · have := le_max_left |toReal a| |toReal b|
    linarith
  · have := le_max_right |toReal a| |toReal b|
    linarith

lemma map_restrict_Icc_add {a b : T} (hab : a ≤ b) (h : T) :
    ((measure T).restrict (Icc a b)).map (· + h) =
      (measure T).restrict (Icc (a + h) (b + h)) := by
  have hmeas_add : Measurable (fun t : T ↦ t + h) :=
    (continuous_id.add continuous_const).measurable
  ext s hs
  rw [Measure.map_apply hmeas_add hs,
    Measure.restrict_apply (hmeas_add hs), Measure.restrict_apply hs,
    measure_apply ((hmeas_add hs).inter measurableSet_Icc),
    measure_apply (hs.inter measurableSet_Icc)]
  have himg : toReal '' (((· + h) ⁻¹' s) ∩ Icc a b) =
      ((· + toReal h) ⁻¹' (toReal '' s)) ∩ Icc (toReal a) (toReal b) := by
    ext r
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨hth, hat, htb⟩, rfl⟩
      refine ⟨⟨t + h, hth, toReal_add t h⟩, toReal_le_toReal.mpr hat, toReal_le_toReal.mpr htb⟩
    · rintro ⟨⟨u, hu, hur⟩, hra, hrb⟩
      have hr_mem : r ∈ toReal '' Icc a b := by
        rw [toReal_image_Icc hab]
        exact ⟨hra, hrb⟩
      obtain ⟨t, htIcc, rfl⟩ := hr_mem
      have htu : toReal (t + h) = toReal u := by rw [toReal_add, hur]
      have h_eq : t + h = u := toReal_injective htu
      refine ⟨t, ⟨?_, htIcc⟩, rfl⟩
      rw [h_eq]
      exact hu
  rw [himg]
  have hvol : volume (((· + toReal h) ⁻¹' (toReal '' s)) ∩ Icc (toReal a) (toReal b)) =
      volume ((toReal '' s) ∩ Icc (toReal a + toReal h) (toReal b + toReal h)) := by
    have hmap : Measure.map (fun r : ℝ ↦ r + toReal h) volume = volume :=
      map_add_right_eq_self volume (toReal h)
    have hms : MeasurableSet (toReal '' s) :=
      measurableEmbedding_toReal.measurableSet_image.mpr hs
    have hpre :
        (· + toReal h) ⁻¹' ((toReal '' s) ∩ Icc (toReal a + toReal h) (toReal b + toReal h)) =
        ((· + toReal h) ⁻¹' (toReal '' s)) ∩ Icc (toReal a) (toReal b) := by
      ext r
      simp [mem_Icc]
    rw [← hpre, ← Measure.map_apply (measurable_add_const (toReal h))
      (hms.inter measurableSet_Icc), hmap]
  rw [hvol]
  congr 1
  ext r
  simp only [mem_image, mem_inter_iff, mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu, rfl⟩, ha, hb⟩
    refine ⟨u, ⟨hu, ?_, ?_⟩, rfl⟩
    · exact toReal_le_toReal.mp (by rw [toReal_add]; exact ha)
    · exact toReal_le_toReal.mp (by rw [toReal_add]; exact hb)
  · rintro ⟨u, ⟨hu, ha, hb⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_, ?_⟩
    · rw [← toReal_add]; exact toReal_le_toReal.mpr ha
    · rw [← toReal_add]; exact toReal_le_toReal.mpr hb

end Basic

noncomputable instance instTimeAxisReal : TimeAxis ℝ where
  toReal := id
  toReal_zero := rfl
  toReal_add _ _ := rfl
  toReal_strictMono := strictMono_id
  isClosedEmbedding_toReal := IsClosedEmbedding.id
  surj_nonneg r _ := ⟨r, rfl⟩
  twoSided_or_nonneg := Or.inl fun r ↦ ⟨r, rfl⟩

noncomputable instance instTimeAxisNNReal : TimeAxis ℝ≥0 where
  toReal := NNReal.toReal
  toReal_zero := rfl
  toReal_add _ _ := rfl
  toReal_strictMono _ _ h := h
  isClosedEmbedding_toReal := NNReal.isClosedEmbedding_coe
  surj_nonneg r hr := ⟨⟨r, hr⟩, rfl⟩
  twoSided_or_nonneg := Or.inr NNReal.coe_nonneg

end TimeAxis

/-! ### Locally $L^p$ space `LocLp E p T` -/

section LocLp

variable (E : Type*) [NormedAddCommGroup E] (p : ℝ) [Fact (1 ≤ p)] (T : Type*) [TimeAxis T]

/-- The additive subgroup of `T →ₘ[TimeAxis.measure T] E` consisting of equivalence classes of
strongly measurable functions whose restriction to every bounded box `TimeAxis.box T ℓ` ($\ell > 0$)
belongs to $L^p$. -/
def LocLp : AddSubgroup (T →ₘ[TimeAxis.measure T] E) where
  carrier := {f | ∀ ℓ : ℝ, 0 < ℓ →
    eLpNorm f (ENNReal.ofReal p) ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) < ∞}
  zero_mem' ℓ _ := by
    rw [eLpNorm_congr_ae (μ := (TimeAxis.measure T).restrict (TimeAxis.box T ℓ))
      (ae_restrict_of_ae AEEqFun.coeFn_zero), eLpNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg ℓ hℓ := by
    rw [eLpNorm_congr_ae (μ := (TimeAxis.measure T).restrict (TimeAxis.box T ℓ))
      (ae_restrict_of_ae (AEEqFun.coeFn_add f g))]
    exact eLpNorm_add_lt_top (hf ℓ hℓ) (hg ℓ hℓ)
  neg_mem' {f} hf ℓ hℓ := by
    rw [eLpNorm_congr_ae (μ := (TimeAxis.measure T).restrict (TimeAxis.box T ℓ))
      (ae_restrict_of_ae (AEEqFun.coeFn_neg f)), eLpNorm_neg]
    exact hf ℓ hℓ

end LocLp

namespace LocLp

section SeminormAndMetric

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

lemma one_le_ofReal_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
  ENNReal.one_le_ofReal.mpr Fact.out

lemma p_pos : 0 < p :=
  zero_lt_one.trans_le Fact.out

/-- Restriction of `f : LocLp E p T` to the box `TimeAxis.box T ℓ` ($\ell > 0$) as an element of
`Lp E (ENNReal.ofReal p) ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ))`. -/
noncomputable def restrictBox (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) :
    Lp E (ENNReal.ofReal p) ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) :=
  ⟨AEEqFun.mk (f.val : T → E) f.val.aestronglyMeasurable.restrict, by
    have : IsFiniteMeasure ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact TimeAxis.measure_box_lt_top ℓ⟩
    rw [← AddSubgroup.mem_carrier, Lp, mem_ofPred_eq, inhmgELpNorm_aeeqFun,
      ← memLp_iff, memLp_iff_eLpNorm_of_isFiniteMeasure]
    exact f.property ℓ hℓ⟩

omit [Fact (1 ≤ p)] in
lemma coeFn_restrictBox (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) :
    (restrictBox ℓ hℓ f : T → E) =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T ℓ)]
      (f.val : T → E) :=
  AEEqFun.coeFn_mk (f.val : T → E) f.val.aestronglyMeasurable.restrict

/-- The $L^p(\mathbb{T}_\ell)$ seminorm $\|f\|_{\ell, p}$ on `LocLp E p T` for $\ell > 0$. -/
noncomputable def seminorm (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) : ℝ :=
  ‖restrictBox ℓ hℓ f‖

omit [Fact (1 ≤ p)] in
/-- Definitional equality for `LocLp.seminorm`. -/
lemma seminorm_def (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) :
    seminorm ℓ hℓ f = ‖restrictBox ℓ hℓ f‖ := rfl

lemma seminorm_nonneg (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) :
    0 ≤ seminorm ℓ hℓ f := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  exact norm_nonneg (restrictBox ℓ hℓ f)

omit [Fact (1 ≤ p)] in
@[simp]
lemma seminorm_zero (ℓ : ℝ) (hℓ : 0 < ℓ) :
    seminorm ℓ hℓ (0 : LocLp E p T) = 0 := by
  have : restrictBox ℓ hℓ (0 : LocLp E p T) = 0 := by
    ext1
    exact ((coeFn_restrictBox ℓ hℓ 0).trans
      (ae_restrict_of_ae AEEqFun.coeFn_zero)).trans (Lp.coeFn_zero _ _ _).symm
  simp [seminorm, this]

omit [Fact (1 ≤ p)] in
lemma seminorm_neg (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) :
    seminorm ℓ hℓ (-f) = seminorm ℓ hℓ f := by
  have hneg : restrictBox ℓ hℓ (-f) = -restrictBox ℓ hℓ f := by
    ext1
    filter_upwards [coeFn_restrictBox ℓ hℓ (-f), Lp.coeFn_neg (restrictBox ℓ hℓ f),
      coeFn_restrictBox ℓ hℓ f, ae_restrict_of_ae (AEEqFun.coeFn_neg f.val)] with t ht1 ht2 ht3 ht4
    rw [ht1, ht2, Pi.neg_apply, ht3]
    change (-f.val : T →ₘ[TimeAxis.measure T] E) t = -f.val t
    rw [ht4, Pi.neg_apply]
  simp [seminorm, hneg]

lemma seminorm_add_le (ℓ : ℝ) (hℓ : 0 < ℓ) (f g : LocLp E p T) :
    seminorm ℓ hℓ (f + g) ≤ seminorm ℓ hℓ f + seminorm ℓ hℓ g := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  have hadd : restrictBox ℓ hℓ (f + g) = restrictBox ℓ hℓ f + restrictBox ℓ hℓ g := by
    ext1
    filter_upwards [coeFn_restrictBox ℓ hℓ (f + g),
      Lp.coeFn_add (restrictBox ℓ hℓ f) (restrictBox ℓ hℓ g),
      coeFn_restrictBox ℓ hℓ f, coeFn_restrictBox ℓ hℓ g,
      ae_restrict_of_ae (AEEqFun.coeFn_add f.val g.val)] with t ht1 ht2 ht3 ht4 ht5
    rw [ht1, ht2, Pi.add_apply, ht3, ht4]
    change (f.val + g.val : T →ₘ[TimeAxis.measure T] E) t = f.val t + g.val t
    rw [ht5, Pi.add_apply]
  simp only [seminorm, hadd]
  exact norm_add_le _ _

lemma seminorm_sub_le (ℓ : ℝ) (hℓ : 0 < ℓ) (f g : LocLp E p T) :
    seminorm ℓ hℓ (f - g) ≤ seminorm ℓ hℓ f + seminorm ℓ hℓ g := by
  rw [sub_eq_add_neg]
  exact (seminorm_add_le ℓ hℓ f (-g)).trans_eq (by rw [seminorm_neg])

lemma seminorm_mono {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hle : ℓ₁ ≤ ℓ₂)
    (f : LocLp E p T) :
    seminorm ℓ₁ hℓ₁ f ≤ seminorm ℓ₂ hℓ₂ f := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  have hf₂ : eLpNorm f.val (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ₂)) < ∞ := f.property ℓ₂ hℓ₂
  dsimp only [seminorm]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictBox ℓ₁ hℓ₁ f),
    eLpNorm_congr_ae (coeFn_restrictBox ℓ₂ hℓ₂ f)]
  refine ENNReal.toReal_mono hf₂.ne ?_
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (TimeAxis.box_mono hle) le_rfl)

lemma seminorm_eq_zero_iff (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) :
    seminorm ℓ hℓ f = 0 ↔
      f.val =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T ℓ)] 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  simp only [seminorm, norm_eq_zero, Lp.ext_iff]
  refine ⟨fun h ↦ (coeFn_restrictBox ℓ hℓ f).symm.trans (h.trans (Lp.coeFn_zero _ _ _)),
    fun h ↦ ((coeFn_restrictBox ℓ hℓ f).trans h).trans (Lp.coeFn_zero _ _ _).symm⟩

/-- Fréchet metric on `LocLp E p T` inducing convergence in $L^p(\mathbb{T}_\ell)$ for all
$\ell > 0$. -/
noncomputable def frechetDist (f g : LocLp E p T) : ℝ :=
  ⨆ n : ℕ, min (seminorm (n + 1 : ℝ) (by positivity) (f - g)) (1 / (n + 1 : ℝ))

omit [Fact (1 ≤ p)] in
/-- Definitional equality for `LocLp.frechetDist`. -/
lemma frechetDist_def (f g : LocLp E p T) :
    frechetDist f g =
      ⨆ n : ℕ, min (seminorm (n + 1 : ℝ) (by positivity) (f - g)) (1 / (n + 1 : ℝ)) := rfl

omit [Fact (1 ≤ p)] in
@[simp]
lemma frechetDist_sub_zero (f g : LocLp E p T) :
    frechetDist (f - g) 0 = frechetDist f g := by
  simp [frechetDist]

omit [Fact (1 ≤ p)] in
lemma frechetDist_bddAbove (f g : LocLp E p T) :
    BddAbove (range fun n : ℕ ↦
      min (seminorm (n + 1 : ℝ) (by positivity) (f - g)) (1 / (n + 1 : ℝ))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine (min_le_right _ _).trans ?_
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact div_le_one (by positivity) |>.mpr hn

lemma frechetDist_nonneg (f g : LocLp E p T) : 0 ≤ frechetDist f g := by
  refine le_csSup_of_le (frechetDist_bddAbove f g) ⟨0, rfl⟩ ?_
  exact le_min (seminorm_nonneg _ _ _) (by positivity)

lemma frechetDist_self (f : LocLp E p T) : frechetDist f f = 0 := by
  refine le_antisymm ?_ (frechetDist_nonneg f f)
  refine ciSup_le fun n ↦ ?_
  simp only [sub_self, seminorm_zero]
  exact min_le_left _ _

omit [Fact (1 ≤ p)] in
lemma frechetDist_comm (f g : LocLp E p T) : frechetDist f g = frechetDist g f := by
  simp only [frechetDist]
  congr 1 with n
  have hsub : f - g = -(g - f) := (neg_sub g f).symm
  rw [hsub, seminorm_neg]

lemma frechetDist_triangle (f g h : LocLp E p T) :
    frechetDist f h ≤ frechetDist f g + frechetDist g h := by
  refine ciSup_le fun n ↦ ?_
  have htri : seminorm (n + 1 : ℝ) (by positivity) (f - h) ≤
      seminorm (n + 1 : ℝ) (by positivity) (f - g) +
        seminorm (n + 1 : ℝ) (by positivity) (g - h) := by
    have : f - h = (f - g) + (g - h) := (sub_add_sub_cancel f g h).symm
    rw [this]
    exact seminorm_add_le _ _ _ _
  have h1 : min (seminorm (n + 1 : ℝ) (by positivity) (f - g)) (1 / (n + 1 : ℝ)) ≤
      frechetDist f g :=
    le_ciSup (frechetDist_bddAbove f g) n
  have h2 : min (seminorm (n + 1 : ℝ) (by positivity) (g - h)) (1 / (n + 1 : ℝ)) ≤
      frechetDist g h :=
    le_ciSup (frechetDist_bddAbove g h) n
  rcases le_total (seminorm (n + 1 : ℝ) (by positivity) (f - g)) (1 / (n + 1 : ℝ)) with ha | ha
  · rcases le_total (seminorm (n + 1 : ℝ) (by positivity) (g - h)) (1 / (n + 1 : ℝ)) with hb | hb
    · rw [min_eq_left ha] at h1
      rw [min_eq_left hb] at h2
      exact (min_le_left _ _).trans (htri.trans (add_le_add h1 h2))
    · rw [min_eq_right hb] at h2
      exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (frechetDist_nonneg f g) h2)
  · rw [min_eq_right ha] at h1
    exact (min_le_right _ _).trans (le_add_of_le_of_nonneg h1 (frechetDist_nonneg g h))

lemma eq_of_frechetDist_eq_zero {f g : LocLp E p T} (h : frechetDist f g = 0) : f = g := by
  have hzero : ∀ n : ℕ, seminorm (n + 1 : ℝ) (by positivity) (f - g) = 0 := by
    intro n
    have hle : min (seminorm (n + 1 : ℝ) (by positivity) (f - g)) (1 / (n + 1 : ℝ)) ≤ 0 :=
      (le_ciSup (frechetDist_bddAbove f g) n).trans_eq h
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    by_cases hm : seminorm (n + 1 : ℝ) (by positivity) (f - g) ≤ 1 / (n + 1 : ℝ)
    · rw [min_eq_left hm] at hle
      exact le_antisymm hle (seminorm_nonneg _ _ _)
    · rw [min_eq_right (le_of_not_ge hm)] at hle
      linarith
  have hae : (f - g).val =ᵐ[TimeAxis.measure T] (0 : T → E) := by
    rw [Filter.EventuallyEq, ae_iff, ← inter_univ {a | ¬ (f - g).val a = (0 : T → E) a},
      ← TimeAxis.iUnion_box_nat, inter_iUnion]
    refine measure_iUnion_null fun n ↦ ?_
    have hbox := (seminorm_eq_zero_iff (n + 1 : ℝ) (by positivity) (f - g)).mp (hzero n)
    rw [Filter.EventuallyEq, ae_iff,
      Measure.restrict_apply₀' (TimeAxis.measurableSet_box _).nullMeasurableSet] at hbox
    exact hbox
  have hae' : (f.val - g.val : T →ₘ[TimeAxis.measure T] E) =ᵐ[TimeAxis.measure T]
      (0 : T →ₘ[TimeAxis.measure T] E) :=
    hae.trans AEEqFun.coeFn_zero.symm
  ext1
  exact sub_eq_zero.mp (AEEqFun.ext hae')

noncomputable instance instMetricSpace : MetricSpace (LocLp E p T) where
  dist := frechetDist
  dist_self := frechetDist_self
  dist_comm := frechetDist_comm
  dist_triangle := frechetDist_triangle
  eq_of_dist_eq_zero := eq_of_frechetDist_eq_zero

/-- Convergence in `LocLp E p T` is equivalent to convergence in the seminorm `seminorm ℓ hℓ`
for every $\ell > 0$. -/
theorem tendsto_iff_forall_seminorm_tendsto {ι : Type*} {l : Filter ι}
    {u : ι → LocLp E p T} {f : LocLp E p T} :
    Tendsto u l (𝓝 f) ↔
      ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), Tendsto (fun i ↦ seminorm ℓ hℓ (u i - f)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun hlim ℓ hℓ ↦ ?_, fun hsem ε hε ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge ℓ
    have hN1 : ℓ ≤ (N + 1 : ℝ) := hN.trans (by linarith)
    set δ := min ε (1 / (N + 1 : ℝ))
    have hδ : 0 < δ := lt_min hε (by positivity)
    filter_upwards [hlim δ hδ] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg _ _ _)]
    have hmin : min (seminorm (N + 1 : ℝ) (by positivity) (u i - f)) (1 / (N + 1 : ℝ)) ≤
        dist (u i) f :=
      le_ciSup (frechetDist_bddAbove (u i) f) N
    have hlt : min (seminorm (N + 1 : ℝ) (by positivity) (u i - f)) (1 / (N + 1 : ℝ)) < δ :=
      hmin.trans_lt hi
    have hnot : ¬ (1 / (N + 1 : ℝ) ≤ seminorm (N + 1 : ℝ) (by positivity) (u i - f)) := by
      intro hge
      rw [min_eq_right hge] at hlt
      exact not_lt_of_ge (min_le_right ε (1 / (N + 1 : ℝ))) hlt
    rw [min_eq_left (le_of_not_ge hnot)] at hlt
    exact (seminorm_mono hℓ (by positivity) hN1 (u i - f)).trans_lt (hlt.trans_le (min_le_left _ _))
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε)
    have hNpos : (0 : ℝ) < N + 1 := by positivity
    have htail : 1 / (N + 1 : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hNpos zero_lt_two]
      have : 2 ≤ N * ε := by
        have := (div_le_iff₀ hε).mp hN
        linarith
      nlinarith
    have hfin : ∀ᶠ i in l, ∀ k ∈ Finset.range (N + 1),
        seminorm (k + 1 : ℝ) (by positivity) (u i - f) < ε / 2 := by
      rw [eventually_all_finset]
      intro k _
      have hk := Metric.tendsto_nhds.mp (hsem (k + 1 : ℝ) (by positivity)) (ε / 2) (half_pos hε)
      filter_upwards [hk] with i hi
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg _ _ _)] at hi
    filter_upwards [hfin] with i hi
    change frechetDist (u i) f < ε
    refine lt_of_le_of_lt (ciSup_le fun n ↦ ?_) (half_lt_self hε)
    by_cases hn : n < N + 1
    · exact (min_le_left _ _).trans (hi n (Finset.mem_range.mpr hn)).le
    · push Not at hn
      have hn_nat : N + 1 ≤ n := hn
      have hn' : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_succ_of_le hn_nat
      have hdiv : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le hNpos hn'
      exact (min_le_right _ _).trans (hdiv.trans htail)

end SeminormAndMetric

/-! ### Completeness of `LocLp E p T` -/

section Completeness

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {p : ℝ} [Fact (1 ≤ p)]
  {T : Type*} [TimeAxis T]

private lemma exists_mem_box (t : T) : ∃ n : ℕ, t ∈ TimeAxis.box T (n + 1 : ℝ) := by
  have ht : t ∈ ⋃ n : ℕ, TimeAxis.box T (n + 1 : ℝ) := by
    rw [TimeAxis.iUnion_box_nat]
    exact mem_univ t
  exact mem_iUnion.mp ht

private noncomputable def patchRaw
    (g : (n : ℕ) → Lp E (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))))
    (t : T) : E :=
  by
    classical
    exact (g (Nat.find (exists_mem_box t)) : T → E) t

omit [CompleteSpace E] [Fact (1 ≤ p)] in
private lemma patchRaw_ae_eq
    (g : (n : ℕ) → Lp E (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))))
    (hcompat : ∀ n m : ℕ, n ≤ m →
      (g m : T → E) =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))]
        (g n : T → E))
    (n : ℕ) :
    patchRaw g =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))] (g n : T → E) := by
  classical
  have hall : ∀ᵐ t ∂(TimeAxis.measure T), ∀ k ∈ Finset.range (n + 1),
      t ∈ TimeAxis.box T (k + 1 : ℝ) → (g n : T → E) t = (g k : T → E) t := by
    rw [eventually_all_finset]
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (ae_restrict_iff' (TimeAxis.measurableSet_box (k + 1 : ℝ))).mp (hcompat k n hkn)
  rw [Filter.EventuallyEq, ae_restrict_iff' (TimeAxis.measurableSet_box (n + 1 : ℝ))]
  filter_upwards [hall] with t ht htn
  have hidx_mem : t ∈ TimeAxis.box T (Nat.find (exists_mem_box t) + 1 : ℝ) :=
    Nat.find_spec (exists_mem_box t)
  have hidx_le : Nat.find (exists_mem_box t) ≤ n := Nat.find_min' (exists_mem_box t) htn
  change (g (Nat.find (exists_mem_box t)) : T → E) t = (g n : T → E) t
  exact (ht _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le)) hidx_mem).symm

omit [CompleteSpace E] [Fact (1 ≤ p)] in
private lemma aestronglyMeasurable_patchRaw
    (g : (n : ℕ) → Lp E (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))))
    (hcompat : ∀ n m : ℕ, n ≤ m →
      (g m : T → E) =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))]
        (g n : T → E)) :
    AEStronglyMeasurable (patchRaw g) (TimeAxis.measure T) := by
  rw [← Measure.restrict_univ (μ := TimeAxis.measure T), ← TimeAxis.iUnion_box_nat,
    aestronglyMeasurable_iUnion_iff]
  intro n
  exact (Lp.aestronglyMeasurable (g n)).congr (patchRaw_ae_eq g hcompat n).symm

omit [CompleteSpace E] [Fact (1 ≤ p)] in
private theorem exists_patchBoxLimits
    (g : (n : ℕ) → Lp E (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))))
    (hcompat : ∀ n m : ℕ, n ≤ m →
      (g m : T → E) =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))]
        (g n : T → E)) :
    ∃ f : LocLp E p T, ∀ n : ℕ,
      (f.val : T → E) =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))]
        (g n : T → E) := by
  refine ⟨⟨AEEqFun.mk (patchRaw g) (aestronglyMeasurable_patchRaw g hcompat), ?_⟩, ?_⟩
  · change AEEqFun.mk (patchRaw g) (aestronglyMeasurable_patchRaw g hcompat) ∈
      (LocLp E p T).carrier
    rw [mem_ofPred_eq]
    intro ℓ hℓ
    obtain ⟨N, hN⟩ := exists_nat_ge ℓ
    have hN1 : ℓ ≤ (N + 1 : ℝ) := hN.trans (by linarith)
    refine lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono (TimeAxis.box_mono hN1)
      le_rfl)) ?_
    have hae : (AEEqFun.mk (patchRaw g) (aestronglyMeasurable_patchRaw g hcompat) : T → E) =ᵐ[
        (TimeAxis.measure T).restrict (TimeAxis.box T (N + 1 : ℝ))] (g N : T → E) :=
      Filter.EventuallyEq.trans
        (ae_restrict_of_ae (AEEqFun.coeFn_mk (patchRaw g)
          (aestronglyMeasurable_patchRaw g hcompat)))
        (patchRaw_ae_eq g hcompat N)
    rw [eLpNorm_congr_ae hae]
    exact Lp.eLpNorm_lt_top (g N)
  · intro n
    exact Filter.EventuallyEq.trans
      (ae_restrict_of_ae (AEEqFun.coeFn_mk (patchRaw g)
        (aestronglyMeasurable_patchRaw g hcompat)))
      (patchRaw_ae_eq g hcompat n)

instance instCompleteSpace : CompleteSpace (LocLp E p T) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_n : ∀ n : ℕ,
      CauchySeq (fun k ↦ restrictBox (n + 1 : ℝ) (by positivity) (u k)) := by
    intro n
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (min ε (1 / (n + 1 : ℝ))) (lt_min hε (by positivity))
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hlt := hN k hk m hm
    rw [dist_eq_norm]
    have hmin : min (seminorm (n + 1 : ℝ) (by positivity) (u k - u m)) (1 / (n + 1 : ℝ)) ≤
        dist (u k) (u m) :=
      le_ciSup (frechetDist_bddAbove (u k) (u m)) n
    have hlt' : min (seminorm (n + 1 : ℝ) (by positivity) (u k - u m)) (1 / (n + 1 : ℝ)) <
        min ε (1 / (n + 1 : ℝ)) :=
      hmin.trans_lt hlt
    have hnot : ¬ (1 / (n + 1 : ℝ) ≤ seminorm (n + 1 : ℝ) (by positivity) (u k - u m)) := by
      intro hge
      rw [min_eq_right hge] at hlt'
      exact not_lt_of_ge (min_le_right ε (1 / (n + 1 : ℝ))) hlt'
    rw [min_eq_left (le_of_not_ge hnot)] at hlt'
    have hsub : restrictBox (n + 1 : ℝ) (by positivity) (u k) -
        restrictBox (n + 1 : ℝ) (by positivity) (u m) =
        restrictBox (n + 1 : ℝ) (by positivity) (u k - u m) := by
      ext1
      filter_upwards [Lp.coeFn_sub (restrictBox _ _ (u k)) (restrictBox _ _ (u m)),
        coeFn_restrictBox (n + 1 : ℝ) (by positivity) (u k),
        coeFn_restrictBox (n + 1 : ℝ) (by positivity) (u m),
        coeFn_restrictBox (n + 1 : ℝ) (by positivity) (u k - u m),
        ae_restrict_of_ae (AEEqFun.coeFn_sub (u k).val (u m).val)] with t h1 h2 h3 h4 h5
      rw [h1]
      simp only [Pi.sub_apply] at h5 ⊢
      rw [h2, h3, h4]
      exact h5.symm
    rw [hsub]
    exact hlt'.trans_le (min_le_left _ _)
  choose g hg using fun n ↦ cauchySeq_tendsto_of_complete (hcauchy_n n)
  have hcompat : ∀ n m : ℕ, n ≤ m →
      (g m : T → E) =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))]
        (g n : T → E) := by
    intro n m hnm
    have hle : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hnm 1
    have hsub : TimeAxis.box T (n + 1 : ℝ) ⊆ TimeAxis.box T (m + 1 : ℝ) := TimeAxis.box_mono hle
    have h1 : Tendsto (fun k ↦ (eLpNorm (((u k).val : T → E) - (g m : T → E)) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ)))).toReal) atTop (𝓝 0) := by
      have hm := tendsto_iff_norm_sub_tendsto_zero.mp (hg m)
      have hb : ∀ k, (eLpNorm (((u k).val : T → E) - (g m : T → E)) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ)))).toReal ≤
          ‖restrictBox (m + 1 : ℝ) (by positivity) (u k) - g m‖ := by
        intro k
        rw [Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        have hae : (((u k).val : T → E) - (g m : T → E)) =ᵐ[(TimeAxis.measure T).restrict
            (TimeAxis.box T (m + 1 : ℝ))]
            ((restrictBox (m + 1 : ℝ) (by positivity) (u k) - g m : Lp _ _ _) : T → E) := by
          filter_upwards [Lp.coeFn_sub (restrictBox _ _ (u k)) (g m),
            coeFn_restrictBox (m + 1 : ℝ) (by positivity) (u k)] with t h1 h2
          rw [h1]
          simp only [Pi.sub_apply]
          rw [h2]
        rw [← eLpNorm_congr_ae hae]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
      exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hb hm
    have h2 : Tendsto (fun k ↦ (eLpNorm (((u k).val : T → E) - (g n : T → E)) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ)))).toReal) atTop (𝓝 0) := by
      have hn := tendsto_iff_norm_sub_tendsto_zero.mp (hg n)
      refine hn.congr fun k ↦ ?_
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (restrictBox _ _ (u k)) (g n),
        coeFn_restrictBox (n + 1 : ℝ) (by positivity) (u k)] with t h1 h2
      rw [h1]
      simp only [Pi.sub_apply]
      rw [h2]
    have hconst : (eLpNorm ((g m : T → E) - (g n : T → E)) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ)))).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      have h12 : Tendsto (fun k ↦
          (eLpNorm (((u k).val : T → E) - (g m : T → E)) (ENNReal.ofReal p)
            ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ)))).toReal +
          (eLpNorm (((u k).val : T → E) - (g n : T → E)) (ENNReal.ofReal p)
            ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ)))).toReal)
          atTop (𝓝 0) := by
        simpa using h1.add h2
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds h12 fun k ↦ ?_
      have htri : eLpNorm ((g m : T → E) - (g n : T → E)) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))) ≤
          eLpNorm (((u k).val : T → E) - (g m : T → E)) (ENNReal.ofReal p)
            ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))) +
          eLpNorm (((u k).val : T → E) - (g n : T → E)) (ENNReal.ofReal p)
            ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))) := by
        have heq : (g m : T → E) - (g n : T → E) =
            (((u k).val : T → E) - (g n : T → E)) - (((u k).val : T → E) - (g m : T → E)) := by abel
        rw [heq]
        calc eLpNorm ((((u k).val : T → E) - (g n : T → E)) - (((u k).val : T → E) - (g m : T → E)))
              (ENNReal.ofReal p) _
            ≤ eLpNorm (((u k).val : T → E) - (g n : T → E)) (ENNReal.ofReal p) _ +
              eLpNorm (((u k).val : T → E) - (g m : T → E)) (ENNReal.ofReal p) _ :=
            eLpNorm_sub_le one_le_ofReal_p
          _ = _ := add_comm _ _
      have hne1 : eLpNorm (((u k).val : T → E) - (g m : T → E)) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))) ≠ ∞ := by
        refine (lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)) ?_).ne
        have hae : (((u k).val : T → E) - (g m : T → E)) =ᵐ[(TimeAxis.measure T).restrict
            (TimeAxis.box T (m + 1 : ℝ))]
            ((restrictBox (m + 1 : ℝ) (by positivity) (u k) - g m : Lp _ _ _) : T → E) := by
          filter_upwards [Lp.coeFn_sub (restrictBox _ _ (u k)) (g m),
            coeFn_restrictBox (m + 1 : ℝ) (by positivity) (u k)] with t h1 h2
          rw [h1]
          simp only [Pi.sub_apply]
          rw [h2]
        rw [eLpNorm_congr_ae hae]
        exact Lp.eLpNorm_lt_top _
      have hne2 : eLpNorm (((u k).val : T → E) - (g n : T → E)) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))) ≠ ∞ := by
        have hae : (((u k).val : T → E) - (g n : T → E)) =ᵐ[(TimeAxis.measure T).restrict
            (TimeAxis.box T (n + 1 : ℝ))]
            ((restrictBox (n + 1 : ℝ) (by positivity) (u k) - g n : Lp _ _ _) : T → E) := by
          filter_upwards [Lp.coeFn_sub (restrictBox _ _ (u k)) (g n),
            coeFn_restrictBox (n + 1 : ℝ) (by positivity) (u k)] with t h1 h2
          rw [h1]
          simp only [Pi.sub_apply]
          rw [h2]
        rw [eLpNorm_congr_ae hae]
        exact Lp.eLpNorm_ne_top _
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) htri).trans_eq
        (ENNReal.toReal_add hne1 hne2)
    have hzero : eLpNorm ((g m : T → E) - (g n : T → E)) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))) = 0 := by
      have hmem_mn : MemLp ((g m : T → E) - (g n : T → E)) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T (n + 1 : ℝ))) :=
        ((Lp.memLp (g m)).mono_measure (Measure.restrict_mono hsub le_rfl)).sub (Lp.memLp (g n))
      exact (ENNReal.toReal_eq_zero_iff _).mp hconst |>.resolve_right hmem_mn.eLpNorm_ne_top
    have hae_sub := (eLpNorm_eq_zero_iff
      (ne_of_gt (lt_of_lt_of_le zero_lt_one one_le_ofReal_p))).mp hzero
    filter_upwards [hae_sub] with t ht
    exact sub_eq_zero.mp ht
  obtain ⟨fLim, hfLim⟩ := exists_patchBoxLimits g hcompat
  refine ⟨fLim, tendsto_iff_forall_seminorm_tendsto.mpr fun ℓ hℓ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ℓ
  have hN1 : ℓ ≤ (N + 1 : ℝ) := hN.trans (by linarith)
  have hlimN : Tendsto (fun k ↦ seminorm (N + 1 : ℝ) (by positivity) (u k - fLim))
      atTop (𝓝 0) := by
    have hNlim := tendsto_iff_norm_sub_tendsto_zero.mp (hg N)
    refine hNlim.congr fun k ↦ ?_
    change (eLpNorm _ _ _).toReal = (eLpNorm _ _ _).toReal
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (restrictBox (N + 1 : ℝ) (by positivity) (u k)) (g N),
      coeFn_restrictBox (N + 1 : ℝ) (by positivity) (u k),
      coeFn_restrictBox (N + 1 : ℝ) (by positivity) (u k - fLim),
      ae_restrict_of_ae (AEEqFun.coeFn_sub (u k).val fLim.val), hfLim N] with t h1 h2 h3 h4 h5
    rw [h1]
    simp only [Pi.sub_apply] at h4 ⊢
    rw [h2, h3, ← h5]
    exact h4.symm
  exact squeeze_zero (fun _ ↦ seminorm_nonneg _ _ _)
    (fun k ↦ seminorm_mono hℓ (by positivity) hN1 _) hlimN

end Completeness

/-! ### Bochner interval integrals and primitives on `LocLp E p T` -/

section IntervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} [Fact (1 ≤ p)]
  {T : Type*} [TimeAxis T]

omit [NormedSpace ℝ E] in
lemma integrableOn_Icc (f : LocLp E p T) {a b : T} (hab : a ≤ b) :
    IntegrableOn (f.val : T → E) (Icc a b) (TimeAxis.measure T) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  obtain ⟨ℓ, hℓ, hsub⟩ := TimeAxis.Icc_subset_box hab
  have hmem_box : MemLp (f.val : T → E) (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) :=
    (Lp.memLp (restrictBox ℓ hℓ f)).ae_eq (coeFn_restrictBox ℓ hℓ f)
  have hmem_Icc : MemLp (f.val : T → E) (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (Icc a b)) :=
    hmem_box.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure ((TimeAxis.measure T).restrict (Icc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, TimeAxis.measure_Icc hab]
    exact ENNReal.ofReal_lt_top
  exact hmem_Icc.integrable one_le_ofReal_p

/-- Oriented Bochner integral $\int_a^b f(s)\,ds$ for `f : LocLp E p T` and $a, b \in T$. -/
noncomputable def intervalIntegral (f : LocLp E p T) (a b : T) : E :=
  if a ≤ b then ∫ t in Icc a b, (f.val : T → E) t ∂(TimeAxis.measure T)
  else -∫ t in Icc b a, (f.val : T → E) t ∂(TimeAxis.measure T)

omit [Fact (1 ≤ p)] in
lemma intervalIntegral_of_le (f : LocLp E p T) {a b : T} (hab : a ≤ b) :
    intervalIntegral f a b = ∫ t in Icc a b, (f.val : T → E) t ∂(TimeAxis.measure T) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hab h

omit [Fact (1 ≤ p)] in
lemma intervalIntegral_of_lt (f : LocLp E p T) {a b : T} (hba : b < a) :
    intervalIntegral f a b = -∫ t in Icc b a, (f.val : T → E) t ∂(TimeAxis.measure T) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hba)

omit [Fact (1 ≤ p)] in
@[simp]
lemma intervalIntegral_self (f : LocLp E p T) (a : T) :
    intervalIntegral f a a = 0 := by
  rw [intervalIntegral_of_le f le_rfl, Icc_self, Measure.restrict_singleton,
    TimeAxis.measure_singleton, zero_smul, integral_zero_measure]

omit [Fact (1 ≤ p)] in
lemma intervalIntegral_symm (f : LocLp E p T) (a b : T) :
    intervalIntegral f b a = -intervalIntegral f a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [intervalIntegral_of_le f hab.le, intervalIntegral_of_lt f hab]
  · simp
  · rw [intervalIntegral_of_lt f hba, intervalIntegral_of_le f hba.le, neg_neg]

/-- Linearity of `LocLp.intervalIntegral` under subtraction. -/
lemma intervalIntegral_sub (f g : LocLp E p T) (a b : T) :
    intervalIntegral (f - g) a b = intervalIntegral f a b - intervalIntegral g a b := by
  have hle : ∀ u v : T, u ≤ v →
      intervalIntegral (f - g) u v = intervalIntegral f u v - intervalIntegral g u v := by
    intro u v huv
    rw [intervalIntegral_of_le (f - g) huv, intervalIntegral_of_le f huv,
      intervalIntegral_of_le g huv]
    have hae : ((f - g).val : T → E) =ᵐ[(TimeAxis.measure T).restrict (Icc u v)]
        fun t : T ↦ (f.val : T → E) t - (g.val : T → E) t :=
      ae_restrict_of_ae (AEEqFun.coeFn_sub f.val g.val)
    rw [integral_congr_ae hae, integral_sub (integrableOn_Icc f huv) (integrableOn_Icc g huv)]
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · rw [intervalIntegral_symm (f - g) b a, intervalIntegral_symm f b a,
      intervalIntegral_symm g b a, hle b a hba]
    abel

lemma intervalIntegral_add_adjacent_of_le (f : LocLp E p T) {a b c : T}
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalIntegral f a b + intervalIntegral f b c = intervalIntegral f a c := by
  rw [intervalIntegral_of_le f hab, intervalIntegral_of_le f hbc,
    intervalIntegral_of_le f (hab.trans hbc)]
  have hae : Ico a b =ᵐ[TimeAxis.measure T] Icc a b :=
    Ico_ae_eq_Icc' (TimeAxis.measure_singleton b)
  have hdisj : Disjoint (Ico a b) (Icc b c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [← Measure.restrict_congr_set hae, ← Ico_union_Icc_eq_Icc hab hbc,
    setIntegral_union hdisj measurableSet_Icc
      ((integrableOn_Icc f hab).mono_set Ico_subset_Icc_self) (integrableOn_Icc f hbc)]

lemma intervalIntegral_add_adjacent (f : LocLp E p T) (a b c : T) :
    intervalIntegral f a b + intervalIntegral f b c = intervalIntegral f a c := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact intervalIntegral_add_adjacent_of_le f hab hbc
    · rcases le_total a c with hac | hca
      · have h := intervalIntegral_add_adjacent_of_le f hac hcb
        calc intervalIntegral f a b + intervalIntegral f b c
            = (intervalIntegral f a c + intervalIntegral f c b) + -intervalIntegral f c b := by
              rw [← h, intervalIntegral_symm f c b]
          _ = intervalIntegral f a c := add_neg_cancel_right _ _
      · have h := intervalIntegral_add_adjacent_of_le f hca hab
        calc intervalIntegral f a b + intervalIntegral f b c
            = intervalIntegral f a b + -intervalIntegral f c b := by
              rw [intervalIntegral_symm f c b]
          _ = intervalIntegral f a b + -(intervalIntegral f c a + intervalIntegral f a b) := by
              rw [← h]
          _ = -intervalIntegral f c a := by abel
          _ = intervalIntegral f a c := by rw [intervalIntegral_symm f a c, neg_neg]
  · rcases le_total b c with hbc | hcb
    · rcases le_total a c with hac | hca
      · have h := intervalIntegral_add_adjacent_of_le f hba hac
        calc intervalIntegral f a b + intervalIntegral f b c
            = -intervalIntegral f b a + (intervalIntegral f b a + intervalIntegral f a c) := by
              rw [← h, intervalIntegral_symm f b a]
          _ = intervalIntegral f a c := neg_add_cancel_left _ _
      · have h := intervalIntegral_add_adjacent_of_le f hbc hca
        calc intervalIntegral f a b + intervalIntegral f b c
            = -intervalIntegral f b a + intervalIntegral f b c := by
              rw [intervalIntegral_symm f b a]
          _ = -(intervalIntegral f b c + intervalIntegral f c a) + intervalIntegral f b c := by
              rw [← h]
          _ = -intervalIntegral f c a := by abel
          _ = intervalIntegral f a c := by rw [intervalIntegral_symm f a c, neg_neg]
    · have h := intervalIntegral_add_adjacent_of_le f hcb hba
      calc intervalIntegral f a b + intervalIntegral f b c
          = -intervalIntegral f b a + -intervalIntegral f c b := by
            rw [intervalIntegral_symm f b a, intervalIntegral_symm f c b]
        _ = -(intervalIntegral f c b + intervalIntegral f b a) := by abel
        _ = -intervalIntegral f c a := by rw [h]
        _ = intervalIntegral f a c := by rw [intervalIntegral_symm f a c, neg_neg]

/-- **Hölder estimate on compact intervals**: for $a \le b$ in $T$ with
$I_{ab} \subseteq \mathbb{T}_\ell$,
$\left\|\int_a^b f(s)\,ds\right\| \le
  (\mathrm{toReal}(b) - \mathrm{toReal}(a))^{1 - 1/p} \|f\|_{\ell, p}$. -/
theorem norm_intervalIntegral_le_seminorm (f : LocLp E p T) {a b : T} (hab : a ≤ b)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hsub : Icc a b ⊆ TimeAxis.box T ℓ) :
    ‖intervalIntegral f a b‖ ≤
      (TimeAxis.toReal b - TimeAxis.toReal a) ^ (1 - 1 / p) * seminorm ℓ hℓ f := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  rw [intervalIntegral_of_le f hab]
  set μI := (TimeAxis.measure T).restrict (Icc a b)
  have hμI : μI univ = ENNReal.ofReal (TimeAxis.toReal b - TimeAxis.toReal a) := by
    rw [Measure.restrict_apply_univ, TimeAxis.measure_Icc hab]
  have : IsFiniteMeasure μI := ⟨by rw [hμI]; exact ENNReal.ofReal_lt_top⟩
  have hmeasI : AEStronglyMeasurable (f.val : T → E) μI := f.val.aestronglyMeasurable.restrict
  have hmem : MemLp (f.val : T → E) (ENNReal.ofReal p) μI :=
    ((Lp.memLp (restrictBox ℓ hℓ f)).ae_eq (coeFn_restrictBox ℓ hℓ f)).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hL1 : eLpNorm (f.val : T → E) 1 μI ≤
      eLpNorm (f.val : T → E) (ENNReal.ofReal p) μI * (μI univ) ^ (1 - 1 / p) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := ENNReal.ofReal p)
      one_le_ofReal_p hmeasI
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_le_one.trans Fact.out), div_one] at h1
    exact h1
  have hnorm_le : ‖∫ t in Icc a b, (f.val : T → E) t ∂(TimeAxis.measure T)‖ ≤
      (eLpNorm (f.val : T → E) 1 μI).toReal := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [integral_norm_eq_lintegral_eNorm hmeasI, ← eLpNorm_one_eq_lintegral_eNorm hmeasI]
  refine hnorm_le.trans ?_
  have hne1 : eLpNorm (f.val : T → E) (ENNReal.ofReal p) μI ≠ ∞ := hmem.eLpNorm_ne_top
  have hexp_nonneg : 0 ≤ 1 - 1 / p := by
    have hp1 : (1 : ℝ) ≤ p := Fact.out
    have : 1 / p ≤ 1 := (div_le_one p_pos).mpr hp1
    linarith
  have hne2 : (μI univ) ^ (1 - 1 / p) ≠ ∞ := by
    rw [hμI]
    exact ENNReal.rpow_ne_top_of_nonneg hexp_nonneg ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hL1).trans ?_
  rw [ENNReal.toReal_mul, mul_comm]
  have hlen_nonneg : 0 ≤ TimeAxis.toReal b - TimeAxis.toReal a :=
    sub_nonneg.mpr (TimeAxis.toReal_le_toReal.mpr hab)
  refine mul_le_mul ?_ ?_ ENNReal.toReal_nonneg (Real.rpow_nonneg hlen_nonneg _)
  · refine le_of_eq ?_
    rw [hμI, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hlen_nonneg]
  · change (eLpNorm _ _ _).toReal ≤ (eLpNorm _ _ _).toReal
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    have hae : (restrictBox ℓ hℓ f : T → E) =ᵐ[μI] (f.val : T → E) :=
      ae_restrict_of_ae_restrict_of_subset hsub (coeFn_restrictBox ℓ hℓ f)
    rw [← eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)

/-- Continuity of $t \mapsto u + \int_0^t f(s)\,ds$ on $T$ for `f : LocLp E p T`. -/
theorem continuous_primitive (f : LocLp E p T) (u : E) :
    Continuous (fun t : T ↦ u + intervalIntegral f 0 t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hdiff_eq : ∀ t : T, (u + intervalIntegral f 0 t) - (u + intervalIntegral f 0 t₀) =
      intervalIntegral f t₀ t := by
    intro t
    have hadj := intervalIntegral_add_adjacent f 0 t₀ t
    rw [← hadj]
    abel
  suffices hlim : Tendsto (fun t : T ↦ ‖intervalIntegral f t₀ t‖) (𝓝 t₀) (𝓝 0) by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    exact hlim.congr fun t ↦ by rw [hdiff_eq t]
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := TimeAxis.Icc_subset_box (T := T) (a := t₀) (b := t₀) le_rfl
  set ℓ : ℝ := r₀ + 2
  have hℓ : 0 < ℓ := by positivity
  obtain ⟨a, b, hab, hbox_Icc⟩ := TimeAxis.box_subset_Icc (T := T) ℓ hℓ.le
  have hint_box : IntegrableOn (f.val : T → E) (TimeAxis.box T ℓ) (TimeAxis.measure T) :=
    (integrableOn_Icc f hab).mono_set hbox_Icc
  have hsub_all : ∀ t : T, |TimeAxis.toReal t - TimeAxis.toReal t₀| ≤ 1 →
      Icc t₀ t ⊆ TimeAxis.box T ℓ ∧ Icc t t₀ ⊆ TimeAxis.box T ℓ := by
    intro t ht
    rw [abs_le] at ht
    have ht₀_mem : |TimeAxis.toReal t₀| ≤ r₀ := hr₀_sub (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    rw [abs_le] at ht₀_mem
    constructor
    · intro s ⟨hs1, hs2⟩
      change |TimeAxis.toReal s| ≤ ℓ
      rw [abs_le]
      have hs1' := TimeAxis.toReal_le_toReal.mpr hs1
      have hs2' := TimeAxis.toReal_le_toReal.mpr hs2
      constructor <;> linarith
    · intro s ⟨hs1, hs2⟩
      change |TimeAxis.toReal s| ≤ ℓ
      rw [abs_le]
      have hs1' := TimeAxis.toReal_le_toReal.mpr hs1
      have hs2' := TimeAxis.toReal_le_toReal.mpr hs2
      constructor <;> linarith
  have hreal_lim : Tendsto (fun n : ℕ ↦ TimeAxis.toReal (x n)) atTop (𝓝 (TimeAxis.toReal t₀)) :=
    (TimeAxis.isClosedEmbedding_toReal.continuous.tendsto t₀).comp hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hreal_lim 1 zero_lt_one)
  rw [← tendsto_add_atTop_iff_nat N]
  have hdom : Tendsto (fun n : ℕ ↦ ∫ s : T,
      (if t₀ ≤ x (n + N) then Icc t₀ (x (n + N)) else Icc (x (n + N)) t₀).indicator
        (f.val : T → E) s ∂(TimeAxis.measure T)) atTop (𝓝 0) := by
    have h0 : (0 : E) = ∫ _ : T, (0 : E) ∂(TimeAxis.measure T) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (bound := (TimeAxis.box T ℓ).indicator (fun s ↦ ‖(f.val : T → E) s‖)) ?_ ?_ ?_ ?_
    · intro n
      refine f.val.aestronglyMeasurable.indicator ?_
      split_ifs <;> exact measurableSet_Icc
    · have hint_norm : IntegrableOn (fun s ↦ ‖(f.val : T → E) s‖) (TimeAxis.box T ℓ)
          (TimeAxis.measure T) := hint_box.norm
      exact hint_norm.integrable_indicator (TimeAxis.measurableSet_box ℓ)
    · intro n
      have hrt : |TimeAxis.toReal (x (n + N)) - TimeAxis.toReal t₀| ≤ 1 := by
        simpa [Real.dist_eq] using (hN (n + N) (Nat.le_add_left N n)).le
      obtain ⟨hsub1, hsub2⟩ := hsub_all (x (n + N)) hrt
      refine Eventually.of_forall fun s ↦ ?_
      by_cases hs : s ∈ (if t₀ ≤ x (n + N) then Icc t₀ (x (n + N)) else Icc (x (n + N)) t₀)
      · rw [indicator_of_mem hs]
        have hs_box : s ∈ TimeAxis.box T ℓ := by
          split_ifs at hs with hle
          · exact hsub1 hs
          · exact hsub2 hs
        rw [indicator_of_mem hs_box]
      · rw [indicator_of_notMem hs, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) s
    · have hae_ne : ∀ᵐ s : T ∂(TimeAxis.measure T), s ≠ t₀ := by
        rw [ae_iff]
        simp [TimeAxis.measure_singleton]
      filter_upwards [hae_ne] with s hs
      have hnot_mem : ∀ᶠ n : ℕ in atTop,
          s ∉ (if t₀ ≤ x (n + N) then Icc t₀ (x (n + N)) else Icc (x (n + N)) t₀) := by
        have hx' : Tendsto (fun n : ℕ ↦ x (n + N)) atTop (𝓝 t₀) :=
          (tendsto_add_atTop_iff_nat N).mpr hx
        rcases lt_trichotomy s t₀ with hlt | rfl | hgt
        · filter_upwards [hx' (Ioi_mem_nhds hlt)] with n hn hmem
          split_ifs at hmem with hle
          · exact not_lt_of_ge hmem.1 hlt
          · exact not_lt_of_ge hmem.1 hn
        · exact absurd rfl hs
        · filter_upwards [hx' (Iio_mem_nhds hgt)] with n hn hmem
          split_ifs at hmem with hle
          · exact not_lt_of_ge hmem.2 hn
          · exact not_lt_of_ge hmem.2 hgt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnot_mem] with n hn
      exact (indicator_of_notMem hn _).symm
  have hnorm_dom : Tendsto (fun n : ℕ ↦ ‖∫ s : T,
      (if t₀ ≤ x (n + N) then Icc t₀ (x (n + N)) else Icc (x (n + N)) t₀).indicator
        (f.val : T → E) s ∂(TimeAxis.measure T)‖) atTop (𝓝 0) := by
    simpa using hdom.norm
  refine hnorm_dom.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rcases lt_trichotomy t₀ (x (n + N)) with hlt | heq0 | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), integral_indicator measurableSet_Icc,
      intervalIntegral_of_le f hlt.le]
  · rw [← heq0, intervalIntegral_self, norm_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), integral_indicator measurableSet_Icc,
      Icc_self, Measure.restrict_singleton, TimeAxis.measure_singleton, zero_smul,
      integral_zero_measure, norm_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt)),
      integral_indicator measurableSet_Icc, intervalIntegral_of_lt f hgt, norm_neg]

end IntervalIntegral

end LocLp

end MeasureTheory
