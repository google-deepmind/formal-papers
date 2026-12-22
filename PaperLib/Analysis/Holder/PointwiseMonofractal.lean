module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Monofractal Curves, Set Oscillation, and Uniform Oscillation Definitions

This module develops the foundational oscillation and regularity definitions for real-valued
functions on intervals of the real line: compact order-connected interval characterizations,
set oscillation (`eOscOn`, `oscOn`), punctured local oscillation and local Hölder exponents
(`eLocalOscWithin`, `localOscWithin`, `localHolderExponentWithin`), monofractality
(`IsMonofractalOn`), dyadic subintervals and bisection trees (`dyadicSubinterval`,
`MemDyadicIntervals`, `dyadicIntervals`), dyadic average oscillation (`avgOsc`), uniform
oscillation (`IsUniformlyOscillatingOn`), and strong uniform oscillation
(`IsStronglyUniformlyOscillatingOn`), together with continuity, boundedness, nowhere
differentiability, and anti-Lipschitz benchmarks for strongly uniformly oscillating maps.

## Main declarations

* `Monofractal.eq_Icc_of_isCompact_ordConnected_interior_nonempty`,
  `Monofractal.volume_real_ordConnected_eq`,
  `Monofractal.exists_Icc_subset_inter_Icc_of_le_length`: compact order-connected interval
  characterization, real Lebesgue length formulas, and local subinterval selection.
* `Monofractal.eOscOn`, `Monofractal.oscOn`, `Monofractal.oscOn_le_iff`,
  `Monofractal.oscOn_eq_sSup_sub_sInf`, `Monofractal.oscOn_ordConnected_eq_Icc`: extended and real
  set oscillation and interval oscillation identities.
* `Monofractal.eLocalOscWithin`, `Monofractal.localOscWithin`,
  `Monofractal.localHolderExponentWithin`, `Monofractal.IsMonofractalOn`: local oscillation,
  pointwise local Hölder exponent in `EReal`, and monofractality on an interval.
* `Monofractal.dyadicSubinterval`, `Monofractal.MemDyadicIntervals`,
  `Monofractal.dyadicIntervals`, `Monofractal.avgOsc`, `Monofractal.IsUniformlyOscillatingOn`:
  level-`k` dyadic partitions, dyadic bisection families, average oscillation, and uniform
  oscillation.
* `Monofractal.IsStronglyUniformlyOscillatingOn`,
  `Monofractal.isStronglyUniformlyOscillatingOn_iff_Icc`,
  `Monofractal.IsStronglyUniformlyOscillatingOn.continuousOn`,
  `Monofractal.IsStronglyUniformlyOscillatingOn.isBounded_image`,
  `Monofractal.IsStronglyUniformlyOscillatingOn.not_differentiableWithinAt`,
  `Monofractal.IsStronglyUniformlyOscillatingOn.not_differentiableAt`,
  `Monofractal.not_isStronglyUniformlyOscillatingOn_of_lipschitzOnWith`: strong uniform oscillation
  and its regularity and non-differentiability properties.

## References

* Faustin Adiceam, Volodymyr Pavlenkov, Evgeniy Zorin, *Rational Points near Monofractal Curves
  and the Strong Oscillation Principle*, arXiv:2609.16377 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Asymptotics
open scoped ENNReal NNReal Topology

namespace Monofractal

/-! ### 1. Compact interval and measure helpers -/

/-- Every compact order-connected subset of `ℝ` with nonempty interior is a nondegenerate closed
interval `[a, b]` with `a < b`. -/
theorem eq_Icc_of_isCompact_ordConnected_interior_nonempty {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) :
    ∃ a b : ℝ, a < b ∧ I = Set.Icc a b := by
  have hne : I.Nonempty := hI.mono interior_subset
  have hIeq : I = Set.Icc (sInf I) (sSup I) :=
    eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨hne, hO.isPreconnected⟩ hK.bddBelow hK.bddAbove
      hK.isClosed
  refine ⟨sInf I, sSup I, ?_, hIeq⟩
  rw [hIeq, interior_Icc, Set.nonempty_Ioo] at hI
  exact hI

/-- The real Lebesgue measure of any nonempty bounded order-connected subset `J` of `ℝ` equals
`sSup J - sInf J`. -/
theorem volume_real_ordConnected_eq {J : Set ℝ} (hJ : Bornology.IsBounded J)
    (hO : J.OrdConnected) (hne : J.Nonempty) :
    MeasureTheory.volume.real J = sSup J - sInf J := by
  have hb : BddBelow J := hJ.bddBelow
  have ha : BddAbove J := hJ.bddAbove
  have hab : sInf J ≤ sSup J := csInf_le_csSup hne hb ha
  have hsub₁ : Set.Ioo (sInf J) (sSup J) ⊆ J :=
    IsConnected.Ioo_csInf_csSup_subset ⟨hne, hO.isPreconnected⟩ hb ha
  have hsub₂ : J ⊆ Set.Icc (sInf J) (sSup J) := subset_Icc_csInf_csSup hb ha
  have hvol : MeasureTheory.volume J = ENNReal.ofReal (sSup J - sInf J) := by
    apply le_antisymm
    · exact (MeasureTheory.measure_mono hsub₂).trans_eq Real.volume_Icc
    · exact Real.volume_Ioo.symm.trans_le (MeasureTheory.measure_mono hsub₁)
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Around any point `x` of a nondegenerate closed interval `[a, b]`, any positive scale
`η ≤ b - a` admits a closed subinterval `[u, v] ⊆ [a, b] ∩ [x - η, x + η]` of exact length `η`. -/
theorem exists_Icc_subset_inter_Icc_of_le_length {a b x η : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hη_pos : 0 < η) (hη_le : η ≤ b - a) :
    ∃ u v : ℝ, u < v ∧ v - u = η ∧ Set.Icc u v ⊆ Set.Icc a b ∩ Set.Icc (x - η) (x + η) := by
  rcases eq_or_lt_of_le hη_le with rfl | hη_lt
  · exact ⟨a, b, hab, rfl, fun t ht ↦
      ⟨ht, ⟨by linarith [hx.2, ht.1], by linarith [hx.1, ht.2]⟩⟩⟩
  · by_cases hxb : x + η ≤ b
    · refine ⟨x, x + η, by linarith, by ring, fun t ht ↦ ⟨⟨?_, ?_⟩, ⟨?_, ht.2⟩⟩⟩
      · exact hx.1.trans ht.1
      · exact ht.2.trans hxb
      · linarith [ht.1]
    · refine ⟨b - η, b, by linarith, by ring, fun t ht ↦ ⟨⟨?_, ht.2⟩, ⟨?_, ?_⟩⟩⟩
      · linarith [ht.1]
      · linarith [hx.2, ht.1]
      · linarith [ht.2]

/-! ### 2. Set oscillation (`eOscOn`, `oscOn`) -/

/-- Extended nonnegative real oscillation of `f : ℝ → ℝ` on a set `J ⊆ ℝ`, defined as the extended
metric diameter of the image `f '' J`. -/
noncomputable def eOscOn (f : ℝ → ℝ) (J : Set ℝ) : ℝ≥0∞ :=
  Metric.ediam (f '' J)

/-- Unfolding lemma for `eOscOn`. -/
theorem eOscOn_def (f : ℝ → ℝ) (J : Set ℝ) :
    eOscOn f J = Metric.ediam (f '' J) :=
  rfl

/-- Real-valued oscillation of `f : ℝ → ℝ` on a set `J ⊆ ℝ`, defined as the metric diameter of the
image `f '' J`. -/
noncomputable def oscOn (f : ℝ → ℝ) (J : Set ℝ) : ℝ :=
  Metric.diam (f '' J)

/-- Unfolding lemma for `oscOn`. -/
theorem oscOn_def (f : ℝ → ℝ) (J : Set ℝ) :
    oscOn f J = Metric.diam (f '' J) :=
  rfl

/-- Real set oscillation is the `toReal` projection of `eOscOn`. -/
theorem oscOn_eq_toReal_eOscOn (f : ℝ → ℝ) (J : Set ℝ) :
    oscOn f J = (eOscOn f J).toReal :=
  rfl

/-- The oscillation of any function on the empty set is zero. -/
@[simp]
theorem oscOn_empty (f : ℝ → ℝ) : oscOn f ∅ = 0 := by
  rw [oscOn_def, Set.image_empty, Metric.diam_empty]

/-- The oscillation of any function on a singleton is zero. -/
@[simp]
theorem oscOn_singleton (f : ℝ → ℝ) (x : ℝ) : oscOn f {x} = 0 := by
  rw [oscOn_def, Set.image_singleton, Metric.diam_singleton]

/-- Set oscillation is always nonnegative. -/
theorem oscOn_nonneg (f : ℝ → ℝ) (J : Set ℝ) : 0 ≤ oscOn f J :=
  Metric.diam_nonneg

/-- Set oscillation is monotone under set inclusion when the larger image is bounded. -/
theorem oscOn_mono {f : ℝ → ℝ} {J₁ J₂ : Set ℝ} (h : J₁ ⊆ J₂)
    (hbdd : Bornology.IsBounded (f '' J₂)) : oscOn f J₁ ≤ oscOn f J₂ :=
  Metric.diam_mono (Set.image_mono h) hbdd

/-- Pairwise differences on `J` are bounded above by `oscOn f J` when `f '' J` is bounded. -/
theorem abs_sub_le_oscOn {f : ℝ → ℝ} {J : Set ℝ} (hbdd : Bornology.IsBounded (f '' J))
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : |f x - f y| ≤ oscOn f J := by
  rw [oscOn_def, ← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem hbdd (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)

/-- For bounded `f '' J` and `0 ≤ C`, `oscOn f J ≤ C` holds if and only if every pairwise
difference `|f x - f y|` on `J` is at most `C`. -/
theorem oscOn_le_iff {f : ℝ → ℝ} {J : Set ℝ} (hbdd : Bornology.IsBounded (f '' J))
    {C : ℝ} (hC : 0 ≤ C) :
    oscOn f J ≤ C ↔ ∀ x ∈ J, ∀ y ∈ J, |f x - f y| ≤ C := by
  refine ⟨fun h x hx y hy ↦ (abs_sub_le_oscOn hbdd hx hy).trans h, fun h ↦ ?_⟩
  rw [oscOn_def]
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Real.dist_eq]
  exact h x hx y hy

/-- Whenever `J ⊆ ℝ` is nonempty and `f '' J` is bounded, the oscillation `oscOn f J` equals
`sSup (f '' J) - sInf (f '' J)`. -/
theorem oscOn_eq_sSup_sub_sInf {f : ℝ → ℝ} {J : Set ℝ} (hne : J.Nonempty)
    (hbdd : Bornology.IsBounded (f '' J)) :
    oscOn f J = sSup (f '' J) - sInf (f '' J) := by
  have hSne : (f '' J).Nonempty := hne.image f
  have hba : BddAbove (f '' J) := hbdd.bddAbove
  have hbb : BddBelow (f '' J) := hbdd.bddBelow
  apply le_antisymm
  · rw [oscOn_le_iff hbdd (sub_nonneg.mpr (csInf_le_csSup hSne hbb hba))]
    intro u hu v hv
    have hfu_lo : sInf (f '' J) ≤ f u := csInf_le hbb (Set.mem_image_of_mem f hu)
    have hfu_hi : f u ≤ sSup (f '' J) := le_csSup hba (Set.mem_image_of_mem f hu)
    have hfv_lo : sInf (f '' J) ≤ f v := csInf_le hbb (Set.mem_image_of_mem f hv)
    have hfv_hi : f v ≤ sSup (f '' J) := le_csSup hba (Set.mem_image_of_mem f hv)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt hSne
      (show sInf (f '' J) < sInf (f '' J) + ε / 2 by linarith)
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hSne
      (show sSup (f '' J) - ε / 2 < sSup (f '' J) by linarith)
    have hdiff : |f y - f x| ≤ oscOn f J := abs_sub_le_oscOn hbdd hy hx
    have hfyx : f y - f x ≤ |f y - f x| := le_abs_self _
    linarith

/-- For a continuous function `f` on a compact set `I`, the oscillation of `f` on any nonempty
order-connected subset `J ⊆ I` coincides with its oscillation on `[sInf J, sSup J]`. -/
theorem oscOn_ordConnected_eq_Icc {f : ℝ → ℝ} {I J : Set ℝ} (hI : IsCompact I)
    (hf : ContinuousOn f I) (hJI : J ⊆ I) (hO : J.OrdConnected) (hne : J.Nonempty) :
    oscOn f J = oscOn f (Set.Icc (sInf J) (sSup J)) := by
  have hb : BddBelow J := hI.bddBelow.mono hJI
  have ha : BddAbove J := hI.bddAbove.mono hJI
  have hclJ : closure J = Set.Icc (sInf J) (sSup J) := by
    apply le_antisymm
    · exact closure_minimal (subset_Icc_csInf_csSup hb ha) isClosed_Icc
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact csInf_mem_closure hne hb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact csSup_mem_closure hne ha
        · exact subset_closure
            (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hO.isPreconnected⟩ hb ha ⟨hax, hxb⟩)
  have hclI : closure J ⊆ I := closure_minimal hJI hI.isClosed
  have himg_sub : f '' closure J ⊆ closure (f '' J) := (hf.mono hclI).image_closure
  have hbddI : Bornology.IsBounded (f '' I) := (hI.image_of_continuousOn hf).isBounded
  have hbddJ : Bornology.IsBounded (f '' J) := hbddI.subset (Set.image_mono hJI)
  rw [← hclJ]
  apply le_antisymm
  · exact oscOn_mono subset_closure (hbddI.subset (Set.image_mono hclI))
  · calc
      oscOn f (closure J) = Metric.diam (f '' closure J) := oscOn_def _ _
      _ ≤ Metric.diam (closure (f '' J)) := Metric.diam_mono himg_sub hbddJ.closure
      _ = Metric.diam (f '' J) := Metric.diam_closure (f '' J)
      _ = oscOn f J := (oscOn_def _ _).symm

/-! ### 3. Local oscillation and local Hölder exponent -/

/-- Extended nonnegative real local oscillation of `f` within `I` around `x` at scale `η`, taking
the supremum over `y ∈ I` with `0 < |x - y| ≤ η`. -/
noncomputable def eLocalOscWithin (f : ℝ → ℝ) (I : Set ℝ) (x η : ℝ) : ℝ≥0∞ :=
  ⨆ y ∈ {y ∈ I | 0 < |x - y| ∧ |x - y| ≤ η}, ENNReal.ofReal |f x - f y|

/-- Unfolding lemma for `eLocalOscWithin`. -/
theorem eLocalOscWithin_def (f : ℝ → ℝ) (I : Set ℝ) (x η : ℝ) :
    eLocalOscWithin f I x η =
      ⨆ y ∈ {y ∈ I | 0 < |x - y| ∧ |x - y| ≤ η}, ENNReal.ofReal |f x - f y| :=
  rfl

/-- Real-valued local oscillation of `f` within `I` around `x` at scale `η`. -/
noncomputable def localOscWithin (f : ℝ → ℝ) (I : Set ℝ) (x η : ℝ) : ℝ :=
  (eLocalOscWithin f I x η).toReal

/-- Unfolding lemma for `localOscWithin`. -/
theorem localOscWithin_def (f : ℝ → ℝ) (I : Set ℝ) (x η : ℝ) :
    localOscWithin f I x η = (eLocalOscWithin f I x η).toReal :=
  rfl

private lemma eLocalOscWithin_ne_top {f : ℝ → ℝ} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (f '' I)) (x η : ℝ) :
    eLocalOscWithin f I x η ≠ ⊤ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hle : eLocalOscWithin f I x η ≤ ENNReal.ofReal (|f x| + M) := by
    rw [eLocalOscWithin_def]
    refine iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hfy : |f y| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM (f y) (Set.mem_image_of_mem f hy.1)
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ |f x| + M := by linarith
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Local oscillation within `I` is always nonnegative. -/
theorem localOscWithin_nonneg (f : ℝ → ℝ) (I : Set ℝ) (x η : ℝ) :
    0 ≤ localOscWithin f I x η :=
  ENNReal.toReal_nonneg

/-- Local oscillation within `I` is monotone in the radius `η` when `f '' I` is bounded. -/
theorem localOscWithin_mono {f : ℝ → ℝ} {I : Set ℝ} (hbdd : Bornology.IsBounded (f '' I))
    {x η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    localOscWithin f I x η₁ ≤ localOscWithin f I x η₂ := by
  rw [localOscWithin_def, localOscWithin_def]
  exact ENNReal.toReal_mono (eLocalOscWithin_ne_top hbdd x η₂)
    (biSup_mono fun y hy ↦ ⟨hy.1, hy.2.1, hy.2.2.trans hη⟩)

/-- If `f '' I` is bounded and `y ∈ I` satisfies `0 < |x - y| ≤ η`, then
`|f x - f y| ≤ localOscWithin f I x η`. -/
theorem abs_sub_le_localOscWithin {f : ℝ → ℝ} {I : Set ℝ} (hbdd : Bornology.IsBounded (f '' I))
    {x y η : ℝ} (hy : y ∈ I) (hpos : 0 < |x - y|) (hle : |x - y| ≤ η) :
    |f x - f y| ≤ localOscWithin f I x η := by
  rw [localOscWithin_def]
  have hmem : y ∈ {z ∈ I | 0 < |x - z| ∧ |x - z| ≤ η} := ⟨hy, hpos, hle⟩
  have h_le : ENNReal.ofReal |f x - f y| ≤ eLocalOscWithin f I x η :=
    le_biSup (fun z ↦ ENNReal.ofReal |f x - f z|) hmem
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono (eLocalOscWithin_ne_top hbdd x η) h_le

/-- For bounded `f '' I` and `0 ≤ C`, `localOscWithin f I x η ≤ C` holds if and only if
`|f x - f y| ≤ C` for every `y ∈ I` with `0 < |x - y| ≤ η`. -/
theorem localOscWithin_le_iff {f : ℝ → ℝ} {I : Set ℝ} (hbdd : Bornology.IsBounded (f '' I))
    {x η C : ℝ} (hC : 0 ≤ C) :
    localOscWithin f I x η ≤ C ↔ ∀ y ∈ I, 0 < |x - y| → |x - y| ≤ η → |f x - f y| ≤ C := by
  refine ⟨fun h y hy hpos hle ↦ (abs_sub_le_localOscWithin hbdd hy hpos hle).trans h, fun h ↦ ?_⟩
  rw [localOscWithin_def]
  exact ENNReal.toReal_le_of_le_ofReal hC
    (iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal (h y hy.1 hy.2.1 hy.2.2))

/-- Pointwise local Hölder exponent of `f` within `I` at `x`, valued in `EReal` and defined as the
lower limit of `ENNReal.log (eLocalOscWithin f I x η) / Real.log η` as `η → 0⁺`. -/
noncomputable def localHolderExponentWithin (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) : EReal :=
  Filter.liminf
    (fun η : ℝ ↦ ENNReal.log (eLocalOscWithin f I x η) / (Real.log η : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Unfolding lemma for `localHolderExponentWithin`. -/
theorem localHolderExponentWithin_def (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    localHolderExponentWithin f I x =
      Filter.liminf
        (fun η : ℝ ↦ ENNReal.log (eLocalOscWithin f I x η) / (Real.log η : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) :=
  rfl

/-- If `f` is constant on `I ∩ [x - η₀, x + η₀]` for some `η₀ > 0`, then its local Hölder exponent
within `I` at `x` equals `⊤`. -/
theorem localHolderExponentWithin_eq_top_of_locallyConstant {f : ℝ → ℝ} {I : Set ℝ} {x η₀ : ℝ}
    (hη₀ : 0 < η₀) (hconst : ∀ y ∈ I, |x - y| ≤ η₀ → f y = f x) :
    localHolderExponentWithin f I x = ⊤ := by
  rw [localHolderExponentWithin_def]
  have hev :
      (fun η : ℝ ↦ ENNReal.log (eLocalOscWithin f I x η) / (Real.log η : EReal))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (⊤ : EReal) := by
    have hmem : Set.Ioo 0 (min η₀ 1) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min hη₀ zero_lt_one)
    filter_upwards [hmem] with η hη
    have hη_pos : 0 < η := hη.1
    have hη_le : η ≤ η₀ := hη.2.le.trans (min_le_left _ _)
    have hη_lt_one : η < 1 := hη.2.trans_le (min_le_right _ _)
    have hosc_zero : eLocalOscWithin f I x η = 0 := by
      rw [eLocalOscWithin_def]
      refine le_antisymm (iSup₂_le fun y hy ↦ ?_) bot_le
      rw [hconst y hy.1 (hy.2.2.trans hη_le), sub_self, abs_zero, ENNReal.ofReal_zero]
    have hlog_neg : (Real.log η : EReal) < 0 := by
      exact_mod_cast Real.log_neg hη_pos hη_lt_one
    rw [hosc_zero, ENNReal.log_zero, EReal.bot_div_of_neg_ne_bot hlog_neg (EReal.coe_ne_bot _)]
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- A function `f` is monofractal on `I` with exponent `γ` if `γ ∈ [0, 1]` and the local Hölder
exponent of `f` within `I` equals `γ` at every point of `I`. -/
def IsMonofractalOn (f : ℝ → ℝ) (I : Set ℝ) (γ : ℝ) : Prop :=
  γ ∈ Set.Icc 0 1 ∧ ∀ x ∈ I, localHolderExponentWithin f I x = (γ : EReal)

/-- Definitional characterization of `IsMonofractalOn`. -/
@[simp, grind =]
theorem isMonofractalOn_iff {f : ℝ → ℝ} {I : Set ℝ} {γ : ℝ} :
    IsMonofractalOn f I γ ↔
      γ ∈ Set.Icc 0 1 ∧ ∀ x ∈ I, localHolderExponentWithin f I x = (γ : EReal) :=
  Iff.rfl

/-! ### 4. Dyadic bisections, uniform oscillation, and strong uniform oscillation -/

/-- The `j`-th closed dyadic subinterval of `J` at bisection depth `k`, obtained by partitioning
`[sInf J, sSup J]` into `2 ^ k` closed subintervals of equal length. -/
noncomputable def dyadicSubinterval (J : Set ℝ) (k : ℕ) (j : Fin (2 ^ k)) : Set ℝ :=
  Set.Icc (sInf J + (j : ℝ) * (sSup J - sInf J) / (2 : ℝ) ^ k)
    (sInf J + ((j : ℝ) + 1) * (sSup J - sInf J) / (2 : ℝ) ^ k)

/-- Unfolding lemma for `dyadicSubinterval`. -/
theorem dyadicSubinterval_def (J : Set ℝ) (k : ℕ) (j : Fin (2 ^ k)) :
    dyadicSubinterval J k j =
      Set.Icc (sInf J + (j : ℝ) * (sSup J - sInf J) / (2 : ℝ) ^ k)
        (sInf J + ((j : ℝ) + 1) * (sSup J - sInf J) / (2 : ℝ) ^ k) :=
  rfl

/-- Every dyadic subinterval is order-connected. -/
theorem ordConnected_dyadicSubinterval (J : Set ℝ) (k : ℕ) (j : Fin (2 ^ k)) :
    (dyadicSubinterval J k j).OrdConnected :=
  Set.ordConnected_Icc

/-- Every dyadic subinterval is compact. -/
theorem isCompact_dyadicSubinterval (J : Set ℝ) (k : ℕ) (j : Fin (2 ^ k)) :
    IsCompact (dyadicSubinterval J k j) :=
  isCompact_Icc

/-- Explicit endpoint formula for `dyadicSubinterval (Set.Icc a b) k j` when `a ≤ b`. -/
theorem dyadicSubinterval_Icc_eq {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (2 ^ k)) :
    dyadicSubinterval (Set.Icc a b) k j =
      Set.Icc (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k)
        (a + ((j : ℝ) + 1) * (b - a) / (2 : ℝ) ^ k) := by
  rw [dyadicSubinterval_def, csInf_Icc hab, csSup_Icc hab]

/-- Every dyadic subinterval of `[a, b]` (with `a ≤ b`) is contained in `[a, b]`. -/
theorem dyadicSubinterval_Icc_subset {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (2 ^ k)) :
    dyadicSubinterval (Set.Icc a b) k j ⊆ Set.Icc a b := by
  rw [dyadicSubinterval_Icc_eq hab]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    have hnat : (j : ℕ) + 1 ≤ 2 ^ k := j.isLt
    exact_mod_cast hnat
  refine Set.Icc_subset_Icc ?_ ?_
  · have hnonneg : 0 ≤ (j : ℝ) * (b - a) / (2 : ℝ) ^ k := by positivity
    linarith
  · have hle : ((j : ℝ) + 1) * (b - a) / (2 : ℝ) ^ k ≤ b - a := by
      rw [div_le_iff₀ hpow]
      calc
        ((j : ℝ) + 1) * (b - a) ≤ (2 : ℝ) ^ k * (b - a) :=
          mul_le_mul_of_nonneg_right hj1 hba
        _ = (b - a) * (2 : ℝ) ^ k := mul_comm _ _
    linarith

/-- The real Lebesgue measure of `dyadicSubinterval (Set.Icc a b) k j` (for `a ≤ b`) equals
`(b - a) / 2 ^ k`. -/
theorem volume_real_dyadicSubinterval_Icc {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (2 ^ k)) :
    MeasureTheory.volume.real (dyadicSubinterval (Set.Icc a b) k j) = (b - a) / (2 : ℝ) ^ k := by
  rw [dyadicSubinterval_Icc_eq hab]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ k := by positivity
  have hle :
      a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k ≤ a + ((j : ℝ) + 1) * (b - a) / (2 : ℝ) ^ k := by
    have hdiff :
        a + ((j : ℝ) + 1) * (b - a) / (2 : ℝ) ^ k - (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k) =
          (b - a) / (2 : ℝ) ^ k := by ring
    linarith
  rw [Real.volume_real_Icc_of_le hle]
  ring

/-- Every dyadic subinterval of `[a, b]` (for `a ≤ b`) is nonempty. -/
theorem dyadicSubinterval_Icc_nonempty {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (2 ^ k)) :
    (dyadicSubinterval (Set.Icc a b) k j).Nonempty := by
  rw [dyadicSubinterval_Icc_eq hab, Set.nonempty_Icc]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ k := by positivity
  have hdiff :
      a + ((j : ℝ) + 1) * (b - a) / (2 : ℝ) ^ k - (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k) =
        (b - a) / (2 : ℝ) ^ k := by ring
  linarith

/-- The `2 ^ k` dyadic subintervals of `[a, b]` (for `a ≤ b`) cover `[a, b]`. -/
theorem iUnion_dyadicSubinterval_Icc {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    (⋃ j : Fin (2 ^ k), dyadicSubinterval (Set.Icc a b) k j) = Set.Icc a b := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun j ↦ dyadicSubinterval_Icc_subset hab k j
  · intro x hx
    rw [Set.mem_iUnion]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · refine ⟨⟨0, by positivity⟩, ?_⟩
      rw [dyadicSubinterval_Icc_eq le_rfl]
      have hxa : x = a := le_antisymm hx.2 hx.1
      simp [hxa]
    · have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
      rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · have h2k_pos : 0 < 2 ^ k := by positivity
        let j : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt h2k_pos zero_lt_one⟩
        refine ⟨j, ?_⟩
        rw [hxb_eq, dyadicSubinterval_Icc_eq hab]
        have hj_succ : (j : ℝ) + 1 = (2 : ℝ) ^ k := by
          have hnat : (j : ℕ) + 1 = 2 ^ k := Nat.sub_add_cancel h2k_pos
          exact_mod_cast hnat
        have hright : a + ((j : ℝ) + 1) * (b - a) / (2 : ℝ) ^ k = b := by
          rw [hj_succ, mul_div_cancel_left₀ _ hpow_pos.ne']
          ring
        have hleft : a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k ≤ b := by
          have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ k := by positivity
          have hdiff :
              a + ((j : ℝ) + 1) * (b - a) / (2 : ℝ) ^ k -
                (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k) = (b - a) / (2 : ℝ) ^ k := by ring
          linarith
        exact ⟨hleft, hright.ge⟩
      · let t : ℝ := (x - a) / (b - a) * (2 : ℝ) ^ k
        have ht_nonneg : 0 ≤ t := by
          have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
          positivity
        have ht_lt : t < ((2 ^ k : ℕ) : ℝ) := by
          have hdiv_lt : (x - a) / (b - a) < 1 := (div_lt_one hba_pos).mpr (sub_lt_sub_right hxb a)
          calc
            t = (x - a) / (b - a) * (2 : ℝ) ^ k := rfl
            _ < 1 * (2 : ℝ) ^ k := mul_lt_mul_of_pos_right hdiv_lt hpow_pos
            _ = ((2 ^ k : ℕ) : ℝ) := by simp
        let j : Fin (2 ^ k) := ⟨⌊t⌋₊, Nat.floor_lt ht_nonneg |>.mpr ht_lt⟩
        refine ⟨j, ?_⟩
        rw [dyadicSubinterval_Icc_eq hab]
        have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
        have ht_le : t ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one t).le
        have hfac_pos : 0 < (b - a) / (2 : ℝ) ^ k := by positivity
        have ht_eq : t * ((b - a) / (2 : ℝ) ^ k) = x - a := by
          dsimp [t]
          field_simp [hba_pos.ne', hpow_pos.ne']
        refine ⟨?_, ?_⟩
        · have h1 : (j : ℝ) * ((b - a) / (2 : ℝ) ^ k) ≤ x - a := by
            rw [← ht_eq]
            exact mul_le_mul_of_nonneg_right hj_le hfac_pos.le
          linarith [mul_div_assoc (j : ℝ) (b - a) ((2 : ℝ) ^ k)]
        · have h2 : x - a ≤ ((j : ℝ) + 1) * ((b - a) / (2 : ℝ) ^ k) := by
            rw [← ht_eq]
            exact mul_le_mul_of_nonneg_right ht_le hfac_pos.le
          linarith [mul_div_assoc ((j : ℝ) + 1) (b - a) ((2 : ℝ) ^ k)]

/-- Inductive predicate generating the collection of intervals obtained from `I` by repeated
closed dyadic bisections. -/
inductive MemDyadicIntervals (I : Set ℝ) : Set ℝ → Prop
  /-- The base interval `I` belongs to its dyadic bisection family. -/
  | base : MemDyadicIntervals I I
  /-- Left closed half of a dyadic interval. -/
  | left {J : Set ℝ} :
      MemDyadicIntervals I J → MemDyadicIntervals I (Set.Icc (sInf J) ((sInf J + sSup J) / 2))
  /-- Right closed half of a dyadic interval. -/
  | right {J : Set ℝ} :
      MemDyadicIntervals I J → MemDyadicIntervals I (Set.Icc ((sInf J + sSup J) / 2) (sSup J))

/-- The set of all intervals obtained from `I` by repeated dyadic bisections, including `I` itself.
-/
def dyadicIntervals (I : Set ℝ) : Set (Set ℝ) :=
  { J | MemDyadicIntervals I J }

/-- Unfolding lemma for `dyadicIntervals`. -/
theorem dyadicIntervals_def (I : Set ℝ) :
    dyadicIntervals I = { J | MemDyadicIntervals I J } :=
  rfl

/-- Membership in `dyadicIntervals I` is equivalent to `MemDyadicIntervals I`. -/
@[simp, grind =]
theorem mem_dyadicIntervals_iff {I J : Set ℝ} :
    J ∈ dyadicIntervals I ↔ MemDyadicIntervals I J :=
  Iff.rfl

/-- Every interval `I` belongs to its own dyadic interval collection `dyadicIntervals I`. -/
theorem mem_dyadicIntervals_self (I : Set ℝ) : I ∈ dyadicIntervals I :=
  MemDyadicIntervals.base

private lemma dyadicSubinterval_Icc_left {a b : ℝ} (hab : a ≤ b) (m : ℕ) (i : Fin (2 ^ m)) :
    Set.Icc (sInf (dyadicSubinterval (Set.Icc a b) m i))
        ((sInf (dyadicSubinterval (Set.Icc a b) m i) +
            sSup (dyadicSubinterval (Set.Icc a b) m i)) / 2) =
      dyadicSubinterval (Set.Icc a b) (m + 1) ⟨2 * (i : ℕ), by have := i.isLt; omega⟩ := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ m := by positivity
  have hle :
      a + (i : ℝ) * (b - a) / (2 : ℝ) ^ m ≤ a + ((i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ m := by
    have hdiff :
        a + ((i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ m - (a + (i : ℝ) * (b - a) / (2 : ℝ) ^ m) =
          (b - a) / (2 : ℝ) ^ m := by ring
    linarith
  rw [dyadicSubinterval_Icc_eq hab m i, csInf_Icc hle, csSup_Icc hle,
    dyadicSubinterval_Icc_eq hab (m + 1)]
  congr 1
  · simp [pow_succ]
    ring
  · simp [pow_succ]
    ring

private lemma dyadicSubinterval_Icc_right {a b : ℝ} (hab : a ≤ b) (m : ℕ) (i : Fin (2 ^ m)) :
    Set.Icc
        ((sInf (dyadicSubinterval (Set.Icc a b) m i) +
            sSup (dyadicSubinterval (Set.Icc a b) m i)) / 2)
        (sSup (dyadicSubinterval (Set.Icc a b) m i)) =
      dyadicSubinterval (Set.Icc a b) (m + 1) ⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩ := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ m := by positivity
  have hle :
      a + (i : ℝ) * (b - a) / (2 : ℝ) ^ m ≤ a + ((i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ m := by
    have hdiff :
        a + ((i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ m - (a + (i : ℝ) * (b - a) / (2 : ℝ) ^ m) =
          (b - a) / (2 : ℝ) ^ m := by ring
    linarith
  rw [dyadicSubinterval_Icc_eq hab m i, csInf_Icc hle, csSup_Icc hle,
    dyadicSubinterval_Icc_eq hab (m + 1)]
  congr 1
  · simp [pow_succ]
    ring
  · simp [pow_succ]
    ring

/-- For `a ≤ b`, a set `J` belongs to `dyadicIntervals (Set.Icc a b)` if and only if `J` is one of
the closed dyadic subintervals `dyadicSubinterval (Set.Icc a b) m i` for some level `m : ℕ` and
index `i : Fin (2 ^ m)`. -/
theorem mem_dyadicIntervals_Icc_iff {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} :
    J ∈ dyadicIntervals (Set.Icc a b) ↔
      ∃ (m : ℕ) (i : Fin (2 ^ m)), J = dyadicSubinterval (Set.Icc a b) m i := by
  rw [dyadicIntervals_def, Set.mem_ofPred_eq]
  constructor
  · intro hJ
    induction hJ with
    | base =>
      refine ⟨0, ⟨0, by simp⟩, ?_⟩
      rw [dyadicSubinterval_Icc_eq hab]
      simp
    | left _ ih =>
      obtain ⟨m, i, rfl⟩ := ih
      exact ⟨m + 1, ⟨2 * (i : ℕ), by have := i.isLt; omega⟩, dyadicSubinterval_Icc_left hab m i⟩
    | right _ ih =>
      obtain ⟨m, i, rfl⟩ := ih
      exact ⟨m + 1, ⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩,
        dyadicSubinterval_Icc_right hab m i⟩
  · rintro ⟨m, i, rfl⟩
    induction m with
    | zero =>
      have hi : (i : ℕ) = 0 := by have := i.isLt; omega
      have hJeq : dyadicSubinterval (Set.Icc a b) 0 i = Set.Icc a b := by
        rw [dyadicSubinterval_Icc_eq hab, hi]
        simp
      rw [hJeq]
      exact MemDyadicIntervals.base
    | succ m ih =>
      let q : Fin (2 ^ m) := ⟨(i : ℕ) / 2, by have := i.isLt; omega⟩
      have hq : MemDyadicIntervals (Set.Icc a b) (dyadicSubinterval (Set.Icc a b) m q) := ih q
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hmod | hmod
      · have hi_eq : i = ⟨2 * (q : ℕ), by have := q.isLt; omega⟩ := by
          ext
          dsimp [q]
          omega
        rw [hi_eq, ← dyadicSubinterval_Icc_left hab m q]
        exact MemDyadicIntervals.left hq
      · have hi_eq : i = ⟨2 * (q : ℕ) + 1, by have := q.isLt; omega⟩ := by
          ext
          dsimp [q]
          omega
        rw [hi_eq, ← dyadicSubinterval_Icc_right hab m q]
        exact MemDyadicIntervals.right hq

/-- Average oscillation of `f` of dyadic order `k` over `J`, defined as the arithmetic mean of
`oscOn f` over the `2 ^ k` level-`k` dyadic subintervals of `J`. -/
noncomputable def avgOsc (f : ℝ → ℝ) (J : Set ℝ) (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ j : Fin (2 ^ k), oscOn f (dyadicSubinterval J k j)

/-- Unfolding lemma for `avgOsc`. -/
theorem avgOsc_def (f : ℝ → ℝ) (J : Set ℝ) (k : ℕ) :
    avgOsc f J k = ((2 : ℝ) ^ k)⁻¹ * ∑ j : Fin (2 ^ k), oscOn f (dyadicSubinterval J k j) :=
  rfl

/-- Average dyadic oscillation is always nonnegative. -/
theorem avgOsc_nonneg (f : ℝ → ℝ) (J : Set ℝ) (k : ℕ) : 0 ≤ avgOsc f J k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ oscOn_nonneg f _)

/-- A function `f` is uniformly oscillating on `I` with exponent `β` if `f '' I` is bounded and,
for every dyadic subinterval `J ∈ dyadicIntervals I`, the order-`(k + 1)` average oscillation
`avgOsc f J (k + 1)` is asymptotically `Θ((|J| / 2 ^ (k + 1)) ^ β)` as `k → ∞`. -/
def IsUniformlyOscillatingOn (f : ℝ → ℝ) (I : Set ℝ) (β : ℝ) : Prop :=
  Bornology.IsBounded (f '' I) ∧
    ∀ J ∈ dyadicIntervals I,
      (fun k : ℕ ↦ avgOsc f J (k + 1)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ (MeasureTheory.volume.real J / (2 : ℝ) ^ (k + 1)) ^ β)

/-- Definitional characterization of `IsUniformlyOscillatingOn`. -/
@[simp, grind =]
theorem isUniformlyOscillatingOn_iff {f : ℝ → ℝ} {I : Set ℝ} {β : ℝ} :
    IsUniformlyOscillatingOn f I β ↔
      Bornology.IsBounded (f '' I) ∧
        ∀ J ∈ dyadicIntervals I,
          (fun k : ℕ ↦ avgOsc f J (k + 1)) =Θ[Filter.atTop]
            (fun k : ℕ ↦ (MeasureTheory.volume.real J / (2 : ℝ) ^ (k + 1)) ^ β) :=
  Iff.rfl

/-- A function `f` is strongly uniformly oscillating on `I` with exponent `β` if `β ∈ (0, 1)` and
there exist constants `c, C, η > 0` such that every order-connected subset `J ⊆ I` with
`0 < |J| ≤ η` has bounded image `f '' J` and satisfies `c * |J| ^ β ≤ oscOn f J ≤ C * |J| ^ β`. -/
def IsStronglyUniformlyOscillatingOn (f : ℝ → ℝ) (I : Set ℝ) (β : ℝ) : Prop :=
  β ∈ Set.Ioo 0 1 ∧
    ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
      ∀ J ⊆ I, J.OrdConnected → 0 < MeasureTheory.volume.real J →
        MeasureTheory.volume.real J ≤ η →
        Bornology.IsBounded (f '' J) ∧
          c * MeasureTheory.volume.real J ^ β ≤ oscOn f J ∧
          oscOn f J ≤ C * MeasureTheory.volume.real J ^ β

/-- Definitional characterization of `IsStronglyUniformlyOscillatingOn`. -/
@[simp, grind =]
theorem isStronglyUniformlyOscillatingOn_iff {f : ℝ → ℝ} {I : Set ℝ} {β : ℝ} :
    IsStronglyUniformlyOscillatingOn f I β ↔
      β ∈ Set.Ioo 0 1 ∧
        ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
          ∀ J ⊆ I, J.OrdConnected → 0 < MeasureTheory.volume.real J →
            MeasureTheory.volume.real J ≤ η →
            Bornology.IsBounded (f '' J) ∧
              c * MeasureTheory.volume.real J ^ β ≤ oscOn f J ∧
              oscOn f J ≤ C * MeasureTheory.volume.real J ^ β :=
  Iff.rfl

private lemma continuousOn_of_Icc_oscOn_le {f : ℝ → ℝ} {a b β C η : ℝ} (hab : a < b)
    (hβ : 0 < β) (hC : 0 < C) (hη : 0 < η)
    (hosc : ∀ u v : ℝ, u < v → Set.Icc u v ⊆ Set.Icc a b → v - u ≤ η →
      Bornology.IsBounded (f '' Set.Icc u v) ∧ oscOn f (Set.Icc u v) ≤ C * (v - u) ^ β) :
    ContinuousOn f (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  have hC1 : 0 < C + 1 := by linarith
  let r : ℝ := (ε / (C + 1)) ^ (1 / β)
  have hr : 0 < r := by positivity
  refine ⟨min (min η (b - a)) r, by positivity, fun y hy hdist ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp [hε]
  · let u : ℝ := min x y
    let v : ℝ := max x y
    have huv : u < v := min_lt_max.mpr hyx.symm
    have huv_sub : Set.Icc u v ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
    have hv_sub_u : v - u = dist y x := by
      dsimp [u, v]
      rw [max_sub_min_eq_abs, Real.dist_eq, abs_sub_comm]
    have hvu_lt_η : v - u < η := by
      rw [hv_sub_u]
      exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hvu_lt_r : v - u < r := by
      rw [hv_sub_u]
      exact hdist.trans_le (min_le_right _ _)
    obtain ⟨hbdd, hle⟩ := hosc u v huv huv_sub hvu_lt_η.le
    have hxy_le : dist (f y) (f x) ≤ oscOn f (Set.Icc u v) := by
      rw [Real.dist_eq]
      exact abs_sub_le_oscOn hbdd ⟨min_le_right x y, le_max_right x y⟩
        ⟨min_le_left x y, le_max_left x y⟩
    have hrpow_le : (v - u) ^ β ≤ ε / (C + 1) := by
      calc
        (v - u) ^ β ≤ r ^ β := Real.rpow_le_rpow (sub_pos.mpr huv).le hvu_lt_r.le hβ.le
        _ = (ε / (C + 1)) ^ (1 / β * β) := (Real.rpow_mul (by positivity) _ _).symm
        _ = ε / (C + 1) := by rw [one_div_mul_cancel hβ.ne', Real.rpow_one]
    calc
      dist (f y) (f x) ≤ oscOn f (Set.Icc u v) := hxy_le
      _ ≤ C * (v - u) ^ β := hle
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hrpow_le hC.le
      _ < (C + 1) * (ε / (C + 1)) := by
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- On a compact order-connected set `I` with nonempty interior, strong uniform oscillation is
equivalent to the corresponding two-sided oscillation estimate restricted to nondegenerate closed
subintervals `[u, v] ⊆ I`. -/
theorem isStronglyUniformlyOscillatingOn_iff_Icc {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ} :
    IsStronglyUniformlyOscillatingOn f I β ↔
      β ∈ Set.Ioo 0 1 ∧
        ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
          ∀ u v : ℝ, u < v → Set.Icc u v ⊆ I → v - u ≤ η →
            Bornology.IsBounded (f '' Set.Icc u v) ∧
              c * (v - u) ^ β ≤ oscOn f (Set.Icc u v) ∧
              oscOn f (Set.Icc u v) ≤ C * (v - u) ^ β := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  rw [isStronglyUniformlyOscillatingOn_iff]
  refine ⟨fun ⟨hβ, c, C, η, hc, hC, hη, hJ⟩ ↦ ⟨hβ, c, C, η, hc, hC, hη, ?_⟩,
    fun ⟨hβ, c, C, η, hc, hC, hη, huv_est⟩ ↦ ⟨hβ, c, C, η, hc, hC, hη, ?_⟩⟩
  · intro u v huv huv_sub huv_le
    have hvol : MeasureTheory.volume.real (Set.Icc u v) = v - u := Real.volume_real_Icc_of_le huv.le
    simpa only [hvol] using hJ (Set.Icc u v) huv_sub Set.ordConnected_Icc
      (hvol.symm ▸ sub_pos.mpr huv) (hvol.symm ▸ huv_le)
  · have hf_cont : ContinuousOn f (Set.Icc a b) :=
      continuousOn_of_Icc_oscOn_le hab hβ.1 hC hη fun u v huv hsub hle ↦
        ⟨(huv_est u v huv hsub hle).1, (huv_est u v huv hsub hle).2.2⟩
    intro J hJI hJO hJpos hJle
    have hne : J.Nonempty := by
      rcases J.eq_empty_or_nonempty with rfl | hne
      · rw [MeasureTheory.measureReal_def, MeasureTheory.measure_empty,
          ENNReal.toReal_zero] at hJpos
        exact (lt_irrefl 0 hJpos).elim
      · exact hne
    have hJbdd : Bornology.IsBounded J := isCompact_Icc.isBounded.subset hJI
    have hvol : MeasureTheory.volume.real J = sSup J - sInf J :=
      volume_real_ordConnected_eq hJbdd hJO hne
    have huv : sInf J < sSup J := sub_pos.mp (hvol ▸ hJpos)
    have hvu_le : sSup J - sInf J ≤ η := hvol ▸ hJle
    have hIcc_sub : Set.Icc (sInf J) (sSup J) ⊆ Set.Icc a b := by
      have hcl : closure J ⊆ Set.Icc a b := closure_minimal hJI isClosed_Icc
      exact Set.ordConnected_Icc.out (hcl (csInf_mem_closure hne hJbdd.bddBelow))
        (hcl (csSup_mem_closure hne hJbdd.bddAbove))
    obtain ⟨hbdd_Icc, hlo, hhi⟩ := huv_est (sInf J) (sSup J) huv hIcc_sub hvu_le
    have hosc_eq : oscOn f J = oscOn f (Set.Icc (sInf J) (sSup J)) :=
      oscOn_ordConnected_eq_Icc isCompact_Icc hf_cont hJI hJO hne
    have hJ_sub_Icc : J ⊆ Set.Icc (sInf J) (sSup J) :=
      subset_Icc_csInf_csSup hJbdd.bddBelow hJbdd.bddAbove
    exact ⟨hbdd_Icc.subset (Set.image_mono hJ_sub_Icc),
      by rwa [hvol, hosc_eq], by rwa [hvol, hosc_eq]⟩

/-- Any strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior is continuous on `I`. -/
theorem IsStronglyUniformlyOscillatingOn.continuousOn {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) : ContinuousOn f I := by
  obtain ⟨hβ, _, C, η, _, hC, hη, huv⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc hK hO hI).mp hf
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  exact continuousOn_of_Icc_oscOn_le hab hβ.1 hC hη fun u v hlt hsub hle ↦
    ⟨(huv u v hlt hsub hle).1, (huv u v hlt hsub hle).2.2⟩

/-- Any strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior has bounded image `f '' I`. -/
theorem IsStronglyUniformlyOscillatingOn.isBounded_image {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) : Bornology.IsBounded (f '' I) :=
  (hK.image_of_continuousOn (hf.continuousOn hK hO hI)).isBounded

private lemma false_of_forall_rpow_le_linear {β c M δ₀ : ℝ} (hβ₁ : β < 1)
    (hc : 0 < c) (hM : 0 < M) (hδ₀ : 0 < δ₀)
    (hbound : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → c * δ ^ β ≤ M * δ) : False := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let r : ℝ := (c / (2 * M)) ^ (1 / (1 - β))
  have hr : 0 < r := by positivity
  let δ : ℝ := min δ₀ r
  have hδ_pos : 0 < δ := lt_min hδ₀ hr
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_r : δ ≤ r := min_le_right _ _
  have hlin : c * δ ^ β ≤ M * δ := hbound δ hδ_pos hδ_le_δ₀
  have hsplit : δ = δ ^ (1 - β) * δ ^ β := by
    rw [← Real.rpow_add hδ_pos, sub_add_cancel, Real.rpow_one]
  have h_rpow_pos : 0 < δ ^ β := Real.rpow_pos_of_pos hδ_pos β
  have hc_le : c ≤ M * δ ^ (1 - β) := by
    refine le_of_mul_le_mul_right ?_ h_rpow_pos
    calc
      c * δ ^ β ≤ M * δ := hlin
      _ = M * (δ ^ (1 - β) * δ ^ β) := congrArg (M * ·) hsplit
      _ = M * δ ^ (1 - β) * δ ^ β := (mul_assoc _ _ _).symm
  have hrpow_le : δ ^ (1 - β) ≤ c / (2 * M) := by
    calc
      δ ^ (1 - β) ≤ r ^ (1 - β) := Real.rpow_le_rpow hδ_pos.le hδ_le_r h1β.le
      _ = (c / (2 * M)) ^ (1 / (1 - β) * (1 - β)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = c / (2 * M) := by rw [one_div_mul_cancel h1β.ne', Real.rpow_one]
  have hc_half : c ≤ c / 2 := by
    calc
      c ≤ M * δ ^ (1 - β) := hc_le
      _ ≤ M * (c / (2 * M)) := mul_le_mul_of_nonneg_left hrpow_le hM.le
      _ = c / 2 := by field_simp [hM.ne']
  linarith

/-- A strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior is nowhere differentiable within `I`. -/
theorem IsStronglyUniformlyOscillatingOn.not_differentiableWithinAt {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) {x : ℝ} (hx : x ∈ I) :
    ¬ DifferentiableWithinAt ℝ f I x := by
  intro hd
  obtain ⟨hβ, c, _, η, hc, _, hη, huv_est⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc hK hO hI).mp hf
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  let f' : ℝ := derivWithin f (Set.Icc a b) x
  have hlittle :
      (fun y ↦ f y - f x - (y - x) * f') =o[nhdsWithin x (Set.Icc a b)] fun y ↦ y - x := by
    simpa [f', smul_eq_mul] using hd.hasDerivWithinAt.isLittleO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hlittle.eventuallyLE
  have hba : 0 < b - a := sub_pos.mpr hab
  let δ₀ : ℝ := min (min η (b - a)) (ε / 2)
  have hδ₀ : 0 < δ₀ := by positivity
  let M : ℝ := 2 * (|f'| + 1)
  have hM : 0 < M := by positivity
  refine false_of_forall_rpow_le_linear hβ.2 hc hM hδ₀ fun δ hδ_pos hδ_le ↦ ?_
  have hδ_le_η : δ ≤ η := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_ba : δ ≤ b - a := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_lt_ε : δ < ε := by
    have hle : δ ≤ ε / 2 := hδ_le.trans (min_le_right _ _)
    linarith
  obtain ⟨u, v, huv, hv_sub_u, hsub⟩ :=
    exists_Icc_subset_inter_Icc_of_le_length hab hx hδ_pos hδ_le_ba
  have huv_Icc : Set.Icc u v ⊆ Set.Icc a b := fun t ht ↦ (hsub ht).1
  obtain ⟨hbdd, hlo, _⟩ := huv_est u v huv huv_Icc (hv_sub_u ▸ hδ_le_η)
  have hpt : ∀ y ∈ Set.Icc u v, |f y - f x| ≤ (|f'| + 1) * δ := by
    intro y hy
    obtain ⟨hyI, hyx⟩ := hsub hy
    have hy_abs : |y - x| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hyx.2], by linarith [hyx.1]⟩
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hy_abs.trans_lt hδ_lt_ε
    have herr : |f y - f x - (y - x) * f'| ≤ |y - x| := by
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hball ⟨hy_ball, hyI⟩
    calc
      |f y - f x| = |(f y - f x - (y - x) * f') + (y - x) * f'| := by ring_nf
      _ ≤ |f y - f x - (y - x) * f'| + |(y - x) * f'| := abs_add_le _ _
      _ ≤ |y - x| + |y - x| * |f'| := by rw [abs_mul]; linarith
      _ = (|f'| + 1) * |y - x| := by ring
      _ ≤ (|f'| + 1) * δ := mul_le_mul_of_nonneg_left hy_abs (by positivity)
  have hosc_le : oscOn f (Set.Icc u v) ≤ M * δ := by
    rw [oscOn_le_iff hbdd (by positivity)]
    intro y hy z hz
    have hy_le := hpt y hy
    have hz_le := hpt z hz
    calc
      |f y - f z| = |(f y - f x) - (f z - f x)| := by ring_nf
      _ ≤ |f y - f x| + |f z - f x| := abs_sub _ _
      _ ≤ (|f'| + 1) * δ + (|f'| + 1) * δ := add_le_add hy_le hz_le
      _ = M * δ := by dsimp [M]; ring
  calc
    c * δ ^ β = c * (v - u) ^ β := by rw [hv_sub_u]
    _ ≤ oscOn f (Set.Icc u v) := hlo
    _ ≤ M * δ := hosc_le

/-- A strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior is not differentiable at any interior point of `I`. -/
theorem IsStronglyUniformlyOscillatingOn.not_differentiableAt {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) {x : ℝ} (hx : x ∈ interior I) :
    ¬ DifferentiableAt ℝ f x := fun hd ↦
  hf.not_differentiableWithinAt hK hO hI (interior_subset hx) hd.differentiableWithinAt

/-- Negative benchmark: no Lipschitz function on a compact order-connected set `I` with nonempty
interior can be strongly uniformly oscillating for any exponent `β : ℝ`. -/
theorem not_isStronglyUniformlyOscillatingOn_of_lipschitzOnWith {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {K : NNReal}
    (hlip : LipschitzOnWith K f I) (β : ℝ) :
    ¬ IsStronglyUniformlyOscillatingOn f I β := by
  intro hf
  obtain ⟨hβ, c, _, η, hc, _, hη, huv_est⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc hK hO hI).mp hf
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  have hba : 0 < b - a := sub_pos.mpr hab
  let δ₀ : ℝ := min η (b - a)
  have hδ₀ : 0 < δ₀ := lt_min hη hba
  let M : ℝ := (K : ℝ) + 1
  have hM : 0 < M := by positivity
  refine false_of_forall_rpow_le_linear hβ.2 hc hM hδ₀ fun δ hδ_pos hδ_le ↦ ?_
  have hδ_le_η : δ ≤ η := hδ_le.trans (min_le_left _ _)
  have hδ_le_ba : δ ≤ b - a := hδ_le.trans (min_le_right _ _)
  have huv : a < a + δ := by linarith
  have hsub : Set.Icc a (a + δ) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc le_rfl (by linarith)
  have hlen : a + δ - a = δ := by ring
  obtain ⟨hbdd, hlo, _⟩ := huv_est a (a + δ) huv hsub (by linarith)
  have hosc_le : oscOn f (Set.Icc a (a + δ)) ≤ M * δ := by
    rw [oscOn_le_iff hbdd (by positivity)]
    intro x hx y hy
    have hdist_xy : dist x y ≤ δ := by
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
    calc
      |f x - f y| = dist (f x) (f y) := (Real.dist_eq _ _).symm
      _ ≤ (K : ℝ) * dist x y := hlip.dist_le_mul x (hsub hx) y (hsub hy)
      _ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_left hdist_xy K.coe_nonneg
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hδ_pos.le
  calc
    c * δ ^ β = c * (a + δ - a) ^ β := by rw [hlen]
    _ ≤ oscOn f (Set.Icc a (a + δ)) := hlo
    _ ≤ M * δ := hosc_le

end Monofractal
