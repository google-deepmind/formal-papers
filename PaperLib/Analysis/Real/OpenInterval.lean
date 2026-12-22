/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Open Intervals, Connected Components, Lebesgue Density, and Darboux Criteria

This module develops foundational real-analysis infrastructure for nonempty open intervals on `ℝ`:

1. **Open-interval predicate and extended-real endpoint calculus**: `Real.IsOpenInterval` (nonempty,
   open, order-connected subsets of `ℝ`), extended-real infima and suprema `Real.eInf`, `Real.eSup`,
   extended-real open intervals `Real.eIoo`, and the exact endpoint identification
   `I = Real.eIoo (Real.eInf I) (Real.eSup I)`.
2. **Minkowski midpoint and reflection sets**: `Real.midpointSet` and `Real.reflectSet`, their
   pointwise algebraic descriptions `(2 : ℝ)⁻¹ • (S + T)` and `(2 : ℝ) • M - S`, openness and
   order-connectedness closure properties for nonempty open intervals, involution and subset duality
   for point reflections, and exact extended-real endpoint transformation rules.
3. **Open-set component decomposition**: countable pairwise-disjoint open-interval decomposition
   of arbitrary open subsets of `ℝ` (`Real.isOpen_eq_sUnion_countable_openIntervals`) and the
   finite-or-countably-infinite indexed form
   (`Real.exists_indexed_openIntervals_of_isOpen_nonempty`) for nonempty open sets.
4. **Lebesgue density and right-interval positivity**: existence of a Lebesgue density-one point
   (`Real.exists_density_one_point_of_volume_pos`) and a point `s ∈ A` satisfying
   `0 < volume (A ∩ Set.Icc s (s + δ))` for all `δ > 0`
   (`Real.exists_mem_forall_volume_inter_Icc_pos`) for every null-measurable set of positive
   Lebesgue measure.
5. **Derivative measurability and a.e.-zero rigidity**: almost-everywhere and null measurability of
   a derivative on an open set (`Real.aemeasurable_of_hasDerivAt_on_isOpen`,
   `Real.nullMeasurable_of_hasDerivAt_on_isOpen`), and everywhere-vanishing of any everywhere
   derivative on an open interval that vanishes almost everywhere
   (`Real.eqOn_zero_of_hasDerivAt_of_ae_eq_zero`).
6. **Strict open-interval Darboux criteria and Hamel basis cardinality**: the open-interval
   formulation of `Real.IsDarbouxOn` (`Real.isDarbouxOn_iff_Ioo`), global Darboux and
   nowhere-continuity criteria via images of open intervals, continuum cardinality of every
   `ℚ`-basis of `ℝ` (`Real.cardinalMk_basis_rat_eq_continuum`), and existence of a Hamel basis of
   `ℝ` over `ℚ` containing `1` (`Real.exists_hamelBasis_one_mem`).

## Main declarations

* `Real.IsOpenInterval`, `Real.isOpenInterval_def`, `Real.isOpenInterval_iff`,
  `Real.IsOpenInterval.nonempty`, `Real.IsOpenInterval.isOpen`,
  `Real.IsOpenInterval.ordConnected`, `Real.IsOpenInterval.convex`, `Real.isOpenInterval_univ`,
  `Real.isOpenInterval_Ioo`, `Real.isOpenInterval_Ioi`, `Real.isOpenInterval_Iio`.
* `Real.eInf`, `Real.eSup`, `Real.eIoo`, `Real.mem_eIoo`, `Real.isOpenInterval_eIoo`,
  `Real.IsOpenInterval.eInf_lt_eSup`, `Real.IsOpenInterval.eq_eIoo`, `Real.eInf_eIoo_of_lt`,
  `Real.eSup_eIoo_of_lt`, `Real.eInf_lt_coe_of_mem_isOpen`, `Real.coe_lt_eSup_of_mem_isOpen`.
* `Real.midpointSet`, `Real.reflectSet`, `Real.IsOpenInterval.midpointSet`,
  `Real.isOpenInterval_midpointSet_of_nonempty_ordConnected_right`,
  `Real.isOpenInterval_midpointSet_of_nonempty_ordConnected_left`,
  `Real.IsOpenInterval.reflectSet_singleton`, `Real.reflectSet_Icc`.
* `Real.isOpen_eq_sUnion_countable_openIntervals`,
  `Real.exists_indexed_openIntervals_of_isOpen_nonempty`.
* `Real.exists_density_one_point_of_volume_pos`,
  `Real.exists_mem_forall_volume_inter_Icc_pos`.
* `Real.eqOn_zero_of_hasDerivAt_of_ae_eq_zero`, `Real.aemeasurable_of_hasDerivAt_on_isOpen`,
  `Real.nullMeasurable_of_hasDerivAt_on_isOpen`.
* `Real.isDarbouxOn_iff_Ioo`, `Real.isDarbouxOn_of_forall_openInterval_image_univ`,
  `Real.isDarbouxOn_of_forall_openInterval_Ioo_subset_image`,
  `Real.not_continuousAt_of_forall_openInterval_Ioo_subset_image`,
  `Real.not_continuousAt_of_forall_openInterval_image_univ`.
* `Real.cardinalMk_basis_rat_eq_continuum`, `Real.cardinalMk_range_basis_rat_eq_continuum`,
  `Real.exists_hamelBasis_one_mem`.

## References

* Péter Tóth, *Measurable solutions of an alternative functional equation*, arXiv:2508.17118
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal Interval Pointwise Topology

namespace Real

/-! ### 1. Open Intervals and Extended-Real Endpoints -/

/-- A subset `I : Set ℝ` is a nonempty open interval if it is nonempty, open, and
order-connected. -/
def IsOpenInterval (I : Set ℝ) : Prop :=
  I.Nonempty ∧ IsOpen I ∧ I.OrdConnected

/-- Definitional expansion of `Real.IsOpenInterval`. -/
theorem isOpenInterval_def (I : Set ℝ) :
    IsOpenInterval I = (I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) :=
  rfl

/-- Characterization of `Real.IsOpenInterval`. -/
@[simp, grind =]
theorem isOpenInterval_iff {I : Set ℝ} :
    IsOpenInterval I ↔ I.Nonempty ∧ IsOpen I ∧ I.OrdConnected :=
  Iff.rfl

/-- Every open interval is nonempty. -/
theorem IsOpenInterval.nonempty {I : Set ℝ} (hI : IsOpenInterval I) : I.Nonempty :=
  hI.1

/-- Every open interval is an open subset of `ℝ`. -/
theorem IsOpenInterval.isOpen {I : Set ℝ} (hI : IsOpenInterval I) : IsOpen I :=
  hI.2.1

/-- Every open interval is order-connected. -/
theorem IsOpenInterval.ordConnected {I : Set ℝ} (hI : IsOpenInterval I) : I.OrdConnected :=
  hI.2.2

/-- Every open interval in `ℝ` is convex. -/
theorem IsOpenInterval.convex {I : Set ℝ} (hI : IsOpenInterval I) : Convex ℝ I :=
  convex_iff_ordConnected.mpr hI.ordConnected

/-- Every open interval in `ℝ` is preconnected. -/
theorem IsOpenInterval.isPreconnected {I : Set ℝ} (hI : IsOpenInterval I) : IsPreconnected I :=
  isPreconnected_iff_ordConnected.mpr hI.ordConnected

/-- Every open interval in `ℝ` is connected. -/
theorem IsOpenInterval.isConnected {I : Set ℝ} (hI : IsOpenInterval I) : IsConnected I :=
  ⟨hI.nonempty, hI.isPreconnected⟩

/-- The full real line `Set.univ` is a nonempty open interval. -/
theorem isOpenInterval_univ : IsOpenInterval (Set.univ : Set ℝ) :=
  ⟨Set.univ_nonempty, isOpen_univ, Set.ordConnected_univ⟩

/-- For `a < b`, the open interval `Set.Ioo a b` satisfies `Real.IsOpenInterval`. -/
theorem isOpenInterval_Ioo {a b : ℝ} (hab : a < b) : IsOpenInterval (Set.Ioo a b) :=
  ⟨Set.nonempty_Ioo.mpr hab, isOpen_Ioo, Set.ordConnected_Ioo⟩

/-- Every upper open ray `Set.Ioi a` satisfies `Real.IsOpenInterval`. -/
theorem isOpenInterval_Ioi (a : ℝ) : IsOpenInterval (Set.Ioi a) :=
  ⟨Set.nonempty_Ioi, isOpen_Ioi, Set.ordConnected_Ioi⟩

/-- Every lower open ray `Set.Iio b` satisfies `Real.IsOpenInterval`. -/
theorem isOpenInterval_Iio (b : ℝ) : IsOpenInterval (Set.Iio b) :=
  ⟨Set.nonempty_Iio, isOpen_Iio, Set.ordConnected_Iio⟩

/-- The empty set is not a nonempty open interval. -/
theorem not_isOpenInterval_empty : ¬ IsOpenInterval (∅ : Set ℝ) :=
  fun h ↦ by simpa using h.nonempty

/-- No closed bounded interval `Set.Icc a b` satisfies `Real.IsOpenInterval`. -/
theorem not_isOpenInterval_Icc (a b : ℝ) : ¬ IsOpenInterval (Set.Icc a b) := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h.isOpen a ha
  have hmem : a - ε / 2 ∈ Set.Icc a b :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  linarith [hmem.1]

/-- A nonempty intersection of two open intervals is an open interval. -/
theorem IsOpenInterval.inter {I J : Set ℝ} (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hne : (I ∩ J).Nonempty) : IsOpenInterval (I ∩ J) :=
  ⟨hne, hI.isOpen.inter hJ.isOpen, hI.ordConnected.inter hJ.ordConnected⟩

/-- The extended-real infimum of a subset `s : Set ℝ`. -/
noncomputable def eInf (s : Set ℝ) : EReal :=
  sInf (((↑) : ℝ → EReal) '' s)

/-- The extended-real supremum of a subset `s : Set ℝ`. -/
noncomputable def eSup (s : Set ℝ) : EReal :=
  sSup (((↑) : ℝ → EReal) '' s)

/-- The open interval `{x : ℝ | α < (x : EReal) ∧ (x : EReal) < β}` with extended-real endpoints
`α, β : EReal`. -/
def eIoo (α β : EReal) : Set ℝ :=
  {x : ℝ | α < (x : EReal) ∧ (x : EReal) < β}

/-- Definitional expansion of `Real.eInf`. -/
theorem eInf_def (s : Set ℝ) : eInf s = sInf (((↑) : ℝ → EReal) '' s) :=
  rfl

/-- Definitional expansion of `Real.eSup`. -/
theorem eSup_def (s : Set ℝ) : eSup s = sSup (((↑) : ℝ → EReal) '' s) :=
  rfl

/-- Definitional expansion of `Real.eIoo`. -/
theorem eIoo_def (α β : EReal) : eIoo α β = {x : ℝ | α < (x : EReal) ∧ (x : EReal) < β} :=
  rfl

/-- Membership characterization for `Real.eIoo`. -/
@[simp, grind =]
theorem mem_eIoo {α β : EReal} {x : ℝ} :
    x ∈ eIoo α β ↔ α < (x : EReal) ∧ (x : EReal) < β :=
  Iff.rfl

/-- When `β ≤ α` in `EReal`, `Real.eIoo α β` is empty. -/
theorem eIoo_eq_empty_of_le {α β : EReal} (h : β ≤ α) : eIoo α β = ∅ := by
  ext x
  simp only [mem_eIoo, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hx
  exact (hx.trans_le' h).le

/-- Every degenerate extended-real open interval `Real.eIoo α α` is empty. -/
@[simp]
theorem eIoo_self (α : EReal) : eIoo α α = ∅ :=
  eIoo_eq_empty_of_le le_rfl

/-- `Real.eIoo ⊥ ⊤` is all of `ℝ`. -/
theorem eIoo_bot_top : eIoo ⊥ ⊤ = Set.univ := by
  ext x
  simp [EReal.bot_lt_coe, EReal.coe_lt_top]

/-- On coerced real endpoints, `Real.eIoo (a : EReal) (b : EReal)` equals `Set.Ioo a b`. -/
theorem eIoo_coe_coe (a b : ℝ) : eIoo (a : EReal) (b : EReal) = Set.Ioo a b := by
  ext x
  simp [EReal.coe_lt_coe_iff]

/-- `Real.eIoo (a : EReal) ⊤` equals `Set.Ioi a`. -/
theorem eIoo_coe_top (a : ℝ) : eIoo (a : EReal) ⊤ = Set.Ioi a := by
  ext x
  simp [EReal.coe_lt_coe_iff, EReal.coe_lt_top]

/-- `Real.eIoo ⊥ (b : EReal)` equals `Set.Iio b`. -/
theorem eIoo_bot_coe (b : ℝ) : eIoo ⊥ (b : EReal) = Set.Iio b := by
  ext x
  simp [EReal.coe_lt_coe_iff, EReal.bot_lt_coe]

/-- Every extended-real open interval `Real.eIoo α β` is open in `ℝ`. -/
theorem isOpen_eIoo (α β : EReal) : IsOpen (eIoo α β) := by
  have heq : eIoo α β = ((↑) : ℝ → EReal) ⁻¹' Set.Ioo α β := rfl
  rw [heq]
  exact isOpen_Ioo.preimage continuous_coe_real_ereal

/-- Every extended-real open interval `Real.eIoo α β` is order-connected. -/
theorem ordConnected_eIoo (α β : EReal) : (eIoo α β).OrdConnected := by
  have heq : eIoo α β = ((↑) : ℝ → EReal) ⁻¹' Set.Ioo α β := rfl
  rw [heq]
  exact Set.ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone

/-- `Real.eIoo α β` is nonempty if and only if `α < β`. -/
theorem eIoo_nonempty_iff {α β : EReal} : (eIoo α β).Nonempty ↔ α < β :=
  ⟨fun ⟨_, hx⟩ ↦ hx.1.trans hx.2, fun h ↦ EReal.lt_iff_exists_real_btwn.mp h⟩

/-- Whenever `α < β` in `EReal`, `Real.eIoo α β` is a nonempty open interval. -/
theorem isOpenInterval_eIoo {α β : EReal} (h : α < β) : IsOpenInterval (eIoo α β) :=
  ⟨eIoo_nonempty_iff.mpr h, isOpen_eIoo α β, ordConnected_eIoo α β⟩

/-- For any `x ∈ s`, `Real.eInf s ≤ (x : EReal)`. -/
theorem eInf_le_coe {s : Set ℝ} {x : ℝ} (hx : x ∈ s) : eInf s ≤ (x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- For any `x ∈ s`, `(x : EReal) ≤ Real.eSup s`. -/
theorem coe_le_eSup {s : Set ℝ} {x : ℝ} (hx : x ∈ s) : (x : EReal) ≤ eSup s :=
  le_sSup ⟨x, hx, rfl⟩

/-- If `U` is open in `ℝ` and `x ∈ U`, then `Real.eInf U < (x : EReal)`. -/
theorem eInf_lt_coe_of_mem_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    eInf U < (x : EReal) := by
  obtain ⟨a, b, hxab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  have hmid_mem : (a + x) / 2 ∈ U := habU ⟨by linarith [hxab.1], by linarith [hxab.1, hxab.2]⟩
  exact (eInf_le_coe hmid_mem).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [hxab.1]))

/-- If `U` is open in `ℝ` and `x ∈ U`, then `(x : EReal) < Real.eSup U`. -/
theorem coe_lt_eSup_of_mem_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    (x : EReal) < eSup U := by
  obtain ⟨a, b, hxab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  have hmid_mem : (x + b) / 2 ∈ U := habU ⟨by linarith [hxab.1, hxab.2], by linarith [hxab.2]⟩
  exact (EReal.coe_lt_coe_iff.mpr (by linarith [hxab.2])).trans_le (coe_le_eSup hmid_mem)

/-- For every open interval `I`, `Real.eInf I < Real.eSup I`. -/
theorem IsOpenInterval.eInf_lt_eSup {I : Set ℝ} (hI : IsOpenInterval I) : eInf I < eSup I := by
  obtain ⟨x, hx⟩ := hI.nonempty
  exact (eInf_lt_coe_of_mem_isOpen hI.isOpen hx).trans (coe_lt_eSup_of_mem_isOpen hI.isOpen hx)

/-- Every nonempty open interval `I` equals `Real.eIoo (Real.eInf I) (Real.eSup I)`. -/
theorem IsOpenInterval.eq_eIoo {I : Set ℝ} (hI : IsOpenInterval I) :
    I = eIoo (eInf I) (eSup I) := by
  ext x
  refine ⟨fun hx ↦ ⟨eInf_lt_coe_of_mem_isOpen hI.isOpen hx, coe_lt_eSup_of_mem_isOpen hI.isOpen hx⟩,
    fun ⟨hinf, hsup⟩ ↦ ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := sInf_lt_iff.mp hinf
  obtain ⟨_, ⟨z, hz, rfl⟩, hxz⟩ := lt_sSup_iff.mp hsup
  exact hI.ordConnected.out hy hz
    ⟨(EReal.coe_lt_coe_iff.mp hyx).le, (EReal.coe_lt_coe_iff.mp hxz).le⟩

/-- For `α < β` in `EReal`, `Real.eInf (Real.eIoo α β) = α`. -/
theorem eInf_eIoo_of_lt {α β : EReal} (h : α < β) : eInf (eIoo α β) = α := by
  refine le_antisymm ?_ (le_sInf ?_)
  · by_contra! hlt
    obtain ⟨x, hax, hxm⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_min hlt h)
    have hmem : x ∈ eIoo α β := ⟨hax, lt_of_lt_of_le hxm (min_le_right _ _)⟩
    exact not_le_of_gt (lt_of_lt_of_le hxm (min_le_left _ _)) (eInf_le_coe hmem)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1.le

/-- For `α < β` in `EReal`, `Real.eSup (Real.eIoo α β) = β`. -/
theorem eSup_eIoo_of_lt {α β : EReal} (h : α < β) : eSup (eIoo α β) = β := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2.le
  · by_contra! hlt
    obtain ⟨x, hmx, hxb⟩ := EReal.lt_iff_exists_real_btwn.mp (max_lt hlt h)
    have hmem : x ∈ eIoo α β := ⟨lt_of_le_of_lt (le_max_right _ _) hmx, hxb⟩
    exact not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hmx) (coe_le_eSup hmem)

/-- Monotonicity of `Real.eIoo` in its extended-real endpoints. -/
theorem eIoo_subset_eIoo {α₁ β₁ α₂ β₂ : EReal} (hα : α₂ ≤ α₁) (hβ : β₁ ≤ β₂) :
    eIoo α₁ β₁ ⊆ eIoo α₂ β₂ :=
  fun _ hx ↦ ⟨hα.trans_lt hx.1, hx.2.trans_le hβ⟩

/-- A subset `I : Set ℝ` satisfies `Real.IsOpenInterval` if and only if it is of the form
`Real.eIoo α β` for some `α < β` in `EReal`. -/
theorem isOpenInterval_iff_exists_eIoo {I : Set ℝ} :
    IsOpenInterval I ↔ ∃ α β : EReal, α < β ∧ I = eIoo α β :=
  ⟨fun hI ↦ ⟨eInf I, eSup I, hI.eInf_lt_eSup, hI.eq_eIoo⟩,
    fun ⟨_, _, hlt, heq⟩ ↦ heq ▸ isOpenInterval_eIoo hlt⟩

/-! ### 2. Minkowski Midpoint Sets and Point Reflections -/

/-- The Minkowski midpoint set `{(x + y) / 2 | x ∈ S, y ∈ T}` of two subsets `S, T : Set ℝ`. -/
noncomputable def midpointSet (S T : Set ℝ) : Set ℝ :=
  Set.image2 (fun x y ↦ (x + y) / 2) S T

/-- Definitional expansion of `Real.midpointSet`. -/
theorem midpointSet_def (S T : Set ℝ) :
    midpointSet S T = Set.image2 (fun x y ↦ (x + y) / 2) S T :=
  rfl

/-- Membership characterization for `Real.midpointSet`. -/
@[simp, grind =]
theorem mem_midpointSet {S T : Set ℝ} {z : ℝ} :
    z ∈ midpointSet S T ↔ ∃ x ∈ S, ∃ y ∈ T, (x + y) / 2 = z :=
  Iff.rfl

/-- `Real.midpointSet` is symmetric in its two set arguments. -/
theorem midpointSet_comm (S T : Set ℝ) : midpointSet S T = midpointSet T S := by
  ext z
  simp only [mem_midpointSet]
  exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, by linarith⟩,
    fun ⟨y, hy, x, hx, hyx⟩ ↦ ⟨x, hx, y, hy, by linarith⟩⟩

/-- Pointwise algebraic identity `Real.midpointSet S T = (2 : ℝ)⁻¹ • (S + T)`. -/
theorem midpointSet_eq_smul_add (S T : Set ℝ) :
    midpointSet S T = (2 : ℝ)⁻¹ • (S + T) := by
  ext z
  simp only [mem_midpointSet, Set.mem_smul_set, Set.mem_add, smul_eq_mul]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, by ring⟩

/-- If `S` is open in `ℝ`, then `Real.midpointSet S T` is open for any `T : Set ℝ`. -/
theorem isOpen_midpointSet_left {S : Set ℝ} (hS : IsOpen S) (T : Set ℝ) :
    IsOpen (midpointSet S T) := by
  have hunion : midpointSet S T = ⋃ y ∈ T, (fun x ↦ (x + y) / 2) '' S := by
    ext z
    simp only [mem_midpointSet, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h⟩,
      fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h⟩⟩
  rw [hunion]
  refine isOpen_biUnion fun y _ ↦ ?_
  have hmap : IsOpenMap (fun x : ℝ ↦ (x + y) / 2) :=
    (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num)).isOpenMap.comp
      (Homeomorph.addRight y).isOpenMap
  simpa only [div_eq_mul_inv] using hmap S hS

/-- If `T` is open in `ℝ`, then `Real.midpointSet S T` is open for any `S : Set ℝ`. -/
theorem isOpen_midpointSet_right (S : Set ℝ) {T : Set ℝ} (hT : IsOpen T) :
    IsOpen (midpointSet S T) := by
  rw [midpointSet_comm]
  exact isOpen_midpointSet_left hT S

/-- If `S` and `T` are order-connected subsets of `ℝ`, then `Real.midpointSet S T` is
order-connected. -/
theorem ordConnected_midpointSet {S T : Set ℝ} (hS : S.OrdConnected) (hT : T.OrdConnected) :
    (midpointSet S T).OrdConnected := by
  rw [midpointSet_eq_smul_add, ← convex_iff_ordConnected]
  exact ((convex_iff_ordConnected.mpr hS).add (convex_iff_ordConnected.mpr hT)).smul (2 : ℝ)⁻¹

/-- The Minkowski midpoint set of two nonempty open intervals is a nonempty open interval. -/
theorem IsOpenInterval.midpointSet {S T : Set ℝ} (hS : IsOpenInterval S) (hT : IsOpenInterval T) :
    IsOpenInterval (midpointSet S T) := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨y, hy⟩ := hT.nonempty
  exact ⟨⟨(x + y) / 2, x, hx, y, hy, rfl⟩, isOpen_midpointSet_left hS.isOpen T,
    ordConnected_midpointSet hS.ordConnected hT.ordConnected⟩

/-- If `S` is a nonempty open interval and `T` is nonempty and order-connected, then
`Real.midpointSet S T` is a nonempty open interval. -/
theorem isOpenInterval_midpointSet_of_nonempty_ordConnected_right {S T : Set ℝ}
    (hS : IsOpenInterval S) (hT_ne : T.Nonempty) (hT_ord : T.OrdConnected) :
    IsOpenInterval (midpointSet S T) := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨y, hy⟩ := hT_ne
  exact ⟨⟨(x + y) / 2, x, hx, y, hy, rfl⟩, isOpen_midpointSet_left hS.isOpen T,
    ordConnected_midpointSet hS.ordConnected hT_ord⟩

/-- If `S` is nonempty and order-connected and `T` is a nonempty open interval, then
`Real.midpointSet S T` is a nonempty open interval. -/
theorem isOpenInterval_midpointSet_of_nonempty_ordConnected_left {S T : Set ℝ}
    (hS_ne : S.Nonempty) (hS_ord : S.OrdConnected) (hT : IsOpenInterval T) :
    IsOpenInterval (midpointSet S T) := by
  rw [midpointSet_comm]
  exact isOpenInterval_midpointSet_of_nonempty_ordConnected_right hT hS_ne hS_ord

/-- The reflection `{2 * m - x | m ∈ M, x ∈ S}` of a set `S : Set ℝ` across `M : Set ℝ`. -/
def reflectSet (S M : Set ℝ) : Set ℝ :=
  Set.image2 (fun m x ↦ 2 * m - x) M S

/-- Definitional expansion of `Real.reflectSet`. -/
theorem reflectSet_def (S M : Set ℝ) :
    reflectSet S M = Set.image2 (fun m x ↦ 2 * m - x) M S :=
  rfl

/-- Membership characterization for `Real.reflectSet`. -/
@[simp, grind =]
theorem mem_reflectSet {S M : Set ℝ} {z : ℝ} :
    z ∈ reflectSet S M ↔ ∃ m ∈ M, ∃ x ∈ S, 2 * m - x = z :=
  Iff.rfl

/-- Pointwise algebraic identity `Real.reflectSet S M = (2 : ℝ) • M - S`. -/
theorem reflectSet_eq_smul_sub (S M : Set ℝ) :
    reflectSet S M = (2 : ℝ) • M - S := by
  ext z
  simp only [mem_reflectSet, Set.mem_sub, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact ⟨2 * m, ⟨m, hm, rfl⟩, x, hx, rfl⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, x, hx, rfl⟩
    exact ⟨m, hm, x, hx, rfl⟩

/-- Membership in the point reflection `Real.reflectSet S {m}` reduces to `2 * m - z ∈ S`. -/
theorem mem_reflectSet_singleton_iff {S : Set ℝ} {m z : ℝ} :
    z ∈ reflectSet S {m} ↔ 2 * m - z ∈ S := by
  simp only [mem_reflectSet, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨x, hx, hzx⟩ ↦ by convert hx using 1; linarith, fun hz ↦ ⟨2 * m - z, hz, by ring⟩⟩

/-- Point reflection across `m` is an involution on `Set ℝ`. -/
theorem reflectSet_singleton_involutive (S : Set ℝ) (m : ℝ) :
    reflectSet (reflectSet S {m}) {m} = S := by
  ext z
  simp only [mem_reflectSet_singleton_iff]
  have hid : 2 * m - (2 * m - z) = z := by ring
  rw [hid]

/-- Subset duality for point reflections across `m`. -/
theorem reflectSet_singleton_subset_iff {S T : Set ℝ} {m : ℝ} :
    reflectSet S {m} ⊆ T ↔ S ⊆ reflectSet T {m} := by
  constructor <;> intro h z hz
  · rw [mem_reflectSet_singleton_iff]
    exact h (mem_reflectSet_singleton_iff.mpr (by simpa only [sub_sub_cancel] using hz))
  · rw [mem_reflectSet_singleton_iff] at hz
    have hmem : 2 * m - (2 * m - z) ∈ T := mem_reflectSet_singleton_iff.mp (h hz)
    simpa only [sub_sub_cancel] using hmem

/-- If `S` is open in `ℝ`, then `Real.reflectSet S M` is open for any `M : Set ℝ`. -/
theorem isOpen_reflectSet_left {S : Set ℝ} (hS : IsOpen S) (M : Set ℝ) :
    IsOpen (reflectSet S M) := by
  have hunion : reflectSet S M = ⋃ m ∈ M, (fun x ↦ 2 * m - x) '' S := by
    ext z
    simp only [mem_reflectSet, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨m, hm, x, hx, h⟩ ↦ ⟨m, hm, x, hx, h⟩,
      fun ⟨m, hm, x, hx, h⟩ ↦ ⟨m, hm, x, hx, h⟩⟩
  rw [hunion]
  refine isOpen_biUnion fun m _ ↦ ?_
  have hmap : IsOpenMap (fun x : ℝ ↦ 2 * m - x) :=
    (Homeomorph.subLeft (2 * m)).isOpenMap
  exact hmap S hS

/-- If `M` is open in `ℝ`, then `Real.reflectSet S M` is open for any `S : Set ℝ`. -/
theorem isOpen_reflectSet_right (S : Set ℝ) {M : Set ℝ} (hM : IsOpen M) :
    IsOpen (reflectSet S M) := by
  have hunion : reflectSet S M = ⋃ x ∈ S, (fun m ↦ 2 * m - x) '' M := by
    ext z
    simp only [mem_reflectSet, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨m, hm, x, hx, h⟩ ↦ ⟨x, hx, m, hm, h⟩,
      fun ⟨x, hx, m, hm, h⟩ ↦ ⟨m, hm, x, hx, h⟩⟩
  rw [hunion]
  refine isOpen_biUnion fun x _ ↦ ?_
  have hmap : IsOpenMap (fun m : ℝ ↦ 2 * m - x) :=
    (Homeomorph.subRight x).isOpenMap.comp (Homeomorph.mulLeft₀ (2 : ℝ) (by norm_num)).isOpenMap
  exact hmap M hM

/-- Point reflection preserves order-connectedness. -/
theorem ordConnected_reflectSet_singleton {S : Set ℝ} (hS : S.OrdConnected) (m : ℝ) :
    (reflectSet S {m}).OrdConnected := by
  have hpre : reflectSet S {m} = (fun z : ℝ ↦ 2 * m - z) ⁻¹' S := by
    ext z
    exact mem_reflectSet_singleton_iff
  rw [hpre]
  exact hS.preimage_anti fun _ _ hxy ↦ sub_le_sub_left hxy (2 * m)

/-- Point reflection preserves nonempty open intervals. -/
theorem IsOpenInterval.reflectSet_singleton {I : Set ℝ} (hI : IsOpenInterval I) (m : ℝ) :
    IsOpenInterval (reflectSet I {m}) := by
  obtain ⟨x, hx⟩ := hI.nonempty
  exact ⟨⟨2 * m - x, m, Set.mem_singleton m, x, hx, rfl⟩,
    isOpen_reflectSet_left hI.isOpen {m},
    ordConnected_reflectSet_singleton hI.ordConnected m⟩

/-- Explicit formula for the point reflection of a closed interval `Set.Icc a b`. -/
theorem reflectSet_Icc (a b m : ℝ) :
    reflectSet (Set.Icc a b) {m} = Set.Icc (2 * m - b) (2 * m - a) := by
  ext z
  rw [mem_reflectSet_singleton_iff, Set.mem_Icc, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Explicit formula for the point reflection of an open interval `Set.Ioo a b`. -/
theorem reflectSet_Ioo (a b m : ℝ) :
    reflectSet (Set.Ioo a b) {m} = Set.Ioo (2 * m - b) (2 * m - a) := by
  ext z
  rw [mem_reflectSet_singleton_iff, Set.mem_Ioo, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The extended-real infimum of `Real.reflectSet S {m}` equals `((2 * m : ℝ) : EReal) - eSup S`. -/
theorem eInf_reflectSet_singleton (S : Set ℝ) (m : ℝ) :
    eInf (reflectSet S {m}) = ((2 * m : ℝ) : EReal) - eSup S := by
  rw [eInf_def, eSup_def, EReal.coe_sub_sSup_image]
  congr 1
  ext y
  simp only [Set.mem_image, mem_reflectSet_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((2 * m - x : ℝ) : EReal), ⟨2 * m - x, hx, rfl⟩, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨2 * m - x, ?_, ?_⟩
    · simpa [sub_sub_cancel] using hx
    · rw [← EReal.coe_sub]

/-- The extended-real supremum of `Real.reflectSet S {m}` equals
`((2 * m : ℝ) : EReal) - eInf S`. -/
theorem eSup_reflectSet_singleton (S : Set ℝ) (m : ℝ) :
    eSup (reflectSet S {m}) = ((2 * m : ℝ) : EReal) - eInf S := by
  rw [eSup_def, eInf_def, EReal.coe_sub_sInf_image]
  congr 1
  ext y
  simp only [Set.mem_image, mem_reflectSet_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((2 * m - x : ℝ) : EReal), ⟨2 * m - x, hx, rfl⟩, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨2 * m - x, ?_, ?_⟩
    · simpa [sub_sub_cancel] using hx
    · rw [← EReal.coe_sub]

/-! ### 3. Connected-Component Decomposition of Open Subsets of `ℝ` -/

private lemma connectedComponentIn_eq_or_disjoint {U : Set ℝ} {x y : ℝ} :
    connectedComponentIn U x = connectedComponentIn U y ∨
      Disjoint (connectedComponentIn U x) (connectedComponentIn U y) := by
  by_cases h : (connectedComponentIn U x ∩ connectedComponentIn U y).Nonempty
  · obtain ⟨z, hzx, hzy⟩ := h
    exact Or.inl ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- Every open subset `U : Set ℝ` is the union of a countable pairwise-disjoint collection of
nonempty open intervals (its connected components). -/
theorem isOpen_eq_sUnion_countable_openIntervals {U : Set ℝ} (hU : IsOpen U) :
    ∃ 𝒞 : Set (Set ℝ), 𝒞.Countable ∧ 𝒞.Pairwise Disjoint ∧
      (∀ I ∈ 𝒞, IsOpenInterval I) ∧ ⋃₀ 𝒞 = U := by
  let 𝒞 : Set (Set ℝ) := {I : Set ℝ | ∃ x ∈ U, I = connectedComponentIn U x}
  have hmem : ∀ I ∈ 𝒞, IsOpenInterval I := by
    rintro I ⟨x, hxU, rfl⟩
    exact ⟨⟨x, mem_connectedComponentIn hxU⟩, hU.connectedComponentIn,
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn⟩
  have hdisj : 𝒞.Pairwise Disjoint := by
    rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩ hne
    exact connectedComponentIn_eq_or_disjoint.resolve_left hne
  have hcount : 𝒞.Countable := by
    have hsub : 𝒞 ⊆ Set.range (fun q : ℚ ↦ connectedComponentIn U (q : ℝ)) := by
      rintro I ⟨x, hxU, rfl⟩
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU.connectedComponentIn
        ⟨x, mem_connectedComponentIn hxU⟩
      exact ⟨q, (connectedComponentIn_eq hq).symm⟩
    exact (Set.countable_range _).mono hsub
  have hunion : ⋃₀ 𝒞 = U := by
    ext x
    refine ⟨?_, fun hxU ↦ ⟨connectedComponentIn U x, ⟨x, hxU, rfl⟩, mem_connectedComponentIn hxU⟩⟩
    rintro ⟨I, ⟨y, _, rfl⟩, hxI⟩
    exact connectedComponentIn_subset U y hxI
  exact ⟨𝒞, hcount, hdisj, hmem, hunion⟩

/-- Every nonempty open subset `U : Set ℝ` decomposes into either a finite (`Fin N`, `0 < N`) or
countably infinite (`ℕ`) pairwise-disjoint indexed family of nonempty open intervals. -/
theorem exists_indexed_openIntervals_of_isOpen_nonempty {U : Set ℝ} (hU : IsOpen U)
    (hUne : U.Nonempty) :
    (∃ N : ℕ, 0 < N ∧ ∃ V : Fin N → Set ℝ, Pairwise (Disjoint on V) ∧
        (∀ k, IsOpenInterval (V k)) ∧ ⋃ k, V k = U) ∨
      (∃ V : ℕ → Set ℝ, Pairwise (Disjoint on V) ∧ (∀ k, IsOpenInterval (V k)) ∧ ⋃ k, V k = U) := by
  obtain ⟨𝒞, hcount, hdisj, hmem, hunion⟩ := isOpen_eq_sUnion_countable_openIntervals hU
  have h𝒞_ne : 𝒞.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.sUnion_empty] at hunion
    obtain ⟨x, hx⟩ := hUne
    rw [← hunion] at hx
    exact hx
  by_cases hfin : 𝒞.Finite
  · left
    let s : Finset (Set ℝ) := hfin.toFinset
    let e : Fin s.card ≃ s := s.equivFin.symm
    have hpos : 0 < s.card := by
      obtain ⟨I, hI⟩ := h𝒞_ne
      exact Finset.card_pos.mpr ⟨I, hfin.mem_toFinset.mpr hI⟩
    have he_mem : ∀ k, (e k : Set ℝ) ∈ 𝒞 := fun k ↦ hfin.mem_toFinset.mp (e k).property
    refine ⟨s.card, hpos, fun k ↦ (e k : Set ℝ), ?_, fun k ↦ hmem _ (he_mem k), ?_⟩
    · intro i j hij
      exact hdisj (he_mem i) (he_mem j) (fun heq ↦ hij (e.injective (Subtype.ext heq)))
    · ext x
      simp only [Set.mem_iUnion, ← hunion, Set.mem_sUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e k : Set ℝ), he_mem k, hk⟩,
        fun ⟨I, hI, hxI⟩ ↦ ⟨e.symm ⟨I, hfin.mem_toFinset.mpr hI⟩, by simpa using hxI⟩⟩
  · right
    have hden : Nonempty (Denumerable 𝒞) := Set.countable_infinite_iff_nonempty_denumerable.mp
      ⟨hcount, hfin⟩
    obtain ⟨d⟩ := hden
    let e : ℕ ≃ 𝒞 := d.eqv.symm
    refine ⟨fun k ↦ (e k : Set ℝ), ?_, fun k ↦ hmem _ (e k).property, ?_⟩
    · intro i j hij
      exact hdisj (e i).property (e j).property (fun heq ↦ hij (e.injective (Subtype.ext heq)))
    · ext x
      simp only [Set.mem_iUnion, ← hunion, Set.mem_sUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e k : Set ℝ), (e k).property, hk⟩,
        fun ⟨I, hI, hxI⟩ ↦ ⟨e.symm ⟨I, hI⟩, by simpa using hxI⟩⟩

/-! ### 4. Lebesgue Density-One Points and Positive Right-Interval Measure -/

/-- Every null-measurable subset `A : Set ℝ` of strictly positive Lebesgue measure contains a
Lebesgue density-one point. -/
theorem exists_density_one_point_of_volume_pos {A : Set ℝ} (hA : NullMeasurableSet A volume)
    (hApos : 0 < volume A) :
    ∃ s ∈ A, Tendsto (fun r ↦ volume (A ∩ Metric.closedBall s r) / volume (Metric.closedBall s r))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨A₀, hA₀sub, hA₀meas, hA₀ae⟩ := hA.exists_measurable_subset_ae_eq
  have hA₀pos : 0 < volume A₀ := by rwa [measure_congr hA₀ae]
  have hae := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hA₀meas
  have hne : (A₀ ∩ {x | Tendsto
      (fun r ↦ volume (A₀ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 (A₀.indicator 1 x))}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_inter_conull hae]
    exact hA₀pos.ne'
  obtain ⟨s, hsA₀, hs⟩ := hne
  have hcongr : ∀ r, volume (A ∩ Metric.closedBall s r) = volume (A₀ ∩ Metric.closedBall s r) :=
    fun r ↦ (measure_congr (hA₀ae.inter .rfl)).symm
  refine ⟨s, hA₀sub hsA₀, ?_⟩
  have hs' : Tendsto
      (fun r ↦ volume (A₀ ∩ Metric.closedBall s r) / volume (Metric.closedBall s r))
      (𝓝[>] 0) (𝓝 (A₀.indicator 1 s)) := hs
  simpa only [hcongr, Set.indicator_of_mem hsA₀, Pi.one_apply] using hs'

/-- At any Lebesgue density-one point `s` of `A : Set ℝ`, every right interval
`A ∩ Set.Icc s (s + δ)` (`δ > 0`) has strictly positive Lebesgue measure. -/
theorem volume_inter_Icc_pos_of_tendsto_density_one {A : Set ℝ} {s : ℝ}
    (hs : Tendsto (fun r ↦ volume (A ∩ Metric.closedBall s r) / volume (Metric.closedBall s r))
      (𝓝[>] 0) (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) : 0 < volume (A ∩ Set.Icc s (s + δ)) := by
  by_contra! hle
  have hzero : volume (A ∩ Set.Icc s (s + δ)) = 0 := le_antisymm hle zero_le
  have hhalf_lt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hev1 : ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (1 / 2) <
      volume (A ∩ Metric.closedBall s r) / volume (Metric.closedBall s r) :=
    hs.eventually (Ioi_mem_nhds hhalf_lt)
  have hev2 : ∀ᶠ r in 𝓝[>] 0, r ∈ Set.Ioc 0 δ := Ioc_mem_nhdsGT hδ
  obtain ⟨r, hratio, hr0, hrδ⟩ := (hev1.and hev2).exists
  have hsub : A ∩ Metric.closedBall s r ⊆ (A ∩ Set.Icc (s - r) s) ∪ (A ∩ Set.Icc s (s + δ)) := by
    intro x ⟨hxA, hxb⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hxb
    rcases le_total x s with hxs | hsx
    · exact Or.inl ⟨hxA, by linarith, hxs⟩
    · exact Or.inr ⟨hxA, hsx, by linarith⟩
  have hvol_le : volume (A ∩ Metric.closedBall s r) ≤ ENNReal.ofReal r := by
    calc
      volume (A ∩ Metric.closedBall s r)
          ≤ volume ((A ∩ Set.Icc (s - r) s) ∪ (A ∩ Set.Icc s (s + δ))) := measure_mono hsub
      _ ≤ volume (A ∩ Set.Icc (s - r) s) + volume (A ∩ Set.Icc s (s + δ)) := measure_union_le _ _
      _ = volume (A ∩ Set.Icc (s - r) s) := by rw [hzero, add_zero]
      _ ≤ volume (Set.Icc (s - r) s) := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal r := by rw [Real.volume_Icc]; congr 1; ring
  have hball_eq : volume (Metric.closedBall s r) = ENNReal.ofReal (2 * r) :=
    Real.volume_closedBall s r
  have hball_ne_zero : volume (Metric.closedBall s r) ≠ 0 := by
    rw [hball_eq]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hball_ne_top : volume (Metric.closedBall s r) ≠ ⊤ := by
    rw [hball_eq]
    exact ENNReal.ofReal_ne_top
  have hmul_lt : ENNReal.ofReal (1 / 2) * volume (Metric.closedBall s r) <
      volume (A ∩ Metric.closedBall s r) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hball_ne_zero) (Or.inl hball_ne_top)).mp hratio
  have heq_r : ENNReal.ofReal (1 / 2) * volume (Metric.closedBall s r) = ENNReal.ofReal r := by
    rw [hball_eq, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [heq_r] at hmul_lt
  exact hmul_lt.not_ge hvol_le

/-- **Right-interval Lebesgue density positivity**: every null-measurable subset `A : Set ℝ` of
strictly positive Lebesgue measure contains a point `s ∈ A` such that
`0 < volume (A ∩ Set.Icc s (s + δ))` for every `δ > 0`. -/
theorem exists_mem_forall_volume_inter_Icc_pos {A : Set ℝ} (hA : NullMeasurableSet A volume)
    (hApos : 0 < volume A) :
    ∃ s ∈ A, ∀ δ : ℝ, 0 < δ → 0 < volume (A ∩ Set.Icc s (s + δ)) := by
  obtain ⟨s, hsA, hsdens⟩ := exists_density_one_point_of_volume_pos hA hApos
  exact ⟨s, hsA, fun _ hδ ↦ volume_inter_Icc_pos_of_tendsto_density_one hsdens hδ⟩

/-! ### 5. Measurability and Almost-Everywhere Zero Rigidity of Derivatives -/

/-- If `f` has derivative `f'` at every point of an open interval `I` and `f' = 0` almost everywhere
on `I`, then `f` is constant on `I`. -/
theorem eq_of_hasDerivAt_of_ae_eq_zero {I : Set ℝ} (hI : IsOpenInterval I) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) (hae : ∀ᵐ x ∂volume.restrict I, f' x = 0) :
    ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  have hae_uIoc : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∀ᵐ x ∂volume.restrict (Ι a b), f' x = 0 := by
    intro a ha b hb hab
    have hsub : Ι a b ⊆ I := by
      rw [Set.uIoc_of_le hab]
      exact Set.Ioc_subset_Icc_self.trans (hI.ordConnected.out ha hb)
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hae
  have hle : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → f a = f b := by
    intro a ha b hb hab
    have hae_ab : ∀ᵐ x ∂volume.restrict (Ι a b), f' x = 0 := hae_uIoc a ha b hb hab
    have hint : IntervalIntegrable f' volume a b :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae (hae_ab.mono fun _ hx ↦ hx.symm)
    have hftc : ∫ x in a..b, f' x = f b - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hf x ((Set.uIcc_of_le hab ▸ hI.ordConnected.out ha hb) hx)) hint
    have hint0 : ∫ x in a..b, f' x = 0 := by
      have hmeas : MeasurableSet (Ι a b) := by
        rw [Set.uIoc_of_le hab]
        exact measurableSet_Ioc
      rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' hmeas).mp hae_ab)]
      simp
    linarith [hftc, hint0]
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hle x hx y hy hxy
  · exact (hle y hy x hx hyx).symm

/-- **Everywhere-vanishing derivative rigidity**: if `f` has everywhere derivative `f'` on a
nonempty open interval `I` and `f' = 0` almost everywhere on `I`, then `f' x = 0` at every
`x ∈ I`. -/
theorem eqOn_zero_of_hasDerivAt_of_ae_eq_zero {I : Set ℝ} (hI : IsOpenInterval I) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) (hae : ∀ᵐ x ∂volume.restrict I, f' x = 0) :
    Set.EqOn f' 0 I := by
  intro x hx
  have hconst : f =ᶠ[𝓝 x] fun _ ↦ f x := by
    filter_upwards [hI.isOpen.mem_nhds hx] with y hy
    exact eq_of_hasDerivAt_of_ae_eq_zero hI hf hae y hy x hx
  exact (hf x hx).unique ((hasDerivAt_const x (f x)).congr_of_eventuallyEq hconst)

/-- If `f` has derivative `f'` at every point of an open set `U : Set ℝ`, then `f'` is
`AEMeasurable` with respect to `μ.restrict U`. -/
theorem aemeasurable_of_hasDerivAt_on_isOpen {U : Set ℝ} (hU : IsOpen U) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (μ : Measure ℝ := by volume_tac) :
    AEMeasurable f' (μ.restrict U) := by
  have heq : deriv f =ᵐ[μ.restrict U] f' := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (hf x hx).deriv
  exact (aemeasurable_deriv f (μ.restrict U)).congr heq

/-- If `f` has derivative `f'` at every point of an open set `U : Set ℝ`, then `f'` is
`NullMeasurable` with respect to `μ.restrict U`. -/
theorem nullMeasurable_of_hasDerivAt_on_isOpen {U : Set ℝ} (hU : IsOpen U) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (μ : Measure ℝ := by volume_tac) :
    NullMeasurable f' (μ.restrict U) :=
  (aemeasurable_of_hasDerivAt_on_isOpen hU hf μ).nullMeasurable

/-! ### 6. Strict Open-Interval Darboux and Nowhere-Continuity Criteria -/

/-- **Strict open-interval formulation of the Darboux property**: `f` satisfies `Real.IsDarbouxOn`
on `s` if and only if for all `a, b ∈ s` with `a < b`, every value strictly between `f a` and `f b`
is attained on the open interval `Set.Ioo a b`. -/
theorem isDarbouxOn_iff_Ioo {f : ℝ → ℝ} {s : Set ℝ} :
    IsDarbouxOn f s ↔
      ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a < b → Set.uIoo (f a) (f b) ⊆ f '' Set.Ioo a b := by
  rw [isDarbouxOn_iff]
  constructor
  · intro hDarb a ha b hb hab y hy
    obtain ⟨x, hxIcc, rfl⟩ := hDarb ha hb hab.le (Set.uIoo_subset_uIcc_self hy)
    refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩, rfl⟩
    · rintro rfl
      exact Set.left_notMem_uIoo hy
    · rintro rfl
      exact Set.right_notMem_uIoo hy
  · intro hIoo a ha b hb hab y hy
    rcases hab.eq_or_lt with rfl | hab'
    · rw [Set.uIcc_self, Set.mem_singleton_iff] at hy
      exact ⟨a, Set.left_mem_Icc.mpr le_rfl, hy.symm⟩
    · by_cases hya : y = f a
      · exact ⟨a, Set.left_mem_Icc.mpr hab, hya.symm⟩
      · by_cases hyb : y = f b
        · exact ⟨b, Set.right_mem_Icc.mpr hab, hyb.symm⟩
        · have hy' : y ∈ Set.uIoo (f a) (f b) := by
            rcases le_total (f a) (f b) with hfab | hfba
            · rw [Set.uIcc_of_le hfab] at hy
              rw [Set.uIoo_of_le hfab]
              exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), lt_of_le_of_ne hy.2 hyb⟩
            · rw [Set.uIcc_of_ge hfba] at hy
              rw [Set.uIoo_of_ge hfba]
              exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hyb), lt_of_le_of_ne hy.2 hya⟩
          exact Set.image_mono Set.Ioo_subset_Icc_self (hIoo ha hb hab' hy')

/-- Any function `f : ℝ → ℝ` mapping every nonempty open interval onto `ℝ` satisfies
`Real.IsDarbouxOn f Set.univ`. -/
theorem isDarbouxOn_of_forall_openInterval_image_univ {f : ℝ → ℝ}
    (hf : ∀ I : Set ℝ, IsOpenInterval I → f '' I = Set.univ) :
    IsDarbouxOn f Set.univ := by
  rw [isDarbouxOn_iff_Ioo]
  intro a _ b _ hab
  rw [hf (Set.Ioo a b) (isOpenInterval_Ioo hab)]
  exact Set.subset_univ _

/-- If `f : ℝ → ℝ` takes all values in `Set.Icc c d` and the image of every nonempty open interval
under `f` contains `Set.Ioo c d`, then `f` satisfies `Real.IsDarbouxOn f Set.univ`. -/
theorem isDarbouxOn_of_forall_openInterval_Ioo_subset_image {f : ℝ → ℝ} {c d : ℝ}
    (hmem : ∀ x : ℝ, f x ∈ Set.Icc c d)
    (hsub : ∀ I : Set ℝ, IsOpenInterval I → Set.Ioo c d ⊆ f '' I) :
    IsDarbouxOn f Set.univ := by
  rw [isDarbouxOn_iff_Ioo]
  intro a _ b _ hab
  exact (Set.uIoo_subset_Ioo (hmem a) (hmem b)).trans (hsub (Set.Ioo a b) (isOpenInterval_Ioo hab))

/-- If `c < d` and `Set.Ioo c d ⊆ f '' I` for every nonempty open interval `I`, then `f` is
discontinuous at every point `x : ℝ`. -/
theorem not_continuousAt_of_forall_openInterval_Ioo_subset_image {f : ℝ → ℝ} {c d : ℝ}
    (hcd : c < d) (hsub : ∀ I : Set ℝ, IsOpenInterval I → Set.Ioo c d ⊆ f '' I) (x : ℝ) :
    ¬ ContinuousAt f x := by
  intro hcont
  let ε : ℝ := (d - c) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hcd) (by norm_num)
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let I : Set ℝ := Set.Ioo (x - δ) (x + δ)
  have hI : IsOpenInterval I := isOpenInterval_Ioo (by linarith)
  let y₁ : ℝ := c + (d - c) / 6
  let y₂ : ℝ := d - (d - c) / 6
  have hy₁ : y₁ ∈ Set.Ioo c d := ⟨by dsimp [y₁]; linarith, by dsimp [y₁]; linarith⟩
  have hy₂ : y₂ ∈ Set.Ioo c d := ⟨by dsimp [y₂]; linarith, by dsimp [y₂]; linarith⟩
  obtain ⟨t₁, ht₁, hft₁⟩ := hsub I hI hy₁
  obtain ⟨t₂, ht₂, hft₂⟩ := hsub I hI hy₂
  have hd₁ : dist (f t₁) (f x) < ε :=
    hdist (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩)
  have hd₂ : dist (f t₂) (f x) < ε :=
    hdist (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩)
  have htri : dist y₂ y₁ < 2 * ε := by
    calc
      dist y₂ y₁ ≤ dist y₂ (f x) + dist (f x) y₁ := dist_triangle y₂ (f x) y₁
      _ = dist (f t₂) (f x) + dist (f t₁) (f x) := by rw [hft₁, hft₂, dist_comm (f x) y₁]
      _ < ε + ε := add_lt_add hd₂ hd₁
      _ = 2 * ε := by ring
  rw [Real.dist_eq, abs_of_pos (by dsimp [y₁, y₂]; linarith)] at htri
  dsimp [y₁, y₂, ε] at htri
  linarith

/-- Any function `f : ℝ → ℝ` mapping every nonempty open interval onto `ℝ` is discontinuous at
every point `x : ℝ`. -/
theorem not_continuousAt_of_forall_openInterval_image_univ {f : ℝ → ℝ}
    (hf : ∀ I : Set ℝ, IsOpenInterval I → f '' I = Set.univ) (x : ℝ) :
    ¬ ContinuousAt f x :=
  not_continuousAt_of_forall_openInterval_Ioo_subset_image zero_lt_one
    (fun I hI ↦ (hf I hI).symm ▸ Set.subset_univ _) x

/-! ### 7. Continuum Cardinality of Hamel Bases of `ℝ` over `ℚ` -/

/-- Every Hamel basis `b : Module.Basis ι ℚ ℝ` (`ι : Type`) of `ℝ` over `ℚ` has cardinality
continuum `𝔠`. -/
theorem cardinalMk_basis_rat_eq_continuum {ι : Type} (b : Module.Basis ι ℚ ℝ) : #ι = 𝔠 := by
  have hreal : #ℝ = #(ι →₀ ℚ) := b.repr.toEquiv.cardinal_eq
  have hinf : Infinite ι := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have hle : #(ι →₀ ℚ) ≤ ℵ₀ := by
      have : Fintype ι := Fintype.ofFinite ι
      rw [Cardinal.mk_finsupp_of_fintype, Cardinal.mkRat]
      exact Cardinal.power_nat_le le_rfl
    have hlt : 𝔠 ≤ ℵ₀ := by rwa [← Cardinal.mk_real, hreal]
    exact hlt.not_gt Cardinal.aleph0_lt_continuum
  have hfinsupp : #(ι →₀ ℚ) = max #ι #ℚ := Cardinal.mk_finsupp_of_infinite ι ℚ
  have hmax : max #ι #ℚ = #ι := by
    rw [Cardinal.mkRat, max_eq_left (Cardinal.aleph0_le_mk ι)]
  rw [← Cardinal.mk_real, hreal, hfinsupp, hmax]

/-- The range of any Hamel basis `b : Module.Basis ι ℚ ℝ` (for any universe `ι : Type*`) has
cardinality continuum `𝔠`. -/
theorem cardinalMk_range_basis_rat_eq_continuum {ι : Type*} (b : Module.Basis ι ℚ ℝ) :
    #(Set.range b) = 𝔠 :=
  cardinalMk_basis_rat_eq_continuum b.reindexRange

/-- There exists a Hamel basis of `ℝ` over `ℚ` whose underlying basis set `H : Set ℝ` contains
`(1 : ℝ)`. -/
theorem exists_hamelBasis_one_mem :
    ∃ H : Set ℝ, (1 : ℝ) ∈ H ∧ ∃ b : Module.Basis H ℚ ℝ, ∀ x : H, b x = x := by
  have hli : LinearIndepOn ℚ id ({(1 : ℝ)} : Set ℝ) := LinearIndepOn.singleton one_ne_zero
  let H : Set ℝ := hli.extend (Set.subset_univ {(1 : ℝ)})
  let b : Module.Basis H ℚ ℝ := Module.Basis.extend hli
  refine ⟨H, hli.subset_extend (Set.subset_univ _) (Set.mem_singleton 1), b, fun x ↦ ?_⟩
  exact Module.Basis.extend_apply_self hli x

end Real
