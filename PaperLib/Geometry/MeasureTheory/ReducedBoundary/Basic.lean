module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sets of Locally Finite Perimeter and Boundary Witnesses

This module defines the unbundled locally finite perimeter predicate
`PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` on open subsets of
finite-dimensional real inner-product spaces, proves its basic stability properties
(null-measurability, implication from membership in `TauCeti.reducedBoundary`, finite-perimeter
sufficiency, restriction to smaller open sets, almost-everywhere set congruence, empty set, whole
space, and complements against additive Haar measures), and constructs positive and negative Borel
witnesses (`ball 0 1` in `ℝ²` and `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals`
in `ℝ`). All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`,
  `PaperLib.Geometry.MeasureTheory.hasLocallyFinitePerimeterOn_def`,
  `PaperLib.Geometry.MeasureTheory.hasLocallyFinitePerimeterOn_iff`: unbundled locally finite
  perimeter predicate and definitional equivalences.
- `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.nullMeasurableSet_restrict`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.nullMeasurableSet_inter`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.of_mem_reducedBoundary`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.of_perimeter_ne_top`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.mono_opens`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.congr_ae`,
  `PaperLib.Geometry.MeasureTheory.hasLocallyFinitePerimeterOn_congr_ae`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.empty`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.univ`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.compl`,
  `PaperLib.Geometry.MeasureTheory.hasLocallyFinitePerimeterOn_compl_iff`: closure and invariance
  API for sets of locally finite perimeter.
- `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals`,
  `PaperLib.Geometry.MeasureTheory.not_hasLocallyFinitePerimeterOn_harmonicAlternatingIntervals`,
  `PaperLib.Geometry.MeasureTheory.hasLocallyFinitePerimeterOn_ball_fin_two`,
  `PaperLib.Geometry.MeasureTheory.exists_hasLocallyFinitePerimeterOn_and_not`: positive and
  negative Borel witnesses.

-:
  1-to-1 mathematical definitions, statements, and proofs corresponding to all declarations in
  this module.

## References

- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, `doi:10.1017/cbo9781139108133`.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Chapman and Hall/CRC, Boca Raton, FL, 2015, `doi:10.1201/b18333`.
- L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, `doi:10.1093/oso/9780198502456.001.0001`.
- E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Birkhäuser, Boston, 1984,
  `doi:10.1007/978-1-4684-9486-0`.
-/

public section

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section LocallyFinitePerimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A set `s ⊆ E` has **locally finite perimeter** in an open set `Ω ⊆ E` with respect to `μ` if
its indicator `s.indicator 1` is locally `μ`-integrable on `Ω` and every compact subset `K ⊆ Ω` is
contained in an open set `U` on which `totalVariationOn μ U (s.indicator 1) ≠ ∞`. -/
@[expose] def HasLocallyFinitePerimeterOn (μ : Measure E) (Ω : Opens E) (s : Set E) : Prop :=
  LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ ∧
    ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
      totalVariationOn μ U (s.indicator 1) ≠ ∞

variable {μ : Measure E} {Ω Ω' : Opens E} {s t : Set E} {x : E}

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
theorem hasLocallyFinitePerimeterOn_def (μ : Measure E) (Ω : Opens E) (s : Set E) :
    HasLocallyFinitePerimeterOn μ Ω s =
      (LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ ∧
        ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
          totalVariationOn μ U (s.indicator 1) ≠ ∞) := rfl

/-- Characterization of `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
@[grind =] theorem hasLocallyFinitePerimeterOn_iff :
    HasLocallyFinitePerimeterOn μ Ω s ↔
      LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ ∧
        ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
          totalVariationOn μ U (s.indicator 1) ≠ ∞ := Iff.rfl

/-- Local integrability projection from
`PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
theorem HasLocallyFinitePerimeterOn.locallyIntegrableOn (hs : HasLocallyFinitePerimeterOn μ Ω s) :
    LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ := hs.1

/-- Local finite-variation projection from
`PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
theorem HasLocallyFinitePerimeterOn.exists_opens_totalVariationOn_ne_top
    (hs : HasLocallyFinitePerimeterOn μ Ω s) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ∞ := hs.2 K hK hKΩ

/-- Every set of locally finite perimeter in `Ω` is null-measurable on `Ω`. -/
theorem HasLocallyFinitePerimeterOn.nullMeasurableSet_restrict
    (hs : HasLocallyFinitePerimeterOn μ Ω s) : NullMeasurableSet s (μ.restrict Ω) :=
  (aemeasurable_indicator_const_iff (1 : ℝ)).mp hs.1.aestronglyMeasurable.aemeasurable

/-- Every set of locally finite perimeter in `Ω` has null-measurable intersection `s ∩ Ω` when
open sets are measurable. -/
theorem HasLocallyFinitePerimeterOn.nullMeasurableSet_inter [OpensMeasurableSpace E]
    (hs : HasLocallyFinitePerimeterOn μ Ω s) : NullMeasurableSet (s ∩ Ω) μ :=
  (MeasureTheory.nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mp
    hs.nullMeasurableSet_restrict

/-- Any point in `TauCeti.reducedBoundary μ Ω s` forces `HasLocallyFinitePerimeterOn μ Ω s`. -/
theorem HasLocallyFinitePerimeterOn.of_mem_reducedBoundary [BorelSpace E]
    (hx : x ∈ reducedBoundary μ Ω s) : HasLocallyFinitePerimeterOn μ Ω s :=
  locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx

/-- A null-measurable set on `Ω` with `perimeter μ Ω s ≠ ∞` against a locally finite measure `μ`
has locally finite perimeter on `Ω`. -/
theorem HasLocallyFinitePerimeterOn.of_perimeter_ne_top [IsLocallyFiniteMeasure μ]
    (hsm : NullMeasurableSet s (μ.restrict Ω)) (hP : perimeter μ Ω s ≠ ∞) :
    HasLocallyFinitePerimeterOn μ Ω s :=
  ⟨locallyIntegrableOn_indicator_const hsm 1, fun _ _ hKΩ ↦ ⟨Ω, hKΩ, by rwa [← perimeter_def]⟩⟩

/-- Restriction of `HasLocallyFinitePerimeterOn` to a smaller open domain `Ω' ≤ Ω`. -/
theorem HasLocallyFinitePerimeterOn.mono_opens (hs : HasLocallyFinitePerimeterOn μ Ω s)
    (h : Ω' ≤ Ω) : HasLocallyFinitePerimeterOn μ Ω' s :=
  ⟨hs.1.mono_set h, fun K hK hKΩ' ↦ hs.2 K hK (hKΩ'.trans h)⟩

/-- Invariance of `HasLocallyFinitePerimeterOn` under `μ.restrict Ω`-a.e. set equality. -/
theorem HasLocallyFinitePerimeterOn.congr_ae (hs : HasLocallyFinitePerimeterOn μ Ω s)
    (hst : s =ᵐ[μ.restrict Ω] t) : HasLocallyFinitePerimeterOn μ Ω t := by
  have hind : s.indicator (1 : E → ℝ) =ᵐ[μ.restrict Ω] t.indicator 1 :=
    indicator_ae_eq_of_ae_eq_set hst
  refine ⟨hs.1.congr hind, fun K hK hKΩ ↦ ?_⟩
  obtain ⟨U, hKU, hU⟩ := hs.2 K hK hKΩ
  refine ⟨U ⊓ Ω, subset_inter hKU hKΩ, ?_⟩
  rw [← totalVariationOn_congr_ae (ae_restrict_of_ae_restrict_of_subset inf_le_right hind)]
  exact ne_top_of_le_ne_top hU (totalVariationOn_mono inf_le_left)

/-- Equivalence of `HasLocallyFinitePerimeterOn` across `μ.restrict Ω`-a.e. equal sets. -/
theorem hasLocallyFinitePerimeterOn_congr_ae (hst : s =ᵐ[μ.restrict Ω] t) :
    HasLocallyFinitePerimeterOn μ Ω s ↔ HasLocallyFinitePerimeterOn μ Ω t :=
  ⟨fun h ↦ h.congr_ae hst, fun h ↦ h.congr_ae hst.symm⟩

/-- The empty set has locally finite perimeter on every open set. -/
theorem HasLocallyFinitePerimeterOn.empty :
    HasLocallyFinitePerimeterOn μ Ω (∅ : Set E) :=
  ⟨fun _ _ ↦ ⟨univ, univ_mem, by simp⟩,
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, by rw [← perimeter_def, perimeter_empty]; exact ENNReal.zero_ne_top⟩⟩

/-- Against an additive Haar measure, `univ` has locally finite perimeter on every open set. -/
theorem HasLocallyFinitePerimeterOn.univ [BorelSpace E] [μ.IsAddHaarMeasure] :
    HasLocallyFinitePerimeterOn μ Ω (univ : Set E) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top MeasurableSet.univ.nullMeasurableSet (by simp)

/-- Against an additive Haar measure, complements preserve `HasLocallyFinitePerimeterOn`. -/
theorem HasLocallyFinitePerimeterOn.compl [BorelSpace E] [μ.IsAddHaarMeasure]
    (hs : HasLocallyFinitePerimeterOn μ Ω s) : HasLocallyFinitePerimeterOn μ Ω sᶜ := by
  have hc : sᶜ.indicator (1 : E → ℝ) = fun y ↦ 1 - s.indicator 1 y := by
    ext y; by_cases hy : y ∈ s <;> simp [hy]
  refine ⟨hc ▸ ((locallyIntegrable_const 1).locallyIntegrableOn _).sub hs.1, fun K hK hKΩ ↦ ?_⟩
  obtain ⟨U, hKU, hU⟩ := hs.2 K hK hKΩ
  exact ⟨U, hKU, by rwa [hc, totalVariationOn_const_sub]⟩

/-- Equivalence of `HasLocallyFinitePerimeterOn` between `s` and `sᶜ` for additive Haar `μ`. -/
theorem hasLocallyFinitePerimeterOn_compl_iff [BorelSpace E] [μ.IsAddHaarMeasure] :
    HasLocallyFinitePerimeterOn μ Ω sᶜ ↔ HasLocallyFinitePerimeterOn μ Ω s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, HasLocallyFinitePerimeterOn.compl⟩

end LocallyFinitePerimeter

section LocallyFinitePerimeterWitnesses

/-- Countable union `⋃ n : ℕ, (1 / (2n + 2), 1 / (2n + 1))` of harmonic alternating open intervals
accumulating at `0` inside `(0, 1) ⊆ ℝ`. -/
@[expose] noncomputable def harmonicAlternatingIntervals : Set ℝ :=
  ⋃ n : ℕ, Ioo (1 / (2 * (n : ℝ) + 2)) (1 / (2 * (n : ℝ) + 1))

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals`. -/
theorem harmonicAlternatingIntervals_def :
    harmonicAlternatingIntervals =
      ⋃ n : ℕ, Ioo (1 / (2 * (n : ℝ) + 2)) (1 / (2 * (n : ℝ) + 1)) := rfl

/-- Membership characterization of
`PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals`. -/
@[simp, grind =] theorem mem_harmonicAlternatingIntervals {x : ℝ} :
    x ∈ harmonicAlternatingIntervals ↔
      ∃ n : ℕ, 1 / (2 * (n : ℝ) + 2) < x ∧ x < 1 / (2 * (n : ℝ) + 1) := by
  simp [harmonicAlternatingIntervals]

/-- `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` is an open subset of `ℝ`. -/
theorem isOpen_harmonicAlternatingIntervals : IsOpen harmonicAlternatingIntervals :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` is Borel measurable in `ℝ`. -/
theorem measurableSet_harmonicAlternatingIntervals :
    MeasurableSet harmonicAlternatingIntervals :=
  isOpen_harmonicAlternatingIntervals.measurableSet

/-- `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` is bounded inside `Ioo 0 1`,
hence has finite Lebesgue measure, yet fails `HasLocallyFinitePerimeterOn volume ⊤` due to
infinitely many oscillations near `0`. -/
theorem not_hasLocallyFinitePerimeterOn_harmonicAlternatingIntervals :
    ¬ HasLocallyFinitePerimeterOn volume (⊤ : Opens ℝ) harmonicAlternatingIntervals := by
  rintro ⟨_, hfin⟩
  obtain ⟨U, h0U, hUfin⟩ := hfin {0} isCompact_singleton (subset_univ _)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp U.isOpen 0 (h0U (mem_singleton 0))
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hMδ : 1 / ((M : ℝ) + 1) < δ :=
    (one_div_lt (by positivity : (0 : ℝ) < (M : ℝ) + 1) hδ).mpr (by linarith)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((totalVariationOn volume U
    (harmonicAlternatingIntervals.indicator 1)).toReal + 1)
  let K := K₀ + 1
  let m := 2 * K - 1
  have hm : m + 1 = 2 * K := by omega
  let pt : Fin (m + 1) → ℝ := fun j ↦
    let idx : ℕ := 2 * M + 2 * K - (j : ℕ)
    (1 / ((idx : ℝ) + 2) + 1 / ((idx : ℝ) + 1)) / 2
  have hpt_in (j : Fin (m + 1)) :
      let idx : ℕ := 2 * M + 2 * K - (j : ℕ)
      pt j ∈ Ioo (1 / ((idx : ℝ) + 2)) (1 / ((idx : ℝ) + 1)) := by
    intro idx
    have hlt : 1 / ((idx : ℝ) + 2) < 1 / ((idx : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact ⟨by dsimp [pt, idx]; linarith, by dsimp [pt, idx]; linarith⟩
  have hpt_mono : Monotone pt := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    have _hi : (i : ℕ) < 2 * K := hm ▸ i.isLt
    have _hj : (j : ℕ) < 2 * K := hm ▸ j.isLt
    have hidx : ((2 * M + 2 * K - (j : ℕ) : ℕ) : ℝ) < ((2 * M + 2 * K - (i : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * M + 2 * K - (j : ℕ) < 2 * M + 2 * K - (i : ℕ))
    dsimp only [pt]
    linarith [one_div_lt_one_div_of_lt (by positivity) (by linarith :
        ((2 * M + 2 * K - (j : ℕ) : ℕ) : ℝ) + 2 < ((2 * M + 2 * K - (i : ℕ) : ℕ) : ℝ) + 2),
      one_div_lt_one_div_of_lt (by positivity) (by linarith :
        ((2 * M + 2 * K - (j : ℕ) : ℕ) : ℝ) + 1 < ((2 * M + 2 * K - (i : ℕ) : ℕ) : ℝ) + 1)]
  have hIcc_U : Icc (pt 0) (pt (Fin.last m)) ⊆ U := fun y hy ↦ by
    refine hδU (mem_ball_zero_iff.mpr ?_)
    have hy_pos : 0 < y := ((by positivity : (0 : ℝ) <
      1 / (((2 * M + 2 * K - 0 : ℕ) : ℝ) + 2)).trans (hpt_in 0).1).trans_le hy.1
    have hin := (hpt_in (Fin.last m)).2
    have hidx : 2 * M + 2 * K - ((Fin.last m : Fin (m + 1)) : ℕ) = 2 * M + 1 := by
      simp [Fin.last, m]; omega
    rw [hidx] at hin
    have hle : 1 / (((2 * M + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    rw [Real.norm_of_nonneg hy_pos.le]
    exact hy.2.trans_lt (hin.trans (hle.trans_lt hMδ))
  let u : ℝ → ℝ := harmonicAlternatingIntervals.indicator 1
  have hu_loc : LocallyIntegrableOn u U volume :=
    ((locallyIntegrable_const 1).indicator
      measurableSet_harmonicAlternatingIntervals).locallyIntegrableOn _
  have hx_leb (i : Fin (m + 1)) :
      (Even (i : ℕ) → pt i ∈ harmonicAlternatingIntervals) ∧
      (Odd (i : ℕ) → pt i ∉ harmonicAlternatingIntervals) ∧
      Tendsto (fun r ↦ ⨍ y in closedBall (pt i) r, ‖u y - u (pt i)‖) (𝓝[>] 0) (𝓝 0) := by
    set idx : ℕ := 2 * M + 2 * K - (i : ℕ)
    have hi_lt : (i : ℕ) < 2 * K := hm ▸ i.isLt
    have hxi_Ioo := hpt_in i
    rcases Nat.even_or_odd (i : ℕ) with heven | hodd
    · have h_ev := heven
      obtain ⟨q, hq⟩ := heven
      have hsub_s : Ioo (1 / ((idx : ℝ) + 2)) (1 / ((idx : ℝ) + 1)) ⊆
          harmonicAlternatingIntervals := fun z hz ↦ mem_iUnion.mpr ⟨M + K - q, by
        have hc : (idx : ℝ) = 2 * ((M + K - q : ℕ) : ℝ) := by exact_mod_cast (by omega : idx = _)
        simpa [hc, add_assoc] using hz⟩
      refine ⟨fun _ ↦ hsub_s hxi_Ioo, fun ho ↦ (Nat.not_even_iff_odd.mpr ho h_ev).elim,
        tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_closedBall_subset (isOpen_Ioo.mem_nhds hxi_Ioo))] with r hr
      have hzero : ∀ᵐ y ∂volume, y ∈ closedBall (pt i) r → ‖u y - u (pt i)‖ = 0 :=
        Eventually.of_forall fun y hy ↦ by
          simp only [u, indicator_of_mem (hsub_s (hr hy)), indicator_of_mem (hsub_s hxi_Ioo),
            Pi.one_apply, sub_self, norm_zero]
      rw [setAverage_congr_fun measurableSet_closedBall hzero, average_zero]
    · have h_od := hodd
      obtain ⟨q, hq⟩ := hodd
      have hidx_odd : idx = 2 * (M + K - 1 - q) + 1 := by omega
      have hdisj : Disjoint (Ioo (1 / ((idx : ℝ) + 2)) (1 / ((idx : ℝ) + 1)))
          harmonicAlternatingIntervals := by
        rw [harmonicAlternatingIntervals_def, disjoint_iUnion_right]
        intro n; rw [Set.disjoint_left]; intro z hz1 hz2
        rcases le_or_gt n (M + K - 1 - q) with hle | hgt
        · linarith [hz1.2, hz2.1, one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : 2 * n + 2 ≤ idx + 1) : 2 * (n : ℝ) + 2 ≤ (idx : ℝ) + 1)]
        · linarith [hz1.1, hz2.2, one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : idx + 2 ≤ 2 * n + 1) : (idx : ℝ) + 2 ≤ 2 * (n : ℝ) + 1)]
      have hnot : pt i ∉ harmonicAlternatingIntervals := Set.disjoint_left.mp hdisj hxi_Ioo
      refine ⟨fun he ↦ (Nat.not_even_iff_odd.mpr h_od he).elim, fun _ ↦ hnot,
        tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_closedBall_subset (isOpen_Ioo.mem_nhds hxi_Ioo))] with r hr
      have hzero : ∀ᵐ y ∂volume, y ∈ closedBall (pt i) r → ‖u y - u (pt i)‖ = 0 :=
        Eventually.of_forall fun y hy ↦ by
          simp only [u, indicator_of_notMem (Set.disjoint_left.mp hdisj (hr hy)),
            indicator_of_notMem hnot, sub_self, norm_zero]
      rw [setAverage_congr_fun measurableSet_closedBall hzero, average_zero]
  have hsum_le := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn hu_loc hpt_mono hIcc_U
    (fun i ↦ (hx_leb i).2.2)
  have hterm (i : Fin m) : |u (pt i.succ) - u (pt i.castSucc)| = 1 := by
    rcases Nat.even_or_odd (i : ℕ) with he | ho
    · simp only [u, indicator_of_mem ((hx_leb i.castSucc).1 (by simpa [Fin.val_castSucc] using he)),
        indicator_of_notMem ((hx_leb i.succ).2.1 (by rw [Fin.val_succ]; exact he.add_one)),
        Pi.one_apply, zero_sub, abs_neg, abs_one]
    · simp only [u,
        indicator_of_notMem ((hx_leb i.castSucc).2.1 (by simpa [Fin.val_castSucc] using ho)),
        indicator_of_mem ((hx_leb i.succ).1 (by rw [Fin.val_succ]; exact ho.add_one)),
        Pi.one_apply, sub_zero, abs_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at hsum_le
  have hle_real := (ENNReal.ofReal_le_iff_le_toReal hUfin).mp hsum_le
  have hcast : ((m : ℕ) : ℝ) + 1 = 2 * ((K₀ : ℝ) + 1) := by exact_mod_cast hm
  linarith

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `ball 0 1` has locally finite perimeter on
`⊤`. -/
theorem hasLocallyFinitePerimeterOn_ball_fin_two :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
    rw [perimeter_ball one_pos]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne

/-- Non-vacuity and non-tautology witnesses for
`PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` on `[Nontrivial]` Euclidean
carriers. -/
theorem exists_hasLocallyFinitePerimeterOn_and_not :
    (∃ s : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet s ∧
      HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) s) ∧
    (∃ t : Set ℝ, MeasurableSet t ∧
      ¬ HasLocallyFinitePerimeterOn volume (⊤ : Opens ℝ) t) :=
  ⟨⟨ball 0 1, measurableSet_ball, hasLocallyFinitePerimeterOn_ball_fin_two⟩,
   ⟨harmonicAlternatingIntervals, measurableSet_harmonicAlternatingIntervals,
    not_hasLocallyFinitePerimeterOn_harmonicAlternatingIntervals⟩⟩

end LocallyFinitePerimeterWitnesses

end PaperLib.Geometry.MeasureTheory
