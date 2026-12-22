/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.PointwiseMonofractal
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sup-Norm Tubular Neighborhoods, Rational Point Counts, and the Oscillation Principle

This module develops the planar geometry of sup-norm tubular neighborhoods around the graph of a
real-valued function `f : ℝ → ℝ` over an interval `I ⊆ ℝ`, their vertical sections and horizontal
windows, integer lattice and rational-point counting near fractal graphs, small-scale tubular area
asymptotics under strong uniform oscillation and Lipschitz regularity, and the
Adiceam–Pavlenkov–Zorin Oscillation Principle Conjecture.

## Main definitions

* `Monofractal.tubularNeighborhood`, `Monofractal.eTubularArea`, `Monofractal.tubularArea`,
  `Monofractal.verticalSection`, `Monofractal.horizontalWindow`: sup-norm tubular neighborhoods,
  extended and real planar tubular area, vertical sections, and horizontal windows.
* `Monofractal.rationalPointSet`, `Monofractal.rationalPointCount`: multiplicity-counted rational
  point sets and counts near the graph of `f`.
* `Monofractal.OscillationPrincipleFor`, `Monofractal.OscillationPrincipleConjecture`: the
  Adiceam–Pavlenkov–Zorin Oscillation Principle for individual curves and as a canonical open
  conjecture on monofractal uniformly oscillating curves.

## Main results

* `Monofractal.mem_tubularNeighborhood_iff_infEdist`,
  `Monofractal.exists_mem_max_abs_sub_eq_sInf`, `Monofractal.mem_tubularNeighborhood_iff_exists`,
  `Monofractal.mem_tubularNeighborhood_iff_exists_horizontalWindow`,
  `Monofractal.tubularNeighborhood_eq_add`, `Monofractal.isCompact_tubularNeighborhood`,
  `Monofractal.measurableSet_tubularNeighborhood`, `Monofractal.eTubularArea_lt_top`: extended
  metric distance characterization, attainment of the defining infimum, Minkowski-sum
  representation, compactness, measurability, and finite area.
* `Monofractal.horizontalWindow_Icc_nonempty_iff`,
  `Monofractal.verticalSection_eq_empty_of_horizontalWindow_eq_empty`,
  `Monofractal.verticalSection_eq_Icc`, `Monofractal.volume_real_verticalSection_eq`,
  `Monofractal.tubularArea_Icc_eq_integral`: vertical section closed-interval representation,
  exact oscillation-plus-width length formula, and Tonelli area integral identity.
* `Monofractal.finite_int_div_mem_Icc`, `Monofractal.card_int_div_mem_Icc_bounds`,
  `Monofractal.finite_rationalPointSet`, `Monofractal.rationalPointCount_Icc_eq_sum`:
  closed-interval rational point bounds, lattice finiteness, and fiber decomposition of
  `rationalPointCount`.
* `Monofractal.tubularArea_bounds_of_oscOn_Icc`,
  `Monofractal.tubularArea_bounds_of_isStronglyUniformlyOscillatingOn`,
  `Monofractal.tubularArea_isTheta_of_isStronglyUniformlyOscillatingOn`,
  `Monofractal.tubularArea_bounds_of_lipschitzOnWith`,
  `Monofractal.tubularArea_isTheta_of_lipschitzOnWith`: small-scale tubular area bounds and `Θ`
  asymptotics for strongly uniformly oscillating versus Lipschitz curves.
* `Monofractal.OscillationPrincipleConjecture.oscillationPrincipleFor_Icc`: specialization of the
  Oscillation Principle Conjecture to nondegenerate closed intervals.

## References

* F. Adiceam, V. Pavlenkov, and E. Zorin, *Rational Points and Brownian Motion*.
* F. Adiceam, V. Pavlenkov, and E. Zorin, *Rational Points near Monofractal Curves and the
  Strong Oscillation Principle*.
-/

public section

open Asymptotics
open scoped ENNReal NNReal Pointwise Topology

namespace Monofractal

/-! ### 1. Sup-norm tubular neighborhoods, sections, and rational point counts -/

/-- The sup-norm `η`-tubular neighborhood of the graph of `f` over `I ⊆ ℝ`, guarded by
`I.Nonempty` and `0 ≤ η` so the real infimum over `x ∈ I` of `max |x - p.1| |f x - p.2|` never
evaluates on the empty set or at negative radii. -/
@[expose] noncomputable def tubularNeighborhood (f : ℝ → ℝ) (I : Set ℝ) (η : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | I.Nonempty ∧ 0 ≤ η ∧ sInf ((fun x ↦ max |x - p.1| |f x - p.2|) '' I) ≤ η }

/-- Unfolding lemma for `tubularNeighborhood`. -/
theorem tubularNeighborhood_def (f : ℝ → ℝ) (I : Set ℝ) (η : ℝ) :
    tubularNeighborhood f I η =
      { p : ℝ × ℝ | I.Nonempty ∧ 0 ≤ η ∧ sInf ((fun x ↦ max |x - p.1| |f x - p.2|) '' I) ≤ η } :=
  rfl

@[simp, grind =]
theorem mem_tubularNeighborhood_iff {f : ℝ → ℝ} {I : Set ℝ} {η : ℝ} {p : ℝ × ℝ} :
    p ∈ tubularNeighborhood f I η ↔
      I.Nonempty ∧ 0 ≤ η ∧ sInf ((fun x ↦ max |x - p.1| |f x - p.2|) '' I) ≤ η :=
  Iff.rfl

/-- The tubular neighborhood over the empty domain is empty. -/
@[simp]
theorem tubularNeighborhood_empty (f : ℝ → ℝ) (η : ℝ) :
    tubularNeighborhood f ∅ η = ∅ := by
  ext p
  simp

/-- At any negative radius `η < 0`, the tubular neighborhood is empty. -/
theorem tubularNeighborhood_of_neg {f : ℝ → ℝ} {I : Set ℝ} {η : ℝ} (hη : η < 0) :
    tubularNeighborhood f I η = ∅ := by
  ext p
  simp only [mem_tubularNeighborhood_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hη_nonneg
  linarith

private lemma bddBelow_max_abs_image (f : ℝ → ℝ) (I : Set ℝ) (p : ℝ × ℝ) :
    BddBelow ((fun x ↦ max |x - p.1| |f x - p.2|) '' I) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  positivity

/-- Membership in `tubularNeighborhood f I η` is equivalent to `0 ≤ η` together with the extended
metric distance bound `Metric.infEDist p ((fun x ↦ (x, f x)) '' I) ≤ ENNReal.ofReal η` in the
product sup-metric on `ℝ × ℝ`. -/
theorem mem_tubularNeighborhood_iff_infEdist {f : ℝ → ℝ} {I : Set ℝ} {η : ℝ} {p : ℝ × ℝ} :
    p ∈ tubularNeighborhood f I η ↔
      0 ≤ η ∧ Metric.infEDist p ((fun x ↦ (x, f x)) '' I) ≤ ENNReal.ofReal η := by
  let g : ℝ → ℝ := fun x ↦ max |x - p.1| |f x - p.2|
  have hed : ∀ x : ℝ, edist p (x, f x) = ENNReal.ofReal (g x) := by
    intro x
    rw [edist_dist, Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm p.1 x,
      abs_sub_comm p.2 (f x)]
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [mem_tubularNeighborhood_iff]
    refine ⟨fun ⟨_, hη, hle⟩ ↦ ⟨hη, ?_⟩, fun ⟨hη, hle⟩ ↦ ⟨hne, hη, ?_⟩⟩
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := (csInf_lt_iff (bddBelow_max_abs_image f I p)
        (hne.image g)).mp (by linarith [hle] : sInf (g '' I) < η + (ε : ℝ))
      calc
        Metric.infEDist p ((fun x ↦ (x, f x)) '' I)
          ≤ edist p (x, f x) := Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem _ hx)
        _ = ENNReal.ofReal (g x) := hed x
        _ ≤ ENNReal.ofReal (η + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hxlt.le
        _ = ENNReal.ofReal η + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add hη hε_pos.le
        _ = ENNReal.ofReal η + ε := by simp
    · refine (ENNReal.ofReal_le_ofReal_iff hη).mp (le_trans ?_ hle)
      rw [Metric.le_infEDist]
      rintro _ ⟨x, hx, rfl⟩
      exact hed x ▸ ENNReal.ofReal_le_ofReal
        (csInf_le (bddBelow_max_abs_image f I p) (Set.mem_image_of_mem g hx))

/-- Extended nonnegative real planar Lebesgue measure of `tubularNeighborhood f I η`. -/
@[expose] noncomputable def eTubularArea (f : ℝ → ℝ) (I : Set ℝ) (η : ℝ) : ℝ≥0∞ :=
  MeasureTheory.volume (tubularNeighborhood f I η)

/-- Unfolding lemma for `eTubularArea`. -/
theorem eTubularArea_def (f : ℝ → ℝ) (I : Set ℝ) (η : ℝ) :
    eTubularArea f I η = MeasureTheory.volume (tubularNeighborhood f I η) :=
  rfl

/-- Real-valued planar Lebesgue measure of `tubularNeighborhood f I η`. -/
@[expose] noncomputable def tubularArea (f : ℝ → ℝ) (I : Set ℝ) (η : ℝ) : ℝ :=
  MeasureTheory.volume.real (tubularNeighborhood f I η)

/-- Unfolding lemma for `tubularArea`. -/
theorem tubularArea_def (f : ℝ → ℝ) (I : Set ℝ) (η : ℝ) :
    tubularArea f I η = MeasureTheory.volume.real (tubularNeighborhood f I η) :=
  rfl

/-- Vertical section `{ t : ℝ | (s, t) ∈ tubularNeighborhood f I η }` of the sup-norm `η`-tubular
neighborhood at abscissa `s`. -/
@[expose] noncomputable def verticalSection (f : ℝ → ℝ) (I : Set ℝ) (s η : ℝ) : Set ℝ :=
  { t : ℝ | (s, t) ∈ tubularNeighborhood f I η }

/-- Unfolding lemma for `verticalSection`. -/
theorem verticalSection_def (f : ℝ → ℝ) (I : Set ℝ) (s η : ℝ) :
    verticalSection f I s η = { t : ℝ | (s, t) ∈ tubularNeighborhood f I η } :=
  rfl

@[simp, grind =]
theorem mem_verticalSection_iff {f : ℝ → ℝ} {I : Set ℝ} {s η t : ℝ} :
    t ∈ verticalSection f I s η ↔ (s, t) ∈ tubularNeighborhood f I η :=
  Iff.rfl

/-- Horizontal window `I ∩ [s - η, s + η]` in `I` around abscissa `s` at scale `η`. -/
@[expose] def horizontalWindow (I : Set ℝ) (s η : ℝ) : Set ℝ :=
  I ∩ Set.Icc (s - η) (s + η)

/-- Unfolding lemma for `horizontalWindow`. -/
theorem horizontalWindow_def (I : Set ℝ) (s η : ℝ) :
    horizontalWindow I s η = I ∩ Set.Icc (s - η) (s + η) :=
  rfl

@[simp, grind =]
theorem mem_horizontalWindow_iff {I : Set ℝ} {s η x : ℝ} :
    x ∈ horizontalWindow I s η ↔ x ∈ I ∧ s - η ≤ x ∧ x ≤ s + η := by
  rw [horizontalWindow_def, Set.mem_inter_iff, Set.mem_Icc]

/-- The set of integer triples `(p, q, r) ∈ ℤ × ℤ × ℤ` with `1 ≤ q ≤ Q` whose rational point
`(p / q, r / q)` lies in `tubularNeighborhood f I (δ / Q)`. -/
@[expose] noncomputable def rationalPointSet (f : ℝ → ℝ) (I : Set ℝ) (δ : ℝ) (Q : ℕ) :
    Set (ℤ × ℤ × ℤ) :=
  { t : ℤ × ℤ × ℤ |
    1 ≤ t.2.1 ∧ t.2.1 ≤ (Q : ℤ) ∧
      ((t.1 : ℝ) / (t.2.1 : ℝ), (t.2.2 : ℝ) / (t.2.1 : ℝ)) ∈
        tubularNeighborhood f I (δ / (Q : ℝ)) }

/-- Unfolding lemma for `rationalPointSet`. -/
theorem rationalPointSet_def (f : ℝ → ℝ) (I : Set ℝ) (δ : ℝ) (Q : ℕ) :
    rationalPointSet f I δ Q =
      { t : ℤ × ℤ × ℤ |
        1 ≤ t.2.1 ∧ t.2.1 ≤ (Q : ℤ) ∧
          ((t.1 : ℝ) / (t.2.1 : ℝ), (t.2.2 : ℝ) / (t.2.1 : ℝ)) ∈
            tubularNeighborhood f I (δ / (Q : ℝ)) } :=
  rfl

@[simp, grind =]
theorem mem_rationalPointSet_iff {f : ℝ → ℝ} {I : Set ℝ} {δ : ℝ} {Q : ℕ} {p q r : ℤ} :
    (p, q, r) ∈ rationalPointSet f I δ Q ↔
      1 ≤ q ∧ q ≤ (Q : ℤ) ∧
        ((p : ℝ) / (q : ℝ), (r : ℝ) / (q : ℝ)) ∈ tubularNeighborhood f I (δ / (Q : ℝ)) :=
  Iff.rfl

/-- At denominator bound `Q = 0`, `rationalPointSet f I δ 0` is empty. -/
@[simp]
theorem rationalPointSet_zero (f : ℝ → ℝ) (I : Set ℝ) (δ : ℝ) :
    rationalPointSet f I δ 0 = ∅ := by
  ext ⟨p, q, r⟩
  simp only [mem_rationalPointSet_iff, Nat.cast_zero, Set.mem_empty_iff_false, iff_false, not_and]
  omega

/-- Multiplicity-counted number of rational points `(p / q, r / q)` with `1 ≤ q ≤ Q` lying inside
`tubularNeighborhood f I (δ / Q)`. -/
@[expose] noncomputable def rationalPointCount (f : ℝ → ℝ) (I : Set ℝ) (δ : ℝ) (Q : ℕ) : ℕ :=
  Nat.card (rationalPointSet f I δ Q)

/-- Unfolding lemma for `rationalPointCount`. -/
theorem rationalPointCount_def (f : ℝ → ℝ) (I : Set ℝ) (δ : ℝ) (Q : ℕ) :
    rationalPointCount f I δ Q = Nat.card (rationalPointSet f I δ Q) :=
  rfl

/-- At denominator bound `Q = 0`, `rationalPointCount f I δ 0` vanishes. -/
@[simp]
theorem rationalPointCount_zero (f : ℝ → ℝ) (I : Set ℝ) (δ : ℝ) :
    rationalPointCount f I δ 0 = 0 := by
  rw [rationalPointCount_def, rationalPointSet_zero]
  simp

/-! ### 2. Attainment of infimum, Minkowski sum, vertical sections, and lattice counts -/

/-- For a continuous function `f` on a nonempty compact set `I ⊆ ℝ`, the continuous distance
profile `x ↦ max |x - s| |f x - t|` attains its infimum on `I` for every `(s, t) ∈ ℝ × ℝ`. -/
theorem exists_mem_max_abs_sub_eq_sInf {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hne : I.Nonempty) (hf : ContinuousOn f I) (s t : ℝ) :
    ∃ x ∈ I, max |x - s| |f x - t| = sInf ((fun y ↦ max |y - s| |f y - t|) '' I) := by
  let Φ : ℝ → ℝ := fun y ↦ max |y - s| |f y - t|
  have hΦ : ContinuousOn Φ I :=
    ((continuousOn_id.sub continuousOn_const).abs).sup ((hf.sub continuousOn_const).abs)
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hΦ
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · refine le_csInf (hne.image Φ) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  · exact csInf_le (bddBelow_max_abs_image f I (s, t)) (Set.mem_image_of_mem Φ hx)

/-- On any compact set `I` where `f` is continuous, `(s, t)` lies in `tubularNeighborhood f I η` if
and only if there exists `x ∈ I` with `|x - s| ≤ η` and `|f x - t| ≤ η`. -/
theorem mem_tubularNeighborhood_iff_exists {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hf : ContinuousOn f I) {η s t : ℝ} :
    (s, t) ∈ tubularNeighborhood f I η ↔ ∃ x ∈ I, |x - s| ≤ η ∧ |f x - t| ≤ η := by
  constructor
  · intro hmem
    obtain ⟨hne, _, hle⟩ := mem_tubularNeighborhood_iff.mp hmem
    obtain ⟨x, hx, hxeq⟩ := exists_mem_max_abs_sub_eq_sInf hK hne hf s t
    have hmax : max |x - s| |f x - t| ≤ η := hxeq.trans_le hle
    exact ⟨x, hx, (le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩
  · rintro ⟨x, hx, hxs, hfxt⟩
    rw [mem_tubularNeighborhood_iff]
    refine ⟨⟨x, hx⟩, (abs_nonneg _).trans hxs, ?_⟩
    exact (csInf_le (bddBelow_max_abs_image f I (s, t))
      (Set.mem_image_of_mem (fun y ↦ max |y - s| |f y - t|) hx)).trans (max_le hxs hfxt)

/-- On any compact set `I` where `f` is continuous, `(s, t)` lies in `tubularNeighborhood f I η` if
and only if there exists `x ∈ horizontalWindow I s η` with `|f x - t| ≤ η`. -/
theorem mem_tubularNeighborhood_iff_exists_horizontalWindow {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hf : ContinuousOn f I) {η s t : ℝ} :
    (s, t) ∈ tubularNeighborhood f I η ↔
      ∃ x ∈ horizontalWindow I s η, |f x - t| ≤ η := by
  rw [mem_tubularNeighborhood_iff_exists hK hf]
  refine ⟨fun ⟨x, hx, hxs, hfxt⟩ ↦ ⟨x, ?_, hfxt⟩, fun ⟨x, hx, hfxt⟩ ↦ ?_⟩
  · rw [mem_horizontalWindow_iff]
    have habs := abs_sub_le_iff.mp hxs
    exact ⟨hx, by linarith, by linarith⟩
  · rw [mem_horizontalWindow_iff] at hx
    exact ⟨x, hx.1, abs_sub_le_iff.mpr ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩, hfxt⟩

/-- Minkowski-sum representation of `tubularNeighborhood f I η` as the sum of the graph of `f` over
`I` and the closed square `[-η, η] × [-η, η]`. -/
theorem tubularNeighborhood_eq_add {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hf : ContinuousOn f I) (η : ℝ) :
    tubularNeighborhood f I η =
      ((fun x ↦ (x, f x)) '' I) + (Set.Icc (-η) η ×ˢ Set.Icc (-η) η) := by
  ext ⟨s, t⟩
  rw [mem_tubularNeighborhood_iff_exists hK hf, Set.mem_add]
  constructor
  · rintro ⟨x, hx, hxs, hfxt⟩
    have hxs' := abs_sub_le_iff.mp hxs
    have hfxt' := abs_sub_le_iff.mp hfxt
    refine ⟨(x, f x), Set.mem_image_of_mem _ hx, (s - x, t - f x), ?_, ?_⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · ext <;> simp
  · rintro ⟨_, ⟨x, hx, rfl⟩, ⟨u, v⟩, ⟨hu, hv⟩, huv⟩
    have hs : x + u = s := congrArg Prod.fst huv
    have ht : f x + v = t := congrArg Prod.snd huv
    exact ⟨x, hx, abs_sub_le_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      abs_sub_le_iff.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩

/-- If `I` is compact and `f` is continuous on `I`, then `tubularNeighborhood f I η` is compact in
`ℝ × ℝ`. -/
theorem isCompact_tubularNeighborhood {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hf : ContinuousOn f I) (η : ℝ) :
    IsCompact (tubularNeighborhood f I η) := by
  rw [tubularNeighborhood_eq_add hK hf η]
  have hgraph : IsCompact ((fun x ↦ (x, f x)) '' I) :=
    hK.image_of_continuousOn (continuousOn_id.prodMk hf)
  exact hgraph.add (isCompact_Icc.prod isCompact_Icc)

/-- If `I` is compact and `f` is continuous on `I`, then `tubularNeighborhood f I η` is Borel
measurable in `ℝ × ℝ`. -/
@[measurability]
theorem measurableSet_tubularNeighborhood {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hf : ContinuousOn f I) (η : ℝ) :
    MeasurableSet (tubularNeighborhood f I η) :=
  (isCompact_tubularNeighborhood hK hf η).isClosed.measurableSet

/-- If `I` is compact and `f` is continuous on `I`, then `eTubularArea f I η` is finite. -/
theorem eTubularArea_lt_top {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hf : ContinuousOn f I) (η : ℝ) :
    eTubularArea f I η < ⊤ := by
  rw [eTubularArea_def]
  exact (isCompact_tubularNeighborhood hK hf η).measure_lt_top

/-- For `a ≤ b` and `0 ≤ η`, the horizontal window `[a, b] ∩ [s - η, s + η]` is nonempty if and
only if `s ∈ [a - η, b + η]`. -/
theorem horizontalWindow_Icc_nonempty_iff {a b s η : ℝ} (hab : a ≤ b) (hη : 0 ≤ η) :
    (horizontalWindow (Set.Icc a b) s η).Nonempty ↔ s ∈ Set.Icc (a - η) (b + η) := by
  rw [horizontalWindow_def, Set.Icc_inter_Icc, Set.nonempty_Icc, Set.mem_Icc, max_le_iff,
    le_min_iff, le_min_iff]
  constructor
  · rintro ⟨⟨_, has⟩, ⟨hsb, _⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- When `I` is compact, `f` is continuous on `I`, and `horizontalWindow I s η` is empty, the
vertical section `verticalSection f I s η` is empty. -/
theorem verticalSection_eq_empty_of_horizontalWindow_eq_empty {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hf : ContinuousOn f I) {s η : ℝ}
    (hempty : horizontalWindow I s η = ∅) :
    verticalSection f I s η = ∅ := by
  ext t
  rw [mem_verticalSection_iff, mem_tubularNeighborhood_iff_exists_horizontalWindow hK hf, hempty]
  simp

/-- When `I` is compact and order-connected, `f` is continuous on `I`, `0 ≤ η`, and
`horizontalWindow I s η` is nonempty, the vertical section `verticalSection f I s η` is the closed
interval `[sInf (f '' horizontalWindow I s η) - η, sSup (f '' horizontalWindow I s η) + η]`. -/
theorem verticalSection_eq_Icc {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I) (hO : I.OrdConnected)
    (hf : ContinuousOn f I) {s η : ℝ} (hη : 0 ≤ η)
    (hne : (horizontalWindow I s η).Nonempty) :
    verticalSection f I s η =
      Set.Icc (sInf (f '' horizontalWindow I s η) - η)
        (sSup (f '' horizontalWindow I s η) + η) := by
  let K : Set ℝ := horizontalWindow I s η
  have hK_sub : K ⊆ I := Set.inter_subset_left
  have hKK : IsCompact K := hK.inter_right isClosed_Icc
  have hKO : K.OrdConnected := hO.inter Set.ordConnected_Icc
  have hfK : ContinuousOn f K := hf.mono hK_sub
  have hImK : IsCompact (f '' K) := hKK.image_of_continuousOn hfK
  have hImConn : IsConnected (f '' K) := ⟨hne.image f, hKO.isPreconnected.image f hfK⟩
  have hImEq : f '' K = Set.Icc (sInf (f '' K)) (sSup (f '' K)) :=
    eq_Icc_csInf_csSup_of_connected_bdd_closed hImConn hImK.bddBelow hImK.bddAbove hImK.isClosed
  have hmM : sInf (f '' K) ≤ sSup (f '' K) :=
    csInf_le_csSup (hne.image f) hImK.bddBelow hImK.bddAbove
  ext t
  rw [mem_verticalSection_iff, mem_tubularNeighborhood_iff_exists_horizontalWindow hK hf]
  change (∃ x ∈ K, |f x - t| ≤ η) ↔ t ∈ Set.Icc (sInf (f '' K) - η) (sSup (f '' K) + η)
  constructor
  · rintro ⟨x, hx, hfxt⟩
    have hfx : f x ∈ Set.Icc (sInf (f '' K)) (sSup (f '' K)) :=
      hImEq ▸ Set.mem_image_of_mem f hx
    have habs := abs_sub_le_iff.mp hfxt
    exact ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
  · rintro ⟨htlo, hthi⟩
    let y : ℝ := min (sSup (f '' K)) (max (sInf (f '' K)) t)
    have hy_mem : y ∈ f '' K := by
      rw [hImEq]
      exact ⟨le_min hmM (le_max_left _ _), min_le_left _ _⟩
    obtain ⟨x, hx, hfx⟩ := hy_mem
    refine ⟨x, hx, ?_⟩
    rw [hfx]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h1 : y ≤ t + η := (min_le_right _ _).trans (max_le (by linarith) (by linarith))
      linarith
    · have h2 : t - η ≤ y := le_min (by linarith) (le_trans (by linarith) (le_max_right _ _))
      linarith

/-- When `I` is compact and order-connected, `f` is continuous on `I`, `0 ≤ η`, and
`horizontalWindow I s η` is nonempty, the one-dimensional Lebesgue length of
`verticalSection f I s η` equals `oscOn f (horizontalWindow I s η) + 2 * η`. -/
theorem volume_real_verticalSection_eq {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hf : ContinuousOn f I) {s η : ℝ} (hη : 0 ≤ η)
    (hne : (horizontalWindow I s η).Nonempty) :
    MeasureTheory.volume.real (verticalSection f I s η) =
      oscOn f (horizontalWindow I s η) + 2 * η := by
  let K : Set ℝ := horizontalWindow I s η
  have hKK : IsCompact K := hK.inter_right isClosed_Icc
  have hfK : ContinuousOn f K := hf.mono Set.inter_subset_left
  have hImK : IsCompact (f '' K) := hKK.image_of_continuousOn hfK
  have hmM : sInf (f '' K) ≤ sSup (f '' K) :=
    csInf_le_csSup (hne.image f) hImK.bddBelow hImK.bddAbove
  have hle : sInf (f '' K) - η ≤ sSup (f '' K) + η := by linarith
  rw [verticalSection_eq_Icc hK hO hf hη hne, Real.volume_real_Icc_of_le hle,
    oscOn_eq_sSup_sub_sInf hne hImK.isBounded]
  ring

private lemma verticalSection_Icc_eq_empty_of_notMem {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {s η : ℝ} (hη : 0 ≤ η)
    (hs : s ∉ Set.Icc (a - η) (b + η)) :
    verticalSection f (Set.Icc a b) s η = ∅ :=
  verticalSection_eq_empty_of_horizontalWindow_eq_empty isCompact_Icc hf
    (Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      hs ((horizontalWindow_Icc_nonempty_iff hab hη).mp hne))

private lemma volume_verticalSection_Icc_lt_top {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    MeasureTheory.volume (verticalSection f (Set.Icc a b) s η) < ⊤ := by
  by_cases hs : s ∈ Set.Icc (a - η) (b + η)
  · rw [verticalSection_eq_Icc isCompact_Icc Set.ordConnected_Icc hf hη
      ((horizontalWindow_Icc_nonempty_iff hab hη).mpr hs), Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · rw [verticalSection_Icc_eq_empty_of_notMem hab hf hη hs, MeasureTheory.measure_empty]
    exact ENNReal.zero_lt_top

private lemma setLIntegral_volume_verticalSection_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {η : ℝ} (hη : 0 ≤ η) :
    (∫⁻ s in Set.Icc (a - η) (b + η),
        MeasureTheory.volume (verticalSection f (Set.Icc a b) s η)) =
      eTubularArea f (Set.Icc a b) η := by
  have hs_meas : MeasurableSet (tubularNeighborhood f (Set.Icc a b) η) :=
    measurableSet_tubularNeighborhood isCompact_Icc hf η
  have hind :
      Set.indicator (Set.Icc (a - η) (b + η))
          (fun s ↦ MeasureTheory.volume (verticalSection f (Set.Icc a b) s η)) =
        fun s ↦ MeasureTheory.volume (verticalSection f (Set.Icc a b) s η) := by
    ext s
    by_cases hs : s ∈ Set.Icc (a - η) (b + η)
    · exact Set.indicator_of_mem hs _
    · rw [Set.indicator_of_notMem hs, verticalSection_Icc_eq_empty_of_notMem hab hf hη hs,
        MeasureTheory.measure_empty]
  rw [← MeasureTheory.lintegral_indicator measurableSet_Icc, hind, eTubularArea_def,
    MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_apply hs_meas]
  rfl

private lemma integrableOn_volume_real_verticalSection_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {η : ℝ} (hη : 0 ≤ η) :
    MeasureTheory.IntegrableOn
      (fun s ↦ MeasureTheory.volume.real (verticalSection f (Set.Icc a b) s η))
      (Set.Icc (a - η) (b + η)) := by
  have hs_meas := measurableSet_tubularNeighborhood isCompact_Icc hf η
  have hmeas := measurable_measure_prodMk_left (ν := MeasureTheory.volume) hs_meas
  have hlt :
      (∫⁻ s in Set.Icc (a - η) (b + η),
          MeasureTheory.volume (verticalSection f (Set.Icc a b) s η)) ≠ ⊤ := by
    rw [setLIntegral_volume_verticalSection_Icc hab hf hη]
    exact (eTubularArea_lt_top isCompact_Icc hf η).ne
  exact MeasureTheory.integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hlt

/-- Tonelli area formula on `[a, b]`: for `a ≤ b`, continuous `f` on `[a, b]`, and `0 ≤ η`, the
planar tubular area `tubularArea f (Set.Icc a b) η` equals the integral over `[a - η, b + η]` of
the vertical section length `MeasureTheory.volume.real (verticalSection f (Set.Icc a b) s η)`. -/
theorem tubularArea_Icc_eq_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {η : ℝ} (hη : 0 ≤ η) :
    tubularArea f (Set.Icc a b) η =
      ∫ s in Set.Icc (a - η) (b + η),
        MeasureTheory.volume.real (verticalSection f (Set.Icc a b) s η) := by
  have hs_meas := measurableSet_tubularNeighborhood isCompact_Icc hf η
  have hmeas : Measurable fun s ↦ MeasureTheory.volume (verticalSection f (Set.Icc a b) s η) :=
    measurable_measure_prodMk_left hs_meas
  have hae :
      ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc (a - η) (b + η)),
        MeasureTheory.volume (verticalSection f (Set.Icc a b) s η) < ⊤ :=
    Filter.Eventually.of_forall (volume_verticalSection_Icc_lt_top hab hf hη)
  symm
  calc
    (∫ s in Set.Icc (a - η) (b + η),
        MeasureTheory.volume.real (verticalSection f (Set.Icc a b) s η))
      = (∫⁻ s in Set.Icc (a - η) (b + η),
          MeasureTheory.volume (verticalSection f (Set.Icc a b) s η)).toReal := by
          simpa only [MeasureTheory.measureReal_def] using
            MeasureTheory.integral_toReal hmeas.aemeasurable hae
    _ = (eTubularArea f (Set.Icc a b) η).toReal := by
          rw [setLIntegral_volume_verticalSection_Icc hab hf hη]
    _ = tubularArea f (Set.Icc a b) η := rfl

private lemma int_div_mem_Icc_iff {q r : ℤ} (hq : 1 ≤ q) {u v : ℝ} :
    (r : ℝ) / (q : ℝ) ∈ Set.Icc u v ↔ r ∈ Set.Icc ⌈(q : ℝ) * u⌉ ⌊(q : ℝ) * v⌋ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hq_pos, div_le_iff₀ hq_pos, mul_comm u (q : ℝ),
    mul_comm v (q : ℝ), Int.ceil_le, Int.le_floor]

private lemma setOf_int_div_mem_Icc_eq {q : ℤ} (hq : 1 ≤ q) (u v : ℝ) :
    { r : ℤ | (r : ℝ) / (q : ℝ) ∈ Set.Icc u v } =
      (Finset.Icc ⌈(q : ℝ) * u⌉ ⌊(q : ℝ) * v⌋ : Set ℤ) := by
  ext r
  simp [int_div_mem_Icc_iff hq]

/-- For every integer `q ≥ 1` and real endpoints `u, v : ℝ`, the set of numerators `r : ℤ` with
`(r : ℝ) / (q : ℝ) ∈ [u, v]` is finite. -/
theorem finite_int_div_mem_Icc {q : ℤ} (hq : 1 ≤ q) (u v : ℝ) :
    { r : ℤ | (r : ℝ) / (q : ℝ) ∈ Set.Icc u v }.Finite := by
  rw [setOf_int_div_mem_Icc_eq hq u v]
  exact Finset.finite_toSet _

/-- For every integer `q ≥ 1` and closed bounded interval `[u, v]` with `u ≤ v`, the number of
integers `r : ℤ` satisfying `(r : ℝ) / (q : ℝ) ∈ [u, v]` lies in
`[q * (v - u) - 1, q * (v - u) + 1]`. -/
theorem card_int_div_mem_Icc_bounds {q : ℤ} (hq : 1 ≤ q) {u v : ℝ} (huv : u ≤ v) :
    (q : ℝ) * (v - u) - 1 ≤ (Nat.card { r : ℤ | (r : ℝ) / (q : ℝ) ∈ Set.Icc u v } : ℝ) ∧
      (Nat.card { r : ℤ | (r : ℝ) / (q : ℝ) ∈ Set.Icc u v } : ℝ) ≤ (q : ℝ) * (v - u) + 1 := by
  let L : ℤ := ⌈(q : ℝ) * u⌉
  let U : ℤ := ⌊(q : ℝ) * v⌋
  rw [setOf_int_div_mem_Icc_eq hq u v, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hL_ge : (q : ℝ) * u ≤ (L : ℝ) := Int.le_ceil _
  have hL_lt : (L : ℝ) < (q : ℝ) * u + 1 := Int.ceil_lt_add_one _
  have hU_le : (U : ℝ) ≤ (q : ℝ) * v := Int.floor_le _
  have hU_gt : (q : ℝ) * v - 1 < (U : ℝ) := Int.sub_one_lt_floor _
  by_cases hLU : L ≤ U
  · have hcard_int : ((Finset.Icc L U).card : ℤ) = U + 1 - L := Int.card_Icc_of_le L U (by omega)
    have hcast : ((Finset.Icc L U).card : ℝ) = (U : ℝ) - (L : ℝ) + 1 := by
      exact_mod_cast (by omega : ((Finset.Icc L U).card : ℤ) = U - L + 1)
    rw [hcast]
    exact ⟨by linarith, by linarith⟩
  · have hUL_real : (U : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : U + 1 ≤ L)
    rw [Finset.Icc_eq_empty hLU, Finset.card_empty, Nat.cast_zero]
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 0 ≤ q)
    have hprod_nonneg : 0 ≤ (q : ℝ) * (v - u) := mul_nonneg hq_nonneg (sub_nonneg.mpr huv)
    exact ⟨by linarith, by linarith⟩

private lemma int_mem_Icc_ceil_of_abs_sub_lt {k q : ℤ} {Q : ℕ} {x M η : ℝ}
    (hq1 : 1 ≤ q) (hqQ : q ≤ (Q : ℤ)) (hx : |x| ≤ |M|) (hsub : |x - (k : ℝ) / (q : ℝ)| < η)
    (hη : 0 ≤ η) :
    k ∈ Set.Icc (-⌈(|M| + η) * (Q : ℝ)⌉) ⌈(|M| + η) * (Q : ℝ)⌉ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_le : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  have hdiv_le : |(k : ℝ) / (q : ℝ)| ≤ |M| + η := by
    have htri : |(k : ℝ) / (q : ℝ)| ≤ |x| + |x - (k : ℝ) / (q : ℝ)| := by
      simpa only [sub_sub_cancel] using abs_sub x (x - (k : ℝ) / (q : ℝ))
    linarith
  have hk_abs : |(k : ℝ)| ≤ (⌈(|M| + η) * (Q : ℝ)⌉ : ℝ) := by
    calc
      |(k : ℝ)| = |(k : ℝ) / (q : ℝ)| * (q : ℝ) := by
        rw [abs_div, abs_of_pos hq_pos, div_mul_cancel₀ _ hq_pos.ne']
      _ ≤ (|M| + η) * (Q : ℝ) := mul_le_mul hdiv_le hq_le hq_pos.le (by positivity)
      _ ≤ (⌈(|M| + η) * (Q : ℝ)⌉ : ℝ) := Int.le_ceil _
  exact ⟨by exact_mod_cast (abs_le.mp hk_abs).1, by exact_mod_cast (abs_le.mp hk_abs).2⟩

/-- Whenever both `I ⊆ ℝ` and its image `f '' I` are bounded, the lattice set
`rationalPointSet f I δ Q` is finite for every proximity parameter `δ : ℝ` and denominator bound
`Q : ℕ`. -/
theorem finite_rationalPointSet {f : ℝ → ℝ} {I : Set ℝ} (hI : Bornology.IsBounded I)
    (hf : Bornology.IsBounded (f '' I)) (δ : ℝ) (Q : ℕ) :
    (rationalPointSet f I δ Q).Finite := by
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp hI
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hf
  let η : ℝ := |δ / (Q : ℝ)| + 1
  let P : ℤ := ⌈(|A| + η) * (Q : ℝ)⌉
  let R : ℤ := ⌈(|B| + η) * (Q : ℝ)⌉
  refine ((Set.finite_Icc (-P) P).prod
    ((Set.finite_Icc 1 (Q : ℤ)).prod (Set.finite_Icc (-R) R))).subset ?_
  rintro ⟨p, q, r⟩ hmem
  obtain ⟨hq1, hqQ, htub⟩ := mem_rationalPointSet_iff.mp hmem
  obtain ⟨hne, _, hinf⟩ := mem_tubularNeighborhood_iff.mp htub
  let g : ℝ → ℝ := fun x ↦ max |x - (p : ℝ) / (q : ℝ)| |f x - (r : ℝ) / (q : ℝ)|
  have hlt : sInf (g '' I) < η := by
    dsimp [η]
    linarith [le_abs_self (δ / (Q : ℝ))]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ :=
    (csInf_lt_iff (bddBelow_max_abs_image f I ((p : ℝ) / (q : ℝ), (r : ℝ) / (q : ℝ)))
      (hne.image g)).mp hlt
  have hxA : |x| ≤ |A| := (Real.norm_eq_abs x ▸ hA x hx).trans (le_abs_self A)
  have hfxB : |f x| ≤ |B| :=
    (Real.norm_eq_abs (f x) ▸ hB (f x) (Set.mem_image_of_mem f hx)).trans (le_abs_self B)
  exact ⟨int_mem_Icc_ceil_of_abs_sub_lt hq1 hqQ hxA ((le_max_left _ _).trans_lt hxlt)
      (by positivity),
    ⟨hq1, hqQ⟩,
    int_mem_Icc_ceil_of_abs_sub_lt hq1 hqQ hfxB ((le_max_right _ _).trans_lt hxlt)
      (by positivity)⟩

private lemma finite_int_div_mem_verticalSection_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {η : ℝ} (hη : 0 ≤ η) {q : ℤ} (hq : 1 ≤ q) (p : ℤ) :
    { r : ℤ |
      (r : ℝ) / (q : ℝ) ∈ verticalSection f (Set.Icc a b) ((p : ℝ) / (q : ℝ)) η }.Finite := by
  by_cases hs : (p : ℝ) / (q : ℝ) ∈ Set.Icc (a - η) (b + η)
  · rw [verticalSection_eq_Icc isCompact_Icc Set.ordConnected_Icc hf hη
      ((horizontalWindow_Icc_nonempty_iff hab hη).mpr hs)]
    exact finite_int_div_mem_Icc hq _ _
  · rw [verticalSection_Icc_eq_empty_of_notMem hab hf hη hs]
    simp

/-- Fiber decomposition of `rationalPointCount` on `[a, b]` (`a ≤ b`) for continuous `f`,
`0 ≤ δ`, and `1 ≤ Q`: partitioning triples `(p, q, r)` by denominator `1 ≤ q ≤ Q` and abscissa
numerator `p ∈ [⌈q * (a - δ / Q)⌉, ⌊q * (b + δ / Q)⌋]` expresses `rationalPointCount` as the nested
sum of vertical-section rational point counts. -/
theorem rationalPointCount_Icc_eq_sum {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {δ : ℝ} (hδ : 0 ≤ δ) {Q : ℕ} (hQ : 1 ≤ Q) :
    rationalPointCount f (Set.Icc a b) δ Q =
      ∑ q ∈ Finset.Icc (1 : ℤ) (Q : ℤ),
        ∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - δ / (Q : ℝ))⌉ ⌊(q : ℝ) * (b + δ / (Q : ℝ))⌋,
          Nat.card { r : ℤ |
            (r : ℝ) / (q : ℝ) ∈
              verticalSection f (Set.Icc a b) ((p : ℝ) / (q : ℝ)) (δ / (Q : ℝ)) } := by
  classical
  let I : Set ℝ := Set.Icc a b
  let η : ℝ := δ / (Q : ℝ)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hη : 0 ≤ η := div_nonneg hδ hQ_pos.le
  let Qset : Finset ℤ := Finset.Icc (1 : ℤ) (Q : ℤ)
  let Pset : ℤ → Finset ℤ := fun q ↦ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋
  let Rset : ∀ q ∈ Qset, ℤ → Finset ℤ := fun q hq p ↦
    (finite_int_div_mem_verticalSection_Icc hab hf hη (Finset.mem_Icc.mp hq).1 p).toFinset
  let fiberQ : { q // q ∈ Qset } → Finset (ℤ × ℤ × ℤ) := fun q ↦
    (Pset q.val).biUnion fun p ↦ (Rset q.val q.property p).image fun r ↦ (p, q.val, r)
  let S : Finset (ℤ × ℤ × ℤ) := Qset.attach.biUnion fiberQ
  -- Step 1: Identify `rationalPointSet f I δ Q` with the disjoint union of finite vertical fibers.
  have hS_eq : (S : Set (ℤ × ℤ × ℤ)) = rationalPointSet f I δ Q := by
    ext ⟨p, q, r⟩
    simp only [S, fiberQ, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.iUnion_true,
      Set.mem_iUnion, mem_rationalPointSet_iff]
    constructor
    · rintro ⟨⟨q', hq'⟩, p', _, hmem_r⟩
      rw [Finset.mem_image] at hmem_r
      obtain ⟨r', hr', heq⟩ := hmem_r
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      rw [Set.Finite.mem_toFinset] at hr'
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq'
      exact ⟨hq1, hqQ, mem_verticalSection_iff.mp hr'⟩
    · rintro ⟨hq1, hqQ, htub⟩
      have hq_mem : q ∈ Qset := Finset.mem_Icc.mpr ⟨hq1, hqQ⟩
      have hr_vs : (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η :=
        mem_verticalSection_iff.mpr htub
      have hp_Icc : (p : ℝ) / (q : ℝ) ∈ Set.Icc (a - η) (b + η) := by
        by_contra hnot
        rw [verticalSection_Icc_eq_empty_of_notMem hab hf hη hnot] at hr_vs
        exact hr_vs
      have hp_mem : p ∈ Pset q := Finset.mem_Icc.mpr ((int_div_mem_Icc_iff hq1).mp hp_Icc)
      exact ⟨⟨q, hq_mem⟩, p, hp_mem,
        Finset.mem_image.mpr ⟨r, (Set.Finite.mem_toFinset _).mpr hr_vs, rfl⟩⟩
  -- Step 2: Sum cardinalities over pairwise-disjoint `q`- and `p`-fibers.
  rw [rationalPointCount_def]
  change Nat.card (rationalPointSet f I δ Q) = _
  rw [← hS_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisjQ : (Qset.attach : Set { q // q ∈ Qset }).PairwiseDisjoint fiberQ := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [fiberQ, Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    obtain ⟨_, _, _, _, rfl⟩ := ht₁
    obtain ⟨_, _, _, _, heq⟩ := ht₂
    exact hne (Subtype.ext (congrArg (fun x : ℤ × ℤ × ℤ ↦ x.2.1) heq).symm)
  rw [Finset.card_biUnion hdisjQ, ← Finset.sum_attach Qset fun q ↦
    ∑ p ∈ Pset q, Nat.card { r : ℤ |
      (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η }]
  refine Finset.sum_congr rfl fun ⟨q, hq⟩ _ ↦ ?_
  dsimp [fiberQ]
  have hdisjP :
      (Pset q : Set ℤ).PairwiseDisjoint
        (fun p ↦ (Rset q hq p).image fun r ↦ (p, q, r)) := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_image] at ht₁ ht₂
    obtain ⟨_, _, rfl⟩ := ht₁
    obtain ⟨_, _, heq⟩ := ht₂
    exact hne (congrArg Prod.fst heq).symm
  rw [Finset.card_biUnion hdisjP]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinj : Function.Injective (fun r : ℤ ↦ (p, q, r)) := fun r₁ r₂ h ↦
    congrArg (fun x : ℤ × ℤ × ℤ ↦ x.2.2) h
  rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq]

/-! ### 3. Small-scale tubular area asymptotics -/

/-- Quantitative small-scale tubular area bounds on `[a, b]` (`a < b`) from two-sided closed
subinterval oscillation bounds with exponent `β ∈ (0, 1)` and parameters `c, C, η_f > 0`: for every
`η ∈ (0, min (min (η_f / 2) ((b - a) / 4)) 1]`, the planar area `tubularArea f (Set.Icc a b) η` lies
between `2 ^ (β - 1) * c * (b - a) * η ^ β` and `(b - a + 2) * (2 ^ β * C + 2) * η ^ β`. -/
theorem tubularArea_bounds_of_oscOn_Icc {f : ℝ → ℝ} {a b β c C η_f : ℝ} (hab : a < b)
    (hβ : β ∈ Set.Ioo 0 1) (hc : 0 < c) (hC : 0 < C) (hη_f : 0 < η_f)
    (hosc : ∀ u v : ℝ, u < v → Set.Icc u v ⊆ Set.Icc a b → v - u ≤ η_f →
      Bornology.IsBounded (f '' Set.Icc u v) ∧
        c * (v - u) ^ β ≤ oscOn f (Set.Icc u v) ∧
        oscOn f (Set.Icc u v) ≤ C * (v - u) ^ β)
    {η : ℝ} (hη : η ∈ Set.Ioc 0 (min (min (η_f / 2) ((b - a) / 4)) 1)) :
    (2 : ℝ) ^ (β - 1) * c * (b - a) * η ^ β ≤ tubularArea f (Set.Icc a b) η ∧
      tubularArea f (Set.Icc a b) η ≤ (b - a + 2) * ((2 : ℝ) ^ β * C + 2) * η ^ β := by
  let I : Set ℝ := Set.Icc a b
  have hint_ne : (interior I).Nonempty := by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab
  have hf_cont : ContinuousOn f I :=
    ((isStronglyUniformlyOscillatingOn_iff_Icc isCompact_Icc Set.ordConnected_Icc hint_ne).mpr
      ⟨hβ, c, C, η_f, hc, hC, hη_f, hosc⟩).continuousOn isCompact_Icc Set.ordConnected_Icc hint_ne
  have hη_pos : 0 < η := hη.1
  have hη_le_half : η ≤ η_f / 2 := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_le_quarter : η ≤ (b - a) / 4 := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη_le_one : η ≤ 1 := hη.2.trans (min_le_right _ _)
  have hinteg := integrableOn_volume_real_verticalSection_Icc hab.le hf_cont hη_pos.le
  have hmul_rpow : (2 * η) ^ β = (2 : ℝ) ^ β * η ^ β := Real.mul_rpow zero_le_two hη_pos.le
  rw [tubularArea_Icc_eq_integral hab.le hf_cont hη_pos.le]
  constructor
  · -- Step 1: Lower bound by integrating over the interior strip `[a + η, b - η]`.
    let Jin : Set ℝ := Set.Icc (a + η) (b - η)
    have hJin_sub : Jin ⊆ Set.Icc (a - η) (b + η) :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    have hJin_le : a + η ≤ b - η := by linarith
    have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ c * (2 * η) ^ β) Jin :=
      MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hint_sub := MeasureTheory.setIntegral_mono_set hinteg
      (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
      hJin_sub.eventuallySubset
    have hint_lo := MeasureTheory.setIntegral_mono_on hconst_int (hinteg.mono_set hJin_sub)
      measurableSet_Icc fun s hs ↦ by
        rw [volume_real_verticalSection_eq isCompact_Icc Set.ordConnected_Icc hf_cont hη_pos.le
          ((horizontalWindow_Icc_nonempty_iff hab.le hη_pos.le).mpr (hJin_sub hs))]
        have hsub : Set.Icc (s - η) (s + η) ⊆ I :=
          Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2])
        rw [horizontalWindow_def, Set.inter_eq_right.mpr hsub]
        have hlo := (hosc (s - η) (s + η) (by linarith) hsub (by linarith)).2.1
        have hlen : s + η - (s - η) = 2 * η := by ring
        rw [hlen] at hlo
        linarith
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hJin_le] at hint_lo
    have htwo_pow : (2 : ℝ) ^ β / 2 = (2 : ℝ) ^ (β - 1) := by
      rw [Real.rpow_sub two_pos β 1, Real.rpow_one]
    calc
      (2 : ℝ) ^ (β - 1) * c * (b - a) * η ^ β
        = (b - a) / 2 * (c * (2 * η) ^ β) := by rw [hmul_rpow, ← htwo_pow]; ring
      _ ≤ (b - η - (a + η)) * (c * (2 * η) ^ β) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ∫ s in Set.Icc (a - η) (b + η),
            MeasureTheory.volume.real (verticalSection f I s η) := hint_lo.trans hint_sub
  · -- Step 2: Upper bound over `[a - η, b + η]` using `oscOn ≤ C * (2 * η) ^ β` and `η ≤ η ^ β`.
    have hconst_int :
        MeasureTheory.IntegrableOn
          (fun _ : ℝ ↦ ((2 : ℝ) ^ β * C + 2) * η ^ β) (Set.Icc (a - η) (b + η)) :=
      MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hη_le_rpow : η ≤ η ^ β := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hη_pos hη_le_one hβ.2.le
    have hint_hi := MeasureTheory.setIntegral_mono_on hinteg hconst_int measurableSet_Icc
      fun s hs ↦ by
        have hne := (horizontalWindow_Icc_nonempty_iff hab.le hη_pos.le).mpr hs
        rw [volume_real_verticalSection_eq isCompact_Icc Set.ordConnected_Icc hf_cont hη_pos.le hne]
        let u_s : ℝ := max a (s - η)
        let v_s : ℝ := min b (s + η)
        have hwin_eq : horizontalWindow I s η = Set.Icc u_s v_s := by
          rw [horizontalWindow_def, Set.Icc_inter_Icc]
        have hosc_le : oscOn f (horizontalWindow I s η) ≤ (2 : ℝ) ^ β * C * η ^ β := by
          rw [hwin_eq]
          rcases eq_or_lt_of_le (Set.nonempty_Icc.mp (hwin_eq ▸ hne)) with heq | hlt
          · rw [heq, Set.Icc_self, oscOn_singleton]
            positivity
          · have hsub : Set.Icc u_s v_s ⊆ I :=
              Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
            have hlen_le : v_s - u_s ≤ 2 * η := by
              linarith [le_max_right a (s - η), min_le_right b (s + η)]
            have hhi := (hosc u_s v_s hlt hsub (hlen_le.trans (by linarith))).2.2
            calc
              oscOn f (Set.Icc u_s v_s) ≤ C * (v_s - u_s) ^ β := hhi
              _ ≤ C * (2 * η) ^ β := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (sub_pos.mpr hlt).le hlen_le hβ.1.le) hC.le
              _ = (2 : ℝ) ^ β * C * η ^ β := by rw [hmul_rpow]; ring
        linarith
    have houter_le : a - η ≤ b + η := by linarith
    rw [MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le houter_le] at hint_hi
    exact hint_hi.trans ((mul_le_mul_of_nonneg_right (by linarith : b + η - (a - η) ≤ b - a + 2)
      (by positivity : 0 ≤ ((2 : ℝ) ^ β * C + 2) * η ^ β)).trans_eq (by ring))

/-- Small-scale two-sided power-law bounds on `tubularArea f (Set.Icc a b) η` (`a < b`) for any
strongly uniformly oscillating function `f` of exponent `β` on `[a, b]`. -/
theorem tubularArea_bounds_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {a b β : ℝ}
    (hab : a < b) (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) β) :
    ∃ c₁ c₂ η₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < η₀ ∧
      ∀ η ∈ Set.Ioc 0 η₀,
        c₁ * η ^ β ≤ tubularArea f (Set.Icc a b) η ∧
          tubularArea f (Set.Icc a b) η ≤ c₂ * η ^ β := by
  have hint : (interior (Set.Icc a b)).Nonempty := by
    rw [interior_Icc]
    exact Set.nonempty_Ioo.mpr hab
  obtain ⟨hβ, c, C, η_f, hc, hC, hη_f, hosc⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc isCompact_Icc Set.ordConnected_Icc hint).mp hf
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨(2 : ℝ) ^ (β - 1) * c * (b - a), (b - a + 2) * ((2 : ℝ) ^ β * C + 2),
    min (min (η_f / 2) ((b - a) / 4)) 1,
    mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hc) hba,
    mul_pos (by linarith) (by positivity),
    lt_min (lt_min (half_pos hη_f) (by linarith)) zero_lt_one,
    fun η hη ↦ tubularArea_bounds_of_oscOn_Icc hab hβ hc hC hη_f hosc hη⟩

private lemma isTheta_nhdsGT_zero_of_Ioc_bounds {F G : ℝ → ℝ} {c₁ c₂ η₀ : ℝ}
    (hc₁ : 0 < c₁) (hη₀ : 0 < η₀) (hG : ∀ η ∈ Set.Ioc 0 η₀, 0 ≤ G η)
    (hbounds : ∀ η ∈ Set.Ioc 0 η₀, c₁ * G η ≤ F η ∧ F η ≤ c₂ * G η) :
    F =Θ[nhdsWithin 0 (Set.Ioi 0)] G := by
  refine ⟨Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη
    obtain ⟨hlo, hhi⟩ := hbounds η hη
    have hF : 0 ≤ F η := (mul_nonneg hc₁.le (hG η hη)).trans hlo
    rw [Real.norm_of_nonneg hF, Real.norm_of_nonneg (hG η hη)]
    exact hhi
  · filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη
    obtain ⟨hlo, _⟩ := hbounds η hη
    have hF : 0 ≤ F η := (mul_nonneg hc₁.le (hG η hη)).trans hlo
    rw [Real.norm_of_nonneg (hG η hη), Real.norm_of_nonneg hF]
    exact (le_inv_mul_iff₀ hc₁).mpr (by linarith)

/-- For any strongly uniformly oscillating function `f` with exponent `β` on a compact
order-connected interval `I` with nonempty interior, the planar tubular area satisfies
`tubularArea f I η = Θ(η ^ β)` as `η → 0⁺`. -/
theorem tubularArea_isTheta_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) :
    (fun η ↦ tubularArea f I η) =Θ[nhdsWithin 0 (Set.Ioi 0)] fun η ↦ η ^ β := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  obtain ⟨c₁, c₂, η₀, hc₁, _, hη₀, hbounds⟩ :=
    tubularArea_bounds_of_isStronglyUniformlyOscillatingOn hab hf
  exact isTheta_nhdsGT_zero_of_Ioc_bounds hc₁ hη₀
    (fun η hη ↦ Real.rpow_nonneg hη.1.le β) hbounds

/-- Small-scale linear tubular area bounds on `[a, b]` (`a < b`) for any `K`-Lipschitz function
`f`: for all `η ∈ (0, 1]`, `tubularArea f (Set.Icc a b) η` lies between `2 * (b - a) * η` and
`2 * (K + 1) * (b - a + 2) * η`. -/
theorem tubularArea_bounds_of_lipschitzOnWith {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {K : NNReal}
    (hlip : LipschitzOnWith K f (Set.Icc a b)) {η : ℝ} (hη : η ∈ Set.Ioc 0 1) :
    2 * (b - a) * η ≤ tubularArea f (Set.Icc a b) η ∧
      tubularArea f (Set.Icc a b) η ≤ 2 * ((K : ℝ) + 1) * (b - a + 2) * η := by
  let I : Set ℝ := Set.Icc a b
  have hf_cont : ContinuousOn f I := hlip.continuousOn
  have hη_pos : 0 < η := hη.1
  have hη_le_one : η ≤ 1 := hη.2
  have hinteg := integrableOn_volume_real_verticalSection_Icc hab.le hf_cont hη_pos.le
  have hbddI : Bornology.IsBounded (f '' I) :=
    (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
  have houter_le : a - η ≤ b + η := by linarith
  rw [tubularArea_Icc_eq_integral hab.le hf_cont hη_pos.le]
  constructor
  · have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ 2 * η) (Set.Icc (a - η) (b + η)) :=
      MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hint_lo := MeasureTheory.setIntegral_mono_on hconst_int hinteg measurableSet_Icc
      fun s hs ↦ by
        rw [volume_real_verticalSection_eq isCompact_Icc Set.ordConnected_Icc hf_cont hη_pos.le
          ((horizontalWindow_Icc_nonempty_iff hab.le hη_pos.le).mpr hs)]
        linarith [oscOn_nonneg f (horizontalWindow I s η)]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le houter_le] at hint_lo
    exact ((mul_le_mul_of_nonneg_right (by linarith : b - a ≤ b + η - (a - η))
      (by positivity : 0 ≤ 2 * η)).trans hint_lo).trans' (by ring_nf; rfl)
  · have hconst_int :
        MeasureTheory.IntegrableOn
          (fun _ : ℝ ↦ 2 * ((K : ℝ) + 1) * η) (Set.Icc (a - η) (b + η)) :=
      MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hint_hi := MeasureTheory.setIntegral_mono_on hinteg hconst_int measurableSet_Icc
      fun s hs ↦ by
        rw [volume_real_verticalSection_eq isCompact_Icc Set.ordConnected_Icc hf_cont hη_pos.le
          ((horizontalWindow_Icc_nonempty_iff hab.le hη_pos.le).mpr hs)]
        have hbdd_win : Bornology.IsBounded (f '' horizontalWindow I s η) :=
          hbddI.subset (Set.image_mono Set.inter_subset_left)
        have hosc_le : oscOn f (horizontalWindow I s η) ≤ (K : ℝ) * (2 * η) := by
          rw [oscOn_le_iff hbdd_win (by positivity)]
          intro x hx y hy
          rw [mem_horizontalWindow_iff] at hx hy
          have hdist : dist x y ≤ 2 * η := (Real.dist_eq x y).symm ▸
            abs_sub_le_iff.mpr ⟨by linarith [hx.2.2, hy.2.1], by linarith [hy.2.2, hx.2.1]⟩
          exact (Real.dist_eq (f x) (f y)).symm ▸
            (hlip.dist_le_mul x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
        linarith
    rw [MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le houter_le] at hint_hi
    exact hint_hi.trans ((mul_le_mul_of_nonneg_right (by linarith : b + η - (a - η) ≤ b - a + 2)
      (by positivity : 0 ≤ 2 * ((K : ℝ) + 1) * η)).trans_eq (by ring))

/-- For any `K`-Lipschitz function `f` on a compact order-connected interval `I` with nonempty
interior, the planar tubular area scales linearly as `tubularArea f I η = Θ(η)` as `η → 0⁺`. -/
theorem tubularArea_isTheta_of_lipschitzOnWith {f : ℝ → ℝ} {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) {K : NNReal} (hlip : LipschitzOnWith K f I) :
    (fun η ↦ tubularArea f I η) =Θ[nhdsWithin 0 (Set.Ioi 0)] fun η ↦ η := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  have hba : 0 < b - a := sub_pos.mpr hab
  exact isTheta_nhdsGT_zero_of_Ioc_bounds (c₁ := 2 * (b - a))
    (c₂ := 2 * ((K : ℝ) + 1) * (b - a + 2)) (mul_pos two_pos hba) zero_lt_one
    (fun _ hη ↦ hη.1.le) fun _ hη ↦ tubularArea_bounds_of_lipschitzOnWith hab hlip hη

/-! ### 4. The Adiceam–Pavlenkov–Zorin Oscillation Principle Conjecture -/

/-- The Oscillation Principle for an individual curve `f : ℝ → ℝ` over `I ⊆ ℝ` at exponent `γ`:
there exists a Diophantine range exponent `α > 0` such that for every proximity schedule
`δ : ℕ → ℝ` taking values in `(0, 1 / 4]` for `Q ≥ 1` and satisfying `Q ^ (-α) = O(δ Q)` as
`Q → ∞`, the rational point count `rationalPointCount f I (δ Q) Q` has exact asymptotic order
`Θ((δ Q / Q) ^ γ * Q ^ 3)` as `Q → ∞`. -/
@[expose] def OscillationPrincipleFor (f : ℝ → ℝ) (I : Set ℝ) (γ : ℝ) : Prop :=
  ∃ α > (0 : ℝ), ∀ δ : ℕ → ℝ, (∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4)) →
    (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ →
    (fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) =Θ[Filter.atTop]
      (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3)

/-- Unfolding lemma for `OscillationPrincipleFor`. -/
theorem oscillationPrincipleFor_def (f : ℝ → ℝ) (I : Set ℝ) (γ : ℝ) :
    OscillationPrincipleFor f I γ =
      (∃ α > (0 : ℝ), ∀ δ : ℕ → ℝ, (∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4)) →
        (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ →
        (fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) =Θ[Filter.atTop]
          (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3)) :=
  rfl

theorem oscillationPrincipleFor_iff {f : ℝ → ℝ} {I : Set ℝ} {γ : ℝ} :
    OscillationPrincipleFor f I γ ↔
      ∃ α > (0 : ℝ), ∀ δ : ℕ → ℝ, (∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4)) →
        (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ →
        (fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) =Θ[Filter.atTop]
          (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) :=
  Iff.rfl

/-- **Adiceam–Pavlenkov–Zorin Oscillation Principle Conjecture**: for every compact
order-connected interval `I ⊆ ℝ` with nonempty interior and every continuous function `f : ℝ → ℝ`
that is monofractal on `I` with exponent `γ ∈ (0, 1)` and uniformly oscillating on `I` with some
exponent `β ∈ (0, 1]`, the curve `f` satisfies `OscillationPrincipleFor f I γ`, i.e., there exists
`α > 0` such that `rationalPointCount f I (δ Q) Q = Θ((δ Q / Q) ^ γ * Q ^ 3)` as `Q → ∞` for every
schedule `δ : ℕ → ℝ` with `δ Q ∈ (0, 1 / 4]` (`Q ≥ 1`) and `Q ^ (-α) = O(δ Q)`.

Formulated by Faustin Adiceam, Volodymyr Pavlenkov, and Evgeniy Zorin (*Rational Points and
Brownian Motion*; *Rational Points near Monofractal Curves and the Strong Oscillation
Principle*). -/
@[expose] def OscillationPrincipleConjecture : Prop :=
  ∀ (I : Set ℝ), IsCompact I → I.OrdConnected → (interior I).Nonempty →
    ∀ (f : ℝ → ℝ), ContinuousOn f I →
    ∀ γ ∈ Set.Ioo 0 1, IsMonofractalOn f I γ →
    (∃ β ∈ Set.Ioc 0 1, IsUniformlyOscillatingOn f I β) →
    OscillationPrincipleFor f I γ

/-- Unfolding lemma for `OscillationPrincipleConjecture`. -/
theorem oscillationPrincipleConjecture_def :
    OscillationPrincipleConjecture =
      (∀ (I : Set ℝ), IsCompact I → I.OrdConnected → (interior I).Nonempty →
        ∀ (f : ℝ → ℝ), ContinuousOn f I →
        ∀ γ ∈ Set.Ioo 0 1, IsMonofractalOn f I γ →
        (∃ β ∈ Set.Ioc 0 1, IsUniformlyOscillatingOn f I β) →
        OscillationPrincipleFor f I γ) :=
  rfl

theorem oscillationPrincipleConjecture_iff :
    OscillationPrincipleConjecture ↔
      ∀ (I : Set ℝ), IsCompact I → I.OrdConnected → (interior I).Nonempty →
        ∀ (f : ℝ → ℝ), ContinuousOn f I →
        ∀ γ ∈ Set.Ioo 0 1, IsMonofractalOn f I γ →
        (∃ β ∈ Set.Ioc 0 1, IsUniformlyOscillatingOn f I β) →
        OscillationPrincipleFor f I γ :=
  Iff.rfl

/-- Conditional specialization of `OscillationPrincipleConjecture` to a nondegenerate closed
interval `[a, b]` (`a < b`). -/
theorem OscillationPrincipleConjecture.oscillationPrincipleFor_Icc
    (hconj : OscillationPrincipleConjecture) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    (hmono : IsMonofractalOn f (Set.Icc a b) γ) {β : ℝ} (hβ : β ∈ Set.Ioc 0 1)
    (huo : IsUniformlyOscillatingOn f (Set.Icc a b) β) :
    OscillationPrincipleFor f (Set.Icc a b) γ :=
  hconj (Set.Icc a b) isCompact_Icc Set.ordConnected_Icc
    (by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab) f hf γ hγ hmono ⟨β, hβ, huo⟩

end Monofractal
