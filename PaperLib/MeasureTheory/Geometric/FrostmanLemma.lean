module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.MeasureTheory.Geometric.DyadicContent
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Frostman's Lemma for Compact, Analytic, and Borel Sets in Euclidean Space

This module proves Frostman's lemma in `EuclideanSpace ℝ (Fin n)` under standard Lean axioms for
compact sets
(Mattila, Theorem 8.8) and extends it to analytic and Borel measurable sets via dyadic net content
continuity (`PaperLib.MeasureTheory.Geometric.DyadicContent`) and compact-subset extraction
(Davies 1952 / Howroyd 1995 / Mattila, Theorem 8.17). It also provides global Frostman measure
bridges, the Frostman null-set equivalence for `α`-dimensional Hausdorff measure, locally
anti-Lipschitz pushforward stability on general Borel metric spaces, and concrete positive and
negative sharpness witnesses.

## Main declarations

- `MeasureTheory.IsFrostmanMeasure.measure_closedBall_le_of_top`,
  `MeasureTheory.IsFrostmanMeasure.measure_ball_le_of_top`,
  `MeasureTheory.isFrostmanMeasure_top_of_isFiniteMeasure`: global Frostman measure bridges
  promoting finite local Frostman measures to cutoff radius `⊤` and unpacking ball bounds.
- `MeasureTheory.exists_frostmanMeasure_of_isCompact`: **Compact Frostman's Lemma** on
  `EuclideanSpace ℝ (Fin n)`: every compact set `K` with `0 < μH[α] K` (`0 ≤ α`) carries a
  nontrivial finite global `α`-Frostman Borel measure supported on `K`.
- `MeasureTheory.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet`: compact-subset
  extraction preserving positive `α`-dimensional Hausdorff measure for analytic sets in
  `EuclideanSpace ℝ (Fin n)`.
- `MeasureTheory.exists_frostmanMeasure_of_analyticSet`,
  `MeasureTheory.exists_frostmanMeasure_of_measurableSet`: **Analytic and Borel Frostman's Lemma**
  on `EuclideanSpace ℝ (Fin n)`.
- `MeasureTheory.hausdorffMeasure_eq_zero_iff_forall_frostmanMeasure_of_analyticSet`,
  `MeasureTheory.hausdorffMeasure_eq_zero_iff_forall_frostmanMeasure`: Frostman null-set
  equivalence characterizing `μH[α] E = 0` by vanishing under all finite global `α`-Frostman
  measures supported on an ambient superset `B`.
- `MeasureTheory.IsFrostmanMeasure.map_of_antilipschitzOn`: stability of global finite Frostman
  measures under measurable maps satisfying a local anti-Lipschitz condition around the support.
- `MeasureTheory.exists_frostmanMeasure_unitInterval_euclideanOne`,
  `MeasureTheory.not_exists_nonzero_frostmanMeasure_singleton_euclideanOne`: domain-authentic
  positive and negative sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`.

## References

* Utsav Dewan, *Transference principles for divergence sets of dispersive equations and their
  applications*, arXiv:2610.20480 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### Global Frostman Measure Bridges -/

section GlobalBridge

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Unpacks a global (`r₀ = ⊤`) `(α, C, ⊤)`-Frostman measure bound on a closed metric ball
`Metric.closedBall x r` for `0 ≤ r`. -/
theorem IsFrostmanMeasure.measure_closedBall_le_of_top {μ : Measure X} {α : ℝ} {C : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ α C ⊤) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    μ (Metric.closedBall x r) ≤ C * ENNReal.ofReal r ^ α := by
  have hcb : Metric.closedBall x r = Metric.closedEBall x (ENNReal.ofReal r) := by
    ext y
    simp only [Metric.mem_closedBall, Metric.mem_closedEBall, edist_dist]
    exact (ENNReal.ofReal_le_ofReal_iff hr).symm
  rw [hcb]
  exact hμ.measure_closedEBall_le x le_top

/-- Unpacks a global (`r₀ = ⊤`) `(α, C, ⊤)`-Frostman measure bound on an open metric ball
`Metric.ball x r` for `0 ≤ r`. -/
theorem IsFrostmanMeasure.measure_ball_le_of_top {μ : Measure X} {α : ℝ} {C : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ α C ⊤) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    μ (Metric.ball x r) ≤ C * ENNReal.ofReal r ^ α :=
  (measure_mono Metric.ball_subset_closedBall).trans (hμ.measure_closedBall_le_of_top x hr)

/-- Any finite local `(α, C, r₀)`-Frostman measure with `0 ≤ α` is automatically a global
`(α, C', ⊤)`-Frostman measure for some finite constant `C' ≠ ⊤`. -/
theorem isFrostmanMeasure_top_of_isFiniteMeasure {μ : Measure X} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ α C r₀) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ IsFrostmanMeasure μ α C' ⊤ := by
  by_cases hr₀_top : r₀ = ⊤
  · exact ⟨C, hμ.const_ne_top, hr₀_top ▸ hμ⟩
  have hpow_pos : (0 : ℝ≥0∞) < r₀ ^ α := ENNReal.rpow_pos hμ.r₀_pos hr₀_top
  have hinv_top : (r₀ ^ α)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpow_pos.ne'
  let C' : ℝ≥0∞ := max C (μ univ * (r₀ ^ α)⁻¹)
  have hC'_top : C' ≠ ⊤ :=
    max_ne_top hμ.const_ne_top (ENNReal.mul_ne_top (measure_ne_top μ univ) hinv_top)
  refine ⟨C', hC'_top, ENNReal.zero_lt_top, hC'_top, fun x r _ ↦ ?_⟩
  by_cases hr : r ≤ r₀
  · exact (hμ.measure_closedEBall_le x hr).trans (mul_le_mul_left (le_max_left _ _) _)
  · have hr₀_le : r₀ ≤ r := le_of_not_ge hr
    have hpow_le : r₀ ^ α ≤ r ^ α := ENNReal.rpow_le_rpow hr₀_le hα
    have hpow_ne_top : r₀ ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα hr₀_top
    calc μ (Metric.closedEBall x r)
        ≤ μ univ := measure_mono (subset_univ _)
      _ = (μ univ * (r₀ ^ α)⁻¹) * r₀ ^ α := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hpow_pos.ne' hpow_ne_top, mul_one]
      _ ≤ C' * r ^ α := mul_le_mul' (le_max_right _ _) hpow_le

end GlobalBridge

/-! ### Compact Frostman's Lemma on `EuclideanSpace ℝ (Fin n)` -/

section CompactFrostman

private abbrev LevelCube (n k : ℕ) := Fin n → Fin (2 ^ k)

private def mkLevelCube {n : ℕ} (k : ℕ) (c : LevelCube n k) : UnitDyadicCube n :=
  ⟨k, c⟩

private noncomputable def descFinset {n : ℕ} (m : ℕ) (Q : UnitDyadicCube n) :
    Finset (LevelCube n m) :=
  by
    classical
    exact Finset.univ.filter fun c ↦ (mkLevelCube m c).toSet ⊆ Q.toSet

private lemma mem_descFinset_iff {n : ℕ} {m : ℕ} {Q : UnitDyadicCube n} {c : LevelCube n m} :
    c ∈ descFinset m Q ↔ (mkLevelCube m c).toSet ⊆ Q.toSet := by
  classical
  simp [descFinset]

private lemma descFinset_subset_of_toSet_subset {n : ℕ} {m : ℕ} {Q R : UnitDyadicCube n}
    (hQR : Q.toSet ⊆ R.toSet) : descFinset m Q ⊆ descFinset m R := by
  intro c hc
  rw [mem_descFinset_iff] at hc ⊢
  exact hc.trans hQR

private lemma mem_descFinset_ancestor {n : ℕ} {m k : ℕ} (hk : k ≤ m) (c : LevelCube n m) :
    c ∈ descFinset m ((mkLevelCube m c).ancestor k hk) := by
  rw [mem_descFinset_iff]
  exact (mkLevelCube m c).toSet_subset_ancestor hk

private lemma eq_ancestor_of_mem_descFinset {n : ℕ} {m : ℕ} {Q : UnitDyadicCube n}
    (hQm : Q.level ≤ m) {c : LevelCube n m} (hc : c ∈ descFinset m Q) :
    Q = (mkLevelCube m c).ancestor Q.level hQm := by
  rw [mem_descFinset_iff] at hc
  obtain ⟨x, hx⟩ := (mkLevelCube m c).toSet_nonempty
  exact UnitDyadicCube.eq_of_level_eq_of_inter_nonempty rfl
    ⟨x, hc hx, (mkLevelCube m c).toSet_subset_ancestor hQm hx⟩

private noncomputable def initWeight {n : ℕ} (α : ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (c : LevelCube n m) : ℝ≥0∞ :=
  by
    classical
    exact if (K ∩ (mkLevelCube m c).toSet).Nonempty then (mkLevelCube m c).weight α else 0

private noncomputable def rescaleAtLevel {n : ℕ} (α : ℝ) (m k : ℕ) (hk : k ≤ m)
    (w : LevelCube n m → ℝ≥0∞) (c : LevelCube n m) : ℝ≥0∞ :=
  let Q := (mkLevelCube m c).ancestor k hk
  let S := ∑ d ∈ descFinset m Q, w d
  if Q.weight α < S then w c * (Q.weight α / S) else w c

private noncomputable def pushDownWeight {n : ℕ} (α : ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) : ℕ → LevelCube n m → ℝ≥0∞
  | 0 => initWeight α K m
  | j + 1 =>
    if j + 1 ≤ m then
      rescaleAtLevel α m (m - (j + 1)) (Nat.sub_le m (j + 1)) (pushDownWeight α K m j)
    else
      pushDownWeight α K m j

private lemma rescaleAtLevel_le {n : ℕ} (α : ℝ) {m k : ℕ} (hk : k ≤ m)
    (w : LevelCube n m → ℝ≥0∞) (c : LevelCube n m) :
    rescaleAtLevel α m k hk w c ≤ w c := by
  dsimp only [rescaleAtLevel]
  split_ifs with hlt
  · have hdiv : ((mkLevelCube m c).ancestor k hk).weight α /
        ∑ d ∈ descFinset m ((mkLevelCube m c).ancestor k hk), w d ≤ 1 := by
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul]; exact hlt.le
    exact (mul_le_mul_right hdiv _).trans_eq (mul_one _)
  · exact le_rfl

private lemma rescaleAtLevel_sum_eq {n : ℕ} (α : ℝ) {m k : ℕ} (hk : k ≤ m)
    {w : LevelCube n m → ℝ≥0∞} (hw_fin : ∀ c, w c ≠ ⊤) (Q : UnitDyadicCube n) (hQl : Q.level = k) :
    ∑ c ∈ descFinset m Q, rescaleAtLevel α m k hk w c =
      min (∑ c ∈ descFinset m Q, w c) (Q.weight α) := by
  have hQm : Q.level ≤ m := hQl ▸ hk
  have hanc : ∀ c ∈ descFinset m Q, (mkLevelCube m c).ancestor k hk = Q := by
    intro c hc
    have heq := eq_ancestor_of_mem_descFinset hQm hc
    subst hQl; exact heq.symm
  have hcongr : ∑ c ∈ descFinset m Q, rescaleAtLevel α m k hk w c =
      ∑ c ∈ descFinset m Q,
        if Q.weight α < ∑ d ∈ descFinset m Q, w d then
          w c * (Q.weight α / ∑ d ∈ descFinset m Q, w d)
        else w c := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [rescaleAtLevel, hanc c hc]
  rw [hcongr]
  by_cases hlt : Q.weight α < ∑ d ∈ descFinset m Q, w d
  · simp only [hlt, ↓reduceIte, ← Finset.sum_mul, min_eq_right hlt.le]
    have hS_ne_zero : (∑ d ∈ descFinset m Q, w d) ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
    have hS_ne_top : (∑ d ∈ descFinset m Q, w d) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun d _ ↦ hw_fin d
    rw [mul_comm, ENNReal.div_mul_cancel hS_ne_zero hS_ne_top]
  · simp only [hlt, ↓reduceIte, min_eq_left (not_lt.mp hlt)]

private lemma pushDownWeight_ne_top {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    ∀ j c, pushDownWeight α K m j c ≠ ⊤ := by
  intro j
  induction j with
  | zero =>
    intro c; classical
    dsimp only [pushDownWeight, initWeight]
    split_ifs
    · exact UnitDyadicCube.weight_ne_top hα _
    · exact ENNReal.zero_ne_top
  | succ j ih =>
    intro c
    dsimp only [pushDownWeight]
    split_ifs
    · exact ne_top_of_le_ne_top (ih c) (rescaleAtLevel_le α _ _ c)
    · exact ih c

private lemma pushDownWeight_zero_of_disjoint {n : ℕ} (α : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    ∀ j c, ¬ (K ∩ (mkLevelCube m c).toSet).Nonempty → pushDownWeight α K m j c = 0 := by
  intro j
  induction j with
  | zero =>
    intro c hc
    classical
    simp [pushDownWeight, initWeight, hc]
  | succ j ih =>
    intro c hc
    dsimp only [pushDownWeight]
    split_ifs
    · exact le_bot_iff.mp ((rescaleAtLevel_le α _ _ c).trans_eq (ih c hc))
    · exact ih c hc

private lemma pushDownWeight_sum_le {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    ∀ j (Q : UnitDyadicCube n), m - j ≤ Q.level → Q.level ≤ m →
      ∑ c ∈ descFinset m Q, pushDownWeight α K m j c ≤ Q.weight α := by
  intro j
  induction j with
  | zero =>
    intro Q hlo hhi
    have hQm : Q.level = m := le_antisymm hhi hlo
    let c₀ : LevelCube n m := fun i ↦ Fin.cast (by rw [hQm]) (Q.coord i)
    have hsub : descFinset m Q ⊆ {c₀} := by
      intro c hc
      rw [mem_descFinset_iff] at hc
      obtain ⟨x, hx⟩ := (mkLevelCube m c).toSet_nonempty
      have heq := UnitDyadicCube.eq_of_level_eq_of_inter_nonempty hQm.symm ⟨x, hx, hc hx⟩
      rw [Finset.mem_singleton]
      funext i
      exact Fin.ext (congrArg (fun R : UnitDyadicCube n ↦ (R.coord i : ℕ)) heq)
    calc ∑ c ∈ descFinset m Q, pushDownWeight α K m 0 c
        ≤ ∑ c ∈ ({c₀} : Finset (LevelCube n m)), pushDownWeight α K m 0 c :=
          Finset.sum_le_sum_of_subset hsub
      _ = pushDownWeight α K m 0 c₀ := Finset.sum_singleton _ _
      _ ≤ Q.weight α := by
          classical
          dsimp only [pushDownWeight, initWeight]
          have hw_eq : (mkLevelCube m c₀).weight α = Q.weight α :=
            UnitDyadicCube.weight_eq_of_level_eq α hQm.symm
          split_ifs
          · exact hw_eq.le
          · exact zero_le
  | succ j ih =>
    intro Q hlo hhi
    dsimp only [pushDownWeight]
    split_ifs with hj1
    · rcases eq_or_lt_of_le hlo with hEq | hLt
      · rw [rescaleAtLevel_sum_eq α (Nat.sub_le m (j + 1)) (pushDownWeight_ne_top hα K m j)
          Q hEq.symm]
        exact min_le_right _ _
      · calc ∑ c ∈ descFinset m Q,
              rescaleAtLevel α m (m - (j + 1)) (Nat.sub_le m (j + 1)) (pushDownWeight α K m j) c
            ≤ ∑ c ∈ descFinset m Q, pushDownWeight α K m j c :=
              Finset.sum_le_sum fun c _ ↦ rescaleAtLevel_le α _ _ c
          _ ≤ Q.weight α := ih Q (by omega) hhi
    · exact ih Q (by omega) hhi

private lemma exists_saturated_ancestor {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    ∀ j, j ≤ m → ∀ (c : LevelCube n m), (K ∩ (mkLevelCube m c).toSet).Nonempty →
      ∃ k, m - j ≤ k ∧ ∃ (hkm : k ≤ m),
        ∑ d ∈ descFinset m ((mkLevelCube m c).ancestor k hkm),
          pushDownWeight α K m j d = ((mkLevelCube m c).ancestor k hkm).weight α := by
  intro j
  induction j with
  | zero =>
    intro _ c hc
    refine ⟨m, by omega, le_rfl, ?_⟩
    have hanc : (mkLevelCube m c).ancestor m le_rfl = mkLevelCube m c :=
      UnitDyadicCube.ancestor_self (mkLevelCube m c)
    have hdesc : descFinset m (mkLevelCube m c) = {c} := by
      ext d
      rw [mem_descFinset_iff, Finset.mem_singleton]
      constructor
      · intro hd
        obtain ⟨x, hx⟩ := (mkLevelCube m d).toSet_nonempty
        have heq := UnitDyadicCube.eq_of_level_eq_of_inter_nonempty (Q := mkLevelCube m d)
          (R := mkLevelCube m c) rfl ⟨x, hx, hd hx⟩
        funext i
        exact Fin.ext (congrArg (fun R : UnitDyadicCube n ↦ (R.coord i : ℕ)) heq)
      · rintro rfl; exact Subset.rfl
    rw [hanc, hdesc, Finset.sum_singleton]
    classical
    simp [pushDownWeight, initWeight, hc]
  | succ j ih =>
    intro hj1 c hc
    have hstep : pushDownWeight α K m (j + 1) =
        rescaleAtLevel α m (m - (j + 1)) (Nat.sub_le m (j + 1)) (pushDownWeight α K m j) := by
      simp [pushDownWeight, hj1]
    set Q₀ := (mkLevelCube m c).ancestor (m - (j + 1)) (Nat.sub_le m (j + 1))
    by_cases hgt : Q₀.weight α < ∑ d ∈ descFinset m Q₀, pushDownWeight α K m j d
    · refine ⟨m - (j + 1), le_rfl, Nat.sub_le m (j + 1), ?_⟩
      rw [hstep, rescaleAtLevel_sum_eq α (Nat.sub_le m (j + 1)) (pushDownWeight_ne_top hα K m j)
        Q₀ rfl, min_eq_right hgt.le]
    · obtain ⟨k, hklo, hkhi, hsat⟩ := ih (by omega) c hc
      refine ⟨k, by omega, hkhi, ?_⟩
      set Qk := (mkLevelCube m c).ancestor k hkhi
      have hsub : descFinset m Qk ⊆ descFinset m Q₀ := by
        refine descFinset_subset_of_toSet_subset ?_
        have hkl : m - (j + 1) ≤ k := by omega
        have heq : Q₀ = Qk.ancestor (m - (j + 1)) hkl := by
          obtain ⟨x, hx⟩ := (mkLevelCube m c).toSet_nonempty
          exact UnitDyadicCube.eq_of_level_eq_of_inter_nonempty rfl
            ⟨x, (mkLevelCube m c).toSet_subset_ancestor _ hx,
              Qk.toSet_subset_ancestor hkl ((mkLevelCube m c).toSet_subset_ancestor hkhi hx)⟩
        rw [heq]; exact Qk.toSet_subset_ancestor hkl
      have hcongr : ∑ d ∈ descFinset m Qk, pushDownWeight α K m (j + 1) d =
          ∑ d ∈ descFinset m Qk, pushDownWeight α K m j d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [hstep]
        have hanc_d : (mkLevelCube m d).ancestor (m - (j + 1)) (Nat.sub_le m (j + 1)) = Q₀ :=
          (eq_ancestor_of_mem_descFinset (Nat.sub_le m (j + 1)) (hsub hd)).symm
        simp only [rescaleAtLevel, hanc_d, hgt, ↓reduceIte]
      rw [hcongr]; exact hsat

private noncomputable def approxAtom {n : ℕ} (α : ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (c : LevelCube n m) : Measure (EuclideanSpace ℝ (Fin n)) :=
  by
    classical
    exact if h : (K ∩ (mkLevelCube m c).toSet).Nonempty then
      pushDownWeight α K m m c • Measure.dirac (Classical.choose h)
    else 0

private noncomputable def approxMeasure {n : ℕ} (α : ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.sum (approxAtom α K m)

private lemma approxMeasure_apply {n : ℕ} (α : ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    approxMeasure α K m s = ∑ c : LevelCube n m, approxAtom α K m c s := by
  dsimp only [approxMeasure]
  rw [Measure.sum_apply _ hs, tsum_fintype]

private lemma approxMeasure_apply_toSet {n : ℕ} (α : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) (Q : UnitDyadicCube n) (hQm : Q.level ≤ m) :
    approxMeasure α K m Q.toSet = ∑ c ∈ descFinset m Q, pushDownWeight α K m m c := by
  classical
  rw [approxMeasure_apply α K m Q.measurableSet_toSet,
    ← Finset.sum_subset (Finset.subset_univ (descFinset m Q))]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    dsimp only [approxAtom]
    split_ifs with h
    · have hmem : Classical.choose h ∈ Q.toSet :=
        (mem_descFinset_iff.mp hc) (Classical.choose_spec h).2
      simp [Measure.dirac_apply' _ Q.measurableSet_toSet, hmem]
    · simp [pushDownWeight_zero_of_disjoint α K m m c h]
  · intro c _ hcnot
    dsimp only [approxAtom]
    split_ifs with h
    · have hdisj : Disjoint (mkLevelCube m c).toSet Q.toSet := by
        rcases UnitDyadicCube.dichotomy (mkLevelCube m c) Q with hd | hsub | hsub
        · exact hd
        · exact (hcnot (mem_descFinset_iff.mpr hsub)).elim
        · have heq : Q = (mkLevelCube m c).ancestor Q.level hQm := by
            obtain ⟨x, hxQ⟩ := Q.toSet_nonempty
            exact UnitDyadicCube.eq_of_level_eq_of_inter_nonempty rfl
              ⟨x, hxQ, (mkLevelCube m c).toSet_subset_ancestor hQm (hsub hxQ)⟩
          exact (hcnot (by rw [heq]; exact mem_descFinset_ancestor hQm c)).elim
      have hnotmem : Classical.choose h ∉ Q.toSet :=
        Set.disjoint_left.mp hdisj (Classical.choose_spec h).2
      simp [Measure.dirac_apply' _ Q.measurableSet_toSet, hnotmem]
    · simp

private lemma approxMeasure_compl_eq_zero {n : ℕ} (α : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : MeasurableSet K) (m : ℕ) :
    approxMeasure α K m Kᶜ = 0 := by
  classical
  rw [approxMeasure_apply α K m hK.compl]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  dsimp only [approxAtom]
  split_ifs with h
  · simp [Measure.dirac_apply' _ hK.compl, (Classical.choose_spec h).1]
  · simp

private lemma approxMeasure_univ_eq {n : ℕ} (α : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    approxMeasure α K m univ = ∑ c : LevelCube n m, pushDownWeight α K m m c := by
  classical
  rw [approxMeasure_apply α K m MeasurableSet.univ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [approxAtom]
  split_ifs with h
  · simp
  · simp [pushDownWeight_zero_of_disjoint α K m m c h]

private lemma approxMeasure_univ_le_one {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    approxMeasure α K m univ ≤ 1 := by
  have hroot : descFinset m (UnitDyadicCube.root n) = Finset.univ := by
    ext c
    simp [mem_descFinset_iff, UnitDyadicCube.toSet_subset_halfOpenUnitCube]
  rw [approxMeasure_univ_eq α K m, ← hroot]
  calc ∑ c ∈ descFinset m (UnitDyadicCube.root n), pushDownWeight α K m m c
      ≤ (UnitDyadicCube.root n).weight α :=
        pushDownWeight_sum_le hα K m m (UnitDyadicCube.root n) (by simp) (Nat.zero_le m)
    _ = 1 := UnitDyadicCube.weight_eq_one_of_level_zero α rfl

private lemma dyadicUnitContent_le_approxMeasure_univ {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKsub : K ⊆ halfOpenUnitCube n) (m : ℕ) :
    dyadicUnitContent n α K ≤ approxMeasure α K m univ := by
  classical
  let 𝒰 : Set (UnitDyadicCube n) :=
    {Q | Q.level ≤ m ∧ approxMeasure α K m Q.toSet = Q.weight α}
  have hcov : K ⊆ ⋃ Q ∈ 𝒰, Q.toSet := by
    intro x hxK
    have hxU : x ∈ halfOpenUnitCube n := hKsub hxK
    let c : LevelCube n m := (UnitDyadicCube.ofPoint m hxU).coord
    have hxc : x ∈ (mkLevelCube m c).toSet := UnitDyadicCube.mem_ofPoint m hxU
    obtain ⟨k, _, hkm, hsat⟩ := exists_saturated_ancestor hα K m m le_rfl c ⟨x, hxK, hxc⟩
    let Q := (mkLevelCube m c).ancestor k hkm
    refine mem_iUnion₂.mpr ⟨Q, ⟨hkm, ?_⟩, (mkLevelCube m c).toSet_subset_ancestor hkm hxc⟩
    rw [approxMeasure_apply_toSet α K m Q hkm]; exact hsat
  obtain ⟨ℳ, hℳ𝒰, hℳcov, hℳdisj, _, _⟩ :=
    UnitDyadicCube.exists_pairwiseDisjoint_subcover hn α 𝒰
  refine (iInf₂_le ℳ (hcov.trans hℳcov)).trans ?_
  have hfin : ℳ.Finite := by
    have hsub : ℳ ⊆ {Q : UnitDyadicCube n | Q.level ≤ m} := fun Q hQ ↦ (hℳ𝒰 hQ).1
    refine Set.Finite.subset ?_ hsub
    have hbiU : {Q : UnitDyadicCube n | Q.level ≤ m} =
        ⋃ k ∈ Finset.range (m + 1), range (mkLevelCube (n := n) k) := by
      ext Q
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_range]
      constructor
      · intro hQ; exact ⟨Q.level, Nat.lt_succ_of_le hQ, Q.coord, by cases Q; rfl⟩
      · rintro ⟨k, hk, c, rfl⟩; exact Nat.lt_succ_iff.mp hk
    rw [hbiU]
    exact (Finset.finite_toSet _).biUnion fun _ _ ↦ finite_range _
  lift ℳ to Finset (UnitDyadicCube n) using hfin
  rw [tsum_fintype]
  have hsum_eq : ∑ Q : (ℳ : Set (UnitDyadicCube n)), Q.val.weight α =
      ∑ Q ∈ ℳ, approxMeasure α K m Q.toSet := by
    calc ∑ Q : (ℳ : Set (UnitDyadicCube n)), Q.val.weight α
        = ∑ Q ∈ ℳ, Q.weight α := Finset.sum_coe_sort ℳ (fun Q ↦ Q.weight α)
      _ = ∑ Q ∈ ℳ, approxMeasure α K m Q.toSet :=
          Finset.sum_congr rfl fun Q hQ ↦ (hℳ𝒰 hQ).2.symm
  rw [hsum_eq, ← measure_biUnion_finset hℳdisj (fun Q _ ↦ Q.measurableSet_toSet)]
  exact measure_mono (subset_univ _)

private lemma approxMeasure_ball_le {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKsub : K ⊆ halfOpenUnitCube n) (hKm : MeasurableSet K)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (m : ℕ)
    (hm : (2 : ℝ) ^ (-(m : ℤ)) ≤ r) :
    approxMeasure α K m (Metric.ball x r) ≤ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α := by
  classical
  by_cases hr1 : 1 ≤ r
  · calc approxMeasure α K m (Metric.ball x r)
        ≤ approxMeasure α K m univ := measure_mono (subset_univ _)
      _ ≤ 1 := approxMeasure_univ_le_one hα K m
      _ = 1 * (1 : ℝ≥0∞) ^ α := by simp
      _ ≤ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α :=
          mul_le_mul' (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 5))
            (ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal hr1) hα)
  push Not at hr1
  have hS : (∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) ≤ r) := ⟨m, hm⟩
  let k := Nat.find hS
  have hk_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ r := Nat.find_spec hS
  have hkm : k ≤ m := Nat.find_min' hS hm
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk0'] at hk_le; norm_num at hk_le; linarith
  have hr_lt : r < 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
    have hlt := Nat.find_min hS (Nat.sub_lt hk_pos zero_lt_one)
    push Not at hlt
    have heq : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
      have : (-((k - 1 : ℕ) : ℤ)) = -(k : ℤ) + 1 := by omega
      rw [this, zpow_add₀ (by norm_num), zpow_one, mul_comm]
    linarith
  let ℱ : Finset (LevelCube n k) :=
    Finset.univ.filter fun c ↦ (Metric.ball x r ∩ (mkLevelCube k c).toSet).Nonempty
  have hcov : K ∩ Metric.ball x r ⊆ ⋃ c ∈ ℱ, (mkLevelCube k c).toSet := by
    intro y ⟨hyK, hyB⟩
    have hyU : y ∈ halfOpenUnitCube n := hKsub hyK
    let c : LevelCube n k := (UnitDyadicCube.ofPoint k hyU).coord
    have hyc : y ∈ (mkLevelCube k c).toSet := UnitDyadicCube.mem_ofPoint k hyU
    refine mem_iUnion₂.mpr ⟨c, ?_, hyc⟩
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, hyB, hyc⟩
  have hcard : ℱ.card ≤ 5 ^ n := UnitDyadicCube.card_level_inter_ball_le x hr_lt
  have hB_eq : approxMeasure α K m (Metric.ball x r) =
      approxMeasure α K m (K ∩ Metric.ball x r) := by
    have h1 : Metric.ball x r ⊆ (K ∩ Metric.ball x r) ∪ (Kᶜ ∩ Metric.ball x r) := fun y hy ↦ by
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, hy⟩
      · exact Or.inr ⟨hyK, hy⟩
    have h0 : approxMeasure α K m (Kᶜ ∩ Metric.ball x r) = 0 :=
      measure_mono_null inter_subset_left (approxMeasure_compl_eq_zero α K hKm m)
    refine le_antisymm ?_ (measure_mono inter_subset_right)
    calc approxMeasure α K m (Metric.ball x r)
        ≤ approxMeasure α K m ((K ∩ Metric.ball x r) ∪ (Kᶜ ∩ Metric.ball x r)) := measure_mono h1
      _ ≤ approxMeasure α K m (K ∩ Metric.ball x r) +
            approxMeasure α K m (Kᶜ ∩ Metric.ball x r) := measure_union_le _ _
      _ = approxMeasure α K m (K ∩ Metric.ball x r) := by rw [h0, add_zero]
  calc approxMeasure α K m (Metric.ball x r)
      = approxMeasure α K m (K ∩ Metric.ball x r) := hB_eq
    _ ≤ approxMeasure α K m (⋃ c ∈ ℱ, (mkLevelCube k c).toSet) := measure_mono hcov
    _ ≤ ∑ c ∈ ℱ, approxMeasure α K m (mkLevelCube k c).toSet := measure_biUnion_finset_le ℱ _
    _ ≤ ∑ _c ∈ ℱ, ENNReal.ofReal r ^ α := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [approxMeasure_apply_toSet α K m _ hkm]
        exact (pushDownWeight_sum_le hα K m m _ (by omega) hkm).trans
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk_le) hα)
    _ = (ℱ.card : ℝ≥0∞) * ENNReal.ofReal r ^ α := by simp
    _ ≤ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α := mul_le_mul_left (by exact_mod_cast hcard) _

private lemma exists_frostmanMeasure_of_isCompact_subset_unitCube {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 0 ≤ α) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKsub : K ⊆ halfOpenUnitCube n) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ dyadicUnitContent n α K ≤ μ K ∧
        IsFrostmanMeasure μ α C ⊤ := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hfin_m : ∀ m : ℕ, IsFiniteMeasure (approxMeasure α K m) := fun m ↦
    ⟨(approxMeasure_univ_le_one hα K m).trans_lt ENNReal.one_lt_top⟩
  let ν : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin n)) := fun m ↦ ⟨approxMeasure α K m, hfin_m m⟩
  let S : Set (FiniteMeasure (EuclideanSpace ℝ (Fin n))) := {μ | μ.mass ≤ 1 ∧ μ Kᶜ = 0}
  have hS_compact : IsCompact S := isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hK
  have hν_mem : ∀ m : ℕ, ν m ∈ S := fun m ↦ by
    refine ⟨?_, ?_⟩
    · change (approxMeasure α K m univ).toNNReal ≤ 1
      have h1 : approxMeasure α K m univ ≤ (1 : ℝ≥0) := by
        simpa using approxMeasure_univ_le_one hα K m
      simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top h1
    · change (approxMeasure α K m Kᶜ).toNNReal = 0
      simp [approxMeasure_compl_eq_zero α K hKm m]
  obtain ⟨μ_fin, hμ_mem, hcluster⟩ := hS_compact.exists_mapClusterPt_of_frequently
    (l := atTop) (Filter.Frequently.of_forall hν_mem)
  let L : Filter ℕ := atTop ⊓ comap ν (𝓝 μ_fin)
  have hL_neBot : L.NeBot := by
    have hmap' : (map ν atTop ⊓ 𝓝 μ_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]
    intro hbot
    have h2 : map ν L = map ν atTop ⊓ 𝓝 μ_fin := by dsimp only [L]; rw [Filter.push_pull]
    exact hmap'.ne (h2 ▸ by rw [hbot, map_bot])
  have hL_tendsto : Tendsto ν L (𝓝 μ_fin) := tendsto_comap.mono_left inf_le_right
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := μ_fin
  have hμ_compl : μ Kᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null μ_fin Kᶜ).mp hμ_mem.2
  have huniv_lim : Tendsto (fun m ↦ approxMeasure α K m univ) L (𝓝 (μ univ)) := by
    have h1 : Tendsto (fun m ↦ ((ν m).mass : ℝ≥0∞)) L (𝓝 (μ_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hfun : (fun m ↦ ((ν m).mass : ℝ≥0∞)) = fun m ↦ approxMeasure α K m univ := by
      ext m; exact FiniteMeasure.ennreal_mass (μ := ν m)
    rw [hfun, FiniteMeasure.ennreal_mass] at h1; exact h1
  have hμ_mass_ge : dyadicUnitContent n α K ≤ μ K := by
    have hK_eq_univ : μ K = μ univ := by
      have h1 : μ K + μ Kᶜ = μ univ := measure_add_measure_compl hKm
      rwa [hμ_compl, add_zero] at h1
    rw [hK_eq_univ]
    exact ge_of_tendsto huniv_lim (Eventually.of_forall fun m ↦
      dyadicUnitContent_le_approxMeasure_univ hn hα hKsub m)
  have hμ_open_le : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      μ (Metric.ball x r) ≤ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α := by
    intro x r hr
    have hlimsup : L.limsup (fun m ↦ approxMeasure α K m (Metric.ball x r)ᶜ) ≤
        μ (Metric.ball x r)ᶜ :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto
        (isClosed_compl_iff.mpr Metric.isOpen_ball)
    set B : ℝ≥0∞ := (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α
    have hev_m : ∀ᶠ (m : ℕ) in L, (2 : ℝ) ^ (-(m : ℤ)) ≤ r := by
      have hpow_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
        have hinv : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m := by
          ext m; rw [zpow_neg, zpow_natCast, inv_pow]
        rw [hinv]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact (hpow_lim.eventually (ge_mem_nhds hr)).filter_mono inf_le_left
    have hev_le : ∀ᶠ (m : ℕ) in L,
        approxMeasure α K m univ ≤ B + approxMeasure α K m (Metric.ball x r)ᶜ := by
      filter_upwards [hev_m] with m hm
      rw [← measure_add_measure_compl (μ := approxMeasure α K m) Metric.isOpen_ball.measurableSet]
      exact add_le_add_left (approxMeasure_ball_le hα hKsub hKm m hm) _
    have hμ_univ_le : μ univ ≤ B + μ (Metric.ball x r)ᶜ := by
      calc μ univ = L.limsup (fun m ↦ approxMeasure α K m univ) := huniv_lim.limsup_eq.symm
        _ ≤ L.limsup (fun m ↦ B + approxMeasure α K m (Metric.ball x r)ᶜ) :=
            limsup_le_limsup hev_le
        _ = B + L.limsup (fun m ↦ approxMeasure α K m (Metric.ball x r)ᶜ) := by
            have hcont : Continuous (fun t : ℝ≥0∞ ↦ B + t) := continuous_const.add continuous_id
            have hmono : Monotone (fun t : ℝ≥0∞ ↦ B + t) := fun _ _ h ↦ add_le_add_right h B
            exact (hmono.map_limsup_of_continuousAt (F := L) _ hcont.continuousAt).symm
        _ ≤ B + μ (Metric.ball x r)ᶜ := add_le_add_right hlimsup B
    rw [← measure_add_measure_compl (μ := μ) Metric.isOpen_ball.measurableSet] at hμ_univ_le
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hμ_univ_le
  have hμ_univ_le : μ univ ≤ 1 := by
    rw [← FiniteMeasure.ennreal_mass (μ := μ_fin)]; exact_mod_cast hμ_mem.1
  let C : ℝ≥0∞ := (5 : ℝ≥0∞) ^ n * (2 : ℝ≥0∞) ^ α
  have hC_top : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofNat_ne_top)
  refine ⟨μ, C, μ_fin.prop, hμ_compl, hμ_mass_ge, ENNReal.zero_lt_top, hC_top, fun x r _ ↦ ?_⟩
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [ENNReal.rpow_zero, mul_one, C]
      exact ((measure_mono (subset_univ _)).trans hμ_univ_le).trans
        (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 5))
    · have hC_ne0 : C ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num))
        (ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top).ne'
      rw [ENNReal.top_rpow_of_pos hα_pos, ENNReal.mul_top hC_ne0]; exact le_top
  rcases eq_or_ne r 0 with rfl | hr_ne0
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [ENNReal.rpow_zero, mul_one, C]
      exact ((measure_mono (subset_univ _)).trans hμ_univ_le).trans
        (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 5))
    · simp only [ENNReal.zero_rpow_of_pos hα_pos, mul_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have htend : Tendsto (fun t : ℝ ↦ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal t ^ α) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
          simpa [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t ^ α) (𝓝[>] 0) (𝓝 0) := by
          simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hα_pos] using
            ((ENNReal.continuous_rpow_const (y := α)).tendsto 0).comp h2
        simpa using ENNReal.Tendsto.const_mul h1
          (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      obtain ⟨t, ht_lt, ht_pos⟩ :=
        ((htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).and self_mem_nhdsWithin).exists
      have hsub : Metric.closedEBall x 0 ⊆ Metric.ball x t := fun y hy ↦ by
        rw [Metric.mem_closedEBall, nonpos_iff_eq_zero, edist_eq_zero] at hy
        subst hy; exact Metric.mem_ball_self ht_pos
      exact ((measure_mono hsub).trans (hμ_open_le x t ht_pos)).trans ht_lt.le
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hr_top
    have hsub : Metric.closedEBall x r ⊆ Metric.ball x (2 * r.toReal) := fun y hy ↦ by
      rw [Metric.mem_closedEBall, edist_dist] at hy
      have hle : dist y x ≤ r.toReal := by
        simpa [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hr_top hy
      rw [Metric.mem_ball]; linarith
    calc μ (Metric.closedEBall x r)
        ≤ μ (Metric.ball x (2 * r.toReal)) := measure_mono hsub
      _ ≤ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal (2 * r.toReal) ^ α :=
          hμ_open_le x (2 * r.toReal) (mul_pos two_pos hr_pos)
      _ = (5 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) * r) ^ α := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hr_top]
      _ = ((5 : ℝ≥0∞) ^ n * (2 : ℝ≥0∞) ^ α) * r ^ α := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα, mul_assoc]

/-- **Compact Frostman's Lemma**: for any `n : ℕ`, `α : ℝ` with `0 ≤ α`,
and compact subset `K ⊆ EuclideanSpace ℝ (Fin n)` with `0 < μH[α] K`, there exists a finite
Borel measure `μ` supported on `K` (`μ Kᶜ = 0`, `0 < μ K`) that is a global `α`-Frostman measure
(`IsFrostmanMeasure μ α C ⊤` with `C ≠ ⊤`). -/
theorem exists_frostmanMeasure_of_isCompact {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hpos : 0 < μH[α] K) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < μ K ∧ IsFrostmanMeasure μ α C ⊤ := by
  by_cases hn0 : n = 0
  · subst hn0
    have hKne : K.Nonempty := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · simp at hpos
      · exact hne
    obtain ⟨x₀, hx₀⟩ := hKne
    have hKeq : K = univ := by
      ext y; simp only [mem_univ, iff_true]; rwa [Subsingleton.elim y x₀]
    have hα0 : α = 0 := by
      by_contra hne
      have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hne)
      have hnull : NullSingletonClass (μH[α] : Measure (EuclideanSpace ℝ (Fin 0))) :=
        Measure.nullSingletonClass_hausdorff _ hα_pos
      have hKsing : K = {x₀} := by ext y; simp [hKeq, Subsingleton.elim y x₀]
      rw [hKsing, measure_singleton] at hpos; exact lt_irrefl 0 hpos
    subst hα0
    refine ⟨Measure.dirac x₀, 1, inferInstance, by simp [hKeq], by simp [hKeq],
      ENNReal.zero_lt_top, ENNReal.one_ne_top, fun x r _ ↦ ?_⟩
    simp only [ENNReal.rpow_zero, mul_one]
    exact (measure_mono (subset_univ _)).trans (by simp)
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let M : ℝ := max R 0 + 1
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ M)
  let s : ℝ := (2 * M + 1)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by positivity)
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ s • (x + v)
  let Tinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ s⁻¹ • y - v
  have hT_cont : Continuous T := (continuous_id.add continuous_const).const_smul s
  have hTinv_cont : Continuous Tinv := (continuous_id.const_smul s⁻¹).sub continuous_const
  have hTinv_T : ∀ x, Tinv (T x) = x := fun x ↦ by
    simp [T, Tinv, smul_smul, inv_mul_cancel₀ hs_pos.ne']
  have hT_Tinv : ∀ y, T (Tinv y) = y := fun y ↦ by
    dsimp only [T, Tinv]; rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  let K' : Set (EuclideanSpace ℝ (Fin n)) := T '' K
  have hK'_sub : K' ⊆ halfOpenUnitCube n := by
    rintro _ ⟨x, hxK, rfl⟩ i
    have hxi : |x i| ≤ R := by
      have h1 : |x i| ≤ dist x 0 := by
        rw [dist_zero_right]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact h1.trans (Metric.mem_closedBall.mp (hR hxK))
    have hlo : -M < x i := by linarith [(abs_le.mp hxi).1, le_max_left R 0]
    have hhi : x i < M := by linarith [(abs_le.mp hxi).2, le_max_left R 0]
    have hcoord : (T x) i = s * (x i + M) := rfl
    rw [mem_Ico, hcoord]
    exact ⟨mul_nonneg hs_pos.le (by linarith),
      (inv_mul_lt_iff₀ (by positivity : 0 < 2 * M + 1)).mpr (by linarith)⟩
  have hK'_Hpos : 0 < μH[α] K' := by
    let sinv : ℝ≥0 := ⟨s⁻¹, (inv_pos.mpr hs_pos).le⟩
    have hT_anti : AntilipschitzWith sinv T := by
      refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
      have hdist : dist (T x) (T y) = s * dist x y := by
        simp only [T, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le,
          add_sub_add_right_eq_sub]
      rw [hdist]; change dist x y ≤ s⁻¹ * (s * dist x y)
      rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
    have hle := hT_anti.le_hausdorffMeasure_image hα K
    by_contra h0; push Not at h0
    have h0' : μH[α] K' = 0 := nonpos_iff_eq_zero.mp h0
    rw [h0', mul_zero, nonpos_iff_eq_zero] at hle
    exact hpos.ne' hle
  have hK'_dpos : 0 < dyadicUnitContent n α K' :=
    dyadicUnitContent_pos_of_hausdorffMeasure_pos hn hα hK'_Hpos
  obtain ⟨μ', C', _, hμ'_compl, hμ'_ge, hμ'_frost⟩ :=
    exists_frostmanMeasure_of_isCompact_subset_unitCube hn hα (hK.image hT_cont) hK'_sub
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := μ'.map Tinv
  have hpre_K : Tinv ⁻¹' K = K' := by
    ext y; simp only [mem_preimage, K', mem_image]
    exact ⟨fun hy ↦ ⟨Tinv y, hy, hT_Tinv y⟩, fun ⟨x, hx, hEq⟩ ↦ hEq ▸ (hTinv_T x).symm ▸ hx⟩
  let C : ℝ≥0∞ := C' * ENNReal.ofReal s ^ α
  have hC_top : C ≠ ⊤ := ENNReal.mul_ne_top hμ'_frost.const_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)
  refine ⟨μ, C, Measure.isFiniteMeasure_map μ' Tinv, ?_, ?_, ENNReal.zero_lt_top, hC_top,
    fun x r _ ↦ ?_⟩
  · rw [Measure.map_apply hTinv_cont.measurable hK.measurableSet.compl, preimage_compl, hpre_K]
    exact hμ'_compl
  · rw [Measure.map_apply hTinv_cont.measurable hK.measurableSet, hpre_K]
    exact hK'_dpos.trans_le hμ'_ge
  · rw [Measure.map_apply hTinv_cont.measurable Metric.isClosed_closedEBall.measurableSet]
    have hpre_ball : Tinv ⁻¹' Metric.closedEBall x r ⊆
        Metric.closedEBall (T x) (ENNReal.ofReal s * r) := fun y hy ↦ by
      rw [mem_preimage, Metric.mem_closedEBall] at hy
      rw [Metric.mem_closedEBall]
      have hed : edist y (T x) = ENNReal.ofReal s * edist (Tinv y) x := by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hs_pos.le]
        congr 1
        calc dist y (T x) = dist (T (Tinv y)) (T x) := by rw [hT_Tinv]
          _ = s * dist (Tinv y) x := by
              simp only [T, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le,
                add_sub_add_right_eq_sub]
      rw [hed]; exact mul_le_mul_right hy _
    calc μ' (Tinv ⁻¹' Metric.closedEBall x r)
        ≤ μ' (Metric.closedEBall (T x) (ENNReal.ofReal s * r)) := measure_mono hpre_ball
      _ ≤ C' * (ENNReal.ofReal s * r) ^ α := hμ'_frost.measure_closedEBall_le (T x) le_top
      _ = C * r ^ α := by rw [ENNReal.mul_rpow_of_nonneg _ _ hα, mul_assoc]

end CompactFrostman

/-! ### Analytic and Borel Frostman's Lemma on `EuclideanSpace ℝ (Fin n)` -/

section AnalyticFrostman

private lemma dyadicUnitContent_inter_iUnion_ball_le {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {ι : Type*} (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (hr : ∀ j ∈ s, 0 < r j) :
    dyadicUnitContent n α (halfOpenUnitCube n ∩ ⋃ j ∈ s, Metric.ball (x j) (r j)) ≤
      ∑ j ∈ s, (5 : ℝ≥0∞) ^ n * ENNReal.ofReal (r j) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsplit : halfOpenUnitCube n ∩ ⋃ j ∈ insert a s, Metric.ball (x j) (r j) =
        (halfOpenUnitCube n ∩ Metric.ball (x a) (r a)) ∪
          (halfOpenUnitCube n ∩ ⋃ j ∈ s, Metric.ball (x j) (r j)) := by
      ext y; simp [and_or_left]
    rw [hsplit]
    exact (dyadicUnitContent_union_le _ _).trans
      (add_le_add (dyadicUnitContent_inter_ball_le hα (x a) (hr a (Finset.mem_insert_self a s)))
        (ih fun j hj ↦ hr j (Finset.mem_insert_of_mem hj)))

private lemma exists_prefixSet_subset_open_of_compact {n : ℕ}
    {f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f)
    {bound : ℕ → ℕ} {b : ∀ k : ℕ, Fin k → ℕ}
    (hb : ∀ (k : ℕ) (i : Fin k), b k i = bound i.val)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hK : f '' {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i} ⊆ V) :
    ∃ k : ℕ, f '' {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b k i} ⊆ V := by
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by
      ext σ; simp [Cset, Pi.le_def]
    rw [hpi]
    exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  have hcyl : ∀ σ ∈ Cset, ∃ m : ℕ, ∀ τ : ℕ → ℕ, (∀ i < m, τ i = σ i) → f τ ∈ V := by
    intro σ hσ
    have hmem : σ ∈ f ⁻¹' V := hK (mem_image_of_mem f hσ)
    have hopen : IsOpen (f ⁻¹' V) := hV.preimage hf_cont
    rw [isOpen_iff_mem_nhds] at hopen
    have hnhds := hopen σ hmem
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, U, hU, hIU⟩ := hnhds
    let m : ℕ := I.sup (· + 1)
    refine ⟨m, fun τ hτ ↦ hIU ?_⟩
    intro i hi
    have him : i < m := by
      have : i + 1 ≤ I.sup (· + 1) := Finset.le_sup (f := (· + 1)) hi
      omega
    rw [hτ i him]
    exact mem_of_mem_nhds (hU i)
  choose mσ hmσ using fun σ : Cset ↦ hcyl σ.val σ.property
  let cyl : Cset → Set (ℕ → ℕ) := fun σ ↦ {τ : ℕ → ℕ | ∀ i < mσ σ, τ i = σ.val i}
  have hcyl_open : ∀ σ : Cset, IsOpen (cyl σ) := fun σ ↦ by
    have heq : cyl σ = ⋂ i ∈ Finset.range (mσ σ), (fun τ : ℕ → ℕ ↦ τ i) ⁻¹' {σ.val i} := by
      ext τ; simp [cyl]
    rw [heq]
    exact isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete {σ.val i}).preimage (continuous_apply i)
  have hC_cov : Cset ⊆ ⋃ σ : Cset, cyl σ := fun σ hσ ↦
    mem_iUnion.mpr ⟨⟨σ, hσ⟩, fun _ _ ↦ rfl⟩
  obtain ⟨Fσ, hCFσ⟩ := hC_comp.elim_finite_subcover cyl hcyl_open hC_cov
  let k : ℕ := Fσ.sup mσ
  refine ⟨k, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  let τ : ℕ → ℕ := fun i ↦ if i < k then σ i else 0
  have hτC : τ ∈ Cset := fun i ↦ by
    dsimp only [τ]
    split_ifs with hi
    · have h1 := hσ ⟨i, hi⟩
      rwa [hb k ⟨i, hi⟩] at h1
    · exact Nat.zero_le _
  obtain ⟨σ₀, hσ₀F, hτcyl⟩ := mem_iUnion₂.mp (hCFσ hτC)
  refine hmσ σ₀ σ fun i hi ↦ ?_
  have hik : i < k := lt_of_lt_of_le hi (Finset.le_sup hσ₀F)
  have h1 := hτcyl i hi
  simpa [τ, hik] using h1

private lemma exists_finset_ball_cover_of_hausdorffMeasure_eq_zero {n : ℕ} {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hHK0 : μH[α] K = 0)
    {δ : ℝ≥0∞} (hδ_pos : 0 < δ) (hδ_top : δ ≠ ⊤) :
    ∃ (J : Finset ℕ) (xb : ℕ → EuclideanSpace ℝ (Fin n)) (rb : ℕ → ℝ),
      (∀ j, 0 < rb j) ∧ K ⊆ (⋃ j ∈ J, Metric.ball (xb j) (rb j)) ∧
        ∑ j ∈ J, ENNReal.ofReal (rb j) ^ α < δ := by
  let δ2 : ℝ≥0∞ := δ / (2 : ℝ≥0∞) ^ α / 2
  have h2α_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ α :=
    ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top
  have h2α_ne_top : (2 : ℝ≥0∞) ^ α ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hα.le ENNReal.ofNat_ne_top
  have hδ2_pos : 0 < δ2 :=
    ENNReal.half_pos (ENNReal.div_pos hδ_pos.ne' h2α_ne_top).ne'
  have hH_lt : (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : K ⊆ ⋃ j, t j)
      (_ : ∀ j, Metric.ediam (t j) ≤ 1),
      ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) < δ2 := by
    have hle : (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : K ⊆ ⋃ j, t j)
        (_ : ∀ j, Metric.ediam (t j) ≤ 1),
        ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) ≤ μH[α] K := by
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n)))
        (_ : K ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ r),
        ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) (1 : ℝ≥0∞) zero_lt_one
    rw [hHK0] at hle
    exact hle.trans_lt hδ2_pos
  rw [iInf_lt_iff] at hH_lt; obtain ⟨t, hH_lt⟩ := hH_lt
  rw [iInf_lt_iff] at hH_lt; obtain ⟨ht_cov, hH_lt⟩ := hH_lt
  rw [iInf_lt_iff] at hH_lt; obtain ⟨ht_diam, ht_sum⟩ := hH_lt
  have hball_pick : ∀ j : ℕ, ∃ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r ∧ t j ⊆ Metric.ball x r ∧
      ENNReal.ofReal r ^ α ≤
        (2 : ℝ≥0∞) ^ α * (⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
          δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) := by
    intro j
    set η : ℝ≥0∞ := δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)
    have hη_pos : 0 < η := ENNReal.mul_pos hδ2_pos.ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    have hη_small : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ^ α ≤ η := by
      have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε ^ α) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
          simpa [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hα] using
          ((ENNReal.continuous_rpow_const (y := α)).tendsto 0).comp h2
      obtain ⟨ε, hε_lt, hε_pos⟩ :=
        ((htend.eventually (gt_mem_nhds hη_pos)).and self_mem_nhdsWithin).exists
      exact ⟨ε, hε_pos, hε_lt.le⟩
    obtain ⟨ε, hε_pos, hε_le⟩ := hη_small
    rcases (t j).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · refine ⟨0, ε, hε_pos, by simp [hemp], ?_⟩
      exact hε_le.trans le_add_self
    · have hdiam_fin : Metric.ediam (t j) ≠ ⊤ :=
        ((ht_diam j).trans_lt ENNReal.one_lt_top).ne
      let r : ℝ := max (Metric.ediam (t j)).toReal (ε / 2) + ε / 2
      have hr_pos : 0 < r := by positivity
      have ht_sub : t j ⊆ Metric.ball x₀ r := fun y hy ↦ by
        rw [Metric.mem_ball, dist_edist]
        have hle : (edist y x₀).toReal ≤ (Metric.ediam (t j)).toReal :=
          ENNReal.toReal_mono hdiam_fin (Metric.edist_le_ediam_of_mem hy hx₀)
        have h1 : (Metric.ediam (t j)).toReal ≤ max (Metric.ediam (t j)).toReal (ε / 2) :=
          le_max_left _ _
        have hr_def : r = max (Metric.ediam (t j)).toReal (ε / 2) + ε / 2 := rfl
        linarith
      have hofReal_r : ENNReal.ofReal r ≤ max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) +
          ENNReal.ofReal (ε / 2) := by
        have hmax : ENNReal.ofReal (max (Metric.ediam (t j)).toReal (ε / 2)) =
            max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) := by
          rw [ENNReal.ofReal_max, ENNReal.ofReal_toReal hdiam_fin]
        rw [ENNReal.ofReal_add (le_trans (by positivity) (le_max_right _ _)) (by positivity), hmax]
      have hofReal_r' :
          ENNReal.ofReal r ≤ 2 * max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) := by
        refine hofReal_r.trans ?_
        rw [two_mul]
        exact add_le_add_right (le_max_right _ _) _
      have hrpow_le : ENNReal.ofReal r ^ α ≤
          (2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α + ENNReal.ofReal ε ^ α := by
        calc ENNReal.ofReal r ^ α
            ≤ (2 * max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2))) ^ α :=
              ENNReal.rpow_le_rpow hofReal_r' hα.le
          _ = (2 : ℝ≥0∞) ^ α * max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) ^ α :=
              ENNReal.mul_rpow_of_nonneg _ _ hα.le
          _ = max ((2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α)
                ((2 : ℝ≥0∞) ^ α * ENNReal.ofReal (ε / 2) ^ α) := by
              rcases le_total (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) with h | h
              · have hpow := mul_le_mul_right (ENNReal.rpow_le_rpow h hα.le) ((2 : ℝ≥0∞) ^ α)
                rw [max_eq_right h, max_eq_right hpow]
              · have hpow := mul_le_mul_right (ENNReal.rpow_le_rpow h hα.le) ((2 : ℝ≥0∞) ^ α)
                rw [max_eq_left h, max_eq_left hpow]
          _ = max ((2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α) (ENNReal.ofReal ε ^ α) := by
              congr 1
              rw [← ENNReal.mul_rpow_of_nonneg _ _ hα.le, ← ENNReal.ofReal_ofNat,
                ← ENNReal.ofReal_mul zero_le_two]
              congr 2; ring
          _ ≤ (2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α + ENNReal.ofReal ε ^ α :=
              max_le le_self_add le_add_self
      refine ⟨x₀, r, hr_pos, ht_sub, hrpow_le.trans ?_⟩
      have hne : (t j).Nonempty := ⟨x₀, hx₀⟩
      rw [ciSup_pos hne]
      exact add_le_add_right hε_le _
  choose xb rb hrb_pos ht_sub hrb_pow using hball_pick
  obtain ⟨J, hKJ⟩ := hK_comp.elim_finite_subcover (fun j ↦ Metric.ball (xb j) (rb j))
    (fun _ ↦ Metric.isOpen_ball) (ht_cov.trans (iUnion_mono ht_sub))
  have hgeom_half : (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) = 1 := by
    have h1 : (fun j : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) =
        fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ j := funext fun j ↦ pow_succ' ..
    rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
      exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) this.symm
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)]
  have hle1 : ∑ j ∈ J, ENNReal.ofReal (rb j) ^ α ≤
      ∑' j : ℕ, ((2 : ℝ≥0∞) ^ α * (⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
        δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) :=
    (Finset.sum_le_sum fun j _ ↦ hrb_pow j).trans (sum_le_tsum J)
  have htsum_eq : ∑' j : ℕ, ((2 : ℝ≥0∞) ^ α * (⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
        δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) =
      (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) + δ2 := by
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hgeom_half, mul_one]
  refine ⟨J, xb, rb, hrb_pos, hKJ, (hle1.trans_eq htsum_eq).trans_lt ?_⟩
  have hδ2_ne_top : (2 : ℝ≥0∞) ^ α * δ2 ≠ ⊤ := by
    have h1 : δ2 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hδ_top h2α_pos.ne') two_ne_zero
    exact ENNReal.mul_ne_top h2α_ne_top h1
  have hterm1 : (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) <
      (2 : ℝ≥0∞) ^ α * δ2 := by
    simpa [mul_comm] using ENNReal.mul_lt_mul_right h2α_pos.ne' h2α_ne_top ht_sum
  have hδ2_le : δ2 ≤ (2 : ℝ≥0∞) ^ α * δ2 := by
    have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ α := by
      simpa using ENNReal.rpow_le_rpow (by norm_num : (1 : ℝ≥0∞) ≤ 2) hα.le
    simpa using mul_le_mul_left h1 δ2
  have hsum_eq2 : (2 : ℝ≥0∞) ^ α * δ2 + (2 : ℝ≥0∞) ^ α * δ2 = δ := by
    dsimp only [δ2]
    rw [← mul_add, ENNReal.add_halves, ENNReal.mul_div_cancel h2α_pos.ne' h2α_ne_top]
  calc (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) + δ2
      ≤ (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
          (2 : ℝ≥0∞) ^ α * δ2 := add_le_add_right hδ2_le _
    _ < (2 : ℝ≥0∞) ^ α * δ2 + (2 : ℝ≥0∞) ^ α * δ2 :=
        ENNReal.add_lt_add_right hδ2_ne_top hterm1
    _ = δ := hsum_eq2

/-- Compact-subset extraction for an analytic subset `E ⊆ [0, 1)^n` (`n > 0`): if
`0 < dyadicUnitContent n α E`, there exists a compact subset `K ⊆ E` with `0 < μH[α] K`. -/
private lemma exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet_subset_unitCube
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE_an : AnalyticSet E) (hE_sub : E ⊆ halfOpenUnitCube n)
    (hpos : 0 < dyadicUnitContent n α E) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ E ∧ 0 < μH[α] K := by
  have hE_ne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp at hpos
    · exact hne
  obtain ⟨β, tβ, hβ_pol, g, hg_cont, hg_range⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hE_an
  let _ : TopologicalSpace β := tβ
  have _ : PolishSpace β := hβ_pol
  have _ : Nonempty β := by
    obtain ⟨y, hy⟩ := hE_ne
    rw [← hg_range] at hy
    obtain ⟨b, _⟩ := hy
    exact ⟨b⟩
  obtain ⟨p, hp_cont, hp_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin n) := g ∘ p
  have hf_cont : Continuous f := hg_cont.comp hp_cont
  have hf_range : range f = E := by rw [range_comp, hp_surj.range_eq, image_univ, hg_range]
  obtain ⟨c, hc0, hc_lt⟩ : ∃ c : ℝ≥0∞, 0 < c ∧ c < dyadicUnitContent n α E := by
    by_cases htop : dyadicUnitContent n α E = ⊤
    · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.one_lt_top⟩
    · refine ⟨dyadicUnitContent n α E / 2,
        ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top, ?_⟩
      exact ENNReal.half_lt_self hpos.ne' htop
  let prefixSet : ∀ (k : ℕ), (Fin k → ℕ) → Set (ℕ → ℕ) :=
    fun k b ↦ {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b i}
  have hstep : ∀ (k : ℕ) (b : Fin k → ℕ),
      c < dyadicUnitContent n α (f '' prefixSet k b) →
      ∃ m : ℕ, c < dyadicUnitContent n α
        (f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}) := by
    intro k b hb
    let Am : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
      f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}
    have hmono : Monotone Am := fun m₁ m₂ hm ↦
      image_mono fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hm⟩
    have hsub_u : ∀ m, Am m ⊆ halfOpenUnitCube n := fun m _ ⟨σ, _, hfx⟩ ↦
      hfx ▸ hE_sub (hf_range ▸ mem_range_self σ)
    have hunion : (⋃ m, Am m) = f '' prefixSet k b := by
      ext y
      simp only [Am, prefixSet, mem_iUnion, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨m, σ, ⟨h1, _⟩, rfl⟩; exact ⟨σ, h1, rfl⟩
      · rintro ⟨σ, h1, rfl⟩; exact ⟨σ k, σ, ⟨h1, le_rfl⟩, rfl⟩
    have hsup : c < ⨆ m, dyadicUnitContent n α (Am m) := by
      rw [← dyadicUnitContent_iUnion_of_monotone hn hmono hsub_u, hunion]
      exact hb
    exact lt_iSup_iff.mp hsup
  let P : ℕ → Type := fun k ↦
    { b : Fin k → ℕ // c < dyadicUnitContent n α (f '' prefixSet k b) }
  have hB0 : P 0 := ⟨Fin.elim0, by
    have heq : f '' prefixSet 0 Fin.elim0 = E := by
      rw [← hf_range]
      ext y; simp [prefixSet]
    rwa [heq]⟩
  let nextB : ∀ k, P k → P (k + 1) := fun k pk ↦
    let m := Classical.choose (hstep k pk.val pk.property)
    have hm := Classical.choose_spec (hstep k pk.val pk.property)
    ⟨Fin.snoc pk.val m, by
      have heq : prefixSet (k + 1) (Fin.snoc pk.val m) =
          {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ pk.val i) ∧ σ k ≤ m} := by
        ext σ
        simp only [prefixSet, mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨fun i ↦ ?_, ?_⟩
          · simpa [Fin.snoc_castSucc] using h i.castSucc
          · simpa [Fin.snoc_last] using h (Fin.last k)
        · rintro ⟨h1, h2⟩ j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [Fin.snoc_last] using h2
          · simpa [Fin.snoc_castSucc] using h1 i
      rwa [heq]⟩
  let B : ∀ k : ℕ, P k := fun k ↦ Nat.rec hB0 nextB k
  have hB_compat : ∀ (k : ℕ) (i : Fin k), (B (k + 1)).val i.castSucc = (B k).val i := fun k i ↦ by
    simp [B, nextB, Fin.snoc_castSucc]
  have hB_le : ∀ (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) (i : Fin k₁),
      (B k₂).val ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = (B k₁).val i := by
    intro k₁ k₂ h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      have h1 := hB_compat m ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      exact h1.trans (ih i)
  let bound : ℕ → ℕ := fun i ↦ (B (i + 1)).val (Fin.last i)
  have hB_eq_bound : ∀ (k : ℕ) (i : Fin k), (B k).val i = bound i.val := fun k i ↦ by
    have h1 := hB_le (i.val + 1) k i.isLt (Fin.last i.val)
    have hi : (⟨(Fin.last i.val : ℕ), lt_of_lt_of_le (Fin.last i.val).isLt i.isLt⟩ : Fin k) = i :=
      Fin.ext rfl
    rw [hi] at h1
    exact h1
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by
      ext σ; simp [Cset, Pi.le_def]
    rw [hpi]
    exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  let K : Set (EuclideanSpace ℝ (Fin n)) := f '' Cset
  have hK_comp : IsCompact K := hC_comp.image hf_cont
  have hK_sub_E : K ⊆ E := by
    rw [← hf_range]; exact image_subset_range f Cset
  refine ⟨K, hK_comp, hK_sub_E, ?_⟩
  by_contra hK0
  push Not at hK0
  have hHK0 : μH[α] K = 0 := le_bot_iff.mp hK0
  by_cases hα0 : α = 0
  · subst hα0
    have hCne : Cset.Nonempty := ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩
    have hKne : K.Nonempty := hCne.image f
    have h1 : (1 : ℝ≥0∞) ≤ μH[0] K := Measure.one_le_hausdorffMeasure_zero_of_nonempty hKne
    rw [hHK0] at h1
    exact not_lt_of_ge h1 zero_lt_one
  have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
  have h5_ne_top : (5 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hc_lt_top : c < ⊤ :=
    lt_of_lt_of_le hc_lt ((dyadicUnitContent_le_one α hE_sub).trans_lt ENNReal.one_lt_top).le
  have hδ_pos : (0 : ℝ≥0∞) < c / (5 : ℝ≥0∞) ^ n := ENNReal.div_pos hc0.ne' h5_ne_top
  have hδ_top : c / (5 : ℝ≥0∞) ^ n ≠ ⊤ :=
    ENNReal.div_ne_top hc_lt_top.ne (pow_ne_zero n (by norm_num))
  obtain ⟨J, xb, rb, hrb_pos, hKJ, hsum_J⟩ :=
    exists_finset_ball_cover_of_hausdorffMeasure_eq_zero hα_pos hK_comp hHK0 hδ_pos hδ_top
  let V : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j ∈ J, Metric.ball (xb j) (rb j)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  obtain ⟨k, hpref_sub_V⟩ := exists_prefixSet_subset_open_of_compact hf_cont hB_eq_bound hV_open hKJ
  have hpref_sub_u : f '' prefixSet k (B k).val ⊆ halfOpenUnitCube n :=
    fun _ ⟨σ, _, hfx⟩ ↦ hfx ▸ hE_sub (hf_range ▸ mem_range_self σ)
  have hcontra : c < c := by
    calc c < dyadicUnitContent n α (f '' prefixSet k (B k).val) := (B k).property
      _ ≤ dyadicUnitContent n α (halfOpenUnitCube n ∩ V) :=
          dyadicUnitContent_mono (subset_inter hpref_sub_u hpref_sub_V)
      _ ≤ ∑ j ∈ J, (5 : ℝ≥0∞) ^ n * ENNReal.ofReal (rb j) ^ α :=
          dyadicUnitContent_inter_iUnion_ball_le hα J xb rb (fun j _ ↦ hrb_pos j)
      _ = (5 : ℝ≥0∞) ^ n * ∑ j ∈ J, ENNReal.ofReal (rb j) ^ α := (Finset.mul_sum ..).symm
      _ ≤ (5 : ℝ≥0∞) ^ n * (c / (5 : ℝ≥0∞) ^ n) := mul_le_mul_right hsum_J.le _
      _ = c := ENNReal.mul_div_cancel (pow_ne_zero n (by norm_num)) h5_ne_top
  exact lt_irrefl c hcontra

/-- **Compact-subset extraction for analytic sets** (Davies–Howroyd): every analytic set `E` in
`EuclideanSpace ℝ (Fin n)` with `0 < μH[α] E` (`0 ≤ α`) contains a compact subset `K ⊆ E` with
`0 < μH[α] K`. -/
theorem exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : AnalyticSet E) (hpos : 0 < μH[α] E) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ E ∧ 0 < μH[α] K := by
  by_cases hn0 : n = 0
  · subst hn0
    have hEne : E.Nonempty := by
      rcases E.eq_empty_or_nonempty with rfl | hne
      · simp at hpos
      · exact hne
    obtain ⟨x₀, hx₀⟩ := hEne
    have hEeq : E = {x₀} := by ext y; simp [Subsingleton.elim y x₀, hx₀]
    exact ⟨E, hEeq ▸ isCompact_singleton, Subset.rfl, hpos⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  -- Partition `EuclideanSpace ℝ (Fin n)` into countably many integer-shifted half-open unit cubes
  let shift : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun z ↦ WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  let cell : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ (fun x ↦ x + shift z) '' halfOpenUnitCube n
  have hcover : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ z : Fin n → ℤ, cell z := by
    intro x _
    let z : Fin n → ℤ := fun i ↦ ⌊x i⌋
    refine mem_iUnion.mpr ⟨z, x - shift z, fun i ↦ ?_, sub_add_cancel x (shift z)⟩
    have hcoord : (x - shift z) i = x i - (⌊x i⌋ : ℝ) := rfl
    rw [mem_Ico, hcoord]
    exact ⟨sub_nonneg.mpr (Int.floor_le (x i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩
  have hex_z : ∃ z : Fin n → ℤ, 0 < μH[α] (E ∩ cell z) := by
    by_contra hall
    push Not at hall
    have hnull : μH[α] E = 0 := by
      have hsub : E ⊆ ⋃ z : Fin n → ℤ, E ∩ cell z := fun x hx ↦ by
        obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover (mem_univ x))
        exact mem_iUnion.mpr ⟨z, hx, hz⟩
      exact measure_mono_null hsub (measure_iUnion_null fun z ↦ le_bot_iff.mp (hall z))
    exact hpos.ne' hnull
  obtain ⟨z, hz_pos⟩ := hex_z
  -- Translate `E ∩ cell z` into `[0, 1)^n` via the isometry `x ↦ x - shift z`
  let τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x - shift z
  have hτ_iso : Isometry τ := Isometry.of_dist_eq fun x y ↦ by
    simp [τ, dist_eq_norm]
  let E' : Set (EuclideanSpace ℝ (Fin n)) := τ '' (E ∩ cell z)
  have hE'_sub : E' ⊆ halfOpenUnitCube n := by
    rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩⟩, rfl⟩
    simpa [τ] using hu
  have hcell_meas : MeasurableSet (cell z) := by
    have hpre : cell z = τ ⁻¹' halfOpenUnitCube n := by
      ext x
      simp only [cell, mem_image, mem_preimage, τ]
      exact ⟨fun ⟨u, hu, hEq⟩ ↦ by simpa [← hEq] using hu,
        fun hx ↦ ⟨x - shift z, hx, sub_add_cancel x (shift z)⟩⟩
    rw [hpre]
    exact (measurableSet_halfOpenUnitCube n).preimage hτ_iso.continuous.measurable
  have hE'_an : AnalyticSet E' := by
    have hInter : AnalyticSet (E ∩ cell z) := by
      have hpair : E ∩ cell z = ⋂ b : Bool, if b then E else cell z := by
        ext x; simp [Bool.forall_bool, and_comm]
      rw [hpair]
      exact AnalyticSet.iInter fun b ↦ by cases b <;> [exact hcell_meas.analyticSet; exact hE]
    exact hInter.image_of_continuous hτ_iso.continuous
  have hE'_Hpos : 0 < μH[α] E' := by
    rwa [hτ_iso.hausdorffMeasure_image (Or.inl hα)]
  have hE'_dpos : 0 < dyadicUnitContent n α E' :=
    dyadicUnitContent_pos_of_hausdorffMeasure_pos hn hα hE'_Hpos
  obtain ⟨K', hK'_comp, hK'_sub, hK'_Hpos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet_subset_unitCube
      hn hα hE'_an hE'_sub hE'_dpos
  let τinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ y + shift z
  have hτinv_iso : Isometry τinv := Isometry.of_dist_eq fun x y ↦ by
    simp [τinv, dist_eq_norm]
  refine ⟨τinv '' K', hK'_comp.image hτinv_iso.continuous, ?_, ?_⟩
  · rintro _ ⟨y, hyK', rfl⟩
    obtain ⟨x, ⟨hxE, _⟩, rfl⟩ := hK'_sub hyK'
    simpa [τ, τinv] using hxE
  · rwa [hτinv_iso.hausdorffMeasure_image (Or.inl hα)]

/-- **Analytic Frostman's Lemma** (Davies–Howroyd): for any `n : ℕ`, `α : ℝ` with `0 ≤ α`, and
analytic set `E ⊆ EuclideanSpace ℝ (Fin n)` with `0 < μH[α] E`, there exists a finite global
`α`-Frostman Borel measure `μ` supported inside `E` (in fact on a compact subset `K ⊆ E`) with
`μ Eᶜ = 0` and `0 < μ E`. -/
theorem exists_frostmanMeasure_of_analyticSet {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : AnalyticSet E) (hpos : 0 < μH[α] E) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧ IsFrostmanMeasure μ α C ⊤ := by
  obtain ⟨K, hK_comp, hKE, hK_pos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hα hE hpos
  obtain ⟨μ, C, hfin, hKcompl, hKmass, hFrost⟩ :=
    exists_frostmanMeasure_of_isCompact hα hK_comp hK_pos
  exact ⟨μ, C, hfin, measure_mono_null (compl_subset_compl.mpr hKE) hKcompl,
    hKmass.trans_le (measure_mono hKE), hFrost⟩

/-- **Borel Frostman's Lemma**: for any `n : ℕ`, `α : ℝ` with `0 ≤ α`, and Borel measurable set
`E ⊆ EuclideanSpace ℝ (Fin n)` with `0 < μH[α] E`, there exists a finite global `α`-Frostman Borel
measure `μ` with `μ Eᶜ = 0` and `0 < μ E`. -/
theorem exists_frostmanMeasure_of_measurableSet {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) (hpos : 0 < μH[α] E) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧ IsFrostmanMeasure μ α C ⊤ :=
  exists_frostmanMeasure_of_analyticSet hα hE.analyticSet hpos

end AnalyticFrostman

/-! ### Frostman Null-Set Equivalence and Anti-Lipschitz Transport -/

section NullEquivAndTransport

/-- **Frostman null-set equivalence for analytic sets**: for `0 ≤ α`, any superset
`B : Set (EuclideanSpace ℝ (Fin n))`, and any analytic subset `E ⊆ B`, `μH[α] E = 0` if and only
if every finite global `α`-Frostman Borel measure supported on `B` assigns measure zero to `E`. -/
theorem hausdorffMeasure_eq_zero_iff_forall_frostmanMeasure_of_analyticSet {n : ℕ} {α : ℝ}
    (hα : 0 ≤ α) {B E : Set (EuclideanSpace ℝ (Fin n))} (hEB : E ⊆ B) (hE : AnalyticSet E) :
    μH[α] E = 0 ↔
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ≥0∞),
        IsFiniteMeasure μ → μ Bᶜ = 0 → IsFrostmanMeasure μ α C ⊤ → μ E = 0 := by
  constructor
  · intro hH0 μ C _ _ hFrost
    by_contra hμE
    exact hFrost.hausdorffMeasure_ne_zero hμE hH0
  · intro hall
    by_contra hHne
    obtain ⟨μ, C, hfin, hEcompl, hEpos, hFrost⟩ :=
      exists_frostmanMeasure_of_analyticSet hα hE (pos_iff_ne_zero.mpr hHne)
    have hBcompl : μ Bᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hEB) hEcompl
    exact hEpos.ne' (hall μ C hfin hBcompl hFrost)

/-- **Frostman null-set equivalence for Borel measurable sets**: for `0 ≤ α`, any superset
`B : Set (EuclideanSpace ℝ (Fin n))`, and any Borel measurable subset `E ⊆ B`, `μH[α] E = 0` if
and only if every finite global `α`-Frostman Borel measure supported on `B` assigns measure zero
to `E`. -/
theorem hausdorffMeasure_eq_zero_iff_forall_frostmanMeasure {n : ℕ} {α : ℝ}
    (hα : 0 ≤ α) {B E : Set (EuclideanSpace ℝ (Fin n))} (hEB : E ⊆ B) (hE : MeasurableSet E) :
    μH[α] E = 0 ↔
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ≥0∞),
        IsFiniteMeasure μ → μ Bᶜ = 0 → IsFrostmanMeasure μ α C ⊤ → μ E = 0 :=
  hausdorffMeasure_eq_zero_iff_forall_frostmanMeasure_of_analyticSet hα hEB hE.analyticSet

/-- **Locally anti-Lipschitz pushforward stability of global finite Frostman measures**: on
general Borel metric spaces `X, Y`, if `μ` is a finite global `(α, C, ⊤)`-Frostman measure
(`0 ≤ α`) supported on `S` (`μ Sᶜ = 0`), `f : X → Y` is measurable, and `f` satisfies a local
anti-Lipschitz bound on `S` (`∃ r₀ > 0, ∃ L : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < r₀ →
dist x y ≤ L * dist (f x) (f y)`), then the pushforward `μ.map f` is a finite global
`α`-Frostman measure on `Y` (with `(μ.map f) (f '' S)ᶜ = 0` whenever `MeasurableSet (f '' S)`). -/
theorem IsFrostmanMeasure.map_of_antilipschitzOn
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {α : ℝ} (hα : 0 ≤ α) {C : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ α C ⊤) {S : Set X} (hS : μ Sᶜ = 0)
    {f : X → Y} (hf : Measurable f)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {L : ℝ≥0}
    (hanti : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < r₀ → dist x y ≤ (L : ℝ) * dist (f x) (f y)) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ IsFrostmanMeasure (μ.map f) α C' ⊤ := by
  have hloc : IsFrostmanMeasure (μ.map f) α (C * ((2 : ℝ≥0∞) * (L : ℝ≥0∞)) ^ α)
      (ENNReal.ofReal (r₀ / 4)) := by
    have hr4_pos : 0 < r₀ / 4 := by positivity
    have h2L_ne_top : ((2 : ℝ≥0∞) * (L : ℝ≥0∞)) ^ α ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hα (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
    refine ⟨ENNReal.ofReal_pos.mpr hr4_pos, ENNReal.mul_ne_top hμ.const_ne_top h2L_ne_top,
      fun z r hr ↦ ?_⟩
    rw [Measure.map_apply hf Metric.isClosed_closedEBall.measurableSet]
    have hsplit : f ⁻¹' Metric.closedEBall z r ⊆
        (S ∩ f ⁻¹' Metric.closedEBall z r) ∪ Sᶜ := fun x hx ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hxS, hx⟩
      · exact Or.inr hxS
    have hle_inter : μ (f ⁻¹' Metric.closedEBall z r) ≤ μ (S ∩ f ⁻¹' Metric.closedEBall z r) := by
      calc μ (f ⁻¹' Metric.closedEBall z r)
          ≤ μ ((S ∩ f ⁻¹' Metric.closedEBall z r) ∪ Sᶜ) := measure_mono hsplit
        _ ≤ μ (S ∩ f ⁻¹' Metric.closedEBall z r) + μ Sᶜ := measure_union_le _ _
        _ = μ (S ∩ f ⁻¹' Metric.closedEBall z r) := by rw [hS, add_zero]
    refine hle_inter.trans ?_
    rcases (S ∩ f ⁻¹' Metric.closedEBall z r).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀S, hx₀B⟩
    · rw [hemp, measure_empty]; exact zero_le
    have hr_ne_top : r ≠ ⊤ := (hr.trans_lt ENNReal.ofReal_lt_top).ne
    have hr_toReal_le : r.toReal ≤ r₀ / 4 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
      rwa [ENNReal.toReal_ofReal hr4_pos.le] at this
    have hsub : S ∩ f ⁻¹' Metric.closedEBall z r ⊆
        Metric.closedEBall x₀ ((2 : ℝ≥0∞) * (L : ℝ≥0∞) * r) := by
      intro x ⟨hxS, hxB⟩
      rw [Metric.mem_closedEBall, edist_dist]
      have hdist_fx : dist (f x) z ≤ r.toReal := by
        rw [mem_preimage, Metric.mem_closedEBall, edist_dist] at hxB
        simpa [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hr_ne_top hxB
      have hdist_fx₀ : dist (f x₀) z ≤ r.toReal := by
        rw [mem_preimage, Metric.mem_closedEBall, edist_dist] at hx₀B
        simpa [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hr_ne_top hx₀B
      have hdist_ff : dist (f x) (f x₀) ≤ 2 * r.toReal := by
        calc dist (f x) (f x₀) ≤ dist (f x) z + dist z (f x₀) := dist_triangle _ _ _
          _ = dist (f x) z + dist (f x₀) z := by rw [dist_comm z]
          _ ≤ r.toReal + r.toReal := add_le_add hdist_fx hdist_fx₀
          _ = 2 * r.toReal := (two_mul _).symm
      have hdist_lt : dist (f x) (f x₀) < r₀ := by linarith
      have hxy : dist x x₀ ≤ (L : ℝ) * (2 * r.toReal) :=
        (hanti x hxS x₀ hx₀S hdist_lt).trans (mul_le_mul_of_nonneg_left hdist_ff L.coe_nonneg)
      calc ENNReal.ofReal (dist x x₀)
          ≤ ENNReal.ofReal (2 * (L : ℝ) * r.toReal) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = (2 : ℝ≥0∞) * (L : ℝ≥0∞) * r := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
              ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hr_ne_top]
    calc μ (S ∩ f ⁻¹' Metric.closedEBall z r)
        ≤ μ (Metric.closedEBall x₀ ((2 : ℝ≥0∞) * (L : ℝ≥0∞) * r)) := measure_mono hsub
      _ ≤ C * ((2 : ℝ≥0∞) * (L : ℝ≥0∞) * r) ^ α := hμ.measure_closedEBall_le x₀ le_top
      _ = (C * ((2 : ℝ≥0∞) * (L : ℝ≥0∞)) ^ α) * r ^ α := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα, mul_assoc]
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  exact isFrostmanMeasure_top_of_isFiniteMeasure hα hloc

end NullEquivAndTransport

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: the compact unit interval
`{x | x 0 ∈ [0, 1]}` carries a nonzero finite global `1`-Frostman measure supported on it. -/
theorem exists_frostmanMeasure_unitInterval_euclideanOne :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧
        μ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}ᶜ = 0 ∧
        0 < μ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} ∧
        IsFrostmanMeasure μ 1 C ⊤ := by
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [f, Real.sqrt_sq_eq_abs, Real.dist_eq]
  have himg : f '' Icc (0 : ℝ) 1 = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx; exact ⟨x 0, hx, by ext i; rw [Fin.eq_zero i]⟩
  have hK : IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} :=
    himg ▸ isCompact_Icc.image hf_iso.continuous
  have hpos : 0 < μH[1] {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
    rw [← himg, hf_iso.hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    simp
  exact exists_frostmanMeasure_of_isCompact zero_le_one hK hpos

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 1)`: the singleton `{0}` has
`μH[1] {0} = 0` and admits no nonzero finite global `1`-Frostman measure. -/
theorem not_exists_nonzero_frostmanMeasure_singleton_euclideanOne :
    μH[1] ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) = 0 ∧
      ¬ ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (C : ℝ≥0∞),
          IsFiniteMeasure μ ∧
          0 < μ ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) ∧
          IsFrostmanMeasure μ 1 C ⊤ := by
  have hnull : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin 1))) :=
    Measure.nullSingletonClass_hausdorff _ zero_lt_one
  have hH0 : μH[1] ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) = 0 := measure_singleton 0
  refine ⟨hH0, ?_⟩
  rintro ⟨μ, C, _, hpos, hFrost⟩
  exact hFrost.hausdorffMeasure_ne_zero hpos.ne' hH0

end Witnesses

end MeasureTheory
