module

public import PaperLib.Analysis.SequenceSpace.AchievementSet.Cantorval
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Kakeya

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Regularity, Endpoint Rigidity, and the Guthrie–Nymann–Sáenz Topological Trichotomy

This module completes the topological classification of achievement sets of convergent positive
real series (**Theorem B**, Guthrie–Nymann 1988; Nymann–Sáenz 2000) and its non-Kakeya
consequences:

1. **Interior transfer and regularity**: if `(interior (achievementSet u)).Nonempty`, then every
   shifted tail achievement set `achievementSet (fun k ↦ u (N + k))` also has nonempty interior
   (`PaperLib.Real.nonempty_interior_achievementSet_shift`), forcing
   `closure (interior (achievementSet u)) = achievementSet u`
   (`PaperLib.Real.closure_interior_achievementSet`).
2. **Endpoint and gap-abutment rigidity**: if `achievementSet u` contains `[0, δ]`,
   `[(∑' n, u n) - δ, ∑' n, u n]`, or `[d, d + δ]` / `[c - δ, c]` adjacent to a bounded open gap
   `(c, d)` of `achievementSet u` (`δ > 0`), then `IsFiniteUnionClosedIntervals (achievementSet u)`
   holds (`PaperLib.Real.isFiniteUnionClosedIntervals_of_Icc_zero_subset`,
   `PaperLib.Real.isFiniteUnionClosedIntervals_of_gap_right`,
   `PaperLib.Real.isFiniteUnionClosedIntervals_of_gap_left`).
3. **Mutual exclusivity and unconditional trichotomy**: for every subset `S : Set ℝ`, the three
   classes `IsFiniteUnionClosedIntervals S`, `Nonempty (↥S ≃ₜ cantorSet)`, and `IsMCantorval S`
   are pairwise disjoint; and for every positive summable sequence `u : ℕ → ℝ` (without any
   monotonicity assumption), `achievementSet u` belongs to one of these three classes
   (`PaperLib.Real.achievementSet_trichotomy`), with `PaperLib.Real.isMCantorval_achievementSet_iff`
   characterizing the M-Cantorval case.
4. **Non-Kakeya corollaries**: when `u` is positive, non-increasing, summable, and fails
   `SatisfiesKakeyaCondition u`, `achievementSet u` is either a Cantor set or an M-Cantorval
   (`PaperLib.Real.homeomorph_cantorSet_or_isMCantorval_of_not_satisfiesKakeyaCondition`), and is
   an M-Cantorval whenever its interior is nonempty or it contains `[a, b]` with `a < b`:
   `PaperLib.Real.isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_nonempty_interior`
   and `PaperLib.Real.isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_Icc_subset`.

## Main declarations

- `PaperLib.Real.nonempty_interior_achievementSet_shift`
- `PaperLib.Real.closure_interior_achievementSet`
- `PaperLib.Real.isFiniteUnionClosedIntervals_of_Icc_zero_subset`
- `PaperLib.Real.isFiniteUnionClosedIntervals_of_Icc_tsum_sub_subset`
- `PaperLib.Real.isFiniteUnionClosedIntervals_of_gap_right`
- `PaperLib.Real.isFiniteUnionClosedIntervals_of_gap_left`
- `PaperLib.Real.not_isFiniteUnionClosedIntervals_and_homeomorph_cantorSet`
- `PaperLib.Real.not_isFiniteUnionClosedIntervals_and_isMCantorval`
- `PaperLib.Real.not_homeomorph_cantorSet_and_isMCantorval`
- `PaperLib.Real.achievementSet_trichotomy`
- `PaperLib.Real.isMCantorval_achievementSet_iff`
- `PaperLib.Real.homeomorph_cantorSet_or_isMCantorval_of_not_satisfiesKakeyaCondition`
- `PaperLib.Real.isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_nonempty_interior`
- `PaperLib.Real.isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_Icc_subset`

## References

* Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of self-similar
  sets*, arXiv:2603.07575 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace PaperLib.Real

/-! ### Interior transfer and regularity of achievement sets -/

/-- If `achievementSet u` has nonempty interior for a summable real sequence `u`, then for every
depth `N : ℕ` the shifted achievement set `achievementSet (fun k ↦ u (N + k))` also has nonempty
interior. -/
theorem nonempty_interior_achievementSet_shift {u : ℕ → ℝ} (hu : Summable u)
    (hint : (interior (achievementSet u)).Nonempty) (N : ℕ) :
    (interior (achievementSet (fun k ↦ u (N + k)))).Nonempty := by
  by_contra hnot
  have hv_emp : interior (achievementSet (fun k ↦ u (N + k))) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hnot
  have hv_sum : Summable (fun k ↦ u (N + k)) := by
    have hs := (_root_.summable_nat_add_iff N).mpr hu
    simpa only [Nat.add_comm] using hs
  have hu_emp : interior (achievementSet u) = ∅ := by
    rw [achievementSet_eq_biUnion_shift hu N]
    have hfin : (⋃ w : Fin N → Bool,
        (fun y ↦ (∑ i : Fin N, if w i then u i else 0) + y) ''
          achievementSet (fun k ↦ u (N + k))) =
        ⋃ w ∈ (Finset.univ : Finset (Fin N → Bool)),
          (fun y ↦ (∑ i : Fin N, if w i then u i else 0) + y) ''
            achievementSet (fun k ↦ u (N + k)) := by
      simp
    rw [hfin]
    refine interior_biUnion_finset_eq_empty_of_isClosed Finset.univ
      (fun w _ ↦ (Homeomorph.addLeft _).isClosedMap _ (isClosed_achievementSet hv_sum))
      (fun w _ ↦ ?_)
    change interior (⇑(Homeomorph.addLeft (∑ i : Fin N, if w i then u i else 0)) ''
      achievementSet (fun k ↦ u (N + k))) = ∅
    rw [← Homeomorph.image_interior, hv_emp, image_empty]
  exact Set.not_nonempty_empty (hu_emp ▸ hint)

/-- **Achievement-Set Regularity Lemma**: if `u` is a summable real sequence and
`achievementSet u` has nonempty interior, then `closure (interior (achievementSet u)) =
achievementSet u`. -/
theorem closure_interior_achievementSet {u : ℕ → ℝ} (hu : Summable u)
    (hint : (interior (achievementSet u)).Nonempty) :
    closure (interior (achievementSet u)) = achievementSet u := by
  refine Subset.antisymm ((isClosed_achievementSet hu).closure_subset_iff.mpr interior_subset) ?_
  intro x hx
  obtain ⟨ε, rfl⟩ := mem_achievementSet_iff.mp hx
  rw [Metric.mem_closure_iff]
  intro r hr
  have hnorm_sum : Summable (fun n ↦ ‖u n‖) := hu.norm
  obtain ⟨m, hm⟩ := ((tendsto_seriesTail_atTop_nhds_zero hnorm_sum).eventually
    (Iio_mem_nhds (half_pos hr))).exists
  let N : ℕ := m + 1
  obtain ⟨y₀, hy₀⟩ := nonempty_interior_achievementSet_shift hu hint N
  set P : ℝ := ∑ i : Fin N, if ε i then u i else 0
  have hsub_shift : (fun y ↦ P + y) '' achievementSet (fun k ↦ u (N + k)) ⊆ achievementSet u := by
    rw [achievementSet_eq_biUnion_shift hu N]
    exact subset_iUnion
      (fun w : Fin N → Bool ↦
        (fun y ↦ (∑ i : Fin N, if w i then u i else 0) + y) ''
          achievementSet (fun k ↦ u (N + k)))
      (fun i ↦ ε i)
  have hz_int : P + y₀ ∈ interior (achievementSet u) := by
    have hmem_img : P + y₀ ∈ ⇑(Homeomorph.addLeft P) ''
        interior (achievementSet (fun k ↦ u (N + k))) :=
      ⟨y₀, hy₀, rfl⟩
    rw [Homeomorph.image_interior] at hmem_img
    exact interior_mono hsub_shift hmem_img
  have htail_eq : ∑' k, ‖u (N + k)‖ = seriesTail (fun n ↦ ‖u n‖) m := by
    rw [seriesTail_def]
  have hbound_abs {z : ℝ} (hz : z ∈ achievementSet (fun k ↦ u (N + k))) :
      |z| ≤ seriesTail (fun n ↦ ‖u n‖) m := by
    obtain ⟨δ, rfl⟩ := mem_achievementSet_iff.mp hz
    rw [achievementMap_def]
    have hs : Summable (fun k ↦ ‖u (N + k)‖) := by
      have h1 := (_root_.summable_nat_add_iff N).mpr hnorm_sum
      simpa only [Nat.add_comm] using h1
    have hs_ite : Summable (fun k ↦ ‖if δ k then u (N + k) else 0‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by split_ifs <;> simp) hs
    have hle := norm_tsum_le_tsum_norm hs_ite
    have hle2 : (∑' k, ‖if δ k then u (N + k) else 0‖) ≤ ∑' k, ‖u (N + k)‖ :=
      hs_ite.tsum_le_tsum (fun k ↦ by split_ifs <;> simp) hs
    rw [Real.norm_eq_abs] at hle
    exact (hle.trans hle2).trans htail_eq.le
  have hy₀_abs : |y₀| ≤ seriesTail (fun n ↦ ‖u n‖) m := hbound_abs (interior_subset hy₀)
  have hrem_abs :
      |achievementMap (fun k ↦ u (N + k)) (fun k ↦ ε (N + k))| ≤
        seriesTail (fun n ↦ ‖u n‖) m :=
    hbound_abs (achievementMap_mem_achievementSet _ _)
  refine ⟨P + y₀, hz_int, ?_⟩
  rw [Real.dist_eq, achievementMap_eq_sum_add_shift hu N ε]
  have hdiff : |(P + achievementMap (fun k ↦ u (N + k)) (fun k ↦ ε (N + k))) - (P + y₀)| ≤
      |achievementMap (fun k ↦ u (N + k)) (fun k ↦ ε (N + k))| + |y₀| := by
    rw [show (P + achievementMap (fun k ↦ u (N + k)) (fun k ↦ ε (N + k))) - (P + y₀) =
        achievementMap (fun k ↦ u (N + k)) (fun k ↦ ε (N + k)) - y₀ by ring]
    exact abs_sub _ _
  linarith

/-! ### Endpoint and gap-abutment interval rigidity -/

/-- If `Set.Icc 0 δ ⊆ achievementSet u` for some `δ > 0` and `u` is positive, non-increasing, and
summable, then `achievementSet u` is a finite union of bounded closed intervals. -/
theorem isFiniteUnionClosedIntervals_of_Icc_zero_subset {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    {δ : ℝ} (hδ : 0 < δ) (hsub : Set.Icc 0 δ ⊆ achievementSet u) :
    IsFiniteUnionClosedIntervals (achievementSet u) := by
  rw [isFiniteUnionClosedIntervals_achievementSet_iff hu_pos hu_anti hu_sum, eventually_atTop]
  obtain ⟨N, hN⟩ := (hu_sum.tendsto_atTop_zero.eventually (Iio_mem_nhds hδ)).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hlt
  replace hlt : seriesTail u n < u n := not_le.mp hlt
  have hun_le : u n ≤ u N := hu_anti hn
  have ht_pos : 0 < seriesTail u n := seriesTail_pos hu_pos hu_sum n
  exact Set.disjoint_left.mp (disjoint_achievementSet_Ioo (fun k ↦ (hu_pos k).le) hu_anti hu_sum n)
    (hsub (a := (seriesTail u n + u n) / 2) ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩

/-- If `Set.Icc ((∑' n, u n) - δ) (∑' n, u n) ⊆ achievementSet u` for some `δ > 0` and `u` is
positive, non-increasing, and summable, then `achievementSet u` is a finite union of bounded
closed intervals. -/
theorem isFiniteUnionClosedIntervals_of_Icc_tsum_sub_subset {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    {δ : ℝ} (hδ : 0 < δ) (hsub : Set.Icc ((∑' n, u n) - δ) (∑' n, u n) ⊆ achievementSet u) :
    IsFiniteUnionClosedIntervals (achievementSet u) := by
  refine isFiniteUnionClosedIntervals_of_Icc_zero_subset hu_pos hu_anti hu_sum hδ ?_
  intro t ⟨ht0, htδ⟩
  rw [← sub_mem_achievementSet_iff hu_sum]
  exact hsub ⟨by linarith, by linarith⟩

/-- If `(c, d)` is a bounded open gap disjoint from `achievementSet u` and
`Set.Icc d (d + δ) ⊆ achievementSet u` (`δ > 0`), then `achievementSet u` is a finite union of
bounded closed intervals. -/
theorem isFiniteUnionClosedIntervals_of_gap_right {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    {c d δ : ℝ} (hcd : c < d) (hdisj : Disjoint (Set.Ioo c d) (achievementSet u))
    (hδ : 0 < δ) (hsub : Set.Icc d (d + δ) ⊆ achievementSet u) :
    IsFiniteUnionClosedIntervals (achievementSet u) := by
  classical
  obtain ⟨m, hm⟩ := ((tendsto_seriesTail_atTop_nhds_zero hu_sum).eventually
    (Iio_mem_nhds (lt_min hδ (sub_pos.mpr hcd)))).exists
  let N : ℕ := m + 1
  let v : ℕ → ℝ := fun k ↦ u (N + k)
  have hv_pos : ∀ k, 0 < v k := fun k ↦ hu_pos (N + k)
  have hv_anti : Antitone v := fun a b hab ↦ hu_anti (Nat.add_le_add_left hab N)
  have hv_sum : Summable v := by
    have hs := (_root_.summable_nat_add_iff N).mpr hu_sum
    simpa only [v, Nat.add_comm] using hs
  have hv_tsum_eq : ∑' k, v k = seriesTail u m := by rw [seriesTail_def]
  let P (w : Fin N → Bool) : ℝ := ∑ i : Fin N, if w i then u i else 0
  have hP_dich (w : Fin N → Bool) : P w ≤ c ∨ d ≤ P w := by
    by_contra hboth
    push Not at hboth
    have hPm : P w ∈ achievementSet u := by
      rw [achievementSet_eq_biUnion_shift hu_sum N]
      exact mem_iUnion.mpr ⟨w, 0, zero_mem_achievementSet v, by simp [P]⟩
    exact Set.disjoint_left.mp hdisj ⟨hboth.1, hboth.2⟩ hPm
  have hP_lt_d_of_le_c {w : Fin N → Bool} (hw : P w ≤ c) {y : ℝ} (hy : y ∈ achievementSet v) :
      P w + y < d := by
    have hy_ub : y ≤ seriesTail u m :=
      hv_tsum_eq ▸ (achievementSet_subset_Icc (fun k ↦ (hv_pos k).le) hv_sum hy).2
    linarith [hm.trans_le (min_le_right δ (d - c))]
  let Wgt : Finset (Fin N → Bool) := Finset.univ.filter fun w ↦ d < P w
  have hex_η : ∃ η > 0, η < δ ∧ ∀ w : Fin N → Bool, d < P w → d + η < P w := by
    by_cases hW : Wgt.Nonempty
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Finset.exists_min_image Wgt P hW
      have hw₀_gt : d < P w₀ := (Finset.mem_filter.mp hw₀_mem).2
      refine ⟨min (δ / 2) ((P w₀ - d) / 2), lt_min (half_pos hδ) (by linarith),
        (min_le_left _ _).trans_lt (half_lt_self hδ), fun w hw ↦ ?_⟩
      have hw_le : P w₀ ≤ P w := hw₀_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
      linarith [min_le_right (δ / 2) ((P w₀ - d) / 2)]
    · exact ⟨δ / 2, half_pos hδ, half_lt_self hδ, fun w hw ↦
        absurd ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩ hW⟩
  obtain ⟨η, hη_pos, hη_lt_δ, hη_sep⟩ := hex_η
  have hIcc_v : Set.Icc 0 η ⊆ achievementSet v := by
    intro t ⟨ht0, htη⟩
    have hdt_mem : d + t ∈ achievementSet u := hsub ⟨by linarith, by linarith⟩
    rw [achievementSet_eq_biUnion_shift hu_sum N] at hdt_mem
    obtain ⟨w, y, hy, hy_eq⟩ := mem_iUnion.mp hdt_mem
    change P w + y = d + t at hy_eq
    have hy_nn : 0 ≤ y := (achievementSet_subset_Icc (fun k ↦ (hv_pos k).le) hv_sum hy).1
    rcases hP_dich w with hwc | hwd
    · linarith [hP_lt_d_of_le_c hwc hy]
    · rcases eq_or_lt_of_le hwd with hweq | hwgt
      · exact (by linarith [hweq] : t = y) ▸ hy
      · linarith [hη_sep w hwgt]
  have hv_fin : IsFiniteUnionClosedIntervals (achievementSet v) :=
    isFiniteUnionClosedIntervals_of_Icc_zero_subset hv_pos hv_anti hv_sum hη_pos hIcc_v
  rw [achievementSet_eq_biUnion_shift hu_sum N]
  exact IsFiniteUnionClosedIntervals.iUnion_fintype fun w ↦ hv_fin.image_add_left (P w)

/-- If `(c, d)` is a bounded open gap disjoint from `achievementSet u` and
`Set.Icc (c - δ) c ⊆ achievementSet u` (`δ > 0`), then `achievementSet u` is a finite union of
bounded closed intervals. -/
theorem isFiniteUnionClosedIntervals_of_gap_left {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    {c d δ : ℝ} (hcd : c < d) (hdisj : Disjoint (Set.Ioo c d) (achievementSet u))
    (hδ : 0 < δ) (hsub : Set.Icc (c - δ) c ⊆ achievementSet u) :
    IsFiniteUnionClosedIntervals (achievementSet u) := by
  set S : ℝ := ∑' n, u n
  have hdisj' : Disjoint (Set.Ioo (S - d) (S - c)) (achievementSet u) := by
    rw [Set.disjoint_left]
    intro x ⟨hx1, hx2⟩ hx_ach
    have hsym : S - x ∈ achievementSet u := (sub_mem_achievementSet_iff hu_sum).mpr hx_ach
    exact Set.disjoint_left.mp hdisj ⟨by linarith, by linarith⟩ hsym
  have hsub' : Set.Icc (S - c) (S - c + δ) ⊆ achievementSet u := by
    intro x ⟨hx1, hx2⟩
    rw [← sub_mem_achievementSet_iff hu_sum]
    exact hsub ⟨by linarith, by linarith⟩
  exact isFiniteUnionClosedIntervals_of_gap_right hu_pos hu_anti hu_sum
    (by linarith : S - d < S - c) hdisj' hδ hsub'

/-! ### Mutual exclusivity of the three topological classes -/

private lemma finite_connectedComponents_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite (ConnectedComponents X)] (e : X ≃ₜ Y) :
    Finite (ConnectedComponents Y) := by
  let φ : ConnectedComponents X → ConnectedComponents Y :=
    Quotient.lift (fun x ↦ ConnectedComponents.mk (e x)) fun x₁ x₂ hrel ↦ by
      rw [ConnectedComponents.coe_eq_coe']
      have hx₁_mem : x₁ ∈ connectedComponent x₂ := connectedComponent_eq_iff_mem.mp hrel
      have himg : IsPreconnected (e '' connectedComponent x₂) :=
        isPreconnected_connectedComponent.image e e.continuous.continuousOn
      exact himg.subset_connectedComponent
        (mem_image_of_mem e mem_connectedComponent) (mem_image_of_mem e hx₁_mem)
  have hsurj : Surjective φ := by
    intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨ConnectedComponents.mk (e.symm y),
      congrArg ConnectedComponents.mk (e.apply_symm_apply y)⟩
  exact Finite.of_surjective φ hsurj

private lemma totallyDisconnectedSpace_of_homeomorph' {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TotallyDisconnectedSpace Y] (e : X ≃ₜ Y) :
    TotallyDisconnectedSpace X where
  isTotallyDisconnected_univ := fun _ _ hs _ hx _ hy ↦
    e.injective (TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
      (hs.image e e.continuous.continuousOn) (mem_image_of_mem e hx) (mem_image_of_mem e hy))

private lemma infinite_connectedComponents_cantorSet :
    Infinite (ConnectedComponents cantorSet) := by
  have htd : TotallyDisconnectedSpace cantorSet :=
    totallyDisconnectedSpace_of_homeomorph' cantorSetHomeomorphNatToBool
  have hinj_nb : Injective (fun k : ℕ ↦ fun n : ℕ ↦ decide (n = k)) := by
    intro k₁ k₂ h
    have hk := congrFun h k₁
    simpa using hk.symm
  have hinf_cs : Infinite cantorSet :=
    Infinite.of_injective (fun k ↦ cantorSetHomeomorphNatToBool.symm (fun n ↦ decide (n = k)))
      (cantorSetHomeomorphNatToBool.symm.injective.comp hinj_nb)
  have hinj_mk :
      Injective (ConnectedComponents.mk : cantorSet → ConnectedComponents cantorSet) := by
    intro x y hEq
    have hmem : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp hEq
    exact htd.isTotallyDisconnected_univ _ (subset_univ _) isPreconnected_connectedComponent
      hmem mem_connectedComponent
  exact Infinite.of_injective ConnectedComponents.mk hinj_mk

/-- No subset `S : Set ℝ` can simultaneously be a finite union of bounded closed intervals and
homeomorphic to `cantorSet`. -/
theorem not_isFiniteUnionClosedIntervals_and_homeomorph_cantorSet (S : Set ℝ) :
    ¬ (IsFiniteUnionClosedIntervals S ∧ Nonempty (↥S ≃ₜ cantorSet)) := by
  rintro ⟨hfin, ⟨e⟩⟩
  have : Finite (ConnectedComponents ↥S) := hfin.finite_connectedComponents
  have : Finite (ConnectedComponents cantorSet) := finite_connectedComponents_of_homeomorph e
  have : Infinite (ConnectedComponents cantorSet) := infinite_connectedComponents_cantorSet
  exact _root_.not_finite (α := ConnectedComponents cantorSet)

/-- No subset `S : Set ℝ` can simultaneously be a finite union of bounded closed intervals and an
M-Cantorval. -/
theorem not_isFiniteUnionClosedIntervals_and_isMCantorval (S : Set ℝ) :
    ¬ (IsFiniteUnionClosedIntervals S ∧ IsMCantorval S) := by
  rintro ⟨hfin, ⟨e⟩⟩
  have : Finite (ConnectedComponents ↥S) := hfin.finite_connectedComponents
  have : Finite (ConnectedComponents ↥modelCantorval) := finite_connectedComponents_of_homeomorph e
  have : Infinite (ConnectedComponents ↥modelCantorval) :=
    infinite_connectedComponents_modelCantorval
  exact _root_.not_finite (α := ConnectedComponents ↥modelCantorval)

/-- No subset `S : Set ℝ` can simultaneously be homeomorphic to `cantorSet` and an M-Cantorval. -/
theorem not_homeomorph_cantorSet_and_isMCantorval (S : Set ℝ) :
    ¬ (Nonempty (↥S ≃ₜ cantorSet) ∧ IsMCantorval S) := by
  rintro ⟨⟨eC⟩, ⟨eM⟩⟩
  have htd_C : TotallyDisconnectedSpace cantorSet :=
    totallyDisconnectedSpace_of_homeomorph' cantorSetHomeomorphNatToBool
  have htd_M : TotallyDisconnectedSpace ↥modelCantorval :=
    totallyDisconnectedSpace_of_homeomorph' (eM.symm.trans eC)
  exact not_totallyDisconnectedSpace_modelCantorval htd_M

/-! ### Theorem B: The Guthrie–Nymann–Sáenz topological trichotomy and non-Kakeya corollaries -/

private lemma achievementSet_trichotomy_of_antitone {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u) :
    IsFiniteUnionClosedIntervals (achievementSet u) ∨
      Nonempty (↥(achievementSet u) ≃ₜ cantorSet) ∨
        IsMCantorval (achievementSet u) := by
  by_cases hfin : IsFiniteUnionClosedIntervals (achievementSet u)
  · exact Or.inl hfin
  · by_cases hint : (interior (achievementSet u)).Nonempty
    · right; right
      refine isMCantorval_of_regular_no_endpoint_intervals
        (isCompact_achievementSet hu_sum) (nonempty_achievementSet u)
        (closure_interior_achievementSet hu_sum hint) hint ?_ ?_
      · intro c d _ _ hcd hdisj δ hδ
        exact ⟨fun hsubL ↦ hfin (isFiniteUnionClosedIntervals_of_gap_left
          hu_pos hu_anti hu_sum hcd hdisj hδ hsubL),
          fun hsubR ↦ hfin (isFiniteUnionClosedIntervals_of_gap_right
            hu_pos hu_anti hu_sum hcd hdisj hδ hsubR)⟩
      · intro δ hδ
        rw [csInf_achievementSet (fun n ↦ (hu_pos n).le), zero_add,
          csSup_achievementSet (fun n ↦ (hu_pos n).le) hu_sum]
        exact ⟨fun hsub0 ↦ hfin (isFiniteUnionClosedIntervals_of_Icc_zero_subset
          hu_pos hu_anti hu_sum hδ hsub0),
          fun hsubS ↦ hfin (isFiniteUnionClosedIntervals_of_Icc_tsum_sub_subset
            hu_pos hu_anti hu_sum hδ hsubS)⟩
    · right; left
      exact nonempty_homeomorph_cantorSet_of_interior_achievementSet_eq_empty hu_pos hu_sum
        (Set.not_nonempty_iff_eq_empty.mp hint)

/-- **Guthrie–Nymann–Sáenz Topological Trichotomy (Theorem B)**: for every summable sequence
`u : ℕ → ℝ` of strictly positive real numbers, `achievementSet u` is either (1) a finite union of
bounded closed intervals, (2) homeomorphic to `cantorSet`, or (3) an M-Cantorval. -/
theorem achievementSet_trichotomy {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u) :
    IsFiniteUnionClosedIntervals (achievementSet u) ∨
      Nonempty (↥(achievementSet u) ≃ₜ cantorSet) ∨
        IsMCantorval (achievementSet u) := by
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_comp_equiv hu_pos hu_sum
  have hpos_σ : ∀ n, 0 < (u ∘ σ) n := fun n ↦ hu_pos (σ n)
  have hsum_σ : Summable (u ∘ σ) := hu_sum.comp_injective σ.injective
  rw [← achievementSet_comp_equiv σ hu_sum]
  exact achievementSet_trichotomy_of_antitone hpos_σ hσ_anti hsum_σ

/-- Criterion for M-Cantorval achievement sets: for a positive summable sequence `u`,
`achievementSet u` is an M-Cantorval if and only if it is not a finite union of bounded closed
intervals and its interior is nonempty. -/
theorem isMCantorval_achievementSet_iff {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u) :
    IsMCantorval (achievementSet u) ↔
      ¬ IsFiniteUnionClosedIntervals (achievementSet u) ∧
        (interior (achievementSet u)).Nonempty where
  mp hM := by
    refine ⟨fun hfin ↦ not_isFiniteUnionClosedIntervals_and_isMCantorval _ ⟨hfin, hM⟩, ?_⟩
    by_contra hemp
    have hC := nonempty_homeomorph_cantorSet_of_interior_achievementSet_eq_empty hu_pos hu_sum
      (Set.not_nonempty_iff_eq_empty.mp hemp)
    exact not_homeomorph_cantorSet_and_isMCantorval _ ⟨hC, hM⟩
  mpr := by
    rintro ⟨hnot_fin, hint⟩
    rcases achievementSet_trichotomy hu_pos hu_sum with hfin | hC | hM
    · exact absurd hfin hnot_fin
    · exfalso
      obtain ⟨eC⟩ := hC
      obtain ⟨x, hx⟩ := hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      have hsub : Set.Icc (x - r / 2) (x + r / 2) ⊆ achievementSet u := fun z ⟨hz1, hz2⟩ ↦
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      let g : ↥(Set.Icc (x - r / 2) (x + r / 2)) → ↥(achievementSet u) :=
        fun z ↦ ⟨z.val, hsub z.property⟩
      have : PreconnectedSpace ↥(Set.Icc (x - r / 2) (x + r / 2)) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      have hpre : IsPreconnected (Set.range g) :=
        isPreconnected_range (continuous_subtypeVal.subtype_mk _)
      have htd : TotallyDisconnectedSpace ↥(achievementSet u) :=
        totallyDisconnectedSpace_of_homeomorph'
          (eC.trans cantorSetHomeomorphNatToBool)
      have hp : g ⟨x - r / 2, le_rfl, by linarith⟩ = g ⟨x + r / 2, by linarith, le_rfl⟩ :=
        htd.isTotallyDisconnected_univ _ (subset_univ _) hpre ⟨_, rfl⟩ ⟨_, rfl⟩
      have hval : x - r / 2 = x + r / 2 := congrArg Subtype.val hp
      linarith
    · exact hM

/-- **Non-Kakeya Dichotomy**: if `u` is a positive non-increasing summable sequence failing
`SatisfiesKakeyaCondition u`, then `achievementSet u` is either homeomorphic to `cantorSet` or an
M-Cantorval. -/
theorem homeomorph_cantorSet_or_isMCantorval_of_not_satisfiesKakeyaCondition {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    (hK : ¬ SatisfiesKakeyaCondition u) :
    Nonempty (↥(achievementSet u) ≃ₜ cantorSet) ∨ IsMCantorval (achievementSet u) := by
  have hnot_fin : ¬ IsFiniteUnionClosedIntervals (achievementSet u) := by
    intro hfin
    exact hK (satisfiesKakeyaCondition_iff.mpr (Or.inl
      ((isFiniteUnionClosedIntervals_achievementSet_iff hu_pos hu_anti hu_sum).mp hfin)))
  rcases achievementSet_trichotomy hu_pos hu_sum with hfin | hC | hM
  · exact absurd hfin hnot_fin
  · exact Or.inl hC
  · exact Or.inr hM

/-- If `u` is a positive non-increasing summable sequence failing `SatisfiesKakeyaCondition u`
and `achievementSet u` has nonempty interior, then `achievementSet u` is an M-Cantorval. -/
theorem isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_nonempty_interior
    {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    (hK : ¬ SatisfiesKakeyaCondition u) (hint : (interior (achievementSet u)).Nonempty) :
    IsMCantorval (achievementSet u) := by
  refine (isMCantorval_achievementSet_iff hu_pos hu_sum).mpr ⟨?_, hint⟩
  intro hfin
  exact hK (satisfiesKakeyaCondition_iff.mpr (Or.inl
    ((isFiniteUnionClosedIntervals_achievementSet_iff hu_pos hu_anti hu_sum).mp hfin)))

/-- If `u` is a positive non-increasing summable sequence failing `SatisfiesKakeyaCondition u`
and `achievementSet u` contains a nontrivial closed interval `Set.Icc a b` (`a < b`), then
`achievementSet u` is an M-Cantorval. -/
theorem isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_Icc_subset
    {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    (hK : ¬ SatisfiesKakeyaCondition u) {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ achievementSet u) :
    IsMCantorval (achievementSet u) :=
  isMCantorval_achievementSet_of_not_satisfiesKakeyaCondition_of_nonempty_interior
    hu_pos hu_anti hu_sum hK
    ⟨(a + b) / 2, interior_maximal (Set.Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
      ⟨by linarith, by linarith⟩⟩

end PaperLib.Real
