module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Real

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Special Ordered Sets of Type 2 (SOS2) and Piecewise Surrogate Interpolation

Reusable optimization infrastructure for Beale–Tomlin Special Ordered Sets of Type 2 (SOS2) over
`D = m + 2 ≥ 2` ordered anchors `Fin (m + 2)` and `D - 1 = m + 1` consecutive segments
`Fin (m + 1)`, establishing mixed-integer polyhedral equivalence with adjacent-support simplex
weights, affine segment parameterization, topological compactness, vector-space anchor
interpolation, continuous surrogate maximization, and concrete three-anchor sharpness witnesses.

## Main declarations

- **Beale–Tomlin mixed-integer SOS2 formulation**: `Optimization.IsSOS2Pair`,
  `Optimization.isSOS2Pair_iff`, `Optimization.IsSOS2Pair.lam_nonneg`,
  `Optimization.IsSOS2Pair.z_isBinary`, `Optimization.IsSOS2Pair.sum_lam_eq_one`,
  `Optimization.IsSOS2Pair.sum_z_eq_one`, `Optimization.IsSOS2Pair.lam_le_one`,
  `Optimization.IsSOS2Pair.mem_Icc_lam`, `Optimization.existsUnique_z_eq_one_of_isSOS2Pair`,
  `Optimization.IsSOS2Pair.z_eq_single_of_z_eq_one`,
  `Optimization.IsSOS2Pair.lam_eq_zero_of_ne`,
  `Optimization.IsSOS2Pair.lam_castSucc_add_succ_eq_one`,
  `Optimization.IsSOS2Pair.existsUnique_active_segment`.
- **Adjacent-support simplex weights and segment parameterization**:
  `Optimization.IsSOS2Weights`, `Optimization.isSOS2Weights_iff`,
  `Optimization.IsSOS2Pair.isSOS2Weights`, `Optimization.isSOS2Pair_single_of_support`,
  `Optimization.exists_isSOS2Pair_iff_isSOS2Weights`, `Optimization.sos2SegmentWeight`,
  `Optimization.isSOS2Pair_sos2SegmentWeight`, `Optimization.isSOS2Pair_sos2SegmentWeight_iff`,
  `Optimization.isSOS2Weights_sos2SegmentWeight`,
  `Optimization.isSOS2Weights_sos2SegmentWeight_iff`,
  `Optimization.IsSOS2Pair.eq_sos2SegmentWeight_of_z_eq_one`,
  `Optimization.isSOS2Pair_iff_exists_sos2SegmentWeight_succ`,
  `Optimization.isSOS2Pair_iff_exists_sos2SegmentWeight`,
  `Optimization.isSOS2Weights_iff_exists_sos2SegmentWeight`,
  `Optimization.isSOS2Weights_single`, `Optimization.exists_isSOS2Pair_single`,
  `Optimization.isSOS2Pair_single_zero_iff`, `Optimization.isSOS2Pair_single_last_iff`,
  `Optimization.isSOS2Pair_single_interior`.
- **Compactness, anchor interpolation, and continuous surrogate maximization**:
  `Optimization.sos2PairSet`, `Optimization.sos2WeightSet`,
  `Optimization.fst_image_sos2PairSet`, `Optimization.nonempty_sos2PairSet`,
  `Optimization.nonempty_sos2WeightSet`, `Optimization.isCompact_sos2PairSet`,
  `Optimization.isCompact_sos2WeightSet`, `Optimization.isClosed_sos2PairSet`,
  `Optimization.isClosed_sos2WeightSet`, `Optimization.sos2Interp`,
  `Optimization.sos2Interp_single`, `Optimization.sos2Interp_sos2SegmentWeight`,
  `Optimization.map_sos2Interp`, `Optimization.sos2Interp_mem_segment_of_isSOS2Weights`,
  `Optimization.sos2Interp_mem_of_convex`, `Optimization.IsSOS2Pair.sos2Interp_mem_of_convex`,
  `Optimization.exists_isMaxOn_sos2PairSet_of_continuousOn`,
  `Optimization.exists_isMaxOn_sos2PairSet`,
  `Optimization.exists_isMaxOn_sos2WeightSet_of_continuousOn`,
  `Optimization.exists_anchor_isMaxOn_sos2PairSet_linear`.
- **Non-vacuity and sharpness witnesses**: `Optimization.isSOS2Weights_of_simplex_zero`,
  `Optimization.not_isSOS2Weights_nonadjacent_midpoint`,
  `Optimization.sos2_lp_relaxation_gap_witness`,
  `Optimization.sos2_quadratic_strict_interior_improvement_witness`.

## References

* Kayla Cummings, Vikrant Vaze, Özlem Ergun, Cynthia Barnhart, *Multimodal Transportation
  Pricing Alliance Design: Large-Scale Optimization for Rapid Gains*, arXiv:2301.03414 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Beale–Tomlin mixed-integer SOS2 polyhedral formulation -/

section BealeTomlinFormulation

/-- Beale–Tomlin mixed-integer linear SOS2 system for continuous weights `lam : Fin (m + 2) → ℝ`
over `m + 2` ordered anchors and binary segment selectors `z : Fin (m + 1) → ℝ` over `m + 1`
consecutive segments. -/
@[expose]
def IsSOS2Pair {m : ℕ} (lam : Fin (m + 2) → ℝ) (z : Fin (m + 1) → ℝ) : Prop :=
  (∀ d, 0 ≤ lam d) ∧ (∀ k, IsBinary (z k)) ∧ ∑ d, lam d = 1 ∧ ∑ k, z k = 1 ∧
    lam 0 ≤ z 0 ∧ (∀ k : Fin m, lam k.succ.castSucc ≤ z k.castSucc + z k.succ) ∧
    lam (Fin.last (m + 1)) ≤ z (Fin.last m)

lemma isSOS2Pair_def {m : ℕ} (lam : Fin (m + 2) → ℝ) (z : Fin (m + 1) → ℝ) :
    IsSOS2Pair lam z =
      ((∀ d, 0 ≤ lam d) ∧ (∀ k, IsBinary (z k)) ∧ ∑ d, lam d = 1 ∧ ∑ k, z k = 1 ∧
        lam 0 ≤ z 0 ∧ (∀ k : Fin m, lam k.succ.castSucc ≤ z k.castSucc + z k.succ) ∧
        lam (Fin.last (m + 1)) ≤ z (Fin.last m)) := rfl

lemma isSOS2Pair_iff {m : ℕ} (lam : Fin (m + 2) → ℝ) (z : Fin (m + 1) → ℝ) :
    IsSOS2Pair lam z ↔
      (∀ d, 0 ≤ lam d) ∧ (∀ k, IsBinary (z k)) ∧ ∑ d, lam d = 1 ∧ ∑ k, z k = 1 ∧
        lam 0 ≤ z 0 ∧ (∀ k : Fin m, lam k.succ.castSucc ≤ z k.castSucc + z k.succ) ∧
        lam (Fin.last (m + 1)) ≤ z (Fin.last m) := Iff.rfl

/-- Every anchor weight in a Beale–Tomlin SOS2 pair is nonnegative. -/
theorem IsSOS2Pair.lam_nonneg {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) (d : Fin (m + 2)) : 0 ≤ lam d :=
  h.1 d

/-- Every segment selector in a Beale–Tomlin SOS2 pair is binary (`0` or `1`). -/
theorem IsSOS2Pair.z_isBinary {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) (k : Fin (m + 1)) : IsBinary (z k) :=
  h.2.1 k

/-- The anchor weights in a Beale–Tomlin SOS2 pair sum to `1`. -/
theorem IsSOS2Pair.sum_lam_eq_one {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) : ∑ d, lam d = 1 :=
  h.2.2.1

/-- The binary segment selectors in a Beale–Tomlin SOS2 pair sum to `1`. -/
theorem IsSOS2Pair.sum_z_eq_one {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) : ∑ k, z k = 1 :=
  h.2.2.2.1

/-- Left-endpoint SOS2 linking inequality `lam 0 ≤ z 0`. -/
theorem IsSOS2Pair.lam_zero_le {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) : lam 0 ≤ z 0 :=
  h.2.2.2.2.1

/-- Interior SOS2 linking inequality `lam k.succ.castSucc ≤ z k.castSucc + z k.succ`. -/
theorem IsSOS2Pair.lam_succ_castSucc_le {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) (k : Fin m) : lam k.succ.castSucc ≤ z k.castSucc + z k.succ :=
  h.2.2.2.2.2.1 k

/-- Right-endpoint SOS2 linking inequality `lam (Fin.last (m + 1)) ≤ z (Fin.last m)`. -/
theorem IsSOS2Pair.lam_last_le {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) : lam (Fin.last (m + 1)) ≤ z (Fin.last m) :=
  h.2.2.2.2.2.2

/-- Every binary segment selector in a Beale–Tomlin SOS2 pair is nonnegative. -/
theorem IsSOS2Pair.z_nonneg {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) (k : Fin (m + 1)) : 0 ≤ z k :=
  (h.z_isBinary k).nonneg

/-- Every binary segment selector in a Beale–Tomlin SOS2 pair is at most `1`. -/
theorem IsSOS2Pair.z_le_one {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) (k : Fin (m + 1)) : z k ≤ 1 :=
  (h.z_isBinary k).le_one

private lemma le_one_of_nonneg_of_sum_eq_one {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hsum : ∑ i, v i = 1) (i : Fin n) : v i ≤ 1 := by
  have hle : v i ≤ ∑ j, v j :=
    Finset.single_le_sum (fun j _ ↦ hv j) (Finset.mem_univ i)
  linarith

/-- Every anchor weight in a Beale–Tomlin SOS2 pair is at most `1`. -/
theorem IsSOS2Pair.lam_le_one {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) (d : Fin (m + 2)) : lam d ≤ 1 :=
  le_one_of_nonneg_of_sum_eq_one h.lam_nonneg h.sum_lam_eq_one d

/-- Every anchor weight in a Beale–Tomlin SOS2 pair belongs to `[0, 1]`. -/
theorem IsSOS2Pair.mem_Icc_lam {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) (d : Fin (m + 2)) : lam d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.lam_nonneg d, h.lam_le_one d⟩

private lemma eq_zero_of_ne_of_binary_unit_sum {n : ℕ} {z : Fin n → ℝ}
    (hz_bin : ∀ k, IsBinary (z k)) (hz_sum : ∑ k, z k = 1)
    {k j : Fin n} (hk : z k = 1) (hj : j ≠ k) : z j = 0 := by
  have herase : ∑ i ∈ Finset.univ.erase k, z i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ z (Finset.mem_univ k)
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ (hz_bin i).nonneg)).mp herase j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- In a Beale–Tomlin SOS2 pair, if `z k = 1`, then `z j = 0` for all `j ≠ k`. -/
theorem IsSOS2Pair.z_eq_zero_of_ne {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) {k j : Fin (m + 1)} (hk : z k = 1) (hj : j ≠ k) :
    z j = 0 :=
  eq_zero_of_ne_of_binary_unit_sum h.z_isBinary h.sum_z_eq_one hk hj

/-- In a Beale–Tomlin SOS2 pair, if `z k = 1`, then `z = Pi.single k 1`. -/
theorem IsSOS2Pair.z_eq_single_of_z_eq_one {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) {k : Fin (m + 1)} (hk : z k = 1) :
    z = Pi.single k 1 := by
  ext j
  rcases eq_or_ne j k with rfl | hj
  · rw [hk, Pi.single_eq_same]
  · rw [h.z_eq_zero_of_ne hk hj, Pi.single_eq_of_ne hj]

/-- Unique active segment lemma: for any `(lam, z)` satisfying `IsSOS2Pair lam z`, there exists a
unique segment index `k : Fin (m + 1)` with `z k = 1`. -/
theorem existsUnique_z_eq_one_of_isSOS2Pair {m : ℕ} {lam : Fin (m + 2) → ℝ}
    {z : Fin (m + 1) → ℝ} (h : IsSOS2Pair lam z) :
    ∃! k : Fin (m + 1), z k = 1 := by
  have hex : ∃ k : Fin (m + 1), z k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ k, z k = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
    linarith [h.sum_z_eq_one]
  obtain ⟨k, hk_ne⟩ := hex
  have hk1 : z k = 1 := (h.z_isBinary k).eq_one_of_ne_zero hk_ne
  refine ⟨k, hk1, fun j hj1 ↦ by_contra fun hj_ne ↦ ?_⟩
  have hj0 := h.z_eq_zero_of_ne hk1 hj_ne
  linarith

/-- Support localization: in a Beale–Tomlin SOS2 pair with active segment `z k = 1`, every anchor
weight outside `{k.castSucc, k.succ}` vanishes. -/
theorem IsSOS2Pair.lam_eq_zero_of_ne {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) {k : Fin (m + 1)} (hk : z k = 1)
    {d : Fin (m + 2)} (hd1 : d ≠ k.castSucc) (hd2 : d ≠ k.succ) :
    lam d = 0 := by
  have hnonneg : 0 ≤ lam d := h.lam_nonneg d
  have hnonpos : lam d ≤ 0 := by
    induction d using Fin.cases with
    | zero =>
      have hk0 : (0 : Fin (m + 1)) ≠ k := fun h0 ↦ hd1 (by simp [← h0])
      linarith [h.lam_zero_le, h.z_eq_zero_of_ne hk hk0]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last] at hd2 ⊢
        have hklast : Fin.last m ≠ k := fun hlast ↦ hd2 (by rw [← hlast, Fin.succ_last])
        linarith [h.lam_last_le, h.z_eq_zero_of_ne hk hklast]
      | cast i =>
        rw [← Fin.castSucc_succ] at hd1 hd2 ⊢
        have hi1 : i.castSucc ≠ k := fun hic ↦ hd2 (by rw [← hic, Fin.castSucc_succ])
        have hi2 : i.succ ≠ k := fun his ↦ hd1 (by rw [← his])
        linarith [h.lam_succ_castSucc_le i, h.z_eq_zero_of_ne hk hi1, h.z_eq_zero_of_ne hk hi2]
  linarith

private lemma sum_eq_add_of_support_adjacent {m : ℕ} {lam : Fin (m + 2) → ℝ} (k : Fin (m + 1))
    (hsupp : ∀ d : Fin (m + 2), d ≠ k.castSucc → d ≠ k.succ → lam d = 0) :
    ∑ d, lam d = lam k.castSucc + lam k.succ := by
  have hsub : ∑ d, lam d = ∑ d ∈ ({k.castSucc, k.succ} : Finset (Fin (m + 2))), lam d := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact hsupp d hd.1 hd.2
  rw [hsub, Finset.sum_pair k.castSucc_lt_succ.ne]

/-- Active-segment weight conservation: in a Beale–Tomlin SOS2 pair with `z k = 1`, the two
endpoint weights on segment `k` satisfy `lam k.castSucc + lam k.succ = 1`. -/
theorem IsSOS2Pair.lam_castSucc_add_succ_eq_one {m : ℕ} {lam : Fin (m + 2) → ℝ}
    {z : Fin (m + 1) → ℝ} (h : IsSOS2Pair lam z) {k : Fin (m + 1)} (hk : z k = 1) :
    lam k.castSucc + lam k.succ = 1 := by
  rw [← sum_eq_add_of_support_adjacent k (fun d hd1 hd2 ↦ h.lam_eq_zero_of_ne hk hd1 hd2),
    h.sum_lam_eq_one]

/-- Complete active-segment characterization of a Beale–Tomlin SOS2 pair: there is a unique
segment `k : Fin (m + 1)` with `z k = 1`, and for this `k` one has `z = Pi.single k 1`,
`lam d = 0` for all `d ∉ {k.castSucc, k.succ}`, and `lam k.castSucc + lam k.succ = 1`. -/
theorem IsSOS2Pair.existsUnique_active_segment {m : ℕ} {lam : Fin (m + 2) → ℝ}
    {z : Fin (m + 1) → ℝ} (h : IsSOS2Pair lam z) :
    ∃! k : Fin (m + 1), z k = 1 ∧ z = Pi.single k 1 ∧
      (∀ d : Fin (m + 2), d ≠ k.castSucc → d ≠ k.succ → lam d = 0) ∧
      lam k.castSucc + lam k.succ = 1 := by
  obtain ⟨k, hk1, hk_uniq⟩ := existsUnique_z_eq_one_of_isSOS2Pair h
  exact ⟨k, ⟨hk1, h.z_eq_single_of_z_eq_one hk1,
    fun d hd1 hd2 ↦ h.lam_eq_zero_of_ne hk1 hd1 hd2, h.lam_castSucc_add_succ_eq_one hk1⟩,
    fun j hj ↦ hk_uniq j hj.1⟩

end BealeTomlinFormulation

/-! ### Adjacent-support simplex weights and Beale–Tomlin equivalence -/

section WeightsAndEquivalence

/-- Intrinsic SOS2 weight condition on `lam : Fin (m + 2) → ℝ`: simplex nonnegativity and unit sum
together with support contained in an adjacent pair `{k.castSucc, k.succ}` for some segment
`k : Fin (m + 1)`. -/
@[expose]
def IsSOS2Weights {m : ℕ} (lam : Fin (m + 2) → ℝ) : Prop :=
  (∀ d, 0 ≤ lam d) ∧ ∑ d, lam d = 1 ∧
    ∃ k : Fin (m + 1), ∀ d : Fin (m + 2), d ≠ k.castSucc → d ≠ k.succ → lam d = 0

lemma isSOS2Weights_def {m : ℕ} (lam : Fin (m + 2) → ℝ) :
    IsSOS2Weights lam =
      ((∀ d, 0 ≤ lam d) ∧ ∑ d, lam d = 1 ∧
        ∃ k : Fin (m + 1), ∀ d : Fin (m + 2), d ≠ k.castSucc → d ≠ k.succ → lam d = 0) := rfl

lemma isSOS2Weights_iff {m : ℕ} (lam : Fin (m + 2) → ℝ) :
    IsSOS2Weights lam ↔
      (∀ d, 0 ≤ lam d) ∧ ∑ d, lam d = 1 ∧
        ∃ k : Fin (m + 1), ∀ d : Fin (m + 2), d ≠ k.castSucc → d ≠ k.succ → lam d = 0 := Iff.rfl

/-- Every coordinate of an SOS2 weight vector is nonnegative. -/
theorem IsSOS2Weights.lam_nonneg {m : ℕ} {lam : Fin (m + 2) → ℝ}
    (h : IsSOS2Weights lam) (d : Fin (m + 2)) : 0 ≤ lam d :=
  h.1 d

/-- Every SOS2 weight vector sums to `1`. -/
theorem IsSOS2Weights.sum_lam_eq_one {m : ℕ} {lam : Fin (m + 2) → ℝ}
    (h : IsSOS2Weights lam) : ∑ d, lam d = 1 :=
  h.2.1

/-- Every coordinate of an SOS2 weight vector is at most `1`. -/
theorem IsSOS2Weights.lam_le_one {m : ℕ} {lam : Fin (m + 2) → ℝ}
    (h : IsSOS2Weights lam) (d : Fin (m + 2)) : lam d ≤ 1 :=
  le_one_of_nonneg_of_sum_eq_one h.lam_nonneg h.sum_lam_eq_one d

/-- Every coordinate of an SOS2 weight vector belongs to `[0, 1]`. -/
theorem IsSOS2Weights.mem_Icc_lam {m : ℕ} {lam : Fin (m + 2) → ℝ}
    (h : IsSOS2Weights lam) (d : Fin (m + 2)) : lam d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.lam_nonneg d, h.lam_le_one d⟩

/-- Projecting out the binary selector `z` from a Beale–Tomlin SOS2 pair yields `IsSOS2Weights`. -/
theorem IsSOS2Pair.isSOS2Weights {m : ℕ} {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ}
    (h : IsSOS2Pair lam z) : IsSOS2Weights lam := by
  obtain ⟨k, hk1, _⟩ := existsUnique_z_eq_one_of_isSOS2Pair h
  exact ⟨h.lam_nonneg, h.sum_lam_eq_one, k, fun d hd1 hd2 ↦ h.lam_eq_zero_of_ne hk1 hd1 hd2⟩

private lemma isBinary_pi_single {n : ℕ} (k : Fin n) (j : Fin n) :
    IsBinary ((Pi.single k 1 : Fin n → ℝ) j) := by
  rcases eq_or_ne j k with rfl | hj
  · rw [Pi.single_eq_same]; exact isBinary_one
  · rw [Pi.single_eq_of_ne hj]; exact isBinary_zero

private lemma sum_pi_single_one {n : ℕ} (k : Fin n) :
    ∑ j : Fin n, (Pi.single k 1 : Fin n → ℝ) j = 1 := by
  rw [Fintype.sum_eq_single k (fun j hj ↦ Pi.single_eq_of_ne hj 1), Pi.single_eq_same]

/-- Single-segment lifting: any simplex weight vector `lam` supported in `{k.castSucc, k.succ}`
forms a Beale–Tomlin SOS2 pair together with the unit binary selector `Pi.single k 1`. -/
theorem isSOS2Pair_single_of_support {m : ℕ} {lam : Fin (m + 2) → ℝ}
    (h_nonneg : ∀ d, 0 ≤ lam d) (h_sum : ∑ d, lam d = 1) {k : Fin (m + 1)}
    (h_supp : ∀ d : Fin (m + 2), d ≠ k.castSucc → d ≠ k.succ → lam d = 0) :
    IsSOS2Pair lam (Pi.single k 1) := by
  have hle1 : ∀ d, lam d ≤ 1 := le_one_of_nonneg_of_sum_eq_one h_nonneg h_sum
  refine ⟨h_nonneg, isBinary_pi_single k, h_sum, sum_pi_single_one k, ?_, ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · rw [Pi.single_eq_same]; exact hle1 0
    · have h0c : (0 : Fin (m + 2)) ≠ k.castSucc := fun h ↦ hk0 (Fin.ext (by simpa using h.symm))
      rw [h_supp 0 h0c (Fin.succ_ne_zero k).symm, Pi.single_eq_of_ne hk0.symm]
  · intro i
    have hz1 : 0 ≤ (Pi.single k 1 : Fin (m + 1) → ℝ) i.castSucc :=
      (isBinary_pi_single k i.castSucc).nonneg
    have hz2 : 0 ≤ (Pi.single k 1 : Fin (m + 1) → ℝ) i.succ :=
      (isBinary_pi_single k i.succ).nonneg
    rcases eq_or_ne i.castSucc k with hic | hic
    · rw [hic, Pi.single_eq_same]; linarith [hle1 i.succ.castSucc]
    · rcases eq_or_ne i.succ k with his | his
      · rw [his, Pi.single_eq_same]; linarith [hle1 k.castSucc]
      · have hd1 : i.succ.castSucc ≠ k.castSucc :=
          fun h ↦ his (Fin.castSucc_inj.mp h)
        have hd2 : i.succ.castSucc ≠ k.succ := by
          rw [Fin.castSucc_succ]
          exact fun h ↦ hic (Fin.succ_inj.mp h)
        rw [h_supp i.succ.castSucc hd1 hd2]
        linarith
  · rcases eq_or_ne k (Fin.last m) with rfl | hklast
    · rw [Pi.single_eq_same]; exact hle1 (Fin.last (m + 1))
    · have hlast_c : Fin.last (m + 1) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
      have hlast_s : Fin.last (m + 1) ≠ k.succ := by
        rw [← Fin.succ_last]
        exact fun h ↦ hklast (Fin.succ_inj.mp h.symm)
      rw [h_supp (Fin.last (m + 1)) hlast_c hlast_s, Pi.single_eq_of_ne hklast.symm]

/-- Beale–Tomlin Equivalence Theorem: a weight vector `lam : Fin (m + 2) → ℝ` admits a binary
segment selector `z : Fin (m + 1) → ℝ` satisfying `IsSOS2Pair lam z` if and only if `lam`
satisfies `IsSOS2Weights lam`. -/
theorem exists_isSOS2Pair_iff_isSOS2Weights {m : ℕ} {lam : Fin (m + 2) → ℝ} :
    (∃ z : Fin (m + 1) → ℝ, IsSOS2Pair lam z) ↔ IsSOS2Weights lam := by
  refine ⟨fun ⟨_, hz⟩ ↦ hz.isSOS2Weights, fun ⟨h_nonneg, h_sum, k, h_supp⟩ ↦
    ⟨Pi.single k 1, isSOS2Pair_single_of_support h_nonneg h_sum h_supp⟩⟩

/-- Affine parameterization `(1 - t) • e_{k} + t • e_{k+1}` of anchor weights along the `k`-th
adjacent segment `[k.castSucc, k.succ]`. -/
@[expose]
def sos2SegmentWeight {m : ℕ} (k : Fin (m + 1)) (t : ℝ) : Fin (m + 2) → ℝ :=
  (1 - t) • Pi.single k.castSucc 1 + t • Pi.single k.succ 1

lemma sos2SegmentWeight_def {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    sos2SegmentWeight k t = (1 - t) • Pi.single k.castSucc 1 + t • Pi.single k.succ 1 := rfl

lemma sos2SegmentWeight_apply {m : ℕ} (k : Fin (m + 1)) (t : ℝ) (d : Fin (m + 2)) :
    sos2SegmentWeight k t d =
      (1 - t) * (Pi.single k.castSucc 1 : Fin (m + 2) → ℝ) d +
        t * (Pi.single k.succ 1 : Fin (m + 2) → ℝ) d := rfl

@[simp, grind =]
lemma sos2SegmentWeight_castSucc {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    sos2SegmentWeight k t k.castSucc = 1 - t := by
  rw [sos2SegmentWeight_apply, Pi.single_eq_same, Pi.single_eq_of_ne k.castSucc_lt_succ.ne]
  ring

@[simp, grind =]
lemma sos2SegmentWeight_succ {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    sos2SegmentWeight k t k.succ = t := by
  rw [sos2SegmentWeight_apply, Pi.single_eq_of_ne k.castSucc_lt_succ.ne', Pi.single_eq_same]
  ring

lemma sos2SegmentWeight_of_ne {m : ℕ} {k : Fin (m + 1)} (t : ℝ) {d : Fin (m + 2)}
    (hd1 : d ≠ k.castSucc) (hd2 : d ≠ k.succ) :
    sos2SegmentWeight k t d = 0 := by
  rw [sos2SegmentWeight_apply, Pi.single_eq_of_ne hd1, Pi.single_eq_of_ne hd2]
  ring

lemma sos2SegmentWeight_zero {m : ℕ} (k : Fin (m + 1)) :
    sos2SegmentWeight k 0 = Pi.single k.castSucc 1 := by
  ext d
  simp [sos2SegmentWeight_apply]

lemma sos2SegmentWeight_one {m : ℕ} (k : Fin (m + 1)) :
    sos2SegmentWeight k 1 = Pi.single k.succ 1 := by
  ext d
  simp [sos2SegmentWeight_apply]

@[simp, grind =]
lemma sum_sos2SegmentWeight {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    ∑ d, sos2SegmentWeight k t d = 1 := by
  rw [sum_eq_add_of_support_adjacent k (fun _ hd1 hd2 ↦ sos2SegmentWeight_of_ne t hd1 hd2),
    sos2SegmentWeight_castSucc, sos2SegmentWeight_succ]
  ring

private lemma nonneg_sos2SegmentWeight_iff {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    (∀ d, 0 ≤ sos2SegmentWeight k t d) ↔ t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ht0, ht1⟩ d ↦ ?_⟩
  · simpa [sos2SegmentWeight_succ] using h k.succ
  · have hc := h k.castSucc
    rw [sos2SegmentWeight_castSucc] at hc
    linarith
  · rcases eq_or_ne d k.castSucc with rfl | hd1
    · rw [sos2SegmentWeight_castSucc]; linarith
    · rcases eq_or_ne d k.succ with rfl | hd2
      · rw [sos2SegmentWeight_succ]; exact ht0
      · rw [sos2SegmentWeight_of_ne t hd1 hd2]

/-- For every `t ∈ [0, 1]`, `(sos2SegmentWeight k t, Pi.single k 1)` is a Beale–Tomlin SOS2
pair. -/
theorem isSOS2Pair_sos2SegmentWeight {m : ℕ} (k : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsSOS2Pair (sos2SegmentWeight k t) (Pi.single k 1) :=
  isSOS2Pair_single_of_support ((nonneg_sos2SegmentWeight_iff k t).mpr ht)
    (sum_sos2SegmentWeight k t) fun _ hd1 hd2 ↦ sos2SegmentWeight_of_ne t hd1 hd2

/-- Exactness of the segment parameterization: `(sos2SegmentWeight k t, Pi.single k 1)` satisfies
`IsSOS2Pair` if and only if `t ∈ [0, 1]`. -/
theorem isSOS2Pair_sos2SegmentWeight_iff {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    IsSOS2Pair (sos2SegmentWeight k t) (Pi.single k 1) ↔ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fun h ↦ (nonneg_sos2SegmentWeight_iff k t).mp h.lam_nonneg,
    isSOS2Pair_sos2SegmentWeight k⟩

/-- For every `t ∈ [0, 1]`, `sos2SegmentWeight k t` satisfies `IsSOS2Weights`. -/
theorem isSOS2Weights_sos2SegmentWeight {m : ℕ} (k : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsSOS2Weights (sos2SegmentWeight k t) :=
  (isSOS2Pair_sos2SegmentWeight k ht).isSOS2Weights

/-- `sos2SegmentWeight k t` satisfies `IsSOS2Weights` if and only if `t ∈ [0, 1]`. -/
theorem isSOS2Weights_sos2SegmentWeight_iff {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    IsSOS2Weights (sos2SegmentWeight k t) ↔ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fun h ↦ (nonneg_sos2SegmentWeight_iff k t).mp h.lam_nonneg,
    isSOS2Weights_sos2SegmentWeight k⟩

/-- If `(lam, z)` is a Beale–Tomlin SOS2 pair with active segment `z k = 1`, then
`lam = sos2SegmentWeight k (lam k.succ)`, `z = Pi.single k 1`, and `lam k.succ ∈ [0, 1]`. -/
theorem IsSOS2Pair.eq_sos2SegmentWeight_of_z_eq_one {m : ℕ} {lam : Fin (m + 2) → ℝ}
    {z : Fin (m + 1) → ℝ} (h : IsSOS2Pair lam z) {k : Fin (m + 1)} (hk : z k = 1) :
    lam = sos2SegmentWeight k (lam k.succ) ∧ z = Pi.single k 1 ∧
      lam k.succ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, h.z_eq_single_of_z_eq_one hk, h.mem_Icc_lam k.succ⟩
  have hsum := h.lam_castSucc_add_succ_eq_one hk
  ext d
  rcases eq_or_ne d k.castSucc with rfl | hd1
  · rw [sos2SegmentWeight_castSucc]; linarith
  · rcases eq_or_ne d k.succ with rfl | hd2
    · rw [sos2SegmentWeight_succ]
    · rw [h.lam_eq_zero_of_ne hk hd1 hd2, sos2SegmentWeight_of_ne _ hd1 hd2]

/-- Canonical segment parameterization of `IsSOS2Pair` in terms of `lam k.succ ∈ [0, 1]`. -/
theorem isSOS2Pair_iff_exists_sos2SegmentWeight_succ {m : ℕ} {lam : Fin (m + 2) → ℝ}
    {z : Fin (m + 1) → ℝ} :
    IsSOS2Pair lam z ↔
      ∃ k : Fin (m + 1), lam k.succ ∈ Set.Icc (0 : ℝ) 1 ∧
        lam = sos2SegmentWeight k (lam k.succ) ∧ z = Pi.single k 1 := by
  constructor
  · intro h
    obtain ⟨k, hk1, _⟩ := existsUnique_z_eq_one_of_isSOS2Pair h
    obtain ⟨hlam, hz, hmem⟩ := h.eq_sos2SegmentWeight_of_z_eq_one hk1
    exact ⟨k, hmem, hlam, hz⟩
  · rintro ⟨k, hmem, hlam, rfl⟩
    rw [hlam]
    exact isSOS2Pair_sos2SegmentWeight k hmem

/-- Parametric characterization of `IsSOS2Pair`: `(lam, z)` is a Beale–Tomlin SOS2 pair if and only
if `(lam, z) = (sos2SegmentWeight k t, Pi.single k 1)` for some `k : Fin (m + 1)` and
`t ∈ [0, 1]`. -/
theorem isSOS2Pair_iff_exists_sos2SegmentWeight {m : ℕ} {lam : Fin (m + 2) → ℝ}
    {z : Fin (m + 1) → ℝ} :
    IsSOS2Pair lam z ↔
      ∃ k : Fin (m + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1,
        lam = sos2SegmentWeight k t ∧ z = Pi.single k 1 := by
  rw [isSOS2Pair_iff_exists_sos2SegmentWeight_succ]
  constructor
  · rintro ⟨k, hmem, hlam, hz⟩
    exact ⟨k, lam k.succ, hmem, hlam, hz⟩
  · rintro ⟨k, t, ht, rfl, rfl⟩
    exact ⟨k, by simpa using ht, by simp, rfl⟩

/-- Parametric characterization of `IsSOS2Weights`: `lam` satisfies `IsSOS2Weights` if and only if
`lam = sos2SegmentWeight k t` for some `k : Fin (m + 1)` and `t ∈ [0, 1]`. -/
theorem isSOS2Weights_iff_exists_sos2SegmentWeight {m : ℕ} {lam : Fin (m + 2) → ℝ} :
    IsSOS2Weights lam ↔
      ∃ k : Fin (m + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1, lam = sos2SegmentWeight k t := by
  rw [← exists_isSOS2Pair_iff_isSOS2Weights]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨k, t, ht, hlam, _⟩ := isSOS2Pair_iff_exists_sos2SegmentWeight.mp hz
    exact ⟨k, t, ht, hlam⟩
  · rintro ⟨k, t, ht, rfl⟩
    exact ⟨Pi.single k 1, isSOS2Pair_sos2SegmentWeight k ht⟩

/-- Anchor point-mass inclusion: for every anchor `d : Fin (m + 2)`, there exists a binary segment
selector `z : Fin (m + 1) → ℝ` such that `IsSOS2Pair (Pi.single d 1) z`. -/
theorem exists_isSOS2Pair_single {m : ℕ} (d : Fin (m + 2)) :
    ∃ z : Fin (m + 1) → ℝ, IsSOS2Pair (Pi.single d 1) z := by
  induction d using Fin.cases with
  | zero =>
    refine ⟨Pi.single 0 1, ?_⟩
    have h0 : Pi.single (0 : Fin (m + 2)) (1 : ℝ) = sos2SegmentWeight 0 0 := by
      rw [sos2SegmentWeight_zero, Fin.castSucc_zero]
    rw [h0]
    exact isSOS2Pair_sos2SegmentWeight 0 ⟨le_rfl, zero_le_one⟩
  | succ k =>
    refine ⟨Pi.single k 1, ?_⟩
    rw [← sos2SegmentWeight_one k]
    exact isSOS2Pair_sos2SegmentWeight k ⟨zero_le_one, le_rfl⟩

/-- Every anchor point-mass vector `Pi.single d 1` satisfies `IsSOS2Weights`. -/
theorem isSOS2Weights_single {m : ℕ} (d : Fin (m + 2)) :
    IsSOS2Weights (Pi.single d 1) :=
  exists_isSOS2Pair_iff_isSOS2Weights.mp (exists_isSOS2Pair_single d)

/-- At the left boundary anchor `0`, `Pi.single 0 1` is paired uniquely with `z = Pi.single 0 1`. -/
theorem isSOS2Pair_single_zero_iff {m : ℕ} {z : Fin (m + 1) → ℝ} :
    IsSOS2Pair (Pi.single (0 : Fin (m + 2)) 1) z ↔ z = Pi.single 0 1 := by
  constructor
  · intro h
    obtain ⟨k, hk1, _⟩ := existsUnique_z_eq_one_of_isSOS2Pair h
    have hk0 : k = 0 := by
      by_contra hkne
      have h0c : (0 : Fin (m + 2)) ≠ k.castSucc := fun hc ↦ hkne (Fin.ext (by simpa using hc.symm))
      have h10 := h.lam_eq_zero_of_ne hk1 h0c (Fin.succ_ne_zero k).symm
      rw [Pi.single_eq_same] at h10
      norm_num at h10
    subst hk0
    exact h.z_eq_single_of_z_eq_one hk1
  · rintro rfl
    have h0 : Pi.single (0 : Fin (m + 2)) (1 : ℝ) = sos2SegmentWeight 0 0 := by
      rw [sos2SegmentWeight_zero, Fin.castSucc_zero]
    rw [h0]
    exact isSOS2Pair_sos2SegmentWeight 0 ⟨le_rfl, zero_le_one⟩

/-- At the right boundary anchor `Fin.last (m + 1)`, `Pi.single (Fin.last (m + 1)) 1` is paired
uniquely with `z = Pi.single (Fin.last m) 1`. -/
theorem isSOS2Pair_single_last_iff {m : ℕ} {z : Fin (m + 1) → ℝ} :
    IsSOS2Pair (Pi.single (Fin.last (m + 1)) 1) z ↔ z = Pi.single (Fin.last m) 1 := by
  constructor
  · intro h
    obtain ⟨k, hk1, _⟩ := existsUnique_z_eq_one_of_isSOS2Pair h
    have hklast : k = Fin.last m := by
      by_contra hkne
      have hlast_c : Fin.last (m + 1) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
      have hlast_s : Fin.last (m + 1) ≠ k.succ := by
        rw [← Fin.succ_last]
        exact fun hs ↦ hkne (Fin.succ_inj.mp hs.symm)
      have h10 := h.lam_eq_zero_of_ne hk1 hlast_c hlast_s
      rw [Pi.single_eq_same] at h10
      norm_num at h10
    subst hklast
    exact h.z_eq_single_of_z_eq_one hk1
  · rintro rfl
    have hlast : Pi.single (Fin.last (m + 1)) (1 : ℝ) = sos2SegmentWeight (Fin.last m) 1 := by
      rw [sos2SegmentWeight_one, Fin.succ_last]
    rw [hlast]
    exact isSOS2Pair_sos2SegmentWeight (Fin.last m) ⟨zero_le_one, le_rfl⟩

/-- At every interior anchor `i.succ.castSucc` (`i : Fin m`), both adjacent segment selectors
`Pi.single i.castSucc 1` and `Pi.single i.succ 1` form valid Beale–Tomlin SOS2 pairs. -/
theorem isSOS2Pair_single_interior {m : ℕ} (i : Fin m) :
    IsSOS2Pair (Pi.single i.succ.castSucc 1) (Pi.single i.castSucc 1) ∧
      IsSOS2Pair (Pi.single i.succ.castSucc 1) (Pi.single i.succ 1) := by
  constructor
  · have hleft : Pi.single i.succ.castSucc (1 : ℝ) = sos2SegmentWeight i.castSucc 1 := by
      rw [sos2SegmentWeight_one, Fin.castSucc_succ]
    rw [hleft]
    exact isSOS2Pair_sos2SegmentWeight i.castSucc ⟨zero_le_one, le_rfl⟩
  · have hright : Pi.single i.succ.castSucc (1 : ℝ) = sos2SegmentWeight i.succ 0 := by
      rw [sos2SegmentWeight_zero]
    rw [hright]
    exact isSOS2Pair_sos2SegmentWeight i.succ ⟨le_rfl, zero_le_one⟩

end WeightsAndEquivalence

/-! ### Topological compactness, anchor interpolation, and continuous surrogate maximization -/

section CompactnessAndSurrogates

/-- Set of Beale–Tomlin mixed-integer SOS2 pairs `(lam, z)` on `m + 2` anchors and `m + 1`
consecutive segments. -/
@[expose]
def sos2PairSet (m : ℕ) : Set ((Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p | IsSOS2Pair p.1 p.2}

/-- Set of adjacent-support simplex SOS2 weight vectors `lam` on `m + 2` anchors. -/
@[expose]
def sos2WeightSet (m : ℕ) : Set (Fin (m + 2) → ℝ) :=
  {lam | IsSOS2Weights lam}

lemma sos2PairSet_def (m : ℕ) :
    sos2PairSet m = {p | IsSOS2Pair p.1 p.2} := rfl

@[simp, grind =]
lemma mem_sos2PairSet {m : ℕ} (p : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ)) :
    p ∈ sos2PairSet m ↔ IsSOS2Pair p.1 p.2 := Iff.rfl

lemma sos2WeightSet_def (m : ℕ) :
    sos2WeightSet m = {lam | IsSOS2Weights lam} := rfl

@[simp, grind =]
lemma mem_sos2WeightSet {m : ℕ} (lam : Fin (m + 2) → ℝ) :
    lam ∈ sos2WeightSet m ↔ IsSOS2Weights lam := Iff.rfl

/-- Projecting `sos2PairSet m` onto its first coordinate yields `sos2WeightSet m`. -/
theorem fst_image_sos2PairSet (m : ℕ) :
    Prod.fst '' sos2PairSet m = sos2WeightSet m := by
  ext lam
  simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_sos2PairSet,
    mem_sos2WeightSet, exists_isSOS2Pair_iff_isSOS2Weights]

/-- Finite-segment union decomposition of `sos2PairSet m`. -/
theorem sos2PairSet_eq_iUnion_image (m : ℕ) :
    sos2PairSet m =
      ⋃ k : Fin (m + 1),
        (fun t : ℝ ↦ (sos2SegmentWeight k t, (Pi.single k 1 : Fin (m + 1) → ℝ))) ''
          Set.Icc (0 : ℝ) 1 := by
  ext ⟨lam, z⟩
  simp only [mem_sos2PairSet, Set.mem_iUnion, Set.mem_image, Prod.mk.injEq,
    isSOS2Pair_iff_exists_sos2SegmentWeight]
  constructor
  · rintro ⟨k, t, ht, hlam, hz⟩
    exact ⟨k, t, ht, hlam.symm, hz.symm⟩
  · rintro ⟨k, t, ht, hlam, hz⟩
    exact ⟨k, t, ht, hlam.symm, hz.symm⟩

/-- Finite-segment union decomposition of `sos2WeightSet m`. -/
theorem sos2WeightSet_eq_iUnion_image (m : ℕ) :
    sos2WeightSet m =
      ⋃ k : Fin (m + 1), sos2SegmentWeight k '' Set.Icc (0 : ℝ) 1 := by
  ext lam
  simp only [mem_sos2WeightSet, Set.mem_iUnion, Set.mem_image,
    isSOS2Weights_iff_exists_sos2SegmentWeight]
  constructor
  · rintro ⟨k, t, ht, hlam⟩
    exact ⟨k, t, ht, hlam.symm⟩
  · rintro ⟨k, t, ht, hlam⟩
    exact ⟨k, t, ht, hlam.symm⟩

/-- `sos2PairSet m` is nonempty for every `m : ℕ`. -/
theorem nonempty_sos2PairSet (m : ℕ) : (sos2PairSet m).Nonempty := by
  obtain ⟨z, hz⟩ := exists_isSOS2Pair_single (m := m) 0
  exact ⟨(Pi.single 0 1, z), hz⟩

/-- `sos2WeightSet m` is nonempty for every `m : ℕ`. -/
theorem nonempty_sos2WeightSet (m : ℕ) : (sos2WeightSet m).Nonempty :=
  ⟨Pi.single 0 1, isSOS2Weights_single 0⟩

private lemma continuous_sos2SegmentWeight {m : ℕ} (k : Fin (m + 1)) :
    Continuous (sos2SegmentWeight k) := by
  refine continuous_pi fun d ↦ ?_
  simp only [sos2SegmentWeight_apply]
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

/-- `sos2PairSet m` is compact in `(Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ)`. -/
theorem isCompact_sos2PairSet (m : ℕ) : IsCompact (sos2PairSet m) := by
  rw [sos2PairSet_eq_iUnion_image]
  exact isCompact_iUnion fun k ↦
    isCompact_Icc.image ((continuous_sos2SegmentWeight k).prodMk continuous_const)

/-- `sos2WeightSet m` is compact in `Fin (m + 2) → ℝ`. -/
theorem isCompact_sos2WeightSet (m : ℕ) : IsCompact (sos2WeightSet m) := by
  rw [← fst_image_sos2PairSet]
  exact (isCompact_sos2PairSet m).image continuous_fst

/-- `sos2PairSet m` is closed in `(Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ)`. -/
theorem isClosed_sos2PairSet (m : ℕ) : IsClosed (sos2PairSet m) :=
  (isCompact_sos2PairSet m).isClosed

/-- `sos2WeightSet m` is closed in `Fin (m + 2) → ℝ`. -/
theorem isClosed_sos2WeightSet (m : ℕ) : IsClosed (sos2WeightSet m) :=
  (isCompact_sos2WeightSet m).isClosed

/-- Linear combination `∑ d, lam d • y d` interpolating an ordered tuple of anchor vectors
`y : Fin (m + 2) → E` in a real module `E` via weights `lam : Fin (m + 2) → ℝ`. -/
@[expose]
def sos2Interp {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (y : Fin (m + 2) → E) (lam : Fin (m + 2) → ℝ) : E :=
  ∑ d, lam d • y d

lemma sos2Interp_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (y : Fin (m + 2) → E) (lam : Fin (m + 2) → ℝ) :
    sos2Interp y lam = ∑ d, lam d • y d := rfl

@[simp, grind =]
lemma sos2Interp_single {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (y : Fin (m + 2) → E) (d : Fin (m + 2)) :
    sos2Interp y (Pi.single d 1) = y d := by
  rw [sos2Interp_def, Fintype.sum_eq_single d]
  · simp
  · intro j hj
    rw [Pi.single_eq_of_ne hj, zero_smul]

/-- Evaluating `sos2Interp y` on `sos2SegmentWeight k t` yields the affine combination
`(1 - t) • y k.castSucc + t • y k.succ` along the `k`-th consecutive anchor pair. -/
theorem sos2Interp_sos2SegmentWeight {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (y : Fin (m + 2) → E) (k : Fin (m + 1)) (t : ℝ) :
    sos2Interp y (sos2SegmentWeight k t) = (1 - t) • y k.castSucc + t • y k.succ := by
  rw [sos2Interp_def]
  have hsub : ∑ d, sos2SegmentWeight k t d • y d =
      ∑ d ∈ ({k.castSucc, k.succ} : Finset (Fin (m + 2))), sos2SegmentWeight k t d • y d := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rw [sos2SegmentWeight_of_ne t hd.1 hd.2, zero_smul]
  rw [hsub, Finset.sum_pair k.castSucc_lt_succ.ne,
    sos2SegmentWeight_castSucc, sos2SegmentWeight_succ]

/-- Every `ℝ`-linear map commutes with `sos2Interp`. -/
theorem map_sos2Interp {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {m : ℕ} (L : E →ₗ[ℝ] F)
    (y : Fin (m + 2) → E) (lam : Fin (m + 2) → ℝ) :
    L (sos2Interp y lam) = sos2Interp (L ∘ y) lam := by
  rw [sos2Interp_def, sos2Interp_def, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ L.map_smul (lam d) (y d)

/-- Active-segment containment: for any `lam` satisfying `IsSOS2Weights lam`, there exists an
adjacent segment `k : Fin (m + 1)` such that `sos2Interp y lam` lies in the closed segment
`segment ℝ (y k.castSucc) (y k.succ)`. -/
theorem sos2Interp_mem_segment_of_isSOS2Weights {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (y : Fin (m + 2) → E) {lam : Fin (m + 2) → ℝ} (hlam : IsSOS2Weights lam) :
    ∃ k : Fin (m + 1), sos2Interp y lam ∈ segment ℝ (y k.castSucc) (y k.succ) := by
  obtain ⟨k, t, ht, rfl⟩ := isSOS2Weights_iff_exists_sos2SegmentWeight.mp hlam
  refine ⟨k, 1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
  exact (sos2Interp_sos2SegmentWeight y k t).symm

/-- Convexity preservation under SOS2 weights: if `S ⊆ E` is convex and contains every anchor
`y d`, then `sos2Interp y lam ∈ S` for every `lam` satisfying `IsSOS2Weights lam`. -/
theorem sos2Interp_mem_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    {S : Set E} (hS : Convex ℝ S) {y : Fin (m + 2) → E} (hy : ∀ d, y d ∈ S)
    {lam : Fin (m + 2) → ℝ} (hlam : IsSOS2Weights lam) :
    sos2Interp y lam ∈ S := by
  obtain ⟨k, hmem⟩ := sos2Interp_mem_segment_of_isSOS2Weights y hlam
  exact hS.segment_subset (hy k.castSucc) (hy k.succ) hmem

/-- Convexity preservation under Beale–Tomlin SOS2 pairs: if `S ⊆ E` is convex and contains every
anchor `y d`, then `sos2Interp y lam ∈ S` whenever `IsSOS2Pair lam z` holds. -/
theorem IsSOS2Pair.sos2Interp_mem_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    {lam : Fin (m + 2) → ℝ} {z : Fin (m + 1) → ℝ} (h : IsSOS2Pair lam z)
    {S : Set E} (hS : Convex ℝ S) {y : Fin (m + 2) → E} (hy : ∀ d, y d ∈ S) :
    sos2Interp y lam ∈ S :=
  Optimization.sos2Interp_mem_of_convex hS hy h.isSOS2Weights

/-- Attainment and anchor dominance for continuous-on-SOS2 surrogates: for any surrogate
`Φ : (Fin (m + 2) → ℝ) → ℝ` continuous on `sos2WeightSet m`, there exists `p ∈ sos2PairSet m`
maximizing `q ↦ Φ q.1` on `sos2PairSet m` and dominating every anchor point mass `Pi.single d 1`. -/
theorem exists_isMaxOn_sos2PairSet_of_continuousOn {m : ℕ} {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hΦ : ContinuousOn Φ (sos2WeightSet m)) :
    ∃ p ∈ sos2PairSet m, IsMaxOn (fun q ↦ Φ q.1) (sos2PairSet m) p ∧
      ∀ d : Fin (m + 2), Φ (Pi.single d 1) ≤ Φ p.1 := by
  have hcont : ContinuousOn (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) ↦ Φ q.1)
      (sos2PairSet m) :=
    hΦ.comp continuous_fst.continuousOn fun _ hq ↦ hq.isSOS2Weights
  obtain ⟨p, hp_mem, hp_max⟩ :=
    (isCompact_sos2PairSet m).exists_isMaxOn (nonempty_sos2PairSet m) hcont
  refine ⟨p, hp_mem, hp_max, fun d ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_isSOS2Pair_single d
  exact isMaxOn_iff.mp hp_max (Pi.single d 1, z) hz

/-- Attainment and anchor dominance of continuous surrogate maximization over `sos2PairSet m`:
every continuous `Φ : (Fin (m + 2) → ℝ) → ℝ` attains a global maximum on `sos2PairSet m` whose
value is at least `Φ (Pi.single d 1)` for every anchor `d : Fin (m + 2)`. -/
theorem exists_isMaxOn_sos2PairSet {m : ℕ} {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hΦ : Continuous Φ) :
    ∃ p ∈ sos2PairSet m, IsMaxOn (fun q ↦ Φ q.1) (sos2PairSet m) p ∧
      ∀ d : Fin (m + 2), Φ (Pi.single d 1) ≤ Φ p.1 :=
  exists_isMaxOn_sos2PairSet_of_continuousOn hΦ.continuousOn

/-- Attainment and anchor dominance of continuous surrogate maximization directly on
`sos2WeightSet m`. -/
theorem exists_isMaxOn_sos2WeightSet_of_continuousOn {m : ℕ} {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hΦ : ContinuousOn Φ (sos2WeightSet m)) :
    ∃ lam ∈ sos2WeightSet m, IsMaxOn Φ (sos2WeightSet m) lam ∧
      ∀ d : Fin (m + 2), Φ (Pi.single d 1) ≤ Φ lam := by
  obtain ⟨p, hp_mem, hp_max, hp_dom⟩ := exists_isMaxOn_sos2PairSet_of_continuousOn hΦ
  refine ⟨p.1, hp_mem.isSOS2Weights, isMaxOn_iff.mpr fun lam hlam ↦ ?_, hp_dom⟩
  obtain ⟨z, hz⟩ := exists_isSOS2Pair_iff_isSOS2Weights.mpr hlam
  exact isMaxOn_iff.mp hp_max (lam, z) hz

/-- Linear surrogate collapse: for any scalar anchor values `v : Fin (m + 2) → ℝ`, the linear
surrogate `lam ↦ sos2Interp v lam` attains its global maximum over `sos2PairSet m` at an anchor
point-mass pair `(Pi.single d 1, z)`, so linear interpolation never strictly improves upon all
anchors. -/
theorem exists_anchor_isMaxOn_sos2PairSet_linear {m : ℕ} (v : Fin (m + 2) → ℝ) :
    ∃ d : Fin (m + 2), ∃ z : Fin (m + 1) → ℝ,
      (Pi.single d 1, z) ∈ sos2PairSet m ∧
        IsMaxOn (fun q ↦ sos2Interp v q.1) (sos2PairSet m) (Pi.single d 1, z) := by
  obtain ⟨d, _, hd_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  obtain ⟨z, hz⟩ := exists_isSOS2Pair_single d
  refine ⟨d, z, hz, isMaxOn_iff.mpr fun q hq ↦ ?_⟩
  dsimp only
  rw [sos2Interp_single, sos2Interp_def]
  simp only [smul_eq_mul]
  calc
    ∑ j, q.1 j * v j ≤ ∑ j, q.1 j * v d :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hd_max j (Finset.mem_univ j)) (hq.lam_nonneg j)
    _ = (∑ j, q.1 j) * v d := (Finset.sum_mul _ _ _).symm
    _ = v d := by rw [hq.sum_lam_eq_one, one_mul]

end CompactnessAndSurrogates

/-! ### Concrete two-anchor and three-anchor sharpness and non-vacuity witnesses -/

section Witnesses

/-- Two-anchor simplex coincidence (`m = 0`, `D = 2`): every nonnegative unit-sum weight vector
`lam : Fin 2 → ℝ` satisfies `IsSOS2Weights lam`. -/
theorem isSOS2Weights_of_simplex_zero {lam : Fin 2 → ℝ}
    (h_nonneg : ∀ d, 0 ≤ lam d) (h_sum : ∑ d, lam d = 1) :
    IsSOS2Weights lam := by
  refine ⟨h_nonneg, h_sum, 0, fun d hd0 hd1 ↦ ?_⟩
  fin_cases d
  · exact absurd rfl hd0
  · exact absurd rfl hd1

/-- Three-anchor non-adjacent midpoint exclusion (`m = 1`, `D = 3`): `![1/2, 0, 1/2]` satisfies
simplex nonnegativity and unit sum, yet fails `IsSOS2Weights` and admits no binary selector `z`
satisfying `IsSOS2Pair`. -/
theorem not_isSOS2Weights_nonadjacent_midpoint :
    (∀ d : Fin 3, 0 ≤ ![(1 : ℝ) / 2, 0, 1 / 2] d) ∧
      ∑ d : Fin 3, ![(1 : ℝ) / 2, 0, 1 / 2] d = 1 ∧
      ¬ IsSOS2Weights ![(1 : ℝ) / 2, 0, 1 / 2] ∧
      ¬ ∃ z : Fin 2 → ℝ, IsSOS2Pair ![(1 : ℝ) / 2, 0, 1 / 2] z := by
  have hnonneg : ∀ d : Fin 3, 0 ≤ ![(1 : ℝ) / 2, 0, 1 / 2] d := by
    intro d; fin_cases d <;> norm_num
  have hsum : ∑ d : Fin 3, ![(1 : ℝ) / 2, 0, 1 / 2] d = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  have hnotsos2 : ¬ IsSOS2Weights ![(1 : ℝ) / 2, 0, 1 / 2] := by
    rintro ⟨_, _, k, hk⟩
    fin_cases k
    · have h2 := hk 2 (by decide) (by decide)
      norm_num at h2
    · have h0 := hk 0 (by decide) (by decide)
      norm_num at h0
  exact ⟨hnonneg, hsum, hnotsos2,
    fun hex ↦ hnotsos2 (exists_isSOS2Pair_iff_isSOS2Weights.mp hex)⟩

/-- Continuous LP relaxation gap witness on `D = 3`: replacing `IsBinary (z k)` with fractional
bounds `z k ∈ [0, 1]` admits `lam = ![1/2, 0, 1/2]` and `z = ![1/2, 1/2]`, which satisfy all
linear constraints of `IsSOS2Pair` while violating `IsSOS2Weights lam`. -/
theorem sos2_lp_relaxation_gap_witness :
    let lam : Fin 3 → ℝ := ![(1 : ℝ) / 2, 0, 1 / 2]
    let z : Fin 2 → ℝ := ![(1 : ℝ) / 2, 1 / 2]
    (∀ d, 0 ≤ lam d) ∧ (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ d, lam d = 1 ∧ ∑ k, z k = 1 ∧
      lam 0 ≤ z 0 ∧ (∀ k : Fin 1, lam k.succ.castSucc ≤ z k.castSucc + z k.succ) ∧
      lam (Fin.last 2) ≤ z (Fin.last 1) ∧ ¬ IsSOS2Weights lam := by
  dsimp only
  refine ⟨not_isSOS2Weights_nonadjacent_midpoint.1, ?_,
    not_isSOS2Weights_nonadjacent_midpoint.2.1, ?_, ?_, ?_, ?_,
    not_isSOS2Weights_nonadjacent_midpoint.2.2.1⟩
  · intro k; fin_cases k <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · norm_num
  · intro k; fin_cases k; simp
  · simp [Fin.last]

/-- Strict interior improvement witness on `D = 3`: for ordered anchor prices `p = ![1, 3, 4]` and
demands `s = ![3, 1, 0]`, the bilinear state-interpolated surrogate
`Φ(lam) = sos2Interp p lam * sos2Interp s lam` attains its global maximum over `sos2PairSet 1` at
the interior segment midpoint `lam* = ![1/2, 1/2, 0]` (`z* = ![1, 0]`) with value `4`, strictly
exceeding the value at every anchor (`3`, `3`, and `0`). -/
theorem sos2_quadratic_strict_interior_improvement_witness :
    let p : Fin 3 → ℝ := ![1, 3, 4]
    let s : Fin 3 → ℝ := ![3, 1, 0]
    let Φ : (Fin 3 → ℝ) → ℝ := fun lam ↦ sos2Interp p lam * sos2Interp s lam
    let lamStar : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let zStar : Fin 2 → ℝ := ![1, 0]
    (lamStar, zStar) ∈ sos2PairSet 1 ∧
      IsMaxOn (fun q ↦ Φ q.1) (sos2PairSet 1) (lamStar, zStar) ∧
      Φ lamStar = 4 ∧
      ∀ d : Fin 3, Φ (Pi.single d 1) < Φ lamStar := by
  dsimp only
  have hmem : ((![(1 : ℝ) / 2, 1 / 2, 0], ![(1 : ℝ), 0]) :
      (Fin 3 → ℝ) × (Fin 2 → ℝ)) ∈ sos2PairSet 1 := by
    have hlam : (![(1 : ℝ) / 2, 1 / 2, 0] : Fin 3 → ℝ) = sos2SegmentWeight 0 (1 / 2) := by
      ext d; fin_cases d <;> simp [sos2SegmentWeight_apply]
      norm_num
    have hz : (![(1 : ℝ), 0] : Fin 2 → ℝ) = Pi.single 0 1 := by
      ext k; fin_cases k <;> simp
    rw [mem_sos2PairSet, hlam, hz]
    exact isSOS2Pair_sos2SegmentWeight 0 ⟨by norm_num, by norm_num⟩
  have hval : sos2Interp ![(1 : ℝ), 3, 4] ![(1 : ℝ) / 2, 1 / 2, 0] *
      sos2Interp ![(3 : ℝ), 1, 0] ![(1 : ℝ) / 2, 1 / 2, 0] = 4 := by
    simp [sos2Interp_def, Fin.sum_univ_three]
    norm_num
  refine ⟨hmem, isMaxOn_iff.mpr fun q hq ↦ ?_, hval, ?_⟩
  · dsimp only
    rw [hval]
    obtain ⟨k, t, ⟨ht0, ht1⟩, hq1, _⟩ := isSOS2Pair_iff_exists_sos2SegmentWeight.mp hq
    rw [hq1, sos2Interp_sos2SegmentWeight, sos2Interp_sos2SegmentWeight]
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · change ((1 - t) * 1 + t * 3) * ((1 - t) * 3 + t * 1) ≤ 4
      nlinarith [sq_nonneg (2 * t - 1)]
    · change ((1 - t) * 3 + t * 4) * ((1 - t) * 1 + t * 0) ≤ 4
      nlinarith
  · intro d
    rw [hval]
    fin_cases d <;> (simp only [sos2Interp_single]; norm_num)

end Witnesses

end Optimization
