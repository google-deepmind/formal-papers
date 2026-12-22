module

public import PaperLib.Analysis.MetricGraph.RealTree
public import PaperLib.Geometry.Metric.Hadamard

/-!
# Set-to-Set Distance, Geodesic Convexity, and Bridges in Metric Trees

This module develops set-to-set minimal distances (`Metric.setEDist`, `Metric.setDist`) on
pseudometric and metric spaces, together with geodesic convexity, topological separation,
nearest-point projection, unique bridges, bridge covering, and the piecewise-linear distance
formula along geodesic segments in metric trees (`Metric.IsRealTree`):

1. **Set-to-set minimal distance** (`Metric.setEDist`, `Metric.setDist`):
   `setEDist s t := ⨅ x ∈ s, infEDist x t` and `setDist s t := (setEDist s t).toReal`, with
   empty/singleton simp rules, symmetry, bounds, attainment on nonempty compact pairs, zero and
   positivity criteria in metric spaces, and isometry invariance.
2. **Connectedness, geodesic convexity, and separation on metric trees**:
   `Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex` characterizes preconnected sets as
   `Metric.IsGeodesicallyConvex` via the open equivalence classes of `0 < gromovProduct z x y`
   on $T \setminus \{z\}$, yielding intersection closure and connected separation.
3. **Closest-point projection, bridges, and distance-to-subtree profile**:
   `Metric.IsRealTree.existsUnique_closest_of_isCompact_isConnected`,
   `Metric.IsRealTree.existsUnique_bridge`, `Metric.IsRealTree.bridge_covering`, and
   `Metric.IsRealTree.infDist_metricSegment_formula`, plus positive and negative witnesses on
   `Set.Icc (0 : ℝ) 1` and `Metric.StarTree (Fin 3)`.

## Main declarations

- `Metric.setEDist`, `Metric.setEDist_def`, `Metric.setEDist_comm`,
  `Metric.setEDist_le_edist_of_mem`, `Metric.le_setEDist`,
  `IsCompact.exists_mem_setEDist_eq_edist`, `IsometryEquiv.setEDist_image`.
- `Metric.setDist`, `Metric.setDist_def`, `Metric.setDist_nonneg`, `Metric.setDist_comm`,
  `Metric.setDist_le_dist_of_mem`, `Metric.le_setDist`, `Metric.setDist_eq_zero_of_inter_nonempty`,
  `IsCompact.exists_mem_setDist_eq_dist`, `Metric.setDist_eq_zero_iff_of_isCompact`,
  `Metric.setDist_pos_iff_disjoint_of_isCompact`, `IsometryEquiv.setDist_image`.
- `Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment`,
  `Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex`,
  `Metric.IsRealTree.isConnected_iff_nonempty_isGeodesicallyConvex`,
  `Metric.IsRealTree.isPreconnected_inter`, `Metric.IsRealTree.isPreconnected_iInter`,
  `Metric.IsRealTree.isConnected_inter_of_nonempty`,
  `Metric.IsRealTree.isConnected_iInter_of_nonempty`, `Metric.IsRealTree.isCompact_metricSegment`,
  `Metric.IsRealTree.isConnected_metricSegment`,
  `Metric.IsRealTree.metricSegment_subset_range_path`,
  `Metric.IsRealTree.mem_metricSegment_of_disjoint_connected`,
  `Metric.IsRealTree.mem_range_path_of_disjoint_connected`.
- `Metric.IsRealTree.existsUnique_closest_of_isCompact_isConnected`,
  `Metric.IsRealTree.closestPoint`, `Metric.IsRealTree.existsUnique_bridge`,
  `Metric.IsRealTree.bridgeEndpoints`, `Metric.IsRealTree.bridge`,
  `Metric.IsRealTree.bridge_covering`, `Metric.IsRealTree.infDist_metricSegment_formula`.
- `Metric.isConnected_Icc_subinterval_witness`, `Metric.not_isPreconnected_pair_Icc_zero_one`,
  `Metric.setDist_Icc_subintervals_bridge_witness`,
  `Metric.setDist_Icc_overlapping_eq_zero_witness`, `Metric.isConnected_starTree_tripod_witness`,
  `Metric.not_isPreconnected_starTree_pair_witness`, `Metric.setDist_starTree_bridge_witness`,
  `Metric.setDist_starTree_overlapping_eq_zero_witness`.

## References

* Thu-Le Tran, Cao Minh Quang, Nguyen Chi Tam, Kien Trung Nguyen, *A Crawling Metric on the
  Space of Subtrees of a Tree*, arXiv:2610.24448 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ENNReal Set
open scoped Topology

namespace Metric

/-! ### 1. Set-to-Set Minimal Distance -/

section SetEDist
variable {α : Type*} [PseudoEMetricSpace α] {s t : Set α} {x y : α}

/-- Minimal extended distance $\inf_{x \in s,\, y \in t} \mathrm{edist}(x, y)$ between sets. -/
noncomputable def setEDist (s t : Set α) : ℝ≥0∞ := ⨅ x ∈ s, infEDist x t

/-- Definitional unfolding of `Metric.setEDist`. -/
theorem setEDist_def (s t : Set α) : setEDist s t = ⨅ x ∈ s, infEDist x t := rfl

@[simp, grind =] theorem setEDist_empty_left (t : Set α) : setEDist (∅ : Set α) t = ∞ := by
  simp [setEDist_def]

@[simp, grind =] theorem setEDist_empty_right (s : Set α) : setEDist s (∅ : Set α) = ∞ := by
  simp [setEDist_def]

@[simp, grind =] theorem setEDist_singleton_right (s : Set α) (y : α) :
    setEDist s {y} = infEDist y s := by
  simp only [setEDist_def, infEDist, iInf_singleton]
  exact iInf_congr fun x ↦ iInf_congr fun _ ↦ edist_comm x y

@[simp, grind =] theorem setEDist_singleton_left (x : α) (t : Set α) :
    setEDist {x} t = infEDist x t := by simp [setEDist_def]

/-- Symmetry of `Metric.setEDist`. -/
theorem setEDist_comm (s t : Set α) : setEDist s t = setEDist t s := by
  simp only [setEDist_def, infEDist]; rw [iInf₂_comm]; simp_rw [edist_comm]

/-- `setEDist s t` is bounded above by `infEDist x t` for every `x ∈ s`. -/
theorem setEDist_le_infEDist_of_mem (hx : x ∈ s) : setEDist s t ≤ infEDist x t := iInf₂_le x hx

/-- `setEDist s t` is bounded above by `edist x y` for every `x ∈ s` and `y ∈ t`. -/
theorem setEDist_le_edist_of_mem (hx : x ∈ s) (hy : y ∈ t) : setEDist s t ≤ edist x y :=
  (setEDist_le_infEDist_of_mem hx).trans (infEDist_le_edist_of_mem hy)

/-- Lower bound characterization for `Metric.setEDist`. -/
theorem le_setEDist {d : ℝ≥0∞} : d ≤ setEDist s t ↔ ∀ x ∈ s, ∀ y ∈ t, d ≤ edist x y := by
  simp only [setEDist_def, le_iInf_iff, le_infEDist]

/-- `Metric.setEDist` is antitone in both arguments. -/
@[gcongr] theorem setEDist_anti {s₁ s₂ t₁ t₂ : Set α} (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) :
    setEDist s₂ t₂ ≤ setEDist s₁ t₁ :=
  le_setEDist.2 fun _ hx _ hy ↦ setEDist_le_edist_of_mem (hs hx) (ht hy)

/-- Intersecting sets have zero `Metric.setEDist`. -/
theorem setEDist_eq_zero_of_inter_nonempty (h : (s ∩ t).Nonempty) : setEDist s t = 0 := by
  obtain ⟨x, hx⟩ := h
  exact nonpos_iff_eq_zero.1 ((setEDist_le_edist_of_mem hx.1 hx.2).trans_eq (edist_self x))

/-- Isometries preserve `Metric.setEDist`. -/
theorem _root_.Isometry.setEDist_image {β : Type*} [PseudoEMetricSpace β] {Φ : α → β}
    (hΦ : Isometry Φ) (s t : Set α) : setEDist (Φ '' s) (Φ '' t) = setEDist s t := by
  simp only [setEDist_def, iInf_image, infEDist_image hΦ]

@[simp] theorem _root_.IsometryEquiv.setEDist_image {β : Type*} [PseudoEMetricSpace β]
    (e : α ≃ᵢ β) (s t : Set α) : setEDist (e '' s) (e '' t) = setEDist s t :=
  e.isometry.setEDist_image s t

/-- Two nonempty compact sets in a pseudo-emetric space attain `Metric.setEDist`. -/
theorem _root_.IsCompact.exists_mem_setEDist_eq_edist (hs : IsCompact s) (hs_ne : s.Nonempty)
    (ht : IsCompact t) (ht_ne : t.Nonempty) : ∃ x ∈ s, ∃ y ∈ t, setEDist s t = edist x y := by
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hs_ne continuous_infEDist.continuousOn
  obtain ⟨y, hy, hyd⟩ := ht.exists_infEDist_eq_edist ht_ne x
  exact ⟨x, hx, y, hy, hyd ▸ le_antisymm (setEDist_le_infEDist_of_mem hx)
    (le_iInf₂ fun _ hx' ↦ hmin hx')⟩
end SetEDist

section SetDistPseudo
variable {α : Type*} [PseudoMetricSpace α] {s t : Set α} {x y : α}

/-- Minimal real distance between two subsets of a pseudometric space (`0` if either is empty). -/
noncomputable def setDist (s t : Set α) : ℝ := (setEDist s t).toReal

/-- Definitional unfolding of `Metric.setDist`. -/
theorem setDist_def (s t : Set α) : setDist s t = (setEDist s t).toReal := rfl

/-- `Metric.setDist` is always nonnegative. -/
theorem setDist_nonneg (s t : Set α) : 0 ≤ setDist s t := toReal_nonneg

@[simp, grind =] theorem setDist_empty_left (t : Set α) : setDist (∅ : Set α) t = 0 := by
  simp [setDist_def]

@[simp, grind =] theorem setDist_empty_right (s : Set α) : setDist s (∅ : Set α) = 0 := by
  simp [setDist_def]

@[simp, grind =] theorem setDist_singleton_right (s : Set α) (y : α) :
    setDist s {y} = infDist y s := by simp [setDist_def, infDist]

@[simp, grind =] theorem setDist_singleton_left (x : α) (t : Set α) :
    setDist {x} t = infDist x t := by simp [setDist_def, infDist]

/-- Symmetry of `Metric.setDist`. -/
theorem setDist_comm (s t : Set α) : setDist s t = setDist t s := by
  simp only [setDist_def, setEDist_comm]

/-- In a pseudometric space, `Metric.setEDist` between nonempty sets is finite. -/
theorem setEDist_ne_top (hs : s.Nonempty) (ht : t.Nonempty) : setEDist s t ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hs; obtain ⟨y, hy⟩ := ht
  exact ne_top_of_le_ne_top (edist_ne_top x y) (setEDist_le_edist_of_mem hx hy)

@[simp] theorem setEDist_eq_top_iff : setEDist s t = ⊤ ↔ s = ∅ ∨ t = ∅ := by
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  rcases t.eq_empty_or_nonempty with rfl | ht; · simp
  simp [setEDist_ne_top hs ht, hs.ne_empty, ht.ne_empty]

/-- `setDist s t` is bounded above by `infDist x t` for every `x ∈ s`. -/
theorem setDist_le_infDist_of_mem (hx : x ∈ s) : setDist s t ≤ infDist x t := by
  rcases t.eq_empty_or_nonempty with rfl | ht; · simp
  exact ENNReal.toReal_mono (infEDist_ne_top ht) (setEDist_le_infEDist_of_mem hx)

/-- `setDist s t` is bounded above by `dist x y` for every `x ∈ s` and `y ∈ t`. -/
theorem setDist_le_dist_of_mem (hx : x ∈ s) (hy : y ∈ t) : setDist s t ≤ dist x y := by
  rw [dist_edist, setDist_def]
  exact ENNReal.toReal_mono (edist_ne_top x y) (setEDist_le_edist_of_mem hx hy)

/-- Lower bound characterization for `Metric.setDist` between nonempty sets. -/
theorem le_setDist {r : ℝ} (hs : s.Nonempty) (ht : t.Nonempty) :
    r ≤ setDist s t ↔ ∀ x ∈ s, ∀ y ∈ t, r ≤ dist x y := by
  simp_rw [setDist_def, ← ENNReal.ofReal_le_iff_le_toReal (setEDist_ne_top hs ht), le_setEDist,
    ENNReal.ofReal_le_iff_le_toReal (edist_ne_top _ _), ← dist_edist]

/-- Strict upper bound characterization for `Metric.setDist` between nonempty sets. -/
theorem setDist_lt_iff {r : ℝ} (hs : s.Nonempty) (ht : t.Nonempty) :
    setDist s t < r ↔ ∃ x ∈ s, ∃ y ∈ t, dist x y < r := by simp [← not_le, le_setDist hs ht]

/-- `Metric.setDist` decreases under enlarging subsets when the smaller subsets are nonempty. -/
theorem setDist_le_setDist_of_subset {s₁ s₂ t₁ t₂ : Set α} (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂)
    (hs₁ : s₁.Nonempty) (ht₁ : t₁.Nonempty) : setDist s₂ t₂ ≤ setDist s₁ t₁ :=
  ENNReal.toReal_mono (setEDist_ne_top hs₁ ht₁) (setEDist_anti hs ht)

/-- Intersecting sets have zero `Metric.setDist`. -/
theorem setDist_eq_zero_of_inter_nonempty (h : (s ∩ t).Nonempty) : setDist s t = 0 := by
  obtain ⟨x, hx⟩ := h
  exact le_antisymm ((setDist_le_dist_of_mem hx.1 hx.2).trans_eq (dist_self x)) (setDist_nonneg s t)

/-- Isometries preserve `Metric.setDist`. -/
theorem _root_.Isometry.setDist_image {β : Type*} [PseudoMetricSpace β] {Φ : α → β}
    (hΦ : Isometry Φ) (s t : Set α) : setDist (Φ '' s) (Φ '' t) = setDist s t := by
  simp [setDist_def, hΦ.setEDist_image]

@[simp] theorem _root_.IsometryEquiv.setDist_image {β : Type*} [PseudoMetricSpace β]
    (e : α ≃ᵢ β) (s t : Set α) : setDist (e '' s) (e '' t) = setDist s t :=
  e.isometry.setDist_image s t

/-- Two nonempty compact sets in a pseudometric space attain `Metric.setDist`. -/
theorem _root_.IsCompact.exists_mem_setDist_eq_dist (hs : IsCompact s) (hs_ne : s.Nonempty)
    (ht : IsCompact t) (ht_ne : t.Nonempty) : ∃ x ∈ s, ∃ y ∈ t, setDist s t = dist x y := by
  obtain ⟨x, hx, y, hy, hed⟩ := hs.exists_mem_setEDist_eq_edist hs_ne ht ht_ne
  exact ⟨x, hx, y, hy, by rw [setDist_def, hed, dist_edist]⟩
end SetDistPseudo

section SetDistMetric
variable {α : Type*} [MetricSpace α] {s t : Set α}

/-- Two nonempty compact sets in a metric space have `setDist s t = 0` iff they intersect. -/
theorem setDist_eq_zero_iff_of_isCompact (hs : IsCompact s) (hs_ne : s.Nonempty) (ht : IsCompact t)
    (ht_ne : t.Nonempty) : setDist s t = 0 ↔ (s ∩ t).Nonempty := by
  refine ⟨fun h0 ↦ ?_, setDist_eq_zero_of_inter_nonempty⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hs.exists_mem_setDist_eq_dist hs_ne ht ht_ne
  exact ⟨x, hx, (dist_eq_zero.mp (hxy.symm.trans h0)) ▸ hy⟩

/-- Two nonempty compact sets in a metric space satisfy `0 < setDist s t` iff they are disjoint. -/
theorem setDist_pos_iff_disjoint_of_isCompact (hs : IsCompact s) (hs_ne : s.Nonempty)
    (ht : IsCompact t) (ht_ne : t.Nonempty) : 0 < setDist s t ↔ Disjoint s t := by
  rw [(setDist_nonneg s t).lt_iff_ne', Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty]
  exact not_congr (setDist_eq_zero_iff_of_isCompact hs hs_ne ht ht_ne)
end SetDistMetric

/-! ### 2. Connectedness, Geodesic Convexity, and Separation in Metric Trees -/

section BranchHelpers
variable {T : Type*} [MetricSpace T]

private lemma gromovProduct_eq_zero_iff_mem_metricSegment {z x y : T} :
    gromovProduct z x y = 0 ↔ z ∈ metricSegment T x y := by
  rw [gromovProduct_eq, mem_metricSegment_iff, dist_comm x z]; constructor <;> intro h <;> linarith

private def branchNear (z x : T) : Set T := {w : T | 0 < gromovProduct z x w}

private def branchAway (z x : T) : Set T :=
  ⋃ (v : T) (_ : v ≠ z ∧ gromovProduct z x v ≤ 0), {w : T | 0 < gromovProduct z v w}

private lemma isOpen_branchNear (z x : T) : IsOpen (branchNear z x) := by
  have hcont : Continuous (fun w : T ↦ gromovProduct z x w) := by
    simp_rw [gromovProduct_eq]; fun_prop
  exact isOpen_Ioi.preimage hcont

private lemma isOpen_branchAway (z x : T) : IsOpen (branchAway z x) :=
  isOpen_iUnion fun v ↦ isOpen_iUnion fun _ ↦ isOpen_branchNear z v

private lemma mem_branchNear_self {z x : T} (hxz : x ≠ z) : x ∈ branchNear z x := by
  change 0 < gromovProduct z x x; rw [gromovProduct_self]; exact dist_pos.mpr (Ne.symm hxz)

private lemma mem_branchAway_of_gromovProduct_le_zero {z x w : T} (hwz : w ≠ z)
    (hxw : gromovProduct z x w ≤ 0) : w ∈ branchAway z x := by
  refine Set.mem_iUnion.2 ⟨w, Set.mem_iUnion.2 ⟨⟨hwz, hxw⟩, ?_⟩⟩
  change 0 < gromovProduct z w w; rw [gromovProduct_self]; exact dist_pos.mpr (Ne.symm hwz)

private lemma compl_singleton_subset_branchNear_union_branchAway (z x : T) :
    ({z}ᶜ : Set T) ⊆ branchNear z x ∪ branchAway z x := fun w hw ↦
  if hxw : 0 < gromovProduct z x w then Or.inl hxw
  else Or.inr (mem_branchAway_of_gromovProduct_le_zero hw (not_lt.mp hxw))
end BranchHelpers

section RealTreeConvexity
variable {T : Type*} [MetricSpace T] [IsRealTree T]

private lemma disjoint_branchNear_branchAway (z x : T) :
    Disjoint (branchNear z x) (branchAway z x) := by
  rw [Set.disjoint_left]; intro w hwN hwA
  simp only [branchAway, Set.mem_iUnion, Set.mem_ofPred_eq] at hwA
  rcases hwA with ⟨v, ⟨_, hxv⟩, hvw⟩
  have hgp := IsRealTree.min_le_gromovProduct z x w v; rw [gromovProduct_comm z w v] at hgp
  linarith [lt_min hwN hvw]

private lemma branchAway_subset_gromovProduct_le_zero {z x w : T} (hw : w ∈ branchAway z x) :
    w ≠ z ∧ gromovProduct z x w ≤ 0 := by
  simp only [branchAway, Set.mem_iUnion, Set.mem_ofPred_eq] at hw
  rcases hw with ⟨v, ⟨_, hxv⟩, hvw⟩
  have hgp := IsRealTree.min_le_gromovProduct z x w v; rw [gromovProduct_comm z w v] at hgp
  refine ⟨(dist_pos.mp (hvw.trans_le (gromovProduct_le_dist_right z v w))).symm, ?_⟩
  rcases min_le_iff.mp hgp with h | h; · exact h.trans hxv
  · exact absurd hvw (not_lt.mpr (h.trans hxv))

/-- In a metric tree, `X` is geodesically convex iff it contains `metricSegment T x y` for all
`x, y ∈ X`. -/
theorem IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment {X : Set T} :
    IsGeodesicallyConvex X ↔ ∀ x ∈ X, ∀ y ∈ X, metricSegment T x y ⊆ X := by
  rw [isGeodesicallyConvex_iff]
  refine ⟨fun hX x hx y hy z hz ↦ ?_, fun h γ x y hγ hx hy t ht ↦
    h x hx y hy (hγ.apply_mem_metricSegment ht)⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  rw [← IsRealTree.image_Icc_eq_metricSegment hγ] at hz; rcases hz with ⟨t, ht, rfl⟩
  exact hX hγ hx hy t ht

/-- In a metric tree, a subset `X` is preconnected if and only if it is geodesically convex. -/
theorem IsRealTree.isPreconnected_iff_isGeodesicallyConvex {X : Set T} :
    IsPreconnected X ↔ IsGeodesicallyConvex X := by
  constructor
  · intro hX; rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht; by_contra hz
    set z := γ t
    have hsub : X ⊆ branchNear z x ∪ branchAway z x := fun w hw ↦
      compl_singleton_subset_branchNear_union_branchAway z x fun hm ↦
        hz (Set.mem_singleton_iff.mp hm ▸ hw)
    have hy_away := mem_branchAway_of_gromovProduct_le_zero (by rintro rfl; exact hz hy)
      (gromovProduct_eq_zero_iff_mem_metricSegment.mpr (hγ.apply_mem_metricSegment ht)).le
    rcases hX.subset_or_subset (isOpen_branchNear z x) (isOpen_branchAway z x)
        (disjoint_branchNear_branchAway z x) hsub with hU | hW
    · exact Set.disjoint_left.mp (disjoint_branchNear_branchAway z x) (hU hy) hy_away
    · exact Set.disjoint_left.mp (disjoint_branchNear_branchAway z x)
        (mem_branchNear_self (by rintro rfl; exact hz hx)) (hW hx)
  · intro hX; rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact isPreconnected_empty
    · refine IsPathConnected.isConnected ⟨x₀, hx₀, fun y hy ↦ ?_⟩ |>.isPreconnected
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ y
      exact ⟨⟨⟨fun s ↦ γ s.val, hγ.continuousOn.comp_continuous continuous_subtypeVal fun s ↦
          s.property⟩,
        hγ.source, hγ.target⟩, fun s ↦ isGeodesicallyConvex_iff.mp hX hγ hx₀ hy s.val s.property⟩

/-- In a metric tree, a subset `X` is connected iff it is nonempty and geodesically convex. -/
theorem IsRealTree.isConnected_iff_nonempty_isGeodesicallyConvex {X : Set T} :
    IsConnected X ↔ X.Nonempty ∧ IsGeodesicallyConvex X :=
  ⟨fun h ↦ ⟨h.nonempty, IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp h.isPreconnected⟩,
    fun ⟨hne, hc⟩ ↦ ⟨hne, IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mpr hc⟩⟩

/-- The intersection of two preconnected subsets of a metric tree is preconnected. -/
theorem IsRealTree.isPreconnected_inter {X Y : Set T} (hX : IsPreconnected X)
    (hY : IsPreconnected Y) : IsPreconnected (X ∩ Y) := by
  rw [IsRealTree.isPreconnected_iff_isGeodesicallyConvex] at hX hY ⊢; exact hX.inter hY

/-- An arbitrary indexed intersection of preconnected subsets of a metric tree is preconnected. -/
theorem IsRealTree.isPreconnected_iInter {ι : Sort*} {X : ι → Set T}
    (hX : ∀ i, IsPreconnected (X i)) : IsPreconnected (⋂ i, X i) := by
  simp_rw [IsRealTree.isPreconnected_iff_isGeodesicallyConvex] at hX ⊢
  exact isGeodesicallyConvex_iInter hX

/-- The intersection of two connected subsets of a metric tree is connected when nonempty. -/
theorem IsRealTree.isConnected_inter_of_nonempty {X Y : Set T} (hX : IsConnected X)
    (hY : IsConnected Y) (hne : (X ∩ Y).Nonempty) : IsConnected (X ∩ Y) :=
  ⟨hne, IsRealTree.isPreconnected_inter hX.isPreconnected hY.isPreconnected⟩

/-- An indexed intersection of connected subsets of a metric tree is connected when nonempty. -/
theorem IsRealTree.isConnected_iInter_of_nonempty {ι : Sort*} {X : ι → Set T}
    (hX : ∀ i, IsConnected (X i)) (hne : (⋂ i, X i).Nonempty) : IsConnected (⋂ i, X i) :=
  ⟨hne, IsRealTree.isPreconnected_iInter fun i ↦ (hX i).isPreconnected⟩

/-- Every metric segment `Metric.metricSegment T x y` in a metric tree is compact. -/
theorem IsRealTree.isCompact_metricSegment (x y : T) : IsCompact (metricSegment T x y) := by
  have heq : metricSegment T x y = Set.range (fun s : Set.Icc (0 : ℝ) (dist x y) ↦
      (IsRealTree.metricSegmentIsometryEquiv x y s : T)) := by
    ext z; refine ⟨fun hz ↦ ⟨(IsRealTree.metricSegmentIsometryEquiv x y).symm ⟨z, hz⟩,
      congrArg Subtype.val ((IsRealTree.metricSegmentIsometryEquiv x y).apply_symm_apply ⟨z, hz⟩)⟩,
      fun ⟨s, hs⟩ ↦ hs ▸ (IsRealTree.metricSegmentIsometryEquiv x y s).property⟩
  rw [heq]
  exact isCompact_range
    (continuous_subtypeVal.comp (IsRealTree.metricSegmentIsometryEquiv x y).continuous)

/-- Every metric segment `Metric.metricSegment T x y` in a metric tree is connected. -/
theorem IsRealTree.isConnected_metricSegment (x y : T) : IsConnected (metricSegment T x y) := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  rw [← IsRealTree.image_Icc_eq_metricSegment hγ]
  exact (isConnected_Icc zero_le_one).image γ hγ.continuousOn

/-- Every metric segment `Metric.metricSegment T x y` in a metric tree is geodesically convex. -/
theorem IsRealTree.isGeodesicallyConvex_metricSegment (x y : T) :
    IsGeodesicallyConvex (metricSegment T x y) :=
  IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp
    (IsRealTree.isConnected_metricSegment x y).isPreconnected

/-- In a metric tree, the range of any continuous path from `x` to `y` contains
`Metric.metricSegment T x y`. -/
theorem IsRealTree.metricSegment_subset_range_path {x y : T} (γ : Path x y) :
    metricSegment T x y ⊆ Set.range γ :=
  (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp
      (isConnected_range γ.continuous).isPreconnected)) x ⟨0, γ.source⟩ y ⟨1, γ.target⟩

private lemma branchNear_branchAway_separation {X Y : Set T} (hX : IsPreconnected X)
    (hY : IsPreconnected Y) {x y z : T} (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ metricSegment T x y)
    (hzX : z ∉ X) (hzY : z ∉ Y) : X ⊆ branchNear z x ∧ Y ⊆ branchAway z x := by
  have hX_sub : X ⊆ branchNear z x ∪ branchAway z x := fun w hw ↦
    compl_singleton_subset_branchNear_union_branchAway z x fun hm ↦
      hzX (Set.mem_singleton_iff.mp hm ▸ hw)
  have hY_sub : Y ⊆ branchNear z x ∪ branchAway z x := fun w hw ↦
    compl_singleton_subset_branchNear_union_branchAway z x fun hm ↦
      hzY (Set.mem_singleton_iff.mp hm ▸ hw)
  have hy_away := mem_branchAway_of_gromovProduct_le_zero (by rintro rfl; exact hzY hy)
    (gromovProduct_eq_zero_iff_mem_metricSegment.mpr hz).le
  refine ⟨?_, ?_⟩
  · rcases hX.subset_or_subset (isOpen_branchNear z x) (isOpen_branchAway z x)
        (disjoint_branchNear_branchAway z x) hX_sub with h | h
    · exact h
    · exact absurd (h hx) (Set.disjoint_left.mp (disjoint_branchNear_branchAway z x)
        (mem_branchNear_self (by rintro rfl; exact hzX hx)))
  · rcases hY.subset_or_subset (isOpen_branchNear z x) (isOpen_branchAway z x)
        (disjoint_branchNear_branchAway z x) hY_sub with h | h
    · exact absurd hy_away (Set.disjoint_left.mp (disjoint_branchNear_branchAway z x) (h hy))
    · exact h

private lemma mem_metricSegment_of_branch_pos_le {b r u v : T}
    (hu : 0 < gromovProduct b r u) (hv : gromovProduct b r v ≤ 0) : b ∈ metricSegment T u v := by
  have hgp := IsRealTree.min_le_gromovProduct b r u v
  have huv_le : gromovProduct b u v ≤ 0 := by rcases min_le_iff.mp hgp with h | h <;> linarith
  exact gromovProduct_eq_zero_iff_mem_metricSegment.mp
    (le_antisymm huv_le (gromovProduct_nonneg b u v))

/-- Connected separation in a metric tree: if `X, Y` are preconnected, `x ∈ X`, `y ∈ Y`, and
`z ∈ metricSegment T x y` avoids both `X` and `Y`, then `z ∈ metricSegment T u v` for all
`u ∈ X` and `v ∈ Y`. -/
theorem IsRealTree.mem_metricSegment_of_disjoint_connected {X Y : Set T}
    (hX : IsPreconnected X) (hY : IsPreconnected Y) {x y z : T} (hx : x ∈ X) (hy : y ∈ Y)
    (hz : z ∈ metricSegment T x y) (hzX : z ∉ X) (hzY : z ∉ Y) :
    ∀ u ∈ X, ∀ v ∈ Y, z ∈ metricSegment T u v := by
  obtain ⟨hXU, hYW⟩ := branchNear_branchAway_separation hX hY hx hy hz hzX hzY
  exact fun u hu v hv ↦ mem_metricSegment_of_branch_pos_le (hXU hu)
    (branchAway_subset_gromovProduct_le_zero (hYW hv)).2

/-- Path separation in a metric tree: under `mem_metricSegment_of_disjoint_connected`, every
continuous path from `u ∈ X` to `v ∈ Y` passes through `z`. -/
theorem IsRealTree.mem_range_path_of_disjoint_connected {X Y : Set T}
    (hX : IsPreconnected X) (hY : IsPreconnected Y) {x y z : T} (hx : x ∈ X) (hy : y ∈ Y)
    (hz : z ∈ metricSegment T x y) (hzX : z ∉ X) (hzY : z ∉ Y) {u v : T} (hu : u ∈ X)
    (hv : v ∈ Y) (γ : Path u v) : z ∈ Set.range γ :=
  IsRealTree.metricSegment_subset_range_path γ
    (IsRealTree.mem_metricSegment_of_disjoint_connected hX hY hx hy hz hzX hzY u hu v hv)

/-! ### 3. Closest-Point Projection, Bridges, and Segment Distance Formula -/

private lemma tripod_center_mem_metricSegment {p q x : T} :
    IsRealTree.pointAtDist p x ⟨gromovProduct p q x, gromovProduct_nonneg p q x,
      gromovProduct_le_dist_right p q x⟩ ∈ metricSegment T p q ∧
      dist q (IsRealTree.pointAtDist p x ⟨gromovProduct p q x, gromovProduct_nonneg p q x,
        gromovProduct_le_dist_right p q x⟩) = dist q p - gromovProduct p q x := by
  set s : Set.Icc (0 : ℝ) (dist p x) :=
    ⟨gromovProduct p q x, gromovProduct_nonneg p q x, gromovProduct_le_dist_right p q x⟩
  set m := IsRealTree.pointAtDist p x s
  have hm_px := IsRealTree.pointAtDist_mem_metricSegment p x s
  have hpm := IsRealTree.dist_left_pointAtDist p x s
  have hmx := IsRealTree.dist_pointAtDist_right p x s
  have hqm : dist q m = dist q p - gromovProduct p q x := by
    rcases IsRealTree.metricSegment_subset_union p q x hm_px with hmq | hmq
    · have h1 := mem_metricSegment_iff.mp hmq; linarith [dist_comm q p, dist_comm m q]
    · have h1 := mem_metricSegment_iff.mp hmq; have hgp := gromovProduct_eq p q x
      linarith [dist_comm q m, dist_comm p q]
  exact ⟨mem_metricSegment_iff.mpr (by linarith [dist_comm m q, dist_comm q p]), hqm⟩

/-- In a metric tree, if `p` minimizes `dist z ·` over a preconnected set `X`, then
`p ∈ metricSegment T z x` for all `x ∈ X`. -/
theorem IsRealTree.mem_metricSegment_of_isMinOn {X : Set T} (hX : IsPreconnected X) {z p : T}
    (hp : p ∈ X) (hmin : ∀ x ∈ X, dist z p ≤ dist z x) : ∀ x ∈ X, p ∈ metricSegment T z x := by
  intro x hx
  set s : Set.Icc (0 : ℝ) (dist p x) :=
    ⟨gromovProduct p z x, gromovProduct_nonneg p z x, gromovProduct_le_dist_right p z x⟩
  have hmX : IsRealTree.pointAtDist p x s ∈ X :=
    (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hX))
      p hp x hx (IsRealTree.pointAtDist_mem_metricSegment p x s)
  have hzm := (tripod_center_mem_metricSegment (p := p) (q := z) (x := x)).2
  have hle := hmin _ hmX
  exact gromovProduct_eq_zero_iff_mem_metricSegment.mp
    (le_antisymm (by linarith) (gromovProduct_nonneg p z x))

/-- Existence and uniqueness of the closest point in a nonempty compact connected subset `X` of a
metric tree to any point `z`. -/
theorem IsRealTree.existsUnique_closest_of_isCompact_isConnected {X : Set T}
    (hX_comp : IsCompact X) (hX_conn : IsConnected X) (z : T) :
    ∃! p : T, p ∈ X ∧ ∀ x ∈ X, dist z p ≤ dist z x := by
  obtain ⟨p, hpX, hdp⟩ := hX_comp.exists_infDist_eq_dist hX_conn.nonempty z
  have hmin : ∀ x ∈ X, dist z p ≤ dist z x := fun x hx ↦ hdp ▸ infDist_le_dist_of_mem hx
  have hseg := IsRealTree.mem_metricSegment_of_isMinOn hX_conn.isPreconnected hpX hmin
  refine ⟨p, ⟨hpX, hmin⟩, ?_⟩
  rintro q ⟨hqX, hq_min⟩
  have hpq := mem_metricSegment_iff.mp (hseg q hqX)
  have hdeq : dist z p = dist z q := le_antisymm (hmin q hqX) (hq_min p hpX)
  exact (dist_eq_zero.mp (by linarith)).symm

section ClosestPointAPI
variable {X : Set T} (hX_comp : IsCompact X) (hX_conn : IsConnected X)

/-- Unique closest point in a nonempty compact connected subset `X` of a metric tree to `z`. -/
noncomputable def IsRealTree.closestPoint (z : T) : T :=
  (IsRealTree.existsUnique_closest_of_isCompact_isConnected hX_comp hX_conn z).choose

/-- Definitional unfolding of `Metric.IsRealTree.closestPoint`. -/
theorem IsRealTree.closestPoint_def (z : T) : IsRealTree.closestPoint hX_comp hX_conn z =
    (IsRealTree.existsUnique_closest_of_isCompact_isConnected hX_comp hX_conn z).choose := rfl

/-- `IsRealTree.closestPoint` lies in `X`. -/
theorem IsRealTree.closestPoint_mem (z : T) : IsRealTree.closestPoint hX_comp hX_conn z ∈ X :=
  (IsRealTree.existsUnique_closest_of_isCompact_isConnected hX_comp hX_conn z).choose_spec.1.1

/-- `IsRealTree.closestPoint` minimizes distance to `z` over `X`. -/
theorem IsRealTree.dist_closestPoint_le (z : T) {x : T} (hx : x ∈ X) :
    dist z (IsRealTree.closestPoint hX_comp hX_conn z) ≤ dist z x :=
  (IsRealTree.existsUnique_closest_of_isCompact_isConnected hX_comp hX_conn z).choose_spec.1.2
    x hx

/-- Distance from `z` to `IsRealTree.closestPoint` equals `infDist z X`. -/
theorem IsRealTree.dist_closestPoint_eq_infDist (z : T) :
    dist z (IsRealTree.closestPoint hX_comp hX_conn z) = infDist z X :=
  le_antisymm
    ((le_infDist hX_conn.nonempty).2 fun _ hx ↦
      IsRealTree.dist_closestPoint_le hX_comp hX_conn z hx)
    (infDist_le_dist_of_mem (IsRealTree.closestPoint_mem hX_comp hX_conn z))

/-- `IsRealTree.closestPoint` lies on `metricSegment T z x` for all `x ∈ X`. -/
theorem IsRealTree.closestPoint_mem_metricSegment (z : T) {x : T} (hx : x ∈ X) :
    IsRealTree.closestPoint hX_comp hX_conn z ∈ metricSegment T z x :=
  IsRealTree.mem_metricSegment_of_isMinOn hX_conn.isPreconnected
    (IsRealTree.closestPoint_mem hX_comp hX_conn z)
    (fun _ hw ↦ IsRealTree.dist_closestPoint_le hX_comp hX_conn z hw) x hx

/-- Uniqueness characterization of `IsRealTree.closestPoint`. -/
theorem IsRealTree.eq_closestPoint_of_dist_le {z q : T} (hq : q ∈ X)
    (hmin : ∀ x ∈ X, dist z q ≤ dist z x) : q = IsRealTree.closestPoint hX_comp hX_conn z :=
  (IsRealTree.existsUnique_closest_of_isCompact_isConnected hX_comp hX_conn z).choose_spec.2
    q ⟨hq, hmin⟩

@[simp, grind =] theorem IsRealTree.closestPoint_eq_self {z : T} (hz : z ∈ X) :
    IsRealTree.closestPoint hX_comp hX_conn z = z :=
  (IsRealTree.eq_closestPoint_of_dist_le hX_comp hX_conn hz fun _ _ ↦ by
    rw [dist_self]; exact dist_nonneg).symm
end ClosestPointAPI

private lemma metricSegment_subset_of_bridge_segs {x p q y : T} (hpq : p ≠ q)
    (hp : p ∈ metricSegment T x q) (hq : q ∈ metricSegment T p y) :
    metricSegment T p q ⊆ metricSegment T x y := by
  have h1 := mem_metricSegment_iff.mp hp; have h2 := mem_metricSegment_iff.mp hq
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  have hfour := IsRealTree.four_point_ineq x q y p
  have hsum : dist x p + dist p q + dist q y = dist x y := by
    have htri := dist_triangle4 x p q y
    rcases le_max_iff.mp hfour with h | h
    · linarith [dist_comm q p, dist_comm y p]
    · exfalso; linarith [dist_comm y p, dist_comm q y]
  intro w hw; have hwpq := mem_metricSegment_iff.mp hw; rw [mem_metricSegment_iff]
  linarith [dist_triangle x p w, dist_triangle w q y, dist_triangle x w y]

private lemma isMinOn_of_metricSegment_inter_eq_singleton {X : Set T} (hX : IsPreconnected X)
    {p q : T} (hp : p ∈ X) (hIX : metricSegment T p q ∩ X = {p}) :
    ∀ x ∈ X, p ∈ metricSegment T x q := by
  intro x hx
  set s : Set.Icc (0 : ℝ) (dist p x) :=
    ⟨gromovProduct p q x, gromovProduct_nonneg p q x, gromovProduct_le_dist_right p q x⟩
  have hm_X : IsRealTree.pointAtDist p x s ∈ X :=
    (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hX))
      p hp x hx (IsRealTree.pointAtDist_mem_metricSegment p x s)
  have hmp : IsRealTree.pointAtDist p x s = p := by
    have hmem : IsRealTree.pointAtDist p x s ∈ metricSegment T p q ∩ X :=
      ⟨(tripod_center_mem_metricSegment (p := p) (q := q) (x := x)).1, hm_X⟩
    rwa [hIX, Set.mem_singleton_iff] at hmem
  have hs0 : gromovProduct p q x = 0 := by
    have hdist := IsRealTree.dist_left_pointAtDist p x s; rw [hmp, dist_self] at hdist
    exact hdist.symm
  rw [metricSegment_comm]; exact gromovProduct_eq_zero_iff_mem_metricSegment.mp hs0

private lemma bridge_props_of_inter_eq {X Y : Set T} (hX : IsConnected X) (hY : IsConnected Y)
    (hXY : Disjoint X Y) {p q : T} (hp : p ∈ X) (hq : q ∈ Y)
    (hPX : metricSegment T p q ∩ X = {p}) (hPY : metricSegment T p q ∩ Y = {q}) :
    (∀ x ∈ X, ∀ y ∈ Y, metricSegment T p q ⊆ metricSegment T x y) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ γ : Path x y, metricSegment T p q ⊆ Set.range γ) ∧
      setDist X Y = dist p q ∧ 0 < dist p q := by
  have hpq_ne : p ≠ q := fun h ↦ Set.disjoint_left.mp hXY hp (h ▸ hq)
  have hsub : ∀ x ∈ X, ∀ y ∈ Y, metricSegment T p q ⊆ metricSegment T x y := fun x hx y hy ↦ by
    have hxp := isMinOn_of_metricSegment_inter_eq_singleton hX.isPreconnected hp hPX x hx
    have hPY' : metricSegment T q p ∩ Y = {q} := by rwa [metricSegment_comm]
    have hqy : q ∈ metricSegment T p y := metricSegment_comm y p ▸
      isMinOn_of_metricSegment_inter_eq_singleton hY.isPreconnected hq hPY' y hy
    exact metricSegment_subset_of_bridge_segs hpq_ne hxp hqy
  refine ⟨hsub,
    fun x hx y hy γ ↦ (hsub x hx y hy).trans (IsRealTree.metricSegment_subset_range_path γ),
    le_antisymm (setDist_le_dist_of_mem hp hq)
      ((le_setDist hX.nonempty hY.nonempty).2 fun x hx y hy ↦ ?_), dist_pos.mpr hpq_ne⟩
  have h1 := hsub x hx y hy (left_mem_metricSegment p q)
  have h2 := hsub x hx y hy (right_mem_metricSegment p q)
  rw [IsRealTree.dist_eq_abs_sub_of_mem_metricSegment h1 h2]
  have hm1 := mem_metricSegment_iff.mp h1; have hm2 := mem_metricSegment_iff.mp h2
  have hp0 : 0 ≤ dist x p := dist_nonneg; have hpy0 : 0 ≤ dist p y := dist_nonneg
  have hq0 : 0 ≤ dist x q := dist_nonneg; have hqy0 : 0 ≤ dist q y := dist_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Existence and uniqueness of the bridge `(p, q)` between two nonempty compact connected
disjoint subsets `X, Y` of a metric tree. -/
theorem IsRealTree.existsUnique_bridge {X Y : Set T}
    (hX_comp : IsCompact X) (hX_conn : IsConnected X)
    (hY_comp : IsCompact Y) (hY_conn : IsConnected Y) (hXY : Disjoint X Y) :
    ∃! pq : T × T, pq.1 ∈ X ∧ pq.2 ∈ Y ∧
      metricSegment T pq.1 pq.2 ∩ X = {pq.1} ∧ metricSegment T pq.1 pq.2 ∩ Y = {pq.2} := by
  obtain ⟨p, hpX, q, hqY, hdist⟩ :=
    hX_comp.exists_mem_setDist_eq_dist hX_conn.nonempty hY_comp hY_conn.nonempty
  have hPX : metricSegment T p q ∩ X = {p} := by
    ext w; refine ⟨fun ⟨hw, hwX⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hw_mem := mem_metricSegment_iff.mp hw
      have hle : dist p q ≤ dist w q := hdist ▸ setDist_le_dist_of_mem hwX hqY
      exact Set.mem_singleton_iff.mpr
        (dist_eq_zero.mp (by linarith [dist_nonneg (x := p) (y := w)])).symm
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨left_mem_metricSegment p q, hpX⟩
  have hPY : metricSegment T p q ∩ Y = {q} := by
    ext w; refine ⟨fun ⟨hw, hwY⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hw_mem := mem_metricSegment_iff.mp hw
      have hle : dist p q ≤ dist p w := hdist ▸ setDist_le_dist_of_mem hpX hwY
      exact Set.mem_singleton_iff.mpr
        (dist_eq_zero.mp (by linarith [dist_nonneg (x := w) (y := q)]))
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨right_mem_metricSegment p q, hqY⟩
  refine ⟨(p, q), ⟨hpX, hqY, hPX, hPY⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨hp'X, hq'Y, hP'X, hP'Y⟩
  obtain ⟨hsub', -, -, -⟩ := bridge_props_of_inter_eq hX_conn hY_conn hXY hp'X hq'Y hP'X hP'Y
  exact Prod.ext
    (Set.mem_singleton_iff.mp (hPX ▸ ⟨hsub' p hpX q hqY (left_mem_metricSegment p' q'), hp'X⟩))
    (Set.mem_singleton_iff.mp (hPY ▸ ⟨hsub' p hpX q hqY (right_mem_metricSegment p' q'), hq'Y⟩))

section BridgeAPI
variable {X Y : Set T} (hX_comp : IsCompact X) (hX_conn : IsConnected X)
  (hY_comp : IsCompact Y) (hY_conn : IsConnected Y)

/-- Unique bridge endpoint pair `(p, q)` between compact connected disjoint sets `X, Y`. -/
noncomputable def IsRealTree.bridgeEndpoints (hXY : Disjoint X Y) : T × T :=
  (IsRealTree.existsUnique_bridge hX_comp hX_conn hY_comp hY_conn hXY).choose

/-- Definitional unfolding of `Metric.IsRealTree.bridgeEndpoints`. -/
theorem IsRealTree.bridgeEndpoints_def (hXY : Disjoint X Y) :
    IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY =
      (IsRealTree.existsUnique_bridge hX_comp hX_conn hY_comp hY_conn hXY).choose := rfl

/-- Uniqueness of `IsRealTree.bridgeEndpoints` from the endpoint intersection equations alone. -/
theorem IsRealTree.eq_bridgeEndpoints_of_inter_eq (hXY : Disjoint X Y) {p q : T}
    (hp : p ∈ X) (hq : q ∈ Y) (hPX : metricSegment T p q ∩ X = {p})
    (hPY : metricSegment T p q ∩ Y = {q}) :
    (p, q) = IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY :=
  (IsRealTree.existsUnique_bridge hX_comp hX_conn hY_comp hY_conn hXY).choose_spec.2
    (p, q) ⟨hp, hq, hPX, hPY⟩

/-- The left bridge endpoint belongs to `X`. -/
theorem IsRealTree.bridgeEndpoints_fst_mem (hXY : Disjoint X Y) :
    (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1 ∈ X :=
  (IsRealTree.existsUnique_bridge hX_comp hX_conn hY_comp hY_conn hXY).choose_spec.1.1

/-- The right bridge endpoint belongs to `Y`. -/
theorem IsRealTree.bridgeEndpoints_snd_mem (hXY : Disjoint X Y) :
    (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 ∈ Y :=
  (IsRealTree.existsUnique_bridge hX_comp hX_conn hY_comp hY_conn hXY).choose_spec.1.2.1

/-- The bridge meets `X` only at its left endpoint. -/
theorem IsRealTree.metricSegment_bridgeEndpoints_inter_left (hXY : Disjoint X Y) :
    metricSegment T (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
        (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 ∩ X =
      {(IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1} :=
  (IsRealTree.existsUnique_bridge hX_comp hX_conn hY_comp hY_conn hXY).choose_spec.1.2.2.1

/-- The bridge meets `Y` only at its right endpoint. -/
theorem IsRealTree.metricSegment_bridgeEndpoints_inter_right (hXY : Disjoint X Y) :
    metricSegment T (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
        (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 ∩ Y =
      {(IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2} :=
  (IsRealTree.existsUnique_bridge hX_comp hX_conn hY_comp hY_conn hXY).choose_spec.1.2.2.2

private lemma bridgeEndpoints_props (hXY : Disjoint X Y) :
    let pq := IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY
    (∀ x ∈ X, ∀ y ∈ Y, metricSegment T pq.1 pq.2 ⊆ metricSegment T x y) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ γ : Path x y, metricSegment T pq.1 pq.2 ⊆ Set.range γ) ∧
      setDist X Y = dist pq.1 pq.2 ∧ 0 < dist pq.1 pq.2 :=
  bridge_props_of_inter_eq hX_conn hY_conn hXY
    (IsRealTree.bridgeEndpoints_fst_mem hX_comp hX_conn hY_comp hY_conn hXY)
    (IsRealTree.bridgeEndpoints_snd_mem hX_comp hX_conn hY_comp hY_conn hXY)
    (IsRealTree.metricSegment_bridgeEndpoints_inter_left hX_comp hX_conn hY_comp hY_conn hXY)
    (IsRealTree.metricSegment_bridgeEndpoints_inter_right hX_comp hX_conn hY_comp hY_conn hXY)

/-- Every segment from `X` to `Y` contains the bridge segment. -/
theorem IsRealTree.metricSegment_bridgeEndpoints_subset (hXY : Disjoint X Y)
    {x y : T} (hx : x ∈ X) (hy : y ∈ Y) :
    metricSegment T (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
      (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 ⊆ metricSegment T x y :=
  (bridgeEndpoints_props hX_comp hX_conn hY_comp hY_conn hXY).1 x hx y hy

/-- Every continuous path from `X` to `Y` contains the bridge segment. -/
theorem IsRealTree.metricSegment_bridgeEndpoints_subset_range_path (hXY : Disjoint X Y)
    {x y : T} (hx : x ∈ X) (hy : y ∈ Y) (γ : Path x y) :
    metricSegment T (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
      (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 ⊆ Set.range γ :=
  (bridgeEndpoints_props hX_comp hX_conn hY_comp hY_conn hXY).2.1 x hx y hy γ

/-- `setDist X Y` equals the distance between the bridge endpoints. -/
theorem IsRealTree.setDist_eq_dist_bridgeEndpoints (hXY : Disjoint X Y) :
    setDist X Y =
      dist (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
        (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 :=
  (bridgeEndpoints_props hX_comp hX_conn hY_comp hY_conn hXY).2.2.1

/-- The distance between the bridge endpoints of disjoint compact connected sets is positive. -/
theorem IsRealTree.dist_bridgeEndpoints_pos (hXY : Disjoint X Y) :
    0 < dist (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
      (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 :=
  (bridgeEndpoints_props hX_comp hX_conn hY_comp hY_conn hXY).2.2.2

/-- The bridge segment between compact connected sets `X, Y` (`∅` when they meet). -/
noncomputable def IsRealTree.bridge : Set T := by
  classical
  exact if hXY : Disjoint X Y then
    let pq := IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY
    metricSegment T pq.1 pq.2
  else ∅

/-- Definitional unfolding of `Metric.IsRealTree.bridge`. -/
theorem IsRealTree.bridge_def :
    IsRealTree.bridge hX_comp hX_conn hY_comp hY_conn = by
      classical
      exact if hXY : Disjoint X Y then
        let pq := IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY
        metricSegment T pq.1 pq.2
      else ∅ := rfl

@[simp] theorem IsRealTree.bridge_of_disjoint (hXY : Disjoint X Y) :
    IsRealTree.bridge hX_comp hX_conn hY_comp hY_conn =
      metricSegment T (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).1
        (IsRealTree.bridgeEndpoints hX_comp hX_conn hY_comp hY_conn hXY).2 := by
  classical
  simp [IsRealTree.bridge_def, hXY]

@[simp] theorem IsRealTree.bridge_of_not_disjoint (hXY : ¬ Disjoint X Y) :
    IsRealTree.bridge hX_comp hX_conn hY_comp hY_conn = ∅ := by
  classical
  simp [IsRealTree.bridge_def, hXY]
end BridgeAPI

private lemma mem_bridge_of_branch {A B : Set T}
    (hA_comp : IsCompact A) (hA_conn : IsConnected A)
    (hB_comp : IsCompact B) (hB_conn : IsConnected B) {b r : T}
    (hAU : A ⊆ branchNear b r) (hBW : B ⊆ branchAway b r) :
    b ∈ IsRealTree.bridge hA_comp hA_conn hB_comp hB_conn := by
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun w hwA hwB ↦
    Set.disjoint_left.mp (disjoint_branchNear_branchAway b r) (hAU hwA) (hBW hwB)
  rw [IsRealTree.bridge_of_disjoint hA_comp hA_conn hB_comp hB_conn hAB]
  exact mem_metricSegment_of_branch_pos_le
    (hAU (IsRealTree.bridgeEndpoints_fst_mem hA_comp hA_conn hB_comp hB_conn hAB))
    (branchAway_subset_gromovProduct_le_zero
      (hBW (IsRealTree.bridgeEndpoints_snd_mem hA_comp hA_conn hB_comp hB_conn hAB))).2

/-- Bridge covering property in a metric tree: for nonempty compact connected subsets `X, Y, Z`
with `Disjoint X Z`, the open interior of the bridge `P` between `X` and `Z` is covered by
`Y ∪ P_XY ∪ P_YZ`. -/
theorem IsRealTree.bridge_covering {X Y Z : Set T}
    (hX_comp : IsCompact X) (hX_conn : IsConnected X)
    (hY_comp : IsCompact Y) (hY_conn : IsConnected Y)
    (hZ_comp : IsCompact Z) (hZ_conn : IsConnected Z) (hXZ : Disjoint X Z) :
    IsRealTree.bridge hX_comp hX_conn hZ_comp hZ_conn \
        {(IsRealTree.bridgeEndpoints hX_comp hX_conn hZ_comp hZ_conn hXZ).1,
         (IsRealTree.bridgeEndpoints hX_comp hX_conn hZ_comp hZ_conn hXZ).2} ⊆
      Y ∪ IsRealTree.bridge hX_comp hX_conn hY_comp hY_conn ∪
        IsRealTree.bridge hY_comp hY_conn hZ_comp hZ_conn := by
  rw [IsRealTree.bridge_of_disjoint hX_comp hX_conn hZ_comp hZ_conn hXZ]
  set pq := IsRealTree.bridgeEndpoints hX_comp hX_conn hZ_comp hZ_conn hXZ
  have hp := IsRealTree.bridgeEndpoints_fst_mem hX_comp hX_conn hZ_comp hZ_conn hXZ
  have hq := IsRealTree.bridgeEndpoints_snd_mem hX_comp hX_conn hZ_comp hZ_conn hXZ
  have hPX :=
    IsRealTree.metricSegment_bridgeEndpoints_inter_left hX_comp hX_conn hZ_comp hZ_conn hXZ
  have hPZ :=
    IsRealTree.metricSegment_bridgeEndpoints_inter_right hX_comp hX_conn hZ_comp hZ_conn hXZ
  intro b ⟨hbP, hbpq⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbpq
  by_cases hbY : b ∈ Y; · exact Or.inl (Or.inl hbY)
  have hbX : b ∉ X := fun hbX ↦ hbpq.1 (Set.mem_singleton_iff.mp (hPX ▸ ⟨hbP, hbX⟩))
  have hbZ : b ∉ Z := fun hbZ ↦ hbpq.2 (Set.mem_singleton_iff.mp (hPZ ▸ ⟨hbP, hbZ⟩))
  obtain ⟨hXU, hZW⟩ := branchNear_branchAway_separation
    hX_conn.isPreconnected hZ_conn.isPreconnected hp hq hbP hbX hbZ
  have hY_sub : Y ⊆ branchNear b pq.1 ∪ branchAway b pq.1 := fun w hw ↦
    compl_singleton_subset_branchNear_union_branchAway b pq.1 fun hm ↦
      hbY (Set.mem_singleton_iff.mp hm ▸ hw)
  rcases hY_conn.isPreconnected.subset_or_subset (isOpen_branchNear b pq.1)
      (isOpen_branchAway b pq.1) (disjoint_branchNear_branchAway b pq.1) hY_sub with hYU | hYW
  · exact Or.inr (mem_bridge_of_branch hY_comp hY_conn hZ_comp hZ_conn hYU hZW)
  · exact Or.inl (Or.inr (mem_bridge_of_branch hX_comp hX_conn hY_comp hY_conn hXU hYW))

private lemma dist_pointAtDist_eq_abs {a b : T} (s₁ s₂ : Set.Icc (0 : ℝ) (dist a b)) :
    dist (IsRealTree.pointAtDist a b s₁) (IsRealTree.pointAtDist a b s₂) = |s₁.val - s₂.val| := by
  rw [IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
      (IsRealTree.pointAtDist_mem_metricSegment a b s₁)
      (IsRealTree.pointAtDist_mem_metricSegment a b s₂),
    IsRealTree.dist_left_pointAtDist, IsRealTree.dist_left_pointAtDist]

private lemma infDist_pointAtDist_of_end {X : Set T} (hX_comp : IsCompact X)
    (hX_conn : IsConnected X) {a b : T} {t₁ t₂ t : ℝ} (ht₁_icc : t₁ ∈ Set.Icc 0 (dist a b))
    (ht₂_icc : t₂ ∈ Set.Icc 0 (dist a b)) (ht : t ∈ Set.Icc 0 (dist a b))
    (hmem_iff : ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 (dist a b)),
      IsRealTree.pointAtDist a b ⟨s, hs⟩ ∈ X ↔ s ∈ Set.Icc t₁ t₂)
    (hI : t ∉ Set.Icc t₁ t₂) (ht₁₂ : t₁ ≤ t₂) :
    infDist (IsRealTree.pointAtDist a b ⟨t, ht⟩) X = max (t₁ - t) (max 0 (t - t₂)) := by
  set z := IsRealTree.pointAtDist a b ⟨t, ht⟩
  set p := IsRealTree.closestPoint hX_comp hX_conn z
  have hS_conv := IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (IsRealTree.isGeodesicallyConvex_metricSegment a b)
  have hcoord : ∀ {u : ℝ} (hu : u ∈ Set.Icc 0 (dist a b)),
      IsRealTree.pointAtDist a b ⟨u, hu⟩ ∈ X →
        dist z (IsRealTree.pointAtDist a b ⟨u, hu⟩) = |t - u| ∧
        ∃ s : Set.Icc 0 (dist a b),
          s.val ∈ Set.Icc t₁ t₂ ∧ dist z p = |t - s.val| := fun {u} hu huX ↦ by
    have hp_ab := hS_conv z (IsRealTree.pointAtDist_mem_metricSegment a b ⟨t, ht⟩)
      _ (IsRealTree.pointAtDist_mem_metricSegment a b ⟨u, hu⟩)
      (IsRealTree.closestPoint_mem_metricSegment hX_comp hX_conn z huX)
    have hs_icc : dist a p ∈ Set.Icc 0 (dist a b) := ⟨dist_nonneg, by
      have hm := mem_metricSegment_iff.mp hp_ab; linarith [dist_nonneg (x := p) (y := b)]⟩
    have hp_eq := IsRealTree.eq_pointAtDist_of_mem_metricSegment (s := ⟨dist a p, hs_icc⟩) hp_ab rfl
    refine ⟨dist_pointAtDist_eq_abs ⟨t, ht⟩ ⟨u, hu⟩, ⟨dist a p, hs_icc⟩,
      (hmem_iff (dist a p) hs_icc).1 (hp_eq ▸ IsRealTree.closestPoint_mem hX_comp hX_conn z), ?_⟩
    conv_lhs => dsimp only [p]; rw [hp_eq]
    exact dist_pointAtDist_eq_abs ⟨t, ht⟩ ⟨dist a p, hs_icc⟩
  rw [← IsRealTree.dist_closestPoint_eq_infDist hX_comp hX_conn z]
  rcases lt_or_ge t t₁ with ht₁ | ht₁
  · have hp₁ := (hmem_iff t₁ ht₁_icc).2 ⟨le_rfl, ht₁₂⟩
    obtain ⟨hzu, s, hs_mem, hzp⟩ := hcoord ht₁_icc hp₁
    rw [abs_of_neg (sub_neg.mpr ht₁), neg_sub] at hzu
    rw [abs_of_nonpos (by linarith [hs_mem.1]), neg_sub] at hzp
    rw [max_eq_left (max_le (by linarith) (by linarith))]
    exact le_antisymm (hzu ▸ IsRealTree.dist_closestPoint_le hX_comp hX_conn z hp₁)
      (by linarith [hs_mem.1])
  · have ht₂ : t₂ < t := by by_contra hle; exact hI ⟨ht₁, not_lt.mp hle⟩
    have hp₂ := (hmem_iff t₂ ht₂_icc).2 ⟨ht₁₂, le_rfl⟩
    obtain ⟨hzu, s, hs_mem, hzp⟩ := hcoord ht₂_icc hp₂
    rw [abs_of_pos (sub_pos.mpr ht₂)] at hzu; rw [abs_of_nonneg (by linarith [hs_mem.2])] at hzp
    rw [max_eq_right (by linarith : 0 ≤ t - t₂), max_eq_right (by linarith : t₁ - t ≤ t - t₂)]
    exact le_antisymm (hzu ▸ IsRealTree.dist_closestPoint_le hX_comp hX_conn z hp₂)
      (by linarith [hs_mem.2])

/-- Exact piecewise-linear formula for `infDist · X` along any metric segment `[a, b]` in a
metric tree for a nonempty compact connected subset `X`. -/
theorem IsRealTree.infDist_metricSegment_formula {X : Set T}
    (hX_comp : IsCompact X) (hX_conn : IsConnected X) (a b : T) :
    ∃ (c₀ t₁ t₂ : ℝ), 0 ≤ c₀ ∧ 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ dist a b ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (dist a b)),
        infDist (IsRealTree.pointAtDist a b ⟨t, ht⟩) X =
          c₀ + max (t₁ - t) (max 0 (t - t₂))) ∧
      ((X ∩ metricSegment T a b).Nonempty →
        c₀ = 0 ∧ ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (dist a b)),
          IsRealTree.pointAtDist a b ⟨t, ht⟩ ∈ X ↔ t ∈ Set.Icc t₁ t₂) ∧
      (Disjoint X (metricSegment T a b) → 0 < c₀ ∧ t₁ = t₂) := by
  by_cases hinter : (X ∩ metricSegment T a b).Nonempty
  · let φ : Set.Icc (0 : ℝ) (dist a b) → T := fun s ↦ IsRealTree.pointAtDist a b s
    let J : Set ℝ := Subtype.val '' (φ ⁻¹' X)
    have hJ_comp : IsCompact J := (hX_comp.isClosed.preimage (continuous_subtypeVal.comp
      (IsRealTree.metricSegmentIsometryEquiv a b).continuous)).isCompact.image
      continuous_subtypeVal
    have hJ_ne : J.Nonempty := by
      obtain ⟨w, hwX, hwS⟩ := hinter
      let s := (IsRealTree.metricSegmentIsometryEquiv a b).symm ⟨w, hwS⟩
      have hws : φ s = w := (IsRealTree.coe_metricSegmentIsometryEquiv_apply a b s).symm.trans
        (congrArg Subtype.val
          ((IsRealTree.metricSegmentIsometryEquiv a b).apply_symm_apply ⟨w, hwS⟩))
      exact ⟨s.val, s, by simp [hws, hwX], rfl⟩
    have hJ_iff : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (dist a b)),
        t ∈ J ↔ IsRealTree.pointAtDist a b ⟨t, ht⟩ ∈ X := fun t ht ↦
      ⟨fun ⟨⟨_, _⟩, hsX, rfl⟩ ↦ hsX, fun hx ↦ ⟨⟨t, ht⟩, hx, rfl⟩⟩
    have hJ_conv : ∀ {u v t : ℝ}, u ∈ J → v ∈ J → u ≤ t → t ≤ v → t ∈ J := by
      rintro u v t ⟨⟨u', hu'⟩, huX, rfl⟩ ⟨⟨v', hv'⟩, hvX, rfl⟩ hut htv
      have ht : t ∈ Set.Icc 0 (dist a b) := ⟨hu'.1.trans hut, htv.trans hv'.2⟩
      have hmem : IsRealTree.pointAtDist a b ⟨t, ht⟩ ∈ metricSegment T
          (IsRealTree.pointAtDist a b ⟨u', hu'⟩) (IsRealTree.pointAtDist a b ⟨v', hv'⟩) := by
        rw [mem_metricSegment_iff, dist_pointAtDist_eq_abs, dist_pointAtDist_eq_abs,
          dist_pointAtDist_eq_abs, abs_of_nonpos (sub_nonpos.mpr hut),
          abs_of_nonpos (sub_nonpos.mpr htv), abs_of_nonpos (sub_nonpos.mpr (hut.trans htv))]
        ring
      exact (hJ_iff t ht).2 ((IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
        (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hX_conn.isPreconnected))
        _ huX _ hvX hmem)
    set t₁ : ℝ := sInf J; set t₂ : ℝ := sSup J
    have ht₁J := hJ_comp.isClosed.csInf_mem hJ_ne hJ_comp.bddBelow
    have ht₂J := hJ_comp.isClosed.csSup_mem hJ_ne hJ_comp.bddAbove
    have ht₁_icc : t₁ ∈ Set.Icc 0 (dist a b) := by rcases ht₁J with ⟨⟨s, hs⟩, -, rfl⟩; exact hs
    have ht₂_icc : t₂ ∈ Set.Icc 0 (dist a b) := by rcases ht₂J with ⟨⟨s, hs⟩, -, rfl⟩; exact hs
    have ht₁₂ := csInf_le hJ_comp.bddBelow ht₂J
    have hmem_iff : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (dist a b)),
        IsRealTree.pointAtDist a b ⟨t, ht⟩ ∈ X ↔ t ∈ Set.Icc t₁ t₂ := fun t ht ↦ by
      rw [← hJ_iff t ht]; exact ⟨fun h ↦ ⟨csInf_le hJ_comp.bddBelow h, le_csSup hJ_comp.bddAbove h⟩,
        fun ⟨h1, h2⟩ ↦ hJ_conv ht₁J ht₂J h1 h2⟩
    refine ⟨0, t₁, t₂, le_rfl, ht₁_icc.1, ht₁₂, ht₂_icc.2, fun t ht ↦ ?_,
      fun _ ↦ ⟨rfl, hmem_iff⟩, fun hdisj ↦ absurd hinter (Set.not_nonempty_iff_eq_empty.2
        (Set.disjoint_iff_inter_eq_empty.1 hdisj))⟩
    rw [zero_add]
    by_cases hI : t ∈ Set.Icc t₁ t₂
    · rw [infDist_zero_of_mem ((hmem_iff t ht).2 hI)]
      exact (le_antisymm (max_le (by linarith [hI.1]) (max_le le_rfl (by linarith [hI.2])))
        (le_max_of_le_right (le_max_left _ _))).symm
    · exact infDist_pointAtDist_of_end hX_comp hX_conn ht₁_icc ht₂_icc ht hmem_iff hI ht₁₂
  · have hXS : Disjoint X (metricSegment T a b) :=
      Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hinter)
    have hS_comp := IsRealTree.isCompact_metricSegment a b
    have hS_conn := IsRealTree.isConnected_metricSegment a b
    set pq := IsRealTree.bridgeEndpoints hX_comp hX_conn hS_comp hS_conn hXS
    have hpX := IsRealTree.bridgeEndpoints_fst_mem hX_comp hX_conn hS_comp hS_conn hXS
    have hqS := IsRealTree.bridgeEndpoints_snd_mem hX_comp hX_conn hS_comp hS_conn hXS
    have hpq_pos : 0 < dist pq.1 pq.2 :=
      IsRealTree.dist_bridgeEndpoints_pos hX_comp hX_conn hS_comp hS_conn hXS
    have ht₀_icc : dist a pq.2 ∈ Set.Icc 0 (dist a b) := ⟨dist_nonneg, by
      have hm := mem_metricSegment_iff.mp hqS; linarith [dist_nonneg (x := pq.2) (y := b)]⟩
    have hq_eq :=
      IsRealTree.eq_pointAtDist_of_mem_metricSegment (s := ⟨dist a pq.2, ht₀_icc⟩) hqS rfl
    refine ⟨dist pq.1 pq.2, dist a pq.2, dist a pq.2, hpq_pos.le, ht₀_icc.1, le_rfl, ht₀_icc.2,
      fun t ht ↦ ?_, fun hne ↦ absurd hne (Set.not_nonempty_iff_eq_empty.2
        (Set.disjoint_iff_inter_eq_empty.1 hXS)), fun _ ↦ ⟨hpq_pos, rfl⟩⟩
    set z := IsRealTree.pointAtDist a b ⟨t, ht⟩
    have hzS := IsRealTree.pointAtDist_mem_metricSegment a b ⟨t, ht⟩
    have hqz : dist pq.2 z = max (dist a pq.2 - t) (max 0 (t - dist a pq.2)) := by
      conv_lhs => rw [hq_eq]
      rw [dist_pointAtDist_eq_abs ⟨dist a pq.2, ht₀_icc⟩ ⟨t, ht⟩]
      rcases le_total t (dist a pq.2) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (max_le (sub_nonneg.mpr h) (by linarith))]
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
          max_eq_right (sub_nonneg.mpr h), max_eq_right (by linarith)]
    rw [← hqz]
    refine le_antisymm ((infDist_le_dist_of_mem hpX).trans ((dist_triangle z pq.2 pq.1).trans_eq
      (by rw [dist_comm z pq.2, dist_comm pq.2 pq.1, add_comm])))
      ((le_infDist hX_conn.nonempty).2 fun x hx ↦ ?_)
    have hsub := IsRealTree.metricSegment_bridgeEndpoints_subset
      hX_comp hX_conn hS_comp hS_conn hXS hx hzS
    have hxp := mem_metricSegment_iff.mp (hsub (left_mem_metricSegment pq.1 pq.2))
    have hxq := mem_metricSegment_iff.mp (hsub (right_mem_metricSegment pq.1 pq.2))
    have hpq_eq := IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
      (hsub (left_mem_metricSegment pq.1 pq.2)) (hsub (right_mem_metricSegment pq.1 pq.2))
    have hle_pq : dist x pq.1 ≤ dist x pq.2 := by
      have h1 := mem_metricSegment_iff.mp ((IsRealTree.metricSegment_bridgeEndpoints_subset
        hX_comp hX_conn hS_comp hS_conn hXS hx hqS) (left_mem_metricSegment pq.1 pq.2))
      linarith [dist_nonneg (x := pq.1) (y := pq.2)]
    rw [abs_of_nonpos (sub_nonpos.mpr hle_pq), neg_sub] at hpq_eq; rw [dist_comm z x]
    linarith [dist_nonneg (x := x) (y := pq.1)]
end RealTreeConvexity

/-! ### 4. Positive and Negative Nontrivial Witnesses -/

section Witnesses

private lemma real_abs_add_abs_eq_iff {a b x : ℝ} (hab : a ≤ b) :
    |a - x| + |x - b| = |a - b| ↔ a ≤ x ∧ x ≤ b := by
  rw [abs_of_nonpos (sub_nonpos.mpr hab)]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt; rw [abs_of_pos (sub_pos.mpr hlt)] at h
    linarith [neg_le_abs (x - b)]
  · by_contra hlt; push Not at hlt; rw [abs_of_pos (sub_pos.mpr hlt)] at h
    linarith [neg_le_abs (a - x)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]; ring

private lemma icc_mem_metricSegment_iff {a b x : Set.Icc (0 : ℝ) 1} (hab : a.val ≤ b.val) :
    x ∈ metricSegment (Set.Icc (0 : ℝ) 1) a b ↔ a.val ≤ x.val ∧ x.val ≤ b.val := by
  rw [mem_metricSegment_iff]; change dist a.val x.val + dist x.val b.val = dist a.val b.val ↔ _
  simp only [Real.dist_eq]; exact real_abs_add_abs_eq_iff hab

private lemma icc_left_eq_metricSegment (r : Set.Icc (0 : ℝ) 1) :
    {x : Set.Icc (0 : ℝ) 1 | x.val ≤ r.val} =
      metricSegment (Set.Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩ r := by
  ext x; simp only [Set.mem_ofPred_eq,
    icc_mem_metricSegment_iff (a := ⟨0, le_rfl, zero_le_one⟩) (b := r) r.property.1]
  exact ⟨fun hx ↦ ⟨x.property.1, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

private lemma icc_right_eq_metricSegment (r : Set.Icc (0 : ℝ) 1) :
    {x : Set.Icc (0 : ℝ) 1 | r.val ≤ x.val} =
      metricSegment (Set.Icc (0 : ℝ) 1) r ⟨1, zero_le_one, le_rfl⟩ := by
  ext x; simp only [Set.mem_ofPred_eq,
    icc_mem_metricSegment_iff (a := r) (b := ⟨1, zero_le_one, le_rfl⟩) r.property.2]
  exact ⟨fun hx ↦ ⟨hx, x.property.2⟩, fun ⟨hx, _⟩ ↦ hx⟩

private lemma starTree_center_mem_metricSegment {ι : Type*} {i j : ι} (hij : i ≠ j)
    (r₁ r₂ : Set.Ioc (0 : ℝ) 1) :
    StarTree.center ∈ metricSegment (StarTree ι) (StarTree.spoke i r₁) (StarTree.spoke j r₂) := by
  simp [mem_metricSegment_iff, StarTree.dist_spoke_center, StarTree.dist_center_spoke,
    StarTree.dist_spoke_spoke_ne hij]

private lemma starTree_mem_metricSegment_diff_spoke_mp {ι : Type*} {i j : ι} (hij : i ≠ j)
    (r₁ r₂ : Set.Ioc (0 : ℝ) 1) {z : StarTree ι}
    (hz : z ∈ metricSegment (StarTree ι) (StarTree.spoke i r₁) (StarTree.spoke j r₂)) :
    z = StarTree.center ∨
      (∃ s : Set.Ioc (0 : ℝ) 1, s.val ≤ r₁.val ∧ z = StarTree.spoke i s) ∨
      (∃ s : Set.Ioc (0 : ℝ) 1, s.val ≤ r₂.val ∧ z = StarTree.spoke j s) := by
  rw [mem_metricSegment_iff, StarTree.dist_spoke_spoke_ne hij] at hz
  rcases StarTree.eq_center_or_spoke z with rfl | ⟨k, s, rfl⟩
  · exact Or.inl rfl
  · by_cases hki : k = i
    · subst hki; simp only [StarTree.dist_spoke_spoke_same, StarTree.dist_spoke_spoke_ne hij] at hz
      refine Or.inr (Or.inl ⟨s, ?_, rfl⟩)
      by_contra hlt; push Not at hlt; rw [abs_of_neg
          (sub_neg.mpr hlt)] at hz; linarith [r₁.property.1]
    · by_cases hkj : k = j
      · subst hkj
        simp only [StarTree.dist_spoke_spoke_ne (Ne.symm hki), StarTree.dist_spoke_spoke_same] at hz
        refine Or.inr (Or.inr ⟨s, ?_, rfl⟩)
        by_contra hlt; push Not at hlt; rw [abs_of_pos
            (sub_pos.mpr hlt)] at hz; linarith [r₂.property.1]
      · simp only [StarTree.dist_spoke_spoke_ne (Ne.symm hki), StarTree.dist_spoke_spoke_ne hkj]
          at hz
        exfalso; linarith [s.property.1]

/-- Positive nontrivial witness on `Set.Icc (0 : ℝ) 1`: `[1/4, 3/4]` is nontrivial, compact,
connected, and geodesically convex. -/
theorem isConnected_Icc_subinterval_witness :
    let S : Set (Set.Icc (0 : ℝ) 1) := {x | x.val ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
    Nontrivial S ∧ IsCompact S ∧ IsConnected S ∧ IsGeodesicallyConvex S := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  let S : Set (Set.Icc (0 : ℝ) 1) := {x | x.val ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
  have hS_eq : S = metricSegment (Set.Icc (0 : ℝ) 1) p q := by
    ext x; exact (icc_mem_metricSegment_iff (a := p) (b := q) (by norm_num)).symm
  refine ⟨⟨⟨⟨p, by norm_num [S, p]⟩, ⟨q, by norm_num [S, q]⟩, fun h ↦ ?_⟩⟩, ?_, ?_, ?_⟩
  · have hv := congrArg (fun u : S ↦ u.val.val) h; norm_num [p, q] at hv
  · change IsCompact S; rw [hS_eq]; exact IsRealTree.isCompact_metricSegment p q
  · change IsConnected S; rw [hS_eq]; exact IsRealTree.isConnected_metricSegment p q
  · change IsGeodesicallyConvex S; rw [hS_eq]
    exact IsRealTree.isGeodesicallyConvex_metricSegment p q

/-- Negative nontrivial witness on `Set.Icc (0 : ℝ) 1`: `{0, 1}` is nontrivial, not preconnected,
and not geodesically convex. -/
theorem not_isPreconnected_pair_Icc_zero_one :
    let a : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let b : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let S : Set (Set.Icc (0 : ℝ) 1) := {a, b}
    Nontrivial S ∧ ¬ IsPreconnected S ∧ ¬ IsGeodesicallyConvex S := by
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let S : Set (Set.Icc (0 : ℝ) 1) := {a, b}
  have hnot_conv : ¬ IsGeodesicallyConvex S := fun hconv ↦ by
    have hmem : (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
        metricSegment (Set.Icc (0 : ℝ) 1) a b :=
      (icc_mem_metricSegment_iff (a := a) (b := b) zero_le_one).2 (by norm_num)
    rcases (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp hconv)
        a (Set.mem_insert a {b}) b (Set.mem_insert_of_mem a rfl) hmem with h | h
    · have hv := congrArg Subtype.val h; norm_num [a] at hv
    · have hv := congrArg Subtype.val h; norm_num [b] at hv
  exact ⟨⟨⟨⟨a, Set.mem_insert a {b}⟩, ⟨b, Set.mem_insert_of_mem a rfl⟩, fun h ↦ by
      have hv := congrArg (fun p : S ↦ p.val.val) h; norm_num [a, b] at hv⟩⟩,
    by rwa [IsRealTree.isPreconnected_iff_isGeodesicallyConvex], hnot_conv⟩

/-- Positive bridge and `setDist` witness on `Set.Icc (0 : ℝ) 1`: `[0, 1/4]` and `[3/4, 1]` are
disjoint compact connected subsets with `setDist = 1 / 2 > 0` and bridge endpoints `(1/4, 3/4)`. -/
theorem setDist_Icc_subintervals_bridge_witness :
    let X : Set (Set.Icc (0 : ℝ) 1) := {x | x.val ≤ 1 / 4}
    let Y : Set (Set.Icc (0 : ℝ) 1) := {x | 3 / 4 ≤ x.val}
    ∃ (hXc : IsCompact X) (hXconn : IsConnected X)
      (hYc : IsCompact Y) (hYconn : IsConnected Y) (hXY : Disjoint X Y),
      setDist X Y = 1 / 2 ∧
        IsRealTree.bridgeEndpoints hXc hXconn hYc hYconn hXY =
          (⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  let X : Set (Set.Icc (0 : ℝ) 1) := {x | x.val ≤ 1 / 4}
  let Y : Set (Set.Icc (0 : ℝ) 1) := {x | 3 / 4 ≤ x.val}
  have hXc : IsCompact X := by
    dsimp only [X]; rw [icc_left_eq_metricSegment p]; exact IsRealTree.isCompact_metricSegment _ p
  have hXconn : IsConnected X := by
    dsimp only [X]; rw [icc_left_eq_metricSegment p]; exact IsRealTree.isConnected_metricSegment _ p
  have hYc : IsCompact Y := by
    dsimp only [Y]; rw [icc_right_eq_metricSegment q]; exact IsRealTree.isCompact_metricSegment q _
  have hYconn : IsConnected Y := by
    dsimp only [Y]; rw [icc_right_eq_metricSegment q]
    exact IsRealTree.isConnected_metricSegment q _
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun x hxX hxY ↦ by
    change x.val ≤ 1 / 4 at hxX; change 3 / 4 ≤ x.val at hxY; linarith
  have hPX : metricSegment (Set.Icc (0 : ℝ) 1) p q ∩ X = {p} := by
    ext x; simp only [Set.mem_inter_iff,
      icc_mem_metricSegment_iff (a := p) (b := q) (by norm_num), Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨h1, _⟩, hx⟩ ↦ Subtype.ext (le_antisymm hx h1), fun h ↦ ?_⟩
    rw [h]; exact ⟨⟨le_rfl, by norm_num [p, q]⟩, by norm_num [X, p]⟩
  have hPY : metricSegment (Set.Icc (0 : ℝ) 1) p q ∩ Y = {q} := by
    ext x; simp only [Set.mem_inter_iff,
      icc_mem_metricSegment_iff (a := p) (b := q) (by norm_num), Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨_, h2⟩, hx⟩ ↦ Subtype.ext (le_antisymm h2 hx), fun h ↦ ?_⟩
    rw [h]; exact ⟨⟨by norm_num [p, q], le_rfl⟩, by norm_num [Y, q]⟩
  have hbe := IsRealTree.eq_bridgeEndpoints_of_inter_eq hXc hXconn hYc hYconn hXY
    (by norm_num [X, p]) (by norm_num [Y, q]) hPX hPY
  have hdist : setDist X Y = 1 / 2 := by
    rw [IsRealTree.setDist_eq_dist_bridgeEndpoints hXc hXconn hYc hYconn hXY, ← hbe]
    change dist (1 / 4 : ℝ) (3 / 4) = 1 / 2; norm_num [Real.dist_eq]
  exact ⟨hXc, hXconn, hYc, hYconn, hXY, hdist, hbe.symm⟩

/-- Negative disjointness / zero-distance witness on `Set.Icc (0 : ℝ) 1`: `[0, 3/4]` and
`[1/4, 1]` overlap, so they are not disjoint and have `setDist = 0`. -/
theorem setDist_Icc_overlapping_eq_zero_witness :
    let X : Set (Set.Icc (0 : ℝ) 1) := {x | x.val ≤ 3 / 4}
    let Y : Set (Set.Icc (0 : ℝ) 1) := {x | 1 / 4 ≤ x.val}
    IsCompact X ∧ IsConnected X ∧ IsCompact Y ∧ IsConnected Y ∧ ¬ Disjoint X Y ∧
      setDist X Y = 0 := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let X : Set (Set.Icc (0 : ℝ) 1) := {x | x.val ≤ 3 / 4}
  let Y : Set (Set.Icc (0 : ℝ) 1) := {x | 1 / 4 ≤ x.val}
  have hinter : (X ∩ Y).Nonempty :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num [X], by norm_num [Y]⟩
  exact ⟨icc_left_eq_metricSegment p ▸ IsRealTree.isCompact_metricSegment _ p,
    icc_left_eq_metricSegment p ▸ IsRealTree.isConnected_metricSegment _ p,
    icc_right_eq_metricSegment q ▸ IsRealTree.isCompact_metricSegment q _,
    icc_right_eq_metricSegment q ▸ IsRealTree.isConnected_metricSegment q _,
    Set.not_disjoint_iff_nonempty_inter.mpr hinter, setDist_eq_zero_of_inter_nonempty hinter⟩

/-- Positive nontrivial convexity witness on `Metric.StarTree (Fin 3)`: a branching tripod
subtree spanning all three spokes up to radius `1 / 2` is nontrivial, compact, connected, and
geodesically convex. -/
theorem isConnected_starTree_tripod_witness :
    let r : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let S : Set (StarTree (Fin 3)) :=
      metricSegment (StarTree (Fin 3)) (StarTree.spoke 0 r) (StarTree.spoke 1 r) ∪
        metricSegment (StarTree (Fin 3)) StarTree.center (StarTree.spoke 2 r)
    Nontrivial S ∧ IsCompact S ∧ IsConnected S ∧ IsGeodesicallyConvex S := by
  let r : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hc1 := starTree_center_mem_metricSegment (by decide : (0 : Fin 3) ≠ 1) r r
  have hconn := (IsRealTree.isConnected_metricSegment
      (StarTree.spoke (0 : Fin 3) r) (StarTree.spoke 1 r)).union
    ⟨StarTree.center, hc1, left_mem_metricSegment _ _⟩
    (IsRealTree.isConnected_metricSegment StarTree.center (StarTree.spoke (2 : Fin 3) r))
  exact ⟨⟨⟨⟨_, Or.inl (left_mem_metricSegment _ _)⟩, ⟨_, Or.inl (right_mem_metricSegment _ _)⟩,
      fun h ↦ by
        have heq := congrArg Subtype.val h
        simp only [StarTree.spoke_inj] at heq; exact absurd heq.1 (by decide)⟩⟩,
    (IsRealTree.isCompact_metricSegment _ _).union (IsRealTree.isCompact_metricSegment _ _),
    hconn, IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hconn.isPreconnected⟩

/-- Negative nontrivial witness on `Metric.StarTree (Fin 3)`: a two-point set on distinct spokes
is nontrivial, not preconnected, and not geodesically convex. -/
theorem not_isPreconnected_starTree_pair_witness :
    let r : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
    let S : Set (StarTree (Fin 3)) := {StarTree.spoke 0 r, StarTree.spoke 1 r}
    Nontrivial S ∧ ¬ IsPreconnected S ∧ ¬ IsGeodesicallyConvex S := by
  let r : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  let S : Set (StarTree (Fin 3)) := {StarTree.spoke 0 r, StarTree.spoke 1 r}
  have hnot_conv : ¬ IsGeodesicallyConvex S := fun hconv ↦ by
    have hc := starTree_center_mem_metricSegment (by decide : (0 : Fin 3) ≠ 1) r r
    rcases (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp hconv)
        (StarTree.spoke 0 r) (Set.mem_insert _ _)
        (StarTree.spoke 1 r) (Set.mem_insert_of_mem _ rfl) hc with h | h
    · exact StarTree.center_ne_spoke 0 r h
    · exact StarTree.center_ne_spoke 1 r (Set.mem_singleton_iff.mp h)
  exact ⟨⟨⟨⟨_, Set.mem_insert _ _⟩, ⟨_, Set.mem_insert_of_mem _ rfl⟩, fun h ↦ by
      have heq := congrArg Subtype.val h
      simp only [StarTree.spoke_inj] at heq; exact absurd heq.1 (by decide)⟩⟩,
    by rwa [IsRealTree.isPreconnected_iff_isGeodesicallyConvex], hnot_conv⟩

/-- Positive bridge and `setDist` witness on `Metric.StarTree (Fin 3)`: a segment `[1/2, 1]` on
spoke `0` and a branching V-subtree spanning spokes `1` and `2` up to `1/2` are disjoint with
`setDist = 1 / 2 > 0` and bridge endpoints `(spoke 0 (1/2), center)`. -/
theorem setDist_starTree_bridge_witness :
    let rHalf : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let rOne : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
    let X : Set (StarTree (Fin 3)) :=
      metricSegment (StarTree (Fin 3)) (StarTree.spoke 0 rHalf) (StarTree.spoke 0 rOne)
    let Y : Set (StarTree (Fin 3)) :=
      metricSegment (StarTree (Fin 3)) (StarTree.spoke 1 rHalf) (StarTree.spoke 2 rHalf)
    ∃ (hXc : IsCompact X) (hXconn : IsConnected X)
      (hYc : IsCompact Y) (hYconn : IsConnected Y) (hXY : Disjoint X Y),
      setDist X Y = 1 / 2 ∧
        IsRealTree.bridgeEndpoints hXc hXconn hYc hYconn hXY =
          (StarTree.spoke 0 rHalf, StarTree.center) := by
  let rHalf : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let rOne : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  let X : Set (StarTree (Fin 3)) :=
    metricSegment (StarTree (Fin 3)) (StarTree.spoke 0 rHalf) (StarTree.spoke 0 rOne)
  let Y : Set (StarTree (Fin 3)) :=
    metricSegment (StarTree (Fin 3)) (StarTree.spoke 1 rHalf) (StarTree.spoke 2 rHalf)
  have hXc := IsRealTree.isCompact_metricSegment
    (StarTree.spoke (0 : Fin 3) rHalf) (StarTree.spoke 0 rOne)
  have hXconn := IsRealTree.isConnected_metricSegment
    (StarTree.spoke (0 : Fin 3) rHalf) (StarTree.spoke 0 rOne)
  have hYc := IsRealTree.isCompact_metricSegment
    (StarTree.spoke (1 : Fin 3) rHalf) (StarTree.spoke 2 rHalf)
  have hYconn := IsRealTree.isConnected_metricSegment
    (StarTree.spoke (1 : Fin 3) rHalf) (StarTree.spoke 2 rHalf)
  have hX_mem : ∀ {z : StarTree (Fin 3)}, z ∈ X →
      ∃ s : Set.Ioc (0 : ℝ) 1, 1 / 2 ≤ s.val ∧ z = StarTree.spoke 0 s := fun {z} hz ↦ by
    rw [mem_metricSegment_iff, StarTree.dist_spoke_spoke_same,
      abs_of_nonpos (by norm_num [rHalf, rOne])] at hz
    rcases StarTree.eq_center_or_spoke z with rfl | ⟨j, s, rfl⟩
    · simp only [StarTree.dist_spoke_center, StarTree.dist_center_spoke] at hz
      exfalso; linarith [rHalf.property.1]
    · by_cases hij : (0 : Fin 3) = j
      · subst hij; simp only [StarTree.dist_spoke_spoke_same] at hz; refine ⟨s, ?_, rfl⟩
        by_contra hlt; push Not at hlt; rw [abs_of_pos (sub_pos.mpr hlt)] at hz
        linarith [neg_le_abs (s.val - rOne.val)]
      · simp only [StarTree.dist_spoke_spoke_ne hij, StarTree.dist_spoke_spoke_ne (Ne.symm hij)]
          at hz
        exfalso; linarith [rHalf.property.1, s.property.1]
  have hY_mem : ∀ {z : StarTree (Fin 3)}, z ∈ Y →
      z = StarTree.center ∨ (∃ s : Set.Ioc (0 : ℝ) 1, s.val ≤ 1 / 2 ∧ z = StarTree.spoke 1 s) ∨
        (∃ s : Set.Ioc (0 : ℝ) 1, s.val ≤ 1 / 2 ∧ z = StarTree.spoke 2 s) := fun hz ↦
    starTree_mem_metricSegment_diff_spoke_mp (by decide : (1 : Fin 3) ≠ 2) rHalf rHalf hz
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun z hzX hzY ↦ by
    obtain ⟨s, -, rfl⟩ := hX_mem hzX
    rcases hY_mem hzY with h | ⟨_, -, h⟩ | ⟨_, -, h⟩
    · exact StarTree.spoke_ne_center 0 s h
    · exact absurd (StarTree.spoke_inj.mp h).1 (by decide)
    · exact absurd (StarTree.spoke_inj.mp h).1 (by decide)
  have hqY := starTree_center_mem_metricSegment (by decide : (1 : Fin 3) ≠ 2) rHalf rHalf
  have hPX : metricSegment (StarTree (Fin 3)) (StarTree.spoke (0 : Fin 3) rHalf) StarTree.center ∩
      X = {StarTree.spoke 0 rHalf} := by
    ext z; refine ⟨fun ⟨hzP, hzX⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨s, hs_ge, rfl⟩ := hX_mem hzX
      rw [metricSegment_comm, mem_metricSegment_iff, StarTree.dist_center_spoke,
        StarTree.dist_center_spoke, StarTree.dist_spoke_spoke_same] at hzP
      have hs_le : s.val ≤ 1 / 2 := by
        by_contra hlt; push Not at hlt; rw [abs_of_pos (sub_pos.mpr hlt)] at hzP
        linarith [rHalf.property.1]
      have hseq : s = rHalf := Subtype.ext (le_antisymm hs_le hs_ge)
      rw [hseq]; rfl
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨left_mem_metricSegment _ _, left_mem_metricSegment _ _⟩
  have hPY : metricSegment (StarTree (Fin 3)) (StarTree.spoke (0 : Fin 3) rHalf) StarTree.center ∩
      Y = {StarTree.center} := by
    ext z; refine ⟨fun ⟨hzP, hzY⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hY_mem hzY with rfl | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
      · rfl
      · exfalso; rw [metricSegment_comm, mem_metricSegment_iff, StarTree.dist_center_spoke,
          StarTree.dist_center_spoke, StarTree.dist_spoke_spoke_ne (by decide : (1 : Fin 3) ≠ 0)]
          at hzP; linarith [s.property.1]
      · exfalso; rw [metricSegment_comm, mem_metricSegment_iff, StarTree.dist_center_spoke,
          StarTree.dist_center_spoke, StarTree.dist_spoke_spoke_ne (by decide : (2 : Fin 3) ≠ 0)]
          at hzP; linarith [s.property.1]
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨right_mem_metricSegment _ _, hqY⟩
  have hbe := IsRealTree.eq_bridgeEndpoints_of_inter_eq hXc hXconn hYc hYconn hXY
    (left_mem_metricSegment _ _) hqY hPX hPY
  have hdist : setDist X Y = 1 / 2 := by
    rw [IsRealTree.setDist_eq_dist_bridgeEndpoints hXc hXconn hYc hYconn hXY, ← hbe,
      StarTree.dist_spoke_center]
  exact ⟨hXc, hXconn, hYc, hYconn, hXY, hdist, hbe.symm⟩

/-- Negative disjointness / zero-distance witness on `Metric.StarTree (Fin 3)`: two branching
subtrees meeting at `StarTree.center` are not disjoint and have `setDist = 0`. -/
theorem setDist_starTree_overlapping_eq_zero_witness :
    let r : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Set (StarTree (Fin 3)) :=
      metricSegment (StarTree (Fin 3)) (StarTree.spoke 0 r) (StarTree.spoke 1 r)
    let Y : Set (StarTree (Fin 3)) :=
      metricSegment (StarTree (Fin 3)) (StarTree.spoke 1 r) (StarTree.spoke 2 r)
    IsCompact X ∧ IsConnected X ∧ IsCompact Y ∧ IsConnected Y ∧ ¬ Disjoint X Y ∧
      setDist X Y = 0 := by
  let r : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hinter : (metricSegment (StarTree (Fin 3)) (StarTree.spoke 0 r) (StarTree.spoke 1 r) ∩
      metricSegment (StarTree (Fin 3)) (StarTree.spoke 1 r) (StarTree.spoke 2 r)).Nonempty :=
    ⟨StarTree.center, starTree_center_mem_metricSegment (by decide : (0 : Fin 3) ≠ 1) r r,
      starTree_center_mem_metricSegment (by decide : (1 : Fin 3) ≠ 2) r r⟩
  exact ⟨IsRealTree.isCompact_metricSegment _ _, IsRealTree.isConnected_metricSegment _ _,
    IsRealTree.isCompact_metricSegment _ _, IsRealTree.isConnected_metricSegment _ _,
    Set.not_disjoint_iff_nonempty_inter.mpr hinter, setDist_eq_zero_of_inter_nonempty hinter⟩

end Witnesses

end Metric
