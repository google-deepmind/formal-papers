module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.MetricSpace.Thickening

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.GridSeparation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Zorn
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.FilledHull
import TauCeti.Topology.Frontier

/-!
# Whyburn Separating Domains and Dyadic Frontier Stratification

Constructs the simply connected separating domain with connected frontier and local dyadic segment
stratification for Whyburn's planar separation theorem (G. T. Whyburn, *Topological Analysis*,
Princeton University Press, 1964, Chapter II, p. 34) under standard Lean axioms.

## Main declarations

- `PlanarSeparation.dyadicHSeg`, `PlanarSeparation.dyadicVSeg`,
  `PlanarSeparation.isConnected_compl_of_isCompact_of_isTotallyDisconnected`
- `PlanarSeparation.isConnected_frontier_of_isOpen_of_compl_closure`,
  `PlanarSeparation.isSimplyConnected_of_isOpen_of_isConnected_compl_closure`,
  `PlanarSeparation.exists_whyburnDomain`

## References

* Subhash Chandra, *Some topological properties and bi-Lipschitz equivalence of graph-directed
  attractors*, arXiv:2605.19097 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PlanarSeparation

open Bornology Complex Function Metric Set Topology TauCeti

/-- Closed horizontal dyadic grid segment at scale $2^{-m}$ from $p \in \mathbb{Z}^2$. -/
noncomputable def dyadicHSeg (m : ℕ) (p : ℤ × ℤ) : Set ℂ :=
  segment ℝ ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩
    ⟨((p.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩

/-- Explicit unfolding of `PlanarSeparation.dyadicHSeg`. -/
theorem dyadicHSeg_def (m : ℕ) (p : ℤ × ℤ) :
    dyadicHSeg m p = segment ℝ ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩
      ⟨((p.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩ := by rfl

/-- Coordinate characterization of membership in `PlanarSeparation.dyadicHSeg`. -/
@[simp, grind =]
theorem mem_dyadicHSeg_iff {m : ℕ} {p : ℤ × ℤ} {z : ℂ} :
    z ∈ dyadicHSeg m p ↔
      ((p.1 : ℝ) * (2⁻¹ : ℝ) ^ m ≤ z.re ∧ z.re ≤ ((p.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m) ∧
      z.im = (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m := by
  have hle : (p.1 : ℝ) * (2⁻¹ : ℝ) ^ m ≤ ((p.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m := by
    push_cast; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]
  rw [dyadicHSeg_def, Complex.segment_eq_reProdIm_of_im_eq
      (u := ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩)
      (v := ⟨((p.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩) rfl,
    Set.uIcc_of_le hle, mem_reProdIm, mem_Icc, mem_singleton_iff]

/-- Closed vertical dyadic grid segment at scale $2^{-m}$ from $p \in \mathbb{Z}^2$. -/
noncomputable def dyadicVSeg (m : ℕ) (p : ℤ × ℤ) : Set ℂ :=
  segment ℝ ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩
    ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, ((p.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m⟩

/-- Explicit unfolding of `PlanarSeparation.dyadicVSeg`. -/
theorem dyadicVSeg_def (m : ℕ) (p : ℤ × ℤ) :
    dyadicVSeg m p = segment ℝ ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩
      ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, ((p.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m⟩ := by rfl

/-- Coordinate characterization of membership in `PlanarSeparation.dyadicVSeg`. -/
@[simp, grind =]
theorem mem_dyadicVSeg_iff {m : ℕ} {p : ℤ × ℤ} {z : ℂ} :
    z ∈ dyadicVSeg m p ↔
      z.re = (p.1 : ℝ) * (2⁻¹ : ℝ) ^ m ∧
      ((p.2 : ℝ) * (2⁻¹ : ℝ) ^ m ≤ z.im ∧ z.im ≤ ((p.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m) := by
  have hle : (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m ≤ ((p.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m := by
    push_cast; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]
  rw [dyadicVSeg_def, Complex.segment_eq_reProdIm_of_re_eq
      (u := ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m⟩)
      (v := ⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m, ((p.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m⟩) rfl,
    Set.uIcc_of_le hle, mem_reProdIm, mem_singleton_iff, mem_Icc]

private noncomputable def dyadicCell (m : ℕ) (c : ℤ × ℤ) : Set ℂ :=
  Icc ((c.1 : ℝ) * (2⁻¹ : ℝ) ^ m) (((c.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m) ×ℂ
    Icc ((c.2 : ℝ) * (2⁻¹ : ℝ) ^ m) (((c.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m)

private lemma mem_dyadicCell_iff {m : ℕ} {c : ℤ × ℤ} {z : ℂ} :
    z ∈ dyadicCell m c ↔
      ((c.1 : ℝ) * (2⁻¹ : ℝ) ^ m ≤ z.re ∧ z.re ≤ ((c.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m) ∧
      ((c.2 : ℝ) * (2⁻¹ : ℝ) ^ m ≤ z.im ∧ z.im ≤ ((c.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m) := by
  simp only [dyadicCell, mem_reProdIm, mem_Icc]

private lemma mem_dyadicCell_floor (m : ℕ) (z : ℂ) :
    z ∈ dyadicCell m (⌊z.re / (2⁻¹ : ℝ) ^ m⌋, ⌊z.im / (2⁻¹ : ℝ) ^ m⌋) := by
  have hs : (0 : ℝ) < (2⁻¹ : ℝ) ^ m := by positivity
  refine mem_dyadicCell_iff.mpr ⟨⟨(le_div_iff₀ hs).mp (Int.floor_le _), ?_⟩,
    ⟨(le_div_iff₀ hs).mp (Int.floor_le _), ?_⟩⟩ <;>
    (push_cast; exact (div_le_iff₀ hs).mp (Int.lt_floor_add_one _).le)

private lemma dist_le_two_scale_of_mem_dyadicCell {m : ℕ} {c : ℤ × ℤ} {z w : ℂ}
    (hz : z ∈ dyadicCell m c) (hw : w ∈ dyadicCell m c) : dist z w ≤ 2 * (2⁻¹ : ℝ) ^ m := by
  rw [mem_dyadicCell_iff] at hz hw; push_cast at hz hw
  have htri := Complex.norm_le_abs_re_add_abs_im (z - w)
  rw [Complex.dist_eq]; simp only [Complex.sub_re, Complex.sub_im] at htri
  linarith [abs_le.mpr ⟨show -(2⁻¹ : ℝ) ^ m ≤ z.re - w.re by linarith, by linarith⟩,
    abs_le.mpr ⟨show -(2⁻¹ : ℝ) ^ m ≤ z.im - w.im by linarith, by linarith⟩]

private noncomputable def cellSides (m : ℕ) (c : ℤ × ℤ) : Finset (Set ℂ) :=
  {dyadicHSeg m c, dyadicHSeg m (c.1, c.2 + 1), dyadicVSeg m c, dyadicVSeg m (c.1 + 1, c.2)}

private lemma frontier_dyadicCell_subset_cellSides (m : ℕ) (c : ℤ × ℤ) :
    frontier (dyadicCell m c) ⊆ ⋃ s ∈ cellSides m c, s := fun z hz ↦ by
  have hzc : z ∈ dyadicCell m c :=
    (isCompact_Icc.reProdIm isCompact_Icc).isClosed.frontier_subset hz
  rw [mem_dyadicCell_iff] at hzc; by_contra hnot
  have hmem : ∀ s ∈ cellSides m c, z ∉ s := fun s hs hzs ↦ hnot (mem_iUnion₂.mpr ⟨s, hs, hzs⟩)
  refine hz.2 (mem_interior.mpr ⟨Ioo ((c.1 : ℝ) * (2⁻¹ : ℝ) ^ m)
      (((c.1 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m) ×ℂ
      Ioo ((c.2 : ℝ) * (2⁻¹ : ℝ) ^ m) (((c.2 + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m),
    fun _ hw ↦ mem_dyadicCell_iff.mpr ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩,
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im),
    ⟨lt_of_le_of_ne hzc.1.1 fun h ↦ hmem (dyadicVSeg m c) (by simp [cellSides])
      (mem_dyadicVSeg_iff.mpr ⟨h.symm, hzc.2⟩), lt_of_le_of_ne hzc.1.2 fun h ↦
      hmem (dyadicVSeg m (c.1 + 1, c.2)) (by simp [cellSides])
      (mem_dyadicVSeg_iff.mpr ⟨h, hzc.2⟩)⟩,
    ⟨lt_of_le_of_ne hzc.2.1 fun h ↦ hmem (dyadicHSeg m c) (by simp [cellSides])
      (mem_dyadicHSeg_iff.mpr ⟨hzc.1, h.symm⟩), lt_of_le_of_ne hzc.2.2 fun h ↦
      hmem (dyadicHSeg m (c.1, c.2 + 1)) (by simp [cellSides])
      (mem_dyadicHSeg_iff.mpr ⟨hzc.1, h⟩)⟩⟩)

private lemma finite_dyadicCell_inter_of_isBounded (m : ℕ) (S : Set ℂ) (hS : IsBounded S) :
    {c : ℤ × ℤ | (dyadicCell m c ∩ S).Nonempty}.Finite := by
  have hs : (0 : ℝ) < (2⁻¹ : ℝ) ^ m := by positivity
  obtain ⟨R, _, hR⟩ := hS.subset_ball_lt 0 0
  let M : ℤ := ⌈R / (2⁻¹ : ℝ) ^ m⌉ + 2
  refine ((finite_Icc (-M) M).prod (finite_Icc (-M) M)).subset fun c ⟨w, hwc, hwS⟩ ↦ ?_
  rw [mem_dyadicCell_iff] at hwc
  have hwR : ‖w‖ < R := by simpa [Complex.dist_eq] using hR hwS
  have hbd : ∀ (k : ℤ) (y : ℝ), (k : ℝ) * (2⁻¹ : ℝ) ^ m ≤ y →
      y ≤ ((k + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ m → |y| < R → k ∈ Icc (-M) M := fun k y hk1 hk2 hy ↦ by
    push_cast at hk2
    have h1 := (le_div_iff₀ hs).mpr (hk1.trans (le_of_abs_le hy.le))
    have h2 : -(R / (2⁻¹ : ℝ) ^ m) ≤ (k : ℝ) + 1 := by
      simpa [neg_div] using (div_le_iff₀ hs).mpr ((neg_le_of_abs_le hy.le).trans hk2)
    have hceil := Int.le_ceil (R / (2⁻¹ : ℝ) ^ m)
    exact ⟨by exact_mod_cast (show (-M : ℝ) ≤ k by push_cast [M]; linarith),
      by exact_mod_cast (show (k : ℝ) ≤ M by push_cast [M]; linarith)⟩
  exact ⟨hbd c.1 w.re hwc.1.1 hwc.1.2 (lt_of_le_of_lt (Complex.abs_re_le_norm w) hwR),
    hbd c.2 w.im hwc.2.1 hwc.2.2 (lt_of_le_of_lt (Complex.abs_im_le_norm w) hwR)⟩

private lemma one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num

private lemma exists_min_of_finite_subset_chain {α : Type*} {c t : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (ht_fin : t.Finite) (hne : t.Nonempty) (hsub : t ⊆ c) :
    ∃ m ∈ t, ∀ s ∈ t, m ⊆ s := by
  induction t, ht_fin using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert a t _ _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · exact ⟨a, mem_insert a ∅, fun s hs ↦ by simp_all⟩
    · obtain ⟨m, hmt, hm_le⟩ := ih ht_ne ((subset_insert a t).trans hsub)
      rcases hc.total (hsub (mem_insert a t)) (hsub (mem_insert_of_mem a hmt)) with ham | hma
      · exact ⟨a, mem_insert a t, fun s hs ↦ (mem_insert_iff.mp hs).elim
          (fun h ↦ h ▸ subset_rfl) fun hst ↦ ham.trans (hm_le s hst)⟩
      · exact ⟨m, mem_insert_of_mem a hmt, fun s hs ↦ (mem_insert_iff.mp hs).elim
          (fun h ↦ h ▸ hma) (hm_le s)⟩

/-- The complement in $\mathbb{C}$ of a compact totally disconnected set is connected. -/
theorem isConnected_compl_of_isCompact_of_isTotallyDisconnected {K : Set ℂ}
    (hK : IsCompact K) (htd : IsTotallyDisconnected K) : IsConnected Kᶜ := by
  classical
  obtain ⟨p, hpH⟩ := nonempty_compl_filledHull hK.isBounded
  have hp : p ∈ Kᶜ := fun h ↦ hpH (subset_filledHull h)
  suffices hconn_all : ∀ q ∈ Kᶜ, q ∈ connectedComponentIn Kᶜ p from
    Subset.antisymm hconn_all (connectedComponentIn_subset Kᶜ p) ▸
      isConnected_connectedComponentIn_iff.mpr hp
  intro q hq; by_contra hq_not
  let S : Set (Set ℂ) := {L | L ⊆ K ∧ IsClosed L ∧ q ∉ connectedComponentIn Lᶜ p}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hc_ch ⟨s₀, hs₀⟩
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hs₀).trans (hcS hs₀).1,
      isClosed_sInter fun s hs ↦ (hcS hs).2.1, fun hq_mem ↦ ?_⟩, fun s ↦ sInter_subset_of_mem⟩
    obtain ⟨γ, hγ⟩ := (isClosed_sInter fun s hs ↦ (hcS hs).2.1).isOpen_compl
      |>.joinedIn_of_mem_connectedComponentIn hq_mem
    obtain ⟨F, hFc, hF_fin, hFcov⟩ := (isCompact_range γ.continuous).elim_finite_subcover_image
      (fun s hs ↦ (hcS hs).2.1.isOpen_compl) fun _ ⟨t, ht⟩ ↦
        ht ▸ by simpa [compl_sInter] using connectedComponentIn_subset _ _ (hγ t)
    have hFne : F.Nonempty := ne_empty_iff_nonempty.mp fun hFemp ↦ by
      simpa [hFemp] using hFcov (mem_range_self (0 : unitInterval))
    obtain ⟨m, hmF, hm_min⟩ := exists_min_of_finite_subset_chain hc_ch hF_fin hFne hFc
    have hγ_mc : range γ ⊆ mᶜ := fun z hz hzm ↦ by
      obtain ⟨s, hsF, hzs⟩ := mem_iUnion₂.mp (hFcov hz); exact hzs (hm_min s hsF hzm)
    exact (hcS (hFc hmF)).2.2 ((isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ hγ_mc ⟨1, γ.target⟩)
  obtain ⟨L, hLK, hL_min⟩ := zorn_superset_nonempty S hchain K ⟨subset_rfl, hK.isClosed, hq_not⟩
  have hL_S : L ∈ S := hL_min.prop
  rcases L.eq_empty_or_nonempty with rfl | ⟨x, hxL⟩
  · exact hL_S.2.2 (by rw [compl_empty, connectedComponentIn_univ]; exact
      isPreconnected_univ.subset_connectedComponent (mem_univ p) (mem_univ q))
  · by_cases hsub : L = {x}
    · subst hsub; exact hL_S.2.2
        ((isConnected_compl_singleton_of_one_lt_rank one_lt_rank_real_complex x)
          |>.isPreconnected.subset_connectedComponentIn (fun h ↦ hp (hLK h)) subset_rfl
          (fun h ↦ hq (hLK h)))
    · obtain ⟨y, hyL, hyx⟩ : ∃ y ∈ L, y ≠ x := by_contra fun hall ↦ hsub (Subset.antisymm
        (fun y hy ↦ by_contra fun hne ↦ hall ⟨y, hy, hne⟩) (singleton_subset_iff.mpr hxL))
      have : CompactSpace L := isCompact_iff_compactSpace.mp (hK.of_isClosed_subset hL_S.2.1 hLK)
      have : TotallyDisconnectedSpace L :=
        totallyDisconnectedSpace_subtype_iff.mpr fun t ht hpre ↦ htd t (ht.trans hLK) hpre
      have : TotallySeparatedSpace L :=
        totallyDisconnectedSpace_iff_totallySeparatedSpace.mp inferInstance
      obtain ⟨U, hU_clo, hxU, hyUc⟩ := @exists_isClopen_of_totally_separated L _ _
        ⟨x, hxL⟩ ⟨y, hyL⟩ (Subtype.coe_ne_coe.mp hyx.symm)
      have hpart : ∀ (V : Set L) (z : L), IsClosed V → z ∉ V →
          IsCompact (Subtype.val '' V) ∧ q ∈ connectedComponentIn (Subtype.val '' V)ᶜ p := by
        intro V z hVc hzV
        have hcpt : IsCompact (Subtype.val '' V) := hVc.isCompact.image continuous_subtypeVal
        refine ⟨hcpt, by_contra fun hnot ↦ hzV ?_⟩
        obtain ⟨u, huV, huz⟩ := hL_min.le_of_le ⟨(Subtype.coe_image_subset L V).trans hLK,
          hcpt.isClosed, hnot⟩ (Subtype.coe_image_subset L V) z.property
        exact Subtype.ext huz ▸ huV
      obtain ⟨hA_cpt, hqA⟩ := hpart U ⟨y, hyL⟩ hU_clo.isClosed hyUc
      obtain ⟨hB_cpt, hqB⟩ := hpart Uᶜ ⟨x, hxL⟩ hU_clo.compl.isClosed (not_not_intro hxU)
      have hAB_disj : Disjoint (Subtype.val '' U) (Subtype.val '' Uᶜ) :=
        disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
      have hAB_union : (Subtype.val '' U) ∪ (Subtype.val '' Uᶜ) = L := by
        rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
      exact hL_S.2.2 (hAB_union ▸ janiszewski hA_cpt.isClosed hB_cpt.isClosed hA_cpt.isBounded
        hB_cpt.isBounded (by rw [hAB_disj.inter_eq]; exact isPreconnected_empty) hqA hqB)

private lemma frontier_subset_closure_of_eq_connectedComponentIn {P Q : Set ℂ} {p : ℂ}
    (hPo : IsOpen P) (hPeq : P = connectedComponentIn (closure Q)ᶜ p) :
    frontier P ⊆ closure Q := fun z hz ↦ by
  rw [hPo.frontier_eq] at hz; by_contra hz_not
  obtain ⟨w, hwG, hwP⟩ := mem_closure_iff.mp hz.1 (connectedComponentIn (closure Q)ᶜ z)
    isClosed_closure.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hz_not)
  have hw_p : w ∈ connectedComponentIn (closure Q)ᶜ p := hPeq ▸ hwP
  have hG_eq : connectedComponentIn (closure Q)ᶜ z = P :=
    ((connectedComponentIn_eq hwG).trans (connectedComponentIn_eq hw_p).symm).trans hPeq.symm
  exact hz.2 (hG_eq ▸ mem_connectedComponentIn hz_not)

/-- If $\Omega \subseteq \mathbb{C}$ is open, bounded, and connected with $v_1 \in \Omega$,
$W := (\overline{\Omega})^c$ is connected, and $\Omega$ is the connected component of $v_1$ in
$(\overline{W})^c$, then $\partial \Omega$ is connected. -/
theorem isConnected_frontier_of_isOpen_of_compl_closure {Ω : Set ℂ} {v₁ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hv₁ : v₁ ∈ Ω) (hW_conn : IsConnected (closure Ω)ᶜ)
    (hΩ_eq : Ω = connectedComponentIn (closure (closure Ω)ᶜ)ᶜ v₁) :
    IsConnected (frontier Ω) := by
  classical
  let W : Set ℂ := (closure Ω)ᶜ
  obtain ⟨v₂, hv₂⟩ := hW_conn.nonempty
  have hfr_clW := frontier_subset_closure_of_eq_connectedComponentIn hΩ_open hΩ_eq
  refine ⟨ne_empty_iff_nonempty.mp fun hemp ↦ hv₂ (subset_closure
    ((isClopen_iff_frontier_eq_empty.mpr hemp).eq_univ ⟨v₁, hv₁⟩ ▸ mem_univ v₂)), ?_⟩
  by_contra hnot_pre; rw [isPreconnected_closed_iff] at hnot_pre; push Not at hnot_pre
  obtain ⟨A, B, hAc, hBc, hcov, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, hAB_disj⟩ := hnot_pre
  have hF₁_cpt : IsCompact (frontier Ω ∩ A) :=
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure).inter_right hAc
  have hF_disj : Disjoint (frontier Ω ∩ A) (frontier Ω ∩ B) := disjoint_left.mpr
    fun z ⟨hz, hzA⟩ ⟨_, hzB⟩ ↦ eq_empty_iff_forall_notMem.mp hAB_disj z ⟨hz, hzA, hzB⟩
  obtain ⟨γ, hγ_jord, hγ_sep, hγ_sub⟩ := exists_isJordanCurve_separating_compact_of_open hF₁_cpt
    (isClosed_frontier.inter hBc).isOpen_compl hF_disj.subset_compl_right hp₁ (not_not.mpr hp₂)
  have hγ_compl : γ ⊆ Ω ∪ W := fun z hz ↦ if hzΩ : z ∈ Ω then Or.inl hzΩ else Or.inr fun hz_cl ↦
    (hcov (hΩ_open.frontier_eq ▸ ⟨hz_cl, hzΩ⟩)).elim
      (fun hzA ↦ (hγ_sub hz).2 ⟨hΩ_open.frontier_eq ▸ ⟨hz_cl, hzΩ⟩, hzA⟩)
      (fun hzB ↦ (hγ_sub hz).1 ⟨hΩ_open.frontier_eq ▸ ⟨hz_cl, hzΩ⟩, hzB⟩)
  have hΩW_disj : Disjoint Ω W := disjoint_left.mpr fun _ hzΩ hzW ↦ hzW (subset_closure hzΩ)
  have hcomp_ne := (hγ_jord.jordanSeparates_iff_connectedComponentIn_ne
    (fun h ↦ (hγ_sub h).2 hp₁) (fun h ↦ (hγ_sub h).1 hp₂)).mp hγ_sep
  rcases hγ_jord.isConnected.isPreconnected.subset_or_subset hΩ_open isClosed_closure.isOpen_compl
      hΩW_disj hγ_compl with hγΩ | hγW
  · have hS_pre : IsPreconnected (W ∪ {p₁, p₂}) := hW_conn.isPreconnected.subset_closure
      subset_union_left (union_subset subset_closure
        (insert_subset (hfr_clW hp₁.1) (singleton_subset_iff.mpr (hfr_clW hp₂.1))))
    have hclW_sub := closure_minimal hΩW_disj.symm.subset_compl_right hΩ_open.isClosed_compl
    refine hcomp_ne (connectedComponentIn_eq (hS_pre.subset_connectedComponentIn
      (Or.inr (Or.inl rfl)) (show W ∪ {p₁, p₂} ⊆ γᶜ from fun z hz hzγ ↦ hclW_sub
        (hz.elim (fun h ↦ subset_closure h) fun h ↦
          h.elim (fun e ↦ e ▸ hfr_clW hp₁.1) (fun e ↦ e ▸ hfr_clW hp₂.1)) (hγΩ hzγ))
      (Or.inr (Or.inr rfl))))
  · have hS_pre : IsPreconnected (Ω ∪ {p₁, p₂}) := hΩ_conn.isPreconnected.subset_closure
      subset_union_left (union_subset subset_closure
        (insert_subset hp₁.1.1 (singleton_subset_iff.mpr hp₂.1.1)))
    refine hcomp_ne (connectedComponentIn_eq (hS_pre.subset_connectedComponentIn
      (Or.inr (Or.inl rfl)) (show Ω ∪ {p₁, p₂} ⊆ γᶜ from fun z hz hzγ ↦ hγW hzγ
        (hz.elim (fun h ↦ subset_closure h) fun h ↦
          h.elim (fun e ↦ e ▸ hp₁.1.1) (fun e ↦ e ▸ hp₂.1.1)))
      (Or.inr (Or.inr rfl))))

/-- If $\Omega \subseteq \mathbb{C}$ is open, bounded, and connected with $v_1 \in \Omega$,
$W := (\overline{\Omega})^c$ is connected, and $\Omega$ is the connected component of $v_1$ in
$(\overline{W})^c$, then $\Omega$ is simply connected. -/
theorem isSimplyConnected_of_isOpen_of_isConnected_compl_closure {Ω : Set ℂ} {v₁ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hv₁ : v₁ ∈ Ω) (hW_conn : IsConnected (closure Ω)ᶜ)
    (hΩ_eq : Ω = connectedComponentIn (closure (closure Ω)ᶜ)ᶜ v₁) :
    IsSimplyConnected Ω :=
  isSimplyConnected_of_isPreconnected_frontier hΩ_open hΩ_conn
    (isConnected_frontier_of_isOpen_of_compl_closure hΩ_open hΩ_bdd hΩ_conn hv₁ hW_conn
      hΩ_eq).isPreconnected
    fun hbdd ↦ NormedSpace.unbounded_univ ℝ ℂ (by simpa [union_compl_self] using hΩ_bdd.union hbdd)

private lemma subset_compl_closure_of_isOpen_disjoint {U V : Set ℂ}
    (hU : IsOpen U) (hd : Disjoint U V) : U ⊆ (closure V)ᶜ := fun _ hzU hzcl ↦
  let ⟨_, hwU, hwV⟩ := mem_closure_iff.mp hzcl U hU hzU; disjoint_left.mp hd hwU hwV

private lemma isConnected_ball_sdiff_singleton (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball z r \ {z}) := by
  have himg : (fun p : ℂ × ℝ ↦ z + p.2 • p.1) '' (sphere (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) r) =
      ball z r \ {z} := by
    ext w; simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioo, mem_sdiff, mem_ball,
      dist_eq_norm, mem_singleton_iff, Prod.exists]
    refine ⟨fun ⟨u, t, ⟨hu, ht0, htr⟩, hzw⟩ ↦ ?_, fun ⟨hw_lt, hw_ne⟩ ↦ ?_⟩
    · subst hzw; refine ⟨by simpa [norm_smul, hu, abs_of_pos ht0] using htr, fun heq ↦ ?_⟩
      rcases smul_eq_zero.mp (add_eq_left.mp heq) with rfl | rfl
      exacts [lt_irrefl 0 ht0, by simp_all]
    · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
      exact ⟨‖w - z‖⁻¹ • (w - z), ‖w - z‖,
        ⟨by rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne'],
         hpos, hw_lt⟩, by rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]⟩
  exact himg ▸ ((isConnected_sphere one_lt_rank_real_complex 0 zero_le_one).prod
    ((convex_Ioo 0 r).isConnected ⟨r / 2, by linarith, by linarith⟩)).image _ (by fun_prop)

private lemma halfBall_subset_of_frontier_subset_line (φ : ℂ →L[ℝ] ℝ) {e : ℂ}
    (he_norm : ‖e‖ = 1) (he_φ : φ e = 1) {z' : ℂ} {r₂ : ℝ} (hr₂ : 0 < r₂)
    {U : Set ℂ} (hU : IsOpen U) (hz' : z' ∈ closure U)
    (hfr : frontier U ∩ ball z' r₂ ⊆ {w | φ w = φ z'}) :
    {w ∈ ball z' r₂ | φ z' < φ w} ⊆ U ∨ {w ∈ ball z' r₂ | φ w < φ z'} ⊆ U := by
  obtain ⟨u, hu_ball, huU⟩ := mem_closure_iff.mp hz' (ball z' r₂) isOpen_ball (mem_ball_self hr₂)
  obtain ⟨δ, _, hδ_sub⟩ := Metric.isOpen_iff.mp (hU.inter isOpen_ball) u ⟨huU, hu_ball⟩
  let u' : ℂ := if φ u = φ z' then u + (δ / 2 : ℝ) • e else u
  have hu'_mem : u' ∈ U ∩ ball z' r₂ := by
    dsimp only [u']; split_ifs with hφu
    · apply hδ_sub; rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]; linarith
    · exact ⟨huU, hu_ball⟩
  have hu'_ne : φ u' ≠ φ z' := by
    dsimp only [u']; split_ifs with hφu
    · rw [map_add, map_smul, smul_eq_mul, he_φ, mul_one, hφu]; linarith
    · exact hφu
  have hgt_sub : ∀ (ψ : ℂ →L[ℝ] ℝ), ψ z' < ψ u' →
      (frontier U ∩ ball z' r₂ ⊆ {w | ψ w = ψ z'}) → {w ∈ ball z' r₂ | ψ z' < ψ w} ⊆ U := by
    intro ψ hgt hfrψ; by_contra hnot; obtain ⟨v, hvH, hvU⟩ := not_subset.mp hnot
    obtain ⟨q, hqH, hqfr⟩ := ((convex_ball z' r₂).inter
      (convex_halfSpace_gt ψ.toLinearMap.isLinear (ψ z'))).isPreconnected.inter_frontier_nonempty
      ⟨u', ⟨hu'_mem.2, hgt⟩, hu'_mem.1⟩ ⟨v, hvH, hvU⟩
    exact (ne_of_gt hqH.2) (hfrψ ⟨hqfr, hqH.1⟩)
  rcases lt_or_gt_of_ne hu'_ne with hlt | hgt
  · refine Or.inr fun w hw ↦ hgt_sub (-φ) (neg_lt_neg hlt)
      (fun x hx ↦ neg_inj.mpr (hfr hx)) ⟨hw.1, neg_lt_neg hw.2⟩
  · exact Or.inl (hgt_sub φ hgt hfr)

private lemma not_three_disjoint_open_cross_ray (φ ψ : ℂ →L[ℝ] ℝ) {e : ℂ}
    (he_norm : ‖e‖ = 1) (he_φ : φ e = 1) (hψ_le : ∀ v : ℂ, |ψ v| ≤ ‖v‖)
    {z z' : ℂ} {r₁ : ℝ} (hz'_b : z' ∈ ball z r₁) (hφ_eq : φ z' = φ z) (hψ_ne : ψ z' ≠ ψ z)
    {U₁ U₂ U₃ : Set ℂ} (h1 : IsOpen U₁) (h2 : IsOpen U₂) (h3 : IsOpen U₃)
    (hd12 : Disjoint U₁ U₂) (hd13 : Disjoint U₁ U₃) (hd23 : Disjoint U₂ U₃)
    (hz1 : z' ∈ closure U₁) (hz2 : z' ∈ closure U₂) (hz3 : z' ∈ closure U₃)
    (h12 : frontier U₁ ⊆ frontier U₂) (h32 : frontier U₃ ⊆ frontier U₂)
    (hcross : frontier U₂ ∩ ball z r₁ ⊆ {w | φ w = φ z ∨ ψ w = ψ z}) : False := by
  let r₂ := min (r₁ - dist z' z) |ψ z' - ψ z|
  have hr₂_pos : 0 < r₂ := lt_min (sub_pos.mpr (mem_ball.mp hz'_b))
    (abs_pos.mpr (sub_ne_zero.mpr hψ_ne))
  have hb_sub : ball z' r₂ ⊆ ball z r₁ := fun w hw ↦ mem_ball.mpr ((dist_triangle w z' z).trans_lt
    (by have := min_le_left (r₁ - dist z' z) |ψ z' - ψ z|; linarith [mem_ball.mp hw]))
  have hline : frontier U₂ ∩ ball z' r₂ ⊆ {w | φ w = φ z'} := fun w ⟨hw_fr, hw_b⟩ ↦ by
    rcases hcross ⟨hw_fr, hb_sub hw_b⟩ with hφw | hψw
    · exact hφw.trans hφ_eq.symm
    · exfalso
      have hwb : ‖w - z'‖ < r₂ := by simpa [dist_eq_norm] using mem_ball.mp hw_b
      have hlt : |ψ w - ψ z'| < r₂ := lt_of_le_of_lt (by simpa [map_sub] using hψ_le (w - z')) hwb
      rw [hψw, abs_sub_comm] at hlt; linarith [min_le_right (r₁ - dist z' z) |ψ z' - ψ z|]
  have hp_mem : z' + (r₂ / 2 : ℝ) • e ∈ {w ∈ ball z' r₂ | φ z' < φ w} := ⟨by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith,
    by rw [map_add, map_smul, smul_eq_mul, he_φ, mul_one]; linarith⟩
  have hn_mem : z' - (r₂ / 2 : ℝ) • e ∈ {w ∈ ball z' r₂ | φ w < φ z'} := ⟨by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith,
    by rw [map_sub, map_smul, smul_eq_mul, he_φ, mul_one]; linarith⟩
  (rcases halfBall_subset_of_frontier_subset_line φ he_norm he_φ hr₂_pos h1 hz1
      (fun w hw ↦ hline ⟨h12 hw.1, hw.2⟩) with s1 | s1) <;>
    (rcases halfBall_subset_of_frontier_subset_line φ he_norm he_φ hr₂_pos h2 hz2 hline with
      s2 | s2) <;>
    (rcases halfBall_subset_of_frontier_subset_line φ he_norm he_φ hr₂_pos h3 hz3
      (fun w hw ↦ hline ⟨h32 hw.1, hw.2⟩) with s3 | s3) <;>
    first
      | exact disjoint_left.mp hd12 (s1 hp_mem) (s2 hp_mem)
      | exact disjoint_left.mp hd12 (s1 hn_mem) (s2 hn_mem)
      | exact disjoint_left.mp hd13 (s1 hp_mem) (s3 hp_mem)
      | exact disjoint_left.mp hd13 (s1 hn_mem) (s3 hn_mem)
      | exact disjoint_left.mp hd23 (s2 hp_mem) (s3 hp_mem)
      | exact disjoint_left.mp hd23 (s2 hn_mem) (s3 hn_mem)

private lemma compl_closure_eq_of_mutual_component {A B K : Set ℂ} {a b : ℂ} {m : ℕ → ℕ}
    {G : ℕ → Finset (Set ℂ)} (hA_open : IsOpen A) (ha : a ∈ A) (hB_open : IsOpen B)
    (hA_eq : A = connectedComponentIn (closure B)ᶜ a)
    (hB_eq : B = connectedComponentIn (closure A)ᶜ b) (hK_cpt : IsCompact K)
    (hK_td : IsTotallyDisconnected K)
    (hG_seg : ∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p)
    (hstrat : ∀ z ∈ frontier A \ K, ∃ r > 0, ∃ N : ℕ,
      frontier A ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s) :
    (closure A)ᶜ = B ∧ frontier A = frontier B := by
  classical
  have hB_sub : B ⊆ (closure A)ᶜ := hB_eq ▸ connectedComponentIn_subset _ _
  have hA_sub : A ⊆ (closure B)ᶜ := hA_eq ▸ connectedComponentIn_subset _ _
  have hfr_eq : frontier A = frontier B := Subset.antisymm
    (fun z hz ↦ hB_open.frontier_eq ▸ ⟨frontier_subset_closure_of_eq_connectedComponentIn
      hA_open hA_eq hz, fun hzB ↦ hB_sub hzB (hA_open.frontier_eq ▸ hz).1⟩)
    (fun z hz ↦ hA_open.frontier_eq ▸ ⟨frontier_subset_closure_of_eq_connectedComponentIn
      hB_open hB_eq hz, fun hzA ↦ hA_sub hzA (hB_open.frontier_eq ▸ hz).1⟩)
  refine ⟨Subset.antisymm (fun y hy ↦ by_contra fun hy_not_B ↦ ?_) hB_sub, hfr_eq⟩
  let D := connectedComponentIn (closure A)ᶜ y
  have hD_open : IsOpen D := isClosed_closure.isOpen_compl.connectedComponentIn
  have hdDA : Disjoint D A := disjoint_left.mpr fun w hwD hwA ↦
    connectedComponentIn_subset _ _ hwD (subset_closure hwA)
  have hdDB : Disjoint D B := disjoint_left.mpr fun w hwD hwB ↦ hy_not_B (by
    have hD_eq : connectedComponentIn (closure A)ᶜ y = B := ((connectedComponentIn_eq hwD).trans
      (connectedComponentIn_eq (hB_eq ▸ hwB : w ∈ connectedComponentIn (closure A)ᶜ b)).symm).trans
      hB_eq.symm
    exact hD_eq ▸ mem_connectedComponentIn hy)
  have hdAB : Disjoint A B := disjoint_left.mpr fun w hwA hwB ↦ hB_sub hwB (subset_closure hwA)
  have hfrD_sub : frontier D ⊆ frontier A := fun z hz ↦ hA_open.frontier_eq ▸
    ⟨by simpa using frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl y hz,
      fun hzA ↦ subset_compl_closure_of_isOpen_disjoint hA_open hdDA.symm hzA hz.1⟩
  have hseg_cl : ∀ x y : ℂ, IsClosed (segment ℝ x y) := fun x y ↦ by
    rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hseg_prop : ∀ k, ∀ s ∈ G k, IsClosed s ∧
      ((∀ u ∈ s, ∀ v ∈ s, u.re = v.re) ∨ (∀ u ∈ s, ∀ v ∈ s, u.im = v.im)) := by
    intro k s hs; rcases hG_seg k s hs with ⟨p, rfl | rfl⟩
    · exact ⟨hseg_cl _ _,
        Or.inr fun u hu v hv ↦ (mem_dyadicHSeg_iff.mp hu).2.trans (mem_dyadicHSeg_iff.mp hv).2.symm⟩
    · exact ⟨hseg_cl _ _,
        Or.inl fun u hu v hv ↦ (mem_dyadicVSeg_iff.mp hu).1.trans (mem_dyadicVSeg_iff.mp hv).1.symm⟩
  have hfrD_K : frontier D ⊆ K := fun z hzD ↦ by_contra fun hzK ↦ by
    obtain ⟨r₀, hr₀_pos, N, hN_cov⟩ := hstrat z ⟨hfrD_sub hzD, hzK⟩
    let L : Finset (Set ℂ) := (Finset.range N).biUnion G
    have hL_prop : ∀ s ∈ L, IsClosed s ∧
        ((∀ u ∈ s, ∀ v ∈ s, u.re = v.re) ∨ (∀ u ∈ s, ∀ v ∈ s, u.im = v.im)) := fun s hs ↦
      let ⟨k, _, hsG⟩ := Finset.mem_biUnion.mp hs; hseg_prop k s hsG
    have hBad_closed : IsClosed (⋃ s ∈ L.filter (fun s ↦ z ∉ s), s) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet _)
        fun s hs ↦ (hL_prop s (Finset.mem_filter.mp hs).1).1
    obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.isOpen_iff.mp hBad_closed.isOpen_compl z
      fun h ↦ let ⟨_, hs, hzs⟩ := mem_iUnion₂.mp h; (Finset.mem_filter.mp hs).2 hzs
    have hr₁_pos : 0 < min r₀ r₁' := lt_min hr₀_pos hr₁'_pos
    have hcross : frontier A ∩ ball z (min r₀ r₁') ⊆ {w | w.re = z.re ∨ w.im = z.im} :=
      fun w ⟨hw_fr, hw_b⟩ ↦
        let ⟨k, hkN, hwk⟩ :=
          mem_iUnion₂.mp (hN_cov ⟨hw_fr, ball_subset_ball (min_le_left _ _) hw_b⟩)
        let ⟨s, hsG, hws⟩ := mem_iUnion₂.mp hwk
        have hsL : s ∈ L := Finset.mem_biUnion.mpr ⟨k, hkN, hsG⟩
        have hzs : z ∈ s := by_contra fun hnot ↦ hr₁'_sub
          (ball_subset_ball (min_le_right _ _) hw_b)
          (mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨hsL, hnot⟩, hws⟩)
        (hL_prop s hsL).2.imp (fun h ↦ h w hws z hzs) (fun h ↦ h w hws z hzs)
    have hb_mem := mem_ball_self (x := z) hr₁_pos
    obtain ⟨wD, hwD_b, hwD⟩ := mem_closure_iff.mp hzD.1 _ isOpen_ball hb_mem
    obtain ⟨wA, hwA_b, hwA⟩ := mem_closure_iff.mp (hfrD_sub hzD).1 _ isOpen_ball hb_mem
    obtain ⟨z', ⟨hz'_b, hz'_ne⟩, hz'_frD⟩ :=
      (isConnected_ball_sdiff_singleton z hr₁_pos).isPreconnected.inter_frontier_nonempty
        ⟨wD, ⟨hwD_b, fun e ↦ hzD.2 (hD_open.interior_eq.symm ▸ e ▸ hwD)⟩, hwD⟩
        ⟨wA, ⟨hwA_b, fun e ↦ (hfrD_sub hzD).2 (hA_open.interior_eq.symm ▸ e ▸ hwA)⟩,
          fun h ↦ disjoint_left.mp hdDA h hwA⟩
    rcases hcross ⟨hfrD_sub hz'_frD, hz'_b⟩ with hz'_re | hz'_im
    · exact not_three_disjoint_open_cross_ray Complex.reCLM Complex.imCLM norm_one (by simp)
        Complex.abs_im_le_norm hz'_b hz'_re (fun h ↦ hz'_ne (Complex.ext hz'_re h))
        hD_open hA_open hB_open hdDA hdDB hdAB hz'_frD.1 (hfrD_sub hz'_frD).1
        (hfr_eq ▸ hfrD_sub hz'_frD).1 hfrD_sub hfr_eq.symm.subset hcross
    · exact not_three_disjoint_open_cross_ray Complex.imCLM Complex.reCLM Complex.norm_I
        Complex.I_im Complex.abs_re_le_norm hz'_b hz'_im (fun h ↦ hz'_ne (Complex.ext h hz'_im))
        hD_open hA_open hB_open hdDA hdDB hdAB hz'_frD.1 (hfrD_sub hz'_frD).1
        (hfr_eq ▸ hfrD_sub hz'_frD).1 hfrD_sub hfr_eq.symm.subset (fun w hw ↦ (hcross hw).symm)
  have hopen_not_sub : ∀ {U : Set ℂ} {u : ℂ}, IsOpen U → u ∈ U → (Kᶜ ∩ U).Nonempty := by
    intro U u hUo huU; by_contra hemp
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUo u huU
    have hsub := hK_td _ (fun w hw ↦ by_contra fun hwK ↦ hemp ⟨w, hwK, hδ_sub hw⟩)
      isPreconnected_ball
    have hu2 : u + (δ / 2 : ℝ) ∈ ball u δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith
    linarith [Complex.ofReal_eq_zero.mp (add_eq_left.mp (hsub (mem_ball_self hδ_pos) hu2).symm)]
  have hKc_cov : Kᶜ ⊆ D ∪ (closure D)ᶜ := fun w hwK ↦ if hwD : w ∈ D then Or.inl hwD
    else Or.inr fun hw_cl ↦ hwK (hfrD_K (hD_open.frontier_eq ▸ ⟨hw_cl, hwD⟩))
  obtain ⟨uA, huA_K, huA_A⟩ := hopen_not_sub hA_open ha
  rcases (isConnected_compl_of_isCompact_of_isTotallyDisconnected hK_cpt hK_td)
      |>.isPreconnected.subset_or_subset hD_open isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun w hwD hw_cl ↦ hw_cl (subset_closure hwD)) hKc_cov with hsub1 | hsub2
  · exact subset_compl_closure_of_isOpen_disjoint hA_open hdDA.symm huA_A
      (subset_closure (hsub1 huA_K))
  · obtain ⟨uD, huD_K, huD_D⟩ := hopen_not_sub hD_open (mem_connectedComponentIn hy)
    exact hsub2 huD_K (subset_closure huD_D)

private lemma exists_whitneyOpenCover {V₁ V₂ : Set ℂ} (hV₁ : IsCompact V₁) (hV₂ : IsClosed V₂)
    {ε : ℝ} (hε : 0 < ε) : ∃ (O : Set ℂ) (m : ℕ → ℕ) (G : ℕ → Finset (Set ℂ)),
      IsOpen O ∧ V₁ \ V₂ ⊆ O ∧ closure O ⊆ thickening (ε / 2) V₁ ∧ Disjoint (closure O) (V₂ \ V₁) ∧
      (∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p) ∧
      ∀ z ∉ V₁ ∩ V₂, ∃ r > 0, ∃ N : ℕ, Disjoint (ball z r) (V₁ ∩ V₂) ∧
        frontier O ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s := by
  classical
  let K : ℕ → Set ℂ := fun k ↦ match k with
    | 0 => V₁ \ thickening 2⁻¹ (V₁ ∩ V₂)
    | n + 1 => (V₁ ∩ closure (thickening ((2⁻¹ : ℝ) ^ (n + 1)) (V₁ ∩ V₂))) \
        thickening ((2⁻¹ : ℝ) ^ (n + 2)) (V₁ ∩ V₂)
  have hK_sub_sdiff : ∀ k, K k ⊆ V₁ \ V₂ := fun k z hz ↦ match k, hz with
    | 0, hz => ⟨hz.1, fun hz2 ↦ hz.2 (self_subset_thickening (by norm_num) _ ⟨hz.1, hz2⟩)⟩
    | _ + 1, hz => ⟨hz.1.1, fun hz2 ↦ hz.2 (self_subset_thickening (by positivity) _ ⟨hz.1.1, hz2⟩)⟩
  have hK_cpt : ∀ k, IsCompact (K k) := fun k ↦ match k with
    | 0 => hV₁.inter_right isOpen_thickening.isClosed_compl
    | _ + 1 => (hV₁.inter_right isClosed_closure).inter_right isOpen_thickening.isClosed_compl
  have hV₁_sdiff_cov : V₁ \ V₂ ⊆ ⋃ k, K k := fun x hx ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.isOpen_iff.mp (hV₁.inter_right hV₂).isClosed.isOpen_compl x fun h ↦ hx.2 h.2
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (2⁻¹ : ℝ) < 1)
    have hex : ∃ n : ℕ, x ∉ thickening ((2⁻¹ : ℝ) ^ (n + 1)) (V₁ ∩ V₂) := ⟨M, fun hmem ↦
      let ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hmem
      hδ_sub (mem_ball'.mpr (hxy.trans
        ((pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ M)).trans_lt hM))) hy⟩
    let n := Nat.find hex
    have hn_spec : x ∉ thickening ((2⁻¹ : ℝ) ^ (n + 1)) (V₁ ∩ V₂) := Nat.find_spec hex
    rcases eq_zero_or_pos n with hn0 | hn_pos
    · exact mem_iUnion.mpr ⟨0, hx.1, by simpa [hn0] using hn_spec⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      rw [hk] at hn_spec; exact mem_iUnion.mpr ⟨k + 1, ⟨hx.1, subset_closure
        (by_contra fun hnot ↦ Nat.find_min hex (by omega : k < n) hnot)⟩, hn_spec⟩
  choose η hη_pos hη_sub using fun k ↦ (hK_cpt k).exists_thickening_subset_open hV₂.isOpen_compl
    fun z hz ↦ (hK_sub_sdiff k hz).2
  choose m hm_lt using fun k : ℕ ↦ show ∃ m : ℕ,
      4 * (2⁻¹ : ℝ) ^ m < min (min (η k / 2) (ε / 4)) ((2⁻¹ : ℝ) ^ (k + 2)) by
    have := hη_pos k; obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one
      (show 0 < min (min (η k / 2) (ε / 4)) ((2⁻¹ : ℝ) ^ (k + 2)) / 4 by positivity)
      (by norm_num : (2⁻¹ : ℝ) < 1)
    exact ⟨m₀, by linarith⟩
  let B : ℕ → Finset (ℤ × ℤ) := fun k ↦ (finite_dyadicCell_inter_of_isBounded (m k)
    (thickening ((2⁻¹ : ℝ) ^ m k / 2) (K k)) (hK_cpt k).isBounded.thickening).toFinset
  let U : ℕ → Set ℂ := fun k ↦ ⋃ c ∈ B k, dyadicCell (m k) c
  have hK_sub_intU : ∀ k, K k ⊆ interior (U k) := fun k x hx ↦
    mem_interior.mpr ⟨ball x ((2⁻¹ : ℝ) ^ m k / 2), fun w hw ↦ mem_iUnion₂.mpr
      ⟨(⌊w.re / (2⁻¹ : ℝ) ^ m k⌋, ⌊w.im / (2⁻¹ : ℝ) ^ m k⌋),
       (Set.Finite.mem_toFinset _).mpr ⟨w, mem_dyadicCell_floor (m k) w,
         mem_thickening_iff.mpr ⟨x, hx, mem_ball.mp hw⟩⟩,
       mem_dyadicCell_floor (m k) w⟩, isOpen_ball, mem_ball_self (by positivity)⟩
  have hU_dist_K : ∀ k z, z ∈ U k →
      ∃ x ∈ K k, dist z x < min (min (η k / 2) (ε / 4)) ((2⁻¹ : ℝ) ^ (k + 2)) := fun k z hz ↦ by
    obtain ⟨c, hcB, hzc⟩ := mem_iUnion₂.mp hz; obtain ⟨u, huc, hu_th⟩ :=
      (Set.Finite.mem_toFinset _).mp hcB; obtain ⟨x, hxK, hux⟩ := mem_thickening_iff.mp hu_th
    have hzu := dist_le_two_scale_of_mem_dyadicCell hzc huc
    have hs_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ m k := by positivity
    exact ⟨x, hxK, by linarith [dist_triangle z u x, hm_lt k]⟩
  let O : Set ℂ := ⋃ k, interior (U k)
  have hO_open : IsOpen O := isOpen_iUnion fun _ ↦ isOpen_interior
  have hclO_sub_thick : closure O ⊆ thickening (ε / 2) V₁ := (closure_mono
    (show O ⊆ thickening (ε / 4) V₁ from fun u ⟨_, ⟨k, rfl⟩, h⟩ ↦
      let ⟨x, hxK, hux⟩ := hU_dist_K k u (interior_subset h)
      mem_thickening_iff.mpr ⟨x, (hK_sub_sdiff k hxK).1,
        hux.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)).trans
    ((closure_thickening_subset_cthickening _ _).trans
      (cthickening_subset_thickening' (half_pos hε) (by linarith) V₁))
  have hclO_disj_V₂ : Disjoint (closure O) (V₂ \ V₁) := disjoint_left.mpr fun w hw_cl hwV₂ ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV₁.isClosed.isOpen_compl w hwV₂.2
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
    let rw := min (δ / 2)
      ((Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ η k / 2)
    have hrw_pos : 0 < rw := lt_min (half_pos hδ_pos)
      ((Finset.lt_inf'_iff _).mpr fun k _ ↦ half_pos (hη_pos k))
    obtain ⟨z, hz_ball, hzO⟩ := mem_closure_iff.mp hw_cl _ isOpen_ball (mem_ball_self hrw_pos)
    obtain ⟨k, hzk⟩ := mem_iUnion.mp hzO
    obtain ⟨x, hxK, hzx⟩ := hU_dist_K k z (interior_subset hzk)
    by_cases hk : k < N + 1
    · have hzw := (mem_ball.mp hz_ball).trans_le
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hk)))
      have hzx' := hzx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact hη_sub k (mem_thickening_iff.mpr ⟨x, hxK,
        (dist_triangle_left w x z).trans_lt (by linarith)⟩) hwV₂.1
    · have hzw := (mem_ball.mp hz_ball).trans_le (min_le_left _ _)
      have hzx' := lt_of_le_of_lt ((hzx.trans_le (min_le_right _ _)).le.trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : N ≤ k + 2))) hN
      exact hδ_sub (mem_ball.mpr ((dist_triangle_left x w z).trans_lt (by linarith)))
        (hK_sub_sdiff k hxK).1
  let G : ℕ → Finset (Set ℂ) := fun k ↦ (B k).biUnion (cellSides (m k))
  have hG_seg : ∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p := by
    intro k s hs; obtain ⟨c, _, hsc⟩ := Finset.mem_biUnion.mp hs
    simp only [cellSides, Finset.mem_insert, Finset.mem_singleton] at hsc
    rcases hsc with rfl | rfl | rfl | rfl
    exacts [⟨c, Or.inl rfl⟩, ⟨(c.1, c.2 + 1), Or.inl rfl⟩,
      ⟨c, Or.inr rfl⟩, ⟨(c.1 + 1, c.2), Or.inr rfl⟩]
  refine ⟨O, m, G, hO_open, fun x hx ↦ let ⟨k, hxk⟩ := mem_iUnion.mp (hV₁_sdiff_cov hx)
    mem_iUnion.mpr ⟨k, hK_sub_intU k hxk⟩, hclO_sub_thick, hclO_disj_V₂, hG_seg, fun z hz ↦ ?_⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    Metric.isOpen_iff.mp (hV₁.inter_right hV₂).isClosed.isOpen_compl z hz
  obtain ⟨N₀, hN₀⟩ :=
    exists_pow_lt_of_lt_one (half_pos (half_pos hδ₀_pos)) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hdisj_tail : ∀ k, N₀ + 1 ≤ k → Disjoint (ball z (δ₀ / 2)) (interior (U k)) := fun k hk ↦
    disjoint_left.mpr fun w hw_b hw_int ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨x, hxK, hwx⟩ := hU_dist_K (n + 1) w (interior_subset hw_int)
      obtain ⟨x', hx'_b, hx'_th⟩ := mem_closure_iff.mp hxK.1.2 (ball x ((2⁻¹ : ℝ) ^ (n + 1)))
        isOpen_ball (mem_ball_self (by positivity))
      obtain ⟨y, hyK, hx'y⟩ := mem_thickening_iff.mp hx'_th
      have h2 : 2 * (2⁻¹ : ℝ) ^ (n + 1) = (2⁻¹ : ℝ) ^ n := by ring
      have hxy : dist x y < (2⁻¹ : ℝ) ^ n := by linarith [mem_ball'.mp hx'_b, dist_triangle x x' y]
      have hwx' := (hwx.trans_le (min_le_right _ _)).trans_le
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : n ≤ n + 3))
      have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (by omega : N₀ ≤ n)
      exact hδ₀_sub (mem_ball'.mpr (by
        linarith [mem_ball'.mp hw_b, dist_triangle z w x, dist_triangle z x y])) hyK
  let ON : Set ℂ := ⋃ k ∈ Finset.range (N₀ + 1), interior (U k)
  have hON_open : IsOpen ON := isOpen_biUnion fun _ _ ↦ isOpen_interior
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, N₀ + 1, disjoint_left.mpr fun w hw hK ↦
    hδ₀_sub (ball_subset_ball (by linarith) hw) hK, fun w ⟨hw_fr, hw_b⟩ ↦ ?_⟩
  have hw_fr_ON : w ∈ frontier ON := by
    rw [hO_open.frontier_eq] at hw_fr; rw [hON_open.frontier_eq]
    refine ⟨mem_closure_iff.mpr fun V hVo hwV ↦ ?_,
      fun hwON ↦ hw_fr.2 (let ⟨k, _, hwk⟩ := mem_iUnion₂.mp hwON; mem_iUnion.mpr ⟨k, hwk⟩)⟩
    obtain ⟨u, ⟨huV, hub⟩, huO⟩ := mem_closure_iff.mp hw_fr.1 _ (hVo.inter isOpen_ball) ⟨hwV, hw_b⟩
    exact let ⟨k, huk⟩ := mem_iUnion.mp huO; ⟨u, huV, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
      (by_contra fun hge ↦ disjoint_left.mp (hdisj_tail k (by omega)) hub huk), huk⟩⟩
  obtain ⟨k, hkN, hwk⟩ := mem_iUnion₂.mp
    ((((Finset.range (N₀ + 1)).frontier_biUnion_subset fun k ↦ interior (U k)).trans
      (iUnion₂_mono fun _ _ ↦ frontier_interior_subset)) hw_fr_ON)
  obtain ⟨c, hcB, huc⟩ := mem_iUnion₂.mp (((B k).frontier_biUnion_subset (dyadicCell (m k))) hwk)
  obtain ⟨s, hsc, hus⟩ := mem_iUnion₂.mp (frontier_dyadicCell_subset_cellSides (m k) c huc)
  exact mem_iUnion₂.mpr ⟨k, hkN, mem_iUnion₂.mpr ⟨s, Finset.mem_biUnion.mpr ⟨c, hcB, hsc⟩, hus⟩⟩

/-- **Existence of a Whyburn separating domain with dyadic frontier stratification**: for compact
$V_1 \subseteq \mathbb{C}$, closed $V_2 \subseteq \mathbb{C}$ with $V_1 \cap V_2$ totally
disconnected, $v_1 \in V_1 \setminus V_2$, $v_2 \in V_2 \setminus V_1$, and $\varepsilon > 0$,
there exist a bounded simply connected open domain $\Omega$, its unbounded connected exterior
$W = (\overline{\Omega})^c$, a permutation $(u_1, u_2)$ of $(v_1, v_2)$, and finite dyadic segment
collections $G_k$ stratifying $\partial \Omega \setminus (V_1 \cap V_2)$. -/
theorem exists_whyburnDomain {V₁ V₂ : Set ℂ}
    (hV₁ : IsCompact V₁) (hV₂ : IsClosed V₂) (hinter : IsTotallyDisconnected (V₁ ∩ V₂))
    {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ V₁ \ V₂) (hv₂ : v₂ ∈ V₂ \ V₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω W : Set ℂ) (u₁ u₂ : ℂ) (m : ℕ → ℕ) (G : ℕ → Finset (Set ℂ)),
      ((u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁)) ∧
      IsOpen Ω ∧ IsConnected Ω ∧ IsBounded Ω ∧ IsSimplyConnected Ω ∧ u₁ ∈ Ω ∧
      IsOpen W ∧ IsConnected W ∧ ¬ IsBounded W ∧ u₂ ∈ W ∧
      W = (closure Ω)ᶜ ∧ Ω = connectedComponentIn (closure W)ᶜ u₁ ∧
      IsConnected (frontier Ω) ∧ frontier Ω = frontier W ∧
      Disjoint (frontier Ω) ((V₁ \ V₂) ∪ (V₂ \ V₁)) ∧ frontier Ω ⊆ thickening (ε / 2) V₁ ∧
      (∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p) ∧
      ∀ z ∈ frontier Ω \ (V₁ ∩ V₂), ∃ r > 0, ∃ N : ℕ, Disjoint (ball z r) (V₁ ∩ V₂) ∧
        frontier Ω ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s := by
  classical
  obtain ⟨O, m, G, hO_open, hV₁_O, hclO_thick, hclO_disj_V₂, hG_seg, hO_strat⟩ :=
    exists_whitneyOpenCover hV₁ hV₂ hε
  let Ω₀ := connectedComponentIn O v₁
  have hΩ₀_bdd : IsBounded Ω₀ := hV₁.isBounded.thickening.subset
    ((subset_closure.trans (closure_mono (connectedComponentIn_subset O v₁))).trans hclO_thick)
  have hv₂_not_clΩ₀ : v₂ ∈ (closure Ω₀)ᶜ := fun h ↦
    disjoint_left.mp hclO_disj_V₂ (closure_mono (connectedComponentIn_subset O v₁) h) hv₂
  let Uv₂ := connectedComponentIn (closure Ω₀)ᶜ v₂
  have hUv₂_open : IsOpen Uv₂ := isClosed_closure.isOpen_compl.connectedComponentIn
  have hv₂_Uv₂ : v₂ ∈ Uv₂ := mem_connectedComponentIn hv₂_not_clΩ₀
  have hUv₂_conn : IsConnected Uv₂ := isConnected_connectedComponentIn_iff.mpr hv₂_not_clΩ₀
  have hΩ₀_sub_clUv₂c : Ω₀ ⊆ (closure Uv₂)ᶜ :=
    subset_compl_closure_of_isOpen_disjoint hO_open.connectedComponentIn
      (disjoint_left.mpr fun _ hz0 hzU ↦ connectedComponentIn_subset _ _ hzU (subset_closure hz0))
  let Ω₁ := connectedComponentIn (closure Uv₂)ᶜ v₁
  have hΩ₁_open : IsOpen Ω₁ := isClosed_closure.isOpen_compl.connectedComponentIn
  have hv₁_Ω₁ : v₁ ∈ Ω₁ := mem_connectedComponentIn
    (hΩ₀_sub_clUv₂c (mem_connectedComponentIn (hV₁_O hv₁)))
  have hΩ₁_conn : IsConnected Ω₁ :=
    isConnected_connectedComponentIn_iff.mpr (hΩ₀_sub_clUv₂c (mem_connectedComponentIn (hV₁_O hv₁)))
  have hUv₂_eq : Uv₂ = connectedComponentIn (closure Ω₁)ᶜ v₂ := Subset.antisymm
    (hUv₂_conn.isPreconnected.subset_connectedComponentIn hv₂_Uv₂
      (subset_compl_closure_of_isOpen_disjoint hUv₂_open (disjoint_left.mpr fun _ hzU hz1 ↦
        connectedComponentIn_subset _ _ hz1 (subset_closure hzU))))
    (connectedComponentIn_mono v₂ (compl_subset_compl.mpr (closure_mono
      ((isConnected_connectedComponentIn_iff.mpr (hV₁_O hv₁)).isPreconnected
        |>.subset_connectedComponentIn (mem_connectedComponentIn (hV₁_O hv₁)) hΩ₀_sub_clUv₂c))))
  have hfr_Uv₂_sub_O : frontier Uv₂ ⊆ frontier O :=
    (show frontier Uv₂ ⊆ frontier Ω₀ from fun z hz ↦ hO_open.connectedComponentIn.frontier_eq ▸ ⟨by
      simpa using frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl v₂ hz,
      fun hz0 ↦ hΩ₀_sub_clUv₂c hz0 hz.1⟩).trans fun z hz ↦ hO_open.frontier_eq ▸
      ⟨closure_mono (connectedComponentIn_subset O v₁) hz.1,
       frontier_connectedComponentIn_subset_compl hO_open v₁ hz⟩
  obtain ⟨hclUv₂c_eq, hfr_eq⟩ := compl_closure_eq_of_mutual_component hUv₂_open hv₂_Uv₂ hΩ₁_open
    hUv₂_eq rfl (hV₁.inter_right hV₂) hinter hG_seg fun z ⟨_, hzK⟩ ↦
      let ⟨r, hr, N, _, hs⟩ := hO_strat z hzK; ⟨r, hr, N, fun w h ↦ hs ⟨hfr_Uv₂_sub_O h.1, h.2⟩⟩
  obtain ⟨hclΩ₁c_eq, -⟩ := compl_closure_eq_of_mutual_component hΩ₁_open hv₁_Ω₁ hUv₂_open rfl
    hUv₂_eq (hV₁.inter_right hV₂) hinter hG_seg fun z ⟨_, hzK⟩ ↦
      let ⟨r, hr, N, _, hs⟩ := hO_strat z hzK
      ⟨r, hr, N, fun w h ↦ hs ⟨hfr_Uv₂_sub_O (hfr_eq ▸ h.1), h.2⟩⟩
  suffices ∃ (Ω W : Set ℂ) (u₁ u₂ : ℂ), ((u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁)) ∧
      IsOpen Ω ∧ IsConnected Ω ∧ IsBounded Ω ∧ u₁ ∈ Ω ∧ IsOpen W ∧ IsConnected W ∧
      ¬ IsBounded W ∧ u₂ ∈ W ∧ W = (closure Ω)ᶜ ∧ Ω = connectedComponentIn (closure W)ᶜ u₁ ∧
      frontier Ω = frontier W ∧ frontier Ω ⊆ frontier O by
    rcases this with ⟨Ω, W, u₁, u₂, hp, hΩo, hΩc, hΩb, hu₁, hWo, hWc, hWu, hu₂, hWeq, hΩeq, hfrW,
      hfrO⟩
    have hfr_disj : Disjoint (frontier O) ((V₁ \ V₂) ∪ (V₂ \ V₁)) := disjoint_union_right.mpr
      ⟨disjoint_left.mpr fun z hz hv1 ↦ hz.2 (hO_open.interior_eq.symm ▸ hV₁_O hv1),
        hclO_disj_V₂.mono_left frontier_subset_closure⟩
    exact ⟨Ω, W, u₁, u₂, m, G, hp, hΩo, hΩc, hΩb,
      isSimplyConnected_of_isOpen_of_isConnected_compl_closure hΩo hΩb hΩc hu₁ (hWeq ▸ hWc)
        (hWeq ▸ hΩeq), hu₁, hWo, hWc, hWu, hu₂, hWeq, hΩeq,
      isConnected_frontier_of_isOpen_of_compl_closure hΩo hΩb hΩc hu₁ (hWeq ▸ hWc) (hWeq ▸ hΩeq),
      hfrW, hfr_disj.mono_left hfrO, hfrO.trans (frontier_subset_closure.trans hclO_thick),
      hG_seg, fun z ⟨_, hzK⟩ ↦ let ⟨r, hr, N, hd, hs⟩ := hO_strat z hzK
        ⟨r, hr, N, hd, fun w h ↦ hs ⟨hfrO h.1, h.2⟩⟩⟩
  by_cases hUv₂_bdd : IsBounded Uv₂
  · have hΩ₁_unbdd : ¬ IsBounded Ω₁ := hclUv₂c_eq ▸ fun hbdd ↦ NormedSpace.unbounded_univ ℝ ℂ
      (by simpa [union_compl_self] using hUv₂_bdd.closure.union hbdd)
    exact ⟨Uv₂, Ω₁, v₂, v₁, Or.inr ⟨rfl, rfl⟩, hUv₂_open, hUv₂_conn, hUv₂_bdd, hv₂_Uv₂,
      hΩ₁_open, hΩ₁_conn, hΩ₁_unbdd, hv₁_Ω₁, hclUv₂c_eq.symm, hUv₂_eq, hfr_eq, hfr_Uv₂_sub_O⟩
  · obtain ⟨R₁, hR₁⟩ := hΩ₀_bdd.closure.subset_closedBall (0 : ℂ)
    obtain ⟨z₀, hz₀_Uv₂, hz₀_out⟩ : ∃ z₀ ∈ Uv₂, z₀ ∈ (closedBall (0 : ℂ) R₁)ᶜ :=
      not_subset.mp fun hs ↦ hUv₂_bdd (isBounded_closedBall.subset hs)
    have hout_sub : (closedBall (0 : ℂ) R₁)ᶜ ⊆ Uv₂ := by
      dsimp only [Uv₂]; rw [connectedComponentIn_eq hz₀_Uv₂]
      exact (isPathConnected_compl_closedBall one_lt_rank_real_complex (0 : ℂ) R₁)
        |>.isConnected.isPreconnected.subset_connectedComponentIn hz₀_out
          (compl_subset_compl.mpr hR₁)
    have hΩ₁_bdd : IsBounded Ω₁ := isBounded_closedBall.subset fun z hz1 ↦
      by_contra fun hz_out ↦ connectedComponentIn_subset _ _ hz1 (subset_closure (hout_sub hz_out))
    exact ⟨Ω₁, Uv₂, v₁, v₂, Or.inl ⟨rfl, rfl⟩, hΩ₁_open, hΩ₁_conn, hΩ₁_bdd, hv₁_Ω₁, hUv₂_open,
      hUv₂_conn, hUv₂_bdd, hv₂_Uv₂, hclΩ₁c_eq.symm, rfl, hfr_eq.symm, hfr_eq.symm ▸ hfr_Uv₂_sub_O⟩

end PlanarSeparation
