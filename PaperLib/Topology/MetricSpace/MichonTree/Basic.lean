module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Perfect

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Michon Ultrametric Trees, Boundary Isometry, and Canonical Realizations

This module formalizes Michon's ultrametric tree theory (Michon 1985) for compact regular
ultrametric spaces without isolated points, establishes Michon's boundary isometry theorem, and
constructs the canonical tree realizations for ultrametric product spaces and $\mathbb{Z}_p$.

## Main declarations

* `PaperLib.Metric.IsRegularUltrametricOn`, `PaperLib.Metric.isRegularUltrametricOn_def`,
  `PaperLib.Metric.isRegularUltrametricOn_iff`, `PaperLib.Metric.isRegularUltrametricOn_self`
* `PaperLib.MichonVertex`, `PaperLib.MichonVertex.diam`, `PaperLib.MichonVertex.join`,
  `PaperLib.MichonVertex.children`, `PaperLib.MichonVertex.branching`,
  `PaperLib.MichonVertex.childContaining`, `PaperLib.MichonVertex.root`,
  `PaperLib.MichonVertex.parent`, `PaperLib.MichonVertex.sphere_eq_join_diff_child`
* `PaperLib.MichonBoundary`, `PaperLib.MichonBoundary.instMetricSpace`,
  `PaperLib.MichonBoundary.instIsUltrametricDist`, `PaperLib.michonBoundaryIsometryEquiv`
* `PaperLib.UltrametricProduct`, `PaperLib.IsUltrametricWeightSeq`,
  `PaperLib.UltrametricProduct.michonVertexEquiv`
* `PaperLib.PadicInt.instPerfectSpace`, `PaperLib.PadicInt.michonVertexEquiv`

## References

* G. Michon (1985), *Les Cantors réguliers*.
* A. S. Kechris (1995), *Classical Descriptive Set Theory*, Graduate Texts in Mathematics,
  Springer-Verlag, ISBN 0-387-94374-9, doi:10.1007/978-1-4612-4190-4.
* A. Yu. Khrennikov and S. V. Kozyrev (2005), *Wavelets on ultrametric spaces*,
  Appl. Comput. Harmon. Anal. 19, 61–76, doi:10.1016/j.acha.2005.02.001.
* J. Pearson and J. Bellissard (2009), *Noncommutative Riemannian geometry and diffusion on
  ultrametric Cantor sets*, J. Noncommut. Geom. 3, 447–480, doi:10.4171/jncg/43.
* Patrick Erik Bradley, *Vladimirov-Pearson Operators on $ζ$-regular Ultrametric Cantor Sets*,
  arXiv:2504.20753 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Topology

namespace PaperLib

/-! ### Regular ultrametrics -/

namespace Metric

/-- A metric space structure `m` on `(C, t)` is a *regular ultrametric* on `C` if `m`
satisfies the ultrametric inequality and induces the topology `t`. -/
@[expose]
def IsRegularUltrametricOn (C : Type*) [t : TopologicalSpace C] (m : MetricSpace C) : Prop :=
  @IsUltrametricDist C m.toDist ∧ m.toUniformSpace.toTopologicalSpace = t

/-- Explicit equational unfolding of `Metric.IsRegularUltrametricOn`. -/
theorem isRegularUltrametricOn_def (C : Type*) [t : TopologicalSpace C] (m : MetricSpace C) :
    IsRegularUltrametricOn C m =
      (@IsUltrametricDist C m.toDist ∧ m.toUniformSpace.toTopologicalSpace = t) := rfl

/-- Characterization of `Metric.IsRegularUltrametricOn`. -/
@[simp, grind =]
theorem isRegularUltrametricOn_iff (C : Type*) [t : TopologicalSpace C] (m : MetricSpace C) :
    IsRegularUltrametricOn C m ↔
      @IsUltrametricDist C m.toDist ∧ m.toUniformSpace.toTopologicalSpace = t := Iff.rfl

/-- Every ultrametric `MetricSpace` carries a regular ultrametric for its own topology. -/
theorem isRegularUltrametricOn_self (C : Type*) [MetricSpace C] [IsUltrametricDist C] :
    IsRegularUltrametricOn C ‹MetricSpace C› := ⟨‹IsUltrametricDist C›, rfl⟩

end Metric

/-! ### Michon tree vertices -/

/-- A vertex of the Michon tree associated with a metric space `C`: a closed ball
`Metric.closedBall x (dist x y)` for some pair of distinct points `x ≠ y` in `C`. -/
@[ext]
structure MichonVertex (C : Type*) [MetricSpace C] where
  /-- The clopen ultrametric vertex disc `[v] ⊆ C`. -/
  disc : Set C
  /-- Witness that `disc` is `Metric.closedBall x (dist x y)` for distinct points `x ≠ y`. -/
  exists_closedBall : ∃ x y : C, x ≠ y ∧ disc = _root_.Metric.closedBall x (dist x y)

namespace MichonVertex

section Basic

variable {C : Type*} [MetricSpace C]

/-- The metric diameter `diam ([v])` of a Michon vertex disc `[v]`. -/
@[expose] noncomputable def diam (v : MichonVertex C) : ℝ := _root_.Metric.diam v.disc

/-- Explicit equational unfolding of `MichonVertex.diam`. -/
theorem diam_def (v : MichonVertex C) : v.diam = _root_.Metric.diam v.disc := rfl

/-- Every Michon vertex disc is bounded. -/
theorem isBounded_disc (v : MichonVertex C) : Bornology.IsBounded v.disc :=
  let ⟨_, _, _, h⟩ := v.exists_closedBall; h ▸ _root_.Metric.isBounded_closedBall

/-- Every Michon vertex disc is nonempty. -/
theorem disc_nonempty (v : MichonVertex C) : v.disc.Nonempty :=
  let ⟨x, _, _, h⟩ := v.exists_closedBall; ⟨x, h ▸ _root_.Metric.mem_closedBall_self dist_nonneg⟩

instance : PartialOrder (MichonVertex C) where
  le w v := w.disc ⊆ v.disc
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h1 h2 := MichonVertex.ext (Subset.antisymm h1 h2)

/-- Order relation on `MichonVertex C` is inclusion of vertex discs. -/
theorem le_def {w v : MichonVertex C} : w ≤ v ↔ w.disc ⊆ v.disc := Iff.rfl

/-- Strict order relation on `MichonVertex C` is strict inclusion of vertex discs. -/
theorem lt_def {w v : MichonVertex C} : w < v ↔ w.disc ⊂ v.disc := Iff.rfl

/-- Diameter is monotone with respect to the Michon tree order. -/
theorem diam_mono {w v : MichonVertex C} (h : w ≤ v) : w.diam ≤ v.diam :=
  _root_.Metric.diam_mono h v.isBounded_disc

/-- The join vertex `x ∧ y` of two distinct points `x ≠ y` in `C`. -/
@[expose] def join (x y : C) (hxy : x ≠ y) : MichonVertex C :=
  ⟨_root_.Metric.closedBall x (dist x y), ⟨x, y, hxy, rfl⟩⟩

/-- The disc of `join x y hxy` is `Metric.closedBall x (dist x y)`. -/
@[simp] theorem join_disc (x y : C) (hxy : x ≠ y) :
    (join x y hxy).disc = _root_.Metric.closedBall x (dist x y) := rfl

/-- The first endpoint lies in the join disc. -/
theorem mem_join_left (x y : C) (hxy : x ≠ y) : x ∈ (join x y hxy).disc :=
  _root_.Metric.mem_closedBall_self dist_nonneg

/-- The second endpoint lies in the join disc. -/
theorem mem_join_right (x y : C) (hxy : x ≠ y) : y ∈ (join x y hxy).disc := by
  rw [join_disc, _root_.Metric.mem_closedBall, dist_comm]

end Basic

section Ultrametric

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]

private theorem diam_eq_dist_of_witness {v : MichonVertex C} {x y : C}
    (hdisc : v.disc = _root_.Metric.closedBall x (dist x y)) : v.diam = dist x y := by
  have hx : x ∈ v.disc := hdisc ▸ _root_.Metric.mem_closedBall_self dist_nonneg
  have hy : y ∈ v.disc := by rw [hdisc, _root_.Metric.mem_closedBall, dist_comm]
  refine le_antisymm ?_ (_root_.Metric.dist_le_diam_of_mem v.isBounded_disc hx hy)
  refine _root_.Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦ ?_
  rw [hdisc, _root_.Metric.mem_closedBall] at ha hb
  exact (IsUltrametricDist.dist_triangle_max a x b).trans (max_le ha (dist_comm b x ▸ hb))

/-- Every Michon vertex has strictly positive diameter. -/
@[simp]
theorem diam_pos (v : MichonVertex C) : 0 < v.diam := by
  obtain ⟨x, y, hxy, hdisc⟩ := v.exists_closedBall
  exact (diam_eq_dist_of_witness hdisc).symm ▸ dist_pos.mpr hxy

/-- Any point `x ∈ [v]` is a center of `[v]` with radius `v.diam`. -/
theorem disc_eq_closedBall_diam {v : MichonVertex C} {x : C} (hx : x ∈ v.disc) :
    v.disc = _root_.Metric.closedBall x v.diam := by
  obtain ⟨a, b, -, hdisc⟩ := v.exists_closedBall
  rw [diam_eq_dist_of_witness hdisc, hdisc]
  exact IsUltrametricDist.closedBall_eq_of_mem (hdisc ▸ hx)

/-- Every Michon vertex disc is clopen in `C`. -/
theorem isClopen_disc (v : MichonVertex C) : IsClopen v.disc := by
  obtain ⟨x, y, hxy, hdisc⟩ := v.exists_closedBall
  exact hdisc ▸ IsUltrametricDist.isClopen_closedBall x (dist_ne_zero.mpr hxy)

/-- Every Michon vertex disc contains two distinct points whose distance equals its diameter. -/
theorem exists_mem_dist_eq_diam (v : MichonVertex C) :
    ∃ x ∈ v.disc, ∃ y ∈ v.disc, x ≠ y ∧ dist x y = v.diam := by
  obtain ⟨x, y, hxy, hdisc⟩ := v.exists_closedBall
  refine ⟨x, hdisc ▸ _root_.Metric.mem_closedBall_self dist_nonneg, y, ?_, hxy,
    (diam_eq_dist_of_witness hdisc).symm⟩
  rw [hdisc, _root_.Metric.mem_closedBall, dist_comm]

/-- Strict inclusion of Michon vertices is equivalent to inclusion with smaller diameter. -/
theorem lt_iff_le_and_diam_lt {w v : MichonVertex C} :
    w < v ↔ w ≤ v ∧ w.diam < v.diam := by
  refine ⟨fun h ↦ ⟨h.le, lt_of_le_of_ne (diam_mono h.le) fun hdiam ↦ h.ne ?_⟩,
    fun ⟨hlev, hdiam⟩ ↦ lt_of_le_of_ne hlev fun heq ↦ hdiam.ne (by rw [heq])⟩
  obtain ⟨x, hx⟩ := w.disc_nonempty
  exact MichonVertex.ext <| by
    rw [disc_eq_closedBall_diam hx, disc_eq_closedBall_diam (h.le hx), hdiam]

/-- Any two Michon vertices are comparable or have disjoint discs. -/
theorem le_or_le_or_disjoint (u v : MichonVertex C) :
    u ≤ v ∨ v ≤ u ∨ Disjoint u.disc v.disc := by
  obtain ⟨xu, hxu⟩ := u.disc_nonempty
  obtain ⟨xv, hxv⟩ := v.disc_nonempty
  rw [le_def, le_def, disc_eq_closedBall_diam hxu, disc_eq_closedBall_diam hxv]
  exact IsUltrametricDist.closedBall_subset_trichotomy
    (x := xu) (y := xv) (r := u.diam) (s := v.diam)

/-- Two Michon vertices whose discs intersect are comparable. -/
theorem le_or_le_of_nonempty_inter {u v : MichonVertex C}
    (h : (u.disc ∩ v.disc).Nonempty) : u ≤ v ∨ v ≤ u :=
  (le_or_le_or_disjoint u v).imp_right fun h' ↦
    h'.resolve_right (Set.not_disjoint_iff_nonempty_inter.mpr h)

/-- The diameter of `join x y hxy` equals `dist x y`. -/
@[simp]
theorem join_diam (x y : C) (hxy : x ≠ y) : (join x y hxy).diam = dist x y :=
  diam_eq_dist_of_witness rfl

/-- The join of two distinct points is symmetric. -/
theorem join_symm (x y : C) (hxy : x ≠ y) : join x y hxy = join y x hxy.symm := by
  ext z
  rw [join_disc, join_disc, dist_comm y x]
  exact Set.ext_iff.mp
    (IsUltrametricDist.closedBall_eq_of_mem (_root_.Metric.mem_closedBall.mpr (dist_comm y x).le)) z

/-- A vertex `v` lies above `join x y hxy` iff both `x` and `y` belong to `v.disc`. -/
@[simp, grind =]
theorem join_le_iff {x y : C} (hxy : x ≠ y) {v : MichonVertex C} :
    join x y hxy ≤ v ↔ x ∈ v.disc ∧ y ∈ v.disc := by
  refine ⟨fun h ↦ ⟨h (mem_join_left x y hxy), h (mem_join_right x y hxy)⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  rw [le_def, join_disc, disc_eq_closedBall_diam hx]
  exact _root_.Metric.closedBall_subset_closedBall
    (_root_.Metric.dist_le_diam_of_mem v.isBounded_disc hx hy)

end Ultrametric

section Compact

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C] [CompactSpace C]

private theorem exists_mem_dist_eq_diam_of_isCompact_nontrivial {C' : Type*} [MetricSpace C']
    {K : Set C'} (hK : IsCompact K) (hKnt : K.Nontrivial) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ (∀ a ∈ K, ∀ b ∈ K, dist a b ≤ dist x y) ∧
      dist x y = _root_.Metric.diam K := by
  have hKne : K.Nonempty := hKnt.nonempty
  obtain ⟨⟨x, y⟩, hxyK, hmax⟩ :=
    (hK.prod hK).exists_isMaxOn (hKne.prod hKne) continuous_dist.continuousOn
  have hmax' : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ dist x y :=
    fun a ha b hb ↦ hmax (Set.mk_mem_prod ha hb)
  obtain ⟨a, ha, b, hb, hab⟩ := hKnt
  exact ⟨x, hxyK.1, y, hxyK.2,
    fun heq ↦ hab (dist_le_zero.mp (by simpa [heq] using hmax' a ha b hb)),
    hmax', le_antisymm (_root_.Metric.dist_le_diam_of_mem hK.isBounded hxyK.1 hxyK.2)
      (_root_.Metric.diam_le_of_forall_dist_le dist_nonneg hmax')⟩

/-- Every Michon vertex disc is compact when the ambient space is compact. -/
theorem isCompact_disc (v : MichonVertex C) : IsCompact v.disc :=
  v.isClopen_disc.isClosed.isCompact

/-- For any `ε > 0`, there are only finitely many Michon vertices of diameter at least `ε`. -/
theorem finite_diam_ge {ε : ℝ} (hε : 0 < ε) : {v : MichonVertex C | ε ≤ v.diam}.Finite := by
  obtain ⟨F, hF_fin, hF_cov⟩ := _root_.Metric.totallyBounded_iff.mp
    (isCompact_univ : IsCompact (Set.univ : Set C)).totallyBounded (ε / 2) (half_pos hε)
  let t : Finset C := hF_fin.toFinset
  let f : {p : t × t // (p.1 : C) ≠ (p.2 : C)} → MichonVertex C :=
    fun p ↦ join p.val.1.val p.val.2.val p.property
  have hcov : ∀ z : C, ∃ c ∈ t, dist z c < ε / 2 := fun z ↦ by
    obtain ⟨c, hcF, hzc⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ z))
    exact ⟨c, hF_fin.mem_toFinset.mpr hcF, hzc⟩
  refine (Set.finite_range f).subset fun v hv ↦ ?_
  have hεv : ε ≤ v.diam := hv
  obtain ⟨x, hx, y, _hy, _, hxy⟩ := v.exists_mem_dist_eq_diam
  obtain ⟨cx, hcx, hxcx⟩ := hcov x
  obtain ⟨cy, hcy, hycy⟩ := hcov y
  have hlt1 : dist y cy < dist x y := hycy.trans_le ((half_le_self hε.le).trans (hεv.trans hxy.ge))
  have hxc_eq : dist x cy = dist x y := by
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist x y cy hlt1.ne.symm, max_eq_left hlt1.le]
  have hlt2 : dist cx x < dist x cy := by
    rw [hxc_eq, dist_comm]; exact hxcx.trans_le ((half_le_self hε.le).trans (hεv.trans hxy.ge))
  have hcxcy_eq : dist cx cy = dist x y := by
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist cx x cy hlt2.ne,
      max_eq_right hlt2.le, hxc_eq]
  have hne : cx ≠ cy := fun h ↦ by
    have hpos : (0 : ℝ) < dist x y := hxy.symm ▸ v.diam_pos
    rw [← hcxcy_eq, h, dist_self] at hpos; exact hpos.false
  have hcx_mem : cx ∈ v.disc := by
    rw [disc_eq_closedBall_diam hx, _root_.Metric.mem_closedBall,
      ← hxy]; exact (hlt2.trans_eq hxc_eq).le
  refine ⟨⟨(⟨cx, hcx⟩, ⟨cy, hcy⟩), hne⟩, MichonVertex.ext ?_⟩
  simp only [f, join_disc]
  rw [disc_eq_closedBall_diam hcx_mem, hcxcy_eq, hxy]

instance instCountableMichonVertex : Countable (MichonVertex C) := by
  have huniv : (Set.univ : Set (MichonVertex C)) ⊆
      ⋃ n : ℕ, {v : MichonVertex C | (1 : ℝ) / ((n : ℝ) + 1) ≤ v.diam} := fun v _ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt v.diam_pos
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  exact Set.countable_univ_iff.mp <| (Set.countable_iUnion fun n : ℕ ↦
    (finite_diam_ge (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))).countable).mono
    huniv

/-- Every Michon vertex has only finitely many ancestors. -/
theorem finite_Ici (v : MichonVertex C) : (Set.Ici v).Finite :=
  (finite_diam_ge v.diam_pos).subset fun _ hw ↦ diam_mono hw

/-- Every Michon vertex has only finitely many strict ancestors. -/
theorem finite_Ioi (v : MichonVertex C) : (Set.Ioi v).Finite :=
  (finite_Ici v).subset Set.Ioi_subset_Ici_self

end Compact

section CompactPerfect

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C] [CompactSpace C] [PerfectSpace C]

private theorem exists_closedBall_ball_diam (v : MichonVertex C) (x : C) :
    ∃ a b : C, a ≠ b ∧ _root_.Metric.ball x v.diam = _root_.Metric.closedBall a (dist a b) := by
  have hK : IsCompact (_root_.Metric.ball x v.diam) :=
    (IsUltrametricDist.isClopen_ball x v.diam).isClosed.isCompact
  obtain ⟨y, hyball, hyx⟩ := (PerfectSpace.not_isolated x).nonempty_of_mem
    (sdiff_mem_nhdsWithin_compl (_root_.Metric.ball_mem_nhds x v.diam_pos) {x})
  obtain ⟨a, ha, b, hb, hab, hmax, _⟩ := exists_mem_dist_eq_diam_of_isCompact_nontrivial hK
    ⟨x, _root_.Metric.mem_ball_self v.diam_pos, y, hyball, Ne.symm hyx⟩
  refine ⟨a, b, hab,
    Set.Subset.antisymm (fun z hz ↦ _root_.Metric.mem_closedBall.mpr (hmax z hz a ha)) ?_⟩
  have hball_eq : _root_.Metric.ball x v.diam = _root_.Metric.ball a v.diam :=
    IsUltrametricDist.ball_eq_of_mem ha
  have hdab : dist a b < v.diam := by
    rw [hball_eq, _root_.Metric.mem_ball, dist_comm] at hb; exact hb
  exact fun z hz ↦ by
    rw [hball_eq, _root_.Metric.mem_ball]
    exact (_root_.Metric.mem_closedBall.mp hz).trans_lt hdab

/-- The unique child vertex of `v` containing `x ∈ v.disc`, given by `Metric.ball x v.diam`. -/
@[expose] noncomputable def childContaining (v : MichonVertex C) (x : C) (_hx : x ∈ v.disc) :
    MichonVertex C :=
  ⟨_root_.Metric.ball x v.diam, by exact exists_closedBall_ball_diam v x⟩

/-- The disc of `v.childContaining x hx` is the open ball `Metric.ball x v.diam`. -/
@[simp]
theorem childContaining_disc_eq_ball (v : MichonVertex C) {x : C} (hx : x ∈ v.disc) :
    (v.childContaining x hx).disc = _root_.Metric.ball x v.diam := rfl

/-- A point `x ∈ v.disc` belongs to `(v.childContaining x hx).disc`. -/
theorem mem_childContaining_disc (v : MichonVertex C) {x : C} (hx : x ∈ v.disc) :
    x ∈ (v.childContaining x hx).disc := _root_.Metric.mem_ball_self v.diam_pos

private theorem childContaining_lt (v : MichonVertex C) {x : C} (hx : x ∈ v.disc) :
    v.childContaining x hx < v := by
  rw [lt_def, childContaining_disc_eq_ball, disc_eq_closedBall_diam hx, Set.ssubset_iff_subset_ne]
  refine ⟨_root_.Metric.ball_subset_closedBall, fun h ↦ ?_⟩
  obtain ⟨a, ha, b, hb, _, hab⟩ := v.exists_mem_dist_eq_diam
  rw [disc_eq_closedBall_diam hx, ← h, _root_.Metric.mem_ball] at ha hb
  exact hab.not_lt
    ((IsUltrametricDist.dist_triangle_max a x b).trans_lt (max_lt ha (dist_comm b x ▸ hb)))

private theorem le_of_childContaining_lt (v : MichonVertex C) {x : C} (hx : x ∈ v.disc)
    {w : MichonVertex C} (hw : v.childContaining x hx < w) : v ≤ w := by
  obtain ⟨z, hzw, hznot⟩ := (Set.ssubset_iff_exists.mp hw).2
  rw [childContaining_disc_eq_ball, _root_.Metric.mem_ball, not_lt] at hznot
  have hxw : x ∈ w.disc := hw.le (v.mem_childContaining_disc hx)
  rw [le_def, disc_eq_closedBall_diam hx, disc_eq_closedBall_diam hxw]
  exact _root_.Metric.closedBall_subset_closedBall
    (hznot.trans (_root_.Metric.dist_le_diam_of_mem w.isBounded_disc hzw hxw))

private theorem finite_children_set (v : MichonVertex C) :
    {u : MichonVertex C | u < v ∧ ∀ w, u < w → v ≤ w}.Finite := by
  obtain ⟨F, _, hF_fin, hF_cov⟩ := v.isCompact_disc.elim_finite_subcover_image
    (b := v.disc) (c := fun x ↦ _root_.Metric.ball x v.diam) (fun _ _ ↦ _root_.Metric.isOpen_ball)
    fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, _root_.Metric.mem_ball_self v.diam_pos⟩
  refine ((hF_fin.image fun x ↦ _root_.Metric.ball x v.diam).preimage
    (Function.Injective.injOn (fun _ _ h ↦ MichonVertex.ext h))).subset ?_
  intro u ⟨huv, hmin⟩
  obtain ⟨x, hxu⟩ := u.disc_nonempty
  have hxv : x ∈ v.disc := huv.le hxu
  have hu_le : u ≤ v.childContaining x hxv := by
    rw [le_def, disc_eq_closedBall_diam hxu, childContaining_disc_eq_ball]
    exact fun z hz ↦ (_root_.Metric.mem_closedBall.mp hz).trans_lt (lt_iff_le_and_diam_lt.mp huv).2
  have hu_eq : u = v.childContaining x hxv := le_antisymm hu_le <| by
    by_contra hnot
    exact absurd (hmin _ (lt_of_le_of_ne hu_le fun heq ↦ hnot heq.ge))
      (childContaining_lt v hxv).not_ge
  obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF_cov hxv)
  exact ⟨c, hcF, hu_eq ▸ IsUltrametricDist.ball_eq_of_mem hxc⟩

/-- The finite set of immediate child vertices of `v` in the Michon tree. -/
noncomputable def children (v : MichonVertex C) : Finset (MichonVertex C) :=
  (finite_children_set v).toFinset

/-- A vertex `u` is a child of `v` iff `u < v` and every strict ancestor of `u` lies above `v`.
-/
@[grind =]
theorem mem_children_iff {u v : MichonVertex C} :
    u ∈ v.children ↔ u < v ∧ ∀ w, u < w → v ≤ w := (finite_children_set v).mem_toFinset

/-- For any `x ∈ v.disc`, `v.childContaining x hx` is a child of `v`. -/
theorem childContaining_mem_children (v : MichonVertex C) {x : C} (hx : x ∈ v.disc) :
    v.childContaining x hx ∈ v.children :=
  mem_children_iff.mpr ⟨childContaining_lt v hx, fun _ hw ↦ le_of_childContaining_lt v hx hw⟩

/-- The branching number `branching v` is the cardinality of `v.children`. -/
@[expose] noncomputable def branching (v : MichonVertex C) : ℕ := v.children.card

/-- Explicit equational unfolding of `MichonVertex.branching`. -/
theorem branching_def (v : MichonVertex C) : v.branching = v.children.card := rfl

/-- Every Michon vertex has at least two children. -/
theorem two_le_branching (v : MichonVertex C) : 2 ≤ v.branching := by
  obtain ⟨x, hx, y, hy, _, hd⟩ := v.exists_mem_dist_eq_diam
  refine Finset.one_lt_card.mpr ⟨_, v.childContaining_mem_children hx,
    _, v.childContaining_mem_children hy, fun heq ↦ ?_⟩
  have hy_in : y ∈ (v.childContaining x hx).disc := heq ▸ v.mem_childContaining_disc hy
  rw [childContaining_disc_eq_ball, _root_.Metric.mem_ball, dist_comm, hd] at hy_in
  exact hy_in.false

/-- The discs of the children of `v` cover `v.disc`. -/
theorem biUnion_children_disc (v : MichonVertex C) : (⋃ u ∈ v.children, u.disc) = v.disc := by
  ext x; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨u, hu, hxu⟩ ↦ (mem_children_iff.mp hu).1.le hxu,
    fun hx ↦ ⟨v.childContaining x hx, v.childContaining_mem_children hx,
      v.mem_childContaining_disc hx⟩⟩

/-- Distinct children of `v` have pairwise disjoint discs. -/
theorem pairwiseDisjoint_children_disc (v : MichonVertex C) :
    (v.children : Set (MichonVertex C)).PairwiseDisjoint MichonVertex.disc := by
  intro u₁ hu₁ u₂ hu₂ hne
  have h1 := mem_children_iff.mp (Finset.mem_coe.mp hu₁)
  have h2 := mem_children_iff.mp (Finset.mem_coe.mp hu₂)
  rcases le_or_le_or_disjoint u₁ u₂ with h12 | h21 | hdisj
  · exact absurd (h1.2 _ (lt_of_le_of_ne h12 hne)) h2.1.not_ge
  · exact absurd (h2.2 _ (lt_of_le_of_ne h21 hne.symm)) h1.1.not_ge
  · exact hdisj

/-- Any child `u ∈ v.children` containing `x ∈ v.disc` equals `v.childContaining x hx`. -/
theorem eq_childContaining_of_mem {v u : MichonVertex C} {x : C}
    (hx : x ∈ v.disc) (hu : u ∈ v.children) (hxu : x ∈ u.disc) :
    u = v.childContaining x hx := by
  by_contra hne
  exact Set.disjoint_left.mp
    (v.pairwiseDisjoint_children_disc hu (v.childContaining_mem_children hx) hne)
    hxu (v.mem_childContaining_disc hx)

/-- Points lying in distinct children of `v` are at distance `v.diam`. -/
theorem dist_eq_diam_of_mem_children_ne {v u₁ u₂ : MichonVertex C}
    (hu₁ : u₁ ∈ v.children) (hu₂ : u₂ ∈ v.children) (hne : u₁ ≠ u₂)
    {x y : C} (hx : x ∈ u₁.disc) (hy : y ∈ u₂.disc) : dist x y = v.diam := by
  have hxv : x ∈ v.disc := (mem_children_iff.mp hu₁).1.le hx
  have hyv : y ∈ v.disc := (mem_children_iff.mp hu₂).1.le hy
  refine le_antisymm (_root_.Metric.dist_le_diam_of_mem v.isBounded_disc hxv hyv) ?_
  have hu₁_eq : u₁ = v.childContaining x hxv := eq_childContaining_of_mem hxv hu₁ hx
  have hynot : y ∉ u₁.disc :=
    Set.disjoint_right.mp (v.pairwiseDisjoint_children_disc hu₁ hu₂ hne) hy
  rw [hu₁_eq, childContaining_disc_eq_ball, _root_.Metric.mem_ball, dist_comm, not_lt] at hynot
  exact hynot

/-- The sphere `Metric.sphere x (dist x y)` equals `[x ∧ y]` minus the child disc containing `x`.
-/
theorem sphere_eq_join_diff_child {x y : C} (hxy : x ≠ y) :
    _root_.Metric.sphere x (dist x y) =
      (join x y hxy).disc \ ((join x y hxy).childContaining x (mem_join_left x y hxy)).disc := by
  rw [join_disc, childContaining_disc_eq_ball, join_diam, _root_.Metric.closedBall_sdiff_ball]

end CompactPerfect

section Root

variable {C : Type*} [MetricSpace C] [Nonempty C] [CompactSpace C] [PerfectSpace C]

private theorem exists_closedBall_univ :
    ∃ x y : C, x ≠ y ∧ (Set.univ : Set C) = _root_.Metric.closedBall x (dist x y) := by
  obtain ⟨x₀⟩ := ‹Nonempty C›
  obtain ⟨y₀, -, hy₀⟩ := (PerfectSpace.not_isolated x₀).nonempty_of_mem
    (sdiff_mem_nhdsWithin_compl Filter.univ_mem {x₀})
  obtain ⟨x, -, y, -, hxy, hmax, _⟩ := exists_mem_dist_eq_diam_of_isCompact_nontrivial
    isCompact_univ ⟨x₀, trivial, y₀, trivial, Ne.symm hy₀⟩
  exact ⟨x, y, hxy, Set.Subset.antisymm
    (fun z _ ↦ _root_.Metric.mem_closedBall.mpr (hmax z trivial x trivial)) (Set.subset_univ _)⟩

variable (C) in
/-- The root vertex of the Michon tree, whose disc is the entire space `C`. -/
@[expose] noncomputable def root : MichonVertex C :=
  ⟨Set.univ, by exact exists_closedBall_univ⟩

/-- The disc of the root vertex is `Set.univ`. -/
@[simp] theorem root_disc : (root C).disc = Set.univ := rfl

/-- The diameter of the root vertex equals `Metric.diam (Set.univ : Set C)`. -/
@[simp] theorem root_diam : (root C).diam = _root_.Metric.diam (Set.univ : Set C) := rfl

noncomputable instance : OrderTop (MichonVertex C) where
  top := root C
  le_top v := Set.subset_univ v.disc

/-- Every Michon vertex lies below `MichonVertex.root C`. -/
theorem le_root (v : MichonVertex C) : v ≤ root C := le_top

end Root

section Parent

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]
  [Nonempty C] [CompactSpace C] [PerfectSpace C]

private theorem exists_parent {v : MichonVertex C} (hv : v ≠ root C) :
    ∃ p : MichonVertex C, v < p ∧ ∀ w, v < w → p ≤ w := by
  have hne : (finite_Ioi v).toFinset.Nonempty :=
    ⟨root C, (finite_Ioi v).mem_toFinset.mpr (lt_top_iff_ne_top.mpr hv)⟩
  obtain ⟨p, hp, hmin⟩ := (finite_Ioi v).toFinset.exists_min_image diam hne
  have hvp : v < p := (finite_Ioi v).mem_toFinset.mp hp
  refine ⟨p, hvp, fun w hvw ↦ ?_⟩
  have hinter : (p.disc ∩ w.disc).Nonempty := by
    obtain ⟨x, hx⟩ := v.disc_nonempty
    exact ⟨x, hvp.le hx, hvw.le hx⟩
  rcases le_or_le_of_nonempty_inter hinter with hpw | hwp
  · exact hpw
  · by_cases hpeq : w = p
    · exact hpeq.symm.le
    · exact absurd (lt_iff_le_and_diam_lt.mp (lt_of_le_of_ne hwp hpeq)).2
        (not_lt_of_ge (hmin w ((finite_Ioi v).mem_toFinset.mpr hvw)))

/-- The immediate parent of any non-root vertex `v ≠ MichonVertex.root C`. -/
noncomputable def parent (v : MichonVertex C) (hv : v ≠ root C) : MichonVertex C :=
  Classical.choose (exists_parent hv)

/-- Every non-root vertex is strictly below its parent. -/
theorem lt_parent (v : MichonVertex C) (hv : v ≠ root C) : v < v.parent hv :=
  (Classical.choose_spec (exists_parent hv)).1

/-- The parent of `v` is the least strict ancestor of `v`. -/
theorem parent_le_of_lt {v w : MichonVertex C} (hv : v ≠ root C) (hvw : v < w) :
    v.parent hv ≤ w := (Classical.choose_spec (exists_parent hv)).2 w hvw

/-- Characterization of the parent of a non-root vertex. -/
theorem parent_eq_iff {v p : MichonVertex C} (hv : v ≠ root C) :
    v.parent hv = p ↔ v < p ∧ ∀ w, v < w → p ≤ w :=
  ⟨fun h ↦ h ▸ Classical.choose_spec (exists_parent hv), fun ⟨hvp, hmin⟩ ↦
    le_antisymm (parent_le_of_lt hv hvp) (hmin _ (lt_parent v hv))⟩

/-- A vertex `u` is a child of `v` iff `u` is non-root and its parent is `v`. -/
theorem mem_children_iff_parent_eq {u v : MichonVertex C} :
    u ∈ v.children ↔ ∃ hu : u ≠ root C, u.parent hu = v := by
  rw [mem_children_iff]
  refine ⟨fun ⟨huv, hmin⟩ ↦ ?_, fun ⟨hu, h⟩ ↦ (parent_eq_iff hu).mp h⟩
  have hu : u ≠ root C := ne_top_of_lt (huv.trans_le le_top)
  exact ⟨hu, (parent_eq_iff hu).mpr ⟨huv, hmin⟩⟩

end Parent

end MichonVertex

/-! ### Michon boundary and boundary isometry -/

/-- A point of the boundary of the Michon tree of `C`: an infinite descending ray of vertices
starting at `MichonVertex.root C`, advancing to a child at each step. -/
@[ext]
structure MichonBoundary (C : Type*) [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] where
  /-- The infinite descending ray `n ↦ γ.ray n` of Michon vertices. -/
  ray : ℕ → MichonVertex C
  /-- Every boundary ray begins at the root vertex. -/
  ray_zero : ray 0 = MichonVertex.root C
  /-- Each consecutive vertex in the ray is an immediate child of the previous one. -/
  ray_succ : ∀ n : ℕ, ray (n + 1) ∈ (ray n).children

namespace MichonBoundary

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]
  [Nonempty C] [CompactSpace C] [PerfectSpace C]

/-- A boundary ray is strictly decreasing in the Michon tree order. -/
theorem strictAnti_ray (γ : MichonBoundary C) : StrictAnti γ.ray :=
  strictAnti_nat_of_succ_lt fun n ↦ (MichonVertex.mem_children_iff.mp (γ.ray_succ n)).1

/-- The diameters along any boundary ray are strictly decreasing. -/
theorem strictAnti_diam (γ : MichonBoundary C) : StrictAnti fun n ↦ (γ.ray n).diam :=
  strictAnti_nat_of_succ_lt fun n ↦
    (MichonVertex.lt_iff_le_and_diam_lt.mp
      (MichonVertex.mem_children_iff.mp (γ.ray_succ n)).1).2

/-- The diameters along any boundary ray converge to `0`. -/
theorem tendsto_diam (γ : MichonBoundary C) : Tendsto (fun n ↦ (γ.ray n).diam) atTop (𝓝 0) := by
  rw [_root_.Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := ((MichonVertex.finite_diam_ge hε).preimage
    γ.strictAnti_ray.injective.injOn).bddAbove
  refine ⟨M + 1, fun n hn ↦ ?_⟩
  have hlt : (γ.ray n).diam < ε := not_le.mp fun hnot ↦ (not_le_of_gt hn) (hM hnot)
  simpa [Real.dist_eq, abs_of_pos (γ.ray n).diam_pos] using hlt

private theorem ray_eq_of_le_eq {γ₁ γ₂ : MichonBoundary C} {k m : ℕ}
    (hkm : k ≤ m) (heq : γ₁.ray m = γ₂.ray m) : γ₁.ray k = γ₂.ray k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using heq
  | succ d ih =>
    apply ih (Nat.le_add_right k d)
    have h1 := MichonVertex.mem_children_iff.mp (γ₁.ray_succ (k + d))
    have h2 := MichonVertex.mem_children_iff.mp (γ₂.ray_succ (k + d))
    change γ₁.ray (k + d + 1) = γ₂.ray (k + d + 1) at heq
    rw [heq] at h1
    exact le_antisymm (h1.2 _ h2.1) (h2.2 _ h1.1)

/-- The deepest common ancestor level of two boundary rays (returning `0` when `γ₁ = γ₂`). -/
noncomputable def splitDepth (γ₁ γ₂ : MichonBoundary C) : ℕ :=
  @dite _ (γ₁ = γ₂) (Classical.propDecidable _) (fun _ ↦ 0) fun h ↦
    @Nat.find _ (fun _ ↦ Classical.propDecidable _)
      (Function.ne_iff.mp (fun h' ↦ h (MichonBoundary.ext h'))) - 1

private theorem splitDepth_spec {γ₁ γ₂ : MichonBoundary C} (hne : γ₁ ≠ γ₂) :
    γ₁.ray (splitDepth γ₁ γ₂) = γ₂.ray (splitDepth γ₁ γ₂) ∧
      γ₁.ray (splitDepth γ₁ γ₂ + 1) ≠ γ₂.ray (splitDepth γ₁ γ₂ + 1) ∧
      ∀ m : ℕ, γ₁.ray m = γ₂.ray m ↔ m ≤ splitDepth γ₁ γ₂ := by
  have hex : ∃ n : ℕ, γ₁.ray n ≠ γ₂.ray n :=
    Function.ne_iff.mp fun h' ↦ hne (MichonBoundary.ext h')
  let k : ℕ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
  have hk_ne : γ₁.ray k ≠ γ₂.ray k := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_ne (by rw [hk0, γ₁.ray_zero, γ₂.ray_zero])
  have hsd : splitDepth γ₁ γ₂ = k - 1 := by
    rw [splitDepth]
    split_ifs with h
    · exact absurd h hne
    · rfl
  have heq : γ₁.ray (splitDepth γ₁ γ₂) = γ₂.ray (splitDepth γ₁ γ₂) := by
    by_contra hcon
    exact @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex _ (by omega) hcon
  refine ⟨heq, (hsd ▸ Nat.sub_add_cancel hk_pos) ▸ hk_ne,
    fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ray_eq_of_le_eq hm heq⟩⟩
  by_contra hnot; exact hk_ne (ray_eq_of_le_eq (by omega) hm)

private theorem splitDepth_comm (γ₁ γ₂ : MichonBoundary C) :
    splitDepth γ₁ γ₂ = splitDepth γ₂ γ₁ := by
  by_cases h : γ₁ = γ₂
  · subst h; rfl
  exact le_antisymm
    (((splitDepth_spec (Ne.symm h)).2.2 _).mp (splitDepth_spec h).1.symm)
    (((splitDepth_spec h).2.2 _).mp (splitDepth_spec (Ne.symm h)).1.symm)

private theorem dist_nonneg_aux (γ₁ γ₂ : MichonBoundary C) :
    0 ≤ @ite _ (γ₁ = γ₂) (Classical.propDecidable _) (0 : ℝ) (γ₁.ray (splitDepth γ₁ γ₂)).diam := by
  split_ifs
  · exact le_rfl
  · exact (γ₁.ray (splitDepth γ₁ γ₂)).diam_pos.le

private theorem dist_triangle_max_aux (γ₁ γ₂ γ₃ : MichonBoundary C) :
    @ite _ (γ₁ = γ₃) (Classical.propDecidable _) (0 : ℝ) (γ₁.ray (splitDepth γ₁ γ₃)).diam ≤
      max (@ite _ (γ₁ = γ₂) (Classical.propDecidable _) (0 : ℝ) (γ₁.ray (splitDepth γ₁ γ₂)).diam)
        (@ite _ (γ₂ = γ₃) (Classical.propDecidable _) (0 : ℝ)
          (γ₂.ray (splitDepth γ₂ γ₃)).diam) := by
  by_cases h13 : γ₁ = γ₃
  · subst h13; simp only [↓reduceIte]; exact le_max_of_le_left (dist_nonneg_aux γ₁ γ₂)
  by_cases h12 : γ₁ = γ₂; · subst h12; exact le_max_right _ _
  by_cases h23 : γ₂ = γ₃; · subst h23; exact le_max_left _ _
  have h1 := (splitDepth_spec h12).1
  have hk_eq := (ray_eq_of_le_eq (min_le_left _ _) h1).trans
    (ray_eq_of_le_eq (min_le_right _ _) (splitDepth_spec h23).1)
  have hdiam_le := γ₁.strictAnti_diam.antitone (((splitDepth_spec h13).2.2 _).mp hk_eq)
  split_ifs
  refine hdiam_le.trans ?_
  rcases le_total (splitDepth γ₁ γ₂) (splitDepth γ₂ γ₃) with hle | hle
  · rw [min_eq_left hle]; exact le_max_left _ _
  · rw [min_eq_right hle, ray_eq_of_le_eq hle h1]; exact le_max_right _ _

noncomputable instance instMetricSpace : MetricSpace (MichonBoundary C) where
  dist γ₁ γ₂ := @ite _ (γ₁ = γ₂) (Classical.propDecidable _) 0 (γ₁.ray (splitDepth γ₁ γ₂)).diam
  dist_self γ := by simp
  dist_comm γ₁ γ₂ := by
    by_cases h : γ₁ = γ₂; · subst h; simp
    simp only [h, Ne.symm h, ↓reduceIte, splitDepth_comm γ₁ γ₂, (splitDepth_spec (Ne.symm h)).1]
  dist_triangle γ₁ γ₂ γ₃ := by
    exact (dist_triangle_max_aux γ₁ γ₂ γ₃).trans
      (max_le (le_add_of_nonneg_right (dist_nonneg_aux γ₂ γ₃))
        (le_add_of_nonneg_left (dist_nonneg_aux γ₁ γ₂)))
  eq_of_dist_eq_zero {γ₁ γ₂} h := by
    by_contra hne
    change @ite _ (γ₁ = γ₂) (Classical.propDecidable _) (0 : ℝ)
      (γ₁.ray (splitDepth γ₁ γ₂)).diam = 0 at h
    split_ifs at h; exact (γ₁.ray (splitDepth γ₁ γ₂)).diam_pos.ne' h

instance instIsUltrametricDist : IsUltrametricDist (MichonBoundary C) where
  dist_triangle_max := dist_triangle_max_aux

/-- Distance formula for distinct rays in `MichonBoundary C`. -/
theorem dist_eq_of_ne {γ₁ γ₂ : MichonBoundary C} (h : γ₁ ≠ γ₂) :
    dist γ₁ γ₂ = (γ₁.ray (splitDepth γ₁ γ₂)).diam := by
  change @ite _ (γ₁ = γ₂) (Classical.propDecidable _) (0 : ℝ)
    (γ₁.ray (splitDepth γ₁ γ₂)).diam = _
  split_ifs with heq
  · exact absurd heq h
  · rfl

/-- Explicit equational unfolding of `dist` on `MichonBoundary C`. -/
theorem dist_def (γ₁ γ₂ : MichonBoundary C) :
    dist γ₁ γ₂ = @ite _ (γ₁ = γ₂) (Classical.propDecidable _) (0 : ℝ)
      (γ₁.ray (splitDepth γ₁ γ₂)).diam := rfl

private theorem exists_unique_mem_iInter_disc (γ : MichonBoundary C) :
    ∃! x : C, ∀ n : ℕ, x ∈ (γ.ray n).disc := by
  have hne : (⋂ n : ℕ, (γ.ray n).disc).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (γ.ray n).disc) (fun n ↦ (γ.strictAnti_ray (Nat.lt_succ_self n)).le)
      (fun n ↦ (γ.ray n).disc_nonempty) (γ.ray 0).isCompact_disc
      fun n ↦ (γ.ray n).isClopen_disc.isClosed
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, mem_iInter.mp hx, fun y hy ↦ eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := _root_.Metric.tendsto_atTop.mp γ.tendsto_diam ε hε
  have hdiam_le : (γ.ray n).diam < ε := by
    simpa [Real.dist_eq, abs_of_pos (γ.ray n).diam_pos] using hn n le_rfl
  exact ((_root_.Metric.dist_le_diam_of_mem (γ.ray n).isBounded_disc (hy n)
    (mem_iInter.mp hx n)).trans_lt hdiam_le).le

/-- The unique point of `C` lying in the intersection of all discs along the ray `γ`. -/
noncomputable def toPoint (γ : MichonBoundary C) : C :=
  Classical.choose (exists_unique_mem_iInter_disc γ).exists

/-- `γ.toPoint` belongs to `(γ.ray n).disc` for every `n : ℕ`. -/
theorem toPoint_mem_disc (γ : MichonBoundary C) (n : ℕ) : γ.toPoint ∈ (γ.ray n).disc :=
  Classical.choose_spec (exists_unique_mem_iInter_disc γ).exists n

/-- Any point lying in all discs `(γ.ray n).disc` equals `γ.toPoint`. -/
theorem eq_toPoint_of_forall_mem_disc {γ : MichonBoundary C} {x : C}
    (hx : ∀ n : ℕ, x ∈ (γ.ray n).disc) : x = γ.toPoint :=
  (exists_unique_mem_iInter_disc γ).unique hx γ.toPoint_mem_disc

private noncomputable def rayAt (x : C) : ℕ → {v : MichonVertex C // x ∈ v.disc}
  | 0 => ⟨MichonVertex.root C, by simp⟩
  | n + 1 => let prev := rayAt x n
    ⟨prev.val.childContaining x prev.property, prev.val.mem_childContaining_disc prev.property⟩

/-- The canonical boundary ray determined by `x : C`, taking `childContaining` at each level. -/
noncomputable def ofPoint (x : C) : MichonBoundary C where
  ray n := (rayAt x n).val
  ray_zero := rfl
  ray_succ n := (rayAt x n).val.childContaining_mem_children (rayAt x n).property

/-- A point `x : C` lies in every disc along `MichonBoundary.ofPoint x`. -/
theorem mem_ofPoint_disc (x : C) (n : ℕ) : x ∈ ((ofPoint x).ray n).disc := (rayAt x n).property

private theorem toPoint_ofPoint (x : C) : (ofPoint x).toPoint = x :=
  (eq_toPoint_of_forall_mem_disc (mem_ofPoint_disc x)).symm

private theorem ofPoint_toPoint (γ : MichonBoundary C) : ofPoint γ.toPoint = γ := by
  refine MichonBoundary.ext (funext fun n ↦ ?_)
  induction n with
  | zero => rw [(ofPoint γ.toPoint).ray_zero, γ.ray_zero]
  | succ n ih =>
    have hmem_n : γ.toPoint ∈ (γ.ray n).disc := γ.toPoint_mem_disc n
    have h1 : (ofPoint γ.toPoint).ray (n + 1) ∈ (γ.ray n).children := by
      rw [← ih]; exact (ofPoint γ.toPoint).ray_succ n
    rw [MichonVertex.eq_childContaining_of_mem hmem_n h1 (mem_ofPoint_disc γ.toPoint (n + 1)),
      MichonVertex.eq_childContaining_of_mem hmem_n (γ.ray_succ n) (γ.toPoint_mem_disc (n + 1))]

private theorem isometry_toPoint : Isometry (toPoint : MichonBoundary C → C) := by
  refine Isometry.of_dist_eq fun γ₁ γ₂ ↦ ?_
  by_cases h : γ₁ = γ₂
  · subst h; simp
  obtain ⟨heq, hne, _⟩ := splitDepth_spec h
  have hu₁ : γ₁.ray (splitDepth γ₁ γ₂ + 1) ∈ (γ₁.ray (splitDepth γ₁ γ₂)).children :=
    γ₁.ray_succ (splitDepth γ₁ γ₂)
  have hu₂ : γ₂.ray (splitDepth γ₁ γ₂ + 1) ∈ (γ₁.ray (splitDepth γ₁ γ₂)).children := by
    rw [heq]; exact γ₂.ray_succ (splitDepth γ₁ γ₂)
  rw [dist_eq_of_ne h]
  exact MichonVertex.dist_eq_diam_of_mem_children_ne hu₁ hu₂ hne
    (γ₁.toPoint_mem_disc _) (γ₂.toPoint_mem_disc _)

end MichonBoundary

/-- **Michon's boundary isometry theorem**: `MichonBoundary C ≃ᵢ C` for any nonempty compact
regular ultrametric space `C` without isolated points. -/
@[expose] noncomputable def michonBoundaryIsometryEquiv (C : Type*) [MetricSpace C]
    [IsUltrametricDist C] [Nonempty C] [CompactSpace C] [PerfectSpace C] :
    MichonBoundary C ≃ᵢ C where
  toFun := MichonBoundary.toPoint
  invFun := MichonBoundary.ofPoint
  left_inv := by exact MichonBoundary.ofPoint_toPoint
  right_inv := by exact MichonBoundary.toPoint_ofPoint
  isometry_toFun := by exact MichonBoundary.isometry_toPoint

section MichonBoundaryIsometryAPI

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]
  [Nonempty C] [CompactSpace C] [PerfectSpace C]

/-- Forward evaluation of `michonBoundaryIsometryEquiv`. -/
@[simp] theorem michonBoundaryIsometryEquiv_apply (γ : MichonBoundary C) :
    michonBoundaryIsometryEquiv C γ = γ.toPoint := rfl

/-- Inverse evaluation of `michonBoundaryIsometryEquiv`. -/
@[simp] theorem michonBoundaryIsometryEquiv_symm_apply (x : C) :
    (michonBoundaryIsometryEquiv C).symm x = MichonBoundary.ofPoint x := rfl

/-- The image of `γ` under `michonBoundaryIsometryEquiv C` lies in every disc along `γ`. -/
theorem michonBoundaryIsometryEquiv_mem_disc (γ : MichonBoundary C) (n : ℕ) :
    michonBoundaryIsometryEquiv C γ ∈ (γ.ray n).disc := γ.toPoint_mem_disc n

/-- Every `x : C` lies in every disc along `(michonBoundaryIsometryEquiv C).symm x`. -/
theorem michonBoundaryIsometryEquiv_symm_mem_disc (x : C) (n : ℕ) :
    x ∈ (((michonBoundaryIsometryEquiv C).symm x).ray n).disc := MichonBoundary.mem_ofPoint_disc x n

end MichonBoundaryIsometryAPI

/-! ### Canonical ultrametric product and `ℤ_[p]` realizations -/

/-- A sequence `r : ℕ → ℝ` is an *ultrametric weight sequence* if it is strictly decreasing,
strictly positive everywhere, and converges to `0`. -/
class IsUltrametricWeightSeq (r : ℕ → ℝ) : Prop where
  /-- The weight sequence is strictly decreasing. -/
  strictAnti : StrictAnti r
  /-- Every weight is strictly positive. -/
  pos : ∀ n : ℕ, 0 < r n
  /-- The weight sequence converges to `0`. -/
  tendsto_zero : Tendsto r atTop (𝓝 0)

/-- Explicit equational unfolding of `IsUltrametricWeightSeq`. -/
theorem isUltrametricWeightSeq_def (r : ℕ → ℝ) :
    IsUltrametricWeightSeq r =
      (StrictAnti r ∧ (∀ n : ℕ, 0 < r n) ∧ Tendsto r atTop (𝓝 0)) :=
  propext ⟨fun h ↦ ⟨h.strictAnti, h.pos, h.tendsto_zero⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of `IsUltrametricWeightSeq`. -/
@[grind =]
theorem isUltrametricWeightSeq_iff (r : ℕ → ℝ) :
    IsUltrametricWeightSeq r ↔ StrictAnti r ∧ (∀ n : ℕ, 0 < r n) ∧ Tendsto r atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.strictAnti, h.pos, h.tendsto_zero⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- An ultrametric weight sequence is antitone. -/
theorem IsUltrametricWeightSeq.antitone {r : ℕ → ℝ} [hr : IsUltrametricWeightSeq r] : Antitone r :=
  hr.strictAnti.antitone

/-- Any geometric sequence `n ↦ c ^ n` with `0 < c < 1` is an ultrametric weight sequence. -/
theorem IsUltrametricWeightSeq.geometric {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    IsUltrametricWeightSeq (fun n : ℕ ↦ c ^ n) where
  strictAnti := strictAnti_nat_of_succ_lt fun n ↦ by
    simpa [pow_succ] using mul_lt_of_lt_one_right (pow_pos hc₀ n) hc₁
  pos n := pow_pos hc₀ n
  tendsto_zero := tendsto_pow_atTop_nhds_zero_of_lt_one hc₀.le hc₁

/-- The ultrametric product space over `α : ℕ → Type*` weighted by `r : ℕ → ℝ`. -/
@[ext]
structure UltrametricProduct (α : ℕ → Type*) (r : ℕ → ℝ) where ofPi ::
  /-- The underlying sequence in `∀ n : ℕ, α n`. -/
  toPi : ∀ n : ℕ, α n

namespace UltrametricProduct

section Metric

variable {α : ℕ → Type*} {r : ℕ → ℝ}

/-- The first coordinate index where two sequences differ (returning `0` if equal). -/
noncomputable def firstDiff (x y : UltrametricProduct α r) : ℕ :=
  @dite _ (x.toPi = y.toPi) (Classical.propDecidable _) (fun _ ↦ 0) fun h ↦
    @Nat.find _ (fun _ ↦ Classical.propDecidable _) (Function.ne_iff.mp h)

private theorem firstDiff_ne {x y : UltrametricProduct α r} (h : x.toPi ≠ y.toPi) :
    x.toPi (firstDiff x y) ≠ y.toPi (firstDiff x y) := by
  have hfd : firstDiff x y =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) (Function.ne_iff.mp h) := by
    rw [firstDiff]
    split_ifs with heq
    · exact absurd heq h
    · rfl
  rw [hfd]
  exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (Function.ne_iff.mp h)

private theorem firstDiff_eq_of_lt {x y : UltrametricProduct α r} {k : ℕ}
    (hk : k < firstDiff x y) : x.toPi k = y.toPi k := by
  rw [firstDiff] at hk
  split_ifs at hk with h
  · exact absurd hk (Nat.not_lt_zero k)
  · exact not_not.mp (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _)
      (Function.ne_iff.mp h) k hk)

private theorem le_firstDiff_iff {x y : UltrametricProduct α r} (h : x.toPi ≠ y.toPi)
    (k : ℕ) : k ≤ firstDiff x y ↔ ∀ i < k, x.toPi i = y.toPi i := by
  refine ⟨fun hk i hi ↦ firstDiff_eq_of_lt (hi.trans_le hk), fun hk ↦ ?_⟩
  by_contra hnot
  exact firstDiff_ne h (hk _ (not_le.mp hnot))

private theorem firstDiff_comm (x y : UltrametricProduct α r) :
    firstDiff x y = firstDiff y x := by
  by_cases h : x.toPi = y.toPi
  · simp [firstDiff, h]
  · exact le_antisymm
      ((le_firstDiff_iff (Ne.symm h) _).mpr fun _ hi ↦ (firstDiff_eq_of_lt hi).symm)
      ((le_firstDiff_iff h _).mpr fun _ hi ↦ (firstDiff_eq_of_lt hi).symm)

variable [hr : IsUltrametricWeightSeq r]

private theorem dist_nonneg_aux (x y : UltrametricProduct α r) :
    0 ≤ @ite _ (x.toPi = y.toPi) (Classical.propDecidable _) (0 : ℝ) (r (firstDiff x y)) := by
  split_ifs
  · exact le_rfl
  · exact (hr.pos _).le

private theorem dist_triangle_max_aux (x y z : UltrametricProduct α r) :
    @ite _ (x.toPi = z.toPi) (Classical.propDecidable _) (0 : ℝ) (r (firstDiff x z)) ≤
      max (@ite _ (x.toPi = y.toPi) (Classical.propDecidable _) (0 : ℝ) (r (firstDiff x y)))
        (@ite _ (y.toPi = z.toPi) (Classical.propDecidable _) (0 : ℝ) (r (firstDiff y z))) := by
  by_cases hxz : x.toPi = z.toPi
  · simp only [hxz, ↓reduceIte]; exact le_max_of_le_left (dist_nonneg_aux x y)
  by_cases hxy : x.toPi = y.toPi
  · rw [show x = y from UltrametricProduct.ext hxy]; exact le_max_right _ _
  by_cases hyz : y.toPi = z.toPi
  · rw [show y = z from UltrametricProduct.ext hyz]; exact le_max_left _ _
  split_ifs
  have hmin : min (firstDiff x y) (firstDiff y z) ≤ firstDiff x z := by
    rw [le_firstDiff_iff hxz]
    intro i hi; rw [lt_min_iff] at hi
    exact (firstDiff_eq_of_lt hi.1).trans (firstDiff_eq_of_lt hi.2)
  rcases le_total (firstDiff x y) (firstDiff y z) with hle | hle
  · exact le_max_of_le_left (hr.antitone ((min_eq_left hle) ▸ hmin))
  · exact le_max_of_le_right (hr.antitone ((min_eq_right hle) ▸ hmin))

noncomputable instance instMetricSpace : MetricSpace (UltrametricProduct α r) where
  dist x y := @ite _ (x.toPi = y.toPi) (Classical.propDecidable _) 0 (r (firstDiff x y))
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x.toPi = y.toPi
    · have hxy : x = y := UltrametricProduct.ext h
      subst hxy; rfl
    · simp only [h, Ne.symm h, ↓reduceIte, firstDiff_comm]
  dist_triangle x y z := by
    exact (dist_triangle_max_aux x y z).trans
      (max_le (le_add_of_nonneg_right (dist_nonneg_aux y z))
        (le_add_of_nonneg_left (dist_nonneg_aux x y)))
  eq_of_dist_eq_zero {x y} h := by
    change @ite _ (x.toPi = y.toPi) (Classical.propDecidable _) (0 : ℝ) (r (firstDiff x y)) = 0 at h
    split_ifs at h with heq
    · exact UltrametricProduct.ext heq
    · exact absurd h (hr.pos _).ne'

instance instIsUltrametricDist : IsUltrametricDist (UltrametricProduct α r) where
  dist_triangle_max := dist_triangle_max_aux

/-- Distance formula for distinct points in `UltrametricProduct α r`. -/
theorem dist_of_ne {x y : UltrametricProduct α r} (h : x ≠ y) :
    dist x y = r (firstDiff x y) := by
  change @ite _ (x.toPi = y.toPi) (Classical.propDecidable _) (0 : ℝ) (r (firstDiff x y)) = _
  split_ifs with heq
  · exact absurd (UltrametricProduct.ext heq) h
  · rfl

/-- Explicit equational unfolding of `dist` on `UltrametricProduct α r`. -/
theorem dist_def (x y : UltrametricProduct α r) :
    dist x y = @ite _ (x.toPi = y.toPi) (Classical.propDecidable _) (0 : ℝ) (r (firstDiff x y)) :=
  rfl

end Metric

section TopologyInstances

variable {α : ℕ → Type*} {r : ℕ → ℝ}

instance instNonempty [∀ n, Nontrivial (α n)] : Nonempty (UltrametricProduct α r) :=
  ⟨ofPi fun n ↦ Classical.arbitrary (α n)⟩

instance instCompactSpace [∀ n, Finite (α n)] [hr : IsUltrametricWeightSeq r] :
    CompactSpace (UltrametricProduct α r) := by
  let _ : ∀ n, TopologicalSpace (α n) := fun _ ↦ ⊥
  have _ : ∀ n, DiscreteTopology (α n) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ n, CompactSpace (α n) := fun _ ↦ Finite.compactSpace
  let e : UltrametricProduct α r ≃ (∀ n, α n) :=
    ⟨UltrametricProduct.toPi, UltrametricProduct.ofPi, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hcont_to : Continuous e := by
    refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
    rw [continuousAt_def]
    intro U hU
    refine Filter.mem_of_superset (_root_.Metric.ball_mem_nhds x (hr.pos n)) fun y hy ↦ ?_
    have hyn : y.toPi n = x.toPi n := by
      by_cases hxy : x.toPi = y.toPi
      · exact congrFun hxy.symm n
      · rw [_root_.Metric.mem_ball, dist_of_ne (fun h ↦ hxy (congrArg toPi h.symm))] at hy
        exact firstDiff_eq_of_lt (hr.strictAnti.lt_iff_gt.mp hy)
    exact show e y n ∈ U by simpa [e, hyn] using mem_of_mem_nhds hU
  have hcont_inv : Continuous e.symm := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rw [_root_.Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := _root_.Metric.tendsto_atTop.mp hr.tendsto_zero ε hε
    have hN_lt : r N < ε := by simpa [Real.dist_eq, abs_of_pos (hr.pos N)] using hN N le_rfl
    let U : Set (∀ n, α n) := ⋂ i ∈ Finset.range N, (fun y : ∀ n, α n ↦ y i) ⁻¹' {x i}
    have hUo : IsOpen U := isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete {x i}).preimage (continuous_apply i)
    refine Filter.mem_of_superset (hUo.mem_nhds (Set.mem_iInter₂.mpr fun _ _ ↦ rfl)) fun y hy ↦ ?_
    change dist (ofPi y) (ofPi x) < ε
    rw [dist_def]
    split_ifs with heq
    · exact hε
    · exact (hr.antitone ((le_firstDiff_iff heq N).mpr fun i hi ↦
        Set.mem_iInter₂.mp hy i (Finset.mem_range.mpr hi))).trans_lt hN_lt
  exact Homeomorph.compactSpace ⟨e.symm, hcont_inv, hcont_to⟩

instance instPerfectSpace [∀ n, Nontrivial (α n)] [hr : IsUltrametricWeightSeq r] :
    PerfectSpace (UltrametricProduct α r) := by
  refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := _root_.Metric.tendsto_atTop.mp hr.tendsto_zero ε hε
  have hN_lt : r N < ε := by simpa [Real.dist_eq, abs_of_pos (hr.pos N)] using hN N le_rfl
  obtain ⟨a, ha⟩ := exists_ne (x.toPi N)
  let y : UltrametricProduct α r := ofPi (Function.update x.toPi N a)
  have hne : y ≠ x := fun heq ↦ ha (by simpa [y] using congrFun (congrArg toPi heq) N)
  have hle : N ≤ firstDiff y x :=
    (le_firstDiff_iff (fun h ↦ hne (UltrametricProduct.ext h)) N).mpr fun i hi ↦ by
      simp [y, Function.update_of_ne hi.ne]
  refine ⟨y, ⟨hball ?_, trivial⟩, hne⟩
  rw [_root_.Metric.mem_ball, dist_of_ne hne]
  exact (hr.antitone hle).trans_lt hN_lt

end TopologyInstances

section MichonEquiv

private theorem prefix_heq {α : ℕ → Type*} {m k : ℕ} (hm : m = k) (f : ∀ n, α n) :
    HEq (fun i : Fin m ↦ f i) (fun i : Fin k ↦ f i) := by subst hm; rfl

private theorem snoc_castSucc_apply {α : ℕ → Type*} (p : Σ k : ℕ, ∀ i : Fin k, α i) (a : α p.1)
    (i : Fin p.1) : Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a i.castSucc = p.2 i :=
  Fin.snoc_castSucc (α := fun j : Fin (p.1 + 1) ↦ α j) a p.2 i

private theorem snoc_last_apply {α : ℕ → Type*} (p : Σ k : ℕ, ∀ i : Fin k, α i) (a : α p.1) :
    Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a (Fin.last p.1) = a :=
  Fin.snoc_last (α := fun j : Fin (p.1 + 1) ↦ α j) a p.2

variable {α : ℕ → Type*} {r : ℕ → ℝ}
  [∀ n, Nontrivial (α n)] [hr : IsUltrametricWeightSeq r]

private theorem exists_closedBall_cylinder (p : Σ k : ℕ, ∀ i : Fin k, α i) :
    ∃ x y : UltrametricProduct α r, x ≠ y ∧ dist x y = r p.1 ∧
      {z : UltrametricProduct α r | ∀ i : Fin p.1, z.toPi i = p.2 i} =
        _root_.Metric.closedBall x (dist x y) := by
  classical
  let x₀ : ∀ n, α n := fun n ↦ if h : n < p.1 then p.2 ⟨n, h⟩ else Classical.arbitrary (α n)
  obtain ⟨a, ha⟩ := exists_ne (x₀ p.1)
  let x : UltrametricProduct α r := ofPi x₀
  let y : UltrametricProduct α r := ofPi (Function.update x₀ p.1 a)
  have hne : x ≠ y := fun h ↦ ha (by simpa [x, y] using (congrFun (congrArg toPi h) p.1).symm)
  have hxy_pi : x.toPi ≠ y.toPi := fun h ↦ hne (UltrametricProduct.ext h)
  have hfd : firstDiff x y = p.1 := by
    refine le_antisymm ?_ ((le_firstDiff_iff hxy_pi p.1).mpr fun i hi ↦ ?_)
    · by_contra hnot
      exact ha (by simpa [x, y] using (firstDiff_eq_of_lt (not_le.mp hnot)).symm)
    · simp [x, y, Function.update_of_ne hi.ne]
  have hdist : dist x y = r p.1 := (dist_of_ne hne).trans (congrArg r hfd)
  refine ⟨x, y, hne, hdist, ?_⟩
  rw [hdist]; ext z; simp only [Set.mem_ofPred_eq, _root_.Metric.mem_closedBall]
  by_cases hzx : z.toPi = x.toPi
  · have hx_mem : ∀ i : Fin p.1, x.toPi i = p.2 i := fun i ↦ by simp [x, x₀, i.isLt]
    have hzx' : z = x := UltrametricProduct.ext hzx
    simp [hzx', (hr.pos p.1).le, hx_mem]
  · rw [dist_of_ne (fun h ↦ hzx (congrArg toPi h)), hr.strictAnti.le_iff_ge, le_firstDiff_iff hzx]
    exact ⟨fun hz i hi ↦ by simpa [x, x₀, hi] using hz ⟨i, hi⟩,
      fun hz i ↦ by simpa [x, x₀, i.isLt] using hz i.val i.isLt⟩

private theorem exists_closedBall_cylinder_base (p : Σ k : ℕ, ∀ i : Fin k, α i) :
    ∃ x y : UltrametricProduct α r, x ≠ y ∧
      {z : UltrametricProduct α r | ∀ i : Fin p.1, z.toPi i = p.2 i} =
        _root_.Metric.closedBall x (dist x y) := by
  obtain ⟨x, y, hne, _, hdisc⟩ := exists_closedBall_cylinder (α := α) (r := r) p
  exact ⟨x, y, hne, hdisc⟩

/-- The canonical equivalence between finite prefixes `(Σ k : ℕ, ∀ i : Fin k, α i)` and the
Michon tree `MichonVertex (UltrametricProduct α r)`. -/
@[expose] noncomputable def michonVertexEquiv :
    (Σ k : ℕ, ∀ i : Fin k, α i) ≃ MichonVertex (UltrametricProduct α r) where
  toFun p := ⟨{z : UltrametricProduct α r | ∀ i : Fin p.1, z.toPi i = p.2 i},
    by exact exists_closedBall_cylinder_base p⟩
  invFun v := by
    classical
    let x := Classical.choose v.exists_closedBall
    let y := Classical.choose (Classical.choose_spec v.exists_closedBall)
    exact ⟨firstDiff x y, fun i ↦ x.toPi i⟩
  left_inv p := by
    classical
    rcases p with ⟨k, pref⟩
    let v : MichonVertex (UltrametricProduct α r) :=
      ⟨{z : UltrametricProduct α r | ∀ i : Fin k, z.toPi i = pref i},
        exists_closedBall_cylinder_base ⟨k, pref⟩⟩
    let x := Classical.choose v.exists_closedBall
    let y := Classical.choose (Classical.choose_spec v.exists_closedBall)
    have hxy : x ≠ y := (Classical.choose_spec (Classical.choose_spec v.exists_closedBall)).1
    have hdisc : v.disc = _root_.Metric.closedBall x (dist x y) :=
      (Classical.choose_spec (Classical.choose_spec v.exists_closedBall)).2
    have hdiam_v : v.diam = r k := by
      obtain ⟨_, _, _, hdist₁, hdisc₁⟩ :=
        exists_closedBall_cylinder (α := α) (r := r) ⟨k, pref⟩
      exact (MichonVertex.diam_eq_dist_of_witness hdisc₁).trans hdist₁
    have hk : firstDiff x y = k := hr.strictAnti.injective <|
      ((MichonVertex.diam_eq_dist_of_witness hdisc).trans (dist_of_ne hxy)).symm.trans hdiam_v
    have hx_mem : x ∈ v.disc := hdisc ▸ _root_.Metric.mem_closedBall_self dist_nonneg
    exact Sigma.ext hk ((prefix_heq hk x.toPi).trans (heq_of_eq (funext fun i ↦ hx_mem i)))
  right_inv v := by
    classical
    let x := Classical.choose v.exists_closedBall
    let y := Classical.choose (Classical.choose_spec v.exists_closedBall)
    have hxy : x ≠ y := (Classical.choose_spec (Classical.choose_spec v.exists_closedBall)).1
    have hdisc : v.disc = _root_.Metric.closedBall x (dist x y) :=
      (Classical.choose_spec (Classical.choose_spec v.exists_closedBall)).2
    ext z; change (∀ i : Fin (firstDiff x y), z.toPi i = x.toPi i) ↔ z ∈ v.disc
    rw [hdisc, _root_.Metric.mem_closedBall]
    by_cases hzx : z.toPi = x.toPi
    · have hzx' : z = x := UltrametricProduct.ext hzx; simp [hzx', dist_nonneg]
    · rw [dist_of_ne hxy, dist_of_ne (fun h ↦ hzx (congrArg toPi h)),
        hr.strictAnti.le_iff_ge, le_firstDiff_iff hzx]
      exact ⟨fun hz i hi ↦ hz ⟨i, hi⟩, fun hz i ↦ hz i.val i.isLt⟩

/-- The disc of `michonVertexEquiv p` is the cylinder set determined by `p`. -/
@[simp]
theorem michonVertexEquiv_disc (p : Σ k : ℕ, ∀ i : Fin k, α i) :
    (michonVertexEquiv (α := α) (r := r) p).disc =
      {x : UltrametricProduct α r | ∀ i : Fin p.1, x.toPi i = p.2 i} := rfl

/-- The diameter of `michonVertexEquiv p` equals `r p.1`. -/
@[simp]
theorem michonVertexEquiv_diam (p : Σ k : ℕ, ∀ i : Fin k, α i) :
    (michonVertexEquiv (α := α) (r := r) p).diam = r p.1 := by
  obtain ⟨_, _, _, hdist, hdisc⟩ := exists_closedBall_cylinder (α := α) (r := r) p
  exact (MichonVertex.diam_eq_dist_of_witness hdisc).trans hdist

private theorem michonVertexEquiv_le_iff {p q : Σ k : ℕ, ∀ i : Fin k, α i} :
    michonVertexEquiv (α := α) (r := r) p ≤ michonVertexEquiv q ↔
      ∃ h : q.1 ≤ p.1, ∀ i : Fin q.1, p.2 ⟨i, lt_of_lt_of_le i.isLt h⟩ = q.2 i := by
  constructor
  · intro hle
    have hqp : q.1 ≤ p.1 := hr.strictAnti.le_iff_ge.mp (by simpa using MichonVertex.diam_mono hle)
    refine ⟨hqp, fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := (michonVertexEquiv (α := α) (r := r) p).disc_nonempty
    have hxq : x ∈ (michonVertexEquiv (α := α) (r := r) q).disc := hle hx
    rw [michonVertexEquiv_disc] at hx hxq
    exact (hx ⟨i, lt_of_lt_of_le i.isLt hqp⟩).symm.trans (hxq i)
  · rintro ⟨hqp, hagree⟩ x hx
    rw [michonVertexEquiv_disc] at hx ⊢
    exact fun i ↦ (hx ⟨i, lt_of_lt_of_le i.isLt hqp⟩).trans (hagree i)

/-- Embedding sending a symbol `a : α p.1` to the corresponding child of `michonVertexEquiv p`.
-/
noncomputable def childEmbedding (p : Σ k : ℕ, ∀ i : Fin k, α i) :
    α p.1 ↪ MichonVertex (UltrametricProduct α r) where
  toFun a := michonVertexEquiv ⟨p.1 + 1, Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a⟩
  inj' a₁ a₂ h := by
    have h1 : (⟨p.1 + 1, Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a₁⟩ :
        Σ k : ℕ, ∀ i : Fin k, α i) =
        ⟨p.1 + 1, Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a₂⟩ :=
      (michonVertexEquiv (α := α) (r := r)).injective h
    simpa using congrFun (eq_of_heq (Sigma.ext_iff.mp h1).2) (Fin.last p.1)

section Children

variable [∀ n, Finite (α n)]

/-- Characterization of the children of `michonVertexEquiv p` as one-step prefix extensions. -/
theorem mem_children_michonVertexEquiv_iff {p : Σ k : ℕ, ∀ i : Fin k, α i}
    {u : MichonVertex (UltrametricProduct α r)} :
    u ∈ (michonVertexEquiv (α := α) (r := r) p).children ↔
      ∃ a : α p.1, u = michonVertexEquiv ⟨p.1 + 1,
        Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a⟩ := by
  rw [MichonVertex.mem_children_iff]
  constructor
  · rintro ⟨hup, hmin⟩
    obtain ⟨q, rfl⟩ := (michonVertexEquiv (α := α) (r := r)).surjective u
    have hlt : p.1 < q.1 :=
      hr.strictAnti.lt_iff_gt.mp (by simpa using (MichonVertex.lt_iff_le_and_diam_lt.mp hup).2)
    let a : α p.1 := q.2 ⟨p.1, hlt⟩
    let u' : MichonVertex (UltrametricProduct α r) :=
      michonVertexEquiv ⟨p.1 + 1, Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a⟩
    have huu' : michonVertexEquiv q ≤ u' := by
      rw [michonVertexEquiv_le_iff]
      refine ⟨hlt, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
      · exact (snoc_last_apply p a).symm
      · obtain ⟨_, hagree⟩ := michonVertexEquiv_le_iff.mp hup.le
        exact (hagree j).trans (snoc_castSucc_apply p a j).symm
    have hu'_lt : u' < michonVertexEquiv p := by
      rw [MichonVertex.lt_iff_le_and_diam_lt, michonVertexEquiv_le_iff]
      exact ⟨⟨Nat.le_succ p.1, fun i ↦ snoc_castSucc_apply p a i⟩,
        by simp [u', hr.strictAnti (Nat.lt_succ_self p.1)]⟩
    refine ⟨a, le_antisymm huu' ?_⟩
    by_contra hnot
    exact absurd (hmin u' (lt_of_le_of_ne huu' fun heq ↦ hnot heq.ge)) hu'_lt.not_ge
  · rintro ⟨a, rfl⟩
    have hlt : michonVertexEquiv (α := α) (r := r)
        ⟨p.1 + 1, Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a⟩ <
        michonVertexEquiv p := by
      rw [MichonVertex.lt_iff_le_and_diam_lt, michonVertexEquiv_le_iff]
      exact ⟨⟨Nat.le_succ p.1, fun i ↦ snoc_castSucc_apply p a i⟩,
        by simp [hr.strictAnti (Nat.lt_succ_self p.1)]⟩
    refine ⟨hlt, fun w hwu ↦ ?_⟩
    obtain ⟨q, rfl⟩ := (michonVertexEquiv (α := α) (r := r)).surjective w
    have hq_le : q.1 ≤ p.1 := Nat.lt_succ_iff.mp <| hr.strictAnti.lt_iff_gt.mp
      (by simpa using (MichonVertex.lt_iff_le_and_diam_lt.mp hwu).2)
    obtain ⟨_, hagree⟩ := michonVertexEquiv_le_iff.mp hwu.le
    rw [michonVertexEquiv_le_iff]
    refine ⟨hq_le, fun i ↦ ?_⟩
    have hi := hagree i
    change (Fin.snoc (α := fun j : Fin (p.1 + 1) ↦ α j) p.2 a)
      (Fin.castSucc ⟨i, lt_of_lt_of_le i.isLt hq_le⟩) = q.2 i at hi
    rwa [snoc_castSucc_apply p a ⟨i, lt_of_lt_of_le i.isLt hq_le⟩] at hi

end Children

section FintypeChildren

variable [∀ n, Fintype (α n)]

/-- The children of `michonVertexEquiv p` are the one-step prefix extensions over `α p.1`. -/
@[simp]
theorem michonVertexEquiv_children (p : Σ k : ℕ, ∀ i : Fin k, α i) :
    (michonVertexEquiv (α := α) (r := r) p).children =
      (Finset.univ : Finset (α p.1)).map (childEmbedding p) := by
  ext u
  simp only [mem_children_michonVertexEquiv_iff, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun a ↦ eq_comm

/-- The branching number of `michonVertexEquiv p` equals `Fintype.card (α p.1)`. -/
@[simp]
theorem michonVertexEquiv_branching (p : Σ k : ℕ, ∀ i : Fin k, α i) :
    (michonVertexEquiv (α := α) (r := r) p).branching = Fintype.card (α p.1) := by
  rw [MichonVertex.branching, michonVertexEquiv_children, Finset.card_map, Finset.card_univ]

end FintypeChildren

end MichonEquiv

end UltrametricProduct

namespace PadicInt

open _root_.PadicInt

/-- The $p$-adic integers `ℤ_[p]` form a perfect topological space. -/
scoped instance instPerfectSpace (p : ℕ) [hp : Fact p.Prime] : PerfectSpace ℤ_[p] := by
  refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := _root_.PadicInt.exists_pow_neg_lt p hε
  let y : ℤ_[p] := x + (p : ℤ_[p]) ^ k
  have hne : y ≠ x := fun h ↦ by
    have hpow : (p : ℤ_[p]) ^ k = 0 := by simpa [y] using congrArg (· - x) h
    exact pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero) hpow
  exact ⟨y, ⟨hball (by simpa [y, dist_eq_norm, norm_p_pow] using hk), trivial⟩, hne⟩

section MichonEquiv

variable {p : ℕ} [hp : Fact p.Prime]

private theorem strictAnti_inv_pow_p : StrictAnti fun n : ℕ ↦ (p : ℝ)⁻¹ ^ n :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    simpa [pow_succ] using mul_lt_of_lt_one_right (pow_pos hinv_pos n) (inv_lt_one_of_one_lt₀ hp1)

private theorem toZModPow_heq {m k : ℕ} (hm : m = k) (x : ℤ_[p]) :
    HEq (toZModPow m x) (toZModPow k x) := by
  subst hm; rfl

private theorem closedBall_inv_pow_eq (k : ℕ) (x : ℤ_[p]) :
    _root_.Metric.closedBall x ((p : ℝ)⁻¹ ^ k) = {z : ℤ_[p] | toZModPow k z = toZModPow k x} := by
  ext z
  simp only [_root_.Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq]
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, norm_le_pow_iff_mem_span_pow,
    ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

private theorem exists_closedBall_zmod (v : Σ k : ℕ, ZMod (p ^ k)) :
    ∃ x y : ℤ_[p], x ≠ y ∧ dist x y = (p : ℝ)⁻¹ ^ v.1 ∧
      {z : ℤ_[p] | toZModPow v.1 z = v.2} = _root_.Metric.closedBall x (dist x y) := by
  let x : ℤ_[p] := (v.2.val : ℤ_[p])
  let y : ℤ_[p] := (v.2.val : ℤ_[p]) + (p : ℤ_[p]) ^ v.1
  have hne : x ≠ y := fun h ↦ by
    have hpow : (p : ℤ_[p]) ^ v.1 = 0 := by simpa [x, y] using (congrArg (· - x) h).symm
    exact pow_ne_zero v.1 (Nat.cast_ne_zero.mpr hp.out.ne_zero) hpow
  have hdist : dist x y = (p : ℝ)⁻¹ ^ v.1 := by
    rw [dist_eq_norm, show x - y = -((p : ℤ_[p]) ^ v.1) by simp [x, y],
      norm_neg, norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  refine ⟨x, y, hne, hdist, ?_⟩
  rw [hdist, closedBall_inv_pow_eq]; simp [x]

private theorem exists_closedBall_zmod_base (v : Σ k : ℕ, ZMod (p ^ k)) :
    ∃ x y : ℤ_[p], x ≠ y ∧
      {z : ℤ_[p] | toZModPow v.1 z = v.2} = _root_.Metric.closedBall x (dist x y) := by
  obtain ⟨x, y, hne, _, hdisc⟩ := exists_closedBall_zmod v
  exact ⟨x, y, hne, hdisc⟩

variable (p) in
/-- The canonical equivalence between residue-class prefixes `(Σ k : ℕ, ZMod (p ^ k))` and the
Michon tree `MichonVertex ℤ_[p]`. -/
@[expose] noncomputable def michonVertexEquiv :
    (Σ k : ℕ, ZMod (p ^ k)) ≃ MichonVertex ℤ_[p] where
  toFun v := ⟨{z : ℤ_[p] | toZModPow v.1 z = v.2}, by exact exists_closedBall_zmod_base v⟩
  invFun u := by
    classical
    let x := Classical.choose u.exists_closedBall
    let y := Classical.choose (Classical.choose_spec u.exists_closedBall)
    exact ⟨(x - y).valuation, toZModPow (x - y).valuation x⟩
  left_inv v := by
    classical
    rcases v with ⟨k, a⟩
    let u : MichonVertex ℤ_[p] :=
      ⟨{z : ℤ_[p] | toZModPow k z = a}, exists_closedBall_zmod_base ⟨k, a⟩⟩
    let x := Classical.choose u.exists_closedBall
    let y := Classical.choose (Classical.choose_spec u.exists_closedBall)
    have hxy : x ≠ y := (Classical.choose_spec (Classical.choose_spec u.exists_closedBall)).1
    have hdisc : u.disc = _root_.Metric.closedBall x (dist x y) :=
      (Classical.choose_spec (Classical.choose_spec u.exists_closedBall)).2
    have hdist_xy : dist x y = (p : ℝ)⁻¹ ^ (x - y).valuation := by
      rw [dist_eq_norm, norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hxy),
        zpow_neg, zpow_natCast, inv_pow]
    have hdiam_v : u.diam = (p : ℝ)⁻¹ ^ k := by
      obtain ⟨_, _, _, hdist₁, hdisc₁⟩ := exists_closedBall_zmod (p := p) ⟨k, a⟩
      exact (MichonVertex.diam_eq_dist_of_witness hdisc₁).trans hdist₁
    have hk : (x - y).valuation = k := (strictAnti_inv_pow_p (p := p)).injective <|
      ((MichonVertex.diam_eq_dist_of_witness hdisc).trans hdist_xy).symm.trans hdiam_v
    have hx_mem : x ∈ u.disc := hdisc ▸ _root_.Metric.mem_closedBall_self dist_nonneg
    change toZModPow k x = a at hx_mem
    exact Sigma.ext hk ((toZModPow_heq hk x).trans (heq_of_eq hx_mem))
  right_inv u := by
    classical
    let x := Classical.choose u.exists_closedBall
    let y := Classical.choose (Classical.choose_spec u.exists_closedBall)
    have hxy : x ≠ y := (Classical.choose_spec (Classical.choose_spec u.exists_closedBall)).1
    have hdisc : u.disc = _root_.Metric.closedBall x (dist x y) :=
      (Classical.choose_spec (Classical.choose_spec u.exists_closedBall)).2
    have hdist_xy : dist x y = (p : ℝ)⁻¹ ^ (x - y).valuation := by
      rw [dist_eq_norm, norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hxy),
        zpow_neg, zpow_natCast, inv_pow]
    ext z; change toZModPow (x - y).valuation z = toZModPow (x - y).valuation x ↔ z ∈ u.disc
    rw [hdisc, hdist_xy, closedBall_inv_pow_eq]; rfl

/-- The disc of `PadicInt.michonVertexEquiv p v` is `{x : ℤ_[p] | toZModPow v.1 x = v.2}`. -/
@[simp] theorem michonVertexEquiv_disc (v : Σ k : ℕ, ZMod (p ^ k)) :
    (michonVertexEquiv p v).disc = {x : ℤ_[p] | toZModPow v.1 x = v.2} := rfl

/-- The diameter of `PadicInt.michonVertexEquiv p v` equals `(p : ℝ)⁻¹ ^ v.1`. -/
@[simp] theorem michonVertexEquiv_diam (v : Σ k : ℕ, ZMod (p ^ k)) :
    (michonVertexEquiv p v).diam = (p : ℝ)⁻¹ ^ v.1 := by
  obtain ⟨_, _, _, hdist, hdisc⟩ := exists_closedBall_zmod v
  exact (MichonVertex.diam_eq_dist_of_witness hdisc).trans hdist

private theorem michonVertexEquiv_le_iff {k m : ℕ} {a : ZMod (p ^ k)} {b : ZMod (p ^ m)} :
    michonVertexEquiv p ⟨m, b⟩ ≤ michonVertexEquiv p ⟨k, a⟩ ↔ k ≤ m ∧ ZMod.cast b = a := by
  constructor
  · intro hle
    have hkm : k ≤ m := (strictAnti_inv_pow_p (p := p)).le_iff_ge.mp
      (by simpa using MichonVertex.diam_mono hle)
    have hxk : (b.val : ℤ_[p]) ∈ (michonVertexEquiv p ⟨k, a⟩).disc := hle (by simp)
    rw [michonVertexEquiv_disc] at hxk; change toZModPow k (b.val : ℤ_[p]) = a at hxk
    have hb : toZModPow m (b.val : ℤ_[p]) = b := by simp
    have hcast := cast_toZModPow k m hkm (b.val : ℤ_[p])
    rw [hb] at hcast; exact ⟨hkm, hcast.trans hxk⟩
  · rintro ⟨hkm, rfl⟩ z hz
    simp only [michonVertexEquiv_disc, Set.mem_ofPred_eq] at hz ⊢
    rw [← hz, cast_toZModPow k m hkm z]

/-- Characterization of the children of `PadicInt.michonVertexEquiv p v` as lifts modulo
`p ^ (v.1 + 1)`. -/
theorem mem_children_michonVertexEquiv_iff {v : Σ k : ℕ, ZMod (p ^ k)}
    {u : MichonVertex ℤ_[p]} :
    u ∈ (michonVertexEquiv p v).children ↔
      ∃ b : ZMod (p ^ (v.1 + 1)), ZMod.cast b = v.2 ∧ u = michonVertexEquiv p ⟨v.1 + 1, b⟩ := by
  rw [MichonVertex.mem_children_iff]
  rcases v with ⟨k, a⟩
  constructor
  · rintro ⟨huk, hmin⟩
    obtain ⟨⟨m, b⟩, rfl⟩ := (michonVertexEquiv p).surjective u
    have hkm : k < m := (strictAnti_inv_pow_p (p := p)).lt_iff_gt.mp
      (by simpa using (MichonVertex.lt_iff_le_and_diam_lt.mp huk).2)
    let b₁ : ZMod (p ^ (k + 1)) := toZModPow (k + 1) (b.val : ℤ_[p])
    let u' : MichonVertex ℤ_[p] := michonVertexEquiv p ⟨k + 1, b₁⟩
    have hb₁_cast : ZMod.cast b₁ = a := by
      have h2 := (michonVertexEquiv_le_iff.mp huk.le).2
      have hcast_m : ZMod.cast b = toZModPow k (b.val : ℤ_[p]) := by
        simpa using cast_toZModPow k m hkm.le (b.val : ℤ_[p])
      exact ((cast_toZModPow k (k + 1) (Nat.le_succ k) (b.val : ℤ_[p])).trans
        hcast_m.symm).trans h2
    have huu' : michonVertexEquiv p ⟨m, b⟩ ≤ u' := by
      rw [michonVertexEquiv_le_iff]; exact ⟨hkm, by simp [b₁]⟩
    have hu'_lt : u' < michonVertexEquiv p ⟨k, a⟩ := by
      rw [MichonVertex.lt_iff_le_and_diam_lt, michonVertexEquiv_le_iff]
      refine ⟨⟨Nat.le_succ k, hb₁_cast⟩, ?_⟩
      dsimp only [u']; simp only [michonVertexEquiv_diam]
      exact strictAnti_inv_pow_p (p := p) (Nat.lt_succ_self k)
    refine ⟨b₁, hb₁_cast, le_antisymm huu' ?_⟩
    by_contra hnot
    exact absurd (hmin u' (lt_of_le_of_ne huu' fun heq ↦ hnot heq.ge)) hu'_lt.not_ge
  · rintro ⟨b, hcast, rfl⟩
    dsimp only at hcast ⊢
    have hlt : michonVertexEquiv p ⟨k + 1, b⟩ < michonVertexEquiv p ⟨k, a⟩ := by
      rw [MichonVertex.lt_iff_le_and_diam_lt, michonVertexEquiv_le_iff]
      refine ⟨⟨Nat.le_succ k, hcast⟩, ?_⟩
      simp only [michonVertexEquiv_diam]; exact strictAnti_inv_pow_p (p := p) (Nat.lt_succ_self k)
    refine ⟨hlt, fun w hwu ↦ ?_⟩
    obtain ⟨⟨m, b'⟩, rfl⟩ := (michonVertexEquiv p).surjective w
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp <| (strictAnti_inv_pow_p (p := p)).lt_iff_gt.mp
      (by simpa using (MichonVertex.lt_iff_le_and_diam_lt.mp hwu).2)
    rw [michonVertexEquiv_le_iff]
    refine ⟨hm_le, ?_⟩
    have hmb : ZMod.cast b = b' := (michonVertexEquiv_le_iff.mp hwu.le).2
    have h2 := cast_toZModPow m k hm_le (b.val : ℤ_[p])
    have h3 : toZModPow k (b.val : ℤ_[p]) = ZMod.cast b := by
      simpa using (cast_toZModPow k (k + 1) (Nat.le_succ k) (b.val : ℤ_[p])).symm
    have h4 : toZModPow m (b.val : ℤ_[p]) = ZMod.cast b := by
      simpa using (cast_toZModPow m (k + 1) (hm_le.trans (Nat.le_succ k)) (b.val : ℤ_[p])).symm
    change ZMod.cast a = b'; rw [← hcast, ← h3, h2, h4, hmb]

private theorem add_pow_mul_val_lt (k : ℕ) (a : ZMod (p ^ k)) (m : ZMod p) :
    a.val + p ^ k * m.val < p ^ (k + 1) := by
  calc a.val + p ^ k * m.val
      < p ^ k + p ^ k * (p - 1) :=
        Nat.add_lt_add_of_lt_of_le (ZMod.val_lt a)
          (Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (ZMod.val_lt m)))
    _ = p ^ k * p := by
        rw [← mul_one_add (p ^ k), add_comm 1 (p - 1), Nat.sub_add_cancel hp.out.pos]
    _ = p ^ (k + 1) := (pow_succ p k).symm

/-- Embedding sending `m : ZMod p` to the corresponding child of `PadicInt.michonVertexEquiv p v`.
-/
noncomputable def zmodChildEmbedding (v : Σ k : ℕ, ZMod (p ^ k)) :
    ZMod p ↪ MichonVertex ℤ_[p] where
  toFun m := michonVertexEquiv p ⟨v.1 + 1, (v.2.val + p ^ v.1 * m.val : ℕ)⟩
  inj' m₁ m₂ h := by
    have h1 : (⟨v.1 + 1, (v.2.val + p ^ v.1 * m₁.val : ℕ)⟩ : Σ k : ℕ, ZMod (p ^ k)) =
        ⟨v.1 + 1, (v.2.val + p ^ v.1 * m₂.val : ℕ)⟩ := (michonVertexEquiv p).injective h
    have hval := congrArg ZMod.val (eq_of_heq (Sigma.ext_iff.mp h1).2)
    rw [ZMod.val_natCast_of_lt (add_pow_mul_val_lt v.1 v.2 m₁),
      ZMod.val_natCast_of_lt (add_pow_mul_val_lt v.1 v.2 m₂)] at hval
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (pow_ne_zero v.1 hp.out.ne_zero)) (Nat.add_left_cancel hval))

/-- The children of `PadicInt.michonVertexEquiv p v` are parametrized by `ZMod p`. -/
@[simp] theorem michonVertexEquiv_children (v : Σ k : ℕ, ZMod (p ^ k)) :
    (michonVertexEquiv p v).children =
      (Finset.univ : Finset (ZMod p)).map (zmodChildEmbedding v) := by
  ext u; rw [mem_children_michonVertexEquiv_iff, Finset.mem_map]
  constructor
  · rintro ⟨b, hcast, rfl⟩
    have hdiv_lt : b.val / p ^ v.1 < p :=
      Nat.div_lt_of_lt_mul ((pow_succ p v.1) ▸ ZMod.val_lt b)
    have hmod : b.val % p ^ v.1 = v.2.val := by
      have h1 : (b.val : ZMod (p ^ v.1)).val = v.2.val :=
        congrArg ZMod.val ((ZMod.natCast_val b).trans hcast)
      rwa [ZMod.val_natCast] at h1
    refine ⟨((b.val / p ^ v.1 : ℕ) : ZMod p), Finset.mem_univ _, ?_⟩
    dsimp only [zmodChildEmbedding, Function.Embedding.coeFn_mk]
    refine congrArg (fun x : ZMod (p ^ (v.1 + 1)) ↦ michonVertexEquiv p ⟨v.1 + 1, x⟩) ?_
    rw [ZMod.val_natCast_of_lt hdiv_lt, ← hmod, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · rintro ⟨m, -, rfl⟩
    refine ⟨(v.2.val + p ^ v.1 * m.val : ℕ), ?_, rfl⟩
    rw [ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ v.1))]; simp

/-- The branching number of every vertex in the Michon tree of `ℤ_[p]` equals `p`. -/
@[simp] theorem michonVertexEquiv_branching (v : Σ k : ℕ, ZMod (p ^ k)) :
    (michonVertexEquiv p v).branching = p := by
  rw [MichonVertex.branching, michonVertexEquiv_children, Finset.card_map, Finset.card_univ,
    ZMod.card]

end MichonEquiv

end PadicInt

end PaperLib
