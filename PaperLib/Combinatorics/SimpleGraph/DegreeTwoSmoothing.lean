module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.VertexSpan.Metric

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Degree-Two Vertex Smoothing, One-Subdivisions, and Pendant Attachments

This module develops vertex smoothing operations (`SimpleGraph.smoothVertex`,
`SimpleGraph.smoothDegTwo`), distance and maximal-geodesic formulas for pendant attachments
(`SimpleGraph.attachPendants`, `SimpleGraph.coronaK1`), degree and distance formulas for
`1`-subdivisions (`SimpleGraph.oneSubdivision`), and isomorphism recovery when smoothing degree-`2`
vertices of pendant-attached `1`-subdivisions:

1. **Metric and maximal geodesics of pendant attachments (`SimpleGraph.attachPendants`)**:
   exact `edist`, `Reachable`, and `dist` formulas on `B.attachPendants count`, lifting base-graph
   walks to walks between attached leaves (`SimpleGraph.liftAttachPendantsWalk`,
   `SimpleGraph.isMaximalGeodesic_liftAttachPendantsWalk`), isolated-vertex maximal geodesics
   (`SimpleGraph.isMaximalGeodesic_attachPendants_isolated`), support classification
   (`SimpleGraph.exists_mem_support_of_isMaximalGeodesic_attachPendants`), canonical isomorphism
   `SimpleGraph.attachPendantsOneIsoCoronaK1` with `SimpleGraph.coronaK1`, and isolated-vertex
   counting `SimpleGraph.isolatedCount`.
2. **Vertex smoothing (`SimpleGraph.smoothVertex`, `SimpleGraph.smoothDegTwo`)**:
   deleting one vertex `v` while linking distinct neighbors of `v`, and deleting all degree-`2`
   vertices while replacing maximal internal-degree-`2` paths by direct edges, with adjacency
   simplification when degree-`2` vertices form an independent set
   (`SimpleGraph.smoothDegTwo_adj_of_indep`) and isomorphism invariance
   (`SimpleGraph.Iso.smoothDegTwoCongr`).
3. **Metric structure of `1`-subdivisions (`SimpleGraph.oneSubdivision`)**:
   exact doubling of extended and finite shortest-path distances between original vertices
   (`edist_oneSubdivision_inl_inl`, `dist_oneSubdivision_inl_inl`), and the parity lower bound
   `3 ≤ B.oneSubdivision.edist (.inl w) (.inr e)` whenever `w ∉ e.1`.
4. **Smoothing recovery (`smoothDegTwoAttachPendantsOneSubdivisionIso`)**:
   whenever `∀ v, B.degree v + count v ≠ 2`, smoothing all degree-`2` vertices of
   `B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))` yields a graph canonically
   isomorphic to `B.attachPendants count`.
5. **Sharpness witness**: `completeBipartiteGraph (Fin 2) (Fin 3)` ($K_{2,3}$) shows that
   `smoothDegTwo` strictly decreases `geodesicTransversalNum` from `2` to `1` on general graphs.

## Main declarations

* `SimpleGraph.edist_attachPendants_inl_inl`, `SimpleGraph.edist_attachPendants_inl_inr`,
  `SimpleGraph.edist_attachPendants_inr_inl`, `SimpleGraph.edist_attachPendants_inr_inr`,
  `SimpleGraph.reachable_attachPendants_inl_inl`, `SimpleGraph.reachable_attachPendants_inl_inr`,
  `SimpleGraph.reachable_attachPendants_inr_inl`, `SimpleGraph.reachable_attachPendants_inr_inr`,
  `SimpleGraph.dist_attachPendants_inl_inl`, `SimpleGraph.dist_attachPendants_inl_inr`,
  `SimpleGraph.dist_attachPendants_inr_inl`, `SimpleGraph.dist_attachPendants_inr_inr`,
  `SimpleGraph.liftAttachPendantsWalk`, `SimpleGraph.liftAttachPendantsWalk_def`,
  `SimpleGraph.length_liftAttachPendantsWalk`, `SimpleGraph.support_liftAttachPendantsWalk`,
  `SimpleGraph.isMaximalGeodesic_liftAttachPendantsWalk`,
  `SimpleGraph.isMaximalGeodesic_attachPendants_isolated`,
  `SimpleGraph.exists_mem_support_of_isMaximalGeodesic_attachPendants`,
  `SimpleGraph.attachPendantsOneIsoCoronaK1`, `SimpleGraph.attachPendantsOneIsoCoronaK1_inl`,
  `SimpleGraph.attachPendantsOneIsoCoronaK1_inr`,
  `SimpleGraph.attachPendantsOneIsoCoronaK1_symm_inl`,
  `SimpleGraph.attachPendantsOneIsoCoronaK1_symm_inr`, `SimpleGraph.isolatedCount`,
  `SimpleGraph.isolatedCount_def`, `SimpleGraph.isolatedCount_eq_zero_iff`,
  `SimpleGraph.isolatedCount_bot`.
* `SimpleGraph.smoothVertex`, `SimpleGraph.smoothVertex_def`, `SimpleGraph.smoothVertex_adj`,
  `SimpleGraph.smoothDegTwo`, `SimpleGraph.smoothDegTwo_def`, `SimpleGraph.smoothDegTwo_adj`,
  `SimpleGraph.smoothDegTwo_adj_of_indep`, `SimpleGraph.Iso.smoothDegTwoCongr`,
  `SimpleGraph.Iso.smoothDegTwoCongr_apply_coe`,
  `SimpleGraph.Iso.smoothDegTwoCongr_symm_apply_coe`.
* `SimpleGraph.edist_oneSubdivision_inl_inl`, `SimpleGraph.reachable_oneSubdivision_inl_inl`,
  `SimpleGraph.dist_oneSubdivision_inl_inl`, `SimpleGraph.three_le_edist_oneSubdivision_inl_inr`,
  `SimpleGraph.three_le_dist_oneSubdivision_inl_inr`.
* `SimpleGraph.degree_attachPendants_oneSubdivision_inl_inl`,
  `SimpleGraph.degree_attachPendants_oneSubdivision_inl_inr`,
  `SimpleGraph.degree_attachPendants_oneSubdivision_inr`,
  `SimpleGraph.smoothDegTwoAttachPendantsOneSubdivisionIso`,
  `SimpleGraph.smoothDegTwoAttachPendantsOneSubdivisionIso_inl_inl`,
  `SimpleGraph.smoothDegTwoAttachPendantsOneSubdivisionIso_inr`.
* `SimpleGraph.smoothDegTwo_completeBipartite_fin_two_three_sharpness`.

## References

* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *The geodesic transversal problem on some
  networks*, arXiv:2109.09372 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Metric and Maximal Geodesics of Pendant Attachments -/

section AttachPendantsMetric

variable {W : Type*}

private def attachPendantsProj {count : W → ℕ} : (W ⊕ Σ w : W, Fin (count w)) → W :=
  Sum.elim id Sigma.fst

private lemma edist_attachPendantsProj_le_length {B : SimpleGraph W} {count : W → ℕ}
    {x y : W ⊕ Σ w : W, Fin (count w)} (q : (B.attachPendants count).Walk x y) :
    B.edist (attachPendantsProj x) (attachPendantsProj y) ≤ q.length := by
  induction q with
  | nil => simp
  | @cons a b c hadj r ih =>
    rcases a with u | p <;> rcases b with v | q
    · have huv : B.Adj u v := (attachPendants_adj_inl_inl B count u v).mp hadj
      calc B.edist u (attachPendantsProj c)
          ≤ B.edist u v + B.edist v (attachPendantsProj c) := B.edist_triangle
        _ ≤ 1 + r.length := by rw [edist_eq_one_iff_adj.mpr huv]; exact add_le_add le_rfl ih
        _ = (r.length + 1 : ℕ) := by simp [add_comm]
    · have hup : u = q.1 := (attachPendants_adj_inl_inr B count u q).mp hadj
      have hle : (r.length : ℕ∞) ≤ (r.length + 1 : ℕ) := by exact_mod_cast Nat.le_succ r.length
      simpa [attachPendantsProj, hup] using ih.trans hle
    · have hvp : v = p.1 := (attachPendants_adj_inr_inl B count p v).mp hadj
      have hle : (r.length : ℕ∞) ≤ (r.length + 1 : ℕ) := by exact_mod_cast Nat.le_succ r.length
      simpa [attachPendantsProj, hvp] using ih.trans hle
    · exact ((attachPendants_adj_inr_inr B count p q).mp hadj).elim

/-- Extended distance between base vertices in `B.attachPendants count` equals `B.edist`. -/
@[simp]
theorem edist_attachPendants_inl_inl (B : SimpleGraph W) (count : W → ℕ) (u v : W) :
    (B.attachPendants count).edist (Sum.inl u) (Sum.inl v) = B.edist u v := by
  refine le_antisymm ?_ ?_
  · by_cases htop : B.edist u v = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := B.exists_walk_of_edist_ne_top htop
      let f : B →g B.attachPendants count :=
        ⟨Sum.inl, fun h ↦ (attachPendants_adj_inl_inl B count _ _).mpr h⟩
      exact ((B.attachPendants count).edist_le (p.map f)).trans_eq (by rw [Walk.length_map, hp])
  · by_cases htop : (B.attachPendants count).edist (Sum.inl u) (Sum.inl v) = ⊤
    · simp [htop]
    · obtain ⟨q, hq⟩ := (B.attachPendants count).exists_walk_of_edist_ne_top htop
      exact hq ▸ edist_attachPendantsProj_le_length q

/-- Extended distance from `Sum.inl u` to `Sum.inr p` in `B.attachPendants count`. -/
@[simp]
theorem edist_attachPendants_inl_inr (B : SimpleGraph W) (count : W → ℕ)
    (u : W) (p : Σ w : W, Fin (count w)) :
    (B.attachPendants count).edist (Sum.inl u) (Sum.inr p) = B.edist u p.1 + 1 := by
  refine le_antisymm ?_ ?_
  · have hadj : (B.attachPendants count).Adj (Sum.inl p.1) (Sum.inr p) :=
      (attachPendants_adj_inl_inr B count p.1 p).mpr rfl
    exact ((B.attachPendants count).edist_triangle (v := Sum.inl p.1)).trans_eq <| by
      rw [edist_attachPendants_inl_inl, edist_eq_one_iff_adj.mpr hadj]
  · by_cases htop : (B.attachPendants count).edist (Sum.inl u) (Sum.inr p) = ⊤
    · simp [htop]
    · obtain ⟨q, hq⟩ := (B.attachPendants count).exists_walk_of_edist_ne_top htop
      have hrev_len : (q.reverse.length : ℕ∞) =
          (B.attachPendants count).edist (Sum.inl u) (Sum.inr p) := by simpa using hq
      cases hrev : q.reverse with
      | @cons _ z _ hadj r =>
        rcases z with w | s
        · have hwp : w = p.1 := (attachPendants_adj_inr_inl B count p w).mp hadj
          have hr : B.edist u p.1 ≤ r.length := by
            rw [edist_comm, ← hwp, ← edist_attachPendants_inl_inl B count w u]
            exact (B.attachPendants count).edist_le r
          rw [← hrev_len, hrev, Walk.length_cons]
          simpa using add_le_add hr (le_refl (1 : ℕ∞))
        · exact ((attachPendants_adj_inr_inr B count p s).mp hadj).elim

/-- Extended distance from `Sum.inr p` to `Sum.inl u` in `B.attachPendants count`. -/
@[simp]
theorem edist_attachPendants_inr_inl (B : SimpleGraph W) (count : W → ℕ)
    (p : Σ w : W, Fin (count w)) (u : W) :
    (B.attachPendants count).edist (Sum.inr p) (Sum.inl u) = B.edist p.1 u + 1 := by
  rw [edist_comm, edist_attachPendants_inl_inr, edist_comm]

/-- Extended distance between distinct pendant leaves `Sum.inr p` and `Sum.inr q`. -/
theorem edist_attachPendants_inr_inr (B : SimpleGraph W) (count : W → ℕ)
    {p q : Σ w : W, Fin (count w)} (hpq : p ≠ q) :
    (B.attachPendants count).edist (Sum.inr p) (Sum.inr q) = B.edist p.1 q.1 + 2 := by
  refine le_antisymm ?_ ?_
  · have hadj : (B.attachPendants count).Adj (Sum.inr p) (Sum.inl p.1) :=
      (attachPendants_adj_inr_inl B count p p.1).mpr rfl
    exact ((B.attachPendants count).edist_triangle (v := Sum.inl p.1)).trans_eq <| by
      rw [edist_eq_one_iff_adj.mpr hadj, edist_attachPendants_inl_inr, add_comm (1 : ℕ∞),
        add_assoc, one_add_one_eq_two]
  · by_cases htop : (B.attachPendants count).edist (Sum.inr p) (Sum.inr q) = ⊤
    · simp [htop]
    · obtain ⟨w, hw⟩ := (B.attachPendants count).exists_walk_of_edist_ne_top htop
      cases w with
      | nil => exact (hpq rfl).elim
      | @cons _ z _ hadj r =>
        rcases z with u | s
        · have hup : u = p.1 := (attachPendants_adj_inr_inl B count p u).mp hadj
          have hr : B.edist p.1 q.1 + 1 ≤ r.length := by
            rw [← hup, ← edist_attachPendants_inl_inr B count u q]
            exact (B.attachPendants count).edist_le r
          rw [← hw, Walk.length_cons, ← one_add_one_eq_two, ← add_assoc]
          simpa using add_le_add hr (le_refl (1 : ℕ∞))
        · exact ((attachPendants_adj_inr_inr B count p s).mp hadj).elim

/-- Reachability between base vertices in `B.attachPendants count` agrees with `B`. -/
@[simp]
theorem reachable_attachPendants_inl_inl (B : SimpleGraph W) (count : W → ℕ) (u v : W) :
    (B.attachPendants count).Reachable (Sum.inl u) (Sum.inl v) ↔ B.Reachable u v := by
  rw [← edist_ne_top_iff_reachable, edist_attachPendants_inl_inl, edist_ne_top_iff_reachable]

/-- Reachability from a base vertex to a pendant leaf in `B.attachPendants count`. -/
@[simp]
theorem reachable_attachPendants_inl_inr (B : SimpleGraph W) (count : W → ℕ)
    (u : W) (p : Σ w : W, Fin (count w)) :
    (B.attachPendants count).Reachable (Sum.inl u) (Sum.inr p) ↔ B.Reachable u p.1 := by
  rw [← edist_ne_top_iff_reachable, edist_attachPendants_inl_inr, ← edist_ne_top_iff_reachable]
  simp

/-- Reachability from a pendant leaf to a base vertex in `B.attachPendants count`. -/
@[simp]
theorem reachable_attachPendants_inr_inl (B : SimpleGraph W) (count : W → ℕ)
    (p : Σ w : W, Fin (count w)) (u : W) :
    (B.attachPendants count).Reachable (Sum.inr p) (Sum.inl u) ↔ B.Reachable p.1 u := by
  rw [← edist_ne_top_iff_reachable, edist_attachPendants_inr_inl, ← edist_ne_top_iff_reachable]
  simp

/-- Reachability between two pendant leaves in `B.attachPendants count`. -/
@[simp]
theorem reachable_attachPendants_inr_inr (B : SimpleGraph W) (count : W → ℕ)
    (p q : Σ w : W, Fin (count w)) :
    (B.attachPendants count).Reachable (Sum.inr p) (Sum.inr q) ↔ B.Reachable p.1 q.1 := by
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [← edist_ne_top_iff_reachable, edist_attachPendants_inr_inr B count hpq,
      ← edist_ne_top_iff_reachable]
    simp

/-- Distance between base vertices in `B.attachPendants count` equals `B.dist`. -/
@[simp]
theorem dist_attachPendants_inl_inl (B : SimpleGraph W) (count : W → ℕ) (u v : W) :
    (B.attachPendants count).dist (Sum.inl u) (Sum.inl v) = B.dist u v := by
  by_cases hr : B.Reachable u v
  · have hr' := (reachable_attachPendants_inl_inl B count u v).mpr hr
    exact ENat.natCast_inj.mp <| by
      rw [hr'.coe_dist_eq_edist, edist_attachPendants_inl_inl, hr.coe_dist_eq_edist]
  · have hr' : ¬ (B.attachPendants count).Reachable (Sum.inl u) (Sum.inl v) := by
      simpa [reachable_attachPendants_inl_inl] using hr
    rw [dist_eq_zero_of_not_reachable hr', dist_eq_zero_of_not_reachable hr]

/-- Distance from `Sum.inl u` to a reachable pendant leaf `Sum.inr p`. -/
theorem dist_attachPendants_inl_inr (B : SimpleGraph W) (count : W → ℕ)
    (u : W) (p : Σ w : W, Fin (count w)) (h : B.Reachable u p.1) :
    (B.attachPendants count).dist (Sum.inl u) (Sum.inr p) = B.dist u p.1 + 1 := by
  have hr := (reachable_attachPendants_inl_inr B count u p).mpr h
  exact ENat.natCast_inj.mp <| by
    rw [hr.coe_dist_eq_edist, edist_attachPendants_inl_inr, ← h.coe_dist_eq_edist]; simp

/-- Distance from `Sum.inr p` to a reachable base vertex `Sum.inl u`. -/
theorem dist_attachPendants_inr_inl (B : SimpleGraph W) (count : W → ℕ)
    (p : Σ w : W, Fin (count w)) (u : W) (h : B.Reachable p.1 u) :
    (B.attachPendants count).dist (Sum.inr p) (Sum.inl u) = B.dist p.1 u + 1 := by
  rw [dist_comm, dist_attachPendants_inl_inr B count u p h.symm, dist_comm]

/-- Distance between two distinct reachable pendant leaves `Sum.inr p` and `Sum.inr q`. -/
theorem dist_attachPendants_inr_inr (B : SimpleGraph W) (count : W → ℕ)
    {p q : Σ w : W, Fin (count w)} (hpq : p ≠ q) (h : B.Reachable p.1 q.1) :
    (B.attachPendants count).dist (Sum.inr p) (Sum.inr q) = B.dist p.1 q.1 + 2 := by
  have hr := (reachable_attachPendants_inr_inr B count p q).mpr h
  exact ENat.natCast_inj.mp <| by
    rw [hr.coe_dist_eq_edist, edist_attachPendants_inr_inr B count hpq, ← h.coe_dist_eq_edist]; simp

/-- Lift a base-graph walk `r : B.Walk p.1 q.1` to a walk between the attached pendant leaves
`Sum.inr p` and `Sum.inr q` in `B.attachPendants count`. -/
def liftAttachPendantsWalk {B : SimpleGraph W} {count : W → ℕ}
    (p q : Σ w : W, Fin (count w)) (r : B.Walk p.1 q.1) :
    (B.attachPendants count).Walk (Sum.inr p) (Sum.inr q) :=
  Walk.cons ((attachPendants_adj_inr_inl B count p p.1).mpr rfl)
    ((r.map ⟨Sum.inl, fun h ↦ (attachPendants_adj_inl_inl B count _ _).mpr h⟩).concat
      ((attachPendants_adj_inl_inr B count q.1 q).mpr rfl))

/-- Definitional expansion of `SimpleGraph.liftAttachPendantsWalk`. -/
theorem liftAttachPendantsWalk_def {B : SimpleGraph W} {count : W → ℕ}
    (p q : Σ w : W, Fin (count w)) (r : B.Walk p.1 q.1) :
    liftAttachPendantsWalk p q r =
      Walk.cons ((attachPendants_adj_inr_inl B count p p.1).mpr rfl)
        ((r.map ⟨Sum.inl, fun h ↦ (attachPendants_adj_inl_inl B count _ _).mpr h⟩).concat
          ((attachPendants_adj_inl_inr B count q.1 q).mpr rfl)) := rfl

/-- Length of `liftAttachPendantsWalk p q r`. -/
@[simp]
theorem length_liftAttachPendantsWalk {B : SimpleGraph W} {count : W → ℕ}
    (p q : Σ w : W, Fin (count w)) (r : B.Walk p.1 q.1) :
    (liftAttachPendantsWalk p q r).length = r.length + 2 := by
  rw [liftAttachPendantsWalk_def, Walk.length_cons, Walk.length_concat, Walk.length_map]

/-- Support of `liftAttachPendantsWalk p q r`. -/
@[simp]
theorem support_liftAttachPendantsWalk {B : SimpleGraph W} {count : W → ℕ}
    (p q : Σ w : W, Fin (count w)) (r : B.Walk p.1 q.1) :
    (liftAttachPendantsWalk p q r).support =
      Sum.inr p :: (r.support.map Sum.inl ++ [Sum.inr q]) := by
  rw [liftAttachPendantsWalk_def, Walk.support_cons, Walk.support_concat, Walk.support_map]; rfl

/-- Lifting any geodesic `r : B.Walk p.1 q.1` between distinct pendant leaves `p ≠ q` yields a
maximal geodesic in `B.attachPendants count`. -/
theorem isMaximalGeodesic_liftAttachPendantsWalk {B : SimpleGraph W} {count : W → ℕ}
    {p q : Σ w : W, Fin (count w)} (hpq : p ≠ q) {r : B.Walk p.1 q.1} (hr : r.IsGeodesic) :
    (liftAttachPendantsWalk p q r).IsMaximalGeodesic := by
  have hreach : B.Reachable p.1 q.1 := ⟨r⟩
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isGeodesic_iff, length_liftAttachPendantsWalk,
      dist_attachPendants_inr_inr B count hpq hreach, Walk.isGeodesic_iff.mp hr]
  · rintro (u | s) hx'
    · rw [(attachPendants_adj_inl_inr B count u p).mp hx',
        dist_attachPendants_inl_inr B count p.1 q hreach,
        dist_attachPendants_inr_inr B count hpq hreach]
      omega
    · exact ((attachPendants_adj_inr_inr B count s p).mp hx').elim
  · rintro (v | s) hy'
    · rw [(attachPendants_adj_inr_inl B count q v).mp hy',
        dist_attachPendants_inr_inl B count p q.1 hreach,
        dist_attachPendants_inr_inr B count hpq hreach]
      omega
    · exact ((attachPendants_adj_inr_inr B count q s).mp hy').elim

/-- At an isolated base vertex `w` of `B` with `count w = 1`, the single-edge walk from `Sum.inl w`
to its unique attached leaf is a maximal geodesic of `B.attachPendants count`. -/
theorem isMaximalGeodesic_attachPendants_isolated {B : SimpleGraph W} {count : W → ℕ}
    {w : W} (hcnt : count w = 1) (hiso : ∀ u : W, ¬ B.Adj w u) :
    (Walk.cons ((attachPendants_adj_inl_inr B count w ⟨w, ⟨0, by omega⟩⟩).mpr rfl) .nil :
      (B.attachPendants count).Walk (Sum.inl w)
        (Sum.inr ⟨w, ⟨0, by omega⟩⟩)).IsMaximalGeodesic := by
  let p₀ : Σ u : W, Fin (count u) := ⟨w, ⟨0, by omega⟩⟩
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨Walk.isGeodesic_cons_nil ((attachPendants_adj_inl_inr B count w p₀).mpr rfl), ?_, ?_⟩
  · rintro (u | ⟨u, i⟩) hx'
    · exact (hiso u ((attachPendants_adj_inl_inl B count u w).mp hx').symm).elim
    · have hws : w = u := (attachPendants_adj_inr_inl B count ⟨u, i⟩ w).mp hx'
      subst hws
      have hsp : (⟨w, i⟩ : Σ u : W, Fin (count u)) = p₀ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by have := i.isLt; dsimp only [p₀]; omega)))
      rw [hsp, dist_self]; exact Nat.zero_le _
  · rintro (u | s) hy'
    · rw [(attachPendants_adj_inr_inl B count p₀ u).mp hy', dist_self]; exact Nat.zero_le _
    · exact ((attachPendants_adj_inr_inr B count p₀ s).mp hy').elim

private lemma attachPendants_isMaximalGeodesic_inl_left {B : SimpleGraph W} {count : W → ℕ}
    (hcount : ∀ u : W, 1 ≤ count u) {w : W} {y : W ⊕ Σ u : W, Fin (count u)}
    {q : (B.attachPendants count).Walk (Sum.inl w) y} (hq : q.IsMaximalGeodesic) :
    count w = 1 ∧ (∀ u : W, ¬ B.Adj w u) ∧ q.length = 1 ∧
      y = Sum.inr ⟨w, ⟨0, hcount w⟩⟩ := by
  obtain ⟨hgeo, hleft, -⟩ := (Walk.isMaximalGeodesic_iff_forall_adj q).mp hq
  let p₀ : Σ u : W, Fin (count u) := ⟨w, ⟨0, hcount w⟩⟩
  rcases y with v | r
  · have hreach := (reachable_attachPendants_inl_inl B count w v).mp ⟨q⟩
    have hle := hleft (Sum.inr p₀) ((attachPendants_adj_inr_inl B count p₀ w).mpr rfl)
    rw [dist_attachPendants_inr_inl B count p₀ v hreach,
      dist_attachPendants_inl_inl B count w v] at hle
    dsimp [p₀] at hle; omega
  · have hreach := (reachable_attachPendants_inl_inr B count w r).mp ⟨q⟩
    have hall : ∀ i : Fin (count w), (⟨w, i⟩ : Σ u : W, Fin (count u)) = r := fun i ↦ by
      by_contra hne
      have hle := hleft (Sum.inr ⟨w, i⟩) ((attachPendants_adj_inr_inl B count ⟨w, i⟩ w).mpr rfl)
      rw [dist_attachPendants_inr_inr B count hne hreach,
        dist_attachPendants_inl_inr B count w r hreach] at hle
      dsimp at hle; omega
    have hr_eq : r = p₀ := (hall ⟨0, hcount w⟩).symm
    have hcnt : count w = 1 := by
      by_contra hne1
      have hgt : 1 < count w := by have := hcount w; omega
      have h01 : (⟨w, ⟨0, hcount w⟩⟩ : Σ u : W, Fin (count u)) = ⟨w, ⟨1, hgt⟩⟩ :=
        (hall ⟨0, hcount w⟩).trans (hall ⟨1, hgt⟩).symm
      simpa using congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h01).2)
    have hiso : ∀ u : W, ¬ B.Adj w u := fun u hwu ↦ by
      have hle := hleft (Sum.inl u) ((attachPendants_adj_inl_inl B count u w).mpr hwu.symm)
      rw [hr_eq, dist_attachPendants_inl_inr B count u p₀ hwu.symm.reachable,
        dist_attachPendants_inl_inr B count w p₀ (Reachable.refl w),
        dist_eq_one_iff_adj.mpr hwu.symm, dist_self] at hle
      omega
    have hlen : q.length = 1 := by
      rw [Walk.isGeodesic_iff.mp hgeo, hr_eq,
        dist_attachPendants_inl_inr B count w p₀ (Reachable.refl w), dist_self]
    exact ⟨hcnt, hiso, hlen, congrArg Sum.inr hr_eq⟩

/-- Structural classification of maximal geodesics in `B.attachPendants count` when every base
vertex receives at least one attached pendant leaf (`∀ w, 1 ≤ count w`): every maximal geodesic `q`
either connects two distinct pendant leaves `Sum.inr p` and `Sum.inr r` (visiting `Sum.inl p.1`,
`Sum.inl r.1`, and a `B`-edge incident to `p.1` whenever `p.1 ≠ r.1`) or is a 1-edge walk between
an isolated base vertex `Sum.inl w` with `count w = 1` and its unique leaf. -/
theorem exists_mem_support_of_isMaximalGeodesic_attachPendants {B : SimpleGraph W}
    {count : W → ℕ} (hcount : ∀ w : W, 1 ≤ count w)
    {x y : W ⊕ Σ w : W, Fin (count w)} {q : (B.attachPendants count).Walk x y}
    (hq : q.IsMaximalGeodesic) :
    (∃ (p r : Σ w : W, Fin (count w)),
        p ≠ r ∧ x = Sum.inr p ∧ y = Sum.inr r ∧
          Sum.inl p.1 ∈ q.support ∧ Sum.inl r.1 ∈ q.support ∧
          (p.1 ≠ r.1 → ∃ v : W, B.Adj p.1 v ∧ Sum.inl v ∈ q.support)) ∨
    (∃ w : W, count w = 1 ∧ (∀ u : W, ¬ B.Adj w u) ∧ q.length = 1 ∧
        Sum.inl w ∈ q.support ∧
        ((x = Sum.inl w ∧ y = Sum.inr ⟨w, ⟨0, hcount w⟩⟩) ∨
          (x = Sum.inr ⟨w, ⟨0, hcount w⟩⟩ ∧ y = Sum.inl w))) := by
  rcases x with w | p
  · obtain ⟨hcnt, hiso, hlen, hy⟩ := attachPendants_isMaximalGeodesic_inl_left hcount hq
    exact Or.inr ⟨w, hcnt, hiso, hlen, q.start_mem_support, Or.inl ⟨rfl, hy⟩⟩
  · rcases y with w | r
    · obtain ⟨hcnt, hiso, hlen, hx⟩ :=
        attachPendants_isMaximalGeodesic_inl_left hcount hq.reverse
      exact Or.inr ⟨w, hcnt, hiso, by simpa using hlen, q.end_mem_support, Or.inr ⟨hx, rfl⟩⟩
    · left
      have hpne : p ≠ r := by
        rintro rfl
        have hadj := (attachPendants_adj_inl_inr B count p.1 p).mpr rfl
        have hle := ((Walk.isMaximalGeodesic_iff_forall_adj q).mp hq).2.1 (Sum.inl p.1) hadj
        rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle; omega
      have hfirst : ∀ {a b : Σ w : W, Fin (count w)}
          (w : (B.attachPendants count).Walk (Sum.inr a) (Sum.inr b)),
          a ≠ b → Sum.inl a.1 ∈ w.support := fun w hab ↦ by
        cases w with
        | nil => exact (hab rfl).elim
        | @cons _ mid _ h₁ w₁ =>
          rcases mid with u | s
          · rw [Walk.support_cons, ← (attachPendants_adj_inr_inl B count _ u).mp h₁]
            exact List.mem_cons_of_mem _ w₁.start_mem_support
          · exact ((attachPendants_adj_inr_inr B count _ s).mp h₁).elim
      refine ⟨p, r, hpne, rfl, rfl, hfirst q hpne,
        by simpa [Walk.support_reverse] using hfirst q.reverse hpne.symm, fun hne ↦ ?_⟩
      cases q with
      | nil => exact (hpne rfl).elim
      | @cons _ mid₁ _ h₁ q₁ =>
        rcases mid₁ with u | s
        · have hup : u = p.1 := (attachPendants_adj_inr_inl B count p u).mp h₁
          have hq₁_path : q₁.IsPath := hq.isPath.of_cons
          cases q₁ with
          | @cons _ mid₂ _ h₂ q₂ =>
            rcases mid₂ with v | s
            · refine ⟨v, hup ▸ (attachPendants_adj_inl_inl B count u v).mp h₂, ?_⟩
              rw [Walk.support_cons, Walk.support_cons]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q₂.start_mem_support)
            · have hus : u = s.1 := (attachPendants_adj_inl_inr B count u s).mp h₂
              cases q₂ with
              | nil => exact (hne (hup.symm.trans hus)).elim
              | @cons _ mid₃ _ h₃ q₃ =>
                rcases mid₃ with w | t
                · have hwu : w = u := ((attachPendants_adj_inr_inl B count s w).mp h₃).trans
                    hus.symm
                  have hmem : Sum.inl u ∈ (Walk.cons h₃ q₃).support := by
                    rw [Walk.support_cons, ← hwu]
                    exact List.mem_cons_of_mem _ q₃.start_mem_support
                  exact (((Walk.cons_isPath_iff h₂ _).mp hq₁_path).2 hmem).elim
                · exact ((attachPendants_adj_inr_inr B count s t).mp h₃).elim
        · exact ((attachPendants_adj_inr_inr B count p s).mp h₁).elim

/-- Canonical graph isomorphism between `G.attachPendants (fun _ ↦ 1)` and the unit-leaf corona
`G.coronaK1` (`PaperLib.Combinatorics.VertexSpan.Metric`). -/
def attachPendantsOneIsoCoronaK1 (G : SimpleGraph W) :
    G.attachPendants (fun _ ↦ 1) ≃g G.coronaK1 where
  toFun
    | .inl v => .inl v
    | .inr p => .inr p.1
  invFun
    | .inl v => .inl v
    | .inr v => .inr ⟨v, 0⟩
  left_inv := by
    rintro (v | ⟨v, i⟩)
    · rfl
    · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subsingleton.elim 0 i)))
  right_inv := by rintro (v | v) <;> rfl
  map_rel_iff' := by
    rintro (a | ⟨a, i⟩) (b | ⟨b, j⟩) <;> simp [eq_comm]

@[simp]
theorem attachPendantsOneIsoCoronaK1_inl (G : SimpleGraph W) (v : W) :
    attachPendantsOneIsoCoronaK1 G (.inl v) = .inl v :=
  rfl

@[simp]
theorem attachPendantsOneIsoCoronaK1_inr (G : SimpleGraph W) (p : Σ _ : W, Fin 1) :
    attachPendantsOneIsoCoronaK1 G (.inr p) = .inr p.1 :=
  rfl

@[simp]
theorem attachPendantsOneIsoCoronaK1_symm_inl (G : SimpleGraph W) (v : W) :
    (attachPendantsOneIsoCoronaK1 G).symm (.inl v) = .inl v :=
  rfl

@[simp]
theorem attachPendantsOneIsoCoronaK1_symm_inr (G : SimpleGraph W) (v : W) :
    (attachPendantsOneIsoCoronaK1 G).symm (.inr v) = .inr ⟨v, 0⟩ :=
  rfl

/-- The number of isolated vertices in a finite simple graph `G`. -/
noncomputable def isolatedCount [Fintype W] (G : SimpleGraph W) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : W ↦ ∀ w : W, ¬ G.Adj v w).card

/-- Definitional expansion of `SimpleGraph.isolatedCount`. -/
theorem isolatedCount_def [Fintype W] (G : SimpleGraph W)
    [DecidablePred fun v : W ↦ ∀ w : W, ¬ G.Adj v w] :
    G.isolatedCount = (Finset.univ.filter fun v : W ↦ ∀ w : W, ¬ G.Adj v w).card := by
  classical
  rw [isolatedCount]; congr 1; ext v; simp

/-- A finite simple graph has `isolatedCount = 0` iff it has no isolated vertices. -/
@[simp]
theorem isolatedCount_eq_zero_iff [Fintype W] {G : SimpleGraph W} :
    G.isolatedCount = 0 ↔ G.HasNoIsolatedVertices := by
  classical
  rw [isolatedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    hasNoIsolatedVertices_iff]
  simp

/-- Every vertex of the edgeless graph `⊥` is isolated. -/
@[simp]
theorem isolatedCount_bot [Fintype W] : (⊥ : SimpleGraph W).isolatedCount = Fintype.card W := by
  classical
  rw [isolatedCount_def]; simp

end AttachPendantsMetric

/-! ### 2. Vertex Smoothing and Simultaneous Degree-Two Smoothing -/

section SmoothingOperations

variable {V W : Type*}

/-- Smoothing a single vertex `v` in `G`: delete `v` and join distinct vertices `a, b` that are
adjacent in `G` or share `v` as a common neighbor. -/
def smoothVertex (G : SimpleGraph V) (v : V) : SimpleGraph {u : V // u ≠ v} where
  Adj a b := a ≠ b ∧ (G.Adj a.val b.val ∨ (G.Adj a.val v ∧ G.Adj v b.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm)
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.smoothVertex`. -/
theorem smoothVertex_def (G : SimpleGraph V) (v : V) (a b : {u : V // u ≠ v}) :
    (G.smoothVertex v).Adj a b ↔ a ≠ b ∧ (G.Adj a.val b.val ∨ (G.Adj a.val v ∧ G.Adj v b.val)) :=
  Iff.rfl

/-- Adjacency characterization for `SimpleGraph.smoothVertex`. -/
@[simp, grind =]
theorem smoothVertex_adj {G : SimpleGraph V} {v : V} {a b : {u : V // u ≠ v}} :
    (G.smoothVertex v).Adj a b ↔ a ≠ b ∧ (G.Adj a.val b.val ∨ (G.Adj a.val v ∧ G.Adj v b.val)) :=
  Iff.rfl

/-- Decidable adjacency on `G.smoothVertex v`. -/
instance instDecidableRelSmoothVertex [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : DecidableRel (G.smoothVertex v).Adj :=
  fun a b ↦ inferInstanceAs
    (Decidable (a ≠ b ∧ (G.Adj a.val b.val ∨ (G.Adj a.val v ∧ G.Adj v b.val))))

/-- Simultaneous smoothing `SM(G)` of all degree-`2` vertices of a finite simple graph `G`:
vertices are `{u : V // G.degree u ≠ 2}`, with `a` adjacent to `b` iff `a ≠ b` and `G` contains a
simple path from `a.1` to `b.1` whose internal vertices all have degree `2`. -/
def smoothDegTwo (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    SimpleGraph {u : V // G.degree u ≠ 2} where
  Adj a b := a ≠ b ∧ ∃ p : G.Walk a.val b.val, p.IsPath ∧
    ∀ z ∈ p.support, z ≠ a.val → z ≠ b.val → G.degree z = 2
  symm := ⟨fun a b ⟨hne, p, hp, hdeg⟩ ↦ ⟨hne.symm, p.reverse, hp.reverse, fun z hz hzb hza ↦
    hdeg z (by simpa [Walk.support_reverse] using hz) hza hzb⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.smoothDegTwo`. -/
theorem smoothDegTwo_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (a b : {u : V // G.degree u ≠ 2}) :
    (G.smoothDegTwo).Adj a b ↔ a ≠ b ∧ ∃ p : G.Walk a.val b.val, p.IsPath ∧
      ∀ z ∈ p.support, z ≠ a.val → z ≠ b.val → G.degree z = 2 :=
  Iff.rfl

/-- Adjacency characterization for `SimpleGraph.smoothDegTwo`. -/
@[simp, grind =]
theorem smoothDegTwo_adj {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {a b : {u : V // G.degree u ≠ 2}} :
    (G.smoothDegTwo).Adj a b ↔ a ≠ b ∧ ∃ p : G.Walk a.val b.val, p.IsPath ∧
      ∀ z ∈ p.support, z ≠ a.val → z ≠ b.val → G.degree z = 2 :=
  Iff.rfl

/-- Classical decidability of adjacency on `G.smoothDegTwo`. -/
noncomputable instance instDecidableRelSmoothDegTwo [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (G.smoothDegTwo).Adj := by
  classical
  exact inferInstance

private lemma isPath_getVert_ne {W : Type*} {G : SimpleGraph W} {u v : W} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i < j) (hj : j ≤ p.length) :
    p.getVert i ≠ p.getVert j := by
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
  intro heq
  have hi_eq : p.support[i]'(by omega) = p.getVert i :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  have hj_eq : p.support[j]'(by omega) = p.getVert j :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  have hidx : (⟨i, by omega⟩ : Fin p.support.length) = ⟨j, by omega⟩ :=
    hinj (by dsimp; rw [hi_eq, hj_eq, heq])
  simp only [Fin.ext_iff] at hidx
  omega

private lemma mem_support_getVert_ne_endpoints {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi0 : 0 < i) (hi : i < p.length) :
    p.getVert i ≠ u ∧ p.getVert i ≠ v :=
  ⟨by simpa [Walk.getVert_zero] using (isPath_getVert_ne hp hi0 (Nat.le_of_lt hi)).symm,
   by simpa [Walk.getVert_length] using isPath_getVert_ne hp hi le_rfl⟩

/-- When no two degree-`2` vertices of `G` are adjacent, `G.smoothDegTwo` joins `a ≠ b` iff they
are adjacent in `G` or connected through a single common neighbor of degree `2`. -/
theorem smoothDegTwo_adj_of_indep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hind : ∀ ⦃x y : V⦄, G.Adj x y → G.degree x = 2 → G.degree y ≠ 2)
    {a b : {u : V // G.degree u ≠ 2}} :
    (G.smoothDegTwo).Adj a b ↔
      a ≠ b ∧ (G.Adj a.val b.val ∨ ∃ v : V, G.degree v = 2 ∧ G.Adj a.val v ∧ G.Adj v b.val) := by
  rw [smoothDegTwo_adj]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨p, hp, hdeg⟩
    have hab : a.val ≠ b.val := fun h ↦ hne (Subtype.ext h)
    cases hp0 : p.length with
    | zero => exact (hab (Walk.eq_of_length_eq_zero hp0)).elim
    | succ k =>
      cases k with
      | zero => exact Or.inl (Walk.adj_of_length_eq_one hp0)
      | succ m =>
        cases m with
        | zero =>
          right
          have hlen2 : p.length = 2 := by simpa using hp0
          have hv_mem := p.getVert_mem_support 1
          have hv_ne := mem_support_getVert_ne_endpoints hp (by decide) (by omega : 1 < p.length)
          refine ⟨p.getVert 1, hdeg _ hv_mem hv_ne.1 hv_ne.2, ?_, ?_⟩
          · simpa [Walk.getVert_zero] using p.adj_getVert_succ (by omega : 0 < p.length)
          · have hadj := p.adj_getVert_succ (by omega : 1 < p.length)
            rwa [show 1 + 1 = p.length by omega, Walk.getVert_length] at hadj
        | succ _ =>
          exfalso
          have hlen3 : 3 ≤ p.length := by rw [hp0]; omega
          have h1 := mem_support_getVert_ne_endpoints hp (i := 1) (by decide) (by omega)
          have h2 := mem_support_getVert_ne_endpoints hp (i := 2) (by decide) (by omega)
          have hd1 := hdeg (p.getVert 1) (p.getVert_mem_support 1) h1.1 h1.2
          have hd2 := hdeg (p.getVert 2) (p.getVert_mem_support 2) h2.1 h2.2
          exact hind (p.adj_getVert_succ (by omega : 1 < p.length)) hd1 hd2
  · rintro (hab | ⟨v, hdv, hav, hvb⟩)
    · refine ⟨Walk.cons hab .nil, ?_, fun z hz hza hzb ↦ ?_⟩
      · rw [Walk.isPath_def]; simp [hab.ne]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl <;> contradiction
    · have ha_ne_b : a.val ≠ b.val := fun h ↦ hne (Subtype.ext h)
      have ha_ne_v : a.val ≠ v := hav.ne
      have hv_ne_b : v ≠ b.val := hvb.ne
      refine ⟨Walk.cons hav (Walk.cons hvb .nil), ?_, fun z hz hza hzb ↦ ?_⟩
      · rw [Walk.isPath_def]
        simp [ha_ne_b, ha_ne_v, hv_ne_b]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact (hza rfl).elim
        · exact hdv
        · exact (hzb rfl).elim

/-- Graph isomorphisms induce graph isomorphisms between degree-`2`-smoothed graphs. -/
def Iso.smoothDegTwoCongr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.smoothDegTwo ≃g H.smoothDegTwo where
  toFun a := ⟨e a.val, by rw [e.degree_eq a.val]; exact a.property⟩
  invFun b := ⟨e.symm b.val, by rw [e.symm.degree_eq b.val]; exact b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  map_rel_iff' {a₁ a₂} := by
    change (H.smoothDegTwo).Adj ⟨e a₁.val, _⟩ ⟨e a₂.val, _⟩ ↔ (G.smoothDegTwo).Adj a₁ a₂
    rw [smoothDegTwo_adj, smoothDegTwo_adj]
    refine and_congr ?_ ?_
    · exact ⟨fun h ha ↦ h (Subtype.ext (congrArg e (congrArg Subtype.val ha))),
        fun h heq ↦ h (Subtype.ext (e.injective (congrArg Subtype.val heq)))⟩
    · constructor
      · rintro ⟨q, hq, hdeg⟩
        refine ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply a₁.val) (e.symm_apply_apply a₂.val),
          ?_, fun z hz hza₁ hza₂ ↦ ?_⟩
        · simpa [Walk.IsPath] using hq.map e.symm.injective
        · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          change G.degree (e.symm w) = 2
          rw [e.symm.degree_eq w]
          exact hdeg w hw (fun hew ↦ hza₁ (by simp [hew])) (fun hew ↦ hza₂ (by simp [hew]))
      · rintro ⟨p, hp, hdeg⟩
        refine ⟨p.map e.toHom, hp.map e.injective, fun w hw hwa₁ hwa₂ ↦ ?_⟩
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        change H.degree (e z) = 2
        rw [e.degree_eq z]
        exact hdeg z hz (fun h ↦ hwa₁ (congrArg e h)) (fun h ↦ hwa₂ (congrArg e h))

@[simp]
theorem Iso.smoothDegTwoCongr_apply_coe [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (a : {u : V // G.degree u ≠ 2}) :
    (e.smoothDegTwoCongr a).val = e a.val := rfl

@[simp]
theorem Iso.smoothDegTwoCongr_symm_apply_coe [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (b : {w : W // H.degree w ≠ 2}) :
    (e.smoothDegTwoCongr.symm b).val = e.symm b.val := rfl

end SmoothingOperations

/-! ### 3. Distance Formulas for `1`-Subdivisions -/

section OneSubdivisionMetric

variable {V : Type*}

private lemma degree_oneSubdivision_inl [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    [DecidableRel B.Adj] (v : V) :
    B.oneSubdivision.degree (.inl v) = B.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun u hu ↦ .inr ⟨s(v, u), B.mem_edgeSet.mpr ((mem_neighborFinset B v u).mp hu)⟩)
    ?_ ?_ ?_
  · intro u hu
    simp [mem_neighborFinset]
  · intro u₁ hu₁ u₂ _ h
    have hvu₁ : v ≠ u₁ := ((mem_neighborFinset B v u₁).mp hu₁).ne
    have hs : s(v, u₁) = s(v, u₂) := congrArg Subtype.val (Sum.inr.inj h)
    rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, hvu⟩
    · rfl
    · exact (hvu₁ hvu.symm).elim
  · rintro (u | ⟨e, he⟩) hx
    · exact absurd ((mem_neighborFinset _ _ _).mp hx) oneSubdivision_adj_inl_inl
    · have hve : v ∈ e := oneSubdivision_adj_inl_inr.mp ((mem_neighborFinset _ _ _).mp hx)
      induction e using Sym2.ind with | _ a b =>
      have hab : B.Adj a b := B.mem_edgeSet.mp he
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨b, (mem_neighborFinset B v b).mpr hab, rfl⟩
      · exact ⟨a, (mem_neighborFinset B v a).mpr hab.symm,
          congrArg Sum.inr (Subtype.ext Sym2.eq_swap)⟩

private lemma degree_oneSubdivision_inr [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    (e : {e : Sym2 V // e ∈ B.edgeSet}) :
    B.oneSubdivision.degree (.inr e) = 2 := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := (B.mem_edgeSet.mp he).ne
  have hnb : B.oneSubdivision.neighborFinset (.inr ⟨s(a, b), he⟩) = {.inl a, .inl b} := by
    ext (x | e')
    · simp [mem_neighborFinset]
    · simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair]
  simpa using hab

private def subdivWalk {B : SimpleGraph V} :
    ∀ {u v : V}, B.Walk u v → B.oneSubdivision.Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | u, _, .cons (v := w) huv q =>
    Walk.cons (show B.oneSubdivision.Adj (.inl u) (.inr ⟨s(u, w), huv⟩) by simp)
      (Walk.cons (show B.oneSubdivision.Adj (.inr ⟨s(u, w), huv⟩) (.inl w) by simp)
        (subdivWalk q))

private lemma length_subdivWalk {B : SimpleGraph V} {u v : V} (p : B.Walk u v) :
    (subdivWalk p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [subdivWalk, Walk.length_cons, ih]; omega

private lemma sym2_eq_of_mem_of_ne {α : Type*} {a b u v : α}
    (hu : u ∈ s(a, b)) (hv : v ∈ s(a, b)) (huv : u ≠ v) : s(a, b) = s(u, v) := by
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (huv rfl).elim

private lemma two_mul_edist_le_length_subdiv {B : SimpleGraph V} :
    ∀ (n : ℕ) {u v : V} (q : B.oneSubdivision.Walk (.inl u) (.inl v)),
      q.length = n → 2 * B.edist u v ≤ q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v q hqn
    cases q with
    | nil => simp
    | @cons _ mid _ h₁ q₁ =>
      rcases mid with w | ⟨e, he⟩
      · exact absurd h₁ oneSubdivision_adj_inl_inl
      · cases q₁ with
        | @cons _ mid₂ _ h₂ q₂ =>
          rcases mid₂ with w | e'
          · have hu_mem : u ∈ e := oneSubdivision_adj_inl_inr.mp h₁
            have hw_mem : w ∈ e := oneSubdivision_adj_inr_inl.mp h₂
            have hstep : B.edist u w ≤ 1 := by
              by_cases huw : u = w
              · subst huw; simp
              · have he_eq : e = s(u, w) := by
                  induction e using Sym2.ind with | _ a b =>
                  exact sym2_eq_of_mem_of_ne hu_mem hw_mem huw
                have hadj : B.Adj u w := B.mem_edgeSet.mp (he_eq ▸ he)
                rw [edist_eq_one_iff_adj.mpr hadj]
            have htail : 2 * B.edist w v ≤ q₂.length :=
              ih q₂.length (by simp [← hqn]) q₂ rfl
            calc 2 * B.edist u v ≤ 2 * (B.edist u w + B.edist w v) :=
                  mul_le_mul_right (B.edist_triangle) 2
              _ = 2 * B.edist u w + 2 * B.edist w v := mul_add 2 _ _
              _ ≤ 2 * 1 + q₂.length := add_le_add (mul_le_mul_right hstep 2) htail
              _ ≤ (Walk.cons h₁ (Walk.cons h₂ q₂)).length := by
                  simp only [Walk.length_cons]
                  norm_cast
                  omega
          · exact absurd h₂ oneSubdivision_adj_inr_inr

/-- Extended shortest-path distance between original vertices `.inl u` and `.inl v` in
`B.oneSubdivision` equals `2 * B.edist u v`. -/
@[simp]
theorem edist_oneSubdivision_inl_inl (B : SimpleGraph V) (u v : V) :
    B.oneSubdivision.edist (.inl u) (.inl v) = 2 * B.edist u v := by
  refine le_antisymm ?_ ?_
  · by_cases htop : B.edist u v = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := B.exists_walk_of_edist_ne_top htop
      exact (B.oneSubdivision.edist_le (subdivWalk p)).trans_eq <| by
        rw [length_subdivWalk, ← hp, Nat.cast_mul]; rfl
  · by_cases htop : B.oneSubdivision.edist (.inl u) (.inl v) = ⊤
    · simp [htop]
    · obtain ⟨q, hq⟩ := B.oneSubdivision.exists_walk_of_edist_ne_top htop
      exact hq ▸ two_mul_edist_le_length_subdiv q.length q rfl

/-- Reachability between original vertices in `B.oneSubdivision` agrees with `B`. -/
@[simp]
theorem reachable_oneSubdivision_inl_inl (B : SimpleGraph V) (u v : V) :
    B.oneSubdivision.Reachable (.inl u) (.inl v) ↔ B.Reachable u v := by
  rw [← edist_ne_top_iff_reachable, edist_oneSubdivision_inl_inl, ← edist_ne_top_iff_reachable]
  refine ⟨fun h htop ↦ h (by simp [htop]), fun h hmul ↦ ?_⟩
  by_cases htop : B.edist u v = ⊤
  · exact h htop
  · obtain ⟨p, hp⟩ := B.exists_walk_of_edist_ne_top htop
    rw [← hp, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul] at hmul
    exact ENat.natCast_ne_top _ hmul

/-- Shortest-path distance between original vertices `.inl u` and `.inl v` in
`B.oneSubdivision` equals `2 * B.dist u v`. -/
@[simp]
theorem dist_oneSubdivision_inl_inl (B : SimpleGraph V) (u v : V) :
    B.oneSubdivision.dist (.inl u) (.inl v) = 2 * B.dist u v := by
  by_cases hr : B.Reachable u v
  · have hr' := (reachable_oneSubdivision_inl_inl B u v).mpr hr
    exact ENat.natCast_inj.mp <| by
      rw [hr'.coe_dist_eq_edist, edist_oneSubdivision_inl_inl, Nat.cast_mul,
        ← hr.coe_dist_eq_edist]; rfl
  · have hr' : ¬ B.oneSubdivision.Reachable (.inl u) (.inl v) := by
      simpa [reachable_oneSubdivision_inl_inl] using hr
    rw [dist_eq_zero_of_not_reachable hr', dist_eq_zero_of_not_reachable hr, mul_zero]

/-- If `w ∉ e.1`, every walk in `B.oneSubdivision` from `.inl w` to `.inr e` has length at least
`3`, so `3 ≤ B.oneSubdivision.edist (.inl w) (.inr e)`. -/
theorem three_le_edist_oneSubdivision_inl_inr (B : SimpleGraph V) {w : V}
    {e : {e : Sym2 V // e ∈ B.edgeSet}} (hw : w ∉ e.val) :
    3 ≤ B.oneSubdivision.edist (.inl w) (.inr e) := by
  by_cases htop : B.oneSubdivision.edist (.inl w) (.inr e) = ⊤
  · simp [htop]
  · obtain ⟨q, hq⟩ := B.oneSubdivision.exists_walk_of_edist_ne_top htop
    rw [← hq]
    norm_cast
    cases q with
    | @cons _ mid₁ _ h₁ q₁ =>
      rcases mid₁ with u | e₁
      · exact absurd h₁ oneSubdivision_adj_inl_inl
      · cases q₁ with
        | nil => exact absurd (oneSubdivision_adj_inl_inr.mp h₁) hw
        | @cons _ mid₂ _ h₂ q₂ =>
          rcases mid₂ with u | e₂
          · cases q₂ with
            | cons _ _ => simp only [Walk.length_cons]; omega
          · exact absurd h₂ oneSubdivision_adj_inr_inr

/-- Finite-distance version of `SimpleGraph.three_le_edist_oneSubdivision_inl_inr`. -/
theorem three_le_dist_oneSubdivision_inl_inr (B : SimpleGraph V) {w : V}
    {e : {e : Sym2 V // e ∈ B.edgeSet}} (hw : w ∉ e.val)
    (hr : B.oneSubdivision.Reachable (.inl w) (.inr e)) :
    3 ≤ B.oneSubdivision.dist (.inl w) (.inr e) := by
  have h := three_le_edist_oneSubdivision_inl_inr B hw
  rw [← hr.coe_dist_eq_edist] at h
  exact_mod_cast h

end OneSubdivisionMetric

/-! ### 4. Smoothing Recovery on Subdivided Pendant Attachments -/

section SmoothSubdivRecovery

variable {V : Type*}

/-- Degree of an original vertex `.inl (.inl v)` in
`B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))`. -/
@[simp]
theorem degree_attachPendants_oneSubdivision_inl_inl [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (count : V → ℕ) (v : V) :
    (B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))).degree (.inl (.inl v)) =
      B.degree v + count v := by
  rw [degree_attachPendants_inl, degree_oneSubdivision_inl]; rfl

/-- Degree of an edge-midpoint vertex `.inl (.inr e)` in
`B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))` equals `2`. -/
@[simp]
theorem degree_attachPendants_oneSubdivision_inl_inr [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (count : V → ℕ)
    (e : {e : Sym2 V // e ∈ B.edgeSet}) :
    (B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))).degree (.inl (.inr e)) = 2 := by
  rw [degree_attachPendants_inl, degree_oneSubdivision_inr]; rfl

/-- Degree of an attached pendant leaf `.inr p` in
`B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))` equals `1`. -/
@[simp]
theorem degree_attachPendants_oneSubdivision_inr [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (count : V → ℕ)
    (p : Σ x : OneSubdivVertex B, Fin (Sum.elim count (fun _ ↦ 0) x)) :
    (B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))).degree (.inr p) = 1 :=
  degree_attachPendants_inr _ _ p

/-- Smoothing all degree-`2` vertices of
`B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))` recovers `B.attachPendants count`
canonically up to graph isomorphism whenever `∀ v, B.degree v + count v ≠ 2`. -/
def smoothDegTwoAttachPendantsOneSubdivisionIso [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (count : V → ℕ)
    (hdeg : ∀ v : V, B.degree v + count v ≠ 2) :
    (B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))).smoothDegTwo ≃g
      B.attachPendants count := by
  let H := B.oneSubdivision.attachPendants (Sum.elim count (fun _ ↦ 0))
  have hdeg_iff : ∀ z : OneSubdivVertex B ⊕ Σ x : OneSubdivVertex B,
      Fin (Sum.elim count (fun _ ↦ 0) x), H.degree z = 2 ↔ ∃ e, z = .inl (.inr e) := by
    rintro ((v | e) | ⟨v | e, i⟩)
    · rw [degree_attachPendants_oneSubdivision_inl_inl]
      refine ⟨fun h ↦ (hdeg v h).elim, fun ⟨e, h⟩ ↦ by cases h⟩
    · rw [degree_attachPendants_oneSubdivision_inl_inr]; exact ⟨fun _ ↦ ⟨e, rfl⟩, fun _ ↦ rfl⟩
    · rw [degree_attachPendants_oneSubdivision_inr]
      refine ⟨fun h ↦ by omega, fun ⟨e, h⟩ ↦ by cases h⟩
    · exact Fin.elim0 i
  have hind : ∀ ⦃x y : OneSubdivVertex B ⊕ Σ x : OneSubdivVertex B,
      Fin (Sum.elim count (fun _ ↦ 0) x)⦄, H.Adj x y → H.degree x = 2 → H.degree y ≠ 2 := by
    intro x y hxy hx
    obtain ⟨e, rfl⟩ := (hdeg_iff x).mp hx
    intro hy
    obtain ⟨e', rfl⟩ := (hdeg_iff y).mp hy
    simp [H] at hxy
  let toF : {u // H.degree u ≠ 2} → V ⊕ Σ v : V, Fin (count v) := fun
    | ⟨.inl (.inl v), _⟩ => .inl v
    | ⟨.inl (.inr e), hd⟩ => absurd (degree_attachPendants_oneSubdivision_inl_inr B count e) hd
    | ⟨.inr ⟨.inl v, i⟩, _⟩ => .inr ⟨v, i⟩
    | ⟨.inr ⟨.inr _, i⟩, _⟩ => Fin.elim0 i
  let invF : (V ⊕ Σ v : V, Fin (count v)) → {u // H.degree u ≠ 2} := fun
    | .inl v => ⟨.inl (.inl v), by
        rw [degree_attachPendants_oneSubdivision_inl_inl]; exact hdeg v⟩
    | .inr ⟨v, i⟩ => ⟨.inr ⟨.inl v, i⟩, by
        rw [degree_attachPendants_oneSubdivision_inr]; decide⟩
  have hleft : ∀ a : {u // H.degree u ≠ 2}, invF (toF a) = a := by
    rintro ⟨((v | e) | ⟨v | e, i⟩), hd⟩
    · rfl
    · exact absurd (degree_attachPendants_oneSubdivision_inl_inr B count e) hd
    · rfl
    · exact Fin.elim0 i
  have hright : ∀ b : (V ⊕ Σ v : V, Fin (count v)), toF (invF b) = b := by
    rintro (v | ⟨v, i⟩) <;> rfl
  have hmap : ∀ x y : (V ⊕ Σ v : V, Fin (count v)),
      H.smoothDegTwo.Adj (invF x) (invF y) ↔ (B.attachPendants count).Adj x y := by
    rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩)
    · rw [attachPendants_adj_inl_inl, smoothDegTwo_adj_of_indep hind]
      constructor
      · rintro ⟨hne, hadj | ⟨z, hdz, hxz, hzy⟩⟩
        · simp [H, invF] at hadj
        · obtain ⟨e, rfl⟩ := (hdeg_iff z).mp hdz
          have hue : u ∈ e.val := by simpa [H, invF] using hxz
          have hve : v ∈ e.val := by simpa [H, invF] using hzy
          have huv : u ≠ v := fun h ↦ hne (Subtype.ext (congrArg (Sum.inl ∘ Sum.inl) h))
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b =>
          have heq : s(a, b) = s(u, v) := by
            simp only [Sym2.mem_iff] at hue hve
            rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
            · exact (huv rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (huv rfl).elim
          exact B.mem_edgeSet.mp (heq ▸ he)
      · intro huv
        refine ⟨fun h ↦ huv.ne (Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val h))),
          Or.inr ⟨.inl (.inr ⟨s(u, v), huv⟩),
            degree_attachPendants_oneSubdivision_inl_inr B count _, ?_, ?_⟩⟩
        · simp [H, invF]
        · simp [H, invF]
    · rw [attachPendants_adj_inl_inr, smoothDegTwo_adj_of_indep hind]
      constructor
      · rintro ⟨_, hadj | ⟨z, hdz, _, hzy⟩⟩
        · simpa [H, invF] using hadj
        · obtain ⟨e, rfl⟩ := (hdeg_iff z).mp hdz
          simp [H, invF] at hzy
      · rintro rfl
        exact ⟨by simp [invF], Or.inl (by simp [H, invF])⟩
    · rw [attachPendants_adj_inr_inl, smoothDegTwo_adj_of_indep hind]
      constructor
      · rintro ⟨_, hadj | ⟨z, hdz, hxz, _⟩⟩
        · simpa [H, invF] using hadj
        · obtain ⟨e, rfl⟩ := (hdeg_iff z).mp hdz
          simp [H, invF] at hxz
      · rintro rfl
        exact ⟨by simp [invF], Or.inl (by simp [H, invF])⟩
    · rw [attachPendants_adj_inr_inr, smoothDegTwo_adj_of_indep hind]
      simp only [iff_false, not_and, not_or]
      refine fun _ ↦ ⟨by simp [H, invF], ?_⟩
      rintro ⟨z, hdz, hxz, _⟩
      obtain ⟨e, rfl⟩ := (hdeg_iff z).mp hdz
      simp [H, invF] at hxz
  refine
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro a₁ a₂
        conv_rhs => rw [← hleft a₁, ← hleft a₂]
        exact (hmap (toF a₁) (toF a₂)).symm }

@[simp]
theorem smoothDegTwoAttachPendantsOneSubdivisionIso_inl_inl [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (count : V → ℕ)
    (hdeg : ∀ v : V, B.degree v + count v ≠ 2) (v : V) (hv) :
    smoothDegTwoAttachPendantsOneSubdivisionIso B count hdeg ⟨.inl (.inl v), hv⟩ = .inl v := rfl

@[simp]
theorem smoothDegTwoAttachPendantsOneSubdivisionIso_inr [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (count : V → ℕ)
    (hdeg : ∀ v : V, B.degree v + count v ≠ 2) (v : V) (i : Fin (count v)) (hi) :
    smoothDegTwoAttachPendantsOneSubdivisionIso B count hdeg ⟨.inr ⟨.inl v, i⟩, hi⟩ =
      .inr ⟨v, i⟩ := rfl

end SmoothSubdivRecovery

/-! ### 5. Sharpness Witness for Degree-Two Smoothing -/

section Witnesses

/-- Section-local decidable adjacency for `completeBipartiteGraph` witness proofs. -/
local instance instDecidableRelCompleteBipartiteGraph (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))

private lemma dist_completeBipartite_fin_two_three_le_two (u v : Fin 2 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).dist u v ≤ 2 := by
  have heq : ∀ x y : Fin 2 ⊕ Fin 3,
      ∃ a : Fin 2 ⊕ Fin 3, (x = y ∨ (completeBipartiteGraph (Fin 2) (Fin 3)).Adj x y) ∨
        ((completeBipartiteGraph (Fin 2) (Fin 3)).Adj x a ∧
         (completeBipartiteGraph (Fin 2) (Fin 3)).Adj a y) := by
    decide
  rcases heq u v with ⟨a, (rfl | hadj) | ⟨h1, h2⟩⟩
  · simp
  · rw [dist_eq_one_iff_adj.mpr hadj]; decide
  · have hle := dist_le (Walk.cons h1 (Walk.cons h2 .nil) :
      (completeBipartiteGraph (Fin 2) (Fin 3)).Walk u v)
    simpa using hle

private lemma isMaximalGeodesic_completeBipartite_inr_step (j k : Fin 3) (hjk : j ≠ k)
    (i : Fin 2) :
    (Walk.cons (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr j) (.inl i) by simp)
      (Walk.cons (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl i) (.inr k) by simp)
        .nil) :
      (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (.inr j) (.inr k)).IsMaximalGeodesic := by
  let H := completeBipartiteGraph (Fin 2) (Fin 3)
  have hdist : H.dist (.inr j) (.inr k) = 2 := by
    refine le_antisymm (dist_completeBipartite_fin_two_three_le_two _ _) ?_
    have hne : (Sum.inr j : Fin 2 ⊕ Fin 3) ≠ .inr k := fun h ↦ hjk (Sum.inr.inj h)
    have hnadj : ¬ H.Adj (.inr j) (.inr k) := by simp [H]
    by_contra! hlt
    interval_cases h : H.dist (.inr j) (.inr k)
    · exact hne (dist_eq_zero_iff_eq_or_not_reachable.mp h |>.resolve_right
        (fun hnr ↦ hnr (Walk.cons (by simp [H] : H.Adj (.inr j) (.inl i))
          (Walk.cons (by simp [H] : H.Adj (.inl i) (.inr k)) .nil)).reachable))
    · exact hnadj (dist_eq_one_iff_adj.mp h)
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [Walk.isGeodesic_iff, hdist]; rfl
  · rw [hdist]; exact dist_completeBipartite_fin_two_three_le_two _ _
  · rw [hdist]; exact dist_completeBipartite_fin_two_three_le_two _ _

/-- Sharpness separation witness: on `H = completeBipartiteGraph (Fin 2) (Fin 3)` ($K_{2,3}$),
smoothing all degree-`2` vertices strictly decreases the geodesic transversal number from `2` to
`1`. -/
theorem smoothDegTwo_completeBipartite_fin_two_three_sharpness :
    (completeBipartiteGraph (Fin 2) (Fin 3)).smoothDegTwo.geodesicTransversalNum = 1 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).geodesicTransversalNum = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).smoothDegTwo.geodesicTransversalNum <
        (completeBipartiteGraph (Fin 2) (Fin 3)).geodesicTransversalNum := by
  let H := completeBipartiteGraph (Fin 2) (Fin 3)
  have hdeg_inl : ∀ i : Fin 2, H.degree (.inl i) ≠ 2 := fun i ↦ by fin_cases i <;> decide
  have hdeg_inr : ∀ j : Fin 3, H.degree (.inr j) = 2 := fun j ↦ by fin_cases j <;> decide
  let iso : H.smoothDegTwo ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun
        | ⟨.inl i, _⟩ => i
        | ⟨.inr j, hd⟩ => absurd (hdeg_inr j) hd
      invFun := fun i ↦ ⟨.inl i, hdeg_inl i⟩
      left_inv := by
        rintro ⟨i | j, hd⟩
        · rfl
        · exact absurd (hdeg_inr j) hd
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨i₁ | j₁, hd₁⟩ ⟨i₂ | j₂, hd₂⟩
        · change (⊤ : SimpleGraph (Fin 2)).Adj i₁ i₂ ↔
            H.smoothDegTwo.Adj ⟨.inl i₁, hd₁⟩ ⟨.inl i₂, hd₂⟩
          rw [top_adj, smoothDegTwo_adj]
          constructor
          · intro hne
            refine ⟨fun h ↦ hne (Sum.inl.inj (congrArg Subtype.val h)),
              Walk.cons (by simp [H] : H.Adj (.inl i₁) (.inr 0))
                (Walk.cons (by simp [H] : H.Adj (.inr 0) (.inl i₂)) .nil), ?_, ?_⟩
            · rw [Walk.isPath_def]; simp [hne]
            · intro z hz hz1 hz2
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact (hz1 rfl).elim
              · exact hdeg_inr 0
              · exact (hz2 rfl).elim
          · rintro ⟨hne, _⟩
            intro heq; subst heq; exact hne rfl
        · exact absurd (hdeg_inr j₂) hd₂
        · exact absurd (hdeg_inr j₁) hd₁
        · exact absurd (hdeg_inr j₁) hd₁ }
  have hsmooth : H.smoothDegTwo.geodesicTransversalNum = 1 := by
    rw [iso.geodesicTransversalNum_eq]
    refine le_antisymm ?_ (one_le_geodesicTransversalNum _)
    have hS : (⊤ : SimpleGraph (Fin 2)).IsGeodesicTransversal
        (({(0 : Fin 2)} : Finset (Fin 2)) : Set (Fin 2)) := by
      intro u v p hp
      have hne : u ≠ v := by
        rintro rfl
        obtain ⟨w, hwu⟩ := exists_ne u
        have hadj : (⊤ : SimpleGraph (Fin 2)).Adj u w := (top_adj _ _).mpr hwu.symm
        have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.2 w hadj
        rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle
        omega
      fin_cases u <;> fin_cases v
      · exact (hne rfl).elim
      · exact ⟨0, p.start_mem_support, by simp⟩
      · exact ⟨0, p.end_mem_support, by simp⟩
      · exact (hne rfl).elim
    simpa using geodesicTransversalNum_le_of_isGeodesicTransversal hS
  have hgt_le : H.geodesicTransversalNum ≤ 2 := by
    let S : Finset (Fin 2 ⊕ Fin 3) := {.inl 0, .inl 1}
    have hS : H.IsGeodesicTransversal (S : Set (Fin 2 ⊕ Fin 3)) := by
      intro x y p hp
      cases hp_len : p.length with
      | zero =>
        obtain rfl : x = y := Walk.eq_of_length_eq_zero hp_len
        have hnb : ∀ z : Fin 2 ⊕ Fin 3, ∃ w : Fin 2 ⊕ Fin 3, H.Adj z w := by decide
        obtain ⟨w, hzw⟩ := hnb x
        have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.2 w hzw
        rw [dist_eq_one_iff_adj.mpr hzw, dist_self] at hle
        omega
      | succ k =>
        have hadj := p.adj_getVert_succ (by omega : 0 < p.length)
        have hmemS : p.getVert 0 ∈ S ∨ p.getVert 1 ∈ S := by
          rcases h0 : p.getVert 0 with i | j <;> rcases h1 : p.getVert 1 with i' | j'
          · rw [h0, h1] at hadj; simp [H] at hadj
          · left; fin_cases i <;> simp [S]
          · right; fin_cases i' <;> simp [S]
          · rw [h0, h1] at hadj; simp [H] at hadj
        rcases hmemS with h0 | h1
        · exact ⟨p.getVert 0, p.getVert_mem_support 0, h0⟩
        · exact ⟨p.getVert 1, p.getVert_mem_support 1, h1⟩
    calc H.geodesicTransversalNum ≤ S.card := geodesicTransversalNum_le_of_isGeodesicTransversal hS
      _ ≤ 2 := Finset.card_le_two
  have hgt_ge : 2 ≤ H.geodesicTransversalNum := by
    obtain ⟨S, hScard, hS⟩ := H.exists_finset_card_eq_geodesicTransversalNum
    by_contra! hlt
    have hS1 : S.card ≤ 1 := by omega
    rcases S.eq_empty_or_nonempty with rfl | ⟨w, hwS⟩
    · obtain ⟨u, v, p, hp⟩ := H.exists_isMaximalGeodesic_of_nonempty
      obtain ⟨z, -, hzS⟩ := hS p hp
      simp at hzS
    · have hSw : S = {w} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨⟨w, hwS⟩, fun z hz ↦ by
          by_contra hzw
          have h2 := Finset.one_lt_card.mpr ⟨z, hz, w, hwS, hzw⟩
          omega⟩
      subst hSw
      have hmiss : ∀ {j k : Fin 3} (hjk : j ≠ k) (i : Fin 2),
          w ≠ .inr j → w ≠ .inl i → w ≠ .inr k → False := fun {j k} hjk i h1 h2 h3 ↦ by
        obtain ⟨z, hz_supp, hz⟩ := hS _ (isMaximalGeodesic_completeBipartite_inr_step j k hjk i)
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false, Finset.coe_singleton, Set.mem_singleton_iff] at hz_supp hz
        subst hz
        rcases hz_supp with rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact h3 rfl
      rcases w with i | j
      · fin_cases i
        · exact hmiss (j := 0) (k := 1) (by decide) 1 (by decide) (by decide) (by decide)
        · exact hmiss (j := 0) (k := 1) (by decide) 0 (by decide) (by decide) (by decide)
      · fin_cases j
        · exact hmiss (j := 1) (k := 2) (by decide) 0 (by decide) (by decide) (by decide)
        · exact hmiss (j := 0) (k := 2) (by decide) 0 (by decide) (by decide) (by decide)
        · exact hmiss (j := 0) (k := 1) (by decide) 0 (by decide) (by decide) (by decide)
  have hgt : H.geodesicTransversalNum = 2 := by omega
  have hlt : H.smoothDegTwo.geodesicTransversalNum < H.geodesicTransversalNum := by omega
  exact ⟨hsmooth, hgt, hlt⟩

end Witnesses

end SimpleGraph
