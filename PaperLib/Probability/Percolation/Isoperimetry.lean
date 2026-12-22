module

public import PaperLib.Probability.Percolation.GraphPercolation
public import TauCeti.Data.Sym.Crosses

/-!
# Graph Edge Boundaries, Isoperimetric Profiles, and Percolation Touches

Building on `PaperLib.Probability.Percolation.GraphPercolation` and `TauCeti.Data.Sym.Crosses`,
this module develops edge boundaries, isoperimetric profiles, and boundary touches for bond
percolation on arbitrary and locally finite graphs:

1. **Edge boundaries and submodularity**: `SimpleGraph.edgeBoundarySet`, cardinality and degree
   bounds, connectivity nonemptiness, full-generality `encard` and `ncard` submodularity via
   `Sym2.ite_crosses_union_add_ite_crosses_inter_le`, and preservation of boundaries and induced
   connectivity inside a connected component (cluster).
2. **Isoperimetric profiles**: global `SimpleGraph.isoperimetricProfile`, subset-anchored
   `SimpleGraph.setIsoperimetricProfile`, vertex-anchored connected
   `SimpleGraph.anchoredIsoperimetricProfile`, and relative anchored isoperimetry
   `SimpleGraph.HasAnchoredIsoperimetryWithRespectTo`.
3. **Boundary touches in bond percolation**: `SimpleGraph.bondInfInCompl`,
   `SimpleGraph.bondTouchEdges`, `SimpleGraph.bondTouches`, exterior locality to
   `SimpleGraph.outsideEdgeSet`, countable measurability, and equivalence with infinite global
   clusters when the open edge boundary is empty.
4. **Touch lower bounds and witnesses**: `SimpleGraph.HasTouchLowerBound`, unconditional proofs at
   $q = 1$, refutation at $q = 0$ under unbounded isoperimetry, and a concrete `[Nontrivial]`
   witness on the quadrant grid `SimpleGraph.natGridGraph` on `ℕ × ℕ`.

## Main declarations

- `SimpleGraph.edgeBoundarySet`, `SimpleGraph.encard_edgeBoundarySet_union_add_inter_le`,
  `SimpleGraph.ncard_edgeBoundarySet_union_add_inter_le`,
  `SimpleGraph.ncard_edgeBoundarySet_induce_cluster_eq`,
  `SimpleGraph.connected_induce_induce_cluster_iff`: edge boundaries, submodularity, and
  cluster-induced invariance.
- `SimpleGraph.isoperimetricProfile`, `SimpleGraph.setIsoperimetricProfile`,
  `SimpleGraph.anchoredIsoperimetricProfile`,
  `SimpleGraph.anchoredIsoperimetricProfile_induce_cluster_eq`,
  `SimpleGraph.HasAnchoredIsoperimetryWithRespectTo`: global, set-based, and anchored
  isoperimetric profiles.
- `SimpleGraph.bondInfInCompl`, `SimpleGraph.bondTouchEdges`, `SimpleGraph.bondTouches`,
  `SimpleGraph.outsideEdgeSet`, `SimpleGraph.bondTouches_eq_of_eqOn_outsideEdgeSet`,
  `SimpleGraph.measurableSet_bondTouches_ge`,
  `SimpleGraph.bondInfInCompl_iff_bondCluster_infinite_of_edgeBoundarySet_empty`: boundary touches,
  exterior locality, measurability, and infinite-cluster correspondence.
- `SimpleGraph.HasTouchLowerBound`, `SimpleGraph.hasTouchLowerBound_one`,
  `SimpleGraph.not_hasTouchLowerBound_zero`, `SimpleGraph.natGridGraph`,
  `SimpleGraph.hasTouchLowerBound_natGridGraph_one`,
  `SimpleGraph.not_hasTouchLowerBound_natGridGraph_zero`: touch lower bounds and quadrant-grid
  witnesses.

## References

* Sahar Diskin, Lyuben Lichev, Ritvik Ramanan Radhakrishnan, Benny Sudakov, Laury Verhoeven,
  *Anchored isoperimetry in percolation*, arXiv:2610.38941 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Graph edge boundary, submodularity, and cluster-induced preservation -/

section EdgeBoundary

variable {V : Type*}

/-- Edge boundary $\partial_E^G S$ of $S \subseteq V$: edges of $G$ crossing between $S$ and
$S^c$. -/
def edgeBoundarySet (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | e.Crosses S}

/-- Definitional expansion of `edgeBoundarySet`. -/
theorem edgeBoundarySet_def (G : SimpleGraph V) (S : Set V) :
    G.edgeBoundarySet S = {e ∈ G.edgeSet | e.Crosses S} := rfl

@[simp, grind =]
theorem mem_edgeBoundarySet (G : SimpleGraph V) (S : Set V) (e : Sym2 V) :
    e ∈ G.edgeBoundarySet S ↔ e ∈ G.edgeSet ∧ e.Crosses S := Iff.rfl

/-- Membership of an explicit unordered pair `s(u, v)` in `G.edgeBoundarySet S`. -/
theorem mem_edgeBoundarySet_mk (G : SimpleGraph V) (S : Set V) (u v : V) :
    s(u, v) ∈ G.edgeBoundarySet S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by simp

@[simp]
theorem edgeBoundarySet_compl (G : SimpleGraph V) (S : Set V) :
    G.edgeBoundarySet Sᶜ = G.edgeBoundarySet S := by ext e; simp

@[simp]
theorem edgeBoundarySet_empty (G : SimpleGraph V) : G.edgeBoundarySet ∅ = ∅ := by
  ext e; refine Sym2.ind (fun _ _ ↦ ?_) e; simp

@[simp]
theorem edgeBoundarySet_univ (G : SimpleGraph V) : G.edgeBoundarySet Set.univ = ∅ := by
  ext e; refine Sym2.ind (fun _ _ ↦ ?_) e; simp

/-- Edge boundaries are monotone in the underlying graph. -/
theorem edgeBoundarySet_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (S : Set V) :
    G.edgeBoundarySet S ⊆ H.edgeBoundarySet S :=
  fun _ ⟨he, hc⟩ ↦ ⟨edgeSet_mono hGH he, hc⟩

/-- In a locally finite graph, every finite vertex subset has finite edge boundary. -/
theorem finite_edgeBoundarySet_of_finite (G : SimpleGraph V) [G.LocallyFinite] {S : Set V}
    (hS : S.Finite) : (G.edgeBoundarySet S).Finite := by
  refine (hS.biUnion fun u _ ↦ (Set.toFinite (G.neighborSet u)).image (fun v ↦ s(u, v))).subset ?_
  intro e he
  refine Sym2.ind (fun u v huv ↦ ?_) e he
  rw [mem_edgeBoundarySet_mk] at huv
  rcases huv with ⟨hadj, ⟨hu, _⟩ | ⟨hv, _⟩⟩
  · exact Set.mem_biUnion hu ⟨v, hadj, rfl⟩
  · exact Set.mem_biUnion hv ⟨u, hadj.symm, Sym2.eq_swap⟩

private lemma exists_edgeBoundarySet_of_walk {G : SimpleGraph V} {S : Set V} :
    ∀ {x y : V}, G.Walk x y → x ∈ S → y ∉ S → (G.edgeBoundarySet S).Nonempty
  | _, _, .nil, hx, hy => False.elim (hy hx)
  | x, _, @Walk.cons _ _ _ w _ hadj q, hx, hy => by
    by_cases hw : w ∈ S
    · exact exists_edgeBoundarySet_of_walk q hw hy
    · exact ⟨s(x, w), (G.mem_edgeBoundarySet_mk S x w).mpr ⟨hadj, Or.inl ⟨hx, hw⟩⟩⟩

/-- In a connected graph, every proper nonempty subset has nonempty edge boundary. -/
theorem edgeBoundarySet_nonempty_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : (G.edgeBoundarySet S).Nonempty := by
  obtain ⟨u, hu⟩ := hS; obtain ⟨v, hv⟩ := hSc; obtain ⟨p⟩ := hconn u v
  exact exists_edgeBoundarySet_of_walk p hu hv

/-- In an infinite connected locally finite graph, every finite nonempty vertex subset has strictly
positive edge-boundary cardinality. -/
theorem ncard_edgeBoundarySet_pos_of_connected {G : SimpleGraph V} [Infinite V] [G.LocallyFinite]
    (hconn : G.Connected) {S : Set V} (hS : S.Finite) (hne : S.Nonempty) :
    0 < (G.edgeBoundarySet S).ncard := by
  have hSc : Sᶜ.Nonempty := by
    obtain ⟨v, _, hv⟩ := (Set.infinite_univ.sdiff hS).nonempty
    exact ⟨v, hv⟩
  exact (Set.ncard_pos (G.finite_edgeBoundarySet_of_finite hS)).mpr
    (edgeBoundarySet_nonempty_of_connected hconn hne hSc)

/-- Degree upper bound $|\partial_E^G S| \le d\,|S|$ on a locally finite graph of maximum degree
at most $d$. -/
theorem ncard_edgeBoundarySet_le_mul_degree {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : ∀ v : V, G.degree v ≤ d) {S : Set V} (hS : S.Finite) :
    (G.edgeBoundarySet S).ncard ≤ d * S.ncard := by
  classical
  let B : Finset (Sym2 V) :=
    hS.toFinset.biUnion fun u ↦ (G.neighborFinset u).image fun v ↦ s(u, v)
  have hsub : G.edgeBoundarySet S ⊆ (B : Set (Sym2 V)) := by
    intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [mem_edgeBoundarySet_mk] at huv
    simp only [B, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Finset.mem_coe, Set.Finite.mem_toFinset, mem_neighborFinset]
    rcases huv with ⟨hadj, ⟨hu, _⟩ | ⟨hv, _⟩⟩
    · exact ⟨u, hu, v, hadj, rfl⟩
    · exact ⟨v, hv, u, hadj.symm, Sym2.eq_swap⟩
  calc
    (G.edgeBoundarySet S).ncard ≤ (B : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet B)
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ ∑ u ∈ hS.toFinset, ((G.neighborFinset u).image fun v ↦ s(u, v)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ u ∈ hS.toFinset, (G.neighborFinset u).card :=
      Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _u ∈ hS.toFinset, d := Finset.sum_le_sum fun u _ ↦ by
      simpa only [card_neighborFinset_eq_degree] using hd u
    _ = hS.toFinset.card * d := by simp
    _ = d * S.ncard := by rw [mul_comm, Set.ncard_eq_toFinset_card S hS]

private lemma crosses_union_inter_bounds (e : Sym2 V) (S T : Set V) :
    (e.Crosses (S ∪ T) → e.Crosses S ∨ e.Crosses T) ∧
      (e.Crosses (S ∩ T) → e.Crosses S ∨ e.Crosses T) ∧
      (e.Crosses (S ∪ T) → e.Crosses (S ∩ T) → e.Crosses S ∧ e.Crosses T) := by
  classical
  have hsub := Sym2.ite_crosses_union_add_ite_crosses_inter_le e (1 : ℕ)
    (fun _ ↦ Nat.zero_le (1 + 1)) S T
  by_cases hU : e.Crosses (S ∪ T) <;> by_cases hI : e.Crosses (S ∩ T) <;>
    by_cases hS : e.Crosses S <;> by_cases hT : e.Crosses T <;>
    simp_all

/-- The edge boundary of a union is contained in the union of the edge boundaries. -/
theorem edgeBoundarySet_union_subset_union (G : SimpleGraph V) (S T : Set V) :
    G.edgeBoundarySet (S ∪ T) ⊆ G.edgeBoundarySet S ∪ G.edgeBoundarySet T :=
  fun e ⟨he, hc⟩ ↦ ((crosses_union_inter_bounds e S T).1 hc).imp (fun h ↦ ⟨he, h⟩) (fun h ↦ ⟨he, h⟩)

/-- The edge boundary of an intersection is contained in the union of the edge boundaries. -/
theorem edgeBoundarySet_inter_subset_union (G : SimpleGraph V) (S T : Set V) :
    G.edgeBoundarySet (S ∩ T) ⊆ G.edgeBoundarySet S ∪ G.edgeBoundarySet T :=
  fun e ⟨he, hc⟩ ↦
    ((crosses_union_inter_bounds e S T).2.1 hc).imp (fun h ↦ ⟨he, h⟩) (fun h ↦ ⟨he, h⟩)

/-- **Submodularity of `encard` edge boundaries** on arbitrary (possibly infinite) simple graphs. -/
theorem encard_edgeBoundarySet_union_add_inter_le (G : SimpleGraph V) (S T : Set V) :
    (G.edgeBoundarySet (S ∪ T)).encard + (G.edgeBoundarySet (S ∩ T)).encard ≤
      (G.edgeBoundarySet S).encard + (G.edgeBoundarySet T).encard := by
  rw [← Set.encard_union_add_encard_inter (G.edgeBoundarySet (S ∪ T)),
    ← Set.encard_union_add_encard_inter (G.edgeBoundarySet S)]
  have hun : G.edgeBoundarySet (S ∪ T) ∪ G.edgeBoundarySet (S ∩ T) ⊆
      G.edgeBoundarySet S ∪ G.edgeBoundarySet T :=
    Set.union_subset (G.edgeBoundarySet_union_subset_union S T)
      (G.edgeBoundarySet_inter_subset_union S T)
  have hin : G.edgeBoundarySet (S ∪ T) ∩ G.edgeBoundarySet (S ∩ T) ⊆
      G.edgeBoundarySet S ∩ G.edgeBoundarySet T := fun e ⟨⟨he, hU⟩, ⟨_, hI⟩⟩ ↦ by
    have ⟨hS, hT⟩ := (crosses_union_inter_bounds e S T).2.2 hU hI
    exact ⟨⟨he, hS⟩, ⟨he, hT⟩⟩
  exact add_le_add (Set.encard_le_encard hun) (Set.encard_le_encard hin)

/-- **Submodularity of `ncard` edge boundaries** whenever both $\partial_E S$ and $\partial_E T$
are finite. -/
theorem ncard_edgeBoundarySet_union_add_inter_le {G : SimpleGraph V} {S T : Set V}
    (hS : (G.edgeBoundarySet S).Finite) (hT : (G.edgeBoundarySet T).Finite) :
    (G.edgeBoundarySet (S ∪ T)).ncard + (G.edgeBoundarySet (S ∩ T)).ncard ≤
      (G.edgeBoundarySet S).ncard + (G.edgeBoundarySet T).ncard := by
  have hU : (G.edgeBoundarySet (S ∪ T)).Finite :=
    (hS.union hT).subset (G.edgeBoundarySet_union_subset_union S T)
  have hI : (G.edgeBoundarySet (S ∩ T)).Finite :=
    (hS.union hT).subset (G.edgeBoundarySet_inter_subset_union S T)
  have h := G.encard_edgeBoundarySet_union_add_inter_le S T
  rw [← hU.cast_ncard_eq, ← hI.cast_ncard_eq, ← hS.cast_ncard_eq, ← hT.cast_ncard_eq] at h
  exact_mod_cast h

/-- Passing to the induced subgraph on a connected component $C = \{u \mid o \leftrightarrow u\}$
preserves the `encard` edge boundary of any subset $W \subseteq C$. -/
theorem encard_edgeBoundarySet_induce_cluster_eq (H : SimpleGraph V) (o : V)
    (W : Set {u : V | H.Reachable o u}) :
    ((H.induce {u : V | H.Reachable o u}).edgeBoundarySet W).encard =
      (H.edgeBoundarySet (Subtype.val '' W)).encard := by
  let C : Set V := {u : V | H.Reachable o u}
  have himg : Sym2.map (Subtype.val : C → V) '' ((H.induce C).edgeBoundarySet W) =
      H.edgeBoundarySet (Subtype.val '' W) := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [Set.mem_image, mem_edgeBoundarySet_mk]
    constructor
    · rintro ⟨e', he', heq⟩
      refine Sym2.ind (fun x y hxy hmap ↦ ?_) e' he' heq
      rw [mem_edgeBoundarySet_mk] at hxy
      rw [Sym2.map_mk] at hmap
      have hcr : (x.val ∈ Subtype.val '' W ∧ y.val ∉ Subtype.val '' W) ∨
          (y.val ∈ Subtype.val '' W ∧ x.val ∉ Subtype.val '' W) :=
        hxy.2.imp
          (fun ⟨hx, hy⟩ ↦ ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ hy (Subtype.ext hzy ▸ hz)⟩)
          (fun ⟨hy, hx⟩ ↦ ⟨⟨y, hy, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ hx (Subtype.ext hzx ▸ hz)⟩)
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hxy.1, hcr⟩
      · exact ⟨hxy.1.symm, hcr.symm⟩
    · rintro ⟨hadj, ⟨⟨x, hxW, rfl⟩, hv⟩ | ⟨⟨y, hyW, rfl⟩, hu⟩⟩
      · let y : C := ⟨v, x.property.trans hadj.reachable⟩
        refine ⟨s(x, y), (mem_edgeBoundarySet_mk _ W x y).mpr
          ⟨hadj, Or.inl ⟨hxW, fun hyW ↦ hv ⟨y, hyW, rfl⟩⟩⟩, rfl⟩
      · let x : C := ⟨u, y.property.trans hadj.symm.reachable⟩
        refine ⟨s(x, y), (mem_edgeBoundarySet_mk _ W x y).mpr
          ⟨hadj, Or.inr ⟨hyW, fun hxW ↦ hu ⟨x, hxW, rfl⟩⟩⟩, rfl⟩
  rw [← himg, (Sym2.map.injective Subtype.val_injective).encard_image]

/-- Passing to the induced subgraph on a connected component preserves the `ncard` edge boundary of
any subset $W \subseteq C$. -/
theorem ncard_edgeBoundarySet_induce_cluster_eq (H : SimpleGraph V) (o : V)
    (W : Set {u : V | H.Reachable o u}) :
    ((H.induce {u : V | H.Reachable o u}).edgeBoundarySet W).ncard =
      (H.edgeBoundarySet (Subtype.val '' W)).ncard := by
  simp only [Set.ncard_def, H.encard_edgeBoundarySet_induce_cluster_eq o W]

private noncomputable def induceInduceIso (H : SimpleGraph V) (C : Set V) (W : Set C) :
    (H.induce C).induce W ≃g H.induce (Subtype.val '' W) :=
  { toEquiv := Equiv.ofBijective
      (fun x : W ↦ (⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩ : (Subtype.val '' W : Set V)))
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val h : _)),
       fun ⟨_, x, hxW, rfl⟩ ↦ ⟨⟨x, hxW⟩, rfl⟩⟩
    map_rel_iff' := Iff.rfl }

/-- Induced connectivity of $W \subseteq C$ in `H.induce C` coincides with induced connectivity of
`Subtype.val '' W` in `H`. -/
theorem connected_induce_induce_cluster_iff (H : SimpleGraph V) (o : V)
    (W : Set {u : V | H.Reachable o u}) :
    ((H.induce {u : V | H.Reachable o u}).induce W).Connected ↔
      (H.induce (Subtype.val '' W)).Connected := by
  let e := induceInduceIso H {u : V | H.Reachable o u} W
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Nonempty (Subtype.val '' W : Set V) := h.nonempty.map e
    refine Connected.mk fun x y ↦ ?_
    have hx : e.toHom (e.symm x) = x := e.apply_symm_apply x
    have hy : e.toHom (e.symm y) = y := e.apply_symm_apply y
    exact hx ▸ hy ▸ (h (e.symm x) (e.symm y)).map e.toHom
  · have : Nonempty W := h.nonempty.map e.symm
    refine Connected.mk fun x y ↦ ?_
    have hx : e.symm.toHom (e x) = x := e.symm_apply_apply x
    have hy : e.symm.toHom (e y) = y := e.symm_apply_apply y
    exact hx ▸ hy ▸ (h (e x) (e y)).map e.symm.toHom

end EdgeBoundary

/-! ### Global, subset-based, and anchored isoperimetric profiles -/

section IsoperimetricProfiles

variable {V : Type*}

/-- Global edge-isoperimetric profile $\Phi_G(n) = \inf\{|\partial_E W| : W \text{ finite},\;
|W| \ge n\}$. -/
noncomputable def isoperimetricProfile (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sInf {(G.edgeBoundarySet W).ncard | (W : Set V) (_ : W.Finite) (_ : n ≤ W.ncard)}

/-- Definitional expansion of `isoperimetricProfile`. -/
theorem isoperimetricProfile_def (G : SimpleGraph V) (n : ℕ) :
    G.isoperimetricProfile n =
      sInf {(G.edgeBoundarySet W).ncard | (W : Set V) (_ : W.Finite) (_ : n ≤ W.ncard)} := rfl

/-- Upper bound on `G.isoperimetricProfile n` from any finite test set of size at least $n$. -/
theorem isoperimetricProfile_le (G : SimpleGraph V) {n : ℕ} {W : Set V} (hW : W.Finite)
    (hn : n ≤ W.ncard) : G.isoperimetricProfile n ≤ (G.edgeBoundarySet W).ncard :=
  Nat.sInf_le ⟨W, hW, hn, rfl⟩

@[simp]
theorem isoperimetricProfile_zero (G : SimpleGraph V) : G.isoperimetricProfile 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (G.isoperimetricProfile_le Set.finite_empty (Nat.zero_le _)).trans (by simp)

/-- Lower bound on `G.isoperimetricProfile n` over an infinite vertex set. -/
theorem le_isoperimetricProfile (G : SimpleGraph V) [Infinite V] {n m : ℕ}
    (h : ∀ W : Set V, W.Finite → n ≤ W.ncard → m ≤ (G.edgeBoundarySet W).ncard) :
    m ≤ G.isoperimetricProfile n := by
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq V n
  refine le_csInf ⟨(G.edgeBoundarySet (F : Set V)).ncard, F, Finset.finite_toSet F, ?_, rfl⟩ ?_
  · rw [Set.ncard_coe_finset, hF]
  · rintro _ ⟨W, hW, hn, rfl⟩; exact h W hW hn

/-- On an infinite vertex set, `G.isoperimetricProfile` is nondecreasing in $n$. -/
theorem isoperimetricProfile_mono (G : SimpleGraph V) [Infinite V] :
    Monotone G.isoperimetricProfile :=
  fun _ _ hle ↦ G.le_isoperimetricProfile fun _ hW hn ↦ G.isoperimetricProfile_le hW (hle.trans hn)

/-- On an infinite connected locally finite graph, `G.isoperimetricProfile n` is strictly positive
for all $n \ge 1$. -/
theorem isoperimetricProfile_pos (G : SimpleGraph V) [Infinite V] [G.LocallyFinite]
    (hconn : G.Connected) {n : ℕ} (hn : 1 ≤ n) : 0 < G.isoperimetricProfile n :=
  G.le_isoperimetricProfile fun _ hW hWn ↦
    ncard_edgeBoundarySet_pos_of_connected hconn hW
      ((Set.ncard_pos hW).mp (lt_of_lt_of_le Nat.zero_lt_one (hn.trans hWn)))

/-- Subset-anchored edge-isoperimetric profile
$\Phi_G(S) = \inf\{|\partial_E W| : W \text{ finite},\; S \subseteq W\}$. -/
noncomputable def setIsoperimetricProfile (G : SimpleGraph V) (S : Set V) : ℕ :=
  sInf {(G.edgeBoundarySet W).ncard | (W : Set V) (_ : W.Finite) (_ : S ⊆ W)}

/-- Definitional expansion of `setIsoperimetricProfile`. -/
theorem setIsoperimetricProfile_def (G : SimpleGraph V) (S : Set V) :
    G.setIsoperimetricProfile S =
      sInf {(G.edgeBoundarySet W).ncard | (W : Set V) (_ : W.Finite) (_ : S ⊆ W)} := rfl

/-- Upper bound on `G.setIsoperimetricProfile S` from any finite superset $W \supseteq S$. -/
theorem setIsoperimetricProfile_le (G : SimpleGraph V) {S W : Set V} (hW : W.Finite)
    (hSW : S ⊆ W) : G.setIsoperimetricProfile S ≤ (G.edgeBoundarySet W).ncard :=
  Nat.sInf_le ⟨W, hW, hSW, rfl⟩

/-- Lower bound on `G.setIsoperimetricProfile S` for a finite vertex subset $S$. -/
theorem le_setIsoperimetricProfile (G : SimpleGraph V) {S : Set V} (hS : S.Finite) {m : ℕ}
    (h : ∀ W : Set V, W.Finite → S ⊆ W → m ≤ (G.edgeBoundarySet W).ncard) :
    m ≤ G.setIsoperimetricProfile S :=
  le_csInf ⟨(G.edgeBoundarySet S).ncard, S, hS, Set.Subset.rfl, rfl⟩
    (by rintro _ ⟨W, hW, hSW, rfl⟩; exact h W hW hSW)

/-- `setIsoperimetricProfile` is monotone with respect to subset inclusion on finite sets. -/
theorem setIsoperimetricProfile_mono (G : SimpleGraph V) {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (hS₂ : S₂.Finite) : G.setIsoperimetricProfile S₁ ≤ G.setIsoperimetricProfile S₂ :=
  G.le_setIsoperimetricProfile hS₂ fun _ hW hS₂W ↦ G.setIsoperimetricProfile_le hW (hsub.trans hS₂W)

/-- For every finite subset $S$, `G.isoperimetricProfile S.ncard ≤ G.setIsoperimetricProfile S`. -/
theorem isoperimetricProfile_le_setIsoperimetricProfile (G : SimpleGraph V) {S : Set V}
    (hS : S.Finite) : G.isoperimetricProfile S.ncard ≤ G.setIsoperimetricProfile S :=
  G.le_setIsoperimetricProfile hS fun _ hW hSW ↦
    G.isoperimetricProfile_le hW (Set.ncard_le_ncard hSW hW)

/-- For every finite subset $S$, `G.setIsoperimetricProfile S ≤ (G.edgeBoundarySet S).ncard`. -/
theorem setIsoperimetricProfile_le_ncard_edgeBoundarySet (G : SimpleGraph V) {S : Set V}
    (hS : S.Finite) : G.setIsoperimetricProfile S ≤ (G.edgeBoundarySet S).ncard :=
  G.setIsoperimetricProfile_le hS Set.Subset.rfl

/-- On an infinite connected locally finite graph, every finite nonempty subset has strictly
positive `setIsoperimetricProfile`. -/
theorem setIsoperimetricProfile_pos (G : SimpleGraph V) [Infinite V] [G.LocallyFinite]
    (hconn : G.Connected) {S : Set V} (hS : S.Finite) (hne : S.Nonempty) :
    0 < G.setIsoperimetricProfile S :=
  G.le_setIsoperimetricProfile hS fun _ hW hSW ↦
    ncard_edgeBoundarySet_pos_of_connected hconn hW (hne.mono hSW)

/-- Vertex-anchored connected edge-isoperimetric profile
$\Phi_H^{\mathrm{anch}}(o, n) = \inf\{|\partial_E W| : o \in W,\; H[W] \text{ connected},\;
W \text{ finite},\; |W| \ge n\}$. -/
noncomputable def anchoredIsoperimetricProfile (H : SimpleGraph V) (o : V) (n : ℕ) : ℕ :=
  sInf {(H.edgeBoundarySet W).ncard | (W : Set V) (_ : o ∈ W) (_ : (H.induce W).Connected)
    (_ : W.Finite) (_ : n ≤ W.ncard)}

/-- Definitional expansion of `anchoredIsoperimetricProfile`. -/
theorem anchoredIsoperimetricProfile_def (H : SimpleGraph V) (o : V) (n : ℕ) :
    H.anchoredIsoperimetricProfile o n =
      sInf {(H.edgeBoundarySet W).ncard | (W : Set V) (_ : o ∈ W) (_ : (H.induce W).Connected)
        (_ : W.Finite) (_ : n ≤ W.ncard)} := rfl

private lemma connected_induce_insert {H : SimpleGraph V} {W : Set V}
    (hconnW : (H.induce W).Connected) {u v : V} (hu : u ∈ W) (hadj : H.Adj u v) :
    (H.induce (insert v W)).Connected := by
  let inc : H.induce W →g H.induce (insert v W) :=
    ⟨fun x ↦ ⟨x.val, Set.mem_insert_of_mem v x.property⟩, fun h ↦ h⟩
  let u' : (insert v W : Set V) := ⟨u, Set.mem_insert_of_mem v hu⟩
  have hto : ∀ x : (insert v W : Set V), (H.induce (insert v W)).Reachable x u' := fun ⟨x, hx⟩ ↦ by
    rcases Set.mem_insert_iff.mp hx with hxv | hxW
    · exact (show (H.induce (insert v W)).Adj ⟨x, hx⟩ u' from hxv ▸ hadj.symm).reachable
    · exact (hconnW ⟨x, hxW⟩ ⟨u, hu⟩).map inc
  exact Connected.mk fun x y ↦ (hto x).trans (hto y).symm

/-- Every infinite connected graph contains arbitrarily large finite connected vertex subsets
containing a given anchor vertex $o$. -/
theorem exists_finite_connected_supset_card_ge {H : SimpleGraph V} [Infinite V]
    (hconn : H.Connected) (o : V) (n : ℕ) :
    ∃ W : Set V, o ∈ W ∧ (H.induce W).Connected ∧ W.Finite ∧ n ≤ W.ncard := by
  induction n with
  | zero =>
    refine ⟨{o}, Set.mem_singleton o, Connected.mk fun x y ↦ ?_, Set.finite_singleton o,
      Nat.zero_le _⟩
    have hxy : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.property).trans
      (Set.mem_singleton_iff.mp y.property).symm)
    rw [hxy]
  | succ k ih =>
    obtain ⟨W, hoW, hconnW, hWfin, hk⟩ := ih
    have hWc : Wᶜ.Nonempty := by
      obtain ⟨v, _, hv⟩ := (Set.infinite_univ.sdiff hWfin).nonempty
      exact ⟨v, hv⟩
    obtain ⟨e, he⟩ := edgeBoundarySet_nonempty_of_connected hconn ⟨o, hoW⟩ hWc
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [mem_edgeBoundarySet_mk] at huv
    rcases huv with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · refine ⟨insert v W, Set.mem_insert_of_mem v hoW, connected_induce_insert hconnW hu hadj,
        hWfin.insert v, ?_⟩
      rw [Set.ncard_insert_of_notMem hv hWfin]; omega
    · refine ⟨insert u W, Set.mem_insert_of_mem u hoW, connected_induce_insert hconnW hv hadj.symm,
        hWfin.insert u, ?_⟩
      rw [Set.ncard_insert_of_notMem hu hWfin]; omega

/-- Upper bound on `H.anchoredIsoperimetricProfile o n` from any anchored connected test set. -/
theorem anchoredIsoperimetricProfile_le (H : SimpleGraph V) {o : V} {n : ℕ} {W : Set V}
    (ho : o ∈ W) (hconnW : (H.induce W).Connected) (hW : W.Finite) (hn : n ≤ W.ncard) :
    H.anchoredIsoperimetricProfile o n ≤ (H.edgeBoundarySet W).ncard :=
  Nat.sInf_le ⟨W, ho, hconnW, hW, hn, rfl⟩

/-- Lower bound on `H.anchoredIsoperimetricProfile o n` on an infinite connected graph. -/
theorem le_anchoredIsoperimetricProfile (H : SimpleGraph V) [Infinite V] (hconn : H.Connected)
    (o : V) {n m : ℕ}
    (h : ∀ W : Set V, o ∈ W → (H.induce W).Connected → W.Finite → n ≤ W.ncard →
      m ≤ (H.edgeBoundarySet W).ncard) :
    m ≤ H.anchoredIsoperimetricProfile o n := by
  obtain ⟨W₀, ho₀, hc₀, hfin₀, hn₀⟩ := exists_finite_connected_supset_card_ge hconn o n
  exact le_csInf ⟨(H.edgeBoundarySet W₀).ncard, W₀, ho₀, hc₀, hfin₀, hn₀, rfl⟩
    (by rintro _ ⟨W, ho, hc, hW, hn, rfl⟩; exact h W ho hc hW hn)

/-- On an infinite connected graph, the global isoperimetric profile is at most the anchored
isoperimetric profile. -/
theorem isoperimetricProfile_le_anchoredIsoperimetricProfile (H : SimpleGraph V) [Infinite V]
    (hconn : H.Connected) (o : V) (n : ℕ) :
    H.isoperimetricProfile n ≤ H.anchoredIsoperimetricProfile o n :=
  H.le_anchoredIsoperimetricProfile hconn o fun _ _ _ hW hn ↦ H.isoperimetricProfile_le hW hn

/-- On an infinite connected locally finite graph, `H.anchoredIsoperimetricProfile o n` is strictly
positive for all $n \ge 1$. -/
theorem anchoredIsoperimetricProfile_pos (H : SimpleGraph V) [Infinite V] [H.LocallyFinite]
    (hconn : H.Connected) (o : V) {n : ℕ} (hn : 1 ≤ n) :
    0 < H.anchoredIsoperimetricProfile o n :=
  (H.isoperimetricProfile_pos hconn hn).trans_le
    (H.isoperimetricProfile_le_anchoredIsoperimetricProfile hconn o n)

/-- Passing to the induced subgraph on the connected component of $o$ preserves the anchored
isoperimetric profile at $o$. -/
theorem anchoredIsoperimetricProfile_induce_cluster_eq (H : SimpleGraph V) (o : V) (n : ℕ) :
    (H.induce {u : V | H.Reachable o u}).anchoredIsoperimetricProfile ⟨o, Reachable.refl o⟩ n =
      H.anchoredIsoperimetricProfile o n := by
  let C : Set V := {u : V | H.Reachable o u}
  rw [anchoredIsoperimetricProfile_def, anchoredIsoperimetricProfile_def]
  congr 1; ext k; constructor
  · rintro ⟨W, hoW, hconnW, hWfin, hWn, rfl⟩
    refine ⟨Subtype.val '' W, ⟨⟨o, Reachable.refl o⟩, hoW, rfl⟩,
      (H.connected_induce_induce_cluster_iff o W).mp hconnW, hWfin.image Subtype.val, ?_,
      (H.ncard_edgeBoundarySet_induce_cluster_eq o W).symm⟩
    rwa [Set.ncard_image_of_injective W Subtype.val_injective]
  · rintro ⟨W', hoW', hconnW', hW'fin, hW'n, rfl⟩
    have hW'sub : W' ⊆ C := fun u hu ↦
      (hconnW' ⟨o, hoW'⟩ ⟨u, hu⟩).map (Embedding.induce W').toHom
    let W : Set C := Subtype.val ⁻¹' W'
    have himg : Subtype.val '' W = W' := Set.image_preimage_eq_iff.mpr (by simpa using hW'sub)
    refine ⟨W, hoW', (H.connected_induce_induce_cluster_iff o W).mpr (by rwa [himg]),
      hW'fin.preimage Subtype.val_injective.injOn, ?_, ?_⟩
    · rwa [← Set.ncard_image_of_injective W Subtype.val_injective, himg]
    · rw [H.ncard_edgeBoundarySet_induce_cluster_eq o W, himg]

/-- Strict upper-bound characterization of `H.anchoredIsoperimetricProfile o n` on an infinite
connected graph. -/
theorem anchoredIsoperimetricProfile_lt_iff (H : SimpleGraph V) [Infinite V] (hconn : H.Connected)
    (o : V) (n m : ℕ) :
    H.anchoredIsoperimetricProfile o n < m ↔
      ∃ W : Set V, o ∈ W ∧ (H.induce W).Connected ∧ W.Finite ∧ n ≤ W.ncard ∧
        (H.edgeBoundarySet W).ncard < m := by
  constructor
  · intro hlt
    obtain ⟨W₀, ho₀, hc₀, hfin₀, hn₀⟩ := exists_finite_connected_supset_card_ge hconn o n
    have hmem := Nat.sInf_mem (s := {(H.edgeBoundarySet W).ncard | (W : Set V) (_ : o ∈ W)
      (_ : (H.induce W).Connected) (_ : W.Finite) (_ : n ≤ W.ncard)})
      ⟨(H.edgeBoundarySet W₀).ncard, W₀, ho₀, hc₀, hfin₀, hn₀, rfl⟩
    obtain ⟨W, hoW, hcW, hWfin, hWn, heq⟩ := hmem
    exact ⟨W, hoW, hcW, hWfin, hWn, heq.symm ▸ hlt⟩
  · rintro ⟨W, hoW, hcW, hWfin, hWn, hlt⟩
    exact (H.anchoredIsoperimetricProfile_le hoW hcW hWfin hWn).trans_lt hlt

/-- $H$ has anchored isoperimetry at $o$ with respect to $G$ when
$\liminf_{n \to \infty} \Phi_H^{\mathrm{anch}}(o, n) / \Phi_G(n) > 0$ in `ℝ≥0∞`. -/
def HasAnchoredIsoperimetryWithRespectTo (H G : SimpleGraph V) (o : V) : Prop :=
  0 < Filter.liminf
    (fun n : ℕ ↦ ((H.anchoredIsoperimetricProfile o n : ℝ≥0∞) /
      (G.isoperimetricProfile n : ℝ≥0∞))) Filter.atTop

/-- Definitional expansion of `HasAnchoredIsoperimetryWithRespectTo`. -/
theorem hasAnchoredIsoperimetryWithRespectTo_def (H G : SimpleGraph V) (o : V) :
    H.HasAnchoredIsoperimetryWithRespectTo G o =
      (0 < Filter.liminf
        (fun n : ℕ ↦ ((H.anchoredIsoperimetricProfile o n : ℝ≥0∞) /
          (G.isoperimetricProfile n : ℝ≥0∞))) Filter.atTop) := rfl

/-- An eventual linear lower bound `c * Φ_G(n) ≤ Φ_H^anch(o, n)` with `c > 0` and eventually
positive `Φ_G(n)` implies `H.HasAnchoredIsoperimetryWithRespectTo G o`. -/
theorem hasAnchoredIsoperimetryWithRespectTo_of_eventually_ge (H G : SimpleGraph V) (o : V)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ᶠ n in Filter.atTop, 0 < G.isoperimetricProfile n)
    (hge : ∀ᶠ n in Filter.atTop,
      c * (G.isoperimetricProfile n : ℝ) ≤ (H.anchoredIsoperimetricProfile o n : ℝ)) :
    H.HasAnchoredIsoperimetryWithRespectTo G o := by
  rw [hasAnchoredIsoperimetryWithRespectTo_def]
  refine (ENNReal.ofReal_pos.mpr hc).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hpos, hge] with n hn hgn
  have hne0 : (G.isoperimetricProfile n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal hgn

end IsoperimetricProfiles

/-! ### Percolation touches, exterior locality, measurability, and infinite-cluster bridge -/

section BondTouches

variable {V : Type*} (G : SimpleGraph V)

/-- Vertex $v \notin S$ belongs to an infinite open component in `(G.bondOpenGraph ω).induce Sᶜ`. -/
def bondInfInCompl (ω : G.edgeSet → Bool) (S : Set V) (v : V) : Prop :=
  ∃ hv : v ∉ S,
    {w : (Sᶜ : Set V) |
      ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable ⟨v, hv⟩ w}.Infinite

/-- Definitional expansion of `bondInfInCompl`. -/
theorem bondInfInCompl_def (ω : G.edgeSet → Bool) (S : Set V) (v : V) :
    G.bondInfInCompl ω S v =
      (∃ hv : v ∉ S,
        {w : (Sᶜ : Set V) |
          ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable ⟨v, hv⟩ w}.Infinite) := rfl

@[simp, grind =]
theorem bondInfInCompl_iff (ω : G.edgeSet → Bool) (S : Set V) (v : V) :
    G.bondInfInCompl ω S v ↔
      ∃ hv : v ∉ S,
        {w : (Sᶜ : Set V) |
          ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable ⟨v, hv⟩ w}.Infinite := Iff.rfl

/-- Boundary edges of $S$ in $G$ whose exterior endpoint lies in an infinite open component of
$G_\omega[S^c]$. -/
def bondTouchEdges (ω : G.edgeSet → Bool) (S : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeBoundarySet S | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) ∧ G.bondInfInCompl ω S v}

/-- Definitional expansion of `bondTouchEdges`. -/
theorem bondTouchEdges_def (ω : G.edgeSet → Bool) (S : Set V) :
    G.bondTouchEdges ω S =
      {e ∈ G.edgeBoundarySet S |
        ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) ∧ G.bondInfInCompl ω S v} := rfl

@[simp, grind =]
theorem mem_bondTouchEdges (ω : G.edgeSet → Bool) (S : Set V) (e : Sym2 V) :
    e ∈ G.bondTouchEdges ω S ↔
      e ∈ G.edgeBoundarySet S ∧ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) ∧ G.bondInfInCompl ω S v := Iff.rfl

/-- Membership of an explicit unordered pair `s(u, v)` in `G.bondTouchEdges ω S`. -/
theorem mem_bondTouchEdges_mk (ω : G.edgeSet → Bool) (S : Set V) (u v : V) :
    s(u, v) ∈ G.bondTouchEdges ω S ↔
      G.Adj u v ∧ ((u ∈ S ∧ G.bondInfInCompl ω S v) ∨ (v ∈ S ∧ G.bondInfInCompl ω S u)) := by
  constructor
  · rintro ⟨hbd, a, haS, b, _, heq, hinf⟩
    have hadj : G.Adj u v := G.mem_edgeSet.mp hbd.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, Or.inl ⟨haS, hinf⟩⟩
    · exact ⟨hadj, Or.inr ⟨haS, hinf⟩⟩
  · rintro ⟨hadj, ⟨hu, hvinf⟩ | ⟨hv, huinf⟩⟩
    · exact ⟨(G.mem_edgeBoundarySet_mk S u v).mpr ⟨hadj, Or.inl ⟨hu, hvinf.1⟩⟩,
        u, hu, v, hvinf.1, rfl, hvinf⟩
    · exact ⟨(G.mem_edgeBoundarySet_mk S u v).mpr ⟨hadj, Or.inr ⟨hv, huinf.1⟩⟩,
        v, hv, u, huinf.1, Sym2.eq_swap, huinf⟩

/-- Number of boundary touches $t_\omega(S) = |\mathrm{Touch}_\omega(S)|$ of $S$ in bond
configuration $\omega$. -/
noncomputable def bondTouches (ω : G.edgeSet → Bool) (S : Set V) : ℕ :=
  (G.bondTouchEdges ω S).ncard

/-- Definitional expansion of `bondTouches`. -/
theorem bondTouches_def (ω : G.edgeSet → Bool) (S : Set V) :
    G.bondTouches ω S = (G.bondTouchEdges ω S).ncard := rfl

/-- Every touch edge belongs to the edge boundary of $S$. -/
theorem bondTouchEdges_subset_edgeBoundarySet (ω : G.edgeSet → Bool) (S : Set V) :
    G.bondTouchEdges ω S ⊆ G.edgeBoundarySet S := fun _ h ↦ h.1

/-- On a locally finite graph, every finite set $S$ has finitely many touch edges. -/
theorem finite_bondTouchEdges_of_finite [G.LocallyFinite] (ω : G.edgeSet → Bool) {S : Set V}
    (hS : S.Finite) : (G.bondTouchEdges ω S).Finite :=
  (G.finite_edgeBoundarySet_of_finite hS).subset (G.bondTouchEdges_subset_edgeBoundarySet ω S)

/-- `bondInfInCompl` is monotone in the edge configuration $\omega$. -/
theorem bondInfInCompl_mono {ω₁ ω₂ : G.edgeSet → Bool} (hle : ω₁ ≤ ω₂) {S : Set V} {v : V}
    (h : G.bondInfInCompl ω₁ S v) : G.bondInfInCompl ω₂ S v := by
  rcases h with ⟨hv, hinf⟩
  exact ⟨hv, hinf.mono fun _ hw ↦
    Reachable.mono (fun _ _ hadj ↦ G.bondOpenGraph_mono hle hadj) hw⟩

/-- `bondTouchEdges` is monotone in the edge configuration $\omega$. -/
theorem bondTouchEdges_mono {ω₁ ω₂ : G.edgeSet → Bool} (hle : ω₁ ≤ ω₂) (S : Set V) :
    G.bondTouchEdges ω₁ S ⊆ G.bondTouchEdges ω₂ S :=
  fun _ ⟨hbd, u, hu, v, hv, heq, hinf⟩ ↦ ⟨hbd, u, hu, v, hv, heq, G.bondInfInCompl_mono hle hinf⟩

/-- On a locally finite graph with finite $S$, `bondTouches · S` is monotone in $\omega$. -/
theorem bondTouches_mono [G.LocallyFinite] {S : Set V} (hS : S.Finite) :
    Monotone (fun ω ↦ G.bondTouches ω S) :=
  fun _ _ hle ↦ Set.ncard_le_ncard (G.bondTouchEdges_mono hle S)
    (G.finite_bondTouchEdges_of_finite _ hS)

/-- On a locally finite graph with finite $S$, `{ω | t ≤ G.bondTouches ω S}` is an upper set. -/
theorem isUpperSet_bondTouches_ge [G.LocallyFinite] {S : Set V} (hS : S.Finite) (t : ℕ) :
    IsUpperSet {ω | t ≤ G.bondTouches ω S} :=
  fun _ _ hle ht ↦ ht.trans (G.bondTouches_mono hS hle)

/-- On a locally finite graph with finite $S$, the touch count is bounded by the edge-boundary
cardinality. -/
theorem bondTouches_le_ncard_edgeBoundarySet [G.LocallyFinite] {S : Set V} (hS : S.Finite)
    (ω : G.edgeSet → Bool) : G.bondTouches ω S ≤ (G.edgeBoundarySet S).ncard :=
  Set.ncard_le_ncard (G.bondTouchEdges_subset_edgeBoundarySet ω S)
    (G.finite_edgeBoundarySet_of_finite hS)

/-- Edges of $G$ strictly outside $S$ (having neither endpoint in $S$). -/
def outsideEdgeSet (S : Set V) : Set G.edgeSet :=
  {e : G.edgeSet | ∀ u ∈ (e : Sym2 V), u ∉ S}

/-- Definitional expansion of `outsideEdgeSet`. -/
theorem outsideEdgeSet_def (S : Set V) :
    G.outsideEdgeSet S = {e : G.edgeSet | ∀ u ∈ (e : Sym2 V), u ∉ S} := rfl

@[simp, grind =]
theorem mem_outsideEdgeSet (S : Set V) (e : G.edgeSet) :
    e ∈ G.outsideEdgeSet S ↔ ∀ u ∈ (e : Sym2 V), u ∉ S := Iff.rfl

private lemma induce_compl_bondOpenGraph_eq_of_eqOn_outsideEdgeSet {ω₁ ω₂ : G.edgeSet → Bool}
    {S : Set V} (h : ∀ e ∈ G.outsideEdgeSet S, ω₁ e = ω₂ e) :
    (G.bondOpenGraph ω₁).induce (Sᶜ : Set V) = (G.bondOpenGraph ω₂).induce (Sᶜ : Set V) := by
  ext x y
  simp only [induce_adj, bondOpenGraph_adj]
  refine exists_congr fun hadj ↦ ?_
  have hout : (⟨s(x.val, y.val), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) ∈ G.outsideEdgeSet S := by
    intro u hu; rcases Sym2.mem_iff.mp hu with rfl | rfl
    exacts [x.property, y.property]
  rw [h _ hout]

/-- `bondInfInCompl` depends only on the configuration restricted to `G.outsideEdgeSet S`. -/
theorem bondInfInCompl_eq_of_eqOn_outsideEdgeSet {ω₁ ω₂ : G.edgeSet → Bool} {S : Set V}
    (h : ∀ e ∈ G.outsideEdgeSet S, ω₁ e = ω₂ e) (v : V) :
    G.bondInfInCompl ω₁ S v = G.bondInfInCompl ω₂ S v := by
  rw [bondInfInCompl_def, bondInfInCompl_def,
    G.induce_compl_bondOpenGraph_eq_of_eqOn_outsideEdgeSet h]

/-- `bondTouchEdges` depends only on the configuration restricted to `G.outsideEdgeSet S`. -/
theorem bondTouchEdges_eq_of_eqOn_outsideEdgeSet {ω₁ ω₂ : G.edgeSet → Bool} {S : Set V}
    (h : ∀ e ∈ G.outsideEdgeSet S, ω₁ e = ω₂ e) :
    G.bondTouchEdges ω₁ S = G.bondTouchEdges ω₂ S := by
  ext e
  simp only [mem_bondTouchEdges]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [G.bondInfInCompl_eq_of_eqOn_outsideEdgeSet h v]

/-- `bondTouches` depends only on the configuration restricted to `G.outsideEdgeSet S`. -/
theorem bondTouches_eq_of_eqOn_outsideEdgeSet {ω₁ ω₂ : G.edgeSet → Bool} {S : Set V}
    (h : ∀ e ∈ G.outsideEdgeSet S, ω₁ e = ω₂ e) :
    G.bondTouches ω₁ S = G.bondTouches ω₂ S := by
  rw [bondTouches_def, bondTouches_def, G.bondTouchEdges_eq_of_eqOn_outsideEdgeSet h]

private lemma reachable_of_fin_tuple_aux {W : Type*} (H : SimpleGraph W) :
    ∀ (k : ℕ) {u v : W} (w : Fin (k + 1) → W), w 0 = u → w (Fin.last k) = v →
      (∀ j : Fin k, H.Adj (w j.castSucc) (w j.succ)) → H.Reachable u v
  | 0, _, _, w, h0, hlast, _ => h0 ▸ hlast ▸ Reachable.refl (w 0)
  | k + 1, _, _, w, h0, hlast, hadj => (h0 ▸ (hadj 0).reachable).trans
      (reachable_of_fin_tuple_aux H k (fun i ↦ w i.succ) rfl hlast fun j ↦ by
        simpa only [Fin.succ_castSucc] using hadj j.succ)

private lemma measurableSet_reachable_induce_compl [Countable V] (S : Set V) (x y : (Sᶜ : Set V)) :
    MeasurableSet {ω : G.edgeSet → Bool |
      ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable x y} := by
  have hiff : ∀ ω : G.edgeSet → Bool,
      ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable x y ↔
        ∃ (k : ℕ) (w : Fin (k + 1) → (Sᶜ : Set V)),
          w 0 = x ∧ w (Fin.last k) = y ∧
            ∀ j : Fin k, ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Adj
              (w j.castSucc) (w j.succ) := fun ω ↦
    ⟨fun ⟨p⟩ ↦ ⟨p.length, fun i ↦ p.getVert i, p.getVert_zero, p.getVert_length, fun j ↦ by
      simpa only [Fin.val_castSucc, Fin.val_succ] using p.adj_getVert_succ j.isLt⟩,
      fun ⟨k, w, h0, hl, ha⟩ ↦ reachable_of_fin_tuple_aux _ k w h0 hl ha⟩
  rw [show {ω : G.edgeSet → Bool | ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable x y} =
      ⋃ (k : ℕ) (w : Fin (k + 1) → (Sᶜ : Set V)) (_ : w 0 = x) (_ : w (Fin.last k) = y),
        ⋂ j : Fin k, {ω : G.edgeSet → Bool |
          ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Adj (w j.castSucc) (w j.succ)} by
    ext ω; simp only [Set.mem_ofPred_eq, hiff, Set.mem_iUnion, Set.mem_iInter, exists_prop]]
  refine .iUnion fun _ ↦ .iUnion fun w ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iInter fun j ↦ ?_
  by_cases hadj : G.Adj (w j.castSucc).val (w j.succ).val
  · simp only [induce_adj, bondOpenGraph_adj, hadj, exists_true_left]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · simp [hadj]

/-- Over a countable vertex set, `{ω | G.bondInfInCompl ω S v}` is measurable. -/
theorem measurableSet_bondInfInCompl [Countable V] (S : Set V) (v : V) :
    MeasurableSet {ω : G.edgeSet → Bool | G.bondInfInCompl ω S v} := by
  by_cases hv : v ∉ S
  · rw [show {ω : G.edgeSet → Bool | G.bondInfInCompl ω S v} =
        {ω | {w : (Sᶜ : Set V) |
          ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable ⟨v, hv⟩ w}.Infinite} by
      ext ω; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩]
    exact measurableSet_infinite_of_forall_mem
      (C := fun ω ↦ {w : (Sᶜ : Set V) | ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable
        ⟨v, hv⟩ w})
      fun w ↦ G.measurableSet_reachable_induce_compl S ⟨v, hv⟩ w
  · simp [hv]

/-- Over a countable vertex set, membership of a fixed edge in `G.bondTouchEdges ω S` is
measurable. -/
theorem measurableSet_mem_bondTouchEdges [Countable V] (S : Set V) (e : Sym2 V) :
    MeasurableSet {ω : G.edgeSet → Bool | e ∈ G.bondTouchEdges ω S} := by
  refine Sym2.ind (fun u v ↦ ?_) e
  by_cases hadj : G.Adj u v
  · rw [show {ω : G.edgeSet → Bool | s(u, v) ∈ G.bondTouchEdges ω S} =
        ({ω | u ∈ S} ∩ {ω | G.bondInfInCompl ω S v}) ∪
          ({ω | v ∈ S} ∩ {ω | G.bondInfInCompl ω S u}) by
      ext ω; rw [Set.mem_ofPred_eq, mem_bondTouchEdges_mk]; simp [hadj]]
    exact ((MeasurableSet.const _).inter (G.measurableSet_bondInfInCompl S v)).union
      ((MeasurableSet.const _).inter (G.measurableSet_bondInfInCompl S u))
  · rw [show {ω : G.edgeSet → Bool | s(u, v) ∈ G.bondTouchEdges ω S} = ∅ by
      ext ω; rw [Set.mem_ofPred_eq, mem_bondTouchEdges_mk]; simp [hadj]]
    exact MeasurableSet.empty

/-- Over a countable locally finite graph with finite $S$, the touch-count event
`{ω | t ≤ G.bondTouches ω S}` is measurable. -/
theorem measurableSet_bondTouches_ge [Countable V] [G.LocallyFinite] {S : Set V} (hS : S.Finite)
    (t : ℕ) : MeasurableSet {ω : G.edgeSet → Bool | t ≤ G.bondTouches ω S} := by
  classical
  let B : Finset (Sym2 V) := (G.finite_edgeBoundarySet_of_finite hS).toFinset
  rw [show {ω : G.edgeSet → Bool | t ≤ G.bondTouches ω S} =
      ⋃ F ∈ B.powerset, ⋃ (_ : t ≤ F.card),
        ⋂ e ∈ F, {ω : G.edgeSet → Bool | e ∈ G.bondTouchEdges ω S} by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_powerset, exists_prop]
    constructor
    · intro ht
      let F : Finset (Sym2 V) := (G.finite_bondTouchEdges_of_finite ω hS).toFinset
      refine ⟨F, fun e he ↦ (Set.Finite.mem_toFinset _).mpr
        (G.bondTouchEdges_subset_edgeBoundarySet ω S ((Set.Finite.mem_toFinset _).mp he)), ?_,
        fun e he ↦ (Set.Finite.mem_toFinset _).mp he⟩
      rwa [← Set.ncard_eq_toFinset_card _ (G.finite_bondTouchEdges_of_finite ω hS)]
    · rintro ⟨F, _, htF, hFsub⟩
      exact htF.trans ((Set.ncard_coe_finset F).symm ▸
        Set.ncard_le_ncard (fun e he ↦ hFsub e he) (G.finite_bondTouchEdges_of_finite ω hS))]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦
    MeasurableSet.iUnion fun _ ↦ Finset.measurableSet_biInter _ fun e _ ↦
      G.measurableSet_mem_bondTouchEdges S e

/-- If $v$ lies in an infinite open component of $G_\omega[S^c]$, then its global open bond cluster
$C_\omega^{\mathrm{bond}}(v)$ is infinite. -/
theorem bondInfInCompl_implies_bondCluster_infinite {ω : G.edgeSet → Bool} {S : Set V} {v : V}
    (h : G.bondInfInCompl ω S v) : (G.bondCluster ω v).Infinite := by
  rcases h with ⟨_, hinf⟩
  refine (hinf.image Subtype.val_injective.injOn).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hw.map (Embedding.induce (Sᶜ : Set V)).toHom

private lemma walk_notMem_and_lift_of_edgeBoundarySet_empty {H : SimpleGraph V} {S : Set V}
    (hbd : H.edgeBoundarySet S = ∅) :
    ∀ {x y : V}, H.Walk x y → ∀ (hx : x ∉ S),
      ∃ hy : y ∉ S, (H.induce (Sᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, hx => ⟨hx, Reachable.refl _⟩
  | x, _, @Walk.cons _ _ _ w _ hadj q, hx => by
    have hw : w ∉ S := fun hwS ↦ by
      have hmem : s(x, w) ∈ H.edgeBoundarySet S :=
        (H.mem_edgeBoundarySet_mk S x w).mpr ⟨hadj, Or.inr ⟨hwS, hx⟩⟩
      rw [hbd] at hmem; exact hmem
    obtain ⟨hy, hr⟩ := walk_notMem_and_lift_of_edgeBoundarySet_empty hbd q hw
    exact ⟨hy, (show (H.induce (Sᶜ : Set V)).Adj ⟨x, hx⟩ ⟨w, hw⟩ from hadj).reachable.trans hr⟩

/-- When the open edge boundary of $S$ is empty, an exterior vertex $v \notin S$ satisfies
`G.bondInfInCompl ω S v` iff its global open cluster `G.bondCluster ω v` is infinite. -/
theorem bondInfInCompl_iff_bondCluster_infinite_of_edgeBoundarySet_empty {ω : G.edgeSet → Bool}
    {S : Set V} (hbd : (G.bondOpenGraph ω).edgeBoundarySet S = ∅) {v : V} (hv : v ∉ S) :
    G.bondInfInCompl ω S v ↔ (G.bondCluster ω v).Infinite := by
  refine ⟨G.bondInfInCompl_implies_bondCluster_infinite, fun hinf ↦ ⟨hv, fun hfin ↦ hinf ?_⟩⟩
  refine (hfin.image Subtype.val).subset fun u ⟨p⟩ ↦ ?_
  obtain ⟨hu, hr⟩ := walk_notMem_and_lift_of_edgeBoundarySet_empty hbd p hv
  exact ⟨⟨u, hu⟩, hr, rfl⟩

/-- When the open edge boundary of $S$ is empty, `G.bondTouchEdges ω S` consists precisely of edges
in `G.edgeBoundarySet S` whose exterior endpoint lies in an infinite open cluster of
`G.bondOpenGraph ω`. -/
theorem bondTouchEdges_eq_of_edgeBoundarySet_empty {ω : G.edgeSet → Bool} {S : Set V}
    (hbd : (G.bondOpenGraph ω).edgeBoundarySet S = ∅) :
    G.bondTouchEdges ω S =
      {e ∈ G.edgeBoundarySet S |
        ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) ∧ (G.bondCluster ω v).Infinite} := by
  ext e
  simp only [mem_bondTouchEdges, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦
      G.bondInfInCompl_iff_bondCluster_infinite_of_edgeBoundarySet_empty hbd hv

end BondTouches

/-! ### Touch lower bound property, unconditional regimes, and quadrant-grid witnesses -/

section TouchLowerBound

variable {V : Type*}

/-- Exponential touch lower-bound property at bond density $q \in [0, 1]$: for every
$\varepsilon \in (0, 1)$, there exists $c > 0$ such that every finite $S \subseteq V$ and integer
$1 \le t \le c\,\Phi_G(S)$ satisfy $\mathbb{P}_{G, q}^{\mathrm{bond}}(t_\omega(S) \ge t) \ge
(1 - \varepsilon)^t$. -/
def HasTouchLowerBound (G : SimpleGraph V) (q : unitInterval) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
    ∀ S : Set V, S.Finite → ∀ t : ℕ, 1 ≤ t →
      (t : ℝ) ≤ c * (G.setIsoperimetricProfile S : ℝ) →
      (1 - ε) ^ t ≤ (G.bondMeasure q).real {ω | t ≤ G.bondTouches ω S}

/-- Definitional expansion of `HasTouchLowerBound`. -/
theorem hasTouchLowerBound_def (G : SimpleGraph V) (q : unitInterval) :
    G.HasTouchLowerBound q =
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
        ∀ S : Set V, S.Finite → ∀ t : ℕ, 1 ≤ t →
          (t : ℝ) ≤ c * (G.setIsoperimetricProfile S : ℝ) →
          (1 - ε) ^ t ≤ (G.bondMeasure q).real {ω | t ≤ G.bondTouches ω S}) := rfl

/-- Deterministic touch lower bound at full density ($\omega \equiv \mathrm{true}$): absorbing all
finite exterior components adjacent to $S$ yields `G.setIsoperimetricProfile S ≤
G.bondTouches (fun _ ↦ true) S`. -/
theorem setIsoperimetricProfile_le_bondTouches_true (G : SimpleGraph V) [G.LocallyFinite]
    {S : Set V} (hS : S.Finite) :
    G.setIsoperimetricProfile S ≤ G.bondTouches (fun _ ↦ true) S := by
  classical
  let H : SimpleGraph (Sᶜ : Set V) := G.induce (Sᶜ : Set V)
  let N : Set (Sᶜ : Set V) :=
    {v : (Sᶜ : Set V) | (∃ u ∈ S, G.Adj u v.val) ∧ {w : (Sᶜ : Set V) | H.Reachable v w}.Finite}
  have hNfin : N.Finite := by
    have hnb : (⋃ u ∈ S, G.neighborSet u).Finite :=
      hS.biUnion fun u _ ↦ Set.toFinite (G.neighborSet u)
    refine (hnb.preimage Subtype.val_injective.injOn).subset ?_
    rintro v ⟨⟨u, hu, hadj⟩, _⟩
    exact Set.mem_biUnion hu hadj
  let W : Set V := S ∪ ⋃ v ∈ N, Subtype.val '' {w : (Sᶜ : Set V) | H.Reachable v w}
  have hWfin : W.Finite := hS.union (hNfin.biUnion fun _ hv ↦ hv.2.image Subtype.val)
  have hSW : S ⊆ W := Set.subset_union_left
  have hbd_sub : G.edgeBoundarySet W ⊆ G.bondTouchEdges (fun _ ↦ true) S := by
    intro e he
    refine Sym2.ind (fun x y hxy ↦ ?_) e he
    rw [mem_edgeBoundarySet_mk] at hxy
    have hstep : ∀ {a b : V}, G.Adj a b → a ∈ W → b ∉ W →
        a ∈ S ∧ G.bondInfInCompl (fun _ ↦ true) S b := by
      intro a b hadj haW hbW
      have hbS : b ∉ S := fun hb ↦ hbW (hSW hb)
      have haS : a ∈ S := by
        rcases haW with ha | ha
        · exact ha
        · exfalso
          obtain ⟨v, hvN, haComp⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨w, hwReach, rfl⟩ := haComp
          have hbReach : H.Reachable v ⟨b, hbS⟩ :=
            hwReach.trans (show H.Adj w ⟨b, hbS⟩ from hadj).reachable
          exact hbW (Set.mem_union_right _ (Set.mem_biUnion hvN ⟨⟨b, hbS⟩, hbReach, rfl⟩))
      refine ⟨haS, hbS, fun hfin ↦ ?_⟩
      have hbN : (⟨b, hbS⟩ : (Sᶜ : Set V)) ∈ N :=
        ⟨⟨a, haS, hadj⟩, by simpa [H] using hfin⟩
      exact hbW (Set.mem_union_right _ (Set.mem_biUnion hbN ⟨⟨b, hbS⟩, Reachable.refl _, rfl⟩))
    rw [mem_bondTouchEdges_mk]
    rcases hxy with ⟨hadj, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact ⟨hadj, Or.inl (hstep hadj hx hy)⟩
    · exact ⟨hadj, Or.inr (hstep hadj.symm hy hx)⟩
  calc
    G.setIsoperimetricProfile S ≤ (G.edgeBoundarySet W).ncard :=
      G.setIsoperimetricProfile_le hWfin hSW
    _ ≤ (G.bondTouchEdges (fun _ ↦ true) S).ncard :=
      Set.ncard_le_ncard hbd_sub (G.finite_bondTouchEdges_of_finite _ hS)
    _ = G.bondTouches (fun _ ↦ true) S := rfl

/-- Every locally finite graph unconditionally satisfies `HasTouchLowerBound 1` (with $c = 1$). -/
theorem hasTouchLowerBound_one (G : SimpleGraph V) [G.LocallyFinite] :
    G.HasTouchLowerBound 1 := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun S hS t _ ht_le ↦ ?_⟩
  have ht_nat : t ≤ G.setIsoperimetricProfile S := by
    have : (t : ℝ) ≤ (G.setIsoperimetricProfile S : ℝ) := by simpa using ht_le
    exact_mod_cast this
  have hmem : (fun _ : G.edgeSet ↦ true) ∈ {ω | t ≤ G.bondTouches ω S} :=
    ht_nat.trans (G.setIsoperimetricProfile_le_bondTouches_true hS)
  rw [bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]
  exact pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])

/-- Any locally finite graph with unbounded `setIsoperimetricProfile` fails `HasTouchLowerBound
0`. -/
theorem not_hasTouchLowerBound_zero (G : SimpleGraph V) [G.LocallyFinite]
    (hunb : ∀ M : ℕ, ∃ S : Set V, S.Finite ∧ M ≤ G.setIsoperimetricProfile S) :
    ¬ G.HasTouchLowerBound 0 := by
  intro h
  obtain ⟨c, hc, hbound⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨S, hS, hM⟩ := hunb ⌈(1 : ℝ) / c⌉₊
  have h1le : ((1 : ℕ) : ℝ) ≤ c * (G.setIsoperimetricProfile S : ℝ) := by
    have hceil : (1 : ℝ) / c ≤ (⌈(1 : ℝ) / c⌉₊ : ℝ) := Nat.le_ceil _
    have hM' : (⌈(1 : ℝ) / c⌉₊ : ℝ) ≤ (G.setIsoperimetricProfile S : ℝ) := by exact_mod_cast hM
    have hmul : 1 ≤ c * (⌈(1 : ℝ) / c⌉₊ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    calc
      ((1 : ℕ) : ℝ) = 1 := by simp
      _ ≤ c * (⌈(1 : ℝ) / c⌉₊ : ℝ) := hmul
      _ ≤ c * (G.setIsoperimetricProfile S : ℝ) := mul_le_mul_of_nonneg_left hM' hc.le
  have hprob := hbound S hS 1 le_rfl h1le
  have hzero : (G.bondMeasure 0).real {ω | 1 ≤ G.bondTouches ω S} = 0 := by
    classical
    let E_S : Set G.edgeSet :=
      {e : G.edgeSet | ∃ u ∈ S, ∃ v ∈ G.neighborSet u, v ∈ (e : Sym2 V)}
    have hEfin : E_S.Finite := by
      have hN : (⋃ u ∈ S, G.neighborSet u).Finite :=
        hS.biUnion fun u _ ↦ Set.toFinite (G.neighborSet u)
      have hinc : (⋃ v ∈ (⋃ u ∈ S, G.neighborSet u), G.incidenceSet v).Finite :=
        hN.biUnion fun v _ ↦ Set.toFinite (G.incidenceSet v)
      refine (hinc.preimage Subtype.val_injective.injOn).subset ?_
      rintro ⟨e, he⟩ ⟨u, hu, v, hv, hve⟩
      exact Set.mem_biUnion (Set.mem_biUnion hu hv) ⟨he, hve⟩
    let B : Set (G.edgeSet → Bool) := ⋃ e ∈ hEfin.toFinset, {ω | ω e = true}
    have hBmeas : MeasurableSet B :=
      Finset.measurableSet_biUnion _ fun e _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply e)
    have hsub : {ω | 1 ≤ G.bondTouches ω S} ⊆ B := by
      intro ω hω
      obtain ⟨e, he⟩ := (Set.ncard_pos (G.finite_bondTouchEdges_of_finite ω hS)).mp
        (lt_of_lt_of_le Nat.zero_lt_one hω)
      obtain ⟨hbd, u, hu, v, _, rfl, ⟨hv', hinf'⟩⟩ := he
      have hadj_uv : G.Adj u v := G.mem_edgeSet.mp hbd.1
      have hne_other : ({w : (Sᶜ : Set V) |
          ((G.bondOpenGraph ω).induce (Sᶜ : Set V)).Reachable ⟨v, hv'⟩ w} \ {⟨v, hv'⟩}).Nonempty :=
        (hinf'.sdiff (Set.finite_singleton _)).nonempty
      obtain ⟨w, ⟨p⟩, hne⟩ := hne_other
      cases p with
      | nil => exact False.elim (hne rfl)
      | @cons _ z _ hadj_vz _ =>
        obtain ⟨hadjG, hωopen⟩ := hadj_vz
        let e' : G.edgeSet := ⟨s(v, z.val), G.mem_edgeSet.mpr hadjG⟩
        refine Set.mem_iUnion₂.mpr ⟨e', (Set.Finite.mem_toFinset hEfin).mpr ?_, hωopen⟩
        exact ⟨u, hu, v, hadj_uv, Sym2.mem_mk_left v z.val⟩
    have hB0 : G.bondMeasure 0 B = 0 := by
      rw [bondMeasure_def, bernoulliHomMeasure_zero, Measure.dirac_apply' _ hBmeas,
        Set.indicator_of_notMem]
      simp [B]
    rw [measureReal_def, measure_mono_null hsub hB0, ENNReal.toReal_zero]
  linarith [show (1 - 1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]

end TouchLowerBound

/-! ### Concrete `[Nontrivial]` witness on the `ℕ × ℕ` quadrant grid -/

section NatGridWitness

/-- Nearest-neighbor quadrant grid graph on `ℕ × ℕ`. -/
def natGridGraph : SimpleGraph (ℕ × ℕ) where
  Adj p q :=
    (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
      (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp_all⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

/-- Definitional expansion of `natGridGraph`. -/
theorem natGridGraph_def :
    natGridGraph =
      { Adj := fun p q ↦
          (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
            (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))
        symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp_all⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩ } := rfl

@[simp, grind =]
theorem natGridGraph_adj (p q : ℕ × ℕ) :
    natGridGraph.Adj p q ↔
      (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
        (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) := Iff.rfl

/-- `natGridGraph` is locally finite (every vertex has at most $4$ neighbors). -/
noncomputable instance instLocallyFiniteNatGridGraph : natGridGraph.LocallyFinite := fun p ↦ by
  let box : Finset (ℕ × ℕ) :=
    {(p.1, p.2 + 1), (p.1, p.2 - 1), (p.1 + 1, p.2), (p.1 - 1, p.2)}
  have hfin : (natGridGraph.neighborSet p).Finite :=
    (Finset.finite_toSet box).subset fun q hq ↦ by
      rw [mem_neighborSet, natGridGraph_adj] at hq
      simp only [box, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases hq with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · left; exact Prod.ext h1.symm h2.symm
      · right; left; exact Prod.ext h1.symm (by omega)
      · right; right; left; exact Prod.ext h2.symm h1.symm
      · right; right; right; exact Prod.ext (by omega) h1.symm
  exact hfin.fintype

/-- `natGridGraph` is connected. -/
theorem connected_natGridGraph : natGridGraph.Connected := by
  have hleft : ∀ a b : ℕ, natGridGraph.Reachable (a, b) (0, b) := fun a b ↦ by
    induction a with
    | zero => exact Reachable.refl _
    | succ k ih =>
      exact (show natGridGraph.Adj (k + 1, b) (k, b) from Or.inr ⟨rfl, Or.inr rfl⟩).reachable.trans
        ih
  have hdown : ∀ b : ℕ, natGridGraph.Reachable (0, b) (0, 0) := fun b ↦ by
    induction b with
    | zero => exact Reachable.refl _
    | succ k ih =>
      exact (show natGridGraph.Adj (0, k + 1) (0, k) from Or.inl ⟨rfl, Or.inr rfl⟩).reachable.trans
        ih
  exact Connected.mk fun p q ↦
    ((hleft p.1 p.2).trans (hdown p.2)).trans ((hleft q.1 q.2).trans (hdown q.2)).symm

/-- On `natGridGraph`, the $m \times m$ square box has `setIsoperimetricProfile` at least $m$. -/
theorem le_setIsoperimetricProfile_natGridGraph_box (m : ℕ) :
    m ≤ natGridGraph.setIsoperimetricProfile
      ((Finset.range m ×ˢ Finset.range m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  classical
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    refine natGridGraph.le_setIsoperimetricProfile (Finset.finite_toSet _) fun W hW hSW ↦ ?_
    have hex : ∀ i : Fin (m + 1), ∃ k : ℕ, (k, i.val) ∈ W ∧ (k + 1, i.val) ∉ W := fun i ↦ by
      have h0W : (0, i.val) ∈ W := hSW (by simp [i.isLt])
      have hnot_all : ∃ n : ℕ, (n, i.val) ∉ W := by
        by_contra! hall
        exact Set.infinite_range_of_injective (fun a b h ↦ by simpa using h :
          Function.Injective fun n : ℕ ↦ (n, i.val)) (hW.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hall n)
      let n₀ := Nat.find hnot_all
      have hn₀ : (n₀, i.val) ∉ W := Nat.find_spec hnot_all
      have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hn₀ (h0 ▸ h0W)
      refine ⟨n₀ - 1, ?_, by rwa [Nat.sub_add_cancel hn₀_pos]⟩
      by_contra hnot
      exact Nat.find_min hnot_all (Nat.sub_lt hn₀_pos Nat.zero_lt_one) hnot
    choose k hk using hex
    let f : Fin (m + 1) → Sym2 (ℕ × ℕ) := fun i ↦ s((k i, i.val), (k i + 1, i.val))
    have hf_sub : Set.range f ⊆ natGridGraph.edgeBoundarySet W := by
      rintro _ ⟨i, rfl⟩
      exact (natGridGraph.mem_edgeBoundarySet_mk W _ _).mpr
        ⟨Or.inr ⟨rfl, Or.inl rfl⟩, Or.inl (hk i)⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.ext (congrArg Prod.snd h)
    calc
      m + 1 = Nat.card (Fin (m + 1)) := by simp
      _ = (Set.univ : Set (Fin (m + 1))).ncard := (Set.ncard_univ _).symm
      _ = (Set.range f).ncard := by rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj]
      _ ≤ (natGridGraph.edgeBoundarySet W).ncard :=
        Set.ncard_le_ncard hf_sub (natGridGraph.finite_edgeBoundarySet_of_finite hW)

/-- Concrete positive witness: `natGridGraph` satisfies `HasTouchLowerBound 1`. -/
theorem hasTouchLowerBound_natGridGraph_one : natGridGraph.HasTouchLowerBound 1 :=
  natGridGraph.hasTouchLowerBound_one

/-- Concrete negative witness: `natGridGraph` fails `HasTouchLowerBound 0`. -/
theorem not_hasTouchLowerBound_natGridGraph_zero : ¬ natGridGraph.HasTouchLowerBound 0 :=
  natGridGraph.not_hasTouchLowerBound_zero fun M ↦
    ⟨((Finset.range M ×ˢ Finset.range M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)), Finset.finite_toSet _,
      le_setIsoperimetricProfile_natGridGraph_box M⟩

end NatGridWitness

end SimpleGraph
