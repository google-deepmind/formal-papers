module

public import PaperLib.Statistics.Causal.NestedMarkov

/-!
# Arid Projection Reachability, Markov Blankets, and Intrinsic Closure Fixing

Reachability and fixing preservation between `G` and `G.aridProjection`, district and
Markov-blanket decompositions of `G.fixSet Sᶜ`, `G.closure D = ⋃ d ∈ D, G.vertexClosure d` for
intrinsic sets `D` of `G.aridProjection`, and downward fixing from `G.closure D` to
`G.closure D \ D` in finite ADMGs (`ProbabilityTheory.MixedGraph.IsADMG`) on `V : Type*`, under
standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.MixedGraph.IsFixableIn.mono_subset`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.exists_isFixingSeqFrom_inter`,
  `PaperLib.ProbabilityTheory.MixedGraph.isBidirectedConnected_closure_pair_iff`,
  `PaperLib.ProbabilityTheory.MixedGraph.parentSet_vertexClosure_of_mem_ne`,
  `PaperLib.ProbabilityTheory.MixedGraph.mem_vertexClosure_of_isBidirectedConnected_closure_pair`,
  `PaperLib.ProbabilityTheory.MixedGraph.mem_parentSet_and_vertexClosure_of_not_arid_bidir`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsBidirectedConnected.closure_of_aridProjection`,
  `PaperLib.ProbabilityTheory.MixedGraph.aridProjection_parentSet_eq_of_isReachableSet`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.isFixableIn_aridProjection`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.aridProjection`:
  relative fixability, reachability, and parent-set transfer between `G` and `G.aridProjection`.
- `PaperLib.ProbabilityTheory.MixedGraph.inducedDistricts_aridProjection_eq_biUnion`,
  `PaperLib.ProbabilityTheory.MixedGraph.disjoint_inducedDistricts_aridProjection_of_ne`,
  `PaperLib.ProbabilityTheory.MixedGraph.district_fixSet_compl_eq_biUnion_vertexClosure`,
  `PaperLib.ProbabilityTheory.MixedGraph.markovBlanket_fixSet_compl_aridProjection_eq`:
  induced district refinement and Markov-blanket equality on `G.fixSet Sᶜ`.
- `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.closure_eq_biUnion_vertexClosure_of_arid`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_closure_of_arid`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.not_aridProjection_bidir_of_mem_sdiff_closure`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.mem_vertexClosure_of_mem_closure_sdiff_of_bidir`,
  `PaperLib.ProbabilityTheory.MixedGraph.not_dir_adj_closure_of_sink_aridProjection`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.exists_isFixingSeqFrom_closure_sdiff`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff`:
  intrinsic closure identity and downward fixing sequences from `G.closure D` to
  `G.closure D \ D`.

## References

* T. S. Richardson, R. J. Evans, J. M. Robins, and I. Shpitser, "Nested Markov Properties for
  Acyclic Directed Mixed Graphs", *The Annals of Statistics*, vol. 51, no. 1, pp. 334–361, 2023,
  doi:10.1214/22-AOS2253.
* I. Shpitser, R. J. Evans, and T. S. Richardson, "Acyclic Linear SEMs Obey the Nested Markov
  Property", *Proceedings of the 34th Conference on Uncertainty in Artificial Intelligence*
  (UAI 2018), AUAI Press, pp. 735–745, 2018.
* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set
open _root_.ProbabilityTheory _root_.ProbabilityTheory.MixedGraph
open scoped BigOperators

namespace PaperLib.ProbabilityTheory.MixedGraph

section PrivateHelpers
variable {V : Type*}

private lemma induce_dir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).dir.Adj x y ↔ G.dir.Adj x.val y.val := by rw [dir_induce, Digraph.induce_adj]

private lemma induce_bidir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).bidir.Adj x y ↔ G.bidir.Adj x.val y.val := by rw [bidir_induce]; rfl

private lemma isBidirectedConnected_induce_mem {G : MixedGraph V} {S : Set V}
    (hS : G.IsBidirectedConnected S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce S).bidir.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [isBidirectedConnected_iff, ← bidir_induce] at hS; exact hS.2 hu hv

private lemma induce_bidir_reachable_mono {G : MixedGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂)
    {x y : C₁} (hr : (G.induce C₁).bidir.Reachable x y) :
    (G.induce C₂).bidir.Reachable ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩ :=
  SimpleGraph.Reachable.map (⟨Set.inclusion h, fun hadj ↦ by
    have h' := induce_bidir_adj.mp hadj; exact induce_bidir_adj.mpr h'⟩ :
      (G.induce C₁).bidir →g (G.induce C₂).bidir) hr

private lemma induce_dir_reflTransGen_mono {G : MixedGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂)
    {x y : C₁} (hr : ReflTransGen (G.induce C₁).dir.Adj x y) :
    ReflTransGen (G.induce C₂).dir.Adj ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩ := by
  induction hr with
  | refl => exact .refl
  | tail _ hadj ih => have h' := induce_dir_adj.mp hadj; exact ih.tail (induce_dir_adj.mpr h')

private lemma induce_dir_reflTransGen_val {G : MixedGraph V} {S : Set V} {x y : S}
    (hr : ReflTransGen (G.induce S).dir.Adj x y) : ReflTransGen G.dir.Adj x.val y.val := by
  induction hr with | refl => exact .refl | tail _ hadj ih => exact ih.tail (induce_dir_adj.mp hadj)

private lemma transGen_of_transGen_reflTransGen {r : V → V → Prop} {a b c : V}
    (h₁ : TransGen r a b) (h₂ : ReflTransGen r b c) : TransGen r a c := by
  induction h₂ with | refl => exact h₁ | tail _ hadj ih => exact ih.tail hadj

private lemma vertexClosure_subset_closure {G : MixedGraph V} {x : V} {S : Set V} (hx : x ∈ S) :
    G.vertexClosure x ⊆ G.closure S := by
  rw [vertexClosure_def]; exact G.closure_mono (Set.singleton_subset_iff.mpr hx)

/-- `G.closure {a, b}` is bidirected-connected iff `a` and `b` are bidirected-reachable inside
`G.induce (G.closure {a, b})`. -/
theorem isBidirectedConnected_closure_pair_iff {G : MixedGraph V} {a b : V} :
    G.IsBidirectedConnected (G.closure {a, b}) ↔
      (G.induce (G.closure {a, b})).bidir.Reachable
        ⟨a, G.subset_closure {a, b} (Set.mem_insert a {b})⟩
        ⟨b, G.subset_closure {a, b} (Set.mem_insert_of_mem a rfl)⟩ := by
  rw [isBidirectedConnected_iff, ← bidir_induce]
  refine ⟨fun h ↦ h.2 _ _, fun hab ↦
    ⟨⟨a, G.subset_closure {a, b} (Set.mem_insert a {b})⟩, fun u hu v hv ↦ ?_⟩⟩
  obtain ⟨c₁, hc₁, hc₁C, huc₁⟩ := (isDistAncClosed_iff.mp (G.isDistAncClosed_closure {a, b})).2.1 hu
  obtain ⟨c₂, hc₂, hc₂C, hvc₂⟩ := (isDistAncClosed_iff.mp (G.isDistAncClosed_closure {a, b})).2.1 hv
  have hc₁₂ : (G.induce (G.closure {a, b})).bidir.Reachable ⟨c₁, hc₁C⟩ ⟨c₂, hc₂C⟩ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · exact .refl _
    · exact hab
    · exact hab.symm
    · exact .refl _
  exact (huc₁.trans hc₁₂).trans hvc₂.symm

private lemma isBidirectedConnected_closure_pair_of_mem_bidir {G : MixedGraph V} {a b x y : V}
    (hx : x ∈ G.vertexClosure a) (hy : y ∈ G.vertexClosure b) (hbi : G.bidir.Adj x y) :
    G.IsBidirectedConnected (G.closure {a, b}) :=
  isBidirectedConnected_closure_pair_iff.mpr
    (((induce_bidir_reachable_mono (vertexClosure_subset_closure (Set.mem_insert a {b}))
      (isBidirectedConnected_induce_mem (G.isBidirectedConnected_vertexClosure a)
        (G.self_mem_vertexClosure a) hx)).trans (induce_bidir_adj.mpr hbi).reachable).trans
      (induce_bidir_reachable_mono (vertexClosure_subset_closure (Set.mem_insert_of_mem a rfl))
        (isBidirectedConnected_induce_mem (G.isBidirectedConnected_vertexClosure b) hy
          (G.self_mem_vertexClosure b))))

private lemma closure_pair_subset_of_isReachableSet {G : MixedGraph V} {S : Set V}
    (hS : G.IsReachableSet S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : G.aridProjection.bidir.Adj a b) : G.closure {a, b} ⊆ S :=
  closure_subset_of_isReachableSet hS (Set.pair_subset_iff.mpr ⟨ha, hb⟩)
    ((aridProjection_bidir_adj G a b).mp hab).2.1

private lemma vertexClosure_subset_of_mem_vertexClosure {G : MixedGraph V} {x y : V}
    (hx : x ∈ G.vertexClosure y) : G.vertexClosure x ⊆ G.vertexClosure y := by
  rw [vertexClosure_def] at hx; rw [vertexClosure_def, vertexClosure_def]
  exact (G.closure_mono (Set.singleton_subset_iff.mpr hx)).trans (G.closure_idem {y}).subset

/-- Every vertex `a ≠ b` lying in `G.vertexClosure b` is a parent of `G.vertexClosure b`. -/
theorem parentSet_vertexClosure_of_mem_ne {G : MixedGraph V} {a b : V}
    (ha : a ∈ G.vertexClosure b) (hne : a ≠ b) : a ∈ G.parentSet (G.vertexClosure b) := by
  rcases ReflTransGen.cases_head (reflTransGen_induce_vertexClosure ha) with heq | ⟨w, haw, _⟩
  · exact absurd (congrArg Subtype.val heq) hne
  · exact mem_parentSet_iff.mpr ⟨w.val, w.property, induce_dir_adj.mp haw⟩

private lemma reflTransGen_of_mem_vertexClosure {G : MixedGraph V} {a b : V}
    (ha : a ∈ G.vertexClosure b) : ReflTransGen G.dir.Adj a b := by
  obtain ⟨u, hu, hab⟩ := mem_ancestors_iff.mp (G.vertexClosure_subset_ancestors b ha)
  rw [Set.mem_singleton_iff] at hu; exact hu ▸ hab

private lemma district_fixSet_compl_subset {G : MixedGraph V} {R : Set V} {v : V} (hv : v ∈ R) :
    (G.fixSet Rᶜ).district v ⊆ R := by
  intro u hu; rcases (mem_district_iff.mp hu).symm with ⟨p⟩
  cases p with | nil => exact hv | @cons _ w _ hadj _ =>
    exact notMem_compl_iff.mp ((G.bidir_fixSet_adj Rᶜ u w).mp hadj).1

private lemma bidir_fixSet_compl_mem_district {G : MixedGraph V} {S : Set V} {r w v : V}
    (hw : w ∈ (G.fixSet Sᶜ).district r) (hwS : w ∈ S) (hvS : v ∈ S) (hbi : G.bidir.Adj w v) :
    v ∈ (G.fixSet Sᶜ).district r :=
  mem_district_iff.mpr ((mem_district_iff.mp hw).trans ((G.bidir_fixSet_adj Sᶜ w v).mpr
    ⟨notMem_compl_iff.mpr hwS, notMem_compl_iff.mpr hvS, hbi⟩).reachable)

private lemma bidir_reachable_fixSet_compl_iff {G : MixedGraph V} {S : Set V} {r : V} (hr : r ∈ S)
    {u : V} : (G.fixSet Sᶜ).bidir.Reachable r u ↔
      ∃ hu : u ∈ S, (G.induce S).bidir.Reachable ⟨r, hr⟩ ⟨u, hu⟩ := by
  constructor
  · rintro ⟨p⟩; induction p with | nil => exact ⟨hr, .refl _⟩ | @cons x y _ hadj _ ih =>
      have hy : y ∈ S := notMem_compl_iff.mp ((G.bidir_fixSet_adj Sᶜ x y).mp hadj).2.1
      obtain ⟨hu, hrest⟩ := ih hy
      exact ⟨hu, (induce_bidir_adj.mpr ((G.bidir_fixSet_adj Sᶜ x y).mp hadj).2.2 :
        (G.induce S).bidir.Adj ⟨x, hr⟩ ⟨y, hy⟩).reachable.trans hrest⟩
  · rintro ⟨_, ⟨p⟩⟩; suffices ∀ {a b : S}, (G.induce S).bidir.Walk a b →
        (G.fixSet Sᶜ).bidir.Reachable a.val b.val from this p
    intro a b q; induction q with | nil => exact .refl _ | @cons a b _ hadj _ ih =>
      exact ((G.bidir_fixSet_adj Sᶜ a.val b.val).mpr ⟨notMem_compl_iff.mpr a.property,
        notMem_compl_iff.mpr b.property, induce_bidir_adj.mp hadj⟩).reachable.trans ih

private lemma parentSet_fixSet_compl_eq_of_subset {G : MixedGraph V} {S T : Set V}
    (hTS : T ⊆ S) : (G.fixSet Sᶜ).parentSet T = G.parentSet T := by
  ext u; simp only [mem_parentSet_iff, dir_fixSet, Digraph.deleteInEdges_adj, Set.mem_compl_iff,
    not_not]
  exact ⟨fun ⟨v, hv, _, h⟩ ↦ ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, hTS hv, h⟩⟩

private lemma exists_adj_crossing_of_walk {W : Type*} {B : SimpleGraph W} {P Q : W → Prop}
    (hP : ∀ ⦃a b : W⦄, P a → B.Adj a b → P b) {x y : W} (p : B.Walk x y)
    (hPx : P x) (hQx : Q x) (hnQy : ¬ Q y) :
    ∃ u v : W, P u ∧ Q u ∧ P v ∧ ¬ Q v ∧ B.Adj u v := by
  induction p with | nil => exact absurd hQx hnQy | @cons a b _ hadj _ ih =>
    by_cases hQb : Q b
    · exact ih (hP hPx hadj) hQb hnQy
    · exact ⟨a, b, hPx, hQx, hP hPx hadj, hQb, hadj⟩

private lemma exists_mem_forall_not_transGen {W : Type*} [Finite W] {H : MixedGraph W}
    (hH : H.IsADMG) {T : Set W} (hT : T.Nonempty) :
    ∃ u ∈ T, ∀ w ∈ T, ¬ TransGen H.dir.Adj u w := by
  let Dt : Digraph W := ⟨TransGen H.dir.Adj⟩
  have hDt : Dt.IsAcyclic := Digraph.isAcyclic_iff.mpr fun v hvv ↦ by
    have hflat : ∀ {a b : W}, TransGen Dt.Adj a b → TransGen H.dir.Adj a b := fun h ↦ by
      induction h with | single hs => exact hs | tail _ hs ih => exact ih.trans hs
    exact hH.isAcyclic_dir.not_transGen_self v (hflat hvv)
  have _ : Nonempty T := Set.nonempty_coe_sort.mpr hT
  obtain ⟨u, hu⟩ := (hDt.induce T).exists_isSink
  exact ⟨u.val, u.property, fun w hw htr ↦ hu.not_adj ⟨w, hw⟩ (Digraph.induce_adj.mpr htr)⟩

end PrivateHelpers

section ReachabilityAndMarkovBlanket
variable {V : Type*}

/-- Relative fixability is preserved under shrinking to a smaller containing vertex set. -/
theorem IsFixableIn.mono_subset {G : MixedGraph V} {A B : Set V} {r : V}
    (hfix : G.IsFixableIn B r) (hrA : r ∈ A) (hAB : A ⊆ B) : G.IsFixableIn A r := by
  rw [isFixableIn_iff_forall_of_mem hrA]; intro u huA hbi hdir
  exact (isFixableIn_iff_forall_of_mem (hAB hrA)).mp hfix u (hAB huA)
    (induce_bidir_reachable_mono hAB hbi) (induce_dir_reflTransGen_mono hAB hdir)

private lemma isFixingSeqFrom_filter_inter {G : MixedGraph V} {C R : Set V}
    [DecidablePred (· ∈ C)] (seq : List V) {U : Set V} (hseq : G.IsFixingSeqFrom U seq R) :
    G.IsFixingSeqFrom (U ∩ C) (seq.filter (fun x ↦ decide (x ∈ C))) (R ∩ C) := by
  induction seq generalizing U with
  | nil => rcases isFixingSeqFrom_nil.mp hseq with rfl; simp
  | cons r _ ih =>
    rcases isFixingSeqFrom_cons.mp hseq with ⟨hr, hrs⟩
    by_cases hrC : r ∈ C
    · have h : (U \ {r}) ∩ C = (U ∩ C) \ {r} := by ext x; simp; tauto
      simpa [hrC, isFixingSeqFrom_cons] using
        ⟨IsFixableIn.mono_subset hr ⟨hr.mem, hrC⟩ Set.inter_subset_left, h ▸ ih hrs⟩
    · have h : (U \ {r}) ∩ C = U ∩ C := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨a, hc⟩ ↦ ⟨a.1, hc⟩, fun ⟨hu, hc⟩ ↦ ⟨⟨hu, fun e ↦ hrC (e ▸ hc)⟩, hc⟩⟩
      simpa [hrC, ← h] using ih hrs

/-- Every reachable set `R ⊆ C` is reachable from `C` via a restricted fixing sequence. -/
theorem IsReachableSet.exists_isFixingSeqFrom_inter {G : MixedGraph V} {R C : Set V}
    (hR : G.IsReachableSet R) (hRC : R ⊆ C) : ∃ seq : List V, G.IsFixingSeqFrom C seq R := by
  classical
  obtain ⟨seq, hseq⟩ := isReachableSet_iff.mp hR; rw [isFixingSeq_def] at hseq
  have h := isFixingSeqFrom_filter_inter (C := C) seq hseq
  rw [Set.univ_inter, Set.inter_eq_left.mpr hRC] at h; exact ⟨_, h⟩

/-- If `G.closure {a, b}` is bidirected-connected and `a ∈ G.parentSet (G.vertexClosure b)`, then
`a ∈ G.vertexClosure b`. -/
theorem mem_vertexClosure_of_isBidirectedConnected_closure_pair {G : MixedGraph V} {a b : V}
    (hconn : G.IsBidirectedConnected (G.closure {a, b}))
    (hpa : a ∈ G.parentSet (G.vertexClosure b)) : a ∈ G.vertexClosure b := by
  have hbC : b ∈ G.closure {a, b} := G.subset_closure {a, b} (Set.mem_insert_of_mem a rfl)
  have haC : a ∈ G.closure {a, b} := G.subset_closure {a, b} (Set.mem_insert a {b})
  obtain ⟨w, hw, haw⟩ := mem_parentSet_iff.mp hpa
  have hab_dir : ReflTransGen (G.induce (G.closure {a, b})).dir.Adj ⟨a, haC⟩ ⟨b, hbC⟩ :=
    .head (induce_dir_adj.mpr haw) (induce_dir_reflTransGen_mono
      (vertexClosure_subset_closure (Set.mem_insert_of_mem a rfl))
      (reflTransGen_induce_vertexClosure hw))
  have hclosed : G.IsDistAncClosed {b} (G.closure {a, b}) := isDistAncClosed_iff.mpr
    ⟨Set.singleton_subset_iff.mpr hbC,
      fun x hx ↦ ⟨b, rfl, hbC, isBidirectedConnected_induce_mem hconn hx hbC⟩, fun x hx ↦ by
      obtain ⟨c, hc, hcC, hxc⟩ := (isDistAncClosed_iff.mp (G.isDistAncClosed_closure {a, b})).2.2 hx
      rcases Set.mem_insert_iff.mp hc with rfl | hcb
      · exact ⟨b, rfl, hbC, hxc.trans hab_dir⟩
      · obtain rfl := Set.mem_singleton_iff.mp hcb; exact ⟨c, rfl, hcC, hxc⟩⟩
  rw [vertexClosure_def]; exact subset_closure_of_isDistAncClosed hclosed haC

private lemma isBidirectedConnected_closure_pair_of_aridProjection_bidir {G : MixedGraph V}
    {a b c : V} (hbc : b ∈ G.vertexClosure c) (hab : G.aridProjection.bidir.Adj a b) :
    G.IsBidirectedConnected (G.closure {a, c}) := by
  have hvc_sub : G.vertexClosure c ⊆ G.closure {a, c} :=
    vertexClosure_subset_closure (Set.mem_insert_of_mem a rfl)
  have hab_sub : ({a, b} : Set V) ⊆ G.closure {a, c} :=
    Set.pair_subset_iff.mpr ⟨G.subset_closure {a, c} (Set.mem_insert a {c}), hvc_sub hbc⟩
  exact isBidirectedConnected_closure_pair_iff.mpr
    ((induce_bidir_reachable_mono ((G.closure_mono hab_sub).trans (G.closure_idem {a, c}).subset)
      (isBidirectedConnected_closure_pair_iff.mp
        ((aridProjection_bidir_adj G a b).mp hab).2.1)).trans
      (induce_bidir_reachable_mono hvc_sub (isBidirectedConnected_induce_mem
        (G.isBidirectedConnected_vertexClosure c) hbc (G.self_mem_vertexClosure c))))

/-- When `G.closure {a, b}` is bidirected-connected, `¬ G.aridProjection.bidir.Adj a b`, `a ≠ b`,
and `b ∉ G.vertexClosure a`, we have `a ∈ G.parentSet (G.vertexClosure b)` and
`a ∈ G.vertexClosure b`. -/
theorem mem_parentSet_and_vertexClosure_of_not_arid_bidir {G : MixedGraph V}
    {a b : V} (hne : a ≠ b) (hconn : G.IsBidirectedConnected (G.closure {a, b}))
    (hnbi : ¬ G.aridProjection.bidir.Adj a b) (hnb : b ∉ G.vertexClosure a) :
    a ∈ G.parentSet (G.vertexClosure b) ∧ a ∈ G.vertexClosure b := by
  have hnpa : b ∉ G.parentSet (G.vertexClosure a) := fun hpa ↦
    hnb (mem_vertexClosure_of_isBidirectedConnected_closure_pair (Set.pair_comm a b ▸ hconn) hpa)
  have hpa : a ∈ G.parentSet (G.vertexClosure b) := by
    by_contra h; exact hnbi ((aridProjection_bidir_adj G a b).mpr ⟨hne, hconn, h, hnpa⟩)
  exact ⟨hpa, mem_vertexClosure_of_isBidirectedConnected_closure_pair hconn hpa⟩

/-- Bidirected connectivity of `D` in `G.aridProjection` lifts to `G.closure D` in `G`. -/
theorem IsBidirectedConnected.closure_of_aridProjection {G : MixedGraph V} {D : Set V}
    (hD : G.aridProjection.IsBidirectedConnected D) : G.IsBidirectedConnected (G.closure D) := by
  rw [isBidirectedConnected_iff, ← bidir_induce]
  refine ⟨hD.nonempty.mono (G.subset_closure D), fun x hx y hy ↦ ?_⟩
  obtain ⟨d₁, hd₁D, _, hxd₁⟩ := (isDistAncClosed_iff.mp (G.isDistAncClosed_closure D)).2.1 hx
  obtain ⟨d₂, hd₂D, _, hyd₂⟩ := (isDistAncClosed_iff.mp (G.isDistAncClosed_closure D)).2.1 hy
  have hwalk : ∀ {u v : D}, (G.aridProjection.induce D).bidir.Walk u v →
      (G.induce (G.closure D)).bidir.Reachable
        ⟨u.val, G.subset_closure D u.property⟩ ⟨v.val, G.subset_closure D v.property⟩ := by
    intro u v q; induction q with | nil => exact .refl _ | @cons a b _ hadj _ ih =>
      exact (induce_bidir_reachable_mono (G.closure_mono
          (Set.pair_subset_iff.mpr ⟨a.property, b.property⟩))
        (isBidirectedConnected_closure_pair_iff.mp
          ((aridProjection_bidir_adj G a.val b.val).mp (induce_bidir_adj.mp hadj)).2.1)).trans ih
  exact (hxd₁.trans (hwalk (isBidirectedConnected_induce_mem hD hd₁D hd₂D).some)).trans hyd₂.symm

/-- On reachable sets `R` of `G`, `G.aridProjection.parentSet R = G.parentSet R`. -/
theorem aridProjection_parentSet_eq_of_isReachableSet {G : MixedGraph V} {R : Set V}
    (hR : G.IsReachableSet R) : G.aridProjection.parentSet R = G.parentSet R := by
  refine Subset.antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · obtain ⟨b, hbR, hab⟩ := mem_parentSet_iff.mp ha
    obtain ⟨w, hw, haw⟩ := mem_parentSet_iff.mp ((aridProjection_dir_adj G a b).mp hab)
    exact mem_parentSet_iff.mpr ⟨w, vertexClosure_subset_of_isReachableSet hR hbR hw, haw⟩
  · obtain ⟨b, hbR, hab⟩ := mem_parentSet_iff.mp ha
    exact mem_parentSet_iff.mpr ⟨b, hbR, G.le_dir_aridProjection hab⟩

/-- Relative fixability in a `G`-reachable set `S` is preserved in `G.aridProjection`. -/
theorem IsReachableSet.isFixableIn_aridProjection {G : MixedGraph V} {S : Set V}
    (hS : G.IsReachableSet S) {r : V} (hfix : G.IsFixableIn S r) :
    G.aridProjection.IsFixableIn S r := by
  have hr : r ∈ S := hfix.mem; rw [isFixableIn_iff_forall_of_mem hr]; intro u hu hbi hdir
  have hbi_G : (G.induce S).bidir.Reachable ⟨r, hr⟩ ⟨u, hu⟩ := by
    suffices ∀ {x y : S}, (G.aridProjection.induce S).bidir.Walk x y →
        (G.induce S).bidir.Reachable x y from this hbi.some
    intro x y q; induction q with | nil => exact .refl _ | @cons a b _ hadj _ ih =>
      have hadj' := induce_bidir_adj.mp hadj
      exact (induce_bidir_reachable_mono
          (closure_pair_subset_of_isReachableSet hS a.property b.property hadj')
        (isBidirectedConnected_closure_pair_iff.mp
          ((aridProjection_bidir_adj G a.val b.val).mp hadj').2.1)).trans ih
  have hdir_G : ReflTransGen (G.induce S).dir.Adj ⟨r, hr⟩ ⟨u, hu⟩ := by
    suffices ∀ {x y : S}, ReflTransGen (G.aridProjection.induce S).dir.Adj x y →
        ReflTransGen (G.induce S).dir.Adj x y from this hdir
    intro x y h; induction h with | refl => exact .refl | @tail a b _ hadj ih =>
      obtain ⟨w, hw, haw⟩ := mem_parentSet_iff.mp
        ((aridProjection_dir_adj G a.val b.val).mp (induce_dir_adj.mp hadj))
      exact ih.trans (.head (induce_dir_adj.mpr haw) (induce_dir_reflTransGen_mono
        (vertexClosure_subset_of_isReachableSet hS b.property)
            (reflTransGen_induce_vertexClosure hw)))
  exact (isFixableIn_iff_forall_of_mem hr).mp hfix u hu hbi_G hdir_G

private lemma isFixingSeqFrom_aridProjection {G : MixedGraph V} {R : Set V} :
    ∀ {seq : List V} {S : Set V}, G.IsReachableSet S → G.IsFixingSeqFrom S seq R →
      G.aridProjection.IsFixingSeqFrom S seq R
  | [], _, _, h => by rw [isFixingSeqFrom_nil] at h ⊢; exact h
  | _ :: _, _, hS, h => by
    rcases isFixingSeqFrom_cons.mp h with ⟨hr, hrs⟩
    exact isFixingSeqFrom_cons.mpr
      ⟨IsReachableSet.isFixableIn_aridProjection hS hr,
        isFixingSeqFrom_aridProjection (hS.sdiff_singleton hr) hrs⟩

/-- Every reachable set of `G` is also reachable in `G.aridProjection`. -/
theorem IsReachableSet.aridProjection {G : MixedGraph V} {R : Set V}
    (hR : G.IsReachableSet R) : G.aridProjection.IsReachableSet R := by
  obtain ⟨seq, hseq⟩ := isReachableSet_iff.mp hR; rw [isFixingSeq_def] at hseq
  rw [isReachableSet_iff]; refine ⟨seq, ?_⟩
  rw [isFixingSeq_def]; exact isFixingSeqFrom_aridProjection G.isReachableSet_univ hseq

private lemma district_aridProjection_fixSet_compl_eq {G : MixedGraph V} {R : Set V}
    (hR : G.IsReachableSet R) {v : V} (hv : v ∈ R) :
    (G.aridProjection.fixSet Rᶜ).district v =
      (G.aridProjection.fixSet ((G.fixSet Rᶜ).district v)ᶜ).district v := by
  let D := (G.fixSet Rᶜ).district v; have hDR : D ⊆ R := district_fixSet_compl_subset hv
  refine Subset.antisymm (fun u hu ↦ mem_district_iff.mpr ?_)
    ((G.aridProjection.fixSet Dᶜ).district_mono_graph (G₂ := G.aridProjection.fixSet Rᶜ)
      (fun a b hadj ↦ by
        have h := (G.aridProjection.bidir_fixSet_adj Dᶜ a b).mp hadj
        exact (G.aridProjection.bidir_fixSet_adj Rᶜ a b).mpr
          ⟨fun hc ↦ h.1 (fun d ↦ hc (hDR d)), fun hc ↦ h.2.1 (fun d ↦ hc (hDR d)), h.2.2⟩) v)
  suffices ∀ {a b : V}, (G.aridProjection.fixSet Rᶜ).bidir.Walk a b →
      a ∈ D → (G.aridProjection.fixSet Dᶜ).bidir.Reachable a b from
    this (mem_district_iff.mp hu).some ((G.fixSet Rᶜ).self_mem_district v)
  intro a b q haD; induction q with | nil => exact .refl _ | @cons x y _ hadj _ ih =>
    have h := (G.aridProjection.bidir_fixSet_adj Rᶜ x y).mp hadj
    have hxR := notMem_compl_iff.mp h.1; have hyR := notMem_compl_iff.mp h.2.1
    have hyD : y ∈ D := mem_district_iff.mpr ((mem_district_iff.mp haD).trans
      ((bidir_reachable_fixSet_compl_iff hxR).mpr ⟨hyR, induce_bidir_reachable_mono
        (closure_pair_subset_of_isReachableSet hR hxR hyR h.2.2)
        (isBidirectedConnected_closure_pair_iff.mp
          ((aridProjection_bidir_adj G x y).mp h.2.2).2.1)⟩))
    exact ((G.aridProjection.bidir_fixSet_adj Dᶜ x y).mpr
      ⟨notMem_compl_iff.mpr haD, notMem_compl_iff.mpr hyD, h.2.2⟩).reachable.trans (ih hyD)

/-- Induced districts of `R` in `G.aridProjection` refine those in `G`. -/
theorem inducedDistricts_aridProjection_eq_biUnion [Fintype V] {G : MixedGraph V}
    {R : Set V} (hR : G.IsReachableSet R) :
    G.aridProjection.inducedDistricts R =
      (G.inducedDistricts R).biUnion G.aridProjection.inducedDistricts := by
  classical
  ext E; simp only [mem_inducedDistricts_iff, Finset.mem_biUnion]; constructor
  · rintro ⟨v, hvR, rfl⟩
    exact ⟨(G.fixSet Rᶜ).district v, ⟨v, hvR, rfl⟩, v, (G.fixSet Rᶜ).self_mem_district v,
      (district_aridProjection_fixSet_compl_eq hR hvR).symm⟩
  · rintro ⟨D, ⟨v, hvR, rfl⟩, w, hwD, rfl⟩
    have hwR : w ∈ R := district_fixSet_compl_subset hvR hwD
    refine ⟨w, hwR, ?_⟩
    rw [district_aridProjection_fixSet_compl_eq hR hwR, (G.fixSet Rᶜ).district_eq_of_mem hwD]

/-- Distinct induced districts `D₁ ≠ D₂` of `R` in `G` induce disjoint families in
`G.aridProjection`. -/
theorem disjoint_inducedDistricts_aridProjection_of_ne [Fintype V] {G : MixedGraph V}
    {R D₁ D₂ : Set V} (h₁ : D₁ ∈ G.inducedDistricts R)
    (h₂ : D₂ ∈ G.inducedDistricts R) (hne : D₁ ≠ D₂) :
    Disjoint (G.aridProjection.inducedDistricts D₁) (G.aridProjection.inducedDistricts D₂) := by
  classical
  have hdisj : Disjoint D₁ D₂ := G.disjoint_of_mem_inducedDistricts h₁ h₂ hne
  rw [Finset.disjoint_left]; intro E hE₁ hE₂
  obtain ⟨⟨x, hxE⟩, hED₁⟩ := subset_of_mem_inducedDistricts hE₁
  exact Set.disjoint_left.mp hdisj (hED₁ hxE) ((subset_of_mem_inducedDistricts hE₂).2 hxE)

private lemma mem_parentSet_vertexClosure_of_walk_aridProjection_fixSet_compl
    {G : MixedGraph V} {S : Set V} {s : V} :
    ∀ {a b : V}, (G.aridProjection.fixSet Sᶜ).bidir.Walk a b →
      (∀ w, (G.aridProjection.fixSet Sᶜ).bidir.Reachable a w →
        ¬ G.aridProjection.bidir.Adj w s ∧ s ∉ G.vertexClosure w) →
      b ∈ G.parentSet (G.vertexClosure s) → G.IsBidirectedConnected (G.closure {b, s}) →
      a ∈ G.parentSet (G.vertexClosure s) ∧ G.IsBidirectedConnected (G.closure {a, s})
  | _, _, .nil, _, hb_pa, hb_conn => ⟨hb_pa, hb_conn⟩
  | a, _, @SimpleGraph.Walk.cons _ _ _ y _ hadj q, hno, hb_pa, hb_conn => by
    obtain ⟨hy_pa, hy_conn⟩ := mem_parentSet_vertexClosure_of_walk_aridProjection_fixSet_compl q
      (fun w hyw ↦ hno w (hadj.reachable.trans hyw)) hb_pa hb_conn
    have ha_conn := isBidirectedConnected_closure_pair_of_aridProjection_bidir
      (mem_vertexClosure_of_isBidirectedConnected_closure_pair hy_conn hy_pa)
      ((G.aridProjection.bidir_fixSet_adj Sᶜ a y).mp hadj).2.2
    obtain ⟨hna_bi, hns_a⟩ := hno a (.refl _)
    exact ⟨(mem_parentSet_and_vertexClosure_of_not_arid_bidir
      (fun (h : a = s) ↦ hns_a (h ▸ G.self_mem_vertexClosure a)) ha_conn hna_bi hns_a).1, ha_conn⟩

private lemma mem_parentSet_vertexClosure_root_of_crossing {G : MixedGraph V} {S : Set V}
    {r u v x y : V} (huD : u ∈ (G.aridProjection.fixSet Sᶜ).district r)
    (hx : x ∈ G.vertexClosure u) (hy : y ∈ G.vertexClosure v) (hbi : G.bidir.Adj x y)
    (hno : ∀ w ∈ (G.aridProjection.fixSet Sᶜ).district r,
      ¬ G.aridProjection.bidir.Adj w v ∧ v ∉ G.vertexClosure w) :
    r ∈ G.parentSet (G.vertexClosure v) ∧ G.IsBidirectedConnected (G.closure {r, v}) := by
  have huv := isBidirectedConnected_closure_pair_of_mem_bidir hx hy hbi
  exact mem_parentSet_vertexClosure_of_walk_aridProjection_fixSet_compl
    (mem_district_iff.mp huD).some (fun w hrw ↦ hno w (mem_district_iff.mpr hrw))
    (mem_parentSet_and_vertexClosure_of_not_arid_bidir
      (fun (h : u = v) ↦ (hno u huD).2 (h ▸ G.self_mem_vertexClosure u)) huv
      (hno u huD).1 (hno u huD).2).1 huv

/-- For `S` reachable in `G` and `r` fixable in `S`, `(G.fixSet Sᶜ).district r` is the union of
`G.vertexClosure d` over `d ∈ (G.aridProjection.fixSet Sᶜ).district r`. -/
theorem district_fixSet_compl_eq_biUnion_vertexClosure {G : MixedGraph V}
    {S : Set V} (hS : G.IsReachableSet S) {r : V} (hfix : G.IsFixableIn S r) :
    (G.fixSet Sᶜ).district r =
      ⋃ d ∈ (G.aridProjection.fixSet Sᶜ).district r, G.vertexClosure d := by
  let D := (G.fixSet Sᶜ).district r; let D' := (G.aridProjection.fixSet Sᶜ).district r
  let W := ⋃ d ∈ D', G.vertexClosure d
  have hDS : D ⊆ S := district_fixSet_compl_subset hfix.mem
  have hD'S : D' ⊆ S := district_fixSet_compl_subset hfix.mem
  have hD'D : D' ⊆ D := fun d hd ↦ district_fixSet_compl_subset ((G.fixSet Sᶜ).self_mem_district r)
    (by dsimp only [D'] at hd; rwa [district_aridProjection_fixSet_compl_eq hS hfix.mem] at hd)
  refine Subset.antisymm (fun v hvD ↦ by_contra fun hvnW ↦ ?_) fun x hxW ↦ by
    obtain ⟨d, hdD', hxd⟩ := Set.mem_iUnion₂.mp hxW
    have hdS := hD'S hdD'; have hclS := vertexClosure_subset_of_isReachableSet hS hdS
    exact mem_district_iff.mpr ((mem_district_iff.mp (hD'D hdD')).trans
      ((bidir_reachable_fixSet_compl_iff hdS).mpr ⟨hclS hxd, induce_bidir_reachable_mono hclS
        (isBidirectedConnected_induce_mem (G.isBidirectedConnected_vertexClosure d)
          (G.self_mem_vertexClosure d) hxd)⟩))
  have hrW : r ∈ W := Set.mem_iUnion₂.mpr
    ⟨r, (G.aridProjection.fixSet Sᶜ).self_mem_district r, G.self_mem_vertexClosure r⟩
  obtain ⟨u, v', _, huW, hv'D, hv'nW, huv'⟩ := exists_adj_crossing_of_walk
    (P := (· ∈ D)) (Q := (· ∈ W)) (fun _ _ ha hadj ↦ mem_district_iff.mpr
      ((mem_district_iff.mp ha).trans hadj.reachable))
    (mem_district_iff.mp hvD).some ((G.fixSet Sᶜ).self_mem_district r) hrW hvnW
  obtain ⟨d, hdD', hud⟩ := Set.mem_iUnion₂.mp huW; have hv'S := hDS hv'D
  have hroot := mem_parentSet_vertexClosure_root_of_crossing hdD' hud
    (G.self_mem_vertexClosure v') ((G.bidir_fixSet_adj Sᶜ u v').mp huv').2.2 fun w hwD' ↦
    ⟨fun hbi ↦ hv'nW (Set.mem_iUnion₂.mpr
      ⟨v', bidir_fixSet_compl_mem_district hwD' (hD'S hwD') hv'S hbi, G.self_mem_vertexClosure v'⟩),
      fun hv'w ↦ hv'nW (Set.mem_iUnion₂.mpr ⟨w, hwD', hv'w⟩)⟩
  obtain ⟨z, hzv', hrz⟩ := mem_parentSet_iff.mp hroot.1
  exact hv'nW (((isFixableIn_iff_forall_of_mem hfix.mem).mp hfix v' hv'S
    ((bidir_reachable_fixSet_compl_iff hfix.mem).mp (mem_district_iff.mp hv'D)).2
    (.head (induce_dir_adj.mpr hrz) (induce_dir_reflTransGen_mono
      (vertexClosure_subset_of_isReachableSet hS hv'S) (reflTransGen_induce_vertexClosure hzv')))) ▸
    hrW)

/-- For `S` reachable in `G` and `r` fixable in `S`, the Markov blanket of `r` in `G.fixSet Sᶜ`
equals that in `G.aridProjection.fixSet Sᶜ`. -/
theorem markovBlanket_fixSet_compl_aridProjection_eq {G : MixedGraph V}
    {S : Set V} (hS : G.IsReachableSet S) {r : V} (hfix : G.IsFixableIn S r) :
    (G.fixSet Sᶜ).markovBlanket r = (G.aridProjection.fixSet Sᶜ).markovBlanket r := by
  let D := (G.fixSet Sᶜ).district r; let D' := (G.aridProjection.fixSet Sᶜ).district r
  have hDeq : D = ⋃ d ∈ D', G.vertexClosure d :=
    district_fixSet_compl_eq_biUnion_vertexClosure hS hfix
  have hpa_G := parentSet_fixSet_compl_eq_of_subset (G := G) (S := S) (T := D)
    (district_fixSet_compl_subset (G := G) hfix.mem)
  have hpa_G' := parentSet_fixSet_compl_eq_of_subset (G := G.aridProjection) (S := S) (T := D')
    (district_fixSet_compl_subset (G := G.aridProjection) hfix.mem)
  ext u; simp only [mem_markovBlanket_iff]
  change (u ∈ D ∨ u ∈ (G.fixSet Sᶜ).parentSet D) ∧ u ≠ r ↔
    (u ∈ D' ∨ u ∈ (G.aridProjection.fixSet Sᶜ).parentSet D') ∧ u ≠ r
  rw [hpa_G, hpa_G']; refine and_congr_left fun _ ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rcases hu with huD | hupa
    · rw [hDeq] at huD; obtain ⟨d, hdD', hud⟩ := Set.mem_iUnion₂.mp huD
      by_cases heq : u = d
      · exact .inl (heq ▸ hdD')
      · exact .inr (mem_parentSet_iff.mpr
          ⟨d, hdD', (aridProjection_dir_adj G u d).mpr (parentSet_vertexClosure_of_mem_ne hud heq)⟩)
    · obtain ⟨x, hxD, hux⟩ := mem_parentSet_iff.mp hupa
      rw [hDeq] at hxD; obtain ⟨d, hdD', hxd⟩ := Set.mem_iUnion₂.mp hxD
      exact .inr (mem_parentSet_iff.mpr
        ⟨d, hdD', (aridProjection_dir_adj G u d).mpr (mem_parentSet_iff.mpr ⟨x, hxd, hux⟩)⟩)
  · rcases hu with huD' | hupa'
    · exact .inl (hDeq ▸ Set.mem_iUnion₂.mpr ⟨u, huD', G.self_mem_vertexClosure u⟩)
    · obtain ⟨d, hdD', hud⟩ := mem_parentSet_iff.mp hupa'
      obtain ⟨w, hwd, huw⟩ := mem_parentSet_iff.mp ((aridProjection_dir_adj G u d).mp hud)
      exact .inr (mem_parentSet_iff.mpr ⟨w, hDeq ▸ Set.mem_iUnion₂.mpr ⟨d, hdD', hwd⟩, huw⟩)

end ReachabilityAndMarkovBlanket

section IntrinsicClosureDownwardFixing
variable {V : Type*}

private lemma exists_step_of_isFixingSeqFrom_not_pred {G : MixedGraph V} {P : Set V → Prop}
    {S R : Set V} {seq : List V} (hseq : G.IsFixingSeqFrom S seq R) (hPS : P S) (hnPR : ¬ P R) :
    ∃ (T : Set V) (r : V), G.IsFixableIn T r ∧ R ⊆ T \ {r} ∧ T ⊆ S ∧ P T ∧ ¬ P (T \ {r}) := by
  induction seq generalizing S with
  | nil => exact absurd (isFixingSeqFrom_nil.mp hseq ▸ hPS) hnPR
  | cons r _ ih =>
    rcases isFixingSeqFrom_cons.mp hseq with ⟨hr, hrs⟩
    by_cases hPS' : P (S \ {r})
    · obtain ⟨T, r', h⟩ := ih hrs hPS'
      exact ⟨T, r', h.1, h.2.1, h.2.2.1.trans Set.sdiff_subset, h.2.2.2⟩
    · exact ⟨S, r, hr, hrs.eq_sdiff ▸ Set.sdiff_subset, Subset.rfl, hPS, hPS'⟩

private lemma exists_isFixableIn_of_isFixingSeqFrom_sdiff {G : MixedGraph V} {C R : Set V}
    {seq : List V} (hseq : G.IsFixingSeqFrom C seq R) {x : V} (hx : x ∈ C \ R) :
    ∃ S : Set V, R ⊆ S ∧ S ⊆ C ∧ G.IsFixableIn S x := by
  induction seq generalizing C with
  | nil => exact absurd (isFixingSeqFrom_nil.mp hseq ▸ hx.1) hx.2
  | cons r _ ih =>
    rcases isFixingSeqFrom_cons.mp hseq with ⟨hr, hrs⟩
    by_cases hxr : x = r
    · subst hxr; exact ⟨C, (hrs.eq_sdiff ▸ Set.sdiff_subset).trans Set.sdiff_subset, Subset.rfl, hr⟩
    · obtain ⟨S, hRS, hSC, hfix⟩ := ih hrs ⟨⟨hx.1, hxr⟩, hx.2⟩
      exact ⟨S, hRS, hSC.trans Set.sdiff_subset, hfix⟩

private lemma mem_vertexClosure_of_aridProjection_bidir {G : MixedGraph V} {u a b : V}
    (ha : a ∈ G.vertexClosure u) (hab : G.aridProjection.bidir.Adj a b)
    (hnb : ¬ G.aridProjection.bidir.Adj u b) (hne : u ≠ b) : b ∈ G.vertexClosure u := by
  have hub : G.IsBidirectedConnected (G.closure {u, b}) :=
    Set.pair_comm b u ▸ isBidirectedConnected_closure_pair_of_aridProjection_bidir ha hab.symm
  by_cases hbu : b ∈ G.parentSet (G.vertexClosure u)
  · exact mem_vertexClosure_of_isBidirectedConnected_closure_pair (Set.pair_comm u b ▸ hub) hbu
  · have hnpa : u ∉ G.parentSet (G.vertexClosure b) := fun hub_pa ↦
      ((aridProjection_bidir_adj G a b).mp hab).2.2.1 (parentSet_vertexClosure_of_mem_ne
        (vertexClosure_subset_of_mem_vertexClosure
          (mem_vertexClosure_of_isBidirectedConnected_closure_pair hub hub_pa) ha) hab.ne)
    exact False.elim (hnb ((aridProjection_bidir_adj G u b).mpr ⟨hne, hub, hnpa, hbu⟩))

private lemma mem_vertexClosure_of_walk_aridProjection_bidir {G : MixedGraph V} {D : Set V}
    (hD : G.aridProjection.IsBidirectedConnected D) {u a b : V} (haD : a ∈ D) (hbD : b ∈ D)
    (hau : a ∈ G.vertexClosure u) (hno : ∀ d ∈ D, ¬ G.aridProjection.bidir.Adj u d ∧ u ≠ d) :
    b ∈ G.vertexClosure u := by
  obtain ⟨p⟩ := isBidirectedConnected_induce_mem hD haD hbD
  suffices ∀ {x y : D}, (G.aridProjection.induce D).bidir.Walk x y →
      x.val ∈ G.vertexClosure u → y.val ∈ G.vertexClosure u from this p hau
  intro x y q hx; induction q with | nil => exact hx | @cons _ z _ hadj _ ih =>
    exact ih (mem_vertexClosure_of_aridProjection_bidir hx (induce_bidir_adj.mp hadj)
      (hno z.val z.property).1 (hno z.val z.property).2)

/-- In a finite ADMG `G`, for every intrinsic set `D` of `G.aridProjection`, `G.closure D`
equals `⋃ d ∈ D, G.vertexClosure d`. -/
theorem IsADMG.closure_eq_biUnion_vertexClosure_of_arid [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {D : Set V}
    (hD : G.aridProjection.IsIntrinsicSet D) : G.closure D = ⋃ d ∈ D, G.vertexClosure d := by
  refine Subset.antisymm ?_ (Set.iUnion₂_subset fun _ hd ↦ vertexClosure_subset_closure hd)
  let C := G.closure D; let W : Set V → Set V := fun T ↦ ⋃ t ∈ T, G.vertexClosure t
  by_contra hnPD
  obtain ⟨seq, hseq⟩ :=
    IsReachableSet.exists_isFixingSeqFrom_inter hD.isReachableSet (G.subset_closure D)
  obtain ⟨S, r, hfix, hDS', hSC, hPS, hnPS'⟩ := exists_step_of_isFixingSeqFrom_not_pred
    (P := fun T ↦ C ⊆ W T) hseq
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, G.self_mem_vertexClosure x⟩) hnPD
  have hDS : D ⊆ S := hDS'.trans Set.sdiff_subset
  have hrnD : r ∉ D := fun hrD ↦ (hDS' hrD).2 rfl
  have hrS := hfix.mem
  have hnr : ∀ s ∈ S \ {r}, r ∉ G.vertexClosure s := fun s hs hrs ↦ hnPS' fun x hxC ↦ by
    obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp (hPS hxC)
    by_cases hur : u = r
    · exact Set.mem_iUnion₂.mpr ⟨s, hs, vertexClosure_subset_of_mem_vertexClosure hrs (hur ▸ hxu)⟩
    · exact Set.mem_iUnion₂.mpr ⟨u, ⟨huS, hur⟩, hxu⟩
  have hanc_S : ∀ (u : V) (hu : u ∈ S), ∃ (d : V) (hd : d ∈ D),
      ReflTransGen (G.aridProjection.induce S).dir.Adj ⟨u, hu⟩ ⟨d, hDS hd⟩ := by
    by_contra hnot; push Not at hnot; obtain ⟨u, huS, hu_no⟩ := hnot
    let T : Set V := {u : V | ∃ hu : u ∈ S, ∀ (d : V) (hd : d ∈ D),
      ¬ ReflTransGen (G.aridProjection.induce S).dir.Adj ⟨u, hu⟩ ⟨d, hDS hd⟩}
    obtain ⟨m, ⟨hmS, hm_no⟩, hm_max⟩ := exists_mem_forall_not_transGen hG (T := T) ⟨u, huS, hu_no⟩
    obtain ⟨d', hd'D, _, hmd'⟩ :=
      (isDistAncClosed_iff.mp (G.isDistAncClosed_closure D)).2.2 (hSC hmS)
    rcases ReflTransGen.cases_head hmd' with heq | ⟨x, hmx, _⟩
    · obtain rfl := Subtype.ext_iff.mp heq; exact hm_no m hd'D .refl
    · obtain ⟨s, hsS, hxs⟩ := Set.mem_iUnion₂.mp (hPS x.property)
      have hms : G.aridProjection.dir.Adj m s :=
        (aridProjection_dir_adj G m s).mpr
            (mem_parentSet_iff.mpr ⟨x.val, hxs, induce_dir_adj.mp hmx⟩)
      by_cases hs_ex : ∃ (d : V) (hd : d ∈ D),
          ReflTransGen (G.aridProjection.induce S).dir.Adj ⟨s, hsS⟩ ⟨d, hDS hd⟩
      · obtain ⟨d, hdD, hsd⟩ := hs_ex; exact hm_no d hdD (.head (induce_dir_adj.mpr hms) hsd)
      · exact hm_max s ⟨hsS, by push Not at hs_ex; exact hs_ex⟩
          (transGen_of_mem_parentSet_vertexClosure ((aridProjection_dir_adj G m s).mp hms))
  let D₀ := (G.aridProjection.fixSet Sᶜ).district r
  have hD₀S : D₀ ⊆ S := district_fixSet_compl_subset hrS
  have hdisj_D₀ : Disjoint D₀ D := Set.disjoint_left.mpr fun d₀ hd₀D₀ hd₀D ↦ by
    obtain ⟨d', hd'D, hrd'⟩ := hanc_S r hrS
    exact hrnD ((isFixableIn_iff_forall_of_mem hrS).mp hfix d' (hDS hd'D)
      (((bidir_reachable_fixSet_compl_iff hrS).mp (mem_district_iff.mp hd₀D₀)).2.trans
        (induce_bidir_reachable_mono hDS
          (isBidirectedConnected_induce_mem hD.isBidirectedConnected hd₀D hd'D))) hrd' ▸ hd'D)
  let U₀ := W D₀
  have hdisj_U₀ : Disjoint U₀ D := Set.disjoint_left.mpr fun d hdU₀ hdD ↦ by
    obtain ⟨u, huD₀, hdu⟩ := Set.mem_iUnion₂.mp hdU₀; obtain ⟨d', hd'D, hrd'⟩ := hanc_S r hrS
    have hd'_u : d' ∈ G.vertexClosure u :=
      mem_vertexClosure_of_walk_aridProjection_bidir hD.isBidirectedConnected hdD hd'D hdu
        fun y hy ↦ ⟨fun hbi ↦ Set.disjoint_left.mp hdisj_D₀
          (bidir_fixSet_compl_mem_district huD₀ (hD₀S huD₀) (hDS hy) hbi) hy,
          fun h ↦ Set.disjoint_left.mp hdisj_D₀ huD₀ (h ▸ hy)⟩
    obtain ⟨c, hrc, hcd'⟩ := (ReflTransGen.cases_tail hrd').resolve_left
      (fun h ↦ hrnD (by have h' : d' = r := Subtype.ext_iff.mp h; rw [← h']; exact hd'D))
    obtain ⟨w, hwd', hcw⟩ :=
      mem_parentSet_iff.mp ((aridProjection_dir_adj G c.val d').mp (induce_dir_adj.mp hcd'))
    have hcu : G.aridProjection.dir.Adj c.val u := (aridProjection_dir_adj G c.val u).mpr
      (mem_parentSet_iff.mpr ⟨w, vertexClosure_subset_of_mem_vertexClosure hd'_u hwd', hcw⟩)
    have hur : u = r := (isFixableIn_iff_forall_of_mem hrS).mp hfix u (hD₀S huD₀)
      ((bidir_reachable_fixSet_compl_iff hrS).mp (mem_district_iff.mp huD₀)).2
      (hrc.tail (induce_dir_adj.mpr hcu))
    exact hG.isAcyclic_dir.not_transGen_self r (transGen_of_transGen_reflTransGen
      ((transGen_aridProjection_dir_iff G).mp (TransGen.tail' (induce_dir_reflTransGen_val hrc)
        (induce_dir_adj.mp hcd'))) (reflTransGen_of_mem_vertexClosure (hur ▸ hd'_u)))
  have hrD₀ : r ∈ D₀ := (G.aridProjection.fixSet Sᶜ).self_mem_district r
  obtain ⟨d₀, hd₀D⟩ := hD.nonempty
  obtain ⟨x, y, _, hxU₀, _, hynU₀, hxy_C⟩ := exists_adj_crossing_of_walk
    (P := fun _ : C ↦ True) (Q := fun z : C ↦ z.val ∈ U₀) (fun _ _ _ _ ↦ trivial)
    (isBidirectedConnected_induce_mem (IsBidirectedConnected.closure_of_aridProjection
      hD.isBidirectedConnected) (hSC hrS) (G.subset_closure D hd₀D)).some
    trivial (Set.mem_iUnion₂.mpr ⟨r, hrD₀, G.self_mem_vertexClosure r⟩)
    (fun hd₀U₀ ↦ Set.disjoint_left.mp hdisj_U₀ hd₀U₀ hd₀D)
  obtain ⟨u, huD₀, hxu⟩ := Set.mem_iUnion₂.mp hxU₀
  obtain ⟨s, hsS, hys⟩ := Set.mem_iUnion₂.mp (hPS y.property)
  have hsnD₀ : s ∉ D₀ := fun hsD₀ ↦ hynU₀ (Set.mem_iUnion₂.mpr ⟨s, hsD₀, hys⟩)
  have hroot := mem_parentSet_vertexClosure_root_of_crossing huD₀ hxu hys
    (induce_bidir_adj.mp hxy_C) fun w hwD₀ ↦
    ⟨fun hbi ↦ hsnD₀ (bidir_fixSet_compl_mem_district hwD₀ (hD₀S hwD₀) hsS hbi), fun hsw ↦
      hynU₀ (Set.mem_iUnion₂.mpr ⟨w, hwD₀, vertexClosure_subset_of_mem_vertexClosure hsw hys⟩)⟩
  exact hnr s ⟨hsS, fun (h : s = r) ↦ hsnD₀ (h ▸ hrD₀)⟩
    (mem_vertexClosure_of_isBidirectedConnected_closure_pair hroot.2 hroot.1)

/-- In a finite ADMG `G`, `G.closure D` is intrinsic in `G` whenever `D` is intrinsic in
`G.aridProjection`. -/
theorem IsADMG.isIntrinsicSet_closure_of_arid [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {D : Set V}
    (hD : G.aridProjection.IsIntrinsicSet D) : G.IsIntrinsicSet (G.closure D) :=
  hG.isIntrinsicSet_closure_iff.mpr
    (IsBidirectedConnected.closure_of_aridProjection hD.isBidirectedConnected)

/-- For `D` intrinsic in `G.aridProjection` (`G` a finite ADMG), no `d ∈ D` is bidirected-adjacent
in `G.aridProjection` to `x ∈ G.closure D \ D`, and `d ∉ G.vertexClosure x`. -/
theorem IsADMG.not_aridProjection_bidir_of_mem_sdiff_closure [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {D : Set V} (hD : G.aridProjection.IsIntrinsicSet D) {d x : V}
    (hd : d ∈ D) (hx : x ∈ G.closure D \ D) :
    ¬ G.aridProjection.bidir.Adj d x ∧ d ∉ G.vertexClosure x := by
  have hxC := hx.1
  rw [IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hD,
    Set.mem_iUnion₂] at hxC
  obtain ⟨d₀, hd₀D, hxd₀⟩ := hxC
  have hxd₀_dir : G.aridProjection.dir.Adj x d₀ := (aridProjection_dir_adj G x d₀).mpr
    (parentSet_vertexClosure_of_mem_ne hxd₀ (fun h ↦ hx.2 (h ▸ hd₀D)))
  obtain ⟨seq, hseq⟩ :=
    IsReachableSet.exists_isFixingSeqFrom_inter hD.isReachableSet (G.subset_closure D)
  obtain ⟨S, hDS, _, hfix⟩ := exists_isFixableIn_of_isFixingSeqFrom_sdiff hseq hx
  have hno_bi : ∀ d' ∈ D, ¬ G.aridProjection.bidir.Adj d' x := fun d' hd'D hbi ↦ hx.2 (by
    have heq : d₀ = x := (isFixableIn_iff_forall_of_mem hfix.mem).mp hfix d₀ (hDS hd₀D)
      ((induce_bidir_adj.mpr hbi.symm : (G.aridProjection.induce S).bidir.Adj
        ⟨x, hfix.mem⟩ ⟨d', hDS hd'D⟩).reachable.trans (induce_bidir_reachable_mono hDS
          (isBidirectedConnected_induce_mem hD.isBidirectedConnected hd'D hd₀D)))
      (.single (induce_dir_adj.mpr hxd₀_dir))
    exact heq ▸ hd₀D)
  refine ⟨hno_bi d hd, fun hd_cl ↦ hG.isAcyclic_dir.not_transGen_self x
    (transGen_of_transGen_reflTransGen (transGen_of_mem_parentSet_vertexClosure
      ((aridProjection_dir_adj G x d₀).mp hxd₀_dir)) (reflTransGen_of_mem_vertexClosure
        (mem_vertexClosure_of_walk_aridProjection_bidir hD.isBidirectedConnected hd hd₀D hd_cl
          fun z hz ↦ ⟨fun h ↦ hno_bi z hz h.symm, fun h ↦ hx.2 (h ▸ hz)⟩)))⟩

/-- If `d ∈ D`, `x ∈ G.vertexClosure d`, `y ∈ G.closure D \ D`, and `G.bidir.Adj x y`, then
`y ∈ G.vertexClosure d`. -/
theorem IsADMG.mem_vertexClosure_of_mem_closure_sdiff_of_bidir [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {D : Set V} (hD : G.aridProjection.IsIntrinsicSet D) {d x y : V}
    (hd : d ∈ D) (hx : x ∈ G.vertexClosure d) (hy : y ∈ G.closure D \ D)
    (hbi : G.bidir.Adj x y) : y ∈ G.vertexClosure d := by
  obtain ⟨hnbi, hdn⟩ := IsADMG.not_aridProjection_bidir_of_mem_sdiff_closure hG hD hd hy
  exact (mem_parentSet_and_vertexClosure_of_not_arid_bidir
    (fun (h : y = d) ↦ hy.2 (h ▸ hd))
    (isBidirectedConnected_closure_pair_of_mem_bidir (G.self_mem_vertexClosure y) hx hbi.symm)
    (fun h ↦ hnbi h.symm) hdn).2

/-- If `G.closure D = ⋃ d ∈ D, G.vertexClosure d` and `r` has no `G.aridProjection`-children in
`D`, then `r` has no `G.dir`-children in `G.closure D`. -/
theorem not_dir_adj_closure_of_sink_aridProjection {G : MixedGraph V}
    {D : Set V} (hC : G.closure D = ⋃ d ∈ D, G.vertexClosure d) {r : V}
    (hsink : ∀ d' ∈ D, ¬ G.aridProjection.dir.Adj r d') {x : V} (hx : x ∈ G.closure D) :
    ¬ G.dir.Adj r x := by
  intro hrx; rw [hC, Set.mem_iUnion₂] at hx; obtain ⟨d', hd'D, hxd'⟩ := hx
  exact hsink d' hd'D ((aridProjection_dir_adj G r d').mpr (mem_parentSet_iff.mpr ⟨x, hxd', hrx⟩))

/-- In a finite ADMG `G`, for every intrinsic set `D` of `G.aridProjection`, there is a fixing
sequence in `G` from `G.closure D` down to `G.closure D \ D`. -/
theorem IsADMG.exists_isFixingSeqFrom_closure_sdiff [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {D : Set V} (hD : G.aridProjection.IsIntrinsicSet D) :
    ∃ seq : List V, G.IsFixingSeqFrom (G.closure D) seq (G.closure D \ D) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let C := G.closure D
  suffices ∀ (n : ℕ) (F : Finset V), F.card ≤ n → (F : Set V) ⊆ D →
      ∃ seq : List V, G.IsFixingSeqFrom ((C \ D) ∪ (F : Set V)) seq (C \ D) by
    let F₀ : Finset V := Finset.univ.filter (· ∈ D)
    have hF₀ : (F₀ : Set V) = D := by ext u; simp [F₀]
    obtain ⟨seq, hseq⟩ := this F₀.card F₀ le_rfl (hF₀ ▸ Subset.rfl)
    rw [hF₀, Set.sdiff_union_of_subset (G.subset_closure D)] at hseq; exact ⟨seq, hseq⟩
  intro n; induction n with
  | zero =>
    intro F h _; obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp h); exact ⟨[], by simp⟩
  | succ m ih =>
    intro F hcard hFD
    by_cases hFe : F = ∅
    · subst hFe; exact ⟨[], by simp⟩
    · obtain ⟨d, hdF, hdsink⟩ := exists_mem_forall_not_transGen hG.aridProjection
        (Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp hFe))
      let cur := (C \ D) ∪ (F : Set V)
      have hfix : G.IsFixableIn cur d := by
        rw [isFixableIn_iff_forall_of_mem (Set.mem_union_right _ hdF)]; intro u _ hbi hdir
        have hreach_cl : ∀ {a b : cur}, (G.induce cur).bidir.Walk a b →
            (∃ da ∈ (F : Set V), a.val ∈ G.vertexClosure da) →
            ∃ db ∈ (F : Set V), b.val ∈ G.vertexClosure db := fun q ↦ by
          induction q with | nil => exact fun h ↦ h | @cons _ y _ hadj _ ihq =>
            rintro ⟨dx, hdxF, hx_cl⟩; rcases y.property with hyCD | hyF
            · exact ihq ⟨dx, hdxF, IsADMG.mem_vertexClosure_of_mem_closure_sdiff_of_bidir hG hD
                (hFD hdxF) hx_cl hyCD (induce_bidir_adj.mp hadj)⟩
            · exact ihq ⟨y.val, hyF, G.self_mem_vertexClosure y.val⟩
        obtain ⟨d_u, hd_uF, hu_cl⟩ := hreach_cl hbi.some ⟨d, hdF, G.self_mem_vertexClosure d⟩
        by_contra hne
        have htr_du : TransGen G.dir.Adj d u := (reflTransGen_iff_eq_or_transGen.mp
          (induce_dir_reflTransGen_val hdir)).resolve_left
            (fun h ↦ hne (by simpa [eq_comm] using h))
        exact hdsink d_u hd_uF ((transGen_aridProjection_dir_iff G).mpr
          (transGen_of_transGen_reflTransGen htr_du (reflTransGen_of_mem_vertexClosure hu_cl)))
      obtain ⟨rs, hrs⟩ := ih (F.erase d) (by have := Finset.card_erase_lt_of_mem hdF; omega)
        ((Finset.coe_subset.mpr (Finset.erase_subset d F)).trans hFD)
      have hcur_sdiff : cur \ {d} = (C \ D) ∪ ((F.erase d : Finset V) : Set V) := by
        ext x; simp only [cur, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
          Finset.mem_erase]
        exact ⟨fun ⟨hx, hxd⟩ ↦ hx.elim .inl (fun hxF ↦ .inr ⟨hxd, hxF⟩),
          fun hx ↦ hx.elim (fun h ↦ ⟨.inl h, fun e ↦ h.2 (e ▸ hFD hdF)⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨.inr h2, h1⟩)⟩
      exact ⟨d :: rs, isFixingSeqFrom_cons.mpr ⟨hfix, hcur_sdiff ▸ hrs⟩⟩

/-- In a finite ADMG `G`, `G.closure D \ D` is reachable whenever `D` is intrinsic in
`G.aridProjection`. -/
theorem IsADMG.isReachableSet_closure_sdiff [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {D : Set V} (hD : G.aridProjection.IsIntrinsicSet D) :
    G.IsReachableSet (G.closure D \ D) := by
  obtain ⟨seq₁, hseq₁⟩ := isReachableSet_iff.mp
    (IsADMG.isIntrinsicSet_closure_of_arid hG hD).isReachableSet
  rw [isFixingSeq_def] at hseq₁
  obtain ⟨seq₂, hseq₂⟩ := IsADMG.exists_isFixingSeqFrom_closure_sdiff hG hD
  rw [isReachableSet_iff]; refine ⟨seq₁ ++ seq₂, ?_⟩
  rw [isFixingSeq_def, isFixingSeqFrom_append]; exact ⟨G.closure D, hseq₁, hseq₂⟩

end IntrinsicClosureDownwardFixing

end PaperLib.ProbabilityTheory.MixedGraph
