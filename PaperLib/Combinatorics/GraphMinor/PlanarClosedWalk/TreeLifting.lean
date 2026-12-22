module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.WalkAlgebra
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree

/-!
# Tree Decomposition Leaf-Peeling, Tight Bag Fibers, and Adhesion-Clique Torso Lifting

This module develops (under standard Lean axioms) lifting machinery for tree decompositions of
locally finite,
quasi-transitive graphs:

1. **Finite subtrees and leaf-peeling**: convex hulls of finite subsets of a tree, existence of a
   leaf in any finite subtree of size at least `2`, and deletion of a leaf preserving treehood.
2. **Tight bag fibers and canonical orbits**: in a locally finite graph, every tree decomposition
   with tight edge-separations has finite vertex fibers `{t | v ∈ X t}`; for canonical
   decompositions of quasi-transitive graphs with finite fibers, there are finitely many bag orbits,
   finitely many adhesion-pair orbits, and each bag stabilizer acts quasi-transitively on its bag.
3. **Adhesion-clique supergraph and torsos (`adhesionSupergraph`, `adhesionTorso`)**:
   - Local finiteness, quasi-transitivity, minor property (for tight adhesion-`≤ 2` decompositions,
     hence preserving Wagner planarity), and `HasAtMostOneEnd` preservation.
   - Leaf-peeling closed-walk generation in `adhesionSupergraph` from bag closed walks.
   - Bounded closed-walk lifting from `{adhesionTorso G T X t}` to `G` via `WalkRealization`.
-/

@[expose] public section

namespace SimpleGraph

section FiniteSubtrees

variable {I : Type*}

/-- The convex hull of a finite nonempty subset `S` of a tree `T` is a finite subset `F ⊇ S`
inducing a tree in `T`. -/
theorem IsTree.exists_finite_subtree_superset {T : SimpleGraph I} (hT : T.IsTree)
    {S : Set I} (hSfin : S.Finite) (hSne : S.Nonempty) :
    ∃ F : Set I, S ⊆ F ∧ F.Finite ∧ (T.induce F).IsTree := by
  classical
  obtain ⟨r₀, hr₀⟩ := hSne
  let pOf (a b : I) : T.Walk a b := (hT.existsUnique_path a b).choose
  let F : Set I := ⋃ a ∈ S, ⋃ b ∈ S, {z : I | z ∈ (pOf a b).support}
  have hFfin : F.Finite :=
    hSfin.biUnion fun _ _ ↦ hSfin.biUnion fun _ _ ↦ List.finite_toSet _
  have hSF : S ⊆ F := fun a ha ↦
    Set.mem_biUnion ha (Set.mem_biUnion ha (Walk.start_mem_support _))
  have reach_left : ∀ {a b x : I} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ (pOf a b).support),
      (T.induce F).Reachable ⟨a, hSF ha⟩
        ⟨x, Set.mem_biUnion ha (Set.mem_biUnion hb hx)⟩ := fun {a b x} ha hb hx ↦
    ⟨((pOf a b).takeUntil x hx).induce F fun _ hz ↦
      Set.mem_biUnion ha (Set.mem_biUnion hb (Walk.support_takeUntil_subset_support _ _ hz))⟩
  have hConnF : (T.induce F).Connected := by
    refine (connected_iff _).mpr ⟨?_, ⟨⟨r₀, hSF hr₀⟩⟩⟩
    suffices hall : ∀ x : F, (T.induce F).Reachable ⟨r₀, hSF hr₀⟩ x from
      fun x₁ x₂ ↦ (hall x₁).symm.trans (hall x₂)
    rintro ⟨x, hxF⟩
    obtain ⟨a, ha, hx₁⟩ := Set.mem_iUnion₂.mp hxF
    obtain ⟨b, hb, hxp⟩ := Set.mem_iUnion₂.mp hx₁
    exact (reach_left hr₀ ha (Walk.end_mem_support _)).trans (reach_left ha hb hxp)
  exact ⟨F, hSF, hFfin, hConnF, hT.isAcyclic.induce F⟩

private lemma IsTree.exists_leaf_aux {T : SimpleGraph I}
    {F : Set I} (hFfin : F.Finite) (hTF : (T.induce F).IsTree) (h2 : 2 ≤ F.ncard) :
    ∃ (ℓ p : I), ℓ ∈ F ∧ p ∈ F ∧ T.Adj ℓ p ∧
      (∀ x ∈ F, T.Adj ℓ x → x = p) := by
  classical
  have : Finite F := hFfin.to_subtype
  have hbound : ∀ (u v : F) (q : (T.induce F).Walk u v), q.IsPath → q.length ≤ F.ncard := by
    intro u v q hq
    have hinj : Function.Injective (fun i : Fin q.support.length ↦ q.support[i.val]) :=
      List.nodup_iff_injective_getElem.mp hq.support_nodup
    have hcard : q.support.length ≤ Nat.card F := by
      simpa using Nat.card_le_card_of_injective _ hinj
    rw [Walk.length_support, Nat.card_coe_set_eq] at hcard
    omega
  let P : ℕ → Prop := fun k ↦ ∃ (u v : F) (q : (T.induce F).Walk u v), q.IsPath ∧ q.length = k
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ F, ∃ b ∈ F, a ≠ b := by
    by_contra h
    push Not at h
    obtain ⟨r, hr⟩ : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hsub : F ⊆ {r} := fun x hx ↦ Set.mem_singleton_iff.mpr (h x hx r hr)
    have hle : F.ncard ≤ 1 := by simpa using Set.ncard_le_ncard hsub (Set.finite_singleton r)
    omega
  obtain ⟨q₀, hq₀, -⟩ := hTF.existsUnique_path ⟨a, ha⟩ ⟨b, hb⟩
  have hq₀_pos : 1 ≤ q₀.length := by
    cases q₀ with
    | nil => exact (hab rfl).elim
    | cons _ _ => simp
  let m : ℕ := Nat.findGreatest P F.ncard
  have hmP : P m := Nat.findGreatest_spec (m := q₀.length)
    (hbound ⟨a, ha⟩ ⟨b, hb⟩ q₀ hq₀) ⟨⟨a, ha⟩, ⟨b, hb⟩, q₀, hq₀, rfl⟩
  have hm_ge : 1 ≤ m := le_trans hq₀_pos (Nat.le_findGreatest (hbound _ _ q₀ hq₀)
    ⟨⟨a, ha⟩, ⟨b, hb⟩, q₀, hq₀, rfl⟩)
  obtain ⟨u, v, q, hq, hqlen⟩ := hmP
  have hp_path : q.reverse.IsPath := hq.reverse
  have hplen : q.reverse.length = m := by simp [hqlen]
  revert hp_path hplen
  generalize q.reverse = p
  intro hp hplen
  cases p with
  | nil => simp only [Walk.length_nil] at hplen; omega
  | @cons _ w _ hvw qtail =>
    refine ⟨v.val, w.val, v.property, w.property, hvw, fun x hx hxv ↦ ?_⟩
    by_contra hne
    let xf : F := ⟨x, hx⟩
    have hvx : (T.induce F).Adj v xf := hxv
    by_cases hmem : xf ∈ (Walk.cons hvw qtail).support
    · have hmem_t : xf ∈ qtail.support := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact (hvx.ne rfl).elim
        · exact ht
      have hqt_path : qtail.IsPath := hp.of_cons
      have hv_not_t : v ∉ qtail.support := (List.nodup_cons.mp hp.support_nodup).1
      have hpath1 : (Walk.cons hvw (qtail.takeUntil xf hmem_t)).IsPath :=
        Walk.IsPath.cons (hqt_path.takeUntil hmem_t)
          (fun h ↦ hv_not_t (Walk.support_takeUntil_subset_support _ _ h))
      have hpath2 : hvx.toWalk.IsPath := Walk.IsPath.cons .nil (by simp [hvx.ne])
      have heq := (hTF.existsUnique_path v xf).unique hpath1 hpath2
      have hsupp := congrArg Walk.support heq
      have hstart : w ∈ (qtail.takeUntil xf hmem_t).support := Walk.start_mem_support _
      have hmem2 : w ∈ [v, xf] := by
        have : w ∈ (Walk.cons hvw (qtail.takeUntil xf hmem_t)).support :=
          List.mem_cons_of_mem v hstart
        rwa [hsupp] at this
      rcases List.mem_cons.mp hmem2 with hwv | hwx
      · exact hvw.ne hwv.symm
      · exact hne (congrArg Subtype.val (List.mem_singleton.mp hwx)).symm
    · let qext : (T.induce F).Walk xf u := Walk.cons hvx.symm (Walk.cons hvw qtail)
      have hqext : qext.IsPath := Walk.IsPath.cons hp hmem
      have hlen_ext : qext.length = m + 1 := by simp [qext, hplen]
      have hle_m : m + 1 ≤ m := Nat.le_findGreatest (hlen_ext ▸ hbound xf u qext hqext)
        ⟨xf, u, qext, hqext, hlen_ext⟩
      omega

private lemma walk_first_step_of_ne {G : SimpleGraph I} {x y : I} (w : G.Walk x y) (hne : x ≠ y) :
    ∃ z : I, G.Adj x z ∧ z ∈ w.support.tail := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hxz q => exact ⟨z, hxz, Walk.start_mem_support q⟩

/-- Every finite subtree `F` of a tree `T` with at least two vertices has a leaf `ℓ ∈ F` with
unique neighbor `p ∈ F` such that `F \ {ℓ}` induces a tree contained in `treeSide T p ℓ`. -/
theorem IsTree.exists_leaf_of_finite_two_le {T : SimpleGraph I} (hT : T.IsTree)
    {F : Set I} (hFfin : F.Finite) (hTF : (T.induce F).IsTree) (h2 : 2 ≤ F.ncard) :
    ∃ (ℓ p : I), ℓ ∈ F ∧ p ∈ F \ {ℓ} ∧ T.Adj p ℓ ∧
      (∀ x ∈ F, T.Adj ℓ x → x = p) ∧
      (T.induce (F \ {ℓ})).IsTree ∧
      (F \ {ℓ}).ncard + 1 = F.ncard ∧
      F \ {ℓ} ⊆ treeSide T p ℓ := by
  classical
  obtain ⟨ℓ, p, hℓF, hpF, hℓp, huniq⟩ := IsTree.exists_leaf_aux hFfin hTF h2
  have hp_mem : p ∈ F \ {ℓ} := ⟨hpF, fun h ↦ hℓp.ne (Set.mem_singleton_iff.mp h).symm⟩
  have hncard : (F \ {ℓ}).ncard + 1 = F.ncard :=
    Set.ncard_sdiff_singleton_add_one hℓF hFfin
  have hconn' : (T.induce (F \ {ℓ})).Connected := by
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨p, hp_mem⟩⟩⟩
    obtain ⟨q, hq, -⟩ := hTF.existsUnique_path ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩
    have hnot : (⟨ℓ, hℓF⟩ : F) ∉ q.support := by
      intro hmem
      have hne_a : (⟨ℓ, hℓF⟩ : F) ≠ ⟨a.val, a.property.1⟩ :=
        fun h ↦ a.property.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h).symm)
      have hne_b : (⟨ℓ, hℓF⟩ : F) ≠ ⟨b.val, b.property.1⟩ :=
        fun h ↦ b.property.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h).symm)
      let q₁ := q.takeUntil ⟨ℓ, hℓF⟩ hmem
      let q₂ := q.dropUntil ⟨ℓ, hℓF⟩ hmem
      have hsplit : q = q₁.append q₂ := (Walk.take_spec q hmem).symm
      obtain ⟨w₁, hℓw₁, hw₁_mem⟩ := walk_first_step_of_ne q₁.reverse hne_a
      obtain ⟨w₂, hℓw₂, hw₂_mem⟩ := walk_first_step_of_ne q₂ hne_b
      have hw_eq : w₁ = w₂ :=
        Subtype.ext ((huniq w₁.val w₁.property hℓw₁).trans (huniq w₂.val w₂.property hℓw₂).symm)
      have hnd : q.support.Nodup := hq.support_nodup
      rw [hsplit, Walk.support_append] at hnd
      have hw₁_q₁ : w₁ ∈ q₁.support := by
        have : w₁ ∈ q₁.reverse.support := List.mem_of_mem_tail hw₁_mem
        simpa [Walk.support_reverse] using this
      exact List.disjoint_of_nodup_append hnd hw₁_q₁ (hw_eq ▸ hw₂_mem)
    let ι : T.induce F →g T := { toFun := Subtype.val, map_rel' := id }
    have hq_sub : ∀ z ∈ (q.map ι).support, z ∈ F \ {ℓ} := by
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact ⟨w.property, fun h ↦ hnot (by
        have hweq : w = ⟨ℓ, hℓF⟩ := Subtype.ext (Set.mem_singleton_iff.mp h)
        rwa [← hweq])⟩
    exact ⟨((q.map ι).induce (F \ {ℓ}) hq_sub).copy rfl rfl⟩
  have htree' : (T.induce (F \ {ℓ})).IsTree := ⟨hconn', hT.isAcyclic.induce (F \ {ℓ})⟩
  have hside : F \ {ℓ} ⊆ treeSide T p ℓ := by
    intro x hx
    rw [mem_treeSide_iff]
    obtain ⟨w⟩ := hconn'.preconnected ⟨p, hp_mem⟩ ⟨x, hx⟩
    let ι : T.induce (F \ {ℓ}) →g T := { toFun := Subtype.val, map_rel' := id }
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map ι, fun hm ↦ ?_⟩
    have hℓ_supp := Walk.snd_mem_support_of_mem_edges (w.map ι) hm
    rw [Walk.support_map] at hℓ_supp
    obtain ⟨z, -, hz⟩ := List.mem_map.mp hℓ_supp
    exact z.property.2 (Set.mem_singleton_iff.mpr hz)
  exact ⟨ℓ, p, hℓF, hp_mem, hℓp.symm, huniq, htree', hncard, hside⟩

end FiniteSubtrees

section TightFibersAndOrbits

variable {V I : Type*}

/-- In a locally finite graph, every tree decomposition with tight edge-separations has finite
vertex fibers `{t : I | v ∈ X t}`. -/
theorem IsTreeDecomposition.finite_fiber_of_hasTightEdgeSeparations {G : SimpleGraph V}
    [G.LocallyFinite] {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) (htight : G.HasTightEdgeSeparations T X) (v : V) :
    {t : I | v ∈ X t}.Finite := by
  classical
  let Fv : Set I := {t : I | v ∈ X t}
  by_cases hsub : Fv.Subsingleton
  · exact hsub.finite
  · have hbag : ∀ u : G.neighborSet v, ∃ t : I, v ∈ X t ∧ u.val ∈ X t :=
      fun u ↦ hTD.exists_bag_of_adj u.property
    choose b hb_v hb_u using hbag
    let pOf (a c : I) : T.Walk a c := (hTD.isTree.existsUnique_path a c).choose
    let U : Set I := ⋃ u₁ : G.neighborSet v, ⋃ u₂ : G.neighborSet v,
      {t : I | t ∈ (pOf (b u₁) (b u₂)).support}
    have hUfin : U.Finite := Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ List.finite_toSet _
    refine hUfin.subset fun t ht ↦ ?_
    obtain ⟨t', ht', hne⟩ : ∃ t' ∈ Fv, t' ≠ t := by
      rcases Set.not_subsingleton_iff.mp hsub with ⟨a, ha, c, hc, hac⟩
      by_cases hat : a = t
      · exact ⟨c, hc, hat ▸ hac.symm⟩
      · exact ⟨a, ha, hat⟩
    obtain ⟨q⟩ := (hTD.preconnected_fiber v) ⟨t, ht⟩ ⟨t', ht'⟩
    cases q with
    | nil => exact (hne rfl).elim
    | @cons _ s _ hts _ =>
      have htsT : T.Adj t s := hts
      have hv_inter : v ∈ (edgeSep T X t s).1 ∩ (edgeSep T X t s).2 := by
        rw [hTD.edgeSep_inter_eq htsT]; exact ⟨ht, s.property⟩
      obtain ⟨_, C₁, C₂, hC₁, hC₂, hn₁, hn₂⟩ := htight htsT
      obtain ⟨u₁, hu₁C, hvu₁⟩ := hn₁ v hv_inter
      obtain ⟨u₂, hu₂C, hvu₂⟩ := hn₂ v hv_inter
      have hu₁_side : b ⟨u₁, hvu₁⟩ ∈ treeSide T t s := by
        have hb_mem : b ⟨u₁, hvu₁⟩ ∈ treeSide T t s ∪ treeSide T s t :=
          hTD.isTree.treeSide_union_eq_univ htsT ▸ Set.mem_univ _
        refine hb_mem.elim id fun hst ↦
          ((hC₁ hu₁C).2 (Set.mem_biUnion hst (hb_u ⟨u₁, hvu₁⟩))).elim
      have hu₂_side : b ⟨u₂, hvu₂⟩ ∈ treeSide T s t := by
        have hb_mem : b ⟨u₂, hvu₂⟩ ∈ treeSide T t s ∪ treeSide T s t :=
          hTD.isTree.treeSide_union_eq_univ htsT ▸ Set.mem_univ _
        refine hb_mem.elim (fun hts' ↦
          ((hC₂ hu₂C).2 (Set.mem_biUnion hts' (hb_u ⟨u₂, hvu₂⟩))).elim) id
      have hedge : s(t, s.val) ∈ (pOf (b ⟨u₁, hvu₁⟩) (b ⟨u₂, hvu₂⟩)).edges := by
        by_contra hnot
        rw [mem_treeSide_iff] at hu₁_side hu₂_side
        have hsym : T.deleteEdges {s(s.val, t)} = T.deleteEdges {s(t, s.val)} := by
            rw [Sym2.eq_swap]
        exact hTD.isTree.notMem_treeSide htsT
          ((hu₁_side.trans (reachable_deleteEdges_iff_exists_walk.mpr
            ⟨pOf (b ⟨u₁, hvu₁⟩) (b ⟨u₂, hvu₂⟩), hnot⟩)).trans (hsym ▸ hu₂_side).symm)
      exact Set.mem_iUnion.mpr ⟨⟨u₁, hvu₁⟩, Set.mem_iUnion.mpr ⟨⟨u₂, hvu₂⟩,
        Walk.fst_mem_support_of_mem_edges _ hedge⟩⟩

/-- In a canonical tree decomposition of a quasi-transitive graph with finite bag fibers and
nonempty bags, the tree vertex set `I` has finitely many `Aut(G)`-orbits. -/
theorem IsCanonicalTreeDecomposition.finite_bag_orbits {G : SimpleGraph V}
    {X : I → Set V} (hqt : G.IsQuasiTransitive)
    [MulAction (G ≃g G) I]
    (hequiv : ∀ (g : G ≃g G) (t : I), X (g • t) = (g : V → V) '' X t)
    (hfinFiber : ∀ v : V, {t : I | v ∈ X t}.Finite)
    (hneBag : ∀ t : I, (X t).Nonempty) :
    Finite (MulAction.orbitRel.Quotient (G ≃g G) I) := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let reps : Set V := Set.range (fun q : MulAction.orbitRel.Quotient (G ≃g G) V ↦ Quotient.out q)
  have hrepsFin : reps.Finite := Set.finite_range _
  let S : Set I := ⋃ r ∈ reps, {t : I | r ∈ X t}
  have hSfin : S.Finite := hrepsFin.biUnion fun r _ ↦ hfinFiber r
  have : Finite S := hSfin.to_subtype
  let φ : S → MulAction.orbitRel.Quotient (G ≃g G) I := fun t ↦ ⟦t.val⟧
  refine Finite.of_surjective φ fun qI ↦ ?_
  rcases Quotient.exists_rep qI with ⟨t, rfl⟩
  obtain ⟨v, hv⟩ := hneBag t
  let qV : MulAction.orbitRel.Quotient (G ≃g G) V := ⟦v⟧
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq qV)
  have hmemS : g • t ∈ S := by
    refine Set.mem_biUnion ⟨qV, rfl⟩ ?_
    change Quotient.out qV ∈ X (g • t)
    rw [hequiv g t]
    exact ⟨v, hv, hg⟩
  refine ⟨⟨g • t, hmemS⟩, Quotient.sound ⟨g, rfl⟩⟩

/-- Action of the bag stabilizer `MulAction.stabilizer (G ≃g G) t` on the bag `X t`. -/
@[instance_reducible]
def bagStabilizerAction {G : SimpleGraph V} {X : I → Set V} [MulAction (G ≃g G) I]
    (hequiv : ∀ (g : G ≃g G) (s : I), X (g • s) = (g : V → V) '' X s) (t : I) :
    MulAction (MulAction.stabilizer (G ≃g G) t) (X t) where
  smul g x := ⟨g.val x.val, by
    have hx : g.val x.val ∈ X (g.val • t) := (hequiv g.val t).symm ▸ ⟨x.val, x.property, rfl⟩
    rwa [g.property] at hx⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp] lemma bagStabilizerAction_smul_val {G : SimpleGraph V} {X : I → Set V}
    [MulAction (G ≃g G) I]
    (hequiv : ∀ (g : G ≃g G) (s : I), X (g • s) = (g : V → V) '' X s) (t : I)
    (g : MulAction.stabilizer (G ≃g G) t) (x : X t) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (bagStabilizerAction hequiv t).toSMul) g x).val =
        g.val x.val :=
  rfl

/-- The bag stabilizer `MulAction.stabilizer (G ≃g G) t` acts with finitely many orbits on `X t`. -/
theorem IsCanonicalTreeDecomposition.finite_stabilizer_bag_orbits {G : SimpleGraph V}
    {X : I → Set V} (hqt : G.IsQuasiTransitive)
    [MulAction (G ≃g G) I]
    (hequiv : ∀ (g : G ≃g G) (s : I), X (g • s) = (g : V → V) '' X s)
    (hfinFiber : ∀ v : V, {s : I | v ∈ X s}.Finite) (t : I) :
    let _ := bagStabilizerAction hequiv t
    Finite (MulAction.orbitRel.Quotient (MulAction.stabilizer (G ≃g G) t) (X t)) := by
  classical
  let _ := bagStabilizerAction hequiv t
  let Γ := MulAction.stabilizer (G ≃g G) t
  have : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  let F : Q → Type _ := fun q ↦ {s : I // Quotient.out q ∈ X s}
  have : ∀ q : Q, Finite (F q) := fun q ↦ (hfinFiber (Quotient.out q)).to_subtype
  have : Finite (Σ q : Q, F q) := inferInstance
  let tag : X t → Σ q : Q, F q := fun x ↦
    let q : Q := ⟦x.val⟧
    let g : G ≃g G := (Quotient.exact (Quotient.out_eq q)).choose
    have hg : g x.val = Quotient.out q := (Quotient.exact (Quotient.out_eq q)).choose_spec
    ⟨q, ⟨g • t, (hequiv g t).symm ▸ ⟨x.val, x.property, hg⟩⟩⟩
  have hsame : ∀ x y : X t, tag x = tag y →
      (⟦x⟧ : MulAction.orbitRel.Quotient Γ (X t)) = ⟦y⟧ := by
    intro x y hxy
    have hq : (⟦x.val⟧ : Q) = ⟦y.val⟧ := congrArg Sigma.fst hxy
    let qx : Q := ⟦x.val⟧
    let qy : Q := ⟦y.val⟧
    let gx : G ≃g G := (Quotient.exact (Quotient.out_eq qx)).choose
    let gy : G ≃g G := (Quotient.exact (Quotient.out_eq qy)).choose
    have hgx : gx x.val = Quotient.out qx := (Quotient.exact (Quotient.out_eq qx)).choose_spec
    have hgy : gy y.val = Quotient.out qy := (Quotient.exact (Quotient.out_eq qy)).choose_spec
    have hst : gx • t = gy • t := congrArg (fun p : Σ q : Q, F q ↦ p.2.val) hxy
    let g : G ≃g G := gx⁻¹ * gy
    have hg_stab : g ∈ Γ := by
      change (gx⁻¹ * gy) • t = t
      rw [mul_smul, ← hst, inv_smul_smul]
    refine Quotient.sound ⟨⟨g, hg_stab⟩, Subtype.ext ?_⟩
    change gx.symm (gy y.val) = x.val
    rw [hgy, show qy = qx from hq.symm, ← hgx]
    exact gx.symm_apply_apply x.val
  let ψ : Set.range tag → MulAction.orbitRel.Quotient Γ (X t) :=
    fun p ↦ ⟦Classical.choose p.property⟧
  refine Finite.of_surjective ψ fun c ↦ ?_
  rcases Quotient.exists_rep c with ⟨x, rfl⟩
  refine ⟨⟨tag x, ⟨x, rfl⟩⟩, ?_⟩
  exact hsame (Classical.choose (⟨x, rfl⟩ : ∃ y, tag y = tag x)) x
    (Classical.choose_spec (⟨x, rfl⟩ : ∃ y, tag y = tag x))

/-- Under the same hypotheses plus finite adhesions, the set of adhesion-pairs `(u, v)` (`u, v` in
some common adhesion `X a ∩ X c` with `T.Adj a c`) has finitely many `Aut(G)`-orbits. -/
theorem IsCanonicalTreeDecomposition.finite_adhesion_pair_orbits {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hqt : G.IsQuasiTransitive)
    [MulAction (G ≃g G) I] [T.IsIsometricAction (G ≃g G)]
    (hequiv : ∀ (g : G ≃g G) (t : I), X (g • t) = (g : V → V) '' X t)
    (hfinFiber : ∀ v : V, {s : I | v ∈ X s}.Finite)
    (hfinAdh : ∀ ⦃a c : I⦄, T.Adj a c → (X a ∩ X c).Finite) :
    let P := {p : V × V | ∃ a c : I, T.Adj a c ∧ p.1 ∈ X a ∩ X c ∧ p.2 ∈ X a ∩ X c}
    ∃ F₀ : Set (V × V), F₀.Finite ∧ F₀ ⊆ P ∧
      ∀ p ∈ P, ∃ g : G ≃g G, (g p.1, g p.2) ∈ F₀ := by
  classical
  intro P
  have : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let reps : Set V := Set.range (fun q : MulAction.orbitRel.Quotient (G ≃g G) V ↦ Quotient.out q)
  have hrepsFin : reps.Finite := Set.finite_range _
  let F₀ : Set (V × V) :=
    ⋃ r ∈ reps, ⋃ a ∈ {t : I | r ∈ X t}, ⋃ c ∈ {t : I | r ∈ X t ∧ T.Adj a t},
      (fun w ↦ (r, w)) '' (X a ∩ X c)
  have hF₀fin : F₀.Finite :=
    hrepsFin.biUnion fun r _ ↦ (hfinFiber r).biUnion fun a _ ↦
      ((hfinFiber r).subset (t := {t : I | r ∈ X t ∧ T.Adj a t}) fun _ h ↦ h.1).biUnion
        fun c hc ↦ (hfinAdh hc.2).image _
  have hF₀sub : F₀ ⊆ P := by
    rintro ⟨u, v⟩ huv
    rcases Set.mem_iUnion₂.mp huv with ⟨r, _, h1⟩
    rcases Set.mem_iUnion₂.mp h1 with ⟨a, har, h2⟩
    rcases Set.mem_iUnion₂.mp h2 with ⟨c, ⟨hcr, hac⟩, w, hw, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨a, c, hac, ⟨har, hcr⟩, hw⟩
  refine ⟨F₀, hF₀fin, hF₀sub, fun ⟨u, v⟩ ⟨a, c, hac, hu, hv⟩ ↦ ?_⟩
  let q : MulAction.orbitRel.Quotient (G ≃g G) V := ⟦u⟧
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
  refine ⟨g, Set.mem_biUnion ⟨q, rfl⟩ (Set.mem_biUnion (x := g • a) ?_
    (Set.mem_biUnion (x := g • c) ?_ ⟨g v, ?_, Prod.ext hg.symm rfl⟩))⟩
  · change Quotient.out q ∈ X (g • a); rw [hequiv g a]; exact ⟨u, hu.1, hg⟩
  · refine ⟨?_, (T.adj_smul g a c).mpr hac⟩
    change Quotient.out q ∈ X (g • c); rw [hequiv g c]; exact ⟨u, hu.2, hg⟩
  · exact ⟨(hequiv g a).symm ▸ ⟨v, hv.1, rfl⟩, (hequiv g c).symm ▸ ⟨v, hv.2, rfl⟩⟩

end TightFibersAndOrbits

section AdhesionTorso

variable {V I : Type*}

/-- Every complement component `C : G.ComponentCompl K` induces a preconnected subgraph of `G`. -/
private lemma componentCompl_preconnected_induce {G : SimpleGraph V} {K : Set V}
    (C : G.ComponentCompl K) : (G.induce (C : Set V)).Preconnected := by
  classical
  intro x y
  obtain ⟨hxK, hxC⟩ := x.property
  obtain ⟨hyK, hyC⟩ := y.property
  obtain ⟨w⟩ := ConnectedComponent.exact (hxC.trans hyC.symm)
  let ι : G.induce Kᶜ →g G := { toFun := Subtype.val, map_rel' := id }
  have hsub : ∀ z ∈ (w.map ι).support, z ∈ (C : Set V) := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact ⟨u.property, (ConnectedComponent.sound ⟨w.takeUntil u hu⟩).symm.trans hxC⟩
  exact ⟨((w.map ι).induce (C : Set V) hsub).copy rfl rfl⟩

/-- The *adhesion supergraph* of `G` with respect to `(T, X)` adds an edge between any two distinct
vertices that share a common adhesion `X a ∩ X c` (`T.Adj a c`). -/
def adhesionSupergraph (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ∃ a c : I, T.Adj a c ∧ u ∈ X a ∩ X c ∧ v ∈ X a ∩ X c)
  symm := ⟨fun _ _ h ↦ h.elim (fun hG ↦ .inl hG.symm)
    fun ⟨hne, a, c, hac, hu, hv⟩ ↦ .inr ⟨hne.symm, a, c, hac, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl⟩

/-- Unfolding characterization of adjacency in `SimpleGraph.adhesionSupergraph`. -/
@[simp] lemma adhesionSupergraph_adj {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {u v : V} :
    (adhesionSupergraph G T X).Adj u v ↔
      G.Adj u v ∨ (u ≠ v ∧ ∃ a c : I, T.Adj a c ∧ u ∈ X a ∩ X c ∧ v ∈ X a ∩ X c) :=
  Iff.rfl

/-- `G` is a spanning subgraph of `adhesionSupergraph G T X`. -/
theorem le_adhesionSupergraph (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) :
    G ≤ adhesionSupergraph G T X :=
  fun _ _ h ↦ .inl h

/-- The *adhesion torso* at bag `t` is the induced subgraph of `adhesionSupergraph G T X`
on `X t`. -/
def adhesionTorso (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) (t : I) :
    SimpleGraph (X t) :=
  (adhesionSupergraph G T X).induce (X t)

/-- Unfolding characterization of adjacency in `SimpleGraph.adhesionTorso`. -/
@[simp] lemma adhesionTorso_adj {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {t : I} {u v : X t} :
    (adhesionTorso G T X t).Adj u v ↔
      G.Adj u.val v.val ∨ (u.val ≠ v.val ∧ ∃ a c : I, T.Adj a c ∧ u.val ∈ X a ∩ X c ∧
          v.val ∈ X a ∩ X c) :=
  Iff.rfl

/-- `(T, X)` remains a tree decomposition of `adhesionSupergraph G T X`. -/
theorem IsTreeDecomposition.adhesionSupergraph {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) :
    (SimpleGraph.adhesionSupergraph G T X).IsTreeDecomposition T X := by
  refine ⟨hTD.isTree, hTD.iUnion_eq_univ, fun u v hadj ↦ ?_, hTD.preconnected_fiber⟩
  rcases hadj with hG | ⟨_, a, _, _, hu, hv⟩
  · exact hTD.exists_bag_of_adj hG
  · exact ⟨a, hu.1, hv.1⟩

/-- If `u, v ∈ X t` belong to some adhesion `X a ∩ X c`, then `u, v ∈ X t ∩ X s` for some tree
neighbor `s` of `t`. -/
theorem IsTreeDecomposition.exists_neighbor_adhesion {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {t a c : I} (hac : T.Adj a c)
    {u v : V} (hut : u ∈ X t) (hvt : v ∈ X t) (hu : u ∈ X a ∩ X c) (hv : v ∈ X a ∩ X c) :
    ∃ s : I, T.Adj t s ∧ u ∈ X t ∩ X s ∧ v ∈ X t ∩ X s := by
  by_cases hta : t = a
  · subst hta; exact ⟨c, hac, ⟨hut, hu.2⟩, ⟨hvt, hv.2⟩⟩
  · obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path t a
    cases p with
    | nil => exact (hta rfl).elim
    | @cons _ s _ hts q =>
      have hpc_u := hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
        (hTD.preconnected_fiber u)
      have hpc_v := hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
        (hTD.preconnected_fiber v)
      have hs_supp : s ∈ (Walk.cons hts q).support :=
        List.mem_cons_of_mem t (Walk.start_mem_support q)
      exact ⟨s, hts, ⟨hut, hpc_u hut hu.1 hp hs_supp⟩, ⟨hvt, hpc_v hvt hv.1 hp hs_supp⟩⟩

/-- In a locally finite graph, if `(T, X)` has finite bag fibers and finite adhesions, then every
adhesion torso `adhesionTorso G T X t` is locally finite. -/
@[instance_reducible]
noncomputable def IsTreeDecomposition.locallyFiniteAdhesionTorso {G : SimpleGraph V}
    [G.LocallyFinite] {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X)
    (hfinFiber : ∀ v : V, {s : I | v ∈ X s}.Finite)
    (hfinAdh : ∀ ⦃a c : I⦄, T.Adj a c → (X a ∩ X c).Finite) (t : I) :
    (adhesionTorso G T X t).LocallyFinite := fun x ↦ by
  classical
  let Nset : Set V := G.neighborSet x.val ∪
    ⋃ s ∈ {s : I | x.val ∈ X s ∧ T.Adj t s}, (X t ∩ X s)
  have hSfin : {s : I | x.val ∈ X s ∧ T.Adj t s}.Finite :=
    (hfinFiber x.val).subset fun _ h ↦ h.1
  have hNfin : Nset.Finite := by
    have hGfin : (G.neighborSet x.val).Finite := by
      rw [← G.coe_neighborFinset x.val]; exact (G.neighborFinset x.val).finite_toSet
    exact hGfin.union (hSfin.biUnion fun _ hs ↦ hfinAdh hs.2)
  have hsub : ∀ w : (adhesionTorso G T X t).neighborSet x, w.val.val ∈ Nset := by
    intro w
    rcases w.property with hG | ⟨_, a, c, hac, hxac, hwac⟩
    · exact .inl hG
    · obtain ⟨s, hts, hxs, hws⟩ :=
        hTD.exists_neighbor_adhesion hac x.property w.val.property hxac hwac
      exact .inr (Set.mem_biUnion ⟨hxs.2, hts⟩ hws)
  have : Finite Nset := hNfin.to_subtype
  have : Finite ((adhesionTorso G T X t).neighborSet x) :=
    Finite.of_injective
      (fun w : (adhesionTorso G T X t).neighborSet x ↦ (⟨w.val.val, hsub w⟩ : Nset))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  exact Fintype.ofFinite _

/-- Every automorphism `g : G ≃g G` acting equivariantly on `(T, X)` preserves adjacency in
`adhesionSupergraph G T X`. -/
lemma IsCanonicalTreeDecomposition.adhesionSupergraph_adj_map {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} [MulAction (G ≃g G) I] [T.IsIsometricAction (G ≃g G)]
    (hequiv : ∀ (g : G ≃g G) (s : I), X (g • s) = (g : V → V) '' X s) (g : G ≃g G) {u v : V} :
    (adhesionSupergraph G T X).Adj (g u) (g v) ↔ (adhesionSupergraph G T X).Adj u v := by
  have hmem_inv : ∀ (z : V) (s : I), g z ∈ X s → z ∈ X (g⁻¹ • s) := by
    intro z s hzs
    have h1 : g z ∈ (g : V → V) '' X (g⁻¹ • s) := by
      rw [← hequiv g (g⁻¹ • s), smul_inv_smul]; exact hzs
    rcases h1 with ⟨w, hw, hgw⟩
    exact (g.injective hgw) ▸ hw
  simp only [adhesionSupergraph_adj, g.map_adj_iff, ne_eq, g.injective.eq_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨a, c, hac, hu, hv⟩
    exact ⟨g⁻¹ • a, g⁻¹ • c, (T.adj_smul g⁻¹ a c).mpr hac,
      ⟨hmem_inv u a hu.1, hmem_inv u c hu.2⟩, ⟨hmem_inv v a hv.1, hmem_inv v c hv.2⟩⟩
  · rintro ⟨a, c, hac, hu, hv⟩
    exact ⟨g • a, g • c, (T.adj_smul g a c).mpr hac,
      ⟨(hequiv g a).symm ▸ ⟨u, hu.1, rfl⟩, (hequiv g c).symm ▸ ⟨u, hu.2, rfl⟩⟩,
      ⟨(hequiv g a).symm ▸ ⟨v, hv.1, rfl⟩, (hequiv g c).symm ▸ ⟨v, hv.2, rfl⟩⟩⟩

/-- Every automorphism `g : G ≃g G` acting equivariantly on `(T, X)` induces an isomorphism
between `adhesionTorso G T X t` and `adhesionTorso G T X (g • t)`. -/
def IsCanonicalTreeDecomposition.adhesionTorsoIso {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} [MulAction (G ≃g G) I] [T.IsIsometricAction (G ≃g G)]
    (hequiv : ∀ (g : G ≃g G) (s : I), X (g • s) = (g : V → V) '' X s) (g : G ≃g G) (t : I) :
    adhesionTorso G T X t ≃g adhesionTorso G T X (g • t) where
  toFun x := ⟨g x.val, (hequiv g t).symm ▸ ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨g.symm y.val, by
    have hy : y.val ∈ (g : V → V) '' X t := hequiv g t ▸ y.property
    rcases hy with ⟨x, hx, hgx⟩
    simpa [← hgx] using hx⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)
  map_rel_iff' := IsCanonicalTreeDecomposition.adhesionSupergraph_adj_map hequiv g

/-- In a canonical tree decomposition of a quasi-transitive graph with finite bag fibers, every
adhesion torso `adhesionTorso G T X t` is quasi-transitive. -/
theorem IsCanonicalTreeDecomposition.isQuasiTransitive_adhesionTorso {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hqt : G.IsQuasiTransitive)
    [MulAction (G ≃g G) I] [T.IsIsometricAction (G ≃g G)]
    (hequiv : ∀ (g : G ≃g G) (s : I), X (g • s) = (g : V → V) '' X s)
    (hfinFiber : ∀ v : V, {s : I | v ∈ X s}.Finite) (t : I) :
    (adhesionTorso G T X t).IsQuasiTransitive := by
  classical
  let _ := bagStabilizerAction hequiv t
  let Γ := MulAction.stabilizer (G ≃g G) t
  have hfin : Finite (MulAction.orbitRel.Quotient Γ (X t)) :=
    IsCanonicalTreeDecomposition.finite_stabilizer_bag_orbits hqt hequiv hfinFiber t
  have hiso : (adhesionTorso G T X t).IsIsometricAction Γ :=
    ⟨fun g x y ↦ IsCanonicalTreeDecomposition.adhesionSupergraph_adj_map hequiv g.val⟩
  exact IsQuasiTransitiveAction.isQuasiTransitive (Γ := Γ) ⟨hfin, hiso⟩

/-- For distinct neighbors `s₁ ≠ s₂` of `t` in a tree `T`, the strict sides
`(edgeSep T X t s₁).2 \ X t` and `(edgeSep T X t s₂).2 \ X t` are disjoint. -/
theorem IsTreeDecomposition.disjoint_strict_sides {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {t s₁ s₂ : I}
    (hs₁ : T.Adj t s₁) (hs₂ : T.Adj t s₂) (hne : s₁ ≠ s₂) :
    Disjoint ((edgeSep T X t s₁).2 \ X t) ((edgeSep T X t s₂).2 \ X t) := by
  classical
  rw [Set.disjoint_left]
  rintro v ⟨hv₁, hv_not⟩ ⟨hv₂, _⟩
  have hdisj : Disjoint (treeSide T s₁ t) (treeSide T s₂ t) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hs₂_in : s₂ ∈ treeSide T t s₁ := by
      rw [mem_treeSide_iff]
      refine reachable_deleteEdges_iff_exists_walk.mpr ⟨hs₂.toWalk, fun hm ↦ ?_⟩
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
        Sym2.eq_iff] at hm
      rcases hm with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne h
      · exact hs₂.ne h
    have hz_in : z ∈ treeSide T t s₁ := by
      have hz2' : (T.deleteEdges {s(t, s₁)}).Reachable s₂ z := by
        obtain ⟨w⟩ := mem_treeSide_iff.mp hz₂
        refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map (Hom.ofLE (deleteEdges_le _)),
          fun hm ↦ ?_⟩
        have ht_supp := Walk.fst_mem_support_of_mem_edges _ hm
        rw [Walk.support_map] at ht_supp
        obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp ht_supp
        have hu_eq' : u = t := hu_eq
        have ht_w : t ∈ w.support := by subst hu_eq'; exact hu
        exact hTD.isTree.notMem_treeSide hs₂.symm ⟨w.takeUntil t ht_w⟩
      exact (mem_treeSide_iff.mp hs₂_in).trans hz2'
    exact Set.disjoint_left.mp (hTD.isTree.disjoint_treeSide hs₁) hz_in hz₁
  rcases Set.mem_iUnion₂.mp hv₁ with ⟨a₁, ha₁, hva₁⟩
  rcases Set.mem_iUnion₂.mp hv₂ with ⟨a₂, ha₂, hva₂⟩
  obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path a₁ a₂
  have ht_on : t ∈ p.support := by
    by_contra hnot
    have hreach : (T.deleteEdges {s(s₁, t)}).Reachable a₁ a₂ :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨p, fun hm ↦
        hnot (Walk.snd_mem_support_of_mem_edges p hm)⟩
    exact Set.disjoint_left.mp hdisj ((mem_treeSide_iff.mp ha₁).trans hreach) ha₂
  exact hv_not (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.preconnected_fiber v) hva₁ hva₂ hp ht_on)

/-- If `(T, X)` has tight edge-separations and finite adhesions of size at most `2`, then every
adhesion torso `adhesionTorso G T X t` is a minor of `G`. -/
theorem IsTreeDecomposition.isMinor_adhesionTorso_of_adhesion_le_two {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (htight : G.HasTightEdgeSeparations T X)
    (hfinAdh : ∀ ⦃a c : I⦄, T.Adj a c → (X a ∩ X c).Finite)
    (hadh2 : ∀ ⦃a c : I⦄, T.Adj a c → (X a ∩ X c).ncard ≤ 2) (t : I) :
    IsMinor (adhesionTorso G T X t) G := by
  classical
  have hcomp : ∀ s : {s : I // T.Adj t s},
      ∃ C : G.ComponentCompl ((edgeSep T X t s.val).1 ∩ (edgeSep T X t s.val).2),
        (C : Set V) ⊆ (edgeSep T X t s.val).2 \ (edgeSep T X t s.val).1 ∧
        ∀ x ∈ X t ∩ X s.val, ∃ w ∈ (C : Set V), G.Adj x w := by
    intro s
    obtain ⟨_, _, C₂, _, hC₂, _, hn₂⟩ := htight s.property
    refine ⟨C₂, hC₂, fun x hx ↦ hn₂ x ?_⟩
    rwa [hTD.edgeSep_inter_eq s.property]
  choose C hCsub hCadj using hcomp
  have hCsub' : ∀ s : {s : I // T.Adj t s}, (C s : Set V) ⊆ (edgeSep T X t s.val).2 \ X t :=
    fun s v hv ↦ ⟨(hCsub s hv).1,
      fun hvt ↦ (hCsub s hv).2 (Set.mem_biUnion (self_mem_treeSide T t s.val) hvt)⟩
  let anchor (s : {s : I // T.Adj t s}) : Option (X t) :=
    if h : (X t ∩ X s.val).Nonempty then some ⟨h.some, h.some_mem.1⟩ else none
  let B : X t → Set V := fun x ↦
    {x.val} ∪ ⋃ (s : {s : I // T.Adj t s}) (_ : anchor s = some x), (C s : Set V)
  refine (isMinor_iff _ _).mpr ⟨B, fun x ↦ ⟨x.val, .inl rfl⟩, fun x ↦ ?_, ?_, ?_⟩
  · refine (connected_iff _).mpr ⟨?_, ⟨⟨x.val, .inl rfl⟩⟩⟩
    suffices hall : ∀ y : B x, (G.induce (B x)).Reachable ⟨x.val, .inl rfl⟩ y from
      fun y₁ y₂ ↦ (hall y₁).symm.trans (hall y₂)
    rintro ⟨y, hy⟩
    rcases hy with rfl | hyC
    · exact .refl _
    · rcases Set.mem_iUnion₂.mp hyC with ⟨s, hanc, hyCs⟩
      have hxs : x.val ∈ X t ∩ X s.val := by
        dsimp only [anchor] at hanc
        split_ifs at hanc with hne
        have heq := Option.some.inj hanc
        rw [← heq]; exact hne.some_mem
      obtain ⟨w, hwCs, hxw⟩ := hCadj s x.val hxs
      have hCs_sub : (C s : Set V) ⊆ B x := fun z hz ↦ .inr (Set.mem_iUnion₂.mpr ⟨s, hanc, hz⟩)
      have hxw' : (G.induce (B x)).Adj ⟨x.val, .inl rfl⟩ ⟨w, hCs_sub hwCs⟩ := hxw
      have hwy : (G.induce (B x)).Reachable ⟨w, hCs_sub hwCs⟩ ⟨y, .inr hyC⟩ :=
        ((componentCompl_preconnected_induce (C s)) ⟨w, hwCs⟩ ⟨y, hyCs⟩).map
          (G.induceHomOfLE hCs_sub).toHom
      exact hxw'.reachable.trans hwy
  · intro x y hne
    rw [Set.disjoint_left]
    intro v hvx hvy
    rcases hvx with rfl | hvxC <;> rcases hvy with hvy_eq | hvyC
    · exact hne (Subtype.ext hvy_eq)
    · rcases Set.mem_iUnion₂.mp hvyC with ⟨s, _, hvs⟩
      exact (hCsub' s hvs).2 x.property
    · rcases Set.mem_iUnion₂.mp hvxC with ⟨s, _, hvs⟩
      exact (hCsub' s hvs).2 (hvy_eq ▸ y.property)
    · rcases Set.mem_iUnion₂.mp hvxC with ⟨s₁, hanc₁, hvs₁⟩
      rcases Set.mem_iUnion₂.mp hvyC with ⟨s₂, hanc₂, hvs₂⟩
      by_cases hs : s₁ = s₂
      · subst hs; exact hne (Option.some.inj (hanc₁.symm.trans hanc₂))
      · exact Set.disjoint_left.mp
          (hTD.disjoint_strict_sides s₁.property s₂.property (Subtype.coe_ne_coe.mpr hs))
          (hCsub' s₁ hvs₁) (hCsub' s₂ hvs₂)
  · intro u v hadj
    rcases hadj with hG | ⟨hne, a, c, hac, hu, hv⟩
    · exact ⟨u.val, .inl rfl, v.val, .inl rfl, hG⟩
    · have hne' : u.val ≠ v.val := hne
      obtain ⟨s, hts, hus, hvs⟩ := hTD.exists_neighbor_adhesion hac u.property v.property hu hv
      let s' : {s : I // T.Adj t s} := ⟨s, hts⟩
      have hne_adh : (X t ∩ X s).Nonempty := ⟨u.val, hus⟩
      have hsub2 : X t ∩ X s ⊆ {u.val, v.val} := by
        intro z hz
        by_contra hnot
        have hsub3 : ({u.val, v.val, z} : Set V) ⊆ X t ∩ X s := by
          rintro w (rfl | rfl | rfl) <;> assumption
        have hzu : z ≠ u.val := fun h ↦ hnot (.inl h)
        have hzv : z ≠ v.val := fun h ↦ hnot (.inr h)
        have hcard3 : ({u.val, v.val, z} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hne', hzu.symm]) (Set.toFinite _),
            Set.ncard_pair hzv.symm]
        have hle2 := hadh2 hts
        have hle3 := Set.ncard_le_ncard hsub3 (hfinAdh hts)
        omega
      let anc : X t := ⟨hne_adh.some, hne_adh.some_mem.1⟩
      have hanc_eq : anchor s' = some anc := by simp only [anchor, s', hne_adh, ↓reduceDIte, anc]
      have hanc_mem : anc.val ∈ ({u.val, v.val} : Set V) := hsub2 hne_adh.some_mem
      rcases hanc_mem with hanc_u | hanc_v
      · have hanc_u' : anchor s' = some u := hanc_eq.trans (congrArg some (Subtype.ext hanc_u))
        obtain ⟨w, hwC, hvw⟩ := hCadj s' v.val hvs
        exact ⟨w, .inr (Set.mem_iUnion₂.mpr ⟨s', hanc_u', hwC⟩), v.val, .inl rfl, hvw.symm⟩
      · have hanc_v' : anchor s' = some v := hanc_eq.trans (congrArg some (Subtype.ext hanc_v))
        obtain ⟨w, hwC, huw⟩ := hCadj s' u.val hus
        exact ⟨u.val, .inl rfl, w, .inr (Set.mem_iUnion₂.mpr ⟨s', hanc_v', hwC⟩), huw⟩

/-- If `G` has at most one end and `(T, X)` has tight edge-separations, then every adhesion torso
`adhesionTorso G T X t` also has at most one end. -/
theorem IsTreeDecomposition.hasAtMostOneEnd_adhesionTorso {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (htight : G.HasTightEdgeSeparations T X) (h1 : G.HasAtMostOneEnd) (t : I) :
    (adhesionTorso G T X t).HasAtMostOneEnd := by
  classical
  intro S hS C₁ C₂ hinf₁ hinf₂
  let SG : Set V := Subtype.val '' S
  have hSGfin : SG.Finite := hS.image _
  let f : (Sᶜ : Set (X t)) → (SGᶜ : Set V) :=
    fun x ↦ ⟨x.val.val, by rintro ⟨z, hzS, hzx⟩; exact x.property (Subtype.ext hzx ▸ hzS)⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : (SGᶜ : Set V) ↦ z.val) h))
  -- Step 1: every edge of `(adhesionTorso G T X t) - S` lifts to reachability in `G - SG`.
  have hstep_G : ∀ {x y : (Sᶜ : Set (X t))},
      ((adhesionTorso G T X t).induce Sᶜ).Adj x y →
      (G.induce SGᶜ).Reachable (f x) (f y) := by
    intro x y hadj
    rcases hadj with hG | ⟨_, a, c, hac, hx, hy⟩
    · exact Adj.reachable hG
    · obtain ⟨s, hts, hxs, hys⟩ :=
        hTD.exists_neighbor_adhesion hac x.val.property y.val.property hx hy
      obtain ⟨_, _, C₂s, _, hC₂s, _, hn₂s⟩ := htight hts
      have hxs' : x.val.val ∈ (edgeSep T X t s).1 ∩ (edgeSep T X t s).2 := by
        rw [hTD.edgeSep_inter_eq hts]; exact hxs
      have hys' : y.val.val ∈ (edgeSep T X t s).1 ∩ (edgeSep T X t s).2 := by
        rw [hTD.edgeSep_inter_eq hts]; exact hys
      obtain ⟨wx, hwxC, hxwx⟩ := hn₂s x.val.val hxs'
      obtain ⟨wy, hwyC, hywy⟩ := hn₂s y.val.val hys'
      have hC_disj : (C₂s : Set V) ⊆ SGᶜ := by
        intro v hv hSG
        rcases hSG with ⟨z, _, rfl⟩
        exact (hC₂s hv).2 (Set.mem_biUnion (self_mem_treeSide T t s) z.property)
      have h1r : (G.induce SGᶜ).Adj (f x) ⟨wx, hC_disj hwxC⟩ := hxwx
      have h2r : (G.induce SGᶜ).Reachable ⟨wx, hC_disj hwxC⟩ ⟨wy, hC_disj hwyC⟩ :=
        ((componentCompl_preconnected_induce C₂s) ⟨wx, hwxC⟩ ⟨wy, hwyC⟩).map
          (G.induceHomOfLE hC_disj).toHom
      have h3r : (G.induce SGᶜ).Adj ⟨wy, hC_disj hwyC⟩ (f y) := hywy.symm
      exact (h1r.reachable.trans h2r).trans h3r.reachable
  -- Step 2: every walk in `G - SG` between two vertices of `X t \ SG` projects to reachability
  -- in `(adhesionTorso G T X t) - S`.
  have hproj : ∀ (n : ℕ) {u v : (SGᶜ : Set V)} (p : (G.induce SGᶜ).Walk u v), p.length = n →
      ∀ (hu : u.val ∈ X t) (hv : v.val ∈ X t),
        ((adhesionTorso G T X t).induce Sᶜ).Reachable
          ⟨⟨u.val, hu⟩, fun h ↦ u.property ⟨⟨u.val, hu⟩, h, rfl⟩⟩
          ⟨⟨v.val, hv⟩, fun h ↦ v.property ⟨⟨v.val, hv⟩, h, rfl⟩⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v p hn hu hv
      cases p with
      | nil => exact .refl _
      | @cons _ w _ huw q =>
        by_cases hw : w.val ∈ X t
        · have hadj : ((adhesionTorso G T X t).induce Sᶜ).Adj
              ⟨⟨u.val, hu⟩, fun h ↦ u.property ⟨⟨u.val, hu⟩, h, rfl⟩⟩
              ⟨⟨w.val, hw⟩, fun h ↦ w.property ⟨⟨w.val, hw⟩, h, rfl⟩⟩ := .inl huw
          exact hadj.reachable.trans (ih q.length (by simp [← hn]) q rfl hw hv)
        · obtain ⟨a, ha⟩ := hTD.exists_mem_of_vertex w.val
          have hat : a ≠ t := fun h ↦ hw (h ▸ ha)
          obtain ⟨pT, hpT, -⟩ := hTD.isTree.existsUnique_path t a
          cases pT with
          | nil => exact (hat rfl).elim
          | @cons _ s _ hts qT =>
            have ha_side : a ∈ treeSide T s t :=
              reachable_deleteEdges_iff_exists_walk.mpr ⟨qT, fun hm ↦
                (List.nodup_cons.mp hpT.support_nodup).1
                  (Walk.snd_mem_support_of_mem_edges qT hm)⟩
            have hw_side : w.val ∈ (edgeSep T X t s).2 \ (edgeSep T X t s).1 := by
              refine ⟨Set.mem_biUnion ha_side ha, fun hwA ↦ hw ?_⟩
              have hw_inter : w.val ∈ (edgeSep T X t s).1 ∩ (edgeSep T X t s).2 :=
                ⟨hwA, Set.mem_biUnion ha_side ha⟩
              rw [hTD.edgeSep_inter_eq hts] at hw_inter
              exact hw_inter.1
            have hu_inter : u.val ∈ X t ∩ X s := by
              rw [← hTD.edgeSep_inter_eq hts]
              refine ⟨Set.mem_biUnion (self_mem_treeSide T t s) hu, ?_⟩
              by_contra huB
              exact (hTD.isSeparation_edgeSep hts).2
                ⟨Set.mem_biUnion (self_mem_treeSide T t s) hu, huB⟩ hw_side huw
            let ιG : G.induce SGᶜ →g G := { toFun := Subtype.val, map_rel' := id }
            obtain ⟨z₀, hz₀_supp, hz₀_sep⟩ :=
              (hTD.isSeparation_edgeSep hts).symm.exists_mem_inter_of_walk
                hw_side.1 (Set.mem_biUnion (self_mem_treeSide T t s) hv) (q.map ιG)
            rw [Walk.support_map] at hz₀_supp
            obtain ⟨z, hz_supp, rfl⟩ := List.mem_map.mp hz₀_supp
            rw [Set.inter_comm, hTD.edgeSep_inter_eq hts] at hz₀_sep
            have huz : ((adhesionTorso G T X t).induce Sᶜ).Reachable
                ⟨⟨u.val, hu⟩, fun h ↦ u.property ⟨⟨u.val, hu⟩, h, rfl⟩⟩
                ⟨⟨z.val, hz₀_sep.1⟩, fun h ↦ z.property ⟨⟨z.val, hz₀_sep.1⟩, h, rfl⟩⟩ := by
              by_cases heq : u.val = z.val
              · have hsubeq : (⟨⟨u.val, hu⟩, fun h ↦ u.property ⟨⟨u.val, hu⟩, h, rfl⟩⟩ :
                  (Sᶜ : Set (X t))) =
                    ⟨⟨z.val, hz₀_sep.1⟩, fun h ↦ z.property ⟨⟨z.val, hz₀_sep.1⟩, h, rfl⟩⟩ :=
                  Subtype.ext (Subtype.ext heq)
                rw [hsubeq]
              · exact Adj.reachable (.inr ⟨heq, t, s, hts, hu_inter, hz₀_sep⟩)
            have hdrop_lt : (q.dropUntil z hz_supp).length < n := by
              have hsum := congrArg Walk.length (Walk.take_spec q hz_supp)
              rw [Walk.length_append] at hsum
              simp only [Walk.length_cons] at hn; omega
            exact huz.trans (ih _ hdrop_lt (q.dropUntil z hz_supp) rfl hz₀_sep.1 hv)
  -- Step 3: conclude `C₁ = C₂` using `G.HasAtMostOneEnd`.
  induction C₁ using ConnectedComponent.ind with
  | _ x₁ =>
    induction C₂ using ConnectedComponent.ind with
    | _ x₂ =>
      let D₁ := (G.induce SGᶜ).connectedComponentMk (f x₁)
      let D₂ := (G.induce SGᶜ).connectedComponentMk (f x₂)
      have hsubD : ∀ (x₀ : (Sᶜ : Set (X t))),
          f '' ((adhesionTorso G T X t).induce Sᶜ |>.connectedComponentMk x₀).supp ⊆
            ((G.induce SGᶜ).connectedComponentMk (f x₀)).supp := by
        rintro x₀ _ ⟨y, hyC, rfl⟩
        obtain ⟨w⟩ := ConnectedComponent.exact hyC
        clear hyC
        have hrG : (G.induce SGᶜ).Reachable (f y) (f x₀) := by
          induction w with
          | nil => exact .refl _
          | cons hadj _ ih => exact (hstep_G hadj).trans ih
        exact ConnectedComponent.sound hrG
      have hD_eq : D₁ = D₂ := h1 SG hSGfin D₁ D₂
        ((hinf₁.image hfinj.injOn).mono (hsubD x₁))
        ((hinf₂.image hfinj.injOn).mono (hsubD x₂))
      obtain ⟨p⟩ := ConnectedComponent.exact hD_eq
      have hreach := hproj p.length p rfl x₁.val.property x₂.val.property
      have hx₁' : (⟨⟨(f x₁).val, x₁.val.property⟩, fun h ↦
          (f x₁).property ⟨⟨(f x₁).val, x₁.val.property⟩, h, rfl⟩⟩ :
          (Sᶜ : Set (X t))) = x₁ := Subtype.ext (Subtype.ext rfl)
      have hx₂' : (⟨⟨(f x₂).val, x₂.val.property⟩, fun h ↦
          (f x₂).property ⟨⟨(f x₂).val, x₂.val.property⟩, h, rfl⟩⟩ :
          (Sᶜ : Set (X t))) = x₂ := Subtype.ext (Subtype.ext rfl)
      rw [hx₁', hx₂'] at hreach
      exact ConnectedComponent.sound hreach

/-! ### Leaf-Peeling Generation in `adhesionSupergraph` -/

private lemma peel_outside {V : Type*} (A : Set V) :
    ∀ (L : List V) (hL : L ≠ []), L.getLast hL ∈ A →
      ∃ (M : List V) (w : V) (Q : List V),
        L = M ++ w :: Q ∧ w ∈ A ∧ ∀ z ∈ M, z ∉ A
  | [], hL, _ => (hL rfl).elim
  | b :: bs, _, hlast => by
    by_cases hb : b ∈ A
    · exact ⟨[], b, bs, rfl, hb, fun _ hz ↦ (List.not_mem_nil hz).elim⟩
    · cases bs with
      | nil => exact (hb (by simpa using hlast)).elim
      | cons c cs =>
        obtain ⟨M, w, Q, heq, hw, hMout⟩ :=
          peel_outside A (c :: cs) (List.cons_ne_nil c cs) (by simpa using hlast)
        refine ⟨b :: M, w, Q, by simp [heq], hw, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hb
        · exact hMout z hz'

private lemma split_excursion {V : Type*} (A : Set V) :
    ∀ (a : V) (tail : List V),
      a ∈ A → (∃ z ∈ tail, z ∉ A) → (a :: tail).getLast (List.cons_ne_nil a tail) ∈ A →
      ∃ (P : List V) (u : V) (M : List V) (w : V) (Q : List V),
        a :: tail = P ++ (u :: M) ++ (w :: Q) ∧
        u ∈ A ∧ w ∈ A ∧ M ≠ [] ∧ ∀ z ∈ M, z ∉ A
  | _, [], _, ⟨_, hz, _⟩, _ => (List.not_mem_nil hz).elim
  | a, b :: bs, ha, ⟨z, hz, hzA⟩, hlast => by
    by_cases hb : b ∈ A
    · have hz_bs : ∃ y ∈ bs, y ∉ A := by
        rcases List.mem_cons.mp hz with rfl | hbs
        · exact (hzA hb).elim
        · exact ⟨z, hbs, hzA⟩
      obtain ⟨P, u, M, w, Q, heq, hu, hw, hMne, hMout⟩ :=
        split_excursion A b bs hb hz_bs (by simpa using hlast)
      exact ⟨a :: P, u, M, w, Q, by simp [heq], hu, hw, hMne, hMout⟩
    · obtain ⟨M', w, Q, heq, hw, hM'out⟩ :=
        peel_outside A (b :: bs) (List.cons_ne_nil b bs) (by simpa using hlast)
      have hM'ne : M' ≠ [] := by
        rintro rfl
        simp only [List.nil_append, List.cons.injEq] at heq
        exact hb (heq.1 ▸ hw)
      exact ⟨[], a, M', w, Q, by simp [heq], ha, hw, hM'ne, hM'out⟩

/-- A cyclic `R`-chain is a nonempty list whose consecutive entries and `(head, getLast)` satisfy
a symmetric relation `R`. -/
private def IsCyclicChain {V : Type*} (R : V → V → Prop) (L : List V) : Prop :=
  ∃ hne : L ≠ [], L.IsChain R ∧ R (L.head hne) (L.getLast hne)

private lemma isCyclicChain_append_comm {V : Type*} {R : V → V → Prop}
    (hsym : ∀ ⦃x y⦄, R x y → R y x) {L₁ L₂ : List V}
    (h : IsCyclicChain R (L₁ ++ L₂)) : IsCyclicChain R (L₂ ++ L₁) := by
  rcases L₁ with _ | ⟨a, as⟩
  · simpa using h
  rcases L₂ with _ | ⟨b, bs⟩
  · simpa using h
  obtain ⟨hne, hch, hwrap⟩ := h
  have hne' : (b :: bs) ++ (a :: as) ≠ [] := List.cons_ne_nil _ _
  have hch_split := List.isChain_append.mp hch
  refine ⟨hne', List.isChain_append.mpr ⟨hch_split.2.1, hch_split.1, ?_⟩, ?_⟩
  · intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs),
      Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    have hhd' : ((a :: as) ++ b :: bs).head hne = a := rfl
    have hgl' : ((a :: as) ++ b :: bs).getLast hne = (b :: bs).getLast (List.cons_ne_nil b bs) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil b bs)
    rw [hhd', hgl'] at hwrap
    exact hsym hwrap
  · have h1 := hch_split.2.2 ((a :: as).getLast (List.cons_ne_nil a as))
      (by rw [List.getLast?_eq_some_getLast]; rfl) b (by simp)
    have hhd' : ((b :: bs) ++ a :: as).head hne' = b := rfl
    have hgl' : ((b :: bs) ++ a :: as).getLast hne' = (a :: as).getLast (List.cons_ne_nil a as) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil a as)
    rw [hhd', hgl']
    exact hsym h1

private lemma isCyclicChain_shortcut {V : Type*} {R : V → V → Prop}
    {P M Q : List V} {u w : V}
    (h : IsCyclicChain R (P ++ (u :: M) ++ (w :: Q))) (huw : R u w) :
    IsCyclicChain R (P ++ [u, w] ++ Q) := by
  obtain ⟨hneR, hchR, hwrapR⟩ := h
  have hP_ch : P.IsChain R := (List.isChain_append.mp (List.isChain_append.mp hchR).1).1
  have hP_u : ∀ x ∈ P.getLast?, R x u := fun x hx ↦
    (List.isChain_append.mp (List.isChain_append.mp hchR).1).2.2 x hx u (by simp)
  have hQ_ch : (w :: Q).IsChain R := (List.isChain_append.mp hchR).2.1
  have hneS : P ++ [u, w] ++ Q ≠ [] := by simp
  refine ⟨hneS, ?_, ?_⟩
  · have h1 : (P ++ [u]).IsChain R :=
      List.isChain_append.mpr ⟨hP_ch, List.isChain_singleton u, fun x hx y hy ↦ by
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy; exact hP_u x hx⟩
    have hnePu : P ++ [u] ≠ [] := List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil u [])
    have h2 : ((P ++ [u]) ++ (w :: Q)).IsChain R :=
      List.isChain_append.mpr ⟨h1, hQ_ch, fun x hx y hy ↦ by
        rw [List.getLast?_eq_some_getLast hnePu,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil u []), List.getLast_singleton,
          Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy; exact huw⟩
    simpa [List.append_assoc] using h2
  · have hhd_eq : (P ++ [u, w] ++ Q).head hneS = (P ++ (u :: M) ++ (w :: Q)).head hneR := by
      cases P <;> rfl
    have hgl_eq : (P ++ [u, w] ++ Q).getLast hneS = (P ++ (u :: M) ++ (w :: Q)).getLast hneR := by
      have h1 : P ++ [u, w] ++ Q = (P ++ [u]) ++ (w :: Q) := by simp [List.append_assoc]
      rw [List.getLast_congr hneS (by simp) h1,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil w Q),
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil w Q)]
    rw [hhd_eq, hgl_eq]; exact hwrapR

private def CoveredBySubtree {V I : Type*} (X : I → Set V) (F : Set I) (L : List V) : Prop :=
  IsCyclicChain (fun u v ↦ ∃ t ∈ F, u ∈ X t ∧ v ∈ X t) L

private lemma coveredBySubtree_mem {V I : Type*} {X : I → Set V} {F : Set I}
    {L : List V} (h : CoveredBySubtree X F L) {v : V} (hv : v ∈ L) :
    ∃ t ∈ F, v ∈ X t := by
  obtain ⟨hne, hch, t₀, ht₀, hhd, _⟩ := h
  rcases L with _ | ⟨a, rest⟩
  · exact (hne rfl).elim
  · rcases List.mem_cons.mp hv with rfl | hrest
    · exact ⟨t₀, ht₀, hhd⟩
    · have htail : ∀ (x : V) (xs : List V),
          (x :: xs).IsChain (fun u w ↦ ∃ t ∈ F, u ∈ X t ∧ w ∈ X t) → v ∈ xs →
          ∃ t ∈ F, v ∈ X t := by
        intro x xs
        induction xs generalizing x with
        | nil => intro _ hmem; exact (List.not_mem_nil hmem).elim
        | cons b bs ih =>
          intro hc hmem
          obtain ⟨⟨t, ht, _, hb⟩, hbs⟩ := List.isChain_cons_cons.mp hc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact ⟨t, ht, hb⟩
          · exact ih b hbs hmem'
      exact htail a rest hch hrest

private lemma exists_finite_cover_chain {V I : Type*} {H : SimpleGraph V} {X : I → Set V}
    (hstep : ∀ {u v : V}, H.WalkStep u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) :
    ∀ L : List V, L.IsChain H.WalkStep →
      ∃ S : Set I, S.Finite ∧ L.IsChain (fun u v ↦ ∃ t ∈ S, u ∈ X t ∧ v ∈ X t)
  | [], _ => ⟨∅, Set.finite_empty, .nil⟩
  | [a], _ => ⟨∅, Set.finite_empty, List.isChain_singleton a⟩
  | a :: b :: bs, hch => by
    obtain ⟨hab, hbs⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨t, hat, hbt⟩ := hstep hab
    obtain ⟨S, hSfin, hS⟩ := exists_finite_cover_chain hstep (b :: bs) hbs
    refine ⟨insert t S, hSfin.insert t, List.isChain_cons_cons.mpr
      ⟨⟨t, Set.mem_insert t S, hat, hbt⟩, hS.imp fun _ _ ⟨s, hs, hu, hv⟩ ↦
        ⟨s, Set.mem_insert_of_mem t hs, hu, hv⟩⟩⟩

/-- Leaf-peeling theorem: every closed walk of `adhesionSupergraph G T X` is generated from the
closed walks supported in individual bags `adhesionTorso G T X t`. -/
theorem IsTreeDecomposition.generatesClosedWalks_adhesionSupergraph {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) :
    let H := SimpleGraph.adhesionSupergraph G T X
    let 𝒲 := ⋃ t : I, (List.map Subtype.val) '' (adhesionTorso G T X t).closedSeqWalks
    H.GeneratesClosedWalks 𝒲 H.closedSeqWalks := by
  classical
  intro H 𝒲
  have hTD_H : H.IsTreeDecomposition T X := hTD.adhesionSupergraph
  have hmem_bag : ∀ {t : I} {L : List V}, H.IsClosedSeqWalk L → (∀ v ∈ L, v ∈ X t) →
      H.ClosedWalkGenerated 𝒲 L := by
    intro t L hcl hall
    let L' : List (X t) := L.pmap (fun w hw ↦ ⟨w, hw⟩) hall
    have hmap : L'.map Subtype.val = L := by simp [L', List.map_pmap]
    have hcl' : (adhesionTorso G T X t).IsClosedSeqWalk L' := by
      obtain ⟨hne, hch, hlast⟩ := hcl
      have hne' : L' ≠ [] := fun h0 ↦ hne (by simpa [h0] using hmap.symm)
      refine ⟨hne', ?_, ?_⟩
      · have hch' : (L'.map Subtype.val).IsChain H.WalkStep := hmap.symm ▸ hch
        rw [List.isChain_map] at hch'
        exact hch'.imp fun _ _ hs ↦ hs.elim (fun h ↦ .inl (Subtype.ext h)) .inr
      · have hh : (L'.head hne').val = L.head hne := by
          have := congrArg List.head? hmap
          rw [List.head?_map, List.head?_eq_some_head hne', List.head?_eq_some_head hne] at this
          simpa using this
        have hl : (L'.getLast hne').val = L.getLast hne := by
          have := congrArg List.getLast? hmap
          rw [List.getLast?_map, List.getLast?_eq_some_getLast hne',
            List.getLast?_eq_some_getLast hne] at this
          simpa using this
        rw [← hh, ← hl] at hlast
        exact hlast.elim (fun h ↦ .inl (Subtype.ext h)) .inr
    exact .base (Set.mem_iUnion.mpr ⟨t, L', hcl', hmap⟩) hcl
  suffices hsub : ∀ (n : ℕ) (F : Set I), F.Finite → (T.induce F).IsTree → F.ncard = n →
      ∀ L : List V, H.IsClosedSeqWalk L → CoveredBySubtree X F L →
        H.ClosedWalkGenerated 𝒲 L by
    intro L hcl
    have hstep_bag : ∀ {u v : V}, H.WalkStep u v → ∃ t : I, u ∈ X t ∧ v ∈ X t := by
      intro u v hs
      rcases hs with rfl | hadj
      · obtain ⟨t, ht⟩ := hTD_H.exists_mem_of_vertex u; exact ⟨t, ht, ht⟩
      · exact hTD_H.exists_bag_of_adj hadj
    obtain ⟨hne, hch, hwrap⟩ := hcl
    obtain ⟨S₁, hS₁fin, hS₁ch⟩ := exists_finite_cover_chain hstep_bag L hch
    obtain ⟨t₀, hhd₀, hgl₀⟩ := hstep_bag hwrap
    obtain ⟨F, hSF, hFfin, hTF⟩ :=
      hTD.isTree.exists_finite_subtree_superset (hS₁fin.insert t₀) ⟨t₀, Set.mem_insert t₀ S₁⟩
    have hcov : CoveredBySubtree X F L :=
      ⟨hne, hS₁ch.imp fun _ _ ⟨t, ht, hu, hv⟩ ↦ ⟨t, hSF (Set.mem_insert_of_mem t₀ ht), hu, hv⟩,
        t₀, hSF (Set.mem_insert t₀ S₁), hhd₀, hgl₀⟩
    exact hsub F.ncard F hFfin hTF rfl L ⟨hne, hch, hwrap⟩ hcov
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hFfin hTF hFcard L hcl hcov
    by_cases h2 : 2 ≤ F.ncard
    · obtain ⟨ℓ, p, hℓF, hpF', hpℓ, _, hTF', hcard', hside⟩ :=
        hTD.isTree.exists_leaf_of_finite_two_le hFfin hTF h2
      let F' : Set I := F \ {ℓ}
      let A : Set V := ⋃ t ∈ F', X t
      let B : Set V := X ℓ
      have hAB_inter : A ∩ B = X p ∩ X ℓ := by
        ext v
        constructor
        · rintro ⟨hvA, hvB⟩
          rcases Set.mem_iUnion₂.mp hvA with ⟨t, htF', hvt⟩
          rw [← hTD.edgeSep_inter_eq hpℓ]
          exact ⟨Set.mem_biUnion (hside htF') hvt, Set.mem_biUnion (self_mem_treeSide T ℓ p) hvB⟩
        · rintro ⟨hvp, hvℓ⟩
          exact ⟨Set.mem_biUnion hpF' hvp, hvℓ⟩
      have hAB_step : ∀ {u w : V}, u ∈ A ∩ B → w ∈ A ∩ B → H.WalkStep u w := by
        intro u w hu hw
        rw [hAB_inter] at hu hw
        by_cases heq : u = w
        · exact .inl heq
        · exact .inr (.inr ⟨heq, p, ℓ, hpℓ, hu, hw⟩)
      suffices hinner : ∀ (m : ℕ) (W : List V),
          (W.filter (fun v ↦ decide (v ∉ A))).length = m →
          H.IsClosedSeqWalk W → CoveredBySubtree X F W → H.ClosedWalkGenerated 𝒲 W from
        hinner _ L rfl hcl hcov
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro W hm hWcl hWcov
        by_cases hallB : ∀ v ∈ W, v ∈ B
        · exact hmem_bag hWcl hallB
        · by_cases hallA : ∀ v ∈ W, v ∈ A
          · have hcov' : CoveredBySubtree X F' W := by
              obtain ⟨hneW, hchW, t₀, ht₀, hhdW, hglW⟩ := hWcov
              have hstep_F' : ∀ {u v : V}, (∃ t ∈ F, u ∈ X t ∧ v ∈ X t) →
                  u ∈ A → v ∈ A → ∃ t ∈ F', u ∈ X t ∧ v ∈ X t := by
                rintro u v ⟨t, htF, hut, hvt⟩ huA hvA
                by_cases htℓ : t = ℓ
                · have huB : u ∈ B := by simpa [B, ← htℓ] using hut
                  have hvB : v ∈ B := by simpa [B, ← htℓ] using hvt
                  have hu_in : u ∈ X p ∩ X ℓ := hAB_inter ▸ ⟨huA, huB⟩
                  have hv_in : v ∈ X p ∩ X ℓ := hAB_inter ▸ ⟨hvA, hvB⟩
                  exact ⟨p, hpF', hu_in.1, hv_in.1⟩
                · exact ⟨t, ⟨htF, htℓ⟩, hut, hvt⟩
              have hch_upgrade : ∀ (U : List V),
                  U.IsChain (fun u v ↦ ∃ t ∈ F, u ∈ X t ∧ v ∈ X t) → (∀ v ∈ U, v ∈ A) →
                  U.IsChain (fun u v ↦ ∃ t ∈ F', u ∈ X t ∧ v ∈ X t) := by
                intro U
                induction U with
                | nil => intro _ _; exact .nil
                | cons a rest ihr =>
                  intro hc hU
                  cases rest with
                  | nil => exact List.isChain_singleton a
                  | cons b bs =>
                    obtain ⟨hab, hbs⟩ := List.isChain_cons_cons.mp hc
                    exact List.isChain_cons_cons.mpr ⟨hstep_F' hab (hU a (by simp))
                      (hU b (by simp)), ihr hbs fun v hv ↦ hU v (List.mem_cons_of_mem a hv)⟩
              exact ⟨hneW, hch_upgrade W hchW hallA, hstep_F' ⟨t₀, ht₀, hhdW, hglW⟩
                (hallA _ (List.head_mem hneW)) (hallA _ (List.getLast_mem hneW))⟩
            have hlt : F'.ncard < n := by change (F \ {ℓ}).ncard < n; omega
            exact ih F'.ncard hlt F' (hFfin.subset Set.sdiff_subset) hTF' rfl W hWcl hcov'
          · push Not at hallB hallA
            obtain ⟨a, haW, ha_notB⟩ := hallB
            obtain ⟨b, hbW, hb_notA⟩ := hallA
            obtain ⟨W₁, W₂, hW_eq⟩ := List.append_of_mem haW
            let Wrot : List V := a :: (W₂ ++ W₁)
            have hWrot_def : Wrot = (a :: W₂) ++ W₁ := rfl
            have hWrot_cl : H.IsClosedSeqWalk Wrot := (hW_eq ▸ hWcl).append_comm
            have hWrot_cov : CoveredBySubtree X F Wrot := by
              rw [hWrot_def]
              exact isCyclicChain_append_comm (fun _ _ ⟨t, ht, hu, hv⟩ ↦ ⟨t, ht, hv, hu⟩)
                (hW_eq ▸ hWcov)
            have haA : a ∈ A := by
              obtain ⟨t, htF, hat⟩ := coveredBySubtree_mem hWcov haW
              have htℓ : t ≠ ℓ := fun h ↦ ha_notB (by simpa [B, ← h] using hat)
              exact Set.mem_biUnion ⟨htF, htℓ⟩ hat
            have hb_tail : ∃ z ∈ W₂ ++ W₁, z ∉ A := by
              have hb_rot : b ∈ a :: (W₂ ++ W₁) := by
                have : b ∈ W₁ ++ a :: W₂ := hW_eq ▸ hbW
                rcases List.mem_append.mp this with h1 | h2
                · exact List.mem_cons_of_mem a (List.mem_append_right W₂ h1)
                · rcases List.mem_cons.mp h2 with rfl | h2'
                  · exact (hb_notA haA).elim
                  · exact List.mem_cons_of_mem a (List.mem_append_left W₁ h2')
              rcases List.mem_cons.mp hb_rot with rfl | htl
              · exact (hb_notA haA).elim
              · exact ⟨b, htl, hb_notA⟩
            have hlast_A : (a :: (W₂ ++ W₁)).getLast (List.cons_ne_nil _ _) ∈ A := by
              obtain ⟨_, _, t₀, ht₀, hhd₀, hgl₀⟩ := hWrot_cov
              have hhd_a : a ∈ X t₀ := hhd₀
              have htℓ : t₀ ≠ ℓ := fun h ↦ ha_notB (by simpa [B, ← h] using hhd_a)
              exact Set.mem_biUnion ⟨ht₀, htℓ⟩ hgl₀
            obtain ⟨P, u, M, w, Q, hWrot_eq, huA, hwA, hMne, hMout⟩ :=
              split_excursion A a (W₂ ++ W₁) haA hb_tail hlast_A
            have hWrot_eq' : Wrot = P ++ (u :: M) ++ (w :: Q) := hWrot_eq
            have hM_inB : ∀ z ∈ M, z ∈ B := by
              intro z hz
              have hz_rot : z ∈ Wrot := by rw [hWrot_eq']; simp [hz]
              obtain ⟨t, htF, hzt⟩ := coveredBySubtree_mem hWrot_cov hz_rot
              by_cases htℓ : t = ℓ
              · simpa [B, ← htℓ] using hzt
              · exact (hMout z hz (Set.mem_biUnion ⟨htF, htℓ⟩ hzt)).elim
            have huB : u ∈ B := by
              rcases hMeq : M with _ | ⟨m₁, ms⟩
              · exact (hMne hMeq).elim
              · have hch_rot := hWrot_cov.2.1
                rw [hWrot_eq', hMeq] at hch_rot
                have h3 := (List.isChain_append.mp (List.isChain_append.mp hch_rot).1).2.1
                obtain ⟨t, htF, hut, hm₁t⟩ := (List.isChain_cons_cons.mp h3).1
                by_cases htℓ : t = ℓ
                · simpa [B, ← htℓ] using hut
                · exact (hMout m₁ (by rw [hMeq]; exact List.mem_cons_self)
                    (Set.mem_biUnion ⟨htF, htℓ⟩ hm₁t)).elim
            have hwB : w ∈ B := by
              have hch_rot := hWrot_cov.2.1
              rw [hWrot_eq'] at hch_rot
              have hjoin := (List.isChain_append.mp hch_rot).2.2
              have hne_L : P ++ (u :: M) ≠ [] := by simp
              have hgl : (P ++ (u :: M)).getLast hne_L = M.getLast hMne := by
                rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil u M),
                  List.getLast_cons hMne]
              obtain ⟨t, htF, hmt, hwt⟩ := hjoin (M.getLast hMne)
                (by rw [← hgl, List.getLast?_eq_some_getLast hne_L]; rfl) w (by simp)
              by_cases htℓ : t = ℓ
              · simpa [B, ← htℓ] using hwt
              · exact (hMout _ (List.getLast_mem hMne) (Set.mem_biUnion ⟨htF, htℓ⟩ hmt)).elim
            have hC_cl : H.IsClosedSeqWalk (u :: M ++ [w]) := by
              have hch_rot := hWrot_cl.2.1
              rw [hWrot_eq'] at hch_rot
              have hch1 : (u :: M).IsChain H.WalkStep :=
                (List.isChain_append.mp (List.isChain_append.mp hch_rot).1).2.1
              have hjoin := (List.isChain_append.mp hch_rot).2.2
              have hne_L : P ++ (u :: M) ≠ [] := by simp
              have hgl : (P ++ (u :: M)).getLast hne_L = M.getLast hMne := by
                rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil u M),
                  List.getLast_cons hMne]
              have hmw : H.WalkStep (M.getLast hMne) w := hjoin (M.getLast hMne)
                (by rw [← hgl, List.getLast?_eq_some_getLast hne_L]; rfl) w (by simp)
              refine ⟨List.cons_ne_nil _ _,
                List.isChain_append.mpr ⟨hch1, List.isChain_singleton w, fun x hx y hy ↦ by
                  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u M), List.getLast_cons hMne,
                    Option.mem_def, Option.some.injEq] at hx
                  rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                  subst hx; subst hy; exact hmw⟩, ?_⟩
              simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil w []),
                List.getLast_singleton]
              exact hAB_step ⟨huA, huB⟩ ⟨hwA, hwB⟩
            have hC_gen : H.ClosedWalkGenerated 𝒲 (u :: M ++ [w]) := by
              refine hmem_bag (t := ℓ) hC_cl fun z hz ↦ ?_
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact huB
              · rcases List.mem_append.mp hz' with hzM | hzw
                · exact hM_inB z hzM
                · exact (List.mem_singleton.mp hzw) ▸ hwB
            let Wshort : List V := P ++ [u, w] ++ Q
            have hWshort_cl : H.IsClosedSeqWalk Wshort :=
              isCyclicChain_shortcut (hWrot_eq' ▸ hWrot_cl) (hAB_step ⟨huA, huB⟩ ⟨hwA, hwB⟩)
            have hWshort_cov : CoveredBySubtree X F Wshort :=
              isCyclicChain_shortcut (hWrot_eq' ▸ hWrot_cov) ⟨ℓ, hℓF, huB, hwB⟩
            have hcnt_lt : (Wshort.filter (fun v ↦ decide (v ∉ A))).length < m := by
              have hrot_cnt : (Wrot.filter (fun v ↦ decide (v ∉ A))).length = m := by
                have h1 : (W.filter (fun v ↦ decide (v ∉ A))).length =
                    ((a :: W₂).filter (fun v ↦ decide (v ∉ A))).length +
                    (W₁.filter (fun v ↦ decide (v ∉ A))).length := by
                  rw [hW_eq, List.filter_append, List.length_append, Nat.add_comm]
                rw [← hm, h1, ← List.length_append, ← List.filter_append, ← hWrot_def]
              have hM_cnt : 0 < (M.filter (fun v ↦ decide (v ∉ A))).length := by
                rcases M with _ | ⟨m₁, ms⟩
                · exact (hMne rfl).elim
                · have hm₁ : decide (m₁ ∉ A) = true := decide_eq_true (hMout m₁ (by simp))
                  simp only [List.filter_cons, hm₁, ↓reduceIte, List.length_cons]
                  omega
              have huF : decide (u ∉ A) = false := decide_eq_false (not_not.mpr huA)
              have hwF : decide (w ∉ A) = false := decide_eq_false (not_not.mpr hwA)
              rw [← hrot_cnt, hWrot_eq']
              simp only [Wshort, List.filter_append, List.filter_cons, List.filter_nil,
                huF, hwF, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil]
              omega
            have hWshort_gen : H.ClosedWalkGenerated 𝒲 Wshort :=
              ihm _ hcnt_lt Wshort rfl hWshort_cl hWshort_cov
            have hWrot_gen : H.ClosedWalkGenerated 𝒲 Wrot := by
              have hrep := ClosedWalkGenerated.replace_step_by_path hWshort_gen hC_gen
              rw [hWrot_eq']
              simpa [List.append_assoc] using hrep
            rw [hW_eq]
            exact hWrot_gen.append_comm
    · obtain ⟨t₀, ht₀, _⟩ := coveredBySubtree_mem hcov (List.head_mem hcl.1)
      have hsub_sing : F ⊆ {t₀} := by
        intro t ht
        by_contra hne
        have hpair : ({t₀, t} : Set I) ⊆ F := by rintro z (rfl | rfl) <;> assumption
        have hcard2 : 2 ≤ F.ncard := by
          have := Set.ncard_le_ncard hpair hFfin
          rwa [Set.ncard_pair (Ne.symm hne)] at this
        exact h2 hcard2
      refine hmem_bag (t := t₀) hcl fun v hv ↦ ?_
      obtain ⟨t, htF, hvt⟩ := coveredBySubtree_mem hcov hv
      exact (Set.mem_singleton_iff.mp (hsub_sing htF)) ▸ hvt

/-! ### Bounded Closed-Walk Lifting from Adhesion Torsos to `G` -/

/-- Build a symmetric `WalkRealization` from `adhesionSupergraph G T X` into `G` when `G` is
connected and adhesion pairs have uniformly bounded `G`-distance `≤ D`. -/
private noncomputable def adhesionWalkRealization {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (D : ℕ)
    (hdist : ∀ u v : V, (adhesionSupergraph G T X).Adj u v →
      ∃ p : G.Walk u v, p.length ≤ D) :
    WalkRealization (adhesionSupergraph G T X) G := by
  classical
  let midOf {u v : V} (p : G.Walk u v) : List V := p.support.tail.dropLast
  have hmid_chain : ∀ {u v : V} (p : G.Walk u v), u ≠ v →
      (u :: midOf p ++ [v]).IsChain G.WalkStep := by
    intro u v p hne_uv
    have hsupp_eq : u :: midOf p ++ [v] = p.support := by
      cases p with
      | nil => exact (hne_uv rfl).elim
      | @cons _ w _ huw q =>
        simp only [midOf, Walk.support_cons, List.tail_cons, List.cons_append]
        congr 1
        have hne : q.support ≠ [] := Walk.support_ne_nil q
        calc q.support.dropLast ++ [v]
            = q.support.dropLast ++ [q.support.getLast hne] := by rw [Walk.getLast_support q]
          _ = q.support := List.dropLast_append_getLast hne
    rw [hsupp_eq]
    exact (Walk.isChain_adj_support p).imp fun _ _ h ↦ .inr h
  have hmid_len : ∀ {u v : V} (p : G.Walk u v), (midOf p).length ≤ p.length := by
    intro u v p
    simp only [midOf, List.length_dropLast, List.length_tail, Walk.length_support]
    omega
  let rep (e : Sym2 V) : V × V := Quot.out e
  have hrep_eq : ∀ e : Sym2 V, s((rep e).1, (rep e).2) = e := fun e ↦ Quot.out_eq e
  let edgeMid (e : Sym2 V) : List V :=
    if h : (adhesionSupergraph G T X).Adj (rep e).1 (rep e).2 then
      midOf (hdist (rep e).1 (rep e).2 h).choose
    else []
  let rawMid (u v : V) : List V :=
    if (adhesionSupergraph G T X).Adj u v then
      if G.Adj u v then []
      else if u = (rep s(u, v)).1 then edgeMid s(u, v) else (edgeMid s(u, v)).reverse
    else []
  refine
    { toFun := id
      mid := rawMid
      bound := D
      mid_self := fun x ↦ by simp [rawMid]
      mid_symm := fun x y ↦ ?_
      isChain_mid := fun {x y} hs ↦ ?_
      length_mid_le := fun {x y} hs ↦ ?_ }
  · dsimp only [rawMid]
    by_cases h : (adhesionSupergraph G T X).Adj x y
    · have h' : (adhesionSupergraph G T X).Adj y x := h.symm
      by_cases hG : G.Adj x y
      · simp only [h, h', hG, hG.symm, ↓reduceIte, List.reverse_nil]
      · have hG' : ¬ G.Adj y x := fun hh ↦ hG hh.symm
        have hswap : s(y, x) = s(x, y) := Sym2.eq_swap
        simp only [h, h', hG, hG', ↓reduceIte, hswap]
        rcases Sym2.eq_iff.mp (hrep_eq s(x, y)) with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hyne : y ≠ (rep s(x, y)).1 := by rw [h1]; exact h.ne.symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hyne),
            ite_eq_left_of_eq_true _ _ (eq_true h1.symm)]
        · have hxne : x ≠ (rep s(x, y)).1 := by rw [h1]; exact h.ne
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1.symm),
            ite_eq_right_of_eq_false _ _ (eq_false hxne),
            List.reverse_reverse]
    · have h' : ¬ (adhesionSupergraph G T X).Adj y x := fun hh ↦ h hh.symm
      simp only [h, h', ↓reduceIte, List.reverse_nil]
  · rcases hs with rfl | hadj
    · simp [rawMid]
    · dsimp only [rawMid]
      by_cases hG : G.Adj x y
      · simp only [hadj, hG, ↓reduceIte]
        exact List.isChain_cons_cons.mpr ⟨.inr hG, List.isChain_singleton y⟩
      · simp only [hadj, hG, ↓reduceIte]
        have hab_eq := Sym2.eq_iff.mp (hrep_eq s(x, y))
        have hadj_ab : (adhesionSupergraph G T X).Adj (rep s(x, y)).1 (rep s(x, y)).2 := by
          rcases hab_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hadj
          · rw [h1, h2]; exact hadj.symm
        have hch_p : ((rep s(x, y)).1 :: edgeMid s(x, y) ++ [(rep s(x, y)).2]).IsChain
            G.WalkStep := by
          have h1 : edgeMid s(x, y) = midOf (hdist _ _ hadj_ab).choose := by
            simp only [edgeMid, hadj_ab, ↓reduceDIte]
          rw [h1]
          exact hmid_chain _ hadj_ab.ne
        split_ifs with hxab
        · rcases hab_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hch_p; exact hch_p
          · exact (hadj.ne (hxab.trans h1)).elim
        · rcases hab_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hxab h1.symm).elim
          · have hrev := List.isChain_reverse.mpr hch_p
            have heq : ((rep s(x, y)).1 :: edgeMid s(x, y) ++ [(rep s(x, y)).2]).reverse =
                (rep s(x, y)).2 :: (edgeMid s(x, y)).reverse ++ [(rep s(x, y)).1] := by simp
            rw [heq] at hrev
            have hrev' := hrev.imp fun _ _ h ↦ h.symm
            rw [h1, h2] at hrev'; exact hrev'
  · rcases hs with rfl | hadj
    · simp [rawMid]
    · dsimp only [rawMid]
      by_cases hG : G.Adj x y
      · simp only [hadj, hG, ↓reduceIte, List.length_nil, Nat.zero_le]
      · simp only [hadj, hG, ↓reduceIte]
        have hadj_ab : (adhesionSupergraph G T X).Adj (rep s(x, y)).1 (rep s(x, y)).2 := by
          rcases Sym2.eq_iff.mp (hrep_eq s(x, y)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hadj
          · rw [h1, h2]; exact hadj.symm
        have hle : (edgeMid s(x, y)).length ≤ D := by
          simp only [edgeMid, hadj_ab, ↓reduceDIte]
          exact (hmid_len _).trans (hdist _ _ hadj_ab).choose_spec
        split_ifs
        · exact hle
        · simpa using hle

/-- Main adhesion-torso lifting theorem: if `G` is connected and quasi-transitive, `(T, X)` is a
canonical tree decomposition with finite bag fibers, finite adhesions, and nonempty bags, and every
adhesion torso `adhesionTorso G T X t` has a bounded-length closed-walk generator, then `G` has a
bounded-length closed-walk generator. -/
theorem IsCanonicalTreeDecomposition.hasBoundedClosedWalkGenerator_of_adhesionTorso
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive)
    (hcan : G.IsCanonicalTreeDecomposition T X)
    (hfinFiber : ∀ v : V, {s : I | v ∈ X s}.Finite)
    (hfinAdh : ∀ ⦃a c : I⦄, T.Adj a c → (X a ∩ X c).Finite)
    (hneBag : ∀ t : I, (X t).Nonempty)
    (htorso : ∀ t : I, (adhesionTorso G T X t).HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator := by
  classical
  obtain ⟨hTD, act, hiso, hequiv⟩ := hcan
  let _ : MulAction (G ≃g G) I := act
  have : T.IsIsometricAction (G ≃g G) := hiso
  have hfinI : Finite (MulAction.orbitRel.Quotient (G ≃g G) I) :=
    IsCanonicalTreeDecomposition.finite_bag_orbits hqt hequiv hfinFiber hneBag
  let bagReps : Set I := Set.range (fun q : MulAction.orbitRel.Quotient (G ≃g G) I ↦ Quotient.out q)
  have hbagRepsFin : bagReps.Finite := Set.finite_range _
  choose N_of hN_of using htorso
  let N : ℕ := (hbagRepsFin.toFinset.image N_of).sup id
  have hN_all : ∀ t : I,
      (adhesionTorso G T X t).GeneratesClosedWalks
        {L ∈ (adhesionTorso G T X t).closedSeqWalks | L.length ≤ N}
        (adhesionTorso G T X t).closedSeqWalks := by
    intro t
    let q : MulAction.orbitRel.Quotient (G ≃g G) I := ⟦t⟧
    let r : I := Quotient.out q
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q).symm
    have hgr : g • r = t := hg
    let e : adhesionTorso G T X r ≃g adhesionTorso G T X t :=
      hgr ▸ IsCanonicalTreeDecomposition.adhesionTorsoIso hequiv g r
    have hNr_le : N_of r ≤ N :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr
        ⟨r, hbagRepsFin.mem_toFinset.mpr ⟨q, rfl⟩, rfl⟩)
    intro L hL
    have hpre : (adhesionTorso G T X r).IsClosedSeqWalk (L.map e.symm) :=
      e.symm.isClosedSeqWalk_map hL
    have hgen := e.closedWalkGenerated_map (hN_of r hpre)
    have hid : (L.map e.symm).map e = L := by rw [List.map_map]; simp [Function.comp_def]
    rw [hid] at hgen
    refine hgen.mono ?_
    rintro _ ⟨M, ⟨hMcl, hMlen⟩, rfl⟩
    exact ⟨e.isClosedSeqWalk_map hMcl, by simpa using le_trans hMlen hNr_le⟩
  obtain ⟨F₀, hF₀fin, _, hF₀orb⟩ :=
    IsCanonicalTreeDecomposition.finite_adhesion_pair_orbits hqt hequiv hfinFiber hfinAdh
  have hwalk_ex : ∀ p : V × V, ∃ w : G.Walk p.1 p.2, True :=
    fun p ↦ let ⟨w⟩ := hconn.preconnected p.1 p.2; ⟨w, trivial⟩
  choose wOf _ using hwalk_ex
  let D : ℕ := max 1 ((hF₀fin.toFinset.image (fun p ↦ (wOf p).length)).sup id)
  have hdist : ∀ u v : V, (adhesionSupergraph G T X).Adj u v →
      ∃ p : G.Walk u v, p.length ≤ D := by
    intro u v hadj
    rcases hadj with hG | ⟨_, a, c, hac, hu, hv⟩
    · exact ⟨hG.toWalk, by simp [D]⟩
    · obtain ⟨g, hgF₀⟩ := hF₀orb (u, v) ⟨a, c, hac, hu, hv⟩
      let w0 : G.Walk (g u) (g v) := wOf (g u, g v)
      let w : G.Walk u v := (w0.map g.symm.toHom).copy (g.symm_apply_apply u) (g.symm_apply_apply v)
      refine ⟨w, ?_⟩
      have hlen : w.length = w0.length := by simp [w]
      rw [hlen]
      exact le_trans (Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨(g u, g v), hF₀fin.mem_toFinset.mpr hgF₀, rfl⟩)) (le_max_right 1 _)
  let H := SimpleGraph.adhesionSupergraph G T X
  let ρ : WalkRealization H G := adhesionWalkRealization D hdist
  have hHgen_N : H.GeneratesClosedWalks {L ∈ H.closedSeqWalks | L.length ≤ N} H.closedSeqWalks := by
    refine GeneratesClosedWalks.trans ?_ hTD.generatesClosedWalks_adhesionSupergraph
    rintro _ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨t, M, hMcl, rfl⟩
    refine ((hN_all t hMcl).map_induce).mono ?_
    rintro _ ⟨M₀, ⟨hM₀cl, hM₀len⟩, rfl⟩
    refine ⟨?_, by simpa using hM₀len⟩
    obtain ⟨hneM, hcM, hlM⟩ := hM₀cl
    refine ⟨List.map_eq_nil_iff.not.mpr hneM,
      (List.isChain_map Subtype.val).mpr
        (hcM.imp fun _ _ hs ↦ hs.elim (fun h ↦ .inl (congrArg Subtype.val h)) .inr), ?_⟩
    rw [List.head_map, List.getLast_map]
    exact hlM.elim (fun h ↦ .inl (congrArg Subtype.val h)) .inr
  have hmid_G : ∀ {u v : V}, G.WalkStep u v → ρ.mid u v = [] := by
    intro u v hs
    rcases hs with rfl | hG
    · exact ρ.mid_self u
    · change (if H.Adj u v then if G.Adj u v then [] else _ else []) = []
      have hH : H.Adj u v := .inl hG
      simp [hH, hG]
  have hreal_chain_G : ∀ (L : List V) (hL : L ≠ []) (z : V),
      L.IsChain G.WalkStep → G.WalkStep (L.getLast hL) z → ρ.realizeChain L z = L := by
    intro L
    induction L with
    | nil => intro hL; exact (hL rfl).elim
    | cons x rest ih =>
      intro hL z hch hlast
      cases rest with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        rw [WalkRealization.realizeChain_singleton, hmid_G hlast]
        rfl
      | cons y ys =>
        obtain ⟨hxy, hys⟩ := List.isChain_cons_cons.mp hch
        rw [WalkRealization.realizeChain_cons_cons, hmid_G hxy,
          ih (List.cons_ne_nil y ys) z hys (by simpa using hlast)]
        rfl
  have hreal_G : ∀ {L : List V}, G.IsClosedSeqWalk L → ρ.realize L = L := by
    intro L hcl
    rcases L with _ | ⟨x, rest⟩
    · exact (hcl.1 rfl).elim
    · exact hreal_chain_G (x :: rest) hcl.1 x hcl.2.1 hcl.2.2.symm
  refine ⟨N * (D + 1), fun L hL ↦ ?_⟩
  have hLH : H.IsClosedSeqWalk L := by
    obtain ⟨hne, hch, hwrap⟩ := hL
    exact ⟨hne, hch.imp fun _ _ hs ↦ hs.elim .inl (fun h ↦ .inr (.inl h)),
      hwrap.elim .inl (fun h ↦ .inr (.inl h))⟩
  have hgenG := ρ.closedWalkGenerated (hHgen_N hLH)
  rw [hreal_G hL] at hgenG
  refine hgenG.mono ?_
  rintro _ ⟨M, ⟨⟨hMcl, hMlen⟩, _⟩, rfl⟩
  exact ⟨ρ.realize_isClosedSeqWalk hMcl,
    le_trans (ρ.length_realize_le hMcl) (Nat.mul_le_mul_right (D + 1) hMlen)⟩

end AdhesionTorso

end SimpleGraph
