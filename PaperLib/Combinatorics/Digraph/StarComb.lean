module

public import PaperLib.Combinatorics.Digraph.OrientedTree

/-!
# The Directed Star-Comb Lemma

This module proves the Directed Star-Comb Lemma and its converse dual on `Digraph V` for
arbitrary universe-polymorphic vertex types, building on
`PaperLib.Combinatorics.Digraph.OrientedTree`:

- **`Digraph.exists_outComb_or_subdividedOutStar`**: If `U` is an infinite set of vertices in a
  digraph `D` such that every vertex in `U` is reachable from `x`, then `D` contains either an
  out-comb rooted at `x` with infinite tooth set `T ⊆ U`, or a subdivided infinite out-star with
  center `c` and infinite leaf set `L ⊆ U`.
- **`Digraph.exists_inComb_or_subdividedInStar`**: The converse dual statement obtained by arc
  reversal (`D.reverse`).

## References

* Matthias Hamann, Karl Heuer, *An End Degree for Digraphs*, arXiv:2412.01514 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation Set

namespace Digraph

section StarCombHelpers
variable {V : Type*} {D : Digraph V}

private lemma paramDipath_startVertex_eq (p : ParamDipath D) : p.startVertex = p.toFun 0 := rfl

private lemma paramDipath_endVertex_eq (p : ParamDipath D) :
    p.endVertex = p.toFun (Fin.last p.len) := rfl

private lemma reflTransGen_mono {r p : V → V → Prop} (h : ∀ ⦃a b⦄, r a b → p a b)
    {a b : V} (hab : ReflTransGen r a b) : ReflTransGen p a b := by
  induction hab with | refl => exact .refl | tail _ hbc ih => exact ih.tail (h hbc)

private lemma transGen_of_step_reflTransGen {r : V → V → Prop} {a b c : V}
    (hab : r a b) (hbc : ReflTransGen r b c) : TransGen r a c := by
  induction hbc with
  | refl => exact .single hab
  | tail _ hcd ih => exact Relation.TransGen.tail ih hcd

private lemma paramDipath_reflTransGen (p : ParamDipath D) {a b : Fin (p.len + 1)} (hab : a ≤ b) :
    ReflTransGen p.toSubgraph.Adj (p.toFun a) (p.toFun b) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
  induction d generalizing b with
  | zero => have heq : a = b := Fin.ext (by omega); subst heq; exact .refl
  | succ d ih =>
    let prev : Fin (p.len + 1) := ⟨a.val + d, by omega⟩
    have hstep : p.toSubgraph.Adj (p.toFun prev) (p.toFun b) :=
      ⟨⟨a.val + d, by omega⟩, rfl, congrArg p.toFun (Fin.ext (by dsimp; omega))⟩
    exact (ih (b := prev) (by change a.val ≤ a.val + d; omega) rfl).tail hstep

private def ParamDipath.drop (p : ParamDipath D) (k : Fin (p.len + 1)) : ParamDipath D where
  len := p.len - k.val
  toFun i := p.toFun ⟨k.val + i.val, by omega⟩
  injective' i j hij := by
    have := congrArg Fin.val (p.injective' hij); dsimp at this; exact Fin.ext (by omega)
  adj' i := by
    have hk : k.val ≤ p.len := Nat.lt_succ_iff.mp k.isLt; have hi : i.val < p.len - k.val := i.isLt
    have hstep := p.adj' ⟨k.val + i.val, by omega⟩
    congr 1

private lemma ParamDipath.drop_toSubgraph_le (p : ParamDipath D) (k : Fin (p.len + 1)) :
    (p.drop k).toSubgraph ≤ p.toSubgraph := by
  have hk : k.val ≤ p.len := Nat.lt_succ_iff.mp k.isLt
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have hi : i.val < p.len - k.val + 1 := i.isLt
    exact ⟨⟨k.val + i.val, by omega⟩, rfl⟩
  · rintro _ _ ⟨i, rfl, rfl⟩; have hi : i.val < p.len - k.val := i.isLt
    refine ⟨⟨k.val + i.val, by omega⟩, ?_, ?_⟩
    · exact congrArg p.toFun (Fin.ext (by change k.val + i.val = k.val + i.castSucc.val; simp))
    · exact congrArg p.toFun (Fin.ext (by change k.val + (i.val + 1) = k.val + i.succ.val; simp))

private lemma exists_tail_dipath_of_mem_notMem (p : ParamDipath D) {S : Set V}
    (h0 : p.startVertex ∈ S) (hend : p.endVertex ∉ S) :
    ∃ (k : Fin (p.len + 1)) (q : ParamDipath D),
      q = p.drop k ∧ k.val < p.len ∧ q.toSubgraph ≤ p.toSubgraph ∧
      q.startVertex ∈ S ∧ q.endVertex = p.endVertex ∧
      q.toSubgraph.verts ∩ S = {q.startVertex} ∧ q.toSubgraph.IsABDipath S {p.endVertex} := by
  classical
  let s : Finset (Fin (p.len + 1)) := Finset.univ.filter fun i ↦ p.toFun i ∈ S
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  let k := s.max' hs
  have hk_mem : p.toFun k ∈ S := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hk_lt : k.val < p.len := by
    have hne : k ≠ Fin.last p.len := fun h ↦ hend (by
      change p.toFun (Fin.last p.len) ∈ S; rw [← h]; exact hk_mem)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h ↦ hne (Fin.ext h))
  have hafter : ∀ i : Fin (p.len + 1), k < i → p.toFun i ∉ S := fun i hki hiS ↦
    not_lt_of_ge (Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩)) hki
  let q := p.drop k
  have hq_start : q.startVertex = p.toFun k :=
    congrArg p.toFun (Fin.ext (Nat.add_zero k.val))
  have hq_end : q.endVertex = p.endVertex := by
    rw [paramDipath_endVertex_eq, paramDipath_endVertex_eq]
    exact congrArg p.toFun (Fin.ext (by dsimp [q, ParamDipath.drop]; omega))
  have hq_notMem : ∀ i : Fin (q.len + 1), i ≠ 0 → q.toFun i ∉ S := by
    intro i hi0
    have hi_le : i.val ≤ p.len - k.val :=
      Nat.lt_succ_iff.mp (show i.val < (p.drop k).len + 1 from i.isLt)
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    exact hafter ⟨k.val + i.val, by omega⟩ (show k.val < k.val + i.val by omega)
  refine ⟨k, q, rfl, hk_lt, p.drop_toSubgraph_le k, hq_start ▸ hk_mem, hq_end, ?_, ?_⟩
  · ext v
    simp only [ParamDipath.toSubgraph_verts, mem_inter_iff, Set.mem_range, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, hq_start⟩, hq_start ▸ hk_mem⟩⟩
    rintro ⟨⟨i, rfl⟩, hvS⟩; by_cases hi0 : i = 0
    · subst hi0; exact hq_start.symm
    · exact (hq_notMem i hi0 hvS).elim
  · refine ⟨q, rfl, hq_start ▸ hk_mem, hq_end ▸ mem_singleton _, ?_⟩
    intro i hi0 hil; refine ⟨hq_notMem i hi0, ?_⟩
    rw [mem_singleton_iff, ← hq_end]; exact fun h ↦ hil (q.injective' h)

private def PrunedOutArb (D : Digraph V) (x : V) (U : Set V) (T : Subgraph D) : Prop :=
  T.IsOutArborescence x ∧ ∀ t ∈ T.verts, ∃ u ∈ T.verts ∩ U, ReflTransGen T.Adj t u

private lemma exists_maximal_prunedOutArb (D : Digraph V) {x : V} {U : Set V}
    (hU : U.Infinite) (hreach : ∀ u ∈ U, ReflTransGen D.Adj x u) :
    ∃ T : Subgraph D, Maximal (PrunedOutArb D x U) T := by
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  obtain ⟨p₀, -, hp₀s, hp₀e⟩ :=
    Subgraph.exists_paramDipath_of_reflTransGen (H := ⊤) (mem_univ x) (hreach u₀ hu₀)
  have hp₀_arb : PrunedOutArb D x U p₀.toSubgraph :=
    ⟨hp₀s ▸ Subgraph.paramDipath_isOutArborescence p₀, fun _ ⟨i, hi⟩ ↦
      ⟨u₀, ⟨hp₀e ▸ ⟨Fin.last p₀.len, rfl⟩, hu₀⟩,
        hp₀e ▸ hi ▸ paramDipath_reflTransGen p₀ (Fin.le_last i)⟩⟩
  have hchain : ∀ c ⊆ {T | PrunedOutArb D x U T}, IsChain (· ≤ ·) c →
      ∀ T₀ ∈ c, ∃ ub ∈ {T | PrunedOutArb D x U T}, ∀ T ∈ c, T ≤ ub := by
    intro c hc_sub hc_chain T₀ hT₀
    let Tstar := sSup c
    have hx_star : x ∈ Tstar.verts := mem_biUnion hT₀ (hc_sub hT₀).1.2.1
    have hasym_star : Tstar.IsAsymmetric := by
      rintro u v ⟨T₁, hT₁, huv⟩ ⟨T₂, hT₂, hvu⟩
      rcases hc_chain.total hT₁ hT₂ with hle | hle
      · exact (hc_sub hT₂).1.1.1 (hle.2 huv) hvu
      · exact (hc_sub hT₁).1.1.1 huv (hle.2 hvu)
    have hreach_star : ∀ y ∈ Tstar.verts, ReflTransGen Tstar.Adj x y := by
      intro y hy; rcases mem_iUnion₂.mp hy with ⟨T, hTc, hyT⟩
      exact reflTransGen_mono (fun _ _ h ↦ (le_sSup hTc).2 h) ((hc_sub hTc).1.2.2 y hyT)
    let liftG (T : Subgraph D) : SimpleGraph Tstar.verts :=
      { Adj := fun u v ↦ u ≠ v ∧ (T.Adj u.val v.val ∨ T.Adj v.val u.val)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hacyc_lift : ∀ T ∈ c, (liftG T).IsAcyclic := by
      intro T hTc v p hp
      have hvT : v.val ∈ T.verts := (p.adj_snd hp.not_nil).2.elim
        (fun h ↦ (T.adj_verts h).1) (fun h ↦ (T.adj_verts h).2)
      let embV : T.verts → Tstar.verts := fun u ↦ ⟨u.val, (le_sSup hTc).1 u.property⟩
      have hwalk_T : ∀ {a b : Tstar.verts} (w : (liftG T).Walk a b) (ha : a.val ∈ T.verts),
          ∃ (hb : b.val ∈ T.verts) (q : T.underlyingGraph.Walk ⟨a.val, ha⟩ ⟨b.val, hb⟩),
            q.support.map Subtype.val = w.support.map Subtype.val ∧
            q.edges.map (Sym2.map embV) = w.edges := by
        intro a b w; induction w with
        | nil => intro ha; exact ⟨ha, .nil, rfl, rfl⟩
        | @cons a b' z hstep w' ih =>
          intro ha
          have hb' : b'.val ∈ T.verts :=
            hstep.2.elim (fun h ↦ (T.adj_verts h).2) (fun h ↦ (T.adj_verts h).1)
          obtain ⟨hz, q', hsupp', hedges'⟩ := ih hb'
          have hadj' : T.underlyingGraph.Adj ⟨a.val, ha⟩ ⟨b'.val, hb'⟩ :=
            (T.underlyingGraph_adj ⟨a.val, ha⟩ ⟨b'.val, hb'⟩).mpr
              ⟨fun h ↦ hstep.1 (Subtype.ext (congrArg (Subtype.val : T.verts → V) h)), hstep.2⟩
          refine ⟨hz, q'.cons hadj', by simp [hsupp'], by simp [hedges', embV]⟩
      obtain ⟨_, q, hsupp, hedges⟩ := hwalk_T p hvT
      have hq_trail : q.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def]
        have hp_trail : p.edges.Nodup := hp.isTrail.edges_nodup
        rw [← hedges] at hp_trail; exact List.Nodup.of_map _ hp_trail
      have hq_ne_nil : q ≠ .nil := by
        intro hnil; rw [hnil, SimpleGraph.Walk.edges_nil, List.map_nil] at hedges
        exact hp.not_nil (SimpleGraph.Walk.edges_eq_nil.mp hedges.symm)
      have hq_nodup : q.support.tail.Nodup := by
        have htail : (q.support.tail).map Subtype.val = (p.support.tail).map Subtype.val := by
          rw [List.map_tail, List.map_tail, hsupp]
        have hp_nodup : ((p.support.tail).map Subtype.val).Nodup :=
          hp.support_nodup.map (fun _ _ h ↦ Subtype.ext h)
        rw [← htail] at hp_nodup; exact List.Nodup.of_map _ hp_nodup
      exact (hc_sub hTc).1.1.2.2.isAcyclic q ⟨⟨hq_trail, hq_ne_nil⟩, hq_nodup⟩
    have hle_sSup : Tstar.underlyingGraph ≤ sSup (liftG '' c) := by
      intro u v hadj; rcases hadj.2 with ⟨T, hTc, huv⟩ | ⟨T, hTc, hvu⟩
      · exact SimpleGraph.sSup_adj.mpr ⟨liftG T, ⟨T, hTc, rfl⟩, hadj.1, Or.inl huv⟩
      · exact SimpleGraph.sSup_adj.mpr ⟨liftG T, ⟨T, hTc, rfl⟩, hadj.1, Or.inr hvu⟩
    have hdir : DirectedOn (· ≤ ·) (liftG '' c) := by
      rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
      rcases hc_chain.total hT₁ hT₂ with hle | hle
      · exact ⟨liftG T₂, ⟨T₂, hT₂, rfl⟩,
          fun _ _ h ↦ ⟨h.1, h.2.elim (fun h1 ↦ Or.inl (hle.2 h1)) (fun h2 ↦ Or.inr (hle.2 h2))⟩,
          le_rfl⟩
      · exact ⟨liftG T₁, ⟨T₁, hT₁, rfl⟩, le_rfl,
          fun _ _ h ↦ ⟨h.1, h.2.elim (fun h1 ↦ Or.inl (hle.2 h1)) (fun h2 ↦ Or.inr (hle.2 h2))⟩⟩
    refine ⟨Tstar, ⟨⟨⟨hasym_star, ⟨x, hx_star⟩,
      ⟨hasym_star.connected_underlyingGraph_of_reachable hx_star hreach_star,
        (SimpleGraph.isAcyclic_sSup_of_isAcyclic_directedOn (liftG '' c)
          (by rintro _ ⟨T, hTc, rfl⟩; exact hacyc_lift T hTc) hdir).anti hle_sSup⟩⟩,
      hx_star, hreach_star⟩, fun t ht ↦ ?_⟩, fun T hTc ↦ le_sSup hTc⟩
    rcases mem_iUnion₂.mp ht with ⟨T, hTc, htT⟩
    obtain ⟨u, ⟨huT, huU⟩, htu⟩ := (hc_sub hTc).2 t htT
    exact ⟨u, ⟨(le_sSup hTc).1 huT, huU⟩, reflTransGen_mono (fun _ _ h ↦ (le_sSup hTc).2 h) htu⟩
  obtain ⟨Tstar, -, hmax⟩ := zorn_le_nonempty₀ _ hchain p₀.toSubgraph hp₀_arb
  exact ⟨Tstar, hmax⟩

private lemma subset_verts_of_maximal_prunedOutArb {x : V} {U : Set V} {T : Subgraph D}
    (hmax : Maximal (PrunedOutArb D x U) T) (hreach : ∀ u ∈ U, ReflTransGen D.Adj x u) :
    U ⊆ T.verts := by
  intro u huU; by_contra huT
  obtain ⟨p, -, hps, hpe⟩ :=
    Subgraph.exists_paramDipath_of_reflTransGen (H := ⊤) (mem_univ x) (hreach u huU)
  obtain ⟨k, q, rfl, hk_lt, -, hqs, hqe, hinter, -⟩ :=
    exists_tail_dipath_of_mem_notMem p (hps.symm ▸ hmax.1.1.2.1) (hpe.symm ▸ huT)
  have hqu_eq : (p.drop k).endVertex = u := hqe.trans hpe
  have hqu : u ∈ (p.drop k).toSubgraph.verts := ⟨Fin.last (p.drop k).len, hqu_eq⟩
  have hT'_pruned : PrunedOutArb D x U (T ⊔ (p.drop k).toSubgraph) := by
    refine ⟨hmax.1.1.sup_dipath (p.drop k) rfl hinter, ?_⟩
    rintro t (htT | htQ)
    · obtain ⟨w, ⟨hwT, hwU⟩, htw⟩ := hmax.1.2 t htT
      exact ⟨w, ⟨Or.inl hwT, hwU⟩, reflTransGen_mono (fun _ _ h ↦ Or.inl h) htw⟩
    · rcases htQ with ⟨i, rfl⟩
      have hreach_iu : ReflTransGen (T ⊔ (p.drop k).toSubgraph).Adj ((p.drop k).toFun i) u := by
        rw [← hqu_eq]
        exact reflTransGen_mono (fun _ _ h ↦ Or.inr h)
          (paramDipath_reflTransGen (p.drop k) (Fin.le_last i))
      exact ⟨u, ⟨Or.inr hqu, huU⟩, hreach_iu⟩
  exact huT ((hmax.2 hT'_pruned le_sup_left).1 (Or.inr hqu))

private def subtreeVerts (T : Subgraph D) (v : V) : Set V :=
  {z ∈ T.verts | ReflTransGen T.Adj v z}

private lemma subtreeVerts_subset_of_reflTransGen {T : Subgraph D} {u v : V}
    (huv : ReflTransGen T.Adj u v) : subtreeVerts T v ⊆ subtreeVerts T u :=
  fun _ ⟨hzT, hvz⟩ ↦ ⟨hzT, huv.trans hvz⟩

private lemma exists_outNeighbor_infinite {T : Subgraph D} {v : V} {S : Set V}
    (hfin : (T.outNeighborSet v).Finite) (hinf : (subtreeVerts T v ∩ S).Infinite) :
    ∃ w ∈ T.outNeighborSet v, (subtreeVerts T w ∩ S).Infinite := by
  by_contra hnot; push Not at hnot
  have hsub : subtreeVerts T v ∩ S ⊆ {v} ∪ ⋃ w ∈ T.outNeighborSet v, (subtreeVerts T w ∩ S) := by
    rintro z ⟨⟨hzT, hvz⟩, hzS⟩; rcases ReflTransGen.cases_head hvz with rfl | ⟨w, hvw, hwz⟩
    · exact Or.inl (mem_singleton _)
    · exact Or.inr (mem_biUnion hvw ⟨⟨hzT, hwz⟩, hzS⟩)
  exact hinf (((finite_singleton v).union (hfin.biUnion fun w hw ↦ hnot w hw)).subset hsub)

private lemma paramRay_reflTransGen_of_le {T : Subgraph D} (r : ParamRay D)
    (hrT : r.toSubgraph ≤ T) {m n : ℕ} (hmn : m ≤ n) : ReflTransGen T.Adj (r m) (r n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; induction d with
  | zero => exact .refl
  | succ d ih =>
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq]; exact (ih (by omega)).tail (hrT.2 ⟨m + d, rfl, rfl⟩)

private lemma exists_ray_in_set {T : Subgraph D} {x v₀ : V} {S : Set V}
    (hT : T.IsOutArborescence x) (hS_sub : S ⊆ T.verts) (hv₀ : v₀ ∈ S)
    (hstep : ∀ v ∈ S, ∃ w ∈ T.outNeighborSet v, w ∈ S) :
    ∃ r : ParamRay D, r 0 = v₀ ∧ r.toSubgraph ≤ T ∧ ∀ n : ℕ, r n ∈ S := by
  let f : ℕ → S := Nat.rec ⟨v₀, hv₀⟩ fun _ cur ↦
    ⟨Classical.choose (hstep cur.val cur.property),
      (Classical.choose_spec (hstep cur.val cur.property)).2⟩
  have hf_adj : ∀ n : ℕ, T.Adj (f n).val (f (n + 1)).val := fun n ↦
    (Classical.choose_spec (hstep (f n).val (f n).property)).1
  have hf_trans : ∀ {m n : ℕ}, m < n → TransGen T.Adj (f m).val (f n).val := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
    induction d with | zero => exact .single (hf_adj m) | succ d ih =>
      have heq : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
      rw [heq]; exact (ih (by omega)).tail (hf_adj (m + 1 + d))
  have hf_inj : Function.Injective (fun n ↦ (f n).val) := by
    intro m n hmn; dsimp at hmn; rcases lt_trichotomy m n with hlt | rfl | hgt
    · have htr := hf_trans hlt; rw [hmn] at htr
      exact (hT.not_transGen_self (f n).val htr).elim
    · rfl
    · have htr := hf_trans hgt; rw [← hmn] at htr
      exact (hT.not_transGen_self (f m).val htr).elim
  let r : ParamRay D := ⟨fun n ↦ (f n).val, hf_inj, fun n ↦ T.adj_sub (hf_adj n)⟩
  exact ⟨r, rfl, ⟨by rintro _ ⟨n, rfl⟩; exact hS_sub (f n).property,
    by rintro _ _ ⟨n, rfl, rfl⟩; exact hf_adj n⟩, fun n ↦ (f n).property⟩

private def prependArcToParamDipath {c w : V} (hadj : D.Adj c w) (p : ParamDipath D)
    (hpw : p.startVertex = w) (hc_not : c ∉ p.toSubgraph.verts) : ParamDipath D where
  len := p.len + 1
  toFun i := Fin.cases c p.toFun i
  injective' i j hij := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact (hc_not ⟨j', hij.symm⟩).elim
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (hc_not ⟨i', hij⟩).elim
      | succ j' => exact congrArg Fin.succ (p.injective' hij)
  adj' i := by
    cases i using Fin.cases with
    | zero => change D.Adj c p.startVertex; rw [hpw]; exact hadj
    | succ i' => exact p.adj' i'

private lemma prependArcToParamDipath_le {H : Subgraph D} {c w : V} (hadj : H.Adj c w)
    (p : ParamDipath D) (hpH : p.toSubgraph ≤ H) (hpw : p.startVertex = w)
    (hc_not : c ∉ p.toSubgraph.verts) :
    (prependArcToParamDipath (H.adj_sub hadj) p hpw hc_not).toSubgraph ≤ H := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact (H.adj_verts hadj).1
    | succ i' => exact hpH.1 ⟨i', rfl⟩
  · rintro _ _ ⟨i, rfl, rfl⟩
    cases i using Fin.cases with
    | zero => change H.Adj c p.startVertex; rw [hpw]; exact hadj
    | succ i' => exact hpH.2 ⟨i', rfl, rfl⟩

private def concatParamDipath (p₁ p₂ : ParamDipath D) (hmid : p₁.endVertex = p₂.startVertex)
    (hdisj : ∀ i : Fin (p₂.len + 1), i ≠ 0 → p₂.toFun i ∉ p₁.toSubgraph.verts) :
    ParamDipath D where
  len := p₁.len + p₂.len
  toFun i := if h : i.val ≤ p₁.len then p₁.toFun ⟨i.val, Nat.lt_succ_of_le h⟩
    else p₂.toFun ⟨i.val - p₁.len, by omega⟩
  injective' := by
    intro a b hab; dsimp at hab; split_ifs at hab with ha hb hb
    · have hfin := congrArg Fin.val (p₁.injective' hab); dsimp at hfin; exact Fin.ext hfin
    · exfalso; have hne0 : (⟨b.val - p₁.len, by omega⟩ : Fin (p₂.len + 1)) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact hdisj _ hne0 ⟨⟨a.val, Nat.lt_succ_of_le ha⟩, hab⟩
    · exfalso; have hne0 : (⟨a.val - p₁.len, by omega⟩ : Fin (p₂.len + 1)) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact hdisj _ hne0 ⟨⟨b.val, Nat.lt_succ_of_le hb⟩, hab.symm⟩
    · have := congrArg Fin.val (p₂.injective' hab); dsimp at this; exact Fin.ext (by omega)
  adj' := by
    intro i; have hi_lt : i.val < p₁.len + p₂.len := i.isLt
    change D.Adj (if h : i.val ≤ p₁.len then p₁.toFun ⟨i.val, Nat.lt_succ_of_le h⟩
        else p₂.toFun ⟨i.val - p₁.len, by omega⟩)
      (if h : i.val + 1 ≤ p₁.len then p₁.toFun ⟨i.val + 1, Nat.lt_succ_of_le h⟩
        else p₂.toFun ⟨i.val + 1 - p₁.len, by omega⟩)
    split_ifs with h1 h2
    · exact p₁.adj' ⟨i.val, by omega⟩
    · have hi_eq : i.val = p₁.len := by omega
      have hsub : (⟨i.val + 1 - p₁.len, by omega⟩ : Fin (p₂.len + 1)) =
          (⟨0, by omega⟩ : Fin p₂.len).succ := Fin.ext (by dsimp; omega)
      have hleft : p₁.toFun ⟨i.val, Nat.lt_succ_of_le h1⟩ = p₁.endVertex := by
        rw [paramDipath_endVertex_eq]
        exact congrArg p₁.toFun (Fin.ext (by dsimp; omega))
      rw [hleft, hmid, hsub]; exact p₂.adj' ⟨0, by omega⟩
    · omega
    · have hi_ge : p₁.len < i.val := by omega
      have hfin : (⟨i.val - p₁.len, by omega⟩ : Fin p₂.len).succ =
          ⟨i.val + 1 - p₁.len, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hfin]; exact p₂.adj' ⟨i.val - p₁.len, by omega⟩

private lemma exists_concat_paramDipath_in_tree {T : Subgraph D} {x : V}
    (hT : T.IsOutArborescence x) {p₁ p₂ : ParamDipath D}
    (hp₁ : p₁.toSubgraph ≤ T) (hp₂ : p₂.toSubgraph ≤ T) (hmid : p₁.endVertex = p₂.startVertex) :
    ∃ p : ParamDipath D,
      p.toSubgraph ≤ T ∧ p.startVertex = p₁.startVertex ∧
      p.endVertex = p₂.endVertex ∧ p.len = p₁.len + p₂.len ∧
      ∀ (hlen : p.len = p₁.len + p₂.len) (k : Fin (p.len + 1)), p.toFun k =
        if h : k.val ≤ p₁.len then p₁.toFun ⟨k.val, Nat.lt_succ_of_le h⟩
        else p₂.toFun ⟨k.val - p₁.len, by
          have _hk_lt : k.val < p.len + 1 := k.isLt; omega⟩ := by
  have hdisj : ∀ i : Fin (p₂.len + 1), i ≠ 0 → p₂.toFun i ∉ p₁.toSubgraph.verts := by
    rintro i hi0 ⟨j, hj⟩
    have hreach1 : ReflTransGen T.Adj p₂.startVertex (p₂.toFun i) :=
      reflTransGen_mono (fun _ _ h ↦ hp₂.2 h) (paramDipath_reflTransGen p₂ (Fin.zero_le i))
    have hreach2 : ReflTransGen T.Adj (p₂.toFun i) p₂.startVertex := by
      rw [← hj, ← hmid]; exact reflTransGen_mono (fun _ _ h ↦ hp₁.2 h)
        (paramDipath_reflTransGen p₁ (Fin.le_last j))
    have hne : p₂.toFun i ≠ p₂.startVertex := fun h ↦ hi0 (p₂.injective' h)
    rcases ReflTransGen.cases_head hreach1 with h | ⟨a, ha1, ha2⟩
    · exact hne h.symm
    · exact hT.not_transGen_self p₂.startVertex
        (transGen_of_step_reflTransGen ha1 (ha2.trans hreach2))
  let p := concatParamDipath p₁ p₂ hmid hdisj
  refine ⟨p, ⟨?_, ?_⟩, ?_, ?_, rfl, fun _ _ ↦ rfl⟩
  · rintro _ ⟨i, rfl⟩; have hi_le : i.val ≤ p₁.len + p₂.len := Nat.lt_succ_iff.mp i.isLt
    change (if h : i.val ≤ p₁.len then p₁.toFun ⟨i.val, Nat.lt_succ_of_le h⟩
      else p₂.toFun ⟨i.val - p₁.len, by omega⟩) ∈ T.verts
    split_ifs with h
    · change i.val ≤ p₁.len at h; exact hp₁.1 ⟨_, rfl⟩
    · exact hp₂.1 ⟨_, rfl⟩
  · rintro _ _ ⟨i, rfl, rfl⟩; have hi_lt : i.val < p₁.len + p₂.len := i.isLt
    change T.Adj (if h : i.val ≤ p₁.len then p₁.toFun ⟨i.val, Nat.lt_succ_of_le h⟩
        else p₂.toFun ⟨i.val - p₁.len, by omega⟩)
      (if h : i.val + 1 ≤ p₁.len then p₁.toFun ⟨i.val + 1, Nat.lt_succ_of_le h⟩
        else p₂.toFun ⟨i.val + 1 - p₁.len, by omega⟩)
    split_ifs with h1 h2
    · exact hp₁.2 ⟨⟨i.val, by omega⟩, rfl, rfl⟩
    · have hi_eq : i.val = p₁.len := by omega
      have hsub : (⟨i.val + 1 - p₁.len, by omega⟩ : Fin (p₂.len + 1)) =
          (⟨0, by omega⟩ : Fin p₂.len).succ := Fin.ext (by dsimp; omega)
      have hleft : p₁.toFun ⟨i.val, Nat.lt_succ_of_le h1⟩ = p₁.endVertex := by
        rw [paramDipath_endVertex_eq]
        exact congrArg p₁.toFun (Fin.ext (by dsimp; omega))
      rw [hleft, hmid, hsub]; exact hp₂.2 ⟨⟨0, by omega⟩, rfl, rfl⟩
    · omega
    · have hi_ge : p₁.len < i.val := by omega
      have hfin : (⟨i.val - p₁.len, by omega⟩ : Fin p₂.len).succ =
          ⟨i.val + 1 - p₁.len, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hfin]; exact hp₂.2 ⟨⟨i.val - p₁.len, by omega⟩, rfl, rfl⟩
  · change (if h : 0 ≤ p₁.len then p₁.toFun ⟨0, Nat.lt_succ_of_le h⟩
      else p₂.toFun ⟨0 - p₁.len, by omega⟩) = p₁.startVertex
    split_ifs with h
    · rfl
    · omega
  · change (if h : p₁.len + p₂.len ≤ p₁.len then p₁.toFun ⟨p₁.len + p₂.len, Nat.lt_succ_of_le h⟩
      else p₂.toFun ⟨p₁.len + p₂.len - p₁.len, by omega⟩) = p₂.endVertex
    split_ifs with h
    · have hp2 : p₂.len = 0 := by omega
      have h1 : p₁.toFun ⟨p₁.len + p₂.len, Nat.lt_succ_of_le h⟩ = p₁.endVertex := by
        rw [paramDipath_endVertex_eq]
        exact congrArg p₁.toFun (Fin.ext (by dsimp; omega))
      rw [h1, hmid, paramDipath_startVertex_eq, paramDipath_endVertex_eq]
      exact congrArg p₂.toFun (Fin.ext (by dsimp; omega))
    · rw [paramDipath_endVertex_eq]
      exact congrArg p₂.toFun (Fin.ext (by dsimp; omega))

end StarCombHelpers

/-! ### Directed Star-Comb Lemma and Converse Dual -/

section StarCombLemma
variable {V : Type*}

/-- **Directed Star-Comb Lemma (out-version)**: If `U` is an infinite set of vertices in a
digraph `D` such that every vertex in `U` is reachable from `x`, then `D` contains either an
out-comb rooted at `x` with infinite tooth set `T ⊆ U`, or a subdivided infinite out-star with
center `c` and infinite leaf set `L ⊆ U`. -/
theorem exists_outComb_or_subdividedOutStar (D : Digraph V) {x : V} {U : Set V}
    (hU : U.Infinite) (hreach : ∀ u ∈ U, Nonempty (TauCeti.ArrowWalk D.AdjHom x u)) :
    (∃ (C : Subgraph D) (T : Set V), T ⊆ U ∧ C.IsOutComb x T) ∨
      (∃ (S : Subgraph D) (c : V) (L : Set V), L ⊆ U ∧ S.IsSubdividedInfiniteOutStar c L) := by
  classical
  have hreach' : ∀ u ∈ U, ReflTransGen D.Adj x u := fun u hu ↦
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp (hreach u hu)
  obtain ⟨T, hmax⟩ := exists_maximal_prunedOutArb D hU hreach'
  have hT : T.IsOutArborescence x := hmax.1.1
  have hUT : U ⊆ T.verts := subset_verts_of_maximal_prunedOutArb hmax hreach'
  by_cases hinf_deg : ∃ c ∈ T.verts, (T.outNeighborSet c).Infinite
  · -- Case 1: Some vertex `c ∈ T.verts` has infinitely many out-neighbors in `T`.
    right; obtain ⟨c, _, hc_inf⟩ := hinf_deg; let W := T.outNeighborSet c
    have hex_u : ∀ w : W, ∃ u ∈ U, ReflTransGen T.Adj w.val u := fun w ↦ by
      obtain ⟨u, ⟨_, huU⟩, hwu⟩ := hmax.1.2 w.val (T.adj_verts w.property).2; exact ⟨u, huU, hwu⟩
    choose uFn huFn_U huFn_reach using hex_u
    have huFn_inj : Function.Injective uFn := by
      intro w₁ w₂ heq; by_contra hne
      exact hT.not_reflTransGen_and_of_adj_ne w₁.property w₂.property
        (fun h ↦ hne (Subtype.ext h)) (uFn w₁) ⟨huFn_reach w₁, heq ▸ huFn_reach w₂⟩
    let L : Set V := range uFn
    have hL_sub : L ⊆ U := by rintro _ ⟨w, rfl⟩; exact huFn_U w
    have hL_inf : L.Infinite := by
      rw [show L = uFn '' univ by rw [Set.image_univ]]
      exact Set.Infinite.image huFn_inj.injOn
        (Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr hc_inf))
    have hc_not_L : c ∉ L := by
      rintro ⟨w, hwc⟩; exact hT.not_transGen_self c
        (transGen_of_step_reflTransGen w.property (hwc ▸ huFn_reach w))
    choose wOf hwOf_eq using fun ℓ : L ↦ ℓ.property
    choose qOf hqOf_T hqOf_s hqOf_e using fun ℓ : L ↦
      Subgraph.exists_paramDipath_of_reflTransGen (T.adj_verts (wOf ℓ).property).2
        (hwOf_eq ℓ ▸ huFn_reach (wOf ℓ))
    have hc_not_q : ∀ ℓ : L, c ∉ (qOf ℓ).toSubgraph.verts := by
      intro ℓ ⟨i, hi⟩
      have hreach_c : ReflTransGen T.Adj (wOf ℓ).val c := by
        rw [← hqOf_s ℓ, ← hi]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T ℓ).2 h)
          (paramDipath_reflTransGen (qOf ℓ) (Fin.zero_le i))
      exact hT.not_transGen_self c (transGen_of_step_reflTransGen (wOf ℓ).property hreach_c)
    let pOf : L → ParamDipath D := fun ℓ ↦
      prependArcToParamDipath (T.adj_sub (wOf ℓ).property) (qOf ℓ) (hqOf_s ℓ) (hc_not_q ℓ)
    let P : L → Subgraph D := fun ℓ ↦ (pOf ℓ).toSubgraph
    refine ⟨⨆ ℓ : L, P ℓ, c, L, hL_sub, hL_inf, hc_not_L, P, rfl, ?_, ?_⟩
    · intro ℓ; refine ⟨pOf ℓ, rfl, mem_singleton _, ?_, ?_⟩
      · change Fin.cases c (qOf ℓ).toFun (Fin.last ((qOf ℓ).len + 1)) ∈ ({ℓ.val} : Set V)
        rw [← Fin.succ_last, Fin.cases_succ, mem_singleton_iff]; exact hqOf_e ℓ
      · intro i; refine Fin.cases (fun hi0 _ ↦ (hi0 rfl).elim) (fun j _ hil ↦ ?_) i
        refine ⟨fun h ↦ hc_not_q ℓ ⟨j, mem_singleton_iff.mp h⟩, ?_⟩
        rw [mem_singleton_iff, ← hqOf_e ℓ]
        have hend_eq : (pOf ℓ).endVertex = (qOf ℓ).endVertex := by
          change Fin.cases c (qOf ℓ).toFun (Fin.last ((qOf ℓ).len + 1)) = (qOf ℓ).endVertex
          rw [← Fin.succ_last, Fin.cases_succ]; rfl
        rw [← hend_eq]; exact fun h ↦ hil ((pOf ℓ).injective' h)
    · intro ℓ₁ ℓ₂ hne; ext z
      simp only [P, ParamDipath.toSubgraph_verts, mem_inter_iff, Set.mem_range, mem_singleton_iff]
      refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
      rintro ⟨⟨i₁, hz₁⟩, ⟨i₂, hi₂⟩⟩; subst hz₁
      dsimp [pOf, prependArcToParamDipath] at i₁ i₂ hi₂ ⊢
      cases i₁ using Fin.cases with
      | zero => rfl
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => simp only [Fin.cases_zero, Fin.cases_succ] at hi₂; exact hi₂.symm
        | succ j₂ =>
          simp only [Fin.cases_succ] at hi₂ ⊢
          have hz1 : ReflTransGen T.Adj (wOf ℓ₁).val ((qOf ℓ₁).toFun j₁) := by
            rw [← hqOf_s ℓ₁]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T ℓ₁).2 h)
              (paramDipath_reflTransGen (qOf ℓ₁) (Fin.zero_le j₁))
          have hz2 : ReflTransGen T.Adj (wOf ℓ₂).val ((qOf ℓ₁).toFun j₁) := by
            rw [← hqOf_s ℓ₂, ← hi₂]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T ℓ₂).2 h)
              (paramDipath_reflTransGen (qOf ℓ₂) (Fin.zero_le j₂))
          have hw_ne : (wOf ℓ₁).val ≠ (wOf ℓ₂).val := fun hw_eq ↦ hne (Subtype.ext
            ((hwOf_eq ℓ₁).symm.trans ((congrArg uFn (Subtype.ext hw_eq)).trans (hwOf_eq ℓ₂))))
          exact (hT.not_reflTransGen_and_of_adj_ne (wOf ℓ₁).property (wOf ℓ₂).property hw_ne
            ((qOf ℓ₁).toFun j₁) ⟨hz1, hz2⟩).elim
  · -- Case 2: Every vertex `v ∈ T.verts` has finite out-neighborhood in `T`.
    left; push Not at hinf_deg
    let B : Set V := {v ∈ T.verts | (subtreeVerts T v ∩ U).Infinite}
    have hxB : x ∈ B := ⟨hT.2.1, hU.mono fun u hu ↦ ⟨⟨hUT hu, hT.2.2 u (hUT hu)⟩, hu⟩⟩
    have hB_step : ∀ v ∈ B, ∃ w ∈ T.outNeighborSet v, w ∈ B := by
      intro v ⟨hvT, hv_inf⟩
      obtain ⟨w, hvw, hw_inf⟩ := exists_outNeighbor_infinite (hinf_deg v hvT) hv_inf
      exact ⟨w, hvw, (T.adj_verts hvw).2, hw_inf⟩
    let M : Set V := {v ∈ B | ∃ w₁ ∈ T.outNeighborSet v, ∃ w₂ ∈ T.outNeighborSet v,
      w₁ ≠ w₂ ∧ w₁ ∈ B ∧ w₂ ∈ B}
    have hM_sub_B : M ⊆ B := fun _ h ↦ h.1; have hB_sub_T : B ⊆ T.verts := fun _ h ↦ h.1
    by_cases hM_inf : M.Infinite
    · -- Subcase 2a: Infinitely many branching vertices `M`.
      let B' : Set V := {v ∈ B | (subtreeVerts T v ∩ M).Infinite}
      have hxB' : x ∈ B' := ⟨hxB, hM_inf.mono fun m hm ↦
        ⟨⟨hB_sub_T (hM_sub_B hm), hT.2.2 m (hB_sub_T (hM_sub_B hm))⟩, hm⟩⟩
      have hB'_step : ∀ v ∈ B', ∃ w ∈ T.outNeighborSet v, w ∈ B' := by
        intro v ⟨hvB, hvM_inf⟩
        obtain ⟨w, hvw, hwM_inf⟩ := exists_outNeighbor_infinite (hinf_deg v (hB_sub_T hvB)) hvM_inf
        obtain ⟨m, ⟨⟨_, hwm⟩, hmM⟩⟩ := hwM_inf.nonempty
        exact ⟨w, hvw, ⟨(T.adj_verts hvw).2,
          (hM_sub_B hmM).2.mono
            (inter_subset_inter_left U (subtreeVerts_subset_of_reflTransGen hwm))⟩, hwM_inf⟩
      obtain ⟨r, hr0, hrT, hrB'⟩ :=
        exists_ray_in_set hT (fun _ (h : _ ∈ B') ↦ hB_sub_T h.1) hxB' hB'_step
      let R := r.toSubgraph; let I : Set ℕ := {n : ℕ | r n ∈ M}
      have hI_inf : I.Infinite := by
        by_contra hI_fin; obtain ⟨N₀, hN₀⟩ := (Set.not_infinite.mp hI_fin).bddAbove
        let N := N₀ + 1
        have hnotM : ∀ j : ℕ, r (N + j) ∉ M := fun j hjM ↦ by
          have hle : N + j ≤ N₀ := hN₀ hjM; omega
        have hsub_M : subtreeVerts T (r N) ∩ M ⊆ ∅ := by
          rintro m ⟨⟨_, hNm⟩, hmM⟩
          obtain ⟨p0, hp0T, hp0s, hp0e⟩ :=
            Subgraph.exists_paramDipath_of_reflTransGen (hrT.1 ⟨N, rfl⟩) hNm
          let S_j : Finset ℕ := (Finset.range (p0.len + 1)).filter fun j ↦
            ReflTransGen T.Adj (r (N + j)) m
          have hS0 : 0 ∈ S_j :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hNm⟩
          let j := S_j.max' ⟨0, hS0⟩
          have hj_reach : ReflTransGen T.Adj (r (N + j)) m :=
            (Finset.mem_filter.mp (Finset.max'_mem S_j ⟨0, hS0⟩)).2
          rcases ReflTransGen.cases_head hj_reach with h | ⟨w, hw_adj, hwm⟩
          · exact hnotM j (h ▸ hmM)
          · have hw_ne : w ≠ r (N + j + 1) := by
              intro hw_eq; subst hw_eq
              obtain ⟨q1, hq1T, hq1s, hq1e⟩ :=
                Subgraph.exists_paramDipath_of_reflTransGen (hrT.1 ⟨N + j + 1, rfl⟩) hwm
              let r_pref : ParamDipath D :=
                { len := j + 1, toFun := fun i ↦ r (N + i.val),
                  injective' := fun a b hab ↦ Fin.ext (by have := r.injective' hab; omega),
                  adj' := fun i ↦ by
                    have hidx : N + (i.val + 1) = N + i.val + 1 := by omega
                    change D.Adj (r (N + i.val)) (r (N + (i.val + 1)))
                    rw [hidx]; exact r.adj' (N + i.val) }
              have hr_pref_T : r_pref.toSubgraph ≤ T := by
                refine ⟨by rintro _ ⟨i, rfl⟩; exact hrT.1 ⟨N + i.val, rfl⟩, ?_⟩
                rintro _ _ ⟨i, rfl, rfl⟩
                have hidx : N + (i.val + 1) = (N + i.val) + 1 := by omega
                change T.Adj (r (N + i.val)) (r (N + (i.val + 1)))
                rw [hidx]; exact hrT.2 ⟨N + i.val, rfl, rfl⟩
              have hr_pref_e : r_pref.endVertex = q1.startVertex := by
                rw [paramDipath_endVertex_eq, hq1s]; exact congrArg r (by dsimp [r_pref]; omega)
              obtain ⟨p_cat, hp_cat_T, hp_cat_s, hp_cat_e, hp_cat_len, _⟩ :=
                exists_concat_paramDipath_in_tree hT hr_pref_T hq1T hr_pref_e
              have hlen_eq := hT.dipath_unique_len hp0T hp0s hp0e
                hp_cat_T hp_cat_s (hp_cat_e.trans hq1e)
              have hlen_z : p0.len = j + 1 + q1.len := hlen_eq.trans hp_cat_len
              have hidx : N + (j + 1) = N + j + 1 := by omega
              have hmem_S : j + 1 ∈ S_j := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), by rwa [hidx]⟩
              exact Nat.not_succ_le_self j (Finset.le_max' S_j (j + 1) hmem_S)
            have hwB : w ∈ B := ⟨(T.adj_verts hw_adj).2,
              (hM_sub_B hmM).2.mono
                (inter_subset_inter_left U (subtreeVerts_subset_of_reflTransGen hwm))⟩
            exact hnotM j ⟨(hrB' (N + j)).1, r (N + j + 1), hrT.2 ⟨N + j, rfl, by ring_nf⟩,
              w, hw_adj, hw_ne.symm, (hrB' (N + j + 1)).1, hwB⟩
        exact Set.not_infinite.mpr (Set.finite_empty.subset hsub_M) (hrB' N).2
      have hex_child : ∀ n : I, ∃ w ∈ T.outNeighborSet (r n.val), w ≠ r (n.val + 1) ∧ w ∈ B := by
        intro n; obtain ⟨_, w₁, hw₁, w₂, hw₂, hne, hw₁B, hw₂B⟩ := n.property
        by_cases h1 : w₁ = r (n.val + 1)
        · exact ⟨w₂, hw₂, fun h ↦ hne (h1.trans h.symm), hw₂B⟩
        · exact ⟨w₁, hw₁, h1, hw₁B⟩
      choose wChild hwChild_adj hwChild_ne hwChild_B using hex_child
      have hex_tooth : ∀ n : I, ∃ u ∈ U, ReflTransGen T.Adj (wChild n) u := fun n ↦ by
        obtain ⟨u, ⟨_, hwu⟩, huU⟩ := (hwChild_B n).2.nonempty; exact ⟨u, huU, hwu⟩
      choose uTooth huTooth_U huTooth_reach using hex_tooth
      have huTooth_inj : Function.Injective uTooth := by
        intro n₁ n₂ heq; by_contra hne
        have hne' : n₁.val ≠ n₂.val := fun h ↦ hne (Subtype.ext h)
        rcases lt_trichotomy n₁.val n₂.val with hlt | heq' | hgt
        · exact hT.not_reflTransGen_and_of_adj_ne
            (hwChild_adj n₁) (hrT.2 ⟨n₁.val, rfl, by ring_nf⟩) (hwChild_ne n₁) (uTooth n₁)
            ⟨huTooth_reach n₁,
              heq ▸ (paramRay_reflTransGen_of_le r hrT (Nat.succ_le_of_lt hlt)).trans
                ((huTooth_reach n₂).head (hwChild_adj n₂))⟩
        · exact hne' heq'
        · exact hT.not_reflTransGen_and_of_adj_ne
            (hwChild_adj n₂) (hrT.2 ⟨n₂.val, rfl, by ring_nf⟩) (hwChild_ne n₂) (uTooth n₂)
            ⟨huTooth_reach n₂,
              heq.symm ▸ (paramRay_reflTransGen_of_le r hrT (Nat.succ_le_of_lt hgt)).trans
                ((huTooth_reach n₁).head (hwChild_adj n₁))⟩
      let T_teeth : Set V := range uTooth
      have hT_sub : T_teeth ⊆ U := by rintro _ ⟨n, rfl⟩; exact huTooth_U n
      have hT_inf : T_teeth.Infinite := by
        rw [show T_teeth = (fun n : I ↦ uTooth n) '' univ by rw [Set.image_univ]]
        exact Set.Infinite.image huTooth_inj.injOn
          (Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr hI_inf))
      choose nOf hnOf_eq using fun t : T_teeth ↦ t.property
      choose qOf hqOf_T hqOf_s hqOf_e using fun t : T_teeth ↦
        Subgraph.exists_paramDipath_of_reflTransGen (T.adj_verts (hwChild_adj (nOf t))).2
          (hnOf_eq t ▸ huTooth_reach (nOf t))
      have hr_not_q : ∀ t : T_teeth, r (nOf t).val ∉ (qOf t).toSubgraph.verts := by
        intro t ⟨i, hi⟩
        have hreach_r : ReflTransGen T.Adj (wChild (nOf t)) (r (nOf t).val) := by
          rw [← hqOf_s t, ← hi]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T t).2 h)
            (paramDipath_reflTransGen (qOf t) (Fin.zero_le i))
        exact hT.not_transGen_self (r (nOf t).val)
          (transGen_of_step_reflTransGen (hwChild_adj (nOf t)) hreach_r)
      let pOf : T_teeth → ParamDipath D := fun t ↦
        prependArcToParamDipath (T.adj_sub (hwChild_adj (nOf t))) (qOf t) (hqOf_s t) (hr_not_q t)
      have hpOf_T : ∀ t : T_teeth, (pOf t).toSubgraph ≤ T := fun t ↦
        prependArcToParamDipath_le (hwChild_adj (nOf t)) (qOf t) (hqOf_T t) (hqOf_s t) (hr_not_q t)
      have hq_not_R : ∀ t : T_teeth, ∀ i : Fin ((qOf t).len + 1), (qOf t).toFun i ∉ R.verts := by
        rintro t i ⟨k, hk⟩
        have hw_reach_rk : ReflTransGen T.Adj (wChild (nOf t)) (r k) := by
          rw [← hqOf_s t, hk]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T t).2 h)
            (paramDipath_reflTransGen (qOf t) (Fin.zero_le i))
        rcases le_or_gt k (nOf t).val with hle | hgt
        · exact hT.not_transGen_self (r (nOf t).val)
            (transGen_of_step_reflTransGen (hwChild_adj (nOf t))
              (hw_reach_rk.trans (paramRay_reflTransGen_of_le r hrT hle)))
        · exact hT.not_reflTransGen_and_of_adj_ne
            (hwChild_adj (nOf t)) (hrT.2 ⟨(nOf t).val, rfl, by ring_nf⟩) (hwChild_ne (nOf t)) (r k)
            ⟨hw_reach_rk, paramRay_reflTransGen_of_le r hrT (Nat.succ_le_of_lt hgt)⟩
      refine ⟨R ⊔ ⨆ t : T_teeth, (pOf t).toSubgraph, T_teeth, hT_sub,
        Subgraph.IsOutComb.of_ray_and_teeth hT r hr0 hrT T_teeth hT_inf
          (fun t ↦ (pOf t).toSubgraph) hpOf_T (fun t ↦ ?_) (fun t₁ t₂ hne ↦ ?_)⟩
      · refine ⟨pOf t, rfl, ⟨(nOf t).val, rfl⟩, ?_, ?_⟩
        · change Fin.cases (r (nOf t).val) (qOf t).toFun (Fin.last ((qOf t).len + 1)) ∈
            ({t.val} : Set V)
          rw [← Fin.succ_last, Fin.cases_succ, mem_singleton_iff]; exact hqOf_e t
        · intro i; refine Fin.cases (fun hi0 _ ↦ (hi0 rfl).elim) (fun j _ hil ↦ ?_) i
          refine ⟨hq_not_R t j, ?_⟩
          rw [mem_singleton_iff, ← hqOf_e t]
          have hend_eq : (pOf t).endVertex = (qOf t).endVertex := by
            change Fin.cases (r (nOf t).val) (qOf t).toFun (Fin.last ((qOf t).len + 1)) =
              (qOf t).endVertex
            rw [← Fin.succ_last, Fin.cases_succ]; rfl
          rw [← hend_eq]; exact fun h ↦ hil ((pOf t).injective' h)
      · dsimp only; rw [Set.disjoint_left]; rintro z ⟨i₁, hz₁⟩ ⟨i₂, hi₂⟩; subst hz₁
        have hn_ne : (nOf t₁).val ≠ (nOf t₂).val := fun h ↦ hne (Subtype.ext
          ((hnOf_eq t₁).symm.trans ((congrArg uTooth (Subtype.ext h)).trans (hnOf_eq t₂))))
        dsimp [pOf, prependArcToParamDipath] at i₁ i₂ hi₂ ⊢
        cases i₁ using Fin.cases with
        | zero =>
          cases i₂ using Fin.cases with
          | zero => simp only [Fin.cases_zero] at hi₂; exact hn_ne (r.injective' hi₂).symm
          | succ j₂ => simp only [Fin.cases_zero, Fin.cases_succ] at hi₂
                       exact hq_not_R t₂ j₂ ⟨(nOf t₁).val, hi₂.symm⟩
        | succ j₁ =>
          cases i₂ using Fin.cases with
          | zero => simp only [Fin.cases_zero, Fin.cases_succ] at hi₂
                    exact hq_not_R t₁ j₁ ⟨(nOf t₂).val, hi₂⟩
          | succ j₂ =>
            simp only [Fin.cases_succ] at hi₂ ⊢
            have hz1 : ReflTransGen T.Adj (wChild (nOf t₁)) ((qOf t₁).toFun j₁) := by
              rw [← hqOf_s t₁]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T t₁).2 h)
                (paramDipath_reflTransGen (qOf t₁) (Fin.zero_le j₁))
            have hz2 : ReflTransGen T.Adj (wChild (nOf t₂)) ((qOf t₁).toFun j₁) := by
              rw [← hqOf_s t₂, ← hi₂]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T t₂).2 h)
                (paramDipath_reflTransGen (qOf t₂) (Fin.zero_le j₂))
            rcases lt_trichotomy (nOf t₁).val (nOf t₂).val with hlt | heq | hgt
            · exact hT.not_reflTransGen_and_of_adj_ne
                (hwChild_adj (nOf t₁)) (hrT.2 ⟨(nOf t₁).val, rfl, by ring_nf⟩) (hwChild_ne (nOf t₁))
                ((qOf t₁).toFun j₁)
                ⟨hz1, (paramRay_reflTransGen_of_le r hrT (Nat.succ_le_of_lt hlt)).trans
                  (hz2.head (hwChild_adj (nOf t₂)))⟩
            · exact hn_ne heq
            · exact hT.not_reflTransGen_and_of_adj_ne
                (hwChild_adj (nOf t₂)) (hrT.2 ⟨(nOf t₂).val, rfl, by ring_nf⟩) (hwChild_ne (nOf t₂))
                ((qOf t₁).toFun j₁)
                ⟨hz2, (paramRay_reflTransGen_of_le r hrT (Nat.succ_le_of_lt hgt)).trans
                  (hz1.head (hwChild_adj (nOf t₁)))⟩
    · -- Subcase 2b: Finitely many branching vertices `M`.
      have hM_fin : M.Finite := Set.not_infinite.mp hM_inf
      have hex_wstar : ∃ wstar ∈ B, ∀ z ∈ subtreeVerts T wstar, z ∉ M := by
        rcases M.eq_empty_or_nonempty with hM_emp | hM_ne
        · exact ⟨x, hxB, fun z _ hzM ↦ by rw [hM_emp] at hzM; exact hzM⟩
        · let depth : V → ℕ := fun v ↦
            if hv : v ∈ T.verts then
              (Classical.choose
                (Subgraph.exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 v hv))).len
            else 0
          have hfin_ne : hM_fin.toFinset.Nonempty := by
            obtain ⟨m, hm⟩ := hM_ne; exact ⟨m, hM_fin.mem_toFinset.mpr hm⟩
          obtain ⟨vstar, hvstar_mem, hvstar_max⟩ :=
            Finset.exists_max_image hM_fin.toFinset depth hfin_ne
          have hvstarM : vstar ∈ M := hM_fin.mem_toFinset.mp hvstar_mem
          obtain ⟨hvstarB, wstar, hvw, _, _, _, hwstarB, _⟩ := hvstarM
          refine ⟨wstar, hwstarB, fun z ⟨hzT, hwkz⟩ hzM ↦ ?_⟩
          have hvstarT : vstar ∈ T.verts := hB_sub_T hvstarB
          let pxv := Classical.choose
            (Subgraph.exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 vstar hvstarT))
          have hpxv_spec := Classical.choose_spec
            (Subgraph.exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 vstar hvstarT))
          obtain ⟨pvz, hpvzT, hpvzs, hpvze⟩ :=
            Subgraph.exists_paramDipath_of_reflTransGen hvstarT (hwkz.head hvw)
          obtain ⟨pxz, hpxz_T, hpxz_s, hpxz_e, hpxz_len, _⟩ :=
            exists_concat_paramDipath_in_tree hT hpxv_spec.1 hpvzT (hpxv_spec.2.2.trans hpvzs.symm)
          let pxz_can := Classical.choose
            (Subgraph.exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 z hzT))
          have hpxz_can_spec := Classical.choose_spec
            (Subgraph.exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 z hzT))
          have hlen_z := hT.dipath_unique_len hpxz_can_spec.1 hpxz_can_spec.2.1
            hpxz_can_spec.2.2 hpxz_T (hpxz_s.trans hpxv_spec.2.1) (hpxz_e.trans hpvze)
          have hpvz_pos : 1 ≤ pvz.len := by
            by_contra h0
            have hvz_eq : vstar = z := by
              rw [← hpvzs, ← hpvze, paramDipath_startVertex_eq, paramDipath_endVertex_eq]
              exact congrArg pvz.toFun (Fin.ext (by dsimp; omega))
            exact hT.not_transGen_self vstar
              (transGen_of_step_reflTransGen hvw (hvz_eq ▸ hwkz))
          have hle_max := hvstar_max z (hM_fin.mem_toFinset.mpr hzM)
          simp only [depth, hzT, hvstarT, ↓reduceDIte] at hle_max; omega
      obtain ⟨wstar, hwstarB, hnoM⟩ := hex_wstar
      let B_sub : Set V := subtreeVerts T wstar ∩ B
      have hwstar_Bsub : wstar ∈ B_sub := ⟨⟨hB_sub_T hwstarB, .refl⟩, hwstarB⟩
      have hBsub_step : ∀ v ∈ B_sub, ∃ w ∈ T.outNeighborSet v, w ∈ B_sub := by
        intro v ⟨⟨_, hwv⟩, hvB⟩; obtain ⟨w, hvw, hwB⟩ := hB_step v hvB
        exact ⟨w, hvw, ⟨⟨(T.adj_verts hvw).2, hwv.tail hvw⟩, hwB⟩⟩
      obtain ⟨rTail, hrTail0, hrTailT, hrTailB⟩ :=
        exists_ray_in_set hT (fun _ (hv : _ ∈ B_sub) ↦ hB_sub_T hv.2) hwstar_Bsub hBsub_step
      obtain ⟨pxw, hpxwT, hpxws, hpxwe⟩ :=
        Subgraph.exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 wstar (hB_sub_T hwstarB))
      have hdisj_tail : ∀ n : ℕ, n ≠ 0 → rTail n ∉ pxw.toSubgraph.verts := by
        rintro n hn0 ⟨i, hi⟩
        have hreach1 : ReflTransGen T.Adj wstar (rTail n) := by
          rw [← hrTail0]; exact paramRay_reflTransGen_of_le rTail hrTailT (Nat.zero_le n)
        have hreach2 : ReflTransGen T.Adj (rTail n) wstar := by
          rw [← hi, ← hpxwe]; exact reflTransGen_mono (fun _ _ h ↦ hpxwT.2 h)
            (paramDipath_reflTransGen pxw (Fin.le_last i))
        rcases ReflTransGen.cases_head hreach1 with h | ⟨a, ha1, ha2⟩
        · exact hn0 (rTail.injective' (h.symm.trans hrTail0.symm))
        · exact hT.not_transGen_self wstar
            (transGen_of_step_reflTransGen ha1 (ha2.trans hreach2))
      let r : ParamRay D :=
        { toFun := fun n ↦ if h : n ≤ pxw.len then pxw.toFun ⟨n, Nat.lt_succ_of_le h⟩
            else rTail (n - pxw.len)
          injective' := by
            intro a b hab; dsimp at hab; split_ifs at hab with ha hb hb
            · exact congrArg Fin.val (pxw.injective' hab)
            · exact (hdisj_tail (b - pxw.len) (by omega) ⟨⟨a, Nat.lt_succ_of_le ha⟩, hab⟩).elim
            · exact (hdisj_tail (a - pxw.len) (by omega) ⟨⟨b, Nat.lt_succ_of_le hb⟩, hab.symm⟩).elim
            · have := rTail.injective' hab; omega
          adj' := by
            intro n
            split_ifs with h1 h2
            · exact pxw.adj' ⟨n, by omega⟩
            · have hn_eq : n = pxw.len := by omega
              have hleft : pxw.toFun ⟨n, Nat.lt_succ_of_le h1⟩ = pxw.endVertex :=
                congrArg pxw.toFun (Fin.ext (by simp [hn_eq]))
              have hsub : n + 1 - pxw.len = 1 := by omega
              rw [hleft, hpxwe, hsub, ← hrTail0]; exact rTail.adj' 0
            · omega
            · have hsub : n + 1 - pxw.len = (n - pxw.len) + 1 := by omega
              rw [hsub]; exact rTail.adj' (n - pxw.len) }
      have hr0 : r 0 = x := by
        change (if h : 0 ≤ pxw.len then pxw.toFun ⟨0, Nat.lt_succ_of_le h⟩
          else rTail (0 - pxw.len)) = x
        split_ifs with h
        · exact hpxws
        · omega
      have hrd : r pxw.len = wstar := by
        change (if h : pxw.len ≤ pxw.len then pxw.toFun ⟨pxw.len, Nat.lt_succ_of_le h⟩
          else rTail (pxw.len - pxw.len)) = wstar
        split_ifs with h
        · exact hpxwe
        · omega
      have hrT : r.toSubgraph ≤ T := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨n, rfl⟩
          change (if h : n ≤ pxw.len then pxw.toFun ⟨n, Nat.lt_succ_of_le h⟩
            else rTail (n - pxw.len)) ∈ T.verts
          split_ifs
          · exact hpxwT.1 ⟨_, rfl⟩
          · exact hrTailT.1 ⟨_, rfl⟩
        · rintro _ _ ⟨n, rfl, rfl⟩
          change T.Adj (if h : n ≤ pxw.len then pxw.toFun ⟨n, Nat.lt_succ_of_le h⟩
              else rTail (n - pxw.len))
            (if h : n + 1 ≤ pxw.len then pxw.toFun ⟨n + 1, Nat.lt_succ_of_le h⟩
              else rTail (n + 1 - pxw.len))
          split_ifs with h1 h2
          · exact hpxwT.2 ⟨⟨n, by omega⟩, rfl, rfl⟩
          · have hn_eq : n = pxw.len := by omega
            have hleft : pxw.toFun ⟨n, Nat.lt_succ_of_le h1⟩ = pxw.endVertex :=
              congrArg pxw.toFun (Fin.ext (by simp [hn_eq]))
            have hsub : n + 1 - pxw.len = 1 := by omega
            rw [hleft, hpxwe, hsub, ← hrTail0]; exact hrTailT.2 ⟨0, rfl, rfl⟩
          · omega
          · have hsub : n + 1 - pxw.len = (n - pxw.len) + 1 := by omega
            rw [hsub]; exact hrTailT.2 ⟨n - pxw.len, rfl, rfl⟩
      have hr_tail_Bsub : ∀ k : ℕ, r (pxw.len + k) ∈ B_sub := by
        intro k; rcases k with _ | k
        · simpa [hrd] using hwstar_Bsub
        · change (if h : pxw.len + (k + 1) ≤ pxw.len then _
            else rTail (pxw.len + (k + 1) - pxw.len)) ∈ B_sub
          split_ifs with h
          · omega
          · have hsub : pxw.len + (k + 1) - pxw.len = k + 1 := by omega
            rw [hsub]; exact hrTailB (k + 1)
      let R := r.toSubgraph; let Ustar : Set V := subtreeVerts T wstar ∩ U
      have hUstar_inf : Ustar.Infinite := hwstarB.2
      by_cases hRU_inf : (R.verts ∩ Ustar).Infinite
      · -- Easy subcase: infinitely many teeth already lie on the spine `R`.
        let T_teeth := R.verts ∩ Ustar
        let pTriv : T_teeth → ParamDipath D := fun t ↦
          { len := 0, toFun := fun _ ↦ t.val,
            injective' := fun a b _ ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega),
            adj' := fun i ↦ i.elim0 }
        have hpTriv_T : ∀ t : T_teeth, (pTriv t).toSubgraph ≤ T := fun t ↦
          ⟨by rintro _ ⟨_, rfl⟩; exact hrT.1 t.property.1, by rintro _ _ ⟨i, _⟩; exact i.elim0⟩
        have hpTriv_ab : ∀ t : T_teeth, (pTriv t).toSubgraph.IsABDipath R.verts {t.val} := by
          intro t; refine ⟨pTriv t, rfl, t.property.1, mem_singleton _, fun i hi0 _ ↦ ?_⟩
          have hi0' : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          exact (hi0 hi0').elim
        have hpTriv_disj : Pairwise fun t₁ t₂ ↦
            Disjoint (pTriv t₁).toSubgraph.verts (pTriv t₂).toSubgraph.verts := by
          intro t₁ t₂ hne; rw [Set.disjoint_left]; rintro z ⟨_, rfl⟩ ⟨_, hz2⟩
          exact hne (Subtype.ext hz2.symm)
        exact ⟨R ⊔ ⨆ t : T_teeth, (pTriv t).toSubgraph, T_teeth,
          inter_subset_right.trans inter_subset_right,
          Subgraph.IsOutComb.of_ray_and_teeth hT r hr0 hrT T_teeth hRU_inf
            (fun t ↦ (pTriv t).toSubgraph) hpTriv_T hpTriv_ab hpTriv_disj⟩
      · -- Off-spine subcase: infinitely many elements of `Ustar \ R.verts`.
        let U' : Set V := Ustar \ R.verts
        have hRU_fin : (R.verts ∩ Ustar).Finite := Set.not_infinite.mp hRU_inf
        have hU'_inf : U'.Infinite := by
          have heq : Ustar \ R.verts = Ustar \ (R.verts ∩ Ustar) := by
            ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
          rw [show U' = Ustar \ R.verts from rfl, heq]; exact hUstar_inf.sdiff hRU_fin
        have hex_tail : ∀ u : U', ∃ (j : ℕ) (q : ParamDipath D),
            q.toSubgraph ≤ T ∧ q.startVertex = r (pxw.len + j) ∧ q.endVertex = u.val ∧
            1 ≤ q.len ∧ q.toSubgraph.verts ∩ R.verts = {r (pxw.len + j)} ∧
            q.toSubgraph.IsABDipath R.verts {u.val} := by
          intro u
          obtain ⟨pwu, hpwuT, hpwus, hpwue⟩ :=
            Subgraph.exists_paramDipath_of_reflTransGen (hB_sub_T hwstarB) u.property.1.1.2
          obtain ⟨pxu, hpxu_T, hpxu_s, hpxu_e, hpxu_len, hpxu_fun⟩ :=
            exists_concat_paramDipath_in_tree hT hpxwT hpwuT (hpxwe.trans hpwus.symm)
          obtain ⟨k, q, rfl, hk_lt, hq_le, hqs, hqe, hinter, hab⟩ :=
            exists_tail_dipath_of_mem_notMem pxu
              ((hpxu_s.trans hpxws).symm ▸ ⟨0, hr0⟩) ((hpxu_e.trans hpwue).symm ▸ u.property.2)
          rcases hqs with ⟨m, hm⟩
          have hm_ge : pxw.len ≤ m := by
            by_contra hlt
            have hreach_mw : ReflTransGen T.Adj (r m) wstar :=
              hrd ▸ paramRay_reflTransGen_of_le r hrT (by omega)
            have hk_ge_d : pxw.len ≤ k.val := by
              by_contra hk_lt_d
              have hdrop_len : (pxu.drop k).len = pxu.len - k.val := rfl
              have hpxu_len' : pxu.len = pxw.len + pwu.len := hpxu_len
              have hk_le_w : pxw.len ≤ pxu.len := by omega
              let idx_w : Fin ((pxu.drop k).len + 1) := ⟨pxw.len - k.val, by omega⟩
              have hidx_w_eq : (pxu.drop k).toFun idx_w = wstar := by
                have hfin_eq : (⟨k.val + idx_w.val, by omega⟩ : Fin (pxu.len + 1)) =
                    ⟨pxw.len, Nat.lt_succ_of_le hk_le_w⟩ := Fin.ext (by dsimp [idx_w]; omega)
                change pxu.toFun ⟨k.val + idx_w.val, by omega⟩ = wstar
                rw [hfin_eq, hpxu_fun hpxu_len]; split_ifs with h
                · exact hpxwe
                · exact (h le_rfl).elim
              have hw_in_inter : wstar ∈ (pxu.drop k).toSubgraph.verts ∩ R.verts :=
                ⟨⟨idx_w, hidx_w_eq⟩, ⟨pxw.len, hrd⟩⟩
              rw [hinter, mem_singleton_iff] at hw_in_inter
              have hidx_0 : idx_w = 0 := (pxu.drop k).injective' (hidx_w_eq.trans hw_in_inter)
              have hval_0 := congrArg Fin.val hidx_0
              dsimp [idx_w] at hval_0; omega
            have hreach_wm : ReflTransGen T.Adj wstar (r m) := by
              have hsub_idx : (pxu.drop k).startVertex = pwu.toFun ⟨k.val - pxw.len, by omega⟩ := by
                rw [paramDipath_startVertex_eq]; dsimp [ParamDipath.drop]
                rw [hpxu_fun hpxu_len]; split_ifs with h
                · change k.val ≤ pxw.len at h
                  have hk_eq : k.val = pxw.len := by omega
                  have h1 : pxw.toFun ⟨k.val, Nat.lt_succ_of_le h⟩ = pxw.endVertex := by
                    rw [paramDipath_endVertex_eq]
                    exact congrArg pxw.toFun (Fin.ext (by dsimp; omega))
                  rw [h1, hpxwe, ← hpwus, paramDipath_startVertex_eq]
                  exact congrArg pwu.toFun (Fin.ext (by dsimp; omega))
                · exact congrArg pwu.toFun (Fin.ext rfl)
              rw [hm, hsub_idx, ← hpwus]
              exact reflTransGen_mono (fun _ _ h ↦ hpwuT.2 h)
                (paramDipath_reflTransGen pwu (Fin.zero_le _))
            rcases ReflTransGen.cases_head hreach_wm with h | ⟨a, ha1, ha2⟩
            · exact (by omega : m ≠ pxw.len) (r.injective' (h.symm.trans hrd.symm))
            · exact hT.not_transGen_self wstar
                (transGen_of_step_reflTransGen ha1 (ha2.trans hreach_mw))
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm_ge
          refine ⟨j, pxu.drop k, hq_le.trans hpxu_T, hm.symm, hqe.trans (hpxu_e.trans hpwue),
            by dsimp [ParamDipath.drop]; omega, hm ▸ hinter, (hpxu_e.trans hpwue) ▸ hab⟩
        choose jOf qOf hqOf_T hqOf_s hqOf_e hqOf_len hqOf_inter hqOf_ab using hex_tail
        have hfiber_fin : ∀ j : ℕ, {u : U' | jOf u = j}.Finite := by
          intro j; let rj := r (pxw.len + j); have hrj_Bsub := hr_tail_Bsub j
          have hrj_notM : rj ∉ M := hnoM rj hrj_Bsub.1
          have hrj_succ_B : r (pxw.len + j + 1) ∈ B := by
            have : pxw.len + j + 1 = pxw.len + (j + 1) := by omega
            rw [this]; exact (hr_tail_Bsub (j + 1)).2
          let offChildren := T.outNeighborSet rj \ {r (pxw.len + j + 1)}
          have hoff_fin : offChildren.Finite := (hinf_deg rj (hB_sub_T hrj_Bsub.2)).sdiff
          have hoff_notB : ∀ b ∈ offChildren, b ∉ B := fun b hb hbB ↦
            hrj_notM ⟨hrj_Bsub.2, r (pxw.len + j + 1), hrT.2 ⟨pxw.len + j, rfl, by ring_nf⟩,
              b, hb.1, fun heq ↦ hb.2 (mem_singleton_iff.mpr heq.symm), hrj_succ_B, hbB⟩
          have hsub_union : Subtype.val '' {u : U' | jOf u = j} ⊆
              ⋃ b ∈ offChildren, (subtreeVerts T b ∩ U) := by
            rintro _ ⟨u, rfl, rfl⟩
            have hqlen := hqOf_len u
            let b := (qOf u).toFun ⟨1, by omega⟩
            have hadj_b : T.Adj (r (pxw.len + jOf u)) b := by
              have h0 : (qOf u).toFun 0 = r (pxw.len + jOf u) := hqOf_s u
              rw [← h0]; exact (hqOf_T u).2 ⟨⟨0, by omega⟩, rfl, rfl⟩
            have hb_notR : b ∉ R.verts := fun hbR ↦ hT.1.1.ne_of_adj hadj_b
              (mem_singleton_iff.mp ((Set.ext_iff.mp (hqOf_inter u) b).mp
                ⟨⟨⟨1, by omega⟩, rfl⟩, hbR⟩)).symm
            have hb_off : b ∈ offChildren := ⟨hadj_b, fun h ↦ hb_notR ⟨pxw.len + jOf u + 1, h.symm⟩⟩
            have hu_sub : u.val ∈ subtreeVerts T b ∩ U := by
              refine ⟨⟨hUT u.property.1.2, ?_⟩, u.property.1.2⟩
              rw [← hqOf_e u]; exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T u).2 h)
                (paramDipath_reflTransGen (qOf u)
                  (show (⟨1, by omega⟩ : Fin ((qOf u).len + 1)) ≤ Fin.last (qOf u).len from by
                    change 1 ≤ (qOf u).len; omega))
            exact mem_biUnion hb_off hu_sub
          exact ((hoff_fin.biUnion fun b hb ↦ by
            by_contra hinf_b; exact hoff_notB b hb ⟨(T.adj_verts hb.1).2, hinf_b⟩).subset
              hsub_union).of_finite_image Subtype.val_injective.injOn
        have hJ_inf : (range jOf).Infinite := by
          by_contra hJ_fin
          have huniv_eq : (univ : Set U') = ⋃ j ∈ range jOf, {u : U' | jOf u = j} := by
            ext u; simp only [Set.mem_univ, mem_iUnion, Set.mem_range, mem_ofPred_eq, true_iff]
            exact ⟨jOf u, ⟨u, rfl⟩, rfl⟩
          have hfin_U' : (univ : Set U').Finite := by
            rw [huniv_eq]; exact (Set.not_infinite.mp hJ_fin).biUnion fun j _ ↦ hfiber_fin j
          have : Infinite U' := Set.infinite_coe_iff.mpr hU'_inf
          exact Set.not_infinite.mpr hfin_U' Set.infinite_univ
        choose uOfJ huOfJ_eq using fun m : range jOf ↦ m.property
        have huOfJ_inj : Function.Injective (fun m : range jOf ↦ (uOfJ m).val) := by
          intro m₁ m₂ heq; apply Subtype.ext
          rw [← huOfJ_eq m₁, ← huOfJ_eq m₂]; exact congrArg jOf (Subtype.ext heq)
        let T_teeth : Set V := range (fun m : range jOf ↦ (uOfJ m).val)
        have hT_sub : T_teeth ⊆ U := by rintro _ ⟨m, rfl⟩; exact (uOfJ m).property.1.2
        have hT_inf : T_teeth.Infinite := by
          rw [show T_teeth = (fun m : range jOf ↦ (uOfJ m).val) '' univ by rw [Set.image_univ]]
          exact Set.Infinite.image huOfJ_inj.injOn
            (Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr hJ_inf))
        choose mOf hmOf_eq using fun t : T_teeth ↦ t.property
        let uToothOf : T_teeth → U' := fun t ↦ uOfJ (mOf t)
        refine ⟨R ⊔ ⨆ t : T_teeth, (qOf (uToothOf t)).toSubgraph, T_teeth, hT_sub,
          Subgraph.IsOutComb.of_ray_and_teeth hT r hr0 hrT T_teeth hT_inf
            (fun t ↦ (qOf (uToothOf t)).toSubgraph) (fun t ↦ hqOf_T (uToothOf t))
            (fun t ↦ by rw [← hmOf_eq t]; exact hqOf_ab (uToothOf t))
            (fun t₁ t₂ hne ↦ ?_)⟩
        dsimp only; rw [Set.disjoint_left]; intro z hz₁ hz₂
        have hj_ne : jOf (uToothOf t₁) ≠ jOf (uToothOf t₂) := by
          rw [huOfJ_eq (mOf t₁), huOfJ_eq (mOf t₂)]; intro hm_eq
          exact hne (Subtype.ext ((hmOf_eq t₁).symm.trans
            ((congrArg (fun m ↦ (uOfJ m).val) (Subtype.ext hm_eq)).trans (hmOf_eq t₂))))
        have ha_ne : r (pxw.len + jOf (uToothOf t₁)) ≠ r (pxw.len + jOf (uToothOf t₂)) := fun h ↦
          hj_ne (by have := r.injective' h; omega)
        have hz_notR : z ∉ R.verts := fun hzR ↦ ha_ne
          ((mem_singleton_iff.mp ((Set.ext_iff.mp
            (hqOf_inter (uToothOf t₁)) z).mp ⟨hz₁, hzR⟩)).symm.trans
          (mem_singleton_iff.mp ((Set.ext_iff.mp
            (hqOf_inter (uToothOf t₂)) z).mp ⟨hz₂, hzR⟩)))
        have hq₁len := hqOf_len (uToothOf t₁); have hq₂len := hqOf_len (uToothOf t₂)
        let b₁ := (qOf (uToothOf t₁)).toFun ⟨1, by omega⟩
        let b₂ := (qOf (uToothOf t₂)).toFun ⟨1, by omega⟩
        have hb₁_adj : T.Adj (r (pxw.len + jOf (uToothOf t₁))) b₁ := by
          have h0 : (qOf (uToothOf t₁)).toFun 0 = r (pxw.len + jOf (uToothOf t₁)) := hqOf_s _
          rw [← h0]; exact (hqOf_T _).2 ⟨⟨0, by omega⟩, rfl, rfl⟩
        have hb₂_adj : T.Adj (r (pxw.len + jOf (uToothOf t₂))) b₂ := by
          have h0 : (qOf (uToothOf t₂)).toFun 0 = r (pxw.len + jOf (uToothOf t₂)) := hqOf_s _
          rw [← h0]; exact (hqOf_T _).2 ⟨⟨0, by omega⟩, rfl, rfl⟩
        have hb₁_notR : b₁ ∉ R.verts := fun hbR ↦ hT.1.1.ne_of_adj hb₁_adj (mem_singleton_iff.mp
          ((Set.ext_iff.mp (hqOf_inter _) b₁).mp ⟨⟨⟨1, by omega⟩, rfl⟩, hbR⟩)).symm
        have hb₂_notR : b₂ ∉ R.verts := fun hbR ↦ hT.1.1.ne_of_adj hb₂_adj (mem_singleton_iff.mp
          ((Set.ext_iff.mp (hqOf_inter _) b₂).mp ⟨⟨⟨1, by omega⟩, rfl⟩, hbR⟩)).symm
        have hb₁_z : ReflTransGen T.Adj b₁ z := by
          rcases hz₁ with ⟨i, hz₁_eq⟩
          have hi_ge : 1 ≤ i.val := by
            by_contra h0
            have hi0 : i.val = 0 := Nat.eq_zero_of_not_pos h0
            have hi_eq : i = 0 := Fin.ext hi0
            rw [hi_eq] at hz₁_eq
            exact hz_notR ⟨pxw.len + jOf (uToothOf t₁), (hqOf_s _).symm.trans hz₁_eq⟩
          rw [← hz₁_eq]
          exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T _).2 h)
            (paramDipath_reflTransGen (qOf (uToothOf t₁)) (Fin.le_def.mpr hi_ge))
        have hb₂_z : ReflTransGen T.Adj b₂ z := by
          rcases hz₂ with ⟨i, hz₂_eq⟩
          have hi_ge : 1 ≤ i.val := by
            by_contra h0
            have hi0 : i.val = 0 := Nat.eq_zero_of_not_pos h0
            have hi_eq : i = 0 := Fin.ext hi0
            rw [hi_eq] at hz₂_eq
            exact hz_notR ⟨pxw.len + jOf (uToothOf t₂), (hqOf_s _).symm.trans hz₂_eq⟩
          rw [← hz₂_eq]
          exact reflTransGen_mono (fun _ _ h ↦ (hqOf_T _).2 h)
            (paramDipath_reflTransGen (qOf (uToothOf t₂)) (Fin.le_def.mpr hi_ge))
        rcases lt_trichotomy (jOf (uToothOf t₁)) (jOf (uToothOf t₂)) with hlt | heq | hgt
        · exact hT.not_reflTransGen_and_of_adj_ne hb₁_adj
            (hrT.2 ⟨pxw.len + jOf (uToothOf t₁), rfl, by ring_nf⟩)
            (fun h ↦ hb₁_notR ⟨pxw.len + jOf (uToothOf t₁) + 1, h.symm⟩) z
            ⟨hb₁_z, (paramRay_reflTransGen_of_le r hrT (by omega)).trans (hb₂_z.head hb₂_adj)⟩
        · exact hj_ne heq
        · exact hT.not_reflTransGen_and_of_adj_ne hb₂_adj
            (hrT.2 ⟨pxw.len + jOf (uToothOf t₂), rfl, by ring_nf⟩)
            (fun h ↦ hb₂_notR ⟨pxw.len + jOf (uToothOf t₂) + 1, h.symm⟩) z
            ⟨hb₂_z, (paramRay_reflTransGen_of_le r hrT (by omega)).trans (hb₁_z.head hb₁_adj)⟩

/-- **Directed Star-Comb Lemma (in-version)**: If `U` is an infinite set of vertices in a digraph
`D` from every element of which `x` is reachable, then `D` contains either an in-comb rooted at
`x` with infinite tooth set `T ⊆ U`, or a subdivided infinite in-star with center `c` and infinite
leaf set `L ⊆ U`. -/
theorem exists_inComb_or_subdividedInStar (D : Digraph V) {x : V} {U : Set V}
    (hU : U.Infinite) (hreach : ∀ u ∈ U, Nonempty (TauCeti.ArrowWalk D.AdjHom u x)) :
    (∃ (C : Subgraph D) (T : Set V), T ⊆ U ∧ C.IsInComb x T) ∨
      (∃ (S : Subgraph D) (c : V) (L : Set V), L ⊆ U ∧ S.IsSubdividedInfiniteInStar c L) := by
  have hreach_rev : ∀ u ∈ U, Nonempty (TauCeti.ArrowWalk D.reverse.AdjHom x u) := by
    intro u hu
    rw [Digraph.nonempty_arrowWalk_iff_reflTransGen, Digraph.reflTransGen_reverse_iff]
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp (hreach u hu)
  rcases exists_outComb_or_subdividedOutStar D.reverse hU hreach_rev with
    ⟨C', T, hTU, hC'⟩ | ⟨S', c, L, hLU, hS'⟩
  · exact Or.inl ⟨C'.reverse, T, hTU, hC'⟩
  · exact Or.inr ⟨S'.reverse, c, L, hLU, hS'⟩

end StarCombLemma

end Digraph
