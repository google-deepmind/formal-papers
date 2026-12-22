module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Finset.Max

/-!
# Separators in Edge-Maximal Kuratowski-Planar Graphs

Purely combinatorial separator infrastructure for finite edge-maximal Kuratowski-planar graphs:

1. Every finite Kuratowski-planar graph extends to an edge-maximal Kuratowski-planar graph `M`.
2. For `|V| ≥ 4`, an edge-maximal Kuratowski-planar graph `M` is `2`-vertex-connected.
3. Every `2`-separator `{x, y}` of an edge-maximal Kuratowski-planar graph `M` on `|V| ≥ 4`
   vertices satisfies `M.Adj x y` and partitions `V \ {x, y}` into two nonempty separated sets.
-/

@[expose] public section

namespace SimpleGraph

section MaximalKuratowskiPlanar

variable {V W : Type*}

private lemma eq_of_fromEdgeSet_singleton {u v a b : V}
    (h : (SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) :=
  Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1)

private lemma walk_cast_graph {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) {u v : V}
    (p : G₁.Walk u v) : ∃ q : G₂.Walk u v, q.support = p.support := by
  subst h; exact ⟨p, rfl⟩

private lemma walk_of_induce {G : SimpleGraph V} {S : Set V} {u v : S}
    (p : (G.induce S).Walk u v) :
    ∃ q : G.Walk u.val v.val, q.support = p.support.map Subtype.val := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b c h _ ih =>
    obtain ⟨q, hq⟩ := ih
    have h' : G.Adj a.val b.val := h
    exact ⟨Walk.cons h' q, by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hq]⟩

private def walk_to_induce {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (h : ∀ x ∈ p.support, x ∈ S),
      (G.induce S).Walk ⟨u, h u p.start_mem_support⟩ ⟨v, h v p.end_mem_support⟩
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ a b c hadj r, h =>
    have hadj' : (G.induce S).Adj ⟨a, h a (List.mem_cons_self ..)⟩
        ⟨b, h b (List.mem_cons_of_mem _ r.start_mem_support)⟩ := hadj
    Walk.cons hadj' (walk_to_induce r (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

private def walk_induce_subset {G : SimpleGraph V} {S T : Set V} :
    ∀ {u v : S} (p : (G.induce S).Walk u v) (h : ∀ x ∈ p.support, x.val ∈ T),
      (G.induce T).Walk ⟨u.val, h u p.start_mem_support⟩ ⟨v.val, h v p.end_mem_support⟩
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ a b c hadj r, h =>
    have hadj' : (G.induce T).Adj ⟨a.val, h a (List.mem_cons_self ..)⟩
        ⟨b.val, h b (List.mem_cons_of_mem _ r.start_mem_support)⟩ := hadj
    Walk.cons hadj' (walk_induce_subset r (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

private lemma head_eq_of_support_cons {G : SimpleGraph V} {u v hd : V} {tl : List V}
    (p : G.Walk u v) (hs : p.support = hd :: tl) : hd = u := by
  cases p <;> simp_all

private lemma isVertexConnected_three_completeGraph_fin5 :
    (completeGraph (Fin 5)).IsVertexConnected 3 := by
  rw [isVertexConnected_top_iff]
  have hcard : ENat.card (Fin 5) = 5 := by simp
  rw [hcard]
  decide

private lemma isVertexConnected_three_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexConnected 3 := by
  rw [isVertexConnected_iff]
  refine ⟨by
      have hcard : ENat.card (Fin 3 ⊕ Fin 3) = 6 := by simp
      rw [hcard]; decide,
    fun S hS ↦ ?_⟩
  have hSfin : S.Finite := Set.toFinite S
  have hScard : S.ncard < 3 := by
    have h1 : (S.ncard : ℕ∞) = S.encard := hSfin.cast_ncard_eq
    exact_mod_cast h1.trans_lt hS
  have hex_l : ∃ a : Fin 3, Sum.inl a ∉ S := by
    by_contra h
    push Not at h
    have hsub : (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)) ⊆ S := by
      rintro _ ⟨a, rfl⟩; exact h a
    have hle := Set.ncard_le_ncard hsub hSfin
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hle
    omega
  have hex_r : ∃ b : Fin 3, Sum.inr b ∉ S := by
    by_contra h
    push Not at h
    have hsub : (Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) ⊆ S := by
      rintro _ ⟨b, rfl⟩; exact h b
    have hle := Set.ncard_le_ncard hsub hSfin
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hle
    omega
  obtain ⟨a₀, ha₀⟩ := hex_l
  obtain ⟨b₀, hb₀⟩ := hex_r
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hreach_l : ∀ (a : Fin 3) (ha : Sum.inl a ∉ S),
      ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Reachable ⟨Sum.inl a, ha⟩
        ⟨Sum.inr b₀, hb₀⟩ := fun a ha ↦
    Adj.reachable (by simp [completeBipartiteGraph_adj])
  have hreach_r : ∀ (b : Fin 3) (hb : Sum.inr b ∉ S),
      ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Reachable ⟨Sum.inr b, hb⟩
        ⟨Sum.inl a₀, ha₀⟩ := fun b hb ↦
    Adj.reachable (by simp [completeBipartiteGraph_adj])
  have hab : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Reachable
      ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b₀, hb₀⟩ := hreach_l a₀ ha₀
  cases u with
  | inl a =>
    cases v with
    | inl a' => exact (hreach_l a hu).trans (hreach_l a' hv).symm
    | inr b' => exact (hreach_l a hu).trans (hab.symm.trans (hreach_r b' hv).symm)
  | inr b =>
    cases v with
    | inl a' => exact (hreach_r b hu).trans (hab.trans (hreach_l a' hv).symm)
    | inr b' => exact (hreach_r b hu).trans (hreach_r b' hv).symm

/-- Every finite Kuratowski-planar simple graph `G` extends to an edge-maximal Kuratowski-planar
simple graph `M ≥ G` on the same vertex type. -/
theorem exists_maximal_isKuratowskiPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) :
    ∃ M : SimpleGraph V, G ≤ M ∧ M.IsKuratowskiPlanar ∧
      ∀ u v : V, u ≠ v → ¬ M.Adj u v →
        ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun M : SimpleGraph V ↦ G ≤ M ∧ M.IsKuratowskiPlanar)
  have hS : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hG⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image (fun M : SimpleGraph V ↦ M.edgeFinset.card) hS
  obtain ⟨hGM, hMK⟩ := (Finset.mem_filter.mp hMS).2
  refine ⟨M, hGM, hMK, fun u v huv hnotadj hsupK ↦ ?_⟩
  let M' : SimpleGraph V := M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hMM' : M ≤ M' := le_sup_left
  have hM'S : M' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGM.trans hMM', hsupK⟩
  have hsub : M.edgeFinset ⊂ M'.edgeFinset := by
    rw [Finset.ssubset_iff_of_subset (SimpleGraph.edgeFinset_mono hMM')]
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [mem_edgeFinset, mem_edgeSet]
      exact Or.inr ⟨Set.mem_singleton _, huv⟩
    · rw [mem_edgeFinset, mem_edgeSet]
      exact hnotadj
  have hlt : M.edgeFinset.card < M'.edgeFinset.card := Finset.card_lt_card hsub
  have hle : M'.edgeFinset.card ≤ M.edgeFinset.card := by convert hMmax M' hM'S
  omega

private lemma walk_mem_separator_of_endpoints {G : SimpleGraph V} {A B S : Set V}
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ B → False)
    (hdisjAB : Disjoint A B) (hcover : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S)
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∈ B) :
    ∃ s ∈ S, s ∈ p.support := by
  induction p with
  | nil => exact (Set.disjoint_left.mp hdisjAB hu hv).elim
  | @cons a b c hab p ih =>
    rcases hcover b with hbA | hbB | hbS
    · obtain ⟨s, hsS, hsp⟩ := ih hbA hv
      exact ⟨s, hsS, List.mem_cons_of_mem a hsp⟩
    · exact (hsep hab hu hbB).elim
    · exact ⟨b, hbS, List.mem_cons_of_mem a p.start_mem_support⟩

private lemma exists_cross_edge_of_walk {G : SimpleGraph V} {A : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a b : V, a ∈ A ∧ b ∉ A ∧ s(a, b) ∈ p.edges := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z hxy p ih =>
    by_cases hy : y ∈ A
    · obtain ⟨a, b, ha, hb, he⟩ := ih hy hv
      exact ⟨a, b, ha, hb, List.mem_cons_of_mem _ he⟩
    · exact ⟨x, y, hu, hy, List.mem_cons_self⟩

private lemma walk_eq_cons_nil_of_edge_endpoints {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hq : q.IsPath) (he : s(u, v) ∈ q.edges) :
    q.length = 1 := by
  cases q with
  | nil => simp at he
  | @cons _ t _ hwt r =>
    cases r with
    | nil => rfl
    | @cons _ t' _ h' r' =>
      exfalso
      have hnd := hq.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp he with hhead | htail
      · rcases Sym2.eq_iff.mp hhead with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hnd.2.1 (by simp [Walk.end_mem_support])
        · exact hwt.ne rfl
      · exact hnd.1 (Walk.fst_mem_support_of_mem_edges _ htail)

private lemma not_mem_edges_of_internallyDisjoint {G : SimpleGraph V} {u v : V}
    {q₁ q₂ : G.Walk u v} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath) (hne : q₁ ≠ q₂)
    (hdisj : q₁.InternallyDisjoint q₂) {a b : V}
    (he₁ : s(a, b) ∈ q₁.edges) (he₂ : s(a, b) ∈ q₂.edges) : False := by
  have ha : a = u ∨ a = v :=
    Walk.internallyDisjoint_def.mp hdisj a (Walk.fst_mem_support_of_mem_edges q₁ he₁)
      (Walk.fst_mem_support_of_mem_edges q₂ he₂)
  have hb : b = u ∨ b = v :=
    Walk.internallyDisjoint_def.mp hdisj b (Walk.snd_mem_support_of_mem_edges q₁ he₁)
      (Walk.snd_mem_support_of_mem_edges q₂ he₂)
  have hab_ne : a ≠ b := (q₁.adj_of_mem_edges he₁).ne
  have hseq : s(a, b) = s(u, v) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab_ne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab_ne rfl).elim
  rw [hseq] at he₁ he₂
  have h1 := walk_eq_cons_nil_of_edge_endpoints q₁ hq₁ he₁
  have h2 := walk_eq_cons_nil_of_edge_endpoints q₂ hq₂ he₂
  cases q₁ with
  | nil => simp at h1
  | cons _ r₁ =>
    cases r₁ with
    | nil =>
      cases q₂ with
      | nil => simp at h2
      | cons _ r₂ =>
        cases r₂ with
        | nil => exact hne rfl
        | cons _ _ => simp at h2
    | cons _ _ => simp at h1

private lemma walk_avoids_outside_of_bridge {M : SimpleGraph V} {u v : V}
    {A : Set V} (huA : u ∈ A) (hvA : v ∉ A)
    (hnoM : ∀ ⦃a b : V⦄, M.Adj a b → a ∈ A → b ∉ A → False)
    {x y : V} (p : (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk x y)
    (hp : p.IsPath) (hxA : x ∈ A) (hyA : y ∈ A) :
    ∀ w ∈ p.support, w ∈ A := by
  classical
  let M' := M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hedge_unique : ∀ ⦃a b : V⦄, M'.Adj a b → a ∈ A → b ∉ A → a = u ∧ b = v := by
    intro a b hab ha hb
    rcases hab with hM | hE
    · exact (hnoM hM ha hb).elim
    · rcases eq_of_fromEdgeSet_singleton hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (hb huA).elim
  intro w hw
  by_contra hwA
  let h1 := p.takeUntil w hw
  let h2 := p.dropUntil w hw
  obtain ⟨a₁, b₁, ha₁, hb₁, he₁⟩ := exists_cross_edge_of_walk h1 hxA hwA
  obtain ⟨a₂, b₂, ha₂, hb₂, he₂⟩ := exists_cross_edge_of_walk h2.reverse hyA hwA
  have ⟨ha₁u, hb₁v⟩ := hedge_unique (h1.adj_of_mem_edges he₁) ha₁ hb₁
  have ⟨ha₂u, hb₂v⟩ := hedge_unique (h2.reverse.adj_of_mem_edges he₂) ha₂ hb₂
  rw [ha₁u, hb₁v] at he₁
  rw [ha₂u, hb₂v] at he₂
  have he₂' : s(u, v) ∈ h2.edges := by rwa [Walk.edges_reverse, List.mem_reverse] at he₂
  have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
  rw [← Walk.take_spec p hw, Walk.edges_append, List.nodup_append] at hnodup
  exact hnodup.2.2 s(u, v) he₁ s(u, v) he₂' rfl

private lemma walk_transfer_of_no_edge {M : SimpleGraph V} {u v : V}
    {x y : V} (p : (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk x y)
    (hno : s(u, v) ∉ p.edges) :
    ∃ q : M.Walk x y, q.support = p.support := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b c hab p ih =>
    have hne : s(a, b) ≠ s(u, v) := fun heq ↦
      hno (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inl heq.symm)
    have hMab : M.Adj a b := by
      rcases hab with hM | hE
      · exact hM
      · exact (hne (Set.mem_singleton_iff.mp hE.1)).elim
    obtain ⟨q, hq⟩ := ih (fun hmem ↦ hno (List.mem_cons_of_mem _ hmem))
    exact ⟨Walk.cons hMab q, by simp [hq]⟩

private lemma isTopologicalMinor_of_add_bridge [Finite W] {H : SimpleGraph W}
    (hH2 : H.IsVertexConnected 2) {M : SimpleGraph V} {u v : V} {A : Set V}
    (huA : u ∈ A) (hvA : v ∉ A)
    (hnoM : ∀ ⦃a b : V⦄, M.Adj a b → a ∈ A → b ∉ A → False)
    (hTM : IsTopologicalMinor H (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)})) :
    IsTopologicalMinor H M := by
  classical
  let M' := M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  obtain ⟨f, hf, P, _, hPpath, hPavoid, hPdisj⟩ := hTM
  have hWcard : 2 < Nat.card W := by
    have hle : (2 : ℕ) + 1 ≤ Nat.card W := hH2.add_one_le_natCard
    omega
  have hedge_eq : ∀ ⦃a b : V⦄, M'.Adj a b → a ∈ A → b ∉ A → a = u ∧ b = v := by
    intro a b hab ha hb
    rcases hab with hM | hE
    · exact (hnoM hM ha hb).elim
    · rcases eq_of_fromEdgeSet_singleton hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (hb huA).elim
  have hsame_side : (∀ w : W, f w ∈ A) ∨ (∀ w : W, f w ∉ A) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hboth
    have hne : w₁ ≠ w₂ := fun heq ↦ hw₁ (heq ▸ hw₂)
    obtain ⟨Q, hQinj, hQpath, hQdisj⟩ :=
      (isVertexConnected_iff_forall_exists_paths hWcard).mp hH2 w₂ w₁ hne.symm
    have hcross : ∀ {x y : W} (r : H.Walk x y), f x ∈ A → f y ∉ A →
        ∃ a b : W, ∃ hab : H.Adj a b, s(a, b) ∈ r.edges ∧ s(u, v) ∈ (P hab).edges := by
      intro x y r hx hy
      induction r with
      | nil => exact (hy hx).elim
      | @cons a b c hab r ih =>
        by_cases hfb : f b ∈ A
        · obtain ⟨a', b', hab', he', huv'⟩ := ih hfb hy
          exact ⟨a', b', hab', List.mem_cons_of_mem _ he', huv'⟩
        · obtain ⟨x', y', hx', hy', he'⟩ := exists_cross_edge_of_walk (P hab) hx hfb
          have ⟨hx'u, hy'v⟩ := hedge_eq ((P hab).adj_of_mem_edges he') hx' hy'
          rw [hx'u, hy'v] at he'
          exact ⟨a, b, hab, List.mem_cons_self, he'⟩
    obtain ⟨a₁, b₁, hab₁, he₁q, huv₁⟩ := hcross (Q 0) hw₂ hw₁
    obtain ⟨a₂, b₂, hab₂, he₂q, huv₂⟩ := hcross (Q 1) hw₂ hw₁
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hene : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦
      not_mem_edges_of_internallyDisjoint (hQpath 0) (hQpath 1) (hQinj.ne h01)
        (hQdisj h01) he₁q (heq ▸ he₂q)
    have hdu := hPdisj hab₁ hab₂ hene u (Walk.fst_mem_support_of_mem_edges _ huv₁)
      (Walk.fst_mem_support_of_mem_edges _ huv₂)
    have hdv := hPdisj hab₁ hab₂ hene v (Walk.snd_mem_support_of_mem_edges _ huv₁)
      (Walk.snd_mem_support_of_mem_edges _ huv₂)
    have huv_ne : u ≠ v := fun heq ↦ hvA (heq ▸ huA)
    rcases hdu.1 with h1 | h1 <;> rcases hdv.1 with h2 | h2
    · exact huv_ne (h1.trans h2.symm)
    · rcases hdu.2 with h3 | h3 <;> rcases hdv.2 with h4 | h4
      · exact huv_ne (h3.trans h4.symm)
      · exact hene (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4)])
      · exact hene (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4), Sym2.eq_swap])
      · exact huv_ne (h3.trans h4.symm)
    · rcases hdu.2 with h3 | h3 <;> rcases hdv.2 with h4 | h4
      · exact huv_ne (h3.trans h4.symm)
      · exact hene (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4), Sym2.eq_swap])
      · exact hene (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4)])
      · exact huv_ne (h3.trans h4.symm)
    · exact huv_ne (h1.trans h2.symm)
  have hno_bridge : ∀ ⦃x y : W⦄ (h : H.Adj x y), s(u, v) ∉ (P h).edges := by
    intro x y h huv_mem
    rcases hsame_side with hallA | hallAc
    · have hall := walk_avoids_outside_of_bridge huA hvA hnoM (P h) (hPpath h) (hallA x) (hallA y)
      exact hvA (hall v (Walk.snd_mem_support_of_mem_edges _ huv_mem))
    · have hnoM' : ∀ ⦃a b : V⦄, M.Adj a b → a ∈ Aᶜ → b ∉ Aᶜ → False := fun a b hab ha hb ↦
        hnoM hab.symm (by simpa using hb) ha
      have hM'eq : M' = M ⊔ SimpleGraph.fromEdgeSet {s(v, u)} := by
        simp only [M', Sym2.eq_swap]
      obtain ⟨p', hp'sup⟩ := walk_cast_graph hM'eq (P h)
      have hp'path : p'.IsPath := Walk.IsPath.mk' (by rw [hp'sup]; exact (hPpath h).support_nodup)
      have hall := walk_avoids_outside_of_bridge (A := Aᶜ) (u := v) (v := u) hvA
        (by simpa using huA) hnoM' p' hp'path (hallAc x) (hallAc y)
      have hu_mem : u ∈ p'.support := by
        rw [hp'sup]; exact Walk.fst_mem_support_of_mem_edges _ huv_mem
      exact (hall u hu_mem) huA
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf
    (fun x y h ↦ (walk_transfer_of_no_edge (P h) (hno_bridge h)).choose) ?_ ?_ ?_⟩
  · intro x y h
    exact Walk.IsPath.mk' (by
      rw [(walk_transfer_of_no_edge (P h) (hno_bridge h)).choose_spec]
      exact (hPpath h).support_nodup)
  · intro x y h w hw
    exact hPavoid h w ((walk_transfer_of_no_edge (P h) (hno_bridge h)).choose_spec ▸ hw)
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne z hz₁ hz₂
    exact hPdisj h₁ h₂ hne z
      ((walk_transfer_of_no_edge (P h₁) (hno_bridge h₁)).choose_spec ▸ hz₁)
      ((walk_transfer_of_no_edge (P h₂) (hno_bridge h₂)).choose_spec ▸ hz₂)

private lemma no_three_disjoint_across_two_cut [Finite W] {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) {G : SimpleGraph V} {f : W → V}
    (hM : IsTopologicalMinorModel H G f) {A B S : Set V}
    (hS : S.ncard ≤ 2) (hSfin : S.Finite)
    (hdisjAB : Disjoint A B) (hdisjAS : Disjoint A S) (hdisjBS : Disjoint B S)
    (hcover : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ B → False)
    {w₁ w₂ : W} (hw₁ : f w₁ ∈ A) (hw₂ : f w₂ ∈ B) : False := by
  classical
  obtain ⟨hf, P, _, _, hPavoid, hPdisj⟩ := hM
  have hWcard : 3 < Nat.card W := by
    have hle : (3 : ℕ) + 1 ≤ Nat.card W := hH3.add_one_le_natCard
    omega
  have hne : w₁ ≠ w₂ := fun heq ↦ Set.disjoint_left.mp hdisjAB hw₁ (heq ▸ hw₂)
  obtain ⟨Q, hQinj, hQpath, hQdisj⟩ :=
    (isVertexConnected_iff_forall_exists_paths hWcard).mp hH3 w₁ w₂ hne
  have hwalk : ∀ {a b : W} (r : H.Walk a b),
      ∃ g : G.Walk (f a) (f b),
        ∀ z ∈ g.support, z = f a ∨ z = f b ∨
          (∃ w ∈ r.support, w ≠ a ∧ w ≠ b ∧ z = f w) ∨
          (∃ u v : W, ∃ huv : H.Adj u v, s(u, v) ∈ r.edges ∧ z ∈ (P huv).support ∧
            z ≠ f u ∧ z ≠ f v) := by
    intro a b r
    induction r with
    | nil => exact ⟨Walk.nil, fun z hz ↦ Or.inl (by simpa using hz)⟩
    | @cons x y c hxy r ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨(P hxy).append g, fun z hz ↦ ?_⟩
      by_cases hzx : z = f x
      · exact Or.inl hzx
      by_cases hzc : z = f c
      · exact Or.inr (Or.inl hzc)
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hz2
      · by_cases hzy : z = f y
        · exact Or.inr (Or.inr (Or.inl ⟨y, List.mem_cons_of_mem x r.start_mem_support,
            fun h ↦ hzx (hzy.trans (congrArg f h)),
            fun h ↦ hzc (hzy.trans (congrArg f h)), hzy⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, y, hxy, List.mem_cons_self, hz1, hzx, hzy⟩))
      · rcases hg z (List.mem_of_mem_tail hz2) with hzy | hzc' | ⟨w, hwr, _, _, rfl⟩ |
            ⟨u, v, huv, he, hzP, hzu, hzv⟩
        · exact Or.inr (Or.inr (Or.inl ⟨y, List.mem_cons_of_mem x r.start_mem_support,
            fun h ↦ hzx (hzy.trans (congrArg f h)),
            fun h ↦ hzc (hzy.trans (congrArg f h)), hzy⟩))
        · exact (hzc hzc').elim
        · exact Or.inr (Or.inr (Or.inl ⟨w, List.mem_cons_of_mem x hwr,
            fun h ↦ hzx (congrArg f h), fun h ↦ hzc (congrArg f h), rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u, v, huv, List.mem_cons_of_mem _ he, hzP, hzu, hzv⟩))
  have hpick : ∀ i : Fin 3, ∃ s ∈ S,
      (∃ w ∈ (Q i).support, w ≠ w₁ ∧ w ≠ w₂ ∧ s = f w) ∨
      (∃ u v : W, ∃ huv : H.Adj u v, s(u, v) ∈ (Q i).edges ∧ s ∈ (P huv).support ∧
        s ≠ f u ∧ s ≠ f v) := by
    intro i
    obtain ⟨g, hg⟩ := hwalk (Q i)
    obtain ⟨s, hsS, hsg⟩ := walk_mem_separator_of_endpoints hsep hdisjAB hcover g hw₁ hw₂
    rcases hg s hsg with rfl | rfl | h1 | h2
    · exact (Set.disjoint_left.mp hdisjAS hw₁ hsS).elim
    · exact (Set.disjoint_left.mp hdisjBS hw₂ hsS).elim
    · exact ⟨s, hsS, Or.inl h1⟩
    · exact ⟨s, hsS, Or.inr h2⟩
  choose s hsS hsprop using hpick
  have hsinj : Function.Injective s := by
    intro i j heq
    by_contra hij
    have hp₁ := hsprop i
    have hp₂ := hsprop j
    rw [heq] at hp₁
    rcases hp₁ with ⟨w, hw1, hne1, hne2, hs1⟩ | ⟨u₁, v₁, huv₁, he₁, hsP₁, hsu₁, hsv₁⟩
    · rcases hp₂ with ⟨w', hw2, _, _, hs2⟩ | ⟨u₂, v₂, huv₂, _, hsP₂, hsu₂, hsv₂⟩
      · obtain rfl : w = w' := hf (hs1.symm.trans hs2)
        rcases Walk.internallyDisjoint_def.mp (hQdisj hij) w hw1 hw2 with rfl | rfl
        · exact hne1 rfl
        · exact hne2 rfl
      · rw [hs1] at hsP₂ hsu₂ hsv₂
        rcases hPavoid huv₂ w hsP₂ with rfl | rfl
        · exact hsu₂ rfl
        · exact hsv₂ rfl
    · rcases hp₂ with ⟨w', _, _, _, hs2⟩ | ⟨u₂, v₂, huv₂, he₂, hsP₂, hsu₂, hsv₂⟩
      · rw [hs2] at hsP₁ hsu₁ hsv₁
        rcases hPavoid huv₁ w' hsP₁ with rfl | rfl
        · exact hsu₁ rfl
        · exact hsv₁ rfl
      · have hseq : s(u₁, v₁) = s(u₂, v₂) := by
          by_contra hne_e
          rcases (hPdisj huv₁ huv₂ hne_e _ hsP₁ hsP₂).1 with h1 | h1
          · exact hsu₁ h1
          · exact hsv₁ h1
        exact not_mem_edges_of_internallyDisjoint (hQpath i) (hQpath j) (hQinj.ne hij)
          (hQdisj hij) he₁ (hseq ▸ he₂)
  let img : Finset V := Finset.univ.image s
  have himg_card : img.card = 3 := by
    rw [Finset.card_image_of_injective _ hsinj, Finset.card_fin]
  have himg_sub : (img : Set V) ⊆ S := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_image] at hv
    rcases hv with ⟨i, _, rfl⟩
    exact hsS i
  have hle := Set.ncard_le_ncard himg_sub hSfin
  rw [Set.ncard_coe_finset, himg_card] at hle
  omega

private lemma walk_replace_ordered [DecidableEq V] {G : SimpleGraph V} {x y a b : V}
    (p : G.Walk x y) (hp : p.IsPath) (ha : a ∈ p.support)
    (hb : b ∈ (p.dropUntil a ha).support) (hab : G.Adj a b) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.support ⊆ p.support ∧
      ∀ e ∈ q.edges, e ∈ (p.takeUntil a ha).edges ∨
        e ∈ ((p.dropUntil a ha).dropUntil b hb).edges ∨ e = s(a, b) := by
  let p₁ := p.takeUntil a ha
  let pmid := (p.dropUntil a ha).takeUntil b hb
  let p₂ := (p.dropUntil a ha).dropUntil b hb
  let q : G.Walk x y := p₁.append (Walk.cons hab p₂)
  have hp_eq : p = p₁.append (pmid.append p₂) := by
    rw [Walk.take_spec, Walk.take_spec]
  have hp₁p : p₁.IsPath := hp.takeUntil ha
  have hp₂p : p₂.IsPath := (hp.dropUntil ha).dropUntil hb
  have hq_path : q.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hp₁p.support_nodup, hp₂p.support_nodup, fun v hv₁ w hw₂ hvw ↦ ?_⟩
    subst hvw
    have hnd1 := hp.support_nodup
    rw [hp_eq, Walk.support_append, List.nodup_append] at hnd1
    have hne_va : v ≠ a := by
      intro hva
      have hdrop_nd := (hp.dropUntil ha).support_nodup
      rw [← Walk.take_spec (p.dropUntil a ha) hb, Walk.support_append,
        List.nodup_append] at hdrop_nd
      rw [hva] at hw₂
      cases hp2s : p₂.support with
      | nil => exact (Walk.support_ne_nil p₂ hp2s).elim
      | cons hd tl =>
        have hhd : hd = b := head_eq_of_support_cons p₂ hp2s
        rw [hp2s, List.mem_cons] at hw₂
        rcases hw₂ with h | htl
        · exact hab.ne (h.trans hhd)
        · exact hdrop_nd.2.2 a pmid.start_mem_support a
            (by rw [hp2s, List.tail_cons]; exact htl) rfl
    have hv_tail : v ∈ (pmid.append p₂).support.tail := by
      rw [Walk.support_append]
      have hmem_app : v ∈ pmid.support ++ p₂.support.tail := by
        cases hp2s : p₂.support with
        | nil => exact (Walk.support_ne_nil p₂ hp2s).elim
        | cons hd tl =>
          have hhd : hd = b := head_eq_of_support_cons p₂ hp2s
          rw [hp2s, List.mem_cons] at hw₂
          rcases hw₂ with rfl | htl
          · exact List.mem_append_left _ (hhd ▸ pmid.end_mem_support)
          · exact List.mem_append_right _ htl
      cases hsup : pmid.support with
      | nil => exact (Walk.support_ne_nil pmid hsup).elim
      | cons hd tl =>
        have hhd : hd = a := head_eq_of_support_cons pmid hsup
        rw [List.cons_append, List.tail_cons]
        rw [hsup, List.cons_append, List.mem_cons] at hmem_app
        exact hmem_app.resolve_left (by rwa [hhd])
    exact hnd1.2.2 v hv₁ v hv_tail rfl
  refine ⟨q, hq_path, ?_, ?_⟩
  · intro z hz
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Walk.support_takeUntil_subset_support p ha h1
    · exact Walk.support_dropUntil_subset_support p ha
        (Walk.support_dropUntil_subset_support _ hb h2)
  · intro e he
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
    rcases he with h1 | rfl | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl h2)

private lemma mem_dropUntil_or_swap [DecidableEq V] {G : SimpleGraph V} {x y a b : V}
    (p : G.Walk x y) (hp : p.IsPath) (ha : a ∈ p.support) (hb : b ∈ p.support) :
    b ∈ (p.dropUntil a ha).support ∨ a ∈ (p.dropUntil b hb).support := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha hb
    subst ha hb
    exact Or.inl (Walk.start_mem_support _)
  | @cons u v w huv r ih =>
    by_cases hau : a = u
    · subst hau
      left
      simpa [Walk.dropUntil] using hb
    · by_cases hbu : b = u
      · subst hbu
        right
        simpa [Walk.dropUntil] using ha
      · have ha' : a ∈ r.support := (List.mem_cons.mp ha).resolve_left hau
        have hb' : b ∈ r.support := (List.mem_cons.mp hb).resolve_left hbu
        simpa [Walk.dropUntil, Ne.symm hau, Ne.symm hbu] using ih hp.of_cons ha' hb'

private lemma mem_support_tail_of_ne {G : SimpleGraph V} {u v w : V} (p : G.Walk u v)
    (hwu : w ≠ u) (hw : w ∈ p.support) : w ∈ p.support.tail := by
  cases hs : p.support with
  | nil => exact (Walk.support_ne_nil p hs).elim
  | cons hd tl =>
    have hhd : hd = u := head_eq_of_support_cons p hs
    rw [hs, List.mem_cons] at hw
    exact hw.resolve_left (hhd ▸ hwu)

private lemma not_mem_takeUntil_and_dropUntil [DecidableEq V] {G : SimpleGraph V} {u v z w : V}
    (p : G.Walk u v) (hp : p.IsPath) (hz : z ∈ p.support) (hwz : w ≠ z)
    (h1 : w ∈ (p.takeUntil z hz).support) (h2 : w ∈ (p.dropUntil z hz).support) : False := by
  have hnd := hp.support_nodup
  rw [← Walk.take_spec p hz, Walk.support_append, List.nodup_append] at hnd
  exact hnd.2.2 w h1 w (mem_support_tail_of_ne _ hwz h2) rfl

private lemma exists_boundary_crossing_pair [DecidableEq V] {G : SimpleGraph V} {D : Set V}
    {x y u v z : V} (hxD : x ∉ D) (hyD : y ∉ D)
    (hbdry : ∀ ⦃w₁ w₂ : V⦄, G.Adj w₁ w₂ → w₁ ∈ D → w₂ ∉ D → w₂ = x ∨ w₂ = y)
    (p : G.Walk u v) (hp : p.IsPath) (hu : u ∉ D) (hv : v ∉ D) (hz : z ∈ p.support) (hzD : z ∈ D) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ (c₁ = x ∨ c₁ = y) ∧ (c₂ = x ∨ c₂ = y) ∧
      c₁ ∈ (p.takeUntil z hz).support ∧ c₂ ∈ (p.dropUntil z hz).support := by
  have hcross : ∀ {w₁ w₂ : V} (r : G.Walk w₁ w₂), w₁ ∉ D → w₂ ∈ D →
      ∃ c : V, (c = x ∨ c = y) ∧ c ∈ r.support := by
    intro w₁ w₂ r h1 h2
    obtain ⟨c, d, hc, hd, he⟩ := exists_cross_edge_of_walk r.reverse h2 h1
    have hd_mem : d ∈ r.support := by
      have := Walk.snd_mem_support_of_mem_edges r.reverse he
      rwa [Walk.support_reverse, List.mem_reverse] at this
    exact ⟨d, hbdry (r.reverse.adj_of_mem_edges he) hc hd, hd_mem⟩
  obtain ⟨c₁, hc₁, hc₁m⟩ := hcross (p.takeUntil z hz) hu hzD
  obtain ⟨c₂, hc₂, hc₂r⟩ := hcross (p.dropUntil z hz).reverse hv hzD
  have hc₂m : c₂ ∈ (p.dropUntil z hz).support := by
    rwa [Walk.support_reverse, List.mem_reverse] at hc₂r
  have hne : c₁ ≠ c₂ := fun heq ↦ by
    subst heq
    have hcz : c₁ ≠ z := hc₁.elim (fun h ↦ fun h' ↦ hxD (h ▸ h' ▸ hzD))
      (fun h ↦ fun h' ↦ hyD (h ▸ h' ▸ hzD))
    exact not_mem_takeUntil_and_dropUntil p hp hz hcz hc₁m hc₂m
  exact ⟨c₁, c₂, hne, hc₁, hc₂, hc₁m, hc₂m⟩

private lemma walk_replace_subpath_avoids_B {M : SimpleGraph V} {x a b : V} {A B : Set V}
    (hdisjAB : Disjoint A B) (hxB : x ∉ B) (haA : a ∈ A) (hbB : b ∈ B) (hxa : M.Adj x a)
    (hcover : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v = x)
    (hsep : ∀ ⦃u v : V⦄, M.Adj u v → u ∈ A → v ∈ B → False)
    {u v : V} (p : (M ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk u v)
    (hp : p.IsPath) (hu : u ∉ B) (hv : v ∉ B) :
    ∃ q : M.Walk u v, q.IsPath ∧ q.support ⊆ p.support := by
  classical
  let M' := M ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  by_cases hno : s(a, b) ∉ p.edges
  · obtain ⟨q, hq⟩ := walk_transfer_of_no_edge p hno
    exact ⟨q, Walk.IsPath.mk' (by rw [hq]; exact hp.support_nodup), hq ▸ List.Subset.refl _⟩
  · push Not at hno
    have ha_mem : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p hno
    have hb_mem : b ∈ p.support := Walk.snd_mem_support_of_mem_edges p hno
    have haB : a ∉ B := fun h ↦ Set.disjoint_left.mp hdisjAB haA h
    have hbdry : ∀ ⦃w₁ w₂ : V⦄, M'.Adj w₁ w₂ → w₁ ∈ B → w₂ ∉ B → w₂ = x ∨ w₂ = a := by
      intro w₁ w₂ hadj h1 h2
      rcases hadj with hM | hE
      · rcases hcover w₂ with hw2A | hw2B | rfl
        · exact (hsep hM.symm hw2A h1).elim
        · exact (h2 hw2B).elim
        · exact Or.inl rfl
      · rcases eq_of_fromEdgeSet_singleton hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (haB h1).elim
        · exact Or.inr rfl
    have hboth_of_edge : ∀ {w₁ w₂ : V} (r : M'.Walk w₁ w₂), r.IsPath →
        w₁ ∉ B → w₂ ∉ B → s(a, b) ∈ r.edges → x ∈ r.support ∧ a ∈ r.support := by
      intro w₁ w₂ r hr hw₁ hw₂ hab_r
      have hb_r : b ∈ r.support := Walk.snd_mem_support_of_mem_edges r hab_r
      obtain ⟨d₁, d₂, hne, hd₁, hd₂, hd₁m, hd₂m⟩ :=
        exists_boundary_crossing_pair hxB haB hbdry r hr hw₁ hw₂ hb_r hbB
      have h1 := Walk.support_takeUntil_subset_support r hb_r hd₁m
      have h2 := Walk.support_dropUntil_subset_support r hb_r hd₂m
      rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact (hne rfl).elim
    have hx_mem : x ∈ p.support := (hboth_of_edge p hp hu hv hno).1
    have hstep : ∀ {c₁ c₂ : V}, (c₁ = x ∧ c₂ = a ∨ c₁ = a ∧ c₂ = x) →
        M'.Adj c₁ c₂ → (hc₁ : c₁ ∈ p.support) → (hc₂ : c₂ ∈ (p.dropUntil c₁ hc₁).support) →
        ∃ q : M.Walk u v, q.IsPath ∧ q.support ⊆ p.support := by
      intro c₁ c₂ hpair hcadj hc₁ hc₂
      have hc₁B : c₁ ∉ B := hpair.elim (fun h ↦ h.1 ▸ hxB) (fun h ↦ h.1 ▸ haB)
      have hc₂B : c₂ ∉ B := hpair.elim (fun h ↦ h.2 ▸ haB) (fun h ↦ h.2 ▸ hxB)
      obtain ⟨q', hq'path, hq'sup, hq'edges⟩ := walk_replace_ordered p hp hc₁ hc₂ hcadj
      have hno_q' : s(a, b) ∉ q'.edges := by
        intro hmem
        rcases hq'edges s(a, b) hmem with h1 | h2 | h3
        · have hb1 := hboth_of_edge (p.takeUntil c₁ hc₁) (hp.takeUntil hc₁) hu hc₁B h1
          have hc₂_pre : c₂ ∈ (p.takeUntil c₁ hc₁).support := by
            rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact hb1.2
            · rw [h2]; exact hb1.1
          exact not_mem_takeUntil_and_dropUntil p hp hc₁ hcadj.ne.symm hc₂_pre hc₂
        · have hb2 := hboth_of_edge ((p.dropUntil c₁ hc₁).dropUntil c₂ hc₂)
            ((hp.dropUntil hc₁).dropUntil hc₂) hc₂B hv h2
          have hc₁_post : c₁ ∈ ((p.dropUntil c₁ hc₁).dropUntil c₂ hc₂).support := by
            let L := ((p.dropUntil c₁ hc₁).dropUntil c₂ hc₂).support
            change c₁ ∈ L
            rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact hb2.1
            · rw [h1]; exact hb2.2
          exact not_mem_takeUntil_and_dropUntil (p.dropUntil c₁ hc₁) (hp.dropUntil hc₁) hc₂
            hcadj.ne (Walk.start_mem_support _) hc₁_post
        · rcases Sym2.eq_iff.mp h3 with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [← h2] at hc₂B; exact hc₂B hbB
          · rw [← h2] at hc₁B; exact hc₁B hbB
      obtain ⟨q, hq⟩ := walk_transfer_of_no_edge q' hno_q'
      exact ⟨q, Walk.IsPath.mk' (by rw [hq]; exact hq'path.support_nodup), hq ▸ hq'sup⟩
    rcases mem_dropUntil_or_swap p hp hx_mem ha_mem with ha_after | hx_after
    · exact hstep (Or.inl ⟨rfl, rfl⟩) (Or.inl hxa) hx_mem ha_after
    · exact hstep (Or.inr ⟨rfl, rfl⟩) (Or.inl hxa.symm) ha_mem hx_after

private lemma isTopologicalMinor_of_add_cutVertex_edge [Finite W] {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) (hW5 : 5 ≤ Nat.card W)
    {M : SimpleGraph V} {x a b : V} {A B : Set V}
    (hdisjAB : Disjoint A B) (hxA : x ∉ A) (hxB : x ∉ B)
    (hcover : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v = x)
    (hsep : ∀ ⦃u v : V⦄, M.Adj u v → u ∈ A → v ∈ B → False)
    (haA : a ∈ A) (hbB : b ∈ B) (hxa : M.Adj x a) (hxb : M.Adj x b)
    (hTM : IsTopologicalMinor H (M ⊔ SimpleGraph.fromEdgeSet {s(a, b)})) :
    IsTopologicalMinor H M := by
  classical
  let M' := M ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  obtain ⟨f, hMmodel⟩ := hTM
  have hno_Aa_B : ∀ w₁ w₂ : W, f w₁ ∈ A \ {a} → f w₂ ∈ B → False := by
    intro w₁ w₂ hw₁ hw₂
    refine no_three_disjoint_across_two_cut hH3 hMmodel (A := A \ {a}) (B := B) (S := {x, a})
      (by exact (Set.ncard_insert_le x {a}).trans (by simp)) (Set.toFinite _) ?_ ?_ ?_ ?_ ?_ hw₁ hw₂
    · exact hdisjAB.mono_left Set.sdiff_subset
    · refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases hv2 with rfl | rfl
      · exact hxA hv1.1
      · exact hv1.2 rfl
    · refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases hv2 with rfl | rfl
      · exact hxB hv1
      · exact Set.disjoint_left.mp hdisjAB haA hv1
    · intro v
      rcases hcover v with hvA | hvB | rfl
      · by_cases hva : v = a
        · exact Or.inr (Or.inr (Or.inr hva))
        · exact Or.inl ⟨hvA, hva⟩
      · exact Or.inr (Or.inl hvB)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro u v huv hu hv
      rcases huv with hM | hE
      · exact hsep hM hu.1 hv
      · rcases eq_of_fromEdgeSet_singleton hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu.2 rfl
        · exact Set.disjoint_left.mp hdisjAB hu.1 hbB
  have hno_A_Bb : ∀ w₁ w₂ : W, f w₁ ∈ A → f w₂ ∈ B \ {b} → False := by
    intro w₁ w₂ hw₁ hw₂
    refine no_three_disjoint_across_two_cut hH3 hMmodel (A := A) (B := B \ {b}) (S := {x, b})
      (by exact (Set.ncard_insert_le x {b}).trans (by simp)) (Set.toFinite _) ?_ ?_ ?_ ?_ ?_ hw₁ hw₂
    · exact hdisjAB.mono_right Set.sdiff_subset
    · refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases hv2 with rfl | rfl
      · exact hxA hv1
      · exact Set.disjoint_left.mp hdisjAB hv1 hbB
    · refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases hv2 with rfl | rfl
      · exact hxB hv1.1
      · exact hv1.2 rfl
    · intro v
      rcases hcover v with hvA | hvB | rfl
      · exact Or.inl hvA
      · by_cases hvb : v = b
        · exact Or.inr (Or.inr (Or.inr hvb))
        · exact Or.inr (Or.inl ⟨hvB, hvb⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro u v huv hu hv
      rcases huv with hM | hE
      · exact hsep hM hu hv.1
      · rcases eq_of_fromEdgeSet_singleton hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv.2 rfl
        · exact Set.disjoint_left.mp hdisjAB haA hv.1
  have hside : (∀ w : W, f w ∉ B) ∨ (∀ w : W, f w ∉ A) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨wB, hwB⟩, ⟨wA, hwA⟩⟩ := hboth
    have hex3 : ∃ w₃ : W, f w₃ ≠ x ∧ f w₃ ≠ a ∧ f w₃ ≠ b := by
      by_contra h
      push Not at h
      have hsub : Set.range f ⊆ ({x, a, b} : Set V) := by
        rintro _ ⟨w, rfl⟩
        by_cases h1 : f w = x
        · exact Or.inl h1
        · by_cases h2 : f w = a
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h w h1 h2))
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_range_of_injective hMmodel.injective] at hle
      have h3 : ({x, a, b} : Set V).ncard ≤ 3 :=
        (Set.ncard_insert_le x {a, b}).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le a {b}).trans (by simp)) 1)
      omega
    obtain ⟨w₃, h3x, h3a, h3b⟩ := hex3
    rcases hcover (f w₃) with h3A | h3B | h3eq
    · exact hno_Aa_B w₃ wB ⟨h3A, h3a⟩ hwB
    · exact hno_A_Bb wA w₃ hwA ⟨h3B, h3b⟩
    · exact h3x h3eq
  obtain ⟨hf, P, _, hPpath, hPavoid, hPdisj⟩ := hMmodel
  rcases hside with hallB | hallA
  · refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf
      (fun u v h ↦ (walk_replace_subpath_avoids_B hdisjAB hxB haA hbB hxa hcover hsep
        (P h) (hPpath h) (hallB u) (hallB v)).choose) ?_ ?_ ?_⟩
    · intro u v h
      exact (walk_replace_subpath_avoids_B hdisjAB hxB haA hbB hxa hcover hsep
        (P h) (hPpath h) (hallB u) (hallB v)).choose_spec.1
    · intro u v h w hw
      exact hPavoid h w ((walk_replace_subpath_avoids_B hdisjAB hxB haA hbB hxa hcover hsep
        (P h) (hPpath h) (hallB u) (hallB v)).choose_spec.2 hw)
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
      exact hPdisj h₁ h₂ hne z
        ((walk_replace_subpath_avoids_B hdisjAB hxB haA hbB hxa hcover hsep
          (P h₁) (hPpath h₁) (hallB u₁) (hallB v₁)).choose_spec.2 hz₁)
        ((walk_replace_subpath_avoids_B hdisjAB hxB haA hbB hxa hcover hsep
          (P h₂) (hPpath h₂) (hallB u₂) (hallB v₂)).choose_spec.2 hz₂)
  · have hM'eq : M' = M ⊔ SimpleGraph.fromEdgeSet {s(b, a)} := by
      simp only [M', Sym2.eq_swap]
    have hcover' : ∀ v : V, v ∈ B ∨ v ∈ A ∨ v = x := fun v ↦ by
      rcases hcover v with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    have hsep' : ∀ ⦃u v : V⦄, M.Adj u v → u ∈ B → v ∈ A → False := fun _ _ h hu hv ↦
      hsep h.symm hv hu
    let P' : ∀ ⦃u v : W⦄, H.Adj u v → (M ⊔ SimpleGraph.fromEdgeSet {s(b, a)}).Walk (f u) (f v) :=
      fun _ _ h ↦ (walk_cast_graph hM'eq (P h)).choose
    have hP'sup : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P' h).support = (P h).support :=
      fun _ _ h ↦ (walk_cast_graph hM'eq (P h)).choose_spec
    have hP'path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P' h).IsPath := fun u v h ↦
      Walk.IsPath.mk' (by rw [hP'sup h]; exact (hPpath h).support_nodup)
    refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf
      (fun u v h ↦ (walk_replace_subpath_avoids_B hdisjAB.symm hxA hbB haA hxb hcover' hsep'
        (P' h) (hP'path h) (hallA u) (hallA v)).choose) ?_ ?_ ?_⟩
    · intro u v h
      exact (walk_replace_subpath_avoids_B hdisjAB.symm hxA hbB haA hxb hcover' hsep'
        (P' h) (hP'path h) (hallA u) (hallA v)).choose_spec.1
    · intro u v h w hw
      exact hPavoid h w (hP'sup h ▸ (walk_replace_subpath_avoids_B hdisjAB.symm hxA hbB haA hxb
        hcover' hsep' (P' h) (hP'path h) (hallA u) (hallA v)).choose_spec.2 hw)
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
      exact hPdisj h₁ h₂ hne z
        (hP'sup h₁ ▸ (walk_replace_subpath_avoids_B hdisjAB.symm hxA hbB haA hxb hcover' hsep'
          (P' h₁) (hP'path h₁) (hallA u₁) (hallA v₁)).choose_spec.2 hz₁)
        (hP'sup h₂ ▸ (walk_replace_subpath_avoids_B hdisjAB.symm hxA hbB haA hxb hcover' hsep'
          (P' h₂) (hP'path h₂) (hallA u₂) (hallA v₂)).choose_spec.2 hz₂)

/-- Every edge-maximal Kuratowski-planar simple graph on at least `4` vertices is `2`-connected. -/
theorem isVertexConnected_two_of_maximal_isKuratowskiPlanar [Finite V] {M : SimpleGraph V}
    (hMK : M.IsKuratowskiPlanar) (hcard : 4 ≤ Nat.card V)
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar) :
    M.IsVertexConnected 2 := by
  classical
  have hconn : M.Connected := by
    have hne : Nonempty V := Nat.card_pos_iff.mp (by omega) |>.1
    refine ⟨fun u v ↦ ?_⟩
    by_contra hnotreach
    let A : Set V := {w : V | M.Reachable u w}
    have huA : u ∈ A := Reachable.refl u
    have hvA : v ∉ A := hnotreach
    have huv : u ≠ v := fun heq ↦ hvA (heq ▸ huA)
    have hnotadj : ¬ M.Adj u v := fun hadj ↦ hvA hadj.reachable
    have hnoM : ∀ ⦃a b : V⦄, M.Adj a b → a ∈ A → b ∉ A → False := fun a b hab ha hb ↦
      hb (ha.trans hab.reachable)
    have hsupK : (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar := by
      refine ⟨fun h5 ↦ hMK.1 (isTopologicalMinor_of_add_bridge
          (isVertexConnected_three_completeGraph_fin5.anti (by decide)) huA hvA hnoM h5),
        fun h33 ↦ hMK.2 (isTopologicalMinor_of_add_bridge
          (isVertexConnected_three_completeBipartiteGraph_fin3.anti (by decide)) huA hvA hnoM h33)⟩
    exact hmax u v huv hnotadj hsupK
  rw [isVertexConnected_iff]
  refine ⟨by
    have h1 : (4 : ℕ∞) ≤ ENat.card V := by
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast hcard
    exact le_trans (by decide) h1, fun S hS ↦ ?_⟩
  have hSfin : S.Finite := Set.toFinite S
  have hScard : S.ncard ≤ 1 := by
    have h1 : (S.ncard : ℕ∞) = S.encard := hSfin.cast_ncard_eq
    have hlt : S.ncard < 2 := by exact_mod_cast h1.trans_lt hS
    omega
  by_cases hSempty : S = ∅
  · subst hSempty
    intro ⟨u, _⟩ ⟨v, _⟩
    obtain ⟨p⟩ := hconn u v
    exact ⟨walk_to_induce (S := (∅ᶜ : Set V)) p (fun _ _ ↦ by simp)⟩
  · obtain ⟨x, hxS⟩ := Set.ne_empty_iff_nonempty.mp hSempty
    have hSeq : S = {x} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨hxS, fun y hy ↦ ?_⟩
      by_contra hyx
      have hsub : ({x, y} : Set V) ⊆ S := Set.pair_subset hxS hy
      have hle := Set.ncard_le_ncard hsub hSfin
      rw [Set.ncard_pair (Ne.symm hyx)] at hle
      omega
    subst hSeq
    intro ⟨u, hu⟩ ⟨v, hv⟩
    by_contra hnotreach
    let A : Set V := {w : V | ∃ hw : w ≠ x, (M.induce ({x}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩}
    let B : Set V := {w : V | w ≠ x ∧ w ∉ A}
    have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
    have hxA : x ∉ A := fun ⟨hx, _⟩ ↦ hx rfl
    have hxB : x ∉ B := fun ⟨hx, _⟩ ↦ hx rfl
    have hcover : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w = x := fun w ↦ by
      by_cases hwx : w = x
      · exact Or.inr (Or.inr hwx)
      · by_cases hwA : w ∈ A
        · exact Or.inl hwA
        · exact Or.inr (Or.inl ⟨hwx, hwA⟩)
    have hsep : ∀ ⦃a' b' : V⦄, M.Adj a' b' → a' ∈ A → b' ∈ B → False := by
      intro a' b' hadj ⟨ha'x, hreach⟩ ⟨hb'x, hb'nA⟩
      exact hb'nA ⟨hb'x, hreach.trans (Adj.reachable (by exact hadj))⟩
    -- Since M is connected, x has a neighbor a ∈ A and a neighbor b ∈ B.
    have huA : u ∈ A := ⟨hu, Reachable.refl _⟩
    have hvB : v ∈ B := ⟨hv, fun ⟨_, hr⟩ ↦ hnotreach hr⟩
    have hex_a : ∃ a ∈ A, M.Adj x a := by
      obtain ⟨p⟩ := hconn x u
      obtain ⟨c, d, hc, hd, he⟩ := exists_cross_edge_of_walk p.reverse huA hxA
      have hcd : M.Adj c d := p.reverse.adj_of_mem_edges he
      rcases hcover d with hdA | hdB | rfl
      · exact (hd hdA).elim
      · exact (hsep hcd hc hdB).elim
      · exact ⟨c, hc, hcd.symm⟩
    have hex_b : ∃ b ∈ B, M.Adj x b := by
      obtain ⟨p⟩ := hconn x v
      obtain ⟨c, d, hc, hd, he⟩ := exists_cross_edge_of_walk p.reverse hvB hxB
      have hcd : M.Adj c d := p.reverse.adj_of_mem_edges he
      rcases hcover d with hdA | hdB | rfl
      · exact (hsep hcd.symm hdA hc).elim
      · exact (hd hdB).elim
      · exact ⟨c, hc, hcd.symm⟩
    obtain ⟨a, haA, hxa⟩ := hex_a
    obtain ⟨b, hbB, hxb⟩ := hex_b
    have hab_ne : a ≠ b := fun heq ↦ Set.disjoint_left.mp hdisjAB haA (heq ▸ hbB)
    have hab_notadj : ¬ M.Adj a b := fun hadj ↦ hsep hadj haA hbB
    have hsupK : (M ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsKuratowskiPlanar := by
      refine ⟨fun h5 ↦ hMK.1 (isTopologicalMinor_of_add_cutVertex_edge
          isVertexConnected_three_completeGraph_fin5 (by simp) hdisjAB hxA hxB hcover hsep
          haA hbB hxa hxb h5),
        fun h33 ↦ hMK.2 (isTopologicalMinor_of_add_cutVertex_edge
          isVertexConnected_three_completeBipartiteGraph_fin3 (by simp) hdisjAB hxA hxB hcover hsep
          haA hbB hxa hxb h33)⟩
    exact hmax a b hab_ne hab_notadj hsupK

private lemma walk_replace_single_edge_by_path {M : SimpleGraph V} {x y : V}
    (qB : M.Walk x y) (hqB : qB.IsPath)
    {u v : V} (p : (M ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk u v)
    (hp : p.IsPath)
    (hdisj : ∀ z ∈ qB.support, z ∈ p.support → z = x ∨ z = y) :
    ∃ p' : M.Walk u v, p'.IsPath ∧ p'.support ⊆ p.support ++ qB.support ∧
      (s(x, y) ∉ p.edges → p'.support = p.support) := by
  classical
  induction p with
  | nil => exact ⟨Walk.nil, Walk.IsPath.nil, by simp, fun _ ↦ rfl⟩
  | @cons a b c hab r ih =>
    have hrp : r.IsPath := hp.of_cons
    have ha_not_r : a ∉ r.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    by_cases he : s(a, b) = s(x, y)
    · have hno_r : s(x, y) ∉ r.edges := by
        intro hmem
        have hmem' : s(a, b) ∈ r.edges := by rw [he]; exact hmem
        exact ha_not_r (Walk.fst_mem_support_of_mem_edges r hmem')
      obtain ⟨rM, hrMsup⟩ := walk_transfer_of_no_edge r hno_r
      have hrMp : rM.IsPath := Walk.IsPath.mk' (by rw [hrMsup]; exact hrp.support_nodup)
      have hmem_e : s(x, y) ∈ (Walk.cons hab r).edges := by
        rw [Walk.edges_cons, List.mem_cons]; exact Or.inl he.symm
      rcases Sym2.eq_iff.mp he with ⟨hax, hby⟩ | ⟨hay, hbx⟩
      · subst hax hby
        refine ⟨qB.append rM, ?_, ?_, fun hnot ↦ (hnot hmem_e).elim⟩
        · refine Walk.IsPath.mk' ?_
          rw [Walk.support_append, List.nodup_append]
          refine ⟨hqB.support_nodup, hrMp.support_nodup.tail, fun z hz1 w hw2 hzw ↦ ?_⟩
          subst hzw
          have hzr : z ∈ r.support := hrMsup ▸ List.mem_of_mem_tail hw2
          rcases hdisj z hz1 (List.mem_cons_of_mem a hzr) with rfl | rfl
          · exact ha_not_r hzr
          · cases hs : rM.support with
            | nil => exact (Walk.support_ne_nil rM hs).elim
            | cons hd tl =>
              have hhd : hd = _ := head_eq_of_support_cons rM hs
              have hnd := hrMp.support_nodup
              rw [hs, List.nodup_cons] at hnd
              rw [hs, List.tail_cons] at hw2
              exact hnd.1 (hhd ▸ hw2)
        · intro z hz
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with h1 | h2
          · exact List.mem_append_right _ h1
          · exact List.mem_append_left _ (List.mem_cons_of_mem a (hrMsup ▸ List.mem_of_mem_tail h2))
      · subst hay hbx
        refine ⟨qB.reverse.append rM, ?_, ?_, fun hnot ↦ (hnot hmem_e).elim⟩
        · refine Walk.IsPath.mk' ?_
          rw [Walk.support_append, List.nodup_append]
          refine ⟨hqB.reverse.support_nodup, hrMp.support_nodup.tail, fun z hz1 w hw2 hzw ↦ ?_⟩
          subst hzw
          rw [Walk.support_reverse, List.mem_reverse] at hz1
          have hzr : z ∈ r.support := hrMsup ▸ List.mem_of_mem_tail hw2
          rcases hdisj z hz1 (List.mem_cons_of_mem a hzr) with rfl | rfl
          · cases hs : rM.support with
            | nil => exact (Walk.support_ne_nil rM hs).elim
            | cons hd tl =>
              have hhd : hd = _ := head_eq_of_support_cons rM hs
              have hnd := hrMp.support_nodup
              rw [hs, List.nodup_cons] at hnd
              rw [hs, List.tail_cons] at hw2
              exact hnd.1 (hhd ▸ hw2)
          · exact ha_not_r hzr
        · intro z hz
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1
            exact List.mem_append_right _ h1
          · exact List.mem_append_left _ (List.mem_cons_of_mem a (hrMsup ▸ List.mem_of_mem_tail h2))
    · have hMab : M.Adj a b := by
        rcases hab with hM | hE
        · exact hM
        · exact (he (Set.mem_singleton_iff.mp hE.1)).elim
      have hdisj' : ∀ z ∈ qB.support, z ∈ r.support → z = x ∨ z = y := fun z hz1 hz2 ↦
        hdisj z hz1 (List.mem_cons_of_mem a hz2)
      obtain ⟨r', hr'p, hr'sup, hr'eq⟩ := ih hrp hdisj'
      have ha_not_r' : a ∉ r'.support := by
        intro ha_mem
        by_cases hr_uses : s(x, y) ∈ r.edges
        · rcases List.mem_append.mp (hr'sup ha_mem) with h1 | h2
          · exact ha_not_r h1
          · rcases hdisj a h2 List.mem_cons_self with rfl | rfl
            · exact ha_not_r (Walk.fst_mem_support_of_mem_edges r hr_uses)
            · exact ha_not_r (Walk.snd_mem_support_of_mem_edges r hr_uses)
        · rw [hr'eq hr_uses] at ha_mem
          exact ha_not_r ha_mem
      refine ⟨Walk.cons hMab r', Walk.IsPath.cons hr'p ha_not_r', fun z hz ↦ ?_, fun hno ↦ ?_⟩
      · rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzr
        · exact List.mem_append_left _ List.mem_cons_self
        · rcases List.mem_append.mp (hr'sup hzr) with h1 | h2
          · exact List.mem_append_left _ (List.mem_cons_of_mem a h1)
          · exact List.mem_append_right _ h2
      · have hno_r : s(x, y) ∉ r.edges := fun h ↦ hno (List.mem_cons_of_mem _ h)
        simp [hr'eq hno_r]

private lemma exists_internal_path_in_component {M : SimpleGraph V}
    (h2 : M.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    {B : Set V} (hBne : B.Nonempty) (hxB : x ∉ B) (hyB : y ∉ B)
    (hBconn : (M.induce B).Connected)
    (hBclosed : ∀ ⦃b v : V⦄, b ∈ B → M.Adj b v → v ∈ B ∨ v = x ∨ v = y) :
    ∃ q : M.Walk x y, q.IsPath ∧ ∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ B := by
  classical
  obtain ⟨b₀, hb₀⟩ := hBne
  have hex_x : ∃ b₁ ∈ B, M.Adj x b₁ := by
    have hpre : (M.induce ({y}ᶜ : Set V)).Preconnected :=
      (isVertexConnected_iff.mp h2).2 (by rw [Set.encard_singleton]; decide)
    have hb₀y : b₀ ≠ y := fun h ↦ hyB (h ▸ hb₀)
    obtain ⟨p⟩ := hpre ⟨b₀, hb₀y⟩ ⟨x, hxy⟩
    obtain ⟨pM, hpMsup⟩ := walk_of_induce p
    have hy_not : y ∉ pM.support := by
      intro hy_mem
      rw [hpMsup, List.mem_map] at hy_mem
      rcases hy_mem with ⟨⟨w, hw⟩, _, hwy⟩
      exact hw hwy
    obtain ⟨c, d, hc, hd, he⟩ := exists_cross_edge_of_walk pM hb₀ hxB
    have hcd : M.Adj c d := pM.adj_of_mem_edges he
    rcases hBclosed hc hcd with hdB | rfl | rfl
    · exact (hd hdB).elim
    · exact ⟨c, hc, hcd.symm⟩
    · exact (hy_not (Walk.snd_mem_support_of_mem_edges pM he)).elim
  have hex_y : ∃ b₂ ∈ B, M.Adj y b₂ := by
    have hpre : (M.induce ({x}ᶜ : Set V)).Preconnected :=
      (isVertexConnected_iff.mp h2).2 (by rw [Set.encard_singleton]; decide)
    have hb₀x : b₀ ≠ x := fun h ↦ hxB (h ▸ hb₀)
    obtain ⟨p⟩ := hpre ⟨b₀, hb₀x⟩ ⟨y, hxy.symm⟩
    obtain ⟨pM, hpMsup⟩ := walk_of_induce p
    have hx_not : x ∉ pM.support := by
      intro hx_mem
      rw [hpMsup, List.mem_map] at hx_mem
      rcases hx_mem with ⟨⟨w, hw⟩, _, hwx⟩
      exact hw hwx
    obtain ⟨c, d, hc, hd, he⟩ := exists_cross_edge_of_walk pM hb₀ hyB
    have hcd : M.Adj c d := pM.adj_of_mem_edges he
    rcases hBclosed hc hcd with hdB | rfl | rfl
    · exact (hd hdB).elim
    · exact (hx_not (Walk.snd_mem_support_of_mem_edges pM he)).elim
    · exact ⟨c, hc, hcd.symm⟩
  obtain ⟨b₁, hb₁, hxb₁⟩ := hex_x
  obtain ⟨b₂, hb₂, hyb₂⟩ := hex_y
  obtain ⟨r0⟩ := hBconn ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  let r := r0.toPath
  obtain ⟨rM, hrMsup⟩ := walk_of_induce r.val
  have hrMp : rM.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [hrMsup]
    exact r.property.support_nodup.map Subtype.val_injective
  have hrM_in_B : ∀ z ∈ rM.support, z ∈ B := by
    intro z hz
    rw [hrMsup, List.mem_map] at hz
    rcases hz with ⟨⟨w, hw⟩, _, rfl⟩
    exact hw
  let q : M.Walk x y := Walk.cons hxb₁ (rM.append (Walk.cons hyb₂.symm Walk.nil))
  have hqp : q.IsPath := by
    refine Walk.IsPath.cons ?_ (fun hx_mem ↦ ?_)
    · refine Walk.IsPath.mk' ?_
      rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.nodup_append]
      refine ⟨hrMp.support_nodup, List.nodup_singleton y, fun z hz w hw hzw ↦ ?_⟩
      subst hzw
      rw [List.mem_singleton] at hw
      subst hw
      exact hyB (hrM_in_B z hz)
    · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_append, List.mem_singleton] at hx_mem
      rcases hx_mem with h1 | h2
      · exact hxB (hrM_in_B x h1)
      · exact hxy h2
  refine ⟨q, hqp, fun z hz ↦ ?_⟩
  rw [Walk.support_cons, List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact Or.inl rfl
  · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_append, List.mem_singleton] at hz
    rcases hz with h1 | rfl
    · exact Or.inr (Or.inr (hrM_in_B z h1))
    · exact Or.inr (Or.inl rfl)

private lemma isTopologicalMinor_of_add_two_sep_edge [Finite W] {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) {M : SimpleGraph V} (h2 : M.IsVertexConnected 2)
    {x y : V} (hxy : x ≠ y) {A B : Set V}
    (_hAne : A.Nonempty) (hBne : B.Nonempty)
    (hdisjAB : Disjoint A B) (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hcover : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v = x ∨ v = y)
    (hsep : ∀ ⦃u v : V⦄, M.Adj u v → u ∈ A → v ∈ B → False)
    (hBconn : (M.induce B).Connected) (hAconn_or_path : ∃ qA : M.Walk x y, qA.IsPath ∧
      ∀ z ∈ qA.support, z = x ∨ z = y ∨ z ∈ A)
    (hTM : IsTopologicalMinor H (M ⊔ SimpleGraph.fromEdgeSet {s(x, y)})) :
    IsTopologicalMinor H M := by
  classical
  let M' := M ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  obtain ⟨f, hMmodel⟩ := hTM
  have hno_cross : ∀ w₁ w₂ : W, f w₁ ∈ A → f w₂ ∈ B → False := by
    intro w₁ w₂ hw₁ hw₂
    refine no_three_disjoint_across_two_cut hH3 hMmodel (A := A) (B := B) (S := {x, y})
      (by exact (Set.ncard_insert_le x {y}).trans (by simp)) (Set.toFinite _) hdisjAB ?_ ?_ ?_ ?_
      hw₁ hw₂
    · refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases hv2 with rfl | rfl
      · exact hxA hv1
      · exact hyA hv1
    · refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases hv2 with rfl | rfl
      · exact hxB hv1
      · exact hyB hv1
    · intro v
      rcases hcover v with h1 | h2 | rfl | rfl
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · intro u v huv hu hv
      rcases huv with hM | hE
      · exact hsep hM hu hv
      · rcases eq_of_fromEdgeSet_singleton hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxA hu
        · exact hyA hu
  have hside : (∀ w : W, f w ∉ B) ∨ (∀ w : W, f w ∉ A) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨wB, hwB⟩, ⟨wA, hwA⟩⟩ := hboth
    exact hno_cross wA wB hwA hwB
  have hbuild : ∀ (D : Set V), (∀ w : W, f w ∉ D) →
      (∀ ⦃u v : V⦄, M.Adj u v → u ∈ D → v ∉ D → v = x ∨ v = y) →
      x ∉ D → y ∉ D →
      (∃ qD : M.Walk x y, qD.IsPath ∧ ∀ z ∈ qD.support, z = x ∨ z = y ∨ z ∈ D) →
      IsTopologicalMinor H M := by
    intro D hfD hDbdry hxD hyD ⟨qD, hqDp, hqDsup⟩
    obtain ⟨hf, P, hPsymm, hPpath, hPavoid, hPdisj⟩ := hMmodel
    by_cases huses : ∃ (u₀ v₀ : W) (h₀ : H.Adj u₀ v₀), s(x, y) ∈ (P h₀).edges
    · obtain ⟨u₀, v₀, h₀, hxy₀⟩ := huses
      have hnot_both : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
          ¬ (x ∈ (P h).support ∧ y ∈ (P h).support) := by
        intro u v h hne ⟨hxP, hyP⟩
        have hx0 : x ∈ (P h₀).support := Walk.fst_mem_support_of_mem_edges _ hxy₀
        have hy0 : y ∈ (P h₀).support := Walk.snd_mem_support_of_mem_edges _ hxy₀
        have hdx := hPdisj h h₀ hne x hxP hx0
        have hdy := hPdisj h h₀ hne y hyP hy0
        rcases hdx.1 with h1 | h1 <;> rcases hdy.1 with h2 | h2
        · exact hxy (h1.trans h2.symm)
        · rcases hdx.2 with h3 | h3 <;> rcases hdy.2 with h4 | h4
          · exact hxy (h3.trans h4.symm)
          · exact hne (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4)])
          · exact hne (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4), Sym2.eq_swap])
          · exact hxy (h3.trans h4.symm)
        · rcases hdx.2 with h3 | h3 <;> rcases hdy.2 with h4 | h4
          · exact hxy (h3.trans h4.symm)
          · exact hne (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4), Sym2.eq_swap])
          · exact hne (by rw [hf (h1.symm.trans h3), hf (h2.symm.trans h4)])
          · exact hxy (h3.trans h4.symm)
        · exact hxy (h1.trans h2.symm)
      have hDbdry' : ∀ ⦃w₁ w₂ : V⦄, M'.Adj w₁ w₂ → w₁ ∈ D → w₂ ∉ D → w₂ = x ∨ w₂ = y := by
        intro w₁ w₂ hadj h1 h2
        rcases hadj with hM | hE
        · exact hDbdry hM h1 h2
        · rcases eq_of_fromEdgeSet_singleton hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hxD h1).elim
          · exact (hyD h1).elim
      have hnot_D_other : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
          ∀ z ∈ (P h).support, z ∉ D := by
        intro u v h hne z hz hzD
        obtain ⟨c₁, c₂, hc_ne, hc₁, hc₂, hc₁m, hc₂m⟩ :=
          exists_boundary_crossing_pair hxD hyD hDbdry' (P h) (hPpath h) (hfD u) (hfD v) hz hzD
        have h1 := Walk.support_takeUntil_subset_support (P h) hz hc₁m
        have h2 := Walk.support_dropUntil_subset_support (P h) hz hc₂m
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
        · exact hc_ne rfl
        · exact hnot_both h hne ⟨h1, h2⟩
        · exact hnot_both h hne ⟨h2, h1⟩
        · exact hc_ne rfl
      have hnot_D_zero : ∀ z ∈ (P h₀).support, z ∉ D := by
        intro z hz hzD
        have hxz : x ≠ z := fun h ↦ hxD (h ▸ hzD)
        have hyz : y ≠ z := fun h ↦ hyD (h ▸ hzD)
        obtain ⟨c₁, c₂, _, hc₁, hc₂, hc₁m, hc₂m⟩ :=
          exists_boundary_crossing_pair hxD hyD hDbdry' (P h₀) (hPpath h₀) (hfD u₀) (hfD v₀) hz hzD
        have hspec := Walk.take_spec (P h₀) hz
        rw [← hspec, Walk.edges_append, List.mem_append] at hxy₀
        rcases hxy₀ with hpre_e | hpost_e
        · rcases hc₂ with h | h
          · rw [h] at hc₂m
            exact not_mem_takeUntil_and_dropUntil (P h₀) (hPpath h₀) hz hxz
              (Walk.fst_mem_support_of_mem_edges _ hpre_e) hc₂m
          · rw [h] at hc₂m
            exact not_mem_takeUntil_and_dropUntil (P h₀) (hPpath h₀) hz hyz
              (Walk.snd_mem_support_of_mem_edges _ hpre_e) hc₂m
        · rcases hc₁ with h | h
          · rw [h] at hc₁m
            exact not_mem_takeUntil_and_dropUntil (P h₀) (hPpath h₀) hz hxz
              hc₁m (Walk.fst_mem_support_of_mem_edges _ hpost_e)
          · rw [h] at hc₁m
            exact not_mem_takeUntil_and_dropUntil (P h₀) (hPpath h₀) hz hyz
              hc₁m (Walk.snd_mem_support_of_mem_edges _ hpost_e)
      have hdisj_all : ∀ ⦃u v : W⦄ (h : H.Adj u v) (z : V),
          z ∈ qD.support → z ∈ (P h).support → z = x ∨ z = y := by
        intro u v h z hzq hzp
        rcases hqDsup z hzq with rfl | rfl | hzD
        · exact Or.inl rfl
        · exact Or.inr rfl
        · by_cases hne : s(u, v) = s(u₀, v₀)
          · rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hnot_D_zero z hzp hzD).elim
            · have : z ∈ (P h₀).support := by
                rw [hPsymm h₀] at hzp; rwa [Walk.support_reverse, List.mem_reverse] at hzp
              exact (hnot_D_zero z this hzD).elim
          · exact (hnot_D_other h hne z hzp hzD).elim
      let Q : ∀ ⦃u v : W⦄, H.Adj u v → M.Walk (f u) (f v) := fun u v h ↦
        (walk_replace_single_edge_by_path qD hqDp (P h) (hPpath h) (hdisj_all h)).choose
      have hQspec := fun ⦃u v : W⦄ (h : H.Adj u v) ↦
        (walk_replace_single_edge_by_path qD hqDp (P h) (hPpath h) (hdisj_all h)).choose_spec
      refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf Q (fun _ _ h ↦ (hQspec h).1) ?_ ?_⟩
      · intro u v h w hw
        rcases List.mem_append.mp ((hQspec h).2.1 hw) with h1 | h2
        · exact hPavoid h w h1
        · rcases hqDsup (f w) h2 with hwx | hwy | hwD
          · by_cases hne : s(u, v) = s(u₀, v₀)
            · have hno_or : s(x, y) ∈ (P h).edges := by
                rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hxy₀
                · rw [hPsymm h₀, Walk.edges_reverse, List.mem_reverse]; exact hxy₀
              exact hPavoid h w (hwx ▸ Walk.fst_mem_support_of_mem_edges _ hno_or)
            · have hno_e : s(x, y) ∉ (P h).edges := fun he ↦ hnot_both h hne
                ⟨Walk.fst_mem_support_of_mem_edges _ he, Walk.snd_mem_support_of_mem_edges _ he⟩
              exact hPavoid h w ((hQspec h).2.2 hno_e ▸ hw)
          · by_cases hne : s(u, v) = s(u₀, v₀)
            · have hno_or : s(x, y) ∈ (P h).edges := by
                rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hxy₀
                · rw [hPsymm h₀, Walk.edges_reverse, List.mem_reverse]; exact hxy₀
              exact hPavoid h w (hwy ▸ Walk.snd_mem_support_of_mem_edges _ hno_or)
            · have hno_e : s(x, y) ∉ (P h).edges := fun he ↦ hnot_both h hne
                ⟨Walk.fst_mem_support_of_mem_edges _ he, Walk.snd_mem_support_of_mem_edges _ he⟩
              exact hPavoid h w ((hQspec h).2.2 hno_e ▸ hw)
          · exact (hfD w hwD).elim
      · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
        have hQ_eq_P : ∀ ⦃u v : W⦄ (h : H.Adj u v), s(u, v) ≠ s(u₀, v₀) →
            (Q h).support = (P h).support := fun u v h hne0 ↦
          (hQspec h).2.2 (fun he ↦ hnot_both h hne0
            ⟨Walk.fst_mem_support_of_mem_edges _ he, Walk.snd_mem_support_of_mem_edges _ he⟩)
        have hQ_sub : ∀ ⦃u v : W⦄ (h : H.Adj u v), z ∈ (Q h).support → z ∉ D →
            z ∈ (P h).support := by
          intro u v h hzQ hzD
          by_cases hne0 : s(u, v) = s(u₀, v₀)
          · rcases List.mem_append.mp ((hQspec h).2.1 hzQ) with h1 | h2
            · exact h1
            · have hmem_e : s(x, y) ∈ (P h).edges := by
                rcases Sym2.eq_iff.mp hne0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hxy₀
                · rw [hPsymm h₀, Walk.edges_reverse, List.mem_reverse]; exact hxy₀
              rcases hqDsup z h2 with rfl | rfl | hzD'
              · exact Walk.fst_mem_support_of_mem_edges _ hmem_e
              · exact Walk.snd_mem_support_of_mem_edges _ hmem_e
              · exact (hzD hzD').elim
          · rwa [hQ_eq_P h hne0] at hzQ
        have hzD : z ∉ D := by
          by_cases h10 : s(u₁, v₁) = s(u₀, v₀)
          · have h20 : s(u₂, v₂) ≠ s(u₀, v₀) := fun h ↦ hne (h10.trans h.symm)
            rw [hQ_eq_P h₂ h20] at hz₂
            exact hnot_D_other h₂ h20 z hz₂
          · rw [hQ_eq_P h₁ h10] at hz₁
            exact hnot_D_other h₁ h10 z hz₁
        exact hPdisj h₁ h₂ hne z (hQ_sub h₁ hz₁ hzD) (hQ_sub h₂ hz₂ hzD)
    · push Not at huses
      refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf
        (fun u v h ↦ (walk_transfer_of_no_edge (P h) (huses u v h)).choose) ?_ ?_ ?_⟩
      · intro u v h
        exact Walk.IsPath.mk' (by
          rw [(walk_transfer_of_no_edge (P h) (huses u v h)).choose_spec]
          exact (hPpath h).support_nodup)
      · intro u v h w hw
        exact hPavoid h w ((walk_transfer_of_no_edge (P h) (huses u v h)).choose_spec ▸ hw)
      · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
        exact hPdisj h₁ h₂ hne z
          ((walk_transfer_of_no_edge (P h₁) (huses u₁ v₁ h₁)).choose_spec ▸ hz₁)
          ((walk_transfer_of_no_edge (P h₂) (huses u₂ v₂ h₂)).choose_spec ▸ hz₂)
  rcases hside with hallB | hallA
  · have hBclosed : ∀ ⦃b v : V⦄, b ∈ B → M.Adj b v → v ∈ B ∨ v = x ∨ v = y := by
      intro b v hb hbv
      rcases hcover v with hvA | hvB | rfl | rfl
      · exact (hsep hbv.symm hvA hb).elim
      · exact Or.inl hvB
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hBbdry : ∀ ⦃u v : V⦄, M.Adj u v → u ∈ B → v ∉ B → v = x ∨ v = y := fun _ _ huv hu hv ↦
      (hBclosed hu huv).resolve_left hv
    exact hbuild B hallB hBbdry hxB hyB
      (exists_internal_path_in_component h2 hxy hBne hxB hyB hBconn hBclosed)
  · have hAbdry : ∀ ⦃u v : V⦄, M.Adj u v → u ∈ A → v ∉ A → v = x ∨ v = y := by
      intro u v huv hu hv
      rcases hcover v with hvA | hvB | rfl | rfl
      · exact (hv hvA).elim
      · exact (hsep huv hu hvB).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact hbuild A hallA hAbdry hxA hyA hAconn_or_path

/-- In an edge-maximal Kuratowski-planar graph `M` on at least `4` vertices, any `2`-separator
`{x, y}` is an edge `M.Adj x y` and splits `V \ {x, y}` into nonempty separated sets `A, B`. -/
theorem adj_of_two_separator_of_maximal_isKuratowskiPlanar [Finite V] {M : SimpleGraph V}
    (hMK : M.IsKuratowskiPlanar) (hcard : 4 ≤ Nat.card V)
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar)
    {x y : V} (hxy : x ≠ y) (hdisc : ¬ (M.induce ({x, y}ᶜ : Set V)).Preconnected) :
    M.Adj x y ∧ ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      x ∉ A ∧ y ∉ A ∧ x ∉ B ∧ y ∉ B ∧
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v = x ∨ v = y) ∧
      (∀ ⦃u v : V⦄, M.Adj u v → u ∈ A → v ∈ B → False) := by
  classical
  have h2 : M.IsVertexConnected 2 :=
    isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK hcard hmax
  simp only [Preconnected, not_forall] at hdisc
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hnotreach⟩ := hdisc
  let B : Set V :=
    {w : V | ∃ hw : w ∉ ({x, y} : Set V), (M.induce ({x, y}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩}
  let A : Set V := {w : V | w ∉ ({x, y} : Set V) ∧ w ∉ B}
  have hBne : B.Nonempty := ⟨u, hu, Reachable.refl _⟩
  have hAne : A.Nonempty := ⟨v, hv, fun ⟨_, hr⟩ ↦ hnotreach hr⟩
  have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2
  have hxA : x ∉ A := fun h ↦ h.1 (Or.inl rfl)
  have hyA : y ∉ A := fun h ↦ h.1 (Or.inr rfl)
  have hxB : x ∉ B := fun ⟨hx, _⟩ ↦ hx (Or.inl rfl)
  have hyB : y ∉ B := fun ⟨hy, _⟩ ↦ hy (Or.inr rfl)
  have hcover : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w = x ∨ w = y := fun w ↦ by
    by_cases hwxy : w ∈ ({x, y} : Set V)
    · rcases hwxy with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · by_cases hwB : w ∈ B
      · exact Or.inr (Or.inl hwB)
      · exact Or.inl ⟨hwxy, hwB⟩
  have hsep : ∀ ⦃a' b' : V⦄, M.Adj a' b' → a' ∈ A → b' ∈ B → False := by
    intro a' b' hadj ⟨ha'xy, ha'nB⟩ ⟨hb'xy, hreach⟩
    exact ha'nB ⟨ha'xy, hreach.trans (Adj.reachable (by exact hadj.symm))⟩
  have hBconn : (M.induce B).Connected := by
    have hpre : (M.induce B).Preconnected := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
      have hreach_u : ∀ (w : V) (hw : w ∈ B),
          (M.induce B).Reachable ⟨u, hu, Reachable.refl _⟩ ⟨w, hw⟩ := by
        intro w ⟨hwxy, hr⟩
        obtain ⟨p⟩ := hr
        exact ⟨walk_induce_subset (T := B) p (fun z' hz' ↦ ⟨z'.property, ⟨p.takeUntil z' hz'⟩⟩)⟩
      exact (hreach_u w₁ hw₁).symm.trans (hreach_u w₂ hw₂)
    exact @Connected.mk _ _ hpre ⟨⟨u, hu, Reachable.refl _⟩⟩
  let A₀ : Set V :=
    {w : V | ∃ hw : w ∉ ({x, y} : Set V), (M.induce ({x, y}ᶜ : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩}
  have hA₀sub : A₀ ⊆ A := fun w ⟨hwxy, hr⟩ ↦
    ⟨hwxy, fun ⟨_, hru⟩ ↦ hnotreach (hru.trans hr.symm)⟩
  have hA₀ne : A₀.Nonempty := ⟨v, hv, Reachable.refl _⟩
  have hA₀conn : (M.induce A₀).Connected := by
    have hpre : (M.induce A₀).Preconnected := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
      have hreach_v : ∀ (w : V) (hw : w ∈ A₀),
          (M.induce A₀).Reachable ⟨v, hv, Reachable.refl _⟩ ⟨w, hw⟩ := by
        intro w ⟨hwxy, hr⟩
        obtain ⟨p⟩ := hr
        exact ⟨walk_induce_subset (T := A₀) p (fun z' hz' ↦ ⟨z'.property, ⟨p.takeUntil z' hz'⟩⟩)⟩
      exact (hreach_v w₁ hw₁).symm.trans (hreach_v w₂ hw₂)
    exact @Connected.mk _ _ hpre ⟨⟨v, hv, Reachable.refl _⟩⟩
  have hA₀closed : ∀ ⦃a' w : V⦄, a' ∈ A₀ → M.Adj a' w → w ∈ A₀ ∨ w = x ∨ w = y := by
    intro a' w ⟨ha'xy, hr⟩ hadj
    by_cases hwxy : w ∈ ({x, y} : Set V)
    · rcases hwxy with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨hwxy, hr.trans (Adj.reachable (by exact hadj))⟩
  obtain ⟨qA, hqAp, hqAsup⟩ := exists_internal_path_in_component h2 hxy hA₀ne
    (fun h ↦ hxA (hA₀sub h)) (fun h ↦ hyA (hA₀sub h)) hA₀conn hA₀closed
  have hqA_in_A : ∃ qA : M.Walk x y, qA.IsPath ∧ ∀ z ∈ qA.support, z = x ∨ z = y ∨ z ∈ A :=
    ⟨qA, hqAp, fun z hz ↦ (hqAsup z hz).imp id (fun h ↦ h.imp id (fun hA₀ ↦ hA₀sub hA₀))⟩
  have hadj : M.Adj x y := by
    by_contra hnotadj
    have hsupK : (M ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).IsKuratowskiPlanar := by
      refine ⟨fun h5 ↦ hMK.1 (isTopologicalMinor_of_add_two_sep_edge
          isVertexConnected_three_completeGraph_fin5 h2 hxy hAne hBne hdisjAB hxA hyA hxB hyB
          hcover hsep hBconn hqA_in_A h5),
        fun h33 ↦ hMK.2 (isTopologicalMinor_of_add_two_sep_edge
          isVertexConnected_three_completeBipartiteGraph_fin3 h2 hxy hAne hBne hdisjAB hxA hyA
          hxB hyB hcover hsep hBconn hqA_in_A h33)⟩
    exact hmax x y hxy hnotadj hsupK
  exact ⟨hadj, A, B, hAne, hBne, hdisjAB, hxA, hyA, hxB, hyB, hcover, hsep⟩

end MaximalKuratowskiPlanar

end SimpleGraph
