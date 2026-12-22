module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.InfiniteMap
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.BranchLifting

/-!
# Tight Edge Cuts and Structure Trees of Nested Cut Systems

This module develops the theory of tight edge cuts and canonical structure trees for locally
finite, connected graphs `G`:

1. **Tight edge cuts**: `edgeBoundary`, `IsTightCut`, `CutNested`, `CutCrosses`, submodularity
   (`edgeBoundary_submodular`), Thomassen–Woess finiteness (`finite_tightCuts_separating`,
   `finite_tightCuts_crossing`), and extraction of an infinite tight cut from a multi-ended graph
   (`component_of_compl_isTightCut`, `exists_infinite_tightCut_of_not_hasAtMostOneEnd`).
2. **Structure tree of a nested cut system**: `cutOrbitSetoid`, `cutOrbits`, `IsCutSystem`,
   `CutNode`, `cutTree`, `cutPart`, proving `isTree_cutTree`, `branchSide_cutTree_eq`,
   `exists_edge_of_mem_cutSystem`, and `isCanonicalPartitionTree_cutTree`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Edge Boundaries, Tight Cuts, Submodularity, and Finiteness -/

section TightCuts

variable {V : Type*}

/-- The undirected edge boundary `∂_G A` of a vertex subset `A ⊆ V`. -/
def edgeBoundary (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)}

@[simp] lemma mem_edgeBoundary_iff {G : SimpleGraph V} {A : Set V} {e : Sym2 V} :
    e ∈ edgeBoundary G A ↔ e ∈ G.edgeSet ∧ ∃ u ∈ A, ∃ v ∉ A, e = s(u, v) :=
  Iff.rfl

lemma sym2_mem_edgeBoundary_iff {G : SimpleGraph V} {A : Set V} {u v : V} :
    s(u, v) ∈ edgeBoundary G A ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) := by
  simp only [mem_edgeBoundary_iff, mem_edgeSet]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

@[simp] lemma edgeBoundary_compl (G : SimpleGraph V) (A : Set V) :
    edgeBoundary G Aᶜ = edgeBoundary G A := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [sym2_mem_edgeBoundary_iff, Set.mem_compl_iff, not_not]
  tauto

lemma edgeBoundary_smul {G : SimpleGraph V} (g : G ≃g G) (A : Set V) :
    edgeBoundary G ((g : V → V) '' A) = Sym2.map (g : V → V) '' edgeBoundary G A := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro he
      obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp he
      refine ⟨s(g.symm u, g.symm v),
        sym2_mem_edgeBoundary_iff.mpr ⟨g.symm.map_adj_iff.mpr hadj, ?_⟩, ?_⟩
      · rcases hsep with ⟨⟨x, hxA, hxu⟩, hv⟩ | ⟨⟨x, hxA, hxv⟩, hu⟩
        · refine Or.inl ⟨?_, fun h ↦ hv ⟨g.symm v, h, g.apply_symm_apply v⟩⟩
          have hx : x = g.symm u := by rw [← hxu, g.symm_apply_apply]
          exact hx ▸ hxA
        · refine Or.inr ⟨?_, fun h ↦ hu ⟨g.symm u, h, g.apply_symm_apply u⟩⟩
          have hx : x = g.symm v := by rw [← hxv, g.symm_apply_apply]
          exact hx ▸ hxA
      · change s(g (g.symm u), g (g.symm v)) = s(u, v)
        simp only [g.apply_symm_apply]
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp he₀
        change s(g x, g y) = s(u, v) at heq
        rw [← heq, sym2_mem_edgeBoundary_iff]
        refine ⟨g.map_adj_iff.mpr hadj, ?_⟩
        rcases hsep with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact Or.inl ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ hy (g.injective hzy ▸ hz)⟩
        · exact Or.inr ⟨⟨y, hy, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ hx (g.injective hzx ▸ hz)⟩

lemma edgeBoundary_finite_smul {G : SimpleGraph V} (g : G ≃g G) {A : Set V} :
    (edgeBoundary G ((g : V → V) '' A)).Finite ↔ (edgeBoundary G A).Finite := by
  rw [edgeBoundary_smul]
  have hinj : Function.Injective (Sym2.map (g : V → V)) := Sym2.map.injective g.injective
  exact ⟨fun h ↦ h.of_finite_image hinj.injOn, fun h ↦ h.image _⟩

lemma edgeBoundary_ncard_smul {G : SimpleGraph V} (g : G ≃g G) (A : Set V) :
    (edgeBoundary G ((g : V → V) '' A)).ncard = (edgeBoundary G A).ncard := by
  rw [edgeBoundary_smul]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective g.injective)

lemma exists_mem_edgeBoundary_of_walk {G : SimpleGraph V} {A : Set V} {u v : V}
    (w : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ e ∈ w.edges, e ∈ edgeBoundary G A := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ A
    · obtain ⟨e, heq, heB⟩ := ih hy hv
      exact ⟨e, List.mem_cons_of_mem _ heq, heB⟩
    · exact ⟨s(x, y), List.mem_cons_self ..,
        sym2_mem_edgeBoundary_iff.mpr ⟨hxy, Or.inl ⟨hu, hy⟩⟩⟩

lemma edgeBoundary_nonempty_of_connected {G : SimpleGraph V} (hconn : G.Connected) {A : Set V}
    (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) : (edgeBoundary G A).Nonempty := by
  obtain ⟨u, hu⟩ := hAne
  obtain ⟨v, hv⟩ := hAcne
  obtain ⟨w⟩ := hconn.preconnected u v
  obtain ⟨e, _, he⟩ := exists_mem_edgeBoundary_of_walk w hu hv
  exact ⟨e, he⟩

lemma eq_or_eq_compl_of_edgeBoundary_eq {G : SimpleGraph V} (hconn : G.Connected) {A B : Set V}
    (heq : edgeBoundary G A = edgeBoundary G B) : A = B ∨ A = Bᶜ := by
  obtain ⟨x₀⟩ := hconn.nonempty
  have hwalk : ∀ {C D : Set V}, edgeBoundary G C = edgeBoundary G D →
      (x₀ ∈ C ↔ x₀ ∈ D) → C = D := by
    intro C D hCD h0
    ext y
    obtain ⟨w⟩ := hconn.preconnected x₀ y
    induction w with
    | nil => exact h0
    | @cons u v z huv q ih =>
      have hstep : (u ∈ C ↔ v ∈ C) ↔ (u ∈ D ↔ v ∈ D) := by
        have hnot : s(u, v) ∉ edgeBoundary G C ↔ s(u, v) ∉ edgeBoundary G D := by rw [hCD]
        simp only [sym2_mem_edgeBoundary_iff, huv, true_and] at hnot
        tauto
      exact ih (by tauto)
  by_cases h : (x₀ ∈ A ↔ x₀ ∈ B)
  · exact Or.inl (hwalk heq h)
  · refine Or.inr (hwalk (by rw [edgeBoundary_compl]; exact heq) ?_)
    simp only [Set.mem_compl_iff]; tauto

/-- Submodularity of edge-boundary cardinalities on sets with finite edge boundaries. -/
theorem edgeBoundary_submodular {G : SimpleGraph V} {A B : Set V}
    (hA : (edgeBoundary G A).Finite) (hB : (edgeBoundary G B).Finite) :
    (edgeBoundary G (A ∩ B)).Finite ∧ (edgeBoundary G (A ∪ B)).Finite ∧
      (edgeBoundary G (A ∩ B)).ncard + (edgeBoundary G (A ∪ B)).ncard ≤
        (edgeBoundary G A).ncard + (edgeBoundary G B).ncard := by
  classical
  have hsub_inter : edgeBoundary G (A ∩ B) ⊆ edgeBoundary G A ∪ edgeBoundary G B := by
    rintro ⟨u, v⟩ h
    obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
    simp only [Set.mem_union, sym2_mem_edgeBoundary_iff, hadj, true_and,
      Set.mem_inter_iff] at hsep ⊢
    tauto
  have hsub_union : edgeBoundary G (A ∪ B) ⊆ edgeBoundary G A ∪ edgeBoundary G B := by
    rintro ⟨u, v⟩ h
    obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
    simp only [Set.mem_union, sym2_mem_edgeBoundary_iff, hadj, true_and] at hsep ⊢
    tauto
  have hsub_both : edgeBoundary G (A ∩ B) ∩ edgeBoundary G (A ∪ B) ⊆
      edgeBoundary G A ∩ edgeBoundary G B := by
    rintro ⟨u, v⟩ ⟨h1, h2⟩
    obtain ⟨hadj, hsep1⟩ := sym2_mem_edgeBoundary_iff.mp h1
    obtain ⟨_, hsep2⟩ := sym2_mem_edgeBoundary_iff.mp h2
    simp only [Set.mem_inter_iff, sym2_mem_edgeBoundary_iff, hadj, true_and,
      Set.mem_union] at hsep1 hsep2 ⊢
    tauto
  have hfinI : (edgeBoundary G (A ∩ B)).Finite := (hA.union hB).subset hsub_inter
  have hfinU : (edgeBoundary G (A ∪ B)).Finite := (hA.union hB).subset hsub_union
  refine ⟨hfinI, hfinU, ?_⟩
  rw [← Set.ncard_union_add_ncard_inter (edgeBoundary G (A ∩ B)) (edgeBoundary G (A ∪ B))
      hfinI hfinU,
    ← Set.ncard_union_add_ncard_inter (edgeBoundary G A) (edgeBoundary G B) hA hB]
  exact Nat.add_le_add
    (Set.ncard_le_ncard (Set.union_subset hsub_inter hsub_union) (hA.union hB))
    (Set.ncard_le_ncard hsub_both (hA.inter_of_left _))

/-- A *tight edge cut* of `G` is a nonempty proper subset `A ⊆ V` with finite edge boundary whose
two sides `G[A]` and `G[Aᶜ]` are both connected. -/
def IsTightCut (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ (edgeBoundary G A).Finite ∧
    (G.induce A).Connected ∧ (G.induce Aᶜ).Connected

lemma IsTightCut.compl {G : SimpleGraph V} {A : Set V} (h : G.IsTightCut A) :
    G.IsTightCut Aᶜ := by
  refine ⟨h.2.1, by rw [compl_compl]; exact h.1, by rw [edgeBoundary_compl]; exact h.2.2.1,
    h.2.2.2.2, by rw [compl_compl]; exact h.2.2.2.1⟩

lemma IsTightCut.smul {G : SimpleGraph V} (g : G ≃g G) {A : Set V} (h : G.IsTightCut A) :
    G.IsTightCut ((g : V → V) '' A) := by
  have hcompl : ((g : V → V) '' A)ᶜ = (g : V → V) '' Aᶜ := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_image]
    constructor
    · intro hv
      refine ⟨g.symm v, fun hA ↦ hv ⟨g.symm v, hA, g.apply_symm_apply v⟩, g.apply_symm_apply v⟩
    · rintro ⟨u, hu, rfl⟩ ⟨w, hw, hwu⟩
      exact hu (g.injective hwu ▸ hw)
  have hind : ∀ S : Set V, (G.induce S).Connected → (G.induce ((g : V → V) '' S)).Connected := by
    intro S hS
    let e : G.induce S ≃g G.induce ((g : V → V) '' S) :=
      { toFun := fun x ↦ ⟨g x.val, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨g.symm y.val, by
          rcases y.property with ⟨x, hx, hxy⟩
          have : x = g.symm y.val := by rw [← hxy, g.symm_apply_apply]
          exact this ▸ hx⟩
        left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (g.apply_symm_apply y.val)
        map_rel_iff' := fun {a b} ↦ g.map_adj_iff }
    exact (connected_iff _).mpr ⟨fun a b ↦ by
      obtain ⟨w⟩ := hS.preconnected (e.symm a) (e.symm b)
      exact ⟨(w.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩,
      ⟨e hS.nonempty.some⟩⟩
  refine ⟨h.1.image _, hcompl ▸ h.2.1.image _, (edgeBoundary_finite_smul g).mpr h.2.2.1,
    hind A h.2.2.2.1, hcompl ▸ hind Aᶜ h.2.2.2.2⟩

/-- Two vertex subsets `A, B ⊆ V` are *nested* if one of the four corner inclusions holds. -/
def CutNested (A B : Set V) : Prop :=
  A ⊆ B ∨ A ⊆ Bᶜ ∨ Aᶜ ⊆ B ∨ Aᶜ ⊆ Bᶜ

/-- Two vertex subsets *cross* if they are not nested. -/
def CutCrosses (A B : Set V) : Prop := ¬ CutNested A B

@[simp] lemma cutNested_compl_left (A B : Set V) : CutNested Aᶜ B ↔ CutNested A B := by
  simp only [CutNested, compl_compl]; tauto

@[simp] lemma cutNested_compl_right (A B : Set V) : CutNested A Bᶜ ↔ CutNested A B := by
  simp only [CutNested, compl_compl]; tauto

lemma CutNested.symm {A B : Set V} (h : CutNested A B) : CutNested B A := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Set.compl_subset_compl.mpr h)))
  · exact Or.inr (Or.inl (Set.subset_compl_comm.mp h))
  · exact Or.inr (Or.inr (Or.inl (Set.compl_subset_comm.mp h)))
  · exact Or.inl (Set.compl_subset_compl.mp h)

lemma CutNested.refl (A : Set V) : CutNested A A := Or.inl Set.Subset.rfl

lemma CutNested.smul {G : SimpleGraph V} (g : G ≃g G) {A B : Set V} (h : CutNested A B) :
    CutNested ((g : V → V) '' A) ((g : V → V) '' B) := by
  have hcmpl : ∀ S : Set V, ((g : V → V) '' S)ᶜ = (g : V → V) '' Sᶜ := fun S ↦ by
    ext v; simp only [Set.mem_compl_iff, Set.mem_image]
    refine ⟨fun hv ↦ ⟨g.symm v, fun hS ↦ hv ⟨g.symm v, hS, g.apply_symm_apply v⟩,
        g.apply_symm_apply v⟩,
      fun ⟨u, hu, hgu⟩ ⟨w, hw, hgw⟩ ↦ hu (g.injective (hgw.trans hgu.symm) ▸ hw)⟩
  rcases h with h | h | h | h
  · exact Or.inl (Set.image_mono h)
  · exact Or.inr (Or.inl (hcmpl B ▸ Set.image_mono h))
  · exact Or.inr (Or.inr (Or.inl (hcmpl A ▸ Set.image_mono h)))
  · exact Or.inr (Or.inr (Or.inr (hcmpl A ▸ hcmpl B ▸ Set.image_mono h)))

lemma cutCrosses_iff_corners_nonempty {A B : Set V} :
    CutCrosses A B ↔
      (A ∩ B).Nonempty ∧ (A ∩ Bᶜ).Nonempty ∧ (Aᶜ ∩ B).Nonempty ∧ (Aᶜ ∩ Bᶜ).Nonempty := by
  simp only [CutCrosses, CutNested, not_or, Set.not_subset]
  constructor
  · rintro ⟨⟨a, ha, hnb⟩, ⟨b, hb, hnbc⟩, ⟨c, hca, hncb⟩, ⟨d, hda, hndbc⟩⟩
    exact ⟨⟨b, hb, by simpa using hnbc⟩, ⟨a, ha, hnb⟩, ⟨d, hda, by simpa using hndbc⟩,
      ⟨c, hca, hncb⟩⟩
  · rintro ⟨⟨a, ha, hb⟩, ⟨b, hba, hbnb⟩, ⟨c, hca, hcb⟩, ⟨d, hda, hdnb⟩⟩
    exact ⟨⟨b, hba, hbnb⟩, ⟨a, ha, fun h ↦ h hb⟩, ⟨d, hda, hdnb⟩, ⟨c, hca, fun h ↦ h hcb⟩⟩

lemma CutCrosses.symm {A B : Set V} (h : CutCrosses A B) : CutCrosses B A :=
  fun hn ↦ h hn.symm

@[simp] lemma cutCrosses_compl_left (A B : Set V) : CutCrosses Aᶜ B ↔ CutCrosses A B := by
  simp only [CutCrosses, cutNested_compl_left]

lemma CutCrosses.compl_right {A B : Set V} (h : CutCrosses A B) : CutCrosses A Bᶜ :=
  fun hn ↦ h ((cutNested_compl_right A B).mp hn)

lemma CutCrosses.smul {G : SimpleGraph V} (g : G ≃g G) {A B : Set V} (h : CutCrosses A B) :
    CutCrosses ((g : V → V) '' A) ((g : V → V) '' B) := by
  intro hn
  have h1 := hn.smul g.symm
  have hinv : ∀ S : Set V, (g.symm : V → V) '' ((g : V → V) '' S) = S := fun S ↦ by
    ext x; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨g x, ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩⟩
  rw [hinv A, hinv B] at h1
  exact h h1

/-- **Thomassen–Woess Finiteness of Tight Cuts**: for any graph `H`, bound `k`, and vertices `u, v`
in the same connected component of `H`, there are only finitely many tight cuts `A` of `H` with
`|∂_H A| ≤ k` separating `u` from `v`. -/
theorem finite_tightCuts_separating :
    ∀ (k : ℕ) (H : SimpleGraph V) (u v : V), H.Reachable u v →
      {A : Set V | H.IsTightCut A ∧ (edgeBoundary H A).ncard ≤ k ∧ u ∈ A ∧ v ∉ A}.Finite
  | 0, H, u, v, hreach => by
    obtain ⟨w⟩ := hreach
    suffices h : {A : Set V | H.IsTightCut A ∧ (edgeBoundary H A).ncard ≤ 0 ∧ u ∈ A ∧ v ∉ A} = ∅ by
      rw [h]; exact Set.finite_empty
    ext A; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨ht, hle, hu, hv⟩
    obtain ⟨e, _, heB⟩ := exists_mem_edgeBoundary_of_walk w hu hv
    have hpos : 0 < (edgeBoundary H A).ncard :=
      (Set.ncard_pos ht.2.2.1).mpr ⟨e, heB⟩
    omega
  | k + 1, H, u, v, hreach => by
    classical
    obtain ⟨w⟩ := hreach
    let Eset : Set (Sym2 V) := {e | e ∈ w.edges}
    have hsub : {A : Set V | H.IsTightCut A ∧ (edgeBoundary H A).ncard ≤ k + 1 ∧ u ∈ A ∧ v ∉ A} ⊆
        ⋃ e ∈ Eset, {A : Set V | H.IsTightCut A ∧ (edgeBoundary H A).ncard ≤ k + 1 ∧
          u ∈ A ∧ v ∉ A ∧ e ∈ edgeBoundary H A} := by
      intro A ⟨ht, hle, hu, hv⟩
      obtain ⟨e, hew, heB⟩ := exists_mem_edgeBoundary_of_walk w hu hv
      exact Set.mem_biUnion (show e ∈ Eset from hew) ⟨ht, hle, hu, hv, heB⟩
    refine ((List.finite_toSet w.edges).biUnion fun e _ ↦ ?_).subset hsub
    let H' : SimpleGraph V := H.deleteEdges {e}
    have hind_eq : ∀ {A : Set V}, e ∈ edgeBoundary H A →
        H'.induce A = H.induce A ∧ H'.induce Aᶜ = H.induce Aᶜ := by
      intro A heA
      obtain ⟨_, x, hxA, y, hyA, rfl⟩ := mem_edgeBoundary_iff.mp heA
      constructor
      · ext a b
        simp only [H', comap_adj, deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun hEq ↦ ?_⟩⟩
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hyA b.property
        · exact hyA a.property
      · ext a b
        simp only [H', comap_adj, deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun hEq ↦ ?_⟩⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact a.property hxA
        · exact b.property hxA
    by_cases hreach' : H'.Reachable u v
    · refine (finite_tightCuts_separating k H' u v hreach').subset ?_
      intro A ⟨ht, hle, hu, hv, heA⟩
      obtain ⟨hA_eq, hAc_eq⟩ := hind_eq heA
      have hbdry_eq : edgeBoundary H' A = edgeBoundary H A \ {e} := by
        ext ed; rcases ed with ⟨a, b⟩
        simp only [H', sym2_mem_edgeBoundary_iff, deleteEdges_adj, Set.mem_sdiff,
          Set.mem_singleton_iff]
        tauto
      have hfin' : (edgeBoundary H' A).Finite := by
        rw [hbdry_eq]; exact ht.2.2.1.subset Set.sdiff_subset
      have hncard' : (edgeBoundary H' A).ncard ≤ k := by
        have hins : insert e (edgeBoundary H' A) = edgeBoundary H A := by
          rw [hbdry_eq]; ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ heA) (fun h1 ↦ h1.1),
            fun h ↦ by by_cases hx : x = e <;> tauto⟩
        have hnot : e ∉ edgeBoundary H' A := by rw [hbdry_eq]; exact fun h ↦ h.2 rfl
        have hnc := Set.ncard_insert_of_notMem hnot hfin'
        rw [hins] at hnc
        omega
      refine ⟨⟨ht.1, ht.2.1, hfin', hA_eq ▸ ht.2.2.2.1, hAc_eq ▸ ht.2.2.2.2⟩, hncard', hu, hv⟩
    · refine (Set.finite_singleton {z : V | H'.Reachable u z}).subset ?_
      intro A ⟨ht, _, hu, hv, heA⟩
      obtain ⟨hA_eq, hAc_eq⟩ := hind_eq heA
      rw [Set.mem_singleton_iff]
      ext z
      constructor
      · intro hzA
        obtain ⟨q⟩ := (hA_eq ▸ ht.2.2.2.1).preconnected ⟨u, hu⟩ ⟨z, hzA⟩
        exact ⟨q.map { toFun := Subtype.val, map_rel' := id }⟩
      · intro huz
        by_contra hzA
        obtain ⟨q⟩ := (hAc_eq ▸ ht.2.2.2.2).preconnected ⟨z, hzA⟩ ⟨v, hv⟩
        exact hreach' (huz.trans ⟨q.map { toFun := Subtype.val, map_rel' := id }⟩)

/-- For a connected graph `G`, a cut `A` with finite edge boundary, and any `k : ℕ`, only finitely
many tight cuts `B` with `|∂_G B| ≤ k` cross `A`. -/
theorem finite_tightCuts_crossing {G : SimpleGraph V} (hconn : G.Connected) {A : Set V}
    (hAfin : (edgeBoundary G A).Finite) (k : ℕ) :
    {B : Set V | G.IsTightCut B ∧ (edgeBoundary G B).ncard ≤ k ∧ CutCrosses A B}.Finite := by
  classical
  let E : Set (Sym2 V) := edgeBoundary G A
  let Vbdry : Set V := {x : V | ∃ e ∈ E, x ∈ e}
  have hVfin : Vbdry.Finite := by
    have hsub : Vbdry ⊆ ⋃ e ∈ E, {x : V | x ∈ e} := by
      intro x ⟨e, he, hxe⟩; exact Set.mem_biUnion he hxe
    refine (hAfin.biUnion fun e _ ↦ ?_).subset hsub
    rcases e with ⟨a, b⟩
    refine ((Set.finite_singleton a).union (Set.finite_singleton b)).subset ?_
    intro x hx
    rw [Set.mem_ofPred_eq, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  have hsub : {B : Set V | G.IsTightCut B ∧ (edgeBoundary G B).ncard ≤ k ∧ CutCrosses A B} ⊆
      ⋃ p ∈ Vbdry ×ˢ Vbdry,
        {B : Set V | G.IsTightCut B ∧ (edgeBoundary G B).ncard ≤ k ∧ p.1 ∈ B ∧ p.2 ∉ B} := by
    intro B ⟨hBt, hBle, hcross⟩
    obtain ⟨⟨x₁, hx₁A, hx₁B⟩, ⟨x₂, hx₂A, hx₂Bc⟩, ⟨x₃, hx₃Ac, hx₃B⟩, ⟨x₄, hx₄Ac, hx₄Bc⟩⟩ :=
      cutCrosses_iff_corners_nonempty.mp hcross
    obtain ⟨wB⟩ := hBt.2.2.2.1.preconnected ⟨x₁, hx₁B⟩ ⟨x₃, hx₃B⟩
    let ιB : G.induce B →g G := { toFun := Subtype.val, map_rel' := id }
    obtain ⟨e₁, he₁w, he₁E⟩ := exists_mem_edgeBoundary_of_walk (wB.map ιB) hx₁A hx₃Ac
    obtain ⟨a₁, b₁⟩ := e₁
    have ha₁_supp : a₁ ∈ (wB.map ιB).support := Walk.fst_mem_support_of_mem_edges _ he₁w
    rw [Walk.support_map] at ha₁_supp
    obtain ⟨uB, -, rfl⟩ := List.mem_map.mp ha₁_supp
    have huV : uB.val ∈ Vbdry := ⟨s(uB.val, b₁), he₁E, Sym2.mem_mk_left _ _⟩
    obtain ⟨wBc⟩ := hBt.2.2.2.2.preconnected ⟨x₂, hx₂Bc⟩ ⟨x₄, hx₄Bc⟩
    let ιBc : G.induce Bᶜ →g G := { toFun := Subtype.val, map_rel' := id }
    obtain ⟨e₂, he₂w, he₂E⟩ := exists_mem_edgeBoundary_of_walk (wBc.map ιBc) hx₂A hx₄Ac
    obtain ⟨a₂, b₂⟩ := e₂
    have ha₂_supp : a₂ ∈ (wBc.map ιBc).support := Walk.fst_mem_support_of_mem_edges _ he₂w
    rw [Walk.support_map] at ha₂_supp
    obtain ⟨vBc, -, rfl⟩ := List.mem_map.mp ha₂_supp
    have hvV : vBc.val ∈ Vbdry := ⟨s(vBc.val, b₂), he₂E, Sym2.mem_mk_left _ _⟩
    exact Set.mem_biUnion (show (uB.val, vBc.val) ∈ Vbdry ×ˢ Vbdry from ⟨huV, hvV⟩)
      ⟨hBt, hBle, uB.property, vBc.property⟩
  exact ((hVfin.prod hVfin).biUnion fun p _ ↦
    finite_tightCuts_separating k G p.1 p.2 (hconn.preconnected p.1 p.2)).subset hsub

/-! ### 2. Extracting an Infinite Tight Cut from a Multi-Ended Graph -/

/-- Component-tightening lemma: given a nonempty connected subset `A₁ ⊆ V` with finite edge
boundary and a vertex `c₂ ∈ A₁ᶜ`, the connected component `D` of `G[A₁ᶜ]` containing `c₂` is a
tight cut of `G` with `edgeBoundary G D ⊆ edgeBoundary G A₁` and `A₁ ⊆ Dᶜ`. -/
lemma component_of_compl_isTightCut {G : SimpleGraph V} (hconn : G.Connected) {A₁ : Set V}
    (hA₁conn : (G.induce A₁).Connected) (hA₁fin : (edgeBoundary G A₁).Finite)
    {c₂ : V} (hc₂ : c₂ ∈ A₁ᶜ) :
    let K : (G.induce A₁ᶜ).ConnectedComponent := (G.induce A₁ᶜ).connectedComponentMk ⟨c₂, hc₂⟩
    let D : Set V := Subtype.val '' K.supp
    G.IsTightCut D ∧ c₂ ∈ D ∧ A₁ ⊆ Dᶜ ∧ edgeBoundary G D ⊆ edgeBoundary G A₁ := by
  classical
  intro K D
  have hDsub : D ⊆ A₁ᶜ := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
  have hc₂D : c₂ ∈ D := ⟨⟨c₂, hc₂⟩, rfl, rfl⟩
  have hA₁sub : A₁ ⊆ Dᶜ := Set.subset_compl_comm.mp hDsub
  have hno_edge : ∀ {u v : V}, u ∈ D → v ∈ A₁ᶜ \ D → ¬ G.Adj u v := by
    intro u v huD hv hadj
    obtain ⟨x, hxK, rfl⟩ := huD
    have hadj' : (G.induce A₁ᶜ).Adj x ⟨v, hv.1⟩ := hadj
    have hvK : (⟨v, hv.1⟩ : (A₁ᶜ : Set V)) ∈ K.supp :=
      (ConnectedComponent.sound hadj'.symm.reachable).trans hxK
    exact hv.2 ⟨⟨v, hv.1⟩, hvK, rfl⟩
  have hbdry_sub : edgeBoundary G D ⊆ edgeBoundary G A₁ := by
    rintro ⟨u, v⟩ h
    obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
    rw [sym2_mem_edgeBoundary_iff]
    refine ⟨hadj, ?_⟩
    rcases hsep with ⟨huD, hvD⟩ | ⟨hvD, huD⟩
    · have hvA₁ : v ∈ A₁ := by
        by_contra hvA₁c
        exact hno_edge huD ⟨hvA₁c, hvD⟩ hadj
      exact Or.inr ⟨hvA₁, hDsub huD⟩
    · have huA₁ : u ∈ A₁ := by
        by_contra huA₁c
        exact hno_edge hvD ⟨huA₁c, huD⟩ hadj.symm
      exact Or.inl ⟨huA₁, hDsub hvD⟩
  have hDconn : (G.induce D).Connected := by
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨c₂, hc₂D⟩⟩⟩
    obtain ⟨xa, hxaK, hxa⟩ := a.property
    obtain ⟨xb, hxbK, hxb⟩ := b.property
    obtain ⟨w⟩ := ConnectedComponent.exact (hxaK.trans hxbK.symm)
    have hw_in : ∀ z ∈ w.support, z.val ∈ D := fun z hz ↦ by
      have hzx : (G.induce A₁ᶜ).connectedComponentMk z = K :=
        (ConnectedComponent.sound (w.takeUntil z hz).reachable.symm).trans hxaK
      exact ⟨z, hzx, rfl⟩
    let q : (G.induce D).Walk ⟨xa.val, ⟨xa, hxaK, rfl⟩⟩ ⟨xb.val, ⟨xb, hxbK, rfl⟩⟩ :=
      (w.map { toFun := Subtype.val, map_rel' := id }).induce D (fun z hz ↦ by
        rw [Walk.support_map] at hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact hw_in z' hz')
    exact ⟨q.copy (Subtype.ext hxa) (Subtype.ext hxb)⟩
  have hDcconn : (G.induce Dᶜ).Connected := by
    obtain ⟨a₀⟩ := hA₁conn.nonempty
    have hreach_a₀ : ∀ x : (Dᶜ : Set V),
        (G.induce Dᶜ).Reachable x ⟨a₀.val, hA₁sub a₀.property⟩ := by
      intro x
      by_cases hxA₁ : x.val ∈ A₁
      · obtain ⟨w⟩ := hA₁conn.preconnected ⟨x.val, hxA₁⟩ a₀
        let f : G.induce A₁ →g G.induce Dᶜ :=
          { toFun := fun z ↦ ⟨z.val, hA₁sub z.property⟩, map_rel' := id }
        exact ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
      · obtain ⟨p⟩ := hconn.preconnected x.val a₀.val
        obtain ⟨w, q, hwT, hq_int, _⟩ :=
          exists_first_hit_walk (T := A₁ ∪ D) p (Or.inl a₀.property)
        have hxw : x.val ≠ w := fun h ↦ hwT.elim (h ▸ hxA₁) (h ▸ x.property)
        have hwA₁ : w ∈ A₁ := by
          rcases hwT with h | hwD
          · exact h
          · cases hqr : q.reverse with
            | nil => exact (hxw rfl).elim
            | @cons _ z _ hwz q' =>
              have hz_mem : z ∈ q.support.dropLast := by
                have hsupp := congrArg Walk.support hqr
                rw [Walk.support_reverse] at hsupp
                have hsupp' : q.support = q'.support.reverse ++ [w] := by
                  have hrev := congrArg List.reverse hsupp
                  simpa using hrev
                rw [hsupp', List.dropLast_concat]
                exact List.mem_reverse.mpr (Walk.start_mem_support q')
              have hz_not : z ∉ A₁ ∪ D := hq_int z hz_mem
              exact (hno_edge hwD ⟨fun h ↦ hz_not (Or.inl h), fun h ↦ hz_not (Or.inr h)⟩ hwz).elim
        have hq_Dc : ∀ z ∈ q.support, z ∈ Dᶜ := by
          intro z hz
          have hsupp_eq : q.support = q.support.dropLast ++ [w] := by
            have := List.dropLast_append_getLast (Walk.support_ne_nil q)
            rw [Walk.getLast_support] at this
            exact this.symm
          rw [hsupp_eq, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact fun hD ↦ hq_int z hz' (Or.inr hD)
          · exact hA₁sub hwA₁
        have hrxw : (G.induce Dᶜ).Reachable x ⟨w, hA₁sub hwA₁⟩ :=
          ⟨(q.induce Dᶜ hq_Dc).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
        obtain ⟨p₂⟩ := hA₁conn.preconnected ⟨w, hwA₁⟩ a₀
        let f : G.induce A₁ →g G.induce Dᶜ :=
          { toFun := fun z ↦ ⟨z.val, hA₁sub z.property⟩, map_rel' := id }
        exact hrxw.trans ⟨(p₂.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    exact (connected_iff _).mpr
      ⟨fun a b ↦ (hreach_a₀ a).trans (hreach_a₀ b).symm, ⟨⟨a₀.val, hA₁sub a₀.property⟩⟩⟩
  refine ⟨⟨⟨c₂, hc₂D⟩, ⟨hA₁conn.nonempty.some.val, hA₁sub hA₁conn.nonempty.some.property⟩,
    hA₁fin.subset hbdry_sub, hDconn, hDcconn⟩, hc₂D, hA₁sub, hbdry_sub⟩

/-- Every connected, locally finite graph with more than one end admits a tight cut whose two
sides are both infinite. -/
theorem exists_infinite_tightCut_of_not_hasAtMostOneEnd {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hnot1 : ¬ G.HasAtMostOneEnd) :
    ∃ A : Set V, G.IsTightCut A ∧ A.Infinite ∧ Aᶜ.Infinite := by
  classical
  change ¬ (∀ S : Set V, S.Finite → ∀ C₁ C₂ : (G.induce Sᶜ).ConnectedComponent,
    C₁.supp.Infinite → C₂.supp.Infinite → C₁ = C₂) at hnot1
  push Not at hnot1
  obtain ⟨S, hSfin, C₁, C₂, hC₁inf, hC₂inf, hCne⟩ := hnot1
  let A₁ : Set V := Subtype.val '' C₁.supp
  have hA₁inf : A₁.Infinite := hC₁inf.image (Subtype.val_injective.injOn)
  have hA₁conn : (G.induce A₁).Connected := by
    obtain ⟨x₀, hx₀⟩ := hC₁inf.nonempty
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨x₀.val, ⟨x₀, hx₀, rfl⟩⟩⟩⟩
    obtain ⟨xa, hxa, hxa_eq⟩ := a.property
    obtain ⟨xb, hxb, hxb_eq⟩ := b.property
    obtain ⟨w⟩ := ConnectedComponent.exact (hxa.trans hxb.symm)
    let q : (G.induce A₁).Walk ⟨xa.val, ⟨xa, hxa, rfl⟩⟩ ⟨xb.val, ⟨xb, hxb, rfl⟩⟩ :=
      (w.map { toFun := Subtype.val, map_rel' := id }).induce A₁ (fun z hz ↦ by
        rw [Walk.support_map] at hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact ⟨z', (ConnectedComponent.sound (w.takeUntil z' hz').reachable.symm).trans hxa, rfl⟩)
    exact ⟨q.copy (Subtype.ext hxa_eq) (Subtype.ext hxb_eq)⟩
  have hA₁fin : (edgeBoundary G A₁).Finite := by
    have hsub : edgeBoundary G A₁ ⊆
        ⋃ s ∈ S, (fun u ↦ s(u, s)) '' G.neighborSet s := by
      rintro ⟨u, v⟩ h
      obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
      rcases hsep with ⟨⟨x, hxC₁, rfl⟩, hvA₁⟩ | ⟨⟨x, hxC₁, rfl⟩, huA₁⟩
      · have hvS : v ∈ S := by
          by_contra hvSc
          have hadj' : (G.induce Sᶜ).Adj x ⟨v, hvSc⟩ := hadj
          exact hvA₁ ⟨⟨v, hvSc⟩, (ConnectedComponent.sound hadj'.symm.reachable).trans hxC₁, rfl⟩
        exact Set.mem_biUnion hvS ⟨x.val, hadj.symm, rfl⟩
      · have huS : u ∈ S := by
          by_contra huSc
          have hadj' : (G.induce Sᶜ).Adj x ⟨u, huSc⟩ := hadj.symm
          exact huA₁ ⟨⟨u, huSc⟩, (ConnectedComponent.sound hadj'.symm.reachable).trans hxC₁, rfl⟩
        exact Set.mem_biUnion huS ⟨x.val, hadj, Sym2.eq_swap⟩
    refine (hSfin.biUnion fun s _ ↦ ?_).subset hsub
    have hnb : (G.neighborSet s).Finite := by
      rw [← G.coe_neighborFinset s]; exact (G.neighborFinset s).finite_toSet
    exact hnb.image _
  have hC₂_sub : Subtype.val '' C₂.supp ⊆ A₁ᶜ := by
    rintro v ⟨y, hyC₂, rfl⟩ ⟨x, hxC₁, hxy⟩
    have heq : x = y := Subtype.ext hxy
    exact hCne (hxC₁.symm.trans (heq ▸ hyC₂))
  obtain ⟨y₀, hy₀C₂⟩ := hC₂inf.nonempty
  have hy₀_mem : y₀.val ∈ A₁ᶜ := hC₂_sub ⟨y₀, hy₀C₂, rfl⟩
  let K : (G.induce A₁ᶜ).ConnectedComponent := (G.induce A₁ᶜ).connectedComponentMk ⟨y₀.val, hy₀_mem⟩
  let D : Set V := Subtype.val '' K.supp
  obtain ⟨hDtight, _, hA₁sub, _⟩ := component_of_compl_isTightCut hconn hA₁conn hA₁fin hy₀_mem
  have hC₂_sub_D : Subtype.val '' C₂.supp ⊆ D := by
    rintro v ⟨y, hyC₂, rfl⟩
    obtain ⟨w⟩ := ConnectedComponent.exact (hy₀C₂.trans hyC₂.symm)
    let q : (G.induce A₁ᶜ).Walk ⟨y₀.val, hy₀_mem⟩ ⟨y.val, hC₂_sub ⟨y, hyC₂, rfl⟩⟩ :=
      (w.map { toFun := Subtype.val, map_rel' := id }).induce A₁ᶜ (fun z hz ↦ by
        rw [Walk.support_map] at hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact hC₂_sub ⟨z',
          (ConnectedComponent.sound (w.takeUntil z' hz').reachable.symm).trans hy₀C₂, rfl⟩)
    exact ⟨⟨y.val, hC₂_sub ⟨y, hyC₂, rfl⟩⟩, ConnectedComponent.sound q.reachable.symm, rfl⟩
  have hDinf : D.Infinite := (hC₂inf.image Subtype.val_injective.injOn).mono hC₂_sub_D
  have hDcinf : Dᶜ.Infinite := hA₁inf.mono hA₁sub
  exact ⟨D, hDtight, hDinf, hDcinf⟩

end TightCuts

/-! ### 3. Structure Tree of an `Aut(G)`-Invariant Nested Cut System -/

section StructureTree

variable {V : Type*}

/-- The `Aut(G)`-orbit equivalence relation on vertex subsets `Set V`. -/
def cutOrbitSetoid (G : SimpleGraph V) : Setoid (Set V) where
  r A B := ∃ g : G ≃g G, (g : V → V) '' A = B
  iseqv :=
    ⟨fun A ↦ ⟨1, by ext x; simp⟩,
     fun ⟨g, hg⟩ ↦ ⟨g.symm, by
       rw [← hg]; ext x; simp only [Set.mem_image]
       exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
         fun hx ↦ ⟨g x, ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩⟩⟩,
     fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, by
       rw [← hg₂, ← hg₁]; ext x; simp only [Set.mem_image, RelIso.coe_mul, Function.comp_apply]
       exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨g₁ y, ⟨y, hy, rfl⟩, rfl⟩,
         by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩⟩⟩⟩

/-- The set of `Aut(G)`-orbits of a family of vertex subsets `ℰ : Set (Set V)`. -/
def cutOrbits (G : SimpleGraph V) (ℰ : Set (Set V)) : Set (Quotient (cutOrbitSetoid G)) :=
  Quotient.mk (cutOrbitSetoid G) '' ℰ

/-- An `Aut(G)`-invariant, complement-closed, pairwise-nested family of infinite tight cuts with
finitely many `Aut(G)`-orbits. -/
def IsCutSystem (G : SimpleGraph V) (ℰ : Set (Set V)) : Prop :=
  (∀ A ∈ ℰ, G.IsTightCut A ∧ A.Infinite ∧ Aᶜ.Infinite) ∧
  (∀ A ∈ ℰ, Aᶜ ∈ ℰ) ∧
  (∀ (g : G ≃g G) {A : Set V}, A ∈ ℰ → (g : V → V) '' A ∈ ℰ) ∧
  (∀ A ∈ ℰ, ∀ B ∈ ℰ, CutNested A B) ∧
  (cutOrbits G ℰ).Finite

lemma IsCutSystem.tight {G : SimpleGraph V} {ℰ : Set (Set V)} (h : G.IsCutSystem ℰ) :
    ∀ A ∈ ℰ, G.IsTightCut A ∧ A.Infinite ∧ Aᶜ.Infinite := h.1

lemma IsCutSystem.compl_mem {G : SimpleGraph V} {ℰ : Set (Set V)} (h : G.IsCutSystem ℰ) :
    ∀ A ∈ ℰ, Aᶜ ∈ ℰ := h.2.1

lemma IsCutSystem.smul_mem {G : SimpleGraph V} {ℰ : Set (Set V)} (h : G.IsCutSystem ℰ) :
    ∀ (g : G ≃g G) {A : Set V}, A ∈ ℰ → (g : V → V) '' A ∈ ℰ := h.2.2.1

lemma IsCutSystem.nested {G : SimpleGraph V} {ℰ : Set (Set V)} (h : G.IsCutSystem ℰ) :
    ∀ A ∈ ℰ, ∀ B ∈ ℰ, CutNested A B := h.2.2.2.1

lemma IsCutSystem.finite_orbits {G : SimpleGraph V} {ℰ : Set (Set V)} (h : G.IsCutSystem ℰ) :
    (cutOrbits G ℰ).Finite := h.2.2.2.2

@[simp] lemma cutOrbits_empty (G : SimpleGraph V) : cutOrbits G ∅ = ∅ := by
  simp [cutOrbits]

lemma isCutSystem_empty (G : SimpleGraph V) : G.IsCutSystem ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ h ↦ h.elim,
    by rw [cutOrbits_empty]; exact Set.finite_empty⟩

/-- Every cut system `ℰ` has a uniform upper bound on edge-boundary sizes `|∂_G A|`. -/
lemma IsCutSystem.exists_edgeBoundary_bound {G : SimpleGraph V} {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) :
    ∃ M : ℕ, ∀ A ∈ ℰ, (edgeBoundary G A).ncard ≤ M := by
  classical
  let M : ℕ := hCS.finite_orbits.toFinset.sup fun q ↦ (edgeBoundary G (Quotient.out q)).ncard
  refine ⟨M, fun A hA ↦ ?_⟩
  have hq : ⟦A⟧ ∈ cutOrbits G ℰ := ⟨A, hA, rfl⟩
  let q : Quotient (cutOrbitSetoid G) := ⟦A⟧
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
  have hnc : (edgeBoundary G A).ncard = (edgeBoundary G (Quotient.out q)).ncard := by
    rw [← hg, edgeBoundary_ncard_smul]
  rw [hnc]
  exact Finset.le_sup (f := fun r ↦ (edgeBoundary G (Quotient.out r)).ncard)
    (hCS.finite_orbits.mem_toFinset.mpr hq)

/-- In a connected graph, only finitely many cuts in a cut system `ℰ` separate any two given
vertices `u, v`. -/
lemma IsCutSystem.finite_separating {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) (u v : V) :
    {A ∈ ℰ | u ∈ A ∧ v ∉ A}.Finite := by
  obtain ⟨M, hM⟩ := hCS.exists_edgeBoundary_bound
  exact (finite_tightCuts_separating M G u v (hconn.preconnected u v)).subset
    fun A ⟨hA, hu, hv⟩ ↦ ⟨(hCS.tight A hA).1, hM A hA, hu, hv⟩

/-- The principal orientation of `ℰ` at a vertex `v : V`: `{A ∈ ℰ | v ∈ A}`. -/
def principalOrient (ℰ : Set (Set V)) (v : V) : Set (Set V) :=
  {A ∈ ℰ | v ∈ A}

@[simp] lemma mem_principalOrient_iff {ℰ : Set (Set V)} {v : V} {A : Set V} :
    A ∈ principalOrient ℰ v ↔ A ∈ ℰ ∧ v ∈ A :=
  Iff.rfl

/-- A consistent, finite-distance orientation of a cut system `ℰ`. -/
def CutNode (ℰ : Set (Set V)) : Type _ :=
  {O : Set (Set V) //
    O ⊆ ℰ ∧
    (∀ A ∈ ℰ, (A ∈ O ∧ Aᶜ ∉ O) ∨ (Aᶜ ∈ O ∧ A ∉ O)) ∧
    (∀ A ∈ O, ∀ B ∈ ℰ, A ⊆ B → B ∈ O) ∧
    (∀ v : V, (O \ principalOrient ℰ v).Finite)}

/-- The principal orientation `principalOrient ℰ v` packaged as a `CutNode ℰ`. -/
def principalCutNode {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) (v : V) : CutNode ℰ :=
  ⟨principalOrient ℰ v,
    fun _ h ↦ h.1,
    fun A hA ↦ by
      by_cases hv : v ∈ A
      · exact Or.inl ⟨⟨hA, hv⟩, fun h ↦ h.2 hv⟩
      · exact Or.inr ⟨⟨hCS.compl_mem A hA, hv⟩, fun h ↦ hv h.2⟩,
    fun _ hA _ hB hAB ↦ ⟨hB, hAB hA.2⟩,
    fun u ↦ (hCS.finite_separating hconn v u).subset fun A ⟨⟨hA, hv⟩, hu⟩ ↦
      ⟨hA, hv, fun h ↦ hu ⟨hA, h⟩⟩⟩

lemma CutNode.mem_or_compl_mem {ℰ : Set (Set V)} (O : CutNode ℰ) {A : Set V} (hA : A ∈ ℰ) :
    A ∈ O.val ∨ Aᶜ ∈ O.val :=
  (O.property.2.1 A hA).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

lemma CutNode.not_mem_compl {ℰ : Set (Set V)} (O : CutNode ℰ) {A : Set V} (hA : A ∈ O.val) :
    Aᶜ ∉ O.val := by
  rcases O.property.2.1 A (O.property.1 hA) with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact (h hA).elim

lemma CutNode.compl_mem_iff_not_mem {ℰ : Set (Set V)} (O : CutNode ℰ) {A : Set V} (hA : A ∈ ℰ) :
    Aᶜ ∈ O.val ↔ A ∉ O.val := by
  rcases O.property.2.1 A hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h ↦ (h2 h).elim, fun h ↦ (h h1).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

lemma CutNode.eq_of_subset {ℰ : Set (Set V)} {O₁ O₂ : CutNode ℰ} (hsub : O₁.val ⊆ O₂.val) :
    O₁ = O₂ := by
  apply Subtype.ext
  refine Set.Subset.antisymm hsub fun A hA₂ ↦ ?_
  by_contra hA₁
  have hAc₁ : Aᶜ ∈ O₁.val := (O₁.compl_mem_iff_not_mem (O₂.property.1 hA₂)).mpr hA₁
  exact O₂.not_mem_compl hA₂ (hsub hAc₁)

lemma CutNode.finite_sdiff {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (O₁ O₂ : CutNode ℰ) : (O₁.val \ O₂.val).Finite := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hsub : O₁.val \ O₂.val ⊆
      (O₁.val \ principalOrient ℰ v₀) ∪ (fun A ↦ Aᶜ) '' (O₂.val \ principalOrient ℰ v₀) := by
    intro A ⟨hA₁, hA₂⟩
    by_cases hv : v₀ ∈ A
    · right
      have hAℰ : A ∈ ℰ := O₁.property.1 hA₁
      have hAc₂ : Aᶜ ∈ O₂.val := (O₂.compl_mem_iff_not_mem hAℰ).mpr hA₂
      exact ⟨Aᶜ, ⟨hAc₂, fun h ↦ h.2 hv⟩, compl_compl A⟩
    · exact Or.inl ⟨hA₁, fun h ↦ hv h.2⟩
  exact ((O₁.property.2.2.2 v₀).union ((O₂.property.2.2.2 v₀).image _)).subset hsub

/-- The structure tree on `CutNode ℰ`: two orientations are adjacent iff they differ by flipping
a single cut pair `{A, Aᶜ}`. -/
def cutTree (ℰ : Set (Set V)) : SimpleGraph (CutNode ℰ) where
  Adj O₁ O₂ := ∃ A ∈ O₁.val, Aᶜ ∈ O₂.val ∧ O₁.val \ {A} = O₂.val \ {Aᶜ}
  symm := ⟨fun _ _ ⟨A, hA₁, hAc₂, heq⟩ ↦
    ⟨Aᶜ, hAc₂, by rwa [compl_compl], by rw [compl_compl]; exact heq.symm⟩⟩
  loopless := ⟨fun O ⟨A, hA, hAc, _⟩ ↦ O.not_mem_compl hA hAc⟩

/-- The vertex bag `cutPart ℰ O` consists of all vertices whose principal orientation equals `O`. -/
def cutPart (ℰ : Set (Set V)) (O : CutNode ℰ) : Set V :=
  {v : V | ∀ A ∈ O.val, v ∈ A}

@[simp] lemma mem_cutPart_iff {ℰ : Set (Set V)} {O : CutNode ℰ} {v : V} :
    v ∈ cutPart ℰ O ↔ ∀ A ∈ O.val, v ∈ A :=
  Iff.rfl

lemma mem_cutPart_iff_principalCutNode_eq {G : SimpleGraph V} (hconn : G.Connected)
    {ℰ : Set (Set V)} (hCS : G.IsCutSystem ℰ) {O : CutNode ℰ} {v : V} :
    v ∈ cutPart ℰ O ↔ principalCutNode hconn hCS v = O := by
  constructor
  · intro hv
    exact (CutNode.eq_of_subset (O₁ := O) (O₂ := principalCutNode hconn hCS v)
      fun A hA ↦ ⟨O.property.1 hA, hv A hA⟩).symm
  · rintro rfl A hA
    exact hA.2

/-- Every cut `A ∈ ℰ` is flipped by at most one directed edge `(O₁, O₂)` of `cutTree ℰ`. -/
lemma cutTree_unique_flip {G : SimpleGraph V} {ℰ : Set (Set V)} (hCS : G.IsCutSystem ℰ)
    {O₁ O₂ P₁ P₂ : CutNode ℰ} {A : Set V}
    (h1 : A ∈ O₁.val) (h2 : Aᶜ ∈ O₂.val) (heqO : O₁.val \ {A} = O₂.val \ {Aᶜ})
    (hp1 : A ∈ P₁.val) (hp2 : Aᶜ ∈ P₂.val) (heqP : P₁.val \ {A} = P₂.val \ {Aᶜ}) :
    O₁ = P₁ ∧ O₂ = P₂ := by
  have hAℰ : A ∈ ℰ := O₁.property.1 h1
  have hsub : O₁.val ⊆ P₁.val := by
    intro B hBO₁
    by_cases hBA : B = A
    · exact hBA ▸ hp1
    · have hBℰ : B ∈ ℰ := O₁.property.1 hBO₁
      have hBO₂ : B ∈ O₂.val := by
        have hmem : B ∈ O₁.val \ {A} := ⟨hBO₁, hBA⟩
        rw [heqO] at hmem; exact hmem.1
      have hBneAc : B ≠ Aᶜ := fun h ↦ O₁.not_mem_compl h1 (h ▸ hBO₁)
      rcases hCS.nested A hAℰ B hBℰ with h | h | h | h
      · exact P₁.property.2.2.1 A hp1 B hBℰ h
      · exact (O₁.not_mem_compl hBO₁ (O₁.property.2.2.1 A h1 Bᶜ (hCS.compl_mem B hBℰ) h)).elim
      · have hBP₂ : B ∈ P₂.val := P₂.property.2.2.1 Aᶜ hp2 B hBℰ h
        have hmem : B ∈ P₂.val \ {Aᶜ} := ⟨hBP₂, hBneAc⟩
        rw [← heqP] at hmem; exact hmem.1
      · exact (O₂.not_mem_compl hBO₂ (O₂.property.2.2.1 Aᶜ h2 Bᶜ (hCS.compl_mem B hBℰ) h)).elim
  have hO₁P₁ : O₁ = P₁ := CutNode.eq_of_subset hsub
  have hO₂P₂ : O₂ = P₂ := by
    apply CutNode.eq_of_subset
    intro B hBO₂
    by_cases hBAc : B = Aᶜ
    · exact hBAc ▸ hp2
    · have hmem : B ∈ O₂.val \ {Aᶜ} := ⟨hBO₂, hBAc⟩
      rw [← heqO, hO₁P₁, heqP] at hmem
      exact hmem.1
  exact ⟨hO₁P₁, hO₂P₂⟩

/-- Minimal-cut flipping step: if `O₁ ≠ O₂`, flipping an inclusion-minimal element of `O₁ \ O₂`
produces an adjacent node `O'` strictly reducing `(O₁ \ O₂).ncard`. -/
lemma exists_flip_step {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) {O₁ O₂ : CutNode ℰ} (hne : O₁ ≠ O₂) :
    ∃ (O' : CutNode ℰ) (A : Set V),
      A ∈ O₁.val \ O₂.val ∧ Aᶜ ∈ O'.val ∧ O₁.val \ {A} = O'.val \ {Aᶜ} ∧
      O'.val \ O₂.val = (O₁.val \ O₂.val) \ {A} := by
  classical
  let Δ : Set (Set V) := O₁.val \ O₂.val
  have hΔfin : Δ.Finite := CutNode.finite_sdiff hconn O₁ O₂
  have hΔne : Δ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne (CutNode.eq_of_subset hemp)
  obtain ⟨A, hAΔ, hAmin⟩ := hΔfin.exists_minimalFor id Δ hΔne
  have hA₁ : A ∈ O₁.val := hAΔ.1
  have hA₂ : A ∉ O₂.val := hAΔ.2
  have hAℰ : A ∈ ℰ := O₁.property.1 hA₁
  have hAcℰ : Aᶜ ∈ ℰ := hCS.compl_mem A hAℰ
  have hAc₂ : Aᶜ ∈ O₂.val := (O₂.compl_mem_iff_not_mem hAℰ).mpr hA₂
  have hAc₁ : Aᶜ ∉ O₁.val := O₁.not_mem_compl hA₁
  have hAneAc : A ≠ Aᶜ := fun h ↦ by
    obtain ⟨x, hx⟩ := (hCS.tight A hAℰ).1.1
    have : x ∈ Aᶜ := h ▸ hx
    exact this hx
  let S' : Set (Set V) := (O₁.val \ {A}) ∪ {Aᶜ}
  have hS'_sub : S' ⊆ ℰ := by
    rintro B (⟨hB, _⟩ | rfl)
    · exact O₁.property.1 hB
    · exact hAcℰ
  have hS'_choice : ∀ B ∈ ℰ, (B ∈ S' ∧ Bᶜ ∉ S') ∨ (Bᶜ ∈ S' ∧ B ∉ S') := by
    intro B hB
    by_cases hBA : B = A
    · subst hBA; right
      refine ⟨Or.inr rfl, fun h ↦ ?_⟩
      rcases h with ⟨_, hneA⟩ | hEq
      · exact hneA rfl
      · exact hAneAc hEq
    · by_cases hBAc : B = Aᶜ
      · subst hBAc; left
        refine ⟨Or.inr rfl, fun h ↦ ?_⟩
        rw [compl_compl] at h
        rcases h with ⟨_, hneA⟩ | hEq
        · exact hneA rfl
        · exact hAneAc hEq
      · rcases O₁.property.2.1 B hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨Or.inl ⟨h1, hBA⟩, ?_⟩
          rintro (⟨hc, _⟩ | hEq)
          · exact h2 hc
          · exact hBA (by rw [← compl_compl B, Set.mem_singleton_iff.mp hEq, compl_compl])
        · right
          refine ⟨Or.inl ⟨h1, fun hEq ↦
              hBAc (by rw [← compl_compl B, Set.mem_singleton_iff.mp hEq])⟩, ?_⟩
          rintro (⟨hb, _⟩ | hEq)
          · exact h2 hb
          · exact hBAc hEq
  have hS'_up : ∀ B ∈ S', ∀ C ∈ ℰ, B ⊆ C → C ∈ S' := by
    intro B hB C hC hBC
    rcases hB with ⟨hB₁, hBneA⟩ | rfl
    · have hC₁ : C ∈ O₁.val := O₁.property.2.2.1 B hB₁ C hC hBC
      refine Or.inl ⟨hC₁, fun hCA ↦ ?_⟩
      have hBA : B ⊆ A := hCA ▸ hBC
      have hB₂ : B ∈ O₂.val := by
        by_contra hBnot₂
        have hAB : A ⊆ B := hAmin ⟨hB₁, hBnot₂⟩ hBA
        exact hBneA (Set.Subset.antisymm hBA hAB)
      exact hA₂ (O₂.property.2.2.1 B hB₂ A hAℰ hBA)
    · by_cases hCAc : C = Aᶜ
      · exact Or.inr hCAc
      · have hCneA : C ≠ A := fun hCA ↦ by
          obtain ⟨x, hx⟩ := (hCS.tight A hAℰ).1.2.1
          exact hx (hCA ▸ hBC hx)
        refine Or.inl ⟨?_, hCneA⟩
        by_contra hCnot₁
        have hCc₁ : Cᶜ ∈ O₁.val := (O₁.compl_mem_iff_not_mem hC).mpr hCnot₁
        have hCc_sub_A : Cᶜ ⊆ A := Set.compl_subset_comm.mp hBC
        have hCc_ne_A : Cᶜ ≠ A := fun h ↦ hCAc (by rw [← h, compl_compl])
        have hCc₂ : Cᶜ ∈ O₂.val := by
          by_contra hCcnot₂
          have hAsubCc : A ⊆ Cᶜ := hAmin ⟨hCc₁, hCcnot₂⟩ hCc_sub_A
          exact hCc_ne_A (Set.Subset.antisymm hCc_sub_A hAsubCc)
        have hA_in_O₂ : A ∈ O₂.val := O₂.property.2.2.1 Cᶜ hCc₂ A hAℰ hCc_sub_A
        exact hA₂ hA_in_O₂
  have hS'_fin : ∀ v : V, (S' \ principalOrient ℰ v).Finite := fun v ↦
    ((O₁.property.2.2.2 v).union (Set.finite_singleton Aᶜ)).subset fun B ⟨hB, hv⟩ ↦ by
      rcases hB with ⟨hB₁, _⟩ | rfl
      · exact Or.inl ⟨hB₁, hv⟩
      · exact Or.inr rfl
  let O' : CutNode ℰ := ⟨S', hS'_sub, hS'_choice, hS'_up, hS'_fin⟩
  refine ⟨O', A, hAΔ, Or.inr rfl, ?_, ?_⟩
  · ext B; simp only [O', S', Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hB₁, hBneA⟩
      exact ⟨Or.inl ⟨hB₁, hBneA⟩, fun h ↦ hAc₁ (h ▸ hB₁)⟩
    · rintro ⟨⟨hB₁, hBneA⟩ | hEq, hBneAc⟩
      · exact ⟨hB₁, hBneA⟩
      · exact (hBneAc hEq).elim
  · ext B; simp only [O', S', Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hB₁, hBneA⟩ | rfl, hB₂⟩
      · exact ⟨⟨hB₁, hB₂⟩, hBneA⟩
      · exact (hB₂ hAc₂).elim
    · rintro ⟨⟨hB₁, hB₂⟩, hBneA⟩
      exact ⟨Or.inl ⟨hB₁, hBneA⟩, hB₂⟩

/-- Greedy walk between any two nodes `O₁, O₂ : CutNode ℰ` whose edges only flip cuts in
`O₁ \ O₂`. -/
lemma exists_greedy_walk {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) (O₁ O₂ : CutNode ℰ) :
    ∃ w : (cutTree ℰ).Walk O₁ O₂,
      ∀ A ∈ ℰ, A ∈ O₁.val → A ∈ O₂.val → ∀ P ∈ w.support, A ∈ P.val := by
  classical
  suffices h : ∀ (n : ℕ) (O₁ O₂ : CutNode ℰ), (O₁.val \ O₂.val).ncard = n →
      ∃ w : (cutTree ℰ).Walk O₁ O₂,
        ∀ A ∈ ℰ, A ∈ O₁.val → A ∈ O₂.val → ∀ P ∈ w.support, A ∈ P.val by
    exact h (O₁.val \ O₂.val).ncard O₁ O₂ rfl
  intro n
  induction n with
  | zero =>
    intro O₁ O₂ h0
    have hemp : O₁.val \ O₂.val = ∅ :=
      (Set.ncard_eq_zero (CutNode.finite_sdiff hconn O₁ O₂)).mp h0
    have heq : O₁ = O₂ := CutNode.eq_of_subset (Set.sdiff_eq_empty.mp hemp)
    subst heq
    exact ⟨Walk.nil, fun A _ hA _ P hP ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hP; exact hP ▸ hA⟩
  | succ n ih =>
    intro O₁ O₂ hn
    have hne : O₁ ≠ O₂ := fun h ↦ by subst h; simp at hn
    obtain ⟨O', B, hBΔ, hBc', heq1, hdiff⟩ := exists_flip_step hconn hCS hne
    have hcard' : (O'.val \ O₂.val).ncard = n := by
      have hfin' : (O'.val \ O₂.val).Finite := CutNode.finite_sdiff hconn O' O₂
      have hnotB : B ∉ O'.val \ O₂.val := by rw [hdiff]; exact fun h ↦ h.2 rfl
      have hins : insert B (O'.val \ O₂.val) = O₁.val \ O₂.val := by
        rw [hdiff]; ext X; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hBΔ) (fun h1 ↦ h1.1),
          fun h ↦ by by_cases hX : X = B <;> tauto⟩
      have hnc := Set.ncard_insert_of_notMem hnotB hfin'
      rw [hins, hn] at hnc
      omega
    obtain ⟨w', hw'⟩ := ih O' O₂ hcard'
    have hadj : (cutTree ℰ).Adj O₁ O' := ⟨B, hBΔ.1, hBc', heq1⟩
    refine ⟨Walk.cons hadj w', fun A hA hA₁ hA₂ P hP ↦ ?_⟩
    rcases List.mem_cons.mp hP with rfl | hP'
    · exact hA₁
    · have hAneB : A ≠ B := fun h ↦ hBΔ.2 (h ▸ hA₂)
      have hA' : A ∈ O'.val := by
        have hmem : A ∈ O₁.val \ {B} := ⟨hA₁, hAneB⟩
        rw [heq1] at hmem; exact hmem.1
      exact hw' A hA hA' hA₂ P hP'

/-- Walking in `cutTree ℰ` without crossing an edge flipping `{A, Aᶜ}` preserves membership of
`A`. -/
lemma mem_of_walk_deleteEdge_cutTree {G : SimpleGraph V} {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) {O₁ O₂ : CutNode ℰ} {A : Set V}
    (h1 : A ∈ O₁.val) (h2 : Aᶜ ∈ O₂.val) (heqO : O₁.val \ {A} = O₂.val \ {Aᶜ})
    {P Q : CutNode ℰ} (w : ((cutTree ℰ).deleteEdges {s(O₁, O₂)}).Walk P Q) (hAP : A ∈ P.val) :
    A ∈ Q.val := by
  induction w with
  | nil => exact hAP
  | @cons X Y Z hXY q ih =>
    obtain ⟨⟨B, hBX, hBcY, heqXY⟩, hneEdge⟩ := hXY
    have hAneB : A ≠ B := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := cutTree_unique_flip hCS h1 h2 heqO hBX hBcY heqXY
      have hneO : O₁ ≠ O₂ := fun h ↦ O₁.not_mem_compl h1 (h ▸ h2)
      exact hneEdge ⟨Set.mem_singleton _, hneO⟩
    have hAY : A ∈ Y.val := by
      have hmem : A ∈ X.val \ {B} := ⟨hAP, hAneB⟩
      rw [heqXY] at hmem; exact hmem.1
    exact ih hAY

/-- `cutTree ℰ` is a tree. -/
theorem isTree_cutTree {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) : (cutTree ℰ).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun O₁ O₂ ↦ ⟨(exists_greedy_walk hconn hCS O₁ O₂).choose⟩,
    ⟨principalCutNode hconn hCS hconn.nonempty.some⟩⟩, ?_⟩
  intro O w hw
  cases w with
  | nil => exact hw.ne_nil rfl
  | @cons _ O' _ hOO' q =>
    obtain ⟨A, hA₁, hAc₂, heqO⟩ := hOO'
    have hnot_edge : s(O, O') ∉ q.edges := (List.nodup_cons.mp hw.edges_nodup).1
    have hreach : ((cutTree ℰ).deleteEdges {s(O, O')}).Reachable O' O :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hnot_edge⟩
    obtain ⟨q'⟩ := hreach
    have hAcO : Aᶜ ∈ O.val :=
      mem_of_walk_deleteEdge_cutTree hCS (O₁ := O') (O₂ := O) (A := Aᶜ)
        hAc₂ (by rwa [compl_compl]) (by rw [compl_compl]; exact heqO.symm)
        (by
          have hsym : s(O, O') = s(O', O) := Sym2.eq_swap
          rw [← hsym]; exact q') hAc₂
    exact O.not_mem_compl hA₁ hAcO

/-- Characterization of `treeSide (cutTree ℰ) O₁ O₂` as `{O | A ∈ O}` for the flipped cut `A`. -/
lemma treeSide_cutTree_eq {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) {O₁ O₂ : CutNode ℰ} {A : Set V}
    (h1 : A ∈ O₁.val) (h2 : Aᶜ ∈ O₂.val) (heqO : O₁.val \ {A} = O₂.val \ {Aᶜ}) :
    treeSide (cutTree ℰ) O₁ O₂ = {O : CutNode ℰ | A ∈ O.val} := by
  ext O
  rw [mem_treeSide_iff]
  constructor
  · rintro ⟨w⟩
    exact mem_of_walk_deleteEdge_cutTree hCS h1 h2 heqO w h1
  · intro hAO
    obtain ⟨w, hw⟩ := exists_greedy_walk hconn hCS O₁ O
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w, fun hedge ↦ ?_⟩
    have hO₂_mem : O₂ ∈ w.support := Walk.snd_mem_support_of_mem_edges w hedge
    have hAO₂ : A ∈ O₂.val := hw A (O₁.property.1 h1) h1 hAO O₂ hO₂_mem
    exact O₂.not_mem_compl hAO₂ h2

/-- The branch side of a directed edge `(O₁, O₂)` flipping `A` in `cutTree ℰ` is literally `A`. -/
lemma branchSide_cutTree_eq {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) {O₁ O₂ : CutNode ℰ} {A : Set V}
    (h1 : A ∈ O₁.val) (h2 : Aᶜ ∈ O₂.val) (heqO : O₁.val \ {A} = O₂.val \ {Aᶜ}) :
    branchSide (cutTree ℰ) (cutPart ℰ) O₁ O₂ = A := by
  ext v
  rw [mem_branchSide_iff, treeSide_cutTree_eq hconn hCS h1 h2 heqO]
  constructor
  · rintro ⟨O, hAO, hvO⟩; exact hvO A hAO
  · intro hvA
    exact ⟨principalCutNode hconn hCS v, ⟨O₁.property.1 h1, hvA⟩,
      (mem_cutPart_iff_principalCutNode_eq hconn hCS).mpr rfl⟩

/-- Every cut `A ∈ ℰ` is realized as the flip of some directed edge of `cutTree ℰ`. -/
lemma exists_edge_of_mem_cutSystem {G : SimpleGraph V} (hconn : G.Connected) {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) {A : Set V} (hA : A ∈ ℰ) :
    ∃ O₁ O₂ : CutNode ℰ, A ∈ O₁.val ∧ Aᶜ ∈ O₂.val ∧ O₁.val \ {A} = O₂.val \ {Aᶜ} := by
  obtain ⟨u, hu⟩ := (hCS.tight A hA).1.1
  obtain ⟨v, hv⟩ := (hCS.tight A hA).1.2.1
  let Ou := principalCutNode hconn hCS u
  let Ov := principalCutNode hconn hCS v
  obtain ⟨w⟩ := (isTree_cutTree hconn hCS).connected.preconnected Ou Ov
  have hflip : ∀ {X Y : CutNode ℰ} (p : (cutTree ℰ).Walk X Y),
      A ∈ X.val → A ∉ Y.val →
      ∃ O₁ O₂ : CutNode ℰ, A ∈ O₁.val ∧ Aᶜ ∈ O₂.val ∧ O₁.val \ {A} = O₂.val \ {Aᶜ} := by
    intro X Y p hAX hAY
    induction p with
    | nil => exact (hAY hAX).elim
    | @cons P Q R hPQ q ih =>
      by_cases hAQ : A ∈ Q.val
      · exact ih hAQ hAY
      · obtain ⟨B, hBP, hBcQ, heqPQ⟩ := hPQ
        have hBA : B = A := by
          by_contra hne
          have hmem : A ∈ P.val \ {B} := ⟨hAX, fun h ↦ hne h.symm⟩
          rw [heqPQ] at hmem; exact hAQ hmem.1
        subst hBA
        exact ⟨P, Q, hBP, hBcQ, heqPQ⟩
  exact hflip w ⟨hA, hu⟩ (fun h ↦ hv h.2)

/-- The `Aut(G)`-action on `CutNode ℰ` by pointwise image of cuts. -/
@[instance_reducible]
def cutNodeAction {G : SimpleGraph V} {ℰ : Set (Set V)} (hCS : G.IsCutSystem ℰ) :
    MulAction (G ≃g G) (CutNode ℰ) where
  smul g O :=
    let im : Set V → Set V := fun A ↦ (g : V → V) '' A
    have hcmpl : ∀ A : Set V, im Aᶜ = (im A)ᶜ := fun A ↦ by
      ext v; simp only [im, Set.mem_compl_iff, Set.mem_image]
      exact ⟨fun ⟨u, hu, hgu⟩ ⟨w, hw, hgw⟩ ↦ hu (g.injective (hgw.trans hgu.symm) ▸ hw),
        fun hv ↦ ⟨g.symm v, fun hA ↦ hv ⟨g.symm v, hA, g.apply_symm_apply v⟩,
          g.apply_symm_apply v⟩⟩
    have hpre : ∀ A : Set V, im ((g.symm : V → V) '' A) = A := fun A ↦ by
      ext v; simp only [im, Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
        fun hv ↦ ⟨g.symm v, ⟨v, hv, rfl⟩, g.apply_symm_apply v⟩⟩
    ⟨im '' O.val,
      by rintro _ ⟨A, hA, rfl⟩; exact hCS.smul_mem g (O.property.1 hA),
      fun A hA ↦ by
        have hA' : (g.symm : V → V) '' A ∈ ℰ := hCS.smul_mem g.symm hA
        have hinj : Function.Injective im := Set.image_injective.mpr g.injective
        rcases O.property.2.1 _ hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨⟨_, h1, hpre A⟩, fun ⟨B, hBO, hBeq⟩ ↦ h2 ?_⟩
          have : B = ((g.symm : V → V) '' A)ᶜ := hinj (hBeq.trans ((hcmpl _).symm ▸ by rw [hpre]))
          exact this ▸ hBO
        · right
          refine ⟨⟨_, h1, (hcmpl _).trans (congrArg compl (hpre A))⟩, fun ⟨B, hBO, hBeq⟩ ↦ h2 ?_⟩
          have : B = (g.symm : V → V) '' A := hinj (hBeq.trans (hpre A).symm)
          exact this ▸ hBO,
      by
        rintro _ ⟨A, hAO, rfl⟩ B hB hAB
        have hB' : (g.symm : V → V) '' B ∈ ℰ := hCS.smul_mem g.symm hB
        have hsub : A ⊆ (g.symm : V → V) '' B := fun x hx ↦
          ⟨g x, hAB ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩
        exact ⟨_, O.property.2.2.1 A hAO _ hB' hsub, hpre B⟩,
      fun v ↦ ((O.property.2.2.2 (g.symm v)).image im).subset (by
        rintro _ ⟨⟨A, hAO, rfl⟩, hnot⟩
        exact ⟨A, ⟨hAO, fun h ↦ hnot ⟨hCS.smul_mem g h.1, ⟨g.symm v, h.2, g.apply_symm_apply v⟩⟩⟩,
          rfl⟩)⟩
  one_smul O := Subtype.ext (by
    change (fun A : Set V ↦ ((1 : G ≃g G) : V → V) '' A) '' O.val = O.val
    ext A; simp only [Set.mem_image]
    exact ⟨by rintro ⟨B, hB, rfl⟩; simpa using hB, fun hA ↦ ⟨A, hA, by simp⟩⟩)
  mul_smul g₁ g₂ O := Subtype.ext (by
    change (fun A : Set V ↦ ((g₁ * g₂ : G ≃g G) : V → V) '' A) '' O.val =
      (fun A : Set V ↦ (g₁ : V → V) '' A) '' ((fun A : Set V ↦ (g₂ : V → V) '' A) '' O.val)
    ext A; simp only [Set.mem_image, RelIso.coe_mul]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨(g₂ : V → V) '' B, ⟨B, hB, rfl⟩, by rw [Set.image_image]; rfl⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨B, hB, by rw [Set.image_image]; rfl⟩)

/-- `(cutTree ℰ, cutPart ℰ)` is an `Aut(G)`-canonical partition tree of `G`. -/
theorem isCanonicalPartitionTree_cutTree {G : SimpleGraph V} (hconn : G.Connected)
    {ℰ : Set (Set V)} (hCS : G.IsCutSystem ℰ) :
    G.IsCanonicalPartitionTree (cutTree ℰ) (cutPart ℰ) := by
  have hPT : G.IsPartitionTree (cutTree ℰ) (cutPart ℰ) :=
    { isTree := isTree_cutTree hconn hCS
      iUnion_eq_univ := by
        ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨principalCutNode hconn hCS v,
          (mem_cutPart_iff_principalCutNode_eq hconn hCS).mpr rfl⟩
      pairwise_disjoint := fun O₁ O₂ hne ↦ by
        dsimp only
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        rw [mem_cutPart_iff_principalCutNode_eq hconn hCS] at hv₁ hv₂
        exact hne (hv₁.symm.trans hv₂)
      connected_branch := fun {O₁ O₂} hOO' ↦ by
        obtain ⟨A, h1, h2, heq⟩ := hOO'
        rw [branchSide_cutTree_eq hconn hCS h1 h2 heq]
        exact (hCS.tight A (O₁.property.1 h1)).1.2.2.2.1
      finite_cut := fun {O₁ O₂} hOO' ↦ by
        obtain ⟨A, h1, h2, heq⟩ := hOO'
        have hside1 := branchSide_cutTree_eq hconn hCS h1 h2 heq
        have hside2 := branchSide_cutTree_eq hconn hCS (O₁ := O₂) (O₂ := O₁) (A := Aᶜ)
          h2 (by rwa [compl_compl]) (by rw [compl_compl]; exact heq.symm)
        have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2))
            (cutEdges G (cutTree ℰ) (cutPart ℰ) O₁ O₂) := by
          intro p₁ hp₁ p₂ hp₂ hEq
          rw [mem_cutEdges_iff, hside1, hside2] at hp₁ hp₂
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · exact (hp₂.2.2 (h1 ▸ hp₁.2.1)).elim
        have him : (fun p : V × V ↦ s(p.1, p.2)) '' cutEdges G (cutTree ℰ) (cutPart ℰ) O₁ O₂ ⊆
            edgeBoundary G A := by
          rintro _ ⟨p, hp, rfl⟩
          rw [mem_cutEdges_iff, hside1, hside2] at hp
          exact sym2_mem_edgeBoundary_iff.mpr ⟨hp.1, Or.inl ⟨hp.2.1, hp.2.2⟩⟩
        exact ((hCS.tight A (O₁.property.1 h1)).1.2.2.1.subset him).of_finite_image hinj
      nonempty_cut := fun {O₁ O₂} hOO' ↦ by
        obtain ⟨A, h1, h2, heq⟩ := hOO'
        have hside1 := branchSide_cutTree_eq hconn hCS h1 h2 heq
        have hside2 := branchSide_cutTree_eq hconn hCS (O₁ := O₂) (O₂ := O₁) (A := Aᶜ)
          h2 (by rwa [compl_compl]) (by rw [compl_compl]; exact heq.symm)
        have hAt := (hCS.tight A (O₁.property.1 h1)).1
        obtain ⟨e, he⟩ := edgeBoundary_nonempty_of_connected hconn hAt.1 hAt.2.1
        obtain ⟨hadj, u, hu, v, hv, rfl⟩ := mem_edgeBoundary_iff.mp he
        exact ⟨(u, v), mem_cutEdges_iff.mpr ⟨hadj, hside1 ▸ hu, hside2 ▸ hv⟩⟩ }
  let _ : MulAction (G ≃g G) (CutNode ℰ) := cutNodeAction hCS
  refine ⟨hPT, cutNodeAction hCS, ⟨fun g O₁ O₂ ↦ ?_⟩, fun g O ↦ ?_⟩
  · let im : Set V → Set V := fun A ↦ (g : V → V) '' A
    have hinj : Function.Injective im := Set.image_injective.mpr g.injective
    have hcmpl : ∀ A : Set V, im Aᶜ = (im A)ᶜ := fun A ↦ by
      ext v; simp only [im, Set.mem_compl_iff, Set.mem_image]
      exact ⟨fun ⟨u, hu, hgu⟩ ⟨w, hw, hgw⟩ ↦ hu (g.injective (hgw.trans hgu.symm) ▸ hw),
        fun hv ↦ ⟨g.symm v, fun hA ↦ hv ⟨g.symm v, hA, g.apply_symm_apply v⟩,
          g.apply_symm_apply v⟩⟩
    change (cutTree ℰ).Adj (g • O₁) (g • O₂) ↔ (cutTree ℰ).Adj O₁ O₂
    constructor
    · rintro ⟨_, ⟨A, hAO₁, rfl⟩, ⟨B, hBO₂, hBeq⟩, heq⟩
      have hBAc : B = Aᶜ := hinj (hBeq.trans (hcmpl A).symm)
      subst hBAc
      refine ⟨A, hAO₁, hBO₂, ?_⟩
      change im '' O₁.val \ {im A} = im '' O₂.val \ {(im A)ᶜ} at heq
      rw [← hcmpl A, ← Set.image_singleton, ← Set.image_sdiff hinj,
        ← Set.image_singleton, ← Set.image_sdiff hinj] at heq
      exact (Set.image_eq_image hinj).mp heq
    · rintro ⟨A, hAO₁, hAcO₂, heq⟩
      refine ⟨im A, ⟨A, hAO₁, rfl⟩, ⟨Aᶜ, hAcO₂, hcmpl A⟩, ?_⟩
      change im '' O₁.val \ {im A} = im '' O₂.val \ {(im A)ᶜ}
      rw [← hcmpl A, ← Set.image_singleton, ← Set.image_sdiff hinj,
        ← Set.image_singleton, ← Set.image_sdiff hinj, heq]
  · ext v
    simp only [mem_cutPart_iff, Set.mem_image]
    constructor
    · intro hv
      refine ⟨g.symm v, fun A hAO ↦ ?_, g.apply_symm_apply v⟩
      obtain ⟨w, hw, hgw⟩ := hv ((g : V → V) '' A) ⟨A, hAO, rfl⟩
      exact (show w = g.symm v by rw [← hgw, g.symm_apply_apply]) ▸ hw
    · rintro ⟨u, hu, rfl⟩ _ ⟨A, hAO, rfl⟩
      exact ⟨u, hu A hAO, rfl⟩

end StructureTree

end SimpleGraph
