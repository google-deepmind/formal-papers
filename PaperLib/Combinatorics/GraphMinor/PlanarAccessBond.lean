module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessBound

/-!
# Edge-Cut Submodularity, Bonds, and Finite-Boundary End Partitions

This module develops edge boundaries of vertex cuts, submodularity of edge cuts, tight connected
edge-cuts (bonds), Thomassen--Woess Prop 4.1 finiteness of bounded-order bonds, inner vertex
boundaries, finite-edge-boundary end partitions, and minimal end-separators.

## Main declarations

* `SimpleGraph.paEdgeBdy`, `SimpleGraph.paEdgeBdy_submodular`: edge boundaries and
  submodularity of finite-boundary edge-cuts.
* `SimpleGraph.IsBond`, `SimpleGraph.finite_bonds_containing_edge`,
  `SimpleGraph.finite_bonds_separating_vertices`, `SimpleGraph.finite_bonds_crossing`: bonds and
  Thomassen--Woess Prop 4.1 finiteness theorems.
* `SimpleGraph.innerBoundary`, `SimpleGraph.endInCut`, `SimpleGraph.endSmul`,
  `SimpleGraph.endComponent_ne_of_endInCut`,
  `SimpleGraph.exists_finite_edgeBoundary_separating_ends`,
  `SimpleGraph.IsMinEndSeparator`, `SimpleGraph.IsMinEndSeparator.isBond`: end-side predicates,
  group transport of ends, and the bond property of minimal end-separating cuts.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Edge Boundaries, Submodularity, and Bonds -/

section EdgeCuts

variable {V : Type*}

/-- Any walk from a vertex in `A` to a vertex outside `A` crosses an edge from `A` to `Aᶜ`. -/
lemma walk_exists_adj_mem_notMem {G : SimpleGraph V} {A : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ x y : V, x ∈ A ∧ y ∉ A ∧ G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ A
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hab⟩

/-- The edge boundary $\delta_G(A)$ of a vertex subset $A \subseteq V$: all edges of $G$ with one
endpoint in $A$ and the other in $A^c$. -/
def paEdgeBdy (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u v : V, e = s(u, v) ∧ u ∈ A ∧ v ∈ Aᶜ}

lemma mem_edgeBoundary_pair {G : SimpleGraph V} {A : Set V} {u v : V} :
    s(u, v) ∈ G.paEdgeBdy A ↔
      G.Adj u v ∧ ((u ∈ A ∧ v ∈ Aᶜ) ∨ (v ∈ A ∧ u ∈ Aᶜ)) := by
  constructor
  · rintro ⟨hadj, a, b, hEq, ha, hb⟩
    refine ⟨hadj, ?_⟩
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, u, v, rfl, hu, hv⟩
    · exact ⟨hadj, v, u, Sym2.eq_swap, hv, hu⟩

@[simp] lemma paEdgeBdy_compl (G : SimpleGraph V) (A : Set V) :
    G.paEdgeBdy Aᶜ = G.paEdgeBdy A := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeBoundary_pair, Set.mem_compl_iff, not_not]
  tauto

lemma paEdgeBdy_nonempty_of_conn {G : SimpleGraph V} (hconn : G.Connected)
    {A : Set V} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) : (G.paEdgeBdy A).Nonempty := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hAc
  obtain ⟨p⟩ := hconn.preconnected u v
  obtain ⟨x, y, hxA, hyA, hxy⟩ := walk_exists_adj_mem_notMem p hu hv
  exact ⟨s(x, y), mem_edgeBoundary_pair.mpr ⟨hxy, Or.inl ⟨hxA, hyA⟩⟩⟩

lemma paEdgeBdy_smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) (A : Set V) :
    G.paEdgeBdy ((g • ·) '' A) = Sym2.map (g • ·) '' G.paEdgeBdy A := by
  ext e
  constructor
  · intro h
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeBoundary_pair] at h
    refine ⟨s(g⁻¹ • u, g⁻¹ • v), ?_, ?_⟩
    · rw [mem_edgeBoundary_pair]
      refine ⟨(IsIsometricAction.adj_smul_iff g⁻¹).mpr h.1, ?_⟩
      rcases h.2 with ⟨⟨a, ha, haEq⟩, hv⟩ | ⟨⟨a, ha, haEq⟩, hu⟩
      · left
        exact ⟨by rw [← haEq, inv_smul_smul]; exact ha,
          fun hmem ↦ hv ⟨g⁻¹ • v, hmem, smul_inv_smul g v⟩⟩
      · right
        exact ⟨by rw [← haEq, inv_smul_smul]; exact ha,
          fun hmem ↦ hu ⟨g⁻¹ • u, hmem, smul_inv_smul g u⟩⟩
    · change s(g • (g⁻¹ • u), g • (g⁻¹ • v)) = s(u, v)
      rw [smul_inv_smul, smul_inv_smul]
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b =>
    rw [mem_edgeBoundary_pair] at he'
    change s(g • a, g • b) ∈ G.paEdgeBdy ((g • ·) '' A)
    rw [mem_edgeBoundary_pair]
    refine ⟨(IsIsometricAction.adj_smul_iff g).mpr he'.1, ?_⟩
    rcases he'.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · left
      exact ⟨⟨a, ha, rfl⟩, fun ⟨c, hc, hEq⟩ ↦ hb (MulAction.injective g hEq ▸ hc)⟩
    · right
      exact ⟨⟨b, hb, rfl⟩, fun ⟨c, hc, hEq⟩ ↦ ha (MulAction.injective g hEq ▸ hc)⟩

lemma paEdgeBdy_finite_smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) {A : Set V} (hfin : (G.paEdgeBdy A).Finite) :
    (G.paEdgeBdy ((g • ·) '' A)).Finite := by
  rw [paEdgeBdy_smul]; exact hfin.image _

lemma paEdgeBdy_ncard_smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) (A : Set V) :
    (G.paEdgeBdy ((g • ·) '' A)).ncard = (G.paEdgeBdy A).ncard := by
  rw [paEdgeBdy_smul]
  have hinj : Function.Injective (Sym2.map (g • · : V → V)) := by
    intro e₁ e₂ hEq
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [MulAction.injective g h1, MulAction.injective g h2]
    · rw [MulAction.injective g h1, MulAction.injective g h2, Sym2.eq_swap]
  exact Set.ncard_image_of_injective _ hinj

/-- **Edge-cut submodularity**: for cuts `A, B` with finite edge boundary, both `A ∩ B` and `A ∪ B`
have finite edge boundary and `|δ(A ∩ B)| + |δ(A ∪ B)| ≤ |δ(A)| + |δ(B)|`. -/
theorem paEdgeBdy_submodular {G : SimpleGraph V} {A B : Set V}
    (hA : (G.paEdgeBdy A).Finite) (hB : (G.paEdgeBdy B).Finite) :
    (G.paEdgeBdy (A ∩ B)).Finite ∧ (G.paEdgeBdy (A ∪ B)).Finite ∧
      (G.paEdgeBdy (A ∩ B)).ncard + (G.paEdgeBdy (A ∪ B)).ncard ≤
        (G.paEdgeBdy A).ncard + (G.paEdgeBdy B).ncard := by
  have hun : G.paEdgeBdy (A ∩ B) ∪ G.paEdgeBdy (A ∪ B) ⊆
      G.paEdgeBdy A ∪ G.paEdgeBdy B := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rcases he with h | h <;> rw [mem_edgeBoundary_pair] at h
    · rcases h.2 with ⟨⟨huA, huB⟩, hv⟩ | ⟨⟨hvA, hvB⟩, hu⟩
      · by_cases hvA : v ∈ A
        · exact Or.inr (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inl ⟨huB, fun hvB ↦ hv ⟨hvA, hvB⟩⟩⟩)
        · exact Or.inl (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inl ⟨huA, hvA⟩⟩)
      · by_cases huA : u ∈ A
        · exact Or.inr (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inr ⟨hvB, fun huB ↦ hu ⟨huA, huB⟩⟩⟩)
        · exact Or.inl (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inr ⟨hvA, huA⟩⟩)
    · rcases h.2 with ⟨huA | huB, hv⟩ | ⟨hvA | hvB, hu⟩
      · exact Or.inl (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inl ⟨huA, fun hvA ↦ hv (Or.inl hvA)⟩⟩)
      · exact Or.inr (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inl ⟨huB, fun hvB ↦ hv (Or.inr hvB)⟩⟩)
      · exact Or.inl (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inr ⟨hvA, fun huA ↦ hu (Or.inl huA)⟩⟩)
      · exact Or.inr (mem_edgeBoundary_pair.mpr ⟨h.1, Or.inr ⟨hvB, fun huB ↦ hu (Or.inr huB)⟩⟩)
  have hint : G.paEdgeBdy (A ∩ B) ∩ G.paEdgeBdy (A ∪ B) ⊆
      G.paEdgeBdy A ∩ G.paEdgeBdy B := by
    intro e ⟨h1, h2⟩
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeBoundary_pair] at h1 h2
    rcases h1.2 with ⟨⟨huA, huB⟩, _⟩ | ⟨⟨hvA, hvB⟩, _⟩
    · rcases h2.2 with ⟨_, hv⟩ | ⟨_, hu⟩
      · exact ⟨mem_edgeBoundary_pair.mpr ⟨h1.1, Or.inl ⟨huA, fun h ↦ hv (Or.inl h)⟩⟩,
          mem_edgeBoundary_pair.mpr ⟨h1.1, Or.inl ⟨huB, fun h ↦ hv (Or.inr h)⟩⟩⟩
      · exact (hu (Or.inl huA)).elim
    · rcases h2.2 with ⟨_, hv⟩ | ⟨_, hu⟩
      · exact (hv (Or.inl hvA)).elim
      · exact ⟨mem_edgeBoundary_pair.mpr ⟨h1.1, Or.inr ⟨hvA, fun h ↦ hu (Or.inl h)⟩⟩,
          mem_edgeBoundary_pair.mpr ⟨h1.1, Or.inr ⟨hvB, fun h ↦ hu (Or.inr h)⟩⟩⟩
  have hAB_fin : (G.paEdgeBdy A ∪ G.paEdgeBdy B).Finite := hA.union hB
  have hi_fin : (G.paEdgeBdy (A ∩ B)).Finite := hAB_fin.subset (Set.subset_union_left.trans hun)
  have hu_fin : (G.paEdgeBdy (A ∪ B)).Finite := hAB_fin.subset (Set.subset_union_right.trans hun)
  refine ⟨hi_fin, hu_fin, ?_⟩
  have h1 := Set.ncard_union_add_ncard_inter (G.paEdgeBdy (A ∩ B)) (G.paEdgeBdy (A ∪ B))
    hi_fin hu_fin
  have h2 := Set.ncard_union_add_ncard_inter (G.paEdgeBdy A) (G.paEdgeBdy B) hA hB
  have hle1 := Set.ncard_le_ncard hun hAB_fin
  have hle2 := Set.ncard_le_ncard hint (hA.inter_of_left _)
  omega

/-- A **bond** (tight connected edge-cut): a proper vertex subset `A` with finite edge boundary
such that both `G.induce A` and `G.induce Aᶜ` are connected. -/
def IsBond (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ (G.paEdgeBdy A).Finite ∧
    (G.induce A).Connected ∧ (G.induce Aᶜ).Connected

lemma IsBond.compl {G : SimpleGraph V} {A : Set V} (h : G.IsBond A) : G.IsBond Aᶜ := by
  refine ⟨h.2.1, ?_, ?_, h.2.2.2.2, ?_⟩
  · simpa [compl_compl] using h.1
  · simpa [paEdgeBdy_compl] using h.2.2.1
  · rw [compl_compl]; exact h.2.2.2.1

lemma IsBond.smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) {A : Set V} (h : G.IsBond A) :
    G.IsBond ((g • ·) '' A) := by
  have hconn_img : ∀ {S : Set V}, (G.induce S).Connected →
      (G.induce ((g • ·) '' S)).Connected := by
    intro S hS
    have e : G.induce S ≃g G.induce ((g • ·) '' S) :=
      { toFun := fun x ↦ ⟨g • x.val, x.val, x.property, rfl⟩
        invFun := fun y ↦ ⟨g⁻¹ • y.val, by
          obtain ⟨a, ha, hEq⟩ := y.property; rw [← hEq, inv_smul_smul]; exact ha⟩
        left_inv := fun x ↦ Subtype.ext (inv_smul_smul g x.val)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul g y.val)
        map_rel_iff' := fun {x y} ↦ IsIsometricAction.adj_smul_iff g }
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨e hS.nonempty.some⟩⟩
    obtain ⟨w⟩ := hS.preconnected (e.symm a) (e.symm b)
    exact ⟨(w.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
  refine ⟨h.1.image _, ?_, paEdgeBdy_finite_smul g h.2.2.1, hconn_img h.2.2.2.1, ?_⟩
  · rw [image_smul_compl]; exact h.2.1.image _
  · rw [image_smul_compl]; exact hconn_img h.2.2.2.2

/-- **Thomassen--Woess Prop 4.1**: in any simple graph `G` (no local finiteness required), for any
edge `u ~ v` and any `k : ℕ`, there are only finitely many bonds `A` with `u ∈ A`, `v ∈ Aᶜ`, and
`|δ(A)| ≤ k`. -/
theorem finite_bonds_containing_edge :
    ∀ (k : ℕ) (G : SimpleGraph V) (u v : V), G.Adj u v →
      {A : Set V | G.IsBond A ∧ u ∈ A ∧ v ∈ Aᶜ ∧ (G.paEdgeBdy A).ncard ≤ k}.Finite := by
  intro k
  induction k with
  | zero =>
    intro G u v huv
    have hemp : {A : Set V | G.IsBond A ∧ u ∈ A ∧ v ∈ Aᶜ ∧
        (G.paEdgeBdy A).ncard ≤ 0} = ∅ := by
      ext A
      constructor
      · rintro ⟨hA, hu, hv, hle⟩
        have hmem : s(u, v) ∈ G.paEdgeBdy A :=
          mem_edgeBoundary_pair.mpr ⟨huv, Or.inl ⟨hu, hv⟩⟩
        have hpos : 0 < (G.paEdgeBdy A).ncard := (Set.ncard_pos hA.2.2.1).mpr ⟨s(u, v), hmem⟩
        omega
      · exact False.elim
    rw [hemp]; exact Set.finite_empty
  | succ k ih =>
    intro G u v huv
    let G' := G.deleteEdges {s(u, v)}
    by_cases hreach : G'.Reachable u v
    · obtain ⟨p⟩ := hreach
      have hstep_fin : ∀ {a b : V} (q : G'.Walk a b),
          {A : Set V | G.IsBond A ∧ u ∈ A ∧ v ∈ Aᶜ ∧ a ∈ A ∧ b ∈ Aᶜ ∧
            (G.paEdgeBdy A).ncard ≤ k + 1}.Finite := by
        intro a b q
        induction q with
        | @nil w =>
          have hemp : {A : Set V | G.IsBond A ∧ u ∈ A ∧ v ∈ Aᶜ ∧ w ∈ A ∧ w ∈ Aᶜ ∧
              (G.paEdgeBdy A).ncard ≤ k + 1} = ∅ := by
            ext A
            constructor
            · rintro ⟨_, _, _, hw, hwc, _⟩; exact hwc hw
            · exact False.elim
          rw [hemp]; exact Set.finite_empty
        | @cons x y z hxy q' ihq =>
          have hsub : {A : Set V | G.IsBond A ∧ u ∈ A ∧ v ∈ Aᶜ ∧ x ∈ A ∧ z ∈ Aᶜ ∧
              (G.paEdgeBdy A).ncard ≤ k + 1} ⊆
              {A : Set V | G'.IsBond A ∧ x ∈ A ∧ y ∈ Aᶜ ∧ (G'.paEdgeBdy A).ncard ≤ k} ∪
              {A : Set V | G.IsBond A ∧ u ∈ A ∧ v ∈ Aᶜ ∧ y ∈ A ∧ z ∈ Aᶜ ∧
                (G.paEdgeBdy A).ncard ≤ k + 1} := by
            rintro A ⟨hA, huA, hvAc, hxA, hzAc, hcard⟩
            by_cases hyA : y ∈ A
            · exact Or.inr ⟨hA, huA, hvAc, hyA, hzAc, hcard⟩
            · left
              have hG'_ind : ∀ {S : Set V}, (∀ a ∈ S, ∀ b ∈ S, s(a, b) ≠ s(u, v)) →
                  (G.induce S).Connected → (G'.induce S).Connected := by
                intro S hav hS
                rw [connected_iff]
                refine ⟨fun a b ↦ ?_, hS.nonempty⟩
                obtain ⟨w⟩ := hS.preconnected a b
                have hlift : ∀ {p q : S}, (G.induce S).Walk p q → (G'.induce S).Walk p q := by
                  intro p q w'
                  induction w' with
                  | nil => exact Walk.nil
                  | @cons p1 p2 p3 hp rest ihr =>
                    exact Walk.cons (G.deleteEdges_adj.mpr
                      ⟨hp, fun hmem ↦ hav p1.val p1.property p2.val p2.property
                          (Set.mem_singleton_iff.mp hmem)⟩) ihr
                exact ⟨hlift w⟩
              have hA_conn' : (G'.induce A).Connected := hG'_ind (fun a ha b hb hEq ↦ by
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hvAc hb
                · exact hvAc ha) hA.2.2.2.1
              have hAc_conn' : (G'.induce Aᶜ).Connected := hG'_ind (fun a ha b hb hEq ↦ by
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ha huA
                · exact hb huA) hA.2.2.2.2
              have hbd_eq : G'.paEdgeBdy A = G.paEdgeBdy A \ {s(u, v)} := by
                ext e
                induction e using Sym2.ind with | _ a b =>
                simp only [mem_edgeBoundary_pair, Set.mem_sdiff, Set.mem_singleton_iff,
                  deleteEdges_adj, G']
                tauto
              have hmem_uv : s(u, v) ∈ G.paEdgeBdy A :=
                mem_edgeBoundary_pair.mpr ⟨huv, Or.inl ⟨huA, hvAc⟩⟩
              have hbd_fin' : (G'.paEdgeBdy A).Finite :=
                hbd_eq ▸ hA.2.2.1.subset Set.sdiff_subset
              have hcard' : (G'.paEdgeBdy A).ncard ≤ k := by
                rw [hbd_eq, Set.ncard_sdiff_singleton_of_mem hmem_uv]; omega
              exact ⟨⟨hA.1, hA.2.1, hbd_fin', hA_conn', hAc_conn'⟩, hxA, hyA, hcard'⟩
          exact ((ih G' x y hxy).union ihq).subset hsub
      exact (hstep_fin p).subset (fun A ⟨hA, hu, hv, hc⟩ ↦ ⟨hA, hu, hv, hu, hv, hc⟩)
    · refine Set.Subsingleton.finite fun A₁ h₁ A₂ h₂ ↦ ?_
      have hEq_reach : ∀ {A : Set V}, G.IsBond A → u ∈ A → v ∈ Aᶜ →
          A = {w : V | G'.Reachable u w} := by
        intro A hA huA hvAc
        ext w
        constructor
        · intro hwA
          obtain ⟨q⟩ := hA.2.2.2.1.preconnected ⟨u, huA⟩ ⟨w, hwA⟩
          have hlift : ∀ {p q' : ↑A}, (G.induce A).Walk p q' → G'.Walk p.val q'.val := by
            intro p q' w'
            induction w' with
            | nil => exact Walk.nil
            | @cons p1 p2 p3 hp rest ihr =>
              refine Walk.cons (G.deleteEdges_adj.mpr ⟨hp, fun hmem ↦ ?_⟩) ihr
              rw [Set.mem_singleton_iff] at hmem
              rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hvAc (h2 ▸ p2.property)
              · exact hvAc (h1 ▸ p1.property)
          exact ⟨hlift q⟩
        · intro hruw
          by_contra hwAc
          obtain ⟨q⟩ := hA.2.2.2.2.preconnected ⟨v, hvAc⟩ ⟨w, hwAc⟩
          have hlift : ∀ {p q' : ↑(Aᶜ)}, (G.induce Aᶜ).Walk p q' → G'.Walk p.val q'.val := by
            intro p q' w'
            induction w' with
            | nil => exact Walk.nil
            | @cons p1 p2 p3 hp rest ihr =>
              refine Walk.cons (G.deleteEdges_adj.mpr ⟨hp, fun hmem ↦ ?_⟩) ihr
              rw [Set.mem_singleton_iff] at hmem
              rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact p1.property (by rw [show p1.val = u from h1]; exact huA)
              · exact p2.property (by rw [show p2.val = u from h2]; exact huA)
          exact hreach (hruw.trans ⟨(hlift q).reverse⟩)
      exact (hEq_reach h₁.1 h₁.2.1 h₁.2.2.1).trans (hEq_reach h₂.1 h₂.2.1 h₂.2.2.1).symm

/-- In a connected graph, only finitely many bonds of size at most `k` separate two given vertices
`x` and `y`. -/
theorem finite_bonds_separating_vertices {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) (k : ℕ) :
    {A : Set V | G.IsBond A ∧ x ∈ A ∧ y ∈ Aᶜ ∧ (G.paEdgeBdy A).ncard ≤ k}.Finite := by
  obtain ⟨p⟩ := hconn.preconnected x y
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      {A : Set V | G.IsBond A ∧ a ∈ A ∧ b ∈ Aᶜ ∧ (G.paEdgeBdy A).ncard ≤ k}.Finite := by
    intro a b q
    induction q with
    | @nil w =>
      have hemp : {A : Set V | G.IsBond A ∧ w ∈ A ∧ w ∈ Aᶜ ∧
          (G.paEdgeBdy A).ncard ≤ k} = ∅ := by
        ext A
        constructor
        · rintro ⟨_, hw, hwc, _⟩; exact hwc hw
        · exact False.elim
      rw [hemp]; exact Set.finite_empty
    | @cons a b c hab q' ih =>
      refine ((finite_bonds_containing_edge k G a b hab).union ih).subset ?_
      rintro A ⟨hA, ha, hc, hcard⟩
      by_cases hb : b ∈ A
      · exact Or.inr ⟨hA, hb, hc, hcard⟩
      · exact Or.inl ⟨hA, ha, hb, hcard⟩
  exact hwalk p

/-- In a connected graph, only finitely many bonds of size at most `k` cross a given bond `A`. -/
theorem finite_bonds_crossing {G : SimpleGraph V} (hconn : G.Connected)
    {A : Set V} (hA : G.IsBond A) (k : ℕ) :
    {B : Set V | G.IsBond B ∧ (G.paEdgeBdy B).ncard ≤ k ∧ PaCutCross A B}.Finite := by
  classical
  let F : Set V := {u : V | ∃ v : V, s(u, v) ∈ G.paEdgeBdy A}
  have hF_fin : F.Finite := by
    have hsub : F ⊆ ⋃ e ∈ G.paEdgeBdy A, (e : Set V) := by
      rintro u ⟨v, hv⟩
      exact Set.mem_biUnion hv (Sym2.mem_mk_left u v)
    refine (hA.2.2.1.biUnion fun e _ ↦ ?_).subset hsub
    induction e using Sym2.ind with | _ a b =>
    have hEq : (s(a, b) : Set V) = {a, b} := by ext z; simp
    rw [hEq]; exact (Set.finite_singleton b).insert a
  have hpair_fin : (F ×ˢ F).Finite := hF_fin.prod hF_fin
  refine (hpair_fin.biUnion fun p _ ↦
    finite_bonds_separating_vertices hconn p.1 p.2 k).subset ?_
  rintro B ⟨hB, hcard, hcross⟩
  obtain ⟨u₁, hu₁A, hu₁B⟩ := hcross.1
  obtain ⟨u₂, hu₂Ac, hu₂B⟩ := hcross.2.2.1
  obtain ⟨pB⟩ := hB.2.2.2.1.preconnected ⟨u₁, hu₁B⟩ ⟨u₂, hu₂B⟩
  obtain ⟨x, y, hxA, hyA, hxy⟩ := walk_exists_adj_mem_notMem pB (A := {z : ↑B | z.val ∈ A})
    hu₁A hu₂Ac
  have hxF : x.val ∈ F := ⟨y.val, mem_edgeBoundary_pair.mpr ⟨hxy, Or.inl ⟨hxA, hyA⟩⟩⟩
  obtain ⟨v₁, hv₁A, hv₁Bc⟩ := hcross.2.1
  obtain ⟨v₂, hv₂Ac, hv₂Bc⟩ := hcross.2.2.2
  obtain ⟨pBc⟩ := hB.2.2.2.2.preconnected ⟨v₁, hv₁Bc⟩ ⟨v₂, hv₂Bc⟩
  obtain ⟨z, w, hzA, hwA, hzw⟩ := walk_exists_adj_mem_notMem pBc (A := {t : ↑(Bᶜ) | t.val ∈ A})
    hv₁A hv₂Ac
  have hzF : z.val ∈ F := ⟨w.val, mem_edgeBoundary_pair.mpr ⟨hzw, Or.inl ⟨hzA, hwA⟩⟩⟩
  exact Set.mem_biUnion (⟨hxF, hzF⟩ : (x.val, z.val) ∈ F ×ˢ F) ⟨hB, x.property, z.property, hcard⟩

end EdgeCuts

/-! ### 2. Inner Vertex Boundary and Finite-Boundary End Partition -/

section EndPartition

variable {V : Type*}

/-- The inner vertex boundary of `A`: vertices in `A` having at least one neighbor in `Aᶜ`. -/
def innerBoundary (G : SimpleGraph V) (A : Set V) : Set V :=
  {u ∈ A | ∃ v ∈ Aᶜ, G.Adj u v}

lemma innerBoundary_finite_and_ncard_le {G : SimpleGraph V} {A : Set V}
    (hfin : (G.paEdgeBdy A).Finite) :
    (G.innerBoundary A).Finite ∧ (G.innerBoundary A).ncard ≤ (G.paEdgeBdy A).ncard := by
  classical
  let f : G.innerBoundary A → Sym2 V := fun u ↦ s(u.val, u.property.2.choose)
  have hf_mem : ∀ u : G.innerBoundary A, f u ∈ G.paEdgeBdy A := fun u ↦
    mem_edgeBoundary_pair.mpr ⟨u.property.2.choose_spec.2, Or.inl ⟨u.property.1,
        u.property.2.choose_spec.1⟩⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact (u₂.property.2.choose_spec.1 (h1 ▸ u₁.property.1)).elim
  let _ : Finite (G.paEdgeBdy A) := hfin.to_subtype
  have hfin_sub : Finite (G.innerBoundary A) :=
    Finite.of_injective (fun u ↦ (⟨f u, hf_mem u⟩ : G.paEdgeBdy A))
      (fun _ _ h ↦ hf_inj (congrArg Subtype.val h))
  have hfin_K : (G.innerBoundary A).Finite := Set.finite_coe_iff.mp hfin_sub
  have hcard : (G.innerBoundary A).ncard ≤ (G.paEdgeBdy A).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin_K, Set.ncard_eq_toFinset_card _ hfin]
    let g : V → Sym2 V := fun u ↦ if hu : u ∈ G.innerBoundary A then f ⟨u, hu⟩ else s(u, u)
    refine Finset.card_le_card_of_injOn g (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ hEq ↦ ?_)
    · have hu' : u ∈ G.innerBoundary A := hfin_K.mem_toFinset.mp hu
      simp only [g, hu', ↓reduceDIte]; exact hfin.mem_toFinset.mpr (hf_mem ⟨u, hu'⟩)
    · have h1 : u₁ ∈ G.innerBoundary A := hfin_K.mem_toFinset.mp hu₁
      have h2 : u₂ ∈ G.innerBoundary A := hfin_K.mem_toFinset.mp hu₂
      simp only [g, h1, h2, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hf_inj hEq)
  exact ⟨hfin_K, hcard⟩

lemma walk_avoid_innerBoundary_mem_iff {G : SimpleGraph V} {A : Set V}
    {a b : ↑((G.innerBoundary A)ᶜ)} (p : (G.induce (G.innerBoundary A)ᶜ).Walk a b) :
    a.val ∈ A ↔ b.val ∈ A := by
  induction p with
  | nil => exact Iff.rfl
  | @cons x y z hxy q ih =>
    have hstep : x.val ∈ A ↔ y.val ∈ A := by
      constructor
      · intro hxA
        by_contra hyAc
        exact x.property ⟨hxA, y.val, hyAc, hxy⟩
      · intro hyA
        by_contra hxAc
        exact y.property ⟨hyA, x.val, hxAc, hxy.symm⟩
    exact hstep.trans ih

/-- Every ray eventually stays entirely in `A` or entirely in `Aᶜ` whenever `G.paEdgeBdy A` is
finite. -/
lemma ray_eventually_mem_or_compl {G : SimpleGraph V} {A : Set V}
    (hfin : (G.paEdgeBdy A).Finite) (r : G.Ray) :
    (∃ N : ℕ, ∀ n ≥ N, r.val n ∈ A) ∨ (∃ N : ℕ, ∀ n ≥ N, r.val n ∈ Aᶜ) := by
  have hK := (innerBoundary_finite_and_ncard_le hfin).1
  obtain ⟨N, hN⟩ := r.eventually_notMem_of_finite hK
  by_cases hNA : r.val N ∈ A
  · left
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simpa using hNA
    | succ d ih =>
      have hcur := ih (Nat.le_add_right N d)
      by_contra hnext
      have hnext' : r.val (N + d + 1) ∉ A := by rw [Nat.add_assoc]; exact hnext
      exact hN (N + d) (Nat.le_add_right N d) ⟨hcur, r.val (N + d + 1), hnext', r.adj (N + d)⟩
  · right
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simpa using hNA
    | succ d ih =>
      have hcur : r.val (N + d) ∉ A := ih (Nat.le_add_right N d)
      by_contra hnext
      have hnextA : r.val (N + d + 1) ∈ A := by
        rw [Nat.add_assoc]; exact Classical.not_not.mp hnext
      exact hN (N + d + 1) (by omega) ⟨hnextA, r.val (N + d), hcur, (r.adj (N + d)).symm⟩

/-- An end `ω` lies on the `A`-side of a finite-edge-boundary cut `A` iff every (equivalently, some)
ray representing `ω` eventually stays in `A`. -/
def endInCut (G : SimpleGraph V) (A : Set V) (hfin : (G.paEdgeBdy A).Finite)
    (ω : G.GraphEnd) : Prop :=
  Quotient.liftOn ω (fun r : G.Ray ↦ ∃ N : ℕ, ∀ n ≥ N, r.val n ∈ A) (fun r₁ r₂ heq ↦ by
    have hK := (innerBoundary_finite_and_ncard_le hfin).1
    have hcomp := heq hK
    obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK
    obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK
    have hbridge : ∀ n₁ ≥ N₁, ∀ n₂ ≥ N₂, r₁.val n₁ ∈ A ↔ r₂.val n₂ ∈ A := by
      intro n₁ hn₁ n₂ hn₂
      obtain ⟨h1, hc1⟩ := hN₁ n₁ hn₁
      obtain ⟨h2, hc2⟩ := hN₂ n₂ hn₂
      obtain ⟨p⟩ := ConnectedComponent.exact (hc1.trans (hcomp.trans hc2.symm))
      exact walk_avoid_innerBoundary_mem_iff p
    apply propext
    constructor
    · rintro ⟨M₁, hM₁⟩
      refine ⟨N₂, fun n₂ hn₂ ↦ ?_⟩
      exact (hbridge (max N₁ M₁) (le_max_left _ _) n₂ hn₂).mp (hM₁ _ (le_max_right _ _))
    · rintro ⟨M₂, hM₂⟩
      refine ⟨N₁, fun n₁ hn₁ ↦ ?_⟩
      exact (hbridge n₁ hn₁ (max N₂ M₂) (le_max_left _ _)).mpr (hM₂ _ (le_max_right _ _)))

lemma endInCut_toEnd {G : SimpleGraph V} {A : Set V} (hfin : (G.paEdgeBdy A).Finite)
    (r : G.Ray) : endInCut G A hfin r.toEnd ↔ ∃ N : ℕ, ∀ n ≥ N, r.val n ∈ A := Iff.rfl

lemma endInCut_compl {G : SimpleGraph V} {A : Set V} (hfin : (G.paEdgeBdy A).Finite)
    (ω : G.GraphEnd) :
    endInCut G Aᶜ (by rw [paEdgeBdy_compl]; exact hfin) ω ↔ ¬ endInCut G A hfin ω := by
  induction ω using GraphEnd.ind with | h r =>
  simp only [endInCut_toEnd]
  constructor
  · rintro ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    exact hN₁ (max N₁ N₂) (le_max_left _ _) (hN₂ (max N₁ N₂) (le_max_right _ _))
  · intro hnot
    exact (ray_eventually_mem_or_compl hfin r).resolve_left hnot

lemma endInCut_inter {G : SimpleGraph V} {A B : Set V}
    (hA : (G.paEdgeBdy A).Finite) (hB : (G.paEdgeBdy B).Finite)
    (hAB : (G.paEdgeBdy (A ∩ B)).Finite) (ω : G.GraphEnd) :
    endInCut G (A ∩ B) hAB ω ↔ endInCut G A hA ω ∧ endInCut G B hB ω := by
  induction ω using GraphEnd.ind with | h r =>
  simp only [endInCut_toEnd, Set.mem_inter_iff]
  constructor
  · rintro ⟨N, hN⟩; exact ⟨⟨N, fun n hn ↦ (hN n hn).1⟩, ⟨N, fun n hn ↦ (hN n hn).2⟩⟩
  · rintro ⟨⟨N₁, h1⟩, ⟨N₂, h2⟩⟩
    exact ⟨max N₁ N₂, fun n hn ↦ ⟨h1 n ((le_max_left _ _).trans hn),
      h2 n ((le_max_right _ _).trans hn)⟩⟩

lemma endInCut_union {G : SimpleGraph V} {A B : Set V}
    (hA : (G.paEdgeBdy A).Finite) (hB : (G.paEdgeBdy B).Finite)
    (hAB : (G.paEdgeBdy (A ∪ B)).Finite) (ω : G.GraphEnd) :
    endInCut G (A ∪ B) hAB ω ↔ endInCut G A hA ω ∨ endInCut G B hB ω := by
  have hcompl_eq : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := Set.compl_union A B
  have hAc : (G.paEdgeBdy Aᶜ).Finite := by rw [paEdgeBdy_compl]; exact hA
  have hBc : (G.paEdgeBdy Bᶜ).Finite := by rw [paEdgeBdy_compl]; exact hB
  have hABc : (G.paEdgeBdy (Aᶜ ∩ Bᶜ)).Finite := by
    rw [← hcompl_eq, paEdgeBdy_compl]; exact hAB
  have h1 := endInCut_compl hAB ω
  have h2 := endInCut_inter hAc hBc hABc ω
  have h3 := endInCut_compl hA ω
  have h4 := endInCut_compl hB ω
  have h5 : endInCut G (A ∪ B)ᶜ (by rw [paEdgeBdy_compl]; exact hAB) ω ↔
      endInCut G (Aᶜ ∩ Bᶜ) hABc ω := by
    induction ω using GraphEnd.ind with | h r => simp only [endInCut_toEnd, hcompl_eq]
  tauto

/-- Transport of a graph end along an isometric group element `g : Γ`. -/
def endSmul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) : G.GraphEnd → G.GraphEnd :=
  Quotient.map (fun r ↦ (G.mulActionIso g).mapRay r) (fun r₁ r₂ heq ↦ by
    intro K hK
    let K' := (g⁻¹ • ·) '' K
    have hK' : K'.Finite := hK.image _
    have hcomp := heq hK'
    obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK'
    obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK'
    obtain ⟨M₁, hM₁⟩ := ((G.mulActionIso g).mapRay r₁).eventually_mem_endComponent hK
    obtain ⟨M₂, hM₂⟩ := ((G.mulActionIso g).mapRay r₂).eventually_mem_endComponent hK
    let m := max (max N₁ N₂) (max M₁ M₂)
    obtain ⟨h1', hc1'⟩ := hN₁ m ((le_max_left _ _).trans (le_max_left _ _))
    obtain ⟨h2', hc2'⟩ := hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨h1, hc1⟩ := hM₁ m ((le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨h2, hc2⟩ := hM₂ m ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨p⟩ := ConnectedComponent.exact (hc1'.trans (hcomp.trans hc2'.symm))
    have hmap : ∀ {a b : ↑(K'ᶜ)}, (G.induce K'ᶜ).Walk a b →
        (G.induce Kᶜ).Walk ⟨g • a.val, fun hmem ↦ a.property ⟨g • a.val, hmem, inv_smul_smul g
            a.val⟩⟩
          ⟨g • b.val, fun hmem ↦ b.property ⟨g • b.val, hmem, inv_smul_smul g b.val⟩⟩ := by
      intro a b w
      induction w with
      | nil => exact Walk.nil
      | @cons x y z hxy q ih =>
          have hxy' : G.Adj x.val y.val := hxy
          have hadj : (G.induce Kᶜ).Adj
              ⟨g • x.val, fun hmem ↦ x.property ⟨g • x.val, hmem, inv_smul_smul g x.val⟩⟩
              ⟨g • y.val, fun hmem ↦ y.property ⟨g • y.val, hmem, inv_smul_smul g y.val⟩⟩ :=
            (IsIsometricAction.adj_smul_iff g).mpr hxy'
          exact Walk.cons hadj ih
    have hreach : (G.induce Kᶜ).Reachable ⟨((G.mulActionIso g).mapRay r₁).val m, h1⟩
        ⟨((G.mulActionIso g).mapRay r₂).val m, h2⟩ := ⟨hmap p⟩
    exact hc1.symm.trans ((ConnectedComponent.sound hreach).trans hc2))

lemma endInCut_smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) {A : Set V} (hfin : (G.paEdgeBdy A).Finite)
    (ω : G.GraphEnd) :
    endInCut G ((g • ·) '' A) (paEdgeBdy_finite_smul g hfin) (endSmul g ω) ↔
      endInCut G A hfin ω := by
  induction ω using GraphEnd.ind with | h r =>
  change (∃ N, ∀ n ≥ N, g • r.val n ∈ (g • ·) '' A) ↔ ∃ N, ∀ n ≥ N, r.val n ∈ A
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨a, ha, hEq⟩ := hN n hn
    exact MulAction.injective g hEq ▸ ha
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ ⟨r.val n, hN n hn, rfl⟩⟩

lemma endSmul_inv_smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) (ω : G.GraphEnd) :
    endSmul g⁻¹ (endSmul g ω) = ω := by
  induction ω using GraphEnd.ind with | h r =>
  apply Quotient.sound
  dsimp only
  have heq : (G.mulActionIso g⁻¹).mapRay ((G.mulActionIso g).mapRay r) = r := by
    apply Subtype.ext; ext n; exact inv_smul_smul g (r.val n)
  rw [heq]

lemma endSmul_smul_inv {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) (ω : G.GraphEnd) :
    endSmul g (endSmul g⁻¹ ω) = ω := by
  induction ω using GraphEnd.ind with | h r =>
  apply Quotient.sound
  dsimp only
  have heq : (G.mulActionIso g).mapRay ((G.mulActionIso g⁻¹).mapRay r) = r := by
    apply Subtype.ext; ext n; exact smul_inv_smul g (r.val n)
  rw [heq]

/-- If a finite-edge-boundary cut `A` separates two ends `ω₁` and `ω₂`, then `innerBoundary G A`
is a finite vertex separator of `ω₁` and `ω₂` of cardinality at most `|δ(A)|`. -/
theorem endComponent_ne_of_endInCut {G : SimpleGraph V} {A : Set V}
    (hfin : (G.paEdgeBdy A).Finite) {ω₁ ω₂ : G.GraphEnd}
    (h1 : endInCut G A hfin ω₁) (h2 : ¬ endInCut G A hfin ω₂) :
    ω₁.endComponent (innerBoundary_finite_and_ncard_le hfin).1 ≠
      ω₂.endComponent (innerBoundary_finite_and_ncard_le hfin).1 := by
  induction ω₁ using GraphEnd.ind with | h r₁ =>
  induction ω₂ using GraphEnd.ind with | h r₂ =>
  have hK := (innerBoundary_finite_and_ncard_le hfin).1
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := (endInCut_compl hfin r₂.toEnd).mpr h2
  obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hK
  obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hK
  intro heq
  let m := max (max N₁ N₂) (max M₁ M₂)
  obtain ⟨_, hc1⟩ := hM₁ m ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨_, hc2⟩ := hM₂ m ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨p⟩ := ConnectedComponent.exact (hc1.trans (heq.trans hc2.symm))
  have hiff := walk_avoid_innerBoundary_mem_iff p
  exact hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
    (hiff.mp (hN₁ m ((le_max_left _ _).trans (le_max_left _ _))))

/-- In a locally finite graph, any two distinct ends are separated by some cut with finite edge
boundary. -/
theorem exists_finite_edgeBoundary_separating_ends {G : SimpleGraph V} [G.LocallyFinite]
    {ω₁ ω₂ : G.GraphEnd} (hne : ω₁ ≠ ω₂) :
    ∃ (A : Set V) (hfin : (G.paEdgeBdy A).Finite),
      endInCut G A hfin ω₁ ∧ ¬ endInCut G A hfin ω₂ := by
  classical
  have hne' := mt GraphEnd.eq_iff_endComponent_eq.mpr hne
  push Not at hne'
  obtain ⟨K, hK, hsep⟩ := hne'
  let A : Set V := {v : V | v ∈ ω₁.endComponent hK}
  have hfin : (G.paEdgeBdy A).Finite := by
    have hsub : G.paEdgeBdy A ⊆
        ⋃ u ∈ K, (fun w ↦ s(u, w)) '' (G.neighborFinset u : Set V) := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeBoundary_pair] at he
      rcases he.2 with ⟨haA, hbAc⟩ | ⟨hbA, haAc⟩
      · have hbK : b ∈ K := by
          by_contra hbK
          apply hbAc
          refine ⟨hbK, ?_⟩
          exact (G.componentComplMk_eq_of_adj hbK haA.1 he.1.symm).trans haA.2
        exact Set.mem_biUnion hbK ⟨a, (mem_neighborFinset G b a).mpr he.1.symm, Sym2.eq_swap⟩
      · have haK : a ∈ K := by
          by_contra haK
          apply haAc
          refine ⟨haK, ?_⟩
          exact (G.componentComplMk_eq_of_adj haK hbA.1 he.1).trans hbA.2
        exact Set.mem_biUnion haK ⟨b, (mem_neighborFinset G a b).mpr he.1, rfl⟩
    exact (hK.biUnion fun u _ ↦ (G.neighborFinset u).finite_toSet.image _).subset hsub
  refine ⟨A, hfin, ?_, ?_⟩
  · induction ω₁ using GraphEnd.ind with | h r₁ =>
    exact r₁.eventually_mem_endComponent hK
  · induction ω₂ using GraphEnd.ind with | h r₂ =>
    rintro ⟨N₁, hN₁⟩
    obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK
    let m := max N₁ N₂
    obtain ⟨_, hc1⟩ := hN₁ m (le_max_left _ _)
    obtain ⟨_, hc2⟩ := hN₂ m (le_max_right _ _)
    exact hsep (hc1.symm.trans hc2)

/-- A cut `A` is a **minimal end-separator** if it separates some pair of ends `(ω₁, ω₂)` and has
minimum edge-boundary size among all finite-edge-boundary cuts separating `(ω₁, ω₂)`. -/
def IsMinEndSeparator (G : SimpleGraph V) (A : Set V) : Prop :=
  ∃ (hfin : (G.paEdgeBdy A).Finite) (ω₁ ω₂ : G.GraphEnd),
    endInCut G A hfin ω₁ ∧ ¬ endInCut G A hfin ω₂ ∧
    ∀ (D : Set V) (hD : (G.paEdgeBdy D).Finite),
      endInCut G D hD ω₁ → ¬ endInCut G D hD ω₂ →
      (G.paEdgeBdy A).ncard ≤ (G.paEdgeBdy D).ncard

lemma IsMinEndSeparator.compl {G : SimpleGraph V} {A : Set V} (h : G.IsMinEndSeparator A) :
    G.IsMinEndSeparator Aᶜ := by
  obtain ⟨hfin, ω₁, ω₂, h1, h2, hmin⟩ := h
  have hfinc : (G.paEdgeBdy Aᶜ).Finite := by rw [paEdgeBdy_compl]; exact hfin
  refine ⟨hfinc, ω₂, ω₁, (endInCut_compl hfin ω₂).mpr h2,
    fun hc ↦ ((endInCut_compl hfin ω₁).mp hc) h1, fun D hD hD2 hD1 ↦ ?_⟩
  have hDc : (G.paEdgeBdy Dᶜ).Finite := by rw [paEdgeBdy_compl]; exact hD
  have hle := hmin Dᶜ hDc ((endInCut_compl hD ω₁).mpr hD1)
    (fun hc ↦ ((endInCut_compl hD ω₂).mp hc) hD2)
  simpa [paEdgeBdy_compl] using hle

lemma IsMinEndSeparator.smul {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) {A : Set V} (h : G.IsMinEndSeparator A) :
    G.IsMinEndSeparator ((g • ·) '' A) := by
  obtain ⟨hfin, ω₁, ω₂, h1, h2, hmin⟩ := h
  refine ⟨paEdgeBdy_finite_smul g hfin, endSmul g ω₁, endSmul g ω₂,
    (endInCut_smul g hfin ω₁).mpr h1, fun hc ↦ h2 ((endInCut_smul g hfin ω₂).mp hc),
    fun D hD hD1 hD2 ↦ ?_⟩
  let D' := (g⁻¹ • ·) '' D
  have hD' : (G.paEdgeBdy D').Finite := paEdgeBdy_finite_smul g⁻¹ hD
  have hD'1 : endInCut G D' hD' ω₁ := by
    have := (endInCut_smul g⁻¹ hD (endSmul g ω₁)).mpr hD1
    rwa [endSmul_inv_smul] at this
  have hD'2 : ¬ endInCut G D' hD' ω₂ := by
    intro hc
    have := (endInCut_smul g⁻¹ hD (endSmul g ω₂)).mp (by rwa [endSmul_inv_smul])
    exact hD2 this
  rw [paEdgeBdy_ncard_smul, ← paEdgeBdy_ncard_smul g⁻¹ D]
  exact hmin D' hD' hD'1 hD'2

/-- In a connected graph, every minimal end-separator is automatically a bond (`G.IsBond A`). -/
theorem IsMinEndSeparator.isBond {G : SimpleGraph V} (hconn : G.Connected) {A : Set V}
    (h : G.IsMinEndSeparator A) : G.IsBond A := by
  have hside : ∀ {B : Set V}, G.IsMinEndSeparator B → B.Nonempty ∧ (G.induce B).Connected := by
    intro B ⟨hfin, ω₁, ω₂, h1, h2, hmin⟩
    induction ω₁ using GraphEnd.ind with | h r₁ =>
    obtain ⟨N, hN⟩ := h1
    have hBne : B.Nonempty := ⟨r₁.val N, hN N le_rfl⟩
    let C : Set V :=
      {x : V | ∃ hx : x ∈ B, (G.induce B).Reachable ⟨r₁.val N, hN N le_rfl⟩ ⟨x, hx⟩}
    have hCB : C ⊆ B := fun _ ⟨hx, _⟩ ↦ hx
    have hbd_sub : G.paEdgeBdy C ⊆ G.paEdgeBdy B := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeBoundary_pair] at he ⊢
      refine ⟨he.1, ?_⟩
      rcases he.2 with ⟨⟨huB, hru⟩, hvC⟩ | ⟨⟨hvB, hrv⟩, huC⟩
      · left
        refine ⟨huB, fun hvB ↦ hvC ⟨hvB, hru.trans
          (Adj.reachable (show (G.induce B).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from he.1))⟩⟩
      · right
        refine ⟨hvB, fun huB ↦ huC ⟨huB, hrv.trans
          (Adj.reachable (show (G.induce B).Adj ⟨v, hvB⟩ ⟨u, huB⟩ from he.1.symm))⟩⟩
    have hCfin : (G.paEdgeBdy C).Finite := hfin.subset hbd_sub
    have hC1 : endInCut G C hCfin r₁.toEnd := by
      refine ⟨N, fun n hn ↦ ⟨hN n hn, ?_⟩⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction d with
      | zero => exact Reachable.refl _
      | succ d ih =>
        exact (ih (Nat.le_add_right N d)).trans
          (Adj.reachable (show (G.induce B).Adj ⟨r₁.val (N + d), hN _ (by omega)⟩
            ⟨r₁.val (N + d + 1), hN _ (by omega)⟩ from r₁.adj (N + d)))
    have hC2 : ¬ endInCut G C hCfin ω₂ := by
      induction ω₂ using GraphEnd.ind with | h r₂ =>
      rintro ⟨M, hM⟩
      exact h2 ⟨M, fun n hn ↦ hCB (hM n hn)⟩
    have hle := hmin C hCfin hC1 hC2
    have hbd_eq : G.paEdgeBdy C = G.paEdgeBdy B :=
      Set.eq_of_subset_of_ncard_le hbd_sub hle hfin
    have hCB_eq : C = B := by
      apply Set.Subset.antisymm hCB
      intro x hxB
      by_contra hxC
      have hne1 : (B \ C).Nonempty := ⟨x, hxB, hxC⟩
      have hne2 : (B \ C)ᶜ.Nonempty := ⟨r₁.val N, fun hm ↦ hm.2 ⟨hN N le_rfl, Reachable.refl _⟩⟩
      obtain ⟨e, he⟩ := paEdgeBdy_nonempty_of_conn hconn hne1 hne2
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeBoundary_pair] at he
      have hcontra : ∀ {a b : V}, G.Adj a b → a ∈ B \ C → b ∉ B \ C → False := by
        intro a b hab ⟨haB, haC⟩ hbnot
        by_cases hbB : b ∈ B
        · have hbC : b ∈ C := by by_contra hbc; exact hbnot ⟨hbB, hbc⟩
          obtain ⟨_, hrb⟩ := hbC
          exact haC ⟨haB, hrb.trans
            (Adj.reachable (show (G.induce B).Adj ⟨b, hbB⟩ ⟨a, haB⟩ from hab.symm))⟩
        · have hmemB : s(a, b) ∈ G.paEdgeBdy B :=
            mem_edgeBoundary_pair.mpr ⟨hab, Or.inl ⟨haB, hbB⟩⟩
          rw [← hbd_eq, mem_edgeBoundary_pair] at hmemB
          rcases hmemB.2 with ⟨haC', _⟩ | ⟨hbC', _⟩
          · exact haC haC'
          · exact hbB (hCB hbC')
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hcontra he.1 hu hv
      · exact hcontra he.1.symm hv hu
    refine ⟨hBne, ?_⟩
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨r₁.val N, hN N le_rfl⟩⟩⟩
    have ha : a.val ∈ C := by rw [hCB_eq]; exact a.property
    have hb : b.val ∈ C := by rw [hCB_eq]; exact b.property
    obtain ⟨_, hra⟩ := ha
    obtain ⟨_, hrb⟩ := hb
    exact hra.symm.trans hrb
  have h1 := hside h
  have h2 := hside h.compl
  obtain ⟨hfin, _, _, _, _, _⟩ := h
  exact ⟨h1.1, h2.1, hfin, h1.2, h2.2⟩

end EndPartition

end SimpleGraph
