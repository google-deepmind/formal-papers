/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.ContractibleEdge
public import PaperLib.Combinatorics.StructuralDecomposition.GraftMatroid

/-!
# Graft Minor Reduction and Case A of Gerards's Excluded-Minor Proof

This module proves the inductive graft-minor theorem and applies it to settle Case A of Gerards's
proof of Tutte's excluded-minor characterization of graphic matroids:

1. **Inductive graft-minor theorem** (`Matroid.exists_fano_or_bondK33_of_graftMatroid`): for every
   finite `3`-connected simple multigraph `G` and even-cardinality vertex set `S ⊆ V(G)` with
   `4 ≤ S.ncard`, the binary graft matroid `graftMatroid G S` contains a minor isomorphic to
   `fanoMatroid` ($F_7$) or the bond matroid $M^*(K_{3,3})$. The proof reduces to a minimally
   `3`-connected simple graph, identifies the `|V(G)| = 4` base case with $F_7$, contracts
   contractible edges outside `S` (or inside `S` when `|S| ≥ 6`), and when `|S| = 4` and every
   contractible edge lies inside `S`, uses Halin's forest theorem (`ContractibleEdge.lean`) and
   degree double-counting to force `|V(G)| = 5` and `G ≅ W_4`, yielding $M^*(K_{3,3})$.
2. **Case A of Gerards's proof**
   (`Matroid.exists_fano_or_bondK33_of_delete_threeConnected_graphic`):
   every finite `3`-connected non-graphic binary matroid `M` admitting an element `e₀ ∈ M.E` whose
   deletion `M ＼ {e₀}` is `3`-connected and graphic contains a minor isomorphic to $F_7$ or
   $M^*(K_{3,3})$.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph

namespace Matroid

universe u v

/-! ### 1. Simplification, Leaf Characterizations, and Halin Double-Counting -/

section GraftInduction

private lemma degree_eq_ncard_neighborSet {α β : Type*} {G : Graph α β} (hS : G.Simple) (v : α) :
    G.degree v = {w : α | G.Adj v w}.ncard := by
  let _ := hS; let _ := hS.toLoopless
  have hex : ∀ e : G.incidenceSet v, ∃ w, G.IsLink e.val v w := fun e ↦ e.property
  choose f hf using hex
  have hbij : Bijective (fun e : G.incidenceSet v ↦ (⟨f e, ⟨e.val, hf e⟩⟩ : {w | G.Adj v w})) :=
    ⟨fun e₁ e₂ hEq ↦ by
        have hfw : f e₁ = f e₂ := congrArg Subtype.val hEq
        exact Subtype.ext ((hf e₁).eq (hfw ▸ hf e₂)),
     fun ⟨w, e, hvw⟩ ↦ ⟨⟨e, hvw.inc_left⟩, Subtype.ext
       (((hf ⟨e, hvw.inc_left⟩).right_eq_or_eq hvw).resolve_left fun h ↦
         (hf ⟨e, hvw.inc_left⟩).ne h.symm)⟩⟩
  rw [G.degree_eq_incidenceCount, G.incidenceCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

private lemma exists_simplify_threeConn {α β : Type*} (H : Graph α β) [Finite V(H)]
    (hloop : H.Loopless) (hV4 : 4 ≤ V(H).ncard) (hconn : H.IsVertexConnected 3) :
    ∃ D : Set β, (H.deleteEdges D).IsThreeConnSimple ∧ V(H.deleteEdges D) = V(H) := by
  classical
  let P : Set (Sym2 α) := {p | ∃ e u v, H.IsLink e u v ∧ p = s(u, v)}
  let rep : P → β := fun p ↦ Classical.choose p.property
  have hrep : ∀ p : P, ∃ u v, H.IsLink (rep p) u v ∧ p.val = s(u, v) := fun p ↦
    Classical.choose_spec p.property
  let D : Set β := E(H) \ Set.range rep
  let Hs := H.deleteEdges D
  have hVeq : V(Hs) = V(H) := Graph.vertexSet_deleteEdges H D
  have hHs_le : Hs ≤ H := Graph.deleteEdges_le
  have _ : Finite V(Hs) := by rw [hVeq]; infer_instance
  have hHs_simple : Hs.Simple :=
    Graph.Simple.mk (toLoopless := hloop.anti hHs_le) fun e₁ e₂ u v h₁ h₂ ↦ by
      have h₁H := ((Graph.deleteEdges_isLink ..).mp h₁).1
      have h₂H := ((Graph.deleteEdges_isLink ..).mp h₂).1
      obtain ⟨p₁, rfl⟩ : e₁ ∈ Set.range rep :=
        by_contra fun hn ↦ ((Graph.deleteEdges_isLink ..).mp h₁).2 ⟨h₁H.edge_mem, hn⟩
      obtain ⟨p₂, rfl⟩ : e₂ ∈ Set.range rep :=
        by_contra fun hn ↦ ((Graph.deleteEdges_isLink ..).mp h₂).2 ⟨h₂H.edge_mem, hn⟩
      obtain ⟨_, _, hab₁, hp₁⟩ := hrep p₁; obtain ⟨_, _, hab₂, hp₂⟩ := hrep p₂
      have heq₁ : s(u, v) = p₁.val := by
        rw [hp₁]; rcases h₁H.eq_and_eq_or_eq_and_eq hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have heq₂ : s(u, v) = p₂.val := by
        rw [hp₂]; rcases h₂H.eq_and_eq_or_eq_and_eq hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      exact congr_arg rep (Subtype.ext (heq₁.symm.trans heq₂))
  have hadj : ∀ x y, Hs.Adj x y ↔ H.Adj x y := fun x y ↦
    ⟨fun ⟨e, he⟩ ↦ ⟨e, ((Graph.deleteEdges_isLink ..).mp he).1⟩, fun ⟨e, he⟩ ↦ by
      let p : P := ⟨s(x, y), e, x, y, he, rfl⟩
      obtain ⟨_, _, hab, hp⟩ := hrep p
      have hlink : H.IsLink (rep p) x y := by
        rcases Sym2.eq_iff.mp hp.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      exact ⟨rep p, (Graph.deleteEdges_isLink ..).mpr ⟨hlink, fun hD ↦ hD.2 ⟨p, rfl⟩⟩⟩⟩
  have hHs_3 : Hs.IsVertexConnected 3 := by
    refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun u v ↦ ?_⟩
    · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, hVeq]; exact_mod_cast hV4
    · change Hs.IsVertexReachable 3 u v
      rw [Graph.isVertexReachable_iff]; intro T hT huT hvT
      have huH : u.val ∈ V(H) := by rw [← hVeq]; exact u.property
      have hvH : v.val ∈ V(H) := by rw [← hVeq]; exact v.property
      have hreach : (H.deleteVerts T).Reachable u.val v.val :=
        Graph.isVertexReachable_iff.mp
          (hconn.isVertexReachable ⟨u.val, huH⟩ ⟨v.val, hvH⟩) hT huT hvT
      obtain ⟨hu_del, ⟨w⟩⟩ := Graph.reachable_def.mp hreach
      have hwalk : ∀ {x y : α}, x ∈ V(H.deleteVerts T) → (H.deleteVerts T).Walk x y →
          (Hs.deleteVerts T).Reachable x y := by
        intro x y hx p
        induction p with
        | nil =>
          exact Graph.Reachable.refl (by simpa [Graph.vertexSet_deleteVerts, hVeq] using hx)
        | @cons a b c e hab w' ih =>
          have habH := (Graph.deleteVerts_isLink ..).mp hab
          obtain ⟨e', he'⟩ := (hadj a b).mpr ⟨e, habH.1⟩
          exact ((Graph.deleteVerts_isLink ..).mpr ⟨he', habH.2.1, habH.2.2⟩).reachable.trans
            (ih hab.right_mem)
      exact hwalk hu_del w
  exact ⟨D, ⟨hHs_simple, hVeq ▸ hV4, hHs_3⟩, hVeq⟩

private lemma graftMatroid_isIso_of_simpleAdjEquiv {α₁ α₂ β₁ : Type*}
    {G₁ : Graph α₁ β₁} {H₂ : SimpleGraph α₂} {S₁ : Set α₁} {S₂ : Set α₂}
    (hsimp : G₁.Simple) (hS₁ : S₁ ⊆ V(G₁)) (eV : V(G₁) ≃ α₂)
    (hadj : ∀ x y : V(G₁), G₁.Adj x.val y.val ↔ H₂.Adj (eV x) (eV y))
    (hS : ∀ x : V(G₁), x.val ∈ S₁ ↔ eV x ∈ S₂) :
    (graftMatroid G₁ S₁).IsIso (graftMatroid (Graph.ofSimpleGraph H₂) S₂) := by
  classical
  let G₂ := Graph.ofSimpleGraph H₂; let _ := hsimp; let _ := hsimp.toLoopless
  let eV' : V(G₁) ≃ V(G₂) := eV.trans
    { toFun := fun a ↦ ⟨a, by rw [Graph.vertexSet_ofSimpleGraph]; trivial⟩
      invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hlink_ex : ∀ e : E(G₁), ∃ x y : V(G₁), G₁.IsLink e.val x.val y.val := fun e ↦
    let ⟨a, b, hab⟩ := G₁.exists_isLink_of_mem_edgeSet e.property
    ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  let toE : E(G₁) → E(G₂) := fun e ↦
    let x := Classical.choose (hlink_ex e)
    let y := Classical.choose (Classical.choose_spec (hlink_ex e))
    have hxy : G₁.IsLink e.val x.val y.val :=
        Classical.choose_spec (Classical.choose_spec (hlink_ex e))
    ⟨s(eV x, eV y), by rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
                       exact (hadj x y).mp ⟨e.val, hxy⟩⟩
  have htoE_eq : ∀ (e : E(G₁)) (x y : V(G₁)), G₁.IsLink e.val x.val y.val →
      (toE e).val = s(eV x, eV y) := fun e x y hxy ↦ by
    dsimp only [toE]
    set a := Classical.choose (hlink_ex e)
    set b := Classical.choose (Classical.choose_spec (hlink_ex e))
    have hab : G₁.IsLink e.val a.val b.val :=
        Classical.choose_spec (Classical.choose_spec (hlink_ex e))
    change s(eV a, eV b) = s(eV x, eV y)
    rcases hab.eq_and_eq_or_eq_and_eq hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hax : a = x := Subtype.ext h1; have hby : b = y := Subtype.ext h2; rw [hax, hby]
    · have hay : a = y := Subtype.ext h1; have hbx : b = x := Subtype.ext h2
      rw [hay, hbx, Sym2.eq_swap]
  have htoE_bij : Bijective toE := by
    refine ⟨fun e₁ e₂ hEq ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · obtain ⟨x₁, y₁, h₁⟩ := hlink_ex e₁; obtain ⟨x₂, y₂, h₂⟩ := hlink_ex e₂
      have hsym : s(eV x₁, eV y₁) = s(eV x₂, eV y₂) := by
        rw [← htoE_eq e₁ x₁ y₁ h₁, ← htoE_eq e₂ x₂ y₂ h₂]; exact congr_arg Subtype.val hEq
      rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have h1 := eV.injective hx; have h2 := eV.injective hy
        exact Subtype.ext (hsimp.eq_of_isLink (h1 ▸ h2 ▸ h₁) h₂)
      · have h1 := eV.injective hx; have h2 := eV.injective hy
        exact Subtype.ext (hsimp.eq_of_isLink (h1 ▸ h2 ▸ h₁.symm) h₂)
    · rw [Graph.edgeSet_ofSimpleGraph] at hp
      induction p using Sym2.ind with
      | _ u v =>
        have huv : H₂.Adj u v := by simpa [SimpleGraph.mem_edgeSet] using hp
        obtain ⟨e, he⟩ := (hadj (eV.symm u) (eV.symm v)).mpr (by simpa using huv)
        refine ⟨⟨e, he.edge_mem⟩, Subtype.ext ?_⟩
        rw [htoE_eq ⟨e, he.edge_mem⟩ (eV.symm u) (eV.symm v) he]; simp
  let eE : E(G₁) ≃ E(G₂) := Equiv.ofBijective toE htoE_bij
  refine graftMatroid_isIso_of_graphEquiv hS₁
    (by rw [Graph.vertexSet_ofSimpleGraph]; exact subset_univ _) eV' eE (fun e x y ↦ ?_) hS
  refine ⟨fun hxy ↦ (Graph.ofSimpleGraph_isLink ..).mpr
      ⟨htoE_eq e x y hxy, by
        have hmem : (toE e).val ∈ H₂.edgeSet := by
          simpa [G₂, Graph.edgeSet_ofSimpleGraph] using (toE e).property
        exact hmem⟩,
    fun h2 ↦ ?_⟩
  obtain ⟨hp, _⟩ := (Graph.ofSimpleGraph_isLink ..).mp h2
  obtain ⟨a, b, hab⟩ := hlink_ex e
  have hsym : s(eV a, eV b) = s(eV x, eV y) := (htoE_eq e a b hab).symm.trans hp
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hax : a = x := eV.injective h1; have hby : b = y := eV.injective h2
    rw [← Subtype.ext_iff.mp hax, ← Subtype.ext_iff.mp hby]; exact hab
  · have hay : a = y := eV.injective h1; have hbx : b = x := eV.injective h2
    rw [← Subtype.ext_iff.mp hay, ← Subtype.ext_iff.mp hbx]; exact hab.symm

private lemma graftMatroid_iso_fano_of_ncard_four {α β : Type*} (G : Graph α β)
    [Finite V(G)] (hG : G.IsThreeConnSimple) (hV4 : V(G).ncard = 4)
    {S : Set α} (hSsub : S ⊆ V(G)) (hS4 : 4 ≤ S.ncard) :
    (graftMatroid G S).IsIso fanoMatroid := by
  classical
  let _ := hG.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hSV : S = V(G) := Set.eq_of_subset_of_ncard_le hSsub (by omega) hVfin
  have hcomplete : ∀ x y : V(G), G.Adj x.val y.val ↔ x ≠ y := fun x y ↦ by
    refine ⟨fun h heq ↦ G.not_adj_self x.val (heq ▸ h), fun hne ↦ ?_⟩
    have hdeg := hG.three_le_degree x.property
    rw [degree_eq_ncard_neighborSet hG.simple x.val] at hdeg
    have hsub : {w : α | G.Adj x.val w} ⊆ V(G) \ {x.val} := fun w hw ↦
      ⟨hw.right_mem, fun h ↦ G.not_adj_self x.val (h ▸ hw)⟩
    have hc := Set.ncard_sdiff_singleton_add_one x.property hVfin
    have heq : {w : α | G.Adj x.val w} = V(G) \ {x.val} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) hVfin.sdiff
    have hy : y.val ∈ {w : α | G.Adj x.val w} :=
        heq ▸ ⟨y.property, fun h ↦ hne (Subtype.ext h.symm)⟩
    exact hy
  let eV : V(G) ≃ Fin 4 := Finite.equivFinOfCardEq (by rwa [Nat.card_coe_set_eq])
  exact (graftMatroid_isIso_of_simpleAdjEquiv hG.simple hSsub eV
    (fun x y ↦ by rw [hcomplete x y, SimpleGraph.top_adj]; exact eV.injective.ne_iff.symm)
    (fun x ↦ by rw [hSV]; exact ⟨fun _ ↦ trivial, fun _ ↦ x.property⟩)).trans
        graftMatroid_K4_isIso_fano

private lemma graftMatroid_iso_bondK33_of_ncard_five {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hG : G.IsMinThreeConnSimple) (hV5 : V(G).ncard = 5)
    {S : Set α} (hSsub : S ⊆ V(G)) (hS4 : S.ncard = 4)
    (hU4 : ∀ v ∈ V(G) \ S, 4 ≤ G.degree v) :
    (graftMatroid G S).IsIso
      (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid✶ := by
  classical
  have h3 := hG.1; let _ := h3.simple; let _ := h3.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G); have hSfin : S.Finite := hVfin.subset hSsub
  obtain ⟨h, hUeq⟩ := Set.ncard_eq_one.mp
    (by have := Set.ncard_sdiff_add_ncard_of_subset hSsub hVfin; omega : (V(G) \ S).ncard = 1)
  have hhU : h ∈ V(G) \ S := hUeq.symm ▸ mem_singleton h
  have hhV : h ∈ V(G) := hhU.1; have hhS : h ∉ S := hhU.2
  have hV_eq : V(G) = insert h S := by
    ext x; by_cases hxS : x ∈ S
    · exact ⟨fun _ ↦ Or.inr hxS, fun _ ↦ hSsub hxS⟩
    · simp only [mem_insert_iff, hxS, or_false]
      exact ⟨fun hxV ↦ mem_singleton_iff.mp (hUeq ▸ ⟨hxV, hxS⟩), fun hx ↦ hx ▸ hhV⟩
  have hdeg_le4 : ∀ v ∈ V(G), G.degree v ≤ 4 := fun v hv ↦ by
    rw [degree_eq_ncard_neighborSet h3.simple v]
    have hsub : {w : α | G.Adj v w} ⊆ V(G) \ {v} := fun w hw ↦
      ⟨hw.right_mem, fun h1 ↦ G.not_adj_self v (h1 ▸ hw)⟩
    have hc := Set.ncard_sdiff_singleton_add_one hv hVfin
    exact (Set.ncard_le_ncard hsub hVfin.sdiff).trans (by omega)
  have hadj_of_deg4 : ∀ v ∈ V(G), G.degree v = 4 → ∀ w ∈ V(G), w ≠ v → G.Adj v w :=
    fun v hv hdv w hw hne ↦ by
      rw [degree_eq_ncard_neighborSet h3.simple v] at hdv
      have hsub : {u : α | G.Adj v u} ⊆ V(G) \ {v} := fun u hu ↦
        ⟨hu.right_mem, fun h1 ↦ G.not_adj_self v (h1 ▸ hu)⟩
      have hc := Set.ncard_sdiff_singleton_add_one hv hVfin
      have heq : {u : α | G.Adj v u} = V(G) \ {v} :=
        Set.eq_of_subset_of_ncard_le hsub (by omega) hVfin.sdiff
      have : w ∈ {u : α | G.Adj v u} := heq ▸ ⟨hw, hne⟩
      exact this
  have hdegh : G.degree h = 4 := le_antisymm (hdeg_le4 h hhV) (hU4 h hhU)
  have hh_adj : ∀ s ∈ S, G.Adj h s := fun s hs ↦
    hadj_of_deg4 h hhV hdegh s (hSsub hs) (fun heq ↦ hhS (heq ▸ hs))
  have hSdeg3 : ∀ s ∈ S, G.degree s = 3 := by
    intro s₁ hs₁
    have hs₁3 := h3.three_le_degree (hSsub hs₁); have hs₁4 := hdeg_le4 s₁ (hSsub hs₁)
    by_contra hne3; have hd1 : G.degree s₁ = 4 := by omega
    have hex2 : ∃ s₂ ∈ S \ {s₁}, G.degree s₂ = 4 := by
      by_contra hnone; push Not at hnone
      have h3all : ∀ x ∈ S \ {s₁}, G.degree x = 3 := fun x hx ↦ by
        have := h3.three_le_degree (hSsub hx.1); have := hdeg_le4 x (hSsub hx.1)
        have := hnone x hx; omega
      have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
      have hS1fin : (S \ {s₁}).Finite := hSfin.sdiff
      have hVfs : hVfin.toFinset = insert h (insert s₁ hS1fin.toFinset) := by
        ext x
        simp only [Set.Finite.mem_toFinset, Finset.mem_insert, mem_sdiff, mem_singleton_iff, hV_eq]
        constructor
        · rintro (rfl | hxS)
          · exact Or.inl rfl
          · by_cases hx : x = s₁
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr ⟨hxS, hx⟩)
        · rintro (rfl | rfl | ⟨hxS, _⟩)
          · exact Or.inl rfl
          · exact Or.inr hs₁
          · exact Or.inr hxS
      have hh_not : h ∉ insert s₁ hS1fin.toFinset := by
        simp [hhS, show h ≠ s₁ from fun heq ↦ hhS (heq ▸ hs₁)]
      have hs1_not : s₁ ∉ hS1fin.toFinset := by simp
      have hsum3 : ∑ v ∈ hS1fin.toFinset, G.degree v = 9 := by
        rw [Finset.sum_congr rfl fun x hx ↦ h3all x ((Set.Finite.mem_toFinset _).mp hx),
          Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS1fin]
        have := Set.ncard_sdiff_singleton_add_one hs₁ hSfin; omega
      rw [hVfs, Finset.sum_insert hh_not, Finset.sum_insert hs1_not, hdegh, hd1, hsum3] at hsum
      omega
    obtain ⟨s₂, ⟨hs₂S, hs₂1⟩, hd2⟩ := hex2
    have hs₂1' : s₂ ≠ s₁ := fun heq ↦ hs₂1 heq
    let D : Set α := {v ∈ V(G) | 4 ≤ G.degree v}
    have hhD : h ∈ D := ⟨hhV, by omega⟩; have hs₁D : s₁ ∈ D := ⟨hSsub hs₁, by omega⟩
    have hs₂D : s₂ ∈ D := ⟨hSsub hs₂S, by omega⟩
    obtain ⟨e₁, he₁⟩ := hh_adj s₁ hs₁
    obtain ⟨e₂, he₂⟩ := hadj_of_deg4 s₁ (hSsub hs₁) hd1 s₂ (hSsub hs₂S) hs₂1'
    obtain ⟨e₃, he₃⟩ := hh_adj s₂ hs₂S
    have hne_h1 : h ≠ s₁ := fun heq ↦ hhS (heq ▸ hs₁)
    have hne_h2 : h ≠ s₂ := fun heq ↦ hhS (heq ▸ hs₂S)
    have hl1 : (G.induce D).IsLink e₁ h s₁ := (Graph.induce_isLink ..).mpr ⟨he₁, hhD, hs₁D⟩
    have hl2 : (G.induce D).IsLink e₂ s₁ s₂ := (Graph.induce_isLink ..).mpr ⟨he₂, hs₁D, hs₂D⟩
    have hl3 : (G.induce D).IsLink e₃ s₂ h := (Graph.induce_isLink ..).mpr ⟨he₃.symm, hs₂D, hhD⟩
    have he12 : e₁ ≠ e₂ := fun hEq ↦ by
      rcases (hEq ▸ he₁).eq_and_eq_or_eq_and_eq he₂ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_h1 h1
      · exact hne_h2 h1
    have he13 : e₁ ≠ e₃ := fun hEq ↦ by
      rcases (hEq ▸ he₁).eq_and_eq_or_eq_and_eq he₃ with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hs₂1' h2.symm
      · exact hne_h2 h1
    let C := Graph.Walk.cons e₁ hl1 (Graph.Walk.cons e₂ hl2 hl3.toWalk)
    have hCcyc : C.IsCycle := by
      rw [Graph.Walk.cons_isCycle_iff]
      refine ⟨?_, by simp [he12, he13]⟩
      rw [Graph.Walk.isPath_cons]
      exact ⟨hl3.isPath_toWalk_iff.mpr hne_h2.symm, by simp [hs₂1'.symm, hne_h1.symm]⟩
    exact (Graph.isForest_def.mp hG.isForest_induce_deg_ge_four) C hCcyc
  have hSnb : ∀ s ∈ S, ({w ∈ S | G.Adj s w}).ncard = 2 := fun s hs ↦ by
    have hd := hSdeg3 s hs; rw [degree_eq_ncard_neighborSet h3.simple s] at hd
    let Ns : Set α := {w ∈ S | G.Adj s w}
    have heq : {w : α | G.Adj s w} = insert h Ns := by
      ext w; simp only [mem_ofPred_eq, mem_insert_iff, Ns]
      constructor
      · intro hw; have hwV := hw.right_mem; rw [hV_eq] at hwV
        rcases hwV with rfl | hwS
        · exact Or.inl rfl
        · exact Or.inr ⟨hwS, hw⟩
      · rintro (rfl | ⟨_, hw⟩)
        · exact (hh_adj s hs).symm
        · exact hw
    have hNs_fin : Ns.Finite := hSfin.subset fun _ hx ↦ hx.1
    have hh_not : h ∉ Ns := fun hx ↦ hhS hx.1
    rw [heq, Set.ncard_insert_of_notMem hh_not hNs_fin] at hd
    change Ns.ncard = 2; omega
  obtain ⟨v₁, hv₁S⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨v₂, v₄, hv₂₄, hN1⟩ := Set.ncard_eq_two.mp (hSnb v₁ hv₁S)
  have hv₂N : v₂ ∈ {w ∈ S | G.Adj v₁ w} := hN1.symm ▸ mem_insert v₂ {v₄}
  have hv₄N : v₄ ∈ {w ∈ S | G.Adj v₁ w} := hN1.symm ▸ mem_insert_of_mem v₂ (mem_singleton v₄)
  have hv₁₂ : v₁ ≠ v₂ := fun heq ↦ G.not_adj_self v₁ (heq ▸ hv₂N.2)
  have hv₁₄ : v₁ ≠ v₄ := fun heq ↦ G.not_adj_self v₁ (heq ▸ hv₄N.2)
  have hS3card : (S \ {v₁, v₂, v₄}).ncard = 1 := by
    have hsub : ({v₁, v₂, v₄} : Set α) ⊆ S := by
      rintro x (rfl | rfl | rfl); exacts [hv₁S, hv₂N.1, hv₄N.1]
    have h3c : ({v₁, v₂, v₄} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hv₁₂, hv₁₄]),
        Set.ncard_insert_of_notMem (by simp [hv₂₄]), Set.ncard_singleton]
    have := Set.ncard_sdiff_add_ncard_of_subset hsub hSfin; omega
  obtain ⟨v₃, hv₃_eq⟩ := Set.ncard_eq_one.mp hS3card
  have hv₃_in : v₃ ∈ S \ {v₁, v₂, v₄} := hv₃_eq.symm ▸ mem_singleton v₃
  have hv₃S : v₃ ∈ S := hv₃_in.1
  have hv₁₃ : v₁ ≠ v₃ := fun heq ↦ hv₃_in.2 (Or.inl heq.symm)
  have hv₂₃ : v₂ ≠ v₃ := fun heq ↦ hv₃_in.2 (Or.inr (Or.inl heq.symm))
  have hv₃₄ : v₃ ≠ v₄ := fun heq ↦ hv₃_in.2 (Or.inr (Or.inr heq))
  have hS_eq : S = {v₁, v₂, v₃, v₄} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hxS ↦ ?_, by rintro (rfl | rfl | rfl | rfl); exacts [hv₁S, hv₂N.1, hv₃S, hv₄N.1]⟩
    by_cases hx : x ∈ ({v₁, v₂, v₄} : Set α)
    · rcases hx with rfl | rfl | rfl <;> tauto
    · have : x ∈ ({v₃} : Set α) := hv₃_eq ▸ ⟨hxS, hx⟩; tauto
  have hn13 : ¬ G.Adj v₁ v₃ := fun hadj ↦ by
    have hv3mem : v₃ ∈ ({v₂, v₄} : Set α) := hN1 ▸ (⟨hv₃S, hadj⟩ : v₃ ∈ {w ∈ S | G.Adj v₁ w})
    rcases hv3mem with h1 | h2
    · exact hv₂₃ h1.symm
    · exact hv₃₄ h2
  have hN3 : {w ∈ S | G.Adj v₃ w} = {v₂, v₄} := by
    have hsub : {w ∈ S | G.Adj v₃ w} ⊆ {v₂, v₄} := fun w ⟨hwS, hadj⟩ ↦ by
      rw [hS_eq] at hwS; rcases hwS with rfl | rfl | rfl | rfl
      · exact (hn13 hadj.symm).elim
      · exact Or.inl rfl
      · exact (G.not_adj_self _ hadj).elim
      · exact Or.inr rfl
    exact Set.eq_of_subset_of_ncard_le hsub
      (by rw [hSnb v₃ hv₃S, Set.ncard_pair hv₂₄]) (Set.toFinite _)
  have hv₃₂ : G.Adj v₃ v₂ := (hN3.symm ▸ mem_insert v₂ {v₄}).2
  have hv₃₄a : G.Adj v₃ v₄ := (hN3.symm ▸ mem_insert_of_mem v₂ (mem_singleton v₄)).2
  have hn24 : ¬ G.Adj v₂ v₄ := fun hadj ↦ by
    have hsub : ({v₁, v₃, v₄} : Set α) ⊆ {w ∈ S | G.Adj v₂ w} := by
      rintro x (rfl | rfl | rfl); exacts [⟨hv₁S, hv₂N.2.symm⟩, ⟨hv₃S, hv₃₂.symm⟩, ⟨hv₄N.1, hadj⟩]
    have hc3 : ({v₁, v₃, v₄} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hv₁₃, hv₁₄]),
        Set.ncard_insert_of_notMem (by simp [hv₃₄]), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (hSfin.subset fun _ hx ↦ hx.1)
    rw [hc3, hSnb v₂ hv₂N.1] at hle; omega
  let φ : Fin 5 → V(G)
    | 0 => ⟨h, hhV⟩ | 1 => ⟨v₁, hSsub hv₁S⟩ | 2 => ⟨v₂, hSsub hv₂N.1⟩
    | 3 => ⟨v₃, hSsub hv₃S⟩ | 4 => ⟨v₄, hSsub hv₄N.1⟩
  have hφ_bij : Bijective φ := by
    have hne_h : ∀ s ∈ S, h ≠ s := fun s hs heq ↦ hhS (heq ▸ hs)
    refine ⟨fun i j hEq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [φ, Subtype.mk.injEq] at hEq ⊢
      all_goals first
        | exact (hne_h _ hv₁S hEq).elim | exact (hne_h _ hv₂N.1 hEq).elim
        | exact (hne_h _ hv₃S hEq).elim | exact (hne_h _ hv₄N.1 hEq).elim
        | exact (hne_h _ hv₁S hEq.symm).elim | exact (hne_h _ hv₂N.1 hEq.symm).elim
        | exact (hne_h _ hv₃S hEq.symm).elim | exact (hne_h _ hv₄N.1 hEq.symm).elim
        | exact (hv₁₂ hEq).elim | exact (hv₁₂ hEq.symm).elim
        | exact (hv₁₃ hEq).elim | exact (hv₁₃ hEq.symm).elim
        | exact (hv₁₄ hEq).elim | exact (hv₁₄ hEq.symm).elim
        | exact (hv₂₃ hEq).elim | exact (hv₂₃ hEq.symm).elim
        | exact (hv₂₄ hEq).elim | exact (hv₂₄ hEq.symm).elim
        | exact (hv₃₄ hEq).elim | exact (hv₃₄ hEq.symm).elim
    · rw [hV_eq, hS_eq] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  let eV : V(G) ≃ Fin 5 := (Equiv.ofBijective φ hφ_bij).symm
  have hiso : (graftMatroid G S).IsIso
      (graftMatroid (Graph.ofSimpleGraph wheel4SimpleGraph) ({1, 2, 3, 4} : Set (Fin 5))) := by
    refine graftMatroid_isIso_of_simpleAdjEquiv h3.simple hSsub eV (fun x y ↦ ?_) (fun x ↦ ?_)
    · obtain ⟨i, rfl⟩ := hφ_bij.2 x; obtain ⟨j, rfl⟩ := hφ_bij.2 y
      rw [show eV (φ i) = i from Equiv.symm_apply_apply _ i,
        show eV (φ j) = j from Equiv.symm_apply_apply _ j]
      fin_cases i <;> fin_cases j <;> simp only [φ, wheel4SimpleGraph_adj_iff]
      all_goals first
        | exact iff_of_false (G.not_adj_self _) (by decide)
        | exact iff_of_true (hh_adj _ hv₁S) (by decide)
        | exact iff_of_true (hh_adj _ hv₂N.1) (by decide)
        | exact iff_of_true (hh_adj _ hv₃S) (by decide)
        | exact iff_of_true (hh_adj _ hv₄N.1) (by decide)
        | exact iff_of_true (hh_adj _ hv₁S).symm (by decide)
        | exact iff_of_true (hh_adj _ hv₂N.1).symm (by decide)
        | exact iff_of_true (hh_adj _ hv₃S).symm (by decide)
        | exact iff_of_true (hh_adj _ hv₄N.1).symm (by decide)
        | exact iff_of_true hv₂N.2 (by decide) | exact iff_of_true hv₂N.2.symm (by decide)
        | exact iff_of_true hv₄N.2 (by decide) | exact iff_of_true hv₄N.2.symm (by decide)
        | exact iff_of_true hv₃₂ (by decide) | exact iff_of_true hv₃₂.symm (by decide)
        | exact iff_of_true hv₃₄a (by decide) | exact iff_of_true hv₃₄a.symm (by decide)
        | exact iff_of_false hn13 (by decide)
        | exact iff_of_false (fun h ↦ hn13 h.symm) (by decide)
        | exact iff_of_false hn24 (by decide)
        | exact iff_of_false (fun h ↦ hn24 h.symm) (by decide)
    · obtain ⟨i, rfl⟩ := hφ_bij.2 x
      rw [show eV (φ i) = i from Equiv.symm_apply_apply _ i]
      fin_cases i
      · exact iff_of_false hhS (by decide)
      · exact iff_of_true hv₁S (by decide)
      · exact iff_of_true hv₂N.1 (by decide)
      · exact iff_of_true hv₃S (by decide)
      · exact iff_of_true hv₄N.1 (by decide)
  exact hiso.trans graftMatroid_W4_isIso_bondK33

private lemma induce_le_induce {α β : Type*} {G : Graph α β} {A B : Set α} (h : A ⊆ B) :
    G.induce A ≤ G.induce B where
  vertexSet_mono := by simp [h]
  isLink_mono := fun _ _ _ hlink ↦ by
    obtain ⟨hl, ha, hb⟩ := (Graph.induce_isLink ..).mp hlink
    exact (Graph.induce_isLink ..).mpr ⟨hl, h ha, h hb⟩

private lemma forest_edge_bound {α β : Type*} {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {D A : Set α} (hDV : D ⊆ V(G)) (hDf : (G.induce D).IsForest) (hAD : A ⊆ D)
    (hAne : A.Nonempty) : E(G.induce A).ncard + 1 ≤ A.ncard := by
  have hAf : (G.induce A).IsForest := Graph.IsForest.anti (induce_le_induce hAD) hDf
  have hAV : A ⊆ V(G) := hAD.trans hDV
  have _ : Finite V(G.induce A) := by
    rw [Graph.vertexSet_induce]; exact ((Set.toFinite V(G)).subset hAV).to_subtype
  have _ : Finite E(G.induce A) :=
    ((Set.toFinite E(G)).subset (G.induce_le hAV).edgeSet_mono).to_subtype
  have h1 := hAf.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [Graph.vertexSet_induce] at h1
  have hpos : 1 ≤ (G.induce A).componentCount := by
    rw [Graph.componentCount_eq_natCard_toSimpleGraph]
    obtain ⟨a, ha⟩ := hAne
    have _ : Nonempty (G.induce A).toSimpleGraph.ConnectedComponent :=
      ⟨(G.induce A).toSimpleGraph.connectedComponentMk
        ⟨a, by rw [Graph.vertexSet_induce]; exact ha⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  omega

private lemma ncard_vertexSet_eq_five_of_all_contractible_in_S {α β : Type*}
    {G : Graph α β} [Finite V(G)] [Finite E(G)] (hG : G.IsMinThreeConnSimple)
    (hV5 : 5 ≤ V(G).ncard) {S : Set α} (hSsub : S ⊆ V(G)) (hS4 : S.ncard = 4)
    (hcon : ∀ e u v, G.IsLink e u v → G.IsContractibleEdge e → u ∈ S ∧ v ∈ S) :
    V(G).ncard = 5 ∧ ∀ x ∈ V(G) \ S, 4 ≤ G.degree x := by
  classical
  have h3 := hG.1; let _ := h3.simple; let _ := h3.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G); have hEfin : E(G).Finite := Set.toFinite E(G)
  let U : Set α := V(G) \ S
  let D : Set α := {v ∈ V(G) | 4 ≤ G.degree v}
  let S₃ : Set α := {s ∈ S | G.degree s = 3}
  let S₄ : Set α := {s ∈ S | 4 ≤ G.degree s}
  have hUD : U ⊆ D := by
    intro u hu; refine ⟨hu.1, ?_⟩
    have hge3 := h3.three_le_degree hu.1
    by_contra hlt; have hdeg3 : G.degree u = 3 := by omega
    have hN3 := hdeg3; rw [degree_eq_ncard_neighborSet h3.simple u] at hN3
    obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Set.ncard_eq_three.mp hN3
    have ha : a ∈ {w : α | G.Adj u w} := hN.symm ▸ mem_insert a {b, c}
    have hb : b ∈ {w : α | G.Adj u w} := hN.symm ▸ mem_insert_of_mem a (mem_insert b {c})
    have hc : c ∈ {w : α | G.Adj u w} :=
      hN.symm ▸ mem_insert_of_mem a (mem_insert_of_mem b (mem_singleton c))
    obtain ⟨ea, hea⟩ := ha; obtain ⟨eb, heb⟩ := hb; obtain ⟨ec, hec⟩ := hc
    rcases h3.exists_isContractibleEdge_inc_of_deg_three hV5 hea heb hec hab hac hbc hdeg3 with
      h | h | h
    · exact hu.2 (hcon ea u a hea h).1
    · exact hu.2 (hcon eb u b heb h).1
    · exact hu.2 (hcon ec u c hec h).1
  have hS3_le1 : ∀ s ∈ S₃, ({e ∈ E(G) | ∃ u ∈ U, G.IsLink e u s}).ncard ≤ 1 := by
    intro s hs; by_contra hgt; push Not at hgt
    let Fs : Set β := {e ∈ E(G) | ∃ u ∈ U, G.IsLink e u s}
    have hFs_fin : Fs.Finite := hEfin.subset fun _ h ↦ h.1
    obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := (Set.one_lt_ncard_iff hFs_fin).mp hgt
    obtain ⟨u₁, hu₁U, hlink₁⟩ := he₁.2; obtain ⟨u₂, hu₂U, hlink₂⟩ := he₂.2
    have hu12 : u₁ ≠ u₂ := fun hEq ↦ hne (h3.simple.eq_of_isLink hlink₁ (hEq ▸ hlink₂))
    have hN3 : ({w : α | G.Adj s w}).ncard = 3 := by
      rw [← degree_eq_ncard_neighborSet h3.simple s]; exact hs.2
    have hsub3 : ({u₁, u₂} : Set α) ⊆ {w : α | G.Adj s w} := by
      rintro w (rfl | rfl); exacts [⟨e₁, hlink₁.symm⟩, ⟨e₂, hlink₂.symm⟩]
    have hdiff1 : ({w : α | G.Adj s w} \ {u₁, u₂}).ncard = 1 := by
      have := Set.ncard_sdiff_add_ncard_of_subset hsub3 (hVfin.subset fun _ hw ↦ hw.right_mem)
      rw [Set.ncard_pair hu12] at this; omega
    obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hdiff1
    have hw_in : w ∈ {x : α | G.Adj s x} \ {u₁, u₂} := hw_eq.symm ▸ mem_singleton w
    obtain ⟨ew, hew⟩ := hw_in.1
    have hadj12 : G.Adj u₁ u₂ :=
      h3.adj_of_deg_three_of_not_isContractibleEdge hV5 hew hlink₁.symm hlink₂.symm
        (fun h ↦ hw_in.2 (Or.inl h)) (fun h ↦ hw_in.2 (Or.inr h)) hu12 hs.2
        (fun hc ↦ hu₁U.2 (hcon e₁ u₁ s hlink₁ hc).1)
        (fun hc ↦ hu₂U.2 (hcon e₂ u₂ s hlink₂ hc).1)
    rcases hG.exists_deg_three_of_triangle ⟨e₁, hlink₁.symm⟩ ⟨e₂, hlink₂.symm⟩ hadj12 hs.2 with
      h1 | h2
    · have := (hUD hu₁U).2; omega
    · have := (hUD hu₂U).2; omega
  have hUfin : U.Finite := hVfin.sdiff
  have hUcard : U.ncard + 4 = V(G).ncard := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hSsub hVfin
    change U.ncard + S.ncard = V(G).ncard at h1; omega
  have hUne : U.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hDV : D ⊆ V(G) := fun _ h ↦ h.1
  have hD_forest := hG.isForest_induce_deg_ge_four
  have hbU : E(G.induce U).ncard + 1 ≤ U.ncard := forest_edge_bound hDV hD_forest hUD hUne
  have hUS4_sub : U ∪ S₄ ⊆ D := union_subset hUD fun s hs ↦ ⟨hSsub hs.1, hs.2⟩
  have hbUS4 : E(G.induce (U ∪ S₄)).ncard + 1 ≤ U.ncard + S₄.ncard := by
    have h1 := forest_edge_bound hDV hD_forest hUS4_sub (hUne.mono subset_union_left)
    have hdisj : Disjoint U S₄ := Set.disjoint_left.mpr fun x hxU hx4 ↦ hxU.2 hx4.1
    rwa [Set.ncard_union_eq hdisj hUfin (hVfin.subset fun _ h ↦ hSsub h.1)] at h1
  let EU4 : Set β := {e ∈ E(G) | ∃ u ∈ U, ∃ s ∈ S₄, G.IsLink e u s}
  let EU3 : Set β := {e ∈ E(G) | ∃ u ∈ U, ∃ s ∈ S₃, G.IsLink e u s}
  have hEU_sub_E : E(G.induce U) ⊆ E(G) := (G.induce_le sdiff_subset).edgeSet_mono
  have hEUS4_sub_E : E(G.induce (U ∪ S₄)) ⊆ E(G) :=
    (G.induce_le (hUS4_sub.trans hDV)).edgeSet_mono
  have hsum_EU4 : E(G.induce U).ncard + EU4.ncard ≤ E(G.induce (U ∪ S₄)).ncard := by
    have hsub : E(G.induce U) ∪ EU4 ⊆ E(G.induce (U ∪ S₄)) := by
      rintro e (he | ⟨_, u, hu, s, hs, hl⟩)
      · exact (induce_le_induce subset_union_left).edgeSet_mono he
      · exact ((Graph.induce_isLink ..).mpr ⟨hl, Or.inl hu, Or.inr hs⟩).edge_mem
    have hdisj : Disjoint E(G.induce U) EU4 := Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
      obtain ⟨x, y, hxy⟩ := (G.induce U).exists_isLink_of_mem_edgeSet he₁
      obtain ⟨hxyG, hxU, hyU⟩ := (Graph.induce_isLink ..).mp hxy
      obtain ⟨_, _, _, s, hs, hus⟩ := he₂
      rcases hxyG.eq_and_eq_or_eq_and_eq hus with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hyU.2 hs.1
      · exact hxU.2 hs.1
    rw [← Set.ncard_union_eq hdisj (hEfin.subset hEU_sub_E) (hEfin.subset fun _ h ↦ h.1)]
    exact Set.ncard_le_ncard hsub (hEfin.subset hEUS4_sub_E)
  have hEU3_le : EU3.ncard ≤ S₃.ncard := by
    have hS3fin : S₃.Finite := hVfin.subset fun _ h ↦ hSsub h.1
    let F : α → Set β := fun s ↦ {e ∈ E(G) | ∃ u ∈ U, G.IsLink e u s}
    have hFfin : ∀ s, (F s).Finite := fun s ↦ hEfin.subset fun _ h ↦ h.1
    have hBfin : (⋃ s ∈ S₃, F s).Finite := hS3fin.biUnion fun s _ ↦ hFfin s
    have hunion : EU3 ⊆ ⋃ s ∈ S₃, F s := fun e ⟨heE, u, hu, s, hs, hl⟩ ↦
      Set.mem_biUnion hs ⟨heE, u, hu, hl⟩
    calc EU3.ncard
        ≤ (⋃ s ∈ S₃, F s).ncard := Set.ncard_le_ncard hunion hBfin
      _ ≤ ∑ s ∈ hS3fin.toFinset, (F s).ncard := by
          rw [Set.ncard_eq_toFinset_card _ hBfin]
          have hfs : hBfin.toFinset ⊆ hS3fin.toFinset.biUnion fun s ↦ (hFfin s).toFinset := by
            intro e he
            simp only [Set.Finite.mem_toFinset, mem_iUnion, Finset.mem_biUnion] at he ⊢
            obtain ⟨s, hs, h⟩ := he; exact ⟨s, hs, h⟩
          exact (Finset.card_le_card hfs).trans (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun s _ ↦ by rw [Set.ncard_eq_toFinset_card _ (hFfin s)]))
      _ ≤ ∑ _s ∈ hS3fin.toFinset, 1 :=
          Finset.sum_le_sum fun s hs ↦ hS3_le1 s ((Set.Finite.mem_toFinset _).mp hs)
      _ = S₃.ncard := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hS3fin]
  have hS_part : S₃.ncard + S₄.ncard = 4 := by
    have hdisj : Disjoint S₃ S₄ := Set.disjoint_left.mpr fun s h3 h4 ↦ by
      have := h3.2; have := h4.2; omega
    have hun : S₃ ∪ S₄ = S := by
      ext s; refine ⟨by rintro (h | h); exacts [h.1, h.1], fun hs ↦ ?_⟩
      have := h3.three_le_degree (hSsub hs)
      by_cases h4 : 4 ≤ G.degree s
      · exact Or.inr ⟨hs, h4⟩
      · exact Or.inl ⟨hs, by omega⟩
    rw [← Set.ncard_union_eq hdisj (hVfin.subset fun _ h ↦ hSsub h.1)
      (hVfin.subset fun _ h ↦ hSsub h.1), hun, hS4]
  have hdeg_sum : 4 * U.ncard ≤ 2 * E(G.induce U).ncard + EU4.ncard + EU3.ncard := by
    have h4U : 4 * U.ncard ≤ ∑ u ∈ hUfin.toFinset, G.degree u := by
      calc 4 * U.ncard = ∑ _u ∈ hUfin.toFinset, 4 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hUfin]
        _ ≤ ∑ u ∈ hUfin.toFinset, G.degree u :=
            Finset.sum_le_sum fun u hu ↦ (hUD ((Set.Finite.mem_toFinset _).mp hu)).2
    have hinc_eq : ∑ u ∈ hUfin.toFinset, G.degree u =
        ∑ e ∈ hEfin.toFinset, (hUfin.toFinset.filter fun u ↦ G.Inc e u).card := by
      calc ∑ u ∈ hUfin.toFinset, G.degree u
          = ∑ u ∈ hUfin.toFinset, (hEfin.toFinset.filter fun e ↦ G.Inc e u).card :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [G.degree_eq_incidenceCount, G.incidenceCount_def,
                Set.ncard_eq_toFinset_card _ (hEfin.subset (G.incidenceSet_subset_edgeSet u))]
              congr 1; ext e; simp only [Set.Finite.mem_toFinset, Finset.mem_filter,
                Graph.mem_incidenceSet]
              exact ⟨fun h ↦ ⟨h.edge_mem, h⟩, fun h ↦ h.2⟩
        _ = ∑ u ∈ hUfin.toFinset, ∑ e ∈ hEfin.toFinset, if G.Inc e u then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
        _ = ∑ e ∈ hEfin.toFinset, ∑ u ∈ hUfin.toFinset, if G.Inc e u then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ e ∈ hEfin.toFinset, (hUfin.toFinset.filter fun u ↦ G.Inc e u).card :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
    have hwt : ∀ e ∈ hEfin.toFinset,
        (hUfin.toFinset.filter fun u ↦ G.Inc e u).card ≤
          (if e ∈ E(G.induce U) then 2 else 0) + (if e ∈ EU4 then 1 else 0) +
            (if e ∈ EU3 then 1 else 0) := by
      intro e he
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet ((Set.Finite.mem_toFinset _).mp he)
      have hfilt : (hUfin.toFinset.filter fun u ↦ G.Inc e u) ⊆ {a, b} := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        exact hu.2.eq_or_eq_of_isLink hab
      by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
      · have hmem : e ∈ E(G.induce U) := ((Graph.induce_isLink ..).mpr ⟨hab, haU, hbU⟩).edge_mem
        have hc2 : (hUfin.toFinset.filter fun u ↦ G.Inc e u).card ≤ 2 :=
          (Finset.card_le_card hfilt).trans Finset.card_le_two
        simp only [hmem, ↓reduceIte]; omega
      · have hbS : b ∈ S := by by_contra h; exact hbU ⟨hab.right_mem, h⟩
        have hsub1 : (hUfin.toFinset.filter fun u ↦ G.Inc e u) ⊆ {a} := fun u hu ↦ by
          have huU := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hu).1
          rcases Finset.mem_insert.mp (hfilt hu) with rfl | h
          · exact Finset.mem_singleton_self u
          · exact (hbU (Finset.mem_singleton.mp h ▸ huU)).elim
        have hc1 : (hUfin.toFinset.filter fun u ↦ G.Inc e u).card ≤ 1 :=
          (Finset.card_le_card hsub1).trans (by simp)
        by_cases h4 : 4 ≤ G.degree b
        · have hmem : e ∈ EU4 := ⟨hab.edge_mem, a, haU, b, ⟨hbS, h4⟩, hab⟩
          simp only [hmem, ↓reduceIte]; omega
        · have h3b : G.degree b = 3 := by have := h3.three_le_degree hab.right_mem; omega
          have hmem : e ∈ EU3 := ⟨hab.edge_mem, a, haU, b, ⟨hbS, h3b⟩, hab⟩
          simp only [hmem, ↓reduceIte]; omega
      · have haS : a ∈ S := by by_contra h; exact haU ⟨hab.left_mem, h⟩
        have hsub1 : (hUfin.toFinset.filter fun u ↦ G.Inc e u) ⊆ {b} := fun u hu ↦ by
          have huU := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hu).1
          rcases Finset.mem_insert.mp (hfilt hu) with rfl | h
          · exact (haU huU).elim
          · exact h
        have hc1 : (hUfin.toFinset.filter fun u ↦ G.Inc e u).card ≤ 1 :=
          (Finset.card_le_card hsub1).trans (by simp)
        by_cases h4 : 4 ≤ G.degree a
        · have hmem : e ∈ EU4 := ⟨hab.edge_mem, b, hbU, a, ⟨haS, h4⟩, hab.symm⟩
          simp only [hmem, ↓reduceIte]; omega
        · have h3a : G.degree a = 3 := by have := h3.three_le_degree hab.left_mem; omega
          have hmem : e ∈ EU3 := ⟨hab.edge_mem, b, hbU, a, ⟨haS, h3a⟩, hab.symm⟩
          simp only [hmem, ↓reduceIte]; omega
      · have hemp : (hUfin.toFinset.filter fun u ↦ G.Inc e u) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
            have huU := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hu).1
            rcases Finset.mem_insert.mp (hfilt hu) with rfl | h
            · exact haU huU
            · exact hbU (Finset.mem_singleton.mp h ▸ huU)
        rw [hemp, Finset.card_empty]; omega
    have hcnt : ∀ (A : Set β) (hA : A ⊆ E(G)) (c : ℕ),
        (∑ e ∈ hEfin.toFinset, if e ∈ A then c else 0) = c * A.ncard := fun A hA c ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
        Set.ncard_eq_toFinset_card _ (hEfin.subset hA)]
      congr 2; ext e; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA h, h⟩⟩
    have hc1 : (∑ e ∈ hEfin.toFinset, if e ∈ E(G.induce U) then 2 else 0) =
        2 * E(G.induce U).ncard := hcnt E(G.induce U) hEU_sub_E 2
    have hc2 : (∑ e ∈ hEfin.toFinset, if e ∈ EU4 then 1 else 0) = 1 * EU4.ncard := by
      rw [← hcnt EU4 (fun _ h ↦ h.1) 1]
      exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e ∈ EU4 <;> simp [h]
    have hc3 : (∑ e ∈ hEfin.toFinset, if e ∈ EU3 then 1 else 0) = 1 * EU3.ncard := by
      rw [← hcnt EU3 (fun _ h ↦ h.1) 1]
      exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e ∈ EU3 <;> simp [h]
    have hsum_le : ∑ e ∈ hEfin.toFinset, (hUfin.toFinset.filter fun u ↦ G.Inc e u).card ≤
        2 * E(G.induce U).ncard + EU4.ncard + EU3.ncard := by
      calc ∑ e ∈ hEfin.toFinset, (hUfin.toFinset.filter fun u ↦ G.Inc e u).card
          ≤ ∑ e ∈ hEfin.toFinset, ((if e ∈ E(G.induce U) then 2 else 0) +
              (if e ∈ EU4 then 1 else 0) + (if e ∈ EU3 then 1 else 0)) := Finset.sum_le_sum hwt
        _ = (∑ e ∈ hEfin.toFinset, if e ∈ E(G.induce U) then 2 else 0) +
              (∑ e ∈ hEfin.toFinset, if e ∈ EU4 then 1 else 0) +
              (∑ e ∈ hEfin.toFinset, if e ∈ EU3 then 1 else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = 2 * E(G.induce U).ncard + EU4.ncard + EU3.ncard := by
            rw [hc1, hc2, hc3, one_mul, one_mul]
    omega
  exact ⟨by omega, fun x hx ↦ (hUD hx).2⟩

/-- **Inductive Graft-Minor Theorem**: if `G` is a finite `3`-connected simple multigraph and
`S ⊆ V(G)` has even cardinality `4 ≤ S.ncard`, then `graftMatroid G S` contains a minor
isomorphic to the Fano matroid $F_7$ or the bond matroid $M^*(K_{3,3})$. -/
theorem exists_fano_or_bondK33_of_graftMatroid {α : Type u} {β : Type v}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (hG : G.IsThreeConnSimple)
    {S : Set α} (hSsub : S ⊆ V(G)) (hSeven : Even S.ncard) (hS4 : 4 ≤ S.ncard) :
    (∃ M', M' ≤m graftMatroid G S ∧ M'.IsIso fanoMatroid) ∨
      (∃ M', M' ≤m graftMatroid G S ∧
        M'.IsIso
          (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid✶) := by
  have hmain : ∀ n : ℕ, ∀ {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      V(G).ncard = n → G.IsThreeConnSimple → ∀ {S : Set α},
      S ⊆ V(G) → Even S.ncard → 4 ≤ S.ncard →
      (∃ M', M' ≤m graftMatroid G S ∧ M'.IsIso fanoMatroid) ∨
        (∃ M', M' ≤m graftMatroid G S ∧
          M'.IsIso
            (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid✶) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihV =>
      intro α G _ _ hVn hG
      have hmin : ∀ m : ℕ, ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)],
          E(G).ncard = m → V(G).ncard = n → G.IsThreeConnSimple → ∀ {S : Set α},
          S ⊆ V(G) → Even S.ncard → 4 ≤ S.ncard →
          (∃ M', M' ≤m graftMatroid G S ∧ M'.IsIso fanoMatroid) ∨
            (∃ M', M' ≤m graftMatroid G S ∧
              M'.IsIso
                (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid✶) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihE =>
          intro G _ _ hEm hVn hG S hSsub hSeven hS4
          by_cases hdel : ∃ e ∈ E(G), (G.deleteEdges {e}).IsVertexConnected 3
          · obtain ⟨e, heE, h3'⟩ := hdel
            have hV' : V(G.deleteEdges {e}) = V(G) := Graph.vertexSet_deleteEdges G {e}
            have _ : Finite V(G.deleteEdges {e}) := by rw [hV']; infer_instance
            have _ : Finite E(G.deleteEdges {e}) :=
              ((Set.toFinite E(G)).subset Graph.deleteEdges_le.edgeSet_mono).to_subtype
            have hG' : (G.deleteEdges {e}).IsThreeConnSimple :=
              ⟨hG.simple.anti Graph.deleteEdges_le, hV' ▸ hG.four_le_ncard_vertexSet, h3'⟩
            have hE'lt : E(G.deleteEdges {e}).ncard < m := by
              have h1 := Set.ncard_sdiff_singleton_add_one heE (Set.toFinite E(G))
              rw [Graph.edgeSet_deleteEdges]; omega
            have hminor : graftMatroid (G.deleteEdges {e}) S ≤m graftMatroid G S := by
              rw [← graftMatroid_delete_some]
              simpa using (graftMatroid G S).contract_delete_isMinor ∅ {some e}
            rcases ihE E(G.deleteEdges {e}).ncard hE'lt (G.deleteEdges {e}) rfl (hV' ▸ hVn) hG'
                (hV' ▸ hSsub) hSeven hS4 with ⟨M', hM', hI⟩ | ⟨M', hM', hI⟩
            · exact Or.inl ⟨M', hM'.trans hminor, hI⟩
            · exact Or.inr ⟨M', hM'.trans hminor, hI⟩
          · push Not at hdel
            have hGmin : G.IsMinThreeConnSimple := ⟨hG, hdel⟩
            by_cases hV4 : V(G).ncard = 4
            · exact Or.inl ⟨graftMatroid G S, IsMinor.refl,
                graftMatroid_iso_fano_of_ncard_four G hG hV4 hSsub hS4⟩
            · have hV5 : 5 ≤ V(G).ncard := by have := hG.four_le_ncard_vertexSet; omega
              by_cases hex : ∃ f u v, G.IsLink f u v ∧ G.IsContractibleEdge f ∧
                  (¬ (u ∈ S ∧ v ∈ S) ∨ 6 ≤ S.ncard)
              · obtain ⟨f, u, v, huv, hfcon, hgood⟩ := hex
                let _ := hG.loopless
                have hne : u ≠ v := huv.ne
                have hGc_props := hG.contractEdges_singleton_threeConn hV5 hfcon
                have _ : Finite V(G.contractEdges {f}) := by
                  rw [Graph.vertexSet_contractEdges]
                  exact ((Set.toFinite V(G)).image _).to_subtype
                have _ : Finite E(G.contractEdges {f}) := by
                  rw [Graph.edgeSet_contractEdges]
                  exact ((Set.toFinite E(G)).sdiff).to_subtype
                obtain ⟨D, hGs, hVs⟩ := exists_simplify_threeConn (G.contractEdges {f})
                  hGc_props.1 hGc_props.2.1 hGc_props.2.2
                have _ : Finite V((G.contractEdges {f}).deleteEdges D) := by
                  rw [hVs]; infer_instance
                have _ : Finite E((G.contractEdges {f}).deleteEdges D) :=
                  ((Set.toFinite E(G.contractEdges {f})).subset
                    Graph.deleteEdges_le.edgeSet_mono).to_subtype
                let S' := contractGraftSet G S f u v
                have hS'props := contractGraftSet_props hSsub ((Set.toFinite V(G)).subset hSsub)
                  huv hne
                have hS'4 : 4 ≤ S'.ncard := by
                  by_cases hboth : u ∈ S ∧ v ∈ S
                  · rw [hS'props.2.1 hboth]
                    rcases hgood with hnot | h6
                    · exact (hnot hboth).elim
                    · omega
                  · rw [hS'props.2.2.1 hboth]; exact hS4
                have hVs_lt : V((G.contractEdges {f}).deleteEdges D).ncard < n := by
                  rw [hVs, Graph.vertexSet_contractEdges]
                  have hVfin := Set.toFinite V(G)
                  let π := G.contractProj {f}
                  have hsub : π '' V(G) = π '' (V(G) \ {v}) := by
                    ext q; constructor
                    · rintro ⟨x, hxV, rfl⟩
                      by_cases hxv : x = v
                      · subst hxv
                        exact ⟨u, ⟨huv.left_mem, hne⟩,
                          (contractProj_singleton_eq_iff huv huv.left_mem).mpr
                            (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
                      · exact ⟨x, ⟨hxV, hxv⟩, rfl⟩
                    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩
                  rw [hsub]
                  have hle := Set.ncard_image_le (hVfin.sdiff (t := {v})) (f := π)
                  have hc := Set.ncard_sdiff_singleton_add_one huv.right_mem hVfin
                  omega
                have hminor : graftMatroid ((G.contractEdges {f}).deleteEdges D) S' ≤m
                    graftMatroid G S := by
                  rw [← graftMatroid_delete_image, ← graftMatroid_contract_some G hSsub huv hne]
                  exact (graftMatroid G S).contract_delete_isMinor {some f} (some '' D)
                rcases ihV V((G.contractEdges {f}).deleteEdges D).ncard hVs_lt
                    ((G.contractEdges {f}).deleteEdges D) rfl hGs (hVs ▸ hS'props.1)
                    (hS'props.2.2.2 hSeven) hS'4 with ⟨M', hM', hI⟩ | ⟨M', hM', hI⟩
                · exact Or.inl ⟨M', hM'.trans hminor, hI⟩
                · exact Or.inr ⟨M', hM'.trans hminor, hI⟩
              · push Not at hex
                obtain ⟨f₀, hf₀⟩ := hG.exists_isContractibleEdge hV5
                obtain ⟨u₀, v₀, hu₀v₀⟩ := G.exists_isLink_of_mem_edgeSet hf₀.1
                have hlt6 : S.ncard < 6 := (hex f₀ u₀ v₀ hu₀v₀ hf₀).2
                have hS4_eq : S.ncard = 4 := by obtain ⟨k, hk⟩ := hSeven; omega
                have hcon : ∀ e u v, G.IsLink e u v → G.IsContractibleEdge e → u ∈ S ∧ v ∈ S :=
                  fun e u v huv hc ↦ (hex e u v huv hc).1
                obtain ⟨hV5_eq, hU4⟩ :=
                  ncard_vertexSet_eq_five_of_all_contractible_in_S hGmin hV5 hSsub hS4_eq hcon
                exact Or.inr ⟨graftMatroid G S, IsMinor.refl,
                  graftMatroid_iso_bondK33_of_ncard_five G hGmin hV5_eq hSsub hS4_eq hU4⟩
      intro S; exact hmin E(G).ncard G rfl hVn hG
  exact hmain V(G).ncard G rfl hG hSsub hSeven hS4

end GraftInduction

/-! ### 2. Case A of Gerards's Excluded-Minor Proof -/

section CaseA

private lemma exists_isMinor_isIso_of_isIso {α β γ : Type*} {M : Matroid α} {N : Matroid β}
    {P : Matroid γ} (hMN : M.IsIso N) (hNP : ∃ N', N' ≤m N ∧ N'.IsIso P) :
    ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso P := by
  obtain ⟨e⟩ := hMN; obtain ⟨N', hN', hIso⟩ := hNP
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hN'.exists_eq_contract_delete_disjoint
  let eC := e.symm.contract hC
  have hD' : D ⊆ (N ／ C).E := by rw [contract_ground]; exact subset_sdiff.mpr ⟨hD, hCD.symm⟩
  exact ⟨M ／ e.symm.image C ＼ eC.image D, contract_delete_isMinor _ _ _,
    ⟨(eC.delete hD').symm.trans hIso.some⟩⟩

private lemma finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (w : V) : Module.finrank (ZMod 2) (span (ZMod 2) ({w} : Set V)) ≤ 1 := by
  by_cases hw : w = 0
  · subst hw; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hw]

private lemma cycleMatroid_tutteConn_eq_finrank_inf {α β : Type*} (G : Graph α β)
    [Finite E(G)] {X : Set β} (hX : X ⊆ E(G)) :
    G.cycleMatroid.tutteConn X =
      Module.finrank (ZMod 2)
        ↥((span (ZMod 2) (graphIncVec G '' X)) ⊓
          (span (ZMod 2) (graphIncVec G '' (E(G) \ X)))) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have _ : G.cycleMatroid.Finite := ⟨by rw [Graph.cycleMatroid_ground]; exact hEfin⟩
  have h1 := G.cycleMatroid.tutteConn_add_rank X
  rw [Graph.cycleMatroid_ground] at h1
  have hEq := cycleMatroid_eq_vectorMatroid_zmod_two G
  have _ : Module.Finite (ZMod 2) (span (ZMod 2) (graphIncVec G '' (X ∩ E(G)))) :=
    Module.Finite.span_of_finite (ZMod 2) ((hEfin.subset inter_subset_right).image _)
  have _ : Module.Finite (ZMod 2) (span (ZMod 2) (graphIncVec G '' ((E(G) \ X) ∩ E(G)))) :=
    Module.Finite.span_of_finite (ZMod 2) ((hEfin.subset inter_subset_right).image _)
  have _ : Module.Finite (ZMod 2) (span (ZMod 2) (graphIncVec G '' E(G))) :=
    Module.Finite.span_of_finite (ZMod 2) (hEfin.image _)
  have hrkX : G.cycleMatroid.rk X =
      Module.finrank (ZMod 2) (span (ZMod 2) (graphIncVec G '' X)) := by
    rw [hEq, vectorMatroid_rk_eq_finrank, inter_eq_left.mpr hX]
  have hrkY : G.cycleMatroid.rk (E(G) \ X) =
      Module.finrank (ZMod 2) (span (ZMod 2) (graphIncVec G '' (E(G) \ X))) := by
    rw [hEq, vectorMatroid_rk_eq_finrank, inter_eq_left.mpr sdiff_subset]
  have hrkE : G.cycleMatroid.rank =
      Module.finrank (ZMod 2) (span (ZMod 2) (graphIncVec G '' E(G))) := by
    rw [hEq, vectorMatroid_rank_eq_finrank]
  have hsup : span (ZMod 2) (graphIncVec G '' X) ⊔ span (ZMod 2) (graphIncVec G '' (E(G) \ X)) =
      span (ZMod 2) (graphIncVec G '' E(G)) := by
    rw [← Submodule.span_union, ← Set.image_union, Set.union_sdiff_cancel hX]
  have hfinX : Module.Finite (ZMod 2) (span (ZMod 2) (graphIncVec G '' X)) :=
    Module.Finite.span_of_finite (ZMod 2) ((hEfin.subset hX).image _)
  have hfinY : Module.Finite (ZMod 2) (span (ZMod 2) (graphIncVec G '' (E(G) \ X))) :=
    Module.Finite.span_of_finite (ZMod 2) (hEfin.sdiff.image _)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (span (ZMod 2) (graphIncVec G '' X)) (span (ZMod 2) (graphIncVec G '' (E(G) \ X)))
  rw [hsup, ← hrkE, ← hrkX, ← hrkY] at hmod
  omega

private lemma mem_span_graphIncVec_zero_of_notMem {α β : Type*} {G : Graph α β}
    {X : Set β} {S : Set α}
    (hS : ∀ e ∈ X, ∀ u w, G.IsLink e u w → u ∈ S ∧ w ∈ S)
    {g : α → ZMod 2} (hg : g ∈ span (ZMod 2) (graphIncVec G '' X))
    {v : α} (hv : v ∉ S) : g v = 0 := by
  refine Submodule.span_induction (p := fun f _ ↦ f v = 0) ?_ rfl
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun c _ _ h1 ↦ by simp [h1]) hg
  rintro _ ⟨e, heX, rfl⟩
  by_cases heE : e ∈ E(G)
  · obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet heE
    obtain ⟨huS, hwS⟩ := hS e heX u w huw
    rw [graphIncVec_of_isLink huw]
    have hvu : v ≠ u := fun h ↦ hv (h ▸ huS)
    have hvw : v ≠ w := fun h ↦ hv (h ▸ hwS)
    simp [hvu, hvw]
  · exact graphIncVec_of_notMem heE v

private lemma mem_span_graphIncVec_sum_zero {α β : Type*} {G : Graph α β} [Finite V(G)]
    {X : Set β} {g : α → ZMod 2} (hg : g ∈ span (ZMod 2) (graphIncVec G '' X)) :
    ∑ v ∈ (Set.toFinite V(G)).toFinset, g v = 0 := by
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  refine Submodule.span_induction
    (p := fun f _ ↦ ∑ v ∈ (Set.toFinite V(G)).toFinset, f v = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, h1, h2, add_zero])
    (fun c _ _ h1 ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, h1, mul_zero]) hg
  rintro _ ⟨e, -, rfl⟩
  rw [← graphIncVec_sum_over_verts (G := G) e]
  exact Finset.sum_bij (fun v hv ↦ ⟨v, (Set.Finite.mem_toFinset _).mp hv⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.val, (Set.Finite.mem_toFinset _).mpr v.property, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma isThreeConnSimple_of_cycleMatroid_threeConnected {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hnoiso : ∀ v ∈ V(G), ∃ e, G.Inc e v)
    (hV4 : 4 ≤ V(G).ncard) (h3G : G.cycleMatroid.ThreeConnected) :
    G.IsThreeConnSimple := by
  classical
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have _ : G.cycleMatroid.Finite := ⟨by rw [Graph.cycleMatroid_ground]; exact hEfin⟩
  have hconn : G.Connected := by
    obtain ⟨v₀, hv₀⟩ : V(G).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    refine Graph.connected_iff_forall_reachable.mpr ⟨⟨v₀, hv₀⟩, fun x y hx hy ↦ ?_⟩
    by_contra hnr
    let V₁ : Set α := {z ∈ V(G) | G.Reachable x z}
    have hx1 : x ∈ V₁ := ⟨hx, Graph.Reachable.refl hx⟩
    have hy2 : y ∉ V₁ := fun hy1 ↦ hnr hy1.2
    let X : Set β := {e ∈ E(G) | ∃ z ∈ V₁, G.Inc e z}
    have hXsub : X ⊆ E(G) := fun _ h ↦ h.1
    have hXne : X.Nonempty := by
      obtain ⟨e, he⟩ := hnoiso x hx; exact ⟨e, he.edge_mem, x, hx1, he⟩
    have hYne : (E(G) \ X).Nonempty := by
      obtain ⟨e, he⟩ := hnoiso y hy
      refine ⟨e, he.edge_mem, fun ⟨_, z, hz1, hze⟩ ↦ hy2 ⟨hy, ?_⟩⟩
      obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet he.edge_mem
      have hzy : G.Reachable z y := by
        rcases hze.eq_or_eq_of_isLink huw with rfl | rfl <;>
          rcases he.eq_or_eq_of_isLink huw with rfl | rfl
        · exact Graph.Reachable.refl huw.left_mem
        · exact huw.reachable
        · exact huw.symm.reachable
        · exact Graph.Reachable.refl huw.right_mem
      exact hz1.2.trans hzy
    have hinf_bot : (span (ZMod 2) (graphIncVec G '' X)) ⊓
        (span (ZMod 2) (graphIncVec G '' (E(G) \ X))) = ⊥ := by
      rw [eq_bot_iff]; intro g ⟨hgX, hgY⟩; rw [Submodule.mem_bot]; ext v
      by_cases hv : v ∈ V₁
      · exact mem_span_graphIncVec_zero_of_notMem (X := E(G) \ X) (S := V₁ᶜ) (fun e heY u w huw ↦
          ⟨fun hu1 ↦ heY.2 ⟨huw.edge_mem, u, hu1, huw.inc_left⟩,
           fun hw1 ↦ heY.2 ⟨huw.edge_mem, w, hw1, huw.inc_right⟩⟩) hgY (by simp [hv])
      · exact mem_span_graphIncVec_zero_of_notMem (S := V₁) (fun e heX u w huw ↦ by
          obtain ⟨_, z, hz1, hze⟩ := heX
          rcases hze.eq_or_eq_of_isLink huw with rfl | rfl
          · exact ⟨hz1, ⟨huw.right_mem, hz1.2.trans huw.reachable⟩⟩
          · exact ⟨⟨huw.left_mem, hz1.2.trans huw.symm.reachable⟩, hz1⟩) hgX hv
    have htc : G.cycleMatroid.tutteConn X = 0 := by
      rw [cycleMatroid_tutteConn_eq_finrank_inf G hXsub, hinf_bot, finrank_bot]
    exact (h3G X).1 ⟨le_rfl, by rw [Graph.cycleMatroid_ground]; exact hXsub,
      (Set.ncard_pos (hEfin.subset hXsub)).mpr hXne,
      by rw [Graph.cycleMatroid_ground]; exact (Set.ncard_pos hEfin.sdiff).mpr hYne,
      by omega⟩
  have hrk3 : 3 ≤ G.cycleMatroid.rank := by
    have h1 := G.cycleMatroid_rank_add_componentCount
    rw [Graph.componentCount_eq_one_iff.mpr hconn] at h1; omega
  have hE4 : 4 ≤ E(G).ncard := by
    have hle : G.cycleMatroid.rank ≤ E(G).ncard := by
      rw [← G.cycleMatroid.rk_ground, Graph.cycleMatroid_ground]
      exact G.cycleMatroid.rk_le_ncard hEfin
    by_contra hlt; have hE3 : E(G).ncard = 3 := by omega
    have hrk_eq : G.cycleMatroid.rank = 3 := by omega
    obtain ⟨e, heE⟩ : E(G).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have htc0 : G.cycleMatroid.tutteConn {e} = 0 := by
      have h1 := G.cycleMatroid.tutteConn_add_rank {e}
      rw [Graph.cycleMatroid_ground] at h1
      have h2 := G.cycleMatroid.rk_le_ncard (Set.finite_singleton e)
      have h3 := G.cycleMatroid.rk_le_ncard (hEfin.sdiff (t := {e}))
      have hc := Set.ncard_sdiff_singleton_add_one heE hEfin
      rw [Set.ncard_singleton] at h2; omega
    exact (h3G {e}).1 ⟨le_rfl,
      by rw [Graph.cycleMatroid_ground]; exact singleton_subset_iff.mpr heE,
      by rw [Set.ncard_singleton],
      by rw [Graph.cycleMatroid_ground]
         have := Set.ncard_sdiff_singleton_add_one heE hEfin; omega,
      by omega⟩
  have hloop : G.Loopless := ⟨fun e v hv ↦ by
    have h0 : graphIncVec G e = 0 := by
      ext w; rw [graphIncVec_of_isLink hv]
      by_cases hw : w = v
      · simp only [hw, ↓reduceIte, Pi.zero_apply]; decide
      · simp [hw]
    have _ : Module.Finite (ZMod 2) (span (ZMod 2) (graphIncVec G '' ({e} ∩ E(G)))) :=
      Module.Finite.span_of_finite (ZMod 2) ((hEfin.subset inter_subset_right).image _)
    have hrk0 : G.cycleMatroid.rk {e} = 0 := by
      rw [cycleMatroid_eq_vectorMatroid_zmod_two, vectorMatroid_rk_eq_finrank,
        inter_eq_left.mpr (singleton_subset_iff.mpr hv.edge_mem), image_singleton, h0,
        Submodule.span_zero_singleton, finrank_bot]
    have htc0 : G.cycleMatroid.tutteConn {e} ≤ 0 :=
      (G.cycleMatroid.tutteConn_le_rk {e}).trans hrk0.le
    exact (h3G {e}).1 ⟨le_rfl,
      by rw [Graph.cycleMatroid_ground]; exact singleton_subset_iff.mpr hv.edge_mem,
      by rw [Set.ncard_singleton],
      by rw [Graph.cycleMatroid_ground]
         have := Set.ncard_sdiff_singleton_add_one hv.edge_mem hEfin; omega,
      by omega⟩⟩
  have hsimp : G.Simple := Graph.Simple.mk (toLoopless := hloop) fun e₁ e₂ u v h₁ h₂ ↦ by
    by_contra hne
    have hvec : graphIncVec G e₁ = graphIncVec G e₂ := by
      ext w; rw [graphIncVec_of_isLink h₁, graphIncVec_of_isLink h₂]
    have hsub : ({e₁, e₂} : Set β) ⊆ E(G) := pair_subset h₁.edge_mem h₂.edge_mem
    have _ : Module.Finite (ZMod 2) (span (ZMod 2) (graphIncVec G '' ({e₁, e₂} ∩ E(G)))) :=
      Module.Finite.span_of_finite (ZMod 2) ((hEfin.subset inter_subset_right).image _)
    have hrk1 : G.cycleMatroid.rk {e₁, e₂} ≤ 1 := by
      rw [cycleMatroid_eq_vectorMatroid_zmod_two, vectorMatroid_rk_eq_finrank,
        inter_eq_left.mpr hsub, image_pair, hvec, pair_eq_singleton]
      exact finrank_span_singleton_le_one _
    have htc1 : G.cycleMatroid.tutteConn {e₁, e₂} ≤ 1 :=
      (G.cycleMatroid.tutteConn_le_rk {e₁, e₂}).trans hrk1
    have hc2 : ({e₁, e₂} : Set β).ncard = 2 := Set.ncard_pair hne
    have hcY : 2 ≤ (E(G) \ {e₁, e₂}).ncard := by
      have := Set.ncard_sdiff_add_ncard_of_subset hsub hEfin; omega
    exact (h3G {e₁, e₂}).2 ⟨by decide, by rw [Graph.cycleMatroid_ground]; exact hsub,
      by omega, by rw [Graph.cycleMatroid_ground]; exact hcY, by omega⟩
  have h3v : G.IsVertexConnected 3 := by
    refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun u v ↦ ?_⟩
    · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]; exact_mod_cast hV4
    · change G.IsVertexReachable 3 u v
      rw [Graph.isVertexReachable_iff]; intro T hT huT hvT
      by_contra hnr
      let A : Set α := {x ∈ V(G) \ T | (G.deleteVerts T).Reachable u.val x}
      let B : Set α := (V(G) \ T) \ A
      have huA : u.val ∈ A := ⟨⟨u.property, huT⟩, Graph.Reachable.refl (by simp [u.property, huT])⟩
      have hvB : v.val ∈ B := ⟨⟨v.property, hvT⟩, fun hvA ↦ hnr hvA.2⟩
      let X : Set β := {e ∈ E(G) | ∃ a ∈ A, G.Inc e a}
      let Y : Set β := E(G) \ X
      have hXsub : X ⊆ E(G) := fun _ h ↦ h.1
      have hXne : X.Nonempty := by
        obtain ⟨e, he⟩ := hnoiso u.val u.property; exact ⟨e, he.edge_mem, u.val, huA, he⟩
      have hYne : Y.Nonempty := by
        obtain ⟨e, he⟩ := hnoiso v.val v.property
        refine ⟨e, he.edge_mem, fun ⟨_, a, haA, hae⟩ ↦ hvB.2 ?_⟩
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he.edge_mem
        have hdel : (G.deleteVerts T).Reachable a v.val := by
          rcases hae.eq_or_eq_of_isLink hxy with rfl | rfl <;>
            rcases he.eq_or_eq_of_isLink hxy with rfl | rfl
          · exact Graph.Reachable.refl (by simp [haA.1.1, haA.1.2])
          · exact ((Graph.deleteVerts_isLink ..).mpr ⟨hxy, haA.1.2, hvT⟩).reachable
          · exact ((Graph.deleteVerts_isLink ..).mpr ⟨hxy.symm, haA.1.2, hvT⟩).reachable
          · exact Graph.Reachable.refl (by simp [haA.1.1, haA.1.2])
        exact ⟨⟨v.property, hvT⟩, haA.2.trans hdel⟩
      have hXends : ∀ e ∈ X, ∀ x y, G.IsLink e x y → x ∈ A ∪ T ∧ y ∈ A ∪ T := by
        intro e ⟨_, a, haA, hae⟩ x y hxy
        have hstep : ∀ w, G.IsLink e a w → w ∈ A ∪ T := fun w haw ↦ by
          by_cases hwT : w ∈ T
          · exact Or.inr hwT
          · exact Or.inl ⟨⟨haw.right_mem, hwT⟩,
              haA.2.trans ((Graph.deleteVerts_isLink ..).mpr ⟨haw, haA.1.2, hwT⟩).reachable⟩
        rcases hae.eq_or_eq_of_isLink hxy with rfl | rfl
        · exact ⟨Or.inl haA, hstep y hxy⟩
        · exact ⟨hstep x hxy.symm, Or.inl haA⟩
      have hYends : ∀ e ∈ Y, ∀ x y, G.IsLink e x y → x ∈ B ∪ T ∧ y ∈ B ∪ T := by
        intro e heY x y hxy
        have hxA : x ∉ A := fun hx ↦ heY.2 ⟨hxy.edge_mem, x, hx, hxy.inc_left⟩
        have hyA : y ∉ A := fun hy ↦ heY.2 ⟨hxy.edge_mem, y, hy, hxy.inc_right⟩
        refine ⟨?_, ?_⟩
        · by_cases hxT : x ∈ T
          · exact Or.inr hxT
          · exact Or.inl ⟨⟨hxy.left_mem, hxT⟩, hxA⟩
        · by_cases hyT : y ∈ T
          · exact Or.inr hyT
          · exact Or.inl ⟨⟨hxy.right_mem, hyT⟩, hyA⟩
      have hX1 : 1 ≤ X.ncard := (Set.ncard_pos (hEfin.subset hXsub)).mpr hXne
      have hY1 : 1 ≤ Y.ncard := (Set.ncard_pos hEfin.sdiff).mpr hYne
      have hXge2 : 2 ≤ X.ncard := by
        by_contra hlt; obtain ⟨e, hXeq⟩ := Set.ncard_eq_one.mp (by omega : X.ncard = 1)
        have heX : e ∈ X := hXeq.symm ▸ mem_singleton e
        obtain ⟨a, haA, hae⟩ := heX.2
        have hau : graphIncVec G e a = 1 := by
          obtain ⟨w, haw⟩ := hae; rw [graphIncVec_of_isLink haw]
          have hne : a ≠ w := haw.ne; simp [hne]
        have hinf : (span (ZMod 2) (graphIncVec G '' X)) ⊓
            (span (ZMod 2) (graphIncVec G '' Y)) = ⊥ := by
          rw [eq_bot_iff]; intro g ⟨hgX, hgY⟩; rw [Submodule.mem_bot]
          have hgX' : g ∈ span (ZMod 2) ({graphIncVec G e} : Set (α → ZMod 2)) := by
            simpa [hXeq] using hgX
          rw [Submodule.mem_span_singleton] at hgX'
          obtain ⟨c, rfl⟩ := hgX'
          have ha0 : (c • graphIncVec G e) a = 0 :=
            mem_span_graphIncVec_zero_of_notMem hYends hgY
              fun h ↦ h.elim (fun hb ↦ hb.2 haA) haA.1.2
          simp only [Pi.smul_apply, smul_eq_mul, hau, mul_one] at ha0
          rw [ha0, zero_smul]
        have htc0 : G.cycleMatroid.tutteConn X = 0 := by
          rw [cycleMatroid_tutteConn_eq_finrank_inf G hXsub, hinf, finrank_bot]
        exact (h3G X).1 ⟨le_rfl, by rw [Graph.cycleMatroid_ground]; exact hXsub, hX1,
          by rw [Graph.cycleMatroid_ground]; exact hY1, by omega⟩
      have hYge2 : 2 ≤ Y.ncard := by
        by_contra hlt; obtain ⟨e, hYeq⟩ := Set.ncard_eq_one.mp (by omega : Y.ncard = 1)
        obtain ⟨e', he'v⟩ := hnoiso v.val v.property
        have he'Y : e' ∈ Y := ⟨he'v.edge_mem, fun he'X ↦ by
          obtain ⟨w, hvw⟩ := he'v
          rcases (hXends e' he'X v.val w hvw).1 with hvA | hvT'
          · exact hvB.2 hvA
          · exact hvT hvT'⟩
        have heq_e : e' = e := mem_singleton_iff.mp (hYeq ▸ he'Y)
        have hve : G.Inc e v.val := heq_e ▸ he'v
        have hvu : graphIncVec G e v.val = 1 := by
          obtain ⟨w, hvw⟩ := hve; rw [graphIncVec_of_isLink hvw]
          have hne : v.val ≠ w := hvw.ne; simp [hne]
        have hinf : (span (ZMod 2) (graphIncVec G '' X)) ⊓
            (span (ZMod 2) (graphIncVec G '' Y)) = ⊥ := by
          rw [eq_bot_iff]; intro g ⟨hgX, hgY⟩; rw [Submodule.mem_bot]
          have hgY' : g ∈ span (ZMod 2) ({graphIncVec G e} : Set (α → ZMod 2)) := by
            simpa [hYeq] using hgY
          rw [Submodule.mem_span_singleton] at hgY'
          obtain ⟨c, rfl⟩ := hgY'
          have hv0 : (c • graphIncVec G e) v.val = 0 :=
            mem_span_graphIncVec_zero_of_notMem hXends hgX fun h ↦ h.elim hvB.2 hvT
          simp only [Pi.smul_apply, smul_eq_mul, hvu, mul_one] at hv0
          rw [hv0, zero_smul]
        have htc0 : G.cycleMatroid.tutteConn X = 0 := by
          rw [cycleMatroid_tutteConn_eq_finrank_inf G hXsub, hinf, finrank_bot]
        exact (h3G X).1 ⟨le_rfl, by rw [Graph.cycleMatroid_ground]; exact hXsub, hX1,
          by rw [Graph.cycleMatroid_ground]; exact hY1, by omega⟩
      have hsuppT : ∀ g ∈ (span (ZMod 2) (graphIncVec G '' X)) ⊓
          (span (ZMod 2) (graphIncVec G '' Y)), ∀ z, z ∉ T ∩ V(G) → g z = 0 := by
        intro g ⟨hgX, hgY⟩ z hz
        by_cases hzT : z ∈ T
        · have hzV : z ∉ V(G) := fun h ↦ hz ⟨hzT, h⟩
          exact mem_span_graphIncVec_zero_of_notMem (S := V(G))
            (fun _ _ _ _ h ↦ ⟨h.left_mem, h.right_mem⟩) hgX hzV
        · by_cases hzA : z ∈ A
          · exact mem_span_graphIncVec_zero_of_notMem hYends hgY fun h ↦
              h.elim (fun hb ↦ hb.2 hzA) hzT
          · exact mem_span_graphIncVec_zero_of_notMem hXends hgX fun h ↦ h.elim hzA hzT
      have hTV_card : (T ∩ V(G)).ncard ≤ 2 := by
        have hle : (T ∩ V(G)).ncard ≤ T.ncard := by
          by_cases hTf : T.Finite
          · exact Set.ncard_le_ncard inter_subset_left hTf
          · have hinf : T.encard = ⊤ := Set.encard_eq_top_iff.mpr hTf
            rw [hinf] at hT; exact absurd hT (by simp)
        have hTlt : T.ncard < 3 := by
          by_cases hTf : T.Finite
          · rw [← hTf.cast_ncard_eq] at hT; exact_mod_cast hT
          · rw [Set.encard_eq_top_iff.mpr hTf] at hT; exact absurd hT (by simp)
        omega
      by_cases hTV2 : (T ∩ V(G)).ncard = 2
      · obtain ⟨t₁, t₂, ht12, hTeq⟩ := Set.ncard_eq_two.mp hTV2
        let wT : α → ZMod 2 := fun z ↦ if z = t₁ ∨ z = t₂ then 1 else 0
        have hle_span : (span (ZMod 2) (graphIncVec G '' X)) ⊓
            (span (ZMod 2) (graphIncVec G '' Y)) ≤ span (ZMod 2) {wT} := by
          intro g hg; rw [Submodule.mem_span_singleton]
          refine ⟨g t₁, funext fun z ↦ ?_⟩
          have hsum := mem_span_graphIncVec_sum_zero hg.1
          have ht1V : t₁ ∈ V(G) := (hTeq.symm ▸ mem_insert t₁ {t₂} : t₁ ∈ T ∩ V(G)).2
          have ht2V : t₂ ∈ V(G) :=
            (hTeq.symm ▸ mem_insert_of_mem t₁ (mem_singleton t₂) : t₂ ∈ T ∩ V(G)).2
          have hsum2 : g t₁ + g t₂ = 0 := by
            rw [← hsum]
            have hsub : ({t₁, t₂} : Finset α) ⊆ hVfin.toFinset := by
              intro a ha; rw [Set.Finite.mem_toFinset]
              rcases Finset.mem_insert.mp ha with rfl | ha
              · exact ht1V
              · exact Finset.mem_singleton.mp ha ▸ ht2V
            rw [← Finset.sum_subset hsub]
            · simp [ht12]
            · intro a _ ha
              apply hsuppT g hg a; rw [hTeq]
              rintro (rfl | rfl)
              · exact ha (Finset.mem_insert_self _ _)
              · exact ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hgt12 : g t₁ = g t₂ :=
            (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hsum2
          simp only [Pi.smul_apply, smul_eq_mul, wT]
          by_cases hz1 : z = t₁
          · simp [hz1]
          · by_cases hz2 : z = t₂
            · simp [hz2, hgt12]
            · simp only [hz1, hz2, or_self, ↓reduceIte, mul_zero]
              exact (hsuppT g hg z (by rw [hTeq]; simp [hz1, hz2])).symm
        have htc1 : G.cycleMatroid.tutteConn X ≤ 1 := by
          rw [cycleMatroid_tutteConn_eq_finrank_inf G hXsub]
          exact (Submodule.finrank_mono hle_span).trans (finrank_span_singleton_le_one wT)
        exact (h3G X).2 ⟨by decide, by rw [Graph.cycleMatroid_ground]; exact hXsub,
          hXge2, by rw [Graph.cycleMatroid_ground]; exact hYge2, by omega⟩
      · have hinf_bot : (span (ZMod 2) (graphIncVec G '' X)) ⊓
            (span (ZMod 2) (graphIncVec G '' Y)) = ⊥ := by
          rw [eq_bot_iff]; intro g hg; rw [Submodule.mem_bot]
          by_cases hTV0 : (T ∩ V(G)).ncard = 0
          · have hTe : T ∩ V(G) = ∅ :=
              (Set.ncard_eq_zero (hVfin.subset inter_subset_right)).mp hTV0
            ext z; exact hsuppT g hg z (by rw [hTe]; exact notMem_empty z)
          · obtain ⟨t₁, hTeq⟩ := Set.ncard_eq_one.mp (by omega : (T ∩ V(G)).ncard = 1)
            have ht1V : t₁ ∈ V(G) := (hTeq.symm ▸ mem_singleton t₁ : t₁ ∈ T ∩ V(G)).2
            have hgt1 : g t₁ = 0 := by
              have hsum := mem_span_graphIncVec_sum_zero hg.1
              rw [← hsum, ← Finset.sum_singleton g t₁]
              exact Finset.sum_subset
                (Finset.singleton_subset_iff.mpr ((Set.Finite.mem_toFinset _).mpr ht1V))
                fun a _ ha ↦ hsuppT g hg a (by rw [hTeq]; exact Finset.notMem_singleton.mp ha)
            ext z
            by_cases hz : z = t₁
            · exact hz ▸ hgt1
            · exact hsuppT g hg z (by rw [hTeq]; exact hz)
        have htc0 : G.cycleMatroid.tutteConn X = 0 := by
          rw [cycleMatroid_tutteConn_eq_finrank_inf G hXsub, hinf_bot, finrank_bot]
        exact (h3G X).1 ⟨le_rfl, by rw [Graph.cycleMatroid_ground]; exact hXsub, hX1,
          by rw [Graph.cycleMatroid_ground]; exact hY1, by omega⟩
  exact ⟨hsimp, hV4, h3v⟩

/-- **Case A of Gerards's Excluded-Minor Proof**: every finite `3`-connected non-graphic binary
matroid `M` admitting an element `e₀ ∈ M.E` whose deletion `M ＼ {e₀}` is `3`-connected and graphic
contains a minor isomorphic to the Fano matroid $F_7$ or the bond matroid $M^*(K_{3,3})$. -/
theorem exists_fano_or_bondK33_of_delete_threeConnected_graphic {α : Type u} {M : Matroid α}
    [M.Finite] (hbin : M.IsBinary) (h3 : M.ThreeConnected) (hng : ¬ M.IsGraphic)
    {e₀ : α} (he₀ : e₀ ∈ M.E) (h3del : (M ＼ {e₀}).ThreeConnected)
    (hgr : (M ＼ {e₀}).IsGraphic) :
    (∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso fanoMatroid) ∨
      (∃ M' : Matroid α, M' ≤m M ∧
        M'.IsIso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid✶) := by
  obtain ⟨G, _, _, S, hnoiso, hG_cyc, hSsub, hSeven, hS4, hM_iso⟩ :=
    exists_graftMatroid_isIso_of_delete_graphic hbin h3 hng he₀ hgr
  have hV4 : 4 ≤ V(G).ncard := hS4.trans (Set.ncard_le_ncard hSsub (Set.toFinite V(G)))
  have hG3 : G.IsThreeConnSimple :=
    isThreeConnSimple_of_cycleMatroid_threeConnected G hnoiso hV4 (hG_cyc ▸ h3del)
  rcases exists_fano_or_bondK33_of_graftMatroid G hG3 hSsub hSeven hS4 with hF7 | hK33
  · exact Or.inl (exists_isMinor_isIso_of_isIso hM_iso hF7)
  · exact Or.inr (exists_isMinor_isIso_of_isIso hM_iso hK33)

end CaseA

end Matroid
