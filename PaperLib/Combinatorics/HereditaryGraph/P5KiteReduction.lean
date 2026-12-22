module

public import PaperLib.Combinatorics.HereditaryGraph.P5Kite

import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.P5KiteCycle
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.P5KiteCobipartite
import PaperLib.Combinatorics.SimpleGraph.KonigEgervary
import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import PaperLib.Combinatorics.StructuralDecomposition.Modular
import PaperLib.Combinatorics.StructuralDecomposition.ModularDecomposition

/-!
# Brause–Geißer $\chi$-Binding Reduction for $(P_5, \mathrm{kite})$-Free Graphs

This module develops base cases, sharpness witnesses, and the complete constructive proof (under
standard Lean axioms) of the **Brause–Geißer $\chi$-binding reduction theorem** (2021) on Mathlib
`SimpleGraph` carriers:

1. **Base cases and sharpness witnesses**:
   - `PaperLib.SimpleGraph.colorable_one_of_cliqueFree_two`: every finite `(P_5, kite, K_2)`-free
     graph is `1`-colorable.
   - `PaperLib.SimpleGraph.p5KiteGraphClass_twoK2Graph`: `twoK2Graph` belongs to `p5KiteGraphClass`
     while lying strictly outside `reducedP5KiteGraphClass`, showing that `(P_5, kite)`-freeness
     is strictly broader than `(2K_2, K_3 + K_1, C_5 + K_1)`-freeness.
   - `PaperLib.SimpleGraph.not_isChiBindingFunction_reducedP5Kite_id`: `(cycleGraph 5)` is
     `(2K_2, K_3 + K_1, C_5 + K_1)`-free with `ω = 2 < 3 = χ`, refuting the identity function `id`
     as a $\chi$-binding function on either class.
2. **Brause–Geißer $\chi$-binding reduction theorem and corollaries**:
   - `PaperLib.SimpleGraph.isChiBindingFunction_p5Kite_of_reducedP5Kite`: every $\chi$-binding
     function `f` for the class `reducedP5KiteGraphClass` of `(2K_2, K_3 + K_1, C_5 + K_1)`-free
     graphs is also a $\chi$-binding function for the class `p5KiteGraphClass` of
     `(P_5, kite)`-free graphs (Brause–Geißer, *On graphs without an induced path on 5 vertices
     and without an induced dart or kite*, Extended Abstracts of EUROCOMB 2021, *Trends in
     Mathematics* 14 (2021), 311–317).
   - `PaperLib.SimpleGraph.colorable_of_p5KiteGraphClass_of_chiBindingFunction` and
     `PaperLib.SimpleGraph.chromaticNumber_le_of_p5KiteGraphClass_of_chiBindingFunction`: direct
     universe-polymorphic elimination for finite `(P_5, kite)`-free graphs.

## Main declarations

- `PaperLib.SimpleGraph.colorable_one_of_cliqueFree_two`
- `PaperLib.SimpleGraph.p5KiteGraphClass_twoK2Graph`
- `PaperLib.SimpleGraph.not_reducedP5KiteGraphClass_twoK2Graph`
- `PaperLib.SimpleGraph.not_isChiBindingFunction_reducedP5Kite_id`
- `PaperLib.SimpleGraph.isChiBindingFunction_p5Kite_of_reducedP5Kite`
- `PaperLib.SimpleGraph.colorable_of_p5KiteGraphClass_of_chiBindingFunction`,
  `PaperLib.SimpleGraph.chromaticNumber_le_of_p5KiteGraphClass_of_chiBindingFunction`

## References

- C. Brause and M. Geißer, *On graphs without an induced path on 5 vertices and without an
  induced dart or kite*, Extended Abstracts of EUROCOMB 2021, *Trends in Mathematics* **14**,
  Birkhäuser (2021), 311–317, doi:10.1007/978-3-030-83823-2_49.
* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Base Cases and Sharpness Witnesses (under standard Lean axioms) -/

section BaseAndSharpness

variable {V : Type*}

/-- Base case (under standard Lean axioms): every `K_2`-free graph is edgeless and hence
`1`-colorable. -/
theorem colorable_one_of_cliqueFree_two {G : SimpleGraph V} (hK2 : G.CliqueFree 2) :
    G.Colorable 1 := by
  classical
  refine ⟨Coloring.mk (fun _ ↦ 0) ?_⟩
  intro u v huv _
  refine hK2 {u, v} ⟨?_, by simp [Finset.card_pair (G.ne_of_adj huv)]⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact huv
  · exact huv.symm
  · exact absurd rfl hab

/-- `twoK2Graph` is `(P_5, kite)`-free (witnessing strict inclusion
`reducedP5KiteGraphClass ⊂ p5KiteGraphClass`). -/
theorem p5KiteGraphClass_twoK2Graph : p5KiteGraphClass twoK2Graph := by
  refine ⟨?_, ?_⟩
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hcard : Fintype.card (Fin 5) ≤ Fintype.card (Fin 2 ⊕ Fin 2) :=
      Fintype.card_le_of_injective f f.injective
    simp at hcard
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hcard : Fintype.card (Fin 5) ≤ Fintype.card (Fin 2 ⊕ Fin 2) :=
      Fintype.card_le_of_injective f f.injective
    simp at hcard

/-- `twoK2Graph` does not belong to `reducedP5KiteGraphClass`. -/
theorem not_reducedP5KiteGraphClass_twoK2Graph : ¬ reducedP5KiteGraphClass twoK2Graph :=
  fun ⟨h2K2, _⟩ ↦ (isInducedSubgraphFree_iff _ _).mp h2K2 |>.false Embedding.refl

/-- Sharpness witness (under standard Lean axioms): the identity function `id` is not a
$\chi$-binding function for `reducedP5KiteGraphClass` (witnessed by `cycleGraph 5`, which is
`(2K_2, K_3 + K_1, C_5 + K_1)`-free with `ω(C_5) = 2 < 3 = χ(C_5)`). -/
theorem not_isChiBindingFunction_reducedP5Kite_id :
    ¬ IsChiBindingFunction reducedP5KiteGraphClass id := by
  intro h
  have hC5_mem : reducedP5KiteGraphClass (cycleGraph 5) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [isInducedSubgraphFree_iff]
      exact isEmpty_twoK2Graph_embedding_cycleGraph_five
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun f ↦ ?_⟩
      have h01 : (cycleGraph 5).Adj (f (.inl 0)) (f (.inl 1)) := f.map_rel_iff.mpr (by decide)
      have h02 : (cycleGraph 5).Adj (f (.inl 0)) (f (.inl 2)) := f.map_rel_iff.mpr (by decide)
      have h12 : (cycleGraph 5).Adj (f (.inl 1)) (f (.inl 2)) := f.map_rel_iff.mpr (by decide)
      have hn : ∀ a b c : Fin 5, (cycleGraph 5).Adj a b → (cycleGraph 5).Adj a c →
          ¬ (cycleGraph 5).Adj b c := by decide
      exact hn _ _ _ h01 h02 h12
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun f ↦ ?_⟩
      have hcard : Fintype.card (Fin 5 ⊕ Fin 1) ≤ Fintype.card (Fin 5) :=
        Fintype.card_le_of_injective f f.injective
      simp at hcard
  have hcol := h.colorable hC5_mem
  have hω : (cycleGraph 5).cliqueNum = 2 := cliqueNum_cycleGraph_five
  rw [hω] at hcol
  rcases hcol with ⟨c⟩
  have hn : ∀ c0 c1 c2 c3 c4 : Fin 2,
      c0 = c1 ∨ c1 = c2 ∨ c2 = c3 ∨ c3 = c4 ∨ c4 = c0 := by decide
  rcases hn (c 0) (c 1) (c 2) (c 3) (c 4) with h01 | h12 | h23 | h34 | h40
  · exact c.valid (by decide : (cycleGraph 5).Adj 0 1) h01
  · exact c.valid (by decide : (cycleGraph 5).Adj 1 2) h12
  · exact c.valid (by decide : (cycleGraph 5).Adj 2 3) h23
  · exact c.valid (by decide : (cycleGraph 5).Adj 3 4) h34
  · exact c.valid (by decide : (cycleGraph 5).Adj 4 0) h40

end BaseAndSharpness

/-! ### 2. Co-Bipartite Perfection and Base Graph Helpers -/

section CobipartiteAndBase

private lemma isInducedSubgraphFree_top_of_exists_not_adj {α W : Type*} {F : SimpleGraph W}
    (h : ∃ u v : W, u ≠ v ∧ ¬ F.Adj u v) :
    (⊤ : SimpleGraph α).IsInducedSubgraphFree F := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨u, v, huv, hna⟩ := h
  exact hna (f.map_rel_iff.mp (by simpa using f.injective.ne huv))

private lemma reducedP5KiteGraphClass_top (k : ℕ) :
    reducedP5KiteGraphClass (⊤ : SimpleGraph (Fin k)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact isInducedSubgraphFree_top_of_exists_not_adj ⟨.inl 0, .inr 0, by decide, by decide⟩
  · exact isInducedSubgraphFree_top_of_exists_not_adj ⟨.inl 0, .inr 0, by decide, by decide⟩
  · exact isInducedSubgraphFree_top_of_exists_not_adj
      ⟨.inl 0, .inr 0, by decide, not_c5PlusK1Graph_adj_inl_inr 0 0⟩

private lemma chromaticNumber_eq_cliqueNum_of_isBipartite_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} (hB : Gᶜ.IsBipartite) :
    G.chromaticNumber = G.cliqueNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨M, S, hM, hS, hcard⟩ := hB.exists_isMatching_isVertexCover_card_eq
  let Mverts : Finset V := M.verts.toFinset
  have h2m : 2 * M.edgeSet.ncard = Mverts.card := by
    rw [hM.two_mul_ncard_edgeSet_eq_ncard_verts, Set.ncard_eq_toFinset_card']
  have hm_edge : M.edgeSet.ncard = M.edgeFinset.card := M.ncard_edgeSet_eq_card_edgeFinset
  have hle_n : Mverts.card ≤ Fintype.card V := Finset.card_le_univ Mverts
  have hcol_card :
      Fintype.card (↥M.edgeFinset ⊕ ↥(Finset.univ \ Mverts)) =
        Fintype.card V - M.edgeSet.ncard := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, ← hm_edge]
    omega
  have hcol : G.Colorable (Fintype.card V - M.edgeSet.ncard) := by
    let col : V → ↥M.edgeFinset ⊕ ↥(Finset.univ \ Mverts) := fun v ↦
      if hv : v ∈ M.verts then
        let w := (hM hv).choose
        let hw : M.Adj v w := (hM hv).choose_spec.1
        Sum.inl ⟨s(v, w), M.mem_edgeFinset.mpr hw⟩
      else
        Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa [Mverts] using hv⟩⟩
    have hvalid : ∀ ⦃u v : V⦄, G.Adj u v → col u ≠ col v := by
      intro u v huv heq
      by_cases hu : u ∈ M.verts <;> by_cases hv : v ∈ M.verts
      · simp only [col, hu, hv, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
        have huw : M.Adj u (hM hu).choose := (hM hu).choose_spec.1
        have hv_mem : v ∈ s(u, (hM hu).choose) := by
          rw [heq]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · exact G.ne_of_adj huv rfl
        · exact (M.adj_sub huw).2 huv
      · simp [col, hu, hv] at heq
      · simp [col, hu, hv] at heq
      · simp only [col, hu, hv, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at heq
        exact G.ne_of_adj huv heq
    let α := ↥M.edgeFinset ⊕ ↥(Finset.univ \ Mverts)
    let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    have hcolC : G.Colorable (Fintype.card α) :=
      ⟨Coloring.mk (fun v ↦ eα (col v)) fun huv ↦ eα.injective.ne (hvalid huv)⟩
    rw [hcol_card] at hcolC
    exact hcolC
  have hclique : Fintype.card V - M.edgeSet.ncard ≤ G.cliqueNum := by
    let T : Finset V := Finset.univ \ S
    have hT : G.IsClique (T : Set V) := by
      intro u hu v hv hne
      rw [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff] at hu hv
      by_contra hna
      have hadjC : Gᶜ.Adj u v := ⟨hne, hna⟩
      exact (hS hadjC).elim hu.2 hv.2
    have hcardT : T.card = Fintype.card V - M.edgeSet.ncard := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
    exact hcardT ▸ hT.card_le_cliqueNum
  have hle1 : G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) :=
    hcol.chromaticNumber_le.trans (Nat.cast_le.mpr hclique)
  exact le_antisymm hle1 G.cliqueNum_le_chromaticNumber

end CobipartiteAndBase

/-! ### 3. Modular Decomposition, Clique Separators, and Minimal Counterexamples -/

section ModularAndCliqueSep

private lemma chromaticNumber_induce_le {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).chromaticNumber ≤ G.chromaticNumber := by
  by_cases htop : G.chromaticNumber = ⊤
  · simp [htop]
  · have hc : G.Colorable G.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top htop
    exact (hc.induce S).chromaticNumber_le.trans (ENat.natCast_toNat htop).le

private lemma exists_pathGraph_four_embedding_of_not_isSimplicial {I : Type*}
    {Q : SimpleGraph I} (hQ : Q.IsPrimeGraph)
    {i : I} (hns : ¬ Q.IsSimplicial i) :
    ∃ p : pathGraph 4 ↪g Q, p 1 = i := by
  classical
  rw [isSimplicial_iff] at hns
  unfold IsClique Set.Pairwise at hns
  push Not at hns
  obtain ⟨a, ha, b, hb, hab, hnab⟩ := hns
  let N := Q.neighborSet i
  let c₀ : (Qᶜ.induce N).ConnectedComponent := (Qᶜ.induce N).connectedComponentMk ⟨a, ha⟩
  let C : Set N := c₀.supp
  let M : Set I := Subtype.val '' C
  have haC : (⟨a, ha⟩ : N) ∈ C := by simp [C, c₀]
  have hbC : (⟨b, hb⟩ : N) ∈ C := by
    have hba_ne : b ≠ a := hab.symm
    have hadj : (Qᶜ.induce N).Adj ⟨b, hb⟩ ⟨a, ha⟩ := ⟨hba_ne, fun h ↦ hnab h.symm⟩
    have hcomp : (Qᶜ.induce N).connectedComponentMk ⟨b, hb⟩ = c₀ :=
      ConnectedComponent.eq.mpr hadj.reachable
    simpa [C] using hcomp
  have hNontriv : M.Nontrivial :=
    ⟨a, ⟨⟨a, ha⟩, haC, rfl⟩, b, ⟨⟨b, hb⟩, hbC, rfl⟩, hab⟩
  have hnotUniv : M ≠ Set.univ := by
    intro huniv
    have hiM : i ∈ M := huniv ▸ Set.mem_univ i
    obtain ⟨⟨j, hj⟩, _, hji⟩ := hiM
    exact Q.ne_of_adj hj hji.symm
  have hnotMod : ¬ Q.IsModule M := by
    intro hM
    rcases isTrivialModule_iff.mp (hQ hM) with huniv | hsub
    · exact hnotUniv huniv
    · exact hNontriv.not_subsingleton hsub
  have hexSep : ∃ x ∉ M, ∃ u ∈ M, ∃ v ∈ M, ¬ (Q.Adj x u ↔ Q.Adj x v) := by
    by_contra! hall
    exact hnotMod fun x hx u v hu hv ↦ hall x hx u hu v hv
  obtain ⟨x, hxM, u, huM, v, hvM, hsep⟩ := hexSep
  rcases huM with ⟨u', hu'C, rfl⟩
  rcases hvM with ⟨v', hv'C, rfl⟩
  have hreach : (Qᶜ.induce N).Reachable u' v' := by
    have hu_eq : (Qᶜ.induce N).connectedComponentMk u' = c₀ := by simpa [C] using hu'C
    have hv_eq : (Qᶜ.induce N).connectedComponentMk v' = c₀ := by simpa [C] using hv'C
    exact ConnectedComponent.exact (hu_eq.trans hv_eq.symm)
  obtain ⟨w⟩ := hreach
  have hex : ∃ p q : N, p ∈ C ∧ q ∈ C ∧ (Qᶜ.induce N).Adj p q ∧
      ((Q.Adj x p.val ∧ ¬ Q.Adj x q.val) ∨ (¬ Q.Adj x p.val ∧ Q.Adj x q.val)) := by
    have walk_sep : ∀ {s t : N}, (Qᶜ.induce N).Walk s t →
        s ∈ C → ¬ (Q.Adj x s.val ↔ Q.Adj x t.val) →
        ∃ p q : N, p ∈ C ∧ q ∈ C ∧ (Qᶜ.induce N).Adj p q ∧ ¬ (Q.Adj x p.val ↔ Q.Adj x q.val) := by
      intro s t wk hs hst
      induction wk with
      | nil => exact (hst Iff.rfl).elim
      | @cons y z c hyz _rest ih =>
        have hy_eq : (Qᶜ.induce N).connectedComponentMk y = c₀ := by simpa [C] using hs
        have hz_eq : (Qᶜ.induce N).connectedComponentMk z = c₀ :=
          (ConnectedComponent.eq.mpr hyz.reachable).symm.trans hy_eq
        have hzC : z ∈ C := by simpa [C] using hz_eq
        by_cases hyz_sep : Q.Adj x y.val ↔ Q.Adj x z.val
        · exact ih hzC fun hz_sep ↦ hst (hyz_sep.trans hz_sep)
        · exact ⟨y, z, hs, hzC, hyz, hyz_sep⟩
    obtain ⟨p, q, hp, hq, hpq, hnot⟩ := walk_sep w hu'C hsep
    have hor : (Q.Adj x p.val ∧ ¬ Q.Adj x q.val) ∨ (¬ Q.Adj x p.val ∧ Q.Adj x q.val) := by
      by_cases hp' : Q.Adj x p.val <;> by_cases hq' : Q.Adj x q.val
      · exact (hnot ⟨fun _ ↦ hq', fun _ ↦ hp'⟩).elim
      · exact Or.inl ⟨hp', hq'⟩
      · exact Or.inr ⟨hp', hq'⟩
      · exact (hnot ⟨fun h ↦ (hp' h).elim, fun h ↦ (hq' h).elim⟩).elim
    exact ⟨p, q, hp, hq, hpq, hor⟩
  obtain ⟨p, q, hpC, hqC, hpq, hor⟩ := hex
  have build_p4 : ∀ {u₁ v₁ : N}, u₁ ∈ C → v₁ ∈ C → (Qᶜ.induce N).Adj u₁ v₁ →
      Q.Adj x u₁.val → ¬ Q.Adj x v₁.val → ∃ e : pathGraph 4 ↪g Q, e 1 = i := by
    intro u₁ v₁ _ hv₁C huv hx_u hx_v
    have hxi : x ≠ i := fun h ↦ hx_v (h ▸ v₁.property)
    have hx_ne_v : x ≠ v₁.val := fun h ↦ hxM ⟨v₁, hv₁C, h.symm⟩
    have hnx_i : ¬ Q.Adj i x := by
      intro hix
      apply hxM
      refine ⟨⟨x, hix⟩, ?_, rfl⟩
      have hadj_xv : (Qᶜ.induce N).Adj ⟨x, hix⟩ v₁ := ⟨hx_ne_v, hx_v⟩
      have hv_eq : (Qᶜ.induce N).connectedComponentMk v₁ = c₀ := by simpa [C] using hv₁C
      have hx_eq : (Qᶜ.induce N).connectedComponentMk ⟨x, hix⟩ = c₀ :=
        (ConnectedComponent.eq.mpr hadj_xv.reachable).trans hv_eq
      simpa [C] using hx_eq
    have hne_uv : u₁.val ≠ v₁.val := huv.1
    have hnuv : ¬ Q.Adj u₁.val v₁.val := huv.2
    let g : Fin 4 → I
      | 0 => v₁.val
      | 1 => i
      | 2 => u₁.val
      | 3 => x
    refine ⟨{
      toFun := g
      inj' := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> try rfl
        · exact absurd hab (Q.ne_of_adj v₁.property).symm
        · exact absurd hab hne_uv.symm
        · exact absurd hab hx_ne_v.symm
        · exact absurd hab (Q.ne_of_adj v₁.property)
        · exact absurd hab (Q.ne_of_adj u₁.property)
        · exact absurd hab hxi.symm
        · exact absurd hab hne_uv
        · exact absurd hab (Q.ne_of_adj u₁.property).symm
        · exact absurd hab (Q.ne_of_adj hx_u).symm
        · exact absurd hab hx_ne_v
        · exact absurd hab hxi
        · exact absurd hab (Q.ne_of_adj hx_u)
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp only [pathGraph_adj, g]
        · exact iff_of_false (Q.loopless.irrefl _) (by decide)
        · exact iff_of_true v₁.property.symm (by decide)
        · exact iff_of_false (fun h ↦ hnuv h.symm) (by decide)
        · exact iff_of_false (fun h ↦ hx_v h.symm) (by decide)
        · exact iff_of_true v₁.property (by decide)
        · exact iff_of_false (Q.loopless.irrefl _) (by decide)
        · exact iff_of_true u₁.property (by decide)
        · exact iff_of_false hnx_i (by decide)
        · exact iff_of_false hnuv (by decide)
        · exact iff_of_true u₁.property.symm (by decide)
        · exact iff_of_false (Q.loopless.irrefl _) (by decide)
        · exact iff_of_true hx_u.symm (by decide)
        · exact iff_of_false hx_v (by decide)
        · exact iff_of_false (fun h ↦ hnx_i h.symm) (by decide)
        · exact iff_of_true hx_u (by decide)
        · exact iff_of_false (Q.loopless.irrefl _) (by decide)
    }, rfl⟩
  rcases hor with ⟨hxp, hnq⟩ | ⟨hnxp, hxq⟩
  · exact build_p4 hpC hqC hpq hxp hnq
  · exact build_p4 hqC hpC hpq.symm hxq hnxp

private lemma not_isSimplicial_adj_of_isPrimeGraph {I : Type*} [Finite I]
    {Q : SimpleGraph I} (hQ : Q.IsPrimeGraph) (h4 : 4 ≤ Nat.card I)
    {i j : I} (hij : Q.Adj i j) (hi : Q.IsSimplicial i) :
    ¬ Q.IsSimplicial j := by
  classical
  intro hj
  have hmod : Q.IsModule ({i, j} : Set I) := by
    intro x hx u v hu hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hu hv
    push Not at hx
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun h ↦ hi hij h.symm hx.2.symm |>.symm,
        fun h ↦ hj hij.symm h.symm hx.1.symm |>.symm⟩
    · exact ⟨fun h ↦ hj hij.symm h.symm hx.1.symm |>.symm,
        fun h ↦ hi hij h.symm hx.2.symm |>.symm⟩
    · exact Iff.rfl
  rcases (isTrivialModule_iff.mp (hQ hmod)) with huniv | hsub
  · have hle : Nat.card I ≤ 2 := by
      have : Fintype I := Fintype.ofFinite I
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have huniv' : (Finset.univ : Finset I) ⊆ ({i, j} : Finset I) := fun z _ ↦ by
        have := huniv ▸ Set.mem_univ z
        simpa using this
      exact (Finset.card_le_card huniv').trans Finset.card_le_two
    omega
  · exact Q.ne_of_adj hij (hsub (by simp) (by simp))

private lemma exists_perm_map_on_fin {S : Type*} [Finite S] {c : ℕ}
    (f g : S ↪ Fin c) : ∃ σ : Equiv.Perm (Fin c), ∀ s : S, σ (g s) = f s := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let sA : Finset (Fin c) := Finset.univ.image f
  let sB : Finset (Fin c) := Finset.univ.image g
  have hcA : sA.card = Fintype.card S := Finset.card_image_of_injective _ f.injective
  have hcB : sB.card = Fintype.card S := Finset.card_image_of_injective _ g.injective
  have hcomp : Fintype.card ↥(Finset.univ \ sB) = Fintype.card ↥(Finset.univ \ sA) := by
    simp only [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcA, hcB]
  let eOut : ↥(Finset.univ \ sB) ≃ ↥(Finset.univ \ sA) := Fintype.equivOfCardEq hcomp
  let σ : Equiv.Perm (Fin c) :=
    { toFun := fun a ↦
        if ha : a ∈ sB then f (Finset.mem_image.mp ha).choose
        else (eOut ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).val
      invFun := fun b ↦
        if hb : b ∈ sA then g (Finset.mem_image.mp hb).choose
        else (eOut.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).val
      left_inv := fun a ↦ by
        by_cases ha : a ∈ sB
        · simp only [ha, ↓reduceDIte]
          have hs := (Finset.mem_image.mp ha).choose_spec.2
          have hmem : f (Finset.mem_image.mp ha).choose ∈ sA :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          simp only [hmem, ↓reduceDIte]
          have hchoose : (Finset.mem_image.mp hmem).choose = (Finset.mem_image.mp ha).choose :=
            f.injective (Finset.mem_image.mp hmem).choose_spec.2
          rw [hchoose, hs]
        · simp only [ha, ↓reduceDIte]
          have hna : (eOut ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).val ∉ sA :=
            (Finset.mem_sdiff.mp
              (eOut ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).property).2
          simp only [hna, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun b ↦ by
        by_cases hb : b ∈ sA
        · simp only [hb, ↓reduceDIte]
          have hs := (Finset.mem_image.mp hb).choose_spec.2
          have hmem : g (Finset.mem_image.mp hb).choose ∈ sB :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          simp only [hmem, ↓reduceDIte]
          have hchoose : (Finset.mem_image.mp hmem).choose = (Finset.mem_image.mp hb).choose :=
            g.injective (Finset.mem_image.mp hmem).choose_spec.2
          rw [hchoose, hs]
        · simp only [hb, ↓reduceDIte]
          have hnb : (eOut.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).val ∉ sB :=
            (Finset.mem_sdiff.mp
              (eOut.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).property).2
          simp only [hnb, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨σ, fun s ↦ ?_⟩
  have hmem : g s ∈ sB := Finset.mem_image_of_mem _ (Finset.mem_univ s)
  simp only [σ, Equiv.coe_fn_mk, hmem, ↓reduceDIte]
  exact congrArg f (g.injective (Finset.mem_image.mp hmem).choose_spec.2)

private lemma colorable_of_clique_separator {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hcov : A ∪ B = Set.univ) (hcliq : G.IsClique (A ∩ B))
    (hanti : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v)
    {c : ℕ} (hA : (G.induce A).Colorable c) (hB : (G.induce B).Colorable c) :
    G.Colorable c := by
  classical
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  let f : ↥(A ∩ B) ↪ Fin c :=
    { toFun := fun s ↦ cA ⟨s.val, s.property.1⟩
      inj' := fun s₁ s₂ heq ↦ by
        by_contra hne
        exact cA.valid (show (G.induce A).Adj ⟨s₁.val, s₁.property.1⟩ ⟨s₂.val, s₂.property.1⟩ from
          hcliq s₁.property s₂.property (Subtype.coe_ne_coe.mpr hne)) heq }
  let g : ↥(A ∩ B) ↪ Fin c :=
    { toFun := fun s ↦ cB ⟨s.val, s.property.2⟩
      inj' := fun s₁ s₂ heq ↦ by
        by_contra hne
        exact cB.valid (show (G.induce B).Adj ⟨s₁.val, s₁.property.2⟩ ⟨s₂.val, s₂.property.2⟩ from
          hcliq s₁.property s₂.property (Subtype.coe_ne_coe.mpr hne)) heq }
  obtain ⟨σ, hσ⟩ := exists_perm_map_on_fin f g
  let col : V → Fin c := fun v ↦
    if hv : v ∈ A then cA ⟨v, hv⟩
    else σ (cB ⟨v, (Set.mem_univ v |> fun hu ↦ (hcov ▸ hu : v ∈ A ∪ B)).resolve_left hv⟩)
  refine ⟨Coloring.mk col ?_⟩
  intro u v huv heq
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [col, hu, hv, ↓reduceDIte] at heq
    exact cA.valid (show (G.induce A).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) heq
  · have hvB : v ∈ B := ((hcov ▸ Set.mem_univ v : v ∈ A ∪ B)).resolve_left hv
    by_cases huB : u ∈ B
    · have hσu : σ (cB ⟨u, huB⟩) = cA ⟨u, hu⟩ := hσ ⟨u, hu, huB⟩
      simp only [col, hu, hv, ↓reduceDIte] at heq
      rw [← hσu] at heq
      exact cB.valid (show (G.induce B).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from huv) (σ.injective heq)
    · exact hanti u ⟨hu, huB⟩ v ⟨hvB, hv⟩ huv
  · have huB : u ∈ B := ((hcov ▸ Set.mem_univ u : u ∈ A ∪ B)).resolve_left hu
    by_cases hvB : v ∈ B
    · have hσv : σ (cB ⟨v, hvB⟩) = cA ⟨v, hv⟩ := hσ ⟨v, hv, hvB⟩
      simp only [col, hu, hv, ↓reduceDIte] at heq
      rw [← hσv] at heq
      exact cB.valid (show (G.induce B).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from huv) (σ.injective heq)
    · exact hanti v ⟨hv, hvB⟩ u ⟨huB, hu⟩ huv.symm
  · have huB : u ∈ B := ((hcov ▸ Set.mem_univ u : u ∈ A ∪ B)).resolve_left hu
    have hvB : v ∈ B := ((hcov ▸ Set.mem_univ v : v ∈ A ∪ B)).resolve_left hv
    simp only [col, hu, hv, ↓reduceDIte] at heq
    exact cB.valid (show (G.induce B).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from huv) (σ.injective heq)

private lemma chromaticNumber_eq_induce_compl_singleton_of_subset {V : Type*} {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (_ : ¬ G.Adj u v)
    (hsub : G.neighborSet u ⊆ G.neighborSet v) :
    G.chromaticNumber = (G.induce ({u}ᶜ : Set V)).chromaticNumber := by
  apply le_antisymm
  · by_cases htop : (G.induce ({u}ᶜ : Set V)).chromaticNumber = ⊤
    · simp [htop]
    · have hc := colorable_of_chromaticNumber_ne_top htop
      obtain ⟨col⟩ := hc
      let k := (G.induce ({u}ᶜ : Set V)).chromaticNumber.toNat
      have hv_mem : v ∈ ({u}ᶜ : Set V) := fun h ↦ hne (Set.mem_singleton_iff.mp h).symm
      have hGcol : G.Colorable k := by
        classical
        refine ⟨Coloring.mk
          (fun x ↦ if hx : x = u then col ⟨v, hv_mem⟩ else col ⟨x, hx⟩) ?_⟩
        intro a b hab heq
        by_cases ha : a = u <;> by_cases hb : b = u
        · exact G.ne_of_adj hab (ha.trans hb.symm)
        · subst ha
          simp only [↓reduceDIte, hb] at heq
          have hvb : G.Adj v b := hsub hab
          exact col.valid (show (G.induce ({a}ᶜ : Set V)).Adj ⟨v, hv_mem⟩ ⟨b, hb⟩ from hvb) heq
        · subst hb
          simp only [ha, ↓reduceDIte] at heq
          have hva : G.Adj v a := hsub hab.symm
          exact col.valid (show (G.induce ({b}ᶜ : Set V)).Adj ⟨v, hv_mem⟩ ⟨a, ha⟩ from hva)
            heq.symm
        · simp only [ha, hb, ↓reduceDIte] at heq
          exact col.valid (show (G.induce ({u}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) heq
      exact hGcol.chromaticNumber_le.trans (ENat.natCast_toNat htop).le
  · exact chromaticNumber_induce_le G ({u}ᶜ : Set V)

end ModularAndCliqueSep

/-! ### 4. Brause–Geißer $\chi$-Binding Reduction Theorem and Corollaries -/

section BrauseGeisser

private lemma exists_reducedP5Kite_cliqueNum_le_chromaticNumber_fin :
    ∀ (n : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      Nat.card V = n →
      G.IsInducedSubgraphFree (pathGraph 5) →
      G.IsInducedSubgraphFree kiteGraphP4 →
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
        reducedP5KiteGraphClass H ∧ H.cliqueNum ≤ G.cliqueNum ∧
        G.chromaticNumber ≤ H.chromaticNumber := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hn hP5 hKite
    classical
    have ihS : ∀ (S : Set V), Nat.card S < Nat.card V →
        ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
          reducedP5KiteGraphClass H ∧ H.cliqueNum ≤ (G.induce S).cliqueNum ∧
          (G.induce S).chromaticNumber ≤ H.chromaticNumber := by
      intro S hlt
      exact ih (Nat.card S) (hn ▸ hlt) (G.induce S) rfl
        (hP5.induce S) (hKite.induce S)
    have card_compl_singleton_lt : ∀ v : V, Nat.card ↥({v}ᶜ : Set V) < Nat.card V := by
      intro v
      let _ : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact @Fintype.card_lt_of_injective_of_notMem _ _ _ _ (Subtype.val : ↥({v}ᶜ : Set V) → V)
        Subtype.coe_injective (b := v) (fun ⟨⟨_, hx⟩, h⟩ ↦ hx (Set.mem_singleton_iff.mpr h))
    have omega_induce_le : ∀ S : Set V, (G.induce S).cliqueNum ≤ G.cliqueNum :=
      fun S ↦ G.cliqueNum_induce_le S
    have empty_reduced : reducedP5KiteGraphClass (⊥ : SimpleGraph Empty) := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [isInducedSubgraphFree_iff]
      · exact ⟨fun f ↦ IsEmpty.elim inferInstance (f (.inl 0))⟩
      · exact ⟨fun f ↦ IsEmpty.elim inferInstance (f (.inl 0))⟩
      · exact ⟨fun f ↦ IsEmpty.elim inferInstance (f (.inl 0))⟩
    by_cases hn_le : n ≤ 1
    · let _ : Fintype V := Fintype.ofFinite V
      have _ : Subsingleton V :=
        Fintype.card_le_one_iff_subsingleton.mp
          (by rw [← Nat.card_eq_fintype_card, hn]; exact hn_le)
      by_cases hne : Nonempty V
      · have _ : Nonempty V := hne
        refine ⟨Fin 1, inferInstance, (⊥ : SimpleGraph (Fin 1)), ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩ <;> rw [isInducedSubgraphFree_iff]
          · exact ⟨fun f ↦ by
              simpa using f.map_rel_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))⟩
          · exact ⟨fun f ↦ by
              simpa using f.map_rel_iff.mpr (by decide : k3PlusP1Graph.Adj (.inl 0) (.inl 1))⟩
          · exact ⟨fun f ↦ by
              simpa using f.map_rel_iff.mpr (by decide : c5PlusK1Graph.Adj (.inl 0) (.inl 1))⟩
        · have h1 : (⊥ : SimpleGraph (Fin 1)).cliqueNum ≤ 1 := by simp [cliqueNum_bot]
          have h2 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
          omega
        · have hcol1 : G.Colorable 1 := ⟨Coloring.mk (fun _ ↦ 0) fun {u v} huv _ ↦
            G.ne_of_adj huv (Subsingleton.elim u v)⟩
          have h1le : (1 : ℕ∞) ≤ (⊥ : SimpleGraph (Fin 1)).chromaticNumber := by
            simpa [cliqueNum_bot] using (⊥ : SimpleGraph (Fin 1)).cliqueNum_le_chromaticNumber
          exact hcol1.chromaticNumber_le.trans h1le
      · have _ : IsEmpty V := not_nonempty_iff.mp hne
        refine ⟨Empty, inferInstance, (⊥ : SimpleGraph Empty), empty_reduced, ?_, ?_⟩
        · rw [cliqueNum_of_isEmpty]; exact Nat.zero_le _
        · have hcol0 : G.Colorable 0 :=
            ⟨Coloring.mk isEmptyElim fun {u _} _ ↦ IsEmpty.elim inferInstance u⟩
          exact hcol0.chromaticNumber_le.trans (by simp)
    · have h2 : 2 ≤ Nat.card V := by omega
      obtain ⟨I, _, P, hI2, hP, hQ, card_P_lt⟩ := exists_firstStage_modularDecomp (G := G) h2
      rcases hQ with ⟨hbot, _⟩ | ⟨htop, _⟩ | ⟨hprime, hI4_fin⟩
      · have hmax_ex : ∃ i₀ : I, ∀ i : I,
            (G.induce (P i)).chromaticNumber ≤ (G.induce (P i₀)).chromaticNumber := by
          let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
          exact Finite.exists_max fun i : I ↦ (G.induce (P i)).chromaticNumber
        obtain ⟨i₀, hi₀⟩ := hmax_ex
        obtain ⟨W, _, H, hH_mem, hH_ω, hH_χ⟩ := ihS (P i₀) (card_P_lt i₀)
        refine ⟨W, inferInstance, H, hH_mem, hH_ω.trans (omega_induce_le (P i₀)), ?_⟩
        have hH_ne_top : H.chromaticNumber ≠ ⊤ := ne_top_of_lt (by
          calc H.chromaticNumber ≤ (Fintype.card W : ℕ∞) :=
            H.colorable_of_fintype.chromaticNumber_le
            _ < ⊤ := WithTop.coe_lt_top _)
        let c : ℕ := H.chromaticNumber.toNat
        have hc_eq : H.chromaticNumber = c := (ENat.natCast_toNat hH_ne_top).symm
        have hcol_all : ∀ i : I, (G.induce (P i)).Colorable c := fun i ↦
          chromaticNumber_le_iff_colorable.mp ((hi₀ i).trans (hH_χ.trans hc_eq.le))
        have hcol_i : ∀ i : I, Nonempty ((G.induce (P i)).Coloring (Fin c)) := hcol_all
        let col : V → Fin c := fun v ↦
          let i := (hP.exists_unique_mem v).choose
          let hi : v ∈ P i := (hP.exists_unique_mem v).choose_spec.1
          (hcol_i i).some ⟨v, hi⟩
        have hcol_eq : ∀ {j₁ j₂ : I}, j₁ = j₂ → ∀ {x : V} (hx1 : x ∈ P j₁) (hx2 : x ∈ P j₂),
            (hcol_i j₁).some ⟨x, hx1⟩ = (hcol_i j₂).some ⟨x, hx2⟩ := by
          rintro j₁ _ rfl x hx1 _; rfl
        have hGcol : G.Colorable c := by
          refine ⟨Coloring.mk col fun {u v} huv heq ↦ ?_⟩
          let iu := (hP.exists_unique_mem u).choose
          let iv := (hP.exists_unique_mem v).choose
          have hiu : u ∈ P iu := (hP.exists_unique_mem u).choose_spec.1
          have hiv : v ∈ P iv := (hP.exists_unique_mem v).choose_spec.1
          by_cases heqi : iu = iv
          · have hiv' : v ∈ P iu := heqi ▸ hiv
            have hswap : (hcol_i iv).some ⟨v, hiv⟩ = (hcol_i iu).some ⟨v, hiv'⟩ :=
              hcol_eq heqi.symm hiv hiv'
            have heq' : (hcol_i iu).some ⟨u, hiu⟩ = (hcol_i iu).some ⟨v, hiv'⟩ :=
              (show (hcol_i iu).some ⟨u, hiu⟩ = (hcol_i iv).some ⟨v, hiv⟩ from heq).trans hswap
            exact (hcol_i iu).some.valid (show (G.induce (P iu)).Adj ⟨u, hiu⟩ ⟨v, hiv'⟩ from huv)
              heq'
          · have hadjQ : (G.modularQuotient P).Adj iu iv :=
              modularQuotient_adj.mpr ⟨heqi, u, hiu, v, hiv, huv⟩
            rw [hbot] at hadjQ
            exact False.elim hadjQ
        exact hGcol.chromaticNumber_le.trans hc_eq.symm.le
      · have step : ∀ (k : ℕ) (S : Finset I), S.card = k →
            ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
              reducedP5KiteGraphClass H ∧
              H.cliqueNum ≤ (G.induce (⋃ i ∈ S, P i)).cliqueNum ∧
              (G.induce (⋃ i ∈ S, P i)).chromaticNumber ≤ H.chromaticNumber := by
          intro k
          induction k with
          | zero =>
            intro S hS0
            have hS : S = ∅ := Finset.card_eq_zero.mp hS0
            subst hS
            refine ⟨Empty, inferInstance, ⊥, empty_reduced, ?_, ?_⟩
            · rw [cliqueNum_of_isEmpty]; exact Nat.zero_le _
            · have hcol0 : (G.induce (⋃ i ∈ (∅ : Finset I), P i)).Colorable 0 :=
                ⟨Coloring.mk (fun ⟨_, hx⟩ ↦ by simp at hx) fun {u _} _ ↦ by
                  have := u.property; simp at this⟩
              exact hcol0.chromaticNumber_le.trans (by simp)
          | succ k ihk =>
            intro S hSk
            obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            let S' := S.erase i
            have hS' : S'.card = k := by
              rw [Finset.card_erase_of_mem hiS, hSk]; simp
            obtain ⟨W₁, _, H₁, h1m, h1ω, h1χ⟩ := ihk S' hS'
            obtain ⟨W₂, _, H₂, h2m, h2ω, h2χ⟩ := ihS (P i) (card_P_lt i)
            let U₁ : Set V := ⋃ j ∈ S', P j
            let U₂ : Set V := P i
            have hdisj : Disjoint U₁ U₂ := by
              rw [Set.disjoint_left]
              intro x hx1 hx2
              simp only [U₁, Set.mem_iUnion, exists_prop] at hx1
              obtain ⟨j, hjS', hxj⟩ := hx1
              exact (hP.disjoint (Finset.ne_of_mem_erase hjS')).le_bot ⟨hxj, hx2⟩
            have hunion : (⋃ j ∈ S, P j) = U₁ ∪ U₂ := by
              ext x
              simp only [U₁, U₂, S', Set.mem_iUnion, exists_prop, Set.mem_union, Finset.mem_erase]
              constructor
              · rintro ⟨j, hjS, hxj⟩
                by_cases hji : j = i
                · exact Or.inr (hji ▸ hxj)
                · exact Or.inl ⟨j, ⟨hji, hjS⟩, hxj⟩
              · rintro (⟨j, ⟨_, hjS⟩, hxj⟩ | hxi)
                · exact ⟨j, hjS, hxj⟩
                · exact ⟨i, hiS, hxi⟩
            have hall_adj : ∀ u ∈ U₁, ∀ v ∈ U₂, G.Adj u v := by
              intro u hu v hv
              simp only [U₁, Set.mem_iUnion, exists_prop] at hu
              obtain ⟨j, hjS', huj⟩ := hu
              have hne : j ≠ i := Finset.ne_of_mem_erase hjS'
              have hadjQ : (G.modularQuotient P).Adj j i := by rw [htop]; exact hne
              exact (hP.modularQuotient_adj_iff_forall hne).mp hadjQ u huj v hv
            let hiso : (G.induce U₁).join (G.induce U₂) ≃g G.induce (⋃ j ∈ S, P j) :=
              { toFun := fun
                  | .inl a => ⟨a.val, hunion ▸ Or.inl a.property⟩
                  | .inr b => ⟨b.val, hunion ▸ Or.inr b.property⟩
                invFun := fun x ↦
                  if hx : x.val ∈ U₁ then .inl ⟨x.val, hx⟩
                  else .inr ⟨x.val, ((hunion ▸ x.property : x.val ∈ U₁ ∪ U₂)).resolve_left hx⟩
                left_inv := fun
                  | .inl a => by simp [a.property]
                  | .inr b => by
                    have hnb : b.val ∉ U₁ := fun h ↦ hdisj.le_bot ⟨h, b.property⟩
                    simp [hnb]
                right_inv := fun x ↦ by by_cases hx : x.val ∈ U₁ <;> simp [hx]
                map_rel_iff' := fun {a b} ↦ by
                  rcases a with a | a <;> rcases b with b | b
                  · simp [join_adj_inl]
                  · simp only [join_adj_inl_inr]
                    exact iff_of_true (hall_adj a.val a.property b.val b.property) trivial
                  · simp only [join_adj_inr_inl]
                    exact iff_of_true (hall_adj b.val b.property a.val a.property).symm trivial
                  · simp [join_adj_inr] }
            refine ⟨W₁ ⊕ W₂, inferInstance, H₁.join H₂,
              reducedP5KiteGraphClass_join h1m h2m, ?_, ?_⟩
            · rw [cliqueNum_join, ← cliqueNum_congr hiso, cliqueNum_join]
              exact Nat.add_le_add h1ω h2ω
            · rw [← chromaticNumber_congr hiso, chromaticNumber_join, chromaticNumber_join]
              exact add_le_add h1χ h2χ
        obtain ⟨W, _, H, hHm, hHω, hHχ⟩ := step (Fintype.card I) Finset.univ rfl
        have huniv : (⋃ i ∈ (Finset.univ : Finset I), P i) = Set.univ := by
          ext x
          have hx := hP.iUnion_eq_univ ▸ Set.mem_univ x
          simpa using hx
        let hisoG : G ≃g G.induce (⋃ i ∈ (Finset.univ : Finset I), P i) :=
          { toFun := fun x ↦ ⟨x, huniv ▸ Set.mem_univ x⟩
            invFun := fun x ↦ x.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        refine ⟨W, inferInstance, H, hHm, hHω.trans (cliqueNum_congr hisoG).symm.le,
          (chromaticNumber_congr hisoG).symm ▸ hHχ⟩
      · by_cases hdom : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.neighborSet u ⊆ G.neighborSet v
        · obtain ⟨u, _, hne, hnuv, hsub⟩ := hdom
          obtain ⟨W, _, H, hHm, hHω, hHχ⟩ := ihS ({u}ᶜ : Set V) (card_compl_singleton_lt u)
          refine ⟨W, inferInstance, H, hHm, hHω.trans (omega_induce_le _), ?_⟩
          rwa [chromaticNumber_eq_induce_compl_singleton_of_subset hne hnuv hsub]
        · push Not at hdom
          by_cases hcard_I_gt : Nat.card I < Nat.card V
          · have hsub_of_not_simp :
                ∀ i : I, ¬ (G.modularQuotient P).IsSimplicial i → (P i).Subsingleton := by
              intro i hns
              obtain ⟨p, hp1⟩ := exists_pathGraph_four_embedding_of_not_isSimplicial hprime hns
              have hind : ∀ u ∈ P i, ∀ v ∈ P i, ¬ G.Adj u v := by
                intro u hu v hv huv
                obtain ⟨x0, hx0⟩ := hP.nonempty (p 0)
                obtain ⟨x2, hx2⟩ := hP.nonempty (p 2)
                obtain ⟨x3, hx3⟩ := hP.nonempty (p 3)
                have h01 : (G.modularQuotient P).Adj (p 0) (p 1) :=
                  p.map_rel_iff.mpr (by decide)
                have h12 : (G.modularQuotient P).Adj (p 1) (p 2) :=
                  p.map_rel_iff.mpr (by decide)
                have h23 : (G.modularQuotient P).Adj (p 2) (p 3) :=
                  p.map_rel_iff.mpr (by decide)
                have hn02 : ¬ (G.modularQuotient P).Adj (p 0) (p 2) :=
                  fun h ↦ absurd (p.map_rel_iff.mp h) (by decide)
                have hn03 : ¬ (G.modularQuotient P).Adj (p 0) (p 3) :=
                  fun h ↦ absurd (p.map_rel_iff.mp h) (by decide)
                have hn13 : ¬ (G.modularQuotient P).Adj (p 1) (p 3) :=
                  fun h ↦ absurd (p.map_rel_iff.mp h) (by decide)
                have hp01 : p 0 ≠ p 1 := p.injective.ne (by decide)
                have hp12 : p 1 ≠ p 2 := p.injective.ne (by decide)
                have hp23 : p 2 ≠ p 3 := p.injective.ne (by decide)
                have hp02 : p 0 ≠ p 2 := p.injective.ne (by decide)
                have hp03 : p 0 ≠ p 3 := p.injective.ne (by decide)
                have hp13 : p 1 ≠ p 3 := p.injective.ne (by decide)
                have hu' : u ∈ P (p 1) := hp1 ▸ hu
                have hv' : v ∈ P (p 1) := hp1 ▸ hv
                have ax0u : G.Adj x0 u :=
                  (hP.modularQuotient_adj_iff_forall hp01).mp h01 x0 hx0 u hu'
                have ax0v : G.Adj x0 v :=
                  (hP.modularQuotient_adj_iff_forall hp01).mp h01 x0 hx0 v hv'
                have aux2 : G.Adj u x2 :=
                  (hP.modularQuotient_adj_iff_forall hp12).mp h12 u hu' x2 hx2
                have ax2v : G.Adj x2 v :=
                  ((hP.modularQuotient_adj_iff_forall hp12).mp h12 v hv' x2 hx2).symm
                have ax23 : G.Adj x2 x3 :=
                  (hP.modularQuotient_adj_iff_forall hp23).mp h23 x2 hx2 x3 hx3
                have nax02 : ¬ G.Adj x0 x2 := fun h ↦
                  hn02 (modularQuotient_adj.mpr ⟨hp02, x0, hx0, x2, hx2, h⟩)
                have nax03 : ¬ G.Adj x0 x3 := fun h ↦
                  hn03 (modularQuotient_adj.mpr ⟨hp03, x0, hx0, x3, hx3, h⟩)
                have nau3 : ¬ G.Adj u x3 := fun h ↦
                  hn13 (modularQuotient_adj.mpr ⟨hp13, u, hu', x3, hx3, h⟩)
                have nax3v : ¬ G.Adj x3 v := fun h ↦
                  hn13 (modularQuotient_adj.mpr ⟨hp13, v, hv', x3, hx3, h.symm⟩)
                exact ((isInducedSubgraphFree_iff G kiteGraphP4).mp hKite).false
                  (kiteGraphP4Embedding ax0u aux2 ax23 ax0v huv ax2v nax02 nax03 nau3 nax3v)
              intro u hu v hv
              by_contra hne
              have hnuv : ¬ G.Adj u v := hind u hu v hv
              apply hdom u v hne hnuv
              intro w hw
              have hnw : w ∉ P i := fun hwP ↦ hind u hu w hwP hw
              exact ((hP.isModule i).adj_iff_left hnw hu hv).mp hw
            have hex_nontriv : ∃ i₀ : I, ¬ (P i₀).Subsingleton := by
              by_contra! hall
              let f : V → I := fun v ↦ (hP.exists_unique_mem v).choose
              have hf_inj : Function.Injective f := fun u v heq ↦ by
                have hu : u ∈ P (f u) := (hP.exists_unique_mem u).choose_spec.1
                have hv : v ∈ P (f u) := heq ▸ (hP.exists_unique_mem v).choose_spec.1
                exact hall (f u) hu hv
              have hle := Nat.card_le_card_of_injective f hf_inj
              omega
            obtain ⟨i₀, hi₀_nt⟩ := hex_nontriv
            have hi₀ : (G.modularQuotient P).IsSimplicial i₀ :=
              by_contra fun hns ↦ hi₀_nt (hsub_of_not_simp i₀ hns)
            have hI4 : 4 ≤ Nat.card I := by
              rw [Nat.card_eq_fintype_card]; exact hI4_fin
            let S : Set V := {v : V | ∃ j : I, (G.modularQuotient P).Adj i₀ j ∧ v ∈ P j}
            let A : Set V := P i₀ ∪ S
            let B : Set V := (P i₀)ᶜ
            have hcov : A ∪ B = Set.univ := by
              ext x
              simp only [A, B, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
              tauto
            have hdisj_PS : Disjoint (P i₀) S := by
              rw [Set.disjoint_left]
              rintro x hxp ⟨j, hadj, hxj⟩
              have heq := hP.eq_of_mem hxp hxj
              subst heq
              exact (G.modularQuotient P).loopless.irrefl _ hadj
            have hAB : A ∩ B = S := by
              ext x
              simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
              constructor
              · rintro ⟨h1 | h1, h2⟩
                · exact (h2 h1).elim
                · exact h1
              · intro hx
                exact ⟨Or.inr hx, fun hxp ↦ hdisj_PS.le_bot ⟨hxp, hx⟩⟩
            have hcliq : G.IsClique (A ∩ B) := by
              rw [hAB]
              rintro u ⟨j₁, hj₁, huP⟩ v ⟨j₂, hj₂, hvP⟩ huv
              have hne : j₁ ≠ j₂ := by
                intro heq
                subst heq
                have hns : ¬ (G.modularQuotient P).IsSimplicial j₁ :=
                  not_isSimplicial_adj_of_isPrimeGraph hprime hI4 hj₁ hi₀
                exact huv (hsub_of_not_simp j₁ hns huP hvP)
              have hQ12 : (G.modularQuotient P).Adj j₁ j₂ := hi₀ hj₁ hj₂ hne
              exact (hP.modularQuotient_adj_iff_forall hne).mp hQ12 u huP v hvP
            have hanti : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v := by
              intro u hu v hv hadj
              have huP : u ∈ P i₀ := by
                rcases hu.1 with h | h
                · exact h
                · exact (hu.2 fun hxp ↦ hdisj_PS.le_bot ⟨hxp, h⟩).elim
              have hvP0 : v ∉ P i₀ := hv.1
              have hvS : v ∉ S := fun h ↦ hv.2 (Or.inr h)
              obtain ⟨k, hvk⟩ := hP.exists_unique_mem v
              have hik : i₀ ≠ k := fun heq ↦ hvP0 (heq ▸ hvk.1)
              exact hvS ⟨k, modularQuotient_adj.mpr ⟨hik, u, huP, v, hvk.1, hadj⟩, hvk.1⟩
            have hltB : Nat.card B < Nat.card V := by
              obtain ⟨w, hw⟩ := hP.nonempty i₀
              let _ : Fintype V := Fintype.ofFinite V
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact @Fintype.card_lt_of_injective_of_notMem _ _ _ _ (Subtype.val : ↥B → V)
                Subtype.coe_injective (b := w) fun ⟨⟨_, hmem⟩, heq⟩ ↦ by
                  dsimp at heq; subst heq; exact hmem hw
            have hltA : Nat.card A < Nat.card V := by
              obtain ⟨k, hik, hnik⟩ :=
                IsPrimeGraph.exists_not_adj_of_three_le (by omega) hprime i₀
              obtain ⟨w, hw⟩ := hP.nonempty k
              have hwA : w ∉ A := by
                rintro (h | ⟨j, hj, hwj⟩)
                · exact hik (hP.eq_of_mem h hw)
                · exact hnik (hP.eq_of_mem hwj hw ▸ hj)
              let _ : Fintype V := Fintype.ofFinite V
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact @Fintype.card_lt_of_injective_of_notMem _ _ _ _ (Subtype.val : ↥A → V)
                Subtype.coe_injective (b := w) fun ⟨⟨_, hmem⟩, heq⟩ ↦ by
                  dsimp at heq; subst heq; exact hwA hmem
            obtain ⟨W₁, _, H₁, h1m, h1ω, h1χ⟩ := ihS A hltA
            obtain ⟨W₂, _, H₂, h2m, h2ω, h2χ⟩ := ihS B hltB
            rcases le_total H₁.chromaticNumber H₂.chromaticNumber with h12 | h21
            · refine ⟨W₂, inferInstance, H₂, h2m, h2ω.trans (omega_induce_le B), ?_⟩
              have hne_top : H₂.chromaticNumber ≠ ⊤ := ne_top_of_lt (by
                calc H₂.chromaticNumber ≤ (Fintype.card W₂ : ℕ∞) :=
                  H₂.colorable_of_fintype.chromaticNumber_le
                  _ < ⊤ := WithTop.coe_lt_top _)
              let c : ℕ := H₂.chromaticNumber.toNat
              have hc_eq : H₂.chromaticNumber = c := (ENat.natCast_toNat hne_top).symm
              have hcolA : (G.induce A).Colorable c :=
                chromaticNumber_le_iff_colorable.mp ((h1χ.trans h12).trans hc_eq.le)
              have hcolB : (G.induce B).Colorable c :=
                chromaticNumber_le_iff_colorable.mp (h2χ.trans hc_eq.le)
              have hcolG := colorable_of_clique_separator hcov hcliq hanti hcolA hcolB
              exact hcolG.chromaticNumber_le.trans hc_eq.symm.le
            · refine ⟨W₁, inferInstance, H₁, h1m, h1ω.trans (omega_induce_le A), ?_⟩
              have hne_top : H₁.chromaticNumber ≠ ⊤ := ne_top_of_lt (by
                calc H₁.chromaticNumber ≤ (Fintype.card W₁ : ℕ∞) :=
                  H₁.colorable_of_fintype.chromaticNumber_le
                  _ < ⊤ := WithTop.coe_lt_top _)
              let c : ℕ := H₁.chromaticNumber.toNat
              have hc_eq : H₁.chromaticNumber = c := (ENat.natCast_toNat hne_top).symm
              have hcolA : (G.induce A).Colorable c :=
                chromaticNumber_le_iff_colorable.mp (h1χ.trans hc_eq.le)
              have hcolB : (G.induce B).Colorable c :=
                chromaticNumber_le_iff_colorable.mp ((h2χ.trans h21).trans hc_eq.le)
              have hcolG := colorable_of_clique_separator hcov hcliq hanti hcolA hcolB
              exact hcolG.chromaticNumber_le.trans hc_eq.symm.le
          · have hrepr : ∀ i : I, ∃ v : V, v ∈ P i := hP.nonempty
            let r : I → V := fun i ↦ (hrepr i).choose
            have hr : ∀ i : I, r i ∈ P i := fun i ↦ (hrepr i).choose_spec
            have hr_inj : Function.Injective r :=
              fun i j heq ↦ hP.eq_of_mem (heq ▸ hr i) (hr j)
            have hI_eq : Nat.card I = Nat.card V := by
              have hle : Nat.card I ≤ Nat.card V := Nat.card_le_card_of_injective r hr_inj
              omega
            let _ : Fintype V := Fintype.ofFinite V
            have hbij : Function.Bijective r := (Fintype.bijective_iff_injective_and_card r).mpr
              ⟨hr_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hI_eq]⟩
            let eQ : G.modularQuotient P ≃g G :=
              { toEquiv := Equiv.ofBijective r hbij
                map_rel_iff' := fun {i j} ↦ (hP.quotientEmbedding r hr).map_rel_iff }
            have hG_prime : G.IsPrimeGraph := eQ.isPrimeGraph_iff.mp hprime
            by_cases h2K2_free : G.IsInducedSubgraphFree twoK2Graph
            · by_cases hK3P1_free : G.IsInducedSubgraphFree k3PlusP1Graph
              · by_cases hC5K1_free : G.IsInducedSubgraphFree c5PlusK1Graph
                · let eV : V ≃ Fin n :=
                    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hn])
                  let hiso : G.comap eV.symm ≃g G :=
                    { toEquiv := eV.symm, map_rel_iff' := Iff.rfl }
                  refine ⟨Fin n, inferInstance, G.comap eV.symm, ?_, ?_, ?_⟩
                  · exact ⟨(hiso.isInducedSubgraphFree_iff_left _).mpr h2K2_free,
                      (hiso.isInducedSubgraphFree_iff_left _).mpr hK3P1_free,
                      (hiso.isInducedSubgraphFree_iff_left _).mpr hC5K1_free⟩
                  · exact (cliqueNum_congr hiso).le
                  · exact (chromaticNumber_congr hiso).symm.le
                · rw [isInducedSubgraphFree_iff] at hC5K1_free
                  obtain ⟨eC5K1⟩ := not_isEmpty_iff.mp hC5K1_free
                  exact case3_c5PlusK1_reduction h2K2_free hK3P1_free hdom eC5K1 ihS
              · rw [isInducedSubgraphFree_iff] at hK3P1_free
                obtain ⟨eK3P1⟩ := not_isEmpty_iff.mp hK3P1_free
                have hsub := neighborSet_subset_of_twoK2_free_k3PlusP1
                  h2K2_free hKite eK3P1
                have hne : eK3P1 (.inr 0) ≠ eK3P1 (.inl 0) := eK3P1.injective.ne (by decide)
                have hna : ¬ G.Adj (eK3P1 (.inr 0)) (eK3P1 (.inl 0)) := fun h ↦
                  absurd (eK3P1.map_rel_iff.mp h) (by decide)
                exact (hdom (eK3P1 (.inr 0)) (eK3P1 (.inl 0)) hne hna hsub).elim
            · rw [isInducedSubgraphFree_iff] at h2K2_free
              obtain ⟨e2K2⟩ := not_isEmpty_iff.mp h2K2_free
              have hB : Gᶜ.IsBipartite :=
                isBipartite_compl_of_twoK2_of_p5Kite hP5 hKite hG_prime hdom e2K2
              refine ⟨Fin G.cliqueNum, inferInstance, ⊤, reducedP5KiteGraphClass_top _, ?_, ?_⟩
              · simp [cliqueNum_top]
              · rw [chromaticNumber_eq_cliqueNum_of_isBipartite_compl hB, chromaticNumber_top]
                simp

/-- **Brause–Geißer $\chi$-binding reduction theorem** (C. Brause and M. Geißer, *On graphs
without an induced path on 5 vertices and without an induced dart or kite*, Extended Abstracts of
EUROCOMB 2021, *Trends in Mathematics* **14**, Birkhäuser (2021), 311–317): if `f : ℕ → ℕ` is a
$\chi$-binding function for the class of `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs, then `f` is
also a $\chi$-binding function for the class of `(P_5, kite)`-free graphs. -/
theorem isChiBindingFunction_p5Kite_of_reducedP5Kite (f : ℕ → ℕ)
    (hf : IsChiBindingFunction reducedP5KiteGraphClass f) :
    IsChiBindingFunction p5KiteGraphClass f := by
  refine ⟨hf.1, hf.2.1, fun V _ G hmem ↦ ?_⟩
  obtain ⟨hP5, hKite⟩ := (p5KiteGraphClass_apply G).mp hmem
  obtain ⟨W, _, H, hHm, hHω, hHχ⟩ :=
    exists_reducedP5Kite_cliqueNum_le_chromaticNumber_fin (Nat.card V) G rfl hP5 hKite
  let k : ℕ := G.cliqueNum - H.cliqueNum
  let H' : SimpleGraph (W ⊕ Fin k) := H.join (⊤ : SimpleGraph (Fin k))
  have hH'm : reducedP5KiteGraphClass H' :=
    reducedP5KiteGraphClass_join hHm (reducedP5KiteGraphClass_top k)
  have hH'ω : H'.cliqueNum = G.cliqueNum := by
    simp only [H', cliqueNum_join, cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hH'χ : H.chromaticNumber ≤ H'.chromaticNumber := by
    simp only [H', chromaticNumber_join]
    exact le_self_add
  calc G.chromaticNumber
      ≤ H.chromaticNumber := hHχ
    _ ≤ H'.chromaticNumber := hH'χ
    _ ≤ (f H'.cliqueNum : ℕ∞) := hf.chromaticNumber_le hH'm
    _ = (f G.cliqueNum : ℕ∞) := by rw [hH'ω]

/-- Chromatic number bound for arbitrary finite `(P_5, kite)`-free graphs obtained from a
$\chi$-binding function on `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs. -/
theorem chromaticNumber_le_of_p5KiteGraphClass_of_chiBindingFunction {V : Type*} [Finite V]
    {G : SimpleGraph V} {f : ℕ → ℕ}
    (hf : IsChiBindingFunction reducedP5KiteGraphClass f)
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4) :
    G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) :=
  (isChiBindingFunction_p5Kite_of_reducedP5Kite f hf).chromaticNumber_le_p5Kite hP5 hKite

/-- Colorability bound for arbitrary finite `(P_5, kite)`-free graphs obtained from a
$\chi$-binding function on `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs. -/
theorem colorable_of_p5KiteGraphClass_of_chiBindingFunction {V : Type*} [Finite V]
    {G : SimpleGraph V} {f : ℕ → ℕ}
    (hf : IsChiBindingFunction reducedP5KiteGraphClass f)
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4) :
    G.Colorable (f G.cliqueNum) :=
  chromaticNumber_le_iff_colorable.mp
    (chromaticNumber_le_of_p5KiteGraphClass_of_chiBindingFunction hf hP5 hKite)

end BrauseGeisser

end PaperLib.SimpleGraph

