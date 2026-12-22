module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.CotreeGenus
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Ring

/-!
# Upper-Embeddability of Cartesian Box Products

This module proves the Mohar--Pisanski--Škoviera (1988) theorem that the Cartesian box product
`G₁ □ G₂` of any two finite connected nontrivial simple graphs is upper-embeddable
(`SimpleGraph.IsUpperEmbeddable.boxProd`), by constructing an explicit spanning tree `S ≤ G₁ □ G₂`
whose cotree `(G₁ □ G₂) \ S` has all edges in a single connected component and applying Xuong's
connected-cotree theorem (`SimpleGraph.IsUpperEmbeddable.of_connected_cotree`).

## Main declarations

* `SimpleGraph.IsUpperEmbeddable.boxProd`

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace SimpleGraph

/-! ### Cartesian Box Products (Mohar--Pisanski--Škoviera 1988, Corollary 3.3) -/

section BoxProductUpper

private lemma leaf_adj_iff_and_induce_compl {V : Type u} [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ l p : V, l ≠ p ∧ T.Adj l p ∧ (∀ x : V, T.Adj l x ↔ x = p) ∧
      (T.induce ({l}ᶜ : Set V)).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hlp, hp_uniq⟩ := (degree_eq_one_iff_existsUnique_adj (G := T)).mp hl
  exact ⟨l, p, hlp.ne, hlp, fun x ↦ ⟨hp_uniq x, fun hx ↦ hx ▸ hlp⟩,
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩⟩

private lemma exists_forest_avoiding_edge {V : Type u} (K : SimpleGraph V) {l p : V}
    (hlp : l ≠ p) :
    ∃ F' : SimpleGraph V, F'.Adj l p ∧ F' ≤ K ⊔ SimpleGraph.edge l p ∧ F'.IsAcyclic ∧
      F'.Reachable = (K ⊔ SimpleGraph.edge l p).Reachable := by
  have hbot : ¬ (⊥ : SimpleGraph V).Reachable l p := by simpa using hlp
  have hacyc0 : (SimpleGraph.edge l p).IsAcyclic := by
    rw [← bot_sup_eq (SimpleGraph.edge l p)]
    exact isAcyclic_bot.sup_edge_of_not_reachable hbot
  obtain ⟨F', hle0, hleK, hacyc, hreach⟩ :=
    exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_sup_right hacyc0
  exact ⟨F', hle0 ((edge_adj l p l p).mpr ⟨Or.inl ⟨rfl, rfl⟩, hlp⟩), hleK, hacyc, hreach⟩

private lemma deleteEdges_reachable_or_endpoint {V : Type u} (F' : SimpleGraph V) (e : Sym2 V)
    {x y : V} (w : F'.Walk x y) :
    (F'.deleteEdges {e}).Reachable x y ∨ ∃ a ∈ e, (F'.deleteEdges {e}).Reachable x a := by
  induction w with
  | nil => exact Or.inl Reachable.rfl
  | @cons u v z h _ ih =>
    by_cases he : s(u, v) = e
    · exact Or.inr ⟨u, he ▸ Sym2.mem_mk_left u v, Reachable.rfl⟩
    · have hadj : (F'.deleteEdges {e}).Adj u v := deleteEdges_adj.mpr ⟨h, he⟩
      exact ih.elim (fun h1 ↦ Or.inl (hadj.reachable.trans h1))
        fun ⟨a, ha, h2⟩ ↦ Or.inr ⟨a, ha, hadj.reachable.trans h2⟩

private lemma deleteEdges_reachable_of_not_reachable {V : Type u} (F' : SimpleGraph V)
    {l p u v : V} (hlp : F'.Adj l p) (hn : ¬ F'.Reachable u l) (w : F'.Walk u v) :
    (F'.deleteEdges {s(l, p)}).Reachable u v := by
  induction w with
  | nil => exact Reachable.rfl
  | @cons a b c h _ ih =>
    have hne : s(a, b) ≠ s(l, p) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hn (h1 ▸ Reachable.rfl)
      · exact hn (h1 ▸ hlp.symm.reachable)
    have hadj : (F'.deleteEdges {s(l, p)}).Adj a b := deleteEdges_adj.mpr ⟨h, hne⟩
    exact hadj.reachable.trans (ih fun hy ↦ hn (h.reachable.trans hy))

private lemma mem_image_sym2_map_iff {α β : Type*} [DecidableEq β] {f : α → β}
    (s : Finset (Sym2 α)) (a b : β) :
    s(a, b) ∈ s.image (Sym2.map f) ↔ ∃ x y : α, f x = a ∧ f y = b ∧ s(x, y) ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e, he, heq⟩
    induction e using Sym2.ind with | _ x y =>
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, y, h1, h2, he⟩
    · exact ⟨y, x, h2, h1, Sym2.eq_swap ▸ he⟩
  · rintro ⟨x, y, rfl, rfl, hxy⟩
    exact ⟨s(x, y), hxy, rfl⟩

private lemma mem_image_sym2_pair_iff {α β : Type*} [DecidableEq β] (f g : α → β)
    (s : Finset α) (a b : β) :
    s(a, b) ∈ s.image (fun x ↦ s(f x, g x)) ↔
      ∃ x ∈ s, (f x = a ∧ g x = b) ∨ (f x = b ∧ g x = a) := by
  simp only [Finset.mem_image, Sym2.eq_iff]

/-- **Mohar--Pisanski--Škoviera (1988), Corollary 3.3**: the Cartesian box product `G₁ □ G₂`
of two finite connected nontrivial simple graphs is upper-embeddable. -/
theorem IsUpperEmbeddable.boxProd {V₁ : Type u} {V₂ : Type v} [Finite V₁] [Finite V₂]
    [Nontrivial V₁] [Nontrivial V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) : (G₁ □ G₂).IsUpperEmbeddable := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  obtain ⟨T₁, hT₁G, hT₁⟩ := h₁.exists_isTree_le
  obtain ⟨T₂, hT₂G, hT₂⟩ := h₂.exists_isTree_le
  obtain ⟨l₁, p₁, hlp₁_ne, hT₁_lp, _, hT₁'_tree⟩ := leaf_adj_iff_and_induce_compl hT₁
  obtain ⟨l₂, p₂, hlp₂_ne, hT₂_lp, _, hT₂'_tree⟩ := leaf_adj_iff_and_induce_compl hT₂
  let K₁ : SimpleGraph V₁ := G₁ \ T₁
  let K₂ : SimpleGraph V₂ := G₂ \ T₂
  obtain ⟨F₂, hF₂K₂, hF₂_acyc, hF₂_reach⟩ := K₂.exists_isAcyclic_reachable_eq_le
  obtain ⟨F', hF'_lp, hF'_le, hF'_acyc, hF'_reach⟩ := exists_forest_avoiding_edge K₁ hlp₁_ne
  let F₁ : SimpleGraph V₁ := F'.deleteEdges {s(l₁, p₁)}
  have hF₁K₁ : F₁ ≤ K₁ := fun a b hab ↦ by
    rw [deleteEdges_adj] at hab
    rcases hF'_le hab.1 with hK | hE
    · exact hK
    · exfalso; apply hab.2
      rcases (edge_adj l₁ p₁ a b).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
  let _ : Fintype F₂.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype F'.ConnectedComponent := Fintype.ofFinite _
  let vComp : F₂.ConnectedComponent → V₂ := fun C ↦ C.nonempty_supp.some
  let uComp : F'.ConnectedComponent → V₁ := fun D ↦ D.nonempty_supp.some
  have hvComp_mem : ∀ C : F₂.ConnectedComponent, vComp C ∈ C.supp :=
    fun C ↦ C.nonempty_supp.some_mem
  have huComp_mem : ∀ D : F'.ConnectedComponent, uComp D ∈ D.supp :=
    fun D ↦ D.nonempty_supp.some_mem
  have hvComp_inj : Function.Injective vComp := fun C₁ C₂ h ↦
    ConnectedComponent.eq_of_common_vertex (hvComp_mem C₁) (h ▸ hvComp_mem C₂)
  have huComp_inj : Function.Injective uComp := fun D₁ D₂ h ↦
    ConnectedComponent.eq_of_common_vertex (huComp_mem D₁) (h ▸ huComp_mem D₂)
  let B₂ : Finset V₂ := (Finset.univ.erase (F₂.connectedComponentMk l₂)).image vComp
  let B₁ : Finset V₁ := (Finset.univ.erase (F'.connectedComponentMk l₁)).image uComp
  have hB₂_iff : ∀ y, y ∈ B₂ ↔
      y = vComp (F₂.connectedComponentMk y) ∧
        F₂.connectedComponentMk y ≠ F₂.connectedComponentMk l₂ := by
    intro y
    simp only [B₂, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨C, hC, hCv⟩ ↦ ?_, fun ⟨hy, hne⟩ ↦ ⟨_, hne, hy.symm⟩⟩
    have hmk : F₂.connectedComponentMk y = C :=
      ConnectedComponent.eq_of_common_vertex ConnectedComponent.connectedComponentMk_mem
        (hCv ▸ hvComp_mem C)
    exact ⟨hmk ▸ hCv.symm, hmk ▸ hC⟩
  have hB₁_iff : ∀ x, x ∈ B₁ ↔
      x = uComp (F'.connectedComponentMk x) ∧
        F'.connectedComponentMk x ≠ F'.connectedComponentMk l₁ := by
    intro x
    simp only [B₁, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨D, hD, hDu⟩ ↦ ?_, fun ⟨hx, hne⟩ ↦ ⟨_, hne, hx.symm⟩⟩
    have hmk : F'.connectedComponentMk x = D :=
      ConnectedComponent.eq_of_common_vertex ConnectedComponent.connectedComponentMk_mem
        (hDu ▸ huComp_mem D)
    exact ⟨hmk ▸ hDu.symm, hmk ▸ hD⟩
  have hB₂_ne : l₂ ∉ B₂ := fun h ↦ ((hB₂_iff l₂).mp h).2 rfl
  have hB₁_ne_l : l₁ ∉ B₁ := fun h ↦ ((hB₁_iff l₁).mp h).2 rfl
  have hB₁_ne_p : p₁ ∉ B₁ := fun h ↦
    ((hB₁_iff p₁).mp h).2 (ConnectedComponent.sound hF'_lp.symm.reachable)
  let A₁ : Finset V₁ := (Finset.univ.erase l₁).erase p₁
  let T₂' := T₂.induce ({l₂}ᶜ : Set V₂)
  let E₁ : Finset (Sym2 (V₁ × V₂)) := T₂.edgeFinset.image (Sym2.map fun y ↦ (l₁, y))
  let E₂ : Finset (Sym2 (V₁ × V₂)) := T₁.edgeFinset.image (Sym2.map fun x ↦ (x, l₂))
  let E₃ : Finset (Sym2 (V₁ × V₂)) := F₂.edgeFinset.image (Sym2.map fun y ↦ (p₁, y))
  let E₄ : Finset (Sym2 (V₁ × V₂)) := B₂.image (fun y ↦ s((l₁, y), (p₁, y)))
  let E₅ : Finset (Sym2 (V₁ × V₂)) :=
    (A₁ ×ˢ T₂'.edgeFinset).image (fun q ↦ Sym2.map (fun y ↦ (q.1, y.val)) q.2)
  let E₆ : Finset (Sym2 (V₁ × V₂)) := F₁.edgeFinset.image (Sym2.map fun x ↦ (x, p₂))
  let E₇ : Finset (Sym2 (V₁ × V₂)) := B₁.image (fun x ↦ s((x, l₂), (x, p₂)))
  let E_vert := E₁ ∪ E₃ ∪ E₅ ∪ E₇
  let E_horiz := E₂ ∪ E₄ ∪ E₆
  let E_S := E_vert ∪ E_horiz
  have hE₁_iff : ∀ a b : V₁ × V₂, s(a, b) ∈ E₁ ↔ a.1 = l₁ ∧ b.1 = l₁ ∧ T₂.Adj a.2 b.2 := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [mem_image_sym2_map_iff]; simp only [Prod.ext_iff, mem_edgeFinset]
    exact ⟨fun ⟨y₁, y₂, ⟨h1, hy1⟩, ⟨h2, hy2⟩, h⟩ ↦ ⟨h1.symm, h2.symm, hy1 ▸ hy2 ▸ h⟩,
      fun ⟨h1, h2, h⟩ ↦ ⟨a₂, b₂, ⟨h1.symm, rfl⟩, ⟨h2.symm, rfl⟩, h⟩⟩
  have hE₂_iff : ∀ a b : V₁ × V₂, s(a, b) ∈ E₂ ↔ a.2 = l₂ ∧ b.2 = l₂ ∧ T₁.Adj a.1 b.1 := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [mem_image_sym2_map_iff]; simp only [Prod.ext_iff, mem_edgeFinset]
    exact ⟨fun ⟨x₁, x₂, ⟨hx1, h1⟩, ⟨hx2, h2⟩, h⟩ ↦ ⟨h1.symm, h2.symm, hx1 ▸ hx2 ▸ h⟩,
      fun ⟨h1, h2, h⟩ ↦ ⟨a₁, b₁, ⟨rfl, h1.symm⟩, ⟨rfl, h2.symm⟩, h⟩⟩
  have hE₃_iff : ∀ a b : V₁ × V₂, s(a, b) ∈ E₃ ↔ a.1 = p₁ ∧ b.1 = p₁ ∧ F₂.Adj a.2 b.2 := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [mem_image_sym2_map_iff]; simp only [Prod.ext_iff, mem_edgeFinset]
    exact ⟨fun ⟨y₁, y₂, ⟨h1, hy1⟩, ⟨h2, hy2⟩, h⟩ ↦ ⟨h1.symm, h2.symm, hy1 ▸ hy2 ▸ h⟩,
      fun ⟨h1, h2, h⟩ ↦ ⟨a₂, b₂, ⟨h1.symm, rfl⟩, ⟨h2.symm, rfl⟩, h⟩⟩
  have hE₄_iff : ∀ a b : V₁ × V₂, s(a, b) ∈ E₄ ↔
      a.2 = b.2 ∧ a.2 ∈ B₂ ∧ (a.1 = l₁ ∧ b.1 = p₁ ∨ a.1 = p₁ ∧ b.1 = l₁) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [mem_image_sym2_pair_iff]; simp only [Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      · exact ⟨rfl, hy, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, hy, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨rfl, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨a₂, hy, Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      · exact ⟨a₂, hy, Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  have hE₅_iff : ∀ a b : V₁ × V₂, s(a, b) ∈ E₅ ↔
      a.1 = b.1 ∧ a.1 ∈ A₁ ∧ T₂.Adj a.2 b.2 ∧ a.2 ≠ l₂ ∧ b.2 ≠ l₂ := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [E₅, Finset.mem_image, Finset.mem_product, mem_edgeFinset]
    constructor
    · rintro ⟨⟨x, e⟩, ⟨hx, he⟩, heq⟩
      induction e using Sym2.ind with | _ y₁ y₂ =>
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases Prod.ext_iff.mp h1 with ⟨rfl, ha⟩ <;>
        rcases Prod.ext_iff.mp h2 with ⟨hx2, hb⟩ <;> subst ha hb hx2
      · exact ⟨rfl, hx, he, y₁.property, y₂.property⟩
      · exact ⟨rfl, hx, he.symm, y₂.property, y₁.property⟩
    · rintro ⟨rfl, hx, hadj, ha2, hb2⟩
      exact ⟨(a₁, s(⟨a₂, ha2⟩, ⟨b₂, hb2⟩)), ⟨hx, hadj⟩, rfl⟩
  have hE₆_iff : ∀ a b : V₁ × V₂, s(a, b) ∈ E₆ ↔ a.2 = p₂ ∧ b.2 = p₂ ∧ F₁.Adj a.1 b.1 := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [mem_image_sym2_map_iff]; simp only [Prod.ext_iff, mem_edgeFinset]
    exact ⟨fun ⟨x₁, x₂, ⟨hx1, h1⟩, ⟨hx2, h2⟩, h⟩ ↦ ⟨h1.symm, h2.symm, hx1 ▸ hx2 ▸ h⟩,
      fun ⟨h1, h2, h⟩ ↦ ⟨a₁, b₁, ⟨rfl, h1.symm⟩, ⟨rfl, h2.symm⟩, h⟩⟩
  have hE₇_iff : ∀ a b : V₁ × V₂, s(a, b) ∈ E₇ ↔
      a.1 = b.1 ∧ a.1 ∈ B₁ ∧ (a.2 = l₂ ∧ b.2 = p₂ ∨ a.2 = p₂ ∧ b.2 = l₂) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [mem_image_sym2_pair_iff]; simp only [Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      · exact ⟨rfl, hx, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, hx, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨rfl, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨a₁, hx, Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      · exact ⟨a₁, hx, Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  have hvert_prop : ∀ a b : V₁ × V₂, s(a, b) ∈ E_vert → a.1 = b.1 ∧ a.2 ≠ b.2 := by
    intro a b h
    rcases Finset.mem_union.mp h with h135 | h7
    · rcases Finset.mem_union.mp h135 with h13 | h5
      · rcases Finset.mem_union.mp h13 with h1 | h3
        · obtain ⟨ha, hb, hadj⟩ := (hE₁_iff a b).mp h1; exact ⟨ha.trans hb.symm, hadj.ne⟩
        · obtain ⟨ha, hb, hadj⟩ := (hE₃_iff a b).mp h3; exact ⟨ha.trans hb.symm, hadj.ne⟩
      · obtain ⟨hab, _, hadj, _, _⟩ := (hE₅_iff a b).mp h5; exact ⟨hab, hadj.ne⟩
    · obtain ⟨hab, _, ⟨h2, h2'⟩ | ⟨h2, h2'⟩⟩ := (hE₇_iff a b).mp h7
      · exact ⟨hab, h2 ▸ h2' ▸ hlp₂_ne⟩
      · exact ⟨hab, h2 ▸ h2' ▸ hlp₂_ne.symm⟩
  have hhoriz_prop : ∀ a b : V₁ × V₂, s(a, b) ∈ E_horiz → a.2 = b.2 ∧ a.1 ≠ b.1 := by
    intro a b h
    rcases Finset.mem_union.mp h with h24 | h6
    · rcases Finset.mem_union.mp h24 with h2 | h4
      · obtain ⟨ha, hb, hadj⟩ := (hE₂_iff a b).mp h2; exact ⟨ha.trans hb.symm, hadj.ne⟩
      · obtain ⟨hab, _, ⟨h1, h1'⟩ | ⟨h1, h1'⟩⟩ := (hE₄_iff a b).mp h4
        · exact ⟨hab, h1 ▸ h1' ▸ hlp₁_ne⟩
        · exact ⟨hab, h1 ▸ h1' ▸ hlp₁_ne.symm⟩
    · obtain ⟨ha, hb, hadj⟩ := (hE₆_iff a b).mp h6; exact ⟨ha.trans hb.symm, hadj.ne⟩
  have hdiag : ∀ e ∈ E_S, ¬ e.IsDiag := by
    intro e he hde
    induction e using Sym2.ind with | _ a b =>
    have hab : a = b := Sym2.mk_isDiag_iff.mp hde
    subst hab
    rcases Finset.mem_union.mp he with h | h
    · exact (hvert_prop a a h).2 rfl
    · exact (hhoriz_prop a a h).2 rfl
  let S : SimpleGraph (V₁ × V₂) := SimpleGraph.fromEdgeSet (E_S : Set (Sym2 (V₁ × V₂)))
  have hS_adj : ∀ a b : V₁ × V₂, S.Adj a b ↔ s(a, b) ∈ E_S := fun a b ↦ by
    simp only [S, fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hab ↦ hdiag s(a, b) h (Sym2.mk_isDiag_iff.mpr hab)⟩⟩
  have hS_fin : S.edgeFinset = E_S := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, S.mem_edgeSet, hS_adj]
  have hS_cases : ∀ {a b : V₁ × V₂}, S.Adj a b →
      (a.1 = l₁ ∧ b.1 = l₁ ∧ T₂.Adj a.2 b.2) ∨
      (a.1 = p₁ ∧ b.1 = p₁ ∧ F₂.Adj a.2 b.2) ∨
      (a.1 = b.1 ∧ a.1 ∈ A₁ ∧ T₂.Adj a.2 b.2 ∧ a.2 ≠ l₂ ∧ b.2 ≠ l₂) ∨
      (a.1 = b.1 ∧ a.1 ∈ B₁ ∧ (a.2 = l₂ ∧ b.2 = p₂ ∨ a.2 = p₂ ∧ b.2 = l₂)) ∨
      (a.2 = l₂ ∧ b.2 = l₂ ∧ T₁.Adj a.1 b.1) ∨
      (a.2 = b.2 ∧ a.2 ∈ B₂ ∧ (a.1 = l₁ ∧ b.1 = p₁ ∨ a.1 = p₁ ∧ b.1 = l₁)) ∨
      (a.2 = p₂ ∧ b.2 = p₂ ∧ F₁.Adj a.1 b.1) := by
    intro a b hab
    rw [hS_adj] at hab
    rcases Finset.mem_union.mp hab with hV | hH
    · rcases Finset.mem_union.mp hV with h135 | h7
      · rcases Finset.mem_union.mp h135 with h13 | h5
        · rcases Finset.mem_union.mp h13 with h1 | h3
          · exact Or.inl ((hE₁_iff a b).mp h1)
          · exact Or.inr (Or.inl ((hE₃_iff a b).mp h3))
        · exact Or.inr (Or.inr (Or.inl ((hE₅_iff a b).mp h5)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((hE₇_iff a b).mp h7))))
    · rcases Finset.mem_union.mp hH with h24 | h6
      · rcases Finset.mem_union.mp h24 with h2 | h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hE₂_iff a b).mp h2)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hE₄_iff a b).mp h4))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hE₆_iff a b).mp h6))))))
  have hSG : S ≤ G₁ □ G₂ := by
    intro a b hab
    rcases hS_cases hab with ⟨ha, hb, hadj⟩ | ⟨ha, hb, hadj⟩ | ⟨hab', _, hadj, _, _⟩ |
        ⟨hab', _, ⟨h2, h2'⟩ | ⟨h2, h2'⟩⟩ | ⟨ha, hb, hadj⟩ |
        ⟨hab', _, ⟨h1, h1'⟩ | ⟨h1, h1'⟩⟩ | ⟨ha, hb, hadj⟩
    · exact Or.inr ⟨hT₂G hadj, ha.trans hb.symm⟩
    · exact Or.inr ⟨(hF₂K₂ hadj).1, ha.trans hb.symm⟩
    · exact Or.inr ⟨hT₂G hadj, hab'⟩
    · exact Or.inr ⟨hT₂G (h2 ▸ h2' ▸ hT₂_lp), hab'⟩
    · exact Or.inr ⟨hT₂G (h2 ▸ h2' ▸ hT₂_lp.symm), hab'⟩
    · exact Or.inl ⟨hT₁G hadj, ha.trans hb.symm⟩
    · exact Or.inl ⟨hT₁G (h1 ▸ h1' ▸ hT₁_lp), hab'⟩
    · exact Or.inl ⟨hT₁G (h1 ▸ h1' ▸ hT₁_lp.symm), hab'⟩
    · exact Or.inl ⟨(hF₁K₁ hadj).1, ha.trans hb.symm⟩
  have hE_disj_vh : Disjoint E_vert E_horiz := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ a b => exact (hhoriz_prop a b h2).2 (hvert_prop a b h1).1
  have hE₁₃ : Disjoint E₁ E₃ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ a b =>
    exact hlp₁_ne (((hE₁_iff a b).mp h1).1.symm.trans ((hE₃_iff a b).mp h2).1)
  have hE₁₃_₅ : Disjoint (E₁ ∪ E₃) E₅ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ a b =>
    have haA := ((hE₅_iff a b).mp h2).2.1
    simp only [A₁, Finset.mem_erase, Finset.mem_univ, and_true] at haA
    rcases Finset.mem_union.mp h1 with h | h
    · exact haA.2 ((hE₁_iff a b).mp h).1
    · exact haA.1 ((hE₃_iff a b).mp h).1
  have hE₁₃₅_₇ : Disjoint (E₁ ∪ E₃ ∪ E₅) E₇ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨_, haB, h2'⟩ := (hE₇_iff a b).mp h2
    rcases Finset.mem_union.mp h1 with h13 | h5
    · rcases Finset.mem_union.mp h13 with h1' | h3'
      · exact hB₁_ne_l (((hE₁_iff a b).mp h1').1 ▸ haB)
      · exact hB₁_ne_p (((hE₃_iff a b).mp h3').1 ▸ haB)
    · obtain ⟨_, _, _, ha2, hb2⟩ := (hE₅_iff a b).mp h5
      rcases h2' with ⟨h2l, _⟩ | ⟨_, h2l⟩ <;> [exact ha2 h2l; exact hb2 h2l]
  have hE₂₄ : Disjoint E₂ E₄ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ a b =>
    exact hB₂_ne (((hE₂_iff a b).mp h1).1 ▸ ((hE₄_iff a b).mp h2).2.1)
  have hE₂₄_₆ : Disjoint (E₂ ∪ E₄) E₆ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨ha2, _, hadj⟩ := (hE₆_iff a b).mp h2
    rcases Finset.mem_union.mp h1 with h | h
    · exact hlp₂_ne (((hE₂_iff a b).mp h).1.symm.trans ha2)
    · obtain ⟨_, _, h1'⟩ := (hE₄_iff a b).mp h
      have hne : s(a.1, b.1) ≠ s(l₁, p₁) := (deleteEdges_adj.mp hadj).2
      rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne rfl; exact hne Sym2.eq_swap]
  have hE_S_card : E_S.card =
      E₁.card + E₃.card + E₅.card + E₇.card + (E₂.card + E₄.card + E₆.card) := by
    rw [Finset.card_union_of_disjoint hE_disj_vh]
    simp only [E_vert, E_horiz]
    rw [Finset.card_union_of_disjoint hE₁₃₅_₇, Finset.card_union_of_disjoint hE₁₃_₅,
      Finset.card_union_of_disjoint hE₁₃, Finset.card_union_of_disjoint hE₂₄_₆,
      Finset.card_union_of_disjoint hE₂₄]
  have hE₁_card : E₁.card + 1 = Fintype.card V₂ := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    exact hT₂.card_edgeFinset
  have hE₂_card : E₂.card + 1 = Fintype.card V₁ := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
    exact hT₁.card_edgeFinset
  have hE₃_card : E₃.card + Fintype.card F₂.ConnectedComponent = Fintype.card V₂ := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    have hnc := hF₂_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hnc
    exact hnc
  have hE₄_card : E₄.card + 1 = Fintype.card F₂.ConnectedComponent := by
    have hinj1 : Function.Injective (fun y : V₂ ↦ s((l₁, y), (p₁, y))) := fun y₁ y₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (Prod.ext_iff.mp h1).2
      · exact False.elim (hlp₁_ne (Prod.ext_iff.mp h1).1)
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hvComp_inj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card F₂.ConnectedComponent := Fintype.card_pos
    omega
  have hE₅_card : E₅.card = (Fintype.card V₁ - 2) * (Fintype.card V₂ - 2) := by
    have hinj : Function.Injective (fun q : V₁ × Sym2 ↥({l₂}ᶜ : Set V₂) ↦
        Sym2.map (fun y ↦ (q.1, y.val)) q.2) := by
      rintro ⟨x₁, e₁⟩ ⟨x₂, e₂⟩ heq
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have h1 : s(x₁, x₁) = s(x₂, x₂) := congrArg (Sym2.map Prod.fst) heq
      have hfst : x₁ = x₂ := by
        rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hsnd : Sym2.map Subtype.val s(a₁, b₁) = Sym2.map Subtype.val s(a₂, b₂) :=
        congrArg (Sym2.map Prod.snd) heq
      exact Prod.ext hfst (Sym2.map.injective Subtype.val_injective hsnd)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
    have hV₁_2 : 2 ≤ Fintype.card V₁ := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
    have hV₂_2 : 2 ≤ Fintype.card V₂ := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
    have hA₁ : A₁.card = Fintype.card V₁ - 2 := by
      have hp1_mem : p₁ ∈ Finset.univ.erase l₁ :=
        Finset.mem_erase.mpr ⟨hlp₁_ne.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hp1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
    have hT₂'_c : T₂'.edgeFinset.card = Fintype.card V₂ - 2 := by
      have hc : T₂'.edgeFinset.card + 1 = Fintype.card ↥({l₂}ᶜ : Set V₂) := by
        convert hT₂'_tree.card_edgeFinset
      have hsub : Fintype.card ↥({l₂}ᶜ : Set V₂) = Fintype.card V₂ - 1 := by
        rw [show Fintype.card ↥({l₂}ᶜ : Set V₂) = Fintype.card {y : V₂ // y ≠ l₂} from
          Fintype.card_congr ⟨fun y ↦ ⟨y.val, y.property⟩, fun y ↦ ⟨y.val, y.property⟩, fun _ ↦
              rfl, fun _ ↦ rfl⟩,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [hsub] at hc; omega
    rw [hA₁, hT₂'_c]
  have hE₆_card : E₆.card + 1 + Fintype.card F'.ConnectedComponent = Fintype.card V₁ := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
    have hF₁_fin : F₁.edgeFinset = F'.edgeFinset.erase s(l₁, p₁) := by
      ext e
      simp only [F₁, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_erase, ne_eq]
      tauto
    have hF₁_c : F₁.edgeFinset.card + 1 = F'.edgeFinset.card := by
      rw [hF₁_fin, Finset.card_erase_add_one (mem_edgeFinset.mpr hF'_lp)]
    have hnc := hF'_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hnc
    omega
  have hE₇_card : E₇.card + 1 = Fintype.card F'.ConnectedComponent := by
    have hinj1 : Function.Injective (fun x : V₁ ↦ s((x, l₂), (x, p₂))) := fun x₁ x₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (Prod.ext_iff.mp h1).1
      · exact False.elim (hlp₂_ne (Prod.ext_iff.mp h1).2)
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ huComp_inj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card F'.ConnectedComponent := Fintype.card_pos
    omega
  have hS_card : S.edgeFinset.card + 1 = Fintype.card (V₁ × V₂) := by
    have hV₁_2 : 2 ≤ Fintype.card V₁ := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
    have hV₂_2 : 2 ≤ Fintype.card V₂ := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
    let a := Fintype.card V₁ - 2
    let b := Fintype.card V₂ - 2
    have hsum : S.edgeFinset.card + 1 = E₅.card + 2 * a + 2 * b + 4 := by
      rw [hS_fin, hE_S_card]; omega
    rw [hsum, hE₅_card, Fintype.card_prod, show Fintype.card V₁ = a + 2 by omega,
      show Fintype.card V₂ = b + 2 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  have hS_l₁_y : ∀ y : V₂, S.Reachable (l₁, l₂) (l₁, y) := fun y ↦
    (hT₂.connected l₂ y).map ⟨fun y' ↦ (l₁, y'), fun hadj ↦ (hS_adj _ _).mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ((hE₁_iff _ _).mpr ⟨rfl, rfl, hadj⟩)))))⟩
  have hS_x_l₂ : ∀ x : V₁, S.Reachable (l₁, l₂) (x, l₂) := fun x ↦
    (hT₁.connected l₁ x).map ⟨fun x' ↦ (x', l₂), fun hadj ↦ (hS_adj _ _).mpr
      (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        ((hE₂_iff _ _).mpr ⟨rfl, rfl, hadj⟩))))⟩
  have hS_p₁_y : ∀ y : V₂, S.Reachable (l₁, l₂) (p₁, y) := fun y ↦ by
    let φF₂ : F₂ →g S := ⟨fun y' ↦ (p₁, y'), fun hadj ↦ (hS_adj _ _).mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ((hE₃_iff _ _).mpr ⟨rfl, rfl, hadj⟩)))))⟩
    by_cases hC : F₂.connectedComponentMk y = F₂.connectedComponentMk l₂
    · exact (hS_x_l₂ p₁).trans ((ConnectedComponent.exact hC.symm).map φF₂)
    · let C := F₂.connectedComponentMk y
      have hvC_B : vComp C ∈ B₂ := Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr
        ⟨hC, Finset.mem_univ _⟩, rfl⟩
      have hadj : S.Adj (l₁, vComp C) (p₁, vComp C) := (hS_adj _ _).mpr
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          ((hE₄_iff _ _).mpr ⟨rfl, hvC_B, Or.inl ⟨rfl, rfl⟩⟩))))
      have hreach : F₂.Reachable (vComp C) y := ConnectedComponent.reachable_of_mem_supp C
        (hvComp_mem C) ConnectedComponent.connectedComponentMk_mem
      exact ((hS_l₁_y (vComp C)).trans hadj.reachable).trans (hreach.map φF₂)
  have hS_conn : S.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨(l₁, l₂), fun ⟨x, y⟩ ↦ ?_⟩
    by_cases hx1 : x = l₁
    · subst hx1; exact hS_l₁_y y
    · by_cases hx2 : x = p₁
      · subst hx2; exact hS_p₁_y y
      · by_cases hy : y = l₂
        · subst hy; exact hS_x_l₂ x
        · have hxA : x ∈ A₁ := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1,
            Finset.mem_univ _⟩⟩
          let φT₂' : T₂' →g S :=
            ⟨fun y' ↦ (x, y'.val), fun {y₁' y₂'} hadj ↦ (hS_adj _ _).mpr
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                ((hE₅_iff _ _).mpr ⟨rfl, hxA, hadj, y₁'.property, y₂'.property⟩))))⟩
          have hS_xp2_y : S.Reachable (x, p₂) (x, y) :=
            (hT₂'_tree.connected ⟨p₂, hlp₂_ne.symm⟩ ⟨y, hy⟩).map φT₂'
          let φF₁ : F₁ →g S := ⟨fun x' ↦ (x', p₂), fun hadj ↦ (hS_adj _ _).mpr
            (Finset.mem_union_right _ (Finset.mem_union_right _
              ((hE₆_iff _ _).mpr ⟨rfl, rfl, hadj⟩)))⟩
          have hS_xp2 : S.Reachable (l₁, l₂) (x, p₂) := by
            by_cases hD : F'.connectedComponentMk x = F'.connectedComponentMk l₁
            · obtain ⟨w⟩ := ConnectedComponent.exact hD
              rcases deleteEdges_reachable_or_endpoint F' s(l₁, p₁) w with hr | ⟨a, ha, hr⟩
              · exact (hS_l₁_y p₂).trans (hr.symm.map φF₁)
              · rcases Sym2.mem_iff.mp ha with rfl | rfl
                · exact (hS_l₁_y p₂).trans (hr.symm.map φF₁)
                · exact (hS_p₁_y p₂).trans (hr.symm.map φF₁)
            · let D := F'.connectedComponentMk x
              have huD_B : uComp D ∈ B₁ := Finset.mem_image.mpr ⟨D, Finset.mem_erase.mpr
                ⟨hD, Finset.mem_univ _⟩, rfl⟩
              have hadj : S.Adj (uComp D, l₂) (uComp D, p₂) := (hS_adj _ _).mpr
                (Finset.mem_union_left _ (Finset.mem_union_right _
                  ((hE₇_iff _ _).mpr ⟨rfl, huD_B, Or.inl ⟨rfl, rfl⟩⟩)))
              have hreach_F' : F'.Reachable (uComp D) x :=
                ConnectedComponent.reachable_of_mem_supp D
                  (huComp_mem D) ConnectedComponent.connectedComponentMk_mem
              have hn_uD : ¬ F'.Reachable (uComp D) l₁ :=
                fun hr ↦ hD (ConnectedComponent.sound (hreach_F'.symm.trans hr))
              obtain ⟨w⟩ := hreach_F'
              have hreach_F₁ := deleteEdges_reachable_of_not_reachable F' hF'_lp hn_uD w
              exact ((hS_x_l₂ (uComp D)).trans hadj.reachable).trans (hreach_F₁.map φF₁)
          exact hS_xp2.trans hS_xp2_y
  have hS_tree : S.IsTree := isTree_iff_connected_and_card.mpr (by
    refine ⟨hS_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    exact hS_card)
  let R := (G₁ □ G₂) \ S
  have hR_p₁ : ∀ y : V₂, R.Reachable (p₁, l₂) (p₁, y) := fun y ↦ by
    refine (hT₂.connected l₂ y).map ⟨fun y' ↦ (p₁, y'), fun hadj ↦
      show R.Adj _ _ from ⟨boxProd_adj.mpr (Or.inr ⟨hT₂G hadj, rfl⟩), fun hS ↦ ?_⟩⟩
    rcases hS_cases hS with h | h | h | h | h | h | h
    · exact hlp₁_ne h.1.symm
    · exact (hF₂K₂ h.2.2).2 hadj
    · have hp1A := h.2.1; simp only [A₁, Finset.mem_erase] at hp1A; exact hp1A.1 rfl
    · exact hB₁_ne_p h.2.1
    · exact hadj.ne (h.1.trans h.2.1.symm)
    · exact hadj.ne h.1
    · exact hadj.ne (h.1.trans h.2.1.symm)
  have hR_x_y : ∀ x : V₁, x ≠ l₁ → ∀ y : V₂, y ≠ l₂ → R.Reachable (p₁, l₂) (x, y) := by
    intro x hx y hy
    refine (hR_p₁ y).trans ((hT₁'_tree.connected ⟨p₁, hlp₁_ne.symm⟩ ⟨x, hx⟩).map
      ⟨fun x' ↦ (x'.val, y), fun {x₁' x₂'} hadj ↦
        show R.Adj _ _ from ⟨boxProd_adj.mpr (Or.inl ⟨hT₁G hadj, rfl⟩), fun hS ↦ ?_⟩⟩)
    rcases hS_cases hS with h | h | h | h | h | h | h
    · exact hadj.ne (Subtype.ext (h.1.trans h.2.1.symm))
    · exact hadj.ne (Subtype.ext (h.1.trans h.2.1.symm))
    · exact hadj.ne (Subtype.ext h.1)
    · exact hadj.ne (Subtype.ext h.1)
    · exact hy h.1
    · rcases h.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact x₁'.property h1; exact x₂'.property h2]
    · exact (hF₁K₁ h.2.2).2 hadj
  have hR_vert_p₂ : ∀ x : V₁, x ≠ l₁ → x ≠ p₁ → x ∉ B₁ → R.Adj (x, p₂) (x, l₂) := by
    intro x hx1 hx2 hxB
    refine show R.Adj _ _ from ⟨boxProd_adj.mpr (Or.inr ⟨hT₂G hT₂_lp.symm, rfl⟩), fun hS ↦ ?_⟩
    rcases hS_cases hS with h | h | h | h | h | h | h
    · exact hx1 h.1
    · exact hx2 h.1
    · exact h.2.2.2.2 rfl
    · exact hxB h.2.1
    · exact hlp₂_ne.symm h.1
    · exact hlp₂_ne.symm h.1
    · exact hlp₂_ne h.2.1
  have hR_horiz_p₁ : ∀ y : V₂, y ≠ l₂ → y ∉ B₂ → R.Adj (p₁, y) (l₁, y) := by
    intro y hyL hyB
    refine show R.Adj _ _ from ⟨boxProd_adj.mpr (Or.inl ⟨hT₁G hT₁_lp.symm, rfl⟩), fun hS ↦ ?_⟩
    rcases hS_cases hS with h | h | h | h | h | h | h
    · exact hlp₁_ne.symm h.1
    · exact hlp₁_ne h.2.1
    · exact hlp₁_ne.symm h.1
    · exact hlp₁_ne.symm h.1
    · exact hyL h.1
    · exact hyB h.2.1
    · exact (deleteEdges_adj.mp h.2.2).2 Sym2.eq_swap
  refine IsUpperEmbeddable.of_connected_cotree hSG hS_tree ⟨(p₁, l₂), fun a b hab hnS ↦ ?_⟩
  have hRab : R.Adj a b := ⟨hab, hnS⟩
  rcases boxProd_adj.mp hab with ⟨hG₁, hy_eq⟩ | ⟨hG₂, hx_eq⟩
  · have hxy_ne : a.1 ≠ b.1 := hG₁.ne
    by_cases hy : a.2 = l₂
    · have hby : b.2 = l₂ := hy_eq.symm.trans hy
      have hK₁ : K₁.Adj a.1 b.1 := ⟨hG₁, fun hT ↦ hnS ((hS_adj a b).mpr
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          ((hE₂_iff a b).mpr ⟨hy, hby, hT⟩)))))⟩
      by_cases ha1 : a.1 = p₁
      · rw [show a = (p₁, l₂) from Prod.ext ha1 hy]
      · by_cases ha_ok : a.1 ≠ l₁ ∧ a.1 ∉ B₁
        · exact (hR_x_y a.1 ha_ok.1 p₂ hlp₂_ne.symm).trans
            ((show a = (a.1, l₂) from Prod.ext rfl hy) ▸
              (hR_vert_p₂ a.1 ha_ok.1 ha1 ha_ok.2).reachable)
        · have hF'_ab : F'.Reachable a.1 b.1 := by
            rw [hF'_reach]; exact (Adj.reachable hK₁).mono le_sup_left
          have hb_ok : b.1 ≠ l₁ ∧ b.1 ≠ p₁ ∧ b.1 ∉ B₁ := by
            by_cases hal : a.1 = l₁
            · subst hal
              refine ⟨hxy_ne.symm, fun hbp ↦ hK₁.2 (hbp ▸ hT₁_lp), fun hbB ↦ ?_⟩
              exact ((hB₁_iff b.1).mp hbB).2 (ConnectedComponent.sound hF'_ab.symm)
            · have haB : a.1 ∈ B₁ := by tauto
              obtain ⟨ha_eq, ha_ne⟩ := (hB₁_iff a.1).mp haB
              have hmk : F'.connectedComponentMk b.1 = F'.connectedComponentMk a.1 :=
                ConnectedComponent.sound hF'_ab.symm
              refine ⟨fun hbl ↦ ha_ne (hmk.symm.trans (congrArg F'.connectedComponentMk hbl)),
                fun hbp ↦ ha_ne (hmk.symm.trans (congrArg F'.connectedComponentMk hbp) |>.trans
                  (ConnectedComponent.sound hF'_lp.symm.reachable)),
                fun hbB ↦ hxy_ne (ha_eq.trans ((congrArg uComp hmk).symm.trans
                  ((hB₁_iff b.1).mp hbB).1.symm))⟩
          have hb_reach : R.Reachable (p₁, l₂) (b.1, l₂) :=
            (hR_x_y b.1 hb_ok.1 p₂ hlp₂_ne.symm).trans
              (hR_vert_p₂ b.1 hb_ok.1 hb_ok.2.1 hb_ok.2.2).reachable
          exact hb_reach.trans ((show b = (b.1, l₂) from Prod.ext rfl hby) ▸ hRab.symm.reachable)
    · by_cases ha1 : a.1 = l₁
      · exact (hR_x_y b.1 (fun h ↦ hxy_ne (ha1.trans h.symm)) b.2 (hy_eq ▸ hy)).trans
          hRab.symm.reachable
      · exact hR_x_y a.1 ha1 a.2 hy
  · have hy_ne : a.2 ≠ b.2 := hG₂.ne
    by_cases hx : a.1 = l₁
    · have hbx : b.1 = l₁ := hx_eq.symm.trans hx
      have hK₂ : K₂.Adj a.2 b.2 := ⟨hG₂, fun hT ↦ hnS ((hS_adj a b).mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ((hE₁_iff a b).mpr ⟨hx, hbx, hT⟩))))))⟩
      have hC_eq : F₂.connectedComponentMk a.2 = F₂.connectedComponentMk b.2 := by
        rw [ConnectedComponent.eq, hF₂_reach]; exact hK₂.reachable
      by_cases ha_ok : a.2 ≠ l₂ ∧ a.2 ∉ B₂
      · exact (hR_p₁ a.2).trans
          ((show a = (l₁, a.2) from Prod.ext hx rfl) ▸
            (hR_horiz_p₁ a.2 ha_ok.1 ha_ok.2).reachable)
      · have hb_ok : b.2 ≠ l₂ ∧ b.2 ∉ B₂ := by
          by_cases hal : a.2 = l₂
          · refine ⟨fun hbl ↦ hy_ne (hal.trans hbl.symm), fun hbB ↦ ?_⟩
            exact ((hB₂_iff b.2).mp hbB).2
              (hC_eq.symm.trans (congrArg F₂.connectedComponentMk hal))
          · have haB : a.2 ∈ B₂ := by tauto
            obtain ⟨ha_eq, ha_ne⟩ := (hB₂_iff a.2).mp haB
            refine ⟨fun hbl ↦ ha_ne (hC_eq.trans (congrArg F₂.connectedComponentMk hbl)),
              fun hbB ↦ hy_ne (ha_eq.trans ((congrArg vComp hC_eq).trans
                ((hB₂_iff b.2).mp hbB).1.symm))⟩
        have hb_reach : R.Reachable (p₁, l₂) (l₁, b.2) :=
          (hR_p₁ b.2).trans (hR_horiz_p₁ b.2 hb_ok.1 hb_ok.2).reachable
        exact hb_reach.trans ((show b = (l₁, b.2) from Prod.ext hbx rfl) ▸ hRab.symm.reachable)
    · by_cases ha2 : a.2 = l₂
      · exact (hR_x_y b.1 (hx_eq ▸ hx) b.2 (fun h ↦ hy_ne (ha2.trans h.symm))).trans
          hRab.symm.reachable
      · exact hR_x_y a.1 hx a.2 ha2

end BoxProductUpper

end SimpleGraph
