module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Laman's Theorem and Planar Sparsity

Pure-formalization under standard Lean axioms of:
* Induced edge finsets, vertex support, and `(2, 3)`-tight sets (`SimpleGraph.edgeFinsetOn`,
  `SimpleGraph.edgeVertices`, `SimpleGraph.IsLamanTight`),
* The three-way tight set union lemma (`SimpleGraph.exists_isLamanTight_triple`),
* Henneberg inductive rigidity independence of Laman graphs
  (`SimpleGraph.IsLamanGraph.isRigidityIndep_two`), and
* Laman's theorem (`SimpleGraph.isRigidityIndep_two_iff_isLamanSparse`).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace

namespace SimpleGraph

open EuclideanGeometry

/-! ### 1. Induced Edge Finsets, Vertex Support, and Tight Sets -/

section EdgeFinsetOn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of edges of `G` with both endpoints in `S`. -/
def edgeFinsetOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S

theorem mem_edgeFinsetOn {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ G.edgeFinsetOn S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S :=
  Finset.mem_filter

theorem edgeFinsetOn_mk_mem {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    s(u, v) ∈ G.edgeFinsetOn S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [mem_edgeFinsetOn, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨h, hS⟩; exact ⟨h, hS u (Or.inl rfl), hS v (Or.inr rfl)⟩
  · rintro ⟨h, hu, hv⟩; refine ⟨h, ?_⟩; rintro w (rfl | rfl) <;> assumption

theorem edgeFinsetOn_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (S : Finset V) : G.edgeFinsetOn S ⊆ H.edgeFinsetOn S := by
  intro e he
  rw [mem_edgeFinsetOn] at he ⊢
  exact ⟨edgeFinset_mono hGH he.1, he.2⟩

theorem edgeFinsetOn_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinsetOn S ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

theorem edgeFinsetOn_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinsetOn Finset.univ = G.edgeFinset := by
  ext e; simp [mem_edgeFinsetOn]

theorem edgeFinsetOn_mono_set (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hAB : A ⊆ B) : G.edgeFinsetOn A ⊆ G.edgeFinsetOn B := by
  intro e he
  rw [mem_edgeFinsetOn] at he ⊢
  exact ⟨he.1, fun v hv ↦ hAB (he.2 v hv)⟩

theorem edgeFinsetOn_inter (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    G.edgeFinsetOn (A ∩ B) = G.edgeFinsetOn A ∩ G.edgeFinsetOn B := by
  ext e
  simp only [mem_edgeFinsetOn, Finset.mem_inter]
  aesop

theorem edgeFinsetOn_union_subset (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    G.edgeFinsetOn A ∪ G.edgeFinsetOn B ⊆ G.edgeFinsetOn (A ∪ B) := by
  intro e he
  rcases Finset.mem_union.mp he with hA | hB
  · exact G.edgeFinsetOn_mono_set Finset.subset_union_left hA
  · exact G.edgeFinsetOn_mono_set Finset.subset_union_right hB

theorem card_edgeFinsetOn_add_le (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (G.edgeFinsetOn A).card + (G.edgeFinsetOn B).card ≤
      (G.edgeFinsetOn (A ∪ B)).card + (G.edgeFinsetOn (A ∩ B)).card := by
  rw [← Finset.card_union_add_card_inter, ← edgeFinsetOn_inter]
  exact Nat.add_le_add_right (Finset.card_le_card (edgeFinsetOn_union_subset G A B)) _

theorem disjoint_edgeFinsetOn_of_card_inter_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hinter : (A ∩ B).card ≤ 1) :
    Disjoint (G.edgeFinsetOn A) (G.edgeFinsetOn B) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [edgeFinsetOn_mk_mem] at heA heB
    have hne : u ≠ v := heA.1.ne
    have hsub : ({u, v} : Finset V) ⊆ A ∩ B := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_inter]
      rcases hw with rfl | rfl
      · exact ⟨heA.2.1, heB.2.1⟩
      · exact ⟨heA.2.2, heB.2.2⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    omega

theorem card_edgeFinsetOn_eq_natCard_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : (G.edgeFinsetOn S).card = Nat.card (G.induce (S : Set V)).edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, card_edgeSet]
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he
      exact edgeFinsetOn_mk_mem.mpr ⟨he, u.property, v.property⟩
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, hu, hv⟩ := edgeFinsetOn_mk_mem.mp he
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr huv, rfl⟩

theorem isLamanSparse_iff_edgeFinsetOn (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsLamanSparse ↔ ∀ S : Finset V, 2 ≤ S.card → (G.edgeFinsetOn S).card ≤ 2 * S.card - 3 := by
  rw [isLamanSparse_iff]
  exact forall_congr' fun S ↦ imp_congr_right fun _ ↦ by
    rw [card_edgeFinsetOn_eq_natCard_induce]

/-- The finset of vertices incident to at least one edge in `F`. -/
def edgeVertices (F : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ F, v ∈ e

theorem mem_edgeVertices {F : Finset (Sym2 V)} {v : V} :
    v ∈ edgeVertices F ↔ ∃ e ∈ F, v ∈ e := by
  simp [edgeVertices]

@[simp] theorem edgeVertices_empty : edgeVertices (∅ : Finset (Sym2 V)) = ∅ := by
  ext v; simp [edgeVertices]

@[simp] theorem edgeFinsetOn_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinsetOn ∅ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v => simp [edgeFinsetOn_mk_mem]

theorem edgeVertices_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    edgeVertices F₁ ⊆ edgeVertices F₂ := fun _ hv ↦ by
  obtain ⟨e, he, hve⟩ := mem_edgeVertices.mp hv
  exact mem_edgeVertices.mpr ⟨e, h he, hve⟩

omit [Fintype V] [DecidableEq V] in
theorem edgeFinset_fromEdgeSet_eq_of_subset {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, and_iff_left_iff_imp]
  intro heF hdiag
  exact G.not_isDiag_of_mem_edgeSet (hF heF) hdiag

omit [Fintype V] [DecidableEq V] in
theorem fromEdgeSet_le_of_subset {G : SimpleGraph V} {E : Set (Sym2 V)} (hE : E ⊆ G.edgeSet) :
    SimpleGraph.fromEdgeSet E ≤ G := by
  intro u v huv
  rw [SimpleGraph.fromEdgeSet_adj] at huv
  exact G.mem_edgeSet.mp (hE huv.1)

/-- Tight set predicate in a `(2, 3)`-sparse graph: `|S| ≥ 2` and `|E_G(S)| = 2|S| - 3`. -/
def IsLamanTight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  2 ≤ S.card ∧ (G.edgeFinsetOn S).card = 2 * S.card - 3

theorem IsLamanTight.union_and_inter {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsLamanSparse) {A B : Finset V} (hA : G.IsLamanTight A) (hB : G.IsLamanTight B)
    (hinter : 2 ≤ (A ∩ B).card) :
    G.IsLamanTight (A ∪ B) ∧ G.IsLamanTight (A ∩ B) := by
  have hsp := (isLamanSparse_iff_edgeFinsetOn G).mp hG
  have hu2 : 2 ≤ (A ∪ B).card := hA.1.trans (Finset.card_le_card Finset.subset_union_left)
  have hle_u := hsp (A ∪ B) hu2
  have hle_i := hsp (A ∩ B) hinter
  have hsup := G.card_edgeFinsetOn_add_le A B
  have hcard := Finset.card_union_add_card_inter A B
  have hA1 := hA.1; have hA2 := hA.2; have hB1 := hB.1; have hB2 := hB.2
  exact ⟨⟨hu2, by omega⟩, ⟨hinter, by omega⟩⟩

/-- Three-way tight set union lemma: if `A, B, C` are tight sets of a `(2, 3)`-sparse graph `G`
with `a ∈ A ∩ C`, `b ∈ A ∩ B`, `c ∈ B ∩ C`, then there is a tight set `T` of `G` containing
`{a, b, c}` (namely `A ∪ B ∪ C` if all pairwise intersections have card 1, or one of
`A, B, C, A ∪ B, B ∪ C, C ∪ A`). -/
theorem exists_isLamanTight_triple {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsLamanSparse) {a b c : V}
    {A B C : Finset V} (hA : G.IsLamanTight A) (hB : G.IsLamanTight B) (hC : G.IsLamanTight C)
    (haA : a ∈ A) (hbA : b ∈ A) (hbB : b ∈ B) (hcB : c ∈ B) (hcC : c ∈ C) (haC : a ∈ C) :
    ∃ T : Finset V, G.IsLamanTight T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T := by
  by_cases hcA : c ∈ A
  · exact ⟨A, hA, haA, hbA, hcA⟩
  by_cases haB : a ∈ B
  · exact ⟨B, hB, haB, hbB, hcB⟩
  by_cases hbC : b ∈ C
  · exact ⟨C, hC, haC, hbC, hcC⟩
  by_cases hAB : 2 ≤ (A ∩ B).card
  · exact ⟨A ∪ B, (hA.union_and_inter hG hB hAB).1,
      Finset.mem_union_left _ haA, Finset.mem_union_left _ hbA, Finset.mem_union_right _ hcB⟩
  by_cases hBC : 2 ≤ (B ∩ C).card
  · exact ⟨B ∪ C, (hB.union_and_inter hG hC hBC).1,
      Finset.mem_union_right _ haC, Finset.mem_union_left _ hbB, Finset.mem_union_left _ hcB⟩
  by_cases hCA : 2 ≤ (C ∩ A).card
  · exact ⟨C ∪ A, (hC.union_and_inter hG hA hCA).1,
      Finset.mem_union_left _ haC, Finset.mem_union_right _ hbA, Finset.mem_union_left _ hcC⟩
  -- All three pairwise intersections have cardinality exactly 1
  have hAB1 : (A ∩ B).card = 1 := by
    have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hbA, hbB⟩⟩
    omega
  have hBC1 : (B ∩ C).card = 1 := by
    have hpos : 1 ≤ (B ∩ C).card := Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hcB, hcC⟩⟩
    omega
  have hCA1 : (C ∩ A).card = 1 := by
    have hpos : 1 ≤ (C ∩ A).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haC, haA⟩⟩
    omega
  have hAB_eq : A ∩ B = {b} := by
    refine (Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_inter.mpr ⟨hbA, hbB⟩, fun x hx ↦ ?_⟩)
    by_contra hxb
    have h2 : 2 ≤ (A ∩ B).card := by
      simpa [Finset.card_pair hxb] using
        Finset.card_le_card (show ({x, b} : Finset V) ⊆ A ∩ B by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hx
          · exact Finset.mem_inter.mpr ⟨hbA, hbB⟩)
    omega
  have hABC_empty : (A ∩ B) ∩ C = ∅ := by
    rw [hAB_eq, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter, Finset.mem_singleton] at hx
    exact hbC (hx.1 ▸ hx.2)
  have hU_card : (A ∪ B ∪ C).card + 3 = A.card + B.card + C.card := by
    have h1 := Finset.card_union_add_card_inter (A ∪ B) C
    have h2 := Finset.card_union_add_card_inter A B
    have h3 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
    have hdisj : Disjoint (A ∩ C) (B ∩ C) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      have heq : (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C := by
        ext x; simp only [Finset.mem_inter]; tauto
      rw [heq, hABC_empty]
    have h4 : ((A ∪ B) ∩ C).card = (C ∩ A).card + (B ∩ C).card := by
      rw [h3, Finset.card_union_of_disjoint hdisj, Finset.inter_comm A C]
    omega
  have hdAB := G.disjoint_edgeFinsetOn_of_card_inter_le_one (by omega : (A ∩ B).card ≤ 1)
  have hdBC := G.disjoint_edgeFinsetOn_of_card_inter_le_one (by omega : (B ∩ C).card ≤ 1)
  have hdAC : Disjoint (G.edgeFinsetOn A) (G.edgeFinsetOn C) :=
    (G.disjoint_edgeFinsetOn_of_card_inter_le_one (by omega : (C ∩ A).card ≤ 1)).symm
  have hdAB_C : Disjoint (G.edgeFinsetOn A ∪ G.edgeFinsetOn B) (G.edgeFinsetOn C) :=
    Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩
  have hsub : G.edgeFinsetOn A ∪ G.edgeFinsetOn B ∪ G.edgeFinsetOn C ⊆
      G.edgeFinsetOn (A ∪ B ∪ C) := by
    refine Finset.union_subset ?_ (G.edgeFinsetOn_mono_set Finset.subset_union_right)
    exact (G.edgeFinsetOn_union_subset A B).trans
      (G.edgeFinsetOn_mono_set Finset.subset_union_left)
  have hedge_ge : (G.edgeFinsetOn A).card + (G.edgeFinsetOn B).card + (G.edgeFinsetOn C).card ≤
      (G.edgeFinsetOn (A ∪ B ∪ C)).card := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdAB_C, Finset.card_union_of_disjoint hdAB] at h
    exact h
  have hU2 : 2 ≤ (A ∪ B ∪ C).card := by
    have hle : A.card ≤ (A ∪ B ∪ C).card :=
      Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
    exact hA.1.trans hle
  have hedge_le := ((isLamanSparse_iff_edgeFinsetOn G).mp hG) (A ∪ B ∪ C) hU2
  have hA1 := hA.1; have hA2 := hA.2; have hB1 := hB.1; have hB2 := hB.2
  have hC1 := hC.1; have hC2 := hC.2
  refine ⟨A ∪ B ∪ C, ⟨hU2, by omega⟩,
    Finset.mem_union_left _ (Finset.mem_union_left _ haA),
    Finset.mem_union_left _ (Finset.mem_union_left _ hbA),
    Finset.mem_union_right _ hcC⟩

/-- Adding a non-edge `s(a, b)` to a `(2, 3)`-sparse graph `G` preserves `(2, 3)`-sparsity iff no
tight set of `G` contains both `a` and `b`. -/
theorem isLamanSparse_sup_edge_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsLamanSparse) {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsLamanSparse ↔
      ∀ S : Finset V, G.IsLamanTight S → ¬ (a ∈ S ∧ b ∈ S) := by
  classical
  let H := G ⊔ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 V))
  have hedge : ∀ S : Finset V,
      H.edgeFinsetOn S =
        if a ∈ S ∧ b ∈ S then insert s(a, b) (G.edgeFinsetOn S) else G.edgeFinsetOn S := by
    intro S
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      by_cases hS : a ∈ S ∧ b ∈ S
      · simp only [hS, and_self, ↓reduceIte, Finset.mem_insert, edgeFinsetOn_mk_mem, H,
          SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨huv | ⟨hsym, _⟩, hu, hv⟩
          · exact Or.inr ⟨huv, hu, hv⟩
          · exact Or.inl hsym
        · rintro (hsym | ⟨huv, hu, hv⟩)
          · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inr ⟨rfl, hab⟩, hS.1, hS.2⟩
            · exact ⟨Or.inr ⟨Sym2.eq_swap, hab.symm⟩, hS.2, hS.1⟩
          · exact ⟨Or.inl huv, hu, hv⟩
      · simp only [hS, ↓reduceIte, edgeFinsetOn_mk_mem, H, SimpleGraph.sup_adj,
          SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨huv | ⟨hsym, _⟩, hu, hv⟩
          · exact ⟨huv, hu, hv⟩
          · exfalso
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hS ⟨hu, hv⟩
            · exact hS ⟨hv, hu⟩
        · rintro ⟨huv, hu, hv⟩; exact ⟨Or.inl huv, hu, hv⟩
  have hnotmem : ∀ S : Finset V, s(a, b) ∉ G.edgeFinsetOn S := fun S h ↦
    hnadj (edgeFinsetOn_mk_mem.mp h).1
  rw [isLamanSparse_iff_edgeFinsetOn]
  have hGsp := (isLamanSparse_iff_edgeFinsetOn G).mp hG
  constructor
  · intro hH S hStight hmem
    have hcard := hH S hStight.1
    rw [hedge S, ite_eq_left hmem, Finset.card_insert_of_notMem (hnotmem S), hStight.2] at hcard
    omega
  · intro hno S hS2
    rw [hedge S]
    by_cases hmem : a ∈ S ∧ b ∈ S
    · rw [ite_eq_left hmem, Finset.card_insert_of_notMem (hnotmem S)]
      have hle := hGsp S hS2
      have hne : (G.edgeFinsetOn S).card ≠ 2 * S.card - 3 := fun heq ↦
        hno S ⟨hS2, heq⟩ hmem
      omega
    · rw [ite_eq_right hmem]; exact hGsp S hS2

/-- If `a ≠ b` and either `G.Adj a b` or adding `s(a, b)` destroys `(2, 3)`-sparsity, then some
tight set of `G` contains both `a` and `b`. -/
theorem exists_isLamanTight_of_adj_or_not_sparse {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsLamanSparse) {a b : V} (hab : a ≠ b)
    (h : G.Adj a b ∨ ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsLamanSparse) :
    ∃ S : Finset V, G.IsLamanTight S ∧ a ∈ S ∧ b ∈ S := by
  by_cases hadj : G.Adj a b
  · refine ⟨{a, b}, ⟨by simp [Finset.card_pair hab], ?_⟩, by simp, by simp⟩
    have heq : G.edgeFinsetOn {a, b} = {s(a, b)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [edgeFinsetOn_mk_mem, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huv, rfl | rfl, rfl | rfl⟩
          · exact (huv.ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv.ne rfl).elim
        · intro hs
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hadj, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨hadj.symm, Or.inr rfl, Or.inl rfl⟩
    rw [heq, Finset.card_singleton, Finset.card_pair hab]
  · have hns : ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsLamanSparse := h.resolve_left hadj
    rw [isLamanSparse_sup_edge_iff hG hab hadj] at hns
    push Not at hns
    obtain ⟨S, hSt, ha, hb⟩ := hns
    exact ⟨S, hSt, ha, hb⟩

end EdgeFinsetOn

/-! ### 2. Laman's Theorem -/

section LamanTheorem

private lemma isRigidityIndep_induce_of_isRigidityIndep {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.IsRigidityIndep d) (S : Set V) :
    (G.induce S).IsRigidityIndep d := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  have hpS : IsGenericConfig (p ∘ (Subtype.val : S → V)) :=
    hp.comp_injective (fun _ _ h ↦ Subtype.ext h)
  rw [isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero (G.induce S) hpS]
  intro ω hω
  let ω' : V → V → ℝ := fun u v ↦
    if hu : u ∈ S then if hv : v ∈ S then ω ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
  have hω'_eq : IsEquilibriumStress G p ω' := by
    refine ⟨⟨fun u v ↦ ?_, fun u v huv ↦ ?_⟩, fun u ↦ ?_⟩
    · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [ω', hu, hv, ↓reduceDIte]; exact hω.1.symm ⟨u, hu⟩ ⟨v, hv⟩
      · simp [ω', hu, hv]
      · simp [ω', hu, hv]
      · simp [ω', hu]
    · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [ω', hu, hv, ↓reduceDIte]
        exact hω.1.eq_zero_of_not_adj (fun h ↦ huv h)
      · simp [ω', hu, hv]
      · simp [ω', hu]
      · simp [ω', hu]
    · by_cases hu : u ∈ S
      · have hsum : (∑ v : V, ω' u v • (p u - p v)) =
            ∑ v : S, ω ⟨u, hu⟩ v • (p u - p v.val) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ v ∈ S)]
          have h2 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ v ∈ S),
              ω' u v • (p u - p v) = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              have hnv := (Finset.mem_filter.mp hv).2
              simp [ω', hu, hnv]
          rw [h2, add_zero]
          refine Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun v _ ↦ ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩, rfl⟩) ?_
          intro v hv
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).2
          simp [ω', hu, hvS]
        rw [hsum]
        exact hω.2 ⟨u, hu⟩
      · exact Finset.sum_eq_zero fun v _ ↦ by simp [ω', hu]
  have hω'_zero := (isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero G hp).mp hG ω' hω'_eq
  ext u v
  have h := congr_fun (congr_fun hω'_zero u.val) v.val
  simpa [ω', u.property, v.property] using h

/-- Forward direction of Laman's theorem: every $\mathcal{R}_2$-independent graph is
`(2, 3)`-sparse. -/
theorem IsRigidityIndep.isLamanSparse {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsRigidityIndep 2) : G.IsLamanSparse := by
  let _ : Fintype V := Fintype.ofFinite V
  intro S hS2
  have hind := isRigidityIndep_induce_of_isRigidityIndep hG (S : Set V)
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet] at hind
  rw [← hind]
  by_cases hS3 : 3 ≤ S.card
  · have hle := (G.induce (S : Set V)).rigidityRank_add_choose_le (d := 2)
      (by simpa [Fintype.card_coe] using hS3)
    have hch : (2 + 1).choose 2 = 3 := by decide
    have hc : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    rw [hch, hc] at hle
    omega
  · have h2 : S.card = 2 := by omega
    have hcard_le : Nat.card (G.induce (S : Set V)).edgeSet ≤ 1 := by
      classical
      rw [Nat.card_eq_fintype_card, card_edgeSet]
      have h1 := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
      have hc : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
      rw [hc, h2] at h1
      simpa using h1
    omega

private lemma finrank_equilibriumStressSubmodule_comap_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {f : W → V} (hf : Function.Injective f)
    (hcov : ∀ u v : V, G.Adj u v → u ∈ Set.range f ∧ v ∈ Set.range f)
    {d : ℕ} (p : V → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (equilibriumStressSubmodule (G.comap f) (p ∘ f)) =
      Module.finrank ℝ (equilibriumStressSubmodule G p) := by
  classical
  let toFun : (W → W → ℝ) → (V → V → ℝ) := fun ω u v ↦
    if hu : ∃ a : W, f a = u then if hv : ∃ b : W, f b = v then ω hu.choose hv.choose else 0 else 0
  have hto_apply : ∀ (ω : W → W → ℝ) (a b : W), toFun ω (f a) (f b) = ω a b := fun ω a b ↦ by
    have ha : ∃ x : W, f x = f a := ⟨a, rfl⟩
    have hb : ∃ y : W, f y = f b := ⟨b, rfl⟩
    simp only [toFun, ha, hb, ↓reduceDIte]
    rw [hf ha.choose_spec, hf hb.choose_spec]
  have hto_zero_left : ∀ (ω : W → W → ℝ) (u v : V), u ∉ Set.range f → toFun ω u v = 0 :=
    fun ω u v hu ↦ by simp only [toFun, show ¬ ∃ a : W, f a = u from hu, ↓reduceDIte]
  have hto_zero_right : ∀ (ω : W → W → ℝ) (u v : V), v ∉ Set.range f → toFun ω u v = 0 :=
    fun ω u v hv ↦ by
      by_cases hu : ∃ a : W, f a = u
      · simp only [toFun, hu, show ¬ ∃ b : W, f b = v from hv, ↓reduceDIte]
      · simp only [toFun, hu, ↓reduceDIte]
  have hto_mem : ∀ ω ∈ equilibriumStressSubmodule (G.comap f) (p ∘ f),
      toFun ω ∈ equilibriumStressSubmodule G p := by
    intro ω hω
    refine ⟨⟨fun u v ↦ ?_, fun u v huv ↦ ?_⟩, fun u ↦ ?_⟩
    · by_cases hu : u ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hu
        by_cases hv : v ∈ Set.range f
        · obtain ⟨b, rfl⟩ := hv
          rw [hto_apply, hto_apply]; exact hω.1.symm a b
        · rw [hto_zero_right _ _ _ hv, hto_zero_left _ _ _ hv]
      · rw [hto_zero_left _ _ _ hu, hto_zero_right _ _ _ hu]
    · by_cases hu : u ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hu
        by_cases hv : v ∈ Set.range f
        · obtain ⟨b, rfl⟩ := hv
          rw [hto_apply]; exact hω.1.eq_zero_of_not_adj huv
        · exact hto_zero_right _ _ _ hv
      · exact hto_zero_left _ _ _ hu
    · by_cases hu : u ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hu
        have hsum : (∑ v : V, toFun ω (f a) v • (p (f a) - p v)) =
            ∑ b : W, ω a b • (p (f a) - p (f b)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ v ∈ Set.range f)]
          have h2 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ Set.range f),
              toFun ω (f a) v • (p (f a) - p v) = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              rw [hto_zero_right _ _ _ (Finset.mem_filter.mp hv).2, zero_smul]
          rw [h2, add_zero]
          symm
          refine Finset.sum_bij (fun b _ ↦ f b)
            (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, rfl⟩⟩)
            (fun _ _ _ _ h ↦ hf h)
            (fun v hv ↦ by
              obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hv).2
              exact ⟨b, Finset.mem_univ _, rfl⟩)
            (fun b _ ↦ by rw [hto_apply])
        rw [hsum]; exact hω.2 a
      · exact Finset.sum_eq_zero fun v _ ↦ by rw [hto_zero_left _ _ _ hu, zero_smul]
  have hinv_mem : ∀ ω ∈ equilibriumStressSubmodule G p,
      (fun a b : W ↦ ω (f a) (f b)) ∈ equilibriumStressSubmodule (G.comap f) (p ∘ f) := by
    intro ω hω
    refine ⟨⟨fun a b ↦ hω.1.symm (f a) (f b), fun a b hab ↦ hω.1.eq_zero_of_not_adj hab⟩,
      fun a ↦ ?_⟩
    have hsum : (∑ b : W, ω (f a) (f b) • (p (f a) - p (f b))) =
        ∑ v : V, ω (f a) v • (p (f a) - p v) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ v ∈ Set.range f)]
      have h2 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ Set.range f),
          ω (f a) v • (p (f a) - p v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hnv : v ∉ Set.range f := (Finset.mem_filter.mp hv).2
          have hna : ¬ G.Adj (f a) v := fun hadj ↦ hnv (hcov (f a) v hadj).2
          rw [hω.1.eq_zero_of_not_adj hna, zero_smul]
      rw [h2, add_zero]
      refine Finset.sum_bij (fun b _ ↦ f b)
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, rfl⟩⟩)
        (fun _ _ _ _ h ↦ hf h)
        (fun v hv ↦ by
          obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hv).2
          exact ⟨b, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    dsimp only [Function.comp_apply]
    rw [hsum]; exact hω.2 (f a)
  let eStress : equilibriumStressSubmodule (G.comap f) (p ∘ f) ≃ₗ[ℝ]
      equilibriumStressSubmodule G p :=
    { toFun := fun x ↦ ⟨toFun x.val, hto_mem x.val x.property⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun u ↦ funext fun v ↦ by
        by_cases hu : u ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hu
          by_cases hv : v ∈ Set.range f
          · obtain ⟨b, rfl⟩ := hv
            simp only [Submodule.coe_add, Pi.add_apply, hto_apply]
          · simp only [Submodule.coe_add, Pi.add_apply, hto_zero_right _ _ _ hv, add_zero]
        · simp only [Submodule.coe_add, Pi.add_apply, hto_zero_left _ _ _ hu, add_zero]
      map_smul' := fun c x ↦ Subtype.ext <| funext fun u ↦ funext fun v ↦ by
        by_cases hu : u ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hu
          by_cases hv : v ∈ Set.range f
          · obtain ⟨b, rfl⟩ := hv
            simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, hto_apply]
          · simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, hto_zero_right _ _ _ hv,
              smul_zero]
        · simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, hto_zero_left _ _ _ hu,
            smul_zero]
      invFun := fun x ↦ ⟨fun a b ↦ x.val (f a) (f b), hinv_mem x.val x.property⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun a ↦ funext fun b ↦ hto_apply x.val a b
      right_inv := fun x ↦ Subtype.ext <| funext fun u ↦ funext fun v ↦ by
        dsimp only
        by_cases hu : u ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hu
          by_cases hv : v ∈ Set.range f
          · obtain ⟨b, rfl⟩ := hv
            exact hto_apply (fun a b ↦ x.val (f a) (f b)) a b
          · rw [hto_zero_right (fun a b ↦ x.val (f a) (f b)) (f a) v hv]
            exact (x.property.1.eq_zero_of_not_adj fun hadj ↦ hv (hcov (f a) v hadj).2).symm
        · rw [hto_zero_left (fun a b ↦ x.val (f a) (f b)) u v hu]
          exact (x.property.1.eq_zero_of_not_adj fun hadj ↦ hu (hcov u v hadj).1).symm }
  exact eStress.finrank_eq

private lemma rigidityRank_comap_eq_of_range {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {f : W → V} (hf : Function.Injective f)
    (hcov : ∀ u v : V, G.Adj u v → u ∈ Set.range f ∧ v ∈ Set.range f) (d : ℕ) :
    (G.comap f).rigidityRank d = G.rigidityRank d := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  have hpW : IsGenericConfig (p ∘ f) := hp.comp_injective hf
  have hcard : Nat.card (G.comap f).edgeSet = Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet, card_edgeSet]
    refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        exact mem_edgeFinset.mpr he
    · intro e₁ _ e₂ _ h; exact Sym2.map.injective hf h
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hcov u v he
        exact ⟨s(a, b), mem_edgeFinset.mpr he, rfl⟩
  have hsumG := finrank_equilibriumStressSubmodule_add_rigidityRank_of_isGenericConfig G hp
  have hsumW := finrank_equilibriumStressSubmodule_add_rigidityRank_of_isGenericConfig
    (G.comap f) hpW
  have hfin := finrank_equilibriumStressSubmodule_comap_eq hf hcov p
  rw [hfin, hcard] at hsumW
  omega

/-- Removing isolated vertices does not change `rigidityRank d` (or: the induced graph on any
superset `S` of all edge endpoints has the same `rigidityRank d`). -/
theorem rigidityRank_induce_eq_of_edgeSet_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : edgeVertices G.edgeFinset ⊆ S) (d : ℕ) :
    (G.induce (S : Set V)).rigidityRank d = G.rigidityRank d := by
  have hcov : ∀ u v : V, G.Adj u v →
      u ∈ Set.range (Subtype.val : ↥(S : Set V) → V) ∧
      v ∈ Set.range (Subtype.val : ↥(S : Set V) → V) := by
    intro u v huv
    have hu : u ∈ S := hS (mem_edgeVertices.mpr ⟨s(u, v), mem_edgeFinset.mpr huv, by simp⟩)
    have hv : v ∈ S := hS (mem_edgeVertices.mpr ⟨s(u, v), mem_edgeFinset.mpr huv, by simp⟩)
    exact ⟨⟨⟨u, hu⟩, rfl⟩, ⟨⟨v, hv⟩, rfl⟩⟩
  exact rigidityRank_comap_eq_of_range (f := (Subtype.val : ↥(S : Set V) → V))
    Subtype.val_injective hcov d

/-- Auxiliary: pick a point in `ℝ²` not collinear with two distinct points `x, y`. -/
private lemma exists_not_collinear_pair {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ∃ z : EuclideanSpace ℝ (Fin 2), ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let w : EuclideanSpace ℝ (Fin 2) := y - x
  have hw : w ≠ 0 := sub_ne_zero.mpr hxy.symm
  let Jw : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(w 1), w 0]
  refine ⟨x + Jw, ?_⟩
  rw [not_collinear_iff_linearIndependent_sub, Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 * (-(w 1)) + c 1 * (-(w 1) - w 0) = 0 := by
    have h := congr_fun (congrArg WithLp.ofLp hc) 0
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Jw, w] at h ⊢
    linarith
  have h1 : c 0 * (w 0) + c 1 * (w 0 - w 1) = 0 := by
    have h := congr_fun (congrArg WithLp.ofLp hc) 1
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Jw, w] at h ⊢
    linarith
  have hdet : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h0s
    apply hw
    ext i
    fin_cases i
    · change w 0 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    · change w 1 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
  have hc1 : c 1 = 0 := by
    have : c 1 * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
      linear_combination -(w 0) * h0 - (w 1) * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hc0 : c 0 = 0 := by
    rw [hc1] at h0 h1
    have : c 0 * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
      linear_combination -(w 1) * h0 + (w 0) * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  intro i; fin_cases i <;> assumption

/-- Auxiliary: three distinct vertices under a generic planar configuration are not collinear. -/
private lemma not_collinear_of_isGenericConfig {V : Type*}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsGenericConfig p)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro hcol
  let s : Finset V := {a, b, c}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have haff : AffineIndependent ℝ (fun x : s ↦ p x.val) :=
    hp.inGeneralPosition s (by omega)
  have hspan_top : affineSpan ℝ (Set.range (fun x : s ↦ p x.val)) = ⊤ :=
    haff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hs_card])
  have hrange : Set.range (fun x : s ↦ p x.val) =
      ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, Finset.mem_insert, Finset.mem_singleton, s,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
  rw [hrange] at hspan_top
  have hdim := hcol.finrank_le_one
  rw [← direction_affineSpan, hspan_top, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at hdim
  omega

/-- Every Laman graph is $\mathcal{R}_2$-independent (backward direction of Laman's theorem for
tight graphs), proved by strong induction on `Fintype.card V` via Henneberg 0- and 1-reductions. -/
theorem IsLamanGraph.isRigidityIndep_two :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (_ : Fintype.card V = n)
      {G : SimpleGraph V} (_ : G.IsLamanGraph), G.IsRigidityIndep 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ hcard G hG
    classical
    by_cases hn3 : n ≤ 3
    · exact isRigidityIndep_of_card_le G (by omega)
    have hn4 : 4 ≤ Fintype.card V := by omega
    obtain ⟨v, hvdeg⟩ := exists_degree_eq_two_or_three_of_isLamanGraph hG (by omega)
    let V' := {u : V // u ≠ v}
    have hV'card : Fintype.card V' = n - 1 := by
      change Fintype.card {u : V // ¬ u = v} = n - 1
      have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = v)
      have h2 := Fintype.card_subtype_eq v
      omega
    let eOpt : Option V' ≃ V :=
      { toFun := fun | none => v | some u => u.val
        invFun := fun u => if h : u = v then none else some ⟨u, h⟩
        left_inv := fun | none => by simp | some u => by simp [u.property]
        right_inv := fun u => by by_cases h : u = v <;> simp [h] }
    let H₀ : SimpleGraph V' := G.induce {u : V | u ≠ v}
    rcases hvdeg with hdeg2 | hdeg3
    · -- Case 1: degree-2 vertex v -> Henneberg 0-reduction
      have hcard_nb : (G.neighborFinset v).card = 2 := by rwa [G.card_neighborFinset_eq_degree]
      obtain ⟨a₀, b₀, hab₀, hnb_eq⟩ := Finset.card_eq_two.mp hcard_nb
      have hav : a₀ ≠ v :=
        ((G.mem_neighborFinset v a₀).mp (hnb_eq ▸ by simp : a₀ ∈ G.neighborFinset v)).ne'
      have hbv : b₀ ≠ v :=
        ((G.mem_neighborFinset v b₀).mp (hnb_eq ▸ by simp : b₀ ∈ G.neighborFinset v)).ne'
      let a : V' := ⟨a₀, hav⟩
      let b : V' := ⟨b₀, hbv⟩
      have hab : a ≠ b := fun h ↦ hab₀ (congrArg Subtype.val h)
      have hiso : H₀.hennebergZeroExt a b ≃g G :=
        { toEquiv := eOpt
          map_rel_iff' := fun {x y} ↦ by
            cases x with
            | none =>
              cases y with
              | none => simp [eOpt]
              | some u =>
                simp only [hennebergZeroExt_adj_none_some, eOpt, Equiv.coe_fn_mk]
                have hmem : u.val ∈ G.neighborFinset v ↔ G.Adj v u.val :=
                    G.mem_neighborFinset v u.val
                rw [← hmem, hnb_eq, Finset.mem_insert, Finset.mem_singleton]
                rcases u with ⟨u, huv⟩
                simp [V', a, b]
            | some u =>
              cases y with
              | none =>
                simp only [hennebergZeroExt_adj_some_none, eOpt, Equiv.coe_fn_mk]
                have hmem : u.val ∈ G.neighborFinset v ↔ G.Adj v u.val :=
                    G.mem_neighborFinset v u.val
                rw [G.adj_comm, ← hmem, hnb_eq, Finset.mem_insert, Finset.mem_singleton]
                rcases u with ⟨u, huv⟩
                simp [V', a, b]
              | some w => rfl }
      have hH₀_lam : H₀.IsLamanGraph :=
        (isLamanGraph_hennebergZeroExt_iff H₀ (by omega) hab).mp (hiso.isLamanGraph_iff.mpr hG)
      have hH₀_ind : H₀.IsRigidityIndep 2 := ih (n - 1) (by omega) hV'card hH₀_lam
      obtain ⟨p₀, hp₀⟩ := EuclideanGeometry.exists_isGenericConfig V' 2
      have hH₀_rig : IsInfinitesimallyRigid H₀ p₀ := by
        rw [isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig H₀ (by omega) hp₀,
          (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet H₀ 2).mp hH₀_ind, hH₀_lam.2.2]
        have hch : (2 + 1).choose 2 = 3 := by decide
        omega
      have hpa_ne : p₀ a ≠ p₀ b := fun h ↦ hab (hp₀.injective (by decide) h)
      obtain ⟨q_v, hnc⟩ := exists_not_collinear_pair hpa_ne
      have hG_rig : IsInfinitesimallyRigid (H₀.hennebergZeroExt a b) (extendConfig p₀ q_v) :=
        (isInfinitesimallyRigid_hennebergZeroExt_iff_of_not_collinear H₀ p₀ hnc).mpr hH₀_rig
      have haff : affineSpan ℝ (Set.range (extendConfig p₀ q_v)) = ⊤ := by
        have hsub : Set.range p₀ ⊆ Set.range (extendConfig p₀ q_v) := by
          rintro x ⟨u, rfl⟩; exact ⟨some u, rfl⟩
        exact eq_top_iff.mpr ((hp₀.affineSpan_eq_top (by omega)) ▸ affineSpan_mono ℝ hsub)
      have hfin : Module.finrank ℝ (LinearMap.range
          (asimowRothRigidityMap (H₀.hennebergZeroExt a b) (extendConfig p₀ q_v))) =
          2 * Fintype.card (Option V') - 3 := by
        have h := (isInfinitesimallyRigid_iff_finrank_range_eq _ haff).mp hG_rig
        have hcardO : Fintype.card (Option V') = n := by rw [Fintype.card_option]; omega
        norm_num at h
        omega
      have hrk_ge : 2 * Fintype.card (Option V') - 3 ≤ (H₀.hennebergZeroExt a b).rigidityRank 2 :=
        hfin ▸ finrank_range_asimowRothRigidityMap_le_rigidityRank _ _
      have hrk_le := (H₀.hennebergZeroExt a b).rigidityRank_le_card_edgeSet 2
      have hlam_ext : (H₀.hennebergZeroExt a b).IsLamanGraph := hiso.isLamanGraph_iff.mpr hG
      have hrk_eq : (H₀.hennebergZeroExt a b).rigidityRank 2 =
          Nat.card (H₀.hennebergZeroExt a b).edgeSet := by
        have := hlam_ext.2.2; omega
      exact (hiso.isRigidityIndep_iff 2).mp
        ((isRigidityIndep_iff_rigidityRank_eq_card_edgeSet _ 2).mpr hrk_eq)
    · -- Case 2: degree-3 vertex v -> Henneberg 1-reduction via 3-way tight set lemma
      have hcard_nb : (G.neighborFinset v).card = 3 := by rwa [G.card_neighborFinset_eq_degree]
      obtain ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, hnb_eq⟩ := Finset.card_eq_three.mp hcard_nb
      have hav : a₀ ≠ v :=
        ((G.mem_neighborFinset v a₀).mp (hnb_eq ▸ by simp : a₀ ∈ G.neighborFinset v)).ne'
      have hbv : b₀ ≠ v :=
        ((G.mem_neighborFinset v b₀).mp (hnb_eq ▸ by simp : b₀ ∈ G.neighborFinset v)).ne'
      have hcv : c₀ ≠ v :=
        ((G.mem_neighborFinset v c₀).mp (hnb_eq ▸ by simp : c₀ ∈ G.neighborFinset v)).ne'
      let a : V' := ⟨a₀, hav⟩
      let b : V' := ⟨b₀, hbv⟩
      let c : V' := ⟨c₀, hcv⟩
      have hab : a ≠ b := fun h ↦ hab₀ (congrArg Subtype.val h)
      have hac : a ≠ c := fun h ↦ hac₀ (congrArg Subtype.val h)
      have hbc : b ≠ c := fun h ↦ hbc₀ (congrArg Subtype.val h)
      have hH₀_sparse : H₀.IsLamanSparse := by
        intro S hS2
        let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
        have hSc : S'.card = S.card := Finset.card_map _
        have hle := ((isLamanSparse_iff_edgeFinsetOn G).mp hG.2.1) S' (hSc ▸ hS2)
        rw [← card_edgeFinsetOn_eq_natCard_induce]
        have heq : (H₀.edgeFinsetOn S).card = (G.edgeFinsetOn S').card := by
          refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
          · intro e he
            induction e using Sym2.inductionOn with
            | _ u w =>
              obtain ⟨huw, hu, hw⟩ := edgeFinsetOn_mk_mem.mp he
              exact edgeFinsetOn_mk_mem.mpr ⟨huw,
                Finset.mem_map.mpr ⟨u, hu, rfl⟩, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
          · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
          · intro e he
            induction e using Sym2.inductionOn with
            | _ u w =>
              obtain ⟨huw, hu, hw⟩ := edgeFinsetOn_mk_mem.mp he
              obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
              obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
              exact ⟨s(u', w'), edgeFinsetOn_mk_mem.mpr ⟨huw, hu', hw'⟩, rfl⟩
        omega
      -- Helper: no tight set T of H₀ can contain all three of a, b, c
      have hno_triple : ∀ T : Finset V', H₀.IsLamanTight T → ¬ (a ∈ T ∧ b ∈ T ∧ c ∈ T) := by
        intro T hTt ⟨haT, hbT, hcT⟩
        let S' : Finset V := insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hv_not : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          rintro ⟨u, _, hu⟩; exact u.property hu
        have hS'card : S'.card = T.card + 1 := by
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_map]
        let E_old : Finset (Sym2 V) :=
          (H₀.edgeFinsetOn T).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        let E_new : Finset (Sym2 V) := {s(v, a₀), s(v, b₀), s(v, c₀)}
        have hdisj : Disjoint E_old E_new := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he1
          induction e' using Sym2.inductionOn with
          | _ u w =>
            simp only [E_new, Finset.mem_insert, Finset.mem_singleton] at he2
            rcases he2 with h | h | h <;>
              rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨_, hw⟩
            · exact u.property hu
            · exact w.property hw
            · exact u.property hu
            · exact w.property hw
            · exact u.property hu
            · exact w.property hw
        have hE_old_sub : E_old ⊆ G.edgeFinsetOn S' := by
          intro e he
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
          induction e' using Sym2.inductionOn with
          | _ u w =>
            obtain ⟨huw, hu, hw⟩ := edgeFinsetOn_mk_mem.mp he'
            exact edgeFinsetOn_mk_mem.mpr ⟨huw,
              Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, hu, rfl⟩),
              Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w, hw, rfl⟩)⟩
        have hE_new_sub : E_new ⊆ G.edgeFinsetOn S' := by
          intro e he
          simp only [E_new, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact edgeFinsetOn_mk_mem.mpr
              ⟨(G.mem_neighborFinset v a₀).mp (hnb_eq ▸ by simp), Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, haT, rfl⟩)⟩
          · exact edgeFinsetOn_mk_mem.mpr
              ⟨(G.mem_neighborFinset v b₀).mp (hnb_eq ▸ by simp), Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hbT, rfl⟩)⟩
          · exact edgeFinsetOn_mk_mem.mpr
              ⟨(G.mem_neighborFinset v c₀).mp (hnb_eq ▸ by simp), Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨c, hcT, rfl⟩)⟩
        have hE_new_card : E_new.card = 3 := by
          have h1 : s(v, a₀) ≠ s(v, b₀) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hab₀ h'
            · exact hbv h'.symm
          have h2 : s(v, a₀) ≠ s(v, c₀) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hac₀ h'
            · exact hcv h'.symm
          have h3 : s(v, b₀) ≠ s(v, c₀) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hbc₀ h'
            · exact hcv h'.symm
          rw [Finset.card_insert_of_notMem, Finset.card_pair h3]
          simp [h1, h2]
        have hle_G := ((isLamanSparse_iff_edgeFinsetOn G).mp hG.2.1) S' (by have := hTt.1; omega)
        have hge_G := Finset.card_le_card (Finset.union_subset hE_old_sub hE_new_sub)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hTt.2, hE_new_card] at hge_G
        have := hTt.1
        omega
      -- Therefore at least one pair among {a, b, c} is a non-edge whose addition stays sparse
      have hex_pair : ∃ x y z : V', ({x, y, z} : Finset V') = {a, b, c} ∧
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ H₀.Adj x y ∧
          (H₀ ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).IsLamanSparse := by
        by_contra! hall
        have h1 := exists_isLamanTight_of_adj_or_not_sparse hH₀_sparse hab (by
          by_cases hadj : H₀.Adj a b
          · exact Or.inl hadj
          · exact Or.inr (hall a b c rfl hab hac hbc hadj))
        have h2 := exists_isLamanTight_of_adj_or_not_sparse hH₀_sparse hbc (by
          by_cases hadj : H₀.Adj b c
          · exact Or.inl hadj
          · exact Or.inr (hall b c a (by ext u; simp; tauto) hbc hab.symm hac.symm hadj))
        have h3 := exists_isLamanTight_of_adj_or_not_sparse hH₀_sparse hac.symm (by
          by_cases hadj : H₀.Adj c a
          · exact Or.inl hadj
          · exact Or.inr (hall c a b (by ext u; simp; tauto) hac.symm hbc.symm hab hadj))
        obtain ⟨A, hA, haA, hbA⟩ := h1
        obtain ⟨B, hB, hbB, hcB⟩ := h2
        obtain ⟨C, hC, hcC, haC⟩ := h3
        obtain ⟨T, hTt, haT, hbT, hcT⟩ :=
          exists_isLamanTight_triple hH₀_sparse hA hB hC haA hbA hbB hcB hcC haC
        exact hno_triple T hTt ⟨haT, hbT, hcT⟩
      obtain ⟨x, y, z, hset_eq, hxy, hxz, hyz, hnadj, hH₁_sparse⟩ := hex_pair
      let H₁ : SimpleGraph V' := H₀ ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      have hH₁_xy : H₁.Adj x y := Or.inr ⟨rfl, hxy⟩
      have hiso : H₁.hennebergOneExt x y z ≃g G :=
        { toEquiv := eOpt
          map_rel_iff' := fun {p q} ↦ by
            cases p with
            | none =>
              cases q with
              | none => simp [eOpt]
              | some u =>
                simp only [hennebergOneExt_adj_none_some, eOpt, Equiv.coe_fn_mk]
                have hmem : u ∈ ({x, y, z} : Finset V') ↔ u = x ∨ u = y ∨ u = z := by simp
                rw [← hmem, hset_eq]
                have hnb : u.val ∈ G.neighborFinset v ↔ G.Adj v u.val :=
                    G.mem_neighborFinset v u.val
                rw [← hnb, hnb_eq]
                rcases u with ⟨u, huv⟩
                simp [V', a, b, c]
            | some u =>
              cases q with
              | none =>
                simp only [hennebergOneExt_adj_some_none, eOpt, Equiv.coe_fn_mk]
                have hmem : u ∈ ({x, y, z} : Finset V') ↔ u = x ∨ u = y ∨ u = z := by simp
                rw [← hmem, hset_eq]
                have hnb : u.val ∈ G.neighborFinset v ↔ G.Adj v u.val :=
                    G.mem_neighborFinset v u.val
                rw [G.adj_comm, ← hnb, hnb_eq]
                rcases u with ⟨u, huv⟩
                simp [V', a, b, c]
              | some w =>
                simp only [hennebergOneExt_adj_some_some, eOpt, Equiv.coe_fn_mk, H₁,
                  SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
                constructor
                · intro huw
                  refine ⟨Or.inl huw, fun hsym ↦ ?_⟩
                  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hnadj huw
                  · exact hnadj huw.symm
                · rintro ⟨huw | ⟨hsym, _⟩, hne⟩
                  · exact huw
                  · exact (hne hsym).elim }
      have hH₁_edge : Nat.card H₁.edgeSet = 2 * Fintype.card V' - 3 := by
        have h1 := natCard_edgeSet_hennebergOneExt H₁ hH₁_xy hxz hyz
        have h2 : Nat.card (H₁.hennebergOneExt x y z).edgeSet = Nat.card G.edgeSet :=
          Nat.card_congr hiso.mapEdgeSet
        have h3 := hG.2.2
        omega
      have hH₁_lam : H₁.IsLamanGraph := ⟨by omega, hH₁_sparse, hH₁_edge⟩
      have hH₁_ind : H₁.IsRigidityIndep 2 := ih (n - 1) (by omega) hV'card hH₁_lam
      obtain ⟨p₀, hp₀⟩ := EuclideanGeometry.exists_isGenericConfig V' 2
      have hH₁_rig : IsInfinitesimallyRigid H₁ p₀ := by
        rw [isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig H₁ (by omega) hp₀,
          (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet H₁ 2).mp hH₁_ind, hH₁_edge]
        have hch : (2 + 1).choose 2 = 3 := by decide
        omega
      have hnc : ¬ Collinear ℝ ({p₀ x, p₀ y, p₀ z} : Set (EuclideanSpace ℝ (Fin 2))) :=
        not_collinear_of_isGenericConfig hp₀ hxy hxz hyz
      have hG_rig : IsInfinitesimallyRigid (H₁.hennebergOneExt x y z)
          (extendConfig p₀ (AffineMap.lineMap (p₀ x) (p₀ y) (1 / 2 : ℝ))) :=
        hH₁_rig.hennebergOneExt_lineMap_of_not_collinear x y z (by norm_num) (by norm_num) hnc
      have haff : affineSpan ℝ (Set.range
          (extendConfig p₀ (AffineMap.lineMap (p₀ x) (p₀ y) (1 / 2 : ℝ)))) = ⊤ := by
        have hsub : Set.range p₀ ⊆ Set.range
            (extendConfig p₀ (AffineMap.lineMap (p₀ x) (p₀ y) (1 / 2 : ℝ))) := by
          rintro q ⟨u, rfl⟩; exact ⟨some u, rfl⟩
        exact eq_top_iff.mpr ((hp₀.affineSpan_eq_top (by omega)) ▸ affineSpan_mono ℝ hsub)
      have hfin : Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap
          (H₁.hennebergOneExt x y z)
          (extendConfig p₀ (AffineMap.lineMap (p₀ x) (p₀ y) (1 / 2 : ℝ))))) =
          2 * Fintype.card (Option V') - 3 := by
        have h := (isInfinitesimallyRigid_iff_finrank_range_eq _ haff).mp hG_rig
        have hcardO : Fintype.card (Option V') = n := by rw [Fintype.card_option]; omega
        norm_num at h
        omega
      have hrk_ge : 2 * Fintype.card (Option V') - 3 ≤ (H₁.hennebergOneExt x y z).rigidityRank 2 :=
        hfin ▸ finrank_range_asimowRothRigidityMap_le_rigidityRank _ _
      have hrk_le := (H₁.hennebergOneExt x y z).rigidityRank_le_card_edgeSet 2
      have hlam_ext : (H₁.hennebergOneExt x y z).IsLamanGraph := hiso.isLamanGraph_iff.mpr hG
      have hrk_eq : (H₁.hennebergOneExt x y z).rigidityRank 2 =
          Nat.card (H₁.hennebergOneExt x y z).edgeSet := by
        have := hlam_ext.2.2; omega
      exact (hiso.isRigidityIndep_iff 2).mp
        ((isRigidityIndep_iff_rigidityRank_eq_card_edgeSet _ 2).mpr hrk_eq)

/-- Every `(2, 3)`-sparse graph on `|V| ≥ 2` vertices is a spanning subgraph of a Laman graph. -/
theorem exists_isLamanGraph_of_isLamanSparse {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V} (hG : G.IsLamanSparse) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsLamanGraph := by
  classical
  suffices ∀ (k : ℕ) (G : SimpleGraph V), G.IsLamanSparse →
      (2 * Fintype.card V - 3) - Nat.card G.edgeSet = k →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.IsLamanGraph by
    exact this ((2 * Fintype.card V - 3) - Nat.card G.edgeSet) G hG rfl
  intro k
  induction k with
  | zero =>
    intro G hG hk
    have hle : Nat.card G.edgeSet ≤ 2 * Fintype.card V - 3 := by
      have h := ((isLamanSparse_iff_edgeFinsetOn G).mp hG) Finset.univ (by simpa using hV)
      rw [edgeFinsetOn_univ, ← card_edgeSet, ← Nat.card_eq_fintype_card] at h
      exact h
    exact ⟨G, le_rfl, hV, hG, by omega⟩
  | succ k ih =>
    intro G hG hk
    have hlt : Nat.card G.edgeSet < 2 * Fintype.card V - 3 := by omega
    -- Claim: some non-edge can be added while preserving (2, 3)-sparsity
    have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsLamanSparse := by
      by_contra! hall
      have hpair : ∀ u v : V, u ≠ v → ∃ S : Finset V, G.IsLamanTight S ∧ u ∈ S ∧ v ∈ S := by
        intro u v huv
        exact exists_isLamanTight_of_adj_or_not_sparse hG huv (by
          by_cases hadj : G.Adj u v
          · exact Or.inl hadj
          · exact Or.inr (hall u v huv hadj))
      -- Pick a tight set M of maximum cardinality
      have hex_tight : ∃ S : Finset V, G.IsLamanTight S := by
        obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
        obtain ⟨S, hSt, _, _⟩ := hpair u v huv
        exact ⟨S, hSt⟩
      let Tset : Finset (Finset V) := Finset.univ.filter (fun S ↦ G.IsLamanTight S)
      have hTne : Tset.Nonempty := by
        obtain ⟨S, hS⟩ := hex_tight
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
      obtain ⟨M, hMT, hMmax⟩ := Finset.exists_max_image Tset Finset.card hTne
      have hM : G.IsLamanTight M := (Finset.mem_filter.mp hMT).2
      have hM_ne_univ : M ≠ Finset.univ := by
        intro huniv
        have heq := hM.2
        rw [huniv, edgeFinsetOn_univ, Finset.card_univ, ← card_edgeSet,
          ← Nat.card_eq_fintype_card] at heq
        omega
      have hex_out : ∃ w : V, w ∉ M := by
        by_contra! hsub
        exact hM_ne_univ (Finset.eq_univ_iff_forall.mpr hsub)
      obtain ⟨w, hwM⟩ := hex_out
      obtain ⟨x, hxM, y, hyM, hxy⟩ := Finset.one_lt_card.mp (by have := hM.1; omega : 1 < M.card)
      have hwx : w ≠ x := fun h ↦ hwM (h ▸ hxM)
      have hwy : w ≠ y := fun h ↦ hwM (h ▸ hyM)
      obtain ⟨A, hA, hwA, hxA⟩ := hpair w x hwx
      obtain ⟨B, hB, hwB, hyB⟩ := hpair w y hwy
      obtain ⟨T, hTt, hwT, hxT, hyT⟩ :=
        exists_isLamanTight_triple hG hA hM hB hwA hxA hxM hyM hyB hwB
      -- Now T ∪ M is tight (since {x, y} ⊆ T ∩ M) and strictly larger than M (contains w)
      have hTM_inter : 2 ≤ (T ∩ M).card := by
        have hsub : ({x, y} : Finset V) ⊆ T ∩ M := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxT, hxM⟩
          · exact Finset.mem_inter.mpr ⟨hyT, hyM⟩
        simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
      have hTM_tight : G.IsLamanTight (T ∪ M) := (hTt.union_and_inter hG hM hTM_inter).1
      have hTM_gt : M.card < (T ∪ M).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,
          fun heq ↦ hwM (heq ▸ Finset.mem_union_left M hwT)⟩)
      have hTM_le := hMmax (T ∪ M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTM_tight⟩)
      omega
    obtain ⟨u, v, huv, hnadj, hG'_sparse⟩ := hex
    let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hcard_G' : Nat.card G'.edgeSet = Nat.card G.edgeSet + 1 := by
      have heq : G'.edgeFinset = insert s(u, v) G.edgeFinset := by
        ext e
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, G', SimpleGraph.sup_adj,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
          constructor
          · rintro (h | ⟨hs, _⟩)
            · exact Or.inr h
            · exact Or.inl hs
          · rintro (hs | h)
            · exact Or.inr ⟨hs, by
                rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv
                · exact huv.symm⟩
            · exact Or.inl h
      rw [Nat.card_eq_fintype_card, card_edgeSet, heq,
        Finset.card_insert_of_notMem (by simp [hnadj]),
        ← card_edgeSet, ← Nat.card_eq_fintype_card]
    obtain ⟨H, hG'H, hHlam⟩ := ih G' hG'_sparse (by omega)
    exact ⟨H, le_sup_left.trans hG'H, hHlam⟩

/-- **Laman's Theorem (1970)**: a finite simple graph `G` is generically $2$-independent
(`G.IsRigidityIndep 2`) if and only if it is `(2, 3)`-sparse (`G.IsLamanSparse`). -/
theorem isRigidityIndep_two_iff_isLamanSparse {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsRigidityIndep 2 ↔ G.IsLamanSparse := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨IsRigidityIndep.isLamanSparse, fun hsp ↦ ?_⟩
  by_cases hV2 : 2 ≤ Fintype.card V
  · obtain ⟨H, hGH, hHlam⟩ := exists_isLamanGraph_of_isLamanSparse hV2 hsp
    exact (hHlam.isRigidityIndep_two (Fintype.card V) rfl).mono hGH
  · exact isRigidityIndep_of_card_le G (by omega)

end LamanTheorem

end SimpleGraph
