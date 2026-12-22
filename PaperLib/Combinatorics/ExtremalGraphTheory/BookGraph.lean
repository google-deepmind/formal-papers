module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Books, Generalized Books, Joints, and the Edwards–Khadžiivanov–Nikiforov Theorem

Canonical theory of books $B_k = K_2 \vee I_k$, generalized books $B_{r, k} = K_r \vee I_k$,
edge-shared clique joints, and book supersaturation above the Turán edge threshold on
`SimpleGraph`:

1. `SimpleGraph.genBookGraph`, `SimpleGraph.bookGraph`, exact edge counts, chordality, chromatic
   number $r + 1$, and spine-edge color-criticality for $r \ge 2$, $k \ge 1$.
2. `SimpleGraph.bookSize`, `SimpleGraph.genBookSize`, `SimpleGraph.pairCliqueFinset`, and
   `SimpleGraph.jointSize`, with `genBookSize 2 G = G.bookSize`, `jointSize 3 G = G.bookSize`,
   isomorphism invariance, subgraph monotonicity, `Copy`/`Free` characterizations, and the induced
   common-neighborhood clique bijection.
3. Edwards–Khadžiivanov–Nikiforov book theorem: $n^2 < 4 e(G) \implies n < 6\,\mathrm{bk}(G)$.
4. Neighborhood Turán-excess inequality (`SimpleGraph.edgeFinset_induce_neighbor_excess`) and
   generalized-book supersaturation: for $r \ge 2$,
   $e(G) > (1 - 1/r) n^2 / 2 \implies \mathrm{bk}_r(G) > n / (3r)$.
5. Concrete nontrivial witnesses on `bookGraph 3`, `⊤ : SimpleGraph (Fin 4)`, and $K_{3, 3}$.

For Kruskal–Katona clique upper bounds, joint-to-book double counting, clique supersaturation, and
the Erdős–Bollobás–Nikiforov joint supersaturation theorem, see
`PaperLib.Combinatorics.ExtremalGraphTheory.JointSupersaturation`.

## References

* Debarun Ghosh, Ervin Győri, Judit Nagy-György, Addisu Paulos, Chuanqi Xiao, et al., *Book free
  3-uniform hypergraphs*, arXiv:2110.01184 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Generalized Books and Books: Structure, Chordality, and Color-Criticality -/

section BookGraphs

/-- The generalized book graph $B_{r, k} = K_r \vee I_k$ on `Fin r ⊕ Fin k`. -/
def genBookGraph (r k : ℕ) : SimpleGraph (Fin r ⊕ Fin k) :=
  (⊤ : SimpleGraph (Fin r)).join (⊥ : SimpleGraph (Fin k))

/-- Definitional unfolding of `SimpleGraph.genBookGraph`. -/
theorem genBookGraph_def (r k : ℕ) :
    genBookGraph r k = (⊤ : SimpleGraph (Fin r)).join (⊥ : SimpleGraph (Fin k)) := rfl

/-- Decidability of adjacency in `SimpleGraph.genBookGraph`. -/
instance instDecidableRelGenBookGraphAdj (r k : ℕ) : DecidableRel (genBookGraph r k).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin r)) (⊥ : SimpleGraph (Fin k))

@[simp, grind =] theorem genBookGraph_adj_inl {r k : ℕ} {u v : Fin r} :
    (genBookGraph r k).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind =] theorem genBookGraph_adj_inr {r k : ℕ} {u v : Fin k} :
    (genBookGraph r k).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

@[simp, grind .] theorem genBookGraph_adj_inl_inr {r k : ℕ} (u : Fin r) (v : Fin k) :
    (genBookGraph r k).Adj (.inl u) (.inr v) := trivial

@[simp, grind .] theorem genBookGraph_adj_inr_inl {r k : ℕ} (v : Fin k) (u : Fin r) :
    (genBookGraph r k).Adj (.inr v) (.inl u) := trivial

/-- The $k$-page book graph $B_k = B_{2, k} = K_2 \vee I_k$ on `Fin 2 ⊕ Fin k`. -/
def bookGraph (k : ℕ) : SimpleGraph (Fin 2 ⊕ Fin k) := genBookGraph 2 k

/-- Definitional unfolding of `SimpleGraph.bookGraph`. -/
theorem bookGraph_def (k : ℕ) : bookGraph k = genBookGraph 2 k := rfl

/-- Decidability of adjacency in `SimpleGraph.bookGraph`. -/
instance instDecidableRelBookGraphAdj (k : ℕ) : DecidableRel (bookGraph k).Adj :=
  instDecidableRelGenBookGraphAdj 2 k

@[simp, grind =] theorem bookGraph_adj_inl {k : ℕ} {u v : Fin 2} :
    (bookGraph k).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind =] theorem bookGraph_adj_inr {k : ℕ} {u v : Fin k} :
    (bookGraph k).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

@[simp, grind .] theorem bookGraph_adj_inl_inr {k : ℕ} (u : Fin 2) (v : Fin k) :
    (bookGraph k).Adj (.inl u) (.inr v) := trivial

@[simp, grind .] theorem bookGraph_adj_inr_inl {k : ℕ} (v : Fin k) (u : Fin 2) :
    (bookGraph k).Adj (.inr v) (.inl u) := trivial

/-- The generalized book graph $B_{r, k}$ has exactly $\binom{r}{2} + rk$ edges. -/
theorem card_edgeFinset_genBookGraph (r k : ℕ) :
    #(genBookGraph r k).edgeFinset = r.choose 2 + r * k := by
  have h := card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin r))) (H := (⊥ : SimpleGraph (Fin k)))
  change #(genBookGraph r k).edgeFinset = _ at h
  rw [h, card_edgeFinset_top_eq_card_choose_two]; simp [Fintype.card_fin]

/-- The $k$-page book graph $B_k$ has exactly $1 + 2k$ edges. -/
theorem card_edgeFinset_bookGraph (k : ℕ) : #(bookGraph k).edgeFinset = 1 + 2 * k :=
  card_edgeFinset_genBookGraph 2 k

/-- Every generalized book graph $B_{r, k}$ is chordal, witnessed by listing the $k$ page vertices
before the $r$ spine vertices. -/
theorem isChordal_genBookGraph (r k : ℕ) : (genBookGraph r k).IsChordal := by
  let eCard : Fin (Fintype.card (Fin r ⊕ Fin k)) ≃ Fin (k + r) :=
    finCongr (by simp [Fintype.card_sum, add_comm])
  let σ : Fin (Fintype.card (Fin r ⊕ Fin k)) ≃ Fin r ⊕ Fin k :=
    eCard.trans (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin r)))
  refine isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, fun i j l hij hil hjl h₁ h₂ ↦ ?_⟩
  have hge_inl : ∀ m, k ≤ m.val → ∃ u : Fin r, σ m = .inl u := fun m hm ↦ by
    let u : Fin r := ⟨m.val - k, by have := (eCard m).isLt; simp [eCard] at this; omega⟩
    have h1 : finSumFinEquiv (Sum.inr u) = eCard m := by
      ext; simp [u, eCard, finSumFinEquiv_apply_right]; omega
    exact ⟨u, by simp [σ, ← h1]⟩
  cases hσi : σ i with
  | inr a =>
    cases hσj : σ j with
    | inr _ => rw [hσi, hσj] at h₁; exact False.elim h₁
    | inl b =>
      cases hσl : σ l with
      | inr _ => rw [hσi, hσl] at h₂; exact False.elim h₂
      | inl c => exact genBookGraph_adj_inl.mpr fun hbc ↦ hjl (σ.injective (by rw [hσj, hσl, hbc]))
  | inl a =>
    have hki : k ≤ i.val := by
      have h1 : finSumFinEquiv.symm (eCard i) = Sum.inr a := by
        simpa [σ, Equiv.trans_apply, Equiv.sumComm_apply] using
          congrArg (Equiv.sumComm (Fin r) (Fin k)) hσi
      have h3 := congrArg (fun x ↦ (finSumFinEquiv x).val) h1
      rw [Equiv.apply_symm_apply] at h3
      simpa [eCard, finSumFinEquiv_apply_right] using (Nat.le_add_right k a.val).trans_eq h3.symm
    obtain ⟨b, hb⟩ := hge_inl j (hki.trans hij.le)
    obtain ⟨c, hc⟩ := hge_inl l (hki.trans hil.le)
    rw [hb, hc, genBookGraph_adj_inl]; exact fun hbc ↦ hjl (σ.injective (by rw [hb, hc, hbc]))

/-- Every book graph $B_k$ is chordal. -/
theorem isChordal_bookGraph (k : ℕ) : (bookGraph k).IsChordal := isChordal_genBookGraph 2 k

/-- For $k \ge 1$, the generalized book graph $B_{r, k}$ has chromatic number $r + 1$. -/
theorem chromaticNumber_genBookGraph {r k : ℕ} (hk : 1 ≤ k) :
    (genBookGraph r k).chromaticNumber = (r + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · rw [chromaticNumber_le_iff_colorable]
    refine ⟨Coloring.mk (fun v ↦ match v with | .inl u => u.castSucc | .inr _ => Fin.last r) ?_⟩
    rintro (u | u) (v | v) hadj
    · exact fun h ↦ hadj (Fin.castSucc_injective r h)
    · exact Fin.castSucc_ne_last u
    · exact (Fin.castSucc_ne_last v).symm
    · exact False.elim hadj
  · let t : Finset (Fin r ⊕ Fin k) :=
      insert (.inr ⟨0, hk⟩) (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    have ht_cl : (genBookGraph r k).IsClique (t : Set (Fin r ⊕ Fin k)) := fun x hx y hy hxy ↦ by
      simp only [t, coe_insert, coe_map, Set.mem_insert_iff, Set.mem_image, mem_coe, mem_univ,
        true_and, Function.Embedding.coeFn_mk] at hx hy
      rcases hx with rfl | ⟨u, rfl⟩ <;> rcases hy with rfl | ⟨v, rfl⟩
      · exact (hxy rfl).elim
      · exact genBookGraph_adj_inr_inl _ _
      · exact genBookGraph_adj_inl_inr _ _
      · exact genBookGraph_adj_inl.mpr fun h ↦ hxy (congrArg Sum.inl h)
    have ht_card : #t = r + 1 := by
      rw [card_insert_of_notMem (by simp), card_map, card_univ, Fintype.card_fin]
    exact le_trans (Nat.cast_le.mpr (by simpa [ht_card] using ht_cl.card_le_cliqueNum))
      (genBookGraph r k).cliqueNum_le_chromaticNumber

/-- Deleting a spine edge $\{0, 1\}$ from $B_{r, k}$ ($r \ge 2$, $k \ge 1$) drops its chromatic
number from $r + 1$ to $r$, establishing color-criticality along every spine edge. -/
theorem chromaticNumber_genBookGraph_deleteSpineEdge {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ((genBookGraph r k).deleteEdges
      {s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩)}).chromaticNumber = r := by
  set e₀ : Sym2 (Fin r ⊕ Fin k) := s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩)
  set H := (genBookGraph r k).deleteEdges {e₀}
  refine le_antisymm ?_ ?_
  · rw [chromaticNumber_le_iff_colorable]
    let f : Fin r ⊕ Fin k → Fin r
      | .inl u => if u.val ≤ 1 then ⟨0, by omega⟩ else ⟨u.val - 1, by omega⟩
      | .inr _ => ⟨r - 1, by omega⟩
    refine ⟨Coloring.mk f ?_⟩
    rintro (u | u) (v | v) hadj
    · obtain ⟨huv, hne_e⟩ := deleteEdges_adj.mp hadj
      have huv' : u ≠ v := huv; intro hcol; simp only [f] at hcol
      split_ifs at hcol with hu hv hv
      · have : u.val ≠ v.val := fun h ↦ huv' (Fin.ext h)
        rcases (by omega : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧
            v.val = 0)) with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact hne_e (Set.mem_singleton_iff.mpr (by
            have hu' : u = ⟨0, by omega⟩ := Fin.ext h0
            have hv' : v = ⟨1, by omega⟩ := Fin.ext h1; simp [e₀, hu', hv']))
        · exact hne_e (Set.mem_singleton_iff.mpr (by
            have hu' : u = ⟨1, by omega⟩ := Fin.ext h1
            have hv' : v = ⟨0, by omega⟩ := Fin.ext h0; simp [e₀, hu', hv', Sym2.eq_swap]))
      · have := congrArg Fin.val hcol; dsimp at this; omega
      · have := congrArg Fin.val hcol; dsimp at this; omega
      · have := congrArg Fin.val hcol; dsimp at this; exact huv' (Fin.ext (by omega))
    · intro hcol; simp only [f] at hcol; split_ifs at hcol <;>
        (have := congrArg Fin.val hcol; dsimp at this; omega)
    · intro hcol; simp only [f] at hcol; split_ifs at hcol <;>
        (have := congrArg Fin.val hcol; dsimp at this; omega)
    · exact False.elim (deleteEdges_adj.mp hadj).1
  · let t : Finset (Fin r ⊕ Fin k) :=
      insert (.inr ⟨0, hk⟩) ((Finset.univ.erase (⟨1, by omega⟩ : Fin r)).map
        ⟨Sum.inl, Sum.inl_injective⟩)
    have ht_cl : H.IsClique (t : Set (Fin r ⊕ Fin k)) := fun x hx y hy hxy ↦ by
      simp only [t, coe_insert, coe_map, Set.mem_insert_iff, Set.mem_image, mem_coe, mem_erase,
        mem_univ, and_true, Function.Embedding.coeFn_mk] at hx hy
      rcases hx with rfl | ⟨u, hu1, rfl⟩ <;> rcases hy with rfl | ⟨v, hv1, rfl⟩
      · exact (hxy rfl).elim
      · exact deleteEdges_adj.mpr ⟨genBookGraph_adj_inr_inl _ _, by simp [e₀]⟩
      · exact deleteEdges_adj.mpr ⟨genBookGraph_adj_inl_inr _ _, by simp [e₀]⟩
      · refine deleteEdges_adj.mpr ⟨genBookGraph_adj_inl.mpr fun h ↦ hxy (congrArg Sum.inl h), ?_⟩
        intro hmem; simp only [e₀, Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hv1 rfl
        · exact hu1 rfl
    have ht_card : #t = r := by
      rw [card_insert_of_notMem (by simp), card_map, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin]; omega
    exact le_trans (Nat.cast_le.mpr (by simpa [ht_card] using ht_cl.card_le_cliqueNum))
      H.cliqueNum_le_chromaticNumber

end BookGraphs

/-! ### 2. Book Size, Generalized Book Size, Pair-Clique Families, and Joint Size -/

section BookAndJointParameters

variable {V W : Type*}

private lemma card_coe_set (S : Finset V) : Fintype.card (S : Set V) = #S := by simp

/-- Mapping a $t$-clique of an induced subgraph via `Subtype.val` yields a $t$-clique of `G`. -/
theorem isNClique_map_induce {G : SimpleGraph V} {S : Set V} {T : Finset S} {t : ℕ}
    (hT : (G.induce S).IsNClique t T) :
    G.IsNClique t (T.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  ⟨fun x hx y hy hxy ↦ by
    simp only [coe_map, Set.mem_image, mem_coe, Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact hT.isClique ha hb fun h ↦ hxy (congrArg Subtype.val h), by rw [card_map, hT.card_eq]⟩

/-- Inserting a vertex adjacent to every vertex of a $t$-clique yields a $(t + 1)$-clique. -/
theorem isNClique_insert_of_adj [DecidableEq V] {G : SimpleGraph V} {K : Finset V} {x : V}
    {t : ℕ} (hK : G.IsNClique t K) (hadj : ∀ u ∈ K, G.Adj x u) :
    G.IsNClique (t + 1) (insert x K) :=
  ⟨fun a ha b hb hab ↦ by
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hadj b hb
    · exact (hadj a ha).symm
    · exact hK.isClique ha hb hab,
   by rw [card_insert_of_notMem fun h ↦ G.loopless.irrefl x (hadj x h), hK.card_eq]⟩

private lemma insert_map_injective [DecidableEq V] {α : Type*} (emb : α ↪ V) (x : V)
    {C₁ C₂ : Finset α} (h₁ : x ∉ C₁.map emb) (h₂ : x ∉ C₂.map emb)
    (heq : insert x (C₁.map emb) = insert x (C₂.map emb)) : C₁ = C₂ :=
  Finset.map_injective emb (by rw [← erase_insert h₁, ← erase_insert h₂, heq])

/-- The book size $\mathrm{bk}(G)$: maximum number of common neighbors of two adjacent vertices. -/
def bookSize [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).sup fun p ↦
    #(G.neighborFinset p.1 ∩ G.neighborFinset p.2)

/-- Definitional unfolding of `SimpleGraph.bookSize`. -/
theorem bookSize_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.bookSize = ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).sup fun p ↦
      #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) := rfl

/-- The generalized book size $\mathrm{bk}_r(G)$: maximum common neighbors of an $r$-clique. -/
def genBookSize [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (G.cliqueFinset r).sup fun K ↦ #(Finset.univ.filter fun w : V ↦ ∀ u ∈ K, G.Adj u w)

/-- Definitional unfolding of `SimpleGraph.genBookSize`. -/
theorem genBookSize_def [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.genBookSize r =
      (G.cliqueFinset r).sup fun K ↦ #(Finset.univ.filter fun w : V ↦ ∀ u ∈ K, G.Adj u w) := rfl

/-- The finset of $s$-cliques of $G$ containing both $u$ and $v$. -/
def pairCliqueFinset [Fintype V] [DecidableEq V] (s : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset (Finset V) :=
  (G.cliqueFinset s).filter fun C ↦ u ∈ C ∧ v ∈ C

/-- Definitional unfolding of `SimpleGraph.pairCliqueFinset`. -/
theorem pairCliqueFinset_def [Fintype V] [DecidableEq V] (s : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    G.pairCliqueFinset s u v = (G.cliqueFinset s).filter fun C ↦ u ∈ C ∧ v ∈ C := rfl

@[simp, grind =]
theorem mem_pairCliqueFinset [Fintype V] [DecidableEq V] {s : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {C : Finset V} :
    C ∈ G.pairCliqueFinset s u v ↔ G.IsNClique s C ∧ u ∈ C ∧ v ∈ C := by
  simp [pairCliqueFinset_def]

/-- The $s$-clique joint size $\mathrm{js}_s(G)$: maximum $s$-cliques containing a single edge. -/
def jointSize [Fintype V] [DecidableEq V] (s : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).sup fun p ↦
    #(G.pairCliqueFinset s p.1 p.2)

/-- Definitional unfolding of `SimpleGraph.jointSize`. -/
theorem jointSize_def [Fintype V] [DecidableEq V] (s : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.jointSize s = ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).sup
      fun p ↦ #(G.pairCliqueFinset s p.1 p.2) := rfl

/-- The number of common neighbors of any adjacent pair `(u, v)` is at most `G.bookSize`. -/
theorem card_inter_neighborFinset_le_bookSize [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    #(G.neighborFinset u ∩ G.neighborFinset v) ≤ G.bookSize :=
  Finset.le_sup (b := (u, v))
    (f := fun p : V × V ↦ #(G.neighborFinset p.1 ∩ G.neighborFinset p.2))
    (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ u, mem_univ v⟩, huv⟩)

/-- The number of common neighbors of any `r`-clique `K` is at most `G.genBookSize r`. -/
theorem card_commonNeighbors_le_genBookSize [Fintype V] [DecidableEq V] {r : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V} (hK : G.IsNClique r K) :
    #(Finset.univ.filter fun w : V ↦ ∀ u ∈ K, G.Adj u w) ≤ G.genBookSize r :=
  Finset.le_sup (b := K) (f := fun K ↦ #(Finset.univ.filter fun w : V ↦ ∀ u ∈ K, G.Adj u w))
    (mem_cliqueFinset_iff.mpr hK)

/-- For any adjacent pair `(u, v)`, `#(G.pairCliqueFinset s u v) ≤ G.jointSize s`. -/
theorem card_pairCliqueFinset_le_jointSize [Fintype V] [DecidableEq V] {s : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    #(G.pairCliqueFinset s u v) ≤ G.jointSize s :=
  Finset.le_sup (b := (u, v)) (f := fun p : V × V ↦ #(G.pairCliqueFinset s p.1 p.2))
    (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ u, mem_univ v⟩, huv⟩)

/-- For $r = 2$, generalized book size coincides with book size: `G.genBookSize 2 = G.bookSize`. -/
@[simp]
theorem genBookSize_two_eq_bookSize [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.genBookSize 2 = G.bookSize := by
  refine le_antisymm (Finset.sup_le fun K hK ↦ ?_) (Finset.sup_le fun p hp ↦ ?_)
  · have hKcl := mem_cliqueFinset_iff.mp hK
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hKcl.card_eq
    have heq : (Finset.univ.filter fun w : V ↦ ∀ x ∈ ({u, v} : Finset V), G.Adj x w) =
        G.neighborFinset u ∩ G.neighborFinset v := by ext w; simp [mem_neighborFinset]
    rw [heq]; exact card_inter_neighborFinset_le_bookSize (hKcl.isClique (by simp) (by simp) huv)
  · have hcl : G.IsNClique 2 {p.1, p.2} :=
      isNClique_insert_of_adj (isNClique_singleton.mpr rfl) fun x hx ↦ by
        rw [mem_singleton.mp hx]; exact (mem_filter.mp hp).2
    have heq : G.neighborFinset p.1 ∩ G.neighborFinset p.2 =
        Finset.univ.filter fun w : V ↦ ∀ x ∈ ({p.1, p.2} : Finset V), G.Adj x w := by
      ext w; simp [mem_neighborFinset]
    rw [heq]; exact card_commonNeighbors_le_genBookSize hcl

private lemma isNClique_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {K : Finset V} {r : ℕ} (hK : G.IsNClique r K) :
    H.IsNClique r (K.map f.toEquiv.toEmbedding) :=
  ⟨fun x hx y hy hxy ↦ by
    simp only [coe_map, Set.mem_image, mem_coe, Equiv.toEmbedding_apply] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact f.map_rel_iff.mpr (hK.isClique ha hb fun h ↦ hxy (congrArg f h)),
   by rw [card_map, hK.card_eq]⟩

private lemma genBookSize_le_of_iso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) (r : ℕ) : G.genBookSize r ≤ H.genBookSize r := by
  refine Finset.sup_le fun K hK ↦ ?_
  have hK' := isNClique_map_iso f (mem_cliqueFinset_iff.mp hK)
  have hcard : #(Finset.univ.filter fun w : V ↦ ∀ u ∈ K, G.Adj u w) =
      #(Finset.univ.filter fun w : W ↦ ∀ u ∈ K.map f.toEquiv.toEmbedding, H.Adj u w) :=
    card_nbij f (fun w hw ↦ by
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hw ⊢
      exact fun u hu ↦ f.map_rel_iff.mpr (hw u hu)) (fun _ _ _ _ h ↦ f.injective h) (fun w hw ↦
      ⟨f.symm w, by
        simp only [mem_coe, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hw ⊢
        exact fun u hu ↦ f.map_rel_iff.mp (by simpa using hw u hu), f.apply_symm_apply w⟩)
  exact hcard ▸ card_commonNeighbors_le_genBookSize hK'

/-- Generalized book size is invariant under graph isomorphism. -/
theorem Iso.genBookSize_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (r : ℕ) : G.genBookSize r = H.genBookSize r :=
  le_antisymm (genBookSize_le_of_iso e r) (genBookSize_le_of_iso e.symm r)

/-- Book size is invariant under graph isomorphism. -/
theorem Iso.bookSize_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.bookSize = H.bookSize := by
  rw [← genBookSize_two_eq_bookSize, ← genBookSize_two_eq_bookSize]; exact e.genBookSize_eq 2

/-- Generalized book size is monotone under taking subgraphs (`G ≤ H`). -/
theorem genBookSize_mono [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (r : ℕ) :
    G.genBookSize r ≤ H.genBookSize r :=
  Finset.sup_le fun K hK ↦ (card_le_card fun w hw ↦ by
    have hwa := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ w, fun u hu ↦ hGH (hwa u hu)⟩).trans
      (card_commonNeighbors_le_genBookSize ((mem_cliqueFinset_iff.mp hK).mono hGH))

/-- Book size is monotone under taking subgraphs (`G ≤ H`). -/
theorem bookSize_mono [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) : G.bookSize ≤ H.bookSize := by
  rw [← genBookSize_two_eq_bookSize, ← genBookSize_two_eq_bookSize]; exact genBookSize_mono hGH 2

/-- For every $r \in \mathbb{N}$ and $k \ge 1$, $G$ contains a copy of $B_{r, k}$ if and only if
$k \le \mathrm{bk}_r(G)$. -/
theorem le_genBookSize_iff_nonempty_copy [Fintype V] [DecidableEq V] {r k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    k ≤ G.genBookSize r ↔ Nonempty (Copy (genBookGraph r k) G) := by
  constructor
  · intro hle
    have hne : (G.cliqueFinset r).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      have : 0 < G.genBookSize r := lt_of_lt_of_le hk hle
      rw [genBookSize_def, hempty, Finset.sup_empty] at this; exact Nat.lt_irrefl 0 this
    obtain ⟨K, hKmem, hKmax⟩ := exists_mem_eq_sup (G.cliqueFinset r) hne
      (fun K ↦ #(Finset.univ.filter fun w : V ↦ ∀ u ∈ K, G.Adj u w))
    have hKcl : G.IsNClique r K := mem_cliqueFinset_iff.mp hKmem
    obtain ⟨S, hSW, hScard⟩ := exists_subset_card_eq (hle.trans hKmax.le)
    have hdisj : Disjoint K S := Finset.disjoint_left.mpr fun x hxK hxS ↦
      G.loopless.irrefl x ((mem_filter.mp (hSW hxS)).2 x hxK)
    let eK : Fin r ≃ {x // x ∈ K} := (Fintype.equivFinOfCardEq (by simp [hKcl.card_eq])).symm
    let eS : Fin k ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let f : Fin r ⊕ Fin k → V | .inl i => (eK i).val | .inr j => (eS j).val
    refine ⟨Copy.mk { toFun := f, map_rel' := ?_ } ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) hadj
      · exact hKcl.isClique (eK i₁).property (eK i₂).property fun h ↦ hadj (eK.injective
          (Subtype.ext h))
      · exact (mem_filter.mp (hSW (eS j₂).property)).2 (eK i₁).val (eK i₁).property
      · exact ((mem_filter.mp (hSW (eS j₁).property)).2 (eK i₂).val (eK i₂).property).symm
      · exact False.elim hadj
    · rintro (i₁ | j₁) (i₂ | j₂) h
      · exact congrArg Sum.inl (eK.injective (Subtype.ext h))
      · have heq : (eK i₁).val = (eS j₂).val := h
        exact False.elim (Finset.disjoint_left.mp hdisj (eK i₁).property (heq ▸ (eS j₂).property))
      · have heq : (eS j₁).val = (eK i₂).val := h
        exact False.elim (Finset.disjoint_left.mp hdisj (eK i₂).property (heq ▸ (eS j₁).property))
      · exact congrArg Sum.inr (eS.injective (Subtype.ext h))
  · rintro ⟨f⟩
    let K : Finset V := Finset.univ.image fun i : Fin r ↦ f (.inl i)
    have hKcl : G.IsNClique r K := ⟨fun x hx y hy hxy ↦ by
      simp only [K, coe_image, Set.mem_image, mem_coe, mem_univ, true_and] at hx hy
      obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
      exact f.toHom.map_rel (genBookGraph_adj_inl.mpr fun h ↦ hxy (by rw [h])), by
      have hinj : Function.Injective (fun i : Fin r ↦ f (.inl i)) :=
        fun _ _ h ↦ Sum.inl.inj (f.injective h)
      rw [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
    let S : Finset V := Finset.univ.image fun j : Fin k ↦ f (.inr j)
    have hSsub : S ⊆ Finset.univ.filter fun w : V ↦ ∀ u ∈ K, G.Adj u w := fun w hw ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hw
      refine mem_filter.mpr ⟨mem_univ _, fun u hu ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      exact f.toHom.map_rel (genBookGraph_adj_inl_inr i j)
    have hScard : #S = k := by
      have hinj : Function.Injective (fun j : Fin k ↦ f (.inr j)) :=
        fun _ _ h ↦ Sum.inr.inj (f.injective h)
      rw [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    exact (hScard ▸ card_le_card hSsub).trans (card_commonNeighbors_le_genBookSize hKcl)

/-- For $r \in \mathbb{N}$ and $k \ge 1$, $G$ is $B_{r, k}$-free iff $\mathrm{bk}_r(G) < k$. -/
theorem free_genBookGraph_iff [Fintype V] [DecidableEq V] {r k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (genBookGraph r k).Free G ↔ G.genBookSize r < k := by
  rw [Free, IsContained, ← le_genBookSize_iff_nonempty_copy hk, not_le]

/-- For $k \ge 1$, $G$ contains a copy of $B_k$ iff $k \le \mathrm{bk}(G)$. -/
theorem le_bookSize_iff_nonempty_copy [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    k ≤ G.bookSize ↔ Nonempty (Copy (bookGraph k) G) := by
  rw [← genBookSize_two_eq_bookSize, bookGraph_def]; exact le_genBookSize_iff_nonempty_copy hk

/-- For $k \ge 1$, $G$ is $B_k$-free iff $\mathrm{bk}(G) < k$. -/
theorem free_bookGraph_iff [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (bookGraph k).Free G ↔ G.bookSize < k := by
  rw [← genBookSize_two_eq_bookSize, bookGraph_def]; exact free_genBookGraph_iff hk

/-- When $G$ has an edge, $k \le \mathrm{bk}(G)$ characterizes copies of $B_k$ for all $k$. -/
theorem le_bookSize_iff_nonempty_copy_of_edgeFinset_nonempty [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.edgeFinset.Nonempty) (k : ℕ) :
    k ≤ G.bookSize ↔ Nonempty (Copy (bookGraph k) G) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_le, true_iff]
    obtain ⟨e, he⟩ := hG; rw [mem_edgeFinset] at he; induction e with | mk u v =>
    let f : Fin 2 ⊕ Fin 0 → V | .inl ⟨0, _⟩ => u | .inl ⟨1, _⟩ => v | .inr j => Fin.elim0 j
    refine ⟨Copy.mk { toFun := f, map_rel' := ?_ } ?_⟩
    · rintro (a | a) (b | b) hab
      · fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | exact he | exact he.symm
      · exact Fin.elim0 b
      · exact Fin.elim0 a
      · exact Fin.elim0 a
    · rintro (a | a) (b | b) hab
      · fin_cases a <;> fin_cases b <;>
          first | rfl | exact (he.ne hab).elim | exact (he.ne hab.symm).elim
      · exact Fin.elim0 b
      · exact Fin.elim0 a
      · exact Fin.elim0 a
  · exact le_bookSize_iff_nonempty_copy hk

/-- For adjacent `(u, v)` and $t \in \mathbb{N}$, the $(t + 2)$-cliques of $G$ containing $u, v$
are in bijection with the $t$-cliques of $G[N_G(u) \cap N_G(v)]$. -/
theorem card_pairCliqueFinset_eq_card_cliqueFinset_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (t : ℕ) :
    #(G.pairCliqueFinset (t + 2) u v) =
      #((G.induce (G.neighborSet u ∩ G.neighborSet v)).cliqueFinset t) := by
  let S : Set V := G.neighborSet u ∩ G.neighborSet v
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hu_not : ∀ T : Finset S, u ∉ T.map emb := fun T h ↦ by
    obtain ⟨x, -, hx⟩ := mem_map.mp h; exact G.loopless.irrefl u (hx ▸ x.property.1)
  have hv_not : ∀ T : Finset S, v ∉ T.map emb := fun T h ↦ by
    obtain ⟨x, -, hx⟩ := mem_map.mp h; exact G.loopless.irrefl v (hx ▸ x.property.2)
  refine (card_nbij (fun T : Finset S ↦ insert u (insert v (T.map emb))) ?_ ?_ ?_).symm
  · intro T hT
    have h1 := isNClique_insert_of_adj
      (isNClique_map_induce (mem_cliqueFinset_iff.mp (mem_coe.mp hT))) fun x hx ↦ by
        obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact a.property.2
    have h2 := isNClique_insert_of_adj h1 fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx
      · exact huv
      · obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact a.property.1
    exact mem_coe.mpr (mem_pairCliqueFinset.mpr ⟨h2, mem_insert_self u _,
      mem_insert_of_mem (mem_insert_self v _)⟩)
  · intro T₁ _ T₂ _ heq; dsimp only at heq
    have hu1 : u ∉ insert v (T₁.map emb) := fun h ↦ (mem_insert.mp h).elim huv.ne (hu_not T₁)
    have hu2 : u ∉ insert v (T₂.map emb) := fun h ↦ (mem_insert.mp h).elim huv.ne (hu_not T₂)
    exact insert_map_injective emb v (hv_not T₁) (hv_not T₂)
      (by rw [← erase_insert hu1, ← erase_insert hu2, heq])
  · intro C hC
    obtain ⟨hCcl, huC, hvC⟩ := mem_pairCliqueFinset.mp (mem_coe.mp hC)
    let T : Finset S := Finset.univ.filter fun x : S ↦ x.val ∈ C
    have hT_map : insert u (insert v (T.map emb)) = C := by
      ext x; simp only [T, mem_insert, mem_map, mem_filter, mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk]
      refine ⟨by rintro (rfl | rfl | ⟨a, ha, rfl⟩) <;> assumption, fun hxC ↦ ?_⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · exact Or.inr (Or.inr ⟨⟨x, hCcl.isClique huC hxC (Ne.symm hxu),
            hCcl.isClique hvC hxC (Ne.symm hxv)⟩, hxC, rfl⟩)
    refine ⟨T, mem_coe.mpr (mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦
      hCcl.isClique (mem_filter.mp ha).2 (mem_filter.mp hb).2 fun h ↦ hab (Subtype.ext h), ?_⟩),
      hT_map⟩
    have hc := congrArg Finset.card hT_map
    rw [card_insert_of_notMem (fun h ↦ (mem_insert.mp h).elim huv.ne (hu_not T)),
      card_insert_of_notMem (hv_not T), card_map, hCcl.card_eq] at hc; omega

/-- The $3$-clique joint size equals the book size: `G.jointSize 3 = G.bookSize`. -/
@[simp]
theorem jointSize_three_eq_bookSize [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.jointSize 3 = G.bookSize := by
  simp only [jointSize_def, bookSize_def]
  refine Finset.sup_congr rfl fun p hp ↦ ?_
  rw [show (3 : ℕ) = 1 + 2 by rfl,
    card_pairCliqueFinset_eq_card_cliqueFinset_induce G (mem_filter.mp hp).2 1]
  have h1 : #((G.induce (G.neighborSet p.1 ∩ G.neighborSet p.2)).cliqueFinset 1) =
      Fintype.card (G.neighborSet p.1 ∩ G.neighborSet p.2 : Set V) := by
    rw [← Finset.card_univ]
    refine (card_nbij (fun x ↦ ({x} : Finset _)) (fun _ _ ↦
      mem_coe.mpr (mem_cliqueFinset_iff.mpr (isNClique_singleton.mpr rfl)))
      (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun C hC ↦ ?_)).symm
    obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_cliqueFinset_iff.mp (mem_coe.mp hC)).card_eq
    exact ⟨x, mem_coe.mpr (mem_univ x), rfl⟩
  rw [h1, ← Set.toFinset_card]; congr 1; ext w; simp [mem_neighborFinset]

private lemma jointSize_le_of_iso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) (s : ℕ) : G.jointSize s ≤ H.jointSize s := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hcard : #(G.pairCliqueFinset s p.1 p.2) = #(H.pairCliqueFinset s (f p.1) (f p.2)) :=
    card_nbij (fun C ↦ C.map f.toEquiv.toEmbedding)
      (fun C hC ↦ by
        obtain ⟨hCcl, h1, h2⟩ := mem_pairCliqueFinset.mp (mem_coe.mp hC)
        exact mem_coe.mpr (mem_pairCliqueFinset.mpr ⟨isNClique_map_iso f hCcl,
          mem_map.mpr ⟨p.1, h1, rfl⟩, mem_map.mpr ⟨p.2, h2, rfl⟩⟩))
      (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun C hC ↦ by
        obtain ⟨hCcl, h1, h2⟩ := mem_pairCliqueFinset.mp (mem_coe.mp hC)
        refine ⟨C.map f.symm.toEquiv.toEmbedding, mem_coe.mpr (mem_pairCliqueFinset.mpr
          ⟨isNClique_map_iso f.symm hCcl, mem_map.mpr ⟨f p.1, h1, by simp⟩,
            mem_map.mpr ⟨f p.2, h2, by simp⟩⟩), ?_⟩
        ext w; simp only [mem_map, Equiv.toEmbedding_apply]
        exact ⟨fun ⟨_, ⟨_, hb, hab⟩, hba⟩ ↦ by simpa [← hba, ← hab] using hb,
          fun hw ↦ ⟨f.symm w, ⟨w, hw, rfl⟩, f.apply_symm_apply w⟩⟩)
  exact hcard ▸ card_pairCliqueFinset_le_jointSize (f.map_rel_iff.mpr (mem_filter.mp hp).2)

/-- Joint size is invariant under graph isomorphism. -/
theorem Iso.jointSize_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (s : ℕ) : G.jointSize s = H.jointSize s :=
  le_antisymm (jointSize_le_of_iso e s) (jointSize_le_of_iso e.symm s)

/-- Joint size is monotone under taking subgraphs (`G ≤ H`). -/
theorem jointSize_mono [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (s : ℕ) :
    G.jointSize s ≤ H.jointSize s :=
  Finset.sup_le fun p hp ↦ (card_le_card fun C hC ↦ by
    obtain ⟨hCcl, h1, h2⟩ := mem_pairCliqueFinset.mp hC
    exact mem_pairCliqueFinset.mpr ⟨hCcl.mono hGH, h1, h2⟩).trans
      (card_pairCliqueFinset_le_jointSize (hGH (mem_filter.mp hp).2))

end BookAndJointParameters

/-! ### 3. Edwards–Khadžiivanov–Nikiforov Book Theorem -/

section EdwardsKhadziivanovNikiforov

private lemma sum_deg_eq_sum_deg_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ z : V, ∑ y ∈ G.neighborFinset z, (G.degree y : ℝ) = ∑ y : V, (G.degree y : ℝ) ^ 2 := by
  calc ∑ z : V, ∑ y ∈ G.neighborFinset z, (G.degree y : ℝ)
      = ∑ z : V, ∑ y : V, if G.Adj z y then (G.degree y : ℝ) else 0 :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [← Finset.sum_filter]; congr 1; ext; simp [mem_neighborFinset]
    _ = ∑ y : V, ∑ z : V, if G.Adj y z then (G.degree y : ℝ) else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun z _ ↦ by simp [G.adj_comm]
    _ = ∑ y : V, (G.degree y : ℝ) ^ 2 := Finset.sum_congr rfl fun y _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have : #(Finset.univ.filter (G.Adj y)) = G.degree y := by
          rw [← card_neighborFinset_eq_degree]; congr 1; ext; simp [mem_neighborFinset]
        rw [this]; ring

private lemma sum_eB2_eq_two_mul_sum_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ z : V, f z *
        (∑ y ∈ G.neighborFinset z, (#(G.neighborFinset z ∩ G.neighborFinset y) : ℝ)) =
      2 * ∑ T ∈ G.cliqueFinset 3, ∑ x ∈ T, f x := by
  have hinner : ∀ z : V,
      (∑ y ∈ G.neighborFinset z, (#(G.neighborFinset z ∩ G.neighborFinset y) : ℝ)) =
        2 * (#((G.cliqueFinset 3).filter fun T ↦ z ∈ T) : ℝ) := fun z ↦ by
    norm_cast
    let pairs := ((G.neighborFinset z) ×ˢ (G.neighborFinset z)).filter fun p ↦ G.Adj p.1 p.2
    have hpairs : #pairs = ∑ y ∈ G.neighborFinset z,
        #(G.neighborFinset z ∩ G.neighborFinset y) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext; simp [mem_neighborFinset]
    rw [← hpairs]
    have hmap : ∀ p ∈ pairs, ({z, p.1, p.2} : Finset V) ∈ (G.cliqueFinset 3).filter (z ∈ ·) := by
      intro p hp
      obtain ⟨hmem, hadj12⟩ := mem_filter.mp hp; obtain ⟨hz1, hz2⟩ := mem_product.mp hmem
      have hpair : G.IsNClique 2 {p.1, p.2} :=
        isNClique_insert_of_adj (isNClique_singleton.mpr rfl) fun x hx ↦ by
          rw [mem_singleton.mp hx]; exact hadj12
      exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (isNClique_insert_of_adj hpair fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx
        · exact (mem_neighborFinset G z p.1).mp hz1
        · rw [mem_singleton.mp hx]; exact (mem_neighborFinset G z p.2).mp hz2), mem_insert_self z _⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ T ∈ (G.cliqueFinset 3).filter (z ∈ ·),
        #(pairs.filter fun p ↦ ({z, p.1, p.2} : Finset V) = T) = 2 := fun T hT ↦ by
      obtain ⟨hTcl, hzT⟩ := mem_filter.mp hT; have hTcl' := mem_cliqueFinset_iff.mp hTcl
      obtain ⟨a, b, hab, hTer⟩ := card_eq_two.mp (by rw [card_erase_of_mem hzT, hTcl'.card_eq])
      have ha_er : a ∈ T.erase z := hTer.symm ▸ (by simp : a ∈ ({a, b} : Finset V))
      have hb_er : b ∈ T.erase z := hTer.symm ▸ (by simp : b ∈ ({a, b} : Finset V))
      have hT_eq : T = {z, a, b} := by rw [← insert_erase hzT, hTer]
      have hza := hTcl'.isClique hzT (mem_of_mem_erase ha_er) (ne_of_mem_erase ha_er).symm
      have hzb := hTcl'.isClique hzT (mem_of_mem_erase hb_er) (ne_of_mem_erase hb_er).symm
      have hab' := hTcl'.isClique (mem_of_mem_erase ha_er) (mem_of_mem_erase hb_er) hab
      have hset : pairs.filter (fun p ↦ ({z, p.1, p.2} : Finset V) = T) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [pairs, hT_eq, mem_filter, mem_product, mem_neighborFinset, mem_insert,
          mem_singleton, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨⟨hzx, hzy⟩, hxy⟩, heq⟩
          have hx : x ∈ ({z, a, b} : Finset V) := heq ▸ by simp
          have hy : y ∈ ({z, a, b} : Finset V) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first
            | exact (hzx.ne rfl).elim | exact (hzy.ne rfl).elim | exact (hxy.ne rfl).elim
            | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hza, hzb⟩, hab'⟩, rfl⟩
          · exact ⟨⟨⟨hzb, hza⟩, hab'.symm⟩, by ext w; simp; tauto⟩
      rw [hset, card_pair (by intro h; exact hab (congrArg Prod.fst h))]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  simp_rw [hinner]
  calc ∑ z : V, f z * (2 * (#((G.cliqueFinset 3).filter fun T ↦ z ∈ T) : ℝ))
      = 2 * ∑ z : V, ∑ T ∈ G.cliqueFinset 3, if z ∈ T then f z else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    _ = 2 * ∑ T ∈ G.cliqueFinset 3, ∑ x ∈ T, f x := by
        rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← Finset.sum_filter]; congr 1; ext z; simp

private lemma edwards_local_ineq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hle : 6 * G.bookSize ≤ Fintype.card V) (z : V) :
    ((Fintype.card V : ℝ) / 3) *
        (∑ y ∈ G.neighborFinset z, (#(G.neighborFinset z ∩ G.neighborFinset y) : ℝ) -
          ∑ y ∈ G.neighborFinset z,
            (#((Finset.univ \ G.neighborFinset z) \ G.neighborFinset y) : ℝ)) ≤
      ((G.degree z : ℝ) - (Fintype.card V : ℝ) / 2) *
        ∑ y ∈ G.neighborFinset z, (#(G.neighborFinset z ∩ G.neighborFinset y) : ℝ) := by
  set n := Fintype.card V; let b : ℝ := (n : ℝ) / 6
  have hb_ge : (G.bookSize : ℝ) ≤ b := by
    have : (6 * G.bookSize : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    dsimp only [b]; linarith
  let B := G.neighborFinset z; let A := Finset.univ \ B
  let r (y : V) : ℕ := #(A \ G.neighborFinset y)
  let eB2 : ℝ := ∑ y ∈ B, (#(B ∩ G.neighborFinset y) : ℝ)
  let ebar : ℝ := ∑ y ∈ B, (r y : ℝ)
  have hA_card : #A = n - G.degree z := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_neighborFinset_eq_degree]
  have hdeg_le : G.degree z ≤ n := by rw [← card_neighborFinset_eq_degree]; exact card_le_univ _
  have hpair : ∀ y₁ ∈ B, ∀ y₂ ∈ B ∩ G.neighborFinset y₁,
      (n : ℝ) - (G.degree z : ℝ) - b ≤ (r y₁ : ℝ) + (r y₂ : ℝ) := fun y₁ _ y₂ hy₂ ↦ by
    have hadj12 : G.Adj y₁ y₂ := (mem_neighborFinset G y₁ y₂).mp (mem_inter.mp hy₂).2
    have hcov : A ⊆ (A \ G.neighborFinset y₁) ∪ (A \ G.neighborFinset y₂) ∪
        (G.neighborFinset y₁ ∩ G.neighborFinset y₂) := fun w hw ↦ by
      by_cases h1 : w ∈ G.neighborFinset y₁
      · by_cases h2 : w ∈ G.neighborFinset y₂
        · exact mem_union_right _ (mem_inter.mpr ⟨h1, h2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hw, h2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hw, h1⟩))
    have hleR : (#A : ℝ) ≤ (r y₁ : ℝ) + (r y₂ : ℝ) + (G.bookSize : ℝ) := by
      exact_mod_cast ((card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))).trans
        (Nat.add_le_add_left (card_inter_neighborFinset_le_bookSize hadj12) _)
    rw [hA_card, Nat.cast_sub hdeg_le] at hleR; linarith
  have hsum_pair : ((n : ℝ) - (G.degree z : ℝ) - b) * eB2 ≤
      ∑ y₁ ∈ B, ∑ y₂ ∈ B ∩ G.neighborFinset y₁, ((r y₁ : ℝ) + (r y₂ : ℝ)) := by
    calc ((n : ℝ) - (G.degree z : ℝ) - b) * eB2
        = ∑ y₁ ∈ B, ∑ _ ∈ B ∩ G.neighborFinset y₁, ((n : ℝ) - (G.degree z : ℝ) - b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun y₁ hy₁ ↦ Finset.sum_le_sum fun y₂ hy₂ ↦ hpair y₁ hy₁ y₂ hy₂
  have hsymm : ∑ y₁ ∈ B, ∑ y₂ ∈ B ∩ G.neighborFinset y₁, ((r y₁ : ℝ) + (r y₂ : ℝ)) =
      2 * ∑ y ∈ B, (#(B ∩ G.neighborFinset y) : ℝ) * (r y : ℝ) := by
    have h1 : ∑ y₁ ∈ B, ∑ _ ∈ B ∩ G.neighborFinset y₁, (r y₁ : ℝ) =
        ∑ y ∈ B, (#(B ∩ G.neighborFinset y) : ℝ) * (r y : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ y₁ ∈ B, ∑ y₂ ∈ B ∩ G.neighborFinset y₁, (r y₂ : ℝ) =
        ∑ y₂ ∈ B, (#(B ∩ G.neighborFinset y₂) : ℝ) * (r y₂ : ℝ) := by
      calc ∑ y₁ ∈ B, ∑ y₂ ∈ B ∩ G.neighborFinset y₁, (r y₂ : ℝ)
          = ∑ y₁ ∈ B, ∑ y₂ ∈ B, if G.Adj y₁ y₂ then (r y₂ : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [← Finset.sum_filter]; congr 1; ext; simp [mem_neighborFinset]
        _ = ∑ y₂ ∈ B, ∑ y₁ ∈ B, if G.Adj y₂ y₁ then (r y₂ : ℝ) else 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]
        _ = ∑ y₂ ∈ B, (#(B ∩ G.neighborFinset y₂) : ℝ) * (r y₂ : ℝ) :=
            Finset.sum_congr rfl fun y₂ _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hfilt : B.filter (G.Adj y₂) = B ∩ G.neighborFinset y₂ := by
                ext; simp [mem_neighborFinset]
              rw [hfilt]
    simp_rw [Finset.sum_add_distrib]; rw [h1, h2]; ring
  have hbound : ∑ y ∈ B, (#(B ∩ G.neighborFinset y) : ℝ) * (r y : ℝ) ≤ b * ebar := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hy_le : (#(B ∩ G.neighborFinset y) : ℝ) ≤ (G.bookSize : ℝ) := by
      exact_mod_cast card_inter_neighborFinset_le_bookSize ((mem_neighborFinset G z y).mp hy)
    exact hy_le.trans hb_ge
  have hcomb : ((n : ℝ) - (G.degree z : ℝ) - b) * eB2 ≤ 2 * b * ebar := by linarith
  change ((n : ℝ) / 3) * (eB2 - ebar) ≤ ((G.degree z : ℝ) - (n : ℝ) / 2) * eB2
  dsimp only [b] at hcomb; linarith

/-- **Edwards–Khadžiivanov–Nikiforov Book Theorem**: every finite simple graph $G$ on $n$ vertices
with $n^2 < 4 e(G)$ (more than $n^2 / 4$ edges) satisfies $n < 6\,\mathrm{bk}(G)$. -/
theorem card_lt_six_mul_bookSize_of_sq_lt_four_mul_card_edgeFinset
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : Fintype.card V ^ 2 < 4 * #G.edgeFinset) :
    Fintype.card V < 6 * G.bookSize := by
  set n := Fintype.card V; set m := #G.edgeFinset
  by_cases hcase : ∃ T ∈ G.cliqueFinset 3, 3 * n < 2 * ∑ x ∈ T, G.degree x
  · obtain ⟨T, hT, hTsum⟩ := hcase
    have hTcl := mem_cliqueFinset_iff.mp hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hTcl.card_eq
    have hsum_deg : ∑ u ∈ ({x, y, z} : Finset V), G.degree u =
        G.degree x + G.degree y + G.degree z := by
      rw [sum_insert (by simp [hxy, hxz]), sum_pair hyz]; ring
    have hind : ∀ w : V,
        (if G.Adj x w then 1 else 0) + (if G.Adj y w then 1 else 0) + (if G.Adj z w then 1 else 0) ≤
        (if G.Adj x w ∧ G.Adj y w then 1 else 0) + (if G.Adj y w ∧ G.Adj z w then 1 else 0) +
          (if G.Adj z w ∧ G.Adj x w then 1 else 0) + 1 := fun w ↦ by
      by_cases hx : G.Adj x w <;> by_cases hy : G.Adj y w <;> by_cases hz : G.Adj z w <;> simp [*]
    have hsum_ind := Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ hind w
    have hdeg_s : ∀ u : V, ∑ w : V, (if G.Adj u w then 1 else 0) = G.degree u := fun u ↦ by
      rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
      congr 1; ext; simp [mem_neighborFinset]
    have hpair_s : ∀ u v : V, ∑ w : V, (if G.Adj u w ∧ G.Adj v w then 1 else 0) =
        #(G.neighborFinset u ∩ G.neighborFinset v) := fun u v ↦ by
      rw [← Finset.card_filter]; congr 1; ext; simp [mem_neighborFinset]
    simp only [Finset.sum_add_distrib, hdeg_s, hpair_s, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] at hsum_ind
    have hb1 := card_inter_neighborFinset_le_bookSize (hTcl.isClique (by simp) (by simp) hxy)
    have hb2 := card_inter_neighborFinset_le_bookSize (hTcl.isClique (by simp) (by simp) hyz)
    have hb3 := card_inter_neighborFinset_le_bookSize (hTcl.isClique (by simp) (by simp) hxz).symm
    omega
  · push Not at hcase; by_contra hle; push Not at hle
    have hn_pos : 0 < n := by
      by_contra h0; have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      have : m = 0 := by simp [m, card_eq_zero, eq_empty_iff_forall_notMem]
      omega
    let eB2 (z : V) : ℝ :=
      ∑ y ∈ G.neighborFinset z, (#(G.neighborFinset z ∩ G.neighborFinset y) : ℝ)
    let ebar (z : V) : ℝ :=
      ∑ y ∈ G.neighborFinset z, (#((Finset.univ \ G.neighborFinset z) \ G.neighborFinset y) : ℝ)
    have hsum_hand : ∑ z : V, (G.degree z : ℝ) = 2 * (m : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hdeg_le : ∀ z : V, G.degree z ≤ n := fun z ↦ by
      rw [← card_neighborFinset_eq_degree]; exact card_le_univ _
    have hmain_id : 2 * ∑ z : V, (G.degree z : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ) =
        ∑ z : V, (eB2 z - ebar z) := by
      have hrow : ∀ z : V, ∑ y ∈ G.neighborFinset z, (G.degree y : ℝ) =
          (G.degree z : ℝ) * ((n : ℝ) - (G.degree z : ℝ)) - ebar z + eB2 z := fun z ↦ by
        have hpt : ∀ y ∈ G.neighborFinset z, (G.degree y : ℝ) =
            (n : ℝ) - (G.degree z : ℝ) -
              (#((Finset.univ \ G.neighborFinset z) \ G.neighborFinset y) : ℝ) +
              (#(G.neighborFinset z ∩ G.neighborFinset y) : ℝ) := fun y _ ↦ by
          have hp1 : #(G.neighborFinset y) = #(G.neighborFinset z ∩ G.neighborFinset y) +
              #((Finset.univ \ G.neighborFinset z) ∩ G.neighborFinset y) := by
            rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
              (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1)]
            congr 1; ext; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          have hp2 : #(Finset.univ \ G.neighborFinset z) =
              #((Finset.univ \ G.neighborFinset z) \ G.neighborFinset y) +
                #((Finset.univ \ G.neighborFinset z) ∩ G.neighborFinset y) :=
            (Finset.card_sdiff_add_card_inter _ _).symm
          have h1 : (G.degree y : ℝ) = (#(G.neighborFinset z ∩ G.neighborFinset y) : ℝ) +
              (#((Finset.univ \ G.neighborFinset z) ∩ G.neighborFinset y) : ℝ) := by
            rw [← card_neighborFinset_eq_degree]; exact_mod_cast hp1
          have h3 : (#(Finset.univ \ G.neighborFinset z) : ℝ) =
              (#((Finset.univ \ G.neighborFinset z) \ G.neighborFinset y) : ℝ) +
                (#((Finset.univ \ G.neighborFinset z) ∩ G.neighborFinset y) : ℝ) := by
            exact_mod_cast hp2
          rw [card_sdiff_of_subset (subset_univ _), card_univ, card_neighborFinset_eq_degree,
            Nat.cast_sub (hdeg_le z)] at h3; linarith
        rw [Finset.sum_congr rfl hpt]
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ebar, eB2,
          card_neighborFinset_eq_degree]; ring
      have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun z _ ↦ hrow z
      rw [sum_deg_eq_sum_deg_sq] at htot
      have hexp : ∑ z : V, ((G.degree z : ℝ) * ((n : ℝ) - (G.degree z : ℝ)) - ebar z + eB2 z) =
          (∑ z : V, (G.degree z : ℝ)) * (n : ℝ) - ∑ z : V, (G.degree z : ℝ) ^ 2 +
            ∑ z : V, (eB2 z - ebar z) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, mul_sub, ← sq]
        ring
      rw [hexp, hsum_hand] at htot; linarith
    let t (z : V) : ℝ := (G.degree z : ℝ) - (n : ℝ) / 2
    have hsum_t_pos : 0 < ∑ z : V, t z := by
      have : ∑ z : V, t z = 2 * (m : ℝ) - (n : ℝ) ^ 2 / 2 := by
        simp only [t, Finset.sum_sub_distrib, hsum_hand, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]; ring
      have : (n : ℝ) ^ 2 < 4 * (m : ℝ) := by exact_mod_cast hm
      linarith
    have hLHS_pos : 0 < 2 * ∑ z : V, (G.degree z : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ) := by
      have hquad : 2 * ∑ z : V, (G.degree z : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ) =
          (n : ℝ) * (∑ z : V, t z) + 2 * ∑ z : V, (t z) ^ 2 := by
        have hsum_pt : (n : ℝ) * (∑ z : V, t z) + 2 * ∑ z : V, (t z) ^ 2 =
            ∑ z : V, (2 * (G.degree z : ℝ) ^ 2 - (n : ℝ) * (G.degree z : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ ↦ by dsimp [t]; ring
        rw [hsum_pt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_hand]; ring
      have : 0 ≤ ∑ z : V, (t z) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos; nlinarith
    have hsum_local : ((n : ℝ) / 3) * (∑ z : V, (eB2 z - ebar z)) ≤ ∑ z : V, t z * eB2 z := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z _ ↦ edwards_local_ineq G hle z
    have hsum_tri : ∑ z : V, t z * eB2 z ≤ 0 := by
      rw [sum_eB2_eq_two_mul_sum_triangles]
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun T hT ↦ ?_)
      have hTle : (2 * ∑ x ∈ T, G.degree x : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hcase T hT
      have hsumT : ∑ x ∈ T, t x = ((∑ x ∈ T, G.degree x : ℕ) : ℝ) - 3 * (n : ℝ) / 2 := by
        simp only [t, Finset.sum_sub_distrib, Finset.sum_const,
          (mem_cliqueFinset_iff.mp hT).card_eq, nsmul_eq_mul, Nat.cast_sum]; norm_num; ring
      linarith
    have hpos : 0 < ((n : ℝ) / 3) * (2 * ∑ z : V, (G.degree z : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ)) :=
      mul_pos (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos; positivity) hLHS_pos
    rw [hmain_id] at hpos; linarith

/-- Real-valued form of the Edwards–Khadžiivanov–Nikiforov book theorem: if
$e(G) > |V(G)|^2 / 4$, then $\mathrm{bk}(G) > |V(G)| / 6$. -/
theorem card_div_six_lt_bookSize_of_sq_div_four_lt_card_edgeFinset
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V : ℝ) ^ 2 / 4 < (#G.edgeFinset : ℝ)) :
    (Fintype.card V : ℝ) / 6 < (G.bookSize : ℝ) := by
  have hmNat : Fintype.card V ^ 2 < 4 * #G.edgeFinset := by
    exact_mod_cast (by push_cast; linarith :
      ((Fintype.card V ^ 2 : ℕ) : ℝ) < ((4 * #G.edgeFinset : ℕ) : ℝ))
  have hlt : ((Fintype.card V : ℕ) : ℝ) < ((6 * G.bookSize : ℕ) : ℝ) := by
    exact_mod_cast card_lt_six_mul_bookSize_of_sq_lt_four_mul_card_edgeFinset G hmNat
  push_cast at hlt; linarith

end EdwardsKhadziivanovNikiforov

/-! ### 4. Neighborhood Turán Excess and Generalized-Book Supersaturation -/

section GeneralizedBookSupersaturation

/-- The degree of a vertex `v` in `G.induce S` equals `#(G.neighborFinset v.1 ∩ S)`. -/
theorem degree_induce_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = #(G.neighborFinset v.val ∩ S) := by
  rw [← card_neighborFinset_eq_degree]
  refine card_nbij Subtype.val (fun w hw ↦ by
    rw [mem_coe, mem_inter, mem_neighborFinset]
    exact ⟨(mem_neighborFinset (G.induce (S : Set V)) v w).mp (mem_coe.mp hw), w.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ by
      obtain ⟨hadj, hwS⟩ := mem_inter.mp (mem_coe.mp hw)
      exact ⟨⟨w, hwS⟩, mem_coe.mpr ((mem_neighborFinset (G.induce (S : Set V)) v ⟨w, hwS⟩).mpr
        ((mem_neighborFinset G v.val w).mp hadj)), rfl⟩)

/-- Inducing a graph on `Finset.univ` preserves the number of edges. -/
theorem card_edgeFinset_induce_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #((G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset) = #G.edgeFinset :=
  card_nbij (Sym2.map Subtype.val)
    (fun e he ↦ by rw [mem_coe, mem_edgeFinset] at he ⊢; induction e with | mk _ _ => exact he)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
    (fun e he ↦ by
      rw [mem_coe, mem_edgeFinset] at he; induction e with | mk a b =>
      exact ⟨s(⟨a, mem_univ a⟩, ⟨b, mem_univ b⟩), mem_coe.mpr (mem_edgeFinset.mpr he), rfl⟩)

/-- Edge count of `G` is at most the induced edge count on `S` plus the degree sum outside `S`. -/
theorem card_edgeFinset_induce_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #G.edgeFinset ≤ #((G.induce (S : Set V)).edgeFinset) + ∑ w ∈ Finset.univ \ S, G.degree w := by
  set H := G.induce (S : Set V)
  change #G.edgeFinset ≤ #H.edgeFinset + ∑ w ∈ Finset.univ \ S, G.degree w
  have hG2 := G.sum_degrees_eq_twice_card_edges
  have hH2 := H.sum_degrees_eq_twice_card_edges
  have hpart : ∑ v : V, G.degree v = ∑ v ∈ S, G.degree v + ∑ w ∈ Finset.univ \ S, G.degree w := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h2).2 h1)]
    congr 1; ext; simp
  have hS_split : ∑ v ∈ S, G.degree v =
      ∑ v : (S : Set V), H.degree v + ∑ v ∈ S, #(G.neighborFinset v ∩ (Finset.univ \ S)) := by
    have hsumH : ∑ v : (S : Set V), H.degree v = ∑ v ∈ S, #(G.neighborFinset v ∩ S) := by
      have : ∀ v : (S : Set V), H.degree v = #(G.neighborFinset v.val ∩ S) := degree_induce_eq G S
      simp_rw [this]; exact Finset.sum_coe_sort S fun v ↦ #(G.neighborFinset v ∩ S)
    rw [hsumH, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint (Finset.disjoint_left.mpr
      fun _ h1 h2 ↦ (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2)]
    congr 1; ext; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
  have hcross : ∑ v ∈ S, #(G.neighborFinset v ∩ (Finset.univ \ S)) ≤
      ∑ w ∈ Finset.univ \ S, G.degree w := by
    calc ∑ v ∈ S, #(G.neighborFinset v ∩ (Finset.univ \ S))
        = ∑ v ∈ S, ∑ w ∈ Finset.univ \ S, if G.Adj v w then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [← Finset.card_filter]; congr 1; ext; simp [mem_neighborFinset, and_comm]
      _ = ∑ w ∈ Finset.univ \ S, #(G.neighborFinset w ∩ S) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.card_filter]; congr 1; ext; simp [mem_neighborFinset, G.adj_comm, and_comm]
      _ ≤ ∑ w ∈ Finset.univ \ S, G.degree w := Finset.sum_le_sum fun w _ ↦ by
          rw [← card_neighborFinset_eq_degree]; exact card_le_card inter_subset_left
  omega

/-- Parabolic neighborhood Turán-excess inequality at a maximum-degree vertex `x`. -/
theorem edgeFinset_induce_neighbor_excess {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (x : V)
    (hmax : ∀ w : V, G.degree w ≤ G.degree x) :
    ((#G.edgeFinset : ℝ) - (1 - 1 / ((r + 1 : ℕ) : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2) +
        (((r + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) *
          ((G.degree x : ℝ) - (r : ℝ) / ((r + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ)) ^ 2 ≤
      (#((G.induce (G.neighborFinset x : Set V)).edgeFinset) : ℝ) -
        (1 - 1 / (r : ℝ)) * (G.degree x : ℝ) ^ 2 / 2 := by
  classical
  set n := Fintype.card V; set D := G.degree x; set B := G.neighborFinset x
  have hD_le : D ≤ n := by
    have : #(G.neighborFinset x) ≤ Fintype.card V := card_le_univ _
    rwa [card_neighborFinset_eq_degree] at this
  have hsum_le : ∑ w ∈ Finset.univ \ B, G.degree w ≤ (n - D) * D :=
    (Finset.sum_le_sum fun w _ ↦ hmax w).trans_eq (by
      rw [Finset.sum_const, card_sdiff_of_subset (subset_univ _), card_univ,
        card_neighborFinset_eq_degree, smul_eq_mul])
  have hedge : (#G.edgeFinset : ℝ) ≤
      (#((G.induce (B : Set V)).edgeFinset) : ℝ) + ((n : ℝ) - (D : ℝ)) * (D : ℝ) := by
    have h2 : (#G.edgeFinset : ℝ) ≤
        (#((G.induce (B : Set V)).edgeFinset) : ℝ) + (((n - D) * D : ℕ) : ℝ) := by
      exact_mod_cast (card_edgeFinset_induce_compl_le G B).trans (Nat.add_le_add_left hsum_le _)
    rwa [Nat.cast_mul, Nat.cast_sub hD_le] at h2
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hid : ((n : ℝ) - (D : ℝ)) * (D : ℝ) + (1 - 1 / (r : ℝ)) * (D : ℝ) ^ 2 / 2 =
      (1 - 1 / ((r + 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 / 2 -
        (((r + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) *
          ((D : ℝ) - (r : ℝ) / ((r + 1 : ℕ) : ℝ) * (n : ℝ)) ^ 2 := by
    push_cast; field_simp [hr0, hr1]; ring
  linarith

/-- **Generalized-book supersaturation** for all $r \ge 2$: if
$e(G) > \left(1 - \frac{1}{r}\right) \frac{n^2}{2}$, then $\mathrm{bk}_r(G) > \frac{n}{3r}$. -/
theorem card_div_three_mul_lt_genBookSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hm : (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 < (#G.edgeFinset : ℝ)) :
    (Fintype.card V : ℝ) / (3 * (r : ℝ)) < (G.genBookSize r : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k generalizing V with
  | zero =>
    rw [Nat.zero_add, genBookSize_two_eq_bookSize]
    have := card_div_six_lt_bookSize_of_sq_div_four_lt_card_edgeFinset G
      (by push_cast at hm; linarith)
    push_cast; linarith
  | succ k ih =>
    set r' : ℕ := k + 2; set n := Fintype.card V
    have hn_pos : 0 < n := by
      by_contra h0; have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      have hm0 : #G.edgeFinset = 0 := by simp [card_eq_zero, eq_empty_iff_forall_notMem]
      have hn0 : n = 0 := by omega
      simp [hn0, hm0] at hm
    have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
    obtain ⟨x, -, hx_max⟩ :=
      Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
    set D := G.degree x; set B := G.neighborFinset x; set H := G.induce (B : Set V)
    have hcardB : Fintype.card (B : Set V) = D := by
      rw [card_coe_set, card_neighborFinset_eq_degree]
    have hD_gt : (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) * (n : ℝ) < (D : ℝ) := by
      have h2m : (2 * #G.edgeFinset : ℝ) ≤ (n : ℝ) * (D : ℝ) := by
        exact_mod_cast (by
          rw [← G.sum_degrees_eq_twice_card_edges]
          exact (Finset.sum_le_sum fun v _ ↦ hx_max v (mem_univ v)).trans_eq (by simp [n, D]) :
          2 * #G.edgeFinset ≤ n * D)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have h1 : (1 - 1 / ((r' + 1 : ℕ) : ℝ)) = (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [show k + 1 + 2 = r' + 1 by omega, h1] at hm; nlinarith
    have hpar := edgeFinset_induce_neighbor_excess G (r := r') (by omega) x fun w ↦
      hx_max w (mem_univ w)
    have hH_edges :
        (1 - 1 / (r' : ℝ)) * (Fintype.card (B : Set V) : ℝ) ^ 2 / 2 < (#H.edgeFinset : ℝ) := by
      rw [hcardB]
      have hsq : 0 ≤ (((r' + 1 : ℕ) : ℝ) / (2 * (r' : ℝ))) *
          ((D : ℝ) - (r' : ℝ) / ((r' + 1 : ℕ) : ℝ) * (n : ℝ)) ^ 2 := by positivity
      rw [show k + 1 + 2 = r' + 1 by omega] at hm; linarith
    have hIH := ih H (by omega) hH_edges; rw [hcardB] at hIH
    have hlift : H.genBookSize r' ≤ G.genBookSize (r' + 1) := by
      refine Finset.sup_le fun K hK ↦ ?_
      let emb : (B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hK'cl : G.IsNClique (r' + 1) (insert x (K.map emb)) :=
        isNClique_insert_of_adj (isNClique_map_induce (mem_cliqueFinset_iff.mp hK)) fun u hu ↦ by
          obtain ⟨v, -, rfl⟩ := mem_map.mp hu; exact (mem_neighborFinset G x v.val).mp v.property
      refine (Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)).trans (card_commonNeighbors_le_genBookSize hK'cl)
      have hw_adj := (mem_filter.mp (mem_coe.mp hw)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun u hu ↦ ?_⟩)
      rcases mem_insert.mp hu with hux | hu
      · rw [hux]; exact (mem_neighborFinset G x w.val).mp w.property
      · obtain ⟨v, hv, rfl⟩ := mem_map.mp hu; exact hw_adj v hv
    have hstep : (n : ℝ) / (3 * ((r' + 1 : ℕ) : ℝ)) < (D : ℝ) / (3 * (r' : ℝ)) := by
      have hr1 : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hD_gt hr1
      field_simp [hr1.ne'] at hmul; linarith
    have hliftR : (H.genBookSize r' : ℝ) ≤ (G.genBookSize (r' + 1) : ℝ) := by exact_mod_cast hlift
    rw [show k + 1 + 2 = r' + 1 by omega]; linarith

/-- Natural-number form of generalized-book supersaturation: for $r \ge 2$,
$(r - 1) n^2 < 2 r e(G) \implies n < 3 r\,\mathrm{bk}_r(G)$. -/
theorem card_lt_three_mul_genBookSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hm : (r - 1) * Fintype.card V ^ 2 < 2 * r * #G.edgeFinset) :
    Fintype.card V < 3 * r * G.genBookSize r := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hmR : (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 < (#G.edgeFinset : ℝ) := by
    have h1 : ((r - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 < 2 * (r : ℝ) * (#G.edgeFinset : ℝ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1
    have h2 : (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 =
        ((r : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 / (2 * (r : ℝ)) := by field_simp [hr0.ne']
    rw [h2, div_lt_iff₀ (by positivity)]; linarith
  have hlt := card_div_three_mul_lt_genBookSize G hr hmR
  rw [div_lt_iff₀ (by positivity)] at hlt
  exact_mod_cast (by push_cast; linarith :
    ((Fintype.card V : ℕ) : ℝ) < ((3 * r * G.genBookSize r : ℕ) : ℝ))

end GeneralizedBookSupersaturation

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Witness on `bookGraph 3`: it has `7` edges, book size `3`, is chordal, and has chromatic
number `3`. -/
theorem bookGraph_three_witness :
    #(bookGraph 3).edgeFinset = 7 ∧ (bookGraph 3).bookSize = 3 ∧
      (bookGraph 3).IsChordal ∧ (bookGraph 3).chromaticNumber = 3 := by
  refine ⟨card_edgeFinset_bookGraph 3, ?_, isChordal_bookGraph 3,
    by simpa [bookGraph_def] using chromaticNumber_genBookGraph (r := 2) (k := 3) (by omega)⟩
  decide

/-- Witness on `⊤ : SimpleGraph (Fin 4)`: `bookSize = 2`, `genBookSize 3 = 1`, and
`jointSize 4 = 1`. -/
theorem completeGraph_fin_four_book_witness :
    (⊤ : SimpleGraph (Fin 4)).bookSize = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).genBookSize 3 = 1 ∧
      (⊤ : SimpleGraph (Fin 4)).jointSize 4 = 1 :=
  ⟨by decide, by decide, by decide⟩

/-- Witness on $K_{3, 3} = I_3 \vee I_3$: triangle-free, `bookSize = 0`, `(bookGraph 1).Free`. -/
theorem completeBipartite_fin_three_book_witness :
    ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))).bookSize = 0 ∧
      (bookGraph 1).Free ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))) := by
  have hbk : ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))).bookSize = 0 := by decide
  exact ⟨hbk, (free_bookGraph_iff (k := 1) le_rfl).mpr (by omega)⟩

end Witnesses

end SimpleGraph
