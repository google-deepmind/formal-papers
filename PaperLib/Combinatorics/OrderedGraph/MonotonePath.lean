module

public import PaperLib.Combinatorics.OrderedGraph.ExtremalRamsey
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Relative Ordered Extremal Numbers, Subadditivity, and Monotone Paths

Extremal and Ramsey theory for general ordered host graphs and monotone paths on top of
`PaperLib.Combinatorics.OrderedGraph.ExtremalRamsey`:

1. **Relative ordered extremal numbers**: `SimpleGraph.orderedRelativeExtremalNumber` unifying
   `orderedExtremalNumber`, `orderedTuranNumber`, and `orderedBipartiteTuranNumber`, with host and
   pattern monotonicity, isolate sharpness, and order-reversal invariance.
2. **Bipartite and multi-block subadditivity**: horizontal and vertical subadditivity of
   `orderedBipartiteTuranNumber` and general `m`-block interval subadditivity of
   `orderedTuranNumber`.
3. **Longest monotone paths and exact ordered Turán number of `pathGraph k`**:
   `longestMonotonePathLen`, `(k - 1)`-colorability of ordered `pathGraph k`-free graphs,
   consecutive-interval `orderedTuranGraph` isomorphic to Mathlib's `turanGraph`, exact formula
   `turanEdgeCount`, and `orderedTuranNumber n (pathGraph k) = turanEdgeCount (k - 1) n`.
4. **Erdős–Szekeres exact ordered Ramsey number of monotone paths**:
   `orderedRamseyNumber₂ (pathGraph s) (pathGraph t) = (s - 1) * (t - 1) + 1`,
   `orderedRamseyNumber (pathGraph n) = (n - 1) ^ 2 + 1`, and the strict separation `3 < 5 < 6`.

## Main declarations

- **Relative ordered extremal numbers**: `SimpleGraph.orderedRelativeExtremalNumber`,
  `orderedRelativeExtremalNumber_le_iff`, `lt_orderedRelativeExtremalNumber_iff`,
  `card_edgeFinset_le_orderedRelativeExtremalNumber`,
  `orderedRelativeExtremalNumber_le_card_edgeFinset`, `orderedRelativeExtremalNumber_top`,
  `orderedRelativeExtremalNumber_top_fin`,
  `orderedRelativeExtremalNumber_orderedBipartiteCompleteGraph`,
  `orderedRelativeExtremalNumber_mono_left`,
  `orderedRelativeExtremalNumber_mono_of_isOrderedContained`,
  `orderedRelativeExtremalNumber_mono_right`, `orderedRelativeExtremalNumber_reverseOrderedGraph`,
  `orderedRelativeExtremalNumber_isolate_sharpness_witness`.
- **Subadditivity**: `SimpleGraph.orderedBipartiteTuranNumber_add_left_le`,
  `orderedBipartiteTuranNumber_add_right_le`, `orderedBipartiteTuranNumber_sum_left_le`,
  `orderedTuranNumber_sum_le`.
- **Monotone-path Turán**: `SimpleGraph.longestMonotonePathLen`,
  `one_le_longestMonotonePathLen`, `longestMonotonePathLen_lt_of_adj`,
  `exists_orderedCopy_pathGraph_longestMonotonePathLen`, `longestMonotonePathLen_lt_of_orderedFree`,
  `colorable_of_orderedFree_pathGraph`, `turanEdgeCount`, `turanEdgeCount_eq_turanNumber`,
  `turanEdgeCount_le_real`, `turanBlock`, `orderedTuranGraph`,
  `nonempty_iso_turanGraph_orderedTuranGraph`, `card_edgeFinset_orderedTuranGraph`,
  `orderedFree_pathGraph_orderedTuranGraph`, `card_edgeFinset_le_turanEdgeCount_of_colorable`,
  `orderedTuranNumber_pathGraph_eq_turanEdgeCount`, `orderedTuranNumber_pathGraph_le_real`.
- **Monotone-path Ramsey**: `SimpleGraph.isOrderedRamsey₂_top_pathGraph`,
  `not_isOrderedRamsey₂_top_pathGraph`, `orderedRamseyNumber₂_pathGraph`,
  `orderedRamseyNumber_pathGraph`, `edgeRamseyNumber₂_pathGraph_three`,
  `orderedRamseyNumber_pathGraph_three`,
  `edgeRamseyNumber₂_pathGraph_three_lt_orderedRamseyNumber_lt_cliqueRamsey`.

## References

* Gaurav Kucheriya, Allan Lo, Jan Petr, Amedeo Sgueglia, Jun Yan, *Ordered Ramsey and Turán
  numbers of alternating paths and their variants*, arXiv:2603.12358 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Relative ordered extremal numbers -/

section OrderedRelativeExtremalNumber

private lemma bddAbove_relEdgeCardSet {V : Type*} [Finite V] (P Q : SimpleGraph V → Prop) :
    BddAbove { m : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
      P G ∧ Q G ∧ #G.edgeFinset = m } := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨(Fintype.card V).choose 2, fun _ ⟨G, _, _, _, hm⟩ ↦ ?_⟩
  exact hm ▸ (Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr le_top)).trans_eq
    card_edgeFinset_top_eq_card_choose_two

private lemma sSup_relEdgeCardSet_le_iff {V : Type*} [Finite V]
    (P Q : SimpleGraph V → Prop) (m : ℕ) :
    sSup { k : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
        P G ∧ Q G ∧ #G.edgeFinset = k } ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [Fintype G.edgeSet], P G → Q G → #G.edgeFinset ≤ m := by
  set S : Set ℕ :=
    { k : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet), P G ∧ Q G ∧ #G.edgeFinset = k }
  by_cases hne : S.Nonempty
  · rw [csSup_le_iff (bddAbove_relEdgeCardSet P Q) hne]
    exact ⟨fun h G _ hP hQ ↦ h #G.edgeFinset ⟨G, inferInstance, hP, hQ, rfl⟩,
      fun h _ ⟨G, _, hP, hQ, hk⟩ ↦ hk ▸ h hP hQ⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact ⟨fun _ G _ hP hQ ↦ False.elim (hne ⟨#G.edgeFinset, ⟨G, inferInstance, hP, hQ, rfl⟩⟩),
      fun _ ↦ Nat.zero_le m⟩

/-- The relative ordered extremal number `ex_<(F, H)`: the supremum of edge counts over ordered
`H`-free spanning subgraphs of an ordered host graph `F` (`0` if none exists). -/
noncomputable def orderedRelativeExtremalNumber {V W : Type*} [Preorder V] [Preorder W]
    (F : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
    G ≤ F ∧ H.OrderedFree G ∧ #G.edgeFinset = m }

/-- Definitional expansion of `SimpleGraph.orderedRelativeExtremalNumber`. -/
theorem orderedRelativeExtremalNumber_def {V W : Type*} [Preorder V] [Preorder W]
    (F : SimpleGraph V) (H : SimpleGraph W) :
    orderedRelativeExtremalNumber F H =
      sSup { m : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
        G ≤ F ∧ H.OrderedFree G ∧ #G.edgeFinset = m } := rfl

section RelativeBasic

variable {W : Type*} [Preorder W]

/-- On the complete host graph `⊤`, `orderedRelativeExtremalNumber` reduces to
`orderedExtremalNumber`. -/
theorem orderedRelativeExtremalNumber_top (V : Type*) [Preorder V] (H : SimpleGraph W) :
    orderedRelativeExtremalNumber (⊤ : SimpleGraph V) H = orderedExtremalNumber V H := by
  rw [orderedRelativeExtremalNumber_def, orderedExtremalNumber_def]; congr 1; ext m
  exact ⟨fun ⟨G, hF, _, hfree, hm⟩ ↦ ⟨G, hF, hfree, hm⟩,
    fun ⟨G, hF, hfree, hm⟩ ↦ ⟨G, hF, le_top, hfree, hm⟩⟩

/-- On `⊤` on `Fin N`, `orderedRelativeExtremalNumber` reduces to `orderedTuranNumber`. -/
theorem orderedRelativeExtremalNumber_top_fin (N : ℕ) (H : SimpleGraph W) :
    orderedRelativeExtremalNumber (⊤ : SimpleGraph (Fin N)) H = orderedTuranNumber N H := by
  rw [orderedRelativeExtremalNumber_top, orderedTuranNumber_def]

/-- On `orderedBipartiteCompleteGraph N₁ N₂`, `orderedRelativeExtremalNumber` reduces to
`orderedBipartiteTuranNumber`. -/
theorem orderedRelativeExtremalNumber_orderedBipartiteCompleteGraph
    (N₁ N₂ : ℕ) (H : SimpleGraph W) :
    orderedRelativeExtremalNumber (orderedBipartiteCompleteGraph N₁ N₂) H =
      orderedBipartiteTuranNumber N₁ N₂ H := by
  rw [orderedRelativeExtremalNumber_def, orderedBipartiteTuranNumber_def]; congr 1; ext m
  exact ⟨fun ⟨G, hF, hle, hfree, hm⟩ ↦ ⟨G, hF, ⟨hle, hfree⟩, hm⟩,
    fun ⟨G, hF, ⟨hle, hfree⟩, hm⟩ ↦ ⟨G, hF, hle, hfree, hm⟩⟩

end RelativeBasic

section RelativeFinite

variable {V W : Type*} [Finite V] [Preorder V] [Preorder W]

/-- `orderedRelativeExtremalNumber F H ≤ m` iff every ordered `H`-free spanning subgraph of `F`
has at most `m` edges. -/
theorem orderedRelativeExtremalNumber_le_iff (F : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    orderedRelativeExtremalNumber F H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [Fintype G.edgeSet],
        G ≤ F → H.OrderedFree G → #G.edgeFinset ≤ m :=
  sSup_relEdgeCardSet_le_iff (· ≤ F) H.OrderedFree m

/-- `m < orderedRelativeExtremalNumber F H` iff some ordered `H`-free spanning subgraph of `F`
has strictly more than `m` edges. -/
theorem lt_orderedRelativeExtremalNumber_iff (F : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    m < orderedRelativeExtremalNumber F H ↔
      ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
        G ≤ F ∧ H.OrderedFree G ∧ m < #G.edgeFinset := by
  rw [← not_le, orderedRelativeExtremalNumber_le_iff]; push Not; rfl

/-- Every ordered `H`-free spanning subgraph of `F` has at most
`orderedRelativeExtremalNumber F H` edges. -/
theorem card_edgeFinset_le_orderedRelativeExtremalNumber {F G : SimpleGraph V}
    [Fintype G.edgeSet] {H : SimpleGraph W} (hle : G ≤ F) (hfree : H.OrderedFree G) :
    #G.edgeFinset ≤ orderedRelativeExtremalNumber F H :=
  le_csSup (bddAbove_relEdgeCardSet (· ≤ F) H.OrderedFree) ⟨G, inferInstance, hle, hfree, rfl⟩

/-- Trivial upper bound: `orderedRelativeExtremalNumber F H ≤ #F.edgeFinset`. -/
theorem orderedRelativeExtremalNumber_le_card_edgeFinset (F : SimpleGraph V)
    [Fintype F.edgeSet] (H : SimpleGraph W) :
    orderedRelativeExtremalNumber F H ≤ #F.edgeFinset :=
  (orderedRelativeExtremalNumber_le_iff F H _).mpr fun _ _ hle _ ↦
    Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hle)

/-- Spanning-host monotonicity of `SimpleGraph.orderedRelativeExtremalNumber`. -/
theorem orderedRelativeExtremalNumber_mono_left {F₁ F₂ : SimpleGraph V} (hle : F₁ ≤ F₂)
    {H : SimpleGraph W} :
    orderedRelativeExtremalNumber F₁ H ≤ orderedRelativeExtremalNumber F₂ H :=
  (orderedRelativeExtremalNumber_le_iff F₁ H _).mpr fun _ _ hGF hfree ↦
    card_edgeFinset_le_orderedRelativeExtremalNumber (hGF.trans hle) hfree

/-- Pattern monotonicity of `SimpleGraph.orderedRelativeExtremalNumber`. -/
theorem orderedRelativeExtremalNumber_mono_right {W' : Type*} [Preorder W']
    {F : SimpleGraph V} {H' : SimpleGraph W'} {H : SimpleGraph W} (h : H' ⊑ₒ H) :
    orderedRelativeExtremalNumber F H' ≤ orderedRelativeExtremalNumber F H :=
  (orderedRelativeExtremalNumber_le_iff F H' _).mpr fun _ _ hGF hfree ↦
    card_edgeFinset_le_orderedRelativeExtremalNumber hGF (h.orderedFree hfree)

end RelativeFinite

/-- Small-host evaluation: if `F` has strictly fewer vertices than `H`, then
`orderedRelativeExtremalNumber F H = #F.edgeFinset`. -/
theorem orderedRelativeExtremalNumber_eq_card_edgeFinset_of_lt {V W : Type*}
    [Fintype V] [Preorder V] [Fintype W] [Preorder W]
    (F : SimpleGraph V) [Fintype F.edgeSet] (H : SimpleGraph W)
    (hlt : Fintype.card V < Fintype.card W) :
    orderedRelativeExtremalNumber F H = #F.edgeFinset :=
  le_antisymm (orderedRelativeExtremalNumber_le_card_edgeFinset F H)
    (card_edgeFinset_le_orderedRelativeExtremalNumber le_rfl fun ⟨f⟩ ↦
      (not_lt_of_ge (Fintype.card_le_of_injective f f.injective)) hlt)

/-- Embedding-host monotonicity of `SimpleGraph.orderedRelativeExtremalNumber` for isolate-free
pattern graphs. -/
theorem orderedRelativeExtremalNumber_mono_of_isOrderedContained
    {V₁ V₂ W : Type*} [Finite V₁] [LinearOrder V₁] [Finite V₂] [Preorder V₂] [Preorder W]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {H : SimpleGraph W}
    (hF : F₁ ⊑ₒ F₂) (hH : ∀ w : W, ∃ w' : W, H.Adj w w') :
    orderedRelativeExtremalNumber F₁ H ≤ orderedRelativeExtremalNumber F₂ H := by
  obtain ⟨φ⟩ := hF; rw [orderedRelativeExtremalNumber_le_iff]
  intro G₁ _ hGF₁ hfree; classical
  have : Fintype V₁ := Fintype.ofFinite V₁; have : Fintype V₂ := Fintype.ofFinite V₂
  let ι : V₁ ↪ V₂ := ⟨φ, φ.injective⟩
  let G₂ : SimpleGraph V₂ := G₁.map ι
  have hGF₂ : G₂ ≤ F₂ := by
    intro x y ⟨_, a, b, hab, ha, hb⟩; subst ha hb; exact φ.map_adj (hGF₁ hab)
  have hfree₂ : H.OrderedFree G₂ := by
    rintro ⟨ψ⟩
    have hex : ∀ w : W, ∃ a : V₁, φ a = ψ w := fun w ↦ by
      obtain ⟨w', hww'⟩ := hH w; obtain ⟨_, a, _, _, ha, _⟩ := ψ.map_adj hww'; exact ⟨a, ha⟩
    let g : W → V₁ := fun w ↦ Classical.choose (hex w)
    have hφg : ∀ w : W, φ (g w) = ψ w := fun w ↦ Classical.choose_spec (hex w)
    refine hfree ⟨OrderedCopy.mk' g
      (fun u v huv ↦ φ.strictMono.lt_iff_lt.mp (by rw [hφg u, hφg v]; exact ψ.strictMono huv))
      (fun {u v} huv ↦ ?_) (fun u v hEq ↦ ψ.injective (by rw [← hφg u, ← hφg v, hEq]))⟩
    obtain ⟨_, _, _, hab, ha, hb⟩ := ψ.map_adj huv
    rw [← hφg u] at ha; rw [← hφg v] at hb; rwa [← φ.injective ha, ← φ.injective hb]
  have hEq : G₂.edgeFinset = G₁.edgeFinset.map ι.sym2Map := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [G₂, mem_edgeFinset, mem_edgeSet, map_adj, Finset.mem_map,
        Function.Embedding.sym2Map_apply]
      refine ⟨fun ⟨a, b, hab, hx, hy⟩ ↦ ⟨s(a, b), hab, Sym2.eq_iff.mpr (Or.inl ⟨hx, hy⟩)⟩,
        fun ⟨e', he', hm⟩ ↦ ?_⟩
      induction e' using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨a, b, he', rfl, rfl⟩, ⟨b, a, he'.symm, rfl, rfl⟩]
  exact (by rw [hEq, Finset.card_map] : #G₁.edgeFinset = #G₂.edgeFinset).le.trans
    (card_edgeFinset_le_orderedRelativeExtremalNumber hGF₂ hfree₂)

/-- Order-reversal invariance of `SimpleGraph.orderedRelativeExtremalNumber` on `Fin`. -/
theorem orderedRelativeExtremalNumber_reverseOrderedGraph {n m : ℕ}
    (F : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    orderedRelativeExtremalNumber (reverseOrderedGraph F) (reverseOrderedGraph H) =
      orderedRelativeExtremalNumber F H := by
  have hle : ∀ (F' : SimpleGraph (Fin n)) (H' : SimpleGraph (Fin m)),
      orderedRelativeExtremalNumber (reverseOrderedGraph F') (reverseOrderedGraph H') ≤
        orderedRelativeExtremalNumber F' H' := fun F' H' ↦ by
    rw [orderedRelativeExtremalNumber_le_iff]; intro G _ hGF hfree; classical
    rw [← card_edgeFinset_reverseOrderedGraph G]
    exact card_edgeFinset_le_orderedRelativeExtremalNumber
      (by rwa [← reverseOrderedGraph_le_iff, reverseOrderedGraph_reverseOrderedGraph])
      (by rwa [← orderedFree_reverseOrderedGraph_iff, reverseOrderedGraph_reverseOrderedGraph])
  have h2 := hle (reverseOrderedGraph F) (reverseOrderedGraph H)
  rw [reverseOrderedGraph_reverseOrderedGraph, reverseOrderedGraph_reverseOrderedGraph] at h2
  exact le_antisymm (hle F H) h2

/-- Sharpness witness for the isolate-free hypothesis in
`orderedRelativeExtremalNumber_mono_of_isOrderedContained`: with `H` on `Fin 3` having sole edge
`{0, 1}` and isolated vertex `2`, `K₂ ⊑ₒ H` yet `ex_<(H, H) = 0 < 1 = ex_<(K₂, H)`. -/
theorem orderedRelativeExtremalNumber_isolate_sharpness_witness :
    ∃ (F₁ : SimpleGraph (Fin 2)) (F₂ H : SimpleGraph (Fin 3)),
      F₁ ⊑ₒ F₂ ∧ orderedRelativeExtremalNumber F₂ H < orderedRelativeExtremalNumber F₁ H := by
  classical
  let H : SimpleGraph (Fin 3) :=
    SimpleGraph.mk (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
      ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
      ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩
  refine ⟨⊤, H, H, ⟨OrderedCopy.ofStrictMono (Fin.castLE (by decide : 2 ≤ 3))
    (Fin.strictMono_castLE (by decide : 2 ≤ 3)) fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v
      exacts [(huv rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (huv rfl).elim]⟩, ?_⟩
  have h1 : orderedRelativeExtremalNumber (⊤ : SimpleGraph (Fin 2)) H = 1 := by
    rw [orderedRelativeExtremalNumber_eq_card_edgeFinset_of_lt _ _ (by decide),
      card_edgeFinset_top_eq_card_choose_two]; decide
  have h2 : orderedRelativeExtremalNumber H H = 0 := by
    rw [← Nat.le_zero, orderedRelativeExtremalNumber_le_iff]; intro G _ hGH hfree
    have hGbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; intro huv
      have h01 : G.Adj 0 1 := by
        rcases hGH huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv, huv.symm]
      exact hfree ⟨OrderedCopy.ofStrictMono id strictMono_id fun {a b} hab ↦ by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h01, h01.symm]⟩
    subst hGbot; simp
  omega

end OrderedRelativeExtremalNumber

/-! ### 2. Bipartite horizontal/vertical subadditivity and `m`-block subadditivity -/

section OrderedBipartiteSubadditivity

variable {W : Type*} [Preorder W]

private lemma orderedBipartiteTuranNumber_le_add_of_pullbacks
    {A B a₁ b₁ a₂ b₂ : ℕ} {H : SimpleGraph W}
    (f₁ : Fin (a₁ + b₁) → Fin (A + B)) (hf₁ : StrictMono f₁)
    (f₂ : Fin (a₂ + b₂) → Fin (A + B)) (hf₂ : StrictMono f₂)
    (hbip₁ : ∀ x : Fin (a₁ + b₁), (f₁ x).val < A ↔ x.val < a₁)
    (hbip₂ : ∀ x : Fin (a₂ + b₂), (f₂ x).val < A ↔ x.val < a₂)
    (hsplit : ∀ x y : Fin (A + B), x.val < A → A ≤ y.val →
      (∃ u v, f₁ u = x ∧ f₁ v = y) ∨ (∃ u v, f₂ u = x ∧ f₂ v = y)) :
    orderedBipartiteTuranNumber A B H ≤
      orderedBipartiteTuranNumber a₁ b₁ H + orderedBipartiteTuranNumber a₂ b₂ H := by
  rw [orderedBipartiteTuranNumber_le_iff]; intro G _ hG hfree; classical
  have hsub : ∀ {a b} (f : Fin (a + b) → Fin (A + B)),
      (∀ x, (f x).val < A ↔ x.val < a) → G.comap f ≤ orderedBipartiteCompleteGraph a b := by
    intro a b f hf u v huv
    rcases (orderedBipartiteCompleteGraph_adj A B).mp (hG huv) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hf u).mp h1, not_lt.mp fun hlt ↦ (not_lt_of_ge h2) ((hf v).mpr hlt)⟩
    · exact Or.inr ⟨(hf v).mp h1, not_lt.mp fun hlt ↦ (not_lt_of_ge h2) ((hf u).mpr hlt)⟩
  let e₁ : Fin (a₁ + b₁) ↪ Fin (A + B) := ⟨f₁, hf₁.injective⟩
  let e₂ : Fin (a₂ + b₂) ↪ Fin (A + B) := ⟨f₂, hf₂.injective⟩
  let G₁ : SimpleGraph (Fin (a₁ + b₁)) := G.comap e₁
  let G₂ : SimpleGraph (Fin (a₂ + b₂)) := G.comap e₂
  have hmem : ∀ {k} (e : Fin k ↪ Fin (A + B)) {p q u v}, G.Adj p q → e u = p → e v = q →
      s(p, q) ∈ (G.comap e).edgeFinset.map e.sym2Map := by
    intro _ e _ _ u v hpq hu hv
    exact Finset.mem_map.mpr ⟨s(u, v),
      by simpa only [mem_edgeFinset, mem_edgeSet, comap_adj, hu, hv] using hpq,
      by simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, hu, hv]⟩
  have hcov : G.edgeFinset ⊆ G₁.edgeFinset.map e₁.sym2Map ∪ G₂.edgeFinset.map e₂.sym2Map := by
    intro e he; induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      have hpair : ∀ p q : Fin (A + B), G.Adj p q → p.val < A → A ≤ q.val →
          s(p, q) ∈ G₁.edgeFinset.map e₁.sym2Map ∪ G₂.edgeFinset.map e₂.sym2Map := fun p q hpq hp
            hq ↦ Finset.mem_union.mpr <| (hsplit p q hp hq).imp
              (fun ⟨_, _, hu, hv⟩ ↦ hmem e₁ hpq hu hv) (fun ⟨_, _, hu, hv⟩ ↦ hmem e₂ hpq hu hv)
      rcases (orderedBipartiteCompleteGraph_adj A B).mp (hG he) with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact hpair x y he hx hy
      · simpa only [Sym2.eq_swap] using hpair y x he.symm hy hx
  refine ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans ?_
  rw [Finset.card_map, Finset.card_map]
  exact Nat.add_le_add
    (card_edgeFinset_le_orderedBipartiteTuranNumber (hsub f₁ hbip₁) fun h ↦
      hfree (h.trans ⟨OrderedCopy.ofStrictMono f₁ hf₁ fun hadj ↦ hadj⟩))
    (card_edgeFinset_le_orderedBipartiteTuranNumber (hsub f₂ hbip₂) fun h ↦
      hfree (h.trans ⟨OrderedCopy.ofStrictMono f₂ hf₂ fun hadj ↦ hadj⟩))

/-- Horizontal subadditivity of ordered bipartite Turán numbers:
`ex_<(a₁ + a₂, b; H) ≤ ex_<(a₁, b; H) + ex_<(a₂, b; H)`. -/
theorem orderedBipartiteTuranNumber_add_left_le (a₁ a₂ b : ℕ) (H : SimpleGraph W) :
    orderedBipartiteTuranNumber (a₁ + a₂) b H ≤
      orderedBipartiteTuranNumber a₁ b H + orderedBipartiteTuranNumber a₂ b H := by
  let f₁ : Fin (a₁ + b) → Fin (a₁ + a₂ + b) :=
    fun x ↦ if hx : x.val < a₁ then ⟨x.val, by omega⟩ else ⟨x.val + a₂, by omega⟩
  let f₂ : Fin (a₂ + b) → Fin (a₁ + a₂ + b) := fun x ↦ ⟨a₁ + x.val, by omega⟩
  refine orderedBipartiteTuranNumber_le_add_of_pullbacks f₁ ?_ f₂ ?_ ?_ ?_ ?_
  · intro x y hxy; change (f₁ x).val <
      (f₁ y).val; dsimp only [f₁]; split_ifs <;> dsimp only <;> omega
  · intro x y hxy; change a₁ + x.val < a₁ + y.val; omega
  · intro x; dsimp only [f₁]; split_ifs <;> dsimp only <;> omega
  · intro x; dsimp only [f₂]; omega
  · intro x y hx hy
    by_cases hx₁ : x.val < a₁
    · exact Or.inl ⟨⟨x.val, by omega⟩, ⟨y.val - a₂, by omega⟩, Fin.ext (by simp [f₁, hx₁]),
        Fin.ext (by simp [f₁, show ¬ (y.val - a₂ < a₁) by omega]; omega)⟩
    · exact Or.inr ⟨⟨x.val - a₁, by omega⟩, ⟨y.val - a₁, by omega⟩,
        Fin.ext (by dsimp [f₂]; omega), Fin.ext (by dsimp [f₂]; omega)⟩

/-- Vertical subadditivity of ordered bipartite Turán numbers:
`ex_<(a, b₁ + b₂; H) ≤ ex_<(a, b₁; H) + ex_<(a, b₂; H)`. -/
theorem orderedBipartiteTuranNumber_add_right_le (a b₁ b₂ : ℕ) (H : SimpleGraph W) :
    orderedBipartiteTuranNumber a (b₁ + b₂) H ≤
      orderedBipartiteTuranNumber a b₁ H + orderedBipartiteTuranNumber a b₂ H := by
  let f₁ : Fin (a + b₁) → Fin (a + (b₁ + b₂)) := fun x ↦ ⟨x.val, by omega⟩
  let f₂ : Fin (a + b₂) → Fin (a + (b₁ + b₂)) :=
    fun x ↦ if hx : x.val < a then ⟨x.val, by omega⟩ else ⟨x.val + b₁, by omega⟩
  refine orderedBipartiteTuranNumber_le_add_of_pullbacks f₁ (fun _ _ h ↦ h) f₂ ?_ ?_ ?_ ?_
  · intro x y hxy; change (f₂ x).val <
      (f₂ y).val; dsimp only [f₂]; split_ifs <;> dsimp only <;> omega
  · intro x; exact Iff.rfl
  · intro x; dsimp only [f₂]; split_ifs <;> dsimp only <;> omega
  · intro x y hx hy
    by_cases hy₁ : y.val < a + b₁
    · exact Or.inl ⟨⟨x.val, by omega⟩, ⟨y.val, hy₁⟩, Fin.ext rfl, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨x.val, by omega⟩, ⟨y.val - b₁, by omega⟩, Fin.ext (by simp [f₂, hx]),
        Fin.ext (by simp [f₂, show ¬ (y.val - b₁ < a) by omega]; omega)⟩

/-- Multi-block left subadditivity of ordered bipartite Turán numbers. -/
theorem orderedBipartiteTuranNumber_sum_left_le {m : ℕ} (n : Fin m → ℕ) (b : ℕ)
    (H : SimpleGraph W) :
    orderedBipartiteTuranNumber (∑ i, n i) b H ≤
      ∑ i, orderedBipartiteTuranNumber (n i) b H := by
  induction m with
  | zero => exact (orderedBipartiteTuranNumber_le_mul 0 b H).trans (by simp)
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact (orderedBipartiteTuranNumber_add_left_le _ _ b H).trans
      (Nat.add_le_add_right (ih (fun i ↦ n i.castSucc)) _)

/-- General `m`-block interval vertex-partition subadditivity for ordered Turán numbers. -/
theorem orderedTuranNumber_sum_le {m : ℕ} (n : Fin m → ℕ) (H : SimpleGraph W) :
    orderedTuranNumber (∑ i, n i) H ≤
      (∑ i, orderedTuranNumber (n i) H) +
        ∑ i : Fin m, ∑ j : Fin m with i < j, orderedBipartiteTuranNumber (n i) (n j) H := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact (orderedTuranNumber_le_choose_two 0 H).trans (by decide)
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := orderedTuranNumber_add_le (∑ i : Fin m, n i.castSucc) (n (Fin.last m)) H
    have hih := ih (fun i ↦ n i.castSucc)
    have hbip := orderedBipartiteTuranNumber_sum_left_le (fun i : Fin m ↦ n i.castSucc)
      (n (Fin.last m)) H
    have hlast : (∑ j : Fin (m + 1) with Fin.last m < j,
        orderedBipartiteTuranNumber (n (Fin.last m)) (n j) H) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        absurd (Finset.mem_filter.mp hj).2 (not_lt.mpr (Fin.le_last j))
    have hdouble :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1) with i < j,
            orderedBipartiteTuranNumber (n i) (n j) H) =
          (∑ i : Fin m, ∑ j : Fin m with i < j,
            orderedBipartiteTuranNumber (n i.castSucc) (n j.castSucc) H) +
          ∑ i : Fin m, orderedBipartiteTuranNumber (n i.castSucc) (n (Fin.last m)) H := by
      rw [Fin.sum_univ_castSucc, hlast, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte]
    rw [Fin.sum_univ_castSucc, hdouble]; omega

end OrderedBipartiteSubadditivity

/-! ### 3. Longest monotone paths and exact ordered Turán number of `pathGraph k` -/

section MonotonePathTuran

private lemma strictMono_fin_of_lt_succ {m : ℕ} {f : Fin m → ℕ}
    (hstep : ∀ (i : Fin m) (hi : i.val + 1 < m), f i < f ⟨i.val + 1, hi⟩) : StrictMono f := by
  intro i j hij
  suffices h : ∀ d : ℕ, ∀ y : Fin m, y.val = i.val + d + 1 → f i < f y from
    h (j.val - i.val - 1) j (by omega)
  intro d; induction d with
  | zero => intro y hy; rw [show y =
      ⟨i.val + 1, by omega⟩ from Fin.ext hy]; exact hstep i (by omega)
  | succ d ih =>
    intro y hy; let y' : Fin m :=
        ⟨i.val + d + 1, by omega⟩; have hy' : y'.val = i.val + d + 1 := rfl
    have hEq : y = ⟨y'.val + 1, by omega⟩ := Fin.ext (by omega)
    exact (ih y' hy').trans (hEq ▸ hstep y' (by omega))

private lemma not_strictMono_lt_pred {k : ℕ} {f : Fin k → ℕ} (hk : 1 ≤ k)
    (hf : StrictMono f) (hlt : ∀ i, f i < k - 1) : False := by
  have hcard := Fintype.card_le_of_injective
    (fun i : Fin k ↦ (⟨f i, hlt i⟩ : Fin (k - 1)))
    (fun _ _ hEq ↦ hf.injective (congrArg Fin.val hEq))
  simp only [Fintype.card_fin] at hcard; omega

/-- The maximum number of vertices in a monotone increasing path in `G` ending at `v : Fin n`. -/
def longestMonotonePathLen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : ℕ :=
  1 + ((Finset.univ.filter (fun u : Fin n ↦ u < v ∧ G.Adj u v)).attach.sup
    fun u ↦ longestMonotonePathLen G u.val)
termination_by v.val
decreasing_by exact (Finset.mem_filter.mp u.property).2.1

/-- Unfolding identity for `SimpleGraph.longestMonotonePathLen` without `.attach`. -/
theorem longestMonotonePathLen_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    longestMonotonePathLen G v =
      1 + (Finset.univ.filter (fun u : Fin n ↦ u < v ∧ G.Adj u v)).sup
        (longestMonotonePathLen G) := by
  rw [longestMonotonePathLen, Finset.sup_attach]

/-- Every vertex is the endpoint of a monotone path of length at least `1`. -/
theorem one_le_longestMonotonePathLen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : 1 ≤ longestMonotonePathLen G v := by
  rw [longestMonotonePathLen_eq]; exact Nat.le_add_right 1 _

/-- Along any left-to-right edge `u < v` in `G`, `longestMonotonePathLen` strictly increases. -/
theorem longestMonotonePathLen_lt_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (huv : u < v) (hadj : G.Adj u v) :
    longestMonotonePathLen G u < longestMonotonePathLen G v := by
  rw [longestMonotonePathLen_eq G v]
  have hle : longestMonotonePathLen G u ≤
      (Finset.univ.filter (fun x : Fin n ↦ x < v ∧ G.Adj x v)).sup (longestMonotonePathLen G) :=
    Finset.le_sup (f := longestMonotonePathLen G)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, hadj⟩)
  omega

/-- Every vertex `v : Fin n` is the last vertex of an ordered copy of
`pathGraph (longestMonotonePathLen G v)` in `G`. -/
theorem exists_orderedCopy_pathGraph_longestMonotonePathLen {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ∃ f : OrderedCopy (pathGraph (longestMonotonePathLen G v)) G,
      f ⟨longestMonotonePathLen G v - 1,
        Nat.sub_lt (one_le_longestMonotonePathLen G v) zero_lt_one⟩ = v := by
  suffices h : ∀ m : ℕ, ∀ v : Fin n, v.val = m →
      ∃ f : OrderedCopy (pathGraph (longestMonotonePathLen G v)) G,
        f ⟨longestMonotonePathLen G v - 1,
          Nat.sub_lt (one_le_longestMonotonePathLen G v) zero_lt_one⟩ = v from h v.val v rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hvm
    set S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ u < v ∧ G.Adj u v) with hSdef
    have hEqS : longestMonotonePathLen G v = 1 + S.sup (longestMonotonePathLen G) := by
      rw [longestMonotonePathLen_eq G v, hSdef]
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, hsup⟩ := Finset.exists_mem_eq_sup S hS (longestMonotonePathLen G)
      have hu_lt : u < v := (Finset.mem_filter.mp huS).2.1
      have hu_adj : G.Adj u v := (Finset.mem_filter.mp huS).2.2
      have hlen : longestMonotonePathLen G v = longestMonotonePathLen G u + 1 := by
        rw [hEqS, ← hsup]; omega
      obtain ⟨f₀, hf₀⟩ := ih u.val (by omega) u rfl
      have h1u := one_le_longestMonotonePathLen G u
      let g : Fin (longestMonotonePathLen G v) → Fin n :=
        fun i ↦ if hi : i.val < longestMonotonePathLen G u then f₀ ⟨i.val, hi⟩ else v
      have hg_mono : StrictMono g := by
        intro i j hij; dsimp only [g]
        by_cases hj : j.val < longestMonotonePathLen G u
        · have hi : i.val < longestMonotonePathLen G u := lt_trans hij hj
          simp only [hi, hj, ↓reduceDIte]; exact f₀.strictMono hij
        · have hi : i.val < longestMonotonePathLen G u := by omega
          simp only [hi, hj, ↓reduceDIte]
          exact (f₀.monotone (show (⟨i.val, hi⟩ : Fin _) ≤
              ⟨longestMonotonePathLen G u - 1, by omega⟩
            from by change i.val ≤
                longestMonotonePathLen G u - 1; omega)).trans_lt (hf₀.symm ▸ hu_lt)
      have hg_adj : ∀ {i j : Fin (longestMonotonePathLen G v)},
          (pathGraph (longestMonotonePathLen G v)).Adj i j → G.Adj (g i) (g j) := by
        have hstep : ∀ {i j : Fin (longestMonotonePathLen G v)}, i.val + 1 = j.val →
            G.Adj (g i) (g j) := fun {i j} hij ↦ by
          dsimp only [g]; have hi : i.val < longestMonotonePathLen G u := by omega
          by_cases hj : j.val < longestMonotonePathLen G u
          · simp only [hi, hj, ↓reduceDIte]; exact f₀.map_adj (pathGraph_adj.mpr (Or.inl hij))
          · simp only [hi, hj, ↓reduceDIte]
            rw [show (⟨i.val, hi⟩ : Fin _) = ⟨longestMonotonePathLen G u - 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hf₀]; exact hu_adj
        intro i j hij; rcases pathGraph_adj.mp hij with h1 | h2
        exacts [hstep h1, (hstep h2).symm]
      refine ⟨OrderedCopy.ofStrictMono g hg_mono hg_adj, ?_⟩
      simp only [OrderedCopy.ofStrictMono_apply, g,
        show ¬ (longestMonotonePathLen G v - 1 < longestMonotonePathLen G u) by omega, ↓reduceDIte]
    · have hlen : longestMonotonePathLen G v = 1 := by
        rw [hEqS, Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sup_empty]; rfl
      refine ⟨OrderedCopy.ofStrictMono (fun _ ↦ v) (fun i j hij ↦ by omega)
        (fun {i j} hij ↦ by rw [pathGraph_adj] at hij; omega), rfl⟩

/-- Every vertex `v` witnesses `pathGraph (longestMonotonePathLen G v) ⊑ₒ G`. -/
theorem pathGraph_longestMonotonePathLen_isOrderedContained {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    pathGraph (longestMonotonePathLen G v) ⊑ₒ G :=
  let ⟨f, _⟩ := exists_orderedCopy_pathGraph_longestMonotonePathLen G v; ⟨f⟩

/-- If `G` is ordered `pathGraph k`-free, then `longestMonotonePathLen G v < k` for every `v`. -/
theorem longestMonotonePathLen_lt_of_orderedFree {n k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hfree : (pathGraph k).OrderedFree G) (v : Fin n) :
    longestMonotonePathLen G v < k := by
  by_contra hle; push Not at hle
  exact hfree ((pathGraph_isOrderedContained_of_le hle).trans
    (pathGraph_longestMonotonePathLen_isOrderedContained G v))

/-- Every ordered `pathGraph k`-free graph on `Fin n` is `(k - 1)`-colorable. -/
theorem colorable_of_orderedFree_pathGraph {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : (pathGraph k).OrderedFree G) : G.Colorable (k - 1) := by
  classical
  refine ⟨Coloring.mk (fun v ↦ ⟨longestMonotonePathLen G v - 1, ?_⟩) ?_⟩
  · have := one_le_longestMonotonePathLen G v
    have := longestMonotonePathLen_lt_of_orderedFree hfree v; omega
  · intro u v huv hEq
    have hval : longestMonotonePathLen G u - 1 = longestMonotonePathLen G v - 1 :=
      congrArg Fin.val hEq
    have := one_le_longestMonotonePathLen G u; have := one_le_longestMonotonePathLen G v
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have := longestMonotonePathLen_lt_of_adj hlt huv; omega
    · exact huv.ne rfl
    · have := longestMonotonePathLen_lt_of_adj hgt huv.symm; omega

/-- The exact number of edges in the balanced complete `r`-partite graph on `n` vertices. -/
def turanEdgeCount (r n : ℕ) : ℕ :=
  n.choose 2 - ((n % r) * ((n / r + 1).choose 2) + (r - n % r) * ((n / r).choose 2))

/-- Definitional expansion of `SimpleGraph.turanEdgeCount`. -/
theorem turanEdgeCount_def (r n : ℕ) :
    turanEdgeCount r n =
      n.choose 2 - ((n % r) * ((n / r + 1).choose 2) + (r - n % r) * ((n / r).choose 2)) := rfl

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd]

private lemma cast_mul_pred_int (k : ℕ) :
    (k : ℤ) * ((k - 1 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  cases k with | zero => simp | succ k => push_cast; ring

private lemma turan_split {r n : ℕ} (hr : 0 < r) :
    (n % r) * (n / r + 1) + (r - n % r) * (n / r) = n := by
  have hdiv : r * (n / r) + n % r = n := Nat.div_add_mod n r
  zify [(Nat.mod_lt n hr).le]
  have hdivZ : (r : ℤ) * (n / r : ℤ) + (n % r : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
  linarith

private lemma turan_blk_lt {r n x : ℕ} (hx : x < (n % r) * (n / r + 1)) :
    x / (n / r + 1) < n % r :=
  Nat.div_lt_of_lt_mul (mul_comm (n % r) (n / r + 1) ▸ hx)

private lemma turan_rem_lt {r n : ℕ} (hr : 0 < r) {v : Fin n}
    (hv : ¬ v.val < (n % r) * (n / r + 1)) :
    (v.val - (n % r) * (n / r + 1)) / (n / r) < r - n % r := by
  have hsplit := turan_split (n := n) hr
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm (n / r)]; omega)

private lemma turan_div_pos {r n : ℕ} (hr : 0 < r) {v : Fin n}
    (hv : ¬ v.val < (n % r) * (n / r + 1)) : 0 < n / r := by
  have hsplit := turan_split (n := n) hr
  rcases Nat.eq_zero_or_pos (n / r) with hqz | hpos
  · rw [hqz] at hsplit hv; simp only [zero_add, mul_one, mul_zero, add_zero] at hsplit hv
    exact absurd v.isLt (by omega)
  · exact hpos

private lemma mul_add_lt_of_div {r n j c : ℕ} (hj : j < n / r) (hc : c < r) : r * j + c < n := by
  have hdiv : r * (n / r) + n % r = n := Nat.div_add_mod n r
  calc r * j + c < r * j + r := by omega
    _ = r * (j + 1) := by ring
    _ ≤ r * (n / r) := Nat.mul_le_mul_left r hj
    _ ≤ n := by omega

/-- `SimpleGraph.turanEdgeCount r n` coincides with Mathlib's `SimpleGraph.turanNumber n r`. -/
theorem turanEdgeCount_eq_turanNumber (r n : ℕ) :
    turanEdgeCount r n = turanNumber n r := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [turanEdgeCount_def, turanNumber_eq]
  · set q := n / r; set m := n % r
    have hm : m < r := Nat.mod_lt n hr
    have hdiv : r * q + m = n := Nat.div_add_mod n r
    have hsq : n ^ 2 - m ^ 2 = r * (q * (r * q + 2 * m)) := by
      have : n ^ 2 = r * (q * (r * q + 2 * m)) + m ^ 2 := by rw [← hdiv]; ring
      omega
    have hdvd : 2 * r ∣ (n ^ 2 - m ^ 2) * (r - 1) := by
      rw [hsq, mul_assoc]
      rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, hk⟩
      · exact ⟨q * (k * q + m) * (k + k - 1), by ring⟩
      · exact ⟨q * (r * q + 2 * m) * k, by rw [show r - 1 = 2 * k by omega]; ring⟩
    have h2rhs : 2 * turanNumber n r = q * (r * q + 2 * m) * (r - 1) + m * (m - 1) := by
      rw [turanNumber_eq, mul_add, two_mul_choose_two]
      congr 1; apply Nat.eq_of_mul_eq_mul_left hr
      rw [show r * (2 * ((n ^ 2 - m ^ 2) * (r - 1) / (2 * r))) =
          (2 * r) * ((n ^ 2 - m ^ 2) * (r - 1) / (2 * r)) by ring,
        Nat.mul_div_cancel' hdvd, hsq]; ring
    have hsum : m * (q + 1).choose 2 + (r - m) * q.choose 2 + turanNumber n r = n.choose 2 := by
      apply Nat.eq_of_mul_eq_mul_left zero_lt_two
      rw [mul_add, mul_add, mul_left_comm 2 m, two_mul_choose_two, Nat.add_sub_cancel,
        mul_left_comm 2 (r - m), two_mul_choose_two, h2rhs, two_mul_choose_two]
      zify [hm.le, show 1 ≤ r by omega]
      rw [cast_mul_pred_int n, cast_mul_pred_int q, cast_mul_pred_int m]
      have hdivZ : (r : ℤ) * (q : ℤ) + (m : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
      rw [← hdivZ]; ring
    rw [turanEdgeCount_def]
    change n.choose 2 - (m * (q + 1).choose 2 + (r - m) * q.choose 2) = turanNumber n r
    omega

/-- Real upper bound on `SimpleGraph.turanEdgeCount`:
`turanEdgeCount r n ≤ (1 - 1 / r) * n ^ 2 / 2` for `1 ≤ r`. -/
theorem turanEdgeCount_le_real {r n : ℕ} (hr : 1 ≤ r) :
    (turanEdgeCount r n : ℝ) ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 := by
  rw [turanEdgeCount_eq_turanNumber]
  have hreal : (2 : ℝ) * (r : ℝ) * (turanNumber n r : ℝ) ≤ ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
    have hcast : ((2 * r * turanNumber n r : ℕ) : ℝ) ≤ (((r - 1) * n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast mul_turanNumber_le (n := n) (r := r)
    simpa [Nat.cast_sub hr] using hcast
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [show (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 = (((r : ℝ) - 1) * (n : ℝ) ^ 2) / (2 * (r : ℝ)) by
    rw [one_sub_div hrpos.ne']; ring]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- The consecutive-interval block index (in `{0, ..., r - 1}` for `1 ≤ r`, or `v.1` for `r = 0`)
of vertex `v : Fin n` in the balanced `r`-partition of `Fin n`. -/
def turanBlock (r n : ℕ) (v : Fin n) : ℕ :=
  if r = 0 then v.val
  else if v.val < (n % r) * (n / r + 1) then v.val / (n / r + 1)
  else n % r + (v.val - (n % r) * (n / r + 1)) / (n / r)

/-- Definitional expansion of `SimpleGraph.turanBlock`. -/
theorem turanBlock_def (r n : ℕ) (v : Fin n) :
    turanBlock r n v =
      if r = 0 then v.val
      else if v.val < (n % r) * (n / r + 1) then v.val / (n / r + 1)
      else n % r + (v.val - (n % r) * (n / r + 1)) / (n / r) := rfl

/-- `SimpleGraph.turanBlock r n` is monotone on `Fin n`. -/
theorem turanBlock_mono (r n : ℕ) : Monotone (turanBlock r n) := by
  intro u v huv; dsimp only [turanBlock]
  split_ifs with hr hu hv hv
  · exact huv
  · exact Nat.div_le_div_right huv
  · exact (turan_blk_lt hu).le.trans (Nat.le_add_right _ _)
  · omega
  · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right huv _)) _

/-- For `1 ≤ r`, `SimpleGraph.turanBlock r n v < r` for every `v : Fin n`. -/
theorem turanBlock_lt {r n : ℕ} (hr : 1 ≤ r) (v : Fin n) : turanBlock r n v < r := by
  have hrpos : 0 < r := by omega
  have hm := Nat.mod_lt n hrpos
  dsimp only [turanBlock]; simp only [hrpos.ne', ↓reduceIte]
  split_ifs with hv
  · exact (turan_blk_lt hv).trans hm
  · have := turan_rem_lt hrpos hv; omega

/-- The consecutive-interval balanced `r`-partite ordered Turán graph on `Fin n`: two vertices
are adjacent iff they belong to distinct consecutive blocks. -/
def orderedTuranGraph (r n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := turanBlock r n u ≠ turanBlock r n v
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

/-- Adjacency in `orderedTuranGraph r n` is decidable. -/
instance instDecidableRelOrderedTuranGraphAdj (r n : ℕ) :
    DecidableRel (orderedTuranGraph r n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (turanBlock r n u ≠ turanBlock r n v))

/-- Definitional expansion of `SimpleGraph.orderedTuranGraph`. -/
theorem orderedTuranGraph_def (r n : ℕ) :
    orderedTuranGraph r n =
      SimpleGraph.mk (fun u v : Fin n ↦ turanBlock r n u ≠ turanBlock r n v)
        ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ h rfl⟩ := rfl

@[simp, grind =]
theorem orderedTuranGraph_adj (r n : ℕ) {u v : Fin n} :
    (orderedTuranGraph r n).Adj u v ↔ turanBlock r n u ≠ turanBlock r n v := Iff.rfl

private def orderedTuranToFun {r n : ℕ} (hr : 0 < r) (v : Fin n) : Fin n :=
  if hv : v.val < (n % r) * (n / r + 1) then
    ⟨r * (v.val % (n / r + 1)) + v.val / (n / r + 1), by
      have hrem : v.val % (n / r + 1) ≤ n / r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
      have hblk := turan_blk_lt hv; have hdiv : r * (n / r) + n % r = n := Nat.div_add_mod n r
      rcases eq_or_lt_of_le hrem with hEq | hlt
      · rw [hEq]; omega
      · exact mul_add_lt_of_div hlt (hblk.trans (Nat.mod_lt n hr))⟩
  else
    ⟨r * ((v.val - (n % r) * (n / r + 1)) % (n / r)) +
        (n % r + (v.val - (n % r) * (n / r + 1)) / (n / r)), by
      have hblk := turan_rem_lt hr hv; have hm := Nat.mod_lt n hr
      exact mul_add_lt_of_div (Nat.mod_lt _ (turan_div_pos hr hv)) (by omega)⟩

private lemma orderedTuranToFun_mod {r n : ℕ} (hr : 0 < r) (v : Fin n) :
    (orderedTuranToFun hr v).val % r = turanBlock r n v := by
  have hm := Nat.mod_lt n hr
  dsimp only [orderedTuranToFun, turanBlock]; simp only [hr.ne', ↓reduceIte]
  split_ifs with hv
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ((turan_blk_lt hv).trans hm)]
  · have := turan_rem_lt hr hv; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- The consecutive-interval `orderedTuranGraph r n` is isomorphic (as an unordered graph) to
Mathlib's `SimpleGraph.turanGraph n r`. -/
theorem nonempty_iso_turanGraph_orderedTuranGraph (r n : ℕ) :
    Nonempty (orderedTuranGraph r n ≃g turanGraph n r) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · refine ⟨⟨Equiv.refl _, ?_⟩⟩; intro u v; simp [turanBlock, Fin.ext_iff]
  · have hm := Nat.mod_lt n hr
    have hinj : Function.Injective (orderedTuranToFun hr (n := n)) := by
      intro u v hEq
      have hval : (orderedTuranToFun hr u).val = (orderedTuranToFun hr v).val :=
          congrArg Fin.val hEq
      have hblkEq : turanBlock r n u = turanBlock r n v := by
        rw [← orderedTuranToFun_mod hr u, ← orderedTuranToFun_mod hr v, hval]
      have hdivEq : (orderedTuranToFun hr u).val / r = (orderedTuranToFun hr v).val / r :=
        congrArg (· / r) hval
      have hbr : ∀ x : Fin n, turanBlock r n x < n % r ↔ x.val < (n % r) * (n / r + 1) := by
        intro x; dsimp only [turanBlock]; simp only [hr.ne', ↓reduceIte]
        split_ifs with hx
        · exact ⟨fun _ ↦ hx, fun _ ↦ turan_blk_lt hx⟩
        · exact ⟨fun h ↦ absurd h (not_lt.mpr (Nat.le_add_right _ _)), fun h ↦ absurd h hx⟩
      ext; by_cases hu : u.val < (n % r) * (n / r + 1)
      · have hv : v.val < (n % r) * (n / r + 1) := (hbr v).mp (hblkEq ▸ (hbr u).mpr hu)
        have hd : u.val / (n / r + 1) = v.val / (n / r + 1) := by
          simpa [turanBlock, hr.ne', hu, hv] using hblkEq
        simp only [orderedTuranToFun, hu, hv, ↓reduceDIte] at hdivEq
        rw [Nat.mul_add_div hr, Nat.div_eq_of_lt ((turan_blk_lt hu).trans hm), add_zero,
          Nat.mul_add_div hr, Nat.div_eq_of_lt ((turan_blk_lt hv).trans hm), add_zero] at hdivEq
        rw [← Nat.div_add_mod u.val (n / r + 1), ← Nat.div_add_mod v.val (n / r + 1), hd, hdivEq]
      · have hv : ¬ v.val < (n % r) * (n / r + 1) := fun h ↦
          hu ((hbr u).mp (hblkEq.symm ▸ (hbr v).mpr h))
        have hbu := turan_rem_lt hr hu; have hbv := turan_rem_lt hr hv
        have hd : (u.val - (n % r) * (n / r + 1)) / (n / r) =
            (v.val - (n % r) * (n / r + 1)) / (n / r) := by
          have h := hblkEq; simp only [turanBlock, hr.ne', hu, hv, ↓reduceIte] at h; omega
        simp only [orderedTuranToFun, hu, hv, ↓reduceDIte] at hdivEq
        have hlu : n % r + (u.val - (n % r) * (n / r + 1)) / (n / r) < r := by omega
        have hlv : n % r + (v.val - (n % r) * (n / r + 1)) / (n / r) < r := by omega
        rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hlu, add_zero,
          Nat.mul_add_div hr, Nat.div_eq_of_lt hlv, add_zero] at hdivEq
        have h1 := Nat.div_add_mod (u.val - (n % r) * (n / r + 1)) (n / r)
        have h2 := Nat.div_add_mod (v.val - (n % r) * (n / r + 1)) (n / r)
        rw [hd, hdivEq] at h1; omega
    refine ⟨⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), ?_⟩⟩
    intro u v; simp only [Equiv.ofBijective_apply, turanGraph_adj, orderedTuranGraph_adj,
      orderedTuranToFun_mod]

/-- The consecutive-interval ordered Turán graph has exactly `turanEdgeCount r n` edges. -/
theorem card_edgeFinset_orderedTuranGraph (r n : ℕ) :
    #(orderedTuranGraph r n).edgeFinset = turanEdgeCount r n := by
  obtain ⟨e⟩ := nonempty_iso_turanGraph_orderedTuranGraph r n
  rw [e.card_edgeFinset_eq, turanEdgeCount_eq_turanNumber]

/-- For `2 ≤ k`, `orderedTuranGraph (k - 1) n` is ordered `pathGraph k`-free. -/
theorem orderedFree_pathGraph_orderedTuranGraph {n k : ℕ} (hk : 2 ≤ k) :
    (pathGraph k).OrderedFree (orderedTuranGraph (k - 1) n) := by
  rintro ⟨f⟩
  refine not_strictMono_lt_pred (by omega)
    (strictMono_fin_of_lt_succ fun i hi ↦ ?_) (fun i ↦ turanBlock_lt (by omega) (f i))
  have hle := turanBlock_mono (k - 1) n
    (f.monotone (show i ≤ ⟨i.val + 1, hi⟩ from by change i.val ≤ i.val + 1; omega))
  have hne : turanBlock (k - 1) n (f i) ≠ turanBlock (k - 1) n (f ⟨i.val + 1, hi⟩) :=
    f.map_adj (pathGraph_adj.mpr (Or.inl rfl))
  omega

/-- Any `r`-colorable graph on `Fin n` has at most `turanEdgeCount r n` edges. -/
theorem card_edgeFinset_le_turanEdgeCount_of_colorable {n r : ℕ} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (hcol : G.Colorable r) :
    #G.edgeFinset ≤ turanEdgeCount r n := by
  classical
  rw [turanEdgeCount_eq_turanNumber]
  have hle := (hcol.cliqueFree (Nat.lt_succ_self r)).card_edgeFinset_le
  rw [Fintype.card_fin] at hle; convert hle

/-- Exact ordered Turán number of the monotone path `pathGraph k` (`2 ≤ k`). -/
theorem orderedTuranNumber_pathGraph_eq_turanEdgeCount {n k : ℕ} (hk : 2 ≤ k) :
    orderedTuranNumber n (pathGraph k) = turanEdgeCount (k - 1) n := by
  apply le_antisymm
  · rw [orderedTuranNumber_le_iff]
    exact fun _ _ hfree ↦ card_edgeFinset_le_turanEdgeCount_of_colorable
      (colorable_of_orderedFree_pathGraph hfree)
  · rw [← card_edgeFinset_orderedTuranGraph (k - 1) n]
    exact card_edgeFinset_le_orderedTuranNumber (H := pathGraph k)
      (orderedFree_pathGraph_orderedTuranGraph hk)

/-- Real Turán-density upper bound for the ordered Turán number of `pathGraph k` (`2 ≤ k`). -/
theorem orderedTuranNumber_pathGraph_le_real {n k : ℕ} (hk : 2 ≤ k) :
    (orderedTuranNumber n (pathGraph k) : ℝ) ≤ (1 - 1 / ((k : ℝ) - 1)) * (n : ℝ) ^ 2 / 2 := by
  rw [orderedTuranNumber_pathGraph_eq_turanEdgeCount hk]
  simpa only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using
    turanEdgeCount_le_real (n := n) (by omega : 1 ≤ k - 1)

end MonotonePathTuran

/-! ### 4. Erdős–Szekeres exact ordered Ramsey number of monotone paths -/

section MonotonePathRamsey

/-- Erdős–Szekeres pigeonhole upper bound: `K_{(s - 1)(t - 1) + 1}` is two-color ordered-Ramsey
for `(pathGraph s, pathGraph t)` whenever `1 ≤ s` and `1 ≤ t`. -/
theorem isOrderedRamsey₂_top_pathGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (⊤ : SimpleGraph (Fin ((s - 1) * (t - 1) + 1))).IsOrderedRamsey₂
      (pathGraph s) (pathGraph t) := by
  rw [isOrderedRamsey₂_top_iff_compl]; intro G; classical
  by_contra hno; rw [not_or] at hno
  let Φ : Fin ((s - 1) * (t - 1) + 1) → Fin (s - 1) × Fin (t - 1) := fun v ↦
    (⟨longestMonotonePathLen G v - 1, by
        have := one_le_longestMonotonePathLen G v
        have := longestMonotonePathLen_lt_of_orderedFree hno.1 v; omega⟩,
     ⟨longestMonotonePathLen Gᶜ v - 1, by
        have := one_le_longestMonotonePathLen Gᶜ v
        have := longestMonotonePathLen_lt_of_orderedFree hno.2 v; omega⟩)
  have hlt : ∀ u v : Fin ((s - 1) * (t - 1) + 1), u < v → Φ u ≠ Φ v := fun u v huv hEq ↦ by
    have h1 := congrArg (fun p ↦ p.1.val) hEq; have h2 := congrArg (fun p ↦ p.2.val) hEq
    dsimp only [Φ] at h1 h2
    have := one_le_longestMonotonePathLen G u; have := one_le_longestMonotonePathLen G v
    have := one_le_longestMonotonePathLen Gᶜ u; have := one_le_longestMonotonePathLen Gᶜ v
    by_cases hadj : G.Adj u v
    · have := longestMonotonePathLen_lt_of_adj huv hadj; omega
    · have := longestMonotonePathLen_lt_of_adj huv (show Gᶜ.Adj u v from ⟨huv.ne, hadj⟩); omega
  have hcard := Fintype.card_le_of_injective Φ fun u v hEq ↦ by
    rcases lt_trichotomy u v with huv | rfl | hvu
    exacts [absurd hEq (hlt u v huv), rfl, absurd hEq.symm (hlt v u hvu)]
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard; omega

/-- Lower bound construction: `K_{(s - 1)(t - 1)}` fails to be two-color ordered-Ramsey for
`(pathGraph s, pathGraph t)` whenever `1 ≤ s` and `1 ≤ t`. -/
theorem not_isOrderedRamsey₂_top_pathGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ¬ (⊤ : SimpleGraph (Fin ((s - 1) * (t - 1)))).IsOrderedRamsey₂
      (pathGraph s) (pathGraph t) := by
  rw [isOrderedRamsey₂_top_iff_compl]; push Not
  by_cases h1 : s = 1 ∨ t = 1
  · have hzero : (s - 1) * (t - 1) = 0 := by rcases h1 with rfl | rfl <;> simp
    refine ⟨⊥, fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩ <;>
      (have hcard := Fintype.card_le_of_injective f f.injective
       simp only [Fintype.card_fin] at hcard; omega)
  · have ht2 : 1 ≤ t - 1 := by omega
    let G : SimpleGraph (Fin ((s - 1) * (t - 1))) :=
      SimpleGraph.mk (fun u v ↦ u.val / (t - 1) ≠ v.val / (t - 1))
        ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ h rfl⟩
    refine ⟨G, fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
    · refine not_strictMono_lt_pred hs (strictMono_fin_of_lt_succ fun i hi ↦ ?_) fun i ↦
        Nat.div_lt_of_lt_mul (by have := (f i).isLt; rwa [mul_comm])
      have hle := Nat.div_le_div_right
        (f.monotone (show i ≤ ⟨i.val + 1, hi⟩ from by change i.val ≤ i.val + 1; omega)) (c := t - 1)
      have hne : (f i).val / (t - 1) ≠ (f ⟨i.val + 1, hi⟩).val / (t - 1) :=
        f.map_adj (pathGraph_adj.mpr (Or.inl rfl))
      omega
    · refine not_strictMono_lt_pred ht (strictMono_fin_of_lt_succ fun i hi ↦ ?_)
        (fun i ↦ Nat.mod_lt (f i).val ht2)
      have hlt : (f i).val < (f ⟨i.val + 1, hi⟩).val :=
        f.strictMono (show i < ⟨i.val + 1, hi⟩ from by change i.val < i.val + 1; omega)
      have hdivEq : (f i).val / (t - 1) = (f ⟨i.val + 1, hi⟩).val / (t - 1) :=
        Classical.not_not.mp (f.map_adj (pathGraph_adj.mpr (Or.inl rfl))).2
      have h1 := Nat.div_add_mod (f i).val (t - 1)
      have h2 := Nat.div_add_mod (f ⟨i.val + 1, hi⟩).val (t - 1); nlinarith

/-- Exact Erdős–Szekeres two-color ordered Ramsey number of monotone paths:
`OR(pathGraph s, pathGraph t) = (s - 1) * (t - 1) + 1` for `1 ≤ s` and `1 ≤ t`. -/
theorem orderedRamseyNumber₂_pathGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    orderedRamseyNumber₂ (pathGraph s) (pathGraph t) = (s - 1) * (t - 1) + 1 :=
  le_antisymm (orderedRamseyNumber₂_le_iff.mpr (isOrderedRamsey₂_top_pathGraph hs ht))
    (Nat.succ_le_of_lt (lt_orderedRamseyNumber₂_iff.mpr (not_isOrderedRamsey₂_top_pathGraph hs ht)))

/-- Exact diagonal ordered Ramsey number of the monotone path:
`OR(pathGraph n) = (n - 1) ^ 2 + 1` for `1 ≤ n`. -/
theorem orderedRamseyNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    orderedRamseyNumber (pathGraph n) = (n - 1) ^ 2 + 1 := by
  rw [orderedRamseyNumber_def, orderedRamseyNumber₂_pathGraph hn hn, sq]

/-- Exact unordered two-color Ramsey number `edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) = 3`. -/
theorem edgeRamseyNumber₂_pathGraph_three :
    edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) = 3 := by
  apply le_antisymm (edgeRamseyNumber₂_le_iff.mpr isEdgeRamsey₂_top_fin_three_pathGraph_three)
  refine Nat.succ_le_of_lt (lt_of_not_ge fun hle ↦ ?_)
  rcases isEdgeRamsey₂_iff.mp (edgeRamseyNumber₂_le_iff.mp hle) (fun _ ↦ 0) with h | h <;>
    (obtain ⟨f⟩ := h; have hcard := Fintype.card_le_of_injective f f.injective
     simp only [Fintype.card_fin] at hcard; omega)

/-- Exact diagonal ordered Ramsey number `orderedRamseyNumber (pathGraph 3) = 5`. -/
theorem orderedRamseyNumber_pathGraph_three : orderedRamseyNumber (pathGraph 3) = 5 := by
  rw [orderedRamseyNumber_pathGraph (by decide)]; decide

/-- Simultaneous strict separation `r(P₃, P₃) = 3 < OR(P₃^<, P₃^<) = 5 < R(3, 3) = 6`. -/
theorem edgeRamseyNumber₂_pathGraph_three_lt_orderedRamseyNumber_lt_cliqueRamsey :
    edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) < orderedRamseyNumber (pathGraph 3) ∧
      orderedRamseyNumber (pathGraph 3) < cliqueRamsey 3 3 := by
  rw [edgeRamseyNumber₂_pathGraph_three, orderedRamseyNumber_pathGraph_three,
    cliqueRamsey_three_three]; decide

end MonotonePathRamsey

end SimpleGraph
