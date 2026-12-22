module

public import PaperLib.Combinatorics.OrderedGraph.Basic
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Data.Finset.Sort

/-!
# Ordered Turán Numbers, Bipartite Subadditivity, and Ordered Ramsey Theory

Extremal and two-color Ramsey theory for ordered simple graphs on top of
`SimpleGraph.OrderedCopy`, `SimpleGraph.IsOrderedContained` (`⊑ₒ`), `SimpleGraph.OrderedFree`,
`SimpleGraph.extremalNumber`, `SimpleGraph.IsEdgeRamsey₂`, `SimpleGraph.edgeRamseyNumber₂`, and
`SimpleGraph.cliqueRamsey`.

## Main declarations

- `SimpleGraph.orderedExtremalNumber`, `SimpleGraph.orderedTuranNumber`: ordered extremal and
  Turán numbers, threshold equivalences, order-isomorphism and order-reversal invariance,
  unordered comparison (`extremalNumber_le_orderedTuranNumber`), clique collapse
  (`isOrderedContained_top_iff_isContained`, `orderedTuranNumber_top_eq_extremalNumber`),
  pattern and isolate-free host monotonicity, and small-host / isolate sharpness witnesses.
- `SimpleGraph.orderedBipartiteCompleteGraph`, `SimpleGraph.orderedBipartiteTuranNumber`: the
  interval complete bipartite host `K_{N₁, N₂}^<` (with `N₁ * N₂` edges), ordered bipartite Turán
  number, order-reversal transposition, and interval vertex-partition subadditivity.
- `SimpleGraph.IsOrderedRamsey₂`, `SimpleGraph.IsOrderedRamsey`,
  `SimpleGraph.orderedRamseyNumber₂`, `SimpleGraph.orderedRamseyNumber`: two-color ordered Ramsey
  arrows and numbers, complement characterization, functoriality, order-reversal invariance,
  existence via `SimpleGraph.cliqueRamsey`, comparison
  `edgeRamseyNumber₂ ≤ orderedRamseyNumber₂ ≤ cliqueRamsey`, majority-color Turán-to-Ramsey
  bounds, and nontrivial positive and negative witnesses.

## References

* Gaurav Kucheriya, Allan Lo, Jan Petr, Amedeo Sgueglia, Jun Yan, *Ordered Ramsey and Turán
  numbers of alternating paths and their variants*, arXiv:2603.12358 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Ordered extremal and Turán numbers -/

section OrderedExtremalNumber

private lemma card_edgeFinset_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : #G.edgeFinset ≤ (Fintype.card V).choose 2 := by
  classical
  exact (Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr le_top)).trans_eq
    card_edgeFinset_top_eq_card_choose_two

private lemma bddAbove_edgeCardSet {V : Type*} [Finite V] (P : SimpleGraph V → Prop) :
    BddAbove { m : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
      P G ∧ #G.edgeFinset = m } := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨(Fintype.card V).choose 2, fun _ ⟨G, _, _, hm⟩ ↦ hm ▸ card_edgeFinset_le_choose_two G⟩

private lemma sSup_edgeCardSet_le_iff {V : Type*} [Finite V] (P : SimpleGraph V → Prop) (m : ℕ) :
    sSup { k : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
        P G ∧ #G.edgeFinset = k } ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [Fintype G.edgeSet], P G → #G.edgeFinset ≤ m := by
  set S : Set ℕ :=
    { k : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet), P G ∧ #G.edgeFinset = k }
  by_cases hne : S.Nonempty
  · rw [csSup_le_iff (bddAbove_edgeCardSet P) hne]
    exact ⟨fun h G _ hP ↦ h #G.edgeFinset ⟨G, inferInstance, hP, rfl⟩,
      fun h _ ⟨G, _, hP, hk⟩ ↦ hk ▸ h hP⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact ⟨fun _ G _ hP ↦ False.elim (hne ⟨#G.edgeFinset, ⟨G, inferInstance, hP, rfl⟩⟩),
      fun _ ↦ Nat.zero_le m⟩

/-- The ordered extremal number of `H` on an ordered vertex set `V`: the supremum of edge counts
over ordered `H`-free graphs on `V` with finite edge set (`0` if none exists). -/
noncomputable def orderedExtremalNumber (V : Type*) [Preorder V]
    {W : Type*} [Preorder W] (H : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
    H.OrderedFree G ∧ #G.edgeFinset = m }

/-- Definitional expansion of `SimpleGraph.orderedExtremalNumber`. -/
theorem orderedExtremalNumber_def (V : Type*) [Preorder V]
    {W : Type*} [Preorder W] (H : SimpleGraph W) :
    orderedExtremalNumber V H =
      sSup { m : ℕ | ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet),
        H.OrderedFree G ∧ #G.edgeFinset = m } := rfl

/-- `orderedExtremalNumber V H ≤ m` iff every ordered `H`-free graph on `V` has `≤ m` edges. -/
theorem orderedExtremalNumber_le_iff (V : Type*) [Finite V] [Preorder V]
    {W : Type*} [Preorder W] (H : SimpleGraph W) (m : ℕ) :
    orderedExtremalNumber V H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [Fintype G.edgeSet], H.OrderedFree G → #G.edgeFinset ≤ m :=
  sSup_edgeCardSet_le_iff H.OrderedFree m

/-- `m < orderedExtremalNumber V H` iff some ordered `H`-free graph on `V` has `> m` edges. -/
theorem lt_orderedExtremalNumber_iff (V : Type*) [Finite V] [Preorder V]
    {W : Type*} [Preorder W] (H : SimpleGraph W) (m : ℕ) :
    m < orderedExtremalNumber V H ↔
      ∃ (G : SimpleGraph V) (_ : Fintype G.edgeSet), H.OrderedFree G ∧ m < #G.edgeFinset := by
  rw [← not_le, orderedExtremalNumber_le_iff]; push Not; rfl

section ExtremalAPI

variable {V W : Type*} [Finite V] [Preorder V] [Preorder W]

/-- Every ordered `H`-free graph on `V` has at most `orderedExtremalNumber V H` edges. -/
theorem card_edgeFinset_le_orderedExtremalNumber {G : SimpleGraph V} [Fintype G.edgeSet]
    {H : SimpleGraph W} (h : H.OrderedFree G) : #G.edgeFinset ≤ orderedExtremalNumber V H :=
  le_csSup (bddAbove_edgeCardSet H.OrderedFree) ⟨G, inferInstance, h, rfl⟩

/-- Any graph on `V` with more than `orderedExtremalNumber V H` edges contains an ordered `H`. -/
theorem IsOrderedContained.of_orderedExtremalNumber_lt_card_edgeFinset {G : SimpleGraph V}
    [Fintype G.edgeSet] {H : SimpleGraph W}
    (h : orderedExtremalNumber V H < #G.edgeFinset) : H ⊑ₒ G := by
  by_contra hfree
  exact (not_lt_of_ge (card_edgeFinset_le_orderedExtremalNumber hfree)) h

/-- Pattern monotonicity of `SimpleGraph.orderedExtremalNumber`. -/
theorem orderedExtremalNumber_mono_right {W' : Type*} [Preorder W']
    {F' : SimpleGraph W'} {F : SimpleGraph W} (h : F' ⊑ₒ F) :
    orderedExtremalNumber V F' ≤ orderedExtremalNumber V F :=
  (orderedExtremalNumber_le_iff V F' _).mpr fun _ _ hfree ↦
    card_edgeFinset_le_orderedExtremalNumber (h.orderedFree hfree)

end ExtremalAPI

private lemma orderedExtremalNumber_le_of_orderIso {V V' W : Type*} [Finite V] [Preorder V]
    [Finite V'] [Preorder V'] [Preorder W] (e : V ≃o V') (H : SimpleGraph W) :
    orderedExtremalNumber V H ≤ orderedExtremalNumber V' H := by
  rw [orderedExtremalNumber_le_iff]
  intro G _ hfree
  classical
  have := Fintype.ofFinite V'
  have hfree' : H.OrderedFree (G.map e.toEquiv) := (orderedFree_map_orderIso_iff e).mpr hfree
  have hcard : #(G.map e.toEquiv).edgeFinset = #G.edgeFinset :=
    (Iso.map e.toEquiv G).card_edgeFinset_eq.symm
  exact hcard ▸ card_edgeFinset_le_orderedExtremalNumber hfree'

/-- Order-isomorphism invariance of `SimpleGraph.orderedExtremalNumber` in the host vertex set. -/
theorem orderedExtremalNumber_congr {V V' W : Type*} [Finite V] [Preorder V]
    [Finite V'] [Preorder V'] [Preorder W] (e : V ≃o V') (H : SimpleGraph W) :
    orderedExtremalNumber V H = orderedExtremalNumber V' H :=
  le_antisymm (orderedExtremalNumber_le_of_orderIso e H)
    (orderedExtremalNumber_le_of_orderIso e.symm H)

/-- The ordered Turán number `ex_<(N, H)` on `Fin N`. -/
noncomputable def orderedTuranNumber (N : ℕ) {W : Type*} [Preorder W] (H : SimpleGraph W) : ℕ :=
  orderedExtremalNumber (Fin N) H

/-- Definitional expansion of `SimpleGraph.orderedTuranNumber`. -/
theorem orderedTuranNumber_def (N : ℕ) {W : Type*} [Preorder W] (H : SimpleGraph W) :
    orderedTuranNumber N H = orderedExtremalNumber (Fin N) H := rfl

section TuranAPI

variable {W : Type*} [Preorder W]

/-- Every ordered `H`-free graph on `Fin N` has at most `orderedTuranNumber N H` edges. -/
theorem card_edgeFinset_le_orderedTuranNumber {N : ℕ} {G : SimpleGraph (Fin N)}
    [Fintype G.edgeSet] {H : SimpleGraph W} (h : H.OrderedFree G) :
    #G.edgeFinset ≤ orderedTuranNumber N H :=
  card_edgeFinset_le_orderedExtremalNumber h

/-- `orderedTuranNumber N H ≤ m` iff every ordered `H`-free graph on `Fin N` has `≤ m` edges. -/
theorem orderedTuranNumber_le_iff (N : ℕ) (H : SimpleGraph W) (m : ℕ) :
    orderedTuranNumber N H ≤ m ↔
      ∀ ⦃G : SimpleGraph (Fin N)⦄ [Fintype G.edgeSet], H.OrderedFree G → #G.edgeFinset ≤ m :=
  orderedExtremalNumber_le_iff (Fin N) H m

/-- `m < orderedTuranNumber N H` iff some ordered `H`-free graph on `Fin N` has `> m` edges. -/
theorem lt_orderedTuranNumber_iff (N : ℕ) (H : SimpleGraph W) (m : ℕ) :
    m < orderedTuranNumber N H ↔
      ∃ (G : SimpleGraph (Fin N)) (_ : Fintype G.edgeSet), H.OrderedFree G ∧ m < #G.edgeFinset :=
  lt_orderedExtremalNumber_iff (Fin N) H m

/-- Any graph on `Fin N` with more than `orderedTuranNumber N H` edges contains an ordered `H`. -/
theorem IsOrderedContained.of_orderedTuranNumber_lt_card_edgeFinset {N : ℕ}
    {G : SimpleGraph (Fin N)} [Fintype G.edgeSet] {H : SimpleGraph W}
    (h : orderedTuranNumber N H < #G.edgeFinset) : H ⊑ₒ G :=
  IsOrderedContained.of_orderedExtremalNumber_lt_card_edgeFinset h

/-- The classical unordered Turán number never exceeds the ordered Turán number. -/
theorem extremalNumber_le_orderedTuranNumber (N : ℕ) (H : SimpleGraph W) :
    extremalNumber N H ≤ orderedTuranNumber N H := by
  conv_lhs => rw [← Fintype.card_fin N]
  rw [extremalNumber_le_iff]
  exact fun _ _ hfree ↦ card_edgeFinset_le_orderedTuranNumber hfree.orderedFree

/-- Pattern monotonicity of `SimpleGraph.orderedTuranNumber`. -/
theorem orderedTuranNumber_mono_right {W' : Type*} [Preorder W']
    {F' : SimpleGraph W'} {F : SimpleGraph W} {N : ℕ} (h : F' ⊑ₒ F) :
    orderedTuranNumber N F' ≤ orderedTuranNumber N F :=
  orderedExtremalNumber_mono_right h

/-- Host-order monotonicity of `SimpleGraph.orderedTuranNumber` for isolate-free pattern graphs. -/
theorem orderedTuranNumber_mono_left {H : SimpleGraph W} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hH : ∀ w : W, ∃ w' : W, H.Adj w w') :
    orderedTuranNumber N₁ H ≤ orderedTuranNumber N₂ H := by
  rw [orderedTuranNumber_le_iff]
  intro G₁ _ hfree
  classical
  let ι : Fin N₁ ↪ Fin N₂ := Fin.castLEEmb hN
  let G₂ : SimpleGraph (Fin N₂) := G₁.map ι
  have hfree₂ : H.OrderedFree G₂ := by
    rintro ⟨f⟩
    have hlt : ∀ w : W, (f w).val < N₁ := fun w ↦ by
      obtain ⟨w', hww'⟩ := hH w; obtain ⟨_, u, _, _, hu, _⟩ := f.map_adj hww'
      rw [← hu]; exact u.isLt
    let g : W → Fin N₁ := fun w ↦ ⟨(f w).val, hlt w⟩
    have hιg : ∀ w : W, ι (g w) = f w := fun _ ↦ Fin.ext rfl
    refine hfree ⟨OrderedCopy.mk' g (fun _ _ h ↦ f.strictMono h) (fun {u v} huv ↦ ?_)
      (fun u v huv ↦ f.injective (by rw [← hιg u, ← hιg v, huv]))⟩
    obtain ⟨_, a, b, hab, ha, hb⟩ := f.map_adj huv
    rw [← hιg u] at ha; rw [← hιg v] at hb
    rwa [← ι.injective ha, ← ι.injective hb]
  have hEq : G₂.edgeFinset = G₁.edgeFinset.map ι.sym2Map := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [G₂, mem_edgeFinset, mem_edgeSet, map_adj, Finset.mem_map,
        Function.Embedding.sym2Map_apply]
      refine ⟨fun ⟨a, b, hab, hu, hv⟩ ↦ ⟨s(a, b), hab, by simp [hu, hv]⟩, fun ⟨e', he', hm⟩ ↦ ?_⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨a, b, he', rfl, rfl⟩, ⟨b, a, he'.symm, rfl, rfl⟩]
  have hcard : #G₁.edgeFinset = #G₂.edgeFinset := by rw [hEq, Finset.card_map]
  exact hcard.le.trans (card_edgeFinset_le_orderedTuranNumber hfree₂)

/-- Trivial upper bound: `orderedTuranNumber N H ≤ N.choose 2`. -/
theorem orderedTuranNumber_le_choose_two (N : ℕ) (H : SimpleGraph W) :
    orderedTuranNumber N H ≤ N.choose 2 :=
  (orderedTuranNumber_le_iff N H _).mpr fun G _ _ ↦ by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_choose_two G

/-- Small-host evaluation: if `N < Fintype.card W`, then `orderedTuranNumber N H = N.choose 2`. -/
theorem orderedTuranNumber_eq_choose_two_of_lt [Fintype W] {N : ℕ} (H : SimpleGraph W)
    (h : N < Fintype.card W) : orderedTuranNumber N H = N.choose 2 := by
  apply le_antisymm (orderedTuranNumber_le_choose_two N H)
  classical
  have hfree : H.OrderedFree (⊤ : SimpleGraph (Fin N)) := fun ⟨f⟩ ↦ by
    have hcard := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin] at hcard; omega
  have htop : #(⊤ : SimpleGraph (Fin N)).edgeFinset = N.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  exact htop ▸ card_edgeFinset_le_orderedTuranNumber hfree

end TuranAPI

/-- Sharpness witness (part 1) for the isolate-free hypothesis in `orderedTuranNumber_mono_left`:
`orderedTuranNumber 2 (⊥ : SimpleGraph (Fin 3)) = 1`. -/
theorem orderedTuranNumber_bot_fin_three_two :
    orderedTuranNumber 2 (⊥ : SimpleGraph (Fin 3)) = 1 := by
  rw [orderedTuranNumber_eq_choose_two_of_lt _ (by decide)]; decide

/-- Sharpness witness (part 2) for the isolate-free hypothesis in `orderedTuranNumber_mono_left`:
`orderedTuranNumber 3 (⊥ : SimpleGraph (Fin 3)) = 0`. -/
theorem orderedTuranNumber_bot_fin_three_three :
    orderedTuranNumber 3 (⊥ : SimpleGraph (Fin 3)) = 0 := by
  rw [← Nat.le_zero, orderedTuranNumber_le_iff]
  exact fun _ _ hfree ↦ False.elim (hfree (IsOrderedContained.of_le bot_le))

/-- Order-reversal invariance of `SimpleGraph.orderedTuranNumber` on `Fin`. -/
theorem orderedTuranNumber_reverseOrderedGraph {m : ℕ} (N : ℕ) (H : SimpleGraph (Fin m)) :
    orderedTuranNumber N (reverseOrderedGraph H) = orderedTuranNumber N H := by
  have hle : ∀ F : SimpleGraph (Fin m),
      orderedTuranNumber N (reverseOrderedGraph F) ≤ orderedTuranNumber N F := fun F ↦ by
    rw [orderedTuranNumber_le_iff]
    intro G _ hfree
    classical
    have hfree' : F.OrderedFree (reverseOrderedGraph G) := by
      rwa [← orderedFree_reverseOrderedGraph_iff, reverseOrderedGraph_reverseOrderedGraph]
    rw [← card_edgeFinset_reverseOrderedGraph G]
    exact card_edgeFinset_le_orderedTuranNumber hfree'
  have h2 := hle (reverseOrderedGraph H)
  rw [reverseOrderedGraph_reverseOrderedGraph] at h2
  exact le_antisymm (hle H) h2

/-- Complete-graph collapse: for finite linearly ordered `W` and linearly ordered `V`,
`(⊤ : SimpleGraph W) ⊑ₒ G ↔ (⊤ : SimpleGraph W) ⊑ G`. -/
theorem isOrderedContained_top_iff_isContained {W V : Type*} [Finite W] [LinearOrder W]
    [LinearOrder V] {G : SimpleGraph V} :
    (⊤ : SimpleGraph W) ⊑ₒ G ↔ (⊤ : SimpleGraph W) ⊑ G := by
  refine ⟨IsOrderedContained.isContained, fun ⟨f⟩ ↦ ?_⟩
  classical
  have : Fintype W := Fintype.ofFinite W
  have hinj : Function.Injective (fun w : W ↦ f w) := f.injective
  let S : Finset V := Finset.univ.image (fun w : W ↦ f w)
  have hcard : S.card = Fintype.card W := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  let eW : W ≃o Fin (Fintype.card W) := (Fintype.orderIsoFinOfCardEq W rfl).symm
  let eS : Fin (Fintype.card W) ≃o S := S.orderIsoOfFin hcard
  let g : W → V := fun w ↦ (eS (eW w)).val
  have hg_mono : StrictMono g := fun _ _ h ↦ eS.strictMono (eW.strictMono h)
  refine ⟨OrderedCopy.ofStrictMono g hg_mono fun {w₁ w₂} hne ↦ ?_⟩
  obtain ⟨u₁, -, hu₁⟩ := Finset.mem_image.mp (eS (eW w₁)).property
  obtain ⟨u₂, -, hu₂⟩ := Finset.mem_image.mp (eS (eW w₂)).property
  have hu : u₁ ≠ u₂ := fun hEq ↦ hne (hg_mono.injective (by dsimp [g]; rw [← hu₁, ← hu₂, hEq]))
  have hadj : G.Adj (f u₁) (f u₂) := f.toHom.map_adj hu
  change G.Adj (eS (eW w₁)).val (eS (eW w₂)).val
  rwa [← hu₁, ← hu₂]

/-- For complete pattern graphs on finite linearly ordered vertex types, the ordered and unordered
Turán numbers coincide. -/
theorem orderedTuranNumber_top_eq_extremalNumber (N : ℕ) {W : Type*} [Finite W] [LinearOrder W] :
    orderedTuranNumber N (⊤ : SimpleGraph W) = extremalNumber N (⊤ : SimpleGraph W) := by
  apply le_antisymm _ (extremalNumber_le_orderedTuranNumber N _)
  rw [orderedTuranNumber_le_iff]
  intro G _ hfree
  classical
  have hle := card_edgeFinset_le_extremalNumber
    (fun hc ↦ hfree (isOrderedContained_top_iff_isContained.mpr hc))
  rw [Fintype.card_fin] at hle
  convert hle

end OrderedExtremalNumber

/-! ### 2. Ordered bipartite Turán numbers and subadditivity -/

section OrderedBipartiteTuran

/-- The interval ordered complete bipartite graph `K_{N₁, N₂}^<` on `Fin (N₁ + N₂)`, with all edges
between `{0, ..., N₁ - 1}` and `{N₁, ..., N₁ + N₂ - 1}`. -/
def orderedBipartiteCompleteGraph (N₁ N₂ : ℕ) : SimpleGraph (Fin (N₁ + N₂)) where
  Adj u v := (u.val < N₁ ∧ N₁ ≤ v.val) ∨ (v.val < N₁ ∧ N₁ ≤ u.val)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by omega

/-- Adjacency in `orderedBipartiteCompleteGraph N₁ N₂` is decidable. -/
instance instDecidableRelOrderedBipartiteCompleteGraphAdj (N₁ N₂ : ℕ) :
    DecidableRel (orderedBipartiteCompleteGraph N₁ N₂).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < N₁ ∧ N₁ ≤ v.val) ∨ (v.val < N₁ ∧ N₁ ≤ u.val)))

/-- Definitional expansion of `SimpleGraph.orderedBipartiteCompleteGraph`. -/
theorem orderedBipartiteCompleteGraph_def (N₁ N₂ : ℕ) :
    orderedBipartiteCompleteGraph N₁ N₂ =
      SimpleGraph.mk (fun u v : Fin (N₁ + N₂) ↦ (u.val < N₁ ∧ N₁ ≤ v.val) ∨ (v.val < N₁ ∧
          N₁ ≤ u.val))
        ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ by omega⟩ := rfl

@[simp, grind =]
theorem orderedBipartiteCompleteGraph_adj (N₁ N₂ : ℕ) {u v : Fin (N₁ + N₂)} :
    (orderedBipartiteCompleteGraph N₁ N₂).Adj u v ↔
      (u.val < N₁ ∧ N₁ ≤ v.val) ∨ (v.val < N₁ ∧ N₁ ≤ u.val) := Iff.rfl

private def orderedBipartiteEdgeEmb (N₁ N₂ : ℕ) : Fin N₁ × Fin N₂ ↪ Sym2 (Fin (N₁ + N₂)) where
  toFun p := s(Fin.castAdd N₂ p.1, Fin.natAdd N₁ p.2)
  inj' p q h := by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · have hv₁ := congrArg Fin.val h₁; have hv₂ := congrArg Fin.val h₂; dsimp at hv₁ hv₂
      exact Prod.ext (Fin.ext hv₁) (Fin.ext (by omega))
    · have hv₁ := congrArg Fin.val h₁; dsimp at hv₁; omega

/-- The ordered complete bipartite graph `K_{N₁, N₂}^<` has exactly `N₁ * N₂` edges. -/
theorem card_edgeFinset_orderedBipartiteCompleteGraph (N₁ N₂ : ℕ) :
    #(orderedBipartiteCompleteGraph N₁ N₂).edgeFinset = N₁ * N₂ := by
  have hEq : (orderedBipartiteCompleteGraph N₁ N₂).edgeFinset =
      Finset.univ.map (orderedBipartiteEdgeEmb N₁ N₂) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, orderedBipartiteCompleteGraph_adj, Finset.mem_map,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · exact ⟨(⟨u.val, hu⟩, ⟨v.val - N₁, by omega⟩),
            Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext (by dsimp; omega)⟩)⟩
        · exact ⟨(⟨v.val, hv⟩, ⟨u.val - N₁, by omega⟩),
            Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext (by dsimp; omega)⟩)⟩
      · rintro ⟨⟨a, b⟩, h⟩
        change s(Fin.castAdd N₂ a, Fin.natAdd N₁ b) = s(u, v) at h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          (have hv₁ := congrArg Fin.val h₁; have hv₂ := congrArg Fin.val h₂; dsimp at hv₁ hv₂)
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

section BipartiteAPI

variable {W : Type*} [Preorder W]

/-- The ordered bipartite Turán number `ex_<(N₁, N₂; H)`: the maximum number of edges in an ordered
`H`-free spanning subgraph of `orderedBipartiteCompleteGraph N₁ N₂` (`0` if none exists). -/
noncomputable def orderedBipartiteTuranNumber (N₁ N₂ : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ (G : SimpleGraph (Fin (N₁ + N₂))) (_ : Fintype G.edgeSet),
    (G ≤ orderedBipartiteCompleteGraph N₁ N₂ ∧ H.OrderedFree G) ∧ #G.edgeFinset = m }

/-- Definitional expansion of `SimpleGraph.orderedBipartiteTuranNumber`. -/
theorem orderedBipartiteTuranNumber_def (N₁ N₂ : ℕ) (H : SimpleGraph W) :
    orderedBipartiteTuranNumber N₁ N₂ H =
      sSup { m : ℕ | ∃ (G : SimpleGraph (Fin (N₁ + N₂))) (_ : Fintype G.edgeSet),
        (G ≤ orderedBipartiteCompleteGraph N₁ N₂ ∧ H.OrderedFree G) ∧ #G.edgeFinset = m } := rfl

/-- Every ordered `H`-free spanning subgraph of `K_{N₁, N₂}^<` has at most
`orderedBipartiteTuranNumber N₁ N₂ H` edges. -/
theorem card_edgeFinset_le_orderedBipartiteTuranNumber {N₁ N₂ : ℕ}
    {G : SimpleGraph (Fin (N₁ + N₂))} [Fintype G.edgeSet] {H : SimpleGraph W}
    (hle : G ≤ orderedBipartiteCompleteGraph N₁ N₂) (hfree : H.OrderedFree G) :
    #G.edgeFinset ≤ orderedBipartiteTuranNumber N₁ N₂ H :=
  le_csSup (bddAbove_edgeCardSet fun G ↦ G ≤ orderedBipartiteCompleteGraph N₁ N₂ ∧ H.OrderedFree G)
    ⟨G, inferInstance, ⟨hle, hfree⟩, rfl⟩

/-- `orderedBipartiteTuranNumber N₁ N₂ H ≤ m` iff every ordered `H`-free subgraph of
`K_{N₁, N₂}^<` has at most `m` edges. -/
theorem orderedBipartiteTuranNumber_le_iff (N₁ N₂ : ℕ) (H : SimpleGraph W) (m : ℕ) :
    orderedBipartiteTuranNumber N₁ N₂ H ≤ m ↔
      ∀ ⦃G : SimpleGraph (Fin (N₁ + N₂))⦄ [Fintype G.edgeSet],
        G ≤ orderedBipartiteCompleteGraph N₁ N₂ → H.OrderedFree G → #G.edgeFinset ≤ m := by
  have h := sSup_edgeCardSet_le_iff
    (fun G : SimpleGraph (Fin (N₁ + N₂)) ↦
      G ≤ orderedBipartiteCompleteGraph N₁ N₂ ∧ H.OrderedFree G) m
  simpa only [orderedBipartiteTuranNumber_def, and_imp] using h

/-- `m < orderedBipartiteTuranNumber N₁ N₂ H` iff some ordered `H`-free subgraph of `K_{N₁, N₂}^<`
has more than `m` edges. -/
theorem lt_orderedBipartiteTuranNumber_iff (N₁ N₂ : ℕ) (H : SimpleGraph W) (m : ℕ) :
    m < orderedBipartiteTuranNumber N₁ N₂ H ↔
      ∃ (G : SimpleGraph (Fin (N₁ + N₂))) (_ : Fintype G.edgeSet),
        G ≤ orderedBipartiteCompleteGraph N₁ N₂ ∧ H.OrderedFree G ∧ m < #G.edgeFinset := by
  rw [← not_le, orderedBipartiteTuranNumber_le_iff]; push Not; rfl

/-- Trivial upper bound: `orderedBipartiteTuranNumber N₁ N₂ H ≤ N₁ * N₂`. -/
theorem orderedBipartiteTuranNumber_le_mul (N₁ N₂ : ℕ) (H : SimpleGraph W) :
    orderedBipartiteTuranNumber N₁ N₂ H ≤ N₁ * N₂ :=
  (orderedBipartiteTuranNumber_le_iff N₁ N₂ H _).mpr fun _ _ hle _ ↦
    card_edgeFinset_orderedBipartiteCompleteGraph N₁ N₂ ▸
      Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hle)

/-- Comparison with the unrestricted ordered Turán number:
`orderedBipartiteTuranNumber N₁ N₂ H ≤ orderedTuranNumber (N₁ + N₂) H`. -/
theorem orderedBipartiteTuranNumber_le_orderedTuranNumber (N₁ N₂ : ℕ) (H : SimpleGraph W) :
    orderedBipartiteTuranNumber N₁ N₂ H ≤ orderedTuranNumber (N₁ + N₂) H :=
  (orderedBipartiteTuranNumber_le_iff N₁ N₂ H _).mpr fun _ _ _ hfree ↦
    card_edgeFinset_le_orderedTuranNumber hfree

/-- Interval vertex-partition subadditivity for ordered Turán numbers:
`ex_<(N₁ + N₂, H) ≤ ex_<(N₁, H) + ex_<(N₂, H) + ex_<(N₁, N₂; H)`. -/
theorem orderedTuranNumber_add_le (N₁ N₂ : ℕ) (H : SimpleGraph W) :
    orderedTuranNumber (N₁ + N₂) H ≤
      orderedTuranNumber N₁ H + orderedTuranNumber N₂ H +
        orderedBipartiteTuranNumber N₁ N₂ H := by
  rw [orderedTuranNumber_le_iff]
  intro G _ hfree
  classical
  let G₁ : SimpleGraph (Fin N₁) := G.comap (Fin.castAdd N₂)
  let G₂ : SimpleGraph (Fin N₂) := G.comap (Fin.natAdd N₁)
  let G₁₂ : SimpleGraph (Fin (N₁ + N₂)) := G ⊓ orderedBipartiteCompleteGraph N₁ N₂
  have hfree₁ : H.OrderedFree G₁ := fun h ↦ hfree (h.trans
    ⟨OrderedCopy.ofStrictMono (Fin.castAdd N₂) (Fin.strictMono_castAdd N₂) fun hadj ↦ hadj⟩)
  have hfree₂ : H.OrderedFree G₂ := fun h ↦ hfree (h.trans
    ⟨OrderedCopy.ofStrictMono (Fin.natAdd N₁) (Fin.strictMono_natAdd N₁) fun hadj ↦ hadj⟩)
  let E₁ : Finset (Sym2 (Fin (N₁ + N₂))) := G₁.edgeFinset.map (Fin.castAddEmb N₂).sym2Map
  let E₂ : Finset (Sym2 (Fin (N₁ + N₂))) := G₂.edgeFinset.map (Fin.natAddEmb N₁).sym2Map
  have hcov : G.edgeFinset ⊆ (E₁ ∪ E₂) ∪ G₁₂.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he; rw [Finset.mem_union, Finset.mem_union]
      by_cases hu : u.val < N₁ <;> by_cases hv : v.val < N₁
      · left; left
        have hU : Fin.castAdd N₂ ⟨u.val, hu⟩ = u := Fin.ext rfl
        have hV : Fin.castAdd N₂ ⟨v.val, hv⟩ = v := Fin.ext rfl
        exact Finset.mem_map.mpr ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩),
          by simpa only [G₁, mem_edgeFinset, mem_edgeSet, comap_adj, hU, hV] using he,
          by simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Fin.castAddEmb_apply,
            hU, hV]⟩
      · exact Or.inr (mem_edgeFinset.mpr ⟨he, Or.inl ⟨hu, Nat.le_of_not_lt hv⟩⟩)
      · exact Or.inr (mem_edgeFinset.mpr ⟨he, Or.inr ⟨hv, Nat.le_of_not_lt hu⟩⟩)
      · left; right
        have hU : Fin.natAdd N₁ ⟨u.val - N₁, by omega⟩ = u := Fin.ext (by dsimp; omega)
        have hV : Fin.natAdd N₁ ⟨v.val - N₁, by omega⟩ = v := Fin.ext (by dsimp; omega)
        exact Finset.mem_map.mpr ⟨s(⟨u.val - N₁, by omega⟩, ⟨v.val - N₁, by omega⟩),
          by simpa only [G₂, mem_edgeFinset, mem_edgeSet, comap_adj, hU, hV] using he,
          by simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Fin.natAddEmb_apply,
            hU, hV]⟩
  calc #G.edgeFinset
      ≤ #((E₁ ∪ E₂) ∪ G₁₂.edgeFinset) := Finset.card_le_card hcov
    _ ≤ (#E₁ + #E₂) + #G₁₂.edgeFinset :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ = #G₁.edgeFinset + #G₂.edgeFinset + #G₁₂.edgeFinset := by
        simp only [E₁, E₂, Finset.card_map]
    _ ≤ orderedTuranNumber N₁ H + orderedTuranNumber N₂ H +
          orderedBipartiteTuranNumber N₁ N₂ H :=
        Nat.add_le_add
          (Nat.add_le_add (card_edgeFinset_le_orderedTuranNumber hfree₁)
            (card_edgeFinset_le_orderedTuranNumber hfree₂))
          (card_edgeFinset_le_orderedBipartiteTuranNumber inf_le_right (hfree.mono inf_le_left))

/-- Doubling subadditivity: `ex_<(2N, H) ≤ 2 * ex_<(N, H) + ex_<(N, N; H)`. -/
theorem orderedTuranNumber_two_mul_le (N : ℕ) (H : SimpleGraph W) :
    orderedTuranNumber (2 * N) H ≤
      2 * orderedTuranNumber N H + orderedBipartiteTuranNumber N N H := by
  simpa only [two_mul] using orderedTuranNumber_add_le N N H

end BipartiteAPI

/-- Order-reversal transposes the bipartition in `orderedBipartiteTuranNumber`:
`ex_<(N₁, N₂; rev(H)) = ex_<(N₂, N₁; H)`. -/
theorem orderedBipartiteTuranNumber_reverseOrderedGraph {m : ℕ} (N₁ N₂ : ℕ)
    (H : SimpleGraph (Fin m)) :
    orderedBipartiteTuranNumber N₁ N₂ (reverseOrderedGraph H) =
      orderedBipartiteTuranNumber N₂ N₁ H := by
  have hle : ∀ (a b : ℕ) (F : SimpleGraph (Fin m)),
      orderedBipartiteTuranNumber a b (reverseOrderedGraph F) ≤
        orderedBipartiteTuranNumber b a F := fun a b F ↦ by
    rw [orderedBipartiteTuranNumber_le_iff]
    intro G _ hG hfree
    classical
    let e : Fin (a + b) ≃o Fin (b + a) := Fin.castOrderIso (Nat.add_comm a b)
    let G' : SimpleGraph (Fin (b + a)) := (reverseOrderedGraph G).map e.toEquiv
    have hG' : G' ≤ orderedBipartiteCompleteGraph b a := fun _ _ ⟨_, u, v, huv, hx, hy⟩ ↦ by
      have hbadj := hG huv; subst hx hy
      simp only [orderedBipartiteCompleteGraph_adj, Fin.val_rev] at hbadj ⊢
      change (u.val < b ∧ b ≤ v.val) ∨ (v.val < b ∧ b ≤ u.val); omega
    have hfree' : F.OrderedFree G' := by
      rwa [orderedFree_map_orderIso_iff e, ← orderedFree_reverseOrderedGraph_iff,
        reverseOrderedGraph_reverseOrderedGraph]
    have hcard : #G.edgeFinset = #G'.edgeFinset := by
      rw [← card_edgeFinset_reverseOrderedGraph G]
      exact (Iso.map e.toEquiv (reverseOrderedGraph G)).card_edgeFinset_eq
    exact hcard.le.trans (card_edgeFinset_le_orderedBipartiteTuranNumber hG' hfree')
  have h2 := hle N₂ N₁ (reverseOrderedGraph H)
  rw [reverseOrderedGraph_reverseOrderedGraph] at h2
  exact le_antisymm (hle N₁ N₂ H) h2

end OrderedBipartiteTuran

/-! ### 3. Ordered Ramsey arrows and ordered Ramsey numbers -/

section OrderedRamseyDefs

variable {V V' W W₀ W₀' W₁ W₁' : Type*} [Preorder V] [Preorder V'] [Preorder W]
  [Preorder W₀] [Preorder W₀'] [Preorder W₁] [Preorder W₁']

/-- Two-color ordered edge-Ramsey arrow predicate: every `Fin 2`-edge-labeling `C` of `G` yields an
ordered copy of `H₀` in `C.labelGraph 0` or an ordered copy of `H₁` in `C.labelGraph 1`. -/
def IsOrderedRamsey₂ (G : SimpleGraph V) (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : Prop :=
  ∀ C : G.EdgeLabeling (Fin 2), H₀ ⊑ₒ C.labelGraph 0 ∨ H₁ ⊑ₒ C.labelGraph 1

/-- Definitional expansion of `SimpleGraph.IsOrderedRamsey₂`. -/
theorem isOrderedRamsey₂_def (G : SimpleGraph V) (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    G.IsOrderedRamsey₂ H₀ H₁ =
      (∀ C : G.EdgeLabeling (Fin 2), H₀ ⊑ₒ C.labelGraph 0 ∨ H₁ ⊑ₒ C.labelGraph 1) := rfl

@[simp, grind =]
theorem isOrderedRamsey₂_iff {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    G.IsOrderedRamsey₂ H₀ H₁ ↔
      ∀ C : G.EdgeLabeling (Fin 2), H₀ ⊑ₒ C.labelGraph 0 ∨ H₁ ⊑ₒ C.labelGraph 1 := Iff.rfl

/-- Complement characterization of `IsOrderedRamsey₂` on a complete host graph. -/
theorem isOrderedRamsey₂_top_iff_compl {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (⊤ : SimpleGraph V).IsOrderedRamsey₂ H₀ H₁ ↔
      ∀ G : SimpleGraph V, H₀ ⊑ₒ G ∨ H₁ ⊑ₒ Gᶜ := by
  rw [isOrderedRamsey₂_iff]
  refine ⟨fun h G ↦ ?_, fun h C ↦ by
    simpa only [TopEdgeLabeling.labelGraph_one_eq_compl] using h (C.labelGraph 0)⟩
  classical
  let C : TopEdgeLabeling V (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1) (fun _ _ _ ↦ by simp only [adj_comm])
  have h0 : C.labelGraph 0 = G := by
    ext u v
    rw [TopEdgeLabeling.labelGraph_adj]
    change (∃ h : u ≠ v, C.get u v h = 0) ↔ G.Adj u v
    simp only [C, EdgeLabeling.get_mk, ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hadj.ne, hadj⟩⟩
  have h1 : C.labelGraph 1 = Gᶜ := by rw [TopEdgeLabeling.labelGraph_one_eq_compl, h0]
  simpa only [h0, h1] using h C

/-- Forgetting vertex order turns `IsOrderedRamsey₂` into ordinary `IsEdgeRamsey₂`. -/
theorem IsOrderedRamsey₂.isEdgeRamsey₂ {G : SimpleGraph V} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} (h : G.IsOrderedRamsey₂ H₀ H₁) : G.IsEdgeRamsey₂ H₀ H₁ :=
  isEdgeRamsey₂_iff.mpr fun C ↦
    (h C).imp IsOrderedContained.isContained IsOrderedContained.isContained

/-- Symmetry of `SimpleGraph.IsOrderedRamsey₂` under swapping the two target graphs. -/
theorem IsOrderedRamsey₂.symm {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h : G.IsOrderedRamsey₂ H₀ H₁) : G.IsOrderedRamsey₂ H₁ H₀ := by
  rw [isOrderedRamsey₂_iff] at h ⊢
  intro C
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have he0 : (C.compRight e).labelGraph 0 = C.labelGraph 1 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 1
  have he1 : (C.compRight e).labelGraph 1 = C.labelGraph 0 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 0
  rcases h (C.compRight e) with h₀ | h₁
  exacts [Or.inr (he0 ▸ h₀), Or.inl (he1 ▸ h₁)]

private lemma OrderedCopy.isOrderedContained_labelGraph_pullback {κ : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (g : OrderedCopy G G')
    (C : G'.EdgeLabeling κ) (i : κ) :
    (C.pullback g.toHom).labelGraph i ⊑ₒ C.labelGraph i := by
  refine ⟨OrderedCopy.mk' g g.strictMono (fun {x y} hxy ↦ ?_) g.injective⟩
  rw [EdgeLabeling.labelGraph_adj] at hxy ⊢
  exact ⟨g.map_adj hxy.1, hxy.2⟩

/-- Upward monotonicity of `SimpleGraph.IsOrderedRamsey₂` in the host graph under `G ⊑ₒ G'`. -/
theorem IsOrderedRamsey₂.mono_host {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hR : G.IsOrderedRamsey₂ H₀ H₁) (h : G ⊑ₒ G') : G'.IsOrderedRamsey₂ H₀ H₁ := by
  obtain ⟨g⟩ := h
  rw [isOrderedRamsey₂_iff] at hR ⊢
  intro C
  rcases hR (C.pullback g.toHom) with h₀ | h₁
  exacts [Or.inl (h₀.trans (g.isOrderedContained_labelGraph_pullback C 0)),
    Or.inr (h₁.trans (g.isOrderedContained_labelGraph_pullback C 1))]

/-- Downward monotonicity of `SimpleGraph.IsOrderedRamsey₂` in both target graphs. -/
theorem IsOrderedRamsey₂.mono_target {G : SimpleGraph V} {H₀ : SimpleGraph W₀}
    {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (hR : G.IsOrderedRamsey₂ H₀ H₁) (h₀ : H₀' ⊑ₒ H₀) (h₁ : H₁' ⊑ₒ H₁) :
    G.IsOrderedRamsey₂ H₀' H₁' := by
  rw [isOrderedRamsey₂_iff] at hR ⊢
  exact fun C ↦ (hR C).imp (h₀.trans ·) (h₁.trans ·)

/-- Diagonal two-color ordered edge-Ramsey arrow predicate. -/
def IsOrderedRamsey (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G.IsOrderedRamsey₂ H H

/-- Definitional expansion of `SimpleGraph.IsOrderedRamsey`. -/
theorem isOrderedRamsey_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsOrderedRamsey H = G.IsOrderedRamsey₂ H H := rfl

@[simp, grind =]
theorem isOrderedRamsey_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsOrderedRamsey H ↔ G.IsOrderedRamsey₂ H H := Iff.rfl

/-- The two-color ordered Ramsey number `OR(H₀, H₁)`. -/
noncomputable def orderedRamseyNumber₂ (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : ℕ :=
  sInf { N : ℕ | (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey₂ H₀ H₁ }

/-- Definitional expansion of `SimpleGraph.orderedRamseyNumber₂`. -/
theorem orderedRamseyNumber₂_def (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    orderedRamseyNumber₂ H₀ H₁ =
      sInf { N : ℕ | (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey₂ H₀ H₁ } := rfl

/-- The diagonal two-color ordered Ramsey number `OR(H) := OR(H, H)`. -/
noncomputable def orderedRamseyNumber (H : SimpleGraph W) : ℕ :=
  orderedRamseyNumber₂ H H

/-- Definitional expansion of `SimpleGraph.orderedRamseyNumber`. -/
theorem orderedRamseyNumber_def (H : SimpleGraph W) :
    orderedRamseyNumber H = orderedRamseyNumber₂ H H := rfl

end OrderedRamseyDefs

section OrderedRamseyBounds

/-- Order-reversal invariance of `SimpleGraph.IsOrderedRamsey₂` on `Fin`. -/
theorem isOrderedRamsey₂_reverseOrderedGraph_iff {n m₀ m₁ : ℕ}
    {G : SimpleGraph (Fin n)} {H₀ : SimpleGraph (Fin m₀)} {H₁ : SimpleGraph (Fin m₁)} :
    (reverseOrderedGraph G).IsOrderedRamsey₂ (reverseOrderedGraph H₀) (reverseOrderedGraph H₁) ↔
      G.IsOrderedRamsey₂ H₀ H₁ := by
  have himp : ∀ (G' : SimpleGraph (Fin n)) (F₀ : SimpleGraph (Fin m₀))
      (F₁ : SimpleGraph (Fin m₁)), G'.IsOrderedRamsey₂ F₀ F₁ →
        (reverseOrderedGraph G').IsOrderedRamsey₂
          (reverseOrderedGraph F₀) (reverseOrderedGraph F₁) := fun G' F₀ F₁ hR ↦ by
    rw [isOrderedRamsey₂_iff] at hR ⊢
    intro C
    let C' : G'.EdgeLabeling (Fin 2) := C.pullback (reverseOrderedGraphIso G').symm.toHom
    have hlg : ∀ i : Fin 2, C'.labelGraph i = reverseOrderedGraph (C.labelGraph i) := fun i ↦ by
      ext u v
      simp only [C', reverseOrderedGraph_adj, EdgeLabeling.labelGraph_adj,
        EdgeLabeling.pullback_apply]
      exact ⟨fun ⟨huv, hC⟩ ↦ ⟨by simpa only [reverseOrderedGraph_adj, Fin.rev_rev] using huv, hC⟩,
        fun ⟨huv, hC⟩ ↦ ⟨by simpa only [reverseOrderedGraph_adj, Fin.rev_rev] using huv, hC⟩⟩
    exact (hR C').imp
      (fun h₀ ↦ by rwa [← isOrderedContained_reverseOrderedGraph_iff,
        reverseOrderedGraph_reverseOrderedGraph, ← hlg 0])
      (fun h₁ ↦ by rwa [← isOrderedContained_reverseOrderedGraph_iff,
        reverseOrderedGraph_reverseOrderedGraph, ← hlg 1])
  refine ⟨fun h ↦ ?_, himp G H₀ H₁⟩
  simpa only [reverseOrderedGraph_reverseOrderedGraph] using
    himp (reverseOrderedGraph G) (reverseOrderedGraph H₀) (reverseOrderedGraph H₁) h

/-- Any complete graph on `cliqueRamsey |W₀| |W₁|` vertices is two-color ordered-Ramsey for
`(H₀, H₁)`. -/
theorem isOrderedRamsey₂_top_cliqueRamsey {W₀ W₁ : Type*} [Fintype W₀] [LinearOrder W₀]
    [Fintype W₁] [LinearOrder W₁] (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    (⊤ : SimpleGraph (Fin (cliqueRamsey (Fintype.card W₀) (Fintype.card W₁)))).IsOrderedRamsey₂
      H₀ H₁ := by
  rw [isOrderedRamsey₂_iff]
  intro C
  rcases isEdgeRamsey₂_iff.mp
    (isEdgeRamsey₂_top_cliqueRamsey (Fintype.card W₀) (Fintype.card W₁)) C with h₀ | h₁
  · exact Or.inl ((isOrderedContained_top_iff_isContained.mpr
      ((Iso.completeGraph (Fintype.equivFin W₀)).isContained.trans h₀)).mono_left le_top)
  · exact Or.inr ((isOrderedContained_top_iff_isContained.mpr
      ((Iso.completeGraph (Fintype.equivFin W₁)).isContained.trans h₁)).mono_left le_top)

section FiniteLinear

variable {W W₀ W₀' W₁ W₁' : Type*} [Finite W] [LinearOrder W] [Finite W₀] [LinearOrder W₀]
  [Finite W₀'] [LinearOrder W₀'] [Finite W₁] [LinearOrder W₁] [Finite W₁'] [LinearOrder W₁']

/-- Existence of the two-color ordered Ramsey number for finite linearly ordered target graphs. -/
theorem exists_top_isOrderedRamsey₂ (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey₂ H₀ H₁ := by
  have : Fintype W₀ := Fintype.ofFinite W₀
  have : Fintype W₁ := Fintype.ofFinite W₁
  exact ⟨cliqueRamsey (Fintype.card W₀) (Fintype.card W₁), isOrderedRamsey₂_top_cliqueRamsey H₀ H₁⟩

/-- Attainment of `SimpleGraph.orderedRamseyNumber₂` on `Fin (orderedRamseyNumber₂ H₀ H₁)`. -/
theorem isOrderedRamsey₂_top_orderedRamseyNumber₂ (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    (⊤ : SimpleGraph (Fin (orderedRamseyNumber₂ H₀ H₁))).IsOrderedRamsey₂ H₀ H₁ := by
  rw [orderedRamseyNumber₂_def]
  exact Nat.sInf_mem (s := { N : ℕ | (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey₂ H₀ H₁ })
    (exists_top_isOrderedRamsey₂ H₀ H₁)

/-- Threshold characterization of `SimpleGraph.orderedRamseyNumber₂`. -/
@[simp, grind =]
theorem orderedRamseyNumber₂_le_iff {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ} :
    orderedRamseyNumber₂ H₀ H₁ ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey₂ H₀ H₁ :=
  ⟨fun hle ↦ (isOrderedRamsey₂_top_orderedRamseyNumber₂ H₀ H₁).mono_host
    ⟨OrderedCopy.ofStrictMono (Fin.castLE hle) (Fin.strictMono_castLE hle)
      fun huv ↦ (Fin.strictMono_castLE hle).injective.ne huv⟩,
    fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `SimpleGraph.orderedRamseyNumber₂`. -/
theorem lt_orderedRamseyNumber₂_iff {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ} :
    N < orderedRamseyNumber₂ H₀ H₁ ↔ ¬ (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey₂ H₀ H₁ := by
  rw [← not_le, orderedRamseyNumber₂_le_iff]

/-- Attainment of `SimpleGraph.orderedRamseyNumber` on `Fin (orderedRamseyNumber H)`. -/
theorem isOrderedRamsey_top_orderedRamseyNumber (H : SimpleGraph W) :
    (⊤ : SimpleGraph (Fin (orderedRamseyNumber H))).IsOrderedRamsey H :=
  isOrderedRamsey₂_top_orderedRamseyNumber₂ H H

/-- Threshold characterization of `SimpleGraph.orderedRamseyNumber`. -/
@[simp, grind =]
theorem orderedRamseyNumber_le_iff {H : SimpleGraph W} {N : ℕ} :
    orderedRamseyNumber H ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey H :=
  orderedRamseyNumber₂_le_iff

/-- Strict lower-bound characterization of `SimpleGraph.orderedRamseyNumber`. -/
theorem lt_orderedRamseyNumber_iff {H : SimpleGraph W} {N : ℕ} :
    N < orderedRamseyNumber H ↔ ¬ (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey H :=
  lt_orderedRamseyNumber₂_iff

/-- The unordered two-color graph Ramsey number never exceeds the ordered Ramsey number. -/
theorem edgeRamseyNumber₂_le_orderedRamseyNumber₂ (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    edgeRamseyNumber₂ H₀ H₁ ≤ orderedRamseyNumber₂ H₀ H₁ :=
  edgeRamseyNumber₂_le_iff.mpr (isOrderedRamsey₂_top_orderedRamseyNumber₂ H₀ H₁).isEdgeRamsey₂

/-- Symmetry of two-color ordered Ramsey numbers. -/
theorem orderedRamseyNumber₂_comm (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    orderedRamseyNumber₂ H₀ H₁ = orderedRamseyNumber₂ H₁ H₀ :=
  le_antisymm
    (orderedRamseyNumber₂_le_iff.mpr (isOrderedRamsey₂_top_orderedRamseyNumber₂ H₁ H₀).symm)
    (orderedRamseyNumber₂_le_iff.mpr (isOrderedRamsey₂_top_orderedRamseyNumber₂ H₀ H₁).symm)

/-- Monotonicity of two-color ordered Ramsey numbers under ordered containment. -/
theorem orderedRamseyNumber₂_mono {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'}
    {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'} (h₀ : H₀ ⊑ₒ H₀') (h₁ : H₁ ⊑ₒ H₁') :
    orderedRamseyNumber₂ H₀ H₁ ≤ orderedRamseyNumber₂ H₀' H₁' :=
  orderedRamseyNumber₂_le_iff.mpr
    ((isOrderedRamsey₂_top_orderedRamseyNumber₂ H₀' H₁').mono_target h₀ h₁)

/-- Majority-color extremal bound: `ex_<(N, H₀) + ex_<(N, H₁) < N.choose 2 → OR(H₀, H₁) ≤ N`. -/
theorem orderedRamseyNumber₂_le_of_orderedTuranNumber_add_lt
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ}
    (h : orderedTuranNumber N H₀ + orderedTuranNumber N H₁ < N.choose 2) :
    orderedRamseyNumber₂ H₀ H₁ ≤ N := by
  rw [orderedRamseyNumber₂_le_iff, isOrderedRamsey₂_top_iff_compl]
  intro G
  classical
  by_contra hno
  rw [not_or] at hno
  have hle₀ := card_edgeFinset_le_orderedTuranNumber hno.1
  have hle₁ := card_edgeFinset_le_orderedTuranNumber hno.2
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := Finset.disjoint_left.mpr fun e h₁ h₂ ↦ by
    induction e using Sym2.ind with | _ u v => exact (mem_edgeFinset.mp h₂).2 (mem_edgeFinset.mp h₁)
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin N)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun hc ↦ hc.elim (fun ha ↦ ha.ne) (fun ha ↦ ha.1),
        fun hne ↦ (em (G.Adj u v)).imp id fun hna ↦ ⟨hne, hna⟩⟩
  have hsum : #G.edgeFinset + #Gᶜ.edgeFinset = N.choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  omega

/-- Diagonal majority-color extremal bound: `2 * ex_<(N, H) < N.choose 2 → OR(H) ≤ N`. -/
theorem orderedRamseyNumber_le_of_two_mul_orderedTuranNumber_lt {H : SimpleGraph W} {N : ℕ}
    (h : 2 * orderedTuranNumber N H < N.choose 2) : orderedRamseyNumber H ≤ N :=
  orderedRamseyNumber₂_le_of_orderedTuranNumber_add_lt (by simpa only [two_mul] using h)

end FiniteLinear

/-- Every two-color ordered Ramsey number is bounded above by the corresponding clique Ramsey
number. -/
theorem orderedRamseyNumber₂_le_cliqueRamsey {W₀ W₁ : Type*} [Fintype W₀] [LinearOrder W₀]
    [Fintype W₁] [LinearOrder W₁] (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    orderedRamseyNumber₂ H₀ H₁ ≤ cliqueRamsey (Fintype.card W₀) (Fintype.card W₁) :=
  orderedRamseyNumber₂_le_iff.mpr (isOrderedRamsey₂_top_cliqueRamsey H₀ H₁)

/-- For complete graphs on `Fin s` and `Fin t`, the ordered Ramsey number equals `cliqueRamsey`. -/
theorem orderedRamseyNumber₂_top_eq_cliqueRamsey (s t : ℕ) :
    orderedRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) =
      cliqueRamsey s t := by
  apply le_antisymm
  · simpa only [Fintype.card_fin] using
      orderedRamseyNumber₂_le_cliqueRamsey (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t))
  · rw [cliqueRamsey_def]; exact edgeRamseyNumber₂_le_orderedRamseyNumber₂ _ _

/-- Order-reversal invariance of `SimpleGraph.orderedRamseyNumber₂` on `Fin`. -/
theorem orderedRamseyNumber₂_reverseOrderedGraph {m₀ m₁ : ℕ}
    (H₀ : SimpleGraph (Fin m₀)) (H₁ : SimpleGraph (Fin m₁)) :
    orderedRamseyNumber₂ (reverseOrderedGraph H₀) (reverseOrderedGraph H₁) =
      orderedRamseyNumber₂ H₀ H₁ := by
  apply le_antisymm
  · rw [orderedRamseyNumber₂_le_iff, ← reverseOrderedGraph_top,
      isOrderedRamsey₂_reverseOrderedGraph_iff]
    exact isOrderedRamsey₂_top_orderedRamseyNumber₂ H₀ H₁
  · rw [orderedRamseyNumber₂_le_iff, ← isOrderedRamsey₂_reverseOrderedGraph_iff,
      reverseOrderedGraph_top]
    exact isOrderedRamsey₂_top_orderedRamseyNumber₂ _ _

/-- Order-reversal invariance of `SimpleGraph.orderedRamseyNumber` on `Fin`. -/
theorem orderedRamseyNumber_reverseOrderedGraph {m : ℕ} (H : SimpleGraph (Fin m)) :
    orderedRamseyNumber (reverseOrderedGraph H) = orderedRamseyNumber H :=
  orderedRamseyNumber₂_reverseOrderedGraph H H

/-! ### 4. Nontrivial positive and negative witnesses -/

/-- Positive witness on `Fin 2`: `⊤` on `Fin 2` is two-color ordered-Ramsey for `(K₂, K₂)`. -/
theorem isOrderedRamsey₂_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsOrderedRamsey₂
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := by
  rw [isOrderedRamsey₂_top_iff_compl]
  intro G
  by_cases h01 : G.Adj 0 1
  · exact Or.inl ⟨OrderedCopy.ofStrictMono id strictMono_id fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v
      exacts [(huv rfl).elim, h01, h01.symm, (huv rfl).elim]⟩
  · exact Or.inr ⟨OrderedCopy.ofStrictMono id strictMono_id fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v
      exacts [(huv rfl).elim, ⟨by decide, h01⟩, ⟨by decide, fun h ↦ h01 h.symm⟩, (huv rfl).elim]⟩

/-- Negative witness on `Fin 2`: `⊥` on `Fin 2` fails `IsOrderedRamsey₂` for `(K₂, K₂)`. -/
theorem not_isOrderedRamsey₂_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsOrderedRamsey₂
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := fun h ↦
  (isOrderedRamsey₂_iff.mp h (fun _ ↦ 0)).elim
    (fun h₀ ↦ not_isOrderedContained_top_bot_fin_two (h₀.mono_right (EdgeLabeling.labelGraph_le _)))
    (fun h₁ ↦ not_isOrderedContained_top_bot_fin_two (h₁.mono_right (EdgeLabeling.labelGraph_le _)))

/-- Negative witness on `Fin 1`: `K₁` is not ordered-Ramsey for `K₂`. -/
theorem not_isOrderedRamsey_top_fin_one_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 1)).IsOrderedRamsey (⊤ : SimpleGraph (Fin 2)) := by
  rw [isOrderedRamsey_iff, isOrderedRamsey₂_top_iff_compl]; push Not
  refine ⟨⊥, fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩ <;>
    (have hcard := Fintype.card_le_of_injective f f.injective; simp at hcard)

/-- Negative witness on `Fin 2`: `⊥` on `Fin 2` is not ordered-Ramsey for `K₂`. -/
theorem not_isOrderedRamsey_bot_fin_two_top_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsOrderedRamsey (⊤ : SimpleGraph (Fin 2)) :=
  not_isOrderedRamsey₂_bot_fin_two

/-- Exact evaluation witness: `orderedRamseyNumber (⊤ : SimpleGraph (Fin 2)) = 2`. -/
theorem orderedRamseyNumber_top_fin_two :
    orderedRamseyNumber (⊤ : SimpleGraph (Fin 2)) = 2 :=
  le_antisymm (orderedRamseyNumber_le_iff.mpr isOrderedRamsey₂_top_fin_two)
    (Nat.succ_le_of_lt (lt_orderedRamseyNumber_iff.mpr not_isOrderedRamsey_top_fin_one_top_fin_two))

end OrderedRamseyBounds

end SimpleGraph
