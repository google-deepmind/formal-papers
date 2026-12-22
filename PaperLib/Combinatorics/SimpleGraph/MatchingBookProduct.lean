module

public import PaperLib.Combinatorics.SimpleGraph.MatchingBookEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.SimpleGraph.Sensitivity.BoxProduct
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Matching Book Thickness and Dispersability of Cartesian Box Products

This module develops maximum-degree, bipartiteness, and matching book thickness results for
Cartesian box products `G □ H` of simple graphs:

1. **Maximum degree, regularity, and non-bipartiteness of box products**:
   `SimpleGraph.maxDegree_boxProd_le`, `SimpleGraph.maxDegree_boxProd`,
   `SimpleGraph.IsRegularOfDegree.boxProd`, `SimpleGraph.not_isBipartite_boxProd_left`, and
   `SimpleGraph.not_isBipartite_boxProd_right`.
2. **Bernhart–Kainen–Overbay bipartite product construction**:
   `SimpleGraph.exists_isNoncrossingEdgeColoring_boxProd_of_isBipartite` and
   `SimpleGraph.matchingBookThickness_boxProd_le_of_isBipartite`, constructing a noncrossing
   `(k₁ + k₂)`-edge coloring of `G □ H` whenever `H` is bipartite via blockwise reversal of the
   spine ordering of `G` according to a `2`-coloring of `H`.
3. **Dispersability and near-dispersability product corollaries**:
   `SimpleGraph.IsDispersable.boxProd_of_isBipartite`,
   `SimpleGraph.IsDispersable.boxProd_of_isBipartite_left`,
   `SimpleGraph.IsDispersable.isDispersable_boxProd`,
   `SimpleGraph.IsNearlyDispersable.matchingBookThickness_boxProd_le_of_isBipartite`, and
   `SimpleGraph.IsRegularOfDegree.isNearlyDispersable_boxProd_of_isBipartite`.
4. **Cycle-product theorems and concrete witnesses**:
   `SimpleGraph.isBipartite_cycleGraph_of_even`,
   `SimpleGraph.isDispersable_cycleGraph_boxProd_of_even`,
   `SimpleGraph.isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even`,
   `SimpleGraph.isNearlyDispersable_cycleGraph_boxProd_of_even_of_odd`,
   `SimpleGraph.isDispersable_cycleGraph_four_boxProd_four`, and
   `SimpleGraph.isNearlyDispersable_cycleGraph_three_boxProd_four`.

## References

* Samuel S. Joslin, Paul C. Kainen, Shannon Overbay, *On dispersability of some products of
  cycles*, arXiv:2108.11839 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Maximum degree, regularity, and non-bipartiteness of box products -/

section DegreeAndBipartiteness

/-- The maximum degree of a Cartesian box product `G □ H` is at most `G.maxDegree + H.maxDegree`.
-/
theorem maxDegree_boxProd_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree ≤ G.maxDegree + H.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  rw [degree_boxProd]
  exact Nat.add_le_add (G.degree_le_maxDegree x.1) (H.degree_le_maxDegree x.2)

/-- For finite nonempty simple graphs `G` and `H`,
`(G □ H).maxDegree = G.maxDegree + H.maxDegree`. -/
theorem maxDegree_boxProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree = G.maxDegree + H.maxDegree := by
  refine le_antisymm (maxDegree_boxProd_le G H) ?_
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
  rw [hv, hw, ← degree_boxProd (G := G) (H := H) (v, w)]
  convert (G □ H).degree_le_maxDegree (v, w)

/-- The Cartesian box product of a `d₁`-regular and a `d₂`-regular locally finite graph is
`(d₁ + d₂)`-regular. -/
theorem IsRegularOfDegree.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G □ H).IsRegularOfDegree (d₁ + d₂) := by
  intro x
  rw [degree_boxProd, hG x.1, hH x.2]

/-- If `G` is not bipartite and `W` is nonempty, then `G □ H` is not bipartite. -/
theorem not_isBipartite_boxProd_left {V W : Type*} [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : ¬ G.IsBipartite) :
    ¬ (G □ H).IsBipartite := by
  intro hbip
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨col⟩ := hbip
  exact hG ⟨col.comp (G.boxProdLeft H w).toHom⟩

/-- If `H` is not bipartite and `V` is nonempty, then `G □ H` is not bipartite. -/
theorem not_isBipartite_boxProd_right {V W : Type*} [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : ¬ H.IsBipartite) :
    ¬ (G □ H).IsBipartite := by
  intro hbip
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨col⟩ := hbip
  exact hH ⟨col.comp (G.boxProdRight H v).toHom⟩

end DegreeAndBipartiteness

/-! ### Bernhart–Kainen–Overbay bipartite product construction -/

section BipartiteProductConstruction

private lemma finProdFinEquiv_lt_iff {m n : ℕ} (a b : Fin m × Fin n) :
    finProdFinEquiv a < finProdFinEquiv b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  change a.2.val + n * a.1.val < b.2.val + n * b.1.val ↔
    a.1.val < b.1.val ∨ (a.1 = b.1 ∧ a.2.val < b.2.val)
  constructor
  · intro hlt
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rw [h] at hlt
      omega
    · exfalso
      have hba : n * b.1.val + b.2.val < n * a.1.val + a.2.val := by
        calc
          n * b.1.val + b.2.val < n * b.1.val + n := Nat.add_lt_add_left b.2.isLt _
          _ = n * (b.1.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ n * a.1.val := Nat.mul_le_mul_left n h
          _ ≤ n * a.1.val + a.2.val := Nat.le_add_right _ _
      omega
  · rintro (h | ⟨h1, h2⟩)
    · calc
        a.2.val + n * a.1.val < n + n * a.1.val := Nat.add_lt_add_right a.2.isLt _
        _ = n * (a.1.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ n * b.1.val := Nat.mul_le_mul_left n h
        _ ≤ b.2.val + n * b.1.val := Nat.le_add_left _ _
    · rw [h1]
      exact Nat.add_lt_add_right h2 _

private def prodInnerEquiv {V W : Type*} [Fintype V] (col : W → Fin 2)
    (ωG : V ≃ Fin (Fintype.card V)) (w : W) : V ≃ Fin (Fintype.card V) :=
  if col w = 0 then ωG else ωG.trans Fin.revPerm

private lemma isNoncrossingEdgeColoring_prodInnerEquiv {V W β : Type*} [Fintype V]
    {G : SimpleGraph V} (col : W → Fin 2) {ωG : V ≃ Fin (Fintype.card V)}
    {cG : G.EdgeLabeling β} (hG : G.IsNoncrossingEdgeColoring ωG cG) (w : W) :
    G.IsNoncrossingEdgeColoring (prodInnerEquiv col ωG w) cG := by
  dsimp [prodInnerEquiv]
  split_ifs
  · exact hG
  · exact hG.comp_finRev

private def prodPairEquiv {V W : Type*} [Fintype V] [Fintype W] (col : W → Fin 2)
    (ωG : V ≃ Fin (Fintype.card V)) (ωH : W ≃ Fin (Fintype.card W)) :
    V × W ≃ Fin (Fintype.card W) × Fin (Fintype.card V) where
  toFun p := (ωH p.2, prodInnerEquiv col ωG p.2 p.1)
  invFun q := ((prodInnerEquiv col ωG (ωH.symm q.1)).symm q.2, ωH.symm q.1)
  left_inv p := by simp
  right_inv q := by simp

private def prodSpineEquiv {V W : Type*} [Fintype V] [Fintype W] (col : W → Fin 2)
    (ωG : V ≃ Fin (Fintype.card V)) (ωH : W ≃ Fin (Fintype.card W)) :
    V × W ≃ Fin (Fintype.card (V × W)) :=
  (prodPairEquiv col ωG ωH).trans
    (finProdFinEquiv.trans (finCongr (by rw [Fintype.card_prod, mul_comm])))

private lemma prodSpineEquiv_lt_iff {V W : Type*} [Fintype V] [Fintype W] (col : W → Fin 2)
    (ωG : V ≃ Fin (Fintype.card V)) (ωH : W ≃ Fin (Fintype.card W)) (x y : V × W) :
    prodSpineEquiv col ωG ωH x < prodSpineEquiv col ωG ωH y ↔
      ωH x.2 < ωH y.2 ∨
        (ωH x.2 = ωH y.2 ∧ prodInnerEquiv col ωG x.2 x.1 < prodInnerEquiv col ωG y.2 y.1) := by
  dsimp [prodSpineEquiv, prodPairEquiv]
  exact finProdFinEquiv_lt_iff
    (ωH x.2, prodInnerEquiv col ωG x.2 x.1)
    (ωH y.2, prodInnerEquiv col ωG y.2 y.1)

private lemma prodSpineEquiv_lt_of_lt {V W : Type*} [Fintype V] [Fintype W] (col : W → Fin 2)
    (ωG : V ≃ Fin (Fintype.card V)) (ωH : W ≃ Fin (Fintype.card W)) {x y : V × W}
    (h : ωH x.2 < ωH y.2) :
    prodSpineEquiv col ωG ωH x < prodSpineEquiv col ωG ωH y :=
  (prodSpineEquiv_lt_iff col ωG ωH x y).mpr (Or.inl h)

private lemma prodSpineEquiv_snd_lt_of_lt_of_ne {V W : Type*} [Fintype V] [Fintype W]
    (col : W → Fin 2) (ωG : V ≃ Fin (Fintype.card V)) (ωH : W ≃ Fin (Fintype.card W))
    {x y : V × W} (hlt : prodSpineEquiv col ωG ωH x < prodSpineEquiv col ωG ωH y)
    (hne : x.2 ≠ y.2) :
    ωH x.2 < ωH y.2 := by
  rcases (prodSpineEquiv_lt_iff col ωG ωH x y).mp hlt with h | ⟨heq, _⟩
  · exact h
  · exact absurd (ωH.injective heq) hne

private lemma prodSpineEquiv_lt_iff_of_snd_eq {V W : Type*} [Fintype V] [Fintype W]
    (col : W → Fin 2) (ωG : V ≃ Fin (Fintype.card V)) (ωH : W ≃ Fin (Fintype.card W))
    {u₁ u₂ : V} (w : W) :
    prodSpineEquiv col ωG ωH (u₁, w) < prodSpineEquiv col ωG ωH (u₂, w) ↔
      prodInnerEquiv col ωG w u₁ < prodInnerEquiv col ωG w u₂ := by
  rw [prodSpineEquiv_lt_iff]
  simp

private noncomputable def prodEdgeColoring {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k₁ k₂ : ℕ} (cG : G.EdgeLabeling (Fin k₁)) (cH : H.EdgeLabeling (Fin k₂)) :
    (G □ H).EdgeLabeling (Fin (k₁ + k₂)) := by
  classical
  exact fun e ↦
    if hG : e.val.map Prod.fst ∈ G.edgeSet then
      Fin.castAdd k₂ (cG ⟨e.val.map Prod.fst, hG⟩)
    else if hH : e.val.map Prod.snd ∈ H.edgeSet then
      Fin.natAdd k₁ (cH ⟨e.val.map Prod.snd, hH⟩)
    else
      False.elim (by
        obtain ⟨e_sym, he⟩ := e
        induction e_sym using Sym2.ind with | _ p q =>
        rw [mem_edgeSet, boxProd_adj] at he
        rcases he with ⟨hpq, _⟩ | ⟨hpq, _⟩
        · exact hG (by simpa [mem_edgeSet] using hpq)
        · exact hH (by simpa [mem_edgeSet] using hpq))

private lemma prodEdgeColoring_left {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k₁ k₂ : ℕ} (cG : G.EdgeLabeling (Fin k₁)) (cH : H.EdgeLabeling (Fin k₂))
    {e : (G □ H).edgeSet} {u₁ u₂ : V} {w : W} (h : G.Adj u₁ u₂)
    (he : e.val = s((u₁, w), (u₂, w))) :
    prodEdgeColoring cG cH e = Fin.castAdd k₂ (cG ⟨s(u₁, u₂), h⟩) := by
  classical
  dsimp [prodEdgeColoring]
  have hefst : e.val.map Prod.fst = s(u₁, u₂) := by
    rw [he, Sym2.map_mk]
  have hGmem : e.val.map Prod.fst ∈ G.edgeSet := by
    rw [hefst, mem_edgeSet]
    exact h
  split_ifs
  · congr 2
    exact Subtype.ext hefst

private lemma prodEdgeColoring_right {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k₁ k₂ : ℕ} (cG : G.EdgeLabeling (Fin k₁)) (cH : H.EdgeLabeling (Fin k₂))
    {e : (G □ H).edgeSet} {v : V} {w₁ w₂ : W} (h : H.Adj w₁ w₂)
    (he : e.val = s((v, w₁), (v, w₂))) :
    prodEdgeColoring cG cH e = Fin.natAdd k₁ (cH ⟨s(w₁, w₂), h⟩) := by
  classical
  dsimp [prodEdgeColoring]
  have hefst : e.val.map Prod.fst = s(v, v) := by
    rw [he, Sym2.map_mk]
  have hesnd : e.val.map Prod.snd = s(w₁, w₂) := by
    rw [he, Sym2.map_mk]
  have hHmem : e.val.map Prod.snd ∈ H.edgeSet := by
    rw [hesnd, mem_edgeSet]
    exact h
  split_ifs with hG
  · rw [hefst, mem_edgeSet] at hG
    exact False.elim (G.loopless.irrefl v hG)
  · congr 2
    exact Subtype.ext hesnd

private lemma fin_castAdd_ne_natAdd {k₁ k₂ : ℕ} (a : Fin k₁) (b : Fin k₂) :
    Fin.castAdd k₂ a ≠ Fin.natAdd k₁ b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma boxProd_edge_cases {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : (G □ H).edgeSet) :
    (∃ u₁ u₂ w, G.Adj u₁ u₂ ∧ e.val = s((u₁, w), (u₂, w))) ∨
      (∃ v w₁ w₂, H.Adj w₁ w₂ ∧ e.val = s((v, w₁), (v, w₂))) := by
  obtain ⟨e_sym, he⟩ := e
  induction e_sym using Sym2.ind with | _ p q =>
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  rw [mem_edgeSet, boxProd_adj] at he
  rcases he with ⟨hpq, rfl⟩ | ⟨hpq, rfl⟩
  · exact Or.inl ⟨p1, q1, p2, hpq, rfl⟩
  · exact Or.inr ⟨p1, p2, q2, hpq, rfl⟩

private lemma isProperEdgeColoring_prodEdgeColoring {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k₁ k₂ : ℕ} {cG : G.EdgeLabeling (Fin k₁)}
    {cH : H.EdgeLabeling (Fin k₂)} (hcG : G.IsProperEdgeColoring cG)
    (hcH : H.IsProperEdgeColoring cH) :
    (G □ H).IsProperEdgeColoring (prodEdgeColoring cG cH) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  rintro ⟨p1, p2⟩ ⟨x1, y1⟩ ⟨x2, y2⟩ h₁ h₂ hcol
  rcases boxProd_adj.mp h₁ with ⟨hq₁, hpw₁⟩ | ⟨hq₁, hpu₁⟩ <;>
    rcases boxProd_adj.mp h₂ with ⟨hq₂, hpw₂⟩ | ⟨hq₂, hpu₂⟩
  · dsimp only at hq₁ hpw₁ hq₂ hpw₂
    subst hpw₁ hpw₂
    rw [prodEdgeColoring_left cG cH hq₁ rfl, prodEdgeColoring_left cG cH hq₂ rfl] at hcol
    have hGcol := Fin.castAdd_inj.mp hcol
    have hqeq := (isProperEdgeColoring_iff_forall_adj.mp hcG) p1 x1 x2 hq₁ hq₂ hGcol
    exact Prod.ext hqeq rfl
  · dsimp only at hq₁ hpw₁ hq₂ hpu₂
    subst hpw₁ hpu₂
    rw [prodEdgeColoring_left cG cH hq₁ rfl, prodEdgeColoring_right cG cH hq₂ rfl] at hcol
    exact False.elim (fin_castAdd_ne_natAdd _ _ hcol)
  · dsimp only at hq₁ hpu₁ hq₂ hpw₂
    subst hpu₁ hpw₂
    rw [prodEdgeColoring_right cG cH hq₁ rfl, prodEdgeColoring_left cG cH hq₂ rfl] at hcol
    exact False.elim (fin_castAdd_ne_natAdd _ _ hcol.symm)
  · dsimp only at hq₁ hpu₁ hq₂ hpu₂
    subst hpu₁ hpu₂
    rw [prodEdgeColoring_right cG cH hq₁ rfl, prodEdgeColoring_right cG cH hq₂ rfl] at hcol
    have hHcol := (Fin.natAdd_inj k₁).mp hcol
    have hqeq := (isProperEdgeColoring_iff_forall_adj.mp hcH) p2 y1 y2 hq₁ hq₂ hHcol
    exact Prod.ext rfl hqeq

private lemma not_isChordCrossing_left_left {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {k₁ : ℕ} (col : W → Fin 2)
    {ωG : V ≃ Fin (Fintype.card V)} (ωH : W ≃ Fin (Fintype.card W))
    {cG : G.EdgeLabeling (Fin k₁)}
    (hG : G.IsNoncrossingEdgeColoring ωG cG)
    {u₁ v₁ u₂ v₂ : V} {w₁ w₂ : W} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hcol : cG ⟨s(u₁, v₁), h₁⟩ = cG ⟨s(u₂, v₂), h₂⟩) :
    ¬ IsChordCrossing (prodSpineEquiv col ωG ωH)
        s((u₁, w₁), (v₁, w₁)) s((u₂, w₂), (v₂, w₂)) := by
  intro hcross
  let ω := prodSpineEquiv col ωG ωH
  by_cases hw : w₁ = w₂
  · subst hw
    have hnc := isNoncrossingEdgeColoring_prodInnerEquiv col hG w₁
    have hcrossG : IsChordCrossing (prodInnerEquiv col ωG w₁) s(u₁, v₁) s(u₂, v₂) := by
      rw [isChordCrossing_iff] at hcross ⊢
      have hmono : ∀ a b : V,
          (prodInnerEquiv col ωG w₁ a < prodInnerEquiv col ωG w₁ b) ↔ ω (a, w₁) < ω (b, w₁) :=
        fun a b ↦ (prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH w₁).symm
      have hle_iff : ∀ a b : V,
          (prodInnerEquiv col ωG w₁ a ≤ prodInnerEquiv col ωG w₁ b) ↔ ω (a, w₁) ≤ ω (b, w₁) :=
        fun a b ↦ by
          rw [← not_lt, ← not_lt, hmono b a]
      have hch_lt : ∀ a₁ b₁ a₂ b₂ : V,
          (chordLo ω s((a₁, w₁), (b₁, w₁)) < chordLo ω s((a₂, w₁), (b₂, w₁)) ∧
           chordLo ω s((a₂, w₁), (b₂, w₁)) < chordHi ω s((a₁, w₁), (b₁, w₁)) ∧
           chordHi ω s((a₁, w₁), (b₁, w₁)) < chordHi ω s((a₂, w₁), (b₂, w₁))) →
          chordLo (prodInnerEquiv col ωG w₁) s(a₁, b₁) <
            chordLo (prodInnerEquiv col ωG w₁) s(a₂, b₂) ∧
          chordLo (prodInnerEquiv col ωG w₁) s(a₂, b₂) <
            chordHi (prodInnerEquiv col ωG w₁) s(a₁, b₁) ∧
          chordHi (prodInnerEquiv col ωG w₁) s(a₁, b₁) <
            chordHi (prodInnerEquiv col ωG w₁) s(a₂, b₂) := by
        intro a₁ b₁ a₂ b₂ ⟨c1, c2, c3⟩
        simp only [chordLo_mk, chordHi_mk] at c1 c2 c3 ⊢
        rcases le_total (prodInnerEquiv col ωG w₁ a₁) (prodInnerEquiv col ωG w₁ b₁)
            with h1 | h1 <;>
          rcases le_total (prodInnerEquiv col ωG w₁ a₂) (prodInnerEquiv col ωG w₁ b₂)
            with h2 | h2
        · have h1' := (hle_iff a₁ b₁).mp h1
          have h2' := (hle_iff a₂ b₂).mp h2
          rw [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2]
          simp only [min_eq_left h1', min_eq_left h2',
            max_eq_right h1', max_eq_right h2'] at c1 c2 c3
          exact ⟨(hmono _ _).mpr c1, (hmono _ _).mpr c2, (hmono _ _).mpr c3⟩
        · have h1' := (hle_iff a₁ b₁).mp h1
          have h2' := (hle_iff b₂ a₂).mp h2
          rw [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2]
          simp only [min_eq_left h1', min_eq_right h2',
            max_eq_right h1', max_eq_left h2'] at c1 c2 c3
          exact ⟨(hmono _ _).mpr c1, (hmono _ _).mpr c2, (hmono _ _).mpr c3⟩
        · have h1' := (hle_iff b₁ a₁).mp h1
          have h2' := (hle_iff a₂ b₂).mp h2
          rw [min_eq_right h1, min_eq_left h2, max_eq_left h1, max_eq_right h2]
          simp only [min_eq_right h1', min_eq_left h2',
            max_eq_left h1', max_eq_right h2'] at c1 c2 c3
          exact ⟨(hmono _ _).mpr c1, (hmono _ _).mpr c2, (hmono _ _).mpr c3⟩
        · have h1' := (hle_iff b₁ a₁).mp h1
          have h2' := (hle_iff b₂ a₂).mp h2
          rw [min_eq_right h1, min_eq_right h2, max_eq_left h1, max_eq_left h2]
          simp only [min_eq_right h1', min_eq_right h2',
            max_eq_left h1', max_eq_left h2'] at c1 c2 c3
          exact ⟨(hmono _ _).mpr c1, (hmono _ _).mpr c2, (hmono _ _).mpr c3⟩
      rcases hcross with h | h
      · exact Or.inl (hch_lt u₁ v₁ u₂ v₂ h)
      · exact Or.inr (hch_lt u₂ v₂ u₁ v₁ h)
    exact hnc.ne_of_isChordCrossing (e₁ := ⟨s(u₁, v₁), h₁⟩) (e₂ := ⟨s(u₂, v₂), h₂⟩) hcrossG hcol
  · have hsep : ∀ {x₁ y₁ x₂ y₂ : V} {a b : W}, ωH a < ωH b →
        chordHi ω s((x₁, a), (y₁, a)) < chordLo ω s((x₂, b), (y₂, b)) := by
      intro x₁ y₁ x₂ y₂ a b hab
      simp only [chordHi_mk, chordLo_mk]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨prodSpineEquiv_lt_of_lt col ωG ωH hab, prodSpineEquiv_lt_of_lt col ωG ωH hab⟩,
        ⟨prodSpineEquiv_lt_of_lt col ωG ωH hab, prodSpineEquiv_lt_of_lt col ωG ωH hab⟩⟩
    rcases lt_or_gt_of_ne (ωH.injective.ne hw) with hlt | hgt
    · have hsep' := hsep (x₁ := u₁) (y₁ := v₁) (x₂ := u₂) (y₂ := v₂) hlt
      rw [isChordCrossing_iff] at hcross
      rcases hcross with ⟨_, h23, _⟩ | ⟨h12, h23, h34⟩
      · exact h23.not_gt hsep'
      · exact ((h12.trans h23).trans h34).not_gt hsep'
    · have hsep' := hsep (x₁ := u₂) (y₁ := v₂) (x₂ := u₁) (y₂ := v₁) hgt
      rw [isChordCrossing_iff] at hcross
      rcases hcross with ⟨h12, h23, h34⟩ | ⟨_, h23, _⟩
      · exact ((h12.trans h23).trans h34).not_gt hsep'
      · exact h23.not_gt hsep'

private lemma not_isChordCrossing_right_same_edge {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} (col : H.Coloring (Fin 2))
    (ωG : V ≃ Fin (Fintype.card V)) (ωH : W ≃ Fin (Fintype.card W))
    {v₁ v₂ : V} {a b : W} (hab : H.Adj a b) :
    ¬ IsChordCrossing (prodSpineEquiv col ωG ωH)
        s((v₁, a), (v₁, b)) s((v₂, a), (v₂, b)) := by
  intro hcross
  let ω := prodSpineEquiv col ωG ωH
  have hne_v : v₁ ≠ v₂ := by
    intro heq
    subst heq
    exact isChordCrossing_irrefl ω _ hcross
  have hne_ωG : ωG v₁ ≠ ωG v₂ := ωG.injective.ne hne_v
  have hcol_ne : col a ≠ col b := col.valid hab
  have hpair : ∀ {x y : W}, H.Adj x y → ωH x < ωH y →
      (∀ z : V, chordLo ω s((z, x), (z, y)) = ω (z, x) ∧
        chordHi ω s((z, x), (z, y)) = ω (z, y)) ∧
      ((ω (v₁, x) < ω (v₂, x) ∧ ω (v₂, y) < ω (v₁, y)) ∨
        (ω (v₂, x) < ω (v₁, x) ∧ ω (v₁, y) < ω (v₂, y))) := by
    intro x y hxy hlt
    have hlohi : ∀ z : V, chordLo ω s((z, x), (z, y)) = ω (z, x) ∧
        chordHi ω s((z, x), (z, y)) = ω (z, y) := by
      intro z
      have hz : ω (z, x) < ω (z, y) := prodSpineEquiv_lt_of_lt col ωG ωH hlt
      simp [chordLo_mk, chordHi_mk, min_eq_left hz.le, max_eq_right hz.le]
    refine ⟨hlohi, ?_⟩
    have hxy_col : col x ≠ col y := col.valid hxy
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hx01 : col x = 0 ∨ col x = 1 := hfin2 (col x)
    have hy01 : col y = 0 ∨ col y = 1 := hfin2 (col y)
    rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
    · exact absurd (hx0.trans hy0.symm) hxy_col
    · have hinner_x : ∀ z, prodInnerEquiv col ωG x z = ωG z := fun z ↦ by
        simp [prodInnerEquiv, hx0]
      have hinner_y : ∀ z, prodInnerEquiv col ωG y z = (ωG z).rev := fun z ↦ by
        simp [prodInnerEquiv, hy1]
      rcases lt_or_gt_of_ne hne_ωG with h12 | h21
      · left
        refine ⟨(prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH x).mpr ?_,
          (prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH y).mpr ?_⟩
        · simp [hinner_x, h12]
        · simp [hinner_y, Fin.rev_lt_rev.mpr h12]
      · right
        refine ⟨(prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH x).mpr ?_,
          (prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH y).mpr ?_⟩
        · simp [hinner_x, h21]
        · simp [hinner_y, Fin.rev_lt_rev.mpr h21]
    · have hinner_x : ∀ z, prodInnerEquiv col ωG x z = (ωG z).rev := fun z ↦ by
        simp [prodInnerEquiv, hx1]
      have hinner_y : ∀ z, prodInnerEquiv col ωG y z = ωG z := fun z ↦ by
        simp [prodInnerEquiv, hy0]
      rcases lt_or_gt_of_ne hne_ωG with h12 | h21
      · right
        refine ⟨(prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH x).mpr ?_,
          (prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH y).mpr ?_⟩
        · simp [hinner_x, Fin.rev_lt_rev.mpr h12]
        · simp [hinner_y, h12]
      · left
        refine ⟨(prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH x).mpr ?_,
          (prodSpineEquiv_lt_iff_of_snd_eq col ωG ωH y).mpr ?_⟩
        · simp [hinner_x, Fin.rev_lt_rev.mpr h21]
        · simp [hinner_y, h21]
    · exact absurd (hx1.trans hy1.symm) hxy_col
  have hnest : ∀ {x y : W}, H.Adj x y → ωH x < ωH y →
      ¬ IsChordCrossing ω s((v₁, x), (v₁, y)) s((v₂, x), (v₂, y)) := by
    intro x y hxy hlt hc
    obtain ⟨hlohi, hord⟩ := hpair hxy hlt
    rw [isChordCrossing_iff] at hc
    rw [(hlohi v₁).1, (hlohi v₁).2, (hlohi v₂).1, (hlohi v₂).2] at hc
    rcases hord with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hc with ⟨_, _, hcontra⟩ | ⟨hcontra, _, _⟩
      · exact (hb.trans hcontra).false
      · exact (ha.trans hcontra).false
    · rcases hc with ⟨hcontra, _, _⟩ | ⟨_, _, hcontra⟩
      · exact (ha.trans hcontra).false
      · exact (hb.trans hcontra).false
  rcases lt_or_gt_of_ne (ωH.injective.ne (H.ne_of_adj hab)) with hlt | hgt
  · exact hnest hab hlt hcross
  · have hcross' : IsChordCrossing ω s((v₁, b), (v₁, a)) s((v₂, b), (v₂, a)) := by
      simpa [Sym2.eq_swap] using hcross
    exact hnest hab.symm hgt hcross'

private lemma isNoncrossingEdgeColoring_prod {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k₁ k₂ : ℕ}
    {ωG : V ≃ Fin (Fintype.card V)} {cG : G.EdgeLabeling (Fin k₁)}
    {ωH : W ≃ Fin (Fintype.card W)} {cH : H.EdgeLabeling (Fin k₂)}
    (hG : G.IsNoncrossingEdgeColoring ωG cG) (hH : H.IsNoncrossingEdgeColoring ωH cH)
    (col : H.Coloring (Fin 2)) :
    (G □ H).IsNoncrossingEdgeColoring
      (prodSpineEquiv col ωG ωH) (prodEdgeColoring cG cH) := by
  let ω := prodSpineEquiv col ωG ωH
  rw [isNoncrossingEdgeColoring_iff]
  refine ⟨isProperEdgeColoring_prodEdgeColoring hG.isProperEdgeColoring hH.isProperEdgeColoring,
    fun e₁ e₂ hcross hcol ↦ ?_⟩
  rcases boxProd_edge_cases e₁ with ⟨u₁, v₁, w₁, h₁, he₁⟩ | ⟨v₁, a₁, b₁, h₁, he₁⟩ <;>
    rcases boxProd_edge_cases e₂ with ⟨u₂, v₂, w₂, h₂, he₂⟩ | ⟨v₂, a₂, b₂, h₂, he₂⟩
  · have hc₁ := prodEdgeColoring_left cG cH h₁ he₁
    have hc₂ := prodEdgeColoring_left cG cH h₂ he₂
    rw [hc₁, hc₂] at hcol
    have hGcol := Fin.castAdd_inj.mp hcol
    rw [he₁, he₂] at hcross
    exact not_isChordCrossing_left_left col ωH hG h₁ h₂ hGcol hcross
  · have hc₁ := prodEdgeColoring_left cG cH h₁ he₁
    have hc₂ := prodEdgeColoring_right cG cH h₂ he₂
    rw [hc₁, hc₂] at hcol
    exact fin_castAdd_ne_natAdd _ _ hcol
  · have hc₁ := prodEdgeColoring_right cG cH h₁ he₁
    have hc₂ := prodEdgeColoring_left cG cH h₂ he₂
    rw [hc₁, hc₂] at hcol
    exact fin_castAdd_ne_natAdd _ _ hcol.symm
  · have hc₁ := prodEdgeColoring_right cG cH h₁ he₁
    have hc₂ := prodEdgeColoring_right cG cH h₂ he₂
    rw [hc₁, hc₂] at hcol
    have hHcol := (Fin.natAdd_inj k₁).mp hcol
    by_cases hsame : s(a₁, b₁) = s(a₂, b₂)
    · rw [Sym2.eq_iff] at hsame
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [he₁, he₂] at hcross
        exact not_isChordCrossing_right_same_edge col ωG ωH h₁ hcross
      · have hcross' :
            IsChordCrossing ω s((v₁, a₁), (v₁, b₁)) s((v₂, a₁), (v₂, b₁)) := by
          rw [he₁, he₂] at hcross
          simpa [Sym2.eq_swap] using hcross
        exact not_isChordCrossing_right_same_edge col ωG ωH h₁ hcross'
    · have hprop := isProperEdgeColoring_iff_forall_adj.mp hH.isProperEdgeColoring
      have hswap : ∀ {x y : W} (hxy : H.Adj x y) (hyx : H.Adj y x),
          cH ⟨s(x, y), hxy⟩ = cH ⟨s(y, x), hyx⟩ := fun _ _ ↦ by
        congr 1
        exact Subtype.ext Sym2.eq_swap
      have hdisj : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; subst heq
          have hb := hprop a₁ b₁ b₂ h₁ h₂ hHcol
          exact hsame (by rw [hb])
        · intro heq; subst heq
          have h2' : cH ⟨s(a₁, a₂), h₂.symm⟩ = cH ⟨s(a₁, b₁), h₁⟩ :=
            (hswap h₂ h₂.symm).symm.trans hHcol.symm
          have hb := hprop a₁ a₂ b₁ h₂.symm h₁ h2'
          exact hsame (by rw [hb, Sym2.eq_swap])
        · intro heq; subst heq
          have h1' : cH ⟨s(b₁, a₁), h₁.symm⟩ = cH ⟨s(b₁, b₂), h₂⟩ :=
            (hswap h₁ h₁.symm).symm.trans hHcol
          have ha := hprop b₁ a₁ b₂ h₁.symm h₂ h1'
          exact hsame (by rw [ha, Sym2.eq_swap])
        · intro heq; subst heq
          have h1' : cH ⟨s(b₁, a₁), h₁.symm⟩ = cH ⟨s(b₁, a₂), h₂.symm⟩ :=
            ((hswap h₁ h₁.symm).symm.trans hHcol).trans (hswap h₂ h₂.symm)
          have ha := hprop b₁ a₁ a₂ h₁.symm h₂.symm h1'
          exact hsame (by rw [ha])
      have hcrossH : IsChordCrossing ωH s(a₁, b₁) s(a₂, b₂) := by
        have hrepr : ∀ {v : V} {a b : W}, H.Adj a b →
            ∃ lo hi : W, s(a, b) = s(lo, hi) ∧
              chordLo ω s((v, a), (v, b)) = ω (v, lo) ∧
              chordHi ω s((v, a), (v, b)) = ω (v, hi) ∧
              chordLo ωH s(a, b) = ωH lo ∧
              chordHi ωH s(a, b) = ωH hi := by
          intro v a b hab
          rcases lt_or_gt_of_ne (ωH.injective.ne (H.ne_of_adj hab)) with hlt | hgt
          · have hω : ω (v, a) < ω (v, b) := prodSpineEquiv_lt_of_lt col ωG ωH hlt
            exact ⟨a, b, rfl, by simp [chordLo_mk, min_eq_left hω.le],
              by simp [chordHi_mk, max_eq_right hω.le],
              by simp [chordLo_mk, min_eq_left hlt.le],
              by simp [chordHi_mk, max_eq_right hlt.le]⟩
          · have hω : ω (v, b) < ω (v, a) := prodSpineEquiv_lt_of_lt col ωG ωH hgt
            exact ⟨b, a, Sym2.eq_swap, by simp [chordLo_mk, min_eq_right hω.le],
              by simp [chordHi_mk, max_eq_left hω.le],
              by simp [chordLo_mk, min_eq_right hgt.le],
              by simp [chordHi_mk, max_eq_left hgt.le]⟩
        obtain ⟨l₁, r₁, hl₁, hlo₁, hhi₁, hHlo₁, hHhi₁⟩ := hrepr (v := v₁) h₁
        obtain ⟨l₂, r₂, hl₂, hlo₂, hhi₂, hHlo₂, hHhi₂⟩ := hrepr (v := v₂) h₂
        have hdisj_of : ∀ {x y : W}, x ∈ s(a₁, b₁) → y ∈ s(a₂, b₂) → x ≠ y := by
          intro x y hx hy
          rw [Sym2.mem_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hdisj.1
          · exact hdisj.2.1
          · exact hdisj.2.2.1
          · exact hdisj.2.2.2
        have mem₁ : l₁ ∈ s(a₁, b₁) ∧ r₁ ∈ s(a₁, b₁) := by
          rw [hl₁]; simp
        have mem₂ : l₂ ∈ s(a₂, b₂) ∧ r₂ ∈ s(a₂, b₂) := by
          rw [hl₂]; simp
        have hl1_ne : l₁ ≠ l₂ ∧ l₁ ≠ r₂ ∧ r₁ ≠ l₂ ∧ r₁ ≠ r₂ :=
          ⟨hdisj_of mem₁.1 mem₂.1, hdisj_of mem₁.1 mem₂.2,
           hdisj_of mem₁.2 mem₂.1, hdisj_of mem₁.2 mem₂.2⟩
        rw [he₁, he₂, isChordCrossing_iff, hlo₁, hhi₁, hlo₂, hhi₂] at hcross
        rw [isChordCrossing_iff, hHlo₁, hHhi₁, hHlo₂, hHhi₂]
        rcases hcross with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact Or.inl
            ⟨prodSpineEquiv_snd_lt_of_lt_of_ne col ωG ωH c1 hl1_ne.1,
             prodSpineEquiv_snd_lt_of_lt_of_ne col ωG ωH c2 hl1_ne.2.2.1.symm,
             prodSpineEquiv_snd_lt_of_lt_of_ne col ωG ωH c3 hl1_ne.2.2.2⟩
        · exact Or.inr
            ⟨prodSpineEquiv_snd_lt_of_lt_of_ne col ωG ωH c1 hl1_ne.1.symm,
             prodSpineEquiv_snd_lt_of_lt_of_ne col ωG ωH c2 hl1_ne.2.1,
             prodSpineEquiv_snd_lt_of_lt_of_ne col ωG ωH c3 hl1_ne.2.2.2.symm⟩
      exact hH.ne_of_isChordCrossing (e₁ := ⟨s(a₁, b₁), h₁⟩) (e₂ := ⟨s(a₂, b₂), h₂⟩) hcrossH hHcol

/-- **Bernhart–Kainen–Overbay bipartite product construction**: if `G` and `H` admit noncrossing
edge colorings with `k₁` and `k₂` colors and `H` is bipartite, then `G □ H` admits a noncrossing
edge coloring with `k₁ + k₂` colors. -/
theorem exists_isNoncrossingEdgeColoring_boxProd_of_isBipartite {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {k₁ k₂ : ℕ}
    {ωG : V ≃ Fin (Fintype.card V)} {cG : G.EdgeLabeling (Fin k₁)}
    {ωH : W ≃ Fin (Fintype.card W)} {cH : H.EdgeLabeling (Fin k₂)}
    (hG : G.IsNoncrossingEdgeColoring ωG cG) (hH : H.IsNoncrossingEdgeColoring ωH cH)
    (hbip : H.IsBipartite) :
    ∃ (ω : V × W ≃ Fin (Fintype.card (V × W)))
      (c : (G □ H).EdgeLabeling (Fin (k₁ + k₂))),
      (G □ H).IsNoncrossingEdgeColoring ω c := by
  obtain ⟨col⟩ := hbip
  exact ⟨prodSpineEquiv col ωG ωH, prodEdgeColoring cG cH,
    isNoncrossingEdgeColoring_prod hG hH col⟩

/-- If `H` is bipartite, then the matching book thickness of `G □ H` is at most
`G.matchingBookThickness + H.matchingBookThickness`. -/
theorem matchingBookThickness_boxProd_le_of_isBipartite {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hbip : H.IsBipartite) :
    (G □ H).matchingBookThickness ≤ G.matchingBookThickness + H.matchingBookThickness := by
  obtain ⟨ωG, cG, hcG⟩ := G.exists_isMatchingBookEmbedding_matchingBookThickness
  obtain ⟨ωH, cH, hcH⟩ := H.exists_isMatchingBookEmbedding_matchingBookThickness
  obtain ⟨ω, c, hc⟩ := exists_isNoncrossingEdgeColoring_boxProd_of_isBipartite
    hcG.isNoncrossing hcH.isNoncrossing hbip
  exact matchingBookThickness_le_of_isNoncrossingEdgeColoring hc

end BipartiteProductConstruction

/-! ### Dispersability and near dispersability of Cartesian box products -/

section DispersabilityProduct

/-- If `G` and `H` are dispersable and `H` is bipartite, then `G □ H` is dispersable. -/
theorem IsDispersable.boxProd_of_isBipartite {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hG : G.IsDispersable) (hH : H.IsDispersable) (hbip : H.IsBipartite) :
    (G □ H).IsDispersable := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have : IsEmpty (V × W) := ⟨fun x ↦ hV.false x.1⟩
    have hbot : (G □ H) = ⊥ := eq_bot_iff_forall_not_adj.mpr fun x ↦ isEmptyElim x
    rw [isDispersable_iff, maxDegree_of_subsingleton, hbot, matchingBookThickness_bot]
  | inr =>
    cases isEmpty_or_nonempty W with
    | inl hW =>
      have : IsEmpty (V × W) := ⟨fun x ↦ hW.false x.2⟩
      have hbot : (G □ H) = ⊥ := eq_bot_iff_forall_not_adj.mpr fun x ↦ isEmptyElim x
      rw [isDispersable_iff, maxDegree_of_subsingleton, hbot, matchingBookThickness_bot]
    | inr =>
      have hub := matchingBookThickness_boxProd_le_of_isBipartite (G := G) (H := H) hbip
      rw [isDispersable_iff.mp hG, isDispersable_iff.mp hH, ← maxDegree_boxProd G H] at hub
      rw [isDispersable_iff]
      exact le_antisymm hub (G □ H).maxDegree_le_matchingBookThickness

/-- If `G` and `H` are dispersable and `G` is bipartite, then `G □ H` is dispersable. -/
theorem IsDispersable.boxProd_of_isBipartite_left {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hG : G.IsDispersable) (hH : H.IsDispersable) (hbip : G.IsBipartite) :
    (G □ H).IsDispersable := by
  classical
  exact ((boxProdComm G H).isDispersable_iff).mpr (hH.boxProd_of_isBipartite hG hbip)

/-- The class of finite bipartite dispersable graphs is closed under Cartesian box products: if
`G` and `H` are bipartite and dispersable, then `G □ H` is both bipartite and dispersable. -/
theorem IsDispersable.isDispersable_boxProd {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hG : G.IsDispersable) (hH : H.IsDispersable)
    (hbG : G.IsBipartite) (hbH : H.IsBipartite) :
    (G □ H).IsBipartite ∧ (G □ H).IsDispersable :=
  ⟨hbG.boxProd hbH, hG.boxProd_of_isBipartite hH hbH⟩

/-- If `G` is nearly dispersable and `H` is bipartite and dispersable, then
`mbt(G □ H) ≤ Δ(G □ H) + 1`. -/
theorem IsNearlyDispersable.matchingBookThickness_boxProd_le_of_isBipartite
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hG : G.IsNearlyDispersable) (hH : H.IsDispersable) (hbip : H.IsBipartite) :
    (G □ H).matchingBookThickness ≤ (G □ H).maxDegree + 1 := by
  have hle := SimpleGraph.matchingBookThickness_boxProd_le_of_isBipartite (G := G) (H := H) hbip
  rw [isNearlyDispersable_iff.mp hG, isDispersable_iff.mp hH] at hle
  rw [maxDegree_boxProd G H]
  omega

/-- If `G` is non-bipartite, regular, and nearly dispersable, and `H` is bipartite, regular, and
dispersable, then `G □ H` is nearly dispersable. -/
theorem IsRegularOfDegree.isNearlyDispersable_boxProd_of_isBipartite
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] {d₁ d₂ : ℕ}
    (hregG : G.IsRegularOfDegree d₁) (hregH : H.IsRegularOfDegree d₂)
    (hnbG : ¬ G.IsBipartite) (hG : G.IsNearlyDispersable)
    (hH : H.IsDispersable) (hbip : H.IsBipartite) :
    (G □ H).IsNearlyDispersable := by
  have hub := hG.matchingBookThickness_boxProd_le_of_isBipartite hH hbip
  have hlb := IsRegularOfDegree.maxDegree_add_one_le_matchingBookThickness (G := G □ H)
    (fun x ↦ by rw [degree_boxProd, hregG x.1, hregH x.2])
    (not_isBipartite_boxProd_left hnbG)
  rw [isNearlyDispersable_iff]
  exact le_antisymm hub hlb

end DispersabilityProduct

/-! ### Cycle-graph Cartesian products and concrete witnesses -/

section CycleProducts

private lemma isRegularOfDegree_cycleGraph_two : (cycleGraph 2).IsRegularOfDegree 1 := by
  intro v
  fin_cases v <;> decide

private lemma isRegularOfDegree_cycleGraph_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).IsRegularOfDegree 2 := by
  intro v
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma not_isBipartite_cycleGraph_of_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    ¬ (cycleGraph k).IsBipartite := by
  intro hbip
  have hle : (cycleGraph k).chromaticNumber ≤ 2 :=
    chromaticNumber_le_two_iff_isBipartite.mpr hbip
  have h3 : (cycleGraph k).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd k (by omega) ho
  rw [h3] at hle
  exact absurd hle (by decide)

/-- Every cycle graph `cycleGraph n` of even length `n` is bipartite. -/
theorem isBipartite_cycleGraph_of_even {n : ℕ} (he : Even n) : (cycleGraph n).IsBipartite :=
  IsBipartite.cycleGraph_of_even he

/-- The Cartesian box product `cycleGraph m □ cycleGraph n` of two even cycles of length at least
`2` is dispersable. -/
theorem isDispersable_cycleGraph_boxProd_of_even {m n : ℕ} (hm : 2 ≤ m) (hem : Even m)
    (hn : 2 ≤ n) (hen : Even n) [DecidableRel (cycleGraph m □ cycleGraph n).Adj] :
    (cycleGraph m □ cycleGraph n).IsDispersable :=
  (isDispersable_cycleGraph_of_even hm hem).boxProd_of_isBipartite
    (isDispersable_cycleGraph_of_even hn hen) (isBipartite_cycleGraph_of_even hen)

/-- The Cartesian box product `cycleGraph m □ cycleGraph n` of an odd cycle (`m ≥ 3`) and an even
cycle (`n ≥ 2`) is nearly dispersable (Kainen 2011). -/
theorem isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even {m n : ℕ} (hm : 3 ≤ m)
    (hom : Odd m) (hn : 2 ≤ n) (hen : Even n)
    [DecidableRel (cycleGraph m □ cycleGraph n).Adj] :
    (cycleGraph m □ cycleGraph n).IsNearlyDispersable := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hregG := isRegularOfDegree_cycleGraph_of_three_le hm
  have hnbG := not_isBipartite_cycleGraph_of_odd hm hom
  have hG := isNearlyDispersable_cycleGraph_of_odd hm hom
  have hH := isDispersable_cycleGraph_of_even hn hen
  have hbip := isBipartite_cycleGraph_of_even hen
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact hregG.isNearlyDispersable_boxProd_of_isBipartite
      isRegularOfDegree_cycleGraph_two hnbG hG hH hbip
  · exact hregG.isNearlyDispersable_boxProd_of_isBipartite
      (isRegularOfDegree_cycleGraph_of_three_le hn3) hnbG hG hH hbip

/-- The Cartesian box product `cycleGraph m □ cycleGraph n` of an even cycle (`m ≥ 2`) and an
odd cycle (`n ≥ 3`) is nearly dispersable (Kainen 2011). -/
theorem isNearlyDispersable_cycleGraph_boxProd_of_even_of_odd {m n : ℕ} (hm : 2 ≤ m)
    (hem : Even m) (hn : 3 ≤ n) (hon : Odd n)
    [DecidableRel (cycleGraph m □ cycleGraph n).Adj] :
    (cycleGraph m □ cycleGraph n).IsNearlyDispersable := by
  classical
  exact ((boxProdComm (cycleGraph m) (cycleGraph n)).isNearlyDispersable_iff).mpr
    (isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even hn hon hm hem)

/-- Non-vacuity witness: the torus grid `cycleGraph 4 □ cycleGraph 4` is dispersable. -/
theorem isDispersable_cycleGraph_four_boxProd_four
    [DecidableRel (cycleGraph 4 □ cycleGraph 4).Adj] :
    (cycleGraph 4 □ cycleGraph 4).IsDispersable :=
  isDispersable_cycleGraph_boxProd_of_even (by omega) ⟨2, rfl⟩ (by omega) ⟨2, rfl⟩

/-- Sharpness witness: the odd-even torus grid `cycleGraph 3 □ cycleGraph 4` is nearly
dispersable. -/
theorem isNearlyDispersable_cycleGraph_three_boxProd_four
    [DecidableRel (cycleGraph 3 □ cycleGraph 4).Adj] :
    (cycleGraph 3 □ cycleGraph 4).IsNearlyDispersable :=
  isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even
    (le_refl 3) ⟨1, rfl⟩ (by omega) ⟨2, rfl⟩

end CycleProducts

end SimpleGraph
