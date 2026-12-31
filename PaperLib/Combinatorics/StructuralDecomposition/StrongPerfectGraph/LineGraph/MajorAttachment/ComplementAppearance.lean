/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33LineGraphComplement
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33Model
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.AddTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.FinCases

/-!
# Appearances in the complement

The complement of the line graph of `K₃,₃` is again the line graph of `K₃,₃`. This file uses this
for a part of `K₃,₃` in the graph `H` of statement 6.1. Let `r` and `c` be three vertices each of
`H`, the rows and the columns, such that `H` has the edges `r i c j` for some of the nine cells `(i,
j)`. The vertices of these edges form in `Gᶜ` the line graph of a part `H₀` of `K₃,₃`, after the
shear `cellShear` of the cells.

The antipath `Q` of statement 6.1 is a path of `Gᶜ`. Its interior has no neighbour among the edges
above if these lie in `X`, `X₁` and `X₂`, and its ends see the edges in `X₁` and `X₂`. Let `H₀` be a
subdivision of a graph `J₀`, and suppose the edges in `X₁` and `X₂` are the edges of `H₀` at the
branch-vertices of two nonadjacent vertices of `J₀`. Then `Q` gives a new track between these
branch-vertices. So `J₀` with the edge between these two vertices appears in `Gᶜ`.

## Main definitions

* `cellEdge`: the edge of the model of `K₃,₃` for a cell of the board after the shear

## Main results

* `MajorAntipath.appears_compl_of_k33`: for odd `Q` and all nine cells, `K₃,₃` with one more edge
  appears in `Gᶜ`
* `MajorAntipath.hasOvershadowedAppearance_compl_of_cross`: for even `Q`, an overshadowed appearance
  of `J` in `Gᶜ`, if `J` is `J₀` with one more edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U V W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K} {ι : U → W} {T : U → U → List W} {Q : List V} {y₁ y₂ : V}
  {r c : Fin 3 → W} {H₀ : SimpleGraph (Fin 6)}

/-- The edge of the model `k33Model` that belongs to the cell `p` in the complement. It is the edge
of the cell `cellShear p`. -/
@[expose] def cellEdge (p : Fin 3 × Fin 3) : Sym2 (Fin 6) := k33ModelEdgeVal (cellShear p)

private theorem exists_cellEdge : ∀ e ∈ k33Model.edgeSet, ∃ p, cellEdge p = e := by decide

private theorem cellEdge_meet : ∀ p q,
    (cellEdge p ≠ cellEdge q ∧ ∃ v, v ∈ cellEdge p ∧ v ∈ cellEdge q) ↔
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by decide

private theorem zero_mem_cellEdge :
    ∀ p, 0 ∈ cellEdge p ↔ p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) := by decide

private theorem three_mem_cellEdge :
    ∀ p, 3 ∈ cellEdge p ↔ p = (0, 0) ∨ p = (1, 2) ∨ p = (2, 1) := by decide

/-- Two edges of `H` are disjoint exactly when their vertices are adjacent in `Gᶜ`. -/
private theorem compl_adj_iff_disjointEdges (φ : H.lineGraph ≃g G.induce K) (e f : H.edgeSet) :
    Gᶜ.Adj (φ e : V) (φ f) ↔ DisjointEdges (e : Sym2 W) f := by
  rw [← compl_lineGraph_adj_iff]
  exact (SimpleGraph.Embedding.complEquiv
    (φ.toEmbedding.trans (SimpleGraph.Embedding.induce K))).map_adj_iff

/-- Let `H₀` be a part of `K₃,₃`, and let `H` have an edge `r i c j` for each cell `(i, j)` whose
edge `cellEdge (i, j)` belongs to `H₀`. Then the vertices of these edges induce the line graph of
`H₀` in `Gᶜ`. -/
private theorem exists_iso_compl_of_cells (h₀ : H₀ ≤ k33Model) (hinj : (Sum.elim r c).Injective)
    (hcell : ∀ p, cellEdge p ∈ H₀.edgeSet → s(r p.1, c p.2) ∈ H.edgeSet)
    (φ : H.lineGraph ≃g G.induce K) :
    ∃ (K₀ : Set V) (φ₀ : H₀.lineGraph ≃g Gᶜ.induce K₀), K₀ ⊆ K ∧
      ∀ e : H₀.edgeSet, ∃ p, ∃ hp : cellEdge p ∈ H₀.edgeSet, cellEdge p = e ∧
        (φ₀ e : V) = φ ⟨_, hcell p hp⟩ := by
  choose g hg using fun e : H₀.edgeSet =>
    exists_cellEdge e (SimpleGraph.edgeSet_mono h₀ e.property)
  have hgm : ∀ e, cellEdge (g e) ∈ H₀.edgeSet := fun e => (hg e).symm ▸ e.property
  have hr : ∀ i i', r i = r i' ↔ i = i' := fun i i' => by
    simpa using hinj.eq_iff (a := .inl i) (b := .inl i')
  have hc : ∀ i i', c i = c i' ↔ i = i' := fun i i' => by
    simpa using hinj.eq_iff (a := .inr i) (b := .inr i')
  have hrc : ∀ i j, r i ≠ c j := fun i j h => by simpa using hinj (a₁ := .inl i) (a₂ := .inr j) h
  let f : H₀.lineGraph ↪g Gᶜ :=
    { toFun e := φ ⟨_, hcell _ (hgm e)⟩
      inj' e e' h := by
        have : s(r (g e).1, c (g e).2) = s(r (g e').1, c (g e').2) :=
          congrArg Subtype.val (φ.injective (Subtype.ext h))
        simp only [Sym2.eq_iff, hr, hc, hrc, false_and, or_false] at this
        exact Subtype.ext ((hg e).symm.trans
          ((congrArg cellEdge (Prod.ext this.1 this.2)).trans (hg e')))
      map_rel_iff' := by
        intro e e'
        have hmeet := cellEdge_meet (g e) (g e')
        rw [hg, hg, Subtype.coe_injective.ne_iff, ← SimpleGraph.lineGraph_adj_iff_exists] at hmeet
        refine (compl_adj_iff_disjointEdges φ _ _).trans (Iff.trans ?_ hmeet.symm)
        simp [disjointEdges_mk, hr, hc, hrc, (hrc _ _).symm] }
  refine ⟨_, f.isoInduceRange, ?_, fun e => ⟨g e, hgm e, hg e, rfl⟩⟩
  rintro _ ⟨e, rfl⟩
  exact (φ _).property

/-- The graph `H₀` is a part of `K₃,₃` and a subdivision of `J₀`, and `a` and `b` are nonadjacent
vertices of `J₀`. The graph `H` has an edge `r i c j` for each cell of `H₀`. It lies in `X₁` if the
edge of the cell contains `ι₀ a`, in `X₂` if it contains `ι₀ b`, and in `X` otherwise. -/
private structure HasCells (φ : H.lineGraph ≃g G.induce K) (Q : List V) (y₁ y₂ : V)
    (r c : Fin 3 → W) (H₀ : SimpleGraph (Fin 6)) {m : ℕ} (J₀ : SimpleGraph (Fin m))
    (ι₀ : Fin m → Fin 6) (T₀ : Fin m → Fin m → List (Fin 6)) (a b : Fin m) : Prop where
  subdivision : IsSubdivisionWith J₀ H₀ ι₀ T₀
  le : H₀ ≤ k33Model
  ne : a ≠ b
  not_adj : ¬ J₀.Adj a b
  ends_not_adj : ¬ H₀.Adj (ι₀ a) (ι₀ b)
  injective : (Sum.elim r c).Injective
  mem_class : ∀ p, cellEdge p ∈ H₀.edgeSet → s(r p.1, c p.2) ∈
    if ι₀ a ∈ cellEdge p then extraEdges φ {y | y ∈ Q} y₁
    else if ι₀ b ∈ cellEdge p then extraEdges φ {y | y ∈ Q} y₂
    else completeEdges φ {y | y ∈ Q}

namespace MajorAntipath

/-- In `Gᶜ` a vertex of the antipath is not adjacent to the vertex of an edge in `X`. For an edge in
`X₁` or `X₂` it is adjacent exactly when it is `y₁` or `y₂`. -/
private theorem compl_adj_iff (h : MajorAntipath J φ ι T Q y₁ y₂) {x : V} (hx : x ∈ Q)
    (e : H.edgeSet) :
    ((e : Sym2 W) ∈ completeEdges φ {y | y ∈ Q} → ¬ Gᶜ.Adj x (φ e)) ∧
    ((e : Sym2 W) ∈ extraEdges φ {y | y ∈ Q} y₁ → (Gᶜ.Adj x (φ e) ↔ x = y₁)) ∧
    ((e : Sym2 W) ∈ extraEdges φ {y | y ∈ Q} y₂ → (Gᶜ.Adj x (φ e) ↔ x = y₂)) := by
  have hK : x ≠ φ e := fun he => (h.major x hx).1 (he ▸ (φ e).property)
  have key : ∀ y, (e : Sym2 W) ∈ extraEdges φ {y | y ∈ Q} y → (Gᶜ.Adj x (φ e) ↔ x = y) := by
    refine fun y he => ⟨fun hn => ?_, ?_⟩
    · by_contra hxy
      exact hn.2 ((mem_completeEdges e).mp he.1 x ⟨hx, hxy⟩).symm
    · rintro rfl
      exact ⟨hK, fun ha => not_adj_of_mem_extraEdges he ha.symm⟩
  exact ⟨fun he hn => hn.2 ((mem_completeEdges e).mp he x hx).symm, key y₁, key y₂⟩

/-- Let the cells of `H₀` give edges of `H` as in `HasCells`. If the parity of the antipath fits the
two-colouring of `K₃,₃`, then `J₀` with the edge `ab` added appears in `Gᶜ`. The track of the new
edge is given by the antipath, and the other edges by the cells. -/
private theorem exists_compl_appearance (h : MajorAntipath J φ ι T Q y₁ y₂) {m : ℕ}
    {J₀ : SimpleGraph (Fin m)} {ι₀ : Fin m → Fin 6} {T₀ : Fin m → Fin m → List (Fin 6)}
    {a b : Fin m} (hc : HasCells φ Q y₁ y₂ r c H₀ J₀ ι₀ T₀ a b)
    (hpar : Odd (pathLength Q) ↔ ((ι₀ a).val < 3 ↔ (ι₀ b).val < 3)) :
    ∃ (n : ℕ) (D : SimpleGraph (Fin n)) (ρ : Fin 6 → Fin n) (R : Fin m → Fin m → List (Fin n))
      (K' : Set V) (ψ : D.lineGraph ≃g Gᶜ.induce K'), ρ.Injective ∧
      IsSubdivisionWith (J₀ ⊔ SimpleGraph.edge a b) D (ρ ∘ ι₀) R ∧ D.IsBipartite ∧
      pathLength (R a b) = pathLength Q + 1 ∧
      ∀ e : D.edgeSet, (e : Sym2 (Fin n)) ∈ trackEdges (R a b) ∨
        ∃ (p : Fin 3 × Fin 3) (hp : s(r p.1, c p.2) ∈ H.edgeSet), cellEdge p ∈ H₀.edgeSet ∧
          Sym2.map ρ (cellEdge p) = e ∧ (ψ e : V) = φ ⟨_, hp⟩ := by
  have hX : ∀ p, cellEdge p ∈ H₀.edgeSet → s(r p.1, c p.2) ∈ H.edgeSet := fun p hp => by
    have := hc.mem_class p hp
    split_ifs at this
    exacts [this.1.1, this.1.1, this.1]
  have hinj₀ : ι₀ a ≠ ι₀ b := hc.subdivision.inj.ne hc.ne
  obtain ⟨K₀, φ₀, hK, hφ₀⟩ := exists_iso_compl_of_cells hc.le hc.injective hX φ
  have hatt : ∀ x ∈ Q, ∀ e : H₀.edgeSet, Gᶜ.Adj x (φ₀ e) ↔
      x = y₁ ∧ ι₀ a ∈ (e : Sym2 (Fin 6)) ∨ x = y₂ ∧ ι₀ b ∈ (e : Sym2 (Fin 6)) := by
    intro x hx e
    obtain ⟨p, hp, hpe, he⟩ := hφ₀ e
    have hnot : ¬ (ι₀ a ∈ cellEdge p ∧ ι₀ b ∈ cellEdge p) := fun h =>
      hc.ends_not_adj (H₀.mem_edgeSet.mp ((Sym2.mem_and_mem_iff hinj₀).mp h ▸ hp))
    have h1 := hc.mem_class p hp
    obtain ⟨h2, h3, h4⟩ := h.compl_adj_iff hx ⟨_, hX p hp⟩
    rw [he, ← hpe]
    split_ifs at h1 <;> grind
  obtain ⟨n, D, ρ, q, ψ, hext, hq, hψ⟩ := exists_branchExtension_lineGraph_iso φ₀ h.antipath
    (fun x hx hxK => (h.major x hx).1 (hK hxK)) hinj₀ hc.ends_not_adj hatt
  let col : H₀.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun v => decide (v.val < 3)) fun {u v} huv => by
      have := hc.le huv
      simp only [k33Model] at this
      simp only [ne_eq, decide_eq_decide]
      omega
  obtain ⟨R, hR, hRq⟩ := hc.subdivision.exists_sup_edge hc.not_adj hext
  have h2 := List.length_pos_of_ne_nil h.antipath.ne_nil
  refine ⟨n, D, ρ, R, _, ψ, hext.inj, hR, hext.isBipartite_of_parity col ?_, ?_, ?_⟩
  · simp only [pathLength, hq, col, SimpleGraph.Coloring.mk, RelHom.coeFn_mk, decide_eq_decide,
      ← hpar, Nat.odd_iff, Nat.even_iff]
    omega
  · simp only [hRq, pathLength, hq]
    omega
  · rintro ⟨e, he⟩
    rw [hRq]
    refine (hext.edges.le he).symm.imp_right ?_
    rintro ⟨e₀, he₀, rfl⟩
    obtain ⟨p, hp, rfl, hpe⟩ := hφ₀ ⟨e₀, he₀⟩
    exact ⟨p, hX p hp, hp, rfl, (hψ ⟨_, he₀⟩ he).trans hpe⟩

/-- In the situation of `exists_compl_appearance`, let `Q` be even, and let `f` be an edge of `H`
that is disjoint from the edges of the cells at `ι₀ a` and `ι₀ b`. Then the vertex of `f` sees all
old edges at the ends of the new track. So the appearance in `Gᶜ` is overshadowed. -/
private theorem hasOvershadowedAppearance_compl [Finite U] (h : MajorAntipath J φ ι T Q y₁ y₂)
    {m : ℕ}
    {J₀ : SimpleGraph (Fin m)} {ι₀ : Fin m → Fin 6} {T₀ : Fin m → Fin m → List (Fin 6)}
    {a b : Fin m} (hc : HasCells φ Q y₁ y₂ r c H₀ J₀ ι₀ T₀ a b)
    (hpar : ¬ ((ι₀ a).val < 3 ↔ (ι₀ b).val < 3)) (hQ : pathLength Q % 2 = 0)
    (g : J₀ ⊔ SimpleGraph.edge a b ≃g J) (f : H.edgeSet)
    (hf : ∀ p, cellEdge p ∈ H₀.edgeSet → ι₀ a ∈ cellEdge p ∨ ι₀ b ∈ cellEdge p →
      DisjointEdges (f : Sym2 W) s(r p.1, c p.2)) : HasOvershadowedAppearance Gᶜ J := by
  obtain ⟨n, D, ρ, R, K', ψ, hρ, hR, hD, hlen, hedge⟩ := h.exists_compl_appearance hc
    (iff_of_false (by rw [Nat.odd_iff]; omega) hpar)
  have hadj : (J₀ ⊔ SimpleGraph.edge a b).Adj a b := Or.inr (by simp [SimpleGraph.edge_adj, hc.ne])
  have h2 := h.antipath.two_le_length_of_ends_ne h.ne
  have hend : ∀ u v, u = a ∧ v = b ∨ u = b ∧ v = a →
      (D.incidenceSet (ρ (ι₀ u)) \ edgePreimage ψ (Gᶜ.neighborSet (φ f))).Subsingleton := by
    intro u v huv
    have huv' : (J₀ ⊔ SimpleGraph.edge a b).Adj u v := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hadj, hadj.symm]
    have hT : trackEdges (R u v) = trackEdges (R a b) := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, by rw [hR.rev _ _ hadj, trackEdges_reverse]]
    have key : ∀ e ∈ D.incidenceSet (ρ (ι₀ u)) \ edgePreimage ψ (Gᶜ.neighborSet (φ f)),
        e = startEdge (ρ ∘ ι₀) R u v := by
      rintro e ⟨⟨he, hue⟩, hne⟩
      rcases hedge ⟨e, he⟩ with heT | ⟨p, hp, hp₀, rfl, hpe⟩
      · exact hR.toSubdivWitness.eq_startEdge_of_mem huv' (hT ▸ heT) hue
      · refine absurd ⟨he, ?_⟩ hne
        rw [SimpleGraph.mem_neighborSet, hpe, compl_adj_iff_disjointEdges]
        obtain ⟨x, hx, hxu⟩ := Sym2.mem_map.mp hue
        obtain rfl := hρ hxu
        exact hf p hp₀ (by rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hx])
    exact fun e he e' he' => (key e he).trans (key e' he').symm
  have hsub : IsSubdivisionWith J D _ _ := hR.of_iso_base g
  have hbr : IsBranch D (R a b) := by
    simpa using isBranch_of_isSubdivisionWith h.threeConnected.three_le_ncard_neighborSet hsub
      (g.map_adj_iff.mpr hadj)
  simp only [pathLength] at hQ h2 hlen
  exact ⟨n, D, K', ψ, ⟨⟨⟨_, _, hsub⟩, hD⟩, ⟨ψ⟩⟩, R a b, _, _, φ f, hbr,
    hR.track a b hadj, Nat.odd_iff.mpr (by simp only [pathLength]; omega),
    by simp only [pathLength]; omega, hend a b (Or.inl ⟨rfl, rfl⟩), hend b a (Or.inr ⟨rfl, rfl⟩)⟩

/-- In the setting of `MajorAntipath`, let `Q` be even. Let `H₀` be a part of `K₃,₃` without the
edge `03` of the cell `(0, 0)`, and let it be a subdivision of `J₀`. Let the vertices `0` and `3` of
`H₀` belong to the nonadjacent vertices `a` and `b` of `J₀`, and let `J` be isomorphic to `J₀` with
the edge `ab` added. Let the six vertices `r i` and `c j` of `H` be different. Suppose the edges
`r i c j` with `i, j` in `{1, 2}` exist and are not in `X`, and the edges of all other cells of `H₀`
are in `X`. Suppose also that `r 1`, `r 2` and `c 2` are branch-vertices of `H`, and that some edge
of `H` contains none of `r 1, r 2, c 1, c 2`. Then `Gᶜ` has an overshadowed appearance of `J`. -/
theorem hasOvershadowedAppearance_compl_of_cross [Finite U] (h : MajorAntipath J φ ι T Q y₁ y₂)
    (hQ : pathLength Q % 2 = 0) {m : ℕ}
    {J₀ : SimpleGraph (Fin m)} {ι₀ : Fin m → Fin 6} {T₀ : Fin m → Fin m → List (Fin 6)}
    (hS₀ : IsSubdivisionWith J₀ H₀ ι₀ T₀) (h₀ : H₀ ≤ k33ModelMinus (0, 0)) {a b : Fin m}
    (ha : ι₀ a = 0) (hb : ι₀ b = 3) (hn : ¬ J₀.Adj a b) (g : J₀ ⊔ SimpleGraph.edge a b ≃g J)
    (hinj : (Sum.elim r c).Injective)
    (hX : ∀ p, cellEdge p ∈ H₀.edgeSet → p.1 = 0 ∨ p.2 = 0 →
      s(r p.1, c p.2) ∈ completeEdges φ {y | y ∈ Q})
    (hN : ∀ i j, i ≠ 0 → j ≠ 0 → s(r i, c j) ∈ H.edgeSet \ completeEdges φ {y | y ∈ Q})
    (hr₁ : r 1 ∈ branchVertices H) (hr₂ : r 2 ∈ branchVertices H) (hc₂ : c 2 ∈ branchVertices H)
    (f : H.edgeSet) (hf : ∀ i, i ≠ 0 → r i ∉ (f : Sym2 W) ∧ c i ∉ (f : Sym2 W)) :
    HasOvershadowedAppearance Gᶜ J := by
  have h33 : H₀ ≤ k33Model := h₀.trans (SimpleGraph.deleteEdges_le _)
  have h03 : ¬ H₀.Adj 0 3 := fun h => absurd (h₀ h) (by decide)
  have hr : r 1 ≠ r 2 := fun h => by simpa using hinj (a₁ := .inl 1) (a₂ := .inl 2) h
  have hc : c 1 ≠ c 2 := fun h => by simpa using hinj (a₁ := .inr 1) (a₂ := .inr 2) h
  -- of two edges outside `X` at a branch-vertex, one is an extra edge for `y₁` and the other for
  -- `y₂`
  have hsplit : ∀ {z x x'}, z ∈ branchVertices H → x ≠ x' →
      s(z, x) ∈ H.edgeSet \ completeEdges φ {y | y ∈ Q} →
      s(z, x') ∈ H.edgeSet \ completeEdges φ {y | y ∈ Q} →
      s(z, x) ∈ extraEdges φ {y | y ∈ Q} y₁ ∧ s(z, x') ∈ extraEdges φ {y | y ∈ Q} y₂ ∨
        s(z, x) ∈ extraEdges φ {y | y ∈ Q} y₂ ∧ s(z, x') ∈ extraEdges φ {y | y ∈ Q} y₁ :=
    fun hz hxx he he' => h.edgeClasses.mem_of_notMem hz ⟨he.1, Sym2.mem_mk_left _ _⟩
      ⟨he'.1, Sym2.mem_mk_left _ _⟩ (hxx ∘ Sym2.congr_right.mp) he.2 he'.2
  -- the case in which `r 1 c 1` and `r 2 c 2` are extra edges for `y₁`, and the two others for `y₂`
  have key : ∀ {Q y₁ y₂}, MajorAntipath J φ ι T Q y₁ y₂ → pathLength Q % 2 = 0 →
      (∀ p, cellEdge p ∈ H₀.edgeSet → p.1 = 0 ∨ p.2 = 0 →
        s(r p.1, c p.2) ∈ completeEdges φ {y | y ∈ Q}) →
      s(r 1, c 1) ∈ extraEdges φ {y | y ∈ Q} y₁ → s(r 1, c 2) ∈ extraEdges φ {y | y ∈ Q} y₂ →
      s(r 2, c 1) ∈ extraEdges φ {y | y ∈ Q} y₂ → s(r 2, c 2) ∈ extraEdges φ {y | y ∈ Q} y₁ →
      HasOvershadowedAppearance Gᶜ J := by
    intro Q y₁ y₂ h hQ hX h11 h12 h21 h22
    have hp₀ : cellEdge (0, 0) ∉ H₀.edgeSet := h03
    refine h.hasOvershadowedAppearance_compl (a := a) (b := b) (r := r) (c := c)
      ⟨hS₀, h33, ?_, hn, by rwa [ha, hb], hinj, fun p hp => ?_⟩ (by simp [ha, hb]) hQ g f
      fun p hp hab => ?_
    · rintro rfl
      simp [ha] at hb
    · rw [ha, hb]
      split_ifs with h0 h3
      · obtain rfl | rfl | rfl := (zero_mem_cellEdge p).mp h0
        exacts [absurd hp hp₀, h11, h22]
      · obtain rfl | rfl | rfl := (three_mem_cellEdge p).mp h3
        exacts [absurd hp hp₀, h12, h21]
      · exact hX p hp (by clear hp; revert p; decide)
    · have hp12 : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
        have : p ≠ (0, 0) := fun h => hp₀ (h ▸ hp)
        rw [ha, hb] at hab
        clear hp
        revert p
        decide
      rintro w ⟨hw, hw'⟩
      rcases Sym2.mem_iff.mp hw' with rfl | rfl
      exacts [(hf _ hp12.1).1 hw, (hf _ hp12.2).2 hw]
  have h11 := hN 1 1 (by decide) (by decide)
  have h12 := hN 1 2 (by decide) (by decide)
  have h21 := hN 2 1 (by decide) (by decide)
  have h22 := hN 2 2 (by decide) (by decide)
  have hdis : ∀ e ∈ extraEdges φ {y | y ∈ Q} y₁, e ∉ extraEdges φ {y | y ∈ Q} y₂ :=
    fun e he => Set.disjoint_left.mp h.edgeClasses.disjoint he
  -- the branch-vertices `r 1`, `r 2` and `c 2` leave two cases, which differ by exchanging `y₁` and
  -- `y₂`
  have hsw := hsplit hc₂ hr (Sym2.eq_swap ▸ h12) (Sym2.eq_swap ▸ h22)
  rw [Sym2.eq_swap, Sym2.eq_swap (a := c 2)] at hsw
  rcases hsplit hr₁ hc h11 h12 with ⟨h11', h12'⟩ | ⟨h11', h12'⟩
  · have h22' := (hsw.resolve_left fun h' => hdis _ h'.1 h12').2
    exact key h hQ hX h11' h12' ((hsplit hr₂ hc h21 h22).resolve_left fun h' =>
      hdis _ h22' h'.2).1 h22'
  · have h22' := (hsw.resolve_right fun h' => hdis _ h12' h'.1).2
    refine key h.symm (by simpa using hQ) (by simpa using hX) (by simpa using h11')
      (by simpa using h12') (by simpa using ((hsplit hr₂ hc h21 h22).resolve_right fun h' =>
        hdis _ h'.2 h22').1) (by simpa using h22')

/-- In the setting of `MajorAntipath`, let `Q` be odd, and let the six vertices `r i` and `c j` of
`H` be different. Suppose the nine edges `r i c j` are in `X`, `X₁` and `X₂` when `j - i` is `0`,
`1` and `2` modulo three. Then `K₃,₃` with one more edge appears in `Gᶜ`. -/
theorem appears_compl_of_k33 (h : MajorAntipath J φ ι T Q y₁ y₂) (hQ : pathLength Q % 2 = 1)
    (hinj : (Sum.elim r c).Injective)
    (hcell : ∀ i j, s(r i, c j) ∈ (![completeEdges φ {y | y ∈ Q}, extraEdges φ {y | y ∈ Q} y₁,
      extraEdges φ {y | y ∈ Q} y₂] (j - i))) : Appears Gᶜ (k33Model ⊔ SimpleGraph.edge 2 1) := by
  have hcell' : ∀ p, s(r p.1, c p.2) ∈ if 2 ∈ cellEdge p then extraEdges φ {y | y ∈ Q} y₁
      else if 1 ∈ cellEdge p then extraEdges φ {y | y ∈ Q} y₂ else completeEdges φ {y | y ∈ Q} := by
    rintro ⟨i, j⟩
    have h2 : ∀ i j, (2 ∈ cellEdge (i, j) ↔ j - i = 1) ∧ (1 ∈ cellEdge (i, j) ↔ j - i = 2) := by
      decide
    have := hcell i j
    simp only [(h2 i j).1, (h2 i j).2]
    generalize j - i = k at this ⊢
    fin_cases k <;> simpa using this
  obtain ⟨n, D, ρ, R, K', ψ, -, hR, hD, -⟩ := h.exists_compl_appearance (a := 2) (b := 1)
    ⟨isSubdivisionWith_self k33Model, le_rfl, by decide, by decide, by decide, hinj,
      fun p _ => hcell' p⟩ (iff_of_true (Nat.odd_iff.mpr hQ) (by decide))
  exact ⟨n, D, K', ⟨⟨_, _, hR⟩, hD⟩, ⟨ψ⟩⟩

end MajorAntipath

end PaperLib.PerfectGraph
