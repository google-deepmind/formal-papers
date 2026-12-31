module

public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-!
# $k$-planar graphs

A finite graph is *$k$-planar* if it admits a drawing in which each edge has at most $k$ crossings.
We count the points of intersection of the edge interiors. For example, two edges meeting
twice in their interiors contribute two crossings to each edge.

In this file we relate $k$-planarity to the crossing number and give two ways of deducing
lower bounds on the crossing number of a graph from bounds on its subgraphs.

## Main definitions

* `SimpleGraph.edgeCrossingCount` is the number of crossings on a given edge of a drawing.
* `SimpleGraph.IsKPlanarDrawing` is the predicate that a drawing is $k$-planar.
* `SimpleGraph.IsKPlanar` is the corresponding predicate on graphs.

## Main results

* `SimpleGraph.IsSimpleDrawing.sum_edgeCrossingCount_eq_two_mul_crossingCount` is the
  analogue of the degree-sum formula for crossings.
* `SimpleGraph.exists_le_isKPlanar_topologicalCrossingNumber` gives a $k$-planar spanning
  subgraph obtained by deleting edges. Each deletion removes at least $k+1$ crossings.
* `SimpleGraph.mul_pow_three_div_le_topologicalCrossingNumber_of_linear` deduces a cubic
  lower bound on the crossing number of a sufficiently dense graph from a linear lower
  bound on the crossing numbers of its induced subgraphs.

For applications see `PaperLib.Combinatorics.StructuralDecomposition.AckermanCrossing`.

## References

* J. Pach, R. Radoičić, G. Tardos and G. Tóth,
  [Improving the Crossing Lemma by Finding More Crossings in Sparse Graphs](
  https://doi.org/10.1007/s00454-006-1264-9) (2006), §4.
* E. Ackerman, [On topological graphs with at most four crossings per edge](
  https://doi.org/10.1016/j.comgeo.2019.101574) (2019), §3 of the
  [preprint](https://arxiv.org/abs/1509.01932v2).
* A. Dumitrescu, *The Dirac–Goodman–Pollack Conjecture*, arXiv:2204.06101 (2022),
  licensed under CC BY 4.0.
-/

public section

namespace SimpleGraph

open Complex Function Set
open scoped unitInterval

/-! ### Restricting a drawing to a subgraph -/

section SimpleDrawingPullback

variable {V W : Type*}

private def crossingIncidenceSet (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Set (Sym2 (Sym2 V) × ℂ) :=
  {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}

private lemma crossingCount_eq_ncard_crossingIncidenceSet (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.crossingCount ν γ = (crossingIncidenceSet G ν γ).ncard := rfl

private lemma finite_crossingIncidenceSet [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    (crossingIncidenceSet G ν γ).Finite := by
  classical
  have hsub : crossingIncidenceSet G ν γ ⊆ ⋃ p₁ : V × V, ⋃ p₂ : V × V,
      if h : G.Adj p₁.1 p₁.2 ∧ G.Adj p₂.1 p₂.2 ∧ s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) then
        ({s(s(p₁.1, p₁.2), s(p₂.1, p₂.2))} : Set (Sym2 (Sym2 V))) ×ˢ
          ((γ h.1 '' Ioo (0 : I) 1) ∩ (γ h.2.1 '' Ioo (0 : I) 1))
      else ∅ := by
    rintro ⟨p, z⟩ ⟨u, v, u', v', h, h', rfl, hne, hz⟩
    refine Set.mem_iUnion.mpr ⟨(u, v), Set.mem_iUnion.mpr ⟨(u', v'), ?_⟩⟩
    have hc : G.Adj u v ∧ G.Adj u' v' ∧ s(u, v) ≠ s(u', v') := ⟨h, h', hne⟩
    rw [dite_eq_left hc]; exact ⟨rfl, hz⟩
  refine (Set.finite_iUnion fun p₁ ↦ Set.finite_iUnion fun p₂ ↦ ?_).subset hsub
  split_ifs with hc
  · exact (Set.finite_singleton _).prod (hD.2.1 hc.1 hc.2.1 hc.2.2)
  · exact Set.finite_empty

private lemma sym2_map_ne_of_ne {f : W → V} (hf : Injective f) {a b c d : W}
    (hne : s(a, b) ≠ s(c, d)) : s(f a, f b) ≠ s(f c, f d) := fun hEq ↦ hne (by
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap])

/-- Restricting a simple topological drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsSimpleDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    H.IsSimpleDrawing ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.isGoodDrawing.mono hle,
    fun _ _ _ _ h₁ h₂ hne ↦ hD.2.1 (hle h₁) (hle h₂) hne,
    fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦ hD.2.2 (hle h₁) (hle h₂) (hle h₃) h12 h13 h23⟩

/-- Pulling a simple topological drawing of `G` back along an injective vertex map `f : W → V`. -/
theorem IsSimpleDrawing.comap {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ)
    {f : W → V} (hf : Injective f) :
    (G.comap f).IsSimpleDrawing (ν ∘ f) (fun _ _ h ↦ γ h) :=
  ⟨hD.isGoodDrawing.comap hf,
    fun _ _ _ _ h₁ h₂ hne ↦ hD.2.1 h₁ h₂ (sym2_map_ne_of_ne hf hne),
    fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦
      hD.2.2 h₁ h₂ h₃ (sym2_map_ne_of_ne hf h12) (sym2_map_ne_of_ne hf h13)
        (sym2_map_ne_of_ne hf h23)⟩

/-- Restricting a simple topological drawing of `G` to an induced subgraph `G.induce s`. -/
theorem IsSimpleDrawing.induce {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ)
    (s : Set V) :
    (G.induce s).IsSimpleDrawing (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) :=
  hD.comap Subtype.val_injective

/-- Pulling a simple topological drawing of `G` back along a subgraph copy `f : Copy H G`. -/
theorem IsSimpleDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) :
    H.IsSimpleDrawing (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) :=
  (hD.comap f.injective).mono fun _ _ h ↦ f.toHom.map_adj h

/-- Classical topological crossing number is monotone under spanning subgraphs. -/
theorem topologicalCrossingNumber_mono [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    H.topologicalCrossingNumber ≤ G.topologicalCrossingNumber := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isSimpleDrawing_crossingCount_eq
  rw [← hcount]
  refine (hD.mono hle).topologicalCrossingNumber_le.trans
    (Set.ncard_le_ncard ?_ (finite_crossingIncidenceSet hD))
  rintro ⟨p, z⟩ ⟨u, v, u', v', h, h', rfl, hne, hz⟩
  exact ⟨u, v, u', v', hle h, hle h', rfl, hne, hz⟩

/-- Classical topological crossing number is monotone along injective subgraph copies. -/
theorem topologicalCrossingNumber_le_of_copy [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : Copy H G) :
    H.topologicalCrossingNumber ≤ G.topologicalCrossingNumber := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isSimpleDrawing_crossingCount_eq
  rw [← hcount]
  have hD' : H.IsSimpleDrawing (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) := hD.comap_copy f
  refine hD'.topologicalCrossingNumber_le.trans ?_
  let φ : Sym2 (Sym2 W) × ℂ → Sym2 (Sym2 V) × ℂ :=
    Prod.map (Sym2.map (Sym2.map f)) id
  have hφ : Injective φ :=
    (Sym2.map.injective (Sym2.map.injective f.injective)).prodMap injective_id
  rw [crossingCount_eq_ncard_crossingIncidenceSet,
    ← Set.ncard_image_of_injective _ hφ]
  refine Set.ncard_le_ncard ?_ (finite_crossingIncidenceSet hD)
  rintro _ ⟨⟨p, z⟩, ⟨u, v, u', v', h, h', rfl, hne, hz⟩, rfl⟩
  exact ⟨f u, f v, f u', f v', f.toHom.map_adj h, f.toHom.map_adj h',
    by simp [φ], sym2_map_ne_of_ne f.injective hne, hz⟩

/-- Graph isomorphisms preserve `topologicalCrossingNumber`. -/
theorem Iso.topologicalCrossingNumber_eq [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ≃g G) :
    H.topologicalCrossingNumber = G.topologicalCrossingNumber :=
  le_antisymm (topologicalCrossingNumber_le_of_copy e.toCopy)
    (topologicalCrossingNumber_le_of_copy e.symm.toCopy)

end SimpleDrawingPullback

/-! ### Crossings on an edge and $k$-planarity -/

section KPlanarDrawings

variable {V : Type*}

/-- Number of interior crossing incidences `(p, z)` of `G` in `(ν, γ)` involving edge `e`. -/
noncomputable def edgeCrossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) : ℕ :=
  {q : Sym2 (Sym2 V) × ℂ |
    (∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)) ∧ e ∈ q.1}.ncard

/-- Definitional expansion of `SimpleGraph.edgeCrossingCount`. -/
theorem edgeCrossingCount_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) :
    G.edgeCrossingCount ν γ e =
      {q : Sym2 (Sym2 V) × ℂ |
        (∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
          q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
            q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)) ∧ e ∈ q.1}.ncard := by
  unfold edgeCrossingCount; rfl

/-- In a simple drawing of a finite graph there are only finitely many crossings on
any given edge. -/
theorem IsSimpleDrawing.finite_edgeCrossingIncidences [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) (e : Sym2 V) :
    {q : Sym2 (Sym2 V) × ℂ |
      (∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
        q.fst = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
          q.snd ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)) ∧ e ∈ q.fst}.Finite :=
    (finite_crossingIncidenceSet hD).subset fun _ hq ↦ hq.left

/-- In any simple drawing of a finite graph, each edge participates in at most `crossingCount`
crossings. -/
theorem IsSimpleDrawing.edgeCrossingCount_le_crossingCount [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) (e : Sym2 V) :
    G.edgeCrossingCount ν γ e ≤ G.crossingCount ν γ := by
  rw [edgeCrossingCount_def, crossingCount_eq_ncard_crossingIncidenceSet]
  exact Set.ncard_le_ncard (fun _ hq ↦ hq.1) (finite_crossingIncidenceSet hD)

/-- Summing the crossing counts over the edges of a drawing counts each crossing twice,
once for each of the two edges through it. -/
theorem IsSimpleDrawing.sum_edgeCrossingCount_eq_two_mul_crossingCount [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    ∑ e ∈ G.edgeFinset, G.edgeCrossingCount ν γ e = 2 * G.crossingCount ν γ := by
  classical
  let S := (finite_crossingIncidenceSet hD).toFinset
  have hScard : S.card = G.crossingCount ν γ := by
    rw [crossingCount_eq_ncard_crossingIncidenceSet,
      Set.ncard_eq_toFinset_card _ (finite_crossingIncidenceSet hD)]
  have heq_e : ∀ e ∈ G.edgeFinset,
      G.edgeCrossingCount ν γ e = (S.filter fun q ↦ e ∈ q.1).card := fun e _ ↦ by
    rw [edgeCrossingCount_def, ← Set.ncard_coe_finset]
    congr 1; ext q
    simp [S, crossingIncidenceSet]
  calc
    ∑ e ∈ G.edgeFinset, G.edgeCrossingCount ν γ e =
        ∑ e ∈ G.edgeFinset, (S.filter fun q ↦ e ∈ q.1).card := Finset.sum_congr rfl heq_e
    _ = ∑ e ∈ G.edgeFinset, ∑ q ∈ S, if e ∈ q.1 then 1 else 0 :=
        Finset.sum_congr rfl fun e _ ↦ Finset.card_filter _ _
    _ = ∑ q ∈ S, ∑ e ∈ G.edgeFinset, if e ∈ q.1 then 1 else 0 := Finset.sum_comm
    _ = ∑ _ ∈ S, 2 := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [← Finset.card_filter]
        obtain ⟨u, v, u', v', h, h', hq1, hne, -⟩ := (Set.Finite.mem_toFinset _).mp hq
        have hset : (G.edgeFinset.filter fun e ↦ e ∈ q.1) = {s(u, v), s(u', v')} := by
          ext e
          simp only [Finset.mem_filter, mem_edgeFinset, hq1, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨_, hmem⟩ ↦ hmem, fun hmem ↦ ⟨by
            rcases hmem with rfl | rfl
            · exact h
            · exact h', hmem⟩⟩
        rw [hset, Finset.card_pair hne]
    _ = 2 * G.crossingCount ν γ := by rw [Finset.sum_const, smul_eq_mul, hScard, mul_comm]

/-- A simple drawing of a finite graph is *$k$-planar* if each edge has at most $k$ crossings. -/
def IsKPlanarDrawing (G : SimpleGraph V) (k : ℕ) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsSimpleDrawing ν γ ∧ ∀ e ∈ G.edgeSet, G.edgeCrossingCount ν γ e ≤ k

/-- Definitional expansion of `SimpleGraph.IsKPlanarDrawing`. -/
theorem isKPlanarDrawing_def (G : SimpleGraph V) (k : ℕ) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.IsKPlanarDrawing k ν γ =
      (G.IsSimpleDrawing ν γ ∧ ∀ e ∈ G.edgeSet, G.edgeCrossingCount ν γ e ≤ k) := by
  unfold IsKPlanarDrawing; rfl

@[simp, grind =]
theorem isKPlanarDrawing_iff {G : SimpleGraph V} {k : ℕ} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsKPlanarDrawing k ν γ ↔
      G.IsSimpleDrawing ν γ ∧ ∀ e ∈ G.edgeSet, G.edgeCrossingCount ν γ e ≤ k := by
  unfold IsKPlanarDrawing; rfl

/-- A graph is *$k$-planar* if it admits a $k$-planar drawing. -/
def IsKPlanar (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsKPlanarDrawing k ν γ

/-- Definitional expansion of `SimpleGraph.IsKPlanar`. -/
theorem isKPlanar_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKPlanar k =
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsKPlanarDrawing k ν γ := by
  unfold IsKPlanar; rfl

@[simp, grind =]
theorem isKPlanar_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKPlanar k ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsKPlanarDrawing k ν γ := by
  unfold IsKPlanar; rfl

/-- A $k$-planar graph is also $k'$-planar for $k ≤ k'$. -/
theorem IsKPlanar.mono_k {G : SimpleGraph V} {k k' : ℕ} (h : G.IsKPlanar k) (hle : k ≤ k') :
    G.IsKPlanar k' := by
  rw [isKPlanar_iff] at h ⊢
  obtain ⟨ν, γ, hD⟩ := h
  rw [isKPlanarDrawing_iff] at hD
  exact ⟨ν, γ, isKPlanarDrawing_iff.mpr ⟨hD.1, fun e he ↦ (hD.2 e he).trans hle⟩⟩

/-- The restriction of a $k$-planar drawing to a spanning subgraph is $k$-planar. -/
theorem IsKPlanarDrawing.mono [Finite V] {H G : SimpleGraph V} {k : ℕ}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hDK : G.IsKPlanarDrawing k ν γ) (hle : H ≤ G) :
    H.IsKPlanarDrawing k ν (fun _ _ h ↦ γ (hle h)) := by
  obtain ⟨hD, hbound⟩ := isKPlanarDrawing_iff.mp hDK
  refine isKPlanarDrawing_iff.mpr ⟨hD.mono hle, fun e he ↦ ?_⟩
  have hb := hbound e (edgeSet_mono hle he)
  rw [edgeCrossingCount_def] at hb ⊢
  refine (Set.ncard_le_ncard ?_ (hD.finite_edgeCrossingIncidences e)).trans hb
  rintro ⟨p, z⟩ ⟨⟨u, v, u', v', h₁, h₂, rfl, hne, hz⟩, hmem⟩
  exact ⟨⟨u, v, u', v', hle h₁, hle h₂, rfl, hne, hz⟩, hmem⟩

/-- A spanning subgraph of a finite $k$-planar graph is $k$-planar. -/
theorem IsKPlanar.mono_graph [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) {k : ℕ}
    (h : G.IsKPlanar k) : H.IsKPlanar k := by
  rw [isKPlanar_iff] at h ⊢
  obtain ⟨ν, γ, hDK⟩ := h
  exact ⟨ν, _, hDK.mono hle⟩

/-- Any finite graph with `topologicalCrossingNumber ≤ k` is topologically `k`-planar. -/
theorem isKPlanar_of_topologicalCrossingNumber_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcr : G.topologicalCrossingNumber ≤ k) : G.IsKPlanar k := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isSimpleDrawing_crossingCount_eq
  exact isKPlanar_iff.mpr ⟨ν, γ, isKPlanarDrawing_iff.mpr
    ⟨hD, fun e _ ↦ (hD.edgeCrossingCount_le_crossingCount e).trans (hcount ▸ hcr)⟩⟩

/-- A finite graph is $0$-planar iff it is planar. -/
theorem isKPlanar_zero_iff_isTopologicallyPlanar [Finite V] (G : SimpleGraph V) :
    G.IsKPlanar 0 ↔ G.IsTopologicallyPlanar := by
  refine ⟨fun hk ↦ ?_, fun hplan ↦
    isKPlanar_of_topologicalCrossingNumber_le
      ((isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero G).mp hplan).le⟩
  obtain ⟨ν, γ, hDK⟩ := isKPlanar_iff.mp hk
  obtain ⟨hD, h0⟩ := isKPlanarDrawing_iff.mp hDK
  cases nonempty_fintype V; classical
  have hsum := hD.sum_edgeCrossingCount_eq_two_mul_crossingCount
  have hzero_sum : ∑ e ∈ G.edgeFinset, G.edgeCrossingCount ν γ e = 0 :=
    Finset.sum_eq_zero fun e he ↦ Nat.eq_zero_of_le_zero (h0 e (mem_edgeFinset.mp he))
  have hc0 : G.crossingCount ν γ = 0 := by omega
  exact (isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero G).mpr
    (Nat.eq_zero_of_le_zero (hc0 ▸ hD.topologicalCrossingNumber_le))

/-- The crossing number of a finite $k$-planar graph with $m$ edges is at most $km/2$. -/
theorem IsKPlanar.two_mul_topologicalCrossingNumber_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsKPlanar k) :
    2 * G.topologicalCrossingNumber ≤ k * G.edgeSet.ncard := by
  cases nonempty_fintype V; classical
  obtain ⟨ν, γ, hDK⟩ := isKPlanar_iff.mp h
  obtain ⟨hD, hbound⟩ := isKPlanarDrawing_iff.mp hDK
  have hle_sum : ∑ e ∈ G.edgeFinset, G.edgeCrossingCount ν γ e ≤ ∑ _ ∈ G.edgeFinset, k :=
    Finset.sum_le_sum fun e he ↦ hbound e (mem_edgeFinset.mp he)
  rw [hD.sum_edgeCrossingCount_eq_two_mul_crossingCount, Finset.sum_const, smul_eq_mul,
    mul_comm _ k, ← Set.ncard_coe_finset, coe_edgeFinset] at hle_sum
  exact (Nat.mul_le_mul_left 2 hD.topologicalCrossingNumber_le).trans hle_sum

/-- The complete graph $K_5$ is topologically $1$-planar (`cr(K_5) = 1`). -/
theorem isKPlanar_completeGraph_fin5_one : (completeGraph (Fin 5)).IsKPlanar 1 :=
  isKPlanar_of_topologicalCrossingNumber_le topologicalCrossingNumber_completeGraph_fin5.le

/-- The complete graph $K_5$ is not $0$-planar. -/
theorem not_isKPlanar_completeGraph_fin5_zero : ¬ (completeGraph (Fin 5)).IsKPlanar 0 := by
  rw [isKPlanar_zero_iff_isTopologicallyPlanar,
    isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero,
    topologicalCrossingNumber_completeGraph_fin5]
  decide

/-- The complete graph $K_{11}$ is not topologically $1$-planar (`55 > 6 * 11 - 12`). -/
theorem not_isKPlanar_completeGraph_fin11_one : ¬ (completeGraph (Fin 11)).IsKPlanar 1 := by
  intro h1
  have hcr := h1.two_mul_topologicalCrossingNumber_le
  have heul := ncard_edgeSet_add_six_le_topologicalCrossingNumber (completeGraph (Fin 11))
    (by simp)
  have hedge : (completeGraph (Fin 11)).edgeSet.ncard = 55 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hcard : Nat.card (Fin 11) = 11 := by simp
  omega

/-- Nontrivial positive witness for `SimpleGraph.IsKPlanarDrawing`. -/
theorem exists_nontrivial_isKPlanarDrawing :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (k : ℕ) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), G.IsKPlanarDrawing k ν γ := by
  obtain ⟨ν, γ, h⟩ := isKPlanar_iff.mp isKPlanar_completeGraph_fin5_one
  exact ⟨Fin 5, inferInstance, completeGraph (Fin 5), 1, ν, γ, h⟩

/-- Nontrivial negative witness for `SimpleGraph.IsKPlanarDrawing`. -/
theorem exists_nontrivial_not_isKPlanarDrawing :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (k : ℕ) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), ¬ G.IsKPlanarDrawing k ν γ := by
  obtain ⟨V, hnt, G, ν, γ, hnot⟩ := exists_nontrivial_not_isSimpleDrawing
  exact ⟨V, hnt, G, 0, ν, γ, fun h ↦ hnot (isKPlanarDrawing_iff.mp h).1⟩

/-- Nontrivial positive witness for `SimpleGraph.IsKPlanar`. -/
theorem exists_nontrivial_isKPlanar :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (k : ℕ), G.IsKPlanar k :=
  ⟨Fin 5, inferInstance, completeGraph (Fin 5), 1, isKPlanar_completeGraph_fin5_one⟩

/-- Nontrivial negative witness for `SimpleGraph.IsKPlanar`. -/
theorem exists_nontrivial_not_isKPlanar :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (k : ℕ), ¬ G.IsKPlanar k :=
  ⟨Fin 11, inferInstance, completeGraph (Fin 11), 1, not_isKPlanar_completeGraph_fin11_one⟩

end KPlanarDrawings

/-! ### Deleting edges with more than $k$ crossings -/

section GreedyKPlanarReduction

variable {V : Type*}

/-- Deleting `e₀` decreases the number of crossings by at least the number of
crossings on `e₀`. -/
theorem IsSimpleDrawing.crossingCount_deleteEdges_add_edgeCrossingCount_le [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) (e₀ : Sym2 V) :
    (G.deleteEdges {e₀}).crossingCount ν (fun _ _ h ↦ γ (G.deleteEdges_le {e₀} h)) +
      G.edgeCrossingCount ν γ e₀ ≤ G.crossingCount ν γ := by
  let hle := G.deleteEdges_le {e₀}
  let S' := crossingIncidenceSet (G.deleteEdges {e₀}) ν (fun _ _ h ↦ γ (hle h))
  let E₀ := {q : Sym2 (Sym2 V) × ℂ | q ∈ crossingIncidenceSet G ν γ ∧ e₀ ∈ q.1}
  have hsub' : S' ⊆ crossingIncidenceSet G ν γ := by
    rintro ⟨p, z⟩ ⟨u, v, u', v', h₁, h₂, rfl, hne, hz⟩
    exact ⟨u, v, u', v', hle h₁, hle h₂, rfl, hne, hz⟩
  have hdisj : Disjoint S' E₀ := by
    rw [Set.disjoint_left]
    rintro ⟨p, z⟩ ⟨u, v, u', v', h₁, h₂, rfl, -, -⟩ ⟨-, hmem⟩
    rcases Sym2.mem_iff.mp hmem with heq | heq
    · have he : e₀ ∈ (G.deleteEdges {e₀}).edgeSet := heq ▸ h₁
      rw [edgeSet_deleteEdges] at he; exact he.2 rfl
    · have he : e₀ ∈ (G.deleteEdges {e₀}).edgeSet := heq ▸ h₂
      rw [edgeSet_deleteEdges] at he; exact he.2 rfl
  have hfinG := finite_crossingIncidenceSet hD
  rw [crossingCount_eq_ncard_crossingIncidenceSet, edgeCrossingCount_def,
    crossingCount_eq_ncard_crossingIncidenceSet]
  change S'.ncard + E₀.ncard ≤ (crossingIncidenceSet G ν γ).ncard
  rw [← Set.ncard_union_eq hdisj (hfinG.subset hsub') (hfinG.subset fun _ hq ↦ hq.1)]
  exact Set.ncard_le_ncard (Set.union_subset hsub' fun _ hq ↦ hq.1) hfinG

/-- Deleting edges with more than $k$ crossings gives a $k$-planar spanning subgraph
`H` of `G`. We lose at least $k+1$ crossings for each edge we delete. -/
theorem exists_le_isKPlanar_of_isSimpleDrawing [Finite V] {G : SimpleGraph V} (k : ℕ)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) :
    ∃ H ≤ G, H.IsKPlanar k ∧ H.edgeSet.ncard ≤ G.edgeSet.ncard ∧
      (k + 1) * (G.edgeSet.ncard - H.edgeSet.ncard) + H.topologicalCrossingNumber ≤
        G.crossingCount ν γ := by
  suffices hind : ∀ m : ℕ, ∀ (G' : SimpleGraph V) (hG' : G' ≤ G),
      G'.edgeSet.ncard = m →
      ∃ H ≤ G', H.IsKPlanar k ∧ H.edgeSet.ncard ≤ G'.edgeSet.ncard ∧
        (k + 1) * (G'.edgeSet.ncard - H.edgeSet.ncard) + H.topologicalCrossingNumber ≤
          G'.crossingCount ν (fun _ _ h ↦ γ (hG' h)) from
    hind G.edgeSet.ncard G le_rfl rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G' hG' hm
    let γ' : ∀ ⦃u v : V⦄, G'.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (hG' h)
    have hD' : G'.IsSimpleDrawing ν γ' := hD.mono hG'
    by_cases hall : ∀ e ∈ G'.edgeSet, G'.edgeCrossingCount ν γ' e ≤ k
    · refine ⟨G', le_rfl, isKPlanar_iff.mpr ⟨ν, γ', isKPlanarDrawing_iff.mpr ⟨hD', hall⟩⟩,
        le_rfl, ?_⟩
      simpa using hD'.topologicalCrossingNumber_le
    · push Not at hall
      obtain ⟨e₀, he₀, hgt⟩ := hall
      let G'' := G'.deleteEdges {e₀}
      have hle'' : G'' ≤ G' := G'.deleteEdges_le {e₀}
      have hG'' : G'' ≤ G := hle''.trans hG'
      have hdel : G''.edgeSet.ncard + 1 = G'.edgeSet.ncard := by
        rw [edgeSet_deleteEdges]
        exact Set.ncard_sdiff_singleton_add_one he₀ (Set.toFinite _)
      have hlt : G''.edgeSet.ncard < m := by omega
      have hcr_step := hD'.crossingCount_deleteEdges_add_edgeCrossingCount_le e₀
      obtain ⟨H, hHG'', hHk, hHcard, hHcr⟩ := ih G''.edgeSet.ncard hlt G'' hG'' rfl
      refine ⟨H, hHG''.trans hle'', hHk, hHcard.trans (by omega), ?_⟩
      dsimp only [G'', γ', hle'', hG''] at hcr_step hHcr hgt hdel hHcard ⊢
      have hsub_eq : G'.edgeSet.ncard - H.edgeSet.ncard =
          ((G'.deleteEdges {e₀}).edgeSet.ncard - H.edgeSet.ncard) + 1 := by omega
      rw [hsub_eq, Nat.mul_add, Nat.mul_one]
      omega

/-- Every finite simple graph `G` contains a spanning $k$-planar subgraph `H ≤ G` satisfying
`(k + 1) * (|E(G)| - |E(H)|) + H.topologicalCrossingNumber ≤ G.topologicalCrossingNumber`. -/
theorem exists_le_isKPlanar_topologicalCrossingNumber [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ H ≤ G, H.IsKPlanar k ∧ H.edgeSet.ncard ≤ G.edgeSet.ncard ∧
      (k + 1) * (G.edgeSet.ncard - H.edgeSet.ncard) + H.topologicalCrossingNumber ≤
        G.topologicalCrossingNumber := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isSimpleDrawing_crossingCount_eq
  rw [← hcount]; exact exists_le_isKPlanar_of_isSimpleDrawing k hD

end GreedyKPlanarReduction

/-! ### Sampling vertices independently -/

section BernoulliTopologicalCrossing

private lemma sum_powerset_bernoulli_one {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_powerset_insert hx, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun A hA ↦ ?_) ih
    have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
    have hnot : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
    have h2 : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hnot
    have h1 : (insert x s).card - A.card = s.card - A.card + 1 := by
      rw [Finset.card_insert_of_notMem hx]; omega
    have h3 : (insert x s).card - (insert x A).card = s.card - A.card := by
      rw [Finset.card_insert_of_notMem hx, h2]; omega
    rw [h3, h1, h2, pow_add, pow_add]; ring

private lemma sum_powerset_superset_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (T : Finset V) :
    (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) = p ^ T.card := by
  let U : Finset V := Finset.univ \ T
  have hUcard : U.card = Fintype.card V - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij : (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) =
      ∑ A ∈ U.powerset, p ^ T.card * (p ^ A.card * (1 - p) ^ (U.card - A.card)) := by
    refine Finset.sum_bij (fun S _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ S) Subset.rfl)
    · intro S₁ hS₁ S₂ hS₂ heq; rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁.2, heq, Finset.union_sdiff_of_subset hS₂.2]
    · intro A hA
      have hdisj : Disjoint T A :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hA) disjoint_sdiff_self_right
      exact ⟨T ∪ A, by simp, Finset.union_sdiff_cancel_left hdisj⟩
    · intro S hS; rw [Finset.mem_filter] at hS
      have hcard : S.card = T.card + (S \ T).card := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hS.2]
        exact Finset.card_union_of_disjoint disjoint_sdiff_self_right
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      have hsub : Fintype.card V - S.card = U.card - (S \ T).card := by omega
      rw [hsub, hcard, pow_add]; ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_bernoulli_one, mul_one]

private lemma sum_powerset_bernoulli_card_filter {V ι : Type*} [Fintype V] [DecidableEq V]
    (F : Finset ι) (T : ι → Finset V) (k : ℕ) (hk : ∀ i ∈ F, (T i).card = k) (p : ℝ) :
    ∑ S ∈ (Finset.univ : Finset V).powerset,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
        ((F.filter fun i ↦ T i ⊆ S).card : ℝ) = p ^ k * (F.card : ℝ) := by
  calc
    ∑ S ∈ (Finset.univ : Finset V).powerset,
        p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
          ((F.filter fun i ↦ T i ⊆ S).card : ℝ) =
        ∑ S ∈ (Finset.univ : Finset V).powerset, ∑ i ∈ F,
          if T i ⊆ S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ∑ i ∈ F, ∑ S ∈ (Finset.univ : Finset V).powerset with T i ⊆ S,
          p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ i ∈ F, p ^ k :=
      Finset.sum_congr rfl fun i hi ↦ by rw [sum_powerset_superset_eq_pow, hk i hi]
    _ = p ^ k * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma induce_crossing_le_of_linear {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ)
    (incFinset : Finset (Sym2 (Sym2 V) × ℂ))
    (hinc : ∀ q, q ∈ incFinset ↔ q ∈ crossingIncidenceSet G ν γ) {a b : ℝ} (S : Finset V)
    (hlin : a * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) - b * (Nat.card (S : Set V) : ℝ) ≤
      ((G.induce (S : Set V)).topologicalCrossingNumber : ℝ)) :
    a * ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
        b * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ) ≤
      ((incFinset.filter fun q ↦ q.1.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) := by
  have hval : Injective (Subtype.val : ↑(S : Set V) → V) := Subtype.val_injective
  have hedge : (G.induce (S : Set V)).edgeSet.ncard =
      (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hval), ← Set.ncard_coe_finset]
    congr 1; ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
    exact ⟨fun ⟨e', he', hme⟩ ↦ by
      subst hme; induction e' using Sym2.ind with | _ u v =>
      refine ⟨he', fun w hw ↦ ?_⟩
      obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw); exact x.property,
      fun ⟨he, hsub⟩ ↦ by
        induction e using Sym2.ind with | _ u v =>
        exact ⟨s(⟨u, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))⟩,
          ⟨v, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))⟩), he, rfl⟩⟩
  have hvert : Nat.card (S : Set V) =
      ((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; congr 1; ext v; simp
  have hcr : (G.induce (S : Set V)).crossingCount (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) ≤
      (incFinset.filter fun q ↦ q.1.toFinset.biUnion Sym2.toFinset ⊆ S).card := by
    let φ : Sym2 (Sym2 ↑(S : Set V)) × ℂ → Sym2 (Sym2 V) × ℂ :=
      Prod.map (Sym2.map (Sym2.map Subtype.val)) id
    have hφ : Injective φ :=
      (Sym2.map.injective (Sym2.map.injective hval)).prodMap injective_id
    rw [crossingCount_eq_ncard_crossingIncidenceSet, ← Set.ncard_coe_finset]
    refine (Set.ncard_image_of_injective _ hφ).symm.trans_le
      (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
    rintro _ ⟨⟨p, z⟩, ⟨u, v, u', v', h, h', rfl, hne, hz⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, hinc]
    refine ⟨⟨u.val, v.val, u'.val, v'.val, h, h', by simp [φ], sym2_map_ne_of_ne hval hne, hz⟩,
      fun w hw ↦ ?_⟩
    simp only [φ, Prod.map_apply, id_eq, Finset.mem_biUnion, Sym2.mem_toFinset] at hw
    rcases hw with ⟨e, he, hwe⟩
    obtain ⟨_, -, rfl⟩ := Sym2.mem_map.mp he; obtain ⟨x, -, rfl⟩ :=
        Sym2.mem_map.mp hwe; exact x.property
  rw [← hedge, ← hvert]
  exact hlin.trans
    ((Nat.cast_le.mpr (hD.induce (S : Set V)).topologicalCrossingNumber_le).trans
      (Nat.cast_le.mpr hcr))

/-- Suppose $\operatorname{cr}(H) ≥ a|E(H)| - b|V(H)|$ for every induced subgraph $H$
of $G$. Retaining each vertex independently with probability $p$ and taking expectations
gives $p^4\operatorname{cr}(G) ≥ ap^2|E(G)| - bp|V(G)|$.

The exponent four comes from the fact that the two edges at a crossing have four distinct
endpoints, all of which must be retained for the crossing to survive. -/
theorem bernoulli_topologicalCrossingNumber_of_linear {V : Type*} [Finite V] (G : SimpleGraph V)
    {a b p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hlin : ∀ S : Set V,
      a * ((G.induce S).edgeSet.ncard : ℝ) - b * (Nat.card S : ℝ) ≤
        ((G.induce S).topologicalCrossingNumber : ℝ)) :
    a * p ^ 2 * (G.edgeSet.ncard : ℝ) - b * p * (Nat.card V : ℝ) ≤
      p ^ 4 * (G.topologicalCrossingNumber : ℝ) := by
  cases nonempty_fintype V; classical
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isSimpleDrawing_crossingCount_eq
  let incFinset : Finset (Sym2 (Sym2 V) × ℂ) := (finite_crossingIncidenceSet hD).toFinset
  have hinc : ∀ q, q ∈ incFinset ↔ q ∈ crossingIncidenceSet G ν γ :=
    fun _ ↦ Set.Finite.mem_toFinset _
  have hcr_card : incFinset.card = G.topologicalCrossingNumber :=
    (Set.ncard_coe_finset incFinset).symm.trans
      ((congrArg Set.ncard (Set.Finite.coe_toFinset _)).trans hcount)
  let w : Finset V → ℝ := fun S ↦ p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)
  have hsum : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (a * ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          b * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) ≤
      ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        ((incFinset.filter fun q ↦ q.1.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) :=
    Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left
      (induce_crossing_le_of_linear hD incFinset hinc S (hlin (S : Set V)))
      (mul_nonneg (pow_nonneg hp₀ S.card) (pow_nonneg (sub_nonneg.mpr hp₁) _))
  have he2 := sum_powerset_bernoulli_card_filter G.edgeFinset Sym2.toFinset 2
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have hset : s(u, v).toFinset = {u, v} := by ext x; simp
      rw [hset, Finset.card_pair (G.ne_of_adj (mem_edgeFinset.mp he))]) p
  have hv1 := sum_powerset_bernoulli_card_filter (Finset.univ : Finset V)
    (fun v ↦ ({v} : Finset V)) 1 (fun _ _ ↦ Finset.card_singleton _) p
  have hq4 := sum_powerset_bernoulli_card_filter incFinset
    (fun q ↦ q.1.toFinset.biUnion Sym2.toFinset) 4
    (fun q hq ↦ by
      obtain ⟨u, v, u', v', h, h', hq1, hne, hz⟩ := (hinc q).mp hq
      have hc : G.EdgePairCrosses ν γ s(s(u, v), s(u', v')) :=
        ⟨u, v, u', v', h, h', rfl, hne, q.2, hz⟩
      rw [hq1, ← Set.ncard_coe_finset, ← hD.isGoodDrawing.ncard_endpoints_of_edgePairCrosses hc]
      congr 1; ext x; simp) p
  have hm : G.edgeSet.ncard = G.edgeFinset.card := by rw [← coe_edgeFinset G, Set.ncard_coe_finset]
  have hn : Nat.card V = (Finset.univ : Finset V).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hsub : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (a * ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          b * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) =
      a * p ^ 2 * (G.edgeSet.ncard : ℝ) - b * p * (Nat.card V : ℝ) := by
    rw [pow_one] at hv1
    rw [hm, hn, mul_assoc a (p ^ 2), mul_assoc b p, ← he2, ← hv1, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by dsimp [w]; ring
  dsimp [w] at hsum hsub; rw [hsub, hq4, hcr_card] at hsum; exact hsum

/-- The crossing lemma for a graph on $n > 0$ vertices with $m ≥ 3bn/(2a)$ edges, given
a linear bound with coefficients $a,b > 0$ on all its induced subgraphs.

Taking $p = 3bn/(2am)$ in `bernoulli_topologicalCrossingNumber_of_linear` gives the
lower bound $\frac{4a^3}{27b^2}\frac{m^3}{n^2}$ on the crossing number. -/
theorem mul_pow_three_div_le_topologicalCrossingNumber_of_linear {V : Type*} [Finite V]
    (G : SimpleGraph V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < Nat.card V)
    (hm : (3 * b / (2 * a)) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ))
    (hlin : ∀ S : Set V,
      a * ((G.induce S).edgeSet.ncard : ℝ) - b * (Nat.card S : ℝ) ≤
        ((G.induce S).topologicalCrossingNumber : ℝ)) :
    (4 * a ^ 3 / (27 * b ^ 2)) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by
  have hn_pos : (0 : ℝ) < (Nat.card V : ℝ) := Nat.cast_pos.mpr hn
  have hthresh_pos : 0 < (3 * b / (2 * a)) * (Nat.card V : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := hthresh_pos.trans_le hm
  let p : ℝ := (3 * b / (2 * a)) * (Nat.card V : ℝ) / (G.edgeSet.ncard : ℝ)
  have hp_mul : p * (G.edgeSet.ncard : ℝ) = (3 * b / (2 * a)) * (Nat.card V : ℝ) :=
    div_mul_cancel₀ _ hm_pos.ne'
  have hbern := mul_le_mul_of_nonneg_right
    (bernoulli_topologicalCrossingNumber_of_linear G (p := p) (by positivity)
      ((div_le_one hm_pos).mpr hm) hlin)
    (pow_nonneg hm_pos.le 4)
  have hlhs : (a * p ^ 2 * (G.edgeSet.ncard : ℝ) - b * p * (Nat.card V : ℝ)) *
      (G.edgeSet.ncard : ℝ) ^ 4 =
      (3 * b ^ 2 / (4 * a)) * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 := by
    calc
      (a * p ^ 2 * (G.edgeSet.ncard : ℝ) - b * p * (Nat.card V : ℝ)) *
          (G.edgeSet.ncard : ℝ) ^ 4 =
          (a * (p * (G.edgeSet.ncard : ℝ)) ^ 2 -
            b * (p * (G.edgeSet.ncard : ℝ)) * (Nat.card V : ℝ)) *
            (G.edgeSet.ncard : ℝ) ^ 3 := by ring
      _ = (3 * b ^ 2 / (4 * a)) * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 := by
          rw [hp_mul]; field_simp [ha.ne']; ring
  have hrhs : p ^ 4 * (G.topologicalCrossingNumber : ℝ) * (G.edgeSet.ncard : ℝ) ^ 4 =
      (81 * b ^ 4 / (16 * a ^ 4)) * (Nat.card V : ℝ) ^ 4 *
        (G.topologicalCrossingNumber : ℝ) := by
    calc
      p ^ 4 * (G.topologicalCrossingNumber : ℝ) * (G.edgeSet.ncard : ℝ) ^ 4 =
          (p * (G.edgeSet.ncard : ℝ)) ^ 4 * (G.topologicalCrossingNumber : ℝ) := by ring
      _ = (81 * b ^ 4 / (16 * a ^ 4)) * (Nat.card V : ℝ) ^ 4 *
            (G.topologicalCrossingNumber : ℝ) := by
          rw [hp_mul]; field_simp [ha.ne']; ring
  rw [hlhs, hrhs] at hbern
  rw [div_le_iff₀ (pow_pos hn_pos 2)]
  have hpos_factor : 0 < (81 * b ^ 4 / (16 * a ^ 4)) * (Nat.card V : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos_factor
  calc
    (81 * b ^ 4 / (16 * a ^ 4)) * (Nat.card V : ℝ) ^ 2 *
        ((4 * a ^ 3 / (27 * b ^ 2)) * (G.edgeSet.ncard : ℝ) ^ 3) =
        (3 * b ^ 2 / (4 * a)) * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 := by
      field_simp [ha.ne', hb.ne']; ring
    _ ≤ (81 * b ^ 4 / (16 * a ^ 4)) * (Nat.card V : ℝ) ^ 4 *
          (G.topologicalCrossingNumber : ℝ) := hbern
    _ = (81 * b ^ 4 / (16 * a ^ 4)) * (Nat.card V : ℝ) ^ 2 *
          ((G.topologicalCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2) := by ring

end BernoulliTopologicalCrossing

end SimpleGraph
