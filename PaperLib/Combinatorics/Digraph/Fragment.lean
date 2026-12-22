module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RootedForest
public import TauCeti.Combinatorics.Digraph.Connectivity

/-!
# Directed Fragments, Critical Arcs, and Mader's Fragment Theorems

This module formalizes W. Mader's directed fragment theory (*J. Combin. Theory Ser. B* **38**
(1985), 102–117; *J. Graph Theory* **39** (2002), 129–144) on `Digraph V`:

1. **Arc-set slices and cut counts**: `Digraph.arcSetBetween`, `Digraph.setArcCountBetween`,
   converse duality, disjoint additivity, and degree slice sums.
2. **Vertex-strong connectivity, boundary bounds, and fragments**: converse and isomorphism
   invariance of `TauCeti.IsVertexStrong` and `TauCeti.vertexStrongConnectivity`, finite
   induced-complement characterization, boundary and loopless degree bounds,
   `Digraph.IsPosFragment`, `Digraph.IsNegFragment`, and the complementary fragment theorem.
3. **$k$-critical arcs, minimal $k$-vertex-strong connectivity, and separating triples**:
   `Digraph.IsCriticalArc`, `Digraph.IsMinimallyStrong`, `(k - 1)`-vertex-strong preservation under
   single-arc deletion (`Digraph.isVertexStrong_pred_deleteArc`), `Digraph.IsArcSepTriple`, and
   existence for every $k$-critical arc (`Digraph.exists_isArcSepTriple_of_isCriticalArc`).
4. **Mader's three fragment theorems**: same-endpoint disjointness & strict cross-fragment size
   inequalities (Mader 2002), the heavy bipartite forest theorem & linear heavy-arc bound
   (Mader 1985), and the degree-$2$ fragment theorem (Mader 2002).
5. **Positive and negative witnesses**:
   `Digraph.isMinimallyStrong_completeBipartiteGraph_two_two` and
   `Digraph.not_isMinimallyStrong_toDigraph_top_fin_four`.

## Main declarations

- `Digraph.arcSetBetween`, `Digraph.setArcCountBetween`,
  `Digraph.sum_ncard_outNeighborSet_inter_eq_setArcCountBetween`,
  `Digraph.sum_ncard_inNeighborSet_inter_eq_setArcCountBetween`,
  `Digraph.sum_outDegree_mem_eq_setArcCountBetween_univ`,
  `Digraph.sum_inDegree_mem_eq_setArcCountBetween_univ`
- `Digraph.isVertexStrong_reverse`, `Digraph.Iso.isVertexStrong_congr`,
  `Digraph.vertexStrongConnectivity_reverse`, `Digraph.Iso.vertexStrongConnectivity_eq`,
  `Digraph.isVertexStrong_iff_card_and_induce_compl`,
  `Digraph.le_ncard_extBoundary_of_isVertexStrong`, `Digraph.le_ncard_inBoundary_of_isVertexStrong`,
  `Digraph.IsLoopless.le_outDegree_of_isVertexStrong`,
  `Digraph.IsLoopless.le_inDegree_of_isVertexStrong`
- `Digraph.IsPosFragment`, `Digraph.IsNegFragment`, `Digraph.isNegFragment_iff_reverse`,
  `Digraph.IsPosFragment.inBoundary_compl_eq`, `Digraph.IsPosFragment.isNegFragment_compl`
- `Digraph.IsCriticalArc`, `Digraph.IsMinimallyStrong`, `Digraph.isVertexStrong_pred_deleteArc`,
  `Digraph.vertexStrongConnectivity_deleteArc_of_isCriticalArc`, `Digraph.IsArcSepTriple`,
  `Digraph.IsArcSepTriple.one_le_k`, `Digraph.exists_isArcSepTriple_of_isCriticalArc`
- `Digraph.IsArcSepTriple.disjoint_pos_of_same_head`,
  `Digraph.IsArcSepTriple.disjoint_neg_of_same_tail`,
  `Digraph.IsArcSepTriple.ncard_pos_add_le_of_heavy_same_head`,
  `Digraph.IsArcSepTriple.ncard_pos_lt_neg_of_heavy_same_head`,
  `Digraph.IsArcSepTriple.ncard_neg_lt_pos_of_heavy_same_tail`
- `Digraph.bipartiteRep`, `Digraph.heavyArcSet`, `Digraph.heavySubdigraph`,
  `Digraph.heavyBipartiteGraph`, `Digraph.heavyBipartiteGraphEmbedding_apply`,
  `Digraph.isAcyclic_bipartiteRep_heavySubdigraph`, `Digraph.isAcyclic_heavyBipartiteGraph`,
  `Digraph.ncard_heavyArcSet_le_of_pos`
- `Digraph.IsMinimallyStrong.nonempty_inter_inDegree_two_of_heavy`,
  `Digraph.IsMinimallyStrong.nonempty_inter_outDegree_two_of_heavy`,
  `Digraph.isMinimallyStrong_completeBipartiteGraph_two_two`,
  `Digraph.not_isMinimallyStrong_toDigraph_top_fin_four`

## References

* Junran Yu, Gregory Gutin, Hong-Jian Lai, Xiaoyan Zhang, *Sharp bounds and extremal structure
  of minimally strongly $k$-connected digraphs*, arXiv:2610.14979 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section ArcSetBetween
variable {V : Type*}

/-- The set `A_D(U, W)` of directed arcs of `D` with tail in `U` and head in `W`. -/
def arcSetBetween (D : Digraph V) (U W : Set V) : Set (V × V) :=
  {p | p.1 ∈ U ∧ p.2 ∈ W ∧ D.Adj p.1 p.2}

/-- Definitional unfolding of `Digraph.arcSetBetween`. -/
lemma arcSetBetween_def (D : Digraph V) (U W : Set V) :
    D.arcSetBetween U W = {p | p.1 ∈ U ∧ p.2 ∈ W ∧ D.Adj p.1 p.2} := rfl

/-- Membership characterization for `Digraph.arcSetBetween`. -/
@[simp, grind =] theorem mem_arcSetBetween_iff {D : Digraph V} {U W : Set V} {p : V × V} :
    p ∈ D.arcSetBetween U W ↔ p.1 ∈ U ∧ p.2 ∈ W ∧ D.Adj p.1 p.2 := .rfl

/-- Arc reversal swaps the source and target sets of `arcSetBetween` via `Prod.swap`. -/
theorem arcSetBetween_reverse (D : Digraph V) (U W : Set V) :
    D.reverse.arcSetBetween U W = Prod.swap ⁻¹' D.arcSetBetween W U := by
  ext ⟨x, y⟩; simp [and_left_comm]

/-- Every arc-set slice `D.arcSetBetween U W` is contained in `D.arcSet`. -/
theorem arcSetBetween_subset_arcSet (D : Digraph V) (U W : Set V) :
    D.arcSetBetween U W ⊆ D.arcSet := fun _ h ↦ h.2.2

/-- The arc-set slice across `Set.univ` and `Set.univ` recovers `D.arcSet`. -/
@[simp] theorem arcSetBetween_univ_univ (D : Digraph V) :
    D.arcSetBetween Set.univ Set.univ = D.arcSet := by ext; simp

/-- `arcSetBetween` distributes over binary unions in its first argument. -/
theorem arcSetBetween_union_left (D : Digraph V) (U₁ U₂ W : Set V) :
    D.arcSetBetween (U₁ ∪ U₂) W = D.arcSetBetween U₁ W ∪ D.arcSetBetween U₂ W := by
  ext ⟨x, y⟩; simp only [mem_arcSetBetween_iff, Set.mem_union]; tauto

/-- `arcSetBetween` distributes over binary unions in its second argument. -/
theorem arcSetBetween_union_right (D : Digraph V) (U W₁ W₂ : Set V) :
    D.arcSetBetween U (W₁ ∪ W₂) = D.arcSetBetween U W₁ ∪ D.arcSetBetween U W₂ := by
  ext ⟨x, y⟩; simp only [mem_arcSetBetween_iff, Set.mem_union]; tauto

/-- The number `|A_D(U, W)|` of directed arcs of a finite digraph `D` from `U : Set V` to
`W : Set V`. -/
noncomputable def setArcCountBetween [Finite V] (D : Digraph V) (U W : Set V) : ℕ :=
  (Set.toFinite (D.arcSetBetween U W)).toFinset.card

/-- Definitional unfolding of `Digraph.setArcCountBetween`. -/
lemma setArcCountBetween_def [Finite V] (D : Digraph V) (U W : Set V) :
    D.setArcCountBetween U W = (D.arcSetBetween U W).ncard :=
  (Set.ncard_eq_toFinset_card (D.arcSetBetween U W) (Set.toFinite _)).symm

/-- Arc reversal swaps the arguments of `setArcCountBetween`. -/
@[simp] theorem setArcCountBetween_reverse [Finite V] (D : Digraph V) (U W : Set V) :
    D.reverse.setArcCountBetween U W = D.setArcCountBetween W U := by
  rw [setArcCountBetween_def, setArcCountBetween_def, arcSetBetween_reverse]
  have himg : Prod.swap '' D.arcSetBetween W U = Prod.swap ⁻¹' D.arcSetBetween W U := by
    ext ⟨x, y⟩; simp [Prod.swap]
  rw [← himg, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- `setArcCountBetween` is additive over disjoint unions in the first argument. -/
theorem setArcCountBetween_union_left_of_disjoint [Finite V] (D : Digraph V) {U₁ U₂ : Set V}
    (h : Disjoint U₁ U₂) (W : Set V) :
    D.setArcCountBetween (U₁ ∪ U₂) W =
      D.setArcCountBetween U₁ W + D.setArcCountBetween U₂ W := by
  simp_rw [setArcCountBetween_def]
  rw [arcSetBetween_union_left]
  exact Set.ncard_union_eq
    (Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp h hp₁.1 hp₂.1)
    (Set.toFinite _) (Set.toFinite _)

/-- `setArcCountBetween` is additive over disjoint unions in the second argument. -/
theorem setArcCountBetween_union_right_of_disjoint [Finite V] (D : Digraph V) (U : Set V)
    {W₁ W₂ : Set V} (h : Disjoint W₁ W₂) :
    D.setArcCountBetween U (W₁ ∪ W₂) =
      D.setArcCountBetween U W₁ + D.setArcCountBetween U W₂ := by
  rw [← setArcCountBetween_reverse, setArcCountBetween_union_left_of_disjoint D.reverse h U,
    setArcCountBetween_reverse, setArcCountBetween_reverse]

/-- Across `Set.univ` and `Set.univ`, `setArcCountBetween` equals `D.arcCount`. -/
@[simp] theorem setArcCountBetween_univ_univ [Fintype V] (D : Digraph V) :
    D.setArcCountBetween Set.univ Set.univ = D.arcCount := by
  rw [setArcCountBetween_def, arcSetBetween_univ_univ, arcCount_def]

/-- Fiberwise out-neighborhood decomposition of `setArcCountBetween`. -/
theorem sum_ncard_outNeighborSet_inter_eq_setArcCountBetween [Finite V] (D : Digraph V)
    (U : Finset V) (W : Set V) :
    ∑ u ∈ U, (D.outNeighborSet u ∩ W).ncard = D.setArcCountBetween (U : Set V) W := by
  cases nonempty_fintype V; classical
  rw [setArcCountBetween_def]
  have hfin : ∀ u : V, (D.outNeighborSet u ∩ W).ncard = #{w : V | w ∈ W ∧ D.Adj u w} := fun u ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [and_comm]
  have hset : (D.arcSetBetween (U : Set V) W).ncard =
      #{p : V × V | p.1 ∈ U ∧ p.2 ∈ W ∧ D.Adj p.1 p.2} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
  simp_rw [hfin]; rw [hset, ← Finset.card_sigma]
  refine Finset.card_bij (fun q _ ↦ (q.1, q.2))
    (fun q hq ↦ by simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq; simp [hq])
    (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
    (fun p hp ↦ by
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩)

/-- Fiberwise in-neighborhood decomposition of `setArcCountBetween`. -/
theorem sum_ncard_inNeighborSet_inter_eq_setArcCountBetween [Finite V] (D : Digraph V)
    (U : Set V) (W : Finset V) :
    ∑ w ∈ W, (D.inNeighborSet w ∩ U).ncard = D.setArcCountBetween U (W : Set V) := by
  simpa [outNeighborSet_reverse, setArcCountBetween_reverse] using
    sum_ncard_outNeighborSet_inter_eq_setArcCountBetween D.reverse W U

/-- Summing `D.outDegree` over `u ∈ U` equals `D.setArcCountBetween (U : Set V) Set.univ`. -/
theorem sum_outDegree_mem_eq_setArcCountBetween_univ [Fintype V] (D : Digraph V) (U : Finset V) :
    ∑ u ∈ U, D.outDegree u = D.setArcCountBetween (U : Set V) Set.univ := by
  rw [← sum_ncard_outNeighborSet_inter_eq_setArcCountBetween]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Set.inter_univ, outDegree_def]

/-- Summing `D.inDegree` over `w ∈ W` equals `D.setArcCountBetween Set.univ (W : Set V)`. -/
theorem sum_inDegree_mem_eq_setArcCountBetween_univ [Fintype V] (D : Digraph V) (W : Finset V) :
    ∑ w ∈ W, D.inDegree w = D.setArcCountBetween Set.univ (W : Set V) := by
  simpa [outDegree_reverse, setArcCountBetween_reverse] using
    sum_outDegree_mem_eq_setArcCountBetween_univ D.reverse W

end ArcSetBetween

section VertexStrongAndFragments
variable {V W : Type*}

private lemma iso_isStronglyConnected_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have heq : E = D.mapEquiv φ.toEquiv := by
    ext x y; change E.Adj x y ↔ D.Adj (φ.symm x) (φ.symm y)
    rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
  rw [heq, isStronglyConnected_mapEquiv_iff]

/-- Arc reversal preserves and reflects `k`-vertex-strong connectivity. -/
theorem isVertexStrong_reverse {D : Digraph V} {k : ℕ} :
    TauCeti.IsVertexStrong D.reverse.AdjHom k ↔ TauCeti.IsVertexStrong D.AdjHom k := by
  simp only [Digraph.isVertexStrong_iff, ← isStronglyConnected_iff_forall_reflTransGen,
    ← reverse_induce, isStronglyConnected_reverse_iff]

/-- Digraph isomorphisms preserve and reflect `k`-vertex-strong connectivity. -/
theorem Iso.isVertexStrong_congr {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    TauCeti.IsVertexStrong D.AdjHom k ↔ TauCeti.IsVertexStrong E.AdjHom k := by
  simp only [Digraph.isVertexStrong_iff, ← isStronglyConnected_iff_forall_reflTransGen]
  rw [ENat.card_congr φ.toEquiv]
  refine and_congr_right fun _ ↦ ⟨fun h Y hY ↦ ?_, fun h X hX ↦ ?_⟩
  · let X : Finset V := Y.map φ.symm.toEmbedding
    have hST : φ '' (X : Set V)ᶜ = (Y : Set W)ᶜ := by
      ext y; simp only [X, Set.mem_image, Set.mem_compl_iff, mem_coe, mem_map,
        Equiv.toEmbedding_apply]
      refine ⟨?_, fun hy ↦ ⟨φ.symm y, fun ⟨w, hw, hwy⟩ ↦ hy (φ.symm.injective hwy ▸ hw),
        φ.apply_symm_apply y⟩⟩
      rintro ⟨x, hx, rfl⟩ hy; exact hx ⟨φ x, hy, φ.symm_apply_apply x⟩
    exact (iso_isStronglyConnected_iff (φ.induce hST)).mp (h X (by simpa [X] using hY))
  · let Y : Finset W := X.map φ.toEquiv.toEmbedding
    have hST : φ '' (X : Set V)ᶜ = (Y : Set W)ᶜ := by
      ext y; simp only [Y, Set.mem_image, Set.mem_compl_iff, mem_coe, mem_map,
        Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      refine ⟨?_, fun hy ↦ ⟨φ.symm y, fun hx ↦ hy ⟨φ.symm y, hx, φ.apply_symm_apply y⟩,
        φ.apply_symm_apply y⟩⟩
      rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩; exact hx (φ.injective hxx' ▸ hx')
    exact (iso_isStronglyConnected_iff (φ.induce hST)).mpr (h Y (by simpa [Y] using hX))

private lemma eq_of_forall_natCast_le_iff {a b : ℕ∞}
    (h : ∀ k : ℕ, (k : ℕ∞) ≤ a ↔ (k : ℕ∞) ≤ b) : a = b := by
  cases a with
  | top => exact (ENat.eq_top_iff_forall_ge.mpr fun k ↦ (h k).mp le_top).symm
  | coe m => cases b with
    | top => exact ENat.eq_top_iff_forall_ge.mpr fun k ↦ (h k).mpr le_top
    | coe n => exact congrArg Nat.cast (le_antisymm (Nat.cast_le.mp ((h m).mp le_rfl))
        (Nat.cast_le.mp ((h n).mpr le_rfl)))

/-- Arc reversal preserves `TauCeti.vertexStrongConnectivity`. -/
theorem vertexStrongConnectivity_reverse (D : Digraph V) :
    TauCeti.vertexStrongConnectivity D.reverse.AdjHom =
      TauCeti.vertexStrongConnectivity D.AdjHom := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact eq_of_forall_natCast_le_iff fun k ↦ by
      simp only [← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity,
        isVertexStrong_reverse]

/-- Digraph isomorphisms preserve `TauCeti.vertexStrongConnectivity`. -/
theorem Iso.vertexStrongConnectivity_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    TauCeti.vertexStrongConnectivity D.AdjHom = TauCeti.vertexStrongConnectivity E.AdjHom := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := φ.toEquiv.symm.isEmpty; simp
  · have : Nonempty W := Nonempty.map φ hV
    exact eq_of_forall_natCast_le_iff fun k ↦ by
      simp only [← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity]
      exact φ.isVertexStrong_congr

/-- On a finite vertex type, `D` is `k`-vertex-strong iff `k < Fintype.card V` and deleting any
vertex set `S` of cardinality `< k` leaves `D.induce Sᶜ` strongly connected. -/
theorem isVertexStrong_iff_card_and_induce_compl [Fintype V] {D : Digraph V} {k : ℕ} :
    TauCeti.IsVertexStrong D.AdjHom k ↔
      k < Fintype.card V ∧ ∀ S : Set V, S.ncard < k → (D.induce Sᶜ).IsStronglyConnected := by
  rw [Digraph.isVertexStrong_iff, ENat.card_eq_coe_fintype_card, Nat.cast_lt]
  refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h X hX ↦ ?_⟩
  · classical
    have hsc : (D.induce (S.toFinset : Set V)ᶜ).IsStronglyConnected :=
      isStronglyConnected_iff_forall_reflTransGen.mpr
        (h S.toFinset (by rwa [← Set.ncard_eq_toFinset_card']))
    rwa [Set.coe_toFinset] at hsc
  · exact isStronglyConnected_iff_forall_reflTransGen.mp
      (h (X : Set V) (by simpa [Set.ncard_coe_finset] using hX))

/-- **Exterior out-boundary lower bound**: in a `k`-vertex-strong finite digraph `D`, every
nonempty subset `F` with `(F ∪ D.extBoundary F)ᶜ.Nonempty` satisfies
`k ≤ (D.extBoundary F).ncard`. -/
theorem le_ncard_extBoundary_of_isVertexStrong [Finite V] {D : Digraph V} {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom k) {F : Set V} (hF : F.Nonempty)
    (hFc : (F ∪ D.extBoundary F)ᶜ.Nonempty) : k ≤ (D.extBoundary F).ncard := by
  cases nonempty_fintype V; by_contra! hlt
  have hsc := (isVertexStrong_iff_card_and_induce_compl.mp h).2 _ hlt
  obtain ⟨x, hxF⟩ := hF; obtain ⟨y, hy⟩ := hFc
  let T : Set ↑(D.extBoundary F)ᶜ := {z | z.val ∈ F}
  have hTnu : T ≠ Set.univ := fun heq ↦
    hy (.inl (Set.eq_univ_iff_forall.mp heq ⟨y, fun hy' ↦ hy (.inr hy')⟩))
  obtain ⟨a, haT, b, hbT, hab⟩ := hsc.exists_adj_mem_notMem ⟨⟨x, fun hx ↦ hx.2 hxF⟩, hxF⟩ hTnu
  exact b.property ⟨⟨a.val, haT, induce_adj.mp hab⟩, hbT⟩

/-- **Exterior in-boundary lower bound**: dual of `le_ncard_extBoundary_of_isVertexStrong`. -/
theorem le_ncard_inBoundary_of_isVertexStrong [Finite V] {D : Digraph V} {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom k) {F : Set V} (hF : F.Nonempty)
    (hFc : (F ∪ D.reverse.extBoundary F)ᶜ.Nonempty) : k ≤ (D.reverse.extBoundary F).ncard :=
  le_ncard_extBoundary_of_isVertexStrong (isVertexStrong_reverse.mpr h) hF hFc

/-- Every vertex of a loopless `k`-vertex-strong finite digraph has outdegree at least `k`. -/
theorem IsLoopless.le_outDegree_of_isVertexStrong [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k) (v : V) : k ≤ D.outDegree v := by
  have hbd : D.extBoundary {v} = D.outNeighborSet v := by
    ext w; simp only [mem_extBoundary_iff, outImage_singleton, mem_outNeighborSet_iff,
      Set.mem_singleton_iff]
    exact ⟨fun hw ↦ hw.1, fun hvw ↦ ⟨hvw, (hloop.ne_of_adj hvw).symm⟩⟩
  rw [outDegree_def, ← hbd]
  rcases (({v} ∪ D.extBoundary {v})ᶜ).eq_empty_or_nonempty with hemp | hne
  · have hcard : ({v} ∪ D.extBoundary {v}).ncard = Fintype.card V := by
      rw [Set.compl_empty_iff.mp hemp, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [Set.ncard_union_eq (D.disjoint_self_extBoundary {v}) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_singleton] at hcard
    have hlt := (isVertexStrong_iff_card_and_induce_compl.mp h).1; omega
  · exact le_ncard_extBoundary_of_isVertexStrong h (Set.singleton_nonempty v) hne

/-- Every vertex of a loopless `k`-vertex-strong finite digraph has indegree at least `k`. -/
theorem IsLoopless.le_inDegree_of_isVertexStrong [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k) (v : V) : k ≤ D.inDegree v := by
  rw [← outDegree_reverse]
  exact (isLoopless_reverse_iff.mpr hloop).le_outDegree_of_isVertexStrong
    (isVertexStrong_reverse.mpr h) v

/-- A vertex subset `F` is a positive fragment of a finite digraph `D` if `F` and
`(F ∪ D.extBoundary F)ᶜ` are nonempty and `(D.extBoundary F).ncard` realizes
`TauCeti.vertexStrongConnectivity D.AdjHom`. -/
def IsPosFragment [Finite V] (D : Digraph V) (F : Set V) : Prop :=
  F.Nonempty ∧ (F ∪ D.extBoundary F)ᶜ.Nonempty ∧
    (((Set.toFinite (D.extBoundary F)).toFinset.card : ℕ) : ℕ∞) =
      TauCeti.vertexStrongConnectivity D.AdjHom

/-- Definitional unfolding of `Digraph.IsPosFragment`. -/
lemma isPosFragment_def [Finite V] (D : Digraph V) (F : Set V) :
    D.IsPosFragment F = (F.Nonempty ∧ (F ∪ D.extBoundary F)ᶜ.Nonempty ∧
      ((D.extBoundary F).ncard : ℕ∞) = TauCeti.vertexStrongConnectivity D.AdjHom) := by
  have hc : (Set.toFinite (D.extBoundary F)).toFinset.card = (D.extBoundary F).ncard :=
    (Set.ncard_eq_toFinset_card (D.extBoundary F) (Set.toFinite _)).symm
  rw [IsPosFragment, hc]

/-- Characterization of `Digraph.IsPosFragment`. -/
@[simp, grind =] theorem isPosFragment_iff [Finite V] {D : Digraph V} {F : Set V} :
    D.IsPosFragment F ↔ F.Nonempty ∧ (F ∪ D.extBoundary F)ᶜ.Nonempty ∧
      ((D.extBoundary F).ncard : ℕ∞) = TauCeti.vertexStrongConnectivity D.AdjHom := by
  rw [isPosFragment_def]

/-- A vertex subset `F` is a negative fragment of a finite digraph `D` if `F` and
`(F ∪ D.reverse.extBoundary F)ᶜ` are nonempty and `(D.reverse.extBoundary F).ncard` realizes
`TauCeti.vertexStrongConnectivity D.AdjHom`. -/
def IsNegFragment [Finite V] (D : Digraph V) (F : Set V) : Prop :=
  F.Nonempty ∧ (F ∪ D.reverse.extBoundary F)ᶜ.Nonempty ∧
    (((Set.toFinite (D.reverse.extBoundary F)).toFinset.card : ℕ) : ℕ∞) =
      TauCeti.vertexStrongConnectivity D.AdjHom

/-- Definitional unfolding of `Digraph.IsNegFragment`. -/
lemma isNegFragment_def [Finite V] (D : Digraph V) (F : Set V) :
    D.IsNegFragment F = (F.Nonempty ∧ (F ∪ D.reverse.extBoundary F)ᶜ.Nonempty ∧
      ((D.reverse.extBoundary F).ncard : ℕ∞) = TauCeti.vertexStrongConnectivity D.AdjHom) := by
  have hc : (Set.toFinite (D.reverse.extBoundary F)).toFinset.card =
      (D.reverse.extBoundary F).ncard :=
    (Set.ncard_eq_toFinset_card (D.reverse.extBoundary F) (Set.toFinite _)).symm
  rw [IsNegFragment, hc]

/-- Characterization of `Digraph.IsNegFragment`. -/
@[simp, grind =] theorem isNegFragment_iff [Finite V] {D : Digraph V} {F : Set V} :
    D.IsNegFragment F ↔ F.Nonempty ∧ (F ∪ D.reverse.extBoundary F)ᶜ.Nonempty ∧
      ((D.reverse.extBoundary F).ncard : ℕ∞) = TauCeti.vertexStrongConnectivity D.AdjHom := by
  rw [isNegFragment_def]

/-- Negative fragments of a finite digraph `D` are precisely positive fragments of `D.reverse`. -/
theorem isNegFragment_iff_reverse [Finite V] {D : Digraph V} {F : Set V} :
    D.IsNegFragment F ↔ D.reverse.IsPosFragment F := by simp [vertexStrongConnectivity_reverse]

/-- For every positive fragment `F` of a finite digraph `D`, `(F ∪ D.extBoundary F)ᶜ` has exact
exterior in-boundary `D.extBoundary F`. -/
theorem IsPosFragment.inBoundary_compl_eq [Finite V] {D : Digraph V} {F : Set V}
    (hF : D.IsPosFragment F) : D.reverse.extBoundary (F ∪ D.extBoundary F)ᶜ = D.extBoundary F := by
  rcases isPosFragment_iff.mp hF with ⟨hne, hcompl_ne, hκ⟩
  have : Nonempty V := hne.to_subtype.elim fun x ↦ ⟨x.val⟩
  let Fbar : Set V := (F ∪ D.extBoundary F)ᶜ
  have hsub : D.reverse.extBoundary Fbar ⊆ D.extBoundary F := by
    rintro x ⟨⟨y, hyFbar, hyx⟩, hxNotFbar⟩
    refine (Set.notMem_compl_iff.mp hxNotFbar).resolve_left fun hxF ↦ hyFbar ?_
    by_cases hyF : y ∈ F; exacts [.inl hyF, .inr ⟨⟨x, hxF, hyx⟩, hyF⟩]
  have hcompl2 : (Fbar ∪ D.reverse.extBoundary Fbar)ᶜ.Nonempty :=
    hne.mono fun x hxF hxU ↦ hxU.elim (fun h ↦ h (.inl hxF)) fun h ↦ (hsub h).2 hxF
  have hstrong := (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity _).mpr hκ.le
  exact Set.eq_of_subset_of_ncard_le hsub
    (le_ncard_inBoundary_of_isVertexStrong hstrong hcompl_ne hcompl2) (Set.toFinite _)

/-- **Complementary fragment theorem**: if `F` is a positive fragment of a finite digraph `D`,
then `(F ∪ D.extBoundary F)ᶜ` is a negative fragment of `D`. -/
theorem IsPosFragment.isNegFragment_compl [Finite V] {D : Digraph V} {F : Set V}
    (hF : D.IsPosFragment F) : D.IsNegFragment (F ∪ D.extBoundary F)ᶜ := by
  have hbd := hF.inBoundary_compl_eq
  rw [isPosFragment_iff] at hF
  rw [isNegFragment_iff]
  refine ⟨hF.2.1, ?_, by rw [hbd, hF.2.2]⟩; rw [hbd]
  exact hF.1.mono fun x hxF hxU ↦ hxU.elim (fun h ↦ h (.inl hxF)) fun h ↦ h.2 hxF

end VertexStrongAndFragments

section CriticalArcsAndSeparatingTriples
variable {V W : Type*}

/-- An ordered pair `(u, v)` is a `k`-critical arc of `D` if `D.Adj u v` and deleting `(u, v)`
destroys `k`-vertex-strong connectivity. -/
def IsCriticalArc (D : Digraph V) (k : ℕ) (u v : V) : Prop :=
  D.Adj u v ∧ ¬ TauCeti.IsVertexStrong (D.deleteArc u v).AdjHom k

/-- Definitional unfolding of `Digraph.IsCriticalArc`. -/
lemma isCriticalArc_def (D : Digraph V) (k : ℕ) (u v : V) :
    D.IsCriticalArc k u v = (D.Adj u v ∧ ¬ TauCeti.IsVertexStrong (D.deleteArc u v).AdjHom k) :=
  rfl

/-- Characterization of `Digraph.IsCriticalArc`. -/
@[grind =] theorem isCriticalArc_iff {D : Digraph V} {k : ℕ} {u v : V} :
    D.IsCriticalArc k u v ↔ D.Adj u v ∧ ¬ TauCeti.IsVertexStrong (D.deleteArc u v).AdjHom k :=
  .rfl

/-- A digraph `D` is minimally `k`-vertex-strong if it is `k`-vertex-strong and deleting any arc
destroys `k`-vertex-strong connectivity. -/
def IsMinimallyStrong (D : Digraph V) (k : ℕ) : Prop :=
  TauCeti.IsVertexStrong D.AdjHom k ∧
    ∀ u v, D.Adj u v → ¬ TauCeti.IsVertexStrong (D.deleteArc u v).AdjHom k

/-- Definitional unfolding of `Digraph.IsMinimallyStrong`. -/
lemma isMinimallyStrong_def (D : Digraph V) (k : ℕ) : D.IsMinimallyStrong k =
    (TauCeti.IsVertexStrong D.AdjHom k ∧
      ∀ u v, D.Adj u v → ¬ TauCeti.IsVertexStrong (D.deleteArc u v).AdjHom k) := rfl

/-- Characterization of `Digraph.IsMinimallyStrong`. -/
@[grind =] theorem isMinimallyStrong_iff {D : Digraph V} {k : ℕ} :
    D.IsMinimallyStrong k ↔ TauCeti.IsVertexStrong D.AdjHom k ∧
      ∀ u v, D.Adj u v → ¬ TauCeti.IsVertexStrong (D.deleteArc u v).AdjHom k := .rfl

/-- Reversing `D.deleteArc u v` equals deleting `(v, u)` from `D.reverse`. -/
theorem deleteArc_reverse (D : Digraph V) (u v : V) :
    (D.deleteArc u v).reverse = D.reverse.deleteArc v u := by ext x y; simp [and_comm]

/-- `(u, v)` is `k`-critical in `D.reverse` iff `(v, u)` is `k`-critical in `D`. -/
@[simp] theorem isCriticalArc_reverse_iff {D : Digraph V} {k : ℕ} {u v : V} :
    D.reverse.IsCriticalArc k u v ↔ D.IsCriticalArc k v u := by
  rw [isCriticalArc_iff, isCriticalArc_iff, reverse_adj, ← deleteArc_reverse,
    isVertexStrong_reverse]

/-- Arc reversal preserves and reflects minimal `k`-vertex-strong connectivity. -/
@[simp] theorem isMinimallyStrong_reverse_iff {D : Digraph V} {k : ℕ} :
    D.reverse.IsMinimallyStrong k ↔ D.IsMinimallyStrong k := by
  simp only [isMinimallyStrong_iff, isVertexStrong_reverse, reverse_adj, ← deleteArc_reverse]
  exact and_congr_right fun _ ↦ ⟨fun h u v huv ↦ h v u huv, fun h u v huv ↦ h v u huv⟩

/-- Restrict `φ : D.Iso E` to an isomorphism `(D.deleteArc u v).Iso (E.deleteArc (φ u) (φ v))`. -/
def Iso.deleteArc {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V) :
    (D.deleteArc u v).Iso (E.deleteArc (φ u) (φ v)) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro x y; simp only [deleteArc_adj, RelIso.coe_fn_toEquiv, φ.map_rel_iff, φ.injective.eq_iff]

/-- Evaluation of `φ.deleteArc u v` agrees with `φ`. -/
@[simp] theorem Iso.deleteArc_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v x : V) :
    φ.deleteArc u v x = φ x := rfl

/-- Evaluation of `(φ.deleteArc u v).symm` agrees with `φ.symm`. -/
@[simp] theorem Iso.deleteArc_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V)
    (y : W) : (φ.deleteArc u v).symm y = φ.symm y := rfl

/-- Digraph isomorphisms preserve and reflect `k`-critical arcs. -/
theorem Iso.isCriticalArc_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} {u v : V} :
    D.IsCriticalArc k u v ↔ E.IsCriticalArc k (φ u) (φ v) := by
  rw [Digraph.isCriticalArc_iff, Digraph.isCriticalArc_iff, φ.map_rel_iff,
    (φ.deleteArc u v).isVertexStrong_congr]

/-- Digraph isomorphisms preserve and reflect minimal `k`-vertex-strong connectivity. -/
theorem Iso.isMinimallyStrong_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    D.IsMinimallyStrong k ↔ E.IsMinimallyStrong k := by
  refine ⟨fun ⟨hstrong, hcrit⟩ ↦ ⟨φ.isVertexStrong_congr.mp hstrong, fun x y hxy ↦ ?_⟩,
    fun ⟨hstrong, hcrit⟩ ↦ ⟨φ.isVertexStrong_congr.mpr hstrong, fun u v huv ↦ ?_⟩⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    exact (φ.deleteArc u v).isVertexStrong_congr.not.mp (hcrit u v (φ.map_rel_iff.mp hxy))
  · exact (φ.deleteArc u v).isVertexStrong_congr.not.mpr
      (hcrit (φ u) (φ v) (φ.map_rel_iff.mpr huv))

/-- Every arc of a minimally `k`-vertex-strong digraph is `k`-critical. -/
theorem IsMinimallyStrong.isCriticalArc {D : Digraph V} {k : ℕ} (h : D.IsMinimallyStrong k)
    {u v : V} (huv : D.Adj u v) : D.IsCriticalArc k u v := ⟨huv, h.2 u v huv⟩

/-- In a loopless finite digraph, any arc leaving a vertex with `D.outDegree u = k` is
`k`-critical. -/
theorem IsLoopless.isCriticalArc_of_outDegree_eq [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} {u v : V} (huv : D.Adj u v) (hdeg : D.outDegree u = k) : D.IsCriticalArc k u v := by
  refine ⟨huv, fun hstrong ↦ ?_⟩
  have hle := (hloop.anti (D.deleteArc_le u v)).le_outDegree_of_isVertexStrong hstrong u
  have hdel := outDegree_deleteArc_self_add_one huv; omega

/-- In a loopless finite digraph, any arc entering a vertex with `D.inDegree v = k` is
`k`-critical. -/
theorem IsLoopless.isCriticalArc_of_inDegree_eq [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} {u v : V} (huv : D.Adj u v) (hdeg : D.inDegree v = k) : D.IsCriticalArc k u v := by
  rw [← isCriticalArc_reverse_iff]
  exact (isLoopless_reverse_iff.mpr hloop).isCriticalArc_of_outDegree_eq huv (by simpa using hdeg)

private lemma reflTransGen_induce_deleteArc_of_avoid {D : Digraph V} {S : Set V} {u v : V}
    (hstep : ∀ a b : ↑Sᶜ, (D.induce Sᶜ).Adj a b →
      ReflTransGen ((D.deleteArc u v).induce Sᶜ).Adj a b)
    (hsc : (D.induce Sᶜ).IsStronglyConnected) :
    ((D.deleteArc u v).induce Sᶜ).IsStronglyConnected := fun s t ↦ by
  induction hsc.reflTransGen s t with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)

private lemma lift_reflTransGen_insert {D : Digraph V} {S : Set V} {u v z : V}
    (hz : ∀ p q : V, p ∈ (insert z S)ᶜ → q ∈ (insert z S)ᶜ → D.Adj p q → ¬ (p = u ∧ q = v))
    {x y : ↑(insert z S)ᶜ} (hxy : ReflTransGen (D.induce (insert z S)ᶜ).Adj x y) :
    ReflTransGen ((D.deleteArc u v).induce Sᶜ).Adj
      ⟨x.val, fun hx ↦ x.property (.inr hx)⟩ ⟨y.val, fun hy ↦ y.property (.inr hy)⟩ := by
  induction hxy with
  | refl => exact .refl
  | @tail p q _ hpq ih =>
    have hadj : D.Adj p.val q.val := induce_adj.mp hpq
    exact ih.tail (induce_adj.mpr ⟨hadj, hz p.val q.val p.property q.property hadj⟩)

/-- **Single-arc deletion connectivity theorem**: deleting any arc `(u, v)` from a `k`-vertex-strong
finite digraph (`1 ≤ k`) yields a `(k - 1)`-vertex-strong digraph. -/
theorem isVertexStrong_pred_deleteArc [Finite V] {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : TauCeti.IsVertexStrong D.AdjHom k) (u v : V) :
    TauCeti.IsVertexStrong (D.deleteArc u v).AdjHom (k - 1) := by
  cases nonempty_fintype V; classical
  have hltV : k < Fintype.card V := (isVertexStrong_iff_card_and_induce_compl.mp h).1
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact TauCeti.isVertexStrong_zero.mpr (Fintype.card_pos_iff.mp (by omega))
  · rw [isVertexStrong_iff_card_and_induce_compl]
    refine ⟨by omega, fun S hS ↦ reflTransGen_induce_deleteArc_of_avoid (fun a b hab ↦ ?_)
      ((isVertexStrong_iff_card_and_induce_compl.mp h).2 S (by omega))⟩
    by_cases huv_eq : a.val = u ∧ b.val = v
    · rcases huv_eq with ⟨hau, hbv⟩
      by_cases hne : u = v
      · exact (Subtype.ext (hau.trans (hne.trans hbv.symm))) ▸ .refl
      · have hsub_ne : (insert u (insert v S))ᶜ.Nonempty := by
          rw [← Set.ncard_pos (Set.toFinite _)]
          have := Set.ncard_add_ncard_compl (insert u (insert v S))
          have := Set.ncard_insert_le u (insert v S); have := Set.ncard_insert_le v S
          have := Nat.card_eq_fintype_card (α := V); omega
        obtain ⟨w, hw⟩ := hsub_ne
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hw
        rcases hw with ⟨hwu, hwv, hwS⟩
        have hsc₁ := (isVertexStrong_iff_card_and_induce_compl.mp h).2 (insert v S)
          (by have := Set.ncard_insert_le v S; omega)
        have hsc₂ := (isVertexStrong_iff_card_and_induce_compl.mp h).2 (insert u S)
          (by have := Set.ncard_insert_le u S; omega)
        have huS : u ∈ Sᶜ := hau ▸ a.property; have hvS : v ∈ Sᶜ := hbv ▸ b.property
        rw [show a = ⟨u, huS⟩ from Subtype.ext hau, show b = ⟨v, hvS⟩ from Subtype.ext hbv]
        exact (lift_reflTransGen_insert (fun _ q _ hq _ h' ↦ hq (.inl h'.2))
          (hsc₁.reflTransGen ⟨u, fun h' ↦ h'.elim hne huS⟩ ⟨w, fun h' ↦ h'.elim hwv hwS⟩)).trans
          (lift_reflTransGen_insert (fun p _ hp _ _ h' ↦ hp (.inl h'.1))
            (hsc₂.reflTransGen ⟨w, fun h' ↦ h'.elim hwu hwS⟩
              ⟨v, fun h' ↦ h'.elim (Ne.symm hne) hvS⟩))
    · exact .single (induce_adj.mpr ⟨induce_adj.mp hab, huv_eq⟩)

/-- Deleting a `k`-critical arc `(u, v)` from a `k`-vertex-strong finite digraph (`1 ≤ k`) drops
`TauCeti.vertexStrongConnectivity` to `k - 1`. -/
theorem vertexStrongConnectivity_deleteArc_of_isCriticalArc [Finite V] {D : Digraph V} {k : ℕ}
    {u v : V} (hk : 1 ≤ k) (h : TauCeti.IsVertexStrong D.AdjHom k) (hcrit : D.IsCriticalArc k u v) :
    TauCeti.vertexStrongConnectivity (D.deleteArc u v).AdjHom = ((k - 1 : ℕ) : ℕ∞) := by
  have : Nonempty V := (Nat.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) h.lt_natCard)).1
  have hle := (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity _).mp
    (isVertexStrong_pred_deleteArc hk h u v)
  have hnot := (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity k).not.mp hcrit.2
  cases hκ : TauCeti.vertexStrongConnectivity (D.deleteArc u v).AdjHom with
  | top => exact (hnot (hκ ▸ le_top)).elim
  | coe m => rw [hκ] at hle hnot; norm_cast at hle hnot ⊢; omega

/-- An arc-separating triple `(Fpos, S, Fneg)` for `(u, v)` at connectivity threshold `k` on a
finite digraph `D`: `Fpos`, `S`, `Fneg` partition `V`, `u ∈ Fpos`, `v ∈ Fneg`, `S.ncard + 1 = k`,
and `(u, v)` is the unique arc of `D` from `Fpos` to `Fneg`. -/
structure IsArcSepTriple [Finite V] (D : Digraph V) (k : ℕ) (u v : V)
    (Fpos S Fneg : Set V) : Prop where
  disjoint_pos_sep : Disjoint Fpos S
  disjoint_pos_neg : Disjoint Fpos Fneg
  disjoint_sep_neg : Disjoint S Fneg
  union_eq_univ : Fpos ∪ S ∪ Fneg = Set.univ
  mem_pos : u ∈ Fpos
  mem_neg : v ∈ Fneg
  ncard_sep : S.ncard + 1 = k
  arcSetBetween_eq : D.arcSetBetween Fpos Fneg = {(u, v)}

/-- Definitional unfolding of `Digraph.IsArcSepTriple`. -/
lemma isArcSepTriple_def [Finite V] (D : Digraph V) (k : ℕ) (u v : V) (Fpos S Fneg : Set V) :
    D.IsArcSepTriple k u v Fpos S Fneg ↔
      Disjoint Fpos S ∧ Disjoint Fpos Fneg ∧ Disjoint S Fneg ∧
        Fpos ∪ S ∪ Fneg = Set.univ ∧ u ∈ Fpos ∧ v ∈ Fneg ∧
        S.ncard + 1 = k ∧ D.arcSetBetween Fpos Fneg = {(u, v)} :=
  ⟨fun h ↦ ⟨h.disjoint_pos_sep, h.disjoint_pos_neg, h.disjoint_sep_neg, h.union_eq_univ,
      h.mem_pos, h.mem_neg, h.ncard_sep, h.arcSetBetween_eq⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Logical characterization of `Digraph.IsArcSepTriple`. -/
@[grind =] theorem isArcSepTriple_iff [Finite V] {D : Digraph V} {k : ℕ} {u v : V}
    {Fpos S Fneg : Set V} :
    D.IsArcSepTriple k u v Fpos S Fneg ↔
      Disjoint Fpos S ∧ Disjoint Fpos Fneg ∧ Disjoint S Fneg ∧
        Fpos ∪ S ∪ Fneg = Set.univ ∧ u ∈ Fpos ∧ v ∈ Fneg ∧
        S.ncard + 1 = k ∧ D.arcSetBetween Fpos Fneg = {(u, v)} :=
  isArcSepTriple_def D k u v Fpos S Fneg

/-- Any `IsArcSepTriple` witnesses `1 ≤ k`. -/
theorem IsArcSepTriple.one_le_k [Finite V] {D : Digraph V} {k : ℕ} {u v : V}
    {Fpos S Fneg : Set V} (h : D.IsArcSepTriple k u v Fpos S Fneg) : 1 ≤ k := by
  have := h.ncard_sep; omega

/-- Any `IsArcSepTriple` witnesses `D.Adj u v`. -/
theorem IsArcSepTriple.adj [Finite V] {D : Digraph V} {k : ℕ} {u v : V} {Fpos S Fneg : Set V}
    (h : D.IsArcSepTriple k u v Fpos S Fneg) : D.Adj u v :=
  (show (u, v) ∈ D.arcSetBetween Fpos Fneg by rw [h.arcSetBetween_eq]; rfl).2.2

/-- Reversing `D` swaps `(Fpos, S, Fneg)` for `(u, v)` into `(Fneg, S, Fpos)` for `(v, u)`. -/
theorem IsArcSepTriple.reverse [Finite V] {D : Digraph V} {k : ℕ} {u v : V} {Fpos S Fneg : Set V}
    (h : D.IsArcSepTriple k u v Fpos S Fneg) : D.reverse.IsArcSepTriple k v u Fneg S Fpos where
  disjoint_pos_sep := h.disjoint_sep_neg.symm
  disjoint_pos_neg := h.disjoint_pos_neg.symm
  disjoint_sep_neg := h.disjoint_pos_sep.symm
  union_eq_univ := by rw [← h.union_eq_univ]; ext x; simp only [Set.mem_union]; tauto
  mem_pos := h.mem_neg
  mem_neg := h.mem_pos
  ncard_sep := h.ncard_sep
  arcSetBetween_eq := by
    rw [arcSetBetween_reverse, h.arcSetBetween_eq]; ext ⟨x, y⟩; simp [Prod.swap, eq_comm, and_comm]

/-- Partition cardinality formula `Fpos.ncard + (k - 1) + Fneg.ncard = Fintype.card V`. -/
theorem IsArcSepTriple.ncard_pos_add_sep_add_neg [Fintype V] {D : Digraph V} {k : ℕ} {u v : V}
    {Fpos S Fneg : Set V} (h : D.IsArcSepTriple k u v Fpos S Fneg) :
    Fpos.ncard + (k - 1) + Fneg.ncard = Fintype.card V := by
  have huniv : (Fpos ∪ S ∪ Fneg).ncard = Fintype.card V := by
    rw [h.union_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨h.disjoint_pos_neg, h.disjoint_sep_neg⟩)
    (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq h.disjoint_pos_sep (Set.toFinite _) (Set.toFinite _)] at huniv
  have hS := h.ncard_sep; omega

/-- `Fpos.ncard + Fneg.ncard = Fintype.card V - k + 1` for any `k`-arc-separating triple. -/
theorem IsArcSepTriple.ncard_pos_add_neg [Fintype V] {D : Digraph V} {k : ℕ} {u v : V}
    {Fpos S Fneg : Set V} (h : D.IsArcSepTriple k u v Fpos S Fneg) :
    Fpos.ncard + Fneg.ncard = Fintype.card V - k + 1 := by
  have hk := h.one_le_k
  have := h.ncard_pos_add_sep_add_neg
  have : 1 ≤ Fpos.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, h.mem_pos⟩
  have : 1 ≤ Fneg.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, h.mem_neg⟩; omega

/-- The exterior out-boundary of `Fpos` is contained in `insert v S`. -/
theorem IsArcSepTriple.extBoundary_pos_subset [Finite V] {D : Digraph V} {k : ℕ} {u v : V}
    {Fpos S Fneg : Set V} (h : D.IsArcSepTriple k u v Fpos S Fneg) :
    D.extBoundary Fpos ⊆ insert v S := by
  rintro y ⟨⟨x, hx, hxy⟩, hyNot⟩
  rcases (h.union_eq_univ ▸ Set.mem_univ y : y ∈ Fpos ∪ S ∪ Fneg) with (hyF | hyS) | hyN
  · exact (hyNot hyF).elim
  · exact .inr hyS
  · have hm : (x, y) ∈ D.arcSetBetween Fpos Fneg := ⟨hx, hyN, hxy⟩
    rw [h.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact .inl hm.2

/-- The exterior in-boundary of `Fneg` is contained in `insert u S`. -/
theorem IsArcSepTriple.inBoundary_neg_subset [Finite V] {D : Digraph V} {k : ℕ} {u v : V}
    {Fpos S Fneg : Set V} (h : D.IsArcSepTriple k u v Fpos S Fneg) :
    D.reverse.extBoundary Fneg ⊆ insert u S := h.reverse.extBoundary_pos_subset

/-- In a loopless digraph, `k < D.inDegree v` forces `(Fneg \ {v}).Nonempty`. -/
theorem IsArcSepTriple.nonempty_neg_sdiff_of_lt_inDegree [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} {u v : V} {Fpos S Fneg : Set V}
    (h : D.IsArcSepTriple k u v Fpos S Fneg) (hin : k < D.inDegree v) :
    (Fneg \ {v}).Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : D.inNeighborSet v ⊆ insert u S := fun w hw ↦ by
    rcases (h.union_eq_univ ▸ Set.mem_univ w : w ∈ Fpos ∪ S ∪ Fneg) with (hwP | hwS) | hwN
    · have hm : (w, v) ∈ D.arcSetBetween Fpos Fneg := ⟨hwP, h.mem_neg, hw⟩
      rw [h.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact .inl hm.1
    · exact .inr hwS
    · have hwD : w ∈ Fneg \ {v} := ⟨hwN, hloop.ne_of_adj hw⟩; rw [hne] at hwD; exact hwD.elim
  have hle : D.inDegree v ≤ (insert u S).ncard :=
    (inDegree_def D v).symm ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hins := Set.ncard_insert_le u S; have hS := h.ncard_sep; omega

/-- In a loopless digraph, `k < D.outDegree u` forces `(Fpos \ {u}).Nonempty`. -/
theorem IsArcSepTriple.nonempty_pos_sdiff_of_lt_outDegree [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} {u v : V} {Fpos S Fneg : Set V}
    (h : D.IsArcSepTriple k u v Fpos S Fneg) (hout : k < D.outDegree u) :
    (Fpos \ {u}).Nonempty :=
  h.reverse.nonempty_neg_sdiff_of_lt_inDegree (isLoopless_reverse_iff.mpr hloop)
    (by simpa using hout)

/-- When `D` is loopless, `k`-vertex-strong, and `k < D.inDegree v`, any `k`-arc-separating
triple satisfies `D.extBoundary Fpos = insert v S` and `(D.extBoundary Fpos).ncard = k`. -/
theorem IsArcSepTriple.extBoundary_pos_eq [Fintype V] {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ}
    (hstrong : TauCeti.IsVertexStrong D.AdjHom k) {u v : V} {Fpos S Fneg : Set V}
    (h : D.IsArcSepTriple k u v Fpos S Fneg) (hin : k < D.inDegree v) :
    D.extBoundary Fpos = insert v S ∧ (D.extBoundary Fpos).ncard = k := by
  obtain ⟨z, hzN, hzv⟩ := h.nonempty_neg_sdiff_of_lt_inDegree hloop hin
  have hcompl : (Fpos ∪ D.extBoundary Fpos)ᶜ.Nonempty := ⟨z, fun hz ↦
    hz.elim (fun h' ↦ Set.disjoint_left.mp h.disjoint_pos_neg h' hzN) fun h' ↦
      (h.extBoundary_pos_subset h').elim (fun heq ↦ hzv heq)
        fun hzS ↦ Set.disjoint_left.mp h.disjoint_sep_neg hzS hzN⟩
  have hk_le := le_ncard_extBoundary_of_isVertexStrong hstrong ⟨u, h.mem_pos⟩ hcompl
  have hvS : v ∉ S := fun hvS ↦ Set.disjoint_left.mp h.disjoint_sep_neg hvS h.mem_neg
  have hcard_ins : (insert v S).ncard = k := by
    rw [Set.ncard_insert_of_notMem hvS (Set.toFinite _)]; have hS := h.ncard_sep; omega
  have heq : D.extBoundary Fpos = insert v S :=
    Set.eq_of_subset_of_ncard_le h.extBoundary_pos_subset (hcard_ins ▸ hk_le) (Set.toFinite _)
  exact ⟨heq, heq ▸ hcard_ins⟩

/-- **Existence of arc-separating triples**: every `k`-critical arc `(u, v)` of a `k`-vertex-strong
finite digraph (`1 ≤ k`) admits a `k`-arc-separating triple `(Fpos, S, Fneg)`. -/
theorem exists_isArcSepTriple_of_isCriticalArc [Finite V] {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hstrong : TauCeti.IsVertexStrong D.AdjHom k) {u v : V} (hcrit : D.IsCriticalArc k u v) :
    ∃ Fpos S Fneg : Set V, D.IsArcSepTriple k u v Fpos S Fneg := by
  cases nonempty_fintype V; let D' := D.deleteArc u v
  have hltV : k < Fintype.card V := (isVertexStrong_iff_card_and_induce_compl.mp hstrong).1
  have hnot_sc : ∃ S : Set V, S.ncard < k ∧ ¬ (D'.induce Sᶜ).IsStronglyConnected := by
    by_contra! hall; exact hcrit.2 (isVertexStrong_iff_card_and_induce_compl.mpr ⟨hltV, hall⟩)
  obtain ⟨S, hSk, hnot⟩ := hnot_sc
  have hpred := isVertexStrong_iff_card_and_induce_compl.mp
    (isVertexStrong_pred_deleteArc hk hstrong u v)
  have hS_ge : ¬ S.ncard < k - 1 := fun hlt ↦ hnot (hpred.2 S hlt)
  have hScard : S.ncard + 1 = k := by omega
  have hscD := (isVertexStrong_iff_card_and_induce_compl.mp hstrong).2 S hSk
  have huv_compl : ∃ (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ),
      ¬ ReflTransGen (D'.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    by_contra! hall; apply hnot
    refine reflTransGen_induce_deleteArc_of_avoid (fun a b hab ↦ ?_) hscD
    by_cases heq : a.val = u ∧ b.val = v
    · rcases heq with ⟨hau, hbv⟩
      have ha_eq : a = ⟨u, hau ▸ a.property⟩ := Subtype.ext hau
      have hb_eq : b = ⟨v, hbv ▸ b.property⟩ := Subtype.ext hbv
      rw [ha_eq, hb_eq]
      exact hall (hau ▸ a.property) (hbv ▸ b.property)
    · exact .single (induce_adj.mpr ⟨induce_adj.mp hab, heq⟩)
  obtain ⟨hu, hv, hnot_reach⟩ := huv_compl
  let Fpos : Set V := {w | ∃ hw : w ∈ Sᶜ, ReflTransGen (D'.induce Sᶜ).Adj ⟨u, hu⟩ ⟨w, hw⟩}
  refine ⟨Fpos, S, Sᶜ \ Fpos,
    { disjoint_pos_sep := Set.disjoint_left.mpr fun _ ⟨hx, _⟩ hxS ↦ hx hxS
      disjoint_pos_neg := disjoint_sdiff_self_right
      disjoint_sep_neg := Set.disjoint_left.mpr fun _ hxS ⟨hx, _⟩ ↦ hx hxS
      union_eq_univ := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_univ, iff_true]
        tauto
      mem_pos := ⟨hu, .refl⟩
      mem_neg := ⟨hv, fun ⟨_, hr⟩ ↦ hnot_reach hr⟩
      ncard_sep := hScard
      arcSetBetween_eq := by
        ext ⟨a, b⟩; simp only [mem_arcSetBetween_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        refine ⟨?_, by rintro ⟨rfl, rfl⟩; exact ⟨⟨hu, .refl⟩, ⟨hv, fun ⟨_, hr⟩ ↦ hnot_reach hr⟩,
          hcrit.1⟩⟩
        rintro ⟨⟨_, hreach⟩, ⟨hb, hbNot⟩, hab⟩; by_contra hne
        exact hbNot ⟨hb, hreach.tail (induce_adj.mpr ⟨hab, hne⟩)⟩ }⟩

end CriticalArcsAndSeparatingTriples

section MaderDisjointnessAndSize
variable {V : Type*} [Fintype V]

/-- **Mader's same-head disjointness theorem** (Mader 2002): for two `k`-arc-separating
triples with the same heavy head `v` (`k < D.inDegree v`) and distinct tails `u ≠ u'`, their
positive fragments `F₁` and `F₂` are disjoint. -/
theorem IsArcSepTriple.disjoint_pos_of_same_head {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ}
    (hstrong : TauCeti.IsVertexStrong D.AdjHom k) {u u' v : V}
    (hin : k < D.inDegree v) (hu : u ≠ u') {F₁ S₁ B₁ F₂ S₂ B₂ : Set V}
    (h₁ : D.IsArcSepTriple k u v F₁ S₁ B₁) (h₂ : D.IsArcSepTriple k u' v F₂ S₂ B₂) :
    Disjoint F₁ F₂ := by
  by_contra hndisj; obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hndisj
  let I : Set V := F₁ ∩ F₂; let U : Set V := F₁ ∪ F₂
  obtain ⟨z, hzB₁, hzv⟩ := h₁.nonempty_neg_sdiff_of_lt_inDegree hloop hin
  have hI_compl : (I ∪ D.extBoundary I)ᶜ.Nonempty := ⟨z, fun hz ↦ by
    rcases hz with ⟨hz₁, _⟩ | ⟨⟨w, ⟨hw₁, _⟩, hwz⟩, _⟩
    · exact Set.disjoint_left.mp h₁.disjoint_pos_neg hz₁ hzB₁
    · have hm : (w, z) ∈ D.arcSetBetween F₁ B₁ := ⟨hw₁, hzB₁, hwz⟩
      rw [h₁.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hzv hm.2⟩
  have hkI : k ≤ (D.extBoundary I).ncard :=
    le_ncard_extBoundary_of_isVertexStrong hstrong ⟨x, hx₁, hx₂⟩ hI_compl
  have hv_notI : v ∉ D.extBoundary I := by
    rintro ⟨⟨w, ⟨hw₁, hw₂⟩, hwv⟩, _⟩
    have hm₁ : (w, v) ∈ D.arcSetBetween F₁ B₁ := ⟨hw₁, h₁.mem_neg, hwv⟩
    have hm₂ : (w, v) ∈ D.arcSetBetween F₂ B₂ := ⟨hw₂, h₂.mem_neg, hwv⟩
    rw [h₁.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm₁
    rw [h₂.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm₂
    exact hu (hm₁.1.symm.trans hm₂.1)
  have hv₁ : v ∈ D.extBoundary F₁ :=
    ⟨⟨u, h₁.mem_pos, h₁.adj⟩, fun hvF ↦ Set.disjoint_left.mp h₁.disjoint_pos_neg hvF h₁.mem_neg⟩
  have hv₂ : v ∈ D.extBoundary F₂ :=
    ⟨⟨u', h₂.mem_pos, h₂.adj⟩, fun hvF ↦ Set.disjoint_left.mp h₂.disjoint_pos_neg hvF h₂.mem_neg⟩
  have hsum_UI := Set.ncard_union_add_ncard_inter (D.extBoundary U) (D.extBoundary I)
    (Set.toFinite _) (Set.toFinite _)
  have hsum_12 := Set.ncard_union_add_ncard_inter (D.extBoundary F₁) (D.extBoundary F₂)
    (Set.toFinite _) (Set.toFinite _)
  have hle_u : (D.extBoundary U ∪ D.extBoundary I).ncard ≤
      (D.extBoundary F₁ ∪ D.extBoundary F₂).ncard := Set.ncard_le_ncard
    (Set.union_subset (D.extBoundary_union_subset F₁ F₂) (D.extBoundary_inter_subset F₁ F₂))
    (Set.toFinite _)
  have hle_i : (D.extBoundary U ∩ D.extBoundary I).ncard ≤
      ((D.extBoundary F₁ ∩ D.extBoundary F₂) \ {v}).ncard := Set.ncard_le_ncard
    (fun w hw ↦ ⟨D.extBoundary_union_inter_inter_subset F₁ F₂ hw, fun hwv ↦ hv_notI (hwv ▸ hw.2)⟩)
    (Set.toFinite _)
  have hsdiff := Set.ncard_sdiff_singleton_add_one (a := v)
    (s := D.extBoundary F₁ ∩ D.extBoundary F₂) ⟨hv₁, hv₂⟩ (Set.toFinite _)
  have hbd₁ := (h₁.extBoundary_pos_eq hloop hstrong hin).2
  have hbd₂ := (h₂.extBoundary_pos_eq hloop hstrong hin).2
  have hU_lt : (D.extBoundary U).ncard < k := by omega
  have hU_univ : U ∪ D.extBoundary U = Set.univ := by
    by_contra hne
    exact hU_lt.not_ge (le_ncard_extBoundary_of_isVertexStrong hstrong ⟨u, .inl h₁.mem_pos⟩
      (Set.nonempty_compl.mpr hne))
  have hv_bdU : v ∈ D.extBoundary U :=
    ⟨⟨u, .inl h₁.mem_pos, h₁.adj⟩, fun hvU ↦ hvU.elim
      (fun h' ↦ Set.disjoint_left.mp h₁.disjoint_pos_neg h' h₁.mem_neg)
      (fun h' ↦ Set.disjoint_left.mp h₂.disjoint_pos_neg h' h₂.mem_neg)⟩
  have hsub_in : insert v (D.inNeighborSet v) ⊆ {u, u'} ∪ D.extBoundary U := fun w hw ↦ by
    rcases hw with rfl | hwv
    · exact .inr hv_bdU
    · rcases (hU_univ ▸ Set.mem_univ w : w ∈ U ∪ D.extBoundary U) with (hw₁ | hw₂) | hwB
      · have hm : (w, v) ∈ D.arcSetBetween F₁ B₁ := ⟨hw₁, h₁.mem_neg, hwv⟩
        rw [h₁.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact .inl (.inl hm.1)
      · have hm : (w, v) ∈ D.arcSetBetween F₂ B₂ := ⟨hw₂, h₂.mem_neg, hwv⟩
        rw [h₂.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact .inl (.inr hm.1)
      · exact .inr hwB
  have hcard_in : (insert v (D.inNeighborSet v)).ncard = D.inDegree v + 1 := by
    rw [Set.ncard_insert_of_notMem (hloop v) (Set.toFinite _), inDegree_def]
  have hcard_le := Set.ncard_le_ncard hsub_in (Set.toFinite _)
  have hcard_un := Set.ncard_union_le ({u, u'} : Set V) (D.extBoundary U)
  have hcard_pair : ({u, u'} : Set V).ncard = 2 := Set.ncard_pair hu
  omega

/-- **Mader's same-tail disjointness theorem** (dual of `disjoint_pos_of_same_head`). -/
theorem IsArcSepTriple.disjoint_neg_of_same_tail {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ}
    (hstrong : TauCeti.IsVertexStrong D.AdjHom k) {u v v' : V}
    (hout : k < D.outDegree u) (hv : v ≠ v') {F₁ S₁ B₁ F₂ S₂ B₂ : Set V}
    (h₁ : D.IsArcSepTriple k u v F₁ S₁ B₁) (h₂ : D.IsArcSepTriple k u v' F₂ S₂ B₂) :
    Disjoint B₁ B₂ :=
  h₁.reverse.disjoint_pos_of_same_head (isLoopless_reverse_iff.mpr hloop)
    (isVertexStrong_reverse.mpr hstrong) (by simpa using hout) hv h₂.reverse

/-- **Sharp same-head size-sum inequality**: under `k < D.inDegree v` and `u ≠ u'`,
`F₁.ncard + F₂.ncard + k ≤ Fintype.card V`. -/
theorem IsArcSepTriple.ncard_pos_add_le_of_heavy_same_head {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) {u u' v : V}
    (hin : k < D.inDegree v) (hu : u ≠ u') {F₁ S₁ B₁ F₂ S₂ B₂ : Set V}
    (h₁ : D.IsArcSepTriple k u v F₁ S₁ B₁) (h₂ : D.IsArcSepTriple k u' v F₂ S₂ B₂) :
    F₁.ncard + F₂.ncard + k ≤ Fintype.card V := by
  have hdisj := h₁.disjoint_pos_of_same_head hloop hstrong hin hu h₂
  let X₁ : Set V := F₁ \ {u}; let X₂ : Set V := F₂ \ {u'}
  let X₃ : Set V := D.inNeighborSet v; let X₄ : Set V := {v}
  have hd12 : Disjoint X₁ X₂ := hdisj.mono Set.sdiff_subset Set.sdiff_subset
  have hd13 : Disjoint X₁ X₃ := Set.disjoint_left.mpr fun w ⟨hw₁, hwu⟩ hwv ↦ by
    have hm : (w, v) ∈ D.arcSetBetween F₁ B₁ := ⟨hw₁, h₁.mem_neg, hwv⟩
    rw [h₁.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hwu hm.1
  have hd23 : Disjoint X₂ X₃ := Set.disjoint_left.mpr fun w ⟨hw₂, hwu'⟩ hwv ↦ by
    have hm : (w, v) ∈ D.arcSetBetween F₂ B₂ := ⟨hw₂, h₂.mem_neg, hwv⟩
    rw [h₂.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hwu' hm.1
  have hd14 : Disjoint X₁ X₄ := Set.disjoint_singleton_right.mpr fun ⟨hv₁, _⟩ ↦
    Set.disjoint_left.mp h₁.disjoint_pos_neg hv₁ h₁.mem_neg
  have hd24 : Disjoint X₂ X₄ := Set.disjoint_singleton_right.mpr fun ⟨hv₂, _⟩ ↦
    Set.disjoint_left.mp h₂.disjoint_pos_neg hv₂ h₂.mem_neg
  have hd34 : Disjoint X₃ X₄ := Set.disjoint_singleton_right.mpr (hloop v)
  have hcard : (X₁ ∪ X₂ ∪ X₃ ∪ X₄).ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hd14, hd24⟩,
        hd34⟩) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd13, hd23⟩) (Set.toFinite _)
        (Set.toFinite _),
      Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _)] at hcard
  have hX₁ : X₁.ncard + 1 = F₁.ncard :=
    Set.ncard_sdiff_singleton_add_one h₁.mem_pos (Set.toFinite _)
  have hX₂ : X₂.ncard + 1 = F₂.ncard :=
    Set.ncard_sdiff_singleton_add_one h₂.mem_pos (Set.toFinite _)
  have hX₃ : X₃.ncard = D.inDegree v := (inDegree_def D v).symm
  have hX₄ : X₄.ncard = 1 := Set.ncard_singleton v
  omega

/-- **Strict cross-fragment inequality (same heavy head)**: `F₁.ncard < B₂.ncard`. -/
theorem IsArcSepTriple.ncard_pos_lt_neg_of_heavy_same_head {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) {u u' v : V}
    (hin : k < D.inDegree v) (hu : u ≠ u') {F₁ S₁ B₁ F₂ S₂ B₂ : Set V}
    (h₁ : D.IsArcSepTriple k u v F₁ S₁ B₁) (h₂ : D.IsArcSepTriple k u' v F₂ S₂ B₂) :
    F₁.ncard < B₂.ncard := by
  have hk := h₂.one_le_k
  have hle := h₁.ncard_pos_add_le_of_heavy_same_head hloop hstrong hin hu h₂
  have hpart := h₂.ncard_pos_add_sep_add_neg; omega

/-- **Strict cross-fragment inequality (same heavy tail)**: `B₁.ncard < F₂.ncard`. -/
theorem IsArcSepTriple.ncard_neg_lt_pos_of_heavy_same_tail {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) {u v v' : V}
    (hout : k < D.outDegree u) (hv : v ≠ v') {F₁ S₁ B₁ F₂ S₂ B₂ : Set V}
    (h₁ : D.IsArcSepTriple k u v F₁ S₁ B₁) (h₂ : D.IsArcSepTriple k u v' F₂ S₂ B₂) :
    B₁.ncard < F₂.ncard :=
  h₁.reverse.ncard_pos_lt_neg_of_heavy_same_head (isLoopless_reverse_iff.mpr hloop)
    (isVertexStrong_reverse.mpr hstrong) (by simpa using hout) hv h₂.reverse

end MaderDisjointnessAndSize

section HeavyBipartiteForest
variable {V : Type*}

/-- The split bipartite representation of `D` on `V ⊕ V`: `inl u` is adjacent to `inr v` iff
`D.Adj u v`. -/
def bipartiteRep (D : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj | .inl u, .inr v => D.Adj u v | .inr v, .inl u => D.Adj u v | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Definitional unfolding of `Digraph.bipartiteRep`. -/
lemma bipartiteRep_def (D : Digraph V) (x y : V ⊕ V) : D.bipartiteRep.Adj x y ↔
    match x, y with | .inl u, .inr v => D.Adj u v | .inr v, .inl u => D.Adj u v | _, _ => False :=
  .rfl

/-- Left-to-right adjacency in `D.bipartiteRep`. -/
@[simp, grind =] theorem bipartiteRep_adj_inl_inr (D : Digraph V) (u v : V) :
    D.bipartiteRep.Adj (.inl u) (.inr v) ↔ D.Adj u v := .rfl

/-- Right-to-left adjacency in `D.bipartiteRep`. -/
@[simp, grind =] theorem bipartiteRep_adj_inr_inl (D : Digraph V) (v u : V) :
    D.bipartiteRep.Adj (.inr v) (.inl u) ↔ D.Adj u v := .rfl

/-- No edge of `D.bipartiteRep` joins two left vertices. -/
@[simp] theorem not_bipartiteRep_adj_inl_inl (D : Digraph V) (u v : V) :
    ¬ D.bipartiteRep.Adj (.inl u) (.inl v) := id

/-- No edge of `D.bipartiteRep` joins two right vertices. -/
@[simp] theorem not_bipartiteRep_adj_inr_inr (D : Digraph V) (u v : V) :
    ¬ D.bipartiteRep.Adj (.inr u) (.inr v) := id

variable [Fintype V]

/-- The set of `k`-heavy arcs `{(u, v) | D.Adj u v ∧ k < D.outDegree u ∧ k < D.inDegree v}`. -/
def heavyArcSet (D : Digraph V) (k : ℕ) : Set (V × V) :=
  {p | D.Adj p.1 p.2 ∧ k < D.outDegree p.1 ∧ k < D.inDegree p.2}

/-- Definitional unfolding of `Digraph.heavyArcSet`. -/
lemma heavyArcSet_def (D : Digraph V) (k : ℕ) :
    D.heavyArcSet k = {p | D.Adj p.1 p.2 ∧ k < D.outDegree p.1 ∧ k < D.inDegree p.2} := rfl

/-- Membership characterization for `Digraph.heavyArcSet`. -/
@[simp, grind =] theorem mem_heavyArcSet_iff {D : Digraph V} {k : ℕ} {p : V × V} :
    p ∈ D.heavyArcSet k ↔ D.Adj p.1 p.2 ∧ k < D.outDegree p.1 ∧ k < D.inDegree p.2 := .rfl

/-- The spanning subdigraph of `D` consisting of all `k`-heavy arcs. -/
def heavySubdigraph (D : Digraph V) (k : ℕ) : Digraph V := ofArcSet (D.heavyArcSet k)

/-- Definitional unfolding of `Digraph.heavySubdigraph`. -/
lemma heavySubdigraph_def (D : Digraph V) (k : ℕ) :
    D.heavySubdigraph k = ofArcSet (D.heavyArcSet k) := rfl

/-- Adjacency characterization for `Digraph.heavySubdigraph`. -/
@[simp, grind =] theorem heavySubdigraph_adj (D : Digraph V) (k : ℕ) (u v : V) :
    (D.heavySubdigraph k).Adj u v ↔ D.Adj u v ∧ k < D.outDegree u ∧ k < D.inDegree v := .rfl

/-- The `k`-heavy bipartite graph on `{u // k < D.outDegree u} ⊕ {v // k < D.inDegree v}`. -/
def heavyBipartiteGraph (D : Digraph V) (k : ℕ) :
    SimpleGraph ({u : V // k < D.outDegree u} ⊕ {v : V // k < D.inDegree v}) where
  Adj | .inl u, .inr v => D.Adj u.val v.val | .inr v, .inl u => D.Adj u.val v.val | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Definitional unfolding of `Digraph.heavyBipartiteGraph`. -/
lemma heavyBipartiteGraph_def (D : Digraph V) (k : ℕ)
    (x y : {u : V // k < D.outDegree u} ⊕ {v : V // k < D.inDegree v}) :
    (D.heavyBipartiteGraph k).Adj x y ↔ match x, y with
      | .inl u, .inr v => D.Adj u.val v.val
      | .inr v, .inl u => D.Adj u.val v.val
      | _, _ => False := .rfl

/-- Left-to-right adjacency in `D.heavyBipartiteGraph k`. -/
@[simp, grind =] theorem heavyBipartiteGraph_adj_inl_inr (D : Digraph V) (k : ℕ)
    (u : {u : V // k < D.outDegree u}) (v : {v : V // k < D.inDegree v}) :
    (D.heavyBipartiteGraph k).Adj (.inl u) (.inr v) ↔ D.Adj u.val v.val := .rfl

/-- Right-to-left adjacency in `D.heavyBipartiteGraph k`. -/
@[simp, grind =] theorem heavyBipartiteGraph_adj_inr_inl (D : Digraph V) (k : ℕ)
    (v : {v : V // k < D.inDegree v}) (u : {u : V // k < D.outDegree u}) :
    (D.heavyBipartiteGraph k).Adj (.inr v) (.inl u) ↔ D.Adj u.val v.val := .rfl

/-- No edge of `D.heavyBipartiteGraph k` joins two left vertices. -/
@[simp] theorem not_heavyBipartiteGraph_adj_inl_inl (D : Digraph V) (k : ℕ)
    (u u' : {u : V // k < D.outDegree u}) : ¬ (D.heavyBipartiteGraph k).Adj (.inl u) (.inl u') := id

/-- No edge of `D.heavyBipartiteGraph k` joins two right vertices. -/
@[simp] theorem not_heavyBipartiteGraph_adj_inr_inr (D : Digraph V) (k : ℕ)
    (v v' : {v : V // k < D.inDegree v}) : ¬ (D.heavyBipartiteGraph k).Adj (.inr v) (.inr v') := id

/-- Canonical embedding of `D.heavyBipartiteGraph k` into `(D.heavySubdigraph k).bipartiteRep`. -/
def heavyBipartiteGraphEmbedding (D : Digraph V) (k : ℕ) :
    D.heavyBipartiteGraph k ↪g (D.heavySubdigraph k).bipartiteRep where
  toFun := Sum.map Subtype.val Subtype.val
  inj' := Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  map_rel_iff' := by
    rintro (u | v) (u' | v')
    · simp
    · simp [u.property, v'.property]
    · simp [u'.property, v.property]
    · simp

/-- Evaluation of `heavyBipartiteGraphEmbedding`. -/
@[simp] theorem heavyBipartiteGraphEmbedding_apply (D : Digraph V) (k : ℕ)
    (x : {u : V // k < D.outDegree u} ⊕ {v : V // k < D.inDegree v}) :
    D.heavyBipartiteGraphEmbedding k x = Sum.map Subtype.val Subtype.val x := rfl

/-- The number of edges of `D.heavyBipartiteGraph k` equals `(D.heavyArcSet k).ncard`. -/
theorem ncard_edgeSet_heavyBipartiteGraph (D : Digraph V) (k : ℕ) :
    (D.heavyBipartiteGraph k).edgeSet.ncard = (D.heavyArcSet k).ncard := by
  let f : ↑(D.heavyArcSet k) →
      Sym2 ({u : V // k < D.outDegree u} ⊕ {v : V // k < D.inDegree v}) :=
    fun p ↦ s(.inl ⟨p.val.1, p.property.2.1⟩, .inr ⟨p.val.2, p.property.2.2⟩)
  have hinj : Injective f := by
    rintro ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ heq
    rcases Sym2.eq_iff.mp heq with ⟨hl, hr⟩ | ⟨hl, _⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val (Sum.inl.inj hl))
        (congrArg Subtype.val (Sum.inr.inj hr)))
    · exact (Sum.inl_ne_inr hl).elim
  have hrange : Set.range f = (D.heavyBipartiteGraph k).edgeSet := by
    ext e; induction e using Sym2.ind with | _ x y =>
    rcases x with u | v <;> rcases y with u' | v'
    · simp only [Set.mem_range, SimpleGraph.mem_edgeSet, not_heavyBipartiteGraph_adj_inl_inl,
        iff_false, not_exists]
      rintro _ hp; rcases Sym2.eq_iff.mp hp with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact Sum.inr_ne_inl hr
    · simp only [Set.mem_range, SimpleGraph.mem_edgeSet, heavyBipartiteGraph_adj_inl_inr]
      refine ⟨?_, fun huv ↦ ⟨⟨(u.val, v'.val), huv, u.property, v'.property⟩, rfl⟩⟩
      rintro ⟨⟨⟨a, b⟩, hab, _, _⟩, hp⟩
      rcases Sym2.eq_iff.mp hp with ⟨hl, hr⟩ | ⟨hl, _⟩
      · exact congrArg Subtype.val (Sum.inl.inj hl) ▸
          congrArg Subtype.val (Sum.inr.inj hr) ▸ hab
      · exact (Sum.inl_ne_inr hl).elim
    · simp only [Set.mem_range, SimpleGraph.mem_edgeSet, heavyBipartiteGraph_adj_inr_inl]
      refine ⟨?_, fun huv ↦ ⟨⟨(u'.val, v.val), huv, u'.property, v.property⟩, Sym2.eq_swap⟩⟩
      rintro ⟨⟨⟨a, b⟩, hab, _, _⟩, hp⟩
      rcases Sym2.eq_iff.mp hp with ⟨hl, _⟩ | ⟨hl, hr⟩
      · exact (Sum.inl_ne_inr hl).elim
      · exact congrArg Subtype.val (Sum.inl.inj hl) ▸
          congrArg Subtype.val (Sum.inr.inj hr) ▸ hab
    · simp only [Set.mem_range, SimpleGraph.mem_edgeSet, not_heavyBipartiteGraph_adj_inr_inr,
        iff_false, not_exists]
      rintro _ hp; rcases Sym2.eq_iff.mp hp with ⟨hl, _⟩ | ⟨hl, _⟩ <;> exact Sum.inl_ne_inr hl
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq]

/-- **Mader's 1985 Heavy Bipartite Forest Theorem**: in any loopless minimally `k`-vertex-strong
finite digraph (`1 ≤ k`), `(D.heavySubdigraph k).bipartiteRep` is acyclic. -/
theorem isAcyclic_bipartiteRep_heavySubdigraph {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ}
    (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k) : (D.heavySubdigraph k).bipartiteRep.IsAcyclic := by
  let G := (D.heavySubdigraph k).bipartiteRep
  have hsep : ∀ (u v : V), (D.heavySubdigraph k).Adj u v →
      ∃ t : Set V × Set V × Set V, D.IsArcSepTriple k u v t.1 t.2.1 t.2.2 := fun u v huv ↦
    let ⟨Fpos, S, Fneg, ht⟩ :=
      exists_isArcSepTriple_of_isCriticalArc hk hmin.1 (hmin.isCriticalArc huv.1)
    ⟨(Fpos, S, Fneg), ht⟩
  choose t ht using hsep
  let wt : G.Dart → ℕ := fun d ↦ match d with
    | ⟨(.inl u, .inr v), hadj⟩ => (t u v hadj).1.ncard
    | ⟨(.inr v, .inl u), hadj⟩ => (t u v hadj).2.2.ncard
    | ⟨(.inl _, .inl _), hadj⟩ => hadj.elim
    | ⟨(.inr _, .inr _), hadj⟩ => hadj.elim
  have hstep : ∀ d₁ d₂ : G.Dart, d₁.snd = d₂.fst → d₁.edge ≠ d₂.edge → wt d₁ < wt d₂ := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hlink hedge
    rcases x₁ with u | v <;> rcases y₁ with u₁ | v₁
    · exact h₁.elim
    · rcases x₂ with u₂ | v₂ <;> rcases y₂ with u' | v'
      · exact (Sum.inr_ne_inl hlink).elim
      · exact (Sum.inr_ne_inl hlink).elim
      · obtain rfl : v₁ = v₂ := Sum.inr.inj hlink
        exact (ht u v₁ h₁).ncard_pos_lt_neg_of_heavy_same_head hloop hmin.1 h₁.2.2
          (fun heq ↦ hedge (by subst heq; exact Sym2.eq_swap)) (ht u' v₁ h₂)
      · exact h₂.elim
    · rcases x₂ with u₂ | v₂ <;> rcases y₂ with u' | v'
      · exact h₂.elim
      · obtain rfl : u₁ = u₂ := Sum.inl.inj hlink
        exact (ht u₁ v h₁).ncard_neg_lt_pos_of_heavy_same_tail hloop hmin.1 h₁.2.1
          (fun heq ↦ hedge (by subst heq; exact Sym2.eq_swap)) (ht u₁ v' h₂)
      · exact (Sum.inl_ne_inr hlink).elim
      · exact (Sum.inl_ne_inr hlink).elim
    · exact h₁.elim
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]; intro v c hc; set l := c.darts
  have hlen : l.length = c.length := c.length_darts
  have h3 : 3 ≤ l.length := hlen ▸ hc.three_le_length
  have hedge_ne : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i ≠ j → l[i].edge ≠ l[j].edge := fun {i j} hi hj hij heq ↦ hij (congrArg Fin.val
    (List.nodup_iff_injective_getElem.mp hc.edges_nodup
      (a₁ := ⟨i, by rw [c.length_edges, ← hlen]; exact hi⟩)
      (a₂ := ⟨j, by rw [c.length_edges, ← hlen]; exact hj⟩)
      (by simpa only [SimpleGraph.Walk.getElem_edges_eq_edge_getElem_darts] using heq)))
  have hmono : ∀ j (hj : j < l.length), wt l[0] ≤ wt l[j] := by
    intro j; induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj; have hj0 : j < l.length := by omega
      have hlink : l[j].snd = l[j + 1].fst := by
        simp [l, SimpleGraph.Walk.darts_getElem_eq_getVert]
      exact (ih hj0).trans (hstep l[j] l[j + 1] hlink (hedge_ne hj0 hj (by omega))).le
  have hlast_lt : l.length - 1 < l.length := by omega
  have hclose_link : l[l.length - 1].snd = l[0].fst := by
    have h0 : 0 < l.length := by omega
    have hidx : l.length - 1 + 1 = c.length := by rw [← hlen]; omega
    rw [SimpleGraph.Walk.darts_getElem_eq_getVert (l.length - 1) hlast_lt,
      SimpleGraph.Walk.darts_getElem_eq_getVert 0 h0]
    change c.getVert (l.length - 1 + 1) = c.getVert 0
    rw [hidx, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  have hclose := hstep l[l.length - 1] l[0] hclose_link (hedge_ne hlast_lt (by omega) (by omega))
  have hle := hmono (l.length - 1) hlast_lt; omega

/-- The `k`-heavy bipartite graph `D.heavyBipartiteGraph k` is acyclic whenever `D` is loopless
and minimally `k`-vertex-strong (`1 ≤ k`). -/
theorem isAcyclic_heavyBipartiteGraph {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) : (D.heavyBipartiteGraph k).IsAcyclic :=
  (isAcyclic_bipartiteRep_heavySubdigraph hloop hk hmin).embedding
    (D.heavyBipartiteGraphEmbedding k)

/-- **Mader's 1985 linear heavy-arc bound**: if a loopless minimally `k`-vertex-strong finite
digraph (`1 ≤ k`) has at least one `k`-heavy arc, then
`(D.heavyArcSet k).ncard + 1 ≤ {u | k < D.outDegree u}.ncard + {v | k < D.inDegree v}.ncard`. -/
theorem ncard_heavyArcSet_le_of_pos {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k) (hpos : 0 < (D.heavyArcSet k).ncard) :
    (D.heavyArcSet k).ncard + 1 ≤
      {u : V | k < D.outDegree u}.ncard + {v : V | k < D.inDegree v}.ncard := by
  obtain ⟨⟨u, v⟩, -, hu, _⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  have : Nonempty ({u : V // k < D.outDegree u} ⊕ {v : V // k < D.inDegree v}) := ⟨.inl ⟨u, hu⟩⟩
  have hle := (isAcyclic_heavyBipartiteGraph hloop hk hmin).ncard_edgeSet_add_one_le_card
  rw [ncard_edgeSet_heavyBipartiteGraph, Nat.card_sum] at hle
  exact hle.trans_eq (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; rfl)

end HeavyBipartiteForest

section MaderDegreeTwoFragment
variable {V : Type*}

private lemma ncard_sdiff_add_ncard_inter_eq [Finite V] (A B : Set V) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  rw [← Set.ncard_union_eq (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
    (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]

private lemma compl_union_nonempty_of_ncard_lt [Finite V] {A B : Set V}
    (hlt : B.ncard < Aᶜ.ncard) : (A ∪ B)ᶜ.Nonempty := by
  rw [← Set.ncard_pos (Set.toFinite _), Set.compl_union]
  have hsd := ncard_sdiff_add_ncard_inter_eq Aᶜ B
  have hint := Set.ncard_le_ncard (Set.inter_subset_right (s := Aᶜ) (t := B)) (Set.toFinite _)
  change 0 < (Aᶜ \ B).ncard; omega

private lemma ncard_extBoundary_le_setArcCountBetween_compl [Finite V] (D : Digraph V) (X : Set V) :
    (D.extBoundary X).ncard ≤ D.setArcCountBetween X Xᶜ := by
  have hex : ∀ y : ↑(D.extBoundary X), ∃ x ∈ X, D.Adj x y.val := fun y ↦ y.property.1
  choose f hfX hfAdj using hex
  let g : ↑(D.extBoundary X) → V × V := fun y ↦ (f y, y.val)
  have hinj : Injective g := fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)
  rw [setArcCountBetween_def, ← Nat.card_coe_set_eq, ← Set.ncard_range_of_injective hinj]
  exact Set.ncard_le_ncard (by rintro _ ⟨y, rfl⟩; exact ⟨hfX y, y.property.2, hfAdj y⟩)
      (Set.toFinite _)

private theorem not_isArcSepTriple_two_of_forall_three_le_inDegree [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hmin : D.IsMinimallyStrong 2) :
    ∀ (m : ℕ) (u₀ v₀ : V) (A₀ S₀ B₀ : Set V),
      B₀.ncard = m → D.IsArcSepTriple 2 u₀ v₀ A₀ S₀ B₀ → 3 ≤ B₀ᶜ.ncard →
      ¬ (∀ w ∈ B₀, 3 ≤ D.inDegree w) := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u₀ v₀ A₀ S₀ B₀ hm hsep hcompl3 hC
    obtain ⟨s₀, hs₀⟩ := Set.ncard_eq_one.mp
      (show S₀.ncard = 1 by have := hsep.ncard_sep; omega)
    have hm2 : 2 ≤ m := by
      have hsub : D.inNeighborSet v₀ ⊆ (B₀ \ {v₀}) ∪ {s₀, u₀} := fun w hw ↦ by
        rcases (hsep.union_eq_univ ▸ Set.mem_univ w : w ∈ A₀ ∪ S₀ ∪ B₀) with (hwA | hwS) | hwB
        · have hm' : (w, v₀) ∈ D.arcSetBetween A₀ B₀ := ⟨hwA, hsep.mem_neg, hw⟩
          rw [hsep.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm'
          exact .inr (.inr hm'.1)
        · exact .inr (.inl (by rwa [hs₀] at hwS))
        · exact .inl ⟨hwB, hloop.ne_of_adj hw⟩
      have := hC v₀ hsep.mem_neg
      have := (inDegree_def D v₀).symm ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      have := Set.ncard_union_le (B₀ \ {v₀}) ({s₀, u₀} : Set V)
      have := Set.ncard_sdiff_singleton_add_one hsep.mem_neg (Set.toFinite _)
      have : ({s₀, u₀} : Set V).ncard ≤ 2 := (Set.ncard_insert_le s₀ {u₀}).trans (by simp)
      omega
    have hm3 : 3 ≤ m := by
      obtain ⟨w₀, hw₀B, hw₀v⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < B₀.ncard) v₀
      have hsub : D.inNeighborSet w₀ ⊆ (B₀ \ {w₀}) ∪ {s₀} := fun w hw ↦ by
        rcases (hsep.union_eq_univ ▸ Set.mem_univ w : w ∈ A₀ ∪ S₀ ∪ B₀) with (hwA | hwS) | hwB
        · have hm' : (w, w₀) ∈ D.arcSetBetween A₀ B₀ := ⟨hwA, hw₀B, hw⟩
          rw [hsep.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm'
          exact (hw₀v hm'.2).elim
        · exact .inr (by rwa [hs₀] at hwS)
        · exact .inl ⟨hwB, hloop.ne_of_adj hw⟩
      have := hC w₀ hw₀B
      have := (inDegree_def D w₀).symm ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      have := Set.ncard_union_le (B₀ \ {w₀}) ({s₀} : Set V)
      have := Set.ncard_sdiff_singleton_add_one hw₀B (Set.toFinite _)
      have : ({s₀} : Set V).ncard = 1 := Set.ncard_singleton s₀
      omega
    have hBB : 2 * m ≤ D.setArcCountBetween B₀ B₀ + 1 := by
      let B₀f : Finset V := B₀.toFinset
      have hB₀f : #B₀f = m := by rw [← Set.ncard_eq_toFinset_card']; exact hm
      have hsum_ge : 3 * m ≤ ∑ w ∈ B₀f, D.inDegree w :=
        (show 3 * m = ∑ _w ∈ B₀f, 3 by simp [hB₀f, mul_comm]).trans_le
          (Finset.sum_le_sum fun w hw ↦ hC w (Set.mem_toFinset.mp hw))
      have hsum_eq : ∑ w ∈ B₀f, D.inDegree w = D.setArcCountBetween Set.univ B₀ := by
        simpa [B₀f] using sum_inDegree_mem_eq_setArcCountBetween_univ D B₀f
      have hsplit : D.setArcCountBetween Set.univ B₀ = D.setArcCountBetween A₀ B₀ +
          D.setArcCountBetween S₀ B₀ + D.setArcCountBetween B₀ B₀ := by
        rw [← hsep.union_eq_univ, setArcCountBetween_union_left_of_disjoint D
          (Set.disjoint_union_left.mpr ⟨hsep.disjoint_pos_neg, hsep.disjoint_sep_neg⟩) B₀,
          setArcCountBetween_union_left_of_disjoint D hsep.disjoint_pos_sep B₀]
      have hAB : D.setArcCountBetween A₀ B₀ = 1 := by
        rw [setArcCountBetween_def, hsep.arcSetBetween_eq, Set.ncard_singleton]
      have hSB : D.setArcCountBetween S₀ B₀ ≤ m := by
        have hinj : Injective (Prod.mk s₀ : V → V × V) := fun _ _ h ↦ (Prod.mk.inj h).2
        rw [setArcCountBetween_def, hs₀, ← hm, ← Set.ncard_image_of_injective B₀ hinj]
        exact Set.ncard_le_ncard (by rintro ⟨a, b⟩ ⟨ha, hb, _⟩; exact ⟨b, hb, Prod.ext ha.symm rfl⟩)
          (Set.toFinite _)
      omega
    have hex_x : ∃ x ∈ B₀, 2 < D.outDegree x ∧ 2 ≤ (D.outNeighborSet x ∩ B₀).ncard := by
      by_contra! hno
      let R₀ : Set V := B₀ ∩ {x | 2 < D.outDegree x}
      let X₀ : Set V := B₀ ∩ {x | D.outDegree x = 2}
      have hdisjRX : Disjoint R₀ X₀ := Set.disjoint_left.mpr fun _ ⟨_, hgt⟩ ⟨_, heq⟩ ↦ by
        change 2 < D.outDegree _ at hgt; change D.outDegree _ = 2 at heq; omega
      have hunRX : R₀ ∪ X₀ = B₀ := by
        ext x; simp only [R₀, X₀, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
        rcases eq_or_lt_of_le (hloop.le_outDegree_of_isVertexStrong hmin.1 x) with heq | hgt
        exacts [.inr ⟨hx, heq.symm⟩, .inl ⟨hx, hgt⟩]
      have hcardRX : R₀.ncard + X₀.ncard = m := by
        rw [← Set.ncard_union_eq hdisjRX (Set.toFinite _) (Set.toFinite _), hunRX, hm]
      have hRB_le : D.setArcCountBetween R₀ B₀ ≤ R₀.ncard := by
        have hsum := sum_ncard_outNeighborSet_inter_eq_setArcCountBetween D R₀.toFinset B₀
        rw [Set.coe_toFinset] at hsum; rw [← hsum, Set.ncard_eq_toFinset_card']
        calc ∑ u ∈ R₀.toFinset, (D.outNeighborSet u ∩ B₀).ncard
            ≤ ∑ _u ∈ R₀.toFinset, 1 := Finset.sum_le_sum fun u hu ↦ by
              have hu' : u ∈ B₀ ∧ 2 < D.outDegree u := Set.mem_toFinset.mp hu
              have := hno u hu'.1 hu'.2; omega
          _ = #R₀.toFinset := by simp
      have hX_split : D.setArcCountBetween X₀ B₀ + D.setArcCountBetween X₀ B₀ᶜ = 2 * X₀.ncard := by
        rw [← setArcCountBetween_union_right_of_disjoint D X₀ disjoint_compl_right,
          Set.union_compl_self]
        have hsum := sum_outDegree_mem_eq_setArcCountBetween_univ D X₀.toFinset
        rw [Set.coe_toFinset] at hsum; rw [← hsum, Set.ncard_eq_toFinset_card']
        calc ∑ u ∈ X₀.toFinset, D.outDegree u = ∑ _u ∈ X₀.toFinset, 2 :=
              Finset.sum_congr rfl fun u hu ↦ (Set.mem_toFinset.mp hu).2
          _ = 2 * #X₀.toFinset := by simp [mul_comm]
      have hBB_split : D.setArcCountBetween B₀ B₀ =
          D.setArcCountBetween R₀ B₀ + D.setArcCountBetween X₀ B₀ := by
        rw [← setArcCountBetween_union_left_of_disjoint D hdisjRX B₀, hunRX]
      have hr_le : R₀.ncard + D.setArcCountBetween X₀ B₀ᶜ ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos R₀.ncard with hr0 | hr_pos
      · have hX_eq : X₀ = B₀ := by
          rw [← hunRX, (Set.ncard_eq_zero (Set.toFinite _)).mp hr0, Set.empty_union]
        have hbd_le : (D.extBoundary B₀).ncard ≤ 1 := by
          have := ncard_extBoundary_le_setArcCountBetween_compl D B₀; rw [hX_eq] at hr_le; omega
        have := le_ncard_extBoundary_of_isVertexStrong hmin.1 ⟨v₀, hsep.mem_neg⟩
          (compl_union_nonempty_of_ncard_lt (by omega)); omega
      · obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp (by omega : R₀.ncard = 1)
        have hbdX_sub : D.extBoundary X₀ ⊆ {x₀} := by
          rintro y ⟨⟨a, haX, hay⟩, hyNotX⟩
          by_cases hyB : y ∈ B₀
          · exact hx₀ ▸ (hunRX.symm ▸ hyB : y ∈ R₀ ∪ X₀).resolve_right hyNotX
          · have : 0 < D.setArcCountBetween X₀ B₀ᶜ := by
              rw [setArcCountBetween_def]
              exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨(a, y), haX, hyB, hay⟩
            omega
        have hbdX_le : (D.extBoundary X₀).ncard ≤ 1 :=
          (Set.ncard_le_ncard hbdX_sub (Set.toFinite _)).trans_eq (Set.ncard_singleton x₀)
        have hcompl_ne : (X₀ ∪ D.extBoundary X₀)ᶜ.Nonempty := by
          obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < B₀ᶜ.ncard)
          exact ⟨z, fun hzU ↦ hz (hzU.elim And.left fun hzB ↦
            hunRX ▸ Set.mem_union_left X₀ (hx₀.symm ▸ hbdX_sub hzB))⟩
        have := le_ncard_extBoundary_of_isVertexStrong hmin.1
          ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hcompl_ne; omega
    obtain ⟨x, hxB₀, hx_out, hnbr2⟩ := hex_x
    have hnbr1 : 1 < (D.outNeighborSet x ∩ B₀).ncard := by omega
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hnbr1
    obtain ⟨A₁, S₁, B₁, h₁⟩ :=
      exists_isArcSepTriple_of_isCriticalArc (by omega) hmin.1 (hmin.isCriticalArc hy₁.1)
    obtain ⟨A₂, S₂, B₂, h₂⟩ :=
      exists_isArcSepTriple_of_isCriticalArc (by omega) hmin.1 (hmin.isCriticalArc hy₂.1)
    have hdisjB := h₁.disjoint_neg_of_same_tail hloop hmin.1 hx_out hy_ne h₂
    have hchoice : 2 ≤ (B₀ ∪ B₁)ᶜ.ncard ∨ 2 ≤ (B₀ ∪ B₂)ᶜ.ncard := by
      have hd := hdisjB.mono (Set.inter_subset_right (s := B₀ᶜ)) (Set.inter_subset_right (s := B₀ᶜ))
      have hle_sum : (B₀ᶜ ∩ B₁).ncard + (B₀ᶜ ∩ B₂).ncard ≤ B₀ᶜ.ncard := by
        rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
          (Set.toFinite _)
      have hs1 := ncard_sdiff_add_ncard_inter_eq B₀ᶜ B₁
      have hs2 := ncard_sdiff_add_ncard_inter_eq B₀ᶜ B₂
      rw [show (B₀ ∪ B₁)ᶜ = B₀ᶜ \ B₁ by rw [Set.compl_union]; rfl,
        show (B₀ ∪ B₂)ᶜ = B₀ᶜ \ B₂ by rw [Set.compl_union]; rfl]; omega
    obtain ⟨y, Aₑ, Sₑ, Bₑ, hyB₀, hₑ, hUcompl2⟩ : ∃ (y : V) (Aₑ Sₑ Bₑ : Set V),
        y ∈ B₀ ∧ D.IsArcSepTriple 2 x y Aₑ Sₑ Bₑ ∧ 2 ≤ (B₀ ∪ Bₑ)ᶜ.ncard :=
      hchoice.elim (fun h ↦ ⟨y₁, A₁, S₁, B₁, hy₁.2, h₁, h⟩)
        (fun h ↦ ⟨y₂, A₂, S₂, B₂, hy₂.2, h₂, h⟩)
    let U : Set V := B₀ ∪ Bₑ; let B' : Set V := B₀ ∩ Bₑ
    have hU_in2 : 2 ≤ (D.reverse.extBoundary U).ncard := by
      rcases (U ∪ D.reverse.extBoundary U)ᶜ.eq_empty_or_nonempty with hemp | hne
      · exact hUcompl2.trans (Set.ncard_le_ncard (fun w hw ↦
          (Set.compl_empty_iff.mp hemp ▸ Set.mem_univ w : w ∈ U ∪ _).resolve_left hw)
          (Set.toFinite _))
      · exact le_ncard_inBoundary_of_isVertexStrong hmin.1 ⟨y, .inl hyB₀⟩ hne
    have hB₀_in : (D.reverse.extBoundary B₀).ncard ≤ 2 := by
      have := Set.ncard_le_ncard hsep.inBoundary_neg_subset (Set.toFinite _)
      have := Set.ncard_insert_le u₀ S₀; have := hsep.ncard_sep; omega
    have hBₑ_in : (D.reverse.extBoundary Bₑ).ncard ≤ 2 := by
      have := Set.ncard_le_ncard hₑ.inBoundary_neg_subset (Set.toFinite _)
      have := Set.ncard_insert_le x Sₑ; have := hₑ.ncard_sep; omega
    have hsubmod : (D.reverse.extBoundary U).ncard + (D.reverse.extBoundary B').ncard ≤
        (D.reverse.extBoundary B₀).ncard + (D.reverse.extBoundary Bₑ).ncard :=
      D.reverse.ncard_extBoundary_union_add_inter_le (Set.toFinite _) (Set.toFinite _)
    have hB'_in_le : (D.reverse.extBoundary B').ncard ≤ 2 := by omega
    have hyB' : y ∈ B' := ⟨hyB₀, hₑ.mem_neg⟩
    have hxNotB' : x ∉ B' := fun hx ↦ Set.disjoint_left.mp hₑ.disjoint_pos_neg hₑ.mem_pos hx.2
    have hB'_lt : B'.ncard < m := hm ▸ Set.ncard_lt_ncard
      ⟨Set.inter_subset_left, fun hsub ↦ hxNotB' (hsub hxB₀)⟩ (Set.toFinite _)
    have hB'_compl4 : 4 ≤ B'ᶜ.ncard := by
      have hle := Set.ncard_le_ncard (s := insert x B₀ᶜ) (t := B'ᶜ)
        (by rintro w (rfl | hw); exacts [hxNotB', fun hw' ↦ hw hw'.1]) (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem (not_not.mpr hxB₀) (Set.toFinite _)] at hle; omega
    have hB'_in_ge := le_ncard_inBoundary_of_isVertexStrong hmin.1 ⟨y, hyB'⟩
      (compl_union_nonempty_of_ncard_lt (by omega))
    have hx_bd : x ∈ D.reverse.extBoundary B' := ⟨⟨y, hyB', hₑ.adj⟩, hxNotB'⟩
    let S' : Set V := D.reverse.extBoundary B' \ {x}; let A' : Set V := (B' ∪ S')ᶜ
    have hS'_card : S'.ncard + 1 = 2 := by
      have hsd : S'.ncard + 1 = (D.reverse.extBoundary B').ncard :=
        Set.ncard_sdiff_singleton_add_one hx_bd (Set.toFinite _)
      omega
    have hsep' : D.IsArcSepTriple 2 x y A' S' B' :=
      { disjoint_pos_sep := Set.disjoint_left.mpr fun _ hwA hwS ↦ hwA (.inr hwS)
        disjoint_pos_neg := Set.disjoint_left.mpr fun _ hwA hwB ↦ hwA (.inl hwB)
        disjoint_sep_neg := Set.disjoint_left.mpr fun _ hwS hwB ↦ hwS.1.2 hwB
        union_eq_univ := by
          ext w; simp only [A', Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
        mem_pos := fun hxU ↦ hxU.elim hxNotB' fun hxS ↦ hxS.2 rfl
        mem_neg := hyB'
        ncard_sep := hS'_card
        arcSetBetween_eq := by
          ext ⟨a, b⟩; simp only [mem_arcSetBetween_iff, Set.mem_singleton_iff, Prod.mk.injEq]
          refine ⟨?_, by rintro ⟨rfl, rfl⟩; exact ⟨fun hxU ↦ hxU.elim hxNotB'
            fun hxS ↦ hxS.2 rfl, hyB', hₑ.adj⟩⟩
          rintro ⟨haA', hbB', hab⟩
          have hax : a = x := by_contra fun hne ↦
            haA' (.inr ⟨⟨⟨b, hbB', hab⟩, fun ha ↦ haA' (.inl ha)⟩, hne⟩)
          have hm' : (x, b) ∈ D.arcSetBetween Aₑ Bₑ := ⟨hₑ.mem_pos, hbB'.2, hax ▸ hab⟩
          rw [hₑ.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm'
          exact ⟨hax, hm'.2⟩ }
    exact ih B'.ncard hB'_lt x y A' S' B' rfl hsep' (by omega) fun w hw ↦ hC w hw.1

/-- **Mader's 2002 Degree-2 Fragment Theorem (indegree form)**: in a loopless minimally
`2`-vertex-strong finite digraph `D`, for any arc `(u, v)` with `2 < D.outDegree u` and
`2`-arc-separating triple `(Fpos, S, Fneg)`, `Fneg` contains a vertex of indegree `2`. -/
theorem IsMinimallyStrong.nonempty_inter_inDegree_two_of_heavy [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hmin : D.IsMinimallyStrong 2) {u v : V}
    (hout : 2 < D.outDegree u) {Fpos S Fneg : Set V}
    (hsep : D.IsArcSepTriple 2 u v Fpos S Fneg) :
    (Fneg ∩ {y : V | D.inDegree y = 2}).Nonempty := by
  have hcompl3 : 3 ≤ Fnegᶜ.ncard := by
    have hsub : insert u (D.outNeighborSet u \ {v}) ⊆ Fnegᶜ := by
      rintro w (rfl | ⟨huw, hwv⟩)
      · exact fun huN ↦ Set.disjoint_left.mp hsep.disjoint_pos_neg hsep.mem_pos huN
      · intro hwN; have hm : (u, w) ∈ D.arcSetBetween Fpos Fneg := ⟨hsep.mem_pos, hwN, huw⟩
        rw [hsep.arcSetBetween_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm; exact hwv hm.2
    have hu_not : u ∉ D.outNeighborSet u \ {v} := fun h ↦ hloop u h.1
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hu_not (Set.toFinite _)] at hle
    have hsd := Set.pred_ncard_le_ncard_sdiff_singleton (D.outNeighborSet u) v
    rw [← outDegree_def] at hsd; omega
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  refine not_isArcSepTriple_two_of_forall_three_le_inDegree hloop hmin Fneg.ncard u v Fpos S Fneg
    rfl hsep hcompl3 fun w hw ↦ ?_
  have hge2 := hloop.le_inDegree_of_isVertexStrong hmin.1 w
  have hne2 : D.inDegree w ≠ 2 := fun h2 ↦ by
    have hm : w ∈ Fneg ∩ {y : V | D.inDegree y = 2} := ⟨hw, h2⟩; rw [hne] at hm; exact hm
  omega

/-- **Mader's 2002 Degree-2 Fragment Theorem (outdegree form)**: in a loopless minimally
`2`-vertex-strong finite digraph `D`, for any arc `(u, v)` with `2 < D.inDegree v` and
`2`-arc-separating triple `(Fpos, S, Fneg)`, `Fpos` contains a vertex of outdegree `2`. -/
theorem IsMinimallyStrong.nonempty_inter_outDegree_two_of_heavy [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hmin : D.IsMinimallyStrong 2) {u v : V}
    (hin : 2 < D.inDegree v) {Fpos S Fneg : Set V}
    (hsep : D.IsArcSepTriple 2 u v Fpos S Fneg) :
    (Fpos ∩ {x : V | D.outDegree x = 2}).Nonempty := by
  simpa [inDegree_reverse] using
    (isMinimallyStrong_reverse_iff.mpr hmin).nonempty_inter_inDegree_two_of_heavy
      (isLoopless_reverse_iff.mpr hloop) (by simpa using hin) hsep.reverse

end MaderDegreeTwoFragment

section Witnesses

/-- Positive witness: `K_{2,2}` is minimally `2`-vertex-strong. -/
theorem isMinimallyStrong_completeBipartiteGraph_two_two :
    (Digraph.completeBipartiteGraph (Fin 2) (Fin 2)).IsMinimallyStrong 2 := by
  let D := Digraph.completeBipartiteGraph (Fin 2) (Fin 2)
  have hloop : D.IsLoopless := by rintro (i | j) h <;> simp [D] at h
  have hstrong : TauCeti.IsVertexStrong D.AdjHom 2 := by
    rw [isVertexStrong_iff_card_and_induce_compl]; refine ⟨by simp, fun S hS ↦ ?_⟩
    have hL : ∃ a : Fin 2, Sum.inl a ∉ S := by
      by_contra! hall
      have h2 : 2 ≤ S.ncard := (Set.ncard_pair (by decide : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠
        .inl 1)).symm.trans_le (Set.ncard_le_ncard (by rintro _ (rfl | rfl) <;> exact hall _)
        (Set.toFinite _))
      omega
    have hR : ∃ b : Fin 2, Sum.inr b ∉ S := by
      by_contra! hall
      have h2 : 2 ≤ S.ncard := (Set.ncard_pair (by decide : (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠
        .inr 1)).symm.trans_le (Set.ncard_le_ncard (by rintro _ (rfl | rfl) <;> exact hall _)
        (Set.toFinite _))
      omega
    obtain ⟨a₀, ha₀⟩ := hL; obtain ⟨b₀, hb₀⟩ := hR
    have hto : ∀ x : ↑Sᶜ, ReflTransGen (D.induce Sᶜ).Adj x ⟨.inr b₀, hb₀⟩ := by
      rintro ⟨a | b, hx⟩
      · exact .single (by simp [D])
      · exact (ReflTransGen.single (b := ⟨.inl a₀, ha₀⟩) (by simp [D])).tail (by simp [D])
    have hfrom : ∀ y : ↑Sᶜ, ReflTransGen (D.induce Sᶜ).Adj ⟨.inr b₀, hb₀⟩ y := by
      rintro ⟨a | b, hy⟩
      · exact .single (by simp [D])
      · exact (ReflTransGen.single (b := ⟨.inl a₀, ha₀⟩) (by simp [D])).tail (by simp [D])
    exact fun x y ↦ (hto x).trans (hfrom y)
  have hdeg : ∀ x : Fin 2 ⊕ Fin 2, D.outDegree x = 2 := by
    rintro (a | b)
    · have heq : D.outNeighborSet (.inl a) = {.inr 0, .inr 1} := by
        ext (i | j)
        · simp [D]
        · fin_cases j <;> simp [D]
      rw [outDegree_def, heq, Set.ncard_pair (by decide)]
    · have heq : D.outNeighborSet (.inr b) = {.inl 0, .inl 1} := by
        ext (i | j)
        · fin_cases i <;> simp [D]
        · simp [D]
      rw [outDegree_def, heq, Set.ncard_pair (by decide)]
  exact ⟨hstrong, fun u v huv ↦ (hloop.isCriticalArc_of_outDegree_eq huv (hdeg u)).2⟩

/-- Negative witness: the bidirected complete digraph `K_4` is not minimally `2`-vertex-strong. -/
theorem not_isMinimallyStrong_toDigraph_top_fin_four :
    ¬ ((⊤ : SimpleGraph (Fin 4)).toDigraph).IsMinimallyStrong 2 := by
  let D := (⊤ : SimpleGraph (Fin 4)).toDigraph
  intro hmin; refine hmin.2 0 1 (by simp) ?_
  rw [isVertexStrong_iff_card_and_induce_compl]; refine ⟨by simp, fun S hS ↦ ?_⟩
  have hw : ∃ w : Fin 4, (w = 2 ∨ w = 3) ∧ w ∉ S := by
    by_contra! hall
    have h2 : 2 ≤ S.ncard := (Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)).symm.trans_le
      (Set.ncard_le_ncard (by rintro x (rfl | rfl); exacts [hall 2 (.inl rfl), hall 3 (.inr rfl)])
        (Set.toFinite _))
    omega
  obtain ⟨w, hw23, hwS⟩ := hw
  have hw0 : w ≠ 0 := by rcases hw23 with rfl | rfl <;> decide
  have hw1 : w ≠ 1 := by rcases hw23 with rfl | rfl <;> decide
  have hto : ∀ x : ↑Sᶜ, ReflTransGen ((D.deleteArc 0 1).induce Sᶜ).Adj x ⟨w, hwS⟩ := fun x ↦ by
    by_cases hxw : x.val = w
    · exact (Subtype.ext hxw : x = ⟨w, hwS⟩) ▸ .refl
    · exact .single (induce_adj.mpr ⟨by simp [D, hxw], fun h ↦ hw1 h.2⟩)
  have hfrom : ∀ y : ↑Sᶜ, ReflTransGen ((D.deleteArc 0 1).induce Sᶜ).Adj ⟨w, hwS⟩ y := fun y ↦ by
    by_cases hwy : w = y.val
    · exact (Subtype.ext hwy : ⟨w, hwS⟩ = y) ▸ .refl
    · exact .single (induce_adj.mpr ⟨by simp [D, hwy], fun h ↦ hw0 h.1⟩)
  exact fun x y ↦ (hto x).trans (hfrom y)

end Witnesses

end Digraph
