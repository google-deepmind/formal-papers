module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Total Graphs and Total Colorings

This module develops the *total graph* `G.totalGraph` of a simple graph `G` on `V ⊕ G.edgeSet`
together with upper and lower bounds on the total chromatic number `G.totalGraph.chromaticNumber`.

In `G.totalGraph`, vertices `Sum.inl u`, `Sum.inl v` are adjacent iff `G.Adj u v`; a vertex
`Sum.inl v` and edge `Sum.inr e` are adjacent iff `v ∈ (e : Sym2 V)`; and edges `Sum.inr e₁`,
`Sum.inr e₂` are adjacent iff they are distinct and share an endpoint (`G.lineGraph.Adj`).
Combining a vertex coloring with a proper edge coloring on disjoint palettes gives
`χ''(G) ≤ χ'(G) + χ(G)` and, via Vizing's theorem
(`SimpleGraph.colorable_lineGraph_maxDegree_add_one`), the general bound
`χ''(G) ≤ χ(G) + Δ(G) + 1`. Every star `{v} ∪ E(v)` forms a clique of size `G.degree v + 1`,
giving the lower bound `Δ(G) + 1 ≤ χ''(G)` on nonempty finite graphs.

Using leaf-peeling induction on finite trees (`IsTree.exists_vert_degree_one_of_nontrivial`),
we prove `χ'(T) = Δ(T)` and deduce Behzad's bound `χ''(T) ≤ Δ(T) + 2` for every finite tree
`T` (in particular, `4`-total-colorability when `Δ(T) ≤ 2`). Explicit colorings and lower-bound
on stars `K_{1, n}` (including `K_{1, 5}`) and paths `P_n` (`P_2`, `P_3`, `P_4`) establish
non-vacuity and sharpness of both `Δ(T) + 1` and `Δ(T) + 2`.

## Main declarations

- `SimpleGraph.totalGraph`, `totalGraph_adj_def`, `totalGraph_adj_inl_inl`,
  `totalGraph_adj_inl_inr`, `totalGraph_adj_inr_inl`, `totalGraph_adj_inr_inr`,
  `totalGraph_adj_inr_inr_iff_lineGraph`, `totalGraph_bot`, `totalGraphInlEmb`, `totalGraphInrEmb`,
  `totalGraphHomOfLE`, `Iso.totalGraph`, and colorability/chromatic-number monotonicity.
- `SimpleGraph.totalGraphSumColoring`, `totalGraphScheduleColoringOfLineGraph`,
  `totalGraphScheduleColoring`, `Colorable.totalGraph_add_of_lineGraph`,
  `colorable_totalGraph_add_of_isProperEdgeColoring`, `chromaticNumber_totalGraph_le_add`,
  `Colorable.totalGraph_add_one_add_of_forall_degree_le`,
  `Colorable.totalGraph_maxDegree_add_one_add`,
  `chromaticNumber_totalGraph_le_chromaticNumber_add_maxDegree_add_one`,
  `IsBipartite.colorable_totalGraph_maxDegree_add_three`.
- `SimpleGraph.totalGraphStarClique`, `isClique_totalGraphStarClique`,
  `ncard_totalGraphStarClique`, `degree_add_one_le_of_totalGraph_coloring`,
  `degree_add_one_le_of_colorable_totalGraph`, `degree_add_one_le_chromaticNumber_totalGraph`,
  `maxDegree_add_one_le_of_totalGraph_coloring`, `maxDegree_add_one_le_of_colorable_totalGraph`,
  `maxDegree_add_one_le_chromaticNumber_totalGraph`.
- `SimpleGraph.IsTree.colorable_lineGraph_of_forall_degree_le`,
  `IsTree.colorable_lineGraph_maxDegree`, `IsTree.exists_isProperEdgeColoring_maxDegree`,
  `IsTree.chromaticNumber_lineGraph_eq_maxDegree`,
  `IsTree.colorable_totalGraph_add_two_of_forall_degree_le`,
  `IsTree.colorable_totalGraph_maxDegree_add_two`,
  `IsTree.chromaticNumber_totalGraph_le_maxDegree_add_two`,
  `IsTree.maxDegree_add_one_le_and_chromaticNumber_totalGraph_le`,
  `IsTree.colorable_totalGraph_four_of_maxDegree_le_two`.
- Sharpness witnesses: `starGraphTotalColoring`, `chromaticNumber_totalGraph_starGraph`,
  `pathGraphTotalColoring`, `not_colorable_totalGraph_pathGraph_two`,
  `chromaticNumber_totalGraph_pathGraph`, `maxDegree_starGraph_finSix`,
  `colorable_totalGraph_starGraph_finSix_seven`, `colorable_totalGraph_starGraph_finSix_six`,
  `not_colorable_totalGraph_starGraph_finSix_five`,
  `not_colorable_totalGraph_starGraph_finSix_four`, `chromaticNumber_totalGraph_starGraph_finSix`,
  `chromaticNumber_totalGraph_pathGraph_two`, `maxDegree_pathGraph_three`,
  `colorable_totalGraph_pathGraph_three_four`, `not_colorable_totalGraph_pathGraph_three_two`,
  `chromaticNumber_totalGraph_pathGraph_three`, `maxDegree_and_totalGraph_pathGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### The total graph of a simple graph -/

section TotalGraph

variable {V W : Type*}

/-- The *total graph* `G.totalGraph` of `G` on `V ⊕ G.edgeSet`: two vertices are adjacent iff
adjacent in `G`; a vertex and edge are adjacent iff incident; two edges are adjacent iff distinct
and sharing an endpoint. -/
def totalGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
    | Sum.inr e₁, Sum.inr e₂ =>
        e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)
  symm := ⟨by
    rintro (u | e₁) (v | e₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, let ⟨v, hv₁, hv₂⟩ := h.2; ⟨v, hv₂, hv₁⟩⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl v => exact G.loopless.irrefl v h
    | inr e => exact h.1 rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.totalGraph`. -/
lemma totalGraph_adj_def (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) :
    G.totalGraph.Adj x y ↔
      match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
      | Sum.inr e₁, Sum.inr e₂ =>
          e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem totalGraph_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    G.totalGraph.Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem totalGraph_adj_inl_inr {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    G.totalGraph.Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem totalGraph_adj_inr_inl {G : SimpleGraph V} {e : G.edgeSet} {v : V} :
    G.totalGraph.Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem totalGraph_adj_inr_inr {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂) ↔
      e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) := Iff.rfl

/-- Two edge vertices in `G.totalGraph` are adjacent iff they are adjacent in `G.lineGraph`. -/
theorem totalGraph_adj_inr_inr_iff_lineGraph {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂) ↔ G.lineGraph.Adj e₁ e₂ :=
  lineGraph_adj_iff_exists.symm

/-- The total graph of the edgeless graph `⊥` is edgeless. -/
@[simp]
theorem totalGraph_bot : (⊥ : SimpleGraph V).totalGraph = ⊥ := by
  ext (u | e₁) (v | e₂)
  · simp
  · exact (by simpa using e₂.property : False).elim
  · exact (by simpa using e₁.property : False).elim
  · exact (by simpa using e₁.property : False).elim

/-- The canonical induced embedding of `G` into `G.totalGraph` via `Sum.inl`. -/
def totalGraphInlEmb (G : SimpleGraph V) : G ↪g G.totalGraph where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem totalGraphInlEmb_apply (G : SimpleGraph V) (v : V) :
    G.totalGraphInlEmb v = Sum.inl v := rfl

/-- The canonical induced embedding of `G.lineGraph` into `G.totalGraph` via `Sum.inr`. -/
def totalGraphInrEmb (G : SimpleGraph V) : G.lineGraph ↪g G.totalGraph where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := totalGraph_adj_inr_inr_iff_lineGraph

@[simp, grind =]
theorem totalGraphInrEmb_apply (G : SimpleGraph V) (e : G.edgeSet) :
    G.totalGraphInrEmb e = Sum.inr e := rfl

/-- Inclusion homomorphism `H.totalGraph →g G.totalGraph` induced by `H ≤ G`. -/
def totalGraphHomOfLE {G H : SimpleGraph V} (h : H ≤ G) : H.totalGraph →g G.totalGraph where
  toFun
    | Sum.inl v => Sum.inl v
    | Sum.inr e => Sum.inr ⟨e.val, edgeSet_mono h e.property⟩
  map_rel' := by
    rintro (u | e₁) (v | e₂) hadj
    · exact h hadj
    · exact hadj
    · exact hadj
    · refine ⟨fun heq ↦ hadj.1 (Subtype.ext ?_), hadj.2⟩
      exact congrArg (Subtype.val : G.edgeSet → Sym2 V) heq

@[simp, grind =]
theorem totalGraphHomOfLE_apply_inl {G H : SimpleGraph V} (h : H ≤ G) (v : V) :
    totalGraphHomOfLE h (Sum.inl v) = Sum.inl v := rfl

@[simp, grind =]
theorem totalGraphHomOfLE_apply_inr {G H : SimpleGraph V} (h : H ≤ G) (e : H.edgeSet) :
    totalGraphHomOfLE h (Sum.inr e) = Sum.inr ⟨e.val, edgeSet_mono h e.property⟩ := rfl

/-- Lift a graph isomorphism `G ≃g G'` to an isomorphism between total graphs. -/
def Iso.totalGraph {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    G.totalGraph ≃g G'.totalGraph where
  toEquiv := Equiv.sumCongr f.toEquiv f.lineGraph.toEquiv
  map_rel_iff' := by
    rintro (u | e₁) (v | e₂)
    · exact f.map_rel_iff
    · change f u ∈ (e₂.val.map f : Sym2 W) ↔ u ∈ (e₂ : Sym2 V)
      simp [Sym2.mem_map, f.injective.eq_iff]
    · change f v ∈ (e₁.val.map f : Sym2 W) ↔ v ∈ (e₁ : Sym2 V)
      simp [Sym2.mem_map, f.injective.eq_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, totalGraph_adj_inr_inr_iff_lineGraph]
      exact f.lineGraph.map_rel_iff

@[simp, grind =]
theorem Iso.totalGraph_apply_inl {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') (v : V) :
    f.totalGraph (Sum.inl v) = Sum.inl (f v) := rfl

@[simp, grind =]
theorem Iso.totalGraph_apply_inr {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (e : G.edgeSet) : f.totalGraph (Sum.inr e) = Sum.inr (f.lineGraph e) := rfl

@[simp, grind =]
theorem Iso.totalGraph_symm_apply_inl {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (w : W) : f.totalGraph.symm (Sum.inl w) = Sum.inl (f.symm w) := rfl

@[simp, grind =]
theorem Iso.totalGraph_symm_apply_inr {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (e : G'.edgeSet) : f.totalGraph.symm (Sum.inr e) = Sum.inr (f.lineGraph.symm e) := rfl

/-- Restricting a `k`-coloring of `G.totalGraph` to vertices yields a `k`-coloring of `G`. -/
theorem Colorable.of_totalGraph {G : SimpleGraph V} {k : ℕ} (h : G.totalGraph.Colorable k) :
    G.Colorable k := h.of_hom G.totalGraphInlEmb.toHom

/-- Restricting a `k`-coloring of `G.totalGraph` to edges yields a `k`-coloring of `G.lineGraph`. -/
theorem Colorable.lineGraph_of_totalGraph {G : SimpleGraph V} {k : ℕ}
    (h : G.totalGraph.Colorable k) : G.lineGraph.Colorable k := h.of_hom G.totalGraphInrEmb.toHom

/-- Total colorability is anti-monotone under spanning subgraphs `H ≤ G`. -/
theorem Colorable.totalGraph_mono {G H : SimpleGraph V} {k : ℕ} (h : H ≤ G)
    (hc : G.totalGraph.Colorable k) : H.totalGraph.Colorable k := hc.of_hom (totalGraphHomOfLE h)

/-- The vertex chromatic number of `G` is at most its total chromatic number. -/
theorem chromaticNumber_le_chromaticNumber_totalGraph (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.totalGraph.chromaticNumber :=
  chromaticNumber_mono_of_hom G.totalGraphInlEmb.toHom

/-- The chromatic index of `G` is at most its total chromatic number. -/
theorem chromaticNumber_lineGraph_le_chromaticNumber_totalGraph (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ G.totalGraph.chromaticNumber :=
  chromaticNumber_mono_of_hom G.totalGraphInrEmb.toHom

/-- The total chromatic number is monotone under spanning subgraphs `H ≤ G`. -/
theorem chromaticNumber_totalGraph_mono {G H : SimpleGraph V} (h : H ≤ G) :
    H.totalGraph.chromaticNumber ≤ G.totalGraph.chromaticNumber :=
  chromaticNumber_mono_of_hom (totalGraphHomOfLE h)

/-- Total `k`-colorability is preserved by graph isomorphisms. -/
theorem Iso.colorable_totalGraph_iff {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    {k : ℕ} : G.totalGraph.Colorable k ↔ G'.totalGraph.Colorable k :=
  ⟨fun h ↦ h.of_hom f.totalGraph.symm.toHom, fun h ↦ h.of_hom f.totalGraph.toHom⟩

/-- Isomorphic graphs have equal total chromatic numbers. -/
theorem Iso.chromaticNumber_totalGraph_eq {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') : G.totalGraph.chromaticNumber = G'.totalGraph.chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom f.totalGraph.toHom)
    (chromaticNumber_mono_of_hom f.totalGraph.symm.toHom)

/-- On an empty vertex set, `G.totalGraph` has total chromatic number `0`. This witnesses why
`[Nonempty V]` is strictly required in `maxDegree_add_one_le_chromaticNumber_totalGraph`. -/
theorem chromaticNumber_totalGraph_eq_zero_of_isEmpty (G : SimpleGraph V) [IsEmpty V] :
    G.totalGraph.chromaticNumber = 0 := by
  have _ : IsEmpty (V ⊕ G.edgeSet) := ⟨fun x ↦ by
    cases x with
    | inl v => exact isEmptyElim v
    | inr e =>
      rcases e with ⟨e, _⟩
      induction e using Sym2.ind with | _ a _ => exact isEmptyElim a⟩
  simp

end TotalGraph

/-! ### Schedule-coloring decomposition and Vizing's total-coloring bound -/

section ScheduleColoring

variable {V α β : Type*}

/-- Combine a line-graph coloring `cE : G.lineGraph.Coloring β` and a vertex coloring
`cV : G.Coloring α` into a total coloring with disjoint palette `β ⊕ α`. -/
def totalGraphSumColoring {G : SimpleGraph V} (cE : G.lineGraph.Coloring β)
    (cV : G.Coloring α) : G.totalGraph.Coloring (β ⊕ α) :=
  Coloring.mk (fun | Sum.inl v => Sum.inr (cV v) | Sum.inr e => Sum.inl (cE e)) (by
    rintro (u | e₁) (v | e₂) hadj
    · exact fun h ↦ cV.valid hadj (Sum.inr.inj h)
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · exact fun h ↦ cE.valid (totalGraph_adj_inr_inr_iff_lineGraph.1 hadj) (Sum.inl.inj h))

@[simp, grind =]
theorem totalGraphSumColoring_inl {G : SimpleGraph V} (cE : G.lineGraph.Coloring β)
    (cV : G.Coloring α) (v : V) :
    totalGraphSumColoring cE cV (Sum.inl v) = Sum.inr (cV v) := rfl

@[simp, grind =]
theorem totalGraphSumColoring_inr {G : SimpleGraph V} (cE : G.lineGraph.Coloring β)
    (cV : G.Coloring α) (e : G.edgeSet) :
    totalGraphSumColoring cE cV (Sum.inr e) = Sum.inl (cE e) := rfl

/-- Combine a line-graph coloring `cE : G.lineGraph.Coloring (Fin n)` and a vertex coloring
`cV : G.Coloring (Fin m)` into a total coloring with palette `Fin (n + m)`, placing edges in
`Fin.castAdd m` and vertices in `Fin.natAdd n`. -/
def totalGraphScheduleColoringOfLineGraph {G : SimpleGraph V} {n m : ℕ}
    (cE : G.lineGraph.Coloring (Fin n)) (cV : G.Coloring (Fin m)) :
    G.totalGraph.Coloring (Fin (n + m)) :=
  Coloring.mk (fun | Sum.inl v => Fin.natAdd n (cV v) | Sum.inr e => Fin.castAdd m (cE e)) (by
    rintro (u | e₁) (v | e₂) hadj hcol
    · exact cV.valid hadj (Fin.natAdd_injective m n hcol)
    · have hval := congrArg Fin.val hcol
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    · have hval := congrArg Fin.val hcol
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    · exact cE.valid (totalGraph_adj_inr_inr_iff_lineGraph.1 hadj)
        (Fin.castAdd_injective n m hcol))

/-- Definitional expansion of `SimpleGraph.totalGraphScheduleColoringOfLineGraph`. -/
lemma totalGraphScheduleColoringOfLineGraph_def {G : SimpleGraph V} {n m : ℕ}
    (cE : G.lineGraph.Coloring (Fin n)) (cV : G.Coloring (Fin m)) (x : V ⊕ G.edgeSet) :
    totalGraphScheduleColoringOfLineGraph cE cV x =
      match x with
      | Sum.inl v => Fin.natAdd n (cV v)
      | Sum.inr e => Fin.castAdd m (cE e) := rfl

@[simp, grind =]
theorem totalGraphScheduleColoringOfLineGraph_inl {G : SimpleGraph V} {n m : ℕ}
    (cE : G.lineGraph.Coloring (Fin n)) (cV : G.Coloring (Fin m)) (v : V) :
    totalGraphScheduleColoringOfLineGraph cE cV (Sum.inl v) = Fin.natAdd n (cV v) := rfl

@[simp, grind =]
theorem totalGraphScheduleColoringOfLineGraph_inr {G : SimpleGraph V} {n m : ℕ}
    (cE : G.lineGraph.Coloring (Fin n)) (cV : G.Coloring (Fin m)) (e : G.edgeSet) :
    totalGraphScheduleColoringOfLineGraph cE cV (Sum.inr e) = Fin.castAdd m (cE e) := rfl

/-- Combine a proper edge coloring `cE : G.EdgeLabeling (Fin n)` and a vertex coloring
`cV : G.Coloring (Fin m)` into a total coloring with palette `Fin (n + m)`, placing edges in
`Fin.castAdd m` and vertices in `Fin.natAdd n`. -/
def totalGraphScheduleColoring {G : SimpleGraph V} {n m : ℕ}
    (cE : G.EdgeLabeling (Fin n)) (hcE : G.IsProperEdgeColoring cE)
    (cV : G.Coloring (Fin m)) : G.totalGraph.Coloring (Fin (n + m)) :=
  totalGraphScheduleColoringOfLineGraph (G.equivLineGraphColoring (Fin n) ⟨cE, hcE⟩) cV

/-- Definitional expansion of `SimpleGraph.totalGraphScheduleColoring`. -/
lemma totalGraphScheduleColoring_def {G : SimpleGraph V} {n m : ℕ}
    (cE : G.EdgeLabeling (Fin n)) (hcE : G.IsProperEdgeColoring cE)
    (cV : G.Coloring (Fin m)) (x : V ⊕ G.edgeSet) :
    totalGraphScheduleColoring cE hcE cV x =
      match x with
      | Sum.inl v => Fin.natAdd n (cV v)
      | Sum.inr e => Fin.castAdd m (cE e) := by cases x <;> rfl

@[simp, grind =]
theorem totalGraphScheduleColoring_inl {G : SimpleGraph V} {n m : ℕ}
    (cE : G.EdgeLabeling (Fin n)) (hcE : G.IsProperEdgeColoring cE)
    (cV : G.Coloring (Fin m)) (v : V) :
    totalGraphScheduleColoring cE hcE cV (Sum.inl v) = Fin.natAdd n (cV v) := rfl

@[simp, grind =]
theorem totalGraphScheduleColoring_inr {G : SimpleGraph V} {n m : ℕ}
    (cE : G.EdgeLabeling (Fin n)) (hcE : G.IsProperEdgeColoring cE)
    (cV : G.Coloring (Fin m)) (e : G.edgeSet) :
    totalGraphScheduleColoring cE hcE cV (Sum.inr e) = Fin.castAdd m (cE e) := rfl

/-- If `G.lineGraph` is `n`-colorable and `G` is `m`-colorable, then `G.totalGraph` is
`(n + m)`-colorable. -/
theorem Colorable.totalGraph_add_of_lineGraph {G : SimpleGraph V} {n m : ℕ}
    (hE : G.lineGraph.Colorable n) (hV : G.Colorable m) : G.totalGraph.Colorable (n + m) := by
  obtain ⟨cE⟩ := hE
  obtain ⟨cV⟩ := hV
  exact ⟨totalGraphScheduleColoringOfLineGraph cE cV⟩

/-- If `G` admits a proper `n`-edge-coloring and is `m`-vertex-colorable, then `G.totalGraph` is
`(n + m)`-colorable. -/
theorem colorable_totalGraph_add_of_isProperEdgeColoring {G : SimpleGraph V} {n m : ℕ}
    {cE : G.EdgeLabeling (Fin n)} (hcE : G.IsProperEdgeColoring cE) (hV : G.Colorable m) :
    G.totalGraph.Colorable (n + m) := by
  obtain ⟨cV⟩ := hV; exact ⟨totalGraphScheduleColoring cE hcE cV⟩

/-- Schedule-coloring upper bound on the total chromatic number: `χ''(G) ≤ χ'(G) + χ(G)`. -/
theorem chromaticNumber_totalGraph_le_add (G : SimpleGraph V) :
    G.totalGraph.chromaticNumber ≤ G.lineGraph.chromaticNumber + G.chromaticNumber := by
  cases hE : G.lineGraph.chromaticNumber with
  | top => simp
  | coe n =>
    cases hV : G.chromaticNumber with
    | top => simp
    | coe m =>
      have hcE : G.lineGraph.Colorable n :=
        (chromaticNumber_le_iff_colorable (G := G.lineGraph)).1 hE.le
      have hcV : G.Colorable m := (chromaticNumber_le_iff_colorable (G := G)).1 hV.le
      simpa [Nat.cast_add] using (hcE.totalGraph_add_of_lineGraph hcV).chromaticNumber_le

/-- Bounded-degree Vizing total-coloring bound: if every vertex of a finite graph `G` has degree
at most `M` and `G` is `m`-colorable, then `G.totalGraph` is `(M + 1 + m)`-colorable. -/
theorem Colorable.totalGraph_add_one_add_of_forall_degree_le [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {M m : ℕ} (hdeg : ∀ v, G.degree v ≤ M) (hV : G.Colorable m) :
    G.totalGraph.Colorable (M + 1 + m) :=
  (G.colorable_lineGraph_add_one_of_forall_degree_le M hdeg).totalGraph_add_of_lineGraph hV

/-- Vizing total-coloring bound: if a finite graph `G` is `m`-colorable, then `G.totalGraph` is
`(G.maxDegree + 1 + m)`-colorable. -/
theorem Colorable.totalGraph_maxDegree_add_one_add [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hV : G.Colorable m) :
    G.totalGraph.Colorable (G.maxDegree + 1 + m) :=
  G.colorable_lineGraph_maxDegree_add_one.totalGraph_add_of_lineGraph hV

/-- Vizing total chromatic-number bound: `χ''(G) ≤ χ(G) + Δ(G) + 1`. -/
theorem chromaticNumber_totalGraph_le_chromaticNumber_add_maxDegree_add_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.totalGraph.chromaticNumber ≤ G.chromaticNumber + G.maxDegree + 1 := by
  calc
    G.totalGraph.chromaticNumber ≤ G.lineGraph.chromaticNumber + G.chromaticNumber :=
      G.chromaticNumber_totalGraph_le_add
    _ ≤ ((G.maxDegree : ℕ∞) + 1) + G.chromaticNumber := by
      gcongr; exact G.chromaticNumber_lineGraph_le_maxDegree_add_one
    _ = G.chromaticNumber + G.maxDegree + 1 := by ac_rfl

/-- Every finite bipartite graph has `(Δ(G) + 3)`-colorable total graph (by Vizing's theorem). -/
theorem IsBipartite.colorable_totalGraph_maxDegree_add_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBipartite) : G.totalGraph.Colorable (G.maxDegree + 3) := by
  have h : G.Colorable 2 := hB
  simpa [Nat.add_assoc] using h.totalGraph_maxDegree_add_one_add

end ScheduleColoring

/-! ### Star cliques and degree lower bounds -/

section LowerBounds

variable {V : Type*}

/-- The closed star clique around a vertex `v` in `G.totalGraph`, consisting of `Sum.inl v`
together with all incident edges `Sum.inr e`. -/
def totalGraphStarClique (G : SimpleGraph V) (v : V) : Set (V ⊕ G.edgeSet) :=
  insert (Sum.inl v) (Sum.inr '' {e : G.edgeSet | v ∈ (e : Sym2 V)})

/-- Definitional expansion of `SimpleGraph.totalGraphStarClique`. -/
lemma totalGraphStarClique_def (G : SimpleGraph V) (v : V) :
    G.totalGraphStarClique v =
      insert (Sum.inl v) (Sum.inr '' {e : G.edgeSet | v ∈ (e : Sym2 V)}) := rfl

@[simp, grind =]
theorem mem_totalGraphStarClique_inl {G : SimpleGraph V} {u v : V} :
    Sum.inl u ∈ G.totalGraphStarClique v ↔ u = v := by simp [totalGraphStarClique]

@[simp, grind =]
theorem mem_totalGraphStarClique_inr {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    Sum.inr e ∈ G.totalGraphStarClique v ↔ v ∈ (e : Sym2 V) := by simp [totalGraphStarClique]

/-- The vertex `v` together with all edges incident to `v` forms a clique in `G.totalGraph`. -/
theorem isClique_totalGraphStarClique (G : SimpleGraph V) (v : V) :
    G.totalGraph.IsClique (G.totalGraphStarClique v) := by
  rintro (u₁ | e₁) h₁ (u₂ | e₂) h₂ hne
  · simp only [mem_totalGraphStarClique_inl] at h₁ h₂
    exact (hne (by rw [h₁, h₂])).elim
  · simp only [mem_totalGraphStarClique_inl] at h₁
    simp only [mem_totalGraphStarClique_inr] at h₂
    simpa [h₁] using h₂
  · simp only [mem_totalGraphStarClique_inr] at h₁
    simp only [mem_totalGraphStarClique_inl] at h₂
    simpa [h₂] using h₁
  · simp only [mem_totalGraphStarClique_inr] at h₁ h₂
    exact ⟨fun heq ↦ hne (congrArg Sum.inr heq), v, h₁, h₂⟩

private def starCliqueEquiv (G : SimpleGraph V) (v : V) :
    Option (G.incidenceSet v) ≃ G.totalGraphStarClique v where
  toFun
    | none => ⟨Sum.inl v, by simp⟩
    | some e => ⟨Sum.inr ⟨e.val, G.incidenceSet_subset v e.property⟩, by simp [e.property.2]⟩
  invFun
    | ⟨Sum.inl _, _⟩ => none
    | ⟨Sum.inr e, he⟩ => some ⟨e.val, e.property, mem_totalGraphStarClique_inr.1 he⟩
  left_inv := by rintro (_ | ⟨e, he⟩) <;> rfl
  right_inv := by
    rintro ⟨u | e, h⟩
    · simp only [mem_totalGraphStarClique_inl] at h; subst h; rfl
    · rfl

/-- The star clique around any locally finite vertex `v` has cardinality `G.degree v + 1`. -/
theorem ncard_totalGraphStarClique (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.totalGraphStarClique v).ncard = G.degree v + 1 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (starCliqueEquiv G v).symm,
    Nat.card_eq_fintype_card, Fintype.card_option, card_incidenceSet_eq_degree]

/-- Any `k`-coloring of `G.totalGraph` satisfies `G.degree v + 1 ≤ k` for every locally finite
vertex `v`. -/
theorem degree_add_one_le_of_totalGraph_coloring (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] {k : ℕ} (c : G.totalGraph.Coloring (Fin k)) :
    G.degree v + 1 ≤ k := by
  let f : Option (G.incidenceSet v) → V ⊕ G.edgeSet := fun x ↦ (starCliqueEquiv G v x).val
  have hf : Pairwise fun x y : Option (G.incidenceSet v) ↦ G.totalGraph.Adj (f x) (f y) := by
    intro x y hne
    exact G.isClique_totalGraphStarClique v (starCliqueEquiv G v x).property
        (starCliqueEquiv G v y).property
      (fun heq ↦ hne ((starCliqueEquiv G v).injective (Subtype.ext heq)))
  have hle := Colorable.card_le_of_pairwise_adj ⟨c⟩ f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_option, card_incidenceSet_eq_degree] at hle

/-- If `G.totalGraph` is `k`-colorable, then `G.degree v + 1 ≤ k` for every locally finite `v`. -/
theorem degree_add_one_le_of_colorable_totalGraph (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] {k : ℕ} (hc : G.totalGraph.Colorable k) :
    G.degree v + 1 ≤ k := by
  obtain ⟨c⟩ := hc; exact G.degree_add_one_le_of_totalGraph_coloring v c

/-- For every locally finite vertex `v`, the total chromatic number is at least `G.degree v + 1`. -/
theorem degree_add_one_le_chromaticNumber_totalGraph (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.degree v : ℕ∞) + 1 ≤ G.totalGraph.chromaticNumber := by
  rw [show (G.degree v : ℕ∞) + 1 = ((G.degree v + 1 : ℕ) : ℕ∞) by norm_cast,
    le_chromaticNumber_iff_colorable]
  exact fun _ hk ↦ G.degree_add_one_le_of_colorable_totalGraph v hk

/-- On a nonempty finite graph, any `k`-coloring of `G.totalGraph` satisfies
`G.maxDegree + 1 ≤ k`. -/
theorem maxDegree_add_one_le_of_totalGraph_coloring (G : SimpleGraph V) [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] {k : ℕ} (c : G.totalGraph.Coloring (Fin k)) : G.maxDegree + 1 ≤ k := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact hv ▸ G.degree_add_one_le_of_totalGraph_coloring v c

/-- On a nonempty finite graph, if `G.totalGraph` is `k`-colorable, then `G.maxDegree + 1 ≤ k`. -/
theorem maxDegree_add_one_le_of_colorable_totalGraph (G : SimpleGraph V) [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] {k : ℕ} (hc : G.totalGraph.Colorable k) : G.maxDegree + 1 ≤ k := by
  obtain ⟨c⟩ := hc; exact G.maxDegree_add_one_le_of_totalGraph_coloring c

/-- On a nonempty finite graph, the total chromatic number is at least `G.maxDegree + 1`. -/
theorem maxDegree_add_one_le_chromaticNumber_totalGraph (G : SimpleGraph V) [Fintype V]
    [Nonempty V] [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) + 1 ≤ G.totalGraph.chromaticNumber := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact hv ▸ G.degree_add_one_le_chromaticNumber_totalGraph v

end LowerBounds

/-! ### Leaf-peeling edge coloring and total coloring of finite trees -/

section TreeColoring

universe u

private lemma degree_induce_le {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] (x : s) :
    (G.induce s).degree x ≤ G.degree x.val := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_le_of_injective (fun y :
      (G.induce s).neighborSet x ↦ ⟨y.val.val, y.property⟩) ?_
  exact fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : G.neighborSet x.val → V) h))

private lemma degree_induce_compl_lt_of_adj {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) [Fintype ({u}ᶜ : Set V)]
    [DecidableRel (G.induce ({u}ᶜ : Set V)).Adj] :
    (G.induce ({u}ᶜ : Set V)).degree ⟨w, Set.mem_compl_singleton_iff.2 hadj.ne.symm⟩ <
      G.degree w := by
  classical
  set w' : ({u}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.2 hadj.ne.symm⟩
  let img : Finset V := ((G.induce ({u}ᶜ : Set V)).neighborFinset w').map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : img ⊆ G.neighborFinset w := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz
    exact (mem_neighborFinset G w y.val).2 ((mem_neighborFinset _ w' y).1 hy)
  have hu_mem : u ∈ G.neighborFinset w := (mem_neighborFinset G w u).2 hadj.symm
  have hu_not : u ∉ img := fun h ↦ by
    obtain ⟨y, _, hyu⟩ := Finset.mem_map.1 h
    exact y.property (Set.mem_singleton_iff.2 hyu)
  have hss : img ⊂ G.neighborFinset w :=
    Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hu_not (heq ▸ hu_mem)⟩
  simpa [img, SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_lt_card hss

private theorem tree_colorable_lineGraph_aux (M : ℕ) :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTree → (∀ v, G.degree v ≤ M) →
        G.lineGraph.Colorable M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hT hdeg
    classical
    by_cases hnt : Nontrivial V
    · obtain ⟨u, hu⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hadj_uw, huniq⟩ := degree_eq_one_iff_existsUnique_adj.1 hu
      set s : Set V := {u}ᶜ
      have _ : Fintype s := Subtype.fintype (· ∈ s)
      set G' : SimpleGraph s := G.induce s
      have hT' : G'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce s⟩
      have hcard' : Fintype.card s < n := by
        rw [← hcard]
        have heq : Fintype.card s = (Finset.univ.erase u).card :=
          Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp [s])
        simpa [heq] using Finset.card_erase_lt_of_mem (Finset.mem_univ u)
      obtain ⟨C'⟩ := ih (Fintype.card s) hcard' G' rfl hT'
        (fun x ↦ (degree_induce_le G s x).trans (hdeg x.val))
      set w' : s := ⟨w, Set.mem_compl_singleton_iff.2 hadj_uw.ne.symm⟩
      have hdeg_w' : G'.degree w' < M :=
        lt_of_lt_of_le (degree_induce_compl_lt_of_adj G hadj_uw) (hdeg w)
      let used : Finset (Fin M) :=
        (G'.neighborFinset w').attach.image fun y ↦
          C' ⟨s(w', y.val), G'.mem_edgeSet.2 ((mem_neighborFinset G' w' y.val).1 y.property)⟩
      have hused_card : used.card < (Finset.univ : Finset (Fin M)).card := by
        calc
          used.card ≤ (G'.neighborFinset w').attach.card := Finset.card_image_le
          _ = G'.degree w' := by rw [Finset.card_attach, card_neighborFinset_eq_degree]
          _ < M := hdeg_w'
          _ = (Finset.univ : Finset (Fin M)).card := by simp
      obtain ⟨col, -, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_card
      have hcol_free : ∀ (x : s) (hx : G'.Adj w' x),
          C' ⟨s(w', x), G'.mem_edgeSet.2 hx⟩ ≠ col := by
        intro x hx heq
        apply hcol_not
        rw [← heq]
        exact Finset.mem_image.2
          ⟨⟨x, (mem_neighborFinset G' w' x).2 hx⟩, Finset.mem_attach _ _, rfl⟩
      let f : ∀ a b : V, G.Adj a b → Fin M := fun a b hab ↦
        if ha : a = u then col else if hb : b = u then col else
          C' ⟨s(⟨a, ha⟩, ⟨b, hb⟩), G'.mem_edgeSet.2 hab⟩
      let lab : G.EdgeLabeling (Fin M) := EdgeLabeling.mk f (fun a b _ ↦ by
        by_cases ha : a = u <;> by_cases hb : b = u <;> simp [f, ha, hb, Sym2.eq_swap])
      rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
      refine ⟨lab, isProperEdgeColoring_iff_forall_adj.2 fun v x₁ x₂ h₁ h₂ hcol ↦ ?_⟩
      change f v x₁ h₁ = f v x₂ h₂ at hcol
      by_cases hv : v = u
      · subst hv; exact (huniq x₁ h₁).trans (huniq x₂ h₂).symm
      · by_cases hx₁ : x₁ = u
        · by_cases hx₂ : x₂ = u
          · exact hx₁.trans hx₂.symm
          · simp only [f, hv, hx₁, hx₂, ↓reduceDIte] at hcol
            have hvw : v = w := huniq v (hx₁ ▸ h₁).symm
            subst hvw; exact (hcol_free ⟨x₂, hx₂⟩ h₂ hcol.symm).elim
        · by_cases hx₂ : x₂ = u
          · simp only [f, hv, hx₁, hx₂, ↓reduceDIte] at hcol
            have hvw : v = w := huniq v (hx₂ ▸ h₂).symm
            subst hvw; exact (hcol_free ⟨x₁, hx₁⟩ h₁ hcol).elim
          · simp only [f, hv, hx₁, hx₂, ↓reduceDIte] at hcol
            have hC' := isProperEdgeColoring_iff_forall_adj.1
              ((G'.equivLineGraphColoring (Fin M)).symm C').property
            exact congrArg (Subtype.val : s → V)
              (hC' ⟨v, hv⟩ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h₁ h₂ hcol)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with | _ a b =>
        exact G.ne_of_adj he (Subsingleton.elim a b)⟩
      exact ⟨Coloring.mk (fun e ↦ isEmptyElim e) (fun {e} _ _ ↦ isEmptyElim e)⟩

variable {V : Type*}

/-- Every finite tree whose vertices all have degree at most `M` has an `M`-colorable line graph
(equivalently, admits a proper `M`-edge-coloring). -/
theorem IsTree.colorable_lineGraph_of_forall_degree_le [Finite V] {G : SimpleGraph V}
    [instLF : G.LocallyFinite] (hT : G.IsTree) {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) :
    G.lineGraph.Colorable M := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hdeg' : ∀ v,
      @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v)) ≤ M := fun v ↦ by
    have hcard : @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v)) =
        @SimpleGraph.degree V G v (instLF v) := by
      rw [← @card_neighborSet_eq_degree V G v (Subtype.fintype (· ∈ G.neighborSet v)),
        ← @card_neighborSet_eq_degree V G v (instLF v)]
      exact @Fintype.card_congr _ _ (Subtype.fintype (· ∈ G.neighborSet v)) (instLF v)
        (Equiv.refl _)
    rw [hcard]; exact hdeg v
  exact tree_colorable_lineGraph_aux M (Fintype.card V) G rfl hT hdeg'

/-- Every finite tree `G` has a `G.maxDegree`-colorable line graph (`χ'(T) ≤ Δ(T)`). -/
theorem IsTree.colorable_lineGraph_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) : G.lineGraph.Colorable G.maxDegree :=
  hT.colorable_lineGraph_of_forall_degree_le G.degree_le_maxDegree

/-- Every finite tree `G` admits a proper edge coloring with `G.maxDegree` colors. -/
theorem IsTree.exists_isProperEdgeColoring_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) :
    ∃ c : G.EdgeLabeling (Fin G.maxDegree), G.IsProperEdgeColoring c :=
  colorable_lineGraph_iff_exists_isProperEdgeColoring.1 hT.colorable_lineGraph_maxDegree

/-- Every finite tree `G` is class 1: `χ'(T) = Δ(T)`. -/
theorem IsTree.chromaticNumber_lineGraph_eq_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) : G.lineGraph.chromaticNumber = G.maxDegree :=
  le_antisymm (by simpa using hT.colorable_lineGraph_maxDegree.chromaticNumber_le)
    G.maxDegree_le_chromaticNumber_lineGraph

/-- Bounded-degree total coloring of finite trees: if every vertex of a finite tree `G` has
degree at most `M`, then `G.totalGraph` is `(M + 2)`-colorable. -/
theorem IsTree.colorable_totalGraph_add_two_of_forall_degree_le [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hT : G.IsTree) {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) :
    G.totalGraph.Colorable (M + 2) :=
  (hT.colorable_lineGraph_of_forall_degree_le hdeg).totalGraph_add_of_lineGraph hT.colorable_two

/-- Every finite tree `G` satisfies Behzad's total-coloring bound: `G.totalGraph` is
`(G.maxDegree + 2)`-colorable. -/
theorem IsTree.colorable_totalGraph_maxDegree_add_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) : G.totalGraph.Colorable (G.maxDegree + 2) :=
  hT.colorable_lineGraph_maxDegree.totalGraph_add_of_lineGraph hT.colorable_two

/-- Total chromatic-number upper bound for finite trees: `χ''(T) ≤ Δ(T) + 2`. -/
theorem IsTree.chromaticNumber_totalGraph_le_maxDegree_add_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) : G.totalGraph.chromaticNumber ≤ G.maxDegree + 2 := by
  simpa [Nat.cast_add] using hT.colorable_totalGraph_maxDegree_add_two.chromaticNumber_le

/-- Two-sided total chromatic-number bound for finite trees:
`Δ(T) + 1 ≤ χ''(T) ≤ Δ(T) + 2`. -/
theorem IsTree.maxDegree_add_one_le_and_chromaticNumber_totalGraph_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (G.maxDegree : ℕ∞) + 1 ≤ G.totalGraph.chromaticNumber ∧
      G.totalGraph.chromaticNumber ≤ G.maxDegree + 2 := by
  have _ : Nonempty V := hT.connected.nonempty
  exact ⟨G.maxDegree_add_one_le_chromaticNumber_totalGraph,
    hT.chromaticNumber_totalGraph_le_maxDegree_add_two⟩

/-- Every finite tree of maximum degree at most `2` has a `4`-colorable total graph. -/
theorem IsTree.colorable_totalGraph_four_of_maxDegree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg : G.maxDegree ≤ 2) : G.totalGraph.Colorable 4 :=
  hT.colorable_totalGraph_maxDegree_add_two.mono (by omega)

end TreeColoring

/-! ### Non-vacuity and sharpness witnesses on stars and paths -/

section Witnesses

private lemma sym2_max_ne_zero {n : ℕ} (e : (starGraph (0 : Fin (n + 1))).edgeSet) :
    Sym2.lift ⟨max, max_comm⟩ e.val ≠ 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet, starGraph_adj] at he
  rcases he with ⟨hne, rfl | rfl⟩
  · simpa [max_eq_right (Fin.zero_le _)] using hne.symm
  · simpa [max_eq_left (Fin.zero_le _)] using hne

private lemma sym2_max_eq_of_mem {n : ℕ} (e : (starGraph (0 : Fin (n + 1))).edgeSet)
    {v : Fin (n + 1)} (hv : v ≠ 0) (hmem : v ∈ (e : Sym2 (Fin (n + 1)))) :
    Sym2.lift ⟨max, max_comm⟩ e.val = v := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet, starGraph_adj] at he
  simp only [Sym2.mem_iff] at hmem
  rcases he with ⟨_, rfl | rfl⟩ <;> rcases hmem with rfl | rfl
  · exact (hv rfl).elim
  · simp
  · simp
  · exact (hv rfl).elim

private lemma sym2_max_inj {n : ℕ} {e₁ e₂ : (starGraph (0 : Fin (n + 1))).edgeSet}
    (heq : Sym2.lift ⟨max, max_comm⟩ e₁.val = Sym2.lift ⟨max, max_comm⟩ e₂.val) :
    e₁ = e₂ := by
  rcases e₁ with ⟨e₁, h₁⟩
  rcases e₂ with ⟨e₂, h₂⟩
  apply Subtype.ext
  dsimp only at heq ⊢
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  simp only [mem_edgeSet, starGraph_adj] at h₁ h₂
  rcases h₁ with ⟨_, rfl | rfl⟩ <;> rcases h₂ with ⟨_, rfl | rfl⟩
  · simp only [Sym2.lift_mk, max_eq_right (Fin.zero_le _)] at heq; rw [heq]
  · simp only [Sym2.lift_mk, max_eq_right (Fin.zero_le _), max_eq_left (Fin.zero_le _)] at heq
    rw [heq, Sym2.eq_swap]
  · simp only [Sym2.lift_mk, max_eq_right (Fin.zero_le _), max_eq_left (Fin.zero_le _)] at heq
    rw [heq, Sym2.eq_swap]
  · simp only [Sym2.lift_mk, max_eq_left (Fin.zero_le _)] at heq; rw [heq]

private lemma star_leaf_color_ne_self {n : ℕ} (hn : 2 ≤ n) (u : Fin (n + 1)) (hu : u ≠ 0) :
    u.val % n + 1 ≠ u.val := by
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h ↦ hu (Fin.ext h))
  have hu_le : u.val ≤ n := Nat.lt_succ_iff.1 u.isLt
  rcases lt_or_eq_of_le hu_le with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [heq, Nat.mod_self]; omega

/-- Explicit `(n + 1)`-total-coloring of `K_{1, n} = starGraph (0 : Fin (n + 1))` for `n ≥ 2`:
center `0` gets color `0`, each edge `s(0, i)` gets color `i`, and each leaf `i ≠ 0` gets
color `i % n + 1`. -/
def starGraphTotalColoring (n : ℕ) (hn : 2 ≤ n) :
    (starGraph (0 : Fin (n + 1))).totalGraph.Coloring (Fin (n + 1)) :=
  Coloring.mk
    (fun
      | Sum.inl v =>
        if v = 0 then 0
        else ⟨v.val % n + 1, Nat.succ_lt_succ (Nat.mod_lt _ (by omega))⟩
      | Sum.inr e => Sym2.lift ⟨max, max_comm⟩ e.val)
    (by
      rintro (u | e₁) (v | e₂) hadj hcol
      · simp only [totalGraph_adj_inl_inl, starGraph_adj] at hadj
        rcases hadj with ⟨hne, rfl | rfl⟩
        · simp only [↓reduceIte, hne.symm] at hcol
          exact absurd (congrArg Fin.val hcol) (by simp)
        · simp only [↓reduceIte, hne] at hcol
          exact absurd (congrArg Fin.val hcol) (by simp)
      · by_cases hu : u = 0
        · simp only [hu, ↓reduceIte] at hcol; exact sym2_max_ne_zero e₂ hcol.symm
        · simp only [hu, ↓reduceIte] at hcol
          rw [sym2_max_eq_of_mem e₂ hu hadj] at hcol
          exact star_leaf_color_ne_self hn u hu (congrArg Fin.val hcol)
      · by_cases hv : v = 0
        · simp only [hv, ↓reduceIte] at hcol; exact sym2_max_ne_zero e₁ hcol
        · simp only [hv, ↓reduceIte] at hcol
          rw [sym2_max_eq_of_mem e₁ hv hadj] at hcol
          exact star_leaf_color_ne_self hn v hv (congrArg Fin.val hcol).symm
      · exact hadj.1 (sym2_max_inj hcol))

@[simp, grind =]
theorem starGraphTotalColoring_inl (n : ℕ) (hn : 2 ≤ n) (v : Fin (n + 1)) :
    starGraphTotalColoring n hn (Sum.inl v) =
      if v = 0 then 0 else ⟨v.val % n + 1, Nat.succ_lt_succ (Nat.mod_lt _ (by omega))⟩ := rfl

@[simp, grind =]
theorem starGraphTotalColoring_inr (n : ℕ) (hn : 2 ≤ n)
    (e : (starGraph (0 : Fin (n + 1))).edgeSet) :
    starGraphTotalColoring n hn (Sum.inr e) = Sym2.lift ⟨max, max_comm⟩ e.val := rfl

/-- For every `n ≥ 2`, `K_{1, n}` has exact total chromatic number `n + 1 = Δ(K_{1, n}) + 1`. -/
theorem chromaticNumber_totalGraph_starGraph (n : ℕ) (hn : 2 ≤ n) :
    (starGraph (0 : Fin (n + 1))).totalGraph.chromaticNumber = n + 1 := by
  apply le_antisymm
  · exact Colorable.chromaticNumber_le ⟨starGraphTotalColoring n hn⟩
  · have hdeg : (starGraph (0 : Fin (n + 1))).degree 0 = n := by simp [degree_starGraph_center]
    simpa [hdeg] using
      (starGraph (0 : Fin (n + 1))).degree_add_one_le_chromaticNumber_totalGraph 0

/-- The star graph `K_{1, 5}` (`starGraph (0 : Fin 6)`) has maximum degree `5`. -/
theorem maxDegree_starGraph_finSix : (starGraph (0 : Fin 6)).maxDegree = 5 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 5 fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp [degree_starGraph_center]
    · simp [degree_starGraph_of_ne_center hv]
  · calc
      5 = (starGraph (0 : Fin 6)).degree 0 := by simp [degree_starGraph_center]
      _ ≤ (starGraph (0 : Fin 6)).maxDegree := (starGraph (0 : Fin 6)).degree_le_maxDegree 0

/-- By `IsTree.colorable_totalGraph_maxDegree_add_two`, `K_{1, 5}` is `7`-total-colorable. -/
theorem colorable_totalGraph_starGraph_finSix_seven :
    (starGraph (0 : Fin 6)).totalGraph.Colorable 7 := by
  have h := (isTree_starGraph (0 : Fin 6)).colorable_totalGraph_maxDegree_add_two
  rwa [maxDegree_starGraph_finSix] at h

/-- The star graph `K_{1, 5}` is `6`-total-colorable (achieving `Δ + 1`). -/
theorem colorable_totalGraph_starGraph_finSix_six :
    (starGraph (0 : Fin 6)).totalGraph.Colorable 6 := ⟨starGraphTotalColoring 5 (by decide)⟩

/-- The total graph of `K_{1, 5}` is not `5`-colorable (star-clique lower bound). -/
theorem not_colorable_totalGraph_starGraph_finSix_five :
    ¬ (starGraph (0 : Fin 6)).totalGraph.Colorable 5 := by
  intro hc
  have hle := (starGraph (0 : Fin 6)).maxDegree_add_one_le_of_colorable_totalGraph hc
  rw [maxDegree_starGraph_finSix] at hle; omega

/-- The total graph of `K_{1, 5}` is not `4`-colorable. -/
theorem not_colorable_totalGraph_starGraph_finSix_four :
    ¬ (starGraph (0 : Fin 6)).totalGraph.Colorable 4 :=
  fun hc ↦ not_colorable_totalGraph_starGraph_finSix_five (hc.mono (by omega))

/-- Exact total chromatic number of `K_{1, 5}`: `χ''(K_{1, 5}) = 6 = Δ(K_{1, 5}) + 1`. -/
theorem chromaticNumber_totalGraph_starGraph_finSix :
    (starGraph (0 : Fin 6)).totalGraph.chromaticNumber = 6 :=
  chromaticNumber_totalGraph_starGraph 5 (by decide)

private lemma path_sym2_min_cases {n : ℕ} (e : (pathGraph n).edgeSet) {v : Fin n}
    (hv : v ∈ (e : Sym2 (Fin n))) :
    let m := Sym2.lift ⟨fun a b : Fin n ↦ min a.val b.val, fun _ _ ↦ min_comm _ _⟩ e.val
    v.val = m ∨ v.val = m + 1 := by
  rcases e with ⟨e, he⟩; dsimp only at hv ⊢
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet, pathGraph_adj] at he
  simp only [Sym2.mem_iff] at hv
  simp only [Sym2.lift_mk]
  rcases he with hab | hba <;> rcases hv with rfl | rfl <;> omega

private lemma path_sym2_min_inj {n : ℕ} {e₁ e₂ : (pathGraph n).edgeSet}
    (hmin :
      Sym2.lift ⟨fun a b : Fin n ↦ min a.val b.val, fun _ _ ↦ min_comm _ _⟩ e₁.val =
      Sym2.lift ⟨fun a b : Fin n ↦ min a.val b.val, fun _ _ ↦ min_comm _ _⟩ e₂.val) :
    e₁ = e₂ := by
  rcases e₁ with ⟨e₁, h₁⟩
  rcases e₂ with ⟨e₂, h₂⟩
  apply Subtype.ext
  dsimp only at hmin ⊢
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  simp only [mem_edgeSet, pathGraph_adj] at h₁ h₂
  simp only [Sym2.lift_mk] at hmin
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · rw [show a₁ = a₂ from Fin.ext (by omega), show b₁ = b₂ from Fin.ext (by omega)]
  · rw [show a₁ = b₂ from Fin.ext (by omega), show b₁ = a₂ from Fin.ext (by omega)]
    exact Sym2.eq_swap
  · rw [show a₁ = b₂ from Fin.ext (by omega), show b₁ = a₂ from Fin.ext (by omega)]
    exact Sym2.eq_swap
  · rw [show a₁ = a₂ from Fin.ext (by omega), show b₁ = b₂ from Fin.ext (by omega)]

/-- Explicit `3`-total-coloring of `pathGraph n` for every `n : ℕ`: vertex `i` receives color
`i % 3`, and edge `s(i, i + 1)` receives color `(i + 2) % 3`. -/
def pathGraphTotalColoring (n : ℕ) : (pathGraph n).totalGraph.Coloring (Fin 3) :=
  Coloring.mk
    (fun
      | Sum.inl v => ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
      | Sum.inr e =>
        let m := Sym2.lift ⟨fun a b : Fin n ↦ min a.val b.val, fun _ _ ↦ min_comm _ _⟩ e.val
        ⟨(m + 2) % 3, Nat.mod_lt _ (by decide)⟩)
    (by
      rintro (u | e₁) (v | e₂) hadj hcol
      · simp only [totalGraph_adj_inl_inl, pathGraph_adj] at hadj
        have hval : u.val % 3 = v.val % 3 := congrArg Fin.val hcol; omega
      · have hval := congrArg Fin.val hcol; have hc := path_sym2_min_cases e₂ hadj
        dsimp only at hval hc; omega
      · have hval := congrArg Fin.val hcol; have hc := path_sym2_min_cases e₁ hadj
        dsimp only at hval hc; omega
      · obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
        have hval := congrArg Fin.val hcol
        have hc₁ := path_sym2_min_cases e₁ hv₁
        have hc₂ := path_sym2_min_cases e₂ hv₂
        dsimp only at hval hc₁ hc₂
        exact hne (path_sym2_min_inj (by omega)))

@[simp, grind =]
theorem pathGraphTotalColoring_inl (n : ℕ) (v : Fin n) :
    pathGraphTotalColoring n (Sum.inl v) = ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ := rfl

/-- For every `n ≥ 2`, `(pathGraph n).totalGraph` contains the triangle `{0, 1, s(0, 1)}`,
hence is not `2`-colorable. -/
theorem not_colorable_totalGraph_pathGraph_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ (pathGraph n).totalGraph.Colorable 2 := by
  intro hc
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hadj01 : (pathGraph n).Adj v₀ v₁ := pathGraph_adj.2 (Or.inl rfl)
  let tri : Fin 3 → Fin n ⊕ (pathGraph n).edgeSet
    | 0 => Sum.inl v₀
    | 1 => Sum.inl v₁
    | 2 => Sum.inr ⟨s(v₀, v₁), hadj01⟩
  have hpair : Pairwise fun i j : Fin 3 ↦ (pathGraph n).totalGraph.Adj (tri i) (tri j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hadj01
    · exact Sym2.mem_mk_left v₀ v₁
    · exact hadj01.symm
    · exact (hij rfl).elim
    · exact Sym2.mem_mk_right v₀ v₁
    · exact Sym2.mem_mk_left v₀ v₁
    · exact Sym2.mem_mk_right v₀ v₁
    · exact (hij rfl).elim
  have hle := hc.card_le_of_pairwise_adj tri hpair
  simp at hle

/-- For every `n ≥ 2`, the path graph `P_n` has exact total chromatic number `3`. -/
theorem chromaticNumber_totalGraph_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).totalGraph.chromaticNumber = 3 := by
  have hle : (pathGraph n).totalGraph.chromaticNumber ≤ 3 :=
    Colorable.chromaticNumber_le ⟨pathGraphTotalColoring n⟩
  have hgt : ¬ (pathGraph n).totalGraph.chromaticNumber ≤ 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, chromaticNumber_le_iff_colorable]
    exact not_colorable_totalGraph_pathGraph_two hn
  refine le_antisymm hle ?_
  rcases lt_or_ge (pathGraph n).totalGraph.chromaticNumber 3 with hlt | hge
  · exact False.elim (hgt (Order.le_of_lt_add_one hlt))
  · exact hge

/-- Exact total chromatic number of `P_2 = K_2`: `χ''(P_2) = 3 = Δ(P_2) + 2`, witnessing sharpness
of the tree total-coloring upper bound `IsTree.colorable_totalGraph_maxDegree_add_two`. -/
theorem chromaticNumber_totalGraph_pathGraph_two :
    (pathGraph 2).totalGraph.chromaticNumber = 3 :=
  chromaticNumber_totalGraph_pathGraph (by decide)

/-- The path graph `P_3` (`pathGraph 3`) has maximum degree `2`. -/
theorem maxDegree_pathGraph_three : (pathGraph 3).maxDegree = 2 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide
  · calc 2 = (pathGraph 3).degree 1 := by decide
      _ ≤ (pathGraph 3).maxDegree := (pathGraph 3).degree_le_maxDegree 1

/-- By `IsTree.colorable_totalGraph_four_of_maxDegree_le_two`, `P_3` is `4`-total-colorable. -/
theorem colorable_totalGraph_pathGraph_three_four : (pathGraph 3).totalGraph.Colorable 4 :=
  (isTree_pathGraph_add_one 2).colorable_totalGraph_four_of_maxDegree_le_two
    maxDegree_pathGraph_three.le

/-- The total graph of `P_3` is not `2`-colorable. -/
theorem not_colorable_totalGraph_pathGraph_three_two : ¬ (pathGraph 3).totalGraph.Colorable 2 :=
  not_colorable_totalGraph_pathGraph_two (by decide)

/-- Exact total chromatic number of `P_3`: `χ''(P_3) = 3`. -/
theorem chromaticNumber_totalGraph_pathGraph_three :
    (pathGraph 3).totalGraph.chromaticNumber = 3 :=
  chromaticNumber_totalGraph_pathGraph (by decide)

/-- The path graph `P_4` is a tree of maximum degree `2` whose total graph is `4`-colorable and
not `2`-colorable. -/
theorem maxDegree_and_totalGraph_pathGraph_four :
    (pathGraph 4).IsTree ∧ (pathGraph 4).maxDegree = 2 ∧
      (pathGraph 4).totalGraph.Colorable 4 ∧ ¬ (pathGraph 4).totalGraph.Colorable 2 := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hdeg : (pathGraph 4).maxDegree = 2 := by
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide
    · calc 2 = (pathGraph 4).degree 1 := by decide
        _ ≤ (pathGraph 4).maxDegree := (pathGraph 4).degree_le_maxDegree 1
  exact ⟨hT, hdeg, hT.colorable_totalGraph_four_of_maxDegree_le_two hdeg.le,
    not_colorable_totalGraph_pathGraph_two (by decide)⟩

end Witnesses

end SimpleGraph
