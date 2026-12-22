module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Average Degree, Maximum Average Degree, Markov Degree Bounds, and Planar Degeneracy

This module develops the average degree `SimpleGraph.averageDegree`, induced-subgraph average
degree `SimpleGraph.inducedAverageDegree`, and maximum average degree
`SimpleGraph.maxAverageDegree` ($\mathrm{mad}(G)$) on finite simple graphs, together with:

1. **Basic invariants and subgraph equivalence**: handshaking identities, monotonicity under
   spanning subgraphs and induced embeddings, isomorphism invariance, `⊥`/`⊤` values, attainment
   of `maxAverageDegree` on a nonempty induced subgraph, and equivalence between induced-subgraph
   and arbitrary-subgraph formulations of `maxAverageDegree`.
2. **Markov low-degree fraction bounds**: upper bounds on the number of vertices of degree at
   least `d` and quantitative lower bounds on the number of vertices of degree strictly less than
   `d` when `averageDegree` or `maxAverageDegree` is at most `d - ε`.
3. **Nešetřil–Ossona de Mendez degeneracy bridges**: equivalence up to a factor of `2` between
   maximum average degree and degeneracy (`G.maxAverageDegree < d + 1 → G.IsSubgraphDegenerate d`,
   `G.IsSubgraphDegenerate d → G.maxAverageDegree ≤ 2 * d`, and strictness `< 2 * d` for `0 < d`).
4. **Under standard Lean axioms, planar and triangle-free planar bounds**: Euler's edge bounds
   imply
   `G.maxAverageDegree < 6` and `5`-degeneracy for all planar graphs, and
   `G.maxAverageDegree < 4` and `3`-degeneracy for all triangle-free planar graphs, transferred
   uniformly across `IsTopologicallyPlanar`, `IsStraightLinePlanar`, `IsWagnerPlanar`, and
   `IsKuratowskiPlanar`.
5. **Concrete `[Nontrivial]` witnesses**: exact values on `completeGraph (Fin 4)` (`3 < 6`),
   `cycleGraph 4` (`2 < 4`, triangle-free planar), and `completeGraph (Fin 7)` (`6`, sharpness).

## Main declarations

- `SimpleGraph.averageDegree`, `SimpleGraph.averageDegree_def`,
  `SimpleGraph.averageDegree_eq_sum_degrees_div`, `SimpleGraph.Iso.averageDegree_eq`,
  `SimpleGraph.IsRegularOfDegree.averageDegree_eq`, `SimpleGraph.averageDegree_top`
- `SimpleGraph.inducedAverageDegree`, `SimpleGraph.inducedAverageDegree_def`,
  `SimpleGraph.inducedAverageDegree_eq_averageDegree_induce`,
  `SimpleGraph.inducedAverageDegree_eq_two_mul_card_edgeFinset_div`,
  `SimpleGraph.inducedAverageDegree_univ`
- `SimpleGraph.maxAverageDegree`, `SimpleGraph.maxAverageDegree_def`,
  `SimpleGraph.maxAverageDegree_eq_sup'`,
  `SimpleGraph.exists_inducedAverageDegree_eq_maxAverageDegree`,
  `SimpleGraph.maxAverageDegree_le_iff`, `SimpleGraph.maxAverageDegree_lt_iff`,
  `SimpleGraph.maxAverageDegree_le_iff_forall_subgraph`, `SimpleGraph.Iso.maxAverageDegree_eq`,
  `SimpleGraph.maxAverageDegree_top`
- `SimpleGraph.mul_card_filter_le_degree_le_sum_degrees`,
  `SimpleGraph.card_filter_le_degree_le_of_averageDegree_le`,
  `SimpleGraph.card_filter_le_degree_le_of_maxAverageDegree_le`,
  `SimpleGraph.le_card_filter_degree_lt_of_averageDegree_le`,
  `SimpleGraph.le_card_filter_degree_lt_of_maxAverageDegree_le`,
  `SimpleGraph.exists_degree_lt_of_maxAverageDegree_le`
- `SimpleGraph.isSubgraphDegenerate_of_maxAverageDegree_lt`,
  `SimpleGraph.isDegenerate_of_maxAverageDegree_lt`,
  `SimpleGraph.degeneracy_le_of_maxAverageDegree_lt`,
  `SimpleGraph.IsSubgraphDegenerate.maxAverageDegree_le`,
  `SimpleGraph.IsSubgraphDegenerate.maxAverageDegree_lt`,
  `SimpleGraph.maxAverageDegree_le_two_mul_degeneracy`
- `SimpleGraph.SatisfiesEulerPlanarBound.averageDegree_lt_six`,
  `SimpleGraph.SatisfiesEulerPlanarBound.averageDegree_lt_four_of_cliqueFree`,
  `SimpleGraph.IsTopologicallyPlanar.maxAverageDegree_lt_six`,
  `SimpleGraph.IsTopologicallyPlanar.isSubgraphDegenerate_five`,
  `SimpleGraph.IsTopologicallyPlanar.isDegenerate_five`,
  `SimpleGraph.IsTopologicallyPlanar.degeneracy_le_five`,
  `SimpleGraph.IsTopologicallyPlanar.maxAverageDegree_lt_four_of_cliqueFree`,
  `SimpleGraph.IsTopologicallyPlanar.isSubgraphDegenerate_three_of_cliqueFree`,
  `SimpleGraph.IsTopologicallyPlanar.isDegenerate_three_of_cliqueFree`,
  `SimpleGraph.IsTopologicallyPlanar.degeneracy_le_three_of_cliqueFree`,
  `SimpleGraph.IsStraightLinePlanar.maxAverageDegree_lt_six`,
  `SimpleGraph.IsWagnerPlanar.maxAverageDegree_lt_six`,
  `SimpleGraph.IsKuratowskiPlanar.maxAverageDegree_lt_six`
- `SimpleGraph.maxAverageDegree_completeGraph_fin_four`,
  `SimpleGraph.maxAverageDegree_cycleGraph_four`,
  `SimpleGraph.maxAverageDegree_completeGraph_fin_seven`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Average Degree and Induced Average Degree -/

section AverageDegree

variable {V W : Type*}

/-- The *average degree* of a finite simple graph `G` on `V`, defined as
`2 * |E(G)| / |V|` (defaulting to `0` on an empty vertex type via real division by `0`). -/
noncomputable def averageDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.averageDegree`. -/
theorem averageDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.averageDegree = (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- The average degree of any finite simple graph is nonnegative. -/
theorem averageDegree_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.averageDegree := by rw [averageDegree_def]; positivity

/-- On an empty vertex type, the average degree is `0`. -/
@[simp]
theorem averageDegree_eq_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.averageDegree = 0 := by simp [averageDegree_def]

/-- By the handshaking lemma, `G.averageDegree` equals `(∑ v, G.degree v) / |V|`. -/
theorem averageDegree_eq_sum_degrees_div [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.averageDegree = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  rw [averageDegree_def]; congr 1
  simpa using (congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges).symm

/-- On a nonempty finite vertex type, `G.averageDegree * |V| = 2 * |E(G)|`. -/
theorem averageDegree_mul_card_eq_two_mul_card_edgeFinset [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.averageDegree * (Fintype.card V : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
  rw [averageDegree_def]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- On a nonempty finite vertex type, `G.averageDegree * |V| = ∑ v, G.degree v`. -/
theorem averageDegree_mul_card_eq_sum_degrees [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.averageDegree * (Fintype.card V : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
  rw [averageDegree_mul_card_eq_two_mul_card_edgeFinset]
  simpa using (congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges).symm

/-- Spanning-subgraph monotonicity of `SimpleGraph.averageDegree`. -/
theorem averageDegree_mono [Fintype V] {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) : H.averageDegree ≤ G.averageDegree := by
  rw [averageDegree_def, averageDegree_def]
  have hcard : (#H.edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_mono hHG))
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Graph isomorphisms preserve `SimpleGraph.averageDegree`. -/
theorem Iso.averageDegree_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.averageDegree = H.averageDegree := by
  rw [averageDegree_def, averageDegree_def, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

/-- The edgeless graph `⊥` has average degree `0`. -/
@[simp]
theorem averageDegree_bot [Fintype V] : (⊥ : SimpleGraph V).averageDegree = 0 := by
  simp [averageDegree_def]

/-- A `d`-regular graph on a nonempty finite vertex type has average degree `d`. -/
theorem IsRegularOfDegree.averageDegree_eq [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.averageDegree = (d : ℝ) := by
  rw [averageDegree_eq_sum_degrees_div]
  have hsum : (∑ v : V, (G.degree v : ℝ)) = (Fintype.card V : ℝ) * (d : ℝ) := by
    simp [hreg.degree_eq]
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- On a nonempty finite vertex type `V`, the complete graph `⊤` has average degree `|V| - 1`. -/
theorem averageDegree_top [Fintype V] [Nonempty V] [DecidableEq V] :
    (⊤ : SimpleGraph V).averageDegree = (Fintype.card V : ℝ) - 1 := by
  rw [(IsRegularOfDegree.top (V := V)).averageDegree_eq,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ‹Nonempty V›), Nat.cast_one]

/-- The *induced average degree* of `G` on a finite vertex subset `S : Finset V`, defined without
ambient finiteness as `(∑ v ∈ S, |{w ∈ S | G.Adj v w}|) / |S|`. -/
noncomputable def inducedAverageDegree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ℝ := (∑ v ∈ S, (#(S.filter (G.Adj v)) : ℝ)) / (#S : ℝ)

/-- Definitional expansion of `SimpleGraph.inducedAverageDegree`. -/
theorem inducedAverageDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.inducedAverageDegree S = (∑ v ∈ S, (#(S.filter (G.Adj v)) : ℝ)) / (#S : ℝ) := rfl

private lemma inducedAverageDegree_congr_decidable (G : SimpleGraph V) (S : Finset V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @inducedAverageDegree V G d₁ S = @inducedAverageDegree V G d₂ S := by
  simp only [inducedAverageDegree]; congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by congr 2; ext w; simp

/-- The induced average degree on the empty finset is `0`. -/
@[simp]
theorem inducedAverageDegree_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.inducedAverageDegree ∅ = 0 := by simp [inducedAverageDegree_def]

/-- The induced average degree on any finset `S` is nonnegative. -/
theorem inducedAverageDegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ G.inducedAverageDegree S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma card_filter_adj_eq_degree_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) :
    #(S.filter (G.Adj v.val)) = (G.induce (S : Set V)).degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩)
    (fun _ hw ↦ ((G.induce (S : Set V)).mem_neighborFinset v _).mpr (Finset.mem_filter.mp hw).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun w hw ↦ ⟨w.val, Finset.mem_filter.mpr
      ⟨w.property, ((G.induce (S : Set V)).mem_neighborFinset v w).mp hw⟩, Subtype.ext rfl⟩)

/-- The induced average degree of `G` on `S` equals the average degree of `G.induce (S : Set V)`. -/
theorem inducedAverageDegree_eq_averageDegree_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : G.inducedAverageDegree S = (G.induce (S : Set V)).averageDegree := by
  rw [inducedAverageDegree_def, averageDegree_eq_sum_degrees_div]
  have hcard : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  rw [hcard]; congr 1; rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg Nat.cast (card_filter_adj_eq_degree_induce G S v)

/-- Handshaking formula for `inducedAverageDegree`:
`G.inducedAverageDegree S = 2 * #(G.induce (S : Set V)).edgeFinset / #S`. -/
theorem inducedAverageDegree_eq_two_mul_card_edgeFinset_div (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.inducedAverageDegree S = (2 * (#(G.induce (S : Set V)).edgeFinset : ℝ)) / (#S : ℝ) := by
  rw [inducedAverageDegree_eq_averageDegree_induce, averageDegree_def]
  have hcard : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  rw [hcard]

/-- On `Finset.univ`, `inducedAverageDegree` recovers `averageDegree`. -/
@[simp]
theorem inducedAverageDegree_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.inducedAverageDegree Finset.univ = G.averageDegree := by
  rw [inducedAverageDegree_eq_averageDegree_induce]
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
    rw [Finset.coe_univ]; exact G.induceUnivIso
  exact hiso.averageDegree_eq

/-- Spanning-subgraph monotonicity of `SimpleGraph.inducedAverageDegree`. -/
theorem inducedAverageDegree_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) (S : Finset V) : H.inducedAverageDegree S ≤ G.inducedAverageDegree S := by
  rw [inducedAverageDegree_eq_averageDegree_induce, inducedAverageDegree_eq_averageDegree_induce]
  exact averageDegree_mono fun _ _ hadj ↦ hHG hadj

/-- Induced graph embeddings preserve `SimpleGraph.inducedAverageDegree` on mapped finsets. -/
theorem inducedAverageDegree_map_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (f : H ↪g G) (S : Finset W) :
    G.inducedAverageDegree (S.map f.toEmbedding) = H.inducedAverageDegree S := by
  rw [inducedAverageDegree_def, inducedAverageDegree_def, Finset.card_map, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1; symm
  refine Finset.card_bij (fun u _ ↦ f u)
    (fun _ hu ↦ let hu' := Finset.mem_filter.mp hu
      Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hu'.1, f.map_rel_iff.mpr hu'.2⟩)
    (fun _ _ _ _ h ↦ f.injective h) fun x hx ↦ ?_
  have hx' := Finset.mem_filter.mp hx
  obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hx'.1
  exact ⟨u, Finset.mem_filter.mpr ⟨huS, f.map_rel_iff.mp hx'.2⟩, rfl⟩

end AverageDegree

/-! ### 2. Maximum Average Degree -/

section MaxAverageDegree

variable {V W : Type*}

/-- The *maximum average degree* $\mathrm{mad}(G)$ of a finite simple graph `G` on `V`, defined as
the maximum of `G.inducedAverageDegree S` over all nonempty vertex subsets `S : Finset V` (and `0`
when `V` is empty). -/
noncomputable def maxAverageDegree [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  if h : (Finset.univ.filter Finset.Nonempty : Finset (Finset V)).Nonempty then
    (Finset.univ.filter Finset.Nonempty).sup' h (G.inducedAverageDegree)
  else 0

/-- Definitional expansion of `SimpleGraph.maxAverageDegree`. -/
theorem maxAverageDegree_def [Fintype V] (G : SimpleGraph V) :
    G.maxAverageDegree =
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      if h : (Finset.univ.filter Finset.Nonempty : Finset (Finset V)).Nonempty then
        (Finset.univ.filter Finset.Nonempty).sup' h (G.inducedAverageDegree)
      else 0 := rfl

/-- Expression for `SimpleGraph.maxAverageDegree` as a `Finset.sup'` using any `DecidableRel G.Adj`
instance on a nonempty finite vertex type. -/
theorem maxAverageDegree_eq_sup' [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxAverageDegree =
      (Finset.univ.filter Finset.Nonempty).sup'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
        (G.inducedAverageDegree) := by
  classical
  have hne : (Finset.univ.filter Finset.Nonempty : Finset (Finset V)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
  rw [maxAverageDegree_def, dite_eq_left hne]
  exact Finset.sup'_congr hne rfl fun S _ ↦ inducedAverageDegree_congr_decidable G S _ _

/-- On an empty vertex type, `G.maxAverageDegree = 0`. -/
@[simp]
theorem maxAverageDegree_eq_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.maxAverageDegree = 0 := by
  classical
  rw [maxAverageDegree_def]
  exact dite_eq_right fun ⟨_, hS⟩ ↦ isEmptyElim (Finset.mem_filter.mp hS).2.choose

/-- Every nonempty induced subgraph has average degree at most `G.maxAverageDegree`. -/
theorem inducedAverageDegree_le_maxAverageDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty) :
    G.inducedAverageDegree S ≤ G.maxAverageDegree := by
  have : Nonempty V := ⟨hS.choose⟩
  rw [maxAverageDegree_eq_sup']
  exact Finset.le_sup' (f := G.inducedAverageDegree) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- The maximum average degree of any finite simple graph is nonnegative. -/
theorem maxAverageDegree_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.maxAverageDegree := by
  cases isEmpty_or_nonempty V
  · simp
  · classical
    exact (G.inducedAverageDegree_nonneg Finset.univ).trans
      (G.inducedAverageDegree_le_maxAverageDegree Finset.univ_nonempty)

/-- On a nonempty finite vertex type, `G.averageDegree ≤ G.maxAverageDegree`. -/
theorem averageDegree_le_maxAverageDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.averageDegree ≤ G.maxAverageDegree := by
  simpa using G.inducedAverageDegree_le_maxAverageDegree Finset.univ_nonempty

/-- On a nonempty finite vertex type, `G.maxAverageDegree` is attained by some nonempty induced
subgraph `S : Finset V`. -/
theorem exists_inducedAverageDegree_eq_maxAverageDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, S.Nonempty ∧ G.inducedAverageDegree S = G.maxAverageDegree := by
  rw [maxAverageDegree_eq_sup']
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ.filter Finset.Nonempty : Finset (Finset V)))
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
    G.inducedAverageDegree
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, hSeq.symm⟩

/-- Upper-bound characterization of `SimpleGraph.maxAverageDegree` for nonnegative thresholds `M`.
The hypothesis `0 ≤ M` guards the empty vertex type where `maxAverageDegree = 0`. -/
theorem maxAverageDegree_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℝ}
    (hM : 0 ≤ M) :
    G.maxAverageDegree ≤ M ↔ ∀ S : Finset V, S.Nonempty → G.inducedAverageDegree S ≤ M := by
  refine ⟨fun h S hS ↦ (G.inducedAverageDegree_le_maxAverageDegree hS).trans h, fun h ↦ ?_⟩
  cases isEmpty_or_nonempty V
  · simpa using hM
  · rw [maxAverageDegree_eq_sup']
    exact Finset.sup'_le _ _ fun S hS ↦ h S (Finset.mem_filter.mp hS).2

/-- Strict upper-bound characterization of `SimpleGraph.maxAverageDegree` on nonempty graphs. -/
theorem maxAverageDegree_lt_iff [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℝ} :
    G.maxAverageDegree < M ↔ ∀ S : Finset V, S.Nonempty → G.inducedAverageDegree S < M := by
  refine ⟨fun h S hS ↦ lt_of_le_of_lt (G.inducedAverageDegree_le_maxAverageDegree hS) h,
    fun h ↦ let ⟨S, hS, hSeq⟩ := G.exists_inducedAverageDegree_eq_maxAverageDegree; hSeq ▸ h S hS⟩

private lemma edgeFinset_eq_empty_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeFinset = ∅ := by
  ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u

/-- Induced-subgraph edge bound: `2 * |E(G[S])| ≤ mad(G) * |S|` for every `S : Finset V`. -/
theorem two_mul_card_edgeFinset_induce_le_maxAverageDegree_mul_card [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ G.maxAverageDegree * (#S : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have : IsEmpty ((∅ : Finset V) : Set V) := by simp
    simp [edgeFinset_eq_empty_of_isEmpty]
  · have hle := G.inducedAverageDegree_le_maxAverageDegree hS
    rwa [inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
      div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)] at hle

/-- Global edge bound: `2 * |E(G)| ≤ mad(G) * |V|`. -/
theorem two_mul_card_edgeFinset_le_maxAverageDegree_mul_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * (#G.edgeFinset : ℝ) ≤ G.maxAverageDegree * (Fintype.card V : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp [edgeFinset_eq_empty_of_isEmpty]
  · rw [← averageDegree_mul_card_eq_two_mul_card_edgeFinset]
    exact mul_le_mul_of_nonneg_right G.averageDegree_le_maxAverageDegree (Nat.cast_nonneg _)

/-- Global degree-sum bound: `∑ v, G.degree v ≤ mad(G) * |V|`. -/
theorem sum_degrees_le_maxAverageDegree_mul_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, (G.degree v : ℝ)) ≤ G.maxAverageDegree * (Fintype.card V : ℝ) := by
  have hcast : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
  rw [hcast]; exact G.two_mul_card_edgeFinset_le_maxAverageDegree_mul_card

/-- Spanning-subgraph monotonicity of `SimpleGraph.maxAverageDegree`. -/
theorem maxAverageDegree_mono [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.maxAverageDegree ≤ G.maxAverageDegree := by
  classical
  rw [maxAverageDegree_le_iff G.maxAverageDegree_nonneg]
  exact fun S hS ↦ (inducedAverageDegree_mono hHG S).trans
    (G.inducedAverageDegree_le_maxAverageDegree hS)

/-- Induced embeddings are monotone with respect to `SimpleGraph.maxAverageDegree`. -/
theorem maxAverageDegree_le_of_embedding [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) : H.maxAverageDegree ≤ G.maxAverageDegree := by
  classical
  rw [maxAverageDegree_le_iff G.maxAverageDegree_nonneg]
  intro S hS; rw [← inducedAverageDegree_map_embedding f S]
  exact G.inducedAverageDegree_le_maxAverageDegree (hS.map (f := f.toEmbedding))

/-- Passing to an induced subgraph does not increase `SimpleGraph.maxAverageDegree`. -/
theorem maxAverageDegree_induce_le [Fintype V] (G : SimpleGraph V) (s : Set V) [Fintype s] :
    (G.induce s).maxAverageDegree ≤ G.maxAverageDegree :=
  maxAverageDegree_le_of_embedding (Embedding.induce s)

/-- Graph isomorphisms preserve `SimpleGraph.maxAverageDegree`. -/
theorem Iso.maxAverageDegree_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maxAverageDegree = H.maxAverageDegree :=
  le_antisymm (maxAverageDegree_le_of_embedding e.toEmbedding)
    (maxAverageDegree_le_of_embedding e.symm.toEmbedding)

/-- The edgeless graph `⊥` has maximum average degree `0`. -/
@[simp]
theorem maxAverageDegree_bot [Fintype V] : (⊥ : SimpleGraph V).maxAverageDegree = 0 := by
  refine le_antisymm ?_ (maxAverageDegree_nonneg _)
  rw [maxAverageDegree_le_iff le_rfl]
  exact fun _ _ ↦ by simp [inducedAverageDegree_def]

/-- On a nonempty finite vertex type `V`, the complete graph `⊤` has maximum average degree
`|V| - 1`. -/
theorem maxAverageDegree_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).maxAverageDegree = (Fintype.card V : ℝ) - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · have hnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      linarith
    rw [maxAverageDegree_le_iff hnonneg]
    intro S hS
    have hcard_le : (#S : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ S)
    rw [inducedAverageDegree_def]
    have hsum : (∑ v ∈ S, (#(S.filter ((⊤ : SimpleGraph V).Adj v)) : ℝ)) =
        (#S : ℝ) * ((#S : ℝ) - 1) := by
      have hterm : ∀ v ∈ S, (#(S.filter ((⊤ : SimpleGraph V).Adj v)) : ℝ) = (#S : ℝ) - 1 := by
        intro v hv
        have hfilt : S.filter ((⊤ : SimpleGraph V).Adj v) = S.erase v := by
          ext w; simp [ne_comm, and_comm]
        rw [hfilt, Finset.card_erase_of_mem hv, Nat.cast_sub hS.card_pos, Nat.cast_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hS.card_pos.ne')]
    linarith
  · rw [← averageDegree_top (V := V)]
    exact (⊤ : SimpleGraph V).averageDegree_le_maxAverageDegree

/-- Every (not necessarily induced) nonempty subgraph `H ≤ G.induce (S : Set V)` has average degree
at most `G.maxAverageDegree`. -/
theorem averageDegree_le_maxAverageDegree_of_le_induce [Fintype V] (G : SimpleGraph V)
    {S : Finset V} (hS : S.Nonempty) {H : SimpleGraph (S : Set V)} [DecidableRel H.Adj]
    (hHG : H ≤ G.induce (S : Set V)) : H.averageDegree ≤ G.maxAverageDegree := by
  classical
  calc H.averageDegree
      ≤ (G.induce (S : Set V)).averageDegree := averageDegree_mono hHG
    _ = G.inducedAverageDegree S := (G.inducedAverageDegree_eq_averageDegree_induce S).symm
    _ ≤ G.maxAverageDegree := G.inducedAverageDegree_le_maxAverageDegree hS

/-- Equivalence between induced-subgraph and arbitrary-subgraph definitions of `maxAverageDegree`:
for `0 ≤ M`, `G.maxAverageDegree ≤ M` holds iff every nonempty subgraph `H ≤ G.induce S` satisfies
`H.averageDegree ≤ M`. -/
theorem maxAverageDegree_le_iff_forall_subgraph [Fintype V] (G : SimpleGraph V) {M : ℝ}
    (hM : 0 ≤ M) :
    G.maxAverageDegree ≤ M ↔
      ∀ (S : Finset V), S.Nonempty →
        ∀ (H : SimpleGraph (S : Set V)) [DecidableRel H.Adj],
          H ≤ G.induce (S : Set V) → H.averageDegree ≤ M := by
  classical
  refine ⟨fun h S hS H _ hHG ↦ (G.averageDegree_le_maxAverageDegree_of_le_induce hS hHG).trans h,
    fun h ↦ (maxAverageDegree_le_iff hM).mpr fun S hS ↦ ?_⟩
  rw [inducedAverageDegree_eq_averageDegree_induce]
  exact h S hS (G.induce (S : Set V)) le_rfl

end MaxAverageDegree

/-! ### 3. Markov Low-Degree Fraction Bounds -/

section MarkovDegreeBounds

variable {V : Type*}

/-- Markov's inequality for vertex degrees: `d * #{v | d ≤ G.degree v} ≤ ∑ v, G.degree v`. -/
theorem mul_card_filter_le_degree_le_sum_degrees [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    d * #(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) ≤ ∑ v : V, G.degree v := by
  calc d * #(Finset.univ.filter fun v : V ↦ d ≤ G.degree v)
      = ∑ _v ∈ Finset.univ.filter (fun v : V ↦ d ≤ G.degree v), d := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V ↦ d ≤ G.degree v), G.degree v :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Markov's inequality in edge-count form: `d * #{v | d ≤ G.degree v} ≤ 2 * #G.edgeFinset`. -/
theorem mul_card_filter_le_degree_le_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    d * #(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) ≤ 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact G.mul_card_filter_le_degree_le_sum_degrees d

/-- Partition of `V` into vertices of degree `< d` and vertices of degree `≥ d`. -/
theorem card_filter_degree_lt_add_card_filter_le_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    #(Finset.univ.filter fun v : V ↦ G.degree v < d) +
      #(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) = Fintype.card V := by
  simpa [not_lt] using Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (p := fun v : V ↦ G.degree v < d)

/-- Real Markov bound from an average-degree upper bound:
`d * #{v | d ≤ G.degree v} ≤ M * |V|` whenever `G.averageDegree ≤ M`. -/
theorem mul_card_filter_le_degree_le_of_averageDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℝ} (havg : G.averageDegree ≤ M) (d : ℕ) :
    (d : ℝ) * (#(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) : ℝ) ≤
      M * (Fintype.card V : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · have hnat : (d : ℝ) * (#(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) : ℝ) ≤
        ∑ v : V, (G.degree v : ℝ) := by
      exact_mod_cast G.mul_card_filter_le_degree_le_sum_degrees d
    calc (d : ℝ) * (#(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) : ℝ)
        ≤ ∑ v : V, (G.degree v : ℝ) := hnat
      _ = G.averageDegree * (Fintype.card V : ℝ) := G.averageDegree_mul_card_eq_sum_degrees.symm
      _ ≤ M * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right havg (Nat.cast_nonneg _)

/-- Real Markov bound from a maximum-average-degree upper bound:
`d * #{v | d ≤ G.degree v} ≤ M * |V|` whenever `G.maxAverageDegree ≤ M`. -/
theorem mul_card_filter_le_degree_le_of_maxAverageDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℝ} (hmad : G.maxAverageDegree ≤ M) (d : ℕ) :
    (d : ℝ) * (#(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) : ℝ) ≤
      M * (Fintype.card V : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · exact mul_card_filter_le_degree_le_of_averageDegree_le
      (G.averageDegree_le_maxAverageDegree.trans hmad) d

/-- Fraction upper bound on vertices of degree at least `d` when `G.averageDegree ≤ d - ε` and
`0 < d`. -/
theorem card_filter_le_degree_le_of_averageDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) {ε : ℝ} (havg : G.averageDegree ≤ (d : ℝ) - ε) :
    (#(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) : ℝ) ≤
      ((d : ℝ) - ε) / (d : ℝ) * (Fintype.card V : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hd), mul_comm]
    exact mul_card_filter_le_degree_le_of_averageDegree_le havg d

/-- Fraction upper bound on vertices of degree at least `d` when `G.maxAverageDegree ≤ d - ε` and
`0 < d`. -/
theorem card_filter_le_degree_le_of_maxAverageDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hmad : G.maxAverageDegree ≤ (d : ℝ) - ε) :
    (#(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) : ℝ) ≤
      ((d : ℝ) - ε) / (d : ℝ) * (Fintype.card V : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · exact card_filter_le_degree_le_of_averageDegree_le hd
      (G.averageDegree_le_maxAverageDegree.trans hmad)

/-- Quantitative low-degree fraction lower bound: if `0 < d` and `G.averageDegree ≤ d - ε`, then at
least `(ε / d) * |V|` vertices have degree strictly less than `d`. -/
theorem le_card_filter_degree_lt_of_averageDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) {ε : ℝ} (havg : G.averageDegree ≤ (d : ℝ) - ε) :
    (ε / (d : ℝ)) * (Fintype.card V : ℝ) ≤
      (#(Finset.univ.filter fun v : V ↦ G.degree v < d) : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hhi := card_filter_le_degree_le_of_averageDegree_le hd havg
  have hpart : (#(Finset.univ.filter fun v : V ↦ G.degree v < d) : ℝ) +
      (#(Finset.univ.filter fun v : V ↦ d ≤ G.degree v) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast G.card_filter_degree_lt_add_card_filter_le_degree d
  have hsplit : (ε / (d : ℝ)) * (Fintype.card V : ℝ) +
      ((d : ℝ) - ε) / (d : ℝ) * (Fintype.card V : ℝ) = (Fintype.card V : ℝ) := by
    field_simp [hd_ne]; ring
  linarith

/-- Quantitative low-degree fraction lower bound from `maxAverageDegree`: if `0 < d` and
`G.maxAverageDegree ≤ d - ε`, then at least `(ε / d) * |V|` vertices have degree `< d`. -/
theorem le_card_filter_degree_lt_of_maxAverageDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hmad : G.maxAverageDegree ≤ (d : ℝ) - ε) :
    (ε / (d : ℝ)) * (Fintype.card V : ℝ) ≤
      (#(Finset.univ.filter fun v : V ↦ G.degree v < d) : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · exact le_card_filter_degree_lt_of_averageDegree_le hd
      (G.averageDegree_le_maxAverageDegree.trans hmad)

/-- Existence of a vertex of degree strictly less than `d` when `G.averageDegree < d`. -/
theorem exists_degree_lt_of_averageDegree_lt [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (havg : G.averageDegree < (d : ℝ)) :
    ∃ v : V, G.degree v < d := by
  have hd : 0 < d := by exact_mod_cast lt_of_le_of_lt G.averageDegree_nonneg havg
  have hle := le_card_filter_degree_lt_of_averageDegree_le (G := G) hd
    (ε := (d : ℝ) - G.averageDegree) (by simp)
  have hpos : (0 : ℝ) < (#(Finset.univ.filter fun v : V ↦ G.degree v < d) : ℝ) :=
    lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr havg) (Nat.cast_pos.mpr hd))
      (Nat.cast_pos.mpr Fintype.card_pos)) hle
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Existence of a vertex of degree `< d` when `G.averageDegree ≤ d - ε` with `0 < ε`. -/
theorem exists_degree_lt_of_averageDegree_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {ε : ℝ} (hε : 0 < ε) (havg : G.averageDegree ≤ (d : ℝ) - ε) :
    ∃ v : V, G.degree v < d := exists_degree_lt_of_averageDegree_lt (by linarith)

/-- Existence of a vertex of degree `< d` when `G.maxAverageDegree ≤ d - ε` with `0 < ε`. -/
theorem exists_degree_lt_of_maxAverageDegree_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hmad : G.maxAverageDegree ≤ (d : ℝ) - ε) : ∃ v : V, G.degree v < d :=
  exists_degree_lt_of_averageDegree_le hε (G.averageDegree_le_maxAverageDegree.trans hmad)

/-- Existence of a vertex of degree `≤ d - 1` when `G.maxAverageDegree ≤ d - ε` with `0 < ε`. -/
theorem exists_degree_le_sub_one_of_maxAverageDegree_le [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hmad : G.maxAverageDegree ≤ (d : ℝ) - ε) : ∃ v : V, G.degree v ≤ d - 1 :=
  let ⟨v, hv⟩ := exists_degree_lt_of_maxAverageDegree_le hε hmad; ⟨v, Nat.le_sub_one_of_lt hv⟩

end MarkovDegreeBounds

/-! ### 4. Nešetřil–Ossona de Mendez Degeneracy Bridges -/

section DegeneracyBridges

variable {V : Type*}

/-- If `G.maxAverageDegree < d + 1`, then `G` is `d`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_maxAverageDegree_lt [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hmad : G.maxAverageDegree < (d : ℝ) + 1) : G.IsSubgraphDegenerate d := by
  classical
  rw [isSubgraphDegenerate_iff_forall_induce]
  intro S hS
  have : Nonempty (S : Set V) := hS.coe_sort
  have havg : (G.induce (S : Set V)).averageDegree < ((d + 1 : ℕ) : ℝ) := by
    rw [← G.inducedAverageDegree_eq_averageDegree_induce S, Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (G.inducedAverageDegree_le_maxAverageDegree hS) hmad
  obtain ⟨v, hv⟩ := exists_degree_lt_of_averageDegree_lt havg
  exact ⟨v, Nat.lt_succ_iff.mp hv⟩

/-- If `G.maxAverageDegree < d + 1`, then `G` is `d`-degenerate. -/
theorem isDegenerate_of_maxAverageDegree_lt [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hmad : G.maxAverageDegree < (d : ℝ) + 1) : G.IsDegenerate d :=
  (isSubgraphDegenerate_of_maxAverageDegree_lt hmad).isDegenerate

/-- If `G.maxAverageDegree < d + 1`, then `G.degeneracy ≤ d`. -/
theorem degeneracy_le_of_maxAverageDegree_lt [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hmad : G.maxAverageDegree < (d : ℝ) + 1) : G.degeneracy ≤ d :=
  (isSubgraphDegenerate_of_maxAverageDegree_lt hmad).degeneracy_le

/-- If `G.maxAverageDegree ≤ d`, then `G` is `d`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_maxAverageDegree_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hmad : G.maxAverageDegree ≤ (d : ℝ)) : G.IsSubgraphDegenerate d :=
  isSubgraphDegenerate_of_maxAverageDegree_lt (by linarith)

/-- If `G.maxAverageDegree ≤ d`, then `G` is `d`-degenerate. -/
theorem isDegenerate_of_maxAverageDegree_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hmad : G.maxAverageDegree ≤ (d : ℝ)) : G.IsDegenerate d :=
  (isSubgraphDegenerate_of_maxAverageDegree_le hmad).isDegenerate

/-- If `G.maxAverageDegree ≤ d`, then `G.degeneracy ≤ d`. -/
theorem degeneracy_le_of_maxAverageDegree_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hmad : G.maxAverageDegree ≤ (d : ℝ)) : G.degeneracy ≤ d :=
  (isSubgraphDegenerate_of_maxAverageDegree_le hmad).degeneracy_le

/-- Every finite `d`-subgraph-degenerate graph satisfies `G.maxAverageDegree ≤ 2 * d`. -/
theorem IsSubgraphDegenerate.maxAverageDegree_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.maxAverageDegree ≤ 2 * (d : ℝ) := by
  classical
  rw [maxAverageDegree_le_iff (by positivity)]
  intro S hS
  rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
    div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
  have hedge : (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (d : ℝ) * (#S : ℝ) := by
    exact_mod_cast h.card_edgeFinset_induce_le S
  linarith

/-- Every finite `d`-degenerate graph satisfies `G.maxAverageDegree ≤ 2 * d`. -/
theorem IsDegenerate.maxAverageDegree_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.maxAverageDegree ≤ 2 * (d : ℝ) :=
  h.isSubgraphDegenerate.maxAverageDegree_le

/-- For every finite simple graph `G`, `G.maxAverageDegree ≤ 2 * G.degeneracy`. -/
theorem maxAverageDegree_le_two_mul_degeneracy [Fintype V] (G : SimpleGraph V) :
    G.maxAverageDegree ≤ 2 * (G.degeneracy : ℝ) :=
  G.isSubgraphDegenerate_degeneracy_of_finite.maxAverageDegree_le

/-- Strict upper bound: if `V` is nonempty and `0 < d`, every `d`-subgraph-degenerate graph
satisfies `G.maxAverageDegree < 2 * d` (since `#E(G[S]) ≤ d * (|S| - 1)` for all nonempty `S`). -/
theorem IsSubgraphDegenerate.maxAverageDegree_lt [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {d : ℕ} (hd : 0 < d) (h : G.IsSubgraphDegenerate d) :
    G.maxAverageDegree < 2 * (d : ℝ) := by
  classical
  rw [maxAverageDegree_lt_iff]
  intro S hS
  rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
    div_lt_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
  have hedge : (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (d : ℝ) * ((#S : ℝ) - 1) := by
    have hcast : (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (d : ℝ) * ((#S - 1 : ℕ) : ℝ) := by
      exact_mod_cast h.card_edgeFinset_induce_le_mul_sub_one S
    rwa [Nat.cast_sub hS.card_pos, Nat.cast_one] at hcast
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

end DegeneracyBridges

/-! ### 5. standard Lean axioms Planar and Triangle-Free Planar Bounds -/

section PlanarBounds

variable {V : Type*}

private lemma averageDegree_lt_of_edge_bound [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (he : 3 ≤ Nat.card V → G.edgeSet.ncard + 2 * k ≤ k * Nat.card V) :
    G.averageDegree < 2 * (k : ℝ) := by
  rw [averageDegree_def, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  by_cases hV : 3 ≤ Fintype.card V
  · have hbound := he (by rwa [Nat.card_eq_fintype_card])
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hbound
    have hcast : (#G.edgeFinset : ℝ) + 2 * (k : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hbound
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith
  · have hchoose := G.card_edgeFinset_le_card_choose_two
    have hlt_nat : 2 * #G.edgeFinset < 2 * k * Fintype.card V := by
      have hposV : 1 ≤ Fintype.card V := Fintype.card_pos
      have hle2 : Fintype.card V ≤ 2 := by omega
      have hch : (Fintype.card V).choose 2 ≤ 1 := by interval_cases (Fintype.card V) <;> decide
      nlinarith
    have hlt : (2 * #G.edgeFinset : ℝ) < (2 * k * Fintype.card V : ℝ) := by exact_mod_cast hlt_nat
    linarith

/-- Every nonempty finite graph satisfying `SimpleGraph.SatisfiesEulerPlanarBound` has
`G.averageDegree < 6`. -/
theorem SatisfiesEulerPlanarBound.averageDegree_lt_six [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.SatisfiesEulerPlanarBound) :
    G.averageDegree < 6 := by
  have h := averageDegree_lt_of_edge_bound (G := G) (k := 3) (by decide)
    (satisfiesEulerPlanarBound_iff.mp hG).1
  norm_num at h; exact h

/-- Every nonempty finite triangle-free graph satisfying `SimpleGraph.SatisfiesEulerPlanarBound`
has `G.averageDegree < 4`. -/
theorem SatisfiesEulerPlanarBound.averageDegree_lt_four_of_cliqueFree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.SatisfiesEulerPlanarBound)
    (hcf : G.CliqueFree 3) : G.averageDegree < 4 := by
  have h := averageDegree_lt_of_edge_bound (G := G) (k := 2) (by decide) fun hV ↦
    (satisfiesEulerPlanarBound_iff.mp hG).2 hV hcf
  norm_num at h; exact h

/-- Every finite topologically planar graph satisfies `G.maxAverageDegree < 6`. -/
theorem IsTopologicallyPlanar.maxAverageDegree_lt_six [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.maxAverageDegree < 6 := by
  cases isEmpty_or_nonempty V
  · simp
  · classical
    rw [maxAverageDegree_lt_iff]
    intro S hS; have : Nonempty (S : Set V) := hS.coe_sort
    rw [inducedAverageDegree_eq_averageDegree_induce]
    exact (hG.induce (S : Set V)).satisfiesEulerPlanarBound.averageDegree_lt_six

/-- Every finite topologically planar graph satisfies `G.maxAverageDegree ≤ 6`. -/
theorem IsTopologicallyPlanar.maxAverageDegree_le_six [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.maxAverageDegree ≤ 6 := hG.maxAverageDegree_lt_six.le

/-- Every topologically planar graph on an arbitrary vertex type `V` is
`5`-subgraph-degenerate. -/
theorem IsTopologicallyPlanar.isSubgraphDegenerate_five {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsSubgraphDegenerate 5 := by
  classical
  rw [isSubgraphDegenerate_iff_forall_induce]
  intro S hS; have : Nonempty (S : Set V) := hS.coe_sort
  exact (hG.induce (S : Set V)).satisfiesEulerPlanarBound.exists_degree_le_five

/-- Every finite topologically planar graph is `5`-degenerate. -/
theorem IsTopologicallyPlanar.isDegenerate_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsDegenerate 5 := hG.isSubgraphDegenerate_five.isDegenerate

/-- Every topologically planar graph has degeneracy at most `5`. -/
theorem IsTopologicallyPlanar.degeneracy_le_five {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.degeneracy ≤ 5 := hG.isSubgraphDegenerate_five.degeneracy_le

/-- Every finite triangle-free topologically planar graph satisfies `G.maxAverageDegree < 4`. -/
theorem IsTopologicallyPlanar.maxAverageDegree_lt_four_of_cliqueFree [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) :
    G.maxAverageDegree < 4 := by
  cases isEmpty_or_nonempty V
  · simp
  · classical
    rw [maxAverageDegree_lt_iff]
    intro S hS; have : Nonempty (S : Set V) := hS.coe_sort
    rw [inducedAverageDegree_eq_averageDegree_induce]
    exact (hG.induce (S : Set V)).satisfiesEulerPlanarBound.averageDegree_lt_four_of_cliqueFree
      (hcf.comap ⟨Copy.induce G (S : Set V)⟩)

/-- Every triangle-free topologically planar graph (on an arbitrary vertex type `V`) is
`3`-subgraph-degenerate. -/
theorem IsTopologicallyPlanar.isSubgraphDegenerate_three_of_cliqueFree {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) : G.IsSubgraphDegenerate 3 := by
  classical
  rw [isSubgraphDegenerate_iff_forall_induce]
  intro S hS; have : Nonempty (S : Set V) := hS.coe_sort
  exact (hG.induce (S : Set V)).satisfiesEulerPlanarBound.exists_degree_le_three_of_cliqueFree
    (hcf.comap ⟨Copy.induce G (S : Set V)⟩)

/-- Every finite triangle-free topologically planar graph is `3`-degenerate. -/
theorem IsTopologicallyPlanar.isDegenerate_three_of_cliqueFree [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) : G.IsDegenerate 3 :=
  (hG.isSubgraphDegenerate_three_of_cliqueFree hcf).isDegenerate

/-- Every triangle-free topologically planar graph has degeneracy at most `3`. -/
theorem IsTopologicallyPlanar.degeneracy_le_three_of_cliqueFree {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) : G.degeneracy ≤ 3 :=
  (hG.isSubgraphDegenerate_three_of_cliqueFree hcf).degeneracy_le

/-- Every finite straight-line planar graph satisfies `G.maxAverageDegree < 6`. -/
theorem IsStraightLinePlanar.maxAverageDegree_lt_six [Fintype V] {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) : G.maxAverageDegree < 6 :=
  hG.isTopologicallyPlanar.maxAverageDegree_lt_six

/-- Every finite straight-line planar graph is `5`-degenerate. -/
theorem IsStraightLinePlanar.isDegenerate_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) : G.IsDegenerate 5 := hG.isTopologicallyPlanar.isDegenerate_five

/-- Every finite triangle-free straight-line planar graph satisfies `G.maxAverageDegree < 4`. -/
theorem IsStraightLinePlanar.maxAverageDegree_lt_four_of_cliqueFree [Fintype V]
    {G : SimpleGraph V} (hG : G.IsStraightLinePlanar) (hcf : G.CliqueFree 3) :
    G.maxAverageDegree < 4 := hG.isTopologicallyPlanar.maxAverageDegree_lt_four_of_cliqueFree hcf

/-- Every finite triangle-free straight-line planar graph is `3`-degenerate. -/
theorem IsStraightLinePlanar.isDegenerate_three_of_cliqueFree [Finite V] {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) (hcf : G.CliqueFree 3) : G.IsDegenerate 3 :=
  hG.isTopologicallyPlanar.isDegenerate_three_of_cliqueFree hcf

/-- Every finite Kuratowski-planar graph satisfies `G.maxAverageDegree < 6`. -/
theorem IsKuratowskiPlanar.maxAverageDegree_lt_six [Fintype V] {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) : G.maxAverageDegree < 6 :=
  hG.isStraightLinePlanar.maxAverageDegree_lt_six

/-- Every finite Kuratowski-planar graph is `5`-degenerate. -/
theorem IsKuratowskiPlanar.isDegenerate_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) : G.IsDegenerate 5 := hG.isStraightLinePlanar.isDegenerate_five

/-- Every finite triangle-free Kuratowski-planar graph satisfies `G.maxAverageDegree < 4`. -/
theorem IsKuratowskiPlanar.maxAverageDegree_lt_four_of_cliqueFree [Fintype V]
    {G : SimpleGraph V} (hG : G.IsKuratowskiPlanar) (hcf : G.CliqueFree 3) :
    G.maxAverageDegree < 4 := hG.isStraightLinePlanar.maxAverageDegree_lt_four_of_cliqueFree hcf

/-- Every finite triangle-free Kuratowski-planar graph is `3`-degenerate. -/
theorem IsKuratowskiPlanar.isDegenerate_three_of_cliqueFree [Finite V] {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) (hcf : G.CliqueFree 3) : G.IsDegenerate 3 :=
  hG.isStraightLinePlanar.isDegenerate_three_of_cliqueFree hcf

/-- Every finite Wagner-planar graph satisfies `G.maxAverageDegree < 6`. -/
theorem IsWagnerPlanar.maxAverageDegree_lt_six [Fintype V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.maxAverageDegree < 6 :=
  hG.isKuratowskiPlanar.maxAverageDegree_lt_six

/-- Every finite Wagner-planar graph is `5`-degenerate. -/
theorem IsWagnerPlanar.isDegenerate_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.IsDegenerate 5 := hG.isKuratowskiPlanar.isDegenerate_five

/-- Every finite triangle-free Wagner-planar graph satisfies `G.maxAverageDegree < 4`. -/
theorem IsWagnerPlanar.maxAverageDegree_lt_four_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) : G.maxAverageDegree < 4 :=
  hG.isKuratowskiPlanar.maxAverageDegree_lt_four_of_cliqueFree hcf

/-- Every finite triangle-free Wagner-planar graph is `3`-degenerate. -/
theorem IsWagnerPlanar.isDegenerate_three_of_cliqueFree [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) : G.IsDegenerate 3 :=
  hG.isKuratowskiPlanar.isDegenerate_three_of_cliqueFree hcf

end PlanarBounds

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Planar witness `completeGraph (Fin 4)` ($K_4$): maximum average degree equals `3`
(satisfying `3 < 6`). -/
theorem maxAverageDegree_completeGraph_fin_four :
    (completeGraph (Fin 4)).maxAverageDegree = 3 := by
  simpa [completeGraph] using (maxAverageDegree_top (V := Fin 4)).trans (by norm_num)

/-- Triangle-free planar witness `cycleGraph 4` ($C_4$): maximum average degree equals `2`
(satisfying `2 < 4`). -/
theorem maxAverageDegree_cycleGraph_four : (cycleGraph 4).maxAverageDegree = 2 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
  refine le_antisymm ?_ ?_
  · rw [maxAverageDegree_le_iff (by norm_num)]
    intro S hS
    rw [inducedAverageDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    have hsum : (∑ v ∈ S, (#(S.filter ((cycleGraph 4).Adj v)) : ℝ)) ≤ ∑ _v ∈ S, (2 : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsub : S.filter ((cycleGraph 4).Adj v) ⊆ (cycleGraph 4).neighborFinset v := fun w hw ↦
        (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
      exact_mod_cast (Finset.card_le_card hsub).trans (hreg.degree_eq v).le
    simpa [mul_comm] using hsum
  · calc (2 : ℝ) = (cycleGraph 4).averageDegree := hreg.averageDegree_eq.symm
      _ ≤ (cycleGraph 4).maxAverageDegree := (cycleGraph 4).averageDegree_le_maxAverageDegree

/-- Non-planar sharpness witness `completeGraph (Fin 7)` ($K_7$): maximum average degree equals
`6`, showing that the strict planar bound `mad(G) < 6` fails without planarity. -/
theorem maxAverageDegree_completeGraph_fin_seven :
    (completeGraph (Fin 7)).maxAverageDegree = 6 := by
  simpa [completeGraph] using (maxAverageDegree_top (V := Fin 7)).trans (by norm_num)

end Witnesses

end SimpleGraph
