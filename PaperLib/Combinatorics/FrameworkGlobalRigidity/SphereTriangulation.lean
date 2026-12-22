module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

import PaperLib.Combinatorics.FrameworkGlobalRigidity.VertexSplitting

/-!
# Kuratowski Planarity, Maximal Planar Graphs, and Gluck's Sphere Triangulation Theorem

This module develops Kuratowski planarity and maximal planar graphs on canonical `SimpleGraph`
carriers, establishes base cases under standard Lean axioms and hypothesis-sharpness
counterexamples in three
dimensions, proves Gluck's sphere triangulation generic $3$-rigidity theorem via Kuratowski--Wagner
transfer, combinatorial planar sparsity, and Whiteley's 3D vertex-splitting induction, and derives
its standard consequences:

1. **standard Lean axioms Kuratowski planarity and maximal planar graphs
**:
   - `SimpleGraph.IsKuratowskiPlanar`: exclusion of $K_5$ and $K_{3,3}$ as topological minors,
     with unconditional transfer from Wagner planarity (`IsWagnerPlanar.isKuratowskiPlanar`) and
     topological planarity (`IsTopologicallyPlanar.isKuratowskiPlanar`), topological-minor and
     spanning-subgraph heredity, isomorphism invariance, and concrete small-graph witnesses.
   - `SimpleGraph.IsMaximalPlanarGraph`: $3 \le |V|$, Kuratowski planarity, and Euler triangulation
     edge count $|E_G| + 6 = 3|V|$, with transfer from Wagner and topological planarity and
     isomorphism invariance.
2. **Under standard Lean axioms, sphere triangulation base cases and sharpness counterexamples
**:
   - Tetrahedron $K_4$ on `Fin 4`: maximal planar, $\mathcal{R}_3$-independent, and
     $r_3(K_4) + 6 = 3 \cdot 4$.
   - Triangular dipyramid `SimpleGraph.triangularDipyramidGraph` ($K_5 \setminus \{e\}$ on
     `Fin 5`, $9$ edges): maximal planar, $\mathcal{R}_3$-independent, and
     $r_3(G_{\mathrm{dip}}) + 6 = 3 \cdot 5$ proved directly via an explicit infinitesimally rigid
     realization in $\mathbb{R}^3$.
   - Sharpness of $|E_G| + 6 = 3|V|$ via `EuclideanGeometry.planarDiamondGraph`
     ($K_4 \setminus \{e\}$): Kuratowski-planar on $4$ vertices with $5 + 6 \ne 12$ and
     $r_3(G_{\mathrm{diam}}) + 6 < 12$.
   - Sharpness of Kuratowski planarity via `SimpleGraph.cliqueFiveWithDegreeTwoGraph` ($K_5$ plus
     a degree-$2$ vertex on `Fin 6`, $12$ edges): satisfies $4 \le 6$ and $12 + 6 = 3 \cdot 6$,
     yet contains $K_5$ and fails generic $3$-rigidity ($r_3(G) + 6 < 18$) via Hendrickson's
     minimum-degree necessity theorem.
   - Nontrivial positive and negative non-vacuity witnesses for `IsKuratowskiPlanar` and
     `IsMaximalPlanarGraph`.
3. **Gluck's sphere triangulation `megatheorem` and consequences
   (
 )**:
   - `SimpleGraph.IsMaximalPlanarGraph.rigidityRank_three_add_six`: every maximal planar graph on
     $|V| \ge 4$ vertices has full generic $3$-rigidity rank $r_3(G) + 6 = 3|V|$.
   - Consequences: subtraction form, $\mathcal{R}_3$-independence and minimal $3$-rigidity,
     spanning-supergraph monotonicity across maximal, Wagner-planar, and topologically planar
     triangulations, generic infinitesimal and local $3$-rigidity, vanishing of generic equilibrium
     stresses, $3$-vertex-connectivity, and minimum degree at least $3$.

## Main declarations

* `SimpleGraph.IsKuratowskiPlanar`, `SimpleGraph.isKuratowskiPlanar_def`,
  `SimpleGraph.isKuratowskiPlanar_iff`,
  `SimpleGraph.IsKuratowskiPlanar.not_isTopologicalMinor_completeGraph_fin5`,
  `SimpleGraph.IsKuratowskiPlanar.not_isTopologicalMinor_completeBipartiteGraph_fin3`,
  `SimpleGraph.IsWagnerPlanar.isKuratowskiPlanar`,
  `SimpleGraph.IsTopologicallyPlanar.isKuratowskiPlanar`,
  `SimpleGraph.IsKuratowskiPlanar.of_isTopologicalMinor`, `SimpleGraph.IsKuratowskiPlanar.mono`,
  `SimpleGraph.Iso.isKuratowskiPlanar_iff`, `SimpleGraph.isKuratowskiPlanar_of_card_le_four`,
  `SimpleGraph.isKuratowskiPlanar_completeGraph_fin_four`,
  `SimpleGraph.not_isKuratowskiPlanar_completeGraph_fin_five`,
  `SimpleGraph.not_isKuratowskiPlanar_completeBipartiteGraph_fin_three`.
* `SimpleGraph.IsMaximalPlanarGraph`, `SimpleGraph.isMaximalPlanarGraph_def`,
  `SimpleGraph.isMaximalPlanarGraph_iff`, `SimpleGraph.IsMaximalPlanarGraph.of_isWagnerPlanar`,
  `SimpleGraph.IsMaximalPlanarGraph.of_isTopologicallyPlanar`,
  `SimpleGraph.Iso.isMaximalPlanarGraph_iff`,
  `SimpleGraph.IsMaximalPlanarGraph.three_mul_card_lt_ncard_edgeSet_add_six_of_lt`,
  `SimpleGraph.IsMaximalPlanarGraph.not_lt_of_ncard_edgeSet_add_six_le`.
* `SimpleGraph.isMaximalPlanarGraph_completeGraph_fin_four`,
  `SimpleGraph.isRigidityIndep_three_completeGraph_fin_four`,
  `SimpleGraph.rigidityRank_three_completeGraph_fin_four`,
  `SimpleGraph.isKuratowskiPlanar_triangularDipyramidGraph`,
  `SimpleGraph.isMaximalPlanarGraph_triangularDipyramidGraph`,
  `SimpleGraph.rigidityRank_three_triangularDipyramidGraph`,
  `SimpleGraph.isRigidityIndep_three_triangularDipyramidGraph`,
  `SimpleGraph.isKuratowskiPlanar_planarDiamondGraph`,
  `SimpleGraph.ncard_edgeSet_add_six_ne_planarDiamondGraph`,
  `SimpleGraph.rigidityRank_three_add_six_lt_planarDiamondGraph`,
  `SimpleGraph.cliqueFiveWithDegreeTwoGraph`, `SimpleGraph.cliqueFiveWithDegreeTwoGraph_def`,
  `SimpleGraph.cliqueFiveWithDegreeTwoGraph_adj`,
  `SimpleGraph.card_edgeFinset_cliqueFiveWithDegreeTwoGraph`,
  `SimpleGraph.natCard_edgeSet_cliqueFiveWithDegreeTwoGraph`,
  `SimpleGraph.ncard_edgeSet_add_six_cliqueFiveWithDegreeTwoGraph`,
  `SimpleGraph.not_isKuratowskiPlanar_cliqueFiveWithDegreeTwoGraph`,
  `SimpleGraph.rigidityRank_three_add_six_lt_cliqueFiveWithDegreeTwoGraph`,
  `SimpleGraph.exists_nontrivial_isKuratowskiPlanar`,
  `SimpleGraph.exists_nontrivial_not_isKuratowskiPlanar`,
  `SimpleGraph.exists_nontrivial_isMaximalPlanarGraph`,
  `SimpleGraph.exists_nontrivial_not_isMaximalPlanarGraph`.
* `SimpleGraph.IsMaximalPlanarGraph.rigidityRank_three_add_six`,
  `SimpleGraph.IsMaximalPlanarGraph.rigidityRank_three_eq_sub`,
  `SimpleGraph.IsMaximalPlanarGraph.isRigidityIndep_three`,
  `SimpleGraph.IsMaximalPlanarGraph.rigidityRank_three_deleteEdges_singleton_lt`,
  `SimpleGraph.IsMaximalPlanarGraph.rigidityRank_three_add_six_of_le`,
  `SimpleGraph.IsWagnerPlanar.rigidityRank_three_add_six_of_le`,
  `SimpleGraph.IsTopologicallyPlanar.rigidityRank_three_add_six_of_le`,
  `SimpleGraph.IsMaximalPlanarGraph.isInfinitesimallyRigid_three_of_isGenericConfig`,
  `SimpleGraph.IsMaximalPlanarGraph.isInfinitesimallyRigid_three_of_le_of_isGenericConfig`,
  `SimpleGraph.IsMaximalPlanarGraph.isLocallyRigid_three_of_isGenericConfig`,
  `SimpleGraph.IsMaximalPlanarGraph.isLocallyRigid_three_of_le_of_isGenericConfig`,
  `SimpleGraph.IsMaximalPlanarGraph.isEquilibriumStress_eq_zero_of_isGenericConfig`,
  `SimpleGraph.IsMaximalPlanarGraph.isVertexConnected_three`,
  `SimpleGraph.IsMaximalPlanarGraph.three_le_degree`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace SimpleGraph

section KuratowskiMaximalPlanar

variable {V W : Type*}

/-- A simple graph $G$ is *Kuratowski-planar* (`SimpleGraph.IsKuratowskiPlanar`) if it contains
neither $K_5$ (`SimpleGraph.completeGraph (Fin 5)`) nor $K_{3,3}$
(`SimpleGraph.completeBipartiteGraph (Fin 3) (Fin 3)`) as a topological minor. -/
def IsKuratowskiPlanar (G : SimpleGraph V) : Prop :=
  ¬ IsTopologicalMinor (completeGraph (Fin 5)) G ∧
    ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- Definitional expansion of `SimpleGraph.IsKuratowskiPlanar`. -/
theorem isKuratowskiPlanar_def (G : SimpleGraph V) :
    G.IsKuratowskiPlanar =
      (¬ IsTopologicalMinor (completeGraph (Fin 5)) G ∧
        ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) := rfl

/-- Unfolding characterization of `SimpleGraph.IsKuratowskiPlanar`. -/
@[simp, grind =]
theorem isKuratowskiPlanar_iff (G : SimpleGraph V) :
    G.IsKuratowskiPlanar ↔
      ¬ IsTopologicalMinor (completeGraph (Fin 5)) G ∧
        ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := Iff.rfl

/-- Every Kuratowski-planar graph excludes $K_5$ as a topological minor. -/
theorem IsKuratowskiPlanar.not_isTopologicalMinor_completeGraph_fin5 {G : SimpleGraph V}
    (h : G.IsKuratowskiPlanar) : ¬ IsTopologicalMinor (completeGraph (Fin 5)) G :=
  h.1

/-- Every Kuratowski-planar graph excludes $K_{3,3}$ as a topological minor. -/
theorem IsKuratowskiPlanar.not_isTopologicalMinor_completeBipartiteGraph_fin3 {G : SimpleGraph V}
    (h : G.IsKuratowskiPlanar) :
    ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
  h.2

/-- Every Wagner-planar graph is Kuratowski-planar because every topological minor is a minor. -/
theorem IsWagnerPlanar.isKuratowskiPlanar {G : SimpleGraph V} (h : G.IsWagnerPlanar) :
    G.IsKuratowskiPlanar :=
  ⟨fun h5 ↦ h.not_isMinor_completeGraph_fin5 h5.isMinor,
    fun h33 ↦ h.not_isMinor_completeBipartiteGraph_fin3 h33.isMinor⟩

/-- Every topologically planar graph is Kuratowski-planar. -/
theorem IsTopologicallyPlanar.isKuratowskiPlanar {G : SimpleGraph V}
    (h : G.IsTopologicallyPlanar) : G.IsKuratowskiPlanar :=
  ⟨h.not_isTopologicalMinor_completeGraph_fin5,
    h.not_isTopologicalMinor_completeBipartiteGraph_fin3⟩

/-- Topological-minor heredity of Kuratowski planarity: every topological minor of a
Kuratowski-planar graph is Kuratowski-planar. -/
theorem IsKuratowskiPlanar.of_isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) (hHG : IsTopologicalMinor H G) : H.IsKuratowskiPlanar :=
  ⟨fun h5 ↦ hG.1 (h5.trans hHG), fun h33 ↦ hG.2 (h33.trans hHG)⟩

/-- Spanning-subgraph monotonicity of Kuratowski planarity: if $H \le G$ and $G$ is
Kuratowski-planar, then $H$ is Kuratowski-planar. -/
theorem IsKuratowskiPlanar.mono {H G : SimpleGraph V} (hle : H ≤ G) (hG : G.IsKuratowskiPlanar) :
    H.IsKuratowskiPlanar := by
  have hcopy : Copy H G := ⟨⟨id, fun h ↦ hle h⟩, Function.injective_id⟩
  exact hG.of_isTopologicalMinor hcopy.isTopologicalMinor

/-- Graph isomorphism invariance of `SimpleGraph.IsKuratowskiPlanar`. -/
theorem Iso.isKuratowskiPlanar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsKuratowskiPlanar ↔ H.IsKuratowskiPlanar :=
  ⟨fun h ↦ h.of_isTopologicalMinor e.symm.toCopy.isTopologicalMinor,
    fun h ↦ h.of_isTopologicalMinor e.toCopy.isTopologicalMinor⟩

/-- Every simple graph on a finite vertex type of cardinality at most `4` is Kuratowski-planar. -/
theorem isKuratowskiPlanar_of_card_le_four [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 4) : G.IsKuratowskiPlanar :=
  (isWagnerPlanar_of_card_le_four G hcard).isKuratowskiPlanar

/-- The complete graph $K_4$ on `Fin 4` is Kuratowski-planar. -/
theorem isKuratowskiPlanar_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsKuratowskiPlanar :=
  isKuratowskiPlanar_of_card_le_four (completeGraph (Fin 4)) (by simp)

/-- The complete graph $K_5$ on `Fin 5` is not Kuratowski-planar. -/
theorem not_isKuratowskiPlanar_completeGraph_fin_five :
    ¬ (completeGraph (Fin 5)).IsKuratowskiPlanar :=
  fun h ↦ h.not_isTopologicalMinor_completeGraph_fin5 (IsTopologicalMinor.refl _)

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is not Kuratowski-planar. -/
theorem not_isKuratowskiPlanar_completeBipartiteGraph_fin_three :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsKuratowskiPlanar :=
  fun h ↦ h.not_isTopologicalMinor_completeBipartiteGraph_fin3 (IsTopologicalMinor.refl _)

/-- A simple graph $G$ on $V$ is *maximal planar* (a simplicial triangulation of the $2$-sphere
when $|V| \ge 4$) if $3 \le |V|$, $G$ is Kuratowski-planar, and $|E_G| + 6 = 3|V|$. -/
def IsMaximalPlanarGraph (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ G.IsKuratowskiPlanar ∧ G.edgeSet.ncard + 6 = 3 * Nat.card V

/-- Definitional expansion of `SimpleGraph.IsMaximalPlanarGraph`. -/
theorem isMaximalPlanarGraph_def (G : SimpleGraph V) :
    G.IsMaximalPlanarGraph =
      (3 ≤ Nat.card V ∧ G.IsKuratowskiPlanar ∧ G.edgeSet.ncard + 6 = 3 * Nat.card V) := rfl

/-- Unfolding characterization of `SimpleGraph.IsMaximalPlanarGraph`. -/
@[simp, grind =]
theorem isMaximalPlanarGraph_iff {G : SimpleGraph V} :
    G.IsMaximalPlanarGraph ↔
      3 ≤ Nat.card V ∧ G.IsKuratowskiPlanar ∧ G.edgeSet.ncard + 6 = 3 * Nat.card V := Iff.rfl

/-- Every Wagner-planar graph on $3 \le |V|$ vertices with $|E_G| + 6 = 3|V|$ is maximal
planar. -/
theorem IsMaximalPlanarGraph.of_isWagnerPlanar {G : SimpleGraph V} (hV : 3 ≤ Nat.card V)
    (hwag : G.IsWagnerPlanar) (hedge : G.edgeSet.ncard + 6 = 3 * Nat.card V) :
    G.IsMaximalPlanarGraph :=
  ⟨hV, hwag.isKuratowskiPlanar, hedge⟩

/-- Every topologically planar graph on $3 \le |V|$ vertices with $|E_G| + 6 = 3|V|$ is maximal
planar. -/
theorem IsMaximalPlanarGraph.of_isTopologicallyPlanar {G : SimpleGraph V} (hV : 3 ≤ Nat.card V)
    (hplan : G.IsTopologicallyPlanar) (hedge : G.edgeSet.ncard + 6 = 3 * Nat.card V) :
    G.IsMaximalPlanarGraph :=
  ⟨hV, hplan.isKuratowskiPlanar, hedge⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsMaximalPlanarGraph`. -/
theorem Iso.isMaximalPlanarGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsMaximalPlanarGraph ↔ H.IsMaximalPlanarGraph := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hedge : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.mapEdgeSet
  rw [SimpleGraph.isMaximalPlanarGraph_iff, SimpleGraph.isMaximalPlanarGraph_iff, hcard, hedge,
    e.isKuratowskiPlanar_iff]

/-- Every strict spanning supergraph $G < H$ of a maximal planar graph on a finite vertex type
strictly exceeds the Euler triangulation edge count: $3|V| < |E_H| + 6$. -/
theorem IsMaximalPlanarGraph.three_mul_card_lt_ncard_edgeSet_add_six_of_lt [Finite V]
    {G H : SimpleGraph V} (hG : G.IsMaximalPlanarGraph) (hlt : G < H) :
    3 * Nat.card V < H.edgeSet.ncard + 6 := by
  have hssub : G.edgeSet ⊂ H.edgeSet :=
    Set.ssubset_iff_subset_ne.mpr ⟨edgeSet_mono hlt.le,
      fun heq ↦ hlt.ne (SimpleGraph.edgeSet_inj.mp heq)⟩
  have hlt_card : G.edgeSet.ncard < H.edgeSet.ncard :=
    Set.ncard_lt_ncard hssub (Set.toFinite H.edgeSet)
  have hedge := hG.2.2
  omega

/-- No maximal planar graph on a finite vertex type is strictly contained in a spanning supergraph
satisfying Euler's bound $|E_H| + 6 \le 3|V|$. -/
theorem IsMaximalPlanarGraph.not_lt_of_ncard_edgeSet_add_six_le [Finite V]
    {G H : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    (hH : H.edgeSet.ncard + 6 ≤ 3 * Nat.card V) : ¬ G < H := fun hlt ↦
  not_lt_of_ge hH (hG.three_mul_card_lt_ncard_edgeSet_add_six_of_lt hlt)

end KuratowskiMaximalPlanar

section SphereTriangulationWitnesses

/-- The tetrahedron graph $K_4$ on `Fin 4` is maximal planar. -/
theorem isMaximalPlanarGraph_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsMaximalPlanarGraph := by
  rw [isMaximalPlanarGraph_iff, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨by decide, isKuratowskiPlanar_completeGraph_fin_four, ?_⟩
  rw [← coe_edgeFinset (completeGraph (Fin 4)), Set.ncard_coe_finset]
  decide

/-- Base case (under standard Lean axioms): $K_4$ on `Fin 4` is $\mathcal{R}_3$-independent. -/
theorem isRigidityIndep_three_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsRigidityIndep 3 :=
  isRigidityIndep_of_card_le (completeGraph (Fin 4)) (by simp)

/-- Base case (under standard Lean axioms): the tetrahedron $K_4$ on `Fin 4` has full generic
$3$-rigidity rank
$r_3(K_4) + 6 = 3 \cdot 4$ (i.e., $r_3(K_4) = 6$). -/
theorem rigidityRank_three_completeGraph_fin_four :
    (completeGraph (Fin 4)).rigidityRank 3 + 6 = 3 * Fintype.card (Fin 4) := by
  have hrk := (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet
    (completeGraph (Fin 4)) 3).mp isRigidityIndep_three_completeGraph_fin_four
  have hedge : Nat.card (completeGraph (Fin 4)).edgeSet = 6 := by
    rw [Nat.card_eq_fintype_card, (completeGraph (Fin 4)).card_edgeSet]
    decide
  rw [hrk, hedge, Fintype.card_fin]

/-- The triangular dipyramid graph $K_5 \setminus \{\{3, 4\}\}$ on `Fin 5` is Kuratowski-planar. -/
theorem isKuratowskiPlanar_triangularDipyramidGraph :
    triangularDipyramidGraph.IsKuratowskiPlanar := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨w, hw⟩ := Finite.injective_iff_surjective.mp hf.injective (3 : Fin 5)
    have hdeg := hf.degree_le w
    rw [hw] at hdeg
    have hK5 : (completeGraph (Fin 5)).degree w = 4 := by
      fin_cases w <;> decide
    have hdip : triangularDipyramidGraph.degree 3 = 3 := by decide
    omega
  · rintro ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f hf.injective
    simp only [Fintype.card_sum, Fintype.card_fin] at hle
    omega

/-- The triangular dipyramid graph $K_5 \setminus \{\{3, 4\}\}$ on `Fin 5` is maximal planar. -/
theorem isMaximalPlanarGraph_triangularDipyramidGraph :
    triangularDipyramidGraph.IsMaximalPlanarGraph := by
  rw [isMaximalPlanarGraph_iff, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← Nat.card_coe_set_eq, natCard_edgeSet_triangularDipyramidGraph]
  exact ⟨by decide, isKuratowskiPlanar_triangularDipyramidGraph, by decide⟩

private noncomputable def dipyramidConfig : Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[0, 0, 0]
  | 1 => !₂[1, 0, 0]
  | 2 => !₂[0, 1, 0]
  | 3 => !₂[0, 0, 1]
  | 4 => !₂[0, 0, -1]

private lemma affineSpan_range_dipyramidConfig_castSucc :
    affineSpan ℝ (Set.range fun i : Fin 4 ↦ dipyramidConfig i.castSucc) = ⊤ := by
  let q : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ dipyramidConfig i.castSucc
  have hspan : Submodule.span ℝ (Set.range fun j : Fin 4 ↦ q j - q 0) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • (q 1 - q 0) + v 1 • (q 2 - q 0) + v 2 • (q 3 - q 0) := by
      ext i
      fin_cases i <;> simp [q, dipyramidConfig]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  have h0 : q 0 ∈ affineSpan ℝ (Set.range q) := mem_affineSpan ℝ ⟨0, rfl⟩
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨q 0, h0, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ q 0]
  exact hspan

private lemma affineSpan_range_dipyramidConfig :
    affineSpan ℝ (Set.range dipyramidConfig) = ⊤ := by
  rw [eq_top_iff, ← affineSpan_range_dipyramidConfig_castSucc]
  exact affineSpan_mono ℝ fun _ ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩

private lemma isInfinitesimallyRigid_triangularDipyramidGraph_dipyramidConfig :
    EuclideanGeometry.IsInfinitesimallyRigid triangularDipyramidGraph dipyramidConfig := by
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
  refine le_antisymm ?_
    (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
  intro u hu
  let q4 : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ dipyramidConfig i.castSucc
  have hu4 : (fun i : Fin 4 ↦ u i.castSucc) ∈
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap (⊤ : SimpleGraph (Fin 4)) q4) := by
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    intro i j hij
    have hadj : triangularDipyramidGraph.Adj i.castSucc j.castSucc := by
      rw [triangularDipyramidGraph_adj]
      refine ⟨Fin.castSucc_injective 4 |>.ne hij, ?_⟩
      have hi : i.castSucc.val < 4 := i.isLt
      have hj : j.castSucc.val < 4 := j.isLt
      rintro (⟨_, h4⟩ | ⟨h4, _⟩) <;>
        exact absurd (congrArg Fin.val h4) (by omega)
    exact (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp hu) i.castSucc j.castSucc hadj
  have htriv4 : (fun i : Fin 4 ↦ u i.castSucc) ∈ EuclideanGeometry.trivialFlexSubmodule q4 := by
    rwa [← EuclideanGeometry.isInfinitesimallyRigid_iff.mp
      (EuclideanGeometry.isInfinitesimallyRigid_top_of_affineSpan_eq_top q4
        affineSpan_range_dipyramidConfig_castSucc)]
  obtain ⟨v, hv, huv4⟩ := EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp htriv4
  have hv_mem : v ∘ dipyramidConfig ∈
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap triangularDipyramidGraph
        dipyramidConfig) :=
    EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _
      (EuclideanGeometry.mem_trivialFlexSubmodule_iff.mpr ⟨v, hv, rfl⟩)
  let w : Fin 5 → EuclideanSpace ℝ (Fin 3) := u - v ∘ dipyramidConfig
  have hw_ker : w ∈ LinearMap.ker
      (EuclideanGeometry.asimowRothRigidityMap triangularDipyramidGraph dipyramidConfig) :=
    Submodule.sub_mem _ hu hv_mem
  have hw_eq : ∀ i : Fin 4, w i.castSucc = 0 := fun i ↦
    sub_eq_zero.mpr (congr_fun huv4 i).symm
  have hw40 := (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp hw_ker) 4 0 (by decide)
  have hw41 := (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp hw_ker) 4 1 (by decide)
  have hw42 := (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp hw_ker) 4 2 (by decide)
  have h0 : w 0 = 0 := hw_eq 0
  have h1 : w 1 = 0 := hw_eq 1
  have h2 : w 2 = 0 := hw_eq 2
  have h3 : w 3 = 0 := hw_eq 3
  rw [h0, sub_zero] at hw40
  rw [h1, sub_zero] at hw41
  rw [h2, sub_zero] at hw42
  simp only [dipyramidConfig, PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw40 hw41 hw42
  have hw4 : w 4 = 0 := by
    ext k
    fin_cases k <;> simp only [PiLp.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith
  have hu_eq : u = v ∘ dipyramidConfig := by
    ext i k
    have hwi : w i = 0 := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact hw4
    have hsub := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) hwi
    simp only [w, Pi.sub_apply, PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero] at hsub
    exact hsub
  exact EuclideanGeometry.mem_trivialFlexSubmodule_iff.mpr ⟨v, hv, hu_eq.symm⟩

/-- Base case (under standard Lean axioms): the triangular dipyramid $K_5 \setminus \{\{3, 4\}\}$ on
`Fin 5` has full
generic $3$-rigidity rank $r_3(G_{\mathrm{dip}}) + 6 = 3 \cdot 5$ (i.e., $r_3 = 9$). -/
theorem rigidityRank_three_triangularDipyramidGraph :
    triangularDipyramidGraph.rigidityRank 3 + 6 = 3 * Fintype.card (Fin 5) := by
  have hfr := (EuclideanGeometry.isInfinitesimallyRigid_iff_finrank_range_eq
    triangularDipyramidGraph affineSpan_range_dipyramidConfig).mp
    isInfinitesimallyRigid_triangularDipyramidGraph_dipyramidConfig
  have hle_rk := finrank_range_asimowRothRigidityMap_le_rigidityRank
    triangularDipyramidGraph dipyramidConfig
  have hub := triangularDipyramidGraph.rigidityRank_add_choose_le (d := 3) (by simp)
  have hch : (3 + 1).choose 2 = 6 := by decide
  rw [hch] at hub
  simp only [Fintype.card_fin] at hfr hub ⊢
  omega

/-- Base case (under standard Lean axioms): the triangular dipyramid $K_5 \setminus \{\{3, 4\}\}$ on
`Fin 5` is
$\mathcal{R}_3$-independent. -/
theorem isRigidityIndep_three_triangularDipyramidGraph :
    triangularDipyramidGraph.IsRigidityIndep 3 := by
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet, natCard_edgeSet_triangularDipyramidGraph]
  have hrk := rigidityRank_three_triangularDipyramidGraph
  simp only [Fintype.card_fin] at hrk
  omega

/-- The planar diamond graph $K_4 \setminus \{\{0, 2\}\}$ on `Fin 4` is Kuratowski-planar. -/
theorem isKuratowskiPlanar_planarDiamondGraph :
    EuclideanGeometry.planarDiamondGraph.IsKuratowskiPlanar :=
  isKuratowskiPlanar_of_card_le_four EuclideanGeometry.planarDiamondGraph (by simp)

/-- Sharpness of $|E_G| + 6 = 3|V|$: the Kuratowski-planar diamond graph on `Fin 4` has $5$ edges,
so $|E| + 6 \ne 3|V|$. -/
theorem ncard_edgeSet_add_six_ne_planarDiamondGraph :
    EuclideanGeometry.planarDiamondGraph.edgeSet.ncard + 6 ≠ 3 * Fintype.card (Fin 4) := by
  rw [← Nat.card_coe_set_eq, EuclideanGeometry.natCard_edgeSet_planarDiamondGraph,
    Fintype.card_fin]
  decide

/-- Sharpness of $|E_G| + 6 = 3|V|$: the Kuratowski-planar diamond graph
$K_4 \setminus \{\{0, 2\}\}$ on `Fin 4` fails generic $3$-rigidity
($r_3(G_{\mathrm{diam}}) + 6 < 3 \cdot 4$). -/
theorem rigidityRank_three_add_six_lt_planarDiamondGraph :
    EuclideanGeometry.planarDiamondGraph.rigidityRank 3 + 6 < 3 * Fintype.card (Fin 4) := by
  have hle := rigidityRank_le_card_edgeSet EuclideanGeometry.planarDiamondGraph 3
  rw [EuclideanGeometry.natCard_edgeSet_planarDiamondGraph] at hle
  rw [Fintype.card_fin]
  omega

/-- The $6$-vertex, $12$-edge graph obtained from $K_5$ on $\{0, 1, 2, 3, 4\}$ by adjoining vertex
`5` adjacent only to `0` and `1`. It satisfies $|V| = 6 \ge 4$ and $|E| + 6 = 3|V|$ while failing
both Kuratowski planarity and generic $3$-rigidity. -/
def cliqueFiveWithDegreeTwoGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨
      (u = 5 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 5))
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.cliqueFiveWithDegreeTwoGraph`. -/
theorem cliqueFiveWithDegreeTwoGraph_def :
    cliqueFiveWithDegreeTwoGraph = SimpleGraph.mk
      (fun u v : Fin 6 ↦
        u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨
          (u = 5 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 5)))
      ⟨fun u v h ↦ by revert u v h; decide⟩ ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Adjacency characterization for `SimpleGraph.cliqueFiveWithDegreeTwoGraph`. -/
@[simp, grind =]
theorem cliqueFiveWithDegreeTwoGraph_adj {u v : Fin 6} :
    cliqueFiveWithDegreeTwoGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨
        (u = 5 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 5)) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.cliqueFiveWithDegreeTwoGraph`. -/
instance instDecidableRelCliqueFiveWithDegreeTwoGraphAdj :
    DecidableRel cliqueFiveWithDegreeTwoGraph.Adj := fun u v ↦ by
  rw [cliqueFiveWithDegreeTwoGraph_adj]
  infer_instance

/-- `SimpleGraph.cliqueFiveWithDegreeTwoGraph` has `12` edges. -/
@[simp, grind =]
theorem card_edgeFinset_cliqueFiveWithDegreeTwoGraph :
    cliqueFiveWithDegreeTwoGraph.edgeFinset.card = 12 := by decide

/-- `Nat.card` of the edge set of `SimpleGraph.cliqueFiveWithDegreeTwoGraph` equals `12`. -/
theorem natCard_edgeSet_cliqueFiveWithDegreeTwoGraph :
    Nat.card cliqueFiveWithDegreeTwoGraph.edgeSet = 12 := by
  rw [Nat.card_eq_fintype_card, cliqueFiveWithDegreeTwoGraph.card_edgeSet,
    card_edgeFinset_cliqueFiveWithDegreeTwoGraph]

/-- `SimpleGraph.cliqueFiveWithDegreeTwoGraph` satisfies the triangulation edge count
$|E| + 6 = 3|V|$ on $6$ vertices. -/
theorem ncard_edgeSet_add_six_cliqueFiveWithDegreeTwoGraph :
    cliqueFiveWithDegreeTwoGraph.edgeSet.ncard + 6 = 3 * Nat.card (Fin 6) := by
  rw [← Nat.card_coe_set_eq, natCard_edgeSet_cliqueFiveWithDegreeTwoGraph,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `SimpleGraph.cliqueFiveWithDegreeTwoGraph` contains $K_5$ on $\{0, 1, 2, 3, 4\}$ and is
therefore not Kuratowski-planar. -/
theorem not_isKuratowskiPlanar_cliqueFiveWithDegreeTwoGraph :
    ¬ cliqueFiveWithDegreeTwoGraph.IsKuratowskiPlanar := by
  intro h
  have hcopy : Copy (completeGraph (Fin 5)) cliqueFiveWithDegreeTwoGraph :=
    ⟨⟨Fin.castSucc, fun {u v} huv ↦ by
      rw [cliqueFiveWithDegreeTwoGraph_adj]
      exact ⟨(Fin.castSucc_injective 5).ne huv, Or.inl ⟨u.isLt, v.isLt⟩⟩⟩,
      Fin.castSucc_injective 5⟩
  exact h.not_isTopologicalMinor_completeGraph_fin5 hcopy.isTopologicalMinor

/-- Sharpness of Kuratowski planarity: despite having $6 \ge 4$ vertices and $|E| + 6 = 3|V|$,
`SimpleGraph.cliqueFiveWithDegreeTwoGraph` fails generic $3$-rigidity
($r_3(G) + 6 < 3 \cdot 6$), because its vertex `5` has degree $2 < 3$. -/
theorem rigidityRank_three_add_six_lt_cliqueFiveWithDegreeTwoGraph :
    cliqueFiveWithDegreeTwoGraph.rigidityRank 3 + 6 < 3 * Fintype.card (Fin 6) := by
  have hub := cliqueFiveWithDegreeTwoGraph.rigidityRank_add_choose_le (d := 3) (by simp)
  have hch : (3 + 1).choose 2 = 6 := by decide
  rw [hch] at hub
  by_contra hnot
  have heq : cliqueFiveWithDegreeTwoGraph.rigidityRank 3 + (3 + 1).choose 2 =
      3 * Fintype.card (Fin 6) := by
    rw [hch]; omega
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig (Fin 6) 3
  have hrig : EuclideanGeometry.IsInfinitesimallyRigid cliqueFiveWithDegreeTwoGraph p :=
    (isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig cliqueFiveWithDegreeTwoGraph
      (d := 3) (by simp) hp).mpr heq
  have hdeg := hrig.degree_ge (d := 3) (by decide) (by simp) hp.inGeneralPosition 5
  have hdeg5 : cliqueFiveWithDegreeTwoGraph.degree 5 = 2 := by decide
  omega

/-- Nontrivial positive witness for `SimpleGraph.IsKuratowskiPlanar`. -/
theorem exists_nontrivial_isKuratowskiPlanar :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, G.IsKuratowskiPlanar :=
  ⟨Fin 4, inferInstance, completeGraph (Fin 4), isKuratowskiPlanar_completeGraph_fin_four⟩

/-- Nontrivial negative witness for `SimpleGraph.IsKuratowskiPlanar`. -/
theorem exists_nontrivial_not_isKuratowskiPlanar :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, ¬ G.IsKuratowskiPlanar :=
  ⟨Fin 5, inferInstance, completeGraph (Fin 5), not_isKuratowskiPlanar_completeGraph_fin_five⟩

/-- Nontrivial positive witness for `SimpleGraph.IsMaximalPlanarGraph`. -/
theorem exists_nontrivial_isMaximalPlanarGraph :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, G.IsMaximalPlanarGraph :=
  ⟨Fin 4, inferInstance, completeGraph (Fin 4), isMaximalPlanarGraph_completeGraph_fin_four⟩

/-- Nontrivial negative witness for `SimpleGraph.IsMaximalPlanarGraph`. -/
theorem exists_nontrivial_not_isMaximalPlanarGraph :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, ¬ G.IsMaximalPlanarGraph :=
  ⟨Fin 5, inferInstance, completeGraph (Fin 5),
    fun h ↦ not_isKuratowskiPlanar_completeGraph_fin_five h.2.1⟩

end SphereTriangulationWitnesses

section GluckSphereTriangulation

/-- **Gluck's Sphere Triangulation Generic $3$-Rigidity Theorem** (Gluck 1975): every maximal
planar finite simple graph $G$ on $V$ with $|V| \ge 4$ (a simplicial triangulation of the
$2$-sphere) has full generic $3$-rigidity rank $r_3(G) + 6 = 3|V|$. -/
theorem IsMaximalPlanarGraph.rigidityRank_three_add_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph) :
    G.rigidityRank 3 + 6 = 3 * Fintype.card V := by
  have hwag : G.IsWagnerPlanar :=
    isWagnerPlanar_of_not_isTopologicalMinor hmax.2.1.1 hmax.2.1.2
  have hedge : G.edgeSet.ncard + 6 = 3 * Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hmax.2.2
  exact hwag.rigidityRank_three_add_six hV hedge

/-- Subtraction form of Gluck's theorem: every maximal planar graph on $|V| \ge 4$ vertices has
generic $3$-rigidity rank $r_3(G) = 3|V| - 6$. -/
theorem IsMaximalPlanarGraph.rigidityRank_three_eq_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph) :
    G.rigidityRank 3 = 3 * Fintype.card V - 6 := by
  have hrk := hmax.rigidityRank_three_add_six hV
  omega

/-- Every maximal planar graph on $|V| \ge 4$ vertices is $\mathcal{R}_3$-independent
($r_3(G) = |E_G|$). -/
theorem IsMaximalPlanarGraph.isRigidityIndep_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph) :
    G.IsRigidityIndep 3 := by
  have hrk := hmax.rigidityRank_three_add_six hV
  have hedge := hmax.2.2
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := V)] at hedge
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
  omega

/-- Minimal generic $3$-rigidity of sphere triangulations: deleting any edge $e \in E_G$ from a
maximal planar graph on $|V| \ge 4$ vertices strictly drops the generic $3$-rigidity rank below
$3|V| - 6$. -/
theorem IsMaximalPlanarGraph.rigidityRank_three_deleteEdges_singleton_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).rigidityRank 3 + 6 < 3 * Fintype.card V := by
  have hbr := (hmax.isRigidityIndep_three hV).isRigidityBridge he
  rw [isRigidityBridge_iff] at hbr
  have hrk := hmax.rigidityRank_three_add_six hV
  omega

/-- Supergraph monotonicity for Gluck's theorem: every spanning supergraph $H \ge G$ of a maximal
planar graph $G$ on $|V| \ge 4$ vertices has full generic $3$-rigidity rank
$r_3(H) + 6 = 3|V|$. -/
theorem IsMaximalPlanarGraph.rigidityRank_three_add_six_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph)
    (hGH : G ≤ H) :
    H.rigidityRank 3 + 6 = 3 * Fintype.card V := by
  have hrkG := hmax.rigidityRank_three_add_six hV
  have hmono := rigidityRank_mono hGH 3
  have hub := H.rigidityRank_add_choose_le (d := 3) hV
  have hch : (3 + 1).choose 2 = 6 := by decide
  rw [hch] at hub
  omega

/-- Wagner-planar supergraph form of Gluck's theorem: if $G$ is Wagner-planar on $|V| \ge 4$
vertices with $|E_G| + 6 = 3|V|$ and $G \le H$, then $r_3(H) + 6 = 3|V|$. -/
theorem IsWagnerPlanar.rigidityRank_three_add_six_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hwag : G.IsWagnerPlanar)
    (hedge : G.edgeSet.ncard + 6 = 3 * Fintype.card V) (hGH : G ≤ H) :
    H.rigidityRank 3 + 6 = 3 * Fintype.card V := by
  have hV' : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
  have hedge' : G.edgeSet.ncard + 6 = 3 * Nat.card V := by rwa [Nat.card_eq_fintype_card]
  exact (IsMaximalPlanarGraph.of_isWagnerPlanar hV' hwag hedge').rigidityRank_three_add_six_of_le
    hV hGH

/-- Topologically planar supergraph form of Gluck's theorem: if $G$ is topologically planar on
$|V| \ge 4$ vertices with $|E_G| + 6 = 3|V|$ and $G \le H$, then $r_3(H) + 6 = 3|V|$. -/
theorem IsTopologicallyPlanar.rigidityRank_three_add_six_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hplan : G.IsTopologicallyPlanar)
    (hedge : G.edgeSet.ncard + 6 = 3 * Fintype.card V) (hGH : G ≤ H) :
    H.rigidityRank 3 + 6 = 3 * Fintype.card V := by
  have hV' : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
  have hedge' : G.edgeSet.ncard + 6 = 3 * Nat.card V := by rwa [Nat.card_eq_fintype_card]
  exact (IsMaximalPlanarGraph.of_isTopologicallyPlanar hV' hplan
    hedge').rigidityRank_three_add_six_of_le hV hGH

/-- Every maximal planar graph on $|V| \ge 4$ vertices is infinitesimally rigid in $\mathbb{R}^3$
at every generic configuration. -/
theorem IsMaximalPlanarGraph.isInfinitesimallyRigid_three_of_isGenericConfig {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph)
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : EuclideanGeometry.IsGenericConfig p) :
    EuclideanGeometry.IsInfinitesimallyRigid G p := by
  rw [isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig G (d := 3) hV hp]
  have hch : (3 + 1).choose 2 = 6 := by decide
  rw [hch]
  exact hmax.rigidityRank_three_add_six hV

/-- Every spanning supergraph $H \ge G$ of a maximal planar graph $G$ on $|V| \ge 4$ vertices is
infinitesimally rigid in $\mathbb{R}^3$ at every generic configuration. -/
theorem IsMaximalPlanarGraph.isInfinitesimallyRigid_three_of_le_of_isGenericConfig {V : Type*}
    [Fintype V] {G H : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph)
    (hGH : G ≤ H) {p : V → EuclideanSpace ℝ (Fin 3)} (hp : EuclideanGeometry.IsGenericConfig p) :
    EuclideanGeometry.IsInfinitesimallyRigid H p := by
  rw [isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig H (d := 3) hV hp]
  have hch : (3 + 1).choose 2 = 6 := by decide
  rw [hch]
  exact hmax.rigidityRank_three_add_six_of_le hV hGH

/-- Every maximal planar graph on $|V| \ge 4$ vertices is locally rigid in $\mathbb{R}^3$ at every
generic configuration, via the Asimow--Roth theorem. -/
theorem IsMaximalPlanarGraph.isLocallyRigid_three_of_isGenericConfig {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph)
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : EuclideanGeometry.IsGenericConfig p) :
    EuclideanGeometry.IsLocallyRigid G p :=
  (hmax.isInfinitesimallyRigid_three_of_isGenericConfig hV hp).isLocallyRigid

/-- Every spanning supergraph $H \ge G$ of a maximal planar graph $G$ on $|V| \ge 4$ vertices is
locally rigid in $\mathbb{R}^3$ at every generic configuration. -/
theorem IsMaximalPlanarGraph.isLocallyRigid_three_of_le_of_isGenericConfig {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph) (hGH : G ≤ H)
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : EuclideanGeometry.IsGenericConfig p) :
    EuclideanGeometry.IsLocallyRigid H p :=
  (hmax.isInfinitesimallyRigid_three_of_le_of_isGenericConfig hV hGH hp).isLocallyRigid

/-- Every maximal planar graph on $|V| \ge 4$ vertices has only the zero equilibrium stress at
every generic configuration in $\mathbb{R}^3$. -/
theorem IsMaximalPlanarGraph.isEquilibriumStress_eq_zero_of_isGenericConfig {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph)
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : EuclideanGeometry.IsGenericConfig p) :
    ∀ ω : V → V → ℝ, EuclideanGeometry.IsEquilibriumStress G p ω → ω = 0 :=
  (G.isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero hp).mp
    (hmax.isRigidityIndep_three hV)

/-- Every maximal planar graph on $|V| \ge 4$ vertices is $3$-vertex-connected, via Hendrickson's
infinitesimal-rigidity connectivity theorem. -/
theorem IsMaximalPlanarGraph.isVertexConnected_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph) :
    G.IsVertexConnected 3 := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V 3
  exact (hmax.isInfinitesimallyRigid_three_of_isGenericConfig hV hp).isVertexConnected
    (by decide) hV hp.inGeneralPosition

/-- Every vertex in a maximal planar graph on $|V| \ge 4$ vertices has degree at least $3$, via
Hendrickson's minimum-degree theorem. -/
theorem IsMaximalPlanarGraph.three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : 4 ≤ Fintype.card V)
    (hmax : G.IsMaximalPlanarGraph) (v : V) :
    3 ≤ G.degree v := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V 3
  exact (hmax.isInfinitesimallyRigid_three_of_isGenericConfig hV hp).degree_ge
    (by decide) hV hp.inGeneralPosition v

end GluckSphereTriangulation

end SimpleGraph
