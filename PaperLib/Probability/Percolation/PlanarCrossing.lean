module

public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.PlanarDuality

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Self-Dual Planar Rectangle Crossing Theorem and Critical One-Arm Lower Bound

This module develops the self-dual $n \times (n - 1)$ primal–dual rectangle geometry on
`Combinatorics.Grid.gridGraphZ2`, proves exact primal–dual crossing complementarity by an
elementary finite-graph handshaking parity argument (without invoking the Jordan curve theorem),
establishes the self-dual crossing lower bound $\mathbb{P}_{1/2}(\mathcal{H}_n) \ge 1 / 2$ for
every $n \ge 1$, derives the critical one-arm lower bound
$\mathbb{P}_{1/2}(0 \leftrightarrow \partial B^1_n) \ge 1 / (2n)$ on both `gridGraphZ2` and
`SimpleGraph.intLatticeGraph 2`, and records exact sharpness witnesses at $n = 1$ and $n = 0$.

## Main declarations

- `Combinatorics.Grid.rectPrimalVertices`, `Combinatorics.Grid.rectPrimalEdges`,
  `Combinatorics.Grid.rectDualVertices`, `Combinatorics.Grid.rectDualEdges`,
  `Combinatorics.Grid.rectLRCrossing`, `Combinatorics.Grid.rectDualTBCrossing`: self-dual
  primal and dual rectangle carriers and left–right / top–bottom crossing events.
- `Combinatorics.Grid.rectDualIso`, `Combinatorics.Grid.image_rectDualIso_rectDualVertices`,
  `Combinatorics.Grid.image_rectDualIso_rectDualEdges`,
  `Combinatorics.Grid.image_rectDualIso_bottom`, `Combinatorics.Grid.image_rectDualIso_top`,
  `Combinatorics.Grid.bondMeasure_real_rectDualTBCrossing_eq`,
  `Combinatorics.Grid.bondMeasure_real_preimage_planarDualConfigEquiv_rectDualTBCrossing`,
  `Combinatorics.Grid.bondMeasure_real_preimage_planarDualConfigEquiv_rectDualTBCrossing_half`:
  lattice automorphism mapping the dual rectangle onto the primal rectangle and measure identities.
- `Combinatorics.Grid.rectLRCrossing_or_planarDualConfigEquiv_rectDualTBCrossing`,
  `Combinatorics.Grid.rectLRCrossing_union_dualTBCrossing_eq_univ`: elementary parity proof of
  primal–dual crossing complementarity.
- `Combinatorics.Grid.half_le_bondMeasure_real_rectLRCrossing`,
  `Combinatorics.Grid.half_le_mul_bondMeasure_real_gridGraphZ2_reachOutside`,
  `SimpleGraph.half_le_mul_bondMeasure_real_intLatticeGraph_two_reachOutside`:
  self-dual $p = 1/2$ crossing lower bound and critical one-arm lower bounds.
- `Combinatorics.Grid.bondMeasure_real_rectLRCrossing_one`,
  `Combinatorics.Grid.exists_tight_rectLRCrossing_half_witness`: exact evaluation at $n = 1$
  witnessing tightness of $1/2$ and sharpness of $1 \le n$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph

namespace Combinatorics.Grid

/-! ### Self-dual rectangle geometry and measurability -/

section SelfDualRectangleGeometry

/-- Primal rectangle vertex set $[0, n] \times [0, n - 1] \subseteq \mathbb{Z}^2$. -/
def rectPrimalVertices (n : ℕ) : Set (ℤ × ℤ) :=
  {v | 0 ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ 0 ≤ v.2 ∧ v.2 < (n : ℤ)}

/-- Definitional expansion of `rectPrimalVertices`. -/
theorem rectPrimalVertices_def (n : ℕ) :
    rectPrimalVertices n = {v | 0 ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ 0 ≤ v.2 ∧ v.2 < (n : ℤ)} := rfl

/-- Membership characterization of `rectPrimalVertices n`. -/
@[simp, grind =]
theorem mem_rectPrimalVertices {n : ℕ} {v : ℤ × ℤ} :
    v ∈ rectPrimalVertices n ↔ 0 ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ 0 ≤ v.2 ∧ v.2 < (n : ℤ) := Iff.rfl

/-- The primal rectangle vertex set `rectPrimalVertices n` is finite. -/
theorem finite_rectPrimalVertices (n : ℕ) : (rectPrimalVertices n).Finite :=
  ((Finset.Icc (0 : ℤ) (n : ℤ) ×ˢ Finset.Ico (0 : ℤ) (n : ℤ)).finite_toSet).subset fun _ hv ↦ by
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨⟨hv.1, hv.2.1⟩, ⟨hv.2.2.1, hv.2.2.2⟩⟩

/-- Primal rectangle edge set $E_n^{\mathrm{primal}} \subseteq E(\mathbb{Z}^2)$, consisting of all
horizontal edges in $[0, n] \times [0, n - 1]$ and all interior vertical edges at $1 \le x < n$,
$0 \le y < n - 1$. -/
def rectPrimalEdges (n : ℕ) : Set gridGraphZ2.edgeSet :=
  {e | (∃ x y : ℤ, 0 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) ∧ e = horizGridEdge x y) ∨
    (∃ x y : ℤ, 1 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) - 1 ∧ e = vertGridEdge x y)}

/-- Definitional expansion of `rectPrimalEdges`. -/
theorem rectPrimalEdges_def (n : ℕ) :
    rectPrimalEdges n =
      {e | (∃ x y : ℤ, 0 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) ∧ e = horizGridEdge x y) ∨
        (∃ x y : ℤ, 1 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) - 1 ∧ e = vertGridEdge x y)} := rfl

/-- Membership characterization of `rectPrimalEdges n`. -/
@[simp, grind =]
theorem mem_rectPrimalEdges {n : ℕ} {e : gridGraphZ2.edgeSet} :
    e ∈ rectPrimalEdges n ↔
      (∃ x y : ℤ, 0 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) ∧ e = horizGridEdge x y) ∨
        (∃ x y : ℤ, 1 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) - 1 ∧ e = vertGridEdge x y) :=
  Iff.rfl

/-- Characterization of horizontal grid edges belonging to `rectPrimalEdges n`. -/
theorem horizGridEdge_mem_rectPrimalEdges {n : ℕ} {x y : ℤ} :
    horizGridEdge x y ∈ rectPrimalEdges n ↔ 0 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) := by
  simp only [mem_rectPrimalEdges, horizGridEdge_inj, horizGridEdge_ne_vertGridEdge, and_false,
    exists_false, or_false]
  exact ⟨fun ⟨_, _, h1, h2, h3, h4, rfl, rfl⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨x, y, h1, h2, h3, h4, rfl, rfl⟩⟩

/-- Characterization of vertical grid edges belonging to `rectPrimalEdges n`. -/
theorem vertGridEdge_mem_rectPrimalEdges {n : ℕ} {x y : ℤ} :
    vertGridEdge x y ∈ rectPrimalEdges n ↔ 1 ≤ x ∧ x < (n : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ) - 1 := by
  simp only [mem_rectPrimalEdges, vertGridEdge_inj, Ne.symm (horizGridEdge_ne_vertGridEdge _ _ _ _),
    and_false, exists_false, false_or]
  exact ⟨fun ⟨_, _, h1, h2, h3, h4, rfl, rfl⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨x, y, h1, h2, h3, h4, rfl, rfl⟩⟩

/-- Every endpoint of an edge in `rectPrimalEdges n` belongs to `rectPrimalVertices n`. -/
theorem mem_rectPrimalVertices_of_mem_rectPrimalEdges {n : ℕ} {e : gridGraphZ2.edgeSet}
    (he : e ∈ rectPrimalEdges n) {v : ℤ × ℤ} (hv : v ∈ (e : Sym2 (ℤ × ℤ))) :
    v ∈ rectPrimalVertices n := by
  rcases he with ⟨x, y, hx0, hxn, hy0, hyn, rfl⟩ | ⟨x, y, hx1, hxn, hy0, hyn, rfl⟩ <;>
    simp only [coe_horizGridEdge, coe_vertGridEdge, Sym2.mem_iff] at hv <;>
    rcases hv with rfl | rfl <;> simp only [mem_rectPrimalVertices] <;> omega

/-- Dual rectangle vertex set $[0, n - 1] \times [-1, n - 1] \subseteq \mathbb{Z}^2$. -/
def rectDualVertices (n : ℕ) : Set (ℤ × ℤ) :=
  {v | 0 ≤ v.1 ∧ v.1 < (n : ℤ) ∧ -1 ≤ v.2 ∧ v.2 < (n : ℤ)}

/-- Definitional expansion of `rectDualVertices`. -/
theorem rectDualVertices_def (n : ℕ) :
    rectDualVertices n = {v | 0 ≤ v.1 ∧ v.1 < (n : ℤ) ∧ -1 ≤ v.2 ∧ v.2 < (n : ℤ)} := rfl

/-- Membership characterization of `rectDualVertices n`. -/
@[simp, grind =]
theorem mem_rectDualVertices {n : ℕ} {v : ℤ × ℤ} :
    v ∈ rectDualVertices n ↔ 0 ≤ v.1 ∧ v.1 < (n : ℤ) ∧ -1 ≤ v.2 ∧ v.2 < (n : ℤ) := Iff.rfl

/-- The dual rectangle vertex set `rectDualVertices n` is finite. -/
theorem finite_rectDualVertices (n : ℕ) : (rectDualVertices n).Finite :=
  ((Finset.Ico (0 : ℤ) (n : ℤ) ×ˢ Finset.Ico (-1 : ℤ) (n : ℤ)).finite_toSet).subset fun _ hv ↦ by
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico]
    exact ⟨⟨hv.1, hv.2.1⟩, ⟨hv.2.2.1, hv.2.2.2⟩⟩

/-- Dual rectangle edge set $E_n^{\mathrm{dual}} = (E_n^{\mathrm{primal}})^* \subseteq
E(\mathbb{Z}^2)$. -/
noncomputable def rectDualEdges (n : ℕ) : Set gridGraphZ2.edgeSet :=
  planarDualEdgeEquiv '' rectPrimalEdges n

/-- Definitional expansion of `rectDualEdges`. -/
theorem rectDualEdges_def (n : ℕ) :
    rectDualEdges n = planarDualEdgeEquiv '' rectPrimalEdges n := rfl

/-- Explicit coordinate characterization of `rectDualEdges n` into vertical and horizontal dual
edges. -/
theorem mem_rectDualEdges_iff {n : ℕ} {e : gridGraphZ2.edgeSet} :
    e ∈ rectDualEdges n ↔
      (∃ a b : ℤ, 0 ≤ a ∧ a < (n : ℤ) ∧ -1 ≤ b ∧ b < (n : ℤ) - 1 ∧ e = vertGridEdge a b) ∨
        (∃ a b : ℤ, 0 ≤ a ∧ a < (n : ℤ) - 1 ∧ 0 ≤ b ∧ b < (n : ℤ) - 1 ∧
          e = horizGridEdge a b) := by
  simp only [rectDualEdges_def, Set.mem_image, mem_rectPrimalEdges]
  constructor
  · rintro ⟨e₀, ⟨x, y, hx0, hxn, hy0, hyn, rfl⟩ | ⟨x, y, hx1, hxn, hy0, hyn, rfl⟩, rfl⟩
    exacts [Or.inl ⟨x, y - 1, hx0, hxn, by omega, by omega, planarDualEdgeEquiv_horizGridEdge x y⟩,
      Or.inr ⟨x - 1, y, by omega, by omega, hy0, hyn, planarDualEdgeEquiv_vertGridEdge x y⟩]
  · rintro (⟨a, b, ha0, han, hb0, hbn, rfl⟩ | ⟨a, b, ha0, han, hb0, hbn, rfl⟩)
    exacts [⟨horizGridEdge a (b + 1), Or.inl ⟨a, b + 1, ha0, han, by omega, by omega, rfl⟩,
        by simp⟩,
      ⟨vertGridEdge (a + 1) b, Or.inr ⟨a + 1, b, by omega, by omega, hb0, hbn, rfl⟩, by simp⟩]

/-- Characterization of vertical grid edges belonging to `rectDualEdges n`. -/
@[simp]
theorem vertGridEdge_mem_rectDualEdges {n : ℕ} {a b : ℤ} :
    vertGridEdge a b ∈ rectDualEdges n ↔ 0 ≤ a ∧ a < (n : ℤ) ∧ -1 ≤ b ∧ b < (n : ℤ) - 1 := by
  rw [mem_rectDualEdges_iff]
  simp only [vertGridEdge_inj, Ne.symm (horizGridEdge_ne_vertGridEdge _ _ _ _), and_false,
    exists_false, or_false]
  exact ⟨fun ⟨_, _, h1, h2, h3, h4, rfl, rfl⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨a, b, h1, h2, h3, h4, rfl, rfl⟩⟩

/-- Characterization of horizontal grid edges belonging to `rectDualEdges n`. -/
@[simp]
theorem horizGridEdge_mem_rectDualEdges {n : ℕ} {a b : ℤ} :
    horizGridEdge a b ∈ rectDualEdges n ↔ 0 ≤ a ∧ a < (n : ℤ) - 1 ∧ 0 ≤ b ∧ b < (n : ℤ) - 1 := by
  rw [mem_rectDualEdges_iff]
  simp only [horizGridEdge_inj, horizGridEdge_ne_vertGridEdge, and_false, exists_false, false_or]
  exact ⟨fun ⟨_, _, h1, h2, h3, h4, rfl, rfl⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨a, b, h1, h2, h3, h4, rfl, rfl⟩⟩

/-- Every endpoint of an edge in `rectDualEdges n` belongs to `rectDualVertices n`. -/
theorem mem_rectDualVertices_of_mem_rectDualEdges {n : ℕ} {e : gridGraphZ2.edgeSet}
    (he : e ∈ rectDualEdges n) {v : ℤ × ℤ} (hv : v ∈ (e : Sym2 (ℤ × ℤ))) :
    v ∈ rectDualVertices n := by
  rw [mem_rectDualEdges_iff] at he
  rcases he with ⟨a, b, ha0, han, hb0, hbn, rfl⟩ | ⟨a, b, ha0, han, hb0, hbn, rfl⟩ <;>
    simp only [coe_vertGridEdge, coe_horizGridEdge, Sym2.mem_iff] at hv <;>
    rcases hv with rfl | rfl <;> simp only [mem_rectDualVertices] <;> omega

/-- Primal left–right open crossing event $\mathcal{H}_n$ of the $n \times (n - 1)$ rectangle:
existence of an $\omega$-open walk from $\{0\} \times [0, n - 1]$ to $\{n\} \times [0, n - 1]$
using only edges in `rectPrimalEdges n`. -/
def rectLRCrossing (n : ℕ) : Set (gridGraphZ2.edgeSet → Bool) :=
  {ω | ∃ y₁ y₂ : ℤ, 0 ≤ y₁ ∧ y₁ < (n : ℤ) ∧ 0 ≤ y₂ ∧ y₂ < (n : ℤ) ∧
    ∃ w : (gridGraphZ2.bondOpenGraph ω).Walk (0, y₁) ((n : ℤ), y₂),
      ∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectPrimalEdges n}

/-- Definitional expansion of `rectLRCrossing`. -/
theorem rectLRCrossing_def (n : ℕ) :
    rectLRCrossing n =
      {ω | ∃ y₁ y₂ : ℤ, 0 ≤ y₁ ∧ y₁ < (n : ℤ) ∧ 0 ≤ y₂ ∧ y₂ < (n : ℤ) ∧
        ∃ w : (gridGraphZ2.bondOpenGraph ω).Walk (0, y₁) ((n : ℤ), y₂),
          ∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectPrimalEdges n} := rfl

/-- Membership characterization of `rectLRCrossing n`. -/
@[simp, grind =]
theorem mem_rectLRCrossing {n : ℕ} {ω : gridGraphZ2.edgeSet → Bool} :
    ω ∈ rectLRCrossing n ↔
      ∃ y₁ y₂ : ℤ, 0 ≤ y₁ ∧ y₁ < (n : ℤ) ∧ 0 ≤ y₂ ∧ y₂ < (n : ℤ) ∧
        ∃ w : (gridGraphZ2.bondOpenGraph ω).Walk (0, y₁) ((n : ℤ), y₂),
          ∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectPrimalEdges n := Iff.rfl

/-- Dual bottom–top open crossing event $\mathcal{V}_n^*$ of the dual rectangle: existence of an
$\omega$-open walk from $[0, n - 1] \times \{-1\}$ to $[0, n - 1] \times \{n - 1\}$ using only
edges in `rectDualEdges n`. -/
noncomputable def rectDualTBCrossing (n : ℕ) : Set (gridGraphZ2.edgeSet → Bool) :=
  {ω | ∃ x₁ x₂ : ℤ, 0 ≤ x₁ ∧ x₁ < (n : ℤ) ∧ 0 ≤ x₂ ∧ x₂ < (n : ℤ) ∧
    ∃ w : (gridGraphZ2.bondOpenGraph ω).Walk (x₁, -1) (x₂, (n : ℤ) - 1),
      ∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectDualEdges n}

/-- Definitional expansion of `rectDualTBCrossing`. -/
theorem rectDualTBCrossing_def (n : ℕ) :
    rectDualTBCrossing n =
      {ω | ∃ x₁ x₂ : ℤ, 0 ≤ x₁ ∧ x₁ < (n : ℤ) ∧ 0 ≤ x₂ ∧ x₂ < (n : ℤ) ∧
        ∃ w : (gridGraphZ2.bondOpenGraph ω).Walk (x₁, -1) (x₂, (n : ℤ) - 1),
          ∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectDualEdges n} := rfl

/-- Membership characterization of `rectDualTBCrossing n`. -/
@[simp, grind =]
theorem mem_rectDualTBCrossing {n : ℕ} {ω : gridGraphZ2.edgeSet → Bool} :
    ω ∈ rectDualTBCrossing n ↔
      ∃ x₁ x₂ : ℤ, 0 ≤ x₁ ∧ x₁ < (n : ℤ) ∧ 0 ≤ x₂ ∧ x₂ < (n : ℤ) ∧
        ∃ w : (gridGraphZ2.bondOpenGraph ω).Walk (x₁, -1) (x₂, (n : ℤ) - 1),
          ∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectDualEdges n := Iff.rfl

private def edgeRestrictedOpenGraph (ω : gridGraphZ2.edgeSet → Bool)
    (E : Set gridGraphZ2.edgeSet) : SimpleGraph (ℤ × ℤ) where
  Adj u v :=
    ∃ h : gridGraphZ2.Adj u v,
      ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr h⟩ ∈ E ∧
        ω ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr h⟩ = true
  symm := ⟨fun _ _ ⟨h, hE, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hE,
    by simpa only [Sym2.eq_swap] using hω⟩⟩
  loopless := ⟨fun v ⟨h, _, _⟩ ↦ gridGraphZ2.loopless.irrefl v h⟩

private lemma edgeRestrictedOpenGraph_le_bondOpenGraph (ω : gridGraphZ2.edgeSet → Bool)
    (E : Set gridGraphZ2.edgeSet) :
    edgeRestrictedOpenGraph ω E ≤ gridGraphZ2.bondOpenGraph ω :=
  fun _ _ ⟨h, _, hω⟩ ↦ ⟨h, hω⟩

private lemma reachable_edgeRestrictedOpenGraph_of_walk {ω : gridGraphZ2.edgeSet → Bool}
    {E : Set gridGraphZ2.edgeSet} :
    ∀ {u v : ℤ × ℤ} (w : (gridGraphZ2.bondOpenGraph ω).Walk u v),
      (∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ E) →
        (edgeRestrictedOpenGraph ω E).Reachable u v
  | _, _, .nil, _ => Reachable.refl _
  | _, _, .cons ⟨hgrid, hω⟩ tail, hw =>
    let ⟨_, hE⟩ := hw s(_, _) (List.mem_cons_self ..)
    (show (edgeRestrictedOpenGraph ω E).Adj _ _ from ⟨hgrid, hE, hω⟩).reachable.trans
      (reachable_edgeRestrictedOpenGraph_of_walk tail fun e he' ↦
        hw e (List.mem_cons_of_mem _ he'))

private lemma walk_edges_mem_of_edgeRestrictedOpenGraph {ω : gridGraphZ2.edgeSet → Bool}
    {E : Set gridGraphZ2.edgeSet} :
    ∀ {u v : ℤ × ℤ} (w : (edgeRestrictedOpenGraph ω E).Walk u v),
      ∀ e ∈ (w.map (Hom.ofLE (edgeRestrictedOpenGraph_le_bondOpenGraph ω E))).edges,
        ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ E
  | _, _, .nil, _, he => by simp at he
  | u, _, @Walk.cons _ _ _ y _ hadj tail, e, he => by
    rcases hadj with ⟨hgrid, hE, hω⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨gridGraphZ2.mem_edgeSet.mpr hgrid, hE⟩
    · exact walk_edges_mem_of_edgeRestrictedOpenGraph tail e he'

private lemma reachable_edgeRestrictedOpenGraph_iff {ω : gridGraphZ2.edgeSet → Bool}
    {E : Set gridGraphZ2.edgeSet} {u v : ℤ × ℤ} :
    (edgeRestrictedOpenGraph ω E).Reachable u v ↔
      ∃ w : (gridGraphZ2.bondOpenGraph ω).Walk u v,
        ∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ E :=
  ⟨fun ⟨w⟩ ↦ ⟨w.map (Hom.ofLE (edgeRestrictedOpenGraph_le_bondOpenGraph ω E)),
    walk_edges_mem_of_edgeRestrictedOpenGraph w⟩,
   fun ⟨w, hw⟩ ↦ reachable_edgeRestrictedOpenGraph_of_walk w hw⟩

private lemma measurableSet_reachable_edgeRestrictedOpenGraph (E : Set gridGraphZ2.edgeSet)
    (u v : ℤ × ℤ) :
    MeasurableSet {ω : gridGraphZ2.edgeSet → Bool |
      (edgeRestrictedOpenGraph ω E).Reachable u v} := by
  let H : SimpleGraph (ℤ × ℤ) := SimpleGraph.fromEdgeSet (Subtype.val '' E)
  have hH_edge : H.edgeSet = Subtype.val '' E := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun _ ⟨e', _, he'⟩ hd ↦
      gridGraphZ2.not_isDiag_of_mem_edgeSet (he' ▸ e'.property) hd
  have hsub : H.edgeSet ⊆ gridGraphZ2.edgeSet := by
      rw [hH_edge]; rintro _ ⟨e', _, rfl⟩; exact e'.property
  let restrictCfg : (gridGraphZ2.edgeSet → Bool) → (H.edgeSet → Bool) :=
    fun ω e ↦ ω ⟨e.val, hsub e.property⟩
  have hmeas : Measurable restrictCfg :=
    Measurable.of_eval fun (e : H.edgeSet) ↦
      measurable_pi_apply (⟨e.val, hsub e.property⟩ : gridGraphZ2.edgeSet)
  have hgraph : ∀ ω, H.bondOpenGraph (restrictCfg ω) = edgeRestrictedOpenGraph ω E := fun ω ↦ by
    ext x y; simp only [bondOpenGraph_adj, edgeRestrictedOpenGraph, restrictCfg]
    refine ⟨fun ⟨hadj, hω⟩ ↦ ?_, fun ⟨hgrid, hE, hω⟩ ↦
      ⟨H.mem_edgeSet.mp (hH_edge ▸ ⟨_, hE, rfl⟩), hω⟩⟩
    obtain ⟨e', he'E, he'val⟩ : s(x, y) ∈ Subtype.val '' E := hH_edge ▸ H.mem_edgeSet.mpr hadj
    have hgrid : gridGraphZ2.Adj x y := gridGraphZ2.mem_edgeSet.mp (he'val ▸ e'.property)
    exact ⟨hgrid, (Subtype.ext he'val.symm :
      (⟨s(x, y), gridGraphZ2.mem_edgeSet.mpr hgrid⟩ : gridGraphZ2.edgeSet) = e').symm ▸ he'E, hω⟩
  rw [show {ω | (edgeRestrictedOpenGraph ω E).Reachable u v} =
    restrictCfg ⁻¹' (H.bondConnEvent u v) by ext ω; simp [hgraph]]
  exact hmeas (H.measurableSet_bondConnEvent u v)

/-- For every $n \in \mathbb{N}$, the primal left–right crossing event `rectLRCrossing n` is
measurable. -/
theorem measurableSet_rectLRCrossing (n : ℕ) : MeasurableSet (rectLRCrossing n) := by
  rw [show rectLRCrossing n =
      ⋃ (y₁ : ℤ) (_ : 0 ≤ y₁ ∧ y₁ < (n : ℤ)) (y₂ : ℤ) (_ : 0 ≤ y₂ ∧ y₂ < (n : ℤ)),
        {ω | (edgeRestrictedOpenGraph ω (rectPrimalEdges n)).Reachable (0, y₁) ((n : ℤ), y₂)} by
    ext ω; simp only [mem_rectLRCrossing, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      reachable_edgeRestrictedOpenGraph_iff]
    exact ⟨fun ⟨y₁, y₂, h1, h2, h3, h4, hw⟩ ↦ ⟨y₁, ⟨h1, h2⟩, y₂, ⟨h3, h4⟩, hw⟩,
      fun ⟨y₁, ⟨h1, h2⟩, y₂, ⟨h3, h4⟩, hw⟩ ↦ ⟨y₁, y₂, h1, h2, h3, h4, hw⟩⟩]
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦
    measurableSet_reachable_edgeRestrictedOpenGraph _ _ _

/-- For every $n \in \mathbb{N}$, the dual bottom–top crossing event `rectDualTBCrossing n` is
measurable. -/
theorem measurableSet_rectDualTBCrossing (n : ℕ) : MeasurableSet (rectDualTBCrossing n) := by
  rw [show rectDualTBCrossing n =
      ⋃ (x₁ : ℤ) (_ : 0 ≤ x₁ ∧ x₁ < (n : ℤ)) (x₂ : ℤ) (_ : 0 ≤ x₂ ∧ x₂ < (n : ℤ)),
        {ω | (edgeRestrictedOpenGraph ω (rectDualEdges n)).Reachable
          (x₁, -1) (x₂, (n : ℤ) - 1)} by
    ext ω; simp only [mem_rectDualTBCrossing, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      reachable_edgeRestrictedOpenGraph_iff]
    exact ⟨fun ⟨x₁, x₂, h1, h2, h3, h4, hw⟩ ↦ ⟨x₁, ⟨h1, h2⟩, x₂, ⟨h3, h4⟩, hw⟩,
      fun ⟨x₁, ⟨h1, h2⟩, x₂, ⟨h3, h4⟩, hw⟩ ↦ ⟨x₁, x₂, h1, h2, h3, h4, hw⟩⟩]
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦
    measurableSet_reachable_edgeRestrictedOpenGraph _ _ _

end SelfDualRectangleGeometry

/-! ### Exact duality symmetry -/

section ExactDualitySymmetry

/-- Lattice automorphism $(a, b) \mapsto (b + 1, a)$ of `gridGraphZ2` mapping the dual rectangle
$[0, n - 1] \times [-1, n - 1]$ onto the primal rectangle $[0, n] \times [0, n - 1]$. -/
def rectDualIso : gridGraphZ2 ≃g gridGraphZ2 where
  toFun v := (v.2 + 1, v.1)
  invFun v := (v.2, v.1 - 1)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, gridGraphZ2_adj]; omega

/-- Definitional expansion of the underlying map of `rectDualIso`. -/
theorem rectDualIso_def : (rectDualIso : (ℤ × ℤ) → ℤ × ℤ) = fun v ↦ (v.2 + 1, v.1) := rfl

/-- Forward vertex action of `rectDualIso`: $(a, b) \mapsto (b + 1, a)$. -/
@[simp, grind =]
theorem rectDualIso_apply (v : ℤ × ℤ) : rectDualIso v = (v.2 + 1, v.1) := rfl

/-- Inverse vertex action of `rectDualIso`: $(x, y) \mapsto (y, x - 1)$. -/
@[simp, grind =]
theorem rectDualIso_symm_apply (v : ℤ × ℤ) : rectDualIso.symm v = (v.2, v.1 - 1) := rfl

/-- `rectDualIso` sends vertical grid edges $e_{\mathrm{v}}(a, b)$ to horizontal grid edges
$e_{\mathrm{h}}(b + 1, a)$. -/
@[simp, grind =]
theorem rectDualIso_mapEdgeSet_vertGridEdge (a b : ℤ) :
    rectDualIso.toHom.mapEdgeSet (vertGridEdge a b) = horizGridEdge (b + 1) a := by
  apply Subtype.ext
  change Sym2.map rectDualIso s((a, b), (a, b + 1)) = s((b + 1, a), (b + 1 + 1, a))
  rw [Sym2.map_mk]; simp

/-- `rectDualIso` sends horizontal grid edges $e_{\mathrm{h}}(a, b)$ to vertical grid edges
$e_{\mathrm{v}}(b + 1, a)$. -/
@[simp, grind =]
theorem rectDualIso_mapEdgeSet_horizGridEdge (a b : ℤ) :
    rectDualIso.toHom.mapEdgeSet (horizGridEdge a b) = vertGridEdge (b + 1) a := by
  apply Subtype.ext
  change Sym2.map rectDualIso s((a, b), (a + 1, b)) = s((b + 1, a), (b + 1, a + 1))
  rw [Sym2.map_mk]; simp

/-- `rectDualIso` maps `rectDualVertices n` bijectively onto `rectPrimalVertices n`. -/
theorem image_rectDualIso_rectDualVertices (n : ℕ) :
    rectDualIso '' rectDualVertices n = rectPrimalVertices n := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, mem_rectDualVertices, mem_rectPrimalVertices, rectDualIso_apply,
    Prod.mk.injEq]
  exact ⟨fun ⟨⟨a, b⟩, _, _, _⟩ ↦ by omega,
    fun ⟨hx0, hxn, hy0, hyn⟩ ↦ ⟨(y, x - 1), ⟨hy0, hyn, by omega, by omega⟩, by omega, rfl⟩⟩

/-- `rectDualIso` maps `rectDualEdges n` bijectively onto `rectPrimalEdges n`. -/
theorem image_rectDualIso_rectDualEdges (n : ℕ) :
    rectDualIso.toHom.mapEdgeSet '' rectDualEdges n = rectPrimalEdges n := by
  ext e
  simp only [Set.mem_image, mem_rectDualEdges_iff, mem_rectPrimalEdges]
  constructor
  · rintro ⟨e', ⟨a, b, ha0, han, hb0, hbn, rfl⟩ | ⟨a, b, ha0, han, hb0, hbn, rfl⟩, rfl⟩
    exacts [Or.inl ⟨b + 1, a, by omega, by omega, ha0, han,
        (rectDualIso_mapEdgeSet_vertGridEdge a b).symm⟩,
      Or.inr ⟨b + 1, a, by omega, by omega, ha0, han,
        (rectDualIso_mapEdgeSet_horizGridEdge a b).symm⟩]
  · rintro (⟨x, y, hx0, hxn, hy0, hyn, rfl⟩ | ⟨x, y, hx1, hxn, hy0, hyn, rfl⟩)
    exacts [⟨vertGridEdge y (x - 1), Or.inl ⟨y, x - 1, hy0, hyn, by omega, by omega, rfl⟩, by simp⟩,
      ⟨horizGridEdge y (x - 1), Or.inr ⟨y, x - 1, hy0, hyn, by omega, by omega, rfl⟩, by simp⟩]

/-- `rectDualIso` maps the bottom boundary vertex $(x, -1)$ to the left boundary vertex $(0, x)$. -/
theorem rectDualIso_bottom_eq_left (x : ℤ) : rectDualIso (x, -1) = (0, x) := by simp

/-- `rectDualIso` maps the top boundary vertex $(x, n - 1)$ to the right boundary vertex $(n, x)$.
-/
theorem rectDualIso_top_eq_right (n : ℕ) (x : ℤ) :
    rectDualIso (x, (n : ℤ) - 1) = ((n : ℤ), x) := by simp

/-- `rectDualIso` maps the dual bottom side $\{(x, -1) \mid 0 \le x < n\}$ onto the primal left
side $\{(0, y) \mid 0 \le y < n\}$. -/
theorem image_rectDualIso_bottom (n : ℕ) :
    rectDualIso '' {v : ℤ × ℤ | ∃ x : ℤ, 0 ≤ x ∧ x < (n : ℤ) ∧ v = (x, -1)} =
      {v : ℤ × ℤ | ∃ y : ℤ, 0 ≤ y ∧ y < (n : ℤ) ∧ v = (0, y)} := by
  ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨x, hx0, hxn, rfl⟩, h⟩ ↦ ⟨x, hx0, hxn, by simp at h; omega⟩,
    fun ⟨y, hy0, hyn, h⟩ ↦ ⟨(y, -1), ⟨y, hy0, hyn, rfl⟩, by simp; omega⟩⟩

/-- `rectDualIso` maps the dual top side $\{(x, n - 1) \mid 0 \le x < n\}$ onto the primal right
side $\{(n, y) \mid 0 \le y < n\}$. -/
theorem image_rectDualIso_top (n : ℕ) :
    rectDualIso '' {v : ℤ × ℤ | ∃ x : ℤ, 0 ≤ x ∧ x < (n : ℤ) ∧ v = (x, (n : ℤ) - 1)} =
      {v : ℤ × ℤ | ∃ y : ℤ, 0 ≤ y ∧ y < (n : ℤ) ∧ v = ((n : ℤ), y)} := by
  ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨x, hx0, hxn, rfl⟩, h⟩ ↦ ⟨x, hx0, hxn, by simp at h; omega⟩,
    fun ⟨y, hy0, hyn, h⟩ ↦ ⟨(y, (n : ℤ) - 1), ⟨y, hy0, hyn, rfl⟩, by simp; omega⟩⟩

private lemma bondMeasure_real_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : unitInterval) {A : Set (G.edgeSet → Bool)} {B : Set (H.edgeSet → Bool)}
    (hA : MeasurableSet A)
    (hpre : (fun η : H.edgeSet → Bool ↦ fun a : G.edgeSet ↦ η (e.toHom.mapEdgeSet a)) ⁻¹' A = B) :
    (H.bondMeasure p).real B = (G.bondMeasure p).real A := by
  let pullCfg : (H.edgeSet → Bool) → (G.edgeSet → Bool) := fun η a ↦ η (e.toHom.mapEdgeSet a)
  have hmeas : Measurable pullCfg :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (e.toHom.mapEdgeSet a)
  have hmap : (H.bondMeasure p).map pullCfg = G.bondMeasure p := by
    rw [SimpleGraph.bondMeasure_def, SimpleGraph.bondMeasure_def]
    exact SimpleGraph.map_precomp_bernoulliHomMeasure
      (SimpleGraph.Hom.mapEdgeSet.injective e.toHom e.injective) p
  rw [← hpre, ← map_measureReal_apply hmeas hA, hmap]

private lemma reachable_bondOpenGraph_pullCfg_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (η : H.edgeSet → Bool) (u v : V) :
    (G.bondOpenGraph (fun a ↦ η (e.toHom.mapEdgeSet a))).Reachable u v ↔
      (H.bondOpenGraph η).Reachable (e u) (e v) := by
  let iso : G.bondOpenGraph (fun a ↦ η (e.toHom.mapEdgeSet a)) ≃g H.bondOpenGraph η :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {_ _} ↦
        ⟨fun ⟨h, hη⟩ ↦ ⟨e.map_rel_iff.mp h, hη⟩, fun ⟨h, hη⟩ ↦ ⟨e.map_rel_iff.mpr h, hη⟩⟩ }
  exact iso.reachable_iff.symm

/-- **Exact duality symmetry of crossing probabilities**: for every $n \in \mathbb{N}$ and
$p \in [0, 1]$, the dual bottom–top crossing probability equals the primal left–right crossing
probability. -/
theorem bondMeasure_real_rectDualTBCrossing_eq (n : ℕ) (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).real (rectDualTBCrossing n) =
      (gridGraphZ2.bondMeasure p).real (rectLRCrossing n) := by
  symm
  refine bondMeasure_real_eq_of_iso rectDualIso p (measurableSet_rectDualTBCrossing n) ?_
  ext ω
  simp only [Set.mem_preimage, mem_rectDualTBCrossing, mem_rectLRCrossing,
    ← reachable_edgeRestrictedOpenGraph_iff]
  have hreach : ∀ x₁ x₂ : ℤ,
      (edgeRestrictedOpenGraph (fun a ↦ ω (rectDualIso.toHom.mapEdgeSet a))
        (rectDualEdges n)).Reachable (x₁, -1) (x₂, (n : ℤ) - 1) ↔
      (edgeRestrictedOpenGraph ω (rectPrimalEdges n)).Reachable (0, x₁) ((n : ℤ), x₂) := by
    intro x₁ x₂
    let iso :
        edgeRestrictedOpenGraph (fun a ↦ ω (rectDualIso.toHom.mapEdgeSet a)) (rectDualEdges n) ≃g
          edgeRestrictedOpenGraph ω (rectPrimalEdges n) :=
      { toEquiv := rectDualIso.toEquiv
        map_rel_iff' := fun {u v} ↦ by
          simp only [edgeRestrictedOpenGraph, RelIso.coe_fn_toEquiv]
          have hinj := SimpleGraph.Hom.mapEdgeSet.injective rectDualIso.toHom rectDualIso.injective
          refine ⟨fun ⟨h, hE, hω⟩ ↦ ?_, fun ⟨h', hE', hω'⟩ ↦ ?_⟩
          · have h' : gridGraphZ2.Adj u v := rectDualIso.map_rel_iff.mp h
            have hmap : rectDualIso.toHom.mapEdgeSet ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr h'⟩ =
                ⟨s(rectDualIso u, rectDualIso v), gridGraphZ2.mem_edgeSet.mpr h⟩ := rfl
            obtain ⟨e', he'D, he'eq⟩ := image_rectDualIso_rectDualEdges n ▸ hE
            exact ⟨h', hinj (he'eq.trans hmap.symm) ▸ he'D, by simpa only [hmap] using hω⟩
          · have h : gridGraphZ2.Adj (rectDualIso u) (rectDualIso v) :=
              rectDualIso.map_rel_iff.mpr h'
            have hmap : rectDualIso.toHom.mapEdgeSet ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr h'⟩ =
                ⟨s(rectDualIso u, rectDualIso v), gridGraphZ2.mem_edgeSet.mpr h⟩ := rfl
            exact ⟨h, image_rectDualIso_rectDualEdges n ▸ ⟨_, hE', hmap⟩,
              by simpa only [hmap] using hω'⟩ }
    rw [← rectDualIso_bottom_eq_left x₁, ← rectDualIso_top_eq_right n x₂]
    exact iso.reachable_iff.symm
  simp_rw [hreach]

/-- Under $\mathbb{P}_{\mathbb{Z}^2, p}^{\mathrm{bond}}$, the probability that the dual
configuration $\omega^*$ has a dual bottom–top crossing equals the primal left–right crossing
probability at the complementary parameter $1 - p$. -/
theorem bondMeasure_real_preimage_planarDualConfigEquiv_rectDualTBCrossing
    (n : ℕ) (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).real (planarDualConfigEquiv ⁻¹' rectDualTBCrossing n) =
      (gridGraphZ2.bondMeasure (unitInterval.symm p)).real (rectLRCrossing n) := by
  rw [← map_measureReal_apply planarDualConfigEquiv.measurable
      (measurableSet_rectDualTBCrossing n),
    SimpleGraph.bondMeasure_def, map_planarDualConfigEquiv_bernoulliHomMeasure,
    ← SimpleGraph.bondMeasure_def, bondMeasure_real_rectDualTBCrossing_eq]

/-- At the self-dual parameter $p = 1 / 2$, the dual bottom–top crossing event and the primal
left–right crossing event have identical probability. -/
theorem bondMeasure_real_preimage_planarDualConfigEquiv_rectDualTBCrossing_half (n : ℕ) :
    (gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩).real
        (planarDualConfigEquiv ⁻¹' rectDualTBCrossing n) =
      (gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩).real (rectLRCrossing n) := by
  rw [bondMeasure_real_preimage_planarDualConfigEquiv_rectDualTBCrossing]
  congr 2; apply Subtype.ext; change 1 - (1 / 2 : ℝ) = 1 / 2; norm_num

end ExactDualitySymmetry

/-! ### Elementary handshaking parity proof of exact complementarity -/

section ExactComplementarity

private lemma even_sum_degree_of_adj_closed {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {C : Finset W}
    (hclosed : ∀ u ∈ C, ∀ v : W, H.Adj u v → v ∈ C) :
    Even (∑ v ∈ C, H.degree v) := by
  classical
  let H_C : SimpleGraph {x : W // x ∈ C} := H.induce (C : Set W)
  have hdeg : ∀ u : {x : W // x ∈ C}, H_C.degree u = H.degree u.val := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun (w : {x : W // x ∈ C}) _ ↦ w.val)
      (fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
        ⟨⟨w, hclosed u.val u.property w ((SimpleGraph.mem_neighborFinset H u.val w).mp hw)⟩,
          by rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw, rfl⟩
  rw [← Finset.sum_coe_sort C (fun v ↦ H.degree v),
    Finset.sum_congr rfl fun u _ ↦ (hdeg u).symm, H_C.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private lemma sum_range_mod_two_telescope (g f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ k < m, g k % 2 = (f k + f (k + 1)) % 2) →
      (∑ k ∈ Finset.range m, g k) % 2 = (f 0 + f m) % 2
  | 0, _ => by simp; omega
  | m + 1, h => by
    rw [Finset.sum_range_succ, Nat.add_mod,
      sum_range_mod_two_telescope g f m fun k hk ↦ h k (Nat.lt_succ_of_lt hk),
      h m (Nat.lt_succ_self m)]; omega

private lemma mem_primalEdgeBoundary_iff_mem_xor (S : Set (ℤ × ℤ)) {e : gridGraphZ2.edgeSet}
    {u w : ℤ × ℤ} (he : (e : Sym2 (ℤ × ℤ)) = s(u, w)) :
    e ∈ primalEdgeBoundary S ↔ (u ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ u ∉ S) := by
  simp only [mem_primalEdgeBoundary, he, Sym2.eq_iff]
  exact ⟨fun ⟨_, _, h, ha, hb⟩ ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨ha, hb⟩)
      fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨ha, hb⟩,
    fun h ↦ h.elim (fun ⟨hu, hw⟩ ↦ ⟨u, w, Or.inl ⟨rfl, rfl⟩, hu, hw⟩)
      fun ⟨hw, hu⟩ ↦ ⟨w, u, Or.inr ⟨rfl, rfl⟩, hw, hu⟩⟩

private lemma mem_dualBoundary_planarDualEdgeEquiv_iff (S : Set (ℤ × ℤ))
    (e₀ : gridGraphZ2.edgeSet) :
    (planarDualEdgeEquiv e₀ : Sym2 (ℤ × ℤ)) ∈ dualBoundary S ↔ e₀ ∈ primalEdgeBoundary S := by
  simp only [mem_dualBoundary]
  exact ⟨fun ⟨_, he₁, heq⟩ ↦ (Subtype.val_injective.comp planarDualEdgeEquiv.injective heq) ▸ he₁,
    fun h ↦ ⟨e₀, h, rfl⟩⟩

private lemma mem_rectPrimalVertices_of_walk_edges {n : ℕ} {ω : gridGraphZ2.edgeSet → Bool} :
    ∀ {a b : ℤ × ℤ}, (edgeRestrictedOpenGraph ω (rectPrimalEdges n)).Walk a b →
      a ∈ rectPrimalVertices n → b ∈ rectPrimalVertices n
  | _, _, .nil, ha => ha
  | x, _, .cons ⟨_, hE, _⟩ tail, _ =>
    mem_rectPrimalVertices_of_walk_edges tail
      (mem_rectPrimalVertices_of_mem_rectPrimalEdges hE (Sym2.mem_mk_right x _))

private lemma dualBoundary_inter_rectDualEdges_eq_at_interior {n : ℕ} {S : Set (ℤ × ℤ)}
    (hS_fin : S.Finite) (hL_sub : ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → (0, y) ∈ S)
    (hR_disj : ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → ((n : ℤ), y) ∉ S)
    {a b : ℤ} (ha0 : 0 ≤ a) (han : a < (n : ℤ)) (hb0 : 0 ≤ b) (hbn : b < (n : ℤ) - 1) :
    {d ∈ dualBoundary S ∩ (Subtype.val '' rectDualEdges n) | (a, b) ∈ d} =
      {d ∈ dualBoundary S | (a, b) ∈ d} := by
  ext d; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine ⟨fun ⟨⟨hdB, _⟩, hab⟩ ↦ ⟨hdB, hab⟩, fun ⟨hdB, hab⟩ ↦ ⟨⟨hdB, ?_⟩, hab⟩⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hab
  have hgrid : gridGraphZ2.Adj (a, b) w :=
    gridGraphZ2.mem_edgeSet.mp ((isEvenDegreeEdgeSet_dualBoundary hS_fin).1 hdB)
  rw [← mem_gridNeighbors, mem_gridNeighbors_iff] at hgrid
  rcases hgrid with rfl | rfl | rfl | rfl
  · by_cases ha : a < (n : ℤ) - 1
    · exact ⟨horizGridEdge a b, horizGridEdge_mem_rectDualEdges.mpr ⟨ha0, ha, hb0, hbn⟩, rfl⟩
    · exfalso
      have hd_eq : s((a, b), (a + 1, b)) =
          (planarDualEdgeEquiv (vertGridEdge (n : ℤ) b) : Sym2 (ℤ × ℤ)) := by
        rw [planarDualEdgeEquiv_vertGridEdge, coe_horizGridEdge, show a = (n : ℤ) - 1 by omega]
      rw [hd_eq, mem_dualBoundary_planarDualEdgeEquiv_iff,
        mem_primalEdgeBoundary_iff_mem_xor S (coe_vertGridEdge (n : ℤ) b)] at hdB
      exact hdB.elim (fun ⟨h1, _⟩ ↦ hR_disj b hb0 (by omega) h1)
        fun ⟨h2, _⟩ ↦ hR_disj (b + 1) (by omega) (by omega) h2
  · by_cases ha : 1 ≤ a
    · exact ⟨horizGridEdge (a - 1) b,
        horizGridEdge_mem_rectDualEdges.mpr ⟨by omega, by omega, hb0, hbn⟩,
        by rw [coe_horizGridEdge, Sym2.eq_swap]; simp⟩
    · exfalso
      have hd_eq : s((a, b), (a - 1, b)) =
          (planarDualEdgeEquiv (vertGridEdge 0 b) : Sym2 (ℤ × ℤ)) := by
        rw [planarDualEdgeEquiv_vertGridEdge, coe_horizGridEdge, show a = 0 by omega, Sym2.eq_swap]
        simp
      rw [hd_eq, mem_dualBoundary_planarDualEdgeEquiv_iff,
        mem_primalEdgeBoundary_iff_mem_xor S (coe_vertGridEdge 0 b)] at hdB
      exact hdB.elim (fun ⟨_, h2⟩ ↦ h2 (hL_sub (b + 1) (by omega) (by omega)))
        fun ⟨_, h1⟩ ↦ h1 (hL_sub b hb0 (by omega))
  · exact ⟨vertGridEdge a b, vertGridEdge_mem_rectDualEdges.mpr ⟨ha0, han, by omega, hbn⟩, rfl⟩
  · exact ⟨vertGridEdge a (b - 1),
      vertGridEdge_mem_rectDualEdges.mpr ⟨ha0, han, by omega, by omega⟩,
      by rw [coe_vertGridEdge, Sym2.eq_swap]; simp⟩

private lemma ncard_dualBoundary_inter_rectDualEdges_bottom_mod_two {n : ℕ} (S : Set (ℤ × ℤ))
    {k : ℕ} (hk : k < n) :
    {d ∈ dualBoundary S ∩ (Subtype.val '' rectDualEdges n) | ((k : ℤ), -1) ∈ d}.ncard % 2 =
      (S.indicator (1 : (ℤ × ℤ) → ℕ) ((k : ℤ), 0) +
        S.indicator (1 : (ℤ × ℤ) → ℕ) (((k + 1 : ℕ) : ℤ), 0)) % 2 := by
  classical
  let F : Set (Sym2 (ℤ × ℤ)) := dualBoundary S ∩ (Subtype.val '' rectDualEdges n)
  let e_k : Sym2 (ℤ × ℤ) := (vertGridEdge (k : ℤ) (-1) : Sym2 (ℤ × ℤ))
  have hsub_sing : {d ∈ F | ((k : ℤ), -1) ∈ d} ⊆ {e_k} := by
    rintro d ⟨⟨_, ⟨e', he'D, rfl⟩⟩, hmem⟩
    rw [mem_rectDualEdges_iff] at he'D
    rcases he'D with ⟨a, b, _, _, hb0, _, rfl⟩ | ⟨a, b, _, _, hb0, _, rfl⟩
    · simp only [coe_vertGridEdge, Sym2.mem_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, _⟩; exacts [Set.mem_singleton _, by omega]
    · simp only [coe_horizGridEdge, Sym2.mem_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hek_iff : e_k ∈ {d ∈ F | ((k : ℤ), -1) ∈ d} ↔
      horizGridEdge (k : ℤ) 0 ∈ primalEdgeBoundary S := by
    have hek_in_D : e_k ∈ Subtype.val '' rectDualEdges n := ⟨vertGridEdge (k : ℤ) (-1),
      vertGridEdge_mem_rectDualEdges.mpr ⟨by omega, by omega, le_rfl, by omega⟩, rfl⟩
    have hmem_ek : ((k : ℤ), -1) ∈ e_k := Sym2.mem_mk_left _ _
    simp only [Set.mem_ofPred_eq, F, Set.mem_inter_iff, hek_in_D, hmem_ek, and_true]
    rw [show e_k = (planarDualEdgeEquiv (horizGridEdge (k : ℤ) 0) : Sym2 (ℤ × ℤ)) by simp [e_k],
      mem_dualBoundary_planarDualEdgeEquiv_iff]
  have hcard_ek : {d ∈ F | ((k : ℤ), -1) ∈ d}.ncard =
      if horizGridEdge (k : ℤ) 0 ∈ primalEdgeBoundary S then 1 else 0 := by
    by_cases h : horizGridEdge (k : ℤ) 0 ∈ primalEdgeBoundary S
    · rw [Set.Subset.antisymm hsub_sing (Set.singleton_subset_iff.mpr (hek_iff.mpr h))]; simp [h]
    · rw [Set.eq_empty_of_forall_notMem fun d hd ↦
        h (hek_iff.mp ((Set.mem_singleton_iff.mp (hsub_sing hd)) ▸ hd))]; simp [h]
  rw [show {d ∈ dualBoundary S ∩ (Subtype.val '' rectDualEdges n) | ((k : ℤ), -1) ∈ d} =
    {d ∈ F | ((k : ℤ), -1) ∈ d} from rfl, hcard_ek]
  have hxor := mem_primalEdgeBoundary_iff_mem_xor S (coe_horizGridEdge (k : ℤ) 0)
  rw [show (((k + 1 : ℕ) : ℤ), (0 : ℤ)) = ((k : ℤ) + 1, (0 : ℤ)) by push_cast; rfl]
  by_cases h1 : ((k : ℤ), (0 : ℤ)) ∈ S <;> by_cases h2 : ((k : ℤ) + 1, (0 : ℤ)) ∈ S <;>
    simp [hxor, h1, h2]

/-- **Elementary primal–dual crossing complementarity**: for every $n \ge 1$ and every bond
configuration $\omega : E(\mathbb{Z}^2) \to \mathrm{Bool}$, either $\omega$ has a primal
left–right crossing of the $n \times (n - 1)$ rectangle or $\omega^*$ has a dual bottom–top
crossing. -/
theorem rectLRCrossing_or_planarDualConfigEquiv_rectDualTBCrossing {n : ℕ} (hn : 1 ≤ n)
    (ω : gridGraphZ2.edgeSet → Bool) :
    ω ∈ rectLRCrossing n ∨ planarDualConfigEquiv ω ∈ rectDualTBCrossing n := by
  classical
  by_cases hLR : ω ∈ rectLRCrossing n
  · exact Or.inl hLR
  · right
    let G_P : SimpleGraph (ℤ × ℤ) := edgeRestrictedOpenGraph ω (rectPrimalEdges n)
    let S : Set (ℤ × ℤ) := {v | ∃ y : ℤ, 0 ≤ y ∧ y < (n : ℤ) ∧ G_P.Reachable (0, y) v}
    have hL_sub : ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → (0, y) ∈ S :=
      fun y hy0 hyn ↦ ⟨y, hy0, hyn, Reachable.refl _⟩
    have hR_disj : ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → ((n : ℤ), y) ∉ S :=
      fun y hy0 hyn ⟨y₁, h1, h2, hr⟩ ↦
        hLR ⟨y₁, y, h1, h2, hy0, hyn, reachable_edgeRestrictedOpenGraph_iff.mp hr⟩
    have hS_fin : S.Finite := (finite_rectPrimalVertices n).subset fun _ ⟨_, hy0, hyn, ⟨w⟩⟩ ↦
      mem_rectPrimalVertices_of_walk_edges w ⟨le_rfl, by omega, hy0, hyn⟩
    have hS_closed : ∀ e ∈ rectPrimalEdges n, e ∈ primalEdgeBoundary S → ω e = false := by
      intro e heR heB
      obtain ⟨u, w, heuw, ⟨y, hy0, hyn, hreach⟩, hw⟩ := mem_primalEdgeBoundary.mp heB
      have hgrid : gridGraphZ2.Adj u w := gridGraphZ2.mem_edgeSet.mp (heuw ▸ e.property)
      cases hω : ω e; · rfl
      · have he_eq : (⟨s(u, w), gridGraphZ2.mem_edgeSet.mpr hgrid⟩ : gridGraphZ2.edgeSet) = e :=
          Subtype.ext heuw.symm
        have hadj : G_P.Adj u w := ⟨hgrid, he_eq ▸ heR, he_eq ▸ hω⟩
        exact (hw ⟨y, hy0, hyn, hreach.trans hadj.reachable⟩).elim
    let F : Set (Sym2 (ℤ × ℤ)) := dualBoundary S ∩ (Subtype.val '' rectDualEdges n)
    let H_F : SimpleGraph (ℤ × ℤ) := SimpleGraph.fromEdgeSet F
    have hHF_edge : H_F.edgeSet = F := by
      rw [edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.mpr fun _ ⟨_, ⟨e', _, he'⟩⟩ hdiag ↦
        gridGraphZ2.not_isDiag_of_mem_edgeSet (he' ▸ e'.property) hdiag
    have hHF_le : H_F ≤ edgeRestrictedOpenGraph (planarDualConfigEquiv ω) (rectDualEdges n) := by
      intro u v hadj
      obtain ⟨hdB, ⟨e', he'D, he'val⟩⟩ := hHF_edge ▸ H_F.mem_edgeSet.mpr hadj
      obtain ⟨e₀, he₀B, heq⟩ := mem_dualBoundary.mp hdB
      have he'_eq : e' = planarDualEdgeEquiv e₀ := Subtype.val_injective (he'val.trans heq.symm)
      obtain ⟨e₁, he₁R, he₁eq⟩ := he'_eq ▸ he'D
      have he₀R : e₀ ∈ rectPrimalEdges n := planarDualEdgeEquiv.injective he₁eq ▸ he₁R
      have hgrid : gridGraphZ2.Adj u v := gridGraphZ2.mem_edgeSet.mp (he'val ▸ e'.property)
      have hsub : (⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr hgrid⟩ : gridGraphZ2.edgeSet) = e' :=
        Subtype.ext he'val.symm
      refine ⟨hgrid, hsub ▸ he'D, ?_⟩
      rw [hsub, he'_eq, planarDualConfigEquiv_apply_planarDualEdgeEquiv, hS_closed e₀ he₀R he₀B]
      rfl
    let V_D : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) (n : ℤ) ×ˢ Finset.Ico (-1 : ℤ) (n : ℤ)
    have hVD_mem : ∀ v : ℤ × ℤ, v ∈ V_D ↔ v ∈ rectDualVertices n := fun v ↦ by
      simp only [V_D, Finset.mem_product, Finset.mem_Ico, mem_rectDualVertices]; tauto
    let H_D : SimpleGraph {v : ℤ × ℤ // v ∈ V_D} := H_F.induce (V_D : Set (ℤ × ℤ))
    have hHD_deg : ∀ u : {v : ℤ × ℤ // v ∈ V_D}, H_D.degree u = {d ∈ F | u.val ∈ d}.ncard := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun (w : {v : ℤ × ℤ // v ∈ V_D}) _ ↦ s(u.val, w.val))
        (fun w hw ↦ by
          simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
          exact ⟨hHF_edge ▸ H_F.mem_edgeSet.mpr hw, Sym2.mem_mk_left _ _⟩)
        (fun w₁ _ w₂ _ heq ↦ (Sym2.eq_iff.mp heq).elim (fun ⟨_, h⟩ ↦ Subtype.ext h)
          fun ⟨h1, h2⟩ ↦ Subtype.ext (h2.trans h1))
        fun d ⟨hdF, hu⟩ ↦ by
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
          have hadjF : H_F.Adj u.val w := H_F.mem_edgeSet.mp (hHF_edge ▸ hdF)
          obtain ⟨e', he'D, he'val⟩ := hdF.2
          have hwV : w ∈ V_D := (hVD_mem w).mpr
            (mem_rectDualVertices_of_mem_rectDualEdges he'D (he'val.symm ▸ Sym2.mem_mk_right _ _))
          exact ⟨⟨w, hwV⟩, by simpa only [Finset.mem_coe, SimpleGraph.mem_neighborFinset], rfl⟩
    let B_D : Finset {v : ℤ × ℤ // v ∈ V_D} := Finset.univ.filter fun v ↦ v.val.2 = -1
    let T_D : Finset {v : ℤ × ℤ // v ∈ V_D} := Finset.univ.filter fun v ↦ v.val.2 = (n : ℤ) - 1
    let R_B : Finset {v : ℤ × ℤ // v ∈ V_D} :=
      Finset.univ.filter fun v ↦ ∃ b ∈ B_D, H_D.Reachable b v
    have hRB_even : Even (∑ v ∈ R_B, H_D.degree v) :=
      even_sum_degree_of_adj_closed H_D fun u hu v hadj ↦ by
        simp only [R_B, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact let ⟨b, hb, hr⟩ := hu; ⟨b, hb, hr.trans hadj.reachable⟩
    have hBD_sub_RB : B_D ⊆ R_B := fun b hb ↦ by
      simp only [R_B, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, hb, Reachable.refl b⟩
    have hint_even : ∀ u : {v : ℤ × ℤ // v ∈ V_D},
        u ∉ B_D → u ∉ T_D → Even (H_D.degree u) := by
      intro ⟨⟨a, b⟩, hu⟩ huB huT
      obtain ⟨ha0, han, hb1, hbn⟩ := (hVD_mem (a, b)).mp hu
      simp only [B_D, T_D, Finset.mem_filter, Finset.mem_univ, true_and] at huB huT
      rw [hHD_deg, dualBoundary_inter_rectDualEdges_eq_at_interior hS_fin hL_sub hR_disj
        ha0 han (by omega) (by omega)]
      exact (isEvenDegreeEdgeSet_dualBoundary hS_fin).2.2 (a, b)
    have hBD_odd : Odd (∑ v ∈ B_D, H_D.degree v) := by
      let f : ℕ → ℕ := fun k ↦ S.indicator (1 : (ℤ × ℤ) → ℕ) ((k : ℤ), 0)
      let g : ℕ → ℕ := fun k ↦ if hk : k < n then
        H_D.degree ⟨((k : ℤ), -1), (hVD_mem _).mpr ⟨by omega, by omega, le_rfl, by omega⟩⟩ else 0
      have hsum_eq : ∑ v ∈ B_D, H_D.degree v = ∑ k ∈ Finset.range n, g k := by
        symm
        refine Finset.sum_bij (fun k hk ↦ ⟨((k : ℤ), -1),
            (hVD_mem _).mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega, le_rfl,
              by omega⟩⟩) (fun _ _ ↦ by simp [B_D])
          (fun _ _ _ _ heq ↦ Int.ofNat.inj (congrArg (fun u : {v // v ∈ V_D} ↦ u.val.1) heq))
          (fun ⟨⟨a, b⟩, hu⟩ huB ↦ by
            simp only [B_D, Finset.mem_filter, Finset.mem_univ, true_and] at huB
            have huv := (hVD_mem (a, b)).mp hu
            have ha_lt : a.toNat < n := by
              have h1 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg huv.1
              have h2 : a < (n : ℤ) := huv.2.1; zify; omega
            exact ⟨a.toNat, Finset.mem_range.mpr ha_lt,
              Subtype.ext (Prod.ext (Int.toNat_of_nonneg huv.1) huB.symm)⟩)
          (fun k hk ↦ by simp only [g, Finset.mem_range.mp hk, ↓reduceDIte])
      rw [Nat.odd_iff, hsum_eq, sum_range_mod_two_telescope g f n fun k hk ↦ by
        simp only [g, hk, ↓reduceDIte, hHD_deg]
        exact ncard_dualBoundary_inter_rectDualEdges_bottom_mod_two S hk]
      rw [show f 0 = 1 by simp [f, hL_sub 0 le_rfl (by omega)],
        show f n = 0 by simp [f, hR_disj 0 le_rfl (by omega)]]
    have hhit : ∃ t ∈ R_B, t ∈ T_D := by
      by_contra hno_hit; push Not at hno_hit
      have hsdiff_even : Even (∑ v ∈ R_B \ B_D, H_D.degree v) :=
        Finset.even_sum (fun v ↦ H_D.degree v) fun v hv ↦
          hint_even v (Finset.mem_sdiff.mp hv).2 (hno_hit v (Finset.mem_sdiff.mp hv).1)
      rw [← Finset.sum_sdiff hBD_sub_RB, add_comm] at hRB_even
      exact (Nat.not_even_iff_odd.mpr (hBD_odd.add_even hsdiff_even)) hRB_even
    obtain ⟨t, htRB, htTD⟩ := hhit
    simp only [R_B, B_D, T_D, Finset.mem_filter, Finset.mem_univ, true_and] at htRB htTD
    obtain ⟨b, hbBD, hreachD⟩ := htRB
    have hbV := (hVD_mem b.val).mp b.property; have htV := (hVD_mem t.val).mp t.property
    have hreachOpen :
        (edgeRestrictedOpenGraph (planarDualConfigEquiv ω) (rectDualEdges n)).Reachable
          (b.val.1, -1) (t.val.1, (n : ℤ) - 1) := by
      rw [show (b.val.1, -1) = b.val from Prod.ext rfl hbBD.symm,
        show (t.val.1, (n : ℤ) - 1) = t.val from Prod.ext rfl htTD.symm]
      exact (hreachD.map (SimpleGraph.Embedding.induce _).toHom).mono hHF_le
    exact ⟨b.val.1, t.val.1, hbV.1, hbV.2.1, htV.1, htV.2.1,
      reachable_edgeRestrictedOpenGraph_iff.mp hreachOpen⟩

/-- Set-theoretic form of primal–dual crossing complementarity: for every $n \ge 1$, the primal
left–right crossing event and the preimage of the dual bottom–top crossing event cover the entire
configuration space. -/
theorem rectLRCrossing_union_dualTBCrossing_eq_univ {n : ℕ} (hn : 1 ≤ n) :
    rectLRCrossing n ∪ planarDualConfigEquiv ⁻¹' rectDualTBCrossing n = Set.univ :=
  Set.eq_univ_of_forall (rectLRCrossing_or_planarDualConfigEquiv_rectDualTBCrossing hn)

end ExactComplementarity

/-! ### Quantitative crossing bounds, one-arm lower bound, and sharpness witnesses -/

section QuantitativeBounds

/-- Complementary-parameter sum lower bound: for every $n \ge 1$ and $p \in [0, 1]$,
$\mathbb{P}_p(\mathcal{H}_n) + \mathbb{P}_{1 - p}(\mathcal{H}_n) \ge 1$. -/
theorem one_le_bondMeasure_real_rectLRCrossing_add_symm {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    (1 : ℝ) ≤ (gridGraphZ2.bondMeasure p).real (rectLRCrossing n) +
      (gridGraphZ2.bondMeasure (unitInterval.symm p)).real (rectLRCrossing n) := by
  have huniv : (gridGraphZ2.bondMeasure p).real Set.univ = 1 := by simp
  rw [← huniv, ← rectLRCrossing_union_dualTBCrossing_eq_univ hn,
    ← bondMeasure_real_preimage_planarDualConfigEquiv_rectDualTBCrossing n p]
  exact measureReal_union_le _ _

/-- **Self-dual planar rectangle crossing theorem at $p = 1 / 2$**: for every $n \ge 1$,
$\mathbb{P}_{\mathbb{Z}^2, 1 / 2}^{\mathrm{bond}}(\mathcal{H}_n) \ge 1 / 2$. -/
theorem half_le_bondMeasure_real_rectLRCrossing {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / 2 ≤ (gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩).real (rectLRCrossing n) := by
  have h := one_le_bondMeasure_real_rectLRCrossing_add_symm hn ⟨1 / 2, by norm_num⟩
  have hsym : unitInterval.symm ⟨(1 : ℝ) / 2, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ := by
    apply Subtype.ext; change 1 - (1 / 2 : ℝ) = 1 / 2; norm_num
  rw [hsym] at h; linarith

private lemma measurableSet_gridGraphZ2_reachOutside (n : ℕ) (v : ℤ × ℤ) :
    MeasurableSet {ω : gridGraphZ2.edgeSet → Bool |
      ∃ z : ℤ × ℤ, n ≤ (z.1 - v.1).natAbs + (z.2 - v.2).natAbs ∧
        (gridGraphZ2.bondOpenGraph ω).Reachable v z} := by
  rw [show {ω : gridGraphZ2.edgeSet → Bool |
      ∃ z : ℤ × ℤ, n ≤ (z.1 - v.1).natAbs + (z.2 - v.2).natAbs ∧
        (gridGraphZ2.bondOpenGraph ω).Reachable v z} =
      ⋃ (z : ℤ × ℤ) (_ : n ≤ (z.1 - v.1).natAbs + (z.2 - v.2).natAbs),
        gridGraphZ2.bondConnEvent v z by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_bondConnEvent, exists_prop]]
  exact .iUnion fun z ↦ .iUnion fun _ ↦ gridGraphZ2.measurableSet_bondConnEvent v z

/-- **Critical one-arm lower bound on `gridGraphZ2`**: for every $n \ge 1$,
$1 / 2 \le n \cdot \mathbb{P}_{\mathbb{Z}^2, 1 / 2}^{\mathrm{bond}}(\exists z \in \mathbb{Z}^2,\,
\|z\|_1 \ge n \land (0, 0) \leftrightarrow z)$. -/
theorem half_le_mul_bondMeasure_real_gridGraphZ2_reachOutside {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / 2 ≤ (n : ℝ) * (gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩).real
      {ω | ∃ z : ℤ × ℤ, n ≤ z.1.natAbs + z.2.natAbs ∧
        (gridGraphZ2.bondOpenGraph ω).Reachable (0, 0) z} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let A : (ℤ × ℤ) → Set (gridGraphZ2.edgeSet → Bool) := fun v ↦
    {ω | ∃ z : ℤ × ℤ, n ≤ (z.1 - v.1).natAbs + (z.2 - v.2).natAbs ∧
      (gridGraphZ2.bondOpenGraph ω).Reachable v z}
  have hcov : rectLRCrossing n ⊆ ⋃ k ∈ Finset.range n, A (0, (k : ℤ)) := by
    intro ω ⟨y₁, y₂, hy₁0, hy₁n, hy₂0, hy₂n, w, _⟩
    refine Set.mem_iUnion₂.mpr ⟨y₁.toNat, Finset.mem_range.mpr (by omega), ((n : ℤ), y₂),
      by simp only [sub_zero, Int.natAbs_natCast]; omega, ?_⟩
    rw [Int.toNat_of_nonneg hy₁0]; exact ⟨w⟩
  have htrans : ∀ k : ℕ, (gridGraphZ2.bondMeasure p).real (A (0, (k : ℤ))) =
      (gridGraphZ2.bondMeasure p).real (A (0, 0)) := fun k ↦ by
    refine bondMeasure_real_eq_of_iso (gridTranslateIso (0, (k : ℤ))) p
      (measurableSet_gridGraphZ2_reachOutside n (0, 0)) ?_
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
    refine ⟨fun ⟨⟨z₁, z₂⟩, hz, hreach⟩ ↦ ⟨(z₁, z₂ + (k : ℤ)),
      by simpa only [sub_zero, add_sub_cancel_right] using hz, ?_⟩,
      fun ⟨⟨z₁, z₂⟩, hz, hreach⟩ ↦ ⟨(z₁, z₂ - (k : ℤ)), by simpa only [sub_zero] using hz, ?_⟩⟩
    · simpa only [gridTranslateIso_apply, Prod.mk_add_mk, zero_add, add_zero] using
        (reachable_bondOpenGraph_pullCfg_iff
          (gridTranslateIso (0, (k : ℤ))) ω (0, 0) (z₁, z₂)).mp hreach
    · exact (reachable_bondOpenGraph_pullCfg_iff
        (gridTranslateIso (0, (k : ℤ))) ω (0, 0) (z₁, z₂ - (k : ℤ))).mpr
        (by simpa only [gridTranslateIso_apply, Prod.mk_add_mk, zero_add, add_zero, sub_add_cancel]
          using hreach)
  calc (1 : ℝ) / 2
    _ ≤ (gridGraphZ2.bondMeasure p).real (rectLRCrossing n) :=
        half_le_bondMeasure_real_rectLRCrossing hn
    _ ≤ (gridGraphZ2.bondMeasure p).real (⋃ k ∈ Finset.range n, A (0, (k : ℤ))) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.range n, (gridGraphZ2.bondMeasure p).real (A (0, (k : ℤ))) :=
        measureReal_biUnion_finset_le (Finset.range n) (fun k ↦ A (0, (k : ℤ)))
    _ = ∑ _k ∈ Finset.range n, (gridGraphZ2.bondMeasure p).real (A (0, 0)) :=
        Finset.sum_congr rfl fun k _ ↦ htrans k
    _ = (n : ℝ) * (gridGraphZ2.bondMeasure p).real (A (0, 0)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (n : ℝ) * (gridGraphZ2.bondMeasure p).real
          {ω | ∃ z : ℤ × ℤ, n ≤ z.1.natAbs + z.2.natAbs ∧
            (gridGraphZ2.bondOpenGraph ω).Reachable (0, 0) z} := by
        congr 2; ext ω; simp [A]

/-- Exact one-arm probability transfer between `intLatticeGraph 2` and `gridGraphZ2`. -/
theorem bondMeasure_real_intLatticeGraph_two_reachOutside_eq (n : ℕ) (p : unitInterval) :
    ((intLatticeGraph 2).bondMeasure p).real
        {ω | ∃ z : Fin 2 → ℤ, n ≤ intL1Norm z ∧
          ((intLatticeGraph 2).bondOpenGraph ω).Reachable 0 z} =
      (gridGraphZ2.bondMeasure p).real
        {ω | ∃ z : ℤ × ℤ, n ≤ z.1.natAbs + z.2.natAbs ∧
          (gridGraphZ2.bondOpenGraph ω).Reachable (0, 0) z} := by
  have hm : MeasurableSet {ω : gridGraphZ2.edgeSet → Bool |
      ∃ z : ℤ × ℤ, n ≤ z.1.natAbs + z.2.natAbs ∧
        (gridGraphZ2.bondOpenGraph ω).Reachable (0, 0) z} := by
    simpa only [sub_zero] using measurableSet_gridGraphZ2_reachOutside n (0, 0)
  refine bondMeasure_real_eq_of_iso gridGraphZ2IsoIntLatticeTwo p hm ?_
  ext η; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have h0 : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Fin 2 → ℤ) := by ext i; fin_cases i <;> rfl
  have hnorm : ∀ z : ℤ × ℤ,
      intL1Norm (gridGraphZ2IsoIntLatticeTwo z) = z.1.natAbs + z.2.natAbs := fun z ↦ by
    rw [intL1Norm_def, Fin.sum_univ_two]; simp [gridGraphZ2IsoIntLatticeTwo_apply]
  refine ⟨fun ⟨z, hz, hreach⟩ ↦ ⟨gridGraphZ2IsoIntLatticeTwo z, (hnorm z).symm ▸ hz, h0 ▸
    (reachable_bondOpenGraph_pullCfg_iff gridGraphZ2IsoIntLatticeTwo η (0, 0) z).mp hreach⟩,
    fun ⟨z, hz, hreach⟩ ↦ ⟨gridGraphZ2IsoIntLatticeTwo.symm z, ?_,
      (reachable_bondOpenGraph_pullCfg_iff gridGraphZ2IsoIntLatticeTwo η (0, 0) _).mpr ?_⟩⟩
  · simpa only [gridGraphZ2IsoIntLatticeTwo.apply_symm_apply] using
      (hnorm (gridGraphZ2IsoIntLatticeTwo.symm z)).symm ▸ hz
  · rwa [h0, gridGraphZ2IsoIntLatticeTwo.apply_symm_apply]

/-- At $n = 1$, the primal left–right crossing event reduces to the single horizontal edge
$e_{\mathrm{h}}(0, 0)$ being open. -/
theorem rectLRCrossing_one_eq :
    rectLRCrossing 1 = {ω : gridGraphZ2.edgeSet → Bool | ω (horizGridEdge 0 0) = true} := by
  ext ω; simp only [mem_rectLRCrossing, Nat.cast_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y₁, y₂, hy₁0, hy₁1, hy₂0, hy₂1, w, hw⟩
    obtain ⟨rfl, rfl⟩ : y₁ = 0 ∧ y₂ = 0 := ⟨by omega, by omega⟩
    cases w with
    | @cons _ u _ hadj _ =>
      obtain ⟨_, hE⟩ := hw s((0, 0), u) (List.mem_cons_self ..)
      rcases hE with ⟨x, y, hx0, hx1, hy0, hy1, heq⟩ | ⟨x, y, hx1, hx1', _, _, _⟩
      · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by omega, by omega⟩
        obtain ⟨hgrid, hω⟩ := hadj
        have hsub : (⟨s((0, 0), u), gridGraphZ2.mem_edgeSet.mpr hgrid⟩ : gridGraphZ2.edgeSet) =
            horizGridEdge 0 0 := heq
        rwa [hsub] at hω
      · omega
  · intro hω
    have hadj : (gridGraphZ2.bondOpenGraph ω).Adj (0, 0) (1, 0) :=
      ⟨gridGraphZ2_adj_add_one_fst 0 0, hω⟩
    refine ⟨0, 0, le_rfl, by omega, le_rfl, by omega, Walk.cons hadj Walk.nil, fun e he ↦ ?_⟩
    rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; subst he
    exact ⟨(horizGridEdge 0 0).property, horizGridEdge_mem_rectPrimalEdges.mpr
      ⟨le_rfl, by omega, le_rfl, by omega⟩⟩

/-- Exact crossing probability at $n = 1$:
$\mathbb{P}_{\mathbb{Z}^2, p}^{\mathrm{bond}}(\mathcal{H}_1) = p$. -/
@[simp]
theorem bondMeasure_real_rectLRCrossing_one (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).real (rectLRCrossing 1) = (p : ℝ) := by
  rw [rectLRCrossing_one_eq, SimpleGraph.bondMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_eval_true]

/-- At $n = 0$, the primal left–right crossing event is empty. -/
@[simp]
theorem rectLRCrossing_zero_eq_empty : rectLRCrossing 0 = ∅ := by
  ext ω; simp only [mem_rectLRCrossing, Nat.cast_zero, Set.mem_empty_iff_false, iff_false]
  rintro ⟨y₁, _, hy₁0, hy₁n, _⟩; omega

/-- Non-vacuity and sharpness witness for `half_le_bondMeasure_real_rectLRCrossing`: at $n = 1$ and
$p = 1 / 2$ the crossing probability equals $1 / 2$ with equality, whereas at $n = 0$ (dropping
$1 \le n$) it vanishes. -/
theorem exists_tight_rectLRCrossing_half_witness :
    ∃ n_tight n_fail : ℕ, 1 ≤ n_tight ∧
      (gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩).real (rectLRCrossing n_tight) = 1 / 2 ∧
      (gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩).real (rectLRCrossing n_fail) = 0 :=
  ⟨1, 0, le_rfl, bondMeasure_real_rectLRCrossing_one ⟨1 / 2, by norm_num⟩,
    by simp [rectLRCrossing_zero_eq_empty]⟩

end QuantitativeBounds

end Combinatorics.Grid

/-! ### Critical one-arm lower bound on `intLatticeGraph 2` -/

namespace SimpleGraph

open Combinatorics.Grid

section IntLatticeTwoOneArmBound

/-- **Critical one-arm lower bound on `intLatticeGraph 2`**: for every $n \ge 1$,
$1 / 2 \le n \cdot \mathbb{P}_{\mathbb{Z}^2, 1 / 2}^{\mathrm{bond}}(\exists z \in \mathbb{Z}^2,\,
\|z\|_1 \ge n \land 0 \leftrightarrow z)$. -/
theorem half_le_mul_bondMeasure_real_intLatticeGraph_two_reachOutside {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / 2 ≤ (n : ℝ) * ((intLatticeGraph 2).bondMeasure ⟨1 / 2, by norm_num⟩).real
      {ω | ∃ z : Fin 2 → ℤ, n ≤ intL1Norm z ∧
        ((intLatticeGraph 2).bondOpenGraph ω).Reachable 0 z} := by
  rw [bondMeasure_real_intLatticeGraph_two_reachOutside_eq]
  exact half_le_mul_bondMeasure_real_gridGraphZ2_reachOutside hn

end IntLatticeTwoOneArmBound

end SimpleGraph
