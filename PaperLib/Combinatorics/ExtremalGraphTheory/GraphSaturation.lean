module

public import PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Order.Preorder.Finite

/-!
# Graph Saturation, the Kászonyi–Tuza Bound, and Tuza's Conjecture

This module develops reusable foundations for graph saturation in extremal graph theory under
standard Lean axioms:

1. **Family freeness and saturation**: monotonicity, isomorphism invariance, and empty-graph
   freeness for `SimpleGraph.FamilyFree`, together with `SimpleGraph.IsFamilySaturated` and
   single-graph saturation `SimpleGraph.IsGraphSaturated`, equivalences with order-theoretic
   maximality (`SimpleGraph.isFamilySaturated_iff_maximal`,
   `SimpleGraph.isGraphSaturated_iff_isMaximalFree`), singleton bridges, and finite greedy
   saturation extension (`SimpleGraph.exists_isFamilySaturated_ge`,
   `SimpleGraph.exists_isGraphSaturated_ge`).
2. **Saturation numbers**: `SimpleGraph.familySatSet`, `SimpleGraph.familySat`,
   `SimpleGraph.graphSatSet`, and `SimpleGraph.graphSat`, with nonemptiness, attainment, upper and
   lower bound interfaces, isomorphism congruence, and the singleton identity
   `SimpleGraph.familySat_singleton_eq_graphSat`.
3. **Kászonyi–Tuza linear upper bound (1986)**: every nonempty family `ℱ` of nonempty finite
   simple graphs has linear saturation number `familySat n ℱ ≤ C * n` for a constant `C` depending
   only on `ℱ`, proved via the minimum vertex cover number in `ℱ` and a universal split-graph
   extension (`SimpleGraph.exists_familySat_le_mul`, `SimpleGraph.isBigO_familySat`).
4. **Tuza's saturation conjecture (1986)**: the canonical `Prop` statement
   `SimpleGraph.TuzaSaturationConjecture` asserting that `graphSat n F / n` converges as `n → ∞`
   for every nonempty finite simple graph `F`.
5. **Concrete witnesses**: `K₂`-saturation of the empty graph (`graphSat n K₂ = 0`) and
   `K₃`-saturation of stars (`starGraph 0` is `K₃`-saturated, `⊥` on `Fin 3` is not `K₃`-saturated,
   and `graphSat 3 K₃ = 2`).

## Main declarations

- `SimpleGraph.IsContained.familyFree_of_familyFree`, `SimpleGraph.FamilyFree.mono`,
  `SimpleGraph.FamilyFree.anti`, `SimpleGraph.Iso.familyFree_iff`,
  `SimpleGraph.familyFree_singleton_iff`, `SimpleGraph.familyFree_bot_of_forall_ne_bot`
- `SimpleGraph.IsFamilySaturated`, `SimpleGraph.isFamilySaturated_def`,
  `SimpleGraph.isFamilySaturated_iff`, `SimpleGraph.isFamilySaturated_iff_maximal`,
  `SimpleGraph.IsFamilySaturated.familyFree`,
  `SimpleGraph.IsFamilySaturated.not_familyFree_sup_edge`,
  `SimpleGraph.Iso.isFamilySaturated_iff`
- `SimpleGraph.IsGraphSaturated`, `SimpleGraph.isGraphSaturated_def`,
  `SimpleGraph.isGraphSaturated_iff`, `SimpleGraph.isGraphSaturated_iff_isMaximalFree`,
  `SimpleGraph.IsGraphSaturated.free`,
  `SimpleGraph.IsGraphSaturated.isContained_sup_edge`,
  `SimpleGraph.Iso.isGraphSaturated_iff_left`, `SimpleGraph.Iso.isGraphSaturated_iff_right`,
  `SimpleGraph.isFamilySaturated_singleton_iff`
- `SimpleGraph.exists_isFamilySaturated_ge`, `SimpleGraph.exists_isGraphSaturated_ge`
- `SimpleGraph.familySatSet`, `SimpleGraph.familySatSet_def`, `SimpleGraph.mem_familySatSet_iff`,
  `SimpleGraph.familySat`, `SimpleGraph.familySat_def`,
  `SimpleGraph.familySatSet_nonempty_of_forall_ne_bot`,
  `SimpleGraph.exists_isFamilySaturated_ncard_edgeSet_eq`,
  `SimpleGraph.familySat_le_of_isFamilySaturated`,
  `SimpleGraph.le_familySat_of_forall_isFamilySaturated`
- `SimpleGraph.graphSatSet`, `SimpleGraph.graphSatSet_def`, `SimpleGraph.mem_graphSatSet_iff`,
  `SimpleGraph.graphSat`, `SimpleGraph.graphSat_def`,
  `SimpleGraph.graphSatSet_nonempty_of_ne_bot`,
  `SimpleGraph.exists_isGraphSaturated_ncard_edgeSet_eq`,
  `SimpleGraph.graphSat_le_of_isGraphSaturated`,
  `SimpleGraph.le_graphSat_of_forall_isGraphSaturated`,
  `SimpleGraph.graphSat_congr`, `SimpleGraph.familySat_singleton_eq_graphSat`
- `SimpleGraph.exists_familySat_le_mul`, `SimpleGraph.isBigO_familySat`
- `SimpleGraph.TuzaSaturationConjecture`, `SimpleGraph.tuzaSaturationConjecture_def`,
  `SimpleGraph.tuzaSaturationConjecture_iff`
- `SimpleGraph.isGraphSaturated_completeGraph_two_bot`,
  `SimpleGraph.graphSat_completeGraph_two`,
  `SimpleGraph.isGraphSaturated_completeGraph_three_starGraph`,
  `SimpleGraph.not_isGraphSaturated_completeGraph_three_bot_fin_three`,
  `SimpleGraph.graphSat_three_completeGraph_three`

## References

- L. Kászonyi and Zs. Tuza, *Saturated graphs with minimal number of edges*, J. Graph Theory
  **10** (1986), no. 2, 203–210.
- Zs. Tuza, *A generalization of saturated graphs for finite languages*, in *Finite and Infinite
  Sets*, Vol. I, II (Eger, 1981), Colloq. Math. Soc. János Bolyai **37**, North-Holland, 1984,
  pp. 745–753, and Conjecture 10 in Zs. Tuza, *Extremal problems on saturated graphs and
  hypergraphs*, Ars Combin. **25B** (1988), 105–113.
* Asier Calbet, Andrea Freschi, *The asymptotic behaviour of $sat(n,\mathcal{F})$*,
  arXiv:2401.10847 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter

namespace SimpleGraph

/-! ### Family Freeness and Saturation -/

section FamilyFree

variable {V V' W : Type*} {G G₁ G₂ : SimpleGraph V} {G' : SimpleGraph V'}
variable {ℱ ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}

/-- If `G₁` is contained in `G'` and `G'` is `ℱ`-free, then `G₁` is `ℱ`-free. -/
theorem IsContained.familyFree_of_familyFree (h : G₁ ⊑ G') (hG' : FamilyFree ℱ G') :
    FamilyFree ℱ G₁ :=
  fun F hF hFG₁ ↦ hG' F hF (hFG₁.trans h)

/-- Taking a spanning subgraph preserves `ℱ`-freeness. -/
theorem FamilyFree.mono (hG₂ : FamilyFree ℱ G₂) (hle : G₁ ≤ G₂) : FamilyFree ℱ G₁ :=
  (IsContained.of_le hle).familyFree_of_familyFree hG₂

/-- Shrinking the forbidden family preserves `ℱ`-freeness. -/
theorem FamilyFree.anti (hG : FamilyFree ℱ₂ G) (hsub : ℱ₁ ⊆ ℱ₂) : FamilyFree ℱ₁ G :=
  fun F hF ↦ hG F (hsub hF)

/-- Graph isomorphisms preserve `ℱ`-freeness. -/
theorem Iso.familyFree_iff (e : G₁ ≃g G') : FamilyFree ℱ G₁ ↔ FamilyFree ℱ G' :=
  ⟨fun h ↦ e.symm.isContained.familyFree_of_familyFree h,
    fun h ↦ e.isContained.familyFree_of_familyFree h⟩

/-- Freeness for a singleton family `{⟨m, F⟩}` reduces to `F.Free G`. -/
theorem familyFree_singleton_iff {m : ℕ} {F : SimpleGraph (Fin m)} :
    FamilyFree {⟨m, F⟩} G ↔ F.Free G := by
  simp [familyFree_iff]

/-- If every graph in `ℱ` has at least one edge, then the empty graph `⊥` is `ℱ`-free. -/
theorem familyFree_bot_of_forall_ne_bot (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥) :
    FamilyFree ℱ (⊥ : SimpleGraph V) :=
  fun F hF ↦ free_bot (hpos F hF)

end FamilyFree

section Saturation

variable {V V' W W' : Type*} {G G₁ G₂ : SimpleGraph V} {G' : SimpleGraph V'}
variable {F : SimpleGraph W} {F' : SimpleGraph W'}
variable {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}

/-- A simple graph `G` is `ℱ`-saturated if it is `ℱ`-free and adding any missing edge destroys
`ℱ`-freeness. -/
def IsFamilySaturated (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) : Prop :=
  FamilyFree ℱ G ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ¬ FamilyFree ℱ (G ⊔ SimpleGraph.edge u v)

/-- Definitional unfolding of `SimpleGraph.IsFamilySaturated`. -/
theorem isFamilySaturated_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) :
    IsFamilySaturated ℱ G =
      (FamilyFree ℱ G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ¬ FamilyFree ℱ (G ⊔ SimpleGraph.edge u v)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsFamilySaturated`. -/
@[simp, grind =]
theorem isFamilySaturated_iff :
    IsFamilySaturated ℱ G ↔
      FamilyFree ℱ G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ¬ FamilyFree ℱ (G ⊔ SimpleGraph.edge u v) :=
  Iff.rfl

/-- An `ℱ`-saturated graph is `ℱ`-free. -/
theorem IsFamilySaturated.familyFree (hG : IsFamilySaturated ℱ G) : FamilyFree ℱ G :=
  hG.1

/-- Adding any missing edge to an `ℱ`-saturated graph destroys `ℱ`-freeness. -/
theorem IsFamilySaturated.not_familyFree_sup_edge (hG : IsFamilySaturated ℱ G)
    {u v : V} (hne : u ≠ v) (hadj : ¬ G.Adj u v) :
    ¬ FamilyFree ℱ (G ⊔ SimpleGraph.edge u v) :=
  hG.2 hne hadj

/-- Transporting a single-edge extension along a graph isomorphism gives an isomorphic graph. -/
private def Iso.supEdge (e : G₁ ≃g G') (u v : V) :
    (G₁ ⊔ SimpleGraph.edge u v) ≃g (G' ⊔ SimpleGraph.edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [sup_adj, edge_adj]
    change G'.Adj (e a) (e b) ∨
        (e a = e u ∧ e b = e v ∨ e a = e v ∧ e b = e u) ∧ e a ≠ e b ↔
      G₁.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b
    simp [e.map_rel_iff, e.injective.eq_iff]

private theorem isFamilySaturated_of_iso (e : G₁ ≃g G') (hG : IsFamilySaturated ℱ G₁) :
    IsFamilySaturated ℱ G' := by
  refine ⟨e.familyFree_iff.mp hG.1, fun u v hne hadj hfree ↦ ?_⟩
  have hne' : e.symm u ≠ e.symm v := fun h ↦ hne (e.symm.injective h)
  have hadj' : ¬ G₁.Adj (e.symm u) (e.symm v) := fun h ↦ hadj (by simpa using e.map_rel_iff.mpr h)
  have heq : (G₁ ⊔ SimpleGraph.edge (e.symm u) (e.symm v)) ≃g (G' ⊔ SimpleGraph.edge u v) := by
    simpa [e.apply_symm_apply] using e.supEdge (e.symm u) (e.symm v)
  exact hG.2 hne' hadj' (heq.familyFree_iff.mpr hfree)

/-- Graph isomorphisms preserve `ℱ`-saturation. -/
theorem Iso.isFamilySaturated_iff (e : G₁ ≃g G') :
    IsFamilySaturated ℱ G₁ ↔ IsFamilySaturated ℱ G' :=
  ⟨isFamilySaturated_of_iso e, isFamilySaturated_of_iso e.symm⟩

/-- A simple graph `G` is `F`-saturated if it is `F`-free and adding any missing edge creates a
copy of `F`. -/
def IsGraphSaturated (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  F.Free G ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → F ⊑ (G ⊔ SimpleGraph.edge u v)

/-- Definitional unfolding of `SimpleGraph.IsGraphSaturated`. -/
theorem isGraphSaturated_def (F : SimpleGraph W) (G : SimpleGraph V) :
    IsGraphSaturated F G =
      (F.Free G ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → F ⊑ (G ⊔ SimpleGraph.edge u v)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsGraphSaturated`. -/
@[simp, grind =]
theorem isGraphSaturated_iff :
    IsGraphSaturated F G ↔
      F.Free G ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → F ⊑ (G ⊔ SimpleGraph.edge u v) :=
  Iff.rfl

/-- An `F`-saturated graph is `F`-free. -/
theorem IsGraphSaturated.free (hG : IsGraphSaturated F G) : F.Free G :=
  hG.1

/-- Adding any missing edge to an `F`-saturated graph creates a copy of `F`. -/
theorem IsGraphSaturated.isContained_sup_edge (hG : IsGraphSaturated F G)
    {u v : V} (hne : u ≠ v) (hadj : ¬ G.Adj u v) :
    F ⊑ (G ⊔ SimpleGraph.edge u v) :=
  hG.2 hne hadj

/-- Replacing the forbidden graph by an isomorphic graph preserves `IsGraphSaturated`. -/
theorem Iso.isGraphSaturated_iff_left (e : F ≃g F') :
    IsGraphSaturated F G ↔ IsGraphSaturated F' G := by
  simp only [isGraphSaturated_iff, free_congr_left e, isContained_congr_left e]

private theorem isGraphSaturated_of_iso_right (e : G₁ ≃g G') (hG : IsGraphSaturated F G₁) :
    IsGraphSaturated F G' := by
  refine ⟨(free_congr_right e).mp hG.1, fun u v hne hadj ↦ ?_⟩
  have hne' : e.symm u ≠ e.symm v := fun h ↦ hne (e.symm.injective h)
  have hadj' : ¬ G₁.Adj (e.symm u) (e.symm v) := fun h ↦ hadj (by simpa using e.map_rel_iff.mpr h)
  have heq : (G₁ ⊔ SimpleGraph.edge (e.symm u) (e.symm v)) ≃g (G' ⊔ SimpleGraph.edge u v) := by
    simpa [e.apply_symm_apply] using e.supEdge (e.symm u) (e.symm v)
  exact (isContained_congr_right heq).mp (hG.2 hne' hadj')

/-- Replacing the host graph by an isomorphic graph preserves `IsGraphSaturated`. -/
theorem Iso.isGraphSaturated_iff_right (e : G₁ ≃g G') :
    IsGraphSaturated F G₁ ↔ IsGraphSaturated F G' :=
  ⟨isGraphSaturated_of_iso_right e, isGraphSaturated_of_iso_right e.symm⟩

/-- Family saturation for a singleton `{⟨m, F⟩}` agrees with single-graph saturation. -/
theorem isFamilySaturated_singleton_iff {m : ℕ} {F : SimpleGraph (Fin m)} :
    IsFamilySaturated {⟨m, F⟩} G ↔ IsGraphSaturated F G := by
  simp [isFamilySaturated_iff, isGraphSaturated_iff]

/-- Single-graph saturation `IsGraphSaturated F G` is equivalent to `F.IsMaximalFree G`. -/
theorem isGraphSaturated_iff_isMaximalFree :
    IsGraphSaturated F G ↔ F.IsMaximalFree G := by
  have hedge : ∀ u v : V, SimpleGraph.fromEdgeSet {s(u, v)} = SimpleGraph.edge u v := by
    intro u v
    ext a b
    simp [fromEdgeSet_adj, edge_adj]
  rw [isGraphSaturated_iff, isMaximalFree_iff_forall_not_adj]
  refine and_congr_right fun _ ↦ ⟨fun h u v hne hnadj ↦ ?_, fun h u v hne hnadj ↦ ?_⟩
  · rw [hedge u v]
    exact not_free.mpr (h hne hnadj)
  · have hnot := h u v hne hnadj
    rw [hedge u v] at hnot
    exact not_free.mp hnot

/-- Family saturation `IsFamilySaturated ℱ G` is equivalent to order-theoretic maximality of `G`
among spanning `ℱ`-free graphs on `V`. -/
theorem isFamilySaturated_iff_maximal :
    IsFamilySaturated ℱ G ↔ Maximal (fun K : SimpleGraph V ↦ FamilyFree ℱ K) G := by
  rw [isFamilySaturated_iff, maximal_iff_forall_gt]
  refine and_congr_right fun _ ↦ ⟨fun h K hlt hKfree ↦ ?_, fun h u v hne hnadj ↦ ?_⟩
  · obtain ⟨u, v, hKuv, hGuv⟩ : ∃ u v : V, K.Adj u v ∧ ¬ G.Adj u v := by
      by_contra hall
      push Not at hall
      exact hlt.not_ge fun u v huv ↦ hall u v huv
    have hle : G ⊔ SimpleGraph.edge u v ≤ K :=
      sup_le hlt.le fun x y hxy ↦ by
        rw [edge_adj] at hxy
        rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hKuv
        · exact hKuv.symm
    exact h hKuv.ne hGuv (hKfree.mono hle)
  · refine h (lt_of_le_of_ne le_sup_left fun heq ↦ hnadj ?_)
    exact heq ▸ (Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩) :
      (G ⊔ SimpleGraph.edge u v).Adj u v)

/-! ### Greedy Saturation Extension -/

/-- Every `ℱ`-free graph on a finite vertex set extends to an `ℱ`-saturated graph on the same
vertex set. -/
theorem exists_isFamilySaturated_ge [Finite V] (hG : FamilyFree ℱ G) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ IsFamilySaturated ℱ G' := by
  let S : Set (SimpleGraph V) := {H | G ≤ H ∧ FamilyFree ℱ H}
  obtain ⟨G', ⟨hGG', hfree⟩, hmax⟩ :=
    (Set.toFinite S).exists_maximal (⟨G, le_rfl, hG⟩ : S.Nonempty)
  refine ⟨G', hGG', hfree, fun u v hne hadj hsup ↦ ?_⟩
  have hle : G' ⊔ SimpleGraph.edge u v ≤ G' :=
    hmax ⟨hGG'.trans le_sup_left, hsup⟩ le_sup_left
  exact hadj (hle (Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)))

/-- Every `F`-free graph on a finite vertex set extends to an `F`-saturated graph on the same
vertex set. -/
theorem exists_isGraphSaturated_ge [Finite V] (hG : F.Free G) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ IsGraphSaturated F G' := by
  let S : Set (SimpleGraph V) := {H | G ≤ H ∧ F.Free H}
  obtain ⟨G', ⟨hGG', hfree⟩, hmax⟩ :=
    (Set.toFinite S).exists_maximal (⟨G, le_rfl, hG⟩ : S.Nonempty)
  refine ⟨G', hGG', hfree, fun u v hne hadj ↦ ?_⟩
  by_contra hnot
  have hle : G' ⊔ SimpleGraph.edge u v ≤ G' :=
    hmax ⟨hGG'.trans le_sup_left, hnot⟩ le_sup_left
  exact hadj (hle (Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)))

end Saturation

/-! ### Saturation Numbers -/

section SaturationNumbers

variable {V W W' : Type*}

/-- The set of edge counts attained by `ℱ`-saturated simple graphs on `Fin n`. -/
def familySatSet (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : Set ℕ :=
  {k : ℕ | ∃ G : SimpleGraph (Fin n), IsFamilySaturated ℱ G ∧ G.edgeSet.ncard = k}

/-- Definitional unfolding of `SimpleGraph.familySatSet`. -/
theorem familySatSet_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familySatSet n ℱ =
      {k : ℕ | ∃ G : SimpleGraph (Fin n), IsFamilySaturated ℱ G ∧ G.edgeSet.ncard = k} :=
  rfl

/-- Membership characterization for `SimpleGraph.familySatSet`. -/
@[simp, grind =]
theorem mem_familySatSet_iff {n k : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} :
    k ∈ familySatSet n ℱ ↔
      ∃ G : SimpleGraph (Fin n), IsFamilySaturated ℱ G ∧ G.edgeSet.ncard = k :=
  Iff.rfl

/-- The family saturation number $\mathrm{sat}(n, \mathcal{F})$: the minimum number of edges in an
`ℱ`-saturated simple graph on `Fin n` (taking the default value `0` if no such graph exists). -/
noncomputable def familySat (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ :=
  sInf (familySatSet n ℱ)

/-- Definitional unfolding of `SimpleGraph.familySat`. -/
theorem familySat_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familySat n ℱ = sInf (familySatSet n ℱ) :=
  rfl

/-- The set of edge counts attained by `F`-saturated simple graphs on `Fin n`. -/
def graphSatSet (n : ℕ) (F : SimpleGraph W) : Set ℕ :=
  {k : ℕ | ∃ G : SimpleGraph (Fin n), IsGraphSaturated F G ∧ G.edgeSet.ncard = k}

/-- Definitional unfolding of `SimpleGraph.graphSatSet`. -/
theorem graphSatSet_def (n : ℕ) (F : SimpleGraph W) :
    graphSatSet n F =
      {k : ℕ | ∃ G : SimpleGraph (Fin n), IsGraphSaturated F G ∧ G.edgeSet.ncard = k} :=
  rfl

/-- Membership characterization for `SimpleGraph.graphSatSet`. -/
@[simp, grind =]
theorem mem_graphSatSet_iff {n k : ℕ} {F : SimpleGraph W} :
    k ∈ graphSatSet n F ↔
      ∃ G : SimpleGraph (Fin n), IsGraphSaturated F G ∧ G.edgeSet.ncard = k :=
  Iff.rfl

/-- The graph saturation number $\mathrm{sat}(n, F)$: the minimum number of edges in an
`F`-saturated simple graph on `Fin n` (taking the default value `0` if no such graph exists). -/
noncomputable def graphSat (n : ℕ) (F : SimpleGraph W) : ℕ :=
  sInf (graphSatSet n F)

/-- Definitional unfolding of `SimpleGraph.graphSat`. -/
theorem graphSat_def (n : ℕ) (F : SimpleGraph W) :
    graphSat n F = sInf (graphSatSet n F) :=
  rfl

/-- If every graph in `ℱ` has at least one edge, then `familySatSet n ℱ` is nonempty for all `n`. -/
theorem familySatSet_nonempty_of_forall_ne_bot (n : ℕ)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥) :
    (familySatSet n ℱ).Nonempty := by
  obtain ⟨G, _, hsat⟩ :=
    exists_isFamilySaturated_ge (G := (⊥ : SimpleGraph (Fin n)))
      (familyFree_bot_of_forall_ne_bot hpos)
  exact ⟨G.edgeSet.ncard, G, hsat, rfl⟩

/-- Whenever `familySatSet n ℱ` is nonempty, `familySat n ℱ` is attained by an `ℱ`-saturated graph
on `Fin n`. -/
theorem exists_isFamilySaturated_ncard_edgeSet_eq {n : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hne : (familySatSet n ℱ).Nonempty) :
    ∃ G : SimpleGraph (Fin n), IsFamilySaturated ℱ G ∧ G.edgeSet.ncard = familySat n ℱ :=
  Nat.sInf_mem hne

/-- Any `ℱ`-saturated graph on an `n`-vertex finite type gives an upper bound on
`familySat n ℱ`. -/
theorem familySat_le_of_isFamilySaturated [Fintype V] {n : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V}
    (hcard : Fintype.card V = n) (hsat : IsFamilySaturated ℱ G) :
    familySat n ℱ ≤ G.edgeSet.ncard := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  have hmem : G.edgeSet.ncard ∈ familySatSet n ℱ :=
    ⟨G.map e.toEmbedding, iso.isFamilySaturated_iff.mp hsat,
      (Set.ncard_congr' iso.mapEdgeSet).symm⟩
  exact Nat.sInf_le hmem

/-- If `familySatSet n ℱ` is nonempty and every `ℱ`-saturated graph on `Fin n` has at least `m`
edges, then `m ≤ familySat n ℱ`. -/
theorem le_familySat_of_forall_isFamilySaturated {n m : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hne : (familySatSet n ℱ).Nonempty)
    (hm : ∀ G : SimpleGraph (Fin n), IsFamilySaturated ℱ G → m ≤ G.edgeSet.ncard) :
    m ≤ familySat n ℱ :=
  le_csInf hne fun _ ⟨G, hsat, hEq⟩ ↦ hEq ▸ hm G hsat

/-- If `F` has at least one edge, then `graphSatSet n F` is nonempty for all `n`. -/
theorem graphSatSet_nonempty_of_ne_bot (n : ℕ) {F : SimpleGraph W} (hF : F ≠ ⊥) :
    (graphSatSet n F).Nonempty := by
  obtain ⟨G, _, hsat⟩ :=
    exists_isGraphSaturated_ge (G := (⊥ : SimpleGraph (Fin n))) (free_bot hF)
  exact ⟨G.edgeSet.ncard, G, hsat, rfl⟩

/-- Whenever `graphSatSet n F` is nonempty, `graphSat n F` is attained by an `F`-saturated graph on
`Fin n`. -/
theorem exists_isGraphSaturated_ncard_edgeSet_eq {n : ℕ} {F : SimpleGraph W}
    (hne : (graphSatSet n F).Nonempty) :
    ∃ G : SimpleGraph (Fin n), IsGraphSaturated F G ∧ G.edgeSet.ncard = graphSat n F :=
  Nat.sInf_mem hne

/-- Any `F`-saturated graph on an `n`-vertex finite type gives an upper bound on `graphSat n F`. -/
theorem graphSat_le_of_isGraphSaturated [Fintype V] {n : ℕ} {F : SimpleGraph W}
    {G : SimpleGraph V} (hcard : Fintype.card V = n) (hsat : IsGraphSaturated F G) :
    graphSat n F ≤ G.edgeSet.ncard := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  have hmem : G.edgeSet.ncard ∈ graphSatSet n F :=
    ⟨G.map e.toEmbedding, iso.isGraphSaturated_iff_right.mp hsat,
      (Set.ncard_congr' iso.mapEdgeSet).symm⟩
  exact Nat.sInf_le hmem

/-- If `graphSatSet n F` is nonempty and every `F`-saturated graph on `Fin n` has at least `m`
edges, then `m ≤ graphSat n F`. -/
theorem le_graphSat_of_forall_isGraphSaturated {n m : ℕ} {F : SimpleGraph W}
    (hne : (graphSatSet n F).Nonempty)
    (hm : ∀ G : SimpleGraph (Fin n), IsGraphSaturated F G → m ≤ G.edgeSet.ncard) :
    m ≤ graphSat n F :=
  le_csInf hne fun _ ⟨G, hsat, hEq⟩ ↦ hEq ▸ hm G hsat

/-- Isomorphic forbidden graphs have equal saturation numbers. -/
theorem graphSat_congr {n : ℕ} {F : SimpleGraph W} {F' : SimpleGraph W'} (e : F ≃g F') :
    graphSat n F = graphSat n F' := by
  have hset : graphSatSet n F = graphSatSet n F' := by
    ext k
    simp only [mem_graphSatSet_iff, e.isGraphSaturated_iff_left]
  rw [graphSat_def, graphSat_def, hset]

/-- The family saturation number for a singleton family `{⟨m, F⟩}` equals `graphSat n F`. -/
@[simp, grind =]
theorem familySat_singleton_eq_graphSat (n m : ℕ) (F : SimpleGraph (Fin m)) :
    familySat n {⟨m, F⟩} = graphSat n F := by
  have hset : familySatSet n {⟨m, F⟩} = graphSatSet n F := by
    ext k
    simp only [mem_familySatSet_iff, mem_graphSatSet_iff, isFamilySaturated_singleton_iff]
  rw [familySat_def, graphSat_def, hset]

end SaturationNumbers

/-! ### Kászonyi–Tuza Linear Upper Bound (1986) -/

section KaszonyiTuza

/-- Helper graph on `Fin n` in which vertices with index `< a` are universal (adjacent to all other
vertices) and vertices with index `≥ a` form an independent set. -/
private def splitUniversalGraph (n a : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x.val < a ∨ y.val < a)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma splitUniversalGraph_isVertexCover (n a : ℕ) :
    (splitUniversalGraph n a).IsVertexCover {x : Fin n | x.val < a} :=
  fun _ _ h ↦ h.2

private lemma card_lt_fin_eq (n a : ℕ) (ha : a ≤ n) :
    ({x : Fin n | x.val < a} : Set (Fin n)).ncard = a := by
  have hbij : Set.BijOn (fun x : Fin n ↦ x.val) {x : Fin n | x.val < a} (Set.Iio a) := by
    refine ⟨fun _ hx ↦ hx, fun _ _ _ _ h ↦ Fin.ext h, fun k hk ↦ ?_⟩
    exact ⟨⟨k, lt_of_lt_of_le hk ha⟩, hk, rfl⟩
  rw [hbij.ncard_eq, show (Set.Iio a : Set ℕ) = (Finset.range a : Set ℕ) by ext k; simp,
    Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_edgeSet_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n * n := by
  classical
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hcard]
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, n :=
    Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le.trans (by simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdeg
  omega

/-- If `H` extends `splitUniversalGraph n (u - 1)` and is `F₀`-free where `F₀` on `Fin m` has a
vertex cover `S` of size `u ≥ 1`, then every vertex `x` outside `A = {i | i.val < u - 1}` has
fewer than `m - u` neighbors in `H` outside `A`. -/
private lemma card_neighbors_outside_lt
    {n m u : ℕ} {F₀ : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hu : 1 ≤ u)
    (hsub : splitUniversalGraph n (u - 1) ≤ H)
    (hfree : F₀.Free H)
    {S : Set (Fin m)} (hScard : S.ncard = u) (hSvc : F₀.IsVertexCover S)
    {x : Fin n} (hx : ¬ x.val < u - 1) :
    ({y : Fin n | ¬ y.val < u - 1 ∧ H.Adj x y} : Set (Fin n)).ncard < m - u := by
  by_contra hge
  set A : Set (Fin n) := {i : Fin n | i.val < u - 1}
  set N : Set (Fin n) := {y : Fin n | ¬ y.val < u - 1 ∧ H.Adj x y}
  have hgeN : m - u ≤ N.ncard := Nat.le_of_not_lt hge
  have hSnonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Set.ncard_empty] at hScard
    omega
  obtain ⟨v₀, hv₀⟩ := hSnonempty
  have hSdiff_card : (S \ {v₀}).ncard = u - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hv₀, hScard]
  have hAcard : A.ncard = u - 1 := card_lt_fin_eq n (u - 1) (by omega)
  have hCompl_card : (Sᶜ : Set (Fin m)).ncard = m - u := by
    have hadd := Set.ncard_add_ncard_compl S
    rw [hScard, Nat.card_eq_fintype_card, Fintype.card_fin] at hadd
    omega
  -- Bijection from `S \ {v₀}` to `A`
  classical
  have hEquivA : Nonempty (↥(S \ {v₀}) ≃ ↥A) := by
    refine Fintype.card_eq.mp ?_
    have h1 : Fintype.card ↥(S \ {v₀}) = (S \ {v₀}).ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have h2 : Fintype.card ↥A = A.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  obtain ⟨eA⟩ := hEquivA
  -- Injection from `Sᶜ` into `N`
  have hEmbN : Nonempty (↥(Sᶜ : Set (Fin m)) ↪ ↥N) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have h1 : Fintype.card ↥(Sᶜ : Set (Fin m)) = (Sᶜ : Set (Fin m)).ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have h2 : Fintype.card ↥N = N.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  obtain ⟨eN⟩ := hEmbN
  -- Build a copy of `F₀` inside `H`
  let f : Fin m → Fin n := fun w ↦
    if hw : w = v₀ then x
    else if hS : w ∈ S then (eA ⟨w, hS, hw⟩).val
    else (eN ⟨w, hS⟩).val
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hEq
    by_cases h1 : w₁ = v₀ <;> by_cases h2 : w₂ = v₀
    · exact h1.trans h2.symm
    · exfalso
      simp only [f, h1, ↓reduceDIte, h2] at hEq
      split_ifs at hEq with h2S
      · exact hx (hEq ▸ (eA ⟨w₂, h2S, h2⟩).property)
      · exact H.loopless.irrefl x (hEq ▸ (eN ⟨w₂, h2S⟩).property.2)
    · exfalso
      simp only [f, h1, ↓reduceDIte, h2] at hEq
      split_ifs at hEq with h1S
      · exact hx (hEq.symm ▸ (eA ⟨w₁, h1S, h1⟩).property)
      · exact H.loopless.irrefl x (hEq.symm ▸ (eN ⟨w₁, h1S⟩).property.2)
    · simp only [f, h1, ↓reduceDIte, h2] at hEq
      split_ifs at hEq with h1S h2S h2S
      · have hsubEq : eA ⟨w₁, h1S, h1⟩ = eA ⟨w₂, h2S, h2⟩ := Subtype.ext hEq
        exact congrArg Subtype.val (eA.injective hsubEq)
      · exact absurd (hEq ▸ (eA ⟨w₁, h1S, h1⟩).property) (eN ⟨w₂, h2S⟩).property.1
      · exact absurd (hEq.symm ▸ (eA ⟨w₂, h2S, h2⟩).property) (eN ⟨w₁, h1S⟩).property.1
      · have hsubEq : eN ⟨w₁, h1S⟩ = eN ⟨w₂, h2S⟩ := Subtype.ext hEq
        exact congrArg Subtype.val (eN.injective hsubEq)
  have hf_adj : ∀ {w₁ w₂ : Fin m}, F₀.Adj w₁ w₂ → H.Adj (f w₁) (f w₂) := by
    intro w₁ w₂ hadj
    have hne_w : w₁ ≠ w₂ := hadj.ne
    have hne_f : f w₁ ≠ f w₂ := fun h ↦ hne_w (hf_inj h)
    have hcov : w₁ ∈ S ∨ w₂ ∈ S := hSvc hadj
    by_cases h1 : w₁ = v₀
    · have h2 : w₂ ≠ v₀ := fun h ↦ hne_w (h1.trans h.symm)
      by_cases h2S : w₂ ∈ S
      · have h2A : (f w₂).val < u - 1 := by
          have hmem : (eA ⟨w₂, h2S, h2⟩).val.val < u - 1 := (eA ⟨w₂, h2S, h2⟩).property
          simpa [f, h2, h2S] using hmem
        exact hsub ⟨hne_f, Or.inr h2A⟩
      · have h2N := (eN ⟨w₂, h2S⟩).property.2
        simpa [f, h1, h2, h2S] using h2N
    · by_cases h2 : w₂ = v₀
      · by_cases h1S : w₁ ∈ S
        · have h1A : (f w₁).val < u - 1 := by
            have hmem : (eA ⟨w₁, h1S, h1⟩).val.val < u - 1 := (eA ⟨w₁, h1S, h1⟩).property
            simpa [f, h1, h1S] using hmem
          exact hsub ⟨hne_f, Or.inl h1A⟩
        · have h1N := (eN ⟨w₁, h1S⟩).property.2
          simpa [f, h1, h2, h1S] using h1N.symm
      · rcases hcov with h1S | h2S
        · have h1A : (f w₁).val < u - 1 := by
            have hmem : (eA ⟨w₁, h1S, h1⟩).val.val < u - 1 := (eA ⟨w₁, h1S, h1⟩).property
            simpa [f, h1, h1S] using hmem
          exact hsub ⟨hne_f, Or.inl h1A⟩
        · have h2A : (f w₂).val < u - 1 := by
            have hmem : (eA ⟨w₂, h2S, h2⟩).val.val < u - 1 := (eA ⟨w₂, h2S, h2⟩).property
            simpa [f, h2, h2S] using hmem
          exact hsub ⟨hne_f, Or.inr h2A⟩
  exact hfree ⟨⟨f, hf_adj⟩, hf_inj⟩

/-- **Kászonyi–Tuza Linear Upper Bound (1986)**: for every nonempty family `ℱ` of finite simple
graphs each having at least one edge, there is a constant `C : ℕ` such that
`familySat n ℱ ≤ C * n` for all `n : ℕ`. -/
theorem exists_familySat_le_mul (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (hne : ℱ.Nonempty) (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥) :
    ∃ C : ℕ, ∀ n : ℕ, familySat n ℱ ≤ C * n := by
  let U : Set ℕ := {k : ℕ | ∃ F ∈ ℱ, F.2.vertexCoverNum = (k : ℕ∞)}
  have hUne : U.Nonempty := by
    obtain ⟨F, hF⟩ := hne
    have hneTop : F.2.vertexCoverNum ≠ ⊤ := vertexCoverNum_ne_top_of_finite
    refine ⟨F.2.vertexCoverNum.toNat, F, hF, (ENat.natCast_toNat hneTop).symm⟩
  let u : ℕ := sInf U
  have huMem : u ∈ U := Nat.sInf_mem hUne
  obtain ⟨F₀, hF₀mem, hF₀vc⟩ := huMem
  have hu_pos : 1 ≤ u := by
    by_contra hu0
    have hzero : u = 0 := by omega
    rw [hzero, Nat.cast_zero, vertexCoverNum_eq_zero] at hF₀vc
    exact hpos F₀ hF₀mem hF₀vc
  have hu_le : ∀ F ∈ ℱ, (u : ℕ∞) ≤ F.2.vertexCoverNum := by
    intro F hF
    have hneTop : F.2.vertexCoverNum ≠ ⊤ := vertexCoverNum_ne_top_of_finite
    have hmem : F.2.vertexCoverNum.toNat ∈ U := ⟨F, hF, (ENat.natCast_toNat hneTop).symm⟩
    have hle : u ≤ F.2.vertexCoverNum.toNat := Nat.sInf_le hmem
    rw [← ENat.natCast_toNat hneTop]
    exact Nat.cast_le.mpr hle
  obtain ⟨S, hSencard, hSvc⟩ := vertexCoverNum_exists F₀.2
  have hScard : S.ncard = u := by
    rw [hF₀vc] at hSencard
    simpa [Set.ncard_def] using congrArg ENat.toNat hSencard
  refine ⟨u + F₀.1, fun n ↦ ?_⟩
  by_cases hn : n < u
  · obtain ⟨G, _, hsat⟩ :=
      exists_isFamilySaturated_ge (G := (⊥ : SimpleGraph (Fin n)))
        (familyFree_bot_of_forall_ne_bot hpos)
    calc
      familySat n ℱ ≤ G.edgeSet.ncard := familySat_le_of_isFamilySaturated (Fintype.card_fin n) hsat
      _ ≤ n * n := ncard_edgeSet_le_sq G
      _ ≤ (u + F₀.1) * n := Nat.mul_le_mul_right n (by omega)
  · push Not at hn
    let H₀ : SimpleGraph (Fin n) := splitUniversalGraph n (u - 1)
    have hH₀_free : FamilyFree ℱ H₀ := by
      intro F hF hFH₀
      have hvc_le : F.2.vertexCoverNum ≤ H₀.vertexCoverNum :=
        hFH₀.vertexCoverNum_le_vertexCoverNum
      have hH₀_vc : H₀.vertexCoverNum ≤ ((u - 1 : ℕ) : ℕ∞) := by
        calc
          H₀.vertexCoverNum ≤ ({x : Fin n | x.val < u - 1} : Set (Fin n)).encard :=
            (splitUniversalGraph_isVertexCover n (u - 1)).vertexCoverNum_le
          _ = (({x : Fin n | x.val < u - 1} : Set (Fin n)).ncard : ℕ∞) :=
            ((Set.toFinite _).cast_ncard_eq).symm
          _ = ((u - 1 : ℕ) : ℕ∞) := by rw [card_lt_fin_eq n (u - 1) (by omega)]
      have hcontra : (u : ℕ∞) ≤ ((u - 1 : ℕ) : ℕ∞) :=
        (hu_le F hF).trans (hvc_le.trans hH₀_vc)
      have hnat : u ≤ u - 1 := Nat.cast_le.mp hcontra
      omega
    obtain ⟨H, hH₀H, hHsat⟩ := exists_isFamilySaturated_ge hH₀_free
    have hH_edges : H.edgeSet.ncard ≤ (u + F₀.1) * n := by
      classical
      have hcard : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]
      rw [hcard]
      -- Bound `2 * #H.edgeFinset = ∑ v, H.degree v` by splitting vertices into `A` and `Aᶜ`.
      have hhand := H.sum_degrees_eq_twice_card_edges
      let Afin : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.val < u - 1)
      have hAfin_card : Afin.card = u - 1 := by
        have hcoe : (Afin : Set (Fin n)) = {x : Fin n | x.val < u - 1} := by
          ext x; simp [Afin]
        rw [← Set.ncard_coe_finset, hcoe, card_lt_fin_eq n (u - 1) (by omega)]
      -- Each vertex `x ∉ Afin` has degree at most `(u - 1) + (F₀.1 - u)`
      have hdeg_outside : ∀ x : Fin n, ¬ x.val < u - 1 → H.degree x ≤ (u - 1) + (F₀.1 - u) := by
        intro x hx
        have hsub_nbr : H.neighborFinset x ⊆
            Afin ∪ (Finset.univ.filter (fun y : Fin n ↦ ¬ y.val < u - 1 ∧ H.Adj x y)) := by
          intro y hy
          rw [mem_neighborFinset] at hy
          by_cases hyA : y.val < u - 1
          · exact Finset.mem_union_left _ (by simp [Afin, hyA])
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, hy⟩)
        have hNlt := card_neighbors_outside_lt hu_pos hH₀H (hHsat.1 F₀ hF₀mem) hScard hSvc hx
        have hNcard : (Finset.univ.filter (fun y : Fin n ↦ ¬ y.val < u - 1 ∧ H.Adj x y)).card <
            F₀.1 - u := by
          have hcoe :
              ((Finset.univ.filter (fun y : Fin n ↦ ¬ y.val < u - 1 ∧ H.Adj x y)) : Set (Fin n)) =
                {y : Fin n | ¬ y.val < u - 1 ∧ H.Adj x y} := by
            ext y; simp
          rw [← Set.ncard_coe_finset, hcoe]
          exact hNlt
        calc
          H.degree x = (H.neighborFinset x).card := (H.card_neighborFinset_eq_degree x).symm
          _ ≤ (Afin ∪ Finset.univ.filter (fun y : Fin n ↦ ¬ y.val < u - 1 ∧ H.Adj x y)).card :=
            Finset.card_le_card hsub_nbr
          _ ≤ Afin.card +
              (Finset.univ.filter (fun y : Fin n ↦ ¬ y.val < u - 1 ∧ H.Adj x y)).card :=
            Finset.card_union_le _ _
          _ ≤ (u - 1) + (F₀.1 - u) := by omega
      have hsum_split :
          ∑ v : Fin n, H.degree v =
            (∑ v ∈ Afin, H.degree v) + (∑ v ∈ Afinᶜ, H.degree v) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hsumA : ∑ v ∈ Afin, H.degree v ≤ (u - 1) * n := by
        calc
          ∑ v ∈ Afin, H.degree v ≤ ∑ _v ∈ Afin, n :=
            Finset.sum_le_sum fun v _ ↦ (H.degree_lt_card_verts v).le.trans (by simp)
          _ = Afin.card * n := by simp
          _ = (u - 1) * n := by rw [hAfin_card]
      have hsumAc : ∑ v ∈ Afinᶜ, H.degree v ≤ ((u - 1) + (F₀.1 - u)) * n := by
        calc
          ∑ v ∈ Afinᶜ, H.degree v ≤ ∑ _v ∈ Afinᶜ, ((u - 1) + (F₀.1 - u)) :=
            Finset.sum_le_sum fun v hv ↦ hdeg_outside v (by simpa [Afin] using hv)
          _ = Afinᶜ.card * ((u - 1) + (F₀.1 - u)) := by simp
          _ ≤ n * ((u - 1) + (F₀.1 - u)) :=
            Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
          _ = ((u - 1) + (F₀.1 - u)) * n := Nat.mul_comm _ _
      have hbound : 2 * H.edgeFinset.card ≤ 2 * ((u + F₀.1) * n) := by
        have h1 : 2 * H.edgeFinset.card ≤ (u - 1) * n + ((u - 1) + (F₀.1 - u)) * n := by
          omega
        have h2 : (u - 1) + ((u - 1) + (F₀.1 - u)) ≤ 2 * (u + F₀.1) := by omega
        calc
          2 * H.edgeFinset.card ≤ (u - 1) * n + ((u - 1) + (F₀.1 - u)) * n := h1
          _ = ((u - 1) + ((u - 1) + (F₀.1 - u))) * n := (Nat.add_mul _ _ _).symm
          _ ≤ (2 * (u + F₀.1)) * n := Nat.mul_le_mul_right n h2
          _ = 2 * ((u + F₀.1) * n) := Nat.mul_assoc _ _ _
      omega
    exact (familySat_le_of_isFamilySaturated (Fintype.card_fin n) hHsat).trans hH_edges

/-- Asymptotic form of the Kászonyi–Tuza theorem: for every nonempty family `ℱ` of finite simple
graphs with at least one edge each, `familySat n ℱ = O(n)` as `n → ∞`. -/
theorem isBigO_familySat (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (hne : ℱ.Nonempty) (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥) :
    (fun n : ℕ ↦ (familySat n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_familySat_le_mul ℱ hne hpos
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hC n

end KaszonyiTuza

/-! ### Tuza's Saturation Conjecture (1986) -/

section TuzaConjecture

/-- **Tuza's Saturation Conjecture** (Tuza, 1986, Conjecture 10): for every finite simple graph `F`
with at least one edge, the normalized saturation number `graphSat n F / n` converges to a finite
limit as `n → ∞`. -/
def TuzaSaturationConjecture : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)), F ≠ ⊥ →
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ)) Filter.atTop (nhds L)

/-- Definitional unfolding of `SimpleGraph.TuzaSaturationConjecture`. -/
theorem tuzaSaturationConjecture_def :
    TuzaSaturationConjecture =
      (∀ (m : ℕ) (F : SimpleGraph (Fin m)), F ≠ ⊥ →
        ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ))
          Filter.atTop (nhds L)) :=
  rfl

/-- Logical characterization of `SimpleGraph.TuzaSaturationConjecture`. -/
@[simp, grind =]
theorem tuzaSaturationConjecture_iff :
    TuzaSaturationConjecture ↔
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)), F ≠ ⊥ →
        ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ))
          Filter.atTop (nhds L) :=
  Iff.rfl

end TuzaConjecture

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The empty graph on any vertex type is `K₂`-saturated. -/
theorem isGraphSaturated_completeGraph_two_bot {V : Type*} :
    IsGraphSaturated (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph V) := by
  refine ⟨free_bot ?_, fun u v hne _ ↦ ?_⟩
  · intro hbot
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  · refine ⟨⟨fun i ↦ if i = 0 then u else v, ?_⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
      · exact Or.inr ((edge_adj (s := u) (t := v) v u).mpr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩)
      · exact (hab rfl).elim
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · simp only at hab
        exact absurd hab hne
      · simp only at hab
        exact absurd hab.symm hne
      · rfl

/-- For every `n : ℕ`, `graphSat n K₂ = 0`. -/
theorem graphSat_completeGraph_two (n : ℕ) :
    graphSat n (⊤ : SimpleGraph (Fin 2)) = 0 := by
  have hle : graphSat n (⊤ : SimpleGraph (Fin 2)) ≤ (⊥ : SimpleGraph (Fin n)).edgeSet.ncard :=
    graphSat_le_of_isGraphSaturated (Fintype.card_fin n) isGraphSaturated_completeGraph_two_bot
  simpa using hle

/-- For every `n ≥ 1`, the star graph centered at `0 : Fin n` is `K₃`-saturated. -/
theorem isGraphSaturated_completeGraph_three_starGraph {n : ℕ} (hn : 1 ≤ n) :
    IsGraphSaturated (⊤ : SimpleGraph (Fin 3)) (starGraph (⟨0, hn⟩ : Fin n)) := by
  set r : Fin n := ⟨0, hn⟩
  refine ⟨(cliqueFree_iff_free_top_fin (n := 3)).mp (cliqueFree_starGraph_three r),
    fun u v hne hadj ↦ ?_⟩
  have hur : u ≠ r := by
    intro h
    subst h
    exact hadj (starGraph_center_adj hne)
  have hvr : v ≠ r := by
    intro h
    subst h
    exact hadj (starGraph_center_adj' hne.symm)
  let f : Fin 3 → Fin n := ![r, u, v]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f, hne, hur, hvr, hur.symm, hvr.symm, hne.symm] at hab ⊢
  have hf_adj : ∀ {a b : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj a b →
      (starGraph r ⊔ SimpleGraph.edge u v).Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact Or.inl (starGraph_center_adj hur.symm)
    · exact Or.inl (starGraph_center_adj hvr.symm)
    · exact Or.inl (starGraph_center_adj' hur.symm)
    · exact (hab rfl).elim
    · exact Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    · exact Or.inl (starGraph_center_adj' hvr.symm)
    · exact Or.inr ((edge_adj (s := u) (t := v) v u).mpr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩)
    · exact (hab rfl).elim
  exact ⟨⟨f, hf_adj⟩, hf_inj⟩

/-- Negative witness: the empty graph on `Fin 3` is not `K₃`-saturated. -/
theorem not_isGraphSaturated_completeGraph_three_bot_fin_three :
    ¬ IsGraphSaturated (⊤ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 3)) := by
  intro hsat
  have hcopy : (⊤ : SimpleGraph (Fin 3)) ⊑
      ((⊥ : SimpleGraph (Fin 3)) ⊔ SimpleGraph.edge (0 : Fin 3) 1) :=
    hsat.2 (by decide) (by simp)
  obtain ⟨f, hfinj⟩ := hcopy
  have h01 := f.map_rel (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h02 := f.map_rel (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  have h12 := f.map_rel (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  simp only [bot_sup_eq, edge_adj] at h01 h02 h12
  have hne01 : f 0 ≠ f 1 := fun h ↦ by cases hfinj h
  have hne02 : f 0 ≠ f 2 := fun h ↦ by cases hfinj h
  have hne12 : f 1 ≠ f 2 := fun h ↦ by cases hfinj h
  rcases h01.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h02.1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    simp_all

/-- Exact witness value: `graphSat 3 K₃ = 2`. -/
theorem graphSat_three_completeGraph_three :
    graphSat 3 (⊤ : SimpleGraph (Fin 3)) = 2 := by
  have hK3_ne_bot : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  have hupper : graphSat 3 (⊤ : SimpleGraph (Fin 3)) ≤ 2 := by
    have hsat := isGraphSaturated_completeGraph_three_starGraph (n := 3) (by decide)
    have hle := graphSat_le_of_isGraphSaturated (Fintype.card_fin 3) hsat
    have htree := isTree_starGraph (⟨0, by decide⟩ : Fin 3)
    have hncard := htree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hncard
    omega
  have hlower : 2 ≤ graphSat 3 (⊤ : SimpleGraph (Fin 3)) := by
    refine le_graphSat_of_forall_isGraphSaturated
      (graphSatSet_nonempty_of_ne_bot 3 hK3_ne_bot) fun G hsat ↦ ?_
    by_contra hlt
    push Not at hlt
    have hnot_top : G ≠ ⊤ := by
      intro htop
      exact hsat.1 (htop ▸ IsContained.refl _)
    have hmiss : ∃ u v : Fin 3, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hall
      push Not at hall
      apply hnot_top
      ext u v
      simp only [top_adj]
      exact ⟨fun h ↦ h.ne, fun h ↦ hall u v h⟩
    obtain ⟨u, v, hne, hadj⟩ := hmiss
    obtain ⟨f⟩ := hsat.2 hne hadj
    classical
    have hcard_top : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    have hcard_le : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ≤
        (G ⊔ SimpleGraph.edge u v).edgeFinset.card := by
      have hcard_f : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet ≤
          Fintype.card (G ⊔ SimpleGraph.edge u v).edgeSet :=
        Fintype.card_le_of_embedding f.mapEdgeSet
      rw [← Set.toFinset_card, ← Set.toFinset_card] at hcard_f
      simpa [edgeFinset] using hcard_f
    have hcard_sup : (G ⊔ SimpleGraph.edge u v).edgeFinset.card = G.edgeFinset.card + 1 :=
      G.card_edgeFinset_sup_edge hadj hne
    have hGcard : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    omega
  omega

end Witnesses

end SimpleGraph
