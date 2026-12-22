module

public import PaperLib.Combinatorics.SimpleGraph.ImproperColoring
public import PaperLib.Combinatorics.SimpleGraph.VertexArboricity.EquitableThreshold
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Bounded-Degree Tree-Colorings and Equitable Vertex Arboricity

This module formalizes Wu–Zhang–Li's $(t, k)$-tree-colorings, equitable $(t, k)$-tree-colorings,
equitable vertex $k$-arboricity $\mathrm{va}_k^=(G)$, and strong equitable vertex $k$-arboricity
$\mathrm{va}_k^\equiv(G)$ on simple graphs:

1. **$(t, k)$-tree-colorings and equitable vertex $k$-arboricity**:
   `SimpleGraph.IsTreeColoring`, `SimpleGraph.IsEquitableTreeColoring`,
   `SimpleGraph.EquitablyTreeColorable`, `SimpleGraph.equitableVertexArboricity`, and
   `SimpleGraph.strongEquitableVertexArboricity`.
2. **Equivalent characterizations and specialization at $k = 0$**:
   equivalence of componentwise tree-and-degree conditions with global acyclicity of color classes
   plus monochromatic neighborhood bounds (`(G.monoNeighborSet f v).encard ≤ k`), `k`-improper
   coloring (`SimpleGraph.IsImproperColoring`), finite induced `maxDegree ≤ k` bounds, and
   componentwise `maxDegree ≤ k` bounds; reduction at `k = 0` to proper colorings,
   `SimpleGraph.EquitablyColorable`, `SimpleGraph.equitableChromaticNumber`, and
   `SimpleGraph.equitableChromaticThreshold`.
3. **Monotonicity, threshold criteria, and $K_4$ sharpness witnesses**:
   existence above `Nat.card V`, threshold order characterization and contrapositive lower-bound
   criterion, sandwich bounds, antitonicity in `k`, spanning-subgraph monotonicity, isomorphism
   invariance, zero characterizations, and exact values on `⊤ : SimpleGraph (Fin 4)` ($K_4$).

## Main declarations

* **Predicates and arboricity invariants**: `SimpleGraph.IsTreeColoring` (`_def`, `_iff`),
  `SimpleGraph.IsEquitableTreeColoring` (`_def`, `_iff`), `SimpleGraph.EquitablyTreeColorable`
  (`_def`, `_iff`), `SimpleGraph.equitableVertexArboricity` (`_def`),
  `SimpleGraph.strongEquitableVertexArboricity` (`_def`).
* **Characterizations and $k = 0$ specialization**:
  `SimpleGraph.isTreeColoring_iff_induce_isAcyclic_and_encard_monoNeighborSet_le`,
  `SimpleGraph.isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring`,
  `SimpleGraph.isTreeColoring_iff_induce_isAcyclic_and_maxDegree_le`,
  `SimpleGraph.isTreeColoring_iff_connectedComponent_isTree_and_maxDegree_le`,
  `SimpleGraph.isTreeColoring_zero_iff`, `SimpleGraph.equitablyTreeColorable_zero_iff`,
  `SimpleGraph.equitableVertexArboricity_zero`, `SimpleGraph.coe_equitableVertexArboricity_zero`,
  `SimpleGraph.strongEquitableVertexArboricity_zero`.
* **Monotonicity, bounds, and $K_4$ witnesses**:
  `SimpleGraph.equitablyTreeColorable_of_natCard_le`,
  `SimpleGraph.strongEquitableVertexArboricity_le_iff`,
  `SimpleGraph.lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable`,
  `SimpleGraph.equitableVertexArboricity_le_strongEquitableVertexArboricity`,
  `SimpleGraph.strongEquitableVertexArboricity_le_natCard`,
  `SimpleGraph.equitableVertexArboricity_anti`, `SimpleGraph.strongEquitableVertexArboricity_anti`,
  `SimpleGraph.equitableVertexArboricity_mono`, `SimpleGraph.strongEquitableVertexArboricity_mono`,
  `SimpleGraph.Iso.equitablyTreeColorable_iff`, `SimpleGraph.Iso.equitableVertexArboricity_eq`,
  `SimpleGraph.Iso.strongEquitableVertexArboricity_eq`,
  `SimpleGraph.equitableVertexArboricity_eq_zero_iff`,
  `SimpleGraph.strongEquitableVertexArboricity_eq_zero_iff`,
  `SimpleGraph.equitableVertexArboricity_top_fin_four_zero`,
  `SimpleGraph.strongEquitableVertexArboricity_top_fin_four_zero`,
  `SimpleGraph.equitableVertexArboricity_top_fin_four_of_one_le`,
  `SimpleGraph.strongEquitableVertexArboricity_top_fin_four_of_one_le`.

## References

* Zhiwei Guo, Haixing Zhao, Yaping Mao, *On the equitable vertex arboricity of complete
  tripartite graphs*, arXiv:1506.03530 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section Defs

variable {V C : Type*}

/-- A map `f : V → C` is a *`k`-tree-coloring* of `G` if every connected component `T` of every
color-class induced subgraph `G.induce (f ⁻¹' {i})` is a tree in which every vertex has extended
neighborhood cardinality at most `k`. -/
def IsTreeColoring (G : SimpleGraph V) (k : ℕ) (f : V → C) : Prop :=
  ∀ (i : C) (T : (G.induce (f ⁻¹' {i})).ConnectedComponent),
    ((G.induce (f ⁻¹' {i})).induce T.supp).IsTree ∧
      ∀ v : T.supp, (((G.induce (f ⁻¹' {i})).induce T.supp).neighborSet v).encard ≤ k

/-- Definitional unfolding of `SimpleGraph.IsTreeColoring`. -/
theorem isTreeColoring_def (G : SimpleGraph V) (k : ℕ) (f : V → C) :
    G.IsTreeColoring k f =
      ∀ (i : C) (T : (G.induce (f ⁻¹' {i})).ConnectedComponent),
        ((G.induce (f ⁻¹' {i})).induce T.supp).IsTree ∧
          ∀ v : T.supp, (((G.induce (f ⁻¹' {i})).induce T.supp).neighborSet v).encard ≤ k := rfl

@[simp, grind =] theorem isTreeColoring_iff {G : SimpleGraph V} {k : ℕ} {f : V → C} :
    G.IsTreeColoring k f ↔
      ∀ (i : C) (T : (G.induce (f ⁻¹' {i})).ConnectedComponent),
        ((G.induce (f ⁻¹' {i})).induce T.supp).IsTree ∧
          ∀ v : T.supp, (((G.induce (f ⁻¹' {i})).induce T.supp).neighborSet v).encard ≤ k :=
  Iff.rfl

/-- A map `f : V → C` is an *equitable `k`-tree-coloring* of `G` if `f` is both an equitable
vertex map (`Function.IsEquitableMap f`) and a `k`-tree-coloring of `G`. -/
def IsEquitableTreeColoring (G : SimpleGraph V) (k : ℕ) (f : V → C) : Prop :=
  Function.IsEquitableMap f ∧ G.IsTreeColoring k f

/-- Definitional unfolding of `SimpleGraph.IsEquitableTreeColoring`. -/
theorem isEquitableTreeColoring_def (G : SimpleGraph V) (k : ℕ) (f : V → C) :
    G.IsEquitableTreeColoring k f = (Function.IsEquitableMap f ∧ G.IsTreeColoring k f) := rfl

@[simp, grind =] theorem isEquitableTreeColoring_iff {G : SimpleGraph V} {k : ℕ} {f : V → C} :
    G.IsEquitableTreeColoring k f ↔ Function.IsEquitableMap f ∧ G.IsTreeColoring k f := Iff.rfl

/-- A simple graph `G` is *equitably `(t, k)`-tree-colorable* if it admits an equitable
`k`-tree-coloring into `Fin t`. -/
def EquitablyTreeColorable (G : SimpleGraph V) (t k : ℕ) : Prop :=
  ∃ f : V → Fin t, G.IsEquitableTreeColoring k f

/-- Definitional unfolding of `SimpleGraph.EquitablyTreeColorable`. -/
theorem equitablyTreeColorable_def (G : SimpleGraph V) (t k : ℕ) :
    G.EquitablyTreeColorable t k = ∃ f : V → Fin t, G.IsEquitableTreeColoring k f := rfl

@[simp, grind =] theorem equitablyTreeColorable_iff {G : SimpleGraph V} {t k : ℕ} :
    G.EquitablyTreeColorable t k ↔ ∃ f : V → Fin t, G.IsEquitableTreeColoring k f := Iff.rfl

end Defs

section Characterizations

variable {V W C : Type*}

private lemma isAcyclic_iff_forall_connectedComponent_isTree {U : Type*} (H : SimpleGraph U) :
    H.IsAcyclic ↔ ∀ T : H.ConnectedComponent, (H.induce T.supp).IsTree := by
  refine ⟨fun h T ↦ h.isTree_connectedComponent T, fun h u p hp ↦ ?_⟩
  let T := H.connectedComponentMk u
  have hw : ∀ x ∈ p.support, x ∈ T.supp := fun x hx ↦
    ConnectedComponent.sound (p.reachable_of_mem_support hx p.start_mem_support)
  exact (h T).isAcyclic (p.induce T.supp hw) (.of_map (by rwa [Walk.map_induce]))

private lemma encard_neighborSet_induce_supp_eq (G : SimpleGraph V) (f : V → C) (i : C)
    (T : (G.induce (f ⁻¹' {i})).ConnectedComponent) (v : T.supp) :
    (((G.induce (f ⁻¹' {i})).induce T.supp).neighborSet v).encard =
      (G.monoNeighborSet f v.val.val).encard := by
  let φ : T.supp → V := fun x ↦ x.val.val
  have hφ : Function.Injective φ := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  rw [← hφ.encard_image]
  congr 1; ext w
  simp only [φ, Set.mem_image, mem_neighborSet, induce_adj, mem_monoNeighborSet_iff]
  constructor
  · rintro ⟨x, hadj, rfl⟩
    exact ⟨hadj, x.val.property.trans v.val.property.symm⟩
  · rintro ⟨hadj, hfw⟩
    let u : f ⁻¹' {i} := ⟨w, hfw.trans v.val.property⟩
    exact ⟨⟨u, T.mem_supp_of_adj_mem_supp v.property hadj⟩, hadj, rfl⟩

private lemma encard_le_natCast_iff_finite_and_ncard_le {α : Type*} {S : Set α} {k : ℕ} :
    S.encard ≤ (k : ℕ∞) ↔ S.Finite ∧ S.ncard ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨hfin, hle⟩ ↦ ?_⟩
  · have hfin : S.Finite := Set.encard_lt_top_iff.mp (lt_of_le_of_lt h (ENat.natCast_lt_top k))
    exact ⟨hfin, Nat.cast_le.mp (hfin.cast_ncard_eq.trans_le h)⟩
  · rw [← hfin.cast_ncard_eq, Nat.cast_le]; exact hle

/-- Componentwise-vs.-global characterization of `SimpleGraph.IsTreeColoring`: `f` is a
`k`-tree-coloring of `G` iff every color class `G.induce (f ⁻¹' {i})` is acyclic and every vertex
has `(G.monoNeighborSet f v).encard ≤ k`. -/
theorem isTreeColoring_iff_induce_isAcyclic_and_encard_monoNeighborSet_le {G : SimpleGraph V}
    {k : ℕ} {f : V → C} :
    G.IsTreeColoring k f ↔
      (∀ i : C, (G.induce (f ⁻¹' {i})).IsAcyclic) ∧
        ∀ v : V, (G.monoNeighborSet f v).encard ≤ k := by
  rw [isTreeColoring_def]
  refine ⟨fun h ↦ ⟨fun i ↦ (isAcyclic_iff_forall_connectedComponent_isTree _).mpr fun T ↦
      (h i T).1, fun x ↦ ?_⟩,
    fun ⟨hacyc, hmono⟩ i T ↦ ⟨(isAcyclic_iff_forall_connectedComponent_isTree _).mp (hacyc i) T,
      fun v ↦ ?_⟩⟩
  · let u : f ⁻¹' {f x} := ⟨x, rfl⟩
    let T := (G.induce (f ⁻¹' {f x})).connectedComponentMk u
    have hu : u ∈ T.supp := by simp [T]
    have hv := (h (f x) T).2 ⟨u, hu⟩
    rwa [encard_neighborSet_induce_supp_eq] at hv
  · rw [encard_neighborSet_induce_supp_eq]
    exact hmono v.val.val

/-- Characterization of `SimpleGraph.IsTreeColoring` via acyclic color classes and `k`-improper
coloring (`SimpleGraph.IsImproperColoring`). -/
theorem isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring {G : SimpleGraph V} {k : ℕ}
    {f : V → C} :
    G.IsTreeColoring k f ↔
      (∀ i : C, (G.induce (f ⁻¹' {i})).IsAcyclic) ∧ G.IsImproperColoring k f := by
  rw [isTreeColoring_iff_induce_isAcyclic_and_encard_monoNeighborSet_le, isImproperColoring_iff]
  simp_rw [encard_le_natCast_iff_finite_and_ncard_le]

/-- Finite-graph characterization of `SimpleGraph.IsTreeColoring` via acyclicity and
`maxDegree ≤ k` of every induced color class `G.induce {v : V | f v = i}`. -/
theorem isTreeColoring_iff_induce_isAcyclic_and_maxDegree_le [Fintype V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {f : V → C} :
    G.IsTreeColoring k f ↔
      ∀ i : C, (G.induce {v : V | f v = i}).IsAcyclic ∧
        (G.induce {v : V | f v = i}).maxDegree ≤ k := by
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring,
    isImproperColoring_iff_forall_maxDegree_induce_le, ← forall_and]
  rfl

/-- Finite-graph componentwise characterization of `SimpleGraph.IsTreeColoring` via `IsTree` and
`maxDegree ≤ k` on every connected component `T` of every induced color class. -/
theorem isTreeColoring_iff_connectedComponent_isTree_and_maxDegree_le [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {f : V → C} :
    G.IsTreeColoring k f ↔
      ∀ (i : C) (T : (G.induce (f ⁻¹' {i})).ConnectedComponent) [Fintype T.supp],
        ((G.induce (f ⁻¹' {i})).induce T.supp).IsTree ∧
          ((G.induce (f ⁻¹' {i})).induce T.supp).maxDegree ≤ k := by
  rw [isTreeColoring_def]
  refine forall_congr' fun i ↦ forall_congr' fun T ↦ ?_
  have hdeg : ∀ (_ : Fintype T.supp) (v : T.supp),
      ((((G.induce (f ⁻¹' {i})).induce T.supp).neighborSet v).encard ≤ k ↔
        ((G.induce (f ⁻¹' {i})).induce T.supp).degree v ≤ k) := fun _ v ↦ by
    rw [encard_le_natCast_iff_finite_and_ncard_le, ncard_neighborSet]
    exact ⟨And.right, fun h ↦ ⟨Set.toFinite _, h⟩⟩
  refine ⟨fun ⟨htree, hv⟩ _ ↦ ⟨htree, ?_⟩, fun h ↦ ?_⟩
  · exact ((G.induce (f ⁻¹' {i})).induce T.supp).maxDegree_le_of_forall_degree_le k
      fun v ↦ (hdeg ‹_› v).mp (hv v)
  · let inst : Fintype T.supp := Fintype.ofFinite _
    obtain ⟨htree, hmax⟩ := @h inst
    exact ⟨htree, fun v ↦ (hdeg inst v).mpr
      ((((G.induce (f ⁻¹' {i})).induce T.supp).degree_le_maxDegree v).trans hmax)⟩

/-- Specialization at `k = 0`: `f` is a `0`-tree-coloring of `G` iff `f` is a proper coloring. -/
theorem isTreeColoring_zero_iff {G : SimpleGraph V} {f : V → C} :
    G.IsTreeColoring 0 f ↔ ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v := by
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring, isImproperColoring_zero_iff]
  refine ⟨And.right, fun hprop ↦ ⟨fun i ↦ ?_, hprop⟩⟩
  have hbot : G.induce (f ⁻¹' {i}) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, bot_adj, iff_false]
    exact fun hadj ↦ hprop hadj (hu.trans hv.symm)
  rw [hbot]; exact isAcyclic_bot

/-- Specialization of `SimpleGraph.IsEquitableTreeColoring` at `k = 0`. -/
theorem isEquitableTreeColoring_zero_iff {G : SimpleGraph V} {f : V → C} :
    G.IsEquitableTreeColoring 0 f ↔
      Function.IsEquitableMap f ∧ ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v := by
  rw [isEquitableTreeColoring_def, isTreeColoring_zero_iff]

/-- Specialization at `k = 0`: `G.EquitablyTreeColorable t 0 ↔ G.EquitablyColorable t`. -/
theorem equitablyTreeColorable_zero_iff {G : SimpleGraph V} {t : ℕ} :
    G.EquitablyTreeColorable t 0 ↔ G.EquitablyColorable t := by
  rw [equitablyTreeColorable_def, equitablyColorable_iff_exists_isEquitableMap]
  exact exists_congr fun _ ↦ isEquitableTreeColoring_zero_iff.trans and_comm

/-- Any vertex map `f : V → C` whose fibers all have extended cardinality at most `2` is a
`1`-tree-coloring of every simple graph `G` on `V`. -/
theorem isTreeColoring_one_of_forall_encard_preimage_le_two (G : SimpleGraph V) {f : V → C}
    (hf : ∀ i : C, (f ⁻¹' {i}).encard ≤ 2) : G.IsTreeColoring 1 f := by
  rw [isTreeColoring_iff_induce_isAcyclic_and_encard_monoNeighborSet_le]
  refine ⟨fun i ↦ .of_card_le_two (by simpa [Set.encard_coe_eq_coe_finsetCard] using hf i),
    fun v ↦ ?_⟩
  have hsub : G.monoNeighborSet f v ⊆ (f ⁻¹' {f v}) \ {v} := fun w ⟨hadj, hfw⟩ ↦
    ⟨hfw, fun h ↦ G.loopless.irrefl v (h ▸ hadj)⟩
  have hmem : v ∈ f ⁻¹' {f v} := rfl
  have hfin : (f ⁻¹' {f v}).Finite :=
    Set.encard_lt_top_iff.mp (lt_of_le_of_lt (hf (f v)) (by decide))
  have hle : (f ⁻¹' {f v}).ncard ≤ 2 :=
    Nat.cast_le.mp (hfin.cast_ncard_eq.trans_le (hf (f v)))
  have hdiff : ((f ⁻¹' {f v}) \ {v}).ncard ≤ 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hmem]; omega
  exact (Set.encard_le_encard hsub).trans
    (encard_le_natCast_iff_finite_and_ncard_le.mpr ⟨hfin.sdiff, hdiff⟩)

end Characterizations

section Monotonicity

variable {V W C : Type*}

/-- Relaxing the degree bound (`k₁ ≤ k₂`) preserves `k`-tree-colorings. -/
theorem IsTreeColoring.mono_degree {G : SimpleGraph V} {k₁ k₂ : ℕ} {f : V → C}
    (h : G.IsTreeColoring k₁ f) (hk : k₁ ≤ k₂) : G.IsTreeColoring k₂ f :=
  fun i T ↦ ⟨(h i T).1, fun v ↦ ((h i T).2 v).trans (Nat.cast_le.mpr hk)⟩

/-- Relaxing the degree bound (`k₁ ≤ k₂`) preserves equitable `k`-tree-colorings. -/
theorem IsEquitableTreeColoring.mono_degree {G : SimpleGraph V} {k₁ k₂ : ℕ} {f : V → C}
    (h : G.IsEquitableTreeColoring k₁ f) (hk : k₁ ≤ k₂) : G.IsEquitableTreeColoring k₂ f :=
  ⟨h.1, h.2.mono_degree hk⟩

/-- Relaxing the degree bound (`k₁ ≤ k₂`) preserves equitable `(t, k)`-tree-colorability. -/
theorem EquitablyTreeColorable.mono_degree {G : SimpleGraph V} {t k₁ k₂ : ℕ}
    (h : G.EquitablyTreeColorable t k₁) (hk : k₁ ≤ k₂) : G.EquitablyTreeColorable t k₂ :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono_degree hk⟩

/-- Every finite simple graph `G` admits an equitable `(t', k)`-tree-coloring whenever
`Nat.card V ≤ t'`. -/
theorem equitablyTreeColorable_of_natCard_le [Finite V] {G : SimpleGraph V} {t' : ℕ} (k : ℕ)
    (ht' : Nat.card V ≤ t') : G.EquitablyTreeColorable t' k :=
  (equitablyTreeColorable_zero_iff.mpr (equitablyColorable_of_natCard_le ht')).mono_degree
    (Nat.zero_le k)

/-- Nonemptiness of the defining set of `G.equitableVertexArboricity k`. -/
theorem nonempty_equitablyTreeColorable_set (G : SimpleGraph V) [Finite V] (k : ℕ) :
    {t : ℕ | G.EquitablyTreeColorable t k}.Nonempty :=
  ⟨Nat.card V, equitablyTreeColorable_of_natCard_le k le_rfl⟩

/-- Nonemptiness of the defining set of `G.strongEquitableVertexArboricity k`. -/
theorem nonempty_strongEquitableVertexArboricity_set (G : SimpleGraph V) [Finite V] (k : ℕ) :
    {t : ℕ | ∀ t' ≥ t, G.EquitablyTreeColorable t' k}.Nonempty :=
  ⟨Nat.card V, fun _ ht' ↦ equitablyTreeColorable_of_natCard_le k ht'⟩

/-- Wu–Zhang–Li's *equitable vertex `k`-arboricity* $\mathrm{va}_k^=(G)$ of a finite simple graph
`G`: the minimum `t : ℕ` such that `G` admits an equitable `(t, k)`-tree-coloring. -/
noncomputable def equitableVertexArboricity (G : SimpleGraph V) [Finite V] (k : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (G.nonempty_equitablyTreeColorable_set k)

/-- Characterization of `SimpleGraph.equitableVertexArboricity` via `sInf`. -/
theorem equitableVertexArboricity_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.equitableVertexArboricity k = sInf {t : ℕ | G.EquitablyTreeColorable t k} :=
  (Nat.sInf_def (G.nonempty_equitablyTreeColorable_set k)).symm

/-- Wu–Zhang–Li's *strong equitable vertex `k`-arboricity* $\mathrm{va}_k^\equiv(G)$ of a finite
simple graph `G`: the minimum `t : ℕ` such that `G` admits an equitable `(t', k)`-tree-coloring for
every `t' ≥ t`. -/
noncomputable def strongEquitableVertexArboricity (G : SimpleGraph V) [Finite V] (k : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (G.nonempty_strongEquitableVertexArboricity_set k)

/-- Characterization of `SimpleGraph.strongEquitableVertexArboricity` via `sInf`. -/
theorem strongEquitableVertexArboricity_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.strongEquitableVertexArboricity k =
      sInf {t : ℕ | ∀ t' ≥ t, G.EquitablyTreeColorable t' k} :=
  (Nat.sInf_def (G.nonempty_strongEquitableVertexArboricity_set k)).symm

/-- Specialization at `k = 0`:
`G.equitableVertexArboricity 0 = G.equitableChromaticNumber.toNat`. -/
@[simp]
theorem equitableVertexArboricity_zero (G : SimpleGraph V) [Finite V] :
    G.equitableVertexArboricity 0 = G.equitableChromaticNumber.toNat := by
  refine le_antisymm ?_ ?_
  · rw [equitableVertexArboricity_def]
    exact Nat.sInf_le (equitablyTreeColorable_zero_iff.mpr
      G.equitablyColorable_toNat_equitableChromaticNumber)
  · exact toNat_equitableChromaticNumber_le_of_equitablyColorable
      (equitablyTreeColorable_zero_iff.mp (by
        rw [equitableVertexArboricity_def]
        exact Nat.sInf_mem (G.nonempty_equitablyTreeColorable_set 0)))

/-- Coerced `ℕ∞` specialization at `k = 0`:
`(G.equitableVertexArboricity 0 : ℕ∞) = G.equitableChromaticNumber`. -/
theorem coe_equitableVertexArboricity_zero (G : SimpleGraph V) [Finite V] :
    (G.equitableVertexArboricity 0 : ℕ∞) = G.equitableChromaticNumber := by
  rw [equitableVertexArboricity_zero, coe_toNat_equitableChromaticNumber]

/-- Specialization at `k = 0`:
`G.strongEquitableVertexArboricity 0 = G.equitableChromaticThreshold`. -/
@[simp]
theorem strongEquitableVertexArboricity_zero (G : SimpleGraph V) [Finite V] :
    G.strongEquitableVertexArboricity 0 = G.equitableChromaticThreshold := by
  rw [strongEquitableVertexArboricity_def, equitableChromaticThreshold_def]
  simp_rw [equitablyTreeColorable_zero_iff]

/-- `G` admits an equitable `(G.equitableVertexArboricity k, k)`-tree-coloring. -/
theorem equitablyTreeColorable_equitableVertexArboricity (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.EquitablyTreeColorable (G.equitableVertexArboricity k) k := by
  rw [equitableVertexArboricity_def]
  exact Nat.sInf_mem (G.nonempty_equitablyTreeColorable_set k)

/-- Upper bound `G.equitableVertexArboricity k ≤ t` from `G.EquitablyTreeColorable t k`. -/
theorem equitableVertexArboricity_le {G : SimpleGraph V} [Finite V] {t k : ℕ}
    (h : G.EquitablyTreeColorable t k) : G.equitableVertexArboricity k ≤ t := by
  rw [equitableVertexArboricity_def]
  exact Nat.sInf_le h

/-- Order characterization of `SimpleGraph.strongEquitableVertexArboricity`. -/
@[simp]
theorem strongEquitableVertexArboricity_le_iff {G : SimpleGraph V} [Finite V] {t k : ℕ} :
    G.strongEquitableVertexArboricity k ≤ t ↔ ∀ t' ≥ t, G.EquitablyTreeColorable t' k := by
  rw [strongEquitableVertexArboricity_def]
  exact ⟨fun hle t' ht' ↦
    (Nat.sInf_mem (G.nonempty_strongEquitableVertexArboricity_set k)) t' (hle.trans ht'),
    fun h ↦ Nat.sInf_le h⟩

/-- `G` is equitably `(t, k)`-tree-colorable whenever
`G.strongEquitableVertexArboricity k ≤ t`. -/
theorem equitablyTreeColorable_of_strongEquitableVertexArboricity_le {G : SimpleGraph V}
    [Finite V] {t k : ℕ} (ht : G.strongEquitableVertexArboricity k ≤ t) :
    G.EquitablyTreeColorable t k :=
  strongEquitableVertexArboricity_le_iff.mp ht t le_rfl

/-- `G` admits an equitable `(G.strongEquitableVertexArboricity k, k)`-tree-coloring. -/
theorem equitablyTreeColorable_strongEquitableVertexArboricity (G : SimpleGraph V) [Finite V]
    (k : ℕ) : G.EquitablyTreeColorable (G.strongEquitableVertexArboricity k) k :=
  equitablyTreeColorable_of_strongEquitableVertexArboricity_le le_rfl

/-- Contrapositive lower-bound criterion for `SimpleGraph.strongEquitableVertexArboricity`. -/
theorem lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable {G : SimpleGraph V}
    [Finite V] {t k : ℕ} (h : ¬ G.EquitablyTreeColorable t k) :
    t + 1 ≤ G.strongEquitableVertexArboricity k := by
  by_contra! hlt
  exact h (equitablyTreeColorable_of_strongEquitableVertexArboricity_le (Nat.le_of_lt_succ hlt))

/-- Sandwich inequality `G.equitableVertexArboricity k ≤ G.strongEquitableVertexArboricity k`. -/
theorem equitableVertexArboricity_le_strongEquitableVertexArboricity (G : SimpleGraph V)
    [Finite V] (k : ℕ) :
    G.equitableVertexArboricity k ≤ G.strongEquitableVertexArboricity k :=
  equitableVertexArboricity_le (G.equitablyTreeColorable_strongEquitableVertexArboricity k)

/-- Upper bound `G.strongEquitableVertexArboricity k ≤ Nat.card V`. -/
theorem strongEquitableVertexArboricity_le_natCard (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.strongEquitableVertexArboricity k ≤ Nat.card V :=
  strongEquitableVertexArboricity_le_iff.mpr fun _ ht' ↦ equitablyTreeColorable_of_natCard_le k ht'

/-- Upper bound `G.strongEquitableVertexArboricity k ≤ Fintype.card V`. -/
theorem strongEquitableVertexArboricity_le_card (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.strongEquitableVertexArboricity k ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.strongEquitableVertexArboricity_le_natCard k

/-- Antitonicity of `SimpleGraph.equitableVertexArboricity` in `k`. -/
theorem equitableVertexArboricity_anti {G : SimpleGraph V} [Finite V] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : G.equitableVertexArboricity k₂ ≤ G.equitableVertexArboricity k₁ :=
  equitableVertexArboricity_le
    ((G.equitablyTreeColorable_equitableVertexArboricity k₁).mono_degree hk)

/-- Antitonicity of `SimpleGraph.strongEquitableVertexArboricity` in `k`. -/
theorem strongEquitableVertexArboricity_anti {G : SimpleGraph V} [Finite V] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : G.strongEquitableVertexArboricity k₂ ≤ G.strongEquitableVertexArboricity k₁ :=
  strongEquitableVertexArboricity_le_iff.mpr fun t' ht' ↦
    (strongEquitableVertexArboricity_le_iff.mp le_rfl t' ht').mono_degree hk

/-- For every `k : ℕ`, `(G.equitableVertexArboricity k : ℕ∞) ≤ G.equitableChromaticNumber`. -/
theorem equitableVertexArboricity_le_equitableChromaticNumber (G : SimpleGraph V) [Finite V]
    (k : ℕ) : (G.equitableVertexArboricity k : ℕ∞) ≤ G.equitableChromaticNumber := by
  rw [← G.coe_equitableVertexArboricity_zero]
  exact_mod_cast equitableVertexArboricity_anti (G := G) (Nat.zero_le k)

/-- For every `k : ℕ`, `G.strongEquitableVertexArboricity k ≤ G.equitableChromaticThreshold`. -/
theorem strongEquitableVertexArboricity_le_equitableChromaticThreshold (G : SimpleGraph V)
    [Finite V] (k : ℕ) : G.strongEquitableVertexArboricity k ≤ G.equitableChromaticThreshold := by
  rw [← G.strongEquitableVertexArboricity_zero]
  exact strongEquitableVertexArboricity_anti (Nat.zero_le k)

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `k`-tree-colorings. -/
theorem IsTreeColoring.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {k : ℕ} {f : V → C}
    (hf : G₂.IsTreeColoring k f) : G₁.IsTreeColoring k f := by
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring] at hf ⊢
  exact ⟨fun i ↦ (hf.1 i).anti fun _ _ hadj ↦ hG hadj, hf.2.anti_graph hG⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves equitable `k`-tree-colorings. -/
theorem IsEquitableTreeColoring.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {k : ℕ}
    {f : V → C} (hf : G₂.IsEquitableTreeColoring k f) : G₁.IsEquitableTreeColoring k f :=
  ⟨hf.1, hf.2.anti_graph hG⟩

/-- Spanning-subgraph downward closure of `SimpleGraph.EquitablyTreeColorable`. -/
theorem EquitablyTreeColorable.mono {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {t k : ℕ}
    (h : G₂.EquitablyTreeColorable t k) : G₁.EquitablyTreeColorable t k :=
  let ⟨f, hf⟩ := h; ⟨f, hf.anti_graph hG⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.equitableVertexArboricity`. -/
theorem equitableVertexArboricity_mono {G₁ G₂ : SimpleGraph V} [Finite V] (hG : G₁ ≤ G₂) (k : ℕ) :
    G₁.equitableVertexArboricity k ≤ G₂.equitableVertexArboricity k :=
  equitableVertexArboricity_le ((G₂.equitablyTreeColorable_equitableVertexArboricity k).mono hG)

/-- Spanning-subgraph monotonicity of `SimpleGraph.strongEquitableVertexArboricity`. -/
theorem strongEquitableVertexArboricity_mono {G₁ G₂ : SimpleGraph V} [Finite V] (hG : G₁ ≤ G₂)
    (k : ℕ) : G₁.strongEquitableVertexArboricity k ≤ G₂.strongEquitableVertexArboricity k :=
  strongEquitableVertexArboricity_le_iff.mpr fun t' ht' ↦
    ((strongEquitableVertexArboricity_le_iff.mp le_rfl) t' ht').mono hG

/-- Graph isomorphisms preserve and reflect `k`-tree-colorings under precomposition. -/
theorem Iso.isTreeColoring_comp_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {k : ℕ} {f : W → C} : G₁.IsTreeColoring k (f ∘ e) ↔ G₂.IsTreeColoring k f := by
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring,
    isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring, e.isImproperColoring_comp_iff]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  let φ : G₁.induce ((f ∘ e) ⁻¹' {i}) ≃g G₂.induce (f ⁻¹' {i}) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa using hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := by intro ⟨u, _⟩ ⟨v, _⟩; exact e.map_rel_iff }
  exact φ.isAcyclic_iff

/-- Graph isomorphisms preserve and reflect equitable `k`-tree-colorings under precomposition. -/
theorem Iso.isEquitableTreeColoring_comp_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {k : ℕ} {f : W → C} :
    G₁.IsEquitableTreeColoring k (f ∘ e) ↔ G₂.IsEquitableTreeColoring k f := by
  rw [isEquitableTreeColoring_def, isEquitableTreeColoring_def, e.isTreeColoring_comp_iff]
  exact and_congr_left fun _ ↦ Function.isEquitableMap_comp_equiv_iff e.toEquiv (Equiv.refl C)

/-- Graph isomorphisms preserve equitable `(t, k)`-tree-colorability. -/
theorem Iso.equitablyTreeColorable_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {t k : ℕ} : G₁.EquitablyTreeColorable t k ↔ G₂.EquitablyTreeColorable t k := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, e.isEquitableTreeColoring_comp_iff.mpr hf⟩⟩
  rw [← e.isEquitableTreeColoring_comp_iff]
  have hcomp : (f ∘ e.symm) ∘ e = f := funext fun v ↦ congrArg f (e.symm_apply_apply v)
  rwa [hcomp]

/-- Graph isomorphism invariance of `SimpleGraph.equitableVertexArboricity`. -/
theorem Iso.equitableVertexArboricity_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Finite V] [Finite W] (e : G₁ ≃g G₂) (k : ℕ) :
    G₁.equitableVertexArboricity k = G₂.equitableVertexArboricity k :=
  le_antisymm
    (equitableVertexArboricity_le (e.equitablyTreeColorable_iff.mpr
      (G₂.equitablyTreeColorable_equitableVertexArboricity k)))
    (equitableVertexArboricity_le (e.equitablyTreeColorable_iff.mp
      (G₁.equitablyTreeColorable_equitableVertexArboricity k)))

/-- Graph isomorphism invariance of `SimpleGraph.strongEquitableVertexArboricity`. -/
theorem Iso.strongEquitableVertexArboricity_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Finite V] [Finite W] (e : G₁ ≃g G₂) (k : ℕ) :
    G₁.strongEquitableVertexArboricity k = G₂.strongEquitableVertexArboricity k :=
  le_antisymm
    (strongEquitableVertexArboricity_le_iff.mpr fun t' ht' ↦
      e.equitablyTreeColorable_iff.mpr
        (strongEquitableVertexArboricity_le_iff.mp le_rfl t' ht'))
    (strongEquitableVertexArboricity_le_iff.mpr fun t' ht' ↦
      e.equitablyTreeColorable_iff.mp
        (strongEquitableVertexArboricity_le_iff.mp le_rfl t' ht'))

/-- `G` is equitably `(0, k)`-tree-colorable if and only if `V` is empty. -/
theorem equitablyTreeColorable_zero_left_iff {G : SimpleGraph V} {k : ℕ} :
    G.EquitablyTreeColorable 0 k ↔ IsEmpty V :=
  ⟨fun ⟨f, _⟩ ↦ ⟨fun v ↦ (f v).elim0⟩, fun _ ↦ ⟨isEmptyElim, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

/-- `G.equitableVertexArboricity k = 0` holds if and only if `V` is empty. -/
@[simp]
theorem equitableVertexArboricity_eq_zero_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    G.equitableVertexArboricity k = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Nat.eq_zero_of_le_zero
    (equitableVertexArboricity_le (equitablyTreeColorable_zero_left_iff.mpr ‹_›))⟩
  have h0 : G.EquitablyTreeColorable 0 k :=
    h ▸ G.equitablyTreeColorable_equitableVertexArboricity k
  exact equitablyTreeColorable_zero_left_iff.mp h0

/-- `G.strongEquitableVertexArboricity k = 0` holds if and only if `V` is empty. -/
@[simp]
theorem strongEquitableVertexArboricity_eq_zero_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    G.strongEquitableVertexArboricity k = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Nat.eq_zero_of_le_zero ?_⟩
  · have h0 : G.EquitablyTreeColorable 0 k :=
      h ▸ G.equitablyTreeColorable_strongEquitableVertexArboricity k
    exact equitablyTreeColorable_zero_left_iff.mp h0
  · exact strongEquitableVertexArboricity_le_iff.mpr fun _ _ ↦
      equitablyTreeColorable_of_natCard_le k (by simp)

/-- Positivity `1 ≤ G.equitableVertexArboricity k` on nonempty finite `V`. -/
theorem one_le_equitableVertexArboricity (G : SimpleGraph V) [Finite V] [Nonempty V] (k : ℕ) :
    1 ≤ G.equitableVertexArboricity k :=
  Nat.pos_iff_ne_zero.mpr fun h ↦ not_isEmpty_of_nonempty V
    (equitableVertexArboricity_eq_zero_iff.mp h)

/-- Positivity `1 ≤ G.strongEquitableVertexArboricity k` on nonempty finite `V`. -/
theorem one_le_strongEquitableVertexArboricity (G : SimpleGraph V) [Finite V] [Nonempty V]
    (k : ℕ) : 1 ≤ G.strongEquitableVertexArboricity k :=
  (G.one_le_equitableVertexArboricity k).trans
    (G.equitableVertexArboricity_le_strongEquitableVertexArboricity k)

/-- If `G` is not acyclic, then `2 ≤ G.equitableVertexArboricity k` on any finite vertex type. -/
theorem two_le_equitableVertexArboricity_of_not_isAcyclic {G : SimpleGraph V} [Finite V]
    (hnot : ¬ G.IsAcyclic) (k : ℕ) : 2 ≤ G.equitableVertexArboricity k := by
  have : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hnot IsAcyclic.of_subsingleton
  have h1 : 1 ≤ G.equitableVertexArboricity k := G.one_le_equitableVertexArboricity k
  have hne1 : G.equitableVertexArboricity k ≠ 1 := fun heq ↦ by
    obtain ⟨f, _, htree⟩ := heq ▸ G.equitablyTreeColorable_equitableVertexArboricity k
    rw [isTreeColoring_iff_induce_isAcyclic_and_encard_monoNeighborSet_le] at htree
    have huniv : f ⁻¹' {(0 : Fin 1)} = Set.univ := by ext v; simp [Fin.eq_zero (f v)]
    have hacyc := htree.1 0; rw [huniv] at hacyc
    exact hnot (G.induceUnivIso.isAcyclic_iff.mp hacyc)
  omega

end Monotonicity

section K4Witnesses

/-- At `k = 0`, `(⊤ : SimpleGraph (Fin 4)).equitableVertexArboricity 0 = 4`. -/
theorem equitableVertexArboricity_top_fin_four_zero :
    (⊤ : SimpleGraph (Fin 4)).equitableVertexArboricity 0 = 4 := by
  rw [equitableVertexArboricity_zero, equitableChromaticNumber_top]
  simp

/-- At `k = 0`, `(⊤ : SimpleGraph (Fin 4)).strongEquitableVertexArboricity 0 = 4`. -/
theorem strongEquitableVertexArboricity_top_fin_four_zero :
    (⊤ : SimpleGraph (Fin 4)).strongEquitableVertexArboricity 0 = 4 :=
  le_antisymm ((strongEquitableVertexArboricity_le_card _ 0).trans_eq (Fintype.card_fin 4))
    (equitableVertexArboricity_top_fin_four_zero.symm.trans_le
      (equitableVertexArboricity_le_strongEquitableVertexArboricity _ 0))

private lemma not_isAcyclic_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsAcyclic := fun h ↦
  h.cliqueFree_three ({0, 1, 2} : Finset (Fin 4)) ⟨fun _ _ _ _ hne ↦ hne, by decide⟩

private lemma strongEquitableVertexArboricity_top_fin_four_one_le_two :
    (⊤ : SimpleGraph (Fin 4)).strongEquitableVertexArboricity 1 ≤ 2 := by
  rw [strongEquitableVertexArboricity_le_iff]
  intro t' ht'
  rcases eq_or_lt_of_le ht' with rfl | hgt
  · let f₂ : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    refine ⟨f₂, Function.isEquitableMap_iff_card_filter.mpr (by decide),
      isTreeColoring_one_of_forall_encard_preimage_le_two _ fun i ↦ ?_⟩
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, encard_le_natCast_iff_finite_and_ncard_le]
    refine ⟨Set.toFinite _, ?_⟩
    rw [show (f₂ ⁻¹' {i}).ncard = #{v : Fin 4 | f₂ v = i} from by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp]
    fin_cases i <;> decide
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hge4
    · let f₃ : Fin 4 → Fin 3 := ![0, 0, 1, 2]
      refine ⟨f₃, Function.isEquitableMap_iff_card_filter.mpr (by decide),
        isTreeColoring_one_of_forall_encard_preimage_le_two _ fun i ↦ ?_⟩
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, encard_le_natCast_iff_finite_and_ncard_le]
      refine ⟨Set.toFinite _, ?_⟩
      rw [show (f₃ ⁻¹' {i}).ncard = #{v : Fin 4 | f₃ v = i} from by
        rw [← Set.ncard_coe_finset]; congr 1; ext; simp]
      fin_cases i <;> decide
    · exact equitablyTreeColorable_of_natCard_le 1 (by simpa using Nat.succ_le_of_lt hge4)

/-- For every `1 ≤ k`, `(⊤ : SimpleGraph (Fin 4)).equitableVertexArboricity k = 2`. -/
theorem equitableVertexArboricity_top_fin_four_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin 4)).equitableVertexArboricity k = 2 :=
  le_antisymm
    ((equitableVertexArboricity_le_strongEquitableVertexArboricity _ k).trans
      ((strongEquitableVertexArboricity_anti hk).trans
        strongEquitableVertexArboricity_top_fin_four_one_le_two))
    (two_le_equitableVertexArboricity_of_not_isAcyclic not_isAcyclic_top_fin_four k)

/-- For every `1 ≤ k`, `(⊤ : SimpleGraph (Fin 4)).strongEquitableVertexArboricity k = 2`. -/
theorem strongEquitableVertexArboricity_top_fin_four_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin 4)).strongEquitableVertexArboricity k = 2 :=
  le_antisymm
    ((strongEquitableVertexArboricity_anti hk).trans
      strongEquitableVertexArboricity_top_fin_four_one_le_two)
    ((equitableVertexArboricity_top_fin_four_of_one_le hk).symm.trans_le
      (equitableVertexArboricity_le_strongEquitableVertexArboricity _ k))

end K4Witnesses

end SimpleGraph
