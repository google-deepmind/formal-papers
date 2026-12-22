module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.ZeroDivisorCycles
public import PaperLib.Topology.ContinuousMap.NonnegSemiring
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Zero-Set Intersection Graphs of $C(X, \mathbb{R})$ and $C(X, \mathbb{R}_{\ge 0})$

This module develops general prime cliques in simple graphs together with the zero-set
intersection graphs $\Gamma(C(X))$ and $\Gamma(C_+(X))$ of continuous real- and nonnegative
real-valued functions:

1. **Prime cliques in simple graphs (`SimpleGraph.IsPrimeClique`,
   `SimpleGraph.closedCommonNeighbors`)**: a clique $P$ such that any two distinct external
   vertices adjacent to every vertex of $P$ are mutually adjacent; every prime clique $P$ is
   contained in a unique maximal clique, namely `G.closedCommonNeighbors P`.
2. **Zero-set intersection graphs (`ContinuousMap.zeroSetGraph`,
   `ContinuousMap.nnrealZeroSetGraph`)**: simple graphs on nonunit elements of $C(X, \mathbb{R})$
   and $C(X, \mathbb{R}_{\ge 0})$ where distinct nonunits are adjacent iff their zero sets meet,
   together with the canonical induced embedding `ContinuousMap.nnrealToRealGraphEmb`, homeomorphism
   and ring-isomorphism functoriality, connectedness, triangulation, exact diameter $2$, and exact
   girth $3$.
3. **Bose--Das ideal and clique theory for $\Gamma(C(X))$**: proper ideals induce cliques, maximal
   ideals induce maximal cliques, maximal cliques contain zero/nonzero ideal vertex sets and equal
   unions of principal $z$-ideal neighborhoods via `stoneCechMaximalIdeal`, prime ideals induce
   prime cliques contained in a unique maximal clique, and the germ ideal `stoneCechGermIdeal` and
   associated prime clique `primeCliqueOfMaximal` inside any maximal clique.
4. **Closed neighborhood characterization**: containment of closed neighborhoods in $\Gamma(C(X))$
   characterizes inclusion of zero sets, so every graph isomorphism of zero-set graphs preserves
   and reflects zero-set inclusion.

## Main declarations

- `SimpleGraph.IsPrimeClique`, `SimpleGraph.closedCommonNeighbors`,
  `SimpleGraph.maximal_isClique_closedCommonNeighbors`,
  `SimpleGraph.eq_closedCommonNeighbors_of_subset_of_maximal`,
  `SimpleGraph.existsUnique_maximal_isClique_superset_of_isPrimeClique`.
- `ContinuousMap.isEmpty_nonunit_real_iff`, `ContinuousMap.nonempty_nonunit_real_iff`,
  `ContinuousMap.zeroSetGraph`, `ContinuousMap.nnrealZeroSetGraph`,
  `ContinuousMap.nnrealToRealGraphEmb`, `Homeomorph.zeroSetGraphIso`,
  `Homeomorph.nnrealZeroSetGraphIso`, `RingEquiv.zeroSetGraphIso`,
  `RingEquiv.nnrealZeroSetGraphIso`, `ContinuousMap.zeroSetGraph_connected`,
  `ContinuousMap.zeroSetGraph_isTriangulated`, `ContinuousMap.zeroSetGraph_ediam`,
  `ContinuousMap.zeroSetGraph_diam`, `ContinuousMap.zeroSetGraph_egirth`,
  `ContinuousMap.zeroSetGraph_girth`.
- `ContinuousMap.realIdealVertices`, `ContinuousMap.isClique_realIdealVertices`,
  `ContinuousMap.maximal_isClique_realIdealVertices_of_isMaximal`,
  `ContinuousMap.exists_ideal_subset_of_maximal_isClique`,
  `ContinuousMap.exists_nonzero_ideal_subset_of_maximal_isClique`,
  `ContinuousMap.eq_biUnion_biInter_stoneCechMaximalIdeal_of_maximal_isClique`,
  `ContinuousMap.isPrimeClique_realIdealVertices_of_isPrime`,
  `ContinuousMap.existsUnique_maximal_isClique_superset_of_isPrime`,
  `ContinuousMap.stoneCechGermIdeal`, `ContinuousMap.primeCliqueOfMaximal`,
  `ContinuousMap.primeCliqueOfMaximal_subset_of_maximal`,
  `ContinuousMap.isPrimeClique_primeCliqueOfMaximal`.
- `ContinuousMap.closedNeighborSet_zeroSetGraph_subset_iff`,
  `ContinuousMap.zeroSet_subset_iff_of_zeroSetGraph_iso`.

## References

* Soumi Basu, Bedanta Bose, *Zero-Set Intersection Graph On C+(X)*, arXiv:2407.08235 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

/-! ### 1. Prime cliques in general simple graphs -/

namespace SimpleGraph

section PrimeCliques

variable {V W : Type*}

/-- A subset $P \subseteq V$ of vertices of a simple graph $G$ is a *prime clique* if $P$ is a
clique and any two distinct vertices outside $P$ that are both adjacent to every vertex of $P$ are
adjacent to each other. -/
def IsPrimeClique (G : SimpleGraph V) (P : Set V) : Prop :=
  G.IsClique P ∧
    ∀ ⦃u v : V⦄, u ∉ P → v ∉ P → u ≠ v →
      (∀ w ∈ P, G.Adj u w) → (∀ w ∈ P, G.Adj v w) → G.Adj u v

/-- Definitional unfolding of `SimpleGraph.IsPrimeClique`. -/
lemma isPrimeClique_def (G : SimpleGraph V) (P : Set V) :
    G.IsPrimeClique P =
      (G.IsClique P ∧
        ∀ ⦃u v : V⦄, u ∉ P → v ∉ P → u ≠ v →
          (∀ w ∈ P, G.Adj u w) → (∀ w ∈ P, G.Adj v w) → G.Adj u v) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsPrimeClique`. -/
@[grind =]
theorem isPrimeClique_iff {G : SimpleGraph V} {P : Set V} :
    G.IsPrimeClique P ↔
      G.IsClique P ∧
        ∀ ⦃u v : V⦄, u ∉ P → v ∉ P → u ≠ v →
          (∀ w ∈ P, G.Adj u w) → (∀ w ∈ P, G.Adj v w) → G.Adj u v :=
  Iff.rfl

/-- Every prime clique is a clique. -/
theorem IsPrimeClique.isClique {G : SimpleGraph V} {P : Set V} (hP : G.IsPrimeClique P) :
    G.IsClique P :=
  hP.1

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsPrimeClique`. -/
theorem Iso.isPrimeClique_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : Set V) : H.IsPrimeClique (e '' P) ↔ G.IsPrimeClique P := by
  refine ⟨fun ⟨hC, hP⟩ ↦ ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv huv hau hav ↦ ?_⟩,
    fun ⟨hC, hP⟩ ↦ ⟨?_, fun u v hu hv huv hau hav ↦ ?_⟩⟩
  · exact e.map_adj_iff.mp (hC ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne huv))
  · refine e.map_adj_iff.mp (hP (fun ⟨u', hu', heq⟩ ↦ hu (e.injective heq ▸ hu'))
      (fun ⟨v', hv', heq⟩ ↦ hv (e.injective heq ▸ hv')) (e.injective.ne huv) ?_ ?_)
    · rintro _ ⟨w, hw, rfl⟩; exact e.map_adj_iff.mpr (hau w hw)
    · rintro _ ⟨w, hw, rfl⟩; exact e.map_adj_iff.mpr (hav w hw)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact e.map_adj_iff.mpr (hC hu hv (ne_of_apply_ne e huv))
  · have hu' : e.symm u ∉ P := fun h ↦ hu ⟨e.symm u, h, e.apply_symm_apply u⟩
    have hv' : e.symm v ∉ P := fun h ↦ hv ⟨e.symm v, h, e.apply_symm_apply v⟩
    have huv' : e.symm u ≠ e.symm v := e.symm.injective.ne huv
    have hau' : ∀ w ∈ P, G.Adj (e.symm u) w := fun w hw ↦
      e.map_adj_iff.mp (by simpa using hau (e w) ⟨w, hw, rfl⟩)
    have hav' : ∀ w ∈ P, G.Adj (e.symm v) w := fun w hw ↦
      e.map_adj_iff.mp (by simpa using hav (e w) ⟨w, hw, rfl⟩)
    simpa using e.map_adj_iff.mpr (hP hu' hv' huv' hau' hav')

/-- The closed common neighborhood $\{v \in V \mid \forall u \in P,\, v \in N[u]\}$ of a vertex
set $P \subseteq V$. -/
def closedCommonNeighbors (G : SimpleGraph V) (P : Set V) : Set V :=
  {v : V | ∀ u ∈ P, v ∈ G.closedNeighborSet u}

/-- Definitional unfolding of `SimpleGraph.closedCommonNeighbors`. -/
lemma closedCommonNeighbors_def (G : SimpleGraph V) (P : Set V) :
    G.closedCommonNeighbors P = {v : V | ∀ u ∈ P, v ∈ G.closedNeighborSet u} :=
  rfl

/-- Membership characterization for `SimpleGraph.closedCommonNeighbors`. -/
@[simp, grind =]
theorem mem_closedCommonNeighbors_iff {G : SimpleGraph V} {P : Set V} {v : V} :
    v ∈ G.closedCommonNeighbors P ↔ ∀ u ∈ P, v ∈ G.closedNeighborSet u :=
  Iff.rfl

/-- Any clique $P$ is contained in `G.closedCommonNeighbors P`. -/
theorem IsClique.subset_closedCommonNeighbors {G : SimpleGraph V} {P : Set V}
    (hP : G.IsClique P) : P ⊆ G.closedCommonNeighbors P := fun v hv u hu ↦ by
  rcases eq_or_ne v u with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (hP hu hv hne.symm)

/-- Any clique $T$ containing $P$ is contained in `G.closedCommonNeighbors P`. -/
theorem subset_closedCommonNeighbors_of_subset_of_isClique {G : SimpleGraph V} {P T : Set V}
    (hPT : P ⊆ T) (hT : G.IsClique T) : T ⊆ G.closedCommonNeighbors P := fun v hv u hu ↦ by
  rcases eq_or_ne v u with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (hT (hPT hu) hv hne.symm)

/-- If $P$ is a prime clique, then `G.closedCommonNeighbors P` is a clique. -/
theorem isClique_closedCommonNeighbors {G : SimpleGraph V} {P : Set V} (hP : G.IsPrimeClique P) :
    G.IsClique (G.closedCommonNeighbors P) := by
  intro u hu v hv huv
  by_cases huP : u ∈ P
  · rcases hv u huP with rfl | huv'
    · exact absurd rfl huv
    · exact huv'
  · by_cases hvP : v ∈ P
    · rcases hu v hvP with rfl | hvu
      · exact absurd rfl huv
      · exact hvu.symm
    · refine hP.2 huP hvP huv (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · rcases hu w hw with rfl | hwu
        · exact absurd hw huP
        · exact hwu.symm
      · rcases hv w hw with rfl | hwv
        · exact absurd hw hvP
        · exact hwv.symm

/-- If $P$ is a prime clique, then `G.closedCommonNeighbors P` is a maximal clique in $G$. -/
theorem maximal_isClique_closedCommonNeighbors {G : SimpleGraph V} {P : Set V}
    (hP : G.IsPrimeClique P) : Maximal G.IsClique (G.closedCommonNeighbors P) := by
  refine ⟨isClique_closedCommonNeighbors hP, fun T hT hsub ↦ ?_⟩
  exact subset_closedCommonNeighbors_of_subset_of_isClique
    (hP.isClique.subset_closedCommonNeighbors.trans hsub) hT

/-- Any maximal clique $M$ containing a prime clique $P$ coincides with
`G.closedCommonNeighbors P`. -/
theorem eq_closedCommonNeighbors_of_subset_of_maximal {G : SimpleGraph V} {P M : Set V}
    (hP : G.IsPrimeClique P) (hPM : P ⊆ M) (hM : Maximal G.IsClique M) :
    M = G.closedCommonNeighbors P :=
  Set.Subset.antisymm (subset_closedCommonNeighbors_of_subset_of_isClique hPM hM.1)
    (hM.2 (isClique_closedCommonNeighbors hP)
      (subset_closedCommonNeighbors_of_subset_of_isClique hPM hM.1))

/-- Every prime clique $P$ in a simple graph $G$ is contained in a unique maximal clique, namely
`G.closedCommonNeighbors P`. -/
theorem existsUnique_maximal_isClique_superset_of_isPrimeClique {G : SimpleGraph V} {P : Set V}
    (hP : G.IsPrimeClique P) : ∃! M : Set V, Maximal G.IsClique M ∧ P ⊆ M :=
  ⟨G.closedCommonNeighbors P,
    ⟨maximal_isClique_closedCommonNeighbors hP, hP.isClique.subset_closedCommonNeighbors⟩,
    fun _ ⟨hM, hPM⟩ ↦ eq_closedCommonNeighbors_of_subset_of_maximal hP hPM hM⟩

/-- Positive witness for `SimpleGraph.IsPrimeClique`: every subset of a complete graph is a prime
clique. -/
theorem isPrimeClique_top (P : Set V) : (⊤ : SimpleGraph V).IsPrimeClique P :=
  ⟨IsClique.top P, fun _ _ _ _ huv _ _ ↦ huv⟩

/-- Negative witness for `SimpleGraph.IsPrimeClique`: `{0}` is not a prime clique in the
complete graph with an edge removed, specifically in `⊥ ⊔ edge (0 : Fin 3) 1 ⊔ edge 0 2`. -/
theorem not_isPrimeClique_star_fin_three :
    ¬ (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s((0 : Fin 3), 2)}).IsPrimeClique {0} := by
  intro h
  have hadj : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s((0 : Fin 3), 2)}).Adj 1 2 :=
    h.2 (by simp) (by simp) (by decide)
      (fun w hw ↦ by subst hw; simp [fromEdgeSet_adj])
      (fun w hw ↦ by subst hw; simp [fromEdgeSet_adj])
  simp [fromEdgeSet_adj] at hadj

end PrimeCliques

end SimpleGraph

/-! ### 2. Zero-set intersection graphs $\Gamma(C(X))$ and $\Gamma(C_+(X))$ -/

namespace ContinuousMap

section ZeroSetGraphDef

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- When $X$ is nonempty, $0 \in C(X, \mathbb{R})$ is not a unit. -/
theorem not_isUnit_zero_of_nonempty [Nonempty X] : ¬ IsUnit (0 : C(X, ℝ)) := by
  rw [isUnit_iff_zeroSet_eq_empty]
  have h0 : (0 : C(X, ℝ)).zeroSet = Set.univ := by ext x; simp
  rw [h0]
  exact Set.univ_nonempty.ne_empty

/-- When $X$ is nonempty, $0 \in C(X, \mathbb{R}_{\ge 0})$ is not a unit. -/
theorem not_isUnit_zero_nnreal_of_nonempty [Nonempty X] : ¬ IsUnit (0 : C(X, ℝ≥0)) := by
  rw [isUnit_nnreal_iff_nnrealZeroSet_eq_empty]
  have h0 : (0 : C(X, ℝ≥0)).nnrealZeroSet = Set.univ := by ext x; simp
  rw [h0]
  exact Set.univ_nonempty.ne_empty

variable (X) in
/-- The zero vertex $0$ in the zero-set intersection graph of $C(X, \mathbb{R})$ when $X$ is
nonempty. -/
def zeroSetGraphZero [Nonempty X] : {f : C(X, ℝ) // ¬ IsUnit f} :=
  ⟨0, not_isUnit_zero_of_nonempty⟩

/-- The underlying function of `zeroSetGraphZero X` is `0`. -/
@[simp, grind =]
theorem val_zeroSetGraphZero [Nonempty X] : (zeroSetGraphZero X).val = 0 := rfl

/-- The nonunit vertex type of $C(X, \mathbb{R})$ is empty iff $X$ is empty. -/
theorem isEmpty_nonunit_real_iff : IsEmpty {f : C(X, ℝ) // ¬ IsUnit f} ↔ IsEmpty X := by
  refine ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ h.false (zeroSetGraphZero X), fun _ ↦ ⟨fun u ↦ ?_⟩⟩
  exact u.property ((isUnit_iff_zeroSet_eq_empty u.val).mpr (Set.eq_empty_of_isEmpty _))

/-- The nonunit vertex type of $C(X, \mathbb{R})$ is nonempty iff $X$ is nonempty. -/
theorem nonempty_nonunit_real_iff : Nonempty {f : C(X, ℝ) // ¬ IsUnit f} ↔ Nonempty X := by
  rw [← not_isEmpty_iff, ← not_isEmpty_iff, isEmpty_nonunit_real_iff]

/-- If $X$ is a subsingleton space, then $\{f \in C(X, \mathbb{R}) \mid \neg \mathrm{IsUnit}(f)\}$
is also a subsingleton. -/
theorem subsingleton_nonunit_real_of_subsingleton [Subsingleton X] :
    Subsingleton {f : C(X, ℝ) // ¬ IsUnit f} := by
  refine ⟨fun u v ↦ Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
  have hu := Set.ne_empty_iff_nonempty.mp
    (mt (isUnit_iff_zeroSet_eq_empty u.val).mpr u.property)
  have hv := Set.ne_empty_iff_nonempty.mp
    (mt (isUnit_iff_zeroSet_eq_empty v.val).mpr v.property)
  obtain ⟨xu, hxu⟩ := hu
  obtain ⟨xv, hxv⟩ := hv
  rw [Subsingleton.elim x xu, mem_zeroSet_iff.mp hxu, Subsingleton.elim xu xv,
    mem_zeroSet_iff.mp hxv]

/-- In a Tychonoff ($T_{3\frac{1}{2}}$) space, $\{f \in C(X, \mathbb{R}) \mid \neg
\mathrm{IsUnit}(f)\}$ is nontrivial iff $X$ is nontrivial. -/
theorem nontrivial_nonunit_real_iff [T35Space X] :
    Nontrivial {f : C(X, ℝ) // ¬ IsUnit f} ↔ Nontrivial X := by
  refine ⟨fun h ↦ not_subsingleton_iff_nontrivial.mp fun _ ↦
    not_nontrivial_iff_subsingleton.mpr subsingleton_nonunit_real_of_subsingleton h, fun h ↦ ?_⟩
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  obtain ⟨φ, hφc, hφ1, hφ2⟩ :=
    CompletelyRegularSpace.completely_regular x₁ {x₂} isClosed_singleton
      (fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem))
  let f : C(X, ℝ) := ⟨fun x ↦ (φ x : ℝ), continuous_subtypeVal.comp hφc⟩
  have hf_nu : ¬ IsUnit f := by
    rw [isUnit_iff_zeroSet_eq_empty]
    intro he
    have hx₁ : x₁ ∈ f.zeroSet := congrArg Subtype.val hφ1
    rw [he] at hx₁
    exact hx₁
  have hx₂ : f x₂ = 1 := congrArg Subtype.val (hφ2 (Set.mem_singleton x₂))
  have hne0 : (⟨f, hf_nu⟩ : {g : C(X, ℝ) // ¬ IsUnit g}) ≠ zeroSetGraphZero X := fun heq ↦ by
    have := DFunLike.congr_fun (congrArg Subtype.val heq) x₂
    rw [hx₂, val_zeroSetGraphZero, zero_apply] at this
    exact one_ne_zero this
  exact ⟨⟨⟨f, hf_nu⟩, zeroSetGraphZero X, hne0⟩⟩

/-- In a Tychonoff ($T_{3\frac{1}{2}}$) space, $X$ is a subsingleton iff the nonunit vertex type of
$C(X, \mathbb{R})$ is a subsingleton. -/
theorem subsingleton_iff_subsingleton_nonunit_real [T35Space X] :
    Subsingleton X ↔ Subsingleton {f : C(X, ℝ) // ¬ IsUnit f} := by
  rw [← not_nontrivial_iff_subsingleton, ← not_nontrivial_iff_subsingleton,
    nontrivial_nonunit_real_iff]

variable (X) in
/-- The **zero-set intersection graph** $\Gamma(C(X))$ on nonunit functions in
$C(X, \mathbb{R})$, where distinct vertices $u \neq v$ are adjacent iff $Z(u) \cap Z(v) \neq
\emptyset$. -/
def zeroSetGraph : SimpleGraph {f : C(X, ℝ) // ¬ IsUnit f} where
  Adj u v := u ≠ v ∧ (u.val.zeroSet ∩ v.val.zeroSet).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `ContinuousMap.zeroSetGraph`. -/
lemma zeroSetGraph_def (u v : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (zeroSetGraph X).Adj u v = (u ≠ v ∧ (u.val.zeroSet ∩ v.val.zeroSet).Nonempty) :=
  rfl

/-- Adjacency characterization in `ContinuousMap.zeroSetGraph`. -/
@[simp, grind =]
theorem zeroSetGraph_adj (u v : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (zeroSetGraph X).Adj u v ↔ u ≠ v ∧ (u.val.zeroSet ∩ v.val.zeroSet).Nonempty :=
  Iff.rfl

variable (X) in
/-- The **nonnegative zero-set intersection graph** $\Gamma(C_+(X))$ on nonunit functions in
$C(X, \mathbb{R}_{\ge 0})$, where distinct vertices $u \neq v$ are adjacent iff
$Z_+(u) \cap Z_+(v) \neq \emptyset$. -/
def nnrealZeroSetGraph : SimpleGraph {f : C(X, ℝ≥0) // ¬ IsUnit f} where
  Adj u v := u ≠ v ∧ (u.val.nnrealZeroSet ∩ v.val.nnrealZeroSet).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `ContinuousMap.nnrealZeroSetGraph`. -/
lemma nnrealZeroSetGraph_def (u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (nnrealZeroSetGraph X).Adj u v = (u ≠ v ∧
        (u.val.nnrealZeroSet ∩ v.val.nnrealZeroSet).Nonempty) :=
  rfl

/-- Adjacency characterization in `ContinuousMap.nnrealZeroSetGraph`. -/
@[simp, grind =]
theorem nnrealZeroSetGraph_adj (u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (nnrealZeroSetGraph X).Adj u v ↔ u ≠ v ∧ (u.val.nnrealZeroSet ∩ v.val.nnrealZeroSet).Nonempty :=
  Iff.rfl

variable (X) in
/-- The canonical induced graph embedding $\Gamma(C_+(X)) \hookrightarrow_{\mathrm{g}}
\Gamma(C(X))$ induced by the inclusion `ContinuousMap.nnrealToRealHom`. -/
def nnrealToRealGraphEmb : nnrealZeroSetGraph X ↪g zeroSetGraph X where
  toFun u := ⟨nnrealToRealHom u.val, fun h ↦ u.property ((isUnit_nnrealToRealHom_iff u.val).mp h)⟩
  inj' u v h := Subtype.ext (nnrealToRealHom_injective (congrArg Subtype.val h))
  map_rel_iff' {u v} := by
    rw [zeroSetGraph_adj, nnrealZeroSetGraph_adj]
    change (⟨nnrealToRealHom u.val,
        fun h ↦ u.property ((isUnit_nnrealToRealHom_iff u.val).mp h)⟩ : {f : C(X, ℝ) // ¬ IsUnit
            f}) ≠
        ⟨nnrealToRealHom v.val, fun h ↦ v.property ((isUnit_nnrealToRealHom_iff v.val).mp h)⟩ ∧
        ((nnrealToRealHom u.val).zeroSet ∩ (nnrealToRealHom v.val).zeroSet).Nonempty ↔
      u ≠ v ∧ (u.val.nnrealZeroSet ∩ v.val.nnrealZeroSet).Nonempty
    rw [zeroSet_nnrealToRealHom, zeroSet_nnrealToRealHom]
    refine and_congr_left' (not_congr ?_)
    exact ⟨fun h ↦ Subtype.ext (nnrealToRealHom_injective (congrArg Subtype.val h)),
      fun h ↦ by subst h; rfl⟩

/-- Evaluation of `ContinuousMap.nnrealToRealGraphEmb`. -/
@[simp, grind =]
theorem nnrealToRealGraphEmb_apply (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (nnrealToRealGraphEmb X u).val = nnrealToRealHom u.val :=
  rfl

/-- Precomposition with the inverse of a homeomorphism $X \simeq_{\mathrm{t}} Y$, bundled as a
ring isomorphism $C(X, R) \simeq+* C(Y, R)$. -/
def _root_.Homeomorph.continuousMapRingEquiv (R : Type*) [TopologicalSpace R]
    [Semiring R] [IsTopologicalSemiring R] (h : X ≃ₜ Y) : C(X, R) ≃+* C(Y, R) where
  toFun f := f.comp ⟨h.symm, h.symm.continuous⟩
  invFun g := g.comp ⟨h, h.continuous⟩
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' f₁ f₂ := by ext y; simp
  map_add' f₁ f₂ := by ext y; simp

/-- Evaluation of `Homeomorph.continuousMapRingEquiv`. -/
@[simp, grind =]
theorem _root_.Homeomorph.continuousMapRingEquiv_apply (R : Type*) [TopologicalSpace R]
    [Semiring R] [IsTopologicalSemiring R] (h : X ≃ₜ Y) (f : C(X, R)) (y : Y) :
    h.continuousMapRingEquiv R f y = f (h.symm y) :=
  rfl

/-- Evaluation of `(Homeomorph.continuousMapRingEquiv R h).symm`. -/
@[simp, grind =]
theorem _root_.Homeomorph.continuousMapRingEquiv_symm_apply (R : Type*) [TopologicalSpace R]
    [Semiring R] [IsTopologicalSemiring R] (h : X ≃ₜ Y) (g : C(Y, R)) (x : X) :
    (h.continuousMapRingEquiv R).symm g x = g (h x) :=
  rfl

private lemma isUnit_ringEquiv_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : R) : IsUnit (e x) ↔ IsUnit x :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u.map e.symm.toMonoidHom, by simp [hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨u.map e.toMonoidHom, by simp [hu]⟩⟩

private lemma zeroSet_inter_nonempty_iff_not_isUnit_sq_add_sq (f g : C(X, ℝ)) :
    (f.zeroSet ∩ g.zeroSet).Nonempty ↔ ¬ IsUnit (f ^ 2 + g ^ 2) := by
  rw [isUnit_iff_zeroSet_eq_empty, ← Set.not_nonempty_iff_eq_empty, not_not]
  have hz : (f ^ 2 + g ^ 2).zeroSet = f.zeroSet ∩ g.zeroSet := by
    ext x
    simp only [mem_zeroSet_iff, add_apply, pow_apply, Set.mem_inter_iff]
    constructor
    · intro h
      have h1 : f x ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (f x), sq_nonneg (g x), h]) (sq_nonneg (f x))
      have h2 : g x ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (f x), sq_nonneg (g x), h]) (sq_nonneg (g x))
      exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
    · rintro ⟨hf, hg⟩
      rw [hf, hg]
      ring
  rw [hz]

private lemma nnrealZeroSet_inter_nonempty_iff_not_isUnit_add (f g : C(X, ℝ≥0)) :
    (f.nnrealZeroSet ∩ g.nnrealZeroSet).Nonempty ↔ ¬ IsUnit (f + g) := by
  rw [isUnit_nnreal_iff_nnrealZeroSet_eq_empty, ← Set.not_nonempty_iff_eq_empty, not_not,
    nnrealZeroSet_add]

/-- Every ring isomorphism $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$ induces a graph
isomorphism $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$. -/
def _root_.RingEquiv.zeroSetGraphIso (e : C(X, ℝ) ≃+* C(Y, ℝ)) :
    zeroSetGraph X ≃g zeroSetGraph Y where
  toFun u := ⟨e u.val, by exact fun h ↦ u.property ((isUnit_ringEquiv_iff e u.val).mp h)⟩
  invFun v := ⟨e.symm v.val, by exact fun h ↦ v.property ((isUnit_ringEquiv_iff e.symm v.val).mp h)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_rel_iff' {u v} := by
    rw [zeroSetGraph_adj, zeroSetGraph_adj,
      zeroSet_inter_nonempty_iff_not_isUnit_sq_add_sq,
      zeroSet_inter_nonempty_iff_not_isUnit_sq_add_sq]
    have h1 : (⟨e u.val, by exact fun h ↦ u.property ((isUnit_ringEquiv_iff e u.val).mp h)⟩ :
        {g : C(Y, ℝ) // ¬ IsUnit g}) ≠
        ⟨e v.val, by exact fun h ↦ v.property ((isUnit_ringEquiv_iff e v.val).mp h)⟩ ↔ u ≠ v :=
      not_congr ⟨fun h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
        fun h ↦ Subtype.ext (congrArg (fun z ↦ e z.val) h)⟩
    have h2 : ¬ IsUnit ((e u.val) ^ 2 + (e v.val) ^ 2) ↔ ¬ IsUnit (u.val ^ 2 + v.val ^ 2) := by
      have heq : (e u.val) ^ 2 + (e v.val) ^ 2 = e (u.val ^ 2 + v.val ^ 2) := by simp
      rw [heq, isUnit_ringEquiv_iff e]
    exact and_congr h1 h2

/-- Evaluation of `RingEquiv.zeroSetGraphIso`. -/
@[simp, grind =]
theorem _root_.RingEquiv.zeroSetGraphIso_apply (e : C(X, ℝ) ≃+* C(Y, ℝ))
    (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (e.zeroSetGraphIso u).val = e u.val :=
  rfl

/-- Evaluation of `(RingEquiv.zeroSetGraphIso e).symm`. -/
@[simp, grind =]
theorem _root_.RingEquiv.zeroSetGraphIso_symm_apply (e : C(X, ℝ) ≃+* C(Y, ℝ))
    (v : {g : C(Y, ℝ) // ¬ IsUnit g}) :
    ((e.zeroSetGraphIso).symm v).val = e.symm v.val :=
  rfl

/-- Every semiring isomorphism $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$
induces a graph isomorphism $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
def _root_.RingEquiv.nnrealZeroSetGraphIso (e : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :
    nnrealZeroSetGraph X ≃g nnrealZeroSetGraph Y where
  toFun u := ⟨e u.val, by exact fun h ↦ u.property ((isUnit_ringEquiv_iff e u.val).mp h)⟩
  invFun v := ⟨e.symm v.val, by exact fun h ↦ v.property ((isUnit_ringEquiv_iff e.symm v.val).mp h)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_rel_iff' {u v} := by
    rw [nnrealZeroSetGraph_adj, nnrealZeroSetGraph_adj,
      nnrealZeroSet_inter_nonempty_iff_not_isUnit_add,
      nnrealZeroSet_inter_nonempty_iff_not_isUnit_add]
    have h1 : (⟨e u.val, by exact fun h ↦ u.property ((isUnit_ringEquiv_iff e u.val).mp h)⟩ :
        {g : C(Y, ℝ≥0) // ¬ IsUnit g}) ≠
        ⟨e v.val, by exact fun h ↦ v.property ((isUnit_ringEquiv_iff e v.val).mp h)⟩ ↔ u ≠ v :=
      not_congr ⟨fun h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
        fun h ↦ Subtype.ext (congrArg (fun z ↦ e z.val) h)⟩
    have h2 : ¬ IsUnit (e u.val + e v.val) ↔ ¬ IsUnit (u.val + v.val) := by
      have heq : e u.val + e v.val = e (u.val + v.val) := (map_add e u.val v.val).symm
      rw [heq, isUnit_ringEquiv_iff e]
    exact and_congr h1 h2

/-- Evaluation of `RingEquiv.nnrealZeroSetGraphIso`. -/
@[simp, grind =]
theorem _root_.RingEquiv.nnrealZeroSetGraphIso_apply (e : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0))
    (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (e.nnrealZeroSetGraphIso u).val = e u.val :=
  rfl

/-- Evaluation of `(RingEquiv.nnrealZeroSetGraphIso e).symm`. -/
@[simp, grind =]
theorem _root_.RingEquiv.nnrealZeroSetGraphIso_symm_apply (e : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0))
    (v : {g : C(Y, ℝ≥0) // ¬ IsUnit g}) :
    ((e.nnrealZeroSetGraphIso).symm v).val = e.symm v.val :=
  rfl

/-- Every homeomorphism $X \simeq_{\mathrm{t}} Y$ induces a graph isomorphism
$\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$. -/
def _root_.Homeomorph.zeroSetGraphIso (h : X ≃ₜ Y) :
    zeroSetGraph X ≃g zeroSetGraph Y :=
  (h.continuousMapRingEquiv ℝ).zeroSetGraphIso

/-- Evaluation of `Homeomorph.zeroSetGraphIso`. -/
@[simp, grind =]
theorem _root_.Homeomorph.zeroSetGraphIso_apply (h : X ≃ₜ Y)
    (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (h.zeroSetGraphIso u).val = u.val.comp ⟨h.symm, h.symm.continuous⟩ :=
  rfl

/-- Evaluation of `(Homeomorph.zeroSetGraphIso h).symm`. -/
@[simp, grind =]
theorem _root_.Homeomorph.zeroSetGraphIso_symm_apply (h : X ≃ₜ Y)
    (v : {g : C(Y, ℝ) // ¬ IsUnit g}) :
    ((h.zeroSetGraphIso).symm v).val = v.val.comp ⟨h, h.continuous⟩ :=
  rfl

/-- Every homeomorphism $X \simeq_{\mathrm{t}} Y$ induces a graph isomorphism
$\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
def _root_.Homeomorph.nnrealZeroSetGraphIso (h : X ≃ₜ Y) :
    nnrealZeroSetGraph X ≃g nnrealZeroSetGraph Y :=
  (h.continuousMapRingEquiv ℝ≥0).nnrealZeroSetGraphIso

/-- Evaluation of `Homeomorph.nnrealZeroSetGraphIso`. -/
@[simp, grind =]
theorem _root_.Homeomorph.nnrealZeroSetGraphIso_apply (h : X ≃ₜ Y)
    (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (h.nnrealZeroSetGraphIso u).val = u.val.comp ⟨h.symm, h.symm.continuous⟩ :=
  rfl

/-- Evaluation of `(Homeomorph.nnrealZeroSetGraphIso h).symm`. -/
@[simp, grind =]
theorem _root_.Homeomorph.nnrealZeroSetGraphIso_symm_apply (h : X ≃ₜ Y)
    (v : {g : C(Y, ℝ≥0) // ¬ IsUnit g}) :
    ((h.nnrealZeroSetGraphIso).symm v).val = v.val.comp ⟨h, h.continuous⟩ :=
  rfl

end ZeroSetGraphDef

section Invariants

variable {X : Type*} [TopologicalSpace X]

/-- Every vertex of $\Gamma(C(X))$ has extended distance at most $1$ from $0$. -/
theorem zeroSetGraph_edist_zero_le_one [Nonempty X] (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (zeroSetGraph X).edist (zeroSetGraphZero X) u ≤ 1 := by
  by_cases hu : u = zeroSetGraphZero X
  · subst hu; simp
  · refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
    refine ⟨Ne.symm hu, ?_⟩
    have h0 : (zeroSetGraphZero X).val.zeroSet = Set.univ := by ext x; simp
    rw [h0, Set.univ_inter]
    exact Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty u.val).mpr u.property)

/-- Every pair of vertices in $\Gamma(C(X))$ has extended distance at most $2$. -/
theorem zeroSetGraph_edist_le_two [Nonempty X] (u v : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (zeroSetGraph X).edist u v ≤ 2 := by
  calc
    (zeroSetGraph X).edist u v
      ≤ (zeroSetGraph X).edist u (zeroSetGraphZero X) +
          (zeroSetGraph X).edist (zeroSetGraphZero X) v := SimpleGraph.edist_triangle
    _ = (zeroSetGraph X).edist (zeroSetGraphZero X) u +
          (zeroSetGraph X).edist (zeroSetGraphZero X) v := by rw [SimpleGraph.edist_comm]
    _ ≤ 1 + 1 := add_le_add (zeroSetGraph_edist_zero_le_one u) (zeroSetGraph_edist_zero_le_one v)
    _ = 2 := by norm_num

/-- For any nonempty topological space $X$, the zero-set intersection graph $\Gamma(C(X))$ is
connected. -/
theorem zeroSetGraph_connected [Nonempty X] : (zeroSetGraph X).Connected := by
  have : Nonempty {f : C(X, ℝ) // ¬ IsUnit f} := ⟨zeroSetGraphZero X⟩
  exact ⟨fun u v ↦ SimpleGraph.edist_ne_top_iff_reachable.mp
    ((zeroSetGraph_edist_le_two u v).trans_lt (ENat.natCast_lt_top 2)).ne⟩

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, every vertex of $\Gamma(C(X))$
lies on a $3$-cycle (`SimpleGraph.IsTriangulated`). -/
theorem zeroSetGraph_isTriangulated [T35Space X] [Nontrivial X] :
    (zeroSetGraph X).IsTriangulated := by
  rw [SimpleGraph.isTriangulated_iff_exists_adj_adj]
  intro u
  by_cases hu0 : u = zeroSetGraphZero X
  · subst hu0
    obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
    obtain ⟨φ, hφc, hφ1, hφ2⟩ :=
      CompletelyRegularSpace.completely_regular x₁ {x₂} isClosed_singleton
        (fun h ↦ hne (Set.mem_singleton_iff.mp h))
    let f : C(X, ℝ) := ⟨fun x ↦ (φ x : ℝ), continuous_subtypeVal.comp hφc⟩
    have hf1 : f x₁ = 0 := congrArg Subtype.val hφ1
    have hf2 : f x₂ = 1 := congrArg Subtype.val (hφ2 (Set.mem_singleton x₂))
    have hf_nu : ¬ IsUnit f := by
      rw [isUnit_iff_zeroSet_eq_empty]
      intro he
      have hx₁ : x₁ ∈ f.zeroSet := hf1
      rw [he] at hx₁
      exact hx₁
    have h2f_nu : ¬ IsUnit (2 * f) := by
      rw [isUnit_iff_zeroSet_eq_empty]
      intro he
      have hx₁ : x₁ ∈ (2 * f).zeroSet := by change 2 * f x₁ = 0; rw [hf1, mul_zero]
      rw [he] at hx₁
      exact hx₁
    let v : {g : C(X, ℝ) // ¬ IsUnit g} := ⟨f, hf_nu⟩
    let w : {g : C(X, ℝ) // ¬ IsUnit g} := ⟨2 * f, h2f_nu⟩
    have huv : zeroSetGraphZero X ≠ v := fun h ↦ by
      have := DFunLike.congr_fun (congrArg Subtype.val h) x₂
      simp only [val_zeroSetGraphZero, zero_apply, v, hf2] at this
      exact zero_ne_one this
    have hvw : v ≠ w := fun h ↦ by
      have := DFunLike.congr_fun (congrArg Subtype.val h) x₂
      change f x₂ = 2 * f x₂ at this
      rw [hf2] at this
      norm_num at this
    have hwu : w ≠ zeroSetGraphZero X := fun h ↦ by
      have := DFunLike.congr_fun (congrArg Subtype.val h) x₂
      change 2 * f x₂ = 0 at this
      rw [hf2] at this
      norm_num at this
    refine ⟨v, w, ⟨huv, ⟨x₁, by simp [v, hf1]⟩⟩,
      ⟨hvw, ⟨x₁, by simp [v, w, hf1]⟩⟩,
      ⟨hwu, ⟨x₁, by simp [w, hf1]⟩⟩⟩
  · have hu_ne0 : u.val ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    have hx₀_ex : ∃ x₀ : X, u.val x₀ = 0 :=
      Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty u.val).mpr u.property)
    obtain ⟨x₀, hx₀⟩ := hx₀_ex
    have hx₁_ex : ∃ x₁ : X, u.val x₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact hu_ne0 (ContinuousMap.ext h)
    obtain ⟨x₁, hx₁⟩ := hx₁_ex
    have h2u_nu : ¬ IsUnit (2 * u.val) := by
      rw [isUnit_iff_zeroSet_eq_empty]
      intro he
      have hx : x₀ ∈ (2 * u.val).zeroSet := by change 2 * u.val x₀ = 0; rw [hx₀, mul_zero]
      rw [he] at hx
      exact hx
    let v : {g : C(X, ℝ) // ¬ IsUnit g} := zeroSetGraphZero X
    let w : {g : C(X, ℝ) // ¬ IsUnit g} := ⟨2 * u.val, h2u_nu⟩
    have hvw : v ≠ w := fun h ↦ by
      have := DFunLike.congr_fun (congrArg Subtype.val h) x₁
      change (0 : ℝ) = 2 * u.val x₁ at this
      exact hx₁ (by linarith)
    have hwu : w ≠ u := fun h ↦ by
      have := DFunLike.congr_fun (congrArg Subtype.val h) x₁
      change 2 * u.val x₁ = u.val x₁ at this
      exact hx₁ (by linarith)
    refine ⟨v, w, ⟨hu0, ⟨x₀, by simp [v, hx₀]⟩⟩,
      ⟨hvw, ⟨x₀, by simp [v, w, hx₀]⟩⟩,
      ⟨hwu, ⟨x₀, by simp [w, hx₀]⟩⟩⟩

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the extended diameter of
$\Gamma(C(X))$ equals $2$. -/
theorem zeroSetGraph_ediam [T35Space X] [Nontrivial X] :
    (zeroSetGraph X).ediam = 2 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le zeroSetGraph_edist_le_two) ?_
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  obtain ⟨φ, hφc, hφ1, hφ2⟩ :=
    CompletelyRegularSpace.completely_regular x₁ {x₂} isClosed_singleton
      (fun h ↦ hne (Set.mem_singleton_iff.mp h))
  let f : C(X, ℝ) := ⟨fun x ↦ (φ x : ℝ), continuous_subtypeVal.comp hφc⟩
  let g : C(X, ℝ) := 1 - f
  have hf1 : f x₁ = 0 := congrArg Subtype.val hφ1
  have hf2 : f x₂ = 1 := congrArg Subtype.val (hφ2 (Set.mem_singleton x₂))
  have hf_nu : ¬ IsUnit f := by
    rw [isUnit_iff_zeroSet_eq_empty]
    intro he
    have hx₁ : x₁ ∈ f.zeroSet := hf1
    rw [he] at hx₁
    exact hx₁
  have hg_nu : ¬ IsUnit g := by
    rw [isUnit_iff_zeroSet_eq_empty]
    intro he
    have hx₂ : x₂ ∈ g.zeroSet := by change 1 - f x₂ = 0; rw [hf2, sub_self]
    rw [he] at hx₂
    exact hx₂
  let u : {h : C(X, ℝ) // ¬ IsUnit h} := ⟨f, hf_nu⟩
  let v : {h : C(X, ℝ) // ¬ IsUnit h} := ⟨g, hg_nu⟩
  have huv_ne : u ≠ v := fun h ↦ by
    have := DFunLike.congr_fun (congrArg Subtype.val h) x₁
    simp only [u, v, g, sub_apply, one_apply, hf1, sub_zero] at this
    exact zero_ne_one this
  have huv_nadj : ¬ (zeroSetGraph X).Adj u v := fun h ↦ by
    obtain ⟨x, hx1, hx2⟩ := h.2
    have hfx : f x = 0 := hx1
    have hgx : 1 - f x = 0 := hx2
    linarith
  have h2 : (2 : ℕ∞) ≤ (zeroSetGraph X).edist u v := by
    by_contra hlt
    rw [not_le] at hlt
    have hle1 : (zeroSetGraph X).edist u v ≤ 1 := Order.le_of_lt_succ hlt
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · exact huv_nadj hadj
    · exact huv_ne heq
  exact h2.trans SimpleGraph.edist_le_ediam

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the diameter of $\Gamma(C(X))$
equals $2$. -/
theorem zeroSetGraph_diam [T35Space X] [Nontrivial X] :
    (zeroSetGraph X).diam = 2 := by
  simp [SimpleGraph.diam, zeroSetGraph_ediam]

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the extended girth of
$\Gamma(C(X))$ equals $3$. -/
theorem zeroSetGraph_egirth [T35Space X] [Nontrivial X] :
    (zeroSetGraph X).egirth = 3 := by
  refine le_antisymm ?_ SimpleGraph.three_le_egirth
  obtain ⟨w, hw, hlen⟩ := zeroSetGraph_isTriangulated (zeroSetGraphZero X)
  simpa [hlen] using hw.egirth_le_length

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the girth of $\Gamma(C(X))$
equals $3$. -/
theorem zeroSetGraph_girth [T35Space X] [Nontrivial X] :
    (zeroSetGraph X).girth = 3 := by
  simp [SimpleGraph.girth, zeroSetGraph_egirth]

end Invariants

/-! ### 3. Bose--Das ideal and clique theory for $\Gamma(C(X))$ -/

section BoseDasCliques

variable {X : Type*} [TopologicalSpace X]

/-- The set of nonunit vertices of $\Gamma(C(X))$ belonging to a proper ideal $I$ of
$C(X, \mathbb{R})$. -/
def realIdealVertices (I : Ideal C(X, ℝ)) (_hI : I ≠ ⊤) :
    Set {f : C(X, ℝ) // ¬ IsUnit f} :=
  {u | u.val ∈ I}

/-- Definitional unfolding of `ContinuousMap.realIdealVertices`. -/
lemma realIdealVertices_def (I : Ideal C(X, ℝ)) (hI : I ≠ ⊤) :
    realIdealVertices I hI = {u : {f : C(X, ℝ) // ¬ IsUnit f} | u.val ∈ I} :=
  rfl

/-- Membership characterization for `ContinuousMap.realIdealVertices`. -/
@[simp, grind =]
theorem mem_realIdealVertices_iff (I : Ideal C(X, ℝ)) (hI : I ≠ ⊤)
    {u : {f : C(X, ℝ) // ¬ IsUnit f}} :
    u ∈ realIdealVertices I hI ↔ u.val ∈ I :=
  Iff.rfl

/-- Every proper ideal $I \neq \top$ of $C(X, \mathbb{R})$ induces a clique in $\Gamma(C(X))$. -/
theorem isClique_realIdealVertices (I : Ideal C(X, ℝ)) (hI : I ≠ ⊤) :
    (zeroSetGraph X).IsClique (realIdealVertices I hI) := by
  intro u hu v hv huv
  refine ⟨huv, ?_⟩
  have hmem : u.val ^ 2 + v.val ^ 2 ∈ I :=
    I.add_mem (by rw [sq]; exact I.mul_mem_left u.val hu)
        (by rw [sq]; exact I.mul_mem_left v.val hv)
  have hnu : ¬ IsUnit (u.val ^ 2 + v.val ^ 2) := fun hunit ↦ hI (I.eq_top_of_isUnit_mem hmem hunit)
  exact (zeroSet_inter_nonempty_iff_not_isUnit_sq_add_sq u.val v.val).mpr hnu

/-- **Bose--Das Theorem (Maximal Ideals Give Maximal Cliques)**: for every maximal ideal $M$ of
$C(X, \mathbb{R})$, `realIdealVertices M hM.ne_top` is a maximal clique in $\Gamma(C(X))$. -/
theorem maximal_isClique_realIdealVertices_of_isMaximal {M : Ideal C(X, ℝ)} (hM : M.IsMaximal) :
    Maximal (zeroSetGraph X).IsClique (realIdealVertices M hM.ne_top) := by
  refine ⟨isClique_realIdealVertices M hM.ne_top, fun T hT hsub v hv ↦ ?_⟩
  by_contra hvM
  have hlt : M < M ⊔ Ideal.span {v.val} := lt_of_le_of_ne le_sup_left fun h ↦
    hvM (show v.val ∈ M from
      h ▸ (le_sup_right : Ideal.span {v.val} ≤ M ⊔ Ideal.span {v.val}) (Ideal.subset_span rfl))
  have htop : M ⊔ Ideal.span {v.val} = ⊤ :=
    by_contra fun hne ↦ hlt.ne (hM.eq_of_le hne le_sup_left)
  obtain ⟨m, hm, s, hs, hms⟩ :=
    Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : (1 : C(X, ℝ)) ∈ (⊤ : Ideal C(X, ℝ))))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hs
  have hm_nu : ¬ IsUnit m := fun hu ↦ hM.ne_top (M.eq_top_of_isUnit_mem hm hu)
  let u : {f : C(X, ℝ) // ¬ IsUnit f} := ⟨m, hm_nu⟩
  have huT : u ∈ T := hsub (show u.val ∈ M from hm)
  have huv : u ≠ v := fun h ↦ hvM (show v.val ∈ M from h ▸ hm)
  obtain ⟨x, hmx, hvx⟩ := (hT huT hv huv).2
  have h1 := DFunLike.congr_fun hms x
  simp only [add_apply, mul_apply, one_apply] at h1
  rw [show m x = 0 from hmx, show v.val x = 0 from hvx] at h1
  norm_num at h1

/-- Every maximal clique $M$ in $\Gamma(C(X))$ contains `zeroSetGraphZero X` when $X$ is
nonempty. -/
theorem zeroSetGraphZero_mem_of_maximal_isClique [Nonempty X]
    {M : Set {f : C(X, ℝ) // ¬ IsUnit f}} (hM : Maximal (zeroSetGraph X).IsClique M) :
    zeroSetGraphZero X ∈ M := by
  by_contra h0
  have hclique : (zeroSetGraph X).IsClique (insert (zeroSetGraphZero X) M) := by
    refine hM.1.insert fun v _ hne ↦ ⟨hne, ?_⟩
    have h0z : (zeroSetGraphZero X).val.zeroSet = Set.univ := by ext x; simp
    rw [h0z, Set.univ_inter]
    exact Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty v.val).mpr v.property)
  exact h0 (hM.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- Every maximal clique $M$ in $\Gamma(C(X))$ is closed upwards under zero-set inclusion: if
$u \in M$ and $Z(u) \subseteq Z(v)$, then $v \in M$. -/
theorem mem_of_zeroSet_subset_of_maximal_isClique {M : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    (hM : Maximal (zeroSetGraph X).IsClique M) {u v : {f : C(X, ℝ) // ¬ IsUnit f}}
    (hu : u ∈ M) (hsub : u.val.zeroSet ⊆ v.val.zeroSet) : v ∈ M := by
  by_contra hv
  have hclique : (zeroSetGraph X).IsClique (insert v M) := by
    refine hM.1.insert fun w hw hvw ↦ ⟨hvw, ?_⟩
    by_cases hwu : w = u
    · have hu_ne : u.val.zeroSet.Nonempty :=
        Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty u.val).mpr u.property)
      obtain ⟨x, hx⟩ := hu_ne
      exact ⟨x, hsub hx, hwu ▸ hx⟩
    · obtain ⟨x, hwx, hux⟩ := (hM.1 hw hu hwu).2
      exact ⟨x, hsub hux, hwx⟩
  exact hv (hM.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- When $X$ is nonempty, every maximal clique $M$ in $\Gamma(C(X))$ contains the vertex set of
some proper ideal $I \neq \top$ of $C(X, \mathbb{R})$. -/
theorem exists_ideal_subset_of_maximal_isClique [Nonempty X]
    {M : Set {f : C(X, ℝ) // ¬ IsUnit f}} (hM : Maximal (zeroSetGraph X).IsClique M) :
    ∃ (I : Ideal C(X, ℝ)) (hI : I ≠ ⊤), realIdealVertices I hI ⊆ M := by
  refine ⟨⊥, bot_ne_top, fun u hu ↦ ?_⟩
  have hu0 : u = zeroSetGraphZero X := Subtype.ext (Ideal.mem_bot.mp hu)
  rw [hu0]
  exact zeroSetGraphZero_mem_of_maximal_isClique hM

/-- When $X$ is nontrivial and Tychonoff ($T_{3\frac{1}{2}}$), every maximal clique $M$ in
$\Gamma(C(X))$ contains the vertex set of a nonzero proper ideal $I$ of $C(X, \mathbb{R})$. -/
theorem exists_nonzero_ideal_subset_of_maximal_isClique [T35Space X] [Nontrivial X]
    {M : Set {f : C(X, ℝ) // ¬ IsUnit f}} (hM : Maximal (zeroSetGraph X).IsClique M) :
    ∃ (I : Ideal C(X, ℝ)) (hI : I ≠ ⊤), I ≠ ⊥ ∧ realIdealVertices I hI ⊆ M := by
  have hM_ne : ∃ u ∈ M, u ≠ zeroSetGraphZero X := by
    by_contra h
    push Not at h
    have : Nontrivial {f : C(X, ℝ) // ¬ IsUnit f} := nontrivial_nonunit_real_iff.mpr inferInstance
    obtain ⟨v, hvn0⟩ := exists_ne (zeroSetGraphZero X)
    have hclique : (zeroSetGraph X).IsClique (insert v M) := by
      refine hM.1.insert fun w hw hvw ↦ ⟨hvw, ?_⟩
      rw [h w hw, val_zeroSetGraphZero]
      have h0z : (0 : C(X, ℝ)).zeroSet = Set.univ := by ext x; simp
      rw [h0z, Set.inter_univ]
      exact Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty v.val).mpr v.property)
    exact hvn0 (h v (hM.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _)))
  obtain ⟨u, huM, hu0⟩ := hM_ne
  let I : Ideal C(X, ℝ) := Ideal.span {u.val}
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (htop ▸ (Submodule.mem_top : (1 : C(X, ℝ)) ∈ _))
    exact u.property (isUnit_iff_exists_inv.mpr ⟨r, hr.symm⟩)
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ hu0 <| Subtype.ext <| by
    have : u.val ∈ (⊥ : Ideal C(X, ℝ)) := hbot ▸ Ideal.subset_span rfl
    exact Ideal.mem_bot.mp this
  refine ⟨I, hI_ne_top, hI_ne_bot, fun v hv ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hv
  have hsub : u.val.zeroSet ⊆ v.val.zeroSet := fun x hx ↦ by
    change v.val x = 0
    rw [hr, mul_apply, show u.val x = 0 from hx, zero_mul]
  exact mem_of_zeroSet_subset_of_maximal_isClique hM huM hsub

private lemma preimage_stoneCechUnit_closure_zeroSet (f : C(X, ℝ)) :
    stoneCechUnit ⁻¹' closure (stoneCechUnit '' f.zeroSet) = f.zeroSet := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_closure ⟨x, hx, rfl⟩⟩
  let g : X → unitInterval := fun y ↦
    ⟨min 1 |f y|, le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hg : Continuous g := Continuous.subtype_mk (continuous_const.min f.continuous.abs) _
  let G : StoneCech X → unitInterval := stoneCechExtend hg
  have hcl : closure (stoneCechUnit '' f.zeroSet) ⊆ G ⁻¹' {0} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage (continuous_stoneCechExtend hg))
    rintro _ ⟨y, hy, rfl⟩
    change stoneCechExtend hg (stoneCechUnit y) = 0
    rw [stoneCechExtend_stoneCechUnit]
    ext
    simp [g, show f y = 0 from hy]
  have hGx : G (stoneCechUnit x) = 0 := hcl hx
  change stoneCechExtend hg (stoneCechUnit x) = 0 at hGx
  rw [stoneCechExtend_stoneCechUnit] at hGx
  have hmin : min (1 : ℝ) |f x| = 0 := congrArg Subtype.val hGx
  rcases min_eq_iff.mp hmin with ⟨h1, _⟩ | ⟨habs, _⟩
  · exact absurd h1 one_ne_zero
  · exact abs_eq_zero.mp habs

/-- **Bose--Das Theorem (Stone--Čech Union Representation)**: every maximal clique $M$ in
$\Gamma(C(X))$ is equal to the union over $u \in M$ of the common maximal-ideal zero sets
$\{v \mid \forall p \in \beta X,\; u \in M^p \implies v \in M^p\}$. -/
theorem eq_biUnion_biInter_stoneCechMaximalIdeal_of_maximal_isClique
    {M : Set {f : C(X, ℝ) // ¬ IsUnit f}} (hM : Maximal (zeroSetGraph X).IsClique M) :
    M = ⋃ u ∈ M, {v | ∀ p : StoneCech X,
      u.val ∈ stoneCechMaximalIdeal p → v.val ∈ stoneCechMaximalIdeal p} := by
  refine Set.Subset.antisymm (fun u hu ↦ Set.mem_biUnion hu fun _ h ↦ h) ?_
  rintro v ⟨_, ⟨u, rfl⟩, hv⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hv
  obtain ⟨huM, hv⟩ := hv
  simp only [mem_stoneCechMaximalIdeal_iff] at hv
  have hsub : u.val.zeroSet ⊆ v.val.zeroSet := fun x hx ↦ by
    have hpx : stoneCechUnit x ∈ closure (stoneCechUnit '' v.val.zeroSet) :=
      hv (stoneCechUnit x) (subset_closure ⟨x, hx, rfl⟩)
    exact (preimage_stoneCechUnit_closure_zeroSet v.val).subset hpx
  exact mem_of_zeroSet_subset_of_maximal_isClique hM huM hsub

/-- For $p \in \beta X$, the germ ideal
$O^p := \{f \in C(X, \mathbb{R}) \mid p \in \mathrm{int}(\overline{\eta_X(Z(f))}^{\beta X})\}$. -/
def stoneCechGermIdeal (p : StoneCech X) : Ideal C(X, ℝ) where
  carrier := {f : C(X, ℝ) | p ∈ interior (closure (stoneCechUnit '' f.zeroSet))}
  zero_mem' := by
    have h0 : (0 : C(X, ℝ)).zeroSet = Set.univ := by ext x; simp
    change p ∈ interior (closure (stoneCechUnit '' (0 : C(X, ℝ)).zeroSet))
    rw [h0, Set.image_univ, denseRange_stoneCechUnit.closure_range, interior_univ]
    exact Set.mem_univ p
  add_mem' {f g} hf hg := by
    have hinter : f.zeroSet ∩ g.zeroSet ⊆ (f + g).zeroSet := fun x ⟨hfx, hgx⟩ ↦ by
      simp only [mem_zeroSet_iff, add_apply] at hfx hgx ⊢
      rw [hfx, hgx, add_zero]
    have hcl := TopologicalSpace.closure_stoneCechUnit_inter_of_mem_zeroSets
      (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f, rfl⟩)
      (TopologicalSpace.mem_zeroSets_iff.mpr ⟨g, rfl⟩)
    have hp_inter : p ∈ interior (closure (stoneCechUnit '' (f.zeroSet ∩ g.zeroSet))) := by
      rw [hcl, interior_inter]
      exact ⟨hf, hg⟩
    exact interior_mono (closure_mono (Set.image_mono hinter)) hp_inter
  smul_mem' r {f} hf := by
    have hsub : f.zeroSet ⊆ (r * f).zeroSet := fun x hx ↦ by
      simp only [mem_zeroSet_iff, mul_apply] at hx ⊢
      rw [hx, mul_zero]
    exact interior_mono (closure_mono (Set.image_mono hsub)) hf

/-- Definitional unfolding of `ContinuousMap.stoneCechGermIdeal`. -/
lemma stoneCechGermIdeal_def (p : StoneCech X) :
    (stoneCechGermIdeal p : Set C(X, ℝ)) =
      {f : C(X, ℝ) | p ∈ interior (closure (stoneCechUnit '' f.zeroSet))} :=
  rfl

/-- Membership characterization for `ContinuousMap.stoneCechGermIdeal`. -/
@[simp, grind =]
theorem mem_stoneCechGermIdeal_iff {p : StoneCech X} {f : C(X, ℝ)} :
    f ∈ stoneCechGermIdeal p ↔ p ∈ interior (closure (stoneCechUnit '' f.zeroSet)) :=
  Iff.rfl

/-- Every germ ideal $O^p$ is contained in the maximal ideal $M^p$. -/
theorem stoneCechGermIdeal_le_stoneCechMaximalIdeal (p : StoneCech X) :
    stoneCechGermIdeal p ≤ stoneCechMaximalIdeal p := fun _ hf ↦
  mem_stoneCechMaximalIdeal_iff.mpr (interior_subset (mem_stoneCechGermIdeal_iff.mp hf))

/-- Every germ ideal $O^p$ is proper. -/
theorem stoneCechGermIdeal_ne_top (p : StoneCech X) : stoneCechGermIdeal p ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : C(X, ℝ)) ∈ stoneCechMaximalIdeal p :=
    stoneCechGermIdeal_le_stoneCechMaximalIdeal p (htop ▸ Submodule.mem_top)
  have hz : (1 : C(X, ℝ)).zeroSet = ∅ := by ext x; simp
  rw [mem_stoneCechMaximalIdeal_iff, hz, Set.image_empty, closure_empty] at h1
  exact h1

/-- Every prime ideal $P \le M^p$ contains the germ ideal $O^p$. -/
theorem stoneCechGermIdeal_le_of_isPrime_le_stoneCechMaximalIdeal {P : Ideal C(X, ℝ)}
    (hP : P.IsPrime) {p : StoneCech X} (hPM : P ≤ stoneCechMaximalIdeal p) :
    stoneCechGermIdeal p ≤ P := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  intro f hf
  let U : Set (StoneCech X) := interior (closure (stoneCechUnit '' f.zeroSet))
  obtain ⟨g, hgc, hgp, hgU⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen p U isOpen_interior hf
  let gX : C(X, ℝ) := ⟨fun x ↦ 1 - (g (stoneCechUnit x) : ℝ),
    continuous_const.sub ((continuous_subtypeVal.comp hgc).comp continuous_stoneCechUnit)⟩
  have hgX_not_M : gX ∉ stoneCechMaximalIdeal p := fun hgX ↦ by
    have hcl : closure (stoneCechUnit '' gX.zeroSet) ⊆ {q | (g q : ℝ) = 1} := by
      refine closure_minimal ?_ (isClosed_singleton.preimage (continuous_subtypeVal.comp hgc))
      rintro _ ⟨x, hx, rfl⟩
      have hsub : 1 - (g (stoneCechUnit x) : ℝ) = 0 := hx
      change (g (stoneCechUnit x) : ℝ) = 1
      linarith
    have h1 : (g p : ℝ) = 1 := hcl hgX
    have h0 : (g p : ℝ) = 0 := congrArg Subtype.val hgp
    exact zero_ne_one (h0.symm.trans h1)
  have hgX_not_P : gX ∉ P := fun h ↦ hgX_not_M (hPM h)
  have hmul : gX * f = 0 := by
    ext x
    rw [mul_apply, zero_apply]
    by_cases hxU : stoneCechUnit x ∈ U
    · have hfx : f x = 0 :=
        (preimage_stoneCechUnit_closure_zeroSet f).subset
          (show stoneCechUnit x ∈ closure (stoneCechUnit '' f.zeroSet) from interior_subset hxU)
      rw [hfx, mul_zero]
    · have hg1 : (g (stoneCechUnit x) : ℝ) = 1 := congrArg Subtype.val (hgU hxU)
      change (1 - (g (stoneCechUnit x) : ℝ)) * f x = 0
      rw [hg1, sub_self, zero_mul]
  exact (hP.mem_or_mem (hmul ▸ P.zero_mem)).resolve_left hgX_not_P

/-- **Bose--Das Theorem (Prime Ideals Give Prime Cliques)**: for every prime ideal $P$ of
$C(X, \mathbb{R})$, `realIdealVertices P hP.ne_top` is a prime clique in $\Gamma(C(X))$. -/
theorem isPrimeClique_realIdealVertices_of_isPrime {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    (zeroSetGraph X).IsPrimeClique (realIdealVertices P hP.ne_top) := by
  refine ⟨isClique_realIdealVertices P hP.ne_top, fun u v hu hv huv hau hav ↦ ?_⟩
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨p, rfl, _⟩ := existsUnique_eq_stoneCechMaximalIdeal hM
  have hOp : stoneCechGermIdeal p ≤ P :=
    stoneCechGermIdeal_le_of_isPrime_le_stoneCechMaximalIdeal hP hPM
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  have mem_Mp_of_adj : ∀ w : {f : C(X, ℝ) // ¬ IsUnit f},
      w ∉ realIdealVertices P hP.ne_top →
      (∀ z ∈ realIdealVertices P hP.ne_top, (zeroSetGraph X).Adj w z) →
      w.val ∈ stoneCechMaximalIdeal p := by
    intro w _ haw
    by_contra hw_not
    obtain ⟨φ, hφc, hφp, hφ_cl⟩ :=
      CompletelyRegularSpace.completely_regular p (closure (stoneCechUnit '' w.val.zeroSet))
        isClosed_closure hw_not
    let k0 : C(X, ℝ) := ⟨fun x ↦ max 0 ((φ (stoneCechUnit x) : ℝ) - 1 / 2),
      continuous_const.max (((continuous_subtypeVal.comp hφc).comp
        continuous_stoneCechUnit).sub continuous_const)⟩
    have hk0_O : k0 ∈ stoneCechGermIdeal p := by
      let U : Set (StoneCech X) := {q | (φ q : ℝ) < 1 / 2}
      have hUo : IsOpen U := isOpen_lt (continuous_subtypeVal.comp hφc) continuous_const
      have hpU : p ∈ U := by change (φ p : ℝ) < 1 / 2; rw [hφp]; norm_num
      have hU_sub : U ⊆ closure (stoneCechUnit '' k0.zeroSet) := fun q hq ↦ by
        refine closure_mono ?_ (denseRange_stoneCechUnit.open_subset_closure_inter hUo hq)
        rintro _ ⟨hqU, ⟨x, rfl⟩⟩
        refine ⟨x, ?_, rfl⟩
        change max 0 ((φ (stoneCechUnit x) : ℝ) - 1 / 2) = 0
        exact max_eq_left (by linarith [show (φ (stoneCechUnit x) : ℝ) < 1 / 2 from hqU])
      exact mem_interior.mpr ⟨U, hU_sub, hUo, hpU⟩
    have hk0_P : k0 ∈ P := hOp hk0_O
    have hk0_nu : ¬ IsUnit k0 := fun hunit ↦ hP.ne_top (P.eq_top_of_isUnit_mem hk0_P hunit)
    obtain ⟨x, hwx, hkx⟩ := (haw ⟨k0, hk0_nu⟩ hk0_P).2
    have h1 : (φ (stoneCechUnit x) : ℝ) = 1 :=
      congrArg Subtype.val (hφ_cl (subset_closure ⟨x, hwx, rfl⟩))
    have h0 : max 0 ((φ (stoneCechUnit x) : ℝ) - 1 / 2) = 0 := hkx
    rw [h1] at h0
    norm_num at h0
  have huM : u.val ∈ stoneCechMaximalIdeal p := mem_Mp_of_adj u hu hau
  have hvM : v.val ∈ stoneCechMaximalIdeal p := mem_Mp_of_adj v hv hav
  have hsq : u.val ^ 2 + v.val ^ 2 ∈ stoneCechMaximalIdeal p :=
    (stoneCechMaximalIdeal p).add_mem
      (by rw [sq]; exact (stoneCechMaximalIdeal p).mul_mem_left _ huM)
      (by rw [sq]; exact (stoneCechMaximalIdeal p).mul_mem_left _ hvM)
  have hnu : ¬ IsUnit (u.val ^ 2 + v.val ^ 2) := fun hunit ↦
    (isMaximal_stoneCechMaximalIdeal p).ne_top
      ((stoneCechMaximalIdeal p).eq_top_of_isUnit_mem hsq hunit)
  exact ⟨huv, (zeroSet_inter_nonempty_iff_not_isUnit_sq_add_sq u.val v.val).mpr hnu⟩

/-- **Bose--Das Theorem**: every prime ideal $P$ of $C(X, \mathbb{R})$ is contained in a unique
maximal ideal, and `realIdealVertices P hP.ne_top` is contained in a unique maximal clique in
$\Gamma(C(X))$, namely `closedCommonNeighbors (zeroSetGraph X) (realIdealVertices P hP.ne_top)`.
-/
theorem existsUnique_maximal_isClique_superset_of_isPrime {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    ∃! M : Set {f : C(X, ℝ) // ¬ IsUnit f},
      Maximal (zeroSetGraph X).IsClique M ∧ realIdealVertices P hP.ne_top ⊆ M :=
  SimpleGraph.existsUnique_maximal_isClique_superset_of_isPrimeClique
    (isPrimeClique_realIdealVertices_of_isPrime hP)

/-- The canonical prime clique $O_M$ associated to a vertex set $M \subseteq V(\Gamma(C(X)))$,
defined as the union over all proper ideals $N$ with $V(N) \subseteq M$ of the vertices belonging to
$\bigcap \{O^p \mid N \le M^p\}$. -/
def primeCliqueOfMaximal (M : Set {f : C(X, ℝ) // ¬ IsUnit f}) :
    Set {f : C(X, ℝ) // ¬ IsUnit f} :=
  ⋃ N ∈ {I : Ideal C(X, ℝ) | I ≠ ⊤ ∧ ∀ u, u.val ∈ I → u ∈ M},
    {v | ∀ p : StoneCech X, N ≤ stoneCechMaximalIdeal p → v.val ∈ stoneCechGermIdeal p}

/-- Definitional unfolding of `ContinuousMap.primeCliqueOfMaximal`. -/
lemma primeCliqueOfMaximal_def (M : Set {f : C(X, ℝ) // ¬ IsUnit f}) :
    primeCliqueOfMaximal M =
      ⋃ N ∈ {I : Ideal C(X, ℝ) | I ≠ ⊤ ∧ ∀ u, u.val ∈ I → u ∈ M},
        {v | ∀ p : StoneCech X, N ≤ stoneCechMaximalIdeal p → v.val ∈ stoneCechGermIdeal p} :=
  rfl

/-- Membership characterization for `ContinuousMap.primeCliqueOfMaximal`. -/
theorem mem_primeCliqueOfMaximal_iff {M : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    {v : {f : C(X, ℝ) // ¬ IsUnit f}} :
    v ∈ primeCliqueOfMaximal M ↔
      ∃ N : Ideal C(X, ℝ), N ≠ ⊤ ∧ (∀ u, u.val ∈ N → u ∈ M) ∧
        ∀ p : StoneCech X, N ≤ stoneCechMaximalIdeal p → v.val ∈ stoneCechGermIdeal p := by
  simp only [primeCliqueOfMaximal_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨N, ⟨hN, hNM⟩, hv⟩ ↦ ⟨N, hN, hNM, hv⟩, fun ⟨N, hN, hNM, hv⟩ ↦ ⟨N, ⟨hN, hNM⟩, hv⟩⟩

/-- For any maximal clique $M$ in $\Gamma(C(X))$, `primeCliqueOfMaximal M ⊆ M`. -/
theorem primeCliqueOfMaximal_subset_of_maximal {M : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    (hM : Maximal (zeroSetGraph X).IsClique M) :
    primeCliqueOfMaximal M ⊆ M := by
  intro v hv
  rw [mem_primeCliqueOfMaximal_iff] at hv
  obtain ⟨N, hN_ne, hNM, hv_germ⟩ := hv
  by_contra hvM
  have hclique : (zeroSetGraph X).IsClique (insert v M) := by
    refine hM.1.insert fun w hw hvw ↦ ⟨hvw, ?_⟩
    have hsup_ne_top : N ⊔ Ideal.span {w.val} ≠ ⊤ := by
      intro htop
      obtain ⟨n, hn, s, hs, hns⟩ :=
        Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : (1 : C(X, ℝ)) ∈ (⊤ : Ideal C(X, ℝ))))
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hs
      have hn_nu : ¬ IsUnit n := fun hu ↦ hN_ne (N.eq_top_of_isUnit_mem hn hu)
      let u : {f : C(X, ℝ) // ¬ IsUnit f} := ⟨n, hn_nu⟩
      have huM : u ∈ M := hNM u hn
      have huw : u ≠ w := fun h ↦ by
        have hn_eq : n = w.val := congrArg Subtype.val h
        rw [hn_eq] at hns
        exact w.property (isUnit_iff_exists_inv.mpr ⟨1 + r, by linear_combination hns⟩)
      obtain ⟨x, hnx, hwx⟩ := (hM.1 huM hw huw).2
      have h1 := DFunLike.congr_fun hns x
      simp only [add_apply, mul_apply, one_apply] at h1
      rw [show n x = 0 from hnx, show w.val x = 0 from hwx] at h1
      norm_num at h1
    obtain ⟨𝔐, h𝔐_max, hle⟩ := (N ⊔ Ideal.span {w.val}).exists_le_maximal hsup_ne_top
    obtain ⟨p, rfl, _⟩ := existsUnique_eq_stoneCechMaximalIdeal h𝔐_max
    have hNp : N ≤ stoneCechMaximalIdeal p := le_sup_left.trans hle
    have hw_mem : w.val ∈ stoneCechMaximalIdeal p :=
      (le_sup_right.trans hle) (Ideal.subset_span rfl)
    have hv_mem : v.val ∈ stoneCechMaximalIdeal p :=
      stoneCechGermIdeal_le_stoneCechMaximalIdeal p (hv_germ p hNp)
    have hsq : w.val ^ 2 + v.val ^ 2 ∈ stoneCechMaximalIdeal p :=
      (stoneCechMaximalIdeal p).add_mem
        (by rw [sq]; exact (stoneCechMaximalIdeal p).mul_mem_left _ hw_mem)
        (by rw [sq]; exact (stoneCechMaximalIdeal p).mul_mem_left _ hv_mem)
    have hnu : ¬ IsUnit (w.val ^ 2 + v.val ^ 2) := fun hu ↦
      (isMaximal_stoneCechMaximalIdeal p).ne_top
        ((stoneCechMaximalIdeal p).eq_top_of_isUnit_mem hsq hu)
    exact Set.inter_comm _ _ ▸ (zeroSet_inter_nonempty_iff_not_isUnit_sq_add_sq w.val v.val).mpr hnu
  exact hvM (hM.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- **Bose--Das Theorem**: for any maximal clique $M$ in $\Gamma(C(X))$, `primeCliqueOfMaximal M`
is a prime clique contained in $M$, so $M$ is the unique maximal clique containing
`primeCliqueOfMaximal M`. -/
theorem isPrimeClique_primeCliqueOfMaximal {M : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    (hM : Maximal (zeroSetGraph X).IsClique M) :
    (zeroSetGraph X).IsPrimeClique (primeCliqueOfMaximal M) := by
  have hsub : primeCliqueOfMaximal M ⊆ M := primeCliqueOfMaximal_subset_of_maximal hM
  refine ⟨hM.1.subset hsub, fun u v hu hv huv hau hav ↦ ?_⟩
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  have mem_M_of_adj : ∀ w : {f : C(X, ℝ) // ¬ IsUnit f},
      w ∉ primeCliqueOfMaximal M →
      (∀ z ∈ primeCliqueOfMaximal M, (zeroSetGraph X).Adj w z) → w ∈ M := by
    intro w _ haw
    by_contra hwM
    have hnot_cl : ¬ (zeroSetGraph X).IsClique (insert w M) := fun hc ↦
      hwM (hM.2 hc (Set.subset_insert _ _) (Set.mem_insert _ _))
    rw [SimpleGraph.isClique_insert] at hnot_cl
    push Not at hnot_cl
    obtain ⟨m, hmM, hmw, hnadj⟩ := hnot_cl hM.1
    have hdisj_X : Disjoint w.val.zeroSet m.val.zeroSet := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne
      exact hnadj ⟨hmw, hne⟩
    have hdisj_sc :
        Disjoint (closure (stoneCechUnit '' w.val.zeroSet))
          (closure (stoneCechUnit '' m.val.zeroSet)) :=
      TopologicalSpace.disjoint_closure_stoneCechUnit_of_mem_zeroSets
        (TopologicalSpace.mem_zeroSets_iff.mpr ⟨w.val, rfl⟩)
        (TopologicalSpace.mem_zeroSets_iff.mpr ⟨m.val, rfl⟩) hdisj_X
    obtain ⟨φ, hφ_m, hφ_w, _⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_closure isClosed_closure hdisj_sc.symm
    let k0 : C(X, ℝ) := ⟨fun x ↦ max 0 (φ (stoneCechUnit x) - 1 / 2),
      continuous_const.max ((φ.continuous.comp continuous_stoneCechUnit).sub continuous_const)⟩
    have hm_ne_empty : m.val.zeroSet.Nonempty :=
      Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty m.val).mpr m.property)
    obtain ⟨x₀, hx₀⟩ := hm_ne_empty
    have hk0_nu : ¬ IsUnit k0 := by
      rw [isUnit_iff_zeroSet_eq_empty]
      intro he
      have hφx₀ : φ (stoneCechUnit x₀) = 0 := hφ_m (subset_closure ⟨x₀, hx₀, rfl⟩)
      have hx₀_k : x₀ ∈ k0.zeroSet := by
        change max 0 (φ (stoneCechUnit x₀) - 1 / 2) = 0
        rw [hφx₀]
        norm_num
      rw [he] at hx₀_k
      exact hx₀_k
    let k : {f : C(X, ℝ) // ¬ IsUnit f} := ⟨k0, hk0_nu⟩
    let N : Ideal C(X, ℝ) := Ideal.span {m.val}
    have hN_ne : N ≠ ⊤ := fun htop ↦ by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (htop ▸ (Submodule.mem_top : (1 : C(X, ℝ)) ∈ _))
      exact m.property (isUnit_iff_exists_inv.mpr ⟨r, hr.symm⟩)
    have hNM : ∀ y, y.val ∈ N → y ∈ M := fun y hy ↦ by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hy
      have hsub_m : m.val.zeroSet ⊆ y.val.zeroSet := fun x hx ↦ by
        change y.val x = 0
        rw [hr, mul_apply, show m.val x = 0 from hx, zero_mul]
      exact mem_of_zeroSet_subset_of_maximal_isClique hM hmM hsub_m
    have hk_in : k ∈ primeCliqueOfMaximal M := by
      rw [mem_primeCliqueOfMaximal_iff]
      refine ⟨N, hN_ne, hNM, fun p hNp ↦ ?_⟩
      have hmp : m.val ∈ stoneCechMaximalIdeal p := hNp (Ideal.subset_span rfl)
      have hφp : φ p = 0 := hφ_m hmp
      let U : Set (StoneCech X) := {q | φ q < 1 / 2}
      have hUo : IsOpen U := isOpen_lt φ.continuous continuous_const
      have hpU : p ∈ U := by change φ p < 1 / 2; rw [hφp]; norm_num
      have hU_sub : U ⊆ closure (stoneCechUnit '' k0.zeroSet) := fun q hq ↦ by
        refine closure_mono ?_ (denseRange_stoneCechUnit.open_subset_closure_inter hUo hq)
        rintro _ ⟨hqU, ⟨x, rfl⟩⟩
        refine ⟨x, ?_, rfl⟩
        change max 0 (φ (stoneCechUnit x) - 1 / 2) = 0
        exact max_eq_left (by linarith [show φ (stoneCechUnit x) < 1 / 2 from hqU])
      exact mem_interior.mpr ⟨U, hU_sub, hUo, hpU⟩
    obtain ⟨x, hwx, hkx⟩ := (haw k hk_in).2
    have h1 : φ (stoneCechUnit x) = 1 := hφ_w (subset_closure ⟨x, hwx, rfl⟩)
    have h0 : max 0 (φ (stoneCechUnit x) - 1 / 2) = 0 := hkx
    rw [h1] at h0
    norm_num at h0
  exact hM.1 (mem_M_of_adj u hu hau) (mem_M_of_adj v hv hav) huv

end BoseDasCliques

/-! ### 4. Closed neighborhood characterization of zero-set inclusion -/

section ClosedNeighborhoods

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Containment of closed neighborhoods in $\Gamma(C(X))$ characterizes inclusion of zero sets:
$N[u] \subseteq N[v]$ iff $Z(u) \subseteq Z(v)$. -/
theorem closedNeighborSet_zeroSetGraph_subset_iff (u v : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (zeroSetGraph X).closedNeighborSet u ⊆ (zeroSetGraph X).closedNeighborSet v ↔
      u.val.zeroSet ⊆ v.val.zeroSet := by
  refine ⟨fun hsub x₀ hx₀ ↦ ?_, fun hsub w hw ↦ ?_⟩
  · have hu_in_v : u ∈ (zeroSetGraph X).closedNeighborSet v :=
      hsub ((zeroSetGraph X).self_mem_closedNeighborSet u)
    have huv_ne : (u.val.zeroSet ∩ v.val.zeroSet).Nonempty := by
      rcases ((zeroSetGraph X).mem_closedNeighborSet v u).mp hu_in_v with huv | hadj
      · rw [huv, Set.inter_self]
        exact Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty v.val).mpr v.property)
      · exact Set.inter_comm _ _ ▸ hadj.2
    by_contra hx₀v
    have hv_pos : 0 < |v.val x₀| := abs_pos.mpr hx₀v
    let w0 : C(X, ℝ) := ⟨fun x ↦ max 0 (|v.val x₀| / 2 - |v.val x|),
      continuous_const.max (continuous_const.sub v.val.continuous.abs)⟩
    have hw0_x₀ : w0 x₀ = 0 := by
      change max 0 (|v.val x₀| / 2 - |v.val x₀|) = 0
      exact max_eq_left (by linarith)
    have hw0_nu : ¬ IsUnit w0 := by
      rw [isUnit_iff_zeroSet_eq_empty]
      intro he
      have hx : x₀ ∈ w0.zeroSet := hw0_x₀
      rw [he] at hx
      exact hx
    let w : {f : C(X, ℝ) // ¬ IsUnit f} := ⟨w0, hw0_nu⟩
    have hw_disj : v.val.zeroSet ∩ w0.zeroSet = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, mem_zeroSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hvy hwy
      have h0 : max 0 (|v.val x₀| / 2 - |v.val y|) = 0 := hwy
      rw [hvy, abs_zero, sub_zero] at h0
      have hle : |v.val x₀| / 2 ≤ 0 := le_trans (le_max_right _ _) h0.le
      linarith
    have hw_in_u : w ∈ (zeroSetGraph X).closedNeighborSet u := by
      by_cases hwu : w = u
      · subst hwu; simp
      · refine Or.inr ⟨Ne.symm hwu, ⟨x₀, hx₀, hw0_x₀⟩⟩
    rcases ((zeroSetGraph X).mem_closedNeighborSet v w).mp (hsub hw_in_u) with hwv | hadj
    · obtain ⟨y, _, hyw⟩ := huv_ne
      have hy_w0 : y ∈ w0.zeroSet := by
        change w.val y = 0
        rw [hwv]
        exact hyw
      have : y ∈ v.val.zeroSet ∩ w0.zeroSet := ⟨hyw, hy_w0⟩
      rw [hw_disj] at this
      exact this
    · obtain ⟨y, hy⟩ := hadj.2
      rw [hw_disj] at hy
      exact hy
  · rcases ((zeroSetGraph X).mem_closedNeighborSet u w).mp hw with hwu | hadj
    · by_cases huv : u = v
      · rw [hwu, huv]; simp
      · refine Or.inr ⟨fun h ↦ huv (h.trans hwu).symm, ?_⟩
        obtain ⟨x, hx⟩ :=
          Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty u.val).mpr u.property)
        exact ⟨x, hsub hx, hwu ▸ hx⟩
    · by_cases hwv : w = v
      · subst hwv; simp
      · obtain ⟨x, hux, hwx⟩ := hadj.2
        exact Or.inr ⟨Ne.symm hwv, ⟨x, hsub hux, hwx⟩⟩

/-- Every graph isomorphism $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ preserves
and reflects zero-set inclusion: $Z(u) \subseteq Z(v) \iff Z(\varphi(u)) \subseteq Z(\varphi(v))$.
-/
theorem zeroSet_subset_iff_of_zeroSetGraph_iso (φ : zeroSetGraph X ≃g zeroSetGraph Y)
    (u v : {f : C(X, ℝ) // ¬ IsUnit f}) :
    u.val.zeroSet ⊆ v.val.zeroSet ↔ (φ u).val.zeroSet ⊆ (φ v).val.zeroSet := by
  rw [← closedNeighborSet_zeroSetGraph_subset_iff, ← closedNeighborSet_zeroSetGraph_subset_iff,
    ← φ.image_closedNeighborSet u, ← φ.image_closedNeighborSet v,
    Set.image_subset_image_iff φ.injective]

/-- Every graph isomorphism $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ preserves
and reflects equality of zero sets. -/
theorem zeroSet_eq_iff_of_zeroSetGraph_iso (φ : zeroSetGraph X ≃g zeroSetGraph Y)
    (u v : {f : C(X, ℝ) // ¬ IsUnit f}) :
    u.val.zeroSet = v.val.zeroSet ↔ (φ u).val.zeroSet = (φ v).val.zeroSet := by
  simp only [Set.Subset.antisymm_iff, zeroSet_subset_iff_of_zeroSetGraph_iso φ]

end ClosedNeighborhoods

end ContinuousMap
