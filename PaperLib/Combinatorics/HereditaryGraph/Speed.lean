module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hereditary Graph Classes, Labeled Speed, and Locally Bounded Coverings

Reusable Layer-3 foundations for hereditary graph classes, the labeled speed of growth
$|\mathcal{X}_n|$ on vertex set `Fin n`, the factorial layer of growth
$\log |\mathcal{X}_n| = O(n \log n)$, locally bounded graph coverings, induced bipartite subgraphs
$G[A, B]$, and the unconditional Lozin–Mayhill–Zamaraev locally bounded covering theorem for
at-most-factorial speed.

## Main declarations

- **Graph classes & hereditary classes**: `SimpleGraph.GraphClass`, `GraphClass.Subset`,
  `GraphClass.union`, `GraphClass.inter`, `GraphClass.compl`, `GraphClass.cliqueOrIndepClass`,
  `SimpleGraph.IsGraphClass`, `SimpleGraph.IsHereditaryGraphClass`, `SimpleGraph.FreeGraphClass`,
  `isHereditaryGraphClass_freeGraphClass`, `isHereditaryGraphClass_iff_exists_freeGraphClass`,
  `IsHereditaryGraphClass.of_embedding`, `IsGraphClass.of_iso_iff`, `IsGraphClass.union`,
  `IsHereditaryGraphClass.inter`.
- **Labeled speed & factorial layer**: `SimpleGraph.labeledGraphsInClass`,
  `SimpleGraph.classSpeed`, `SimpleGraph.HasAtMostFactorialSpeed`,
  `hasAtMostFactorialSpeed_iff_exists_real_log_bound_of_two_le`,
  `hasAtMostFactorialSpeed_iff_exists_nat_pow_bound`,
  `hasAtMostFactorialSpeed_iff_exists_two_nat_pow_bound`,
  `hasAtMostFactorialSpeed_of_injective_encoding`, `HasAtMostFactorialSpeed.mono`,
  `HasAtMostFactorialSpeed.union`, `classSpeed_cliqueOrIndepClass_le_two`,
  `hasAtMostFactorialSpeed_cliqueOrIndepClass`.
- **Coverings & induced bipartite subgraphs**: `SimpleGraph.IsGraphCovering`,
  `SimpleGraph.IsVertexBoundedFamily`, `isVertexBoundedFamily_iff_of_finite`,
  `SimpleGraph.IsLocallyBoundedCovering`, `SimpleGraph.inducedBipartite`, `inducedBipartite_adj`,
  `SimpleGraph.inducedBipartiteCommIso`, `SimpleGraph.PartitionCoverIdx`,
  `SimpleGraph.partitionCoverSets`, `SimpleGraph.partitionCoverGraphs`,
  `isLocallyBoundedCovering_partitionCovering`.
- **Lozin–Mayhill–Zamaraev theorem & corollaries**:
  `hasAtMostFactorialSpeed_of_locallyBoundedCovering`,
  `hasAtMostFactorialSpeed_of_partition_covering`,
  `hasAtMostFactorialSpeed_of_partition_covering_ne`.
- **Witnesses**: `isHereditaryGraphClass_cliqueOrIndepClass`, `exists_not_isGraphClass`,
  `exists_not_isHereditaryGraphClass`, `not_hasAtMostFactorialSpeed_univ`,
  `isLocallyBoundedCovering_self`, `isLocallyBoundedCovering_top_fin_two`,
  `not_isLocallyBoundedCovering_top_fin_two_two_univ_one`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Graph Classes and Hereditary Graph Classes -/

section GraphClasses

/-- A predicate on simple graphs over `Type`-level vertex sets. -/
abbrev GraphClass := ∀ ⦃V : Type⦄, SimpleGraph V → Prop

namespace GraphClass

/-- Inclusion of graph classes: every graph in `X` belongs to `Y`. -/
def Subset (X Y : GraphClass) : Prop := ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Y G

lemma subset_def (X Y : GraphClass) :
    X.Subset Y ↔ ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Y G := Iff.rfl

lemma Subset.refl (X : GraphClass) : X.Subset X := fun _ _ h ↦ h

lemma Subset.trans {X Y Z : GraphClass} (hXY : X.Subset Y) (hYZ : Y.Subset Z) : X.Subset Z :=
  fun _ G hG ↦ hYZ G (hXY G hG)

/-- The union of two graph classes. -/
def union (X Y : GraphClass) : GraphClass := fun ⦃_⦄ G ↦ X G ∨ Y G

lemma union_def (X Y : GraphClass) : X.union Y = fun ⦃_⦄ G ↦ X G ∨ Y G := rfl

@[simp, grind =] lemma union_apply (X Y : GraphClass) {V : Type} (G : SimpleGraph V) :
    (X.union Y) G ↔ X G ∨ Y G := Iff.rfl

lemma subset_union_left (X Y : GraphClass) : X.Subset (X.union Y) := fun _ _ h ↦ Or.inl h

lemma subset_union_right (X Y : GraphClass) : Y.Subset (X.union Y) := fun _ _ h ↦ Or.inr h

/-- The intersection of two graph classes. -/
def inter (X Y : GraphClass) : GraphClass := fun ⦃_⦄ G ↦ X G ∧ Y G

lemma inter_def (X Y : GraphClass) : X.inter Y = fun ⦃_⦄ G ↦ X G ∧ Y G := rfl

@[simp, grind =] lemma inter_apply (X Y : GraphClass) {V : Type} (G : SimpleGraph V) :
    (X.inter Y) G ↔ X G ∧ Y G := Iff.rfl

lemma inter_subset_left (X Y : GraphClass) : (X.inter Y).Subset X := fun _ _ h ↦ h.1

lemma inter_subset_right (X Y : GraphClass) : (X.inter Y).Subset Y := fun _ _ h ↦ h.2

/-- The complement of a graph class (all graphs not belonging to `X`). -/
def compl (X : GraphClass) : GraphClass := fun ⦃_⦄ G ↦ ¬ X G

lemma compl_def (X : GraphClass) : X.compl = fun ⦃_⦄ G ↦ ¬ X G := rfl

@[simp, grind =] lemma compl_apply (X : GraphClass) {V : Type} (G : SimpleGraph V) :
    X.compl G ↔ ¬ X G := Iff.rfl

/-- The class of complete graphs (cliques) and empty graphs (independent sets). -/
def cliqueOrIndepClass : GraphClass := fun ⦃_⦄ G ↦ G = ⊤ ∨ G = ⊥

lemma cliqueOrIndepClass_def : cliqueOrIndepClass = fun ⦃_⦄ G ↦ G = ⊤ ∨ G = ⊥ := rfl

@[simp, grind =] lemma cliqueOrIndepClass_apply {V : Type} (G : SimpleGraph V) :
    cliqueOrIndepClass G ↔ G = ⊤ ∨ G = ⊥ := Iff.rfl

end GraphClass

/-- A graph predicate `X` is a **graph class** if it is closed under graph isomorphism. -/
def IsGraphClass (X : GraphClass) : Prop :=
  ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {H : SimpleGraph W}, G ≃g H → X G → X H

lemma isGraphClass_def (X : GraphClass) :
    IsGraphClass X ↔
      ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {H : SimpleGraph W}, G ≃g H → X G → X H := Iff.rfl

lemma IsGraphClass.of_iso {X : GraphClass} (hX : IsGraphClass X) {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : X G) : X H := hX e hG

/-- An isomorphism-closed graph class assigns the same membership to isomorphic graphs. -/
lemma IsGraphClass.of_iso_iff {X : GraphClass} (hX : IsGraphClass X) {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : X G ↔ X H := ⟨hX e, hX e.symm⟩

/-- The union of two isomorphism-closed graph classes is a graph class. -/
lemma IsGraphClass.union {X Y : GraphClass} (hX : IsGraphClass X) (hY : IsGraphClass Y) :
    IsGraphClass (X.union Y) := fun _ _ _ _ e h ↦
  h.elim (fun hG ↦ Or.inl (hX e hG)) (fun hG ↦ Or.inr (hY e hG))

/-- The intersection of two isomorphism-closed graph classes is a graph class. -/
lemma IsGraphClass.inter {X Y : GraphClass} (hX : IsGraphClass X) (hY : IsGraphClass Y) :
    IsGraphClass (X.inter Y) := fun _ _ _ _ e h ↦ ⟨hX e h.1, hY e h.2⟩

/-- The complement of an isomorphism-closed graph class is a graph class. -/
lemma IsGraphClass.compl {X : GraphClass} (hX : IsGraphClass X) : IsGraphClass X.compl :=
  fun _ _ _ _ e hG hH ↦ hG (hX e.symm hH)

/-- A graph class `X` is **hereditary** if it is closed under isomorphism and under taking
induced subgraphs. -/
def IsHereditaryGraphClass (X : GraphClass) : Prop :=
  IsGraphClass X ∧ ∀ ⦃V : Type⦄ (G : SimpleGraph V) (s : Set V), X G → X (G.induce s)

lemma isHereditaryGraphClass_def (X : GraphClass) :
    IsHereditaryGraphClass X ↔
      IsGraphClass X ∧ ∀ ⦃V : Type⦄ (G : SimpleGraph V) (s : Set V), X G → X (G.induce s) :=
  Iff.rfl

lemma IsHereditaryGraphClass.isGraphClass {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    IsGraphClass X := hX.1

lemma IsHereditaryGraphClass.induce {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {V : Type} (G : SimpleGraph V) (s : Set V) (hG : X G) : X (G.induce s) := hX.2 G s hG

/-- A hereditary graph class is closed downward under induced embeddings. -/
lemma IsHereditaryGraphClass.of_embedding {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G) (hG : X G) : X H :=
  hX.1 (⟨Equiv.ofInjective f f.injective, fun {_ _} ↦ f.map_rel_iff'⟩ :
    H ≃g G.induce (Set.range f)).symm (hX.2 G (Set.range f) hG)

/-- A hereditary graph class is closed downward under induced-subgraph containment `⊴`. -/
lemma IsHereditaryGraphClass.of_isIndContained {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (h : H ⊴ G) (hG : X G) : X H :=
  let ⟨f⟩ := h; hX.of_embedding f hG

/-- The union of two hereditary graph classes is hereditary. -/
lemma IsHereditaryGraphClass.union {X Y : GraphClass} (hX : IsHereditaryGraphClass X)
    (hY : IsHereditaryGraphClass Y) : IsHereditaryGraphClass (X.union Y) :=
  ⟨hX.1.union hY.1, fun _ G s h ↦ h.elim (fun hG ↦ Or.inl (hX.2 G s hG))
    (fun hG ↦ Or.inr (hY.2 G s hG))⟩

/-- The intersection of two hereditary graph classes is hereditary. -/
lemma IsHereditaryGraphClass.inter {X Y : GraphClass} (hX : IsHereditaryGraphClass X)
    (hY : IsHereditaryGraphClass Y) : IsHereditaryGraphClass (X.inter Y) :=
  ⟨hX.1.inter hY.1, fun _ G s h ↦ ⟨hX.2 G s h.1, hY.2 G s h.2⟩⟩

/-- The class $\mathrm{Free}(\mathcal{F})$ of graphs that contain no graph from `F` as an induced
subgraph. -/
def FreeGraphClass (F : GraphClass) : GraphClass :=
  fun ⦃_⦄ G ↦ ∀ ⦃W : Type⦄ (H : SimpleGraph W), F H → G.IsInducedSubgraphFree H

lemma freeGraphClass_def (F : GraphClass) :
    FreeGraphClass F =
      fun ⦃_⦄ G ↦ ∀ ⦃W : Type⦄ (H : SimpleGraph W), F H → G.IsInducedSubgraphFree H := rfl

@[simp, grind =] lemma freeGraphClass_apply (F : GraphClass) {V : Type} (G : SimpleGraph V) :
    FreeGraphClass F G ↔ ∀ ⦃W : Type⦄ (H : SimpleGraph W), F H → G.IsInducedSubgraphFree H :=
  Iff.rfl

/-- Every forbidden-induced-subgraph class `FreeGraphClass F` is hereditary. -/
theorem isHereditaryGraphClass_freeGraphClass (F : GraphClass) :
    IsHereditaryGraphClass (FreeGraphClass F) :=
  ⟨fun _ _ _ _ e hG _ H hH ↦ (e.isInducedSubgraphFree_iff_left H).mp (hG H hH),
    fun _ _ s hG _ H hH ↦ (hG H hH).induce s⟩

/-- A graph class is hereditary if and only if it is the class of `F`-free graphs for some family
`F` of forbidden induced subgraphs. -/
theorem isHereditaryGraphClass_iff_exists_freeGraphClass (X : GraphClass) :
    IsHereditaryGraphClass X ↔ ∃ F : GraphClass, X = FreeGraphClass F := by
  refine ⟨fun hX ↦ ⟨X.compl, ?_⟩, fun ⟨F, hF⟩ ↦ hF ▸ isHereditaryGraphClass_freeGraphClass F⟩
  funext V G
  refine propext ⟨fun hG _ H hH hcont ↦ hH (hX.of_isIndContained hcont hG), fun hfree ↦ ?_⟩
  by_contra hnot; exact hfree G hnot ⟨Embedding.refl⟩

/-- The class of cliques and independent sets is hereditary. -/
theorem isHereditaryGraphClass_cliqueOrIndepClass :
    IsHereditaryGraphClass GraphClass.cliqueOrIndepClass := by
  refine ⟨fun _ _ G H e hG ↦ ?_, fun _ G s hG ↦ ?_⟩
  · rcases hG with rfl | rfl
    · refine Or.inl (by ext u v; simp only [top_adj, ne_eq]; exact ⟨H.ne_of_adj, fun huv ↦ by
        simpa [e.apply_symm_apply] using e.map_rel_iff.mpr (show (⊤ : SimpleGraph _).Adj
          (e.symm u) (e.symm v) from fun h ↦ huv (e.symm.injective h))⟩)
    · exact Or.inr (by
        ext u v; simp only [bot_adj, iff_false]
        exact fun hadj ↦ absurd (e.symm.map_rel_iff.mpr hadj) (by simp))
  · rcases hG with rfl | rfl
    · exact Or.inl (by ext ⟨u, _⟩ ⟨v, _⟩; simp [Subtype.ext_iff])
    · exact Or.inr (by ext ⟨u, _⟩ ⟨v, _⟩; simp)

private def singleEdgeFinThree (a b : Fin 3) (hab : a ≠ b) : SimpleGraph (Fin 3) where
  Adj u v := (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩; exacts [hab h, hab h.symm]⟩

/-- Not every graph predicate is closed under graph isomorphism (witnessed on `Fin 3`). -/
theorem exists_not_isGraphClass : ∃ X : GraphClass, ¬ IsGraphClass X := by
  let G₁ := singleEdgeFinThree 0 1 (by decide); let G₂ := singleEdgeFinThree 2 1 (by decide)
  refine ⟨fun ⦃V⦄ G ↦ (⟨V, G⟩ : Σ V : Type, SimpleGraph V) = ⟨Fin 3, G₁⟩, fun hX ↦ ?_⟩
  let e : G₁ ≃g G₂ :=
    { toEquiv := Equiv.swap (0 : Fin 3) 2
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [G₁, G₂, singleEdgeFinThree, Equiv.swap_apply_def] }
  have hadj : G₂.Adj 0 1 := (eq_of_heq (Sigma.mk.inj_iff.mp (hX e rfl)).2).symm ▸ Or.inl ⟨rfl, rfl⟩
  rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)

/-- There exists an isomorphism-closed graph class that is not hereditary (witnessed by graphs
containing at least one edge on `Fin 2`). -/
theorem exists_not_isHereditaryGraphClass :
    ∃ X : GraphClass, IsGraphClass X ∧ ¬ IsHereditaryGraphClass X := by
  refine ⟨fun ⦃V⦄ G ↦ ∃ u v : V, G.Adj u v,
    fun _ _ _ _ e ⟨u, v, huv⟩ ↦ ⟨e u, e v, e.map_rel_iff.mpr huv⟩, fun hher ↦ ?_⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj⟩ :=
    hher.2 (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) ⟨0, 1, by decide⟩
  rw [Set.mem_singleton_iff] at hu hv; subst hu hv
  exact (⊤ : SimpleGraph (Fin 2)).loopless.irrefl 0 hadj

end GraphClasses

/-! ### 2. Labeled Speed and Factorial Layer of Growth -/

section LabeledSpeed

private lemma finite_simpleGraph {V : Type*} [Finite V] : Finite (SimpleGraph V) :=
  Finite.of_injective (fun G : SimpleGraph V ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

/-- The set $\mathcal{X}_n$ of labeled simple graphs on `Fin n` belonging to a graph class `X`. -/
def labeledGraphsInClass (X : GraphClass) (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | X G}

lemma labeledGraphsInClass_def (X : GraphClass) (n : ℕ) :
    labeledGraphsInClass X n = {G | X G} := rfl

@[simp, grind =] lemma mem_labeledGraphsInClass {X : GraphClass} {n : ℕ}
    {G : SimpleGraph (Fin n)} : G ∈ labeledGraphsInClass X n ↔ X G := Iff.rfl

lemma finite_labeledGraphsInClass (X : GraphClass) (n : ℕ) :
    (labeledGraphsInClass X n).Finite :=
  have : Finite (SimpleGraph (Fin n)) := finite_simpleGraph; Set.toFinite _

lemma labeledGraphsInClass_mono {X Y : GraphClass} (hXY : X.Subset Y) (n : ℕ) :
    labeledGraphsInClass X n ⊆ labeledGraphsInClass Y n := fun G hG ↦ hXY G hG

lemma labeledGraphsInClass_union (X Y : GraphClass) (n : ℕ) :
    labeledGraphsInClass (X.union Y) n =
      labeledGraphsInClass X n ∪ labeledGraphsInClass Y n := rfl

/-- The **labeled speed** $|\mathcal{X}_n|$ of a graph class `X`: the number of labeled simple
graphs on `Fin n` belonging to `X`. -/
noncomputable def classSpeed (X : GraphClass) (n : ℕ) : ℕ := (labeledGraphsInClass X n).ncard

lemma classSpeed_def (X : GraphClass) (n : ℕ) :
    classSpeed X n = (labeledGraphsInClass X n).ncard := rfl

lemma classSpeed_eq_natCard (X : GraphClass) (n : ℕ) :
    classSpeed X n = Nat.card (labeledGraphsInClass X n) := by
  rw [classSpeed_def, Nat.card_coe_set_eq]

lemma classSpeed_mono {X Y : GraphClass} (hXY : X.Subset Y) (n : ℕ) :
    classSpeed X n ≤ classSpeed Y n :=
  Set.ncard_le_ncard (labeledGraphsInClass_mono hXY n) (finite_labeledGraphsInClass Y n)

lemma classSpeed_union_le (X Y : GraphClass) (n : ℕ) :
    classSpeed (X.union Y) n ≤ classSpeed X n + classSpeed Y n := by
  rw [classSpeed_def, labeledGraphsInClass_union]; exact Set.ncard_union_le _ _

lemma classSpeed_le_of_injective {X : GraphClass} {n : ℕ} {α : Type*} [Finite α]
    (f : labeledGraphsInClass X n → α) (hf : Function.Injective f) :
    classSpeed X n ≤ Nat.card α :=
  classSpeed_eq_natCard X n ▸ Nat.card_le_card_of_injective f hf

lemma classSpeed_one_le_one (X : GraphClass) : classSpeed X 1 ≤ 1 := by
  have : Subsingleton (SimpleGraph (Fin 1)) :=
    ⟨fun G H ↦ by ext u v; cases Subsingleton.elim u v; simp⟩
  exact (classSpeed_le_of_injective (fun _ : labeledGraphsInClass X 1 ↦ ())
    fun _ _ _ ↦ Subtype.ext (Subsingleton.elim _ _)).trans_eq Nat.card_unique

/-- On `Fin n`, there are at most two graphs in the class of cliques and independent sets. -/
theorem classSpeed_cliqueOrIndepClass_le_two (n : ℕ) :
    classSpeed GraphClass.cliqueOrIndepClass n ≤ 2 :=
  (Set.ncard_le_ncard (t := {(⊤ : SimpleGraph (Fin n)), ⊥}) (fun _ hG ↦ hG) (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans_eq (by simp))

/-- A graph class `X` has **at most factorial speed** ($\log |\mathcal{X}_n| = O(n \log n)$) if
there exists $C \ge 0$ such that for all $n \ge 1$,
$\log |\mathcal{X}_n| \le C \, n \log n + C$. -/
def HasAtMostFactorialSpeed (X : GraphClass) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    Real.log (classSpeed X n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) + C

lemma hasAtMostFactorialSpeed_def (X : GraphClass) :
    HasAtMostFactorialSpeed X ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        Real.log (classSpeed X n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) + C := Iff.rfl

/-- At-most-factorial speed is equivalent to a homogeneous $O(n \log n)$ logarithmic bound for
all $n \ge 2$ (where $\log n > 0$). -/
theorem hasAtMostFactorialSpeed_iff_exists_real_log_bound_of_two_le (X : GraphClass) :
    HasAtMostFactorialSpeed X ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
        Real.log (classSpeed X n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
  rw [hasAtMostFactorialSpeed_def]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ?_, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n hn ↦ ?_⟩⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨C + C / Real.log 2, by positivity, fun n hn ↦ ?_⟩
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hC_le : C ≤ (C / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) :=
      (show C = (C / Real.log 2) * 1 * Real.log 2 by field_simp).trans_le <|
        mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 1 ≤ n))
          (by positivity)) hlogn hlog2.le (by positivity)
    linarith [h n (by omega)]
  · by_cases hn1 : n = 1
    · subst hn1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (classSpeed_one_le_one X) with h | h <;>
        simp [h, hC]
    · linarith [h n (by omega)]

/-- At-most-factorial speed is equivalent to an integer power bound
$|\mathcal{X}_n| \le (C n)^{C n}$ for all $n \ge 1$ with a single constant $C \ge 1$. -/
theorem hasAtMostFactorialSpeed_iff_exists_nat_pow_bound (X : GraphClass) :
    HasAtMostFactorialSpeed X ↔
      ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → classSpeed X n ≤ (C * n) ^ (C * n) := by
  refine ⟨fun ⟨C₀, hC₀, h⟩ ↦ ?_, fun ⟨C, hC, h⟩ ↦ ?_⟩
  · obtain ⟨C, hC_ge⟩ := exists_nat_ge (max 1 (max C₀ (Real.exp C₀)))
    have hC1 : 1 ≤ C := by exact_mod_cast (le_max_left _ _).trans hC_ge
    have hC₀_le : C₀ ≤ (C : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hC_ge
    have hC₀_log : C₀ ≤ Real.log (C : ℝ) := Real.log_exp C₀ ▸
      Real.log_le_log (Real.exp_pos C₀) (((le_max_right _ _).trans (le_max_right _ _)).trans hC_ge)
    refine ⟨C, hC1, fun n hn ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (classSpeed X n) with hzero | hpos
    · rw [hzero]; exact Nat.zero_le _
    · have h1_Cn : (1 : ℝ) ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast Nat.mul_pos hC1 hn
      have hlog_le : Real.log (classSpeed X n : ℝ) ≤ Real.log (((C * n) ^ (C * n) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_mul, Real.log_pow, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity)]
        have h1 : C₀ * (n : ℝ) * Real.log (n : ℝ) ≤ (C : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀_le (by positivity))
            (Real.log_nonneg (by exact_mod_cast hn))
        have h2 : C₀ ≤ (C : ℝ) * (n : ℝ) * Real.log (C : ℝ) :=
          hC₀_log.trans (le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hC1)) h1_Cn)
        linarith [h n hn]
      exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  · rw [hasAtMostFactorialSpeed_iff_exists_real_log_bound_of_two_le]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogC_nn : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC)
    refine ⟨(C : ℝ) * (1 + Real.log (C : ℝ) / Real.log 2), by positivity, fun n hn ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (classSpeed X n) with hzero | hpos
    · rw [hzero, Nat.cast_zero, Real.log_zero]
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    · have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hlog_le : Real.log (classSpeed X n : ℝ) ≤
          (C : ℝ) * (n : ℝ) * (Real.log (C : ℝ) + Real.log (n : ℝ)) := by
        have h' := Real.log_le_log (by positivity)
          (show (classSpeed X n : ℝ) ≤ (((C * n) ^ (C * n) : ℕ) : ℝ) by
            exact_mod_cast h n (by omega))
        rwa [Nat.cast_pow, Nat.cast_mul, Real.log_pow, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity)] at h'
      have hlogC_le : Real.log (C : ℝ) ≤ (Real.log (C : ℝ) / Real.log 2) * Real.log (n : ℝ) :=
        (show Real.log (C : ℝ) = (Real.log (C : ℝ) / Real.log 2) * Real.log 2 by
          field_simp).trans_le (mul_le_mul_of_nonneg_left hlogn (by positivity))
      calc Real.log (classSpeed X n : ℝ)
          ≤ (C : ℝ) * (n : ℝ) * (Real.log (C : ℝ) + Real.log (n : ℝ)) := hlog_le
        _ ≤ (C : ℝ) * (n : ℝ) *
              ((Real.log (C : ℝ) / Real.log 2) * Real.log (n : ℝ) + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (C : ℝ) * (1 + Real.log (C : ℝ) / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- At-most-factorial speed is equivalent to a two-constant integer power bound
$|\mathcal{X}_n| \le (A n)^{B n}$ for all $n \ge 1$ with $A \ge 1$. -/
theorem hasAtMostFactorialSpeed_iff_exists_two_nat_pow_bound (X : GraphClass) :
    HasAtMostFactorialSpeed X ↔
      ∃ A B : ℕ, 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → classSpeed X n ≤ (A * n) ^ (B * n) := by
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, C, hC, h⟩, fun ⟨A, B, hA, h⟩ ↦ ?_⟩
  refine ⟨max A B, hA.trans (le_max_left A B), fun n hn ↦ (h n hn).trans <|
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right n (le_max_left A B)) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (hA.trans (le_max_left A B)) hn)
        (Nat.mul_le_mul_right n (le_max_right A B)))⟩

/-- **Injective-encoding criterion for at-most-factorial speed.** If for every $n \ge 1$ the
labeled graphs in `X` on `Fin n` inject into a finite code space of cardinality at most
$(A n)^{B n}$, then `X` has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_of_injective_encoding.{u} {X : GraphClass} (A B : ℕ)
    (henc : ∀ n : ℕ, 1 ≤ n →
      ∃ (α : Type u) (_ : Finite α) (f : labeledGraphsInClass X n → α),
        Function.Injective f ∧ Nat.card α ≤ (A * n) ^ (B * n)) :
    HasAtMostFactorialSpeed X := by
  rw [hasAtMostFactorialSpeed_iff_exists_two_nat_pow_bound]
  refine ⟨max A 1, B, le_max_right A 1, fun n hn ↦ ?_⟩
  obtain ⟨α, _, f, hf, hcard⟩ := henc n hn
  exact (classSpeed_le_of_injective f hf).trans
    (hcard.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right n (le_max_left A 1)) _))

/-- At-most-factorial speed is downward closed under inclusion of graph classes. -/
theorem HasAtMostFactorialSpeed.mono {X Y : GraphClass} (hY : HasAtMostFactorialSpeed Y)
    (hXY : X.Subset Y) : HasAtMostFactorialSpeed X := by
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound] at hY ⊢
  obtain ⟨C, hC, h⟩ := hY; exact ⟨C, hC, fun n hn ↦ (classSpeed_mono hXY n).trans (h n hn)⟩

/-- The union of two graph classes of at most factorial speed has at most factorial speed. -/
theorem HasAtMostFactorialSpeed.union {X Y : GraphClass} (hX : HasAtMostFactorialSpeed X)
    (hY : HasAtMostFactorialSpeed Y) : HasAtMostFactorialSpeed (X.union Y) := by
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound] at hX hY
  rw [hasAtMostFactorialSpeed_iff_exists_two_nat_pow_bound]
  obtain ⟨C₁, hC₁, h₁⟩ := hX; obtain ⟨C₂, hC₂, h₂⟩ := hY
  let C : ℕ := max C₁ C₂; have hC : 1 ≤ C := hC₁.trans (le_max_left C₁ C₂)
  refine ⟨2 * C, C, by omega, fun n hn ↦ ?_⟩
  have hCn1 : 1 ≤ C * n := Nat.mul_pos hC hn
  have hmono : ∀ a b : ℕ, a ≤ b → 1 ≤ b * n → (a * n) ^ (a * n) ≤ (b * n) ^ (b * n) :=
    fun a b hab hb ↦ (Nat.pow_le_pow_left (Nat.mul_le_mul_right n hab) _).trans
      (Nat.pow_le_pow_right hb (Nat.mul_le_mul_right n hab))
  calc classSpeed (X.union Y) n ≤ classSpeed X n + classSpeed Y n := classSpeed_union_le X Y n
    _ ≤ (C * n) ^ (C * n) + (C * n) ^ (C * n) :=
        Nat.add_le_add ((h₁ n hn).trans (hmono _ _ (le_max_left _ _) hCn1))
          ((h₂ n hn).trans (hmono _ _ (le_max_right _ _) hCn1))
    _ = 2 * (C * n) ^ (C * n) := (two_mul _).symm
    _ ≤ 2 ^ (C * n) * (C * n) ^ (C * n) := Nat.mul_le_mul_right _
        ((Nat.pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hCn1))
    _ = (2 * C * n) ^ (C * n) := by rw [← Nat.mul_pow, Nat.mul_assoc]

/-- The class of cliques and independent sets has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_cliqueOrIndepClass :
    HasAtMostFactorialSpeed GraphClass.cliqueOrIndepClass := by
  rw [hasAtMostFactorialSpeed_iff_exists_two_nat_pow_bound]
  refine ⟨2, 1, by omega, fun n hn ↦ (classSpeed_cliqueOrIndepClass_le_two n).trans <|
    (Nat.le_mul_of_pos_right 2 hn).trans <|
      (Nat.pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩

private lemma sq_lt_two_pow_of_five_le : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := fun t ht ↦ by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc (k + 1) * (k + 1) < 2 * (k * k) := by nlinarith
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private def bipMatrixGraph {k : ℕ} (M : Fin k → Fin k → Bool) : SimpleGraph (Fin (2 * k)) where
  Adj u v :=
    (∃ (hu : u.val < k) (hv : k ≤ v.val), M ⟨u.val, hu⟩ ⟨v.val - k, by omega⟩ = true) ∨
    (∃ (hv : v.val < k) (hu : k ≤ u.val), M ⟨v.val, hv⟩ ⟨u.val - k, by omega⟩ = true)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

private lemma bipMatrixGraph_adj_iff {k : ℕ} (M : Fin k → Fin k → Bool) (i j : Fin k) :
    (bipMatrixGraph M).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ↔ M i j = true := by
  simp only [bipMatrixGraph]
  refine ⟨?_, fun h ↦
    Or.inl ⟨i.isLt, Nat.le_add_right k j.val, by simpa [Nat.add_sub_cancel_left] using h⟩⟩
  rintro (⟨_, _, h⟩ | ⟨hlt, _, _⟩)
  · simpa [Nat.add_sub_cancel_left] using h
  · omega

/-- The class of all simple graphs does not have at most factorial speed. -/
theorem not_hasAtMostFactorialSpeed_univ : ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ _ ↦ True) := by
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]
  rintro ⟨C, hC, hbound⟩
  let m : ℕ := 4 * C + 5; let k : ℕ := 2 ^ m
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by positivity)
  let f : (Fin k → Fin k → Bool) → labeledGraphsInClass (fun ⦃_⦄ _ ↦ True) (2 * k) :=
    fun M ↦ ⟨bipMatrixGraph M, trivial⟩
  have hf : Function.Injective f := fun M₁ M₂ hM ↦ funext fun i ↦ funext fun j ↦ by
    have hg : bipMatrixGraph M₁ = bipMatrixGraph M₂ := congrArg Subtype.val hM
    have hadj : (bipMatrixGraph M₁).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ↔
        (bipMatrixGraph M₂).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ := by rw [hg]
    exact Bool.eq_iff_iff.mpr
      ((bipMatrixGraph_adj_iff M₁ i j).symm.trans (hadj.trans (bipMatrixGraph_adj_iff M₂ i j)))
  have hlow : 2 ^ (k * k) ≤ classSpeed (fun ⦃_⦄ _ ↦ True) (2 * k) := by
    rw [classSpeed_eq_natCard]
    have : Finite (labeledGraphsInClass (fun ⦃_⦄ _ ↦ True) (2 * k)) :=
      (finite_labeledGraphsInClass _ _).to_subtype
    simpa [Nat.card_fun, Nat.card_fin, Nat.pow_mul, Nat.mul_comm] using
      Nat.card_le_card_of_injective f hf
  have hbase : C * (2 * k) ≤ 2 ^ (2 * C + m) :=
    (show C * (2 * k) = (2 * C) * 2 ^ m by ring).trans_le <|
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2 * C)).le).trans_eq
        (Nat.pow_add 2 (2 * C) m).symm
  have hexp_lt : (2 * C + m) * (C * (2 * k)) < k * k :=
    (show (2 * C + m) * (C * (2 * k)) = (2 * C + m) * (2 * C) * k by ring).trans_lt <|
      Nat.mul_lt_mul_of_pos_right
        (lt_trans (by dsimp [m]; nlinarith) (sq_lt_two_pow_of_five_le m (by omega))) hk_pos
  have hstrict : (C * (2 * k)) ^ (C * (2 * k)) < 2 ^ (k * k) :=
    (Nat.pow_le_pow_left hbase _).trans_lt <|
      (Nat.pow_mul 2 _ _).symm.trans_lt (Nat.pow_lt_pow_right (by omega) hexp_lt)
  exact not_lt_of_ge (hlow.trans (hbound (2 * k) (by omega))) hstrict

end LabeledSpeed

/-! ### 3. Locally Bounded Graph Coverings and Induced Bipartite Subgraphs -/

section LocallyBoundedCoverings

variable {V ι : Type*}

/-- A family of vertex subsets `V_i : ι → Set V` and graphs `H_i : ∀ i, SimpleGraph (V_i i)` is a
**graph covering** of `G` if the vertex sets cover `Set.univ` and the edges of `G` are precisely
the union of the edges of the `H_i`. -/
def IsGraphCovering (G : SimpleGraph V) (V_i : ι → Set V)
    (H_i : ∀ i, SimpleGraph (V_i i)) : Prop :=
  (⋃ i, V_i i) = Set.univ ∧
    ∀ u v : V, G.Adj u v ↔
      ∃ (i : ι) (hu : u ∈ V_i i) (hv : v ∈ V_i i), (H_i i).Adj ⟨u, hu⟩ ⟨v, hv⟩

lemma isGraphCovering_def (G : SimpleGraph V) (V_i : ι → Set V) (H_i : ∀ i, SimpleGraph (V_i i)) :
    IsGraphCovering G V_i H_i ↔
      (⋃ i, V_i i) = Set.univ ∧
        ∀ u v : V, G.Adj u v ↔
          ∃ (i : ι) (hu : u ∈ V_i i) (hv : v ∈ V_i i), (H_i i).Adj ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl

lemma IsGraphCovering.iUnion_eq_univ {G : SimpleGraph V} {V_i : ι → Set V}
    {H_i : ∀ i, SimpleGraph (V_i i)} (h : IsGraphCovering G V_i H_i) :
    (⋃ i, V_i i) = Set.univ := h.1

lemma IsGraphCovering.adj_iff {G : SimpleGraph V} {V_i : ι → Set V}
    {H_i : ∀ i, SimpleGraph (V_i i)} (h : IsGraphCovering G V_i H_i) (u v : V) :
    G.Adj u v ↔ ∃ (i : ι) (hu : u ∈ V_i i) (hv : v ∈ V_i i), (H_i i).Adj ⟨u, hu⟩ ⟨v, hv⟩ := h.2 u v

lemma IsGraphCovering.exists_mem {G : SimpleGraph V} {V_i : ι → Set V}
    {H_i : ∀ i, SimpleGraph (V_i i)} (h : IsGraphCovering G V_i H_i) (v : V) :
    ∃ i : ι, v ∈ V_i i := Set.mem_iUnion.mp (h.1.symm ▸ Set.mem_univ v)

/-- A set family `V_i : ι → Set V` is **`c`-vertex-bounded** if every vertex `v : V` belongs to
finitely many members of the family and to at most `c` members in total. -/
def IsVertexBoundedFamily (V_i : ι → Set V) (c : ℕ) : Prop :=
  ∀ v : V, {i : ι | v ∈ V_i i}.Finite ∧ {i : ι | v ∈ V_i i}.ncard ≤ c

lemma isVertexBoundedFamily_def (V_i : ι → Set V) (c : ℕ) :
    IsVertexBoundedFamily V_i c ↔
      ∀ v : V, {i : ι | v ∈ V_i i}.Finite ∧ {i : ι | v ∈ V_i i}.ncard ≤ c := Iff.rfl

/-- Over a finite index type `ι`, `IsVertexBoundedFamily V_i c` simplifies to the `ncard` bound
alone. -/
lemma isVertexBoundedFamily_iff_of_finite [Finite ι] (V_i : ι → Set V) (c : ℕ) :
    IsVertexBoundedFamily V_i c ↔ ∀ v : V, {i : ι | v ∈ V_i i}.ncard ≤ c :=
  ⟨fun h v ↦ (h v).2, fun h v ↦ ⟨Set.toFinite _, h v⟩⟩

lemma IsVertexBoundedFamily.mono {V_i : ι → Set V} {c₁ c₂ : ℕ}
    (h : IsVertexBoundedFamily V_i c₁) (hle : c₁ ≤ c₂) : IsVertexBoundedFamily V_i c₂ :=
  fun v ↦ ⟨(h v).1, (h v).2.trans hle⟩

/-- A covering `(V_i, H_i)` of `G` is **locally `c`-bounded** if it is a graph covering and every
vertex belongs to at most `c` pieces. -/
def IsLocallyBoundedCovering (G : SimpleGraph V) (V_i : ι → Set V)
    (H_i : ∀ i, SimpleGraph (V_i i)) (c : ℕ) : Prop :=
  IsGraphCovering G V_i H_i ∧ IsVertexBoundedFamily V_i c

lemma isLocallyBoundedCovering_def (G : SimpleGraph V) (V_i : ι → Set V)
    (H_i : ∀ i, SimpleGraph (V_i i)) (c : ℕ) :
    IsLocallyBoundedCovering G V_i H_i c ↔
      IsGraphCovering G V_i H_i ∧ IsVertexBoundedFamily V_i c := Iff.rfl

lemma IsLocallyBoundedCovering.mono {G : SimpleGraph V} {V_i : ι → Set V}
    {H_i : ∀ i, SimpleGraph (V_i i)} {c₁ c₂ : ℕ}
    (h : IsLocallyBoundedCovering G V_i H_i c₁) (hle : c₁ ≤ c₂) :
    IsLocallyBoundedCovering G V_i H_i c₂ := ⟨h.1, h.2.mono hle⟩

/-- The **induced bipartite subgraph** $G[A, B]$ on vertex set $A \cup B$, keeping precisely the
edges of `G` with one endpoint in `A` and the other in `B`. -/
def inducedBipartite (G : SimpleGraph V) (A B : Set V) : SimpleGraph (A ∪ B : Set V) where
  Adj x y := G.Adj x.val y.val ∧ ((x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩) (fun ⟨hb, ha⟩ ↦ Or.inl ⟨ha, hb⟩)⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp, grind =] lemma inducedBipartite_adj (G : SimpleGraph V) (A B : Set V)
    (x y : (A ∪ B : Set V)) :
    (G.inducedBipartite A B).Adj x y ↔
      G.Adj x.val y.val ∧ ((x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)) := Iff.rfl

/-- Symmetry isomorphism $G[A, B] \cong G[B, A]$ for induced bipartite subgraphs. -/
def inducedBipartiteCommIso (G : SimpleGraph V) (A B : Set V) :
    G.inducedBipartite A B ≃g G.inducedBipartite B A where
  toFun x := ⟨x.val, Set.union_comm A B ▸ x.property⟩
  invFun x := ⟨x.val, Set.union_comm B A ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {x y} ↦ by simp only [Equiv.coe_fn_mk, inducedBipartite_adj, or_comm]

@[simp] lemma inducedBipartiteCommIso_apply (G : SimpleGraph V) (A B : Set V)
    (x : (A ∪ B : Set V)) : (G.inducedBipartiteCommIso A B x).val = x.val := rfl

@[simp] lemma inducedBipartiteCommIso_symm_apply (G : SimpleGraph V) (A B : Set V)
    (x : (B ∪ A : Set V)) : ((G.inducedBipartiteCommIso A B).symm x).val = x.val := rfl

/-- The index type for the canonical covering associated with a `T`-part vertex partition: the
`T` diagonal parts `Sum.inl i` and the $\binom{T}{2}$ ordered pairs `Sum.inr ⟨(i, j), hij⟩`. -/
abbrev PartitionCoverIdx (T : ℕ) : Type := Fin T ⊕ {p : Fin T × Fin T // p.1 < p.2}

/-- The vertex-set family associated with a `T`-part vertex partition `P`. -/
def partitionCoverSets {T : ℕ} (P : Fin T → Set V) : PartitionCoverIdx T → Set V
  | Sum.inl i => P i
  | Sum.inr p => P p.val.1 ∪ P p.val.2

@[simp, grind =] lemma partitionCoverSets_inl {T : ℕ} (P : Fin T → Set V) (i : Fin T) :
    partitionCoverSets P (Sum.inl i) = P i := rfl

@[simp, grind =] lemma partitionCoverSets_inr {T : ℕ} (P : Fin T → Set V)
    (p : {p : Fin T × Fin T // p.1 < p.2}) :
    partitionCoverSets P (Sum.inr p) = P p.val.1 ∪ P p.val.2 := rfl

/-- The covering graphs associated with a `T`-part vertex partition `P`: `G.induce (P i)` on
each part and `G.inducedBipartite (P i) (P j)` between each pair `i < j`. -/
def partitionCoverGraphs {T : ℕ} (G : SimpleGraph V) (P : Fin T → Set V) :
    ∀ idx : PartitionCoverIdx T, SimpleGraph (partitionCoverSets P idx)
  | Sum.inl i => G.induce (P i)
  | Sum.inr p => G.inducedBipartite (P p.val.1) (P p.val.2)

@[simp] lemma partitionCoverGraphs_inl {T : ℕ} (G : SimpleGraph V) (P : Fin T → Set V) (i : Fin T) :
    partitionCoverGraphs G P (Sum.inl i) = G.induce (P i) := rfl

@[simp] lemma partitionCoverGraphs_inr {T : ℕ} (G : SimpleGraph V) (P : Fin T → Set V)
    (p : {p : Fin T × Fin T // p.1 < p.2}) :
    partitionCoverGraphs G P (Sum.inr p) = G.inducedBipartite (P p.val.1) (P p.val.2) := rfl

/-- Every `T`-part vertex partition `P` induces a locally `T`-bounded covering of `G` by the
induced subgraphs `G.induce (P i)` and the induced bipartite subgraphs
`G.inducedBipartite (P i) (P j)` (`i < j`). -/
theorem isLocallyBoundedCovering_partitionCovering {T : ℕ} (G : SimpleGraph V) (P : Fin T → Set V)
    (hdisj : Pairwise (Function.onFun Disjoint P)) (hcov : (⋃ i, P i) = Set.univ) :
    IsLocallyBoundedCovering G (partitionCoverSets P) (partitionCoverGraphs G P) T := by
  have hpart : ∀ v : V, ∃ i : Fin T, v ∈ P i := fun v ↦
    Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
  have huniq : ∀ {v : V} {i j : Fin T}, v ∈ P i → v ∈ P j → i = j := fun hi hj ↦
    by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hi hj
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hpart v; exact ⟨Sum.inl i, hi⟩
  · intro u v
    refine ⟨fun huv ↦ ?_, fun ⟨idx, _, _, hadj⟩ ↦ by rcases idx with i | p; exacts [hadj, hadj.1]⟩
    obtain ⟨i, hi⟩ := hpart u; obtain ⟨j, hj⟩ := hpart v
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨Sum.inr ⟨(i, j), hij⟩, Or.inl hi, Or.inr hj, huv, Or.inl ⟨hi, hj⟩⟩
    · exact ⟨Sum.inl i, hi, hj, huv⟩
    · exact ⟨Sum.inr ⟨(j, i), hji⟩, Or.inr hi, Or.inl hj, huv, Or.inr ⟨hi, hj⟩⟩
  · rw [isVertexBoundedFamily_iff_of_finite]
    intro v; obtain ⟨i₀, hi₀⟩ := hpart v; classical
    let φ : PartitionCoverIdx T → Fin T
      | Sum.inl _ => i₀
      | Sum.inr p => if p.val.1 = i₀ then p.val.2 else p.val.1
    have hpair : ∀ p : {p : Fin T × Fin T // p.1 < p.2}, v ∈ P p.val.1 ∪ P p.val.2 →
        (p.val.1 = i₀ ∧ i₀ < p.val.2) ∨ (p.val.2 = i₀ ∧ p.val.1 < i₀) := by
      rintro ⟨⟨a, b⟩, hab⟩ (ha | hb)
      · have h : a = i₀ := huniq ha hi₀; exact Or.inl ⟨h, h ▸ hab⟩
      · have h : b = i₀ := huniq hb hi₀; exact Or.inr ⟨h, h ▸ hab⟩
    have hφ_inj : Function.Injective
        (fun x : {idx : PartitionCoverIdx T | v ∈ partitionCoverSets P idx} ↦ φ x.val) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy; apply Subtype.ext
      rcases x with ix | px <;> rcases y with iy | py
      · exact congrArg Sum.inl ((huniq hx hi₀).trans (huniq hy hi₀).symm)
      · rcases hpair py hy with ⟨h1, hlt⟩ | ⟨_, hlt⟩
        · simp only [φ, h1, ↓reduceIte] at hxy; exact absurd hxy (ne_of_lt hlt)
        · simp only [φ, ne_of_lt hlt, ↓reduceIte] at hxy; exact absurd hxy.symm (ne_of_lt hlt)
      · rcases hpair px hx with ⟨h1, hlt⟩ | ⟨_, hlt⟩
        · simp only [φ, h1, ↓reduceIte] at hxy; exact absurd hxy.symm (ne_of_lt hlt)
        · simp only [φ, ne_of_lt hlt, ↓reduceIte] at hxy
      · apply congrArg Sum.inr; apply Subtype.ext
        rcases hpair px hx with ⟨hx1, hxlt⟩ | ⟨hx2, hxlt⟩ <;>
          rcases hpair py hy with ⟨hy1, hylt⟩ | ⟨hy2, hylt⟩
        · simp only [φ, hx1, hy1, ↓reduceIte] at hxy; exact Prod.ext (hx1.trans hy1.symm) hxy
        · simp only [φ, hx1, ne_of_lt hylt, ↓reduceIte] at hxy
          exact absurd hxy.symm (ne_of_lt (lt_trans hylt hxlt))
        · simp only [φ, ne_of_lt hxlt, hy1, ↓reduceIte] at hxy
          exact absurd hxy (ne_of_lt (lt_trans hxlt hylt))
        · simp only [φ, ne_of_lt hxlt, ne_of_lt hylt, ↓reduceIte] at hxy
          exact Prod.ext hxy (hx2.trans hy2.symm)
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective _ hφ_inj).trans_eq (Nat.card_fin T)

end LocallyBoundedCoverings

/-! ### 4. Lozin–Mayhill–Zamaraev Covering Theorem -/

section LocallyBoundedCoveringTheorem

private def decodeCoverSet {n c : ℕ} (assign : Fin n × Fin c → Option (Fin (c * n)))
    (k : Fin (c * n)) : Set (Fin n) := {v : Fin n | ∃ j : Fin c, assign (v, j) = some k}

private lemma sum_ncard_decodeCoverSet_le {n c : ℕ}
    (assign : Fin n × Fin c → Option (Fin (c * n))) :
    ∑ k : Fin (c * n), (decodeCoverSet assign k).ncard ≤ c * n := by
  classical
  have hnc : ∀ k : Fin (c * n), (decodeCoverSet assign k).ncard =
      (Finset.univ.filter (fun v : Fin n ↦ v ∈ decodeCoverSet assign k)).card := fun k ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp
  simp_rw [hnc, Finset.card_filter]; rw [Finset.sum_comm]; simp_rw [← Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun _ ↦ c) fun v _ ↦ ?_).trans_eq (by simp [Nat.mul_comm])
  let S := Finset.univ.filter (fun k : Fin (c * n) ↦ v ∈ decodeCoverSet assign k)
  have himg : S.image some ⊆ Finset.univ.image (fun j : Fin c ↦ assign (v, j)) := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rcases (Finset.mem_filter.mp hk).2 with ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  exact (Finset.card_image_of_injective S (Option.some_injective _)).symm.trans_le <|
    (Finset.card_le_card himg).trans (Finset.card_image_le.trans_eq (Finset.card_fin c))

private noncomputable def canonSetEquivFin {n : ℕ} (s : Set (Fin n)) : s ≃ Fin s.ncard := by
  classical
  exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])

private noncomputable def transportCoverGraph {Y : GraphClass} (hY : IsGraphClass Y) {n : ℕ}
    {s t : Set (Fin n)} (hst : s = t) (H : SimpleGraph t) (hH : Y H) :
    labeledGraphsInClass Y s.ncard :=
  let eSet : t ≃ Fin s.ncard :=
    (⟨fun x ↦ ⟨x.val, hst.symm ▸ x.property⟩, fun x ↦ ⟨x.val, hst ▸ x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : t ≃ s).trans (canonSetEquivFin s)
  ⟨H.comap eSet.symm, hY (Iso.comap eSet.symm H).symm hH⟩

private lemma transportCoverGraph_adj {Y : GraphClass} (hY : IsGraphClass Y) {n : ℕ}
    {s t : Set (Fin n)} (hst : s = t) (H : SimpleGraph t) (hH : Y H) {u v : Fin n}
    (hu : u ∈ s) (hv : v ∈ s) :
    (transportCoverGraph hY hst H hH).val.Adj (canonSetEquivFin s ⟨u, hu⟩)
        (canonSetEquivFin s ⟨v, hv⟩) ↔ H.Adj ⟨u, hst ▸ hu⟩ ⟨v, hst ▸ hv⟩ := by
  simp only [transportCoverGraph, comap_adj, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.coe_fn_symm_mk]

private abbrev CoverPieceCode (Y : GraphClass) (m : ℕ) : Type :=
  {g : Option (labeledGraphsInClass Y m) // m = 0 ↔ g = none}

private abbrev CoverCode (Y : GraphClass) (n c : ℕ) : Type :=
  Σ assign : (Fin n × Fin c → Option (Fin (c * n))),
    ∀ k : Fin (c * n), CoverPieceCode Y (decodeCoverSet assign k).ncard

private lemma finite_coverPieceCode (Y : GraphClass) (m : ℕ) : Finite (CoverPieceCode Y m) :=
  have : Finite (labeledGraphsInClass Y m) := (finite_labeledGraphsInClass Y m).to_subtype
  inferInstance

private lemma finite_coverCode (Y : GraphClass) (n c : ℕ) : Finite (CoverCode Y n c) := by
  have : ∀ assign : Fin n × Fin c → Option (Fin (c * n)),
      Finite (∀ k : Fin (c * n), CoverPieceCode Y (decodeCoverSet assign k).ncard) := fun _ ↦ by
    have : ∀ m, Finite (CoverPieceCode Y m) := finite_coverPieceCode Y; infer_instance
  infer_instance

private lemma natCard_coverPieceCode_zero (Y : GraphClass) : Nat.card (CoverPieceCode Y 0) = 1 :=
  have : Unique (CoverPieceCode Y 0) :=
    { default := ⟨none, by simp⟩, uniq := fun ⟨_, hg⟩ ↦ Subtype.ext (hg.mp rfl) }
  Nat.card_unique

private lemma natCard_coverPieceCode_le_of_ne_zero (Y : GraphClass) {m : ℕ} (hm : m ≠ 0) :
    Nat.card (CoverPieceCode Y m) ≤ classSpeed Y m := by
  have : Finite (labeledGraphsInClass Y m) := (finite_labeledGraphsInClass Y m).to_subtype
  let f : CoverPieceCode Y m → labeledGraphsInClass Y m := fun x ↦
    match hx : x.val with | some H => H | none => False.elim (hm (x.property.mpr hx))
  have hf : Function.Injective f := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq ↦ by
    cases g₁ with
    | none => exact False.elim (hm (hg₁.mpr rfl))
    | some _ => cases g₂ with
      | none => exact False.elim (hm (hg₂.mpr rfl))
      | some _ => exact Subtype.ext (congrArg some heq)
  exact classSpeed_eq_natCard Y m ▸ Nat.card_le_card_of_injective f hf

private noncomputable def decodeCoverAdj {Y : GraphClass} {n c : ℕ}
    (code : CoverCode Y n c) (u v : Fin n) : Prop :=
  ∃ (k : Fin (c * n)) (hu : u ∈ decodeCoverSet code.1 k) (hv : v ∈ decodeCoverSet code.1 k)
    (H : labeledGraphsInClass Y (decodeCoverSet code.1 k).ncard),
      (code.2 k).val = some H ∧
        H.val.Adj (canonSetEquivFin (decodeCoverSet code.1 k) ⟨u, hu⟩)
          (canonSetEquivFin (decodeCoverSet code.1 k) ⟨v, hv⟩)

private lemma natCard_coverCode_le {Y : GraphClass} {C c n : ℕ} (hC : 1 ≤ C) (hc : 1 ≤ c)
    (hn : 1 ≤ n) (hY_bound : ∀ m : ℕ, 1 ≤ m → classSpeed Y m ≤ (C * m) ^ (C * m)) :
    Nat.card (CoverCode Y n c) ≤ (((c + 1) * C) * n) ^ ((c + C * c) * n) := by
  classical
  have : ∀ m, Finite (CoverPieceCode Y m) := finite_coverPieceCode Y
  have hfiber : ∀ assign : Fin n × Fin c → Option (Fin (c * n)),
      Nat.card (∀ k : Fin (c * n), CoverPieceCode Y (decodeCoverSet assign k).ncard) ≤
        (C * n) ^ (C * (c * n)) := fun assign ↦ by
    have : ∀ k, Fintype (CoverPieceCode Y (decodeCoverSet assign k).ncard) := fun _ ↦
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    have hterm : ∀ k : Fin (c * n),
        Fintype.card (CoverPieceCode Y (decodeCoverSet assign k).ncard) ≤
          (C * n) ^ (C * (decodeCoverSet assign k).ncard) := fun k ↦ by
      rw [← Nat.card_eq_fintype_card]
      by_cases hm : (decodeCoverSet assign k).ncard = 0
      · rw [hm, Nat.mul_zero, Nat.pow_zero, natCard_coverPieceCode_zero]
      · have hm_le_n : (decodeCoverSet assign k).ncard ≤ n :=
          (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
            (by rw [Set.ncard_univ, Nat.card_fin])
        exact (natCard_coverPieceCode_le_of_ne_zero Y hm).trans <|
          (hY_bound _ (Nat.pos_of_ne_zero hm)).trans
            (Nat.pow_le_pow_left (Nat.mul_le_mul_left C hm_le_n) _)
    exact (Finset.prod_le_prod fun k _ ↦ hterm k).trans <|
      (by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum] :
        ∏ k : Fin (c * n), (C * n) ^ (C * (decodeCoverSet assign k).ncard) =
          (C * n) ^ (C * ∑ k : Fin (c * n), (decodeCoverSet assign k).ncard)).trans_le <|
      Nat.pow_le_pow_right (Nat.mul_pos hC hn)
        (Nat.mul_le_mul_left C (sum_ncard_decodeCoverSet_le assign))
  have : ∀ assign, Fintype (∀ k : Fin (c * n),
      CoverPieceCode Y (decodeCoverSet assign k).ncard) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h1 : c * n + 1 ≤ (c + 1) * C * n :=
    (Nat.add_le_add_left hn _).trans <| (show c * n + n = (c + 1) * 1 * n by ring).trans_le
      (Nat.mul_le_mul_right n (Nat.mul_le_mul_left (c + 1) hC))
  have h2 : C * n ≤ (c + 1) * C * n :=
    (show C * n = 1 * C * n by ring).trans_le
      (Nat.mul_le_mul_right n (Nat.mul_le_mul_right C (by omega)))
  calc ∑ assign : Fin n × Fin c → Option (Fin (c * n)),
          Fintype.card (∀ k : Fin (c * n), CoverPieceCode Y (decodeCoverSet assign k).ncard)
      ≤ ∑ _assign : Fin n × Fin c → Option (Fin (c * n)), (C * n) ^ (C * (c * n)) :=
        Finset.sum_le_sum fun assign _ ↦ (Nat.card_eq_fintype_card).symm.trans_le (hfiber assign)
    _ = (c * n + 1) ^ (c * n) * (C * n) ^ (C * (c * n)) := by
        simp [Fintype.card_option, Fintype.card_prod, Nat.mul_comm]
    _ ≤ ((c + 1) * C * n) ^ (c * n) * ((c + 1) * C * n) ^ (C * (c * n)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
    _ = ((c + 1) * C * n) ^ ((c + C * c) * n) := by rw [← Nat.pow_add]; congr 1; ring

private lemma exists_fin_covering {Y : GraphClass} (hY : IsGraphClass Y) {n c : ℕ}
    {G : SimpleGraph (Fin n)} {ι : Type} [Finite ι]
    (V_i : ι → Set (Fin n)) (H_i : ∀ i, SimpleGraph (V_i i))
    (hloc : IsLocallyBoundedCovering G V_i H_i c) (hY_mem : ∀ i, Y (H_i i)) :
    ∃ (W : Fin (c * n) → Set (Fin n)) (K : ∀ k, SimpleGraph (W k)),
      (∀ v : Fin n, {k : Fin (c * n) | v ∈ W k}.ncard ≤ c) ∧
      (∀ k : Fin (c * n), (W k).Nonempty → Y (K k)) ∧
      (∀ u v : Fin n, G.Adj u v ↔
        ∃ (k : Fin (c * n)) (hu : u ∈ W k) (hv : v ∈ W k), (K k).Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  classical
  let ι' := {i : ι // (V_i i).Nonempty}; have : Fintype ι' := Fintype.ofFinite ι'
  have hcard_le : Fintype.card ι' ≤ c * n := by
    have h1 : Fintype.card ι' ≤
        ∑ i : ι', (Finset.univ.filter (fun v : Fin n ↦ v ∈ V_i i.val)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i _ ↦ let ⟨v, hv⟩ := i.property
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hcomm : ∑ i : ι', (Finset.univ.filter (fun v : Fin n ↦ v ∈ V_i i.val)).card =
        ∑ v : Fin n, (Finset.univ.filter (fun i : ι' ↦ v ∈ V_i i.val)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    refine (h1.trans_eq hcomm).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ c) fun v _ ↦ ?_).trans_eq (by simp [Nat.mul_comm])
    let S := Finset.univ.filter (fun i : ι' ↦ v ∈ V_i i.val)
    have hsub : (S.image Subtype.val : Set ι) ⊆ {i : ι | v ∈ V_i i} := fun _ hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    exact (Finset.card_image_of_injective S Subtype.val_injective).symm.trans_le <|
      (Set.ncard_coe_finset _).symm.trans_le <|
        (Set.ncard_le_ncard hsub (hloc.2 v).1).trans (hloc.2 v).2
  let eIdx : ι' ↪ Fin (c * n) :=
    (Fintype.equivFin ι').toEmbedding.trans (Fin.castLEOrderEmb hcard_le).toEmbedding
  let W : Fin (c * n) → Set (Fin n) := fun k ↦
    if h : ∃ i : ι', eIdx i = k then V_i (Classical.choose h).val else ∅
  let K : ∀ k : Fin (c * n), SimpleGraph (W k) := fun k ↦
    if h : ∃ i : ι', eIdx i = k then (H_i (Classical.choose h).val).comap
      (fun x : W k ↦ ⟨x.val, by simpa only [W, h, dite_true] using x.property⟩) else ⊥
  have hex_of_mem : ∀ {k : Fin (c * n)} {v : Fin n}, v ∈ W k → ∃ i : ι', eIdx i = k :=
    fun hv ↦ by_contra fun hnot ↦ by simp [W, hnot] at hv
  refine ⟨W, K, fun v ↦ ?_, fun k ⟨v, hv⟩ ↦ ?_, fun u v ↦ ?_⟩
  · let φ : {k : Fin (c * n) | v ∈ W k} → {i : ι | v ∈ V_i i} := fun ⟨k, hk⟩ ↦
      ⟨(Classical.choose (hex_of_mem hk)).val, by simpa [W, hex_of_mem hk] using hk⟩
    have hφ_inj : Function.Injective φ := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq ↦ by
      apply Subtype.ext; dsimp only
      have hval : (Classical.choose (hex_of_mem hk₁)).val =
          (Classical.choose (hex_of_mem hk₂)).val := by simpa [φ] using congrArg Subtype.val heq
      rw [← Classical.choose_spec (hex_of_mem hk₁), ← Classical.choose_spec (hex_of_mem hk₂),
        Subtype.ext hval]
    have : Finite {i : ι | v ∈ V_i i} := (hloc.2 v).1.to_subtype
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective φ hφ_inj).trans <|
      (Nat.card_coe_set_eq _).trans_le (hloc.2 v).2
  · have hex := hex_of_mem hv; let i := Classical.choose hex
    have hWk : W k = V_i i.val := by simp [W, hex, i]
    exact hY { toFun := fun x ↦ ⟨x.val, hWk.symm ▸ x.property⟩, invFun :=
        fun x ↦ ⟨x.val, hWk ▸ x.property⟩
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
               map_rel_iff' := fun {a b} ↦ by
                 simp only [K, hex, dite_true, comap_adj, Equiv.coe_fn_mk, i] } (hY_mem i.val)
  · rw [hloc.1.adj_iff]; constructor
    · rintro ⟨i₀, hu, hv, hadj⟩
      let i : ι' := ⟨i₀, ⟨u, hu⟩⟩; let k : Fin (c * n) := eIdx i
      have hex : ∃ j : ι', eIdx j = k := ⟨i, rfl⟩
      have hch : (Classical.choose hex).val = i₀ :=
        congrArg Subtype.val (eIdx.injective (Classical.choose_spec hex))
      have hWk : W k = V_i i₀ := by simp only [W, hex, dite_true, hch]
      refine ⟨k, hWk.symm ▸ hu, hWk.symm ▸ hv, ?_⟩
      simp only [K, hex, dite_true, comap_adj]
      have hAdjEq : ∀ {j₁ j₂ : ι} (hj : j₁ = j₂) {h1 : u ∈ V_i j₁} {h2 : v ∈ V_i j₁}
          {h1' : u ∈ V_i j₂} {h2' : v ∈ V_i j₂},
          (H_i j₁).Adj ⟨u, h1⟩ ⟨v, h2⟩ → (H_i j₂).Adj ⟨u, h1'⟩ ⟨v, h2'⟩ := by
        rintro _ _ rfl _ _ _ _; exact id
      exact hAdjEq hch.symm hadj
    · rintro ⟨k, hu, hv, hadj⟩; have hex := hex_of_mem hu
      simp only [K, hex, dite_true, comap_adj] at hadj; exact ⟨(Classical.choose hex).val, _, _,
          hadj⟩

private lemma exists_coverCode_of_fin_covering {Y : GraphClass} (hY : IsGraphClass Y) {n c : ℕ}
    {G : SimpleGraph (Fin n)} (W : Fin (c * n) → Set (Fin n)) (K : ∀ k, SimpleGraph (W k))
    (hWv : ∀ v : Fin n, {k : Fin (c * n) | v ∈ W k}.ncard ≤ c)
    (hK : ∀ k : Fin (c * n), (W k).Nonempty → Y (K k))
    (hG : ∀ u v : Fin n, G.Adj u v ↔
      ∃ (k : Fin (c * n)) (hu : u ∈ W k) (hv : v ∈ W k), (K k).Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ code : CoverCode Y n c, ∀ u v : Fin n, G.Adj u v ↔ decodeCoverAdj code u v := by
  classical
  let S_of : Fin n → Finset (Fin (c * n)) := fun v ↦
    Finset.univ.filter (fun k : Fin (c * n) ↦ v ∈ W k)
  have hS_card : ∀ v : Fin n, (S_of v).card ≤ c := fun v ↦
    (show (S_of v).card = {k : Fin (c * n) | v ∈ W k}.ncard by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext k; simp [S_of]).trans_le (hWv v)
  let assign : Fin n × Fin c → Option (Fin (c * n)) := fun p ↦
    if h : p.2.val < (S_of p.1).card then some ((S_of p.1).equivFin.symm ⟨p.2.val, h⟩).val else none
  have hdec_eq : ∀ k : Fin (c * n), decodeCoverSet assign k = W k := fun k ↦ by
    ext v; simp only [decodeCoverSet, Set.mem_ofPred_eq, assign]; constructor
    · rintro ⟨j, hj⟩; split_ifs at hj with hlt
      have hmem := ((S_of v).equivFin.symm ⟨j.val, hlt⟩).property
      rw [Option.some.inj hj] at hmem; exact (Finset.mem_filter.mp hmem).2
    · intro hvk; let idx := (S_of v).equivFin ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩⟩
      exact ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (hS_card v)⟩, by simp [idx.isLt, idx]⟩
  let pieces : ∀ k : Fin (c * n), CoverPieceCode Y (decodeCoverSet assign k).ncard := fun k ↦
    if hm : (decodeCoverSet assign k).ncard = 0 then ⟨none, by simp [hm]⟩
    else ⟨some (transportCoverGraph hY (hdec_eq k) (K k) (hK k
      (hdec_eq k ▸ (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero hm)))), by simp [hm]⟩
  refine ⟨⟨assign, pieces⟩, fun u v ↦ ?_⟩; rw [hG u v]; constructor
  · rintro ⟨k, hu, hv, hadj⟩
    have hu' : u ∈ decodeCoverSet assign k := (hdec_eq k).symm ▸ hu
    have hv' : v ∈ decodeCoverSet assign k := (hdec_eq k).symm ▸ hv
    have hm : (decodeCoverSet assign k).ncard ≠ 0 :=
      ((Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu'⟩).ne'
    refine ⟨k, hu', hv', transportCoverGraph hY (hdec_eq k) (K k) (hK k ⟨u, hu⟩), ?_,
      (transportCoverGraph_adj hY (hdec_eq k) (K k) (hK k ⟨u, hu⟩) hu' hv').mpr hadj⟩
    dsimp only [pieces]; split_ifs with h0
    · exact absurd h0 hm
    · rfl
  · rintro ⟨k, hu', hv', H, hH, hadj⟩
    dsimp only [pieces] at hH; split_ifs at hH with h0
    rw [← Option.some.inj hH] at hadj
    exact ⟨k, hdec_eq k ▸ hu', hdec_eq k ▸ hv',
      (transportCoverGraph_adj hY (hdec_eq k) (K k) _ hu' hv').mp hadj⟩

/-- **Lozin–Mayhill–Zamaraev locally bounded covering theorem.** Let `X` and `Y` be graph classes
such that `Y` is isomorphism-closed and has at most factorial speed. If there exists
$c \in \mathbb{N}$ such that every graph `G` on `Fin n` belonging to `X` admits a locally
`c`-bounded covering by finitely many graphs from `Y`, then `X` has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_of_locallyBoundedCovering {X Y : GraphClass}
    (hY : IsGraphClass Y) (hY_fact : HasAtMostFactorialSpeed Y) (c : ℕ)
    (hcov : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∃ (ι : Type) (_ : Finite ι) (V_i : ι → Set (Fin n)) (H_i : ∀ i, SimpleGraph (V_i i)),
        IsLocallyBoundedCovering G V_i H_i c ∧ ∀ i, Y (H_i i)) :
    HasAtMostFactorialSpeed X := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]; refine ⟨1, le_rfl, fun n hn ↦ ?_⟩
    have hemp : labeledGraphsInClass X n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun G hG ↦ by
      obtain ⟨ι, _, V_i, H_i, hloc, _⟩ := hcov n G hG
      obtain ⟨i, hi⟩ := hloc.1.exists_mem (⟨0, hn⟩ : Fin n)
      exact absurd (hloc.2 ⟨0, hn⟩).2
        (not_le_of_gt ((Set.ncard_pos (hloc.2 ⟨0, hn⟩).1).mpr ⟨i, hi⟩))
    rw [classSpeed_def, hemp, Set.ncard_empty]; exact Nat.zero_le _
  · obtain ⟨C, hC, hY_bound⟩ := (hasAtMostFactorialSpeed_iff_exists_nat_pow_bound Y).mp hY_fact
    refine hasAtMostFactorialSpeed_of_injective_encoding ((c + 1) * C) (c + C * c) fun n hn ↦ ?_
    have : Finite (CoverCode Y n c) := finite_coverCode Y n c
    have hex : ∀ G : labeledGraphsInClass X n,
        ∃ code : CoverCode Y n c, ∀ u v : Fin n, G.val.Adj u v ↔ decodeCoverAdj code u v := by
      intro ⟨G, hG⟩; obtain ⟨ι, _, V_i, H_i, hloc, hY_mem⟩ := hcov n G hG
      obtain ⟨W, K, hWv, hK, hG_adj⟩ := exists_fin_covering hY V_i H_i hloc hY_mem
      exact exists_coverCode_of_fin_covering hY W K hWv hK hG_adj
    let enc : labeledGraphsInClass X n → CoverCode Y n c := fun G ↦ Classical.choose (hex G)
    have henc_inj : Function.Injective enc := fun G₁ G₂ heq ↦ by
      apply Subtype.ext; ext u v
      rw [Classical.choose_spec (hex G₁) u v, Classical.choose_spec (hex G₂) u v]
      change decodeCoverAdj (enc G₁) u v ↔ decodeCoverAdj (enc G₂) u v; rw [heq]
    exact ⟨CoverCode Y n c, this, enc, henc_inj, natCard_coverCode_le hC hc hn hY_bound⟩

/-- **Partition covering criterion for at-most-factorial speed.** If `Y₁` and `Y₂` are
isomorphism-closed graph classes of at most factorial speed and every graph `G` on `Fin n` in `X`
admits a `T`-part vertex partition `P` whose diagonal parts `G.induce (P i)` lie in `Y₁` and
whose cross-part bipartite graphs `G.inducedBipartite (P i) (P j)` (`i < j`) lie in `Y₂`, then
`X` has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_of_partition_covering {X Y₁ Y₂ : GraphClass}
    (hY₁ : IsGraphClass Y₁) (hY₂ : IsGraphClass Y₂)
    (hY₁_fact : HasAtMostFactorialSpeed Y₁) (hY₂_fact : HasAtMostFactorialSpeed Y₂) (T : ℕ)
    (hpart : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∃ P : Fin T → Set (Fin n),
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
          (∀ i : Fin T, Y₁ (G.induce (P i))) ∧
          (∀ i j : Fin T, i < j → Y₂ (G.inducedBipartite (P i) (P j)))) :
    HasAtMostFactorialSpeed X := by
  refine hasAtMostFactorialSpeed_of_locallyBoundedCovering
    (hY₁.union hY₂) (hY₁_fact.union hY₂_fact) T fun n G hG ↦ ?_
  obtain ⟨P, hdisj, hcov, hdiag, hcross⟩ := hpart n G hG
  refine ⟨PartitionCoverIdx T, inferInstance, partitionCoverSets P, partitionCoverGraphs G P,
    isLocallyBoundedCovering_partitionCovering G P hdisj hcov, fun idx ↦ ?_⟩
  rcases idx with i | ⟨⟨i, j⟩, hij⟩; exacts [Or.inl (hdiag i), Or.inr (hcross i j hij)]

/-- Symmetric variant of `hasAtMostFactorialSpeed_of_partition_covering` assuming the bipartite
membership condition for all distinct pairs `i ≠ j`. -/
theorem hasAtMostFactorialSpeed_of_partition_covering_ne {X Y₁ Y₂ : GraphClass}
    (hY₁ : IsGraphClass Y₁) (hY₂ : IsGraphClass Y₂)
    (hY₁_fact : HasAtMostFactorialSpeed Y₁) (hY₂_fact : HasAtMostFactorialSpeed Y₂) (T : ℕ)
    (hpart : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), X G →
      ∃ P : Fin T → Set (Fin n),
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
          (∀ i : Fin T, Y₁ (G.induce (P i))) ∧
          (∀ i j : Fin T, i ≠ j → Y₂ (G.inducedBipartite (P i) (P j)))) :
    HasAtMostFactorialSpeed X :=
  hasAtMostFactorialSpeed_of_partition_covering hY₁ hY₂ hY₁_fact hY₂_fact T fun n G hG ↦
    let ⟨P, hdisj, hcov, hdiag, hcross⟩ := hpart n G hG
    ⟨P, hdisj, hcov, hdiag, fun i j hij ↦ hcross i j (ne_of_lt hij)⟩

end LocallyBoundedCoveringTheorem

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses for Locally Bounded Coverings -/

section CoveringWitnesses

/-- Every simple graph is covered by itself as a single piece, giving a locally `1`-bounded
covering. -/
theorem isLocallyBoundedCovering_self {V : Type*} (G : SimpleGraph V) :
    IsLocallyBoundedCovering G (fun _ : Unit ↦ Set.univ) (fun _ ↦ G.induce Set.univ) 1 := by
  refine ⟨⟨Set.iUnion_const Set.univ,
    fun u v ↦ ⟨fun h ↦ ⟨(), trivial, trivial, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩⟩, ?_⟩
  rw [isVertexBoundedFamily_iff_of_finite]; intro v
  have hset : {i : Unit | v ∈ (Set.univ : Set V)} = Set.univ := by ext; simp
  rw [hset, Set.ncard_univ, Nat.card_unique]

/-- Concrete nontrivial witness: the complete graph on `Fin 2` admits a locally `1`-bounded
covering. -/
theorem isLocallyBoundedCovering_top_fin_two :
    IsLocallyBoundedCovering (⊤ : SimpleGraph (Fin 2)) (fun _ : Unit ↦ Set.univ)
      (fun _ ↦ (⊤ : SimpleGraph (Fin 2)).induce Set.univ) 1 :=
  isLocallyBoundedCovering_self (⊤ : SimpleGraph (Fin 2))

/-- Non-tautology witness: covering the complete graph on `Fin 2` by two full copies is a valid
graph covering that fails to be locally `1`-bounded. -/
theorem not_isLocallyBoundedCovering_top_fin_two_two_univ_one :
    IsGraphCovering (⊤ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ Set.univ)
        (fun _ ↦ (⊤ : SimpleGraph (Fin 2)).induce Set.univ) ∧
      ¬ IsLocallyBoundedCovering (⊤ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ Set.univ)
        (fun _ ↦ (⊤ : SimpleGraph (Fin 2)).induce Set.univ) 1 := by
  refine ⟨⟨Set.iUnion_const Set.univ,
    fun u v ↦ ⟨fun h ↦ ⟨0, trivial, trivial, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩⟩, fun hloc ↦ ?_⟩
  have hle := (isVertexBoundedFamily_iff_of_finite _ 1).mp hloc.2 0
  have hset : {i : Fin 2 | (0 : Fin 2) ∈ (Set.univ : Set (Fin 2))} = Set.univ := by ext; simp
  rw [hset, Set.ncard_univ, Nat.card_fin] at hle; omega

end CoveringWitnesses

end SimpleGraph
