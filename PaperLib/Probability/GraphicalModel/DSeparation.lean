module

public import PaperLib.Probability.GraphicalModel.Graphoid
public import PaperLib.Statistics.Causal.DSeparation

/-!
# Ancestral Subsets, Moral Graphs, Active Trails, and d-Separation

Combinatorial and graphoid theory of Pearl's d-separation and Lauritzen–Dawid–Larsen–Leimer
ancestral moralization on directed graphs (`Digraph V`) over arbitrary vertex types `V : Type*`,
reusing `D.inNeighborSet v`, `D.outNeighborSet v`, and `D.toSimpleGraphInclusive`.

## Main declarations
- `Digraph.ancestralClosure`, `Digraph.IsAncestral`, `Digraph.isAncestral_iff_ancestralClosure_eq`,
  `Digraph.nonDescendants`, `Digraph.IsAcyclic.inNeighborSet_subset_nonDescendants`,
  `Digraph.IsAcyclic.isAncestral_insert_nonDescendants`,
  `Digraph.IsAcyclic.isSink_induce_insert_nonDescendants`
- `Digraph.moralGraph`, `Digraph.IsImmorality`,
  `Digraph.isClique_moralGraph_insert_inNeighborSet`,
  `Digraph.moralGraph_eq_toSimpleGraphInclusive_iff`
- `Digraph.IsActiveWalk`, `Digraph.IsActiveTrail`, `Digraph.DSeparated`,
  `Digraph.IsAcyclic.exists_isActiveWalk_iff_exists_isActiveTrail`,
  `Digraph.IsAcyclic.dSeparated_iff_forall_not_isActiveWalk`
- `Digraph.IsAcyclic.dSeparated_iff_separates_moralGraph_induce_ancestralClosure`,
  `Digraph.IsAcyclic.isCompositionalGraphoid_dSeparated`,
  `Digraph.IsAcyclic.isGraphoid_dSeparated`, `Digraph.IsAcyclic.isSemiGraphoid_dSeparated`,
  `Digraph.dSeparated_of_subset_left`, `Digraph.dSeparated_of_subset_right`,
  `Digraph.IsAcyclic.dSeparated_singleton_nonDescendants`
- `Digraph.colliderDigraph`, `Digraph.colliderTrail`,
  `Digraph.dSeparated_colliderDigraph_empty`, `Digraph.not_dSeparated_colliderDigraph_singleton`

## References

* Carla Ferradini, Victor Gitton, V. Vilasini, *Cyclic quantum causal modelling with a graph
  separation theorem*, arXiv:2502.04168 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Function Relation
namespace Digraph
/-! ### 1. Ancestral Subsets, Non-Descendants, Moral Graphs, and Immoralities -/
section AncestralAndMoral
variable {V : Type*}
/-- The ancestral closure $\mathrm{an}_D(S) = \{u \in V : \exists s \in S,\, u \to^* s\}$ in $D$. -/
def ancestralClosure (D : Digraph V) (S : Set V) : Set V :=
  {u : V | ∃ s ∈ S, ReflTransGen D.Adj u s}

/-- Definitional equality for `Digraph.ancestralClosure`. -/
lemma ancestralClosure_def (D : Digraph V) (S : Set V) :
    D.ancestralClosure S = {u : V | ∃ s ∈ S, ReflTransGen D.Adj u s} := rfl

/-- Membership characterization of `D.ancestralClosure S` via directed reachability. -/
@[simp, grind =] theorem mem_ancestralClosure_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.ancestralClosure S ↔ ∃ s ∈ S, ReflTransGen D.Adj u s := .rfl

/-- Every vertex subset $S$ is contained in its ancestral closure $\mathrm{an}_D(S)$. -/
theorem subset_ancestralClosure (D : Digraph V) (S : Set V) : S ⊆ D.ancestralClosure S :=
  fun u hu ↦ ⟨u, hu, .refl⟩

/-- Ancestral closure is monotone with respect to subset inclusion. -/
@[gcongr, mono] theorem ancestralClosure_mono {D : Digraph V} {S T : Set V} (hST : S ⊆ T) :
    D.ancestralClosure S ⊆ D.ancestralClosure T := fun _ ⟨s, hs, hus⟩ ↦ ⟨s, hST hs, hus⟩

/-- Ancestral closure distributes over binary union. -/
@[simp, grind =] theorem ancestralClosure_union (D : Digraph V) (S T : Set V) :
    D.ancestralClosure (S ∪ T) = D.ancestralClosure S ∪ D.ancestralClosure T := by
  ext u; simp only [mem_ancestralClosure_iff, Set.mem_union]
  exact ⟨fun ⟨s, hs, hus⟩ ↦ hs.elim (fun h ↦ .inl ⟨s, h, hus⟩) (fun h ↦ .inr ⟨s, h, hus⟩),
    fun h ↦ h.elim (fun ⟨s, hs, hus⟩ ↦ ⟨s, .inl hs, hus⟩) (fun ⟨s, ht, hus⟩ ↦ ⟨s, .inr ht, hus⟩)⟩

/-- The ancestral closure of `∅` is `∅`. -/
@[simp, grind =] theorem ancestralClosure_empty (D : Digraph V) : D.ancestralClosure ∅ = ∅ := by
  ext; simp

/-- The ancestral closure of `Set.univ` is `Set.univ`. -/
@[simp] theorem ancestralClosure_univ (D : Digraph V) : D.ancestralClosure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (D.subset_ancestralClosure Set.univ)

/-- Ancestral closure is idempotent: $\mathrm{an}_D(\mathrm{an}_D(S)) = \mathrm{an}_D(S)$. -/
@[simp, grind =] theorem ancestralClosure_idem (D : Digraph V) (S : Set V) :
    D.ancestralClosure (D.ancestralClosure S) = D.ancestralClosure S :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨t, ht, hst⟩, hus⟩ ↦ ⟨t, ht, hus.trans hst⟩)
    (D.subset_ancestralClosure _)

/-- A subset $U \subseteq V$ is ancestral in $D$ if $u \to v$ and $v \in U$ imply $u \in U$. -/
def IsAncestral (D : Digraph V) (U : Set V) : Prop := ∀ ⦃u v : V⦄, D.Adj u v → v ∈ U → u ∈ U

/-- Definitional equality for `Digraph.IsAncestral`. -/
lemma isAncestral_def (D : Digraph V) (U : Set V) :
    D.IsAncestral U = ∀ ⦃u v : V⦄, D.Adj u v → v ∈ U → u ∈ U := rfl

/-- Backward-closure characterization of `Digraph.IsAncestral`. -/
@[simp, grind =] theorem isAncestral_iff {D : Digraph V} {U : Set V} :
    D.IsAncestral U ↔ ∀ ⦃u v : V⦄, D.Adj u v → v ∈ U → u ∈ U := .rfl

/-- An ancestral subset $U$ is backward closed under reflexive-transitive reachability. -/
theorem IsAncestral.mem_of_reflTransGen {D : Digraph V} {U : Set V} (hU : D.IsAncestral U)
    {u v : V} (huv : ReflTransGen D.Adj u v) (hv : v ∈ U) : u ∈ U := by
  induction huv with
  | refl => exact hv
  | tail _ hxy ih => exact ih (hU hxy hv)

/-- A subset $U \subseteq V$ is ancestral in $D$ if and only if $\mathrm{an}_D(U) = U$. -/
theorem isAncestral_iff_ancestralClosure_eq {D : Digraph V} {U : Set V} :
    D.IsAncestral U ↔ D.ancestralClosure U = U := by
  refine ⟨fun hU ↦ Set.Subset.antisymm (fun _ ⟨s, hs, hus⟩ ↦ hU.mem_of_reflTransGen hus hs)
    (D.subset_ancestralClosure U), fun heq u v huv hv ↦ ?_⟩
  rw [← heq]; exact ⟨v, hv, .single huv⟩

/-- For every subset $S \subseteq V$, $\mathrm{an}_D(S)$ is ancestral in $D$. -/
theorem isAncestral_ancestralClosure (D : Digraph V) (S : Set V) :
    D.IsAncestral (D.ancestralClosure S) := fun _ _ huv ⟨s, hs, hvs⟩ ↦ ⟨s, hs, .head huv hvs⟩

/-- The empty subset is ancestral in any digraph. -/
theorem isAncestral_empty (D : Digraph V) : D.IsAncestral ∅ := fun _ _ _ hv ↦ hv

/-- The full vertex set is ancestral in any digraph. -/
theorem isAncestral_univ (D : Digraph V) : D.IsAncestral Set.univ := fun _ _ _ _ ↦ trivial

/-- Binary intersections of ancestral subsets are ancestral. -/
theorem IsAncestral.inter {D : Digraph V} {U₁ U₂ : Set V} (h₁ : D.IsAncestral U₁)
    (h₂ : D.IsAncestral U₂) : D.IsAncestral (U₁ ∩ U₂) :=
  fun _ _ huv ⟨hv₁, hv₂⟩ ↦ ⟨h₁ huv hv₁, h₂ huv hv₂⟩

/-- Binary unions of ancestral subsets are ancestral. -/
theorem IsAncestral.union {D : Digraph V} {U₁ U₂ : Set V} (h₁ : D.IsAncestral U₁)
    (h₂ : D.IsAncestral U₂) : D.IsAncestral (U₁ ∪ U₂) :=
  fun _ _ huv hv ↦ hv.elim (fun h ↦ .inl (h₁ huv h)) (fun h ↦ .inr (h₂ huv h))

/-- The strict non-descendants $\mathrm{nd}_D(v) = \{w \in V : \neg (v \to^* w)\}$ of $v$ in $D$. -/
def nonDescendants (D : Digraph V) (v : V) : Set V := {w : V | ¬ ReflTransGen D.Adj v w}

/-- Definitional equality for `Digraph.nonDescendants`. -/
lemma nonDescendants_def (D : Digraph V) (v : V) :
    D.nonDescendants v = {w : V | ¬ ReflTransGen D.Adj v w} := rfl

/-- Membership characterization of `D.nonDescendants v` via non-reachability from `v`. -/
@[simp, grind =] theorem mem_nonDescendants_iff {D : Digraph V} {v w : V} :
    w ∈ D.nonDescendants v ↔ ¬ ReflTransGen D.Adj v w := .rfl

/-- A vertex never belongs to its own strict non-descendant set $\mathrm{nd}_D(v)$. -/
theorem notMem_nonDescendants_self (D : Digraph V) (v : V) : v ∉ D.nonDescendants v :=
  fun h ↦ h .refl

/-- In an acyclic digraph $D$, $\mathrm{pa}_D(v) \subseteq \mathrm{nd}_D(v)$. -/
theorem IsAcyclic.inNeighborSet_subset_nonDescendants {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    D.inNeighborSet v ⊆ D.nonDescendants v :=
  fun u hu hvu ↦ hD.not_transGen_self u (TransGen.head' (mem_inNeighborSet_iff.mp hu) hvu)

/-- In an acyclic digraph $D$, $\{v\} \cup \mathrm{nd}_D(v)$ is ancestral in $D$. -/
theorem IsAcyclic.isAncestral_insert_nonDescendants {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    D.IsAncestral (insert v (D.nonDescendants v)) := by
  intro u w huw hw
  rcases Set.mem_insert_iff.mp hw with heq | hwnd
  · subst heq
    exact Set.mem_insert_of_mem w
      (hD.inNeighborSet_subset_nonDescendants w (mem_inNeighborSet_iff.mpr huw))
  · exact Set.mem_insert_of_mem v fun hvu ↦ hwnd (hvu.tail huw)

/-- In an acyclic digraph $D$, $v$ is a sink in $D[\{v\} \cup \mathrm{nd}_D(v)]$. -/
theorem IsAcyclic.isSink_induce_insert_nonDescendants {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    (D.induce (insert v (D.nonDescendants v))).IsSink ⟨v, Set.mem_insert v _⟩ := by
  rw [isSink_iff]; rintro ⟨w, hw⟩ hvw
  have hvw' : D.Adj v w := induce_adj.mp hvw
  rcases Set.mem_insert_iff.mp hw with heq | hwnd
  exacts [hD.isLoopless.not_adj_self v (heq ▸ hvw'), hwnd (.single hvw')]

private lemma moralGraph_induce_adj_iff {D : Digraph V} {U : Set V} {x y : U} :
    (D.induce U).moralGraph.Adj x y ↔
      x ≠ y ∧ (D.Adj x.val y.val ∨ D.Adj y.val x.val ∨
        ∃ w : U, D.Adj x.val w.val ∧ D.Adj y.val w.val) := by
  simp only [moralGraph_adj, induce_adj]

private lemma toSimpleGraphInclusive_adj_iff {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma IsAcyclic.adj_toSimpleGraphInclusive {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v :=
  toSimpleGraphInclusive_adj_iff.mpr ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩

/-- An immorality (unshielded collider) $(u, w, v)$ in $D$: $u \ne v$, $u \to w \leftarrow v$, and
no arc between $u$ and $v$. -/
def IsImmorality (D : Digraph V) (u w v : V) : Prop :=
  u ≠ v ∧ D.Adj u w ∧ D.Adj v w ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u

/-- Definitional equality for `Digraph.IsImmorality`. -/
lemma isImmorality_def (D : Digraph V) (u w v : V) :
    D.IsImmorality u w v = (u ≠ v ∧ D.Adj u w ∧ D.Adj v w ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) := rfl

/-- Adjacency characterization of `Digraph.IsImmorality`. -/
@[simp, grind =] theorem isImmorality_iff {D : Digraph V} {u w v : V} :
    D.IsImmorality u w v ↔ u ≠ v ∧ D.Adj u w ∧ D.Adj v w ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u := .rfl

/-- Swapping the outer parents preserves an immorality $(u, w, v)$. -/
theorem IsImmorality.symm {D : Digraph V} {u w v : V} (h : D.IsImmorality u w v) :
    D.IsImmorality v w u := ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- For every vertex $v \in V$, $\{v\} \cup \mathrm{pa}_D(v)$ is a clique of $D^{\mathrm{m}}$. -/
theorem isClique_moralGraph_insert_inNeighborSet (D : Digraph V) (v : V) :
    D.moralGraph.IsClique (insert v (D.inNeighborSet v)) := by
  intro x hx y hy hne; refine ⟨hne, ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxpa <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hypa
  exacts [(hne rfl).elim, .inr (.inl (mem_inNeighborSet_iff.mp hypa)),
    .inl (mem_inNeighborSet_iff.mp hxpa),
    .inr (.inr ⟨v, mem_inNeighborSet_iff.mp hxpa, mem_inNeighborSet_iff.mp hypa⟩)]

/-- The moral graph $D^{\mathrm{m}}$ equals $\mathrm{skel}(D)$ iff $D$ has no immoralities. -/
theorem moralGraph_eq_toSimpleGraphInclusive_iff {D : Digraph V} :
    D.moralGraph = D.toSimpleGraphInclusive ↔ ¬ ∃ u w v, D.IsImmorality u w v := by
  constructor
  · rintro heq ⟨u, w, v, hne, huw, hvw, hnuv, hnvu⟩
    have hadj : D.moralGraph.Adj u v := ⟨hne, .inr (.inr ⟨w, huw, hvw⟩)⟩
    rw [heq, toSimpleGraphInclusive_adj_iff] at hadj; exact hadj.2.elim hnuv hnvu
  · intro hno
    refine le_antisymm (fun u v huv ↦ toSimpleGraphInclusive_adj_iff.mpr ⟨huv.1, ?_⟩)
      D.toSimpleGraphInclusive_le_moralGraph
    rcases huv.2 with h₁ | h₂ | ⟨w, huw, hvw⟩
    · exact .inl h₁
    · exact .inr h₂
    · by_contra hnot; push Not at hnot; exact hno ⟨u, w, v, huv.1, huw, hvw, hnot.1, hnot.2⟩
end AncestralAndMoral
/-! ### 2. Active Walks, Active Trails, Loop Erasure, and d-Separation -/
section ActiveWalksAndDSeparation
variable {V : Type*}
private def IsInteriorActive (D : Digraph V) (C : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) : Prop :=
  ∀ k : ℕ, k + 1 < p.length →
    (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
        p.getVert (k + 1) ∈ D.ancestralClosure C) ∧
      (¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
          D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) → p.getVert (k + 1) ∉ C)

/-- A walk $p$ in $\mathrm{skel}(D)$ from $a$ to $b$ is an active walk in $D$ given $C$ if
$a \notin C$, $b \notin C$, every interior collider belongs to $\mathrm{an}_D(C)$, and every
interior non-collider avoids $C$. -/
def IsActiveWalk (D : Digraph V) (C : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) : Prop :=
  a ∉ C ∧ b ∉ C ∧ ∀ k : ℕ, k + 1 < p.length →
    (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
        p.getVert (k + 1) ∈ D.ancestralClosure C) ∧
      (¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
          D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) → p.getVert (k + 1) ∉ C)

/-- Definitional equality for `Digraph.IsActiveWalk`. -/
lemma isActiveWalk_def (D : Digraph V) (C : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) :
    D.IsActiveWalk C p = (a ∉ C ∧ b ∉ C ∧ ∀ k : ℕ, k + 1 < p.length →
      (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
          p.getVert (k + 1) ∈ D.ancestralClosure C) ∧
        (¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
            D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) → p.getVert (k + 1) ∉ C)) := rfl

/-- Endpoint and interior-collider characterization of `Digraph.IsActiveWalk`. -/
@[simp, grind =] theorem isActiveWalk_iff {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} :
    D.IsActiveWalk C p ↔ a ∉ C ∧ b ∉ C ∧ ∀ k : ℕ, k + 1 < p.length →
      (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
          p.getVert (k + 1) ∈ D.ancestralClosure C) ∧
        (¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
            D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) → p.getVert (k + 1) ∉ C) := .rfl

/-- The start vertex of an active walk given $C$ does not belong to $C$. -/
theorem IsActiveWalk.start_notMem {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsActiveWalk C p) : a ∉ C := hp.1

/-- The end vertex of an active walk given $C$ does not belong to $C$. -/
theorem IsActiveWalk.end_notMem {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsActiveWalk C p) : b ∉ C := hp.2.1

private lemma IsInteriorActive.copy {D : Digraph V} {C : Set V} {a b a' b' : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsInteriorActive C p) (ha : a = a')
    (hb : b = b') : D.IsInteriorActive C (p.copy ha hb) := by subst ha hb; exact hp

private lemma IsInteriorActive.reverse {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsInteriorActive C p) :
    D.IsInteriorActive C p.reverse := by
  intro k hk; rw [SimpleGraph.Walk.length_reverse] at hk
  have h0 : p.reverse.getVert k = p.getVert (p.length - (k + 2) + 2) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : p.reverse.getVert (k + 1) = p.getVert (p.length - (k + 2) + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  rw [h0, h1, SimpleGraph.Walk.getVert_reverse p (k + 2)]
  obtain ⟨hcol, hnon⟩ := hp (p.length - (k + 2)) (by omega)
  exact ⟨fun h ↦ hcol ⟨h.2, h.1⟩, fun h ↦ hnon fun hc ↦ h ⟨hc.2, hc.1⟩⟩

/-- Reversing an active walk given $C$ yields an active walk given $C$. -/
theorem IsActiveWalk.reverse {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsActiveWalk C p) :
    D.IsActiveWalk C p.reverse := ⟨hp.2.1, hp.1, IsInteriorActive.reverse hp.2.2⟩

/-- A walk is active given $C$ in $D$ if and only if its reverse is active. -/
theorem isActiveWalk_reverse_iff {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} :
    D.IsActiveWalk C p.reverse ↔ D.IsActiveWalk C p :=
  ⟨fun h ↦ by simpa using h.reverse, IsActiveWalk.reverse⟩

/-- An active trail in $D$ given $C$ is a vertex-simple active walk (`IsPath`). -/
def IsActiveTrail (D : Digraph V) (C : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) : Prop := D.IsActiveWalk C p ∧ p.IsPath

/-- Definitional equality for `Digraph.IsActiveTrail`. -/
lemma isActiveTrail_def (D : Digraph V) (C : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) :
    D.IsActiveTrail C p = (D.IsActiveWalk C p ∧ p.IsPath) := rfl

/-- Characterization of `Digraph.IsActiveTrail` as an active walk that is a simple path. -/
@[simp, grind =] theorem isActiveTrail_iff {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} :
    D.IsActiveTrail C p ↔ D.IsActiveWalk C p ∧ p.IsPath := .rfl

/-- Every active trail is an active walk. -/
theorem IsActiveTrail.isActiveWalk {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsActiveTrail C p) : D.IsActiveWalk C p := hp.1

/-- Every active trail is a simple path in $\mathrm{skel}(D)$. -/
theorem IsActiveTrail.isPath {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsActiveTrail C p) : p.IsPath := hp.2

/-- Reversing an active trail given $C$ yields an active trail given $C$. -/
theorem IsActiveTrail.reverse {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsActiveTrail C p) :
    D.IsActiveTrail C p.reverse := ⟨hp.1.reverse, hp.2.reverse⟩

/-- A walk is an active trail given $C$ in $D$ if and only if its reverse is an active trail. -/
theorem isActiveTrail_reverse_iff {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} :
    D.IsActiveTrail C p.reverse ↔ D.IsActiveTrail C p :=
  ⟨fun h ↦ by simpa using h.reverse, IsActiveTrail.reverse⟩

/-- Subsets $A$ and $B$ are d-separated given $C$ in $D$ if no active trail in $D$ given $C$
connects any vertex of $A$ to any vertex of $B$. -/
def DSeparated (D : Digraph V) (A B C : Set V) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ p : D.toSimpleGraphInclusive.Walk a b, ¬ D.IsActiveTrail C p

/-- Definitional equality for `Digraph.DSeparated`. -/
lemma dSeparated_def (D : Digraph V) (A B C : Set V) :
    D.DSeparated A B C = (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B →
      ∀ p : D.toSimpleGraphInclusive.Walk a b, ¬ D.IsActiveTrail C p) := rfl

/-- Active-trail characterization of `Digraph.DSeparated`. -/
@[simp, grind =] theorem dSeparated_iff {D : Digraph V} {A B C : Set V} :
    D.DSeparated A B C ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B →
      ∀ p : D.toSimpleGraphInclusive.Walk a b, ¬ D.IsActiveTrail C p := .rfl

/-- Symmetry of d-separation in its first two arguments. -/
@[symm] theorem DSeparated.symm {D : Digraph V} {A B C : Set V} (h : D.DSeparated A B C) :
    D.DSeparated B A C := fun _ hb _ ha p hp ↦ h ha hb p.reverse hp.reverse

/-- Equivalence form of symmetry for `Digraph.DSeparated`. -/
theorem dSeparated_comm {D : Digraph V} {A B C : Set V} :
    D.DSeparated A B C ↔ D.DSeparated B A C := ⟨DSeparated.symm, DSeparated.symm⟩

/-- The empty set is d-separated from every subset $B$ given $C$ in $D$. -/
theorem dSeparated_empty_left (D : Digraph V) (B C : Set V) : D.DSeparated ∅ B C := by simp

/-- Every subset $A$ is d-separated from the empty set given $C$ in $D$. -/
theorem dSeparated_empty_right (D : Digraph V) (A C : Set V) : D.DSeparated A ∅ C := by simp

/-- Left subset monotonicity of d-separation in $D$. -/
theorem DSeparated.mono_left {D : Digraph V} {A A' B C : Set V} (hA : A' ⊆ A)
    (h : D.DSeparated A B C) : D.DSeparated A' B C := fun _ ha _ hb p ↦ h (hA ha) hb p

/-- Right subset monotonicity of d-separation in $D$. -/
theorem DSeparated.mono_right {D : Digraph V} {A B B' C : Set V} (hB : B' ⊆ B)
    (h : D.DSeparated A B C) : D.DSeparated A B' C := fun _ ha _ hb p ↦ h ha (hB hb) p

/-- Left reflexivity of d-separation: $A \subseteq C$ implies `D.DSeparated A B C`. -/
theorem dSeparated_of_subset_left {D : Digraph V} {A B C : Set V} (hAC : A ⊆ C) :
    D.DSeparated A B C := fun _ ha _ _ _ hp ↦ hp.1.1 (hAC ha)

/-- Right reflexivity of d-separation: $B \subseteq C$ implies `D.DSeparated A B C`. -/
theorem dSeparated_of_subset_right {D : Digraph V} {A B C : Set V} (hBC : B ⊆ C) :
    D.DSeparated A B C := fun _ _ _ hb _ hp ↦ hp.1.2.1 (hBC hb)

private lemma IsInteriorActive.take {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsInteriorActive C p) (i : ℕ) :
    D.IsInteriorActive C (p.take i) := by
  intro k hk; rw [SimpleGraph.Walk.take_length] at hk
  have hkp : k + 1 < p.length := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ i),
    Nat.min_eq_right (by omega : k + 1 ≤ i), Nat.min_eq_right (by omega : k + 2 ≤ i)]
  exact hp k hkp

private lemma IsInteriorActive.drop {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsInteriorActive C p) (j : ℕ) :
    D.IsInteriorActive C (p.drop j) := by
  intro k hk; rw [SimpleGraph.Walk.drop_length] at hk
  simp only [SimpleGraph.Walk.drop_getVert, show j + (k + 1) = j + k + 1 by omega,
    show j + (k + 2) = j + k + 2 by omega]
  exact hp (j + k) (by omega)

private lemma getVert_append_left {G : SimpleGraph V} {a x b : V} (p : G.Walk a x) (q : G.Walk x b)
    {i : ℕ} (hi : i ≤ p.length) : (p.append q).getVert i = p.getVert i := by
  simp only [SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]

private lemma getVert_append_right {G : SimpleGraph V} {a x b : V} (p : G.Walk a x) (q : G.Walk x b)
    {i : ℕ} (hi : p.length ≤ i) : (p.append q).getVert i = q.getVert (i - p.length) := by
  have hnot : ¬ i < p.length := not_lt_of_ge hi
  simp only [SimpleGraph.Walk.getVert_append, hnot, ↓reduceIte]

private lemma isInteriorActive_append {D : Digraph V} {C : Set V} {a x b : V}
    {p : D.toSimpleGraphInclusive.Walk a x} {q : D.toSimpleGraphInclusive.Walk x b}
    (hp : D.IsInteriorActive C p) (hq : D.IsInteriorActive C q)
    (hmid : 0 < p.length → 0 < q.length →
      (D.Adj (p.getVert (p.length - 1)) x ∧ D.Adj (q.getVert 1) x →
          x ∈ D.ancestralClosure C) ∧
        (¬ (D.Adj (p.getVert (p.length - 1)) x ∧ D.Adj (q.getVert 1) x) → x ∉ C)) :
    D.IsInteriorActive C (p.append q) := by
  intro k hk; rw [SimpleGraph.Walk.length_append] at hk
  rcases lt_trichotomy (k + 1) p.length with hlt | heq | hgt
  · rw [getVert_append_left p q (by omega), getVert_append_left p q (by omega),
      getVert_append_left p q (by omega)]; exact hp k hlt
  · have h0 : (p.append q).getVert k = p.getVert (p.length - 1) := by
      rw [show k = p.length - 1 by omega, getVert_append_left p q (by omega)]
    have h1 : (p.append q).getVert (k + 1) = x := by
      rw [heq, getVert_append_left p q le_rfl, SimpleGraph.Walk.getVert_length]
    have h2 : (p.append q).getVert (k + 2) = q.getVert 1 := by
      rw [show k + 2 = p.length + 1 by omega, getVert_append_right p q (by omega),
        Nat.add_sub_cancel_left]
    rw [h0, h1, h2]; exact hmid (by omega) (by omega)
  · let j := k - p.length
    have h1 : (p.append q).getVert (k + 1) = q.getVert (j + 1) := by
      rw [getVert_append_right p q (by omega)]; congr 1; omega
    have h2 : (p.append q).getVert (k + 2) = q.getVert (j + 2) := by
      rw [getVert_append_right p q (by omega)]; congr 1; omega
    rw [getVert_append_right p q (by omega), h1, h2]; exact hq j (by omega)

private lemma exists_lt_getVert_eq_of_not_isPath {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hnot : ¬ p.IsPath) : ∃ i j : ℕ, i < j ∧ j ≤ p.length ∧ p.getVert i = p.getVert j := by
  by_contra hno; push Not at hno; rw [SimpleGraph.Walk.isPath_def] at hnot
  refine hnot (List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_)
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hi' : i ≤ p.length := by have := p.length_support; omega
  have hj' : j ≤ p.length := by have := p.length_support; omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [(hno i j hlt hj' heq).elim, rfl, (hno j i hgt hi' heq.symm).elim]

private lemma directed_chain_or_collider_between {D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsInteriorActive C p) :
    ∀ d : ℕ, ∀ s j : ℕ, j - s = d → 0 < s → s < j → j < p.length →
      D.Adj (p.getVert (s - 1)) (p.getVert s) →
      TransGen D.Adj (p.getVert s) (p.getVert j) ∨ p.getVert s ∈ D.ancestralClosure C
  | 0, s, j, hd, _, hsj, _, _ => by omega
  | d + 1, s, j, hd, hs, hsj, hj, hprev => by
    rcases (toSimpleGraphInclusive_adj_iff.mp (p.adj_getVert_succ (lt_trans hsj hj))).2 with
      hfwd | hbwd
    · rcases eq_or_lt_of_le (by omega : s + 1 ≤ j) with heq | hlt
      · exact .inl (.single (heq ▸ hfwd))
      · rcases directed_chain_or_collider_between hp d (s + 1) j (by omega) (by omega) hlt hj
          (by simpa using hfwd) with htr | hanc
        exacts [.inl (.head hfwd htr), .inr ((D.isAncestral_ancestralClosure C) hfwd hanc)]
    · have hcol := (hp (s - 1) (by omega)).1
      rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hcol
      exact .inr (hcol ⟨hprev, hbwd⟩)

/-- **Loop erasure of active walks (pointwise form)**: in an acyclic digraph $D$, any active walk
given $C$ from $a$ to $b$ can be loop-erased to an active trail given $C$ from $a$ to $b$. -/
theorem IsAcyclic.exists_isActiveTrail_of_isActiveWalk {D : Digraph V} (hD : D.IsAcyclic)
    {C : Set V} {a b : V} {p : D.toSimpleGraphInclusive.Walk a b} (hp : D.IsActiveWalk C p) :
    ∃ q : D.toSimpleGraphInclusive.Walk a b, D.IsActiveTrail C q := by
  suffices ∀ n : ℕ, ∀ (p : D.toSimpleGraphInclusive.Walk a b), p.length = n →
      D.IsActiveWalk C p → ∃ q : D.toSimpleGraphInclusive.Walk a b, D.IsActiveTrail C q from
    this p.length p rfl hp
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hp
    by_cases hpath : p.IsPath
    · exact ⟨p, hp, hpath⟩
    obtain ⟨i, j, hij, hjle, hxeq⟩ := exists_lt_getVert_eq_of_not_isPath hpath
    let q_right : D.toSimpleGraphInclusive.Walk (p.getVert i) b := (p.drop j).copy hxeq.symm rfl
    let p' : D.toSimpleGraphInclusive.Walk a b := (p.take i).append q_right
    have hp'_len : p'.length < n := by
      simp only [p', q_right, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]; omega
    refine ih p'.length hp'_len p' rfl ⟨hp.1, hp.2.1, ?_⟩
    refine isInteriorActive_append (IsInteriorActive.take hp.2.2 i)
      (IsInteriorActive.copy (IsInteriorActive.drop hp.2.2 j) hxeq.symm rfl) fun hpos_l hpos_r ↦ ?_
    simp only [SimpleGraph.Walk.take_length, q_right, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.drop_length] at hpos_l hpos_r
    have hleft_vert : (p.take i).getVert ((p.take i).length - 1) = p.getVert (i - 1) := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega : i ≤ p.length),
        SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i - 1 ≤ i)]
    have hright_vert : q_right.getVert 1 = p.getVert (j + 1) := by
      simp [q_right, SimpleGraph.Walk.drop_getVert]
    rw [hleft_vert, hright_vert]
    refine ⟨fun ⟨hin_l, _⟩ ↦ ?_, fun hnot_col ↦ ?_⟩
    · rcases directed_chain_or_collider_between hp.2.2 (j - i) i j rfl (by omega) hij (by omega)
        hin_l with htr | hanc
      exacts [(hD.not_transGen_self (p.getVert i) (hxeq ▸ htr)).elim, hanc]
    · by_cases hin_l : D.Adj (p.getVert (i - 1)) (p.getVert i)
      · have hnon := (hp.2.2 (j - 1) (by omega)).2
        rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at hnon
        exact hxeq ▸ hnon fun hc ↦ hnot_col ⟨hin_l, hxeq ▸ hc.2⟩
      · have hnon := (hp.2.2 (i - 1) (by omega)).2
        rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hnon
        exact hnon fun hc ↦ hin_l hc.1

/-- **Loop erasure of active walks**: in an acyclic digraph $D$, an active walk given $C$ from $A$
to $B$ exists if and only if an active trail given $C$ from $A$ to $B$ exists. -/
theorem IsAcyclic.exists_isActiveWalk_iff_exists_isActiveTrail {D : Digraph V} (hD : D.IsAcyclic)
    {A B C : Set V} :
    (∃ a ∈ A, ∃ b ∈ B, ∃ p : D.toSimpleGraphInclusive.Walk a b, D.IsActiveWalk C p) ↔
      (∃ a ∈ A, ∃ b ∈ B, ∃ p : D.toSimpleGraphInclusive.Walk a b, D.IsActiveTrail C p) :=
  ⟨fun ⟨a, ha, b, hb, p, hp⟩ ↦
    let ⟨q, hq⟩ := hD.exists_isActiveTrail_of_isActiveWalk (p := p) hp; ⟨a, ha, b, hb, q, hq⟩,
    fun ⟨a, ha, b, hb, p, hp⟩ ↦ ⟨a, ha, b, hb, p, hp.1⟩⟩

/-- In an acyclic digraph $D$, $A$ and $B$ are d-separated given $C$ if and only if no active walk
given $C$ connects $A$ to $B$. -/
theorem IsAcyclic.dSeparated_iff_forall_not_isActiveWalk {D : Digraph V} (hD : D.IsAcyclic)
    {A B C : Set V} :
    D.DSeparated A B C ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B →
      ∀ p : D.toSimpleGraphInclusive.Walk a b, ¬ D.IsActiveWalk C p :=
  ⟨fun h _ ha _ hb p hp ↦
    let ⟨q, hq⟩ := hD.exists_isActiveTrail_of_isActiveWalk (p := p) hp; h ha hb q hq,
    fun h _ ha _ hb p hp ↦ h ha hb p hp.1⟩
end ActiveWalksAndDSeparation
/-! ### 3. Lauritzen–Dawid–Larsen–Leimer Theorem and Compositional Graphoid Structure -/
section LDLLAndGraphoid
variable {V : Type*}
private def IsForwardWalk (D : Digraph V) {u v : V} (δ : D.toSimpleGraphInclusive.Walk u v) :
    Prop := ∀ k < δ.length, D.Adj (δ.getVert k) (δ.getVert (k + 1))

private def HasCAvoidingForwardTo (D : Digraph V) (C S : Set V) (u : V) : Prop :=
  ∃ s ∈ S, ∃ δ : D.toSimpleGraphInclusive.Walk u s, D.IsForwardWalk δ ∧ ∀ x ∈ δ.support, x ∉ C

private lemma isForwardWalk_nil (D : Digraph V) (u : V) : D.IsForwardWalk (.nil (u := u)) :=
  fun _ hk ↦ (Nat.not_lt_zero _ hk).elim

private lemma IsAcyclic.isForwardWalk_cons {D : Digraph V} (hD : D.IsAcyclic) {u v w : V}
    (huv : D.Adj u v) {δ : D.toSimpleGraphInclusive.Walk v w} (hδ : D.IsForwardWalk δ) :
    D.IsForwardWalk (.cons (hD.adj_toSimpleGraphInclusive huv) δ) := by
  intro k hk; rw [SimpleGraph.Walk.length_cons] at hk
  cases k with
  | zero => simpa using huv
  | succ k' => exact hδ k' (by omega)

private lemma IsAcyclic.hasCAvoidingForwardTo_step {D : Digraph V} (hD : D.IsAcyclic)
    {C S : Set V} {x y : V} (hxC : x ∉ C) (hxy : D.Adj x y)
    (hy : D.HasCAvoidingForwardTo C S y) : D.HasCAvoidingForwardTo C S x := by
  obtain ⟨s, hs, δ, hδ, hnoC⟩ := hy
  refine ⟨s, hs, .cons (hD.adj_toSimpleGraphInclusive hxy) δ, hD.isForwardWalk_cons hxy hδ,
    fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
  exact hz.elim (fun h ↦ h ▸ hxC) (hnoC z)

private lemma IsAcyclic.isInteriorActive_of_isForwardWalk {D : Digraph V} (hD : D.IsAcyclic)
    {C : Set V} {u v : V} {δ : D.toSimpleGraphInclusive.Walk u v} (hδ : D.IsForwardWalk δ)
    (hnoC : ∀ x ∈ δ.support, x ∉ C) : D.IsInteriorActive C δ :=
  fun k hk ↦ ⟨fun hc ↦ (hD.isOriented.not_adj_symm (hδ (k + 1) hk) hc.2).elim,
    fun _ ↦ hnoC _ (SimpleGraph.Walk.getVert_mem_support _ _)⟩

private lemma IsAcyclic.mem_ancestralClosure_trichotomy {D : Digraph V} (hD : D.IsAcyclic)
    {A B C : Set V} {u : V} (hu : u ∈ D.ancestralClosure (A ∪ B ∪ C)) :
    u ∈ D.ancestralClosure C ∨
      D.HasCAvoidingForwardTo C A u ∨ D.HasCAvoidingForwardTo C B u := by
  obtain ⟨t, htABC, hut⟩ := hu
  induction hut using ReflTransGen.head_induction_on with
  | refl =>
    by_cases htC : t ∈ C
    · exact .inl (D.subset_ancestralClosure C htC)
    rcases htABC with (htA | htB) | htC'
    exacts [.inr (.inl ⟨t, htA, .nil, isForwardWalk_nil D t, by simp [htC]⟩),
      .inr (.inr ⟨t, htB, .nil, isForwardWalk_nil D t, by simp [htC]⟩), (htC htC').elim]
  | @head x y hxy _ ih =>
    by_cases hxC : x ∈ C
    · exact .inl (D.subset_ancestralClosure C hxC)
    rcases ih with hyC | hyA | hyB
    exacts [.inl ((D.isAncestral_ancestralClosure C) hxy hyC),
      .inr (.inl (hD.hasCAvoidingForwardTo_step hxC hxy hyA)),
      .inr (.inr (hD.hasCAvoidingForwardTo_step hxC hxy hyB))]

private lemma activeWalk_right_mem_ancestralClosure {D : Digraph V} {A B C : Set V} {a b : V}
    (hb : b ∈ B) {γ : D.toSimpleGraphInclusive.Walk a b} (hγ : D.IsInteriorActive C γ) :
    ∀ d : ℕ, ∀ j : ℕ, γ.length - j = d → j < γ.length →
      D.Adj (γ.getVert j) (γ.getVert (j + 1)) →
      γ.getVert j ∈ D.ancestralClosure (A ∪ B ∪ C)
  | 0, j, hd, hj, _ => by omega
  | d + 1, j, hd, hj, hfwd => by
    have hancU := D.isAncestral_ancestralClosure (A ∪ B ∪ C)
    rcases eq_or_lt_of_le (by omega : j + 1 ≤ γ.length) with heq | hlt
    · have hbU : γ.getVert (j + 1) ∈ D.ancestralClosure (A ∪ B ∪ C) := by
        rw [heq, SimpleGraph.Walk.getVert_length]
        exact D.subset_ancestralClosure _ (Or.inl (Or.inr hb))
      exact hancU hfwd hbU
    · rcases (toSimpleGraphInclusive_adj_iff.mp (γ.adj_getVert_succ hlt)).2 with hnext | hbwd
      · exact hancU hfwd
          (activeWalk_right_mem_ancestralClosure hb hγ d (j + 1) (by omega) hlt hnext)
      · exact hancU hfwd (ancestralClosure_mono Set.subset_union_right ((hγ j hlt).1 ⟨hfwd, hbwd⟩))

private lemma activeWalk_getVert_mem_ancestralClosure {D : Digraph V} {A B C : Set V} {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) {γ : D.toSimpleGraphInclusive.Walk a b} (hγ : D.IsActiveWalk C γ)
    (i : ℕ) (hi : i ≤ γ.length) : γ.getVert i ∈ D.ancestralClosure (A ∪ B ∪ C) := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
  · simpa using D.subset_ancestralClosure (A ∪ B ∪ C) (Or.inl (Or.inl ha))
  rcases eq_or_lt_of_le hi with rfl | hilt
  · simpa using D.subset_ancestralClosure (A ∪ B ∪ C) (Or.inl (Or.inr hb))
  by_cases hright : D.Adj (γ.getVert i) (γ.getVert (i + 1))
  · exact activeWalk_right_mem_ancestralClosure hb hγ.2.2 (γ.length - i) i rfl hilt hright
  by_cases hleft : D.Adj (γ.getVert i) (γ.getVert (i - 1))
  · have hrev_adj :
        D.Adj (γ.reverse.getVert (γ.length - i)) (γ.reverse.getVert (γ.length - i + 1)) := by
      rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
        Nat.sub_sub_self hi, show γ.length - (γ.length - i + 1) = i - 1 by omega]
      exact hleft
    have hmem := activeWalk_right_mem_ancestralClosure (A := B) (B := A) (C := C) ha
      hγ.reverse.2.2 i (γ.length - i) (by rw [SimpleGraph.Walk.length_reverse]; omega)
      (by rw [SimpleGraph.Walk.length_reverse]; omega) hrev_adj
    rw [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self hi] at hmem
    refine ancestralClosure_mono (fun x hx ↦ ?_) hmem
    rcases hx with (hxB | hxA) | hxC
    exacts [Or.inl (Or.inr hxB), Or.inl (Or.inl hxA), Or.inr hxC]
  have hi1 : i - 1 + 1 = i := by omega
  have hin_l : D.Adj (γ.getVert (i - 1)) (γ.getVert i) := by
    have hadj := (toSimpleGraphInclusive_adj_iff.mp (γ.adj_getVert_succ (i := i - 1) (by omega))).2
    rw [hi1] at hadj; exact hadj.resolve_right hleft
  have hin_r : D.Adj (γ.getVert (i + 1)) (γ.getVert i) :=
    ((toSimpleGraphInclusive_adj_iff.mp (γ.adj_getVert_succ hilt)).2).resolve_left hright
  have hcol := (hγ.2.2 (i - 1) (by omega)).1
  rw [hi1, show i - 1 + 2 = i + 1 by omega] at hcol
  exact ancestralClosure_mono Set.subset_union_right (hcol ⟨hin_l, hin_r⟩)

private lemma IsAcyclic.exists_moralWalk_avoiding_of_isActiveTrail {D : Digraph V}
    (hD : D.IsAcyclic) {A B C : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    {γ : D.toSimpleGraphInclusive.Walk a b} (hγ : D.IsActiveTrail C γ) :
    let U := D.ancestralClosure (A ∪ B ∪ C)
    ∃ (haU : a ∈ U) (hbU : b ∈ U) (w : (D.induce U).moralGraph.Walk ⟨a, haU⟩ ⟨b, hbU⟩),
      ∀ u ∈ w.support, u.val ∉ C := by
  intro U
  have hvertU : ∀ i ≤ γ.length, γ.getVert i ∈ U :=
    activeWalk_getVert_mem_ancestralClosure ha hb hγ.1
  let uVert : (i : ℕ) → i ≤ γ.length → U := fun i hi ↦ ⟨γ.getVert i, hvertU i hi⟩
  have hrec : ∀ d : ℕ, ∀ i : ℕ, (hi : i ≤ γ.length) → γ.length - i = d → γ.getVert i ∉ C →
      ∃ w : (D.induce U).moralGraph.Walk (uVert i hi) (uVert γ.length le_rfl),
        ∀ u ∈ w.support, u.val ∉ C := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi hd hiC
      rcases eq_or_lt_of_le hi with rfl | hilt
      · exact ⟨.nil, by simp [uVert, hγ.1.2.1]⟩
      by_cases hi1C : γ.getVert (i + 1) ∈ C
      · have hilt2 : i + 1 < γ.length := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hilt) with heq | hlt2
          · change i + 1 = γ.length at heq
            rw [heq, SimpleGraph.Walk.getVert_length] at hi1C; exact (hγ.1.2.1 hi1C).elim
          · exact hlt2
        have hcol : D.Adj (γ.getVert i) (γ.getVert (i + 1)) ∧
            D.Adj (γ.getVert (i + 2)) (γ.getVert (i + 1)) := by
          by_contra hnot; exact ((hγ.1.2.2 i hilt2).2 hnot) hi1C
        have hne2 : uVert i hi ≠ uVert (i + 2) (Nat.succ_le_of_lt hilt2) := fun heq ↦ by
          have hinj := hγ.2.getVert_injOn (Set.mem_Iic.mpr hi)
            (Set.mem_Iic.mpr (Nat.succ_le_of_lt hilt2)) (congrArg Subtype.val heq)
          omega
        have hmadj : (D.induce U).moralGraph.Adj (uVert i hi)
            (uVert (i + 2) (Nat.succ_le_of_lt hilt2)) :=
          moralGraph_induce_adj_iff.mpr
            ⟨hne2, .inr (.inr ⟨uVert (i + 1) (le_of_lt hilt2), hcol.1, hcol.2⟩)⟩
        have hi2C : γ.getVert (i + 2) ∉ C := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hilt2) with heq2 | hilt3
          · change i + 2 = γ.length at heq2
            rw [heq2, SimpleGraph.Walk.getVert_length]; exact hγ.1.2.1
          · exact (hγ.1.2.2 (i + 1) hilt3).2 fun hc ↦ hD.isOriented.not_adj_symm hcol.2 hc.1
        obtain ⟨w', hw'⟩ := ih (γ.length - (i + 2)) (by omega) (i + 2)
          (Nat.succ_le_of_lt hilt2) rfl hi2C
        exact ⟨.cons hmadj w', fun u hu ↦ by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
          exact hu.elim (fun h ↦ h ▸ hiC) (hw' u)⟩
      · have hsadj := toSimpleGraphInclusive_adj_iff.mp (γ.adj_getVert_succ hilt)
        have hmadj : (D.induce U).moralGraph.Adj (uVert i hi)
            (uVert (i + 1) (Nat.succ_le_of_lt hilt)) :=
          moralGraph_induce_adj_iff.mpr ⟨fun heq ↦ hsadj.1 (congrArg Subtype.val heq),
            hsadj.2.elim .inl (fun h ↦ .inr (.inl h))⟩
        obtain ⟨w', hw'⟩ := ih (γ.length - (i + 1)) (by omega) (i + 1)
          (Nat.succ_le_of_lt hilt) rfl hi1C
        exact ⟨.cons hmadj w', fun u hu ↦ by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
          exact hu.elim (fun h ↦ h ▸ hiC) (hw' u)⟩
  obtain ⟨w, hw⟩ := hrec γ.length 0 (Nat.zero_le _) (Nat.sub_zero _) (by simpa using hγ.1.1)
  exact ⟨D.subset_ancestralClosure _ (Or.inl (Or.inl ha)),
    D.subset_ancestralClosure _ (Or.inl (Or.inr hb)),
    w.copy (Subtype.ext γ.getVert_zero) (Subtype.ext γ.getVert_length),
    fun u hu ↦ hw u (by simpa using hu)⟩

private noncomputable def expandMoralStep {D : Digraph V} (hD : D.IsAcyclic) {U : Set V}
    {x y : U} (hxy : (D.induce U).moralGraph.Adj x y) :
    D.toSimpleGraphInclusive.Walk x.val y.val := by
  classical
  exact if hskel : D.Adj x.val y.val ∨ D.Adj y.val x.val then
    .cons (toSimpleGraphInclusive_adj_iff.mpr
      ⟨fun h ↦ (moralGraph_induce_adj_iff.mp hxy).1 (Subtype.ext h), hskel⟩) .nil
  else
    have hex : ∃ w : U, D.Adj x.val w.val ∧ D.Adj y.val w.val :=
      ((moralGraph_induce_adj_iff.mp hxy).2.resolve_left (fun h ↦ hskel (.inl h))).resolve_left
        (fun h ↦ hskel (.inr h))
    have hz := Classical.choose_spec hex
    .cons (hD.adj_toSimpleGraphInclusive hz.1)
      (.cons (hD.adj_toSimpleGraphInclusive hz.2).symm .nil)

private lemma isInteriorActive_expandMoralStep {D : Digraph V} (hD : D.IsAcyclic) {U C : Set V}
    {x y : U} (hxy : (D.induce U).moralGraph.Adj x y)
    (hspouse : ∀ z : U, D.Adj x.val z.val → D.Adj y.val z.val → z.val ∈ D.ancestralClosure C) :
    D.IsInteriorActive C (expandMoralStep hD hxy) := by
  classical
  dsimp only [expandMoralStep]; split_ifs with hskel
  · intro k hk; simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hk; omega
  · set hex : ∃ w : U, D.Adj x.val w.val ∧ D.Adj y.val w.val :=
      ((moralGraph_induce_adj_iff.mp hxy).2.resolve_left (fun h ↦ hskel (.inl h))).resolve_left
        (fun h ↦ hskel (.inr h))
    have hz := Classical.choose_spec hex
    intro k hk; simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
    exact ⟨fun _ ↦ hspouse (Classical.choose hex) hz.1 hz.2, fun hnot ↦ (hnot hz).elim⟩

private lemma exists_expanded_middle_walk {D : Digraph V} (hD : D.IsAcyclic) {U C : Set V}
    {a b : U} (w : (D.induce U).moralGraph.Walk a b) :
    ∀ d : ℕ, ∀ q p : ℕ, p - q = d → q ≤ p → p ≤ w.length →
      (∀ j, q < j → j < p → (w.getVert j).val ∈ D.ancestralClosure C ∧ (w.getVert j).val ∉ C) →
      (∀ j, q ≤ j → j < p → ∀ z : U,
        D.Adj (w.getVert j).val z.val → D.Adj (w.getVert (j + 1)).val z.val →
          z.val ∈ D.ancestralClosure C) →
      ∃ μ : D.toSimpleGraphInclusive.Walk (w.getVert q).val (w.getVert p).val,
        D.IsInteriorActive C μ
  | 0, q, p, hd, hqp, _, _, _ => by
    obtain rfl : q = p := by omega
    exact ⟨.nil, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | d + 1, q, p, hd, hqp, hpr, hinter, hspouse => by
    have hqlt : q < p := by omega
    have hadj := w.adj_getVert_succ (lt_of_lt_of_le hqlt hpr)
    let step := expandMoralStep hD hadj
    have hstep : D.IsInteriorActive C step :=
      isInteriorActive_expandMoralStep hD hadj (hspouse q le_rfl hqlt)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hqlt) with heq | hq1lt
    · exact ⟨step.copy rfl (congrArg (fun k ↦ (w.getVert k).val) heq), hstep.copy rfl _⟩
    · obtain ⟨μ', hμ'⟩ := exists_expanded_middle_walk hD w d (q + 1) p (by omega)
        (le_of_lt hq1lt) hpr (fun j hj₁ hj₂ ↦ hinter j (by omega) hj₂)
        (fun j hj₁ hj₂ ↦ hspouse j (by omega) hj₂)
      have hjunc := hinter (q + 1) (Nat.lt_succ_self q) hq1lt
      exact ⟨step.append μ',
        isInteriorActive_append hstep hμ' fun _ _ ↦ ⟨fun _ ↦ hjunc.1, fun _ ↦ hjunc.2⟩⟩

private lemma hasCAvoidingForwardTo_of_eq {D : Digraph V} {C S : Set V} {u s : V} (hu : u = s)
    (hs : s ∈ S) (hnoC : s ∉ C) : D.HasCAvoidingForwardTo C S u :=
  ⟨s, hs, SimpleGraph.Walk.nil.copy hu.symm rfl,
    fun _ hk ↦ by
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at hk; omega,
    fun x hx ↦ by
      simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
        List.mem_singleton] at hx; exact hx ▸ hnoC⟩

/-- **Lauritzen–Dawid–Larsen–Leimer ancestral-moral equivalence**: in any acyclic digraph $D$,
vertex subsets $A$ and $B$ are d-separated given $C$ if and only if $C$ separates $A$ from $B$ in
the moral graph $(D[\mathrm{an}_D(A \cup B \cup C)])^{\mathrm{m}}$. -/
theorem IsAcyclic.dSeparated_iff_separates_moralGraph_induce_ancestralClosure {D : Digraph V}
    (hD : D.IsAcyclic) (A B C : Set V) :
    D.DSeparated A B C ↔
      (D.induce (D.ancestralClosure (A ∪ B ∪ C))).moralGraph.SetSeparates
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) := by
  let U : Set V := D.ancestralClosure (A ∪ B ∪ C)
  constructor
  · intro hDSep; rw [SimpleGraph.setSeparates_iff]; intro a ha b hb w
    by_contra hnoC; push Not at hnoC
    have hw_notC : ∀ i ≤ w.length, (w.getVert i).val ∉ C :=
      fun i _ ↦ hnoC (w.getVert i) (w.getVert_mem_support i)
    classical
    have hexB : ∃ i : ℕ, i ≤ w.length ∧ D.HasCAvoidingForwardTo C B (w.getVert i).val :=
      ⟨w.length, le_rfl, hasCAvoidingForwardTo_of_eq (congrArg Subtype.val w.getVert_length) hb
        (hnoC b w.end_mem_support)⟩
    let p := Nat.find hexB
    have hp_spec := Nat.find_spec hexB
    have hp_le : p ≤ w.length := hp_spec.1
    have hp_min : ∀ j < p, ¬ D.HasCAvoidingForwardTo C B (w.getVert j).val :=
      fun j hj hB ↦ Nat.find_min hexB hj ⟨le_trans (le_of_lt hj) hp_le, hB⟩
    have hexA : ∃ k : ℕ, k ≤ p ∧ D.HasCAvoidingForwardTo C A (w.getVert (p - k)).val :=
      ⟨p, le_rfl, hasCAvoidingForwardTo_of_eq
        (by rw [Nat.sub_self]; exact congrArg Subtype.val w.getVert_zero) ha
        (hnoC a w.start_mem_support)⟩
    let k₀ := Nat.find hexA
    have hk₀_spec := Nat.find_spec hexA
    let q := p - k₀
    have hq_le : q ≤ p := Nat.sub_le p k₀
    have hq_max : ∀ j, q < j → j ≤ p → ¬ D.HasCAvoidingForwardTo C A (w.getVert j).val :=
      fun j hjq hjp hA ↦ Nat.find_min hexA (by omega : p - j < k₀)
        ⟨Nat.sub_le p j, by simpa [Nat.sub_sub_self hjp] using hA⟩
    have hinter : ∀ j, q < j → j < p →
        (w.getVert j).val ∈ D.ancestralClosure C ∧ (w.getVert j).val ∉ C := fun j hjq hjp ↦
      ⟨(hD.mem_ancestralClosure_trichotomy (w.getVert j).property).elim id
        (fun h ↦ h.elim (fun hA ↦ (hq_max j hjq (le_of_lt hjp) hA).elim)
          (fun hB ↦ (hp_min j hjp hB).elim)), hw_notC j (le_trans (le_of_lt hjp) hp_le)⟩
    have hspouse : ∀ j, q ≤ j → j < p → ∀ z : U,
        D.Adj (w.getVert j).val z.val → D.Adj (w.getVert (j + 1)).val z.val →
          z.val ∈ D.ancestralClosure C := fun j hjq hjp z hjz hj1z ↦
      (hD.mem_ancestralClosure_trichotomy z.property).elim id fun h ↦ h.elim
        (fun hA ↦ (hq_max (j + 1) (by omega) (by omega)
          (hD.hasCAvoidingForwardTo_step (hw_notC (j + 1) (by omega)) hj1z hA)).elim)
        (fun hB ↦ (hp_min j hjp
          (hD.hasCAvoidingForwardTo_step (hw_notC j (by omega)) hjz hB)).elim)
    obtain ⟨μ, hμ⟩ := exists_expanded_middle_walk (C := C) hD w (p - q) q p rfl hq_le hp_le
      hinter hspouse
    obtain ⟨a', ha', δA, hδA_fwd, hδA_noC⟩ := hk₀_spec.2
    obtain ⟨b', hb', δB, hδB_fwd, hδB_noC⟩ := hp_spec.2
    have hleft_int : D.IsInteriorActive C (δA.reverse.append μ) := by
      refine isInteriorActive_append (hD.isInteriorActive_of_isForwardWalk hδA_fwd hδA_noC).reverse
        hμ fun hposA _ ↦ ?_
      rw [SimpleGraph.Walk.length_reverse] at hposA
      have hstepA : D.Adj (w.getVert q).val (δA.getVert 1) := by simpa using hδA_fwd 0 hposA
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.getVert_reverse,
        show δA.length - (δA.length - 1) = 1 by omega]
      exact ⟨fun hc ↦ (hD.isOriented.not_adj_symm hstepA hc.1).elim,
        fun _ ↦ hw_notC q (le_trans hq_le hp_le)⟩
    have hfull_int : D.IsInteriorActive C ((δA.reverse.append μ).append δB) := by
      refine isInteriorActive_append hleft_int
        (hD.isInteriorActive_of_isForwardWalk hδB_fwd hδB_noC) fun _ hposB ↦ ?_
      have hstepB : D.Adj (w.getVert p).val (δB.getVert 1) := by simpa using hδB_fwd 0 hposB
      exact ⟨fun hc ↦ (hD.isOriented.not_adj_symm hstepB hc.2).elim, fun _ ↦ hw_notC p hp_le⟩
    exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hDSep ha' hb' _
      ⟨hδA_noC a' δA.end_mem_support, hδB_noC b' δB.end_mem_support, hfull_int⟩
  · intro hsep a ha b hb γ hγ
    obtain ⟨haU, hbU, w, hw⟩ := hD.exists_moralWalk_avoiding_of_isActiveTrail ha hb hγ
    obtain ⟨u, huw, huC⟩ := SimpleGraph.setSeparates_iff.mp hsep ha hb w
    exact hw u huw huC

private lemma exists_cAvoidingForward_of_mem_ancestralClosure {D : Digraph V} (hD : D.IsAcyclic)
    {C E : Set V} {v : V} (hvE : v ∈ D.ancestralClosure E) (hvC : v ∉ D.ancestralClosure C) :
    D.HasCAvoidingForwardTo C E v := by
  obtain ⟨e, heE, hve⟩ := hvE
  induction hve using ReflTransGen.head_induction_on with
  | refl =>
    have heC : e ∉ C := fun h ↦ hvC (D.subset_ancestralClosure C h)
    exact ⟨e, heE, .nil, isForwardWalk_nil D e, by simp [heC]⟩
  | @head x y hxy _ ih =>
    exact hD.hasCAvoidingForwardTo_step (fun h ↦ hvC (D.subset_ancestralClosure C h)) hxy
      (ih fun hy ↦ hvC ((D.isAncestral_ancestralClosure C) hxy hy))

private lemma IsAcyclic.dSeparated_weak_union {D : Digraph V} (hD : D.IsAcyclic)
    {A B E C : Set V} (h : D.DSeparated A (B ∪ E) C) : D.DSeparated A B (C ∪ E) := by
  intro a ha b hb γ hγ
  by_cases hcolC : ∀ k : ℕ, k + 1 < γ.length →
      D.Adj (γ.getVert k) (γ.getVert (k + 1)) ∧ D.Adj (γ.getVert (k + 2)) (γ.getVert (k + 1)) →
        γ.getVert (k + 1) ∈ D.ancestralClosure C
  · refine h ha (.inl hb) γ ⟨⟨fun hC ↦ hγ.1.1 (.inl hC), fun hC ↦ hγ.1.2.1 (.inl hC), ?_⟩, hγ.2⟩
    exact fun k hk ↦ ⟨hcolC k hk, fun hnc hC ↦ (hγ.1.2.2 k hk).2 hnc (.inl hC)⟩
  · push Not at hcolC; classical
    let k₀ := Nat.find hcolC
    obtain ⟨hk₀_lt, hk₀_col, hk₀_notC⟩ := Nat.find_spec hcolC
    have hk₀_min : ∀ k < k₀, k + 1 < γ.length →
        D.Adj (γ.getVert k) (γ.getVert (k + 1)) ∧
          D.Adj (γ.getVert (k + 2)) (γ.getVert (k + 1)) →
        γ.getVert (k + 1) ∈ D.ancestralClosure C := by
      intro k hk hlt hcol; by_contra hnot; exact Nat.find_min hcolC hk ⟨hlt, hcol, hnot⟩
    let r := k₀ + 1
    have hr_ce : γ.getVert r ∈ D.ancestralClosure (C ∪ E) := (hγ.1.2.2 k₀ hk₀_lt).1 hk₀_col
    rw [ancestralClosure_union] at hr_ce
    obtain ⟨e, heE, δ, hδ_fwd, hδ_noC⟩ :=
      exists_cAvoidingForward_of_mem_ancestralClosure hD (hr_ce.resolve_left hk₀_notC) hk₀_notC
    have hpref_int : D.IsInteriorActive C (γ.take r) := by
      intro k hk
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (le_of_lt hk₀_lt)] at hk
      have hkp : k + 1 < γ.length := lt_trans hk hk₀_lt
      simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ r),
        Nat.min_eq_right (by omega : k + 1 ≤ r), Nat.min_eq_right (by omega : k + 2 ≤ r)]
      exact ⟨hk₀_min k (by omega) hkp, fun hnc hC ↦ (hγ.1.2.2 k hkp).2 hnc (.inl hC)⟩
    have hfull_int : D.IsInteriorActive C ((γ.take r).append δ) := by
      refine isInteriorActive_append hpref_int
        (hD.isInteriorActive_of_isForwardWalk hδ_fwd hδ_noC) fun _ hposδ ↦ ?_
      have hstep : D.Adj (γ.getVert r) (δ.getVert 1) := by simpa using hδ_fwd 0 hposδ
      exact ⟨fun hc ↦ (hD.isOriented.not_adj_symm hstep hc.2).elim,
        fun _ ↦ hδ_noC (γ.getVert r) δ.start_mem_support⟩
    exact hD.dSeparated_iff_forall_not_isActiveWalk.mp h ha (.inr heE) _
      ⟨fun hC ↦ hγ.1.1 (.inl hC), hδ_noC e δ.end_mem_support, hfull_int⟩

private lemma exists_first_prefix_sdiff {D : Digraph V} {C S : Set V} {a x : V}
    {γ : D.toSimpleGraphInclusive.Walk a x} (hγ : D.IsActiveTrail C γ) (hxS : x ∈ S) :
    ∃ k : ℕ, k ≤ γ.length ∧ γ.getVert k ∈ S \ C ∧
      D.IsActiveTrail C (γ.take k) ∧ ∀ i < k, γ.getVert i ∉ S \ C := by
  classical
  have hex : ∃ k : ℕ, k ≤ γ.length ∧ γ.getVert k ∈ S \ C :=
    ⟨γ.length, le_rfl, γ.getVert_length.symm ▸ ⟨hxS, hγ.1.2.1⟩⟩
  let k := Nat.find hex
  obtain ⟨hkle, hkSC⟩ := Nat.find_spec hex
  exact ⟨k, hkle, hkSC, ⟨⟨hγ.1.1, hkSC.2, IsInteriorActive.take hγ.1.2.2 k⟩, hγ.2.take k⟩,
    fun i hi hmem ↦ Nat.find_min hex hi ⟨le_trans (le_of_lt hi) hkle, hmem⟩⟩

private lemma isActiveTrail_take_of_min_notMem {D : Digraph V} {C T C' : Set V} {a x : V}
    {γ : D.toSimpleGraphInclusive.Walk a x} (hγ : D.IsActiveTrail C γ) {k : ℕ}
    (hkle : k ≤ γ.length) (hqk : D.IsActiveTrail C (γ.take k)) (hkT : γ.getVert k ∉ T)
    (hminT : ∀ i < k, γ.getVert i ∉ T \ C) (hCC' : C ⊆ C') (hC'CT : C' ⊆ C ∪ T) :
    D.IsActiveTrail C' (γ.take k) := by
  have haT : a ∉ T := by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simpa using hkT
    · exact fun hT ↦ hminT 0 hkpos ⟨by simpa using hT, by simpa using hγ.1.1⟩
  refine ⟨⟨fun ha ↦ (hC'CT ha).elim hqk.1.1 haT, fun hu ↦ (hC'CT hu).elim hqk.1.2.1 hkT, ?_⟩,
    hqk.2⟩
  intro j hj
  refine ⟨fun hcol ↦ ancestralClosure_mono hCC' ((hqk.1.2.2 j hj).1 hcol), fun hnc hmem ↦ ?_⟩
  have hnotC : (γ.take k).getVert (j + 1) ∉ C := (hqk.1.2.2 j hj).2 hnc
  refine (hC'CT hmem).elim hnotC fun hjT ↦ ?_
  rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hkle] at hj
  rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (le_of_lt hj)] at hjT hnotC
  exact hminT (j + 1) hj ⟨hjT, hnotC⟩

/-- **Compositional graphoid structure of d-separation**: on every acyclic digraph $D$, the
d-separation relation `D.DSeparated` is a compositional graphoid on $V$. -/
theorem IsAcyclic.isCompositionalGraphoid_dSeparated {D : Digraph V} (hD : D.IsAcyclic) :
    ProbabilityTheory.IsCompositionalGraphoid D.DSeparated := by
  rw [ProbabilityTheory.isCompositionalGraphoid_iff, ProbabilityTheory.isGraphoid_iff,
    ProbabilityTheory.isSemiGraphoid_iff]
  refine ⟨⟨⟨D.dSeparated_empty_right, fun _ _ _ h ↦ h.symm,
    fun _ _ _ _ h ↦ h.mono_right Set.subset_union_left,
    fun _ _ _ _ h ↦ hD.dSeparated_weak_union h, ?_⟩, ?_⟩,
    fun _ _ _ _ hAB hAE _ ha _ hbE p hp ↦ hbE.elim (fun hb ↦ hAB ha hb p hp)
      (fun he ↦ hAE ha he p hp)⟩
  · intro A B E C hAB hAE a ha x hx γ hγ
    obtain ⟨k, hkle, ⟨hxBE, _⟩, hqk, hmin⟩ := exists_first_prefix_sdiff hγ hx
    rcases hxBE with hxB | hxE
    · exact hAB ha hxB (γ.take k) hqk
    · by_cases hxB' : γ.getVert k ∈ B
      · exact hAB ha hxB' (γ.take k) hqk
      exact hAE ha hxE (γ.take k)
        (isActiveTrail_take_of_min_notMem hγ hkle hqk hxB'
          (fun i hi ⟨hiB, hiC⟩ ↦ hmin i hi ⟨.inl hiB, hiC⟩) Set.subset_union_right
          (fun _ hz ↦ hz.symm))
  · intro A B E C hBE hAB hAE a ha x hx γ hγ
    obtain ⟨k, hkle, ⟨hxBE, _⟩, hqk, hmin⟩ := exists_first_prefix_sdiff hγ hx
    rcases hxBE with hxB | hxE
    · exact hAB ha hxB (γ.take k)
        (isActiveTrail_take_of_min_notMem hγ hkle hqk (Set.disjoint_left.mp hBE hxB)
          (fun i hi ⟨hiE, hiC⟩ ↦ hmin i hi ⟨.inr hiE, hiC⟩) Set.subset_union_left Set.Subset.rfl)
    · exact hAE ha hxE (γ.take k)
        (isActiveTrail_take_of_min_notMem hγ hkle hqk (Set.disjoint_right.mp hBE hxE)
          (fun i hi ⟨hiB, hiC⟩ ↦ hmin i hi ⟨.inl hiB, hiC⟩) Set.subset_union_left Set.Subset.rfl)

/-- On every acyclic digraph $D$, d-separation forms a graphoid on $V$. -/
theorem IsAcyclic.isGraphoid_dSeparated {D : Digraph V} (hD : D.IsAcyclic) :
    ProbabilityTheory.IsGraphoid D.DSeparated := hD.isCompositionalGraphoid_dSeparated.isGraphoid

/-- On every acyclic digraph $D$, d-separation forms a semi-graphoid on $V$. -/
theorem IsAcyclic.isSemiGraphoid_dSeparated {D : Digraph V} (hD : D.IsAcyclic) :
    ProbabilityTheory.IsSemiGraphoid D.DSeparated :=
  hD.isCompositionalGraphoid_dSeparated.isSemiGraphoid

/-- **Local directed separation property**: in any acyclic digraph $D$, every vertex $\{v\}$ is
d-separated from $\mathrm{nd}_D(v) \setminus \mathrm{pa}_D(v)$ given $\mathrm{pa}_D(v)$. -/
theorem IsAcyclic.dSeparated_singleton_nonDescendants {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    D.DSeparated {v} (D.nonDescendants v \ D.inNeighborSet v) (D.inNeighborSet v) := by
  rw [hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure]
  have hU_eq : D.ancestralClosure
      ({v} ∪ (D.nonDescendants v \ D.inNeighborSet v) ∪ D.inNeighborSet v) =
      insert v (D.nonDescendants v) := by
    rw [Set.union_assoc, Set.sdiff_union_of_subset (hD.inNeighborSet_subset_nonDescendants v),
      Set.singleton_union]
    exact isAncestral_iff_ancestralClosure_eq.mp (hD.isAncestral_insert_nonDescendants v)
  rw [hU_eq, SimpleGraph.setSeparates_iff]; intro a ha b hb w
  have ha_val : a.val = v := Set.mem_singleton_iff.mp ha
  cases w with
  | nil =>
    have hb_nd : a.val ∈ D.nonDescendants v := hb.1
    rw [ha_val] at hb_nd; exact (D.notMem_nonDescendants_self v hb_nd).elim
  | @cons _ u _ hadj w' =>
    have hsink := hD.isSink_induce_insert_nonDescendants v
    have hno_out : ∀ z : ↥(insert v (D.nonDescendants v)), ¬ D.Adj v z.val :=
      fun z hvz ↦ hsink.not_adj z (induce_adj.mpr hvz)
    rcases (moralGraph_induce_adj_iff.mp hadj).2 with hvu | huv | ⟨z, hvz, -⟩
    · rw [ha_val] at hvu; exact (hno_out u hvu).elim
    · rw [ha_val] at huv
      refine ⟨u, ?_, mem_inNeighborSet_iff.mpr huv⟩
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ w'.start_mem_support
    · rw [ha_val] at hvz; exact (hno_out z hvz).elim
end LDLLAndGraphoid
/-! ### 4. Nontrivial Finite Witnesses on `Fin 3` -/
section Witnesses
/-- The canonical 3-vertex collider digraph $0 \to 2 \leftarrow 1$ on `Fin 3`. -/
def colliderDigraph : Digraph (Fin 3) where Adj u v := (u = 0 ∨ u = 1) ∧ v = 2

/-- Definitional equality for `Digraph.colliderDigraph`. -/
lemma colliderDigraph_def :
    colliderDigraph = ⟨fun u v : Fin 3 ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩ := rfl

/-- Adjacency characterization of `Digraph.colliderDigraph`. -/
@[simp, grind =] theorem colliderDigraph_adj {u v : Fin 3} :
    colliderDigraph.Adj u v ↔ (u = 0 ∨ u = 1) ∧ v = 2 := .rfl

/-- `colliderDigraph` on `Fin 3` is acyclic. -/
theorem isAcyclic_colliderDigraph : colliderDigraph.IsAcyclic :=
  isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, by rintro u v ⟨rfl | rfl, rfl⟩ <;> decide⟩

/-- Nontrivial positive and negative witnesses for `IsAncestral` on `Fin 3`: `{0, 1}` is ancestral
in `colliderDigraph`, whereas `{2}` is not ancestral. -/
theorem isAncestral_and_not_isAncestral_colliderDigraph :
    colliderDigraph.IsAncestral ({0, 1} : Set (Fin 3)) ∧
      ¬ colliderDigraph.IsAncestral ({2} : Set (Fin 3)) := by
  refine ⟨by rintro u v ⟨_, rfl⟩ hv; simp at hv, fun h ↦ ?_⟩
  have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ⟨.inl rfl, rfl⟩ (Set.mem_singleton 2)
  simp at h0

/-- Nontrivial positive and negative witnesses for `IsImmorality` and moralization vs. skeleton on
`Fin 3`: $(0, 2, 1)$ is an immorality of `colliderDigraph`, whereas $0 \to 1 \to 2$ has no
immoralities and satisfies $D^{\mathrm{m}} = \mathrm{skel}(D)$. -/
theorem isImmorality_colliderDigraph_and_chain_moralGraph_eq :
    colliderDigraph.IsImmorality 0 2 1 ∧ ¬ colliderDigraph.IsImmorality 0 1 2 ∧
      colliderDigraph.moralGraph ≠ colliderDigraph.toSimpleGraphInclusive ∧
      ∃ D : Digraph (Fin 3), D ≠ ⊥ ∧ D.IsAcyclic ∧ D.moralGraph = D.toSimpleGraphInclusive := by
  have himm : colliderDigraph.IsImmorality 0 2 1 := by
    rw [isImmorality_iff]; simp only [colliderDigraph_adj]; decide
  have hnimm : ¬ colliderDigraph.IsImmorality 0 1 2 := by
    rw [isImmorality_iff]; simp only [colliderDigraph_adj]; decide
  refine ⟨himm, hnimm, ?_, ?_⟩
  · rw [ne_eq, moralGraph_eq_toSimpleGraphInclusive_iff, not_not]; exact ⟨0, 2, 1, himm⟩
  · let D : Digraph (Fin 3) := ⟨fun u v ↦ u.val + 1 = v.val⟩
    refine ⟨D, fun h ↦ ?_, isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩, ?_⟩
    · have hadj : D.Adj 0 1 := rfl; rw [h] at hadj; exact hadj
    · rw [moralGraph_eq_toSimpleGraphInclusive_iff]
      rintro ⟨u, w, v, hne, huw, hvw, -, -⟩
      exact hne (Fin.ext (by
        change u.val + 1 = w.val at huw; change v.val + 1 = w.val at hvw; omega))

/-- The two-edge skeleton trail $0 \to 2 \leftarrow 1$ in `colliderDigraph`. -/
def colliderTrail : colliderDigraph.toSimpleGraphInclusive.Walk 0 1 :=
  .cons ⟨by decide, .inl ⟨.inl rfl, rfl⟩⟩ (.cons ⟨by decide, .inr ⟨.inr rfl, rfl⟩⟩ .nil)

/-- Definitional equality for `Digraph.colliderTrail`. -/
lemma colliderTrail_def :
    colliderTrail =
      .cons ⟨by decide, .inl ⟨.inl rfl, rfl⟩⟩ (.cons ⟨by decide, .inr ⟨.inr rfl, rfl⟩⟩ .nil) := rfl

/-- Conditioning on `{2}` activates `colliderTrail`, whereas conditioning on `∅` blocks it. -/
theorem isActiveTrail_singleton_and_not_isActiveWalk_empty_colliderTrail :
    colliderDigraph.IsActiveTrail {2} colliderTrail ∧
      ¬ colliderDigraph.IsActiveWalk ∅ colliderTrail := by
  refine ⟨⟨⟨by simp, by simp, fun k hk ↦ ?_⟩, ?_⟩, fun h ↦ ?_⟩
  · change k + 1 < 2 at hk; obtain rfl : k = 0 := by omega
    exact ⟨fun _ ↦ ⟨2, Set.mem_singleton 2, .refl⟩,
      fun hnc ↦ (hnc ⟨⟨.inl rfl, rfl⟩, ⟨.inr rfl, rfl⟩⟩).elim⟩
  · rw [SimpleGraph.Walk.isPath_def]; change ([0, 2, 1] : List (Fin 3)).Nodup; decide
  · have hmem : (2 : Fin 3) ∈ colliderDigraph.ancestralClosure ∅ :=
      (h.2.2 0 (by decide)).1 ⟨⟨.inl rfl, rfl⟩, ⟨.inr rfl, rfl⟩⟩
    simp at hmem

/-- `{0}` and `{1}` are d-separated given `∅` in `colliderDigraph` (`0 → 2 ← 1`). -/
theorem dSeparated_colliderDigraph_empty :
    colliderDigraph.DSeparated ({0} : Set (Fin 3)) ({1} : Set (Fin 3)) ∅ := by
  rw [isAcyclic_colliderDigraph.dSeparated_iff_separates_moralGraph_induce_ancestralClosure]
  have hanc : colliderDigraph.ancestralClosure (({0} : Set (Fin 3)) ∪ {1} ∪ ∅) = {0, 1} := by
    have hset : (({0} : Set (Fin 3)) ∪ {1} ∪ ∅) = {0, 1} := by ext x; simp [or_comm]
    rw [hset]
    exact isAncestral_iff_ancestralClosure_eq.mp isAncestral_and_not_isAncestral_colliderDigraph.1
  rw [hanc, SimpleGraph.setSeparates_iff]; intro a ha b hb w
  cases w with
  | nil =>
    have ha0 : a.val = 0 := Set.mem_singleton_iff.mp ha
    have hb1 : a.val = 1 := Set.mem_singleton_iff.mp hb
    omega
  | @cons _ u _ hadj _ =>
    exfalso
    rcases (moralGraph_induce_adj_iff.mp hadj).2 with hau | hua | ⟨z, haz, -⟩
    · have hu_mem := u.property; simp [hau.2] at hu_mem
    · have ha_mem := a.property; simp [hua.2] at ha_mem
    · have hz_mem := z.property; simp [haz.2] at hz_mem

/-- Conditioning on `{2}` destroys d-separation of `{0}` and `{1}` in `colliderDigraph`. -/
theorem not_dSeparated_colliderDigraph_singleton :
    ¬ colliderDigraph.DSeparated ({0} : Set (Fin 3)) ({1} : Set (Fin 3)) {2} :=
  fun h ↦ h (Set.mem_singleton 0) (Set.mem_singleton 1) colliderTrail
    isActiveTrail_singleton_and_not_isActiveWalk_empty_colliderTrail.1
end Witnesses
end Digraph
