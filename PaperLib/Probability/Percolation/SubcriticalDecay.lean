module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.GraphPercolation

import PaperLib.Probability.Percolation.DisjointOccurrence
import PaperLib.Probability.Percolation.PhaseDichotomy

/-!
# The Simon–Lieb Inequality, Self-Avoiding Path Counting, and Subcritical Decay

Building on `PaperLib.Probability.Percolation.GraphPercolation`,
`PaperLib.Probability.Percolation.DisjointOccurrence`, and
`PaperLib.Combinatorics.Grid.IntLattice`, this module develops the Simon–Lieb cut inequality,
non-backtracking rooted simple-path bounds, subcritical exponential two-point decay, finite
susceptibility, and Hammersley's critical lower bound on bounded-degree graphs and $\mathbb{Z}^d$.

## Main declarations
- `SimpleGraph.bondTwoPoint_le_mul_tsum_induce`, `SimpleGraph.bondTwoPoint_le_mul_sum_induce`:
  the Simon–Lieb cut inequality on finite simple graphs.
- `SimpleGraph.RootedSimplePath`, `SimpleGraph.pathOpenEvent`,
  `SimpleGraph.finite_rootedSimplePath`, `SimpleGraph.bondMeasure_real_pathOpenEvent`,
  `SimpleGraph.natCard_rootedSimplePath_le`: rooted simple paths and branching bounds.
- `SimpleGraph.graphDistSphere`, `SimpleGraph.bondTwoPoint_le_exp_decay`,
  `SimpleGraph.bondSusceptibility_le_of_lt_one`, `SimpleGraph.bondTheta_eq_zero_of_lt_one`,
  `SimpleGraph.one_div_sub_one_le_bondCritProb`: subcritical decay and Hammersley's lower bound.
- `SimpleGraph.intLatticeGraph_one_bondCritProb`,
  `SimpleGraph.one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb`,
  `SimpleGraph.intLatticeGraph_bondSusceptibility_le_of_lt`: lattice bounds.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Open-path events and the Simon–Lieb cut inequality -/

section SimonLieb

/-- Event $\mathcal{O}(w) \subseteq (\mathrm{edgeSet}\;G \to \mathrm{Bool})$ that every edge
traversed by a walk $w : G.\mathrm{Walk}\;u\;v$ is open. -/
def pathOpenEvent {V : Type*} (G : SimpleGraph V) {u v : V} (w : G.Walk u v) :
    Set (G.edgeSet → Bool) :=
  {ω | ∀ e ∈ w.edges, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true}

/-- Definitional expansion of `pathOpenEvent`. -/
theorem pathOpenEvent_def {V : Type*} (G : SimpleGraph V) {u v : V} (w : G.Walk u v) :
    G.pathOpenEvent w = {ω | ∀ e ∈ w.edges, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true} := rfl

/-- Membership characterization of the open-walk event `G.pathOpenEvent w`. -/
@[simp, grind =] theorem mem_pathOpenEvent {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} {ω : G.edgeSet → Bool} :
    ω ∈ G.pathOpenEvent w ↔ ∀ e ∈ w.edges, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true := Iff.rfl

/-- The empty walk `Walk.nil` is open in every edge configuration. -/
@[simp] theorem pathOpenEvent_nil {V : Type*} (G : SimpleGraph V) (u : V) :
    G.pathOpenEvent (Walk.nil : G.Walk u u) = Set.univ := by ext; simp

/-- Every `pathOpenEvent` is an increasing (upper-set) event on `G.edgeSet → Bool`. -/
theorem isUpperSet_pathOpenEvent {V : Type*} (G : SimpleGraph V) {u v : V} (w : G.Walk u v) :
    IsUpperSet (G.pathOpenEvent w) :=
  fun _ _ hle hω e he ↦ let ⟨heG, htrue⟩ := hω e he; ⟨heG, Bool.le_iff_imp.mp (hle _) htrue⟩

private lemma bondOpenGraph_reachable_of_pathOpenEvent {V : Type*} {G : SimpleGraph V}
    {ω : G.edgeSet → Bool} {u v : V} (w : G.Walk u v) (hω : ω ∈ G.pathOpenEvent w) :
    (G.bondOpenGraph ω).Reachable u v :=
  ⟨w.transfer (G.bondOpenGraph ω) fun e he ↦ (G.bondOpenGraph_edgeSet ω).symm ▸ hω e he⟩

private lemma pathOpenEvent_of_bondOpenGraph_walk {V : Type*} {G : SimpleGraph V}
    {ω : G.edgeSet → Bool} {u v : V} (w : (G.bondOpenGraph ω).Walk u v) :
    ω ∈ G.pathOpenEvent (w.mapLe (G.bondOpenGraph_le ω)) := fun _ he ↦ by
  have h := w.edges_subset_edgeSet (w.edges_mapLe_eq_edges _ ▸ he)
  rwa [bondOpenGraph_edgeSet] at h

private lemma exists_open_isPath_of_mem_bondConnEvent {V : Type*} {G : SimpleGraph V} {u v : V}
    {ω : G.edgeSet → Bool} (hω : ω ∈ G.bondConnEvent u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ω ∈ G.pathOpenEvent p := by
  classical
  rcases hω with ⟨w₀⟩
  let w₁ : G.Walk u v := w₀.mapLe (G.bondOpenGraph_le ω)
  have hw₁ := pathOpenEvent_of_bondOpenGraph_walk w₀
  exact ⟨(w₁.toPath : G.Walk u v), w₁.toPath.property,
    fun e he ↦ hw₁ e (w₁.edges_toPath_subset_edges he)⟩

private lemma exists_first_exit_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S →
      ∃ (x : S) (y : (Sᶜ : Set V)) (hxy : G.Adj x.val y.val)
        (p₁ : G.Walk u x.val) (p₂ : G.Walk y.val v),
        (∀ z ∈ p₁.support, z ∈ S) ∧ p = p₁.append (Walk.cons hxy p₂)
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h q, hu, hv => by
    by_cases hw : w ∈ S
    · obtain ⟨x, y, hxy, q₁, p₂, hq₁S, rfl⟩ := exists_first_exit_walk q hw hv
      refine ⟨x, y, hxy, Walk.cons h q₁, p₂, fun z hz ↦ ?_, rfl⟩
      rcases List.mem_cons.mp (Walk.support_cons h q₁ ▸ hz) with rfl | hz'
      · exact hu
      · exact hq₁S z hz'
    · exact ⟨⟨u, hu⟩, ⟨w, hw⟩, h, Walk.nil, q,
        fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu, rfl⟩

/-- **The Simon–Lieb cut inequality**: on any finite simple graph $G = (V, E)$, for any
$p \in [0, 1]$, vertex subset $S \subseteq V$, $u \in S$, and $v \notin S$,
$\tau_{G, p}^{\mathrm{bond}}(u, v) \le p \sum_{x \in S} \sum_{y \in S^c,\, \{x, y\} \in E}
\tau_{G[S], p}^{\mathrm{bond}}(u, x) \, \tau_{G, p}^{\mathrm{bond}}(y, v)$. -/
theorem bondTwoPoint_le_mul_tsum_induce {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (S : Set V) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    G.bondTwoPoint p u v ≤
      (p : ℝ) * ∑' x : S, ∑' y : (Sᶜ : Set V),
        @ite ℝ (G.Adj x.val y.val) (Classical.propDecidable _)
          ((G.induce S).bondTwoPoint p ⟨u, hu⟩ x * G.bondTwoPoint p y.val v) 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  let g : (G.induce S).edgeSet ↪ G.edgeSet := (Embedding.induce S).mapEdgeSet
  let A : S → Set (G.edgeSet → Bool) := fun x ↦
    {η | (fun e ↦ η (g e)) ∈ (G.induce S).bondConnEvent ⟨u, hu⟩ x}
  let B : ∀ (x : S) (y : (Sᶜ : Set V)), G.Adj x.val y.val → Set (G.edgeSet → Bool) :=
    fun x y hxy ↦ {η | η ⟨s(x.val, y.val), G.mem_edgeSet.mpr hxy⟩ = true}
  let C : (Sᶜ : Set V) → Set (G.edgeSet → Bool) := fun y ↦ G.bondConnEvent y.val v
  have hA_up : ∀ x : S, IsUpperSet (A x) := fun x _ _ hle hη ↦
    (G.induce S).isUpperSet_bondConnEvent ⟨u, hu⟩ x (fun _ ↦ hle _) hη
  have hB_up : ∀ (x : S) (y : (Sᶜ : Set V)) (hxy : G.Adj x.val y.val), IsUpperSet (B x y hxy) :=
    fun _ _ _ _ _ hle hη ↦ Bool.le_iff_imp.mp (hle _) hη
  have hC_up : ∀ y : (Sᶜ : Set V), IsUpperSet (C y) := fun y ↦ G.isUpperSet_bondConnEvent y.val v
  have hcover : G.bondConnEvent u v ⊆ ⋃ x ∈ (Finset.univ : Finset S),
      ⋃ y ∈ (Finset.univ : Finset (Sᶜ : Set V)),
        if hxy : G.Adj x.val y.val then disjointOccur (disjointOccur (A x) (B x y hxy)) (C y)
        else ∅ := by
    intro ω hω
    obtain ⟨w, hw_path, hw_open⟩ := exists_open_isPath_of_mem_bondConnEvent hω
    obtain ⟨x, y, hxy, p₁, p₂, hp₁S, rfl⟩ := exists_first_exit_walk w hu hv
    have hnodup := hw_path.edges_nodup
    rw [Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnodup
    rcases hnodup with ⟨_, hcons_nd, hdisj₁⟩
    rcases List.nodup_cons.mp hcons_nd with ⟨hnot₂, _⟩
    let e₀ : G.edgeSet := ⟨s(x.val, y.val), G.mem_edgeSet.mpr hxy⟩
    let K₁ : Set G.edgeSet := {e | e.val ∈ p₁.edges}
    let K₂ : Set G.edgeSet := {e₀}; let K₃ : Set G.edgeSet := {e | e.val ∈ p₂.edges}
    have hK₁_ω : K₁ ⊆ openCoords ω := fun e he ↦
      (hw_open e.val (Walk.edges_append p₁ _ ▸ List.mem_append_left _ he)).2
    have hK₂_ω : K₂ ⊆ openCoords ω := fun e he ↦ by
      rw [Set.mem_singleton_iff.mp he]
      exact (hw_open s(x.val, y.val)
        (Walk.edges_append p₁ _ ▸ List.mem_append_right _ List.mem_cons_self)).2
    have hK₃_ω : K₃ ⊆ openCoords ω := fun e he ↦
      (hw_open e.val
        (Walk.edges_append p₁ _ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he))).2
    have hd₁₂ : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun e he₁ he₂ ↦
      hdisj₁ e.val he₁ s(x.val, y.val) List.mem_cons_self (congrArg Subtype.val he₂)
    have hd₁₃ : Disjoint K₁ K₃ := Set.disjoint_left.mpr fun e he₁ he₃ ↦
      hdisj₁ e.val he₁ e.val (List.mem_cons_of_mem _ he₃) rfl
    have hd₂₃ : Disjoint K₂ K₃ := Set.disjoint_left.mpr fun e he₂ he₃ ↦ by
      have he_eq : e.val = s(x.val, y.val) := congrArg Subtype.val (Set.mem_singleton_iff.mp he₂)
      exact hnot₂ (he_eq ▸ he₃)
    have hmem₁ : indicatorConfig K₁ ∈ A x := by
      let q₁ := p₁.induce S hp₁S
      refine bondOpenGraph_reachable_of_pathOpenEvent q₁ fun e he ↦
        ⟨q₁.edges_subset_edgeSet he, indicatorConfig_apply_eq_true.mpr ?_⟩
      have hm := List.mem_map_of_mem (f := Sym2.map ⇑(Embedding.induce (G := G) S).toHom) he
      rwa [← Walk.edges_map, Walk.map_induce] at hm
    have hmem₂ : indicatorConfig K₂ ∈ B x y hxy :=
      indicatorConfig_apply_eq_true.mpr (Set.mem_singleton e₀)
    have hmem₃ : indicatorConfig K₃ ∈ C y :=
      bondOpenGraph_reachable_of_pathOpenEvent p₂ fun e he ↦
        ⟨p₂.edges_subset_edgeSet he, indicatorConfig_apply_eq_true.mpr he⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    refine ⟨x, y, ?_⟩; simp only [hxy, ↓reduceDIte]
    exact (mem_disjointOccur_three_iff_of_isUpperSet (hA_up x) (hB_up x y hxy) (hC_up y)).mpr
      ⟨K₁, K₂, K₃, hK₁_ω, hK₂_ω, hK₃_ω, hd₁₂, hd₁₃, hd₂₃, hmem₁, hmem₂, hmem₃⟩
  have hprobA : ∀ x : S, (G.bondMeasure p).real (A x) = (G.induce S).bondTwoPoint p ⟨u, hu⟩ x := by
    intro x
    have hm_pre : Measurable (fun η : G.edgeSet → Bool ↦ fun e ↦ η (g e)) :=
      Measurable.of_eval fun a ↦ measurable_pi_apply (g a)
    rw [bondTwoPoint_def, bondMeasure_def, bondMeasure_def,
      ← map_precomp_bernoulliHomMeasure g.injective p,
      map_measureReal_apply hm_pre ((G.induce S).measurableSet_bondConnEvent _ _)]
    rfl
  rw [bondTwoPoint_def, tsum_fintype]
  simp_rw [tsum_fintype, Finset.mul_sum]
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  by_cases hxy : G.Adj x.val y.val
  · simp only [hxy, ↓reduceDIte, ↓reduceIte]
    have hbk := bernoulliHomMeasure_real_disjointOccur_three_le p
      (hA_up x) (hB_up x y hxy) (hC_up y)
    simp only [← bondMeasure_def] at hbk
    rw [hprobA x, show (G.bondMeasure p).real (B x y hxy) = (p : ℝ) by
      rw [bondMeasure_def, bernoulliHomMeasure_def]; exact bernoulliProdMeasure_real_eval_true _ _,
      show (G.bondMeasure p).real (C y) = G.bondTwoPoint p y.val v from rfl] at hbk
    linarith
  · simp [hxy]

/-- Finite-cut `Finset` formulation of the **Simon–Lieb cut inequality**. -/
theorem bondTwoPoint_le_mul_sum_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) (S : Finset V) {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) :
    G.bondTwoPoint p u v ≤
      (p : ℝ) * ∑ x ∈ S.attach, ∑ y ∈ (Finset.univ \ S).filter (G.Adj x.val ·),
        (G.induce (S : Set V)).bondTwoPoint p ⟨u, hu⟩ x * G.bondTwoPoint p y v := by
  refine (G.bondTwoPoint_le_mul_tsum_induce p (S : Set V) hu hv).trans
    (mul_le_mul_of_nonneg_left (le_of_eq ?_) p.property.1)
  classical
  let _ : Fintype (S : Set V) := Fintype.ofFinite _
  let _ : Fintype ((S : Set V)ᶜ : Set V) := Fintype.ofFinite _
  rw [tsum_fintype]; simp_rw [tsum_fintype]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.val, x.property⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun x _ ↦ ⟨⟨x.val, x.property⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ ?_
  rw [Finset.sum_filter]
  exact Finset.sum_bij (fun y _ ↦ y.val)
    (fun y _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.property⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_sdiff.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    fun y _ ↦ by by_cases hxy : G.Adj x.val y.val <;> simp [hxy]

end SimonLieb

/-! ### Rooted simple-path enumeration and non-backtracking branching bounds -/

section RootedSimplePaths

/-- Type $\mathcal{P}_n(G, v)$ of rooted simple paths of length $n \in \mathbb{N}$ starting at
$v \in V$ in $G$, bundled with their terminal vertex $u \in V$. -/
def RootedSimplePath {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : Type _ :=
  (u : V) × {w : G.Walk v u // w.IsPath ∧ w.length = n}

/-- Definitional expansion of `RootedSimplePath`. -/
theorem rootedSimplePath_def {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) :
    G.RootedSimplePath v n = ((u : V) × {w : G.Walk v u // w.IsPath ∧ w.length = n}) := rfl

/-- At length $0$, `G.RootedSimplePath v 0` has a unique element `(v, Walk.nil)`. -/
instance instUniqueRootedSimplePathZero {V : Type*} (G : SimpleGraph V) (v : V) :
    Unique (G.RootedSimplePath v 0) where
  default := ⟨v, ⟨Walk.nil, Walk.IsPath.nil, rfl⟩⟩
  uniq := by rintro ⟨_, ⟨w, _, hlen⟩⟩; cases w with | nil => rfl | cons _ _ => simp at hlen

/-- The set of rooted simple paths of length $0$ from $v$ has cardinality $1$. -/
theorem natCard_rootedSimplePath_zero {V : Type*} (G : SimpleGraph V) (v : V) :
    Nat.card (G.RootedSimplePath v 0) = 1 := Nat.card_unique

private def splitRootedSimplePath {V : Type*} {G : SimpleGraph V} {v : V} {n : ℕ}
    (π : G.RootedSimplePath v (n + 1)) :
    (y : G.neighborSet v) × {q : G.RootedSimplePath y.val n // v ∉ q.2.val.support} :=
  match π with
  | ⟨_, ⟨Walk.nil, _, hlen⟩⟩ => nomatch hlen
  | ⟨u, ⟨@Walk.cons _ _ _ y _ h q, hp, hlen⟩⟩ =>
    ⟨⟨y, (G.mem_neighborSet v y).mpr h⟩,
      ⟨⟨u, ⟨q, hp.of_cons, Nat.succ.inj hlen⟩⟩, (List.nodup_cons.mp hp.support_nodup).1⟩⟩

private lemma splitRootedSimplePath_injective {V : Type*} {G : SimpleGraph V} {v : V} {n : ℕ} :
    Function.Injective (splitRootedSimplePath (G := G) (v := v) (n := n)) := by
  rintro ⟨u₁, ⟨w₁, _, hl₁⟩⟩ ⟨u₂, ⟨w₂, _, hl₂⟩⟩ heq
  cases w₁ with
  | nil => simp at hl₁
  | cons _ _ =>
    cases w₂ with
    | nil => simp at hl₂
    | cons _ _ =>
      dsimp only [splitRootedSimplePath] at heq
      rcases Sigma.mk.inj_iff.mp heq with ⟨hy, hrest⟩
      cases congrArg Subtype.val hy
      rcases Sigma.mk.inj_iff.mp (congrArg Subtype.val (eq_of_heq hrest)) with ⟨rfl, hq⟩
      cases congrArg Subtype.val (eq_of_heq hq)
      rfl

/-- If every vertex of $G$ has a finite neighbor set, then `G.RootedSimplePath v n` is finite for
every $v \in V$ and $n \in \mathbb{N}$. -/
theorem finite_rootedSimplePath {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) (v : V) (n : ℕ) :
    Finite (G.RootedSimplePath v n) := by
  induction n generalizing v with
  | zero => exact Finite.of_subsingleton
  | succ n ih =>
    have _ : Finite (G.neighborSet v) := hloc v
    have _ : ∀ y : G.neighborSet v,
        Finite {q : G.RootedSimplePath y.val n // v ∉ q.2.val.support} := fun y ↦ by
      have := ih y.val; infer_instance
    exact Finite.of_injective splitRootedSimplePath splitRootedSimplePath_injective

/-- `Finite` instance for `G.RootedSimplePath v n` on `[G.LocallyFinite]` graphs. -/
instance finite_rootedSimplePath_of_locallyFinite {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) (n : ℕ) :
    Finite (G.RootedSimplePath v n) := finite_rootedSimplePath (fun _ ↦ Set.toFinite _) v n

/-- The edge set `w.edgeSet` of any walk $w$ is finite. -/
theorem finite_walk_edgeSet {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edgeSet.Finite := w.edges.finite_toSet

/-- For any simple path $w : G.\mathrm{Walk}\;u\;v$, its edge set has cardinality `w.length`. -/
theorem ncard_walk_edgeSet_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) : w.edgeSet.ncard = w.length := by
  classical
  have hcoe : (w.edges.toFinset : Set (Sym2 V)) = w.edgeSet := by ext; simp [Walk.mem_edgeSet]
  rw [← hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hw.edges_nodup, w.length_edges]

/-- Every `π : G.RootedSimplePath v n` traverses exactly $n$ distinct edges. -/
@[simp] theorem ncard_rootedSimplePath_edgeSet {V : Type*} {G : SimpleGraph V} {v : V} {n : ℕ}
    (π : G.RootedSimplePath v n) : π.2.val.edgeSet.ncard = n :=
  (ncard_walk_edgeSet_of_isPath π.2.property.1).trans π.2.property.2

private lemma pathOpenEvent_cons {V : Type*} (G : SimpleGraph V) {u x v : V}
    (h : G.Adj u x) (q : G.Walk x v) :
    G.pathOpenEvent (Walk.cons h q) =
      {ω : G.edgeSet → Bool | ω ⟨s(u, x), G.mem_edgeSet.mpr h⟩ = true} ∩ G.pathOpenEvent q := by
  ext ω; simp only [mem_pathOpenEvent, Walk.edges_cons, List.mem_cons, forall_eq_or_imp,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr_left fun _ ↦ ⟨fun ⟨_, hω⟩ ↦ hω, fun hω ↦ ⟨G.mem_edgeSet.mpr h, hω⟩⟩

/-- For every walk $w$ in $G$, `G.pathOpenEvent w` is measurable in the product $\sigma$-algebra. -/
theorem measurableSet_pathOpenEvent {V : Type*} (G : SimpleGraph V) {u v : V} (w : G.Walk u v) :
    MeasurableSet (G.pathOpenEvent w) := by
  induction w with
  | nil => rw [pathOpenEvent_nil]; exact .univ
  | cons h _ ih =>
    rw [pathOpenEvent_cons]
    exact ((measurableSet_singleton true).preimage (measurable_pi_apply _)).inter ih

private lemma measurableSet_comap_compl_pathOpenEvent {V : Type*} (G : SimpleGraph V)
    (e₀ : G.edgeSet) {u v : V} (w : G.Walk u v) (hne : e₀.val ∉ w.edges) :
    MeasurableSet[MeasurableSpace.comap ({e₀}ᶜ : Set G.edgeSet).domRestrict MeasurableSpace.pi]
      (G.pathOpenEvent w) := by
  induction w with
  | nil => rw [pathOpenEvent_nil]; exact .univ
  | cons h _ ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne; rw [pathOpenEvent_cons]
    let e₁ : G.edgeSet := ⟨_, G.mem_edgeSet.mpr h⟩
    have hmem : e₁ ∈ ({e₀}ᶜ : Set G.edgeSet) := fun heq ↦ hne.1 (congrArg Subtype.val heq).symm
    have hm1 : MeasurableSet[MeasurableSpace.comap ({e₀}ᶜ : Set G.edgeSet).domRestrict
        MeasurableSpace.pi] {ω : G.edgeSet → Bool | ω e₁ = true} :=
      ⟨(fun η : ({e₀}ᶜ : Set G.edgeSet) → Bool ↦ η ⟨e₁, hmem⟩) ⁻¹' {true},
        (measurableSet_singleton true).preimage (measurable_pi_apply _), rfl⟩
    exact hm1.inter (ih hne.2)

/-- For every simple path $w : G.\mathrm{Walk}\;u\;v$ and every $p \in [0, 1]$,
$\mathbb{P}_{G, p}^{\mathrm{bond}}(\mathcal{O}(w)) = p^{\mathrm{length}(w)}$. -/
theorem bondMeasure_real_pathOpenEvent {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    {u v : V} {w : G.Walk u v} (hw : w.IsPath) :
    (G.bondMeasure p).real (G.pathOpenEvent w) = (p : ℝ) ^ w.length := by
  induction w with
  | nil => rw [pathOpenEvent_nil]; simp
  | @cons a b _ h q ih =>
    have hnot : s(a, b) ∉ q.edges := (List.nodup_cons.mp hw.edges_nodup).1
    let e₀ : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr h⟩
    have hm_head : MeasurableSet[MeasurableSpace.comap ({e₀} : Set G.edgeSet).domRestrict
        MeasurableSpace.pi] {ω : G.edgeSet → Bool | ω e₀ = true} :=
      ⟨(fun η : ({e₀} : Set G.edgeSet) → Bool ↦ η ⟨e₀, rfl⟩) ⁻¹' {true},
        (measurableSet_singleton true).preimage (measurable_pi_apply _), rfl⟩
    have hind : IndepSet {ω : G.edgeSet → Bool | ω e₀ = true} (G.pathOpenEvent q)
        (G.bondMeasure p) := by
      rw [bondMeasure_def, bernoulliHomMeasure_def]
      exact (indep_comap_domRestrict_bernoulliProdMeasure _
        (disjoint_compl_right : Disjoint ({e₀} : Set G.edgeSet) {e₀}ᶜ)).indepSet_of_measurableSet
        hm_head (G.measurableSet_comap_compl_pathOpenEvent e₀ q hnot)
    rw [pathOpenEvent_cons, measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, ih hw.of_cons, Walk.length_cons, pow_succ']
    congr 1; rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

/-- Every `π : G.RootedSimplePath v n` has open-path probability $p^n$ under `G.bondMeasure p`. -/
@[simp] theorem bondMeasure_real_rootedSimplePath_pathOpenEvent {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) {v : V} {n : ℕ} (π : G.RootedSimplePath v n) :
    (G.bondMeasure p).real (G.pathOpenEvent π.2.val) = (p : ℝ) ^ n :=
  (G.bondMeasure_real_pathOpenEvent p π.2.property.1).trans (congrArg _ π.2.property.2)

private lemma natCard_rootedSimplePath_avoid_le {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) :
    ∀ (k : ℕ) (x : V) (z : G.neighborSet x),
      Nat.card {π : G.RootedSimplePath x k // z.val ∉ π.2.val.support} ≤ (Δ - 1) ^ k
  | 0, _, _ => by rw [pow_zero]; exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | k + 1, x, z => by
    let _ : Fintype ↑(G.neighborSet x \ {z.val}) := ((hloc x).subset Set.sdiff_subset).fintype
    have _ : ∀ y : ↑(G.neighborSet x \ {z.val}),
        Finite {q : G.RootedSimplePath y.val k // x ∉ q.2.val.support} := fun y ↦ by
      have := finite_rootedSimplePath hloc y.val k; infer_instance
    have hsnd : ∀ π : {π : G.RootedSimplePath x (k + 1) // z.val ∉ π.2.val.support},
        (splitRootedSimplePath π.val).1.val ∈ G.neighborSet x \ {z.val} := by
      rintro ⟨⟨_, ⟨w, _, hlen⟩⟩, hz⟩
      cases w with
      | nil => simp at hlen
      | @cons _ y _ h q =>
        refine ⟨(G.mem_neighborSet x y).mpr h, fun hy ↦ ?_⟩
        exact hz ((Set.mem_singleton_iff.mp hy) ▸ List.mem_cons_of_mem x q.start_mem_support)
    let step : {π : G.RootedSimplePath x (k + 1) // z.val ∉ π.2.val.support} →
        (y : ↑(G.neighborSet x \ {z.val})) × {q : G.RootedSimplePath y.val k // x ∉
            q.2.val.support} :=
      fun π ↦ ⟨⟨(splitRootedSimplePath π.val).1.val, hsnd π⟩, (splitRootedSimplePath π.val).2⟩
    have hstep_inj : Function.Injective step := fun a b heq ↦ by
      rcases Sigma.mk.inj_iff.mp heq with ⟨hy, hrest⟩
      refine Subtype.ext (splitRootedSimplePath_injective (Sigma.ext (Subtype.ext ?_) hrest))
      exact congrArg (Subtype.val : ↑(G.neighborSet x \ {z.val}) → V) hy
    calc
      Nat.card {π : G.RootedSimplePath x (k + 1) // z.val ∉ π.2.val.support}
        ≤ ∑ y : ↑(G.neighborSet x \ {z.val}),
            Nat.card {q : G.RootedSimplePath y.val k // x ∉ q.2.val.support} :=
          (Nat.card_le_card_of_injective step hstep_inj).trans_eq Nat.card_sigma
      _ ≤ ∑ _y : ↑(G.neighborSet x \ {z.val}), (Δ - 1) ^ k :=
          Finset.sum_le_sum fun y _ ↦ natCard_rootedSimplePath_avoid_le hloc hdeg k y.val
            ⟨x, (G.mem_neighborSet y.val x).mpr ((G.mem_neighborSet x y.val).mp y.property.1).symm⟩
      _ = (G.neighborSet x \ {z.val}).ncard * (Δ - 1) ^ k := by simp [Set.ncard_def]
      _ ≤ (Δ - 1) * (Δ - 1) ^ k := by
          rw [Set.ncard_sdiff_singleton_of_mem z.property]
          exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hdeg x) 1)
      _ = (Δ - 1) ^ (k + 1) := (pow_succ' _ _).symm

/-- **Non-backtracking branching bound**: if every vertex of $G$ has finite neighborhood of size at
most $\Delta \in \mathbb{N}$, then $|\mathcal{P}_n(G, v)| \le \Delta (\Delta - 1)^{n - 1}$ for all
$n \ge 1$. -/
theorem natCard_rootedSimplePath_le {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (v : V) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (G.RootedSimplePath v n) ≤ Δ * (Δ - 1) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  let _ : Fintype (G.neighborSet v) := (hloc v).fintype
  have _ : ∀ y : G.neighborSet v,
      Finite {q : G.RootedSimplePath y.val k // v ∉ q.2.val.support} := fun y ↦ by
    have := finite_rootedSimplePath hloc y.val k; infer_instance
  calc
    Nat.card (G.RootedSimplePath v (k + 1))
      ≤ ∑ y : G.neighborSet v, Nat.card {q : G.RootedSimplePath y.val k // v ∉ q.2.val.support} :=
        (Nat.card_le_card_of_injective splitRootedSimplePath
          splitRootedSimplePath_injective).trans_eq Nat.card_sigma
    _ ≤ ∑ _y : G.neighborSet v, (Δ - 1) ^ k :=
        Finset.sum_le_sum fun y _ ↦ natCard_rootedSimplePath_avoid_le hloc hdeg k y.val
          ⟨v, (G.mem_neighborSet y.val v).mpr ((G.mem_neighborSet v y.val).mp y.property).symm⟩
    _ = (G.neighborSet v).ncard * (Δ - 1) ^ k := by simp [Set.ncard_def]
    _ ≤ Δ * (Δ - 1) ^ k := Nat.mul_le_mul_right _ (hdeg v)

/-- Non-backtracking branching bound for `[G.LocallyFinite]` graphs of degree at most $\Delta$. -/
theorem natCard_rootedSimplePath_le_of_locallyFinite {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ x : V, G.degree x ≤ Δ) (v : V) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (G.RootedSimplePath v n) ≤ Δ * (Δ - 1) ^ (n - 1) :=
  natCard_rootedSimplePath_le (fun _ ↦ Set.toFinite _)
    (fun x ↦ (G.ncard_neighborSet x).trans_le (hdeg x)) v hn

end RootedSimplePaths

/-! ### Subcritical exponential decay, finite susceptibility, and Hammersley's lower bound -/

section SubcriticalDecayAndHammersley

/-- Graph-distance-$n$ sphere $S_n(G, v) = \{u \in V \mid G.\mathrm{Reachable}\;v\;u \land
G.\mathrm{dist}\;v\;u = n\}$ around $v \in V$. -/
def graphDistSphere {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : Set V :=
  {u : V | G.Reachable v u ∧ G.dist v u = n}

/-- Definitional expansion of `graphDistSphere`. -/
theorem graphDistSphere_def {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) :
    G.graphDistSphere v n = {u : V | G.Reachable v u ∧ G.dist v u = n} := rfl

/-- Membership characterization of the distance-$n$ sphere `G.graphDistSphere v n`. -/
@[simp, grind =] theorem mem_graphDistSphere {V : Type*} {G : SimpleGraph V} {v u : V} {n : ℕ} :
    u ∈ G.graphDistSphere v n ↔ G.Reachable v u ∧ G.dist v u = n := Iff.rfl

/-- The distance-$0$ sphere around $v$ in $G$ is the singleton `{v}`. -/
@[simp] theorem graphDistSphere_zero {V : Type*} (G : SimpleGraph V) (v : V) :
    G.graphDistSphere v 0 = {v} := by
  ext u; simp only [mem_graphDistSphere, Set.mem_singleton_iff]
  exact ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd).symm,
    by rintro rfl; exact ⟨Reachable.refl u, dist_self⟩⟩

/-- Any open bond connection from $v$ to the distance-$n$ sphere $S_n(G, v)$ contains an open
rooted simple path of length $n$. -/
theorem bondMeasure_real_exists_graphDistSphere_le_iUnion_pathOpenEvent {V : Type*}
    (G : SimpleGraph V) (p : unitInterval) (v : V) (n : ℕ) :
    (G.bondMeasure p).real {ω | ∃ u ∈ G.graphDistSphere v n, ω ∈ G.bondConnEvent v u} ≤
      (G.bondMeasure p).real (⋃ π : G.RootedSimplePath v n, G.pathOpenEvent π.2.val) := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨u, ⟨_, rfl⟩, hω⟩
  obtain ⟨q, hq_path, hq_open⟩ := exists_open_isPath_of_mem_bondConnEvent hω
  let π : G.RootedSimplePath v (G.dist v u) := ⟨q.getVert (G.dist v u),
    ⟨q.take (G.dist v u), hq_path.take _, by rw [q.take_length, inf_eq_left.mpr (G.dist_le q)]⟩⟩
  refine Set.mem_iUnion.mpr ⟨π, fun e he ↦ ?_⟩
  exact hq_open e (List.mem_of_mem_take (Walk.edges_take _ _ ▸ he))

/-- Union bound over `G.RootedSimplePath v n`: for $n \ge 1$ and neighborhood size at most
$\Delta$, $\mathbb{P}_{G, p}^{\mathrm{bond}}(\bigcup_{\pi \in \mathcal{P}_n(G, v)} \mathcal{O}(\pi))
\le \Delta (\Delta - 1)^{n - 1} p^n$. -/
theorem bondMeasure_real_iUnion_pathOpenEvent_le {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (p : unitInterval) (v : V) {n : ℕ}
    (hn : 1 ≤ n) :
    (G.bondMeasure p).real (⋃ π : G.RootedSimplePath v n, G.pathOpenEvent π.2.val) ≤
      (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) ^ (n - 1) * (p : ℝ) ^ n := by
  have _ : Finite (G.RootedSimplePath v n) := finite_rootedSimplePath hloc v n
  cases nonempty_fintype (G.RootedSimplePath v n)
  calc
    (G.bondMeasure p).real (⋃ π : G.RootedSimplePath v n, G.pathOpenEvent π.2.val)
      ≤ ∑ π : G.RootedSimplePath v n, (G.bondMeasure p).real (G.pathOpenEvent π.2.val) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _π : G.RootedSimplePath v n, (p : ℝ) ^ n :=
        Finset.sum_congr rfl fun π _ ↦ G.bondMeasure_real_rootedSimplePath_pathOpenEvent p π
    _ = (Nat.card (G.RootedSimplePath v n) : ℝ) * (p : ℝ) ^ n := by
        simp [Nat.card_eq_fintype_card]
    _ ≤ ((Δ * (Δ - 1) ^ (n - 1) : ℕ) : ℝ) * (p : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (natCard_rootedSimplePath_le hloc hdeg v hn)) (pow_nonneg p.property.1 n)
    _ = (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) ^ (n - 1) * (p : ℝ) ^ n := by push_cast; rfl

/-- **Radius-$n$ sphere connection bound**: for $n \ge 1$ and neighborhood size at most $\Delta$,
$\mathbb{P}_{G, p}^{\mathrm{bond}}(\exists u \in S_n(G, v),\, v \leftrightarrow u) \le
\Delta (\Delta - 1)^{n - 1} p^n$. -/
theorem bondMeasure_real_exists_graphDistSphere_le {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (p : unitInterval) (v : V) {n : ℕ}
    (hn : 1 ≤ n) :
    (G.bondMeasure p).real {ω | ∃ u ∈ G.graphDistSphere v n, ω ∈ G.bondConnEvent v u} ≤
      (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) ^ (n - 1) * (p : ℝ) ^ n :=
  (G.bondMeasure_real_exists_graphDistSphere_le_iUnion_pathOpenEvent p v n).trans
    (bondMeasure_real_iUnion_pathOpenEvent_le hloc hdeg p v hn)

/-- **Two-point exponential decay bound**: for $\Delta \ge 2$ and distinct vertices $u \ne v$ in
the same connected component of $G$, $\tau_{G, p}^{\mathrm{bond}}(u, v) \le
\frac{\Delta}{\Delta - 1} ((\Delta - 1) p)^{\mathrm{dist}_G(u, v)}$. -/
theorem bondTwoPoint_le_exp_decay {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) (p : unitInterval) {u v : V}
    (hreach : G.Reachable u v) (hne : u ≠ v) :
    G.bondTwoPoint p u v ≤
      (Δ : ℝ) / ((Δ : ℝ) - 1) * (((Δ : ℝ) - 1) * (p : ℝ)) ^ G.dist u v := by
  set n := G.dist u v
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (hreach.dist_eq_zero_iff.mp h0)
  have hsub : G.bondConnEvent u v ⊆
      {ω | ∃ w ∈ G.graphDistSphere u n, ω ∈ G.bondConnEvent u w} :=
    fun _ hω ↦ ⟨v, ⟨hreach, rfl⟩, hω⟩
  have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans
    (bondMeasure_real_exists_graphDistSphere_le hloc hdeg p u hn)
  rw [← bondTwoPoint_def] at hle
  have hcast : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ Δ by exact_mod_cast hΔ]
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  refine hle.trans (le_of_eq ?_)
  rw [hcast, mul_pow]; conv_rhs => rw [hn_eq, pow_succ]
  field_simp [hΔ_pos.ne']; rw [← hn_eq]

private lemma sum_finset_bondTwoPoint_le {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) {p : unitInterval}
    (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) (s : Finset V) :
    ∑ u ∈ s, G.bondTwoPoint p v u ≤ 1 + (Δ : ℝ) * (p : ℝ) / (1 - ((Δ : ℝ) - 1) * (p : ℝ)) := by
  classical
  have _ : ∀ n : ℕ, Finite (G.RootedSimplePath v (n + 1)) :=
    fun n ↦ finite_rootedSimplePath hloc v (n + 1)
  have _ : ∀ n : ℕ, Fintype (G.RootedSimplePath v (n + 1)) := fun n ↦ Fintype.ofFinite _
  let r : ℝ := ((Δ : ℝ) - 1) * (p : ℝ)
  have hΔ1_nn : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ Δ by exact_mod_cast hΔ]
  have hr_nn : 0 ≤ r := mul_nonneg hΔ1_nn p.property.1
  have hc_geom : Summable (fun n : ℕ ↦ (Δ : ℝ) * (p : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr_nn hsub).mul_left _
  have htsum_geom : (∑' n : ℕ, (Δ : ℝ) * (p : ℝ) * r ^ n) = (Δ : ℝ) * (p : ℝ) / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hsub, ← div_eq_mul_inv]
  let c : ℕ → V → ℝ := fun n u ↦
    ∑ _π ∈ (Finset.univ : Finset (G.RootedSimplePath v (n + 1))).filter (fun π ↦ π.1 = u),
      (p : ℝ) ^ (n + 1)
  have hc_sum_le : ∀ (n : ℕ) (t : Finset V), ∑ u ∈ t, c n u ≤ (Δ : ℝ) * (p : ℝ) * r ^ n := by
    intro n t
    have hfib : ∑ u ∈ t, c n u ≤
        ∑ _π ∈ (Finset.univ : Finset (G.RootedSimplePath v (n + 1))), (p : ℝ) ^ (n + 1) := by
      rw [← Finset.sum_biUnion (fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun π h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ pow_nonneg p.property.1 _
    refine hfib.trans ?_
    have hcard := natCard_rootedSimplePath_le hloc hdeg v (Nat.le_add_left 1 n)
    rw [Nat.add_sub_cancel, Nat.card_eq_fintype_card] at hcard
    have hcast : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    calc
      ∑ _π ∈ (Finset.univ : Finset (G.RootedSimplePath v (n + 1))), (p : ℝ) ^ (n + 1)
        = (Fintype.card (G.RootedSimplePath v (n + 1)) : ℝ) * (p : ℝ) ^ (n + 1) := by simp
      _ ≤ ((Δ * (Δ - 1) ^ n : ℕ) : ℝ) * (p : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg p.property.1 _)
      _ = (Δ : ℝ) * (p : ℝ) * r ^ n := by push_cast; rw [hcast, pow_succ', mul_pow]; ring
  have hc_summable : ∀ u : V, Summable (fun n : ℕ ↦ c n u) := fun u ↦
    Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg p.property.1 _)
      (fun n ↦ by simpa using hc_sum_le n {u}) hc_geom
  have htwo_le : ∀ u : V, u ≠ v → G.bondTwoPoint p v u ≤ ∑' n : ℕ, c n u := by
    intro u huv
    have hcov : G.bondConnEvent v u ⊆ ⋃ n : ℕ,
        ⋃ π ∈ (Finset.univ : Finset (G.RootedSimplePath v (n + 1))).filter (fun π ↦ π.1 = u),
          G.pathOpenEvent π.2.val := by
      intro ω hω
      obtain ⟨q, hq_path, hq_open⟩ := exists_open_isPath_of_mem_bondConnEvent hω
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        huv (q.eq_of_length_eq_zero h0).symm)
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨u, ⟨q, hq_path, hn⟩⟩, rfl⟩) hq_open⟩
    have hm_le : G.bondMeasure p (G.bondConnEvent v u) ≤ ∑' n : ℕ, ENNReal.ofReal (c n u) := by
      refine (measure_mono hcov).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_))
      refine (measure_biUnion_finset_le _ _).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg p.property.1 _)]
      refine Finset.sum_le_sum fun π _ ↦ le_of_eq ?_
      rw [← G.bondMeasure_real_rootedSimplePath_pathOpenEvent p π, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg p.property.1 _) (hc_summable u)] at hm_le
    have hnn_rhs : 0 ≤ ∑' n : ℕ, c n u :=
      tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg p.property.1 _
    rw [bondTwoPoint_def, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le).trans
      (by rw [ENNReal.toReal_ofReal hnn_rhs])
  have hsplit : ∑ u ∈ s, G.bondTwoPoint p v u ≤ 1 + ∑ u ∈ s.erase v, G.bondTwoPoint p v u := by
    have hsub_s : s ⊆ insert v (s.erase v) := fun u hu ↦ by
      by_cases huv : u = v
      · simp [huv]
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := G.bondTwoPoint p v) hsub_s
      fun _ _ _ ↦ measureReal_nonneg).trans ?_
    rw [Finset.sum_insert (Finset.notMem_erase v s), G.bondTwoPoint_self p v]
  have herase_le : ∑ u ∈ s.erase v, G.bondTwoPoint p v u ≤ (Δ : ℝ) * (p : ℝ) / (1 - r) := by
    calc
      ∑ u ∈ s.erase v, G.bondTwoPoint p v u
        ≤ ∑ u ∈ s.erase v, ∑' n : ℕ, c n u :=
          Finset.sum_le_sum fun u hu ↦ htwo_le u (Finset.ne_of_mem_erase hu)
      _ = ∑' n : ℕ, ∑ u ∈ s.erase v, c n u :=
          (Summable.tsum_finsetSum fun u _ ↦ hc_summable u).symm
      _ ≤ ∑' n : ℕ, (Δ : ℝ) * (p : ℝ) * r ^ n :=
          Summable.tsum_le_tsum (fun n ↦ hc_sum_le n (s.erase v))
            (summable_sum fun u _ ↦ hc_summable u) hc_geom
      _ = (Δ : ℝ) * (p : ℝ) / (1 - r) := htsum_geom
  linarith

/-- **Subcritical summability of two-point connectivity**: when $\Delta \ge 2$ and
$(\Delta - 1) p < 1$, `u ↦ G.bondTwoPoint p v u` is summable for every $v \in V$. -/
theorem summable_bondTwoPoint_of_lt_one {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) {p : unitInterval}
    (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    Summable (fun u : V ↦ G.bondTwoPoint p v u) :=
  summable_of_sum_le (fun _ ↦ measureReal_nonneg) (sum_finset_bondTwoPoint_le hloc hdeg hΔ hsub v)

/-- **Subcritical real susceptibility bound**: when $\Delta \ge 2$ and $(\Delta - 1) p < 1$,
$\sum_{u \in V} \tau_{G, p}^{\mathrm{bond}}(v, u) \le 1 + \frac{\Delta p}{1 - (\Delta - 1) p}$. -/
theorem tsum_bondTwoPoint_le_of_lt_one {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) {p : unitInterval}
    (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    ∑' u : V, G.bondTwoPoint p v u ≤
      1 + (Δ : ℝ) * (p : ℝ) / (1 - ((Δ : ℝ) - 1) * (p : ℝ)) :=
  Real.tsum_le_of_sum_le (fun _ ↦ measureReal_nonneg)
    (sum_finset_bondTwoPoint_le hloc hdeg hΔ hsub v)

/-- **Subcritical extended-real susceptibility bound**: when $\Delta \ge 2$ and
$(\Delta - 1) p < 1$,
$\chi_{G, p}^{\mathrm{bond}}(v) \le 1 + \frac{\Delta p}{1 - (\Delta - 1) p}$. -/
theorem bondSusceptibility_le_of_lt_one {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) {p : unitInterval}
    (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    G.bondSusceptibility p v ≤
      ENNReal.ofReal (1 + (Δ : ℝ) * (p : ℝ) / (1 - ((Δ : ℝ) - 1) * (p : ℝ))) := by
  rw [bondSusceptibility_def,
    ← ENNReal.ofReal_tsum_of_nonneg (f := G.bondTwoPoint p v) (fun _ ↦ measureReal_nonneg)
      (summable_bondTwoPoint_of_lt_one hloc hdeg hΔ hsub v)]
  exact ENNReal.ofReal_le_ofReal (tsum_bondTwoPoint_le_of_lt_one hloc hdeg hΔ hsub v)

/-- **Finiteness of subcritical susceptibility**: when $\Delta \ge 2$ and $(\Delta - 1) p < 1$,
`G.bondSusceptibility p v < ⊤`. -/
theorem bondSusceptibility_lt_top_of_lt_one {V : Type*} {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) {p : unitInterval}
    (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    G.bondSusceptibility p v < ⊤ :=
  (bondSusceptibility_le_of_lt_one hloc hdeg hΔ hsub v).trans_lt ENNReal.ofReal_lt_top

private lemma bondSusceptibility_eq_top_of_bondTheta_ne_zero {V : Type*} [Countable V]
    {G : SimpleGraph V} {p : unitInterval} {v : V} (h : G.bondTheta p v ≠ 0) :
    G.bondSusceptibility p v = ⊤ := by
  have hm : G.bondMeasure p (G.bondInfClusterEvent v) ≠ 0 := fun h0 ↦
    h (by rw [bondTheta_def, measureReal_def, h0, ENNReal.toReal_zero])
  rw [← G.lintegral_encard_bondCluster p v, ← top_le_iff]
  calc
    (⊤ : ℝ≥0∞) = ⊤ * G.bondMeasure p (G.bondInfClusterEvent v) := (ENNReal.top_mul hm).symm
    _ = ∫⁻ _ω in G.bondInfClusterEvent v, (⊤ : ℝ≥0∞) ∂G.bondMeasure p :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in G.bondInfClusterEvent v,
          (G.bondCluster ω v).encard.toENNReal ∂G.bondMeasure p := by
        refine setLIntegral_mono' (G.measurableSet_bondInfClusterEvent v) fun ω hω ↦ ?_
        rw [hω.encard_eq, ENat.toENNReal_top]
    _ ≤ ∫⁻ ω, (G.bondCluster ω v).encard.toENNReal ∂G.bondMeasure p :=
        setLIntegral_le_lintegral _ _

/-- **Subcritical vanishing of percolation probability**: over any countable vertex set $V$ with
neighborhoods of size at most $\Delta \ge 2$, $(\Delta - 1) p < 1$ implies
$\theta_G^{\mathrm{bond}}(p, v) = 0$. -/
theorem bondTheta_eq_zero_of_lt_one {V : Type*} [Countable V] {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) {p : unitInterval}
    (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) : G.bondTheta p v = 0 := by
  by_contra hne
  exact (bondSusceptibility_lt_top_of_lt_one hloc hdeg hΔ hsub v).ne
    (bondSusceptibility_eq_top_of_bondTheta_ne_zero hne)

/-- **Hammersley's universal critical lower bound**: on any countable graph whose neighborhoods are
finite of size at most $\Delta \ge 2$, $1 / (\Delta - 1) \le p_c^{\mathrm{bond}}(G, v)$ for every
$v \in V$. -/
theorem one_div_sub_one_le_bondCritProb {V : Type*} [Countable V] {G : SimpleGraph V}
    (hloc : ∀ x : V, (G.neighborSet x).Finite) {Δ : ℕ}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ) (hΔ : 2 ≤ Δ) (v : V) :
    (1 : ℝ) / ((Δ : ℝ) - 1) ≤ G.bondCritProb v := by
  have hΔ2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  have hc_le_one : (1 : ℝ) / ((Δ : ℝ) - 1) ≤ 1 := (div_le_one hΔ_pos).mpr (by linarith)
  by_contra! hlt
  have hpc_nn : 0 ≤ G.bondCritProb v := (G.bondCritProb_mem_Icc v).1
  set m : ℝ := (G.bondCritProb v + (1 : ℝ) / ((Δ : ℝ) - 1)) / 2 with hm_def
  let qm : unitInterval := ⟨m, ⟨by linarith [hm_def], by linarith [hm_def]⟩⟩
  have hsub : ((Δ : ℝ) - 1) * (qm : ℝ) < 1 :=
    (lt_div_iff₀' hΔ_pos).mp (show m < (1 : ℝ) / ((Δ : ℝ) - 1) by linarith [hm_def])
  have h0 := bondTheta_eq_zero_of_lt_one hloc hdeg hΔ hsub v
  have hle : m ≤ G.bondCritProb v := G.bondCritProb_def v ▸
    le_csSup (G.bddAbove_image_bondTheta_eq_zero v) ⟨qm, h0, rfl⟩
  linarith [hm_def]

end SubcriticalDecayAndHammersley

section LocallyFiniteSubcritical

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}

private lemma ncard_le_of_degree_le (hdeg : ∀ x : V, G.degree x ≤ Δ) (x : V) :
    (G.neighborSet x).ncard ≤ Δ := (G.ncard_neighborSet x).trans_le (hdeg x)

/-- Radius-$n$ sphere connection bound for `[G.LocallyFinite]` graphs of degree at most $\Delta$. -/
theorem bondMeasure_real_exists_graphDistSphere_le_of_locallyFinite
    (hdeg : ∀ x : V, G.degree x ≤ Δ) (p : unitInterval) (v : V) {n : ℕ} (hn : 1 ≤ n) :
    (G.bondMeasure p).real {ω | ∃ u ∈ G.graphDistSphere v n, ω ∈ G.bondConnEvent v u} ≤
      (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) ^ (n - 1) * (p : ℝ) ^ n :=
  bondMeasure_real_exists_graphDistSphere_le (fun _ ↦ Set.toFinite _)
    (G.ncard_le_of_degree_le hdeg) p v hn

/-- Two-point exponential decay bound for `[G.LocallyFinite]` graphs of degree $\le \Delta$
($\Delta \ge 2$). -/
theorem bondTwoPoint_le_exp_decay_of_locallyFinite (hdeg : ∀ x : V, G.degree x ≤ Δ) (hΔ : 2 ≤ Δ)
    (p : unitInterval) {u v : V} (hreach : G.Reachable u v) (hne : u ≠ v) :
    G.bondTwoPoint p u v ≤
      (Δ : ℝ) / ((Δ : ℝ) - 1) * (((Δ : ℝ) - 1) * (p : ℝ)) ^ G.dist u v :=
  bondTwoPoint_le_exp_decay (fun _ ↦ Set.toFinite _) (G.ncard_le_of_degree_le hdeg) hΔ p hreach hne

/-- Subcritical summability of `bondTwoPoint` on `[G.LocallyFinite]` graphs. -/
theorem summable_bondTwoPoint_of_lt_one_of_locallyFinite (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (hΔ : 2 ≤ Δ) {p : unitInterval} (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    Summable (fun u : V ↦ G.bondTwoPoint p v u) :=
  summable_bondTwoPoint_of_lt_one (fun _ ↦ Set.toFinite _)
    (G.ncard_le_of_degree_le hdeg) hΔ hsub v

/-- Subcritical real susceptibility bound on `[G.LocallyFinite]` graphs. -/
theorem tsum_bondTwoPoint_le_of_lt_one_of_locallyFinite (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (hΔ : 2 ≤ Δ) {p : unitInterval} (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    ∑' u : V, G.bondTwoPoint p v u ≤
      1 + (Δ : ℝ) * (p : ℝ) / (1 - ((Δ : ℝ) - 1) * (p : ℝ)) :=
  tsum_bondTwoPoint_le_of_lt_one (fun _ ↦ Set.toFinite _) (G.ncard_le_of_degree_le hdeg) hΔ hsub v

/-- Subcritical extended-real susceptibility bound on `[G.LocallyFinite]` graphs. -/
theorem bondSusceptibility_le_of_lt_one_of_locallyFinite (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (hΔ : 2 ≤ Δ) {p : unitInterval} (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    G.bondSusceptibility p v ≤
      ENNReal.ofReal (1 + (Δ : ℝ) * (p : ℝ) / (1 - ((Δ : ℝ) - 1) * (p : ℝ))) :=
  bondSusceptibility_le_of_lt_one (fun _ ↦ Set.toFinite _) (G.ncard_le_of_degree_le hdeg) hΔ hsub v

/-- Finiteness of subcritical susceptibility on `[G.LocallyFinite]` graphs. -/
theorem bondSusceptibility_lt_top_of_lt_one_of_locallyFinite (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (hΔ : 2 ≤ Δ) {p : unitInterval} (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    G.bondSusceptibility p v < ⊤ :=
  bondSusceptibility_lt_top_of_lt_one (fun _ ↦ Set.toFinite _)
    (G.ncard_le_of_degree_le hdeg) hΔ hsub v

/-- Subcritical vanishing of `bondTheta` on countable `[G.LocallyFinite]` graphs. -/
theorem bondTheta_eq_zero_of_lt_one_of_locallyFinite [Countable V] (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (hΔ : 2 ≤ Δ) {p : unitInterval} (hsub : ((Δ : ℝ) - 1) * (p : ℝ) < 1) (v : V) :
    G.bondTheta p v = 0 :=
  bondTheta_eq_zero_of_lt_one (fun _ ↦ Set.toFinite _) (G.ncard_le_of_degree_le hdeg) hΔ hsub v

/-- Hammersley's critical lower bound on countable `[G.LocallyFinite]` graphs. -/
theorem one_div_sub_one_le_bondCritProb_of_locallyFinite [Countable V]
    (hdeg : ∀ x : V, G.degree x ≤ Δ) (hΔ : 2 ≤ Δ) (v : V) :
    (1 : ℝ) / ((Δ : ℝ) - 1) ≤ G.bondCritProb v :=
  one_div_sub_one_le_bondCritProb (fun _ ↦ Set.toFinite _) (G.ncard_le_of_degree_le hdeg) hΔ v

end LocallyFiniteSubcritical

/-! ### Critical probability in 1D and Hammersley bounds on $\mathbb{Z}^d$ -/

section IntegerLatticeBounds

/-- **Hammersley's lower bound on $\mathbb{Z}^d$**: for every integer $d \ge 1$ and lattice site
$x \in \mathbb{Z}^d$, $1 / (2d - 1) \le p_c^{\mathrm{bond}}(\mathbb{Z}^d, x)$. -/
theorem one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ℤ) :
    (1 : ℝ) / (2 * (d : ℝ) - 1) ≤ (intLatticeGraph d).bondCritProb x := by
  have h := one_div_sub_one_le_bondCritProb_of_locallyFinite (intLatticeGraph d)
    (Δ := 2 * d) (fun y ↦ (intLatticeGraph_degree y).le) (by omega) x
  simpa [Nat.cast_mul] using h

private lemma mul_lt_one_of_lt_inv_two_mul_sub_one {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) :
    (((2 * d : ℕ) : ℝ) - 1) * (p : ℝ) < 1 := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  simpa [Nat.cast_mul] using (lt_div_iff₀' hpos).mp hp

/-- For $d \ge 1$ and $p < 1 / (2d - 1)$, `bondTheta` vanishes on `intLatticeGraph d`. -/
theorem intLatticeGraph_bondTheta_eq_zero_of_lt {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) (x : Fin d → ℤ) :
    (intLatticeGraph d).bondTheta p x = 0 :=
  bondTheta_eq_zero_of_lt_one_of_locallyFinite (intLatticeGraph d) (Δ := 2 * d)
    (fun y ↦ (intLatticeGraph_degree y).le) (by omega)
    (mul_lt_one_of_lt_inv_two_mul_sub_one hd hp) x

/-- For $d \ge 1$ and $p < 1 / (2d - 1)$, two-point connectivity on `intLatticeGraph d` is
summable. -/
theorem summable_intLatticeGraph_bondTwoPoint_of_lt {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) (x : Fin d → ℤ) :
    Summable (fun y : Fin d → ℤ ↦ (intLatticeGraph d).bondTwoPoint p x y) :=
  summable_bondTwoPoint_of_lt_one_of_locallyFinite (intLatticeGraph d) (Δ := 2 * d)
    (fun y ↦ (intLatticeGraph_degree y).le) (by omega)
    (mul_lt_one_of_lt_inv_two_mul_sub_one hd hp) x

/-- For $d \ge 1$ and $p < 1 / (2d - 1)$, the real series of two-point connectivities on
`intLatticeGraph d` is bounded by $1 + 2dp / (1 - (2d - 1)p)$. -/
theorem tsum_intLatticeGraph_bondTwoPoint_le_of_lt {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) (x : Fin d → ℤ) :
    ∑' y : Fin d → ℤ, (intLatticeGraph d).bondTwoPoint p x y ≤
      1 + 2 * (d : ℝ) * (p : ℝ) / (1 - (2 * (d : ℝ) - 1) * (p : ℝ)) := by
  have h := tsum_bondTwoPoint_le_of_lt_one_of_locallyFinite (intLatticeGraph d) (Δ := 2 * d)
    (fun y ↦ (intLatticeGraph_degree y).le) (by omega)
    (mul_lt_one_of_lt_inv_two_mul_sub_one hd hp) x
  simpa [Nat.cast_mul, mul_assoc] using h

/-- For $d \ge 1$ and $p < 1 / (2d - 1)$, the bond susceptibility on `intLatticeGraph d` satisfies
$\chi_{\mathbb{Z}^d, p}^{\mathrm{bond}}(x) \le 1 + \frac{2dp}{1 - (2d - 1)p}$. -/
theorem intLatticeGraph_bondSusceptibility_le_of_lt {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) (x : Fin d → ℤ) :
    (intLatticeGraph d).bondSusceptibility p x ≤
      ENNReal.ofReal (1 + 2 * (d : ℝ) * (p : ℝ) / (1 - (2 * (d : ℝ) - 1) * (p : ℝ))) := by
  have h := bondSusceptibility_le_of_lt_one_of_locallyFinite (intLatticeGraph d) (Δ := 2 * d)
    (fun y ↦ (intLatticeGraph_degree y).le) (by omega)
    (mul_lt_one_of_lt_inv_two_mul_sub_one hd hp) x
  simpa [Nat.cast_mul, mul_assoc] using h

/-- For $d \ge 1$ and $p < 1 / (2d - 1)$, `bondSusceptibility` on `intLatticeGraph d` is finite. -/
theorem intLatticeGraph_bondSusceptibility_lt_top_of_lt {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) (x : Fin d → ℤ) :
    (intLatticeGraph d).bondSusceptibility p x < ⊤ :=
  (intLatticeGraph_bondSusceptibility_le_of_lt hd hp x).trans_lt ENNReal.ofReal_lt_top

/-- On the 1D integer lattice $\mathbb{Z}^1$, $\theta_{\mathbb{Z}^1}^{\mathrm{bond}}(p, x) = 0$
for every $p \in [0, 1)$. -/
theorem intLatticeGraph_one_bondTheta_eq_zero_of_lt_one {p : unitInterval} (hp : (p : ℝ) < 1)
    (x : Fin 1 → ℤ) : (intLatticeGraph 1).bondTheta p x = 0 :=
  intLatticeGraph_bondTheta_eq_zero_of_lt le_rfl (by norm_num; exact hp) x

/-- On the 1D integer lattice $\mathbb{Z}^1$, $\theta_{\mathbb{Z}^1}^{\mathrm{bond}}(1, x) = 1$. -/
@[simp] theorem intLatticeGraph_one_bondTheta_one (x : Fin 1 → ℤ) :
    (intLatticeGraph 1).bondTheta 1 x = 1 := by
  have _ : Infinite (Fin 1 → ℤ) :=
    Infinite.of_injective (fun n : ℤ ↦ fun _ : Fin 1 ↦ n) fun _ _ h ↦ congr_fun h 0
  exact (intLatticeGraph 1).bondTheta_one_of_infinite
    (Set.infinite_univ.mono fun y _ ↦ (connected_intLatticeGraph 1) x y)

/-- **Exact critical probability of 1D bond percolation**:
$p_c^{\mathrm{bond}}(\mathbb{Z}^1, x) = 1$ for every $x \in \mathbb{Z}^1$. -/
@[simp] theorem intLatticeGraph_one_bondCritProb (x : Fin 1 → ℤ) :
    (intLatticeGraph 1).bondCritProb x = 1 := by
  have hle := one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb le_rfl x
  norm_num at hle
  exact le_antisymm ((intLatticeGraph 1).bondCritProb_mem_Icc x).2 hle

end IntegerLatticeBounds

/-! ### Non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

/-- Positive and boundary-sharpness witness on `intLatticeGraph 1`: at $p = 1/2$ (where
$(\Delta - 1) p = 1/2 < 1$), two-point connectivity is positive, susceptibility is at most
$3 < \infty$, and `bondTheta` vanishes; at $p = 1$ ($(\Delta - 1) p = 1$), `bondTheta` equals $1$
and `bondSusceptibility` diverges to $\top$. -/
theorem exists_nontrivial_subcritical_and_critical_intLattice_witness :
    ∃ p : unitInterval,
      0 < (intLatticeGraph 1).bondTwoPoint p 0 (fun _ ↦ 1) ∧
      (intLatticeGraph 1).bondSusceptibility p 0 ≤ ENNReal.ofReal 3 ∧
      (intLatticeGraph 1).bondTheta p 0 = 0 ∧
      (intLatticeGraph 1).bondTheta 1 0 = 1 ∧
      (intLatticeGraph 1).bondSusceptibility 1 0 = ⊤ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlt : (half : ℝ) < 1 / (2 * ((1 : ℕ) : ℝ) - 1) := by norm_num [half]
  refine ⟨half, ?_, ?_, intLatticeGraph_one_bondTheta_eq_zero_of_lt_one (by norm_num [half]) 0,
    intLatticeGraph_one_bondTheta_one 0,
    bondSusceptibility_eq_top_of_bondTheta_ne_zero (by simp)⟩
  · exact (pow_pos (by norm_num [half]) _).trans_le
      ((intLatticeGraph 1).pow_dist_le_bondTwoPoint half
        ((connected_intLatticeGraph 1) 0 (fun _ ↦ 1)))
  · exact (intLatticeGraph_bondSusceptibility_le_of_lt le_rfl hlt 0).trans
      (le_of_eq (congrArg ENNReal.ofReal (by norm_num [half])))

/-- Active non-vacuity witness for the Simon–Lieb cut inequality on `⊤ : SimpleGraph (Fin 3)` with
cut $S = \{0, 1\}$, $u = 0 \in S$, and $v = 2 \notin S$ at $p = 1/2$. -/
theorem exists_nontrivial_simon_lieb_witness :
    ∃ (p : unitInterval) (S : Finset (Fin 3)) (hu : (0 : Fin 3) ∈ S),
      (2 : Fin 3) ∉ S ∧ 0 < (⊤ : SimpleGraph (Fin 3)).bondTwoPoint p 0 2 ∧
      (⊤ : SimpleGraph (Fin 3)).bondTwoPoint p 0 2 ≤
        (p : ℝ) * ∑ x ∈ S.attach,
          ∑ y ∈ (Finset.univ \ S).filter ((⊤ : SimpleGraph (Fin 3)).Adj x.val ·),
            ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))).bondTwoPoint p ⟨0, hu⟩ x *
              (⊤ : SimpleGraph (Fin 3)).bondTwoPoint p y 2 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩; let S : Finset (Fin 3) := {0, 1}
  have hu : (0 : Fin 3) ∈ S := by decide
  have hv : (2 : Fin 3) ∉ S := by decide
  refine ⟨half, S, hu, hv, ?_,
    (⊤ : SimpleGraph (Fin 3)).bondTwoPoint_le_mul_sum_induce half S hu hv⟩
  exact (pow_pos (by norm_num [half]) _).trans_le
    ((⊤ : SimpleGraph (Fin 3)).pow_dist_le_bondTwoPoint half (connected_top 0 2))

end NonVacuityWitnesses

end SimpleGraph
