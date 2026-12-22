module

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.StructuralDecomposition.PathNumber

/-!
# Rooted Forest Closures, Treedepth, and the Structural Parameter Hierarchy

This module develops ancestor orders, comparability closures, and depths of rooted forests with
treedepth decompositions and the treedepth invariant of finite simple graphs under standard Lean
axioms, proving hereditary and component reductions, vertex-deletion bounds, and tight
inequalities relating clique number, pathwidth, treedepth, and path number.

## Main declarations

* `SimpleGraph.IsForestAncestor`, `SimpleGraph.rootedForestClosure`,
  `SimpleGraph.rootedForestDepth`: ancestor order, comparability closure, and vertex depth.
* `SimpleGraph.IsTreedepthDecomposition`, `SimpleGraph.HasTreedepthLe`, `SimpleGraph.treedepth`:
  treedepth decompositions, bounded-treedepth predicates, attainment, and boundary values.
* `SimpleGraph.treedepth_induce_le`, `SimpleGraph.treedepth_sum`,
  `SimpleGraph.treedepth_eq_iSup_connectedComponent`,
  `SimpleGraph.treedepth_le_induce_compl_add_ncard`: hereditary, component, and deletion laws.
* `SimpleGraph.cliqueNum_le_pathwidth_add_one`, `SimpleGraph.pathwidth_add_one_le_treedepth`,
  `SimpleGraph.treedepth_top`, `SimpleGraph.treedepth_le_pathNumber`,
  `SimpleGraph.pathNumber_le_two_pow_treedepth_sub_one`: structural parameter inequalities.

## References

* Maria Chudnovsky, Julien Codsi, Matjaž Krnc, Martin Milanič, *Excluding paths and bicliques*,
  arXiv:2607.13995 (2026) (source licensed under CC BY 4.0).
-/

public section
namespace SimpleGraph
section AncestorsAndClosure
variable {V : Type*} {F : SimpleGraph V} {roots : Set V}
/-- Vertex `u` is an ancestor of `v` in `(F, roots)` if an iterate of `forestParent` hits `u`. -/
def IsForestAncestor (hF : F.IsRootedForest roots) (u v : V) : Prop :=
  ∃ k : ℕ, (hF.forestParent)^[k] v = u

/-- Dot-notation projection alias for `SimpleGraph.IsForestAncestor` on `IsRootedForest`. -/
abbrev IsRootedForest.IsForestAncestor (hF : F.IsRootedForest roots) (u v : V) : Prop :=
  SimpleGraph.IsForestAncestor hF u v

/-- Definitional unfolding of `SimpleGraph.IsForestAncestor`. -/
lemma isForestAncestor_def (hF : F.IsRootedForest roots) (u v : V) :
    IsForestAncestor hF u v = (∃ k : ℕ, (hF.forestParent)^[k] v = u) := by rfl

/-- Equivalence unfolding `SimpleGraph.IsForestAncestor`. -/
@[simp, grind =] lemma isForestAncestor_iff {hF : F.IsRootedForest roots} {u v : V} :
    IsForestAncestor hF u v ↔ ∃ k : ℕ, (hF.forestParent)^[k] v = u := by rfl

private lemma rootOf_forestParent (hF : F.IsRootedForest roots) (v : V) :
    hF.rootOf (hF.forestParent v) = hF.rootOf v := by
  by_cases hv : v ∈ roots; · rw [hF.forestParent_of_mem_roots hv]
  exact (hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hv)).symm

private lemma rootOf_iterate_forestParent (hF : F.IsRootedForest roots) (k : ℕ) (v : V) :
    hF.rootOf ((hF.forestParent)^[k] v) = hF.rootOf v := by
  induction k with
  | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', rootOf_forestParent, ih]

private lemma eq_of_reachable_of_dist_eq_zero {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) (hd : G.dist u v = 0) : u = v :=
  Walk.eq_of_length_eq_zero (hr.exists_walk_length_eq_dist.choose_spec.trans hd)

private lemma dist_iterate_forestParent (hF : F.IsRootedForest roots) (k : ℕ) (v : V) :
    F.dist ((hF.forestParent)^[k] v) (hF.rootOf v) = F.dist v (hF.rootOf v) - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']; set u := (hF.forestParent)^[k] v
    have hru := rootOf_iterate_forestParent hF k v; by_cases hu : u ∈ roots
    · have hueq : u = hF.rootOf v := (hF.rootOf_eq_of_mem_roots hu).symm.trans hru
      have hd0 : F.dist u (hF.rootOf v) = 0 := by rw [hueq, dist_self]
      rw [hF.forestParent_of_mem_roots hu]; omega
    · have hd := hF.dist_forestParent_add_one hu; rw [hru] at hd; omega

private lemma iterate_forestParent_dist (hF : F.IsRootedForest roots) (v : V) :
    (hF.forestParent)^[F.dist v (hF.rootOf v)] v = hF.rootOf v := by
  set u := (hF.forestParent)^[F.dist v (hF.rootOf v)] v
  have hru : hF.rootOf u = hF.rootOf v := rootOf_iterate_forestParent hF _ v
  have hd : F.dist u (hF.rootOf u) = 0 := by rw [hru, dist_iterate_forestParent, Nat.sub_self]
  exact (eq_of_reachable_of_dist_eq_zero (hF.reachable_rootOf u) hd).trans hru

private lemma iterate_forestParent_of_mem_roots (hF : F.IsRootedForest roots) {r : V}
    (hr : r ∈ roots) (k : ℕ) : (hF.forestParent)^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hF.forestParent_of_mem_roots hr]

/-- Every vertex is an ancestor of itself in a rooted forest. -/
theorem isForestAncestor_self (hF : F.IsRootedForest roots) (v : V) :
    hF.IsForestAncestor v v := ⟨0, rfl⟩

/-- Transitivity of the ancestor relation in a rooted forest. -/
theorem IsForestAncestor.trans {hF : F.IsRootedForest roots} {u v w : V}
    (huv : hF.IsForestAncestor u v) (hvw : hF.IsForestAncestor v w) :
    hF.IsForestAncestor u w := by
  rcases huv with ⟨k₁, rfl⟩; rcases hvw with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, Function.iterate_add_apply _ k₁ k₂ w⟩

/-- Ancestor-comparable vertices share the same component root. -/
theorem IsForestAncestor.rootOf_eq {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsForestAncestor u v) : hF.rootOf u = hF.rootOf v := by
  rcases h with ⟨k, rfl⟩; exact rootOf_iterate_forestParent hF k v

/-- Every ancestor `u` of `v` lies no farther from `hF.rootOf v` than `v`. -/
theorem IsForestAncestor.dist_le {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsForestAncestor u v) : F.dist u (hF.rootOf v) ≤ F.dist v (hF.rootOf v) := by
  rcases h with ⟨k, rfl⟩; rw [dist_iterate_forestParent]; exact Nat.sub_le _ _

private lemma IsForestAncestor.iterate_dist_sub_eq {hF : F.IsRootedForest roots} {u v : V}
    (h : hF.IsForestAncestor u v) :
    (hF.forestParent)^[F.dist v (hF.rootOf v) - F.dist u (hF.rootOf v)] v = u := by
  rcases h with ⟨k, rfl⟩; rw [dist_iterate_forestParent]
  rcases le_total k (F.dist v (hF.rootOf v)) with hle | hle
  · rw [show F.dist v (hF.rootOf v) - (F.dist v (hF.rootOf v) - k) = k by omega]
  · rw [Nat.sub_eq_zero_of_le hle, Nat.sub_zero, iterate_forestParent_dist]
    conv_rhs => rw [show k = (k - F.dist v (hF.rootOf v)) + F.dist v (hF.rootOf v) by omega,
      Function.iterate_add_apply, iterate_forestParent_dist]
    exact (iterate_forestParent_of_mem_roots hF (hF.rootOf_mem_roots v) _).symm

/-- Antisymmetry of the ancestor relation in a rooted forest. -/
theorem IsForestAncestor.antisymm {hF : F.IsRootedForest roots} {u v : V}
    (huv : hF.IsForestAncestor u v) (hvu : hF.IsForestAncestor v u) : u = v := by
  have hdeq := le_antisymm huv.dist_le (huv.rootOf_eq ▸ hvu.dist_le)
  have hit := huv.iterate_dist_sub_eq; rw [hdeq, Nat.sub_self] at hit; exact hit.symm

/-- Linearity of the ancestors of any fixed vertex `v` in a rooted forest. -/
theorem IsForestAncestor.total {hF : F.IsRootedForest roots} {u₁ u₂ v : V}
    (h₁ : hF.IsForestAncestor u₁ v) (h₂ : hF.IsForestAncestor u₂ v) :
    hF.IsForestAncestor u₁ u₂ ∨ hF.IsForestAncestor u₂ u₁ := by
  rcases h₁ with ⟨k₁, rfl⟩; rcases h₂ with ⟨k₂, rfl⟩; rcases le_total k₁ k₂ with hle | hle
  · exact .inr ⟨k₂ - k₁, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩
  · exact .inl ⟨k₁ - k₂, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩

/-- The component root `hF.rootOf v` is an ancestor of `v` in `(F, roots)`. -/
theorem IsRootedForest.isForestAncestor_rootOf (hF : F.IsRootedForest roots) (v : V) :
    hF.IsForestAncestor (hF.rootOf v) v := ⟨_, iterate_forestParent_dist hF v⟩

private noncomputable def walkToRootOfDist (hF : F.IsRootedForest roots) :
    ∀ (d : ℕ) (v : V), F.dist v (hF.rootOf v) = d →
      {q : F.Walk v (hF.rootOf v) // q.IsPath ∧ q.length = d ∧
        ∀ u : V, u ∈ q.support ↔ hF.IsForestAncestor u v}
  | 0, v, hd => by
    have hveq := eq_of_reachable_of_dist_eq_zero (hF.reachable_rootOf v) hd
    refine ⟨Walk.nil.copy rfl hveq, (Walk.isPath_copy Walk.nil rfl hveq).mpr Walk.IsPath.nil,
      by simp, fun u ↦ ?_⟩
    simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton]
    exact ⟨fun hu ↦ hu ▸ isForestAncestor_self hF v, fun ⟨k, hk⟩ ↦
      hk.symm.trans (iterate_forestParent_of_mem_roots hF (hveq ▸ hF.rootOf_mem_roots v) k)⟩
  | d + 1, v, hd => by
    have hv : v ∉ roots := fun hm ↦ by rw [hF.rootOf_eq_of_mem_roots hm, dist_self] at hd; omega
    have hroot := rootOf_forestParent hF v
    have hd' : F.dist (hF.forestParent v) (hF.rootOf (hF.forestParent v)) = d := by
      have hstep := hF.dist_forestParent_add_one hv; rw [hroot]; omega
    obtain ⟨q', hqp', hqlen', hqmem'⟩ := walkToRootOfDist hF d (hF.forestParent v) hd'
    let q := Walk.cons (hF.adj_forestParent_of_notMem_roots hv) (q'.copy rfl hroot)
    have hmem : ∀ u : V, u ∈ q.support ↔ hF.IsForestAncestor u v := fun u ↦ by
      simp only [q, Walk.support_cons, List.mem_cons, Walk.support_copy, hqmem',
        isForestAncestor_iff]
      exact ⟨fun h ↦ h.elim (⟨0, ·.symm⟩) fun ⟨k, hk⟩ ↦
          ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩,
        fun ⟨k, hk⟩ ↦ match k, hk with
          | 0, hk => .inl hk.symm
          | k + 1, hk => .inr ⟨k, by simpa [Function.iterate_succ_apply] using hk⟩⟩
    have hv_not : v ∉ (q'.copy rfl hroot).support := by
      rw [Walk.support_copy, hqmem']; intro hanc; have hle := hanc.dist_le; rw [hroot] at *; omega
    exact ⟨q, Walk.IsPath.cons ((Walk.isPath_copy q' rfl hroot).mpr hqp') hv_not,
      by simp [q, hqlen'], hmem⟩

private lemma eq_walkToRoot_reverse (hF : F.IsRootedForest roots) {v : V}
    {p : F.Walk (hF.rootOf v) v} (hp : p.IsPath) :
    p = (walkToRootOfDist hF (F.dist v (hF.rootOf v)) v rfl).val.reverse := by
  have _ := hF.isAcyclic.subsingleton_path (hF.rootOf v) v
  exact congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : F.Path _ _)
    ⟨_, (walkToRootOfDist hF _ v rfl).property.1.reverse⟩)

/-- Vertex `u` is an ancestor of `v` iff `u` lies on the unique path from `hF.rootOf v` to `v`. -/
theorem IsRootedForest.isForestAncestor_iff_mem_path (hF : F.IsRootedForest roots) {u v : V}
    {p : F.Walk (hF.rootOf v) v} (hp : p.IsPath) : hF.IsForestAncestor u v ↔ u ∈ p.support := by
  rw [eq_walkToRoot_reverse hF hp, Walk.support_reverse, List.mem_reverse,
    (walkToRootOfDist hF _ v rfl).property.2.2]

/-- Comparability *closure* of `(F, roots)` making distinct comparable vertices adjacent. -/
def rootedForestClosure (hF : F.IsRootedForest roots) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (hF.IsForestAncestor u v ∨ hF.IsForestAncestor v u)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.rootedForestClosure`. -/
lemma rootedForestClosure_def (hF : F.IsRootedForest roots) : rootedForestClosure hF =
    { Adj := fun u v ↦ u ≠ v ∧ (hF.IsForestAncestor u v ∨ hF.IsForestAncestor v u)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency characterization in `SimpleGraph.rootedForestClosure`. -/
@[simp, grind =] lemma rootedForestClosure_adj (hF : F.IsRootedForest roots) {u v : V} :
    (rootedForestClosure hF).Adj u v ↔
      u ≠ v ∧ (hF.IsForestAncestor u v ∨ hF.IsForestAncestor v u) := by rfl

/-- Every rooted forest is a spanning subgraph of its ancestor closure. -/
theorem le_rootedForestClosure (hF : F.IsRootedForest roots) : F ≤ rootedForestClosure hF := by
  intro u v huv; refine ⟨huv.ne, ?_⟩; let w := hF.edgeEquivNonRoot ⟨s(u, v), huv⟩
  have hsym : (s(w.val, hF.forestParent w.val) : Sym2 V) = s(u, v) := by
    rw [← hF.edgeEquivNonRoot_symm_apply w, Equiv.symm_apply_apply]
  exact (Sym2.eq_iff.mp hsym).imp (fun ⟨hwv, hpu⟩ ↦ ⟨1, hwv ▸ hpu⟩)
    (fun ⟨hwu, hp⟩ ↦ ⟨1, hwu ▸ hp⟩) |>.symm

/-- `(F, roots)` is a *treedepth decomposition* of `G` when `G ≤ rootedForestClosure hF`. -/
def IsTreedepthDecomposition (G F : SimpleGraph V) (roots : Set V) : Prop :=
  ∃ hF : F.IsRootedForest roots, G ≤ rootedForestClosure hF

/-- Definitional unfolding of `SimpleGraph.IsTreedepthDecomposition`. -/
lemma isTreedepthDecomposition_def (G F : SimpleGraph V) (roots : Set V) :
    G.IsTreedepthDecomposition F roots =
      (∃ hF : F.IsRootedForest roots, G ≤ rootedForestClosure hF) := by rfl

/-- Equivalence unfolding `SimpleGraph.IsTreedepthDecomposition`. -/
@[simp, grind =] lemma isTreedepthDecomposition_iff {G F : SimpleGraph V} {roots : Set V} :
    G.IsTreedepthDecomposition F roots ↔
      ∃ hF : F.IsRootedForest roots, G ≤ rootedForestClosure hF := by rfl
end AncestorsAndClosure

section TreedepthTheory
universe u
variable {V : Type u} {W : Type*}
/-- Depth `⨆ v : V, (F.dist v (hF.rootOf v) + 1)` of a finite rooted forest `(F, roots)`. -/
@[nolint unusedArguments] noncomputable def rootedForestDepth [Finite V] {F : SimpleGraph V}
    {roots : Set V} (hF : F.IsRootedForest roots) : ℕ := ⨆ v : V, (F.dist v (hF.rootOf v) + 1)

/-- Definitional unfolding of `SimpleGraph.rootedForestDepth`. -/
lemma rootedForestDepth_def [Finite V] {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) :
    rootedForestDepth hF = ⨆ v : V, (F.dist v (hF.rootOf v) + 1) := by rfl

/-- On an empty vertex type, every rooted forest has depth `0`. -/
@[simp] theorem rootedForestDepth_of_isEmpty [IsEmpty V] {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) : rootedForestDepth hF = 0 := by simp [rootedForestDepth_def]

/-- Every vertex `v` satisfies `F.dist v (hF.rootOf v) + 1 ≤ rootedForestDepth hF`. -/
theorem dist_rootOf_add_one_le_rootedForestDepth [Finite V] {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v : V) :
    F.dist v (hF.rootOf v) + 1 ≤ rootedForestDepth hF := by
  rw [rootedForestDepth_def]
  exact le_ciSup (f := fun w : V ↦ F.dist w (hF.rootOf w) + 1) (Set.toFinite _).bddAbove v

/-- Depth of a finite rooted forest as supremum of vertex counts of simple paths from `roots`. -/
theorem rootedForestDepth_eq_sSup_path_length [Finite V] {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) : rootedForestDepth hF =
      sSup {m : ℕ | ∃ (r : V) (_ : r ∈ roots) (v : V) (p : F.Walk r v),
        p.IsPath ∧ p.support.length = m} := by
  set S := {m : ℕ | ∃ (r : V) (_ : r ∈ roots) (v : V) (p : F.Walk r v),
    p.IsPath ∧ p.support.length = m}
  rcases isEmpty_or_nonempty V with _ | hNE
  · have hS : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨r, _⟩ ↦ isEmptyElim r
    simp [hS]
  · have _ : Nonempty V := hNE; let ⟨v₀⟩ := hNE; let _ : Fintype V := Fintype.ofFinite V
    have hbdd : BddAbove S :=
      ⟨Fintype.card V, fun _ ⟨_, _, _, _, hp, hm⟩ ↦ hm ▸ hp.support_nodup.length_le_card⟩
    have hmem_v : ∀ v : V, F.dist v (hF.rootOf v) + 1 ∈ S := fun v ↦ by
      obtain ⟨q, hqp, hqlen, _⟩ := walkToRootOfDist hF (F.dist v (hF.rootOf v)) v rfl
      exact ⟨hF.rootOf v, hF.rootOf_mem_roots v, v, q.reverse, hqp.reverse,
        by rw [Walk.support_reverse, List.length_reverse, Walk.length_support, hqlen]⟩
    rw [rootedForestDepth_def]
    refine le_antisymm (ciSup_le fun v ↦ le_csSup hbdd (hmem_v v)) (csSup_le ⟨_, hmem_v v₀⟩ ?_)
    rintro _ ⟨r, hr, v, p, hp, rfl⟩
    have hr_eq : hF.rootOf v = r :=
      ((hF.existsUnique_root (F.connectedComponentMk v)).choose_spec.2
        r ⟨hr, ConnectedComponent.sound ⟨p⟩⟩).symm
    have hp_eq := eq_walkToRoot_reverse hF ((Walk.isPath_copy p hr_eq.symm rfl).mpr hp)
    have hlen : p.support.length = F.dist v (hF.rootOf v) + 1 := by
      calc p.support.length = (p.copy hr_eq.symm rfl).support.length := by simp
        _ = _ := by rw [hp_eq, Walk.support_reverse, List.length_reverse, Walk.length_support,
          (walkToRootOfDist hF _ v rfl).property.2.1]
    rw [hlen, ← rootedForestDepth_def]; exact dist_rootOf_add_one_le_rootedForestDepth hF v

/-- `G` has *treedepth at most `d`* if some `(F, roots)` covers `G` with depth at most `d`. -/
def HasTreedepthLe [Finite V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (F : SimpleGraph V) (roots : Set V) (hF : F.IsRootedForest roots),
    G ≤ rootedForestClosure hF ∧ rootedForestDepth hF ≤ d

/-- Definitional unfolding of `SimpleGraph.HasTreedepthLe`. -/
lemma hasTreedepthLe_def [Finite V] (G : SimpleGraph V) (d : ℕ) : G.HasTreedepthLe d =
    (∃ (F : SimpleGraph V) (roots : Set V) (hF : F.IsRootedForest roots),
      G ≤ rootedForestClosure hF ∧ rootedForestDepth hF ≤ d) := by rfl

/-- Equivalence unfolding `SimpleGraph.HasTreedepthLe`. -/
@[simp, grind =] lemma hasTreedepthLe_iff [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.HasTreedepthLe d ↔ ∃ (F : SimpleGraph V) (roots : Set V) (hF : F.IsRootedForest roots),
      G ≤ rootedForestClosure hF ∧ rootedForestDepth hF ≤ d := by rfl

/-- Upward monotonicity of `SimpleGraph.HasTreedepthLe` in `d`. -/
theorem HasTreedepthLe.mono [Finite V] {G : SimpleGraph V} {d₁ d₂ : ℕ} (h : G.HasTreedepthLe d₁)
    (hd : d₁ ≤ d₂) : G.HasTreedepthLe d₂ :=
  let ⟨F, R, hF, hle, hdepth⟩ := h; ⟨F, R, hF, hle, hdepth.trans hd⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasTreedepthLe`. -/
theorem HasTreedepthLe.anti [Finite V] {G₁ G₂ : SimpleGraph V} {d : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasTreedepthLe d) : G₁.HasTreedepthLe d :=
  let ⟨F, R, hF, hle₂, hdepth⟩ := h; ⟨F, R, hF, hle.trans hle₂, hdepth⟩

private lemma forestParent_congr_roots {U : Type*} {F : SimpleGraph U} {R₁ R₂ : Set U}
    (h₁ : F.IsRootedForest R₁) (h₂ : F.IsRootedForest R₂) (hR : R₁ = R₂) :
    h₁.forestParent = h₂.forestParent := by subst hR; congr!

private lemma exists_isRootedForest_of_rank_step {U : Type*} {p : U → U} {rank : U → ℕ}
    (hrank : ∀ v : U, p v = v ∨ rank (p v) + 1 ≤ rank v) :
    ∃ hFp : (graphOfParentMap p).IsRootedForest {r : U | p r = r},
      hFp.forestParent = p ∧ ∀ v : U, (graphOfParentMap p).dist v (hFp.rootOf v) ≤ rank v := by
  classical
  have hreach_fix : ∀ n v, rank v ≤ n → ∃ k, p (p^[k] v) = p^[k] v := fun n ↦ by
    induction n with
    | zero => exact fun v _ ↦ ⟨0, (hrank v).resolve_right (by omega)⟩
    | succ n ih => exact fun v _ ↦ (hrank v).elim (⟨0, ·⟩) fun hlt ↦
      let ⟨k, hk⟩ := ih (p v) (by omega); ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  let pOpt : Option U → Option U | none => none | some v => if p v = v then none else some (p v)
  have hpOpt_reach : ∀ x : Option U, ∃ k : ℕ, pOpt^[k] x = none := by
    rintro (_ | v); · exact ⟨0, rfl⟩
    have haux : ∀ m u, p (p^[m] u) = p^[m] u → ∃ t, pOpt^[t] (some u) = none := fun m ↦ by
      induction m with
      | zero => exact fun u (hu : p u = u) ↦ ⟨1, by simp [pOpt, hu]⟩
      | succ m ih =>
        intro u hu; by_cases hpu : p u = u; · exact ⟨1, by simp [pOpt, hpu]⟩
        obtain ⟨t, ht⟩ := ih (p u) (by rwa [← Function.iterate_succ_apply])
        exact ⟨t + 1, by rw [Function.iterate_succ_apply]; simpa [pOpt, hpu] using ht⟩
    obtain ⟨k, hkfix⟩ := hreach_fix (rank v) v le_rfl; exact haux k v hkfix
  have hcomap : (graphOfParentMap pOpt).comap Option.some = graphOfParentMap p := by
    ext u v; simp only [comap_adj, graphOfParentMap_adj, Option.some.injEq, ne_eq, pOpt]
    by_cases hpu : p u = u <;> by_cases hpv : p v = v <;> simp [hpu, hpv] <;> tauto
  have hFp : (graphOfParentMap p).IsRootedForest {r : U | p r = r} := by
    have h0 := isRootedForest_of_optionTree (isTree_graphOfParentMap rfl hpOpt_reach)
    have hroots : {r : U | (graphOfParentMap pOpt).Adj none (some r)} = {r : U | p r = r} := by
      ext r; simp [graphOfParentMap_adj, pOpt]
    rwa [hcomap, hroots] at h0
  have hstep_all : ∀ d v, (graphOfParentMap p).dist v (hFp.rootOf v) = d →
      hFp.forestParent v = p v ∧ d ≤ rank v := fun d ↦ by
    induction d with
    | zero =>
      intro v hd; have hpv : p v = v :=
        (eq_of_reachable_of_dist_eq_zero (hFp.reachable_rootOf v) hd) ▸ hFp.rootOf_mem_roots v
      exact ⟨(hFp.forestParent_of_mem_roots hpv).trans hpv.symm, Nat.zero_le _⟩
    | succ d ih =>
      intro v hd; have hpv : v ∉ {r : U | p r = r} := fun hm ↦ by
        rw [hFp.rootOf_eq_of_mem_roots hm, dist_self] at hd; omega
      set w := hFp.forestParent v; have hroot_w := rootOf_forestParent hFp v
      have hdw : (graphOfParentMap p).dist w (hFp.rootOf w) = d := by
        have hst : (graphOfParentMap p).dist w (hFp.rootOf v) + 1 =
          (graphOfParentMap p).dist v (hFp.rootOf v) := hFp.dist_forestParent_add_one hpv
        rw [hd] at hst; rw [hroot_w]; omega
      obtain ⟨hpar_w, hle_w⟩ := ih w hdw
      obtain ⟨hne_vw, hp_eq | hp_rev⟩ := hFp.adj_forestParent_of_notMem_roots hpv
      · have hlt := (hrank v).resolve_left hpv; have hpw : p v = w := hp_eq
        rw [hpw] at hlt; exact ⟨hpw.symm, by omega⟩
      · exfalso; have hpw_ne : w ∉ {r : U | p r = r} := fun hm ↦ hne_vw (hp_rev.symm.trans hm)
        have hst_w := hFp.dist_forestParent_add_one hpw_ne
        rw [hpar_w, hp_rev, hdw, hroot_w, hd] at hst_w; omega
  exact ⟨hFp, funext fun v ↦ (hstep_all _ v rfl).1, fun v ↦ (hstep_all _ v rfl).2⟩

private lemma isForestAncestor_map_of_parent_comm {V₁ V₂ : Type*}
    {F₁ : SimpleGraph V₁} {R₁ : Set V₁} {F₂ : SimpleGraph V₂} {R₂ : Set V₂}
    (hF₁ : F₁.IsRootedForest R₁) (hF₂ : F₂.IsRootedForest R₂) (f : V₁ → V₂) {a b : V₁}
    (hab : hF₁.IsForestAncestor a b)
    (hcomm : ∀ z : V₁, z ∉ R₁ → hF₂.forestParent (f z) = f (hF₁.forestParent z)) :
    hF₂.IsForestAncestor (f a) (f b) := by
  set m := F₁.dist b (hF₁.rootOf b) - F₁.dist a (hF₁.rootOf b)
  have hit : ∀ j ≤ m, (hF₂.forestParent)^[j] (f b) = f ((hF₁.forestParent)^[j] b) := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ rfl
    | succ j ih =>
      intro hj; rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      refine hcomm _ fun hzR ↦ ?_
      have hdz : F₁.dist ((hF₁.forestParent)^[j] b) (hF₁.rootOf b) = 0 := by
        rw [← rootOf_iterate_forestParent hF₁ j b, hF₁.rootOf_eq_of_mem_roots hzR, dist_self]
      rw [dist_iterate_forestParent] at hdz; omega
  exact ⟨m, by rw [hit m le_rfl, hab.iterate_dist_sub_eq]⟩

private lemma Iso.hasTreedepthLe_imp [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {d : ℕ} (h : H.HasTreedepthLe d) : G.HasTreedepthLe d := by
  rcases h with ⟨F, roots, hF, hle, hdepth⟩
  let p : V → V := fun v ↦ e.symm (hF.forestParent (e v))
  let rank : V → ℕ := fun v ↦ F.dist (e v) (hF.rootOf (e v))
  have hrank : ∀ v : V, p v = v ∨ rank (p v) + 1 ≤ rank v := fun v ↦ by
    by_cases hv : e v ∈ roots; · exact .inl (by simp [p, hF.forestParent_of_mem_roots hv])
    refine .inr ?_; dsimp [p, rank]
    rw [e.apply_symm_apply, rootOf_forestParent hF (e v), hF.dist_forestParent_add_one hv]
  obtain ⟨hFp, hpar, hdist⟩ := exists_isRootedForest_of_rank_step hrank
  have hanc : ∀ u v : V, hF.IsForestAncestor (e u) (e v) → hFp.IsForestAncestor u v := by
    intro u v h; simpa using isForestAncestor_map_of_parent_comm hF hFp e.symm h
      fun _ _ ↦ by rw [hpar]; simp [p]
  refine ⟨graphOfParentMap p, {r | p r = r}, hFp,
    fun u v huv ↦ ⟨huv.ne, (hle (e.map_rel_iff.mpr huv)).2.imp (hanc u v) (hanc v u)⟩, ?_⟩
  rcases isEmpty_or_nonempty V with _ | _; · simp
  rw [rootedForestDepth_def]; refine (ciSup_le fun v ↦ ?_).trans hdepth
  exact (Nat.add_le_add_right (hdist v) 1).trans (dist_rootOf_add_one_le_rootedForestDepth hF _)

/-- Graph isomorphism invariance of `SimpleGraph.HasTreedepthLe`. -/
theorem Iso.hasTreedepthLe_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {d : ℕ} : G.HasTreedepthLe d ↔ H.HasTreedepthLe d :=
  ⟨e.symm.hasTreedepthLe_imp, e.hasTreedepthLe_imp⟩

private lemma isTree_isForestAncestor_root {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    (v y : U) : (hT.isRootedForest_singleton v).IsForestAncestor v y :=
  let hFT := hT.isRootedForest_singleton v
  ⟨_, (iterate_forestParent_dist hFT y).trans (Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots y))⟩

private lemma exists_tree_above_compl_singleton {U : Type*} (v : U)
    {F' : SimpleGraph ({v}ᶜ : Set U)} {R' : Set ({v}ᶜ : Set U)} (hF' : F'.IsRootedForest R') :
    ∃ (T : SimpleGraph U) (hT : T.IsTree),
      (∀ x : ({v}ᶜ : Set U), T.dist x.val v ≤ F'.dist x (hF'.rootOf x) + 1) ∧
      (∀ H : SimpleGraph U, (∀ r ∈ R', H.Adj v r.val) → F' ≤ H.induce {v}ᶜ → T ≤ H) ∧
      ∀ a b : ({v}ᶜ : Set U), hF'.IsForestAncestor a b →
        (hT.isRootedForest_singleton v).IsForestAncestor a.val b.val := by
  classical
  let p : U → U := fun x ↦ if hxv : x = v then v
    else if (⟨x, hxv⟩ : ({v}ᶜ : Set U)) ∈ R' then v else (hF'.forestParent ⟨x, hxv⟩).val
  let rank : U → ℕ := fun x ↦
    if hxv : x = v then 0 else F'.dist ⟨x, hxv⟩ (hF'.rootOf ⟨x, hxv⟩) + 1
  have hrank : ∀ x : U, p x = x ∨ rank (p x) + 1 ≤ rank x := fun x ↦ by
    by_cases hxv : x = v; · exact .inl (by simp [p, hxv])
    refine .inr ?_; by_cases hxR : (⟨x, hxv⟩ : ({v}ᶜ : Set U)) ∈ R'
    · have hp : p x = v := by simp [p, hxv, hxR]
      simp [hp, rank, hxv]
    · have hp : p x = (hF'.forestParent ⟨x, hxv⟩).val := by simp [p, hxv, hxR]
      have hp_ne : p x ≠ v := hp ▸ (hF'.forestParent ⟨x, hxv⟩).property
      have hstep := hF'.dist_forestParent_add_one hxR
      have hsub : (⟨p x, hp_ne⟩ : ({v}ᶜ : Set U)) = hF'.forestParent ⟨x, hxv⟩ := Subtype.ext hp
      simp only [rank, hp_ne, hxv, ↓reduceDIte, hsub, rootOf_forestParent hF' ⟨x, hxv⟩]; omega
  obtain ⟨hFp, hpar, hdist⟩ := exists_isRootedForest_of_rank_step hrank
  have hfix : ∀ x : U, p x = x ↔ x = v := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; simp [p]⟩; by_contra hxv
    by_cases hxR : (⟨x, hxv⟩ : ({v}ᶜ : Set U)) ∈ R'
    · exact hxv (by simpa [p, hxv, hxR] using hx.symm)
    · have hp : p x = (hF'.forestParent ⟨x, hxv⟩).val := by simp [p, hxv, hxR]
      exact (hF'.adj_forestParent_of_notMem_roots hxR).ne (Subtype.ext (hp ▸ hx).symm)
  have hT : (graphOfParentMap p).IsTree := isTree_graphOfParentMap (r := v) (by simp [p]) fun x ↦
    ⟨(graphOfParentMap p).dist x (hFp.rootOf x), by
      have hit := iterate_forestParent_dist hFp x; rw [hpar] at hit
      exact hit.trans ((hfix _).mp (hFp.rootOf_mem_roots x))⟩
  have hFT_par : (hT.isRootedForest_singleton v).forestParent = p :=
    (forestParent_congr_roots (hT.isRootedForest_singleton v) hFp (Set.ext hfix).symm).trans hpar
  refine ⟨graphOfParentMap p, hT, fun x ↦ ?_, fun H hR hF'H u w ⟨hne, hor⟩ ↦ ?_, fun a b hab ↦ ?_⟩
  · have hrv := (hfix _).mp (hFp.rootOf_mem_roots x.val)
    have hxv : x.val ≠ v := x.property; have hd1 :=
        hdist x.val; rw [hrv] at hd1; simpa [rank, hxv] using hd1
  · have hp_adj : ∀ y : U, y ≠ p y → H.Adj y (p y) := fun y hyp ↦ by
      have hyv : y ≠ v := fun h ↦ hyp (by subst h; simp [p])
      by_cases hyR : (⟨y, hyv⟩ : ({v}ᶜ : Set U)) ∈ R'
      · have hp : p y = v := by simp [p, hyv, hyR]
        exact hp ▸ (hR ⟨y, hyv⟩ hyR).symm
      · have hp : p y = (hF'.forestParent ⟨y, hyv⟩).val := by simp [p, hyv, hyR]
        rw [hp]; exact hF'H (hF'.adj_forestParent_of_notMem_roots hyR)
    exact hor.elim (fun h ↦ h ▸ hp_adj u (h ▸ hne)) (fun h ↦ (h ▸ hp_adj w (h ▸ hne.symm)).symm)
  · refine isForestAncestor_map_of_parent_comm hF' (hT.isRootedForest_singleton v) Subtype.val hab
      fun z hzR ↦ ?_
    have hzv : z.val ≠ v := z.property; rw [hFT_par]; simp [p, hzv, hzR]

private lemma hasTreedepthLe_of_induce_compl_singleton {U : Type*} [Finite U] (G : SimpleGraph U)
    (v : U) {d : ℕ} (h : (G.induce ({v}ᶜ : Set U)).HasTreedepthLe d) :
    G.HasTreedepthLe (d + 1) := by
  rcases h with ⟨F', R', hF', hGF', hd'⟩
  obtain ⟨T, hT, hdist, _, hanc⟩ := exists_tree_above_compl_singleton v hF'
  let hFT := hT.isRootedForest_singleton v; have _ : Nonempty U := ⟨v⟩
  refine ⟨T, {v}, hFT, fun x y hxy ↦ ⟨hxy.ne, ?_⟩, ?_⟩
  · by_cases hxv : x = v; · exact .inl (hxv ▸ isTree_isForestAncestor_root hT v y)
    by_cases hyv : y = v; · exact .inr (hyv ▸ isTree_isForestAncestor_root hT v x)
    exact (hGF' (show (G.induce ({v}ᶜ : Set U)).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy)).2.imp
      (hanc _ _) (hanc _ _)
  · rw [rootedForestDepth_def]; refine ciSup_le fun x ↦ ?_
    rw [Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots x)]
    by_cases hxv : x = v; · subst hxv; simp
    have h1 : T.dist x v ≤ F'.dist ⟨x, hxv⟩ (hF'.rootOf ⟨x, hxv⟩) + 1 := hdist ⟨x, hxv⟩
    have h2 := (dist_rootOf_add_one_le_rootedForestDepth hF' ⟨x, hxv⟩).trans hd'; omega

/-- Every simple graph on a finite vertex type `V` has treedepth at most `Nat.card V`. -/
theorem hasTreedepthLe_natCard [Finite V] (G : SimpleGraph V) :
    G.HasTreedepthLe (Nat.card V) := by
  have haux : ∀ (n : ℕ) (U : Type u) [Finite U] (H : SimpleGraph U),
      Nat.card U = n → H.HasTreedepthLe n := fun n ↦ Nat.strongRecOn n fun n ih U _ H hn ↦ by
    rcases isEmpty_or_nonempty U with _ | hNE
    · exact ⟨⊥, ∅, isRootedForest_empty, fun u ↦ isEmptyElim u, by simp⟩
    · let ⟨v⟩ := hNE; have hc := Nat.card_pos (α := U)
      have hlt : Nat.card ({v}ᶜ : Set U) < n :=
        hn ▸ Finite.card_subtype_lt (Set.notMem_compl_iff.mpr (Set.mem_singleton v))
      exact (hasTreedepthLe_of_induce_compl_singleton H v (ih _ hlt _ _ rfl)).mono (by omega)
  exact haux (Nat.card V) V G rfl

/-- The *treedepth* `G.treedepth` of a finite graph `G` is `sInf {d | G.HasTreedepthLe d}`. -/
noncomputable def treedepth [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | G.HasTreedepthLe d}

/-- Definitional unfolding of `SimpleGraph.treedepth`. -/
lemma treedepth_def [Finite V] (G : SimpleGraph V) :
    G.treedepth = sInf {d : ℕ | G.HasTreedepthLe d} := by rfl

/-- Every finite simple graph attains a treedepth decomposition of depth at most `G.treedepth`. -/
theorem hasTreedepthLe_treedepth [Finite V] (G : SimpleGraph V) :
    G.HasTreedepthLe G.treedepth := by
  rw [treedepth_def]
  exact Nat.sInf_mem (⟨Nat.card V, G.hasTreedepthLe_natCard⟩ : {d | G.HasTreedepthLe d}.Nonempty)

/-- On a finite vertex type, `G.treedepth ≤ d` if and only if `G.HasTreedepthLe d`. -/
theorem treedepth_le_iff [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.treedepth ≤ d ↔ G.HasTreedepthLe d :=
  ⟨G.hasTreedepthLe_treedepth.mono, fun hd ↦ by rw [treedepth_def]; exact Nat.sInf_le hd⟩

/-- On an empty vertex type, every simple graph has treedepth `0`. -/
@[simp] theorem treedepth_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.treedepth = 0 :=
  Nat.eq_zero_of_le_zero <| treedepth_le_iff.mpr
    ⟨⊥, ∅, isRootedForest_empty, fun u ↦ isEmptyElim u, by simp⟩

/-- Every finite simple graph on a nonempty vertex type has treedepth at least `1`. -/
theorem one_le_treedepth [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.treedepth := by
  let ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨F, roots, hF, _, hdepth⟩ := hasTreedepthLe_iff.mp G.hasTreedepthLe_treedepth
  exact (Nat.le_add_left 1 _).trans
    ((dist_rootOf_add_one_le_rootedForestDepth hF v₀).trans hdepth)

/-- A finite simple graph has treedepth `0` if and only if its vertex type is empty. -/
theorem treedepth_eq_zero_iff [Finite V] (G : SimpleGraph V) : G.treedepth = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ G.treedepth_of_isEmpty⟩
  by_contra hne; have _ : Nonempty V := not_isEmpty_iff.mp hne; have := G.one_le_treedepth; omega

/-- A finite simple graph has treedepth at most `1` if and only if it is edgeless (`G = ⊥`). -/
theorem treedepth_le_one_iff_eq_bot [Finite V] {G : SimpleGraph V} : G.treedepth ≤ 1 ↔ G = ⊥ := by
  refine ⟨fun hle ↦ ?_, fun hbot ↦ ?_⟩
  · obtain ⟨F, roots, hF, hGF, hdepth⟩ := treedepth_le_iff.mp hle
    ext u v; simp only [bot_adj, iff_false]; intro huv; obtain ⟨hne, hor⟩ := hGF huv
    have hfix : ∀ x y : V, hF.IsForestAncestor x y → x = y := by
      rintro x y ⟨k, rfl⟩
      have hd1 := (dist_rootOf_add_one_le_rootedForestDepth hF y).trans hdepth
      have hyeq := eq_of_reachable_of_dist_eq_zero (hF.reachable_rootOf y) (by omega)
      exact iterate_forestParent_of_mem_roots hF (hyeq ▸ hF.rootOf_mem_roots y) k
    exact hor.elim (fun hxy ↦ hne (hfix u v hxy)) (fun hyx ↦ hne (hfix v u hyx).symm)
  · subst hbot; rw [treedepth_le_iff]
    have hbotF : (⊥ : SimpleGraph V).IsRootedForest Set.univ :=
      ⟨isAcyclic_bot, fun c ↦ c.ind fun v ↦ ⟨v, ⟨Set.mem_univ v, rfl⟩, fun w ⟨_, hwc⟩ ↦ by
        obtain ⟨p⟩ := ConnectedComponent.exact hwc
        cases p with | nil => rfl | cons h _ => exact False.elim h⟩⟩
    refine ⟨⊥, Set.univ, hbotF, bot_le, ?_⟩; rcases isEmpty_or_nonempty V with _ | _; · simp
    rw [rootedForestDepth_def]; refine ciSup_le fun v ↦ ?_
    rw [hbotF.rootOf_eq_of_mem_roots (Set.mem_univ v), dist_self]

/-- On a finite nonempty vertex type, the edgeless graph `⊥` has treedepth `1`. -/
@[simp] theorem treedepth_bot_of_nonempty [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).treedepth = 1 :=
  le_antisymm (treedepth_le_one_iff_eq_bot.mpr rfl) (one_le_treedepth ⊥)

/-- Every finite simple graph with at least one edge (`G ≠ ⊥`) has treedepth at least `2`. -/
theorem two_le_treedepth_of_ne_bot [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ G.treedepth := by by_contra hlt; exact hG (treedepth_le_one_iff_eq_bot.mp (by omega))

/-- For every finite simple graph `G`, `G.treedepth ≤ Nat.card V`. -/
theorem treedepth_le_natCard [Finite V] (G : SimpleGraph V) : G.treedepth ≤ Nat.card V :=
  treedepth_le_iff.mpr G.hasTreedepthLe_natCard

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then `G₁.treedepth ≤ G₂.treedepth`. -/
theorem treedepth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.treedepth ≤ G₂.treedepth := treedepth_le_iff.mpr (G₂.hasTreedepthLe_treedepth.anti hle)

/-- Graph isomorphism invariance of `SimpleGraph.treedepth`. -/
theorem Iso.treedepth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.treedepth = H.treedepth :=
  le_antisymm (treedepth_le_iff.mpr (e.hasTreedepthLe_iff.mpr H.hasTreedepthLe_treedepth))
    (treedepth_le_iff.mpr (e.hasTreedepthLe_iff.mp G.hasTreedepthLe_treedepth))

private lemma induce_rootedForest_of_set {U : Type*} {F : SimpleGraph U} {roots : Set U}
    (hF : F.IsRootedForest roots) (S : Set U) :
    ∃ (FS : SimpleGraph S) (RS : Set S) (hFS : FS.IsRootedForest RS),
      (∀ x y : S, hF.IsForestAncestor x.val y.val → hFS.IsForestAncestor x y) ∧
      (∀ x : S, FS.dist x (hFS.rootOf x) ≤ F.dist x.val (hF.rootOf x.val)) ∧
      ∀ x : S, hF.rootOf x.val ∉ S →
        FS.dist x (hFS.rootOf x) ≤ F.dist x.val (hF.rootOf x.val) - 1 := by
  classical
  let HasStrictAncInS (x : S) : Prop :=
    ∃ k : ℕ, (hF.forestParent)^[k + 1] x.val ∈ S ∧ (hF.forestParent)^[k + 1] x.val ≠ x.val
  let pS : S → S := fun x ↦
    if h : HasStrictAncInS x then ⟨(hF.forestParent)^[Nat.find h + 1] x.val, (Nat.find_spec h).1⟩
    else x
  let rankS : S → ℕ := fun x ↦ F.dist x.val (hF.rootOf x.val) - if hF.rootOf x.val ∈ S then 0 else 1
  have hpos_notMem : ∀ x : S, hF.rootOf x.val ∉ S → 1 ≤ F.dist x.val (hF.rootOf x.val) :=
      fun x hrS ↦ by
    by_contra h0
    exact hrS (eq_of_reachable_of_dist_eq_zero (hF.reachable_rootOf x.val) (by omega) ▸ x.property)
  have hrankS : ∀ x : S, pS x = x ∨ rankS (pS x) + 1 ≤ rankS x := fun x ↦ by
    by_cases h : HasStrictAncInS x
    · refine .inr ?_; have hx_not : x.val ∉ roots := fun hm ↦
        (Nat.find_spec h).2 (iterate_forestParent_of_mem_roots hF hm _)
      have hpos : 1 ≤ F.dist x.val (hF.rootOf x.val) := by
        by_contra h0; exact hx_not
          ((eq_of_reachable_of_dist_eq_zero (hF.reachable_rootOf x.val) (by omega)) ▸
            hF.rootOf_mem_roots x.val)
      have hpS_val : (pS x).val = (hF.forestParent)^[Nat.find h + 1] x.val := by simp [pS, h]
      have hroot_eq := hpS_val ▸ rootOf_iterate_forestParent hF _ x.val
      have hdist_eq := hpS_val ▸ dist_iterate_forestParent hF _ x.val
      dsimp only [rankS]; rw [hroot_eq, hdist_eq]; split_ifs with hrS; · omega
      have hp_pos := hpos_notMem (pS x) (hroot_eq ▸ hrS); rw [hroot_eq, hdist_eq] at hp_pos; omega
    · exact .inl (by simp [pS, h])
  obtain ⟨hFS, hparS, hdistS⟩ := exists_isRootedForest_of_rank_step hrankS
  have hanc_lift : ∀ (m : ℕ) (x y : S), (hF.forestParent)^[m] y.val = x.val →
      hFS.IsForestAncestor x y := fun m ↦ Nat.strongRecOn m fun m ih x y hm ↦ by
    rcases eq_or_ne x y with rfl | hne; · exact isForestAncestor_self hFS x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 ↦
      hne (Subtype.ext (by rw [h0] at hm; exact hm.symm))
    have hex : HasStrictAncInS y := ⟨k, hm ▸ x.property, hm ▸ Subtype.coe_ne_coe.mpr hne⟩
    have hle : Nat.find hex ≤ k :=
        Nat.find_min' hex ⟨hm ▸ x.property, hm ▸ Subtype.coe_ne_coe.mpr hne⟩
    have hstep : (hF.forestParent)^[k - Nat.find hex] (pS y).val = x.val := by
      simp only [pS, hex, ↓reduceDIte, ← Function.iterate_add_apply]
      rw [show k - Nat.find hex + (Nat.find hex + 1) = k + 1 by omega, hm]
    exact (ih (k - Nat.find hex) (by omega) x (pS y) hstep).trans ⟨1, by simp [hparS]⟩
  exact ⟨graphOfParentMap pS, {r | pS r = r}, hFS, fun x y ⟨m, hm⟩ ↦ hanc_lift m x y hm,
    fun x ↦ (hdistS x).trans (Nat.sub_le _ _),
    fun x hrS ↦ by have h := hdistS x; simpa [rankS, hrS] using h⟩

/-- Induced-subgraph monotonicity of `SimpleGraph.treedepth`. -/
theorem treedepth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).treedepth ≤ G.treedepth := by
  rw [treedepth_le_iff]
  obtain ⟨F, roots, hF, hGF, hdepth⟩ := hasTreedepthLe_iff.mp G.hasTreedepthLe_treedepth
  obtain ⟨FS, RS, hFS, hanc, hdist, _⟩ := induce_rootedForest_of_set hF S
  refine ⟨FS, RS, hFS, fun x y hxy ↦ ⟨fun h ↦ (hGF hxy).1 (congrArg Subtype.val h),
    (hGF hxy).2.imp (hanc x y) (hanc y x)⟩, ?_⟩
  rcases isEmpty_or_nonempty S with _ | _; · simp
  rw [rootedForestDepth_def]; refine (ciSup_le fun x ↦ ?_).trans hdepth
  exact (Nat.add_le_add_right (hdist x) 1).trans (dist_rootOf_add_one_le_rootedForestDepth hF x.val)

/-- Monotonicity of `SimpleGraph.treedepth` along a subgraph copy (`SimpleGraph.Copy`). -/
theorem Copy.treedepth_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H.Copy G) : H.treedepth ≤ G.treedepth := by
  let iso : (G.induce (Set.range f)).comap (Equiv.ofInjective f f.injective) ≃g
    G.induce (Set.range f) := ⟨Equiv.ofInjective f f.injective, Iff.rfl⟩
  exact (treedepth_mono fun _ _ huv ↦ f.toHom.map_adj huv).trans
    (iso.treedepth_eq.le.trans (G.treedepth_induce_le _))

/-- Induced-embedding monotonicity of `SimpleGraph.treedepth`. -/
theorem Embedding.treedepth_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) : H.treedepth ≤ G.treedepth := f.toCopy.treedepth_le

/-- Subgraph-containment monotonicity of `SimpleGraph.treedepth`. -/
theorem IsContained.treedepth_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊑ G) : H.treedepth ≤ G.treedepth := let ⟨f⟩ := h; f.treedepth_le

/-- The treedepth of a disjoint sum `G ⊕g H` equals `max G.treedepth H.treedepth`. -/
@[simp] theorem treedepth_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).treedepth = max G.treedepth H.treedepth := by
  refine le_antisymm ?_ (max_le Embedding.sumInl.treedepth_le Embedding.sumInr.treedepth_le)
  rw [treedepth_le_iff]
  obtain ⟨F₁, R₁, hF₁, hGF₁, hd₁⟩ := hasTreedepthLe_iff.mp G.hasTreedepthLe_treedepth
  obtain ⟨F₂, R₂, hF₂, hHF₂, hd₂⟩ := hasTreedepthLe_iff.mp H.hasTreedepthLe_treedepth
  let p : V ⊕ W → V ⊕ W := Sum.map hF₁.forestParent hF₂.forestParent
  let rank : V ⊕ W → ℕ :=
    Sum.elim (fun v ↦ F₁.dist v (hF₁.rootOf v)) (fun w ↦ F₂.dist w (hF₂.rootOf w))
  have hrank : ∀ z : V ⊕ W, p z = z ∨ rank (p z) + 1 ≤ rank z := by
    rintro (v | w)
    · by_cases hv : v ∈ R₁; · exact .inl (congrArg Sum.inl (hF₁.forestParent_of_mem_roots hv))
      exact .inr (by dsimp [p, rank]; rw [rootOf_forestParent, hF₁.dist_forestParent_add_one hv])
    · by_cases hw : w ∈ R₂; · exact .inl (congrArg Sum.inr (hF₂.forestParent_of_mem_roots hw))
      exact .inr (by dsimp [p, rank]; rw [rootOf_forestParent, hF₂.dist_forestParent_add_one hw])
  obtain ⟨hFp, hpar, hdist⟩ := exists_isRootedForest_of_rank_step hrank
  have hl : ∀ {a b}, hF₁.IsForestAncestor a b → hFp.IsForestAncestor (.inl a) (.inl b) :=
    fun h ↦ isForestAncestor_map_of_parent_comm hF₁ hFp Sum.inl h fun _ _ ↦ by rw [hpar]; rfl
  have hr : ∀ {a b}, hF₂.IsForestAncestor a b → hFp.IsForestAncestor (.inr a) (.inr b) :=
    fun h ↦ isForestAncestor_map_of_parent_comm hF₂ hFp Sum.inr h fun _ _ ↦ by rw [hpar]; rfl
  refine ⟨graphOfParentMap p, {z | p z = z}, hFp, ?_, ?_⟩
  · rintro (u | u) (v | v) hadj
    · exact ⟨hadj.ne, (hGF₁ (sum_adj_inl.mp hadj)).2.imp hl hl⟩
    · exact (not_adj_sum_inl_inr u v hadj).elim
    · exact (not_adj_sum_inl_inr v u hadj.symm).elim
    · exact ⟨hadj.ne, (hHF₂ (sum_adj_inr.mp hadj)).2.imp hr hr⟩
  · rcases isEmpty_or_nonempty (V ⊕ W) with _ | _; · simp
    rw [rootedForestDepth_def]; refine ciSup_le ?_; rintro (v | w)
    · exact (Nat.add_le_add_right (hdist (.inl v)) 1).trans
        (((dist_rootOf_add_one_le_rootedForestDepth hF₁ v).trans hd₁).trans (le_max_left _ _))
    · exact (Nat.add_le_add_right (hdist (.inr w)) 1).trans
        (((dist_rootOf_add_one_le_rootedForestDepth hF₂ w).trans hd₂).trans (le_max_right _ _))

private lemma glue_component_forests {U : Type*} (K : SimpleGraph U)
    (FC : ∀ C : K.ConnectedComponent, SimpleGraph C) (RC : ∀ C : K.ConnectedComponent, Set C)
    (hFC : ∀ C : K.ConnectedComponent, (FC C).IsRootedForest (RC C)) :
    ∃ (F : SimpleGraph U) (R : Set U) (hF : F.IsRootedForest R),
      (∀ A : Set U, (∀ C, ∀ r ∈ RC C, r.val ∈ A) → R ⊆ A) ∧
      ((∀ C, FC C ≤ C.toSimpleGraph) → F ≤ K) ∧
      (∀ (C : K.ConnectedComponent) (x y : C),
        (hFC C).IsForestAncestor x y → hF.IsForestAncestor x.val y.val) ∧
      ∀ (C : K.ConnectedComponent) (x : C),
        F.dist x.val (hF.rootOf x.val) ≤ (FC C).dist x ((hFC C).rootOf x) := by
  classical
  let mkC (u : U) : K.connectedComponentMk u := ⟨u, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
  let p : U → U := fun u ↦ ((hFC (K.connectedComponentMk u)).forestParent (mkC u)).val
  let rank : U → ℕ := fun u ↦
    (FC (K.connectedComponentMk u)).dist (mkC u) ((hFC (K.connectedComponentMk u)).rootOf (mkC u))
  have hcast : ∀ (C : K.ConnectedComponent) (y : C),
      rank y.val = (FC C).dist y ((hFC C).rootOf y) ∧ p y.val = ((hFC C).forestParent y).val := by
    intro C ⟨u, hu⟩
    have hC : K.connectedComponentMk u = C := (ConnectedComponent.mem_supp_iff _ _).mp hu
    subst hC; exact ⟨rfl, rfl⟩
  have hrank : ∀ u : U, p u = u ∨ rank (p u) + 1 ≤ rank u := fun u ↦ by
    let C := K.connectedComponentMk u; by_cases huR : mkC u ∈ RC C
    · exact .inl (congrArg Subtype.val ((hFC C).forestParent_of_mem_roots huR))
    · refine .inr ?_; let y := (hFC C).forestParent (mkC u); have hp : p u = y.val := rfl
      rw [hp, (hcast C y).1, rootOf_forestParent (hFC C) (mkC u)]
      have hst : (FC C).dist y ((hFC C).rootOf (mkC u)) + 1 =
        (FC C).dist (mkC u) ((hFC C).rootOf (mkC u)) := (hFC C).dist_forestParent_add_one huR
      change _ + 1 ≤ (FC C).dist (mkC u) ((hFC C).rootOf (mkC u)); omega
  obtain ⟨hFp, hpar, hdist⟩ := exists_isRootedForest_of_rank_step hrank
  refine ⟨graphOfParentMap p, {u | p u = u}, hFp, fun A hA u hpu ↦ ?_,
    fun hle u v ⟨hne, hor⟩ ↦ ?_,
    fun C x y hxy ↦ isForestAncestor_map_of_parent_comm (hFC C) hFp Subtype.val hxy
      fun z _ ↦ by rw [hpar, (hcast C z).2],
    fun C x ↦ (hdist x.val).trans_eq (hcast C x).1⟩
  · exact hA _ (mkC u) (by_contra fun huR ↦
      ((hFC _).adj_forestParent_of_notMem_roots huR).ne (Subtype.ext hpu.symm))
  · have hp_adj : ∀ a : U, a ≠ p a → K.Adj a (p a) := fun a hap ↦ by
      have haR : mkC a ∉ RC (K.connectedComponentMk a) := fun h ↦
        hap (congrArg Subtype.val ((hFC _).forestParent_of_mem_roots h)).symm
      exact hle _ ((hFC _).adj_forestParent_of_notMem_roots haR)
    exact hor.elim (fun h ↦ h ▸ hp_adj u (h ▸ hne)) (fun h ↦ (h ▸ hp_adj v (h ▸ hne.symm)).symm)

/-- Treedepth of a finite graph as supremum of the treedepths of its connected components. -/
theorem treedepth_eq_iSup_connectedComponent [Finite V] (G : SimpleGraph V) :
    G.treedepth = ⨆ C : G.ConnectedComponent, C.toSimpleGraph.treedepth := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rcases isEmpty_or_nonempty V with _ | hNE
  · have : IsEmpty G.ConnectedComponent := ⟨fun C ↦ C.ind isEmptyElim⟩; simp
  · let ⟨v₀⟩ := hNE; have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
    have hbdd : BddAbove (Set.range fun C : G.ConnectedComponent ↦ C.toSimpleGraph.treedepth) :=
      (Set.toFinite _).bddAbove
    refine le_antisymm ?_ (ciSup_le fun C ↦ G.treedepth_induce_le C.supp); rw [treedepth_le_iff]
    have hex : ∀ C : G.ConnectedComponent, ∃ (FC : SimpleGraph C) (RC : Set C)
        (hFC : FC.IsRootedForest RC), C.toSimpleGraph ≤ rootedForestClosure hFC ∧
          rootedForestDepth hFC ≤ ⨆ D : G.ConnectedComponent, D.toSimpleGraph.treedepth :=
      fun C ↦ let ⟨FC, RC, hFC, hle, hd⟩ :=
        hasTreedepthLe_iff.mp C.toSimpleGraph.hasTreedepthLe_treedepth
        ⟨FC, RC, hFC, hle, hd.trans (le_ciSup hbdd C)⟩
    obtain ⟨F, R, hF, _, _, hanc, hdist⟩ := glue_component_forests G
      (fun C ↦ (hex C).choose) (fun C ↦ (hex C).choose_spec.choose)
      (fun C ↦ (hex C).choose_spec.choose_spec.choose)
    refine ⟨F, R, hF, fun u v huv ↦ ⟨huv.ne, ?_⟩, ?_⟩
    · let C := G.connectedComponentMk u
      have hu : u ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
      exact ((hex C).choose_spec.choose_spec.choose_spec.1
        (show C.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).2.imp
        (hanc C ⟨u, hu⟩ ⟨v, hv⟩) (hanc C ⟨v, hv⟩ ⟨u, hu⟩)
    · rw [rootedForestDepth_def]; refine ciSup_le fun v ↦ ?_; let C := G.connectedComponentMk v
      let x : C := ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
      exact (Nat.add_le_add_right (hdist C x) 1).trans
        ((dist_rootOf_add_one_le_rootedForestDepth _ x).trans
          (hex C).choose_spec.choose_spec.choose_spec.2)

/-- Deleting all isolated vertices from a finite graph with `G ≠ ⊥` preserves `G.treedepth`. -/
theorem treedepth_induce_not_isIsolated [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (G.induce {v : V | ¬ G.IsIsolated v}).treedepth = G.treedepth := by
  set S : Set V := {v : V | ¬ G.IsIsolated v}; refine le_antisymm (G.treedepth_induce_le S) ?_
  have hS_ne_bot : G.induce S ≠ ⊥ := fun hbot ↦ hG <| by
    ext u v; simp only [bot_adj, iff_false]; intro huv
    have h' : (G.induce S).Adj ⟨u, fun h ↦ h v huv⟩ ⟨v, fun h ↦ h u huv.symm⟩ := huv
    rw [hbot] at h'; exact h'
  have h2 := two_le_treedepth_of_ne_bot hS_ne_bot
  rcases isEmpty_or_nonempty V with _ | hNE; · simp
  let ⟨v₀⟩ := hNE; have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
  rw [treedepth_eq_iSup_connectedComponent]; refine ciSup_le fun C ↦ ?_
  by_cases hCS : ∀ x : C, x.val ∈ S
  · let f : C.toSimpleGraph.Copy (G.induce S) := ⟨⟨fun x ↦ ⟨x.val, hCS x⟩, fun hxy ↦ hxy⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.val) h)⟩
    exact f.treedepth_le
  · push Not at hCS; obtain ⟨⟨x, hxC⟩, hxI⟩ := hCS; have hx_iso : G.IsIsolated x := not_not.mp hxI
    have hbotC : C.toSimpleGraph = ⊥ := by
      ext ⟨a, haC⟩ ⟨b, _⟩; simp only [bot_adj, iff_false]; intro hab
      obtain ⟨w⟩ := ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff _ _).mp hxC).trans
        ((ConnectedComponent.mem_supp_iff _ _).mp haC).symm)
      cases w with | nil => exact hx_iso b hab | cons hxy _ => exact hx_iso _ hxy
    exact (treedepth_le_one_iff_eq_bot.mpr hbotC).trans (by omega)

/-- Deleting a single vertex `v` reduces treedepth by at most `1`. -/
theorem treedepth_le_induce_compl_singleton_add_one [Finite V] (G : SimpleGraph V) (v : V) :
    G.treedepth ≤ (G.induce {v}ᶜ).treedepth + 1 :=
  treedepth_le_iff.mpr
    (hasTreedepthLe_of_induce_compl_singleton G v (G.induce {v}ᶜ).hasTreedepthLe_treedepth)

/-- Deleting a vertex subset `S` reduces treedepth by at most `S.ncard`. -/
theorem treedepth_le_induce_compl_add_ncard [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.treedepth ≤ (G.induce Sᶜ).treedepth + S.ncard := by
  classical
  have hfin : ∀ s : Finset V,
      G.treedepth ≤ (G.induce (s : Set V)ᶜ).treedepth + s.card := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      have huniv : ((∅ : Finset V) : Set V)ᶜ = Set.univ := by simp
      rw [huniv, G.induceUnivIso.treedepth_eq, Finset.card_empty, add_zero]
    | cons a t hat ih =>
      let a' : ↑((t : Set V)ᶜ) := ⟨a, hat⟩
      have hstep := (G.induce (t : Set V)ᶜ).treedepth_le_induce_compl_singleton_add_one a'
      let iso : (G.induce (t : Set V)ᶜ).induce ({a'}ᶜ : Set ↑((t : Set V)ᶜ)) ≃g
          G.induce ((t.cons a hat : Finset V) : Set V)ᶜ :=
        ⟨⟨fun ⟨⟨x, hxt⟩, hxa⟩ ↦ ⟨x, by
              simpa [Finset.coe_cons, not_or] using ⟨fun h ↦ hxa (Subtype.ext h), hxt⟩⟩,
            fun ⟨x, hx⟩ ↦
              have hx' : x ≠ a ∧ x ∉ (t : Set V) := by simpa [Finset.coe_cons, not_or] using hx
              ⟨⟨x, hx'.2⟩, fun h ↦ hx'.1 (congrArg Subtype.val h)⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      rw [iso.treedepth_eq] at hstep; rw [Finset.card_cons]; omega
  have hs := hfin S.toFinite.toFinset
  rwa [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card S S.toFinite] at hs

private lemma exists_root_treedepth_induce_compl_le_sub_one {U : Type*} [Finite U]
    {G : SimpleGraph U} (hconn : G.Connected) :
    ∃ r : U, (G.induce ({r}ᶜ : Set U)).treedepth ≤ G.treedepth - 1 := by
  obtain ⟨v₀⟩ := hconn.nonempty; obtain ⟨F, roots, hF, hGF, hd⟩ :=
    hasTreedepthLe_iff.mp G.hasTreedepthLe_treedepth
  let r := hF.rootOf v₀; have hroot_all : ∀ v : U, hF.rootOf v = r := fun v ↦ by
    obtain ⟨w⟩ := hconn v v₀; induction w with
    | nil => rfl
    | cons hxy _ ih =>
      exact ((hGF hxy).2.elim (fun h ↦ h.rootOf_eq) (fun h ↦ h.rootOf_eq.symm)).trans ih
  refine ⟨r, ?_⟩; rcases isEmpty_or_nonempty ({r}ᶜ : Set U) with _ | _; · simp
  rw [treedepth_le_iff]; obtain ⟨FS, RS, hFS, hanc, _, hdist1⟩ :=
    induce_rootedForest_of_set hF ({r}ᶜ : Set U)
  refine ⟨FS, RS, hFS, fun x y hxy ↦ ⟨fun h ↦ (hGF hxy).1 (congrArg Subtype.val h),
    (hGF hxy).2.imp (hanc x y) (hanc y x)⟩, ?_⟩
  rw [rootedForestDepth_def]; refine ciSup_le fun x ↦ ?_
  have h1 := hdist1 x (by simp [hroot_all x.val])
  have h2 := (dist_rootOf_add_one_le_rootedForestDepth hF x.val).trans hd
  have hpos : 1 ≤ F.dist x.val (hF.rootOf x.val) := by
    by_contra h0; exact x.property ((eq_of_reachable_of_dist_eq_zero (hF.reachable_rootOf x.val)
      (by omega)).trans (hroot_all x.val))
  omega

/-- For every finite simple graph `G`, `G.cliqueNum ≤ G.pathwidth + 1`. -/
theorem cliqueNum_le_pathwidth_add_one [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.pathwidth + 1 := by have := G.cliqueNum_sub_one_le_pathwidth; omega

/-- For every finite graph `G` on a nonempty vertex type, `G.pathwidth + 1 ≤ G.treedepth`. -/
theorem pathwidth_add_one_le_treedepth [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.pathwidth + 1 ≤ G.treedepth := by
  have haux : ∀ (n : ℕ) (U : Type u) [Finite U] [Nonempty U] (H : SimpleGraph U),
      Nat.card U = n → H.pathwidth + 1 ≤ H.treedepth :=
    fun n ↦ Nat.strongRecOn n fun n ih U _ hU H hn ↦ by
      let ⟨u₀⟩ := hU; have _ : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk u₀⟩
      have h1 := H.one_le_treedepth
      have hle : H.pathwidth ≤ H.treedepth - 1 := by
        rw [pathwidth_eq_iSup_connectedComponent]; refine ciSup_le fun C ↦ ?_
        obtain ⟨r, hr⟩ := exists_root_treedepth_induce_compl_le_sub_one C.connected_toSimpleGraph
        have hC_le : C.toSimpleGraph.treedepth ≤ H.treedepth := H.treedepth_induce_le C.supp
        let S : Set C := {r}ᶜ; rcases isEmpty_or_nonempty S with hE | _
        · have hsub : Subsingleton C := ⟨fun x y ↦ by
            by_contra hxy; by_cases hxr : x = r
            · exact hE.false ⟨y, fun hyr ↦ hxy (hxr.trans hyr.symm)⟩
            · exact hE.false ⟨x, hxr⟩⟩
          simp [Subsingleton.elim C.toSimpleGraph ⊥]
        · have hcard_lt : Nat.card S < n := by
            have hc1 : Nat.card S < Nat.card C :=
              Finite.card_subtype_lt (Set.notMem_compl_iff.mpr (Set.mem_singleton r))
            have hc2 : Nat.card C ≤ Nat.card U := Finite.card_subtype_le _; omega
          have hih := ih _ hcard_lt S (C.toSimpleGraph.induce S) rfl
          have hdel : C.toSimpleGraph.pathwidth ≤ (C.toSimpleGraph.induce S).pathwidth + 1 :=
            C.toSimpleGraph.pathwidth_le_induce_compl_singleton_add_one r
          have hr' : (C.toSimpleGraph.induce S).treedepth ≤ C.toSimpleGraph.treedepth - 1 := hr
          omega
      omega
  exact haux (Nat.card V) V G rfl

/-- For every finite simple graph `G`, `G.pathwidth ≤ G.treedepth`. -/
theorem pathwidth_le_treedepth [Finite V] (G : SimpleGraph V) : G.pathwidth ≤ G.treedepth := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Subsingleton.elim G ⊥, pathwidth_bot]; exact Nat.zero_le _
  · exact (Nat.le_succ _).trans G.pathwidth_add_one_le_treedepth

/-- The treedepth of the complete graph `⊤` on a finite vertex type `V` equals `Nat.card V`. -/
@[simp] theorem treedepth_top [Finite V] : (⊤ : SimpleGraph V).treedepth = Nat.card V := by
  rcases isEmpty_or_nonempty V with _ | _; · simp
  have h := (⊤ : SimpleGraph V).pathwidth_add_one_le_treedepth
  have hc := Nat.card_pos (α := V); have ht := treedepth_le_natCard (⊤ : SimpleGraph V)
  rw [pathwidth_top] at h; omega

private lemma exists_spanning_rooted_tree_closure :
    ∀ (n : ℕ) {U : Type u} [Finite U] {H : SimpleGraph U},
      Nat.card U ≤ n → H.Connected → ∀ r₀ : U,
      ∃ (T : SimpleGraph U) (hT : T.IsTree),
        T ≤ H ∧ H ≤ rootedForestClosure (hT.isRootedForest_singleton r₀)
  | 0, U, _, _, hcard, hconn, _ => by
    have _ := hconn.nonempty; have := Nat.card_pos (α := U); omega
  | n + 1, U, _, H, hcard, hconn, r₀ => by
    classical
    let S : Set U := {r₀}ᶜ; let H' : SimpleGraph S := H.induce S
    have hcardS : Nat.card S < Nat.card U :=
      Finite.card_subtype_lt (Set.notMem_compl_iff.mpr (Set.mem_singleton r₀))
    have hex_comp : ∀ C : H'.ConnectedComponent,
        ∃ (rC : C) (TC : SimpleGraph C) (hTC : TC.IsTree),
          H.Adj r₀ rC.val.val ∧ TC ≤ C.toSimpleGraph ∧
          C.toSimpleGraph ≤ rootedForestClosure (hTC.isRootedForest_singleton rC) := fun C ↦ by
      obtain ⟨⟨xv, hxv⟩, hxC⟩ := C.nonempty_supp
      obtain ⟨q, hqp⟩ := (hconn r₀ xv).exists_isPath; have hx_ne : r₀ ≠ xv := Ne.symm hxv
      cases q with
      | nil => exact (hx_ne rfl).elim
      | @cons _ y _ hadj rest =>
        have hqp' : rest.IsPath ∧ r₀ ∉ rest.support := by simpa using hqp
        have hyS : y ∈ S := hadj.ne.symm
        let restS : H'.Walk ⟨y, hyS⟩ ⟨xv, hxv⟩ := rest.induce S fun z hz zr ↦ hqp'.2 (zr ▸ hz)
        have hconn_yx := ConnectedComponent.sound ⟨restS⟩
        have hyC : (⟨y, hyS⟩ : S) ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
          (hconn_yx.trans ((ConnectedComponent.mem_supp_iff _ _).mp hxC))
        have hcC : Nat.card C ≤ n := by
          have hc1 : Nat.card C ≤ Nat.card S := Finite.card_subtype_le _; omega
        obtain ⟨TC, hTC, hle1, hle2⟩ := exists_spanning_rooted_tree_closure n hcC
          C.connected_toSimpleGraph ⟨⟨y, hyS⟩, hyC⟩
        exact ⟨⟨⟨y, hyS⟩, hyC⟩, TC, hTC, hadj, hle1, hle2⟩
    let rC := fun C ↦ (hex_comp C).choose; let TC := fun C ↦ (hex_comp C).choose_spec.choose
    let hTC := fun C ↦ (hex_comp C).choose_spec.choose_spec.choose
    have hspec := fun C ↦ (hex_comp C).choose_spec.choose_spec.choose_spec
    obtain ⟨F', R', hF', hR', hF'le, hanc', _⟩ := glue_component_forests H' TC
      (fun C ↦ {rC C}) (fun C ↦ (hTC C).isRootedForest_singleton (rC C))
    obtain ⟨T, hT, _, hTle, hanc⟩ := exists_tree_above_compl_singleton r₀ hF'
    refine ⟨T, hT, hTle H (fun r hr ↦ hR' {x : S | H.Adj r₀ x.val}
      (fun C _ hmem ↦ Set.mem_singleton_iff.mp hmem ▸ (hspec C).1) hr)
      (hF'le fun C ↦ (hspec C).2.1), fun u w huw ↦ ⟨huw.ne, ?_⟩⟩
    by_cases hur : u = r₀; · exact .inl (hur ▸ isTree_isForestAncestor_root hT r₀ w)
    by_cases hwr : w = r₀; · exact .inr (hwr ▸ isTree_isForestAncestor_root hT r₀ u)
    have huw' : H'.Adj ⟨u, hur⟩ ⟨w, hwr⟩ := huw; let C := H'.connectedComponentMk ⟨u, hur⟩
    have huC : (⟨u, hur⟩ : S) ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hwC : (⟨w, hwr⟩ : S) ∈ C.supp := C.mem_supp_of_adj_mem_supp huC huw'
    exact ((hspec C).2.2 (show C.toSimpleGraph.Adj ⟨⟨u, hur⟩, huC⟩ ⟨⟨w, hwr⟩, hwC⟩ from huw')).2
      |>.imp (fun h ↦ hanc _ _ (hanc' C _ _ h)) (fun h ↦ hanc _ _ (hanc' C _ _ h))

/-- For every finite simple graph `G`, `G.treedepth ≤ G.pathNumber`. -/
theorem treedepth_le_pathNumber [Finite V] (G : SimpleGraph V) : G.treedepth ≤ G.pathNumber := by
  rcases isEmpty_or_nonempty V with _ | hNE; · simp
  let ⟨v₀⟩ := hNE; have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
  rw [treedepth_eq_iSup_connectedComponent]; refine ciSup_le fun C ↦ ?_
  obtain ⟨r₀⟩ := C.connected_toSimpleGraph.nonempty; have _ : Nonempty C := ⟨r₀⟩
  obtain ⟨T, hT, hTC, hCT⟩ := exists_spanning_rooted_tree_closure (Nat.card C) le_rfl
    C.connected_toSimpleGraph r₀
  let hFT := hT.isRootedForest_singleton r₀
  refine (treedepth_le_iff.mpr ⟨T, {r₀}, hFT, hCT, le_rfl⟩).trans ?_
  rw [rootedForestDepth_def]; refine ciSup_le fun v ↦ ?_
  obtain ⟨q, hqp, hqlen, _⟩ := walkToRootOfDist hFT (T.dist v (hFT.rootOf v)) v rfl
  have hlen : (q.mapLe hTC).support.length = T.dist v (hFT.rootOf v) + 1 := by
    rw [Walk.length_support, Walk.length_map, hqlen]
  exact (hlen ▸ (hqp.mapLe hTC).length_support_le_pathNumber).trans (G.pathNumber_induce_le _)

/-- For every finite simple graph `G`, `G.pathwidth ≤ G.pathNumber`. -/
theorem pathwidth_le_pathNumber [Finite V] (G : SimpleGraph V) : G.pathwidth ≤ G.pathNumber :=
  G.pathwidth_le_treedepth.trans G.treedepth_le_pathNumber

/-- For every finite simple graph `G`, `G.pathNumber ≤ 2 ^ G.treedepth - 1`. -/
theorem pathNumber_le_two_pow_treedepth_sub_one [Finite V] (G : SimpleGraph V) :
    G.pathNumber ≤ 2 ^ G.treedepth - 1 := by
  have haux : ∀ (n : ℕ) (U : Type u) [Finite U] (H : SimpleGraph U),
      Nat.card U = n → H.pathNumber ≤ 2 ^ H.treedepth - 1 :=
    fun n ↦ Nat.strongRecOn n fun n ih U _ H hn ↦ by
      rcases isEmpty_or_nonempty U with _ | hNE; · simp
      let ⟨u₀⟩ := hNE; have _ : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk u₀⟩
      rw [pathNumber_eq_iSup_connectedComponent]; refine ciSup_le fun C ↦ ?_
      obtain ⟨r, hr⟩ := exists_root_treedepth_induce_compl_le_sub_one C.connected_toSimpleGraph
      have hcard_lt : Nat.card ({r}ᶜ : Set C) < n := by
        have h1 : Nat.card ({r}ᶜ : Set C) < Nat.card C :=
          Finite.card_subtype_lt (Set.notMem_compl_iff.mpr (Set.mem_singleton r))
        have h2 : Nat.card C ≤ Nat.card U := Finite.card_subtype_le _; omega
      have hih := ih _ hcard_lt _ (C.toSimpleGraph.induce ({r}ᶜ : Set C)) rfl
      have hstep := C.toSimpleGraph.pathNumber_le_of_induce_compl (S := {r}) (k := 1)
        (by rw [Set.ncard_singleton])
      have hC_pos : 1 ≤ C.toSimpleGraph.treedepth := by
        have _ : Nonempty C := C.nonempty_supp.to_subtype; exact C.toSimpleGraph.one_le_treedepth
      have hC_le : C.toSimpleGraph.treedepth ≤ H.treedepth := H.treedepth_induce_le C.supp
      have hp := Nat.pow_le_pow_right (by omega : 0 < 2)
        (show (C.toSimpleGraph.induce ({r}ᶜ : Set C)).treedepth + 1 ≤ H.treedepth by omega)
      have hpos : 1 ≤ 2 ^ (C.toSimpleGraph.induce ({r}ᶜ : Set C)).treedepth := Nat.one_le_two_pow
      rw [Nat.pow_succ] at hp; omega
  exact haux (Nat.card V) V G rfl
end TreedepthTheory
end SimpleGraph
