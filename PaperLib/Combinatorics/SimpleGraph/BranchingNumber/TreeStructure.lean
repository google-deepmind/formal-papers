module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.Independence.DependencyGraph

import Mathlib.Order.SuccPred.Int

/-!
# Rooted Tree Structure: Levels, Confluents, Downrays, Kőnig's Lemma, and Concrete Trees

This module builds structural theory on rooted trees `(G, o)` extending
`PaperLib.Combinatorics.SimpleGraph.RootedTree`:

1. **Level finsets and tree confluent**: `SimpleGraph.IsTree.levelFinset` and the deepest common
   `o`-ancestor `SimpleGraph.IsTree.confluent` (`v ∧_o w`), with its universal property and metric
   identities `G.dist v w = G.dist v c + G.dist c w` and
   `G.dist v w + 2 * G.dist o c = G.dist o v + G.dist o w`.
2. **Geodesic downrays, boundary, and Kőnig's lemma**: `SimpleGraph.IsTree.IsDownrayFrom`,
   `SimpleGraph.IsTree.IsDownray`, `SimpleGraph.IsTree.Boundary`, shifting and prefixing along
   `uniquePath`, and Kőnig's infinity lemma for ancestor-closed subsets of locally finite sectors.
3. **Rooted graph automorphisms**: `SimpleGraph.RootedAut` with `id`, `comp`, `symm`, and
   preservation of distances, ancestors, children, sectors, confluents, levels, and downrays.
4. **Canonical concrete trees**: tree structure and root distances on `SimpleGraph.natLineGraph`
   and `SimpleGraph.intLineGraph`, spherically symmetric trees `sphericallySymmetricTree` with
   exact child and level cardinalities, `SimpleGraph.homogeneousTree`, `SimpleGraph.periodicTree`,
   and nontrivial positive and negative witnesses.

## Main declarations

- Levels & confluent: `SimpleGraph.IsTree.levelFinset`, `SimpleGraph.IsTree.mem_levelFinset_iff`,
  `SimpleGraph.IsTree.levelFinset_zero`,
  `SimpleGraph.IsTree.levelFinset_succ_eq_biUnion_childrenFinset`,
  `SimpleGraph.IsTree.card_levelFinset_succ`, `SimpleGraph.IsTree.disjoint_levelFinset_of_ne`,
  `SimpleGraph.IsTree.isAncestor_linear_of_isAncestor`, `SimpleGraph.IsTree.confluent`,
  `SimpleGraph.IsTree.isAncestor_confluent_iff`, `SimpleGraph.IsTree.dist_eq_dist_confluent_add`,
  `SimpleGraph.IsTree.dist_add_two_mul_dist_confluent`.
- Downrays & Kőnig's lemma: `SimpleGraph.IsTree.IsDownrayFrom`, `SimpleGraph.IsTree.IsDownray`,
  `SimpleGraph.IsTree.Boundary`, `SimpleGraph.IsTree.IsDownrayFrom.dist_root`,
  `SimpleGraph.IsTree.IsDownrayFrom.dist_eq`, `SimpleGraph.IsTree.IsDownrayFrom.prepend_uniquePath`,
  `SimpleGraph.IsTree.IsDownrayFrom.unique_at_dist`,
  `SimpleGraph.IsTree.exists_isDownrayFrom_of_infinite_ancestorClosed`,
  `SimpleGraph.IsTree.infinite_sector_iff_exists_isDownrayFrom`,
  `SimpleGraph.IsTree.exists_isDownray_of_infinite`.
- Rooted automorphisms: `SimpleGraph.RootedAut`, `SimpleGraph.RootedAut.id`,
  `SimpleGraph.RootedAut.comp`, `SimpleGraph.RootedAut.symm`, `SimpleGraph.RootedAut.map_dist`,
  `SimpleGraph.RootedAut.map_isAncestor_iff`, `SimpleGraph.RootedAut.map_isChild_iff`,
  `SimpleGraph.RootedAut.image_sector`, `SimpleGraph.RootedAut.map_confluent`,
  `SimpleGraph.RootedAut.map_levelFinset`, `SimpleGraph.RootedAut.map_isDownrayFrom_iff`.
- Concrete trees: `SimpleGraph.isTree_natLineGraph`, `SimpleGraph.dist_natLineGraph_zero`,
  `SimpleGraph.isTree_intLineGraph`, `SimpleGraph.dist_intLineGraph_zero`,
  `SimpleGraph.SphericallySymmetricVertex`, `SimpleGraph.sphericallySymmetricTree`,
  `SimpleGraph.isTree_sphericallySymmetricTree`,
  `SimpleGraph.instLocallyFiniteSphericallySymmetricTree`,
  `SimpleGraph.dist_root_sphericallySymmetricTree`,
  `SimpleGraph.isChild_sphericallySymmetricTree_iff`,
  `SimpleGraph.card_childrenFinset_sphericallySymmetricTree`,
  `SimpleGraph.card_levelFinset_sphericallySymmetricTree`,
  `SimpleGraph.infinite_sphericallySymmetricVertex_of_pos`, `SimpleGraph.homogeneousTree`,
  `SimpleGraph.periodicTree`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Level Finsets and Tree Confluent -/

section LevelAndConfluent

variable {V : Type*} {G : SimpleGraph V}

/-- The finite set of vertices at exact graph distance `n` from the root `o` in a locally finite
tree `G`. -/
noncomputable def IsTree.levelFinset (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ) :
    Finset V := by
  classical
  exact (hG.ballFinset o n).filter (fun v ↦ G.dist o v = n)

theorem IsTree.levelFinset_def (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ)
    [DecidablePred fun v : V ↦ G.dist o v = n] :
    hG.levelFinset o n = (hG.ballFinset o n).filter (fun v ↦ G.dist o v = n) := by
  classical ext v; simp [IsTree.levelFinset]

@[simp, grind =]
theorem IsTree.mem_levelFinset_iff (hG : G.IsTree) [G.LocallyFinite] {o v : V} {n : ℕ} :
    v ∈ hG.levelFinset o n ↔ G.dist o v = n := by
  classical
  rw [hG.levelFinset_def]
  simp only [Finset.mem_filter, hG.mem_ballFinset_iff, vertexLength_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

@[simp]
theorem IsTree.levelFinset_zero (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    hG.levelFinset o 0 = {o} := by
  ext v
  simp only [hG.mem_levelFinset_iff, Finset.mem_singleton, hG.connected.dist_eq_zero_iff, eq_comm]

/-- Level `n + 1` in a locally finite rooted tree is the union of child finsets from level `n`. -/
theorem IsTree.levelFinset_succ_eq_biUnion_childrenFinset (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (o : V) (n : ℕ) :
    hG.levelFinset o (n + 1) = (hG.levelFinset o n).biUnion (hG.childrenFinset o) := by
  ext v
  simp only [hG.mem_levelFinset_iff, Finset.mem_biUnion, hG.mem_childrenFinset_iff]
  constructor
  · intro hv
    have hne : v ≠ o := fun h ↦ by rw [h, dist_self] at hv; omega
    refine ⟨hG.treeParent o v, ?_, hG.isChild_treeParent hne⟩
    have hpar := hG.vertexLength_treeParent_add_one hne
    rw [vertexLength_def, vertexLength_def] at hpar; omega
  · rintro ⟨w, hw, hchild⟩; rw [(hG.isChild_iff_adj_and_dist_eq.mp hchild).2, hw]

/-- The size of level `n + 1` equals the sum of child counts over level `n`. -/
theorem IsTree.card_levelFinset_succ (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ) :
    (hG.levelFinset o (n + 1)).card =
      ∑ w ∈ hG.levelFinset o n, (hG.childrenFinset o w).card := by
  classical
  rw [hG.levelFinset_succ_eq_biUnion_childrenFinset, Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((hG.mem_childrenFinset_iff.mp hv₁).unique_parent (hG.mem_childrenFinset_iff.mp hv₂))

/-- Distinct levels of a locally finite rooted tree are disjoint. -/
theorem IsTree.disjoint_levelFinset_of_ne (hG : G.IsTree) [G.LocallyFinite] (o : V) {m n : ℕ}
    (hmn : m ≠ n) : Disjoint (hG.levelFinset o m) (hG.levelFinset o n) :=
  Finset.disjoint_left.mpr fun _ hm hn ↦
    hmn ((hG.mem_levelFinset_iff.mp hm).symm.trans (hG.mem_levelFinset_iff.mp hn))

/-- Among two ancestors of `v`, the one closer to the root is an ancestor of the other. -/
theorem IsTree.isAncestor_of_isAncestor_of_dist_le (hG : G.IsTree) {o u₁ u₂ v : V}
    (h₁ : hG.IsAncestor o u₁ v) (h₂ : hG.IsAncestor o u₂ v)
    (hle : G.dist o u₁ ≤ G.dist o u₂) : hG.IsAncestor o u₁ u₂ := by
  have hlen₁ := hG.uniquePath_length_eq_dist o u₁
  have hlen₂ := hG.uniquePath_length_eq_dist o u₂
  have hget₁ : (hG.uniquePath o v).getVert (G.dist o u₁) = u₁ := by
    rw [← hG.uniquePath_append_of_mem_support h₁, Walk.getVert_append]; simp [hlen₁]
  have hget₂ : (hG.uniquePath o v).getVert (G.dist o u₁) =
      (hG.uniquePath o u₂).getVert (G.dist o u₁) := by
    rw [← hG.uniquePath_append_of_mem_support h₂, Walk.getVert_append]
    simp only [hlen₂]
    split_ifs with hlt
    · rfl
    · have heq : G.dist o u₁ = G.dist o u₂ := by omega
      simp [heq, ← hlen₂]
  rw [hG.isAncestor_def, ← hget₁, hget₂]
  exact (hG.uniquePath o u₂).getVert_mem_support _

/-- The ancestors of a single vertex `v` in a rooted tree are linearly ordered by `IsAncestor`. -/
theorem IsTree.isAncestor_linear_of_isAncestor (hG : G.IsTree) {o u₁ u₂ v : V}
    (h₁ : hG.IsAncestor o u₁ v) (h₂ : hG.IsAncestor o u₂ v) :
    hG.IsAncestor o u₁ u₂ ∨ hG.IsAncestor o u₂ u₁ := by
  rcases le_total (G.dist o u₁) (G.dist o u₂) with hle | hle
  · exact Or.inl (hG.isAncestor_of_isAncestor_of_dist_le h₁ h₂ hle)
  · exact Or.inr (hG.isAncestor_of_isAncestor_of_dist_le h₂ h₁ hle)

/-- Two ancestors of the same vertex at equal root distance coincide. -/
theorem IsTree.eq_of_isAncestor_of_dist_eq (hG : G.IsTree) {o u₁ u₂ v : V}
    (h₁ : hG.IsAncestor o u₁ v) (h₂ : hG.IsAncestor o u₂ v)
    (hdist : G.dist o u₁ = G.dist o u₂) : u₁ = u₂ :=
  hG.isAncestor_antisymm (hG.isAncestor_of_isAncestor_of_dist_le h₁ h₂ hdist.le)
    (hG.isAncestor_of_isAncestor_of_dist_le h₂ h₁ hdist.ge)

/-- Existence and uniqueness of the deepest common ancestor (confluent) of `v` and `w` in `(G, o)`.
-/
theorem IsTree.existsUnique_confluent (hG : G.IsTree) (o v w : V) :
    ∃! c : V, ∀ u : V, hG.IsAncestor o u c ↔ hG.IsAncestor o u v ∧ hG.IsAncestor o u w := by
  classical
  let s : Finset V := hG.ancestorFinset o v ∩ hG.ancestorFinset o w
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image s (G.dist o) ⟨o, by simp [s]⟩
  have hcv : hG.IsAncestor o c v := by simpa [s] using (Finset.mem_inter.mp hc).1
  have hcw : hG.IsAncestor o c w := by simpa [s] using (Finset.mem_inter.mp hc).2
  refine ⟨c, fun u ↦ ⟨fun huc ↦ ⟨hG.isAncestor_trans huc hcv, hG.isAncestor_trans huc hcw⟩,
    fun ⟨huv, huw⟩ ↦ hG.isAncestor_of_isAncestor_of_dist_le huv hcv
      (hmax u (by simp [s, huv, huw]))⟩, fun c' hc' ↦ ?_⟩
  have hboth := (hc' c').mp (hG.isAncestor_refl o c')
  exact hG.isAncestor_antisymm
    (hG.isAncestor_of_isAncestor_of_dist_le hboth.1 hcv (hmax c' (by simp [s, hboth.1, hboth.2])))
    ((hc' c).mpr ⟨hcv, hcw⟩)

/-- The confluent (deepest common `o`-ancestor) `v ∧_o w` of `v` and `w` in `(G, o)`. -/
noncomputable def IsTree.confluent (hG : G.IsTree) (o v w : V) : V :=
  Classical.choose (hG.existsUnique_confluent o v w)

/-- Universal property of the confluent: `u` is an ancestor of `v ∧_o w` iff `u` is a common
ancestor of `v` and `w`. -/
@[simp, grind =]
theorem IsTree.isAncestor_confluent_iff (hG : G.IsTree) {o u v w : V} :
    hG.IsAncestor o u (hG.confluent o v w) ↔ hG.IsAncestor o u v ∧ hG.IsAncestor o u w :=
  (Classical.choose_spec (hG.existsUnique_confluent o v w)).1 u

/-- The confluent `v ∧_o w` is an ancestor of `v`. -/
theorem IsTree.confluent_isAncestor_left (hG : G.IsTree) (o v w : V) :
    hG.IsAncestor o (hG.confluent o v w) v :=
  (hG.isAncestor_confluent_iff.mp (hG.isAncestor_refl o (hG.confluent o v w))).1

/-- The confluent `v ∧_o w` is an ancestor of `w`. -/
theorem IsTree.confluent_isAncestor_right (hG : G.IsTree) (o v w : V) :
    hG.IsAncestor o (hG.confluent o v w) w :=
  (hG.isAncestor_confluent_iff.mp (hG.isAncestor_refl o (hG.confluent o v w))).2

/-- Characterization of equality with `hG.confluent o v w` via its universal property. -/
theorem IsTree.confluent_eq_of_forall (hG : G.IsTree) {o v w c : V}
    (hc : ∀ u : V, hG.IsAncestor o u c ↔ hG.IsAncestor o u v ∧ hG.IsAncestor o u w) :
    hG.confluent o v w = c :=
  ((Classical.choose_spec (hG.existsUnique_confluent o v w)).2 c hc).symm

/-- The tree confluent is symmetric in its two vertex arguments. -/
theorem IsTree.confluent_comm (hG : G.IsTree) (o v w : V) :
    hG.confluent o v w = hG.confluent o w v :=
  hG.confluent_eq_of_forall fun _ ↦ by rw [hG.isAncestor_confluent_iff, and_comm]

@[simp, grind =]
theorem IsTree.confluent_self (hG : G.IsTree) (o v : V) : hG.confluent o v v = v :=
  hG.confluent_eq_of_forall fun _ ↦ by simp

@[simp, grind =]
theorem IsTree.confluent_root_left (hG : G.IsTree) (o v : V) : hG.confluent o o v = o :=
  hG.confluent_eq_of_forall fun _ ↦ by
    simp only [hG.isAncestor_root_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ hG.isAncestor_root o v⟩, fun h ↦ h.1⟩

@[simp, grind =]
theorem IsTree.confluent_root_right (hG : G.IsTree) (o v : V) : hG.confluent o v o = o := by
  rw [hG.confluent_comm, hG.confluent_root_left]

/-- If `v` is an ancestor of `w`, then `v ∧_o w = v`. -/
theorem IsTree.confluent_eq_left_of_isAncestor (hG : G.IsTree) {o v w : V}
    (h : hG.IsAncestor o v w) : hG.confluent o v w = v :=
  hG.confluent_eq_of_forall fun _ ↦
    ⟨fun huv ↦ ⟨huv, hG.isAncestor_trans huv h⟩, fun hboth ↦ hboth.1⟩

/-- If `w` is an ancestor of `v`, then `v ∧_o w = w`. -/
theorem IsTree.confluent_eq_right_of_isAncestor (hG : G.IsTree) {o v w : V}
    (h : hG.IsAncestor o w v) : hG.confluent o v w = w := by
  rw [hG.confluent_comm]; exact hG.confluent_eq_left_of_isAncestor h

private lemma walk_support_eq_cons_tail {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

/-- The unique geodesic from `v` to `w` passes through their confluent `v ∧_o w`. -/
theorem IsTree.confluent_mem_uniquePath_support (hG : G.IsTree) (o v w : V) :
    hG.confluent o v w ∈ (hG.uniquePath v w).support := by
  let c := hG.confluent o v w
  have hcv := hG.confluent_isAncestor_left o v w
  have hcw := hG.confluent_isAncestor_right o v w
  let p₁ : G.Walk v c := hG.uniquePath v c
  let p₂ : G.Walk c w := hG.uniquePath c w
  have hmem_anc : ∀ {x y : V}, hG.IsAncestor o c y → x ∈ (hG.uniquePath c y).support →
      hG.IsAncestor o c x ∧ hG.IsAncestor o x y := by
    intro x y hcy hx
    have hxy_anc : hG.IsAncestor o x y := by
      rw [hG.isAncestor_def, ← hG.uniquePath_append_of_mem_support hcy]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx)
    have hd1 := hG.isAncestor_iff_dist_add_dist_eq.mp hcy
    have hd2 := hG.isAncestor_iff_dist_add_dist_eq.mp hxy_anc
    have hd3 := hG.dist_add_dist_eq_of_mem_uniquePath_support hx
    exact ⟨hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega), hxy_anc⟩
  have hpath : (p₁.append p₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnodup₂ := (hG.uniquePath_isPath c w).support_nodup
    have hsupp₂ := walk_support_eq_cons_tail p₂
    rw [hsupp₂, List.nodup_cons] at hnodup₂
    refine List.nodup_append.mpr ⟨(hG.uniquePath_isPath v c).support_nodup, hnodup₂.2,
      fun x hx₁ y hy₂ hxy ↦ ?_⟩
    subst hxy
    have hx_cv : x ∈ (hG.uniquePath c v).support := by
      rw [← hG.uniquePath_reverse v c, Walk.support_reverse, List.mem_reverse]; exact hx₁
    have hx_cw : x ∈ p₂.support := by rw [hsupp₂]; exact List.mem_cons_of_mem c hy₂
    obtain ⟨hcx, hxv⟩ := hmem_anc hcv hx_cv
    obtain ⟨_, hxw⟩ := hmem_anc hcw hx_cw
    have hxeq : x = c :=
      hG.isAncestor_antisymm (hG.isAncestor_confluent_iff.mpr ⟨hxv, hxw⟩) hcx
    exact hnodup₂.1 (hxeq ▸ hy₂)
  rw [← hG.uniquePath_eq_of_isPath hpath]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl p₁.end_mem_support)

/-- Graph distance splits additively through the confluent `v ∧_o w`. -/
theorem IsTree.dist_eq_dist_confluent_add (hG : G.IsTree) (o v w : V) :
    G.dist v w = G.dist v (hG.confluent o v w) + G.dist (hG.confluent o v w) w :=
  (hG.dist_add_dist_eq_of_mem_uniquePath_support (hG.confluent_mem_uniquePath_support o v w)).symm

/-- Tree-metric identity: `G.dist v w + 2 * G.dist o (v ∧_o w) = G.dist o v + G.dist o w`. -/
theorem IsTree.dist_add_two_mul_dist_confluent (hG : G.IsTree) (o v w : V) :
    G.dist v w + 2 * G.dist o (hG.confluent o v w) = G.dist o v + G.dist o w := by
  have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp (hG.confluent_isAncestor_left o v w)
  have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp (hG.confluent_isAncestor_right o v w)
  have h3 := hG.dist_eq_dist_confluent_add o v w
  rw [dist_comm (u := v) (v := hG.confluent o v w)] at h3; omega

end LevelAndConfluent

/-! ### Geodesic Downrays, Boundary, and Kőnig's Lemma -/

section DownraysAndKonig

variable {V : Type*} {G : SimpleGraph V}

/-- An infinite child-stepped geodesic ray starting at `v` in the rooted tree `(G, o)`. -/
def IsTree.IsDownrayFrom (hG : G.IsTree) (o v : V) (r : ℕ → V) : Prop :=
  r 0 = v ∧ ∀ n : ℕ, hG.IsChild o (r n) (r (n + 1))

theorem IsTree.isDownrayFrom_def (hG : G.IsTree) (o v : V) (r : ℕ → V) :
    hG.IsDownrayFrom o v r ↔ r 0 = v ∧ ∀ n : ℕ, hG.IsChild o (r n) (r (n + 1)) := Iff.rfl

/-- An infinite child-stepped geodesic ray starting at the root `o` in `(G, o)`. -/
def IsTree.IsDownray (hG : G.IsTree) (o : V) (r : ℕ → V) : Prop :=
  hG.IsDownrayFrom o o r

theorem IsTree.isDownray_def (hG : G.IsTree) (o : V) (r : ℕ → V) :
    hG.IsDownray o r ↔ hG.IsDownrayFrom o o r := Iff.rfl

/-- The boundary (space of rooted geodesic downrays) of a rooted tree `(G, o)`. -/
abbrev IsTree.Boundary (hG : G.IsTree) (o : V) := {r : ℕ → V // hG.IsDownray o r}

theorem IsTree.IsDownrayFrom.dist_root {hG : G.IsTree} {o v : V} {r : ℕ → V}
    (hr : hG.IsDownrayFrom o v r) (n : ℕ) : G.dist o (r n) = G.dist o v + n := by
  induction n with
  | zero => rw [hr.1, add_zero]
  | succ n ih => rw [(hG.isChild_iff_adj_and_dist_eq.mp (hr.2 n)).2, ih, add_assoc]

theorem IsTree.IsDownrayFrom.isAncestor_of_le {hG : G.IsTree} {o v : V} {r : ℕ → V}
    (hr : hG.IsDownrayFrom o v r) {m n : ℕ} (hmn : m ≤ n) : hG.IsAncestor o (r m) (r n) := by
  induction hmn with
  | refl => exact hG.isAncestor_refl o (r m)
  | @step k _ ih => exact hG.isAncestor_trans ih (hr.2 k).isAncestor

theorem IsTree.IsDownrayFrom.dist_eq {hG : G.IsTree} {o v : V} {r : ℕ → V}
    (hr : hG.IsDownrayFrom o v r) (m n : ℕ) :
    G.dist (r m) (r n) = ((m : ℤ) - n).natAbs := by
  rcases le_total m n with hmn | hnm
  · have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp (hr.isAncestor_of_le hmn)
    rw [hr.dist_root m, hr.dist_root n] at hadd; omega
  · have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp (hr.isAncestor_of_le hnm)
    rw [hr.dist_root m, hr.dist_root n, dist_comm (u := r n) (v := r m)] at hadd; omega

theorem IsTree.IsDownrayFrom.injective {hG : G.IsTree} {o v : V} {r : ℕ → V}
    (hr : hG.IsDownrayFrom o v r) : Function.Injective r := fun m n hmn ↦ by
  have hdist := congrArg (G.dist o) hmn
  rw [hr.dist_root m, hr.dist_root n] at hdist; omega

theorem IsTree.IsDownrayFrom.shift {hG : G.IsTree} {o v : V} {r : ℕ → V}
    (hr : hG.IsDownrayFrom o v r) (k : ℕ) : hG.IsDownrayFrom o (r k) (fun n ↦ r (k + n)) :=
  ⟨by simp, fun n ↦ by simpa [add_assoc] using hr.2 (k + n)⟩

private def walkPrefix {u v : V} : ∀ (p : G.Walk u v) (k : ℕ), G.Walk u (p.getVert k)
  | .nil, _ => .nil
  | .cons _ _, 0 => .nil
  | .cons h q, k + 1 => .cons h (walkPrefix q k)

private lemma dist_start_getVert_le {u v : V} (p : G.Walk u v) (k : ℕ) :
    G.dist u (p.getVert k) ≤ k := by
  refine (G.dist_le (walkPrefix p k)).trans ?_
  induction p generalizing k with
  | nil => simp [walkPrefix]
  | cons _ _ ih =>
    cases k with | zero => exact Nat.zero_le 0 | succ k => exact Nat.add_le_add_right (ih k) 1

private lemma dist_uniquePath_getVert (hG : G.IsTree) (o v : V) {k : ℕ} (hk : k ≤ G.dist o v) :
    G.dist o ((hG.uniquePath o v).getVert k) = k := by
  let p := hG.uniquePath o v
  have hlen : p.length = G.dist o v := hG.uniquePath_length_eq_dist o v
  have hle₁ := dist_start_getVert_le p k
  have hle₂ : G.dist (p.getVert k) v ≤ p.length - k := by
    have hrev := dist_start_getVert_le p.reverse (p.length - k)
    rwa [Walk.getVert_reverse, Nat.sub_sub_self (hlen.symm ▸ hk), dist_comm] at hrev
  have hadd := hG.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support k)
  change G.dist o (p.getVert k) = k; omega

/-- Prepending the unique root geodesic `hG.uniquePath o v` to a downray from `v` yields a rooted
downray from `o`. -/
theorem IsTree.IsDownrayFrom.prepend_uniquePath {hG : G.IsTree} {o v : V} {r : ℕ → V}
    (hr : hG.IsDownrayFrom o v r) :
    hG.IsDownray o (fun n ↦
      if n ≤ G.dist o v then (hG.uniquePath o v).getVert n else r (n - G.dist o v)) := by
  let p := hG.uniquePath o v
  have hlen : p.length = G.dist o v := hG.uniquePath_length_eq_dist o v
  refine ⟨by simp, fun n ↦ ?_⟩
  by_cases hlt : n < G.dist o v
  · have hle₂ : n + 1 ≤ G.dist o v := hlt
    simp only [hlt.le, hle₂, ↓reduceIte]
    rw [hG.isChild_iff_adj_and_dist_eq, dist_uniquePath_getVert hG o v hlt.le,
      dist_uniquePath_getVert hG o v hle₂]
    exact ⟨p.adj_getVert_succ (hlen.symm ▸ hlt), rfl⟩
  · by_cases heq : n = G.dist o v
    · subst heq
      simp only [le_refl, show ¬ G.dist o v + 1 ≤ G.dist o v by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      have hpend : p.getVert (G.dist o v) = v := by rw [← hlen, Walk.getVert_length]
      rw [hpend, ← hr.1]; exact hr.2 0
    · simp only [show ¬ n ≤ G.dist o v by omega, show ¬ n + 1 ≤ G.dist o v by omega, ↓reduceIte]
      rw [show n + 1 - G.dist o v = (n - G.dist o v) + 1 by omega]; exact hr.2 (n - G.dist o v)

/-- Any ancestor `u` of `r n` along a downray `r` from `v` at root distance `G.dist o v + k`
(`k ≤ n`) equals `r k`. -/
theorem IsTree.IsDownrayFrom.unique_at_dist {hG : G.IsTree} {o v u : V} {r : ℕ → V}
    (hr : hG.IsDownrayFrom o v r) {k n : ℕ} (hkn : k ≤ n)
    (hu : hG.IsAncestor o u (r n)) (hdist : G.dist o u = G.dist o v + k) : u = r k :=
  hG.eq_of_isAncestor_of_dist_eq hu (hr.isAncestor_of_le hkn) (hdist.trans (hr.dist_root k).symm)

/-- Kőnig's lemma on locally finite rooted trees: every infinite ancestor-closed subset `S` of the
sector of `v` containing `v` contains a geodesic downray starting at `v`. -/
theorem IsTree.exists_isDownrayFrom_of_infinite_ancestorClosed (hG : G.IsTree) [G.LocallyFinite]
    {o v : V} {S : Set V} (hS_sub : S ⊆ hG.sector o v) (hS_inf : S.Infinite) (hv : v ∈ S)
    (hclosed : ∀ u ∈ S, ∀ w : V, hG.IsAncestor o v w → hG.IsAncestor o w u → w ∈ S) :
    ∃ r : ℕ → V, hG.IsDownrayFrom o v r ∧ ∀ n : ℕ, r n ∈ S := by
  have hstep : ∀ x : V, x ∈ S → (S ∩ hG.sector o x).Infinite →
      ∃ c : V, hG.IsChild o x c ∧ c ∈ S ∧ (S ∩ hG.sector o c).Infinite := by
    intro x hx hinf
    have hcov : S ∩ hG.sector o x ⊆
        {x} ∪ ⋃ c ∈ (hG.childrenFinset o x : Set V), (S ∩ hG.sector o c) := by
      intro y ⟨hyS, hysec⟩
      rw [hG.sector_eq_insert_biUnion_children o x] at hysec
      rcases Set.mem_insert_iff.mp hysec with rfl | hyu
      · exact Set.mem_union_left _ rfl
      · refine Set.mem_union_right _ ?_
        simp only [Set.mem_iUnion, Finset.mem_coe, hG.mem_childrenFinset_iff] at hyu ⊢
        rcases hyu with ⟨c, hc, hyc⟩; exact ⟨c, hc, hyS, hyc⟩
    have hex : ∃ c ∈ (hG.childrenFinset o x : Set V), (S ∩ hG.sector o c).Infinite := by
      by_contra hfin; push Not at hfin
      exact hinf (((Set.finite_singleton x).union
        ((hG.childrenFinset o x).finite_toSet.biUnion fun c hc ↦ hfin c hc)).subset hcov)
    obtain ⟨c, hc_mem, hc_inf⟩ := hex
    have hchild := hG.mem_childrenFinset_iff.mp hc_mem
    obtain ⟨u, huS, hcu⟩ := hc_inf.nonempty
    exact ⟨c, hchild, hclosed u huS c (hG.isAncestor_trans (hS_sub hx) hchild.isAncestor) hcu,
      hc_inf⟩
  let P := {x : V // x ∈ S ∧ (S ∩ hG.sector o x).Infinite}
  let next : P → P := fun x ↦ ⟨Classical.choose (hstep x.val x.property.1 x.property.2),
    (Classical.choose_spec (hstep x.val x.property.1 x.property.2)).2⟩
  let seq : ℕ → P := fun n ↦
    Nat.rec ⟨v, hv, by rwa [Set.inter_eq_left.mpr hS_sub]⟩ (fun _ cur ↦ next cur) n
  exact ⟨fun n ↦ (seq n).val, ⟨rfl, fun n ↦
    (Classical.choose_spec (hstep (seq n).val (seq n).property.1 (seq n).property.2)).1⟩, fun n ↦
        (seq n).property.1⟩

/-- In a locally finite tree, `hG.sector o v` is infinite iff it admits a downray from `v`. -/
theorem IsTree.infinite_sector_iff_exists_isDownrayFrom (hG : G.IsTree) [G.LocallyFinite]
    (o v : V) : (hG.sector o v).Infinite ↔ ∃ r : ℕ → V, hG.IsDownrayFrom o v r := by
  refine ⟨fun hinf ↦ ?_, fun ⟨r, hr⟩ ↦ (Set.infinite_range_of_injective hr.injective).mono ?_⟩
  · obtain ⟨r, hr, -⟩ := hG.exists_isDownrayFrom_of_infinite_ancestorClosed
      Set.Subset.rfl hinf (hG.self_mem_sector o v) (fun _ _ _ hvw _ ↦ hvw)
    exact ⟨r, hr⟩
  · rintro _ ⟨n, rfl⟩; rw [hG.mem_sector_iff, ← hr.1]; exact hr.isAncestor_of_le (Nat.zero_le n)

/-- Every infinite locally finite rooted tree admits a geodesic downray from its root. -/
theorem IsTree.exists_isDownray_of_infinite (hG : G.IsTree) [G.LocallyFinite] [Infinite V]
    (o : V) : ∃ r : ℕ → V, hG.IsDownray o r := by
  simp_rw [hG.isDownray_def]
  rw [← hG.infinite_sector_iff_exists_isDownrayFrom o o, hG.sector_root]; exact Set.infinite_univ

/-- No finite rooted tree admits an infinite geodesic downray. -/
theorem IsTree.not_exists_isDownray_of_finite (hG : G.IsTree) [Finite V] (o : V) :
    ¬ ∃ r : ℕ → V, hG.IsDownray o r := fun ⟨r, hr⟩ ↦
  not_finite_iff_infinite.mpr (Infinite.of_injective r hr.injective) ‹Finite V›

end DownraysAndKonig

/-! ### Rooted Graph Automorphisms -/

section RootedAutomorphisms

variable {V : Type*} {G : SimpleGraph V}

/-- The type of root-fixing automorphisms of a rooted simple graph `(G, o)`. -/
abbrev RootedAut (G : SimpleGraph V) (o : V) := {φ : G ≃g G // φ o = o}

/-- The identity rooted automorphism of `(G, o)`. -/
def RootedAut.id (G : SimpleGraph V) (o : V) : G.RootedAut o := ⟨Iso.refl, rfl⟩

section Ops

variable {o : V}

/-- Composition `(φ.comp ψ) v = φ (ψ v)` of rooted automorphisms of `(G, o)`. -/
def RootedAut.comp (φ ψ : G.RootedAut o) : G.RootedAut o :=
  ⟨ψ.val.trans φ.val, by simp [ψ.property, φ.property]⟩

/-- The inverse of a rooted automorphism of `(G, o)`. -/
def RootedAut.symm (φ : G.RootedAut o) : G.RootedAut o :=
  ⟨φ.val.symm, (φ.val.symm_apply_eq).mpr φ.property.symm⟩

@[simp, grind =]
theorem RootedAut.id_apply (G : SimpleGraph V) (o v : V) : (RootedAut.id G o).val v = v := rfl

@[simp, grind =]
theorem RootedAut.comp_apply (φ ψ : G.RootedAut o) (v : V) : (φ.comp ψ).val v =
    φ.val (ψ.val v) := rfl

@[simp, grind =]
theorem RootedAut.symm_apply (φ : G.RootedAut o) (v : V) : φ.symm.val v = φ.val.symm v := rfl

@[simp]
theorem RootedAut.map_root (φ : G.RootedAut o) : φ.val o = o := φ.property

@[simp]
theorem RootedAut.comp_symm (φ : G.RootedAut o) : φ.comp φ.symm = RootedAut.id G o :=
  Subtype.ext (RelIso.ext fun v ↦ φ.val.apply_symm_apply v)

@[simp]
theorem RootedAut.symm_comp (φ : G.RootedAut o) : φ.symm.comp φ = RootedAut.id G o :=
  Subtype.ext (RelIso.ext fun v ↦ φ.val.symm_apply_apply v)

theorem RootedAut.map_dist (φ : G.RootedAut o) (u v : V) : G.dist (φ.val u) (φ.val v) =
    G.dist u v :=
  φ.val.dist_eq u v

@[simp]
theorem RootedAut.map_isAncestor_iff (φ : G.RootedAut o) (hG : G.IsTree) (u v : V) :
    hG.IsAncestor o (φ.val u) (φ.val v) ↔ hG.IsAncestor o u v := by
  have ho : ∀ x : V, G.dist o (φ.val x) = G.dist o x :=
      fun x ↦ by simpa [φ.property] using φ.map_dist o x
  rw [hG.isAncestor_iff_dist_add_dist_eq, hG.isAncestor_iff_dist_add_dist_eq,
    ho u, ho v, φ.map_dist]

@[simp]
theorem RootedAut.map_isChild_iff (φ : G.RootedAut o) (hG : G.IsTree) (u v : V) :
    hG.IsChild o (φ.val u) (φ.val v) ↔ hG.IsChild o u v := by
  rw [hG.isChild_def, hG.isChild_def, φ.val.map_adj_iff, φ.map_isAncestor_iff hG]

/-- Every rooted automorphism maps sectors onto sectors. -/
theorem RootedAut.image_sector (φ : G.RootedAut o) (hG : G.IsTree) (u : V) :
    φ.val '' hG.sector o u = hG.sector o (φ.val u) := by
  ext v
  simp only [Set.mem_image, hG.mem_sector_iff]
  refine ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (φ.map_isAncestor_iff hG u w).mpr hw, fun hv ↦ ⟨φ.val.symm v, ?_,
    φ.val.apply_symm_apply v⟩⟩
  rw [← φ.map_isAncestor_iff hG, φ.val.apply_symm_apply]; exact hv

/-- Every rooted automorphism commutes with the tree confluent. -/
theorem RootedAut.map_confluent (φ : G.RootedAut o) (hG : G.IsTree) (v w : V) :
    φ.val (hG.confluent o v w) = hG.confluent o (φ.val v) (φ.val w) := by
  symm
  refine hG.confluent_eq_of_forall fun u ↦ ?_
  have hu : u = φ.val (φ.val.symm u) := (φ.val.apply_symm_apply u).symm
  rw [hu, φ.map_isAncestor_iff hG, φ.map_isAncestor_iff hG, φ.map_isAncestor_iff hG,
    hG.isAncestor_confluent_iff]

/-- Every rooted automorphism maps each level finset onto itself. -/
theorem RootedAut.map_levelFinset (φ : G.RootedAut o) (hG : G.IsTree) [G.LocallyFinite] (n : ℕ) :
    (hG.levelFinset o n).map φ.val.toEquiv.toEmbedding = hG.levelFinset o n := by
  have ho : ∀ x : V, G.dist o (φ.val x) = G.dist o x :=
      fun x ↦ by simpa [φ.property] using φ.map_dist o x
  ext v
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, hG.mem_levelFinset_iff]
  refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (ho u).trans hu, fun hv ↦ ⟨φ.val.symm v, ?_,
    φ.val.apply_symm_apply v⟩⟩
  rw [← ho, φ.val.apply_symm_apply, hv]

@[simp]
theorem RootedAut.map_isDownrayFrom_iff (φ : G.RootedAut o) (hG : G.IsTree) (v : V) (r : ℕ → V) :
    hG.IsDownrayFrom o (φ.val v) (fun n ↦ φ.val (r n)) ↔ hG.IsDownrayFrom o v r := by
  rw [hG.isDownrayFrom_def, hG.isDownrayFrom_def]
  simp only [φ.val.injective.eq_iff, φ.map_isChild_iff hG]

end Ops

end RootedAutomorphisms

/-! ### Canonical Concrete Trees -/

section ConcreteTrees

private lemma natLineGraph_eq_hasse : natLineGraph = hasse ℕ := by
  ext a b
  rw [natLineGraph_adj, hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq,
    abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

private lemma intLineGraph_eq_hasse : intLineGraph = hasse ℤ := by
  ext a b; rw [intLineGraph_adj, hasse_int_adj_iff, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- The nearest-neighbor natural-number line graph `SimpleGraph.natLineGraph` is a tree. -/
theorem isTree_natLineGraph : natLineGraph.IsTree := by
  rw [natLineGraph_eq_hasse]
  exact ⟨⟨preconnected_hasse_of_succOrder ℕ⟩, isAcyclic_hasse_of_linearOrder ℕ⟩

@[simp]
theorem dist_natLineGraph_zero (n : ℕ) : natLineGraph.dist 0 n = n := by
  change (natLineGraph.edist 0 n).toNat = n; simp

/-- The nearest-neighbor integer line graph `SimpleGraph.intLineGraph` is a tree. -/
theorem isTree_intLineGraph : intLineGraph.IsTree := by
  rw [intLineGraph_eq_hasse]; exact isTree_hasse_int

@[simp]
theorem dist_intLineGraph_zero (a : ℤ) : intLineGraph.dist 0 a = a.natAbs := by
  change (intLineGraph.edist 0 a).toNat = a.natAbs; simp

/-- Vertices of the spherically symmetric rooted tree with level-`i` branching degree `deg i`:
finite sequences of nonnegative integers whose `i`-th entry is strictly less than `deg i`. -/
abbrev SphericallySymmetricVertex (deg : ℕ → ℕ) :=
  {l : List ℕ // ∀ i (hi : i < l.length), l[i] < deg i}

namespace SphericallySymmetricVertex

/-- The root vertex `[]` of `SphericallySymmetricVertex deg`. -/
def root (deg : ℕ → ℕ) : SphericallySymmetricVertex deg :=
  ⟨[], fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩

@[simp, grind =]
theorem root_val (deg : ℕ → ℕ) : (root deg).val = [] := rfl

section Ops

variable {deg : ℕ → ℕ}

/-- Appending a child index `k < deg v.1.length` to a vertex `v`. -/
def snoc (v : SphericallySymmetricVertex deg) (k : ℕ) (hk : k < deg v.val.length) :
    SphericallySymmetricVertex deg :=
  ⟨v.val ++ [k], fun i hi ↦ by
    by_cases h : i < v.val.length
    · rw [List.getElem_append_left h]; exact v.property i h
    · have heq : i = v.val.length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      subst heq; simpa using hk⟩

@[simp, grind =]
theorem snoc_val (v : SphericallySymmetricVertex deg) (k : ℕ) (hk : k < deg v.val.length) :
    (v.snoc k hk).val = v.val ++ [k] := rfl

/-- The parent of `v` obtained by dropping the last coordinate (sending `root` to itself). -/
def parent (v : SphericallySymmetricVertex deg) : SphericallySymmetricVertex deg :=
  ⟨v.val.dropLast, fun i hi ↦ by
    rw [List.getElem_dropLast]; exact v.property i (lt_of_lt_of_le hi (by simp))⟩

@[simp, grind =]
theorem parent_val (v : SphericallySymmetricVertex deg) : v.parent.val = v.val.dropLast := rfl

@[simp]
theorem parent_root (deg : ℕ → ℕ) : (root deg).parent = root deg := Subtype.ext rfl

@[simp]
theorem parent_snoc (v : SphericallySymmetricVertex deg) (k : ℕ) (hk : k < deg v.val.length) :
    (v.snoc k hk).parent = v := Subtype.ext (by simp)

theorem eq_snoc_parent_iff {u v : SphericallySymmetricVertex deg} :
    (∃ (k : ℕ) (hk : k < deg u.val.length), v = u.snoc k hk) ↔ v ≠ root deg ∧ v.parent = u := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun h ↦ ?_, parent_snoc u k hk⟩
    have hlen := congrArg (fun x : SphericallySymmetricVertex deg ↦ x.val.length) h; simp at hlen
  · rintro ⟨hne, rfl⟩
    have hv : v.val ≠ [] := fun h ↦ hne (Subtype.ext h)
    have hpos : 0 < v.val.length := List.length_pos_of_ne_nil hv
    have hlen : v.parent.val.length = v.val.length - 1 := by simp
    refine ⟨v.val[v.val.length - 1], by rw [hlen]; exact v.property _ (by omega), Subtype.ext ?_⟩
    rw [snoc_val, parent_val, ← List.getLast_eq_getElem hv, List.dropLast_append_getLast hv]

end Ops

end SphericallySymmetricVertex

/-- The spherically symmetric rooted tree with level-`n` child counts `deg n`: two vertices are
adjacent iff one is obtained from the other by appending a single child index. -/
def sphericallySymmetricTree (deg : ℕ → ℕ) : SimpleGraph (SphericallySymmetricVertex deg) where
  Adj u v := (∃ (k : ℕ) (hk : k < deg u.val.length), v = u.snoc k hk) ∨
    (∃ (k : ℕ) (hk : k < deg v.val.length), u = v.snoc k hk)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨k, hk, hu⟩ | ⟨k, hk, hu⟩
    all_goals
      have hlen := congrArg
          (fun x : SphericallySymmetricVertex deg ↦ x.val.length) hu; simp at hlen⟩

theorem sphericallySymmetricTree_def (deg : ℕ → ℕ) :
    (sphericallySymmetricTree deg).Adj = fun u v ↦
      (∃ (k : ℕ) (hk : k < deg u.val.length), v = u.snoc k hk) ∨
        (∃ (k : ℕ) (hk : k < deg v.val.length), u = v.snoc k hk) := rfl

@[simp, grind =]
theorem sphericallySymmetricTree_adj {deg : ℕ → ℕ} {u v : SphericallySymmetricVertex deg} :
    (sphericallySymmetricTree deg).Adj u v ↔
      (∃ (k : ℕ) (hk : k < deg u.val.length), v = u.snoc k hk) ∨
        (∃ (k : ℕ) (hk : k < deg v.val.length), u = v.snoc k hk) := Iff.rfl

private lemma exists_walk_root_sphericallySymmetricTree (deg : ℕ → ℕ)
    (v : SphericallySymmetricVertex deg) :
    ∃ p : (sphericallySymmetricTree deg).Walk (.root deg) v, p.length = v.val.length := by
  suffices ∀ n : ℕ, ∀ w : SphericallySymmetricVertex deg, w.val.length = n →
      ∃ p : (sphericallySymmetricTree deg).Walk (.root deg) w, p.length = n from
    this v.val.length v rfl
  intro n; induction n with
  | zero => intro w hw; exact (Subtype.ext (List.eq_nil_of_length_eq_zero hw) : w = .root deg) ▸
      ⟨.nil, rfl⟩
  | succ n ih =>
    intro w hw
    have hne : w ≠ .root deg := fun h ↦ by
      rw [h, SphericallySymmetricVertex.root_val, List.length_nil] at hw; omega
    obtain ⟨p, hp⟩ := ih w.parent (by simp [hw])
    have hadj : (sphericallySymmetricTree deg).Adj w.parent w :=
      sphericallySymmetricTree_adj.mpr
        (Or.inl (SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hne, rfl⟩))
    exact ⟨p.concat hadj, by simp [hp]⟩

private lemma length_diff_le_walk_sphericallySymmetricTree {deg : ℕ → ℕ}
    {u v : SphericallySymmetricVertex deg} (p : (sphericallySymmetricTree deg).Walk u v) :
    ((u.val.length : ℤ) - v.val.length).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy tail ih =>
    have hstep : y.val.length = x.val.length + 1 ∨ x.val.length = y.val.length + 1 := by
      rcases hxy with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    rw [Walk.length_cons]; omega

/-- The spherically symmetric graph `SimpleGraph.sphericallySymmetricTree deg` is a tree. -/
theorem isTree_sphericallySymmetricTree (deg : ℕ → ℕ) : (sphericallySymmetricTree deg).IsTree := by
  refine ⟨{ preconnected := ?_, nonempty := ⟨.root deg⟩ }, ?_⟩
  · intro u v
    obtain ⟨p, -⟩ := exists_walk_root_sphericallySymmetricTree deg u
    obtain ⟨q, -⟩ := exists_walk_root_sphericallySymmetricTree deg v
    exact ⟨p.reverse.append q⟩
  · intro u c hc
    classical
    obtain ⟨m, hm_mem, hmax⟩ := Finset.exists_max_image c.support.toFinset
      (fun x : SphericallySymmetricVertex deg ↦ x.val.length)
      ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    have hm : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hm
    have hc' : c'.IsCycle := hc.rotate hm
    have hmax' : ∀ x ∈ c'.support, x.val.length ≤ m.val.length := fun x hx ↦
      hmax x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c m hm).mp hx))
    cases hce : c' with
    | nil => exact hc'.ne_nil hce
    | @cons _ a _ h₁ q =>
      have hnodup : (Walk.cons h₁ q).edges.Nodup := hce ▸ hc'.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnodup
      cases hqr : q.reverse with
      | nil => exact h₁.ne rfl
      | @cons _ b _ h₂ r =>
        have ha_mem : a ∈ c'.support := hce ▸ List.mem_cons_of_mem m q.start_mem_support
        have hb_mem : b ∈ c'.support := by
          rw [hce, Walk.support_cons]
          refine List.mem_cons_of_mem m ?_
          have hb_rev : b ∈ q.reverse.support := hqr ▸ List.mem_cons_of_mem m r.start_mem_support
          rwa [Walk.support_reverse, List.mem_reverse] at hb_rev
        have hpar_eq : ∀ {y : SphericallySymmetricVertex deg},
            (sphericallySymmetricTree deg).Adj m y → y.val.length ≤ m.val.length →
                m.parent = y := by
          intro y hadj hle
          rcases hadj with ⟨_, _, rfl⟩ | ⟨_, _, hm_eq⟩
          · simp at hle
          · rw [hm_eq, SphericallySymmetricVertex.parent_snoc]
        have hab : a = b :=
          (hpar_eq h₁ (hmax' a ha_mem)).symm.trans (hpar_eq h₂ (hmax' b hb_mem))
        have hmem_edge : s(m, b) ∈ q.edges := by
          have : s(m, b) ∈ q.reverse.edges := by rw [hqr, Walk.edges_cons]; exact List.mem_cons_self
          rwa [Walk.edges_reverse, List.mem_reverse] at this
        exact hnodup.1 (hab ▸ hmem_edge)

/-- The spherically symmetric tree `SimpleGraph.sphericallySymmetricTree deg` is locally finite. -/
noncomputable instance instLocallyFiniteSphericallySymmetricTree (deg : ℕ → ℕ) :
    (sphericallySymmetricTree deg).LocallyFinite := fun u ↦ by
  have hsub : (sphericallySymmetricTree deg).neighborSet u ⊆
      insert u.parent (Set.range fun k : Fin (deg u.val.length) ↦ u.snoc k.val k.isLt) := by
    intro v hv
    rcases hv with ⟨k, hk, rfl⟩ | ⟨_, _, hu⟩
    · exact Set.mem_insert_of_mem _ ⟨⟨k, hk⟩, rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (by rw [hu, SphericallySymmetricVertex.parent_snoc]))
  exact ((Set.finite_range _).insert u.parent |>.subset hsub).fintype

@[simp]
theorem dist_root_sphericallySymmetricTree (deg : ℕ → ℕ) (v : SphericallySymmetricVertex deg) :
    (sphericallySymmetricTree deg).dist (.root deg) v = v.val.length := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_root_sphericallySymmetricTree deg v
    exact hp ▸ (sphericallySymmetricTree deg).dist_le p
  · obtain ⟨p, hp⟩ :=
      (isTree_sphericallySymmetricTree deg).connected.exists_walk_length_eq_dist (.root deg) v
    have hle := length_diff_le_walk_sphericallySymmetricTree p
    rw [hp, SphericallySymmetricVertex.root_val, List.length_nil] at hle; simpa using hle

theorem isChild_sphericallySymmetricTree_iff (deg : ℕ → ℕ)
    {u v : SphericallySymmetricVertex deg} :
    (isTree_sphericallySymmetricTree deg).IsChild (.root deg) u v ↔
      ∃ (k : ℕ) (hk : k < deg u.val.length), v = u.snoc k hk := by
  rw [(isTree_sphericallySymmetricTree deg).isChild_iff_adj_and_dist_eq,
    dist_root_sphericallySymmetricTree, dist_root_sphericallySymmetricTree,
    sphericallySymmetricTree_adj]
  refine ⟨fun ⟨h, hlen⟩ ↦ ?_, fun ⟨k, hk, hv⟩ ↦ ⟨Or.inl ⟨k, hk, hv⟩, by simp [hv]⟩⟩
  rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact ⟨k, hk, rfl⟩
  · simp at hlen; omega

/-- Every vertex `u` in `sphericallySymmetricTree deg` has exactly `deg u.1.length` children. -/
theorem card_childrenFinset_sphericallySymmetricTree (deg : ℕ → ℕ)
    (u : SphericallySymmetricVertex deg) :
    ((isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) u).card =
      deg u.val.length := by
  classical
  let f : Fin (deg u.val.length) → SphericallySymmetricVertex deg := fun k ↦ u.snoc k.val k.isLt
  have hfinj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hval := congrArg Subtype.val hk
    simp only [f, SphericallySymmetricVertex.snoc_val, List.append_cancel_left_eq,
      List.cons.injEq, and_true] at hval
    exact Fin.ext hval
  have hset : (isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) u =
      Finset.univ.image f := by
    ext v
    simp only [IsTree.mem_childrenFinset_iff, isChild_sphericallySymmetricTree_iff,
      Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨k, hk, hv⟩ ↦ ⟨⟨k, hk⟩, hv.symm⟩, fun ⟨k, hv⟩ ↦ ⟨k.val, k.isLt, hv.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-- Level `n` of `sphericallySymmetricTree deg` has cardinality `∏ i ∈ Finset.range n, deg i`. -/
theorem card_levelFinset_sphericallySymmetricTree (deg : ℕ → ℕ) (n : ℕ) :
    ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) n).card =
      ∏ i ∈ Finset.range n, deg i := by
  induction n with
  | zero =>
    rw [(isTree_sphericallySymmetricTree deg).levelFinset_zero, Finset.card_singleton,
      Finset.prod_range_zero]
  | succ n ih =>
    rw [(isTree_sphericallySymmetricTree deg).card_levelFinset_succ, Finset.prod_range_succ, ← ih]
    calc
      ∑ u ∈ (isTree_sphericallySymmetricTree deg).levelFinset (.root deg) n,
          ((isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) u).card
        = ∑ _u ∈ (isTree_sphericallySymmetricTree deg).levelFinset (.root deg) n, deg n :=
          Finset.sum_congr rfl fun u hu ↦ by
            have hlen : u.val.length = n := by
              simpa [dist_root_sphericallySymmetricTree] using
                (isTree_sphericallySymmetricTree deg).mem_levelFinset_iff.mp hu
            rw [card_childrenFinset_sphericallySymmetricTree, hlen]
      _ = ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) n).card * deg n := by
          rw [Finset.sum_const, smul_eq_mul]

/-- If every level has positive branching degree, `SphericallySymmetricVertex deg` is infinite. -/
theorem infinite_sphericallySymmetricVertex_of_pos {deg : ℕ → ℕ} (hdeg : ∀ n : ℕ, 0 < deg n) :
    Infinite (SphericallySymmetricVertex deg) := by
  let f : ℕ → SphericallySymmetricVertex deg := fun n ↦
    ⟨List.replicate n 0, fun i hi ↦ by rw [List.getElem_replicate]; exact hdeg i⟩
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  simpa [f] using congrArg (fun x : SphericallySymmetricVertex deg ↦ x.val.length) hmn

/-- The homogeneous `d`-ary rooted tree in which every vertex has exactly `d` children. -/
def homogeneousTree (d : ℕ) : SimpleGraph (SphericallySymmetricVertex fun _ ↦ d) :=
  sphericallySymmetricTree fun _ ↦ d

theorem homogeneousTree_def (d : ℕ) :
    homogeneousTree d = sphericallySymmetricTree (fun _ ↦ d) := rfl

/-- The homogeneous `d`-ary rooted tree is a tree. -/
theorem isTree_homogeneousTree (d : ℕ) : (homogeneousTree d).IsTree :=
  isTree_sphericallySymmetricTree _

/-- The homogeneous `d`-ary rooted tree is locally finite. -/
noncomputable instance instLocallyFiniteHomogeneousTree (d : ℕ) :
    (homogeneousTree d).LocallyFinite := instLocallyFiniteSphericallySymmetricTree _

/-- Every vertex in `homogeneousTree d` has exactly `d` children. -/
theorem card_childrenFinset_homogeneousTree (d : ℕ) (v : SphericallySymmetricVertex fun _ ↦ d) :
    ((isTree_homogeneousTree d).childrenFinset (.root _) v).card = d :=
  card_childrenFinset_sphericallySymmetricTree (fun _ ↦ d) v

/-- Level `n` of `homogeneousTree d` has cardinality `d ^ n`. -/
theorem card_levelFinset_homogeneousTree (d n : ℕ) :
    ((isTree_homogeneousTree d).levelFinset (.root _) n).card = d ^ n := by
  have h := card_levelFinset_sphericallySymmetricTree (fun _ ↦ d) n
  simp only [Finset.prod_const, Finset.card_range] at h; exact h

/-- The `(p, b)`-periodic rooted tree: vertices at depth divisible by `p` have `b` children and
all other vertices have `1` child. -/
def periodicTree (p b : ℕ) :
    SimpleGraph (SphericallySymmetricVertex fun n ↦ if n % p = 0 then b else 1) :=
  sphericallySymmetricTree fun n ↦ if n % p = 0 then b else 1

theorem periodicTree_def (p b : ℕ) :
    periodicTree p b = sphericallySymmetricTree (fun n ↦ if n % p = 0 then b else 1) := rfl

/-- The `(p, b)`-periodic rooted tree is a tree. -/
theorem isTree_periodicTree (p b : ℕ) : (periodicTree p b).IsTree :=
  isTree_sphericallySymmetricTree _

/-- The `(p, b)`-periodic rooted tree is locally finite. -/
noncomputable instance instLocallyFinitePeriodicTree (p b : ℕ) :
    (periodicTree p b).LocallyFinite := instLocallyFiniteSphericallySymmetricTree _

/-- A vertex `v` in `periodicTree p b` has `b` children when `p ∣ v.1.length` and `1` otherwise. -/
theorem card_childrenFinset_periodicTree (p b : ℕ)
    (v : SphericallySymmetricVertex fun n ↦ if n % p = 0 then b else 1) :
    ((isTree_periodicTree p b).childrenFinset (.root _) v).card =
      if v.val.length % p = 0 then b else 1 :=
  card_childrenFinset_sphericallySymmetricTree (fun n ↦ if n % p = 0 then b else 1) v

/-! ### Non-Vacuity and Negative Witnesses -/

/-- Positive witness on `[Nontrivial ℕ]`: `id` is a rooted downray in `natLineGraph`. -/
theorem isDownray_natLineGraph_id : isTree_natLineGraph.IsDownray 0 id := by
  refine ⟨rfl, fun n ↦ ?_⟩
  rw [isTree_natLineGraph.isChild_iff_adj_and_dist_eq, natLineGraph_adj,
    dist_natLineGraph_zero, dist_natLineGraph_zero]
  simp only [id_eq, and_true]
  have hsub : ((n : ℤ) - ((n + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
  rw [hsub]; norm_num

/-- Negative witness on `[Nontrivial ℕ]`: the constant sequence `0` is not a downray. -/
theorem not_isDownray_natLineGraph_const : ¬ isTree_natLineGraph.IsDownray 0 (fun _ ↦ 0) :=
  fun h ↦ (h.2 0).ne rfl

/-- Negative witness on a finite nontrivial tree: root degree `2`, depth `1` admits no downray. -/
theorem not_exists_isDownray_finiteStar :
    let deg : ℕ → ℕ := fun n ↦ if n = 0 then 2 else 0
    Nontrivial (SphericallySymmetricVertex deg) ∧
      ¬ ∃ r : ℕ → SphericallySymmetricVertex deg,
        (isTree_sphericallySymmetricTree deg).IsDownray (.root deg) r := by
  intro deg
  have hnt : Nontrivial (SphericallySymmetricVertex deg) :=
    ⟨SphericallySymmetricVertex.root deg,
      (SphericallySymmetricVertex.root deg).snoc 0 (by simp [deg]), fun h ↦ by
        have hlen := congrArg
            (fun x : SphericallySymmetricVertex deg ↦ x.val.length) h; simp at hlen⟩
  have hfin : Finite (SphericallySymmetricVertex deg) :=
    Set.finite_univ_iff.mp
      (((isTree_sphericallySymmetricTree deg).ballFinset (.root deg) 1).finite_toSet.subset
        fun v _ ↦ by
          rw [Finset.mem_coe, IsTree.mem_ballFinset_iff, vertexLength_def,
            dist_root_sphericallySymmetricTree]
          by_contra hgt; have hbound := v.property 1 (by omega); simp [deg] at hbound)
  exact ⟨hnt, (isTree_sphericallySymmetricTree deg).not_exists_isDownray_of_finite (.root deg)⟩

/-- Positive witness on `[Nontrivial ℤ]`: negation is a non-identity rooted automorphism of
`(intLineGraph, 0)`. -/
theorem exists_ne_id_rootedAut_intLineGraph :
    ∃ φ : intLineGraph.RootedAut 0, φ ≠ RootedAut.id intLineGraph 0 := by
  let negIso : intLineGraph ≃g intLineGraph :=
    { toEquiv := Equiv.neg ℤ
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.neg_apply, intLineGraph_adj]
        have hsub : (-a) - (-b) = -(a - b) := by ring
        rw [hsub, abs_neg] }
  refine ⟨⟨negIso, by simp [negIso]⟩, fun h ↦ ?_⟩
  have h1 := congrArg (fun ψ : intLineGraph.RootedAut 0 ↦ ψ.val 1) h; simp [negIso] at h1

end ConcreteTrees

end SimpleGraph
