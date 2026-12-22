module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Rooted Forests and Parent-Map Tree Characterizations

This module develops rooted forests on `SimpleGraph V`, their canonical bijection with trees on
`Option V`, the parent-map characterization and permutation-equivariance criterion for rooted
trees, and the edge--non-root bijection on rooted forests.

## Main declarations

- `SimpleGraph.IsRootedForest`, `SimpleGraph.isRootedForest_def`, `SimpleGraph.isRootedForest_iff`,
  `SimpleGraph.IsRootedForest.isAcyclic`, `SimpleGraph.IsRootedForest.existsUnique_root`,
  `SimpleGraph.IsTree.isRootedForest_singleton`, `SimpleGraph.isRootedForest_empty`
- `SimpleGraph.optionTreeOfForest`, `SimpleGraph.isTree_optionTreeOfForest`,
  `SimpleGraph.isRootedForest_of_optionTree`, `SimpleGraph.rootedForestEquivTreeOption`
- `SimpleGraph.IsTree.rootParent`, `SimpleGraph.IsTree.rootParent_self`,
  `SimpleGraph.IsTree.adj_rootParent_of_ne`, `SimpleGraph.IsTree.dist_rootParent_add_one`,
  `SimpleGraph.IsTree.rootParent_eq_iff`, `SimpleGraph.IsTree.adj_iff_rootParent`,
  `SimpleGraph.IsTree.iterate_rootParent_dist`, `SimpleGraph.IsTree.comap_perm_eq_iff_rootParent`
- `SimpleGraph.graphOfParentMap`, `SimpleGraph.isTree_graphOfParentMap`,
  `SimpleGraph.rootedTreeEquivParentMap`
- `SimpleGraph.IsRootedForest.rootOf`, `SimpleGraph.IsRootedForest.forestParent`,
  `SimpleGraph.IsRootedForest.forestParent_eq_iff`,
  `SimpleGraph.IsRootedForest.edgeEquivNonRoot`

## References

* Kenneth Levasseur, *"Pass the Buck" on a Rooted Tree*, arXiv:2101.02572 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Rooted Forests and the `Option`-Tree Equivalence -/

section RootedForestOption

variable {V : Type*}

/-- A rooted forest on `V` is an acyclic simple graph `F` together with `roots : Set V`
containing a unique vertex in each connected component of `F`. -/
def IsRootedForest (F : SimpleGraph V) (roots : Set V) : Prop :=
  F.IsAcyclic ∧
    ∀ c : F.ConnectedComponent, ∃! r : V, r ∈ roots ∧ F.connectedComponentMk r = c

/-- Definitional characterization of `SimpleGraph.IsRootedForest`. -/
theorem isRootedForest_def (F : SimpleGraph V) (roots : Set V) :
    F.IsRootedForest roots ↔ F.IsAcyclic ∧
      ∀ c : F.ConnectedComponent, ∃! r : V, r ∈ roots ∧ F.connectedComponentMk r = c :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsRootedForest`. -/
@[simp, grind =] theorem isRootedForest_iff (F : SimpleGraph V) (roots : Set V) :
    F.IsRootedForest roots ↔ F.IsAcyclic ∧
      ∀ c : F.ConnectedComponent, ∃! r : V, r ∈ roots ∧ F.connectedComponentMk r = c :=
  Iff.rfl

/-- A rooted forest is acyclic. -/
theorem IsRootedForest.isAcyclic {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) : F.IsAcyclic := hF.1

/-- Every connected component of a rooted forest contains a unique root. -/
theorem IsRootedForest.existsUnique_root {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (c : F.ConnectedComponent) :
    ∃! r : V, r ∈ roots ∧ F.connectedComponentMk r = c := hF.2 c

/-- A tree `T` with a chosen singleton root `{r}` is a rooted forest. -/
theorem IsTree.isRootedForest_singleton {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    T.IsRootedForest {r} := by
  refine ⟨hT.isAcyclic, fun c ↦ ⟨r, ⟨rfl, ?_⟩, fun y ⟨hy, _⟩ ↦ hy⟩⟩
  obtain ⟨v, rfl⟩ := Quot.exists_rep c; exact ConnectedComponent.sound (hT.connected r v)

/-- On an empty vertex type, `(⊥, ∅)` is a rooted forest. -/
theorem isRootedForest_empty [IsEmpty V] : (⊥ : SimpleGraph V).IsRootedForest ∅ :=
  ⟨isAcyclic_bot, fun c ↦ (isEmpty_iff.mp ‹IsEmpty V› c.nonempty_supp.some).elim⟩

/-- Adjoin a virtual root `none : Option V` connected to every vertex in `roots` to `F`. -/
def optionTreeOfForest (F : SimpleGraph V) (roots : Set V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => F.Adj u v | none, some r => r ∈ roots
    | some r, none => r ∈ roots | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h ↦ by cases a with | none => exact h | some u => exact F.loopless.irrefl u h⟩

@[simp, grind =] theorem optionTreeOfForest_adj_some (F : SimpleGraph V) (roots : Set V)
    (u v : V) : (optionTreeOfForest F roots).Adj (some u) (some v) ↔ F.Adj u v := Iff.rfl

@[simp, grind =] theorem optionTreeOfForest_adj_none_some (F : SimpleGraph V) (roots : Set V)
    (r : V) : (optionTreeOfForest F roots).Adj none (some r) ↔ r ∈ roots := Iff.rfl

@[simp, grind =] theorem optionTreeOfForest_adj_some_none (F : SimpleGraph V) (roots : Set V)
    (r : V) : (optionTreeOfForest F roots).Adj (some r) none ↔ r ∈ roots := Iff.rfl

/-- The virtual root `none` is not adjacent to itself in `optionTreeOfForest F roots`. -/
theorem optionTreeOfForest_adj_none (F : SimpleGraph V) (roots : Set V) :
    ¬ (optionTreeOfForest F roots).Adj none none := id

private def optionComplIso (T : SimpleGraph (Option V)) :
    T.comap Option.some ≃g T.induce ({none}ᶜ : Set (Option V)) where
  toFun v := ⟨some v, Option.some_ne_none v⟩
  invFun := fun | ⟨some v, _⟩ => v | ⟨none, h⟩ => (h rfl).elim
  left_inv _ := rfl
  right_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some _ => rfl
  map_rel_iff' := Iff.rfl

private def walkOfOptionNeNone {F : SimpleGraph V} {roots : Set V} :
    ∀ {a b : V} (w : (optionTreeOfForest F roots).Walk (some a) (some b)),
      (∀ z ∈ w.support, z ≠ none) → F.Walk a b
  | _, _, .nil, _ => Walk.nil
  | _, _, .cons (v := none) _ _, hw => absurd rfl (hw none (by simp))
  | _, _, .cons (v := some _) hxy rest, hw =>
    Walk.cons hxy (walkOfOptionNeNone rest fun u hu ↦ hw u (List.mem_cons_of_mem _ hu))

/-- Attaching `none` to all roots of a rooted forest `(F, roots)` yields a tree on `Option V`. -/
theorem isTree_optionTreeOfForest {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) : (optionTreeOfForest F roots).IsTree := by
  classical
  let T := optionTreeOfForest F roots
  have hreach : ∀ x : Option V, T.Reachable none x := by
    rintro (_ | v); · exact Reachable.refl none
    obtain ⟨r, ⟨hr_mem, hr_comp⟩, _⟩ := hF.2 (F.connectedComponentMk v)
    exact (Adj.reachable ((optionTreeOfForest_adj_none_some F roots r).mpr hr_mem)).trans
      ((ConnectedComponent.exact hr_comp).map ⟨some, fun h ↦ h⟩)
  refine ⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩, fun v c hc ↦ ?_⟩
  by_cases hnone : none ∈ c.support
  · let c' := c.rotate none hnone; have hc' := hc.rotate hnone; have hnil := hc'.not_nil
    obtain ⟨r₁, hr₁⟩ : ∃ r₁ : V, c'.snd = some r₁ :=
      match h : c'.snd with | none => absurd h (c'.adj_snd hnil).ne' | some r₁ => ⟨r₁, rfl⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r₂ : V, c'.penultimate = some r₂ :=
      match h : c'.penultimate with
      | none => absurd h (c'.adj_penultimate hnil).ne | some r₂ => ⟨r₂, rfl⟩
    have hr₁_mem : r₁ ∈ roots := by have h := c'.adj_snd hnil; rwa [hr₁] at h
    have hr₂_mem : r₂ ∈ roots := by have h := (c'.adj_penultimate hnil).symm; rwa [hr₂] at h
    have h3 : 3 ≤ c'.length := hc'.three_le_length
    have hpen : c'.tail.penultimate = some r₂ :=
      (Walk.penultimate_tail_eq_penultimate (by omega)).trans hr₂
    let q := c'.tail.dropLast
    have hq_supp : ∀ z ∈ q.support, z ≠ none := fun z hz hzn ↦ by
      subst hzn; have hadj : T.Adj c'.tail.penultimate none := by rw [hpen]; exact hr₂_mem
      have hnd : c'.tail.support.Nodup :=
        (by rw [← c'.cons_support_tail hnil]; rfl :
          c'.tail.support = c'.support.tail) ▸ hc'.support_nodup
      rw [← Walk.concat_dropLast hadj, Walk.support_concat q hadj, List.nodup_append] at hnd
      exact hnd.2.2 none hz none (List.mem_singleton_self none) rfl
    have hFr : F.Reachable r₁ r₂ := ⟨walkOfOptionNeNone (q.copy hr₁ hpen) fun z hz ↦
      hq_supp z (Walk.support_copy _ _ _ ▸ hz)⟩
    obtain ⟨_, _, huniq⟩ := hF.2 (F.connectedComponentMk r₁)
    exact hc'.snd_ne_penultimate <| by
      rw [hr₁, hr₂, (huniq r₁ ⟨hr₁_mem, rfl⟩).trans
        (huniq r₂ ⟨hr₂_mem, ConnectedComponent.sound hFr.symm⟩).symm]
  · have hc_ind : (c.induce ({none}ᶜ : Set (Option V))
        (fun _ hz hzn ↦ hnone (hzn ▸ hz))).IsCycle := by
      rw [← Walk.isCycle_map_iff_of_injective
        (f := (Embedding.induce (G := T) ({none}ᶜ : Set (Option V))).toHom)
        (Embedding.induce (G := T) ({none}ᶜ : Set (Option V))).injective, Walk.map_induce]
      exact hc
    exact hF.1 _ (hc_ind.map (f := (optionComplIso T).symm.toHom)
      (RelIso.injective (optionComplIso T).symm))

/-- Deleting `none` from a tree on `Option V` yields a rooted forest on `V`. -/
theorem isRootedForest_of_optionTree {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    (T.comap Option.some).IsRootedForest {r : V | T.Adj none (some r)} := by
  let F := T.comap Option.some
  refine ⟨hT.isAcyclic.of_comap Function.Embedding.some, fun c ↦ ?_⟩
  let ec := (optionComplIso T).connectedComponentEquiv
  let eqv := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT none
  let x := eqv.symm (ec c)
  obtain ⟨r, hr_eq⟩ : ∃ r : V, x.val = some r :=
    match hx : x.val with | none => absurd hx (T.ne_of_adj x.property).symm | some r => ⟨r, rfl⟩
  have hr_mem : r ∈ {r : V | T.Adj none (some r)} := by
    change T.Adj none (some r); rw [← hr_eq]; exact x.property
  have hcomp_eq : ec (F.connectedComponentMk r) = ec c := by
    have h2 :=
      TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT none ⟨some r, hr_mem⟩
    have hsub : (⟨some r, hr_mem⟩ : T.neighborSet none) = x := Subtype.ext hr_eq.symm
    change (T.induce ({none}ᶜ : Set (Option V))).connectedComponentMk
      ⟨some r, Option.some_ne_none r⟩ = ec c
    rw [← h2, hsub, Equiv.apply_symm_apply]
  refine ⟨r, ⟨hr_mem, ec.injective hcomp_eq⟩, fun y ⟨hy_mem, hy_comp⟩ ↦ ?_⟩
  have hy_eq : (⟨some y, hy_mem⟩ : T.neighborSet none) = x := eqv.injective <| by
    rw [Equiv.apply_symm_apply, TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    change ec (F.connectedComponentMk y) = ec c; rw [hy_comp]
  exact Option.some_injective V ((congrArg Subtype.val hy_eq).trans hr_eq)

/-- Explicit bijection between rooted forests `(F, roots)` on `V` and trees `T` on `Option V`. -/
noncomputable def rootedForestEquivTreeOption :
    {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2} ≃
      {T : SimpleGraph (Option V) // T.IsTree} where
  toFun p := ⟨optionTreeOfForest p.val.1 p.val.2, isTree_optionTreeOfForest p.property⟩
  invFun T := ⟨(T.val.comap Option.some, {r : V | T.val.Adj none (some r)}),
    isRootedForest_of_optionTree T.property⟩
  left_inv _ := Subtype.ext (Prod.ext (by ext u v; rfl) (by ext r; rfl))
  right_inv T := Subtype.ext <| by
    ext (_ | u) (_ | v)
    · exact iff_of_false (optionTreeOfForest_adj_none _ _) (T.val.loopless.irrefl none)
    · rfl
    · rw [optionTreeOfForest_adj_some_none, Set.mem_ofPred_eq, adj_comm]
    · rfl

@[simp, grind =] theorem rootedForestEquivTreeOption_apply_adj_some
    (p : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) (u v : V) :
    (rootedForestEquivTreeOption p).val.Adj (some u) (some v) ↔ p.val.1.Adj u v := Iff.rfl

@[simp, grind =] theorem rootedForestEquivTreeOption_apply_adj_none_some
    (p : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) (r : V) :
    (rootedForestEquivTreeOption p).val.Adj none (some r) ↔ r ∈ p.val.2 := Iff.rfl

@[simp, grind =] theorem rootedForestEquivTreeOption_symm_apply_adj
    (T : {T : SimpleGraph (Option V) // T.IsTree}) (u v : V) :
    (rootedForestEquivTreeOption.symm T).val.1.Adj u v ↔ T.val.Adj (some u) (some v) := Iff.rfl

@[simp, grind =] theorem rootedForestEquivTreeOption_symm_apply_mem_roots
    (T : {T : SimpleGraph (Option V) // T.IsTree}) (r : V) :
    r ∈ (rootedForestEquivTreeOption.symm T).val.2 ↔ T.val.Adj none (some r) := Iff.rfl

end RootedForestOption

/-! ### 2. Parent Maps on Rooted Trees and Rooted Forests -/

section ParentMaps

variable {V : Type*}

private lemma snd_eq_of_length_zero {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : p.length = 0) : p.snd = u := by cases p with | nil => rfl | cons _ _ => simp at h

private lemma dist_acyclic_parent_add_one {G : SimpleGraph V} (hG : G.IsAcyclic) {v r : V}
    (hr : G.Reachable v r) (hne : v ≠ r) :
    G.dist (hr.exists_path_of_dist.choose.snd) r + 1 = G.dist v r := by
  let p := hr.exists_path_of_dist.choose; have hp := hr.exists_path_of_dist.choose_spec
  have hpath_eq : G.dist p.snd r = p.tail.length := by
    obtain ⟨q, hq_path, hq_len⟩ := p.tail.reachable.exists_path_of_dist
    rw [← hq_len]; exact congrArg Walk.length (Subtype.ext_iff.mp
      (hG.subsingleton_path p.snd r |>.elim ⟨q, hq_path⟩ ⟨p.tail, hp.1.tail⟩))
  change G.dist p.snd r + 1 = G.dist v r
  rw [hpath_eq, p.length_tail_add_one (Walk.not_nil_of_ne hne), hp.2]

private lemma acyclic_parent_eq_iff {G : SimpleGraph V} (hG : G.IsAcyclic) {v r : V}
    (hr : G.Reachable v r) (w : V) : hr.exists_path_of_dist.choose.snd = w ↔
      (v = r ∧ w = r) ∨ (v ≠ r ∧ G.Adj v w ∧ G.dist w r < G.dist v r) := by
  classical
  constructor
  · intro hw; rw [← hw]; rcases eq_or_ne v r with rfl | hne
    · exact Or.inl ⟨rfl, snd_eq_of_length_zero _
        (by rw [hr.exists_path_of_dist.choose_spec.2, dist_self])⟩
    · have := dist_acyclic_parent_add_one hG hr hne
      exact Or.inr ⟨hne, hr.exists_path_of_dist.choose.adj_snd (Walk.not_nil_of_ne hne), by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hne, hvw, hlt⟩)
    · exact snd_eq_of_length_zero _ (by rw [hr.exists_path_of_dist.choose_spec.2, dist_self])
    · have hstep : G.dist v r = G.dist w r + 1 ∨ G.dist w r = G.dist v r + 1 := by
        simpa only [dist_comm, or_comm] using
          hG.dist_eq_dist_add_one_of_adj_of_reachable r hvw.symm (hr.symm.trans hvw.reachable)
      obtain ⟨q, hq_path, _⟩ := (hvw.symm.reachable.trans hr).exists_path_of_dist
      have hv_not : v ∉ q.support := fun hvq ↦ by
        have := G.dist_le (q.dropUntil v hvq); have := Walk.length_dropUntil_le_length q hvq; omega
      have heq : hr.exists_path_of_dist.choose = Walk.cons hvw q := Subtype.ext_iff.mp
        (hG.subsingleton_path v r |>.elim ⟨_, hr.exists_path_of_dist.choose_spec.1⟩
          ⟨_, (Walk.cons_isPath_iff hvw q).mpr ⟨hq_path, hv_not⟩⟩)
      change hr.exists_path_of_dist.choose.snd = w; rw [heq, Walk.snd_cons]

private lemma adj_iff_acyclic_parent {G : SimpleGraph V} (hG : G.IsAcyclic) {r u v : V}
    (hu : G.Reachable u r) (hv : G.Reachable v r) : G.Adj u v ↔ u ≠ v ∧
      (hu.exists_path_of_dist.choose.snd = v ∨ hv.exists_path_of_dist.choose.snd = u) := by
  constructor
  · intro huv; refine ⟨huv.ne, ?_⟩
    have hstep : G.dist u r = G.dist v r + 1 ∨ G.dist v r = G.dist u r + 1 := by
      simpa only [dist_comm] using hG.dist_eq_dist_add_one_of_adj_of_reachable r huv hu.symm
    rcases hstep with h1 | h2
    · exact Or.inl ((acyclic_parent_eq_iff hG hu v).mpr
        (Or.inr ⟨fun h ↦ by subst h; rw [dist_self] at h1; omega, huv, by omega⟩))
    · exact Or.inr ((acyclic_parent_eq_iff hG hv u).mpr
        (Or.inr ⟨fun h ↦ by subst h; rw [dist_self] at h2; omega, huv.symm, by omega⟩))
  · rintro ⟨hne, h | h⟩
    · by_cases hur : u = r
      · subst hur; exact absurd ((snd_eq_of_length_zero _
          (by rw [hu.exists_path_of_dist.choose_spec.2, dist_self])).symm.trans h) hne
      · exact h ▸ hu.exists_path_of_dist.choose.adj_snd (Walk.not_nil_of_ne hur)
    · by_cases hvr : v = r
      · subst hvr; exact absurd ((snd_eq_of_length_zero _
          (by rw [hv.exists_path_of_dist.choose_spec.2, dist_self])).symm.trans h) hne.symm
      · exact (h ▸ hv.exists_path_of_dist.choose.adj_snd (Walk.not_nil_of_ne hvr)).symm

/-- The parent of vertex `v` in a tree `T` rooted at `r`. -/
noncomputable def IsTree.rootParent {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : V :=
  (hT.connected v r).exists_path_of_dist.choose.snd

/-- At the root `r`, `IsTree.rootParent hT r r = r`. -/
@[simp] theorem IsTree.rootParent_self {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    hT.rootParent r r = r := snd_eq_of_length_zero _
  (by rw [(@Reachable.refl V T r).exists_path_of_dist.choose_spec.2, dist_self])

/-- Every non-root vertex `v ≠ r` is adjacent to its parent `hT.rootParent r v`. -/
theorem IsTree.adj_rootParent_of_ne {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hne : v ≠ r) :
    T.Adj v (hT.rootParent r v) :=
  (hT.connected v r).exists_path_of_dist.choose.adj_snd (Walk.not_nil_of_ne hne)

/-- Taking one parent step from `v ≠ r` decreases the tree distance to `r` by `1`. -/
theorem IsTree.dist_rootParent_add_one {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hne : v ≠ r) : T.dist (hT.rootParent r v) r + 1 = T.dist v r :=
  dist_acyclic_parent_add_one hT.isAcyclic (hT.connected v r) hne

/-- Uniqueness characterization of `IsTree.rootParent`. -/
theorem IsTree.rootParent_eq_iff {T : SimpleGraph V} (hT : T.IsTree) (r v w : V) :
    hT.rootParent r v = w ↔
      (v = r ∧ w = r) ∨ (v ≠ r ∧ T.Adj v w ∧ T.dist w r < T.dist v r) :=
  acyclic_parent_eq_iff hT.isAcyclic (hT.connected v r) w

/-- Edge characterization of a tree in terms of `IsTree.rootParent`. -/
theorem IsTree.adj_iff_rootParent {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    T.Adj u v ↔ u ≠ v ∧ (hT.rootParent r u = v ∨ hT.rootParent r v = u) :=
  adj_iff_acyclic_parent hT.isAcyclic (hT.connected u r) (hT.connected v r)

/-- Iterating `hT.rootParent r` for `T.dist v r` steps sends `v` to `r`. -/
theorem IsTree.iterate_rootParent_dist {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    (hT.rootParent r)^[T.dist v r] v = r := by
  suffices ∀ k u, T.dist u r = k → (hT.rootParent r)^[k] u = r from this (T.dist v r) v rfl
  intro k; induction k with
  | zero => intro u hu; rw [dist_eq_zero_iff_eq_or_not_reachable] at hu
            exact hu.elim id fun hnr ↦ absurd (hT.connected u r) hnr
  | succ k ih =>
    intro u hu; have hne : u ≠ r := fun h ↦ by subst h; rw [dist_self] at hu; omega
    have := hT.dist_rootParent_add_one hne
    rw [Function.iterate_succ_apply]; exact ih (hT.rootParent r u) (by omega)

/-- Permutations fixing `r` leave `T` invariant iff they commute with `IsTree.rootParent hT r`. -/
theorem IsTree.comap_perm_eq_iff_rootParent {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (σ : Equiv.Perm V) (hσ : σ r = r) :
    T.comap σ = T ↔ ∀ v : V, hT.rootParent r (σ v) = σ (hT.rootParent r v) := by
  constructor
  · intro heq v
    let iso : T ≃g T := ⟨σ, fun {a b} ↦ by change (T.comap σ).Adj a b ↔ T.Adj a b; rw [heq]⟩
    have hdist : ∀ u, T.dist (σ u) r = T.dist u r := fun u ↦ by
      simpa [iso, hσ] using iso.dist_eq u r
    rw [hT.rootParent_eq_iff]; rcases eq_or_ne v r with rfl | hne
    · exact Or.inl ⟨hσ, by simp [hσ]⟩
    · refine Or.inr ⟨fun h ↦ hne (σ.injective (h.trans hσ.symm)),
        iso.map_rel_iff.mpr (hT.adj_rootParent_of_ne hne), ?_⟩
      rw [hdist (hT.rootParent r v), hdist v]; have := hT.dist_rootParent_add_one hne; omega
  · intro hcomm; ext u v; change T.Adj (σ u) (σ v) ↔ T.Adj u v
    rw [hT.adj_iff_rootParent r (σ u) (σ v), hT.adj_iff_rootParent r u v]
    simp only [hcomm, σ.injective.ne_iff, σ.injective.eq_iff]

/-- Simple graph on `V` induced by a parent map `p : V → V`. -/
def graphOfParentMap (p : V → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (p u = v ∨ p v = u)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem graphOfParentMap_adj (p : V → V) (u v : V) :
    (graphOfParentMap p).Adj u v ↔ u ≠ v ∧ (p u = v ∨ p v = u) := Iff.rfl

private noncomputable def parentDepth {r : V} {p : V → V}
    (hp : ∀ v : V, ∃ k, p^[k] v = r) (v : V) : ℕ := by classical exact Nat.find (hp v)

private lemma parentDepth_r {r : V} {p : V → V} (hp : ∀ v : V, ∃ k, p^[k] v = r) :
    parentDepth hp r = 0 := by classical simp [parentDepth]

private lemma parentDepth_succ_step {r : V} {p : V → V} (hp : ∀ v : V, ∃ k, p^[k] v = r)
    (u : V) (hne : u ≠ r) : parentDepth hp (p u) + 1 = parentDepth hp u := by
  classical
  dsimp only [parentDepth]
  have hpos : 0 < Nat.find (hp u) :=
    Nat.pos_iff_ne_zero.mpr fun h0 ↦ hne ((Nat.find_eq_zero (hp u)).mp h0)
  have hle : Nat.find (hp (p u)) ≤ Nat.find (hp u) - 1 := Nat.find_le <| by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact Nat.find_spec (hp u)
  have hge : Nat.find (hp u) ≤ Nat.find (hp (p u)) + 1 :=
    Nat.find_le (by rw [Function.iterate_succ_apply]; exact Nat.find_spec (hp (p u)))
  omega

private lemma walk_parentDepth_le {r : V} {p : V → V} (hp0 : p r = r)
    (hp : ∀ v : V, ∃ k, p^[k] v = r) : ∀ {a b : V} (w : (graphOfParentMap p).Walk a b),
      parentDepth hp a ≤ w.length + parentDepth hp b := by
  intro a b w; induction w with
  | nil => omega
  | @cons x y z hxy rest ih =>
    have hdiff : parentDepth hp x ≤ parentDepth hp y + 1 := by
      rcases hxy.2 with hpx | hpy
      · by_cases hxr : x = r
        · subst hxr; rw [parentDepth_r]; omega
        · have := parentDepth_succ_step hp x hxr; rw [hpx] at this; omega
      · by_cases hyr : y = r
        · subst hyr; exact absurd (hp0 ▸ hpy.symm) hxy.1
        · have := parentDepth_succ_step hp y hyr; rw [hpy] at this; omega
    rw [Walk.length_cons]; omega

/-- Every parent map `p` fixing `r` whose iterates reach `r` from every vertex induces a tree. -/
theorem isTree_graphOfParentMap {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) : (graphOfParentMap p).IsTree := by
  classical
  let G := graphOfParentMap p
  have hreach_r : ∀ k v, p^[k] v = r → G.Reachable v r := fun k ↦ by
    induction k with
    | zero => intro v hv; exact hv ▸ @Reachable.refl V G v
    | succ k ih =>
      intro v hv; rw [Function.iterate_succ_apply] at hv
      by_cases hpv : v = p v
      · exact hpv ▸ ih (p v) hv
      · exact (Adj.reachable (G := G) ⟨hpv, Or.inl rfl⟩).trans (ih (p v) hv)
  have _ : Nonempty V := ⟨r⟩
  refine ⟨Connected.mk (fun u v ↦ (hreach_r _ u (hp u).choose_spec).trans
    (hreach_r _ v (hp v).choose_spec).symm), fun v c hc ↦ ?_⟩
  obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image (parentDepth hp)
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  let c' := c.rotate m (List.mem_toFinset.mp hm_mem)
  have hc' := hc.rotate (List.mem_toFinset.mp hm_mem)
  have hmax' : ∀ w ∈ c'.support, parentDepth hp w ≤ parentDepth hp m := fun w hw ↦
    hm_max w (List.mem_toFinset.mpr
      ((Walk.mem_support_rotate_iff c m (List.mem_toFinset.mp hm_mem)).mp hw))
  have hpeq : ∀ u, G.Adj m u → parentDepth hp u ≤ parentDepth hp m → p m = u := by
    intro u ⟨hmu, hor⟩ hle; rcases hor with hpm | hpu
    · exact hpm
    · exfalso; have := parentDepth_succ_step hp u
        (fun h ↦ hmu (by subst h; rw [hp0] at hpu; exact hpu.symm)); rw [hpu] at this; omega
  exact hc'.snd_ne_penultimate
    ((hpeq c'.snd (c'.adj_snd hc'.not_nil) (hmax' _ (Walk.getVert_mem_support c' 1))).symm.trans
      (hpeq c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
        (hmax' _ (Walk.getVert_mem_support c' (c'.length - 1)))))

/-- Explicit bijection between trees on `V` and rooted parent maps fixing `r`. -/
noncomputable def rootedTreeEquivParentMap (r : V) :
    {T : SimpleGraph V // T.IsTree} ≃ {p : V → V // p r = r ∧ ∀ v, ∃ k, p^[k] v = r} where
  toFun T := ⟨T.property.rootParent r, T.property.rootParent_self r,
    fun v ↦ ⟨T.val.dist v r, T.property.iterate_rootParent_dist r v⟩⟩
  invFun p := ⟨graphOfParentMap p.val, isTree_graphOfParentMap p.property.1 p.property.2⟩
  left_inv T := Subtype.ext <| by ext u v; exact (T.property.adj_iff_rootParent r u v).symm
  right_inv p := by
    classical
    refine Subtype.ext (funext fun v ↦ ?_); have hT :=
      isTree_graphOfParentMap p.property.1 p.property.2
    rcases eq_or_ne v r with rfl | hne
    · exact (hT.rootParent_self v).trans p.property.1.symm
    · have hp_ne : p.val v ≠ v := fun hEq ↦ by
        obtain ⟨k, hk⟩ := p.property.2 v
        have hfix : ∀ m, p.val^[m] v = v := fun m ↦ by
          induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, hEq, ihm]
        exact hne ((hfix k).symm.trans hk)
      rw [hT.rootParent_eq_iff]; refine Or.inr ⟨hne, ⟨hp_ne.symm, Or.inl rfl⟩, ?_⟩
      have hwalk : ∀ k u, p.val^[k] u = r → ∃ w : (graphOfParentMap p.val).Walk u r, w.length ≤ k :=
        fun k ↦ by
          induction k with
          | zero => intro u hu; change u = r at hu; exact ⟨Walk.nil.copy hu.symm rfl, by simp⟩
          | succ k ih =>
            intro u hu; rw [Function.iterate_succ_apply] at hu; obtain ⟨w, hw⟩ := ih (p.val u) hu
            by_cases hup : u = p.val u
            · exact ⟨w.copy hup.symm rfl, by rw [Walk.length_copy]; omega⟩
            · exact ⟨Walk.cons ((graphOfParentMap_adj p.val u (p.val u)).mpr ⟨hup, Or.inl rfl⟩) w,
                by rw [Walk.length_cons]; omega⟩
      obtain ⟨w1, hw1⟩ :=
        hwalk (parentDepth p.property.2 (p.val v)) (p.val v)
          (Nat.find_spec (p.property.2 (p.val v)))
      obtain ⟨w2, _, hw2⟩ := (hT.connected v r).exists_path_of_dist
      have hle_v := walk_parentDepth_le p.property.1 p.property.2 w2; rw [parentDepth_r,
        hw2] at hle_v
      have hv_step := parentDepth_succ_step p.property.2 v hne; have := dist_le w1; omega

@[simp, grind =] theorem rootedTreeEquivParentMap_apply (r : V)
    (T : {T : SimpleGraph V // T.IsTree}) :
    (rootedTreeEquivParentMap r T).val = T.property.rootParent r := rfl

@[simp, grind =] theorem rootedTreeEquivParentMap_symm_apply (r : V)
    (p : {p : V → V // p r = r ∧ ∀ v, ∃ k, p^[k] v = r}) :
    ((rootedTreeEquivParentMap r).symm p).val = graphOfParentMap p.val := rfl

/-- The unique root in the connected component of `v` in a rooted forest `(F, roots)`. -/
noncomputable def IsRootedForest.rootOf {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v : V) : V :=
  (hF.existsUnique_root (F.connectedComponentMk v)).choose

/-- `hF.rootOf v` lies in `roots`. -/
theorem IsRootedForest.rootOf_mem_roots {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v : V) : hF.rootOf v ∈ roots :=
  (hF.existsUnique_root (F.connectedComponentMk v)).choose_spec.1.1

/-- `hF.rootOf v` lies in the same connected component of `F` as `v`. -/
theorem IsRootedForest.connectedComponentMk_rootOf {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v : V) :
    F.connectedComponentMk (hF.rootOf v) = F.connectedComponentMk v :=
  (hF.existsUnique_root (F.connectedComponentMk v)).choose_spec.1.2

/-- Every vertex `v` is reachable from `hF.rootOf v` in `F`. -/
theorem IsRootedForest.reachable_rootOf {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v : V) : F.Reachable v (hF.rootOf v) :=
  (ConnectedComponent.exact (hF.connectedComponentMk_rootOf v)).symm

/-- For every root `r ∈ roots`, `hF.rootOf r = r`. -/
theorem IsRootedForest.rootOf_eq_of_mem_roots {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) {r : V} (hr : r ∈ roots) : hF.rootOf r = r :=
  ((hF.existsUnique_root (F.connectedComponentMk r)).choose_spec.2 r ⟨hr, rfl⟩).symm

/-- Adjacent vertices in a rooted forest share the same component root. -/
theorem IsRootedForest.rootOf_eq_of_adj {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) {u v : V} (huv : F.Adj u v) : hF.rootOf u = hF.rootOf v := by
  simp only [IsRootedForest.rootOf, ConnectedComponent.sound huv.reachable]

/-- The parent of vertex `v` in a rooted forest `(F, roots)`. -/
noncomputable def IsRootedForest.forestParent {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v : V) : V :=
  (hF.reachable_rootOf v).exists_path_of_dist.choose.snd

/-- Uniqueness characterization of `IsRootedForest.forestParent`. -/
theorem IsRootedForest.forestParent_eq_iff {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v w : V) : hF.forestParent v = w ↔
      (v = hF.rootOf v ∧ w = hF.rootOf v) ∨
        (v ≠ hF.rootOf v ∧ F.Adj v w ∧ F.dist w (hF.rootOf v) < F.dist v (hF.rootOf v)) :=
  acyclic_parent_eq_iff hF.isAcyclic (hF.reachable_rootOf v) w

/-- Every root `r ∈ roots` is its own forest parent. -/
@[simp] theorem IsRootedForest.forestParent_of_mem_roots {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) {r : V} (hr : r ∈ roots) : hF.forestParent r = r :=
  have h := hF.rootOf_eq_of_mem_roots hr
  (hF.forestParent_eq_iff r r).mpr (Or.inl ⟨h.symm, h.symm⟩)

/-- Every non-root vertex `v ∉ roots` is adjacent to its forest parent. -/
theorem IsRootedForest.adj_forestParent_of_notMem_roots {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) {v : V} (hv : v ∉ roots) : F.Adj v (hF.forestParent v) :=
  (hF.reachable_rootOf v).exists_path_of_dist.choose.adj_snd
    (Walk.not_nil_of_ne (fun h ↦ hv (h ▸ hF.rootOf_mem_roots v)))

/-- Moving to the forest parent of `v ∉ roots` reduces the distance to `hF.rootOf v` by `1`. -/
theorem IsRootedForest.dist_forestParent_add_one {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) {v : V} (hv : v ∉ roots) :
    F.dist (hF.forestParent v) (hF.rootOf v) + 1 = F.dist v (hF.rootOf v) :=
  dist_acyclic_parent_add_one hF.isAcyclic (hF.reachable_rootOf v)
    (fun h ↦ hv (h ▸ hF.rootOf_mem_roots v))

/-- Bijection between edges of a rooted forest `(F, roots)` and its non-root vertices. -/
noncomputable def IsRootedForest.edgeEquivNonRoot {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) : F.edgeSet ≃ {v : V // v ∉ roots} := by
  classical
  let inv : {v : V // v ∉ roots} → F.edgeSet :=
    fun v ↦ ⟨s(v.val, hF.forestParent v.val), hF.adj_forestParent_of_notMem_roots v.property⟩
  refine (Equiv.ofBijective inv ⟨?_, ?_⟩).symm
  · intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨huv, _⟩ | ⟨huv1, huv2⟩
    · exact Subtype.ext huv
    · dsimp only at huv1 huv2
      have hroot := hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hu)
      have hdu := hF.dist_forestParent_add_one hu; have hdv := hF.dist_forestParent_add_one hv
      rw [huv2] at hroot hdu; rw [hroot] at hdu; rw [← huv1] at hdv; omega
  · intro ⟨e, he⟩; induction e using Sym2.inductionOn with | _ u v =>
    have huv : F.Adj u v := F.mem_edgeSet.mp he; have hroot := hF.rootOf_eq_of_adj huv
    have hstep : F.dist u (hF.rootOf u) = F.dist v (hF.rootOf u) + 1 ∨
        F.dist v (hF.rootOf u) = F.dist u (hF.rootOf u) + 1 := by
      simpa only [dist_comm] using hF.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
        (hF.rootOf u) huv (hF.reachable_rootOf u).symm
    rcases hstep with hu_gt | hv_gt
    · have hu_not : u ∉ roots := fun hr ↦ by
        have := hF.rootOf_eq_of_mem_roots hr; rw [this, dist_self] at hu_gt; omega
      have hp := (hF.forestParent_eq_iff u v).mpr
        (Or.inr ⟨fun h ↦ hu_not (h ▸ hF.rootOf_mem_roots u), huv, by omega⟩)
      exact ⟨⟨u, hu_not⟩, Subtype.ext (by simp [inv, hp])⟩
    · have hv_not : v ∉ roots := fun hr ↦ by
        have := hF.rootOf_eq_of_mem_roots hr; rw [← hroot] at this
        rw [this, dist_self] at hv_gt; omega
      have hp := (hF.forestParent_eq_iff v u).mpr (Or.inr
        ⟨fun h ↦ hv_not (h ▸ hF.rootOf_mem_roots v), huv.symm, by rw [← hroot]; omega⟩)
      exact ⟨⟨v, hv_not⟩, Subtype.ext (by simp [inv, hp, Sym2.eq_swap])⟩

@[simp] theorem IsRootedForest.edgeEquivNonRoot_symm_apply {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (v : {v : V // v ∉ roots}) :
    (hF.edgeEquivNonRoot.symm v : Sym2 V) = s(v.val, hF.forestParent v.val) := rfl

end ParentMaps

end SimpleGraph
