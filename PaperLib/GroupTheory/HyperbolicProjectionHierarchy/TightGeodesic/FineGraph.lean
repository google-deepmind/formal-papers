module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.Basic

/-!
# Bowditch Fine Graphs and the Planar Integer Grid Obstruction

This module develops Bowditch fine graphs (`SimpleGraph.IsFine`): subgraph inheritance, isomorphism
invariance, fineness of acyclic and locally finite graphs, a connected non-fine witness, and the
planar integer grid obstruction showing that $\mathbb{Z} \times \mathbb{Z}$ is connected and fine
yet fails Gromov hyperbolicity, Rips hyperbolicity, and tight geodesics.

## Main declarations

- `SimpleGraph.IsFine`, `SimpleGraph.IsFine.mono`, `SimpleGraph.Iso.isFine_iff`,
  `SimpleGraph.IsAcyclic.isFine`, `SimpleGraph.isFine_of_locallyFinite`,
  `SimpleGraph.isFine_addCayley_int_singleton_one`, `SimpleGraph.exists_connected_not_isFine`
- `SimpleGraph.connected_addCayley_int_prod`, `SimpleGraph.addCayley_int_prod_dist`,
  `SimpleGraph.isFine_addCayley_int_prod`,
  `SimpleGraph.not_isGromovHyperbolic_addCayley_int_prod`,
  `SimpleGraph.not_isRipsHyperbolic_addCayley_int_prod`,
  `SimpleGraph.not_hasTightGeodesics_addCayley_int_prod`
-/

@[expose] public section

namespace SimpleGraph

section FineGraphsAndGrid

/-- A simple graph `G` is fine in the sense of Bowditch if for every edge `u ~ v` and every length
bound `n : ℕ`, there are only finitely many simple paths from `u` to `v` in `G` of length at
most `n`. -/
def IsFine {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ n : ℕ, {q : G.Walk u v | q.IsPath ∧ q.length ≤ n}.Finite

/-- Definitional unfolding of `SimpleGraph.IsFine`. -/
theorem isFine_def {V : Type*} (G : SimpleGraph V) :
    G.IsFine =
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ n : ℕ, {q : G.Walk u v | q.IsPath ∧ q.length ≤ n}.Finite := rfl

/-- Characterization of `SimpleGraph.IsFine`. -/
@[simp, grind =]
theorem isFine_iff {V : Type*} {G : SimpleGraph V} :
    G.IsFine ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ n : ℕ, {q : G.Walk u v | q.IsPath ∧ q.length ≤ n}.Finite :=
  Iff.rfl

/-- Graph fineness is inherited by arbitrary subgraphs. -/
theorem IsFine.mono {V : Type*} {G H : SimpleGraph V} (h : H.IsFine) (hle : G ≤ H) :
    G.IsFine := by
  intro u v hadj n
  have hinj := Walk.map_injective_of_injective (f := Hom.ofLE hle) Function.injective_id u v
  refine ((h (hle hadj) n).preimage hinj.injOn).subset fun q ⟨hq_path, hq_len⟩ ↦
    ⟨?_, by simpa using hq_len⟩
  rw [Walk.isPath_def] at hq_path ⊢; simpa [Walk.support_map] using hq_path

private lemma isFine_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsFine) : H.IsFine := by
  intro u v hadj n
  have hinj := Walk.map_injective_of_injective (f := e.symm.toHom) e.symm.injective u v
  refine ((hG (e.symm.map_adj_iff.mpr hadj) n).preimage hinj.injOn).subset
    fun q ⟨hq_path, hq_len⟩ ↦ ⟨?_, by simpa using hq_len⟩
  rw [Walk.isPath_def] at hq_path ⊢
  simpa [Walk.support_map, List.nodup_map_iff e.symm.injective] using hq_path

/-- Graph isomorphisms preserve `SimpleGraph.IsFine`. -/
theorem Iso.isFine_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsFine ↔ H.IsFine :=
  ⟨isFine_of_iso e, isFine_of_iso e.symm⟩

/-- Every acyclic simple graph is fine. -/
theorem IsAcyclic.isFine {V : Type*} {G : SimpleGraph V} (hac : G.IsAcyclic) : G.IsFine :=
  fun u v _ _ ↦ Set.Subsingleton.finite fun q₁ h₁ q₂ h₂ ↦
    congrArg Subtype.val ((hac.subsingleton_path u v).elim ⟨q₁, h₁.1⟩ ⟨q₂, h₂.1⟩)

private lemma finite_sigma_walk_length_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] :
    ∀ (n : ℕ) (u : V), {p : Σ v : V, G.Walk u v | p.2.length ≤ n}.Finite
  | 0, u => (Set.finite_singleton (⟨u, Walk.nil⟩ : Σ v : V, G.Walk u v)).subset
      fun ⟨_, p⟩ hp ↦ by cases p with | nil => rfl | cons _ _ => simp at hp
  | n + 1, u => by
    let step (w : ↑(G.neighborSet u)) (q : Σ v : V, G.Walk w.val v) : Σ v : V, G.Walk u v :=
      ⟨q.1, Walk.cons w.property q.2⟩
    refine ((Set.finite_singleton (⟨u, Walk.nil⟩ : Σ v : V, G.Walk u v)).union
      (Set.finite_iUnion fun w ↦ (finite_sigma_walk_length_le n w.val).image (step w))).subset ?_
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w v hadj q =>
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨w, hadj⟩, ⟨v, q⟩, by simpa using hp, rfl⟩)

/-- Every locally finite simple graph is fine. -/
theorem isFine_of_locallyFinite {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] : G.IsFine := by
  intro u v _ n
  have hinj : Function.Injective (fun q : G.Walk u v ↦ (⟨v, q⟩ : Σ w : V, G.Walk u w)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  exact ((finite_sigma_walk_length_le (G := G) n u).preimage hinj.injOn).subset fun _ h ↦ h.2

/-- The bi-infinite integer line Cayley graph `SimpleGraph.addCayley {(1 : ℤ)}` is fine. -/
theorem isFine_addCayley_int_singleton_one : (addCayley {(1 : ℤ)}).IsFine :=
  isTree_addCayley_int_singleton_one.isAcyclic.isFine

private def infiniteDoubleFanGraph : SimpleGraph (Bool ⊕ ℕ) where
  Adj a b := match a, b with
    | .inl x, .inl y => x ≠ y
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [ne_comm]⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp_all⟩

/-- Negative `[Nontrivial]` witness for `SimpleGraph.IsFine`: adjoining countably many interior-
disjoint paths of length `2` across a single edge yields a connected graph that is not fine. -/
theorem exists_connected_not_isFine :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), G.Connected ∧ ¬ G.IsFine := by
  refine ⟨Bool ⊕ ℕ, inferInstance, infiniteDoubleFanGraph,
    { preconnected := fun a b ↦ ?_, nonempty := ⟨.inl false⟩ }, fun hfine ↦ ?_⟩
  · cases a with
    | inl x => cases b with
      | inl y => exact if hxy : x = y then hxy ▸ Reachable.refl _
          else Adj.reachable (by simpa [infiniteDoubleFanGraph] using hxy)
      | inr _ => exact Adj.reachable (by simp [infiniteDoubleFanGraph])
    | inr _ =>
      cases b with
      | inl _ => exact Adj.reachable (by simp [infiniteDoubleFanGraph])
      | inr _ =>
        exact (Adj.reachable (v := Sum.inl false) (by simp [infiniteDoubleFanGraph])).trans
          (Adj.reachable (by simp [infiniteDoubleFanGraph]))
  · have hfin := hfine (show infiniteDoubleFanGraph.Adj (.inl false) (.inl true) by
      simp [infiniteDoubleFanGraph]) 2
    have ha₁ (n : ℕ) : infiniteDoubleFanGraph.Adj (.inl false) (.inr n) := trivial
    have ha₂ (n : ℕ) : infiniteDoubleFanGraph.Adj (.inr n) (.inl true) := trivial
    let pathOf (n : ℕ) : infiniteDoubleFanGraph.Walk (.inl false) (.inl true) :=
      Walk.cons (ha₁ n) (Walk.cons (ha₂ n) Walk.nil)
    have hmem : ∀ n : ℕ, pathOf n ∈
        {q : infiniteDoubleFanGraph.Walk (.inl false) (.inl true) | q.IsPath ∧ q.length ≤ 2} :=
      fun n ↦ ⟨by rw [Walk.isPath_def]; simp [pathOf], by simp [pathOf]⟩
    have hinj : Function.Injective pathOf := fun _ _ h ↦ by
      simpa [pathOf] using congrArg (fun p ↦ p.getVert 1) h
    exact Set.infinite_range_of_injective hinj (hfin.subset (Set.range_subset_iff.mpr hmem))

private lemma addCayley_int_prod_adj_iff (p q : ℤ × ℤ) :
    (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).Adj p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (p.1 = q.1 ∧ p.2 = q.2 + 1) := by
  rw [addCayley_adj]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq, Prod.ext_iff]
  change (¬(p.1 = q.1 ∧ p.2 = q.2)) ∧
    (((-p.1 + q.1 = 1 ∧ -p.2 + q.2 = 0) ∨ (-p.1 + q.1 = 0 ∧ -p.2 + q.2 = 1)) ∨
     ((-q.1 + p.1 = 1 ∧ -q.2 + p.2 = 0) ∨ (-q.1 + p.1 = 0 ∧ -q.2 + p.2 = 1))) ↔ _; omega

private lemma manhattan_le_walk_length_int_prod :
    ∀ {p q : ℤ × ℤ} (w : (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).Walk p q),
      (p.1 - q.1).natAbs + (p.2 - q.2).natAbs ≤ w.length
  | _, _, .nil => by simp
  | _, _, .cons hadj w => by
    have := (addCayley_int_prod_adj_iff _ _).mp hadj
    have := manhattan_le_walk_length_int_prod w; simp only [Walk.length_cons]; omega

private def intProdHorizHom (y : ℤ) :
    addCayley {(1 : ℤ)} →g addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ)) where
  toFun x := (x, y)
  map_rel' {a b} h := by
    rw [addCayley_adj, Set.mem_singleton_iff, Set.mem_singleton_iff] at h
    rw [addCayley_int_prod_adj_iff]; omega

private def intProdVertHom (x : ℤ) :
    addCayley {(1 : ℤ)} →g addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ)) where
  toFun y := (x, y)
  map_rel' {a b} h := by
    rw [addCayley_adj, Set.mem_singleton_iff, Set.mem_singleton_iff] at h
    rw [addCayley_int_prod_adj_iff]; omega

private lemma exists_walk_manhattan_int_prod (p q : ℤ × ℤ) :
    ∃ w : (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).Walk p q,
      w.length = (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  have hp : intProdHorizHom p.2 p.1 = p := rfl
  have hm₁ : intProdHorizHom p.2 q.1 = (q.1, p.2) := rfl
  have hm₂ : intProdVertHom q.1 p.2 = (q.1, p.2) := rfl
  have hq : intProdVertHom q.1 q.2 = q := rfl
  let w₁ := ((isTree_addCayley_int_singleton_one.connected.geodesicWalk p.1 q.1).map
    (intProdHorizHom p.2)).copy hp hm₁
  let w₂ := ((isTree_addCayley_int_singleton_one.connected.geodesicWalk p.2 q.2).map
    (intProdVertHom q.1)).copy hm₂ hq
  refine ⟨w₁.append w₂, ?_⟩
  rw [Walk.length_append]
  dsimp only [w₁, w₂]
  rw [Walk.length_copy, Walk.length_copy, Walk.length_map, Walk.length_map,
    Connected.geodesicWalk_length, Connected.geodesicWalk_length,
    addCayley_int_singleton_one_dist, addCayley_int_singleton_one_dist]

/-- The planar integer grid `SimpleGraph.addCayley {(1, 0), (0, 1)}` on `ℤ × ℤ` is connected. -/
theorem connected_addCayley_int_prod :
    (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).Connected where
  preconnected p q := (exists_walk_manhattan_int_prod p q).choose.reachable
  nonempty := ⟨(0, 0)⟩

/-- Shortest-walk distance on the planar integer grid `SimpleGraph.addCayley {(1, 0), (0, 1)}`
equals the $\ell^1$ Manhattan distance `|p.1 - q.1| + |p.2 - q.2|`. -/
@[simp, grind =]
theorem addCayley_int_prod_dist (p q : ℤ × ℤ) :
    (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).dist p q =
      (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  obtain ⟨w, hw⟩ := exists_walk_manhattan_int_prod p q
  obtain ⟨w', hw'⟩ := w.reachable.exists_walk_length_eq_dist
  exact le_antisymm (hw ▸ dist_le w) (hw' ▸ manhattan_le_walk_length_int_prod w')

/-- The planar integer grid `SimpleGraph.addCayley {(1, 0), (0, 1)}` is fine. -/
theorem isFine_addCayley_int_prod :
    (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).IsFine := by
  classical
  let G := addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))
  have hfin : ∀ p : ℤ × ℤ, (G.neighborSet p).Finite := fun p ↦
    ({(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} :
      Finset (ℤ × ℤ)).finite_toSet.subset fun q hq ↦ by
      simp only [mem_neighborSet, G, addCayley_int_prod_adj_iff] at hq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.ext_iff]; omega
  have : G.LocallyFinite := fun p ↦ (hfin p).fintype
  exact isFine_of_locallyFinite G

/-- The planar integer grid `SimpleGraph.addCayley {(1, 0), (0, 1)}` fails Gromov hyperbolicity
with respect to its shortest-walk metric. -/
theorem not_isGromovHyperbolic_addCayley_int_prod :
    ¬ @Metric.IsGromovHyperbolic (ℤ × ℤ)
      connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace := by
  intro hGrom
  let instPM := connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace
  obtain ⟨δ, hδ⟩ := (@Metric.isGromovHyperbolic_iff (ℤ × ℤ) instPM).mp hGrom
  let m : ℕ := ⌊δ⌋₊ + 1
  have hm_gt : δ < (m : ℝ) := by have := Nat.lt_floor_add_one δ; dsimp only [m]; push_cast; linarith
  let o : ℤ × ℤ := (0, 0); let x : ℤ × ℤ := (m, 0)
  let y : ℤ × ℤ := (m, m); let z : ℤ × ℤ := (0, m)
  have hgp := @Metric.IsGromovHyperbolicWith.le_gromovProduct δ (ℤ × ℤ) instPM hδ o x y z
  have hd_eq : ∀ a b : ℤ × ℤ,
      @Dist.dist (ℤ × ℤ) instPM.toDist a b =
        (((a.1 - b.1).natAbs + (a.2 - b.2).natAbs : ℕ) : ℝ) := fun a b ↦ by
    rw [Connected.metricSpace_dist_eq, addCayley_int_prod_dist]
  have h1 : @Metric.gromovProduct (ℤ × ℤ) instPM o x y = (m : ℝ) := by
    rw [@Metric.gromovProduct_eq (ℤ × ℤ) instPM, hd_eq, hd_eq, hd_eq]
    simp only [o, x, y, zero_sub, sub_self, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero,
      add_zero, zero_add, Nat.cast_add]; ring
  have h2 : @Metric.gromovProduct (ℤ × ℤ) instPM o y z = (m : ℝ) := by
    rw [@Metric.gromovProduct_eq (ℤ × ℤ) instPM, hd_eq, hd_eq, hd_eq]
    simp only [o, y, z, zero_sub, sub_zero, sub_self, Int.natAbs_neg, Int.natAbs_natCast,
      Int.natAbs_zero, add_zero, zero_add, Nat.cast_add]; ring
  have h3 : @Metric.gromovProduct (ℤ × ℤ) instPM o x z = 0 := by
    rw [@Metric.gromovProduct_eq (ℤ × ℤ) instPM, hd_eq, hd_eq, hd_eq]
    simp only [o, x, z, zero_sub, sub_zero, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero,
      add_zero, zero_add, Nat.cast_add]; ring
  rw [h1, h2, h3, min_self] at hgp; linarith

/-- The planar integer grid `SimpleGraph.addCayley {(1, 0), (0, 1)}` is connected and fine yet
not Rips hyperbolic. -/
theorem not_isRipsHyperbolic_addCayley_int_prod :
    ¬ (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).IsRipsHyperbolic :=
  fun h ↦ not_isGromovHyperbolic_addCayley_int_prod
    ((connected_addCayley_int_prod.isRipsHyperbolic_iff_isGromovHyperbolic).mp h)

/-- Negative `[Nontrivial]` witness: the connected fine planar integer grid
`SimpleGraph.addCayley {(1, 0), (0, 1)}` admits no Bowditch tight-geodesic family. -/
theorem not_hasTightGeodesics_addCayley_int_prod :
    ¬ (addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ))).HasTightGeodesics :=
  fun h ↦ not_isRipsHyperbolic_addCayley_int_prod h.isRipsHyperbolic

end FineGraphsAndGrid

end SimpleGraph
