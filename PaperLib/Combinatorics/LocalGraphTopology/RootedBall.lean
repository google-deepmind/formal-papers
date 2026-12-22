module

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient

/-!
# Locally Finite Graphs, Rooted Balls, Pointed Morphisms, and Countable Rooted Classes

Foundational infrastructure for local graph topology on arbitrary and countable simple graphs:
`Prop`-valued local finiteness (`IsLocallyFinite`), closed-ball induced subgraphs
(`closedBallGraph`, `closedBallRoot`), universe-polymorphic pointed morphisms (`PointedCopy`,
`PointedEmbedding`, `PointedIso`, `IsPointedIso`), König compactness for global pointed embeddings
and isomorphisms from finite balls, and small `Type 0` carriers (`CountableGraph`,
`RootedCountableGraph`, `RootedCountableClass`) with finiteness/countability of finite classes.

## Main declarations

- `SimpleGraph.IsLocallyFinite`, `SimpleGraph.isLocallyFinite_iff_nonempty_locallyFinite`,
  `SimpleGraph.IsLocallyFinite.finite_closedBallSet`,
  `SimpleGraph.Connected.countable_of_isLocallyFinite`,
  `SimpleGraph.ncard_closedBallSet_le_of_degree_le`.
- `SimpleGraph.closedBallGraph`, `SimpleGraph.closedBallRoot`,
  `SimpleGraph.edist_closedBallGraph_root`, `SimpleGraph.connected_closedBallGraph`,
  `SimpleGraph.closedBallGraph_zero_subsingleton`.
- `SimpleGraph.PointedCopy`, `SimpleGraph.PointedEmbedding`, `SimpleGraph.PointedIso`,
  `SimpleGraph.IsPointedIso`, `SimpleGraph.PointedIso.restrictClosedBall`,
  `SimpleGraph.nestedClosedBallPointedIso`,
  `SimpleGraph.IsPointedIso.closedBall_of_le`, `SimpleGraph.PointedEmbedding.closedBallOfLe`.
- `SimpleGraph.exists_pointedEmbedding_of_forall_closedBall`,
  `SimpleGraph.exists_pointedIso_of_forall_closedBall_iso`.
- `SimpleGraph.CountableGraph`, `SimpleGraph.RootedCountableGraph`,
  `SimpleGraph.RootedCountableClass`, `SimpleGraph.RootedCountableClass.ballClass`,
  `SimpleGraph.RootedCountableClass.ballClass_ballClass`,
  `SimpleGraph.finite_rootedCountableClass_card_le`,
  `SimpleGraph.countable_finite_rootedCountableClass`.

## References

* Florian Lehner, *A note on classes of subgraphs of locally finite graphs*, arXiv:2205.12824
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### `Prop`-Valued Local Finiteness -/

section IsLocallyFinite
variable {V W : Type*}

/-- A simple graph is locally finite if every vertex has a finite neighbor set. -/
def IsLocallyFinite (G : SimpleGraph V) : Prop := ∀ v : V, (G.neighborSet v).Finite

theorem isLocallyFinite_def (G : SimpleGraph V) :
    G.IsLocallyFinite = ∀ v : V, (G.neighborSet v).Finite := rfl

@[simp, grind =] theorem isLocallyFinite_iff {G : SimpleGraph V} :
    G.IsLocallyFinite ↔ ∀ v : V, (G.neighborSet v).Finite := Iff.rfl

/-- `Prop`-valued local finiteness is equivalent to nonemptiness of `SimpleGraph.LocallyFinite`. -/
theorem isLocallyFinite_iff_nonempty_locallyFinite {G : SimpleGraph V} :
    G.IsLocallyFinite ↔ Nonempty G.LocallyFinite :=
  ⟨fun h ↦ ⟨fun v ↦ (h v).fintype⟩,
    fun ⟨h⟩ v ↦ @Set.toFinite _ (G.neighborSet v) (@Finite.of_fintype _ (h v))⟩

/-- A graph with a `SimpleGraph.LocallyFinite` instance satisfies `SimpleGraph.IsLocallyFinite`. -/
theorem IsLocallyFinite.of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite] :
    G.IsLocallyFinite := isLocallyFinite_iff_nonempty_locallyFinite.mpr ⟨inferInstance⟩

/-- Any simple graph on a finite vertex type is locally finite. -/
theorem IsLocallyFinite.of_finite [Finite V] (G : SimpleGraph V) : G.IsLocallyFinite :=
  fun v ↦ Set.toFinite (G.neighborSet v)

/-- Local finiteness is downward closed under the subgraph relation. -/
theorem IsLocallyFinite.mono {G H : SimpleGraph V} (hle : G ≤ H) (hH : H.IsLocallyFinite) :
    G.IsLocallyFinite := fun v ↦ (hH v).subset fun _ hu ↦ hle hu

/-- A graph admitting a `SimpleGraph.Copy` into a locally finite graph is locally finite. -/
theorem Copy.isLocallyFinite {G : SimpleGraph V} {H : SimpleGraph W} (f : G.Copy H)
    (hH : H.IsLocallyFinite) : G.IsLocallyFinite := fun v ↦ by
  have _ : Finite (H.neighborSet (f v)) := (hH (f v)).to_subtype
  have _ : Finite (G.neighborSet v) :=
    Finite.of_injective (f.mapNeighborSet v) (f.mapNeighborSet v).injective
  exact Set.toFinite (G.neighborSet v)

/-- Graph isomorphisms preserve `SimpleGraph.IsLocallyFinite`. -/
theorem Iso.isLocallyFinite_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsLocallyFinite ↔ H.IsLocallyFinite :=
  ⟨fun hG ↦ e.symm.toCopy.isLocallyFinite hG, fun hH ↦ e.toCopy.isLocallyFinite hH⟩

/-- Every induced subgraph of a locally finite graph is locally finite. -/
theorem IsLocallyFinite.induce {G : SimpleGraph V} (hG : G.IsLocallyFinite) (s : Set V) :
    (G.induce s).IsLocallyFinite := (Copy.induce G s).isLocallyFinite hG

/-- Closed metric balls are monotone in the radius. -/
theorem closedBallSet_mono (G : SimpleGraph V) (v : V) {k r : ℕ} (hkr : k ≤ r) :
    G.closedBallSet v k ⊆ G.closedBallSet v r :=
  fun _ hu ↦ mem_closedBallSet.mpr (le_trans hu (Nat.cast_le.mpr hkr))

/-- The closed `(r + 1)`-ball is the union of closed `1`-balls centered at vertices of the
closed `r`-ball. -/
theorem closedBallSet_succ_eq_biUnion (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.closedBallSet v (r + 1) = ⋃ u ∈ G.closedBallSet v r, insert u (G.neighborSet u) := by
  ext z
  simp only [mem_closedBallSet, Set.mem_iUnion, Set.mem_insert_iff, mem_neighborSet, exists_prop]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) (by simpa using hz))
    have hlen : p.length ≤ r + 1 :=
      Nat.cast_le.mp (show (p.length : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) by simpa [hp] using hz)
    cases hrev : p.reverse with
    | nil => exact ⟨v, by simp, Or.inl rfl⟩
    | @cons _ y _ hadj q =>
      have hqlen : q.length ≤ r := by
        have hl := Walk.length_reverse p; rw [hrev, Walk.length_cons] at hl; omega
      exact ⟨y, by rw [edist_comm]; exact q.edist_le.trans (Nat.cast_le.mpr hqlen),
        Or.inr hadj.symm⟩
  · rintro ⟨u, hu, rfl | hadj⟩
    · exact hu.trans (by exact_mod_cast Nat.le_succ r)
    · exact G.edist_triangle.trans (add_le_add hu (edist_eq_one_iff_adj.mpr hadj).le)

/-- Every closed metric ball in a locally finite graph is finite. -/
theorem IsLocallyFinite.finite_closedBallSet {G : SimpleGraph V} (hG : G.IsLocallyFinite)
    (v : V) (r : ℕ) : (G.closedBallSet v r).Finite := by
  induction r with
  | zero => simp
  | succ r ih => rw [closedBallSet_succ_eq_biUnion]; exact ih.biUnion fun u _ ↦ (hG u).insert u

/-- Every connected locally finite simple graph has a countable vertex set. -/
theorem Connected.countable_of_isLocallyFinite {G : SimpleGraph V} (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) : Countable V := by
  obtain ⟨v⟩ := hconn.nonempty
  have huniv : (Set.univ : Set V) = ⋃ r : ℕ, G.closedBallSet v r := by
    ext u; simp only [Set.mem_univ, Set.mem_iUnion, mem_closedBallSet, true_iff]
    exact ⟨G.dist v u, by rw [(hconn v u).coe_dist_eq_edist]⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun r ↦ (hlf.finite_closedBallSet v r).countable

/-- In a simple graph where every vertex has at most `Δ` neighbors, every closed `r`-ball is finite
and has cardinality at most `(Δ + 1) ^ r`. -/
theorem ncard_closedBallSet_le_of_degree_le {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ u : V, (G.neighborSet u).encard ≤ Δ) (v : V) (r : ℕ) :
    (G.closedBallSet v r).Finite ∧ (G.closedBallSet v r).ncard ≤ (Δ + 1) ^ r := by
  classical
  have hG : G.IsLocallyFinite := fun u ↦ Set.finite_of_encard_le_coe (hΔ u)
  refine ⟨hG.finite_closedBallSet v r, ?_⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hfinr := hG.finite_closedBallSet v r
    have hfinrs := hG.finite_closedBallSet v (r + 1)
    have hsub : hfinrs.toFinset ⊆ hfinr.toFinset.biUnion fun u ↦ insert u (hG u).toFinset := by
      intro z hz; rw [Set.Finite.mem_toFinset, closedBallSet_succ_eq_biUnion] at hz
      rcases Set.mem_iUnion₂.mp hz with ⟨u, hu, hzu⟩
      refine Finset.mem_biUnion.mpr ⟨u, hfinr.mem_toFinset.mpr hu, ?_⟩
      rcases Set.mem_insert_iff.mp hzu with rfl | hadj
      exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ((hG u).mem_toFinset.mpr hadj)]
    calc (G.closedBallSet v (r + 1)).ncard = hfinrs.toFinset.card :=
          Set.ncard_eq_toFinset_card _ hfinrs
      _ ≤ (hfinr.toFinset.biUnion fun u ↦ insert u (hG u).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ hfinr.toFinset, (insert u (hG u).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ hfinr.toFinset, (Δ + 1) := Finset.sum_le_sum fun u _ ↦
          (Finset.card_insert_le u _).trans (Nat.add_le_add_right (by
            rw [← Set.ncard_eq_toFinset_card _ (hG u)]
            exact ENat.natCast_le_natCast.mp ((hG u).cast_ncard_eq.symm ▸ hΔ u)) 1)
      _ = (G.closedBallSet v r).ncard * (Δ + 1) := by simp [Set.ncard_eq_toFinset_card _ hfinr]
      _ ≤ (Δ + 1) ^ (r + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right (Δ + 1) ih

end IsLocallyFinite

/-! ### Closed Ball Induced Subgraphs -/

section ClosedBallGraph
variable {V : Type*}

/-- The induced simple graph on the closed `r`-ball around `v` in `G`. -/
def closedBallGraph (G : SimpleGraph V) (v : V) (r : ℕ) : SimpleGraph (G.closedBallSet v r) :=
  G.induce (G.closedBallSet v r)

/-- The center `v` viewed as a vertex of `G.closedBallSet v r`. -/
def closedBallRoot (G : SimpleGraph V) (v : V) (r : ℕ) : G.closedBallSet v r := ⟨v, by simp⟩

theorem closedBallGraph_def (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.closedBallGraph v r = G.induce (G.closedBallSet v r) := rfl

@[simp, grind =] theorem closedBallGraph_adj {G : SimpleGraph V} {v : V} {r : ℕ}
    {x y : G.closedBallSet v r} : (G.closedBallGraph v r).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

@[simp, grind =] theorem closedBallRoot_val (G : SimpleGraph V) (v : V) (r : ℕ) :
    (G.closedBallRoot v r : V) = v := rfl

private lemma edist_le_length_of_mem_support {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hx : x ∈ p.support) : G.edist a x ≤ p.length := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; simp [hx]
  | @cons a c b hadj q ih =>
    rcases List.mem_cons.mp hx with rfl | hxq
    · simp
    · calc G.edist a x ≤ G.edist a c + G.edist c x := G.edist_triangle
        _ ≤ 1 + q.length := add_le_add (edist_eq_one_iff_adj.mpr hadj).le (ih hxq)
        _ = (Walk.cons hadj q).length := by
          rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private def liftWalkInduce {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s),
      (G.induce s).Walk ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    .cons (induce_adj.mpr hadj) (liftWalkInduce q fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))

private lemma liftWalkInduce_length {G : SimpleGraph V} {s : Set V} {a b : V} (p : G.Walk a b)
    (hp : ∀ x ∈ p.support, x ∈ s) : (liftWalkInduce p hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ (ih _)

/-- Distances from the root inside the closed `r`-ball coincide with ambient graph distances. -/
theorem edist_closedBallGraph_root (G : SimpleGraph V) (v : V) (r : ℕ)
    (u : G.closedBallSet v r) :
    (G.closedBallGraph v r).edist (G.closedBallRoot v r) u = G.edist v u.val := by
  refine le_antisymm ?_
    ((Embedding.induce (G := G) (G.closedBallSet v r)).toHom.edist_le (G.closedBallRoot v r) u)
  obtain ⟨p, hp⟩ :=
      exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) u.property)
  have hsupp : ∀ x ∈ p.support, x ∈ G.closedBallSet v r := fun x hx ↦
    (edist_le_length_of_mem_support p hx).trans (hp.trans_le u.property)
  simpa [closedBallGraph, closedBallRoot, liftWalkInduce_length, hp] using
    (liftWalkInduce p hsupp).edist_le

/-- Every closed `r`-ball induced subgraph is connected. -/
theorem connected_closedBallGraph (G : SimpleGraph V) (v : V) (r : ℕ) :
    (G.closedBallGraph v r).Connected := by
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨G.closedBallRoot v r⟩ }
  have hreach : ∀ z : G.closedBallSet v r,
      (G.closedBallGraph v r).Reachable (G.closedBallRoot v r) z := fun z ↦
    reachable_of_edist_ne_top (by
      rw [edist_closedBallGraph_root]; exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) z.property)
  exact (hreach x).symm.trans (hreach y)

/-- The closed `0`-ball has a single vertex, namely `G.closedBallRoot v 0`. -/
theorem closedBallGraph_zero_subsingleton (G : SimpleGraph V) (v : V) :
    Subsingleton (G.closedBallSet v 0) :=
  ⟨fun x y ↦ Subtype.ext ((by simpa using x.property : x.val =
      v).trans (by simpa using y.property : y.val = v).symm)⟩

end ClosedBallGraph

/-! ### Universe-Polymorphic Pointed Graph Morphisms -/

section PointedMorphisms
variable {V W X : Type*}

/-- A root-preserving copy (injective graph homomorphism) between rooted simple graphs. -/
@[ext] structure PointedCopy (G : SimpleGraph V) (v : V) (H : SimpleGraph W) (w : W) where
  /-- The underlying graph copy. -/
  toCopy : G.Copy H
  /-- The copy sends the root `v` to `w`. -/
  map_root' : toCopy v = w

namespace PointedCopy
variable {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W} {K : SimpleGraph X} {z : X}
/-- `FunLike` instance viewing a `PointedCopy` as a function on vertex types. -/
instance instFunLike : FunLike (PointedCopy G v H w) V W where
  coe f := f.toCopy; coe_injective _ _ h := PointedCopy.ext (DFunLike.coe_injective h)

@[simp] theorem coe_toCopy (f : PointedCopy G v H w) (x : V) : f.toCopy x = f x := rfl

@[simp, grind =] theorem map_root (f : PointedCopy G v H w) : f v = w := f.map_root'

/-- The underlying map of a `PointedCopy` is injective. -/
theorem injective (f : PointedCopy G v H w) : Function.Injective f := f.toCopy.injective

/-- A `PointedCopy` preserves adjacency. -/
theorem map_adj (f : PointedCopy G v H w) {x y : V} (h : G.Adj x y) : H.Adj (f x) (f y) :=
  f.toCopy.toHom.map_rel h

/-- The identity `PointedCopy` on a rooted simple graph. -/
def refl (G : SimpleGraph V) (v : V) : PointedCopy G v G v := ⟨Copy.id G, rfl⟩

@[simp, grind =] theorem refl_apply (G : SimpleGraph V) (v x : V) : refl G v x = x := rfl

/-- Composition of `PointedCopy`s. -/
def comp (g : PointedCopy H w K z) (f : PointedCopy G v H w) : PointedCopy G v K z :=
  ⟨g.toCopy.comp f.toCopy, by simp [f.map_root', g.map_root']⟩

@[simp, grind =] theorem comp_apply (g : PointedCopy H w K z) (f : PointedCopy G v H w) (x : V) :
    (g.comp f) x = g (f x) := rfl

/-- Construct a `PointedCopy` from a root-preserving graph embedding. -/
def ofEmbedding (f : G ↪g H) (hf : f v = w) : PointedCopy G v H w := ⟨f.toCopy, hf⟩

@[simp, grind =] theorem ofEmbedding_apply (f : G ↪g H) (hf : f v = w) (x : V) :
    ofEmbedding f hf x = f x := rfl

/-- Any `PointedCopy` maps the closed `r`-ball around `v` into the closed `r`-ball around `w`. -/
theorem mapsTo_closedBallSet (f : PointedCopy G v H w) (r : ℕ) :
    Set.MapsTo f (G.closedBallSet v r) (H.closedBallSet w r) := fun u hu ↦ by
  have h1 : H.edist (f v) (f u) ≤ G.edist v u := f.toCopy.toHom.edist_le v u
  rw [f.map_root] at h1; exact h1.trans hu
end PointedCopy

/-- A root-preserving graph embedding (induced copy) between rooted simple graphs. -/
@[ext] structure PointedEmbedding (G : SimpleGraph V) (v : V) (H : SimpleGraph W) (w : W) where
  /-- The underlying graph embedding. -/
  toEmbedding : G ↪g H
  /-- The embedding sends the root `v` to `w`. -/
  map_root' : toEmbedding v = w

namespace PointedEmbedding
variable {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W} {K : SimpleGraph X} {z : X}
/-- `FunLike` instance viewing a `PointedEmbedding` as a function on vertex types. -/
instance instFunLike : FunLike (PointedEmbedding G v H w) V W where
  coe f := f.toEmbedding; coe_injective _ _ h := PointedEmbedding.ext (DFunLike.coe_injective h)

@[simp] theorem coe_toEmbedding (f : PointedEmbedding G v H w) (x : V) :
    f.toEmbedding x = f x := rfl

@[simp, grind =] theorem map_root (f : PointedEmbedding G v H w) : f v = w := f.map_root'

/-- The underlying map of a `PointedEmbedding` is injective. -/
theorem injective (f : PointedEmbedding G v H w) : Function.Injective f := f.toEmbedding.injective

@[simp] theorem map_adj_iff (f : PointedEmbedding G v H w) {x y : V} :
    H.Adj (f x) (f y) ↔ G.Adj x y := f.toEmbedding.map_adj_iff

/-- The identity `PointedEmbedding` on a rooted simple graph. -/
def refl (G : SimpleGraph V) (v : V) : PointedEmbedding G v G v := ⟨Embedding.refl, rfl⟩

@[simp, grind =] theorem refl_apply (G : SimpleGraph V) (v x : V) : refl G v x = x := rfl

/-- Composition of `PointedEmbedding`s. -/
def comp (g : PointedEmbedding H w K z) (f : PointedEmbedding G v H w) :
    PointedEmbedding G v K z :=
  ⟨g.toEmbedding.comp f.toEmbedding, by simp [f.map_root', g.map_root']⟩

@[simp, grind =] theorem comp_apply (g : PointedEmbedding H w K z) (f : PointedEmbedding G v H w)
    (x : V) : (g.comp f) x = g (f x) := rfl

/-- Forget the induced-subgraph condition to obtain a `PointedCopy`. -/
def toPointedCopy (f : PointedEmbedding G v H w) : PointedCopy G v H w :=
  PointedCopy.ofEmbedding f.toEmbedding f.map_root'

@[simp, grind =] theorem toPointedCopy_apply (f : PointedEmbedding G v H w) (x : V) :
    f.toPointedCopy x = f x := rfl

/-- For `k ≤ r`, the canonical root-preserving inclusion embedding from the closed `k`-ball
into the closed `r`-ball. -/
def closedBallOfLe (G : SimpleGraph V) (v : V) {k r : ℕ} (hkr : k ≤ r) :
    PointedEmbedding (G.closedBallGraph v k) (G.closedBallRoot v k)
      (G.closedBallGraph v r) (G.closedBallRoot v r) :=
  ⟨G.induceHomOfLE (closedBallSet_mono G v hkr), rfl⟩

@[simp, grind =] theorem closedBallOfLe_apply_val (G : SimpleGraph V) (v : V) {k r : ℕ}
    (hkr : k ≤ r) (u : G.closedBallSet v k) : (closedBallOfLe G v hkr u : V) = u.val := rfl

/-- The image of `closedBallOfLe` is the closed `k`-ball inside `G.closedBallGraph v r`. -/
theorem range_closedBallOfLe (G : SimpleGraph V) (v : V) {k r : ℕ} (hkr : k ≤ r) :
    Set.range (closedBallOfLe G v hkr) =
      (G.closedBallGraph v r).closedBallSet (G.closedBallRoot v r) k := by
  ext u; simp only [Set.mem_range, mem_closedBallSet, edist_closedBallGraph_root]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hu ↦ ⟨⟨u.val, hu⟩, Subtype.ext rfl⟩⟩
end PointedEmbedding

/-- A root-preserving graph isomorphism between rooted simple graphs. -/
@[ext] structure PointedIso (G : SimpleGraph V) (v : V) (H : SimpleGraph W) (w : W) where
  /-- The underlying graph isomorphism. -/
  toIso : G ≃g H
  /-- The isomorphism sends the root `v` to `w`. -/
  map_root' : toIso v = w

namespace PointedIso
variable {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W} {K : SimpleGraph X} {z : X}
/-- `FunLike` instance viewing a `PointedIso` as a function on vertex types. -/
instance instFunLike : FunLike (PointedIso G v H w) V W where
  coe e := e.toIso; coe_injective _ _ h := PointedIso.ext (DFunLike.coe_injective h)

@[simp] theorem coe_toIso (e : PointedIso G v H w) (x : V) : e.toIso x = e x := rfl

@[simp, grind =] theorem map_root (e : PointedIso G v H w) : e v = w := e.map_root'

@[simp] theorem map_adj_iff (e : PointedIso G v H w) {x y : V} :
    H.Adj (e x) (e y) ↔ G.Adj x y := e.toIso.map_adj_iff

/-- The identity `PointedIso` on a rooted simple graph. -/
def refl (G : SimpleGraph V) (v : V) : PointedIso G v G v := ⟨Iso.refl, rfl⟩

@[simp, grind =] theorem refl_apply (G : SimpleGraph V) (v x : V) : refl G v x = x := rfl

/-- The inverse of a `PointedIso`. -/
def symm (e : PointedIso G v H w) : PointedIso H w G v :=
  ⟨e.toIso.symm, e.toIso.symm_apply_eq.mpr e.map_root'.symm⟩

@[simp, grind =] theorem symm_apply_apply (e : PointedIso G v H w) (x : V) :
    e.symm (e x) = x := e.toIso.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : PointedIso G v H w) (y : W) :
    e (e.symm y) = y := e.toIso.apply_symm_apply y

@[simp] theorem symm_symm (e : PointedIso G v H w) : e.symm.symm = e :=
  PointedIso.ext (RelIso.symm_symm e.toIso)

/-- Transitivity (composition) of `PointedIso`s. -/
def trans (e₁ : PointedIso G v H w) (e₂ : PointedIso H w K z) : PointedIso G v K z :=
  ⟨e₁.toIso.trans e₂.toIso, by change e₂.toIso (e₁.toIso v) = z; rw [e₁.map_root', e₂.map_root']⟩

@[simp, grind =] theorem trans_apply (e₁ : PointedIso G v H w) (e₂ : PointedIso H w K z)
    (x : V) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- View a `PointedIso` as a `PointedEmbedding`. -/
def toPointedEmbedding (e : PointedIso G v H w) : PointedEmbedding G v H w :=
  ⟨e.toIso.toEmbedding, e.map_root'⟩

@[simp, grind =] theorem toPointedEmbedding_apply (e : PointedIso G v H w) (x : V) :
    e.toPointedEmbedding x = e x := rfl

/-- View a `PointedIso` as a `PointedCopy`. -/
def toPointedCopy (e : PointedIso G v H w) : PointedCopy G v H w :=
  e.toPointedEmbedding.toPointedCopy

@[simp, grind =] theorem toPointedCopy_apply (e : PointedIso G v H w) (x : V) :
    e.toPointedCopy x = e x := rfl

/-- Restrict a `PointedIso` to the induced closed `r`-balls around the roots. -/
def restrictClosedBall (e : PointedIso G v H w) (r : ℕ) :
    PointedIso (G.closedBallGraph v r) (G.closedBallRoot v r)
      (H.closedBallGraph w r) (H.closedBallRoot w r) :=
  ⟨{ toEquiv := ⟨fun u ↦ ⟨e u.val, e.toPointedCopy.mapsTo_closedBallSet r u.property⟩,
       fun u ↦ ⟨e.symm u.val, e.symm.toPointedCopy.mapsTo_closedBallSet r u.property⟩,
       fun u ↦ Subtype.ext (e.symm_apply_apply u.val), fun u ↦ Subtype.ext
           (e.apply_symm_apply u.val)⟩
     map_rel_iff' := fun {_ _} ↦ e.map_adj_iff }, Subtype.ext e.map_root'⟩

@[simp, grind =] theorem restrictClosedBall_apply_val (e : PointedIso G v H w) (r : ℕ)
    (u : G.closedBallSet v r) : (e.restrictClosedBall r u : W) = e u.val := rfl

@[simp, grind =] theorem restrictClosedBall_symm_apply_val (e : PointedIso G v H w) (r : ℕ)
    (u : H.closedBallSet w r) : ((e.restrictClosedBall r).symm u : V) = e.symm u.val := rfl
end PointedIso

/-- Two rooted simple graphs are pointed-isomorphic when `PointedIso G v H w` is nonempty. -/
def IsPointedIso (G : SimpleGraph V) (v : V) (H : SimpleGraph W) (w : W) : Prop :=
  Nonempty (PointedIso G v H w)

theorem isPointedIso_def (G : SimpleGraph V) (v : V) (H : SimpleGraph W) (w : W) :
    IsPointedIso G v H w = Nonempty (PointedIso G v H w) := rfl

@[simp, grind =] theorem isPointedIso_iff {G : SimpleGraph V} {v : V} {H : SimpleGraph W}
    {w : W} : IsPointedIso G v H w ↔ Nonempty (PointedIso G v H w) := Iff.rfl

/-- Lift an explicit `PointedIso` to `IsPointedIso`. -/
theorem IsPointedIso.of_iso {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W}
    (e : PointedIso G v H w) : IsPointedIso G v H w := ⟨e⟩

/-- Reflexivity of `SimpleGraph.IsPointedIso`. -/
theorem IsPointedIso.refl (G : SimpleGraph V) (v : V) : IsPointedIso G v G v :=
  ⟨PointedIso.refl G v⟩

/-- Symmetry of `SimpleGraph.IsPointedIso`. -/
theorem IsPointedIso.symm {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W}
    (h : IsPointedIso G v H w) : IsPointedIso H w G v := h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `SimpleGraph.IsPointedIso`. -/
theorem IsPointedIso.trans {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W}
    {K : SimpleGraph X} {z : X} (h₁ : IsPointedIso G v H w) (h₂ : IsPointedIso H w K z) :
    IsPointedIso G v K z := h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- For `k ≤ r`, the closed `k`-ball inside the closed `r`-ball around `v` is canonically
pointed-isomorphic to the closed `k`-ball around `v`. -/
def nestedClosedBallPointedIso (G : SimpleGraph V) (v : V) {k r : ℕ}
    (hkr : k ≤ r) :
    PointedIso
      ((G.closedBallGraph v r).closedBallGraph (G.closedBallRoot v r) k)
      ((G.closedBallGraph v r).closedBallRoot (G.closedBallRoot v r) k)
      (G.closedBallGraph v k) (G.closedBallRoot v k) :=
  ⟨{ toEquiv := ⟨fun u ↦ ⟨u.val.val,
      (edist_closedBallGraph_root G v r u.val).symm.trans_le u.property⟩,
       fun u ↦ ⟨⟨u.val, closedBallSet_mono G v hkr u.property⟩,
         (edist_closedBallGraph_root G v r _).trans_le u.property⟩,
       fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
     map_rel_iff' := fun {_ _} ↦ Iff.rfl }, Subtype.ext rfl⟩

@[simp, grind =] theorem nestedClosedBallPointedIso_apply_val (G : SimpleGraph V)
    (v : V) {k r : ℕ} (hkr : k ≤ r)
    (u : (G.closedBallGraph v r).closedBallSet (G.closedBallRoot v r) k) :
    (nestedClosedBallPointedIso G v hkr u : V) = u.val.val := rfl

@[simp, grind =] theorem nestedClosedBallPointedIso_symm_apply_val
    (G : SimpleGraph V) (v : V) {k r : ℕ} (hkr : k ≤ r) (u : G.closedBallSet v k) :
    (((nestedClosedBallPointedIso G v hkr).symm u : G.closedBallSet v r) : V) =
      u.val := rfl

/-- If the closed `r`-balls around `v` and `w` are pointed-isomorphic and `k ≤ r`, then their
closed `k`-balls are also pointed-isomorphic. -/
theorem IsPointedIso.closedBall_of_le {G : SimpleGraph V} {v : V} {H : SimpleGraph W} {w : W}
    {k r : ℕ} (h : IsPointedIso (G.closedBallGraph v r) (G.closedBallRoot v r)
      (H.closedBallGraph w r) (H.closedBallRoot w r)) (hkr : k ≤ r) :
    IsPointedIso (G.closedBallGraph v k) (G.closedBallRoot v k)
      (H.closedBallGraph w k) (H.closedBallRoot w k) :=
  h.elim fun e ↦ ⟨(nestedClosedBallPointedIso G v hkr).symm.trans
    ((e.restrictClosedBall k).trans (nestedClosedBallPointedIso H w hkr))⟩

end PointedMorphisms

/-! ### König Compactness for Locally Finite Closed Balls -/

section KonigCompactness

private def iterStep {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) (m : ℕ) :
    ∀ d : ℕ, X (m + d) → X m
  | 0, x => x
  | d + 1, x => iterStep π m d (π (m + d) x)

private lemma cast_transition {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) {a b : ℕ} (h : b = a)
    (x : X (a + 1)) : π b (congrArg (· + 1) h ▸ x) = h ▸ π a x := by
  subst h; rfl

private lemma iterStep_add {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) (m d₁ d₂ : ℕ)
    (x : X (m + (d₁ + d₂))) :
    iterStep π m d₁ (iterStep π (m + d₁) d₂ (Nat.add_assoc m d₁ d₂ ▸ x)) =
      iterStep π m (d₁ + d₂) x := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    change iterStep π m d₁ (iterStep π (m + d₁) d₂
      (π (m + d₁ + d₂) (congrArg (· + 1) (Nat.add_assoc m d₁ d₂) ▸ x))) =
      iterStep π m (d₁ + d₂) (π (m + (d₁ + d₂)) x)
    rw [cast_transition π (Nat.add_assoc m d₁ d₂) x, ih (π (m + (d₁ + d₂)) x)]

private lemma exists_compatible_seq_of_finite {X : ℕ → Type*} [∀ n, Finite (X n)]
    [∀ n, Nonempty (X n)] (π : ∀ n, X (n + 1) → X n) :
    ∃ x : ∀ n, X n, ∀ n, π n (x (n + 1)) = x n := by
  let Ext (n : ℕ) (a : X n) : Prop := ∀ d : ℕ, ∃ y : X (n + d), iterStep π n d y = a
  have h0 : ∃ a : X 0, Ext 0 a := by
    obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber
      (fun k ↦ iterStep π 0 k (Classical.arbitrary (X (0 + k))))
    refine ⟨a, fun d ↦ ?_⟩
    obtain ⟨m, hm, hdm⟩ := (Set.infinite_coe_iff.mp ha).exists_gt d
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hdm)
    exact ⟨iterStep π (0 + d) e (Nat.add_assoc 0 d e ▸ Classical.arbitrary (X (0 + (d + e)))),
      (iterStep_add π 0 d e _).trans hm⟩
  have hstep : ∀ (n : ℕ) (a : X n), Ext n a → ∃ b : X (n + 1), π n b = a ∧ Ext (n + 1) b := by
    intro n a ha
    let g : ℕ → X (n + 1) := fun d ↦
      iterStep π (n + 1) d (Nat.add_assoc n 1 d ▸ (ha (1 + d)).choose)
    obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber g
    refine ⟨b, ?_, fun d ↦ ?_⟩
    · obtain ⟨d, hd⟩ := (Set.infinite_coe_iff.mp hb).nonempty
      have hbd : g d = b := hd
      rw [← hbd]; exact (iterStep_add π n 1 d (ha (1 + d)).choose).trans (ha (1 + d)).choose_spec
    · obtain ⟨m, hm, hdm⟩ := (Set.infinite_coe_iff.mp hb).exists_gt d
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hdm)
      exact ⟨iterStep π (n + 1 + d) e
        (Nat.add_assoc (n + 1) d e ▸ Nat.add_assoc n 1 (d + e) ▸ (ha (1 + (d + e))).choose),
        (iterStep_add π (n + 1) d e _).trans hm⟩
  let seq : ∀ n, {a : X n // Ext n a} := Nat.rec ⟨h0.choose, h0.choose_spec⟩
    (fun n prev ↦ ⟨(hstep n prev.val prev.property).choose,
        (hstep n prev.val prev.property).choose_spec.2⟩)
  exact ⟨fun n ↦ (seq n).val, fun n ↦ (hstep n (seq n).val (seq n).property).choose_spec.1⟩

private lemma mem_closedBallSet_dist {V : Type*} {G : SimpleGraph V} {v : V} (hconn : G.Connected)
    (u : V) : u ∈ G.closedBallSet v (G.dist v u) := by
  rw [mem_closedBallSet, (hconn v u).coe_dist_eq_edist]

private lemma ball_compat_of_step {V W : Type*} {G : SimpleGraph V} {v : V}
    (f : ∀ n, G.closedBallSet v n → W)
    (hstep : ∀ n (u : G.closedBallSet v n),
      f (n + 1) ⟨u.val, closedBallSet_mono G v (Nat.le_succ n) u.property⟩ = f n u)
    (m n : ℕ) (hmn : m ≤ n) (u : G.closedBallSet v m) :
    f n ⟨u.val, closedBallSet_mono G v hmn u.property⟩ = f m u := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hmn; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
      exact (hstep n ⟨u.val, closedBallSet_mono G v hmn' u.property⟩).trans (ih hmn')

private lemma ball_glue_eq {V W : Type*} {G : SimpleGraph V} {v : V} (hconn : G.Connected)
    (f : ∀ n, G.closedBallSet v n → W)
    (hcompat : ∀ (m n : ℕ) (hmn : m ≤ n) (u : G.closedBallSet v m),
      f n ⟨u.val, closedBallSet_mono G v hmn u.property⟩ = f m u)
    (r : ℕ) (u : V) (hu : u ∈ G.closedBallSet v r) :
    f (G.dist v u) ⟨u, mem_closedBallSet_dist hconn u⟩ = f r ⟨u, hu⟩ := by
  have hle : G.dist v u ≤ r := by
    rw [mem_closedBallSet, ← (hconn v u).coe_dist_eq_edist] at hu; exact Nat.cast_le.mp hu
  exact (hcompat _ _ hle _).symm

variable {V W : Type*}

/-- König compactness for pointed embeddings: if `G` is connected and both `G` and `H` are locally
finite, and every closed `r`-ball around `v` admits a pointed embedding into `(H, w)`, then
`(G, v)` admits a global pointed embedding into `(H, w)`. -/
theorem exists_pointedEmbedding_of_forall_closedBall {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (hconn : G.Connected) (hG : G.IsLocallyFinite) (hH : H.IsLocallyFinite)
    (hball : ∀ r : ℕ,
      Nonempty (PointedEmbedding (G.closedBallGraph v r) (G.closedBallRoot v r) H w)) :
    Nonempty (PointedEmbedding G v H w) := by
  let E (r : ℕ) := PointedEmbedding (G.closedBallGraph v r) (G.closedBallRoot v r) H w
  have _ : ∀ r, Nonempty (E r) := hball
  have _ : ∀ r, Finite (E r) := fun r ↦ by
    have _ := (hG.finite_closedBallSet v r).to_subtype
    have _ := (hH.finite_closedBallSet w r).to_subtype
    exact Finite.of_injective
      (fun (f : E r) (u : G.closedBallSet v r) ↦ (⟨f u, f.toPointedCopy.mapsTo_closedBallSet r
        ((edist_closedBallGraph_root G v r u).trans_le u.property)⟩ : H.closedBallSet w r))
      fun _ _ h ↦ PointedEmbedding.ext (DFunLike.coe_injective (funext fun u ↦
        congrArg Subtype.val (congrFun h u)))
  obtain ⟨seq, hseq⟩ := exists_compatible_seq_of_finite (X := E) fun r f ↦
    f.comp (PointedEmbedding.closedBallOfLe G v (Nat.le_succ r))
  let F : V → W := fun u ↦ seq (G.dist v u) ⟨u, mem_closedBallSet_dist hconn u⟩
  have hF_eq : ∀ r u (hu : u ∈ G.closedBallSet v r), F u = seq r ⟨u, hu⟩ :=
    ball_glue_eq hconn (fun r u ↦ seq r u)
      (ball_compat_of_step (fun r u ↦ seq r u)
        (fun r u ↦ congrFun (congrArg DFunLike.coe (hseq r)) u))
  refine ⟨⟨⟨⟨F, fun u₁ u₂ heq ↦ ?_⟩, ?_⟩, ?_⟩⟩
  · let r := max (G.dist v u₁) (G.dist v u₂)
    rw [hF_eq r u₁ (closedBallSet_mono G v (le_max_left _ _) (mem_closedBallSet_dist hconn u₁)),
        hF_eq r u₂ (closedBallSet_mono G v (le_max_right _ _) (mem_closedBallSet_dist hconn u₂))]
      at heq
    exact congrArg Subtype.val ((seq r).injective heq)
  · intro u₁ u₂; let r := max (G.dist v u₁) (G.dist v u₂)
    change H.Adj (F u₁) (F u₂) ↔ G.Adj u₁ u₂
    rw [hF_eq r u₁ (closedBallSet_mono G v (le_max_left _ _) (mem_closedBallSet_dist hconn u₁)),
        hF_eq r u₂ (closedBallSet_mono G v (le_max_right _ _) (mem_closedBallSet_dist hconn u₂))]
    exact (seq r).map_adj_iff
  · change F v = w; rw [hF_eq 0 v (by simp)]; exact (seq 0).map_root

/-- König compactness for pointed isomorphisms: if `G` and `H` are connected and locally finite,
and the closed `r`-balls around `v` and `w` are pointed-isomorphic for every `r : ℕ`, then
`(G, v)` and `(H, w)` are pointed-isomorphic. -/
theorem exists_pointedIso_of_forall_closedBall_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (hGconn : G.Connected) (hHconn : H.Connected)
    (hG : G.IsLocallyFinite) (hH : H.IsLocallyFinite)
    (hball : ∀ r : ℕ, IsPointedIso (G.closedBallGraph v r) (G.closedBallRoot v r)
        (H.closedBallGraph w r) (H.closedBallRoot w r)) :
    IsPointedIso G v H w := by
  let I (r : ℕ) := PointedIso (G.closedBallGraph v r) (G.closedBallRoot v r)
      (H.closedBallGraph w r) (H.closedBallRoot w r)
  have _ : ∀ r, Nonempty (I r) := hball
  have _ : ∀ r, Finite (I r) := fun r ↦ by
    have _ := (hG.finite_closedBallSet v r).to_subtype
    have _ := (hH.finite_closedBallSet w r).to_subtype
    exact Finite.of_injective (fun e : I r ↦ (e : G.closedBallSet v r → H.closedBallSet w r))
      DFunLike.coe_injective
  obtain ⟨seq, hseq⟩ := exists_compatible_seq_of_finite (X := I) fun r e ↦
    (nestedClosedBallPointedIso G v (Nat.le_succ r)).symm.trans
      ((e.restrictClosedBall r).trans
        (nestedClosedBallPointedIso H w (Nat.le_succ r)))
  have hcompat := ball_compat_of_step (fun r u ↦ (seq r u : W))
    (fun r u ↦ congrArg (fun e : I r ↦ (e u : W)) (hseq r))
  have hcompat_symm : ∀ (m n : ℕ) (hmn : m ≤ n) (y : H.closedBallSet w m),
      ((seq n).symm ⟨y.val, closedBallSet_mono H w hmn y.property⟩ : V) = ((seq m).symm y : V) := by
    intro m n hmn y; let x := (seq m).symm y
    have hfx' : seq n ⟨x.val, closedBallSet_mono G v hmn x.property⟩ =
        ⟨y.val, closedBallSet_mono H w hmn y.property⟩ :=
      Subtype.ext ((hcompat m n hmn x).trans (congrArg Subtype.val ((seq m).apply_symm_apply y)))
    have hinv := congrArg (fun z ↦ ((seq n).symm z : V)) hfx'.symm
    rw [(seq n).symm_apply_apply] at hinv; exact hinv
  let F : V → W := fun u ↦ (seq (G.dist v u) ⟨u, mem_closedBallSet_dist hGconn u⟩ : W)
  let Ginv : W → V := fun y ↦ ((seq (H.dist w y)).symm ⟨y, mem_closedBallSet_dist hHconn y⟩ : V)
  have hF_eq : ∀ r u (hu : u ∈ G.closedBallSet v r), F u = (seq r ⟨u, hu⟩ : W) :=
    ball_glue_eq hGconn (fun r u ↦ (seq r u : W)) hcompat
  have hGinv_eq : ∀ r y (hy : y ∈ H.closedBallSet w r), Ginv y = ((seq r).symm ⟨y, hy⟩ : V) :=
    ball_glue_eq hHconn (fun r y ↦ ((seq r).symm y : V)) hcompat_symm
  refine ⟨⟨{ toEquiv := ⟨F, Ginv, ?_, ?_⟩, map_rel_iff' := ?_ }, ?_⟩⟩
  · intro u; let r := max (G.dist v u) (H.dist w (F u))
    have hFu : F u ∈ H.closedBallSet w r :=
      closedBallSet_mono H w (le_max_right _ _) (mem_closedBallSet_dist hHconn (F u))
    have hu : u ∈ G.closedBallSet v r :=
      closedBallSet_mono G v (le_max_left _ _) (mem_closedBallSet_dist hGconn u)
    rw [hGinv_eq r (F u) hFu,
      show (⟨F u, hFu⟩ : H.closedBallSet w r) = seq r ⟨u, hu⟩ from Subtype.ext (hF_eq r u hu),
      (seq r).symm_apply_apply]
  · intro y; let r := max (G.dist v (Ginv y)) (H.dist w y)
    have hGy : Ginv y ∈ G.closedBallSet v r :=
      closedBallSet_mono G v (le_max_left _ _) (mem_closedBallSet_dist hGconn (Ginv y))
    have hy : y ∈ H.closedBallSet w r :=
      closedBallSet_mono H w (le_max_right _ _) (mem_closedBallSet_dist hHconn y)
    rw [hF_eq r (Ginv y) hGy,
      show (⟨Ginv y, hGy⟩ : G.closedBallSet v r) = (seq r).symm ⟨y, hy⟩ from
        Subtype.ext (hGinv_eq r y hy), (seq r).apply_symm_apply]
  · intro u₁ u₂; let r := max (G.dist v u₁) (G.dist v u₂)
    change H.Adj (F u₁) (F u₂) ↔ G.Adj u₁ u₂
    rw [hF_eq r u₁ (closedBallSet_mono G v (le_max_left _ _) (mem_closedBallSet_dist hGconn u₁)),
        hF_eq r u₂ (closedBallSet_mono G v (le_max_right _ _) (mem_closedBallSet_dist hGconn u₂))]
    exact (seq r).map_adj_iff
  · change F v = w; rw [hF_eq 0 v (by simp)]; exact congrArg Subtype.val (seq 0).map_root

end KonigCompactness

/-! ### Canonical Small Carriers for Countable Connected Graphs -/

section CountableCarriers

/-- A connected simple graph whose vertex set is canonically realized as a subset of `ℕ`. -/
structure CountableGraph where
  /-- The vertex set as a subset of `ℕ`. -/
  verts : Set ℕ
  /-- The simple graph structure on `verts`. -/
  graph : SimpleGraph verts
  /-- Connectedness of the graph. -/
  connected : graph.Connected

namespace CountableGraph
/-- Extensionality for `CountableGraph`. -/
@[ext] theorem ext {G H : CountableGraph} (hv : G.verts = H.verts) (hg : HEq G.graph H.graph) :
    G = H := by cases G; cases H; simp only at hv hg; subst hv; subst hg; rfl

/-- Local finiteness of a `CountableGraph`. -/
def IsLocallyFinite (G : CountableGraph) : Prop := G.graph.IsLocallyFinite

theorem isLocallyFinite_def (G : CountableGraph) :
    G.IsLocallyFinite = G.graph.IsLocallyFinite := rfl

@[simp, grind =] theorem isLocallyFinite_iff {G : CountableGraph} :
    G.IsLocallyFinite ↔ G.graph.IsLocallyFinite := Iff.rfl

/-- Graph isomorphism relation on `CountableGraph`. -/
def IsIso (G H : CountableGraph) : Prop := Nonempty (G.graph ≃g H.graph)

theorem isIso_def (G H : CountableGraph) : G.IsIso H = Nonempty (G.graph ≃g H.graph) := rfl

@[simp, grind =] theorem isIso_iff {G H : CountableGraph} :
    G.IsIso H ↔ Nonempty (G.graph ≃g H.graph) := Iff.rfl

/-- Reflexivity of `CountableGraph.IsIso`. -/
@[refl] theorem IsIso.refl (G : CountableGraph) : G.IsIso G := ⟨Iso.refl⟩

/-- Symmetry of `CountableGraph.IsIso`. -/
@[symm] theorem IsIso.symm {G H : CountableGraph} (h : G.IsIso H) : H.IsIso G :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `CountableGraph.IsIso`. -/
@[trans] theorem IsIso.trans {G H K : CountableGraph} (h₁ : G.IsIso H) (h₂ : H.IsIso K) :
    G.IsIso K := h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Realize any connected simple graph on a countable vertex type as a `CountableGraph`. -/
noncomputable def ofCountable {V : Type*} [Countable V] (G : SimpleGraph V) (hconn : G.Connected) :
    CountableGraph where
  verts := Set.range (exists_injective_nat V).choose
  graph := G.comap (Equiv.ofInjective _ (exists_injective_nat V).choose_spec).symm
  connected := by
    let e := Equiv.ofInjective _ (exists_injective_nat V).choose_spec
    let iso : G ≃g G.comap e.symm := ⟨e, by intro a b; simp [comap_adj]⟩
    have _ : Nonempty (Set.range (exists_injective_nat V).choose) := ⟨e hconn.nonempty.some⟩
    exact ⟨fun x y ↦ by simpa [iso] using (hconn (e.symm x) (e.symm y)).map iso.toHom⟩

/-- The canonical graph isomorphism from `G` to `(CountableGraph.ofCountable G hconn).graph`. -/
noncomputable def ofCountableIso {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) : G ≃g (ofCountable G hconn).graph :=
  let e : V ≃ Set.range (exists_injective_nat V).choose :=
    Equiv.ofInjective _ (exists_injective_nat V).choose_spec
  ⟨e, fun {a b} ↦ by
    change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
    rw [e.symm_apply_apply, e.symm_apply_apply]⟩
end CountableGraph

/-- A connected countable simple graph on a subset of `ℕ` equipped with a distinguished root. -/
structure RootedCountableGraph extends CountableGraph where
  /-- The distinguished root vertex. -/
  root : verts

namespace RootedCountableGraph
/-- Extensionality for `RootedCountableGraph`. -/
@[ext] theorem ext {x y : RootedCountableGraph} (hb : x.toCountableGraph = y.toCountableGraph)
    (hr : HEq x.root y.root) : x = y := by
  cases x; cases y; simp only at hb hr; subst hb; subst hr; rfl

/-- The induced closed `r`-ball graph around the root of a `RootedCountableGraph`. -/
def ballGraph (x : RootedCountableGraph) (r : ℕ) :
    SimpleGraph (x.graph.closedBallSet x.root r) := x.graph.closedBallGraph x.root r

theorem ballGraph_def (x : RootedCountableGraph) (r : ℕ) :
    x.ballGraph r = x.graph.closedBallGraph x.root r := rfl

@[simp, grind =] theorem ballGraph_adj (x : RootedCountableGraph) (r : ℕ)
    (u v : x.graph.closedBallSet x.root r) :
    (x.ballGraph r).Adj u v ↔ x.graph.Adj u.val v.val := Iff.rfl

/-- The root vertex inside `x.ballGraph r`. -/
def ballRoot (x : RootedCountableGraph) (r : ℕ) : x.graph.closedBallSet x.root r :=
  x.graph.closedBallRoot x.root r

theorem ballRoot_def (x : RootedCountableGraph) (r : ℕ) :
    x.ballRoot r = x.graph.closedBallRoot x.root r := rfl

@[simp, grind =] theorem ballRoot_val (x : RootedCountableGraph) (r : ℕ) :
    (x.ballRoot r : x.verts) = x.root := rfl

/-- Root-preserving isomorphism relation on `RootedCountableGraph`. -/
def IsIso (x y : RootedCountableGraph) : Prop := IsPointedIso x.graph x.root y.graph y.root

theorem isIso_def (x y : RootedCountableGraph) :
    x.IsIso y = IsPointedIso x.graph x.root y.graph y.root := rfl

@[simp, grind =] theorem isIso_iff {x y : RootedCountableGraph} :
    x.IsIso y ↔ IsPointedIso x.graph x.root y.graph y.root := Iff.rfl

/-- Reflexivity of `RootedCountableGraph.IsIso`. -/
@[refl] theorem IsIso.refl (x : RootedCountableGraph) : x.IsIso x :=
  IsPointedIso.refl x.graph x.root

/-- Symmetry of `RootedCountableGraph.IsIso`. -/
@[symm] theorem IsIso.symm {x y : RootedCountableGraph} (h : x.IsIso y) : y.IsIso x :=
  IsPointedIso.symm h

/-- Transitivity of `RootedCountableGraph.IsIso`. -/
@[trans] theorem IsIso.trans {x y z : RootedCountableGraph} (h₁ : x.IsIso y) (h₂ : y.IsIso z) :
    x.IsIso z := IsPointedIso.trans h₁ h₂

/-- `RootedCountableGraph.IsIso` is an equivalence relation. -/
theorem IsIso.equivalence : Equivalence IsIso :=
  ⟨IsIso.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Root-preserving isomorphisms preserve local finiteness. -/
theorem IsIso.isLocallyFinite_iff {x y : RootedCountableGraph} (h : x.IsIso y) :
    x.IsLocallyFinite ↔ y.IsLocallyFinite := h.elim fun e ↦ e.toIso.isLocallyFinite_iff

/-- Realize any rooted connected graph on a countable vertex type as a `RootedCountableGraph`. -/
noncomputable def ofCountable {V : Type*} [Countable V] (G : SimpleGraph V) (hconn : G.Connected)
    (v : V) : RootedCountableGraph :=
  ⟨CountableGraph.ofCountable G hconn, CountableGraph.ofCountableIso G hconn v⟩

/-- The canonical `PointedIso` from `(G, v)` to `RootedCountableGraph.ofCountable G hconn v`. -/
noncomputable def ofCountablePointedIso {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) (v : V) :
    PointedIso G v (ofCountable G hconn v).graph (ofCountable G hconn v).root :=
  ⟨CountableGraph.ofCountableIso G hconn, rfl⟩

/-- The closed `r`-ball around `x.root` realized as a `RootedCountableGraph`. -/
noncomputable def closedBall (x : RootedCountableGraph) (r : ℕ) : RootedCountableGraph :=
  ofCountable (x.ballGraph r) (x.graph.connected_closedBallGraph x.root r) (x.ballRoot r)

/-- Canonical `PointedIso` identifying `x.closedBall r` with `(x.ballGraph r, x.ballRoot r)`. -/
noncomputable def closedBallPointedIso (x : RootedCountableGraph) (r : ℕ) :
    PointedIso (x.closedBall r).graph (x.closedBall r).root (x.ballGraph r) (x.ballRoot r) :=
  (ofCountablePointedIso (x.ballGraph r)
    (x.graph.connected_closedBallGraph x.root r) (x.ballRoot r)).symm

/-- Root-preserving isomorphisms induce isomorphisms of closed `r`-balls. -/
theorem IsIso.closedBall {x y : RootedCountableGraph} (h : x.IsIso y) (r : ℕ) :
    (x.closedBall r).IsIso (y.closedBall r) :=
  h.elim fun e ↦
    ⟨(x.closedBallPointedIso r).trans
      ((e.restrictClosedBall r).trans (y.closedBallPointedIso r).symm)⟩

/-- Setoid of `RootedCountableGraph` under root-preserving graph isomorphism. -/
def isoSetoid : Setoid RootedCountableGraph := ⟨IsIso, IsIso.equivalence⟩

theorem isoSetoid_def : isoSetoid = ⟨IsIso, IsIso.equivalence⟩ := rfl

@[simp, grind =] theorem isoSetoid_r_iff {x y : RootedCountableGraph} :
    isoSetoid.r x y ↔ x.IsIso y := Iff.rfl
end RootedCountableGraph

/-- Rooted isomorphism classes of countable connected simple graphs (small carrier in `Type 0`). -/
def RootedCountableClass : Type := Quotient RootedCountableGraph.isoSetoid

namespace RootedCountableClass
/-- Quotient map sending a `RootedCountableGraph` to its rooted isomorphism class. -/
def mk (x : RootedCountableGraph) : RootedCountableClass :=
  Quotient.mk RootedCountableGraph.isoSetoid x

theorem mk_def (x : RootedCountableGraph) :
    mk x = Quotient.mk RootedCountableGraph.isoSetoid x := rfl

theorem mk_eq_iff {x y : RootedCountableGraph} : mk x = mk y ↔ x.IsIso y :=
  Quotient.eq (r := RootedCountableGraph.isoSetoid)

/-- Induction principle for `RootedCountableClass`. -/
theorem ind {p : RootedCountableClass → Prop} (h : ∀ x : RootedCountableGraph, p (mk x))
    (c : RootedCountableClass) : p c := Quotient.ind h c

/-- Lift a rooted-isomorphism-invariant function from `RootedCountableGraph` to
`RootedCountableClass`. -/
def lift {α : Sort*} (f : RootedCountableGraph → α)
    (hf : ∀ x y, x.IsIso y → f x = f y) : RootedCountableClass → α := Quotient.lift f hf

@[simp, grind =] theorem lift_mk {α : Sort*} (f : RootedCountableGraph → α)
    (hf : ∀ x y, x.IsIso y → f x = f y) (x : RootedCountableGraph) :
    lift f hf (mk x) = f x := rfl

/-- Every rooted countable isomorphism class has a representative. -/
theorem exists_rep (c : RootedCountableClass) : ∃ x : RootedCountableGraph, mk x = c :=
  Quotient.exists_rep c

/-- Local finiteness lifted to rooted countable isomorphism classes. -/
def IsLocallyFinite : RootedCountableClass → Prop :=
  lift (fun x ↦ x.IsLocallyFinite) (fun _ _ h ↦ propext h.isLocallyFinite_iff)

@[simp, grind =] theorem isLocallyFinite_mk (x : RootedCountableGraph) :
    (mk x).IsLocallyFinite ↔ x.IsLocallyFinite := Iff.rfl

/-- The rooted isomorphism class of the closed `r`-ball around the root. -/
noncomputable def ballClass (r : ℕ) : RootedCountableClass → RootedCountableClass :=
  lift (fun x ↦ mk (x.closedBall r)) (fun _ _ h ↦ mk_eq_iff.mpr (h.closedBall r))

@[simp, grind =] theorem ballClass_mk (r : ℕ) (x : RootedCountableGraph) :
    ballClass r (mk x) = mk (x.closedBall r) := rfl

/-- Taking the closed `k`-ball of a closed `r`-ball (`k ≤ r`) recovers the closed `k`-ball. -/
theorem ballClass_ballClass (c : RootedCountableClass) {k r : ℕ} (hkr : k ≤ r) :
    ballClass k (ballClass r c) = ballClass k c := by
  refine ind (p := fun c ↦ ballClass k (ballClass r c) = ballClass k c) (fun x ↦ ?_) c
  rw [ballClass_mk, ballClass_mk, ballClass_mk, mk_eq_iff]
  exact ⟨((x.closedBall r).closedBallPointedIso k).trans
    (((x.closedBallPointedIso r).restrictClosedBall k).trans
      ((nestedClosedBallPointedIso x.graph x.root hkr).trans
        (x.closedBallPointedIso k).symm))⟩
end RootedCountableClass

/-! ### Finiteness and Countability of Finite Rooted Isomorphism Classes -/

/-- The set of rooted isomorphism classes of finite connected graphs with at most `M` vertices is
finite. -/
theorem finite_rootedCountableClass_card_le (M : ℕ) :
    {c : RootedCountableClass |
      ∃ x : RootedCountableGraph,
        RootedCountableClass.mk x = c ∧ x.verts.Finite ∧ x.verts.ncard ≤ M}.Finite := by
  let I := Σ n : Fin (M + 1), {G : SimpleGraph (Fin n.val) // G.Connected} × Fin n.val
  have _ : Finite I := by
    have _ : ∀ n : Fin (M + 1), Finite (SimpleGraph (Fin n.val)) := fun n ↦
      Finite.of_injective (fun G : SimpleGraph (Fin n.val) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
    infer_instance
  refine (Set.finite_range fun p : I ↦
    RootedCountableClass.mk
        (RootedCountableGraph.ofCountable p.2.1.val p.2.1.property p.2.2)).subset ?_
  rintro c ⟨x, rfl, hfin, hcard⟩
  let hft : Fintype x.verts := Fintype.ofFinset hfin.toFinset (fun _ ↦ hfin.mem_toFinset)
  have hcard_eq : @Fintype.card x.verts hft = x.verts.ncard :=
    (Fintype.card_ofFinset hfin.toFinset (fun _ ↦ hfin.mem_toFinset)).trans
      (Set.ncard_eq_toFinset_card _ hfin).symm
  let e : x.verts ≃ Fin x.verts.ncard :=
    (@Fintype.equivFin x.verts hft).trans (Equiv.cast (congrArg Fin hcard_eq))
  let G : SimpleGraph (Fin x.verts.ncard) := x.graph.comap e.symm
  let iso : x.graph ≃g G := { toEquiv := e, map_rel_iff' := by intro a b; simp [G, comap_adj] }
  have hGconn : G.Connected :=
    { preconnected := fun a b ↦ by
        simpa [iso] using (x.connected (e.symm a) (e.symm b)).map iso.toHom
      nonempty := ⟨e x.root⟩ }
  refine ⟨⟨⟨x.verts.ncard, Nat.lt_succ_of_le hcard⟩, ⟨G, hGconn⟩, e x.root⟩, ?_⟩
  rw [RootedCountableClass.mk_eq_iff]
  have hpiso : PointedIso x.graph x.root G (e x.root) := ⟨iso, rfl⟩
  exact ⟨(RootedCountableGraph.ofCountablePointedIso G hGconn (e x.root)).symm.trans hpiso.symm⟩

/-- The set of rooted isomorphism classes of all finite connected graphs is countable. -/
theorem countable_finite_rootedCountableClass :
    {c : RootedCountableClass |
      ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.verts.Finite}.Countable := by
  refine (Set.countable_iUnion fun M : ℕ ↦
    (finite_rootedCountableClass_card_le M).countable).mono ?_
  rintro c ⟨x, rfl, hfin⟩
  exact Set.mem_iUnion.mpr ⟨x.verts.ncard, ⟨x, rfl, hfin, le_rfl⟩⟩

end CountableCarriers

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

private def intLineGraph : SimpleGraph ℤ where
  Adj m n := Int.natAbs (m - n) = 1
  symm := ⟨fun _ _ h ↦ by rwa [← Int.natAbs_neg, neg_sub]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

private lemma intLineGraph_connected : intLineGraph.Connected := by
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨0⟩ }
  suffices h : ∀ n : ℕ, ∀ m : ℤ, intLineGraph.Reachable m (m + n) by
    rcases le_total a b with hab | hba
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
      exact (show b = a + n by omega) ▸ h n a
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hba)
      exact (show a = b + n by omega) ▸ (h n b).symm
  intro n; induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m; refine (ih m).trans (Adj.reachable ?_)
    change Int.natAbs ((m + n) - (m + (n + 1 : ℕ))) = 1
    rw [show (m + n : ℤ) - (m + (n + 1 : ℕ)) = -1 by push_cast; ring]; rfl

/-- Positive `[Nontrivial]` infinite witness: the bi-infinite line graph on `ℤ` is connected,
locally finite, and admits a `PointedIso` between distinct roots `0` and `1`, inducing equal
`RootedCountableClass`es. -/
theorem exists_pointedIso_nontrivial_infinite :
    ∃ (G : SimpleGraph ℤ) (hconn : G.Connected) (v w : ℤ),
      G.IsLocallyFinite ∧ v ≠ w ∧ IsPointedIso G v G w ∧
        RootedCountableClass.mk (RootedCountableGraph.ofCountable G hconn v) =
          RootedCountableClass.mk (RootedCountableGraph.ofCountable G hconn w) := by
  have hlf : intLineGraph.IsLocallyFinite := fun m ↦
    ((Set.finite_singleton (m - 1)).insert (m + 1)).subset fun n hn ↦ by
      rcases Int.natAbs_eq_iff.mp hn with h | h
      · right; change n = m - 1; omega
      · left; omega
  have hshift : PointedIso intLineGraph 0 intLineGraph 1 :=
    ⟨{ toEquiv := Equiv.addRight (1 : ℤ)
       map_rel_iff' := fun {a b} ↦ by
         change Int.natAbs ((a + 1) - (b + 1)) = 1 ↔ Int.natAbs (a - b) = 1
         simp [add_sub_add_right_eq_sub] }, by simp⟩
  refine ⟨intLineGraph, intLineGraph_connected, 0, 1, hlf, zero_ne_one, ⟨hshift⟩, ?_⟩
  rw [RootedCountableClass.mk_eq_iff]
  exact ⟨(RootedCountableGraph.ofCountablePointedIso _ intLineGraph_connected 0).symm.trans
    (hshift.trans (RootedCountableGraph.ofCountablePointedIso _ intLineGraph_connected 1))⟩

/-- Negative `[Nontrivial]` witness: on the 3-vertex path graph on `Fin 3`, the endpoint `0` and
the middle vertex `1` are not pointed-isomorphic and represent distinct `RootedCountableClass`es. -/
theorem exists_not_pointedIso_nontrivial :
    ∃ (G : SimpleGraph (Fin 3)) (hconn : G.Connected) (v w : Fin 3),
      G.IsLocallyFinite ∧ ¬ IsPointedIso G v G w ∧
        RootedCountableClass.mk (RootedCountableGraph.ofCountable G hconn v) ≠
          RootedCountableClass.mk (RootedCountableGraph.ofCountable G hconn w) := by
  let P3 : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ a.val + 1 = b.val ∨ b.val + 1 = a.val
      symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ by omega⟩ }
  have hconn : P3.Connected := by
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨0⟩ }
    have h01 : P3.Adj 0 1 := Or.inl rfl; have h12 : P3.Adj 1 2 := Or.inl rfl
    have h0 : ∀ x : Fin 3, P3.Reachable 0 x := fun x ↦ by
      fin_cases x; exacts [Reachable.refl 0, h01.reachable, h01.reachable.trans h12.reachable]
    exact (h0 a).symm.trans (h0 b)
  have hnot : ¬ IsPointedIso P3 0 P3 1 := by
    rintro ⟨e⟩
    have ha : P3.Adj 0 (e.symm 0) := by
      rw [← e.map_adj_iff, e.map_root, e.apply_symm_apply]; exact Or.inr rfl
    have hb : P3.Adj 0 (e.symm 2) := by
      rw [← e.map_adj_iff, e.map_root, e.apply_symm_apply]; exact Or.inl rfl
    exact absurd (e.symm.toIso.injective ((Fin.ext (by rcases ha with h | h <;> omega) :
      e.symm 0 = 1).trans (Fin.ext (by rcases hb with h | h <;> omega) : e.symm 2 = 1).symm))
      (by decide)
  refine ⟨P3, hconn, 0, 1, IsLocallyFinite.of_finite P3, hnot, fun heq ↦ hnot ?_⟩
  rw [RootedCountableClass.mk_eq_iff] at heq
  exact heq.elim fun e ↦ ⟨(RootedCountableGraph.ofCountablePointedIso P3 hconn 0).trans
    (e.trans (RootedCountableGraph.ofCountablePointedIso P3 hconn 1).symm)⟩

/-- Negative witness for local finiteness: the complete graph `⊤ : SimpleGraph ℕ` is connected
but not locally finite. -/
theorem not_isLocallyFinite_top_nat :
    (⊤ : SimpleGraph ℕ).Connected ∧ ¬ (⊤ : SimpleGraph ℕ).IsLocallyFinite := by
  refine ⟨⟨fun a b ↦ by
    by_cases hab : a = b
    · exact hab ▸ Reachable.refl a
    · exact (show (⊤ : SimpleGraph ℕ).Adj a b from hab).reachable⟩, fun h ↦ ?_⟩
  have : (Set.univ : Set ℕ) = insert 0 ((⊤ : SimpleGraph ℕ).neighborSet 0) := by
    ext n; simp [eq_or_ne]
  exact Set.infinite_univ (this ▸ (h 0).insert 0)

end Witnesses
end SimpleGraph
