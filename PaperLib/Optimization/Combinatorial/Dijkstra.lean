module

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Induced Vertex Subquivers and Dijkstra's Shortest-Path Algorithm

Induced subquivers `Quiver.SubquiverVerts S` on finite vertex subsets `S : Finset V`, walk
lifting `Quiver.Path.ofSubquiver` and first-exit decompositions, the Dijkstra loop invariant
`Quiver.IsDijkstraInvariant` for nonnegative arc weights over linearly ordered commutative
monoids `K`, tie-breaking-independent greedy extraction and relaxation preservation, algorithmic
iteration `Quiver.dijkstraRun` and `Quiver.dijkstraDist` with convergence to
`Quiver.shortestPathDist` and `Quiver.bellmanFordDist`, early-stop and monotone settlement
properties, feasible potential extraction on reachable subquivers and full finite quivers, and
nontrivial `Fin 4` separation and nonnegativity-sharpness witnesses.

## Main declarations
- `Quiver.SubquiverVerts`, `Quiver.SubquiverVerts.equivSubtype`,
  `Quiver.instQuiverSubquiverVerts`, `Quiver.instFintypeSubquiverVertsHom`,
  `Quiver.SubquiverVerts.incl`, `Quiver.SubquiverVerts.restrictWeight`,
  `Quiver.Path.ofSubquiver`, `Quiver.Path.forall_mem_or_exists_exit`,
  `Quiver.IsConservativeWeight.shortestPathDist_le_subquiverVerts`.
- `Quiver.IsDijkstraInvariant`, `Quiver.dijkstraInit`, `Quiver.isDijkstraInvariant_init`,
  `Quiver.IsDijkstraInvariant.le_addWeight_of_min`,
  `Quiver.IsDijkstraInvariant.settled_eq_shortestPathDist`,
  `Quiver.IsDijkstraInvariant.subquiverDist_eq_of_mem`,
  `Quiver.dijkstraEdgeCost`, `Quiver.dijkstraRelax`,
  `Quiver.IsDijkstraInvariant.step_of_min`.
- `Quiver.dijkstraExtract`, `Quiver.dijkstraStep`, `Quiver.dijkstraRun`,
  `Quiver.dijkstraDist`, `Quiver.dijkstraDist_eq_shortestPathDist`,
  `Quiver.dijkstraDist_eq_bellmanFordDist`, `Quiver.dijkstraRun_dist_eq_of_mem`,
  `Quiver.dijkstraExtractAt`, `Quiver.dijkstraExtractAt_shortestPathDist_mono`.
- `Quiver.dijkstraReachable`, `Quiver.dijkstraSubquiverPotential`,
  `Quiver.isFeasiblePotential_dijkstraSubquiverPotential`, `Quiver.dijkstraPotential`,
  `Quiver.isFeasiblePotential_dijkstraPotential`.
- `Quiver.finFourDijkstraQuiver`, `Quiver.finFourDijkstraCost`,
  `Quiver.dijkstraDist_finFourDijkstra`, `Quiver.exists_nontrivial_isDijkstraInvariant_separation`,
  `Quiver.finFourNegArcQuiver`, `Quiver.finFourNegArcCost`,
  `Quiver.finFourNegArc_dijkstra_sharpness`.

## References

* Michele Bucelli, Francesco Regazzoni, Luca Dede', Alfio Quarteroni, *Robust radial basis
  function interpolation based on geodesic distance for the numerical coupling of multiphysics
  problems*, arXiv:2403.03665 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Quiver

universe u v'

/-! ### Induced subquivers on finite vertex subsets and walk restriction -/

section SubquiverVerts

/-- Vertex wrapper for the full induced subquiver on a finite vertex set `S : Finset V`. -/
@[ext]
structure SubquiverVerts {V : Type u} (S : Finset V) : Type u where
  /-- Underlying ambient vertex in `V`. -/
  val : V
  /-- Membership proof in `S`. -/
  mem : val ∈ S

section Carrier
variable {V : Type u} {S : Finset V}

/-- Canonical equivalence between `SubquiverVerts S` and the subtype `{v : V // v ∈ S}`. -/
def SubquiverVerts.equivSubtype (S : Finset V) : SubquiverVerts S ≃ {v : V // v ∈ S} where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `Quiver.SubquiverVerts.equivSubtype`. -/
lemma SubquiverVerts.equivSubtype_def (S : Finset V) :
    SubquiverVerts.equivSubtype S =
      ⟨fun x ↦ ⟨x.val, x.mem⟩, fun x ↦ ⟨x.val, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward evaluation of `Quiver.SubquiverVerts.equivSubtype`. -/
@[simp, grind =] lemma SubquiverVerts.equivSubtype_apply (x : SubquiverVerts S) :
    SubquiverVerts.equivSubtype S x = ⟨x.val, x.mem⟩ := rfl

/-- Inverse evaluation of `Quiver.SubquiverVerts.equivSubtype`. -/
@[simp, grind =] lemma SubquiverVerts.equivSubtype_symm_apply (x : {v : V // v ∈ S}) :
    (SubquiverVerts.equivSubtype S).symm x = ⟨x.val, x.property⟩ := rfl

/-- Decidable equality on `SubquiverVerts S` inherited from `V`. -/
instance instDecidableEqSubquiverVerts [DecidableEq V] : DecidableEq (SubquiverVerts S) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) SubquiverVerts.ext_iff.symm

/-- Canonical `Fintype` structure on `SubquiverVerts S` from the finset `S`. -/
instance instFintypeSubquiverVerts : Fintype (SubquiverVerts S) :=
  Fintype.ofEquiv {v : V // v ∈ S} (SubquiverVerts.equivSubtype S).symm

/-- Cardinality of `SubquiverVerts S` equals `S.card`. -/
@[simp] theorem card_subquiverVerts : Fintype.card (SubquiverVerts S) = S.card := by
  rw [Fintype.card_congr (SubquiverVerts.equivSubtype S), Fintype.card_coe]
end Carrier

section QuiverStructure
variable {V : Type u} [Quiver.{v'} V]

/-- Full induced quiver structure on `SubquiverVerts S`, inheriting arrows `x.val ⟶ y.val`. -/
@[reducible] instance instQuiverSubquiverVerts {S : Finset V} :
    Quiver.{v'} (SubquiverVerts S) where
  Hom x y := x.val ⟶ y.val

/-- Finite hom-set instance on `SubquiverVerts S` inherited from the ambient quiver. -/
instance instFintypeSubquiverVertsHom [∀ a b : V, Fintype (a ⟶ b)]
    {S : Finset V} (x y : SubquiverVerts S) : Fintype (x ⟶ y) :=
  inferInstanceAs (Fintype (x.val ⟶ y.val))

/-- Package an ambient arrow `e : u ⟶ v` between members of `S` as an arrow in
`SubquiverVerts S`. -/
def SubquiverVerts.ofHom {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (e : u ⟶ v) :
    (⟨u, hu⟩ : SubquiverVerts S) ⟶ ⟨v, hv⟩ := e

/-- Definitional formula for `Quiver.SubquiverVerts.ofHom`. -/
lemma SubquiverVerts.ofHom_def {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (e : u ⟶ v) :
    (SubquiverVerts.ofHom hu hv e : u ⟶ v) = e := rfl

/-- Canonical inclusion prefunctor from `SubquiverVerts S` into `V`. -/
def SubquiverVerts.incl (S : Finset V) : SubquiverVerts S ⥤q V where
  obj x := x.val
  map e := e

/-- Definitional formula for `Quiver.SubquiverVerts.incl`. -/
lemma SubquiverVerts.incl_def (S : Finset V) :
    SubquiverVerts.incl S = ⟨SubquiverVerts.val, fun e ↦ e⟩ := rfl

/-- Object action of `Quiver.SubquiverVerts.incl`. -/
@[simp, grind =] lemma SubquiverVerts.incl_obj (S : Finset V) (x : SubquiverVerts S) :
    (SubquiverVerts.incl S).obj x = x.val := rfl

/-- Arrow action of `Quiver.SubquiverVerts.incl`. -/
@[simp, grind =] lemma SubquiverVerts.incl_map (S : Finset V) {x y : SubquiverVerts S}
    (e : x ⟶ y) : (SubquiverVerts.incl S).map e = e := rfl

/-- `SubquiverVerts.incl S` is injective on vertices. -/
theorem SubquiverVerts.incl_obj_injective (S : Finset V) :
    Function.Injective (SubquiverVerts.incl S).obj := fun _ _ h ↦ SubquiverVerts.ext h

/-- `SubquiverVerts.incl S` is injective on arrows between fixed endpoints. -/
theorem SubquiverVerts.incl_map_injective (S : Finset V) {x y : SubquiverVerts S} :
    Function.Injective (fun e : x ⟶ y ↦ (SubquiverVerts.incl S).map e) := fun _ _ h ↦ h

/-- Restriction of ambient arc weights `c` to the induced subquiver `SubquiverVerts S`. -/
def SubquiverVerts.restrictWeight {K : Type*} (S : Finset V)
    (c : ∀ {u v : V}, (u ⟶ v) → K) {x y : SubquiverVerts S} (e : x ⟶ y) : K :=
  c ((SubquiverVerts.incl S).map e)

/-- Definitional formula for `Quiver.SubquiverVerts.restrictWeight`. -/
lemma SubquiverVerts.restrictWeight_def {K : Type*} (S : Finset V)
    (c : ∀ {u v : V}, (u ⟶ v) → K) {x y : SubquiverVerts S} (e : x ⟶ y) :
    SubquiverVerts.restrictWeight S c e = c ((SubquiverVerts.incl S).map e) := rfl

/-- Pointwise evaluation of `Quiver.SubquiverVerts.restrictWeight`. -/
@[simp, grind =] lemma SubquiverVerts.restrictWeight_apply {K : Type*} (S : Finset V)
    (c : ∀ {u v : V}, (u ⟶ v) → K) {x y : SubquiverVerts S} (e : x ⟶ y) :
    SubquiverVerts.restrictWeight S c e = c ((SubquiverVerts.incl S).map e) := rfl

/-- Nonnegativity of arc weights restricts to `SubquiverVerts S`. -/
theorem SubquiverVerts.restrictWeight_nonneg {K : Type*} [Zero K] [LE K] (S : Finset V)
    {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e)
    {x y : SubquiverVerts S} (e : x ⟶ y) : 0 ≤ SubquiverVerts.restrictWeight S c e :=
  hc ((SubquiverVerts.incl S).map e)

/-- Conservativity of arc weights restricts to `SubquiverVerts S`. -/
theorem IsConservativeWeight.subquiverVerts {K : Type*} [AddMonoid K] [LE K] (S : Finset V)
    {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : IsConservativeWeight c) :
    IsConservativeWeight (SubquiverVerts.restrictWeight S c) :=
  hc.comp_prefunctor (SubquiverVerts.incl S)

/-- Restricting a feasible potential on `V` gives a feasible potential on `SubquiverVerts S`. -/
theorem IsFeasiblePotential.subquiverVerts {K : Type*} [Sub K] [LE K] (S : Finset V)
    {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K} (hπ : IsFeasiblePotential c π) :
    IsFeasiblePotential (SubquiverVerts.restrictWeight S c)
      (π ∘ (SubquiverVerts.incl S).obj) :=
  hπ.comp_prefunctor (SubquiverVerts.incl S)

/-- Every vertex visited by the inclusion image of a subquiver walk `q` belongs to `S`. -/
theorem SubquiverVerts.mem_of_mem_vertices_mapPath_incl {S : Finset V} {x y : SubquiverVerts S}
    (q : Path x y) {w : V} (hw : w ∈ ((SubquiverVerts.incl S).mapPath q).vertices) :
    w ∈ S := by
  induction q with
  | nil =>
    simp only [Prefunctor.mapPath_nil, Path.vertices_nil, List.mem_singleton] at hw
    exact hw ▸ x.mem
  | cons _ _ ih =>
    rw [Prefunctor.mapPath_cons, Path.mem_vertices_cons] at hw
    rcases hw with hw | rfl
    · exact ih hw
    · exact SubquiverVerts.mem _

/-- Lift an ambient walk `p : Path s v` whose vertices all lie in `S` to a walk in
`SubquiverVerts S`. -/
def Path.ofSubquiver {S : Finset V} {s : V} :
    ∀ {v : V} (p : Path s v) (hp : ∀ w ∈ p.vertices, w ∈ S)
      (hs : s ∈ S := hp s (Path.start_mem_vertices p))
      (hv : v ∈ S := hp v (Path.end_mem_vertices p)),
      Path (⟨s, hs⟩ : SubquiverVerts S) ⟨v, hv⟩
  | _, .nil, _, _, _ => Path.nil
  | _, .cons p' e, hp, hs, hv =>
    let hp' : ∀ w ∈ p'.vertices, w ∈ S :=
      fun w hw ↦ hp w ((Path.mem_vertices_cons p' e).mpr (Or.inl hw))
    let hu : _ ∈ S := hp' _ (Path.end_mem_vertices p')
    (Path.ofSubquiver p' hp' hs hu).cons (SubquiverVerts.ofHom hu hv e)

/-- Inclusion of `Path.ofSubquiver p hp` recovers `p` identically. -/
@[simp] theorem incl_mapPath_ofSubquiver {S : Finset V} {s v : V} (p : Path s v)
    (hp : ∀ w ∈ p.vertices, w ∈ S) (hs : s ∈ S) (hv : v ∈ S) :
    (SubquiverVerts.incl S).mapPath (Path.ofSubquiver p hp hs hv) = p := by
  induction p with
  | nil => rfl
  | cons p' e ih =>
    simp only [Path.ofSubquiver]
    rw [Prefunctor.mapPath_cons, SubquiverVerts.incl_map,
      ih (fun w hw ↦ hp w ((Path.mem_vertices_cons p' e).mpr (Or.inl hw))) _]
    rfl

/-- `Path.ofSubquiver` preserves walk length. -/
@[simp] theorem length_ofSubquiver {S : Finset V} {s v : V} (p : Path s v)
    (hp : ∀ w ∈ p.vertices, w ∈ S) (hs : s ∈ S) (hv : v ∈ S) :
    (Path.ofSubquiver p hp hs hv).length = p.length := by
  induction p with
  | nil => rfl
  | cons p' e ih =>
    simp only [Path.ofSubquiver, Path.length_cons]
    rw [ih (fun w hw ↦ hp w ((Path.mem_vertices_cons p' e).mpr (Or.inl hw))) _]

/-- `Path.ofSubquiver` preserves additive walk weights under `SubquiverVerts.restrictWeight`. -/
@[simp] theorem addWeight_ofSubquiver {K : Type*} [AddMonoid K] {S : Finset V}
    (c : ∀ {u v : V}, (u ⟶ v) → K) {s v : V} (p : Path s v)
    (hp : ∀ w ∈ p.vertices, w ∈ S) (hs : s ∈ S) (hv : v ∈ S) :
    (Path.ofSubquiver p hp hs hv).addWeight (SubquiverVerts.restrictWeight S c) =
      p.addWeight c := by
  have hwt : ((SubquiverVerts.incl S).mapPath (Path.ofSubquiver p hp hs hv)).addWeight c =
      (Path.ofSubquiver p hp hs hv).addWeight (SubquiverVerts.restrictWeight S c) :=
    Prefunctor.addWeight_mapPath (SubquiverVerts.incl S) c (Path.ofSubquiver p hp hs hv)
  rw [← hwt, incl_mapPath_ofSubquiver]
  rfl

/-- Lifting the inclusion image of a subquiver walk `q` recovers `q`. -/
theorem ofSubquiver_incl_mapPath {S : Finset V} {x y : SubquiverVerts S} (q : Path x y) :
    Path.ofSubquiver ((SubquiverVerts.incl S).mapPath q)
      (fun _ hw ↦ SubquiverVerts.mem_of_mem_vertices_mapPath_incl q hw) x.mem y.mem = q := by
  induction q with
  | nil => rfl
  | cons q' e ih =>
    simp only [Prefunctor.mapPath_cons, Path.ofSubquiver]
    congr 1

/-- Reachability in `SubquiverVerts S` is equivalent to the existence of an ambient walk with
all vertices in `S`. -/
theorem nonempty_path_subquiverVerts_iff {S : Finset V} {x y : SubquiverVerts S} :
    Nonempty (Path x y) ↔ ∃ p : Path x.val y.val, ∀ w ∈ p.vertices, w ∈ S :=
  ⟨fun ⟨q⟩ ↦ ⟨(SubquiverVerts.incl S).mapPath q,
      fun _ hw ↦ SubquiverVerts.mem_of_mem_vertices_mapPath_incl q hw⟩,
   fun ⟨p, hp⟩ ↦ ⟨Path.ofSubquiver p hp x.mem y.mem⟩⟩

/-- **First-exit decomposition**: any walk `p : Path s v` starting in `s ∈ S` either stays
entirely in `S` or factors through a first arc `e : u ⟶ w` exiting `S` (`u ∈ S`, `w ∉ S`) after
a prefix `p₁` inside `S`. -/
theorem Path.forall_mem_or_exists_exit {S : Finset V} {s v : V} (hs : s ∈ S) (p : Path s v) :
    (∀ w ∈ p.vertices, w ∈ S) ∨
      ∃ (u w : V) (p₁ : Path s u) (e : u ⟶ w) (p₂ : Path w v),
        u ∈ S ∧ w ∉ S ∧ (∀ z ∈ p₁.vertices, z ∈ S) ∧ p = (p₁.cons e).comp p₂ := by
  induction p with
  | nil =>
    left; intro w hw
    simp only [Path.vertices_nil, List.mem_singleton] at hw
    exact hw ▸ hs
  | @cons u v' p' e ih =>
    rcases ih with hp' | ⟨u₁, w₁, p₁, e₁, p₂, hu₁, hw₁, hp₁, hsplit⟩
    · by_cases hv' : v' ∈ S
      · left; intro z hz
        rw [Path.mem_vertices_cons] at hz
        rcases hz with hz | rfl
        · exact hp' z hz
        · exact hv'
      · right
        exact ⟨u, v', p', e, Path.nil, hp' u (Path.end_mem_vertices p'), hv', hp', rfl⟩
    · right
      exact ⟨u₁, w₁, p₁, e₁, p₂.cons e, hu₁, hw₁, hp₁, by rw [hsplit, Path.comp_cons]⟩

/-- Under conservative arc weights on a finite quiver, ambient shortest-path distances never
exceed distances restricted to `SubquiverVerts S`. -/
theorem IsConservativeWeight.shortestPathDist_le_subquiverVerts [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : IsConservativeWeight c)
    (S : Finset V) (x y : SubquiverVerts S) :
    shortestPathDist c x.val y.val ≤
      shortestPathDist (SubquiverVerts.restrictWeight S c) x y := by
  by_cases hreach : Nonempty (Path x y)
  · have hcrestr : IsConservativeWeight (SubquiverVerts.restrictWeight S c) := hc.subquiverVerts S
    obtain ⟨q, -, -, hq_eq⟩ := hcrestr.exists_lt_card_addWeight_eq_shortestPathDist hreach
    have hwt : ((SubquiverVerts.incl S).mapPath q).addWeight c =
        q.addWeight (SubquiverVerts.restrictWeight S c) :=
      Prefunctor.addWeight_mapPath (SubquiverVerts.incl S) c q
    rw [← hq_eq, ← hwt]
    exact hc.shortestPathDist_le_addWeight ((SubquiverVerts.incl S).mapPath q)
  · rw [(hc.subquiverVerts S).shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hreach)]
    exact le_top

/-- On the full finset `S = Finset.univ`, `SubquiverVerts` shortest-path distances coincide with
ambient `shortestPathDist`. -/
theorem IsConservativeWeight.shortestPathDist_subquiverVerts_univ [Fintype V]
    [∀ u v : V, Finite (u ⟶ v)] {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : IsConservativeWeight c)
    (x y : SubquiverVerts (Finset.univ : Finset V)) :
    shortestPathDist (SubquiverVerts.restrictWeight (Finset.univ : Finset V) c) x y =
      shortestPathDist c x.val y.val := by
  refine le_antisymm ?_ (hc.shortestPathDist_le_subquiverVerts Finset.univ x y)
  by_cases hreach : Nonempty (Path x.val y.val)
  · obtain ⟨p, -, -, hp_eq⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
    let q : Path x y := Path.ofSubquiver p (fun w _ ↦ Finset.mem_univ w) x.mem y.mem
    have hq_wt : ((q.addWeight (SubquiverVerts.restrictWeight Finset.univ c) : K) : WithTop K) =
        shortestPathDist c x.val y.val := by
      rw [addWeight_ofSubquiver, hp_eq]
    exact hq_wt ▸ (hc.subquiverVerts Finset.univ).shortestPathDist_le_addWeight q
  · rw [hc.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hreach)]
    exact le_top
end QuiverStructure
end SubquiverVerts

/-! ### Dijkstra loop invariant, greedy choice, and edge relaxation -/

section Invariant

section Init
variable {V : Type*} {K : Type*} [Zero K]

/-- Initial Dijkstra distance map from `s : V`: `0` at `s` and `⊤` elsewhere. -/
def dijkstraInit [DecidableEq V] (s v : V) : WithTop K :=
  if v = s then 0 else ⊤

/-- Definitional formula for `Quiver.dijkstraInit`. -/
lemma dijkstraInit_def [DecidableEq V] (s v : V) :
    dijkstraInit (K := K) s v = if v = s then 0 else ⊤ := rfl

/-- At the source `s`, `dijkstraInit s s = 0`. -/
@[simp, grind =] lemma dijkstraInit_self [DecidableEq V] (s : V) :
    dijkstraInit (K := K) s s = 0 := ite_eq_left rfl

/-- Off the source (`v ≠ s`), `dijkstraInit s v = ⊤`. -/
@[simp, grind =] lemma dijkstraInit_of_ne [DecidableEq V] {s v : V} (h : v ≠ s) :
    dijkstraInit (K := K) s v = ⊤ := ite_eq_right h
end Init

section Predicate
variable {V : Type*} [Quiver V] {K : Type*} [AddMonoid K] [LinearOrder K]

/-- Dijkstra loop invariant on settled vertex set `S : Finset V` and tentative distance estimates
`d : V → WithTop K` from source `s : V`:
- `d s ≤ 0`;
- every finite label `d v ≠ ⊤` is realized by an `s`–`v` walk whose proper prefix stays in `S`;
- every settled label `d u` (`u ∈ S`) lower-bounds every `s`–`u` walk weight;
- every arc leaving `S` is relaxed (`d v ≤ d u + c e`);
- settled labels never exceed unsettled labels (`∀ u ∈ S, ∀ v ∉ S, d u ≤ d v`). -/
class IsDijkstraInvariant (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (S : Finset V)
    (d : V → WithTop K) : Prop where
  /-- Source distance estimate is at most `0`. -/
  source_le_zero : d s ≤ 0
  /-- Every finite distance label is realized by a walk with all non-terminal vertices in `S`. -/
  exists_path_of_ne_top : ∀ v : V, d v ≠ ⊤ →
    ∃ p : Path s v, (∀ w ∈ p.vertices.dropLast, w ∈ S) ∧
      ((p.addWeight c : K) : WithTop K) = d v
  /-- Every settled vertex lower-bounds the weight of all walks from `s`. -/
  settled_le_addWeight : ∀ u ∈ S, ∀ p : Path s u,
    d u ≤ ((p.addWeight c : K) : WithTop K)
  /-- All arcs out of `S` satisfy the relaxation inequality. -/
  relaxed : ∀ u ∈ S, ∀ ⦃v : V⦄ (e : u ⟶ v), d v ≤ d u + (c e : WithTop K)
  /-- Monotone settlement frontier: settled distances never exceed unsettled distances. -/
  settled_le_unsettled : ∀ u ∈ S, ∀ v ∉ S, d u ≤ d v

/-- Expanded equivalence for `Quiver.IsDijkstraInvariant`. -/
theorem isDijkstraInvariant_iff {c : ∀ {u v : V}, (u ⟶ v) → K} {s : V} {S : Finset V}
    {d : V → WithTop K} :
    IsDijkstraInvariant c s S d ↔
      d s ≤ 0 ∧
      (∀ v : V, d v ≠ ⊤ →
        ∃ p : Path s v, (∀ w ∈ p.vertices.dropLast, w ∈ S) ∧
          ((p.addWeight c : K) : WithTop K) = d v) ∧
      (∀ u ∈ S, ∀ p : Path s u, d u ≤ ((p.addWeight c : K) : WithTop K)) ∧
      (∀ u ∈ S, ∀ ⦃v : V⦄ (e : u ⟶ v), d v ≤ d u + (c e : WithTop K)) ∧
      (∀ u ∈ S, ∀ v ∉ S, d u ≤ d v) :=
  ⟨fun h ↦ ⟨h.source_le_zero, h.exists_path_of_ne_top, h.settled_le_addWeight, h.relaxed,
      h.settled_le_unsettled⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- The initial state `(∅, dijkstraInit s)` satisfies `IsDijkstraInvariant`. -/
theorem isDijkstraInvariant_init [DecidableEq V] (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) :
    IsDijkstraInvariant c s ∅ (dijkstraInit s) := by
  refine ⟨by simp, fun v hv ↦ ?_, fun u hu ↦ by simp at hu,
    fun u hu ↦ by simp at hu, fun u hu ↦ by simp at hu⟩
  by_cases hvs : v = s
  · subst hvs; exact ⟨Path.nil, by simp, by simp⟩
  · exact absurd (dijkstraInit_of_ne hvs) hv

/-- Under `IsDijkstraInvariant`, whenever `S` is nonempty the source `s` is already settled. -/
theorem IsDijkstraInvariant.mem_of_nonempty {c : ∀ {u v : V}, (u ⟶ v) → K} {s : V}
    {S : Finset V} {d : V → WithTop K} (h : IsDijkstraInvariant c s S d) (hne : S.Nonempty) :
    s ∈ S := by
  by_contra hs
  obtain ⟨u, hu⟩ := hne
  have hdu : d u ≤ d s := h.settled_le_unsettled u hu s hs
  have hdu_lt : d u < ⊤ := (hdu.trans h.source_le_zero).trans_lt (WithTop.coe_lt_top (0 : K))
  obtain ⟨p, hp_sub, -⟩ := h.exists_path_of_ne_top u hdu_lt.ne
  cases p with
  | nil => exact hs hu
  | cons p' e =>
    have hs_mem : s ∈ (p'.cons e).vertices.dropLast := by
      simp only [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
      exact Path.start_mem_vertices p'
    exact hs (hp_sub s hs_mem)

/-- Any settled finite distance label `d u` (`u ∈ S`) is realized by a walk staying entirely
within `SubquiverVerts S`. -/
theorem IsDijkstraInvariant.exists_subquiver_path_of_mem {c : ∀ {u v : V}, (u ⟶ v) → K} {s : V}
    {S : Finset V} {d : V → WithTop K} (h : IsDijkstraInvariant c s S d) {u : V} (hu : u ∈ S)
    (hs : s ∈ S) (hdu : d u ≠ ⊤) :
    ∃ q : Path (⟨s, hs⟩ : SubquiverVerts S) ⟨u, hu⟩,
      ((q.addWeight (SubquiverVerts.restrictWeight S c) : K) : WithTop K) = d u := by
  obtain ⟨p, hp_drop, hp_eq⟩ := h.exists_path_of_ne_top u hdu
  have hp_all : ∀ w ∈ p.vertices, w ∈ S := by
    intro w hw
    rw [← Path.dropLast_append_end_eq p, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hp_drop w hw
    · exact hu
  refine ⟨Path.ofSubquiver p hp_all hs hu, ?_⟩
  rw [addWeight_ofSubquiver, hp_eq]
end Predicate

section OrderedMonoid
variable {V : Type*} [Quiver V] {K : Type*} [AddCommMonoid K] [LinearOrder K]
variable [IsOrderedAddMonoid K]

/-- Under nonnegative arc weights and `IsDijkstraInvariant`, `d s = 0`. -/
theorem IsDijkstraInvariant.source_eq_zero {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) : d s = 0 := by
  refine le_antisymm h.source_le_zero ?_
  by_cases htop : d s = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, -, hp_eq⟩ := h.exists_path_of_ne_top s htop
    rw [← hp_eq]
    exact WithTop.coe_nonneg.mpr (p.addWeight_nonneg hc)

/-- **Greedy extraction walk lower bound**: if `ustar ∉ S` minimizes `d` over unsettled vertices
and arc weights are nonnegative, then `d ustar ≤ p.addWeight c` for every walk `p : Path s ustar`.
Requires no finiteness hypotheses on `V` or arrows. -/
theorem IsDijkstraInvariant.le_addWeight_of_min {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) {ustar : V} (hustar : ustar ∉ S)
    (hmin : ∀ v ∉ S, d ustar ≤ d v) (p : Path s ustar) :
    d ustar ≤ ((p.addWeight c : K) : WithTop K) := by
  by_cases hs : s ∈ S
  · have hnot : ¬ ∀ w ∈ p.vertices, w ∈ S :=
      fun hall ↦ hustar (hall ustar (Path.end_mem_vertices p))
    rcases (Path.forall_mem_or_exists_exit hs p).resolve_left hnot with
      ⟨x, y, p₁, e, p₂, hx, hy, -, hp_eq⟩
    calc d ustar ≤ d y := hmin y hy
      _ ≤ d x + (c e : WithTop K) := h.relaxed x hx e
      _ ≤ ((p₁.addWeight c : K) : WithTop K) + (c e : WithTop K) :=
        add_le_add_left (h.settled_le_addWeight x hx p₁) (c e : WithTop K)
      _ ≤ ((p₁.addWeight c + c e + p₂.addWeight c : K) : WithTop K) := by
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        exact le_add_of_nonneg_right (p₂.addWeight_nonneg hc)
      _ = ((p.addWeight c : K) : WithTop K) := by
        rw [hp_eq, Path.addWeight_comp, Path.addWeight_cons]
  · calc d ustar ≤ d s := hmin s hs
      _ ≤ 0 := h.source_le_zero
      _ ≤ ((p.addWeight c : K) : WithTop K) := WithTop.coe_nonneg.mpr (p.addWeight_nonneg hc)

section FiniteQuiver
variable [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- Under `IsDijkstraInvariant` and nonnegative weights on a finite quiver, every settled vertex
`u ∈ S` already holds its exact shortest-path distance `d u = shortestPathDist c s u`. -/
theorem IsDijkstraInvariant.settled_eq_shortestPathDist {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) {u : V} (hu : u ∈ S) :
    d u = shortestPathDist c s u := by
  have hcons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  refine le_antisymm (hcons.le_shortestPathDist_iff.mpr (h.settled_le_addWeight u hu)) ?_
  by_cases htop : d u = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, -, hp_eq⟩ := h.exists_path_of_ne_top u htop
    rw [← hp_eq]
    exact hcons.shortestPathDist_le_addWeight p

/-- Under `IsDijkstraInvariant` and nonnegative weights on a finite quiver, any unsettled
minimizer `ustar ∉ S` already attains `d ustar = shortestPathDist c s ustar`. -/
theorem IsDijkstraInvariant.eq_shortestPathDist_of_min {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) {ustar : V} (hustar : ustar ∉ S)
    (hmin : ∀ v ∉ S, d ustar ≤ d v) :
    d ustar = shortestPathDist c s ustar := by
  have hcons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  refine le_antisymm (hcons.le_shortestPathDist_iff.mpr (h.le_addWeight_of_min hc hustar hmin)) ?_
  by_cases htop : d ustar = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, -, hp_eq⟩ := h.exists_path_of_ne_top ustar htop
    rw [← hp_eq]
    exact hcons.shortestPathDist_le_addWeight p

/-- For every settled vertex `u ∈ S`, the restricted shortest-path distance inside
`SubquiverVerts S` equals both `d u` and the ambient `shortestPathDist c s u`. -/
theorem IsDijkstraInvariant.subquiverDist_eq_of_mem {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) {u : V} (hu : u ∈ S) :
    have hs : s ∈ S := h.mem_of_nonempty ⟨u, hu⟩
    shortestPathDist (SubquiverVerts.restrictWeight S c)
      (⟨s, hs⟩ : SubquiverVerts S) ⟨u, hu⟩ = d u ∧
    shortestPathDist (SubquiverVerts.restrictWeight S c)
      (⟨s, hs⟩ : SubquiverVerts S) ⟨u, hu⟩ = shortestPathDist c s u := by
  have hs : s ∈ S := h.mem_of_nonempty ⟨u, hu⟩
  have hcons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  have hcrestr : IsConservativeWeight (SubquiverVerts.restrictWeight S c) := hcons.subquiverVerts S
  have hge : shortestPathDist c s u ≤
      shortestPathDist (SubquiverVerts.restrictWeight S c)
        (⟨s, hs⟩ : SubquiverVerts S) ⟨u, hu⟩ :=
    hcons.shortestPathDist_le_subquiverVerts S ⟨s, hs⟩ ⟨u, hu⟩
  have hdu : d u = shortestPathDist c s u := h.settled_eq_shortestPathDist hc hu
  have hle : shortestPathDist (SubquiverVerts.restrictWeight S c)
      (⟨s, hs⟩ : SubquiverVerts S) ⟨u, hu⟩ ≤ d u := by
    by_cases htop : d u = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨q, hq_eq⟩ := h.exists_subquiver_path_of_mem hu hs htop
      exact hq_eq ▸ hcrestr.shortestPathDist_le_addWeight q
  have heq : shortestPathDist (SubquiverVerts.restrictWeight S c)
      (⟨s, hs⟩ : SubquiverVerts S) ⟨u, hu⟩ = d u := le_antisymm hle (hdu ▸ hge)
  exact ⟨heq, heq.trans hdu⟩

end FiniteQuiver

/-- When `S = Finset.univ` under `[Fintype V]`, `IsDijkstraInvariant` implies `d = shortestPathDist`
globally. -/
theorem IsDijkstraInvariant.eq_shortestPathDist_of_eq_univ [Fintype V]
    [∀ u v : V, Finite (u ⟶ v)] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) (hS : S = Finset.univ) (v : V) :
    d v = shortestPathDist c s v :=
  h.settled_eq_shortestPathDist hc (hS ▸ Finset.mem_univ v)
end OrderedMonoid

section EdgeCostAndRelax
variable {V : Type*} [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
variable {K : Type*} [LinearOrder K]

/-- Minimum cost among direct arrows `u ⟶ v`, or `⊤` if no arrow `u ⟶ v` exists. -/
def dijkstraEdgeCost (c : ∀ {u v : V}, (u ⟶ v) → K) (u v : V) : WithTop K :=
  Finset.univ.inf fun e : u ⟶ v ↦ (c e : WithTop K)

/-- Definitional formula for `Quiver.dijkstraEdgeCost`. -/
lemma dijkstraEdgeCost_def (c : ∀ {u v : V}, (u ⟶ v) → K) (u v : V) :
    dijkstraEdgeCost c u v = Finset.univ.inf fun e : u ⟶ v ↦ (c e : WithTop K) := rfl

/-- Every arrow `e : u ⟶ v` satisfies `dijkstraEdgeCost c u v ≤ c e`. -/
theorem dijkstraEdgeCost_le (c : ∀ {u v : V}, (u ⟶ v) → K) {u v : V} (e : u ⟶ v) :
    dijkstraEdgeCost c u v ≤ (c e : WithTop K) :=
  Finset.inf_le (Finset.mem_univ e)

/-- `y ≤ dijkstraEdgeCost c u v` iff `y ≤ c e` for every arrow `e : u ⟶ v`. -/
theorem le_dijkstraEdgeCost_iff (c : ∀ {u v : V}, (u ⟶ v) → K) {u v : V} {y : WithTop K} :
    y ≤ dijkstraEdgeCost c u v ↔ ∀ e : u ⟶ v, y ≤ (c e : WithTop K) := by
  simp [dijkstraEdgeCost]

/-- Nonnegative arc weights yield `0 ≤ dijkstraEdgeCost c u v`. -/
theorem dijkstraEdgeCost_nonneg [Zero K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (u v : V) :
    0 ≤ dijkstraEdgeCost c u v :=
  (le_dijkstraEdgeCost_iff c).mpr fun e ↦ WithTop.coe_nonneg.mpr (hc e)

/-- Whenever `dijkstraEdgeCost c u v ≠ ⊤`, some arrow `e : u ⟶ v` attains it. -/
theorem exists_eq_dijkstraEdgeCost (c : ∀ {u v : V}, (u ⟶ v) → K) {u v : V}
    (hne : dijkstraEdgeCost c u v ≠ ⊤) :
    ∃ e : u ⟶ v, (c e : WithTop K) = dijkstraEdgeCost c u v := by
  have he_ne : (Finset.univ : Finset (u ⟶ v)).Nonempty := by
    by_contra hemp
    rw [dijkstraEdgeCost, Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hne
    exact hne rfl
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_inf Finset.univ he_ne fun e : u ⟶ v ↦ (c e : WithTop K)
  exact ⟨e, he.symm⟩

section Relax
variable [Add K]

/-- Single-pivot Dijkstra edge relaxation from settled vertex `u` across all `v : V`. -/
def dijkstraRelax (c : ∀ {u v : V}, (u ⟶ v) → K) (d : V → WithTop K) (u v : V) : WithTop K :=
  min (d v) (d u + dijkstraEdgeCost c u v)

/-- Definitional formula for `Quiver.dijkstraRelax`. -/
lemma dijkstraRelax_def (c : ∀ {u v : V}, (u ⟶ v) → K) (d : V → WithTop K) (u v : V) :
    dijkstraRelax c d u v = min (d v) (d u + dijkstraEdgeCost c u v) := rfl

/-- Pointwise evaluation of `Quiver.dijkstraRelax`. -/
@[simp, grind =] lemma dijkstraRelax_apply (c : ∀ {u v : V}, (u ⟶ v) → K)
    (d : V → WithTop K) (u v : V) :
    dijkstraRelax c d u v = min (d v) (d u + dijkstraEdgeCost c u v) := rfl

/-- Relaxation never increases any tentative distance label. -/
theorem dijkstraRelax_le (c : ∀ {u v : V}, (u ⟶ v) → K) (d : V → WithTop K) (u v : V) :
    dijkstraRelax c d u v ≤ d v := min_le_left _ _

/-- Relaxation enforces the pivot triangle bound `dijkstraRelax c d u v ≤ d u + c e`. -/
theorem dijkstraRelax_le_add_edge [AddLeftMono K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (d : V → WithTop K) {u v : V} (e : u ⟶ v) :
    dijkstraRelax c d u v ≤ d u + (c e : WithTop K) :=
  (min_le_right _ _).trans (add_le_add_right (dijkstraEdgeCost_le c e) (d u))
end Relax

section StepPreservation
variable [AddCommMonoid K] [IsOrderedAddMonoid K]

/-- Under `IsDijkstraInvariant` and nonnegative weights, relaxing from an unsettled minimizer
`u ∉ S` leaves the label of every already-settled vertex `w ∈ S` unchanged. -/
theorem IsDijkstraInvariant.relax_eq_of_mem {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) {u : V} (hu : u ∉ S) {w : V} (hw : w ∈ S) :
    dijkstraRelax c d u w = d w := by
  rw [dijkstraRelax_apply, min_eq_left]
  exact (h.settled_le_unsettled w hw u hu).trans
    (le_add_of_nonneg_right (dijkstraEdgeCost_nonneg hc u w))

/-- Relaxing from `u` leaves `d u` unchanged when arc weights are nonnegative. -/
theorem dijkstraRelax_self {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (d : V → WithTop K) (u : V) :
    dijkstraRelax c d u u = d u := by
  rw [dijkstraRelax_apply, min_eq_left]
  exact le_add_of_nonneg_right (dijkstraEdgeCost_nonneg hc u u)

/-- **Tie-breaking-independent Dijkstra step preservation**: inserting any unsettled minimizer
`u ∉ S` (`∀ v ∉ S, d u ≤ d v`) and relaxing outgoing edges preserves `IsDijkstraInvariant`. -/
theorem IsDijkstraInvariant.step_of_min [DecidableEq V] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s : V} {S : Finset V} {d : V → WithTop K}
    (h : IsDijkstraInvariant c s S d) {u : V} (hu : u ∉ S) (hmin : ∀ v ∉ S, d u ≤ d v) :
    IsDijkstraInvariant c s (insert u S) (dijkstraRelax c d u) := by
  refine ⟨(dijkstraRelax_le c d u s).trans h.source_le_zero, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [dijkstraRelax_apply] at hv ⊢
    rcases min_choice (d v) (d u + dijkstraEdgeCost c u v) with hmin_v | hmin_v
    · rw [hmin_v]
      obtain ⟨p, hp_drop, hp_eq⟩ := h.exists_path_of_ne_top v (hmin_v ▸ hv)
      exact ⟨p, fun w hw ↦ Finset.mem_insert_of_mem (hp_drop w hw), hp_eq⟩
    · rw [hmin_v]
      have hne_both : d u ≠ ⊤ ∧ dijkstraEdgeCost c u v ≠ ⊤ :=
        WithTop.add_ne_top.mp (hmin_v ▸ hv)
      obtain ⟨p, hp_drop, hp_eq⟩ := h.exists_path_of_ne_top u hne_both.1
      obtain ⟨e, he_eq⟩ := exists_eq_dijkstraEdgeCost c hne_both.2
      refine ⟨p.cons e, fun w hw ↦ ?_, ?_⟩
      · simp only [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat] at hw
        rw [← Path.dropLast_append_end_eq p, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact Finset.mem_insert_of_mem (hp_drop w hw)
        · exact Finset.mem_insert_self _ S
      · rw [Path.addWeight_cons, WithTop.coe_add, hp_eq, he_eq]
  · intro w hw p
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hwS
    · rw [dijkstraRelax_self hc]
      exact h.le_addWeight_of_min hc hu hmin p
    · rw [h.relax_eq_of_mem hc hu hwS]
      exact h.settled_le_addWeight w hwS p
  · intro w hw v e
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hwS
    · rw [dijkstraRelax_self hc]
      exact dijkstraRelax_le_add_edge c d e
    · rw [h.relax_eq_of_mem hc hu hwS]
      exact (dijkstraRelax_le c d u v).trans (h.relaxed w hwS e)
  · intro w hw v hv
    simp only [Finset.mem_insert, not_or] at hw hv
    rcases hv with ⟨_, hvS⟩
    rcases hw with rfl | hwS
    · rw [dijkstraRelax_self hc, dijkstraRelax_apply]
      exact le_min (hmin v hvS) (le_add_of_nonneg_right (dijkstraEdgeCost_nonneg hc w v))
    · rw [h.relax_eq_of_mem hc hu hwS, dijkstraRelax_apply]
      exact le_min (h.settled_le_unsettled w hwS v hvS)
        ((h.settled_le_unsettled w hwS u hu).trans
          (le_add_of_nonneg_right (dijkstraEdgeCost_nonneg hc u v)))
end StepPreservation
end EdgeCostAndRelax
end Invariant

/-! ### Dijkstra's algorithm, convergence, early stopping, and potential extraction -/

section Algorithm
variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*}

section Extract
variable [LinearOrder K]

/-- Select a minimum-distance unsettled vertex from `Finset.univ \ S`. -/
noncomputable def dijkstraExtract (d : V → WithTop K) (S : Finset V)
    (hne : (Finset.univ \ S).Nonempty) : V :=
  (Finset.exists_min_image (Finset.univ \ S) d hne).choose

/-- Definitional formula for `Quiver.dijkstraExtract`. -/
lemma dijkstraExtract_def (d : V → WithTop K) (S : Finset V)
    (hne : (Finset.univ \ S).Nonempty) :
    dijkstraExtract d S hne = (Finset.exists_min_image (Finset.univ \ S) d hne).choose := rfl

/-- The vertex returned by `dijkstraExtract` is unsettled (`∉ S`). -/
theorem dijkstraExtract_notMem (d : V → WithTop K) (S : Finset V)
    (hne : (Finset.univ \ S).Nonempty) :
    dijkstraExtract d S hne ∉ S :=
  (Finset.mem_sdiff.mp (Finset.exists_min_image (Finset.univ \ S) d hne).choose_spec.1).2

/-- The vertex returned by `dijkstraExtract` minimizes `d` over all unsettled vertices `v ∉ S`. -/
theorem dijkstraExtract_le (d : V → WithTop K) (S : Finset V)
    (hne : (Finset.univ \ S).Nonempty) {v : V} (hv : v ∉ S) :
    d (dijkstraExtract d S hne) ≤ d v :=
  (Finset.exists_min_image (Finset.univ \ S) d hne).choose_spec.2 v
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
end Extract

section BasicAlgorithm
variable [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]

/-- One iteration of Dijkstra's algorithm on state `(S, d)`: if unsettled vertices remain,
extract a minimizer `u ∉ S`, insert it into `S`, and relax outgoing edges from `u`. -/
noncomputable def dijkstraStep [Add K] [LinearOrder K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (state : Finset V × (V → WithTop K)) : Finset V × (V → WithTop K) :=
  if hne : (Finset.univ \ state.1).Nonempty then
    let u := dijkstraExtract state.2 state.1 hne
    (insert u state.1, dijkstraRelax c state.2 u)
  else state

/-- Definitional formula for `Quiver.dijkstraStep`. -/
lemma dijkstraStep_def [Add K] [LinearOrder K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (state : Finset V × (V → WithTop K)) :
    dijkstraStep c state =
      if hne : (Finset.univ \ state.1).Nonempty then
        let u := dijkstraExtract state.2 state.1 hne
        (insert u state.1, dijkstraRelax c state.2 u)
      else state := rfl

/-- When all vertices are settled (`S = Finset.univ`), `dijkstraStep` is a fixed point. -/
@[simp] theorem dijkstraStep_univ [Add K] [LinearOrder K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (d : V → WithTop K) :
    dijkstraStep c (Finset.univ, d) = (Finset.univ, d) := by
  simp [dijkstraStep]

/-- `k`-step state `(S_k, d_k)` of Dijkstra's algorithm starting from source `s : V`. -/
noncomputable def dijkstraRun [Add K] [Zero K] [LinearOrder K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (s : V) : ℕ → Finset V × (V → WithTop K)
  | 0 => (∅, dijkstraInit s)
  | k + 1 => dijkstraStep c (dijkstraRun c s k)

/-- At `k = 0`, `dijkstraRun` starts with empty settled set and `dijkstraInit s`. -/
@[simp, grind =] lemma dijkstraRun_zero [Add K] [Zero K] [LinearOrder K]
    (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) :
    dijkstraRun c s 0 = (∅, dijkstraInit s) := rfl

/-- Step-`(k + 1)` recurrence for `dijkstraRun`. -/
@[simp, grind =] lemma dijkstraRun_succ [Add K] [Zero K] [LinearOrder K]
    (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ) :
    dijkstraRun c s (k + 1) = dijkstraStep c (dijkstraRun c s k) := rfl

/-- Final Dijkstra shortest-path distance table after `Fintype.card V` steps. -/
noncomputable def dijkstraDist [Add K] [Zero K] [LinearOrder K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (s v : V) : WithTop K :=
  (dijkstraRun c s (Fintype.card V)).2 v

/-- Definitional formula for `Quiver.dijkstraDist`. -/
lemma dijkstraDist_def [Add K] [Zero K] [LinearOrder K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (s v : V) : dijkstraDist c s v = (dijkstraRun c s (Fintype.card V)).2 v := rfl
end BasicAlgorithm

section MonotonicityAndConvergence
variable [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]

section StructuralMonotonicity
variable [Add K] [Zero K] [LinearOrder K]

/-- One-step settled-set monotonicity for `dijkstraRun`. -/
theorem dijkstraRun_settled_subset_succ (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ) :
    (dijkstraRun c s k).1 ⊆ (dijkstraRun c s (k + 1)).1 := by
  rw [dijkstraRun_succ, dijkstraStep_def]
  split_ifs with hne
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- Settled vertex sets in `dijkstraRun` grow monotonically in the step count `k`. -/
theorem dijkstraRun_settled_mono (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) :
    Monotone fun k ↦ (dijkstraRun c s k).1 :=
  monotone_nat_of_le_succ fun k ↦ dijkstraRun_settled_subset_succ c s k

/-- One-step distance-label antitonicity for `dijkstraRun`. -/
theorem dijkstraRun_dist_succ_le (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ) (v : V) :
    (dijkstraRun c s (k + 1)).2 v ≤ (dijkstraRun c s k).2 v := by
  rw [dijkstraRun_succ, dijkstraStep_def]
  split_ifs with hne
  · exact dijkstraRelax_le c _ _ v
  · exact le_rfl

/-- Tentative distance labels in `dijkstraRun` are antitone in the step count `k`. -/
theorem dijkstraRun_dist_antitone (c : ∀ {u v : V}, (u ⟶ v) → K) (s v : V) :
    Antitone fun k ↦ (dijkstraRun c s k).2 v :=
  antitone_nat_of_succ_le fun k ↦ dijkstraRun_dist_succ_le c s k v

/-- Exact cardinality of the settled vertex set after `k` steps of `dijkstraRun`. -/
theorem dijkstraRun_card (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ) :
    (dijkstraRun c s k).1.card = min k (Fintype.card V) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dijkstraRun_succ, dijkstraStep_def]
    split_ifs with hne
    · have hnot_mem : dijkstraExtract (dijkstraRun c s k).2 (dijkstraRun c s k).1 hne ∉
          (dijkstraRun c s k).1 :=
        dijkstraExtract_notMem _ _ hne
      have hne_univ : (dijkstraRun c s k).1 ≠ Finset.univ := fun heq ↦ by
        rw [heq, Finset.sdiff_self] at hne
        exact Finset.not_nonempty_empty hne
      have hlt : (dijkstraRun c s k).1.card < Fintype.card V :=
        (Finset.card_le_univ _).lt_of_ne fun hcard ↦
          hne_univ (Finset.eq_univ_of_card _ hcard)
      rw [Finset.card_insert_of_notMem hnot_mem, ih]
      omega
    · have heq_univ : (dijkstraRun c s k).1 = Finset.univ := by
        rwa [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
          Finset.univ_subset_iff] at hne
      have hcard : (dijkstraRun c s k).1.card = Fintype.card V := by
        rw [heq_univ, Finset.card_univ]
      have hmin : min k (Fintype.card V) = Fintype.card V := ih.symm.trans hcard
      rw [hcard]
      omega

/-- For any `k ≥ Fintype.card V`, all vertices are settled (`S_k = Finset.univ`). -/
theorem dijkstraRun_settled_eq_univ_of_card_le (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    (dijkstraRun c s k).1 = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [dijkstraRun_card, min_eq_right hk])

/-- After `Fintype.card V` steps, `dijkstraRun` stabilizes identically. -/
theorem dijkstraRun_eq_of_card_le (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    dijkstraRun c s k = dijkstraRun c s (Fintype.card V) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rfl
  | succ m ih =>
    have hle : Fintype.card V ≤ Fintype.card V + m := Nat.le_add_right _ _
    have huniv : (dijkstraRun c s (Fintype.card V + m)).1 = Finset.univ :=
      dijkstraRun_settled_eq_univ_of_card_le c s hle
    have ih' := ih hle
    have hst : dijkstraRun c s (Fintype.card V + m) =
        (Finset.univ, (dijkstraRun c s (Fintype.card V)).2) := by
      ext x
      · simp [huniv]
      · exact congrArg (fun p ↦ p.2 x) ih'
    rw [← Nat.add_assoc, dijkstraRun_succ, hst, dijkstraStep_univ]
    ext x
    · simp [dijkstraRun_settled_eq_univ_of_card_le c s le_rfl]
    · rfl
end StructuralMonotonicity

variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Loop invariant preservation**: under nonnegative weights, every step `k` of `dijkstraRun`
satisfies `IsDijkstraInvariant`. -/
theorem dijkstraRun_invariant {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) (k : ℕ) :
    IsDijkstraInvariant c s (dijkstraRun c s k).1 (dijkstraRun c s k).2 := by
  induction k with
  | zero =>
    rw [dijkstraRun_zero]
    exact isDijkstraInvariant_init c s
  | succ k ih =>
    rw [dijkstraRun_succ, dijkstraStep_def]
    split_ifs with hne
    · exact ih.step_of_min hc (dijkstraExtract_notMem _ _ hne)
        (fun _ hv ↦ dijkstraExtract_le _ _ hne hv)
    · exact ih

/-- **Early-stop stability**: once `u` is settled at step `k`, its distance label stays frozen at
`(dijkstraRun c s k).2 u = shortestPathDist c s u` for all `k' ≥ k`. -/
theorem dijkstraRun_dist_eq_of_mem {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) {k k' : ℕ} (hk : k ≤ k')
    {u : V} (hu : u ∈ (dijkstraRun c s k).1) :
    (dijkstraRun c s k').2 u = (dijkstraRun c s k).2 u ∧
      (dijkstraRun c s k).2 u = shortestPathDist c s u := by
  have hk_eq : (dijkstraRun c s k).2 u = shortestPathDist c s u :=
    (dijkstraRun_invariant hc s k).settled_eq_shortestPathDist hc hu
  have hk'_eq : (dijkstraRun c s k').2 u = shortestPathDist c s u :=
    (dijkstraRun_invariant hc s k').settled_eq_shortestPathDist hc
      (dijkstraRun_settled_mono c s hk hu)
  exact ⟨hk'_eq.trans hk_eq.symm, hk_eq⟩

/-- **Correctness of Dijkstra's algorithm**: for nonnegative arc weights on a finite quiver,
`dijkstraDist c s v = shortestPathDist c s v` for every vertex `v : V`. -/
theorem dijkstraDist_eq_shortestPathDist {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s v : V) :
    dijkstraDist c s v = shortestPathDist c s v :=
  (dijkstraRun_invariant hc s (Fintype.card V)).eq_shortestPathDist_of_eq_univ hc
    (dijkstraRun_settled_eq_univ_of_card_le c s le_rfl) v

/-- **Equivalence with Bellman–Ford**: for nonnegative arc weights on a finite quiver,
`dijkstraDist c s v = bellmanFordDist c s k v` whenever `Fintype.card V - 1 ≤ k`. -/
theorem dijkstraDist_eq_bellmanFordDist {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s v : V) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) :
    dijkstraDist c s v = bellmanFordDist c s k v :=
  (dijkstraDist_eq_shortestPathDist hc s v).trans
    ((isConservativeWeight_of_nonneg hc).bellmanFordDist_eq_shortestPathDist hk v).symm

/-- **Early-stop optimality**: whenever `v` is already settled by step `k`,
`(dijkstraRun c s k).2 v` already equals `dijkstraDist c s v` (and `shortestPathDist c s v`). -/
theorem dijkstraDist_eq_of_mem {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) {k : ℕ} {v : V}
    (hv : v ∈ (dijkstraRun c s k).1) :
    (dijkstraRun c s k).2 v = dijkstraDist c s v := by
  rw [dijkstraDist_def, ← dijkstraRun_eq_of_card_le c s (le_max_right k (Fintype.card V))]
  exact (dijkstraRun_dist_eq_of_mem hc s (le_max_left k (Fintype.card V)) hv).1.symm

/-- The `k`-th vertex extracted by `dijkstraRun` (for `k < Fintype.card V`). -/
noncomputable def dijkstraExtractAt (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ)
    (hk : k < Fintype.card V) : V :=
  have hne : (Finset.univ \ (dijkstraRun c s k).1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.univ_subset_iff] at hemp
    have hcard := congrArg Finset.card hemp
    rw [dijkstraRun_card, Finset.card_univ, min_eq_left hk.le] at hcard
    exact hk.ne hcard
  dijkstraExtract (dijkstraRun c s k).2 (dijkstraRun c s k).1 hne

/-- The `k`-th extracted vertex is not yet in `S_k`, enters `S_{k+1}`, and already holds its
exact shortest-path distance before step `k + 1`. -/
theorem dijkstraExtractAt_spec {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) {k : ℕ} (hk : k < Fintype.card V) :
    dijkstraExtractAt c s k hk ∉ (dijkstraRun c s k).1 ∧
    dijkstraExtractAt c s k hk ∈ (dijkstraRun c s (k + 1)).1 ∧
    (dijkstraRun c s k).2 (dijkstraExtractAt c s k hk) =
      shortestPathDist c s (dijkstraExtractAt c s k hk) := by
  have hne : (Finset.univ \ (dijkstraRun c s k).1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.univ_subset_iff] at hemp
    have hcard := congrArg Finset.card hemp
    rw [dijkstraRun_card, Finset.card_univ, min_eq_left hk.le] at hcard
    exact hk.ne hcard
  have hdef : dijkstraExtractAt c s k hk =
      dijkstraExtract (dijkstraRun c s k).2 (dijkstraRun c s k).1 hne := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hdef ▸ dijkstraExtract_notMem _ _ hne
  · rw [dijkstraRun_succ, dijkstraStep_def, dite_eq_left hne]
    exact hdef ▸ Finset.mem_insert_self _ _
  · exact hdef ▸ (dijkstraRun_invariant hc s k).eq_shortestPathDist_of_min hc
      (dijkstraExtract_notMem _ _ hne) (fun _ hv ↦ dijkstraExtract_le _ _ hne hv)

/-- **Monotone settlement order**: under nonnegative arc weights, vertices extracted later by
Dijkstra never have strictly smaller shortest-path distance than vertices extracted earlier. -/
theorem dijkstraExtractAt_shortestPathDist_mono {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < Fintype.card V) (hk₂ : k₂ < Fintype.card V) (h12 : k₁ ≤ k₂) :
    shortestPathDist c s (dijkstraExtractAt c s k₁ hk₁) ≤
      shortestPathDist c s (dijkstraExtractAt c s k₂ hk₂) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · obtain ⟨-, hu₁_mem, -⟩ := dijkstraExtractAt_spec hc s hk₁
    obtain ⟨hu₂_not, -, hu₂_eq⟩ := dijkstraExtractAt_spec hc s hk₂
    have hu₁_in_k₂ : dijkstraExtractAt c s k₁ hk₁ ∈ (dijkstraRun c s k₂).1 :=
      dijkstraRun_settled_mono c s hlt hu₁_mem
    have hu₁_eq : (dijkstraRun c s k₂).2 (dijkstraExtractAt c s k₁ hk₁) =
        shortestPathDist c s (dijkstraExtractAt c s k₁ hk₁) :=
      (dijkstraRun_invariant hc s k₂).settled_eq_shortestPathDist hc hu₁_in_k₂
    rw [← hu₁_eq, ← hu₂_eq]
    exact (dijkstraRun_invariant hc s k₂).settled_le_unsettled _ hu₁_in_k₂ _ hu₂_not
end MonotonicityAndConvergence

section PotentialExtraction
variable [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]

section ReachableDefs
variable [Add K] [Zero K] [LinearOrder K]

/-- Finite set of vertices reachable from `s`, computed by Dijkstra as
`{v | dijkstraDist c s v ≠ ⊤}`. -/
noncomputable def dijkstraReachable (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) : Finset V :=
  Finset.univ.filter fun v ↦ dijkstraDist c s v ≠ ⊤

/-- Vertex potential on the induced subquiver `SubquiverVerts (dijkstraReachable c s)` extracted
directly from `dijkstraDist`. -/
noncomputable def dijkstraSubquiverPotential (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V)
    (x : SubquiverVerts (dijkstraReachable c s)) : K :=
  (dijkstraDist c s x.val).untop (Finset.mem_filter.mp x.mem).2

/-- Lifting `dijkstraSubquiverPotential x` to `WithTop K` recovers `dijkstraDist c s x.val`. -/
@[simp] theorem coe_dijkstraSubquiverPotential (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V)
    (x : SubquiverVerts (dijkstraReachable c s)) :
    ((dijkstraSubquiverPotential c s x : K) : WithTop K) = dijkstraDist c s x.val :=
  WithTop.coe_untop _ _
end ReachableDefs

variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Membership characterization of `Quiver.dijkstraReachable` under nonnegative weights. -/
theorem mem_dijkstraReachable_iff {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s v : V} :
    v ∈ dijkstraReachable c s ↔ Nonempty (Path s v) := by
  simp only [dijkstraReachable, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dijkstraDist_eq_shortestPathDist hc s v]
  exact (isConservativeWeight_of_nonneg hc).shortestPathDist_ne_top_iff

/-- The source vertex `s` always belongs to `dijkstraReachable c s` under nonnegative weights. -/
theorem source_mem_dijkstraReachable {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) :
    s ∈ dijkstraReachable c s :=
  (mem_dijkstraReachable_iff hc).mpr ⟨Path.nil⟩

/-- **Feasible potential on the reachable subquiver**: `dijkstraSubquiverPotential` is feasible
for the restricted arc weights `SubquiverVerts.restrictWeight (dijkstraReachable c s) c`. -/
theorem isFeasiblePotential_dijkstraSubquiverPotential {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) :
    IsFeasiblePotential (SubquiverVerts.restrictWeight (dijkstraReachable c s) c)
      (dijkstraSubquiverPotential c s) := by
  intro x y e
  have hrel : dijkstraDist c s y.val ≤ dijkstraDist c s x.val + (c e : WithTop K) := by
    rw [dijkstraDist_eq_shortestPathDist hc s y.val, dijkstraDist_eq_shortestPathDist hc s x.val]
    exact (isConservativeWeight_of_nonneg hc).shortestPathDist_le_add s e
  rw [← coe_dijkstraSubquiverPotential c s y, ← coe_dijkstraSubquiverPotential c s x,
    ← WithTop.coe_add, WithTop.coe_le_coe] at hrel
  exact sub_le_iff_le_add'.mpr hrel

/-- Global vertex potential on all of `V` extracted from `dijkstraDist`: equals `dijkstraDist`
on reachable vertices and the maximum reachable distance off `dijkstraReachable c s`. -/
noncomputable def dijkstraPotential {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s v : V) : K :=
  if hv : v ∈ dijkstraReachable c s then
    dijkstraSubquiverPotential c s ⟨v, hv⟩
  else
    (dijkstraReachable c s).attach.sup'
      ⟨⟨s, source_mem_dijkstraReachable hc s⟩, Finset.mem_attach _ _⟩
      fun x ↦ dijkstraSubquiverPotential c s ⟨x.val, x.property⟩

/-- On every reachable vertex (`Nonempty (Path s v)`), `dijkstraPotential` lifts to
`dijkstraDist c s v` (and `shortestPathDist c s v`). -/
theorem coe_dijkstraPotential_of_nonempty {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {s v : V} (hv : Nonempty (Path s v)) :
    ((dijkstraPotential hc s v : K) : WithTop K) = dijkstraDist c s v := by
  have hmem : v ∈ dijkstraReachable c s := (mem_dijkstraReachable_iff hc).mpr hv
  rw [dijkstraPotential, dite_eq_left hmem, coe_dijkstraSubquiverPotential]

/-- At the source `s`, `dijkstraPotential hc s s = 0`. -/
@[simp] theorem dijkstraPotential_source {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) :
    dijkstraPotential hc s s = 0 := by
  rw [← WithTop.coe_inj, coe_dijkstraPotential_of_nonempty hc ⟨Path.nil⟩,
    dijkstraDist_eq_shortestPathDist hc s s,
    (isConservativeWeight_of_nonneg hc).shortestPathDist_self]
  rfl

/-- **Global feasible potential extracted from Dijkstra**: for nonnegative arc weights on a finite
quiver, `dijkstraPotential hc s` is a globally feasible potential `V → K` satisfying
`(dijkstraPotential hc s v : WithTop K) = dijkstraDist c s v = shortestPathDist c s v` on all
`s`-reachable vertices (and on all `v : V` when every vertex is reachable from `s`). -/
theorem isFeasiblePotential_dijkstraPotential {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) :
    IsFeasiblePotential c (dijkstraPotential hc s) := by
  intro u v e
  by_cases hu : u ∈ dijkstraReachable c s <;> by_cases hv : v ∈ dijkstraReachable c s
  · simp only [dijkstraPotential, dite_eq_left hu, dite_eq_left hv]
    exact isFeasiblePotential_dijkstraSubquiverPotential hc s
      (SubquiverVerts.ofHom hu hv e)
  · exfalso
    obtain ⟨p⟩ := (mem_dijkstraReachable_iff hc).mp hu
    exact hv ((mem_dijkstraReachable_iff hc).mpr ⟨p.cons e⟩)
  · simp only [dijkstraPotential, dite_eq_right hu, dite_eq_left hv]
    have hv_le : dijkstraSubquiverPotential c s ⟨v, hv⟩ ≤
        (dijkstraReachable c s).attach.sup'
          ⟨⟨s, source_mem_dijkstraReachable hc s⟩, Finset.mem_attach _ _⟩
          fun x ↦ dijkstraSubquiverPotential c s ⟨x.val, x.property⟩ :=
      Finset.le_sup' (fun x : {x // x ∈ dijkstraReachable c s} ↦
          dijkstraSubquiverPotential c s ⟨x.val, x.property⟩)
        (Finset.mem_attach (dijkstraReachable c s) ⟨v, hv⟩)
    exact (sub_nonpos.mpr hv_le).trans (hc e)
  · simp only [dijkstraPotential, dite_eq_right hu, dite_eq_right hv, sub_self]
    exact hc e
end PotentialExtraction
end Algorithm

/-! ### Non-vacuity and nonnegativity-sharpness witnesses on `Fin 4` -/

section Witnesses

/-- Concrete 4-vertex DAG with arrows `0 ⟶ 1`, `0 ⟶ 2`, `1 ⟶ 2` (leaving vertex `3`
unreachable from `0`). -/
@[instance_reducible] def finFourDijkstraQuiver : Quiver (Fin 4) where
  Hom u v := PLift ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 2))

/-- Concrete 4-vertex DAG with a single negative arc `2 ⟶ 1` (`0 ⟶ 1`, `0 ⟶ 2`, `2 ⟶ 1`,
`1 ⟶ 3`). -/
@[instance_reducible] def finFourNegArcQuiver : Quiver (Fin 4) where
  Hom u v := PLift ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨
    (u.val = 2 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 3))

section PositiveWitness
attribute [local instance] finFourDijkstraQuiver

/-- Finite hom-set instance on `finFourDijkstraQuiver`. -/
local instance instFintypeFinFourDijkstraHom (u v : Fin 4) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv { _x : Unit // (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨
    (u.val = 1 ∧ v.val = 2) }
    ⟨fun h ↦ ⟨h.property⟩, fun h ↦ ⟨(), h.down⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nonnegative `ℕ`-weights on `finFourDijkstraQuiver`: `0 ⟶ 1` has cost `2`, `0 ⟶ 2` has cost `5`,
and `1 ⟶ 2` has cost `1`. -/
def finFourDijkstraCost {u v : Fin 4} (_ : u ⟶ v) : ℕ :=
  if u.val = 0 ∧ v.val = 1 then 2 else if u.val = 0 ∧ v.val = 2 then 5 else 1

/-- Pointwise evaluation of `Quiver.finFourDijkstraCost`. -/
@[simp, grind =] lemma finFourDijkstraCost_apply {u v : Fin 4} (e : u ⟶ v) :
    finFourDijkstraCost e =
      if u.val = 0 ∧ v.val = 1 then 2 else if u.val = 0 ∧ v.val = 2 then 5 else 1 := rfl

private lemma finFourDijkstra_no_reach_three : IsEmpty (Path (0 : Fin 4) 3) := by
  refine ⟨fun p ↦ ?_⟩
  have hmono : ∀ {a b : Fin 4}, Path a b → a.val ≤ 2 → b.val ≤ 2 := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | cons _ e _ =>
      rcases e.down with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
  have hle := hmono p (by decide)
  omega

/-- Positive witness on `Fin 4` over `ℕ`: `dijkstraDist` computes exact shortest-path distances
`(0, 2, 3, ⊤)`, verifying both relaxation improvement (`5 → 2 + 1 = 3`) and the `⊤` guard on
unreachable vertex `3`. -/
theorem dijkstraDist_finFourDijkstra :
    dijkstraDist finFourDijkstraCost 0 0 = (0 : WithTop ℕ) ∧
    dijkstraDist finFourDijkstraCost 0 1 = (2 : WithTop ℕ) ∧
    dijkstraDist finFourDijkstraCost 0 2 = (3 : WithTop ℕ) ∧
    dijkstraDist finFourDijkstraCost 0 3 = ⊤ := by
  have hc : ∀ ⦃u v : Fin 4⦄ (e : u ⟶ v), 0 ≤ finFourDijkstraCost e := fun _ _ _ ↦ Nat.zero_le _
  have hcons := isConservativeWeight_of_nonneg hc
  have e01 : (0 : Fin 4) ⟶ 1 := ⟨by decide⟩
  have e12 : (1 : Fin 4) ⟶ 2 := ⟨by decide⟩
  have h00 : dijkstraDist finFourDijkstraCost 0 0 = (0 : WithTop ℕ) := by
    rw [dijkstraDist_eq_shortestPathDist hc, hcons.shortestPathDist_self]
  have h01 : dijkstraDist finFourDijkstraCost 0 1 = (2 : WithTop ℕ) := by
    rw [dijkstraDist_eq_shortestPathDist hc]
    refine shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨e01.toPath, by simp [Hom.toPath]⟩, ?_⟩)
    rintro _ ⟨p, rfl⟩
    change ((2 : ℕ) : WithTop ℕ) ≤ ((p.addWeight finFourDijkstraCost : ℕ) : WithTop ℕ)
    refine WithTop.coe_le_coe.mpr ?_
    cases p with
    | cons p' e =>
      rcases e.down with ⟨hu, _⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
      · rw [Path.addWeight_cons]
        have h01_wt : finFourDijkstraCost e = 2 := by simp [finFourDijkstraCost_apply, hu]
        rw [h01_wt]
        exact Nat.le_add_left _ _
      · simp at hv
      · simp at hv
  have h02 : dijkstraDist finFourDijkstraCost 0 2 = (3 : WithTop ℕ) := by
    rw [dijkstraDist_eq_shortestPathDist hc]
    refine shortestPathDist_eq_of_isGLB
      (IsLeast.isGLB ⟨⟨e01.toPath.cons e12, by simp [Hom.toPath]⟩, ?_⟩)
    rintro _ ⟨p, rfl⟩
    change ((3 : ℕ) : WithTop ℕ) ≤ ((p.addWeight finFourDijkstraCost : ℕ) : WithTop ℕ)
    refine WithTop.coe_le_coe.mpr ?_
    cases p with
    | cons p' e =>
      rcases e.down with ⟨_, hv⟩ | ⟨hu, _⟩ | ⟨hu, _⟩
      · simp at hv
      · rw [Path.addWeight_cons]
        have he_wt : finFourDijkstraCost e = 5 := by simp [finFourDijkstraCost_apply, hu]
        rw [he_wt]
        exact le_trans (by decide) (Nat.le_add_left 5 _)
      · cases p' with
        | nil => exact absurd hu (by decide)
        | cons p'' e' =>
          rcases e'.down with ⟨hw, _⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩
          · rw [Path.addWeight_cons, Path.addWeight_cons]
            have he'_wt : finFourDijkstraCost e' = 2 := by
              simp [finFourDijkstraCost_apply, hw, hu]
            have he_wt : finFourDijkstraCost e = 1 := by simp [finFourDijkstraCost_apply, hu]
            rw [he'_wt, he_wt]
            exact Nat.le_add_left (2 + 1) _
          · omega
          · omega
  have h03 : dijkstraDist finFourDijkstraCost 0 3 = ⊤ := by
    rw [dijkstraDist_eq_shortestPathDist hc]
    exact shortestPathDist_eq_top_of_isEmpty _ finFourDijkstra_no_reach_three
  exact ⟨h00, h01, h02, h03⟩

/-- Positive and negative separation witness for `IsDijkstraInvariant` on `Nontrivial (Fin 4)`:
the settled state `Finset.univ` with distances `(0, 2, 3, ⊤)` satisfies `IsDijkstraInvariant`,
whereas the state `({0, 1}, (0, 2, ⊤, ⊤))` (before relaxing `1 ⟶ 2`) violates
`IsDijkstraInvariant`. -/
theorem exists_nontrivial_isDijkstraInvariant_separation :
    Nontrivial (Fin 4) ∧
    (∃ (S : Finset (Fin 4)) (d : Fin 4 → WithTop ℕ),
      IsDijkstraInvariant finFourDijkstraCost 0 S d) ∧
    (∃ (S : Finset (Fin 4)) (d : Fin 4 → WithTop ℕ),
      ¬ IsDijkstraInvariant finFourDijkstraCost 0 S d) := by
  have hc : ∀ ⦃u v : Fin 4⦄ (e : u ⟶ v), 0 ≤ finFourDijkstraCost e := fun _ _ _ ↦ Nat.zero_le _
  refine ⟨inferInstance, ⟨Finset.univ, dijkstraDist finFourDijkstraCost 0, ?_⟩,
    ⟨{0, 1}, fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℕ) else if v.val = 1 then 2 else ⊤, ?_⟩⟩
  · have hrun := dijkstraRun_invariant hc (0 : Fin 4) (Fintype.card (Fin 4))
    rwa [dijkstraRun_settled_eq_univ_of_card_le finFourDijkstraCost 0 le_rfl] at hrun
  · intro hbad
    have hrel := hbad.relaxed 1 (by decide) (⟨by decide⟩ : (1 : Fin 4) ⟶ 2)
    simp [finFourDijkstraCost_apply] at hrel
end PositiveWitness

section NegativeWitness
attribute [local instance] finFourNegArcQuiver

/-- Finite hom-set instance on `finFourNegArcQuiver`. -/
local instance instFintypeFinFourNegArcHom (u v : Fin 4) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv { _x : Unit // (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨
    (u.val = 2 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 3) }
    ⟨fun h ↦ ⟨h.property⟩, fun h ↦ ⟨(), h.down⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Conservative `ℤ`-weights on `finFourNegArcQuiver` with one negative arc `2 ⟶ 1` of weight
`-3` (`0 ⟶ 1` weight `1`, `0 ⟶ 2` weight `2`, `1 ⟶ 3` weight `4`). -/
def finFourNegArcCost {u v : Fin 4} (_ : u ⟶ v) : ℤ :=
  if u.val = 0 ∧ v.val = 1 then 1
  else if u.val = 0 ∧ v.val = 2 then 2
  else if u.val = 2 ∧ v.val = 1 then -3
  else 4

/-- Pointwise evaluation of `Quiver.finFourNegArcCost`. -/
@[simp, grind =] lemma finFourNegArcCost_apply {u v : Fin 4} (e : u ⟶ v) :
    finFourNegArcCost e =
      if u.val = 0 ∧ v.val = 1 then 1
      else if u.val = 0 ∧ v.val = 2 then 2
      else if u.val = 2 ∧ v.val = 1 then -3
      else 4 := rfl

private lemma finFourNegArc_potential :
    IsFeasiblePotential finFourNegArcCost
      (fun v : Fin 4 ↦ if v.val = 0 then (0 : ℤ) else if v.val = 1 then -1
        else if v.val = 2 then 2 else 3) := by
  intro u v e
  rcases e.down with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    (dsimp [finFourNegArcCost]; omega)

private lemma fin4_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  rcases v with ⟨_ | _ | _ | _ | n, hn⟩
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl
  · omega

private lemma finFourNegArc_edgeCost_0 (v : Fin 4) :
    dijkstraEdgeCost finFourNegArcCost 0 v =
      if v.val = 1 then (1 : WithTop ℤ) else if v.val = 2 then 2 else ⊤ := by
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), ite_eq_right (by decide),
      Finset.inf_eq_top_iff]; rintro ⟨h⟩; simp at h
  · rw [ite_eq_left (by decide)]
    refine le_antisymm (dijkstraEdgeCost_le finFourNegArcCost ⟨by decide⟩) ?_
    rw [le_dijkstraEdgeCost_iff]; rintro ⟨h⟩; simp [finFourNegArcCost_apply]
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine le_antisymm (dijkstraEdgeCost_le finFourNegArcCost ⟨by decide⟩) ?_
    rw [le_dijkstraEdgeCost_iff]; rintro ⟨h⟩; simp [finFourNegArcCost_apply]
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), ite_eq_right (by decide),
      Finset.inf_eq_top_iff]; rintro ⟨h⟩; simp at h

private lemma finFourNegArc_edgeCost_1 (v : Fin 4) :
    dijkstraEdgeCost finFourNegArcCost 1 v = if v.val = 3 then (4 : WithTop ℤ) else ⊤ := by
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), Finset.inf_eq_top_iff]
    rintro ⟨h⟩; simp at h
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), Finset.inf_eq_top_iff]
    rintro ⟨h⟩; simp at h
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), Finset.inf_eq_top_iff]
    rintro ⟨h⟩; simp at h
  · rw [ite_eq_left (by decide)]
    refine le_antisymm (dijkstraEdgeCost_le finFourNegArcCost ⟨by decide⟩) ?_
    rw [le_dijkstraEdgeCost_iff]; rintro ⟨h⟩; simp [finFourNegArcCost_apply]

private lemma finFourNegArc_edgeCost_2 (v : Fin 4) :
    dijkstraEdgeCost finFourNegArcCost 2 v =
      if v.val = 1 then ((-3 : ℤ) : WithTop ℤ) else ⊤ := by
  rcases fin4_cases v with rfl | rfl | rfl | rfl
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), Finset.inf_eq_top_iff]
    rintro ⟨h⟩; simp at h
  · rw [ite_eq_left (by decide)]
    refine le_antisymm (dijkstraEdgeCost_le finFourNegArcCost ⟨by decide⟩) ?_
    rw [le_dijkstraEdgeCost_iff]; rintro ⟨h⟩; simp [finFourNegArcCost_apply]
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), Finset.inf_eq_top_iff]
    rintro ⟨h⟩; simp at h
  · rw [dijkstraEdgeCost_def, ite_eq_right (by decide), Finset.inf_eq_top_iff]
    rintro ⟨h⟩; simp at h

private lemma finFourNegArc_edgeCost_3 (v : Fin 4) :
    dijkstraEdgeCost finFourNegArcCost 3 v = ⊤ := by
  rw [dijkstraEdgeCost_def, Finset.inf_eq_top_iff]
  rintro ⟨h⟩; simp at h

/-- **Nonnegativity-sharpness witness on `Fin 4`**: `finFourNegArcCost` is conservative and admits
a feasible potential (with `bellmanFordDist` and `shortestPathDist` yielding `3` at vertex `3`),
yet the presence of the single negative arc `2 ⟶ 1` of weight `-3` causes greedy Dijkstra to settle
`1` too early at distance `1` and return `dijkstraDist finFourNegArcCost 0 3 = 5 ≠ 3`. -/
theorem finFourNegArc_dijkstra_sharpness :
    Nontrivial (Fin 4) ∧
    IsConservativeWeight finFourNegArcCost ∧
    (∃ π : Fin 4 → ℤ, IsFeasiblePotential finFourNegArcCost π) ∧
    (∃ (u v : Fin 4) (e : u ⟶ v), finFourNegArcCost e < 0) ∧
    shortestPathDist finFourNegArcCost 0 3 = (3 : WithTop ℤ) ∧
    bellmanFordDist finFourNegArcCost 0 3 3 = (3 : WithTop ℤ) ∧
    dijkstraDist finFourNegArcCost 0 3 = (5 : WithTop ℤ) ∧
    dijkstraDist finFourNegArcCost 0 3 ≠ shortestPathDist finFourNegArcCost 0 3 := by
  have hfeas := finFourNegArc_potential
  have hcons := hfeas.isConservativeWeight
  have e02 : (0 : Fin 4) ⟶ 2 := ⟨by decide⟩
  have e21 : (2 : Fin 4) ⟶ 1 := ⟨by decide⟩
  have e13 : (1 : Fin 4) ⟶ 3 := ⟨by decide⟩
  have hsp : shortestPathDist finFourNegArcCost 0 3 = (3 : WithTop ℤ) := by
    refine shortestPathDist_eq_of_isGLB
      (IsLeast.isGLB ⟨⟨(e02.toPath.cons e21).cons e13, by simp [Hom.toPath]⟩, ?_⟩)
    rintro _ ⟨p, rfl⟩
    exact WithTop.coe_le_coe.mpr (by simpa using hfeas.sub_le_addWeight p)
  have hbf : bellmanFordDist finFourNegArcCost 0 3 3 = (3 : WithTop ℤ) := by
    rw [hcons.bellmanFordDist_eq_shortestPathDist (by decide), hsp]
  have hr1 : dijkstraRun finFourNegArcCost 0 1 =
      ({0}, fun v : Fin 4 ↦ if v.val = 1 then (1 : WithTop ℤ)
        else if v.val = 2 then 2 else if v.val = 0 then 0 else ⊤) := by
    rw [dijkstraRun_succ, dijkstraRun_zero, dijkstraStep_def]
    have hne : (Finset.univ \ (∅ : Finset (Fin 4))).Nonempty := by decide
    rw [dite_eq_left hne]
    have hu0 : dijkstraExtract (dijkstraInit (K := ℤ) (0 : Fin 4)) ∅ hne = 0 := by
      have hle := dijkstraExtract_le (dijkstraInit (K := ℤ) (0 : Fin 4)) ∅ hne (v := 0) (by decide)
      rcases fin4_cases (dijkstraExtract (dijkstraInit (K := ℤ) (0 : Fin 4)) ∅ hne) with
        h0 | h0 | h0 | h0
      · exact h0
      · rw [h0] at hle; simp [dijkstraInit] at hle
      · rw [h0] at hle; simp [dijkstraInit] at hle
      · rw [h0] at hle; simp [dijkstraInit] at hle
    dsimp only
    rw [hu0]
    refine Prod.ext (by decide) (funext fun v ↦ ?_)
    dsimp only
    rw [dijkstraRelax_apply, finFourNegArc_edgeCost_0]
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp [dijkstraInit]
  have hr2 : dijkstraRun finFourNegArcCost 0 2 =
      ({0, 1}, fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
        else if v.val = 1 then 1 else if v.val = 2 then 2 else 5) := by
    rw [dijkstraRun_succ, hr1, dijkstraStep_def]
    have hne : (Finset.univ \ ({0} : Finset (Fin 4))).Nonempty := by decide
    rw [dite_eq_left hne]
    have hu1 : dijkstraExtract (K := ℤ) (fun v : Fin 4 ↦ if v.val = 1 then (1 : WithTop ℤ)
        else if v.val = 2 then 2 else if v.val = 0 then 0 else ⊤) ({0} : Finset (Fin 4)) hne =
            1 := by
      have hnot := dijkstraExtract_notMem (fun v : Fin 4 ↦ if v.val = 1 then (1 : WithTop ℤ)
        else if v.val = 2 then 2 else if v.val = 0 then 0 else ⊤) {0} hne
      have hle := dijkstraExtract_le (fun v : Fin 4 ↦ if v.val = 1 then (1 : WithTop ℤ)
        else if v.val = 2 then 2 else if v.val = 0 then 0 else ⊤) {0} hne (v := 1) (by decide)
      rcases fin4_cases (dijkstraExtract (K := ℤ) (fun v : Fin 4 ↦ if v.val = 1 then (1 : WithTop ℤ)
          else if v.val = 2 then 2 else if v.val = 0 then 0 else ⊤) ({0} : Finset (Fin 4)) hne) with
        h1 | h1 | h1 | h1
      · exact absurd (h1 ▸ hnot) (by decide)
      · exact h1
      · rw [h1] at hle
        suffices hbad : ((2 : ℤ) : WithTop ℤ) ≤ ((1 : ℤ) : WithTop ℤ) from
          absurd (WithTop.coe_le_coe.mp hbad) (by decide)
        simpa using hle
      · rw [h1] at hle; simp at hle
    dsimp only
    rw [hu1]
    refine Prod.ext (by decide) (funext fun v ↦ ?_)
    dsimp only
    rw [dijkstraRelax_apply, finFourNegArc_edgeCost_1]
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      simp [show (1 : WithTop ℤ) + (4 : WithTop ℤ) = (5 : WithTop ℤ) by rfl]
  have hr3 : dijkstraRun finFourNegArcCost 0 3 =
      ({0, 1, 2}, fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
        else if v.val = 1 then ((-1 : ℤ) : WithTop ℤ) else if v.val = 2 then 2 else 5) := by
    rw [dijkstraRun_succ, hr2, dijkstraStep_def]
    have hne : (Finset.univ \ ({0, 1} : Finset (Fin 4))).Nonempty := by decide
    rw [dite_eq_left hne]
    have hu2 : dijkstraExtract (K := ℤ) (fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
        else if v.val = 1 then 1 else if v.val = 2 then 2 else 5)
        ({0, 1} : Finset (Fin 4)) hne = 2 := by
      have hnot := dijkstraExtract_notMem (fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
        else if v.val = 1 then 1 else if v.val = 2 then 2 else 5) {0, 1} hne
      have hle := dijkstraExtract_le (fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
        else if v.val = 1 then 1 else if v.val = 2 then 2 else 5) {0, 1} hne (v := 2) (by decide)
      rcases fin4_cases (dijkstraExtract (K := ℤ) (fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
          else if v.val = 1 then 1 else if v.val = 2 then 2 else 5)
          ({0, 1} : Finset (Fin 4)) hne) with
        h2 | h2 | h2 | h2
      · exact absurd (h2 ▸ hnot) (by decide)
      · exact absurd (h2 ▸ hnot) (by decide)
      · exact h2
      · rw [h2] at hle
        suffices hbad : ((5 : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) from
          absurd (WithTop.coe_le_coe.mp hbad) (by decide)
        simpa using hle
    dsimp only
    rw [hu2]
    refine Prod.ext (by decide) (funext fun v ↦ ?_)
    dsimp only
    rw [dijkstraRelax_apply, finFourNegArc_edgeCost_2]
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      simp [show (2 : WithTop ℤ) + ((-3 : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) by rfl]
  have hd3 : dijkstraDist finFourNegArcCost 0 3 = (5 : WithTop ℤ) := by
    rw [dijkstraDist_def, show Fintype.card (Fin 4) = 4 by rfl, dijkstraRun_succ, hr3,
      dijkstraStep_def]
    have hne : (Finset.univ \ ({0, 1, 2} : Finset (Fin 4))).Nonempty := by decide
    rw [dite_eq_left hne]
    have hu3 : dijkstraExtract (K := ℤ) (fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
        else if v.val = 1 then ((-1 : ℤ) : WithTop ℤ) else if v.val = 2 then 2 else 5)
        ({0, 1, 2} : Finset (Fin 4)) hne = 3 := by
      have hnot := dijkstraExtract_notMem (fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
        else if v.val = 1 then ((-1 : ℤ) : WithTop ℤ) else if v.val = 2 then 2 else 5) {0, 1, 2} hne
      rcases fin4_cases (dijkstraExtract (K := ℤ) (fun v : Fin 4 ↦ if v.val = 0 then (0 : WithTop ℤ)
          else if v.val = 1 then ((-1 : ℤ) : WithTop ℤ) else if v.val = 2 then 2 else 5)
          ({0, 1, 2} : Finset (Fin 4)) hne) with
        h3 | h3 | h3 | h3
      · exact absurd (h3 ▸ hnot) (by decide)
      · exact absurd (h3 ▸ hnot) (by decide)
      · exact absurd (h3 ▸ hnot) (by decide)
      · exact h3
    dsimp only
    rw [hu3, dijkstraRelax_apply, finFourNegArc_edgeCost_3]
    simp
  refine ⟨inferInstance, hcons, ⟨_, hfeas⟩, ⟨2, 1, e21, by simp [finFourNegArcCost_apply]⟩,
    hsp, hbf, hd3, ?_⟩
  rw [hd3, hsp]
  decide
end NegativeWitness
end Witnesses
end Quiver
