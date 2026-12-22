module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Travel Groupoids, Iterated Walks, and Smoothness Classes

This module develops the foundational algebraic and graph-theoretic theory of Nebeský's travel
groupoids on canonical `Mul` and `SimpleGraph` carriers:

1. **Travel groupoid mixin and basic identities** (`IsTravelGroupoid`,
   `IsTravelGroupoid.mul_self`, `IsTravelGroupoid.mul_eq_right_iff`,
   `IsTravelGroupoid.mul_eq_left_iff`, `IsTravelGroupoid.mul_mul_right_self`,
   `IsTravelGroupoid.instIdempotentOp`).
2. **Associated simple graph and bundled travel groupoids** (`SimpleGraph.travelGraph`,
   `SimpleGraph.travelGraph_adj`, `SimpleGraph.travelGraph_adj_mul`,
   `SimpleGraph.TravelGroupoidOn`, `SimpleGraph.travelGroupoidOnEquiv`,
   `SimpleGraph.instFintypeTravelGroupoidOn`).
3. **Iterated right multiplication and induced walks/paths** (`travelIter`,
   `SimpleGraph.travelIterWalk`, `SimpleGraph.isPath_copy_travelIterWalk`,
   `SimpleGraph.TravelGroupoidOn.iter`, `SimpleGraph.TravelGroupoidOn.iterWalk`).
4. **Confusing pairs and non-confusing, simple, smooth, and semi-smooth classes**
   (`IsConfusingPair`, `IsNonConfusingTravelGroupoid`, `IsSimpleTravelGroupoid`,
   `IsSmoothTravelGroupoid`, `IsSemiSmoothTravelGroupoid`), finite path/reachability
   characterizations, connectedness of finite nonempty non-confusing travel graphs, and
   unconditional implications `smooth → semi-smooth → non-confusing`.
5. **Nontrivial benchmark witnesses**: `SimpleGraph.TravelGroupoidOn.top` on `⊤` (`Fin 3`) and
   `SimpleGraph.disjointTrianglesTravelGroupoid` on `K₃ ⊔ K₃` (`Bool × Fin 3`), strictly
   separating `IsTravelGroupoid` from `IsNonConfusingTravelGroupoid`.

## Main declarations

- `IsTravelGroupoid`, `IsTravelGroupoid.mul_self`, `IsTravelGroupoid.mul_eq_right_iff`,
  `IsTravelGroupoid.mul_eq_left_iff`, `IsTravelGroupoid.mul_mul_right_self`.
- `SimpleGraph.travelGraph`, `SimpleGraph.travelGraph_adj`, `SimpleGraph.travelGraph_adj_mul`,
  `SimpleGraph.TravelGroupoidOn`, `SimpleGraph.travelGroupoidOnEquiv`.
- `travelIter`, `SimpleGraph.travelIterWalk`, `SimpleGraph.isPath_copy_travelIterWalk`,
  `SimpleGraph.TravelGroupoidOn.iter`, `SimpleGraph.TravelGroupoidOn.iterWalk`.
- `IsConfusingPair`, `IsNonConfusingTravelGroupoid`, `IsSimpleTravelGroupoid`,
  `IsSmoothTravelGroupoid`, `IsSemiSmoothTravelGroupoid`,
  `IsSmoothTravelGroupoid.toIsSemiSmoothTravelGroupoid`,
  `IsSemiSmoothTravelGroupoid.toIsNonConfusingTravelGroupoid`.
- `SimpleGraph.NonConfusingTravelGroupoidOn`, `SimpleGraph.SimpleTravelGroupoidOn`,
  `SimpleGraph.SimpleNonConfusingTravelGroupoidOn`, `SimpleGraph.SmoothTravelGroupoidOn`,
  `SimpleGraph.SemiSmoothTravelGroupoidOn`.
- `SimpleGraph.TravelGroupoidOn.top`, `SimpleGraph.disjointTrianglesTravelGroupoid`,
  `SimpleGraph.exists_isTravelGroupoid_and_not_isNonConfusing_bool_prod_fin3`.

## References

* Diogo Kendy Matsumoto, *Travel groupoids on complete multipartite graphs*, arXiv:2412.05510
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Travel Groupoid Mixin and Basic Identities -/

/-- A magma `(V, *)` is a **travel groupoid** (Nebeský) if it satisfies `(t1)` `(u * v) * u = u`
for all `u, v : V` and `(t2)` `(u * v) * v = u → u = v` for all `u, v : V`. -/
class IsTravelGroupoid (V : Type*) [Mul V] : Prop where
  /-- Axiom `(t1)`: stepping from `u` toward `v` and then back toward `u` returns to `u`. -/
  mul_mul_self (u v : V) : (u * v) * u = u
  /-- Axiom `(t2)`: if two consecutive steps from `u` toward `v` land back at `u`, then `u = v`. -/
  eq_of_mul_mul_right {u v : V} : (u * v) * v = u → u = v

/-- Logical characterization of `IsTravelGroupoid` in terms of axioms `(t1)` and `(t2)`. -/
@[simp, grind =]
theorem isTravelGroupoid_iff {V : Type*} [Mul V] :
    IsTravelGroupoid V ↔
      (∀ u v : V, (u * v) * u = u) ∧ (∀ u v : V, (u * v) * v = u → u = v) :=
  ⟨fun h ↦ ⟨h.mul_mul_self, fun _ _ ↦ h.eq_of_mul_mul_right⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun {u v} ↦ h2 u v⟩⟩

section BasicIdentities

variable {V : Type*} [Mul V] [IsTravelGroupoid V]

attribute [grind =] IsTravelGroupoid.mul_mul_self

/-- Every travel groupoid is idempotent: `u * u = u` for all `u : V`. -/
@[simp, grind =]
theorem IsTravelGroupoid.mul_self (u : V) : u * u = u := by
  have hw : (u * u) * u = u := IsTravelGroupoid.mul_mul_self u u
  exact IsTravelGroupoid.eq_of_mul_mul_right (congrArg (· * u) hw)

/-- Symmetry of one-step reachability in a travel groupoid: `u * v = v ↔ v * u = u`. -/
theorem IsTravelGroupoid.mul_eq_right_iff {u v : V} : u * v = v ↔ v * u = u :=
  ⟨fun h ↦ by rw [← h, IsTravelGroupoid.mul_mul_self],
    fun h ↦ by rw [← h, IsTravelGroupoid.mul_mul_self]⟩

/-- Left-fixation rigidity in a travel groupoid: `u * v = u` holds if and only if `u = v`. -/
@[simp]
theorem IsTravelGroupoid.mul_eq_left_iff {u v : V} : u * v = u ↔ u = v :=
  ⟨fun h ↦ IsTravelGroupoid.eq_of_mul_mul_right (by rw [h, h]),
    fun h ↦ h ▸ IsTravelGroupoid.mul_self u⟩

/-- For distinct vertices `u ≠ v` in a travel groupoid, `u * v ≠ u`. -/
theorem IsTravelGroupoid.mul_ne_left {u v : V} (h : u ≠ v) : u * v ≠ u :=
  mt IsTravelGroupoid.mul_eq_left_iff.mp h

/-- Stepping from `u` toward `u * v` stabilizes at `u * v`: `u * (u * v) = u * v`. -/
@[simp, grind =]
theorem IsTravelGroupoid.mul_mul_right_self (u v : V) : u * (u * v) = u * v :=
  IsTravelGroupoid.mul_eq_right_iff.mpr (IsTravelGroupoid.mul_mul_self u v)

end BasicIdentities

/-- Binary multiplication in a travel groupoid is an idempotent operation (`Std.IdempotentOp`). -/
instance IsTravelGroupoid.instIdempotentOp (V : Type*) [Mul V] [IsTravelGroupoid V] :
    Std.IdempotentOp (· * · : V → V → V) :=
  ⟨IsTravelGroupoid.mul_self⟩

/-! ### 2. Associated Simple Graph and Bundled `TravelGroupoidOn` -/

namespace SimpleGraph

/-- The simple graph associated to a magma `(V, *)`, generated by the relation `u * v = v` on
distinct vertices. -/
def travelGraph (V : Type*) [Mul V] : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v ↦ u * v = v)

/-- Definitional expansion of `SimpleGraph.travelGraph`. -/
theorem travelGraph_def (V : Type*) [Mul V] :
    travelGraph V = SimpleGraph.fromRel (fun u v ↦ u * v = v) := rfl

/-- Decidable adjacency on `SimpleGraph.travelGraph V` whenever equality on `V` is decidable. -/
instance instDecidableRelTravelGraphAdj (V : Type*) [Mul V] [DecidableEq V] :
    DecidableRel (travelGraph V).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun u v : V ↦ u * v = v)).Adj)

/-- Adjacency in `SimpleGraph.travelGraph V` for an arbitrary `[Mul V]` magma. -/
@[grind =]
theorem travelGraph_adj_of_mul {V : Type*} [Mul V] {u v : V} :
    (travelGraph V).Adj u v ↔ u ≠ v ∧ (u * v = v ∨ v * u = u) := Iff.rfl

/-- Adjacency in the associated graph of a travel groupoid: `(travelGraph V).Adj u v` holds if and
only if `u ≠ v` and `u * v = v`. -/
@[simp, grind =]
theorem travelGraph_adj {V : Type*} [Mul V] [IsTravelGroupoid V] {u v : V} :
    (travelGraph V).Adj u v ↔ u ≠ v ∧ u * v = v := by
  rw [travelGraph_adj_of_mul, ← IsTravelGroupoid.mul_eq_right_iff (u := u) (v := v), or_self]

/-- In a travel groupoid, any distinct pair `u ≠ v` makes `u` adjacent to `u * v` in
`travelGraph V`. -/
theorem travelGraph_adj_mul {V : Type*} [Mul V] [IsTravelGroupoid V] {u v : V} (h : u ≠ v) :
    (travelGraph V).Adj u (u * v) :=
  travelGraph_adj.mpr ⟨(IsTravelGroupoid.mul_ne_left h).symm,
    IsTravelGroupoid.mul_mul_right_self u v⟩

/-- If `(V, *)` is a travel groupoid on `G` (`G = travelGraph V`), then `u` and `u * v` are
adjacent in `G` whenever `u ≠ v`. -/
theorem adj_mul_of_travelGraph_eq {V : Type*} [Mul V] [IsTravelGroupoid V] {G : SimpleGraph V}
    (hG : G = travelGraph V) {u v : V} (h : u ≠ v) : G.Adj u (u * v) :=
  hG ▸ travelGraph_adj_mul h

/-- For nontrivial `V`, the associated graph `travelGraph V` of a travel groupoid is non-empty
(`travelGraph V ≠ ⊥`). -/
theorem travelGraph_ne_bot_of_nontrivial (V : Type*) [Mul V] [IsTravelGroupoid V] [Nontrivial V] :
    travelGraph V ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ne_bot_iff_exists_adj.mpr ⟨u, u * v, travelGraph_adj_mul huv⟩

/-- A travel groupoid structure on a fixed simple graph `G : SimpleGraph V`, bundling a binary
operation `op : V → V → V` satisfying `(t1)` and `(t2)` whose associated graph equals `G`. -/
@[ext]
structure TravelGroupoidOn {V : Type*} (G : SimpleGraph V) where
  /-- The binary operation of the travel groupoid on `G`. -/
  op : V → V → V
  /-- Axiom `(t1)`: `(u * v) * u = u` for all `u, v : V`. -/
  op_op_self (u v : V) : op (op u v) u = u
  /-- Axiom `(t2)`: `(u * v) * v = u → u = v` for all `u, v : V`. -/
  eq_of_op_op_right {u v : V} : op (op u v) v = u → u = v
  /-- Edge compatibility: for `u ≠ v`, `G.Adj u v` holds if and only if `op u v = v`. -/
  adj_iff {u v : V} : u ≠ v → (G.Adj u v ↔ op u v = v)

namespace TravelGroupoidOn

section Basic

variable {V : Type*} {G : SimpleGraph V}

/-- Coercion of a bundled travel groupoid `T : G.TravelGroupoidOn` to `V → V → V`. -/
instance instCoeFun : CoeFun G.TravelGroupoidOn (fun _ ↦ V → V → V) := ⟨TravelGroupoidOn.op⟩

/-- Function-level extensionality for `TravelGroupoidOn`. -/
theorem ext_apply {T₁ T₂ : G.TravelGroupoidOn} (h : ∀ u v : V, T₁ u v = T₂ u v) : T₁ = T₂ :=
  TravelGroupoidOn.ext (funext fun u ↦ funext fun v ↦ h u v)

/-- The `Mul V` structure underlying `T : G.TravelGroupoidOn`. -/
@[instance_reducible]
def toMul (T : G.TravelGroupoidOn) : Mul V := ⟨T.op⟩

/-- Definitional evaluation of multiplication in `T.toMul`. -/
theorem toMul_mul (T : G.TravelGroupoidOn) (u v : V) :
    @HMul.hMul V V V (@instHMul V T.toMul) u v = T u v := rfl

/-- The `Mul V` instance `T.toMul` satisfies `IsTravelGroupoid V`. -/
theorem toMul_isTravelGroupoid (T : G.TravelGroupoidOn) : @IsTravelGroupoid V T.toMul :=
  @IsTravelGroupoid.mk V T.toMul T.op_op_self T.eq_of_op_op_right

@[simp, grind =]
theorem apply_apply_self (T : G.TravelGroupoidOn) (u v : V) : T (T u v) u = u :=
  T.op_op_self u v

@[simp, grind =]
theorem apply_self (T : G.TravelGroupoidOn) (u : V) : T u u = u :=
  @IsTravelGroupoid.mul_self V T.toMul T.toMul_isTravelGroupoid u

/-- Symmetry of `T u v = v` in a bundled travel groupoid: `T u v = v ↔ T v u = u`. -/
theorem apply_eq_right_iff (T : G.TravelGroupoidOn) {u v : V} : T u v = v ↔ T v u = u :=
  @IsTravelGroupoid.mul_eq_right_iff V T.toMul T.toMul_isTravelGroupoid u v

@[simp]
theorem apply_eq_left_iff (T : G.TravelGroupoidOn) {u v : V} : T u v = u ↔ u = v :=
  @IsTravelGroupoid.mul_eq_left_iff V T.toMul T.toMul_isTravelGroupoid u v

/-- For `u ≠ v`, `T u v ≠ u`. -/
theorem apply_ne_left (T : G.TravelGroupoidOn) {u v : V} (h : u ≠ v) : T u v ≠ u :=
  @IsTravelGroupoid.mul_ne_left V T.toMul T.toMul_isTravelGroupoid u v h

@[simp, grind =]
theorem apply_apply_right_self (T : G.TravelGroupoidOn) (u v : V) : T u (T u v) = T u v :=
  @IsTravelGroupoid.mul_mul_right_self V T.toMul T.toMul_isTravelGroupoid u v

/-- Adjacency in `G` characterized via `T`: `G.Adj u v ↔ u ≠ v ∧ T u v = v`. -/
theorem adj_iff_ne_and_apply_eq (T : G.TravelGroupoidOn) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ T u v = v := by
  obtain rfl | hne := eq_or_ne u v
  · simp
  · exact (T.adj_iff hne).trans (and_iff_right hne).symm

/-- For distinct vertices `u ≠ v`, `u` is adjacent in `G` to `T u v`. -/
theorem adj_apply (T : G.TravelGroupoidOn) {u v : V} (h : u ≠ v) : G.Adj u (T u v) :=
  (T.adj_iff (T.apply_ne_left h).symm).mpr (T.apply_apply_right_self u v)

/-- The associated graph of `T.toMul` recovers `G`. -/
theorem travelGraph_toMul (T : G.TravelGroupoidOn) : @travelGraph V T.toMul = G := by
  ext u v
  rw [@travelGraph_adj V T.toMul T.toMul_isTravelGroupoid, T.adj_iff_ne_and_apply_eq]
  rfl

end Basic

/-- Canonical bundled `TravelGroupoidOn` on `travelGraph V` arising from `[Mul V]
[IsTravelGroupoid V]`. -/
def ofTravelGraph (V : Type*) [Mul V] [IsTravelGroupoid V] : (travelGraph V).TravelGroupoidOn where
  op := (· * ·)
  op_op_self := IsTravelGroupoid.mul_mul_self
  eq_of_op_op_right := IsTravelGroupoid.eq_of_mul_mul_right
  adj_iff h := by simp [h]

@[simp, grind =]
theorem ofTravelGraph_apply (V : Type*) [Mul V] [IsTravelGroupoid V] (u v : V) :
    ofTravelGraph V u v = u * v := rfl

end TravelGroupoidOn

/-- Equivalence between bundled travel groupoids `G.TravelGroupoidOn` and binary operations
`m : Mul V` making `(V, m)` a travel groupoid with associated graph `G`. -/
def travelGroupoidOnEquiv {V : Type*} (G : SimpleGraph V) :
    G.TravelGroupoidOn ≃ { m : Mul V // @IsTravelGroupoid V m ∧ @travelGraph V m = G } where
  toFun T := ⟨T.toMul, T.toMul_isTravelGroupoid, T.travelGraph_toMul⟩
  invFun
    | ⟨m, htg, hG⟩ =>
      { op := m.mul
        op_op_self := htg.mul_mul_self
        eq_of_op_op_right := htg.eq_of_mul_mul_right
        adj_iff := fun h ↦ by
          rw [← hG, @travelGraph_adj V m htg]
          exact and_iff_right h }
  left_inv _ := rfl
  right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl

@[simp]
theorem travelGroupoidOnEquiv_apply_coe {V : Type*} (G : SimpleGraph V)
    (T : G.TravelGroupoidOn) : ((travelGroupoidOnEquiv G T) : Mul V) = T.toMul := by
  simp [travelGroupoidOnEquiv]

@[simp]
theorem travelGroupoidOnEquiv_symm_apply {V : Type*} (G : SimpleGraph V)
    (m : { m : Mul V // @IsTravelGroupoid V m ∧ @travelGraph V m = G }) (u v : V) :
    (travelGroupoidOnEquiv G).symm m u v = @HMul.hMul V V V (@instHMul V m.val) u v := by
  rcases m with ⟨⟨mul⟩, _, _⟩
  rfl

/-- There are finitely many travel groupoids on a graph over a finite vertex type. -/
instance instFiniteTravelGroupoidOn {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.TravelGroupoidOn :=
  Finite.of_injective TravelGroupoidOn.op fun _ _ ↦ TravelGroupoidOn.ext

/-- Noncomputable `Fintype` instance on `G.TravelGroupoidOn` for finite `V`. -/
noncomputable instance instFintypeTravelGroupoidOn {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype G.TravelGroupoidOn :=
  Fintype.ofFinite G.TravelGroupoidOn

end SimpleGraph

/-! ### 3. Iterated Operation `travelIter` and Walk / Path Construction -/

/-- Iterated right multiplication `u *^k v` in a magma `(V, *)`, defined by `travelIter u v 0 = u`
and `travelIter u v (i + 1) = travelIter u v i * v`. -/
def travelIter {V : Type*} [Mul V] (u v : V) : ℕ → V
  | 0 => u
  | i + 1 => travelIter u v i * v

/-- Recursive characterization of `travelIter`. -/
theorem travelIter_def {V : Type*} [Mul V] (u v : V) :
    ∀ k : ℕ, travelIter u v k = match k with | 0 => u | i + 1 => travelIter u v i * v
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem travelIter_zero {V : Type*} [Mul V] (u v : V) : travelIter u v 0 = u := rfl

@[simp, grind =]
theorem travelIter_succ {V : Type*} [Mul V] (u v : V) (i : ℕ) :
    travelIter u v (i + 1) = travelIter u v i * v := rfl

/-- One step of `travelIter` equals `u * v`. -/
theorem travelIter_one {V : Type*} [Mul V] (u v : V) : travelIter u v 1 = u * v := rfl

/-- Two steps of `travelIter` equal `(u * v) * v`. -/
theorem travelIter_two {V : Type*} [Mul V] (u v : V) : travelIter u v 2 = (u * v) * v := rfl

/-- `travelIter u v k` agrees with the `k`-fold iterate `(fun x ↦ x * v)^[k] u`. -/
theorem travelIter_eq_iterate {V : Type*} [Mul V] (u v : V) :
    ∀ k : ℕ, travelIter u v k = (fun x ↦ x * v)^[k] u
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply', ← travelIter_eq_iterate u v i, travelIter_succ]

/-- Addition law for `travelIter`: `i + j` steps from `u` toward `v` equal `j` steps toward `v`
starting from `travelIter u v i`. -/
theorem travelIter_add {V : Type*} [Mul V] (u v : V) (i : ℕ) :
    ∀ j : ℕ, travelIter u v (i + j) = travelIter (travelIter u v i) v j
  | 0 => rfl
  | j + 1 => by rw [← Nat.add_assoc, travelIter_succ, travelIter_add u v i j, travelIter_succ]

/-- Iterating toward `u` itself in a travel groupoid fixes `u` at every step `k`. -/
@[simp, grind =]
theorem travelIter_self {V : Type*} [Mul V] [IsTravelGroupoid V] (u : V) :
    ∀ k : ℕ, travelIter u u k = u
  | 0 => rfl
  | i + 1 => by simp [travelIter_self u i]

/-- Once `travelIter u v` reaches `v` at step `i`, it stays at `v` for all `j ≥ i`. -/
theorem travelIter_eq_right_of_le {V : Type*} [Mul V] [IsTravelGroupoid V] {u v : V} {i j : ℕ}
    (hi : travelIter u v i = v) (hij : i ≤ j) : travelIter u v j = v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [travelIter_add, hi, travelIter_self]

/-- Contrapositive of `travelIter_eq_right_of_le`: if `travelIter u v m ≠ v`, then
`travelIter u v i ≠ v` for every `i ≤ m`. -/
theorem travelIter_ne_right_of_le {V : Type*} [Mul V] [IsTravelGroupoid V] {u v : V} {i m : ℕ}
    (hm : travelIter u v m ≠ v) (him : i ≤ m) : travelIter u v i ≠ v :=
  fun hi ↦ hm (travelIter_eq_right_of_le hi him)

namespace SimpleGraph

namespace TravelGroupoidOn

/-- Iterated right operation `u *^k v` for a bundled travel groupoid `T : G.TravelGroupoidOn`. -/
def iter {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (u v : V) (k : ℕ) : V :=
  @travelIter V T.toMul u v k

/-- Definitional expansion of `TravelGroupoidOn.iter`. -/
theorem iter_def {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (u v : V) (k : ℕ) :
    T.iter u v k = @travelIter V T.toMul u v k := rfl

@[simp, grind =]
theorem iter_zero {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (u v : V) :
    T.iter u v 0 = u := rfl

@[simp, grind =]
theorem iter_succ {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (u v : V) (i : ℕ) :
    T.iter u v (i + 1) = T (T.iter u v i) v := rfl

@[simp, grind =]
theorem iter_self {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (u : V) (k : ℕ) :
    T.iter u u k = u :=
  @travelIter_self V T.toMul T.toMul_isTravelGroupoid u k

end TravelGroupoidOn

section IterWalk

variable {V : Type*} {G : SimpleGraph V} [Mul V] [IsTravelGroupoid V]

/-- Auxiliary walk of length `m` from `u` to `travelIter u v m` in `G` (`hG : G = travelGraph V`)
given that all strict prefix iterates `travelIter u v i` (`i < m`) differ from `v`. -/
def travelIterWalkAux (hG : G = travelGraph V) (u v : V) :
    (m : ℕ) → (∀ i < m, travelIter u v i ≠ v) → G.Walk u (travelIter u v m)
  | 0, _ => Walk.nil
  | m + 1, hall =>
    (travelIterWalkAux hG u v m fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)).concat
      (adj_mul_of_travelGraph_eq hG (hall m (Nat.lt_succ_self m)))

/-- Support of `SimpleGraph.travelIterWalkAux`. -/
theorem support_travelIterWalkAux (hG : G = travelGraph V) (u v : V) :
    ∀ (m : ℕ) (hall : ∀ i < m, travelIter u v i ≠ v),
      (travelIterWalkAux hG u v m hall).support = (List.range (m + 1)).map (travelIter u v)
  | 0, _ => rfl
  | m + 1, hall => by
    let p := travelIterWalkAux hG u v m fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
    let hadj := adj_mul_of_travelGraph_eq hG (hall m (Nat.lt_succ_self m))
    change (p.concat hadj).support = (List.range (m + 1 + 1)).map (travelIter u v)
    rw [Walk.support_concat, support_travelIterWalkAux hG u v m, List.range_succ (n := m + 1),
      List.map_append, List.map_singleton, travelIter_succ]

/-- Given a travel groupoid `(V, *)` on `G` (`hG : G = travelGraph V`), `1 ≤ k`, and
`travelIter u v (k - 1) ≠ v`, the sequence `u = travelIter u v 0, travelIter u v 1, ...,
travelIter u v k` forms a walk in `G` from `u` to `travelIter u v k` of length `k`. -/
def travelIterWalk (hG : G = travelGraph V) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : travelIter u v (k - 1) ≠ v) : G.Walk u (travelIter u v k) :=
  match k, hk, hne with
  | m + 1, _, hne =>
    travelIterWalkAux hG u v (m + 1) fun _ hi ↦
      travelIter_ne_right_of_le hne (Nat.le_of_lt_succ hi)

/-- Support of `SimpleGraph.travelIterWalk`: the visited vertex list is
`[travelIter u v 0, ..., travelIter u v k]`. -/
theorem support_travelIterWalk (hG : G = travelGraph V) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : travelIter u v (k - 1) ≠ v) :
    (travelIterWalk hG hk hne).support = (List.range (k + 1)).map (travelIter u v) := by
  rcases k with _ | m
  · omega
  · dsimp only [travelIterWalk]
    exact support_travelIterWalkAux hG u v (m + 1) _

/-- The walk `SimpleGraph.travelIterWalk hG hk hne` has length `k`. -/
@[simp, grind =]
theorem length_travelIterWalk (hG : G = travelGraph V) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : travelIter u v (k - 1) ≠ v) :
    (travelIterWalk hG hk hne).length = k := by
  have hlen := Walk.length_support (travelIterWalk hG hk hne)
  rw [support_travelIterWalk, List.length_map, List.length_range] at hlen
  omega

/-- For `i ≤ k`, the `i`-th vertex of `SimpleGraph.travelIterWalk hG hk hne` is
`travelIter u v i`. -/
theorem getVert_travelIterWalk (hG : G = travelGraph V) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : travelIter u v (k - 1) ≠ v) {i : ℕ} (hi : i ≤ k) :
    (travelIterWalk hG hk hne).getVert i = travelIter u v i := by
  have hi' : i ≤ (travelIterWalk hG hk hne).length := by simp [hi]
  rw [Walk.getVert_eq_support_getElem _ hi']
  simp [support_travelIterWalk]

private lemma travelIter_injOn_of_eq_right {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : travelIter u v (k - 1) ≠ v) (hend : travelIter u v k = v) :
    ∀ {i j : ℕ}, i ≤ k → j ≤ k → travelIter u v i = travelIter u v j → i = j := by
  have hlt_imp : ∀ {a b : ℕ}, a < b → b ≤ k → travelIter u v a ≠ travelIter u v b := by
    intro a b hab hbk heq
    have hstep : travelIter u v (a + (k - b)) = travelIter u v (b + (k - b)) := by
      rw [travelIter_add, travelIter_add, heq]
    have hbk_eq : b + (k - b) = k := by omega
    rw [hbk_eq, hend] at hstep
    have hle : a + (k - b) ≤ k - 1 := by omega
    exact hne (travelIter_eq_right_of_le hstep hle)
  intro i j hik hjk heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hlt_imp hij hjk heq).elim
  · rfl
  · exact (hlt_imp hji hik heq.symm).elim

/-- If `travelIter u v (k - 1) ≠ v` and `travelIter u v k = v` (`1 ≤ k`), then
`travelIterWalk hG hk hne` is a simple path in `G`. -/
theorem isPath_travelIterWalk (hG : G = travelGraph V) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : travelIter u v (k - 1) ≠ v) (hend : travelIter u v k = v) :
    (travelIterWalk hG hk hne).IsPath := by
  rw [Walk.isPath_def, support_travelIterWalk, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact travelIter_injOn_of_eq_right hk hne hend (by omega) (by omega) heq

/-- If `travelIter u v (k - 1) ≠ v` and `hend : travelIter u v k = v` (`1 ≤ k`), then copying the
endpoint of `travelIterWalk hG hk hne` along `hend` yields a `u`-`v` path in `G`. -/
theorem isPath_copy_travelIterWalk (hG : G = travelGraph V) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : travelIter u v (k - 1) ≠ v) (hend : travelIter u v k = v) :
    ((travelIterWalk hG hk hne).copy rfl hend).IsPath :=
  (Walk.isPath_copy _ rfl hend).mpr (isPath_travelIterWalk hG hk hne hend)

end IterWalk

namespace TravelGroupoidOn

section IterWalk

variable {V : Type*} {G : SimpleGraph V}

/-- Bundled walk in `G` from `u` to `T.iter u v k` induced by `T : G.TravelGroupoidOn` when
`1 ≤ k` and `T.iter u v (k - 1) ≠ v`. -/
def iterWalk (T : G.TravelGroupoidOn) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : T.iter u v (k - 1) ≠ v) : G.Walk u (T.iter u v k) :=
  @travelIterWalk V G T.toMul T.toMul_isTravelGroupoid T.travelGraph_toMul.symm u v k hk hne

@[simp, grind =]
theorem length_iterWalk (T : G.TravelGroupoidOn) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : T.iter u v (k - 1) ≠ v) :
    (T.iterWalk hk hne).length = k :=
  @length_travelIterWalk V G T.toMul T.toMul_isTravelGroupoid T.travelGraph_toMul.symm u v k hk hne

/-- Support of `TravelGroupoidOn.iterWalk`. -/
theorem support_iterWalk (T : G.TravelGroupoidOn) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : T.iter u v (k - 1) ≠ v) :
    (T.iterWalk hk hne).support = (List.range (k + 1)).map (T.iter u v) :=
  @support_travelIterWalk V G T.toMul T.toMul_isTravelGroupoid T.travelGraph_toMul.symm u v k hk hne

/-- Vertex evaluation on `TravelGroupoidOn.iterWalk` for `i ≤ k`. -/
theorem getVert_iterWalk (T : G.TravelGroupoidOn) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : T.iter u v (k - 1) ≠ v) {i : ℕ} (hi : i ≤ k) :
    (T.iterWalk hk hne).getVert i = T.iter u v i :=
  @getVert_travelIterWalk V G T.toMul T.toMul_isTravelGroupoid T.travelGraph_toMul.symm u v k hk
    hne i hi

/-- Path property for `TravelGroupoidOn.iterWalk` when `T.iter u v k = v`. -/
theorem isPath_copy_iterWalk (T : G.TravelGroupoidOn) {u v : V} {k : ℕ} (hk : 1 ≤ k)
    (hne : T.iter u v (k - 1) ≠ v) (hend : T.iter u v k = v) :
    ((T.iterWalk hk hne).copy rfl hend).IsPath :=
  @isPath_copy_travelIterWalk V G T.toMul T.toMul_isTravelGroupoid T.travelGraph_toMul.symm u v k
    hk hne hend

end IterWalk

end TravelGroupoidOn

end SimpleGraph

/-! ### 4. Confusing Pairs, Non-Confusing, Simple, Smooth, and Semi-Smooth Classes -/

/-- An ordered pair `(u, v)` in `(V, *)` is a **confusing pair** if `u ≠ v` and there exists
`i ≥ 3` such that `travelIter u v i = u`. -/
def IsConfusingPair {V : Type*} [Mul V] (u v : V) : Prop :=
  u ≠ v ∧ ∃ i ≥ 3, travelIter u v i = u

/-- Definitional expansion of `IsConfusingPair`. -/
theorem isConfusingPair_def {V : Type*} [Mul V] (u v : V) :
    IsConfusingPair u v = (u ≠ v ∧ ∃ i ≥ 3, travelIter u v i = u) := rfl

@[simp, grind =]
theorem isConfusingPair_iff {V : Type*} [Mul V] (u v : V) :
    IsConfusingPair u v ↔ u ≠ v ∧ ∃ i ≥ 3, travelIter u v i = u := Iff.rfl

/-- In a travel groupoid, axioms `(t1)` and `(t2)` rule out `travelIter u v 1 = u` and
`travelIter u v 2 = u` for `u ≠ v`, so `IsConfusingPair u v` is equivalent to `u ≠ v` together
with `∃ i ≥ 1, travelIter u v i = u`. -/
theorem isConfusingPair_iff_exists_pos {V : Type*} [Mul V] [IsTravelGroupoid V] {u v : V} :
    IsConfusingPair u v ↔ u ≠ v ∧ ∃ i ≥ 1, travelIter u v i = u := by
  refine ⟨fun ⟨hne, i, hi3, heq⟩ ↦ ⟨hne, i, by omega, heq⟩, fun ⟨hne, i, hi1, heq⟩ ↦ ⟨hne, ?_⟩⟩
  rcases i with _ | _ | _ | j
  · omega
  · exact (hne (IsTravelGroupoid.mul_eq_left_iff.mp heq)).elim
  · exact (hne (IsTravelGroupoid.eq_of_mul_mul_right heq)).elim
  · exact ⟨j + 3, by omega, heq⟩

/-- A travel groupoid `(V, *)` is **non-confusing** if it has no confusing pair `(u, v)`. -/
class IsNonConfusingTravelGroupoid (V : Type*) [Mul V] : Prop extends IsTravelGroupoid V where
  /-- Absence of confusing pairs in `(V, *)`. -/
  not_isConfusingPair {u v : V} : ¬ IsConfusingPair u v

/-- Logical characterization of `IsNonConfusingTravelGroupoid`. -/
@[simp, grind =]
theorem isNonConfusingTravelGroupoid_iff {V : Type*} [Mul V] :
    IsNonConfusingTravelGroupoid V ↔ IsTravelGroupoid V ∧ ∀ u v : V, ¬ IsConfusingPair u v :=
  ⟨fun h ↦ ⟨h.toIsTravelGroupoid, fun _ _ ↦ h.not_isConfusingPair⟩,
    fun ⟨h1, h2⟩ ↦ { toIsTravelGroupoid := h1, not_isConfusingPair := h2 _ _ }⟩

/-- In a non-confusing travel groupoid, for `u ≠ v` and `i ≥ 1`, `travelIter u v i ≠ u`. -/
theorem IsNonConfusingTravelGroupoid.travelIter_ne_left {V : Type*} [Mul V]
    [IsNonConfusingTravelGroupoid V] {u v : V} (h : u ≠ v) {i : ℕ} (hi : 1 ≤ i) :
    travelIter u v i ≠ u :=
  fun heq ↦ IsNonConfusingTravelGroupoid.not_isConfusingPair
    (isConfusingPair_iff_exists_pos.mpr ⟨h, i, hi, heq⟩)

private lemma travelIter_mul_period {V : Type*} [Mul V] {u v : V} {d : ℕ}
    (hd : travelIter u v d = u) : ∀ m : ℕ, travelIter u v (m * d) = u
  | 0 => by simp
  | m + 1 => by rw [Nat.succ_mul, travelIter_add, travelIter_mul_period hd m, hd]

/-- Any travel groupoid in which every distinct pair `u ≠ v` reaches `v` in finitely many positive
steps `travelIter u v k = v` is non-confusing (without any finiteness assumption on `V`). -/
theorem isNonConfusingTravelGroupoid_of_forall_exists_travelIter_eq {V : Type*} [Mul V]
    [IsTravelGroupoid V] (h : ∀ u v : V, u ≠ v → ∃ k ≥ 1, travelIter u v k = v) :
    IsNonConfusingTravelGroupoid V where
  not_isConfusingPair := fun {u v} ⟨hne, d, hd3, hd⟩ ↦ by
    obtain ⟨k, _, hk⟩ := h u v hne
    have hkd_u : travelIter u v (k * d) = u := travelIter_mul_period hd k
    have hkd_v : travelIter u v (k * d) = v :=
      travelIter_eq_right_of_le hk (Nat.le_mul_of_pos_right k (by omega))
    exact hne (hkd_u.symm.trans hkd_v)

/-- On a finite vertex type `V`, a travel groupoid `(V, *)` is non-confusing if and only if for all
distinct `u ≠ v`, there exists `k ≥ 1` such that `travelIter u v k = v`. -/
theorem isNonConfusingTravelGroupoid_iff_forall_exists_travelIter_eq {V : Type*} [Finite V]
    [Mul V] [IsTravelGroupoid V] :
    IsNonConfusingTravelGroupoid V ↔ ∀ u v : V, u ≠ v → ∃ k ≥ 1, travelIter u v k = v := by
  refine ⟨fun hnc u v huv ↦ ?_, isNonConfusingTravelGroupoid_of_forall_exists_travelIter_eq⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ travelIter u v n)
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by omega)
  have hj_add : i + (j - i) = j := by omega
  have hperiod : travelIter (travelIter u v i) v (j - i) = travelIter u v i := by
    rw [← travelIter_add, hj_add, hij_eq]
  have hwi : travelIter u v i = v := by
    by_contra hwne
    exact hnc.not_isConfusingPair
      (isConfusingPair_iff_exists_pos.mpr ⟨hwne, j - i, by omega, hperiod⟩)
  rcases eq_or_ne i 0 with rfl | hi0
  · exact (huv hwi).elim
  · exact ⟨i, by omega, hwi⟩

namespace SimpleGraph

/-- Path characterization of finite non-confusing travel groupoids: on a finite vertex type `V`, a
travel groupoid `(V, *)` on `G` (`hG : G = travelGraph V`) is non-confusing if and only if for
every `u ≠ v` there exists `k ≥ 1` such that the `travelIter` sequence from `u` to `v` is a simple
`u`-`v` path in `G`. -/
theorem isNonConfusingTravelGroupoid_iff_forall_exists_isPath {V : Type*} [Finite V] [Mul V]
    [IsTravelGroupoid V] {G : SimpleGraph V} (hG : G = travelGraph V) :
    IsNonConfusingTravelGroupoid V ↔
      ∀ u v : V, u ≠ v →
        ∃ (k : ℕ) (hk : 1 ≤ k) (hne : travelIter u v (k - 1) ≠ v) (hend : travelIter u v k = v),
          ((travelIterWalk hG hk hne).copy rfl hend).IsPath := by
  classical
  rw [isNonConfusingTravelGroupoid_iff_forall_exists_travelIter_eq]
  refine ⟨fun hall u v huv ↦ ?_, fun hall u v huv ↦ ?_⟩
  · have hex : ∃ m : ℕ, travelIter u v m = v := by
      obtain ⟨k, _, hk⟩ := hall u v huv
      exact ⟨k, hk⟩
    let k := Nat.find hex
    have hend : travelIter u v k = v := Nat.find_spec hex
    have hk0 : k ≠ 0 := fun h0 ↦ huv (by simpa [k, h0] using hend)
    have hk : 1 ≤ k := by omega
    have hne : travelIter u v (k - 1) ≠ v := Nat.find_min hex (by omega)
    exact ⟨k, hk, hne, hend, isPath_copy_travelIterWalk hG hk hne hend⟩
  · obtain ⟨k, hk, _, hend, _⟩ := hall u v huv
    exact ⟨k, hk, hend⟩

/-- The associated graph of a finite nonempty non-confusing travel groupoid is connected. -/
theorem connected_travelGraph_of_isNonConfusing (V : Type*) [Finite V] [Nonempty V] [Mul V]
    [IsNonConfusingTravelGroupoid V] : (travelGraph V).Connected where
  preconnected u v := by
    obtain rfl | huv := eq_or_ne u v
    · exact Reachable.rfl
    · obtain ⟨k, hk, hne, hend, -⟩ :=
        (isNonConfusingTravelGroupoid_iff_forall_exists_isPath (G := travelGraph V) rfl).mp
          inferInstance u v huv
      exact ⟨(travelIterWalk rfl hk hne).copy rfl hend⟩

end SimpleGraph

/-- A travel groupoid `(V, *)` is **simple** if it satisfies `(t3)`: whenever `v * u ≠ u`,
`u * (v * u) = u * v`. -/
class IsSimpleTravelGroupoid (V : Type*) [Mul V] : Prop extends IsTravelGroupoid V where
  /-- Axiom `(t3)`: if `v * u ≠ u`, then `u * (v * u) = u * v`. -/
  mul_mul_of_mul_ne {u v : V} : v * u ≠ u → u * (v * u) = u * v

/-- Logical characterization of `IsSimpleTravelGroupoid`. -/
@[simp, grind =]
theorem isSimpleTravelGroupoid_iff {V : Type*} [Mul V] :
    IsSimpleTravelGroupoid V ↔
      IsTravelGroupoid V ∧ ∀ u v : V, v * u ≠ u → u * (v * u) = u * v :=
  ⟨fun h ↦ ⟨h.toIsTravelGroupoid, fun _ _ ↦ h.mul_mul_of_mul_ne⟩,
    fun ⟨h1, h2⟩ ↦ { toIsTravelGroupoid := h1, mul_mul_of_mul_ne := fun h ↦ h2 _ _ h }⟩

/-- A travel groupoid `(V, *)` is **smooth** if it satisfies `(t4)`: whenever `u * v = u * w`,
`u * (w * v) = u * v`. -/
class IsSmoothTravelGroupoid (V : Type*) [Mul V] : Prop extends IsTravelGroupoid V where
  /-- Axiom `(t4)`: if `u * v = u * w`, then `u * (w * v) = u * v`. -/
  mul_mul_of_mul_eq {u v w : V} : u * v = u * w → u * (w * v) = u * v

/-- Logical characterization of `IsSmoothTravelGroupoid`. -/
@[simp, grind =]
theorem isSmoothTravelGroupoid_iff {V : Type*} [Mul V] :
    IsSmoothTravelGroupoid V ↔
      IsTravelGroupoid V ∧ ∀ u v w : V, u * v = u * w → u * (w * v) = u * v :=
  ⟨fun h ↦ ⟨h.toIsTravelGroupoid, fun _ _ _ ↦ h.mul_mul_of_mul_eq⟩,
    fun ⟨h1, h2⟩ ↦ { toIsTravelGroupoid := h1, mul_mul_of_mul_eq := fun h ↦ h2 _ _ _ h }⟩

/-- A travel groupoid `(V, *)` is **semi-smooth** if it satisfies `(t5)`: whenever `u * v = u * w`,
either `u * (v * w) = u * v` or `u * ((v * w) * w) = u * v`. -/
class IsSemiSmoothTravelGroupoid (V : Type*) [Mul V] : Prop extends IsTravelGroupoid V where
  /-- Axiom `(t5)`: if `u * v = u * w`, then `u * (v * w) = u * v` or
  `u * ((v * w) * w) = u * v`. -/
  mul_mul_or_of_mul_eq {u v w : V} :
    u * v = u * w → u * (v * w) = u * v ∨ u * ((v * w) * w) = u * v

/-- Logical characterization of `IsSemiSmoothTravelGroupoid`. -/
@[simp, grind =]
theorem isSemiSmoothTravelGroupoid_iff {V : Type*} [Mul V] :
    IsSemiSmoothTravelGroupoid V ↔
      IsTravelGroupoid V ∧
        ∀ u v w : V, u * v = u * w → u * (v * w) = u * v ∨ u * ((v * w) * w) = u * v :=
  ⟨fun h ↦ ⟨h.toIsTravelGroupoid, fun _ _ _ ↦ h.mul_mul_or_of_mul_eq⟩,
    fun ⟨h1, h2⟩ ↦ { toIsTravelGroupoid := h1, mul_mul_or_of_mul_eq := fun h ↦ h2 _ _ _ h }⟩

/-- Every smooth travel groupoid is semi-smooth: applying `(t4)` with `v` and `w` swapped yields
the left disjunct of `(t5)`. -/
instance IsSmoothTravelGroupoid.toIsSemiSmoothTravelGroupoid (V : Type*) [Mul V]
    [IsSmoothTravelGroupoid V] : IsSemiSmoothTravelGroupoid V where
  mul_mul_or_of_mul_eq h := Or.inl <| by
    rw [IsSmoothTravelGroupoid.mul_mul_of_mul_eq h.symm, h]

/-- Every semi-smooth travel groupoid is non-confusing, without any finiteness assumption on `V`. -/
instance IsSemiSmoothTravelGroupoid.toIsNonConfusingTravelGroupoid (V : Type*) [Mul V]
    [IsSemiSmoothTravelGroupoid V] : IsNonConfusingTravelGroupoid V where
  not_isConfusingPair := fun {u v} ⟨huv, k, hk3, hk⟩ ↦ by
    have hdesc : ∀ d : ℕ, ∀ m : ℕ, d = k - m → 1 ≤ m → m ≤ k →
        u * travelIter u v m = u * v → False := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro m hd hm1 hmk hmul
        by_cases hmk_eq : m = k
        · subst hmk_eq
          rw [hk, IsTravelGroupoid.mul_self] at hmul
          exact huv (IsTravelGroupoid.mul_eq_left_iff.mp hmul.symm)
        · by_cases hmk1 : m = k - 1
          · have hsucc : (k - 1) + 1 = k := by omega
            have hwv : travelIter u v m * v = u := by
              rw [hmk1, ← travelIter_succ, hsucc, hk]
            have hwu : travelIter u v m * u = u := by
              calc
                travelIter u v m * u = travelIter u v m * (travelIter u v m * v) := by rw [hwv]
                _ = travelIter u v m * v := IsTravelGroupoid.mul_mul_right_self _ _
                _ = u := hwv
            have huw : u * travelIter u v m = travelIter u v m :=
              IsTravelGroupoid.mul_eq_right_iff.mpr hwu
            have hw_eq : travelIter u v m = u * v := huw.symm.trans hmul
            rw [hw_eq] at hwv
            exact huv (IsTravelGroupoid.eq_of_mul_mul_right hwv)
          · rcases IsSemiSmoothTravelGroupoid.mul_mul_or_of_mul_eq hmul with h1 | h2
            · rw [hmul, ← travelIter_succ] at h1
              exact ih (k - (m + 1)) (by omega) (m + 1) rfl (by omega) (by omega) h1
            · rw [hmul, ← travelIter_succ, ← travelIter_succ] at h2
              exact ih (k - (m + 2)) (by omega) (m + 2) rfl (by omega) (by omega) h2
    exact hdesc (k - 1) 1 rfl (by omega) (by omega) (IsTravelGroupoid.mul_mul_right_self u v)

namespace SimpleGraph

namespace TravelGroupoidOn

section Subclasses

variable {V : Type*} {G : SimpleGraph V}

/-- Bundled non-confusing predicate on `T : G.TravelGroupoidOn`. -/
def IsNonConfusing (T : G.TravelGroupoidOn) : Prop := @IsNonConfusingTravelGroupoid V T.toMul

/-- Definitional expansion of `TravelGroupoidOn.IsNonConfusing`. -/
theorem isNonConfusing_def (T : G.TravelGroupoidOn) :
    T.IsNonConfusing = @IsNonConfusingTravelGroupoid V T.toMul := rfl

@[simp, grind =]
theorem isNonConfusing_iff (T : G.TravelGroupoidOn) :
    T.IsNonConfusing ↔ ∀ u v : V, u ≠ v → ∀ i ≥ 3, T.iter u v i ≠ u := by
  rw [isNonConfusing_def, @isNonConfusingTravelGroupoid_iff V T.toMul,
    and_iff_right T.toMul_isTravelGroupoid]
  simp [IsConfusingPair, TravelGroupoidOn.iter]

/-- Finite reachability characterization of `TravelGroupoidOn.IsNonConfusing`. -/
theorem isNonConfusing_iff_forall_exists_iter_eq [Finite V] (T : G.TravelGroupoidOn) :
    T.IsNonConfusing ↔ ∀ u v : V, u ≠ v → ∃ k ≥ 1, T.iter u v k = v :=
  @isNonConfusingTravelGroupoid_iff_forall_exists_travelIter_eq V _ T.toMul T.toMul_isTravelGroupoid

/-- Bundled simplicity predicate `(t3)` on `T : G.TravelGroupoidOn`. -/
def IsSimple (T : G.TravelGroupoidOn) : Prop := @IsSimpleTravelGroupoid V T.toMul

/-- Definitional expansion of `TravelGroupoidOn.IsSimple`. -/
theorem isSimple_def (T : G.TravelGroupoidOn) :
    T.IsSimple = @IsSimpleTravelGroupoid V T.toMul := rfl

@[simp, grind =]
theorem isSimple_iff (T : G.TravelGroupoidOn) :
    T.IsSimple ↔ ∀ u v : V, T v u ≠ u → T u (T v u) = T u v := by
  rw [isSimple_def, @isSimpleTravelGroupoid_iff V T.toMul]
  exact and_iff_right T.toMul_isTravelGroupoid

/-- Bundled smoothness predicate `(t4)` on `T : G.TravelGroupoidOn`. -/
def IsSmooth (T : G.TravelGroupoidOn) : Prop := @IsSmoothTravelGroupoid V T.toMul

/-- Definitional expansion of `TravelGroupoidOn.IsSmooth`. -/
theorem isSmooth_def (T : G.TravelGroupoidOn) :
    T.IsSmooth = @IsSmoothTravelGroupoid V T.toMul := rfl

@[simp, grind =]
theorem isSmooth_iff (T : G.TravelGroupoidOn) :
    T.IsSmooth ↔ ∀ u v w : V, T u v = T u w → T u (T w v) = T u v := by
  rw [isSmooth_def, @isSmoothTravelGroupoid_iff V T.toMul]
  exact and_iff_right T.toMul_isTravelGroupoid

/-- Bundled semi-smoothness predicate `(t5)` on `T : G.TravelGroupoidOn`. -/
def IsSemiSmooth (T : G.TravelGroupoidOn) : Prop := @IsSemiSmoothTravelGroupoid V T.toMul

/-- Definitional expansion of `TravelGroupoidOn.IsSemiSmooth`. -/
theorem isSemiSmooth_def (T : G.TravelGroupoidOn) :
    T.IsSemiSmooth = @IsSemiSmoothTravelGroupoid V T.toMul := rfl

@[simp, grind =]
theorem isSemiSmooth_iff (T : G.TravelGroupoidOn) :
    T.IsSemiSmooth ↔
      ∀ u v w : V, T u v = T u w → T u (T v w) = T u v ∨ T u (T (T v w) w) = T u v := by
  rw [isSemiSmooth_def, @isSemiSmoothTravelGroupoid_iff V T.toMul]
  exact and_iff_right T.toMul_isTravelGroupoid

/-- Every smooth bundled travel groupoid on `G` is semi-smooth. -/
theorem IsSmooth.isSemiSmooth {T : G.TravelGroupoidOn} (h : T.IsSmooth) : T.IsSemiSmooth :=
  @IsSmoothTravelGroupoid.toIsSemiSmoothTravelGroupoid V T.toMul h

/-- Every semi-smooth bundled travel groupoid on `G` is non-confusing. -/
theorem IsSemiSmooth.isNonConfusing {T : G.TravelGroupoidOn} (h : T.IsSemiSmooth) :
    T.IsNonConfusing :=
  @IsSemiSmoothTravelGroupoid.toIsNonConfusingTravelGroupoid V T.toMul h

/-- Every smooth bundled travel groupoid on `G` is non-confusing. -/
theorem IsSmooth.isNonConfusing {T : G.TravelGroupoidOn} (h : T.IsSmooth) : T.IsNonConfusing :=
  h.isSemiSmooth.isNonConfusing

end Subclasses
end TravelGroupoidOn

/-- Subtype of non-confusing travel groupoids on `G`. -/
abbrev NonConfusingTravelGroupoidOn {V : Type*} (G : SimpleGraph V) : Type _ :=
  { T : G.TravelGroupoidOn // T.IsNonConfusing }

/-- Subtype of simple travel groupoids on `G`. -/
abbrev SimpleTravelGroupoidOn {V : Type*} (G : SimpleGraph V) : Type _ :=
  { T : G.TravelGroupoidOn // T.IsSimple }

/-- Subtype of simple non-confusing travel groupoids on `G`. -/
abbrev SimpleNonConfusingTravelGroupoidOn {V : Type*} (G : SimpleGraph V) : Type _ :=
  { T : G.TravelGroupoidOn // T.IsSimple ∧ T.IsNonConfusing }

/-- Subtype of smooth travel groupoids on `G`. -/
abbrev SmoothTravelGroupoidOn {V : Type*} (G : SimpleGraph V) : Type _ :=
  { T : G.TravelGroupoidOn // T.IsSmooth }

/-- Subtype of semi-smooth travel groupoids on `G`. -/
abbrev SemiSmoothTravelGroupoidOn {V : Type*} (G : SimpleGraph V) : Type _ :=
  { T : G.TravelGroupoidOn // T.IsSemiSmooth }

/-- Noncomputable `Fintype` on `G.NonConfusingTravelGroupoidOn` for finite `V`. -/
noncomputable instance instFintypeNonConfusingTravelGroupoidOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype G.NonConfusingTravelGroupoidOn := Fintype.ofFinite _

/-- Noncomputable `Fintype` on `G.SimpleTravelGroupoidOn` for finite `V`. -/
noncomputable instance instFintypeSimpleTravelGroupoidOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype G.SimpleTravelGroupoidOn := Fintype.ofFinite _

/-- Noncomputable `Fintype` on `G.SimpleNonConfusingTravelGroupoidOn` for finite `V`. -/
noncomputable instance instFintypeSimpleNonConfusingTravelGroupoidOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype G.SimpleNonConfusingTravelGroupoidOn := Fintype.ofFinite _

/-- Noncomputable `Fintype` on `G.SmoothTravelGroupoidOn` for finite `V`. -/
noncomputable instance instFintypeSmoothTravelGroupoidOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype G.SmoothTravelGroupoidOn := Fintype.ofFinite _

/-- Noncomputable `Fintype` on `G.SemiSmoothTravelGroupoidOn` for finite `V`. -/
noncomputable instance instFintypeSemiSmoothTravelGroupoidOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype G.SemiSmoothTravelGroupoidOn := Fintype.ofFinite _

/-! ### 5. Domain-Authentic Nontrivial Benchmark Witnesses -/

namespace TravelGroupoidOn

/-- The right-zero travel groupoid `u * v = v` on the complete graph `⊤ : SimpleGraph V`. -/
def top (V : Type*) : (⊤ : SimpleGraph V).TravelGroupoidOn where
  op _ v := v
  op_op_self _ _ := rfl
  eq_of_op_op_right h := h.symm
  adj_iff h := by simp [h]

@[simp, grind =]
theorem top_apply (V : Type*) (u v : V) : TravelGroupoidOn.top V u v = v := rfl

/-- The right-zero travel groupoid on `⊤ : SimpleGraph V` is smooth. -/
theorem isSmooth_top (V : Type*) : (TravelGroupoidOn.top V).IsSmooth := by simp

/-- The right-zero travel groupoid on `⊤ : SimpleGraph V` is simple. -/
theorem isSimple_top (V : Type*) : (TravelGroupoidOn.top V).IsSimple := by simp

/-- The right-zero travel groupoid on `⊤ : SimpleGraph V` is non-confusing. -/
theorem isNonConfusing_top (V : Type*) : (TravelGroupoidOn.top V).IsNonConfusing :=
  (isSmooth_top V).isNonConfusing

end TravelGroupoidOn

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the right-zero operation on `Fin 3` forms a smooth,
simple, and non-confusing travel groupoid on `⊤ : SimpleGraph (Fin 3)`. -/
theorem exists_isSmooth_isSimple_isNonConfusing_fin3 :
    ∃ T : (⊤ : SimpleGraph (Fin 3)).TravelGroupoidOn,
      T.IsSmooth ∧ T.IsSimple ∧ T.IsNonConfusing :=
  ⟨TravelGroupoidOn.top (Fin 3), TravelGroupoidOn.isSmooth_top (Fin 3),
    TravelGroupoidOn.isSimple_top (Fin 3), TravelGroupoidOn.isNonConfusing_top (Fin 3)⟩

/-- Disjoint union `K₃ ⊔ K₃` of two triangles on `Bool × Fin 3`: two vertices are adjacent if and
only if they lie in the same `Bool` component and have distinct `Fin 3` indices. -/
def disjointTrianglesGraph : SimpleGraph (Bool × Fin 3) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

@[simp, grind =]
theorem disjointTrianglesGraph_adj {x y : Bool × Fin 3} :
    disjointTrianglesGraph.Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := Iff.rfl

/-- Canonical confusing travel groupoid on the disconnected graph `K₃ ⊔ K₃` (`Bool × Fin 3`),
acting as `u * v = v` within each triangle and cycling `(b, i) * (b', j) = (b, i + 1)` across
distinct components. -/
def disjointTrianglesTravelGroupoid : disjointTrianglesGraph.TravelGroupoidOn where
  op x y := if x.1 = y.1 then (x.1, y.2) else (x.1, x.2 + 1)
  op_op_self x y := by
    rcases x with ⟨b, i⟩
    rcases y with ⟨b', j⟩
    by_cases h : b = b' <;> simp [h]
  eq_of_op_op_right {x y} h := by
    rcases x with ⟨b, i⟩
    rcases y with ⟨b', j⟩
    by_cases hb : b = b'
    · subst hb
      simpa using h.symm
    · simp only [hb, ↓reduceIte, Prod.mk.injEq, true_and] at h
      exfalso
      revert i h
      decide
  adj_iff {x y} hne := by
    rcases x with ⟨b, i⟩
    rcases y with ⟨b', j⟩
    by_cases hb : b = b'
    · subst hb
      have hij : i ≠ j := fun heq ↦ hne (Prod.ext rfl heq)
      simp [hij]
    · simp [hb]

@[simp]
theorem disjointTrianglesTravelGroupoid_apply (x y : Bool × Fin 3) :
    disjointTrianglesTravelGroupoid x y =
      if x.1 = y.1 then (x.1, y.2) else (x.1, x.2 + 1) := rfl

/-- The ordered pair `((false, 0), (true, 0))` has period `3` under
`disjointTrianglesTravelGroupoid`, forming a confusing pair; hence `IsTravelGroupoid` strictly
generalizes `IsNonConfusingTravelGroupoid` even on finite vertex sets. -/
theorem exists_isTravelGroupoid_and_not_isNonConfusing_bool_prod_fin3 :
    ∃ m : Mul (Bool × Fin 3),
      @IsTravelGroupoid (Bool × Fin 3) m ∧
        @travelGraph (Bool × Fin 3) m = disjointTrianglesGraph ∧
        @IsConfusingPair (Bool × Fin 3) m (false, 0) (true, 0) ∧
        ¬ @IsNonConfusingTravelGroupoid (Bool × Fin 3) m := by
  let T := disjointTrianglesTravelGroupoid
  have hconf : @IsConfusingPair (Bool × Fin 3) T.toMul (false, 0) (true, 0) := by
    refine ⟨by decide, 3, le_rfl, ?_⟩
    change T (T (T (false, 0) (true, 0)) (true, 0)) (true, 0) = (false, 0)
    decide
  exact ⟨T.toMul, T.toMul_isTravelGroupoid, T.travelGraph_toMul, hconf,
    fun hnc ↦ @IsNonConfusingTravelGroupoid.not_isConfusingPair (Bool × Fin 3) T.toMul hnc _ _
      hconf⟩

end SimpleGraph
