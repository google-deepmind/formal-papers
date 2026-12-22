module

public import PaperLib.Combinatorics.Quiver.Noetherian.MaximalPath

import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.Fintype.Pi

/-!
# Höinghaus–Richter Ray–Cycle Decomposition and the Finite-Vertex Criterion

This module develops quiver isomorphisms, the standard infinite ray quiver `NatRay`, reachable
forward path components `PathComponent`, arrow deletion `deleteArrows`, induced subquivers
`Induced`, the Höinghaus–Richter ray–cycle decomposition theorem for Noetherian outgoing path
posets, and the finite-vertex characterization of left Noetherian quivers:

1. **Quiver isomorphisms (`Quiver.Equiv`)**: vertex and arrow equivalences inducing star and costar
   equivalences and preserving sources and sinks.
2. **Standard infinite ray quiver (`Quiver.NatRay`)**: `0 → 1 → 2 → ⋯` on `ℕ`, unique outgoing
   stars, unique source `0`, and absence of oriented cycles.
3. **Path components, arrow deletion, and induced subquivers (`Quiver.PathComponent`,
   `Quiver.deleteArrows`, `Quiver.Induced`)**: canonical order isomorphism
   `OutPath (PathComponent V x) (PathComponent.base V x) ≃o OutPath V x`.
4. **Höinghaus–Richter ray–cycle decomposition**:
   `Order.IsNoetherianPoset (OutPath V x)` holds iff deleting finitely many cut arrows from
   `PathComponent V x` decomposes it into a finite cycle-rigid core `Q⁰` and finitely many
   infinite rays `Q¹ ∐ ⋯ ∐ Qⁿ` isomorphic to `NatRay`.
5. **Finite-vertex criterion**: a quiver on a
   finite vertex set is left Noetherian iff every hom-type is finite and every vertex lying on an
   oriented cycle has a unique outgoing arrow.

## Main declarations

* `Quiver.Equiv`, `Quiver.Equiv.refl`, `Quiver.Equiv.symm`, `Quiver.Equiv.starEquiv`,
  `Quiver.Equiv.costarEquiv`, `Quiver.Equiv.isSource_iff`, `Quiver.Equiv.isSink_iff`.
* `Quiver.NatRay`, `Quiver.NatRay.uniqueStar`, `Quiver.NatRay.isSource_iff`,
  `Quiver.NatRay.not_liesOnOrientedCycle`.
* `Quiver.PathComponent`, `Quiver.PathComponent.base`, `Quiver.PathComponent.inclusion`,
  `Quiver.PathComponent.reachable_base`, `Quiver.outPathPathComponentOrderIso`.
* `Quiver.deleteArrows`, `Quiver.deleteArrows.vertex`, `Quiver.Induced`,
  `Quiver.Induced.inclusion`.
* `Quiver.isNoetherianPoset_outPath_iff_rayCycleDecomposition`,
  `Quiver.isLeftNoetherian_iff_of_finite`.

## References

* José Luis Cisneros-Molina, Meral Tosun, *McKay quivers of small finite subgroups of
  $GL(2,\mathbb{C})$*, arXiv:2507.23171 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

universe u v u₁ v₁ u₂ v₂

namespace Quiver

/-- Bundled isomorphism between two quivers `V` and `W`, consisting of a vertex equivalence
`objEquiv : V ≃ W` together with arrow equivalences `homEquiv : (a ⟶ b) ≃ (objEquiv a ⟶ objEquiv b)`
for all `a b : V`. -/
@[ext]
structure Equiv (V : Type u₁) [Quiver.{v₁} V] (W : Type u₂) [Quiver.{v₂} W] :
    Type (max u₁ v₁ u₂ v₂) where
  /-- Underlying equivalence on vertices. -/
  objEquiv : V ≃ W
  /-- Underlying equivalence on arrows between each pair of vertices. -/
  homEquiv : ∀ {a b : V}, (a ⟶ b) ≃ (objEquiv a ⟶ objEquiv b)

namespace Equiv

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]

/-- Identity quiver isomorphism on `V`. -/
@[simps] def refl (V : Type u₁) [Quiver.{v₁} V] : Quiver.Equiv V V := ⟨.refl V, .refl _⟩

/-- Underlying `Prefunctor` of a quiver isomorphism. -/
@[simps] def toPrefunctor (e : Quiver.Equiv V W) : V ⥤q W := ⟨e.objEquiv, e.homEquiv⟩

/-- Inverse quiver isomorphism `W ≃ V`. -/
def symm (e : Quiver.Equiv V W) : Quiver.Equiv W V where
  objEquiv := e.objEquiv.symm
  homEquiv {c d} :=
    ⟨fun f ↦ e.homEquiv.symm (Hom.cast (e.objEquiv.apply_symm_apply c).symm
        (e.objEquiv.apply_symm_apply d).symm f),
      fun g ↦ Hom.cast (e.objEquiv.apply_symm_apply c) (e.objEquiv.apply_symm_apply d)
        (e.homEquiv g),
      fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Outgoing star equivalence induced by a quiver isomorphism. -/
def starEquiv (e : Quiver.Equiv V W) (v : V) : Star v ≃ Star (e.objEquiv v) :=
  _root_.Equiv.sigmaCongr e.objEquiv fun _ ↦ e.homEquiv

/-- Incoming costar equivalence induced by a quiver isomorphism. -/
def costarEquiv (e : Quiver.Equiv V W) (v : V) : Costar v ≃ Costar (e.objEquiv v) :=
  _root_.Equiv.sigmaCongr e.objEquiv fun _ ↦ e.homEquiv

/-- Source-vertex preservation under quiver isomorphism. -/
@[simp] theorem isSource_iff (e : Quiver.Equiv V W) {v : V} :
    TauCeti.Quiver.IsSource (e.objEquiv v) ↔ TauCeti.Quiver.IsSource v :=
  by rw [isSource_iff_isEmpty_costar, isSource_iff_isEmpty_costar]
     exact (e.costarEquiv v).isEmpty_congr.symm

/-- Sink-vertex preservation under quiver isomorphism. -/
@[simp] theorem isSink_iff (e : Quiver.Equiv V W) {v : V} :
    TauCeti.Quiver.IsSink (e.objEquiv v) ↔ TauCeti.Quiver.IsSink v :=
  by rw [isSink_iff_isEmpty_star, isSink_iff_isEmpty_star]
     exact (e.starEquiv v).isEmpty_congr.symm

end Equiv

/-- The standard infinite ray quiver `0 → 1 → 2 → ⋯` on `ℕ`, with a unique arrow `i ⟶ i + 1` for
each `i : ℕ` and no other arrows. -/
@[ext] structure NatRay : Type where
  /-- Natural-number coordinate along the infinite ray. -/
  val : ℕ

namespace NatRay

/-- Quiver instance on `NatRay` (`i ⟶ j` iff `j.val = i.val + 1`). -/
instance instQuiver : Quiver.{0} NatRay where Hom i j := PLift (j.val = i.val + 1)

instance instInfinite : Infinite NatRay :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n⟩ : NatRay)) fun _ _ h ↦ congrArg NatRay.val h

instance instNontrivial : Nontrivial NatRay := inferInstance

/-- Every vertex of `NatRay` has a unique outgoing arrow `i ⟶ i + 1`. -/
@[instance_reducible] def uniqueStar (v : NatRay) : Unique (Star v) :=
  ⟨⟨⟨v.val + 1⟩, ⟨rfl⟩⟩, fun ⟨⟨_⟩, ⟨hw⟩⟩ ↦ by dsimp at hw; subst hw; rfl⟩

/-- `0` is the unique source vertex of `NatRay`. -/
@[simp] theorem isSource_iff {v : NatRay} : TauCeti.Quiver.IsSource v ↔ v = ⟨0⟩ := by
  rw [isSource_iff_isEmpty_costar]
  refine ⟨fun h ↦ ?_, fun hv ↦ by subst hv; exact ⟨fun ⟨⟨_⟩, ⟨hu⟩⟩ ↦ by dsimp at hu; omega⟩⟩
  rcases v with ⟨_ | k⟩ <;> [rfl; exact False.elim (h.false ⟨⟨k⟩, ⟨rfl⟩⟩)]

/-- Any path `a ⇝ b` in `NatRay` shifts coordinates by `p.length`. -/
theorem val_eq_add_length {a b : NatRay} : ∀ (p : Path a b), b.val = a.val + p.length
  | .nil => by simp
  | .cons p ⟨he⟩ => by rw [Path.length_cons, he, val_eq_add_length p]; omega

/-- Canonical path in `NatRay` from `⟨n⟩` to `⟨n + k⟩` of length `k`. -/
def pathAdd (n : ℕ) : ∀ k : ℕ, Path (⟨n⟩ : NatRay) ⟨n + k⟩
  | 0 => Path.nil
  | k + 1 => (pathAdd n k).cons ⟨rfl⟩

@[simp] lemma length_pathAdd (n k : ℕ) : (pathAdd n k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [pathAdd, ih]

/-- Every arrow type `a ⟶ b` in `NatRay` is finite (in fact a subsingleton). -/
instance instFiniteHom (a b : NatRay) : Finite (a ⟶ b) :=
  @Finite.of_subsingleton (PLift (b.val = a.val + 1)) ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- No vertex of `NatRay` lies on an oriented cycle. -/
theorem not_liesOnOrientedCycle (v : NatRay) : ¬ LiesOnOrientedCycle v :=
  fun ⟨c, hc⟩ ↦ by have := val_eq_add_length c; omega

end NatRay

/-- The forward path component `Q_x` of `x : V`, consisting of all vertices `y : V` reachable from
`x` (`Reachable x y`), carrying the full subquiver structure induced from `V`. -/
@[ext] structure PathComponent (V : Type u) [Quiver.{v} V] (x : V) : Type u where
  /-- Underlying vertex in `V`. -/
  val : V
  /-- Directed reachability witness from `x` to `val`. -/
  reachable : Reachable x val

namespace PathComponent

variable {V : Type u} [Quiver.{v} V] {x : V}

/-- Full subquiver instance on `PathComponent V x`. -/
instance instQuiver (V : Type u) [Quiver.{v} V] (x : V) : Quiver.{v} (PathComponent V x) :=
  ⟨fun a b ↦ a.val ⟶ b.val⟩

/-- Root vertex `x` inside `PathComponent V x`. -/
def base (V : Type u) [Quiver.{v} V] (x : V) : PathComponent V x := ⟨x, Reachable.refl x⟩

@[simp, grind =] lemma base_val (V : Type u) [Quiver.{v} V] (x : V) : (base V x).val = x := rfl

/-- Full-subquiver inclusion prefunctor `PathComponent V x ⥤q V`. -/
@[simps] def inclusion (V : Type u) [Quiver.{v} V] (x : V) : PathComponent V x ⥤q V :=
  ⟨PathComponent.val, id⟩

/-- Lift a path in `V` starting at `a.val` into `PathComponent V x`. -/
def liftPath (a : PathComponent V x) :
    ∀ {z : V} (p : Path a.val z), Path a ⟨z, a.reachable.trans p.reachable⟩
  | _, .nil => .nil
  | _, .cons q e => (liftPath a q).cons e

@[simp] lemma mapPath_inclusion_liftPath (a : PathComponent V x) {z : V} (p : Path a.val z) :
    (inclusion V x).mapPath (liftPath a p) = p := by
  induction p with | nil => rfl | cons _ e ih => exact congrArg (·.cons e) ih

@[simp] lemma liftPath_mapPath_inclusion {a b : PathComponent V x} (p : Path a b) :
    liftPath a ((inclusion V x).mapPath p) = p := by
  induction p with | nil => rfl | cons _ e ih => exact congrArg (·.cons e) ih

/-- `(inclusion V x).mapPath` is injective on paths between any two vertices of
`PathComponent V x`. -/
theorem mapPath_inclusion_injective {a b : PathComponent V x} :
    Function.Injective (fun p : Path a b ↦ (inclusion V x).mapPath p) := fun p q h ↦ by
  rw [← liftPath_mapPath_inclusion p, ← liftPath_mapPath_inclusion q]; congr 1

/-- Every vertex in `PathComponent V x` is reachable from `PathComponent.base V x`. -/
theorem reachable_base (w : PathComponent V x) : Reachable (base V x) w :=
  let ⟨p⟩ := w.reachable; ⟨liftPath (base V x) p⟩

/-- Canonical star equivalence `Star w ≃ Star w.val` for `w : PathComponent V x`. -/
def starEquiv (w : PathComponent V x) : Star w ≃ Star w.val :=
  ⟨fun s ↦ ⟨s.1.val, s.2⟩, fun s ↦ ⟨⟨s.1, w.reachable.trans s.2.reachable⟩, s.2⟩,
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

end PathComponent

/-- Canonical order isomorphism
`OutPath (PathComponent V x) (PathComponent.base V x) ≃o OutPath V x`. -/
@[simps] def outPathPathComponentOrderIso (V : Type u) [Quiver.{v} V] (x : V) :
    OutPath (PathComponent V x) (PathComponent.base V x) ≃o OutPath V x where
  toFun p := ⟨p.target.val, (PathComponent.inclusion V x).mapPath p.path⟩
  invFun q := ⟨⟨q.target, q.path.reachable⟩, PathComponent.liftPath (PathComponent.base V x) q.path⟩
  left_inv := fun ⟨⟨_, _⟩, pp⟩ ↦
    OutPath.ext rfl (heq_of_eq (PathComponent.liftPath_mapPath_inclusion pp))
  right_inv := fun ⟨_, qp⟩ ↦ OutPath.ext rfl
    (heq_of_eq (PathComponent.mapPath_inclusion_liftPath (PathComponent.base V x) qp))
  map_rel_iff' {p₁ p₂} := by
    constructor
    · rintro ⟨r, hr⟩
      have h₂ : (PathComponent.inclusion V x).mapPath
          (p₂.path.comp (PathComponent.liftPath p₂.target r)) =
          ((PathComponent.inclusion V x).mapPath p₂.path).comp r := by
        rw [Prefunctor.mapPath_comp, PathComponent.mapPath_inclusion_liftPath]; rfl
      exact ⟨PathComponent.liftPath p₂.target r,
        PathComponent.mapPath_inclusion_injective (hr.trans h₂.symm)⟩
    · rintro ⟨r, hr⟩
      exact ⟨(PathComponent.inclusion V x).mapPath r,
        (congrArg ((PathComponent.inclusion V x).mapPath) hr).trans
          (Prefunctor.mapPath_comp (PathComponent.inclusion V x) p₂.path r)⟩

/-- The wide subquiver of `W` obtained by deleting a set `S : Set (Total W)` of bundled arrows. -/
def deleteArrows {W : Type u} [Quiver.{v} W] (S : Set (Total W)) : WideSubquiver W :=
  fun a b ↦ {e : a ⟶ b | (⟨a, b, e⟩ : Total W) ∉ S}

/-- Coerce a vertex of `W` into the wide subquiver `deleteArrows S` (helping typeclass synthesis
distinguish `WideSubquiver.toType W (deleteArrows S)` from `W`). -/
def deleteArrows.vertex {W : Type u} [Quiver.{v} W] (S : Set (Total W)) (w : W) :
    deleteArrows S := w

@[simp, grind =] lemma deleteArrows.vertex_eq {W : Type u} [Quiver.{v} W] (S : Set (Total W))
    (w : W) : (deleteArrows.vertex S w : W) = w := rfl

/-- Induced quiver pulled back along `f : U → W` from a quiver `W`. For `P : Set W`,
`Induced W (Subtype.val : P → W)` is the full subquiver of `W` on `P`. -/
@[ext] structure Induced (W : Type u₁) [Quiver.{v} W] {U : Type u₂} (f : U → W) : Type u₂ where
  /-- Underlying vertex in `U`. -/
  obj : U

namespace Induced

/-- Induced quiver instance with `Hom a b := f a.obj ⟶ f b.obj`. -/
instance instQuiver (W : Type u₁) [Quiver.{v} W] {U : Type u₂} (f : U → W) :
    Quiver.{v} (Induced W f) := ⟨fun a b ↦ f a.obj ⟶ f b.obj⟩

/-- Canonical `Prefunctor` from `Induced W f` into `W`. -/
@[simps] def inclusion {W : Type u₁} [Quiver.{v} W] {U : Type u₂} (f : U → W) :
    Induced W f ⥤q W := ⟨fun a ↦ f a.obj, id⟩

end Induced

section RayCycleDecomposition

private abbrev QBlock {W : Type u} [Quiver.{v} W] {n : ℕ} (α : Fin n ↪ Total W)
    (part : Fin (n + 1) → Set W) (k : Fin (n + 1)) :=
  Induced (deleteArrows (Set.range α)) (fun u : part k ↦ deleteArrows.vertex (Set.range α) u.val)

private def iterStep {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => f (iterStep f n x)

private lemma length_cast_eq {W : Type u} [Quiver.{v} W] {a a' b b' : W} (ha : a = a') (hb : b = b')
    (p : Path a b) : (p.cast ha hb).length = p.length := by subst ha hb; rfl

private lemma total_eq_of_heq {W : Type u} [Quiver.{v} W] {t₁ t₂ : Total W} (hl : t₁.left = t₂.left)
    (hr : t₁.right = t₂.right) (hh : t₁.hom ≍ t₂.hom) : t₁ = t₂ := by
  cases t₁; cases t₂; dsimp at hl hr hh; subst hl hr; cases eq_of_heq hh; rfl

private lemma mem_vertices_prefixOutPath {W : Type u} [Quiver.{v} W] {γ : InfinitePath W}
    {x : W} (hγ : γ.head = x) (n : ℕ) {w : W}
    (hw : w ∈ (γ.prefixOutPath hγ n).path.vertices) : w ∈ Set.range γ.vertex := by
  rw [InfinitePath.prefixOutPath_path] at hw
  have hv : γ.vertex 0 = x := hγ; subst hv; exact γ.mem_range_vertex_of_mem_vertices_prefixPath n hw

private def visitedVertices {W : Type u} [Quiver.{v} W] {b₀ : W} : MaximalOutPath W b₀ → Set W
  | .ofSink p _ => {w : W | w ∈ p.path.vertices}
  | .ofRay γ _ => Set.range γ.vertex

private lemma finite_visitedVertices_ofSink {W : Type u} [Quiver.{v} W] {b₀ : W}
    (p : OutPath W b₀) (hp : TauCeti.Quiver.IsSink p.target) :
    (visitedVertices (MaximalOutPath.ofSink p hp)).Finite := by
  classical
  exact p.path.vertices.toFinset.finite_toSet.subset fun _ ↦ List.mem_toFinset.mpr

private lemma mem_visitedVertices_of_hasPrefix {W : Type u} [Quiver.{v} W] {b₀ : W}
    {m : MaximalOutPath W b₀} {p : OutPath W b₀} (hm : m.HasPrefix p) {w : W}
    (hw : w ∈ p.path.vertices) : w ∈ visitedVertices m := by
  cases m with
  | ofSink q _ =>
    obtain ⟨r, hr⟩ := hm; dsimp [visitedVertices]; rw [hr, Path.vertices_comp, List.mem_append]
    rw [← p.path.dropLast_append_end_eq, List.mem_append, List.mem_singleton] at hw
    exact hw.elim Or.inl fun h ↦ Or.inr (h ▸ Path.start_mem_vertices r)
  | ofRay γ hγ =>
    rw [MaximalOutPath.hasPrefix_ofRay_iff] at hm; rw [← hm] at hw
    exact mem_vertices_prefixOutPath hγ p.path.length hw

private lemma exists_maximalOutPath_arrow {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hreach : ∀ w : W, Reachable b₀ w) (t : Total W) :
    ∃ m : MaximalOutPath W b₀, (t.right ∈ visitedVertices m) ∧
      ((∃ p hp, m = .ofSink p hp ∧ t ∈ p.path.toTotalList) ∨
       (∃ γ hγ k, m = .ofRay γ hγ ∧ ⟨γ.vertex k, γ.vertex (k + 1), γ.arrow k⟩ = t)) := by
  obtain ⟨p⟩ := hreach t.left
  obtain ⟨m, hm⟩ := (OutPath.mk t.right (p.cons t.hom)).exists_maximalOutPath_hasPrefix
  refine ⟨m, mem_visitedVertices_of_hasPrefix hm (Path.end_mem_vertices _), ?_⟩
  cases m with
  | ofSink q hq =>
    obtain ⟨r, hr⟩ := hm; refine Or.inl ⟨q, hq, rfl, ?_⟩
    rw [hr, Path.toTotalList_comp, Path.toTotalList_cons]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self t))
  | ofRay γ hγ =>
    refine Or.inr ⟨γ, hγ, p.length, rfl, ?_⟩
    simp only [MaximalOutPath.hasPrefix_ofRay_iff] at hm
    have hlist := congrArg (fun q : OutPath W b₀ ↦ q.path.toTotalList) hm
    rw [InfinitePath.toTotalList_prefixOutPath, Path.length_cons, InfinitePath.prefixPath_succ,
      Path.toTotalList_cons, Path.toTotalList_cons] at hlist
    exact List.singleton_injective (List.append_inj_right' hlist (by simp))

private lemma ray_tail_eq_of_subsingleton_star {W : Type u} [Quiver.{v} W]
    {γ₁ γ₂ : InfinitePath W} {k₁ k₂ : ℕ}
    (hsub : ∀ k ≥ k₁, Subsingleton (Star (γ₁.vertex k))) (h0 : γ₁.vertex k₁ = γ₂.vertex k₂) :
    (∀ t : ℕ, γ₁.vertex (k₁ + t) = γ₂.vertex (k₂ + t)) ∧
      ∀ t : ℕ, (⟨γ₁.vertex (k₁ + t), γ₁.vertex (k₁ + t + 1), γ₁.arrow (k₁ + t)⟩ : Total W) =
        ⟨γ₂.vertex (k₂ + t), γ₂.vertex (k₂ + t + 1), γ₂.arrow (k₂ + t)⟩ := by
  have hv : ∀ t : ℕ, γ₁.vertex (k₁ + t) = γ₂.vertex (k₂ + t) := fun t ↦ by
    induction t with
    | zero => exact h0
    | succ t ih =>
      have := hsub (k₁ + t) (by omega)
      simpa [Nat.add_assoc] using ((Total.mk.inj (star_total_eq_of_subsingleton ih.symm
        (γ₂.arrow (k₂ + t)) ⟨γ₁.vertex (k₁ + t + 1), γ₁.arrow (k₁ + t)⟩)).2.1).symm
  refine ⟨hv, fun t ↦ ?_⟩; have := hsub (k₁ + t) (by omega)
  exact (star_total_eq_of_subsingleton (hv t).symm (γ₂.arrow (k₂ + t))
    ⟨γ₁.vertex (k₁ + t + 1), γ₁.arrow (k₁ + t)⟩).symm

private lemma finite_range_of_not_injective {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) (γ : InfinitePath W) (hγ : γ.head = b₀)
    (hninj : ¬ Function.Injective γ.vertex) : (Set.range γ.vertex).Finite := by
  simp only [Function.Injective, not_forall] at hninj; obtain ⟨i, j, hij_eq, hij_ne⟩ := hninj
  obtain ⟨a, b, hab, hvab⟩ : ∃ a b : ℕ, a < b ∧ γ.vertex a = γ.vertex b :=
    (lt_or_gt_of_ne hij_ne).elim (fun h ↦ ⟨i, j, h, hij_eq⟩) fun h ↦ ⟨j, i, h, hij_eq.symm⟩
  have hc_pos : 0 < ((γ.segmentPath (Nat.le_of_lt hab)).cast rfl hvab.symm).length := by
    rw [length_cast_eq, InfinitePath.length_segmentPath]; omega
  have hper := (ray_tail_eq_of_subsingleton_star (fun k hka ↦
    subsingleton_star_of_reachable_of_cycle hnoeth ((γ.prefixPath a).cast hγ rfl) hc_pos
      (γ.segmentPath hka)) hvab).1
  have hmod : ∀ n : ℕ, ∃ r < b, γ.vertex n = γ.vertex r := fun n ↦ by
    induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases hnb : n < b
    · exact ⟨n, hnb, rfl⟩
    · obtain ⟨r, hrb, hr⟩ := ih (a + (n - b)) (by omega)
      exact ⟨r, hrb, by rw [show n = b + (n - b) by omega, ← hper (n - b), hr]⟩
  refine ((Finset.range b).finite_toSet.image γ.vertex).subset ?_
  rintro _ ⟨n, rfl⟩; obtain ⟨r, hrb, hr⟩ := hmod n
  exact ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr hrb), hr.symm⟩

@[ext] private structure InjRay (W : Type u) [Quiver.{v} W] (b₀ : W) where
  val : InfinitePath W
  head_eq : val.head = b₀
  inj : Function.Injective val.vertex

private lemma not_liesOnOrientedCycle_of_not_mem_seed {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) (hreach : ∀ w : W, Reachable b₀ w)
    (U : Set W)
    (hfin_in : ∀ m : MaximalOutPath W b₀, (visitedVertices m).Finite → visitedVertices m ⊆ U)
    {w : W} (hwU : w ∉ U) : ¬ LiesOnOrientedCycle w := by
  rintro ⟨c, hc⟩; obtain ⟨p_w⟩ := hreach w
  let p_w' := p_w.cast rfl (c.head_periodicInfinitePath hc).symm
  let γc := (c.periodicInfinitePath hc).prependPath p_w'
  have hd := (c.periodicInfinitePath hc).drop_length_prependPath p_w'
  have hv1 : γc.vertex p_w'.length = w := by
    have h := congrArg (fun η ↦ η.vertex 0) hd
    rw [InfinitePath.drop_vertex, Nat.zero_add] at h; exact h.trans (c.head_periodicInfinitePath hc)
  have hv2 : γc.vertex (c.length + p_w'.length) = w := by
    have h := congrArg (fun η ↦ η.vertex c.length) hd; rw [InfinitePath.drop_vertex] at h
    exact h.trans (by rw [Path.periodicInfinitePath_vertex, Nat.mod_self]; exact c.vertexAt_zero)
  have hγc : γc.head = b₀ := (c.periodicInfinitePath hc).head_prependPath p_w'
  have hfin_c : (visitedVertices (MaximalOutPath.ofRay γc hγc)).Finite :=
    finite_range_of_not_injective hnoeth γc hγc fun hinjc ↦ by
      have := hinjc (hv1.trans hv2.symm); omega
  exact hwU (hfin_in _ hfin_c ⟨p_w'.length, hv1⟩)

private lemma subsingleton_costar_of_tail_merge {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) (hreach : ∀ w : W, Reachable b₀ w)
    (U : Set W)
    (hfin_in : ∀ m : MaximalOutPath W b₀, (visitedVertices m).Finite → visitedVertices m ⊆ U)
    (N M : InjRay W b₀ → ℕ) (hN_spec : ∀ r, ∀ k ≥ N r, Subsingleton (Star (r.val.vertex k)))
    (hmerge : ∀ r r₂ : InjRay W b₀, (∃ k₁ ≥ N r, ∃ k₂, r.val.vertex k₁ = r₂.val.vertex k₂) →
      ∃ k₀, N r ≤ k₀ ∧ k₀ ≤ M r ∧ ∃ k₂, r.val.vertex k₀ = r₂.val.vertex k₂)
    (r : InjRay W b₀) {k : ℕ} (hkM : M r + 2 ≤ k) (hkN : N r ≤ k)
    (hwU : r.val.vertex k ∉ U) : Subsingleton (Costar (r.val.vertex k)) := by
  refine ⟨fun ⟨u₁, e₁⟩ ⟨u₂, e₂⟩ ↦ ?_⟩
  suffices ∀ (u : W) (e : u ⟶ r.val.vertex k), (⟨u, r.val.vertex k, e⟩ : Total W) =
      ⟨r.val.vertex (k - 1), r.val.vertex (k - 1 + 1), r.val.arrow (k - 1)⟩ by
    obtain ⟨rfl, -, hheq⟩ := Total.mk.inj ((this u₁ e₁).trans (this u₂ e₂).symm)
    cases eq_of_heq hheq; rfl
  intro u e; obtain ⟨m', hwm', hcase⟩ := exists_maximalOutPath_arrow hreach ⟨u, r.val.vertex k, e⟩
  have hm'_inf : ¬ (visitedVertices m').Finite := fun hfin ↦ hwU (hfin_in m' hfin hwm')
  rcases hcase with ⟨p', hp', rfl, _⟩ | ⟨γ₂, hγ₂, j, rfl, htot₂⟩
  · exact False.elim (hm'_inf (finite_visitedVertices_ofSink p' hp'))
  · have hinj₂ : Function.Injective γ₂.vertex := by
      by_contra hninj₂; exact hm'_inf (finite_range_of_not_injective hnoeth γ₂ hγ₂ hninj₂)
    have hjw : γ₂.vertex (j + 1) = r.val.vertex k := (Total.mk.inj htot₂).2.1
    obtain ⟨k₀, hk₀N, _, j₀, hk₀j₀⟩ := hmerge r ⟨γ₂, hγ₂, hinj₂⟩ ⟨k, hkN, j + 1, hjw.symm⟩
    obtain ⟨hv_eq, ha_eq⟩ :=
      ray_tail_eq_of_subsingleton_star (fun m hm ↦ hN_spec r m (le_trans hk₀N hm)) hk₀j₀
    let t : ℕ := k - k₀ - 1; have hkt : k₀ + (t + 1) = k := by omega
    have hj_eq : j₀ + (t + 1) = j + 1 :=
      hinj₂ ((hv_eq (t + 1)).symm.trans ((congrArg r.val.vertex hkt).trans hjw.symm))
    let ctot (γ : InfinitePath W) {a b : ℕ} (h : a = b) :
        (⟨γ.vertex a, γ.vertex (a + 1), γ.arrow a⟩ : Total W) =
          ⟨γ.vertex b, γ.vertex (b + 1), γ.arrow b⟩ := by subst h; rfl
    exact htot₂.symm.trans ((ctot γ₂ (by omega)).symm.trans
      ((ha_eq t).symm.trans (ctot r.val (by omega))))

private lemma finite_injRay {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) : Finite (InjRay W b₀) :=
  have : Finite (MaximalOutPath W b₀) :=
    isNoetherianPoset_outPath_iff_finite_maximalOutPath.mp hnoeth
  Finite.of_injective (fun r : InjRay W b₀ ↦ MaximalOutPath.ofRay r.val r.head_eq)
    fun _ _ h ↦ by injection h with hγ; exact InjRay.ext hγ

private lemma exists_merge_bound {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) (N : InjRay W b₀ → ℕ) :
    ∃ M : InjRay W b₀ → ℕ, (∀ r, N r ≤ M r) ∧
      ∀ r r₂ : InjRay W b₀, (∃ k₁ ≥ N r, ∃ k₂, r.val.vertex k₁ = r₂.val.vertex k₂) →
        ∃ k₀, N r ≤ k₀ ∧ k₀ ≤ M r ∧ ∃ k₂, r.val.vertex k₀ = r₂.val.vertex k₂ := by
  classical
  have := finite_injRay hnoeth; let _ := Fintype.ofFinite (InjRay W b₀)
  let mergeIdx (r₁ r₂ : InjRay W b₀) : ℕ :=
    if h : ∃ k₁ ≥ N r₁, ∃ k₂, r₁.val.vertex k₁ = r₂.val.vertex k₂ then Classical.choose h else 0
  refine ⟨fun r ↦ max (N r) (Finset.univ.sup fun r₂ ↦ mergeIdx r r₂), fun _ ↦ le_max_left _ _, ?_⟩
  intro r r₂ hex; have hm : mergeIdx r r₂ = Classical.choose hex := by simp [mergeIdx, hex]
  exact ⟨mergeIdx r r₂, hm ▸ (Classical.choose_spec hex).1,
    le_trans (Finset.le_sup (f := fun r' ↦ mergeIdx r r') (Finset.mem_univ r₂)) (le_max_right _ _),
    hm ▸ (Classical.choose_spec hex).2⟩

private lemma exists_injRay_star_bound {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hreach : ∀ w : W, Reachable b₀ w) (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) :
    ∃ N : InjRay W b₀ → ℕ, ∀ r, ∀ k ≥ N r, Subsingleton (Star (r.val.vertex k)) := by
  classical
  have hbranch_W : {w : W | Nontrivial (Star w)}.Finite := by
    have : Finite {p : OutPath W b₀ // Nontrivial (Star p.target)} :=
      (isNoetherianPoset_outPath_iff_finite_star_and_branching.mp hnoeth).2.to_subtype
    exact @Set.toFinite _ _ (Finite.of_injective
      (fun w : {w : W // Nontrivial (Star w)} ↦ (⟨⟨w.val, Classical.choice
          (hreach w.val)⟩, w.property⟩ :
        {p : OutPath W b₀ // Nontrivial (Star p.target)}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.val.target) h))
  refine ⟨fun r ↦ (hbranch_W.preimage r.inj.injOn).toFinset.sup id + 1, fun r k hk ↦
    not_nontrivial_iff_subsingleton.mp fun hnt ↦ ?_⟩
  have hle : id k ≤ (hbranch_W.preimage r.inj.injOn).toFinset.sup id :=
    Finset.le_sup (f := id) ((hbranch_W.preimage r.inj.injOn).mem_toFinset.mpr hnt)
  dsimp at hk hle; omega

private lemma exists_core_set_of_isNoetherianPoset {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hreach : ∀ w : W, Reachable b₀ w) (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) :
    ∃ V₀ : Set W, V₀.Finite ∧ b₀ ∈ V₀ ∧ (∀ ⦃a b : W⦄, (a ⟶ b) → b ∈ V₀ → a ∈ V₀) ∧
      ∀ w ∉ V₀, ¬ LiesOnOrientedCycle w ∧ Nonempty (Unique (Star w)) ∧
        Nonempty (Unique (Costar w)) := by
  classical
  obtain ⟨N, hN_spec⟩ := exists_injRay_star_bound hreach hnoeth
  obtain ⟨M, hM_le, hmerge⟩ := exists_merge_bound hnoeth N
  have := isNoetherianPoset_outPath_iff_finite_maximalOutPath.mp hnoeth
  have := finite_injRay hnoeth
  let U : Set W := {b₀} ∪ (⋃ m ∈ {m : MaximalOutPath W b₀ | (visitedVertices m).Finite},
    visitedVertices m) ∪ (⋃ r : InjRay W b₀, r.val.vertex '' (Finset.range (M r + 2) : Set ℕ))
  have hU_fin : U.Finite := ((Set.finite_singleton b₀).union ((Set.toFinite _).biUnion fun _ hm ↦
    hm)).union (Set.finite_iUnion fun r ↦ (Finset.finite_toSet _).image r.val.vertex)
  have hfin_in : ∀ m : MaximalOutPath W b₀, (visitedVertices m).Finite → visitedVertices m ⊆ U :=
    fun _ hm _ hx ↦ Or.inl (Or.inr (Set.mem_biUnion hm hx))
  have hU_compl : ∀ w ∉ U, ¬ LiesOnOrientedCycle w ∧ Nonempty (Unique (Star w)) ∧
      Nonempty (Unique (Costar w)) := fun w hwU ↦ by
    obtain ⟨p_w⟩ := hreach w
    obtain ⟨m_w, hm_w⟩ := (OutPath.mk w p_w).exists_maximalOutPath_hasPrefix
    have hwm : w ∈ visitedVertices m_w :=
      mem_visitedVertices_of_hasPrefix hm_w (Path.end_mem_vertices p_w)
    have hminf : ¬ (visitedVertices m_w).Finite := fun h ↦ hwU (hfin_in m_w h hwm)
    obtain ⟨γ, hγ, rfl, hinj⟩ : ∃ γ hγ, m_w = .ofRay γ hγ ∧ Function.Injective γ.vertex := by
      cases m_w with
      | ofSink q hq => exact False.elim (hminf (finite_visitedVertices_ofSink q hq))
      | ofRay γ hγ =>
        refine ⟨γ, hγ, rfl, ?_⟩
        by_contra hninj; exact hminf (finite_range_of_not_injective hnoeth γ hγ hninj)
    let r : InjRay W b₀ := ⟨γ, hγ, hinj⟩; obtain ⟨k, rfl⟩ : ∃ k, γ.vertex k = w := hwm
    have hkM : M r + 2 ≤ k := by
      by_contra hlt; exact hwU (Or.inr (Set.mem_iUnion.mpr
        ⟨r, k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩))
    have hkN : N r ≤ k := by have := hM_le r; omega
    have hcostar := subsingleton_costar_of_tail_merge hnoeth hreach U hfin_in N M hN_spec hmerge
      r hkM hkN hwU
    exact ⟨not_liesOnOrientedCycle_of_not_mem_seed hnoeth hreach U hfin_in hwU,
      ⟨@uniqueOfSubsingleton _ (hN_spec r k hkN) ⟨γ.vertex (k + 1), γ.arrow k⟩⟩,
      ⟨@uniqueOfSubsingleton _ hcostar
        ⟨γ.vertex (k - 1), (by omega : k - 1 + 1 = k) ▸ γ.arrow (k - 1)⟩⟩⟩
  have hB : ∀ r : InjRay W b₀, ∃ B : ℕ, ∀ j, r.val.vertex j ∈ U → j ≤ B := fun r ↦
    let hf := hU_fin.preimage r.inj.injOn
    ⟨hf.toFinset.sup id, fun _ hj ↦ Finset.le_sup (f := id) (hf.mem_toFinset.mpr hj)⟩
  choose B hB_spec using hB
  let V₀ : Set W := {y : W | ∃ u ∈ U, Reachable y u}
  have hUV₀ : U ⊆ V₀ := fun u hu ↦ ⟨u, hu, .refl u⟩
  have hV₀_fin : V₀.Finite := by
    refine (hU_fin.union (Set.finite_iUnion fun r : InjRay W b₀ ↦
      ((Finset.range (B r + 1)).image r.val.vertex).finite_toSet)).subset ?_
    rintro y ⟨u, huU, ⟨q⟩⟩; obtain ⟨p⟩ := hreach y
    obtain ⟨m, hm⟩ := (OutPath.mk u (p.comp q)).exists_maximalOutPath_hasPrefix
    have hy_mem : y ∈ (p.comp q).vertices := by
      rw [Path.vertices_comp, List.mem_append]; exact Or.inr (Path.start_mem_vertices q)
    by_cases hfin : (visitedVertices m).Finite
    · exact Or.inl (hfin_in m hfin (mem_visitedVertices_of_hasPrefix hm hy_mem))
    · cases m with
      | ofSink s hs => exact False.elim (hfin (finite_visitedVertices_ofSink s hs))
      | ofRay γ hγ =>
        have hinj : Function.Injective γ.vertex := by
          by_contra hninj; exact hfin (finite_range_of_not_injective hnoeth γ hγ hninj)
        have hvy : γ.vertex p.length = y := by
          simpa using congrArg OutPath.target
            (MaximalOutPath.hasPrefix_ofRay_iff.mp (hm.of_le (OutPath.comp_le_self ⟨y, p⟩ q)))
        have hvu : γ.vertex (p.comp q).length = u := by
          simpa using congrArg OutPath.target (MaximalOutPath.hasPrefix_ofRay_iff.mp hm)
        have hleB : (p.comp q).length ≤ B ⟨γ, hγ, hinj⟩ := hB_spec _ _ (hvu.symm ▸ huU)
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨γ, hγ, hinj⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨p.length, Finset.mem_range.mpr (by rw [Path.length_comp] at hleB; omega), hvy⟩)⟩)
  exact ⟨V₀, hV₀_fin, hUV₀ (.inl (.inl rfl)),
    fun _ _ e ⟨u, huU, hbu⟩ ↦ ⟨u, huU, e.reachable.trans hbu⟩,
    fun w hwV₀ ↦ hU_compl w fun hw ↦ hwV₀ (hUV₀ hw)⟩

private lemma exists_last_cut_of_mem_of_not_mem {W : Type u} [Quiver.{v} W] {V₀ : Set W} :
    ∀ {a w : W}, Path a w → a ∈ V₀ → w ∉ V₀ →
      ∃ (u v : W), u ∈ V₀ ∧ v ∉ V₀ ∧ Nonempty (u ⟶ v) ∧ Nonempty (Path v w)
  | _, _, .nil, ha, hw => absurd ha hw
  | _, _, @Path.cons _ _ _ y _ q e, ha, hw => by
    classical
    by_cases hy : y ∈ V₀
    · exact ⟨y, _, hy, hw, ⟨e⟩, ⟨.nil⟩⟩
    · obtain ⟨u, v, hu, hv, he, ⟨r⟩⟩ := exists_last_cut_of_mem_of_not_mem q ha hy
      exact ⟨u, v, hu, hv, he, ⟨r.cons e⟩⟩

private lemma exists_comp_of_mem_toTotalList {W : Type u} [Quiver.{v} W] {a b : W} :
    ∀ {p : Path a b} {u v : W} {e : u ⟶ v}, (⟨u, v, e⟩ : Total W) ∈ p.toTotalList →
      ∃ (p₁ : Path a u) (p₂ : Path v b), p = (p₁.cons e).comp p₂
  | .nil, _, _, _, h => by simp at h
  | .cons q f, u, v, e, h => by
    simp only [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨p₁, p₂, rfl⟩ := exists_comp_of_mem_toTotalList h; exact ⟨p₁, p₂.cons f, rfl⟩
    · obtain ⟨rfl, rfl, hf⟩ := Total.mk.inj h; cases eq_of_heq hf; exact ⟨q, .nil, rfl⟩

private lemma exists_cycle_decomp_of_not_nodup {V : Type u} [Quiver.{v} V] {a b : V}
    {q : Path a b} (h : ¬ q.vertices.Nodup) :
    ∃ (w : V) (p₁ : Path a w) (c : Path w w) (p₂ : Path w b),
      0 < c.length ∧ q = p₁.comp (c.comp p₂) := by
  induction q with
  | nil => simp at h
  | @cons y z q' f ih =>
    rw [Path.vertices_cons, List.nodup_concat] at h
    by_cases hz : z ∈ q'.vertices
    · obtain ⟨q₁, q₂, rfl⟩ := q'.exists_eq_comp_of_mem_vertices hz
      exact ⟨z, q₁, q₂.cons f, .nil, by simp, by simp [Path.comp_cons]⟩
    · obtain ⟨w, p₁, c, p₂, hc, rfl⟩ := ih fun hnd ↦ h ⟨hz, hnd⟩
      exact ⟨w, p₁, c, p₂.cons f, hc, by simp [Path.comp_cons]⟩

private lemma finite_list_length_le {α : Type u} [Finite α] (N : ℕ) :
    Finite {l : List α // l.length ≤ N} :=
  Finite.of_injective (fun l (i : Fin N) ↦ l.val[i.val]?) fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h ↦
    Subtype.ext <| List.ext_getElem? fun i ↦ if hi : i < N then congrFun h ⟨i, hi⟩ else by
      rw [List.getElem?_eq_none (Nat.le_trans hl₁ (Nat.le_of_not_lt hi)),
        List.getElem?_eq_none (Nat.le_trans hl₂ (Nat.le_of_not_lt hi))]

private lemma finite_total_qblock {W : Type u} [Quiver.{v} W] {n : ℕ} (α : Fin n ↪ Total W)
    (part : Fin (n + 1) → Set W) [Finite (QBlock α part 0)]
    (hstar : ∀ w : W, Finite (Star w)) : Finite (Total (QBlock α part 0)) :=
  have (u : QBlock α part 0) : Finite (Star u) :=
    @Finite.of_injective _ _ (hstar u.obj.val) (fun s : Star u ↦
        (⟨s.1.obj.val, s.2.val⟩ : Star u.obj.val))
      fun ⟨⟨⟨_, _⟩⟩, ⟨_, _⟩⟩ ⟨⟨⟨_, _⟩⟩, ⟨_, _⟩⟩ h ↦ by
        obtain ⟨rfl, he⟩ := Sigma.mk.inj h; cases eq_of_heq he; rfl
  Finite.of_equiv (Σ u : QBlock α part 0, Star u)
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun t ↦ ⟨t.left, ⟨t.right, t.hom⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma rayCycleDecomposition_forward {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hreach : ∀ w : W, Reachable b₀ w) (hnoeth : Order.IsNoetherianPoset (OutPath W b₀)) :
    ∃ (n : ℕ) (α : Fin n ↪ Total W) (part : Fin (n + 1) → Set W),
      (Pairwise fun i j ↦ Disjoint (part i) (part j)) ∧ (⋃ k, part k = Set.univ) ∧
      (∀ ⦃a b : W⦄ (e : a ⟶ b), (⟨a, b, e⟩ : Total W) ∉ Set.range α →
        ∀ k, a ∈ part k ↔ b ∈ part k) ∧
      Finite (QBlock α part 0) ∧ Finite (Total (QBlock α part 0)) ∧
      (∀ v : QBlock α part 0, LiesOnOrientedCycle v → Nonempty (Unique (Star v))) ∧
      (∀ i : Fin n, Nonempty (Quiver.Equiv (QBlock α part i.succ) NatRay)) ∧
      (∀ i : Fin n, ∃ (u : QBlock α part 0) (v : QBlock α part i.succ),
        ¬ LiesOnOrientedCycle u ∧ TauCeti.Quiver.IsSource v ∧
        (α i).left = u.obj.val ∧ (α i).right = v.obj.val) := by
  classical
  have hstar_fin : ∀ w : W, Finite (Star w) := fun w ↦ let ⟨p⟩ := hreach w
    (isNoetherianPoset_outPath_iff_finite_star_and_branching.mp hnoeth).1 ⟨w, p⟩
  obtain ⟨V₀, hV₀_fin, hb₀V₀, hV₀_back, hR_prop⟩ :=
    exists_core_set_of_isNoetherianPoset hreach hnoeth
  have hR_fwd : ∀ ⦃a b : W⦄, a ∉ V₀ → (a ⟶ b) → b ∉ V₀ := fun _ _ ha e hb ↦ ha (hV₀_back e hb)
  let Ecut : Set (Total W) := {t : Total W | t.left ∈ V₀ ∧ t.right ∉ V₀}
  have hEcut_fin : Ecut.Finite :=
    have : Finite V₀ := hV₀_fin.to_subtype; have (u : V₀) : Finite (Star u.val) := hstar_fin u.val
    @Set.toFinite _ _ (Finite.of_injective
      (fun t : Ecut ↦ (⟨⟨t.val.left, t.property.1⟩, ⟨t.val.right, t.val.hom⟩⟩ : Σ u : V₀, Star
          u.val))
      fun ⟨⟨a₁, _, _⟩, _⟩ ⟨⟨a₂, _, _⟩, _⟩ h ↦ by
        obtain ⟨hu, hs⟩ := Sigma.mk.inj h; obtain rfl : a₁ = a₂ := congrArg Subtype.val hu
        obtain ⟨rfl, he⟩ := Sigma.mk.inj (eq_of_heq hs); cases eq_of_heq he; rfl)
  let eFin := hEcut_fin.toFinset.equivFin.symm; let n := hEcut_fin.toFinset.card
  let α : Fin n ↪ Total W := ⟨fun i ↦ (eFin i).val, fun _ _ h ↦ eFin.injective (Subtype.ext h)⟩
  have hα_mem (i : Fin n) : α i ∈ Ecut := hEcut_fin.mem_toFinset.mp (eFin i).property
  have hrange_α : Set.range α = Ecut := Set.ext fun t ↦
    ⟨fun ⟨i, hi⟩ ↦ hi ▸ hα_mem i, fun ht ↦ ⟨eFin.symm ⟨t, hEcut_fin.mem_toFinset.mpr ht⟩,
      congrArg Subtype.val (eFin.apply_symm_apply _)⟩⟩
  let stepR (w : {w : W // w ∉ V₀}) : {w : W // w ∉ V₀} :=
    let s := (Classical.choice (hR_prop w.val w.property).2.1).default; ⟨s.1, hR_fwd w.property s.2⟩
  let stepHom (w : {w : W // w ∉ V₀}) : w.val ⟶ (stepR w).val :=
    (Classical.choice (hR_prop w.val w.property).2.1).default.2
  let ray (i : Fin n) (m : ℕ) : {w : W // w ∉ V₀} := iterStep stepR m ⟨(α i).right, (hα_mem i).2⟩
  have hray_path : ∀ (u : {w : W // w ∉ V₀}) {z : W} (p : Path u.val z),
      ∃ m : ℕ, (iterStep stepR m u).val = z := fun u z p ↦ by
    induction p with
    | nil => exact ⟨0, rfl⟩
    | @cons _ d _ f ih =>
      obtain ⟨m, hm⟩ := ih
      let uS := Classical.choice (hR_prop (iterStep stepR m u).val
          (iterStep stepR m u).property).2.1
      exact ⟨m + 1, (congrArg Sigma.fst (uS.uniq ⟨d, hm ▸ f⟩)).symm⟩
  have hray_seg (i : Fin n) (k d : ℕ) : Nonempty (Path (ray i k).val (ray i (k + d)).val) := by
    induction d with
    | zero => exact ⟨.nil⟩
    | succ d ih => obtain ⟨p⟩ := ih; exact ⟨p.cons (stepHom (ray i (k + d)))⟩
  have hray_inj (i : Fin n) : Function.Injective (fun m ↦ (ray i m).val) := by
    have hlt {a b : ℕ} (hab : a < b) (heq : (ray i a).val = (ray i b).val) : False := by
      obtain ⟨p⟩ := hray_seg i (a + 1) (b - a - 1)
      have ha1 : stepR (ray i a) = ray i (a + 1) := rfl
      let c : Path (ray i a).val (ray i a).val := ((ha1 ▸ stepHom (ray i a)).toPath.comp p).cast rfl
        (by rw [show a + 1 + (b - a - 1) = b by omega, ← heq])
      exact (hR_prop (ray i a).val (ray i a).property).1
        ⟨c, by dsimp [c]; rw [length_cast_eq, Path.length_comp, Path.length_toPath]; omega⟩
    exact fun a b heq ↦ (lt_trichotomy a b).elim (fun h ↦ False.elim (hlt h heq))
      fun h ↦ h.elim id fun h' ↦ False.elim (hlt h' heq.symm)
  have hray_zero_succ {i₁ i₂ : Fin n} {k₂ : ℕ} (heq : (ray i₁ 0).val = (ray i₂ (k₂ + 1)).val) :
      False := by
    let _ := Classical.choice (hR_prop (ray i₁ 0).val (ray i₁ 0).property).2.2
    have hleft : (α i₁).left = (ray i₂ k₂).val := congrArg Sigma.fst (Subsingleton.elim
      (⟨(α i₁).left, (α i₁).hom⟩ : Costar (ray i₁ 0).val)
      ⟨(ray i₂ k₂).val, Hom.cast rfl heq.symm (stepHom (ray i₂ k₂))⟩)
    exact (ray i₂ k₂).property (hleft ▸ (hα_mem i₁).1)
  have hray_uniq : ∀ {i₁ i₂ : Fin n} {m₁ m₂ : ℕ},
      (ray i₁ m₁).val = (ray i₂ m₂).val → i₁ = i₂ ∧ m₁ = m₂ := by
    intro i₁ i₂ m₁ m₂ heq; induction m₁ generalizing m₂ with
    | zero => cases m₂ with
      | zero =>
        let _ := Classical.choice (hR_prop (ray i₁ 0).val (ray i₁ 0).property).2.2
        obtain ⟨hl, hhe⟩ := Sigma.mk.inj (Subsingleton.elim (⟨(α i₁).left, (α i₁).hom⟩ :
          Costar (ray i₁ 0).val) ⟨(α i₂).left, Hom.cast rfl heq.symm (α i₂).hom⟩)
        exact ⟨α.injective (total_eq_of_heq hl heq (hhe.trans (Hom.cast_heq rfl heq.symm _))), rfl⟩
      | succ _ => exact False.elim (hray_zero_succ heq)
    | succ k₁ ih => cases m₂ with
      | zero => exact False.elim (hray_zero_succ heq.symm)
      | succ k₂ =>
        let _ := Classical.choice (hR_prop (ray i₁ (k₁ + 1)).val (ray i₁ (k₁ + 1)).property).2.2
        obtain ⟨hi, hk⟩ := ih (congrArg Sigma.fst (Subsingleton.elim
          (⟨(ray i₁ k₁).val, stepHom (ray i₁ k₁)⟩ : Costar (ray i₁ (k₁ + 1)).val)
          ⟨(ray i₂ k₂).val, Hom.cast rfl heq.symm (stepHom (ray i₂ k₂))⟩))
        exact ⟨hi, congrArg Nat.succ hk⟩
  have hray_cover : ∀ w ∉ V₀, ∃ i m, (ray i m).val = w := fun w hw ↦ by
    obtain ⟨p⟩ := hreach w; obtain ⟨u, v, hu, hv, ⟨e⟩, ⟨q⟩⟩ :=
      exists_last_cut_of_mem_of_not_mem p hb₀V₀ hw
    obtain ⟨i, hi⟩ : (⟨u, v, e⟩ : Total W) ∈ Set.range α := hrange_α.symm ▸ ⟨hu, hv⟩
    obtain ⟨m, hm⟩ := hray_path ⟨v, hv⟩ q
    have hst : (⟨v, hv⟩ : {w : W // w ∉ V₀}) = ⟨(α i).right, (hα_mem i).2⟩ :=
      Subtype.ext (congrArg Total.right hi).symm
    exact ⟨i, m, by dsimp [ray]; rw [← hst]; exact hm⟩
  let part : Fin (n + 1) → Set W := Fin.cases V₀ (fun i ↦ Set.range (fun m ↦ (ray i m).val))
  have hpair : Pairwise fun i j ↦ Disjoint (part i) (part j) := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j₁, rfl⟩
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      rintro _ hw ⟨m, hm⟩
      rw [← hm] at hw; exact (ray j₁ m).property hw
    · rw [Set.disjoint_right]
      rintro _ hw ⟨m, hm⟩
      rw [← hm] at hw; exact (ray i₁ m).property hw
    · exact Set.disjoint_left.mpr fun _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
        hij (congrArg Fin.succ (hray_uniq (hm₁.trans hm₂.symm)).1)
  have hunion : ⋃ k, part k = Set.univ := Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.mpr <| by
    by_cases hw : w ∈ V₀; · exact ⟨0, hw⟩
    · obtain ⟨i, m, hm⟩ := hray_cover w hw; exact ⟨i.succ, m, hm⟩
  have hcomp_eq : ∀ ⦃a b : W⦄ (e : a ⟶ b),
      (⟨a, b, e⟩ : Total W) ∉ Set.range α → ∀ k, a ∈ part k ↔ b ∈ part k := fun a b e he k ↦ by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · exact ⟨fun ha ↦ by by_contra hb; exact he (hrange_α ▸ ⟨ha, hb⟩), fun hb ↦ hV₀_back e hb⟩
    · constructor
      · rintro ⟨m, rfl⟩; have _ := Classical.choice (hR_prop (ray i m).val (ray i m).property).2.1
        exact ⟨m + 1, (congrArg Sigma.fst (Subsingleton.elim (⟨b, e⟩ : Star (ray i m).val)
          ⟨(ray i (m + 1)).val, stepHom (ray i m)⟩)).symm⟩
      · rintro ⟨_ | m, rfl⟩
        · have _ := Classical.choice (hR_prop (ray i 0).val (ray i 0).property).2.2
          obtain ⟨hl, hhe⟩ := Sigma.mk.inj (Subsingleton.elim
            (⟨a, e⟩ : Costar (ray i 0).val) ⟨(α i).left, (α i).hom⟩)
          exact False.elim (he ⟨i, total_eq_of_heq hl.symm rfl hhe.symm⟩)
        · have _ := Classical.choice (hR_prop (ray i (m + 1)).val (ray i (m + 1)).property).2.2
          exact ⟨m, (congrArg Sigma.fst (Subsingleton.elim (⟨a, e⟩ : Costar (ray i (m + 1)).val)
            ⟨(ray i m).val, stepHom (ray i m)⟩)).symm⟩
  have hQ0_fin : Finite (QBlock α part 0) := @Finite.of_equiv _ _ hV₀_fin.to_subtype
    ⟨fun u ↦ ⟨u⟩, fun u ↦ u.obj, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let incl0 : QBlock α part 0 ⥤q W := ⟨fun u ↦ u.obj.val, fun e ↦ e.val⟩
  have hQ0_cyc : ∀ v : QBlock α part 0, LiesOnOrientedCycle v → Nonempty (Unique (Star v)) := by
    rintro v ⟨c, hc⟩
    have _ := subsingleton_star_of_reachable_of_cycle hnoeth (Classical.choice (hreach v.obj.val))
      (by rw [Prefunctor.length_mapPath]; exact hc : 0 < (incl0.mapPath c).length) .nil
    have hsub : Subsingleton (Star v) := ⟨fun ⟨w₁, ⟨e₁, _⟩⟩ ⟨w₂, ⟨e₂, _⟩⟩ ↦ by
      obtain ⟨hw, he⟩ := Sigma.mk.inj
        (Subsingleton.elim (⟨w₁.obj.val, e₁⟩ : Star v.obj.val) ⟨w₂.obj.val, e₂⟩)
      have hw' : w₁ = w₂ := Induced.ext (Subtype.ext hw); subst hw'; cases eq_of_heq he; rfl⟩
    obtain ⟨y, e, _, _⟩ := Path.exists_toPath_comp_of_length_pos hc
    exact ⟨@uniqueOfSubsingleton _ hsub ⟨y, e⟩⟩
  have hQi_equiv (i : Fin n) : Nonempty (Quiver.Equiv (QBlock α part i.succ) NatRay) := by
    let objEquiv : QBlock α part i.succ ≃ NatRay :=
      ⟨fun u ↦ ⟨Classical.choose u.obj.property⟩, fun m ↦ ⟨⟨(ray i m.val).val, m.val, rfl⟩⟩,
        fun ⟨⟨w, m, hm⟩⟩ ↦ Induced.ext (Subtype.ext (Classical.choose_spec (⟨m, hm⟩ :
          w ∈ part i.succ))),
        fun m ↦ NatRay.ext (hray_inj i (Classical.choose_spec (⟨m.val, rfl⟩ :
          (ray i m.val).val ∈ part i.succ)))⟩
    refine ⟨⟨objEquiv, fun {a b} ↦ ?_⟩⟩
    have ha_mem : a.obj.val = (ray i (objEquiv a).val).val :=
        (Classical.choose_spec a.obj.property).symm
    have hb_mem : b.obj.val = (ray i (objEquiv b).val).val :=
        (Classical.choose_spec b.obj.property).symm
    have _ := Classical.choice (hR_prop (ray i (objEquiv a).val).val (ray i
        (objEquiv a).val).property).2.1
    have h_iff : Nonempty (a ⟶ b) ↔ (objEquiv b).val = (objEquiv a).val + 1 := by
      refine ⟨fun ⟨⟨f, _⟩⟩ ↦ hray_inj i (hb_mem.symm.trans (congrArg Sigma.fst (Subsingleton.elim
          (⟨b.obj.val, f.cast ha_mem rfl⟩ : Star (ray i (objEquiv a).val).val)
          ⟨(ray i ((objEquiv a).val + 1)).val, stepHom (ray i (objEquiv a).val)⟩))), fun hsucc ↦ ?_⟩
      have htg : (stepR (ray i (objEquiv a).val)).val = b.obj.val := by
        change (ray i ((objEquiv a).val + 1)).val = _; rw [← hsucc, ← hb_mem]
      exact ⟨⟨(stepHom (ray i (objEquiv a).val)).cast ha_mem.symm htg,
        fun ⟨i₀, hi₀⟩ ↦ (ray i (objEquiv a).val).property (ha_mem ▸ (hi₀ ▸ hα_mem i₀).1)⟩⟩
    have hsub_hom : Subsingleton (a ⟶ b) := ⟨fun ⟨f₁, _⟩ ⟨f₂, _⟩ ↦ by
      obtain ⟨-, he⟩ := Sigma.mk.inj (Subsingleton.elim (⟨b.obj.val, f₁.cast ha_mem rfl⟩ :
        Star (ray i (objEquiv a).val).val) ⟨b.obj.val, f₂.cast ha_mem rfl⟩)
      exact Subtype.ext (eq_of_heq ((Hom.cast_heq ha_mem rfl f₁).symm.trans
        (he.trans (Hom.cast_heq ha_mem rfl f₂))))⟩
    exact ⟨fun f ↦ ⟨h_iff.mp ⟨f⟩⟩, fun h ↦ Classical.choice (h_iff.mpr h.down),
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
  have hcut_prop (i : Fin n) : ∃ (u : QBlock α part 0) (v : QBlock α part i.succ),
      ¬ LiesOnOrientedCycle u ∧ TauCeti.Quiver.IsSource v ∧
      (α i).left = u.obj.val ∧ (α i).right = v.obj.val := by
    refine ⟨⟨⟨(α i).left, (hα_mem i).1⟩⟩, ⟨⟨(α i).right, 0, rfl⟩⟩, ?_, ?_, rfl, rfl⟩
    · rintro ⟨c, hc⟩
      have _ := subsingleton_star_of_reachable_of_cycle hnoeth
        (Classical.choice (hreach (α i).left))
        (by rw [Prefunctor.length_mapPath]; exact hc : 0 < (incl0.mapPath c).length) .nil
      obtain ⟨y, e, _, _⟩ := Path.exists_toPath_comp_of_length_pos hc
      have hy : y.obj.val = (α i).right := congrArg Sigma.fst
        (Subsingleton.elim (⟨y.obj.val, e.val⟩ : Star (α i).left) ⟨(α i).right, (α i).hom⟩)
      exact (hα_mem i).2 (hy ▸ y.obj.property)
    · rw [isSource_iff_isEmpty_costar]; refine ⟨fun ⟨w, f⟩ ↦ ?_⟩
      have _ := Classical.choice (hR_prop (ray i 0).val (ray i 0).property).2.2
      obtain ⟨hl, hhe⟩ := Sigma.mk.inj (Subsingleton.elim
        (⟨w.obj.val, f.val⟩ : Costar (ray i 0).val) ⟨(α i).left, (α i).hom⟩)
      exact f.property ⟨i, total_eq_of_heq hl.symm rfl hhe.symm⟩
  exact ⟨n, α, part, hpair, hunion, hcomp_eq, hQ0_fin, finite_total_qblock α part hstar_fin,
    hQ0_cyc, hQi_equiv, hcut_prop⟩

private lemma rayCycleDecomposition_backward {W : Type u} [Quiver.{v} W] {b₀ : W}
    (hreach : ∀ w : W, Reachable b₀ w) (n : ℕ) (α : Fin n ↪ Total W)
    (part : Fin (n + 1) → Set W) (hpair : Pairwise fun i j ↦ Disjoint (part i) (part j))
    (hunion : ⋃ k, part k = Set.univ)
    (hcomp : ∀ ⦃a b : W⦄ (e : a ⟶ b),
      (⟨a, b, e⟩ : Total W) ∉ Set.range α → ∀ k, a ∈ part k ↔ b ∈ part k)
    (hQ0_fin : Finite (QBlock α part 0)) (hQ0_tot : Finite (Total (QBlock α part 0)))
    (hQ0_cyc : ∀ v : QBlock α part 0, LiesOnOrientedCycle v → Nonempty (Unique (Star v)))
    (hQi : ∀ i : Fin n, Nonempty (Quiver.Equiv (QBlock α part i.succ) NatRay))
    (hcut : ∀ i : Fin n, ∃ (u : QBlock α part 0) (v : QBlock α part i.succ),
      ¬ LiesOnOrientedCycle u ∧ TauCeti.Quiver.IsSource v ∧
      (α i).left = u.obj.val ∧
          (α i).right = v.obj.val) : Order.IsNoetherianPoset (OutPath W b₀) := by
  classical
  have := hQ0_tot
  have hα_left (i : Fin n) : (α i).left ∈ part 0 := by
    obtain ⟨u, _, -, -, hlu, -⟩ := hcut i; exact hlu ▸ u.obj.property
  have hpart_succ_fwd (i : Fin n) {a b : W} (ha : a ∈ part i.succ) (e : a ⟶ b) :
      b ∈ part i.succ := (hcomp e (fun ⟨j, hj⟩ ↦ by
    have hj' : (α j).left = a := congrArg Total.left hj
    exact (hpair (Fin.succ_ne_zero i).symm).le_bot ⟨hj' ▸ hα_left j, ha⟩) i.succ).mp ha
  have hpart_succ_reach (i : Fin n) {a b : W} (ha : a ∈ part i.succ) (p : Path a b) :
      b ∈ part i.succ := by
    induction p with | nil => exact ha | cons _ e ih => exact hpart_succ_fwd i ih e
  have hstar_succ_sub (i : Fin n) {w : W} (hw : w ∈ part i.succ) : Subsingleton (Star w) := by
    obtain ⟨eqi⟩ := hQi i; let wq : QBlock α part i.succ := ⟨⟨w, hw⟩⟩
    let _ : Unique (Star (eqi.objEquiv wq)) := NatRay.uniqueStar _
    let stEquiv : Star w ≃ Star wq := ⟨fun s ↦ ⟨⟨⟨s.1, hpart_succ_fwd i hw s.2⟩⟩, ⟨s.2,
      fun ⟨j, hj⟩ ↦ by
        have hj' : (α j).left = w := congrArg Total.left hj
        exact (hpair (Fin.succ_ne_zero i).symm).le_bot ⟨hj' ▸ hα_left j, hw⟩⟩⟩,
      fun s ↦ ⟨s.1.obj.val, s.2.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact @Unique.instSubsingleton _ (stEquiv.trans (eqi.starEquiv wq)).unique
  have hstar_fin (w : W) : Finite (Star w) := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ w)
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · let f : Star w → Fin n ⊕ Total (QBlock α part 0) := fun s ↦
        if h : (⟨w, s.1, s.2⟩ : Total W) ∈ Set.range α then .inl (Classical.choose h)
        else .inr ⟨⟨⟨w, hk⟩⟩, ⟨⟨s.1, (hcomp s.2 h 0).mp hk⟩⟩, ⟨s.2, h⟩⟩
      refine Finite.of_injective f fun ⟨y₁, e₁⟩ ⟨y₂, e₂⟩ hs ↦ ?_
      by_cases h₁ : (⟨w, y₁, e₁⟩ : Total W) ∈ Set.range α <;>
        by_cases h₂ : (⟨w, y₂, e₂⟩ : Total W) ∈ Set.range α <;>
        simp only [f, h₁, h₂, ↓reduceDIte] at hs <;> try cases hs
      · obtain ⟨-, rfl, he⟩ := Total.mk.inj ((Classical.choose_spec h₁).symm.trans
          ((congrArg α (Sum.inl.inj hs)).trans (Classical.choose_spec h₂)))
        cases eq_of_heq he; rfl
      · obtain ⟨-, hy, he⟩ := Total.mk.inj (Sum.inr.inj hs)
        obtain rfl : y₁ = y₂ := congrArg (fun u : QBlock α part 0 ↦ u.obj.val) hy
        exact congrArg (fun s : {e : w ⟶ y₁ // (⟨w, y₁, e⟩ : Total W) ∉ Set.range α} ↦
          (⟨y₁, s.val⟩ : Star w)) (eq_of_heq he)
    · have _ := hstar_succ_sub i hk; infer_instance
  have hcyc_trap (u : QBlock α part 0) (hu : LiesOnOrientedCycle u) {z : W} (r : Path u.obj.val z) :
      ∃ hz : z ∈ part 0, LiesOnOrientedCycle (⟨⟨z, hz⟩⟩ : QBlock α part 0) ∧
        Subsingleton (Star z) := by
    have hsub_star (v : QBlock α part 0) (hv : LiesOnOrientedCycle v) :
        Subsingleton (Star v.obj.val) := by
      have _ := Classical.choice (hQ0_cyc v hv)
      have hnot_left (i : Fin n) (heq : v.obj.val = (α i).left) : False := by
        obtain ⟨_, _, hnocyc, -, hlu, -⟩ := hcut i
        exact hnocyc (Induced.ext (Subtype.ext (heq.trans hlu)) ▸ hv)
      refine ⟨fun ⟨w₁, e₁⟩ ⟨w₂, e₂⟩ ↦ ?_⟩
      have h1 : (⟨v.obj.val, w₁, e₁⟩ : Total W) ∉ Set.range α :=
        fun ⟨i, hi⟩ ↦ hnot_left i (congrArg Total.left hi).symm
      have h2 : (⟨v.obj.val, w₂, e₂⟩ : Total W) ∉ Set.range α :=
        fun ⟨i, hi⟩ ↦ hnot_left i (congrArg Total.left hi).symm
      have hst := congrArg (fun s : Star v ↦ (⟨s.1.obj.val, s.2.val⟩ : Star v.obj.val))
        (Subsingleton.elim (⟨⟨⟨w₁, (hcomp e₁ h1 0).mp v.obj.property⟩⟩, ⟨e₁, h1⟩⟩ : Star v)
          ⟨⟨⟨w₂, (hcomp e₂ h2 0).mp v.obj.property⟩⟩, ⟨e₂, h2⟩⟩)
      obtain ⟨rfl, he⟩ := Sigma.mk.inj hst; cases eq_of_heq he; rfl
    induction r with
    | nil => exact ⟨u.obj.property, hu, hsub_star u hu⟩
    | @cons y z q e ih =>
      obtain ⟨hy, ⟨c, hc⟩, hy_sub⟩ := ih
      obtain ⟨y', e₀, c', _⟩ := Path.exists_toPath_comp_of_length_pos hc
      obtain ⟨hz_eq, _⟩ := Sigma.mk.inj (@Subsingleton.elim _ hy_sub ⟨z, e⟩ ⟨y'.obj.val, e₀.val⟩)
      have hz0 : z ∈ part 0 := hz_eq ▸ y'.obj.property; let zq : QBlock α part 0 := ⟨⟨z, hz0⟩⟩
      have hz_cyc : LiesOnOrientedCycle zq := by
        have hy'_eq : y' = zq := Induced.ext (Subtype.ext hz_eq.symm); subst hy'_eq
        exact ⟨c'.comp e₀.toPath, by rw [Path.length_comp, Path.length_toPath]; omega⟩
      exact ⟨hz0, hz_cyc, hsub_star zq hz_cyc⟩
  have hlift_Q0 : ∀ {a b : W} (p : Path a b) (ha : a ∈ part 0),
      (∀ t ∈ p.toTotalList, t ∉ Set.range α) →
      ∃ hb : b ∈ part 0, ∃ p₀ : Path (⟨⟨a, ha⟩⟩ : QBlock α part 0) ⟨⟨b, hb⟩⟩,
        p₀.toTotalList.map (fun t ↦ (⟨t.left.obj.val, t.right.obj.val, t.hom.val⟩ : Total W)) =
          p.toTotalList := by
    intro a b p ha hp; induction p with
    | nil => exact ⟨ha, .nil, by rw [Path.toTotalList_nil, Path.toTotalList_nil, List.map_nil]⟩
    | @cons y z q e ih =>
      have he : (⟨y, z, e⟩ : Total W) ∉ Set.range α := hp _ (by simp)
      obtain ⟨hy, q₀, hmap⟩ := ih fun t ht ↦ hp t (by simp [ht])
      refine ⟨(hcomp e he 0).mp hy, q₀.cons ⟨e, he⟩, ?_⟩
      rw [Path.toTotalList_cons, Path.toTotalList_cons, List.map_append, hmap]; rfl
  have hb₀_part0 : b₀ ∈ part 0 := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ b₀)
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · exact hk
    · obtain ⟨p⟩ := hreach (α i).left
      exact False.elim ((hpair (Fin.succ_ne_zero i).symm).le_bot
        ⟨hα_left i, hpart_succ_reach i hk p⟩)
  let _ := Fintype.ofFinite (QBlock α part 0)
  have hbranch_fin : {p : OutPath W b₀ | Nontrivial (Star p.target)}.Finite := by
    let noCut (p : {p : OutPath W b₀ // Nontrivial (Star p.target)}) :
        ∀ t ∈ p.val.path.toTotalList, t ∉ Set.range α := fun ⟨u, v, e⟩ huv ⟨i, hi⟩ ↦ by
      obtain ⟨_, p₂, _⟩ := exists_comp_of_mem_toTotalList huv
      obtain ⟨_, vq, -, _, -, hri⟩ := hcut i
      have hiv : v = vq.obj.val := (congrArg Total.right hi : (α i).right = v).symm.trans hri
      have _ := hstar_succ_sub i (hpart_succ_reach i (hiv ▸ vq.obj.property) p₂)
      exact absurd p.property (not_nontrivial_iff_subsingleton.mpr inferInstance)
    let mapList (p : {p : OutPath W b₀ // Nontrivial (Star p.target)}) :
        {l : List (Total (QBlock α part 0)) // l.length ≤ Fintype.card (QBlock α part 0)} :=
      let p₀ := Classical.choose (hlift_Q0 p.val.path hb₀_part0 (noCut p)).2
      have hnodup : p₀.vertices.Nodup := by
        by_contra hnot; obtain ⟨w₀, _, c, p₂, hc, _⟩ := exists_cycle_decomp_of_not_nodup hnot
        let incl0 : QBlock α part 0 ⥤q W := ⟨fun u ↦ u.obj.val, fun e ↦ e.val⟩
        obtain ⟨_, _, hsub⟩ := hcyc_trap w₀ ⟨c, hc⟩ (incl0.mapPath p₂)
        exact absurd p.property (not_nontrivial_iff_subsingleton.mpr hsub)
      ⟨p₀.toTotalList, by
        rw [Path.length_toTotalList]; have := hnodup.length_le_card
        rw [Path.vertices_length] at this
        change p₀.length + 1 ≤ Fintype.card (QBlock α part 0) at this; omega⟩
    have := finite_list_length_le (α := Total (QBlock α part 0)) (Fintype.card (QBlock α part 0))
    refine Set.finite_coe_iff.mp (Finite.of_injective mapList fun p₁ p₂ hp ↦ Subtype.ext <| ?_)
    have hmap := congrArg (List.map fun t : Total (QBlock α part 0) ↦
      (⟨t.left.obj.val, t.right.obj.val, t.hom.val⟩ : Total W)) (congrArg Subtype.val hp)
    dsimp only [mapList] at hmap
    rw [Classical.choose_spec (hlift_Q0 p₁.val.path hb₀_part0 (noCut p₁)).2,
      Classical.choose_spec (hlift_Q0 p₂.val.path hb₀_part0 (noCut p₂)).2] at hmap
    exact OutPath.ext_of_toTotalList hmap
  exact isNoetherianPoset_outPath_iff_finite_star_and_branching.mpr
    ⟨fun p ↦ hstar_fin p.target, hbranch_fin⟩

/-- **Höinghaus–Richter ray–cycle decomposition**: for any quiver `V` and vertex `x : V`,
`Order.IsNoetherianPoset (OutPath V x)` holds if and only if there exist `n : ℕ`, an injection
`α : Fin n ↪ Total (PathComponent V x)` of `n` cut arrows, and a pairwise-disjoint partition
`part : Fin (n + 1) → Set (PathComponent V x)` of `PathComponent V x` such that, writing
`W' := deleteArrows (Set.range α)` and
`Q k := Induced W' (fun u : part k ↦ deleteArrows.vertex (Set.range α) u.1)`,
1. every arrow of `W'` has both endpoints in the same block `part k`;
2. `Q 0` has finitely many vertices and finitely many arrows, and every vertex of `Q 0` lying on an
   oriented cycle in `Q 0` has a unique outgoing arrow in `Q 0`;
3. for every `i : Fin n`, `Q i.succ` is quiver-isomorphic (`Quiver.Equiv`) to `NatRay`;
4. for every `i : Fin n`, `α i` starts at a vertex of `Q 0` not lying on an oriented cycle in `Q 0`
   and terminates at the unique source vertex of `Q i.succ`. -/
theorem isNoetherianPoset_outPath_iff_rayCycleDecomposition {V : Type u} [Quiver.{v} V] (x : V) :
    Order.IsNoetherianPoset (OutPath V x) ↔
      ∃ (n : ℕ) (α : Fin n ↪ Total (PathComponent V x))
        (part : Fin (n + 1) → Set (PathComponent V x)),
        (Pairwise fun i j ↦ Disjoint (part i) (part j)) ∧ (⋃ k, part k = Set.univ) ∧
        (∀ ⦃a b : PathComponent V x⦄ (e : a ⟶ b),
          (⟨a, b, e⟩ : Total (PathComponent V x)) ∉ Set.range α →
            ∀ k, a ∈ part k ↔ b ∈ part k) ∧
        Finite (Induced (deleteArrows (Set.range α))
          (fun u : part 0 ↦ deleteArrows.vertex (Set.range α) u.val)) ∧
        Finite (Total (Induced (deleteArrows (Set.range α))
          (fun u : part 0 ↦ deleteArrows.vertex (Set.range α) u.val))) ∧
        (∀ v : Induced (deleteArrows (Set.range α))
          (fun u : part 0 ↦ deleteArrows.vertex (Set.range α) u.val),
          LiesOnOrientedCycle v → Nonempty (Unique (Star v))) ∧
        (∀ i : Fin n, Nonempty (Quiver.Equiv
          (Induced (deleteArrows (Set.range α))
            (fun u : part i.succ ↦ deleteArrows.vertex (Set.range α) u.val)) NatRay)) ∧
        (∀ i : Fin n, ∃ (u : Induced (deleteArrows (Set.range α))
            (fun u : part 0 ↦ deleteArrows.vertex (Set.range α) u.val))
          (v : Induced (deleteArrows (Set.range α))
            (fun u : part i.succ ↦ deleteArrows.vertex (Set.range α) u.val)),
          ¬ LiesOnOrientedCycle u ∧ TauCeti.Quiver.IsSource v ∧
          (α i).left = u.obj.val ∧ (α i).right = v.obj.val) := by
  rw [← (outPathPathComponentOrderIso V x).isNoetherianPoset_iff]
  refine ⟨rayCycleDecomposition_forward PathComponent.reachable_base, ?_⟩
  rintro ⟨n, α, part, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact rayCycleDecomposition_backward PathComponent.reachable_base n α part h1 h2 h3 h4 h5 h6 h7 h8

/-- **Finite-vertex criterion for left Noetherian quivers**: a quiver `V` on a finite vertex set is
left Noetherian if and only if every hom-type `a ⟶ b` is finite and every vertex lying on an
oriented cycle has a unique outgoing arrow (`Nonempty (Unique (Star v))`). -/
theorem isLeftNoetherian_iff_of_finite {V : Type u} [Quiver.{v} V] [Finite V] :
    IsLeftNoetherian V ↔
      (∀ a b : V, Finite (a ⟶ b)) ∧
        ∀ v : V, LiesOnOrientedCycle v → Nonempty (Unique (Star v)) := by
  classical
  constructor
  · intro h; refine ⟨fun a b ↦ ?_, fun v ⟨c, hc⟩ ↦ ?_⟩
    · have _ := (isNoetherianPoset_outPath_iff_finite_star_and_branching.mp (h a)).1 ⊤
      exact Finite.of_injective (fun e : a ⟶ b ↦ (⟨b, e⟩ : Star a))
        fun _ _ he ↦ eq_of_heq (Sigma.mk.inj he).2
    · have hsub := subsingleton_star_of_reachable_of_cycle (h v) Path.nil hc Path.nil
      obtain ⟨y, e, _, _⟩ := Path.exists_toPath_comp_of_length_pos hc
      exact ⟨@uniqueOfSubsingleton _ hsub ⟨y, e⟩⟩
  · rintro ⟨hhom, hcyc⟩ x
    have : Finite (PathComponent V x) :=
      Finite.of_injective PathComponent.val fun _ _ h ↦ PathComponent.ext h
    let α0 : Fin 0 ↪ Total (PathComponent V x) := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
    let part0 : Fin 1 → Set (PathComponent V x) := fun _ ↦ Set.univ
    let Q0 := QBlock α0 part0 0
    have hQ0_fin : Finite Q0 := Finite.of_equiv (PathComponent V x)
      ⟨fun w ↦ ⟨⟨w, trivial⟩⟩, fun u ↦ u.obj.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hpc_star : ∀ w : PathComponent V x, Finite (Star w) := fun w ↦
      have : ∀ b : PathComponent V x, Finite (w ⟶ b) := fun b ↦ hhom w.val b.val
      Quiver.instFiniteStar w
    have hQ0_cyc : ∀ v : Q0, LiesOnOrientedCycle v → Nonempty (Unique (Star v)) := by
      rintro v ⟨c, hc⟩
      obtain ⟨_⟩ := hcyc v.obj.val.val
        ⟨({ obj := fun u ↦ u.obj.val.val, map := fun e ↦ e.val } : Q0 ⥤q V).mapPath c,
          by simpa using hc⟩
      exact ⟨(_root_.Equiv.mk (fun s : Star v ↦ (⟨s.1.obj.val.val, s.2.val⟩ : Star v.obj.val.val))
        (fun s ↦ ⟨⟨⟨⟨s.1, v.obj.val.reachable.trans s.2.reachable⟩, trivial⟩⟩,
          ⟨s.2, fun ⟨i, _⟩ ↦ Fin.elim0 i⟩⟩)
        (fun ⟨⟨⟨⟨_, _⟩, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl) (fun ⟨_, _⟩ ↦ rfl)).unique⟩
    exact (isNoetherianPoset_outPath_iff_rayCycleDecomposition x).mpr
      ⟨0, α0, part0, fun i j hij ↦ absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij,
        Set.iUnion_const _, fun _ _ _ _ _ ↦ Iff.rfl, hQ0_fin,
        finite_total_qblock α0 part0 hpc_star, hQ0_cyc, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

end RayCycleDecomposition

end Quiver
