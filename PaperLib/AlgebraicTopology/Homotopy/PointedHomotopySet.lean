module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat
public import TauCeti.Topology.MappingSpace.Based
public import TauCeti.Topology.PathSpace.Loop

import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.Topology.PathSpace.Prepend

/-!
# Pointed Homotopy Sets, Pointed Homotopy Equivalences, and Loop-Homotopy Groups

For based topological spaces `(W, w₀)` and `(X, x₀)`, `TauCeti.PointedHomotopySet W w₀ X x₀`
(`[W, X]_*`) is the quotient of `TauCeti.BasedMap W X w₀ x₀` by pointed homotopy relative to `{w₀}`
(`TauCeti.pointedHomotopySetoid`), pointed at `PointedHomotopySet.const`. Postcomposition
`PointedHomotopySet.mapRight` (`g_*`) and precomposition `PointedHomotopySet.mapLeft` (`e^*`) make
`[W, X]_*` functorial in both variables up to pointed homotopy and canonically equivalent in a
single universe to morphisms in `TauCeti.PointedHomotopyCat`.

Bundled pointed homotopy equivalences `TauCeti.PointedHomotopyEquiv X x₀ Y y₀` satisfy reflexivity,
symmetry, and transitivity and induce pointed bijections on `[W, X]_*` in both variables. Pointwise
loop concatenation and reversal endow `[W, Ω X]_*` with a group structure and `[W, Ω (Ω X)]_*` with
an abelian group structure via Eckmann--Hilton interchange, functorial under
`PointedHomotopySet.loopMapRightHom` and `PointedHomotopySet.loopMapLeftHom`, and specializing at
`S^0 = (Bool, false)` to `π_0(X)` and `π_1(X, x₀)`.

## Main declarations

* `TauCeti.PointedHomotopySet`, `TauCeti.PointedHomotopySet.mk`, `TauCeti.PointedHomotopySet.const`,
  `TauCeti.PointedHomotopySet.mapRight`, `TauCeti.PointedHomotopySet.mapLeft`,
  `TauCeti.PointedHomotopySet.equivPointedHomotopyCatHom`: universe-polymorphic pointed homotopy
  sets `[W, X]_*`, functoriality, homotopy invariance, and bridge to `TauCeti.PointedHomotopyCat`.
* `TauCeti.PointedHomotopyEquiv`, `TauCeti.PointedHomotopyEquiv.refl`,
  `TauCeti.PointedHomotopyEquiv.symm`, `TauCeti.PointedHomotopyEquiv.trans`,
  `TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrRight`,
  `TauCeti.PointedHomotopyEquiv.pointedHomotopySetCongrLeft`: bundled pointed homotopy equivalences
  and induced pointed bijections on `[W, X]_*`.
* `TauCeti.BasedMap.loopTrans`, `TauCeti.BasedMap.loopSymm`,
  `TauCeti.PointedHomotopySet.instGroupLoop`, `TauCeti.PointedHomotopySet.instCommGroupDoubleLoop`,
  `TauCeti.PointedHomotopySet.loopMapRight`, `TauCeti.PointedHomotopySet.loopMapRightHom`,
  `TauCeti.PointedHomotopySet.loopMapLeftHom`: loop group and double-loop abelian group structures
  and induced homomorphisms.
* `TauCeti.BasedMap.boolHomeomorph`, `TauCeti.PointedHomotopySet.boolEquivZerothHomotopy`,
  `TauCeti.PointedHomotopySet.boolLoopMulEquivFundamentalGroupOp`,
  `TauCeti.PointedHomotopySet.boolLoopMulEquivFundamentalGroup`: `S^0 = (Bool, false)` evaluation
  homeomorphism, zeroth-homotopy bijection, and fundamental-group isomorphisms.
-/

public section

open CategoryTheory Function MulOpposite Set Topology Topology.Homotopy unitInterval

namespace TauCeti

/-! ### 1. Pointed homotopy sets -/

private def basedConst (W : Type*) [TopologicalSpace W] (w₀ : W) {X : Type*} [TopologicalSpace X]
    (x₀ : X) : BasedMap W X w₀ x₀ := ⟨ContinuousMap.const W x₀, rfl⟩

private def basedPrecomp {V W X : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [TopologicalSpace X] {v₀ : V} {w₀ : W} {x₀ : X} (e : C(V, W)) (he : e v₀ = w₀)
    (u : BasedMap W X w₀ x₀) : BasedMap V X v₀ x₀ :=
  ⟨u.val.comp e, (ContinuousMap.comp_apply u.val e v₀).trans ((congrArg u.val he).trans u.property)⟩

/-- The pointed homotopy set `[W, X]_*` of based continuous maps `(W, w₀) → (X, x₀)` modulo
homotopy relative to `{w₀}`, universe-polymorphic in both `W` and `X`. -/
@[expose] def PointedHomotopySet (W : Type*) [TopologicalSpace W] (w₀ : W)
    (X : Type*) [TopologicalSpace X] (x₀ : X) :=
  Quotient (pointedHomotopySetoid w₀ x₀)

namespace PointedHomotopySet

section Basic
variable {U V W X Y Z : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {u₀ : U} {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- The pointed homotopy class `[u] ∈ [W, X]_*` of a based map `u : BasedMap W X w₀ x₀`. -/
def mk (u : BasedMap W X w₀ x₀) : PointedHomotopySet W w₀ X x₀ :=
  Quotient.mk (pointedHomotopySetoid w₀ x₀) u

/-- Definitional unfolding of `PointedHomotopySet.mk`. -/
theorem mk_def (u : BasedMap W X w₀ x₀) :
    mk u = Quotient.mk (pointedHomotopySetoid w₀ x₀) u := by rw [mk]

/-- Induction principle for `PointedHomotopySet`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : PointedHomotopySet W w₀ X x₀ → Prop}
    (hmk : ∀ u : BasedMap W X w₀ x₀, motive (mk u))
    (c : PointedHomotopySet W w₀ X x₀) : motive c := Quotient.ind hmk c

/-- Surjectivity of `PointedHomotopySet.mk`. -/
theorem mk_surjective : Surjective (mk : BasedMap W X w₀ x₀ → PointedHomotopySet W w₀ X x₀) :=
  Quotient.mk_surjective

end Basic

/-- The distinguished basepoint class `[const_{x₀}]` in `PointedHomotopySet W w₀ X x₀`. -/
def const (W : Type*) [TopologicalSpace W] (w₀ : W) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopySet W w₀ X x₀ := mk (basedConst W w₀ x₀)

/-- Definitional unfolding of `PointedHomotopySet.const`. -/
theorem const_def (W : Type*) [TopologicalSpace W] (w₀ : W)
    (X : Type*) [TopologicalSpace X] (x₀ : X) :
    const W w₀ X x₀ = mk (⟨ContinuousMap.const W x₀, rfl⟩ : BasedMap W X w₀ x₀) := by
  rw [const, basedConst]

/-- `PointedHomotopySet W w₀ X x₀` is inhabited by `PointedHomotopySet.const`. -/
instance instInhabited (W : Type*) [TopologicalSpace W] (w₀ : W)
    (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Inhabited (PointedHomotopySet W w₀ X x₀) := ⟨const W w₀ X x₀⟩

section BasicMore
variable {U V W X Y Z : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {u₀ : U} {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- The class of the constant based map equals `PointedHomotopySet.const`. -/
@[simp, grind =] theorem mk_const :
    mk (⟨ContinuousMap.const W x₀, rfl⟩ : BasedMap W X w₀ x₀) = const W w₀ X x₀ :=
  (const_def W w₀ X x₀).symm

/-- Two based maps determine the same pointed homotopy class if and only if their underlying
continuous maps are homotopic relative to `{w₀}`. -/
@[simp, grind =] theorem mk_eq_mk_iff {u v : BasedMap W X w₀ x₀} :
    mk u = mk v ↔ u.val.HomotopicRel v.val {w₀} := by
  change Quotient.mk (pointedHomotopySetoid w₀ x₀) u =
    Quotient.mk (pointedHomotopySetoid w₀ x₀) v ↔ _
  rw [Quotient.eq, pointedHomotopySetoid_iff]

/-- A based map represents `const` iff it is homotopic relative to `{w₀}` to `const W x₀`. -/
theorem mk_eq_const_iff {u : BasedMap W X w₀ x₀} :
    mk u = const W w₀ X x₀ ↔ u.val.HomotopicRel (ContinuousMap.const W x₀) {w₀} := by
  rw [const_def, mk_eq_mk_iff]

/-- Covariant postcomposition `g_* : [W, X]_* → [W, Y]_*` along `g : C(X, Y)` (`hg : g x₀ = y₀`). -/
def mapRight (g : C(X, Y)) (hg : g x₀ = y₀) :
    PointedHomotopySet W w₀ X x₀ → PointedHomotopySet W w₀ Y y₀ :=
  Quotient.map (sa := pointedHomotopySetoid w₀ x₀) (sb := pointedHomotopySetoid w₀ y₀)
    (BasedMap.map g hg) fun u v h ↦ pointedHomotopySetoid_iff.mpr <| by
      have h0 : (BasedMap.map g hg u).val = g.comp u.val :=
        ContinuousMap.ext (BasedMap.map_apply _ _ _)
      have h1 : (BasedMap.map g hg v).val = g.comp v.val :=
        ContinuousMap.ext (BasedMap.map_apply _ _ _)
      rw [h0, h1]; exact (pointedHomotopySetoid_iff.mp h).comp_continuousMap g

/-- Evaluation of `mapRight g hg` on a representative `mk u`. -/
@[simp, grind =] theorem mapRight_mk (g : C(X, Y)) (hg : g x₀ = y₀) (u : BasedMap W X w₀ x₀) :
    mapRight g hg (mk u) = mk (BasedMap.map g hg u) := by rw [mapRight, mk, mk]; rfl

/-- `mapRight g hg` preserves the distinguished constant class `const`. -/
@[simp, grind =] theorem mapRight_const (g : C(X, Y)) (hg : g x₀ = y₀) :
    mapRight g hg (const W w₀ X x₀) = const W w₀ Y y₀ := by
  rw [const_def, mapRight_mk, const_def]; congr 1; apply Subtype.ext; ext w; simp [hg]

/-- Identity law for covariant postcomposition `mapRight`. -/
@[simp, grind =] theorem mapRight_id (c : PointedHomotopySet W w₀ X x₀) :
    mapRight (ContinuousMap.id X) rfl c = c := by
  induction c with | hmk u => exact (mapRight_mk _ rfl u).trans (congrArg mk (BasedMap.map_id u))

/-- Composition law for covariant postcomposition `mapRight`. -/
@[simp, grind =] theorem mapRight_comp (h : C(Y, Z)) (hh : h y₀ = z₀) (g : C(X, Y))
    (hg : g x₀ = y₀) (c : PointedHomotopySet W w₀ X x₀) :
    mapRight h hh (mapRight g hg c) =
      mapRight (h.comp g) ((ContinuousMap.comp_apply h g x₀).trans ((congrArg h hg).trans hh)) c :=
  by induction c with | hmk u => rw [mapRight_mk, mapRight_mk, mapRight_mk, BasedMap.map_comp]

/-- Pointed-homotopic maps `g₀ ≃_* g₁` relative to `{x₀}` induce identical postcomposition maps. -/
theorem mapRight_eq_of_homotopicRel {g₀ g₁ : C(X, Y)} (hg₀ : g₀ x₀ = y₀) (hg₁ : g₁ x₀ = y₀)
    (h : g₀.HomotopicRel g₁ {x₀}) :
    (mapRight g₀ hg₀ : PointedHomotopySet W w₀ X x₀ → PointedHomotopySet W w₀ Y y₀) =
      mapRight g₁ hg₁ := by
  funext c; induction c with | hmk u =>
  rw [mapRight_mk, mapRight_mk, mk_eq_mk_iff]
  have h0 : (BasedMap.map g₀ hg₀ u).val = g₀.comp u.val :=
    ContinuousMap.ext (BasedMap.map_apply _ _ _)
  have h1 : (BasedMap.map g₁ hg₁ u).val = g₁.comp u.val :=
    ContinuousMap.ext (BasedMap.map_apply _ _ _)
  rw [h0, h1]; exact (h.precomp u.val).mono fun w hw ↦
    by rw [mem_singleton_iff.mp hw]; exact u.property

/-- Contravariant precomposition `e^* : [W, X]_* → [V, X]_*` along `e : C(V, W)` (`he : e v₀ = w₀`).
-/
def mapLeft (e : C(V, W)) (he : e v₀ = w₀) :
    PointedHomotopySet W w₀ X x₀ → PointedHomotopySet V v₀ X x₀ :=
  Quotient.map (sa := pointedHomotopySetoid w₀ x₀) (sb := pointedHomotopySetoid v₀ x₀)
    (basedPrecomp e he) fun _ _ h ↦ pointedHomotopySetoid_iff.mpr <|
      ((pointedHomotopySetoid_iff.mp h).precomp e).mono fun _ hv ↦ by
        rw [mem_singleton_iff.mp hv]; exact he

/-- Evaluation of `mapLeft e he` on a representative `mk u`. -/
@[simp, grind =] theorem mapLeft_mk (e : C(V, W)) (he : e v₀ = w₀) (u : BasedMap W X w₀ x₀) :
    mapLeft e he (mk u) =
      mk ⟨u.val.comp e,
        (ContinuousMap.comp_apply u.val e v₀).trans ((congrArg u.val he).trans u.property)⟩ := by
  rw [mapLeft, mk, mk]; rfl

/-- `mapLeft e he` preserves the distinguished constant class `const`. -/
@[simp, grind =] theorem mapLeft_const (e : C(V, W)) (he : e v₀ = w₀) :
    mapLeft e he (const W w₀ X x₀) = const V v₀ X x₀ := by
  rw [const_def, mapLeft_mk, const_def]; rfl

/-- Identity law for contravariant precomposition `mapLeft`. -/
@[simp, grind =] theorem mapLeft_id (c : PointedHomotopySet W w₀ X x₀) :
    mapLeft (ContinuousMap.id W) rfl c = c := by
  induction c with | hmk u =>
  exact (mapLeft_mk (ContinuousMap.id W) rfl u).trans
    (congrArg mk (Subtype.ext (ContinuousMap.comp_id u.val)))

/-- Contravariant composition law for precomposition `mapLeft`. -/
@[simp, grind =] theorem mapLeft_comp (e₁ : C(V, W)) (he₁ : e₁ v₀ = w₀) (e₂ : C(U, V))
    (he₂ : e₂ u₀ = v₀) (c : PointedHomotopySet W w₀ X x₀) :
    mapLeft e₂ he₂ (mapLeft e₁ he₁ c) =
      mapLeft (e₁.comp e₂)
        ((ContinuousMap.comp_apply e₁ e₂ u₀).trans ((congrArg e₁ he₂).trans he₁)) c := by
  induction c with | hmk u => rw [mapLeft_mk, mapLeft_mk, mapLeft_mk]; rfl

/-- Pointed-homotopic maps `e₀ ≃_* e₁` relative to `{v₀}` induce identical precomposition maps. -/
theorem mapLeft_eq_of_homotopicRel {e₀ e₁ : C(V, W)} (he₀ : e₀ v₀ = w₀) (he₁ : e₁ v₀ = w₀)
    (h : e₀.HomotopicRel e₁ {v₀}) :
    (mapLeft e₀ he₀ : PointedHomotopySet W w₀ X x₀ → PointedHomotopySet V v₀ X x₀) =
      mapLeft e₁ he₁ := by
  funext c; induction c with | hmk u =>
  rw [mapLeft_mk, mapLeft_mk, mk_eq_mk_iff]; exact h.comp_continuousMap u.val

/-- Contravariant precomposition `e^*` and covariant postcomposition `g_*` commute on `[W, X]_*`. -/
theorem mapLeft_mapRight (e : C(V, W)) (he : e v₀ = w₀) (g : C(X, Y)) (hg : g x₀ = y₀)
    (c : PointedHomotopySet W w₀ X x₀) :
    mapLeft e he (mapRight g hg c) = mapRight g hg (mapLeft e he c) := by
  induction c with | hmk u =>
  rw [mapRight_mk, mapLeft_mk, mapLeft_mk, mapRight_mk]; congr 1; apply Subtype.ext; ext v; simp
end BasicMore

section CategoryBridge
universe u

/-- Canonical bijection between `PointedHomotopySet W w₀ X x₀` and
`PointedHomotopyCat.quotient.obj ⟨W, w₀⟩ ⟶ PointedHomotopyCat.quotient.obj ⟨X, x₀⟩` when `W` and
`X` inhabit the same universe `u`. -/
noncomputable def equivPointedHomotopyCatHom
    (W : Type u) [TopologicalSpace W] (w₀ : W) (X : Type u) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopySet W w₀ X x₀ ≃
      (PointedHomotopyCat.quotient.obj ⟨W, w₀⟩ ⟶ PointedHomotopyCat.quotient.obj ⟨X, x₀⟩) where
  toFun := Quotient.lift (s := pointedHomotopySetoid w₀ x₀)
    (fun u : BasedMap W X w₀ x₀ ↦
      PointedHomotopyCat.quotient.map
        (⟨u.val, u.property⟩ : (⟨W, w₀⟩ : BasedTopologicalSpace.{u}) ⟶ ⟨X, x₀⟩))
    fun u v h ↦ (PointedHomotopyCat.quotient_map_eq_iff
      (⟨u.val, u.property⟩ : (⟨W, w₀⟩ : BasedTopologicalSpace.{u}) ⟶ ⟨X, x₀⟩) ⟨v.val,
        v.property⟩).mpr
        (pointedHomotopySetoid_iff.mp h)
  invFun φ :=
    let f := PointedHomotopyCat.quotient.preimage φ; mk ⟨f.toContinuousMap, f.map_basepoint⟩
  left_inv c := by
    induction c with | hmk u =>
    let uHom : (⟨W, w₀⟩ : BasedTopologicalSpace.{u}) ⟶ ⟨X, x₀⟩ := ⟨u.val, u.property⟩
    exact mk_eq_mk_iff.mpr ((PointedHomotopyCat.quotient_map_eq_iff _ uHom).mp
      (PointedHomotopyCat.quotient.map_preimage (PointedHomotopyCat.quotient.map uHom)))
  right_inv φ := PointedHomotopyCat.quotient.map_preimage φ

/-- Forward evaluation of `equivPointedHomotopyCatHom` on a class `mk u`. -/
@[simp, grind =] theorem equivPointedHomotopyCatHom_mk
    {W X : Type u} [TopologicalSpace W] [TopologicalSpace X] {w₀ : W} {x₀ : X}
    (u : BasedMap W X w₀ x₀) :
    equivPointedHomotopyCatHom W w₀ X x₀ (mk u) =
      PointedHomotopyCat.quotient.map
        (⟨u.val, u.property⟩ : (⟨W, w₀⟩ : BasedTopologicalSpace.{u}) ⟶ ⟨X, x₀⟩) := by
  rw [equivPointedHomotopyCatHom, mk]; rfl

/-- Inverse evaluation of `equivPointedHomotopyCatHom` on a quotient morphism. -/
@[simp, grind =] theorem equivPointedHomotopyCatHom_symm_quotient_map
    {W X : Type u} [TopologicalSpace W] [TopologicalSpace X] {w₀ : W} {x₀ : X}
    (f : (⟨W, w₀⟩ : BasedTopologicalSpace.{u}) ⟶ ⟨X, x₀⟩) :
    (equivPointedHomotopyCatHom W w₀ X x₀).symm (PointedHomotopyCat.quotient.map f) =
      mk ⟨f.toContinuousMap, f.map_basepoint⟩ := by
  apply (equivPointedHomotopyCatHom W w₀ X x₀).injective
  rw [Equiv.apply_symm_apply, equivPointedHomotopyCatHom_mk]
  exact congrArg PointedHomotopyCat.quotient.map (BasedTopologicalSpace.Hom.ext rfl)
end CategoryBridge

end PointedHomotopySet

/-! ### 2. Bundled pointed homotopy equivalences -/

/-- A bundled pointed homotopy equivalence `(X, x₀) ≃_* (Y, y₀)` between based topological spaces,
consisting of based continuous maps `toFun : C(X, Y)` and `invFun : C(Y, X)` that are inverse up to
pointed homotopies relative to `{x₀}` and `{y₀}`. -/
@[ext]
structure PointedHomotopyEquiv (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) where
  /-- The forward continuous map `X → Y`. -/
  toFun : C(X, Y)
  /-- Basepoint preservation `toFun x₀ = y₀`. -/
  map_basepoint_toFun : toFun x₀ = y₀
  /-- The pointed-homotopy inverse continuous map `Y → X`. -/
  invFun : C(Y, X)
  /-- Basepoint preservation `invFun y₀ = x₀`. -/
  map_basepoint_invFun : invFun y₀ = x₀
  /-- Pointed homotopy `invFun ∘ toFun ≃_* id_X` relative to `{x₀}`. -/
  left_inv : (invFun.comp toFun).HomotopicRel (ContinuousMap.id X) {x₀}
  /-- Pointed homotopy `toFun ∘ invFun ≃_* id_Y` relative to `{y₀}`. -/
  right_inv : (toFun.comp invFun).HomotopicRel (ContinuousMap.id Y) {y₀}

namespace PointedHomotopyEquiv

variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Function coercion of `PointedHomotopyEquiv X x₀ Y y₀`. -/
@[expose, instance_reducible] def instCoeFun : CoeFun (PointedHomotopyEquiv X x₀ Y y₀)
    (fun _ ↦ X → Y) := ⟨fun e ↦ e.toFun⟩
attribute [instance] instCoeFun

/-- A pointed homotopy equivalence preserves the basepoint. -/
@[simp, grind =] theorem map_basepoint (e : PointedHomotopyEquiv X x₀ Y y₀) : e x₀ = y₀ :=
  e.map_basepoint_toFun

variable (X x₀) in
/-- Identity pointed homotopy equivalence on `(X, x₀)`. -/
def refl : PointedHomotopyEquiv X x₀ X x₀ :=
  ⟨ContinuousMap.id X, rfl, ContinuousMap.id X, rfl, .refl _, .refl _⟩

variable (X x₀) in
/-- The forward map of `PointedHomotopyEquiv.refl` is `ContinuousMap.id X`. -/
theorem refl_def : (refl X x₀).toFun = ContinuousMap.id X := by rw [refl]

/-- Pointwise evaluation of `PointedHomotopyEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (x : X) : refl X x₀ x = x := by rw [refl_def]; rfl

/-- Symmetric inverse of a pointed homotopy equivalence. -/
def symm (e : PointedHomotopyEquiv X x₀ Y y₀) : PointedHomotopyEquiv Y y₀ X x₀ :=
  ⟨e.invFun, e.map_basepoint_invFun, e.toFun, e.map_basepoint_toFun, e.right_inv, e.left_inv⟩

/-- The forward map of `e.symm` is `e.invFun`. -/
theorem symm_def (e : PointedHomotopyEquiv X x₀ Y y₀) : e.symm.toFun = e.invFun := by rw [symm]

/-- Double inversion `e.symm.symm = e` for pointed homotopy equivalences. -/
@[simp, grind =] theorem symm_symm (e : PointedHomotopyEquiv X x₀ Y y₀) : e.symm.symm = e := by
  ext x <;> rw [symm, symm]

/-- Coercion of `e.invFun` agrees with `e.symm`. -/
@[simp, grind =] theorem coe_invFun (e : PointedHomotopyEquiv X x₀ Y y₀) :
    (e.invFun : Y → X) = e.symm := by rw [symm_def]

/-- Transitive composition of pointed homotopy equivalences. -/
def trans (e₁ : PointedHomotopyEquiv X x₀ Y y₀) (e₂ : PointedHomotopyEquiv Y y₀ Z z₀) :
    PointedHomotopyEquiv X x₀ Z z₀ where
  toFun := e₂.toFun.comp e₁.toFun
  map_basepoint_toFun := (ContinuousMap.comp_apply e₂.toFun e₁.toFun x₀).trans
    ((congrArg e₂.toFun e₁.map_basepoint_toFun).trans e₂.map_basepoint_toFun)
  invFun := e₁.invFun.comp e₂.invFun
  map_basepoint_invFun := (ContinuousMap.comp_apply e₁.invFun e₂.invFun z₀).trans
    ((congrArg e₁.invFun e₂.map_basepoint_invFun).trans e₁.map_basepoint_invFun)
  left_inv := by
    rw [show (e₁.invFun.comp e₂.invFun).comp (e₂.toFun.comp e₁.toFun) =
      e₁.invFun.comp ((e₂.invFun.comp e₂.toFun).comp e₁.toFun) from ContinuousMap.ext fun _ ↦ rfl]
    exact (((e₂.left_inv.precomp e₁.toFun).mono fun x hx ↦ by
      rw [mem_singleton_iff.mp hx]; exact e₁.map_basepoint_toFun).comp_continuousMap
        e₁.invFun).trans e₁.left_inv
  right_inv := by
    rw [show (e₂.toFun.comp e₁.toFun).comp (e₁.invFun.comp e₂.invFun) =
      e₂.toFun.comp ((e₁.toFun.comp e₁.invFun).comp e₂.invFun) from ContinuousMap.ext fun _ ↦ rfl]
    exact (((e₁.right_inv.precomp e₂.invFun).mono fun z hz ↦ by
      rw [mem_singleton_iff.mp hz]; exact e₂.map_basepoint_invFun).comp_continuousMap
        e₂.toFun).trans e₂.right_inv

/-- The forward map of `e₁.trans e₂` is `e₂.toFun.comp e₁.toFun`. -/
theorem trans_def (e₁ : PointedHomotopyEquiv X x₀ Y y₀) (e₂ : PointedHomotopyEquiv Y y₀ Z z₀) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := by rw [trans]

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : PointedHomotopyEquiv X x₀ Y y₀)
    (e₂ : PointedHomotopyEquiv Y y₀ Z z₀) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rw [trans_def]; rfl

variable (W w₀) in
/-- Covariant pointed bijection `[W, X]_* ≃ [W, Y]_*` induced by `e : PointedHomotopyEquiv`. -/
def pointedHomotopySetCongrRight (e : PointedHomotopyEquiv X x₀ Y y₀) :
    PointedHomotopySet W w₀ X x₀ ≃ PointedHomotopySet W w₀ Y y₀ where
  toFun := PointedHomotopySet.mapRight e.toFun e.map_basepoint_toFun
  invFun := PointedHomotopySet.mapRight e.invFun e.map_basepoint_invFun
  left_inv c := by
    rw [PointedHomotopySet.mapRight_comp]
    exact (congrFun (PointedHomotopySet.mapRight_eq_of_homotopicRel _
      (rfl : ContinuousMap.id X x₀ = x₀) e.left_inv) c).trans (PointedHomotopySet.mapRight_id c)
  right_inv c := by
    rw [PointedHomotopySet.mapRight_comp]
    exact (congrFun (PointedHomotopySet.mapRight_eq_of_homotopicRel _
      (rfl : ContinuousMap.id Y y₀ = y₀) e.right_inv) c).trans (PointedHomotopySet.mapRight_id c)

variable (W w₀) in
/-- Underlying function of `e.pointedHomotopySetCongrRight W w₀`. -/
theorem pointedHomotopySetCongrRight_def (e : PointedHomotopyEquiv X x₀ Y y₀) :
    (e.pointedHomotopySetCongrRight W w₀ :
      PointedHomotopySet W w₀ X x₀ → PointedHomotopySet W w₀ Y y₀) =
      PointedHomotopySet.mapRight e.toFun e.map_basepoint_toFun := by
  rw [pointedHomotopySetCongrRight]; rfl

/-- Forward evaluation of `e.pointedHomotopySetCongrRight W w₀`. -/
@[simp, grind =] theorem pointedHomotopySetCongrRight_apply (e : PointedHomotopyEquiv X x₀ Y y₀)
    (c : PointedHomotopySet W w₀ X x₀) :
    e.pointedHomotopySetCongrRight W w₀ c =
      PointedHomotopySet.mapRight e.toFun e.map_basepoint_toFun c := by
  rw [pointedHomotopySetCongrRight]; rfl

/-- Inverse evaluation of `e.pointedHomotopySetCongrRight W w₀`. -/
@[simp, grind =] theorem pointedHomotopySetCongrRight_symm_apply
    (e : PointedHomotopyEquiv X x₀ Y y₀) (c : PointedHomotopySet W w₀ Y y₀) :
    (e.pointedHomotopySetCongrRight W w₀).symm c =
      PointedHomotopySet.mapRight e.invFun e.map_basepoint_invFun c := by
  rw [pointedHomotopySetCongrRight]; rfl

/-- `e.pointedHomotopySetCongrRight W w₀` preserves the constant class `const`. -/
@[grind =] theorem pointedHomotopySetCongrRight_const (e : PointedHomotopyEquiv X x₀ Y y₀) :
    e.pointedHomotopySetCongrRight W w₀ (PointedHomotopySet.const W w₀ X x₀) =
      PointedHomotopySet.const W w₀ Y y₀ := by simp

variable (Z z₀) in
/-- Contravariant pointed bijection `[Y, Z]_* ≃ [X, Z]_*` induced by `e : PointedHomotopyEquiv`. -/
def pointedHomotopySetCongrLeft (e : PointedHomotopyEquiv X x₀ Y y₀) :
    PointedHomotopySet Y y₀ Z z₀ ≃ PointedHomotopySet X x₀ Z z₀ where
  toFun := PointedHomotopySet.mapLeft e.toFun e.map_basepoint_toFun
  invFun := PointedHomotopySet.mapLeft e.invFun e.map_basepoint_invFun
  left_inv c := by
    rw [PointedHomotopySet.mapLeft_comp]
    exact (congrFun (PointedHomotopySet.mapLeft_eq_of_homotopicRel _
      (rfl : ContinuousMap.id Y y₀ = y₀) e.right_inv) c).trans (PointedHomotopySet.mapLeft_id c)
  right_inv c := by
    rw [PointedHomotopySet.mapLeft_comp]
    exact (congrFun (PointedHomotopySet.mapLeft_eq_of_homotopicRel _
      (rfl : ContinuousMap.id X x₀ = x₀) e.left_inv) c).trans (PointedHomotopySet.mapLeft_id c)

variable (Z z₀) in
/-- Underlying function of `e.pointedHomotopySetCongrLeft Z z₀`. -/
theorem pointedHomotopySetCongrLeft_def (e : PointedHomotopyEquiv X x₀ Y y₀) :
    (e.pointedHomotopySetCongrLeft Z z₀ :
      PointedHomotopySet Y y₀ Z z₀ → PointedHomotopySet X x₀ Z z₀) =
      PointedHomotopySet.mapLeft e.toFun e.map_basepoint_toFun := by
  rw [pointedHomotopySetCongrLeft]; rfl

/-- Forward evaluation of `e.pointedHomotopySetCongrLeft Z z₀`. -/
@[simp, grind =] theorem pointedHomotopySetCongrLeft_apply (e : PointedHomotopyEquiv X x₀ Y y₀)
    (c : PointedHomotopySet Y y₀ Z z₀) :
    e.pointedHomotopySetCongrLeft Z z₀ c =
      PointedHomotopySet.mapLeft e.toFun e.map_basepoint_toFun c := by
  rw [pointedHomotopySetCongrLeft]; rfl

/-- Inverse evaluation of `e.pointedHomotopySetCongrLeft Z z₀`. -/
@[simp, grind =] theorem pointedHomotopySetCongrLeft_symm_apply (e : PointedHomotopyEquiv X x₀ Y y₀)
    (c : PointedHomotopySet X x₀ Z z₀) :
    (e.pointedHomotopySetCongrLeft Z z₀).symm c =
      PointedHomotopySet.mapLeft e.invFun e.map_basepoint_invFun c := by
  rw [pointedHomotopySetCongrLeft]; rfl

/-- `e.pointedHomotopySetCongrLeft Z z₀` preserves the constant class `const`. -/
@[grind =] theorem pointedHomotopySetCongrLeft_const (e : PointedHomotopyEquiv X x₀ Y y₀) :
    e.pointedHomotopySetCongrLeft Z z₀ (PointedHomotopySet.const Y y₀ Z z₀) =
      PointedHomotopySet.const X x₀ Z z₀ := by simp

end PointedHomotopyEquiv

/-! ### 3. Loop-space group structures, functoriality, and S^0 evaluations -/

namespace BasedMap

section LoopOperations
variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {w₀ : W} {x₀ : X} {y₀ : Y}

/-- Pointwise loop concatenation `(u ⬝ v)(w) = u(w) ⬝ v(w)` on `BasedMap W (Ω X x₀) w₀ (.refl x₀)`.
-/
noncomputable def loopTrans (u v : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    BasedMap W (Ω X x₀) w₀ (Path.refl x₀) :=
  ⟨⟨fun w ↦ (u.val w).trans (v.val w), u.val.continuous.path_trans v.val.continuous⟩,
    (congrArg₂ Path.trans u.property v.property).trans Path.refl_trans_refl⟩

/-- Pointwise evaluation of `BasedMap.loopTrans`. -/
@[simp, grind =] theorem loopTrans_apply (u v : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) (w : W) :
    (loopTrans u v).val w = (u.val w).trans (v.val w) := by rw [loopTrans]; rfl

/-- Pointwise loop reversal `(u⁻¹)(w) = (u(w))⁻¹` on `BasedMap W (Ω X x₀) w₀ (.refl x₀)`. -/
def loopSymm (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    BasedMap W (Ω X x₀) w₀ (Path.refl x₀) :=
  ⟨⟨fun w ↦ (u.val w).symm, Path.continuous_symm.comp u.val.continuous⟩,
    (congrArg Path.symm u.property).trans Path.refl_symm⟩

/-- Pointwise evaluation of `BasedMap.loopSymm`. -/
@[simp, grind =] theorem loopSymm_apply (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) (w : W) :
    (loopSymm u).val w = (u.val w).symm := by rw [loopSymm]; rfl

/-- Postcomposition along `f.loopMap hf` distributes over `BasedMap.loopTrans`. -/
@[simp, grind =] theorem map_loopMap_loopTrans (f : C(X, Y)) (hf : f x₀ = y₀)
    (u v : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    map (f.loopMap hf) (f.loopMap_refl hf) (loopTrans u v) =
      loopTrans (map (f.loopMap hf) (f.loopMap_refl hf) u)
        (map (f.loopMap hf) (f.loopMap_refl hf) v) := by
  apply Subtype.ext; ext w; simp
end LoopOperations

section BoolHomeomorph

private theorem continuous_boolBranch {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (x₀ : X) (g : C(P, X)) :
    Continuous (fun pb : P × Bool ↦ Bool.rec (motive := fun _ ↦ X) x₀ (g pb.1) pb.2) := by
  have h2 : Continuous (fun bp : Bool × P ↦ Bool.rec (motive := fun _ ↦ X) x₀ (g bp.2) bp.1) := by
    rw [continuous_prod_of_discrete_left]; rintro (_ | _)
    · exact continuous_const
    · exact g.continuous
  exact h2.comp continuous_swap

/-- For `S^0 = (Bool, false)`, evaluation at `true` gives a homeomorphism
`BasedMap Bool X false x₀ ≃ₜ X`. -/
def boolHomeomorph (X : Type*) [TopologicalSpace X] (x₀ : X) : BasedMap Bool X false x₀ ≃ₜ X where
  toFun u := u.val true
  invFun x := ⟨⟨fun b ↦ Bool.rec x₀ x b, continuous_of_discreteTopology⟩, rfl⟩
  left_inv u := by
    apply Subtype.ext; ext b; cases b
    · exact u.property.symm
    · rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.eval continuous_const
  continuous_invFun := (ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_boolBranch x₀ (ContinuousMap.id X))).subtype_mk _

/-- Forward evaluation of `BasedMap.boolHomeomorph` at `true`. -/
@[simp, grind =] theorem boolHomeomorph_apply {X : Type*} [TopologicalSpace X] {x₀ : X}
    (u : BasedMap Bool X false x₀) : boolHomeomorph X x₀ u = u.val true := by
  rw [boolHomeomorph]; rfl

/-- Value at `true` of the inverse of `BasedMap.boolHomeomorph`. -/
@[simp, grind =] theorem boolHomeomorph_symm_apply_true {X : Type*} [TopologicalSpace X] {x₀ : X}
    (x : X) : ((boolHomeomorph X x₀).symm x).val true = x := by rw [boolHomeomorph]; rfl

/-- Value at `false` of the inverse of `BasedMap.boolHomeomorph`. -/
@[simp, grind =] theorem boolHomeomorph_symm_apply_false {X : Type*} [TopologicalSpace X] {x₀ : X}
    (x : X) : ((boolHomeomorph X x₀).symm x).val false = x₀ := by rw [boolHomeomorph]; rfl

/-- Two based maps `Bool → X` are pointed-homotopic iff their values at `true` are joined. -/
theorem bool_homotopicRel_iff_joined {X : Type*} [TopologicalSpace X] {x₀ : X}
    {u v : BasedMap Bool X false x₀} :
    u.val.HomotopicRel v.val {false} ↔ Joined (u.val true) (v.val true) :=
  ⟨fun ⟨H⟩ ↦ ⟨H.toHomotopy.evalAt true⟩, fun ⟨γ⟩ ↦
    ⟨{ toFun tb := Bool.rec x₀ (γ tb.1) tb.2
       continuous_toFun := continuous_boolBranch x₀ γ.toContinuousMap
       map_zero_left | false => u.property.symm | true => γ.source
       map_one_left | false => v.property.symm | true => γ.target
       prop' _ b hb := by rw [mem_singleton_iff.mp hb]; exact u.property.symm }⟩⟩
end BoolHomeomorph

end BasedMap

namespace PointedHomotopySet

section LoopGroup
variable {V W X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

private theorem loopTrans_homotopicRel {u₁ u₂ v₁ v₂ : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)}
    (hu : u₁.val.HomotopicRel u₂.val {w₀}) (hv : v₁.val.HomotopicRel v₂.val {w₀}) :
    (BasedMap.loopTrans u₁ v₁).val.HomotopicRel (BasedMap.loopTrans u₂ v₂).val {w₀} := by
  obtain ⟨Fu⟩ := hu; obtain ⟨Fv⟩ := hv
  exact ⟨{ toFun sw := (Fu sw).trans (Fv sw)
           continuous_toFun := Fu.continuous.path_trans Fv.continuous
           map_zero_left w := by simp
           map_one_left w := by simp
           prop' s w hw := by
             change (Fu (s, w)).trans (Fv (s, w)) = (u₁.val w).trans (v₁.val w)
             rw [Fu.eq_fst s hw, Fv.eq_fst s hw] }⟩

private theorem loopSymm_homotopicRel {u₁ u₂ : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)}
    (hu : u₁.val.HomotopicRel u₂.val {w₀}) :
    (BasedMap.loopSymm u₁).val.HomotopicRel (BasedMap.loopSymm u₂).val {w₀} := by
  obtain ⟨Fu⟩ := hu
  exact ⟨{ toFun sw := (Fu sw).symm
           continuous_toFun := Path.continuous_symm.comp Fu.continuous
           map_zero_left w := by simp
           map_one_left w := by simp
           prop' s w hw := by change (Fu (s, w)).symm = (u₁.val w).symm; rw [Fu.eq_fst s hw] }⟩

private theorem loopTrans_assoc_homotopicRel
    (u v z : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    (BasedMap.loopTrans (BasedMap.loopTrans u v) z).val.HomotopicRel
      (BasedMap.loopTrans u (BasedMap.loopTrans v z)).val {w₀} := by
  let φ : I → I := fun t ↦
    ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hφ : Continuous φ := by fun_prop
  have hφ₀ : φ 0 = 0 := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
  have hφ₁ : φ 1 = 1 := Subtype.ext Path.Homotopy.transAssocReparamAux_one
  let hrep := Path.reparamHomotopy (X := X) (x := x₀) (y := x₀) φ hφ hφ₀ hφ₁
  refine ⟨{
    toFun sw := hrep (σ sw.1, (BasedMap.loopTrans u (BasedMap.loopTrans v z)).val sw.2)
    continuous_toFun := hrep.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((BasedMap.loopTrans u (BasedMap.loopTrans v z)).val.continuous.comp continuous_snd))
    map_zero_left w := by
      change hrep (σ 0, (BasedMap.loopTrans u (BasedMap.loopTrans v z)).val w) =
        (BasedMap.loopTrans (BasedMap.loopTrans u v) z).val w
      rw [symm_zero, hrep.apply_one, BasedMap.loopTrans_apply, BasedMap.loopTrans_apply,
        BasedMap.loopTrans_apply, BasedMap.loopTrans_apply]
      exact (Path.Homotopy.trans_assoc_reparam (u.val w) (v.val w) (z.val w)).symm
    map_one_left w := by rw [show (1, w).1 = (1 : I) from rfl, symm_one]; exact hrep.apply_zero _
    prop' s w hw := by
      rw [mem_singleton_iff.mp hw]
      change hrep (σ s, (BasedMap.loopTrans u (BasedMap.loopTrans v z)).val w₀) =
        (BasedMap.loopTrans (BasedMap.loopTrans u v) z).val w₀
      rw [(BasedMap.loopTrans u (BasedMap.loopTrans v z)).property,
        (BasedMap.loopTrans (BasedMap.loopTrans u v) z).property]
      ext t; rw [Path.reparamHomotopy_apply]; rfl }⟩

private theorem loopTrans_one_left_homotopicRel
    (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    (BasedMap.loopTrans (basedConst W w₀ (Path.refl x₀)) u).val.HomotopicRel u.val {w₀} :=
  ⟨{ toFun sw := Path.delayReflLeft sw.1 (u.val sw.2)
     continuous_toFun := Path.continuous_delayReflLeft.comp
       (continuous_fst.prodMk (u.val.continuous.comp continuous_snd))
     map_zero_left w := Path.delayReflLeft_zero (u.val w)
     map_one_left w := Path.delayReflLeft_one (u.val w)
     prop' s w hw := by
       rw [mem_singleton_iff.mp hw]
       change Path.delayReflLeft s (u.val w₀) =
         (BasedMap.loopTrans (basedConst W w₀ (Path.refl x₀)) u).val w₀
       rw [BasedMap.loopTrans_apply, u.property, show (basedConst W w₀ (Path.refl x₀)).val w₀ =
         Path.refl x₀
         from rfl, Path.refl_trans_refl]; rfl }⟩

private theorem loopTrans_one_right_homotopicRel
    (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    (BasedMap.loopTrans u (basedConst W w₀ (Path.refl x₀))).val.HomotopicRel u.val {w₀} :=
  ⟨{ toFun sw := Path.delayReflRight sw.1 (u.val sw.2)
     continuous_toFun := Path.continuous_delayReflRight.comp
       (continuous_fst.prodMk (u.val.continuous.comp continuous_snd))
     map_zero_left w := Path.delayReflRight_zero (u.val w)
     map_one_left w := Path.delayReflRight_one (u.val w)
     prop' s w hw := by
       rw [mem_singleton_iff.mp hw]
       change Path.delayReflRight s (u.val w₀) =
         (BasedMap.loopTrans u (basedConst W w₀ (Path.refl x₀))).val w₀
       rw [BasedMap.loopTrans_apply, u.property, show (basedConst W w₀ (Path.refl x₀)).val w₀ =
         Path.refl x₀
         from rfl, Path.refl_trans_refl]; rfl }⟩

private theorem loopSymm_trans_homotopicRel
    (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    (BasedMap.loopTrans (BasedMap.loopSymm u) u).val.HomotopicRel
      (ContinuousMap.const W (Path.refl x₀)) {w₀} :=
  ⟨{ toFun sw := (Path.Homotopy.reflSymmTrans (u.val sw.2)).eval (σ sw.1)
     continuous_toFun := Path.continuous_uncurry_iff.1 <|
       (Path.continuous_uncurry_iff.2 (Path.continuous_symm.comp u.val.continuous)).comp
         ((continuous_snd.comp continuous_fst).prodMk <| Continuous.subtype_mk
           (Path.Homotopy.continuous_reflTransSymmAux.comp
             ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
               continuous_snd)) _)
     map_zero_left w := by
       change (Path.Homotopy.reflSymmTrans (u.val w)).eval (σ 0) =
         (BasedMap.loopTrans (BasedMap.loopSymm u) u).val w
       rw [symm_zero, BasedMap.loopTrans_apply, BasedMap.loopSymm_apply]
       exact (Path.Homotopy.reflSymmTrans (u.val w)).eval_one
     map_one_left w := by
       change (Path.Homotopy.reflSymmTrans (u.val w)).eval (σ 1) = Path.refl x₀
       rw [symm_one]; exact (Path.Homotopy.reflSymmTrans (u.val w)).eval_zero
     prop' s w hw := by
       rw [mem_singleton_iff.mp hw]; ext t
       change (Path.Homotopy.reflSymmTrans (u.val w₀)).eval (σ s) t =
         ((BasedMap.loopTrans (BasedMap.loopSymm u) u).val w₀) t
       rw [u.property, (BasedMap.loopTrans (BasedMap.loopSymm u) u).property]; rfl }⟩

/-- Pointwise loop concatenation descended to `[W, Ω X]_*`. -/
noncomputable def loopMul (a b : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :
    PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) :=
  Quotient.map₂ (sa := pointedHomotopySetoid w₀ (Path.refl x₀))
    (sb := pointedHomotopySetoid w₀ (Path.refl x₀)) (sc := pointedHomotopySetoid w₀ (Path.refl x₀))
    BasedMap.loopTrans (fun _ _ hu _ _ hv ↦ pointedHomotopySetoid_iff.mpr
      (loopTrans_homotopicRel (pointedHomotopySetoid_iff.mp hu) (pointedHomotopySetoid_iff.mp hv)))
    a b

/-- Quotient representative formula for `PointedHomotopySet.loopMul`. -/
theorem loopMul_def (u v : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    loopMul (mk u) (mk v) = mk (BasedMap.loopTrans u v) := by rw [loopMul, mk, mk, mk]; rfl

/-- Pointwise loop reversal descended to `[W, Ω X]_*`. -/
noncomputable def loopInv (a : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :
    PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) :=
  Quotient.map (sa := pointedHomotopySetoid w₀ (Path.refl x₀))
    (sb := pointedHomotopySetoid w₀ (Path.refl x₀)) BasedMap.loopSymm (fun _ _ hu ↦
      pointedHomotopySetoid_iff.mpr (loopSymm_homotopicRel (pointedHomotopySetoid_iff.mp hu))) a

/-- Quotient representative formula for `PointedHomotopySet.loopInv`. -/
theorem loopInv_def (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    loopInv (mk u) = mk (BasedMap.loopSymm u) := by rw [loopInv, mk, mk]; rfl

/-- Group multiplication on `[W, Ω X]_*` induced by pointwise loop concatenation. -/
@[expose, instance_reducible] noncomputable def instMulLoop :
    Mul (PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) := ⟨loopMul⟩
attribute [instance] instMulLoop

/-- Group identity `1 = const` on `[W, Ω X]_*`. -/
@[expose, instance_reducible] def instOneLoop :
    One (PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) := ⟨const W w₀ (Ω X x₀) (Path.refl x₀)⟩
attribute [instance] instOneLoop

/-- Group inversion on `[W, Ω X]_*` induced by pointwise loop reversal. -/
@[expose, instance_reducible] noncomputable def instInvLoop :
    Inv (PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) := ⟨loopInv⟩
attribute [instance] instInvLoop

/-- The identity element `1` of `[W, Ω X]_*` is `const`. -/
theorem one_loop_def :
    (1 : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) =
      const W w₀ (Ω X x₀) (Path.refl x₀) := rfl

/-- The constant class `const` in `[W, Ω X]_*` equals `1`. -/
@[simp, grind =] theorem const_eq_one_loop :
    const W w₀ (Ω X x₀) (Path.refl x₀) = (1 : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :=
  rfl

/-- Multiplication of classes in `[W, Ω X]_*` is given by `BasedMap.loopTrans`. -/
@[simp, grind =] theorem mk_mul_mk_loop (u v : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    mk u * mk v = mk (BasedMap.loopTrans u v) := loopMul_def u v

/-- Inversion of a class in `[W, Ω X]_*` is given by `BasedMap.loopSymm`. -/
@[simp, grind =] theorem inv_mk_loop (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    (mk u)⁻¹ = mk (BasedMap.loopSymm u) := loopInv_def u

/-- Group structure on `[W, Ω X]_*` induced by pointwise loop concatenation and reversal. -/
noncomputable instance instGroupLoop :
    Group (PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) where
  mul_assoc a b c := by
    induction a with | hmk u => induction b with | hmk v => induction c with | hmk z =>
    simp only [mk_mul_mk_loop, mk_eq_mk_iff]; exact loopTrans_assoc_homotopicRel u v z
  one_mul a := by
    induction a with | hmk u =>
    rw [one_loop_def, const_def, mk_mul_mk_loop, mk_eq_mk_iff]
    exact loopTrans_one_left_homotopicRel u
  mul_one a := by
    induction a with | hmk u =>
    rw [one_loop_def, const_def, mk_mul_mk_loop, mk_eq_mk_iff]
    exact loopTrans_one_right_homotopicRel u
  inv_mul_cancel a := by
    induction a with | hmk u =>
    rw [inv_mk_loop, mk_mul_mk_loop, one_loop_def, mk_eq_const_iff]
    exact loopSymm_trans_homotopicRel u

private noncomputable def doubleLoopInnerTrans
    (u v : BasedMap W (Ω (Ω X x₀) (Path.refl x₀)) w₀ (Path.refl (Path.refl x₀))) :
    BasedMap W (Ω (Ω X x₀) (Path.refl x₀)) w₀ (Path.refl (Path.refl x₀)) :=
  ⟨⟨fun w ↦
      { toFun s := (u.val w s).trans (v.val w s)
        continuous_toFun := (u.val w).continuous.path_trans (v.val w).continuous
        source' := by rw [(u.val w).source, (v.val w).source, Path.refl_trans_refl]
        target' := by rw [(u.val w).target, (v.val w).target, Path.refl_trans_refl] },
    Path.continuous_uncurry_iff.1 <|
      ((Path.continuous_uncurry_iff.2 u.val.continuous).path_trans
        (Path.continuous_uncurry_iff.2 v.val.continuous))⟩,
    by
      ext s t; change ((u.val w₀ s).trans (v.val w₀ s)) t = x₀
      rw [u.property, v.property, Path.refl_apply, Path.refl_trans_refl]; rfl⟩

private theorem doubleLoopInnerTrans_homotopicRel
    {u₁ u₂ v₁ v₂ : BasedMap W (Ω (Ω X x₀) (Path.refl x₀)) w₀ (Path.refl (Path.refl x₀))}
    (hu : u₁.val.HomotopicRel u₂.val {w₀}) (hv : v₁.val.HomotopicRel v₂.val {w₀}) :
    (doubleLoopInnerTrans u₁ v₁).val.HomotopicRel (doubleLoopInnerTrans u₂ v₂).val {w₀} := by
  obtain ⟨Fu⟩ := hu; obtain ⟨Fv⟩ := hv
  exact ⟨{
    toFun qw :=
      { toFun s := (Fu qw s).trans (Fv qw s)
        continuous_toFun := (Fu qw).continuous.path_trans (Fv qw).continuous
        source' := by rw [(Fu qw).source, (Fv qw).source, Path.refl_trans_refl]
        target' := by rw [(Fu qw).target, (Fv qw).target, Path.refl_trans_refl] }
    continuous_toFun := Path.continuous_uncurry_iff.1 <|
      ((Path.continuous_uncurry_iff.2 Fu.continuous).path_trans
        (Path.continuous_uncurry_iff.2 Fv.continuous))
    map_zero_left w := by ext s t; simp [doubleLoopInnerTrans]
    map_one_left w := by ext s t; simp [doubleLoopInnerTrans]
    prop' q w hw := by
      ext s t; change ((Fu (q, w) s).trans (Fv (q, w) s)) t = ((u₁.val w s).trans (v₁.val w s)) t
      rw [Fu.eq_fst q hw, Fv.eq_fst q hw] }⟩

private theorem doubleLoop_delay_homotopicRel
    (d : I → Ω X x₀ → Ω X x₀) (hd : Continuous fun p : I × Ω X x₀ ↦ d p.1 p.2)
    (hd1 : ∀ p, d 1 p = p) (hdr : ∀ q, d q (Path.refl x₀) = Path.refl x₀)
    (u' u : BasedMap W (Ω (Ω X x₀) (Path.refl x₀)) w₀ (Path.refl (Path.refl x₀)))
    (hu0 : ∀ w s, u'.val w s = d 0 (u.val w s)) :
    u'.val.HomotopicRel u.val {w₀} :=
  ⟨{ toFun qw :=
       { toFun s := d qw.1 (u.val qw.2 s)
         continuous_toFun := hd.comp (continuous_const.prodMk (u.val qw.2).continuous)
         source' := by rw [(u.val qw.2).source, hdr]
         target' := by rw [(u.val qw.2).target, hdr] }
     continuous_toFun := Path.continuous_uncurry_iff.1 <| hd.comp
       ((continuous_fst.comp continuous_fst).prodMk
         ((Path.continuous_uncurry_iff.2 u.val.continuous).comp
           ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
     map_zero_left w := by ext s t; exact (congrArg (· t) (hu0 w s)).symm
     map_one_left w := by ext s t; exact congrArg (· t) (hd1 (u.val w s))
     prop' q w hw := by
       rw [mem_singleton_iff.mp hw]; ext s t
       change d q (u.val w₀ s) t = u'.val w₀ s t
       rw [u.property, u'.property, Path.refl_apply, hdr] }⟩

private theorem doubleLoop_interchange
    (a b c d : BasedMap W (Ω (Ω X x₀) (Path.refl x₀)) w₀ (Path.refl (Path.refl x₀))) :
    doubleLoopInnerTrans (BasedMap.loopTrans a b) (BasedMap.loopTrans c d) =
      BasedMap.loopTrans (doubleLoopInnerTrans a c) (doubleLoopInnerTrans b d) := by
  apply Subtype.ext; ext w s t
  simp only [doubleLoopInnerTrans, BasedMap.loopTrans_apply, ContinuousMap.coe_mk, Path.coe_mk_mk,
    Path.trans_apply]
  by_cases ht : (t : ℝ) ≤ 2⁻¹ <;> by_cases hs : (s : ℝ) ≤ 2⁻¹ <;>
    simp [Path.trans_apply, ht, hs]

/-- Multiplication in `[W, Ω (Ω X)]_*` is commutative by Eckmann--Hilton middle-four interchange. -/
theorem mul_comm_doubleLoop
    (a b : PointedHomotopySet W w₀ (Ω (Ω X x₀) (Path.refl x₀)) (Path.refl (Path.refl x₀))) :
    a * b = b * a := by
  let m₁ : PointedHomotopySet W w₀ (Ω (Ω X x₀) (Path.refl x₀)) (Path.refl (Path.refl x₀)) →
      PointedHomotopySet W w₀ (Ω (Ω X x₀) (Path.refl x₀)) (Path.refl (Path.refl x₀)) →
      PointedHomotopySet W w₀ (Ω (Ω X x₀) (Path.refl x₀)) (Path.refl (Path.refl x₀)) :=
    Quotient.map₂ (sa := pointedHomotopySetoid w₀ (Path.refl (Path.refl x₀)))
    (sb := pointedHomotopySetoid w₀ (Path.refl (Path.refl x₀)))
    (sc := pointedHomotopySetoid w₀ (Path.refl (Path.refl x₀)))
    doubleLoopInnerTrans fun _ _ hu _ _ hv ↦ pointedHomotopySetoid_iff.mpr
      (doubleLoopInnerTrans_homotopicRel
        (pointedHomotopySetoid_iff.mp hu) (pointedHomotopySetoid_iff.mp hv))
  have hm₁_mk (u v) : m₁ (mk u) (mk v) = mk (doubleLoopInnerTrans u v) := by
    dsimp only [m₁]; rw [mk, mk, mk]; rfl
  have hu₁ : EckmannHilton.IsUnital m₁ 1 :=
    { left_id := fun c ↦ by
        induction c with | hmk u =>
        rw [one_loop_def, const_def, hm₁_mk, mk_eq_mk_iff]
        exact doubleLoop_delay_homotopicRel Path.delayReflLeft Path.continuous_delayReflLeft
          Path.delayReflLeft_one (fun _ ↦ Path.ext <| funext fun _ ↦ rfl) _ u
          fun w s ↦ (Path.delayReflLeft_zero (u.val w s)).symm
      right_id := fun c ↦ by
        induction c with | hmk u =>
        rw [one_loop_def, const_def, hm₁_mk, mk_eq_mk_iff]
        exact doubleLoop_delay_homotopicRel Path.delayReflRight Path.continuous_delayReflRight
          Path.delayReflRight_one (fun _ ↦ Path.ext <| funext fun _ ↦ rfl) _ u
          fun w s ↦ (Path.delayReflRight_zero (u.val w s)).symm }
  have hu₂ : EckmannHilton.IsUnital (· * ·)
      (1 : PointedHomotopySet W w₀ (Ω (Ω X x₀) (Path.refl x₀)) (Path.refl (Path.refl x₀))) :=
    { left_id := one_mul, right_id := mul_one }
  have hdistrib : ∀ x y z w, m₁ (x * y) (z * w) = m₁ x z * m₁ y w := by
    intro x y z w; induction x with | hmk ua => induction y with | hmk ub =>
    induction z with | hmk uc => induction w with | hmk ud =>
    simp only [mk_mul_mk_loop, hm₁_mk, doubleLoop_interchange]
  exact (EckmannHilton.mul_comm hu₁ hu₂ hdistrib).comm a b

/-- Commutative group structure on `[W, Ω (Ω X)]_*` via Eckmann--Hilton interchange. -/
noncomputable instance instCommGroupDoubleLoop :
    CommGroup (PointedHomotopySet W w₀ (Ω (Ω X x₀) (Path.refl x₀)) (Path.refl (Path.refl x₀))) :=
  { instGroupLoop with mul_comm := mul_comm_doubleLoop }

/-- Covariant loop postcomposition `(Ω f)_* : [W, Ω X]_* → [W, Ω Y]_*` induced by `f : C(X, Y)`
(`hf : f x₀ = y₀`). -/
noncomputable def loopMapRight (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) →
      PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀) :=
  mapRight (f.loopMap hf) (f.loopMap_refl hf)

/-- Definitional unfolding of `PointedHomotopySet.loopMapRight`. -/
theorem loopMapRight_def (f : C(X, Y)) (hf : f x₀ = y₀) :
    (loopMapRight f hf : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) →
      PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀)) =
      mapRight (f.loopMap hf) (f.loopMap_refl hf) := by rw [loopMapRight]

/-- Representative evaluation of `PointedHomotopySet.loopMapRight`. -/
@[simp, grind =] theorem loopMapRight_mk (f : C(X, Y)) (hf : f x₀ = y₀)
    (u : BasedMap W (Ω X x₀) w₀ (Path.refl x₀)) :
    loopMapRight f hf (mk u) = mk (BasedMap.map (f.loopMap hf) (f.loopMap_refl hf) u) := by
  rw [loopMapRight_def, mapRight_mk]

/-- `loopMapRight f hf` preserves the group identity `1`. -/
@[simp, grind =] theorem loopMapRight_one (f : C(X, Y)) (hf : f x₀ = y₀) :
    loopMapRight f hf (1 : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) = 1 := by
  rw [loopMapRight_def, one_loop_def, mapRight_const, const_eq_one_loop]

/-- Identity law for `PointedHomotopySet.loopMapRight`. -/
@[simp, grind =] theorem loopMapRight_id
    (c : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :
    loopMapRight (ContinuousMap.id X) rfl c = c := by
  rw [loopMapRight_def]
  exact (congrFun (mapRight_eq_of_homotopicRel _
    (rfl : ContinuousMap.id (Ω X x₀) (Path.refl x₀) = Path.refl x₀)
    (ContinuousMap.loopMap_id (x := x₀) ▸ ContinuousMap.HomotopicRel.refl _)) c).trans
    (mapRight_id c)

/-- Composition law for `PointedHomotopySet.loopMapRight`. -/
@[simp, grind =] theorem loopMapRight_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y))
    (hf : f x₀ = y₀) (c : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :
    loopMapRight g hg (loopMapRight f hf c) =
      loopMapRight (g.comp f)
        ((ContinuousMap.comp_apply g f x₀).trans ((congrArg g hf).trans hg)) c := by
  rw [loopMapRight_def, loopMapRight_def, mapRight_comp, loopMapRight_def]
  exact congrFun
    (mapRight_eq_of_homotopicRel _ _ (by rw [ContinuousMap.loopMap_comp g hg f hf]; exact .refl _))
    c

/-- Group homomorphism `(Ω f)_* : [W, Ω X]_* →* [W, Ω Y]_*` induced by `f : C(X, Y)`. -/
noncomputable def loopMapRightHom (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) →*
      PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀) where
  toFun := loopMapRight f hf
  map_one' := loopMapRight_one f hf
  map_mul' a b := by
    induction a with | hmk u => induction b with | hmk v =>
    simp only [mk_mul_mk_loop, loopMapRight_mk, BasedMap.map_loopMap_loopTrans]

/-- Underlying function of `PointedHomotopySet.loopMapRightHom`. -/
theorem loopMapRightHom_def (f : C(X, Y)) (hf : f x₀ = y₀) :
    (loopMapRightHom f hf : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) →
      PointedHomotopySet W w₀ (Ω Y y₀) (Path.refl y₀)) = loopMapRight f hf := by
  rw [loopMapRightHom]; rfl

/-- Evaluation of `PointedHomotopySet.loopMapRightHom`. -/
@[simp, grind =] theorem loopMapRightHom_apply (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :
    loopMapRightHom f hf c = loopMapRight f hf c := by rw [loopMapRightHom_def]

/-- Group homomorphism `e^* : [W, Ω X]_* →* [V, Ω X]_*` induced by precomposition along `e`. -/
noncomputable def loopMapLeftHom (e : C(V, W)) (he : e v₀ = w₀) :
    PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) →*
      PointedHomotopySet V v₀ (Ω X x₀) (Path.refl x₀) where
  toFun := mapLeft e he
  map_one' := by rw [one_loop_def, mapLeft_const, const_eq_one_loop]
  map_mul' a b := by
    induction a with | hmk u => induction b with | hmk v =>
    rw [mk_mul_mk_loop, mapLeft_mk, mapLeft_mk, mapLeft_mk, mk_mul_mk_loop]
    exact congrArg mk (Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl)

/-- Underlying function of `PointedHomotopySet.loopMapLeftHom`. -/
theorem loopMapLeftHom_def (e : C(V, W)) (he : e v₀ = w₀) :
    (loopMapLeftHom e he : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀) →
      PointedHomotopySet V v₀ (Ω X x₀) (Path.refl x₀)) = mapLeft e he := by
  rw [loopMapLeftHom]; rfl

/-- Evaluation of `PointedHomotopySet.loopMapLeftHom`. -/
@[simp, grind =] theorem loopMapLeftHom_apply (e : C(V, W)) (he : e v₀ = w₀)
    (c : PointedHomotopySet W w₀ (Ω X x₀) (Path.refl x₀)) :
    loopMapLeftHom e he c = mapLeft e he c := by rw [loopMapLeftHom_def]
end LoopGroup

section BoolZeroSphere
variable {X : Type*} [TopologicalSpace X] {x₀ : X}

variable (X x₀) in
/-- Canonical pointed bijection `[S^0, X]_* ≃ π_0(X)` for `S^0 = (Bool, false)`, sending `const` to
`⟦x₀⟧` and `[u]` to `⟦u true⟧`. -/
noncomputable def boolEquivZerothHomotopy :
    PointedHomotopySet Bool false X x₀ ≃ ZerothHomotopy X :=
  Quotient.congr (ra := pointedHomotopySetoid false x₀) (rb := pathSetoid X)
    (BasedMap.boolHomeomorph X x₀).toEquiv fun u v ↦ by
      change pointedHomotopySetoid false x₀ u v ↔
        Joined (BasedMap.boolHomeomorph X x₀ u) (BasedMap.boolHomeomorph X x₀ v)
      rw [BasedMap.boolHomeomorph_apply, BasedMap.boolHomeomorph_apply]
      exact pointedHomotopySetoid_iff.trans BasedMap.bool_homotopicRel_iff_joined

/-- Representative evaluation of `boolEquivZerothHomotopy`. -/
@[simp, grind =] theorem boolEquivZerothHomotopy_mk (u : BasedMap Bool X false x₀) :
    boolEquivZerothHomotopy X x₀ (mk u) = ZerothHomotopy.mk (u.val true) := by
  change Quotient.congr (BasedMap.boolHomeomorph X x₀).toEquiv _
    (Quotient.mk (pointedHomotopySetoid false x₀) u) = _
  rw [Quotient.congr_mk]; exact congrArg ZerothHomotopy.mk (BasedMap.boolHomeomorph_apply u)

/-- Inverse evaluation of `boolEquivZerothHomotopy` on `ZerothHomotopy.mk x`. -/
@[simp, grind =] theorem boolEquivZerothHomotopy_symm_mk (x : X) :
    (boolEquivZerothHomotopy X x₀).symm (ZerothHomotopy.mk x) =
      mk ((BasedMap.boolHomeomorph X x₀).symm x) := by
  apply (boolEquivZerothHomotopy X x₀).injective
  rw [Equiv.apply_symm_apply, boolEquivZerothHomotopy_mk, BasedMap.boolHomeomorph_symm_apply_true]

/-- `boolEquivZerothHomotopy` sends the constant class `const` to `ZerothHomotopy.mk x₀`. -/
@[simp, grind =] theorem boolEquivZerothHomotopy_const :
    boolEquivZerothHomotopy X x₀ (const Bool false X x₀) = ZerothHomotopy.mk x₀ := by
  rw [const_def, boolEquivZerothHomotopy_mk, ContinuousMap.const_apply]

variable (X x₀) in
/-- Canonical group isomorphism `[S^0, Ω X]_* ≃* (FundamentalGroup X x₀)ᵐᵒᵖ`. -/
noncomputable def boolLoopMulEquivFundamentalGroupOp :
    PointedHomotopySet Bool false (Ω X x₀) (Path.refl x₀) ≃* (FundamentalGroup X x₀)ᵐᵒᵖ where
  toEquiv := ((boolEquivZerothHomotopy (Ω X x₀) (Path.refl x₀)).trans
    HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup).trans MulOpposite.opEquiv
  map_mul' a b := by
    induction a with | hmk u => induction b with | hmk v =>
    apply unop_injective
    change unop (op (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
        (boolEquivZerothHomotopy _ _ (mk u * mk v)))) =
      unop (op (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
        (boolEquivZerothHomotopy _ _ (mk u))) *
        op (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
          (boolEquivZerothHomotopy _ _ (mk v))))
    rw [unop_mul, unop_op, unop_op, unop_op, mk_mul_mk_loop, boolEquivZerothHomotopy_mk,
      boolEquivZerothHomotopy_mk, boolEquivZerothHomotopy_mk, BasedMap.loopTrans_apply]
    have hmk (p : Ω X x₀) : ZerothHomotopy.mk p = (⟦p⟧ : ZerothHomotopy (Ω X x₀)) := rfl
    rw [hmk, hmk, hmk, HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk,
      HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk,
      HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk]
    ext; exact Path.Homotopic.Quotient.mk_trans (u.val true) (v.val true)

/-- Representative evaluation of `boolLoopMulEquivFundamentalGroupOp`. -/
@[simp, grind =] theorem boolLoopMulEquivFundamentalGroupOp_mk
    (u : BasedMap Bool (Ω X x₀) false (Path.refl x₀)) :
    boolLoopMulEquivFundamentalGroupOp X x₀ (mk u) =
      op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.val true))) := by
  change op (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
    (boolEquivZerothHomotopy (Ω X x₀) (Path.refl x₀) (mk u))) = _
  rw [boolEquivZerothHomotopy_mk]
  exact congrArg op (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk (u.val true))

variable (X x₀) in
/-- Canonical group isomorphism `[S^0, Ω X]_* ≃* FundamentalGroup X x₀` via group inversion. -/
noncomputable def boolLoopMulEquivFundamentalGroup :
    PointedHomotopySet Bool false (Ω X x₀) (Path.refl x₀) ≃* FundamentalGroup X x₀ :=
  (boolLoopMulEquivFundamentalGroupOp X x₀).trans (MulEquiv.inv' (FundamentalGroup X x₀)).symm

variable (X x₀) in
/-- Explicit definitional unfolding of `boolLoopMulEquivFundamentalGroup`. -/
theorem boolLoopMulEquivFundamentalGroup_def :
    boolLoopMulEquivFundamentalGroup X x₀ =
      (boolLoopMulEquivFundamentalGroupOp X x₀).trans
        (MulEquiv.inv' (FundamentalGroup X x₀)).symm := by rw [boolLoopMulEquivFundamentalGroup]

/-- Representative evaluation of `boolLoopMulEquivFundamentalGroup`. -/
@[simp, grind =] theorem boolLoopMulEquivFundamentalGroup_mk
    (u : BasedMap Bool (Ω X x₀) false (Path.refl x₀)) :
    boolLoopMulEquivFundamentalGroup X x₀ (mk u) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.val true).symm) := by
  rw [boolLoopMulEquivFundamentalGroup_def, MulEquiv.trans_apply,
    boolLoopMulEquivFundamentalGroupOp_mk]
  change (unop (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.val true)))))⁻¹ = _
  rw [unop_op, FundamentalGroup.inv_def]
  ext; exact (Path.Homotopic.Quotient.mk_symm (u.val true)).symm
end BoolZeroSphere

end PointedHomotopySet

end TauCeti
