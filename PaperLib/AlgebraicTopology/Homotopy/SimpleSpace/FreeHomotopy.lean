module

public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.HSpaces
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.Topology.WedgeSum

import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Free Homotopy Classes, H-Space Simplicity, and Separation Witnesses

Building on `PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.Basic`, this module develops the
free-homotopy characterization of `n`-simple spaces, simplicity of topological H-spaces and
topological groups, and `[Nontrivial]` separation witnesses:

1. **Free sphere homotopy classes (`ContinuousMap.FreeHomotopySet`,
   `HomotopyGroup.toFreeSphere`)**: the set `[B, X]` of free homotopy classes of continuous maps
   `C(B, X)` and the basepoint-forgetting map `π_ n X x₀ → [Sⁿ, X]`, whose fibers are precisely
   the `FundamentalGroup X x₀`-orbits, which is surjective when `X` is path-connected (`n ≥ 1`),
   and which is injective (hence bijective on path-connected `X`) if and only if `X` is `n`-simple
   at `x₀` (`TopologicalSpace.IsNSimpleAt.freeSphereEquiv`);
2. **H-space and topological-group simplicity and separation witnesses**: every `HSpace X` is
   `N`-simple at `HSpace.e`, hence path-connected H-spaces and arbitrary topological groups are
   homotopy-simple; `Circle × Circle` is a `[Nontrivial]` homotopy-simple space that is not simply
   connected, while the figure-eight wedge sum `S¹ ∨ S¹` is a `[Nontrivial]` path-connected space
   that is neither `1`-simple nor homotopy-simple and admits no `HSpace` structure.

## Main declarations

- `ContinuousMap.freeHomotopySetoid`, `ContinuousMap.FreeHomotopySet`,
  `ContinuousMap.FreeHomotopySet.mk`, `ContinuousMap.FreeHomotopySet.mapLeft`,
  `ContinuousMap.FreeHomotopySet.mapRight`, `ContinuousMap.HomotopyEquiv.freeHomotopySetCongr`,
  `HomotopyGroup.toFreeSphere`, `HomotopyGroup.toFreeSphere_eq_iff_mem_orbit`,
  `HomotopyGroup.surjective_toFreeSphere`, `HomotopyGroup.injective_toFreeSphere_iff_isNSimpleAt`,
  `HomotopyGroup.bijective_toFreeSphere_iff_isNSimpleAt`,
  `TopologicalSpace.IsNSimpleAt.freeSphereEquiv`: free homotopy classes and orbit/simplicity
  correspondence for `[Sⁿ, X]`.
- `HSpace.isSimpleAt_e`, `HSpace.isNSimpleAt_e`, `HSpace.isNSimple`, `HSpace.isHomotopySimple`,
  `IsTopologicalGroup.isSimpleAt`, `IsTopologicalGroup.isHomotopySimple`,
  `TopologicalSpace.isHomotopySimple_and_not_simplyConnectedSpace_circle_prod_circle`,
  `TauCeti.not_isNSimple_one_wedgeSum_circle_fin_two`,
  `TauCeti.not_isHomotopySimple_wedgeSum_circle_fin_two`,
  `TauCeti.not_isHomotopySimple_and_isEmpty_hSpace_wedgeSum_circle_fin_two`: H-space simplicity and
  `[Nontrivial]` separation witnesses.
-/

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy HSpaces ContinuousMap

/-! ### Free Homotopy Sets and Free Sphere Classes -/

namespace ContinuousMap

/-- The free-homotopy setoid on `C(B, X)` identifying continuous maps connected by a homotopy. -/
@[instance_reducible]
def freeHomotopySetoid (B X : Type*) [TopologicalSpace B] [TopologicalSpace X] :
    Setoid C(B, X) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

/-- The set `[B, X]` of free homotopy classes of continuous maps from `B` to `X`. -/
def FreeHomotopySet (B X : Type*) [TopologicalSpace B] [TopologicalSpace X] : Type _ :=
  Quotient (freeHomotopySetoid B X)

section FreeHomotopy

variable {A B C X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (B X) in
/-- Explicit definitional unfolding of `ContinuousMap.freeHomotopySetoid`. -/
theorem freeHomotopySetoid_def :
    freeHomotopySetoid B X = ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩ :=
  rfl

/-- Two continuous maps are related by `ContinuousMap.freeHomotopySetoid` if and only if they are
freely homotopic. -/
@[grind =]
theorem freeHomotopySetoid_r_iff {f g : C(B, X)} :
    (freeHomotopySetoid B X).r f g ↔ f.Homotopic g :=
  Iff.rfl

namespace FreeHomotopySet

/-- The free homotopy class `[f] ∈ [B, X]` of a continuous map `f : C(B, X)`. -/
def mk (f : C(B, X)) : FreeHomotopySet B X :=
  Quotient.mk (freeHomotopySetoid B X) f

/-- Explicit definitional unfolding of `ContinuousMap.FreeHomotopySet.mk`. -/
theorem mk_def (f : C(B, X)) :
    mk f = Quotient.mk (freeHomotopySetoid B X) f :=
  rfl

/-- Two continuous maps represent the same free homotopy class in `[B, X]` if and only if they are
freely homotopic. -/
@[simp, grind =]
theorem mk_eq_mk_iff {f g : C(B, X)} :
    mk f = mk g ↔ f.Homotopic g :=
  Quotient.eq (r := freeHomotopySetoid B X)

/-- Surjectivity of `ContinuousMap.FreeHomotopySet.mk`. -/
theorem mk_surjective : Function.Surjective (mk : C(B, X) → FreeHomotopySet B X) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `ContinuousMap.FreeHomotopySet`. -/
@[elab_as_elim]
theorem ind {motive : FreeHomotopySet B X → Prop} (h : ∀ f : C(B, X), motive (mk f))
    (q : FreeHomotopySet B X) : motive q :=
  Quotient.ind h q

/-- Contravariant precomposition map `[B, X] → [A, X]` induced by `φ : C(A, B)`. -/
def mapLeft (φ : C(A, B)) : FreeHomotopySet B X → FreeHomotopySet A X :=
  Quotient.map (fun f ↦ f.comp φ) fun _ _ h ↦ Homotopic.comp h (.refl φ)

/-- Explicit definitional unfolding of `ContinuousMap.FreeHomotopySet.mapLeft`. -/
theorem mapLeft_def (φ : C(A, B)) :
    mapLeft (X := X) φ = Quotient.map (fun f ↦ f.comp φ) fun _ _ h ↦ Homotopic.comp h (.refl φ) :=
  rfl

/-- Evaluation of `ContinuousMap.FreeHomotopySet.mapLeft` on a representative class. -/
@[simp, grind =]
theorem mapLeft_mk (φ : C(A, B)) (f : C(B, X)) :
    mapLeft φ (mk f) = mk (f.comp φ) :=
  rfl

/-- Precomposing free homotopy classes with the identity map acts as the identity. -/
@[simp, grind =]
theorem mapLeft_id :
    mapLeft (ContinuousMap.id B) = (id : FreeHomotopySet B X → FreeHomotopySet B X) := by
  funext q
  induction q using ind with
  | h f => simp

/-- Contravariant functoriality of `ContinuousMap.FreeHomotopySet.mapLeft`. -/
theorem mapLeft_comp (ψ : C(B, C)) (φ : C(A, B)) :
    mapLeft (X := X) (ψ.comp φ) = mapLeft φ ∘ mapLeft ψ := by
  funext q
  induction q using ind with
  | h f => rfl

/-- Homotopic domain maps induce identical precomposition maps on `FreeHomotopySet`. -/
theorem mapLeft_eq_of_homotopic {φ₁ φ₂ : C(A, B)} (h : φ₁.Homotopic φ₂) :
    mapLeft (X := X) φ₁ = mapLeft (X := X) φ₂ := by
  funext q
  induction q using ind with
  | h f => exact mk_eq_mk_iff.2 ((Homotopic.refl f).comp h)

/-- Covariant postcomposition map `[B, X] → [B, Y]` induced by `ψ : C(X, Y)`. -/
def mapRight (ψ : C(X, Y)) : FreeHomotopySet B X → FreeHomotopySet B Y :=
  Quotient.map (fun f ↦ ψ.comp f) fun _ _ h ↦ Homotopic.comp (.refl ψ) h

/-- Explicit definitional unfolding of `ContinuousMap.FreeHomotopySet.mapRight`. -/
theorem mapRight_def (ψ : C(X, Y)) :
    mapRight (B := B) ψ = Quotient.map (fun f ↦ ψ.comp f) fun _ _ h ↦ Homotopic.comp (.refl ψ) h :=
  rfl

/-- Evaluation of `ContinuousMap.FreeHomotopySet.mapRight` on a representative class. -/
@[simp, grind =]
theorem mapRight_mk (ψ : C(X, Y)) (f : C(B, X)) :
    mapRight ψ (mk f) = mk (ψ.comp f) :=
  rfl

/-- Postcomposing free homotopy classes with the identity map acts as the identity. -/
@[simp, grind =]
theorem mapRight_id :
    mapRight (ContinuousMap.id X) = (id : FreeHomotopySet B X → FreeHomotopySet B X) := by
  funext q
  induction q using ind with
  | h f => simp

/-- Covariant functoriality of `ContinuousMap.FreeHomotopySet.mapRight`. -/
theorem mapRight_comp (χ : C(Y, Z)) (ψ : C(X, Y)) :
    mapRight (B := B) (χ.comp ψ) = mapRight χ ∘ mapRight ψ := by
  funext q
  induction q using ind with
  | h f => rfl

/-- Homotopic target maps induce identical postcomposition maps on `FreeHomotopySet`. -/
theorem mapRight_eq_of_homotopic {ψ₁ ψ₂ : C(X, Y)} (h : ψ₁.Homotopic ψ₂) :
    mapRight (B := B) ψ₁ = mapRight (B := B) ψ₂ := by
  funext q
  induction q using ind with
  | h f => exact mk_eq_mk_iff.2 (h.comp (.refl f))

end FreeHomotopySet

/-- Homotopy equivalences on source and target induce a bijection `[A, X] ≃ [B, Y]` on free
homotopy sets. -/
def HomotopyEquiv.freeHomotopySetCongr (eB : A ≃ₕ B) (eX : X ≃ₕ Y) :
    FreeHomotopySet A X ≃ FreeHomotopySet B Y where
  toFun q := FreeHomotopySet.mapRight eX.toFun (FreeHomotopySet.mapLeft eB.invFun q)
  invFun q := FreeHomotopySet.mapRight eX.invFun (FreeHomotopySet.mapLeft eB.toFun q)
  left_inv q := by
    change (FreeHomotopySet.mapRight eX.invFun ∘ FreeHomotopySet.mapLeft eB.toFun)
        ((FreeHomotopySet.mapRight eX.toFun ∘ FreeHomotopySet.mapLeft eB.invFun) q) = q
    induction q using FreeHomotopySet.ind with
    | h f =>
      simp only [Function.comp_apply, FreeHomotopySet.mapLeft_mk, FreeHomotopySet.mapRight_mk,
        FreeHomotopySet.mk_eq_mk_iff]
      change ((eX.invFun.comp eX.toFun).comp (f.comp (eB.invFun.comp eB.toFun))).Homotopic f
      have hcomp : ((ContinuousMap.id X).comp (f.comp (ContinuousMap.id A))) = f := rfl
      exact hcomp ▸ (eX.left_inv.comp ((Homotopic.refl f).comp eB.left_inv))
  right_inv q := by
    change (FreeHomotopySet.mapRight eX.toFun ∘ FreeHomotopySet.mapLeft eB.invFun)
        ((FreeHomotopySet.mapRight eX.invFun ∘ FreeHomotopySet.mapLeft eB.toFun) q) = q
    induction q using FreeHomotopySet.ind with
    | h g =>
      simp only [Function.comp_apply, FreeHomotopySet.mapLeft_mk, FreeHomotopySet.mapRight_mk,
        FreeHomotopySet.mk_eq_mk_iff]
      change ((eX.toFun.comp eX.invFun).comp (g.comp (eB.toFun.comp eB.invFun))).Homotopic g
      have hcomp : ((ContinuousMap.id Y).comp (g.comp (ContinuousMap.id B))) = g := rfl
      exact hcomp ▸ (eX.right_inv.comp ((Homotopic.refl g).comp eB.right_inv))

/-- Explicit evaluation of `ContinuousMap.HomotopyEquiv.freeHomotopySetCongr` on a class. -/
@[simp, grind =]
theorem HomotopyEquiv.freeHomotopySetCongr_mk (eB : A ≃ₕ B) (eX : X ≃ₕ Y) (f : C(A, X)) :
    eB.freeHomotopySetCongr eX (FreeHomotopySet.mk f) =
      FreeHomotopySet.mk (eX.toFun.comp (f.comp eB.invFun)) :=
  rfl

/-- Explicit evaluation of `(eB.freeHomotopySetCongr eX).symm` on a class. -/
@[simp, grind =]
theorem HomotopyEquiv.freeHomotopySetCongr_symm_mk (eB : A ≃ₕ B) (eX : X ≃ₕ Y) (g : C(B, Y)) :
    (eB.freeHomotopySetCongr eX).symm (FreeHomotopySet.mk g) =
      FreeHomotopySet.mk (eX.invFun.comp (g.comp eB.toFun)) :=
  rfl

end FreeHomotopy

end ContinuousMap

namespace HomotopyGroup

section FreeSphere

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}

/-- The basepoint-forgetting map `π_ n X x₀ → [Sⁿ, X]` (`n ≥ 1`) sending the pointed homotopy class
of a generalized loop `p` to the free homotopy class of its descended sphere map
`GenLoop.toSphere p`. -/
noncomputable def toFreeSphere :
    π_ n X x₀ →
      ContinuousMap.FreeHomotopySet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) X :=
  Quotient.lift (fun p : Ω^ (Fin n) X x₀ ↦ ContinuousMap.FreeHomotopySet.mk (GenLoop.toSphere p))
    fun _ _ h ↦ ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.2
      (GenLoop.homotopic_iff_toSphere.1 h).homotopic

/-- Explicit definitional unfolding of `HomotopyGroup.toFreeSphere`. -/
theorem toFreeSphere_def :
    toFreeSphere (n := n) (X := X) (x₀ := x₀) =
      Quotient.lift
        (fun p : Ω^ (Fin n) X x₀ ↦ ContinuousMap.FreeHomotopySet.mk (GenLoop.toSphere p))
        fun _ _ h ↦ ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.2
          (GenLoop.homotopic_iff_toSphere.1 h).homotopic :=
  rfl

/-- Evaluation of `HomotopyGroup.toFreeSphere` on the class of a generalized loop. -/
@[simp, grind =]
theorem toFreeSphere_mk (p : Ω^ (Fin n) X x₀) :
    toFreeSphere (⟦p⟧ : π_ n X x₀) = ContinuousMap.FreeHomotopySet.mk (GenLoop.toSphere p) :=
  rfl

/-- `HomotopyGroup.toFreeSphere` sends the identity element `1 : π_ n X x₀` (`n ≥ 1`) to the free
homotopy class of the constant map at `x₀`. -/
@[simp, grind =]
theorem toFreeSphere_one :
    toFreeSphere (1 : π_ n X x₀) =
      ContinuousMap.FreeHomotopySet.mk (ContinuousMap.const _ x₀) := by
  rw [HomotopyGroup.one_def, toFreeSphere_mk, GenLoop.toSphere_const]

/-- `HomotopyGroup.toFreeSphere` is invariant under the monodromy action of
`FundamentalGroup X x₀`. -/
@[simp, grind =]
theorem toFreeSphere_smul (γ : FundamentalGroup X x₀) (a : π_ n X x₀) :
    toFreeSphere (γ • a) = toFreeSphere a := by
  obtain ⟨q⟩ := γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hp : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk p) : FundamentalGroup X x₀) • a =
      TauCeti.homotopyGroupTransport p a :=
    TauCeti.fundamentalGroup_smul_mk p a
  rw [hp]
  induction a using Quotient.inductionOn with
  | h f =>
    rw [TauCeti.homotopyGroupTransport_mk, toFreeSphere_mk, toFreeSphere_mk,
      ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
    exact (TauCeti.GenLoop.collarHomotopyAlong p f).homotopic_toSphere.symm

/-- Naturality of `HomotopyGroup.toFreeSphere` under based continuous maps. -/
theorem toFreeSphere_map {y₀ : Y} (F : C(X, Y)) (hF : F x₀ = y₀) (a : π_ n X x₀) :
    toFreeSphere (HomotopyGroup.map F hF a) =
      ContinuousMap.FreeHomotopySet.mapRight F (toFreeSphere a) := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [HomotopyGroup.map_mk, toFreeSphere_mk, toFreeSphere_mk,
      ContinuousMap.FreeHomotopySet.mapRight_mk, GenLoop.toSphere_map]

/-- For `n ≥ 1`, the fibers of `HomotopyGroup.toFreeSphere` are precisely the orbits of the
`FundamentalGroup X x₀` monodromy action on `π_ n X x₀`. -/
theorem toFreeSphere_eq_iff_mem_orbit {a b : π_ n X x₀} :
    toFreeSphere a = toFreeSphere b ↔ b ∈ MulAction.orbit (FundamentalGroup X x₀) a := by
  induction a using Quotient.inductionOn with
  | h f₁ =>
    induction b using Quotient.inductionOn with
    | h f₂ =>
      rw [toFreeSphere_mk, toFreeSphere_mk, ContinuousMap.FreeHomotopySet.mk_eq_mk_iff,
        TauCeti.homotopyGroup_mem_orbit_iff_exists_homotopyAlong rfl rfl]
      constructor
      · rintro ⟨H⟩
        let γ : Path x₀ x₀ :=
          { toFun := fun t ↦ H (t, TauCeti.sphereNorthPole n)
            continuous_toFun := by fun_prop
            source' := (H.apply_zero _).trans (GenLoop.toSphere_sphereNorthPole f₁)
            target' := (H.apply_one _).trans (GenLoop.toSphere_sphereNorthPole f₂) }
        refine ⟨γ, ⟨{
          toContinuousMap :=
            H.toContinuousMap.comp ((ContinuousMap.id I).prodMap (TauCeti.cubeToSphere n))
          map_zero_left := fun z ↦
            (H.apply_zero (TauCeti.cubeToSphere n z)).trans (GenLoop.toSphere_cubeToSphere f₁ z)
          map_one_left := fun z ↦
            (H.apply_one (TauCeti.cubeToSphere n z)).trans (GenLoop.toSphere_cubeToSphere f₂ z)
          map_boundary := fun t z hz ↦
            congrArg (fun s ↦ H (t, s)) (TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 hz) }⟩⟩
      · rintro ⟨γ, ⟨K⟩⟩
        exact K.homotopic_toSphere

/-- On a path-connected space `X` (`n ≥ 1`), the basepoint-forgetting map
`HomotopyGroup.toFreeSphere : π_ n X x₀ → [Sⁿ, X]` is surjective. -/
theorem surjective_toFreeSphere [PathConnectedSpace X] (x₀ : X) :
    Function.Surjective (toFreeSphere (n := n) (X := X) (x₀ := x₀)) := by
  intro q
  induction q using ContinuousMap.FreeHomotopySet.ind with
  | h g =>
    let f₀ : Ω^ (Fin n) X (g (TauCeti.sphereNorthPole n)) :=
      (GenLoop.sphereEquiv n X (g (TauCeti.sphereNorthPole n))).symm ⟨g, rfl⟩
    have hf₀ : GenLoop.toSphere f₀ = g :=
      (GenLoop.coe_sphereEquiv_apply f₀).symm.trans
        (congrArg Subtype.val ((GenLoop.sphereEquiv n X _).apply_symm_apply ⟨g, rfl⟩))
    let γ := PathConnectedSpace.somePath (g (TauCeti.sphereNorthPole n)) x₀
    refine ⟨⟦TauCeti.GenLoop.transport γ f₀⟧, ?_⟩
    rw [toFreeSphere_mk, ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
    have hcol :
        (GenLoop.toSphere (TauCeti.GenLoop.transport γ f₀)).Homotopic (GenLoop.toSphere f₀) :=
      (TauCeti.GenLoop.collarHomotopyAlong γ f₀).homotopic_toSphere.symm
    rwa [hf₀] at hcol

/-- For `n ≥ 1`, `HomotopyGroup.toFreeSphere` at `x₀` is injective if and only if `X` is `n`-simple
at `x₀`. -/
theorem injective_toFreeSphere_iff_isNSimpleAt :
    Function.Injective (toFreeSphere (n := n) (X := X) (x₀ := x₀)) ↔
      TopologicalSpace.IsNSimpleAt n X x₀ := by
  rw [TopologicalSpace.isNSimpleAt_iff]
  constructor
  · intro hinj γ a
    exact hinj (toFreeSphere_smul γ a)
  · intro hsimple a b hab
    obtain ⟨γ, rfl⟩ := toFreeSphere_eq_iff_mem_orbit.1 hab
    exact (hsimple γ a).symm

/-- On a path-connected space `X` (`n ≥ 1`), `HomotopyGroup.toFreeSphere` at `x₀` is bijective if
and only if `X` is `n`-simple at `x₀`. -/
theorem bijective_toFreeSphere_iff_isNSimpleAt [PathConnectedSpace X] :
    Function.Bijective (toFreeSphere (n := n) (X := X) (x₀ := x₀)) ↔
      TopologicalSpace.IsNSimpleAt n X x₀ :=
  ⟨fun h ↦ injective_toFreeSphere_iff_isNSimpleAt.1 h.1,
    fun h ↦ ⟨injective_toFreeSphere_iff_isNSimpleAt.2 h, surjective_toFreeSphere x₀⟩⟩

end FreeSphere

end HomotopyGroup

namespace TopologicalSpace.IsNSimpleAt

section FreeSphereEquiv

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}

/-- Canonical bijection `π_ n X x₀ ≃ [Sⁿ, X]` on a path-connected space `X` (`n ≥ 1`) that is
`n`-simple at `x₀`. -/
noncomputable def freeSphereEquiv (hX : TopologicalSpace.IsNSimpleAt n X x₀) :
    π_ n X x₀ ≃
      ContinuousMap.FreeHomotopySet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) X :=
  Equiv.ofBijective HomotopyGroup.toFreeSphere
    (HomotopyGroup.bijective_toFreeSphere_iff_isNSimpleAt.2 hX)

/-- Explicit definitional unfolding of `TopologicalSpace.IsNSimpleAt.freeSphereEquiv`. -/
theorem freeSphereEquiv_def (hX : TopologicalSpace.IsNSimpleAt n X x₀) :
    hX.freeSphereEquiv =
      Equiv.ofBijective HomotopyGroup.toFreeSphere
        (HomotopyGroup.bijective_toFreeSphere_iff_isNSimpleAt.2 hX) :=
  rfl

/-- Forward evaluation of `TopologicalSpace.IsNSimpleAt.freeSphereEquiv`. -/
@[simp, grind =]
theorem freeSphereEquiv_apply (hX : TopologicalSpace.IsNSimpleAt n X x₀) (a : π_ n X x₀) :
    hX.freeSphereEquiv a = HomotopyGroup.toFreeSphere a :=
  rfl

/-- Right-inverse law for `TopologicalSpace.IsNSimpleAt.freeSphereEquiv.symm`. -/
@[simp, grind =]
theorem toFreeSphere_freeSphereEquiv_symm (hX : TopologicalSpace.IsNSimpleAt n X x₀)
    (q : ContinuousMap.FreeHomotopySet (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) X) :
    HomotopyGroup.toFreeSphere (hX.freeSphereEquiv.symm q) = q :=
  hX.freeSphereEquiv.apply_symm_apply q

end FreeSphereEquiv

end TopologicalSpace.IsNSimpleAt

/-! ### H-Space Simplicity, Topological Groups, and Separation Witnesses -/

namespace HSpace

section Simplicity

variable {N X : Type*} [TopologicalSpace X] [HSpace X]

/-- Every topological H-space `X` is `N`-simple at its homotopy neutral element `HSpace.e` for
every finite index type `N`. -/
theorem isSimpleAt_e [Fintype N] : TopologicalSpace.IsSimpleAt N X HSpace.e := by
  rw [TopologicalSpace.isSimpleAt_iff_forall_loop_homotopyGroupTransport_eq_id]
  intro p
  funext a
  induction a using Quotient.inductionOn with
  | h f =>
    let e : X := HSpace.e
    let ef : Ω^ N X e :=
      ⟨HSpace.hmul.comp ((ContinuousMap.const _ e).prodMk f.val),
        fun z hz ↦ by
          change HSpace.hmul (e, f z) = e
          rw [GenLoop.boundary f z hz, HSpace.hmul_e_e]⟩
    let H_left : ContinuousMap.HomotopyRel ef.val f.val (Cube.boundary N) :=
      (HSpace.eHmul.precomp f.val).mono fun z hz ↦ by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using GenLoop.boundary f z hz
    let pe : Path e e :=
      { toContinuousMap :=
          (HSpace.hmul.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X e))).comp
            p.toContinuousMap
        source' := by
          change HSpace.hmul (p 0, e) = e
          rw [p.source, HSpace.hmul_e_e]
        target' := by
          change HSpace.hmul (p 1, e) = e
          rw [p.target, HSpace.hmul_e_e] }
    let K : TauCeti.GenLoop.HomotopyAlong pe ef ef :=
      { toContinuousMap := ⟨fun tz ↦ HSpace.hmul (p tz.1, f tz.2), by fun_prop⟩
        map_zero_left := fun z ↦ by
          change HSpace.hmul (p 0, f z) = HSpace.hmul (e, f z)
          rw [p.source]
        map_one_left := fun z ↦ by
          change HSpace.hmul (p 1, f z) = HSpace.hmul (e, f z)
          rw [p.target]
        map_boundary := fun t z hz ↦ by
          change HSpace.hmul (p t, f z) = HSpace.hmul (p t, e)
          rw [GenLoop.boundary f z hz] }
    let H_loop : ContinuousMap.HomotopyRel pe.toContinuousMap p.toContinuousMap ({0, 1} : Set I) :=
      ((HSpace.hmulE.precomp p.toContinuousMap).mono fun t ht ↦ by
        rcases ht with rfl | rfl <;> simp).cast rfl (ContinuousMap.id_comp p.toContinuousMap)
    have hpe : pe.Homotopic p := ⟨H_loop⟩
    let γ : Path e e := (Path.refl e).trans (pe.trans (Path.refl e))
    have hγ : γ.Homotopic p :=
      (Path.Homotopic.refl_trans _).trans ((Path.Homotopic.trans_refl pe).trans hpe)
    have hAlong : Nonempty (TauCeti.GenLoop.HomotopyAlong γ f f) :=
      ⟨(TauCeti.GenLoop.HomotopyAlong.ofHomotopyRel H_left.symm).trans
        (K.trans (TauCeti.GenLoop.HomotopyAlong.ofHomotopyRel H_left))⟩
    have htrans : TauCeti.homotopyGroupTransport p (⟦f⟧ : HomotopyGroup N X e) = ⟦f⟧ := by
      rw [TauCeti.homotopyGroupTransport_congr hγ.symm, TauCeti.homotopyGroupTransport_mk]
      exact Quotient.sound hAlong.some.homotopic_transport.symm
    exact htrans

/-- Every topological H-space `X` is `n`-simple at `HSpace.e` for every `n : ℕ`. -/
theorem isNSimpleAt_e (n : ℕ) : TopologicalSpace.IsNSimpleAt n X HSpace.e :=
  isSimpleAt_e

/-- Every path-connected topological H-space `X` is `n`-simple for every `n : ℕ`. -/
theorem isNSimple [PathConnectedSpace X] (n : ℕ) : TopologicalSpace.IsNSimple n X :=
  (TopologicalSpace.isNSimple_iff_isNSimpleAt (HSpace.e : X)).2 (isNSimpleAt_e n)

/-- Every path-connected topological H-space `X` is homotopy-simple. -/
theorem isHomotopySimple [PathConnectedSpace X] : TopologicalSpace.IsHomotopySimple X :=
  fun n ↦ isNSimple n

end Simplicity

end HSpace

namespace IsTopologicalGroup

section Simplicity

variable {N G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Every topological group `G` (without any connectivity assumption) is `N`-simple at every
point `g : G` for every finite index type `N`. -/
@[to_additive /-- Every topological additive group `G` (without any connectivity assumption) is
`N`-simple at every point `g : G` for every finite index type `N`. -/]
theorem isSimpleAt [Fintype N] (g : G) : TopologicalSpace.IsSimpleAt N G g := by
  have h1 : TopologicalSpace.IsSimpleAt N G 1 := HSpace.isSimpleAt_e (X := G)
  have hg : Homeomorph.mulLeft g 1 = g := mul_one g
  exact hg ▸ ((Homeomorph.mulLeft g).isSimpleAt_iff (N := N) 1).1 h1

/-- Every topological group `G` is homotopy-simple across all path components and dimensions. -/
@[to_additive /-- Every topological additive group `G` is homotopy-simple across all path
components and dimensions. -/]
theorem isHomotopySimple : TopologicalSpace.IsHomotopySimple G :=
  fun _ g ↦ isSimpleAt g

end Simplicity

end IsTopologicalGroup

/-! ### `[Nontrivial]` Separation Witnesses -/

namespace TopologicalSpace

/-- The torus `Circle × Circle` is not simply connected because its fundamental group contains
`π₁(Circle, 1) ≅ ℤ` as a nontrivial factor. -/
theorem not_simplyConnectedSpace_circle_prod_circle :
    ¬ SimplyConnectedSpace (Circle × Circle) := by
  intro _
  have hsub : Subsingleton (π_ 1 (Circle × Circle) (1, 1)) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  have hsub_prod : Subsingleton (π_ 1 Circle 1 × π_ 1 Circle 1) :=
    (HomotopyGroup.prodEquiv (N := Fin 1) (1 : Circle) 1).symm.subsingleton
  have hsub_circle : Subsingleton (π_ 1 Circle 1) :=
    ⟨fun a b ↦ congrArg Prod.fst (@Subsingleton.elim _ hsub_prod (a, a) (b, b))⟩
  have _ : Subsingleton (FundamentalGroup Circle 1) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton
  have _ : Nontrivial (FundamentalGroup Circle 1) := Circle.nontrivial_fundamentalGroup 1
  exact false_of_nontrivial_of_subsingleton (FundamentalGroup Circle 1)

/-- The torus `Circle × Circle` is homotopy-simple as a topological group. -/
theorem isHomotopySimple_circle_prod_circle :
    IsHomotopySimple (Circle × Circle) :=
  IsTopologicalGroup.isHomotopySimple

/-- `[Nontrivial]` separation witness: `Circle × Circle` is path-connected and homotopy-simple, yet
not simply connected (`IsHomotopySimple` is strictly weaker than `SimplyConnectedSpace`). -/
theorem isHomotopySimple_and_not_simplyConnectedSpace_circle_prod_circle :
    Nontrivial (Circle × Circle) ∧ PathConnectedSpace (Circle × Circle) ∧
      IsHomotopySimple (Circle × Circle) ∧ ¬ SimplyConnectedSpace (Circle × Circle) :=
  ⟨⟨(1, 1), (-1, 1), fun h ↦ Circle.neg_ne_self 1 (congrArg Prod.fst h).symm⟩, inferInstance,
    isHomotopySimple_circle_prod_circle, not_simplyConnectedSpace_circle_prod_circle⟩

end TopologicalSpace

namespace TauCeti

/-- The figure-eight wedge sum `⋁_{i : Fin 2} Circle` is `[Nontrivial]`. -/
theorem nontrivial_wedgeSum_circle_fin_two :
    Nontrivial (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) := by
  refine ⟨WedgeSum.incl _ 0 (-1), WedgeSum.base _, ?_⟩
  rw [Ne, WedgeSum.incl_eq_base_iff]
  exact Circle.neg_ne_self 1

/-- The figure-eight wedge sum `S¹ ∨ S¹` is not `1`-simple at its wedge basepoint because its
fundamental group `FreeGroup (Fin 2)` is non-commutative on its two free generators. -/
theorem not_isNSimpleAt_one_wedgeSum_circle_fin_two :
    ¬ TopologicalSpace.IsNSimpleAt 1 (WedgeSum fun _ : Fin 2 ↦ (1 : Circle))
      (WedgeSum.base _) := by
  rw [TopologicalSpace.isNSimpleAt_one_iff_mul_comm]
  intro hcomm
  let e := WedgeSum.circleFundamentalGroupMulEquiv (Fin 2)
  have hfg : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 =
      FreeGroup.of 1 * FreeGroup.of 0 := by
    have h01 := congrArg e (hcomm (e.symm (FreeGroup.of 0)) (e.symm (FreeGroup.of 1)))
    simpa only [map_mul, MulEquiv.apply_symm_apply] using h01
  let φ : Fin 2 → Equiv.Perm (Fin 3) :=
    fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hlift := congrArg (fun w ↦ (FreeGroup.lift φ w : Equiv.Perm (Fin 3)) 0) hfg
  simp only [map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, φ] at hlift
  revert hlift
  decide

/-- The figure-eight wedge sum `S¹ ∨ S¹` is not `1`-simple. -/
theorem not_isNSimple_one_wedgeSum_circle_fin_two :
    ¬ TopologicalSpace.IsNSimple 1 (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) :=
  fun h ↦ not_isNSimpleAt_one_wedgeSum_circle_fin_two (h (WedgeSum.base _))

/-- The figure-eight wedge sum `S¹ ∨ S¹` is not homotopy-simple. -/
theorem not_isHomotopySimple_wedgeSum_circle_fin_two :
    ¬ TopologicalSpace.IsHomotopySimple (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) :=
  fun h ↦ not_isNSimple_one_wedgeSum_circle_fin_two (h 1)

/-- `[Nontrivial]` negative witness: the figure-eight wedge sum `S¹ ∨ S¹` is nontrivial and
path-connected, yet is neither homotopy-simple nor admits any `HSpace` structure. -/
theorem not_isHomotopySimple_and_isEmpty_hSpace_wedgeSum_circle_fin_two :
    Nontrivial (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      PathConnectedSpace (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      ¬ TopologicalSpace.IsHomotopySimple (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      IsEmpty (HSpace (WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) :=
  ⟨nontrivial_wedgeSum_circle_fin_two, inferInstance,
    not_isHomotopySimple_wedgeSum_circle_fin_two,
    ⟨fun hH ↦ not_isHomotopySimple_wedgeSum_circle_fin_two
      (@HSpace.isHomotopySimple _ _ hH inferInstance)⟩⟩

end TauCeti
