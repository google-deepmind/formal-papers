module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Data.ZMod.Defs
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.Topology.CWComplex.Classical.CWType
public import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW

import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.AlgebraicTopology.DoldKan.HomotopyGroups
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.SingularSet
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationEquiv

/-!
# Functorial Dold--Kan Topological Eilenberg--Mac Lane Spaces

Functorial geometric realization `|Γ(A[m])|` of Eilenberg--Mac Lane spaces `K(G, m)` for
commutative groups `G` and degrees `m ≥ 1`, carrying a canonical continuous pointed action of
`MulAut G` compatible with the natural identification `πₘ(K(G, m)) ≃* G`.

## Main declarations

* `AlgebraicTopology.EilenbergMacLane.doldKanChain`,
  `AlgebraicTopology.EilenbergMacLane.doldKanSSet`,
  `AlgebraicTopology.EilenbergMacLane.instKanComplexDoldKanSSet`: the single-degree chain complex
  `(Additive G)[m]` and its Dold--Kan Kan complex `Γ((Additive G)[m])`.
* `AlgebraicTopology.EilenbergMacLane.doldKanSpace`,
  `AlgebraicTopology.EilenbergMacLane.doldKanBasepoint`: the topological realization
  `|Γ((Additive G)[m])|` with `TopologicalSpace`, `T2Space`, `TauCeti.CWType`, and basepoint.
* `AlgebraicTopology.EilenbergMacLane.doldKanMap`,
  `AlgebraicTopology.EilenbergMacLane.doldKanSpaceMap`: functoriality in group homomorphisms
  `φ : G →* H`, preserving basepoint, identity, and composition.
* `AlgebraicTopology.EilenbergMacLane.instMulActionMulAutDoldKanSpace`,
  `AlgebraicTopology.EilenbergMacLane.instContinuousConstSMulMulAutDoldKanSpace`,
  `AlgebraicTopology.EilenbergMacLane.doldKanBasepoint_mem_fixedPoints`: continuous pointed
  `MulAut G`-action on `doldKanSpace G m`.
* `AlgebraicTopology.EilenbergMacLane.doldKanPiMulEquiv`,
  `AlgebraicTopology.EilenbergMacLane.isEilenbergMacLaneSpace_doldKanSpace`,
  `AlgebraicTopology.EilenbergMacLane.doldKanPiMulEquiv_map`,
  `AlgebraicTopology.EilenbergMacLane.doldKanPiMulEquiv_smul`: verification of the
  `K(G, m)` homotopy-group profile and naturality under group homomorphisms and `MulAut G`.
* `AlgebraicTopology.EilenbergMacLane.doldKanSpace_int_two_witness`,
  `AlgebraicTopology.EilenbergMacLane.doldKanSpace_zmod_two_one_witness`: non-degenerate
  witnesses on `K(ℤ, 2)` and `K(ZMod 2, 1)`.
-/

public section

open CategoryTheory Opposite
open scoped Topology Simplicial Topology.Homotopy

universe u

namespace AlgebraicTopology.EilenbergMacLane

/-! ### 1. Dold--Kan simplicial and topological Eilenberg--Mac Lane spaces -/

/-- The `ℕ`-indexed chain complex of `ℤ`-modules concentrated in degree `m` with value
`Additive G`. -/
@[expose]
noncomputable def doldKanChain (G : Type u) [CommGroup G] (m : ℕ) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (HomologicalComplex.single (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).obj
    (ModuleCat.of ℤ (Additive G))

theorem doldKanChain_def (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanChain G m =
      (HomologicalComplex.single (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).obj
        (ModuleCat.of ℤ (Additive G)) := rfl

/-- The underlying simplicial set of the Dold--Kan simplicial abelian group `Γ((Additive G)[m])`.
-/
@[expose]
noncomputable def doldKanSSet (G : Type u) [CommGroup G] (m : ℕ) : SSet.{u} :=
  Idempotents.DoldKan.Γ.obj (doldKanChain G m) ⋙ forget (ModuleCat.{u} ℤ)

theorem doldKanSSet_def (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanSSet G m =
      Idempotents.DoldKan.Γ.obj (doldKanChain G m) ⋙ forget (ModuleCat.{u} ℤ) := rfl

/-- Every Dold--Kan simplicial set `doldKanSSet G m` is a Kan complex because it is the
underlying simplicial set of a simplicial abelian group. -/
noncomputable instance instKanComplexDoldKanSSet (G : Type u) [CommGroup G] (m : ℕ) :
    SSet.KanComplex (doldKanSSet G m) := by
  let _ : ∀ n, AddGroup ((doldKanSSet G m).obj n) := fun n ↦
    inferInstanceAs (AddGroup ((Idempotents.DoldKan.Γ.obj (doldKanChain G m)).obj n))
  exact SSet.kanComplex_of_addGroup fun _ _ f x y ↦
    map_add (((Idempotents.DoldKan.Γ.obj (doldKanChain G m)).map f).hom) x y

/-- Topological Dold--Kan model of the Eilenberg--Mac Lane space `K(G, m)` defined as the
geometric realization `|doldKanSSet G m|`. Kept as an irreducible `def` so instances keyed on
`doldKanSpace` are non-orphan. -/
noncomputable def doldKanSpace (G : Type u) [CommGroup G] (m : ℕ) : Type u :=
  |(doldKanSSet G m)|

noncomputable instance instTopologicalSpaceDoldKanSpace (G : Type u) [CommGroup G] (m : ℕ) :
    TopologicalSpace (doldKanSpace G m) :=
  inferInstanceAs (TopologicalSpace |(doldKanSSet G m)|)

instance instT2SpaceDoldKanSpace (G : Type u) [CommGroup G] (m : ℕ) :
    T2Space (doldKanSpace G m) :=
  inferInstanceAs (T2Space |(doldKanSSet G m)|)

instance instCWTypeDoldKanSpace (G : Type u) [CommGroup G] (m : ℕ) :
    TauCeti.CWType (doldKanSpace G m) :=
  inferInstanceAs (TauCeti.CWType |(doldKanSSet G m)|)

/-- Canonical homeomorphism identifying `doldKanSpace G m` with `|doldKanSSet G m|`. -/
noncomputable def doldKanSpaceHomeomorph (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanSpace G m ≃ₜ |(doldKanSSet G m)| :=
  Homeomorph.refl _

/-- Canonical `0`-simplex `0` of `doldKanSSet G m`. -/
@[expose]
noncomputable def doldKanZeroSimplex (G : Type u) [CommGroup G] (m : ℕ) :
    (doldKanSSet G m) _⦋0⦌ :=
  (0 : (Idempotents.DoldKan.Γ.obj (doldKanChain G m)) _⦋0⦌)

/-- Canonical basepoint of `doldKanSpace G m`, given by the realization of the zero
`0`-simplex of `Γ((Additive G)[m])`. -/
noncomputable def doldKanBasepoint (G : Type u) [CommGroup G] (m : ℕ) : doldKanSpace G m :=
  SSet.toTopPoint (doldKanZeroSimplex G m)

noncomputable instance instInhabitedDoldKanSpace (G : Type u) [CommGroup G] (m : ℕ) :
    Inhabited (doldKanSpace G m) :=
  ⟨doldKanBasepoint G m⟩

/-! ### 2. Functoriality in group homomorphisms and `MulAut G` action -/

/-- Chain map on single-degree complexes `(Additive G)[m] ⟶ (Additive H)[m]` induced by a group
homomorphism `φ : G →* H`. -/
@[expose]
noncomputable def doldKanChainMap {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) : doldKanChain G m ⟶ doldKanChain H m :=
  (HomologicalComplex.single (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map
    (ModuleCat.ofHom (MonoidHom.toAdditive φ).toIntLinearMap)

theorem doldKanChainMap_id (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanChainMap (MonoidHom.id G) m = 𝟙 (doldKanChain G m) := by
  have hid : ModuleCat.ofHom (MonoidHom.toAdditive (MonoidHom.id G)).toIntLinearMap =
      𝟙 (ModuleCat.of ℤ (Additive G)) :=
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  exact (congrArg
    ((HomologicalComplex.single (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map) hid).trans
    ((HomologicalComplex.single (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map_id _)

theorem doldKanChainMap_comp {G H K : Type u} [CommGroup G] [CommGroup H] [CommGroup K]
    (ψ : H →* K) (φ : G →* H) (m : ℕ) :
    doldKanChainMap (ψ.comp φ) m = doldKanChainMap φ m ≫ doldKanChainMap ψ m := by
  have hcomp : ModuleCat.ofHom (MonoidHom.toAdditive (ψ.comp φ)).toIntLinearMap =
      ModuleCat.ofHom (MonoidHom.toAdditive φ).toIntLinearMap ≫
        ModuleCat.ofHom (MonoidHom.toAdditive ψ).toIntLinearMap :=
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  change (HomologicalComplex.single (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map _ = _
  rw [hcomp, Functor.map_comp]
  rfl

/-- Simplicial map `doldKanSSet G m ⟶ doldKanSSet H m` induced by a group homomorphism
`φ : G →* H`. -/
@[expose]
noncomputable def doldKanSSetMap {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) : doldKanSSet G m ⟶ doldKanSSet H m :=
  Functor.whiskerRight (Idempotents.DoldKan.Γ.map (doldKanChainMap φ m))
    (forget (ModuleCat.{u} ℤ))

theorem doldKanSSetMap_id (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanSSetMap (MonoidHom.id G) m = 𝟙 (doldKanSSet G m) := by
  unfold doldKanSSetMap
  rw [doldKanChainMap_id, Idempotents.DoldKan.Γ.map_id, Functor.whiskerRight_id']
  rfl

theorem doldKanSSetMap_comp {G H K : Type u} [CommGroup G] [CommGroup H] [CommGroup K]
    (ψ : H →* K) (φ : G →* H) (m : ℕ) :
    doldKanSSetMap (ψ.comp φ) m = doldKanSSetMap φ m ≫ doldKanSSetMap ψ m := by
  unfold doldKanSSetMap
  rw [doldKanChainMap_comp, Idempotents.DoldKan.Γ.map_comp, Functor.whiskerRight_comp]
  rfl

lemma doldKanSSetMap_app_zero {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) :
    (doldKanSSetMap φ m).app (op ⦋0⦌) (doldKanZeroSimplex G m) =
      doldKanZeroSimplex H m :=
  map_zero ((Idempotents.DoldKan.Γ.map (doldKanChainMap φ m)).app (op ⦋0⦌)).hom

/-- Continuous map `doldKanSpace G m → doldKanSpace H m` induced functorially by a group
homomorphism `φ : G →* H`. -/
noncomputable def doldKanMap {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) : C(doldKanSpace G m, doldKanSpace H m) :=
  (SSet.toTop.map (doldKanSSetMap φ m)).hom

/-- Alias for `doldKanMap`. -/
noncomputable abbrev doldKanSpaceMap {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) : C(doldKanSpace G m, doldKanSpace H m) :=
  doldKanMap φ m

@[simp]
theorem doldKanMap_basepoint {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) :
    doldKanMap φ m (doldKanBasepoint G m) = doldKanBasepoint H m := by
  change SSet.toTop.map (doldKanSSetMap φ m)
    (SSet.toTopPoint (doldKanZeroSimplex G m)) = SSet.toTopPoint (doldKanZeroSimplex H m)
  rw [SSet.toTop_map_toTopPoint, doldKanSSetMap_app_zero]

theorem doldKanSpaceMap_basepoint {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) :
    doldKanSpaceMap φ m (doldKanBasepoint G m) = doldKanBasepoint H m :=
  doldKanMap_basepoint φ m

theorem doldKanMap_id (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanMap (MonoidHom.id G) m = ContinuousMap.id _ := by
  ext x
  change SSet.toTop.map (doldKanSSetMap (MonoidHom.id G) m) x = x
  rw [doldKanSSetMap_id, SSet.toTop.map_id]
  rfl

theorem doldKanSpaceMap_id (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanSpaceMap (MonoidHom.id G) m = ContinuousMap.id _ :=
  doldKanMap_id G m

@[simp]
theorem doldKanMap_id_apply (G : Type u) [CommGroup G] (m : ℕ) (x : doldKanSpace G m) :
    doldKanMap (MonoidHom.id G) m x = x := by
  rw [doldKanMap_id, ContinuousMap.id_apply]

theorem doldKanMap_comp {G H K : Type u} [CommGroup G] [CommGroup H] [CommGroup K]
    (ψ : H →* K) (φ : G →* H) (m : ℕ) :
    doldKanMap (ψ.comp φ) m = (doldKanMap ψ m).comp (doldKanMap φ m) := by
  ext x
  change SSet.toTop.map (doldKanSSetMap (ψ.comp φ) m) x =
    SSet.toTop.map (doldKanSSetMap ψ m) (SSet.toTop.map (doldKanSSetMap φ m) x)
  rw [doldKanSSetMap_comp, SSet.toTop.map_comp]
  rfl

theorem doldKanSpaceMap_comp {G H K : Type u} [CommGroup G] [CommGroup H] [CommGroup K]
    (ψ : H →* K) (φ : G →* H) (m : ℕ) :
    doldKanSpaceMap (ψ.comp φ) m = (doldKanSpaceMap ψ m).comp (doldKanSpaceMap φ m) :=
  doldKanMap_comp ψ φ m

@[simp]
theorem doldKanMap_comp_apply {G H K : Type u} [CommGroup G] [CommGroup H] [CommGroup K]
    (ψ : H →* K) (φ : G →* H) (m : ℕ) (x : doldKanSpace G m) :
    doldKanMap (ψ.comp φ) m x = doldKanMap ψ m (doldKanMap φ m x) := by
  rw [doldKanMap_comp, ContinuousMap.comp_apply]

/-- Canonical group-automorphism action of `MulAut G` on `doldKanSpace G m` via `doldKanMap`. -/
noncomputable instance instMulActionMulAutDoldKanSpace (G : Type u) [CommGroup G] (m : ℕ) :
    MulAction (MulAut G) (doldKanSpace G m) where
  smul α x := doldKanMap α.toMonoidHom m x
  one_smul x := by
    change doldKanMap (1 : MulAut G).toMonoidHom m x = x
    rw [show (1 : MulAut G).toMonoidHom = MonoidHom.id G from rfl, doldKanMap_id_apply]
  mul_smul α β x := by
    change doldKanMap (α * β).toMonoidHom m x =
      doldKanMap α.toMonoidHom m (doldKanMap β.toMonoidHom m x)
    rw [show (α * β).toMonoidHom = α.toMonoidHom.comp β.toMonoidHom from rfl,
      doldKanMap_comp_apply]

/-- Every automorphism `α : MulAut G` acts continuously on `doldKanSpace G m`. -/
instance instContinuousConstSMulMulAutDoldKanSpace (G : Type u) [CommGroup G] (m : ℕ) :
    ContinuousConstSMul (MulAut G) (doldKanSpace G m) where
  continuous_const_smul α := (doldKanMap α.toMonoidHom m).continuous

theorem doldKanSmul_def (G : Type u) [CommGroup G] (m : ℕ) (α : MulAut G)
    (x : doldKanSpace G m) :
    α • x = doldKanMap α.toMonoidHom m x := rfl

@[simp]
theorem smul_doldKanBasepoint (G : Type u) [CommGroup G] (m : ℕ) (α : MulAut G) :
    α • doldKanBasepoint G m = doldKanBasepoint G m :=
  doldKanMap_basepoint α.toMonoidHom m

/-- The basepoint `doldKanBasepoint G m` is fixed by the entire `MulAut G` action. -/
theorem doldKanBasepoint_mem_fixedPoints (G : Type u) [CommGroup G] (m : ℕ) :
    doldKanBasepoint G m ∈ MulAction.fixedPoints (MulAut G) (doldKanSpace G m) :=
  fun α ↦ smul_doldKanBasepoint G m α

/-! ### 3. Connectivity and Eilenberg--Mac Lane homotopy-group identification -/

private lemma subsingleton_doldKanSSet_zero (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    Subsingleton ((doldKanSSet G m) _⦋0⦌) := by
  let K := doldKanChain G m
  let ΓK := AlgebraicTopology.DoldKan.Γ₀.obj K
  have hid : 𝟙 (ΓK.obj (op ⦋0⦌)) = 0 := by
    apply (AlgebraicTopology.DoldKan.Γ₀.splitting K).hom_ext'
    intro A
    have hlen : A.1.unop.len = 0 :=
      Nat.eq_zero_of_le_zero (SimplexCategory.len_le_of_epi A.e)
    have hzero : Limits.IsZero ((AlgebraicTopology.DoldKan.Γ₀.splitting K).N A.1.unop.len) := by
      change Limits.IsZero (K.X A.1.unop.len)
      rw [hlen]
      exact HomologicalComplex.isZero_single_obj_X _ m _ 0 (Ne.symm (NeZero.ne m))
    exact hzero.eq_of_src _ _
  refine ⟨fun x y ↦ ?_⟩
  let x' : ΓK.obj (op ⦋0⦌) := x
  let y' : ΓK.obj (op ⦋0⦌) := y
  have hx : x' = 0 :=
    (ModuleCat.id_apply _ x').symm.trans
      (congrArg (fun f : ΓK.obj (op ⦋0⦌) ⟶ ΓK.obj (op ⦋0⦌) ↦ f x') hid)
  have hy : y' = 0 :=
    (ModuleCat.id_apply _ y').symm.trans
      (congrArg (fun f : ΓK.obj (op ⦋0⦌) ⟶ ΓK.obj (op ⦋0⦌) ↦ f y') hid)
  exact hx.trans hy.symm

/-- For `m ≥ 1`, `doldKanSpace G m` is path-connected. -/
instance instPathConnectedSpaceDoldKanSpace (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    PathConnectedSpace (doldKanSpace G m) := by
  have _ : Subsingleton ((doldKanSSet G m) _⦋0⦌) := subsingleton_doldKanSSet_zero G m
  have hπ₀ : Subsingleton (SSet.π₀ (doldKanSSet G m)) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    rw [Subsingleton.elim x y]⟩
  have hZ : Subsingleton (ZerothHomotopy (doldKanSpace G m)) :=
    (SSet.π₀EquivZerothHomotopy (doldKanSSet G m)).symm.injective.subsingleton
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨ZerothHomotopy.mk (doldKanBasepoint G m)⟩, hZ⟩

theorem pathConnectedSpace_doldKanSpace (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    PathConnectedSpace (doldKanSpace G m) :=
  inferInstance

private lemma sSetTopAdj_unit_app_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    (sSetTopAdj.unit.app X).app (op ⦋0⦌) x =
      TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h0 : TopCat.toSSetObj₀Equiv
      ((sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v₀) =
      SSet.toTopPoint v₀ :=
    Subsingleton.elim _ _
  let f : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  have hfx : f.app (op ⦋0⦌) v₀ = x := by
    have : f.app (op ⦋0⦌) v₀ = SSet.yonedaEquiv f := rfl
    rw [this, Equiv.apply_symm_apply]
  have hnat : (sSetTopAdj.unit.app X).app (op ⦋0⦌) (f.app (op ⦋0⦌) v₀) =
      (TopCat.toSSet.map (SSet.toTop.map f)).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v₀) :=
    congrFun (congrArg (fun η ↦ η.app (op ⦋0⦌)) (sSetTopAdj.unit.naturality f)) v₀
  rw [← hfx, hnat, TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app, h0,
    SSet.toTop_map_toTopPoint]

private lemma bijective_π_map_of_eq {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y)
    {x : X _⦋0⦌} {y₁ y₂ : Y _⦋0⦌} (h₁ : f.app (op ⦋0⦌) x = y₁) (hy : y₁ = y₂)
    (hf : Function.Bijective (SSet.KanComplex.π.map (n := n + 1) f h₁)) :
    Function.Bijective (SSet.KanComplex.π.map (n := n + 1) f (h₁.trans hy)) := by
  subst hy
  exact hf

private noncomputable def sSetTopAdjUnitPiMulEquiv (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (n : ℕ) :
    SSet.KanComplex.π (n + 1) K x ≃*
      SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj |K|)
        (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x)) :=
  let ηK : K ⟶ TopCat.toSSet.obj |K| := sSetTopAdj.unit.app K
  have _ : SSet.IsWeakHomotopyEquivalence ηK :=
    SSet.isWeakHomotopyEquivalence_sSetTopAdj_unit K
  have hbij := (SSet.bijective_π_of_isWeakHomotopyEquivalence ηK).2 n x
  have heq : ηK.app (op ⦋0⦌) x = TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x) :=
    sSetTopAdj_unit_app_zero K x
  MulEquiv.ofBijective
    (SSet.KanComplex.π.mapHom ηK heq)
    (by
      have hbij' := bijective_π_map_of_eq ηK rfl heq hbij
      rw [show (⇑(SSet.KanComplex.π.mapHom ηK heq)) = SSet.KanComplex.π.map ηK heq from
        funext fun a ↦ SSet.KanComplex.π.mapHom_apply ηK heq a]
      exact hbij')

private noncomputable def doldKanSSetPiMulEquiv (G : Type u) [CommGroup G] (m n : ℕ) :
    SSet.KanComplex.π (n + 1) (doldKanSSet G m) (doldKanZeroSimplex G m) ≃*
      Multiplicative ((doldKanChain G m).homology (n + 1)) := by
  let K := doldKanChain G m
  let e : Additive (SSet.KanComplex.π (n + 1) (doldKanSSet G m) (doldKanZeroSimplex G m)) ≃+
      K.homology (n + 1) :=
    K.doldKanPiAddEquivHomology n
  exact AddEquiv.toMultiplicativeRight e

private noncomputable def doldKanPiMulEquivSucc (G : Type u) [CommGroup G] (n : ℕ) :
    π_ (n + 1) (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1)) ≃* G := by
  let K := doldKanChain G (n + 1)
  let x₀ : (doldKanSSet G (n + 1)) _⦋0⦌ := doldKanZeroSimplex G (n + 1)
  let p₀ : doldKanSpace G (n + 1) := doldKanBasepoint G (n + 1)
  let e₁ : Additive (SSet.KanComplex.π (n + 1) (doldKanSSet G (n + 1)) x₀) ≃+
      K.homology (n + 1) :=
    K.doldKanPiAddEquivHomology n
  let iso : K.homology (n + 1) ≅ ModuleCat.of ℤ (Additive G) :=
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) (n + 1)
      (ModuleCat.of ℤ (Additive G))
  let e₂ : K.homology (n + 1) ≃+ Additive G :=
    { toFun := iso.hom
      invFun := iso.inv
      left_inv x := by
        change (iso.hom ≫ iso.inv) x = x
        rw [iso.hom_inv_id]
        rfl
      right_inv y := by
        change (iso.inv ≫ iso.hom) y = y
        rw [iso.inv_hom_id]
        rfl
      map_add' := map_add iso.hom.hom }
  let eSSet : SSet.KanComplex.π (n + 1) (doldKanSSet G (n + 1)) x₀ ≃* G :=
    MulEquiv.toAdditive.symm (e₁.trans e₂)
  let eUnit := sSetTopAdjUnitPiMulEquiv (doldKanSSet G (n + 1)) x₀ n
  have hcomm_sing : ∀ a b : SSet.KanComplex.π (n + 1)
      (TopCat.toSSet.obj |(doldKanSSet G (n + 1))|)
      (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x₀)), a * b = b * a := fun a b ↦ by
    let ψ := eUnit.symm.trans eSSet
    apply ψ.injective
    rw [map_mul, map_mul, mul_comm]
  let fTop := TopCat.toSSetPiEquivHomotopyGroup
    (TopCat.of |(doldKanSSet G (n + 1))|) (SSet.toTopPoint x₀) n
  let eTop : SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj |(doldKanSSet G (n + 1))|)
      (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x₀)) ≃*
      π_ (n + 1) (doldKanSpace G (n + 1)) p₀ :=
    { toEquiv := fTop
      map_mul' a b := by
        rw [hcomm_sing a b]
        exact TopCat.toSSetPiEquivHomotopyGroup_mul_reverse b a }
  exact (eTop.symm.trans eUnit.symm).trans eSSet

/-- For every `k ≠ 0` with `k ≠ m`, the `k`-th homotopy group of `doldKanSpace G m` is trivial. -/
theorem subsingleton_homotopyGroup_doldKanSpace (G : Type u) [CommGroup G] (m : ℕ)
    {k : ℕ} (hk0 : k ≠ 0) (hkm : k ≠ m) :
    Subsingleton (π_ k (doldKanSpace G m) (doldKanBasepoint G m)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  let K := doldKanChain G m
  let x₀ : (doldKanSSet G m) _⦋0⦌ := doldKanZeroSimplex G m
  have hzero : Limits.IsZero (K.homology (r + 1)) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) m
      (ModuleCat.of ℤ (Additive G)) (r + 1) hkm
  have hsub_hom : Subsingleton (K.homology (r + 1)) := ⟨fun a b ↦ by
    have ha : a = 0 :=
      (ModuleCat.id_apply _ a).symm.trans
        (congrArg (fun f : K.homology (r + 1) ⟶ K.homology (r + 1) ↦ f a)
          (hzero.eq_of_src (𝟙 _) 0))
    have hb : b = 0 :=
      (ModuleCat.id_apply _ b).symm.trans
        (congrArg (fun f : K.homology (r + 1) ⟶ K.homology (r + 1) ↦ f b)
          (hzero.eq_of_src (𝟙 _) 0))
    exact ha.trans hb.symm⟩
  have hsub_mult : Subsingleton (Multiplicative (K.homology (r + 1))) :=
    Multiplicative.toAdd.subsingleton_congr.2 hsub_hom
  have hsub_sset : Subsingleton (SSet.KanComplex.π (r + 1) (doldKanSSet G m) x₀) :=
    (doldKanSSetPiMulEquiv G m r).toEquiv.subsingleton_congr.2 hsub_mult
  have hsub_sing : Subsingleton (SSet.KanComplex.π (r + 1)
      (TopCat.toSSet.obj |(doldKanSSet G m)|)
      (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x₀))) :=
    (sSetTopAdjUnitPiMulEquiv (doldKanSSet G m) x₀ r).symm.toEquiv.subsingleton_congr.2 hsub_sset
  exact (TopCat.toSSetPiEquivHomotopyGroup (TopCat.of |(doldKanSSet G m)|)
    (SSet.toTopPoint x₀) r).symm.subsingleton_congr.2 hsub_sing

/-- Canonical group isomorphism `πₘ(doldKanSpace G m, doldKanBasepoint G m) ≃* G` for `m ≥ 1`.
-/
noncomputable def doldKanPiMulEquiv (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    π_ m (doldKanSpace G m) (doldKanBasepoint G m) ≃* G :=
  Nat.casesOn m
    (motive := fun k ↦ ∀ [NeZero k], π_ k (doldKanSpace G k) (doldKanBasepoint G k) ≃* G)
    (fun {_} ↦ False.elim (NeZero.ne (0 : ℕ) rfl))
    (fun n {_} ↦ doldKanPiMulEquivSucc G n)

/-- The Dold--Kan realization `doldKanSpace G m` with basepoint `doldKanBasepoint G m` is a
Hausdorff CW-type Eilenberg--Mac Lane space of type `K(G, m)` for every `m ≥ 1`. -/
theorem isEilenbergMacLaneSpace_doldKanSpace (G : Type u) [CommGroup G] (m : ℕ) [NeZero m] :
    TauCeti.IsEilenbergMacLaneSpace G m (doldKanSpace G m) (doldKanBasepoint G m) :=
  TauCeti.isEilenbergMacLaneSpace_iff.2
    ⟨pathConnectedSpace_doldKanSpace G m,
      fun _ hk0 hkm ↦ subsingleton_homotopyGroup_doldKanSpace G m hk0 hkm,
      ⟨doldKanPiMulEquiv G m⟩⟩

private lemma toSSetPiEquivHomotopyGroup_map_of_eq {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : X ⟶ Y) (hxy : f x = y) (n : ℕ)
    (a : SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm x)) :
    TopCat.toSSetPiEquivHomotopyGroup Y y n
        (SSet.KanComplex.π.map (TopCat.toSSet.map f)
          (by rw [TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm, hxy]) a) =
      HomotopyGroup.map f.hom hxy (TopCat.toSSetPiEquivHomotopyGroup X x n a) := by
  subst hxy
  exact TopCat.toSSetPiEquivHomotopyGroup_map f a

/-- Naturality of `doldKanPiMulEquiv`: for every homomorphism `φ : G →* H` and `m ≥ 1`, the map
induced on `πₘ` by `doldKanMap φ m` corresponds to `φ`. -/
theorem doldKanPiMulEquiv_map {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (m : ℕ) [NeZero m]
    (γ : π_ m (doldKanSpace G m) (doldKanBasepoint G m)) :
    doldKanPiMulEquiv H m
        (HomotopyGroup.map (doldKanMap φ m) (doldKanMap_basepoint φ m) γ) =
      φ (doldKanPiMulEquiv G m γ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  let KG := doldKanChain G (n + 1)
  let KH := doldKanChain H (n + 1)
  let xG : (doldKanSSet G (n + 1)) _⦋0⦌ := doldKanZeroSimplex G (n + 1)
  let xH : (doldKanSSet H (n + 1)) _⦋0⦌ := doldKanZeroSimplex H (n + 1)
  let fSSet := doldKanSSetMap φ (n + 1)
  let fTop := SSet.toTop.map fSSet
  let ηG : doldKanSSet G (n + 1) ⟶ TopCat.toSSet.obj |(doldKanSSet G (n + 1))| :=
    sSetTopAdj.unit.app (doldKanSSet G (n + 1))
  let ηH : doldKanSSet H (n + 1) ⟶ TopCat.toSSet.obj |(doldKanSSet H (n + 1))| :=
    sSetTopAdj.unit.app (doldKanSSet H (n + 1))
  have hηG : ηG.app (op ⦋0⦌) xG = TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint xG) :=
    sSetTopAdj_unit_app_zero _ _
  have hηH : ηH.app (op ⦋0⦌) xH = TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint xH) :=
    sSetTopAdj_unit_app_zero _ _
  have hfSingPt : (TopCat.toSSet.map fTop).app (op ⦋0⦌)
      (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint xG)) =
      TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint xH) := by
    rw [TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm]
    exact congrArg TopCat.toSSetObj₀Equiv.symm (doldKanMap_basepoint φ (n + 1))
  let eTopG := TopCat.toSSetPiEquivHomotopyGroup
    (TopCat.of |(doldKanSSet G (n + 1))|) (SSet.toTopPoint xG) n
  let eTopH := TopCat.toSSetPiEquivHomotopyGroup
    (TopCat.of |(doldKanSSet H (n + 1))|) (SSet.toTopPoint xH) n
  let eUnitG := sSetTopAdjUnitPiMulEquiv (doldKanSSet G (n + 1)) xG n
  let eUnitH := sSetTopAdjUnitPiMulEquiv (doldKanSSet H (n + 1)) xH n
  obtain ⟨b, rfl⟩ := eTopG.surjective γ
  obtain ⟨a, ha⟩ := eUnitG.surjective b
  have h_top : eTopH.symm
      (HomotopyGroup.map (doldKanMap φ (n + 1)) (doldKanMap_basepoint φ (n + 1)) (eTopG b)) =
      SSet.KanComplex.π.map (TopCat.toSSet.map fTop) hfSingPt b := by
    apply eTopH.injective
    rw [Equiv.apply_symm_apply]
    exact (toSSetPiEquivHomotopyGroup_map_of_eq fTop (doldKanMap_basepoint φ (n + 1)) n b).symm
  have h_unit : eUnitH.symm (SSet.KanComplex.π.map (TopCat.toSSet.map fTop) hfSingPt (eUnitG a)) =
      SSet.KanComplex.π.map fSSet (doldKanSSetMap_app_zero φ (n + 1)) a := by
    apply eUnitH.injective
    rw [MulEquiv.apply_symm_apply]
    have heUG : eUnitG a = SSet.KanComplex.π.map ηG hηG a :=
      SSet.KanComplex.π.mapHom_apply ηG hηG a
    have heUH : eUnitH (SSet.KanComplex.π.map fSSet (doldKanSSetMap_app_zero φ (n + 1)) a) =
        SSet.KanComplex.π.map ηH hηH
          (SSet.KanComplex.π.map fSSet (doldKanSSetMap_app_zero φ (n + 1)) a) :=
      SSet.KanComplex.π.mapHom_apply ηH hηH _
    rw [heUG, heUH, SSet.KanComplex.π.map_map, SSet.KanComplex.π.map_map]
    congr 1
    exact (sSetTopAdj.unit.naturality fSSet).symm
  have h_hom : KH.doldKanPiAddEquivHomology n
      (Additive.ofMul (SSet.KanComplex.π.map fSSet (doldKanSSetMap_app_zero φ (n + 1)) a)) =
      HomologicalComplex.homologyMap (doldKanChainMap φ (n + 1)) (n + 1)
        (KG.doldKanPiAddEquivHomology n (Additive.ofMul a)) := by
    dsimp only [KG, KH, fSSet, doldKanSSetMap]
    exact ChainComplex.doldKanPiAddEquivHomology_map (doldKanChainMap φ (n + 1)) n a
  let isoG := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) (n + 1)
    (ModuleCat.of ℤ (Additive G))
  let isoH := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) (n + 1)
    (ModuleCat.of ℤ (Additive H))
  have h_nat_iso : isoH.hom (HomologicalComplex.homologyMap (doldKanChainMap φ (n + 1)) (n + 1)
      (KG.doldKanPiAddEquivHomology n (Additive.ofMul a))) =
      ModuleCat.ofHom (MonoidHom.toAdditive φ).toIntLinearMap
        (isoG.hom (KG.doldKanPiAddEquivHomology n (Additive.ofMul a))) := by
    have hsq := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
      (ComplexShape.down ℕ) (n + 1) (ModuleCat.ofHom (MonoidHom.toAdditive φ).toIntLinearMap)
    exact ConcreteCategory.congr_hom hsq (KG.doldKanPiAddEquivHomology n (Additive.ofMul a))
  have h1 : doldKanPiMulEquiv H (n + 1)
      (HomotopyGroup.map (doldKanMap φ (n + 1)) (doldKanMap_basepoint φ (n + 1)) (eTopG b)) =
      Additive.toMul (isoH.hom (KH.doldKanPiAddEquivHomology n (Additive.ofMul
        (SSet.KanComplex.π.map fSSet (doldKanSSetMap_app_zero φ (n + 1)) a)))) := by
    change Additive.toMul (isoH.hom (KH.doldKanPiAddEquivHomology n (Additive.ofMul
      (eUnitH.symm (eTopH.symm (HomotopyGroup.map (doldKanMap φ (n + 1))
        (doldKanMap_basepoint φ (n + 1)) (eTopG b))))))) = _
    rw [h_top, ← ha, h_unit]
    rfl
  have h2 : doldKanPiMulEquiv G (n + 1) (eTopG b) =
      Additive.toMul (isoG.hom (KG.doldKanPiAddEquivHomology n (Additive.ofMul a))) := by
    change Additive.toMul (isoG.hom (KG.doldKanPiAddEquivHomology n (Additive.ofMul
      (eUnitG.symm (eTopG.symm (eTopG b)))))) = _
    rw [Equiv.symm_apply_apply, ← ha, MulEquiv.symm_apply_apply]
  rw [h1, h_hom, h_nat_iso, h2]
  rfl

/-- Compatibility of `doldKanPiMulEquiv` with the `MulAut G` action: every `α : MulAut G` acts
on `πₘ(doldKanSpace G m, doldKanBasepoint G m)` by `α`. -/
theorem doldKanPiMulEquiv_smul (G : Type u) [CommGroup G] (m : ℕ) [NeZero m]
    (α : MulAut G) (γ : π_ m (doldKanSpace G m) (doldKanBasepoint G m)) :
    doldKanPiMulEquiv G m
        (HomotopyGroup.map ⟨fun x ↦ α • x, continuous_const_smul α⟩
          (smul_doldKanBasepoint G m α) γ) =
      α (doldKanPiMulEquiv G m γ) := by
  have hf : (⟨fun x ↦ α • x, continuous_const_smul α⟩ :
      C(doldKanSpace G m, doldKanSpace G m)) = doldKanMap α.toMonoidHom m := rfl
  have hmap := doldKanPiMulEquiv_map α.toMonoidHom m γ
  simpa only [hf, MulEquiv.coe_toMonoidHom] using hmap

/-! ### 4. Nontrivial witnesses -/

/-- Inversion automorphism `z ↦ z⁻¹` on a commutative group `G`. -/
private def commGroupInvAut (G : Type u) [CommGroup G] : MulAut G where
  toFun z := z⁻¹
  invFun z := z⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

/-- Non-degenerate witness for `K(ℤ, 2)`: `doldKanSpace (Multiplicative ℤ) 2` is nontrivial,
non-contractible, and the inversion automorphism `z ↦ z⁻¹` acts non-trivially on its `π₂`. -/
theorem doldKanSpace_int_two_witness :
    Nontrivial (doldKanSpace (Multiplicative ℤ) 2) ∧
      ¬ ContractibleSpace (doldKanSpace (Multiplicative ℤ) 2) ∧
      ∃ (α : MulAut (Multiplicative ℤ))
        (γ : π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
          (doldKanBasepoint (Multiplicative ℤ) 2)),
        HomotopyGroup.map ⟨fun x ↦ α • x, continuous_const_smul α⟩
          (smul_doldKanBasepoint (Multiplicative ℤ) 2 α) γ ≠ γ := by
  have hnc : ¬ ContractibleSpace (doldKanSpace (Multiplicative ℤ) 2) := by
    intro hcontr
    obtain ⟨e⟩ := ContractibleSpace.hequiv (doldKanSpace (Multiplicative ℤ) 2) PUnit.{1}
    have hbij : Function.Bijective (HomotopyGroup.map (N := Fin 2) e.toFun
        (rfl : e.toFun (doldKanBasepoint (Multiplicative ℤ) 2) = _)) :=
      HomotopyGroup.map_bijective_of_homotopyEquiv e _
    have hsubπ : Subsingleton (π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
        (doldKanBasepoint (Multiplicative ℤ) 2)) :=
      (Equiv.ofBijective _ hbij).subsingleton_congr.2 inferInstance
    have _ : Subsingleton (Multiplicative ℤ) :=
      (doldKanPiMulEquiv (Multiplicative ℤ) 2).toEquiv.symm.subsingleton_congr.2 hsubπ
    exact false_of_nontrivial_of_subsingleton (Multiplicative ℤ)
  have hnt : Nontrivial (doldKanSpace (Multiplicative ℤ) 2) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hhom : ContinuousMap.id (doldKanSpace (Multiplicative ℤ) 2) =
        ContinuousMap.const _ (doldKanBasepoint (Multiplicative ℤ) 2) :=
      ContinuousMap.ext fun x ↦ @Subsingleton.elim _ h x _
    exact hnc ((contractible_iff_id_nullhomotopic _).2
      ⟨doldKanBasepoint (Multiplicative ℤ) 2, ⟨hhom ▸ ContinuousMap.Homotopy.refl _⟩⟩)
  let α : MulAut (Multiplicative ℤ) := commGroupInvAut (Multiplicative ℤ)
  let γ := (doldKanPiMulEquiv (Multiplicative ℤ) 2).symm (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨hnt, hnc, α, γ, fun heq ↦ ?_⟩
  have hact := congrArg (doldKanPiMulEquiv (Multiplicative ℤ) 2) heq
  rw [doldKanPiMulEquiv_smul] at hact
  simp only [γ, α, commGroupInvAut, MulEquiv.apply_symm_apply] at hact
  have h1 : (1 : ℤ) = -1 := by
    simpa using congrArg Multiplicative.toAdd hact.symm
  omega

/-- Non-degenerate 2-torsion witness for `K(ZMod 2, 1)`: `doldKanSpace (Multiplicative (ZMod 2)) 1`
is a path-connected non-contractible CW-type `K(ZMod 2, 1)` space with nontrivial `π₁`. -/
theorem doldKanSpace_zmod_two_one_witness :
    TauCeti.IsEilenbergMacLaneSpace (Multiplicative (ZMod 2)) 1
      (doldKanSpace (Multiplicative (ZMod 2)) 1)
      (doldKanBasepoint (Multiplicative (ZMod 2)) 1) ∧
      Nontrivial (π_ 1 (doldKanSpace (Multiplicative (ZMod 2)) 1)
        (doldKanBasepoint (Multiplicative (ZMod 2)) 1)) ∧
      ¬ ContractibleSpace (doldKanSpace (Multiplicative (ZMod 2)) 1) := by
  have hem := isEilenbergMacLaneSpace_doldKanSpace (Multiplicative (ZMod 2)) 1
  have _ : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      Multiplicative.ofAdd.injective.ne (by decide)⟩⟩
  have hntπ : Nontrivial (π_ 1 (doldKanSpace (Multiplicative (ZMod 2)) 1)
      (doldKanBasepoint (Multiplicative (ZMod 2)) 1)) :=
    (doldKanPiMulEquiv (Multiplicative (ZMod 2)) 1).symm.injective.nontrivial
  have hnc : ¬ ContractibleSpace (doldKanSpace (Multiplicative (ZMod 2)) 1) := by
    intro hcontr
    obtain ⟨e⟩ := ContractibleSpace.hequiv
      (doldKanSpace (Multiplicative (ZMod 2)) 1) PUnit.{1}
    have hbij := HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin 1) e
      (doldKanBasepoint (Multiplicative (ZMod 2)) 1)
    have _ : Subsingleton (π_ 1 (doldKanSpace (Multiplicative (ZMod 2)) 1)
        (doldKanBasepoint (Multiplicative (ZMod 2)) 1)) :=
      (Equiv.ofBijective _ hbij).subsingleton_congr.2 inferInstance
    exact false_of_nontrivial_of_subsingleton
      (π_ 1 (doldKanSpace (Multiplicative (ZMod 2)) 1)
        (doldKanBasepoint (Multiplicative (ZMod 2)) 1))
  exact ⟨hem, hntπ, hnc⟩

end AlgebraicTopology.EilenbergMacLane
