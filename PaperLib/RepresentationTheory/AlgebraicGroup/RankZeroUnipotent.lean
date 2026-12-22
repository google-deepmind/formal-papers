module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
import PaperLib.RepresentationTheory.AlgebraicGroup.SolvableTorusCover
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Extension
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Commutative
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Representation.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Solvability
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Semisimple
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Vector
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Rank-Zero Solvability and Cartan Subgroups

Over an algebraically closed field `k` of arbitrary characteristic, a smooth connected affine
algebraic group with no nontrivial closed torus subgroup is solvable, the identity component of the
centralizer of a maximal torus is solvable (the Cartan subgroup theorem), and every smooth affine
algebraic group possesses a maximal torus whose centralizer identity component is contained in a
Borel subgroup.

## Main results

* `AlgebraicGroup.isSolvable_of_forall_torus_eq_augmentation`: a smooth connected affine algebraic
  group over an algebraically closed field whose only torus closed subgroup is the identity is
  solvable.
* `AlgebraicGroup.isSolvable_centralizer_identityComponent_of_isMaximalTorus`: the identity
  component of the centralizer of a maximal torus in a smooth affine algebraic group over an
  algebraically closed field is solvable.
* `AlgebraicGroup.exists_isBorelOverAlgClosed_le_centralizer_identityComponent`: every smooth
  affine algebraic group over an algebraically closed field admits a maximal torus whose
  centralizer identity component lies inside a Borel subgroup.

## Axiom discipline

All proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped TensorProduct

namespace AlgebraicGroup

universe u

section GluingCoinvariants

variable {k : Type u} [Field k]

/-- Naturality of a morphism from the points presheaf of a `k`-scheme to the representable fppf
sheaf of an affine `k`-scheme `Spec B`, written in terms of `Spec.map`. -/
private lemma pointsSheaf_naturality_specMap
    {Y : Scheme.{u}} {pY : Y ⟶ Spec (.of k)}
    {B : Type u} [CommRing B] [Algebra k B]
    (α : ((algSpec (CommRingCat.of k)).op ⋙ yoneda.obj (Over.mk pY)) ⋙ uliftFunctor.{u + 1, u} ⟶
      ((TauCeti.CommAlgCat.fppfTopology k).uliftYoneda.{u + 1}.obj (op (CommAlgCat.of k B))).obj)
    {A C : CommAlgCat.{u} k} (φ : A ⟶ C)
    (u : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ Over.mk pY)
    (uC : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k C))) ⟶ Over.mk pY)
    (huC : Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ u.left = uC.left) :
    Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (ULift.down (α.app (op (op A)) (ULift.up u))).unop.hom.toRingHom) =
      Spec.map (CommRingCat.ofHom
        (ULift.down (α.app (op (op C)) (ULift.up uC))).unop.hom.toRingHom) := by
  have hnat := congrArg (fun f ↦ f (ULift.up u)) (α.naturality (Quiver.Hom.op φ.op))
  have hmap : ((algSpec (CommRingCat.of k)).map φ.op ≫ u :
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k C))) ⟶ Over.mk pY) = uC := by
    ext
    exact (congrArg (· ≫ u.left) (TauCeti.algSpec_map_left_ofAlgHom (R := k) φ.hom)).trans huC
  have hval :
      CommRingCat.ofHom (ULift.down (α.app (op (op A)) (ULift.up u))).unop.hom.toRingHom ≫
        CommRingCat.ofHom φ.hom.toRingHom =
      CommRingCat.ofHom (ULift.down (α.app (op (op C)) (ULift.up uC))).unop.hom.toRingHom := by
    have h1 := congrArg (fun x ↦ CommRingCat.ofHom (ULift.down x).unop.hom.toRingHom) hnat
    have hL :
        (ULift.down ((α.app (op (op A)) ≫
          ((TauCeti.CommAlgCat.fppfTopology k).uliftYoneda.{u + 1}.obj
            (op (CommAlgCat.of k B))).obj.map φ.op.op) (ULift.up u))).unop =
          (ULift.down (α.app (op (op A)) (ULift.up u))).unop ≫ φ := rfl
    have hR :
        (ULift.down (((((algSpec (CommRingCat.of k)).op ⋙ yoneda.obj (Over.mk pY)) ⋙
            uliftFunctor.{u + 1, u}).map φ.op.op ≫ α.app (op (op C))) (ULift.up u))).unop =
          (ULift.down (α.app (op (op C)) (ULift.up uC))).unop := by
      rw [← hmap]; rfl
    change CommRingCat.ofHom
        ((ULift.down (α.app (op (op A)) (ULift.up u))).unop ≫ φ).hom.toRingHom =
      CommRingCat.ofHom (ULift.down (α.app (op (op C)) (ULift.up uC))).unop.hom.toRingHom
    rw [← hL, ← hR]
    exact h1.symm
  rw [← Spec.map_comp, hval]

private noncomputable def algHomOfSpecMap
    {R S : CommRingCat.{u}} [Algebra k R] [Algebra k S]
    (f : Spec S ⟶ Spec R)
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Spec.map (CommRingCat.ofHom (algebraMap k S))) :
    CommAlgCat.of k R ⟶ CommAlgCat.of k S :=
  CommAlgCat.ofHom
    { (Spec.preimage f).hom with
      commutes' := fun r ↦ by
        have h : CommRingCat.ofHom (algebraMap k R) ≫ Spec.preimage f =
            CommRingCat.ofHom (algebraMap k S) := Spec.map_injective (by
          rw [Spec.map_comp, Spec.map_preimage, hf])
        exact ConcreteCategory.congr_hom h r }

private lemma specMap_algHomOfSpecMap
    {R S : CommRingCat.{u}} [Algebra k R] [Algebra k S]
    (f : Spec S ⟶ Spec R)
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Spec.map (CommRingCat.ofHom (algebraMap k S))) :
    Spec.map (CommRingCat.ofHom (algHomOfSpecMap (k := k) f hf).hom.toRingHom) = f := by
  change Spec.map (Spec.preimage f) = f
  exact Spec.map_preimage f

/-- A morphism from the fppf presheaf of points of a `k`-scheme `Y` to the representable fppf sheaf
of an affine `k`-scheme `Spec B` glues to a scheme morphism `Y ⟶ Spec B` computing the same maps on
all affine `k`-points. -/
private lemma exists_hom_spec_of_pointsSheaf
    {Y : Scheme.{u}} {pY : Y ⟶ Spec (.of k)}
    {B : Type u} [CommRing B] [Algebra k B]
    (α : ((algSpec (CommRingCat.of k)).op ⋙ yoneda.obj (Over.mk pY)) ⋙ uliftFunctor.{u + 1, u} ⟶
      ((TauCeti.CommAlgCat.fppfTopology k).uliftYoneda.{u + 1}.obj (op (CommAlgCat.of k B))).obj) :
    ∃ g : Y ⟶ Spec (.of B),
      ∀ (A : CommAlgCat.{u} k)
        (u : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ Over.mk pY),
        u.left ≫ g = Spec.map (CommRingCat.ofHom
          (ULift.down (α.app (op (op A)) (ULift.up u))).unop.hom.toRingHom) := by
  let 𝒰 := Y.affineOpenCover
  let algI : ∀ i : 𝒰.I₀, Algebra k (𝒰.X i) := fun i ↦ (Spec.preimage (𝒰.f i ≫ pY)).hom.toAlgebra
  have hφI : ∀ i : 𝒰.I₀,
      let _ := algI i
      Spec.map (CommRingCat.ofHom (algebraMap k (𝒰.X i))) = 𝒰.f i ≫ pY := fun i ↦ by
    let _ := algI i; exact Spec.map_preimage (𝒰.f i ≫ pY)
  let uI : ∀ i : 𝒰.I₀,
      let _ := algI i
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (𝒰.X i)))) ⟶ Over.mk pY := fun i ↦
    let _ := algI i; Over.homMk (𝒰.f i) (hφI i).symm
  let gI : ∀ i : 𝒰.I₀, Spec (𝒰.X i) ⟶ Spec (.of B) := fun i ↦
    let _ := algI i
    Spec.map (CommRingCat.ofHom
      (ULift.down (α.app (op (op (CommAlgCat.of k (𝒰.X i)))) (ULift.up (uI i)))).unop.hom.toRingHom)
  have hglue : ∀ i j : 𝒰.I₀,
      Limits.pullback.fst (𝒰.f i) (𝒰.f j) ≫ gI i =
        Limits.pullback.snd (𝒰.f i) (𝒰.f j) ≫ gI j := by
    intro i j
    let 𝒱 := (Limits.pullback (𝒰.f i) (𝒰.f j)).affineOpenCover
    refine Scheme.Cover.hom_ext 𝒱.openCover _ _ fun t ↦ ?_
    let t' : 𝒱.I₀ := t; let _ := algI i; let _ := algI j
    let f1 : Spec (𝒱.X t') ⟶ Spec (𝒰.X i) := 𝒱.f t' ≫ Limits.pullback.fst (𝒰.f i) (𝒰.f j)
    let f2 : Spec (𝒱.X t') ⟶ Spec (𝒰.X j) := 𝒱.f t' ≫ Limits.pullback.snd (𝒰.f i) (𝒰.f j)
    have hf12 : f1 ≫ 𝒰.f i = f2 ≫ 𝒰.f j := by
      simp only [f1, f2, Category.assoc, Limits.pullback.condition]
    let _ : Algebra k (𝒱.X t') := (Spec.preimage (f1 ≫ 𝒰.f i ≫ pY)).hom.toAlgebra
    have hV : Spec.map (CommRingCat.ofHom (algebraMap k (𝒱.X t'))) = f1 ≫ 𝒰.f i ≫ pY :=
      Spec.map_preimage _
    let uV : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (𝒱.X t')))) ⟶ Over.mk pY :=
      Over.homMk (f1 ≫ 𝒰.f i) (by rw [Category.assoc, hV]; rfl)
    let φ1 := algHomOfSpecMap (k := k) f1 (by rw [hφI i, hV])
    let φ2 := algHomOfSpecMap (k := k) f2
      (by rw [hφI j, hV, ← Category.assoc, ← hf12, Category.assoc])
    have h1 := pointsSheaf_naturality_specMap α φ1 (uI i) uV
      (by rw [specMap_algHomOfSpecMap]; rfl)
    have h2 := pointsSheaf_naturality_specMap α φ2 (uI j) uV
      (by rw [specMap_algHomOfSpecMap]; exact hf12.symm)
    rw [specMap_algHomOfSpecMap] at h1 h2
    exact h1.trans h2.symm
  let g : Y ⟶ Spec (.of B) := 𝒰.openCover.glueMorphisms gI hglue
  refine ⟨g, fun A u ↦ ?_⟩
  let 𝒲 := 𝒰.openCover.pullback₁ u.left
  refine Scheme.Cover.hom_ext 𝒲 _ _ fun i ↦ ?_
  let i' : 𝒰.I₀ := i; let 𝒱 := (𝒲.X i).affineOpenCover
  refine Scheme.Cover.hom_ext 𝒱.openCover _ _ fun t ↦ ?_
  let t' : 𝒱.I₀ := t; let _ := algI i'
  let fA : Spec (𝒱.X t') ⟶ Spec (.of A) := 𝒱.f t' ≫ 𝒲.f i
  let fI : Spec (𝒱.X t') ⟶ Spec (𝒰.X i') := 𝒱.f t' ≫ Limits.pullback.snd u.left (𝒰.f i')
  have hfAI : fA ≫ u.left = fI ≫ 𝒰.f i' := by
    simp only [fA, fI, 𝒲, i', Category.assoc]
    exact congrArg (𝒱.f t' ≫ ·) Limits.pullback.condition
  let _ : Algebra k (𝒱.X t') := (Spec.preimage (fA ≫ u.left ≫ pY)).hom.toAlgebra
  have hV : Spec.map (CommRingCat.ofHom (algebraMap k (𝒱.X t'))) = fA ≫ u.left ≫ pY :=
    Spec.map_preimage _
  have huw : u.left ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap k A)) := Over.w u
  let uV : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (𝒱.X t')))) ⟶ Over.mk pY :=
    Over.homMk (fA ≫ u.left) (by rw [Category.assoc, hV]; rfl)
  let φA := algHomOfSpecMap (k := k) (R := .of A) fA (by rw [← huw, hV])
  let φI := algHomOfSpecMap (k := k) fI
    (by rw [hφI i', hV, ← Category.assoc, ← hfAI, Category.assoc])
  have h1 := pointsSheaf_naturality_specMap α φI (uI i') uV
    (by rw [specMap_algHomOfSpecMap]; exact hfAI.symm)
  have h2 := pointsSheaf_naturality_specMap α φA u uV (by rw [specMap_algHomOfSpecMap]; rfl)
  rw [specMap_algHomOfSpecMap] at h1 h2
  calc fA ≫ u.left ≫ g
      = fI ≫ 𝒰.f i' ≫ g := by rw [← Category.assoc, hfAI, Category.assoc]
    _ = fI ≫ gI i' := congrArg (fI ≫ ·) (𝒰.openCover.ι_glueMorphisms gI hglue i')
    _ = fA ≫ Spec.map (CommRingCat.ofHom
          (ULift.down (α.app (op (op A)) (ULift.up u))).unop.hom.toRingHom) := h1.trans h2.symm

private lemma exists_hom_spec_of_pointsSheaf_eq
    {Y : Scheme.{u}} {pY : Y ⟶ Spec (.of k)}
    {B : Type u} [CommRing B] [Algebra k B]
    {F : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)}
    (hF : F = ((algSpec (CommRingCat.of k)).op ⋙ yoneda.obj (Over.mk pY)) ⋙
      uliftFunctor.{u + 1, u})
    (α : F ⟶ ((TauCeti.CommAlgCat.fppfTopology k).uliftYoneda.{u + 1}.obj
      (op (CommAlgCat.of k B))).obj) :
    ∃ g : Y ⟶ Spec (.of B),
      ∀ (A : CommAlgCat.{u} k)
        (u : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ Over.mk pY),
        u.left ≫ g = Spec.map (CommRingCat.ofHom
          (ULift.down (α.app (op (op A)) (hF.symm ▸ ULift.up u))).unop.hom.toRingHom) := by
  subst hF; exact exists_hom_spec_of_pointsSheaf α

/-- If the projective orbit of a line `k ∙ m` is closed under a smooth connected affine algebraic
group `G`, then every regular function on `G` invariant under right translation by the line
stabilizer `P` is constant. -/
private lemma eq_algebraMap_counit_of_mem_coinvariants_of_isClosed_projectiveOrbit
    [IsAlgClosed k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    {M : Type u} [AddCommGroup M] [Module k M] [TauCeti.Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (TauCeti.Comodule.projectiveOrbitMap (H := H) m hm)))
    {x : H} (hx : x ∈ ((k ∙ m).stabilizerHopfIdeal H).coinvariants) :
    x = algebraMap k H (Coalgebra.counit (R := k) x) := by
  let _ : _root_.IsReduced H := TauCeti.isReduced_of_smooth k H
  let P : TauCeti.HopfIdeal k H.obj := (k ∙ m).stabilizerHopfIdeal H
  have hcoset : ∀ (A : CommAlgCat.{u} k)
      (g h : TauCeti.HopfAlgebra.points (R := k) (H := H.obj) A),
      (QuotientGroup.mk g : TauCeti.HopfAlgebra.points (R := k) (H := H.obj) A ⧸
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj P A) = QuotientGroup.mk h ↔
        ∃ c : Aˣ, ∀ φ : Module.Dual k M,
          h.ofConv (TauCeti.Comodule.matrixCoefficient (C := H.obj) φ m) =
            c * g.ofConv (TauCeti.Comodule.matrixCoefficient (C := H.obj) φ m) := by
    intro A g h
    refine P.coset_eq_iff_exists_units_matrixCoefficient m hm A (fun a ↦ ?_) g h
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    have hker :
        (∀ y ∈ P, a.ofConv y = 0) ↔ P.toIdeal ≤ RingHom.ker (RingHomClass.toRingHom a.ofConv) :=
      ⟨fun h _ hy ↦ h _ hy, fun h _ hy ↦ h hy⟩
    rw [hker]
    exact Submodule.stabilizerHopfIdeal_le_ker_iff (k ∙ m) a
  let iso := TauCeti.Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints
    (H := H.obj) P m hm hcoset
  let toCoinv : TauCeti.HopfAlgebra.pointsPresheaf H.obj ⋙ uliftFunctor.{u + 1, u} ⟶
      ((TauCeti.CommAlgCat.fppfTopology k).uliftYoneda.{u + 1}.obj
        (op (CommAlgCat.of k P.coinvariants))).obj :=
    { app := fun _ ↦
        ↾fun g ↦ ULift.up (CommAlgCat.ofHom (g.down.ofConv.comp P.coinvariants.val)).op
      naturality := fun _ _ χ ↦ by
        ext ⟨g⟩
        exact congrArg ULift.up (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun y ↦
          TauCeti.HopfAlgebra.pointsFunctor_map_apply_apply (H := H.obj) χ.unop.unop g y))) }
  let toCoinvInv :
      ∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
        (g : TauCeti.HopfAlgebra.points (R := k) (H := H.obj) A.unop.unop)
        (n : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj P A.unop.unop),
        toCoinv.app A (ULift.up (g * n.val)) = toCoinv.app A (ULift.up g) := fun _ g n ↦ by
    refine congrArg (fun f ↦ ULift.up (CommAlgCat.ofHom f).op) (AlgHom.ext fun y ↦ ?_)
    exact TauCeti.HopfIdeal.ofConv_mul_apply_of_mem_coinvariants y.property g n.property
  let qToCoinv :=
    (CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv H.obj P _).symm ⟨toCoinv, toCoinvInv⟩
  let αSheaf := iso.inv ≫ qToCoinv
  rcases exists_hom_spec_of_pointsSheaf_eq
      (TauCeti.Comodule.projectiveOrbitPointsSheaf_obj (H := H.obj) m hm) αSheaf.hom with ⟨g, hg⟩
  let Y := TauCeti.Comodule.projectiveOrbitScheme (H := H.obj) m hm
  let f : Spec (.of H.obj) ⟶ Y := TauCeti.Comodule.toProjectiveOrbit (H := H.obj) m hm
  let pY : Y ⟶ Spec (.of k) := TauCeti.Comodule.projectiveOrbitToSpec (H := H.obj) m hm
  have hfg : f ≫ g = Spec.map (CommRingCat.ofHom P.coinvariants.val.toRingHom) := by
    let uH : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k H.obj))) ⟶ Over.mk pY :=
      Over.homMk f (TauCeti.Comodule.toProjectiveOrbit_projectiveOrbitToSpec m hm)
    have hgu := hg (CommAlgCat.of k H.obj) uH
    have huH_eq :
        ((TauCeti.Comodule.projectiveOrbitPointsSheaf_obj (H := H.obj) m hm).symm ▸
          ULift.up uH :
          (TauCeti.Comodule.projectiveOrbitPointsSheaf (H := H.obj) m hm).obj.obj
            (op (op (CommAlgCat.of k H.obj)))) =
        (TauCeti.Comodule.toProjectiveOrbitPoints (H := H.obj) m hm).app
          (op (op (CommAlgCat.of k H.obj))) (ULift.up (toConv (AlgHom.id k H.obj))) := by
      rw [TauCeti.Comodule.toProjectiveOrbitPoints_app_apply]
      have hu : uH = Over.homMk
          (Spec.map (CommRingCat.ofHom (toConv (AlgHom.id k H.obj)).ofConv.toRingHom) ≫ f)
          (TauCeti.Comodule.SpecMap_toProjectiveOrbit_projectiveOrbitToSpec m hm
            (toConv (AlgHom.id k H.obj)).ofConv) := by
        ext
        change f = Spec.map (CommRingCat.ofHom (RingHom.id H.obj)) ≫ f
        rw [show CommRingCat.ofHom (RingHom.id H.obj) = 𝟙 (CommRingCat.of H.obj) from rfl,
          Spec.map_id, Category.id_comp]
      rw [hu]; rfl
    have hcomp_hom : TauCeti.Comodule.toProjectiveOrbitPoints (H := H.obj) m hm ≫ αSheaf.hom =
        toCoinv := by
      rw [← TauCeti.Comodule.fppfHomogeneousQuotientProjection_comp_toProjectiveOrbitPoints
          (H := H.obj) P m hm hcoset, Category.assoc,
        ← TauCeti.Comodule.fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom
          (H := H.obj) P m hm hcoset]
      have hinv : iso.hom.hom ≫ αSheaf.hom = qToCoinv.hom :=
        congrArg (fun t ↦ t.hom) (iso.hom_inv_id_assoc qToCoinv)
      rw [hinv]
      exact CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv_symm_apply H.obj P _ _ _
    have hαu : αSheaf.hom.app (op (op (CommAlgCat.of k H.obj)))
        ((TauCeti.Comodule.projectiveOrbitPointsSheaf_obj (H := H.obj) m hm).symm ▸ ULift.up uH) =
        ULift.up (CommAlgCat.ofHom P.coinvariants.val).op := by
      rw [huH_eq]
      have h := congrArg (fun t ↦ t.app (op (op (CommAlgCat.of k H.obj)))
        (ULift.up (toConv (AlgHom.id k H.obj)))) hcomp_hom
      refine h.trans ?_
      change ULift.up (CommAlgCat.ofHom ((AlgHom.id k H.obj).comp P.coinvariants.val)).op = _
      rw [AlgHom.id_comp]
    rw [hαu] at hgu
    exact hgu
  have _ : IrreducibleSpace (Spec (.of H.obj)) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k H.obj
  have _ : IrreducibleSpace Y :=
    Function.Surjective.irreducibleSpace f.continuous f.surjective
  have _ : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have _ : IsProper pY :=
    TauCeti.Comodule.isProper_projectiveOrbitToSpec_of_isClosed M m hm hclosed
  have hfield : IsField Γ(Y, ⊤) := AlgebraicGeometry.isField_of_universallyClosed k pY
  let _ : Field Γ(Y, ⊤) := hfield.toField
  let y₀ : Spec (.of k) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k H.obj).toRingHom) ≫ f
  have hy₀ : y₀ ≫ pY = 𝟙 (Spec (.of k)) := by
    rw [Category.assoc, TauCeti.Comodule.toProjectiveOrbit_projectiveOrbitToSpec, ← Spec.map_comp,
      ← Spec.map_id]
    congr 1; ext r; simp
  let ιk : k →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop).hom
  let ev : Γ(Y, ⊤) →+* k := (y₀.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
  have hev_comp : ev.comp ιk = RingHom.id k := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ y₀.appTop ≫
      (Scheme.ΓSpecIso (.of k)).hom).hom = RingHom.id k
    rw [← Scheme.Hom.comp_appTop_assoc, hy₀, Scheme.Hom.id_appTop, Category.id_comp,
      Iso.inv_hom_id]
    rfl
  have hs_const : ∀ s : Γ(Y, ⊤), ιk (ev s) = s := fun s ↦ ev.injective (by
    rw [← RingHom.comp_apply, hev_comp, RingHom.id_apply])
  let s : Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of P.coinvariants)).inv ≫ g.appTop).hom ⟨x, hx⟩
  have hspec_app : ∀ {R : CommRingCat.{u}} (φ : R ⟶ .of H.obj),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso (.of H.obj)).hom = φ :=
    fun φ ↦ by
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
  have hpull_s : (f.appTop ≫ (Scheme.ΓSpecIso (.of H.obj)).hom).hom s = x := by
    change ((Scheme.ΓSpecIso (.of P.coinvariants)).inv ≫ g.appTop ≫ f.appTop ≫
      (Scheme.ΓSpecIso (.of H.obj)).hom).hom ⟨x, hx⟩ = x
    rw [← Scheme.Hom.comp_appTop_assoc, hfg, hspec_app]; rfl
  have hpull_ιk : (f.appTop ≫ (Scheme.ΓSpecIso (.of H.obj)).hom).hom (ιk (ev s)) =
      algebraMap k H.obj (ev s) := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ f.appTop ≫
      (Scheme.ΓSpecIso (.of H.obj)).hom).hom (ev s) = algebraMap k H.obj (ev s)
    rw [← Scheme.Hom.comp_appTop_assoc, TauCeti.Comodule.toProjectiveOrbit_projectiveOrbitToSpec,
      hspec_app]; rfl
  have hx_eq : x = algebraMap k H.obj (ev s) :=
    hpull_s.symm.trans ((congrArg _ (hs_const s).symm).trans hpull_ιk)
  have hε : Coalgebra.counit (R := k) x = ev s := by
    rw [hx_eq, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]
  rwa [hε]

end GluingCoinvariants

section TensorPowComodule

/-- Bundled `(n + 1)`-fold tensor power of a comodule, avoiding mutual typeclass recursion. -/
private structure PowComod (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : Module k carrier
  comodule : TauCeti.Comodule k H carrier

attribute [local instance] PowComod.addCommGroup PowComod.module PowComod.comodule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

private noncomputable def powComod (M : Type u) [AddCommGroup M] [Module k M]
    [TauCeti.Comodule k H M] : ℕ → PowComod k H
  | 0 => ⟨M, inferInstance, inferInstance, inferInstance⟩
  | n + 1 =>
    let prev := powComod M n
    let _ := prev.addCommGroup
    let _ := prev.module
    let _ := prev.comodule
    ⟨M ⊗[k] prev.carrier, inferInstance, inferInstance,
      TauCeti.Comodule.tensor k H M prev.carrier⟩

/-- The pure `(n + 1)`-fold tensor power `m ⊗ ... ⊗ m`. -/
private noncomputable def tensorPowVec {M : Type u} [AddCommGroup M] [Module k M]
    [TauCeti.Comodule k H M] (m : M) : ∀ n : ℕ, (powComod (k := k) (H := H) M n).carrier
  | 0 => m
  | n + 1 => m ⊗ₜ[k] tensorPowVec m n

private lemma map_quotient_coact_tensorPowVec
    {M : Type u} [AddCommGroup M] [Module k M] [TauCeti.Comodule k H M]
    (P : TauCeti.HopfIdeal k H) (m : M) (c : H ⧸ P.toIdeal)
    (hm : TensorProduct.map LinearMap.id (Ideal.Quotient.mkₐ k P.toIdeal).toLinearMap
      (TauCeti.Comodule.coact (R := k) (C := H) m) = m ⊗ₜ[k] c) :
    ∀ n : ℕ,
      TensorProduct.map LinearMap.id (Ideal.Quotient.mkₐ k P.toIdeal).toLinearMap
        (TauCeti.Comodule.coact (R := k) (C := H) (tensorPowVec (k := k) (H := H) m n)) =
        tensorPowVec (k := k) (H := H) m n ⊗ₜ[k] (c ^ (n + 1)) := by
  intro n
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    exact hm
  | succ n ih =>
    let N := (powComod (k := k) (H := H) M n).carrier
    let _ : TauCeti.Comodule k H (M ⊗[k] N) := TauCeti.Comodule.tensor k H M N
    let q := Ideal.Quotient.mkₐ k P.toIdeal
    have hcomb : ∀ (x : M ⊗[k] H) (y : N ⊗[k] H),
        TensorProduct.map LinearMap.id q.toLinearMap
          (TauCeti.Comodule.tensorCombine (R := k) (C := H) (x ⊗ₜ[k] y)) =
        TauCeti.Comodule.tensorCombine (R := k) (C := H ⧸ P.toIdeal)
          (TensorProduct.map LinearMap.id q.toLinearMap x ⊗ₜ[k]
            TensorProduct.map LinearMap.id q.toLinearMap y) := by
      intro x y
      induction x using TensorProduct.inductionOn with
      | tmul a h1 =>
        induction y using TensorProduct.inductionOn with
        | tmul b h2 => simp [map_mul]
        | add y1 y2 hy1 hy2 =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, TensorProduct.tmul_add, map_add,
            hy1, hy2]
      | add x1 x2 hx1 hx2 =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, TensorProduct.add_tmul, map_add,
          hx1, hx2]
    change TensorProduct.map LinearMap.id q.toLinearMap
        (TauCeti.Comodule.coact (R := k) (C := H) (M := M ⊗[k] N)
          (m ⊗ₜ[k] tensorPowVec (k := k) (H := H) m n)) =
      (m ⊗ₜ[k] tensorPowVec (k := k) (H := H) m n) ⊗ₜ[k] (c ^ (n + 1 + 1))
    rw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul, hcomb, hm, ih,
      TauCeti.Comodule.tensorCombine_tmul_tmul, ← pow_succ']

private lemma basePointsRepresentation_tensorPowVec
    {M : Type u} [AddCommGroup M] [Module k M] [TauCeti.Comodule k H M]
    (g : WithConv (H →ₐ[k] k)) (m : M) :
    ∀ n : ℕ,
      TauCeti.Comodule.basePointsRepresentation (R := k) (H := H)
        (powComod (k := k) (H := H) M n).carrier g (tensorPowVec (k := k) (H := H) m n) =
        tensorPowVec (k := k) (H := H)
          (TauCeti.Comodule.basePointsRepresentation (R := k) (H := H) M g m) n
  | 0 => rfl
  | n + 1 => by
    have ih := basePointsRepresentation_tensorPowVec g m n
    let N := (powComod (k := k) (H := H) M n).carrier
    let _ : TauCeti.Comodule k H (M ⊗[k] N) := TauCeti.Comodule.tensor k H M N
    change TauCeti.Comodule.basePointsRepresentation (R := k) (H := H) (M ⊗[k] N) g
        (m ⊗ₜ[k] tensorPowVec (k := k) (H := H) m n) =
      TauCeti.Comodule.basePointsRepresentation (R := k) (H := H) M g m ⊗ₜ[k]
        tensorPowVec (k := k) (H := H)
          (TauCeti.Comodule.basePointsRepresentation (R := k) (H := H) M g m) n
    rw [TauCeti.Comodule.basePointsRepresentation_tensor_tmul, ih]

private noncomputable def contractAll {M : Type u} [AddCommGroup M] [Module k M]
    [TauCeti.Comodule k H M] (φ : Module.Dual k M) :
    ∀ n : ℕ, (powComod (k := k) (H := H) M n).carrier →ₗ[k] k
  | 0 => φ
  | n + 1 => (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map φ (contractAll φ n)

private lemma contractAll_tensorPowVec {M : Type u} [AddCommGroup M] [Module k M]
    [TauCeti.Comodule k H M] (φ : Module.Dual k M) (v : M) :
    ∀ n : ℕ, contractAll (H := H) φ n (tensorPowVec (k := k) (H := H) v n) = (φ v) ^ (n + 1)
  | 0 => (pow_one (φ v)).symm
  | n + 1 => by
    have ih := contractAll_tensorPowVec φ v n
    change (TensorProduct.lid k k) (φ v ⊗ₜ[k] contractAll (H := H) φ n (tensorPowVec v n)) = _
    rw [ih, TensorProduct.lid_tmul, smul_eq_mul, ← pow_succ']

private noncomputable def contractTail {M : Type u} [AddCommGroup M] [Module k M]
    [TauCeti.Comodule k H M] (φ : Module.Dual k M) :
    ∀ n : ℕ, (powComod (k := k) (H := H) M n).carrier →ₗ[k] M
  | 0 => LinearMap.id
  | n + 1 =>
    (TensorProduct.rid k M).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (contractAll (H := H) φ n)

private lemma contractTail_tensorPowVec {M : Type u} [AddCommGroup M] [Module k M]
    [TauCeti.Comodule k H M] (φ : Module.Dual k M) (v : M) :
    ∀ n : ℕ, contractTail (H := H) φ n (tensorPowVec (k := k) (H := H) v n) = (φ v) ^ n • v
  | 0 => by
    change v = (φ v) ^ 0 • v
    rw [pow_zero, one_smul]
  | n + 1 => by
    change (TensorProduct.rid k M)
      (v ⊗ₜ[k] contractAll (H := H) φ n (tensorPowVec (k := k) (H := H) v n)) = _
    rw [contractAll_tensorPowVec, TensorProduct.rid_tmul]

private lemma mem_span_of_tensorPowVec_eq {M : Type u} [AddCommGroup M] [Module k M]
    [TauCeti.Comodule k H M] {m v : M} (hm : Module.IsUnimodular k m) {n : ℕ}
    (heq : tensorPowVec (k := k) (H := H) v n = tensorPowVec (k := k) (H := H) m n) :
    v ∈ k ∙ m := by
  rcases Module.isUnimodular_iff.mp hm with ⟨φ, hφ⟩
  have hall : (φ v) ^ (n + 1) = 1 := by
    have h := congrArg (contractAll (H := H) φ n) heq
    rw [contractAll_tensorPowVec, contractAll_tensorPowVec, hφ, one_pow] at h
    exact h
  have hφv : φ v ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero n)] at hall
    exact zero_ne_one hall
  have htail : (φ v) ^ n • v = m := by
    have h := congrArg (contractTail (H := H) φ n) heq
    rw [contractTail_tensorPowVec, contractTail_tensorPowVec, hφ, one_pow, one_smul] at h
    exact h
  refine Submodule.mem_span_singleton.mpr ⟨((φ v) ^ n)⁻¹, ?_⟩
  rw [← htail, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hφv), one_smul]

end TensorPowComodule

section RankZeroSolvable

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- In a finite-type commutative Hopf algebra over an algebraically closed field of arbitrary
characteristic, an element whose `N`-th power (`N > 0`) evaluates to `1` at every rational point
has finite multiplicative order. -/
private lemma exists_pow_eq_one_of_forall_algHom_apply_pow_eq_one
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (c : A) {N : ℕ} (hN : 0 < N) (hc : ∀ g : A →ₐ[k] k, g c ^ N = 1) :
    ∃ r : ℕ, 0 < r ∧ c ^ r = 1 := by
  have hnil : IsNilpotent (c ^ N - 1) := by
    let _ : _root_.IsReduced (A ⧸ nilradical A) := ⟨fun x hx ↦ by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
      rcases hx with ⟨j, hj⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hj
      rcases hj with ⟨m, hm⟩
      exact ⟨j * m, by rwa [pow_mul]⟩⟩
    have hzero : Ideal.Quotient.mk (nilradical A) (c ^ N - 1) = 0 := by
      apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
      intro f
      let g : A →ₐ[k] k := f.comp (Ideal.Quotient.mkₐ k (nilradical A))
      have hg : f (Ideal.Quotient.mk (nilradical A) (c ^ N - 1)) = g (c ^ N - 1) := rfl
      rw [hg, map_zero, map_sub, map_pow, map_one, hc g, sub_self]
    exact mem_nilradical.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hzero)
  rcases CharP.exists' k with hzero | ⟨p, hp, hchar⟩
  · have _ : _root_.IsReduced A := TauCeti.HopfAlgebra.isReduced_of_charZero k A
    exact ⟨N, hN, sub_eq_zero.mp hnil.eq_zero⟩
  · have _ : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
    have _ : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
    rcases hnil with ⟨m, hm⟩
    have hm_le : m ≤ p ^ m := Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt)
    have hpow : (c ^ N - 1) ^ (p ^ m) = 0 := by
      rw [← Nat.add_sub_of_le hm_le, pow_add, hm, zero_mul]
    rw [sub_pow_char_pow, one_pow, sub_eq_zero, ← pow_mul] at hpow
    exact ⟨N * p ^ m, Nat.mul_pos hN (pow_pos hp.out.pos m), hpow⟩

omit [IsAlgClosed k] in
/-- If a unipotent rational point acts on a nonzero weight vector of a comodule, the weight
evaluates to `1` at that point. -/
private lemma apply_eq_one_of_isUnipotentPoint_of_coact_eq_tmul
    {A M : Type u} [CommRing A] [HopfAlgebra k A]
    [AddCommGroup M] [Module k M] [TauCeti.Comodule k A M] [Module.Finite k M]
    {m : M} (hm : m ≠ 0) {c : A}
    (hco : TauCeti.Comodule.coact (R := k) (C := A) m = m ⊗ₜ[k] c)
    (g : WithConv (A →ₐ[k] k)) (hg : TauCeti.HopfAlgebra.IsUnipotentPoint g) :
    g.ofConv c = 1 := by
  have hact : TauCeti.Comodule.endOfPoint M g.ofConv ((1 : k) ⊗ₜ[k] m) =
      g.ofConv c • ((1 : k) ⊗ₜ[k] m) := by
    rw [TauCeti.Comodule.endOfPoint_tmul, one_smul, hco]
    simp [TensorProduct.smul_tmul']
  have hnil : IsNilpotent (TauCeti.Comodule.endOfPoint M g.ofConv - 1) :=
    (TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).mp hg
      (TauCeti.FGComoduleCat.of (R := k) (C := A) M)
  rcases hnil with ⟨n, hn⟩
  have hpow : ∀ j : ℕ,
      ((TauCeti.Comodule.endOfPoint M g.ofConv - 1) ^ j) ((1 : k) ⊗ₜ[k] m) =
        (g.ofConv c - 1) ^ j • ((1 : k) ⊗ₜ[k] m) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      have hsub : g.ofConv c • ((1 : k) ⊗ₜ[k] m) - (1 : k) ⊗ₜ[k] m =
          (g.ofConv c - 1) • ((1 : k) ⊗ₜ[k] m) := by rw [sub_smul, one_smul]
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, hact,
        one_apply_eq_self, hsub, smul_smul, ← pow_succ]
  have h0 : (g.ofConv c - 1) ^ n • ((1 : k) ⊗ₜ[k] m) = 0 := by rw [← hpow n, hn]; rfl
  have htmul_ne : (1 : k) ⊗ₜ[k] m ≠ 0 :=
    fun h ↦ hm (by simpa using congrArg (TensorProduct.lid k M) h)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right htmul_ne))

private lemma isSolvable_of_forall_torus_eq_augmentation_aux :
    ∀ d : ℕ,
      ∀ (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k),
        Module.finrank k (Derivation k H (TauCeti.Bialgebra.CounitAlgebra k H k)) = d →
        TauCeti.smoothCommHopfAlgProperty k H.obj →
        ConnectedSpace (PrimeSpectrum H) →
        (∀ I : TauCeti.HopfIdeal k H.obj,
          TauCeti.torusCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient H I) →
            I = TauCeti.HopfIdeal.augmentation k H.obj) →
        Group.IsSolvable (WithConv (H →ₐ[k] k)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro H hd hsmooth hconn hnoTorus
    let _ : Algebra.Smooth k H := (TauCeti.smoothCommHopfAlgProperty_iff _).mp hsmooth
    let _ : _root_.IsReduced H := TauCeti.isReduced_of_smooth k H
    have hH_gconn : TauCeti.geometricallyConnectedCommHopfAlgProperty k H.obj :=
      (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k H.obj).mpr hconn
    by_contra hnsolv
    have horbit := mt
      ((TauCeti.Comodule.isSolvable_iff_forall_stabilizerHopfIdeal_eq_bot_of_isClosed
        (k := k) (H := H)).mpr) hnsolv
    push Not at horbit
    rcases horbit with ⟨M, _, _, _, _, m, hm, hclosed, hP_ne⟩
    let P : TauCeti.HopfIdeal k H.obj := (k ∙ m).stabilizerHopfIdeal H
    have hm0 : m ≠ 0 := by
      rintro rfl
      rcases Module.isUnimodular_iff.mp hm with ⟨φ, hφ⟩
      simp at hφ
    let S_P := TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k)
    let P_r : TauCeti.HopfIdeal k H.obj := TauCeti.HopfIdeal.vanishingIdeal S_P
    have hP_le_Pr : P ≤ P_r := (TauCeti.HopfIdeal.le_vanishingIdeal_iff S_P P).mpr le_rfl
    let HPr := TauCeti.FiniteTypeCommHopfAlgCat.quotient H P_r
    let _ : _root_.IsReduced HPr := TauCeti.HopfIdeal.isReduced_quotient_vanishingIdeal S_P
    let _ : Algebra.Smooth k HPr := (TauCeti.smoothCommHopfAlgProperty_iff _).mp
      (TauCeti.smoothCommHopfAlgProperty_of_perfectField_of_isReduced k HPr.obj)
    let P_0 : TauCeti.HopfIdeal k H.obj := P_r.identityComponent
    have hP_le_P0 : P ≤ P_0 := hP_le_Pr.trans P_r.le_identityComponent
    have hP0_ne : P_0 ≠ ⊥ := fun h ↦ hP_ne (le_bot_iff.mp (h ▸ hP_le_P0))
    let HP0 := TauCeti.FiniteTypeCommHopfAlgCat.quotient H P_0
    let _ : Algebra.Smooth k HP0 := P_r.smooth_identityComponent
    have hP0_gconn : TauCeti.geometricallyConnectedCommHopfAlgProperty k HP0.obj :=
      P_r.geometricallyConnected_identityComponent
    let _ : ConnectedSpace (PrimeSpectrum HP0) := hP0_gconn.connectedSpace
    have hP0_noTorus : ∀ J : TauCeti.HopfIdeal k HP0.obj,
        TauCeti.torusCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient HP0 J) →
          J = TauCeti.HopfIdeal.augmentation k HP0.obj := by
      intro J hJ
      let q0 := CommHopfAlgCat.mkQuotient H.obj P_0
      have hq0 : Function.Surjective q0.hom := Ideal.Quotient.mk_surjective
      let J_H : TauCeti.HopfIdeal k H.obj := J.comapOfSurjective q0.hom hq0
      let eJ : TauCeti.FiniteTypeCommHopfAlgCat.quotient H J_H ≅
          TauCeti.FiniteTypeCommHopfAlgCat.quotient HP0 J :=
        ObjectProperty.isoMk (TauCeti.finiteTypeCommHopfAlgProperty k)
          (CommHopfAlgCat.Hom.quotientIsoOfSurjective q0 hq0 J)
      have hJH_aug : J_H = TauCeti.HopfIdeal.augmentation k H.obj :=
        hnoTorus J_H (ObjectProperty.prop_of_iso (TauCeti.torusCommHopfAlgProperty k) eJ.symm hJ)
      ext y
      rcases hq0 y with ⟨x, rfl⟩
      have hmem : x ∈ J_H ↔ q0.hom x ∈ J := TauCeti.HopfIdeal.mem_comapOfSurjective
      rw [← hmem, hJH_aug, TauCeti.HopfIdeal.mem_augmentation, TauCeti.HopfIdeal.mem_augmentation,
        CoalgHomClass.counit_comp_apply]
    have hlt :
        Module.finrank k (Derivation k HP0 (TauCeti.Bialgebra.CounitAlgebra k HP0 k)) < d := by
      rw [← hd]
      exact TauCeti.HopfIdeal.finrank_quotientLie_lt P_0 hH_gconn hP0_ne
    have hP0_solv : Group.IsSolvable (WithConv (HP0 →ₐ[k] k)) :=
      ih _ hlt HP0 rfl ((TauCeti.smoothCommHopfAlgProperty_iff _).mpr inferInstance)
        inferInstance hP0_noTorus
    have hP0_unip : ∀ g : WithConv (HP0 →ₐ[k] k), TauCeti.HopfAlgebra.IsUnipotentPoint g := by
      intro g
      let g_s := TauCeti.HopfAlgebra.Point.semisimplePart k HP0 k g
      let g_u := TauCeti.HopfAlgebra.Point.unipotentPart k HP0 k g
      have hgs_ss : TauCeti.HopfAlgebra.IsSemisimplePoint g_s :=
        (TauCeti.HopfAlgebra.isSemisimplePoint_def _).mpr
          (TauCeti.HopfAlgebra.Point.isSemisimple_pointsAction_semisimplePart k HP0 k g)
      have hgu_unip : TauCeti.HopfAlgebra.IsUnipotentPoint g_u :=
        (TauCeti.HopfAlgebra.isUnipotentPoint_def _).mpr
          (TauCeti.HopfAlgebra.Point.isUnipotent_pointsAction_unipotentPart k HP0 k g)
      rcases exists_torus_quotientPointsSubgroup_mem_of_isSolvable HP0
          ((TauCeti.smoothCommHopfAlgProperty_iff _).mpr inferInstance) inferInstance hP0_solv
          g_s hgs_ss with ⟨I_T, hI_T, hgs_mem⟩
      rw [hP0_noTorus I_T hI_T] at hgs_mem
      have hgs_one : g_s = 1 :=
        TauCeti.CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation HP0.obj
          (CommAlgCat.of k k) hgs_mem
      have hmul : g_s * g_u = g :=
        TauCeti.HopfAlgebra.Point.semisimplePart_mul_unipotentPart k HP0 k g
      rw [hgs_one, one_mul] at hmul
      rwa [← hmul]
    let HP := TauCeti.FiniteTypeCommHopfAlgCat.quotient H P
    let qP := CommHopfAlgCat.mkQuotient H.obj P
    let _ : TauCeti.Comodule k HP M := TauCeti.Comodule.Corestrict qP.hom.toCoalgHom
    have hline_P : TauCeti.Comodule.coact (R := k) (C := HP) m ∈
        LinearMap.range (TensorProduct.map (k ∙ m).subtype (LinearMap.id : HP →ₗ[k] HP)) := by
      rw [Submodule.coact_mem_range_iff_forall_matrixCoefficient_eq_zero]
      intro ψ
      have hmc : TauCeti.Comodule.matrixCoefficient (R := k) (C := HP) (ψ ∘ₗ (k ∙ m).mkQ) m =
          qP.hom (TauCeti.Comodule.matrixCoefficient (R := k) (C := H) (ψ ∘ₗ (k ∙ m).mkQ) m) := by
        rw [TauCeti.Comodule.matrixCoefficient_def, TauCeti.Comodule.matrixCoefficient_def]
        change TensorProduct.lid k HP (TensorProduct.map (ψ ∘ₗ (k ∙ m).mkQ) LinearMap.id
            (TensorProduct.map LinearMap.id qP.hom.toCoalgHom.toLinearMap
              (TauCeti.Comodule.coact (R := k) (C := H) m))) =
          qP.hom (TensorProduct.lid k H (TensorProduct.map (ψ ∘ₗ (k ∙ m).mkQ) LinearMap.id
            (TauCeti.Comodule.coact (R := k) (C := H) m)))
        induction TauCeti.Comodule.coact (R := k) (C := H) m using TensorProduct.inductionOn with
        | tmul v h =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, map_smul]
          rfl
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]
      rw [hmc]
      exact (TauCeti.FiniteTypeCommHopfAlgCat.mkQuotient_eq_zero_iff H P _).mpr
        (Submodule.matrixCoefficient_mem_stabilizerHopfIdeal (k ∙ m) ψ
          (Submodule.mem_span_singleton_self m))
    rcases TauCeti.Comodule.exists_isGroupLikeElem_coact_eq_tmul_of_mem_range hm0 hline_P with
      ⟨c, hc_gl, hc_coact⟩
    let Gcomp := TauCeti.FiniteTypeCommHopfAlgCat.componentGroupPoints HPr
    let _ : Group Gcomp := Gcomp.str
    let _ : Finite Gcomp := TauCeti.FiniteTypeCommHopfAlgCat.instFiniteComponentGroupPoints HPr
    let _ : Fintype Gcomp := Fintype.ofFinite Gcomp
    let N : ℕ := Fintype.card Gcomp
    have hN_pos : 0 < N := Fintype.card_pos
    have hc_pow_one : ∀ g : HP →ₐ[k] k, g c ^ N = 1 := by
      intro g
      let gH : WithConv (H →ₐ[k] k) :=
        TauCeti.CommHopfAlgCat.quotientPointsHom H.obj P (CommAlgCat.of k k) (toConv g)
      have hgH_P : gH ∈ S_P :=
        TauCeti.CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H.obj P
          (CommAlgCat.of k k) (toConv g)
      let gPr : WithConv (HPr →ₐ[k] k) :=
        TauCeti.CommHopfAlgCat.liftQuotientPoint H.obj P_r (CommAlgCat.of k k) gH
          (fun x hx ↦ (TauCeti.HopfIdeal.mem_vanishingIdeal S_P x).mp hx ⟨gH, hgH_P⟩)
      have hgPr_N : TauCeti.FiniteTypeCommHopfAlgCat.componentGroupPointsMk HPr (gPr ^ N) = 1 := by
        rw [map_pow]
        exact pow_card_eq_one
      rcases (TauCeti.FiniteTypeCommHopfAlgCat.componentGroupPointsMk_eq_one_iff HPr
        (gPr ^ N)).mp hgPr_N with ⟨g0', hg0'⟩
      let e0 := P_r.identityComponentQuotientIso
      let g0 : WithConv (HP0 →ₐ[k] k) := BialgHom.mapDomain e0.hom.hom g0'
      let qP_P0 := CommHopfAlgCat.quotientMapOfLe H.obj hP_le_P0
      have hg_N_eq : BialgHom.mapDomain qP_P0.hom g0 = (toConv g) ^ N := by
        apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H.obj P (CommAlgCat.of k k)
        have hLHS : TauCeti.CommHopfAlgCat.quotientPointsHom H.obj P (CommAlgCat.of k k)
            (BialgHom.mapDomain qP_P0.hom g0) =
            TauCeti.CommHopfAlgCat.quotientPointsHom H.obj P_0 (CommAlgCat.of k k) g0 := by
          rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply,
            TauCeti.CommHopfAlgCat.quotientPointsHom_apply, BialgHom.mapDomain_apply]
          apply WithConv.ofConv_injective; ext x
          change g0.ofConv ((qP ≫ qP_P0).hom x) =
            g0.ofConv ((CommHopfAlgCat.mkQuotient H.obj P_0).hom x)
          rw [CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
        have hP0_to_Pr : TauCeti.CommHopfAlgCat.quotientPointsHom H.obj P_0 (CommAlgCat.of k k) g0 =
            TauCeti.CommHopfAlgCat.quotientPointsHom H.obj P_r (CommAlgCat.of k k) (gPr ^ N) := by
          rw [← hg0', TauCeti.CommHopfAlgCat.quotientPointsHom_apply,
            TauCeti.CommHopfAlgCat.quotientPointsHom_apply,
            TauCeti.CommHopfAlgCat.quotientPointsHom_apply]
          apply WithConv.ofConv_injective; ext x
          change (BialgHom.mapDomain e0.hom.hom g0').ofConv
              ((CommHopfAlgCat.mkQuotient H.obj P_0).hom x) =
            g0'.ofConv ((CommHopfAlgCat.mkQuotient H.obj P_r ≫
              CommHopfAlgCat.mkQuotient HPr.obj
                (TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := k) (H := HPr))).hom x)
          rw [← P_r.mkQuotient_comp_identityComponentQuotientIso_hom, BialgHom.mapDomain_apply]
          rfl
        have hRHS : TauCeti.CommHopfAlgCat.quotientPointsHom H.obj P (CommAlgCat.of k k)
            ((toConv g) ^ N) =
            TauCeti.CommHopfAlgCat.quotientPointsHom H.obj P_r (CommAlgCat.of k k) (gPr ^ N) := by
          rw [map_pow, map_pow, TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint]
        rw [hLHS, hP0_to_Pr, hRHS]
      have hgN_unip : TauCeti.HopfAlgebra.IsUnipotentPoint ((toConv g) ^ N) := by
        rw [← hg_N_eq]
        exact (hP0_unip g0).mapDomain qP_P0.hom
      have hgN_c : ((toConv g) ^ N).ofConv c = 1 :=
        apply_eq_one_of_isUnipotentPoint_of_coact_eq_tmul hm0 hc_coact ((toConv g) ^ N) hgN_unip
      have hpow_c : ∀ j : ℕ, ((toConv g) ^ j).ofConv c = g c ^ j := by
        intro j
        induction j with
        | zero =>
          rw [pow_zero, pow_zero, AlgHom.convOne_apply]
          exact hc_gl.counit_eq_one
        | succ j ihj =>
          rw [pow_succ, pow_succ, AlgHom.convMul_apply, hc_gl.comul_eq_tmul_self,
            Algebra.TensorProduct.lift_tmul, ihj]
      rw [← hpow_c N]
      exact hgN_c
    rcases exists_pow_eq_one_of_forall_algHom_apply_pow_eq_one c hN_pos hc_pow_one with
      ⟨r, hr_pos, hcr⟩
    rcases Nat.exists_eq_succ_of_ne_zero hr_pos.ne' with ⟨n, rfl⟩
    let PW := powComod (k := k) (H := H) M n
    let _ := PW.addCommGroup
    let _ := PW.module
    let _ := PW.comodule
    let w : PW.carrier := tensorPowVec (k := k) (H := H) m n
    have hw_coact : TensorProduct.map LinearMap.id (Ideal.Quotient.mkₐ k P.toIdeal).toLinearMap
        (TauCeti.Comodule.coact (R := k) (C := H) w) = w ⊗ₜ[k] (1 : H ⧸ P.toIdeal) := by
      have h := map_quotient_coact_tensorPowVec (H := H) P m c hc_coact n
      rwa [hcr] at h
    have hmc_const : ∀ φ : Module.Dual k PW.carrier,
        TauCeti.Comodule.matrixCoefficient (R := k) (C := H) φ w = algebraMap k H (φ w) := by
      intro φ
      have hmem : TauCeti.Comodule.matrixCoefficient (R := k) (C := H) φ w ∈ P.coinvariants :=
        P.matrixCoefficient_mem_coinvariants_of_quotient_coact_eq_tmul_one PW.carrier φ w hw_coact
      have hconst := eq_algebraMap_counit_of_mem_coinvariants_of_isClosed_projectiveOrbit
        H m hm hclosed hmem
      rwa [TauCeti.Comodule.counit_matrixCoefficient] at hconst
    have hstab_all : ∀ g : WithConv (H →ₐ[k] k),
        TauCeti.Comodule.basePointsRepresentation (R := k) (H := H) M g m ∈ k ∙ m := by
      intro g
      have hgw : TauCeti.Comodule.basePointsRepresentation (R := k) (H :=
        H) PW.carrier g w = w := by
        rw [← sub_eq_zero]
        apply (Module.forall_dual_apply_eq_zero_iff k _).mp
        intro φ
        rw [map_sub, sub_eq_zero]
        have hdual : φ (TauCeti.Comodule.basePointsRepresentation (R := k) (H := H)
            PW.carrier g w) =
            g.ofConv (TauCeti.Comodule.matrixCoefficient (R := k) (C := H) φ w) := by
          rw [TauCeti.Comodule.basePointsRepresentation_apply, TauCeti.Comodule.endOfPoint_tmul,
            one_smul, TensorProduct.lid_comm, TauCeti.Comodule.matrixCoefficient_def]
          induction TauCeti.Comodule.coact (R := k) (C := H) w using TensorProduct.inductionOn with
          | tmul v h => simp [map_smul, smul_eq_mul, mul_comm]
          | add x y hx hy => simp [map_add, hx, hy]
        rw [hdual, hmc_const φ, AlgHom.commutes]
        rfl
      rw [basePointsRepresentation_tensorPowVec] at hgw
      exact mem_span_of_tensorPowVec_eq (H := H) hm hgw
    have hP_bot : P = ⊥ := by
      rw [Submodule.stabilizerHopfIdeal_eq_bot_iff]
      refine fun _ hx ↦ Submodule.coact_mem_range_of_forall_endOfPoint_tmul_mem_baseChange
        (K := k) _ (fun g x hx ↦ ?_) hx
      rw [TauCeti.Comodule.endOfPoint_tmul, one_smul,
        TauCeti.Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
      refine Submodule.tmul_mem_baseChange_of_mem _ ?_
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rw [map_smul]
      exact Submodule.smul_mem _ a (hstab_all (toConv g))
    exact hP_ne hP_bot

/-- Over an algebraically closed field of arbitrary characteristic, a smooth connected affine
algebraic group with no nontrivial closed torus subgroup is solvable. -/
theorem isSolvable_of_forall_torus_eq_augmentation
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : TauCeti.smoothCommHopfAlgProperty k H.obj)
    (hconn : ConnectedSpace (PrimeSpectrum H))
    (hnoTorus : ∀ I : TauCeti.HopfIdeal k H.obj,
      TauCeti.torusCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient H I) →
        I = TauCeti.HopfIdeal.augmentation k H.obj) :
    Group.IsSolvable (WithConv (H →ₐ[k] k)) :=
  isSolvable_of_forall_torus_eq_augmentation_aux
    (Module.finrank k (Derivation k H (TauCeti.Bialgebra.CounitAlgebra k H k)))
    H rfl hsmooth hconn hnoTorus

end RankZeroSolvable

section CartanAndBorel

variable {k : Type u} [Field k] [IsAlgClosed k]

private lemma connectedSpace_primeSpectrum_of_comap_surjective
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    [ConnectedSpace (PrimeSpectrum B)]
    (hsurj : Function.Surjective (PrimeSpectrum.comap f)) :
    ConnectedSpace (PrimeSpectrum A) := by
  have : Nonempty (PrimeSpectrum A) := ⟨PrimeSpectrum.comap f (Classical.arbitrary _)⟩
  rw [connectedSpace_iff_univ, ← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
  exact isConnected_univ.image (PrimeSpectrum.comap f)
    (PrimeSpectrum.continuous_comap f).continuousOn

omit [IsAlgClosed k] in
private lemma comapOfSurjective_map_mkQuotient_eq
    {H : _root_.CommHopfAlgCat.{u} k} {I J : TauCeti.HopfIdeal k H} (hIJ : I ≤ J) :
    (J.map (CommHopfAlgCat.mkQuotient H I).hom).comapOfSurjective
      (CommHopfAlgCat.mkQuotient H I).hom (CommHopfAlgCat.mkQuotient_surjective H I) = J := by
  let q := CommHopfAlgCat.mkQuotient H I
  ext x
  rw [TauCeti.HopfIdeal.mem_comapOfSurjective, ← TauCeti.HopfIdeal.mem_toIdeal,
    TauCeti.HopfIdeal.map_toIdeal]
  constructor
  · intro hx
    have hker : RingHom.ker q.hom.toAlgHom.toRingHom = I.toIdeal :=
      Ideal.Quotient.mkₐ_ker k I.toIdeal
    rcases (Ideal.mem_map_iff_of_surjective q.hom.toAlgHom.toRingHom
      (CommHopfAlgCat.mkQuotient_surjective H I)).mp hx with ⟨y, hy, hyx⟩
    have hsub : x - y ∈ I.toIdeal := by
      rw [← hker, RingHom.mem_ker, map_sub, hyx]
      exact sub_self _
    have hmem : x = (x - y) + y := by ring
    rw [hmem]
    exact J.toIdeal.add_mem (hIJ hsub) hy
  · intro hx
    exact Ideal.mem_map_of_mem _ hx

omit [IsAlgClosed k] in
/-- A torus `T` cut out by `π : H ↠ k[X]` becomes a central torus inside the identity component
`C = Z_G(T)°` of its centralizer. -/
private lemma central_torus_in_centralizer_identityComponent
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    {X : Type u} [CommGroup X]
    (π : H.obj.X →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hT_torus : TauCeti.torusCommHopfAlgProperty k
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient H (TauCeti.HopfIdeal.kerOfSurjective π hπ))) :
    let T := TauCeti.HopfIdeal.kerOfSurjective π hπ
    let J := (BialgHom.centralizerHopfIdeal π).identityComponent
    let C := TauCeti.FiniteTypeCommHopfAlgCat.quotient H J
    let T_C := T.map (CommHopfAlgCat.mkQuotient H.obj J).hom
    J ≤ T ∧
    TauCeti.torusCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient C T_C) ∧
    T_C.IsCentral := by
  intro T J C T_C
  have hJ_le_T : J ≤ T :=
    TauCeti.HopfIdeal.identityComponent_le_of_le
      (BialgHom.centralizerHopfIdeal_le_kerOfSurjective π hπ) hT_torus.geometricallyConnected
  let qJ := CommHopfAlgCat.mkQuotient H.obj J
  have hT_comap : T_C.comapOfSurjective qJ.hom (CommHopfAlgCat.mkQuotient_surjective H.obj J) = T :=
    comapOfSurjective_map_mkQuotient_eq hJ_le_T
  let eTC : TauCeti.FiniteTypeCommHopfAlgCat.quotient C T_C ≅
      TauCeti.FiniteTypeCommHopfAlgCat.quotient H T :=
    (ObjectProperty.isoMk (TauCeti.finiteTypeCommHopfAlgProperty k)
      (CommHopfAlgCat.Hom.quotientIsoOfSurjective qJ
        (CommHopfAlgCat.mkQuotient_surjective H.obj J) T_C)).symm ≪≫
      eqToIso (congrArg (TauCeti.FiniteTypeCommHopfAlgCat.quotient H) hT_comap)
  have hTC_torus : TauCeti.torusCommHopfAlgProperty k
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient C T_C) :=
    ObjectProperty.prop_of_iso (TauCeti.torusCommHopfAlgProperty k) eTC.symm hT_torus
  have hTC_cent : T_C.IsCentral := by
    rw [TauCeti.CommHopfAlgCat.isCentral_iff_forall_isCentralPoint]
    intro A t ht
    rw [TauCeti.HopfAlgebra.isCentralPoint_def]
    intro B _ _ φ g
    let tB : WithConv (C.obj →ₐ[k] B) := AlgHom.mapValue φ t
    let tH : WithConv (H.obj →ₐ[k] B) :=
      TauCeti.CommHopfAlgCat.quotientPointsHom H.obj J (CommAlgCat.of k B) tB
    let gH : WithConv (H.obj →ₐ[k] B) :=
      TauCeti.CommHopfAlgCat.quotientPointsHom H.obj J (CommAlgCat.of k B) g
    have hgH_C : gH ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj
        (BialgHom.centralizerHopfIdeal π) (CommAlgCat.of k B) := by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      have hJ_mem := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj J
        (CommAlgCat.of k B) gH).mp
        (TauCeti.CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H.obj J
          (CommAlgCat.of k B) g)
      exact hJ_mem x ((BialgHom.centralizerHopfIdeal π).le_identityComponent hx)
    have htH_T : tH ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj T
        (CommAlgCat.of k B) := by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      have htx := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff C.obj T_C A t).mp ht
        (qJ.hom x) (TauCeti.HopfIdeal.mem_map_of_mem qJ.hom hx)
      dsimp only [tH, tB]
      rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, AlgHom.mapValue_apply]
      change φ (t.ofConv (qJ.hom x)) = 0
      rw [htx, map_zero]
    rcases htH_T with ⟨t', ht'⟩
    let eD := CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso (_root_.CommHopfAlgCat.ofHom π) hπ
    let tD : WithConv (MonoidAlgebra k X →ₐ[k] B) := BialgHom.mapDomain eD.inv.hom t'
    have htD_eq : BialgHom.mapDomain π tD = tH := by
      have hcomp : _root_.CommHopfAlgCat.ofHom π ≫ eD.inv = CommHopfAlgCat.mkQuotient H.obj T :=
        CommHopfAlgCat.Hom.comp_quotientKerOfSurjectiveIso_inv (_root_.CommHopfAlgCat.ofHom π) hπ
      calc BialgHom.mapDomain π tD
          = BialgHom.mapDomain (_root_.CommHopfAlgCat.ofHom π ≫ eD.inv).hom t' :=
              (DFunLike.congr_fun (BialgHom.mapDomain_comp _ _) t').symm
        _ = BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj T).hom t' := by rw [hcomp]
        _ = tH := by
              rw [BialgHom.mapDomain_apply, ← TauCeti.CommHopfAlgCat.quotientPointsHom_apply]
              exact ht'
    have hcommH : Commute gH tH := by
      have hc := (BialgHom.mem_centralizerPointsSubgroup_iff π (CommAlgCat.of k B) gH).mp
        hgH_C (AlgHom.id k B) tD
      simpa [htD_eq] using hc
    change Commute tB g
    apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H.obj J (CommAlgCat.of k B)
    rw [map_mul, map_mul]
    exact hcommH.symm.eq
  exact ⟨hJ_le_T, hTC_torus, hTC_cent⟩

omit [IsAlgClosed k] in
private noncomputable def quotientDescendHom
    {Q C : _root_.CommHopfAlgCat.{u} k} (ι : Q ⟶ C) (Sbar : TauCeti.HopfIdeal k Q) :
    CommHopfAlgCat.quotient Q Sbar ⟶ CommHopfAlgCat.quotient C (Sbar.map ι.hom) :=
  let S_C := Sbar.map ι.hom
  let r_alg : (Q ⧸ Sbar.toIdeal) →ₐ[k] (C ⧸ S_C.toIdeal) :=
    Ideal.Quotient.liftₐ Sbar.toIdeal ((CommHopfAlgCat.mkQuotient C S_C).hom.comp ι.hom).toAlgHom
      (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_map_of_mem ι.hom hx))
  _root_.CommHopfAlgCat.ofHom
    { r_alg with
      map_smul' := fun c x ↦ map_smul r_alg c x
      counit_comp := by
        ext y
        rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
        change Coalgebra.counit (R := k) ((CommHopfAlgCat.mkQuotient C S_C).hom (ι.hom x)) =
          Coalgebra.counit (R := k) ((CommHopfAlgCat.mkQuotient Q Sbar).hom x)
        rw [CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply,
          CoalgHomClass.counit_comp_apply]
      map_comp_comul := by
        ext y
        rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
        have hι : Coalgebra.comul (R := k) (ι.hom x) =
            TensorProduct.map ι.hom.toLinearMap ι.hom.toLinearMap
              (Coalgebra.comul (R := k) x) :=
          (LinearMap.congr_fun ι.hom.map_comp_comul x).symm
        change Algebra.TensorProduct.map r_alg r_alg
            (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Sbar.toIdeal)
              (Ideal.Quotient.mkₐ k Sbar.toIdeal) (Coalgebra.comul (R := k) x)) =
          Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k S_C.toIdeal)
            (Ideal.Quotient.mkₐ k S_C.toIdeal) (Coalgebra.comul (R := k) (ι.hom x))
        rw [hι]
        induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv] }

omit [IsAlgClosed k] in
private lemma faithfullyFlat_quotientDescendHom
    {Q C : _root_.CommHopfAlgCat.{u} k} (ι : Q ⟶ C)
      (hflat_ι : ι.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (Sbar : TauCeti.HopfIdeal k Q) :
    (quotientDescendHom ι Sbar).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hff := RingHom.FaithfullyFlat.isStableUnderBaseChange.quotientMap
    ι.hom.toAlgHom.toRingHom Sbar.toIdeal hflat_ι
  have hI : Ideal.map ι.hom.toAlgHom.toRingHom Sbar.toIdeal = (Sbar.map ι.hom).toIdeal :=
    (TauCeti.HopfIdeal.map_toIdeal Sbar ι.hom).symm
  have hff' := RingHom.FaithfullyFlat.respectsIso.left _ (Ideal.quotEquivOfEq hI) hff
  have hreq : (quotientDescendHom ι Sbar).hom.toAlgHom.toRingHom =
      (Ideal.quotEquivOfEq hI).toRingHom.comp
        (Ideal.quotientMap _ ι.hom.toAlgHom.toRingHom Ideal.le_comap_map) :=
    RingHom.ext fun x ↦ by rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩; rfl
  rw [hreq]
  exact hff'

omit [IsAlgClosed k] in
private lemma kernelHopfIdeal_quotientDescendHom
    {Q C : _root_.CommHopfAlgCat.{u} k} (ι : Q ⟶ C) (Sbar : TauCeti.HopfIdeal k Q) :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (quotientDescendHom ι Sbar) =
      (TauCeti.CommHopfAlgCat.kernelHopfIdeal ι).map
        (CommHopfAlgCat.mkQuotient C (Sbar.map ι.hom)).hom := by
  let S_C := Sbar.map ι.hom
  let r := quotientDescendHom ι Sbar
  have haug : (TauCeti.HopfIdeal.augmentation k Q).map (CommHopfAlgCat.mkQuotient Q Sbar).hom =
      TauCeti.HopfIdeal.augmentation k (CommHopfAlgCat.quotient Q Sbar) := by
    ext y
    rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
    constructor
    · intro hx
      rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.map_toIdeal] at hx
      exact (Ideal.map_le_iff_le_comap.mpr fun z hz ↦ by
        rw [Ideal.mem_comap]
        change (CommHopfAlgCat.mkQuotient Q Sbar).hom z ∈
          TauCeti.HopfIdeal.augmentation k (CommHopfAlgCat.quotient Q Sbar)
        rw [TauCeti.HopfIdeal.mem_augmentation]
        change Coalgebra.counit (R := k) ((CommHopfAlgCat.mkQuotient Q Sbar).hom z) = 0
        rw [CoalgHomClass.counit_comp_apply]
        exact (TauCeti.HopfIdeal.mem_augmentation k Q).mp hz) hx
    · intro hx
      rw [TauCeti.HopfIdeal.mem_augmentation] at hx
      have hεx : Coalgebra.counit (R := k) x = 0 := by
        simpa [CoalgHomClass.counit_comp_apply] using hx
      exact TauCeti.HopfIdeal.mem_map_of_mem (CommHopfAlgCat.mkQuotient Q Sbar).hom
        ((TauCeti.HopfIdeal.mem_augmentation k Q).mpr hεx)
  have hcomp :
      (RingHomClass.toRingHom r.hom).comp
        (RingHomClass.toRingHom (CommHopfAlgCat.mkQuotient Q Sbar).hom) =
      (RingHomClass.toRingHom (CommHopfAlgCat.mkQuotient C S_C).hom).comp
        (RingHomClass.toRingHom ι.hom) := RingHom.ext fun _ ↦ rfl
  have h1 : (TauCeti.CommHopfAlgCat.kernelHopfIdeal r).toIdeal =
      Ideal.map (RingHomClass.toRingHom r.hom)
        (TauCeti.HopfIdeal.augmentation k (CommHopfAlgCat.quotient Q Sbar)).toIdeal := by
    rw [TauCeti.CommHopfAlgCat.kernelHopfIdeal_def, TauCeti.HopfIdeal.map_toIdeal]
  have h2 : (TauCeti.HopfIdeal.augmentation k (CommHopfAlgCat.quotient Q Sbar)).toIdeal =
      Ideal.map (RingHomClass.toRingHom (CommHopfAlgCat.mkQuotient Q Sbar).hom)
        (TauCeti.HopfIdeal.augmentation k Q).toIdeal := by
    rw [← haug, TauCeti.HopfIdeal.map_toIdeal]
  have h3 : ((TauCeti.CommHopfAlgCat.kernelHopfIdeal ι).map
        (CommHopfAlgCat.mkQuotient C S_C).hom).toIdeal =
      Ideal.map (RingHomClass.toRingHom (CommHopfAlgCat.mkQuotient C S_C).hom)
        (Ideal.map (RingHomClass.toRingHom ι.hom)
          (TauCeti.HopfIdeal.augmentation k Q).toIdeal) := by
    rw [TauCeti.HopfIdeal.map_toIdeal, TauCeti.CommHopfAlgCat.kernelHopfIdeal_def]
    exact congrArg (Ideal.map _)
      (TauCeti.HopfIdeal.map_toIdeal (TauCeti.HopfIdeal.augmentation k Q) ι.hom)
  have hEq : (TauCeti.CommHopfAlgCat.kernelHopfIdeal r).toIdeal =
      ((TauCeti.CommHopfAlgCat.kernelHopfIdeal ι).map
        (CommHopfAlgCat.mkQuotient C S_C).hom).toIdeal := by
    calc (TauCeti.CommHopfAlgCat.kernelHopfIdeal r).toIdeal
        = Ideal.map (RingHomClass.toRingHom r.hom)
            (Ideal.map (RingHomClass.toRingHom (CommHopfAlgCat.mkQuotient Q Sbar).hom)
              (TauCeti.HopfIdeal.augmentation k Q).toIdeal) := h1.trans (congrArg _ h2)
      _ = Ideal.map ((RingHomClass.toRingHom (CommHopfAlgCat.mkQuotient C S_C).hom).comp
              (RingHomClass.toRingHom ι.hom))
            (TauCeti.HopfIdeal.augmentation k Q).toIdeal := by rw [Ideal.map_map, hcomp]
      _ = Ideal.map (RingHomClass.toRingHom (CommHopfAlgCat.mkQuotient C S_C).hom)
            (Ideal.map (RingHomClass.toRingHom ι.hom)
              (TauCeti.HopfIdeal.augmentation k Q).toIdeal) := (Ideal.map_map _ _).symm
      _ = ((TauCeti.CommHopfAlgCat.kernelHopfIdeal ι).map
            (CommHopfAlgCat.mkQuotient C S_C).hom).toIdeal := h3.symm
  ext x
  change x ∈ (TauCeti.CommHopfAlgCat.kernelHopfIdeal r).toIdeal ↔
    x ∈ ((TauCeti.CommHopfAlgCat.kernelHopfIdeal ι).map
      (CommHopfAlgCat.mkQuotient C S_C).hom).toIdeal
  rw [hEq]

omit [IsAlgClosed k] in
/-- Base change of a faithfully flat Hopf-algebra morphism `ι : Q ⟶ C` with kernel `T_C` along a
quotient `Q ↠ Q / Sbar` yields a faithfully flat morphism `r : Q / Sbar ⟶ C / (Sbar.map ι)` whose
scheme-theoretic kernel is isomorphic to `C / T_C`. -/
private lemma exists_faithfullyFlat_quotient_extension
    (Q C : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (ι : Q.obj ⟶ C.obj) (hflat_ι : ι.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (T_C : TauCeti.HopfIdeal k C.obj) (hker_ι : TauCeti.CommHopfAlgCat.kernelHopfIdeal ι = T_C)
    (Sbar : TauCeti.HopfIdeal k Q.obj) :
    let S_C := Sbar.map ι.hom
    let Q_S := TauCeti.FiniteTypeCommHopfAlgCat.quotient Q Sbar
    let C_S := TauCeti.FiniteTypeCommHopfAlgCat.quotient C S_C
    ∃ r : Q_S.obj ⟶ C_S.obj,
      r.hom.toAlgHom.toRingHom.FaithfullyFlat ∧
      Nonempty (CommHopfAlgCat.quotient C_S.obj (TauCeti.CommHopfAlgCat.kernelHopfIdeal r) ≅
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient C T_C).obj) := by
  intro S_C Q_S C_S
  have hSC_le_TC : S_C ≤ T_C := by
    rw [← hker_ι, TauCeti.CommHopfAlgCat.kernelHopfIdeal_def]
    exact TauCeti.HopfIdeal.map_mono ι.hom (TauCeti.HopfIdeal.le_augmentation k Q.obj Sbar)
  let r : Q_S.obj ⟶ C_S.obj := quotientDescendHom ι Sbar
  have hker_r_comap : (TauCeti.CommHopfAlgCat.kernelHopfIdeal r).comapOfSurjective
      (CommHopfAlgCat.mkQuotient C.obj S_C).hom
      (CommHopfAlgCat.mkQuotient_surjective C.obj S_C) = T_C := by
    change (TauCeti.CommHopfAlgCat.kernelHopfIdeal (quotientDescendHom ι Sbar)).comapOfSurjective
      (CommHopfAlgCat.mkQuotient C.obj S_C).hom
      (CommHopfAlgCat.mkQuotient_surjective C.obj S_C) = T_C
    rw [kernelHopfIdeal_quotientDescendHom, hker_ι]
    exact comapOfSurjective_map_mkQuotient_eq hSC_le_TC
  refine ⟨r, faithfullyFlat_quotientDescendHom ι hflat_ι Sbar, ⟨?_⟩⟩
  exact (CommHopfAlgCat.Hom.quotientIsoOfSurjective (CommHopfAlgCat.mkQuotient C.obj S_C)
    (CommHopfAlgCat.mkQuotient_surjective C.obj S_C)
    (TauCeti.CommHopfAlgCat.kernelHopfIdeal r)).symm ≪≫
    eqToIso (congrArg (CommHopfAlgCat.quotient C.obj) hker_r_comap)

/-- A faithfully flat extension of a torus by a torus over an algebraically closed field is again a
torus. -/
private lemma torus_of_faithfullyFlat_torus_extension
    (Q_S C_S T_obj : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (r : Q_S.obj ⟶ C_S.obj) (hr_flat : r.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hQ_torus : TauCeti.torusCommHopfAlgProperty k Q_S)
    (hT_torus : TauCeti.torusCommHopfAlgProperty k T_obj)
    (eKer :
      CommHopfAlgCat.quotient C_S.obj (TauCeti.CommHopfAlgCat.kernelHopfIdeal r) ≅ T_obj.obj) :
    TauCeti.torusCommHopfAlgProperty k C_S := by
  let _ : Algebra.Smooth k Q_S.obj := (TauCeti.smoothCommHopfAlgProperty_iff _).mp hQ_torus.smooth
  let _ : _root_.IsReduced Q_S.obj := TauCeti.isReduced_of_smooth k Q_S.obj
  let _ : Algebra.Smooth k T_obj.obj := (TauCeti.smoothCommHopfAlgProperty_iff _).mp hT_torus.smooth
  let _ : _root_.IsReduced T_obj.obj := TauCeti.isReduced_of_smooth k T_obj.obj
  have hker_smooth : Algebra.Smooth k
      (C_S.obj ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal r).toIdeal) :=
    (TauCeti.smoothCommHopfAlgProperty_iff _).mp (ObjectProperty.prop_of_iso
      (TauCeti.smoothCommHopfAlgProperty k) eKer.symm hT_torus.smooth)
  let _ : Algebra.Smooth k C_S.obj :=
    CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal r hr_flat hker_smooth
  have hCS_gconn : TauCeti.geometricallyConnectedCommHopfAlgProperty k C_S.obj :=
    TauCeti.geometricallyConnectedCommHopfAlgProperty.of_kernel hQ_torus.geometricallyConnected r
      hr_flat (ObjectProperty.prop_of_iso (TauCeti.geometricallyConnectedCommHopfAlgProperty k)
        eKer.symm hT_torus.geometricallyConnected)
  have hQ_solv : TauCeti.geometricallySolvablePointsCommHopfAlgProperty k Q_S.obj := by
    let _ : Coalgebra.IsCocomm k Q_S.obj := hQ_torus.isCocomm k Q_S
    exact TauCeti.geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k Q_S.obj
  have hker_solv : TauCeti.geometricallySolvablePointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient C_S.obj (TauCeti.CommHopfAlgCat.kernelHopfIdeal r)) := by
    let _ : Coalgebra.IsCocomm k T_obj.obj := hT_torus.isCocomm k T_obj
    exact ObjectProperty.prop_of_iso (TauCeti.geometricallySolvablePointsCommHopfAlgProperty k)
      eKer.symm (TauCeti.geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k T_obj.obj)
  have hCS_solv : TauCeti.geometricallySolvablePointsCommHopfAlgProperty k C_S.obj := by
    rw [TauCeti.geometricallySolvablePointsCommHopfAlgProperty_iff] at hQ_solv hker_solv ⊢
    refine @Group.isSolvable_of_ker_le_range
      (WithConv (C_S.obj →ₐ[k] AlgebraicClosure k)) _
      (WithConv (CommHopfAlgCat.quotient C_S.obj (TauCeti.CommHopfAlgCat.kernelHopfIdeal r)
        →ₐ[k] AlgebraicClosure k))
      (WithConv (Q_S.obj →ₐ[k] AlgebraicClosure k)) _ _
      (TauCeti.CommHopfAlgCat.quotientPointsHom C_S.obj
        (TauCeti.CommHopfAlgCat.kernelHopfIdeal r) (CommAlgCat.of k (AlgebraicClosure k))).hom
      (BialgHom.mapDomain (A := AlgebraicClosure k) r.hom) ?_ hker_solv hQ_solv
    intro g hg
    exact (TauCeti.CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff r
      (CommAlgCat.of k (AlgebraicClosure k)) g).mp
      (by simpa [BialgHom.mapDomain_apply] using MonoidHom.mem_ker.mp hg)
  have hCS_red : TauCeti.reductiveCommHopfAlgProperty k C_S := by
    rw [TauCeti.reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation]
    refine ⟨inferInstance, hCS_gconn, ?_⟩
    let U := TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal C_S
    have hU_su := TauCeti.FiniteTypeCommHopfAlgCat.smoothUnipotent_unipotentRadical C_S
    let _ : Algebra.Smooth k (TauCeti.FiniteTypeCommHopfAlgCat.quotient C_S U) :=
      ((TauCeti.smoothUnipotentCommHopfAlgProperty_iff k _).mp hU_su).1
    let _ : _root_.IsReduced (TauCeti.FiniteTypeCommHopfAlgCat.quotient C_S U) :=
      TauCeti.isReduced_of_smooth k _
    have hss_of : ∀ (M : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k),
        TauCeti.torusCommHopfAlgProperty k M →
          ∀ q : WithConv (M →ₐ[k] k), TauCeti.HopfAlgebra.IsSemisimplePoint q := fun M hM ↦ by
      let _ : Algebra.Smooth k M.obj := (TauCeti.smoothCommHopfAlgProperty_iff _).mp hM.smooth
      let _ : _root_.IsReduced M.obj := TauCeti.isReduced_of_smooth k M.obj
      open TauCeti.DiagonalizableGroup in
      exact ((groupLikeSpannedProperty_iff_isCocomm_and_forall_isSemisimplePoint M).mp
        ((hM.split k M).groupLikeSpanned k M)).2
    have hU_pts : ∀ g : WithConv (C_S →ₐ[k] k),
        g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup C_S.obj U (CommAlgCat.of k k) →
          g = 1 := by
      rintro _ ⟨gU, rfl⟩
      let g' := TauCeti.CommHopfAlgCat.quotientPointsHom C_S.obj U (CommAlgCat.of k k) gU
      have hg_unip : TauCeti.HopfAlgebra.IsUnipotentPoint g' := by
        dsimp only [g']
        rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, ← BialgHom.mapDomain_apply]
        exact (hU_su.isUnipotentPoint gU).mapDomain (CommHopfAlgCat.mkQuotient C_S.obj U).hom
      have hgQ_one : BialgHom.mapDomain r.hom g' = 1 :=
        (hss_of Q_S hQ_torus _).eq_one_of_isUnipotent (hg_unip.mapDomain r.hom)
      rcases (TauCeti.CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff r (CommAlgCat.of k k) g').mp
          (by simpa [BialgHom.mapDomain_apply] using hgQ_one) with ⟨gk, hgk⟩
      have hgk_unip : TauCeti.HopfAlgebra.IsUnipotentPoint gk :=
        (TauCeti.HopfAlgebra.isUnipotentPoint_mapDomain_iff_of_surjective
          (CommHopfAlgCat.mkQuotient C_S.obj (TauCeti.CommHopfAlgCat.kernelHopfIdeal r)).hom
          Ideal.Quotient.mk_surjective gk).mp (by
            rw [← TauCeti.CommHopfAlgCat.quotientPointsHom_apply, hgk]; exact hg_unip)
      let eKerT := _root_.CommHopfAlgCat.ofIso eKer
      have hgt_one : BialgHom.mapDomain eKerT.symm.toBialgHom gk = 1 :=
        (hss_of T_obj hT_torus _).eq_one_of_isUnipotent (hgk_unip.mapDomain eKerT.symm.toBialgHom)
      have hgk_one : gk = 1 := (BialgEquiv.mapDomainMulEquiv (A := k) eKerT.symm).injective
        (by rw [BialgEquiv.mapDomainMulEquiv_apply, map_one]; exact hgt_one)
      change g' = 1; rw [← hgk, hgk_one, map_one]
    refine le_antisymm (TauCeti.HopfIdeal.le_augmentation k C_S.obj U) fun x hx ↦ ?_
    have hzero : Ideal.Quotient.mk U.toIdeal x = 0 := by
      apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
      intro f
      have hf1 := hU_pts _ (TauCeti.CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup
        C_S.obj U (CommAlgCat.of k k) (toConv f))
      have hfx := congrArg (fun p : WithConv (C_S →ₐ[k] k) ↦ p.ofConv x) hf1
      rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, AlgHom.convOne_apply] at hfx
      rw [map_zero, ← (TauCeti.HopfIdeal.mem_augmentation k C_S.obj).mp hx]; exact hfx
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  exact hCS_red.torus_of_geometricallySolvable hCS_solv

private lemma torus_quotient_eq_augmentation_of_isMaximalTorus
    (H Q : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (J T : TauCeti.HopfIdeal k H.obj) (hJ_le_T : J ≤ T)
    (hT : TauCeti.HopfIdeal.IsMaximalTorus k H.obj T)
    (ι : Q.obj ⟶ (TauCeti.FiniteTypeCommHopfAlgCat.quotient H J).obj)
    (hflat_ι : ι.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker_ι : TauCeti.CommHopfAlgCat.kernelHopfIdeal ι =
      T.map (CommHopfAlgCat.mkQuotient H.obj J).hom)
    (hTC_torus : TauCeti.torusCommHopfAlgProperty k
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient (TauCeti.FiniteTypeCommHopfAlgCat.quotient H J)
        (T.map (CommHopfAlgCat.mkQuotient H.obj J).hom)))
    (Sbar : TauCeti.HopfIdeal k Q.obj)
    (hSbar :
      TauCeti.torusCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient Q Sbar)) :
    Sbar = TauCeti.HopfIdeal.augmentation k Q.obj := by
  let C := TauCeti.FiniteTypeCommHopfAlgCat.quotient H J
  let qJ := CommHopfAlgCat.mkQuotient H.obj J
  have hqJ : Function.Surjective qJ.hom := CommHopfAlgCat.mkQuotient_surjective H.obj J
  let T_C : TauCeti.HopfIdeal k C.obj := T.map qJ.hom
  have hT_comap : T_C.comapOfSurjective qJ.hom hqJ = T :=
    comapOfSurjective_map_mkQuotient_eq hJ_le_T
  let S_C : TauCeti.HopfIdeal k C.obj := Sbar.map ι.hom
  have hSC_le_TC : S_C ≤ T_C := by
    change S_C ≤ T.map (CommHopfAlgCat.mkQuotient H.obj J).hom
    rw [← hker_ι, TauCeti.CommHopfAlgCat.kernelHopfIdeal_def]
    exact TauCeti.HopfIdeal.map_mono ι.hom (TauCeti.HopfIdeal.le_augmentation k Q.obj Sbar)
  rcases exists_faithfullyFlat_quotient_extension Q C ι hflat_ι T_C hker_ι Sbar with
    ⟨r, hr_flat, ⟨eKer⟩⟩
  have hCS_torus := torus_of_faithfullyFlat_torus_extension _ _ _ r hr_flat hSbar hTC_torus eKer
  let S_H : TauCeti.HopfIdeal k H.obj := S_C.comapOfSurjective qJ.hom hqJ
  let eSH : TauCeti.FiniteTypeCommHopfAlgCat.quotient H S_H ≅
      TauCeti.FiniteTypeCommHopfAlgCat.quotient C S_C :=
    ObjectProperty.isoMk (TauCeti.finiteTypeCommHopfAlgProperty k)
      (CommHopfAlgCat.Hom.quotientIsoOfSurjective qJ hqJ S_C)
  have hSH_torus : TauCeti.torusCommHopfAlgProperty k
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient H S_H) :=
    ObjectProperty.prop_of_iso (TauCeti.torusCommHopfAlgProperty k) eSH.symm hCS_torus
  have hSH_le_T : S_H ≤ T := by
    rw [← hT_comap]; intro x hx
    rw [TauCeti.HopfIdeal.mem_comapOfSurjective] at hx ⊢; exact hSC_le_TC hx
  have hSH_eq_T : S_H = T :=
    le_antisymm hSH_le_T
      (((TauCeti.HopfIdeal.isMaximalTorus_iff k H.obj T).mp hT).2 S_H hSH_torus hSH_le_T)
  have hTC_le_SC : T_C ≤ S_C := by
    intro y hy; rcases hqJ y with ⟨x, rfl⟩
    have hxT : x ∈ T := by rw [← hT_comap, TauCeti.HopfIdeal.mem_comapOfSurjective]; exact hy
    rwa [← hSH_eq_T, TauCeti.HopfIdeal.mem_comapOfSurjective] at hxT
  exact TauCeti.CommHopfAlgCat.eq_augmentation_of_kernelHopfIdeal_le_map ι hflat_ι
    (hker_ι.symm ▸ hTC_le_SC)

/-- The identity component of the centralizer of a maximal torus in a smooth affine algebraic group
over an algebraically closed field is solvable. -/
theorem isSolvable_centralizer_identityComponent_of_isMaximalTorus
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : TauCeti.smoothCommHopfAlgProperty k H.obj)
    {X : Type u} [CommGroup X]
    (π : H.obj.X →ₐc[k] MonoidAlgebra k X)
    (hπ : Function.Surjective π)
    (hT : TauCeti.HopfIdeal.IsMaximalTorus k H.obj (TauCeti.HopfIdeal.kerOfSurjective π hπ)) :
    Group.IsSolvable
      (WithConv ((TauCeti.FiniteTypeCommHopfAlgCat.quotient H
        (BialgHom.centralizerHopfIdeal π).identityComponent) →ₐ[k] k)) := by
  let _ : Algebra.Smooth k H := (TauCeti.smoothCommHopfAlgProperty_iff _).mp hsmooth
  let T : TauCeti.HopfIdeal k H.obj := TauCeti.HopfIdeal.kerOfSurjective π hπ
  have hT_torus := ((TauCeti.HopfIdeal.isMaximalTorus_iff k H.obj T).mp hT).1
  let C_id : TauCeti.HopfIdeal k H.obj := BialgHom.centralizerHopfIdeal π
  let _ : Algebra.Smooth k (TauCeti.FiniteTypeCommHopfAlgCat.quotient H C_id) :=
    (TauCeti.smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π)
  let J : TauCeti.HopfIdeal k H.obj := C_id.identityComponent
  let C := TauCeti.FiniteTypeCommHopfAlgCat.quotient H J
  let _ : Algebra.Smooth k C := C_id.smooth_identityComponent
  let _ : _root_.IsReduced C := TauCeti.isReduced_of_smooth k C
  let _ : ConnectedSpace (PrimeSpectrum C) :=
    C_id.geometricallyConnected_identityComponent.connectedSpace
  let T_C : TauCeti.HopfIdeal k C.obj := T.map (CommHopfAlgCat.mkQuotient H.obj J).hom
  rcases central_torus_in_centralizer_identityComponent H π hπ hT_torus with
    ⟨hJ_le_T, hTC_torus, hTC_cent⟩
  have hTC_norm : T_C.IsNormal := hTC_cent.isNormal
  let _ := hTC_norm.isHopfSubalgebra_coinvariants.hopfAlgebra
  let ι := TauCeti.CommHopfAlgCat.coinvariantsι hTC_norm
  let Q : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨TauCeti.CommHopfAlgCat.coinvariants hTC_norm,
      (TauCeti.finiteTypeCommHopfAlgProperty_iff _).mpr hTC_norm.finiteType_coinvariants⟩
  let _ : Algebra.FiniteType k Q.obj := hTC_norm.finiteType_coinvariants
  let _ : _root_.IsReduced Q := isReduced_of_injective ι.hom.toAlgHom.toRingHom
    (TauCeti.CommHopfAlgCat.hopfSubalgebraι_injective hTC_norm.isHopfSubalgebra_coinvariants)
  have hQ_smooth := TauCeti.smoothCommHopfAlgProperty_of_perfectField_of_isReduced k Q.obj
  have hflat_ι := TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι hTC_norm
  have hker_ι := TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq hTC_norm
  have hQ_conn : ConnectedSpace (PrimeSpectrum Q) :=
    connectedSpace_primeSpectrum_of_comap_surjective ι.hom.toAlgHom.toRingHom
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hflat_ι).2
  have hQ_solv : Group.IsSolvable (WithConv (Q →ₐ[k] k)) :=
    isSolvable_of_forall_torus_eq_augmentation Q hQ_smooth hQ_conn
      (torus_quotient_eq_augmentation_of_isMaximalTorus H Q J T hJ_le_T hT ι hflat_ι hker_ι
        hTC_torus)
  let _ : Coalgebra.IsCocomm k (TauCeti.FiniteTypeCommHopfAlgCat.quotient C T_C).obj :=
    hTC_torus.isCocomm k _
  have hTC_solv : Group.IsSolvable
      (WithConv ((TauCeti.FiniteTypeCommHopfAlgCat.quotient C T_C) →ₐ[k] k)) :=
    Group.isSolvable_of_comm mul_comm
  refine @Group.isSolvable_of_ker_le_range
    (WithConv (C →ₐ[k] k)) _
    (WithConv ((TauCeti.FiniteTypeCommHopfAlgCat.quotient C T_C) →ₐ[k] k))
    (WithConv (Q →ₐ[k] k)) _ _
    (TauCeti.CommHopfAlgCat.quotientPointsHom C.obj T_C (CommAlgCat.of k k)).hom
    (BialgHom.mapDomain (A := k) ι.hom) ?_ hTC_solv hQ_solv
  intro g hg
  have hmem := (TauCeti.CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff ι
    (CommAlgCat.of k k) g).mp (by simpa [BialgHom.mapDomain_apply] using MonoidHom.mem_ker.mp hg)
  rwa [hker_ι] at hmem

/-- Every smooth affine algebraic group over an algebraically closed field admits a maximal torus
whose centralizer identity component is contained in a Borel subgroup. -/
theorem exists_isBorelOverAlgClosed_le_centralizer_identityComponent
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : TauCeti.smoothCommHopfAlgProperty k H.obj) :
    ∃ (r : ℕ)
      (π : H.obj.X →ₐc[k] MonoidAlgebra k (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
      (hπ : Function.Surjective π)
      (B : TauCeti.HopfIdeal k H.obj),
      TauCeti.HopfIdeal.IsMaximalTorus k H.obj (TauCeti.HopfIdeal.kerOfSurjective π hπ) ∧
      TauCeti.HopfIdeal.IsBorelOverAlgClosed k H B ∧
      B ≤ (BialgHom.centralizerHopfIdeal π).identityComponent := by
  let _ : Algebra.Smooth k H := (TauCeti.smoothCommHopfAlgProperty_iff _).mp hsmooth
  rcases TauCeti.HopfIdeal.exists_isMaximalTorus H with ⟨T, hT⟩
  have hT_torus := ((TauCeti.HopfIdeal.isMaximalTorus_iff k H.obj T).mp hT).1
  rcases (TauCeti.splitTorusCommHopfAlgProperty_iff k _).mp (hT_torus.split k _) with ⟨r, ⟨e⟩⟩
  let D := TauCeti.DiagonalizableGroup.coordinateRing k
    (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))
  let eObj : (TauCeti.FiniteTypeCommHopfAlgCat.quotient H T).obj ≅ D.obj :=
    ((TauCeti.finiteTypeCommHopfAlgProperty k).ι.mapIso e).symm
  let π : H.obj.X →ₐc[k] MonoidAlgebra k (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
    (CommHopfAlgCat.mkQuotient H.obj T ≫ eObj.hom).hom
  have hπ : Function.Surjective π :=
    (ConcreteCategory.bijective_of_isIso eObj.hom).2.comp Ideal.Quotient.mk_surjective
  have hker_π : TauCeti.HopfIdeal.kerOfSurjective π hπ = T := by
    ext x; rw [TauCeti.HopfIdeal.mem_kerOfSurjective]
    change eObj.hom.hom ((CommHopfAlgCat.mkQuotient H.obj T).hom x) = 0 ↔ x ∈ T
    rw [← map_zero eObj.hom.hom, (ConcreteCategory.bijective_of_isIso eObj.hom).1.eq_iff]
    exact TauCeti.FiniteTypeCommHopfAlgCat.mkQuotient_eq_zero_iff H T x
  have hTπ : TauCeti.HopfIdeal.IsMaximalTorus k H.obj (TauCeti.HopfIdeal.kerOfSurjective π hπ) :=
    hker_π.symm ▸ hT
  let J := (BialgHom.centralizerHopfIdeal π).identityComponent
  let _ : Algebra.Smooth k
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient H (BialgHom.centralizerHopfIdeal π)) :=
    (TauCeti.smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π)
  let _ : Group.IsSolvable
      (WithConv ((TauCeti.FiniteTypeCommHopfAlgCat.quotient H J) →ₐ[k] k)) :=
    isSolvable_centralizer_identityComponent_of_isMaximalTorus H hsmooth π hπ hTπ
  have hJ_cand : TauCeti.HopfIdeal.IsBorelCandidate k H J :=
    TauCeti.HopfIdeal.IsBorelCandidate.mk
      ((TauCeti.smoothCommHopfAlgProperty_iff _).mpr
        (BialgHom.centralizerHopfIdeal π).smooth_identityComponent)
      (BialgHom.centralizerHopfIdeal π).geometricallyConnected_identityComponent
      (TauCeti.geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed _)
  rcases TauCeti.HopfIdeal.exists_minimal_isBorelCandidate_le H hJ_cand with ⟨B, hBJ, hBmin⟩
  exact ⟨r, π, hπ, B, hTπ, (TauCeti.HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr
    ⟨inferInstance, hBmin⟩, hBJ⟩

end CartanAndBorel

end AlgebraicGroup
