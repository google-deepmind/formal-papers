module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
public import TauCeti.RingTheory.MvPolynomial.Rescale

import PaperLib.RingTheory.MatrixFactorization.Basic
import PaperLib.RingTheory.MatrixFactorization.Rescale
import PaperLib.RingTheory.MatrixFactorization.Singularity.Vanishing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Equivariant Matrix Factorizations, Toric Crepant Resolutions, and Orbifold Equivalences

Semilinear group-equivariant finite-projective matrix factorizations, projective crepant toric
resolutions of diagonal abelian quotient singularities $\mathbb{C}^n / G$ with
$G \subset \mathrm{SL}_n(\mathbb{C})$, canonical chart pullbacks of $G$-invariant potentials, the
two-chart $A_1$ crepant toric fan, and the Baranovsky–Pecharich / Kawamata / Orlov / Ionov crepant
orbifold Landau–Ginzburg equivalence, together with unconditional base-case and sharpness witnesses
under standard Lean axioms.

## Main declarations

* `EquivariantMatrixFactorization`, `EquivariantMatrixFactorization.Hom`,
  `equivariantNullHomotopic`, `EquivariantMatrixFactorization.HomotopyCategory`,
  `trivialGroupEquiv`, `trivialGroupHomotopyEquiv`, `trivialGroupKaroubiEquiv`,
  `diagRescaleAction`.
* `invMonomialLattice`, `dualRayLattice`, `CrepantToricFan`, `CrepantToricFan.chartPullback`,
  `mem_invMonomialLattice_of_mem_support_invariant`, `chartPullback_add`, `chartPullback_smul`,
  `chartPullback_C`, `chartPullback_monomial`, `chartPullback_mul_of_invariant`,
  `chartPullback_pow_of_invariant`.
* `a1SignAction`, `a1SignAction_injective`, `a1SignAction_det_eq_one`, `a1CrepantToricFan`, and
  closed-form pullback lemmas on chart `0` and chart `1`.
* `baranovskyPecharich_ionov_crepant_orbifold_equivalence`, `crepant_orbifold_equivalence_a1`.
* `trivialCrepantToricFan`, `trivialGroup_crepant_orbifold_equivalence`, `nonSLFinOneAction`,
  `isEmpty_crepantToricFan_nonSL_fin_one`,
  `not_nonempty_equivalence_karoubi_smooth_vs_quadric`.

## References

* Anton Rarovskii, *Non-invertible quasihomogeneous singularities and their Landau-Ginzburg
  orbifolds*, arXiv:2405.17091 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace RingTheory.MatrixFactorization

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents TauCeti.MatrixFactorization
open TauCeti (MatrixFactorization CurvedDuplex MorphismIdeal)

/-! ### 1. Equivariant Matrix Factorizations and Homotopy Category -/

section EquivariantCategory

variable {S : Type u} [CommRing S] {G : Type v} [Group G]

/-- A **semilinear `G`-equivariant matrix factorization** of `w : S` with respect to
`ρ : G →* S ≃+* S`: a finite-projective matrix factorization `base : MatrixFactorization S w`
equipped with `ρ`-semilinear additive `G`-actions on `X₀` and `X₁` commuting with `d₀` and `d₁`. -/
structure EquivariantMatrixFactorization (ρ : G →* S ≃+* S) (w : S) where
  /-- Underlying finite-projective matrix factorization of `w` over `S`. -/
  base : MatrixFactorization S w
  /-- Additive action of `g : G` on `X₀`. -/
  act₀ (g : G) : base.obj.X₀ →+ base.obj.X₀
  /-- Additive action of `g : G` on `X₁`. -/
  act₁ (g : G) : base.obj.X₁ →+ base.obj.X₁
  /-- Semilinearity of `act₀` over `ρ`. -/
  act₀_smul (g : G) (r : S) (x : base.obj.X₀) : act₀ g (r • x) = ρ g r • act₀ g x
  /-- Semilinearity of `act₁` over `ρ`. -/
  act₁_smul (g : G) (r : S) (y : base.obj.X₁) : act₁ g (r • y) = ρ g r • act₁ g y
  /-- Identity action on `X₀`. -/
  act₀_one (x : base.obj.X₀) : act₀ 1 x = x
  /-- Multiplicativity of `act₀`. -/
  act₀_mul (g h : G) (x : base.obj.X₀) : act₀ (g * h) x = act₀ g (act₀ h x)
  /-- Identity action on `X₁`. -/
  act₁_one (y : base.obj.X₁) : act₁ 1 y = y
  /-- Multiplicativity of `act₁`. -/
  act₁_mul (g h : G) (y : base.obj.X₁) : act₁ (g * h) y = act₁ g (act₁ h y)
  /-- Equivariance of `d₀`. -/
  d₀_act₀ (g : G) (x : base.obj.X₀) :
    base.obj.d₀.hom.hom (act₀ g x) = act₁ g (base.obj.d₀.hom.hom x)
  /-- Equivariance of `d₁`. -/
  d₁_act₁ (g : G) (y : base.obj.X₁) :
    base.obj.d₁.hom.hom (act₁ g y) = act₀ g (base.obj.d₁.hom.hom y)

namespace EquivariantMatrixFactorization

variable {ρ : G →* S ≃+* S} {w : S}

/-- Morphism of `G`-equivariant matrix factorizations commuting with `act₀` and `act₁`. -/
@[ext]
structure Hom (X Y : EquivariantMatrixFactorization ρ w) where
  /-- Underlying morphism of matrix factorizations. -/
  base : X.base ⟶ Y.base
  /-- Equivariance of `f₀`. -/
  comm_act₀ (g : G) (x : X.base.obj.X₀) :
    base.hom.f₀.hom.hom (X.act₀ g x) = Y.act₀ g (base.hom.f₀.hom.hom x)
  /-- Equivariance of `f₁`. -/
  comm_act₁ (g : G) (y : X.base.obj.X₁) :
    base.hom.f₁.hom.hom (X.act₁ g y) = Y.act₁ g (base.hom.f₁.hom.hom y)

/-- Category structure on `EquivariantMatrixFactorization ρ w`. -/
instance instCategory : Category (EquivariantMatrixFactorization ρ w) where
  Hom := Hom
  id X := ⟨𝟙 X.base, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  comp {X Y Z} f f' :=
    { base := f.base ≫ f'.base
      comm_act₀ := fun g x ↦ by
        simpa [ModuleCat.hom_comp] using (congrArg f'.base.hom.f₀.hom.hom (f.comm_act₀ g x)).trans
          (f'.comm_act₀ g (f.base.hom.f₀.hom.hom x))
      comm_act₁ := fun g y ↦ by
        simpa [ModuleCat.hom_comp] using (congrArg f'.base.hom.f₁.hom.hom (f.comm_act₁ g y)).trans
          (f'.comm_act₁ g (f.base.hom.f₁.hom.hom y)) }

@[ext] theorem hom_ext {X Y : EquivariantMatrixFactorization ρ w} {f g : X ⟶ Y}
    (h : f.base = g.base) : f = g := Hom.ext h

@[simp] theorem id_base (X : EquivariantMatrixFactorization ρ w) : (𝟙 X : X ⟶ X).base = 𝟙 X.base :=
  rfl

@[simp, reassoc] theorem comp_base {X Y Z : EquivariantMatrixFactorization ρ w}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).base = f.base ≫ g.base := rfl

/-- Zero morphism in `EquivariantMatrixFactorization ρ w`. -/
instance instZeroHom (X Y : EquivariantMatrixFactorization ρ w) : Zero (X ⟶ Y) where
  zero := ⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Addition of morphisms in `EquivariantMatrixFactorization ρ w`. -/
instance instAddHom (X Y : EquivariantMatrixFactorization ρ w) : Add (X ⟶ Y) where
  add f f' := ⟨f.base + f'.base, fun g x ↦ by simp [f.comm_act₀, f'.comm_act₀],
    fun g y ↦ by simp [f.comm_act₁, f'.comm_act₁]⟩

/-- Negation of morphisms in `EquivariantMatrixFactorization ρ w`. -/
instance instNegHom (X Y : EquivariantMatrixFactorization ρ w) : Neg (X ⟶ Y) where
  neg f := ⟨-f.base, fun g x ↦ by simp [f.comm_act₀], fun g y ↦ by simp [f.comm_act₁]⟩

/-- Subtraction of morphisms in `EquivariantMatrixFactorization ρ w`. -/
instance instSubHom (X Y : EquivariantMatrixFactorization ρ w) : Sub (X ⟶ Y) where
  sub f f' := ⟨f.base - f'.base, fun g x ↦ by simp [f.comm_act₀, f'.comm_act₀],
    fun g y ↦ by simp [f.comm_act₁, f'.comm_act₁]⟩

@[simp] theorem zero_base (X Y : EquivariantMatrixFactorization ρ w) : (0 : X ⟶ Y).base = 0 := rfl

@[simp] theorem add_base {X Y : EquivariantMatrixFactorization ρ w} (f g : X ⟶ Y) :
    (f + g).base = f.base + g.base := rfl

@[simp] theorem neg_base {X Y : EquivariantMatrixFactorization ρ w} (f : X ⟶ Y) :
    (-f).base = -f.base := rfl

@[simp] theorem sub_base {X Y : EquivariantMatrixFactorization ρ w} (f g : X ⟶ Y) :
    (f - g).base = f.base - g.base := rfl

/-- Additive group structure on hom-sets of `EquivariantMatrixFactorization ρ w`. -/
instance instAddCommGroupHom (X Y : EquivariantMatrixFactorization ρ w) :
    AddCommGroup (X ⟶ Y) where
  add_assoc _ _ _ := Hom.ext (add_assoc ..)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  add_comm _ _ := Hom.ext (add_comm ..)
  sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `EquivariantMatrixFactorization ρ w` is preadditive. -/
instance instPreadditive : Preadditive (EquivariantMatrixFactorization ρ w) where
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add ..)

variable (ρ w) in
/-- Faithful additive functor forgetting the `G`-action. -/
@[expose] def forget : EquivariantMatrixFactorization ρ w ⥤ MatrixFactorization S w where
  obj X := X.base
  map f := f.base

@[simp] theorem forget_obj (X : EquivariantMatrixFactorization ρ w) : (forget ρ w).obj X = X.base :=
  rfl

@[simp] theorem forget_map {X Y : EquivariantMatrixFactorization ρ w} (f : X ⟶ Y) :
    (forget ρ w).map f = f.base := rfl

/-- Additivity of `forget`. -/
instance forget_additive : (forget ρ w).Additive where map_add := rfl

/-- Faithfulness of `forget`. -/
instance forget_faithful : (forget ρ w).Faithful where map_injective h := Hom.ext h

end EquivariantMatrixFactorization

/-- Two-sided morphism ideal of `G`-equivariantly null-homotopic morphisms in
`EquivariantMatrixFactorization ρ w`. -/
def equivariantNullHomotopic (ρ : G →* S ≃+* S) (w : S) :
    MorphismIdeal (EquivariantMatrixFactorization ρ w) where
  hom X Y :=
    { carrier := {f |
        ∃ (h₀ : X.base.obj.X₀ →ₗ[S] Y.base.obj.X₁) (h₁ : X.base.obj.X₁ →ₗ[S] Y.base.obj.X₀),
          (∀ g x, h₀ (X.act₀ g x) = Y.act₁ g (h₀ x)) ∧
          (∀ g y, h₁ (X.act₁ g y) = Y.act₀ g (h₁ y)) ∧
          f.base.hom.f₀.hom.hom =
            Y.base.obj.d₁.hom.hom.comp h₀ + h₁.comp X.base.obj.d₀.hom.hom ∧
          f.base.hom.f₁.hom.hom =
            Y.base.obj.d₀.hom.hom.comp h₁ + h₀.comp X.base.obj.d₁.hom.hom}
      zero_mem' := ⟨0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
        by change (0 : X.base.obj.X₀.obj ⟶ Y.base.obj.X₀.obj).hom = _; simp,
        by change (0 : X.base.obj.X₁.obj ⟶ Y.base.obj.X₁.obj).hom = _; simp⟩
      add_mem' := by
        rintro f f' ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩ ⟨h₀', h₁', hh₀', hh₁', hf₀', hf₁'⟩
        refine ⟨h₀ + h₀', h₁ + h₁', fun g x ↦ by simp [hh₀ g x, hh₀' g x],
          fun g y ↦ by simp [hh₁ g y, hh₁' g y], ?_, ?_⟩
        · change (f.base.hom.f₀.hom + f'.base.hom.f₀.hom).hom = _
          rw [ModuleCat.hom_add, hf₀, hf₀', LinearMap.comp_add, LinearMap.add_comp,
            add_add_add_comm]
        · change (f.base.hom.f₁.hom + f'.base.hom.f₁.hom).hom = _
          rw [ModuleCat.hom_add, hf₁, hf₁', LinearMap.comp_add, LinearMap.add_comp,
            add_add_add_comm]
      neg_mem' := by
        rintro f ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩
        refine ⟨-h₀, -h₁, fun g x ↦ by simp [hh₀ g x], fun g y ↦ by simp [hh₁ g y], ?_, ?_⟩
        · change (-f.base.hom.f₀.hom).hom = _
          rw [ModuleCat.hom_neg, hf₀, LinearMap.comp_neg, LinearMap.neg_comp, neg_add]
        · change (-f.base.hom.f₁.hom).hom = _
          rw [ModuleCat.hom_neg, hf₁, LinearMap.comp_neg, LinearMap.neg_comp, neg_add] }
  comp_mem_left := by
    rintro X Y Z k f ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩
    refine ⟨h₀.comp k.base.hom.f₀.hom.hom, h₁.comp k.base.hom.f₁.hom.hom,
      fun g x ↦ by rw [LinearMap.comp_apply, k.comm_act₀, hh₀, LinearMap.comp_apply],
      fun g y ↦ by rw [LinearMap.comp_apply, k.comm_act₁, hh₁, LinearMap.comp_apply], ?_, ?_⟩
    · have hc : k.base.hom.f₁.hom.hom.comp X.base.obj.d₀.hom.hom =
          Y.base.obj.d₀.hom.hom.comp k.base.hom.f₀.hom.hom :=
        LinearMap.ext fun x ↦ (comm₀_apply k.base x).symm
      change (k.base.hom.f₀.hom ≫ f.base.hom.f₀.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₀, LinearMap.add_comp, LinearMap.comp_assoc, hc]
    · have hc : k.base.hom.f₀.hom.hom.comp X.base.obj.d₁.hom.hom =
          Y.base.obj.d₁.hom.hom.comp k.base.hom.f₁.hom.hom :=
        LinearMap.ext fun y ↦ (comm₁_apply k.base y).symm
      change (k.base.hom.f₁.hom ≫ f.base.hom.f₁.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₁, LinearMap.add_comp, LinearMap.comp_assoc, hc]
  comp_mem_right := by
    rintro X Y Z f k ⟨h₀, h₁, hh₀, hh₁, hf₀, hf₁⟩
    refine ⟨k.base.hom.f₁.hom.hom.comp h₀, k.base.hom.f₀.hom.hom.comp h₁,
      fun g x ↦ by rw [LinearMap.comp_apply, hh₀, k.comm_act₁, LinearMap.comp_apply],
      fun g y ↦ by rw [LinearMap.comp_apply, hh₁, k.comm_act₀, LinearMap.comp_apply], ?_, ?_⟩
    · have hc : k.base.hom.f₀.hom.hom.comp Y.base.obj.d₁.hom.hom =
          Z.base.obj.d₁.hom.hom.comp k.base.hom.f₁.hom.hom :=
        LinearMap.ext fun y ↦ (comm₁_apply k.base y).symm
      change (f.base.hom.f₀.hom ≫ k.base.hom.f₀.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₀, LinearMap.comp_add, ← LinearMap.comp_assoc, hc]
    · have hc : k.base.hom.f₁.hom.hom.comp Y.base.obj.d₀.hom.hom =
          Z.base.obj.d₀.hom.hom.comp k.base.hom.f₀.hom.hom :=
        LinearMap.ext fun x ↦ (comm₀_apply k.base x).symm
      change (f.base.hom.f₁.hom ≫ k.base.hom.f₁.hom).hom = _
      simp only [ModuleCat.hom_comp, hf₁, LinearMap.comp_add, ← LinearMap.comp_assoc, hc]

@[simp, grind =]
theorem mem_equivariantNullHomotopic_iff {ρ : G →* S ≃+* S} {w : S}
    {X Y : EquivariantMatrixFactorization ρ w} {f : X ⟶ Y} :
    f ∈ (equivariantNullHomotopic ρ w).hom X Y ↔
      ∃ (h₀ : X.base.obj.X₀ →ₗ[S] Y.base.obj.X₁) (h₁ : X.base.obj.X₁ →ₗ[S] Y.base.obj.X₀),
        (∀ g x, h₀ (X.act₀ g x) = Y.act₁ g (h₀ x)) ∧
        (∀ g y, h₁ (X.act₁ g y) = Y.act₀ g (h₁ y)) ∧
        f.base.hom.f₀.hom.hom =
          Y.base.obj.d₁.hom.hom.comp h₀ + h₁.comp X.base.obj.d₀.hom.hom ∧
        f.base.hom.f₁.hom.hom =
          Y.base.obj.d₀.hom.hom.comp h₁ + h₀.comp X.base.obj.d₁.hom.hom := by
  unfold equivariantNullHomotopic; rfl

/-- Forgetting the `G`-action sends `equivariantNullHomotopic` into `nullHomotopic`. -/
theorem forget_mem_nullHomotopic_of_mem_equivariantNullHomotopic {ρ : G →* S ≃+* S} {w : S}
    {X Y : EquivariantMatrixFactorization ρ w} {f : X ⟶ Y}
    (hf : f ∈ (equivariantNullHomotopic ρ w).hom X Y) :
    f.base ∈ (nullHomotopic (S := S) (w := w)).hom X.base Y.base := by
  rcases (mem_equivariantNullHomotopic_iff.mp hf) with ⟨h₀, h₁, _, _, hf₀, hf₁⟩
  rw [mem_nullHomotopic_iff]
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom h₀), ObjectProperty.homMk (ModuleCat.ofHom h₁),
    CurvedDuplex.hom_ext ?_ ?_⟩
  · apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
    rw [CurvedDuplex.nullHomotopicMap_f₀]
    change (X.base.obj.d₀.hom ≫ ModuleCat.ofHom h₁ + ModuleCat.ofHom h₀ ≫ Y.base.obj.d₁.hom).hom = _
    rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, hf₀, add_comm]
  · apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
    rw [CurvedDuplex.nullHomotopicMap_f₁]
    change (X.base.obj.d₁.hom ≫ ModuleCat.ofHom h₀ + ModuleCat.ofHom h₁ ≫ Y.base.obj.d₀.hom).hom = _
    rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, hf₁, add_comm]

/-- The **equivariant homotopy category** `HMF^G(S, w)` of `G`-equivariant matrix factorizations. -/
abbrev EquivariantMatrixFactorization.HomotopyCategory (ρ : G →* S ≃+* S) (w : S) : Type _ :=
  (equivariantNullHomotopic ρ w).Quotient

end EquivariantCategory

section KaroubiLiftAndTrivialGroup

private def karoubiMapFunctor {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    Karoubi C ⥤ Karoubi D where
  obj P := ⟨F.obj P.X, F.map P.p, (F.map_comp P.p P.p).symm.trans (congrArg F.map P.idem)⟩
  map {P Q} f := ⟨F.map f.f, by rw [← F.map_comp f.f Q.p, ← F.map_comp P.p (f.f ≫ Q.p), f.comm]⟩
  map_id _ := by ext; rfl
  map_comp f g := by ext; exact F.map_comp f.f g.f

private def karoubiCompIso {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (η : 𝟭 C ≅ F ⋙ G) :
    𝟭 (Karoubi C) ≅ karoubiMapFunctor F ⋙ karoubiMapFunctor G :=
  NatIso.ofComponents
    (fun P ↦
      let u : P.X ⟶ G.obj (F.obj P.X) := η.hom.app P.X
      let v : G.obj (F.obj P.X) ⟶ P.X := η.inv.app P.X
      have hu : P.p ≫ u = u ≫ G.map (F.map P.p) := η.hom.naturality P.p
      have hv : G.map (F.map P.p) ≫ v = v ≫ P.p := η.inv.naturality P.p
      have huv : u ≫ v = 𝟙 P.X := η.hom_inv_id_app P.X
      have hvu : v ≫ u = 𝟙 (G.obj (F.obj P.X)) := η.inv_hom_id_app P.X
      { hom := Karoubi.Hom.mk (P.p ≫ u) (by
          change P.p ≫ (P.p ≫ u) ≫ G.map (F.map P.p) = P.p ≫ u
          rw [Category.assoc, ← hu, ← Category.assoc P.p P.p, P.idem, ← Category.assoc, P.idem])
        inv := Karoubi.Hom.mk (v ≫ P.p) (by
          change G.map (F.map P.p) ≫ (v ≫ P.p) ≫ P.p = v ≫ P.p
          rw [Category.assoc v P.p P.p, P.idem, ← Category.assoc, hv, Category.assoc, P.idem])
        hom_inv_id := by
          ext; change (P.p ≫ u) ≫ (v ≫ P.p) = P.p
          rw [Category.assoc, ← Category.assoc u v, huv, Category.id_comp, P.idem]
        inv_hom_id := by
          ext; change (v ≫ P.p) ≫ (P.p ≫ u) = G.map (F.map P.p)
          rw [Category.assoc, ← Category.assoc P.p P.p, P.idem, hu, ← Category.assoc, hvu,
            Category.id_comp] })
    (fun {P Q} f ↦ by
      ext
      let uP : P.X ⟶ G.obj (F.obj P.X) := η.hom.app P.X
      let uQ : Q.X ⟶ G.obj (F.obj Q.X) := η.hom.app Q.X
      have hnat : f.f ≫ uQ = uP ≫ G.map (F.map f.f) := η.hom.naturality f.f
      change f.f ≫ Q.p ≫ uQ = (P.p ≫ uP) ≫ G.map (F.map f.f)
      rw [← Category.assoc f.f Q.p, Karoubi.comp_p, Category.assoc, ← hnat, ← Category.assoc,
        Karoubi.p_comp])

private noncomputable def karoubiMapEquiv {C D : Type*} [Category* C] [Category* D] (e : C ≌ D) :
    Karoubi C ≌ Karoubi D :=
  CategoryTheory.Equivalence.mk (karoubiMapFunctor e.functor) (karoubiMapFunctor e.inverse)
    (karoubiCompIso e.functor e.inverse e.unitIso)
    (karoubiCompIso e.inverse e.functor e.counitIso.symm).symm

/-- Equivalence `MF^{PUnit}(S, w) ≌ MF(S, w)` for the trivial `PUnit` action. -/
@[expose]
def trivialGroupEquiv (S : Type u) [CommRing S] (w : S) :
    EquivariantMatrixFactorization (1 : PUnit.{1} →* S ≃+* S) w ≌ MatrixFactorization S w where
  functor := EquivariantMatrixFactorization.forget _ w
  inverse :=
    { obj := fun M ↦
        { base := M, act₀ := fun _ ↦ AddMonoidHom.id M.obj.X₀
          act₁ := fun _ ↦ AddMonoidHom.id M.obj.X₁
          act₀_smul := fun _ _ _ ↦ rfl, act₁_smul := fun _ _ _ ↦ rfl
          act₀_one := fun _ ↦ rfl, act₀_mul := fun _ _ _ ↦ rfl
          act₁_one := fun _ ↦ rfl, act₁_mul := fun _ _ _ ↦ rfl
          d₀_act₀ := fun _ _ ↦ rfl, d₁_act₁ := fun _ _ ↦ rfl }
      map := fun f ↦ ⟨f, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ }
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨𝟙 X.base, fun g x ↦ Subsingleton.elim g 1 ▸ X.act₀_one x,
          fun g y ↦ Subsingleton.elim g 1 ▸ X.act₁_one y⟩
        inv := ⟨𝟙 X.base, fun g x ↦ Subsingleton.elim g 1 ▸ (X.act₀_one x).symm,
          fun g y ↦ Subsingleton.elim g 1 ▸ (X.act₁_one y).symm⟩ })
    (fun f ↦ EquivariantMatrixFactorization.Hom.ext
      ((Category.comp_id f.base).trans (Category.id_comp f.base).symm))
  counitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) (fun _ ↦ by simp)
  functor_unitIso_comp _ := Category.id_comp _

/-- Additivity of `(trivialGroupEquiv S w).functor`. -/
instance trivialGroupEquiv_functor_additive (S : Type u) [CommRing S] (w : S) :
    (trivialGroupEquiv S w).functor.Additive :=
  inferInstanceAs
    (EquivariantMatrixFactorization.forget (1 : PUnit.{1} →* S ≃+* S) w).Additive

/-- Under `trivialGroupEquiv`, `equivariantNullHomotopic` is the comap of `nullHomotopic`. -/
theorem comap_trivialGroupEquiv_nullHomotopic (S : Type u) [CommRing S] (w : S) :
    equivariantNullHomotopic (1 : PUnit.{1} →* S ≃+* S) w =
      (nullHomotopic (S := S) (w := w)).comap (trivialGroupEquiv S w).functor := by
  ext X Y f
  rw [MorphismIdeal.mem_comap_hom]
  refine ⟨forget_mem_nullHomotopic_of_mem_equivariantNullHomotopic, fun hf ↦ ?_⟩
  change f.base ∈ (nullHomotopic (S := S) (w := w)).hom X.base Y.base at hf
  rw [mem_nullHomotopic_iff] at hf
  rcases hf with ⟨k₀, k₁, hk⟩
  rw [mem_equivariantNullHomotopic_iff]
  refine ⟨k₀.hom.hom, k₁.hom.hom,
    fun g x ↦ by rw [Subsingleton.elim g 1, X.act₀_one, Y.act₁_one],
    fun g y ↦ by rw [Subsingleton.elim g 1, X.act₁_one, Y.act₀_one], ?_, ?_⟩
  · simpa [ModuleCat.hom_add, ModuleCat.hom_comp, add_comm] using
      (congrArg (fun u ↦ u.f₀.hom.hom) hk).symm
  · simpa [ModuleCat.hom_add, ModuleCat.hom_comp, add_comm] using
      (congrArg (fun u ↦ u.f₁.hom.hom) hk).symm

/-- Equivalence `HMF^{PUnit}(S, w) ≌ HMF(S, w)` for the trivial group action. -/
noncomputable def trivialGroupHomotopyEquiv (S : Type u) [CommRing S] (w : S) :
    EquivariantMatrixFactorization.HomotopyCategory (1 : PUnit.{1} →* S ≃+* S) w ≌
      TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w) :=
  MorphismIdeal.mapEquivalence (trivialGroupEquiv S w)
    (equivariantNullHomotopic (1 : PUnit.{1} →* S ≃+* S) w)
    (nullHomotopic (S := S) (w := w)) (comap_trivialGroupEquiv_nullHomotopic S w)

/-- Equivalence `Karoubi (HMF^{PUnit}(S, w)) ≌ Karoubi (HMF(S, w))` for the trivial group action. -/
noncomputable def trivialGroupKaroubiEquiv (S : Type u) [CommRing S] (w : S) :
    Karoubi (EquivariantMatrixFactorization.HomotopyCategory (1 : PUnit.{1} →* S ≃+* S) w) ≌
      Karoubi (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) :=
  karoubiMapEquiv (trivialGroupHomotopyEquiv S w)

end KaroubiLiftAndTrivialGroup

section DiagonalRescaleAction

/-- **Diagonal rescaling action** on `MvPolynomial (Fin n) ℂ` induced by `χ : G →* (Fin n → ℂˣ)`. -/
noncomputable def diagRescaleAction {n : ℕ} {G : Type*} [Group G] (χ : G →* (Fin n → ℂˣ)) :
    G →* MvPolynomial (Fin n) ℂ ≃+* MvPolynomial (Fin n) ℂ where
  toFun g := (MvPolynomial.rescaleEquiv (R := ℂ) (χ g)).toRingEquiv
  map_one' := RingEquiv.ext fun p ↦ by
    simp only [map_one, AlgEquiv.coe_toRingEquiv, MvPolynomial.rescaleEquiv_apply]
    change MvPolynomial.rescale (1 : Fin n → ℂ) p = p; simp
  map_mul' g h := RingEquiv.ext fun p ↦ by
    simp only [RingAut.mul_apply, AlgEquiv.coe_toRingEquiv, MvPolynomial.rescaleEquiv_apply,
      MvPolynomial.rescale_rescale, map_mul]
    congr 1; ext i; simp [mul_comm]

theorem diagRescaleAction_def {n : ℕ} {G : Type*} [Group G] (χ : G →* (Fin n → ℂˣ)) (g : G) :
    diagRescaleAction χ g = (MvPolynomial.rescaleEquiv (R := ℂ) (χ g)).toRingEquiv := by
  unfold diagRescaleAction; rfl

@[simp, grind =] theorem diagRescaleAction_apply {n : ℕ} {G : Type*} [Group G]
    (χ : G →* (Fin n → ℂˣ)) (g : G) (p : MvPolynomial (Fin n) ℂ) :
    diagRescaleAction χ g p = MvPolynomial.rescale (fun i ↦ (χ g i : ℂ)) p := by
  simp [diagRescaleAction_def]

theorem diagRescaleAction_apply_X {n : ℕ} {G : Type*} [Group G] (χ : G →* (Fin n → ℂˣ))
    (g : G) (i : Fin n) :
    diagRescaleAction χ g (MvPolynomial.X i) = MvPolynomial.C (χ g i : ℂ) * MvPolynomial.X i := by
  simp

@[simp] theorem diagRescaleAction_one (n : ℕ) (G : Type*) [Group G] :
    diagRescaleAction (1 : G →* (Fin n → ℂˣ)) = 1 := by
  ext g : 1; apply RingEquiv.ext; intro p; rw [diagRescaleAction_apply]
  change MvPolynomial.rescale (1 : Fin n → ℂ) p = (1 : _ ≃+* _) p; simp

end DiagonalRescaleAction

/-! ### 2. Toric Crepant Resolutions and Canonical Chart Pullbacks -/

section CrepantToricFan

variable {n : ℕ} {G : Type*} [Group G]

/-- Lattice `M = (ℤ^n)^G` of `G`-invariant Laurent monomial exponents for
`χ : G →* (Fin n → ℂˣ)`. -/
def invMonomialLattice (χ : G →* (Fin n → ℂˣ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {m | ∀ g : G, ∏ i : Fin n, (χ g i : ℂ) ^ (m i) = 1}
  zero_mem' _ := by simp
  add_mem' {m₁ m₂} h₁ h₂ g := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at h₁ h₂ ⊢
    have hprod : (∏ i : Fin n, (χ g i : ℂ) ^ (m₁ i + m₂ i)) =
        (∏ i : Fin n, (χ g i : ℂ) ^ (m₁ i)) * (∏ i : Fin n, (χ g i : ℂ) ^ (m₂ i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (Units.ne_zero (χ g i)) (m₁ i) (m₂ i)
    rw [hprod, h₁ g, h₂ g, mul_one]
  neg_mem' {m} h g := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h ⊢
    have hprod : (∏ i : Fin n, (χ g i : ℂ) ^ (-m i)) = (∏ i : Fin n, (χ g i : ℂ) ^ (m i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ zpow_neg (χ g i : ℂ) (m i)
    rw [hprod, h g, inv_one]

theorem invMonomialLattice_def (χ : G →* (Fin n → ℂˣ)) :
    (invMonomialLattice χ : Set (Fin n → ℤ)) =
      {m | ∀ g : G, ∏ i : Fin n, (χ g i : ℂ) ^ (m i) = 1} := by unfold invMonomialLattice; rfl

@[simp, grind =] theorem mem_invMonomialLattice_iff {χ : G →* (Fin n → ℂˣ)} {m : Fin n → ℤ} :
    m ∈ invMonomialLattice χ ↔ ∀ g : G, ∏ i : Fin n, (χ g i : ℂ) ^ (m i) = 1 := by
  rw [← SetLike.mem_coe, invMonomialLattice_def, Set.mem_ofPred_eq]

/-- Dual ray lattice `N = Hom_ℤ(M, ℤ) ⊂ ℚ^n` for `χ : G →* (Fin n → ℂˣ)`. -/
def dualRayLattice (χ : G →* (Fin n → ℂˣ)) : AddSubgroup (Fin n → ℚ) where
  carrier := {v | ∀ m ∈ invMonomialLattice χ, ∃ z : ℤ, ∑ i : Fin n, (m i : ℚ) * v i = z}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {v₁ v₂} hv₁ hv₂ m hm := by
    obtain ⟨z₁, hz₁⟩ := hv₁ m hm; obtain ⟨z₂, hz₂⟩ := hv₂ m hm
    exact ⟨z₁ + z₂, by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hz₁, hz₂]⟩
  neg_mem' {v} hv m hm := by
    obtain ⟨z, hz⟩ := hv m hm
    exact ⟨-z, by simp [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hz]⟩

theorem dualRayLattice_def (χ : G →* (Fin n → ℂˣ)) :
    (dualRayLattice χ : Set (Fin n → ℚ)) =
      {v | ∀ m ∈ invMonomialLattice χ, ∃ z : ℤ, ∑ i : Fin n, (m i : ℚ) * v i = z} := by
  unfold dualRayLattice; rfl

@[simp, grind =] theorem mem_dualRayLattice_iff {χ : G →* (Fin n → ℂˣ)} {v : Fin n → ℚ} :
    v ∈ dualRayLattice χ ↔
      ∀ m ∈ invMonomialLattice χ, ∃ z : ℤ, ∑ i : Fin n, (m i : ℚ) * v i = z := by
  rw [← SetLike.mem_coe, dualRayLattice_def, Set.mem_ofPred_eq]

/-- A **projective crepant toric fan** resolving `ℂ^n // G` into `numCharts` smooth unimodular cones
with junior rays covering `ℚ_{≥ 0}^n` and a strictly upper-convex support function `supportFun`. -/
structure CrepantToricFan (χ : G →* (Fin n → ℂˣ)) where
  /-- Number of maximal smooth `n`-dimensional toric charts. -/
  numCharts : ℕ
  /-- The `j`-th primitive ray generator of the `α`-th maximal cone. -/
  ray (α : Fin numCharts) (j : Fin n) : Fin n → ℚ
  /-- Nonnegativity of all ray coordinates. -/
  ray_nonneg : ∀ α j i, 0 ≤ ray α j i
  /-- Crepancy condition `∑ i, ray α j i = 1`. -/
  ray_crepant : ∀ α j, ∑ i, ray α j i = 1
  /-- Membership of every ray in `dualRayLattice χ`. -/
  ray_mem_lattice : ∀ α j, ray α j ∈ dualRayLattice χ
  /-- Unimodularity of each maximal cone via a dual `ℤ`-basis in `invMonomialLattice χ`. -/
  unimodular : ∀ α, ∃ B : Matrix (Fin n) (Fin n) ℤ,
    (∀ j, (fun i ↦ B j i) ∈ invMonomialLattice χ) ∧
    ∀ j k, ∑ i, (B j i : ℚ) * ray α k i = if j = k then 1 else 0
  /-- The maximal cones cover the nonnegative orthant `ℚ_{≥ 0}^n`. -/
  support_eq_orthant : ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) →
    ∃ α, ∃ c : Fin n → ℚ, (∀ j, 0 ≤ c j) ∧ ∀ i, w i = ∑ j, c j * ray α j i
  /-- Linear pieces of a strictly upper-convex piecewise-linear support function. -/
  supportFun : Fin numCharts → (Fin n → ℚ)
  /-- Upper-convexity inequality across cones. -/
  supportFun_le : ∀ α β j, ∑ i, supportFun α i * ray α j i ≤ ∑ i, supportFun β i * ray α j i
  /-- Strict convexity: equality holds on `ray α j` iff `ray α j` is also a ray of cone `β`. -/
  supportFun_eq_iff : ∀ α β j,
    (∑ i, supportFun α i * ray α j i = ∑ i, supportFun β i * ray α j i) ↔
      ∃ k, ray β k = ray α j

/-- **Canonical toric chart pullback** `π_α^*(f)` to the `α`-th smooth chart of `F`. -/
noncomputable def CrepantToricFan.chartPullback {χ : G →* (Fin n → ℂˣ)} (F : CrepantToricFan χ)
    (α : Fin F.numCharts) (f : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ m ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun j ↦ (∑ i, (m i : ℚ) * F.ray α j i).num.toNat)
      (f.coeff m)

theorem CrepantToricFan.chartPullback_def {χ : G →* (Fin n → ℂˣ)} (F : CrepantToricFan χ)
    (α : Fin F.numCharts) (f : MvPolynomial (Fin n) ℂ) :
    F.chartPullback α f =
      ∑ m ∈ f.support,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j ↦ (∑ i, (m i : ℚ) * F.ray α j i).num.toNat)
          (f.coeff m) := by unfold CrepantToricFan.chartPullback; rfl

/-- Every exponent `m ∈ f.support` of a `G`-invariant polynomial `f` lies in
`invMonomialLattice χ`. -/
theorem mem_invMonomialLattice_of_mem_support_invariant {χ : G →* (Fin n → ℂˣ)}
    {f : MvPolynomial (Fin n) ℂ}
    (hf : ∀ g : G, MvPolynomial.rescale (fun i ↦ (χ g i : ℂ)) f = f)
    {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    (fun i ↦ (m i : ℤ)) ∈ invMonomialLattice χ := by
  rw [mem_invMonomialLattice_iff]; intro g
  have hcoeff := congrArg (fun p ↦ p.coeff m) (hf g)
  rw [MvPolynomial.coeff_rescale] at hcoeff
  have hprod : (m.prod fun i k ↦ (χ g i : ℂ) ^ k) = 1 :=
    mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hm) (hcoeff.trans (one_mul _).symm)
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)] at hprod
  simpa [zpow_natCast] using hprod

/-- For nonnegative `m ∈ invMonomialLattice χ`, `∑ i, m i * F.ray α j i` is a natural number. -/
theorem CrepantToricFan.exists_nat_pairing_of_mem_invMonomialLattice {χ : G →* (Fin n → ℂˣ)}
    (F : CrepantToricFan χ) (α : Fin F.numCharts) (j : Fin n) {m : Fin n → ℤ}
    (hm : m ∈ invMonomialLattice χ) (hm_nonneg : ∀ i, 0 ≤ m i) :
    ∃ k : ℕ, ∑ i : Fin n, (m i : ℚ) * F.ray α j i = (k : ℚ) := by
  obtain ⟨z, hz⟩ := F.ray_mem_lattice α j m hm
  have hnonneg : (0 : ℚ) ≤ ∑ i : Fin n, (m i : ℚ) * F.ray α j i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by exact_mod_cast hm_nonneg i) (F.ray_nonneg α j i)
  have hz0 : 0 ≤ z := by exact_mod_cast hz ▸ hnonneg
  exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]⟩

namespace CrepantToricFan

variable {χ : G →* (Fin n → ℂˣ)} (F : CrepantToricFan χ) (α : Fin F.numCharts)

private noncomputable def rayExpMap (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (∑ i, (m i : ℚ) * F.ray α j i).num.toNat

private theorem chartPullback_eq_sum_superset (f : MvPolynomial (Fin n) ℂ)
    {s : Finset (Fin n →₀ ℕ)} (hs : f.support ⊆ s) :
    F.chartPullback α f =
      ∑ m ∈ s, MvPolynomial.monomial (F.rayExpMap α m) (f.coeff m) :=
  (F.chartPullback_def α f).trans <| Finset.sum_subset hs fun m _ hm ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero]

@[simp] theorem chartPullback_zero : F.chartPullback α 0 = 0 := by simp [chartPullback_def]

/-- `chartPullback` preserves polynomial addition. -/
theorem chartPullback_add (f₁ f₂ : MvPolynomial (Fin n) ℂ) :
    F.chartPullback α (f₁ + f₂) = F.chartPullback α f₁ + F.chartPullback α f₂ := by
  classical
  rw [F.chartPullback_eq_sum_superset α (f₁ + f₂) MvPolynomial.support_add,
    F.chartPullback_eq_sum_superset α f₁ Finset.subset_union_left,
    F.chartPullback_eq_sum_superset α f₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hc : (f₁ + f₂).coeff m = f₁.coeff m + f₂.coeff m :=
    map_add (MvPolynomial.lcoeff ℂ m) f₁ f₂
  rw [hc, map_add]

/-- `chartPullback` preserves scalar multiplication over `ℂ`. -/
theorem chartPullback_smul (c : ℂ) (f : MvPolynomial (Fin n) ℂ) :
    F.chartPullback α (c • f) = c • F.chartPullback α f := by
  rw [F.chartPullback_eq_sum_superset α (c • f) MvPolynomial.support_smul, chartPullback_def,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [MvPolynomial.smul_monomial, AddMonoidAlgebra.coeff_smul, smul_apply]
    rfl

private theorem chartPullback_sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin n) ℂ) :
    F.chartPullback α (∑ x ∈ s, g x) = ∑ x ∈ s, F.chartPullback α (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, F.chartPullback_add, ih, Finset.sum_insert ha]

private theorem chartPullback_monomial_raw (d : Fin n →₀ ℕ) (c : ℂ) :
    F.chartPullback α (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (F.rayExpMap α d) c := by
  rw [F.chartPullback_eq_sum_superset α _ MvPolynomial.support_monomial_subset,
    Finset.sum_singleton]; simp

@[simp] theorem chartPullback_C (c : ℂ) :
    F.chartPullback α (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [← MvPolynomial.monomial_zero', F.chartPullback_monomial_raw]
  have h0 : F.rayExpMap α 0 = 0 := by ext j; simp [rayExpMap]
  rw [h0]

/-- Pullback of a nonnegative lattice monomial `m ∈ invMonomialLattice χ` has natural-number
exponents matching `∑ i, m i * F.ray α j i`. -/
theorem chartPullback_monomial {m : Fin n → ℤ} (hm : m ∈ invMonomialLattice χ)
    (hm_nonneg : ∀ i, 0 ≤ m i) (c : ℂ) :
    ∃ e : Fin n → ℕ,
      (∀ j, ∑ i : Fin n, (m i : ℚ) * F.ray α j i = (e j : ℚ)) ∧
      F.chartPullback α
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) c) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c := by
  choose e he using fun j ↦ F.exists_nat_pairing_of_mem_invMonomialLattice α j hm hm_nonneg
  refine ⟨e, he, (F.chartPullback_monomial_raw α _ c).trans
    (congrArg (fun d ↦ MvPolynomial.monomial d c) ?_)⟩
  ext j; change (∑ i : Fin n, (((m i).toNat : ℕ) : ℚ) * F.ray α j i).num.toNat = e j
  have hcast : (∑ i : Fin n, (((m i).toNat : ℕ) : ℚ) * F.ray α j i) =
      ∑ i : Fin n, (m i : ℚ) * F.ray α j i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Int.cast_natCast, Int.toNat_of_nonneg (hm_nonneg i)]
  rw [hcast, he j, Rat.num_natCast, Int.toNat_natCast]

private theorem chartPullback_monomial_of_nat_pairing {d : Fin n →₀ ℕ} {e : Fin n → ℕ}
    (he : ∀ j, ∑ i : Fin n, (d i : ℚ) * F.ray α j i = (e j : ℚ)) (c : ℂ) :
    F.chartPullback α (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c := by
  refine (F.chartPullback_monomial_raw α d c).trans
    (congrArg (fun d' ↦ MvPolynomial.monomial d' c) ?_)
  ext j; change (∑ i : Fin n, (d i : ℚ) * F.ray α j i).num.toNat = e j
  rw [he j, Rat.num_natCast, Int.toNat_natCast]

private theorem rayExpMap_add_of_mem_invMonomialLattice {d₁ d₂ : Fin n →₀ ℕ}
    (hd₁ : (fun i ↦ (d₁ i : ℤ)) ∈ invMonomialLattice χ)
    (hd₂ : (fun i ↦ (d₂ i : ℤ)) ∈ invMonomialLattice χ) :
    F.rayExpMap α (d₁ + d₂) = F.rayExpMap α d₁ + F.rayExpMap α d₂ := by
  ext j
  obtain ⟨k₁, hk₁⟩ := F.exists_nat_pairing_of_mem_invMonomialLattice α j hd₁
    (fun i ↦ Int.natCast_nonneg (d₁ i))
  obtain ⟨k₂, hk₂⟩ := F.exists_nat_pairing_of_mem_invMonomialLattice α j hd₂
    (fun i ↦ Int.natCast_nonneg (d₂ i))
  simp only [Int.cast_natCast] at hk₁ hk₂
  have hk12 : ∑ i : Fin n, ((d₁ i + d₂ i : ℕ) : ℚ) * F.ray α j i = ((k₁ + k₂ : ℕ) : ℚ) := by
    calc ∑ i : Fin n, ((d₁ i + d₂ i : ℕ) : ℚ) * F.ray α j i
        = (∑ i : Fin n, (d₁ i : ℚ) * F.ray α j i) + ∑ i : Fin n, (d₂ i : ℚ) * F.ray α j i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      _ = ((k₁ + k₂ : ℕ) : ℚ) := by rw [hk₁, hk₂]; push_cast; rfl
  change (∑ i : Fin n, ((d₁ i + d₂ i : ℕ) : ℚ) * F.ray α j i).num.toNat =
    (∑ i : Fin n, (d₁ i : ℚ) * F.ray α j i).num.toNat +
      (∑ i : Fin n, (d₂ i : ℚ) * F.ray α j i).num.toNat
  rw [hk12, hk₁, hk₂, Rat.num_natCast, Rat.num_natCast, Rat.num_natCast, Int.toNat_natCast,
    Int.toNat_natCast, Int.toNat_natCast]

/-- `chartPullback` is multiplicative on `G`-invariant polynomials. -/
theorem chartPullback_mul_of_invariant {f₁ f₂ : MvPolynomial (Fin n) ℂ}
    (hf₁ : ∀ g : G, MvPolynomial.rescale (fun i ↦ (χ g i : ℂ)) f₁ = f₁)
    (hf₂ : ∀ g : G, MvPolynomial.rescale (fun i ↦ (χ g i : ℂ)) f₂ = f₂) :
    F.chartPullback α (f₁ * f₂) = F.chartPullback α f₁ * F.chartPullback α f₂ := by
  conv_lhs => rw [f₁.as_sum, f₂.as_sum, Finset.sum_mul_sum]
  rw [F.chartPullback_sum]
  conv_rhs => rw [chartPullback_def, chartPullback_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [F.chartPullback_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, F.chartPullback_monomial_raw,
    MvPolynomial.monomial_mul_monomial, F.rayExpMap_add_of_mem_invMonomialLattice α
      (mem_invMonomialLattice_of_mem_support_invariant hf₁ hd₁)
      (mem_invMonomialLattice_of_mem_support_invariant hf₂ hd₂)]
  rfl

/-- `chartPullback` commutes with natural powers on `G`-invariant polynomials. -/
theorem chartPullback_pow_of_invariant {f : MvPolynomial (Fin n) ℂ}
    (hf : ∀ g : G, MvPolynomial.rescale (fun i ↦ (χ g i : ℂ)) f = f) (k : ℕ) :
    F.chartPullback α (f ^ k) = F.chartPullback α f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← MvPolynomial.C_1, F.chartPullback_C]
  | succ k ih =>
    rw [pow_succ, F.chartPullback_mul_of_invariant α (fun g ↦ by rw [map_pow, hf g]) hf, ih,
      pow_succ]

end CrepantToricFan

end CrepantToricFan

/-! ### 3. Explicit `A₁` Two-Chart Toric Crepant Fan and Closed-Form Pullbacks -/

section A1CrepantFan

private theorem mul_zmod2_cases :
    ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide

private theorem mul_zmod2_gen_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide

private theorem mul_zmod2_gen_sq :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide

private def zModTwoSignHom : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    rcases mul_zmod2_cases g with rfl | rfl <;> rcases mul_zmod2_cases h with rfl | rfl
    · simp
    · apply Units.ext; simp
    · apply Units.ext; simp
    · apply Units.ext; simp [mul_zmod2_gen_sq]

@[simp] private theorem zModTwoSignHom_apply (g : Multiplicative (ZMod 2)) :
    zModTwoSignHom g = if g = 1 then 1 else -1 := rfl

private theorem zModTwoSignHom_injective : Function.Injective zModTwoSignHom := by
  intro g h e
  have hv := congrArg Units.val e
  rcases mul_zmod2_cases g with rfl | rfl <;> rcases mul_zmod2_cases h with rfl | rfl
  · rfl
  · exfalso; simp at hv; norm_num at hv
  · exfalso; simp at hv; norm_num at hv
  · rfl

/-- Diagonal `ℤ/2ℤ` (`Multiplicative (ZMod 2)`) sign action flipping coordinates `i₀` and `i₁` by
`-1` and fixing all other coordinates of `ℂ^n`. -/
def a1SignAction {n : ℕ} (i₀ i₁ : Fin n) : Multiplicative (ZMod 2) →* (Fin n → ℂˣ) where
  toFun g i := if i = i₀ ∨ i = i₁ then zModTwoSignHom g else 1
  map_one' := by ext i; simp
  map_mul' g h := by
    ext i; by_cases hi : i = i₀ ∨ i = i₁
    · simp [hi, -zModTwoSignHom_apply, map_mul]
    · simp [hi]

@[simp, grind =]
theorem a1SignAction_apply {n : ℕ} (i₀ i₁ : Fin n) (g : Multiplicative (ZMod 2)) (i : Fin n) :
    a1SignAction i₀ i₁ g i = if i = i₀ ∨ i = i₁ then (if g = 1 then 1 else -1) else 1 := by
  unfold a1SignAction zModTwoSignHom; rfl

/-- `a1SignAction i₀ i₁` is faithful (`Function.Injective`). -/
theorem a1SignAction_injective {n : ℕ} (i₀ i₁ : Fin n) :
    Function.Injective (a1SignAction i₀ i₁) :=
  fun _ _ e ↦ zModTwoSignHom_injective (by simpa [a1SignAction] using congrFun e i₀)

private theorem prod_two_coords {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (u : Fin n → ℂ)
    (hu : ∀ x, x ≠ i₀ → x ≠ i₁ → u x = 1) :
    ∏ i : Fin n, u i = u i₀ * u i₁ := by
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) u
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have h1 : ∏ x ∈ (Finset.univ.erase i₀).erase i₁, u x = 1 :=
    Finset.prod_eq_one fun x hx ↦ hu x
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [h1, mul_one]

/-- When `i₀ ≠ i₁`, `a1SignAction i₀ i₁` lands in `SL_n(ℂ)` (`∏ i, χ g i = 1`). -/
theorem a1SignAction_det_eq_one {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (g : Multiplicative (ZMod 2)) :
    ∏ i : Fin n, (a1SignAction i₀ i₁ g i : ℂ) = 1 := by
  rw [prod_two_coords hne _ (fun x hx₀ hx₁ ↦ by simp [a1SignAction_apply, hx₀, hx₁])]
  by_cases hg : g = 1 <;> simp [a1SignAction_apply, hg]

private theorem neg_one_complex_zpow_eq_one_iff {z : ℤ} : (-1 : ℂ) ^ z = 1 ↔ 2 ∣ z := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨k, rfl | rfl⟩ : ∃ k : ℤ, z = 2 * k ∨ z = 2 * k + 1 := ⟨z / 2, by omega⟩
    · exact ⟨k, rfl⟩
    · exfalso
      have heq : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
          one_mul, zpow_one]
      rw [hz] at heq; norm_num at heq
  · rintro ⟨k, rfl⟩; rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

/-- For `i₀ ≠ i₁`, `m ∈ invMonomialLattice (a1SignAction i₀ i₁)` iff `2 ∣ m i₀ + m i₁`. -/
theorem mem_invMonomialLattice_a1SignAction_iff {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    {m : Fin n → ℤ} :
    m ∈ invMonomialLattice (a1SignAction i₀ i₁) ↔ 2 ∣ m i₀ + m i₁ := by
  rw [mem_invMonomialLattice_iff]
  refine ⟨fun hm ↦ ?_, fun hdvd g ↦ ?_⟩
  · have hprod := hm (Multiplicative.ofAdd 1)
    rw [prod_two_coords hne _ (fun x hx₀ hx₁ ↦ by simp [a1SignAction_apply, hx₀, hx₁])] at hprod
    simp only [a1SignAction_apply, true_or, or_true, ite_true, mul_zmod2_gen_ne_one, ite_false,
      Units.val_neg, Units.val_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)] at hprod
    exact neg_one_complex_zpow_eq_one_iff.mp hprod
  · rw [prod_two_coords hne _ (fun x hx₀ hx₁ ↦ by simp [a1SignAction_apply, hx₀, hx₁])]
    by_cases hg : g = 1
    · simp [hg]
    · simp only [a1SignAction_apply, true_or, or_true, ite_true, hg, ite_false, Units.val_neg,
        Units.val_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      exact neg_one_complex_zpow_eq_one_iff.mpr hdvd

/-- Invariance of `f` under `a1SignAction i₀ i₁` reduces to the single sign flip on `i₀, i₁`. -/
theorem forall_rescale_a1SignAction_eq_iff {n : ℕ} (i₀ i₁ : Fin n) (f : MvPolynomial (Fin n) ℂ) :
    (∀ g : Multiplicative (ZMod 2),
      MvPolynomial.rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ)) f = f) ↔
    MvPolynomial.rescale (fun i ↦ if i = i₀ ∨ i = i₁ then (-1 : ℂ) else 1) f = f := by
  have hcoe : (fun i : Fin n ↦ (a1SignAction i₀ i₁ (Multiplicative.ofAdd 1) i : ℂ)) =
      fun i ↦ if i = i₀ ∨ i = i₁ then (-1 : ℂ) else 1 := by
    ext i; by_cases hi : i = i₀ ∨ i = i₁ <;> simp [a1SignAction_apply, hi]
  refine ⟨fun h ↦ hcoe ▸ h (Multiplicative.ofAdd 1), fun h g ↦ ?_⟩
  rcases mul_zmod2_cases g with rfl | rfl
  · have hone : (fun i : Fin n ↦ (a1SignAction i₀ i₁ 1 i : ℂ)) = 1 := by ext i; simp
    rw [hone, MvPolynomial.rescale_one, AlgHom.id_apply]
  · exact hcoe.symm ▸ h

private def a1HalfRay {n : ℕ} (i₀ i₁ : Fin n) : Fin n → ℚ :=
  fun i ↦ if i = i₀ ∨ i = i₁ then 1 / 2 else 0

private def stdBasisRay {n : ℕ} (j : Fin n) : Fin n → ℚ := fun i ↦ if i = j then 1 else 0

private def a1ChartRay {n : ℕ} (a b j : Fin n) : Fin n → ℚ :=
  if j = a then a1HalfRay a b else stdBasisRay j

private theorem a1HalfRay_comm {n : ℕ} (a b : Fin n) : a1HalfRay a b = a1HalfRay b a := by
  ext i; simp [a1HalfRay, or_comm]

private theorem sum_two_coords {n : ℕ} {a b : Fin n} (hab : a ≠ b) (u : Fin n → ℚ)
    (hu : ∀ x, x ≠ a → x ≠ b → u x = 0) :
    ∑ i : Fin n, u i = u a + u b := by
  rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) u
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have h0 : ∑ x ∈ (Finset.univ.erase a).erase b, u x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ hu x
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [h0, add_zero]

private theorem sum_a1HalfRay_mul {n : ℕ} {a b : Fin n} (hab : a ≠ b) (u : Fin n → ℚ) :
    ∑ i : Fin n, u i * a1HalfRay a b i = (u a + u b) / 2 := by
  rw [sum_two_coords hab _ (fun x hxa hxb ↦ by simp [a1HalfRay, hxa, hxb])]
  simp only [a1HalfRay, true_or, or_true, ite_true]; ring

private theorem a1Chart_unimodular_aux {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      (∀ j, 2 ∣ B j a + B j b) ∧
      ∀ j k, ∑ i, (B j i : ℚ) * a1ChartRay a b k i = if j = k then 1 else 0 := by
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j i ↦
    if j = a then (if i = a then 2 else 0)
    else if j = b then (if i = b then 1 else if i = a then -1 else 0)
    else (if i = j then 1 else 0)
  refine ⟨B, fun j ↦ ?_, fun j k ↦ ?_⟩
  · by_cases hja : j = a
    · simp [B, hja, hab.symm]
    · by_cases hjb : j = b
      · simp [B, hjb, hab, hab.symm]
      · simp [B, hja, hjb, Ne.symm hja, Ne.symm hjb]
  · by_cases hka : k = a
    · rw [hka]; simp only [a1ChartRay, ite_true, sum_a1HalfRay_mul hab]
      by_cases hja : j = a
      · simp [B, hja, hab.symm]
      · by_cases hjb : j = b
        · simp [B, hjb, hab, hab.symm]
        · simp [B, hja, hjb, Ne.symm hja, Ne.symm hjb]
    · simp only [a1ChartRay, hka, ite_false, stdBasisRay, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hja : j = a
      · simp [B, hja, hka, Ne.symm hka]
      · by_cases hjb : j = b
        · by_cases hkb : k = b
          · simp [B, hjb, hkb, hab.symm]
          · simp [B, hjb, hkb, hka, Ne.symm hkb, hab.symm]
        · by_cases hjk : j = k
          · rw [← hjk]; simp [B, hja, hjb]
          · simp [B, hja, hjb, hjk, Ne.symm hjk]

private theorem a1Chart_orthant_aux {n : ℕ} {a b : Fin n} (hab : a ≠ b) {w : Fin n → ℚ}
    (hw : ∀ i, 0 ≤ w i) (hle : w a ≤ w b) :
    ∃ c : Fin n → ℚ, (∀ j, 0 ≤ c j) ∧ ∀ i, w i = ∑ j, c j * a1ChartRay a b j i := by
  refine ⟨fun j ↦ if j = a then 2 * w a else if j = b then w b - w a else w j,
    fun j ↦ by dsimp only; split_ifs <;> linarith [hw a, hw j], fun i ↦ ?_⟩
  symm
  by_cases hia : i = a
  · rw [hia, Finset.sum_eq_single a]
    · simp [a1ChartRay, a1HalfRay]; ring
    · intro j _ hja; simp [a1ChartRay, stdBasisRay, hja, Ne.symm hja]
    · intro h; exact absurd (Finset.mem_univ a) h
  · by_cases hib : i = b
    · rw [hib, sum_two_coords hab _ (fun x hxa hxb ↦ by
        simp [a1ChartRay, stdBasisRay, hxa, Ne.symm hxb])]
      simp [a1ChartRay, a1HalfRay, stdBasisRay, hab.symm]; ring
    · rw [Finset.sum_eq_single i]
      · simp [a1ChartRay, stdBasisRay, hia, hib]
      · intro j _ hji
        by_cases hja : j = a
        · simp [a1ChartRay, a1HalfRay, hja, hia, hib]
        · simp [a1ChartRay, stdBasisRay, hja, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h

private theorem a1Chart_support_aux {n : ℕ} {a b : Fin n} (hab : a ≠ b) (j : Fin n) :
    -2 * a1ChartRay a b j b ≤ -2 * a1ChartRay a b j a ∧
    (-2 * a1ChartRay a b j b = -2 * a1ChartRay a b j a ↔
      ∃ k, a1ChartRay b a k = a1ChartRay a b j) := by
  by_cases hja : j = a
  · rw [hja]; simp only [a1ChartRay, a1HalfRay, ite_true, true_or, or_true, le_refl, true_and,
      true_iff]
    exact ⟨b, by simp [a1HalfRay_comm]⟩
  · by_cases hjb : j = b
    · rw [hjb]; simp only [a1ChartRay, hab, hab.symm, ite_false, stdBasisRay, ite_true]
      refine ⟨by norm_num, fun h ↦ by norm_num at h, ?_⟩
      rintro ⟨k, hk⟩
      by_cases hkb : k = b
      · have hval := congrFun hk a; simp [a1HalfRay, stdBasisRay, hkb, hab] at hval
      · have hval := congrFun hk b; simp [stdBasisRay, hkb, Ne.symm hkb] at hval
    · simp only [a1ChartRay, hja, ite_false, stdBasisRay, Ne.symm hjb, Ne.symm hja, mul_zero,
        le_refl, true_and, true_iff]
      exact ⟨j, by simp [hjb]⟩

/-- **Explicit two-chart `A₁` crepant toric fan** resolving `ℂ^n // (ℤ/2ℤ)` for `i₀ ≠ i₁`. -/
def a1CrepantToricFan {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    CrepantToricFan (a1SignAction i₀ i₁) where
  numCharts := 2
  ray α j := if α.val = 0 then a1ChartRay i₀ i₁ j else a1ChartRay i₁ i₀ j
  ray_nonneg _ _ _ := by
    split_ifs <;> dsimp only [a1ChartRay] <;> split_ifs <;>
      dsimp only [a1HalfRay, stdBasisRay] <;> split_ifs <;> norm_num
  ray_crepant _ j := by
    have hcr : ∀ {a b : Fin n} (hab : a ≠ b), ∑ i, a1ChartRay a b j i = 1 := fun hab ↦ by
      dsimp only [a1ChartRay]; split_ifs
      · simpa using sum_a1HalfRay_mul hab (fun _ ↦ 1)
      · simp [stdBasisRay]
    split_ifs
    · exact hcr hne
    · exact hcr hne.symm
  ray_mem_lattice _ j := by
    rw [mem_dualRayLattice_iff]; intro m hm
    obtain ⟨d, hd⟩ := (mem_invMonomialLattice_a1SignAction_iff hne).mp hm
    have hlat : ∀ {a b : Fin n} (hab : a ≠ b), m a + m b = 2 * d →
        ∃ z : ℤ, ∑ i, (m i : ℚ) * a1ChartRay a b j i = z := fun {a b} hab hsum ↦ by
      dsimp only [a1ChartRay]; split_ifs
      · refine ⟨d, ?_⟩; rw [sum_a1HalfRay_mul hab]
        have hq : (m a : ℚ) + (m b : ℚ) = 2 * (d : ℚ) := by exact_mod_cast hsum
        rw [hq]; ring
      · exact ⟨m j, by simp [stdBasisRay]⟩
    split_ifs
    · exact hlat hne hd
    · exact hlat hne.symm (by linarith)
  unimodular α := by
    fin_cases α
    · obtain ⟨B, hlat, huni⟩ := a1Chart_unimodular_aux hne
      exact ⟨B, fun j ↦ (mem_invMonomialLattice_a1SignAction_iff hne).mpr (hlat j), huni⟩
    · obtain ⟨B, hlat, huni⟩ := a1Chart_unimodular_aux hne.symm
      exact ⟨B, fun j ↦ (mem_invMonomialLattice_a1SignAction_iff hne).mpr
        (by rw [add_comm]; exact hlat j), huni⟩
  support_eq_orthant w hw := by
    by_cases hle : w i₀ ≤ w i₁
    · obtain ⟨c, hc0, hcw⟩ := a1Chart_orthant_aux hne hw hle; exact ⟨0, c, hc0, hcw⟩
    · obtain ⟨c, hc0, hcw⟩ := a1Chart_orthant_aux hne.symm hw (le_of_not_ge hle)
      exact ⟨1, c, hc0, hcw⟩
  supportFun α i := if α.val = 0 then (if i = i₁ then -2 else 0) else (if i = i₀ then -2 else 0)
  supportFun_le α β j := by
    fin_cases α <;> fin_cases β
    · exact le_rfl
    · simpa [ite_mul, zero_mul] using (a1Chart_support_aux hne j).1
    · simpa [ite_mul, zero_mul] using (a1Chart_support_aux hne.symm j).1
    · exact le_rfl
  supportFun_eq_iff α β j := by
    fin_cases α <;> fin_cases β
    · exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ rfl⟩
    · simpa [ite_mul, zero_mul] using (a1Chart_support_aux hne j).2
    · simpa [ite_mul, zero_mul] using (a1Chart_support_aux hne.symm j).2
    · exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ rfl⟩

@[simp] theorem a1CrepantToricFan_numCharts {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    (a1CrepantToricFan hne).numCharts = 2 := by unfold a1CrepantToricFan; rfl

/-- `NeZero` instance enabling `0` and `1` numerals on `Fin (a1CrepantToricFan hne).numCharts`. -/
instance instNeZeroA1NumCharts {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    NeZero (a1CrepantToricFan hne).numCharts :=
  ⟨by rw [a1CrepantToricFan_numCharts]; exact Nat.succ_ne_zero 1⟩

private theorem a1CrepantToricFan_ray_zero {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (j : Fin n) :
    (a1CrepantToricFan hne).ray 0 j = a1ChartRay i₀ i₁ j := by
  unfold a1CrepantToricFan; simp

private theorem a1CrepantToricFan_ray_one {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (j : Fin n) :
    (a1CrepantToricFan hne).ray 1 j = a1ChartRay i₁ i₀ j := by
  unfold a1CrepantToricFan; simp

private theorem inv_X_sq_a1SignAction {n : ℕ} (i₀ i₁ a : Fin n) :
    ∀ g : Multiplicative (ZMod 2),
      MvPolynomial.rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ)) (MvPolynomial.X a ^ 2) =
        MvPolynomial.X a ^ 2 := by
  rw [forall_rescale_a1SignAction_eq_iff, map_pow, MvPolynomial.rescale_X]
  by_cases ha : a = i₀ ∨ a = i₁
  · simp [ha]
  · simp [ha]

private theorem a1CrepantToricFan_chartPullback_one_eq {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (f : MvPolynomial (Fin n) ℂ) :
    (a1CrepantToricFan hne).chartPullback 1 f =
      (a1CrepantToricFan hne.symm).chartPullback 0 f := by
  simp only [CrepantToricFan.chartPullback_def, a1CrepantToricFan_ray_one,
    a1CrepantToricFan_ray_zero]

@[simp] theorem a1CrepantToricFan_chartPullback_zero_X_sq_left {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 0 (MvPolynomial.X i₀ ^ 2) = MvPolynomial.X i₀ := by
  rw [MvPolynomial.X_pow_eq_monomial,
    (a1CrepantToricFan hne).chartPullback_monomial_of_nat_pairing 0 (e := Finsupp.single i₀ 1)]
  · rw [Finsupp.equivFunOnFinite_symm_coe, ← MvPolynomial.X_pow_eq_monomial, pow_one]
  · intro j
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Finsupp.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h), a1CrepantToricFan_ray_zero]
    by_cases hj : j = i₀
    · simp [a1ChartRay, a1HalfRay, hj]
    · simp [a1ChartRay, stdBasisRay, hj, Ne.symm hj]

@[simp] theorem a1CrepantToricFan_chartPullback_zero_X_pow_two_mul_left {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (k : ℕ) :
    (a1CrepantToricFan hne).chartPullback 0 (MvPolynomial.X i₀ ^ (2 * k)) =
      MvPolynomial.X i₀ ^ k := by
  rw [pow_mul, (a1CrepantToricFan hne).chartPullback_pow_of_invariant 0
    (inv_X_sq_a1SignAction i₀ i₁ i₀) k, a1CrepantToricFan_chartPullback_zero_X_sq_left]

@[simp] theorem a1CrepantToricFan_chartPullback_zero_X_sq_right {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 0 (MvPolynomial.X i₁ ^ 2) =
      MvPolynomial.X i₀ * MvPolynomial.X i₁ ^ 2 := by
  let d : Fin n →₀ ℕ := Finsupp.single i₀ 1 + Finsupp.single i₁ 2
  have hx : (MvPolynomial.X i₁ : MvPolynomial (Fin n) ℂ) ^ 2 =
      MvPolynomial.monomial (Finsupp.single i₁ 2) 1 := MvPolynomial.X_pow_eq_monomial
  rw [hx, (a1CrepantToricFan hne).chartPullback_monomial_of_nat_pairing 0 (e := ⇑d)]
  · rw [Finsupp.equivFunOnFinite_symm_coe]
    change MvPolynomial.monomial (Finsupp.single i₀ 1 + Finsupp.single i₁ 2) 1 = _
    rw [← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul_monomial, one_mul,
      ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, pow_one]
  · intro j
    rw [Finset.sum_eq_single i₁ (fun i _ hi ↦ by simp [Finsupp.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ i₁) h), a1CrepantToricFan_ray_zero]
    by_cases hj₀ : j = i₀
    · simp [d, a1ChartRay, a1HalfRay, hj₀, hne.symm]
    · by_cases hj₁ : j = i₁
      · simp [d, a1ChartRay, stdBasisRay, hj₁, hne.symm]
      · simp [d, a1ChartRay, stdBasisRay, hj₀, hj₁, Ne.symm hj₁]

@[simp] theorem a1CrepantToricFan_chartPullback_zero_X_pow_two_mul_right {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (k : ℕ) :
    (a1CrepantToricFan hne).chartPullback 0 (MvPolynomial.X i₁ ^ (2 * k)) =
      MvPolynomial.X i₀ ^ k * MvPolynomial.X i₁ ^ (2 * k) := by
  rw [pow_mul, (a1CrepantToricFan hne).chartPullback_pow_of_invariant 0
    (inv_X_sq_a1SignAction i₀ i₁ i₁) k, a1CrepantToricFan_chartPullback_zero_X_sq_right,
    mul_pow, ← pow_mul]

@[simp] theorem a1CrepantToricFan_chartPullback_zero_X_mul_X {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 0 (MvPolynomial.X i₀ * MvPolynomial.X i₁) =
      MvPolynomial.X i₀ * MvPolynomial.X i₁ := by
  let d : Fin n →₀ ℕ := Finsupp.single i₀ 1 + Finsupp.single i₁ 1
  have hx : (MvPolynomial.X i₀ * MvPolynomial.X i₁ : MvPolynomial (Fin n) ℂ) =
      MvPolynomial.monomial d 1 := by
    change _ = MvPolynomial.monomial (Finsupp.single i₀ 1 + Finsupp.single i₁ 1) 1
    rw [← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.X_pow_eq_monomial,
      ← MvPolynomial.X_pow_eq_monomial, pow_one, pow_one]
  rw [hx, (a1CrepantToricFan hne).chartPullback_monomial_of_nat_pairing 0 (e := ⇑d)]
  · rw [Finsupp.equivFunOnFinite_symm_coe]
  · intro j
    rw [sum_two_coords hne _ (fun x hx₀ hx₁ ↦ by simp [d, hx₀, hx₁]), a1CrepantToricFan_ray_zero]
    by_cases hj₀ : j = i₀
    · simp [d, a1ChartRay, a1HalfRay, hj₀, hne, hne.symm]; norm_num
    · by_cases hj₁ : j = i₁
      · simp [d, a1ChartRay, stdBasisRay, hj₁, hne, hne.symm]
      · simp [d, a1ChartRay, stdBasisRay, hj₀, hj₁, Ne.symm hj₀, Ne.symm hj₁]

@[simp] theorem a1CrepantToricFan_chartPullback_zero_X_other {n : ℕ} {i₀ i₁ j : Fin n}
    (hne : i₀ ≠ i₁) (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 0 (MvPolynomial.X j) = MvPolynomial.X j := by
  have hx : (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) =
      MvPolynomial.monomial (Finsupp.single j 1) 1 := by
    rw [← MvPolynomial.X_pow_eq_monomial, pow_one]
  rw [hx, (a1CrepantToricFan hne).chartPullback_monomial_of_nat_pairing 0 (e := Finsupp.single j 1)]
  · rw [Finsupp.equivFunOnFinite_symm_coe]
  · intro k
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Finsupp.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ j) h), a1CrepantToricFan_ray_zero]
    by_cases hk₀ : k = i₀
    · simp [a1ChartRay, a1HalfRay, hk₀, hj₀, hj₁, Ne.symm hj₀]
    · by_cases hkj : k = j
      · simp [a1ChartRay, stdBasisRay, hj₀, hkj]
      · simp [a1ChartRay, stdBasisRay, hk₀, hkj, Ne.symm hkj]

@[simp] theorem a1CrepantToricFan_chartPullback_one_X_sq_left {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 1 (MvPolynomial.X i₀ ^ 2) =
      MvPolynomial.X i₀ ^ 2 * MvPolynomial.X i₁ := by
  rw [a1CrepantToricFan_chartPullback_one_eq, a1CrepantToricFan_chartPullback_zero_X_sq_right,
    mul_comm]

@[simp] theorem a1CrepantToricFan_chartPullback_one_X_pow_two_mul_left {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (k : ℕ) :
    (a1CrepantToricFan hne).chartPullback 1 (MvPolynomial.X i₀ ^ (2 * k)) =
      MvPolynomial.X i₀ ^ (2 * k) * MvPolynomial.X i₁ ^ k := by
  rw [a1CrepantToricFan_chartPullback_one_eq,
    a1CrepantToricFan_chartPullback_zero_X_pow_two_mul_right, mul_comm]

@[simp] theorem a1CrepantToricFan_chartPullback_one_X_sq_right {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 1 (MvPolynomial.X i₁ ^ 2) = MvPolynomial.X i₁ := by
  rw [a1CrepantToricFan_chartPullback_one_eq, a1CrepantToricFan_chartPullback_zero_X_sq_left]

@[simp] theorem a1CrepantToricFan_chartPullback_one_X_pow_two_mul_right {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (k : ℕ) :
    (a1CrepantToricFan hne).chartPullback 1 (MvPolynomial.X i₁ ^ (2 * k)) =
      MvPolynomial.X i₁ ^ k := by
  rw [a1CrepantToricFan_chartPullback_one_eq,
    a1CrepantToricFan_chartPullback_zero_X_pow_two_mul_left]

@[simp] theorem a1CrepantToricFan_chartPullback_one_X_mul_X {n : ℕ} {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 1 (MvPolynomial.X i₀ * MvPolynomial.X i₁) =
      MvPolynomial.X i₀ * MvPolynomial.X i₁ := by
  rw [a1CrepantToricFan_chartPullback_one_eq, mul_comm (MvPolynomial.X i₀),
    a1CrepantToricFan_chartPullback_zero_X_mul_X, mul_comm]

@[simp] theorem a1CrepantToricFan_chartPullback_one_X_other {n : ℕ} {i₀ i₁ j : Fin n}
    (hne : i₀ ≠ i₁) (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) :
    (a1CrepantToricFan hne).chartPullback 1 (MvPolynomial.X j) = MvPolynomial.X j := by
  rw [a1CrepantToricFan_chartPullback_one_eq,
    a1CrepantToricFan_chartPullback_zero_X_other hne.symm hj₁ hj₀]

end A1CrepantFan

/-! ### 4. Crepant Toric Orbifold Landau–Ginzburg Equivalence -/

section CrepantOrbifoldEquivalence

/-- **Baranovsky–Pecharich / Kawamata / Orlov / Ionov Crepant Toric Orbifold Equivalence**
(Kawamata, *J. Math. Sci. Univ. Tokyo* 12 (2005), 211–231; Baranovsky–Pecharich, *Cent. Eur. J.
Math.* 8 (2010), 1–14; Orlov, *Math. Ann.* 353 (2012), 95–108; Ionov, *J. Pure Appl. Algebra* 227
(2023)): for a faithful diagonal `SL_n(ℂ)` action `χ` of a finite abelian group `G`, a projective
crepant toric fan `F : CrepantToricFan χ`, and a `G`-invariant polynomial `f` with `f(0) = 0` and
isolated critical point at `0`, if `F.chartPullback α₀ f` has an isolated critical point at `0` on
chart `α₀` and all other charts `α ≠ α₀` have no critical points, then `Karoubi (HMF)` of
`F.chartPullback α₀ f` is equivalent to `Karoubi (HMF^G)` of `f`. -/
megatheorem baranovskyPecharich_ionov_crepant_orbifold_equivalence
    {n : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* (Fin n → ℂˣ)) (hχ_inj : Function.Injective χ)
    (hχ_sl : ∀ g : G, ∏ i : Fin n, (χ g i : ℂ) = 1)
    (F : CrepantToricFan χ)
    (f : MvPolynomial (Fin n) ℂ)
    (hf_inv : ∀ g : G, MvPolynomial.rescale (fun i ↦ (χ g i : ℂ)) f = f)
    (hf_zero : MvPolynomial.eval 0 f = 0)
    (hf_iso : ∀ x : Fin n → ℂ,
      (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i f) = 0) ↔ x = 0)
    (α₀ : Fin F.numCharts)
    (hα₀_iso : ∀ x : Fin n → ℂ,
      (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i (F.chartPullback α₀ f)) = 0) ↔ x = 0)
    (hother_smooth : ∀ α : Fin F.numCharts, α ≠ α₀ →
      ∀ x : Fin n → ℂ,
        ∃ i, MvPolynomial.eval x (MvPolynomial.pderiv i (F.chartPullback α f)) ≠ 0) :
    Nonempty (CategoryTheory.Equivalence
      (CategoryTheory.Idempotents.Karoubi
        (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin n) ℂ)
          (w := F.chartPullback α₀ f)))
      (CategoryTheory.Idempotents.Karoubi
        (EquivariantMatrixFactorization.HomotopyCategory (diagRescaleAction χ) f)))

/-- **`A₁` Crepant Orbifold Equivalence**: specialization to `a1SignAction i₀ i₁` and
`a1CrepantToricFan hne` at chart `0`. -/
@[megatheorem_corollary]
theorem crepant_orbifold_equivalence_a1 {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (f : MvPolynomial (Fin n) ℂ)
    (hf_inv : ∀ g : Multiplicative (ZMod 2),
      MvPolynomial.rescale (fun i ↦ (a1SignAction i₀ i₁ g i : ℂ)) f = f)
    (hf_zero : MvPolynomial.eval 0 f = 0)
    (hf_iso : ∀ x : Fin n → ℂ,
      (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i f) = 0) ↔ x = 0)
    (h0_iso : ∀ x : Fin n → ℂ,
      (∀ i, MvPolynomial.eval x
        (MvPolynomial.pderiv i ((a1CrepantToricFan hne).chartPullback 0 f)) = 0) ↔ x = 0)
    (h1_smooth : ∀ x : Fin n → ℂ,
      ∃ i, MvPolynomial.eval x
        (MvPolynomial.pderiv i ((a1CrepantToricFan hne).chartPullback 1 f)) ≠ 0) :
    Nonempty (CategoryTheory.Equivalence
      (CategoryTheory.Idempotents.Karoubi
        (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin n) ℂ)
          (w := (a1CrepantToricFan hne).chartPullback 0 f)))
      (CategoryTheory.Idempotents.Karoubi
        (EquivariantMatrixFactorization.HomotopyCategory
          (diagRescaleAction (a1SignAction i₀ i₁)) f))) :=
  baranovskyPecharich_ionov_crepant_orbifold_equivalence
    (a1SignAction i₀ i₁) (a1SignAction_injective i₀ i₁) (a1SignAction_det_eq_one hne)
    (a1CrepantToricFan hne) f hf_inv hf_zero hf_iso 0 h0_iso
    (fun α hα ↦ by
      have hv0 : (0 : Fin (a1CrepantToricFan hne).numCharts).val = 0 := by
        change 0 % (a1CrepantToricFan hne).numCharts = 0; rw [a1CrepantToricFan_numCharts]
      have hv1 : (1 : Fin (a1CrepantToricFan hne).numCharts).val = 1 := by
        change 1 % (a1CrepantToricFan hne).numCharts = 1; rw [a1CrepantToricFan_numCharts]
      have hlt : α.val < 2 := α.isLt.trans_eq (a1CrepantToricFan_numCharts hne)
      have hne0 : α.val ≠ 0 := fun h0 ↦ hα (Fin.ext (h0.trans hv0.symm))
      have hα1 : α = 1 := Fin.ext (by omega)
      rwa [hα1])

end CrepantOrbifoldEquivalence

/-! ### 5. Unconditional Base Case and Hypothesis-Sharpness Witnesses -/

section BaseCaseAndSharpness

/-- Trivial single-chart crepant toric fan on `ℂ^n` for `PUnit`. -/
def trivialCrepantToricFan (n : ℕ) : CrepantToricFan (1 : PUnit.{1} →* (Fin n → ℂˣ)) where
  numCharts := 1
  ray _ j i := if i = j then 1 else 0
  ray_nonneg _ _ _ := by split_ifs <;> norm_num
  ray_crepant _ j := by simp
  ray_mem_lattice _ j := by rw [mem_dualRayLattice_iff]; intro m _; exact ⟨m j, by simp⟩
  unimodular _ :=
    ⟨1, fun _ ↦ by simp [mem_invMonomialLattice_iff], fun j k ↦ by simp [Matrix.one_apply, eq_comm]⟩
  support_eq_orthant w hw := ⟨0, w, hw, fun _ ↦ by simp⟩
  supportFun _ _ := 0
  supportFun_le _ _ _ := by simp
  supportFun_eq_iff _ _ j := ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ rfl⟩

@[simp] theorem trivialCrepantToricFan_numCharts (n : ℕ) :
    (trivialCrepantToricFan n).numCharts = 1 := by unfold trivialCrepantToricFan; rfl

/-- `NeZero` instance enabling `0` numeral on `Fin (trivialCrepantToricFan n).numCharts`. -/
instance instNeZeroTrivialNumCharts (n : ℕ) : NeZero (trivialCrepantToricFan n).numCharts :=
  ⟨by rw [trivialCrepantToricFan_numCharts]; exact Nat.succ_ne_zero 0⟩

@[simp] theorem trivialCrepantToricFan_chartPullback (n : ℕ) (f : MvPolynomial (Fin n) ℂ) :
    (trivialCrepantToricFan n).chartPullback 0 f = f := by
  rw [CrepantToricFan.chartPullback_def]
  have hr : ∀ j : Fin n, (trivialCrepantToricFan n).ray 0 j =
      fun i ↦ if i = j then (1 : ℚ) else 0 := fun _ ↦ by unfold trivialCrepantToricFan; rfl
  have hsum :
      (∑ m ∈ f.support,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j ↦
            (∑ i, (m i : ℚ) * (trivialCrepantToricFan n).ray 0 j i).num.toNat)
          (f.coeff m)) =
      ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) := by
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (fun d ↦ MvPolynomial.monomial d (f.coeff m)) ?_
    ext j; simp [hr, Rat.num_natCast]
  rw [hsum, ← f.as_sum]

/-- **Unconditional trivial-group base case** of the crepant orbifold equivalence under standard
Lean axioms. -/
theorem trivialGroup_crepant_orbifold_equivalence (n : ℕ) (f : MvPolynomial (Fin n) ℂ) :
    (trivialCrepantToricFan n).chartPullback 0 f = f ∧
    Nonempty (CategoryTheory.Equivalence
      (CategoryTheory.Idempotents.Karoubi
        (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin n) ℂ)
          (w := (trivialCrepantToricFan n).chartPullback 0 f)))
      (CategoryTheory.Idempotents.Karoubi
        (EquivariantMatrixFactorization.HomotopyCategory
          (diagRescaleAction (1 : PUnit.{1} →* (Fin n → ℂˣ))) f))) := by
  have hp : (trivialCrepantToricFan n).chartPullback 0 f = f :=
    trivialCrepantToricFan_chartPullback n f
  refine ⟨hp, ?_⟩
  have hcomap : ∀ {w₁ w₂ : MvPolynomial (Fin n) ℂ} (h : w₁ = w₂),
      nullHomotopic (S := MvPolynomial (Fin n) ℂ) (w := w₁) =
        (nullHomotopic (S := MvPolynomial (Fin n) ℂ) (w := w₂)).comap
          (castEquiv (S := MvPolynomial (Fin n) ℂ) h).functor := by
    rintro _ _ rfl; simp [MorphismIdeal.comap_id]
  let eCast := MorphismIdeal.mapEquivalence (castEquiv (S := MvPolynomial (Fin n) ℂ) hp) _ _
    (hcomap hp)
  rw [diagRescaleAction_one n PUnit.{1}]
  exact ⟨karoubiMapEquiv
    (eCast.trans (trivialGroupHomotopyEquiv (MvPolynomial (Fin n) ℂ) f).symm)⟩

/-- Faithful reflection action of `ℤ/2ℤ` on `ℂ¹` (`det = -1 ≠ 1`). -/
def nonSLFinOneAction : Multiplicative (ZMod 2) →* (Fin 1 → ℂˣ) where
  toFun g _ := zModTwoSignHom g
  map_one' := by ext i; simp
  map_mul' g h := by ext i; simp [-zModTwoSignHom_apply, map_mul]

/-- `nonSLFinOneAction` is faithful (`Function.Injective`) with determinant `-1 ≠ 1`. -/
theorem nonSLFinOneAction_injective_and_det_ne_one :
    Function.Injective nonSLFinOneAction ∧
      ¬ ∀ g : Multiplicative (ZMod 2), ∏ i : Fin 1, (nonSLFinOneAction g i : ℂ) = 1 := by
  refine ⟨fun _ _ e ↦ zModTwoSignHom_injective (congrFun e 0), fun hsl ↦ ?_⟩
  have h1 := hsl (Multiplicative.ofAdd 1)
  simp [nonSLFinOneAction] at h1; norm_num at h1

/-- **`SL_n(ℂ)` sharpness witness**: for `nonSLFinOneAction` on `ℂ¹` (`det = -1 ≠ 1`), no crepant
toric fan exists (`IsEmpty (CrepantToricFan nonSLFinOneAction)`). -/
theorem isEmpty_crepantToricFan_nonSL_fin_one :
    IsEmpty (CrepantToricFan nonSLFinOneAction) where
  false F := by
    obtain ⟨α, _⟩ := F.support_eq_orthant 0 (fun _ ↦ le_rfl)
    have hray : F.ray α 0 0 = 1 := by simpa using F.ray_crepant α 0
    obtain ⟨B, hB_lat, hB_uni⟩ := F.unimodular α
    have hmem := (mem_invMonomialLattice_iff.mp (hB_lat 0)) (Multiplicative.ofAdd 1)
    simp only [Fin.prod_univ_one, nonSLFinOneAction, MonoidHom.coe_mk, OneHom.coe_mk,
      zModTwoSignHom_apply, mul_zmod2_gen_ne_one, ite_false, Units.val_neg, Units.val_one] at hmem
    obtain ⟨d, hd⟩ := neg_one_complex_zpow_eq_one_iff.mp hmem
    have huni := hB_uni 0 0
    simp only [Fin.sum_univ_one, hray, mul_one, ite_true] at huni
    have hb1 : B 0 0 = 1 := by exact_mod_cast huni
    omega

private theorem isRegularLocalRing_quotient_mvPolynomial_fin_one_X :
    IsRegularLocalRing
      (MvPolynomial (Fin 1) ℂ ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)}) := by
  let x₀ : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0
  let ev₀ : MvPolynomial (Fin 1) ℂ →+* ℂ := MvPolynomial.eval 0
  have hsurj : Function.Surjective ev₀ := fun c ↦ ⟨MvPolynomial.C c, by simp [ev₀]⟩
  have hsub : ∀ p : MvPolynomial (Fin 1) ℂ,
      p - MvPolynomial.C (ev₀ p) ∈ Ideal.span {x₀} := fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      by_cases hm0 : m 0 = 0
      · have hm : m = 0 := Finsupp.ext fun i ↦ by fin_cases i; exact hm0
        rw [hm, MvPolynomial.monomial_zero']; simp [ev₀]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hm : m = Finsupp.single 0 1 + Finsupp.single 0 k :=
          Finsupp.ext fun i ↦ by fin_cases i; simp [hk, add_comm]
        have hfac : MvPolynomial.monomial m c =
            x₀ * MvPolynomial.monomial (Finsupp.single 0 k) c := by
          rw [hm, ← one_mul c, ← MvPolynomial.monomial_mul_monomial,
            ← MvPolynomial.X_pow_eq_monomial, pow_one, one_mul]
        rw [hfac]; simp [ev₀, x₀, Ideal.mem_span_singleton]
    | add p q hp hq =>
      have heq : (p + q) - MvPolynomial.C (ev₀ (p + q)) =
          (p - MvPolynomial.C (ev₀ p)) + (q - MvPolynomial.C (ev₀ q)) := by
        simp only [map_add]; ring
      rw [heq]; exact add_mem hp hq
  have hker : RingHom.ker ev₀ = Ideal.span {x₀} := by
    refine le_antisymm (fun p hp ↦ ?_)
      (Ideal.span_singleton_le_iff_mem _ |>.mpr (by simp [ev₀, x₀]))
    rw [RingHom.mem_ker] at hp; simpa [hp] using hsub p
  exact IsRegularLocalRing.of_ringEquiv
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)).symm

/-- **Smooth-versus-singular sharpness witness**: `Karoubi (HMF(ℂ[x], x))` is not equivalent to
`Karoubi (HMF(ℂ[x], x²))`. -/
theorem not_nonempty_equivalence_karoubi_smooth_vs_quadric :
    ¬ Nonempty (CategoryTheory.Equivalence
      (CategoryTheory.Idempotents.Karoubi
        (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin 1) ℂ)
          (w := MvPolynomial.X 0)))
      (CategoryTheory.Idempotents.Karoubi
        (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin 1) ℂ)
          (w := MvPolynomial.X 0 ^ 2)))) := by
  rintro ⟨e⟩
  have : IsRegularLocalRing
      (MvPolynomial (Fin 1) ℂ ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)}) :=
    isRegularLocalRing_quotient_mvPolynomial_fin_one_X
  have hx_nzd : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) ∈
      nonZeroDivisors (MvPolynomial (Fin 1) ℂ) :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (0 : Fin 1))
  have hzero_smooth :
      ∀ P : Karoubi (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin 1) ℂ)
        (w := MvPolynomial.X 0)), IsZero P := fun P ↦ by
    have hX : IsZero P.X := HomotopyCategory.isZero_of_isRegularLocalRing_quotient hx_nzd P.X
    rw [IsZero.iff_id_eq_zero]; ext; exact hX.eq_of_src P.p 0
  let R₁ := rankOne (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) (MvPolynomial.X 0)
    (sq (MvPolynomial.X 0)).symm
  have hnot_null :
      𝟙 R₁ ∉ (nullHomotopic (S := MvPolynomial (Fin 1) ℂ)
        (w := MvPolynomial.X 0 ^ 2)).hom R₁ R₁ := by
    rw [id_rankOne_mem_nullHomotopic_iff, Set.pair_eq_singleton, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ℂ)) hq; simp at hev
  let Z₁ := (nullHomotopic (S := MvPolynomial (Fin 1) ℂ)
    (w := MvPolynomial.X 0 ^ 2)).quotientFunctor.obj R₁
  let P₁ : Karoubi (TauCeti.MatrixFactorization.HomotopyCategory (S := MvPolynomial (Fin 1) ℂ)
      (w := MvPolynomial.X 0 ^ 2)) := (toKaroubi _).obj Z₁
  have hsub : Subsingleton (e.inverse.obj P₁ ⟶ e.inverse.obj P₁) :=
    ⟨fun u v ↦ (hzero_smooth (e.inverse.obj P₁)).eq_of_src u v⟩
  have hid_eq_zero : (𝟙 P₁ : P₁ ⟶ P₁) = 0 :=
    e.inverse.map_injective (Subsingleton.elim (e.inverse.map (𝟙 P₁)) (e.inverse.map 0))
  exact hnot_null ((MorphismIdeal.isZero_quotientFunctor_obj_iff _ R₁).mp
    ((IsZero.iff_id_eq_zero Z₁).mpr (congrArg Karoubi.Hom.f hid_eq_zero)))

end BaseCaseAndSharpness

end RingTheory.MatrixFactorization
