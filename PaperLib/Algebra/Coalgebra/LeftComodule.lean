module

public import PaperLib.Algebra.Coalgebra.Duality
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic

/-!
# Left Comodules, Morphisms, Endomorphisms, and Dual Actions

Left comodules over an `R`-coalgebra `C`, their morphisms and endomorphism algebras
(`Coalgebra.LeftComodHom`, `Coalgebra.LeftComodEnd`), and the induced left
`TauCeti.ConvolutionDual R C`-module structure on `Module.Dual R M`. One-sided coideals,
annihilator duality, `C* ≃ₐ[R] LeftComodEnd R C C`, principal ideal closure, and comodule
extension are built on top of this module in `PaperLib.Algebra.Coalgebra.LeftCoideal`.

## Main declarations

- `Coalgebra.LeftComodule`, `Coalgebra.LeftComodule.ext`, `Coalgebra.LeftComodule.lcoassoc_apply`,
  `Coalgebra.LeftComodule.lcounit_apply`, `Coalgebra.LeftComodule.lid_rTensor_counit_lcoact`,
  `Coalgebra.LeftComodule.instSelf`, `Coalgebra.LeftComodule.lcoact_self`.
- `Coalgebra.LeftComodule.lid_rTensor_lcoact_comp`,
  `Coalgebra.LeftComodule.instModuleConvDual`, `Coalgebra.LeftComodule.smul_dual_apply`,
  `Coalgebra.LeftComodule.smul_dual_apply_eq_rTensor`,
  `Coalgebra.LeftComodule.instIsScalarTowerConvDual`,
  `Coalgebra.LeftComodule.smul_dual_self_eq_mul`.
- `Coalgebra.LeftComodHom`, `Coalgebra.LeftComodHom.id`, `Coalgebra.LeftComodHom.comp`,
  `Coalgebra.LeftComodHom.dualLinearMap`.
- `Coalgebra.LeftComodEnd`, `Coalgebra.LeftComodEnd.instSemiring`,
  `Coalgebra.LeftComodEnd.instAlgebra`, `Coalgebra.LeftComodEnd.instRing`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v w x y

private lemma lid_rTensor_lTensor {R C M N : Type*}
    [CommSemiring R] [AddCommMonoid C] [Module R C]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (a : Module.Dual R C) (f : M →ₗ[R] N) (z : C ⊗[R] M) :
    _root_.TensorProduct.lid R N (a.rTensor N (f.lTensor C z)) =
      f (_root_.TensorProduct.lid R M (a.rTensor M z)) := by
  have h : (_root_.TensorProduct.lid R N).toLinearMap ∘ₗ a.rTensor N ∘ₗ f.lTensor C =
      f ∘ₗ (_root_.TensorProduct.lid R M).toLinearMap ∘ₗ a.rTensor M :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp
  exact LinearMap.congr_fun h z

/-- A left comodule over an `R`-coalgebra `C`: an `R`-module `M` equipped with a coassociative,
left-counital linear coaction `lcoact : M →ₗ[R] C ⊗[R] M`. -/
class LeftComodule (R : Type u) (C : Type v) (M : Type w) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] where
  /-- The left coaction `ρ : M →ₗ[R] C ⊗[R] M`. -/
  lcoact : M →ₗ[R] C ⊗[R] M
  /-- Coassociativity: `assoc ∘ (Δ ⊗ id_M) ∘ ρ = (id_C ⊗ ρ) ∘ ρ`. -/
  lcoassoc : (_root_.TensorProduct.assoc R C C M).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := C)).rTensor M ∘ₗ lcoact = lcoact.lTensor C ∘ₗ lcoact
  /-- Left counitality: `(ε ⊗ id_M) ∘ ρ = (1 ⊗ ·)`. -/
  lcounit :
    (Coalgebra.counit (R := R) (A := C)).rTensor M ∘ₗ lcoact = _root_.TensorProduct.mk R R M 1

namespace LeftComodule

section Basic

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M]

/-- Two left comodule structures on `M` are equal iff their coactions coincide. -/
@[ext] theorem ext {ρ σ : LeftComodule R C M} (h : ρ.lcoact = σ.lcoact) : ρ = σ := by
  cases ρ; cases σ; cases h; rfl

variable [LeftComodule R C M]

@[simp] theorem lcoassoc_apply (m : M) :
    _root_.TensorProduct.assoc R C C M
        ((Coalgebra.comul (R := R) (A := C)).rTensor M (lcoact (R := R) (C := C) m)) =
      (lcoact (R := R) (C := C) (M := M)).lTensor C (lcoact (R := R) (C := C) m) :=
  LinearMap.congr_fun (LeftComodule.lcoassoc (R := R) (C := C) (M := M)) m

@[simp] theorem lcounit_apply (m : M) :
    (Coalgebra.counit (R := R) (A := C)).rTensor M (lcoact (R := R) (C := C) m) = 1 ⊗ₜ[R] m :=
  LinearMap.congr_fun (LeftComodule.lcounit (R := R) (C := C) (M := M)) m

/-- Applying the counit on the left factor of `lcoact m` and collapsing `R ⊗ M ≃ M` recovers `m`.
-/
theorem lid_rTensor_counit_lcoact (m : M) :
    _root_.TensorProduct.lid R M
      ((Coalgebra.counit (R := R) (A := C)).rTensor M (lcoact (R := R) (C := C) m)) = m := by
  rw [lcounit_apply, _root_.TensorProduct.lid_tmul, one_smul]

/-- The regular left comodule of an `R`-coalgebra `C` over itself with `lcoact = comul`. -/
instance instSelf : LeftComodule R C C where
  lcoact := Coalgebra.comul; lcoassoc := Coalgebra.coassoc
  lcounit := Coalgebra.rTensor_counit_comp_comul

@[simp] theorem lcoact_self :
    lcoact (R := R) (C := C) (M := C) = Coalgebra.comul (R := R) (A := C) := (rfl)

end Basic

section DualModule

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [AddCommMonoid M] [Module R M]

private lemma lid_map_eq_comp_rTensor (f : Module.Dual R C) (φ : Module.Dual R M) :
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ _root_.TensorProduct.map f φ =
      φ ∘ₗ (_root_.TensorProduct.lid R M).toLinearMap ∘ₗ f.rTensor M :=
  _root_.TensorProduct.ext' fun _ _ ↦ by simp

variable [Coalgebra R C] [LeftComodule R C M]

/-- Iterated left contraction on a left `C`-comodule corresponds to opposite convolution product. -/
theorem lid_rTensor_lcoact_comp (f g : TauCeti.ConvolutionDual R C) (m : M) :
    _root_.TensorProduct.lid R M (f.ofConv.rTensor M (lcoact (R := R) (C := C)
        (_root_.TensorProduct.lid R M (g.ofConv.rTensor M (lcoact (R := R) (C := C) m))))) =
      _root_.TensorProduct.lid R M ((g * f).ofConv.rTensor M (lcoact (R := R) (C := C) m)) := by
  have hmul : (_root_.TensorProduct.lid R M).toLinearMap ∘ₗ f.ofConv.rTensor M ∘ₗ
      (_root_.TensorProduct.lid R (C ⊗[R] M)).toLinearMap ∘ₗ g.ofConv.rTensor (C ⊗[R] M) ∘ₗ
      (_root_.TensorProduct.assoc R C C M).toLinearMap =
      (_root_.TensorProduct.lid R M).toLinearMap ∘ₗ
        (LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map g.ofConv f.ofConv).rTensor M :=
    _root_.TensorProduct.ext_threefold fun _ _ _ ↦ by simp [mul_smul]
  rw [← lid_rTensor_lTensor g.ofConv (lcoact (R := R) (C := C) (M := M)), ← lcoassoc_apply]
  have h1 := LinearMap.congr_fun hmul
    ((Coalgebra.comul (R := R) (A := C)).rTensor M (lcoact (R := R) (C := C) m))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1; rw [h1]
  have h2 : (LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map g.ofConv f.ofConv).rTensor M ∘ₗ
      (Coalgebra.comul (R := R) (A := C)).rTensor M = (g * f).ofConv.rTensor M := by
    rw [← LinearMap.rTensor_comp]; rfl
  exact congrArg (_root_.TensorProduct.lid R M) (LinearMap.congr_fun h2 (lcoact m))

/-- Left `TauCeti.ConvolutionDual R C`-module structure on `Module.Dual R M` for any left
`C`-comodule `M`: `(f • φ)(m) = lid ((f.ofConv ⊗ φ) (lcoact m))`. -/
noncomputable instance instModuleConvDual :
    Module (TauCeti.ConvolutionDual R C) (Module.Dual R M) where
  smul f φ := (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ _root_.TensorProduct.map f.ofConv φ ∘ₗ
    lcoact (R := R) (C := C) (M := M)
  one_smul φ := LinearMap.ext fun m ↦ by
    change ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
      _root_.TensorProduct.map (1 : TauCeti.ConvolutionDual R C).ofConv φ) (lcoact m) = φ m
    rw [LinearMap.ofConv_one_eq_counit, lid_map_eq_comp_rTensor]; simp
  mul_smul f g φ := LinearMap.ext fun m ↦ by
    change ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
        _root_.TensorProduct.map (f * g).ofConv φ) (lcoact m) =
      ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ _root_.TensorProduct.map f.ofConv
        ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ _root_.TensorProduct.map g.ofConv φ ∘ₗ
          lcoact (R := R) (C := C) (M := M))) (lcoact m)
    rw [lid_map_eq_comp_rTensor, lid_map_eq_comp_rTensor]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← LinearMap.comp_assoc,
      lid_map_eq_comp_rTensor, lid_rTensor_lcoact_comp]
  smul_zero f := LinearMap.ext fun _ ↦ by
    change _root_.TensorProduct.lid R R (_root_.TensorProduct.map f.ofConv 0 _) = 0; simp
  smul_add f φ ψ := LinearMap.ext fun _ ↦ by
    change _root_.TensorProduct.lid R R (_root_.TensorProduct.map f.ofConv (φ + ψ) _) = _
    simp [_root_.TensorProduct.map_add_right]; rfl
  add_smul f g φ := LinearMap.ext fun _ ↦ by
    change _root_.TensorProduct.lid R R (_root_.TensorProduct.map (f + g).ofConv φ _) = _
    simp [_root_.TensorProduct.map_add_left]; rfl
  zero_smul φ := LinearMap.ext fun _ ↦ by
    change _root_.TensorProduct.lid R R
      (_root_.TensorProduct.map (0 : TauCeti.ConvolutionDual R C).ofConv φ _) = 0; simp

@[simp, grind =] theorem smul_dual_apply (f : TauCeti.ConvolutionDual R C) (φ : Module.Dual R M)
    (m : M) : (f • φ) m = _root_.TensorProduct.lid R R
      (_root_.TensorProduct.map f.ofConv φ (lcoact (R := R) (C := C) m)) := (rfl)

/-- Contraction form of `(f • φ) m`: apply `f` to the `C`-leg, then apply `φ`. -/
theorem smul_dual_apply_eq_rTensor (f : TauCeti.ConvolutionDual R C) (φ : Module.Dual R M)
    (m : M) : (f • φ) m = φ (_root_.TensorProduct.lid R M
      (f.ofConv.rTensor M (lcoact (R := R) (C := C) m))) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, smul_dual_apply] using
    LinearMap.congr_fun (lid_map_eq_comp_rTensor f.ofConv φ) (lcoact (R := R) (C := C) m)

/-- The `TauCeti.ConvolutionDual R C`-module structure on `Module.Dual R M` extends `Module R`. -/
instance instIsScalarTowerConvDual :
    IsScalarTower R (TauCeti.ConvolutionDual R C) (Module.Dual R M) :=
  IsScalarTower.of_algebraMap_smul fun r φ ↦ LinearMap.ext fun m ↦ by
    rw [smul_dual_apply_eq_rTensor]
    have halg : (algebraMap R (TauCeti.ConvolutionDual R C) r).ofConv =
        r • Coalgebra.counit (R := R) (A := C) := by ext c; simp
    rw [halg, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, map_smul,
      lid_rTensor_counit_lcoact, LinearMap.smul_apply]

/-- On the regular left comodule `C`, `f • φ` equals convolution multiplication `f * toConv φ`. -/
@[simp] theorem smul_dual_self_eq_mul (f : TauCeti.ConvolutionDual R C) (φ : Module.Dual R C) :
    f • φ = (f * WithConv.toConv φ).ofConv := LinearMap.ext fun c ↦ by
  rw [smul_dual_apply_eq_rTensor, lcoact_self, ← TauCeti.ConvolutionDual.mul_apply_eq_rTensor]

end DualModule

end LeftComodule

/-- A morphism of left `C`-comodules: an `R`-linear map intertwining the left coactions. -/
structure LeftComodHom (R : Type u) (C : Type v) (M : Type w) (N : Type x) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid M] [Module R M] [LeftComodule R C M]
    [AddCommMonoid N] [Module R N] [LeftComodule R C N] extends M →ₗ[R] N where
  /-- Coaction equivariance: `(id_C ⊗ f) ∘ ρ_M = ρ_N ∘ f`. -/
  map_lcoact' : toLinearMap.lTensor C ∘ₗ LeftComodule.lcoact (R := R) (C := C) (M := M) =
      LeftComodule.lcoact (R := R) (C := C) (M := N) ∘ₗ toLinearMap

namespace LeftComodHom

/-- The identity left comodule morphism on `M`. -/
@[expose] def id (R : Type u) (C : Type v) (M : Type w) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid M] [Module R M] [LeftComodule R C M] : LeftComodHom R C M M where
  toLinearMap := LinearMap.id; map_lcoact' := by ext m; simp

section Operations

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x} {P : Type y}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [LeftComodule R C M]
variable [AddCommMonoid N] [Module R N] [LeftComodule R C N]
variable [AddCommMonoid P] [Module R P] [LeftComodule R C P]

/-- `FunLike` instance on `Coalgebra.LeftComodHom`. -/
instance instFunLike : FunLike (LeftComodHom R C M N) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congr_fun h)

/-- `LinearMapClass` instance on `Coalgebra.LeftComodHom`. -/
instance instLinearMapClass : LinearMapClass (LeftComodHom R C M N) R M N where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two left comodule morphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : LeftComodHom R C M N} (h : ∀ m : M, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- Underlying linear map coercion is injective on `LeftComodHom`. -/
theorem toLinearMap_injective :
    Function.Injective (LeftComodHom.toLinearMap : LeftComodHom R C M N → M →ₗ[R] N) :=
  fun _ _ h ↦ ext fun m ↦ LinearMap.congr_fun h m

@[simp, grind =] theorem coe_toLinearMap (f : LeftComodHom R C M N) : ⇑f.toLinearMap = f := (rfl)

@[simp] theorem map_lcoact_apply (f : LeftComodHom R C M N) (m : M) :
    f.toLinearMap.lTensor C (LeftComodule.lcoact (R := R) (C := C) m) =
      LeftComodule.lcoact (R := R) (C := C) (f m) := LinearMap.congr_fun f.map_lcoact' m

@[simp, grind =] theorem id_apply (m : M) : id R C M m = m := (rfl)

/-- Composition of left comodule morphisms. -/
@[expose] def comp (g : LeftComodHom R C N P) (f : LeftComodHom R C M N) :
    LeftComodHom R C M P where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_lcoact' := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_assoc, f.map_lcoact', ← LinearMap.comp_assoc,
      g.map_lcoact', LinearMap.comp_assoc]

@[simp, grind =] theorem comp_apply (g : LeftComodHom R C N P) (f : LeftComodHom R C M N) (m : M) :
    g.comp f m = g (f m) := (rfl)

@[simp] theorem id_comp (f : LeftComodHom R C M N) : (id R C N).comp f = f := ext fun _ ↦ rfl

@[simp] theorem comp_id (f : LeftComodHom R C M N) : f.comp (id R C M) = f := ext fun _ ↦ rfl

@[simp] theorem comp_assoc {Q : Type*} [AddCommMonoid Q] [Module R Q] [LeftComodule R C Q]
    (h : LeftComodHom R C P Q) (g : LeftComodHom R C N P) (f : LeftComodHom R C M N) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- Zero left comodule morphism. -/
instance instZero : Zero (LeftComodHom R C M N) :=
  ⟨{ toLinearMap := 0, map_lcoact' := by ext m; simp }⟩

/-- Pointwise sum of left comodule morphisms. -/
instance instAdd : Add (LeftComodHom R C M N) :=
  ⟨fun f g ↦ { toLinearMap := f.toLinearMap + g.toLinearMap
               map_lcoact' := by ext m; simp [LinearMap.lTensor_add, map_lcoact_apply] }⟩

/-- Pointwise `R`-scalar multiplication of left comodule morphisms. -/
instance instSMul : SMul R (LeftComodHom R C M N) :=
  ⟨fun r f ↦ { toLinearMap := r • f.toLinearMap
               map_lcoact' := by ext m; simp [LinearMap.lTensor_smul, map_lcoact_apply] }⟩

@[simp] theorem zero_apply (m : M) : (0 : LeftComodHom R C M N) m = 0 := (rfl)

@[simp] theorem add_apply (f g : LeftComodHom R C M N) (m : M) : (f + g) m = f m + g m := (rfl)

@[simp] theorem smul_apply (r : R) (f : LeftComodHom R C M N) (m : M) : (r • f) m = r • f m := (rfl)

/-- `AddCommMonoid` instance on `LeftComodHom R C M N`. -/
instance instAddCommMonoid : AddCommMonoid (LeftComodHom R C M N) where
  zero := 0; add := (· + ·); nsmul := nsmulRec
  zero_add _ := ext fun _ ↦ zero_add _; add_zero _ := ext fun _ ↦ add_zero _
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; add_comm _ _ := ext fun _ ↦ add_comm _ _

/-- `Module R` instance on `LeftComodHom R C M N`. -/
instance instModule : Module R (LeftComodHom R C M N) :=
  Function.Injective.module R
    { toFun := toLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toLinearMap_injective fun _ _ ↦ rfl

/-- The dual transpose `f^* : Module.Dual R N →ₗ[C*] Module.Dual R M` of a left `C`-comodule
morphism is `TauCeti.ConvolutionDual R C`-linear. -/
noncomputable def dualLinearMap (f : LeftComodHom R C M N) :
    Module.Dual R N →ₗ[TauCeti.ConvolutionDual R C] Module.Dual R M where
  toFun φ := φ ∘ₗ f.toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' a φ := LinearMap.ext fun m ↦ by
    simp only [RingHom.id_apply, LinearMap.comp_apply, LeftComodule.smul_dual_apply_eq_rTensor,
      coe_toLinearMap]
    rw [← f.map_lcoact_apply m, lid_rTensor_lTensor]; rfl

@[simp, grind =] theorem dualLinearMap_apply (f : LeftComodHom R C M N) (φ : Module.Dual R N)
    (m : M) : f.dualLinearMap φ m = φ (f m) := (rfl)

end Operations

end LeftComodHom

/-- Endomorphism ring/algebra `LeftComodEnd R C M := LeftComodHom R C M M` of a left `C`-comodule.
-/
abbrev LeftComodEnd (R : Type u) (C : Type v) (M : Type w) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid M] [Module R M] [LeftComodule R C M] :=
  LeftComodHom R C M M

namespace LeftComodEnd

section Semiring

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [LeftComodule R C M]

/-- `Semiring` instance on `LeftComodEnd R C M` with `1 = LeftComodHom.id` and `mul = comp`. -/
instance instSemiring : Semiring (LeftComodEnd R C M) where
  one := LeftComodHom.id R C M; mul := LeftComodHom.comp
  one_mul := LeftComodHom.id_comp; mul_one := LeftComodHom.comp_id
  mul_assoc := LeftComodHom.comp_assoc
  zero_mul _ := LeftComodHom.ext fun _ ↦ rfl; mul_zero f := LeftComodHom.ext fun _ ↦ map_zero f
  left_distrib f _ _ := LeftComodHom.ext fun _ ↦ map_add f _ _
  right_distrib _ _ _ := LeftComodHom.ext fun _ ↦ rfl

@[simp] theorem one_apply (m : M) : (1 : LeftComodEnd R C M) m = m := (rfl)

@[simp] theorem mul_apply (f g : LeftComodEnd R C M) (m : M) : (f * g) m = f (g m) := (rfl)

@[simp] theorem one_toLinearMap : (1 : LeftComodEnd R C M).toLinearMap = 1 := (rfl)

@[simp] theorem mul_toLinearMap (f g : LeftComodEnd R C M) :
    (f * g).toLinearMap = f.toLinearMap * g.toLinearMap := (rfl)

/-- `Algebra R` instance on `LeftComodEnd R C M` via `r ↦ r • 1`. -/
instance instAlgebra : Algebra R (LeftComodEnd R C M) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : LeftComodEnd R C M)
      map_one' := LeftComodHom.ext fun _ ↦ one_smul R _
      map_mul' := fun r s ↦ LeftComodHom.ext fun m ↦ mul_smul r s m
      map_zero' := LeftComodHom.ext fun _ ↦ zero_smul R _
      map_add' := fun r s ↦ LeftComodHom.ext fun m ↦ add_smul r s m }
  commutes' r f := LeftComodHom.ext fun m ↦ (map_smul f r m).symm
  smul_def' _ _ := LeftComodHom.ext fun _ ↦ rfl

@[simp] theorem algebraMap_apply (r : R) (m : M) :
    algebraMap R (LeftComodEnd R C M) r m = r • m := (rfl)

@[simp] theorem pow_toLinearMap (f : LeftComodEnd R C M) (n : ℕ) :
    (f ^ n).toLinearMap = f.toLinearMap ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, mul_toLinearMap, ih]

end Semiring

section Ring

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup M] [Module R M] [LeftComodule R C M]

/-- Pointwise negation on `LeftComodEnd R C M`. -/
instance instNeg : Neg (LeftComodEnd R C M) :=
  ⟨fun f ↦
    { toLinearMap := -f.toLinearMap
      map_lcoact' := by
        ext m
        change (-f.toLinearMap).lTensor C (LeftComodule.lcoact m) = LeftComodule.lcoact (-f m)
        rw [← neg_one_smul R f.toLinearMap, LinearMap.lTensor_smul, LinearMap.smul_apply,
          f.map_lcoact_apply, neg_one_smul, map_neg] }⟩

/-- `Ring` instance on `LeftComodEnd R C M` over a commutative ring `R`. -/
instance instRing : Ring (LeftComodEnd R C M) where
  neg := (- ·); sub f g := f + -g
  neg_add_cancel f := LeftComodHom.ext fun m ↦ neg_add_cancel (f m)
  zsmul := zsmulRec; zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

@[simp] theorem neg_apply (f : LeftComodEnd R C M) (m : M) : (-f) m = -f m := (rfl)

@[simp] theorem sub_apply (f g : LeftComodEnd R C M) (m : M) : (f - g) m = f m - g m :=
  (sub_eq_add_neg (f m) (g m)).symm

end Ring

end LeftComodEnd

end Coalgebra
