module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Extension.SquareZero.BaerSum
public import TauCeti.RingTheory.Extension.SquareZero.Pullback
public import TauCeti.RingTheory.Extension.SquareZero.Pushout

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Module Structure, Functoriality, and the Module Six-Term Exact Sequence for `Exal`

For a commutative `A`-algebra `B` and a `B`-module `M`, `Exal A B M` carries Baer addition,
covariant pushout functoriality, and contravariant algebra pullback. This module establishes its
module structure, bilinear/semilinear functoriality, and six-term module exact sequence:

1. **Pushout biadditivity**: `pushoutBaerSumHom`, `pushoutNegHom`, `pushoutZeroSplitting`,
   `pushoutAddHom`, and `pushoutMapNegHom` prove biadditivity of `Exal.map` and `zero_map`.
2. **Module structure & products**: scalars commuting with `B` equip `Exal A B M` with `Module`,
   upgrade `Exal.map` to `Exal.lmap` and `Exal.congr`, and yield `Exal.prodLinearEquiv`.
3. **Pullback semilinearity**: `baerSumPullbackHom`, `negPullbackHom`, and `pushoutPullbackHom`
   yield `Exal.pullbackLinearMap` and `Exal.pullbackSemilinearMap` along `A → T → B`.
4. **Six-term module exact sequence**: `SquareZeroExtension.ofModuleExact` and `Exal.connectingHom`
   fit any short exact sequence `0 → M₁ → M₂ → M₃ → 0` into an exact six-term `B`-linear sequence
   of derivations and extensions, witnessed nontrivially over `ℤ` and `TrivSqZeroExt ℤ (ZMod 2)`.

## Main definitions

- `PaperLib.SquareZeroExtension.symmModuleOp`: symmetric right `Bᵐᵒᵖ`-module structure on a
  `B`-module over a commutative ring `B`.
- `PaperLib.SquareZeroExtension.pushoutBaerSumHom`, `PaperLib.SquareZeroExtension.pushoutNegHom`,
  `PaperLib.SquareZeroExtension.pushoutZeroSplitting`,
  `PaperLib.SquareZeroExtension.pushoutAddHom`, `PaperLib.SquareZeroExtension.pushoutMapNegHom`:
  extension morphisms witnessing biadditivity of pushout.
- `PaperLib.Exal.instSMul`, `PaperLib.Exal.instModule`, `PaperLib.Exal.instIsScalarTower`:
  canonical module and scalar-tower instances on `Exal A B M`.
- `PaperLib.Exal.lmap`, `PaperLib.Exal.congr`, `PaperLib.Exal.prodLinearEquiv`: `B`-bilinear
  pushout map, congruence equivalence, and binary product decomposition.
- `PaperLib.SquareZeroExtension.baerSumPullbackHom`,
  `PaperLib.SquareZeroExtension.negPullbackHom`,
  `PaperLib.SquareZeroExtension.pushoutPullbackHom`, `PaperLib.Exal.pullbackLinearMap`,
  `PaperLib.Exal.pullbackSemilinearMap`: compatibility of algebra pullback with Baer operations
  and pushout.
- `PaperLib.SquareZeroExtension.ofModuleExact`, `PaperLib.SquareZeroExtension.toTrivSqZeroExt`,
  `PaperLib.SquareZeroExtension.ofModuleExactLift`, `PaperLib.Exal.connectingHom`:
  pullback extension along a derivation and the `B`-linear connecting homomorphism.

## Main results

- `PaperLib.SquareZeroExtension.isCentralScalar_symmModuleOp`,
  `PaperLib.SquareZeroExtension.isScalarTower_symmModuleOp`
- `PaperLib.Exal.map_add`, `PaperLib.Exal.map_neg`, `PaperLib.Exal.add_map`,
  `PaperLib.Exal.neg_map`, `PaperLib.Exal.zero_map`, `PaperLib.Exal.map_smul`
- `PaperLib.Exal.pullback_add`, `PaperLib.Exal.pullback_neg`, `PaperLib.Exal.pullback_map`,
  `PaperLib.Exal.pullback_smul`
- `PaperLib.Exal.injective_compDer`, `PaperLib.Exal.exact_compDer_compDer`,
  `PaperLib.Exal.exact_compDer_connectingHom`, `PaperLib.Exal.exact_connectingHom_lmap`,
  `PaperLib.Exal.exact_lmap_lmap`, `PaperLib.Exal.connectingHom_trivSqZeroExt_zmodTwo_ne_zero`

## References

- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  DOI: 10.1007/bf02684747, §18.3–18.4 & Proposition 20.2.2.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  ISBN 978-0-521-55987-4, DOI: 10.1017/cbo9781139644136, §9.3.
- L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Math. 239,
  Springer-Verlag (1971), DOI: 10.1007/bfb0059052.
-/

public section
universe w u v v' t t'
namespace PaperLib
open CategoryTheory TauCeti
open TrivSqZeroExt hiding map map_id

/-! ### 1. Additivity of pushout and canonical module structure -/

namespace SquareZeroExtension
open TauCeti.SquareZeroExtension
section SymmModuleOp

/-- Right `Bᵐᵒᵖ`-module structure on a `B`-module `N` over a commutative ring `B`, induced by
`bᵐᵒᵖ ↦ b`. -/
abbrev symmModuleOp (B : Type v) [CommRing B] (N : Type t) [AddCommGroup N] [Module B N] :
    Module Bᵐᵒᵖ N :=
  Module.compHom N ((RingHom.id B).fromOpposite fun x y ↦ .all x y)

/-- The symmetric opposite-module structure `symmModuleOp B N` is central. -/
theorem isCentralScalar_symmModuleOp (B : Type v) [CommRing B] (N : Type t) [AddCommGroup N]
    [Module B N] : let _ : Module Bᵐᵒᵖ N := symmModuleOp B N; IsCentralScalar B N := by
  let _ : Module Bᵐᵒᵖ N := symmModuleOp B N
  exact ⟨fun b n ↦ MulAction.compHom_smul_def
    ((RingHom.id B).fromOpposite fun x y ↦ .all x y).toMonoidHom (.op b) n⟩

/-- For an `A`-algebra `B` and `IsScalarTower A B N`, `symmModuleOp B N` satisfies
`IsScalarTower A Bᵐᵒᵖ N`. -/
theorem isScalarTower_symmModuleOp (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] (N : Type t) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N] :
    let _ : Module Bᵐᵒᵖ N := symmModuleOp B N; IsScalarTower A Bᵐᵒᵖ N := by
  let _ : Module Bᵐᵒᵖ N := symmModuleOp B N
  have _ : IsCentralScalar B N := isCentralScalar_symmModuleOp B N
  exact ⟨fun _ b _ ↦ by
    rw [← MulOpposite.op_unop b, op_smul_eq_smul, ← MulOpposite.op_smul, op_smul_eq_smul,
      smul_assoc]⟩

end SymmModuleOp

section PushoutAdditivity

variable {A : Type u} {B : Type v} {M : Type t} {N : Type t'} [CommRing A] [CommRing B]
  [Algebra A B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

private noncomputable def fiberProductToBaerSumPushout
    (E₁ E₂ : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) :
    AlgHom.pullback E₁.π E₂.π →ₐ[A] (baerSum (E₁.pushout f) (E₂.pushout f)).Ring :=
  (baerSumMk (E₁.pushout f) (E₂.pushout f)).comp <|
    AlgHom.pullbackLift (E₁.pushout f).π (E₂.pushout f).π
      ((E₁.toPushout f).comp (AlgHom.pullbackFst E₁.π E₂.π))
      ((E₂.toPushout f).comp (AlgHom.pullbackSnd E₁.π E₂.π))
      (by ext p; simpa using AlgHom.mem_pullback_iff.1 p.property)

private theorem fiberProductToBaerSumPushout_apply
    (E₁ E₂ : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) (p : AlgHom.pullback E₁.π E₂.π) :
    fiberProductToBaerSumPushout E₁ E₂ f p = baerSumMk (E₁.pushout f) (E₂.pushout f)
      ⟨(E₁.toPushout f p.val.1, E₂.toPushout f p.val.2),
        AlgHom.mem_pullback_iff.2 (by simpa using AlgHom.mem_pullback_iff.1 p.property)⟩ := by
  rw [fiberProductToBaerSumPushout, AlgHom.comp_apply]; exact congrArg _ (Subtype.ext (by simp))

private noncomputable def baerSumToBaerSumPushout
    (E₁ E₂ : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) :
    (baerSum E₁ E₂).Ring →ₐ[A] (baerSum (E₁.pushout f) (E₂.pushout f)).Ring :=
  (baerSumMk E₁ E₂).liftOfSurjective (baerSumMk_surjective E₁ E₂)
    (fiberProductToBaerSumPushout E₁ E₂ f) <| by
    intro p hp
    obtain ⟨m, hm⟩ := (baerSumMk_eq_baerSumMk_iff (E := E₁) (F := E₂) (q := 0)).1
      ((RingHom.mem_ker.1 hp).trans (map_zero _).symm)
    rw [ZeroMemClass.coe_zero, sub_zero, Prod.ext_iff] at hm
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      fiberProductToBaerSumPushout_apply, ← map_zero (baerSum (E₁.pushout f) (E₂.pushout f)).ι,
      ← add_neg_cancel (f m), ← map_neg f, ← baerSumMk_ι_ι]
    exact congrArg _ (Subtype.ext (Prod.ext (by simp [hm.1]) (by simp [hm.2])))

/-- Pushout along `f : M →ₗ[B] N` commutes with the Baer sum: `f_* (E₁ + E₂) ⟶ f_* E₁ + f_* E₂`. -/
noncomputable def pushoutBaerSumHom
    (E₁ E₂ : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) :
    (baerSum E₁ E₂).pushout f ⟶ baerSum (E₁.pushout f) (E₂.pushout f) :=
  pushoutDesc (baerSum (E₁.pushout f) (E₂.pushout f)) (baerSumToBaerSumPushout E₁ E₂ f)
    (fun q ↦ by
      obtain ⟨p, rfl⟩ := baerSumMk_surjective E₁ E₂ q
      simp [baerSumToBaerSumPushout, fiberProductToBaerSumPushout_apply])
    (fun m ↦ by
      rw [ι_baerSum, baerSumToBaerSumPushout, AlgHom.liftOfSurjective_apply,
        fiberProductToBaerSumPushout_apply, ← add_zero (f m), ← map_zero f, ← baerSumMk_ι_ι]
      exact congrArg _ (Subtype.ext (by simp)))

/-- Action of `pushoutBaerSumHom E₁ E₂ f` on elements coming from `AlgHom.pullback E₁.π E₂.π`. -/
@[simp, grind =] theorem pushoutBaerSumHom_toPushout_baerSumMk
    (E₁ E₂ : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) (p : AlgHom.pullback E₁.π E₂.π) :
    (pushoutBaerSumHom E₁ E₂ f).toAlgHom ((baerSum E₁ E₂).toPushout f (baerSumMk E₁ E₂ p)) =
      baerSumMk (E₁.pushout f) (E₂.pushout f)
        ⟨(E₁.toPushout f p.val.1, E₂.toPushout f p.val.2),
          AlgHom.mem_pullback_iff.2 (by simpa using AlgHom.mem_pullback_iff.1 p.property)⟩ := by
  simp [pushoutBaerSumHom, baerSumToBaerSumPushout, fiberProductToBaerSumPushout_apply]

/-- Pushout along `f : M →ₗ[B] N` commutes with negation: `f_* (-E) ⟶ -(f_* E)`. -/
noncomputable def pushoutNegHom (E : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) :
    (neg E).pushout f ⟶ neg (E.pushout f) :=
  pushoutDesc (E := neg E) (f := f) (neg (E.pushout f)) (E.toPushout f)
    (fun x ↦ by rw [neg_π, π_toPushout, neg_π])
    (fun m ↦ by rw [neg_ι, map_neg, toPushout_ι, neg_ι])

/-- Action of `pushoutNegHom E f` on elements coming from `E.Ring`. -/
@[simp, grind =] theorem pushoutNegHom_toPushout
    (E : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) (x : E.Ring) :
    (pushoutNegHom E f).toAlgHom ((neg E).toPushout f x) = E.toPushout f x :=
  pushoutDesc_toPushout (E := neg E) (f := f) (neg (E.pushout f)) (E.toPushout f) _ _ x

/-- Canonical splitting of `E.pushout 0` obtained by descending `E.toPushout 0` along `E.π`. -/
noncomputable def pushoutZeroSplitting (E : SquareZeroExtension.{w} A B M) :
    (E.pushout (0 : M →ₗ[B] N)).Splitting where
  toAlgHom := E.π.liftOfSurjective E.π_surjective (E.toPushout (0 : M →ₗ[B] N)) <| by
    intro x hx; obtain ⟨m, rfl⟩ := (E.exact x).1 (RingHom.mem_ker.1 hx); simp [RingHom.mem_ker]
  π_toAlgHom b := by obtain ⟨x, rfl⟩ := E.π_surjective b; simp

/-- Evaluating `pushoutZeroSplitting E` on `E.π x` yields `E.toPushout 0 x`. -/
@[simp, grind =] theorem pushoutZeroSplitting_toAlgHom_π
    (E : SquareZeroExtension.{w} A B M) (x : E.Ring) :
    (pushoutZeroSplitting (N := N) E).toAlgHom (E.π x) = E.toPushout (0 : M →ₗ[B] N) x :=
  AlgHom.liftOfSurjective_apply _ _ _ _ x

/-- Pushout of `E` is additive in the `B`-linear map: `(f + g)_* E ⟶ f_* E + g_* E`. -/
noncomputable def pushoutAddHom (E : SquareZeroExtension.{w} A B M) (f g : M →ₗ[B] N) :
    E.pushout (f + g) ⟶ baerSum (E.pushout f) (E.pushout g) :=
  pushoutDesc (baerSum (E.pushout f) (E.pushout g))
    ((baerSumMk (E.pushout f) (E.pushout g)).comp
      (AlgHom.pullbackLift (E.pushout f).π (E.pushout g).π (E.toPushout f) (E.toPushout g)
        (by ext x; simp)))
    (fun x ↦ by simp)
    (fun m ↦ by
      rw [AlgHom.comp_apply, LinearMap.add_apply, ← baerSumMk_ι_ι]
      exact congrArg (baerSumMk (E.pushout f) (E.pushout g)) (Subtype.ext (by simp)))

/-- Action of `pushoutAddHom E f g` on elements coming from `E.Ring`. -/
@[simp, grind =] theorem pushoutAddHom_toPushout
    (E : SquareZeroExtension.{w} A B M) (f g : M →ₗ[B] N) (x : E.Ring) :
    (pushoutAddHom E f g).toAlgHom (E.toPushout (f + g) x) =
      baerSumMk (E.pushout f) (E.pushout g)
        ⟨(E.toPushout f x, E.toPushout g x), AlgHom.mem_pullback_iff.2 (by simp)⟩ := by
  rw [pushoutAddHom, pushoutDesc_toPushout, AlgHom.comp_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- Pushout of `E` along `-f` is isomorphic to `-(f_* E)`: `(-f)_* E ⟶ -(f_* E)`. -/
noncomputable def pushoutMapNegHom (E : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) :
    E.pushout (-f) ⟶ neg (E.pushout f) :=
  pushoutDesc (E := E) (f := -f) (neg (E.pushout f)) (E.toPushout f)
    (fun x ↦ by rw [neg_π, π_toPushout])
    (fun m ↦ by rw [toPushout_ι, LinearMap.neg_apply, neg_ι, map_neg, neg_neg])

/-- Action of `pushoutMapNegHom E f` on elements coming from `E.Ring`. -/
@[simp, grind =] theorem pushoutMapNegHom_toPushout
    (E : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) (x : E.Ring) :
    (pushoutMapNegHom E f).toAlgHom (E.toPushout (-f) x) = E.toPushout f x :=
  pushoutDesc_toPushout (E := E) (f := -f) (neg (E.pushout f)) (E.toPushout f) _ _ x

end PushoutAdditivity
end SquareZeroExtension

namespace Exal
open TauCeti.SquareZeroExtension TauCeti.Exal SquareZeroExtension
section MapAndSMul

variable {A : Type u} {B : Type v} {M N : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- `Exal.map f` preserves the Baer sum of extension classes. -/
@[simp, grind =] theorem map_add (f : M →ₗ[B] N) (x y : Exal A B M) :
    map f (x + y) = map f x + map f y := by
  induction x using TauCeti.Exal.ind with | h E₁ =>
  induction y using TauCeti.Exal.ind with | h E₂ =>
  simp only [← extensionClass_baerSum, map_extensionClass, extensionClass_eq_extensionClass_iff]
  exact ⟨pushoutBaerSumHom E₁ E₂ f⟩

/-- `Exal.map f` commutes with negation of extension classes. -/
@[simp, grind =] theorem map_neg (f : M →ₗ[B] N) (x : Exal A B M) :
    map f (-x) = -map f x := by
  induction x using TauCeti.Exal.ind with | h E =>
  simp only [← extensionClass_neg, map_extensionClass, extensionClass_eq_extensionClass_iff]
  exact ⟨pushoutNegHom E f⟩

/-- `Exal.map` is additive in the `B`-linear map argument. -/
@[simp, grind =] theorem add_map (f g : M →ₗ[B] N) (x : Exal A B M) :
    map (f + g) x = map f x + map g x := by
  induction x using TauCeti.Exal.ind with | h E =>
  simp only [map_extensionClass, ← extensionClass_baerSum, extensionClass_eq_extensionClass_iff]
  exact ⟨pushoutAddHom E f g⟩

/-- `Exal.map` commutes with negation in the `B`-linear map argument. -/
@[simp, grind =] theorem neg_map (f : M →ₗ[B] N) (x : Exal A B M) :
    map (-f) x = -map f x := by
  induction x using TauCeti.Exal.ind with | h E =>
  simp only [map_extensionClass, ← extensionClass_neg, extensionClass_eq_extensionClass_iff]
  exact ⟨pushoutMapNegHom E f⟩

section
variable [Module Bᵐᵒᵖ N] [IsCentralScalar B N] [Module A N] [IsScalarTower A B N]
  [IsScalarTower A Bᵐᵒᵖ N]

/-- Pushing out any extension class along `0 : M →ₗ[B] N` yields `0`. -/
@[simp, grind =] theorem zero_map (x : Exal A B M) : map (0 : M →ₗ[B] N) x = 0 := by
  induction x using TauCeti.Exal.ind with | h E =>
  rw [map_extensionClass, extensionClass_eq_zero_iff]; exact ⟨pushoutZeroSplitting E⟩

/-- `Exal.map` commutes with subtraction in the `B`-linear map argument. -/
@[simp, grind =] theorem sub_map (f g : M →ₗ[B] N) (x : Exal A B M) :
    map (f - g) x = map f x - map g x := by
  rw [sub_eq_add_neg, add_map, neg_map, ← sub_eq_add_neg]
end

/-- Any scalar action on `M` commuting with `B` acts on `Exal A B M` via pushout along the
`B`-linear endomorphism `DistribSMul.toLinearMap B M s`. -/
noncomputable scoped instance instSMul {S : Type*} [DistribSMul S M] [SMulCommClass S B M] :
    SMul S (Exal A B M) where
  smul s x := map (DistribSMul.toLinearMap B M s) x

/-- Scalar multiplication by `s : S` on `Exal A B M` is pushout along
`DistribSMul.toLinearMap B M s`. -/
theorem smul_def' {S : Type*} [DistribSMul S M] [SMulCommClass S B M] (s : S) (x : Exal A B M) :
    s • x = map (DistribSMul.toLinearMap B M s) x := (rfl)

/-- Scalar multiplication by `b : B` on `Exal A B M` is pushout along `LinearMap.lsmul B M b`. -/
theorem smul_def (b : B) (x : Exal A B M) : b • x = map (LinearMap.lsmul B M b) x := (rfl)

/-- Scalar multiplication by `b : B` on an extension class is the class of its pushout along
`LinearMap.lsmul B M b`. -/
@[simp, grind =] theorem smul_extensionClass (b : B) (E : SquareZeroExtension.{max v t} A B M) :
    b • E.extensionClass = (E.pushout (LinearMap.lsmul B M b)).extensionClass := by
  rw [smul_def, map_extensionClass]

/-- `Exal.map f` commutes with compatible `S`-scalar multiplication for any `B`-linear map `f`. -/
theorem map_smul_of_tower {S : Type*} [DistribSMul S M] [SMulCommClass S B M]
    [DistribSMul S N] [SMulCommClass S B N] [LinearMap.CompatibleSMul M N S B]
    (f : M →ₗ[B] N) (s : S) (x : Exal A B M) : map f (s • x) = s • map f x := by
  rw [smul_def', smul_def', ← map_comp, ← map_comp]
  exact congrArg (map · x) (LinearMap.ext fun m ↦ f.map_smul_of_tower s m)

/-- `Exal.map f` commutes with `B`-scalar multiplication for every `B`-linear map `f`. -/
@[simp, grind =] theorem map_smul (f : M →ₗ[B] N) (b : B) (x : Exal A B M) :
    map f (b • x) = b • map f x := map_smul_of_tower f b x

end MapAndSMul

/-! ### 2. Canonical `B`-module structure and bilinear functoriality -/

section ModuleAndLinear

variable {A : Type u} {B : Type v} {M N P : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- Any semiring `S` acting `B`-linearly on `M` (in particular `S = B` and `S = A`) equips
`Exal A B M` with a canonical `S`-module structure. -/
noncomputable scoped instance instModule {S : Type*} [Semiring S] [Module S M]
    [SMulCommClass S B M] : Module S (Exal A B M) where
  one_smul x := by
    rw [smul_def', show DistribSMul.toLinearMap B M (1 : S) = .id by ext; simp, map_id]
  mul_smul s₁ s₂ x := by
    rw [smul_def', smul_def', smul_def', ← map_comp]
    exact congrArg (map · x) (LinearMap.ext (mul_smul s₁ s₂))
  smul_zero s := by rw [smul_def', _root_.TauCeti.Exal.map_zero]
  smul_add s x y := by rw [smul_def', map_add, ← smul_def', ← smul_def']
  add_smul s₁ s₂ x := by
    rw [smul_def', smul_def', smul_def', ← add_map]
    exact congrArg (map · x) (LinearMap.ext (add_smul s₁ s₂))
  zero_smul x := by
    rw [smul_def', show DistribSMul.toLinearMap B M (0 : S) = 0 from LinearMap.ext (zero_smul S),
      zero_map]

/-- Compatibility of scalar towers `S₁ → S₂ → M` with scalar actions on `Exal A B M`. -/
noncomputable scoped instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂]
    [DistribSMul S₁ M] [DistribSMul S₂ M] [SMulCommClass S₁ B M] [SMulCommClass S₂ B M]
    [IsScalarTower S₁ S₂ M] : IsScalarTower S₁ S₂ (Exal A B M) where
  smul_assoc s₁ s₂ x := by
    rw [smul_def', smul_def', smul_def', ← map_comp]
    exact congrArg (map · x) (LinearMap.ext (smul_assoc s₁ s₂))

variable [AddCommGroup N] [Module B N] [Module Bᵐᵒᵖ N] [IsCentralScalar B N] [Module A N]
  [IsScalarTower A B N] [IsScalarTower A Bᵐᵒᵖ N]

/-- `Exal.map f` commutes with subtraction of extension classes. -/
@[simp, grind =] theorem map_sub (f : M →ₗ[B] N) (x y : Exal A B M) :
    map f (x - y) = map f x - map f y := by
  rw [sub_eq_add_neg, map_add, map_neg, ← sub_eq_add_neg]

/-- Covariant functoriality of `Exal A B -` bundled as a `B`-bilinear map
`(M →ₗ[B] N) →ₗ[B] (Exal A B M →ₗ[B] Exal A B N)`. -/
noncomputable def lmap : (M →ₗ[B] N) →ₗ[B] (Exal A B M →ₗ[B] Exal A B N) where
  toFun f := { toFun := map f, map_add' := map_add f, map_smul' := map_smul f }
  map_add' f g := LinearMap.ext fun x ↦ add_map f g x
  map_smul' b f := LinearMap.ext fun x ↦ by
    dsimp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_def, ← map_comp]; exact congrArg (map · x) (LinearMap.ext fun _ ↦ rfl)

/-- Function-level formula for `Exal.lmap f`. -/
theorem lmap_def (f : M →ₗ[B] N) : ⇑(lmap (A := A) f) = map f := (rfl)

/-- Pointwise evaluation formula for `Exal.lmap f`. -/
@[simp, grind =] theorem lmap_apply (f : M →ₗ[B] N) (x : Exal A B M) : lmap f x = map f x := (rfl)

/-- `Exal.lmap` sends the identity linear map on `M` to the identity on `Exal A B M`. -/
@[simp] theorem lmap_id : lmap (A := A) (LinearMap.id : M →ₗ[B] M) = LinearMap.id := by ext x; simp

/-- `Exal.lmap` respects composition of `B`-linear maps. -/
theorem lmap_comp
    [AddCommGroup P] [Module B P] [Module Bᵐᵒᵖ P] [IsCentralScalar B P] [Module A P]
    [IsScalarTower A B P] [IsScalarTower A Bᵐᵒᵖ P] (g : N →ₗ[B] P) (f : M →ₗ[B] N) :
    lmap (A := A) (g ∘ₗ f) = lmap g ∘ₗ lmap f := LinearMap.ext (map_comp g f)

/-- A `B`-linear equivalence `M ≃ₗ[B] N` induces `Exal A B M ≃ₗ[B] Exal A B N`. -/
noncomputable def congr (e : M ≃ₗ[B] N) : Exal A B M ≃ₗ[B] Exal A B N where
  toLinearMap := lmap (A := A) e.toLinearMap
  invFun := map e.symm.toLinearMap
  left_inv x := by
    rw [LinearMap.toFun_eq_coe, lmap_apply, ← map_comp,
      show e.symm.toLinearMap ∘ₗ e.toLinearMap = .id by ext; simp, map_id]
  right_inv y := by
    rw [LinearMap.toFun_eq_coe, lmap_apply, ← map_comp,
      show e.toLinearMap ∘ₗ e.symm.toLinearMap = .id by ext; simp, map_id]

/-- The underlying linear map of `Exal.congr e` is `Exal.lmap e.toLinearMap`. -/
theorem congr_def (e : M ≃ₗ[B] N) :
    (congr (A := A) e).toLinearMap = lmap (A := A) e.toLinearMap := (rfl)

/-- Pointwise evaluation formula for `Exal.congr e`. -/
@[simp, grind =] theorem congr_apply (e : M ≃ₗ[B] N) (x : Exal A B M) :
    congr e x = map e.toLinearMap x := (rfl)

/-- The inverse of `Exal.congr e` is `Exal.congr e.symm`. -/
@[simp, grind =] theorem congr_symm (e : M ≃ₗ[B] N) :
    (congr (A := A) e).symm = congr e.symm := by ext x; rfl

/-- `Exal.congr` sends the identity equivalence on `M` to the identity on `Exal A B M`. -/
@[simp] theorem congr_refl : congr (LinearEquiv.refl B M) = LinearEquiv.refl B (Exal A B M) := by
  ext x; simp

/-- `Exal.congr` respects composition of `B`-linear equivalences. -/
@[simp] theorem congr_trans
    [AddCommGroup P] [Module B P] [Module Bᵐᵒᵖ P] [IsCentralScalar B P] [Module A P]
    [IsScalarTower A B P] [IsScalarTower A Bᵐᵒᵖ P] (e₁ : M ≃ₗ[B] N) (e₂ : N ≃ₗ[B] P) :
    congr (A := A) (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by ext x; simp [← map_comp]

/-- Binary product decomposition `Exal A B (M × N) ≃ₗ[B] Exal A B M × Exal A B N`. -/
noncomputable def prodLinearEquiv : Exal A B (M × N) ≃ₗ[B] Exal A B M × Exal A B N where
  toLinearMap :=
    LinearMap.prod (lmap (A := A) (LinearMap.fst B M N)) (lmap (A := A) (LinearMap.snd B M N))
  invFun p := map (LinearMap.inl B M N) p.1 + map (LinearMap.inr B M N) p.2
  left_inv z := by
    change map (LinearMap.inl B M N) (map (LinearMap.fst B M N) z) +
      map (LinearMap.inr B M N) (map (LinearMap.snd B M N) z) = z
    rw [← map_comp, ← map_comp, ← add_map,
      show LinearMap.inl B M N ∘ₗ LinearMap.fst B M N +
        LinearMap.inr B M N ∘ₗ LinearMap.snd B M N = .id by ext <;> simp, map_id]
  right_inv := by rintro ⟨x, y⟩; ext <;> simp [← map_comp]

/-- The underlying linear map of `Exal.prodLinearEquiv` pairs the two coordinate pushouts. -/
theorem prodLinearEquiv_def :
    (prodLinearEquiv : Exal A B (M × N) ≃ₗ[B] Exal A B M × Exal A B N).toLinearMap =
      LinearMap.prod (lmap (A := A) (LinearMap.fst B M N))
        (lmap (A := A) (LinearMap.snd B M N)) := (rfl)

/-- Pointwise evaluation formula for `Exal.prodLinearEquiv`. -/
@[simp, grind =] theorem prodLinearEquiv_apply (z : Exal A B (M × N)) :
    prodLinearEquiv z = (map (LinearMap.fst B M N) z, map (LinearMap.snd B M N) z) := (rfl)

/-- Pointwise evaluation formula for `Exal.prodLinearEquiv.symm`. -/
@[simp, grind =] theorem prodLinearEquiv_symm_apply (p : Exal A B M × Exal A B N) :
    prodLinearEquiv.symm p = map (LinearMap.inl B M N) p.1 + map (LinearMap.inr B M N) p.2 := (rfl)

end ModuleAndLinear
end Exal

/-! ### 3. Semilinearity and pushout compatibility of pullback -/

namespace SquareZeroExtension
open TauCeti.SquareZeroExtension
section PullbackCompatibility

variable {A : Type u} {B : Type v} (T : Type v') {M : Type t} {N : Type t'}
  [CommRing A] [CommRing B] [Algebra A B] [CommRing T] [Algebra A T] [Algebra T B]
  [IsScalarTower A T B] [AddCommGroup M] [Module B M] [Module T M] [IsScalarTower T B M]

private noncomputable def fiberProductPullbackToPullbackBaerSum
    (E₁ E₂ : SquareZeroExtension.{w} A B M) :
    AlgHom.pullback (E₁.pullback T).π (E₂.pullback T).π →ₐ[A]
      ((baerSum E₁ E₂).pullback T).Ring :=
  AlgHom.pullbackLift (baerSum E₁ E₂).π (IsScalarTower.toAlgHom A T B)
    ((baerSumMk E₁ E₂).comp <| AlgHom.pullbackLift E₁.π E₂.π
      ((AlgHom.pullbackFst E₁.π (IsScalarTower.toAlgHom A T B)).comp
        (AlgHom.pullbackFst (E₁.pullback T).π (E₂.pullback T).π))
      ((AlgHom.pullbackFst E₂.π (IsScalarTower.toAlgHom A T B)).comp
        (AlgHom.pullbackSnd (E₁.pullback T).π (E₂.pullback T).π))
      (by
        ext p
        simpa [π_pullbackFst] using
          congrArg (algebraMap T B) (AlgHom.mem_pullback_iff.1 p.property)))
    ((E₁.pullback T).π.comp (AlgHom.pullbackFst (E₁.pullback T).π (E₂.pullback T).π))
    (by ext p; simp)

/-- Pullback along `T → B` commutes with the Baer sum:
`E₁.pullback T + E₂.pullback T ⟶ (E₁ + E₂).pullback T`. -/
noncomputable def baerSumPullbackHom (E₁ E₂ : SquareZeroExtension.{w} A B M) :
    baerSum (E₁.pullback T) (E₂.pullback T) ⟶ (baerSum E₁ E₂).pullback T :=
  baerSumLift (fiberProductPullbackToPullbackBaerSum T E₁ E₂)
    (fun p ↦ by simp [fiberProductPullbackToPullbackBaerSum])
    (fun m n ↦ by
      apply AlgHom.pullback_ext
      · simp only [fiberProductPullbackToPullbackBaerSum, AlgHom.pullbackLift_apply,
          AlgHom.comp_apply]
        refine (congrArg (baerSumMk E₁ E₂) ?_).trans (baerSumMk_ι_ι E₁ E₂ m n)
        exact Subtype.ext (Prod.ext (by simp) (by simp))
      · simp [fiberProductPullbackToPullbackBaerSum])

/-- First-projection formula for `baerSumPullbackHom T E₁ E₂` on fiber-product elements. -/
@[simp, grind =] theorem pullbackFst_baerSumPullbackHom_baerSumMk
    (E₁ E₂ : SquareZeroExtension.{w} A B M)
    (p : AlgHom.pullback (E₁.pullback T).π (E₂.pullback T).π) :
    AlgHom.pullbackFst (baerSum E₁ E₂).π (IsScalarTower.toAlgHom A T B)
        ((baerSumPullbackHom T E₁ E₂).toAlgHom (baerSumMk (E₁.pullback T) (E₂.pullback T) p)) =
      baerSumMk E₁ E₂
        ⟨(AlgHom.pullbackFst E₁.π (IsScalarTower.toAlgHom A T B) p.val.1,
          AlgHom.pullbackFst E₂.π (IsScalarTower.toAlgHom A T B) p.val.2),
        AlgHom.mem_pullback_iff.2 (by
          rw [AlgHom.pullbackFst_apply, AlgHom.pullbackFst_apply, π_pullbackFst, π_pullbackFst]
          exact congrArg (algebraMap T B) (AlgHom.mem_pullback_iff.1 p.property))⟩ := by
  have h1 : (baerSumPullbackHom T E₁ E₂).toAlgHom (baerSumMk (E₁.pullback T) (E₂.pullback T) p) =
      fiberProductPullbackToPullbackBaerSum T E₁ E₂ p :=
    baerSumLift_toAlgHom_baerSumMk _ _ _ p
  rw [h1, fiberProductPullbackToPullbackBaerSum,
    AlgHom.pullbackFst_pullbackLift_apply, AlgHom.comp_apply]
  exact congrArg (baerSumMk E₁ E₂) (Subtype.ext (by simp))

/-- Pullback along `T → B` commutes with negation: `-(E.pullback T) ⟶ (-E).pullback T`. -/
noncomputable def negPullbackHom (E : SquareZeroExtension.{w} A B M) :
    neg (E.pullback T) ⟶ (neg E).pullback T where
  toAlgHom := AlgHom.pullbackLift (neg E).π (IsScalarTower.toAlgHom A T B)
    (AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B)) (E.pullback T).π (by ext x; simp)
  π_toAlgHom x := by simp
  toAlgHom_ι m := by apply AlgHom.pullback_ext <;> simp

/-- First-projection formula for `negPullbackHom T E`. -/
@[simp, grind =] theorem pullbackFst_negPullbackHom_apply
    (E : SquareZeroExtension.{w} A B M) (x : (E.pullback T).Ring) :
    AlgHom.pullbackFst (neg E).π (IsScalarTower.toAlgHom A T B)
        ((negPullbackHom T E).toAlgHom x) =
      AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B) x := by
  simp [negPullbackHom]

/-- Pushout along `f : M →ₗ[B] N` commutes with pullback along `T → B`:
`(E.pullback T).pushout (f.restrictScalars T) ⟶ (E.pushout f).pullback T`. -/
noncomputable def pushoutPullbackHom
    [AddCommGroup N] [Module B N] [Module T N] [IsScalarTower T B N]
    (E : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) :
    (E.pullback T).pushout (f.restrictScalars T) ⟶ (E.pushout f).pullback T :=
  pushoutDesc ((E.pushout f).pullback T)
    (AlgHom.pullbackLift (E.pushout f).π (IsScalarTower.toAlgHom A T B)
      ((E.toPushout f).comp (AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B)))
      (E.pullback T).π (by ext x; simp))
    (fun x ↦ by simp) (fun m ↦ by apply AlgHom.pullback_ext <;> simp)

/-- First-projection formula for `pushoutPullbackHom T E f` on pushed-out elements. -/
@[simp, grind =] theorem pullbackFst_pushoutPullbackHom_toPushout
    [AddCommGroup N] [Module B N] [Module T N] [IsScalarTower T B N]
    (E : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N) (x : (E.pullback T).Ring) :
    AlgHom.pullbackFst (E.pushout f).π (IsScalarTower.toAlgHom A T B)
        ((pushoutPullbackHom T E f).toAlgHom ((E.pullback T).toPushout (f.restrictScalars T) x)) =
      E.toPushout f (AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B) x) := by
  have h1 : (pushoutPullbackHom T E f).toAlgHom ((E.pullback T).toPushout (f.restrictScalars T) x) =
      AlgHom.pullbackLift (E.pushout f).π (IsScalarTower.toAlgHom A T B)
        ((E.toPushout f).comp (AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B)))
        (E.pullback T).π (by ext y; simp) x :=
    pushoutDesc_toPushout _ _ _ _ x
  rw [h1, AlgHom.pullbackFst_pullbackLift_apply, AlgHom.comp_apply]

end PullbackCompatibility
end SquareZeroExtension

namespace Exal
open TauCeti.SquareZeroExtension TauCeti.Exal SquareZeroExtension
section PullbackSemilinear

variable {A : Type u} {B : Type v} (T : Type v) {M N : Type t}
  [CommRing A] [CommRing B] [Algebra A B] [CommRing T] [Algebra A T] [Algebra T B]
  [IsScalarTower A T B] [AddCommGroup M] [Module B M] [Module T M] [IsScalarTower T B M]

/-- Algebra pullback `Exal.pullback T` preserves Baer addition of extension classes. -/
@[simp, grind =] theorem pullback_add (x y : Exal A B M) :
    pullback T (x + y) = pullback T x + pullback T y := by
  induction x using TauCeti.Exal.ind with | h E₁ =>
  induction y using TauCeti.Exal.ind with | h E₂ =>
  simp only [← extensionClass_baerSum, pullback_extensionClass, morphismObstruction_def,
    extensionClass_eq_extensionClass_iff]
  exact ⟨inv (baerSumPullbackHom T E₁ E₂)⟩

/-- Algebra pullback `Exal.pullback T` commutes with negation of extension classes. -/
@[simp, grind =] theorem pullback_neg (x : Exal A B M) :
    pullback T (-x) = -pullback T x := by
  induction x using TauCeti.Exal.ind with | h E =>
  simp only [← extensionClass_neg, pullback_extensionClass, morphismObstruction_def,
    extensionClass_eq_extensionClass_iff]
  exact ⟨inv (negPullbackHom T E)⟩

/-- Algebra pullback `Exal.pullback T` commutes with pushout along any `B`-linear map `f`. -/
theorem pullback_map [AddCommGroup N] [Module B N] [Module T N] [IsScalarTower T B N]
    (f : M →ₗ[B] N) (x : Exal A B M) :
    pullback T (map f x) = map (f.restrictScalars T) (pullback T x) := by
  induction x using TauCeti.Exal.ind with | h E =>
  simp only [map_extensionClass, pullback_extensionClass, morphismObstruction_def,
    extensionClass_eq_extensionClass_iff]
  exact ⟨inv (pushoutPullbackHom T E f)⟩

/-- Algebra pullback `Exal.pullback T` commutes with `S`-scalar multiplication for any scalar
type `S` commuting with both `B` and `T` on `M`. -/
theorem pullback_smul_of_tower {S : Type*} [DistribSMul S M]
    [SMulCommClass S B M] [SMulCommClass S T M] (s : S) (x : Exal A B M) :
    pullback T (s • x) = s • pullback T x := by rw [smul_def', smul_def', pullback_map]; rfl

/-- Algebra pullback `Exal.pullback T` is `(algebraMap T B)`-semilinear:
`pullback T (algebraMap T B t • x) = t • pullback T x`. -/
@[simp, grind =] theorem pullback_smul (t : T) (x : Exal A B M) :
    pullback T (algebraMap T B t • x) = t • pullback T x := by
  rw [smul_def, smul_def, pullback_map,
    show (LinearMap.lsmul B M (algebraMap T B t)).restrictScalars T = LinearMap.lsmul T M t from
      LinearMap.ext (algebraMap_smul B t)]

variable [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [Module A M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M] [IsScalarTower A T M] [IsScalarTower A Tᵐᵒᵖ M]

/-- Algebra pullback `Exal.pullback T` commutes with subtraction of extension classes. -/
@[simp, grind =] theorem pullback_sub (x y : Exal A B M) :
    pullback T (x - y) = pullback T x - pullback T y := by
  rw [sub_eq_add_neg, pullback_add, pullback_neg, ← sub_eq_add_neg]

/-- Algebra pullback bundled as `Exal A B M →ₗ[S] Exal A T M` for scalars commuting with `B`
and `T`. -/
noncomputable def pullbackLinearMap (S : Type*) [Semiring S] [Module S M]
    [SMulCommClass S B M] [SMulCommClass S T M] : Exal A B M →ₗ[S] Exal A T M where
  toFun := pullback T
  map_add' := pullback_add T
  map_smul' := pullback_smul_of_tower T

/-- Function-level formula for `Exal.pullbackLinearMap T S`. -/
theorem pullbackLinearMap_def (S : Type*) [Semiring S] [Module S M]
    [SMulCommClass S B M] [SMulCommClass S T M] :
    ⇑(pullbackLinearMap T S : Exal A B M →ₗ[S] Exal A T M) = pullback T := (rfl)

/-- Pointwise evaluation formula for `Exal.pullbackLinearMap T S`. -/
@[simp, grind =] theorem pullbackLinearMap_apply (S : Type*) [Semiring S] [Module S M]
    [SMulCommClass S B M] [SMulCommClass S T M] (x : Exal A B M) :
    pullbackLinearMap T S x = pullback T x := (rfl)

/-- Algebra pullback bundled as `Exal A B M →ₛₗ[algebraMap T B] Exal A T M`. -/
noncomputable def pullbackSemilinearMap : Exal A B M →ₛₗ[algebraMap T B] Exal A T M where
  toFun := pullback T
  map_add' := pullback_add T
  map_smul' t x := by
    rw [← algebraMap_smul B t x, pullback_smul, algebraMap_smul B t (pullback T x)]

/-- Function-level formula for `Exal.pullbackSemilinearMap T`. -/
theorem pullbackSemilinearMap_def :
    ⇑(pullbackSemilinearMap T : Exal A B M →ₛₗ[algebraMap T B] Exal A T M) = pullback T := (rfl)

/-- Pointwise evaluation formula for `Exal.pullbackSemilinearMap T`. -/
@[simp, grind =] theorem pullbackSemilinearMap_apply (x : Exal A B M) :
    pullbackSemilinearMap T x = pullback T x := (rfl)

end PullbackSemilinear
end Exal

/-! ### 4. The six-term module exact sequence -/

namespace SquareZeroExtension
open TauCeti.SquareZeroExtension
noncomputable section OfModuleExact

variable {A : Type u} {B : Type v} {M₁ M₂ M₃ : Type t}
  [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M₁] [Module B M₁]
  [AddCommGroup M₂] [Module B M₂] [Module Bᵐᵒᵖ M₂] [IsCentralScalar B M₂]
  [Module A M₂] [IsScalarTower A B M₂] [IsScalarTower A Bᵐᵒᵖ M₂]
  [AddCommGroup M₃] [Module B M₃] [Module A M₃]

/-- Given `p : M₂ →ₗ[B] M₃` and `d : Derivation A B M₃`, the `A`-subalgebra
`{z : TrivSqZeroExt B M₂ | p z.snd = d z.fst}` of `TrivSqZeroExt B M₂`. -/
def ofModuleExactSubalgebra (p : M₂ →ₗ[B] M₃) (d : Derivation A B M₃) :
    Subalgebra A (TrivSqZeroExt B M₂) where
  carrier := {z : TrivSqZeroExt B M₂ | p z.snd = d z.fst}
  mul_mem' {x y} hx hy := by
    change p (x * y).snd = d (x * y).fst
    rw [snd_mul, op_smul_eq_smul, map_add, p.map_smul, p.map_smul, hx, hy,
      fst_mul, Derivation.leibniz]
  one_mem' := by change p (1 : TrivSqZeroExt B M₂).snd = d (1 : TrivSqZeroExt B M₂).fst; simp
  add_mem' {x y} hx hy := by
    change p (x + y).snd = d (x + y).fst; rw [snd_add, map_add, hx, hy, fst_add, map_add]
  zero_mem' := by change p (0 : TrivSqZeroExt B M₂).snd = d (0 : TrivSqZeroExt B M₂).fst; simp
  algebraMap_mem' a := by
    change p (algebraMap A (TrivSqZeroExt B M₂) a).snd =
      d (algebraMap A (TrivSqZeroExt B M₂) a).fst
    rw [algebraMap_eq_inl', snd_inl, fst_inl, map_zero, Derivation.map_algebraMap]

/-- Carrier set of `ofModuleExactSubalgebra p d`. -/
theorem ofModuleExactSubalgebra_def (p : M₂ →ₗ[B] M₃) (d : Derivation A B M₃) :
    (ofModuleExactSubalgebra p d : Set (TrivSqZeroExt B M₂)) =
      {z : TrivSqZeroExt B M₂ | p z.snd = d z.fst} := (rfl)

/-- Membership characterization for `ofModuleExactSubalgebra p d`. -/
@[simp, grind =] theorem mem_ofModuleExactSubalgebra
    (p : M₂ →ₗ[B] M₃) (d : Derivation A B M₃) {z : TrivSqZeroExt B M₂} :
    z ∈ ofModuleExactSubalgebra p d ↔ p z.snd = d z.fst := Iff.rfl

variable {i : M₁ →ₗ[B] M₂} {p : M₂ →ₗ[B] M₃}
  (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p)

/-- Given `0 → M₁ → i → M₂ → p → M₃ → 0` exact and `d : Derivation A B M₃`, the subalgebra
`{z : TrivSqZeroExt B M₂ | p z.snd = d z.fst}` as a square-zero extension of `B` by `M₁`. -/
def ofModuleExact (d : Derivation A B M₃) : SquareZeroExtension.{max v t} A B M₁ where
  Ring := ofModuleExactSubalgebra p d
  π := (fstHom A B M₂).comp (ofModuleExactSubalgebra p d).val
  π_surjective b := by
    obtain ⟨m₂, hm₂⟩ := hp (d b); exact ⟨⟨inl b + inr m₂, by simp [hm₂]⟩, by simp⟩
  ι := { toFun m₁ := ⟨inr (i m₁), by simp [hip.apply_apply_eq_zero m₁]⟩
         map_zero' := Subtype.ext (by simp), map_add' m₁ n₁ := Subtype.ext (by simp) }
  ι_injective m₁ n₁ h := hi (inr_injective (congrArg Subtype.val h))
  exact z := by
    refine ⟨fun hz ↦ ?_, by rintro ⟨m₁, rfl⟩; simp⟩
    have hfst : z.val.fst = 0 := hz
    obtain ⟨m₁, hm₁⟩ := (hip z.val.snd).1 <| by
      rw [(mem_ofModuleExactSubalgebra p d).1 z.property, hfst, map_zero]
    exact ⟨m₁, Subtype.ext (TrivSqZeroExt.ext (by simp [hfst]) (by simp [hm₁]))⟩
  mul_ι z m₁ := Subtype.ext <| by change z.val * inr (i m₁) = inr (i (z.val.fst • m₁)); ext <;> simp

/-- The underlying ring of `ofModuleExact hi hp hip d` is `ofModuleExactSubalgebra p d`. -/
theorem ofModuleExact_def (d : Derivation A B M₃) :
    (ofModuleExact hi hp hip d).Ring = ofModuleExactSubalgebra p d := (rfl)

/-- Canonical `A`-algebra inclusion `(ofModuleExact hi hp hip d).Ring →ₐ[A] TrivSqZeroExt B M₂`. -/
def toTrivSqZeroExt (d : Derivation A B M₃) :
    (ofModuleExact hi hp hip d).Ring →ₐ[A] TrivSqZeroExt B M₂ := (ofModuleExactSubalgebra p d).val

/-- The inclusion `toTrivSqZeroExt` is injective. -/
theorem toTrivSqZeroExt_injective (d : Derivation A B M₃) :
    Function.Injective (toTrivSqZeroExt hi hp hip d) := Subtype.val_injective

/-- Under `toTrivSqZeroExt`, the kernel inclusion `ι m₁` maps to `inr (i m₁)`. -/
@[simp, grind =] theorem toTrivSqZeroExt_ι (d : Derivation A B M₃) (m₁ : M₁) :
    toTrivSqZeroExt hi hp hip d ((ofModuleExact hi hp hip d).ι m₁) = inr (i m₁) := (rfl)

/-- The first coordinate of `toTrivSqZeroExt hi hp hip d z` is `(ofModuleExact hi hp hip d).π z`. -/
@[simp, grind =] theorem fst_toTrivSqZeroExt
    (d : Derivation A B M₃) (z : (ofModuleExact hi hp hip d).Ring) :
    (toTrivSqZeroExt hi hp hip d z).fst = (ofModuleExact hi hp hip d).π z := (rfl)

/-- Projection of `ofModuleExact hi hp hip d` equals the first coordinate in
`TrivSqZeroExt B M₂`. -/
theorem ofModuleExact_π (d : Derivation A B M₃) (z : (ofModuleExact hi hp hip d).Ring) :
    (ofModuleExact hi hp hip d).π z = (toTrivSqZeroExt hi hp hip d z).fst := (rfl)

/-- Defining relation `p (toTrivSqZeroExt ... z).snd = d (π z)` on `ofModuleExact`. -/
@[simp, grind =] theorem snd_toTrivSqZeroExt_eq
    (d : Derivation A B M₃) (z : (ofModuleExact hi hp hip d).Ring) :
    p (toTrivSqZeroExt hi hp hip d z).snd = d ((ofModuleExact hi hp hip d).π z) := z.property

/-- Universal lift of `φ : C →ₐ[A] TrivSqZeroExt B M₂` satisfying `p (φ c).snd = d (φ c).fst`
into `(ofModuleExact hi hp hip d).Ring`. -/
def ofModuleExactLift {C : Type*} [CommRing C] [Algebra A C]
    (d : Derivation A B M₃) (φ : C →ₐ[A] TrivSqZeroExt B M₂)
    (hφ : ∀ c, p (φ c).snd = d (φ c).fst) : C →ₐ[A] (ofModuleExact hi hp hip d).Ring :=
  φ.codRestrict (ofModuleExactSubalgebra p d) hφ

/-- Composing `ofModuleExactLift` with `toTrivSqZeroExt` recovers `φ`. -/
theorem ofModuleExactLift_def {C : Type*} [CommRing C] [Algebra A C]
    (d : Derivation A B M₃) (φ : C →ₐ[A] TrivSqZeroExt B M₂)
    (hφ : ∀ c, p (φ c).snd = d (φ c).fst) :
    (toTrivSqZeroExt hi hp hip d).comp (ofModuleExactLift hi hp hip d φ hφ) = φ := (rfl)

/-- Pointwise composition of `toTrivSqZeroExt` with `ofModuleExactLift`. -/
@[simp, grind =] theorem toTrivSqZeroExt_ofModuleExactLift {C : Type*} [CommRing C] [Algebra A C]
    (d : Derivation A B M₃) (φ : C →ₐ[A] TrivSqZeroExt B M₂)
    (hφ : ∀ c, p (φ c).snd = d (φ c).fst) (c : C) :
    toTrivSqZeroExt hi hp hip d (ofModuleExactLift hi hp hip d φ hφ c) = φ c := (rfl)

/-- Projection of `ofModuleExactLift` on `c` equals `(φ c).fst`. -/
@[simp, grind =] theorem ofModuleExact_π_ofModuleExactLift {C : Type*} [CommRing C] [Algebra A C]
    (d : Derivation A B M₃) (φ : C →ₐ[A] TrivSqZeroExt B M₂)
    (hφ : ∀ c, p (φ c).snd = d (φ c).fst) (c : C) :
    (ofModuleExact hi hp hip d).π (ofModuleExactLift hi hp hip d φ hφ c) = (φ c).fst := (rfl)

private def ofModuleExactFiberSum (d₁ d₂ : Derivation A B M₃) :
    AlgHom.pullback (ofModuleExact hi hp hip d₁).π (ofModuleExact hi hp hip d₂).π →ₐ[A]
      (ofModuleExact hi hp hip (d₁ + d₂)).Ring :=
  ofModuleExactLift hi hp hip (d₁ + d₂)
    { toFun q := inl ((ofModuleExact hi hp hip d₁).π q.val.1) +
        inr ((toTrivSqZeroExt hi hp hip d₁ q.val.1).snd +
          (toTrivSqZeroExt hi hp hip d₂ q.val.2).snd)
      map_one' := by ext <;> simp
      map_mul' q r := TrivSqZeroExt.ext (by simp) (by
        have hq := (AlgHom.mem_pullback_iff.1 q.property).symm
        have hr := (AlgHom.mem_pullback_iff.1 r.property).symm
        simp only [Subalgebra.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul, snd_add, snd_inl,
          snd_inr, zero_add, snd_mul, op_smul_eq_smul, fst_toTrivSqZeroExt, hq, hr, fst_add,
          fst_inl, fst_inr, add_zero, smul_add]; abel)
      map_zero' := by ext <;> simp
      map_add' q r := TrivSqZeroExt.ext (by simp) (by
        simp only [Subalgebra.coe_add, Prod.fst_add, Prod.snd_add, map_add, snd_add, snd_inl,
          snd_inr, zero_add]; abel)
      commutes' a := by ext <;> simp [algebraMap_eq_inl'] }
    fun q ↦ by simp [map_add, snd_toTrivSqZeroExt_eq, AlgHom.mem_pullback_iff.1 q.property]

private def ofModuleExactBaerSumHom (d₁ d₂ : Derivation A B M₃) :
    baerSum (ofModuleExact hi hp hip d₁) (ofModuleExact hi hp hip d₂) ⟶
      ofModuleExact hi hp hip (d₁ + d₂) :=
  baerSumLift (ofModuleExactFiberSum hi hp hip d₁ d₂)
    (fun q ↦ by simp [ofModuleExactFiberSum])
    fun _ _ ↦ toTrivSqZeroExt_injective hi hp hip (d₁ + d₂) <| by
      ext <;> simp [ofModuleExactFiberSum]

variable [IsScalarTower A B M₃]

private def ofModuleExactScaleAlgHom (b₀ : B) (d : Derivation A B M₃) :
    (ofModuleExact hi hp hip d).Ring →ₐ[A] (ofModuleExact hi hp hip (b₀ • d)).Ring :=
  ofModuleExactLift hi hp hip (b₀ • d)
    { toFun z := inl ((ofModuleExact hi hp hip d).π z) +
        inr (b₀ • (toTrivSqZeroExt hi hp hip d z).snd)
      map_one' := by ext <;> simp [map_one]
      map_mul' x y := TrivSqZeroExt.ext (by simp [map_mul])
        (by simp [map_mul, op_smul_eq_smul, smul_add, smul_comm b₀])
      map_zero' := by ext <;> simp [map_zero]
      map_add' x y := by ext <;> simp [map_add, smul_add, add_add_add_comm]
      commutes' a := by ext <;> simp [algebraMap_eq_inl'] }
    fun z ↦ by simp [snd_toTrivSqZeroExt_eq]

private def ofModuleExactPushoutSmulHom (b₀ : B) (d : Derivation A B M₃) :
    (ofModuleExact hi hp hip d).pushout (LinearMap.lsmul B M₁ b₀) ⟶
      ofModuleExact hi hp hip (b₀ • d) :=
  pushoutDesc (ofModuleExact hi hp hip (b₀ • d)) (ofModuleExactScaleAlgHom hi hp hip b₀ d)
    (fun z ↦ by simp [ofModuleExactScaleAlgHom])
    (fun m₁ ↦ toTrivSqZeroExt_injective hi hp hip (b₀ • d) <| by
      ext <;> simp [ofModuleExactScaleAlgHom])

end OfModuleExact
end SquareZeroExtension

namespace Exal
open TauCeti.SquareZeroExtension TauCeti.Exal SquareZeroExtension
section DerivExactness

variable {A : Type u} {B : Type v} {M₁ M₂ M₃ : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M₁] [Module A M₁] [Module B M₁] [IsScalarTower A B M₁]
  [AddCommGroup M₂] [Module A M₂] [Module B M₂] [IsScalarTower A B M₂]

/-- Pushing `A`-derivations forward along an injective `B`-linear map `i` is injective. -/
theorem injective_compDer {i : M₁ →ₗ[B] M₂} (hi : Function.Injective i) :
    Function.Injective (i.compDer : Derivation A B M₁ →ₗ[B] Derivation A B M₂) := by
  intro d₁ d₂ h; ext b; exact hi (Derivation.congr_fun h b)

/-- Left exactness of `Derivation A B -` at `Derivation A B M₂` for exact `0 → M₁ → i → M₂ → p`. -/
theorem exact_compDer_compDer [AddCommGroup M₃] [Module A M₃] [Module B M₃] [IsScalarTower A B M₃]
    {i : M₁ →ₗ[B] M₂} {p : M₂ →ₗ[B] M₃} (hi : Function.Injective i) (hip : Function.Exact i p) :
    Function.Exact (i.compDer : Derivation A B M₁ →ₗ[B] Derivation A B M₂)
      (p.compDer : Derivation A B M₂ →ₗ[B] Derivation A B M₃) := by
  intro d₂; refine ⟨fun hd₂ ↦ ?_, ?_⟩
  · have hmem : ∀ b : B, ∃ m₁ : M₁, i m₁ = d₂ b := fun b ↦
      (hip (d₂ b)).1 (by simpa using Derivation.congr_fun hd₂ b)
    classical
    let f : B → M₁ := fun b ↦ Classical.choose (hmem b)
    have hf : ∀ b : B, i (f b) = d₂ b := fun b ↦ Classical.choose_spec (hmem b)
    let lin : B →ₗ[A] M₁ :=
      { toFun := f
        map_add' b₁ b₂ := hi (by rw [i.map_add, hf, hf, hf, d₂.map_add])
        map_smul' a b := hi (by rw [RingHom.id_apply, i.map_smul_of_tower, hf, hf, d₂.map_smul]) }
    refine ⟨Derivation.mk' lin fun b₁ b₂ ↦ hi ?_, ?_⟩
    · change i (f (b₁ * b₂)) = i (b₁ • f b₂ + b₂ • f b₁)
      rw [hf, i.map_add, i.map_smul, i.map_smul, hf, hf, Derivation.leibniz]
    · ext b; exact hf b
  · rintro ⟨d₁, rfl⟩; ext b; exact hip.apply_apply_eq_zero (d₁ b)

end DerivExactness
section ConnectingHom

variable {A : Type u} {B : Type v} {M₁ M₂ M₃ : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M₁] [Module B M₁] [Module Bᵐᵒᵖ M₁] [IsCentralScalar B M₁]
  [Module A M₁] [IsScalarTower A B M₁] [IsScalarTower A Bᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module B M₂] [Module Bᵐᵒᵖ M₂] [IsCentralScalar B M₂]
  [Module A M₂] [IsScalarTower A B M₂] [IsScalarTower A Bᵐᵒᵖ M₂]
  [AddCommGroup M₃] [Module B M₃] [Module A M₃] [IsScalarTower A B M₃]
  {i : M₁ →ₗ[B] M₂} {p : M₂ →ₗ[B] M₃}
  (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p)

/-- The `B`-linear connecting map `Derivation A B M₃ →ₗ[B] Exal A B M₁` attached to a short exact
sequence `0 → M₁ → i → M₂ → p → M₃ → 0` of `B`-modules. -/
noncomputable def connectingHom : Derivation A B M₃ →ₗ[B] Exal A B M₁ where
  toFun d := (ofModuleExact hi hp hip d).extensionClass
  map_add' d₁ d₂ := by
    rw [← extensionClass_baerSum, extensionClass_eq_extensionClass_iff]
    exact ⟨inv (ofModuleExactBaerSumHom hi hp hip d₁ d₂)⟩
  map_smul' b₀ d := by
    dsimp only [RingHom.id_apply]
    rw [smul_extensionClass, extensionClass_eq_extensionClass_iff]
    exact ⟨inv (ofModuleExactPushoutSmulHom hi hp hip b₀ d)⟩

/-- Function-level formula for `Exal.connectingHom`. -/
theorem connectingHom_def :
    ⇑(connectingHom (A := A) hi hp hip) = fun d ↦ (ofModuleExact hi hp hip d).extensionClass :=
  (rfl)

/-- Pointwise evaluation formula for `Exal.connectingHom`. -/
@[simp, grind =] theorem connectingHom_apply (d : Derivation A B M₃) :
    connectingHom hi hp hip d = (ofModuleExact hi hp hip d).extensionClass := (rfl)

/-- Exactness of `Derivation A B M₂ → p.compDer → Derivation A B M₃ → connectingHom` into
`Exal A B M₁`. -/
theorem exact_compDer_connectingHom :
    Function.Exact (p.compDer : Derivation A B M₂ →ₗ[B] Derivation A B M₃)
      (connectingHom hi hp hip) := by
  intro d; rw [connectingHom_apply, extensionClass_eq_zero_iff]; constructor
  · rintro ⟨s⟩
    let φ : B →ₐ[A] TrivSqZeroExt B M₂ := (toTrivSqZeroExt hi hp hip d).comp s.toAlgHom
    have hφ_fst : ∀ b : B, (φ b).fst = b := fun b ↦ by simp [φ]
    let D : Derivation A B M₂ :=
      Derivation.mk' (((sndHom B M₂).restrictScalars A).comp φ.toLinearMap) fun b₁ b₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, sndHom_apply,
          AlgHom.toLinearMap_apply, map_mul, snd_mul, op_smul_eq_smul, hφ_fst]
    refine ⟨D, ?_⟩; ext b
    exact (snd_toTrivSqZeroExt_eq hi hp hip d (s.toAlgHom b)).trans (congrArg d (s.π_toAlgHom b))
  · rintro ⟨D, rfl⟩
    let φ : B →ₐ[A] TrivSqZeroExt B M₂ :=
      { toFun b := inl b + inr (D b), map_one' := by simp, map_zero' := by simp
        map_mul' b₁ b₂ := by ext <;> simp [op_smul_eq_smul]
        map_add' b₁ b₂ := by ext <;> simp
        commutes' a := by ext <;> simp [algebraMap_eq_inl'] }
    exact ⟨{
      toAlgHom := ofModuleExactLift hi hp hip (p.compDer D) φ fun b ↦ by simp [φ]
      π_toAlgHom b := by simp [φ] }⟩

/-- Exactness of `Derivation A B M₃ → connectingHom → Exal A B M₁ → Exal.lmap i → Exal A B M₂`. -/
theorem exact_connectingHom_lmap :
    Function.Exact (connectingHom hi hp hip) (lmap (A := A) i) := by
  intro x; induction x using TauCeti.Exal.ind with | h E =>
  rw [lmap_apply, map_extensionClass, extensionClass_eq_zero_iff]; constructor
  · rintro ⟨s⟩
    let ψ : E.Ring →ₐ[A] TrivSqZeroExt B M₂ := (inv s.toHom).toAlgHom.comp (E.toPushout i)
    have hψ_fst : ∀ y : E.Ring, (ψ y).fst = E.π y := fun y ↦ by
      change (squareZero A B M₂).π ((inv s.toHom).toAlgHom (E.toPushout i y)) = E.π y
      rw [Hom.π_toAlgHom, π_toPushout]
    have hψ_ι : ∀ m₁ : M₁, ψ (E.ι m₁) = inr (i m₁) := fun m₁ ↦ by
      change (inv s.toHom).toAlgHom (E.toPushout i (E.ι m₁)) = (squareZero A B M₂).ι (i m₁)
      rw [toPushout_ι, Hom.toAlgHom_ι]
    let g : E.Ring →ₗ[A] M₃ :=
      (p.restrictScalars A).comp (((sndHom B M₂).restrictScalars A).comp ψ.toLinearMap)
    have hg_ker : LinearMap.ker E.π.toLinearMap ≤ LinearMap.ker g := by
      intro y hy; obtain ⟨m₁, rfl⟩ := (E.exact y).1 hy; simp [g, hψ_ι, hip.apply_apply_eq_zero]
    let d₀ : B →ₗ[A] M₃ := (E.π.toLinearMap.liftOfSurjective E.π_surjective) ⟨g, hg_ker⟩
    have hd₀_π : ∀ y : E.Ring, d₀ (E.π y) = p (ψ y).snd := fun _ ↦
      LinearMap.equivOfSurjective_apply E.π_surjective hg_ker
    let d : Derivation A B M₃ :=
      Derivation.mk' d₀ fun b₁ b₂ ↦ by
        obtain ⟨y₁, rfl⟩ := E.π_surjective b₁; obtain ⟨y₂, rfl⟩ := E.π_surjective b₂
        change d₀ (E.π y₁ * E.π y₂) = E.π y₁ • d₀ (E.π y₂) + E.π y₂ • d₀ (E.π y₁)
        rw [← map_mul, hd₀_π, hd₀_π, hd₀_π, map_mul, snd_mul, op_smul_eq_smul,
          hψ_fst, hψ_fst, p.map_add, p.map_smul, p.map_smul]
    refine ⟨d, ?_⟩; rw [connectingHom_apply, extensionClass_eq_extensionClass_iff]
    exact ⟨inv {
      toAlgHom := ofModuleExactLift hi hp hip d ψ fun y ↦ by rw [hψ_fst]; exact (hd₀_π y).symm
      π_toAlgHom y := by simp [hψ_fst]
      toAlgHom_ι m₁ := toTrivSqZeroExt_injective hi hp hip d (by simp [hψ_ι]) }⟩
  · rintro ⟨d, hd⟩
    have hEq :
        (E.pushout i).extensionClass = ((ofModuleExact hi hp hip d).pushout i).extensionClass := by
      rw [← map_extensionClass, ← map_extensionClass, ← hd, connectingHom_apply]
    rw [← extensionClass_eq_zero_iff, hEq, ← extensionClass_squareZero A B M₂,
      extensionClass_eq_extensionClass_iff]
    exact ⟨pushoutDesc (squareZero A B M₂) (toTrivSqZeroExt hi hp hip d)
      (fst_toTrivSqZeroExt hi hp hip d) (toTrivSqZeroExt_ι hi hp hip d)⟩

variable [Module Bᵐᵒᵖ M₃] [IsCentralScalar B M₃] [IsScalarTower A Bᵐᵒᵖ M₃] in
include hi hp hip in
/-- Exactness of `Exal A B M₁ → Exal.lmap i → Exal A B M₂ → Exal.lmap p → Exal A B M₃`. -/
theorem exact_lmap_lmap : Function.Exact (lmap (A := A) i) (lmap (A := A) p) := by
  intro y; refine ⟨fun hy ↦ ?_, ?_⟩
  · induction y using TauCeti.Exal.ind with | h E =>
    rw [lmap_apply, map_extensionClass, extensionClass_eq_zero_iff] at hy; obtain ⟨s⟩ := hy
    let ψ : E.Ring →ₐ[A] TrivSqZeroExt B M₃ := (inv s.toHom).toAlgHom.comp (E.toPushout p)
    have hψ_fst : ∀ z : E.Ring, (ψ z).fst = E.π z := fun z ↦ by
      change (squareZero A B M₃).π ((inv s.toHom).toAlgHom (E.toPushout p z)) = E.π z
      rw [Hom.π_toAlgHom, π_toPushout]
    have hψ_ι : ∀ m₂ : M₂, ψ (E.ι m₂) = inr (p m₂) := fun m₂ ↦ by
      change (inv s.toHom).toAlgHom (E.toPushout p (E.ι m₂)) = (squareZero A B M₃).ι (p m₂)
      rw [toPushout_ι, Hom.toAlgHom_ι]
    let R₁ : Subalgebra A E.Ring := AlgHom.equalizer ψ ((inlAlgHom A B M₃).comp E.π)
    have mem_R₁ : ∀ {z : E.Ring}, z ∈ R₁ ↔ (ψ z).snd = 0 := fun {z} ↦ by
      rw [AlgHom.mem_equalizer, AlgHom.comp_apply, inlAlgHom_apply]
      exact ⟨fun h ↦ by simpa using congrArg snd h,
        fun h ↦ TrivSqZeroExt.ext (by simp [hψ_fst]) (by simp [h])⟩
    let E₁ : SquareZeroExtension.{max v t} A B M₁ :=
      { Ring := R₁, π := E.π.comp R₁.val
        π_surjective b := by
          obtain ⟨z, rfl⟩ := E.π_surjective b; obtain ⟨m₂, hm₂⟩ := hp (ψ z).snd
          exact ⟨⟨z - E.ι m₂, mem_R₁.2 (by rw [_root_.map_sub, hψ_ι, snd_sub, snd_inr, hm₂,
            sub_self])⟩, by simp⟩
        ι :=
          { toFun m₁ := ⟨E.ι (i m₁), mem_R₁.2 (by rw [hψ_ι, hip.apply_apply_eq_zero, snd_inr])⟩
            map_zero' := Subtype.ext (by simp), map_add' m₁ n₁ := Subtype.ext (by simp) }
        ι_injective m₁ n₁ h := hi (E.ι_injective (congrArg Subtype.val h))
        exact z := by
          refine ⟨fun hz ↦ ?_, by rintro ⟨m₁, rfl⟩; exact E.π_ι (i m₁)⟩
          obtain ⟨m₂, hm₂⟩ := (E.exact z.val).1 hz
          have hs : (ψ z.val).snd = 0 := mem_R₁.1 z.property; rw [← hm₂, hψ_ι, snd_inr] at hs
          obtain ⟨m₁, rfl⟩ := (hip m₂).1 hs; exact ⟨m₁, Subtype.ext hm₂⟩
        mul_ι z m₁ := Subtype.ext <| by
          change z.val * E.ι (i m₁) = E.ι (i (E.π z.val • m₁)); rw [E.mul_ι, i.map_smul] }
    refine ⟨E₁.extensionClass, ?_⟩
    rw [lmap_apply, map_extensionClass, extensionClass_eq_extensionClass_iff]
    exact ⟨pushoutDesc E R₁.val (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  · rintro ⟨x, rfl⟩; rw [lmap_apply, lmap_apply, ← map_comp, hip.linearMap_comp_eq_zero, zero_map]

end ConnectingHom

/-! ### 5. Concrete non-vacuity witness on nontrivial carriers -/
section ConnectingHomWitness

/-- Opposite `ℤ`-module structure on `ZMod 2` agreeing with the left `ℤ`-action. -/
@[instance_reducible] def zmodTwoIntOpModule : Module ℤᵐᵒᵖ (ZMod 2) :=
  Module.compHom (ZMod 2) ((RingHom.id ℤ).fromOpposite fun _ _ ↦ Commute.all _ _)
attribute [local instance] zmodTwoIntOpModule

private theorem zmodTwoIntOpModule_def (n : ℤ) (x : ZMod 2) : MulOpposite.op n • x = n • x :=
  MulAction.compHom_smul_def ((RingHom.id ℤ).fromOpposite fun _ _ ↦ Commute.all _ _).toMonoidHom
    (MulOpposite.op n) x

/-- Centrality of the `ℤ`-bimodule action on `ZMod 2`. -/
theorem zmodTwoIntIsCentralScalar : IsCentralScalar ℤ (ZMod 2) := ⟨zmodTwoIntOpModule_def⟩

/-- Compatibility of left and opposite `ℤ`-actions on `ZMod 2`. -/
theorem zmodTwoIntOpScalarTower : IsScalarTower ℤ ℤᵐᵒᵖ (ZMod 2) :=
  ⟨fun a b x ↦ by
    rw [← MulOpposite.op_unop b, zmodTwoIntOpModule_def, ← MulOpposite.op_smul,
      zmodTwoIntOpModule_def, smul_eq_mul, mul_smul]⟩
attribute [local instance] zmodTwoIntIsCentralScalar zmodTwoIntOpScalarTower

local notation "B₀" => TrivSqZeroExt ℤ (ZMod 2)

/-- Augmentation `B₀`-module structure on `ℤ` via `fstHom`. -/
@[instance_reducible] def intAugModule : Module B₀ ℤ :=
  Module.compHom ℤ (fstHom ℤ ℤ (ZMod 2)).toRingHom

/-- Opposite augmentation `B₀`-module structure on `ℤ` via `fstHom`. -/
@[instance_reducible] def intAugOpModule : Module B₀ᵐᵒᵖ ℤ :=
  Module.compHom ℤ ((fstHom ℤ ℤ (ZMod 2)).toRingHom.fromOpposite fun _ _ ↦ Commute.all _ _)

/-- Augmentation `B₀`-module structure on `ZMod 2` via `fstHom`. -/
@[instance_reducible] def zmodTwoAugModule : Module B₀ (ZMod 2) :=
  Module.compHom (ZMod 2) (fstHom ℤ ℤ (ZMod 2)).toRingHom
attribute [local instance] intAugModule intAugOpModule zmodTwoAugModule
private theorem intAugModule_def (x : B₀) (n : ℤ) : x • n = x.fst • n :=
  MulAction.compHom_smul_def (fstHom ℤ ℤ (ZMod 2)).toRingHom.toMonoidHom x n

private theorem intAugOpModule_def (x : B₀) (n : ℤ) : MulOpposite.op x • n = x.fst • n :=
  MulAction.compHom_smul_def
    ((fstHom ℤ ℤ (ZMod 2)).toRingHom.fromOpposite fun _ _ ↦ Commute.all _ _).toMonoidHom (.op x) n

private theorem zmodTwoAugModule_def (x : B₀) (y : ZMod 2) : x • y = x.fst • y :=
  MulAction.compHom_smul_def (fstHom ℤ ℤ (ZMod 2)).toRingHom.toMonoidHom x y

/-- Centrality of the augmentation `B₀`-action on `ℤ`. -/
theorem intAugIsCentralScalar : IsCentralScalar B₀ ℤ :=
  ⟨fun x n ↦ (intAugOpModule_def x n).trans (intAugModule_def x n).symm⟩

/-- Scalar tower `ℤ → B₀ → ℤ` for the augmentation action. -/
theorem intAugScalarTower : IsScalarTower ℤ B₀ ℤ :=
  ⟨fun _ _ _ ↦ by rw [intAugModule_def, fst_smul, smul_assoc, ← intAugModule_def]⟩

/-- Opposite scalar tower `ℤ → B₀ᵐᵒᵖ → ℤ` for the augmentation action. -/
theorem intAugOpScalarTower : IsScalarTower ℤ B₀ᵐᵒᵖ ℤ :=
  ⟨fun _ x _ ↦ by
    rw [← MulOpposite.op_unop x, intAugOpModule_def, ← MulOpposite.op_smul, intAugOpModule_def,
      fst_smul, smul_assoc]⟩

/-- Scalar tower `ℤ → B₀ → ZMod 2` for the augmentation action. -/
theorem zmodTwoAugScalarTower : IsScalarTower ℤ B₀ (ZMod 2) :=
  ⟨fun _ _ _ ↦ by rw [zmodTwoAugModule_def, fst_smul, smul_assoc, ← zmodTwoAugModule_def]⟩
attribute [local instance] intAugIsCentralScalar intAugScalarTower intAugOpScalarTower
  zmodTwoAugScalarTower

/-- Multiplication by `2` on `ℤ` as a `B₀`-linear map. -/
def mulTwoAugLinearMap : ℤ →ₗ[B₀] ℤ := (2 : ℤ) • LinearMap.id

/-- Definitional formula for `mulTwoAugLinearMap`. -/
theorem mulTwoAugLinearMap_def : mulTwoAugLinearMap = (2 : ℤ) • (LinearMap.id : ℤ →ₗ[B₀] ℤ) := (rfl)

/-- Pointwise evaluation formula for `mulTwoAugLinearMap`. -/
@[simp, grind =] theorem mulTwoAugLinearMap_apply (n : ℤ) : mulTwoAugLinearMap n = 2 * n := by
  simp [mulTwoAugLinearMap_def, two_smul, two_mul]

/-- Modulo-`2` reduction `ℤ → ZMod 2` as a `B₀`-linear map. -/
def intCastAugLinearMap : ℤ →ₗ[B₀] ZMod 2 where
  toFun n := (n : ZMod 2)
  map_add' := Int.cast_add
  map_smul' x n := by
    rw [RingHom.id_apply, zmodTwoAugModule_def, intAugModule_def,
      smul_eq_mul, Int.cast_mul, zsmul_eq_mul]

/-- Function-level formula for `intCastAugLinearMap`. -/
theorem intCastAugLinearMap_def : ⇑intCastAugLinearMap = Int.cast := (rfl)

/-- Pointwise evaluation formula for `intCastAugLinearMap`. -/
@[simp, grind =] theorem intCastAugLinearMap_apply (n : ℤ) :
    intCastAugLinearMap n = (n : ZMod 2) := (rfl)

/-- The `ℤ`-derivation `TrivSqZeroExt ℤ (ZMod 2) → ZMod 2` projecting onto `x.snd`. -/
def sndDerivationTrivSqZeroExtZModTwo : Derivation ℤ B₀ (ZMod 2) :=
  Derivation.mk' (sndHom ℤ (ZMod 2)) fun x y ↦ by
    rw [sndHom_apply, sndHom_apply, sndHom_apply, snd_mul, zmodTwoIntOpModule_def,
      ← zmodTwoAugModule_def, ← zmodTwoAugModule_def]

/-- Function-level formula for `sndDerivationTrivSqZeroExtZModTwo`. -/
theorem sndDerivationTrivSqZeroExtZModTwo_def :
    ⇑sndDerivationTrivSqZeroExtZModTwo = TrivSqZeroExt.snd := (rfl)

/-- Pointwise evaluation formula for `sndDerivationTrivSqZeroExtZModTwo`. -/
@[simp, grind =] theorem sndDerivationTrivSqZeroExtZModTwo_apply (x : B₀) :
    sndDerivationTrivSqZeroExtZModTwo x = x.snd := (rfl)

/-- Concrete non-vacuity witness on nontrivial carriers (`A = ℤ`,
`B = TrivSqZeroExt ℤ (ZMod 2)`, `M₁ = M₂ = ℤ`, `M₃ = ZMod 2`): `0 → ℤ →(2 • id) ℤ → ZMod 2 → 0` is
exact, and `Exal.connectingHom` maps `x ↦ x.snd` to a nonzero class in `Exal ℤ B ℤ` annihilated by
`(inl 2 : B)` and `lmap (2 • id)`. -/
theorem connectingHom_trivSqZeroExt_zmodTwo_ne_zero :
    Nontrivial B₀ ∧ Nontrivial ℤ ∧ Nontrivial (ZMod 2) ∧
      ∃ (hi : Function.Injective mulTwoAugLinearMap)
        (hp : Function.Surjective intCastAugLinearMap)
        (hip : Function.Exact mulTwoAugLinearMap intCastAugLinearMap),
        connectingHom hi hp hip sndDerivationTrivSqZeroExtZModTwo ≠ 0 ∧
        (inl 2 : B₀) • connectingHom hi hp hip sndDerivationTrivSqZeroExtZModTwo = 0 ∧
        lmap mulTwoAugLinearMap
          (connectingHom hi hp hip sndDerivationTrivSqZeroExtZModTwo) = 0 := by
  have hi : Function.Injective mulTwoAugLinearMap := fun a b h ↦ by
    rw [mulTwoAugLinearMap_apply, mulTwoAugLinearMap_apply] at h; omega
  have hp : Function.Surjective intCastAugLinearMap := ZMod.intCast_surjective
  have hip : Function.Exact mulTwoAugLinearMap intCastAugLinearMap := fun n ↦ by
    rw [intCastAugLinearMap_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [mulTwoAugLinearMap_apply, hk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, mulTwoAugLinearMap_apply]⟩⟩
  refine ⟨inferInstance, inferInstance, inferInstance, hi, hp, hip, ?_, ?_,
    (exact_connectingHom_lmap hi hp hip).apply_apply_eq_zero _⟩
  · intro h0
    obtain ⟨D, hD⟩ :=
      (exact_compDer_connectingHom hi hp hip sndDerivationTrivSqZeroExtZModTwo).1 h0
    let e : B₀ := inr 1
    have he2 : e + e = 0 := TrivSqZeroExt.ext (by simp [e]) (by decide)
    have hDe : D e = 0 := by
      have hDe_two : D e + D e = 0 := by rw [← _root_.map_add, he2, _root_.map_zero]
      omega
    have h1 : (intCastAugLinearMap.compDer D) e = 0 := by simp [hDe]
    rw [hD, sndDerivationTrivSqZeroExtZModTwo_apply, snd_inr] at h1; exact one_ne_zero h1
  · rw [← LinearMap.map_smul]
    have hsmul : (inl 2 : B₀) • sndDerivationTrivSqZeroExtZModTwo = 0 := by
      ext x; rw [smul_apply, zero_apply, sndDerivationTrivSqZeroExtZModTwo_apply,
        zmodTwoAugModule_def, fst_inl]
      exact (by decide : ∀ y : ZMod 2, (2 : ℤ) • y = 0) x.snd
    rw [hsmul, _root_.map_zero]

end ConnectingHomWitness
end Exal
end PaperLib
