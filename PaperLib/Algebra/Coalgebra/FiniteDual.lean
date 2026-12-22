module

public import PaperLib.Algebra.Coalgebra.Duality
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Coalgebra, Bialgebra, and Hopf Structures on Sweedler's Finite Dual

Equips Sweedler's finite dual `Algebra.FiniteDual K A` over a field `K` with its coalgebra,
bialgebra, and Hopf algebra structures, contravariant functoriality, finite-dimensional comparison
with `TauCeti.ConvolutionDual`, and group-like character/units isomorphisms. Explicit witnesses
over `ℚ` are provided in `PaperLib.Algebra.Coalgebra.FiniteDual.Witnesses`.

## Main declarations

- `TensorProduct.dualDistrib_injective`, `TensorProduct.dualDistribTriple`,
  `TensorProduct.dualDistribTriple_injective`: injectivity of dual-tensor distribution maps.
- `Algebra.FiniteDual`, `Algebra.FiniteDual.toDualLinearMap`,
  `Algebra.FiniteDual.toDualLinearEquiv`, `Algebra.FiniteDual.toDualTensor`,
  `Algebra.FiniteDual.toDualTriple`, `Algebra.FiniteDual.exists_comul_tensor`,
  `Algebra.FiniteDual.instCoalgebra`, `Algebra.FiniteDual.instIsCocomm`,
  `Algebra.FiniteDual.equivConvolutionDual`, `Algebra.FiniteDual.mapCoalgHom`,
  `Algebra.FiniteDual.mapCoalgEquiv`: coalgebra API.
- `Algebra.FiniteDual.counit_mem_sweedlerFiniteDual`,
  `Algebra.FiniteDual.convMul_mem_sweedlerFiniteDual`, `Algebra.FiniteDual.instRing`,
  `Algebra.FiniteDual.instAlgebra`, `Algebra.FiniteDual.instBialgebra`,
  `Algebra.FiniteDual.toConvAlgHom`, `Algebra.FiniteDual.toConvLinearMapHom`,
  `Algebra.FiniteDual.bialgEquivConvolutionDual`, `Algebra.FiniteDual.mapBialgHom`,
  `Algebra.FiniteDual.mapBialgEquiv`, `Algebra.FiniteDual.antipode_mem_sweedlerFiniteDual`,
  `Algebra.FiniteDual.instHopfAlgebra`: bialgebra and Hopf algebra API.
- `Algebra.FiniteDual.algHomMem`, `Algebra.FiniteDual.isGroupLikeElem_iff`,
  `Algebra.FiniteDual.groupLikeEquivAlgHom`, `Algebra.FiniteDual.groupLikeUnitsEquivAlgHomUnits`,
  `Algebra.FiniteDual.groupLikeUnitsEquivSubtypeUnits`: group-like character and unit bridges.

## References

* G. Militaru, *The automorphisms group and the classification of gradings of finite dimensional
  associative algebras*, arXiv:2105.12669 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct _root_.Coalgebra

/-! ### 1. Field dual-tensor injectivity -/

namespace TensorProduct

private lemma exists_finiteDimensional_lTensor_range {K M N : Type*}
    [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (w : Module.Dual K M ⊗[K] Module.Dual K N) :
    ∃ U : Subspace K (Module.Dual K N),
      FiniteDimensional K U ∧ w ∈ LinearMap.range (U.subtype.lTensor (Module.Dual K M)) := by
  induction w using TensorProduct.inductionOn with
  | tmul f g => exact ⟨K ∙ g, inferInstance, f ⊗ₜ[K] ⟨g, Submodule.mem_span_singleton_self g⟩, rfl⟩
  | add _ _ h₁ h₂ =>
      obtain ⟨U₁, _, u₁, rfl⟩ := h₁; obtain ⟨U₂, _, u₂, rfl⟩ := h₂
      refine ⟨U₁ ⊔ U₂, Submodule.finiteDimensional_sup U₁ U₂,
        (Submodule.inclusion (le_sup_left : U₁ ≤ U₁ ⊔ U₂)).lTensor _ u₁ +
        (Submodule.inclusion (le_sup_right : U₂ ≤ U₁ ⊔ U₂)).lTensor _ u₂, ?_⟩
      simp only [map_add, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        Submodule.subtype_comp_inclusion]

/-- Over a field `K`, `TensorProduct.dualDistrib K M N` is injective for arbitrary `K`-vector
spaces `M` and `N`. -/
theorem dualDistrib_injective {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] : Function.Injective (TensorProduct.dualDistrib K M N) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
  obtain ⟨U, hU, u, rfl⟩ := exists_finiteDimensional_lTensor_range w
  let evalU : N →ₗ[K] Module.Dual K U := U.subtype.dualMap ∘ₗ Module.Dual.eval K N
  have hsurj : Function.Surjective evalU := by
    rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
    intro Φ hΦ; obtain ⟨⟨g, hg⟩, rfl⟩ := (Module.evalEquiv K U).surjective Φ
    have hg0 : g = 0 := LinearMap.ext fun n ↦
      (Submodule.mem_dualAnnihilator _).mp hΦ (evalU n) (LinearMap.mem_range_self evalU n)
    rw [show (⟨g, hg⟩ : U) = 0 from Subtype.ext hg0, map_zero]
  have hcomp_eval : ∀ (v : Module.Dual K M ⊗[K] U) (n : N) (m : M),
      LinearMap.tensorComponent (evalU n) v m =
        TensorProduct.dualDistrib K M N (U.subtype.lTensor (Module.Dual K M) v) (m ⊗ₜ[K] n) := by
    intro v n m; induction v using TensorProduct.inductionOn with
    | tmul _ _ => simp [evalU, mul_comm]
    | add _ _ hv₁ hv₂ => simp [hv₁, hv₂]
  have hu0 : u = 0 := TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun Φ ↦ by
    obtain ⟨n, rfl⟩ := hsurj Φ
    simpa using LinearMap.ext fun m ↦ (hcomp_eval u n m).trans (DFunLike.congr_fun hw (m ⊗ₜ[K] n))
  rw [hu0, map_zero]

private lemma map_injective_of_field {K M M' N N' : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']
    {f : M →ₗ[K] M'} {g : N →ₗ[K] N'} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g', hg'⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact Function.LeftInverse.injective (g := TensorProduct.map f' g') fun x ↦ by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hf', hg', TensorProduct.map_id,
      LinearMap.id_apply]

/-- Canonical `K`-linear embedding `(M* ⊗ (N* ⊗ P*)) →ₗ[K] (M ⊗ (N ⊗ P))*`. -/
def dualDistribTriple (K M N P : Type*) [CommSemiring K] [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] [AddCommMonoid P] [Module K P] :
    Module.Dual K M ⊗[K] (Module.Dual K N ⊗[K] Module.Dual K P) →ₗ[K]
      Module.Dual K (M ⊗[K] (N ⊗[K] P)) :=
  TensorProduct.dualDistrib K M (N ⊗[K] P) ∘ₗ
    (TensorProduct.dualDistrib K N P).lTensor (Module.Dual K M)

/-- Definitional unfolding of `TensorProduct.dualDistribTriple`. -/
theorem dualDistribTriple_def (K M N P : Type*) [CommSemiring K] [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] [AddCommMonoid P] [Module K P] :
    dualDistribTriple K M N P = TensorProduct.dualDistrib K M (N ⊗[K] P) ∘ₗ
      (TensorProduct.dualDistrib K N P).lTensor (Module.Dual K M) := rfl

@[simp, grind =] theorem dualDistribTriple_tmul_apply {K M N P : Type*} [CommSemiring K]
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    [AddCommMonoid P] [Module K P] (f : Module.Dual K M) (g : Module.Dual K N)
    (h : Module.Dual K P) (m : M) (n : N) (p : P) :
    dualDistribTriple K M N P (f ⊗ₜ[K] (g ⊗ₜ[K] h)) (m ⊗ₜ[K] (n ⊗ₜ[K] p)) = f m * (g n * h p) :=
  rfl

/-- Over a field `K`, `TensorProduct.dualDistribTriple K M N P` is injective. -/
theorem dualDistribTriple_injective {K M N P : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] :
    Function.Injective (dualDistribTriple K M N P) :=
  (dualDistrib_injective (K := K)).comp
    (map_injective_of_field Function.injective_id (dualDistrib_injective (K := K)))

end TensorProduct

/-! ### 2. The carrier `Algebra.FiniteDual` -/

namespace Algebra

universe u v

/-- Sweedler's finite dual `A°` of a `K`-algebra `A` over a field `K`. -/
structure FiniteDual (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] where
  /-- Underlying `K`-linear functional on `A`. -/
  toDual : Module.Dual K A
  /-- Witness that `toDual` lies in `Algebra.sweedlerFiniteDual K A`. -/
  mem_sweedlerFiniteDual : toDual ∈ Algebra.sweedlerFiniteDual K A

namespace FiniteDual

section ModuleStructure
variable {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]

/-- Functional evaluation coercion for `Algebra.FiniteDual`. -/
instance instFunLike : FunLike (FiniteDual K A) A K where
  coe f := f.toDual
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- Extensionality for `Algebra.FiniteDual`. -/
@[ext] theorem ext {f g : FiniteDual K A} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Injectivity of `FiniteDual.toDual`. -/
theorem toDual_injective : Function.Injective (toDual : FiniteDual K A → Module.Dual K A) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- `LinearMapClass` instance for `Algebra.FiniteDual`. -/
instance instLinearMapClass : LinearMapClass (FiniteDual K A) K A K where
  map_add f := f.toDual.map_add; map_smulₛₗ f := f.toDual.map_smul

@[simp] theorem coe_mk (f : Module.Dual K A) (hf : f ∈ sweedlerFiniteDual K A) (x : A) :
    (⟨f, hf⟩ : FiniteDual K A) x = f x := rfl

@[simp] theorem toDual_apply (f : FiniteDual K A) (x : A) : f.toDual x = f x := rfl

/-- Additive commutative group structure on `Algebra.FiniteDual K A`. -/
instance instAddCommGroup : AddCommGroup (FiniteDual K A) :=
  let : Zero (FiniteDual K A) := ⟨⟨0, (sweedlerFiniteDual K A).zero_mem⟩⟩
  let : Add (FiniteDual K A) := ⟨fun f g ↦ ⟨f.toDual + g.toDual,
    (sweedlerFiniteDual K A).add_mem f.mem_sweedlerFiniteDual g.mem_sweedlerFiniteDual⟩⟩
  let : Neg (FiniteDual K A) := ⟨fun f ↦ ⟨-f.toDual,
    (sweedlerFiniteDual K A).neg_mem f.mem_sweedlerFiniteDual⟩⟩
  let : Sub (FiniteDual K A) := ⟨fun f g ↦ ⟨f.toDual - g.toDual,
    (sweedlerFiniteDual K A).sub_mem f.mem_sweedlerFiniteDual g.mem_sweedlerFiniteDual⟩⟩
  let : SMul ℕ (FiniteDual K A) := ⟨fun n f ↦ ⟨n • f.toDual,
    (sweedlerFiniteDual K A).nsmul_mem f.mem_sweedlerFiniteDual n⟩⟩
  let : SMul ℤ (FiniteDual K A) := ⟨fun n f ↦ ⟨n • f.toDual,
    (sweedlerFiniteDual K A).toAddSubgroup.zsmul_mem f.mem_sweedlerFiniteDual n⟩⟩
  toDual_injective.addCommGroup toDual rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `K`-module structure on `Algebra.FiniteDual K A`. -/
instance instModule : Module K (FiniteDual K A) :=
  let : SMul K (FiniteDual K A) := ⟨fun c f ↦ ⟨c • f.toDual,
    (sweedlerFiniteDual K A).smul_mem c f.mem_sweedlerFiniteDual⟩⟩
  toDual_injective.module K { toFun := toDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem zero_apply (x : A) : (0 : FiniteDual K A) x = 0 := rfl

@[simp, grind =] theorem add_apply (f g : FiniteDual K A) (x : A) : (f + g) x = f x + g x := rfl

@[simp, grind =] theorem neg_apply (f : FiniteDual K A) (x : A) : (-f) x = -f x := rfl

@[simp, grind =] theorem sub_apply (f g : FiniteDual K A) (x : A) : (f - g) x = f x - g x := rfl

@[simp, grind =] theorem smul_apply (c : K) (f : FiniteDual K A) (x : A) :
    (c • f) x = c * f x := rfl

@[simp] theorem toDual_zero : (0 : FiniteDual K A).toDual = 0 := rfl

@[simp] theorem toDual_add (f g : FiniteDual K A) : (f + g).toDual = f.toDual + g.toDual := rfl

@[simp] theorem toDual_neg (f : FiniteDual K A) : (-f).toDual = -f.toDual := rfl

@[simp] theorem toDual_sub (f g : FiniteDual K A) : (f - g).toDual = f.toDual - g.toDual := rfl

@[simp] theorem toDual_smul (c : K) (f : FiniteDual K A) : (c • f).toDual = c • f.toDual := rfl

variable (K A)
/-- Canonical `K`-linear embedding `FiniteDual K A →ₗ[K] Module.Dual K A`. -/
def toDualLinearMap : FiniteDual K A →ₗ[K] Module.Dual K A where
  toFun := FiniteDual.toDual; map_add' := toDual_add; map_smul' := toDual_smul

/-- Definitional unfolding of `Algebra.FiniteDual.toDualLinearMap`. -/
theorem toDualLinearMap_def (f : FiniteDual K A) : toDualLinearMap K A f = f.toDual := rfl

@[simp, grind =] theorem toDualLinearMap_apply (f : FiniteDual K A) (x : A) :
    toDualLinearMap K A f x = f x := rfl

/-- `Algebra.FiniteDual.toDualLinearMap` is injective. -/
theorem injective_toDualLinearMap : Function.Injective (toDualLinearMap K A) := toDual_injective

/-- Canonical `K`-linear equivalence `FiniteDual K A ≃ₗ[K] Algebra.sweedlerFiniteDual K A`. -/
def toDualLinearEquiv : FiniteDual K A ≃ₗ[K] sweedlerFiniteDual K A where
  toFun f := ⟨f.toDual, f.mem_sweedlerFiniteDual⟩; invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional unfolding of `Algebra.FiniteDual.toDualLinearEquiv`. -/
theorem toDualLinearEquiv_def (f : FiniteDual K A) :
    (toDualLinearEquiv K A f : Module.Dual K A) = f.toDual := rfl

@[simp, grind =] theorem toDualLinearEquiv_apply (f : FiniteDual K A) :
    (toDualLinearEquiv K A f : Module.Dual K A) = f.toDual := rfl

@[simp, grind =] theorem toDualLinearEquiv_symm_apply (f : sweedlerFiniteDual K A) :
    ((toDualLinearEquiv K A).symm f).toDual = f.val := rfl
end ModuleStructure

/-! ### 3. Coalgebra structure on `Algebra.FiniteDual` -/

section CoalgebraStructure
variable (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]

/-- Canonical `K`-linear embedding
`FiniteDual K A ⊗[K] FiniteDual K A →ₗ[K] Module.Dual K (A ⊗[K] A)`. -/
def toDualTensor : FiniteDual K A ⊗[K] FiniteDual K A →ₗ[K] Module.Dual K (A ⊗[K] A) :=
  _root_.TensorProduct.dualDistrib K A A ∘ₗ
    _root_.TensorProduct.map (toDualLinearMap K A) (toDualLinearMap K A)

/-- Definitional unfolding of `Algebra.FiniteDual.toDualTensor`. -/
theorem toDualTensor_def : toDualTensor K A = _root_.TensorProduct.dualDistrib K A A ∘ₗ
    _root_.TensorProduct.map (toDualLinearMap K A) (toDualLinearMap K A) := rfl

theorem toDualTensor_tmul (f g : FiniteDual K A) : toDualTensor K A (f ⊗ₜ[K] g) =
    _root_.TensorProduct.dualDistrib K A A (f.toDual ⊗ₜ[K] g.toDual) := rfl

@[simp, grind =] theorem toDualTensor_tmul_apply (f g : FiniteDual K A) (x y : A) :
    toDualTensor K A (f ⊗ₜ[K] g) (x ⊗ₜ[K] y) = f x * g y := rfl

/-- `Algebra.FiniteDual.toDualTensor K A` is injective. -/
theorem toDualTensor_injective : Function.Injective (toDualTensor K A) :=
  (_root_.TensorProduct.dualDistrib_injective (K := K)).comp
    (_root_.TensorProduct.map_injective_of_field
      (injective_toDualLinearMap K A) (injective_toDualLinearMap K A))

/-- Canonical `K`-linear embedding
`FiniteDual K A ⊗[K] (FiniteDual K A ⊗[K] FiniteDual K A) →ₗ[K] Module.Dual K (A ⊗[K] (A ⊗[K] A))`.
-/
def toDualTriple : FiniteDual K A ⊗[K] (FiniteDual K A ⊗[K] FiniteDual K A) →ₗ[K]
    Module.Dual K (A ⊗[K] (A ⊗[K] A)) :=
  _root_.TensorProduct.dualDistribTriple K A A A ∘ₗ
    _root_.TensorProduct.map (toDualLinearMap K A)
      (_root_.TensorProduct.map (toDualLinearMap K A) (toDualLinearMap K A))

/-- Definitional unfolding of `Algebra.FiniteDual.toDualTriple`. -/
theorem toDualTriple_def : toDualTriple K A = _root_.TensorProduct.dualDistribTriple K A A A ∘ₗ
    _root_.TensorProduct.map (toDualLinearMap K A)
      (_root_.TensorProduct.map (toDualLinearMap K A) (toDualLinearMap K A)) := rfl

@[simp, grind =] theorem toDualTriple_tmul_apply (f g h : FiniteDual K A) (x y z : A) :
    toDualTriple K A (f ⊗ₜ[K] (g ⊗ₜ[K] h)) (x ⊗ₜ[K] (y ⊗ₜ[K] z)) = f x * (g y * h z) := rfl

/-- `Algebra.FiniteDual.toDualTriple K A` is injective. -/
theorem toDualTriple_injective : Function.Injective (toDualTriple K A) :=
  (_root_.TensorProduct.dualDistribTriple_injective (K := K)).comp
    (_root_.TensorProduct.map_injective_of_field (injective_toDualLinearMap K A)
      (_root_.TensorProduct.map_injective_of_field
        (injective_toDualLinearMap K A) (injective_toDualLinearMap K A)))

/-- For every `f : FiniteDual K A`, `f.toDual ∘ₗ LinearMap.mul' K A` lies in the range of
`toDualTensor K A`. -/
theorem exists_comul_tensor (f : FiniteDual K A) :
    ∃ w : FiniteDual K A ⊗[K] FiniteDual K A,
      toDualTensor K A w = f.toDual ∘ₗ LinearMap.mul' K A := by
  have hf := f.mem_sweedlerFiniteDual; rw [Algebra.mem_sweedlerFiniteDual] at hf
  obtain ⟨I, hI₂, hIf, hIfd⟩ := hf; have : Module.Finite K (A ⧸ I) := hIfd
  let pb : TauCeti.ConvolutionDual K (A ⧸ I) →ₗ[K] FiniteDual K A :=
    { toFun := fun φ ↦ ⟨φ.ofConv ∘ₗ (Ideal.Quotient.mkₐ K I).toLinearMap,
        (Algebra.mem_sweedlerFiniteDual (K := K) (A := A)).mpr ⟨I, hI₂, fun x hx ↦ by
          simp [LinearMap.mem_ker, (Ideal.Quotient.eq_zero_iff_mem).mpr hx], hIfd⟩⟩
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
  let fBar : TauCeti.ConvolutionDual K (A ⧸ I) :=
    WithConv.toConv ((I.restrictScalars K).liftQ f.toDual hIf ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap)
  refine ⟨_root_.TensorProduct.map pb pb (Coalgebra.comul (R := K) fBar),
    _root_.TensorProduct.ext' fun x y ↦ ?_⟩
  have hpb : ∀ w : TauCeti.ConvolutionDual K (A ⧸ I) ⊗[K] TauCeti.ConvolutionDual K (A ⧸ I),
      toDualTensor K A (_root_.TensorProduct.map pb pb w) (x ⊗ₜ[K] y) =
        TauCeti.ConvolutionDual.dualDistribEquiv K (A ⧸ I) w
          ((Ideal.Quotient.mk I x) ⊗ₜ[K] (Ideal.Quotient.mk I y)) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp [pb]
    | add _ _ hw₁ hw₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  rw [hpb, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, ← map_mul (Ideal.Quotient.mk I)]
  rfl

/-- Coalgebra structure operations on `Algebra.FiniteDual K A`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct K (FiniteDual K A) where
  comul :=
    { toFun := fun f ↦ (exists_comul_tensor K A f).choose
      map_add' := fun f g ↦ toDualTensor_injective K A <| by
        simp only [map_add, (exists_comul_tensor K A _).choose_spec]; ext; simp
      map_smul' := fun c f ↦ toDualTensor_injective K A <| by
        simp only [RingHom.id_apply, map_smul, (exists_comul_tensor K A _).choose_spec]; ext; simp }
  counit := { toFun := fun f ↦ f 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The counit of `Algebra.FiniteDual K A` is evaluation at `1`. -/
@[simp, grind =] theorem counit_apply (f : FiniteDual K A) :
    Coalgebra.counit (R := K) f = f 1 := rfl

/-- Characteristic identity of the finite-dual comultiplication. -/
@[simp, grind =] theorem toDualTensor_comul (f : FiniteDual K A) :
    toDualTensor K A (Coalgebra.comul f) = f.toDual ∘ₗ LinearMap.mul' K A :=
  (exists_comul_tensor K A f).choose_spec

/-- Pointwise characteristic identity for the finite-dual comultiplication. -/
@[grind =] theorem toDualTensor_comul_apply (f : FiniteDual K A) (x y : A) :
    toDualTensor K A (Coalgebra.comul f) (x ⊗ₜ[K] y) = f (x * y) := by
  rw [toDualTensor_comul]; rfl

private lemma toDualTensor_map_apply {B : Type*} [Ring B] [Algebra K B]
    (F₁ F₂ : FiniteDual K A →ₗ[K] FiniteDual K B) (g₁ g₂ : B → A)
    (h₁ : ∀ (f : FiniteDual K A) (b : B), F₁ f b = f (g₁ b))
    (h₂ : ∀ (f : FiniteDual K A) (b : B), F₂ f b = f (g₂ b))
    (w : FiniteDual K A ⊗[K] FiniteDual K A) (x y : B) :
    toDualTensor K B (_root_.TensorProduct.map F₁ F₂ w) (x ⊗ₜ[K] y) =
      toDualTensor K A w (g₁ x ⊗ₜ[K] g₂ y) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul f g => simp only [_root_.TensorProduct.map_tmul, toDualTensor_tmul_apply, h₁, h₂]
  | add _ _ hw₁ hw₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂

private lemma toDualTensor_map_tensor {B : Type*} [Ring B] [Algebra K B]
    (F₁ F₂ : FiniteDual K A →ₗ[K] FiniteDual K B) (G₁ G₂ : B →ₗ[K] A)
    (h₁ : ∀ (f : FiniteDual K A) (b : B), F₁ f b = f (G₁ b))
    (h₂ : ∀ (f : FiniteDual K A) (b : B), F₂ f b = f (G₂ b))
    (w : FiniteDual K A ⊗[K] FiniteDual K A) (z : B ⊗[K] B) :
    toDualTensor K B (_root_.TensorProduct.map F₁ F₂ w) z =
      toDualTensor K A w (_root_.TensorProduct.map G₁ G₂ z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => exact toDualTensor_map_apply K A F₁ F₂ G₁ G₂ h₁ h₂ w a b
  | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

private lemma lid_counit_rTensor_apply (w : FiniteDual K A ⊗[K] FiniteDual K A) (x : A) :
    (_root_.TensorProduct.lid K (FiniteDual K A)
      ((Coalgebra.counit (R := K) (A := FiniteDual K A)).rTensor _ w)) x =
      toDualTensor K A w ((1 : A) ⊗ₜ[K] x) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp [counit_apply]
  | add _ _ hw₁ hw₂ =>
      simpa only [map_add, add_apply, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂

private lemma rid_counit_lTensor_apply (w : FiniteDual K A ⊗[K] FiniteDual K A) (x : A) :
    (_root_.TensorProduct.rid K (FiniteDual K A)
      ((Coalgebra.counit (R := K) (A := FiniteDual K A)).lTensor _ w)) x =
      toDualTensor K A w (x ⊗ₜ[K] (1 : A)) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp [counit_apply, mul_comm]
  | add _ _ hw₁ hw₂ =>
      simpa only [map_add, add_apply, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂

private lemma toDualTriple_assoc_comul_rTensor_apply
    (w : FiniteDual K A ⊗[K] FiniteDual K A) (x y z : A) :
    toDualTriple K A ((_root_.TensorProduct.assoc K _ _ _).toLinearMap
        ((Coalgebra.comul (R := K) (A := FiniteDual K A)).rTensor _ w)) (x ⊗ₜ[K] (y ⊗ₜ[K] z)) =
      toDualTensor K A w ((x * y) ⊗ₜ[K] z) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul f g =>
      rw [LinearMap.rTensor_tmul]
      have h : ∀ u : FiniteDual K A ⊗[K] FiniteDual K A,
          toDualTriple K A ((_root_.TensorProduct.assoc K _ _ _).toLinearMap (u ⊗ₜ[K] g))
              (x ⊗ₜ[K] (y ⊗ₜ[K] z)) = toDualTensor K A u (x ⊗ₜ[K] y) * g z := fun u ↦ by
        induction u using _root_.TensorProduct.inductionOn with
        | tmul _ _ => rw [LinearEquiv.coe_toLinearMap, _root_.TensorProduct.assoc_tmul,
            toDualTriple_tmul_apply, toDualTensor_tmul_apply, mul_assoc]
        | add _ _ hu₁ hu₂ => simpa only [_root_.TensorProduct.add_tmul, map_add,
            LinearMap.add_apply, add_mul] using congrArg₂ (· + ·) hu₁ hu₂
      rw [h, toDualTensor_comul_apply, toDualTensor_tmul_apply]
  | add _ _ hw₁ hw₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂

private lemma toDualTriple_comul_lTensor_apply
    (w : FiniteDual K A ⊗[K] FiniteDual K A) (x y z : A) :
    toDualTriple K A ((Coalgebra.comul (R := K) (A := FiniteDual K A)).lTensor _ w)
        (x ⊗ₜ[K] (y ⊗ₜ[K] z)) = toDualTensor K A w (x ⊗ₜ[K] (y * z)) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul f g =>
      rw [LinearMap.lTensor_tmul]
      have h : ∀ u : FiniteDual K A ⊗[K] FiniteDual K A,
          toDualTriple K A (f ⊗ₜ[K] u) (x ⊗ₜ[K] (y ⊗ₜ[K] z)) =
            f x * toDualTensor K A u (y ⊗ₜ[K] z) := fun u ↦ by
        induction u using _root_.TensorProduct.inductionOn with
        | tmul _ _ => rw [toDualTriple_tmul_apply, toDualTensor_tmul_apply]
        | add _ _ hu₁ hu₂ => simpa only [_root_.TensorProduct.tmul_add, map_add,
            LinearMap.add_apply, mul_add] using congrArg₂ (· + ·) hu₁ hu₂
      rw [h, toDualTensor_comul_apply, toDualTensor_tmul_apply]
  | add _ _ hw₁ hw₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂

/-- Coalgebra structure on `Algebra.FiniteDual K A`, dualizing multiplication and unit on `A`. -/
noncomputable instance instCoalgebra : Coalgebra K (FiniteDual K A) where
  coassoc := by
    ext f; apply toDualTriple_injective K A
    refine _root_.TensorProduct.ext_threefold' fun x y z ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [toDualTriple_assoc_comul_rTensor_apply, toDualTriple_comul_lTensor_apply,
      toDualTensor_comul_apply, toDualTensor_comul_apply, mul_assoc]
  rTensor_counit_comp_comul := by
    ext f; apply (_root_.TensorProduct.lid K (FiniteDual K A)).injective; ext x
    simp only [LinearMap.comp_apply, _root_.TensorProduct.mk_apply]
    rw [lid_counit_rTensor_apply, toDualTensor_comul_apply, one_mul]; simp
  lTensor_counit_comp_comul := by
    ext f; apply (_root_.TensorProduct.rid K (FiniteDual K A)).injective; ext x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
    rw [rid_counit_lTensor_apply, toDualTensor_comul_apply, mul_one]; simp

private lemma toDualTensor_comm_apply (w : FiniteDual K A ⊗[K] FiniteDual K A) (x y : A) :
    toDualTensor K A (_root_.TensorProduct.comm K _ _ w) (x ⊗ₜ[K] y) =
      toDualTensor K A w (y ⊗ₜ[K] x) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp [mul_comm]
  | add _ _ hw₁ hw₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂

/-- When `A` is commutative, `Algebra.FiniteDual K A` is a cocommutative `K`-coalgebra. -/
noncomputable instance instIsCocomm {C : Type v} [CommRing C] [Algebra K C] :
    Coalgebra.IsCocomm K (FiniteDual K C) where
  comm_comp_comul := by
    ext f; apply toDualTensor_injective K C; refine _root_.TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [toDualTensor_comm_apply, toDualTensor_comul_apply, toDualTensor_comul_apply, mul_comm]

section FiniteComparison
variable [FiniteDimensional K A]

/-- When `A` is finite-dimensional over `K`, `Algebra.FiniteDual K A` is canonically isomorphic as a
`K`-coalgebra to `TauCeti.ConvolutionDual K A`. -/
noncomputable def equivConvolutionDual : FiniteDual K A ≃ₗc[K] TauCeti.ConvolutionDual K A :=
  let toFunLM : FiniteDual K A →ₗ[K] TauCeti.ConvolutionDual K A :=
    (WithConv.linearEquiv K (Module.Dual K A)).symm.toLinearMap ∘ₗ toDualLinearMap K A
  let invFunLM : TauCeti.ConvolutionDual K A →ₗ[K] FiniteDual K A :=
    { toFun := fun φ ↦ ⟨φ.ofConv,
        (sweedlerFiniteDual_eq_top_of_finiteDimensional K A).symm ▸ Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  CoalgEquiv.ofCoalgHom
    { toLinearMap := toFunLM, counit_comp := by ext; rfl
      map_comp_comul := by
        ext f; apply (TauCeti.ConvolutionDual.dualDistribEquiv K A).injective
        refine _root_.TensorProduct.ext' fun x y ↦ ?_
        have hmap : ∀ w, TauCeti.ConvolutionDual.dualDistribEquiv K A
              (_root_.TensorProduct.map toFunLM toFunLM w) (x ⊗ₜ[K] y) =
              toDualTensor K A w (x ⊗ₜ[K] y) := fun w ↦ by
          induction w using _root_.TensorProduct.inductionOn with
          | tmul _ _ => simp [toFunLM]
          | add _ _ h₁ h₂ =>
              simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂
        simp only [LinearMap.comp_apply]
        rw [hmap, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, toDualTensor_comul_apply]
        rfl }
    { toLinearMap := invFunLM, counit_comp := by ext; rfl
      map_comp_comul := by
        ext φ; apply toDualTensor_injective K A; refine _root_.TensorProduct.ext' fun x y ↦ ?_
        have hback : ∀ w, toDualTensor K A (_root_.TensorProduct.map invFunLM invFunLM w)
              (x ⊗ₜ[K] y) =
              TauCeti.ConvolutionDual.dualDistribEquiv K A w (x ⊗ₜ[K] y) := fun w ↦ by
          induction w using _root_.TensorProduct.inductionOn with
          | tmul _ _ => rw [_root_.TensorProduct.map_tmul, toDualTensor_tmul_apply,
              TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply]; rfl
          | add _ _ h₁ h₂ =>
              simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂
        simp only [LinearMap.comp_apply]
        rw [toDualTensor_comul_apply, hback, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply]
        rfl }
    (by ext; rfl) (by ext; rfl)

/-- Definitional underlying functional of `Algebra.FiniteDual.equivConvolutionDual`. -/
theorem equivConvolutionDual_def (f : FiniteDual K A) :
    (equivConvolutionDual K A f).ofConv = f.toDual := rfl

@[simp, grind =] theorem equivConvolutionDual_apply (f : FiniteDual K A) (x : A) :
    (equivConvolutionDual K A f).ofConv x = f x := rfl

@[simp, grind =] theorem equivConvolutionDual_symm_apply
    (φ : TauCeti.ConvolutionDual K A) (x : A) :
    ((equivConvolutionDual K A).symm φ) x = φ.ofConv x := rfl

/-- When `A` is finite-dimensional over `K`, `Algebra.FiniteDual K A` is finite-dimensional. -/
noncomputable instance instFiniteDimensional : FiniteDimensional K (FiniteDual K A) :=
  FiniteDimensional.of_injective (toDualLinearMap K A) (injective_toDualLinearMap K A)
end FiniteComparison
end CoalgebraStructure

/-! ### 4. Contravariant coalgebra functoriality -/

section MapCoalg
variable {K : Type u} {A : Type v} {B : Type*} {C : Type*}
  [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Ring C] [Algebra K C]

private lemma finiteDimensional_quotient_of_ker_le {V : Type*} [AddCommMonoid V] [Module K V]
    [Module.Finite K V] (I : Ideal A) (φ : A →ₗ[K] V)
    (hker : LinearMap.ker φ ≤ I.restrictScalars K) : FiniteDimensional K (A ⧸ I) := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  have : Module.Finite K (A ⧸ LinearMap.ker φ) := FiniteDimensional.of_injective
    ((LinearMap.ker φ).liftQ φ le_rfl)
    (LinearMap.ker_eq_bot.mp ((LinearMap.ker φ).ker_liftQ_eq_bot' φ rfl))
  have : Module.Finite K (A ⧸ I.restrictScalars K) :=
    Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)
  exact Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K I)

/-- Precomposition by `φ : A →ₐ[K] B` preserves `Algebra.sweedlerFiniteDual`. -/
theorem precomp_mem_sweedlerFiniteDual (φ : A →ₐ[K] B) {f : Module.Dual K B}
    (hf : f ∈ sweedlerFiniteDual K B) : f ∘ₗ φ.toLinearMap ∈ sweedlerFiniteDual K A := by
  rw [Algebra.mem_sweedlerFiniteDual] at hf ⊢
  obtain ⟨I, hI₂, hIf, hIfd⟩ := hf; have : Module.Finite K (B ⧸ I) := hIfd
  let J : Ideal A := Ideal.comap φ.toRingHom I
  refine ⟨J, ⟨fun {_} a hx ↦ by
    change φ (_ * a) ∈ I; rw [map_mul]
    exact @Ideal.IsTwoSided.mul_mem_of_left _ _ I hI₂ _ (φ a) hx⟩,
    fun _ hx ↦ LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hIf hx)),
    finiteDimensional_quotient_of_ker_le J ((Ideal.Quotient.mkₐ K I).toLinearMap ∘ₗ φ.toLinearMap)
      fun x hx ↦ by
        change φ x ∈ I; rwa [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx⟩

variable (K)
/-- Contravariant coalgebra functoriality of `Algebra.FiniteDual`. -/
noncomputable def mapCoalgHom (φ : A →ₐ[K] B) : FiniteDual K B →ₗc[K] FiniteDual K A :=
  let F : FiniteDual K B →ₗ[K] FiniteDual K A :=
    { toFun := fun f ↦
        ⟨f.toDual ∘ₗ φ.toLinearMap, precomp_mem_sweedlerFiniteDual φ f.mem_sweedlerFiniteDual⟩
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
  { toLinearMap := F, counit_comp := by ext f; simp [F]
    map_comp_comul := by
      ext f; apply toDualTensor_injective K A; refine _root_.TensorProduct.ext' fun x y ↦ ?_
      change toDualTensor K A (_root_.TensorProduct.map F F (Coalgebra.comul f)) (x ⊗ₜ[K] y) =
        toDualTensor K A (Coalgebra.comul (F f)) (x ⊗ₜ[K] y)
      rw [toDualTensor_map_apply K B F F φ φ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
        toDualTensor_comul_apply, toDualTensor_comul_apply, ← map_mul φ]; rfl }

/-- Definitional underlying functional of `Algebra.FiniteDual.mapCoalgHom`. -/
theorem mapCoalgHom_def (φ : A →ₐ[K] B) (f : FiniteDual K B) :
    (mapCoalgHom K φ f).toDual = f.toDual ∘ₗ φ.toLinearMap := rfl

@[simp, grind =] theorem mapCoalgHom_apply (φ : A →ₐ[K] B) (f : FiniteDual K B) (x : A) :
    mapCoalgHom K φ f x = f (φ x) := rfl

@[simp] theorem mapCoalgHom_id :
    mapCoalgHom K (AlgHom.id K A) = CoalgHom.id K (FiniteDual K A) := by ext; rfl

@[simp] theorem mapCoalgHom_comp (ψ : B →ₐ[K] C) (φ : A →ₐ[K] B) :
    mapCoalgHom K (ψ.comp φ) = (mapCoalgHom K φ).comp (mapCoalgHom K ψ) := by ext; rfl

/-- Contravariant coalgebra equivalence induced by `e : A ≃ₐ[K] B`. -/
noncomputable def mapCoalgEquiv (e : A ≃ₐ[K] B) : FiniteDual K B ≃ₗc[K] FiniteDual K A :=
  CoalgEquiv.ofCoalgHom (mapCoalgHom K e.toAlgHom) (mapCoalgHom K e.symm.toAlgHom)
    (by ext f x; simp) (by ext f y; simp)

/-- Definitional underlying coalgebra homomorphism of `Algebra.FiniteDual.mapCoalgEquiv`. -/
theorem mapCoalgEquiv_def (e : A ≃ₐ[K] B) :
    (mapCoalgEquiv K e).toCoalgHom = mapCoalgHom K e.toAlgHom := by
  ext; rfl

@[simp, grind =] theorem mapCoalgEquiv_apply (e : A ≃ₐ[K] B) (f : FiniteDual K B) :
    mapCoalgEquiv K e f = mapCoalgHom K e.toAlgHom f := rfl

@[simp] theorem mapCoalgEquiv_symm (e : A ≃ₐ[K] B) :
    (mapCoalgEquiv K e).symm = mapCoalgEquiv K e.symm := by ext; rfl

@[simp] theorem mapCoalgEquiv_refl :
    mapCoalgEquiv K (AlgEquiv.refl : A ≃ₐ[K] A) = CoalgEquiv.refl K (FiniteDual K A) := by
  ext; rfl

@[simp] theorem mapCoalgEquiv_trans (e₁ : A ≃ₐ[K] B) (e₂ : B ≃ₐ[K] C) :
    mapCoalgEquiv K (e₁.trans e₂) = (mapCoalgEquiv K e₂).trans (mapCoalgEquiv K e₁) := by
  ext; rfl
end MapCoalg

/-! ### 5. Bialgebra and Hopf algebra structures on `Algebra.FiniteDual` -/

section BialgebraStructure
variable {K : Type u} {H : Type v} [Field K] [Ring H] [Bialgebra K H]

variable (K H) in
/-- The counit of a `K`-bialgebra `H` belongs to `Algebra.sweedlerFiniteDual K H`. -/
theorem counit_mem_sweedlerFiniteDual :
    Coalgebra.counit (R := K) (A := H) ∈ sweedlerFiniteDual K H := by
  let ε : H →ₐ[K] K := Bialgebra.counitAlgHom K H; rw [Algebra.mem_sweedlerFiniteDual]
  refine ⟨RingHom.ker ε.toRingHom, inferInstance, fun x hx ↦ ?_,
    finiteDimensional_quotient_of_ker_le (RingHom.ker ε.toRingHom) ε.toLinearMap fun _ h ↦ h⟩
  change Coalgebra.counit (R := K) x = 0; have hε : ε x = 0 := RingHom.mem_ker.mp hx; exact hε

/-- The convolution product of two elements of `Algebra.sweedlerFiniteDual K H` belongs to
`Algebra.sweedlerFiniteDual K H`. -/
theorem convMul_mem_sweedlerFiniteDual {f g : Module.Dual K H}
    (hf : f ∈ sweedlerFiniteDual K H) (hg : g ∈ sweedlerFiniteDual K H) :
    (WithConv.toConv f * WithConv.toConv g).ofConv ∈ sweedlerFiniteDual K H := by
  rw [Algebra.mem_sweedlerFiniteDual] at hf hg ⊢
  obtain ⟨I, _, hIf, hIfd⟩ := hf; obtain ⟨J, _, hJg, hJfd⟩ := hg
  have : Module.Finite K (H ⧸ I) := hIfd; have : Module.Finite K (H ⧸ J) := hJfd
  let ψ : H →ₐ[K] (H ⧸ I) ⊗[K] (H ⧸ J) :=
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K J)).comp
      (Bialgebra.comulAlgHom K H)
  let fBar := (I.restrictScalars K).liftQ f hIf ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
  let gBar := (J.restrictScalars K).liftQ g hJg ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hcomp : ∀ x : H, (WithConv.toConv f * WithConv.toConv g).ofConv x =
      LinearMap.mul' K K (_root_.TensorProduct.map fBar gBar (ψ x)) := fun x ↦ by
    rw [LinearMap.convMul_apply]
    change (LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map f g) (Coalgebra.comul (R := K) x) = _
    have hψ : ψ x = _root_.TensorProduct.map (Ideal.Quotient.mkₐ K I).toLinearMap
        (Ideal.Quotient.mkₐ K J).toLinearMap (Coalgebra.comul (R := K) x) := rfl
    rw [hψ]; generalize Coalgebra.comul (R := K) x = z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂
  refine ⟨RingHom.ker ψ.toRingHom, inferInstance, fun x hx ↦ ?_,
    finiteDimensional_quotient_of_ker_le (RingHom.ker ψ.toRingHom) ψ.toLinearMap fun _ h ↦ h⟩
  have hψx : ψ x = 0 := RingHom.mem_ker.mp hx
  rw [LinearMap.mem_ker, hcomp, hψx, map_zero, map_zero]

/-- Convolution ring structure on `Algebra.FiniteDual K H` for a `K`-bialgebra `H`. -/
noncomputable instance instRing : Ring (FiniteDual K H) where
  toAddCommGroup := instAddCommGroup
  one := ⟨Coalgebra.counit (R := K) (A := H), counit_mem_sweedlerFiniteDual K H⟩
  mul f g := ⟨(WithConv.toConv f.toDual * WithConv.toConv g.toDual).ofConv,
    convMul_mem_sweedlerFiniteDual f.mem_sweedlerFiniteDual g.mem_sweedlerFiniteDual⟩
  mul_assoc f g h := toDual_injective (congrArg WithConv.ofConv
    (mul_assoc (WithConv.toConv f.toDual) (WithConv.toConv g.toDual) (WithConv.toConv h.toDual)))
  one_mul f := toDual_injective (congrArg WithConv.ofConv (one_mul (WithConv.toConv f.toDual)))
  mul_one f := toDual_injective (congrArg WithConv.ofConv (mul_one (WithConv.toConv f.toDual)))
  left_distrib f g h := toDual_injective (congrArg WithConv.ofConv
    (mul_add (WithConv.toConv f.toDual) (WithConv.toConv g.toDual) (WithConv.toConv h.toDual)))
  right_distrib f g h := toDual_injective (congrArg WithConv.ofConv
    (add_mul (WithConv.toConv f.toDual) (WithConv.toConv g.toDual) (WithConv.toConv h.toDual)))
  zero_mul f := toDual_injective <| by
    change ((0 : WithConv (Module.Dual K H)) * WithConv.toConv f.toDual).ofConv = 0
    rw [zero_mul]; rfl
  mul_zero f := toDual_injective <| by
    change (WithConv.toConv f.toDual * (0 : WithConv (Module.Dual K H))).ofConv = 0
    rw [mul_zero]; rfl

/-- Definitional formula for `1 : Algebra.FiniteDual K H`. -/
theorem one_def : (1 : FiniteDual K H).toDual = Coalgebra.counit (R := K) (A := H) := rfl

/-- Definitional formula for convolution multiplication on `Algebra.FiniteDual K H`. -/
theorem mul_def (f g : FiniteDual K H) :
    (f * g).toDual = (WithConv.toConv f.toDual * WithConv.toConv g.toDual).ofConv := rfl

@[simp, grind =] theorem one_apply (x : H) : (1 : FiniteDual K H) x = Coalgebra.counit (R := K) x :=
  rfl

@[grind =] theorem mul_apply (f g : FiniteDual K H) (x : H) :
    (f * g) x =
      LinearMap.mul' K K (_root_.TensorProduct.map f.toDual g.toDual (Coalgebra.comul x)) := rfl

@[simp] theorem toDual_one : (1 : FiniteDual K H).toDual = Coalgebra.counit (R := K) (A := H) := rfl

@[simp] theorem toDual_mul (f g : FiniteDual K H) :
    (f * g).toDual = (WithConv.toConv f.toDual * WithConv.toConv g.toDual).ofConv := rfl

/-- `K`-algebra structure on `Algebra.FiniteDual K H` inherited from convolution. -/
noncomputable instance instAlgebra : Algebra K (FiniteDual K H) :=
  Algebra.ofModule
    (fun r f g ↦ toDual_injective (congrArg WithConv.ofConv
      (smul_mul_assoc r (WithConv.toConv f.toDual) (WithConv.toConv g.toDual))))
    (fun r f g ↦ toDual_injective (congrArg WithConv.ofConv
      (mul_smul_comm r (WithConv.toConv f.toDual) (WithConv.toConv g.toDual))))

@[simp, grind =] theorem algebraMap_apply (r : K) (x : H) :
    algebraMap K (FiniteDual K H) r x = r * Coalgebra.counit (R := K) x := rfl

private lemma toDualTensor_mul_finiteDual (w₁ w₂ : FiniteDual K H ⊗[K] FiniteDual K H) :
    toDualTensor K H (w₁ * w₂) =
      (WithConv.toConv (toDualTensor K H w₁) * WithConv.toConv (toDualTensor K H w₂)).ofConv := by
  let e : FiniteDual K H ⊗[K] FiniteDual K H →ₗ[K] WithConv (Module.Dual K (H ⊗[K] H)) :=
    (WithConv.linearEquiv K _).symm.toLinearMap ∘ₗ toDualTensor K H
  suffices hmul : e (w₁ * w₂) = e w₁ * e w₂ from congrArg WithConv.ofConv hmul
  revert w₁ w₂; refine e.map_mul_of_map_mul_tmul fun f₁ g₁ f₂ g₂ ↦ ?_
  apply WithConv.ofConv_injective; refine _root_.TensorProduct.ext' fun x y ↦ ?_
  change (f₁ * g₁) x * (f₂ * g₂) y = LinearMap.mul' K K (_root_.TensorProduct.map
    (toDualTensor K H (f₁ ⊗ₜ[K] f₂)) (toDualTensor K H (g₁ ⊗ₜ[K] g₂))
    (Coalgebra.comul (R := K) (x ⊗ₜ[K] y)))
  rw [mul_apply, mul_apply, _root_.TensorProduct.comul_tmul]
  generalize Coalgebra.comul (R := K) x = zx; generalize Coalgebra.comul (R := K) y = zy
  induction zx using _root_.TensorProduct.inductionOn with
  | tmul _ _ =>
      induction zy using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [mul_mul_mul_comm]
      | add _ _ h₁ h₂ => simpa only [map_add, _root_.TensorProduct.tmul_add, LinearMap.add_apply,
          mul_add] using congrArg₂ (· + ·) h₁ h₂
  | add _ _ h₁ h₂ => simpa only [map_add, _root_.TensorProduct.add_tmul, LinearMap.add_apply,
      add_mul] using congrArg₂ (· + ·) h₁ h₂

/-- Bialgebra structure on `Algebra.FiniteDual K H` for any `K`-bialgebra `H` over a field `K`.
-/
noncomputable instance instBialgebra : Bialgebra K (FiniteDual K H) :=
  Bialgebra.mk' K (FiniteDual K H)
    (by rw [counit_apply, one_apply, Bialgebra.counit_one])
    (fun {f g} ↦ by
      rw [counit_apply, counit_apply, counit_apply, mul_apply, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]; rfl)
    (by
      apply toDualTensor_injective K H; refine _root_.TensorProduct.ext' fun x y ↦ ?_
      rw [toDualTensor_comul_apply, one_apply, Bialgebra.counit_mul, Algebra.TensorProduct.one_def,
        toDualTensor_tmul_apply, one_apply, one_apply])
    (fun {f g} ↦ by
      apply toDualTensor_injective K H
      rw [toDualTensor_mul_finiteDual, toDualTensor_comul, toDualTensor_comul, toDualTensor_comul,
        toDual_mul]
      have h := LinearMap.convMul_comp_coalgHom_distrib
        (WithConv.toConv f.toDual) (WithConv.toConv g.toDual) (Bialgebra.mulCoalgHom K H)
      rwa [show (Bialgebra.mulCoalgHom K H).toLinearMap = LinearMap.mul' K H from
        Bialgebra.toLinearMap_mulCoalgHom] at h)

private example : (@instRing K H _ _ _).toAddCommGroup = instAddCommGroup := rfl

private example : (@instBialgebra K H _ _ _).toCoalgebra = instCoalgebra K H := rfl

private example :
    (@Algebra.toModule K (FiniteDual K H) _ _ (@instBialgebra K H _ _ _).toAlgebra) =
      instModule := rfl

variable (K H)
/-- Canonical injective `K`-algebra homomorphism `FiniteDual K H →ₐ[K] WithConv (Module.Dual K H)`.
-/
noncomputable def toConvAlgHom : FiniteDual K H →ₐ[K] WithConv (Module.Dual K H) where
  toFun f := WithConv.toConv f.toDual
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- Definitional unfolding of `Algebra.FiniteDual.toConvAlgHom`. -/
theorem toConvAlgHom_def (f : FiniteDual K H) : toConvAlgHom K H f = WithConv.toConv f.toDual := rfl

@[simp, grind =] theorem toConvAlgHom_apply (f : FiniteDual K H) (x : H) :
    (toConvAlgHom K H f).ofConv x = f x := rfl

/-- `Algebra.FiniteDual.toConvAlgHom` is injective. -/
theorem injective_toConvAlgHom : Function.Injective (toConvAlgHom K H) :=
  fun _ _ h ↦ toDual_injective (congrArg WithConv.ofConv h)

/-- Canonical `K`-algebra homomorphism `FiniteDual K H →ₐ[K] WithConv (H →ₗ[K] R')`. -/
noncomputable def toConvLinearMapHom (R' : Type*) [Semiring R'] [Algebra K R'] :
    FiniteDual K H →ₐ[K] WithConv (H →ₗ[K] R') :=
  (AlgHom.convPostcomp (Algebra.ofId K R')).comp (toConvAlgHom K H)

/-- Definitional unfolding of `Algebra.FiniteDual.toConvLinearMapHom`. -/
theorem toConvLinearMapHom_def (R' : Type*) [Semiring R'] [Algebra K R'] (f : FiniteDual K H) :
    toConvLinearMapHom K H R' f = AlgHom.convPostcomp (Algebra.ofId K R') (toConvAlgHom K H f) :=
  rfl

@[simp, grind =] theorem toConvLinearMapHom_apply (R' : Type*) [Semiring R'] [Algebra K R']
    (f : FiniteDual K H) (x : H) :
    (toConvLinearMapHom K H R' f).ofConv x = algebraMap K R' (f x) := rfl

section FiniteBialgComparison
variable [FiniteDimensional K H]
/-- When `H` is finite-dimensional over `K`, `Algebra.FiniteDual K H` is canonically isomorphic as a
`K`-bialgebra to `TauCeti.ConvolutionDual K H`. -/
noncomputable def bialgEquivConvolutionDual : FiniteDual K H ≃ₐc[K] TauCeti.ConvolutionDual K H :=
  { equivConvolutionDual K H with map_mul' := fun _ _ ↦ rfl }

/-- Definitional underlying functional of `Algebra.FiniteDual.bialgEquivConvolutionDual`. -/
theorem bialgEquivConvolutionDual_def (f : FiniteDual K H) :
    (bialgEquivConvolutionDual K H f).ofConv = f.toDual := rfl

@[simp, grind =] theorem bialgEquivConvolutionDual_apply (f : FiniteDual K H) (x : H) :
    (bialgEquivConvolutionDual K H f).ofConv x = f x := rfl

@[simp, grind =] theorem bialgEquivConvolutionDual_symm_apply
    (φ : TauCeti.ConvolutionDual K H) (x : H) :
    ((bialgEquivConvolutionDual K H).symm φ) x = φ.ofConv x := rfl

/-- Underlying coalgebra equivalence of `Algebra.FiniteDual.bialgEquivConvolutionDual`. -/
theorem bialgEquivConvolutionDual_toCoalgEquiv :
    (bialgEquivConvolutionDual K H).toCoalgEquiv = equivConvolutionDual K H := rfl
end FiniteBialgComparison
end BialgebraStructure

section MapBialg
variable (K : Type u) {H₁ : Type v} {H₂ : Type*} {H₃ : Type*}
  [Field K] [Ring H₁] [Bialgebra K H₁] [Ring H₂] [Bialgebra K H₂] [Ring H₃] [Bialgebra K H₃]

/-- Contravariant bialgebra functoriality of `Algebra.FiniteDual`. -/
noncomputable def mapBialgHom (φ : H₁ →ₐc[K] H₂) : FiniteDual K H₂ →ₐc[K] FiniteDual K H₁ :=
  { toCoalgHom := mapCoalgHom K (φ : H₁ →ₐ[K] H₂)
    map_one' := ext fun x ↦ by simp [CoalgHomClass.counit_comp_apply]
    map_mul' := fun f g ↦ toDual_injective <| LinearMap.convMul_comp_coalgHom_distrib
      (WithConv.toConv f.toDual) (WithConv.toConv g.toDual) φ.toCoalgHom }

/-- Definitional underlying functional of `Algebra.FiniteDual.mapBialgHom`. -/
theorem mapBialgHom_def (φ : H₁ →ₐc[K] H₂) (f : FiniteDual K H₂) :
    (mapBialgHom K φ f).toDual = f.toDual ∘ₗ (φ : H₁ →ₗ[K] H₂) := rfl

@[simp, grind =] theorem mapBialgHom_apply (φ : H₁ →ₐc[K] H₂) (f : FiniteDual K H₂) (x : H₁) :
    mapBialgHom K φ f x = f (φ x) := rfl

@[simp] theorem mapBialgHom_id :
    mapBialgHom K (BialgHom.id K H₁) = BialgHom.id K (FiniteDual K H₁) := by ext; rfl

@[simp] theorem mapBialgHom_comp (ψ : H₂ →ₐc[K] H₃) (φ : H₁ →ₐc[K] H₂) :
    mapBialgHom K (ψ.comp φ) = (mapBialgHom K φ).comp (mapBialgHom K ψ) := by ext; rfl

/-- Contravariant bialgebra equivalence induced by `e : H₁ ≃ₐc[K] H₂`. -/
noncomputable def mapBialgEquiv (e : H₁ ≃ₐc[K] H₂) : FiniteDual K H₂ ≃ₐc[K] FiniteDual K H₁ :=
  BialgEquiv.ofBialgHom (mapBialgHom K e.toBialgHom)
    (mapBialgHom K e.symm.toBialgHom) (by ext f x; simp) (by ext f y; simp)

/-- Definitional underlying bialgebra homomorphism of `Algebra.FiniteDual.mapBialgEquiv`. -/
theorem mapBialgEquiv_def (e : H₁ ≃ₐc[K] H₂) :
    (mapBialgEquiv K e).toBialgHom = mapBialgHom K e.toBialgHom := by ext; rfl

@[simp, grind =] theorem mapBialgEquiv_apply (e : H₁ ≃ₐc[K] H₂) (f : FiniteDual K H₂) (x : H₁) :
    mapBialgEquiv K e f x = mapBialgHom K e.toBialgHom f x := rfl

@[simp] theorem mapBialgEquiv_symm (e : H₁ ≃ₐc[K] H₂) :
    (mapBialgEquiv K e).symm = mapBialgEquiv K e.symm := by ext; rfl

@[simp] theorem mapBialgEquiv_refl :
    mapBialgEquiv K (BialgEquiv.refl K H₁) = BialgEquiv.refl K (FiniteDual K H₁) := by
  ext f x; rfl

@[simp] theorem mapBialgEquiv_trans (e₁ : H₁ ≃ₐc[K] H₂) (e₂ : H₂ ≃ₐc[K] H₃) :
    mapBialgEquiv K (e₁.trans e₂) = (mapBialgEquiv K e₂).trans (mapBialgEquiv K e₁) := by
  ext f x; rfl
end MapBialg

section HopfStructure
variable {K : Type u} {H : Type v} [Field K] [Ring H] [HopfAlgebra K H]

/-- Precomposition with the antipode preserves membership in `Algebra.sweedlerFiniteDual`. -/
theorem antipode_mem_sweedlerFiniteDual {f : Module.Dual K H}
    (hf : f ∈ sweedlerFiniteDual K H) :
    f ∘ₗ HopfAlgebra.antipode K (A := H) ∈ sweedlerFiniteDual K H := by
  rw [Algebra.mem_sweedlerFiniteDual] at hf ⊢
  obtain ⟨I, hI₂, hIf, hIfd⟩ := hf; have : Module.Finite K (H ⧸ I) := hIfd
  let L : Ideal H :=
    { carrier := { x | HopfAlgebra.antipode K x ∈ I }
      zero_mem' := by change HopfAlgebra.antipode K 0 ∈ I; simp [I.zero_mem]
      add_mem' := fun ha hb ↦ by
        change HopfAlgebra.antipode K (_ + _) ∈ I; rw [map_add]; exact I.add_mem ha hb
      smul_mem' := fun a {_} hx ↦ by
        change HopfAlgebra.antipode K (a * _) ∈ I; rw [HopfAlgebra.antipode_mul_antidistrib]
        exact @Ideal.IsTwoSided.mul_mem_of_left _ _ I hI₂ _ (HopfAlgebra.antipode K a) hx }
  refine ⟨L, ⟨fun {_} b hx ↦ by
    change HopfAlgebra.antipode K (_ * b) ∈ I; rw [HopfAlgebra.antipode_mul_antidistrib]
    exact I.mul_mem_left (HopfAlgebra.antipode K b) hx⟩,
    fun _ hx ↦ LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hIf hx)),
    finiteDimensional_quotient_of_ker_le L
      ((Ideal.Quotient.mkₐ K I).toLinearMap ∘ₗ HopfAlgebra.antipode K) fun x hx ↦ by
        change HopfAlgebra.antipode K x ∈ I; rwa [LinearMap.mem_ker, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx⟩

/-- Antipode structure on `Algebra.FiniteDual K H`. -/
noncomputable instance instHopfAlgebraStruct : HopfAlgebraStruct K (FiniteDual K H) where
  antipode :=
    { toFun := fun f ↦ ⟨f.toDual ∘ₗ HopfAlgebra.antipode K,
        antipode_mem_sweedlerFiniteDual f.mem_sweedlerFiniteDual⟩
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp }

@[simp, grind =] theorem antipode_apply (f : FiniteDual K H) (x : H) :
    HopfAlgebra.antipode K (A := FiniteDual K H) f x = f (HopfAlgebra.antipode K x) := rfl

private lemma mul'_apply_finiteDual (w : FiniteDual K H ⊗[K] FiniteDual K H) (x : H) :
    (LinearMap.mul' K (FiniteDual K H) w) x = toDualTensor K H w (Coalgebra.comul (R := K) x) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul _ _ =>
      rw [LinearMap.mul'_apply, mul_apply]; generalize Coalgebra.comul (R := K) x = z
      induction z using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂
  | add _ _ h₁ h₂ =>
      simpa only [map_add, add_apply, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂

/-- Hopf algebra structure on `Algebra.FiniteDual K H` when `H` is a `K`-Hopf algebra. -/
noncomputable instance instHopfAlgebra : HopfAlgebra K (FiniteDual K H) :=
  HopfAlgebra.ofConvInverse (HopfAlgebra.antipode K (A := FiniteDual K H))
    (WithConv.ext <| LinearMap.ext fun f ↦ ext fun x ↦ by
      rw [LinearMap.convMul_apply, mul'_apply_finiteDual, toDualTensor_map_tensor K H
          (HopfAlgebra.antipode K) LinearMap.id (HopfAlgebra.antipode K) LinearMap.id
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), toDualTensor_comul, LinearMap.comp_apply,
        ← LinearMap.rTensor_def, HopfAlgebra.mul_antipode_rTensor_comul_apply,
        Algebra.algebraMap_eq_smul_one]
      simp [mul_comm])
    (WithConv.ext <| LinearMap.ext fun f ↦ ext fun x ↦ by
      rw [LinearMap.convMul_apply, mul'_apply_finiteDual, toDualTensor_map_tensor K H
          LinearMap.id (HopfAlgebra.antipode K) LinearMap.id (HopfAlgebra.antipode K)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), toDualTensor_comul, LinearMap.comp_apply,
        ← LinearMap.lTensor_def, HopfAlgebra.mul_antipode_lTensor_comul_apply,
        Algebra.algebraMap_eq_smul_one]
      simp [mul_comm])
end HopfStructure

/-! ### 6. Group-like characters and units bridges -/

section GroupLikeCharacters
variable {K : Type u} {H : Type v} [Field K] [Ring H] [Bialgebra K H]

/-- Every `K`-algebra homomorphism `φ : H →ₐ[K] K` belongs to `Algebra.sweedlerFiniteDual K H`. -/
theorem algHomMem (φ : H →ₐ[K] K) : φ.toLinearMap ∈ sweedlerFiniteDual K H := by
  rw [Algebra.mem_sweedlerFiniteDual]
  refine ⟨RingHom.ker φ.toRingHom, inferInstance, fun x hx ↦ ?_,
    finiteDimensional_quotient_of_ker_le (RingHom.ker φ.toRingHom) φ.toLinearMap fun _ h ↦ h⟩
  change φ x = 0; exact RingHom.mem_ker.mp hx

/-- An element `f : Algebra.FiniteDual K H` is group-like iff its underlying functional is a
`K`-algebra homomorphism `H →ₐ[K] K`. -/
theorem isGroupLikeElem_iff (f : FiniteDual K H) :
    _root_.IsGroupLikeElem K f ↔ ∃ φ : H →ₐ[K] K, f.toDual = φ.toLinearMap := by
  constructor
  · intro hf
    refine ⟨AlgHom.ofLinearMap f.toDual (by exact hf.counit_eq_one) fun x y ↦ ?_, rfl⟩
    change f (x * y) = f x * f y
    rw [← toDualTensor_comul_apply, hf.comul_eq_tmul_self, toDualTensor_tmul_apply]
  · rintro ⟨φ, hφ⟩; have hf : ∀ x, f x = φ x := fun x ↦ DFunLike.congr_fun hφ x
    refine ⟨by rw [counit_apply, hf, map_one], toDualTensor_injective K H <|
      _root_.TensorProduct.ext' fun x y ↦ ?_⟩
    rw [toDualTensor_comul_apply, toDualTensor_tmul_apply, hf, hf, hf, map_mul]

variable (K H)
/-- Multiplicative monoid isomorphism between group-like elements of `Algebra.FiniteDual K H` and
the convolution monoid `WithConv (H →ₐ[K] K)`. -/
noncomputable def groupLikeEquivAlgHom :
    _root_.GroupLike K (FiniteDual K H) ≃* WithConv (H →ₐ[K] K) where
  toFun g := WithConv.toConv <| AlgHom.ofLinearMap g.val.toDual
    (by exact g.isGroupLikeElem_val.counit_eq_one) fun x y ↦ by
      change g.val (x * y) = g.val x * g.val y
      rw [← toDualTensor_comul_apply, g.isGroupLikeElem_val.comul_eq_tmul_self,
          toDualTensor_tmul_apply]
  invFun φ := ⟨⟨φ.ofConv.toLinearMap, algHomMem φ.ofConv⟩,
    (isGroupLikeElem_iff _).mpr ⟨φ.ofConv, rfl⟩⟩
  left_inv g := by ext x; rfl
  right_inv φ := WithConv.ext <| AlgHom.ext fun _ ↦ rfl
  map_mul' g₁ g₂ := WithConv.ext <| AlgHom.ext fun x ↦ by
    change (g₁.val * g₂.val) x = _; rw [mul_apply, AlgHom.convMul_apply]
    generalize Coalgebra.comul (R := K) x = z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) h₁ h₂

/-- Definitional characterization of `Algebra.FiniteDual.groupLikeEquivAlgHom`. -/
theorem groupLikeEquivAlgHom_def (g : _root_.GroupLike K (FiniteDual K H)) (x : H) :
    (groupLikeEquivAlgHom K H g).ofConv x = g.val x := rfl

@[simp, grind =] theorem groupLikeEquivAlgHom_apply_apply
    (g : _root_.GroupLike K (FiniteDual K H)) (x : H) :
    (groupLikeEquivAlgHom K H g).ofConv x = g.val x := rfl

@[simp, grind =] theorem groupLikeEquivAlgHom_symm_apply_apply
    (φ : WithConv (H →ₐ[K] K)) (x : H) :
    ((groupLikeEquivAlgHom K H).symm φ).val x = φ.ofConv x := rfl

/-- Group isomorphism between `(_root_.GroupLike K (FiniteDual K H))ˣ` and
`(WithConv (H →ₐ[K] K))ˣ`. -/
noncomputable def groupLikeUnitsEquivAlgHomUnits :
    (_root_.GroupLike K (FiniteDual K H))ˣ ≃* (WithConv (H →ₐ[K] K))ˣ :=
  Units.mapEquiv (groupLikeEquivAlgHom K H)

/-- Definitional characterization of `Algebra.FiniteDual.groupLikeUnitsEquivAlgHomUnits`. -/
theorem groupLikeUnitsEquivAlgHomUnits_def (u : (_root_.GroupLike K (FiniteDual K H))ˣ) :
    groupLikeUnitsEquivAlgHomUnits K H u =
      Units.map (groupLikeEquivAlgHom K H).toMonoidHom u := rfl

@[simp, grind =] theorem groupLikeUnitsEquivAlgHomUnits_apply_apply
    (u : (_root_.GroupLike K (FiniteDual K H))ˣ) (x : H) :
    ((groupLikeUnitsEquivAlgHomUnits K H u : WithConv (H →ₐ[K] K)).ofConv) x = u.val.val x := rfl

@[simp, grind =] theorem groupLikeUnitsEquivAlgHomUnits_symm_apply_apply
    (φ : (WithConv (H →ₐ[K] K))ˣ) (x : H) :
    ((groupLikeUnitsEquivAlgHomUnits K H).symm φ).val.val x =
      (φ : WithConv (H →ₐ[K] K)).ofConv x := rfl

/-- Group structure on invertible elements of `Algebra.FiniteDual K H` that are group-like. -/
noncomputable instance instGroupSubtypeGroupLikeUnits :
    Group { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } :=
  let : One { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } :=
    ⟨⟨1, _root_.IsGroupLikeElem.one⟩⟩
  let : Mul { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } :=
    ⟨fun a b ↦ ⟨a.val * b.val, _root_.IsGroupLikeElem.mul a.property b.property⟩⟩
  let : Inv { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } :=
    ⟨fun a ↦ ⟨a.val⁻¹, _root_.isGroupLikeElem_unitsInv.mpr a.property⟩⟩
  let : Div { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } :=
    ⟨fun a b ↦ ⟨a.val / b.val, by
      rw [div_eq_mul_inv]
      exact _root_.IsGroupLikeElem.mul a.property (_root_.isGroupLikeElem_unitsInv.mpr b.property)⟩⟩
  let : Pow { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } ℕ :=
    ⟨fun a n ↦ ⟨a.val ^ n, Units.val_pow_eq_pow_val a.val n ▸ _root_.IsGroupLikeElem.pow
        a.property⟩⟩
  let : Pow { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } ℤ :=
    ⟨fun a n ↦ ⟨a.val ^ n, by
      cases n with
      | ofNat m => exact Units.val_pow_eq_pow_val a.val m ▸ _root_.IsGroupLikeElem.pow a.property
      | negSucc m =>
          rw [zpow_negSucc]
          exact _root_.isGroupLikeElem_unitsInv.mpr
            (Units.val_pow_eq_pow_val a.val (m + 1) ▸ _root_.IsGroupLikeElem.pow a.property)⟩⟩
  Subtype.val_injective.group Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Group isomorphism between `(_root_.GroupLike K (FiniteDual K H))ˣ` and the group of units
of `FiniteDual K H` whose underlying elements are group-like. -/
noncomputable def groupLikeUnitsEquivSubtypeUnits :
    (_root_.GroupLike K (FiniteDual K H))ˣ ≃*
      { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) } where
  toFun u := ⟨⟨u.val.val, u.inv.val,
    congrArg _root_.GroupLike.val u.val_inv, congrArg _root_.GroupLike.val u.inv_val⟩,
        u.val.isGroupLikeElem_val⟩
  invFun v := ⟨⟨v.val.val, v.property⟩, ⟨v.val.inv, _root_.isGroupLikeElem_unitsInv.mpr v.property⟩,
    _root_.GroupLike.val_injective v.val.val_inv, _root_.GroupLike.val_injective v.val.inv_val⟩
  left_inv _ := Units.ext (_root_.GroupLike.val_injective rfl)
  right_inv _ := Subtype.ext (Units.ext rfl); map_mul' _ _ := Subtype.ext (Units.ext rfl)

/-- Definitional formula for `Algebra.FiniteDual.groupLikeUnitsEquivSubtypeUnits`. -/
theorem groupLikeUnitsEquivSubtypeUnits_def (u : (_root_.GroupLike K (FiniteDual K H))ˣ) :
    ((groupLikeUnitsEquivSubtypeUnits K H u : (FiniteDual K H)ˣ) : FiniteDual K H) =
      u.val.val := rfl

@[simp, grind =] theorem groupLikeUnitsEquivSubtypeUnits_apply
    (u : (_root_.GroupLike K (FiniteDual K H))ˣ) (x : H) :
    ((groupLikeUnitsEquivSubtypeUnits K H u : (FiniteDual K H)ˣ) : FiniteDual K H) x =
      u.val.val x := rfl

@[simp, grind =] theorem groupLikeUnitsEquivSubtypeUnits_symm_apply
    (v : { u : (FiniteDual K H)ˣ // _root_.IsGroupLikeElem K (u : FiniteDual K H) }) (x : H) :
    ((groupLikeUnitsEquivSubtypeUnits K H).symm v).val.val x = (v.val : FiniteDual K H) x := rfl
end GroupLikeCharacters

end Algebra.FiniteDual
