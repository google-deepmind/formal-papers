module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import PaperLib.Algebra.Lie.SemisimpleProduct

import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Irreducible Modules over Products of Lie Algebras

Pullbacks of Lie modules along Lie algebra homomorphisms, external tensor products of Lie modules
over binary and finite products of Lie algebras, and classification of finite-dimensional
irreducible modules over products of Lie algebras over an algebraically closed field.

## Main declarations

* `LieModule.Pullback`, `LieModule.Pullback.equiv`, `LieModule.Pullback.congr`,
  `LieModule.Pullback.isIrreducible_iff_of_surjective`: pullback along a Lie homomorphism.
* `LieModule.ExtTensor`, `LieModule.extTmul`, `LieModule.equivTensorProduct`,
  `LieModule.lie_extTmul`, `LieModule.ExtTensor.induction_on`: external tensor product `V₁ ⊗[R] V₂`.
* `LieModule.ExtTensor.maxTrivSubmodule_eq_range`, `LieModule.ExtTensor.maxTrivEquiv`,
  `LieModule.ExtTensor.equivPullbackFst`, `LieModule.ExtTensor.equivPullbackSnd`: invariants and
  collapsing rank-one trivial factors.
* `LieModule.exists_irreducible_lieSubmodule`,
  `LieModule.finrank_eq_one_of_isIrreducible_of_isTrivial`: irreducible submodules and trivial
  one-dimensional irreducibles.
* `LieModule.ProdIntertwiner`, `LieModule.prodEval`,
  `LieModule.linearIndependent_apply_sum_eq_zero`, `LieModule.prodEval_injective`: intertwiners
  and Schur injectivity of evaluation.
* `LieModule.exists_extTensor_equiv_of_isIrreducible`, `LieModule.ExtTensor.isIrreducible`,
  `LieModule.ExtTensor.nonempty_lieModuleEquiv_of_extTensor_equiv`: binary classification,
  irreducibility, and uniqueness of factors.
* `LieModule.IterExtTensor`, `LieModule.IterExtTensor.pure`,
  `LieModule.IterExtTensor.finrank`, `LieModule.IterExtTensor.isIrreducible`,
  `LieModule.exists_iterExtTensor_equiv_of_isIrreducible`: `Fin m` iterated external tensor product
  and classification.
* `LieModule.isIrreducible_pi_trichotomy`, `LieModule.isTrivial_or_existsUnique_isIrreducible_pi`:
  trichotomy and at-most-one-nontrivial dichotomy over finite products.

## References

* Arezoo Zohrabi, Pasha Zusmanovich, *A $\delta$-first Whitehead Lemma*, arXiv:2211.06645 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

universe u v v₁ v₂ w w₁ w₂

/-! ### 1. Pullback of a Lie module along a Lie homomorphism -/

namespace LieModule

private theorem isIrreducible_of_lieModuleEquiv {R L V W : Type*}
    [CommRing R] [LieRing L] [AddCommGroup V] [Module R V] [LieRingModule L V]
    [AddCommGroup W] [Module R W] [LieRingModule L W]
    [IsIrreducible R L W] (e : V ≃ₗ⁅R,L⁆ W) : IsIrreducible R L V := by
  have _ : Nontrivial W := nontrivial_of_isIrreducible R L W
  have _ : Nontrivial V := e.symm.injective.nontrivial
  refine IsIrreducible.mk fun N hN ↦ ?_
  have hmap : N.map (e : V →ₗ⁅R,L⁆ W) = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
    fun hbot ↦ hN <| (LieSubmodule.eq_bot_iff N).mpr fun v hv ↦ by
      have hmem : e v ∈ N.map (e : V →ₗ⁅R,L⁆ W) := ⟨v, hv, rfl⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem; exact e.injective (by simpa using hmem)
  refine eq_top_iff.mpr fun v _ ↦ ?_
  obtain ⟨_, hv', hv'Eq⟩ : e v ∈ N.map (e : V →ₗ⁅R,L⁆ W) := hmap ▸ LieSubmodule.mem_top _
  exact e.injective hv'Eq ▸ hv'

section Pullback

variable {R : Type u} {L₁ : Type v₁} {L₂ : Type v₂} {V : Type w} {W : Type w₁}
variable [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]

/-- The pullback (restriction or inflation) of an `L₂`-module `V` along a Lie algebra homomorphism
`f : L₁ →ₗ⁅R⁆ L₂`, carrying the `L₁`-action `⁅x, v⁆ = ⁅f x, v⁆`. -/
@[expose] def Pullback (_f : L₁ →ₗ⁅R⁆ L₂) (V : Type w) : Type w := V

namespace Pullback
variable (f : L₁ →ₗ⁅R⁆ L₂)

instance instAddCommGroup [AddCommGroup V] : AddCommGroup (Pullback f V) :=
  inferInstanceAs (AddCommGroup V)

instance instModule [AddCommGroup V] [Module R V] : Module R (Pullback f V) :=
  inferInstanceAs (Module R V)

instance instLieRingModule [AddCommGroup V] [LieRingModule L₂ V] :
    LieRingModule L₁ (Pullback f V) := LieRingModule.compLieHom V f

instance instLieModule [AddCommGroup V] [Module R V] [LieRingModule L₂ V] [LieModule R L₂ V] :
    LieModule R L₁ (Pullback f V) := LieModule.compLieHom V f

instance instModuleFinite [AddCommGroup V] [Module R V] [Module.Finite R V] :
    Module.Finite R (Pullback f V) := inferInstanceAs (Module.Finite R V)

instance instNontrivial [Nontrivial V] : Nontrivial (Pullback f V) := inferInstanceAs (Nontrivial V)

instance instIsTrivial [AddCommGroup V] [LieRingModule L₂ V] [IsTrivial L₂ V] :
    IsTrivial L₁ (Pullback f V) where trivial x v := IsTrivial.trivial (L := L₂) (M := V) (f x) v

variable [AddCommGroup V] [Module R V]

/-- The canonical `R`-linear equivalence identifying `Pullback f V` with `V`. -/
def equiv : Pullback f V ≃ₗ[R] V := LinearEquiv.refl R V

theorem equiv_def : equiv f = (LinearEquiv.refl R V : Pullback f V ≃ₗ[R] V) := by rfl

variable [LieRingModule L₂ V]

@[simp, grind =] theorem equiv_lie (x : L₁) (v : Pullback f V) :
    equiv f ⁅x, v⁆ = ⁅f x, equiv f v⁆ := by rfl

@[simp, grind =] theorem lie_equiv_symm (x : L₁) (v : V) :
    ⁅x, (equiv f).symm v⁆ = (equiv f).symm ⁅f x, v⁆ := by rfl

/-- `Pullback f V` is trivial over `L₁` iff every `f x` acts by zero on `V`. -/
@[simp] theorem isTrivial_iff :
    IsTrivial L₁ (Pullback f V) ↔ ∀ (x : L₁) (v : V), ⁅f x, v⁆ = 0 :=
  ⟨fun h x v ↦ congrArg (equiv f) (h.trivial x ((equiv f).symm v)),
   fun h ↦ ⟨fun x v ↦ (equiv f).injective (by simpa using h x (equiv f v))⟩⟩

variable [AddCommGroup W] [Module R W] [LieRingModule L₂ W]

/-- Functorial action of `Pullback f` on a morphism of `L₂`-modules. -/
def map (g : V →ₗ⁅R,L₂⁆ W) : Pullback f V →ₗ⁅R,L₁⁆ Pullback f W where
  toLinearMap := (equiv f).symm.toLinearMap ∘ₗ g.toLinearMap ∘ₗ (equiv f).toLinearMap
  map_lie' {x v} := congrArg (equiv f).symm (g.map_lie (f x) (equiv f v))

@[simp, grind =] theorem map_apply (g : V →ₗ⁅R,L₂⁆ W) (v : Pullback f V) :
    equiv f (map f g v) = g (equiv f v) := by rfl

/-- Functorial action of `Pullback f` on an equivalence of `L₂`-modules. -/
def congr (e : V ≃ₗ⁅R,L₂⁆ W) : Pullback f V ≃ₗ⁅R,L₁⁆ Pullback f W where
  __ := (equiv f).trans (e.toLinearEquiv.trans (equiv f).symm)
  map_lie' {x v} := congrArg (equiv f).symm ((e : V →ₗ⁅R,L₂⁆ W).map_lie (f x) (equiv f v))

@[simp, grind =] theorem congr_apply (e : V ≃ₗ⁅R,L₂⁆ W) (v : Pullback f V) :
    equiv f (congr f e v) = e (equiv f v) := by rfl

@[simp, grind =] theorem congr_symm_apply (e : V ≃ₗ⁅R,L₂⁆ W) (w : Pullback f W) :
    equiv f ((congr f e).symm w) = e.symm (equiv f w) := by rfl

/-- Pulling back along a surjective Lie algebra homomorphism preserves irreducibility. -/
theorem isIrreducible_of_surjective (hf : Function.Surjective f) [IsIrreducible R L₂ V] :
    IsIrreducible R L₁ (Pullback f V) := by
  have _ : Nontrivial V := nontrivial_of_isIrreducible R L₂ V
  refine IsIrreducible.mk fun P hP ↦ ?_
  let Q : LieSubmodule R L₂ V := { P.toSubmodule.map (equiv f).toLinearMap with
    lie_mem := by
      rintro y _ ⟨p, hp, rfl⟩; obtain ⟨x, rfl⟩ := hf y; exact ⟨⁅x, p⁆, P.lie_mem hp, rfl⟩ }
  have hmem (v : Pullback f V) : v ∈ P ↔ equiv f v ∈ Q :=
    ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨_, hw, hEq⟩ ↦ (equiv f).injective hEq ▸ hw⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top Q with hQ | hQ
  · exact absurd ((LieSubmodule.eq_bot_iff P).mpr fun v hv ↦ (equiv f).injective <| by
      have h0 : equiv f v = 0 := (LieSubmodule.mem_bot (R := R) _).mp (hQ ▸ (hmem v).mp hv)
      simpa using h0) hP
  · exact eq_top_iff.mpr fun v _ ↦ (hmem v).mpr (hQ ▸ LieSubmodule.mem_top _)

/-- If `Pullback f V` is irreducible over `L₁`, then `V` is irreducible over `L₂`. -/
theorem isIrreducible_of_pullback [IsIrreducible R L₁ (Pullback f V)] : IsIrreducible R L₂ V := by
  have _ : Nontrivial (Pullback f V) := nontrivial_of_isIrreducible R L₁ (Pullback f V)
  have _ : Nontrivial V := Function.Injective.nontrivial (equiv f).injective
  refine IsIrreducible.mk fun Q hQ ↦ ?_
  let P : LieSubmodule R L₁ (Pullback f V) := { Q.toSubmodule.comap (equiv f).toLinearMap with
    lie_mem := fun {x v} hv ↦ Q.lie_mem (x := f x) (m := equiv f v) hv }
  rcases IsSimpleOrder.eq_bot_or_eq_top P with hP | hP
  · refine absurd ((LieSubmodule.eq_bot_iff Q).mpr fun v hv ↦ ?_) hQ
    have hv' : (equiv f).symm v ∈ P := by change equiv f ((equiv f).symm v) ∈ Q; simpa using hv
    have h0 : (equiv f).symm v = 0 :=
      (LieSubmodule.mem_bot (R := R) (L := L₁) (M := Pullback f V) _).mp (hP ▸ hv')
    simpa using congrArg (equiv f) h0
  · refine eq_top_iff.mpr fun v _ ↦ ?_
    have hv' : (equiv f).symm v ∈ P := hP ▸ LieSubmodule.mem_top _
    change equiv f ((equiv f).symm v) ∈ Q at hv'; simpa using hv'

/-- Pulling back along a surjective Lie homomorphism preserves and reflects irreducibility. -/
theorem isIrreducible_iff_of_surjective (hf : Function.Surjective f) :
    IsIrreducible R L₁ (Pullback f V) ↔ IsIrreducible R L₂ V :=
  ⟨fun _ ↦ isIrreducible_of_pullback f, fun _ ↦ isIrreducible_of_surjective f hf⟩

/-- Pulling back along a Lie equivalence and then along its inverse recovers the original module. -/
def equivOfLieEquiv (e : L₁ ≃ₗ⁅R⁆ L₂) :
    Pullback e.symm.toLieHom (Pullback e.toLieHom V) ≃ₗ⁅R,L₂⁆ V where
  __ := (equiv e.symm.toLieHom).trans (equiv e.toLieHom)
  map_lie' {x v} := by
    change ⁅e (e.symm x), equiv e.toLieHom (equiv e.symm.toLieHom v)⁆ =
      ⁅x, equiv e.toLieHom (equiv e.symm.toLieHom v)⁆
    simp

@[simp, grind =] theorem equivOfLieEquiv_apply (e : L₁ ≃ₗ⁅R⁆ L₂)
    (v : Pullback e.symm.toLieHom (Pullback e.toLieHom V)) :
    equivOfLieEquiv e v = equiv e.toLieHom (equiv e.symm.toLieHom v) := by rfl

@[simp, grind =] theorem equivOfLieEquiv_symm_apply (e : L₁ ≃ₗ⁅R⁆ L₂) (v : V) :
    (equivOfLieEquiv (V := V) e).symm v =
      (equiv e.symm.toLieHom).symm ((equiv e.toLieHom).symm v) := by rfl

end Pullback
end Pullback

/-! ### 2. External tensor product of Lie modules -/

section ExtTensor

variable (R : Type u) (V₁ : Type w₁) (V₂ : Type w₂)
variable [CommRing R] [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- The external tensor product of two `R`-modules `V₁` and `V₂`, carrying the `(L₁ × L₂)`-Lie
module structure `⁅(x₁, x₂), v₁ ⊗ v₂⁆ = ⁅x₁, v₁⁆ ⊗ v₂ + v₁ ⊗ ⁅x₂, v₂⁆`. -/
@[expose] def ExtTensor : Type (max w₁ w₂) := V₁ ⊗[R] V₂

namespace ExtTensor
instance instAddCommGroup : AddCommGroup (ExtTensor R V₁ V₂) :=
  inferInstanceAs (AddCommGroup (V₁ ⊗[R] V₂))

instance instModule : Module R (ExtTensor R V₁ V₂) := inferInstanceAs (Module R (V₁ ⊗[R] V₂))

instance instModuleFinite [Module.Finite R V₁] [Module.Finite R V₂] :
    Module.Finite R (ExtTensor R V₁ V₂) := inferInstanceAs (Module.Finite R (V₁ ⊗[R] V₂))
end ExtTensor

/-- The canonical `R`-linear equivalence identifying `ExtTensor R V₁ V₂` with `V₁ ⊗[R] V₂`. -/
def equivTensorProduct : ExtTensor R V₁ V₂ ≃ₗ[R] V₁ ⊗[R] V₂ := LinearEquiv.refl R (V₁ ⊗[R] V₂)

theorem equivTensorProduct_def : equivTensorProduct R V₁ V₂ =
    (LinearEquiv.refl R (V₁ ⊗[R] V₂) : ExtTensor R V₁ V₂ ≃ₗ[R] V₁ ⊗[R] V₂) := by rfl

variable {V₁ V₂}

/-- The canonical `R`-bilinear pure-tensor constructor into `ExtTensor R V₁ V₂`. -/
def extTmul : V₁ →ₗ[R] V₂ →ₗ[R] ExtTensor R V₁ V₂ :=
  LinearMap.mk₂ R (fun v₁ v₂ ↦ (equivTensorProduct R V₁ V₂).symm (v₁ ⊗ₜ[R] v₂))
    (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add])
    (fun _ _ _ ↦ by rw [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul])

theorem extTmul_def (v₁ : V₁) (v₂ : V₂) :
    extTmul R v₁ v₂ = (equivTensorProduct R V₁ V₂).symm (v₁ ⊗ₜ[R] v₂) := by rfl

@[simp, grind =] theorem equivTensorProduct_extTmul (v₁ : V₁) (v₂ : V₂) :
    equivTensorProduct R V₁ V₂ (extTmul R v₁ v₂) = v₁ ⊗ₜ[R] v₂ := by rfl

@[simp, grind =] theorem equivTensorProduct_symm_tmul (v₁ : V₁) (v₂ : V₂) :
    (equivTensorProduct R V₁ V₂).symm (v₁ ⊗ₜ[R] v₂) = extTmul R v₁ v₂ := by rfl

namespace ExtTensor
variable {R}

/-- Induction principle for elements of `ExtTensor R V₁ V₂`. -/
@[elab_as_elim]
theorem induction_on {motive : ExtTensor R V₁ V₂ → Prop} (t : ExtTensor R V₁ V₂)
    (zero : motive 0) (tmul : ∀ v₁ v₂, motive (extTmul R v₁ v₂))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive t := by
  have _ := zero; exact TensorProduct.inductionOn (motive := motive) t tmul add

/-- Two `R`-linear maps out of `ExtTensor R V₁ V₂` are equal if they agree on all pure tensors. -/
@[ext] theorem linearMap_ext {W : Type*} [AddCommGroup W] [Module R W]
    {f g : ExtTensor R V₁ V₂ →ₗ[R] W}
    (h : ∀ v₁ v₂, f (extTmul R v₁ v₂) = g (extTmul R v₁ v₂)) : f = g := by
  apply LinearMap.ext; intro t
  exact induction_on t (by simp) h (fun _ _ hx hy ↦ by simp [hx, hy])

variable (R V₁ V₂)

/-- Universal property of `ExtTensor R V₁ V₂` as an `R`-module. -/
def lift {W : Type*} [AddCommGroup W] [Module R W] :
    (V₁ →ₗ[R] V₂ →ₗ[R] W) ≃ₗ[R] (ExtTensor R V₁ V₂ →ₗ[R] W) :=
  (TensorProduct.lift.equiv (.id R) V₁ V₂ W).trans
    (LinearEquiv.arrowCongr (equivTensorProduct R V₁ V₂).symm (LinearEquiv.refl R W))

variable {R V₁ V₂}

theorem lift_def {W : Type*} [AddCommGroup W] [Module R W] (f : V₁ →ₗ[R] V₂ →ₗ[R] W) :
    lift R V₁ V₂ f = (TensorProduct.lift f).comp (equivTensorProduct R V₁ V₂).toLinearMap := by rfl

@[simp, grind =] theorem lift_extTmul {W : Type*} [AddCommGroup W] [Module R W]
    (f : V₁ →ₗ[R] V₂ →ₗ[R] W) (v₁ : V₁) (v₂ : V₂) :
    lift R V₁ V₂ f (extTmul R v₁ v₂) = f v₁ v₂ := by rfl

section LieAction

variable {L₁ : Type v₁} {L₂ : Type v₂}
variable [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
variable [LieRingModule L₁ V₁] [LieModule R L₁ V₁] [LieRingModule L₂ V₂] [LieModule R L₂ V₂]

/-- The `(L₁ × L₂)`-action endomorphism on `V₁ ⊗[R] V₂`. -/
def actionEnd (x : L₁ × L₂) : Module.End R (V₁ ⊗[R] V₂) :=
  (LieModule.toEnd R L₁ V₁ x.1).rTensor V₂ + (LieModule.toEnd R L₂ V₂ x.2).lTensor V₁

/-- The `(L₁ × L₂)`-Lie ring module structure on `ExtTensor R V₁ V₂`, acting by
`⁅(x₁, x₂), v₁ ⊗ v₂⁆ = ⁅x₁, v₁⁆ ⊗ v₂ + v₁ ⊗ ⁅x₂, v₂⁆`. -/
instance instLieRingModule : LieRingModule (L₁ × L₂) (ExtTensor R V₁ V₂) where
  bracket x t := actionEnd (R := R) (V₁ := V₁) (V₂ := V₂) x t
  add_lie x y t := LinearMap.congr_fun (by
    simp only [actionEnd, Prod.fst_add, Prod.snd_add, map_add, LinearMap.rTensor_add,
      LinearMap.lTensor_add]; abel :
    actionEnd (R := R) (V₁ := V₁) (V₂ := V₂) (x + y) = actionEnd x + actionEnd y) t
  lie_add x t₁ t₂ := map_add (actionEnd (R := R) (V₁ := V₁) (V₂ := V₂) x) t₁ t₂
  leibniz_lie x y t := LinearMap.congr_fun (by
    apply TensorProduct.ext'; intro v₁ v₂
    simp only [actionEnd, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, toEnd_apply_apply, map_add, LieAlgebra.Prod.bracket_apply,
      lie_lie, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel :
    (actionEnd (R := R) (V₁ := V₁) (V₂ := V₂) x).comp (actionEnd y) =
      actionEnd ⁅x, y⁆ + (actionEnd y).comp (actionEnd x)) t

/-- The `(L₁ × L₂)`-Lie module structure on `ExtTensor R V₁ V₂`. -/
instance instLieModule : LieModule R (L₁ × L₂) (ExtTensor R V₁ V₂) where
  smul_lie c x t := LinearMap.congr_fun (by
    simp only [actionEnd, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.rTensor_smul,
      LinearMap.lTensor_smul, smul_add] :
    actionEnd (R := R) (V₁ := V₁) (V₂ := V₂) (c • x) = c • actionEnd x) t
  lie_smul c x t := map_smul (actionEnd (R := R) (V₁ := V₁) (V₂ := V₂) x) c t

end LieAction
end ExtTensor
end ExtTensor

section ExtTensorLieAPI

variable {R : Type u} {L₁ : Type v₁} {L₂ : Type v₂} {V₁ : Type w₁} {V₂ : Type w₂}
variable [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
variable [AddCommGroup V₁] [Module R V₁] [LieRingModule L₁ V₁] [LieModule R L₁ V₁]
variable [AddCommGroup V₂] [Module R V₂] [LieRingModule L₂ V₂] [LieModule R L₂ V₂]

/-- The `(L₁ × L₂)`-action on a pure tensor in `ExtTensor R V₁ V₂`. -/
@[simp, grind =] theorem lie_extTmul (x : L₁ × L₂) (v₁ : V₁) (v₂ : V₂) :
    ⁅x, extTmul R v₁ v₂⁆ = extTmul R ⁅x.1, v₁⁆ v₂ + extTmul R v₁ ⁅x.2, v₂⁆ := by
  change ExtTensor.actionEnd (R := R) (V₁ := V₁) (V₂ := V₂) x (v₁ ⊗ₜ[R] v₂) =
    ⁅x.1, v₁⁆ ⊗ₜ[R] v₂ + v₁ ⊗ₜ[R] ⁅x.2, v₂⁆
  simp only [ExtTensor.actionEnd, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, toEnd_apply_apply]

namespace ExtTensor

/-- Universal property of `ExtTensor R V₁ V₂` for `(L₁ × L₂)`-module homomorphisms. -/
def liftLie {W : Type*} [AddCommGroup W] [Module R W] [LieRingModule (L₁ × L₂) W]
    (f : V₁ →ₗ[R] V₂ →ₗ[R] W)
    (hf : ∀ (x : L₁ × L₂) (v₁ : V₁) (v₂ : V₂), ⁅x, f v₁ v₂⁆ = f ⁅x.1, v₁⁆ v₂ + f v₁ ⁅x.2, v₂⁆) :
    ExtTensor R V₁ V₂ →ₗ⁅R,L₁ × L₂⁆ W where
  toLinearMap := lift R V₁ V₂ f
  map_lie' {x t} := ExtTensor.induction_on t (by simp)
    (fun v₁ v₂ ↦ by simp only [LinearMap.toFun_eq_coe, lie_extTmul, map_add, lift_extTmul]
                    exact (hf x v₁ v₂).symm)
    (fun _ _ ha hb ↦ by simp only [LinearMap.toFun_eq_coe, lie_add, map_add] at ha hb ⊢
                        rw [ha, hb])

@[simp, grind =] theorem liftLie_extTmul {W : Type*} [AddCommGroup W] [Module R W]
    [LieRingModule (L₁ × L₂) W] (f : V₁ →ₗ[R] V₂ →ₗ[R] W)
    (hf : ∀ (x : L₁ × L₂) (v₁ : V₁) (v₂ : V₂), ⁅x, f v₁ v₂⁆ = f ⁅x.1, v₁⁆ v₂ + f v₁ ⁅x.2, v₂⁆)
    (v₁ : V₁) (v₂ : V₂) : liftLie f hf (extTmul R v₁ v₂) = f v₁ v₂ := by rfl

/-- Collapsing a free rank-one trivial right factor. -/
def equivPullbackFst (e : V₂ ≃ₗ[R] R) [IsTrivial L₂ V₂] :
    ExtTensor R V₁ V₂ ≃ₗ⁅R,L₁ × L₂⁆ Pullback (LieHom.fst R L₁ L₂) V₁ where
  __ := (equivTensorProduct R V₁ V₂).trans <| (TensorProduct.congr (LinearEquiv.refl R V₁) e).trans
      ((TensorProduct.rid R V₁).trans (Pullback.equiv (LieHom.fst R L₁ L₂)).symm)
  map_lie' {x t} := ExtTensor.induction_on t (by simp)
    (fun v₁ v₂ ↦ by
      simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply, equivTensorProduct_extTmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul, lie_extTmul,
        IsTrivial.trivial, map_zero, add_zero, Pullback.lie_equiv_symm, LieHom.fst_apply, lie_smul])
    (fun _ _ ha hb ↦ by simp only [LinearEquiv.toFun_eq_coe, lie_add, map_add] at ha hb ⊢
                        rw [ha, hb])

@[simp, grind =] theorem equivPullbackFst_extTmul (e : V₂ ≃ₗ[R] R) [IsTrivial L₂ V₂]
    (v₁ : V₁) (v₂ : V₂) : Pullback.equiv (LieHom.fst R L₁ L₂)
      (equivPullbackFst (L₁ := L₁) (L₂ := L₂) e (extTmul R v₁ v₂)) = e v₂ • v₁ := by
  simp [equivPullbackFst]

@[simp, grind =] theorem equivPullbackFst_symm_apply (e : V₂ ≃ₗ[R] R) [IsTrivial L₂ V₂]
    (v₁ : Pullback (LieHom.fst R L₁ L₂) V₁) :
    (equivPullbackFst (L₁ := L₁) (L₂ := L₂) e).symm v₁ =
      extTmul R (Pullback.equiv (LieHom.fst R L₁ L₂) v₁) (e.symm 1) := by
  change (equivTensorProduct R V₁ V₂).symm ((TensorProduct.congr (LinearEquiv.refl R V₁) e.symm)
      ((TensorProduct.rid R V₁).symm (Pullback.equiv (LieHom.fst R L₁ L₂) v₁))) = _; simp

/-- Collapsing a free rank-one trivial left factor. -/
def equivPullbackSnd (e : V₁ ≃ₗ[R] R) [IsTrivial L₁ V₁] :
    ExtTensor R V₁ V₂ ≃ₗ⁅R,L₁ × L₂⁆ Pullback (LieHom.snd R L₁ L₂) V₂ where
  __ := (equivTensorProduct R V₁ V₂).trans <| (TensorProduct.congr e (LinearEquiv.refl R V₂)).trans
      ((TensorProduct.lid R V₂).trans (Pullback.equiv (LieHom.snd R L₁ L₂)).symm)
  map_lie' {x t} := ExtTensor.induction_on t (by simp)
    (fun v₁ v₂ ↦ by
      simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply, equivTensorProduct_extTmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul, lie_extTmul,
        IsTrivial.trivial, map_zero, LinearMap.zero_apply, zero_add, Pullback.lie_equiv_symm,
        LieHom.snd_apply, lie_smul])
    (fun _ _ ha hb ↦ by simp only [LinearEquiv.toFun_eq_coe, lie_add, map_add] at ha hb ⊢
                        rw [ha, hb])

@[simp, grind =] theorem equivPullbackSnd_extTmul (e : V₁ ≃ₗ[R] R) [IsTrivial L₁ V₁]
    (v₁ : V₁) (v₂ : V₂) : Pullback.equiv (LieHom.snd R L₁ L₂)
      (equivPullbackSnd (L₁ := L₁) (L₂ := L₂) e (extTmul R v₁ v₂)) = e v₁ • v₂ := by
  simp [equivPullbackSnd]

@[simp, grind =] theorem equivPullbackSnd_symm_apply (e : V₁ ≃ₗ[R] R) [IsTrivial L₁ V₁]
    (v₂ : Pullback (LieHom.snd R L₁ L₂) V₂) :
    (equivPullbackSnd (L₁ := L₁) (L₂ := L₂) e).symm v₂ =
      extTmul R (e.symm 1) (Pullback.equiv (LieHom.snd R L₁ L₂) v₂) := by
  change (equivTensorProduct R V₁ V₂).symm ((TensorProduct.congr e.symm (LinearEquiv.refl R V₂))
      ((TensorProduct.lid R V₂).symm (Pullback.equiv (LieHom.snd R L₁ L₂) v₂))) = _; simp

section Map

variable {W₁ : Type*} {W₂ : Type*}
variable [AddCommGroup W₁] [Module R W₁] [LieRingModule L₁ W₁] [LieModule R L₁ W₁]
variable [AddCommGroup W₂] [Module R W₂] [LieRingModule L₂ W₂] [LieModule R L₂ W₂]

/-- Functorial action of `ExtTensor` on a pair of Lie module homomorphisms. -/
def map (f₁ : V₁ →ₗ⁅R,L₁⁆ W₁) (f₂ : V₂ →ₗ⁅R,L₂⁆ W₂) :
    ExtTensor R V₁ V₂ →ₗ⁅R,L₁ × L₂⁆ ExtTensor R W₁ W₂ :=
  liftLie (LinearMap.mk₂ R (fun v₁ v₂ ↦ extTmul R (f₁ v₁) (f₂ v₂))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun _ _ _ ↦ by simp)

theorem map_toLinearMap (f₁ : V₁ →ₗ⁅R,L₁⁆ W₁) (f₂ : V₂ →ₗ⁅R,L₂⁆ W₂) :
    (map f₁ f₂ : ExtTensor R V₁ V₂ →ₗ[R] ExtTensor R W₁ W₂) =
      (equivTensorProduct R W₁ W₂).symm.toLinearMap ∘ₗ
        TensorProduct.map (f₁ : V₁ →ₗ[R] W₁) (f₂ : V₂ →ₗ[R] W₂) ∘ₗ
        (equivTensorProduct R V₁ V₂).toLinearMap := by ext v₁ v₂; rfl

@[simp, grind =] theorem map_extTmul (f₁ : V₁ →ₗ⁅R,L₁⁆ W₁) (f₂ : V₂ →ₗ⁅R,L₂⁆ W₂)
    (v₁ : V₁) (v₂ : V₂) : map f₁ f₂ (extTmul R v₁ v₂) = extTmul R (f₁ v₁) (f₂ v₂) := by rfl

/-- Functorial action of `ExtTensor` on a pair of Lie module equivalences. -/
def congr (e₁ : V₁ ≃ₗ⁅R,L₁⁆ W₁) (e₂ : V₂ ≃ₗ⁅R,L₂⁆ W₂) :
    ExtTensor R V₁ V₂ ≃ₗ⁅R,L₁ × L₂⁆ ExtTensor R W₁ W₂ where
  __ := map (e₁ : V₁ →ₗ⁅R,L₁⁆ W₁) (e₂ : V₂ →ₗ⁅R,L₂⁆ W₂)
  invFun := map (e₁.symm : W₁ →ₗ⁅R,L₁⁆ V₁) (e₂.symm : W₂ →ₗ⁅R,L₂⁆ V₂)
  left_inv t := ExtTensor.induction_on t (by simp) (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    change map (e₁.symm : W₁ →ₗ⁅R,L₁⁆ V₁) (e₂.symm : W₂ →ₗ⁅R,L₂⁆ V₂)
      (map (e₁ : V₁ →ₗ⁅R,L₁⁆ W₁) (e₂ : V₂ →ₗ⁅R,L₂⁆ W₂) _) = _
    rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy
  right_inv t := ExtTensor.induction_on t (by simp) (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by
    change map (e₁ : V₁ →ₗ⁅R,L₁⁆ W₁) (e₂ : V₂ →ₗ⁅R,L₂⁆ W₂)
      (map (e₁.symm : W₁ →ₗ⁅R,L₁⁆ V₁) (e₂.symm : W₂ →ₗ⁅R,L₂⁆ V₂) _) = _
    rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy

@[simp, grind =] theorem congr_extTmul (e₁ : V₁ ≃ₗ⁅R,L₁⁆ W₁) (e₂ : V₂ ≃ₗ⁅R,L₂⁆ W₂)
    (v₁ : V₁) (v₂ : V₂) : congr e₁ e₂ (extTmul R v₁ v₂) = extTmul R (e₁ v₁) (e₂ v₂) := by rfl

@[simp, grind =] theorem congr_symm_extTmul (e₁ : V₁ ≃ₗ⁅R,L₁⁆ W₁) (e₂ : V₂ ≃ₗ⁅R,L₂⁆ W₂)
    (w₁ : W₁) (w₂ : W₂) :
    (congr e₁ e₂).symm (extTmul R w₁ w₂) = extTmul R (e₁.symm w₁) (e₂.symm w₂) := by rfl

end Map

/-- Symmetry equivalence flipping the two tensor factors of `ExtTensor R V₁ V₂`. -/
def prodComm : ExtTensor R V₁ V₂ ≃ₗ⁅R,L₁ × L₂⁆
    Pullback (LieEquiv.prodComm (R := R) (L₁ := L₁) (L₂ := L₂)).toLieHom (ExtTensor R V₂ V₁) :=
  let e : ExtTensor R V₁ V₂ ≃ₗ[R]
      Pullback (LieEquiv.prodComm (R := R) (L₁ := L₁) (L₂ := L₂)).toLieHom (ExtTensor R V₂ V₁) :=
    (equivTensorProduct R V₁ V₂).trans <| (TensorProduct.comm R V₁ V₂).trans <|
      (equivTensorProduct R V₂ V₁).symm.trans
        (Pullback.equiv (LieEquiv.prodComm (R := R) (L₁ := L₁) (L₂ := L₂)).toLieHom).symm
  { __ := e
    map_lie' := fun {x t} ↦ ExtTensor.induction_on t
      (by change e 0 = ⁅x, e 0⁆; rw [map_zero, lie_zero])
      (fun v₁ v₂ ↦ by
        change e ⁅x, extTmul R v₁ v₂⁆ = ⁅x, e (extTmul R v₁ v₂)⁆
        simp only [e, LinearEquiv.trans_apply, equivTensorProduct_extTmul, TensorProduct.comm_tmul,
          equivTensorProduct_symm_tmul, lie_extTmul, map_add, Pullback.lie_equiv_symm,
          LieEquiv.coe_toLieHom]
        exact add_comm _ _)
      (fun a b ha hb ↦ by
        change e ⁅x, a + b⁆ = ⁅x, e (a + b)⁆
        rw [lie_add, map_add, map_add, lie_add]; exact congrArg₂ (· + ·) ha hb) }

end ExtTensor
end ExtTensorLieAPI

section ExtTensorField

variable {K : Type u} {L₁ : Type v₁} {L₂ : Type v₂} {V₁ : Type w₁} {V₂ : Type w₂}
variable [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

private theorem exists_linearMap_apply_one {V : Type*} [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[K] K, φ v = 1 := by
  let b := Module.Basis.ofVectorSpace K V
  have hrep : b.repr v ≠ 0 := fun hr ↦ hv (b.repr.injective (by simpa using hr))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra h0; push Not at h0; exact hrep (Finsupp.ext h0)
  exact ⟨(b.repr v i)⁻¹ • b.coord i, by simp [Module.Basis.coord_apply, inv_mul_cancel₀ hi]⟩

namespace ExtTensor

/-- Over a field, `finrank K (ExtTensor K V₁ V₂) = finrank K V₁ * finrank K V₂`. -/
theorem finrank : Module.finrank K (ExtTensor K V₁ V₂) =
    Module.finrank K V₁ * Module.finrank K V₂ := by
  rw [(equivTensorProduct K V₁ V₂).finrank_eq, Module.finrank_tensorProduct]

/-- Over a field, the pure tensor of two nonzero vectors in `ExtTensor K V₁ V₂` is nonzero. -/
theorem extTmul_ne_zero {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    extTmul K v₁ v₂ ≠ 0 := by
  intro h; obtain ⟨φ, hφ⟩ := exists_linearMap_apply_one (K := K) hv₁
  let ψ : ExtTensor K V₁ V₂ →ₗ[K] V₂ := lift K V₁ V₂ (LinearMap.mk₂ K (fun u y ↦ φ u • y)
    (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ by rw [smul_add]) (fun _ _ _ ↦ by rw [smul_comm]))
  have h0 : ψ (extTmul K v₁ v₂) = 0 := by rw [h, map_zero]
  simp only [ψ, lift_extTmul, LinearMap.mk₂_apply, hφ, one_smul] at h0; exact hv₂ h0

/-- Over a field, the external tensor product of nontrivial vector spaces is nontrivial. -/
instance instNontrivial [Nontrivial V₁] [Nontrivial V₂] : Nontrivial (ExtTensor K V₁ V₂) := by
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁); obtain ⟨v₂, hv₂⟩ := exists_ne (0 : V₂)
  exact ⟨extTmul K v₁ v₂, 0, extTmul_ne_zero hv₁ hv₂⟩

private theorem nontrivial_factors_of_nontrivial [Nontrivial (ExtTensor K V₁ V₂)] :
    Nontrivial V₁ ∧ Nontrivial V₂ := by
  obtain ⟨t, ht⟩ := exists_ne (0 : ExtTensor K V₁ V₂)
  constructor <;> (by_contra h; rw [not_nontrivial_iff_subsingleton] at h)
  · exact ht (ExtTensor.induction_on t rfl (fun v₁ _ ↦ by rw [Subsingleton.elim v₁ 0]; simp)
      (fun _ _ ha hb ↦ by rw [ha, hb, add_zero]))
  · exact ht (ExtTensor.induction_on t rfl (fun _ v₂ ↦ by rw [Subsingleton.elim v₂ 0]; simp)
      (fun _ _ ha hb ↦ by rw [ha, hb, add_zero]))

private noncomputable def coordRightEquiv {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K V₂) :
    ExtTensor K V₁ V₂ ≃ₗ[K] (ι →₀ V₁) :=
  (equivTensorProduct K V₁ V₂).trans <| (TensorProduct.congr (LinearEquiv.refl K V₁) b.repr).trans
    (TensorProduct.finsuppScalarRight K K V₁ ι)

private theorem coordRightEquiv_extTmul {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K V₂)
    (v₁ : V₁) (v₂ : V₂) (i : ι) :
    coordRightEquiv b (extTmul K v₁ v₂) i = b.repr v₂ i • v₁ := by simp [coordRightEquiv]

private theorem coordRightEquiv_reconstruct {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K V₂) (t : ExtTensor K V₁ V₂) :
    ∑ i ∈ (coordRightEquiv b t).support, extTmul K (coordRightEquiv b t i) (b i) = t := by
  apply (coordRightEquiv b).injective; rw [map_sum]
  have hterm (i : ι) : coordRightEquiv b (extTmul K (coordRightEquiv b t i) (b i)) =
      Finsupp.single i (coordRightEquiv b t i) := by
    have hs : (coordRightEquiv b).symm (Finsupp.single i (coordRightEquiv b t i)) =
        extTmul K (coordRightEquiv b t i) (b i) := by simp [coordRightEquiv]
    rw [← hs, LinearEquiv.apply_symm_apply]
  simp_rw [hterm]; exact Finsupp.sum_single (coordRightEquiv b t)

private noncomputable def coordLeftEquiv {κ : Type*} [DecidableEq κ] (b : Module.Basis κ K V₁) :
    ExtTensor K V₁ V₂ ≃ₗ[K] (κ →₀ V₂) :=
  (equivTensorProduct K V₁ V₂).trans <| (TensorProduct.congr b.repr (LinearEquiv.refl K V₂)).trans
    (TensorProduct.finsuppScalarLeft K V₂ κ)

private theorem coordLeftEquiv_extTmul {κ : Type*} [DecidableEq κ] (b : Module.Basis κ K V₁)
    (v₁ : V₁) (v₂ : V₂) (j : κ) :
    coordLeftEquiv b (extTmul K v₁ v₂) j = b.repr v₁ j • v₂ := by simp [coordLeftEquiv]

private theorem coordLeftEquiv_reconstruct {κ : Type*} [DecidableEq κ]
    (b : Module.Basis κ K V₁) (t : ExtTensor K V₁ V₂) :
    ∑ j ∈ (coordLeftEquiv b t).support, extTmul K (b j) (coordLeftEquiv b t j) = t := by
  apply (coordLeftEquiv b).injective; rw [map_sum]
  have hterm (j : κ) : coordLeftEquiv b (extTmul K (b j) (coordLeftEquiv b t j)) =
      Finsupp.single j (coordLeftEquiv b t j) := by
    have hs : (coordLeftEquiv b).symm (Finsupp.single j (coordLeftEquiv b t j)) =
        extTmul K (b j) (coordLeftEquiv b t j) := by simp [coordLeftEquiv]
    rw [← hs, LinearEquiv.apply_symm_apply]
  simp_rw [hterm]; exact Finsupp.sum_single (coordLeftEquiv b t)

variable [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
variable [LieRingModule L₁ V₁] [LieModule K L₁ V₁] [LieRingModule L₂ V₂] [LieModule K L₂ V₂]

private theorem coordRightEquiv_lie_left {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K V₂)
    (x₁ : L₁) (t : ExtTensor K V₁ V₂) (i : ι) :
    coordRightEquiv b ⁅((x₁, (0 : L₂)) : L₁ × L₂), t⁆ i = ⁅x₁, coordRightEquiv b t i⁆ :=
  ExtTensor.induction_on t (by simp) (fun _ _ ↦ by simp [coordRightEquiv_extTmul, lie_smul])
    (fun _ _ ha hc ↦ by simp [lie_add, map_add, add_apply, ha, hc])

private theorem coordLeftEquiv_lie_right {κ : Type*} [DecidableEq κ] (b : Module.Basis κ K V₁)
    (x₂ : L₂) (t : ExtTensor K V₁ V₂) (j : κ) :
    coordLeftEquiv b ⁅(((0 : L₁), x₂) : L₁ × L₂), t⁆ j = ⁅x₂, coordLeftEquiv b t j⁆ :=
  ExtTensor.induction_on t (by simp) (fun _ _ ↦ by simp [coordLeftEquiv_extTmul, lie_smul])
    (fun _ _ ha hc ↦ by simp [lie_add, map_add, add_apply, ha, hc])

/-- Over a field, `ExtTensor.map` preserves injectivity. -/
theorem map_injective {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module K W₁] [LieRingModule L₁ W₁] [LieModule K L₁ W₁]
    [AddCommGroup W₂] [Module K W₂] [LieRingModule L₂ W₂] [LieModule K L₂ W₂]
    {f₁ : V₁ →ₗ⁅K,L₁⁆ W₁} {f₂ : V₂ →ₗ⁅K,L₂⁆ W₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective (map f₁ f₂) := by
  have hlin := map_toLinearMap f₁ f₂; intro t₁ t₂ hEq
  have h1 := LinearMap.congr_fun hlin t₁; have h2 := LinearMap.congr_fun hlin t₂
  simp only [LieModuleHom.coe_toLinearMap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] at h1 h2
  have hinj := TensorProduct.map_injective_of_flat_flat
    (f₁ : V₁ →ₗ[K] W₁) (f₂ : V₂ →ₗ[K] W₂) hf₁ hf₂
  exact (equivTensorProduct K V₁ V₂).injective
    (hinj ((equivTensorProduct K W₁ W₂).symm.injective (h1.symm.trans (hEq.trans h2))))

/-- Over a field, the `(L₁ × L₂)`-invariant submodule of `ExtTensor K V₁ V₂` equals the image of
`ExtTensor K (maxTrivSubmodule K L₁ V₁) (maxTrivSubmodule K L₂ V₂)`. -/
theorem maxTrivSubmodule_eq_range :
    maxTrivSubmodule K (L₁ × L₂) (ExtTensor K V₁ V₂) =
      (map (maxTrivSubmodule K L₁ V₁).incl (maxTrivSubmodule K L₂ V₂).incl).range := by
  classical
  apply le_antisymm
  · intro t ht; rw [mem_maxTrivSubmodule] at ht
    let b₂ := Module.Basis.ofVectorSpace K V₂; let c := coordRightEquiv (V₁ := V₁) b₂ t
    have hc_inv : ∀ i, c i ∈ maxTrivSubmodule K L₁ V₁ := fun i ↦
      (mem_maxTrivSubmodule K L₁ V₁ _).mpr fun x₁ ↦ by
        rw [← coordRightEquiv_lie_left (L₂ := L₂) b₂ x₁ t i, ht (x₁, 0), map_zero,
          zero_apply]
    let t₁ : ExtTensor K (maxTrivSubmodule K L₁ V₁) V₂ :=
      ∑ i ∈ c.support, extTmul K ⟨c i, hc_inv i⟩ (b₂ i)
    have ht₁ : map (maxTrivSubmodule K L₁ V₁).incl (LieModuleHom.id : V₂ →ₗ⁅K,L₂⁆ V₂) t₁ = t := by
      simp only [t₁, map_sum, map_extTmul, LieSubmodule.incl_apply, LieModuleHom.id_apply]
      exact coordRightEquiv_reconstruct b₂ t
    have ht₁_right : ∀ x₂ : L₂, ⁅((0 : L₁), x₂), t₁⁆ = 0 := fun x₂ ↦
      map_injective (K := K) (L₁ := L₁) (L₂ := L₂)
        (f₁ := (maxTrivSubmodule K L₁ V₁).incl) (f₂ := (LieModuleHom.id : V₂ →ₗ⁅K,L₂⁆ V₂))
        Subtype.val_injective Function.injective_id
        (by rw [LieModuleHom.map_lie, ht₁, ht (0, x₂), map_zero])
    let b₁ := Module.Basis.ofVectorSpace K (maxTrivSubmodule K L₁ V₁)
    let d := coordLeftEquiv (V₂ := V₂) b₁ t₁
    have hd_inv : ∀ j, d j ∈ maxTrivSubmodule K L₂ V₂ := fun j ↦
      (mem_maxTrivSubmodule K L₂ V₂ _).mpr fun x₂ ↦ by
        rw [← coordLeftEquiv_lie_right (L₁ := L₁) b₁ x₂ t₁ j, ht₁_right x₂, map_zero,
          zero_apply]
    let t₀ : ExtTensor K (maxTrivSubmodule K L₁ V₁) (maxTrivSubmodule K L₂ V₂) :=
      ∑ j ∈ d.support, extTmul K (b₁ j) ⟨d j, hd_inv j⟩
    refine ⟨t₀, ?_⟩
    have ht₀ : map (LieModuleHom.id : maxTrivSubmodule K L₁ V₁ →ₗ⁅K,L₁⁆ _)
        (maxTrivSubmodule K L₂ V₂).incl t₀ = t₁ := by
      simp only [t₀, map_sum, map_extTmul, LieSubmodule.incl_apply, LieModuleHom.id_apply]
      exact coordLeftEquiv_reconstruct b₁ t₁
    have hcomp : map (maxTrivSubmodule K L₁ V₁).incl (maxTrivSubmodule K L₂ V₂).incl =
        (map (maxTrivSubmodule K L₁ V₁).incl (LieModuleHom.id : V₂ →ₗ⁅K,L₂⁆ V₂)).comp
          (map (LieModuleHom.id : maxTrivSubmodule K L₁ V₁ →ₗ⁅K,L₁⁆ _)
            (maxTrivSubmodule K L₂ V₂).incl) := LieModuleHom.ext fun z ↦
      ExtTensor.induction_on z (by simp) (fun _ _ ↦ by simp) (fun _ _ ha hb ↦ by simp [ha, hb])
    rw [hcomp, LieModuleHom.comp_apply, ht₀, ht₁]
  · rintro _ ⟨t₀, rfl⟩; rw [mem_maxTrivSubmodule]; intro x
    exact ExtTensor.induction_on t₀ (by simp) (fun v₁ v₂ ↦ by
      simp only [map_extTmul, LieSubmodule.incl_apply, lie_extTmul,
        (mem_maxTrivSubmodule K L₁ V₁ v₁).mp v₁.property x.1,
        (mem_maxTrivSubmodule K L₂ V₂ v₂).mp v₂.property x.2, map_zero, LinearMap.zero_apply,
            add_zero])
      (fun _ _ ha hb ↦ by simp only [map_add, lie_add, ha, hb, add_zero])

private def maxTrivHom :
    ExtTensor K (maxTrivSubmodule K L₁ V₁) (maxTrivSubmodule K L₂ V₂) →ₗ⁅K,L₁ × L₂⁆
      maxTrivSubmodule K (L₁ × L₂) (ExtTensor K V₁ V₂) where
  toFun t := ⟨map (maxTrivSubmodule K L₁ V₁).incl (maxTrivSubmodule K L₂ V₂).incl t,
    by rw [maxTrivSubmodule_eq_range]; exact ⟨t, rfl⟩⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' c a := Subtype.ext (map_smul _ c a)
  map_lie' {x a} := Subtype.ext ((map _ _).map_lie x a)

private theorem maxTrivHom_bijective : Function.Bijective
    (maxTrivHom (K := K) (L₁ := L₁) (L₂ := L₂) (V₁ := V₁) (V₂ := V₂)) :=
  ⟨fun _ _ h ↦ map_injective Subtype.val_injective Subtype.val_injective (congrArg Subtype.val h),
   fun ⟨_, hy⟩ ↦ by rw [maxTrivSubmodule_eq_range] at hy; obtain ⟨t, rfl⟩ := hy; exact ⟨t, rfl⟩⟩

/-- Over a field, the `(L₁ × L₂)`-invariant submodule of `ExtTensor K V₁ V₂` is equivalent to the
external tensor product of the factor invariant submodules. -/
noncomputable def maxTrivEquiv :
    ExtTensor K (maxTrivSubmodule K L₁ V₁) (maxTrivSubmodule K L₂ V₂) ≃ₗ⁅K,L₁ × L₂⁆
      maxTrivSubmodule K (L₁ × L₂) (ExtTensor K V₁ V₂) :=
  LieModuleEquiv.ofBijective maxTrivHom maxTrivHom_bijective

@[simp, grind =] theorem coe_maxTrivEquiv_extTmul
    (v₁ : maxTrivSubmodule K L₁ V₁) (v₂ : maxTrivSubmodule K L₂ V₂) :
    (maxTrivEquiv (K := K) (L₁ := L₁) (L₂ := L₂) (extTmul K v₁ v₂) : ExtTensor K V₁ V₂) =
      extTmul K (v₁ : V₁) (v₂ : V₂) :=
  (congrArg Subtype.val (LieModuleEquiv.ofBijective_apply
    (maxTrivHom (K := K) (L₁ := L₁) (L₂ := L₂) (V₁ := V₁) (V₂ := V₂))
    maxTrivHom_bijective (extTmul K v₁ v₂))).trans (map_extTmul _ _ v₁ v₂)

/-- Over a field, when `V₂` is nontrivial, `L₁` acts trivially on `ExtTensor K V₁ V₂` iff it acts
trivially on `V₁`. -/
theorem isTrivial_pullback_inl_iff [Nontrivial V₂] :
    IsTrivial L₁ (Pullback (LieHom.inl K L₁ L₂) (ExtTensor K V₁ V₂)) ↔ IsTrivial L₁ V₁ := by
  rw [Pullback.isTrivial_iff]; refine ⟨fun h ↦ ?_, fun h x₁ t ↦ ?_⟩
  · obtain ⟨v₂, hv₂⟩ := exists_ne (0 : V₂); refine ⟨fun x₁ v₁ ↦ by_contra fun hne ↦ ?_⟩
    have h0 := h x₁ (extTmul K v₁ v₂)
    simp only [LieHom.inl_apply, lie_extTmul, zero_lie, map_zero, add_zero] at h0
    exact extTmul_ne_zero hne hv₂ h0
  · exact ExtTensor.induction_on t (by simp) (fun _ _ ↦ by simp [LieHom.inl_apply, h.trivial])
      (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])

/-- Over a field, when `V₁` is nontrivial, `L₂` acts trivially on `ExtTensor K V₁ V₂` iff it acts
trivially on `V₂`. -/
theorem isTrivial_pullback_inr_iff [Nontrivial V₁] :
    IsTrivial L₂ (Pullback (LieHom.inr K L₁ L₂) (ExtTensor K V₁ V₂)) ↔ IsTrivial L₂ V₂ := by
  rw [Pullback.isTrivial_iff]; refine ⟨fun h ↦ ?_, fun h x₂ t ↦ ?_⟩
  · obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁); refine ⟨fun x₂ v₂ ↦ by_contra fun hne ↦ ?_⟩
    have h0 := h x₂ (extTmul K v₁ v₂)
    simp only [LieHom.inr_apply, lie_extTmul, zero_lie, map_zero, LinearMap.zero_apply,
      zero_add] at h0
    exact extTmul_ne_zero hv₁ hne h0
  · exact ExtTensor.induction_on t (by simp) (fun _ _ ↦ by simp [LieHom.inr_apply, h.trivial])
      (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])

/-- If `ExtTensor K V₁ V₂` is irreducible over `L₁ × L₂`, then `V₁` is irreducible over `L₁`. -/
theorem isIrreducible_left_of_isIrreducible [IsIrreducible K (L₁ × L₂) (ExtTensor K V₁ V₂)] :
    IsIrreducible K L₁ V₁ := by
  have _ : Nontrivial (ExtTensor K V₁ V₂) :=
    nontrivial_of_isIrreducible K (L₁ × L₂) (ExtTensor K V₁ V₂)
  obtain ⟨_, _⟩ := nontrivial_factors_of_nontrivial (K := K) (V₁ := V₁) (V₂ := V₂)
  obtain ⟨v₂₀, hv₂₀⟩ := exists_ne (0 : V₂)
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_one (K := K) hv₂₀
  let ψ : ExtTensor K V₁ V₂ →ₗ[K] V₁ := lift K V₁ V₂ (LinearMap.mk₂ K (fun u y ↦ φ y • u)
    (fun _ _ _ ↦ by rw [smul_add]) (fun _ _ _ ↦ by rw [smul_comm])
    (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul]))
  refine IsIrreducible.mk fun N hN ↦ ?_
  have _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K L₁ V₁).mpr hN
  obtain ⟨n₀, hn₀⟩ := exists_ne (0 : N); let ι := map N.incl (LieModuleHom.id : V₂ →ₗ⁅K,L₂⁆ V₂)
  have hrange : ι.range = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top ι.range).resolve_left fun hbot ↦ by
    have hmem : extTmul K (n₀ : V₁) v₂₀ ∈ ι.range := ⟨extTmul K n₀ v₂₀, by simp [ι]⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact extTmul_ne_zero (fun h ↦ hn₀ (Subtype.ext h)) hv₂₀ hmem
  have hψ_mem : ∀ t : ExtTensor K N V₂, ψ (ι t) ∈ N := fun t ↦
    ExtTensor.induction_on t (by simp) (fun n _ ↦ by
      simp only [ι, map_extTmul, LieSubmodule.incl_apply, LieModuleHom.id_apply, ψ, lift_extTmul,
        LinearMap.mk₂_apply]; exact N.smul_mem _ n.property)
      (fun _ _ ha hb ↦ by simp only [map_add]; exact N.add_mem ha hb)
  refine eq_top_iff.mpr fun v₁ _ ↦ ?_
  obtain ⟨t, ht⟩ : extTmul K v₁ v₂₀ ∈ ι.range := hrange ▸ LieSubmodule.mem_top _
  exact (show v₁ = ψ (ι t) by rw [ht]; simp [ψ, hφ]) ▸ hψ_mem t

/-- If `ExtTensor K V₁ V₂` is irreducible over `L₁ × L₂`, then `V₂` is irreducible over `L₂`. -/
theorem isIrreducible_right_of_isIrreducible [IsIrreducible K (L₁ × L₂) (ExtTensor K V₁ V₂)] :
    IsIrreducible K L₂ V₂ := by
  have _ : IsIrreducible K (L₁ × L₂) (Pullback
      (LieEquiv.prodComm (R := K) (L₁ := L₁) (L₂ := L₂)).toLieHom (ExtTensor K V₂ V₁)) :=
    isIrreducible_of_lieModuleEquiv
      (prodComm (R := K) (L₁ := L₁) (L₂ := L₂) (V₁ := V₁) (V₂ := V₂)).symm
  have _ : IsIrreducible K (L₂ × L₁) (ExtTensor K V₂ V₁) := Pullback.isIrreducible_of_pullback
      (LieEquiv.prodComm (R := K) (L₁ := L₁) (L₂ := L₂)).toLieHom
  exact isIrreducible_left_of_isIrreducible (K := K) (L₁ := L₂) (L₂ := L₁) (V₁ := V₂) (V₂ := V₁)

private theorem nonempty_lieModuleEquiv_left_of_extTensor_equiv {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module K W₁] [LieRingModule L₁ W₁] [LieModule K L₁ W₁]
    [AddCommGroup W₂] [Module K W₂] [LieRingModule L₂ W₂] [LieModule K L₂ W₂]
    [IsIrreducible K L₁ V₁] [Nontrivial V₂] [IsIrreducible K L₁ W₁]
    (e : ExtTensor K V₁ V₂ ≃ₗ⁅K,L₁ × L₂⁆ ExtTensor K W₁ W₂) : Nonempty (V₁ ≃ₗ⁅K,L₁⁆ W₁) := by
  classical
  have _ : Nontrivial V₁ := nontrivial_of_isIrreducible K L₁ V₁
  obtain ⟨v₁₀, hv₁₀⟩ := exists_ne (0 : V₁); obtain ⟨v₂₀, hv₂₀⟩ := exists_ne (0 : V₂)
  have hene : e (extTmul K v₁₀ v₂₀) ≠ 0 := fun h0 ↦
    extTmul_ne_zero hv₁₀ hv₂₀ (e.injective (by simpa using h0))
  let b₂ := Module.Basis.ofVectorSpace K W₂
  have hc : coordRightEquiv b₂ (e (extTmul K v₁₀ v₂₀)) ≠ 0 := fun h0 ↦
    hene ((coordRightEquiv b₂).injective (by simpa using h0))
  obtain ⟨j, hj⟩ : ∃ j, coordRightEquiv b₂ (e (extTmul K v₁₀ v₂₀)) j ≠ 0 := by
    by_contra h; push Not at h; exact hc (Finsupp.ext h)
  let f : V₁ →ₗ⁅K,L₁⁆ W₁ :=
    { toFun := fun v₁ ↦ coordRightEquiv b₂ (e (extTmul K v₁ v₂₀)) j
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      map_lie' := fun {x₁ v₁} ↦ by
        have hlie : extTmul K ⁅x₁, v₁⁆ v₂₀ = ⁅((x₁, (0 : L₂)) : L₁ × L₂), extTmul K v₁ v₂₀⁆ := by
          simp
        rw [hlie, show e ⁅((x₁, (0 : L₂)) : L₁ × L₂), extTmul K v₁ v₂₀⁆ =
            ⁅((x₁, (0 : L₂)) : L₁ × L₂), e (extTmul K v₁ v₂₀)⁆ from
          (e : ExtTensor K V₁ V₂ →ₗ⁅K,L₁ × L₂⁆ ExtTensor K W₁ W₂).map_lie _ _,
          coordRightEquiv_lie_left] }
  exact TauCeti.LieModule.nonempty_lieModuleEquiv_of_ne_zero
    (f := f) (fun h0 ↦ hj (by simpa [f] using LieModuleHom.congr_fun h0 v₁₀))

/-- Uniqueness of irreducible factors in an external tensor product over any field. -/
theorem nonempty_lieModuleEquiv_of_extTensor_equiv {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module K W₁] [LieRingModule L₁ W₁] [LieModule K L₁ W₁]
    [AddCommGroup W₂] [Module K W₂] [LieRingModule L₂ W₂] [LieModule K L₂ W₂]
    [IsIrreducible K L₁ V₁] [IsIrreducible K L₂ V₂] [IsIrreducible K L₁ W₁] [IsIrreducible K L₂ W₂]
    (e : ExtTensor K V₁ V₂ ≃ₗ⁅K,L₁ × L₂⁆ ExtTensor K W₁ W₂) :
    Nonempty (V₁ ≃ₗ⁅K,L₁⁆ W₁) ∧ Nonempty (V₂ ≃ₗ⁅K,L₂⁆ W₂) := by
  have _ : Nontrivial V₂ := nontrivial_of_isIrreducible K L₂ V₂
  have _ : Nontrivial V₁ := nontrivial_of_isIrreducible K L₁ V₁
  refine ⟨nonempty_lieModuleEquiv_left_of_extTensor_equiv e, ?_⟩
  let eL := LieEquiv.prodComm (R := K) (L₁ := L₁) (L₂ := L₂)
  let e' : ExtTensor K V₂ V₁ ≃ₗ⁅K,L₂ × L₁⁆ ExtTensor K W₂ W₁ :=
    (Pullback.equivOfLieEquiv eL).symm.trans <|
      (Pullback.congr eL.symm.toLieHom ((prodComm (R := K)).symm.trans
        (e.trans (prodComm (R := K))))).trans (Pullback.equivOfLieEquiv eL)
  exact nonempty_lieModuleEquiv_left_of_extTensor_equiv e'

end ExtTensor
end ExtTensorField

/-! ### 3. Classification of finite-dimensional irreducible `(L₁ × L₂)`-modules -/

section IrreducibleSubmodule

variable {K : Type u} {L : Type v} {V : Type w}
variable [Field K] [LieRing L] [AddCommGroup V] [Module K V] [LieRingModule L V]

/-- Every nontrivial finite-dimensional Lie module over a field contains an irreducible Lie
submodule. -/
theorem exists_irreducible_lieSubmodule [FiniteDimensional K V] [Nontrivial V] :
    ∃ W : LieSubmodule K L V, IsIrreducible K L W := by classical
  have hex : ∃ n : ℕ, ∃ N : LieSubmodule K L V, N ≠ ⊥ ∧ Module.finrank K N = n :=
    ⟨Module.finrank K (⊤ : LieSubmodule K L V), ⊤, top_ne_bot, rfl⟩
  obtain ⟨W, hWne, hWdim⟩ := Nat.find_spec hex
  refine ⟨W, (TauCeti.isIrreducible_iff_isAtom W).mpr ⟨hWne, fun P hPW ↦ by_contra fun hPne ↦ ?_⟩⟩
  have hsub : P.toSubmodule < W.toSubmodule :=
    lt_of_le_of_ne (fun _ hx ↦ hPW.le hx) (fun h ↦ hPW.ne (LieSubmodule.toSubmodule_injective h))
  exact Nat.find_min hex (hWdim ▸ Submodule.finrank_lt_finrank_of_lt hsub) ⟨P, hPne, rfl⟩

/-- Every irreducible trivial Lie module over a field has dimension `1`. -/
theorem finrank_eq_one_of_isIrreducible_of_isTrivial [IsIrreducible K L V] [IsTrivial L V] :
    Module.finrank K V = 1 := by
  have _ : Nontrivial V := nontrivial_of_isIrreducible K L V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let N : LieSubmodule K L V := { Submodule.span K ({v₀} : Set V) with
      lie_mem := fun _ ↦ by rw [IsTrivial.trivial]; exact Submodule.zero_mem _ }
  have hNtop : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left fun hbot ↦ by
    have hv₀N : v₀ ∈ N := Submodule.subset_span (Set.mem_singleton v₀)
    exact hv₀ ((LieSubmodule.mem_bot _).mp (hbot ▸ hv₀N))
  rw [finrank_eq_one_iff_of_ne_zero' v₀ hv₀]
  exact fun v ↦ Submodule.mem_span_singleton.mp (show v ∈ N from hNtop ▸ LieSubmodule.mem_top v)

end IrreducibleSubmodule

section ProdIntertwiner

variable (R : Type u) (L₁ : Type v₁) (L₂ : Type v₂) (W : Type w₁) (V : Type w₂)
variable [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
variable [AddCommGroup W] [Module R W] [LieRingModule L₁ W]
variable [AddCommGroup V] [Module R V] [LieRingModule (L₁ × L₂) V]

/-- The space of `L₁`-module intertwiners from an `L₁`-module `W` into an `(L₁ × L₂)`-module `V`
restricted to `L₁`, carrying the natural `L₂`-action `⁅x₂, f⁆ w = ⁅(0, x₂), f w⁆`. -/
@[expose] def ProdIntertwiner : Type (max w₁ w₂) := W →ₗ⁅R,L₁⁆ Pullback (LieHom.inl R L₁ L₂) V

namespace ProdIntertwiner

instance instAddCommGroup : AddCommGroup (ProdIntertwiner R L₁ L₂ W V) :=
  inferInstanceAs (AddCommGroup (W →ₗ⁅R,L₁⁆ Pullback (LieHom.inl R L₁ L₂) V))

instance instModule [LieModule R (L₁ × L₂) V] : Module R (ProdIntertwiner R L₁ L₂ W V) :=
  inferInstanceAs (Module R (W →ₗ⁅R,L₁⁆ Pullback (LieHom.inl R L₁ L₂) V))

/-- The canonical `R`-linear equivalence identifying `ProdIntertwiner R L₁ L₂ W V` with
`W →ₗ⁅R,L₁⁆ Pullback (LieHom.inl R L₁ L₂) V`. -/
def equiv [LieModule R (L₁ × L₂) V] :
    ProdIntertwiner R L₁ L₂ W V ≃ₗ[R] (W →ₗ⁅R,L₁⁆ Pullback (LieHom.inl R L₁ L₂) V) :=
  LinearEquiv.refl R _

/-- The `L₂`-action on `ProdIntertwiner R L₁ L₂ W V`. -/
def act [LieModule R (L₁ × L₂) V] (x₂ : L₂) (f : ProdIntertwiner R L₁ L₂ W V) :
    ProdIntertwiner R L₁ L₂ W V := (equiv R L₁ L₂ W V).symm
    { toFun := fun w ↦ (Pullback.equiv (LieHom.inl R L₁ L₂)).symm
        ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆
      map_add' := fun _ _ ↦ by rw [map_add, map_add, lie_add, map_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, map_smul, lie_smul, map_smul, RingHom.id_apply]
      map_lie' := fun {x₁ w} ↦ by
        apply (Pullback.equiv (LieHom.inl R L₁ L₂)).injective
        simp only [LinearEquiv.apply_symm_apply, LieModuleHom.map_lie, Pullback.equiv_lie,
          LieHom.inl_apply]
        have hcomm : ⁅(((0 : L₁), x₂) : L₁ × L₂), ((x₁, (0 : L₂)) : L₁ × L₂)⁆ = 0 := by simp
        rw [leibniz_lie ((0 : L₁), x₂) (x₁, (0 : L₂)), hcomm, zero_lie, zero_add] }

/-- The `L₂`-Lie ring module structure on `ProdIntertwiner R L₁ L₂ W V`. -/
instance instLieRingModule [LieModule R (L₁ × L₂) V] :
    LieRingModule L₂ (ProdIntertwiner R L₁ L₂ W V) where
  bracket x₂ f := act R L₁ L₂ W V x₂ f
  add_lie x₂ y₂ f := (equiv R L₁ L₂ W V).injective <| LieModuleHom.ext fun w ↦
    (Pullback.equiv (LieHom.inl R L₁ L₂)).injective <| by
      change ⁅((0 : L₁), x₂ + y₂),
          Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆ =
        ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆ +
        ⁅((0 : L₁), y₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆
      rw [show ((0 : L₁), x₂ + y₂) = ((0 : L₁), x₂) + ((0 : L₁), y₂) by ext <;> simp, add_lie]
  lie_add x₂ f g := (equiv R L₁ L₂ W V).injective <| LieModuleHom.ext fun w ↦
    (Pullback.equiv (LieHom.inl R L₁ L₂)).injective <| by
      change ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂)
          (equiv R L₁ L₂ W V f w + equiv R L₁ L₂ W V g w)⁆ =
        ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆ +
        ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V g w)⁆
      rw [map_add, lie_add]
  leibniz_lie x₂ y₂ f := (equiv R L₁ L₂ W V).injective <| LieModuleHom.ext fun w ↦
    (Pullback.equiv (LieHom.inl R L₁ L₂)).injective <| by
      change ⁅((0 : L₁), x₂),
          ⁅((0 : L₁), y₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆⁆ =
        ⁅((0 : L₁), ⁅x₂, y₂⁆), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆ +
        ⁅((0 : L₁), y₂),
          ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆⁆
      rw [leibniz_lie ((0 : L₁), x₂) ((0 : L₁), y₂)]; simp

/-- The `L₂`-Lie module structure on `ProdIntertwiner R L₁ L₂ W V`. -/
instance instLieModule [LieModule R (L₁ × L₂) V] :
    LieModule R L₂ (ProdIntertwiner R L₁ L₂ W V) where
  smul_lie c x₂ f := (equiv R L₁ L₂ W V).injective <| LieModuleHom.ext fun w ↦
    (Pullback.equiv (LieHom.inl R L₁ L₂)).injective <| by
      change ⁅((0 : L₁), c • x₂),
          Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆ =
        c • ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆
      rw [show ((0 : L₁), c • x₂) = c • ((0 : L₁), x₂) by ext <;> simp, smul_lie]
  lie_smul c x₂ f := (equiv R L₁ L₂ W V).injective <| LieModuleHom.ext fun w ↦
    (Pullback.equiv (LieHom.inl R L₁ L₂)).injective <| by
      change ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (c • equiv R L₁ L₂ W V f w)⁆ =
        c • ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆
      rw [map_smul, lie_smul]

@[simp, grind =] theorem bracket_apply [LieModule R (L₁ × L₂) V] (x₂ : L₂)
    (f : ProdIntertwiner R L₁ L₂ W V) (w : W) :
    Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V ⁅x₂, f⁆ w) =
      ⁅((0 : L₁), x₂), Pullback.equiv (LieHom.inl R L₁ L₂) (equiv R L₁ L₂ W V f w)⁆ := by rfl

end ProdIntertwiner

/-- The canonical `(L₁ × L₂)`-module evaluation homomorphism
`ExtTensor R W (ProdIntertwiner R L₁ L₂ W V) →ₗ⁅R,L₁ × L₂⁆ V` sending `w ⊗ f` to `f w`. -/
def prodEval [LieModule R L₁ W] [LieModule R (L₁ × L₂) V] :
    ExtTensor R W (ProdIntertwiner R L₁ L₂ W V) →ₗ⁅R,L₁ × L₂⁆ V :=
  ExtTensor.liftLie (LinearMap.mk₂ R
      (fun w f ↦ Pullback.equiv (LieHom.inl R L₁ L₂) (ProdIntertwiner.equiv R L₁ L₂ W V f w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul]))
    (fun x w f ↦ by
      simp only [LinearMap.mk₂_apply, ProdIntertwiner.bracket_apply]
      have h1 : Pullback.equiv (LieHom.inl R L₁ L₂)
          (ProdIntertwiner.equiv R L₁ L₂ W V f ⁅x.1, w⁆) =
          ⁅(x.1, (0 : L₂)), Pullback.equiv (LieHom.inl R L₁ L₂)
            (ProdIntertwiner.equiv R L₁ L₂ W V f w)⁆ := by
        rw [LieModuleHom.map_lie, Pullback.equiv_lie, LieHom.inl_apply]
      rw [h1, ← add_lie]; congr 1; ext <;> simp)

@[simp, grind =] theorem prodEval_extTmul [LieModule R L₁ W] [LieModule R (L₁ × L₂) V]
    (w : W) (f : ProdIntertwiner R L₁ L₂ W V) :
    prodEval R L₁ L₂ W V (extTmul R w f) =
      Pullback.equiv (LieHom.inl R L₁ L₂) (ProdIntertwiner.equiv R L₁ L₂ W V f w) := by rfl

end ProdIntertwiner

section ProdClassification

variable {K : Type u} {L₁ : Type v₁} {L₂ : Type v₂}
variable [Field K] [IsAlgClosed K]
variable [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]

/-- **Schur-lemma independence of evaluation**: over an algebraically closed field `K`, if `W` is
a finite-dimensional irreducible `L₁`-module, `U` is any `L₁`-module, and
`f : Fin n → (W →ₗ⁅K,L₁⁆ U)` is `K`-linearly independent, then `∑ i, f i (w i) = 0` forces
`w i = 0` for all `i`. -/
theorem linearIndependent_apply_sum_eq_zero {W : Type w₁} {U : Type w₂}
    [AddCommGroup W] [Module K W] [LieRingModule L₁ W] [LieModule K L₁ W]
    [FiniteDimensional K W] [IsIrreducible K L₁ W]
    [AddCommGroup U] [Module K U] [LieRingModule L₁ U] [LieModule K L₁ U] :
    ∀ {n : ℕ} {f : Fin n → (W →ₗ⁅K,L₁⁆ U)}, LinearIndependent K f →
      ∀ {w : Fin n → W}, ∑ i, f i (w i) = 0 → ∀ i, w i = 0
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, f, hf, w, hsum, i => by
    let f' : Fin n → (W →ₗ⁅K,L₁⁆ U) := fun j ↦ f j.castSucc
    have hf' : LinearIndependent K f' := hf.comp Fin.castSucc (Fin.castSucc_injective n)
    let S : LieSubmodule K L₁ U := ⨆ j : Fin n, (f' j).range
    let Φ : (Fin n → W) →ₗ[K] S :=
      { toFun := fun x ↦ ⟨∑ j : Fin n, f' j (x j),
          S.sum_mem fun j _ ↦ (le_iSup (fun k : Fin n ↦ (f' k).range) j) ⟨x j, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [Finset.sum_add_distrib])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum]) }
    have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun x hx ↦
      funext (linearIndependent_apply_sum_eq_zero hf' (congrArg Subtype.val hx))
    have hΦ_surj : Function.Surjective Φ := by
      rw [← LinearMap.range_eq_top, eq_top_iff]; intro s _
      have hs : (s : U) ∈ ⨆ j : Fin n, (f' j).range.toSubmodule := by
        rw [← LieSubmodule.iSup_toSubmodule]; exact s.property
      obtain ⟨x, hx⟩ : ∃ x : Fin n → W, (Φ x : U) = s := by
        refine Submodule.iSup_induction (fun j : Fin n ↦ (f' j).range.toSubmodule)
          (motive := fun u ↦ ∃ x : Fin n → W, (Φ x : U) = u) hs ?_ ⟨0, by simp⟩
          (fun _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦
            ⟨x₁ + x₂, by rw [map_add, Submodule.coe_add, hx₁, hx₂]⟩)
        rintro j _ ⟨v, rfl⟩; refine ⟨Pi.single (M := fun _ : Fin n ↦ W) j v, ?_⟩
        change ∑ k : Fin n, f' k (Pi.single (M := fun _ : Fin n ↦ W) j v k) = f' j v
        rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
      exact ⟨x, Subtype.ext hx⟩
    let e : (Fin n → W) ≃ₗ[K] S := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
    have he_lie : ∀ (a : L₁) (x : Fin n → W), e (fun j ↦ ⁅a, x j⁆) = ⁅a, e x⁆ := fun a x ↦
      Subtype.ext (by
        change ∑ j : Fin n, f' j ⁅a, x j⁆ = ⁅a, ∑ j : Fin n, f' j (x j)⁆; simp [lie_sum])
    have he_symm_lie (a : L₁) (s : S) (j : Fin n) : e.symm ⁅a, s⁆ j = ⁅a, e.symm s j⁆ := by
      have hEq := congrArg e.symm (by rw [he_lie a (e.symm s), LinearEquiv.apply_symm_apply] :
        e (fun k ↦ ⁅a, e.symm s k⁆) = ⁅a, s⁆)
      rw [LinearEquiv.symm_apply_apply] at hEq; exact (congrFun hEq j).symm
    let P : LieSubmodule K L₁ W := S.comap (f (Fin.last n))
    have hsplit : ∑ j : Fin n, f' j (w j.castSucc) + f (Fin.last n) (w (Fin.last n)) = 0 := by
      simpa [f'] using (Fin.sum_univ_castSucc (fun i ↦ f i (w i))).symm.trans hsum
    have hlast_mem : w (Fin.last n) ∈ P := by
      rw [LieSubmodule.mem_comap, eq_neg_of_add_eq_zero_right hsplit]
      exact S.neg_mem (S.sum_mem fun j _ ↦
        (le_iSup (fun k : Fin n ↦ (f' k).range) j) ⟨w j.castSucc, rfl⟩)
    rcases IsSimpleOrder.eq_bot_or_eq_top P with hP | hP
    · have hlast0 : w (Fin.last n) = 0 := (LieSubmodule.mem_bot _).mp (hP ▸ hlast_mem)
      exact Fin.lastCases hlast0
        (linearIndependent_apply_sum_eq_zero hf' (by simpa [hlast0] using hsplit)) i
    · exfalso
      have htop : ∀ v : W, f (Fin.last n) v ∈ S := fun v ↦
        LieSubmodule.mem_comap.mp (show v ∈ P from hP ▸ LieSubmodule.mem_top v)
      let g : Fin n → (W →ₗ⁅K,L₁⁆ W) := fun j ↦
        { toFun := fun v ↦ e.symm ⟨f (Fin.last n) v, htop v⟩ j
          map_add' := fun a b ↦ by
            have hadd : (⟨f (Fin.last n) (a + b), htop (a + b)⟩ : S) =
                ⟨f (Fin.last n) a, htop a⟩ + ⟨f (Fin.last n) b, htop b⟩ :=
              Subtype.ext (map_add _ a b)
            rw [hadd, map_add, Pi.add_apply]
          map_smul' := fun c a ↦ by
            have hsmul : (⟨f (Fin.last n) (c • a), htop (c • a)⟩ : S) =
                c • ⟨f (Fin.last n) a, htop a⟩ := Subtype.ext (map_smul _ c a)
            rw [hsmul, map_smul, Pi.smul_apply, RingHom.id_apply]
          map_lie' := fun {a v} ↦ by
            have hlie : (⟨f (Fin.last n) ⁅a, v⁆, htop ⁅a, v⁆⟩ : S) =
                ⁅a, ⟨f (Fin.last n) v, htop v⟩⁆ := Subtype.ext (LieModuleHom.map_lie _ a v)
            rw [hlie, he_symm_lie] }
      choose c hc using fun j ↦ TauCeti.exists_forall_apply_eq_smul K L₁ W (g j)
      have hdep : f (Fin.last n) = ∑ j : Fin n, c j • f j.castSucc := LieModuleHom.ext fun v ↦ by
        have h2 : f (Fin.last n) v = ∑ j : Fin n, f' j (g j v) :=
          congrArg Subtype.val (LinearEquiv.apply_symm_apply e ⟨f (Fin.last n) v, htop v⟩).symm
        have hsum_eval : ∀ s : Finset (Fin n),
            (∑ j ∈ s, c j • f j.castSucc) v = ∑ j ∈ s, c j • f j.castSucc v := fun s ↦
          Finset.cons_induction (by simp)
            (fun _ _ _ ih ↦ by
              rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg₂ (· + ·) rfl ih) s
        rw [h2, hsum_eval Finset.univ]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j v, map_smul]
      have hmem : f (Fin.last n) ∈ Submodule.span K (Set.range f') := hdep ▸
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
      refine (linearIndependent_iff_notMem_span.mp hf (Fin.last n)) (Submodule.span_mono ?_ hmem)
      rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, ⟨Set.mem_univ _, Fin.castSucc_ne_last j⟩, rfl⟩

/-- Over an algebraically closed field `K`, for any finite-dimensional irreducible `L₁`-module `W`
and any `(L₁ × L₂)`-module `V`, `prodEval` is injective. -/
theorem prodEval_injective {W : Type w₁} {V : Type w₂}
    [AddCommGroup W] [Module K W] [LieRingModule L₁ W] [LieModule K L₁ W]
    [FiniteDimensional K W] [IsIrreducible K L₁ W]
    [AddCommGroup V] [Module K V] [LieRingModule (L₁ × L₂) V] [LieModule K (L₁ × L₂) V] :
    Function.Injective (prodEval K L₁ L₂ W V) := by classical
  rw [injective_iff_map_eq_zero]; intro t ht
  let b := Module.Basis.ofVectorSpace K (ProdIntertwiner K L₁ L₂ W V)
  let c := ExtTensor.coordRightEquiv (V₁ := W) b t
  have hsum_V : ∑ i ∈ c.support,
      Pullback.equiv (LieHom.inl K L₁ L₂) (ProdIntertwiner.equiv K L₁ L₂ W V (b i) (c i)) = 0 := by
    have := congrArg (prodEval K L₁ L₂ W V) (ExtTensor.coordRightEquiv_reconstruct b t)
    rw [map_sum] at this; simpa only [prodEval_extTmul, ht] using this
  have hsum : ∑ i ∈ c.support, ProdIntertwiner.equiv K L₁ L₂ W V (b i) (c i) = 0 :=
    (Pullback.equiv (LieHom.inl K L₁ L₂)).injective (by simpa [map_sum] using hsum_V)
  let eqv : Fin c.support.card ≃ c.support := c.support.equivFin.symm
  let f : Fin c.support.card → (W →ₗ⁅K,L₁⁆ Pullback (LieHom.inl K L₁ L₂) V) :=
    fun k ↦ ProdIntertwiner.equiv K L₁ L₂ W V (b (eqv k).val)
  have hf : LinearIndependent K f :=
    (ProdIntertwiner.equiv K L₁ L₂ W V).toLinearMap.linearIndependent_iff_of_injOn
      (ProdIntertwiner.equiv K L₁ L₂ W V).injective.injOn |>.mpr
      (b.linearIndependent.comp (fun k ↦ (eqv k).val) (Subtype.val_injective.comp eqv.injective))
  have hsum_fin : ∑ k : Fin c.support.card, f k (c (eqv k).val) = 0 := by
    rw [Fintype.sum_equiv eqv _ (fun i : c.support ↦
          ProdIntertwiner.equiv K L₁ L₂ W V (b i.val) (c i.val)) (fun _ ↦ rfl),
        Finset.sum_coe_sort c.support (fun i ↦ ProdIntertwiner.equiv K L₁ L₂ W V (b i) (c i))]
    exact hsum
  have hc0 := linearIndependent_apply_sum_eq_zero hf hsum_fin
  have hcz : c = 0 := Finsupp.ext fun i ↦
    if hi : i ∈ c.support then by simpa using hc0 (eqv.symm ⟨i, hi⟩)
    else Finsupp.notMem_support_iff.mp hi
  exact (ExtTensor.coordRightEquiv (V₁ := W) b).injective (by simpa [c] using hcz)

/-- **Classification of finite-dimensional irreducible `(L₁ × L₂)`-modules**: over an algebraically
closed field `K`, every finite-dimensional irreducible `(L₁ × L₂)`-module `V` is equivalent to
the external tensor product `ExtTensor K V₁ V₂` of finite-dimensional irreducible `L₁`- and
`L₂`-modules in the same universe as `V`. -/
theorem exists_extTensor_equiv_of_isIrreducible {V : Type w}
    [AddCommGroup V] [Module K V] [LieRingModule (L₁ × L₂) V] [LieModule K (L₁ × L₂) V]
    [FiniteDimensional K V] [IsIrreducible K (L₁ × L₂) V] :
    ∃ (V₁ V₂ : Type w)
      (_ : AddCommGroup V₁) (_ : Module K V₁) (_ : LieRingModule L₁ V₁) (_ : LieModule K L₁ V₁)
      (_ : FiniteDimensional K V₁) (_ : IsIrreducible K L₁ V₁)
      (_ : AddCommGroup V₂) (_ : Module K V₂) (_ : LieRingModule L₂ V₂) (_ : LieModule K L₂ V₂)
      (_ : FiniteDimensional K V₂) (_ : IsIrreducible K L₂ V₂),
      Nonempty (ExtTensor K V₁ V₂ ≃ₗ⁅K,L₁ × L₂⁆ V) := by
  have _ : Nontrivial V := nontrivial_of_isIrreducible K (L₁ × L₂) V
  obtain ⟨W, hWirr⟩ := exists_irreducible_lieSubmodule
    (K := K) (L := L₁) (V := Pullback (LieHom.inl K L₁ L₂) V)
  let M : Type w := ProdIntertwiner K L₁ L₂ W V
  let ev : ExtTensor K W M →ₗ⁅K,L₁ × L₂⁆ V := prodEval K L₁ L₂ W V
  have _ : Nontrivial W := nontrivial_of_isIrreducible K L₁ W; obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hev_surj : Function.Surjective ev := (LieModuleHom.range_eq_top _).mp <|
    (IsSimpleOrder.eq_bot_or_eq_top ev.range).resolve_left fun hbot ↦ by
      have hmem : Pullback.equiv (LieHom.inl K L₁ L₂) (W.incl w₀) ∈ ev.range :=
        ⟨extTmul K w₀ ((ProdIntertwiner.equiv K L₁ L₂ W V).symm W.incl),
          by rw [prodEval_extTmul, LinearEquiv.apply_symm_apply]⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact hw₀ (Subtype.ext <|
        (Pullback.equiv (LieHom.inl K L₁ L₂)).injective (by simpa using hmem))
  let e : ExtTensor K W M ≃ₗ⁅K,L₁ × L₂⁆ V :=
    LieModuleEquiv.ofBijective ev ⟨prodEval_injective, hev_surj⟩
  have _ : IsIrreducible K (L₁ × L₂) (ExtTensor K W M) := isIrreducible_of_lieModuleEquiv e
  have hIrrM : IsIrreducible K L₂ M :=
    ExtTensor.isIrreducible_right_of_isIrreducible (K := K) (L₁ := L₁) (L₂ := L₂) (V₁ := W)
  have _ : FiniteDimensional K (ExtTensor K W M) := Module.Finite.equiv e.symm.toLinearEquiv
  have hFinM : FiniteDimensional K M :=
    Module.Finite.of_injective (extTmul K w₀ : M →ₗ[K] ExtTensor K W M)
      ((injective_iff_map_eq_zero _).mpr fun _ hm ↦
        by_contra fun hm0 ↦ ExtTensor.extTmul_ne_zero hw₀ hm0 hm)
  exact ⟨W, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hWirr,
    inferInstance, inferInstance, inferInstance, inferInstance, hFinM, hIrrM, ⟨e⟩⟩

/-- **Irreducibility of an external tensor product**: over an algebraically closed field `K`,
`ExtTensor K V₁ V₂` is irreducible whenever `V₁` and `V₂` are finite-dimensional irreducibles. -/
theorem ExtTensor.isIrreducible {V₁ : Type w₁} {V₂ : Type w₂}
    [AddCommGroup V₁] [Module K V₁] [LieRingModule L₁ V₁] [LieModule K L₁ V₁]
    [FiniteDimensional K V₁] [IsIrreducible K L₁ V₁]
    [AddCommGroup V₂] [Module K V₂] [LieRingModule L₂ V₂] [LieModule K L₂ V₂]
    [FiniteDimensional K V₂] [IsIrreducible K L₂ V₂] :
    IsIrreducible K (L₁ × L₂) (ExtTensor K V₁ V₂) := by
  have _ : Nontrivial V₁ := nontrivial_of_isIrreducible K L₁ V₁
  have _ : Nontrivial V₂ := nontrivial_of_isIrreducible K L₂ V₂
  refine IsIrreducible.mk fun N hN ↦ ?_
  have _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K (L₁ × L₂) _).mpr hN
  obtain ⟨W, hWirr⟩ := exists_irreducible_lieSubmodule
    (K := K) (L := L₁) (V := Pullback (LieHom.inl K L₁ L₂) N)
  have _ : Nontrivial W := nontrivial_of_isIrreducible K L₁ W; obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let b₂ := Module.finBasis K V₂
  let inclN : W →ₗ⁅K,L₁⁆ Pullback (LieHom.inl K L₁ L₂) (ExtTensor K V₁ V₂) :=
    (Pullback.map (LieHom.inl K L₁ L₂) N.incl).comp W.incl
  let π : Fin (Module.finrank K V₂) → (W →ₗ⁅K,L₁⁆ V₁) := fun j ↦
    { toFun := fun w ↦ coordRightEquiv b₂ (Pullback.equiv (LieHom.inl K L₁ L₂) (inclN w)) j
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      map_lie' := fun {x₁ w} ↦ by
        simp only [LieModuleHom.map_lie, Pullback.equiv_lie, LieHom.inl_apply,
          coordRightEquiv_lie_left] }
  have hincl_ne : Pullback.equiv (LieHom.inl K L₁ L₂) (inclN w₀) ≠ 0 := fun h0 ↦
    hw₀ (Subtype.ext ((Pullback.equiv (LieHom.inl K L₁ L₂)).injective (Subtype.ext h0)))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, π j₀ w₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hincl_ne ((coordRightEquiv b₂).injective (Finsupp.ext fun j ↦ by simpa [π] using h j))
  have hπ₀_bij : Function.Bijective (π j₀) := TauCeti.LieModule.bijective_of_ne_zero
    fun h0 ↦ hj₀ (by simpa using LieModuleHom.congr_fun h0 w₀)
  let e₀ : W ≃ₗ⁅K,L₁⁆ V₁ := LieModuleEquiv.ofBijective (π j₀) hπ₀_bij
  choose c hc using fun j ↦
    TauCeti.exists_forall_apply_eq_smul K L₁ V₁ ((π j).comp (e₀.symm : V₁ →ₗ⁅K,L₁⁆ W))
  let v₂₀ : V₂ := ∑ j, c j • b₂ j
  have hrepr : ∀ j, b₂.repr v₂₀ j = c j := fun j ↦ by simp [v₂₀, Finsupp.single_apply]
  have hc₀ : c j₀ = 1 := by
    obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁); have h1 := hc j₀ v₁
    have h2 : ((π j₀).comp (e₀.symm : V₁ →ₗ⁅K,L₁⁆ W)) v₁ = v₁ := by
      change π j₀ (e₀.symm v₁) = v₁
      rw [← LieModuleEquiv.ofBijective_apply (π j₀) hπ₀_bij (e₀.symm v₁)]
      exact e₀.apply_symm_apply v₁
    rw [h2] at h1; exact smul_left_injective K hv₁ (h1.symm.trans (one_smul K v₁).symm)
  have hv₂₀_ne : v₂₀ ≠ 0 := fun h0 ↦
    one_ne_zero (hc₀.symm.trans (by rw [← hrepr j₀, h0, map_zero, zero_apply]))
  have hall_v₁ : ∀ v₁ : V₁, extTmul K v₁ v₂₀ ∈ N := fun v₁ ↦ by
    have ht_eq : Pullback.equiv (LieHom.inl K L₁ L₂) (inclN (e₀.symm v₁)) = extTmul K v₁ v₂₀ := by
      apply (coordRightEquiv b₂).injective; ext j
      rw [show coordRightEquiv b₂ (Pullback.equiv (LieHom.inl K L₁ L₂) (inclN (e₀.symm v₁))) j =
            c j • v₁ from hc j v₁, coordRightEquiv_extTmul, hrepr j]
    exact ht_eq ▸ (Pullback.equiv (LieHom.inl K L₁ L₂) (W.incl (e₀.symm v₁))).property
  let Q : LieSubmodule K L₂ V₂ :=
    { carrier := {v₂ | ∀ v₁ : V₁, extTmul K v₁ v₂ ∈ N}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun ha hb v₁ ↦ by rw [map_add]; exact N.add_mem (ha v₁) (hb v₁)
      smul_mem' := fun r _ ha v₁ ↦ by rw [map_smul]; exact N.smul_mem r (ha v₁)
      lie_mem := fun {x₂ a} ha v₁ ↦ by
        rw [show extTmul K v₁ ⁅x₂, a⁆ = ⁅(((0 : L₁), x₂) : L₁ × L₂), extTmul K v₁ a⁆ by simp]
        exact N.lie_mem (ha v₁) }
  have hQtop : Q = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Q).resolve_left fun hbot ↦ by
    have hv₂₀Q : v₂₀ ∈ Q := hall_v₁; exact hv₂₀_ne ((LieSubmodule.mem_bot _).mp (hbot ▸ hv₂₀Q))
  refine eq_top_iff.mpr fun t _ ↦ ExtTensor.induction_on t N.zero_mem
    (fun v₁ v₂ ↦ (show v₂ ∈ Q from hQtop ▸ LieSubmodule.mem_top v₂) v₁)
    (fun _ _ ha hb ↦ N.add_mem ha hb)

end ProdClassification
end LieModule

/-! ### 4. Iterated external tensor products for `Fin m` -/

namespace LieModule

section IterExtTensorDef

/-- Internal recursive bundle carrying the carrier and `R`-module structure of `IterExtTensor`. -/
@[expose] def iterExtTensorBundle (R : Type u) [CommRing R] :
    {m : ℕ} → (V : Fin m → Type w) → [∀ i, AddCommGroup (V i)] → [∀ i, Module R (V i)] →
      Σ' (T : Type (max u w)) (_ : AddCommGroup T), Module R T
  | 0, _, _, _ => ⟨ULift.{w} R, inferInstance, inferInstance⟩
  | _ + 1, V, _, _ =>
    let rest := iterExtTensorBundle R (fun i ↦ V i.succ)
    let _ : AddCommGroup rest.1 := rest.2.1; let _ : Module R rest.1 := rest.2.2
    ⟨ExtTensor R (V 0) rest.1, inferInstance, inferInstance⟩

/-- The iterated external tensor product of a `Fin m`-indexed family of `R`-modules `V`. -/
@[expose] def IterExtTensor (R : Type u) [CommRing R] {m : ℕ} (V : Fin m → Type w)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] : Type (max u w) :=
  (iterExtTensorBundle R V).1

namespace IterExtTensor

instance instAddCommGroup {R : Type u} [CommRing R] {m : ℕ} (V : Fin m → Type w)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] : AddCommGroup (IterExtTensor R V) :=
  (iterExtTensorBundle R V).2.1

instance instModule {R : Type u} [CommRing R] {m : ℕ} (V : Fin m → Type w)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] : Module R (IterExtTensor R V) :=
  (iterExtTensorBundle R V).2.2

instance instModuleFinite {R : Type u} [CommRing R] :
    ∀ {m : ℕ} (V : Fin m → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
      [∀ i, Module.Finite R (V i)], Module.Finite R (IterExtTensor R V)
  | 0, _, _, _, _ => Module.Finite.equiv (ULift.moduleEquiv (R := R) (M := R)).symm
  | _ + 1, V, _, _, _ =>
    have _ : Module.Finite R (IterExtTensor R (fun i ↦ V i.succ)) :=
      instModuleFinite (fun i ↦ V i.succ)
    inferInstanceAs (Module.Finite R (ExtTensor R (V 0) (IterExtTensor R (fun i ↦ V i.succ))))

/-- Recursive `(∀ i : Fin m, L i)`-Lie module bundle on `IterExtTensor R V`. -/
noncomputable def lieModuleBundle {R : Type u} [CommRing R] :
    ∀ {m : ℕ} (L : Fin m → Type v) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
      (V : Fin m → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
      [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule R (L i) (V i)],
      Σ' (inst : LieRingModule (∀ i, L i) (IterExtTensor R V)),
        @LieModule R (∀ i, L i) (IterExtTensor R V) _ _ _ _ _ inst
  | 0, L, _, _, V, _, _, _, _ =>
    let instLRM : LieRingModule (∀ i : Fin 0, L i) (IterExtTensor R V) :=
      { bracket := fun _ _ ↦ 0, add_lie := fun _ _ _ ↦ (add_zero 0).symm,
        lie_add := fun _ _ _ ↦ (add_zero 0).symm, leibniz_lie := fun _ _ _ ↦ (add_zero 0).symm }
    ⟨instLRM, @LieModule.mk R (∀ i : Fin 0, L i) (IterExtTensor R V) _ _ _ _ _ instLRM
      (fun r _ _ ↦ (smul_zero r).symm) (fun r _ _ ↦ (smul_zero r).symm)⟩
  | m + 1, L, _, _, V, _, _, _, _ =>
    let rest := lieModuleBundle (fun i : Fin m ↦ L i.succ) (fun i : Fin m ↦ V i.succ)
    let _ : LieRingModule (∀ i : Fin m, L i.succ) (IterExtTensor R (fun i : Fin m ↦ V i.succ)) :=
      rest.1
    let _ : LieModule R (∀ i : Fin m, L i.succ) (IterExtTensor R (fun i : Fin m ↦ V i.succ)) :=
      rest.2
    ⟨LieRingModule.compLieHom (ExtTensor R (V 0) (IterExtTensor R (fun i : Fin m ↦ V i.succ)))
        (LieEquiv.piFinSucc R L).toLieHom,
     LieModule.compLieHom (ExtTensor R (V 0) (IterExtTensor R (fun i : Fin m ↦ V i.succ)))
        (LieEquiv.piFinSucc R L).toLieHom⟩

noncomputable instance instLieRingModule {R : Type u} [CommRing R] {m : ℕ} {L : Fin m → Type v}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (V : Fin m → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule R (L i) (V i)] :
    LieRingModule (∀ i, L i) (IterExtTensor R V) := (lieModuleBundle L V).1

instance instLieModule {R : Type u} [CommRing R] {m : ℕ} {L : Fin m → Type v}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (V : Fin m → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule R (L i) (V i)] :
    LieModule R (∀ i, L i) (IterExtTensor R V) := (lieModuleBundle L V).2

/-- For `m = 0`, `IterExtTensor R V` is linearly equivalent to `ULift R`. -/
def equivZero {R : Type u} [CommRing R] (V : Fin 0 → Type w) [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] : IterExtTensor R V ≃ₗ[R] ULift.{w} R := LinearEquiv.refl R (ULift.{w} R)

instance instIsTrivialZero {R : Type u} [CommRing R] {L : Fin 0 → Type v} [∀ i, LieRing (L i)]
    [∀ i, LieAlgebra R (L i)] (V : Fin 0 → Type w) [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule R (L i) (V i)] :
    IsTrivial (∀ i : Fin 0, L i) (IterExtTensor R V) where trivial _ _ := rfl

/-- For `m + 1`, `IterExtTensor R V` identifies with the pullback along `LieEquiv.piFinSucc` of
`ExtTensor R (V 0) (IterExtTensor R (V ∘ Fin.succ))`. -/
def equivSucc {R : Type u} [CommRing R] {m : ℕ} {L : Fin (m + 1) → Type v} [∀ i, LieRing (L i)]
    [∀ i, LieAlgebra R (L i)] (V : Fin (m + 1) → Type w) [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule R (L i) (V i)] :
    IterExtTensor R V ≃ₗ⁅R,∀ i, L i⁆
      Pullback (LieEquiv.piFinSucc R L).toLieHom
        (ExtTensor R (V 0) (IterExtTensor R (fun i ↦ V i.succ))) where
  __ := LinearEquiv.refl R (ExtTensor R (V 0) (IterExtTensor R (fun i ↦ V i.succ)))
  map_lie' := rfl

/-- Pure tensor constructor `(∀ i : Fin m, V i) → IterExtTensor R V`. -/
def pure (R : Type u) [CommRing R] :
    ∀ {m : ℕ} {V : Fin m → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)],
      (∀ i, V i) → IterExtTensor R V
  | 0, _, _, _, _ => ULift.up (1 : R)
  | _ + 1, V, _, _, v => extTmul (V₁ := V 0) (V₂ := IterExtTensor R (fun i ↦ V i.succ)) R
      (v 0) (pure R (fun i ↦ v i.succ))

@[simp, grind =] theorem equivZero_pure {R : Type u} [CommRing R] {V : Fin 0 → Type w}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (v : ∀ i, V i) :
    equivZero V (pure R v) = ULift.up (1 : R) := by rfl

@[simp, grind =] theorem equivSucc_pure {R : Type u} [CommRing R] {m : ℕ} {L : Fin (m + 1) → Type v}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    {V : Fin (m + 1) → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule R (L i) (V i)] (v : ∀ i, V i) :
    Pullback.equiv (LieEquiv.piFinSucc R L).toLieHom (equivSucc (L := L) V (pure R v)) =
      extTmul R (v 0) (pure R (fun i ↦ v i.succ)) := by rfl

/-- Over a field `K`, `finrank K (IterExtTensor K V) = ∏ i, finrank K (V i)`. -/
theorem finrank {K : Type u} [Field K] :
    ∀ {m : ℕ} (V : Fin m → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)],
      Module.finrank K (IterExtTensor K V) = ∏ i : Fin m, Module.finrank K (V i)
  | 0, V, _, _ => by
    rw [(equivZero V).finrank_eq, ULift.moduleEquiv.finrank_eq, Module.finrank_self]; simp
  | _ + 1, V, _, _ => by
    change Module.finrank K (ExtTensor K (V 0) (IterExtTensor K (fun i ↦ V i.succ))) = _
    rw [ExtTensor.finrank, finrank (fun i ↦ V i.succ), Fin.prod_univ_succ]

/-- Over an algebraically closed field `K`, the iterated external tensor product of
finite-dimensional irreducible `L i`-modules is irreducible over `∀ i : Fin m, L i`. -/
theorem isIrreducible {K : Type u} [Field K] [IsAlgClosed K] :
    ∀ {m : ℕ} {L : Fin m → Type v} [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)]
      (V : Fin m → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule K (L i) (V i)]
      [∀ i, FiniteDimensional K (V i)] [∀ i, IsIrreducible K (L i) (V i)],
      IsIrreducible K (∀ i, L i) (IterExtTensor K V)
  | 0, L, _, _, V, _, _, _, _, _, _ => by
    have _ : Nontrivial (IterExtTensor K V) := (equivZero V).symm.injective.nontrivial
    refine IsIrreducible.mk fun N hN ↦ ?_
    have _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K (∀ i, L i) _).mpr hN
    obtain ⟨n, hn⟩ := exists_ne (0 : N)
    have hn0 : (equivZero V (n : IterExtTensor K V)).down ≠ 0 := fun h0 ↦
      hn (Subtype.ext ((equivZero V).injective (ULift.ext h0)))
    refine eq_top_iff.mpr fun t _ ↦ ?_
    let c : K := (equivZero V t).down * ((equivZero V (n : IterExtTensor K V)).down)⁻¹
    have ht : t = c • (n : IterExtTensor K V) := (equivZero V).injective <|
      ULift.ext (by simp [c, mul_assoc, inv_mul_cancel₀ hn0])
    exact ht ▸ N.smul_mem c n.property
  | m + 1, L, _, _, V, _, _, _, _, _, _ => by
    have _ : IsIrreducible K (∀ i : Fin m, L i.succ)
        (IterExtTensor K (fun i : Fin m ↦ V i.succ)) := isIrreducible (fun i : Fin m ↦ V i.succ)
    have _ : IsIrreducible K (L 0 × (∀ i : Fin m, L i.succ))
        (ExtTensor K (V 0) (IterExtTensor K (fun i : Fin m ↦ V i.succ))) := ExtTensor.isIrreducible
    have _ : IsIrreducible K (∀ i, L i) (Pullback (LieEquiv.piFinSucc K L).toLieHom
          (ExtTensor K (V 0) (IterExtTensor K (fun i : Fin m ↦ V i.succ)))) :=
      Pullback.isIrreducible_of_surjective _ (LieEquiv.piFinSucc K L).surjective
    exact isIrreducible_of_lieModuleEquiv (equivSucc (L := L) V)

end IterExtTensor

/-- **Classification of finite-dimensional irreducible modules over a finite product of Lie
algebras**: over an algebraically closed field `K`, for any `m : ℕ` and any family
`L : Fin m → Type v` of Lie `K`-algebras, every finite-dimensional irreducible
`(∀ i : Fin m, L i)`-module `V` is equivalent to `IterExtTensor K F` for a family of
finite-dimensional irreducible `L i`-modules `F i`. -/
theorem exists_iterExtTensor_equiv_of_isIrreducible {K : Type u} [Field K] [IsAlgClosed K] :
    ∀ {m : ℕ} {L : Fin m → Type v} [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)]
      {V : Type w} [AddCommGroup V] [Module K V]
      [LieRingModule (∀ i, L i) V] [LieModule K (∀ i, L i) V]
      [FiniteDimensional K V] [IsIrreducible K (∀ i, L i) V],
      ∃ (F : Fin m → Type w)
        (_ : ∀ i, AddCommGroup (F i)) (_ : ∀ i, Module K (F i))
        (_ : ∀ i, LieRingModule (L i) (F i)) (_ : ∀ i, LieModule K (L i) (F i))
        (_ : ∀ i, FiniteDimensional K (F i)) (_ : ∀ i, IsIrreducible K (L i) (F i)),
        Nonempty (IterExtTensor K F ≃ₗ⁅K,∀ i, L i⁆ V)
  | 0, L, _, _, V, _, _, _, _, _, _ => by
    have _ : IsTrivial (∀ i : Fin 0, L i) V := ⟨fun x _ ↦ by rw [Subsingleton.elim x 0, zero_lie]⟩
    have hdim : Module.finrank K V = 1 :=
      finrank_eq_one_of_isIrreducible_of_isTrivial (L := ∀ i : Fin 0, L i)
    have _ : Nontrivial V := nontrivial_of_isIrreducible K (∀ i, L i) V
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hspan := (finrank_eq_one_iff_of_ne_zero' v₀ hv₀).mp hdim
    let F0 : Fin 0 → Type w := Fin.elim0
    let eLin : ULift.{w} K ≃ₗ[K] V := LinearEquiv.ofBijective
      { toFun := fun c ↦ c.down • v₀, map_add' := fun a b ↦ add_smul a.down b.down v₀
        map_smul' := fun r a ↦ mul_smul r a.down v₀ }
      ⟨fun _ _ h ↦ ULift.ext (smul_left_injective K hv₀ h),
       fun v ↦ let ⟨c, hc⟩ := hspan v; ⟨ULift.up c, hc⟩⟩
    let iAdd0 : ∀ i, AddCommGroup (F0 i) := fun i ↦ Fin.elim0 i
    let iMod0 : ∀ i, Module K (F0 i) := fun i ↦ Fin.elim0 i
    let iLRM0 : ∀ i, LieRingModule (L i) (F0 i) := fun i ↦ Fin.elim0 i
    let iLM0 : ∀ i, LieModule K (L i) (F0 i) := fun i ↦ Fin.elim0 i
    let e : IterExtTensor K F0 ≃ₗ⁅K,∀ i : Fin 0, L i⁆ V :=
      { __ := (IterExtTensor.equivZero (R := K) F0).trans eLin
        map_lie' := fun {x _} ↦ by
          rw [Subsingleton.elim x 0, zero_lie, zero_lie]
          exact map_zero ((IterExtTensor.equivZero (R := K) F0).trans eLin) }
    exact ⟨F0, iAdd0, iMod0, iLRM0, iLM0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ⟨e⟩⟩
  | m + 1, L, _, _, V, _, _, _, _, _, _ => by
    let eL := LieEquiv.piFinSucc K L
    have _ : IsIrreducible K (L 0 × (∀ i : Fin m, L i.succ)) (Pullback eL.symm.toLieHom V) :=
      Pullback.isIrreducible_of_surjective _ eL.symm.surjective
    obtain ⟨V₀, Vtail, iAdd₀, iMod₀, iLRM₀, iLM₀, iFin₀, iIrr₀, _, _, _, _, _, _, ⟨e₁⟩⟩ :=
      exists_extTensor_equiv_of_isIrreducible
        (K := K) (L₁ := L 0) (L₂ := ∀ i : Fin m, L i.succ) (V := Pullback eL.symm.toLieHom V)
    obtain ⟨W, iAddW, iModW, iLRMW, iLMW, iFinW, iIrrW, ⟨e₂⟩⟩ :=
      exists_iterExtTensor_equiv_of_isIrreducible (K := K) (L := fun i : Fin m ↦ L i.succ)
        (V := Vtail)
    let F : Fin (m + 1) → Type w := Fin.cases V₀ W
    let iAdd : ∀ i, AddCommGroup (F i) :=
      Fin.cases (motive := fun i ↦ AddCommGroup (F i)) iAdd₀ iAddW
    let iMod : ∀ i, Module K (F i) := Fin.cases (motive := fun i ↦ Module K (F i)) iMod₀ iModW
    let iLRM : ∀ i, LieRingModule (L i) (F i) :=
      Fin.cases (motive := fun i ↦ LieRingModule (L i) (F i)) iLRM₀ iLRMW
    let iLM : ∀ i, LieModule K (L i) (F i) :=
      Fin.cases (motive := fun i ↦ LieModule K (L i) (F i)) iLM₀ iLMW
    let eExt : ExtTensor K (F 0) (IterExtTensor K (fun i : Fin m ↦ F i.succ))
        ≃ₗ⁅K,L 0 × (∀ i : Fin m, L i.succ)⁆ Pullback eL.symm.toLieHom V :=
      (ExtTensor.congr (LieModuleEquiv.refl : V₀ ≃ₗ⁅K,L 0⁆ V₀) e₂).trans e₁
    let eFull : IterExtTensor K F ≃ₗ⁅K,∀ i, L i⁆ V := (IterExtTensor.equivSucc (L := L) F).trans <|
      (Pullback.congr eL.toLieHom eExt).trans (Pullback.equivOfLieEquiv eL.symm)
    exact ⟨F, iAdd, iMod, iLRM, iLM,
      Fin.cases (motive := fun i ↦ FiniteDimensional K (F i)) iFin₀ iFinW,
      Fin.cases (motive := fun i ↦ IsIrreducible K (L i) (F i)) iIrr₀ iIrrW, ⟨eFull⟩⟩

end IterExtTensorDef

section AtMostOneNontrivial

variable {K : Type u} {m : ℕ} {L : Fin m → Type v} {V : Type w}
variable [Field K] [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)]
variable [AddCommGroup V] [Module K V] [LieRingModule (∀ i, L i) V]

/-- **Trichotomy for an irreducible module over a finite product of Lie algebras**: either all
factors act trivially (`finrank K V = 1`), or a unique factor `k` acts nontrivially (and `V` is
irreducible over `L k`), or at least two distinct factors `i ≠ j` act nontrivially. -/
theorem isIrreducible_pi_trichotomy [IsIrreducible K (∀ i, L i) V] :
    (IsTrivial (∀ i, L i) V ∧ Module.finrank K V = 1) ∨
      (∃! k : Fin m, ¬ IsTrivial (L k) (Pullback (LieHom.single K L k) V) ∧
        (∀ j : Fin m, j ≠ k → IsTrivial (L j) (Pullback (LieHom.single K L j) V)) ∧
        IsIrreducible K (L k) (Pullback (LieHom.single K L k) V)) ∨
      (∃ i j : Fin m, i ≠ j ∧ ¬ IsTrivial (L i) (Pullback (LieHom.single K L i) V) ∧
        ¬ IsTrivial (L j) (Pullback (LieHom.single K L j) V)) := by
  by_cases htwo : ∃ i j : Fin m, i ≠ j ∧ ¬ IsTrivial (L i) (Pullback (LieHom.single K L i) V) ∧
      ¬ IsTrivial (L j) (Pullback (LieHom.single K L j) V)
  · exact Or.inr (Or.inr htwo)
  · push Not at htwo
    by_cases hall : ∀ i : Fin m, IsTrivial (L i) (Pullback (LieHom.single K L i) V)
    · left
      have htriv : IsTrivial (∀ i, L i) V := ⟨fun x v ↦ by
        have hx : x = ∑ i : Fin m, Pi.single i (x i) := by ext j; simp [Finset.sum_apply]
        rw [hx, sum_lie]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        simpa only [LieHom.single_apply] using
          (Pullback.isTrivial_iff (LieHom.single K L i)).mp (hall i) (x i) v⟩
      exact ⟨htriv, finrank_eq_one_of_isIrreducible_of_isTrivial (L := ∀ i, L i)⟩
    · right; left; push Not at hall; obtain ⟨k, hk⟩ := hall
      have hother : ∀ j : Fin m, j ≠ k → IsTrivial (L j) (Pullback (LieHom.single K L j) V) :=
        fun j hjk ↦ by_contra fun hj ↦ hk (htwo j k hjk hj)
      have hkirr : IsIrreducible K (L k) (Pullback (LieHom.single K L k) V) := by
        have _ : Nontrivial V := nontrivial_of_isIrreducible K (∀ i, L i) V
        refine IsIrreducible.mk fun P hP ↦ ?_
        let Q : LieSubmodule K (∀ i, L i) V :=
          { P.toSubmodule.map (Pullback.equiv (LieHom.single K L k)).toLinearMap with
            lie_mem := by
              rintro x _ ⟨p, hp, rfl⟩
              have hx : x = ∑ i : Fin m, Pi.single i (x i) := by ext j; simp [Finset.sum_apply]
              have hact : ⁅x, Pullback.equiv (LieHom.single K L k) p⁆ =
                  ⁅Pi.single k (x k), Pullback.equiv (LieHom.single K L k) p⁆ := by
                conv_lhs => rw [hx]
                rw [sum_lie]; refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
                  (fun hk' ↦ absurd (Finset.mem_univ k) hk')
                simpa only [LieHom.single_apply] using
                  (Pullback.isTrivial_iff (LieHom.single K L j)).mp (hother j hjk) (x j) _
              change ⁅x, Pullback.equiv (LieHom.single K L k) p⁆ ∈
                P.toSubmodule.map (Pullback.equiv (LieHom.single K L k)).toLinearMap
              rw [hact]
              exact ⟨⁅x k, p⁆, P.lie_mem hp, by simp [Pullback.equiv_lie, LieHom.single_apply]⟩ }
        have hmem (v : Pullback (LieHom.single K L k) V) :
            v ∈ P ↔ Pullback.equiv (LieHom.single K L k) v ∈ Q :=
          ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨_, hw, hEq⟩ ↦ (Pullback.equiv _).injective hEq ▸ hw⟩
        rcases IsSimpleOrder.eq_bot_or_eq_top Q with hQ | hQ
        · exact absurd ((LieSubmodule.eq_bot_iff P).mpr fun v hv ↦ (Pullback.equiv _).injective <|
            by have h0 : Pullback.equiv (LieHom.single K L k) v = 0 :=
                 (LieSubmodule.mem_bot (R := K) (L := ∀ i, L i) (M := V) _).mp
                   (hQ ▸ (hmem v).mp hv)
               simpa using h0) hP
        · exact eq_top_iff.mpr fun v _ ↦ (hmem v).mpr (hQ ▸ LieSubmodule.mem_top _)
      exact ⟨k, ⟨hk, hother, hkirr⟩, fun k' hk' ↦ by_contra fun hne ↦ hk (htwo k' k hne hk'.1)⟩

/-- **Dichotomy for an irreducible module over a finite product of Lie algebras when at most one
factor acts nontrivially**: either all factors act trivially and `finrank K V = 1`, or there is a
unique factor `k : Fin m` acting nontrivially and `V` is irreducible as an `L k`-module. -/
theorem isTrivial_or_existsUnique_isIrreducible_pi [IsIrreducible K (∀ i, L i) V]
    (h : ∀ i j : Fin m, ¬ IsTrivial (L i) (Pullback (LieHom.single K L i) V) →
      ¬ IsTrivial (L j) (Pullback (LieHom.single K L j) V) → i = j) :
    (IsTrivial (∀ i, L i) V ∧ Module.finrank K V = 1) ∨
      ∃! k : Fin m, ¬ IsTrivial (L k) (Pullback (LieHom.single K L k) V) ∧
        (∀ j : Fin m, j ≠ k → IsTrivial (L j) (Pullback (LieHom.single K L j) V)) ∧
        IsIrreducible K (L k) (Pullback (LieHom.single K L k) V) := by
  rcases isIrreducible_pi_trichotomy (K := K) (L := L) (V := V) with h1 | h2 | ⟨i, j, hij, hi, hj⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd (h i j hi hj) hij

end AtMostOneNontrivial
end LieModule
