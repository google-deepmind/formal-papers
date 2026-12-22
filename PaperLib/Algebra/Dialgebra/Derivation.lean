module

public import PaperLib.Algebra.Dialgebra.Diderivation
public import PaperLib.Algebra.Dialgebra.Perm
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor Product Dialgebras, Derivation Lifts, and Coordinate Decompositions

Reusable theory of the Kolesnikov--Pozhidaev (KP) tensor product dialgebra
`Dialgebra.TensorDialgebra R P A` on `P ⊗[R] A` for a left perm algebra `P` and an associative
algebra `A` over a commutative ring `R`, functorial dialgebra morphisms, tensor lifts of
derivations and left derivations, left-unit identities, basis coordinate decompositions of
derivations and diderivations, and uniform operator-level finiteness.

## Main declarations

- `Dialgebra.TensorDialgebra`, `Dialgebra.TensorDialgebra.ofTensor`,
  `Dialgebra.TensorDialgebra.tmul`, `Dialgebra.TensorDialgebra.ofTensor_tmul`,
  `Dialgebra.TensorDialgebra.symm_ofTensor_tmul`, `Dialgebra.TensorDialgebra.zero_tmul`,
  `Dialgebra.TensorDialgebra.tmul_zero`, `Dialgebra.TensorDialgebra.add_tmul`,
  `Dialgebra.TensorDialgebra.tmul_add`, `Dialgebra.TensorDialgebra.neg_tmul`,
  `Dialgebra.TensorDialgebra.tmul_neg`, `Dialgebra.TensorDialgebra.smul_tmul`,
  `Dialgebra.TensorDialgebra.tmul_smul`, `Dialgebra.TensorDialgebra.induction_on`,
  `Dialgebra.TensorDialgebra.ext`, `Dialgebra.TensorDialgebra.ext_bilin`,
  `Dialgebra.TensorDialgebra.lift`, `Dialgebra.TensorDialgebra.lift_tmul`,
  `Dialgebra.TensorDialgebra.map`, `Dialgebra.TensorDialgebra.map_tmul`,
  `Dialgebra.TensorDialgebra.basis`, `Dialgebra.TensorDialgebra.basis_apply`,
  `Dialgebra.TensorDialgebra.basis_repr_tmul`: the tensor carrier `P ⊗[R] A` with pure-tensor
  API, universal lifting, functorial maps, and product bases.
- `Dialgebra.TensorDialgebra.instDialgebraRing`,
  `Dialgebra.TensorDialgebra.instDiassociativeRing`,
  `Dialgebra.TensorDialgebra.instDialgebraModule`, `Dialgebra.TensorDialgebra.tmul_vdash_tmul`,
  `Dialgebra.TensorDialgebra.tmul_dashv_tmul`, `Dialgebra.TensorDialgebra.map_vdash`,
  `Dialgebra.TensorDialgebra.map_dashv`: the KP dialgebra structure
  `(p ⊗ a) ⊢ (q ⊗ b) = (p * q) ⊗ (a * b)` and `(p ⊗ a) ⊣ (q ⊗ b) = (q * p) ⊗ (a * b)` and
  functoriality.
- `Dialgebra.TensorDialgebra.mapMulLeftDeriv`, `Dialgebra.TensorDialgebra.mapMulLeftDeriv_tmul`,
  `Dialgebra.TensorDialgebra.mapLeftMulRightDeriv`,
  `Dialgebra.TensorDialgebra.mapLeftMulRightDeriv_tmul`,
  `Dialgebra.TensorDialgebra.mapMulRightDideriv`,
  `Dialgebra.TensorDialgebra.mapMulRightDideriv_tmul`,
  `Dialgebra.TensorDialgebra.mapLeftDerivMulRight`,
  `Dialgebra.TensorDialgebra.mapLeftDerivMulRight_tmul`: tensor lifts `L_q ⊗ D` (dialgebra
  derivations), `d ⊗ R_u` (endomorphisms), `R_q ⊗ D` (diderivations), and `δ ⊗ R_u`
  (endomorphisms).
- `Dialgebra.TensorDialgebra.tmul_eq_tmul_vdash_tmul`,
  `Dialgebra.TensorDialgebra.derivation_apply_tmul`,
  `Dialgebra.TensorDialgebra.diderivation_apply_tmul`, `Dialgebra.TensorDialgebra.coordRight`,
  `Dialgebra.TensorDialgebra.coordRight_tmul`,
  `Dialgebra.TensorDialgebra.coordRight_support_finite`,
  `Dialgebra.TensorDialgebra.finsum_tmul_coordRight`,
  `Dialgebra.TensorDialgebra.coordRight_finsum_tmul`, `Dialgebra.TensorDialgebra.coordLeft`,
  `Dialgebra.TensorDialgebra.coordLeft_tmul`, `Dialgebra.TensorDialgebra.coordLeft_support_finite`,
  `Dialgebra.TensorDialgebra.finsum_tmul_coordLeft`,
  `Dialgebra.TensorDialgebra.coordLeft_finsum_tmul`: left-unit product factorization, Leibniz
  expansions, and basis coordinate extraction maps.
- `Dialgebra.TensorDialgebra.permDerivCoord`,
  `Dialgebra.TensorDialgebra.permDerivCoord_support_finite`,
  `Dialgebra.TensorDialgebra.finsum_tmul_permDerivCoord`,
  `Dialgebra.TensorDialgebra.permDerivCoord_mem`, `Dialgebra.TensorDialgebra.permLeftDerivCoord`,
  `Dialgebra.TensorDialgebra.permLeftDerivCoord_support_finite`,
  `Dialgebra.TensorDialgebra.finsum_tmul_permLeftDerivCoord`,
  `Dialgebra.TensorDialgebra.permLeftDerivCoord_mem`, `Dialgebra.TensorDialgebra.algDiderivCoord`,
  `Dialgebra.TensorDialgebra.algDiderivCoord_support_finite`,
  `Dialgebra.TensorDialgebra.finsum_tmul_algDiderivCoord`,
  `Dialgebra.TensorDialgebra.algDiderivCoord_mem`, `Dialgebra.TensorDialgebra.algDerivCoord`,
  `Dialgebra.TensorDialgebra.algDerivCoord_support_finite`,
  `Dialgebra.TensorDialgebra.finsum_tmul_algDerivCoord`,
  `Dialgebra.TensorDialgebra.algDerivCoord_mem_of_coord_mul_leftUnit`,
  `Dialgebra.TensorDialgebra.diderivation_tmul_eq_finsum`,
  `Dialgebra.TensorDialgebra.exists_finset_eq_zero_of_finite_basis`,
  `Dialgebra.TensorDialgebra.exists_finset_eq_zero_of_module_finite`,
  `Dialgebra.TensorDialgebra.hasFiniteSupport_coordRight_of_finite`,
  `Dialgebra.TensorDialgebra.hasFiniteSupport_coordRight_of_module_finite`,
  `Dialgebra.TensorDialgebra.hasFiniteSupport_permDerivCoord_of_finite`,
  `Dialgebra.TensorDialgebra.hasFiniteSupport_permDerivCoord_of_module_finite`,
  `Dialgebra.TensorDialgebra.hasFiniteSupport_permLeftDerivCoord_of_finite`,
  `Dialgebra.TensorDialgebra.hasFiniteSupport_permLeftDerivCoord_of_module_finite`,
  `Dialgebra.TensorDialgebra.exists_finset_algDiderivCoord_eq_zero`,
  `Dialgebra.TensorDialgebra.diderivation_eq_finsum_of_module_finite`: coordinate derivation and
  left-derivation theorems, diderivation basis decomposition, and uniform finite-support upgrades.

## References

* José Gregorio Rodríguez-Nieto, Olga Patricia Salazar-Díaz, Andrés Sarrazola-Alzate, Raúl
  Velásquez, *On Derivations of Tensor Products of Perm Algebras and Associative Algebras*,
  arXiv:2510.23613 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace Dialgebra

open PermAlgebra

/-! ### 1. The KP Tensor Dialgebra `Dialgebra.TensorDialgebra R P A` -/

/-- The Kolesnikov--Pozhidaev tensor product dialgebra carrier `P ⊗[R] A`, equipping the tensor
product of a left perm algebra `P` and an associative algebra `A` with
`(p ⊗ a) ⊢ (q ⊗ b) = (p * q) ⊗ (a * b)` and `(p ⊗ a) ⊣ (q ⊗ b) = (q * p) ⊗ (a * b)`. -/
def TensorDialgebra (R P A : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup A] [Module R A] : Type _ :=
  P ⊗[R] A

namespace TensorDialgebra

noncomputable section

section Linear

variable {R P A : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup A] [Module R A]

/-- Additive commutative group structure on `TensorDialgebra R P A` inherited from `P ⊗[R] A`. -/
instance instAddCommGroup : AddCommGroup (TensorDialgebra R P A) :=
  inferInstanceAs (AddCommGroup (P ⊗[R] A))

/-- `R`-module structure on `TensorDialgebra R P A` inherited from `P ⊗[R] A`. -/
instance instModule : Module R (TensorDialgebra R P A) :=
  inferInstanceAs (Module R (P ⊗[R] A))

/-- Canonical `Inhabited` instance on `TensorDialgebra R P A`. -/
instance instInhabited : Inhabited (TensorDialgebra R P A) :=
  ⟨0⟩

/-- Canonical `R`-linear equivalence `(P ⊗[R] A) ≃ₗ[R] TensorDialgebra R P A`. -/
def ofTensor : (P ⊗[R] A) ≃ₗ[R] TensorDialgebra R P A :=
  LinearEquiv.refl R (P ⊗[R] A)

/-- Pure tensor `p ⊗ a` in `TensorDialgebra R P A`. -/
def tmul (p : P) (a : A) : TensorDialgebra R P A :=
  ofTensor (p ⊗ₜ[R] a)

/-- Definitional formula for `TensorDialgebra.tmul`. -/
theorem tmul_def (p : P) (a : A) : tmul (R := R) p a = ofTensor (p ⊗ₜ[R] a) :=
  rfl

/-- Applying `ofTensor` to a pure tensor `p ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem ofTensor_tmul (p : P) (a : A) :
    ofTensor (p ⊗ₜ[R] a) = tmul p a :=
  rfl

/-- Applying `ofTensor.symm` to `TensorDialgebra.tmul p a`. -/
@[simp, grind =]
theorem symm_ofTensor_tmul (p : P) (a : A) :
    ofTensor.symm (tmul (R := R) p a) = p ⊗ₜ[R] a :=
  rfl

/-- Left zero absorption for `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem zero_tmul (a : A) : tmul (R := R) (0 : P) a = (0 : TensorDialgebra R P A) :=
  congrArg ofTensor (TensorProduct.zero_tmul (R := R) (M := P) a)

/-- Right zero absorption for `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem tmul_zero (p : P) : tmul (R := R) p (0 : A) = (0 : TensorDialgebra R P A) :=
  congrArg ofTensor (TensorProduct.tmul_zero A p)

/-- Left additivity of `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem add_tmul (p₁ p₂ : P) (a : A) :
    tmul (R := R) (p₁ + p₂) a = tmul p₁ a + tmul p₂ a :=
  congrArg ofTensor (TensorProduct.add_tmul p₁ p₂ a)

/-- Right additivity of `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem tmul_add (p : P) (a₁ a₂ : A) :
    tmul (R := R) p (a₁ + a₂) = tmul p a₁ + tmul p a₂ :=
  congrArg ofTensor (TensorProduct.tmul_add p a₁ a₂)

/-- Left negation compatibility of `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem neg_tmul (p : P) (a : A) :
    tmul (R := R) (-p) a = -tmul p a :=
  congrArg ofTensor (TensorProduct.neg_tmul (R := R) p a)

/-- Right negation compatibility of `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem tmul_neg (p : P) (a : A) :
    tmul (R := R) p (-a) = -tmul p a :=
  congrArg ofTensor (TensorProduct.tmul_neg p a)

/-- Left scalar linearity of `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem smul_tmul (r : R) (p : P) (a : A) :
    tmul (R := R) (r • p) a = r • tmul p a :=
  rfl

/-- Right scalar linearity of `TensorDialgebra.tmul`. -/
@[simp, grind =]
theorem tmul_smul (r : R) (p : P) (a : A) :
    tmul (R := R) p (r • a) = r • tmul p a :=
  congrArg ofTensor (TensorProduct.tmul_smul r p a)

/-- Induction principle on `TensorDialgebra R P A` via pure tensors `tmul p a` and sums. -/
@[elab_as_elim, induction_eliminator]
protected theorem induction_on {motive : TensorDialgebra R P A → Prop} (z : TensorDialgebra R P A)
    (tmul : ∀ p a, motive (TensorDialgebra.tmul p a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn (motive := fun w ↦ motive (ofTensor w)) (ofTensor.symm z)
    (fun p a ↦ tmul p a)
    (fun x y hx hy ↦ add (ofTensor x) (ofTensor y) hx hy)

/-- `R`-linear maps out of `TensorDialgebra R P A` are determined by pure tensors. -/
theorem ext {Q : Type*} [AddCommMonoid Q] [Module R Q]
    {f g : TensorDialgebra R P A →ₗ[R] Q} (h : ∀ p a, f (tmul p a) = g (tmul p a)) : f = g :=
  LinearMap.ext fun z ↦ by
    induction z using TensorDialgebra.induction_on with
    | tmul p a => exact h p a
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `R`-bilinear maps on `TensorDialgebra R P A` are determined by pairs of pure tensors. -/
theorem ext_bilin {Q : Type*} [AddCommMonoid Q] [Module R Q]
    {f g : TensorDialgebra R P A →ₗ[R] TensorDialgebra R P A →ₗ[R] Q}
    (h : ∀ p₁ a₁ p₂ a₂, f (tmul p₁ a₁) (tmul p₂ a₂) = g (tmul p₁ a₁) (tmul p₂ a₂)) :
    f = g :=
  ext fun p₁ a₁ ↦ ext fun p₂ a₂ ↦ h p₁ a₁ p₂ a₂

/-- Universal lifting of an `R`-bilinear map `P →ₗ[R] A →ₗ[R] Q` to
`TensorDialgebra R P A →ₗ[R] Q`. -/
def lift {Q : Type*} [AddCommMonoid Q] [Module R Q] (f : P →ₗ[R] A →ₗ[R] Q) :
    TensorDialgebra R P A →ₗ[R] Q :=
  TensorProduct.lift f ∘ₗ ofTensor.symm.toLinearMap

/-- Evaluation of `TensorDialgebra.lift` on pure tensors. -/
@[simp, grind =]
theorem lift_tmul {Q : Type*} [AddCommMonoid Q] [Module R Q] (f : P →ₗ[R] A →ₗ[R] Q)
    (p : P) (a : A) : lift f (tmul p a) = f p a :=
  rfl

/-- Functorial tensor map of `R`-linear maps on `TensorDialgebra`. -/
def map {P' A' : Type*} [AddCommGroup P'] [Module R P'] [AddCommGroup A'] [Module R A']
    (f : P →ₗ[R] P') (g : A →ₗ[R] A') : TensorDialgebra R P A →ₗ[R] TensorDialgebra R P' A' :=
  ofTensor.toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ ofTensor.symm.toLinearMap

/-- Evaluation of `TensorDialgebra.map` on pure tensors. -/
@[simp, grind =]
theorem map_tmul {P' A' : Type*} [AddCommGroup P'] [Module R P'] [AddCommGroup A'] [Module R A']
    (f : P →ₗ[R] P') (g : A →ₗ[R] A') (p : P) (a : A) :
    map f g (tmul p a) = tmul (f p) (g a) :=
  rfl

/-- Product `R`-basis `(i, k) ↦ tmul (b i) (c k)` on `TensorDialgebra R P A` from bases of `P`
and `A`. -/
def basis {ι κ : Type*} (b : Module.Basis ι R P) (c : Module.Basis κ R A) :
    Module.Basis (ι × κ) R (TensorDialgebra R P A) :=
  (b.tensorProduct c).map ofTensor

/-- Evaluation of `TensorDialgebra.basis` at `(i, k)`. -/
@[simp, grind =]
theorem basis_apply {ι κ : Type*} (b : Module.Basis ι R P) (c : Module.Basis κ R A)
    (i : ι) (k : κ) :
    basis b c (i, k) = tmul (b i) (c k) := by
  simp [basis]

/-- Coordinate representation of a pure tensor in `TensorDialgebra.basis`. -/
@[simp, grind =]
theorem basis_repr_tmul {ι κ : Type*} (b : Module.Basis ι R P) (c : Module.Basis κ R A)
    (p : P) (a : A) (i : ι) (k : κ) :
    (basis b c).repr (tmul p a) (i, k) = c.repr a k • b.repr p i := by
  simp [basis]

private lemma eq_of_tmul₃
    {f g : TensorDialgebra R P A → TensorDialgebra R P A → TensorDialgebra R P A →
      TensorDialgebra R P A}
    (hf₁ : ∀ x₁ x₂ y z, f (x₁ + x₂) y z = f x₁ y z + f x₂ y z)
    (hf₂ : ∀ x y₁ y₂ z, f x (y₁ + y₂) z = f x y₁ z + f x y₂ z)
    (hf₃ : ∀ x y z₁ z₂, f x y (z₁ + z₂) = f x y z₁ + f x y z₂)
    (hg₁ : ∀ x₁ x₂ y z, g (x₁ + x₂) y z = g x₁ y z + g x₂ y z)
    (hg₂ : ∀ x y₁ y₂ z, g x (y₁ + y₂) z = g x y₁ z + g x y₂ z)
    (hg₃ : ∀ x y z₁ z₂, g x y (z₁ + z₂) = g x y z₁ + g x y z₂)
    (h : ∀ p₁ a₁ p₂ a₂ p₃ a₃,
      f (tmul p₁ a₁) (tmul p₂ a₂) (tmul p₃ a₃) =
        g (tmul p₁ a₁) (tmul p₂ a₂) (tmul p₃ a₃))
    (x y z : TensorDialgebra R P A) : f x y z = g x y z := by
  induction x using TensorDialgebra.induction_on with
  | tmul p₁ a₁ =>
    induction y using TensorDialgebra.induction_on with
    | tmul p₂ a₂ =>
      induction z using TensorDialgebra.induction_on with
      | tmul p₃ a₃ => exact h p₁ a₁ p₂ a₂ p₃ a₃
      | add z₁ z₂ hz₁ hz₂ => rw [hf₃, hg₃, hz₁, hz₂]
    | add y₁ y₂ hy₁ hy₂ => rw [hf₂, hg₂, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => rw [hf₁, hg₁, hx₁, hx₂]

private lemma comp_left_right_eq_of_tmul₃
    (op₁ op₂ op₃ op₄ : TensorDialgebra R P A →ₗ[R] TensorDialgebra R P A →ₗ[R]
      TensorDialgebra R P A)
    (h : ∀ p₁ a₁ p₂ a₂ p₃ a₃,
      op₁ (op₂ (tmul p₁ a₁) (tmul p₂ a₂)) (tmul p₃ a₃) =
        op₃ (tmul p₁ a₁) (op₄ (tmul p₂ a₂) (tmul p₃ a₃)))
    (x y z : TensorDialgebra R P A) : op₁ (op₂ x y) z = op₃ x (op₄ y z) := by
  refine eq_of_tmul₃ (f := fun x y z ↦ op₁ (op₂ x y) z) (g := fun x y z ↦ op₃ x (op₄ y z))
    ?_ ?_ ?_ ?_ ?_ ?_ h x y z <;>
    intros <;> simp only [map_add, LinearMap.add_apply]

private lemma comp_right_eq_of_tmul₃
    (op₁ op₂ op₃ op₄ : TensorDialgebra R P A →ₗ[R] TensorDialgebra R P A →ₗ[R]
      TensorDialgebra R P A)
    (h : ∀ p₁ a₁ p₂ a₂ p₃ a₃,
      op₁ (tmul p₁ a₁) (op₂ (tmul p₂ a₂) (tmul p₃ a₃)) =
        op₃ (tmul p₁ a₁) (op₄ (tmul p₂ a₂) (tmul p₃ a₃)))
    (x y z : TensorDialgebra R P A) : op₁ x (op₂ y z) = op₃ x (op₄ y z) := by
  refine eq_of_tmul₃ (f := fun x y z ↦ op₁ x (op₂ y z)) (g := fun x y z ↦ op₃ x (op₄ y z))
    ?_ ?_ ?_ ?_ ?_ ?_ h x y z <;>
    intros <;> simp only [map_add, LinearMap.add_apply]

private lemma comp_left_eq_of_tmul₃
    (op₁ op₂ op₃ op₄ : TensorDialgebra R P A →ₗ[R] TensorDialgebra R P A →ₗ[R]
      TensorDialgebra R P A)
    (h : ∀ p₁ a₁ p₂ a₂ p₃ a₃,
      op₁ (op₂ (tmul p₁ a₁) (tmul p₂ a₂)) (tmul p₃ a₃) =
        op₃ (op₄ (tmul p₁ a₁) (tmul p₂ a₂)) (tmul p₃ a₃))
    (x y z : TensorDialgebra R P A) : op₁ (op₂ x y) z = op₃ (op₄ x y) z := by
  refine eq_of_tmul₃ (f := fun x y z ↦ op₁ (op₂ x y) z) (g := fun x y z ↦ op₃ (op₄ x y) z)
    ?_ ?_ ?_ ?_ ?_ ?_ h x y z <;>
    intros <;> simp only [map_add, LinearMap.add_apply]

private lemma induction_on₂ {motive : TensorDialgebra R P A → TensorDialgebra R P A → Prop}
    (x y : TensorDialgebra R P A)
    (h_tmul : ∀ p₁ a₁ p₂ a₂, motive (tmul p₁ a₁) (tmul p₂ a₂))
    (h_add_right : ∀ x y₁ y₂, motive x y₁ → motive x y₂ → motive x (y₁ + y₂))
    (h_add_left : ∀ x₁ x₂ y, motive x₁ y → motive x₂ y → motive (x₁ + x₂) y) : motive x y := by
  induction x using TensorDialgebra.induction_on with
  | tmul p₁ a₁ =>
    induction y using TensorDialgebra.induction_on with
    | tmul p₂ a₂ => exact h_tmul p₁ a₁ p₂ a₂
    | add y₁ y₂ hy₁ hy₂ => exact h_add_right _ _ _ hy₁ hy₂
  | add x₁ x₂ hx₁ hx₂ => exact h_add_left _ _ _ hx₁ hx₂

private lemma map_preserves_bilin {P' A' : Type*}
    [AddCommGroup P'] [Module R P'] [AddCommGroup A'] [Module R A']
    (f : P →ₗ[R] P') (g : A →ₗ[R] A')
    (op : TensorDialgebra R P A →ₗ[R] TensorDialgebra R P A →ₗ[R] TensorDialgebra R P A)
    (op' : TensorDialgebra R P' A' →ₗ[R] TensorDialgebra R P' A' →ₗ[R] TensorDialgebra R P' A')
    (h_tmul : ∀ p₁ a₁ p₂ a₂,
      map f g (op (tmul p₁ a₁) (tmul p₂ a₂)) = op' (tmul (f p₁) (g a₁)) (tmul (f p₂) (g a₂)))
    (x y : TensorDialgebra R P A) :
    map f g (op x y) = op' (map f g x) (map f g y) := by
  have hcomp :
      (LinearMap.llcomp R (TensorDialgebra R P A) (TensorDialgebra R P A)
        (TensorDialgebra R P' A') (map f g)).comp op =
      ((op'.comp (map f g)).compl₂ (map f g)) := by
    refine ext_bilin (Q := TensorDialgebra R P' A') fun p₁ a₁ p₂ a₂ ↦ ?_
    simpa only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
      map_tmul] using h_tmul p₁ a₁ p₂ a₂
  simpa only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply] using
    congrArg (fun M ↦ M x y) hcomp

end Linear

section DialgebraStructure

variable {R P A : Type*} [CommRing R]
  [NonUnitalNonAssocRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- KP dialgebra ring structure on `TensorDialgebra R P A` with operations
`(p ⊗ a) ⊢ (q ⊗ b) = (p * q) ⊗ (a * b)` and `(p ⊗ a) ⊣ (q ⊗ b) = (q * p) ⊗ (a * b)`. -/
instance instDialgebraRing : DialgebraRing (TensorDialgebra R P A) where
  toAddCommGroup := instAddCommGroup
  vdash x y :=
    lift (LinearMap.mk₂ R
      (fun p a ↦ map (LinearMap.mulLeft R p) (LinearMap.mulLeft R a))
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [smul_mul_assoc])
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [smul_mul_assoc])) x y
  dashv x y :=
    lift (LinearMap.mk₂ R
      (fun p a ↦ map (LinearMap.mulRight R p) (LinearMap.mulLeft R a))
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [mul_smul_comm])
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ ext fun _ _ ↦ by simp [smul_mul_assoc])) x y
  add_vdash x y z := by simp only [map_add, LinearMap.add_apply]
  vdash_add x y z := by simp only [map_add]
  add_dashv x y z := by simp only [map_add, LinearMap.add_apply]
  dashv_add x y z := by simp only [map_add]

/-- Evaluation of `DialgebraRing.vdash` on pure tensors in `TensorDialgebra R P A`. -/
@[simp, grind =]
theorem tmul_vdash_tmul (p₁ p₂ : P) (a₁ a₂ : A) :
    DialgebraRing.vdash (tmul (R := R) p₁ a₁) (tmul p₂ a₂) = tmul (p₁ * p₂) (a₁ * a₂) :=
  rfl

/-- Evaluation of `DialgebraRing.dashv` on pure tensors in `TensorDialgebra R P A`. -/
@[simp, grind =]
theorem tmul_dashv_tmul (p₁ p₂ : P) (a₁ a₂ : A) :
    DialgebraRing.dashv (tmul (R := R) p₁ a₁) (tmul p₂ a₂) = tmul (p₂ * p₁) (a₁ * a₂) :=
  rfl

/-- `DialgebraModule R` structure on `TensorDialgebra R P A`. -/
instance instDialgebraModule : DialgebraModule R (TensorDialgebra R P A) where
  toModule := instModule
  smul_vdash r x y := by simp only [DialgebraRing.vdash, map_smul, LinearMap.smul_apply]
  vdash_smul r x y := by simp only [DialgebraRing.vdash, map_smul]
  smul_dashv r x y := by simp only [DialgebraRing.dashv, map_smul, LinearMap.smul_apply]
  dashv_smul r x y := by simp only [DialgebraRing.dashv, map_smul]

/-- `TensorDialgebra.map f g` preserves `DialgebraRing.vdash` whenever `f` and `g` preserve
multiplication. -/
theorem map_vdash {P' A' : Type*}
    [NonUnitalNonAssocRing P'] [Module R P'] [IsScalarTower R P' P'] [SMulCommClass R P' P']
    [NonUnitalNonAssocRing A'] [Module R A'] [IsScalarTower R A' A'] [SMulCommClass R A' A']
    (f : P →ₗ[R] P') (hf : ∀ p q : P, f (p * q) = f p * f q)
    (g : A →ₗ[R] A') (hg : ∀ a b : A, g (a * b) = g a * g b)
    (x y : TensorDialgebra R P A) :
    map f g (DialgebraRing.vdash x y) = DialgebraRing.vdash (map f g x) (map f g y) :=
  map_preserves_bilin f g (DialgebraModule.vdashLeft R) (DialgebraModule.vdashLeft R)
    (fun p₁ a₁ p₂ a₂ ↦ by
      simp only [DialgebraModule.vdashLeft_apply, tmul_vdash_tmul, map_tmul, hf, hg])
    x y

/-- `TensorDialgebra.map f g` preserves `DialgebraRing.dashv` whenever `f` and `g` preserve
multiplication. -/
theorem map_dashv {P' A' : Type*}
    [NonUnitalNonAssocRing P'] [Module R P'] [IsScalarTower R P' P'] [SMulCommClass R P' P']
    [NonUnitalNonAssocRing A'] [Module R A'] [IsScalarTower R A' A'] [SMulCommClass R A' A']
    (f : P →ₗ[R] P') (hf : ∀ p q : P, f (p * q) = f p * f q)
    (g : A →ₗ[R] A') (hg : ∀ a b : A, g (a * b) = g a * g b)
    (x y : TensorDialgebra R P A) :
    map f g (DialgebraRing.dashv x y) = DialgebraRing.dashv (map f g x) (map f g y) :=
  map_preserves_bilin f g (DialgebraModule.dashvLeft R) (DialgebraModule.dashvLeft R)
    (fun p₁ a₁ p₂ a₂ ↦ by
      simp only [DialgebraModule.dashvLeft_apply, tmul_dashv_tmul, map_tmul, hf, hg])
    x y

end DialgebraStructure

section Diassociative

variable {R P A : Type*} [CommRing R]
  [NonUnitalRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] [IsLeftPerm P]
  [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- KP diassociative ring structure on `TensorDialgebra R P A` for an associative left perm
algebra `P` and an associative non-unital ring `A`. -/
instance instDiassociativeRing : DiassociativeRing (TensorDialgebra R P A) where
  dashv_assoc x y z := by
    refine comp_left_right_eq_of_tmul₃ (DialgebraModule.dashvLeft R)
      (DialgebraModule.dashvLeft R) (DialgebraModule.dashvLeft R)
      (DialgebraModule.dashvLeft R) (fun p₁ a₁ p₂ a₂ p₃ a₃ ↦ ?_) x y z
    simp only [DialgebraModule.dashvLeft_apply, tmul_dashv_tmul, mul_assoc]
  dashv_dashv_eq_dashv_vdash' x y z := by
    refine comp_right_eq_of_tmul₃ (DialgebraModule.dashvLeft R) (DialgebraModule.dashvLeft R)
      (DialgebraModule.dashvLeft R) (DialgebraModule.vdashLeft R)
      (fun p₁ a₁ p₂ a₂ p₃ a₃ ↦ ?_) x y z
    simp only [DialgebraModule.dashvLeft_apply, DialgebraModule.vdashLeft_apply,
      tmul_dashv_tmul, tmul_vdash_tmul, mul_left_perm]
  vdash_dashv x y z := by
    refine comp_left_right_eq_of_tmul₃ (DialgebraModule.dashvLeft R)
      (DialgebraModule.vdashLeft R) (DialgebraModule.vdashLeft R)
      (DialgebraModule.dashvLeft R) (fun p₁ a₁ p₂ a₂ p₃ a₃ ↦ ?_) x y z
    simp only [DialgebraModule.dashvLeft_apply, DialgebraModule.vdashLeft_apply,
      tmul_vdash_tmul, tmul_dashv_tmul, IsLeftPerm.mul_left_comm, mul_assoc]
  vdash_vdash_eq_dashv_vdash' x y z := by
    refine comp_left_eq_of_tmul₃ (DialgebraModule.vdashLeft R) (DialgebraModule.vdashLeft R)
      (DialgebraModule.vdashLeft R) (DialgebraModule.dashvLeft R)
      (fun p₁ a₁ p₂ a₂ p₃ a₃ ↦ ?_) x y z
    simp only [DialgebraModule.vdashLeft_apply, DialgebraModule.dashvLeft_apply,
      tmul_vdash_tmul, tmul_dashv_tmul, mul_left_perm]
  vdash_assoc x y z := by
    refine comp_left_right_eq_of_tmul₃ (DialgebraModule.vdashLeft R)
      (DialgebraModule.vdashLeft R) (DialgebraModule.vdashLeft R)
      (DialgebraModule.vdashLeft R) (fun p₁ a₁ p₂ a₂ p₃ a₃ ↦ ?_) x y z
    simp only [DialgebraModule.vdashLeft_apply, tmul_vdash_tmul, mul_assoc]

end Diassociative

/-! ### 2. Tensor Lifts of Derivations, Left Derivations, and Multiplication Operators -/

section TensorLifts

section DialgebraLifts

section MemTmul

variable {R P A : Type*} [CommRing R]
  [NonUnitalNonAssocRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

private lemma mem_derivationLieAlgebra_iff_tmul {d : Module.End R (TensorDialgebra R P A)} :
    d ∈ Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A) ↔
      (∀ p₁ a₁ p₂ a₂,
        d (tmul (p₁ * p₂) (a₁ * a₂)) =
          DialgebraRing.vdash (d (tmul p₁ a₁)) (tmul p₂ a₂) +
            DialgebraRing.vdash (tmul p₁ a₁) (d (tmul p₂ a₂))) ∧
      (∀ p₁ a₁ p₂ a₂,
        d (tmul (p₂ * p₁) (a₁ * a₂)) =
          DialgebraRing.dashv (d (tmul p₁ a₁)) (tmul p₂ a₂) +
            DialgebraRing.dashv (tmul p₁ a₁) (d (tmul p₂ a₂))) := by
  rw [Dialgebra.mem_derivationLieAlgebra]
  refine ⟨fun ⟨hv, hd⟩ ↦ ⟨fun p₁ a₁ p₂ a₂ ↦ ?_, fun p₁ a₁ p₂ a₂ ↦ ?_⟩, ?_⟩
  · simpa only [tmul_vdash_tmul] using hv (tmul p₁ a₁) (tmul p₂ a₂)
  · simpa only [tmul_dashv_tmul] using hd (tmul p₁ a₁) (tmul p₂ a₂)
  · rintro ⟨hv, hd⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · refine induction_on₂ (motive := fun x y ↦ d (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y)) x y
        (fun p₁ a₁ p₂ a₂ ↦ by simpa only [tmul_vdash_tmul] using hv p₁ a₁ p₂ a₂)
        (fun _ _ _ hy₁ hy₂ ↦ by simp only [DialgebraRing.vdash_add, map_add, hy₁, hy₂]; abel)
        (fun _ _ _ hx₁ hx₂ ↦ by simp only [DialgebraRing.add_vdash, map_add, hx₁, hx₂]; abel)
    · refine induction_on₂ (motive := fun x y ↦ d (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y)) x y
        (fun p₁ a₁ p₂ a₂ ↦ by simpa only [tmul_dashv_tmul] using hd p₁ a₁ p₂ a₂)
        (fun _ _ _ hy₁ hy₂ ↦ by simp only [DialgebraRing.dashv_add, map_add, hy₁, hy₂]; abel)
        (fun _ _ _ hx₁ hx₂ ↦ by simp only [DialgebraRing.add_dashv, map_add, hx₁, hx₂]; abel)

private lemma mem_diderivationSubmodule_iff_tmul {δ : Module.End R (TensorDialgebra R P A)} :
    δ ∈ Dialgebra.diderivationSubmodule R (TensorDialgebra R P A) ↔
      ∀ p₁ a₁ p₂ a₂,
        δ (tmul (p₁ * p₂) (a₁ * a₂)) = δ (tmul (p₂ * p₁) (a₁ * a₂)) ∧
        δ (tmul (p₁ * p₂) (a₁ * a₂)) =
          DialgebraRing.dashv (δ (tmul p₁ a₁)) (tmul p₂ a₂) +
            DialgebraRing.vdash (tmul p₁ a₁) (δ (tmul p₂ a₂)) := by
  rw [Dialgebra.mem_diderivationSubmodule]
  refine ⟨fun h p₁ a₁ p₂ a₂ ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [tmul_vdash_tmul, tmul_dashv_tmul] using h (tmul p₁ a₁) (tmul p₂ a₂)
  · refine induction_on₂ (motive := fun x y ↦
        δ (DialgebraRing.vdash x y) = δ (DialgebraRing.dashv x y) ∧
        δ (DialgebraRing.vdash x y) =
          DialgebraRing.dashv (δ x) y + DialgebraRing.vdash x (δ y)) x y
      (fun p₁ a₁ p₂ a₂ ↦ by simpa only [tmul_vdash_tmul, tmul_dashv_tmul] using h p₁ a₁ p₂ a₂)
      (fun _ _ _ hy₁ hy₂ ↦ ⟨(by simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add,
          map_add, hy₁.1, hy₂.1]),
        (by simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add, map_add, hy₁.2, hy₂.2]
            abel)⟩)
      (fun _ _ _ hx₁ hx₂ ↦ ⟨(by simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv,
          map_add, hx₁.1, hx₂.1]),
        (by simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv, map_add, hx₁.2, hx₂.2]
            abel)⟩)

end MemTmul

section MulDerivLifts

variable {R P A : Type*} [CommRing R]
  [NonUnitalRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] [IsLeftPerm P]
  [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- For any `q : P` and any associative derivation `D` of `A`, `L_q ⊗ D` belongs to
`Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)`. -/
theorem mapMulLeftDeriv_mem (q : P) (D : TauCeti.derivationLieAlgebra R A) :
    map (LinearMap.mulLeft R q) (D : Module.End R A) ∈
      Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A) := by
  rw [mem_derivationLieAlgebra_iff_tmul]
  refine ⟨fun p₁ a₁ p₂ a₂ ↦ ?_, fun p₁ a₁ p₂ a₂ ↦ ?_⟩
  · simp only [map_tmul, LinearMap.mulLeft_apply, TauCeti.derivationLieAlgebra.leibniz,
      tmul_add, tmul_vdash_tmul, mul_assoc, IsLeftPerm.mul_left_comm q p₁ p₂]
  · simp only [map_tmul, LinearMap.mulLeft_apply, TauCeti.derivationLieAlgebra.leibniz,
      tmul_add, tmul_dashv_tmul, mul_assoc, IsLeftPerm.mul_left_comm q p₂ p₁]

/-- Tensor lift `L_q ⊗ D` of left multiplication by `q : P` and a derivation `D` of `A` as a
dialgebra derivation of `TensorDialgebra R P A`. -/
def mapMulLeftDeriv (q : P) (D : TauCeti.derivationLieAlgebra R A) :
    Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A) :=
  ⟨map (LinearMap.mulLeft R q) (D : Module.End R A), mapMulLeftDeriv_mem q D⟩

/-- Evaluation of `TensorDialgebra.mapMulLeftDeriv` on pure tensors. -/
@[simp, grind =]
theorem mapMulLeftDeriv_tmul (q : P) (D : TauCeti.derivationLieAlgebra R A) (p : P) (a : A) :
    (mapMulLeftDeriv q D : Module.End R (TensorDialgebra R P A)) (tmul p a) =
      tmul (q * p) ((D : Module.End R A) a) :=
  rfl

/-- For any `q : P` and any associative derivation `D` of `A`, `R_q ⊗ D` belongs to
`Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)`. -/
theorem mapMulRightDideriv_mem (q : P) (D : TauCeti.derivationLieAlgebra R A) :
    map (LinearMap.mulRight R q) (D : Module.End R A) ∈
      Dialgebra.diderivationSubmodule R (TensorDialgebra R P A) := by
  rw [mem_diderivationSubmodule_iff_tmul]
  intro p₁ a₁ p₂ a₂
  refine ⟨?_, ?_⟩
  · simp only [map_tmul, LinearMap.mulRight_apply, mul_left_perm p₁ p₂ q]
  · simp only [map_tmul, LinearMap.mulRight_apply, TauCeti.derivationLieAlgebra.leibniz,
      tmul_add, tmul_dashv_tmul, tmul_vdash_tmul]
    congr 1
    · rw [mul_left_perm p₁ p₂ q, mul_assoc]
    · rw [mul_assoc]

/-- Tensor lift `R_q ⊗ D` of right multiplication by `q : P` and a derivation `D` of `A` as a
dialgebra diderivation of `TensorDialgebra R P A`. -/
def mapMulRightDideriv (q : P) (D : TauCeti.derivationLieAlgebra R A) :
    Dialgebra.diderivationSubmodule R (TensorDialgebra R P A) :=
  ⟨map (LinearMap.mulRight R q) (D : Module.End R A), mapMulRightDideriv_mem q D⟩

/-- Evaluation of `TensorDialgebra.mapMulRightDideriv` on pure tensors. -/
@[simp, grind =]
theorem mapMulRightDideriv_tmul (q : P) (D : TauCeti.derivationLieAlgebra R A) (p : P) (a : A) :
    (mapMulRightDideriv q D : Module.End R (TensorDialgebra R P A)) (tmul p a) =
      tmul (p * q) ((D : Module.End R A) a) :=
  rfl

end MulDerivLifts

end DialgebraLifts

section EndLifts

/-- Tensor lift `d ⊗ R_u` of a derivation `d` of `P` and right multiplication by `u : A` as an
`R`-linear endomorphism of `TensorDialgebra R P A`. -/
def mapLeftMulRightDeriv {R P A : Type*} [CommRing R]
    [NonUnitalNonAssocRing P] [Module R P] [SMulCommClass R P P] [IsScalarTower R P P]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    (d : TauCeti.derivationLieAlgebra R P) (u : A) : Module.End R (TensorDialgebra R P A) :=
  map (d : Module.End R P) (LinearMap.mulRight R u)

/-- Evaluation of `TensorDialgebra.mapLeftMulRightDeriv` on pure tensors. -/
@[simp, grind =]
theorem mapLeftMulRightDeriv_tmul {R P A : Type*} [CommRing R]
    [NonUnitalNonAssocRing P] [Module R P] [SMulCommClass R P P] [IsScalarTower R P P]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    (d : TauCeti.derivationLieAlgebra R P) (u : A) (p : P) (a : A) :
    mapLeftMulRightDeriv d u (tmul p a) = tmul ((d : Module.End R P) p) (a * u) :=
  rfl

/-- Tensor lift `δ ⊗ R_u` of a left derivation `δ` of `P` and right multiplication by `u : A` as
an `R`-linear endomorphism of `TensorDialgebra R P A`. -/
def mapLeftDerivMulRight {R P A : Type*} [CommRing R]
    [NonUnitalNonAssocRing P] [Module R P] [SMulCommClass R P P]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    (δ : leftDerivationSubmodule R P) (u : A) : Module.End R (TensorDialgebra R P A) :=
  map (δ : Module.End R P) (LinearMap.mulRight R u)

/-- Evaluation of `TensorDialgebra.mapLeftDerivMulRight` on pure tensors. -/
@[simp, grind =]
theorem mapLeftDerivMulRight_tmul {R P A : Type*} [CommRing R]
    [NonUnitalNonAssocRing P] [Module R P] [SMulCommClass R P P]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    (δ : leftDerivationSubmodule R P) (u : A) (p : P) (a : A) :
    mapLeftDerivMulRight δ u (tmul p a) = tmul ((δ : Module.End R P) p) (a * u) :=
  rfl

end EndLifts

end TensorLifts

/-! ### 3. General Left-Unit Identities and Basis Coordinate Decompositions -/

section Coordinates

variable {R P A : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup A] [Module R A]

/-- Coordinate extraction map `TensorDialgebra R P A →ₗ[R] P` along the `k`-th basis vector of a
basis `u` of `A`, sending `tmul p a ↦ u.repr a k • p`. -/
def coordRight {I : Type*} (u : Module.Basis I R A) (k : I) :
    TensorDialgebra R P A →ₗ[R] P :=
  lift (((LinearMap.lsmul R P).comp (u.coord k)).flip)

/-- Evaluation of `TensorDialgebra.coordRight` on pure tensors. -/
@[simp, grind =]
theorem coordRight_tmul {I : Type*} (u : Module.Basis I R A) (k : I) (p : P) (a : A) :
    coordRight u k (tmul (R := R) p a) = u.repr a k • p :=
  rfl

private lemma hasFiniteSupport_add {α M : Type*} [AddZeroClass M] {f g : α → M}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g) :
    Function.HasFiniteSupport (fun a ↦ f a + g a) :=
  (hf.union hg).subset (Function.support_add f g)

private lemma hasFiniteSupport_comp {α M N : Type*} [Zero M] [Zero N] {f : α → M}
    (hf : Function.HasFiniteSupport f) (g : M → N) (hg : g 0 = 0) :
    Function.HasFiniteSupport (fun a ↦ g (f a)) :=
  hf.subset fun _ ha h ↦ ha (by simp only [Function.mem_support, ne_eq] at *; simp [h, hg])

private lemma hasFiniteSupport_tmul_left {I : Type*} (u : Module.Basis I R A) {f : I → P}
    (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport (fun k ↦ tmul (R := R) (f k) (u k)) :=
  hf.subset fun _ hk ↦ by
    simp only [Function.mem_support, ne_eq] at hk ⊢
    exact fun h ↦ hk (by rw [h, zero_tmul])

/-- For every `z : TensorDialgebra R P A`, `k ↦ coordRight u k z` has finite support. -/
theorem coordRight_support_finite {I : Type*} (u : Module.Basis I R A)
    (z : TensorDialgebra R P A) :
    Function.HasFiniteSupport (fun k ↦ coordRight u k z) := by
  induction z using TensorDialgebra.induction_on with
  | tmul p a =>
    refine (u.repr a).hasFiniteSupport.subset fun k hk ↦ ?_
    simp only [Function.mem_support, ne_eq, coordRight_tmul] at hk ⊢
    exact fun h ↦ hk (by rw [h, zero_smul])
  | add x y hx hy =>
    simpa only [map_add] using hasFiniteSupport_add hx hy

/-- Reconstruction of `z : TensorDialgebra R P A` from its right basis coordinates
`coordRight u k z`. -/
theorem finsum_tmul_coordRight {I : Type*} (u : Module.Basis I R A)
    (z : TensorDialgebra R P A) :
    ∑ᶠ k, tmul (coordRight u k z) (u k) = z := by
  induction z using TensorDialgebra.induction_on with
  | tmul p a =>
    let tmulLeft : A →+ TensorDialgebra R P A :=
      (ofTensor.toLinearMap ∘ₗ TensorProduct.mk R P A p).toAddMonoidHom
    have ha_supp : Function.HasFiniteSupport (fun k ↦ u.repr a k • u k) :=
      (u.repr a).hasFiniteSupport.subset fun k hk ↦ by
        simp only [Function.mem_support, ne_eq] at hk ⊢
        exact fun h ↦ hk (by rw [h, zero_smul])
    have ha_sum : ∑ᶠ k, u.repr a k • u k = a := by
      rw [finsum_eq_sum_of_support_subset _ (s := (u.repr a).support) fun k hk ↦ by
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finsupp.mem_support_iff] at hk ⊢
        exact fun h ↦ hk (by rw [h, zero_smul])]
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using u.linearCombination_repr a
    have hmap := tmulLeft.map_finsum ha_supp
    simpa only [tmulLeft, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, ofTensor_tmul, tmul_smul, smul_tmul,
      coordRight_tmul, ha_sum] using hmap.symm
  | add x y hx hy =>
    have hx_supp := hasFiniteSupport_tmul_left u (coordRight_support_finite u x)
    have hy_supp := hasFiniteSupport_tmul_left u (coordRight_support_finite u y)
    simp only [map_add, add_tmul, finsum_add_distrib hx_supp hy_supp, hx, hy]

/-- Recovering coefficients from a finite `finsum` expanded along a right basis `u`. -/
theorem coordRight_finsum_tmul {I : Type*} (u : Module.Basis I R A) {f : I → P}
    (hf : Function.HasFiniteSupport f) (k : I) :
    coordRight u k (∑ᶠ i, tmul (f i) (u i)) = f k := by
  classical
  have hsupp := hasFiniteSupport_tmul_left u hf
  change (coordRight u k).toAddMonoidHom (∑ᶠ i, tmul (f i) (u i)) = f k
  rw [(coordRight u k).toAddMonoidHom.map_finsum hsupp]
  refine (finsum_eq_single _ k fun i hi ↦ ?_).trans ?_
  · simp only [LinearMap.toAddMonoidHom_coe, coordRight_tmul, u.repr_self,
      Finsupp.single_eq_of_ne hi.symm, zero_smul]
  · simp only [LinearMap.toAddMonoidHom_coe, coordRight_tmul, u.repr_self,
      Finsupp.single_eq_same, one_smul]

/-- Coordinate extraction map `TensorDialgebra R P A →ₗ[R] A` along the `j`-th basis vector of a
basis `b` of `P`, sending `tmul p a ↦ b.repr p j • a`. -/
def coordLeft {J : Type*} (b : Module.Basis J R P) (j : J) :
    TensorDialgebra R P A →ₗ[R] A :=
  lift ((LinearMap.lsmul R A).comp (b.coord j))

/-- Evaluation of `TensorDialgebra.coordLeft` on pure tensors. -/
@[simp, grind =]
theorem coordLeft_tmul {J : Type*} (b : Module.Basis J R P) (j : J) (p : P) (a : A) :
    coordLeft b j (tmul (R := R) p a) = b.repr p j • a :=
  rfl

private lemma hasFiniteSupport_tmul_right {J : Type*} (b : Module.Basis J R P) {g : J → A}
    (hg : Function.HasFiniteSupport g) :
    Function.HasFiniteSupport (fun j ↦ tmul (R := R) (b j) (g j)) :=
  hg.subset fun _ hj ↦ by
    simp only [Function.mem_support, ne_eq] at hj ⊢
    exact fun h ↦ hj (by rw [h, tmul_zero])

/-- For every `z : TensorDialgebra R P A`, `j ↦ coordLeft b j z` has finite support. -/
theorem coordLeft_support_finite {J : Type*} (b : Module.Basis J R P)
    (z : TensorDialgebra R P A) :
    Function.HasFiniteSupport (fun j ↦ coordLeft b j z) := by
  induction z using TensorDialgebra.induction_on with
  | tmul p a =>
    refine (b.repr p).hasFiniteSupport.subset fun j hj ↦ ?_
    simp only [Function.mem_support, ne_eq, coordLeft_tmul] at hj ⊢
    exact fun h ↦ hj (by rw [h, zero_smul])
  | add x y hx hy =>
    simpa only [map_add] using hasFiniteSupport_add hx hy

/-- Reconstruction of `z : TensorDialgebra R P A` from its left basis coordinates
`coordLeft b j z`. -/
theorem finsum_tmul_coordLeft {J : Type*} (b : Module.Basis J R P)
    (z : TensorDialgebra R P A) :
    ∑ᶠ j, tmul (b j) (coordLeft b j z) = z := by
  induction z using TensorDialgebra.induction_on with
  | tmul p a =>
    let tmulRight : P →+ TensorDialgebra R P A :=
      (ofTensor.toLinearMap ∘ₗ (TensorProduct.mk R P A).flip a).toAddMonoidHom
    have hp_supp : Function.HasFiniteSupport (fun j ↦ b.repr p j • b j) :=
      (b.repr p).hasFiniteSupport.subset fun j hj ↦ by
        simp only [Function.mem_support, ne_eq] at hj ⊢
        exact fun h ↦ hj (by rw [h, zero_smul])
    have hp_sum : ∑ᶠ j, b.repr p j • b j = p := by
      rw [finsum_eq_sum_of_support_subset _ (s := (b.repr p).support) fun j hj ↦ by
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finsupp.mem_support_iff] at hj ⊢
        exact fun h ↦ hj (by rw [h, zero_smul])]
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr p
    have hmap := tmulRight.map_finsum hp_supp
    simpa only [tmulRight, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, ofTensor_tmul,
      smul_tmul, tmul_smul, coordLeft_tmul, hp_sum] using hmap.symm
  | add x y hx hy =>
    have hx_supp := hasFiniteSupport_tmul_right b (coordLeft_support_finite b x)
    have hy_supp := hasFiniteSupport_tmul_right b (coordLeft_support_finite b y)
    simp only [map_add, tmul_add, finsum_add_distrib hx_supp hy_supp, hx, hy]

/-- Recovering coefficients from a finite `finsum` expanded along a left basis `b`. -/
theorem coordLeft_finsum_tmul {J : Type*} (b : Module.Basis J R P) {g : J → A}
    (hg : Function.HasFiniteSupport g) (j : J) :
    coordLeft b j (∑ᶠ i, tmul (b i) (g i)) = g j := by
  classical
  have hsupp := hasFiniteSupport_tmul_right b hg
  change (coordLeft b j).toAddMonoidHom (∑ᶠ i, tmul (b i) (g i)) = g j
  rw [(coordLeft b j).toAddMonoidHom.map_finsum hsupp]
  refine (finsum_eq_single _ j fun i hi ↦ ?_).trans ?_
  · simp only [LinearMap.toAddMonoidHom_coe, coordLeft_tmul, b.repr_self,
      Finsupp.single_eq_of_ne hi.symm, zero_smul]
  · simp only [LinearMap.toAddMonoidHom_coe, coordLeft_tmul, b.repr_self,
      Finsupp.single_eq_same, one_smul]

end Coordinates

section LeftUnitIdentities

section GeneralLeftUnit

variable {R P A : Type*} [CommRing R]
  [NonUnitalNonAssocRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [Ring A] [Algebra R A]

/-- Factorization of a pure tensor via a left unit `e : P`: `p ⊗ a = (e ⊗ a) ⊢ (p ⊗ 1)`. -/
theorem tmul_eq_tmul_vdash_tmul {e : P} (he : ∀ q : P, e * q = q) (p : P) (a : A) :
    tmul (R := R) p a = DialgebraRing.vdash (tmul e a) (tmul p (1 : A)) := by
  rw [tmul_vdash_tmul, he p, mul_one]

/-- Fundamental Leibniz expansion of a dialgebra derivation on a pure tensor using a left unit
`e : P`. -/
theorem derivation_apply_tmul {e : P} (he : ∀ q : P, e * q = q)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (p : P) (a : A) :
    (d : Module.End R (TensorDialgebra R P A)) (tmul p a) =
      DialgebraRing.vdash ((d : Module.End R (TensorDialgebra R P A)) (tmul e a))
        (tmul p (1 : A)) +
      DialgebraRing.vdash (tmul e a)
        ((d : Module.End R (TensorDialgebra R P A)) (tmul p (1 : A))) := by
  conv_lhs => rw [tmul_eq_tmul_vdash_tmul he p a]
  exact Dialgebra.derivationLieAlgebra.vdash_leibniz d (tmul e a) (tmul p (1 : A))

/-- Fundamental mixed Leibniz expansion of a dialgebra diderivation on a pure tensor using a left
unit `e : P`. -/
theorem diderivation_apply_tmul {e : P} (he : ∀ q : P, e * q = q)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (p : P) (a : A) :
    (δ : Module.End R (TensorDialgebra R P A)) (tmul p a) =
      DialgebraRing.dashv ((δ : Module.End R (TensorDialgebra R P A)) (tmul e a))
        (tmul p (1 : A)) +
      DialgebraRing.vdash (tmul e a)
        ((δ : Module.End R (TensorDialgebra R P A)) (tmul p (1 : A))) := by
  conv_lhs => rw [tmul_eq_tmul_vdash_tmul he p a]
  exact Dialgebra.diderivationSubmodule.apply_vdash δ (tmul e a) (tmul p (1 : A))

private lemma vdash_right_finsum {ι : Type*} (z : TensorDialgebra R P A)
    {f : ι → TensorDialgebra R P A} (hf : Function.HasFiniteSupport f) :
    DialgebraRing.vdash (∑ᶠ i, f i) z = ∑ᶠ i, DialgebraRing.vdash (f i) z :=
  (DialgebraModule.vdashRight R z).toAddMonoidHom.map_finsum hf

private lemma vdash_left_finsum {ι : Type*} (z : TensorDialgebra R P A)
    {f : ι → TensorDialgebra R P A} (hf : Function.HasFiniteSupport f) :
    DialgebraRing.vdash z (∑ᶠ i, f i) = ∑ᶠ i, DialgebraRing.vdash z (f i) :=
  (DialgebraModule.vdashLeft R z).toAddMonoidHom.map_finsum hf

private lemma dashv_right_finsum {ι : Type*} (z : TensorDialgebra R P A)
    {f : ι → TensorDialgebra R P A} (hf : Function.HasFiniteSupport f) :
    DialgebraRing.dashv (∑ᶠ i, f i) z = ∑ᶠ i, DialgebraRing.dashv (f i) z :=
  (DialgebraModule.dashvRight R z).toAddMonoidHom.map_finsum hf

/-- Right-basis coordinate map `p ↦ coordRight u k (d (tmul p 1))` of a dialgebra derivation `d`
on `TensorDialgebra R P A`. -/
def permDerivCoord {I : Type*} (u : Module.Basis I R A)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (k : I) : P →ₗ[R] P :=
  coordRight u k ∘ₗ (d : Module.End R (TensorDialgebra R P A)) ∘ₗ
    (ofTensor.toLinearMap ∘ₗ (TensorProduct.mk R P A).flip (1 : A))

/-- Pointwise evaluation of `TensorDialgebra.permDerivCoord`. -/
@[simp, grind =]
theorem permDerivCoord_apply {I : Type*} (u : Module.Basis I R A)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (k : I) (p : P) :
    permDerivCoord u d k p =
      coordRight u k ((d : Module.End R (TensorDialgebra R P A)) (tmul p (1 : A))) :=
  rfl

/-- For every `p : P`, `k ↦ permDerivCoord u d k p` has finite support. -/
theorem permDerivCoord_support_finite {I : Type*} (u : Module.Basis I R A)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (p : P) :
    Function.HasFiniteSupport (fun k ↦ permDerivCoord u d k p) :=
  coordRight_support_finite u _

/-- Reconstruction of `d (tmul p 1)` in terms of `permDerivCoord u d k`. -/
theorem finsum_tmul_permDerivCoord {I : Type*} (u : Module.Basis I R A)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (p : P) :
    (d : Module.End R (TensorDialgebra R P A)) (tmul p (1 : A)) =
      ∑ᶠ k, tmul (permDerivCoord u d k p) (u k) :=
  (finsum_tmul_coordRight u _).symm

/-- Every coordinate map `permDerivCoord u d k` is a derivation of `P`. -/
theorem permDerivCoord_mem {I : Type*} (u : Module.Basis I R A)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (k : I) :
    permDerivCoord u d k ∈ TauCeti.derivationLieAlgebra R P := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro p q
  have hpq : tmul (R := R) (p * q) (1 : A) =
      DialgebraRing.vdash (tmul p (1 : A)) (tmul q (1 : A)) := by
    simp
  have hp_supp := hasFiniteSupport_tmul_left u (permDerivCoord_support_finite u d p)
  have hq_supp := hasFiniteSupport_tmul_left u (permDerivCoord_support_finite u d q)
  have hleft_supp : Function.HasFiniteSupport
      (fun i ↦ tmul (R := R) (permDerivCoord u d i p * q) (u i)) :=
    hasFiniteSupport_tmul_left u
      (hasFiniteSupport_comp (permDerivCoord_support_finite u d p) (· * q) (zero_mul q))
  have hright_supp : Function.HasFiniteSupport
      (fun i ↦ tmul (R := R) (p * permDerivCoord u d i q) (u i)) :=
    hasFiniteSupport_tmul_left u
      (hasFiniteSupport_comp (permDerivCoord_support_finite u d q) (p * ·) (mul_zero p))
  have hsum_supp : Function.HasFiniteSupport
      (fun i ↦ permDerivCoord u d i p * q + p * permDerivCoord u d i q) :=
    hasFiniteSupport_add
      (hasFiniteSupport_comp (permDerivCoord_support_finite u d p) (· * q) (zero_mul q))
      (hasFiniteSupport_comp (permDerivCoord_support_finite u d q) (p * ·) (mul_zero p))
  have hd_eq : (d : Module.End R (TensorDialgebra R P A)) (tmul (p * q) (1 : A)) =
      ∑ᶠ i, tmul (permDerivCoord u d i p * q + p * permDerivCoord u d i q) (u i) := by
    rw [hpq, Dialgebra.derivationLieAlgebra.vdash_leibniz, finsum_tmul_permDerivCoord u d p,
      finsum_tmul_permDerivCoord u d q, vdash_right_finsum _ hp_supp,
      vdash_left_finsum _ hq_supp]
    simp only [tmul_vdash_tmul, mul_one, one_mul]
    rw [← finsum_add_distrib hleft_supp hright_supp]
    simp only [add_tmul]
  have hc := congrArg (coordRight u k) hd_eq
  rw [coordRight_finsum_tmul u hsum_supp k] at hc
  exact hc

/-- Right-basis coordinate map `p ↦ coordRight u k (δ (tmul p 1))` of a dialgebra diderivation
`δ` on `TensorDialgebra R P A`. -/
def permLeftDerivCoord {I : Type*} (u : Module.Basis I R A)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (k : I) : P →ₗ[R] P :=
  coordRight u k ∘ₗ (δ : Module.End R (TensorDialgebra R P A)) ∘ₗ
    (ofTensor.toLinearMap ∘ₗ (TensorProduct.mk R P A).flip (1 : A))

/-- Pointwise evaluation of `TensorDialgebra.permLeftDerivCoord`. -/
@[simp, grind =]
theorem permLeftDerivCoord_apply {I : Type*} (u : Module.Basis I R A)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (k : I) (p : P) :
    permLeftDerivCoord u δ k p =
      coordRight u k ((δ : Module.End R (TensorDialgebra R P A)) (tmul p (1 : A))) :=
  rfl

/-- For every `p : P`, `k ↦ permLeftDerivCoord u δ k p` has finite support. -/
theorem permLeftDerivCoord_support_finite {I : Type*} (u : Module.Basis I R A)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (p : P) :
    Function.HasFiniteSupport (fun k ↦ permLeftDerivCoord u δ k p) :=
  coordRight_support_finite u _

/-- Reconstruction of `δ (tmul p 1)` in terms of `permLeftDerivCoord u δ k`. -/
theorem finsum_tmul_permLeftDerivCoord {I : Type*} (u : Module.Basis I R A)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (p : P) :
    (δ : Module.End R (TensorDialgebra R P A)) (tmul p (1 : A)) =
      ∑ᶠ k, tmul (permLeftDerivCoord u δ k p) (u k) :=
  (finsum_tmul_coordRight u _).symm

/-- Every coordinate map `permLeftDerivCoord u δ k` is a left derivation of `P`. -/
theorem permLeftDerivCoord_mem {I : Type*} (u : Module.Basis I R A)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (k : I) :
    permLeftDerivCoord u δ k ∈ leftDerivationSubmodule R P := by
  rw [mem_leftDerivationSubmodule]
  intro p q
  have hpq : tmul (R := R) (p * q) (1 : A) =
      DialgebraRing.vdash (tmul p (1 : A)) (tmul q (1 : A)) := by
    simp
  have hp_supp := hasFiniteSupport_tmul_left u (permLeftDerivCoord_support_finite u δ p)
  have hq_supp := hasFiniteSupport_tmul_left u (permLeftDerivCoord_support_finite u δ q)
  have hleft_supp : Function.HasFiniteSupport
      (fun i ↦ tmul (R := R) (q * permLeftDerivCoord u δ i p) (u i)) :=
    hasFiniteSupport_tmul_left u
      (hasFiniteSupport_comp (permLeftDerivCoord_support_finite u δ p) (q * ·) (mul_zero q))
  have hright_supp : Function.HasFiniteSupport
      (fun i ↦ tmul (R := R) (p * permLeftDerivCoord u δ i q) (u i)) :=
    hasFiniteSupport_tmul_left u
      (hasFiniteSupport_comp (permLeftDerivCoord_support_finite u δ q) (p * ·) (mul_zero p))
  have hsum_supp : Function.HasFiniteSupport
      (fun i ↦ p * permLeftDerivCoord u δ i q + q * permLeftDerivCoord u δ i p) :=
    hasFiniteSupport_add
      (hasFiniteSupport_comp (permLeftDerivCoord_support_finite u δ q) (p * ·) (mul_zero p))
      (hasFiniteSupport_comp (permLeftDerivCoord_support_finite u δ p) (q * ·) (mul_zero q))
  have hδ_eq : (δ : Module.End R (TensorDialgebra R P A)) (tmul (p * q) (1 : A)) =
      ∑ᶠ i, tmul (p * permLeftDerivCoord u δ i q + q * permLeftDerivCoord u δ i p) (u i) := by
    rw [hpq, Dialgebra.diderivationSubmodule.apply_vdash, finsum_tmul_permLeftDerivCoord u δ p,
      finsum_tmul_permLeftDerivCoord u δ q, dashv_right_finsum _ hp_supp,
      vdash_left_finsum _ hq_supp]
    simp only [tmul_dashv_tmul, tmul_vdash_tmul, mul_one, one_mul]
    rw [← finsum_add_distrib hleft_supp hright_supp]
    simp_rw [← add_tmul, add_comm (q * permLeftDerivCoord u δ _ p)]
  have hc := congrArg (coordRight u k) hδ_eq
  rw [coordRight_finsum_tmul u hsum_supp k] at hc
  exact hc

/-- Left-basis coordinate map `a ↦ coordLeft b j (δ (tmul e a))` of a dialgebra diderivation `δ`
on `TensorDialgebra R P A`. -/
def algDiderivCoord {J : Type*} (b : Module.Basis J R P) (e : P)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (j : J) : A →ₗ[R] A :=
  coordLeft b j ∘ₗ (δ : Module.End R (TensorDialgebra R P A)) ∘ₗ
    (ofTensor.toLinearMap ∘ₗ TensorProduct.mk R P A e)

/-- Pointwise evaluation of `TensorDialgebra.algDiderivCoord`. -/
@[simp, grind =]
theorem algDiderivCoord_apply {J : Type*} (b : Module.Basis J R P) (e : P)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (j : J) (a : A) :
    algDiderivCoord b e δ j a =
      coordLeft b j ((δ : Module.End R (TensorDialgebra R P A)) (tmul e a)) :=
  rfl

/-- For every `a : A`, `j ↦ algDiderivCoord b e δ j a` has finite support. -/
theorem algDiderivCoord_support_finite {J : Type*} (b : Module.Basis J R P) (e : P)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (a : A) :
    Function.HasFiniteSupport (fun j ↦ algDiderivCoord b e δ j a) :=
  coordLeft_support_finite b _

/-- Reconstruction of `δ (tmul e a)` in terms of `algDiderivCoord b e δ j`. -/
theorem finsum_tmul_algDiderivCoord {J : Type*} (b : Module.Basis J R P) (e : P)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (a : A) :
    (δ : Module.End R (TensorDialgebra R P A)) (tmul e a) =
      ∑ᶠ j, tmul (b j) (algDiderivCoord b e δ j a) :=
  (finsum_tmul_coordLeft b _).symm

/-- Whenever `e` is a left unit in `P`, every coordinate map `algDiderivCoord b e δ j` is an
associative derivation of `A`. -/
theorem algDiderivCoord_mem {J : Type*} (b : Module.Basis J R P) {e : P}
    (he : ∀ q : P, e * q = q)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (j : J) :
    algDiderivCoord b e δ j ∈ TauCeti.derivationLieAlgebra R A := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro a c
  have hac : tmul (R := R) e (a * c) =
      DialgebraRing.vdash (tmul e a) (tmul e c) := by
    simp only [tmul_vdash_tmul, he e]
  have ha_supp := hasFiniteSupport_tmul_right b (algDiderivCoord_support_finite b e δ a)
  have hc_supp := hasFiniteSupport_tmul_right b (algDiderivCoord_support_finite b e δ c)
  have hleft_supp : Function.HasFiniteSupport
      (fun i ↦ tmul (R := R) (b i) (algDiderivCoord b e δ i a * c)) :=
    hasFiniteSupport_tmul_right b
      (hasFiniteSupport_comp (algDiderivCoord_support_finite b e δ a) (· * c) (zero_mul c))
  have hright_supp : Function.HasFiniteSupport
      (fun i ↦ tmul (R := R) (b i) (a * algDiderivCoord b e δ i c)) :=
    hasFiniteSupport_tmul_right b
      (hasFiniteSupport_comp (algDiderivCoord_support_finite b e δ c) (a * ·) (mul_zero a))
  have hsum_supp : Function.HasFiniteSupport
      (fun i ↦ algDiderivCoord b e δ i a * c + a * algDiderivCoord b e δ i c) :=
    hasFiniteSupport_add
      (hasFiniteSupport_comp (algDiderivCoord_support_finite b e δ a) (· * c) (zero_mul c))
      (hasFiniteSupport_comp (algDiderivCoord_support_finite b e δ c) (a * ·) (mul_zero a))
  have hδ_eq : (δ : Module.End R (TensorDialgebra R P A)) (tmul e (a * c)) =
      ∑ᶠ i, tmul (b i) (algDiderivCoord b e δ i a * c + a * algDiderivCoord b e δ i c) := by
    rw [hac, Dialgebra.diderivationSubmodule.apply_vdash, finsum_tmul_algDiderivCoord b e δ a,
      finsum_tmul_algDiderivCoord b e δ c, dashv_right_finsum _ ha_supp,
      vdash_left_finsum _ hc_supp]
    simp only [tmul_dashv_tmul, tmul_vdash_tmul, he]
    rw [← finsum_add_distrib hleft_supp hright_supp]
    simp only [tmul_add]
  have hcoord := congrArg (coordLeft b j) hδ_eq
  rw [coordLeft_finsum_tmul b hsum_supp j] at hcoord
  exact hcoord

/-- Left-basis coordinate map `a ↦ coordLeft b j (d (tmul e a))` of a dialgebra derivation `d` on
`TensorDialgebra R P A`. -/
def algDerivCoord {J : Type*} (b : Module.Basis J R P) (e : P)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (j : J) : A →ₗ[R] A :=
  coordLeft b j ∘ₗ (d : Module.End R (TensorDialgebra R P A)) ∘ₗ
    (ofTensor.toLinearMap ∘ₗ TensorProduct.mk R P A e)

/-- Pointwise evaluation of `TensorDialgebra.algDerivCoord`. -/
@[simp, grind =]
theorem algDerivCoord_apply {J : Type*} (b : Module.Basis J R P) (e : P)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (j : J) (a : A) :
    algDerivCoord b e d j a =
      coordLeft b j ((d : Module.End R (TensorDialgebra R P A)) (tmul e a)) :=
  rfl

/-- For every `a : A`, `j ↦ algDerivCoord b e d j a` has finite support. -/
theorem algDerivCoord_support_finite {J : Type*} (b : Module.Basis J R P) (e : P)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (a : A) :
    Function.HasFiniteSupport (fun j ↦ algDerivCoord b e d j a) :=
  coordLeft_support_finite b _

/-- Reconstruction of `d (tmul e a)` in terms of `algDerivCoord b e d j`. -/
theorem finsum_tmul_algDerivCoord {J : Type*} (b : Module.Basis J R P) (e : P)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) (a : A) :
    (d : Module.End R (TensorDialgebra R P A)) (tmul e a) =
      ∑ᶠ j, tmul (b j) (algDerivCoord b e d j a) :=
  (finsum_tmul_coordLeft b _).symm

private lemma coordLeft_vdash_tmul_right {J : Type*} (b : Module.Basis J R P) (e : P) (j : J)
    (hj : ∀ p : P, b.repr (p * e) j = b.repr p j) (z : TensorDialgebra R P A) (c : A) :
    coordLeft b j (DialgebraRing.vdash z (tmul e c)) = coordLeft b j z * c := by
  induction z using TensorDialgebra.induction_on with
  | tmul p x =>
    simp only [tmul_vdash_tmul, coordLeft_tmul, hj p, smul_mul_assoc]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [DialgebraRing.add_vdash, map_add, hz₁, hz₂, add_mul]

/-- Whenever `e` is a left unit in `P` and `j : J` satisfies `b.repr (p * e) j = b.repr p j` for
all `p : P`, the coordinate map `algDerivCoord b e d j` is an associative derivation of `A`. -/
theorem algDerivCoord_mem_of_coord_mul_leftUnit {J : Type*} (b : Module.Basis J R P) {e : P}
    (he : ∀ q : P, e * q = q)
    (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) {j : J}
    (hj : ∀ p : P, b.repr (p * e) j = b.repr p j) :
    algDerivCoord b e d j ∈ TauCeti.derivationLieAlgebra R A := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro a c
  have hac : tmul (R := R) e (a * c) = DialgebraRing.vdash (tmul e a) (tmul e c) := by
    simp only [tmul_vdash_tmul, he e]
  have hc_supp := hasFiniteSupport_tmul_right b (algDerivCoord_support_finite b e d c)
  have hd_eq : (d : Module.End R (TensorDialgebra R P A)) (tmul e (a * c)) =
      DialgebraRing.vdash ((d : Module.End R (TensorDialgebra R P A)) (tmul e a)) (tmul e c) +
        ∑ᶠ i, tmul (b i) (a * algDerivCoord b e d i c) := by
    rw [hac, Dialgebra.derivationLieAlgebra.vdash_leibniz, finsum_tmul_algDerivCoord b e d c,
      vdash_left_finsum _ hc_supp]
    simp only [tmul_vdash_tmul, he]
  have hcoord := congrArg (coordLeft b j) hd_eq
  rw [map_add, coordLeft_vdash_tmul_right b e j hj _ c,
    coordLeft_finsum_tmul b
      (hasFiniteSupport_comp (algDerivCoord_support_finite b e d c) (a * ·) (mul_zero a)) j]
    at hcoord
  exact hcoord

end GeneralLeftUnit

section LeftUnitDiderivDecomp

variable {R P A : Type*} [CommRing R]
  [NonUnitalRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] [IsLeftPerm P]
  [Ring A] [Algebra R A]

/-- General basis coordinate decomposition of any dialgebra diderivation `δ` on pure tensors of
`TensorDialgebra R P A` with respect to a left basis `b` of `P`, a right basis `u` of `A`, and a
left unit `e` of `P`. -/
theorem diderivation_tmul_eq_finsum {I J : Type*}
    (b : Module.Basis J R P) (u : Module.Basis I R A)
    {e : P} (he : ∀ q : P, e * q = q)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) (p : P) (a : A) :
    (δ : Module.End R (TensorDialgebra R P A)) (tmul p a) =
      (∑ᶠ j : J, (mapMulRightDideriv (b j)
          (⟨algDiderivCoord b e δ j, algDiderivCoord_mem b he δ j⟩ :
            TauCeti.derivationLieAlgebra R A) :
        Module.End R (TensorDialgebra R P A)) (tmul p a)) +
      (∑ᶠ k : I, mapLeftDerivMulRight
          ⟨permLeftDerivCoord u δ k, permLeftDerivCoord_mem u δ k⟩ (u k) (tmul p a)) := by
  have hj_supp := hasFiniteSupport_tmul_right b (algDiderivCoord_support_finite b e δ a)
  have hk_supp := hasFiniteSupport_tmul_left u (permLeftDerivCoord_support_finite u δ p)
  rw [diderivation_apply_tmul he δ p a, finsum_tmul_algDiderivCoord b e δ a,
    finsum_tmul_permLeftDerivCoord u δ p, dashv_right_finsum _ hj_supp,
    vdash_left_finsum _ hk_supp]
  simp only [tmul_dashv_tmul, tmul_vdash_tmul, mul_one, he,
    mapMulRightDideriv_tmul, mapLeftDerivMulRight_tmul]

end LeftUnitDiderivDecomp

end LeftUnitIdentities

section UniformFiniteness

/-- On a module admitting a finite basis `u : Module.Basis ι R A`, any family of `R`-linear maps
`f : J → A →ₗ[R] B` with pointwise finite support vanishes uniformly outside a finite subset
`s : Finset J`. -/
theorem exists_finset_eq_zero_of_finite_basis {R A B ι J : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [Finite ι] (u : Module.Basis ι R A) (f : J → A →ₗ[R] B)
    (hf : ∀ a : A, Function.HasFiniteSupport (fun j ↦ f j a)) :
    ∃ s : Finset J, ∀ j ∉ s, f j = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let supp : ∀ i : ι, (Function.support fun j ↦ f j (u i)).Finite := fun i ↦ hf (u i)
  refine ⟨Finset.univ.biUnion fun i ↦ (supp i).toFinset, fun j hj ↦ ?_⟩
  refine u.ext fun i ↦ ?_
  have hji : j ∉ (supp i).toFinset :=
    fun hmem ↦ hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
  rw [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at hji
  rw [hji, LinearMap.zero_apply]

/-- On a finitely generated module `[Module.Finite R A]` (in particular any finite-dimensional
vector space), any family of `R`-linear maps `f : J → A →ₗ[R] B` with pointwise finite support
vanishes uniformly outside a finite subset `s : Finset J`. -/
theorem exists_finset_eq_zero_of_module_finite {R A B J : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Module.Finite R A] [AddCommMonoid B] [Module R B]
    (f : J → A →ₗ[R] B) (hf : ∀ a : A, Function.HasFiniteSupport (fun j ↦ f j a)) :
    ∃ s : Finset J, ∀ j ∉ s, f j = 0 := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := A)
  let supp : ∀ a : A, (Function.support fun j ↦ f j a).Finite := hf
  refine ⟨t.biUnion fun a ↦ (supp a).toFinset, fun j hj ↦ ?_⟩
  have hker : (t : Set A) ⊆ LinearMap.ker (f j) := by
    intro a ha
    have hja : j ∉ (supp a).toFinset := fun hmem ↦ hj (Finset.mem_biUnion.mpr ⟨a, ha, hmem⟩)
    rw [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at hja
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact hja
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← ht]
  exact Submodule.span_le.mpr hker

/-- When the basis index type `I` is finite, `coordRight u` has finite support as a family of
linear maps `I → TensorDialgebra R P A →ₗ[R] P`. -/
theorem hasFiniteSupport_coordRight_of_finite {R P A I : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
    [Finite I] (u : Module.Basis I R A) :
    Function.HasFiniteSupport (coordRight (R := R) (P := P) u) :=
  Set.finite_univ.subset (Set.subset_univ _)

/-- When `[Nontrivial R]` and `[Module.Finite R A]`, `coordRight u` has finite support as a
family of linear maps `I → TensorDialgebra R P A →ₗ[R] P`. -/
theorem hasFiniteSupport_coordRight_of_module_finite {R P A I : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A] [Module.Finite R A]
    (u : Module.Basis I R A) :
    Function.HasFiniteSupport (coordRight (R := R) (P := P) u) := by
  have : Finite I := Module.Finite.finite_basis u
  exact hasFiniteSupport_coordRight_of_finite u

section FiniteCoordDeriv

section GeneralFiniteCoord

variable {R P A I : Type*} [CommRing R]
  [NonUnitalNonAssocRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [Ring A] [Algebra R A]

/-- When `I` is finite, `permDerivCoord u d` has finite support in `I → P →ₗ[R] P`. -/
theorem hasFiniteSupport_permDerivCoord_of_finite [Finite I]
    (u : Module.Basis I R A) (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) :
    Function.HasFiniteSupport (permDerivCoord u d) :=
  Set.finite_univ.subset (Set.subset_univ _)

/-- When `[Nontrivial R]` and `[Module.Finite R A]`, `permDerivCoord u d` has finite support in
`I → P →ₗ[R] P`. -/
theorem hasFiniteSupport_permDerivCoord_of_module_finite [Nontrivial R] [Module.Finite R A]
    (u : Module.Basis I R A) (d : Dialgebra.derivationLieAlgebra R (TensorDialgebra R P A)) :
    Function.HasFiniteSupport (permDerivCoord u d) := by
  have : Finite I := Module.Finite.finite_basis u
  exact hasFiniteSupport_permDerivCoord_of_finite u d

/-- When `I` is finite, `permLeftDerivCoord u δ` has finite support in `I → P →ₗ[R] P`. -/
theorem hasFiniteSupport_permLeftDerivCoord_of_finite [Finite I]
    (u : Module.Basis I R A) (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) :
    Function.HasFiniteSupport (permLeftDerivCoord u δ) :=
  Set.finite_univ.subset (Set.subset_univ _)

/-- When `[Nontrivial R]` and `[Module.Finite R A]`, `permLeftDerivCoord u δ` has finite support
in `I → P →ₗ[R] P`. -/
theorem hasFiniteSupport_permLeftDerivCoord_of_module_finite [Nontrivial R] [Module.Finite R A]
    (u : Module.Basis I R A) (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) :
    Function.HasFiniteSupport (permLeftDerivCoord u δ) := by
  have : Finite I := Module.Finite.finite_basis u
  exact hasFiniteSupport_permLeftDerivCoord_of_finite u δ

/-- When `[Module.Finite R A]`, the coordinate derivations `algDiderivCoord b e δ` vanish
uniformly outside a finite subset of `J`. -/
theorem exists_finset_algDiderivCoord_eq_zero {J : Type*} [Module.Finite R A]
    (b : Module.Basis J R P) (e : P)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) :
    ∃ s : Finset J, ∀ j ∉ s, algDiderivCoord b e δ j = 0 :=
  exists_finset_eq_zero_of_module_finite (algDiderivCoord b e δ)
    (algDiderivCoord_support_finite b e δ)

end GeneralFiniteCoord

section ModuleFiniteDiderivDecomp

variable {R P A I : Type*} [CommRing R]
  [NonUnitalRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] [IsLeftPerm P]
  [Ring A] [Algebra R A]

/-- Global endomorphism decomposition of any dialgebra diderivation `δ` on
`TensorDialgebra R P A` when `R` is nontrivial and `A` is finitely generated (`Module.Finite R A`),
valid for arbitrary (possibly infinite-rank) perm algebras `P` with basis `b` and left unit `e`. -/
theorem diderivation_eq_finsum_of_module_finite {J : Type*} [Nontrivial R] [Module.Finite R A]
    (b : Module.Basis J R P) (u : Module.Basis I R A)
    {e : P} (he : ∀ q : P, e * q = q)
    (δ : Dialgebra.diderivationSubmodule R (TensorDialgebra R P A)) :
    (δ : Module.End R (TensorDialgebra R P A)) =
      (∑ᶠ j : J, (mapMulRightDideriv (b j)
          (⟨algDiderivCoord b e δ j, algDiderivCoord_mem b he δ j⟩ :
            TauCeti.derivationLieAlgebra R A) :
        Module.End R (TensorDialgebra R P A))) +
      (∑ᶠ k : I, mapLeftDerivMulRight
          ⟨permLeftDerivCoord u δ k, permLeftDerivCoord_mem u δ k⟩ (u k)) := by
  have : Finite I := Module.Finite.finite_basis u
  obtain ⟨s, hs⟩ := exists_finset_algDiderivCoord_eq_zero b e δ
  have hAlgSupp : Function.HasFiniteSupport (fun j : J ↦
      (mapMulRightDideriv (b j)
          (⟨algDiderivCoord b e δ j, algDiderivCoord_mem b he δ j⟩ :
            TauCeti.derivationLieAlgebra R A) :
        Module.End R (TensorDialgebra R P A))) := by
    refine s.finite_toSet.subset fun j hj ↦ ?_
    simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hj ⊢
    by_contra hmem
    apply hj
    refine ext fun p a ↦ ?_
    simp only [mapMulRightDideriv_tmul, hs j hmem, LinearMap.zero_apply, tmul_zero]
  have hPermSupp : Function.HasFiniteSupport (fun k : I ↦
      mapLeftDerivMulRight ⟨permLeftDerivCoord u δ k, permLeftDerivCoord_mem u δ k⟩ (u k)) :=
    Set.finite_univ.subset (Set.subset_univ _)
  refine ext fun p a ↦ ?_
  rw [diderivation_tmul_eq_finsum b u he δ p a]
  let ev : Module.End R (TensorDialgebra R P A) →+ TensorDialgebra R P A :=
    (LinearMap.applyₗ (R := R) (tmul p a)).toAddMonoidHom
  change _ = ev (∑ᶠ j : J, (mapMulRightDideriv (b j)
      (⟨algDiderivCoord b e δ j, algDiderivCoord_mem b he δ j⟩ :
        TauCeti.derivationLieAlgebra R A) :
      Module.End R (TensorDialgebra R P A))) +
    ev (∑ᶠ k : I, mapLeftDerivMulRight
      ⟨permLeftDerivCoord u δ k, permLeftDerivCoord_mem u δ k⟩ (u k))
  rw [ev.map_finsum hAlgSupp, ev.map_finsum hPermSupp]
  rfl

end ModuleFiniteDiderivDecomp

end FiniteCoordDeriv

end UniformFiniteness

end

end TensorDialgebra

end Dialgebra
