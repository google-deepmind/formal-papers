module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Ideal
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Curvature
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Module
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Tensor
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.RingQuot

/-!
# Rinehart Universal Enveloping Algebras, Order Filtrations, and Ore Specializations

Building on `PaperLib.Algebra.LieRinehartAlgebra.Basic`,
`PaperLib.Algebra.LieRinehartAlgebra.Connection`, and
`PaperLib.Algebra.OreExtension.SigmaDerivation`, this module constructs the Rinehart universal
enveloping algebra `V(A, L)` (`LieRinehartAlgebra.EnvelopingAlgebra R A L`) of any Lie–Rinehart
`R`-algebra `(R, A, L)` over arbitrary commutative rings `R` and `A` without field,
characteristic, or projectivity assumptions:

1. **Admissible Rinehart pairs and universal enveloping algebra `V(A, L)`**: `EnvelopingPair`,
   `EnvelopingAlgebra` as the quotient of `TensorAlgebra R (A × L)` by the five Rinehart relations,
   `ιA`, `ιL`, universal mapping equivalence `liftEquiv`, algebra generation, `induction`,
   functoriality (`map`, `mapEquiv`), `actionAlgHom`, and unconditional injectivity `ιA_injective`.
2. **Order filtration, principal-symbol commutativity, and enveloping module dictionary**:
   `orderFiltration`, monotonicity, right `ιA`-stability, multiplicativity, exhaustiveness
   `iSup_orderFiltration_eq_top`, principal-symbol commutativity `commutator_mem_orderFiltration`,
   and `flatConnectionEquivAlgHom` classifying flat `(A, L)`-connections on `M`.
3. **Classical Lie enveloping and differential-operator Ore extension isomorphisms**:
   `trivialAlgEquiv` onto `UniversalEnvelopingAlgebra R g`, `actionDerivationOreAlgEquiv` onto
   `TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation`, `ιL_actionDerivation_injective`,
   left `A`-monomial basis `actionDerivationBasis`, and `[Nontrivial R]` noncommutativity.

## Main declarations

- `EnvelopingPair`, `EnvelopingPair.toLieHom`, `EnvelopingPair.ofLieHom`, `EnvelopingRel`,
  `EnvelopingAlgebra`, `EnvelopingAlgebra.ιA`, `EnvelopingAlgebra.ιL`, `EnvelopingAlgebra.ιLLieHom`,
  `EnvelopingAlgebra.canonicalPair`, `EnvelopingAlgebra.liftEquiv`
- `EnvelopingAlgebra.hom_ext`, `EnvelopingAlgebra.induction`, `EnvelopingAlgebra.map`,
  `EnvelopingAlgebra.adjoin_range_ιA_union_ιL`, `EnvelopingAlgebra.mapEquiv`,
  `EnvelopingAlgebra.actionAlgHom`, `EnvelopingAlgebra.ιA_injective`,
  `EnvelopingAlgebra.nontrivial_iff`
- `EnvelopingAlgebra.orderFiltration`, `EnvelopingAlgebra.mul_mem_orderFiltration`,
  `EnvelopingAlgebra.iSup_orderFiltration_eq_top`, `EnvelopingAlgebra.flatConnectionEquivAlgHom`,
  `EnvelopingAlgebra.commutator_mem_orderFiltration`
- `EnvelopingAlgebra.trivialAlgEquiv`, `EnvelopingAlgebra.actionDerivationOreAlgEquiv`,
  `EnvelopingAlgebra.actionDerivationBasis`, `EnvelopingAlgebra.ιL_actionDerivation_injective`,
  `EnvelopingAlgebra.exists_mul_ne_mul_polynomialDerivative`

## References

* Antonio Maglio, Fabricio Valencia, *Basic sections of LA-groupoids*, arXiv:2511.04289 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### 1. Admissible Rinehart pairs and universal enveloping algebra `V(A, L)` -/
/-- Admissible Rinehart pair `(algHom, lieHom)` from `(R, A, L)` into an `R`-algebra `B`. -/
structure EnvelopingPair (R A L B : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [Ring B] [Algebra R B] where
  /-- Underlying `R`-algebra homomorphism `A →ₐ[R] B`. -/
  algHom : A →ₐ[R] B
  /-- Underlying `R`-linear map `L →ₗ[R] B`. -/
  lieHom : L →ₗ[R] B
  /-- Compatibility of `lieHom` with the Lie bracket on `L` and commutator on `B`. -/
  map_lie' (x y : L) : lieHom ⁅x, y⁆ = lieHom x * lieHom y - lieHom y * lieHom x
  /-- Left `A`-module compatibility `lieHom (a • x) = algHom a * lieHom x`. -/
  map_smul_left' (a : A) (x : L) : lieHom (a • x) = algHom a * lieHom x
  /-- Anchor commutator compatibility `[lieHom x, algHom a] = algHom ⁅x, a⁆`. -/
  comm_apply' (x : L) (a : A) : lieHom x * algHom a - algHom a * lieHom x = algHom ⁅x, a⁆

namespace EnvelopingPair
section Basic
variable {R A L B C : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [Ring B] [Algebra R B] [Ring C] [Algebra R C]
/-- Two admissible Rinehart pairs are equal when both component maps agree pointwise. -/
@[ext] theorem ext {p q : EnvelopingPair R A L B}
    (hA : ∀ a : A, p.algHom a = q.algHom a) (hL : ∀ x : L, p.lieHom x = q.lieHom x) : p = q := by
  cases p; cases q; congr 1; exacts [AlgHom.ext hA, LinearMap.ext hL]

@[simp, grind =] theorem map_lie (p : EnvelopingPair R A L B) (x y : L) :
    p.lieHom ⁅x, y⁆ = p.lieHom x * p.lieHom y - p.lieHom y * p.lieHom x := p.map_lie' x y

@[simp, grind =] theorem map_smul_left (p : EnvelopingPair R A L B) (a : A) (x : L) :
    p.lieHom (a • x) = p.algHom a * p.lieHom x := p.map_smul_left' a x

@[simp, grind =] theorem comm_apply (p : EnvelopingPair R A L B) (x : L) (a : A) :
    p.lieHom x * p.algHom a - p.algHom a * p.lieHom x = p.algHom ⁅x, a⁆ := p.comm_apply' x a

/-- Rewriting form moving `p.lieHom x` past `p.algHom a` via the anchor action. -/
theorem lieHom_mul_algHom (p : EnvelopingPair R A L B) (x : L) (a : A) :
    p.lieHom x * p.algHom a = p.algHom a * p.lieHom x + p.algHom ⁅x, a⁆ := by
  rw [← p.comm_apply x a, add_sub_cancel]

/-- Postcomposition of an admissible Rinehart pair `p` with `Φ : B →ₐ[R] C`. -/
def compAlgHom (Φ : B →ₐ[R] C) (p : EnvelopingPair R A L B) : EnvelopingPair R A L C where
  algHom := Φ.comp p.algHom; lieHom := Φ.toLinearMap.comp p.lieHom
  map_lie' _ _ := by simp [p.map_lie]
  map_smul_left' _ _ := by simp [p.map_smul_left]
  comm_apply' _ _ := by simp [← map_mul, ← map_sub, p.comm_apply]

/-- Componentwise unfolding of `EnvelopingPair.compAlgHom`. -/
theorem compAlgHom_def (Φ : B →ₐ[R] C) (p : EnvelopingPair R A L B) :
    (p.compAlgHom Φ).algHom = Φ.comp p.algHom ∧
      (p.compAlgHom Φ).lieHom = Φ.toLinearMap.comp p.lieHom := ⟨rfl, rfl⟩

@[simp, grind =] theorem compAlgHom_algHom (Φ : B →ₐ[R] C) (p : EnvelopingPair R A L B) :
    (p.compAlgHom Φ).algHom = Φ.comp p.algHom := rfl

@[simp, grind =] theorem compAlgHom_lieHom (Φ : B →ₐ[R] C) (p : EnvelopingPair R A L B) :
    (p.compAlgHom Φ).lieHom = Φ.toLinearMap.comp p.lieHom := rfl
end Basic

section LieHomBridge
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A L B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [Ring B] [Algebra R B]
/-- The `L`-component of `p` viewed as `L →ₗ⁅R⁆ B` under `LieRing.ofAssociativeRing`. -/
def toLieHom (p : EnvelopingPair R A L B) : L →ₗ⁅R⁆ B where
  toLinearMap := p.lieHom
  map_lie' {x y} := by
    change p.lieHom ⁅x, y⁆ = ⁅p.lieHom x, p.lieHom y⁆; rw [p.map_lie, Ring.lie_def]

@[simp, grind =] theorem toLieHom_apply (p : EnvelopingPair R A L B) (x : L) :
    p.toLieHom x = p.lieHom x := rfl

/-- Construct an `EnvelopingPair` from `iA : A →ₐ[R] B` and `iL : L →ₗ⁅R⁆ B`. -/
def ofLieHom (iA : A →ₐ[R] B) (iL : L →ₗ⁅R⁆ B)
    (hsmul : ∀ (a : A) (x : L), iL (a • x) = iA a * iL x)
    (hcomm : ∀ (x : L) (a : A), iL x * iA a - iA a * iL x = iA ⁅x, a⁆) :
    EnvelopingPair R A L B where
  algHom := iA; lieHom := iL.toLinearMap
  map_lie' x y := by change iL ⁅x, y⁆ = iL x * iL y - iL y * iL x; rw [iL.map_lie, Ring.lie_def]
  map_smul_left' := hsmul; comm_apply' := hcomm

/-- Componentwise unfolding of `EnvelopingPair.ofLieHom`. -/
theorem ofLieHom_def (iA : A →ₐ[R] B) (iL : L →ₗ⁅R⁆ B) (hsmul) (hcomm) :
    (ofLieHom iA iL hsmul hcomm).algHom = iA ∧
      (ofLieHom iA iL hsmul hcomm).lieHom = iL.toLinearMap := ⟨rfl, rfl⟩

@[simp, grind =] theorem ofLieHom_algHom (iA : A →ₐ[R] B) (iL : L →ₗ⁅R⁆ B) (hsmul) (hcomm) :
    (ofLieHom iA iL hsmul hcomm).algHom = iA := rfl

@[simp, grind =] theorem ofLieHom_lieHom (iA : A →ₐ[R] B) (iL : L →ₗ⁅R⁆ B) (hsmul) (hcomm) :
    (ofLieHom iA iL hsmul hcomm).lieHom = iL.toLinearMap := rfl
end LieHomBridge
end EnvelopingPair

section EnvelopingConstruction
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
/-- Defining binary relation on `TensorAlgebra R (A × L)` generating the five Rinehart relations. -/
inductive EnvelopingRel : TensorAlgebra R (A × L) → TensorAlgebra R (A × L) → Prop
  /-- Unit relation identifying `j_A(1)` with `1` in `TensorAlgebra R (A × L)`. -/
  | map_one : EnvelopingRel (TensorAlgebra.ι R ((1 : A), (0 : L))) 1
  /-- Multiplicativity of `j_A` on products in `A`. -/
  | map_mul (a b : A) : EnvelopingRel (.ι R (a * b, 0)) (.ι R (a, 0) * .ι R (b, 0))
  /-- Compatibility of `j_L` with the Lie bracket on `L` and associative commutator. -/
  | map_lie (x y : L) : EnvelopingRel (.ι R (0, ⁅x, y⁆))
      (.ι R (0, x) * .ι R (0, y) - .ι R (0, y) * .ι R (0, x))
  /-- Left `A`-module compatibility `j_L(a • x) ~ j_A(a) * j_L(x)`. -/
  | map_smul (a : A) (x : L) : EnvelopingRel (.ι R (0, a • x)) (.ι R (a, 0) * .ι R (0, x))
  /-- Anchor commutator compatibility `j_L(x) * j_A(a) - j_A(a) * j_L(x) ~ j_A(⁅x, a⁆)`. -/
  | comm_apply (x : L) (a : A) : EnvelopingRel
      (.ι R (0, x) * .ι R (a, 0) - .ι R (a, 0) * .ι R (0, x)) (.ι R (⁅x, a⁆, 0))

/-- Rinehart universal enveloping algebra `V(A, L) = RingQuot (EnvelopingRel R A L)`. -/
abbrev EnvelopingAlgebra : Type _ := RingQuot (EnvelopingRel R A L)
end EnvelopingConstruction

namespace EnvelopingAlgebra
section UniversalProperty
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
/-- Canonical `R`-algebra quotient projection `TensorAlgebra R (A × L) →ₐ[R] V(A, L)`. -/
def mkAlgHom : TensorAlgebra R (A × L) →ₐ[R] EnvelopingAlgebra R A L :=
  RingQuot.mkAlgHom R (EnvelopingRel R A L)

/-- Definitional identification of `mkAlgHom R A L` with `RingQuot.mkAlgHom`. -/
theorem mkAlgHom_def : mkAlgHom R A L = RingQuot.mkAlgHom R (EnvelopingRel R A L) := rfl

/-- The quotient projection `mkAlgHom R A L` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R A L) :=
  RingQuot.mkAlgHom_surjective R (EnvelopingRel R A L)

/-- The quotient projection `mkAlgHom R A L` identifies pairs related by `EnvelopingRel`. -/
theorem mkAlgHom_rel {s t : TensorAlgebra R (A × L)} (h : EnvelopingRel R A L s t) :
    mkAlgHom R A L s = mkAlgHom R A L t := RingQuot.mkAlgHom_rel R h

/-- Canonical `R`-algebra homomorphism `ι_A : A →ₐ[R] EnvelopingAlgebra R A L`. -/
def ιA : A →ₐ[R] EnvelopingAlgebra R A L :=
  AlgHom.ofLinearMap
    ((mkAlgHom R A L).toLinearMap.comp ((TensorAlgebra.ι R).comp (LinearMap.inl R A L)))
    (by simp only [LinearMap.comp_apply, LinearMap.inl_apply, AlgHom.toLinearMap_apply]
        rw [mkAlgHom_rel R A L EnvelopingRel.map_one, map_one])
    fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, AlgHom.toLinearMap_apply]
      rw [mkAlgHom_rel R A L (EnvelopingRel.map_mul a b), map_mul]

/-- Definitional unfolding of `ιA R A L a` via `mkAlgHom` and `TensorAlgebra.ι`. -/
theorem ιA_def (a : A) : ιA R A L a = mkAlgHom R A L (TensorAlgebra.ι R (a, (0 : L))) := rfl

/-- Canonical `R`-linear map `ι_L : L →ₗ[R] EnvelopingAlgebra R A L`. -/
def ιL : L →ₗ[R] EnvelopingAlgebra R A L :=
  (mkAlgHom R A L).toLinearMap.comp ((TensorAlgebra.ι R).comp (LinearMap.inr R A L))

/-- Definitional unfolding of `ιL R A L x` via `mkAlgHom` and `TensorAlgebra.ι`. -/
theorem ιL_def (x : L) : ιL R A L x = mkAlgHom R A L (TensorAlgebra.ι R ((0 : A), x)) := rfl
variable {R A L}
@[simp, grind =] theorem mkAlgHom_ι_apply (a : A) (x : L) :
    mkAlgHom R A L (TensorAlgebra.ι R (a, x)) = ιA R A L a + ιL R A L x := by
  rw [show (a, x) = (a, (0 : L)) + ((0 : A), x) by simp, map_add, map_add, ← ιA_def, ← ιL_def]

/-- `ιA R A L` commutes with `algebraMap R A`. -/
@[grind =] theorem ιA_algebraMap (r : R) :
    ιA R A L (algebraMap R A r) = algebraMap R (EnvelopingAlgebra R A L) r := (ιA R A L).commutes r

@[simp, grind =] theorem ιL_lie (x y : L) :
    ιL R A L ⁅x, y⁆ = ιL R A L x * ιL R A L y - ιL R A L y * ιL R A L x := by
  rw [ιL_def, mkAlgHom_rel R A L (.map_lie x y), map_sub, map_mul, map_mul, ← ιL_def, ← ιL_def]

@[simp, grind =] theorem ιL_smul (a : A) (x : L) :
    ιL R A L (a • x) = ιA R A L a * ιL R A L x := by
  rw [ιL_def, mkAlgHom_rel R A L (.map_smul a x), map_mul, ← ιA_def, ← ιL_def]

/-- Anchor commutator identity `ιL x * ιA a - ιA a * ιL x = ιA ⁅x, a⁆`. -/
@[grind =] theorem ιL_mul_ιA_sub (x : L) (a : A) :
    ιL R A L x * ιA R A L a - ιA R A L a * ιL R A L x = ιA R A L ⁅x, a⁆ := by
  rw [ιA_def, ιL_def, ← map_mul (mkAlgHom R A L), ← map_mul (mkAlgHom R A L),
    ← map_sub (mkAlgHom R A L), mkAlgHom_rel R A L (.comm_apply x a), ← ιA_def]

/-- Commutation rule moving `ιL x` past `ιA a` in `EnvelopingAlgebra R A L`. -/
@[simp, grind =] theorem ιL_mul_ιA (x : L) (a : A) :
    ιL R A L x * ιA R A L a = ιA R A L a * ιL R A L x + ιA R A L ⁅x, a⁆ := by
  rw [← ιL_mul_ιA_sub x a, add_sub_cancel]

variable (R A L) in
/-- The canonical admissible Rinehart pair `(ι_A, ι_L)` into `EnvelopingAlgebra R A L`. -/
def canonicalPair : EnvelopingPair R A L (EnvelopingAlgebra R A L) :=
  ⟨ιA R A L, ιL R A L, ιL_lie, ιL_smul, ιL_mul_ιA_sub⟩

/-- Componentwise unfolding of `canonicalPair R A L` into `ιA` and `ιL`. -/
theorem canonicalPair_def :
    (canonicalPair R A L).algHom = ιA R A L ∧ (canonicalPair R A L).lieHom = ιL R A L := ⟨rfl, rfl⟩

@[simp, grind =] theorem canonicalPair_algHom : (canonicalPair R A L).algHom = ιA R A L := rfl

@[simp, grind =] theorem canonicalPair_lieHom : (canonicalPair R A L).lieHom = ιL R A L := rfl

section LieHomCanonical
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R A L) in
/-- Canonical Lie `R`-algebra homomorphism `L →ₗ⁅R⁆ EnvelopingAlgebra R A L`. -/
def ιLLieHom : L →ₗ⁅R⁆ EnvelopingAlgebra R A L := (canonicalPair R A L).toLieHom

@[simp, grind =] theorem ιLLieHom_apply (x : L) : ιLLieHom R A L x = ιL R A L x := rfl
end LieHomCanonical

section Lift
variable {B : Type*} [Ring B] [Algebra R B]
/-- Lift an admissible Rinehart pair `p` to `TensorAlgebra R (A × L) →ₐ[R] B`. -/
def preTensorAlgHom (p : EnvelopingPair R A L B) : TensorAlgebra R (A × L) →ₐ[R] B :=
  TensorAlgebra.lift R (p.algHom.toLinearMap.coprod p.lieHom)

/-- Definitional unfolding of `preTensorAlgHom p` as a `TensorAlgebra.lift`. -/
theorem preTensorAlgHom_def (p : EnvelopingPair R A L B) :
    preTensorAlgHom p = TensorAlgebra.lift R (p.algHom.toLinearMap.coprod p.lieHom) := rfl

/-- The tensor-algebra lift `preTensorAlgHom p` respects `EnvelopingRel`. -/
theorem preTensorAlgHom_rel (p : EnvelopingPair R A L B)
    {s t : TensorAlgebra R (A × L)} (h : EnvelopingRel R A L s t) :
    preTensorAlgHom p s = preTensorAlgHom p t := by
  cases h <;> simp [preTensorAlgHom, p.map_lie, p.map_smul_left, p.comm_apply]

/-- Universal mapping equivalence `EnvelopingPair R A L B ≃ (EnvelopingAlgebra R A L →ₐ[R] B)`. -/
def liftEquiv : EnvelopingPair R A L B ≃ (EnvelopingAlgebra R A L →ₐ[R] B) where
  toFun p := RingQuot.liftAlgHom R ⟨preTensorAlgHom p, fun _ _ h ↦ preTensorAlgHom_rel p h⟩
  invFun Φ := (canonicalPair R A L).compAlgHom Φ
  left_inv p := EnvelopingPair.ext
    (fun _ ↦ by change RingQuot.liftAlgHom R _ _ = _; simp [ιA_def, mkAlgHom_def, preTensorAlgHom])
    (fun _ ↦ by change RingQuot.liftAlgHom R _ _ = _; simp [ιL_def, mkAlgHom_def, preTensorAlgHom])
  right_inv Φ := by
    apply RingQuot.ringQuot_ext'; apply TensorAlgebra.hom_ext; apply LinearMap.prod_ext
    · ext; change RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R _ _) = Φ (ιA R A L _)
      simp [preTensorAlgHom]
    · ext; change RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R _ _) = Φ (ιL R A L _)
      simp [preTensorAlgHom]

/-- Definitional unfolding of `liftEquiv p` as `RingQuot.liftAlgHom` of `preTensorAlgHom p`. -/
theorem liftEquiv_def (p : EnvelopingPair R A L B) : liftEquiv p =
    RingQuot.liftAlgHom R ⟨preTensorAlgHom p, fun _ _ h ↦ preTensorAlgHom_rel p h⟩ := rfl

@[simp, grind =] theorem liftEquiv_ιA (p : EnvelopingPair R A L B) (a : A) :
    liftEquiv p (ιA R A L a) = p.algHom a := by
  change ((liftEquiv.symm (liftEquiv p)).algHom) a = p.algHom a; rw [_root_.Equiv.symm_apply_apply]

@[simp, grind =] theorem liftEquiv_ιL (p : EnvelopingPair R A L B) (x : L) :
    liftEquiv p (ιL R A L x) = p.lieHom x := by
  change ((liftEquiv.symm (liftEquiv p)).lieHom) x = p.lieHom x; rw [_root_.Equiv.symm_apply_apply]

@[simp, grind =] theorem liftEquiv_comp_ιA (p : EnvelopingPair R A L B) :
    (liftEquiv p).comp (ιA R A L) = p.algHom := AlgHom.ext (liftEquiv_ιA p)

@[simp, grind =] theorem liftEquiv_comp_ιL (p : EnvelopingPair R A L B) :
    (liftEquiv p).toLinearMap.comp (ιL R A L) = p.lieHom := LinearMap.ext (liftEquiv_ιL p)

@[simp, grind =] theorem liftEquiv_symm_algHom (Φ : EnvelopingAlgebra R A L →ₐ[R] B) :
    (liftEquiv.symm Φ).algHom = Φ.comp (ιA R A L) := rfl

@[simp, grind =] theorem liftEquiv_symm_lieHom (Φ : EnvelopingAlgebra R A L →ₐ[R] B) :
    (liftEquiv.symm Φ).lieHom = Φ.toLinearMap.comp (ιL R A L) := rfl

/-- Extensionality for `EnvelopingAlgebra R A L →ₐ[R] B` on `ιA` and `ιL`. -/
@[ext] theorem hom_ext {f g : EnvelopingAlgebra R A L →ₐ[R] B}
    (hA : f.comp (ιA R A L) = g.comp (ιA R A L))
    (hL : f.toLinearMap.comp (ιL R A L) = g.toLinearMap.comp (ιL R A L)) : f = g :=
  liftEquiv.symm.injective <| EnvelopingPair.ext (AlgHom.congr_fun hA) (LinearMap.congr_fun hL)
end Lift
/-- Induction principle for `EnvelopingAlgebra R A L` on `ιA a`, `ιL x`, sums, and products. -/
@[elab_as_elim] theorem induction {motive : EnvelopingAlgebra R A L → Prop}
    (hA : ∀ a : A, motive (ιA R A L a)) (hL : ∀ x : L, motive (ιL R A L x))
    (hadd : ∀ u v, motive u → motive v → motive (u + v))
    (hmul : ∀ u v, motive u → motive v → motive (u * v))
    (w : EnvelopingAlgebra R A L) : motive w := by
  obtain ⟨t, rfl⟩ := mkAlgHom_surjective R A L w
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, ← ιA_algebraMap]; exact hA (algebraMap R A r)
  | ι p => rcases p with ⟨a, x⟩; rw [mkAlgHom_ι_apply]; exact hadd _ _ (hA a) (hL x)
  | mul _ _ ih₁ ih₂ => rw [map_mul]; exact hmul _ _ ih₁ ih₂
  | add _ _ ih₁ ih₂ => rw [map_add]; exact hadd _ _ ih₁ ih₂

/-- `EnvelopingAlgebra R A L` is generated as an `R`-algebra by `Set.range ιA ∪ Set.range ιL`. -/
@[simp] theorem adjoin_range_ιA_union_ιL :
    Algebra.adjoin R (Set.range (ιA R A L) ∪ Set.range (ιL R A L)) = ⊤ :=
  eq_top_iff.mpr fun w _ ↦ induction (fun a ↦ Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩))
    (fun x ↦ Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩)) (fun _ _ ↦ add_mem) (fun _ _ ↦ mul_mem) w
end UniversalProperty

section Functoriality
variable {R A₁ A₂ A₃ L₁ L₂ L₃ : Type*} [CommRing R]
  [CommRing A₁] [Algebra R A₁] [LieRing L₁] [LieAlgebra R L₁] [Module A₁ L₁] [LieRingModule L₁ A₁]
  [CommRing A₂] [Algebra R A₂] [LieRing L₂] [LieAlgebra R L₂] [Module A₂ L₂] [LieRingModule L₂ A₂]
  [CommRing A₃] [Algebra R A₃] [LieRing L₃] [LieAlgebra R L₃] [Module A₃ L₃] [LieRingModule L₃ A₃]
/-- Admissible Rinehart pair into `EnvelopingAlgebra R A₂ L₂` induced by `f : L₁ →ₗ⁅σ⁆ L₂`. -/
def mapPair (σ : A₁ →ₐ[R] A₂) (f : L₁ →ₗ⁅σ⁆ L₂) :
    EnvelopingPair R A₁ L₁ (EnvelopingAlgebra R A₂ L₂) where
  algHom := (ιA R A₂ L₂).comp σ; lieHom := (ιL R A₂ L₂).comp f.toLieHom.toLinearMap
  map_lie' _ _ := by simp
  map_smul_left' _ _ := by simp [f.map_smul_apply]
  comm_apply' _ _ := by simp [← f.apply_lie]

/-- Functorial `R`-algebra homomorphism `V(σ, f) : V(A₁, L₁) →ₐ[R] V(A₂, L₂)`. -/
def map (σ : A₁ →ₐ[R] A₂) (f : L₁ →ₗ⁅σ⁆ L₂) :
    EnvelopingAlgebra R A₁ L₁ →ₐ[R] EnvelopingAlgebra R A₂ L₂ := liftEquiv (mapPair σ f)

/-- Definitional unfolding of `EnvelopingAlgebra.map σ f` as `liftEquiv (mapPair σ f)`. -/
theorem map_def (σ : A₁ →ₐ[R] A₂) (f : L₁ →ₗ⁅σ⁆ L₂) : map σ f = liftEquiv (mapPair σ f) := rfl

@[simp, grind =] theorem map_ιA (σ : A₁ →ₐ[R] A₂) (f : L₁ →ₗ⁅σ⁆ L₂) (a : A₁) :
    map σ f (ιA R A₁ L₁ a) = ιA R A₂ L₂ (σ a) := liftEquiv_ιA (mapPair σ f) a

@[simp, grind =] theorem map_ιL (σ : A₁ →ₐ[R] A₂) (f : L₁ →ₗ⁅σ⁆ L₂) (x : L₁) :
    map σ f (ιL R A₁ L₁ x) = ιL R A₂ L₂ (f x) := liftEquiv_ιL (mapPair σ f) x

@[simp, grind =] theorem map_id :
    map (AlgHom.id R A₁) (Hom.id : L₁ →ₗ⁅AlgHom.id R A₁⁆ L₁) =
      AlgHom.id R (EnvelopingAlgebra R A₁ L₁) :=
  hom_ext (AlgHom.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp)

/-- Functorial composition law for `EnvelopingAlgebra.map`. -/
@[simp, grind =] theorem map_comp {σ₁₂ : A₁ →ₐ[R] A₂} {σ₂₃ : A₂ →ₐ[R] A₃}
    (f : L₁ →ₗ⁅σ₁₂⁆ L₂) (g : L₂ →ₗ⁅σ₂₃⁆ L₃) :
    map (σ₂₃.comp σ₁₂) (f.comp g) = (map σ₂₃ g).comp (map σ₁₂ f) :=
  hom_ext (AlgHom.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp)

/-- Functorial `R`-algebra equivalence `V(A₁, L₁) ≃ₐ[R] V(A₂, L₂)` induced by `e : L₁ ≃ₗ⁅σ⁆ L₂`. -/
def mapEquiv (σ : A₁ ≃ₐ[R] A₂) (e : L₁ ≃ₗ⁅σ⁆ L₂) :
    EnvelopingAlgebra R A₁ L₁ ≃ₐ[R] EnvelopingAlgebra R A₂ L₂ :=
  AlgEquiv.ofAlgHom (map σ.toAlgHom e.toHom) (map σ.symm.toAlgHom e.symm.toHom)
    (by rw [← map_comp]; exact hom_ext (AlgHom.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp))
    (by rw [← map_comp]; exact hom_ext (AlgHom.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp))

/-- The underlying `R`-algebra homomorphism of `mapEquiv σ e` is `map σ.toAlgHom e.toHom`. -/
theorem mapEquiv_def (σ : A₁ ≃ₐ[R] A₂) (e : L₁ ≃ₗ⁅σ⁆ L₂) :
    (mapEquiv σ e).toAlgHom = map σ.toAlgHom e.toHom := rfl

@[simp, grind =] theorem mapEquiv_apply (σ : A₁ ≃ₐ[R] A₂) (e : L₁ ≃ₗ⁅σ⁆ L₂)
    (u : EnvelopingAlgebra R A₁ L₁) : mapEquiv σ e u = map σ.toAlgHom e.toHom u := rfl

@[simp, grind =] theorem mapEquiv_symm (σ : A₁ ≃ₐ[R] A₂) (e : L₁ ≃ₗ⁅σ⁆ L₂) :
    (mapEquiv σ e).symm = mapEquiv σ.symm e.symm := rfl
end Functoriality

section ActionRepresentation
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
/-- Admissible Rinehart pair `(a ↦ mulLeft R a, x ↦ anchor R A L x)` into `Module.End R A`. -/
def actionPair : EnvelopingPair R A L (Module.End R A) where
  algHom := Algebra.lsmul R R A
  lieHom := { toFun := fun x ↦ (anchor R A L x).toLinearMap
              map_add' := fun x y ↦ LinearMap.ext fun b ↦ add_lie x y b
              map_smul' := fun r x ↦ LinearMap.ext fun b ↦ smul_lie r x b }
  map_lie' x y := LinearMap.ext fun b ↦ lie_lie x y b
  map_smul_left' a x := LinearMap.ext fun b ↦ LieRinehartRing.lie_smul_eq_mul a b x
  comm_apply' x a := LinearMap.ext fun b ↦ by
    change ⁅x, a * b⁆ - a * ⁅x, b⁆ = ⁅x, a⁆ * b
    rw [LieRinehartRing.leibniz_mul_right, smul_eq_mul, add_sub_cancel_left]

/-- Canonical action `R`-algebra homomorphism `EnvelopingAlgebra R A L →ₐ[R] Module.End R A`. -/
def actionAlgHom : EnvelopingAlgebra R A L →ₐ[R] Module.End R A := liftEquiv (actionPair R A L)

/-- Definitional unfolding of `actionAlgHom R A L` as `liftEquiv (actionPair R A L)`. -/
theorem actionAlgHom_def : actionAlgHom R A L = liftEquiv (actionPair R A L) := rfl

@[simp, grind =] theorem actionAlgHom_ιA (a b : A) :
    actionAlgHom R A L (ιA R A L a) b = a * b := by
  change (liftEquiv (actionPair R A L) (ιA R A L a)) b = a * b
  rw [liftEquiv_ιA]; exact smul_eq_mul a b

@[simp, grind =] theorem actionAlgHom_ιL (x : L) (b : A) :
    actionAlgHom R A L (ιL R A L x) b = ⁅x, b⁆ := by
  change (liftEquiv (actionPair R A L) (ιL R A L x)) b = ⁅x, b⁆; rw [liftEquiv_ιL]; rfl

/-- Evaluating `actionAlgHom R A L (ιA R A L a)` at `1 : A` recovers `a`. -/
@[grind =] theorem actionAlgHom_ιA_one (a : A) :
    actionAlgHom R A L (ιA R A L a) 1 = a := by rw [actionAlgHom_ιA, mul_one]

/-- Unconditional injectivity of `ιA : A →ₐ[R] EnvelopingAlgebra R A L` over every `CommRing R`. -/
theorem ιA_injective : Function.Injective (ιA R A L) := fun _ _ hab ↦ by
  simpa only [actionAlgHom_ιA_one] using congrArg (fun u ↦ actionAlgHom R A L u 1) hab

@[simp, grind =] theorem ιA_inj {a b : A} : ιA R A L a = ιA R A L b ↔ a = b :=
  (ιA_injective R A L).eq_iff

@[simp, grind =] theorem ιA_eq_zero_iff {a : A} : ιA R A L a = 0 ↔ a = 0 :=
  map_eq_zero_iff (ιA R A L) (ιA_injective R A L)

/-- `EnvelopingAlgebra R A L` is nontrivial if and only if the base ring `A` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (EnvelopingAlgebra R A L) ↔ Nontrivial A := by
  refine ⟨fun hV ↦ ?_, fun _ ↦ (ιA_injective R A L).nontrivial⟩
  rcases exists_pair_ne (EnvelopingAlgebra R A L) with ⟨u, v, huv⟩
  by_contra hnotA; rw [not_nontrivial_iff_subsingleton] at hnotA
  have h10 : (1 : EnvelopingAlgebra R A L) = 0 := by
    rw [← (ιA R A L).map_one, ← (ιA R A L).map_zero, Subsingleton.elim (1 : A) 0]
  exact huv (@Subsingleton.elim _ (subsingleton_of_zero_eq_one h10.symm) u v)

/-- Nontriviality instance on `EnvelopingAlgebra R A L` whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (EnvelopingAlgebra R A L) :=
  (nontrivial_iff R A L).mpr ‹_›
end ActionRepresentation

/-! ### 2. Order filtration, principal-symbol commutativity, and enveloping module dictionary -/

section OrderFiltration
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
/-- Order filtration `F_k V(A, L)` (`F_0 = range ιA`, `F_{k+1} = F_k ⊔ span {u * ιL x}`). -/
def orderFiltration : ℕ → Submodule R (EnvelopingAlgebra R A L)
  | 0 => LinearMap.range (ιA R A L).toLinearMap
  | k + 1 => orderFiltration k ⊔
      Submodule.span R {w | ∃ u ∈ orderFiltration k, ∃ x : L, u * ιL R A L x = w}

/-- Degree-zero order filtration equals `LinearMap.range (ιA R A L).toLinearMap`. -/
theorem orderFiltration_zero :
    orderFiltration R A L 0 = LinearMap.range (ιA R A L).toLinearMap := rfl

/-- Recursive step formula for `orderFiltration R A L (k + 1)`. -/
theorem orderFiltration_succ (k : ℕ) :
    orderFiltration R A L (k + 1) = orderFiltration R A L k ⊔
      Submodule.span R {w | ∃ u ∈ orderFiltration R A L k, ∃ x : L, u * ιL R A L x = w} := rfl
variable {R A L}
@[simp, grind =] theorem mem_orderFiltration_zero {w : EnvelopingAlgebra R A L} :
    w ∈ orderFiltration R A L 0 ↔ ∃ a : A, ιA R A L a = w := Iff.rfl

/-- Every scalar operator `ιA a` has filtration order `0`. -/
theorem ιA_mem_orderFiltration_zero (a : A) : ιA R A L a ∈ orderFiltration R A L 0 := ⟨a, rfl⟩

/-- The multiplicative identity `1` belongs to `orderFiltration R A L 0`. -/
theorem one_mem_orderFiltration_zero :
    (1 : EnvelopingAlgebra R A L) ∈ orderFiltration R A L 0 := ⟨1, (ιA R A L).map_one⟩

/-- Right multiplication by `ιL x` maps `orderFiltration k` into `orderFiltration (k + 1)`. -/
theorem mul_ιL_mem_orderFiltration {k : ℕ} {u : EnvelopingAlgebra R A L}
    (hu : u ∈ orderFiltration R A L k) (x : L) :
    u * ιL R A L x ∈ orderFiltration R A L (k + 1) :=
  Submodule.mem_sup_right <| Submodule.subset_span ⟨u, hu, x, rfl⟩

/-- Every generator `ιL x` belongs to `orderFiltration R A L 1`. -/
theorem ιL_mem_orderFiltration_one (x : L) : ιL R A L x ∈ orderFiltration R A L 1 := by
  simpa only [one_mul] using
    mul_ιL_mem_orderFiltration (R := R) (A := A) (L := L) one_mem_orderFiltration_zero x

/-- The order filtration is monotone with respect to degree `k : ℕ`. -/
theorem orderFiltration_mono : Monotone (orderFiltration R A L) :=
  monotone_nat_of_le_succ fun k ↦ by rw [orderFiltration_succ]; exact le_sup_left

/-- Induction principle for membership in `orderFiltration R A L (k + 1)`. -/
@[elab_as_elim] theorem orderFiltration_succ_induction {k : ℕ}
    {motive : EnvelopingAlgebra R A L → Prop}
    (hbase : ∀ u ∈ orderFiltration R A L k, motive u)
    (hmulL : ∀ u ∈ orderFiltration R A L k, ∀ x : L, motive (u * ιL R A L x))
    (hzero : motive 0) (hadd : ∀ w₁ w₂, motive w₁ → motive w₂ → motive (w₁ + w₂))
    (hsmul : ∀ (r : R) (w), motive w → motive (r • w))
    {w : EnvelopingAlgebra R A L} (hw : w ∈ orderFiltration R A L (k + 1)) : motive w := by
  rw [orderFiltration_succ] at hw; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  refine hadd u v (hbase u hu) (Submodule.span_induction ?_ hzero
    (fun x y _ _ hx hy ↦ hadd x y hx hy) (fun r x _ hx ↦ hsmul r x hx) hv)
  rintro _ ⟨u', hu', x, rfl⟩; exact hmulL u' hu' x

/-- Right multiplication by `ιA a` preserves `orderFiltration R A L k` in every degree `k`. -/
theorem mul_ιA_mem_orderFiltration {k : ℕ} {u : EnvelopingAlgebra R A L}
    (hu : u ∈ orderFiltration R A L k) (a : A) : u * ιA R A L a ∈ orderFiltration R A L k := by
  induction k generalizing u a with
  | zero =>
    obtain ⟨b, rfl⟩ := mem_orderFiltration_zero.mp hu
    rw [← map_mul]; exact ιA_mem_orderFiltration_zero (b * a)
  | succ k ih =>
    refine orderFiltration_succ_induction
      (fun _ hv ↦ orderFiltration_mono (Nat.le_succ k) (ih hv a)) (fun _ hv x ↦ ?_)
      (by rw [zero_mul]; exact zero_mem _) (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
      (fun r _ hw ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hw) hu
    rw [mul_assoc, ιL_mul_ιA, mul_add, ← mul_assoc]
    exact add_mem (mul_ιL_mem_orderFiltration (ih hv a) x)
      (orderFiltration_mono (Nat.le_succ k) (ih hv ⁅x, a⁆))

/-- Left multiplication by `ιA a` preserves `orderFiltration R A L k` in every degree `k`. -/
theorem ιA_mul_mem_orderFiltration {k : ℕ} (a : A) {u : EnvelopingAlgebra R A L}
    (hu : u ∈ orderFiltration R A L k) : ιA R A L a * u ∈ orderFiltration R A L k := by
  induction k generalizing u with
  | zero =>
    obtain ⟨b, rfl⟩ := mem_orderFiltration_zero.mp hu
    rw [← map_mul]; exact ιA_mem_orderFiltration_zero (a * b)
  | succ k ih =>
    exact orderFiltration_succ_induction
      (fun _ hv ↦ orderFiltration_mono (Nat.le_succ k) (ih hv))
      (fun _ hv x ↦ by rw [← mul_assoc]; exact mul_ιL_mem_orderFiltration (ih hv) x)
      (by rw [mul_zero]; exact zero_mem _) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ hw ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hw) hu

/-- Multiplicativity of the order filtration: `F_p * F_q ⊆ F_{p + q}`. -/
theorem mul_mem_orderFiltration {p q : ℕ} {u v : EnvelopingAlgebra R A L}
    (hu : u ∈ orderFiltration R A L p) (hv : v ∈ orderFiltration R A L q) :
    u * v ∈ orderFiltration R A L (p + q) := by
  induction q generalizing v with
  | zero =>
    obtain ⟨a, rfl⟩ := mem_orderFiltration_zero.mp hv
    simpa only [Nat.add_zero] using mul_ιA_mem_orderFiltration hu a
  | succ q ih =>
    exact orderFiltration_succ_induction
      (fun _ hw ↦ orderFiltration_mono (Nat.le_succ (p + q)) (ih hw))
      (fun _ hw x ↦ by
        rw [← mul_assoc, ← Nat.add_assoc]; exact mul_ιL_mem_orderFiltration (ih hw) x)
      (by rw [mul_zero]; exact zero_mem _) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ hw ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hw) hv

/-- Every element of `EnvelopingAlgebra R A L` lies in `orderFiltration R A L k` for some `k`. -/
theorem exists_mem_orderFiltration (w : EnvelopingAlgebra R A L) :
    ∃ k : ℕ, w ∈ orderFiltration R A L k := by
  induction w using induction with
  | hA a => exact ⟨0, ιA_mem_orderFiltration_zero a⟩
  | hL x => exact ⟨1, ιL_mem_orderFiltration_one x⟩
  | hadd _ _ ihu ihv => rcases ihu, ihv with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩; exact ⟨max p q,
      add_mem (orderFiltration_mono (le_max_left p q) hp)
        (orderFiltration_mono (le_max_right p q) hq)⟩
  | hmul _ _ ihu ihv => rcases ihu, ihv with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩; exact ⟨p + q,
      mul_mem_orderFiltration hp hq⟩

/-- Exhaustiveness of the order filtration: `⨆ k : ℕ, orderFiltration R A L k = ⊤`. -/
theorem iSup_orderFiltration_eq_top : (⨆ k : ℕ, orderFiltration R A L k) = ⊤ := by
  rw [eq_top_iff]; intro w _
  obtain ⟨k, hk⟩ := exists_mem_orderFiltration w; exact Submodule.mem_iSup_of_mem k hk

private lemma commutator_right_add_mem {k : ℕ} {w₁ w₂ z : EnvelopingAlgebra R A L}
    (hw₁ : w₁ * z - z * w₁ ∈ orderFiltration R A L k)
    (hw₂ : w₂ * z - z * w₂ ∈ orderFiltration R A L k) :
    (w₁ + w₂) * z - z * (w₁ + w₂) ∈ orderFiltration R A L k := by
  rw [show (w₁ + w₂) * z - z * (w₁ + w₂) = (w₁ * z - z * w₁) + (w₂ * z - z * w₂) by
    rw [add_mul, mul_add]; abel]; exact add_mem hw₁ hw₂

private lemma commutator_right_smul_mem {k : ℕ} (r : R) {w z : EnvelopingAlgebra R A L}
    (hw : w * z - z * w ∈ orderFiltration R A L k) :
    (r • w) * z - z * (r • w) ∈ orderFiltration R A L k := by
  rw [show (r • w) * z - z * (r • w) = r • (w * z - z * w) by
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]]
  exact Submodule.smul_mem _ r hw

private lemma ιA_comm_eq_zero {u v : EnvelopingAlgebra R A L}
    (hu : u ∈ orderFiltration R A L 0) (hv : v ∈ orderFiltration R A L 0) : u * v - v * u = 0 := by
  rcases mem_orderFiltration_zero.mp hu, mem_orderFiltration_zero.mp hv with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  rw [← map_mul, ← map_mul, mul_comm a b, sub_self]

private lemma commutator_ιA_right_mem_orderFiltration :
    ∀ {k : ℕ} {u : EnvelopingAlgebra R A L}, u ∈ orderFiltration R A L (k + 1) → ∀ a : A,
      u * ιA R A L a - ιA R A L a * u ∈ orderFiltration R A L k
  | 0, _, hu, a => orderFiltration_succ_induction
      (fun _ hv ↦ by
        rw [ιA_comm_eq_zero hv (ιA_mem_orderFiltration_zero a)]; exact zero_mem _)
      (fun _ hv x ↦ by
        obtain ⟨b, rfl⟩ := mem_orderFiltration_zero.mp hv
        have hba : ιA R A L a * ιA R A L b = ιA R A L b * ιA R A L a := by
          rw [← map_mul, ← map_mul, mul_comm]
        rw [mul_assoc, ιL_mul_ιA, mul_add, ← mul_assoc, ← hba, mul_assoc, add_sub_cancel_left,
          ← map_mul]; exact ιA_mem_orderFiltration_zero (b * ⁅x, a⁆))
      (by simp) (fun _ _ ↦ commutator_right_add_mem) (fun r _ ↦ commutator_right_smul_mem r) hu
  | k + 1, _, hu, a => by
    refine orderFiltration_succ_induction
      (fun _ hv ↦ orderFiltration_mono (Nat.le_succ k)
        (commutator_ιA_right_mem_orderFiltration hv a)) (fun v hv x ↦ ?_) (by simp)
      (fun _ _ ↦ commutator_right_add_mem) (fun r _ ↦ commutator_right_smul_mem r) hu
    rw [show (v * ιL R A L x) * ιA R A L a - ιA R A L a * (v * ιL R A L x) =
        v * ιA R A L ⁅x, a⁆ + (v * ιA R A L a - ιA R A L a * v) * ιL R A L x by
      rw [mul_assoc, ιL_mul_ιA, mul_add, ← mul_assoc, ← mul_assoc, sub_mul]; abel]
    exact add_mem (mul_ιA_mem_orderFiltration hv ⁅x, a⁆)
      (mul_ιL_mem_orderFiltration (commutator_ιA_right_mem_orderFiltration hv a) x)

private lemma commutator_ιL_right_mem_orderFiltration :
    ∀ {p : ℕ} {u : EnvelopingAlgebra R A L}, u ∈ orderFiltration R A L p → ∀ y : L,
      u * ιL R A L y - ιL R A L y * u ∈ orderFiltration R A L p
  | 0, _, hu, y => by
    obtain ⟨a, rfl⟩ := mem_orderFiltration_zero.mp hu
    rw [← neg_sub, ιL_mul_ιA_sub, ← map_neg]; exact ιA_mem_orderFiltration_zero (-⁅y, a⁆)
  | p + 1, _, hu, y => by
    refine orderFiltration_succ_induction
      (fun _ hv ↦ orderFiltration_mono (Nat.le_succ p)
        (commutator_ιL_right_mem_orderFiltration hv y)) (fun v hv x ↦ ?_) (by simp)
      (fun _ _ ↦ commutator_right_add_mem) (fun r _ ↦ commutator_right_smul_mem r) hu
    rw [show (v * ιL R A L x) * ιL R A L y - ιL R A L y * (v * ιL R A L x) =
        v * ιL R A L ⁅x, y⁆ + (v * ιL R A L y - ιL R A L y * v) * ιL R A L x by
      rw [ιL_lie, mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]; abel]
    exact add_mem (mul_ιL_mem_orderFiltration hv ⁅x, y⁆)
      (mul_ιL_mem_orderFiltration (commutator_ιL_right_mem_orderFiltration hv y) x)

/-- **Principal-symbol commutativity**: for all `p, q : ℕ` with `1 ≤ p + q`, the commutator
`u * v - v * u` of `u ∈ F_p V(A, L)` and `v ∈ F_q V(A, L)` belongs to `F_{p + q - 1} V(A, L)`. -/
theorem commutator_mem_orderFiltration {p q : ℕ} (hpq : 1 ≤ p + q)
    {u v : EnvelopingAlgebra R A L}
    (hu : u ∈ orderFiltration R A L p) (hv : v ∈ orderFiltration R A L q) :
    u * v - v * u ∈ orderFiltration R A L (p + q - 1) := by
  induction q generalizing v with
  | zero =>
    cases p with
    | zero => omega
    | succ p =>
      obtain ⟨a, rfl⟩ := mem_orderFiltration_zero.mp hv
      simpa only [Nat.add_zero, Nat.add_sub_cancel] using
        commutator_ιA_right_mem_orderFiltration hu a
  | succ q ih =>
    rw [show p + (q + 1) - 1 = p + q by omega]
    refine orderFiltration_succ_induction (fun w hw ↦ ?_) (fun w hw y ↦ ?_) (by simp)
      (fun w₁ w₂ hw₁ hw₂ ↦ by
        rw [show u * (w₁ + w₂) - (w₁ + w₂) * u = (u * w₁ - w₁ * u) + (u * w₂ - w₂ * u) by
          rw [mul_add, add_mul]; abel]; exact add_mem hw₁ hw₂)
      (fun r w hw ↦ by
        rw [show u * (r • w) - (r • w) * u = r • (u * w - w * u) by
          rw [mul_smul_comm, smul_mul_assoc, smul_sub]]
        exact Submodule.smul_mem _ r hw) hv
    · by_cases hzero : p + q = 0
      · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
        rw [ιA_comm_eq_zero hu hw]; exact zero_mem _
      · exact orderFiltration_mono (Nat.sub_le (p + q) 1) (ih (by omega) hw)
    · rw [show u * (w * ιL R A L y) - (w * ιL R A L y) * u =
          (u * w - w * u) * ιL R A L y + w * (u * ιL R A L y - ιL R A L y * u) by
        rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]; abel]
      refine add_mem ?_ ?_
      · by_cases hzero : p + q = 0
        · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
          rw [ιA_comm_eq_zero hu hw, zero_mul]; exact zero_mem _
        · rw [← show (p + q - 1) + 1 = p + q by omega]
          exact mul_ιL_mem_orderFiltration (ih (by omega) hw) y
      · rw [Nat.add_comm p q]
        exact mul_mem_orderFiltration hw (commutator_ιL_right_mem_orderFiltration hu y)
end OrderFiltration

section ConnectionRestriction
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M]
/-- Flat `(A, L)`-connection on `M` restricted along `ιL` from an `A`-extending representation
`Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M`. -/
def connectionOfAlgHom (Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M)
    (hΦ : ∀ (a : A) (m : M), Φ (ιA R A L a) m = a • m) : Connection R A L M where
  toLinearMap := Φ.toLinearMap.comp (ιL R A L)
  map_smul_left' a x m := by
    change Φ (ιL R A L (a • x)) m = a • Φ (ιL R A L x) m
    rw [ιL_smul, map_mul, mul_apply_eq_comp, hΦ]
  leibniz' x a m := by
    change Φ (ιL R A L x) (a • m) = ⁅x, a⁆ • m + a • Φ (ιL R A L x) m
    rw [← hΦ a m, ← mul_apply_eq_comp (Φ (ιL R A L x)) (Φ (ιA R A L a)) m, ← map_mul,
      ιL_mul_ιA, map_add, LinearMap.add_apply, map_mul, mul_apply_eq_comp, hΦ, hΦ, add_comm]

@[simp, grind =] theorem connectionOfAlgHom_apply
    (Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M)
    (hΦ : ∀ (a : A) (m : M), Φ (ιA R A L a) m = a • m) (x : L) (m : M) :
    connectionOfAlgHom Φ hΦ x m = Φ (ιL R A L x) m := rfl

/-- Every connection restricted from an `A`-extending representation of `V(A, L)` is flat. -/
theorem isFlat_connectionOfAlgHom (Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M)
    (hΦ : ∀ (a : A) (m : M), Φ (ιA R A L a) m = a • m) : (connectionOfAlgHom Φ hΦ).IsFlat := by
  rw [Connection.isFlat_iff_map_lie]; intro x y m
  simp only [connectionOfAlgHom_apply, ιL_lie, map_sub, map_mul, LinearMap.sub_apply,
    mul_apply_eq_comp]
end ConnectionRestriction

section EnvelopingModuleDictionary
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Admissible Rinehart pair into `Module.End R M` associated to a flat `(A, L)`-connection. -/
def pairOfFlatConnection (conn : Connection R A L M) (hconn : conn.IsFlat) :
    EnvelopingPair R A L (Module.End R M) where
  algHom := Algebra.lsmul R R M; lieHom := conn.toLinearMap
  map_lie' x y := LinearMap.ext fun m ↦ (conn.isFlat_iff_map_lie.mp hconn) x y m
  map_smul_left' a x := LinearMap.ext fun m ↦ conn.map_smul_left a x m
  comm_apply' x a := LinearMap.ext fun m ↦ by
    change conn x (a • m) - a • conn x m = ⁅x, a⁆ • m
    rw [conn.leibniz x a m, add_sub_cancel_right]

/-- **Enveloping module equivalence**: flat `(A, L)`-connections on `M` correspond bijectively to
`A`-extending `R`-algebra representations `EnvelopingAlgebra R A L →ₐ[R] Module.End R M`. -/
def flatConnectionEquivAlgHom :
    {conn : Connection R A L M // conn.IsFlat} ≃
      {Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M //
        ∀ (a : A) (m : M), Φ (ιA R A L a) m = a • m} where
  toFun conn := ⟨liftEquiv (pairOfFlatConnection conn.val conn.property), fun a m ↦ by
    change (liftEquiv (pairOfFlatConnection conn.val conn.property) (ιA R A L a)) m = a • m
    rw [liftEquiv_ιA]; rfl⟩
  invFun Φ := ⟨connectionOfAlgHom Φ.val Φ.property, isFlat_connectionOfAlgHom Φ.val Φ.property⟩
  left_inv conn := Subtype.ext <| Connection.ext fun x m ↦ by
    change (liftEquiv (pairOfFlatConnection conn.val conn.property) (ιL R A L x)) m = conn.val x m
    rw [liftEquiv_ιL]; rfl
  right_inv Φ := Subtype.ext <| hom_ext
    (AlgHom.ext fun a ↦ LinearMap.ext fun m ↦ by
      change (liftEquiv (pairOfFlatConnection _ _) (ιA R A L a)) m = Φ.val (ιA R A L a) m
      rw [liftEquiv_ιA, Φ.property a m]; rfl)
    (LinearMap.ext fun x ↦ LinearMap.ext fun m ↦ by
      change (liftEquiv (pairOfFlatConnection _ _) (ιL R A L x)) m = Φ.val (ιL R A L x) m
      rw [liftEquiv_ιL]; rfl)

/-- Definitional unfolding of `(flatConnectionEquivAlgHom conn).1` via `liftEquiv`. -/
theorem flatConnectionEquivAlgHom_def (conn : {conn : Connection R A L M // conn.IsFlat}) :
    (flatConnectionEquivAlgHom conn).val =
        liftEquiv (pairOfFlatConnection conn.val conn.property) := rfl

@[simp, grind =] theorem flatConnectionEquivAlgHom_apply_ιA
    (conn : {conn : Connection R A L M // conn.IsFlat}) (a : A) (m : M) :
    (flatConnectionEquivAlgHom conn).val (ιA R A L a) m = a • m := by
  rw [flatConnectionEquivAlgHom_def, liftEquiv_ιA]; rfl

@[simp, grind =] theorem flatConnectionEquivAlgHom_apply_ιL
    (conn : {conn : Connection R A L M // conn.IsFlat}) (x : L) (m : M) :
    (flatConnectionEquivAlgHom conn).val (ιL R A L x) m = conn.val x m := by
  rw [flatConnectionEquivAlgHom_def, liftEquiv_ιL]; rfl

@[simp, grind =] theorem flatConnectionEquivAlgHom_symm_apply
    (Φ : {Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M //
      ∀ (a : A) (m : M), Φ (ιA R A L a) m = a • m}) (x : L) (m : M) :
    (flatConnectionEquivAlgHom.symm Φ).val x m = Φ.val (ιL R A L x) m :=
  connectionOfAlgHom_apply Φ.val Φ.property x m
end EnvelopingModuleDictionary

/-! ### 3. Classical Lie enveloping and differential-operator Ore extension isomorphisms -/

section TrivialSpecialization
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R g : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
/-- Admissible Rinehart pair from `(R, R, Trivial R g)` into `UniversalEnvelopingAlgebra R g`. -/
def trivialToUniversalPair :
    EnvelopingPair R R (Trivial R g) (UniversalEnvelopingAlgebra R g) :=
  EnvelopingPair.ofLieHom (Algebra.ofId R (UniversalEnvelopingAlgebra R g))
    ((UniversalEnvelopingAlgebra.ι R).comp (Trivial.lieEquiv (R := R) (g := g)).symm.toLieHom)
    (fun _ _ ↦ by simp [Algebra.smul_def])
    (fun _ _ ↦ by simp [Algebra.commutes])

/-- Canonical `R`-algebra isomorphism identifying `EnvelopingAlgebra R R (Trivial R g)` with
Mathlib's `UniversalEnvelopingAlgebra R g`. -/
def trivialAlgEquiv :
    EnvelopingAlgebra R R (Trivial R g) ≃ₐ[R] UniversalEnvelopingAlgebra R g :=
  AlgEquiv.ofAlgHom (liftEquiv (trivialToUniversalPair R g))
    (UniversalEnvelopingAlgebra.lift R
      ((ιLLieHom R R (Trivial R g)).comp (Trivial.lieEquiv (R := R) (g := g)).toLieHom))
    (UniversalEnvelopingAlgebra.hom_ext R <| LieHom.ext fun x ↦ by
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
        AlgHom.id_apply, UniversalEnvelopingAlgebra.lift_ι_apply, ιLLieHom_apply, liftEquiv_ιL]
      exact congrArg (UniversalEnvelopingAlgebra.ι R)
        ((Trivial.lieEquiv (R := R) (g := g)).symm_apply_apply x))
    (hom_ext
      (AlgHom.ext fun r ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, liftEquiv_ιA]
        exact ((UniversalEnvelopingAlgebra.lift R _).commutes r).trans
          (ιA_algebraMap (L := Trivial R g) r).symm)
      (LinearMap.ext fun u ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AlgHom.id_apply, liftEquiv_ιL]
        exact (UniversalEnvelopingAlgebra.lift_ι_apply R _ _).trans <| by simp))

@[simp, grind =] theorem trivialAlgEquiv_ιA (r : R) :
    trivialAlgEquiv R g (ιA R R (Trivial R g) r) =
      algebraMap R (UniversalEnvelopingAlgebra R g) r := by
  change liftEquiv (trivialToUniversalPair R g) (ιA R R (Trivial R g) r) = _
  rw [liftEquiv_ιA]; rfl

@[simp, grind =] theorem trivialAlgEquiv_ιL (u : Trivial R g) :
    trivialAlgEquiv R g (ιL R R (Trivial R g) u) = UniversalEnvelopingAlgebra.ι R u.toLie := by
  change liftEquiv (trivialToUniversalPair R g) (ιL R R (Trivial R g) u) = _
  rw [liftEquiv_ιL]; rfl

/-- Evaluating `(trivialAlgEquiv R g).symm` on `UniversalEnvelopingAlgebra.ι R x`. -/
@[grind =] theorem trivialAlgEquiv_symm_ι (x : g) :
    (trivialAlgEquiv R g).symm (UniversalEnvelopingAlgebra.ι R x) =
      ιL R R (Trivial R g) (Trivial.lieEquiv (R := R) x) :=
  (trivialAlgEquiv R g).injective <| by
    rw [AlgEquiv.apply_symm_apply, trivialAlgEquiv_ιL, Trivial.lieEquiv_apply, Trivial.toLie_mk]

@[simp, grind =] theorem trivialAlgEquiv_symm_mkAlgHom_ι (x : g) :
    (trivialAlgEquiv R g).symm (UniversalEnvelopingAlgebra.mkAlgHom R g (TensorAlgebra.ι R x)) =
      ιL R R (Trivial R g) (Trivial.lieEquiv (R := R) x) := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using trivialAlgEquiv_symm_ι R g x
end TrivialSpecialization
end EnvelopingAlgebra

section OreSpecialization
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

namespace EnvelopingAlgebra
/-- `R`-linear map `Action A (derivationLineLieHom D) →ₗ[R] A[X; id, D]` (`a ⊗ r ↦ r • C a * X`). -/
noncomputable def oreLieLinearMap (D : Derivation R A A) :
    Action A (derivationLineLieHom D) →ₗ[R]
      TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation :=
  (TensorProduct.lift
    { toFun := fun a ↦ LinearMap.toSpanSingleton R _
        (TauCeti.OreExtension.C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation) a *
          TauCeti.OreExtension.X)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul, smul_add]
      map_smul' := fun r _ ↦ LinearMap.ext fun s ↦ by simp [smul_comm s r] }).comp
    (Action.ofTensorLinearEquiv (α := derivationLineLieHom D)).symm.toLinearMap

@[simp, grind =] theorem oreLieLinearMap_tmul (D : Derivation R A A) (a : A) (r : R) :
    oreLieLinearMap D (Action.tmul (α := derivationLineLieHom D) a r) =
      r • (TauCeti.OreExtension.C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation) a *
        TauCeti.OreExtension.X) := by
  rw [oreLieLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Action.ofTensorLinearEquiv_symm_apply, Action.toTensor_tmul, TensorProduct.lift.tmul]
  exact LinearMap.toSpanSingleton_apply R _ _ r

private lemma oreLieLinearMap_tmul_eq_C_mul_X (D : Derivation R A A) (a : A) (r : R) :
    oreLieLinearMap D (Action.tmul (α := derivationLineLieHom D) a r) =
      TauCeti.OreExtension.C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation) (r • a) *
        TauCeti.OreExtension.X := by rw [oreLieLinearMap_tmul, map_smul, smul_mul_assoc]

/-- Admissible Rinehart pair from `(R, A, Action A (derivationLineLieHom D))` into `A[X; id, D]`. -/
noncomputable def actionDerivationToOrePair (D : Derivation R A A) :
    EnvelopingPair R A (Action A (derivationLineLieHom D))
      (TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) where
  algHom := TauCeti.OreExtension.CAlgHom (σ := AlgHom.id R A) (δ := D.toSigmaDerivation)
  lieHom := oreLieLinearMap D
  map_lie' u v := by
    induction u using Action.induction_on with
    | add _ _ ih₁ ih₂ => simp only [add_lie, map_add, ih₁, ih₂, add_mul, mul_add]; abel
    | tmul_mem a r =>
      induction v using Action.induction_on with
      | add _ _ ih₁ ih₂ => simp only [lie_add, map_add, ih₁, ih₂, mul_add, add_mul]; abel
      | tmul_mem b s =>
        simp only [Action.lie_tmul, show ⁅r, s⁆ = 0 by rw [Ring.lie_def, mul_comm, sub_self],
          map_zero, zero_add, map_sub, derivationLineLieHom_apply]
        rw [oreLieLinearMap_tmul_eq_C_mul_X, oreLieLinearMap_tmul_eq_C_mul_X,
          oreLieLinearMap_tmul_eq_C_mul_X, oreLieLinearMap_tmul_eq_C_mul_X]
        let C₀ := TauCeti.OreExtension.C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation)
        let X₀ := TauCeti.OreExtension.X (σ := AlgHom.id R A) (δ := D.toSigmaDerivation)
        have hprod : ∀ c d : A, (C₀ c * X₀) * (C₀ d * X₀) =
            C₀ (c * d) * (X₀ * X₀) + C₀ (c * D d) * X₀ := fun c d ↦ by
          have hXC : X₀ * C₀ d = C₀ d * X₀ + C₀ (D d) := by
            simpa [C₀, X₀] using
              TauCeti.OreExtension.X_mul_C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation) d
          calc (C₀ c * X₀) * (C₀ d * X₀) = C₀ c * ((X₀ * C₀ d) * X₀) := by simp only [mul_assoc]
            _ = C₀ c * ((C₀ d * X₀ + C₀ (D d)) * X₀) := by rw [hXC]
            _ = C₀ (c * d) * (X₀ * X₀) + C₀ (c * D d) * X₀ := by
              simp only [C₀, add_mul, mul_add, ← mul_assoc, TauCeti.OreExtension.C_mul]
        change C₀ (s • (a * r • D b)) * X₀ - C₀ (r • (b * s • D a)) * X₀ =
          (C₀ (r • a) * X₀) * (C₀ (s • b) * X₀) - (C₀ (s • b) * X₀) * (C₀ (r • a) * X₀)
        rw [hprod (r • a) (s • b), hprod (s • b) (r • a), mul_comm (s • b) (r • a),
          show s • (a * r • D b) = (r • a) * D (s • b) by
            rw [Derivation.map_smul, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_comm s r],
          show r • (b * s • D a) = (s • b) * D (r • a) by
            rw [Derivation.map_smul, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_comm r s]]
        abel
  map_smul_left' c u := by
    induction u using Action.induction_on with
    | add _ _ ih₁ ih₂ => simp only [smul_add, map_add, ih₁, ih₂, mul_add]
    | tmul_mem a r =>
      rw [Action.smul_tmul, TauCeti.OreExtension.CAlgHom_eq_C, oreLieLinearMap_tmul_eq_C_mul_X,
        oreLieLinearMap_tmul_eq_C_mul_X, ← mul_assoc, ← TauCeti.OreExtension.C_mul, mul_smul_comm]
  comm_apply' u c := by
    induction u using Action.induction_on with
    | add _ _ ih₁ ih₂ => simp only [add_lie, map_add, ← ih₁, ← ih₂, add_mul, mul_add]; abel
    | tmul_mem a r =>
      rw [Action.lie_apply_tmul, derivationLineLieHom_apply, TauCeti.OreExtension.CAlgHom_eq_C,
        TauCeti.OreExtension.CAlgHom_eq_C, oreLieLinearMap_tmul_eq_C_mul_X]
      let C₀ := TauCeti.OreExtension.C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation)
      let X₀ := TauCeti.OreExtension.X (σ := AlgHom.id R A) (δ := D.toSigmaDerivation)
      change (C₀ (r • a) * X₀) * C₀ c - C₀ c * (C₀ (r • a) * X₀) = C₀ (a * r • D c)
      have hXC : X₀ * C₀ c = C₀ c * X₀ + C₀ (D c) := by
        simpa [C₀, X₀] using
          TauCeti.OreExtension.X_mul_C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation) c
      have hcommC : C₀ c * C₀ (r • a) = C₀ (r • a) * C₀ c := by
        simp only [C₀, ← TauCeti.OreExtension.C_mul, mul_comm c (r • a)]
      rw [mul_assoc, hXC, mul_add, ← mul_assoc, ← hcommC, mul_assoc, add_sub_cancel_left,
        ← TauCeti.OreExtension.C_mul, smul_mul_assoc, mul_smul_comm]

/-- Canonical `R`-algebra isomorphism identifying `V(A, Action A (derivationLineLieHom D))` with
`TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation`. -/
noncomputable def actionDerivationOreAlgEquiv (D : Derivation R A A) :
    EnvelopingAlgebra R A (Action A (derivationLineLieHom D)) ≃ₐ[R]
      TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation :=
  let xGen : EnvelopingAlgebra R A (Action A (derivationLineLieHom D)) :=
    ιL R A (Action A (derivationLineLieHom D)) (Action.tmul (α := derivationLineLieHom D) 1 1)
  have hOre : ∀ a : A, xGen * ιA R A (Action A (derivationLineLieHom D)) a =
      ιA R A (Action A (derivationLineLieHom D)) (AlgHom.id R A a) * xGen +
        ιA R A (Action A (derivationLineLieHom D)) (D.toSigmaDerivation a) := fun a ↦ by
    simp only [xGen, ιL_mul_ιA, Action.lie_apply_tmul, derivationLineLieHom_apply, one_mul,
      one_smul, AlgHom.id_apply, Derivation.toSigmaDerivation_apply]
  AlgEquiv.ofAlgHom (liftEquiv (actionDerivationToOrePair D))
    (TauCeti.OreExtension.liftAlgHom (ιA R A (Action A (derivationLineLieHom D))) xGen hOre)
    (TauCeti.OreExtension.algHom_ext
      (fun a ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, TauCeti.OreExtension.liftAlgHom_C,
          liftEquiv_ιA]; exact TauCeti.OreExtension.CAlgHom_eq_C a)
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, TauCeti.OreExtension.liftAlgHom_X, xGen,
            liftEquiv_ιL]
          change oreLieLinearMap D (Action.tmul (α := derivationLineLieHom D) 1 1) = _
          rw [oreLieLinearMap_tmul, one_smul, TauCeti.OreExtension.C_one, one_mul]))
    (hom_ext
      (AlgHom.ext fun a ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, liftEquiv_ιA]
        rw [show (actionDerivationToOrePair D).algHom a = TauCeti.OreExtension.C a from
          TauCeti.OreExtension.CAlgHom_eq_C a, TauCeti.OreExtension.liftAlgHom_C])
      (LinearMap.ext fun u ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AlgHom.id_apply, liftEquiv_ιL]
        rw [show (actionDerivationToOrePair D).lieHom = oreLieLinearMap D from rfl]
        induction u using Action.induction_on with
        | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
        | tmul_mem b r =>
          rw [oreLieLinearMap_tmul_eq_C_mul_X, map_mul, TauCeti.OreExtension.liftAlgHom_C,
            TauCeti.OreExtension.liftAlgHom_X]
          change ιA R A _ (r • b) * xGen = ιL R A _ (Action.tmul b r)
          rw [← ιL_smul, Action.smul_tmul, mul_one, LinearMap.map_smul, LinearMap.smul_apply,
            ← LinearMap.map_smul, smul_eq_mul, mul_one]))

@[simp, grind =] theorem actionDerivationOreAlgEquiv_ιA (D : Derivation R A A) (a : A) :
    actionDerivationOreAlgEquiv D (ιA R A (Action A (derivationLineLieHom D)) a) =
      TauCeti.OreExtension.C a := by
  change liftEquiv (actionDerivationToOrePair D) (ιA R A _ a) = _
  rw [liftEquiv_ιA]; exact TauCeti.OreExtension.CAlgHom_eq_C a

@[simp, grind =] theorem actionDerivationOreAlgEquiv_ιL_tmul (D : Derivation R A A) (a : A)
    (r : R) : actionDerivationOreAlgEquiv D (ιL R A (Action A (derivationLineLieHom D))
      (Action.tmul (α := derivationLineLieHom D) a r)) =
      r • (TauCeti.OreExtension.C a * TauCeti.OreExtension.X) := by
  change liftEquiv (actionDerivationToOrePair D) (ιL R A _ (Action.tmul a r)) = _
  rw [liftEquiv_ιL]; exact oreLieLinearMap_tmul D a r

@[simp, grind =] theorem actionDerivationOreAlgEquiv_symm_C (D : Derivation R A A) (a : A) :
    (actionDerivationOreAlgEquiv D).symm (TauCeti.OreExtension.C a) =
      ιA R A (Action A (derivationLineLieHom D)) a :=
  (actionDerivationOreAlgEquiv D).injective <| by
    rw [AlgEquiv.apply_symm_apply, actionDerivationOreAlgEquiv_ιA]

@[simp, grind =] theorem actionDerivationOreAlgEquiv_symm_X (D : Derivation R A A) :
    (actionDerivationOreAlgEquiv D).symm TauCeti.OreExtension.X =
      ιL R A (Action A (derivationLineLieHom D)) (Action.tmul (α := derivationLineLieHom D) 1 1) :=
  (actionDerivationOreAlgEquiv D).injective <| by
    rw [AlgEquiv.apply_symm_apply, actionDerivationOreAlgEquiv_ιL_tmul, one_smul,
      TauCeti.OreExtension.C_one, one_mul]

/-- Unconditional injectivity of `ιL` for `Action A (derivationLineLieHom D)`. -/
theorem ιL_actionDerivation_injective (D : Derivation R A A) :
    Function.Injective (ιL R A (Action A (derivationLineLieHom D))) := by
  let proj₁ : Action A (derivationLineLieHom D) →ₗ[R] A :=
    ((TensorProduct.rid R A).toLinearMap).comp
      (Action.ofTensorLinearEquiv (α := derivationLineLieHom D)).symm.toLinearMap
  have hret : ∀ u : Action A (derivationLineLieHom D),
      Action.tmul (α := derivationLineLieHom D) (proj₁ u) 1 = u := fun u ↦ by
    induction u using Action.induction_on with
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
    | tmul_mem a r =>
      have hp : proj₁ (Action.tmul (α := derivationLineLieHom D) a r) = r • a := by
        simp only [proj₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Action.ofTensorLinearEquiv_symm_apply, Action.toTensor_tmul, TensorProduct.rid_tmul]
      rw [hp, LinearMap.map_smul, LinearMap.smul_apply, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  have hcoeff : ∀ u : Action A (derivationLineLieHom D),
      TauCeti.OreExtension.coeff
        (actionDerivationOreAlgEquiv D (ιL R A (Action A (derivationLineLieHom D)) u)) 1 =
          proj₁ u := fun u ↦ by
    conv_lhs => rw [← hret u]
    rw [actionDerivationOreAlgEquiv_ιL_tmul, one_smul, ← pow_one TauCeti.OreExtension.X,
      TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]; simp
  intro u v huv
  have h1 := congrArg (fun w ↦ TauCeti.OreExtension.coeff (actionDerivationOreAlgEquiv D w) 1) huv
  rw [hcoeff u, hcoeff v] at h1; rw [← hret u, ← hret v, h1]

/-- Left `A`-module structure on `EnvelopingAlgebra R A L` induced by `ιA : A →ₐ[R] V(A, L)`. -/
@[instance_reducible] def leftBaseModule (L : Type*)
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] :
    Module A (EnvelopingAlgebra R A L) :=
  Module.compHom (EnvelopingAlgebra R A L) (ιA R A L).toRingHom
section LeftBaseBasis
attribute [local instance] leftBaseModule
/-- Left `A`-linear equivalence between `V(A, Action A (derivationLineLieHom D))` and
`TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation`. -/
noncomputable def actionDerivationOreALinearEquiv (D : Derivation R A A) :
    EnvelopingAlgebra R A (Action A (derivationLineLieHom D)) ≃ₗ[A]
      TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation where
  toFun := actionDerivationOreAlgEquiv D; invFun := (actionDerivationOreAlgEquiv D).symm
  left_inv := (actionDerivationOreAlgEquiv D).left_inv
  right_inv := (actionDerivationOreAlgEquiv D).right_inv
  map_add' := map_add (actionDerivationOreAlgEquiv D)
  map_smul' a u := by
    change actionDerivationOreAlgEquiv D (ιA R A _ a * u) = a • actionDerivationOreAlgEquiv D u
    rw [map_mul, actionDerivationOreAlgEquiv_ιA, ← TauCeti.OreExtension.smul_eq_C_mul]

/-- Free left `A`-module basis `(ιL (Action.tmul 1 1)) ^ n` of `V(A, L_D)`. -/
noncomputable def actionDerivationBasis (D : Derivation R A A) :
    Module.Basis ℕ A (EnvelopingAlgebra R A (Action A (derivationLineLieHom D))) :=
  (TauCeti.OreExtension.monomialBasis
    (σ := AlgHom.id R A) (δ := D.toSigmaDerivation)).map (actionDerivationOreALinearEquiv D).symm

@[simp] theorem actionDerivationBasis_apply (D : Derivation R A A) (n : ℕ) :
    actionDerivationBasis D n =
      (ιL R A (Action A (derivationLineLieHom D))
        (Action.tmul (α := derivationLineLieHom D) 1 1)) ^ n := by
  rw [actionDerivationBasis, Module.Basis.map_apply]
  change (actionDerivationOreAlgEquiv D).symm (TauCeti.OreExtension.monomialBasis n) = _
  rw [TauCeti.OreExtension.monomialBasis_apply, ← TauCeti.OreExtension.X_pow_eq_monomial,
    map_pow, actionDerivationOreAlgEquiv_symm_X]
end LeftBaseBasis
end EnvelopingAlgebra
end OreSpecialization

/-! ### `[Nontrivial R]` noncommutativity witnesses -/

namespace EnvelopingAlgebra
section NoncommutativityWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Over `[Nontrivial R]`, `ιL (1 ⊗ 1)` and `ιA Polynomial.X` do not commute in `V(R[X], L_D)`. -/
theorem mul_ne_mul_polynomialDerivative (R : Type*) [CommRing R] [Nontrivial R] :
    let L_T := Action (Polynomial R) (derivationLineLieHom (Polynomial.derivative' (R := R)))
    ιL R (Polynomial R) L_T (Action.tmul (α := derivationLineLieHom _) 1 1) *
        ιA R (Polynomial R) L_T Polynomial.X ≠
      ιA R (Polynomial R) L_T Polynomial.X *
        ιL R (Polynomial R) L_T (Action.tmul (α := derivationLineLieHom _) 1 1) := fun hcomm ↦ by
  have hsub := sub_eq_zero.mpr hcomm
  rw [ιL_mul_ιA_sub, Action.lie_apply_tmul, derivationLineLieHom_apply, one_mul, one_smul,
    Polynomial.derivative'_apply, Polynomial.derivative_X, map_one] at hsub
  exact one_ne_zero hsub

/-- Over `[Nontrivial R]`, `V(R[X], Action R[X] (derivationLineLieHom d/dX))` is noncommutative. -/
theorem exists_mul_ne_mul_polynomialDerivative (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ u v : EnvelopingAlgebra R (Polynomial R)
      (Action (Polynomial R) (derivationLineLieHom (Polynomial.derivative' (R := R)))),
      u * v ≠ v * u :=
  ⟨_, _, mul_ne_mul_polynomialDerivative R⟩
end NoncommutativityWitnesses
end EnvelopingAlgebra
end LieRinehartAlgebra
