module

public import PaperLib.Algebra.Bialgebra.ComoduleAlgebra
public import PaperLib.Algebra.Coalgebra.LeftCoideal
public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.Canonical
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Left Comodule Algebras, Hopf Bi-Galois Objects, Cotensor Products, and Character Evaluation

This module develops foundational Hopf-algebraic infrastructure for left comodule algebras,
bicomodule algebras, right and left Hopf Galois objects, cleftness, $(L, K)$-Hopf bi-Galois
objects, the right Miyashita–Ulbrich action, cotensor products, and character-evaluation maps on
right comodule algebras:

1. **Left comodule algebras and bicomodule algebras**: `Coalgebra.LeftComoduleAlgebra` extends
   `Coalgebra.LeftComodule` with unitality and multiplicativity (`lcoactAlgHom`, `leftCoinvariants`,
   `instSelf`, `leftCoinvariants_self_eq_bot`, `leftTotalCanonicalMap`); `Coalgebra.Bicomodule` and
   `Coalgebra.BicomoduleAlgebra` package commuting left/right coactions with self-instances.
2. **Hopf Galois objects, cleftness, and bi-Galois objects**: `IsRightHopfGaloisObject` (with
   `toIsBalancedHopfGalois`), `IsLeftHopfGaloisObject`, `IsCleft`, `IsBiGaloisObject`, and
   regular self-theorems for every nontrivial Hopf algebra $K$.
3. **Right Miyashita–Ulbrich action**: `galoisInv` ($h \mapsto h^{[1]} \otimes h^{[2]}$) and
   `miyashitaUlbrich` ($a \leftharpoonup h = h^{[1]} a h^{[2]}$), recovering the right adjoint
   action on $K$ (`miyashitaUlbrich_self_eq_rightAdjoint`).
4. **Cotensor product**: `Coalgebra.cotensorProduct` ($V \square_K W$),
   `Coalgebra.cotensorProductSubalgebra`, and the canonical unitor `Coalgebra.cotensorSelfEquiv`.
5. **Character evaluation and comodule-algebra quotients**: `charEval`, `charEvalEquiv`,
   `kerSubcomodule`, `ker_charEval_le_ker`, `le_ker_charEval_of_subcomodule`,
   `isRightCoideal_range_charEval`, `quotientMkHom` (over `TauCeti.ComoduleAlgebra.quotient`),
   `Hom.instComoduleAlgebraRange`, and the First Isomorphism Theorem `Hom.quotientKerEquivRange`.
6. **Non-vacuity witnesses**: positive and negative `[Nontrivial]` witnesses on
   `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` versus trivial `ℚ`.

## Main declarations

- `Coalgebra.LeftComoduleAlgebra`, `lcoactAlgHom`, `leftCoinvariants`,
  `leftCoinvariants_self_eq_bot`, `leftTotalCanonicalMap`, `Coalgebra.Bicomodule`,
  `Coalgebra.BicomoduleAlgebra`.
- `TauCeti.ComoduleAlgebra.IsRightHopfGaloisObject`, `toIsBalancedHopfGalois`,
  `Coalgebra.LeftComoduleAlgebra.IsLeftHopfGaloisObject`, `IsCleft`, `IsBiGaloisObject`,
  `isRightHopfGaloisObject_self`, `isLeftHopfGaloisObject_self`, `isBiGaloisObject_self`,
  `isCleft_self`.
- `TauCeti.ComoduleAlgebra.galoisInv`, `miyashitaUlbrich`, `miyashitaUlbrich_self_eq_rightAdjoint`.
- `Coalgebra.cotensorProduct`, `Coalgebra.cotensorProductSubalgebra`, `Coalgebra.cotensorSelfEquiv`.
- `TauCeti.ComoduleAlgebra.charEval`, `charEvalEquiv`, `kerSubcomodule`, `ker_charEval_le_ker`,
  `le_ker_charEval_of_subcomodule`, `isRightCoideal_range_charEval`, `quotientMkHom`,
  `Hom.instComoduleAlgebraRange`, `Hom.quotientKerEquivRange`.
- Witnesses: `zmod2Rat_biGalois_and_cleft_witness`, `trivial_rat_not_rightHopfGalois_witness`.
-/

public section

open scoped TensorProduct Coalgebra

/-! ### 1. Left comodule algebras and bicomodule algebras -/

namespace Coalgebra

universe u v w x

/-- A left **comodule algebra** over an `R`-bialgebra `L`: an `R`-algebra `A` with a left
`L`-comodule structure whose coaction `lcoact` is unital and multiplicative. -/
class LeftComoduleAlgebra (R : Type u) (L : Type v) (A : Type w) [CommSemiring R] [Semiring L]
    [Bialgebra R L] [Semiring A] [Algebra R A] extends LeftComodule R L A where
  /-- The left coaction preserves `1`. -/
  lcoact_one : lcoact (1 : A) = 1
  /-- The left coaction preserves multiplication. -/
  lcoact_mul (a b : A) : lcoact (a * b) = lcoact a * lcoact b

namespace LeftComoduleAlgebra

attribute [simp] lcoact_one lcoact_mul

section Semiring

variable (R : Type u) (L : Type v) (A : Type w) [CommSemiring R] [Semiring L] [Bialgebra R L]
  [Semiring A] [Algebra R A] [LeftComoduleAlgebra R L A]

/-- The left coaction of a left comodule algebra, bundled as an `R`-algebra homomorphism
`A →ₐ[R] L ⊗[R] A`. -/
noncomputable def lcoactAlgHom : A →ₐ[R] L ⊗[R] A :=
  AlgHom.ofLinearMap (LeftComodule.lcoact (R := R) (C := L) (M := A)) lcoact_one lcoact_mul

/-- Definitional unfolding of `LeftComoduleAlgebra.lcoactAlgHom`. -/
theorem lcoactAlgHom_def :
    lcoactAlgHom R L A =
      AlgHom.ofLinearMap (LeftComodule.lcoact (R := R) (C := L) (M := A)) lcoact_one lcoact_mul :=
  (rfl)

variable {R L A} in
@[simp, grind =] theorem lcoactAlgHom_apply (a : A) :
    lcoactAlgHom R L A a = LeftComodule.lcoact (R := R) (C := L) a := (rfl)

@[simp] theorem toLinearMap_lcoactAlgHom :
    (lcoactAlgHom R L A).toLinearMap = LeftComodule.lcoact (R := R) (C := L) (M := A) := (rfl)

variable {R L A} in
@[simp] theorem lcoact_algebraMap (r : R) :
    LeftComodule.lcoact (R := R) (C := L) (algebraMap R A r) =
      (1 : L) ⊗ₜ[R] algebraMap R A r := by
  rw [← lcoactAlgHom_apply, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.smul_tmul,
    ← Algebra.algebraMap_eq_smul_one]

/-- The **left coinvariants** $^{\mathrm{co}\,L} A = \{a \in A \mid \lambda(a) = 1 \otimes a\}$ of
a left `L`-comodule algebra `A`, defined as the equalizer of `lcoactAlgHom` and `includeRight`. -/
noncomputable def leftCoinvariants : Subalgebra R A :=
  AlgHom.equalizer (lcoactAlgHom R L A) Algebra.TensorProduct.includeRight

/-- Definitional unfolding of `LeftComoduleAlgebra.leftCoinvariants`. -/
theorem leftCoinvariants_def :
    leftCoinvariants R L A =
      AlgHom.equalizer (lcoactAlgHom R L A) Algebra.TensorProduct.includeRight := (rfl)

variable {R L A} in
@[simp, grind =] theorem mem_leftCoinvariants {a : A} :
    a ∈ leftCoinvariants R L A ↔
      LeftComodule.lcoact (R := R) (C := L) a = (1 : L) ⊗ₜ[R] a := by
  simp [leftCoinvariants_def, AlgHom.mem_equalizer]

/-- The **left total canonical map** `A ⊗[R] A →ₗ[R] L ⊗[R] A` sending
`a ⊗ₜ[R] b ↦ lcoact a * (1 ⊗ₜ[R] b)`. -/
noncomputable def leftTotalCanonicalMap : A ⊗[R] A →ₗ[R] L ⊗[R] A :=
  LinearMap.mul' R (L ⊗[R] A) ∘ₗ
    _root_.TensorProduct.map (LeftComodule.lcoact (R := R) (C := L) (M := A))
      (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := A)).toLinearMap

/-- Definitional unfolding of `LeftComoduleAlgebra.leftTotalCanonicalMap`. -/
theorem leftTotalCanonicalMap_def :
    leftTotalCanonicalMap R L A =
      LinearMap.mul' R (L ⊗[R] A) ∘ₗ
        _root_.TensorProduct.map (LeftComodule.lcoact (R := R) (C := L) (M := A))
          (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := A)).toLinearMap := (rfl)

variable {R L A} in
@[simp, grind =] theorem leftTotalCanonicalMap_tmul (a b : A) :
    leftTotalCanonicalMap R L A (a ⊗ₜ[R] b) =
      LeftComodule.lcoact (R := R) (C := L) a * ((1 : L) ⊗ₜ[R] b) := (rfl)

end Semiring

section RegularSelf

variable (R : Type u) (L : Type v) [CommSemiring R] [Semiring L] [Bialgebra R L]

/-- Every `R`-bialgebra `L` is a left `L`-comodule algebra over itself via comultiplication. -/
instance instSelf : LeftComoduleAlgebra R L L where
  toLeftComodule := LeftComodule.instSelf
  lcoact_one := Bialgebra.comul_one
  lcoact_mul := Bialgebra.comul_mul

@[simp] theorem lcoactAlgHom_self : lcoactAlgHom R L L = Bialgebra.comulAlgHom R L :=
  AlgHom.ext fun _ ↦ (rfl)

variable {R L} in
/-- An element `x : L` is left-coinvariant under the regular left coaction if and only if
`x = algebraMap R L (Coalgebra.counit x)`. -/
@[grind =] theorem mem_leftCoinvariants_self_iff {x : L} :
    x ∈ leftCoinvariants R L L ↔ x = algebraMap R L (Coalgebra.counit (R := R) x) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (leftCoinvariants R L L).algebraMap_mem _⟩
  rw [mem_leftCoinvariants, LeftComodule.lcoact_self] at hx
  have hc := congrArg ((_root_.TensorProduct.rid R L).toLinearMap ∘ₗ
    (Coalgebra.counit (R := R)).lTensor L) hx
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.lTensor_counit_comul,
    LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, one_smul,
    Algebra.algebraMap_eq_smul_one] using hc

/-- The left coinvariants of a bialgebra `L` as a regular left comodule algebra over itself equal
the scalar subalgebra `⊥`. -/
@[simp] theorem leftCoinvariants_self_eq_bot : leftCoinvariants R L L = ⊥ := by
  ext x
  rw [mem_leftCoinvariants_self_iff, Algebra.mem_bot]
  exact ⟨fun hx ↦ ⟨Coalgebra.counit (R := R) x, hx.symm⟩,
    by rintro ⟨r, rfl⟩; simp [Algebra.algebraMap_eq_smul_one]⟩

/-- On the regular Hopf algebra `K`, `leftTotalCanonicalMap R K K` coincides with
`TauCeti.HopfAlgebra.comulMulRightEquiv`. -/
@[simp] theorem leftTotalCanonicalMap_self {K : Type v} [Semiring K] [HopfAlgebra R K] :
    leftTotalCanonicalMap R K K =
      (TauCeti.HopfAlgebra.comulMulRightEquiv (R := R) (H := K)).toLinearMap :=
  _root_.TensorProduct.ext' fun _ _ ↦ by simp

end RegularSelf

end LeftComoduleAlgebra

/-- An `(L, K)`-**bicomodule** over `R`-coalgebras `L` and `K`: compatibility between a left
`L`-comodule structure and a right `K`-comodule structure on `M`. -/
class Bicomodule (R : Type u) (L : Type v) (K : Type w) (M : Type x) [CommSemiring R]
    [AddCommMonoid L] [Module R L] [Coalgebra R L] [AddCommMonoid K] [Module R K] [Coalgebra R K]
    [AddCommMonoid M] [Module R M] [LeftComodule R L M] [TauCeti.Comodule R K M] : Prop where
  /-- Bicomodule compatibility:
  `assoc ∘ (lcoact ⊗ id_K) ∘ coact = (id_L ⊗ coact) ∘ lcoact`. -/
  bicomodule_compat :
    (_root_.TensorProduct.assoc R L M K).toLinearMap ∘ₗ
        (LeftComodule.lcoact (R := R) (C := L) (M := M)).rTensor K ∘ₗ
          TauCeti.Comodule.coact (R := R) (C := K) (M := M) =
      (TauCeti.Comodule.coact (R := R) (C := K) (M := M)).lTensor L ∘ₗ
        LeftComodule.lcoact (R := R) (C := L) (M := M)

namespace Bicomodule

/-- Pointwise bicomodule compatibility law. -/
@[simp] theorem bicomodule_compat_apply {R : Type u} {L : Type v} {K : Type w} {M : Type x}
    [CommSemiring R] [AddCommMonoid L] [Module R L] [Coalgebra R L]
    [AddCommMonoid K] [Module R K] [Coalgebra R K] [AddCommMonoid M] [Module R M]
    [LeftComodule R L M] [TauCeti.Comodule R K M] [Bicomodule R L K M] (m : M) :
    _root_.TensorProduct.assoc R L M K
        ((LeftComodule.lcoact (R := R) (C := L) (M := M)).rTensor K
          (TauCeti.Comodule.coact (R := R) (C := K) m)) =
      (TauCeti.Comodule.coact (R := R) (C := K) (M := M)).lTensor L
        (LeftComodule.lcoact (R := R) (C := L) m) :=
  LinearMap.congr_fun (bicomodule_compat (R := R) (L := L) (K := K) (M := M)) m

/-- Every `R`-coalgebra `K` is a `(K, K)`-bicomodule over itself via comultiplication. -/
instance instSelf (R : Type u) (K : Type v) [CommSemiring R]
    [AddCommMonoid K] [Module R K] [Coalgebra R K] : Bicomodule R K K K where
  bicomodule_compat := Coalgebra.coassoc

end Bicomodule

/-- An `(L, K)`-**bicomodule algebra** over `R`-bialgebras `L` and `K`: an `R`-algebra `A` that is
a left `L`-comodule algebra, a right `K`-comodule algebra, and an `(L, K)`-bicomodule. -/
class BicomoduleAlgebra (R : Type u) (L : Type v) (K : Type w) (A : Type x) [CommSemiring R]
    [Semiring L] [Bialgebra R L] [Semiring K] [Bialgebra R K] [Semiring A] [Algebra R A]
    [LeftComoduleAlgebra R L A] [TauCeti.ComoduleAlgebra R K A] : Prop
    extends Bicomodule R L K A

namespace BicomoduleAlgebra

/-- Every `R`-bialgebra `K` is a `(K, K)`-bicomodule algebra over itself via comultiplication. -/
instance instSelf (R : Type u) (K : Type v) [CommSemiring R] [Semiring K] [Bialgebra R K] :
    BicomoduleAlgebra R K K K where
  bicomodule_compat := Coalgebra.coassoc

end BicomoduleAlgebra

end Coalgebra

/-! ### 2. Hopf Galois objects, cleftness, and `(L, K)`-Hopf bi-Galois objects -/

namespace TauCeti.ComoduleAlgebra

section HopfGaloisObject

universe u v w

variable (R : Type u) (K : Type v) (A : Type w) [CommSemiring R] [Semiring K] [Bialgebra R K]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R K A]

/-- A right `K`-comodule algebra `A` is a **right `K`-Hopf Galois object** if `A` is nontrivial,
its coinvariants are `⊥`, and its total canonical map `A ⊗[R] A → A ⊗[R] K` is bijective. -/
def IsRightHopfGaloisObject : Prop :=
  Nontrivial A ∧ coinvariants R K A = ⊥ ∧ Function.Bijective (totalCanonicalMap R K A)

/-- Definitional unfolding of `IsRightHopfGaloisObject`. -/
theorem isRightHopfGaloisObject_def :
    IsRightHopfGaloisObject R K A ↔
      Nontrivial A ∧ coinvariants R K A = ⊥ ∧ Function.Bijective (totalCanonicalMap R K A) :=
  Iff.rfl

/-- Characterization of `IsRightHopfGaloisObject R K A`. -/
@[simp, grind =] theorem isRightHopfGaloisObject_iff :
    IsRightHopfGaloisObject R K A ↔
      Nontrivial A ∧ coinvariants R K A = ⊥ ∧ Function.Bijective (totalCanonicalMap R K A) :=
  Iff.rfl

variable {R K A}

/-- A right `K`-Hopf Galois object is nontrivial. -/
theorem IsRightHopfGaloisObject.nontrivial (hG : IsRightHopfGaloisObject R K A) : Nontrivial A :=
  hG.1

/-- The coinvariants of a right `K`-Hopf Galois object equal `⊥`. -/
theorem IsRightHopfGaloisObject.coinvariants_eq_bot (hG : IsRightHopfGaloisObject R K A) :
    coinvariants R K A = ⊥ := hG.2.1

/-- The total canonical map of a right `K`-Hopf Galois object is bijective. -/
theorem IsRightHopfGaloisObject.bijective (hG : IsRightHopfGaloisObject R K A) :
    Function.Bijective (totalCanonicalMap R K A) := hG.2.2

end HopfGaloisObject

section HopfGaloisObjectBridge

universe u v w

/-- Every right `K`-Hopf Galois object over a commutative ring `R` is a balanced Hopf-Galois
extension over its coinvariants. -/
theorem IsRightHopfGaloisObject.toIsBalancedHopfGalois {R : Type u} {K : Type v} {A : Type w}
    [CommRing R] [Semiring K] [Bialgebra R K] [Ring A] [Algebra R A] [ComoduleAlgebra R K A]
    (hG : IsRightHopfGaloisObject R K A) : IsBalancedHopfGalois R K A := by
  rw [isBalancedHopfGalois_iff_surjective_and_ker_eq]
  have hbal : balancingSubmodule R K A = ⊥ := by
    rw [balancingSubmodule_def, Submodule.span_eq_bot]
    rintro _ ⟨b, hb, y, rfl⟩
    rw [hG.coinvariants_eq_bot, Algebra.mem_bot] at hb
    obtain ⟨r, rfl⟩ := hb
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_mul_assoc, one_mul, sub_self]
  exact ⟨⟨hG.bijective.2⟩, (LinearMap.ker_eq_bot.mpr hG.bijective.1).trans hbal.symm⟩

/-- Every nontrivial Hopf algebra `K` is a right `K`-Hopf Galois object over itself. -/
theorem isRightHopfGaloisObject_self (R : Type u) (K : Type v) [CommSemiring R] [Semiring K]
    [HopfAlgebra R K] [Nontrivial K] : IsRightHopfGaloisObject R K K := by
  refine ⟨inferInstance, coinvariants_self_eq_bot R K, ?_⟩
  have h : ⇑(totalCanonicalMap R K K) = ⇑(regularCanonicalEquiv R K) :=
    funext fun z ↦ (regularCanonicalEquiv_apply z).symm
  rw [h]
  exact (regularCanonicalEquiv R K).bijective

end HopfGaloisObjectBridge

section Cleft

universe u v w

variable (R : Type u) (K : Type v) (A : Type w) [CommSemiring R] [Semiring K] [Bialgebra R K]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R K A]

/-- A right `K`-comodule algebra `A` is **cleft** if there exists a right `K`-colinear map
`γ : K → A` that is invertible in the convolution monoid `WithConv (K →ₗ[R] A)`. -/
def IsCleft : Prop :=
  ∃ γ : Comodule.Hom R K K A, IsUnit (WithConv.toConv γ.toLinearMap)

/-- Definitional unfolding of `IsCleft`. -/
theorem isCleft_def :
    IsCleft R K A ↔
      ∃ γ : Comodule.Hom R K K A, IsUnit (WithConv.toConv γ.toLinearMap) := Iff.rfl

/-- Characterization of `IsCleft R K A`. -/
@[simp, grind =] theorem isCleft_iff :
    IsCleft R K A ↔
      ∃ γ : Comodule.Hom R K K A, IsUnit (WithConv.toConv γ.toLinearMap) := Iff.rfl

end Cleft

/-- Every Hopf algebra `K` is cleft as a regular right `K`-comodule algebra over itself, with
cleaving map `id_K` and convolution inverse `HopfAlgebra.antipode R`. -/
theorem isCleft_self (R : Type*) (K : Type*) [CommSemiring R] [Semiring K] [HopfAlgebra R K] :
    IsCleft R K K :=
  ⟨Comodule.Hom.id R K K,
    ⟨⟨WithConv.toConv LinearMap.id, WithConv.toConv (HopfAlgebra.antipode R),
      LinearMap.id_mul_antipode, LinearMap.antipode_mul_id⟩, rfl⟩⟩

end TauCeti.ComoduleAlgebra

namespace Coalgebra.LeftComoduleAlgebra

section LeftHopfGaloisObject

universe u v w

variable (R : Type u) (L : Type v) (A : Type w) [CommSemiring R] [Semiring L] [Bialgebra R L]
  [Semiring A] [Algebra R A] [LeftComoduleAlgebra R L A]

/-- A left `L`-comodule algebra `A` is a **left `L`-Hopf Galois object** if `A` is nontrivial,
its left coinvariants are `⊥`, and its left total canonical map `A ⊗[R] A → L ⊗[R] A` is
bijective. -/
def IsLeftHopfGaloisObject : Prop :=
  Nontrivial A ∧ leftCoinvariants R L A = ⊥ ∧ Function.Bijective (leftTotalCanonicalMap R L A)

/-- Definitional unfolding of `IsLeftHopfGaloisObject`. -/
theorem isLeftHopfGaloisObject_def :
    IsLeftHopfGaloisObject R L A ↔
      Nontrivial A ∧ leftCoinvariants R L A = ⊥ ∧
        Function.Bijective (leftTotalCanonicalMap R L A) := Iff.rfl

/-- Characterization of `IsLeftHopfGaloisObject R L A`. -/
@[simp, grind =] theorem isLeftHopfGaloisObject_iff :
    IsLeftHopfGaloisObject R L A ↔
      Nontrivial A ∧ leftCoinvariants R L A = ⊥ ∧
        Function.Bijective (leftTotalCanonicalMap R L A) := Iff.rfl

end LeftHopfGaloisObject

/-- Every nontrivial Hopf algebra `K` is a left `K`-Hopf Galois object over itself. -/
theorem isLeftHopfGaloisObject_self (R : Type*) (K : Type*) [CommSemiring R] [Semiring K]
    [HopfAlgebra R K] [Nontrivial K] : IsLeftHopfGaloisObject R K K := by
  refine ⟨inferInstance, leftCoinvariants_self_eq_bot R K, ?_⟩
  rw [leftTotalCanonicalMap_self]
  exact (TauCeti.HopfAlgebra.comulMulRightEquiv (R := R) (H := K)).bijective

end Coalgebra.LeftComoduleAlgebra

namespace TauCeti.ComoduleAlgebra

section BiGalois

universe u v w x

variable (R : Type u) (L : Type v) (K : Type w) (A : Type x) [CommSemiring R]
  [Semiring L] [Bialgebra R L] [Semiring K] [Bialgebra R K]
  [Semiring A] [Algebra R A] [Coalgebra.LeftComoduleAlgebra R L A] [ComoduleAlgebra R K A]

/-- An `(L, K)`-bicomodule algebra `A` is an **`(L, K)`-Hopf bi-Galois object** if it is a
bicomodule algebra that is simultaneously a left `L`- and right `K`-Hopf Galois object. -/
def IsBiGaloisObject : Prop :=
  Coalgebra.BicomoduleAlgebra R L K A ∧
    Coalgebra.LeftComoduleAlgebra.IsLeftHopfGaloisObject R L A ∧ IsRightHopfGaloisObject R K A

/-- Definitional unfolding of `IsBiGaloisObject`. -/
theorem isBiGaloisObject_def :
    IsBiGaloisObject R L K A ↔
      Coalgebra.BicomoduleAlgebra R L K A ∧
        Coalgebra.LeftComoduleAlgebra.IsLeftHopfGaloisObject R L A ∧
          IsRightHopfGaloisObject R K A := Iff.rfl

/-- Characterization of `IsBiGaloisObject R L K A`. -/
@[simp, grind =] theorem isBiGaloisObject_iff :
    IsBiGaloisObject R L K A ↔
      Coalgebra.BicomoduleAlgebra R L K A ∧
        Coalgebra.LeftComoduleAlgebra.IsLeftHopfGaloisObject R L A ∧
          IsRightHopfGaloisObject R K A := Iff.rfl

end BiGalois

/-- Every nontrivial Hopf algebra `K` is a `(K, K)`-Hopf bi-Galois object over itself. -/
theorem isBiGaloisObject_self (R : Type*) (K : Type*) [CommSemiring R] [Semiring K]
    [HopfAlgebra R K] [Nontrivial K] : IsBiGaloisObject R K K K :=
  ⟨inferInstance, Coalgebra.LeftComoduleAlgebra.isLeftHopfGaloisObject_self R K,
    isRightHopfGaloisObject_self R K⟩

/-! ### 3. Right Miyashita–Ulbrich action -/

section MiyashitaUlbrich

universe u v w

private def sandwichMap (R : Type u) (A : Type w) [CommSemiring R] [Semiring A] [Algebra R A] :
    A →ₗ[R] (A ⊗[R] A) →ₗ[R] A where
  toFun a := TensorProduct.lift
    (LinearMap.mk₂ R (fun x y ↦ x * a * y)
      (fun _ _ _ ↦ by rw [add_mul, add_mul])
      (fun _ _ _ ↦ by rw [smul_mul_assoc, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [mul_add]) (fun _ _ _ ↦ by rw [mul_smul_comm]))
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [mul_add, add_mul]
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul,
      LinearMap.mk₂_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

section General

variable {R : Type u} {K : Type v} {A : Type w} [CommSemiring R] [Semiring K] [Bialgebra R K]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R K A]

/-- The Galois inverse map `h ↦ can_R⁻¹(1 ⊗ₜ h) = h^{[1]} ⊗ h^{[2]}` of a right `K`-Hopf
Galois object `A`. -/
noncomputable def galoisInv (hG : IsRightHopfGaloisObject R K A) : K →ₗ[R] A ⊗[R] A :=
  (LinearEquiv.ofBijective ((totalCanonicalMap R K A).restrictScalars R)
      hG.bijective).symm.toLinearMap.comp (TensorProduct.mk R A K 1)

/-- Definitional unfolding of `galoisInv`. -/
theorem galoisInv_def (hG : IsRightHopfGaloisObject R K A) :
    galoisInv hG =
      (LinearEquiv.ofBijective ((totalCanonicalMap R K A).restrictScalars R)
        hG.bijective).symm.toLinearMap.comp (TensorProduct.mk R A K 1) := (rfl)

/-- Applying `totalCanonicalMap R K A` to `galoisInv hG h` recovers `(1 : A) ⊗ₜ[R] h`. -/
@[simp, grind =] theorem totalCanonicalMap_galoisInv (hG : IsRightHopfGaloisObject R K A) (h : K) :
    totalCanonicalMap R K A (galoisInv hG h) = (1 : A) ⊗ₜ[R] h :=
  (LinearEquiv.ofBijective ((totalCanonicalMap R K A).restrictScalars R)
    hG.bijective).apply_symm_apply ((1 : A) ⊗ₜ[R] h)

/-- `galoisInv hG` sends `1 : K` to `(1 : A) ⊗ₜ[R] (1 : A)`. -/
@[simp, grind =] theorem galoisInv_one (hG : IsRightHopfGaloisObject R K A) :
    galoisInv hG 1 = (1 : A) ⊗ₜ[R] (1 : A) :=
  hG.bijective.1 (by rw [totalCanonicalMap_galoisInv, totalCanonicalMap_tmul_one])

/-- The **right Miyashita–Ulbrich action** $a \leftharpoonup h = h^{[1]} a h^{[2]}$ of `K` on a
right `K`-Hopf Galois object `A`, packaged as an `R`-bilinear map `A →ₗ[R] K →ₗ[R] A`. -/
noncomputable def miyashitaUlbrich (hG : IsRightHopfGaloisObject R K A) :
    A →ₗ[R] K →ₗ[R] A :=
  (LinearMap.lcomp R A (galoisInv hG)).comp (sandwichMap R A)

/-- Definitional unfolding of `miyashitaUlbrich`. -/
theorem miyashitaUlbrich_def (hG : IsRightHopfGaloisObject R K A) (a : A) (h : K) :
    miyashitaUlbrich hG a h =
      TensorProduct.lift
        (LinearMap.mk₂ R (fun x y ↦ x * a * y)
          (fun _ _ _ ↦ by rw [add_mul, add_mul])
          (fun _ _ _ ↦ by rw [smul_mul_assoc, smul_mul_assoc])
          (fun _ _ _ ↦ by rw [mul_add]) (fun _ _ _ ↦ by rw [mul_smul_comm]))
        (galoisInv hG h) := (rfl)

/-- Acting by `1 : K` under the Miyashita–Ulbrich action is the identity on `A`. -/
@[simp, grind =] theorem miyashitaUlbrich_one (hG : IsRightHopfGaloisObject R K A) (a : A) :
    miyashitaUlbrich hG a 1 = a := by
  rw [miyashitaUlbrich_def, galoisInv_one, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    one_mul, mul_one]

end General

/-- On the regular right `K`-Hopf Galois object `A = K`, `galoisInv` equals `(S ⊗ id) ∘ Δ`. -/
@[simp, grind =] theorem galoisInv_self {R : Type u} {K : Type v} [CommSemiring R] [Semiring K]
    [HopfAlgebra R K] [Nontrivial K] (h : K) :
    galoisInv (isRightHopfGaloisObject_self R K) h =
      TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id (Coalgebra.comul (R := R) h) := by
  apply (regularCanonicalEquiv R K).injective
  rw [regularCanonicalEquiv_apply, totalCanonicalMap_galoisInv,
    show TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id (Coalgebra.comul (R := R) h) =
      (regularCanonicalEquiv R K).symm ((1 : K) ⊗ₜ[R] h) by
      rw [regularCanonicalEquiv_symm_tmul, ← Algebra.TensorProduct.one_def, one_mul],
    LinearEquiv.apply_symm_apply]

/-- On the regular right `K`-Hopf Galois object `A = K`, the Miyashita–Ulbrich action agrees with
the right adjoint action $a \leftharpoonup h = \sum S(h_{(1)}) a h_{(2)}$. -/
theorem miyashitaUlbrich_self_eq_rightAdjoint {R : Type u} {K : Type v} [CommSemiring R]
    [Semiring K] [HopfAlgebra R K] [Nontrivial K] (a h : K) :
    miyashitaUlbrich (isRightHopfGaloisObject_self R K) a h =
      ∑ i ∈ (ℛ R h).index,
        HopfAlgebra.antipode R ((ℛ R h).left i) * a * (ℛ R h).right i := by
  rw [miyashitaUlbrich_def, galoisInv_self, ← (ℛ R h).eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

end MiyashitaUlbrich

end TauCeti.ComoduleAlgebra

/-! ### 4. Cotensor product of comodules and comodule algebras -/

namespace Coalgebra

section CotensorModule

universe u v w x

variable (R : Type u) (K : Type v) (V : Type w) (W : Type x) [CommRing R]
  [AddCommMonoid K] [Module R K] [Coalgebra R K]
  [AddCommGroup V] [Module R V] [TauCeti.Comodule R K V]
  [AddCommGroup W] [Module R W] [LeftComodule R K W]

/-- The **cotensor product** $V \square_K W \subseteq V \otimes_R W$ of a right `K`-comodule `V`
and a left `K`-comodule `W`, defined as the kernel of
$\rho_V \otimes \mathrm{id}_W - \mathrm{assoc}^{-1} \circ (\mathrm{id}_V \otimes \lambda_W)$. -/
noncomputable def cotensorProduct : Submodule R (V ⊗[R] W) :=
  LinearMap.ker
    ((TauCeti.Comodule.coact (R := R) (C := K) (M := V)).rTensor W -
      (_root_.TensorProduct.assoc R V K W).symm.toLinearMap ∘ₗ
        (LeftComodule.lcoact (R := R) (C := K) (M := W)).lTensor V)

/-- Definitional unfolding of `Coalgebra.cotensorProduct`. -/
theorem cotensorProduct_def :
    cotensorProduct R K V W =
      LinearMap.ker
        ((TauCeti.Comodule.coact (R := R) (C := K) (M := V)).rTensor W -
          (_root_.TensorProduct.assoc R V K W).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := R) (C := K) (M := W)).lTensor V) := (rfl)

variable {R K V W} in
/-- An element `z : V ⊗[R] W` lies in `cotensorProduct R K V W` iff
`(ρ_V ⊗ id_W)(z) = assoc⁻¹((id_V ⊗ λ_W)(z))`. -/
@[simp, grind =]
theorem mem_cotensorProduct_iff {z : V ⊗[R] W} :
    z ∈ cotensorProduct R K V W ↔
      (TauCeti.Comodule.coact (R := R) (C := K) (M := V)).rTensor W z =
        (_root_.TensorProduct.assoc R V K W).symm
          ((LeftComodule.lcoact (R := R) (C := K) (M := W)).lTensor V z) := by
  rw [cotensorProduct_def, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

end CotensorModule

section CotensorSelf

universe u v w

variable {R : Type u} {K : Type v} {V : Type w} [CommRing R]
  [AddCommGroup K] [Module R K] [Coalgebra R K]
  [AddCommGroup V] [Module R V] [TauCeti.Comodule R K V]

/-- For any right `K`-comodule `V`, `coact v` lies in the cotensor product `V □_K K`. -/
theorem coact_mem_cotensorProduct (v : V) :
    TauCeti.Comodule.coact (R := R) (C := K) v ∈ cotensorProduct R K V K := by
  rw [mem_cotensorProduct_iff, LeftComodule.lcoact_self, ← TauCeti.Comodule.coassoc_apply,
    LinearEquiv.symm_apply_apply]

variable (R K V) in
/-- Canonical `R`-linear equivalence `V ≃ₗ[R] cotensorProduct R K V K` sending `v ↦ coact v`
with inverse `z ↦ rid ((id_V ⊗ ε)(z))`. -/
noncomputable def cotensorSelfEquiv : V ≃ₗ[R] cotensorProduct R K V K :=
  LinearEquiv.ofLinearMap
    ((TauCeti.Comodule.coact (R := R) (C := K) (M := V)).codRestrict
      (cotensorProduct R K V K) coact_mem_cotensorProduct)
    ((_root_.TensorProduct.rid R V).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := K)).lTensor V ∘ₗ
      (cotensorProduct R K V K).subtype)
    (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
      have hmem := mem_cotensorProduct_iff.mp hz
      have hcomm :
          TauCeti.Comodule.coact (R := R) (C := K) (M := V) ∘ₗ
              (_root_.TensorProduct.rid R V).toLinearMap ∘ₗ
                (Coalgebra.counit (R := R) (A := K)).lTensor V =
            (_root_.TensorProduct.rid R (V ⊗[R] K)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := R) (A := K)).lTensor (V ⊗[R] K) ∘ₗ
                (TauCeti.Comodule.coact (R := R) (C := K) (M := V)).rTensor K :=
        _root_.TensorProduct.ext' fun v k ↦ by
          simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
            _root_.TensorProduct.rid_tmul, LinearMap.rTensor_tmul, map_smul]
      have hrid :
          (_root_.TensorProduct.rid R (V ⊗[R] K)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := R) (A := K)).lTensor (V ⊗[R] K) ∘ₗ
                (_root_.TensorProduct.assoc R V K K).symm.toLinearMap ∘ₗ
                  (Coalgebra.comul (R := R) (A := K)).lTensor V =
            LinearMap.id := by
        have hstep :
            (_root_.TensorProduct.rid R (V ⊗[R] K)).toLinearMap ∘ₗ
                ((Coalgebra.counit (R := R) (A := K)).lTensor (V ⊗[R] K) ∘ₗ
                  (_root_.TensorProduct.assoc R V K K).symm.toLinearMap) =
              ((_root_.TensorProduct.rid R K).toLinearMap ∘ₗ
                (Coalgebra.counit (R := R) (A := K)).lTensor K).lTensor V :=
          _root_.TensorProduct.ext_threefold' fun v k₁ k₂ ↦ by
            simp [_root_.TensorProduct.tmul_smul]
        calc
          (_root_.TensorProduct.rid R (V ⊗[R] K)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := R) (A := K)).lTensor (V ⊗[R] K) ∘ₗ
                (_root_.TensorProduct.assoc R V K K).symm.toLinearMap ∘ₗ
                  (Coalgebra.comul (R := R) (A := K)).lTensor V
              = ((_root_.TensorProduct.rid R (V ⊗[R] K)).toLinearMap ∘ₗ
                  ((Coalgebra.counit (R := R) (A := K)).lTensor (V ⊗[R] K) ∘ₗ
                    (_root_.TensorProduct.assoc R V K K).symm.toLinearMap)) ∘ₗ
                  (Coalgebra.comul (R := R) (A := K)).lTensor V := by
                simp only [LinearMap.comp_assoc]
          _ = ((_root_.TensorProduct.rid R K).toLinearMap ∘ₗ
                (Coalgebra.counit (R := R) (A := K)).lTensor K ∘ₗ
                  Coalgebra.comul (R := R) (A := K)).lTensor V := by
                rw [hstep, ← LinearMap.lTensor_comp, LinearMap.comp_assoc]
          _ = LinearMap.id := by
                rw [Coalgebra.lTensor_counit_comp_comul]
                exact _root_.TensorProduct.ext' fun v k ↦ by simp
      have h1 := LinearMap.congr_fun hcomm z
      have h2 := LinearMap.congr_fun hrid z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at h1 h2
      change TauCeti.Comodule.coact (R := R) (C := K)
        (_root_.TensorProduct.rid R V ((Coalgebra.counit (R := R) (A := K)).lTensor V z)) = z
      rw [h1, hmem]
      exact h2)
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        TauCeti.Comodule.lTensor_counit_coact, LinearEquiv.coe_toLinearMap,
            _root_.TensorProduct.rid_tmul,
        one_smul, LinearMap.id_apply])

/-- Definitional forward map of `Coalgebra.cotensorSelfEquiv`. -/
theorem cotensorSelfEquiv_def (v : V) :
    (cotensorSelfEquiv R K V v : V ⊗[R] K) = TauCeti.Comodule.coact (R := R) (C := K) v := (rfl)

@[simp, grind =]
theorem coe_cotensorSelfEquiv_apply (v : V) :
    (cotensorSelfEquiv R K V v : V ⊗[R] K) = TauCeti.Comodule.coact (R := R) (C := K) v := (rfl)

@[simp, grind =]
theorem cotensorSelfEquiv_symm_apply (z : cotensorProduct R K V K) :
    (cotensorSelfEquiv R K V).symm z =
      _root_.TensorProduct.rid R V ((Coalgebra.counit (R := R) (A := K)).lTensor V z.val) := (rfl)

/-- `cotensorSelfEquiv` intertwines the right `K`-coaction on `V` with the right-factor coaction
`comul.lTensor V` on `V ⊗[R] K`. -/
theorem cotensorSelfEquiv_coact (v : V) :
    (_root_.TensorProduct.assoc R V K K).toLinearMap
        (((cotensorProduct R K V K).subtype ∘ₗ (cotensorSelfEquiv R K V).toLinearMap).rTensor K
          (TauCeti.Comodule.coact (R := R) (C := K) v)) =
      (Coalgebra.comul (R := R) (A := K)).lTensor V (cotensorSelfEquiv R K V v : V ⊗[R] K) := by
  have hsub : (cotensorProduct R K V K).subtype ∘ₗ (cotensorSelfEquiv R K V).toLinearMap =
      TauCeti.Comodule.coact (R := R) (C := K) (M := V) := LinearMap.ext fun _ ↦ rfl
  rw [hsub, coe_cotensorSelfEquiv_apply, LinearEquiv.coe_toLinearMap,
      TauCeti.Comodule.coassoc_apply]

end CotensorSelf

section CotensorAlgebra

universe u v w x

variable (R : Type u) (K : Type v) (V : Type w) (W : Type x) [CommRing R]
  [Semiring K] [Bialgebra R K]
  [Ring V] [Algebra R V] [TauCeti.ComoduleAlgebra R K V]
  [Ring W] [Algebra R W] [LeftComoduleAlgebra R K W]

/-- When `V` is a right `K`-comodule algebra and `W` is a left `K`-comodule algebra, their
cotensor product `V □_K W` is an `R`-subalgebra of `V ⊗[R] W`. -/
noncomputable def cotensorProductSubalgebra : Subalgebra R (V ⊗[R] W) :=
  AlgHom.equalizer
    (Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom R K V) (AlgHom.id R W))
    ((Algebra.TensorProduct.assoc R R R V K W).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R V) (LeftComoduleAlgebra.lcoactAlgHom R K W)))

/-- Definitional unfolding of `Coalgebra.cotensorProductSubalgebra`. -/
theorem cotensorProductSubalgebra_def :
    cotensorProductSubalgebra R K V W =
      AlgHom.equalizer
        (Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom R K V) (AlgHom.id R W))
        ((Algebra.TensorProduct.assoc R R R V K W).symm.toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id R V) (LeftComoduleAlgebra.lcoactAlgHom R K W))) :=
  (rfl)

/-- The underlying `R`-submodule of `cotensorProductSubalgebra R K V W` equals
`cotensorProduct R K V W`. -/
@[simp, grind =]
theorem toSubmodule_cotensorProductSubalgebra :
    (cotensorProductSubalgebra R K V W).toSubmodule = cotensorProduct R K V W := by
  have hL : (Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom R K V)
        (AlgHom.id R W)).toLinearMap =
      (TauCeti.Comodule.coact (R := R) (C := K) (M := V)).rTensor W :=
    _root_.TensorProduct.ext' fun v w ↦ by simp
  have hR : ((Algebra.TensorProduct.assoc R R R V K W).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id R V)
          (LeftComoduleAlgebra.lcoactAlgHom R K W))).toLinearMap =
      (_root_.TensorProduct.assoc R V K W).symm.toLinearMap ∘ₗ
        (LeftComodule.lcoact (R := R) (C := K) (M := W)).lTensor V :=
    _root_.TensorProduct.ext' fun v w ↦ by
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LeftComoduleAlgebra.lcoactAlgHom_apply,
        AlgEquiv.coe_toAlgHom, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
      induction LeftComodule.lcoact (R := R) (C := K) w using
          _root_.TensorProduct.inductionOn with
      | tmul k w' => rfl
      | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
  ext z
  rw [Subalgebra.mem_toSubmodule, cotensorProductSubalgebra_def, AlgHom.mem_equalizer,
    mem_cotensorProduct_iff]
  have hzL := LinearMap.congr_fun hL z
  have hzR := LinearMap.congr_fun hR z
  simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hzL hzR
  rw [hzL, hzR]

variable {R K V W} in
@[simp, grind =]
theorem mem_cotensorProductSubalgebra_iff {z : V ⊗[R] W} :
    z ∈ cotensorProductSubalgebra R K V W ↔ z ∈ cotensorProduct R K V W := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_cotensorProductSubalgebra]

end CotensorAlgebra

end Coalgebra

/-! ### 5. Character-evaluation maps, kernels, and comodule-algebra quotients -/

namespace TauCeti.ComoduleAlgebra

section CharacterEvaluation

universe u v w

variable {R : Type u} {L : Type v} {C : Type w} [CommSemiring R] [Semiring L] [Bialgebra R L]
  [Semiring C] [Algebra R C] [ComoduleAlgebra R L C]

private lemma toLinearMap_charEvalAlg (t : C →ₐ[R] R) :
    ((Algebra.TensorProduct.lid R L).toAlgHom.comp
      ((Algebra.TensorProduct.map t (AlgHom.id R L)).comp (coactAlgHom R L C))).toLinearMap =
      (TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L ∘ₗ
        Comodule.coact (R := R) (C := L) (M := C) := by
  ext c
  have hlin :
      ((Algebra.TensorProduct.lid R L).toAlgHom.comp
          (Algebra.TensorProduct.map t (AlgHom.id R L))).toLinearMap =
        (TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L :=
    TensorProduct.ext' fun x l ↦ by simp
  have hc := LinearMap.congr_fun hlin (Comodule.coact (R := R) (C := L) c)
  simpa only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, toLinearMap_coactAlgHom] using hc

/-- The **character-evaluation map** $j_t = (t \otimes \mathrm{id}_L) \circ \rho_C$ associated to
an `R`-algebra character `t : C →ₐ[R] R` on a right `L`-comodule algebra `C`, bundled as an
equivariant comodule algebra morphism `Hom R L C L`. -/
noncomputable def charEval (t : C →ₐ[R] R) : Hom R L C L where
  toAlgHom :=
    (Algebra.TensorProduct.lid R L).toAlgHom.comp
      ((Algebra.TensorProduct.map t (AlgHom.id R L)).comp (coactAlgHom R L C))
  map_coact' := by
    apply AlgHom.toLinearMap_injective
    let jt : C →ₐ[R] L :=
      (Algebra.TensorProduct.lid R L).toAlgHom.comp
        ((Algebra.TensorProduct.map t (AlgHom.id R L)).comp (coactAlgHom R L C))
    have hjt : jt.toLinearMap =
        ((TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L) ∘ₗ
          Comodule.coact (R := R) (C := L) (M := C) := by
      rw [LinearMap.comp_assoc]
      exact toLinearMap_charEvalAlg t
    have hmap :
        (Algebra.TensorProduct.map jt (AlgHom.id R L)).toLinearMap ∘ₗ
            (coactAlgHom R L C).toLinearMap =
          ((TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L).rTensor L ∘ₗ
            (Comodule.coact (R := R) (C := L) (M := C)).rTensor L ∘ₗ
              Comodule.coact (R := R) (C := L) (M := C) := by
      have hm : (Algebra.TensorProduct.map jt (AlgHom.id R L)).toLinearMap =
          jt.toLinearMap.rTensor L := TensorProduct.ext' fun _ _ ↦ by simp
      rw [hm, toLinearMap_coactAlgHom, hjt, LinearMap.rTensor_comp, LinearMap.comp_assoc]
    have hcomm :
        (Coalgebra.comul (R := R) (A := L)) ∘ₗ
            ((TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L) =
          ((TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L).rTensor L ∘ₗ
            (TensorProduct.assoc R C L L).symm.toLinearMap ∘ₗ
              (Coalgebra.comul (R := R) (A := L)).lTensor C :=
      TensorProduct.ext' fun c l ↦ by
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul, LinearMap.lTensor_tmul, map_smul, AlgHom.toLinearMap_apply]
        induction Coalgebra.comul (R := R) l using TensorProduct.inductionOn with
        | tmul l₁ l₂ => simp [TensorProduct.smul_tmul']
        | add x y hx hy => simp only [smul_add, TensorProduct.tmul_add, map_add, hx, hy]
    calc
      ((coactAlgHom R L L).comp jt).toLinearMap
          = (Coalgebra.comul (R := R) (A := L) ∘ₗ
              ((TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L)) ∘ₗ
              Comodule.coact (R := R) (C := L) (M := C) := by
            rw [AlgHom.comp_toLinearMap, toLinearMap_coactAlgHom, Comodule.instSelf_coact, hjt]
            simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L).rTensor L ∘ₗ
            (TensorProduct.assoc R C L L).symm.toLinearMap ∘ₗ
              ((Coalgebra.comul (R := R) (A := L)).lTensor C ∘ₗ
                Comodule.coact (R := R) (C := L) (M := C)) := by
            rw [hcomm]; simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L).rTensor L ∘ₗ
            (Comodule.coact (R := R) (C := L) (M := C)).rTensor L ∘ₗ
              Comodule.coact (R := R) (C := L) (M := C) := by
            rw [← Comodule.coact_coassoc]
            simp only [← LinearMap.comp_assoc]
            congr 2
            ext x
            simp
      _ = ((Algebra.TensorProduct.map jt (AlgHom.id R L)).comp (coactAlgHom R L C)).toLinearMap :=
            hmap.symm

/-- Definitional formula for the underlying `R`-linear map of `charEval t`. -/
theorem charEval_def (t : C →ₐ[R] R) :
    (charEval (R := R) (L := L) t).toAlgHom.toLinearMap =
      (TensorProduct.lid R L).toLinearMap ∘ₗ t.toLinearMap.rTensor L ∘ₗ
        Comodule.coact (R := R) (C := L) (M := C) :=
  toLinearMap_charEvalAlg t

/-- Pointwise evaluation of `charEval t`. -/
@[simp, grind =]
theorem charEval_apply (t : C →ₐ[R] R) (c : C) :
    charEval (R := R) (L := L) t c =
      TensorProduct.lid R L (t.toLinearMap.rTensor L (Comodule.coact (R := R) (C := L) c)) :=
  LinearMap.congr_fun (charEval_def (R := R) (L := L) t) c

/-- Composing `charEval t` with the counit recovers the character `t`. -/
@[grind =]
theorem counit_charEval (t : C →ₐ[R] R) (c : C) :
    Coalgebra.counit (R := R) (charEval (R := R) (L := L) t c) = t c := by
  rw [charEval_apply]
  have hcomm :
      Coalgebra.counit (R := R) (A := L) ∘ₗ (TensorProduct.lid R L).toLinearMap ∘ₗ
          t.toLinearMap.rTensor L =
        t.toLinearMap ∘ₗ (TensorProduct.rid R C).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := L)).lTensor C :=
    TensorProduct.ext' fun x l ↦ by simp [mul_comm]
  have h := LinearMap.congr_fun hcomm (Comodule.coact (R := R) (C := L) c)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Comodule.lTensor_counit_coact,
    TensorProduct.rid_tmul, one_smul, AlgHom.toLinearMap_apply] using h

/-- Every equivariant morphism `j : Hom R L C L` is recovered from its character `ε ∘ j` via
`charEval`. -/
@[simp]
theorem charEval_counit_comp (j : Hom R L C L) :
    charEval (R := R) (L := L) ((Bialgebra.counitAlgHom R L).comp j.toAlgHom) = j := by
  ext c
  rw [charEval_apply]
  have hmap :
      ((Bialgebra.counitAlgHom R L).comp j.toAlgHom).toLinearMap.rTensor L =
        (Coalgebra.counit (R := R) (A := L)).rTensor L ∘ₗ j.toAlgHom.toLinearMap.rTensor L := by
    rw [← LinearMap.rTensor_comp]; rfl
  rw [hmap, LinearMap.comp_apply]
  have hj : j.toAlgHom.toLinearMap.rTensor L (Comodule.coact (R := R) (C := L) c) =
      Coalgebra.comul (R := R) (j c) := by
    rw [LinearMap.rTensor_def, j.map_coact_apply, Comodule.instSelf_coact]
  rw [hj, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

variable (R L C) in
/-- **Character-evaluation bijection**: for any `R`-bialgebra `L` and right `L`-comodule algebra
`C`, characters `C →ₐ[R] R` correspond bijectively to equivariant comodule algebra morphisms
`Hom R L C L`, via `t ↦ (t ⊗ id_L) ∘ ρ_C` with inverse `j ↦ ε_L ∘ j`. -/
noncomputable def charEvalEquiv : (C →ₐ[R] R) ≃ Hom R L C L where
  toFun := charEval (R := R) (L := L)
  invFun j := (Bialgebra.counitAlgHom R L).comp j.toAlgHom
  left_inv t := AlgHom.ext fun c ↦ counit_charEval (R := R) (L := L) t c
  right_inv j := charEval_counit_comp j

/-- Definitional forward function of `charEvalEquiv`. -/
theorem charEvalEquiv_def :
    ⇑(charEvalEquiv R L C) = charEval (R := R) (L := L) := (rfl)

@[simp, grind =]
theorem charEvalEquiv_apply (t : C →ₐ[R] R) :
    charEvalEquiv R L C t = charEval (R := R) (L := L) t := (rfl)

@[simp, grind =]
theorem charEvalEquiv_symm_apply (j : Hom R L C L) :
    (charEvalEquiv R L C).symm j = (Bialgebra.counitAlgHom R L).comp j.toAlgHom := (rfl)

/-- The kernel of `charEval t` is contained in the kernel of `t`. -/
theorem ker_charEval_le_ker (t : C →ₐ[R] R) :
    LinearMap.ker (charEval (R := R) (L := L) t).toAlgHom.toLinearMap ≤
      LinearMap.ker t.toLinearMap := by
  intro c hc
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hc ⊢
  rw [Hom.toAlgHom_apply] at hc
  rw [← counit_charEval (R := R) (L := L) t c, hc, map_zero]

/-- Any right `L`-subcomodule `U` of `C` contained in `ker t` is contained in `ker (charEval t)`. -/
theorem le_ker_charEval_of_subcomodule (t : C →ₐ[R] R) (U : Subcomodule R L C)
    (hU : U.toSubmodule ≤ LinearMap.ker t.toLinearMap) :
    U.toSubmodule ≤ LinearMap.ker (charEval (R := R) (L := L) t).toAlgHom.toLinearMap := by
  intro c hc
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Hom.toAlgHom_apply, charEval_apply]
  obtain ⟨z, hz⟩ := U.coact_mem (Subcomodule.mem_toSubmodule.mp hc)
  rw [← hz, ← LinearMap.rTensor_def, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hzero : t.toLinearMap ∘ₗ U.carrier.subtype = 0 :=
    LinearMap.ext fun u ↦ LinearMap.mem_ker.mp (hU u.property)
  rw [hzero, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero]

/-- The image of `charEval t` is a right coideal of `L`. -/
theorem isRightCoideal_range_charEval (t : C →ₐ[R] R) :
    Coalgebra.IsRightCoideal R (charEval (R := R) (L := L) t).toAlgHom.range.toSubmodule := by
  rw [Coalgebra.isRightCoideal_def]
  intro x hx
  rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range] at hx
  obtain ⟨c, rfl⟩ := hx
  let f := charEval (R := R) (L := L) t
  have hmem : ∀ y, f y ∈ f.toAlgHom.range.toSubmodule := fun y ↦ ⟨y, rfl⟩
  let g : C →ₗ[R] f.toAlgHom.range.toSubmodule :=
    f.toAlgHom.toLinearMap.codRestrict f.toAlgHom.range.toSubmodule hmem
  refine ⟨g.rTensor L (Comodule.coact (R := R) (C := L) c), ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hcomp : f.toAlgHom.range.toSubmodule.subtype ∘ₗ g = f.toAlgHom.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [hcomp, LinearMap.rTensor_def, f.map_coact_apply, Comodule.instSelf_coact]
  rfl

end CharacterEvaluation

section KernelQuotientAndFirstIso

universe u v w w'

/-- Over a commutative ring `R` with flat bialgebra `L`, the kernel of any equivariant comodule
algebra homomorphism `f : Hom R L C D` is a right `L`-subcomodule of `C`. -/
def kerSubcomodule {R : Type u} {L : Type v} {C : Type w} {D : Type w'}
    [CommRing R] [Semiring L] [Bialgebra R L] [Module.Flat R L]
    [Semiring C] [Algebra R C] [ComoduleAlgebra R L C]
    [Semiring D] [Algebra R D] [ComoduleAlgebra R L D]
    (f : Hom R L C D) : Subcomodule R L C :=
  Comodule.Hom.ker f.toComoduleHom

/-- Definitional unfolding of `kerSubcomodule`. -/
theorem kerSubcomodule_def {R : Type u} {L : Type v} {C : Type w} {D : Type w'}
    [CommRing R] [Semiring L] [Bialgebra R L] [Module.Flat R L]
    [Semiring C] [Algebra R C] [ComoduleAlgebra R L C]
    [Semiring D] [Algebra R D] [ComoduleAlgebra R L D]
    (f : Hom R L C D) :
    kerSubcomodule f = Comodule.Hom.ker f.toComoduleHom := (rfl)

@[simp, grind =]
theorem toSubmodule_kerSubcomodule {R : Type u} {L : Type v} {C : Type w} {D : Type w'}
    [CommRing R] [Semiring L] [Bialgebra R L] [Module.Flat R L]
    [Semiring C] [Algebra R C] [ComoduleAlgebra R L C]
    [Semiring D] [Algebra R D] [ComoduleAlgebra R L D]
    (f : Hom R L C D) :
    (kerSubcomodule f).toSubmodule = LinearMap.ker f.toAlgHom.toLinearMap := by
  rw [kerSubcomodule_def, Comodule.Hom.ker_toSubmodule, Hom.toLinearMap_toComoduleHom]

@[simp, grind =]
theorem mem_kerSubcomodule {R : Type u} {L : Type v} {C : Type w} {D : Type w'}
    [CommRing R] [Semiring L] [Bialgebra R L] [Module.Flat R L]
    [Semiring C] [Algebra R C] [ComoduleAlgebra R L C]
    [Semiring D] [Algebra R D] [ComoduleAlgebra R L D]
    (f : Hom R L C D) {c : C} :
    c ∈ kerSubcomodule f ↔ f c = 0 := by
  rw [kerSubcomodule_def, Comodule.Hom.mem_ker, Hom.toComoduleHom_apply]

/-- `kerSubcomodule (charEval t)` is the largest right `L`-subcomodule of `C` contained in `ker t`.
-/
theorem le_kerSubcomodule_charEval_iff {R : Type u} {L : Type v} {C : Type w}
    [CommRing R] [Semiring L] [Bialgebra R L] [Module.Flat R L]
    [Semiring C] [Algebra R C] [ComoduleAlgebra R L C]
    (t : C →ₐ[R] R) (U : Subcomodule R L C) :
    U ≤ kerSubcomodule (charEval (R := R) (L := L) t) ↔
      U.toSubmodule ≤ LinearMap.ker t.toLinearMap := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Subcomodule.toSubmodule_le_toSubmodule.mpr h).trans
      ((toSubmodule_kerSubcomodule _).le.trans (ker_charEval_le_ker t))
  · rw [← Subcomodule.toSubmodule_le_toSubmodule, toSubmodule_kerSubcomodule]
    exact le_ker_charEval_of_subcomodule t U h

section QuotientComoduleAlgebra

variable {R : Type u} {L : Type v} {C : Type w} [CommRing R] [Semiring L] [Bialgebra R L]
  [Ring C] [Algebra R C] [ComoduleAlgebra R L C]

/-- Canonical quotient projection `C → C ⧸ I` as an equivariant comodule algebra morphism,
equipping `C ⧸ I` with upstream `TauCeti.ComoduleAlgebra.quotient`. -/
noncomputable def quotientMkHom (I : Ideal C) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := L) a ∈
      I.map (S := C ⊗[R] L) (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] L)) :
    let _ := quotient (R := R) (H := L) I hI
    Hom R L C (C ⧸ I) :=
  let _ := quotient (R := R) (H := L) I hI
  { toAlgHom := Ideal.Quotient.mkₐ R I
    map_coact' := quotient_coactAlgHom_comp_mk I hI }

@[simp]
theorem quotientMkHom_apply (I : Ideal C) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := L) a ∈
      I.map (S := C ⊗[R] L) (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] L)) (c : C) :
    quotientMkHom (R := R) (L := L) I hI c = Ideal.Quotient.mk I c := (rfl)

end QuotientComoduleAlgebra

section FirstIsomorphismTheorem

variable {K : Type u} {L : Type v} {C : Type w} {D : Type w'}
  [Field K] [Ring L] [Bialgebra K L]
  [Ring C] [Algebra K C] [ComoduleAlgebra K L C]
  [Ring D] [Algebra K D] [ComoduleAlgebra K L D]

/-- For any equivariant comodule algebra morphism `f : Hom K L C D` over a field `K`, the kernel
ideal `RingHom.ker f.toAlgHom.toRingHom` is coaction-stable. -/
theorem ker_ringHom_coact_mem (f : Hom K L C D) :
    ∀ c ∈ RingHom.ker f.toAlgHom.toRingHom,
      Comodule.coact (R := K) (C := L) c ∈
        (RingHom.ker f.toAlgHom.toRingHom).map (S := C ⊗[K] L)
          (Algebra.TensorProduct.includeLeft : C →ₐ[K] C ⊗[K] L) := by
  have : Module.Free K L := Module.Free.of_divisionRing K L
  have : Module.Flat K L := Module.Flat.of_free
  intro c hc
  change Comodule.coact (R := K) (C := L) c ∈
    ((RingHom.ker f.toAlgHom.toRingHom).map
      Algebra.TensorProduct.includeLeftRingHom).restrictScalars K
  rw [Ideal.map_includeLeft_eq]
  have hsub : (RingHom.ker f.toAlgHom.toRingHom).restrictScalars K =
      (kerSubcomodule f).carrier := by
    ext x
    change x ∈ RingHom.ker f.toAlgHom.toRingHom ↔ x ∈ kerSubcomodule f
    rw [RingHom.mem_ker, mem_kerSubcomodule]
    rfl
  have hmem : c ∈ kerSubcomodule f := (mem_kerSubcomodule f).mpr (RingHom.mem_ker.mp hc)
  obtain ⟨t, ht⟩ := (kerSubcomodule f).coact_mem hmem
  rw [← LinearMap.rTensor_def] at ht
  refine ⟨(Submodule.inclusion hsub.ge).rTensor L t, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hinc : ((RingHom.ker f.toAlgHom.toRingHom).restrictScalars K).subtype ∘ₗ
      Submodule.inclusion hsub.ge = (kerSubcomodule f).carrier.subtype := rfl
  rw [hinc, ht]

/-- Induced right `L`-comodule algebra structure on the quotient
`C ⧸ RingHom.ker f.toAlgHom.toRingHom` for `f : Hom K L C D` over a field `K`. -/
noncomputable instance Hom.instComoduleAlgebraQuotientKer (f : Hom K L C D) :
    ComoduleAlgebra K L (C ⧸ RingHom.ker f.toAlgHom.toRingHom) :=
  quotient (R := K) (H := L) (RingHom.ker f.toAlgHom.toRingHom) (ker_ringHom_coact_mem f)

/-- Canonical `K`-linear equivalence identifying `f.toAlgHom.range` with `f.toComoduleHom.range`.
-/
def Hom.rangeEquivSubcomodule (f : Hom K L C D) :
    f.toAlgHom.range ≃ₗ[K] f.toComoduleHom.range where
  toFun x := ⟨x.val, Comodule.Hom.mem_range.mpr (by
    obtain ⟨c, hc⟩ := (AlgHom.mem_range f.toAlgHom).mp x.property
    exact ⟨c, by rw [Hom.toComoduleHom_apply]; exact hc⟩)⟩
  invFun x := ⟨x.val, (AlgHom.mem_range f.toAlgHom).mpr (by
    obtain ⟨c, hc⟩ := Comodule.Hom.mem_range.mp x.property
    exact ⟨c, by rw [Hom.toAlgHom_apply, ← Hom.toComoduleHom_apply]; exact hc⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The induced right `L`-coaction on `f.toAlgHom.range` transported from
`f.toComoduleHom.range.inducedCoact`. -/
noncomputable def Hom.rangeCoact (f : Hom K L C D) :
    f.toAlgHom.range →ₗ[K] f.toAlgHom.range ⊗[K] L :=
  let _ : Module.Free K L := Module.Free.of_divisionRing K L
  let _ : Module.Flat K L := Module.Flat.of_free
  (Hom.rangeEquivSubcomodule f).symm.toLinearMap.rTensor L ∘ₗ
    f.toComoduleHom.range.inducedCoact ∘ₗ (Hom.rangeEquivSubcomodule f).toLinearMap

/-- Applying the ambient inclusion to `Hom.rangeCoact f` recovers the ambient coaction on `D`. -/
theorem Hom.val_rTensor_comp_rangeCoact (f : Hom K L C D) :
    f.toAlgHom.range.val.toLinearMap.rTensor L ∘ₗ Hom.rangeCoact f =
      Comodule.coact (R := K) (C := L) (M := D) ∘ₗ f.toAlgHom.range.val.toLinearMap := by
  have : Module.Free K L := Module.Free.of_divisionRing K L
  have : Module.Flat K L := Module.Flat.of_free
  refine LinearMap.ext fun x ↦ ?_
  let N : Subcomodule K L D := f.toComoduleHom.range
  let e := Hom.rangeEquivSubcomodule f
  have hcomp :
      f.toAlgHom.range.val.toLinearMap ∘ₗ e.symm.toLinearMap = SMulMemClass.subtype N :=
    LinearMap.ext fun _ ↦ rfl
  change f.toAlgHom.range.val.toLinearMap.rTensor L
      (e.symm.toLinearMap.rTensor L (N.inducedCoact (e x))) = _
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]
  exact N.subtype_rTensor_inducedCoact (e x)

/-- Induced right `L`-comodule structure on the image subalgebra `f.toAlgHom.range` over a
field `K`. -/
noncomputable instance Hom.instComoduleRange (f : Hom K L C D) :
    Comodule K L f.toAlgHom.range :=
  let _ : Module.Free K (L ⊗[K] L) := Module.Free.of_divisionRing K (L ⊗[K] L)
  let _ : Module.Flat K (L ⊗[K] L) := Module.Flat.of_free
  Comodule.ofInjective (Hom.rangeCoact f) f.toAlgHom.range.val.toLinearMap Subtype.val_injective
    (Module.Flat.rTensor_preserves_injective_linearMap f.toAlgHom.range.val.toLinearMap
      Subtype.val_injective)
    (Hom.val_rTensor_comp_rangeCoact f)

/-- Coercing the coaction on `f.toAlgHom.range` into `D ⊗[K] L` recovers the ambient coaction. -/
@[simp]
theorem Hom.val_rTensor_coact_range (f : Hom K L C D) (x : f.toAlgHom.range) :
    f.toAlgHom.range.val.toLinearMap.rTensor L
        (Comodule.coact (R := K) (C := L) (M := f.toAlgHom.range) x) =
      Comodule.coact (R := K) (C := L) (x : D) := by
  have hco : Comodule.coact (R := K) (C := L) (M := f.toAlgHom.range) = Hom.rangeCoact f :=
    Comodule.ofInjective_coact ..
  rw [hco]
  exact LinearMap.congr_fun (Hom.val_rTensor_comp_rangeCoact f) x

/-- Induced right `L`-comodule algebra structure on the image subalgebra `f.toAlgHom.range` over a
field `K`. -/
noncomputable instance Hom.instComoduleAlgebraRange (f : Hom K L C D) :
    ComoduleAlgebra K L f.toAlgHom.range where
  toComodule := Hom.instComoduleRange f
  coact_one := by
    have : Module.Free K L := Module.Free.of_divisionRing K L
    have : Module.Flat K L := Module.Flat.of_free
    apply Module.Flat.rTensor_preserves_injective_linearMap f.toAlgHom.range.val.toLinearMap
      Subtype.val_injective
    rw [Hom.val_rTensor_coact_range]
    simp [Algebra.TensorProduct.one_def]
  coact_mul x y := by
    have : Module.Free K L := Module.Free.of_divisionRing K L
    have : Module.Flat K L := Module.Flat.of_free
    apply Module.Flat.rTensor_preserves_injective_linearMap f.toAlgHom.range.val.toLinearMap
      Subtype.val_injective
    have hmap : f.toAlgHom.range.val.toLinearMap.rTensor L =
        (Algebra.TensorProduct.map f.toAlgHom.range.val (AlgHom.id K L)).toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ by simp
    have hmul :
        f.toAlgHom.range.val.toLinearMap.rTensor L
            (Comodule.coact (R := K) (C := L) x * Comodule.coact (R := K) (C := L) y) =
          f.toAlgHom.range.val.toLinearMap.rTensor L (Comodule.coact (R := K) (C := L) x) *
            f.toAlgHom.range.val.toLinearMap.rTensor L (Comodule.coact (R := K) (C := L) y) := by
      rw [hmap]
      exact map_mul (Algebra.TensorProduct.map f.toAlgHom.range.val (AlgHom.id K L)) _ _
    rw [Hom.val_rTensor_coact_range, hmul, Hom.val_rTensor_coact_range,
      Hom.val_rTensor_coact_range]
    simp

private noncomputable def quotientKerLiftAlgHom (f : Hom K L C D) :
    (C ⧸ RingHom.ker f.toAlgHom.toRingHom) →ₐ[K] f.toAlgHom.range :=
  Ideal.Quotient.liftₐ (RingHom.ker f.toAlgHom.toRingHom) f.toAlgHom.rangeRestrict
    fun _ hc ↦ Subtype.ext (RingHom.mem_ker.mp hc)

private lemma quotientKerLiftAlgHom_mk (f : Hom K L C D) (c : C) :
    quotientKerLiftAlgHom f (Ideal.Quotient.mk (RingHom.ker f.toAlgHom.toRingHom) c) =
      f.toAlgHom.rangeRestrict c := by
  have h := DFunLike.congr_fun
    (Ideal.Quotient.liftₐ_comp (RingHom.ker f.toAlgHom.toRingHom) f.toAlgHom.rangeRestrict
      fun _ hx ↦ Subtype.ext (RingHom.mem_ker.mp hx)) c
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  exact h

private lemma quotientKerLiftAlgHom_bijective (f : Hom K L C D) :
    Function.Bijective (quotientKerLiftAlgHom f) := by
  let I := RingHom.ker f.toAlgHom.toRingHom
  refine ⟨?_, fun ⟨_, c, hc⟩ ↦
    ⟨Ideal.Quotient.mk I c, Subtype.ext (by rw [quotientKerLiftAlgHom_mk]; exact hc)⟩⟩
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hval := congrArg Subtype.val hq
  rw [quotientKerLiftAlgHom_mk] at hval
  exact RingHom.mem_ker.mpr hval

private lemma quotientKerLiftAlgHom_map_coact (f : Hom K L C D) :
    (coactAlgHom K L f.toAlgHom.range).comp (quotientKerLiftAlgHom f) =
      (Algebra.TensorProduct.map (quotientKerLiftAlgHom f) (AlgHom.id K L)).comp
        (coactAlgHom K L (C ⧸ RingHom.ker f.toAlgHom.toRingHom)) := by
  have : Module.Free K L := Module.Free.of_divisionRing K L
  have : Module.Flat K L := Module.Flat.of_free
  let I := RingHom.ker f.toAlgHom.toRingHom
  refine AlgHom.ext fun q ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
  apply Module.Flat.rTensor_preserves_injective_linearMap f.toAlgHom.range.val.toLinearMap
    Subtype.val_injective
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coactAlgHom_apply, coactAlgHom_apply,
    Hom.val_rTensor_coact_range, quotientKerLiftAlgHom_mk, quotient_coact_mk]
  have hmap :
      f.toAlgHom.range.val.toLinearMap.rTensor L ∘ₗ
          (Algebra.TensorProduct.map (quotientKerLiftAlgHom f) (AlgHom.id K L)).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K I) (AlgHom.id K L)).toLinearMap =
        f.toAlgHom.toLinearMap.rTensor L :=
    TensorProduct.ext' fun x l ↦ by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply,
        Subalgebra.coe_val]
      rw [show Ideal.Quotient.mk I x =
          Ideal.Quotient.mk (RingHom.ker f.toAlgHom.toRingHom) x from rfl,
        quotientKerLiftAlgHom_mk]
      rfl
  have h := LinearMap.congr_fun hmap (Comodule.coact (R := K) (C := L) c)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  rw [h, LinearMap.rTensor_def, f.map_coact_apply]
  rfl

/-- **First Isomorphism Theorem for right comodule algebras over a field `K`**: any equivariant
comodule algebra morphism `f : Hom K L C D` induces a canonical equivariant equivalence
`(C ⧸ RingHom.ker f.toAlgHom.toRingHom) ≃ f.toAlgHom.range`. -/
noncomputable def Hom.quotientKerEquivRange (f : Hom K L C D) :
    Equiv K L (C ⧸ RingHom.ker f.toAlgHom.toRingHom) f.toAlgHom.range where
  toAlgEquiv := AlgEquiv.ofBijective (quotientKerLiftAlgHom f) (quotientKerLiftAlgHom_bijective f)
  map_coact' := quotientKerLiftAlgHom_map_coact f

/-- Definitional forward evaluation of `Hom.quotientKerEquivRange` on a quotient class. -/
@[grind =]
theorem Hom.quotientKerEquivRange_mk (f : Hom K L C D) (c : C) :
    (Hom.quotientKerEquivRange f
      (Ideal.Quotient.mk (RingHom.ker (f.toAlgHom : C →+* D)) c) : D) = f c :=
  congrArg Subtype.val (quotientKerLiftAlgHom_mk f c)

/-- Evaluating `(Hom.quotientKerEquivRange f).symm` on `⟨f c, _⟩` recovers the quotient class
of `c`. -/
@[grind =]
theorem Hom.quotientKerEquivRange_symm_apply (f : Hom K L C D) (c : C) :
    (Hom.quotientKerEquivRange f).symm ⟨f c, ⟨c, rfl⟩⟩ =
      Ideal.Quotient.mk (RingHom.ker (f.toAlgHom : C →+* D)) c := by
  apply EquivLike.injective (Hom.quotientKerEquivRange f)
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (Hom.quotientKerEquivRange_mk f c).symm

end FirstIsomorphismTheorem

end KernelQuotientAndFirstIso

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` is a right Hopf
Galois object, a left Hopf Galois object, a Hopf bi-Galois object, and cleft over `ℚ`. -/
theorem zmod2Rat_biGalois_and_cleft_witness :
    let K := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
    IsRightHopfGaloisObject ℚ K K ∧
      Coalgebra.LeftComoduleAlgebra.IsLeftHopfGaloisObject ℚ K K ∧
      IsBiGaloisObject ℚ K K K ∧ IsCleft ℚ K K :=
  ⟨isRightHopfGaloisObject_self ℚ _,
    Coalgebra.LeftComoduleAlgebra.isLeftHopfGaloisObject_self ℚ _,
    isBiGaloisObject_self ℚ _, isCleft_self ℚ _⟩

/-- Negative `[Nontrivial]` witness: `ℚ` with the trivial coaction of the nontrivial Hopf algebra
`MonoidAlgebra ℚ (Multiplicative (ZMod 2))` is not a right Hopf Galois object. -/
theorem trivial_rat_not_rightHopfGalois_witness :
    let K := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
    let _ : ComoduleAlgebra ℚ K ℚ := trivial
    ¬ IsRightHopfGaloisObject ℚ K ℚ := by
  intro K _ hG
  have hsurj : Function.Surjective (totalCanonicalMap ℚ K ℚ) := hG.bijective.2
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  obtain ⟨z, hz⟩ := hsurj ((1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single σ (1 : ℚ))
  let coeffSigma : K →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ x.coeff σ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let proj : (ℚ ⊗[ℚ] K) →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₂ coeffSigma)
  have hzero : ∀ w : ℚ ⊗[ℚ] ℚ, proj (totalCanonicalMap ℚ K ℚ w) = 0 := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : Comodule.coact (R := ℚ) (C := K) b = b ⊗ₜ[ℚ] (1 : K) :=
        coact_algebraMap (R := ℚ) (H := K) (A := ℚ) b
      rw [totalCanonicalMap_tmul, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change (a * b) * (1 : K).coeff σ = 0
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (by decide : σ ≠ 1), mul_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  have hp := congrArg proj hz
  rw [hzero z] at hp
  have hone : proj ((1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single σ (1 : ℚ)) = 1 := by
    change (1 : ℚ) * (MonoidAlgebra.single σ (1 : ℚ)).coeff σ = 1
    simp
  rw [hone] at hp
  exact zero_ne_one hp

end Witnesses

end TauCeti.ComoduleAlgebra
