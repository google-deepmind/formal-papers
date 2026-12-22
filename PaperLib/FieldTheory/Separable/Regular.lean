module

public import PaperLib.FieldTheory.Separable.MacLane

import Mathlib.Algebra.Field.ULift
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.FunctionField.ConstantExtension.NonreducedTensorProduct
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.RatFunc.PIndependent
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Regular Field Extensions and Domain Base Change

Following Weil and Lang, a field extension `F / k` is *regular* (`Algebra.IsRegularExtension k F`)
if `F / k` is transcendentally separable (`Algebra.IsTranscendentalSeparable k F`) and `k` is
integrally closed (equivalently, algebraically closed) in `F` (`IsIntegrallyClosedIn k F`).

Building on Mac Lane's theorem (`PaperLib.FieldTheory.Separable.MacLane`) and the tensor-product
domain criteria in `TauCeti.FieldTheory.Separable.Regular`,
`TauCeti.FieldTheory.AlgebraicClosure`, and `TauCeti.RingTheory.TensorProduct.IsDomain`, this
module establishes the six-way characterization of regular extensions via integral-domain tensor
products, permanence laws under purely transcendental extensions, algebraically closed and perfect
bases, subextensions, towers, and fraction fields of base-changed tensor products, together with
explicit `[Nontrivial]` witnesses demonstrating the logical independence of transcendental
separability and exactness of the constant field.

## Main declarations

* `Algebra.IsRegularExtension`: typeclass predicate asserting that a field extension `F / k` is
  transcendentally separable and `k` is integrally closed in `F`.
* `Algebra.isRegularExtension_def`, `Algebra.isRegularExtension_iff`,
  `Algebra.isRegularExtension_iff_algebraicClosure_eq_bot`,
  `Algebra.IsRegularExtension.isGeometricallyReduced`,
  `Algebra.IsRegularExtension.algebraicClosure_eq_bot`,
  `Algebra.IsRegularExtension.mem_range_algebraMap_of_isAlgebraic`,
  `AlgEquiv.isRegularExtension`, `AlgEquiv.isRegularExtension_iff`: foundational API, geometric
  reducedness, triviality of the relative algebraic closure `algebraicClosure k F = ⊥`, constant
  descent for algebraic elements, and invariance under `k`-algebra equivalences.
* `Algebra.IsRegularExtension.isDomain_tensorProduct`,
  `Algebra.IsRegularExtension.isDomain_tensorProduct'`,
  `Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed`,
  `Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed'`,
  `Algebra.isRegularExtension_iff_isGeometricallyReduced_and_isIntegrallyClosedIn`,
  `Algebra.isRegularExtension_iff_isDomain_algebraicClosure_tensorProduct`,
  `Algebra.isRegularExtension_iff_isDomain_tensorProduct_algebraicClosure`,
  `Algebra.isRegularExtension_tfae`: equivalence of regularity of `F / k` with geometric
  reducedness plus exact constants, with `F ⊗[k] A` being an integral domain for every commutative
  `k`-algebra domain `A` (and for every field extension `L / k`), with `AlgebraicClosure k ⊗[k] F`
  being an integral domain, and with `Ω ⊗[k] F` being an integral domain for some algebraically
  closed `k`-field `Ω`.
* `Algebra.instIsRegularExtensionFractionRingMvPolynomial`, `RatFunc.instIsRegularExtension`,
  `Algebra.IsRegularExtension.of_isAlgClosed`,
  `Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField`,
  `Algebra.IsRegularExtension.of_algHom`, `Algebra.IsRegularExtension.tower_bot`,
  `Algebra.IsRegularExtension.trans`,
  `Algebra.IsRegularExtension.of_isFractionRing_tensorProduct`,
  `Algebra.IsRegularExtension.fractionRing_tensorProduct`: permanence of regularity for purely
  transcendental extensions, extensions of algebraically closed and perfect fields, subextensions,
  towers, and fraction fields of `F ⊗[k] K`.
* `Algebra.exists_isSeparable_and_not_isRegularExtension_rat_witness`,
  `Algebra.exists_isIntegrallyClosedIn_and_not_isRegularExtension_witness`: `[Nontrivial]`
  witnesses establishing the independence of transcendental separability and exactness of the
  constant field.
-/

@[expose] public section

open Polynomial
open scoped TensorProduct

/-! ### Definition and basic API for regular field extensions -/

section Basic

/-- Following Weil and Lang, a field extension `F / k` is *regular* if `F / k` is transcendentally
separable and `k` is integrally closed (equivalently, algebraically closed) in `F`. -/
class Algebra.IsRegularExtension (k F : Type*) [Field k] [Field F] [Algebra k F] : Prop where
  /-- A regular field extension is transcendentally separable over its base field. -/
  isTranscendentalSeparable : Algebra.IsTranscendentalSeparable k F
  /-- In a regular field extension `F / k`, the base field `k` is integrally closed in `F`. -/
  isIntegrallyClosedIn : IsIntegrallyClosedIn k F

attribute [instance] Algebra.IsRegularExtension.isTranscendentalSeparable
  Algebra.IsRegularExtension.isIntegrallyClosedIn

/-- Propositional unfolding equation for `Algebra.IsRegularExtension`. -/
theorem Algebra.isRegularExtension_def (k F : Type*) [Field k] [Field F] [Algebra k F] :
    Algebra.IsRegularExtension k F =
      (Algebra.IsTranscendentalSeparable k F ∧ IsIntegrallyClosedIn k F) :=
  propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A field extension `F / k` is regular if and only if `F / k` is transcendentally separable and
`k` is integrally closed in `F`. -/
@[simp, grind =]
theorem Algebra.isRegularExtension_iff (k F : Type*) [Field k] [Field F] [Algebra k F] :
    Algebra.IsRegularExtension k F ↔
      Algebra.IsTranscendentalSeparable k F ∧ IsIntegrallyClosedIn k F :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A field extension `F / k` is regular if and only if `F / k` is transcendentally separable and
the relative algebraic closure `algebraicClosure k F` of `k` in `F` is `⊥`. -/
theorem Algebra.isRegularExtension_iff_algebraicClosure_eq_bot
    (k F : Type*) [Field k] [Field F] [Algebra k F] :
    Algebra.IsRegularExtension k F ↔
      Algebra.IsTranscendentalSeparable k F ∧ algebraicClosure k F = ⊥ := by
  rw [Algebra.isRegularExtension_iff, TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn]

namespace Algebra.IsRegularExtension

/-- Every regular field extension is geometrically reduced over its base field. -/
instance (priority := low) isGeometricallyReduced
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsRegularExtension k F] :
    Algebra.IsGeometricallyReduced k F :=
  (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k F).mp inferInstance

end Algebra.IsRegularExtension

/-- In a regular field extension `F / k`, the relative algebraic closure of `k` in `F` is `⊥`. -/
theorem Algebra.IsRegularExtension.algebraicClosure_eq_bot
    (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra.IsRegularExtension k F] :
    algebraicClosure k F = ⊥ :=
  TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr
    (Algebra.IsRegularExtension.isIntegrallyClosedIn (k := k) (F := F))

/-- In a regular field extension `F / k`, every element of `F` that is algebraic over `k` lies in
the image of `algebraMap k F`. -/
theorem Algebra.IsRegularExtension.mem_range_algebraMap_of_isAlgebraic
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsRegularExtension k F]
    {x : F} (hx : IsAlgebraic k x) :
    x ∈ Set.range (algebraMap k F) :=
  TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
    (Algebra.IsRegularExtension.isIntegrallyClosedIn (k := k) (F := F)) x hx

/-- Regularity of field extensions transfers along `k`-algebra equivalences. -/
theorem AlgEquiv.isRegularExtension {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') [Algebra.IsRegularExtension k F] :
    Algebra.IsRegularExtension k F' :=
  ⟨Algebra.IsTranscendentalSeparable.of_algHom e.symm.toAlgHom,
    e.isIntegrallyClosedIn.mp inferInstance⟩

/-- A `k`-algebra equivalence of field extensions preserves and reflects regularity over `k`. -/
theorem AlgEquiv.isRegularExtension_iff {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') :
    Algebra.IsRegularExtension k F ↔ Algebra.IsRegularExtension k F' :=
  ⟨fun _ ↦ e.isRegularExtension, fun _ ↦ e.symm.isRegularExtension⟩

end Basic

/-! ### Six-way characterization via integral-domain tensor products -/

section Characterization

namespace Algebra.IsRegularExtension

/-- If `F / k` is a regular field extension, then `F ⊗[k] A` is an integral domain for every
commutative `k`-algebra `A` that is an integral domain. -/
instance isDomain_tensorProduct
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsRegularExtension k F]
    (A : Type*) [CommRing A] [IsDomain A] [Algebra k A] :
    IsDomain (F ⊗[k] A) :=
  TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced
    (Algebra.IsRegularExtension.isIntegrallyClosedIn (k := k) (F := F)) A

end Algebra.IsRegularExtension

/-- Symmetric form of `Algebra.IsRegularExtension.isDomain_tensorProduct`: if `F / k` is a regular
field extension, then `A ⊗[k] F` is an integral domain for every commutative `k`-algebra `A` that
is an integral domain. -/
theorem Algebra.IsRegularExtension.isDomain_tensorProduct'
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsRegularExtension k F]
    (A : Type*) [CommRing A] [IsDomain A] [Algebra k A] :
    IsDomain (A ⊗[k] F) :=
  (Algebra.TensorProduct.comm k A F).toMulEquiv.isDomain

/-- If `Ω` is an algebraically closed field over `k` such that `Ω ⊗[k] F` is an integral domain,
then `F / k` is a regular field extension. -/
theorem Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Ω : Type*) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsDomain (Ω ⊗[k] F)] :
    Algebra.IsRegularExtension k F := by
  have hgeom : Algebra.IsGeometricallyReduced k F :=
    Algebra.IsGeometricallyReduced.of_isReduced_tensorProduct Ω
  have : IsDomain (F ⊗[k] Ω) := (Algebra.TensorProduct.comm k F Ω).toMulEquiv.isDomain
  have hbot : algebraicClosure k F = ⊥ :=
    TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct Ω
  exact ⟨(Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k F).mpr hgeom,
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp hbot⟩

/-- Symmetric form of `Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed`: if
`Ω` is an algebraically closed field over `k` such that `F ⊗[k] Ω` is an integral domain, then
`F / k` is a regular field extension. -/
theorem Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed'
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Ω : Type*) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsDomain (F ⊗[k] Ω)] :
    Algebra.IsRegularExtension k F := by
  have : IsDomain (Ω ⊗[k] F) := (Algebra.TensorProduct.comm k Ω F).toMulEquiv.isDomain
  exact Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed Ω

/-- A field extension `F / k` is regular if and only if `F` is geometrically reduced over `k` and
`k` is integrally closed in `F`. -/
theorem Algebra.isRegularExtension_iff_isGeometricallyReduced_and_isIntegrallyClosedIn
    (k F : Type*) [Field k] [Field F] [Algebra k F] :
    Algebra.IsRegularExtension k F ↔
      Algebra.IsGeometricallyReduced k F ∧ IsIntegrallyClosedIn k F := by
  rw [Algebra.isRegularExtension_iff, Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced]

/-- A field extension `F / k` is regular if and only if `AlgebraicClosure k ⊗[k] F` is an integral
domain. -/
theorem Algebra.isRegularExtension_iff_isDomain_algebraicClosure_tensorProduct
    (k F : Type*) [Field k] [Field F] [Algebra k F] :
    Algebra.IsRegularExtension k F ↔ IsDomain (AlgebraicClosure k ⊗[k] F) :=
  ⟨fun _ ↦ Algebra.IsRegularExtension.isDomain_tensorProduct' (AlgebraicClosure k),
    fun _ ↦ Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed
      (AlgebraicClosure k)⟩

/-- A field extension `F / k` is regular if and only if `F ⊗[k] AlgebraicClosure k` is an integral
domain. -/
theorem Algebra.isRegularExtension_iff_isDomain_tensorProduct_algebraicClosure
    (k F : Type*) [Field k] [Field F] [Algebra k F] :
    Algebra.IsRegularExtension k F ↔ IsDomain (F ⊗[k] AlgebraicClosure k) :=
  ⟨fun _ ↦ Algebra.IsRegularExtension.isDomain_tensorProduct (AlgebraicClosure k),
    fun _ ↦ Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed'
      (AlgebraicClosure k)⟩

/-- Six-way characterization of regular field extensions `F / k`:
1. `F / k` is regular (`F / k` is transcendentally separable and `k` is integrally closed in `F`);
2. `F` is geometrically reduced over `k` and `k` is integrally closed in `F`;
3. `F ⊗[k] A` is an integral domain for every commutative `k`-algebra `A` that is a domain;
4. `F ⊗[k] L` is an integral domain for every field extension `L / k`;
5. `AlgebraicClosure k ⊗[k] F` is an integral domain;
6. there exists an algebraically closed `k`-field `Ω` such that `Ω ⊗[k] F` is an integral domain. -/
theorem Algebra.isRegularExtension_tfae.{u, v}
    (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] :
    List.TFAE
      [Algebra.IsRegularExtension k F,
        Algebra.IsGeometricallyReduced k F ∧ IsIntegrallyClosedIn k F,
        ∀ (A : Type (max u v)) [CommRing A] [IsDomain A] [Algebra k A], IsDomain (F ⊗[k] A),
        ∀ (L : Type (max u v)) [Field L] [Algebra k L], IsDomain (F ⊗[k] L),
        IsDomain (AlgebraicClosure k ⊗[k] F),
        ∃ (Ω : Type (max u v)) (_ : Field Ω) (_ : Algebra k Ω),
          IsAlgClosed Ω ∧ IsDomain (Ω ⊗[k] F)] := by
  tfae_have 1 → 2 :=
    (Algebra.isRegularExtension_iff_isGeometricallyReduced_and_isIntegrallyClosedIn k F).mp
  tfae_have 2 → 3 := fun ⟨_, hex⟩ A _ _ _ ↦
    TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hex A
  tfae_have 3 → 4 := fun h L _ _ ↦ h L
  tfae_have 4 → 6 := fun h ↦ by
    let Ω : Type (max u v) := AlgebraicClosure (ULift.{v} k)
    let instA : Algebra k Ω :=
      ((algebraMap (ULift.{v} k) Ω).comp (algebraMap k (ULift.{v} k))).toAlgebra
    have : IsDomain (F ⊗[k] Ω) := h Ω
    have : IsDomain (Ω ⊗[k] F) := (Algebra.TensorProduct.comm k Ω F).toMulEquiv.isDomain
    exact ⟨Ω, inferInstance, instA, inferInstance, this⟩
  tfae_have 6 → 5 := fun ⟨Ω, _, _, _, _⟩ ↦ by
    have : Algebra.IsRegularExtension k F :=
      Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed Ω
    exact Algebra.IsRegularExtension.isDomain_tensorProduct' (AlgebraicClosure k)
  tfae_have 5 → 1 := fun _ ↦
    Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed (AlgebraicClosure k)
  tfae_finish

end Characterization

/-! ### Permanence properties of regular extensions -/

section Permanence

namespace Algebra

/-- Every multivariate rational function field `FractionRing (MvPolynomial σ k)` is a regular
extension of `k`. -/
instance instIsRegularExtensionFractionRingMvPolynomial
    (k σ : Type*) [Field k] :
    Algebra.IsRegularExtension k (FractionRing (MvPolynomial σ k)) :=
  Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed' (AlgebraicClosure k)

end Algebra

namespace RatFunc

/-- The univariate rational function field `RatFunc k` is a regular extension of `k`. -/
instance instIsRegularExtension (k : Type*) [Field k] :
    Algebra.IsRegularExtension k (RatFunc k) :=
  ⟨inferInstance, TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
    (TauCeti.algebraicClosure_ratFunc k)⟩

end RatFunc

namespace Algebra.IsRegularExtension

/-- Over an algebraically closed base field `k`, every field extension `F / k` is regular. -/
instance (priority := low) of_isAlgClosed
    {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] :
    Algebra.IsRegularExtension k F := by
  have : IsDomain (k ⊗[k] F) := (Algebra.TensorProduct.lid k F).toMulEquiv.isDomain
  exact Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed k

end Algebra.IsRegularExtension

/-- Over a perfect base field `k`, a field extension `F / k` is regular if and only if `k` is
integrally closed in `F`. -/
theorem Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField
    (k F : Type*) [Field k] [PerfectField k] [Field F] [Algebra k F] :
    Algebra.IsRegularExtension k F ↔ IsIntegrallyClosedIn k F :=
  ⟨fun h ↦ h.isIntegrallyClosedIn, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Regularity descends along `k`-algebra homomorphisms of field extensions. -/
theorem Algebra.IsRegularExtension.of_algHom {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] (f : E →ₐ[k] F) [Algebra.IsRegularExtension k F] :
    Algebra.IsRegularExtension k E :=
  ⟨Algebra.IsTranscendentalSeparable.of_algHom f, f.isIntegrallyClosedIn f.injective inferInstance⟩

/-- In a tower of fields `k → E → F`, if `F / k` is regular, then the subextension `E / k` is
regular. -/
theorem Algebra.IsRegularExtension.tower_bot (k E F : Type*) [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    [Algebra.IsRegularExtension k F] :
    Algebra.IsRegularExtension k E :=
  Algebra.IsRegularExtension.of_algHom (IsScalarTower.toAlgHom k E F)

/-- Regularity is transitive across towers of field extensions `k → E → F`. -/
theorem Algebra.IsRegularExtension.trans (k E F : Type*) [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    [Algebra.IsRegularExtension k E] [Algebra.IsRegularExtension E F] :
    Algebra.IsRegularExtension k F := by
  let Ω := AlgebraicClosure k
  have : IsDomain (E ⊗[k] Ω) := Algebra.IsRegularExtension.isDomain_tensorProduct Ω
  have : IsDomain (F ⊗[E] (E ⊗[k] Ω)) :=
    Algebra.IsRegularExtension.isDomain_tensorProduct (E ⊗[k] Ω)
  have : IsDomain (F ⊗[k] Ω) :=
    (Algebra.TensorProduct.cancelBaseChange k E E F Ω).symm.toMulEquiv.isDomain
  exact Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed' Ω

end Permanence

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- Base change of a regular extension `F / k` along an arbitrary field extension `K / k`: any
fraction field `Q` of the integral domain `F ⊗[k] K` (equipped with the induced `K`-algebra
structure) is a regular extension of `K`. -/
theorem Algebra.IsRegularExtension.of_isFractionRing_tensorProduct
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsRegularExtension k F]
    (K Q : Type*) [Field K] [Field Q] [Algebra k K]
    [Algebra (F ⊗[k] K) Q] [Algebra K Q] [IsScalarTower K (F ⊗[k] K) Q]
    [IsFractionRing (F ⊗[k] K) Q] :
    Algebra.IsRegularExtension K Q := by
  let Ω := AlgebraicClosure K
  have : IsDomain (Ω ⊗[k] F) := Algebra.IsRegularExtension.isDomain_tensorProduct' Ω
  let e : (F ⊗[k] K) ⊗[K] Ω ≃ₐ[K] Ω ⊗[k] F :=
    (Algebra.TensorProduct.comm K (F ⊗[k] K) Ω).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[K] Ω)
        (Algebra.TensorProduct.commRight k K F).symm).trans
          (Algebra.TensorProduct.cancelBaseChange k K K Ω F))
  have : IsDomain ((F ⊗[k] K) ⊗[K] Ω) := e.toMulEquiv.isDomain
  have : IsDomain (Q ⊗[K] Ω) :=
    TauCeti.isDomain_tensorProduct_of_isLocalization (nonZeroDivisors (F ⊗[k] K)) le_rfl Q Ω
  exact Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed' Ω

/-- For any regular field extension `F / k` and any field extension `K / k`, the fraction field
`FractionRing (F ⊗[k] K)` is a regular field extension of `K`. -/
theorem Algebra.IsRegularExtension.fractionRing_tensorProduct
    (k F K : Type*) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
    [Algebra.IsRegularExtension k F] :
    Algebra.IsRegularExtension K (FractionRing (F ⊗[k] K)) :=
  Algebra.IsRegularExtension.of_isFractionRing_tensorProduct (k := k) (F := F) K
    (FractionRing (F ⊗[k] K))

end BaseChange

/-! ### Independence of the two defining hypotheses -/

section Witnesses

/-- Over `ℚ`, there exists a nontrivial finite separable (hence transcendentally separable) field
extension `L / ℚ` — realized by `ℚ(i) = AdjoinRoot (X ^ 2 + 1 : ℚ[X])` — in which `ℚ` is not
integrally closed and which is therefore not a regular extension of `ℚ`. -/
theorem Algebra.exists_isSeparable_and_not_isRegularExtension_rat_witness :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      Algebra.IsSeparable ℚ L ∧ Algebra.IsTranscendentalSeparable ℚ L ∧
        ¬ IsIntegrallyClosedIn ℚ L ∧ ¬ Algebra.IsRegularExtension ℚ L := by
  let f : ℚ[X] := X ^ 2 + 1
  have hmonic : f.Monic := monic_X_pow_add_C 1 (by decide)
  have : Fact (Irreducible f) := ⟨Polynomial.irreducible_X_sq_add_one ℚ⟩
  let L := AdjoinRoot f
  have : Module.Finite ℚ L := hmonic.finite_adjoinRoot
  have hnot_ic : ¬ IsIntegrallyClosedIn ℚ L := by
    intro hic
    have hroot : eval₂ (algebraMap ℚ L) (AdjoinRoot.root f) f = 0 := AdjoinRoot.eval₂_root f
    have hint : IsIntegral ℚ (AdjoinRoot.root f) := ⟨f, hmonic, hroot⟩
    obtain ⟨q, hq⟩ := (isIntegrallyClosedIn_iff.mp hic).2 hint
    have hq0 : algebraMap ℚ L (q ^ 2 + 1) = 0 := by
      simpa [f, map_add, map_pow, hq] using hroot
    have hq_eq : q ^ 2 + 1 = 0 :=
      (algebraMap ℚ L).injective (hq0.trans (map_zero (algebraMap ℚ L)).symm)
    have hpos : 0 < q ^ 2 + 1 := by positivity
    linarith
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hnot_ic,
    fun hreg ↦ hnot_ic hreg.isIntegrallyClosedIn⟩

/-- Over the imperfect field `k = RatFunc (RatFunc (ZMod 2))` of characteristic `2`, there exists
a field extension `F / k` in which `k` is integrally closed (`IsIntegrallyClosedIn k F`), yet `F`
is neither geometrically reduced nor transcendentally separable over `k`, and hence `F / k` is not
a regular extension. -/
theorem Algebra.exists_isIntegrallyClosedIn_and_not_isRegularExtension_witness :
    let k := RatFunc (RatFunc (ZMod 2))
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F),
      IsIntegrallyClosedIn k F ∧ ¬ Algebra.IsGeometricallyReduced k F ∧
        ¬ Algebra.IsTranscendentalSeparable k F ∧ ¬ Algebra.IsRegularExtension k F := by
  intro k
  have : CharP (RatFunc (ZMod 2)) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 2 (by decide)
  have : CharP k 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod 2)) k) 2 (by decide)
  have : ExpChar k 2 := .prime Nat.prime_two
  have hab : TauCeti.IsPIndependent 2
      ![RatFunc.C (RatFunc.X : RatFunc (ZMod 2)), (RatFunc.X : k)] :=
    TauCeti.isPIndependent_ratFunc_C_X_X
  let K := AdjoinPthRoots k
  have hα : AdjoinPthRoots.root k (RatFunc.C (RatFunc.X : RatFunc (ZMod 2))) ^ 2 =
      algebraMap k K (RatFunc.C (RatFunc.X : RatFunc (ZMod 2))) :=
    AdjoinPthRoots.root_pow 2 _
  have hβ : AdjoinPthRoots.root k (RatFunc.X : k) ^ 2 = algebraMap k K (RatFunc.X : k) :=
    AdjoinPthRoots.root_pow 2 _
  obtain ⟨F, instF, instA, _, hic, hnot_red⟩ :=
    TauCeti.exists_isFunctionField_isIntegrallyClosedIn_not_isReduced_tensorProduct hab hα hβ
  have hnot_tsep : ¬ Algebra.IsTranscendentalSeparable k F := fun htsep ↦
    hnot_red (Algebra.IsTranscendentalSeparable.isReduced_tensorProduct (k := k) (K := F) K)
  have hnot_geom : ¬ Algebra.IsGeometricallyReduced k F := fun hgeom ↦
    hnot_tsep ((Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k F).mpr hgeom)
  exact ⟨F, instF, instA, hic, hnot_geom, hnot_tsep,
    fun hreg ↦ hnot_tsep hreg.isTranscendentalSeparable⟩

end Witnesses
