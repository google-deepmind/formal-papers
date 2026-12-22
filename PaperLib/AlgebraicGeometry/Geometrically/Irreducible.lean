module

public import PaperLib.AlgebraicGeometry.Geometrically.Connected

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.FieldTheory.PurelyInseparable.BaseChange
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Geometrically Irreducible Algebras, Prime-Nilradical Criteria, and Permanence

Commutative-algebraic geometric irreducibility (`Algebra.IsGeometricallyIrreducible`), its
equivalence with scheme-theoretic `AlgebraicGeometry.GeometricallyIrreducible`, prime-nilradical
and separable/algebraic closure characterizations, hierarchy bridge to
`Algebra.IsGeometricallyConnected`, dominant and injective descent over fields, localization
permanence away from the nilradical, tensor-product stability over fields, and multivariate or
univariate polynomial permanence over arbitrary commutative rings:

1. **Geometrically irreducible algebras**:
   `Algebra.IsGeometricallyIrreducible R A`, universe-polymorphic field base change
   `Algebra.IsGeometricallyIrreducible.irreducibleSpace_tensorProduct`, and residue-field closure
   criteria.
2. **Affine bridge, prime nilradicals, and permanence**
:
   `AlgebraicGeometry.geometricallyIrreducible_Spec_iff`,
   `Algebra.IsGeometricallyIrreducible.isGeometricallyConnected`,
   prime-nilradical characterization, 4-way `List.TFAE` over fields, separably/algebraically closed
   criteria, dominant and injective descent, localization permanence away from `nilradical A`,
   tensor products over fields across arbitrary universes, and `MvPolynomial σ A` / `A[X]` over any
   `CommRing R`.
3. **Functorial left actions of field automorphisms**
   ( (1)):
   `AlgebraicGeometry.baseChangeSection`, `AlgebraicGeometry.baseChangeFieldAut`, and the induced
   left `MulAction (L ≃ₐ[k] L)` structures on `↥(X ×_{Spec k} Spec L)`, `irreducibleComponents`, and
   `ConnectedComponents`, compatible with projections to `X` and `ConnectedComponents X`.
4. **Nontrivial witnesses**: `ℚ[X]` (positive) and `(AdjoinRoot (X ^ 2 + 1: ℚ[X]))[X]` (negative,
   integral and connected yet not geometrically irreducible over `ℚ`).

## Main declarations

* `RingHom.nilradical_eq_comap_of_ker_le_nilradical`,
  `Algebra.TensorProduct.ker_lTensor_quotientMk_le_nilradical`
* `Algebra.IsGeometricallyIrreducible`, `Algebra.isGeometricallyIrreducible_iff`,
  `Algebra.IsGeometricallyIrreducible.irreducibleSpace_tensorProduct`,
  `Algebra.IsGeometricallyIrreducible.connectedSpace_tensorProduct`,
  `Algebra.IsGeometricallyIrreducible.isGeometricallyConnected`,
  `Algebra.isGeometricallyIrreducible_iff_forall_algebraicClosure_residueField`,
  `Algebra.isGeometricallyIrreducible_iff_forall_separableClosure_residueField`,
  `Algebra.IsGeometricallyIrreducible.self`, `Algebra.IsGeometricallyIrreducible.irreducibleSpace`
* `AlgebraicGeometry.geometricallyIrreducible_Spec_iff`,
  `AlgebraicGeometry.geometricallyIrreducible_specAlgebraMap_iff`,
  `AlgebraicGeometry.instGeometricallyIrreducibleSpecMapAlgebraMap`,
  `AlgebraicGeometry.instGeometricallyIrreducibleSpecAlgebraMap`
* `Algebra.isGeometricallyIrreducible_iff_isPrime_nilradical`,
  `Algebra.IsGeometricallyIrreducible.tfae_over_field`,
  `Algebra.isGeometricallyIrreducible_field_iff_separableClosure`,
  `Algebra.isGeometricallyIrreducible_field_iff_algebraicClosure`,
  `Algebra.isGeometricallyIrreducible_field_iff_isPrime_nilradical_separableClosure`,
  `Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed`,
  `Algebra.IsGeometricallyIrreducible.of_isSepClosed`,
  `Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_of_isAlgClosed`
* `Algebra.IsGeometricallyIrreducible.of_denseRange_comap`,
  `Algebra.IsGeometricallyIrreducible.of_injective`,
  `Algebra.IsGeometricallyIrreducible.of_isLocalization_disjoint_nilradical`,
  `Algebra.IsGeometricallyIrreducible.localization_of_disjoint_nilradical`,
  `Algebra.IsGeometricallyIrreducible.of_isLocalization_of_isDomain`,
  `Algebra.IsGeometricallyIrreducible.fractionRing`,
  `Algebra.IsGeometricallyIrreducible.tensorProduct`,
  `Algebra.IsGeometricallyIrreducible.mvPolynomial`,
  `Algebra.IsGeometricallyIrreducible.polynomial`
* `AlgebraicGeometry.baseChangeSection`, `AlgebraicGeometry.baseChangeFieldAut`,
  `AlgebraicGeometry.instMulActionBaseChangeFieldCarrier`,
  `AlgebraicGeometry.irreducibleComponentsBaseChangeFieldAut`,
  `AlgebraicGeometry.instMulActionBaseChangeFieldIrreducibleComponents`,
  `AlgebraicGeometry.connectedComponentsBaseChangeFieldAut`,
  `AlgebraicGeometry.instMulActionBaseChangeFieldConnectedComponents`
* `Algebra.rat_polynomial_isGeometricallyIrreducible_witness`,
  `Algebra.rat_quadratic_irreducible_not_isGeometricallyIrreducible_witness`
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct Polynomial

universe u v w

/-! ### Nilradical Preimage and Tensor-Product Quotient Helpers -/

section NilradicalHelpers

/-- If the kernel of a ring homomorphism `φ : S →+* T` is contained in `nilradical S`, then
`nilradical S` is the comap of `nilradical T` along `φ`. -/
theorem RingHom.nilradical_eq_comap_of_ker_le_nilradical {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (hker : RingHom.ker φ ≤ nilradical S) :
    nilradical S = (nilradical T).comap φ := by
  ext x; simp only [Ideal.mem_comap, mem_nilradical]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [← map_pow, hn, map_zero]⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  rw [← map_pow] at hn; obtain ⟨m, hm⟩ := mem_nilradical.mp (hker (RingHom.mem_ker.mpr hn))
  exact ⟨n * m, by rw [pow_mul, hm]⟩

/-- If an ideal `I ≤ nilradical D`, then the kernel of `id_C ⊗ (D → D ⧸ I)` is contained in
`nilradical (C ⊗[R] D)`. -/
theorem Algebra.TensorProduct.ker_lTensor_quotientMk_le_nilradical {R C D : Type*} [CommRing R]
    [CommRing C] [CommRing D] [Algebra R C] [Algebra R D] {I : Ideal D} (hI : I ≤ nilradical D) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id R C) (Ideal.Quotient.mkₐ R I)).toRingHom ≤
      nilradical (C ⊗[R] D) := by
  change RingHom.ker (RingHomClass.toRingHom
    (Algebra.TensorProduct.map (AlgHom.id R C) (Ideal.Quotient.mkₐ R I))) ≤ _
  rw [Algebra.TensorProduct.lTensor_ker (A := C) (Ideal.Quotient.mkₐ R I)
    Ideal.Quotient.mk_surjective, Ideal.map_le_iff_le_comap]
  intro d hd; obtain ⟨n, hn⟩ := mem_nilradical.mp (hI (Ideal.Quotient.eq_zero_iff_mem.mp hd))
  exact mem_nilradical.mpr ⟨n, by
    change (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := D) d) ^ n = 0
    rw [← map_pow, hn, map_zero]⟩

end NilradicalHelpers

section PrivateAlgebraHelpers
private theorem isPrime_nilradical_of_ker_le_nilradical {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (hker : RingHom.ker φ ≤ nilradical S) (hT : (nilradical T).IsPrime) :
    (nilradical S).IsPrime :=
  RingHom.nilradical_eq_comap_of_ker_le_nilradical φ hker ▸ Ideal.IsPrime.comap φ

private theorem isPrime_nilradical_of_injective {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (hφ : Function.Injective φ) (hT : (nilradical T).IsPrime) :
    (nilradical S).IsPrime :=
  isPrime_nilradical_of_ker_le_nilradical φ
    (fun x hx ↦ by rw [hφ (hx.trans (map_zero φ).symm)]; exact zero_mem _) hT

private theorem isPrime_nilradical_of_isDomain (S : Type*) [CommRing S] [IsDomain S] :
    (nilradical S).IsPrime := by rw [nilradical_eq_zero, Ideal.zero_eq_bot]; exact Ideal.isPrime_bot

private theorem isPrime_nilradical_tensorProduct_of_isAlgClosed {F C D : Type*} [Field F]
    [IsAlgClosed F] [CommRing C] [CommRing D] [Algebra F C] [Algebra F D]
    (hC : (nilradical C).IsPrime) (hD : (nilradical D).IsPrime) :
    (nilradical (C ⊗[F] D)).IsPrime := by
  have : IsDomain ((C ⧸ nilradical C) ⊗[F] (D ⧸ nilradical D)) :=
    TauCeti.isDomain_tensorProduct_of_isAlgClosed _ _
  refine isPrime_nilradical_of_ker_le_nilradical
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F (nilradical C)) (AlgHom.id F D)).toRingHom ?_
    (isPrime_nilradical_of_ker_le_nilradical _
      (Algebra.TensorProduct.ker_lTensor_quotientMk_le_nilradical (R := F) le_rfl)
      (isPrime_nilradical_of_isDomain _))
  change RingHom.ker (RingHomClass.toRingHom
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ F (nilradical C)) (AlgHom.id F D))) ≤ _
  rw [Algebra.TensorProduct.rTensor_ker (C := D) (Ideal.Quotient.mkₐ F (nilradical C))
    Ideal.Quotient.mk_surjective, Ideal.map_le_iff_le_comap]
  intro c hc; obtain ⟨n, hn⟩ := mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  exact mem_nilradical.mpr ⟨n, by rw [← map_pow, hn, map_zero]⟩

private theorem isPrime_nilradical_mvPolynomial {C : Type*} [CommRing C]
    (hC : (nilradical C).IsPrime) (σ : Type*) : (nilradical (MvPolynomial σ C)).IsPrime := by
  let φ : MvPolynomial σ C →+* MvPolynomial σ (C ⧸ nilradical C) :=
    MvPolynomial.map (Ideal.Quotient.mk (nilradical C))
  refine isPrime_nilradical_of_ker_le_nilradical φ (fun p hp ↦ MvPolynomial.isNilpotent_iff.mpr
    fun m ↦ mem_nilradical.mp <| Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (isPrime_nilradical_of_isDomain _)
  simpa [φ, MvPolynomial.coeff_map] using congrArg (fun q ↦ q.coeff m) hp

private theorem irreducibleSpace_primeSpectrum_of_ringEquiv {S T : Type*} [CommRing S] [CommRing T]
    (e : S ≃+* T) : IrreducibleSpace (PrimeSpectrum S) ↔ IrreducibleSpace (PrimeSpectrum T) :=
  (PrimeSpectrum.homeomorphOfRingEquiv e).irreducibleSpace_iff

private theorem irreducibleSpace_tensorProduct_of_isPurelyInseparable {k K A : Type*} [Field k]
    [Field K] [Algebra k K] [IsPurelyInseparable k K] [CommRing A] [Algebra k A] :
    IrreducibleSpace (PrimeSpectrum (K ⊗[k] A)) ↔ IrreducibleSpace (PrimeSpectrum A) :=
  (irreducibleSpace_primeSpectrum_of_ringEquiv (Algebra.TensorProduct.comm k K A).toRingEquiv).trans
    (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k K A).homeomorph.irreducibleSpace_iff

private theorem irreducibleSpace_separableClosure_iff_algebraicClosure
    {R F : Type u} {A : Type v} [CommRing R] [Field F] [Algebra R F] [CommRing A] [Algebra R A] :
    IrreducibleSpace (PrimeSpectrum (AlgebraicClosure F ⊗[R] A)) ↔
      IrreducibleSpace (PrimeSpectrum (SeparableClosure F ⊗[R] A)) := by
  let B := F ⊗[R] A
  let e1 := (Algebra.TensorProduct.cancelBaseChange R F F (AlgebraicClosure F) A).symm.toRingEquiv
  let e2 := (Algebra.TensorProduct.cancelBaseChange R F F (SeparableClosure F) A).symm.toRingEquiv
  let e3 := (Algebra.TensorProduct.cancelBaseChange F (SeparableClosure F) (SeparableClosure F)
    (AlgebraicClosure F) B).symm.toRingEquiv
  exact (irreducibleSpace_primeSpectrum_of_ringEquiv e1).trans <|
    (irreducibleSpace_primeSpectrum_of_ringEquiv e3).trans <|
      irreducibleSpace_tensorProduct_of_isPurelyInseparable.trans
        (irreducibleSpace_primeSpectrum_of_ringEquiv e2).symm

private theorem irreducibleSpace_tensorProduct_of_algebraicClosure_residueField
    {R : Type u} {A : Type v} {K : Type w} [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] (p : Ideal R) [p.IsPrime] (hp : RingHom.ker (algebraMap R K) = p)
    (hΩ : IrreducibleSpace (PrimeSpectrum (AlgebraicClosure p.ResidueField ⊗[R] A))) :
    IrreducibleSpace (PrimeSpectrum (K ⊗[R] A)) := by
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower p hp
  let κ : Type u := p.ResidueField; let Ω : Type u := AlgebraicClosure κ
  let ΩK : Type w := AlgebraicClosure K; let ι : Ω →ₐ[κ] ΩK := IsAlgClosed.lift
  let _ : Algebra Ω ΩK := ι.toRingHom.toAlgebra
  have : IsScalarTower κ Ω ΩK := .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have : IsScalarTower R Ω ΩK := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R κ ΩK, IsScalarTower.algebraMap_apply κ Ω ΩK,
      ← IsScalarTower.algebraMap_apply R κ Ω]
  let _ : Algebra Ω (Ω ⊗[R] A) := Algebra.TensorProduct.leftAlgebra
  have hPrimeCΩK : (nilradical ((Ω ⊗[R] A) ⊗[Ω] ΩK)).IsPrime :=
    isPrime_nilradical_tensorProduct_of_isAlgClosed (F := Ω)
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hΩ)
      (isPrime_nilradical_of_isDomain ΩK)
  let e1 : ΩK ⊗[R] A ≃ₐ[R] (Ω ⊗[R] A) ⊗[Ω] ΩK :=
    ((Algebra.TensorProduct.cancelBaseChange R Ω ΩK ΩK A).symm.restrictScalars R).trans
      ((Algebra.TensorProduct.comm Ω ΩK (Ω ⊗[R] A)).restrictScalars R)
  have hPrimeΩKA := isPrime_nilradical_of_injective e1.toRingHom e1.injective hPrimeCΩK
  let _ : Algebra κ (κ ⊗[R] A) := Algebra.TensorProduct.leftAlgebra
  let eK := (Algebra.TensorProduct.cancelBaseChange R κ K K A).symm
  let eΩK := Algebra.TensorProduct.cancelBaseChange R κ ΩK ΩK A
  let j := Algebra.TensorProduct.map (IsScalarTower.toAlgHom κ K ΩK) (AlgHom.id κ (κ ⊗[R] A))
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap K ΩK).injective
  exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr <|
    isPrime_nilradical_of_injective (eΩK.toRingHom.comp (j.toRingHom.comp eK.toRingHom))
      (eΩK.injective.comp (hj.comp eK.injective)) hPrimeΩKA
end PrivateAlgebraHelpers
namespace Algebra
/-- A commutative `R`-algebra `A` is **geometrically irreducible** over `R` if for every field
`K : Type u` over `R : Type u`, `PrimeSpectrum (K ⊗[R] A)` is an irreducible topological space. -/
class IsGeometricallyIrreducible (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] : Prop where
  /-- Every base change `K ⊗[R] A` along a field `K : Type u` over `R` has irreducible spectrum. -/
  irreducibleSpace_primeSpectrum_tensorProduct :
    ∀ (K : Type u) [Field K] [Algebra R K], IrreducibleSpace (PrimeSpectrum (K ⊗[R] A))

/-- Unfolded characterization of `Algebra.IsGeometricallyIrreducible R A`. -/
@[grind =] theorem isGeometricallyIrreducible_iff (R : Type u) (A : Type v) [CommRing R]
    [CommRing A] [Algebra R A] : IsGeometricallyIrreducible R A ↔
      ∀ (K : Type u) [Field K] [Algebra R K], IrreducibleSpace (PrimeSpectrum (K ⊗[R] A)) :=
  ⟨fun h ↦ h.irreducibleSpace_primeSpectrum_tensorProduct, fun h ↦ ⟨h⟩⟩

/-- Prime-nilradical characterization of `Algebra.IsGeometricallyIrreducible R A`. -/
theorem isGeometricallyIrreducible_iff_isPrime_nilradical (R : Type u) (A : Type v) [CommRing R]
    [CommRing A] [Algebra R A] : IsGeometricallyIrreducible R A ↔
      ∀ (K : Type u) [Field K] [Algebra R K], (nilradical (K ⊗[R] A)).IsPrime :=
  (isGeometricallyIrreducible_iff R A).trans <| forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical

/-- Residue-field algebraic-closure criterion for `IsGeometricallyIrreducible R A`. -/
theorem isGeometricallyIrreducible_iff_forall_algebraicClosure_residueField (R : Type u)
    (A : Type v) [CommRing R] [CommRing A] [Algebra R A] : IsGeometricallyIrreducible R A ↔
      ∀ (p : Ideal R) [p.IsPrime],
        IrreducibleSpace (PrimeSpectrum (AlgebraicClosure p.ResidueField ⊗[R] A)) :=
  ⟨fun h p _ ↦ h.irreducibleSpace_primeSpectrum_tensorProduct (AlgebraicClosure p.ResidueField),
    fun h ↦ ⟨fun K _ _ ↦ have := RingHom.ker_isPrime (algebraMap R K)
      irreducibleSpace_tensorProduct_of_algebraicClosure_residueField
        (RingHom.ker (algebraMap R K)) rfl (h (RingHom.ker (algebraMap R K)))⟩⟩

/-- Residue-field separable-closure criterion for `IsGeometricallyIrreducible R A`. -/
theorem isGeometricallyIrreducible_iff_forall_separableClosure_residueField (R : Type u)
    (A : Type v) [CommRing R] [CommRing A] [Algebra R A] : IsGeometricallyIrreducible R A ↔
      ∀ (p : Ideal R) [p.IsPrime],
        IrreducibleSpace (PrimeSpectrum (SeparableClosure p.ResidueField ⊗[R] A)) :=
  (isGeometricallyIrreducible_iff_forall_algebraicClosure_residueField R A).trans <|
    forall_congr' fun p ↦ forall_congr' fun _ ↦
      irreducibleSpace_separableClosure_iff_algebraicClosure (R := R) (F := p.ResidueField)
namespace IsGeometricallyIrreducible
/-- Universe-polymorphic field base change `PrimeSpectrum (K ⊗[R] A)` for `K : Type w`. -/
theorem irreducibleSpace_tensorProduct {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] [h : IsGeometricallyIrreducible R A] (K : Type w) [Field K] [Algebra R K] :
    IrreducibleSpace (PrimeSpectrum (K ⊗[R] A)) :=
  have := RingHom.ker_isPrime (algebraMap R K)
  irreducibleSpace_tensorProduct_of_algebraicClosure_residueField (RingHom.ker (algebraMap R K)) rfl
    (h.irreducibleSpace_primeSpectrum_tensorProduct
      (AlgebraicClosure (RingHom.ker (algebraMap R K)).ResidueField))

/-- Every base change `K ⊗[R] A` along a field `K : Type w` has connected prime spectrum. -/
theorem connectedSpace_tensorProduct {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] [IsGeometricallyIrreducible R A] (K : Type w) [Field K] [Algebra R K] :
    ConnectedSpace (PrimeSpectrum (K ⊗[R] A)) :=
  have := irreducibleSpace_tensorProduct (R := R) (A := A) K; inferInstance

/-- Every geometrically irreducible `R`-algebra is a geometrically connected `R`-algebra. -/
instance (priority := low) isGeometricallyConnected {R : Type u} {A : Type v} [CommRing R]
    [CommRing A] [Algebra R A] [IsGeometricallyIrreducible R A] :
    IsGeometricallyConnected R A where
  connectedSpace_primeSpectrum K _ _ := connectedSpace_tensorProduct K

/-- Every commutative ring `R` is geometrically irreducible as an algebra over itself. -/
instance self (R : Type u) [CommRing R] : IsGeometricallyIrreducible R R where
  irreducibleSpace_primeSpectrum_tensorProduct K _ _ := (irreducibleSpace_primeSpectrum_of_ringEquiv
      (Algebra.TensorProduct.rid R R K).toRingEquiv).mpr inferInstance

/-- Over a field `k`, every geometrically irreducible `k`-algebra has irreducible spectrum. -/
theorem irreducibleSpace (k : Type u) {A : Type v} [Field k] [CommRing A] [Algebra k A]
    [IsGeometricallyIrreducible k A] : IrreducibleSpace (PrimeSpectrum A) :=
  (irreducibleSpace_primeSpectrum_of_ringEquiv
    (Algebra.TensorProduct.lid k A).toRingEquiv).mp (irreducibleSpace_tensorProduct k)

/-- **Four-way characterization of geometrically irreducible algebras over a field**. -/
theorem tfae_over_field (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    List.TFAE [IsGeometricallyIrreducible k A,
      IrreducibleSpace (PrimeSpectrum (SeparableClosure k ⊗[k] A)),
      IrreducibleSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] A)),
      (nilradical (SeparableClosure k ⊗[k] A)).IsPrime] := by
  tfae_have 1 → 3 := fun _ ↦ irreducibleSpace_tensorProduct (AlgebraicClosure k)
  tfae_have 3 ↔ 2 := irreducibleSpace_separableClosure_iff_algebraicClosure (R := k) (F := k)
  tfae_have 2 ↔ 4 := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical
  tfae_have 3 → 1 := fun hΩ ↦ by
    rw [isGeometricallyIrreducible_iff_forall_algebraicClosure_residueField]; intro p _
    have := p.algEquivResidueFieldOfField.isAlgebraic
    let e : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure p.ResidueField := IsAlgClosure.equiv k _ _
    exact (irreducibleSpace_primeSpectrum_of_ringEquiv
      (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv).mp hΩ
  tfae_finish
end IsGeometricallyIrreducible
/-- Over `k`, `IsGeometricallyIrreducible k A` iff irreducible over `SeparableClosure k`. -/
theorem isGeometricallyIrreducible_field_iff_separableClosure (k : Type u) (A : Type v) [Field k]
    [CommRing A] [Algebra k A] : IsGeometricallyIrreducible k A ↔
      IrreducibleSpace (PrimeSpectrum (SeparableClosure k ⊗[k] A)) :=
  (IsGeometricallyIrreducible.tfae_over_field k A).out 1 2

/-- Over `k`, `IsGeometricallyIrreducible k A` iff irreducible over `AlgebraicClosure k`. -/
theorem isGeometricallyIrreducible_field_iff_algebraicClosure (k : Type u) (A : Type v) [Field k]
    [CommRing A] [Algebra k A] : IsGeometricallyIrreducible k A ↔
      IrreducibleSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] A)) :=
  (IsGeometricallyIrreducible.tfae_over_field k A).out 1 3

/-- Over `k`, `IsGeometricallyIrreducible k A` iff prime nilradical over `SeparableClosure k`. -/
theorem isGeometricallyIrreducible_field_iff_isPrime_nilradical_separableClosure (k : Type u)
    (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    IsGeometricallyIrreducible k A ↔ (nilradical (SeparableClosure k ⊗[k] A)).IsPrime :=
  (IsGeometricallyIrreducible.tfae_over_field k A).out 1 4

/-- Over `IsSepClosed k`, `IsGeometricallyIrreducible k A ↔ IrreducibleSpace (PrimeSpectrum A)`. -/
theorem isGeometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed (k : Type u) (A : Type v)
    [Field k] [IsSepClosed k] [CommRing A] [Algebra k A] :
    IsGeometricallyIrreducible k A ↔ IrreducibleSpace (PrimeSpectrum A) :=
  (isGeometricallyIrreducible_field_iff_algebraicClosure k A).trans
    irreducibleSpace_tensorProduct_of_isPurelyInseparable

/-- Over `IsSepClosed k`, an algebra with irreducible spectrum is geometrically irreducible. -/
instance (priority := low) IsGeometricallyIrreducible.of_isSepClosed (k : Type u) (A : Type v)
    [Field k] [IsSepClosed k] [CommRing A] [Algebra k A] [IrreducibleSpace (PrimeSpectrum A)] :
    IsGeometricallyIrreducible k A :=
  (isGeometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed k A).mpr inferInstance

/-- Over `IsAlgClosed k`, `IsGeometricallyIrreducible k A ↔ IrreducibleSpace (PrimeSpectrum A)`. -/
theorem isGeometricallyIrreducible_iff_irreducibleSpace_of_isAlgClosed (k : Type u) (A : Type v)
    [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] :
    IsGeometricallyIrreducible k A ↔ IrreducibleSpace (PrimeSpectrum A) :=
  isGeometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed k A
namespace IsGeometricallyIrreducible
/-- **Dominant descent over a field**: dense `Spec B → Spec A` descends geometric irreducibility. -/
theorem of_denseRange_comap {k : Type u} {A : Type v} {B : Type w} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B)
    (hdom : DenseRange (PrimeSpectrum.comap φ.toRingHom)) [IsGeometricallyIrreducible k B] :
    IsGeometricallyIrreducible k A := by
  have hker := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.toRingHom).mp hdom
  rw [isGeometricallyIrreducible_iff_isPrime_nilradical]; intro K _ _
  let q : A →ₐ[k] A ⧸ RingHom.ker φ.toRingHom := Ideal.Quotient.mkₐ k (RingHom.ker φ.toRingHom)
  let ι : A ⧸ RingHom.ker φ.toRingHom →ₐ[k] B := Ideal.kerLiftAlg φ
  have hPrimeKQ : (nilradical (K ⊗[k] (A ⧸ RingHom.ker φ.toRingHom))).IsPrime :=
    isPrime_nilradical_of_injective (Algebra.TensorProduct.map (AlgHom.id k K) ι).toRingHom
      (Module.Flat.lTensor_preserves_injective_linearMap ι.toLinearMap
        (Ideal.kerLiftAlg_injective φ))
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp (irreducibleSpace_tensorProduct K))
  exact isPrime_nilradical_of_ker_le_nilradical _
    (Algebra.TensorProduct.ker_lTensor_quotientMk_le_nilradical (R := k) hker) hPrimeKQ

/-- **Injective descent over a field**: injective `A →ₐ[k] B` descends geometric irreducibility. -/
theorem of_injective {k : Type u} {A : Type v} {B : Type w} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (hφ : Function.Injective φ)
    [IsGeometricallyIrreducible k B] : IsGeometricallyIrreducible k A :=
  of_denseRange_comap φ (RingHom.denseRange_comap_of_injective φ.toRingHom hφ)

/-- **Localization permanence over a field** away from `nilradical A`. -/
theorem of_isLocalization_disjoint_nilradical {k : Type u} {A : Type v} {B : Type w} [Field k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [IsGeometricallyIrreducible k A]
    (S : Submonoid A) (hS : Disjoint (S : Set A) (nilradical A : Set A)) [Algebra A B]
    [IsScalarTower k A B] [IsLocalization S B] : IsGeometricallyIrreducible k B := by
  rw [isGeometricallyIrreducible_iff_isPrime_nilradical]; intro K _ _
  let eCA : A ⊗[k] K ≃+* K ⊗[k] A := (Algebra.TensorProduct.comm k A K).toRingEquiv
  have hPrimeC : (nilradical (A ⊗[k] K)).IsPrime :=
    isPrime_nilradical_of_injective eCA.toRingHom eCA.injective
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp (irreducibleSpace_tensorProduct K))
  let φ : A ⊗[k] K →ₐ[k] B ⊗[k] K :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k K)
  let _ : Algebra (A ⊗[k] K) (B ⊗[k] K) := φ.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[k] K) (B ⊗[k] K) :=
    .of_algebraMap_eq fun a ↦ by simp [RingHom.algebraMap_toAlgebra, φ]
  have : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[k] K) S) (B ⊗[k] K) :=
    IsLocalization.tensorProduct_tensorProduct k K S B
      (by ext; simp [RingHom.algebraMap_toAlgebra, φ])
  have hinj : Function.Injective (algebraMap A (A ⊗[k] K)) :=
    Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k K).injective
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid (A ⊗[k] K) S : Set (A ⊗[k] K))
      (nilradical (A ⊗[k] K) : Set (A ⊗[k] K)) :=
    Set.disjoint_left.mpr fun _ ⟨s, hsS, hzs⟩ hz ↦ Set.disjoint_left.mp hS hsS <|
      mem_nilradical.mpr <| let ⟨n, hzn⟩ := mem_nilradical.mp hz
        ⟨n, hinj (by rw [map_pow, hzs, hzn, map_zero])⟩
  have hMapPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Algebra.algebraMapSubmonoid (A ⊗[k] K) S) (B ⊗[k] K) (nilradical (A ⊗[k] K)) hPrimeC hdisj
  have hNilD : nilradical (B ⊗[k] K) =
      (nilradical (A ⊗[k] K)).map (algebraMap (A ⊗[k] K) (B ⊗[k] K)) :=
    le_antisymm (nilradical_le_prime _ (H := hMapPrime)) <| Ideal.map_le_iff_le_comap.mpr
      fun _ hc ↦ let ⟨n, hcn⟩ := mem_nilradical.mp hc
        mem_nilradical.mpr ⟨n, by rw [← map_pow, hcn, map_zero]⟩
  let eDB : K ⊗[k] B ≃+* B ⊗[k] K := (Algebra.TensorProduct.comm k K B).toRingEquiv
  exact isPrime_nilradical_of_injective eDB.toRingHom eDB.injective (hNilD ▸ hMapPrime)

/-- `Localization S` of a geometrically irreducible `k`-algebra `A` away from `nilradical A`. -/
theorem localization_of_disjoint_nilradical {k : Type u} {A : Type v} [Field k] [CommRing A]
    [Algebra k A] [IsGeometricallyIrreducible k A] (S : Submonoid A)
    (hS : Disjoint (S : Set A) (nilradical A : Set A)) :
    IsGeometricallyIrreducible k (Localization S) := of_isLocalization_disjoint_nilradical S hS

/-- Localization of a geometrically irreducible domain `A` over `k` at non-zero-divisors. -/
theorem of_isLocalization_of_isDomain {k : Type u} {A : Type v} {B : Type w} [Field k]
    [CommRing A] [IsDomain A] [CommRing B] [Algebra k A] [Algebra k B]
    [IsGeometricallyIrreducible k A] (S : Submonoid A) (hS : S ≤ nonZeroDivisors A)
    [Algebra A B] [IsScalarTower k A B] [IsLocalization S B] : IsGeometricallyIrreducible k B :=
  of_isLocalization_disjoint_nilradical S <| by
    rw [nilradical_eq_zero, Ideal.zero_eq_bot]
    exact Set.disjoint_left.mpr fun _ hs hs0 ↦
      nonZeroDivisors.ne_zero (hS hs) (Ideal.mem_bot.mp hs0)

/-- `FractionRing A` of a geometrically irreducible domain over `k` is geometrically irreducible. -/
instance fractionRing {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [IsGeometricallyIrreducible k A] : IsGeometricallyIrreducible k (FractionRing A) :=
  of_isLocalization_of_isDomain (nonZeroDivisors A) le_rfl

/-- **Tensor product permanence over a field**: `A ⊗[k] B` is geometrically irreducible. -/
instance tensorProduct {k : Type u} {A : Type v} {B : Type w} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [IsGeometricallyIrreducible k A] [IsGeometricallyIrreducible k B] :
    IsGeometricallyIrreducible k (A ⊗[k] B) := by
  rw [isGeometricallyIrreducible_field_iff_algebraicClosure]; let Ω := AlgebraicClosure k
  let _ : Algebra Ω (Ω ⊗[k] A) := Algebra.TensorProduct.leftAlgebra
  let _ : Algebra Ω (Ω ⊗[k] B) := Algebra.TensorProduct.leftAlgebra
  have hPrimeAB : (nilradical ((Ω ⊗[k] A) ⊗[Ω] (Ω ⊗[k] B))).IsPrime :=
    isPrime_nilradical_tensorProduct_of_isAlgClosed (F := Ω)
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp (irreducibleSpace_tensorProduct Ω))
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp (irreducibleSpace_tensorProduct Ω))
  let eClean : (Ω ⊗[k] A) ⊗[Ω] (Ω ⊗[k] B) ≃ₐ[k] Ω ⊗[k] (A ⊗[k] B) :=
    ((Algebra.TensorProduct.tensorTensorTensorComm k k Ω Ω Ω A Ω B).restrictScalars k).trans
      (Algebra.TensorProduct.congr ((Algebra.TensorProduct.lid Ω Ω).restrictScalars k)
        (AlgEquiv.refl : A ⊗[k] B ≃ₐ[k] A ⊗[k] B))
  exact (irreducibleSpace_primeSpectrum_of_ringEquiv eClean.toRingEquiv).mp
    (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr hPrimeAB)

/-- **Multivariate polynomial permanence over any commutative ring**. -/
instance mvPolynomial {R : Type u} {A : Type v} {σ : Type w} [CommRing R] [CommRing A]
    [Algebra R A] [IsGeometricallyIrreducible R A] :
    IsGeometricallyIrreducible R (MvPolynomial σ A) := by
  rw [isGeometricallyIrreducible_iff_isPrime_nilradical]; intro K _ _
  let e := (MvPolynomial.rTensorAlgEquiv (R := R) (N := A) (σ := σ) (S := K)).toRingEquiv
  exact isPrime_nilradical_of_injective e.toRingHom e.injective <| isPrime_nilradical_mvPolynomial
    (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp (irreducibleSpace_tensorProduct K)) σ

/-- **Univariate polynomial permanence over any commutative ring**. -/
instance polynomial {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [IsGeometricallyIrreducible R A] : IsGeometricallyIrreducible R A[X] := by
  rw [isGeometricallyIrreducible_iff]; intro K _ _
  let e : K ⊗[R] A[X] ≃ₐ[R] K ⊗[R] MvPolynomial Unit A := Algebra.TensorProduct.congr AlgEquiv.refl
      ((MvPolynomial.uniqueAlgEquiv A Unit).symm.restrictScalars R)
  exact (irreducibleSpace_primeSpectrum_of_ringEquiv e.toRingEquiv).mpr
    (irreducibleSpace_tensorProduct (R := R) (A := MvPolynomial Unit A) K)
end IsGeometricallyIrreducible
end Algebra
namespace AlgebraicGeometry
section AffineBridge
/-- `Spec A ⟶ Spec R` is geometrically irreducible iff `Algebra.IsGeometricallyIrreducible R A`. -/
@[simp, grind =] theorem geometricallyIrreducible_Spec_iff {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap R A))) ↔
      Algebra.IsGeometricallyIrreducible R A := by
  rw [geometricallyIrreducible_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms,
    Algebra.isGeometricallyIrreducible_iff]
  exact forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    (pullbackSpecIso R A K).hom.homeomorph.irreducibleSpace_iff.trans
      (irreducibleSpace_primeSpectrum_of_ringEquiv (Algebra.TensorProduct.comm R A K).toRingEquiv)

/-- `Spec.algebraMap R A` form of `geometricallyIrreducible_Spec_iff`. -/
theorem geometricallyIrreducible_specAlgebraMap_iff (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    GeometricallyIrreducible (Spec.algebraMap R A) ↔ Algebra.IsGeometricallyIrreducible R A :=
  geometricallyIrreducible_Spec_iff

/-- Instance form of `geometricallyIrreducible_Spec_iff`. -/
instance instGeometricallyIrreducibleSpecMapAlgebraMap {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyIrreducible R A] :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  geometricallyIrreducible_Spec_iff.mpr inferInstance

/-- Instance form of `geometricallyIrreducible_specAlgebraMap_iff`. -/
instance instGeometricallyIrreducibleSpecAlgebraMap (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsGeometricallyIrreducible R A] :
    GeometricallyIrreducible (Spec.algebraMap R A) := instGeometricallyIrreducibleSpecMapAlgebraMap
end AffineBridge

section BaseChangeSection
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of R)}
/-- Base-changed section `s_S : Spec S ⟶ X ×_{Spec R} Spec S` induced by `s : Spec R ⟶ X`. -/
noncomputable def baseChangeSection (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    Spec (.of S) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- Definitional unfolding of `baseChangeSection` as a pullback lift. -/
theorem baseChangeSection_def (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    baseChangeSection (S := S) s hs =
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) := rfl

/-- The first projection of `baseChangeSection s hs` factors through `s`. -/
@[simp, grind =] theorem baseChangeSection_fst (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    baseChangeSection (S := S) s hs ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ s := by simp [baseChangeSection_def]

/-- The second projection of `baseChangeSection s hs` is the identity on `Spec S`. -/
@[simp, grind =] theorem baseChangeSection_snd (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    baseChangeSection (S := S) s hs ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R S))) = 𝟙 (Spec (.of S)) := by
  simp [baseChangeSection_def]
end BaseChangeSection
section FieldAutomorphismAction
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
/-- Scheme automorphism `id_X ×_{Spec k} Spec(σ⁻¹)` of `pullback f (Spec L)`. -/
noncomputable def baseChangeFieldAut (σ : L ≃ₐ[k] L) :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))) ≅
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))) where
  hom := pullback.map f (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    f (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (𝟙 X) (Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) (𝟙 _) (by simp)
    (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext x; exact (σ.symm.commutes x).symm)
  inv := pullback.map f (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    f (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (𝟙 X) (Spec.map (CommRingCat.ofHom σ.toRingHom)) (𝟙 _) (by simp)
    (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext x; exact (σ.commutes x).symm)
  hom_inv_id := by
    apply pullback.hom_ext; · simp
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [show σ.symm.toRingHom.comp σ.toRingHom = RingHom.id L by ext; simp,
        CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  inv_hom_id := by
    apply pullback.hom_ext; · simp
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [show σ.toRingHom.comp σ.symm.toRingHom = RingHom.id L by ext; simp,
        CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

/-- Definitional unfolding of `(baseChangeFieldAut f σ).hom` as a `pullback.map`. -/
theorem baseChangeFieldAut_hom_def (σ : L ≃ₐ[k] L) :
    (baseChangeFieldAut f σ).hom = pullback.map f (Spec.map (CommRingCat.ofHom (algebraMap k L)))
      f (Spec.map (CommRingCat.ofHom (algebraMap k L))) (𝟙 X)
      (Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) (𝟙 _) (by simp)
      (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2; ext x; exact (σ.symm.commutes x).symm) := rfl

/-- The inverse of `baseChangeFieldAut f σ` is the forward map of `baseChangeFieldAut f σ⁻¹`. -/
theorem baseChangeFieldAut_inv_def (σ : L ≃ₐ[k] L) :
    (baseChangeFieldAut f σ).inv = (baseChangeFieldAut f σ⁻¹).hom := rfl

/-- `(baseChangeFieldAut f σ).hom` commutes with the first projection to `X`. -/
@[simp, grind =] theorem baseChangeFieldAut_hom_fst (σ : L ≃ₐ[k] L) :
    (baseChangeFieldAut f σ).hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  simp [baseChangeFieldAut_hom_def]

/-- `(baseChangeFieldAut f σ).inv` commutes with the first projection to `X`. -/
@[simp, grind =] theorem baseChangeFieldAut_inv_fst (σ : L ≃ₐ[k] L) :
    (baseChangeFieldAut f σ).inv ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
  baseChangeFieldAut_hom_fst f σ⁻¹

/-- `(baseChangeFieldAut f σ).hom` covers `Spec(σ⁻¹)` under the second projection to `Spec L`. -/
@[simp, grind =] theorem baseChangeFieldAut_hom_snd (σ : L ≃ₐ[k] L) :
    (baseChangeFieldAut f σ).hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L))) =
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L))) ≫
        Spec.map (CommRingCat.ofHom σ.symm.toRingHom) := by simp [baseChangeFieldAut_hom_def]

/-- `(baseChangeFieldAut f σ).inv` covers `Spec(σ)` under the second projection to `Spec L`. -/
@[simp, grind =] theorem baseChangeFieldAut_inv_snd (σ : L ≃ₐ[k] L) :
    (baseChangeFieldAut f σ).inv ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L))) =
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L))) ≫
        Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  baseChangeFieldAut_hom_snd f σ⁻¹

/-- The identity automorphism of `L` induces the identity isomorphism on `X ×_{Spec k} Spec L`. -/
@[simp, grind =] theorem baseChangeFieldAut_one :
    baseChangeFieldAut f (1 : L ≃ₐ[k] L) = Iso.refl _ := by
  ext1; apply pullback.hom_ext; · simp
  · rw [baseChangeFieldAut_hom_snd, Iso.refl_hom, Category.id_comp]
    rw [show (1 : L ≃ₐ[k] L).symm.toRingHom = RingHom.id L from rfl,
      CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

/-- Composition law `(baseChangeFieldAut f (σ * τ)).hom = (.. τ).hom ≫ (.. σ).hom`. -/
theorem baseChangeFieldAut_mul (σ τ : L ≃ₐ[k] L) : (baseChangeFieldAut f (σ * τ)).hom =
      (baseChangeFieldAut f τ).hom ≫ (baseChangeFieldAut f σ).hom := by
  apply pullback.hom_ext; · simp
  · rw [baseChangeFieldAut_hom_snd, Category.assoc, baseChangeFieldAut_hom_snd, ← Category.assoc,
      baseChangeFieldAut_hom_snd, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

/-- Pointwise left action law for `baseChangeFieldAut` under composition in `L ≃ₐ[k] L`. -/
@[simp, grind =] theorem baseChangeFieldAut_mul_apply (σ τ : L ≃ₐ[k] L)
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    (baseChangeFieldAut f (σ * τ)).hom z =
      (baseChangeFieldAut f σ).hom ((baseChangeFieldAut f τ).hom z) := by
  rw [baseChangeFieldAut_mul, Scheme.Hom.comp_apply]

/-- Inverting `σ : L ≃ₐ[k] L` reverses the isomorphism `baseChangeFieldAut f σ`. -/
@[simp, grind =] theorem baseChangeFieldAut_inv (σ : L ≃ₐ[k] L) :
    baseChangeFieldAut f σ⁻¹ = (baseChangeFieldAut f σ).symm := rfl

variable {f} in
/-- Left action of `L ≃ₐ[k] L` on the underlying points of `X ×_{Spec k} Spec L`. -/
noncomputable instance instMulActionBaseChangeFieldCarrier :
    MulAction (L ≃ₐ[k] L) ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) where
  smul σ z := (baseChangeFieldAut f σ).hom z
  one_smul z := by change (baseChangeFieldAut f 1).hom z = z; simp
  mul_smul σ τ z := baseChangeFieldAut_mul_apply f σ τ z

/-- Definitional formula for the left action of `L ≃ₐ[k] L` on `X ×_{Spec k} Spec L`. -/
theorem baseChangeField_smul_def (σ : L ≃ₐ[k] L)
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    σ • z = (baseChangeFieldAut f σ).hom z := rfl

variable {f} in
/-- Each field automorphism `σ : L ≃ₐ[k] L` acts continuously on `X ×_{Spec k} Spec L`. -/
instance instContinuousConstSMulBaseChangeFieldCarrier : ContinuousConstSMul (L ≃ₐ[k] L)
      ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) where
  continuous_const_smul σ := (baseChangeFieldAut f σ).hom.continuous

/-- The first projection `X ×_{Spec k} Spec L ⟶ X` is invariant under the `L ≃ₐ[k] L` action. -/
@[simp, grind =] theorem fst_smul_baseChangeField (σ : L ≃ₐ[k] L)
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) (σ • z) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) z := by
  rw [baseChangeField_smul_def, ← Scheme.Hom.comp_apply, baseChangeFieldAut_hom_fst]

/-- Permutation of `irreducibleComponents ↥(pullback f (Spec L))` induced by `σ : L ≃ₐ[k] L`. -/
noncomputable def irreducibleComponentsBaseChangeFieldAut (σ : L ≃ₐ[k] L) :
    irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ≃
      irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  let h := (baseChangeFieldAut f σ).hom.homeomorph
  (irreducibleComponentsEquivOfIsPreirreducibleFiber h h.continuous h.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage h.injective).isPreirreducible)
    h.surjective).symm.toEquiv

/-- Underlying set of the image of an irreducible component under `σ : L ≃ₐ[k] L`. -/
@[simp, grind =] theorem coe_irreducibleComponentsBaseChangeFieldAut (σ : L ≃ₐ[k] L)
    (Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    (irreducibleComponentsBaseChangeFieldAut f σ Z :
      Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) =
      (baseChangeFieldAut f σ).hom '' Z.val := rfl

variable {f} in
/-- Functorial left action of `L ≃ₐ[k] L` on `irreducibleComponents ↥(X_L)`. -/
noncomputable instance instMulActionBaseChangeFieldIrreducibleComponents : MulAction (L ≃ₐ[k] L)
      (irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) where
  smul σ Z := irreducibleComponentsBaseChangeFieldAut f σ Z
  one_smul Z := Subtype.ext <| by
    change (baseChangeFieldAut f 1).hom '' Z.val = Z.val
    rw [baseChangeFieldAut_one]; exact Set.image_id _
  mul_smul σ τ Z := Subtype.ext <| by
    change (baseChangeFieldAut f (σ * τ)).hom '' Z.val =
      (baseChangeFieldAut f σ).hom '' ((baseChangeFieldAut f τ).hom '' Z.val)
    rw [← Set.image_comp]; congr 1; ext z; exact baseChangeFieldAut_mul_apply f σ τ z

/-- Underlying set of `σ • Z` for an irreducible component `Z` of `X ×_{Spec k} Spec L`. -/
@[simp, grind =] theorem coe_smul_irreducibleComponents_baseChangeField (σ : L ≃ₐ[k] L)
    (Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    ((σ • Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
      Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) =
      (baseChangeFieldAut f σ).hom '' Z.val := rfl

/-- The action of `L ≃ₐ[k] L` on `irreducibleComponents ↥(X_L)` preserves images in `X`. -/
@[simp, grind =] theorem image_fst_smul_irreducibleComponents_baseChangeField (σ : L ≃ₐ[k] L)
    (Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) '' ((σ • Z :
        irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
        Set _) = pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) '' Z.val := by
  rw [coe_smul_irreducibleComponents_baseChangeField, ← Set.image_comp]
  congr 1; ext z; exact fst_smul_baseChangeField f σ z

/-- Homeomorphism of `ConnectedComponents ↥(pullback f (Spec L))` induced by `σ : L ≃ₐ[k] L`. -/
noncomputable def connectedComponentsBaseChangeFieldAut (σ : L ≃ₐ[k] L) :
    ConnectedComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ≃ₜ
      ConnectedComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  let h := (baseChangeFieldAut f σ).hom.homeomorph
  (h.isOpenMap.isQuotientMap h.continuous h.surjective).isCoinducing.connectedComponentsHomeomorph
    fun x ↦ by
      obtain ⟨y, rfl⟩ := h.surjective x
      have hpre : h ⁻¹' {h y} = {y} := Set.ext fun _ ↦
        ⟨fun hz ↦ h.injective hz, fun hz ↦ congrArg h (Set.mem_singleton_iff.mp hz)⟩
      exact hpre ▸ isConnected_singleton

/-- `connectedComponentsBaseChangeFieldAut` acts via `Continuous.connectedComponentsMap`. -/
theorem connectedComponentsBaseChangeFieldAut_def (σ : L ≃ₐ[k] L)
    (c : ConnectedComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    connectedComponentsBaseChangeFieldAut f σ c =
      (baseChangeFieldAut f σ).hom.continuous.connectedComponentsMap c := rfl

/-- Action of `connectedComponentsBaseChangeFieldAut f σ` on the component of a point `z`. -/
@[simp, grind =] theorem connectedComponentsBaseChangeFieldAut_mk (σ : L ≃ₐ[k] L)
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    connectedComponentsBaseChangeFieldAut f σ (.mk z) = .mk ((baseChangeFieldAut f σ).hom z) := rfl

variable {f} in
/-- Functorial left action of `L ≃ₐ[k] L` on `ConnectedComponents ↥(X_L)`. -/
noncomputable instance instMulActionBaseChangeFieldConnectedComponents : MulAction (L ≃ₐ[k] L)
      (ConnectedComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) where
  smul σ c := connectedComponentsBaseChangeFieldAut f σ c
  one_smul c := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    change connectedComponentsBaseChangeFieldAut f 1 (.mk z) = .mk z; simp
  mul_smul σ τ c := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    change connectedComponentsBaseChangeFieldAut f (σ * τ) (.mk z) =
      connectedComponentsBaseChangeFieldAut f σ (connectedComponentsBaseChangeFieldAut f τ (.mk z))
    simp

/-- Equivariance of `ConnectedComponents.mk` for the left `L ≃ₐ[k] L` action. -/
@[simp, grind =] theorem smul_connectedComponents_mk_baseChangeField (σ : L ≃ₐ[k] L)
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    σ • (ConnectedComponents.mk z) = ConnectedComponents.mk (σ • z) := rfl

/-- Compatibility of the `L ≃ₐ[k] L` action on `ConnectedComponents ↥(X_L)` over `X`. -/
@[simp, grind =] theorem connectedComponentsMap_fst_smul_baseChangeField (σ : L ≃ₐ[k] L)
    (c : ConnectedComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    Continuous.connectedComponentsMap
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).continuous (σ • c) =
      Continuous.connectedComponentsMap
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).continuous c := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c; simp

variable {f} in
/-- Every `σ : L ≃ₐ[k] L` fixes the `L`-point lifted from a `k`-rational section `s`. -/
@[simp, grind =] theorem smul_baseChangeSection_closedPoint
    (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) (σ : L ≃ₐ[k] L) :
    σ • baseChangeSection (S := L) s hs (IsLocalRing.closedPoint L) =
      baseChangeSection (S := L) s hs (IsLocalRing.closedPoint L) := by
  have hcomp : baseChangeSection (S := L) s hs ≫ (baseChangeFieldAut f σ).hom =
      Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ baseChangeSection (S := L) s hs := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeFieldAut_hom_fst, Category.assoc, baseChangeSection_fst,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomm : σ.symm.toRingHom.comp (algebraMap k L) = algebraMap k L := by
        ext r; exact σ.symm.commutes r
      rw [hcomm]
    · rw [Category.assoc, baseChangeFieldAut_hom_snd, ← Category.assoc, baseChangeSection_snd,
        Category.id_comp, Category.assoc, baseChangeSection_snd, Category.comp_id]
  let pt : Spec (.of L) := IsLocalRing.closedPoint L
  have h1 := congr($(hcomp) pt); simp only [Scheme.Hom.comp_apply] at h1
  exact h1.trans (congrArg (baseChangeSection (S := L) s hs) (Subsingleton.elim _ pt))
end FieldAutomorphismAction

end AlgebraicGeometry

namespace Algebra

section Witnesses

/-- **Positive `[Nontrivial]` witness over `ℚ`**: `ℚ[X]` has nontrivial irreducible spectrum and is
geometrically irreducible over `ℚ`. -/
theorem rat_polynomial_isGeometricallyIrreducible_witness :
    Nontrivial (PrimeSpectrum ℚ[X]) ∧
      IrreducibleSpace (PrimeSpectrum ℚ[X]) ∧
      Algebra.IsGeometricallyIrreducible ℚ ℚ[X] := by
  obtain ⟨hNontriv, _, _, _, _, _⟩ :=
    AlgebraicGeometry.rat_polynomial_geometricallyConnected_witness
  exact ⟨hNontriv, inferInstance, inferInstance⟩

/-- **Negative `[Nontrivial]` witness over `ℚ`**: `(AdjoinRoot (X ^ 2 + 1 : ℚ[X]))[X]` is a
nontrivial integral domain (with nontrivial irreducible spectrum), yet is not geometrically
irreducible over `ℚ`. -/
theorem rat_quadratic_irreducible_not_isGeometricallyIrreducible_witness :
    let B := (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X]
    Nontrivial B ∧
      Nontrivial (PrimeSpectrum B) ∧
      IrreducibleSpace (PrimeSpectrum B) ∧
      ¬ Algebra.IsGeometricallyIrreducible ℚ B := by
  intro B
  obtain ⟨hNontrivScheme, hInt, _, _, hNotGI, _⟩ :=
    AlgebraicGeometry.rat_quadratic_geometricallyReduced_not_geometricallyConnected
  have hIrrSpec : IrreducibleSpace (PrimeSpectrum B) :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced _).mp hInt).1
  have hNontrivRing : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp hIrrSpec.toNonempty
  exact ⟨hNontrivRing, hNontrivScheme, hIrrSpec,
    fun h ↦ hNotGI (AlgebraicGeometry.geometricallyIrreducible_Spec_iff.mpr h)⟩

end Witnesses

end Algebra
