module

public import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellMaps
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent

import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellCotangent
import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellLie
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Injectivity of the Dynamic Big-Cell Multiplication Comorphism

For a connected finite-type commutative Hopf algebra `H` over an algebraically closed field `C`
of characteristic zero and a cocharacter `l : H →ₐc[C] C[T, T⁻¹]`, the dynamic big-cell
multiplication comorphism `PaperLib.AlgebraicGroup.bigCellMulHom H l : H →ₐ[C] U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)`
is injective by Nakayama's lemma, Krull's height theorem, and cotangent surjectivity from
`PaperLib.RepresentationTheory.AlgebraicGroup.BigCellCotangent`.

## Main results

* `PaperLib.AlgebraicGroup.bigCell_finiteType`: `U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` is finite-type over `C`.
* `PaperLib.AlgebraicGroup.bigCell_isDomain`: `H` and `U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` are integral domains
  when `H` is connected over an algebraically closed field of characteristic zero.
* `PaperLib.AlgebraicGroup.bigCellMulHom_injective`: injectivity of `bigCellMulHom H l`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §14.14.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  Theorem 8.3.6 and §13.4.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Theorem 21.84.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGroup

open TauCeti
open TauCeti.Bialgebra (AugmentationIdeal CounitAlgebra)
open Bialgebra (counitAlgHom)
open Ideal.Quotient (eq_zero_iff_mem mk_surjective mkₐ_surjective)
open IsLocalRing (maximalIdeal maximalIdeal_height_eq_ringKrullDim mem_maximalIdeal
  of_surjective' ringJacobson_eq_maximalIdeal le_maximalIdeal)
open TauCeti.HopfAlgebra (finrank_lie_eq_ringKrullDim_of_charZero)
open scoped TensorProduct

universe u

private abbrev FTG (C : Type u) [Field C] := FiniteTypeCommHopfAlgCat.{u, u} C

private noncomputable abbrev negIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.oppositeCocharacter.unipotentDefiningHopfIdeal

private noncomputable abbrev leviIdeal {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  (Cocharacter.leviDefiningHopfIdeal l).identityComponent

private noncomputable abbrev posIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.unipotentDefiningHopfIdeal

private noncomputable abbrev BigCellAlg {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := (H ⧸ (negIdeal H l).toIdeal) ⊗[C]
  ((H ⧸ (leviIdeal H l).toIdeal) ⊗[C] (H ⧸ (posIdeal H l).toIdeal))

private lemma tDom {C X Y : Type u} [Field C] [IsAlgClosed C] [CommRing X] [IsDomain X]
    [Algebra C X] [CommRing Y] [IsDomain Y] [Algebra C Y] : IsDomain (X ⊗[C] Y) :=
  isDomain_tensorProduct_of_isAlgClosed (K := C) _ _

private lemma unipQuot_connected {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (m : H.obj →ₐc[C] LaurentPolynomial C) :
    ConnectedSpace (PrimeSpectrum
      (FiniteTypeCommHopfAlgCat.quotient H m.unipotentDefiningHopfIdeal)) :=
  (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace C _).mp
    (Cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal m)

private lemma leviQuot_connected {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H (leviIdeal H l))) :=
  (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace C _).mp
    (HopfIdeal.geometricallyConnected_identityComponent _)

/-- The big-cell tensor product algebra `U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` is of finite type over `C`. -/
theorem bigCell_finiteType {C : Type u} [Field C] [IsAlgClosed C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    Algebra.FiniteType C
      ((H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) ⊗[C]
        ((H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal) ⊗[C]
          (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal))) := by
  have hft : ∀ I : Ideal H, Algebra.FiniteType C (H ⧸ I) :=
    fun I ↦ Algebra.FiniteType.of_surjective _ (mkₐ_surjective C _)
  have := hft (negIdeal H l).toIdeal; have := hft (leviIdeal H l).toIdeal
  have := hft (posIdeal H l).toIdeal
  have := FiniteTypeCommHopfAlgCat.tensorProduct_finiteType (R := C)
    (H ⧸ (leviIdeal H l).toIdeal) (H ⧸ (posIdeal H l).toIdeal)
  exact FiniteTypeCommHopfAlgCat.tensorProduct_finiteType (R := C) (H ⧸ (negIdeal H l).toIdeal) _

private lemma isDomain_of_charZero_of_connected {C : Type u} [Field C] [CharZero C]
    (H : FTG C) (hconn : ConnectedSpace (PrimeSpectrum H)) : IsDomain H := by
  have _ : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero C H
  let _ : ConnectedSpace (PrimeSpectrum H.obj) := hconn
  have _ : IrreducibleSpace (PrimeSpectrum H.obj) :=
    CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace C H.obj
  have hnil_prime : (nilradical (H : Type u)).IsPrime :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp inferInstance
  rw [nilradical_eq_zero] at hnil_prime
  exact IsDomain.of_bot_isPrime H

/-- Both `H` and the big-cell tensor product algebra `U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` are integral domains
when `H` is connected over an algebraically closed field of characteristic zero. -/
theorem bigCell_isDomain {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H)) (l : H.obj →ₐc[C] LaurentPolynomial C) :
    IsDomain H ∧ IsDomain
      ((H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) ⊗[C]
        ((H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal) ⊗[C]
          (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal))) := by
  have : IsDomain (H ⧸ (negIdeal H l).toIdeal) := isDomain_of_charZero_of_connected
    (FiniteTypeCommHopfAlgCat.quotient H (negIdeal H l))
      (unipQuot_connected H l.oppositeCocharacter)
  have : IsDomain (H ⧸ (leviIdeal H l).toIdeal) := isDomain_of_charZero_of_connected
    (FiniteTypeCommHopfAlgCat.quotient H (leviIdeal H l)) (leviQuot_connected H l)
  have : IsDomain (H ⧸ (posIdeal H l).toIdeal) := isDomain_of_charZero_of_connected
    (FiniteTypeCommHopfAlgCat.quotient H (posIdeal H l)) (unipQuot_connected H l)
  have : IsDomain ((H ⧸ (leviIdeal H l).toIdeal) ⊗[C] (H ⧸ (posIdeal H l).toIdeal)) := tDom (C := C)
  exact ⟨isDomain_of_charZero_of_connected H hconn, tDom (C := C)⟩

private lemma krullDim_bigCell_eq {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) : ringKrullDim (BigCellAlg H l) = ringKrullDim H := by
  let U_neg := H ⧸ (negIdeal H l).toIdeal; let Z_zero := H ⧸ (leviIdeal H l).toIdeal
  let U_pos := H ⧸ (posIdeal H l).toIdeal
  have hft : ∀ I : Ideal H, Algebra.FiniteType C (H ⧸ I) :=
    fun I ↦ Algebra.FiniteType.of_surjective _ (mkₐ_surjective C _)
  have := hft (negIdeal H l).toIdeal; have := hft (leviIdeal H l).toIdeal
  have := hft (posIdeal H l).toIdeal
  have := FiniteTypeCommHopfAlgCat.tensorProduct_finiteType (R := C) Z_zero U_pos
  have : IsNoetherianRing U_neg := Algebra.FiniteType.isNoetherianRing C U_neg
  have : IsNoetherianRing Z_zero := Algebra.FiniteType.isNoetherianRing C Z_zero
  rw [ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType (k :=
    C) U_neg (Z_zero ⊗[C] U_pos),
    ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType (k := C) Z_zero U_pos,
    ← finrank_lie_eq_ringKrullDim_of_charZero C U_neg,
      ← finrank_lie_eq_ringKrullDim_of_charZero C Z_zero,
    ← finrank_lie_eq_ringKrullDim_of_charZero C U_pos,
      ← finrank_lie_eq_ringKrullDim_of_charZero C H]
  norm_cast; exact finrank_bigCell_eq_finrank_lie H l

private lemma height_le_of_local_maximal_map {RBar S : Type u} [CommRing RBar] [IsLocalRing RBar]
    [IsNoetherianRing RBar] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (ψ : RBar →+* S)
    (hmap : (maximalIdeal RBar).map ψ = maximalIdeal S) :
    (maximalIdeal S).height ≤ (maximalIdeal RBar).height := by
  classical
  let MR := maximalIdeal RBar; let MS := maximalIdeal S
  obtain ⟨s, hs_min, hs_card⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing MR
  have hs_le : Ideal.span (s : Set RBar) ≤ MR := hs_min.1.2
  have hMR_rad : (Ideal.span (s : Set RBar)).radical = MR := by
    rw [Ideal.radical_eq_sInf]
    exact le_antisymm (sInf_le ⟨hs_le, (maximalIdeal.isMaximal RBar).isPrime⟩)
      (le_sInf fun Q ⟨hQs, hQp⟩ ↦ hs_min.2 ⟨hQp, hQs⟩ (le_maximalIdeal hQp.ne_top))
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hMR_rad.ge (IsNoetherian.noetherian MR)
  have hMS_pow : MS ^ k ≤ Ideal.span ((s.image ψ : Finset S) : Set S) := by
    dsimp [MS]; rw [← hmap,
      ← Ideal.map_pow]; exact (Ideal.map_mono hk).trans (by rw [Ideal.map_span, Finset.coe_image])
  have hMS_min : MS ∈ (Ideal.span ((s.image ψ : Finset S) : Set S)).minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal S).isPrime, ?_⟩, fun Q ⟨_,
      hQs⟩ _ ↦ ‹Ideal.IsPrime Q›.le_of_pow_le (hMS_pow.trans hQs)⟩
    dsimp [MS]; rw [← hmap, Ideal.span_le, Finset.coe_image]
    rintro y ⟨x, hx, rfl⟩; exact Ideal.mem_map_of_mem _ (hs_le (Ideal.subset_span hx))
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hMS_min).trans
    ((by exact_mod_cast Finset.card_image_le : ((s.image ψ).card : ℕ∞) ≤ s.card).trans hs_card.le)

private lemma nakayama_maximal_map_eq {RBar S : Type u} [CommRing RBar] [IsLocalRing RBar]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (ψ : RBar →+* S) [IsLocalHom ψ]
    (hsup : maximalIdeal S ≤ (maximalIdeal RBar).map ψ + maximalIdeal S ^ 2) :
    (maximalIdeal RBar).map ψ = maximalIdeal S := by
  let MS := maximalIdeal S; let MR := maximalIdeal RBar
  have hJ_le : MR.map ψ ≤ MS := Ideal.map_le_iff_le_comap.mpr fun y hy ↦
    (mem_maximalIdeal (ψ y)).mpr fun hu ↦ (mem_maximalIdeal y).mp hy (isUnit_of_map_unit ψ y hu)
  refine le_antisymm hJ_le ?_; let J := MR.map ψ; let Q := S ⧸ J
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (htop ▸ hJ_le))
  have : IsLocalRing Q := of_surjective' (Ideal.Quotient.mk J) mk_surjective
  let IQ : Ideal Q := MS.map (Ideal.Quotient.mk J)
  have hIQ_le_jac : IQ ≤ Ring.jacobson Q := by
    rw [ringJacobson_eq_maximalIdeal Q]; intro q hq; rw [mem_maximalIdeal,
      mem_nonunits_iff]; intro hu
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ mk_surjective).mp hq
    obtain ⟨z', hz'⟩ := hu.exists_right_inv; obtain ⟨z, rfl⟩ := mk_surjective z'
    have h1mem : 1 - y * z ∈ J := by
      rw [← eq_zero_iff_mem, map_sub, map_one, map_mul, hz', sub_self]
    exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem MS
      (by simpa using Ideal.add_mem MS (hJ_le h1mem) (Ideal.mul_mem_right z MS hy)) isUnit_one)
  have hIQ_bot : IQ = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson IQ IQ
    (IsNoetherian.noetherian IQ) (by
      rw [smul_eq_mul, ← pow_two, ← Ideal.map_pow]; intro q hq
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ mk_surjective).mp hq
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup hy)
      rw [← hab, map_add, eq_zero_iff_mem.mpr ha,
        zero_add]; exact Ideal.mem_map_of_mem _ hb) hIQ_le_jac
  intro x hx; have h0 : Ideal.Quotient.mk J x ∈ IQ := Ideal.mem_map_of_mem _ hx
  rwa [hIQ_bot, Submodule.mem_bot, eq_zero_iff_mem] at h0

private lemma augIdeal_isMaximal {C A : Type u} [Field C] [CommRing A] [Bialgebra C A] :
    (AugmentationIdeal C A).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (counitAlgHom C A).toRingHom fun c ↦
    ⟨algebraMap C A c, by change (counitAlgHom C A) (algebraMap C A c) = c
                          rw [AlgHom.commutes, Algebra.algebraMap_self_apply]⟩

private lemma ringKrullDim_le_of_maximal_surj {C A B : Type u} [Field C] [CommRing A] [IsDomain A]
    [Algebra C A] [Algebra.FiniteType C A] [CommRing B] [IsDomain B] [Algebra C B]
    [Algebra.FiniteType C B] (φ : A →+* B) (mA : Ideal A) [mA.IsMaximal] (mB : Ideal B)
    [mB.IsMaximal] (hcomap : mA = mB.comap φ)
    (hsurj : ∀ (b : B) (hb : b ∈ mB), ∃ (a : A) (ha : a ∈ mA),
      mB.toCotangent ⟨φ a, Ideal.mem_comap.mp (hcomap ▸ ha)⟩ = mB.toCotangent ⟨b, hb⟩) :
    ringKrullDim B ≤ ringKrullDim A := by
  let RBar := Localization.AtPrime mA; let S := Localization.AtPrime mB
  let ψ : RBar →+* S := Localization.localRingHom mA mB φ hcomap
  have : IsLocalHom ψ := Localization.isLocalHom_localRingHom mA mB φ hcomap
  have : IsNoetherianRing RBar :=
    IsLocalization.isNoetherianRing mA.primeCompl RBar (Algebra.FiniteType.isNoetherianRing C A)
  have : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing mB.primeCompl S (Algebra.FiniteType.isNoetherianRing C B)
  let MS := maximalIdeal S; let MR := maximalIdeal RBar
  have hMS_le_sup : MS ≤ MR.map ψ + MS ^ 2 := by
    dsimp [MS]; rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro b hb; apply Ideal.mem_comap.mpr; obtain ⟨a, ha, hcot_eq⟩ := hsurj b hb
    have hcot : φ a - b ∈ mB ^ 2 := (Ideal.toCotangent_eq (I := mB)).mp hcot_eq
    have hmap_diff : algebraMap B S (φ a - b) ∈ Ideal.map (algebraMap B S) mB ^ 2 := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hcot
    have hmap_x : algebraMap B S (φ a) ∈ MR.map ψ := by
      have ha' : algebraMap A RBar a ∈ MR := by
        dsimp [MR]; rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ ha
      rw [← Localization.localRingHom_to_map mA mB φ hcomap a]; exact Ideal.mem_map_of_mem _ ha'
    rw [show algebraMap B S b = algebraMap B S (φ a) - algebraMap B S (φ a - b) by
      rw [map_sub, sub_sub_cancel]]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hmap_x) (Submodule.mem_sup_right hmap_diff)
  have hheight_le := height_le_of_local_maximal_map ψ (nakayama_maximal_map_eq ψ hMS_le_sup)
  have hMS_dim : (MS.height : WithBot ℕ∞) = ringKrullDim B := by
    rw [maximalIdeal_height_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height mB S]
    exact height_eq_ringKrullDim_of_isMaximal (k := C) mB
  have hMR_dim : (MR.height : WithBot ℕ∞) = ringKrullDim A := by
    rw [maximalIdeal_height_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height mA RBar]
    exact height_eq_ringKrullDim_of_isMaximal (k := C) mA
  rw [← hMS_dim, ← hMR_dim]; exact WithBot.coe_le_coe.mpr hheight_le

/-- **Injectivity of the dynamic big-cell multiplication comorphism.**
Over an algebraically closed field `C` of characteristic zero, the multiplication comorphism
`bigCellMulHom H l : H →ₐ[C] U⁻ ⊗[C] (Z₀ ⊗[C] U⁺)` is injective whenever `H` is connected. -/
theorem bigCellMulHom_injective {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H)) (l : H.obj →ₐc[C] LaurentPolynomial C) :
    Function.Injective (bigCellMulHom H l) := by
  obtain ⟨_, _⟩ := bigCell_isDomain H hconn l; have : Algebra.FiniteType C (BigCellAlg H l) :=
    bigCell_finiteType H l
  let mH : Ideal H := AugmentationIdeal C H; let mB : Ideal (BigCellAlg H l) :=
    AugmentationIdeal C (BigCellAlg H l)
  have : mH.IsMaximal := augIdeal_isMaximal; have : mB.IsMaximal := augIdeal_isMaximal
  have hcomap : mH = mB.comap (bigCellMulHom H l).toRingHom := by
    ext x; change counitAlgHom C H x = 0 ↔ counitAlgHom C (BigCellAlg H l) (bigCellMulHom H l x) = 0
    rw [← AlgHom.comp_apply, counitAlgHom_comp_bigCellMulHom H l]
  change Function.Injective (bigCellMulHom H l).toRingHom
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hP_ne; let P : Ideal H := RingHom.ker (bigCellMulHom H l).toRingHom
  have hP_prime : P.IsPrime := RingHom.ker_isPrime (bigCellMulHom H l).toRingHom
  obtain ⟨x₀, hx₀P, hx₀_ne⟩ : ∃ x ∈ P, x ≠ 0 := by by_contra! h; exact hP_ne (eq_bot_iff.mpr h)
  have hlt_dim : ringKrullDim (H ⧸ P) < ringKrullDim H := by
    have hsucc := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk P) mk_surjective
      (mem_nonZeroDivisors_iff_ne_zero.mpr hx₀_ne) (eq_zero_iff_mem.mpr hx₀P)
    have : Nontrivial (H ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
    have hq_lt_top :=
      lt_of_le_of_lt (ringKrullDim_quotient_le P) (ringKrullDim_lt_top_of_finiteType C H)
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt (lt_of_lt_of_le (by decide)
      (ringKrullDim_nonneg_of_nontrivial : (0 : WithBot ℕ∞) ≤ ringKrullDim (H ⧸ P))))
    cases n with
    | top => exact absurd hn.symm (ne_of_lt hq_lt_top)
    | coe k => rw [← hn]; exact lt_of_lt_of_le (by norm_cast; omega) (hn.symm ▸ hsucc)
  have hP_le : P ≤ mH :=
    fun x hx ↦ hcomap ▸ Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hx).symm ▸ mB.zero_mem)
  let φBar : (H ⧸ P) →ₐ[C] BigCellAlg H l := Ideal.Quotient.liftₐ P (bigCellMulHom H l) fun _ h ↦ h
  have : IsDomain (H ⧸ P) := Ideal.Quotient.isDomain P
  have : Algebra.FiniteType C (H ⧸ P) := Algebra.FiniteType.of_surjective _ (mkₐ_surjective C P)
  let mHBar : Ideal (H ⧸ P) := mH.map (Ideal.Quotient.mk P)
  have hmem_mHBar : ∀ x : H, Ideal.Quotient.mk P x ∈ mHBar ↔ x ∈ mH := fun x ↦ by
    rw [Ideal.mem_map_iff_of_surjective _ mk_surjective]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa using Ideal.sub_mem mH hy (hP_le (Ideal.Quotient.eq.mp hyx)),
      fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmHBar_comap : mHBar = mB.comap φBar.toRingHom := by
    ext x; obtain ⟨x, rfl⟩ :=
      mk_surjective x; rw [Ideal.mem_comap, hmem_mHBar, hcomap, Ideal.mem_comap]; rfl
  have hmHBar_max : mHBar.IsMaximal := by
    let q : (H ⧸ P) →+* (H ⧸ mH) := Ideal.Quotient.lift P (Ideal.Quotient.mk mH) fun x hx ↦
      eq_zero_iff_mem.mpr (hP_le hx)
    let : Field (H ⧸ mH) := Ideal.Quotient.field mH
    have hker : mHBar = RingHom.ker q := by
      ext x; obtain ⟨x, rfl⟩ := mk_surjective x; rw [hmem_mHBar, RingHom.mem_ker]
      change x ∈ mH ↔ Ideal.Quotient.mk mH x = 0; exact eq_zero_iff_mem.symm
    rw [hker]; exact RingHom.ker_isMaximal_of_surjective q fun z ↦ by
      obtain ⟨x, rfl⟩ := mk_surjective z; exact ⟨Ideal.Quotient.mk P x, rfl⟩
  have hle_withbot := ringKrullDim_le_of_maximal_surj (C := C) φBar.toRingHom mHBar mB hmHBar_comap
    (fun b (hb : b ∈ mB) ↦ by obtain ⟨x, hx, _, hcot⟩ := cotangentMapBigCell_surjective H l b hb
                              exact ⟨Ideal.Quotient.mk P x, (hmem_mHBar x).mpr hx, hcot⟩)
  rw [krullDim_bigCell_eq H l] at hle_withbot; exact not_lt_of_ge hle_withbot hlt_dim

end PaperLib.AlgebraicGroup
