module

public import Mathlib.Algebra.WithConv
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic

import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.Invariants
import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Faithful
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Functor
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Exact
import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Coalgebra.Subcomodule.Corestrict
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Algebraic Envelopes and Characteristic-Zero Linear Reductivity

Given `τ : Representation k G (Fin N → k)` over a field `k`, this module constructs its algebraic
envelope (Zariski closure inside `GL_N`), establishes the lattice isomorphism between comodule
subobjects and `G`-subrepresentations, and proves under standard Lean axioms that any finite-type
affine algebraic group over an algebraically closed field of characteristic zero admitting a
faithful completely reducible representation is linearly reductive.

## References

* Hongsheng Hu, *On exterior powers of reflection representations*, arXiv:2306.16946 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory WithConv TauCeti
open scoped Matrix TensorProduct

namespace Representation

universe u v w w₁ w₂

section AuxLemmas

variable {k : Type u} [Field k]

/-- If a family of linear functionals on `E` separates points, then any tensor `x : V ⊗[k] E`
whose contractions against every functional vanish is zero. -/
private theorem eq_zero_of_forall_rid_lTensor_eq_zero
    {V : Type w₁} {E : Type w₂} [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]
    {ι : Type*} (Φ : ι → E →ₗ[k] k) (hΦ : ∀ e : E, (∀ i, Φ i e = 0) → e = 0)
    {x : V ⊗[k] E}
    (hx : ∀ i, _root_.TensorProduct.rid k V (LinearMap.lTensor V (Φ i) x) = 0) : x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let e : V ⊗[k] E ≃ₗ[k] Module.Basis.ofVectorSpaceIndex k V →₀ E :=
    (b.repr.rTensor E).trans (_root_.TensorProduct.finsuppScalarLeft k E _)
  apply e.injective; rw [map_zero]; ext a; apply hΦ; intro i
  have hcomm : ∀ z : V ⊗[k] E,
      Φ i (e z a) = b.coord a (_root_.TensorProduct.rid k V (LinearMap.lTensor V (Φ i) z)) := by
    intro z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul v y =>
        simp only [e, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
          _root_.TensorProduct.finsuppScalarLeft_apply_tmul_apply, map_smul, smul_eq_mul,
          LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, Module.Basis.coord_apply, mul_comm]
    | add _ _ hz₁ hz₂ => simp only [map_add, FunLike.coe_add, Pi.add_apply, hz₁, hz₂]
  rw [hcomm x, hx i, map_zero]

/-- If two families of linear functionals separate points on `E` and `F` respectively, then their
pairwise tensor products separate points on `E ⊗[k] F`. -/
private theorem eq_zero_of_forall_mul'_map_eq_zero
    {E : Type w₁} {F : Type w₂} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    {ι κ : Type*} (Φ : ι → E →ₗ[k] k) (hΦ : ∀ e : E, (∀ i, Φ i e = 0) → e = 0)
    (Ψ : κ → F →ₗ[k] k) (hΨ : ∀ f : F, (∀ j, Ψ j f = 0) → f = 0)
    {x : E ⊗[k] F}
    (hx : ∀ i j, LinearMap.mul' k k (_root_.TensorProduct.map (Φ i) (Ψ j) x) = 0) : x = 0 := by
  apply eq_zero_of_forall_rid_lTensor_eq_zero Ψ hΨ; intro j; apply hΦ; intro i
  have hcomm : ∀ z : E ⊗[k] F,
      Φ i (_root_.TensorProduct.rid k E (LinearMap.lTensor E (Ψ j) z)) =
        LinearMap.mul' k k (_root_.TensorProduct.map (Φ i) (Ψ j) z) := by
    intro z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b =>
        simp only [LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, map_smul, smul_eq_mul,
          _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, mul_comm]
    | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  rw [hcomm x, hx i j]

/-- Any nonzero finite-dimensional subcomodule contains an atomic (simple) subcomodule. -/
private theorem exists_isAtom_le_of_ne_bot
    {C : Type v} [CommSemiring C] [Bialgebra k C]
    {M : Type w} [AddCommGroup M] [Module k M] [Comodule k C M] [Module.Finite k M]
    {W : Subcomodule k C M} (hW : W ≠ ⊥) :
    ∃ T : Subcomodule k C M, IsAtom T ∧ T ≤ W := by
  suffices ∀ n : ℕ, ∀ W : Subcomodule k C M,
      Module.finrank k W.toSubmodule = n → W ≠ ⊥ →
      ∃ T : Subcomodule k C M, IsAtom T ∧ T ≤ W from
    this (Module.finrank k W.toSubmodule) W rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro W hn hWne
      by_cases hatom : ∀ T : Subcomodule k C M, T < W → T = ⊥
      · exact ⟨W, ⟨hWne, hatom⟩, le_rfl⟩
      · push Not at hatom
        obtain ⟨T, hTW, hTne⟩ := hatom
        have hlt_sub : T.toSubmodule < W.toSubmodule :=
          lt_of_le_of_ne (Subcomodule.toSubmodule_le_toSubmodule.mpr hTW.le) fun heq ↦
            hTW.ne (Subcomodule.ext fun m ↦ by
              rw [← Subcomodule.mem_toSubmodule, ← Subcomodule.mem_toSubmodule, heq])
        obtain ⟨A, hAatom, hAT⟩ :=
          ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt_sub) T rfl hTne
        exact ⟨A, hAatom, hAT.trans hTW.le⟩

/-- A comodule morphism commutes with the action of `k`-points. -/
private theorem hom_basePointsRepresentation
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]
    {M₁ M₂ : Type w} [AddCommGroup M₁] [Module k M₁] [Comodule k H M₁]
    [AddCommGroup M₂] [Module k M₂] [Comodule k H M₂]
    (f : Comodule.Hom k H M₁ M₂) (g : WithConv (H →ₐ[k] k)) (m : M₁) :
    f (Comodule.basePointsRepresentation (H := H) M₁ g m) =
      Comodule.basePointsRepresentation (H := H) M₂ g (f m) := by
  rw [Comodule.basePointsRepresentation_apply, Comodule.basePointsRepresentation_apply]
  have hcomp := DFunLike.congr_fun
    (Comodule.baseChange_comp_endOfPoint f g.ofConv) (1 ⊗ₜ[k] m)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at hcomp
  have hlid : ∀ z : k ⊗[k] M₁,
      f (_root_.TensorProduct.lid k M₁ z) =
        _root_.TensorProduct.lid k M₂ (f.toLinearMap.baseChange k z) := fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  rw [hlid, hcomp]; rfl

end AuxLemmas

section AlgebraicEnvelope

variable {k : Type u} [Field k] {G : Type v} [Group G] {N : ℕ}

attribute [local instance] GeneralLinear.standardComodule

/-- The homomorphism mapping each `g : G` to the `k`-point of `GL_N` corresponding to the matrix
of `τ g` in the standard basis of `Fin N → k`. -/
noncomputable def matrixPoint (τ : Representation k G (Fin N → k)) :
    G →* WithConv (GeneralLinear.coordinateHopfAlgebra k N →ₐ[k] k) :=
  ((GeneralLinear.pointsMulEquiv (R := k) (A := k) N).symm.toMonoidHom.comp
    (Units.map (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin N)).toMonoidHom)).comp
      τ.asGroupHom

/-- Evaluating the standard comodule representation of `GL_N` at `matrixPoint τ g` recovers
`τ g`. -/
theorem basePointsRepresentation_matrixPoint (τ : Representation k G (Fin N → k))
    (g : G) (w : Fin N → k) :
    Comodule.basePointsRepresentation (H := GeneralLinear.coordinateHopfAlgebra k N)
        (Fin N → k) (matrixPoint τ g) w = τ g w := by
  rw [GeneralLinear.basePointsRepresentation_eq_mulVec, matrixPoint]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    GeneralLinear.pointsMulEquiv_symm_apply,
    GeneralLinear.pointToGeneralLinear_generalLinearToPoint]
  exact LinearMap.toMatrix'_mulVec (τ g) w

/-- The ideal of regular functions on `GL_N` vanishing on the image of `matrixPoint τ`. -/
private noncomputable def vanishingIdeal (τ : Representation k G (Fin N → k)) :
    Ideal (GeneralLinear.coordinateHopfAlgebra k N) :=
  ⨅ g : G, RingHom.ker (matrixPoint τ g).ofConv.toRingHom

private theorem mem_vanishingIdeal_iff (τ : Representation k G (Fin N → k))
    {f : GeneralLinear.coordinateHopfAlgebra k N} :
    f ∈ vanishingIdeal τ ↔ ∀ g : G, (matrixPoint τ g).ofConv f = 0 := by
  simp [vanishingIdeal, RingHom.mem_ker]

/-- The Hopf ideal of `k[GL_N]` consisting of all regular functions vanishing on the image of
`matrixPoint τ`. -/
noncomputable def vanishingHopfIdeal (τ : Representation k G (Fin N → k)) :
    HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k N) :=
  HopfIdeal.ofIdeal (vanishingIdeal τ)
    (by
      intro f hf
      let A := GeneralLinear.coordinateHopfAlgebra k N
      let I := vanishingIdeal τ
      let q : A →ₐ[k] A ⧸ I := Ideal.Quotient.mkₐ k I
      have hker_q : RingHom.ker (RingHomClass.toRingHom q) = I := by
        ext x; simp [q]
      have hker := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
        Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
      rw [hker_q] at hker; rw [← hker, RingHom.mem_ker]
      let p : G → (A ⧸ I) →ₐ[k] k := fun g ↦
        Ideal.Quotient.liftₐ I (matrixPoint τ g).ofConv fun _ ha ↦
          (mem_vanishingIdeal_iff τ).mp ha g
      have hp_mk : ∀ g a, p g (Ideal.Quotient.mk I a) = (matrixPoint τ g).ofConv a := fun g a ↦
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I (matrixPoint τ g).ofConv
          fun _ ha ↦ (mem_vanishingIdeal_iff τ).mp ha g) a
      have hp_sep : ∀ e : A ⧸ I, (∀ g : G, (p g).toLinearMap e = 0) → e = 0 := by
        intro e he
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]
        exact fun g ↦ by simpa [hp_mk] using he g
      apply eq_zero_of_forall_mul'_map_eq_zero
        (fun g ↦ (p g).toLinearMap) hp_sep (fun g ↦ (p g).toLinearMap) hp_sep
      intro g h
      have hpair : ∀ z : A ⊗[k] A,
          LinearMap.mul' k k
              (_root_.TensorProduct.map (p g).toLinearMap (p h).toLinearMap
                (Algebra.TensorProduct.map q q z)) =
            Algebra.TensorProduct.lift (matrixPoint τ g).ofConv (matrixPoint τ h).ofConv
              (fun _ _ ↦ Commute.all _ _) z := fun z ↦ by
        induction z using _root_.TensorProduct.inductionOn with
        | tmul a b =>
            simp only [Algebra.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul,
              AlgHom.toLinearMap_apply, LinearMap.mul'_apply, Algebra.TensorProduct.lift_tmul,
              q, Ideal.Quotient.mkₐ_eq_mk, hp_mk]
        | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      change LinearMap.mul' k k
        (_root_.TensorProduct.map (p g).toLinearMap (p h).toLinearMap
          (Algebra.TensorProduct.map q q (_root_.CoalgebraStruct.comul f))) = 0
      rw [hpair, ← AlgHom.convMul_apply, ← map_mul]
      exact (mem_vanishingIdeal_iff τ).mp hf (g * h))
    (fun f hf ↦ by
      have h1 : _root_.CoalgebraStruct.counit (R := k) f = (matrixPoint τ 1).ofConv f := by
        rw [map_one, TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom]; rfl
      rw [h1]; exact (mem_vanishingIdeal_iff τ).mp hf 1)
    (fun f hf ↦ (mem_vanishingIdeal_iff τ).mpr fun g ↦ by
      have hinv : (matrixPoint τ g).ofConv (_root_.HopfAlgebraStruct.antipode k f) =
          (matrixPoint τ g⁻¹).ofConv f := by
        rw [map_inv]; exact (WithConv.algHom_inv_apply (matrixPoint τ g) f).symm
      rw [hinv]; exact (mem_vanishingIdeal_iff τ).mp hf g⁻¹)

/-- A regular function on `GL_N` lies in `vanishingHopfIdeal τ` iff it vanishes at every
`matrixPoint τ g`. -/
@[simp]
theorem mem_vanishingHopfIdeal_iff (τ : Representation k G (Fin N → k))
    {f : GeneralLinear.coordinateHopfAlgebra k N} :
    f ∈ vanishingHopfIdeal τ ↔ ∀ g : G, (matrixPoint τ g).ofConv f = 0 :=
  mem_vanishingIdeal_iff τ

/-- Bundled finite-type copy of `GeneralLinear.coordinateHopfAlgebra k N` whose `.obj` is
definitionally `GeneralLinear.coordinateHopfAlgebra k N`. -/
private noncomputable abbrev glFinType (N : ℕ) : FiniteTypeCommHopfAlgCat.{u, u} k :=
  ⟨GeneralLinear.coordinateHopfAlgebra k N, (finiteTypeCommHopfAlgProperty_iff _).mpr inferInstance⟩

/-- The algebraic envelope (Zariski closure inside `GL_N`) of `τ : Representation k G (Fin N → k)`,
as a finite-type commutative Hopf algebra over `k`. -/
noncomputable def algebraicEnvelope (τ : Representation k G (Fin N → k)) :
    FiniteTypeCommHopfAlgCat.{u, u} k :=
  FiniteTypeCommHopfAlgCat.quotient (glFinType (k := k) N) (vanishingHopfIdeal τ)

/-- The canonical surjective quotient bialgebra homomorphism from `k[GL_N]` onto the algebraic
envelope of `τ`. -/
noncomputable def algebraicEnvelopeMk (τ : Representation k G (Fin N → k)) :
    GeneralLinear.coordinateHopfAlgebra k N →ₐc[k] algebraicEnvelope τ :=
  FiniteTypeCommHopfAlgCat.toBialgHom
    (FiniteTypeCommHopfAlgCat.mkQuotient (glFinType (k := k) N) (vanishingHopfIdeal τ))

/-- The quotient map `algebraicEnvelopeMk τ : k[GL_N] →ₐc[k] algebraicEnvelope τ` is surjective. -/
theorem algebraicEnvelopeMk_surjective (τ : Representation k G (Fin N → k)) :
    Function.Surjective (algebraicEnvelopeMk τ) := by
  exact _root_.CommHopfAlgCat.mkQuotient_surjective
    (GeneralLinear.coordinateHopfAlgebra k N) (vanishingHopfIdeal τ)

/-- Auxiliary group homomorphism into the `k`-points of the quotient Hopf algebra of `GL_N` by
`vanishingHopfIdeal τ`. -/
private noncomputable def algebraicEnvelopePointAux (τ : Representation k G (Fin N → k)) :
    G →* TauCeti.HopfAlgebra.points (R := k)
      (H := _root_.CommHopfAlgCat.quotient
        (GeneralLinear.coordinateHopfAlgebra k N) (vanishingHopfIdeal τ))
      (CommAlgCat.of k k) where
  toFun g :=
    TauCeti.CommHopfAlgCat.liftQuotientPoint
      (GeneralLinear.coordinateHopfAlgebra k N) (vanishingHopfIdeal τ)
      (CommAlgCat.of k k) (matrixPoint τ g)
      (fun _ hh ↦ (mem_vanishingHopfIdeal_iff τ).mp hh g)
  map_one' := by
    apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective
      (GeneralLinear.coordinateHopfAlgebra k N) (vanishingHopfIdeal τ) (CommAlgCat.of k k)
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint, map_one, map_one]
  map_mul' g h := by
    apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective
      (GeneralLinear.coordinateHopfAlgebra k N) (vanishingHopfIdeal τ) (CommAlgCat.of k k)
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint, map_mul]
    symm
    rw [map_mul, TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint,
      TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint]

/-- The canonical group homomorphism from `G` into the `k`-points of `algebraicEnvelope τ`. -/
noncomputable def algebraicEnvelopePoint (τ : Representation k G (Fin N → k)) :
    G →* WithConv ((algebraicEnvelope τ : Type u) →ₐ[k] k) :=
  algebraicEnvelopePointAux τ

/-- Evaluating `algebraicEnvelopePoint τ g` on `algebraicEnvelopeMk τ h` recovers
`(matrixPoint τ g).ofConv h`. -/
@[simp]
theorem algebraicEnvelopePoint_mk (τ : Representation k G (Fin N → k))
    (g : G) (h : GeneralLinear.coordinateHopfAlgebra k N) :
    (algebraicEnvelopePoint τ g).ofConv (algebraicEnvelopeMk τ h) =
      (matrixPoint τ g).ofConv h := by
  exact TauCeti.CommHopfAlgCat.liftQuotientPoint_mk
    (GeneralLinear.coordinateHopfAlgebra k N) (vanishingHopfIdeal τ)
    (CommAlgCat.of k k) (matrixPoint τ g) _ h

/-- Precomposing `algebraicEnvelopePoint τ g` with `algebraicEnvelopeMk τ` recovers
`matrixPoint τ g`. -/
theorem algebraicEnvelopePoint_comp_mk (τ : Representation k G (Fin N → k)) (g : G) :
    BialgHom.mapDomain (algebraicEnvelopeMk τ) (algebraicEnvelopePoint τ g) =
      matrixPoint τ g := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro h
  rw [BialgHom.mapDomain_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
  exact algebraicEnvelopePoint_mk τ g h

/-- The image of `G` via `algebraicEnvelopePoint τ` separates points of `algebraicEnvelope τ`. -/
theorem eq_zero_of_forall_algebraicEnvelopePoint_eq_zero (τ : Representation k G (Fin N → k))
    {h : algebraicEnvelope τ}
    (hh : ∀ g : G, (algebraicEnvelopePoint τ g).ofConv h = 0) : h = 0 := by
  obtain ⟨a, rfl⟩ := algebraicEnvelopeMk_surjective τ h
  change (_root_.CommHopfAlgCat.mkQuotient
      (GeneralLinear.coordinateHopfAlgebra k N) (vanishingHopfIdeal τ)).hom a = 0
  rw [_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff, mem_vanishingHopfIdeal_iff]
  intro g; rw [← algebraicEnvelopePoint_mk τ g a]; exact hh g

/-- The `G`-representation induced on an `algebraicEnvelope τ`-comodule `U` by pulling back
`basePointsRepresentation` along `algebraicEnvelopePoint τ`. -/
noncomputable def ofAlgebraicEnvelopeComodule (τ : Representation k G (Fin N → k))
    (U : Type w) [AddCommGroup U] [Module k U] [Comodule k (algebraicEnvelope τ) U] :
    Representation k G U :=
  (Comodule.basePointsRepresentation (H := algebraicEnvelope τ) U).comp
    (algebraicEnvelopePoint τ)

/-- The action of `g : G` in `ofAlgebraicEnvelopeComodule τ U` is the action of the point
`algebraicEnvelopePoint τ g`. -/
@[simp]
theorem ofAlgebraicEnvelopeComodule_apply (τ : Representation k G (Fin N → k))
    (U : Type w) [AddCommGroup U] [Module k U] [Comodule k (algebraicEnvelope τ) U]
    (g : G) (u : U) :
    ofAlgebraicEnvelopeComodule τ U g u =
      Comodule.basePointsRepresentation (H := algebraicEnvelope τ) U
        (algebraicEnvelopePoint τ g) u := by rfl

/-- Order isomorphism between `algebraicEnvelope τ`-subcomodules of `U` and `G`-subrepresentations
of `ofAlgebraicEnvelopeComodule τ U`. -/
noncomputable def subcomoduleEquivSubrepresentation (τ : Representation k G (Fin N → k))
    (U : Type w) [AddCommGroup U] [Module k U] [Comodule k (algebraicEnvelope τ) U] :
    Subcomodule k (algebraicEnvelope τ) U ≃o
      Subrepresentation (ofAlgebraicEnvelopeComodule τ U) where
  toFun M :=
    { toSubmodule := M.toSubmodule
      apply_mem_toSubmodule := fun g _ hm ↦
        Comodule.basePointsRepresentation_mem M (algebraicEnvelopePoint τ g) hm }
  invFun S :=
    Subcomodule.ofSubmodule S.toSubmodule fun m hm ↦ by
      let H := (algebraicEnvelope τ : Type u)
      let q : U →ₗ[k] U ⧸ S.toSubmodule := S.toSubmodule.mkQ
      have hexact := rTensor_exact H (LinearMap.exact_subtype_mkQ S.toSubmodule)
        (Submodule.mkQ_surjective S.toSubmodule)
      change Comodule.coact (R := k) (C := H) m ∈ LinearMap.range (S.toSubmodule.subtype.rTensor H)
      rw [← hexact.linearMap_ker_eq, LinearMap.mem_ker]
      apply eq_zero_of_forall_rid_lTensor_eq_zero
        (fun g : G ↦ (algebraicEnvelopePoint τ g).ofConv.toLinearMap)
        (fun h hh ↦ eq_zero_of_forall_algebraicEnvelopePoint_eq_zero τ hh)
      intro g
      have hcomm : ∀ z : U ⊗[k] H,
          _root_.TensorProduct.rid k (U ⧸ S.toSubmodule)
              (LinearMap.lTensor (U ⧸ S.toSubmodule)
                (algebraicEnvelopePoint τ g).ofConv.toLinearMap (q.rTensor H z)) =
            q (_root_.TensorProduct.rid k U
              (LinearMap.lTensor U (algebraicEnvelopePoint τ g).ofConv.toLinearMap z)) := fun z ↦ by
        induction z using _root_.TensorProduct.inductionOn with
        | tmul u h =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
              _root_.TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, map_smul]
        | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      rw [hcomm]
      have hact : _root_.TensorProduct.rid k U
            (LinearMap.lTensor U (algebraicEnvelopePoint τ g).ofConv.toLinearMap
              (Comodule.coact (R := k) (C := H) m)) =
          ofAlgebraicEnvelopeComodule τ U g m := by
        rw [ofAlgebraicEnvelopeComodule_apply, Comodule.basePointsRepresentation_apply,
          Comodule.endOfPoint_tmul, one_smul, _root_.TensorProduct.lid_comm]
      rw [hact]
      exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr (S.apply_mem_toSubmodule g hm)
  left_inv _ := Subcomodule.ext fun _ ↦ Iff.rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

/-- `subcomoduleEquivSubrepresentation` preserves the underlying submodule. -/
@[simp]
theorem subcomoduleEquivSubrepresentation_toSubmodule (τ : Representation k G (Fin N → k))
    (U : Type w) [AddCommGroup U] [Module k U] [Comodule k (algebraicEnvelope τ) U]
    (M : Subcomodule k (algebraicEnvelope τ) U) :
    (subcomoduleEquivSubrepresentation τ U M).toSubmodule = M.toSubmodule := by rfl

/-- The inverse of `subcomoduleEquivSubrepresentation` preserves the underlying submodule. -/
@[simp]
theorem subcomoduleEquivSubrepresentation_symm_toSubmodule (τ : Representation k G (Fin N → k))
    (U : Type w) [AddCommGroup U] [Module k U] [Comodule k (algebraicEnvelope τ) U]
    (S : Subrepresentation (ofAlgebraicEnvelopeComodule τ U)) :
    ((subcomoduleEquivSubrepresentation τ U).symm S).toSubmodule = S.toSubmodule := by rfl

/-- An `algebraicEnvelope τ`-comodule is completely reducible iff its induced `G`-representation
is semisimple. -/
theorem isCompletelyReducible_iff_isSemisimpleRepresentation_ofAlgebraicEnvelopeComodule
    (τ : Representation k G (Fin N → k))
    (U : Type w) [AddCommGroup U] [Module k U] [Comodule k (algebraicEnvelope τ) U] :
    Comodule.IsCompletelyReducible k (algebraicEnvelope τ) U ↔
      (ofAlgebraicEnvelopeComodule τ U).IsSemisimpleRepresentation := by
  let e := subcomoduleEquivSubrepresentation τ U
  have hbot : (⊥ : Subrepresentation (ofAlgebraicEnvelopeComodule τ U)).toSubmodule = ⊥ := rfl
  have htop : (⊤ : Subrepresentation (ofAlgebraicEnvelopeComodule τ U)).toSubmodule = ⊤ := rfl
  constructor
  · intro hcr; refine ⟨fun S ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := hcr.exists_isCompl (e.symm S)
    refine ⟨e Q, ?_, ?_⟩
    · rw [disjoint_iff]; apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_inf, hbot]; simpa [e] using hQ.disjoint.eq_bot
    · rw [codisjoint_iff]; apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_sup, htop]; simpa [e] using hQ.codisjoint.eq_top
  · intro hss; apply Comodule.IsCompletelyReducible.of_exists_isCompl; intro W
    obtain ⟨T, hT⟩ := hss.exists_isCompl (e W)
    refine ⟨e.symm T, ?_, ?_⟩
    · rw [disjoint_iff]
      have hinf := congrArg Subrepresentation.toSubmodule hT.disjoint.eq_bot
      rw [Subrepresentation.toSubmodule_inf, hbot] at hinf; simpa [e] using hinf
    · rw [codisjoint_iff]
      have hsup := congrArg Subrepresentation.toSubmodule hT.codisjoint.eq_top
      rw [Subrepresentation.toSubmodule_sup, htop] at hsup; simpa [e] using hsup

/-- The standard `N`-dimensional comodule of `algebraicEnvelope τ`, obtained by corestricting the
standard comodule of `GL_N` along `algebraicEnvelopeMk τ`. -/
@[instance_reducible]
noncomputable def algebraicEnvelopeStandardComodule (τ : Representation k G (Fin N → k)) :
    Comodule k (algebraicEnvelope τ) (Fin N → k) :=
  GeneralLinear.corestrictStandardComodule k N (algebraicEnvelopeMk τ)

/-- The standard comodule of `algebraicEnvelope τ` is faithful. -/
theorem isFaithful_algebraicEnvelopeStandardComodule (τ : Representation k G (Fin N → k)) :
    let _ := algebraicEnvelopeStandardComodule τ
    Comodule.IsFaithful (k := k) (H := algebraicEnvelope τ) (V := Fin N → k) := by
  exact GeneralLinear.isFaithful_corestrictStandardComodule k N (algebraicEnvelopeMk τ)
    (algebraicEnvelopeMk_surjective τ)

/-- Pulling back the standard comodule of `algebraicEnvelope τ` to `G` recovers the original
representation `τ`. -/
theorem ofAlgebraicEnvelopeComodule_standard (τ : Representation k G (Fin N → k)) :
    let _ := algebraicEnvelopeStandardComodule τ
    ofAlgebraicEnvelopeComodule τ (Fin N → k) = τ := by
  let _ := algebraicEnvelopeStandardComodule τ
  apply MonoidHom.ext; intro g; apply LinearMap.ext; intro w
  rw [ofAlgebraicEnvelopeComodule_apply]
  have hcor' := DFunLike.congr_fun (Comodule.basePointsRepresentation_corestrict
    (R := k) (M := Fin N → k) (algebraicEnvelopeMk τ) (algebraicEnvelopePoint τ g)) w
  change Comodule.basePointsRepresentation (H := algebraicEnvelope τ) (Fin N → k)
      (algebraicEnvelopePoint τ g) w =
    Comodule.basePointsRepresentation (H := GeneralLinear.coordinateHopfAlgebra k N)
      (Fin N → k)
      (BialgHom.mapDomain (algebraicEnvelopeMk τ) (algebraicEnvelopePoint τ g)) w at hcor'
  rw [hcor', algebraicEnvelopePoint_comp_mk, basePointsRepresentation_matrixPoint]

/-- Pulling back the tensor product of two `algebraicEnvelope τ`-comodules to `G` agrees with the
tensor product of their induced `G`-representations. -/
theorem ofAlgebraicEnvelopeComodule_tensor (τ : Representation k G (Fin N → k))
    (U₁ : Type w₁) [AddCommGroup U₁] [Module k U₁] [Comodule k (algebraicEnvelope τ) U₁]
    (U₂ : Type w₂) [AddCommGroup U₂] [Module k U₂] [Comodule k (algebraicEnvelope τ) U₂] :
    let _ := Comodule.tensor (R := k) (C := algebraicEnvelope τ) (M := U₁) (N := U₂)
    ofAlgebraicEnvelopeComodule τ (U₁ ⊗[k] U₂) =
      (ofAlgebraicEnvelopeComodule τ U₁).tprod (ofAlgebraicEnvelopeComodule τ U₂) := by
  let _ := Comodule.tensor (R := k) (C := algebraicEnvelope τ) (M := U₁) (N := U₂)
  apply MonoidHom.ext; intro g; apply _root_.TensorProduct.ext'; intro u₁ u₂
  rw [ofAlgebraicEnvelopeComodule_apply, Representation.tprod_apply,
    _root_.TensorProduct.map_tmul, ofAlgebraicEnvelopeComodule_apply,
    ofAlgebraicEnvelopeComodule_apply, Comodule.basePointsRepresentation_apply]
  let p := algebraicEnvelopePoint τ g
  have hten := Comodule.endOfPoint_tensor_tmul (R := k) (H := algebraicEnvelope τ)
    (A := k) (V := U₁) (W := U₂) p.ofConv 1 1 u₁ u₂
  rw [one_mul] at hten; rw [← hten]
  have h1 : Comodule.endOfPoint U₁ p.ofConv (1 ⊗ₜ[k] u₁) =
      1 ⊗ₜ[k] Comodule.basePointsRepresentation (H := algebraicEnvelope τ) U₁ p u₁ := by
    rw [Comodule.endOfPoint_tmul, one_smul,
      Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
  have h2 : Comodule.endOfPoint U₂ p.ofConv (1 ⊗ₜ[k] u₂) =
      1 ⊗ₜ[k] Comodule.basePointsRepresentation (H := algebraicEnvelope τ) U₂ p u₂ := by
    rw [Comodule.endOfPoint_tmul, one_smul,
      Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
  rw [h1, h2, _root_.TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul,
    _root_.TensorProduct.lid_tmul, one_smul]

end AlgebraicEnvelope

section CharZeroLinearReductivity

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- Over an algebraically closed field, a submodule of a comodule over a reduced finite-type
commutative Hopf algebra is a subcomodule whenever it is stable under all `k`-points. -/
private noncomputable def subcomoduleOfBasePointsStable
    (A : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced A]
    {M : Type w} [AddCommGroup M] [Module k M] [Comodule k A M]
    (N : Submodule k M)
    (hN : ∀ (g : WithConv (A →ₐ[k] k)) {m : M}, m ∈ N →
      Comodule.basePointsRepresentation (H := A) M g m ∈ N) : Subcomodule k A M :=
  Subcomodule.ofEndOfPointStable (K := k) N fun g m hm ↦ by
    rw [Comodule.endOfPoint_tmul, one_smul]
    have hpt := Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation
      (R := k) (H := A) (M := M) (toConv g) m
    rw [WithConv.ofConv_toConv] at hpt; rw [hpt]
    exact Submodule.tmul_mem_baseChange_of_mem (1 : k) (hN (toConv g) hm)

/-- **Clifford's theorem for the identity component**: over an algebraically closed field of
characteristic zero, the restriction of any finite-dimensional completely reducible comodule of
an affine algebraic group `H` to its identity component `H⁰` remains completely reducible. -/
theorem isCompletelyReducible_identityComponent_of_isCompletelyReducible
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (hcr : Comodule.IsCompletelyReducible k H M) :
    let _ : Comodule k (FiniteTypeCommHopfAlgCat.identityComponent H) M :=
      Comodule.Corestrict
        (FiniteTypeCommHopfAlgCat.toBialgHom
          (FiniteTypeCommHopfAlgCat.mkQuotient H
            (TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)))).toCoalgHom
    Comodule.IsCompletelyReducible k (FiniteTypeCommHopfAlgCat.identityComponent H) M := by
  let I := TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)
  let H0 := FiniteTypeCommHopfAlgCat.identityComponent H
  let φ : H →ₐc[k] H0 :=
    FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient H I)
  let _ : Comodule k H0 M := Comodule.Corestrict φ.toCoalgHom
  let _ : Group (FiniteTypeCommHopfAlgCat.componentGroupPoints H) :=
    (FiniteTypeCommHopfAlgCat.componentGroupPoints H).str
  have _ : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero k H
  have _ : IsReduced H0 := TauCeti.HopfAlgebra.isReduced_of_charZero k H0
  let ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  let ι : WithConv (H0 →ₐ[k] k) →* WithConv (H →ₐ[k] k) := BialgHom.mapDomain φ
  have hι_eq : ∀ h : WithConv (H0 →ₐ[k] k),
      ι h = TauCeti.CommHopfAlgCat.quotientPointsHom H.obj I (CommAlgCat.of k k) h := fun h ↦ by
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, BialgHom.mapDomain_apply]; rfl
  have hι_conj : ∀ (g : WithConv (H →ₐ[k] k)) (h : WithConv (H0 →ₐ[k] k)),
      ∃ h' : WithConv (H0 →ₐ[k] k), ι h' = g⁻¹ * ι h * g := by
    intro g h
    have h1 : FiniteTypeCommHopfAlgCat.componentGroupPointsMk H (ι h) = 1 :=
      (FiniteTypeCommHopfAlgCat.componentGroupPointsMk_eq_one_iff H (ι h)).mpr (by
        rw [hι_eq]
        exact TauCeti.CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup
          H.obj I (CommAlgCat.of k k) h)
    have hconj : FiniteTypeCommHopfAlgCat.componentGroupPointsMk H (g⁻¹ * ι h * g) = 1 := by
      rw [map_mul, map_mul, map_inv, h1, mul_one, inv_mul_cancel]
    obtain ⟨h', hh'⟩ := (FiniteTypeCommHopfAlgCat.componentGroupPointsMk_eq_one_iff H _).mp hconj
    exact ⟨h', (hι_eq h').trans hh'⟩
  let translate : WithConv (H →ₐ[k] k) → Subcomodule k H0 M → Subcomodule k H0 M := fun g T ↦
    subcomoduleOfBasePointsStable H0 (T.toSubmodule.map (ρ g)) fun h v ⟨t, ht, hvt⟩ ↦ by
      rw [← hvt, Comodule.basePointsRepresentation_corestrict φ h]
      obtain ⟨h', hh'⟩ := hι_conj g h
      have hact : ρ (ι h) (ρ g t) = ρ g (ρ (ι h') t) := by
        calc ρ (ι h) (ρ g t) = ρ (ι h * g) t := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ (g * (g⁻¹ * ι h * g)) t := by rw [← mul_assoc, mul_inv_cancel_left]
          _ = ρ g (ρ (ι h') t) := by rw [← hh', map_mul, mul_apply_eq_comp]
      rw [show Comodule.basePointsRepresentation (R := k) (H := H) M (ι h) (ρ g t) =
        ρ (ι h) (ρ g t) from rfl, hact]
      refine ⟨ρ (ι h') t, ?_, rfl⟩
      have ht' := Comodule.basePointsRepresentation_mem T h' ht
      rwa [Comodule.basePointsRepresentation_corestrict φ h'] at ht'
  have htr_sub (g : WithConv (H →ₐ[k] k)) (T : Subcomodule k H0 M) :
      (translate g T).toSubmodule = T.toSubmodule.map (ρ g) :=
    Subcomodule.ofEndOfPointStable_toSubmodule _ _
  have htr_comp (g₁ g₂ : WithConv (H →ₐ[k] k)) (T : Subcomodule k H0 M) :
      (T.toSubmodule.map (ρ g₂)).map (ρ g₁) = T.toSubmodule.map (ρ (g₁ * g₂)) := by
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
  have htr_inv (g : WithConv (H →ₐ[k] k)) (T : Subcomodule k H0 M) :
      translate g⁻¹ (translate g T) = T := Subcomodule.ext fun m ↦ by
    rw [← Subcomodule.mem_toSubmodule, ← Subcomodule.mem_toSubmodule, htr_sub, htr_sub, htr_comp,
      inv_mul_cancel, map_one]
    change m ∈ Submodule.map LinearMap.id T.toSubmodule ↔ m ∈ T.toSubmodule
    rw [Submodule.map_id]
  have htr_bot (g : WithConv (H →ₐ[k] k)) : translate g ⊥ = ⊥ := Subcomodule.ext fun m ↦ by
    rw [← Subcomodule.mem_toSubmodule, htr_sub, Subcomodule.bot_toSubmodule, Submodule.map_bot,
      Submodule.mem_bot, Subcomodule.mem_bot]
  have htr_atom (g : WithConv (H →ₐ[k] k)) {T : Subcomodule k H0 M} (hT : IsAtom T) :
      IsAtom (translate g T) := by
    refine ⟨fun hbot ↦ hT.1 (by rw [← htr_inv g T, hbot, htr_bot]), fun P hP ↦ ?_⟩
    have hP_le : translate g⁻¹ P ≤ T := by
      rw [← Subcomodule.toSubmodule_le_toSubmodule, htr_sub]
      calc P.toSubmodule.map (ρ g⁻¹)
          ≤ (T.toSubmodule.map (ρ g)).map (ρ g⁻¹) :=
              Submodule.map_mono (htr_sub g T ▸ Subcomodule.toSubmodule_le_toSubmodule.mpr hP.le)
        _ = T.toSubmodule := by rw [htr_comp, inv_mul_cancel, map_one]; exact Submodule.map_id _
    have hP_ne : translate g⁻¹ P ≠ T := fun heq ↦
      hP.ne (by simpa [heq] using (htr_inv g⁻¹ P).symm)
    simpa [hT.2 (translate g⁻¹ P) (lt_of_le_of_ne hP_le hP_ne), htr_bot] using (htr_inv g⁻¹ P).symm
  rw [Comodule.isCompletelyReducible_iff_sSup_atoms_eq_top] at hcr ⊢
  have hS_le : ∀ S : Subcomodule k H M, IsAtom S →
      S.toSubmodule ≤ (sSup {T : Subcomodule k H0 M | IsAtom T}).toSubmodule := by
    intro S hS
    have hS0_ne : S.corestrict φ.toCoalgHom ≠ ⊥ := fun hbot ↦
      hS.1 (Subcomodule.ext fun m ↦ by
        rw [← Subcomodule.mem_corestrict φ.toCoalgHom S m, hbot, Subcomodule.mem_bot,
          Subcomodule.mem_bot])
    obtain ⟨T, hTatom, hTS⟩ := exists_isAtom_le_of_ne_bot hS0_ne
    let Usub : Submodule k M := ⨆ g : WithConv (H →ₐ[k] k), (translate g T).toSubmodule
    let U : Subcomodule k H M := subcomoduleOfBasePointsStable H Usub fun h m hm ↦ by
      have hmap_le : Usub.map (ρ h) ≤ Usub := by
        rw [Submodule.map_iSup]
        refine iSup_le fun g ↦ ?_
        rw [htr_sub, htr_comp, ← htr_sub]
        exact le_iSup (fun g' ↦ (translate g' T).toSubmodule) (h * g)
      exact hmap_le (Submodule.mem_map_of_mem hm)
    have hU_sub : U.toSubmodule = Usub := Subcomodule.ofEndOfPointStable_toSubmodule _ _
    have hUS : U ≤ S := by
      rw [← Subcomodule.toSubmodule_le_toSubmodule, hU_sub]
      refine iSup_le fun g ↦ ?_
      rw [htr_sub, Submodule.map_le_iff_le_comap]
      exact fun t ht ↦ Comodule.basePointsRepresentation_mem S g
        ((Subcomodule.mem_corestrict φ.toCoalgHom S t).mp (hTS ht))
    have hUne : U ≠ ⊥ := fun hbot ↦ hTatom.1 <| Subcomodule.toSubmodule_eq_bot.mp <|
      le_bot_iff.mp <| by
        have hT1 : (translate 1 T).toSubmodule = T.toSubmodule := by
          rw [htr_sub, map_one]; exact Submodule.map_id _
        have h1 : T.toSubmodule ≤ U.toSubmodule :=
          hU_sub ▸ hT1 ▸ le_iSup (fun g ↦ (translate g T).toSubmodule) 1
        rwa [hbot, Subcomodule.bot_toSubmodule] at h1
    have hUeq : U = S := by_contra fun hne ↦ hUne (hS.2 U (lt_of_le_of_ne hUS hne))
    rw [← hUeq, hU_sub]
    exact iSup_le fun g ↦ Subcomodule.toSubmodule_le_toSubmodule.mpr (le_sSup (htr_atom g hTatom))
  apply Subcomodule.ext; intro m
  refine ⟨fun _ ↦ Subcomodule.mem_top m, fun _ ↦ ?_⟩
  obtain ⟨f, hf, hsum⟩ := Subcomodule.mem_sSup.mp (hcr ▸ Subcomodule.mem_top m)
  rw [← hsum]
  exact Submodule.sum_mem (sSup {T : Subcomodule k H0 M | IsAtom T}).toSubmodule
    fun S _ ↦ hS_le S.val S.property (hf S)

/-- **Characteristic-zero linear reductivity criterion**: a finite-type affine algebraic group
over an algebraically closed field of characteristic zero that admits a faithful completely
reducible comodule is linearly reductive. -/
theorem isLinearlyReductive_of_faithful_isCompletelyReducible_of_charZero
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hcr : Comodule.IsCompletelyReducible k H M)
    (hfaith : Comodule.IsFaithful (k := k) (H := H) (V := M)) :
    TauCeti.Coalgebra.IsLinearlyReductive.{u, u, u} k H := by
  have _ : Module.Finite k M := hfaith.finite
  have _ : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero k H
  let I := TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)
  let H0 := FiniteTypeCommHopfAlgCat.identityComponent H
  let φ : H →ₐc[k] H0 :=
    FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient H I)
  have _ : IsReduced H0 := TauCeti.HopfAlgebra.isReduced_of_charZero k H0
  have hφ_surj : Function.Surjective φ := _root_.CommHopfAlgCat.mkQuotient_surjective H.obj I
  have hLR0 : TauCeti.Coalgebra.IsLinearlyReductive.{u, u, u} k H0 := by
    let _ : Comodule k H0 M := Comodule.Corestrict φ.toCoalgHom
    have hur :=
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_isFaithful k H0 M
        (isCompletelyReducible_identityComponent_of_isCompletelyReducible H hcr)
        (Comodule.isFaithful_corestrict_of_surjective φ hφ_surj hfaith)
    have hsmooth : Algebra.Smooth k H0 :=
      (smoothCommHopfAlgProperty_iff H0.obj).mp (smoothCommHopfAlgProperty_of_charZero k H0.obj)
    have hred : reductiveCommHopfAlgProperty k H0 :=
      (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation k H0).mpr
        ⟨hsmooth, FiniteTypeCommHopfAlgCat.geometricallyConnected_identityComponent H, hur⟩
    exact (linearlyReductiveCommHopfAlgProperty_iff k H0.obj).mp hred.linearlyReductive
  rw [TauCeti.Coalgebra.isLinearlyReductive_iff_forall_fixedMap_surjective_of_surjective]
  intro M₁ M₂ f hf y
  let _ : AddCommGroup M₁ := Module.addCommMonoidToAddCommGroup k
  let _ : AddCommGroup M₂ := Module.addCommMonoidToAddCommGroup k
  have hInorm : I.IsNormal := FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal H
  obtain ⟨a, ha_surj, ha_eq⟩ :=
    hInorm.exists_surjective_hom_weightSpaceOneSubcomodule hLR0 f.hom hf
  have hy_w : (y : M₂) ∈ hInorm.weightSpaceOneSubcomodule M₂ := by
    rw [hInorm.mem_weightSpaceOneSubcomodule, Comodule.mem_fixedSubcomodule.mp y.property]; simp
  obtain ⟨x₀', hx₀'⟩ := ha_surj ⟨y.val, hy_w⟩
  let x₀ : M₁ := x₀'.val
  have hfx₀ : f.hom x₀ = y.val := by simpa [x₀, ha_eq] using congrArg Subtype.val hx₀'
  have hx₀_fixed : ∀ n : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj I
      (CommAlgCat.of k k), Comodule.basePointsRepresentation (H := H) M₁ n.val x₀ = x₀ := by
    have hq := (hInorm.mem_weightSpaceOneSubcomodule (V := M₁)).mp x₀'.property
    have hmem := HopfIdeal.mem_basePointFixedSubmodule_of_quotient_coact_eq_tmul_one I x₀ (by
      rw [_root_.CommHopfAlgCat.mkQuotient_toLinearMap]; exact hq)
    exact (HopfIdeal.mem_basePointFixedSubmodule I x₀).mp hmem
  classical
  let Γ := FiniteTypeCommHopfAlgCat.componentGroupPoints H
  let _ : Group Γ := Γ.str
  have _ : Finite Γ := FiniteTypeCommHopfAlgCat.instFiniteComponentGroupPoints H
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hcard_ne : (Fintype.card Γ : k) ≠ 0 := by
    have _ : Nonempty Γ := ⟨1⟩; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let π := FiniteTypeCommHopfAlgCat.componentGroupPointsMk H
  let sec : Γ → WithConv (H →ₐ[k] k) :=
    Function.surjInv (FiniteTypeCommHopfAlgCat.componentGroupPointsMk_surjective H)
  have hsec : ∀ q : Γ, π (sec q) = q :=
    Function.surjInv_eq (FiniteTypeCommHopfAlgCat.componentGroupPointsMk_surjective H)
  have hcoset : ∀ g₁ g₂ : WithConv (H →ₐ[k] k), π g₁ = π g₂ →
      Comodule.basePointsRepresentation (H := H) M₁ g₁ x₀ =
        Comodule.basePointsRepresentation (H := H) M₁ g₂ x₀ := by
    intro g₁ g₂ heq
    have hdiff : π (g₂⁻¹ * g₁) = 1 := by rw [map_mul, map_inv, heq, inv_mul_cancel]
    have hmem := (FiniteTypeCommHopfAlgCat.componentGroupPointsMk_eq_one_iff H _).mp hdiff
    have := congrArg (Comodule.basePointsRepresentation (H := H) M₁ g₂)
      (hx₀_fixed ⟨g₂⁻¹ * g₁, hmem⟩)
    simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using this
  let x : M₁ := (Fintype.card Γ : k)⁻¹ •
    ∑ q : Γ, Comodule.basePointsRepresentation (H := H) M₁ (sec q) x₀
  have hx_in : x ∈ Comodule.fixedSubcomodule k H M₁ := by
    rw [Comodule.mem_fixedSubcomodule,
      Comodule.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq]
    intro h; simp only [x, map_smul, map_sum]; congr 1
    calc ∑ q : Γ, Comodule.basePointsRepresentation (H := H) M₁ h
            (Comodule.basePointsRepresentation (H := H) M₁ (sec q) x₀)
        = ∑ q : Γ, Comodule.basePointsRepresentation (H := H) M₁ (h * sec q) x₀ :=
            Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, mul_apply_eq_comp]
      _ = ∑ q : Γ, Comodule.basePointsRepresentation (H := H) M₁ (sec (π h * q)) x₀ :=
            Finset.sum_congr rfl fun q _ ↦ hcoset _ _ (by rw [map_mul, hsec, hsec])
      _ = ∑ q : Γ, Comodule.basePointsRepresentation (H := H) M₁ (sec q) x₀ :=
            Equiv.sum_comp (Equiv.mulLeft (π h))
              (fun q : Γ ↦ Comodule.basePointsRepresentation (H := H) M₁ (sec q) x₀)
  refine ⟨⟨x, hx_in⟩, Subtype.ext ?_⟩
  rw [Comodule.Hom.fixedMap_apply]
  simp only [x, map_smul, map_sum]
  have hterm : ∀ q : Γ,
      f.hom (Comodule.basePointsRepresentation (H := H) M₁ (sec q) x₀) = y.val := fun q ↦ by
    calc f.hom (Comodule.basePointsRepresentation (H := H) M₁ (sec q) x₀)
        = Comodule.basePointsRepresentation (H := H) M₂ (sec q) (f.hom x₀) :=
            hom_basePointsRepresentation f.hom (sec q) x₀
      _ = Comodule.basePointsRepresentation (H := H) M₂ (sec q) y.val := by rw [hfx₀]
      _ = y.val := Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one y.val
            (Comodule.mem_fixedSubcomodule.mp y.property) (sec q)
  have hsum : ∑ q : Γ, f.hom (Comodule.basePointsRepresentation (H := H) M₁ (sec q) x₀) =
      ∑ _q : Γ, y.val := Finset.sum_congr rfl fun q _ ↦ hterm q
  trans ((Fintype.card Γ : k)⁻¹ • ∑ _q : Γ, y.val)
  · exact congrArg ((Fintype.card Γ : k)⁻¹ • ·) hsum
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]

/-- Over an algebraically closed field of characteristic zero, the algebraic envelope of any
finite-dimensional semisimple coordinate representation is linearly reductive. -/
theorem isLinearlyReductive_algebraicEnvelope_of_isSemisimple_of_charZero
    {G : Type v} [Group G] {N : ℕ}
    {τ : Representation k G (Fin N → k)} (hτ : τ.IsSemisimpleRepresentation) :
    TauCeti.Coalgebra.IsLinearlyReductive.{u, u, u} k (algebraicEnvelope τ) := by
  let _ := algebraicEnvelopeStandardComodule τ
  have hcr : Comodule.IsCompletelyReducible k (algebraicEnvelope τ) (Fin N → k) := by
    rw [isCompletelyReducible_iff_isSemisimpleRepresentation_ofAlgebraicEnvelopeComodule,
      ofAlgebraicEnvelopeComodule_standard]
    exact hτ
  exact isLinearlyReductive_of_faithful_isCompletelyReducible_of_charZero
    (algebraicEnvelope τ) hcr (isFaithful_algebraicEnvelopeStandardComodule τ)

end CharZeroLinearReductivity

end Representation
