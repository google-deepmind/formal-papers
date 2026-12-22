module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Ideal.TensorProduct

import Mathlib.RingTheory.Flat.Equalizer

/-!
# Flat Base Change of Ideal Intersections, Ideal Colons, and Coprime Quotients

Let `R` and `S` be commutative rings with identity and let `S` be an `R`-algebra. When `S` is flat
as an `R`-module (or along a flat ring homomorphism `f : R →+* S`), extending ideals from `R` to
`S` commutes with binary intersections, finite indexed intersections, `Finset`-indexed
intersections, singleton colon ideals, and colon ideals with respect to finitely generated ideals.

We also construct the canonical `S`-linear quotient isomorphism
`(↥I ⧸ Submodule.comap I.subtype J) ≃ₗ[S] (S ⧸ J)` and exact annihilator identity
`Module.annihilator S (↥I ⧸ Submodule.comap I.subtype J) = J` for coprime ideals `I, J` in a
commutative ring `S`, and exhibit the explicit counterexample on
`Polynomial.evalRingHom (2 : ℤ) : ℤ[X] →+* ℤ` showing that flatness cannot be omitted.

## Main declarations

- `Ideal.map_inf_of_flat`, `Ideal.map_iInf_of_flat`, `Ideal.map_biInf_of_flat`: flat base change of
  binary, finite indexed, and `Finset`-indexed ideal intersections along `algebraMap R S`.
- `RingHom.Flat.map_inf`, `RingHom.Flat.map_iInf`, `RingHom.Flat.map_biInf`: flat base change of
  binary, finite indexed, and `Finset`-indexed ideal intersections along `f : R →+* S` (`f.Flat`).
- `Ideal.map_colon_singleton_of_flat`, `Ideal.map_colon_singleton_eq_colon_span_of_flat`,
  `Ideal.map_colon_of_flat`: flat base change of singleton colon ideals and colon ideals with
  respect to finitely generated ideals.
- `Ideal.ker_mkQ_comp_subtype`, `Ideal.surjective_mkQ_comp_subtype_of_isCoprime`,
  `Ideal.quotientInfComapEquiv`, `Ideal.quotientInfComapEquiv_def`,
  `Ideal.quotientInfComapEquiv_mk`, `Ideal.quotientInfComapEquiv_symm_mk`,
  `Ideal.annihilator_quotientInfComap`, `Ideal.le_annihilator_quotientInfComap`: canonical
  `S`-linear isomorphism `I / (I ∩ J) ≃ₗ[S] S / J` and exact annihilator formula for coprime ideals.
- `Ideal.map_inf_evalTwo_lt`, `Polynomial.not_flat_evalRingHom_two_int`: sharpness witness on
  `Polynomial.evalRingHom (2 : ℤ)` showing strict inclusion for `((2) ⊓ (X))ℤ < (2)ℤ ⊓ (X)ℤ` and
  non-flatness of `Polynomial.evalRingHom (2 : ℤ)`.
-/

@[expose] public section

section FlatIdealIntersections

open TensorProduct

namespace Ideal

private lemma map_eq_range_rid_lTensor {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (K : Ideal R) :
    Ideal.map (algebraMap R S) K =
      LinearMap.range ((AlgebraTensorModule.rid R S S).toLinearMap.comp
        (AlgebraTensorModule.lTensor S S K.subtype)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    refine ⟨1 ⊗ₜ[R] ⟨r, hr⟩, ?_⟩
    simp [Algebra.smul_def]
  · rintro _ ⟨z, rfl⟩
    induction z with
    | tmul s x =>
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgebraTensorModule.lTensor_tmul,
        Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, AlgebraTensorModule.rid_tmul]
      rw [Algebra.smul_def, mul_comm]
      exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem _ x.property)
    | add u v hu hv =>
      rw [map_add]
      exact add_mem hu hv

private lemma map_eq_ker_lTensor_mkQ {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (K : Ideal R) :
    Ideal.map (algebraMap R S) K =
      LinearMap.ker ((AlgebraTensorModule.lTensor S S K.mkQ).comp
        (AlgebraTensorModule.rid R S S).symm.toLinearMap) := by
  ext y
  rw [map_eq_range_rid_lTensor, LinearMap.mem_range, LinearMap.mem_ker,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← LinearMap.mem_ker,
    Module.Flat.ker_lTensor_eq, Submodule.ker_mkQ]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa using congrArg (AlgebraTensorModule.rid R S S) hz

/-- Over a flat `R`-algebra `S`, extension of ideals commutes with binary intersections:
`(I ⊓ J).map (algebraMap R S) = I.map (algebraMap R S) ⊓ J.map (algebraMap R S)`. -/
theorem map_inf_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I J : Ideal R) :
    Ideal.map (algebraMap R S) (I ⊓ J) =
      Ideal.map (algebraMap R S) I ⊓ Ideal.map (algebraMap R S) J := by
  refine le_antisymm (Ideal.map_inf_le (algebraMap R S)) fun y ⟨hyI, hyJ⟩ ↦ ?_
  rw [map_eq_range_rid_lTensor] at hyI ⊢
  rcases hyI with ⟨u, rfl⟩
  rw [map_eq_ker_lTensor_mkQ] at hyJ
  let f : ↥I →ₗ[R] R ⧸ J := J.mkQ.comp I.subtype
  have hu_ker : u ∈ LinearMap.ker (AlgebraTensorModule.lTensor S S f) := by
    rw [LinearMap.mem_ker]
    have hcomp : AlgebraTensorModule.lTensor S S f u =
        AlgebraTensorModule.lTensor S S J.mkQ (AlgebraTensorModule.lTensor S S I.subtype u) := by
      simp [f, AlgebraTensorModule.lTensor_comp]
    rw [hcomp]
    simpa using hyJ
  rw [Module.Flat.ker_lTensor_eq] at hu_ker
  rcases hu_ker with ⟨w, rfl⟩
  let g : ↥(LinearMap.ker f) →ₗ[R] ↥(I ⊓ J) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, (Submodule.Quotient.mk_eq_zero J).mp x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨AlgebraTensorModule.lTensor S S g w, ?_⟩
  have hsub : (I ⊓ J).subtype.comp g = I.subtype.comp (LinearMap.ker f).subtype := rfl
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgebraTensorModule.coe_lTensor]
  congr 1
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hsub, LinearMap.lTensor_comp,
    LinearMap.comp_apply]

/-- Over a flat `R`-algebra `S`, extension of ideals commutes with finite indexed intersections:
`(⨅ i : ι, K i).map (algebraMap R S) = ⨅ i : ι, (K i).map (algebraMap R S)`. -/
theorem map_iInf_of_flat {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Finite ι] (K : ι → Ideal R) :
    Ideal.map (algebraMap R S) (⨅ i : ι, K i) =
      ⨅ i : ι, Ideal.map (algebraMap R S) (K i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [← e.iInf_comp, ih]
    exact e.iInf_comp (g := fun i ↦ Ideal.map (algebraMap R S) (K i))
  | h_empty =>
    simp [Ideal.map_top]
  | h_option ih =>
    rw [iInf_option, iInf_option, Ideal.map_inf_of_flat, ih]

/-- Over a flat `R`-algebra `S`, extension of ideals commutes with intersections indexed by any
finite subset `s : Finset ι`. -/
theorem map_biInf_of_flat {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (s : Finset ι) (K : ι → Ideal R) :
    Ideal.map (algebraMap R S) (⨅ i ∈ s, K i) =
      ⨅ i ∈ s, Ideal.map (algebraMap R S) (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.map_top]
  | insert a s _ ih => rw [Finset.iInf_insert, Finset.iInf_insert, map_inf_of_flat, ih]

/-- Over a flat `R`-algebra `S`, extending a singleton colon ideal `(I :_R {x})` yields the
singleton colon ideal `(I S :_S {algebraMap R S x})`. -/
theorem map_colon_singleton_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I : Ideal R) (x : R) :
    Ideal.map (algebraMap R S) (I.colon {x}) =
      (Ideal.map (algebraMap R S) I).colon {algebraMap R S x} := by
  let ψ : R →ₗ[R] R ⧸ I := I.mkQ.comp (LinearMap.mulRight R x)
  have hker : I.colon {x} = LinearMap.ker ψ := by
    ext r
    rw [Submodule.mem_colon_singleton, smul_eq_mul, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.mulRight_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  ext s
  rw [hker, ψ.mem_map_ker_iff_of_flat s, Submodule.mem_colon_singleton, smul_eq_mul,
    ← map_eq_zero_iff (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.injective,
    LinearMap.baseChange_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul,
    Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_comm,
    Submodule.Quotient.mk_eq_zero]

/-- Over a flat `R`-algebra `S`, extending a singleton colon ideal `(I :_R {x})` yields the
principal-ideal colon `(I S :_S (algebraMap R S x))`. -/
theorem map_colon_singleton_eq_colon_span_of_flat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (I : Ideal R) (x : R) :
    Ideal.map (algebraMap R S) (I.colon {x}) =
      (Ideal.map (algebraMap R S) I).colon (Ideal.span {algebraMap R S x} : Set S) := by
  rw [Ideal.colon_span, map_colon_singleton_of_flat]

/-- Over a flat `R`-algebra `S`, extension of ideals commutes with colon ideals with respect to any
finitely generated ideal `J` of `R`: `(I :_R J) S = (I S :_S J S)`. -/
theorem map_colon_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    Ideal.map (algebraMap R S) (I.colon (J : Set R)) =
      (Ideal.map (algebraMap R S) I).colon (Ideal.map (algebraMap R S) J : Set S) := by
  rcases hJ with ⟨F, rfl⟩
  have hR : I.colon (Ideal.span (F : Set R) : Set R) = ⨅ x ∈ F, I.colon {x} := by
    rw [Ideal.colon_span]
    ext r
    simp [Submodule.mem_colon]
  have hS :
      (Ideal.map (algebraMap R S) I).colon
        (Ideal.map (algebraMap R S) (Ideal.span (F : Set R)) : Set S) =
        ⨅ x ∈ F, (Ideal.map (algebraMap R S) I).colon {algebraMap R S x} := by
    rw [Ideal.map_span, Ideal.colon_span]
    ext s
    simp [Submodule.mem_colon]
  rw [hR, hS, map_biInf_of_flat]
  simp_rw [map_colon_singleton_of_flat]

end Ideal

namespace RingHom.Flat

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Along a flat ring homomorphism `f : R →+* S`, extension of ideals commutes with binary
intersections. -/
theorem map_inf {f : R →+* S} (hf : f.Flat) (I J : Ideal R) :
    Ideal.map f (I ⊓ J) = Ideal.map f I ⊓ Ideal.map f J := by
  algebraize [f]
  exact Ideal.map_inf_of_flat I J

/-- Along a flat ring homomorphism `f : R →+* S`, extension of ideals commutes with finite indexed
intersections. -/
theorem map_iInf {ι : Type*} [_root_.Finite ι] {f : R →+* S} (hf : f.Flat) (K : ι → Ideal R) :
    Ideal.map f (⨅ i : ι, K i) = ⨅ i : ι, Ideal.map f (K i) := by
  algebraize [f]
  exact Ideal.map_iInf_of_flat K

/-- Along a flat ring homomorphism `f : R →+* S`, extension of ideals commutes with intersections
indexed by any finite subset `s : Finset ι`. -/
theorem map_biInf {ι : Type*} {f : R →+* S} (hf : f.Flat) (s : Finset ι) (K : ι → Ideal R) :
    Ideal.map f (⨅ i ∈ s, K i) = ⨅ i ∈ s, Ideal.map f (K i) := by
  algebraize [f]
  exact Ideal.map_biInf_of_flat s K

end RingHom.Flat

end FlatIdealIntersections

section CoprimeIdealQuotients

namespace Ideal

/-- For ideals `I, J` in a commutative ring `S`, the kernel of the composite `S`-linear map
`J.mkQ.comp I.subtype : ↥I →ₗ[S] S ⧸ J` equals `Submodule.comap I.subtype J`. -/
theorem ker_mkQ_comp_subtype {S : Type*} [CommRing S] (I J : Ideal S) :
    LinearMap.ker (J.mkQ.comp I.subtype) = Submodule.comap I.subtype J := by
  ext x
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- For coprime ideals `I, J` in a commutative ring `S`, the composite `S`-linear map
`J.mkQ.comp I.subtype : ↥I →ₗ[S] S ⧸ J` is surjective. -/
theorem surjective_mkQ_comp_subtype_of_isCoprime {S : Type*} [CommRing S] {I J : Ideal S}
    (hcop : IsCoprime I J) :
    Function.Surjective (J.mkQ.comp I.subtype) := by
  rw [Ideal.isCoprime_iff_exists] at hcop
  rcases hcop with ⟨u, hu, v, hv, huv⟩
  intro q
  induction q using Quotient.inductionOn with | h s =>
  refine ⟨⟨s * u, Ideal.mul_mem_left I s hu⟩, ?_⟩
  have hsv : s * u - s ∈ J := by
    have h1 : s * u - s = -(s * v) := by
      calc s * u - s = s * (u + v) - s - s * v := by ring
        _ = s * 1 - s - s * v := by rw [huv]
        _ = -(s * v) := by ring
    rw [h1]
    exact neg_mem (Ideal.mul_mem_left J s hv)
  exact (Submodule.Quotient.eq J).mpr hsv

/-- For coprime ideals `I` and `J` in a commutative ring `S`, composing `I ↪ S` with `S ↠ S ⧸ J`
induces the canonical `S`-linear isomorphism
`(↥I ⧸ Submodule.comap I.subtype J) ≃ₗ[S] (S ⧸ J)`. -/
noncomputable def quotientInfComapEquiv {S : Type*} [CommRing S] {I J : Ideal S}
    (hcop : IsCoprime I J) :
    (↥I ⧸ Submodule.comap I.subtype J) ≃ₗ[S] (S ⧸ J) :=
  Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_subtype I J).symm ≪≫ₗ
    (J.mkQ.comp I.subtype).quotKerEquivOfSurjective (surjective_mkQ_comp_subtype_of_isCoprime hcop)

/-- Definitional characterization of `Ideal.quotientInfComapEquiv` via the first isomorphism
theorem for `J.mkQ.comp I.subtype`. -/
theorem quotientInfComapEquiv_def {S : Type*} [CommRing S] {I J : Ideal S}
    (hcop : IsCoprime I J) :
    quotientInfComapEquiv hcop =
      (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_subtype I J).symm ≪≫ₗ
        (J.mkQ.comp I.subtype).quotKerEquivOfSurjective
          (surjective_mkQ_comp_subtype_of_isCoprime hcop)) :=
  rfl

/-- `Ideal.quotientInfComapEquiv` sends the residue class of `x : ↥I` modulo `I ∩ J` to the
residue class of `(x : S)` modulo `J`. -/
@[simp, grind =]
theorem quotientInfComapEquiv_mk {S : Type*} [CommRing S] {I J : Ideal S}
    (hcop : IsCoprime I J) (x : ↥I) :
    Ideal.quotientInfComapEquiv hcop (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x : S) :=
  rfl

/-- The inverse of `Ideal.quotientInfComapEquiv` sends `Ideal.Quotient.mk J (x : S)` for `x : ↥I`
back to `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotientInfComapEquiv_symm_mk {S : Type*} [CommRing S] {I J : Ideal S}
    (hcop : IsCoprime I J) (x : ↥I) :
    (Ideal.quotientInfComapEquiv hcop).symm (Ideal.Quotient.mk J (x : S)) =
      Submodule.Quotient.mk x :=
  (Ideal.quotientInfComapEquiv hcop).symm_apply_apply (Submodule.Quotient.mk x)

/-- For coprime ideals `I` and `J` in a commutative ring `S`, the `S`-annihilator of the quotient
module `↥I ⧸ Submodule.comap I.subtype J` equals `J`. -/
theorem annihilator_quotientInfComap {S : Type*} [CommRing S] {I J : Ideal S}
    (hcop : IsCoprime I J) :
    Module.annihilator S (↥I ⧸ Submodule.comap I.subtype J) = J := by
  rw [(Ideal.quotientInfComapEquiv hcop).annihilator_eq, Ideal.annihilator_quotient]

/-- For coprime ideals `I` and `J` in a commutative ring `S`, the ideal `J` is contained in the
`S`-annihilator of `↥I ⧸ Submodule.comap I.subtype J`. -/
theorem le_annihilator_quotientInfComap {S : Type*} [CommRing S] {I J : Ideal S}
    (hcop : IsCoprime I J) :
    J ≤ Module.annihilator S (↥I ⧸ Submodule.comap I.subtype J) :=
  (annihilator_quotientInfComap hcop).ge

end Ideal

end CoprimeIdealQuotients

section FlatIdealIntersectionSharpness

open Polynomial

namespace Ideal

/-- Sharpness of `[Module.Flat R S]` in `Ideal.map_inf_of_flat`: under the evaluation ring
homomorphism `Polynomial.evalRingHom (2 : ℤ) : ℤ[X] →+* ℤ`, the ideals `I = (2)` and `J = (X)`
satisfy the strict inclusion `((2) ⊓ (X))ℤ < (2)ℤ ⊓ (X)ℤ`. -/
theorem map_inf_evalTwo_lt :
    Ideal.map (Polynomial.evalRingHom (2 : ℤ))
        (Ideal.span {(2 : ℤ[X])} ⊓ Ideal.span {(Polynomial.X : ℤ[X])}) <
      Ideal.map (Polynomial.evalRingHom (2 : ℤ)) (Ideal.span {(2 : ℤ[X])}) ⊓
        Ideal.map (Polynomial.evalRingHom (2 : ℤ)) (Ideal.span {(Polynomial.X : ℤ[X])}) := by
  refine lt_of_le_not_ge (Ideal.map_inf_le _) fun hle ↦ ?_
  have hmem2 : (2 : ℤ) ∈ Ideal.map (Polynomial.evalRingHom (2 : ℤ)) (Ideal.span {(2 : ℤ[X])}) ⊓
      Ideal.map (Polynomial.evalRingHom (2 : ℤ)) (Ideal.span {(Polynomial.X : ℤ[X])}) := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    refine ⟨Ideal.mem_span_singleton.mpr ⟨1, ?_⟩, Ideal.mem_span_singleton.mpr ⟨1, ?_⟩⟩ <;> simp
  have hle4 : Ideal.map (Polynomial.evalRingHom (2 : ℤ))
      (Ideal.span {(2 : ℤ[X])} ⊓ Ideal.span {(Polynomial.X : ℤ[X])}) ≤ Ideal.span {(4 : ℤ)} := by
    rw [Ideal.map_le_iff_le_comap]
    rintro f ⟨hf2, hfX⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hf2 hfX
    rcases hf2 with ⟨g, rfl⟩
    rcases hfX with ⟨h, hgh⟩
    have hg0 : g.eval 0 = 0 := by
      have hev := congrArg (Polynomial.eval 0) hgh
      simp only [eval_mul, eval_ofNat, eval_X, zero_mul] at hev
      omega
    have hXdvd : Polynomial.X ∣ g := by simpa using Polynomial.dvd_iff_isRoot.mpr hg0
    rcases hXdvd with ⟨q, rfl⟩
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    refine ⟨q.eval 2, ?_⟩
    simp only [coe_evalRingHom, eval_mul, eval_ofNat, eval_X]
    ring
  have h2_in_4 : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} := hle4 (hle hmem2)
  rw [Ideal.mem_span_singleton] at h2_in_4
  rcases h2_in_4 with ⟨k, hk⟩
  omega

end Ideal

namespace Polynomial

/-- The evaluation ring homomorphism `Polynomial.evalRingHom (2 : ℤ) : ℤ[X] →+* ℤ` is not flat. -/
theorem not_flat_evalRingHom_two_int : ¬ (Polynomial.evalRingHom (2 : ℤ)).Flat := fun hf ↦
  Ideal.map_inf_evalTwo_lt.ne (hf.map_inf _ _)

end Polynomial

end FlatIdealIntersectionSharpness
