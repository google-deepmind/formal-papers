module

public import PaperLib.RingTheory.Localization.AmalgamatedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Pullback

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Lifted Ideals, Quotient Isomorphisms, and Reducedness of Amalgamated Algebras

Given a ring homomorphism `f : A →+* B` and a two-sided ideal `J : Ideal B`, this module develops
the two canonical families of lifted ideals in the amalgamated algebra
`PaperLib.RingHom.amalgamatedSubring f J` ($A \bowtie^f J$):

- `PaperLib.Ideal.amalgamatedFst` ($I \bowtie^f J$): the pullback of an ideal `I : Ideal A` along
  `PaperLib.RingHom.amalgamatedFst f J`;
- `PaperLib.Ideal.amalgamatedSnd` ($\overline{K}^f$): the pullback of an ideal
  `K : Ideal (PaperLib.RingHom.amalgamatedCodomain f J)` along
  `PaperLib.RingHom.amalgamatedSnd f J`.

We establish their membership API, explicit element description, top-ideal and monotonicity laws,
direct-image retraction under `Ideal.map`, and transport of the split ideal `I ⊕ M` across
`PaperLib.TrivSqZeroExt.amalgamatedRingEquiv`. Specializing to `⊥` gives the canonical quotient
ring isomorphisms
`(PaperLib.RingHom.amalgamatedSubring f J ⧸ PaperLib.Ideal.amalgamatedFst ⊥ f J) ≃+* A` and
`(PaperLib.RingHom.amalgamatedSubring f J ⧸ PaperLib.Ideal.amalgamatedSnd f J ⊥) ≃+*
PaperLib.RingHom.amalgamatedCodomain f J`. Finally, we prove the reducedness characterization
`PaperLib.RingHom.isReduced_amalgamatedSubring_iff` and exhibit `ℤ ⋈ 2ℤ` as a nontrivial reduced
ring that is not an integral domain.

## Main definitions

- `PaperLib.Ideal.amalgamatedFst`, `PaperLib.Ideal.amalgamatedSnd`: lifted ideals $I \bowtie^f J$
  and codomain-lifted ideals $\overline{K}^f$ in $A \bowtie^f J$.
- `PaperLib.RingHom.quotientAmalgamatedFstBotRingEquiv`,
  `PaperLib.RingHom.quotientAmalgamatedSndBotRingEquiv`,
  `PaperLib.RingHom.amalgamatedSubringPullbackEquiv`,
  `PaperLib.RingHom.quotientAmalgamatedFstRingEquiv`: canonical quotient and fiber-product ring
  isomorphisms.
- `PaperLib.Ideal.intTwoSpan`, `PaperLib.Ideal.intTwoSpanZeroTwo`,
  `PaperLib.Ideal.intTwoSpanTwoZero`: principal ideal $2\mathbb{Z}$ and zero-divisor elements in
  $\mathbb{Z} \bowtie 2\mathbb{Z}$.

## Main results

- `PaperLib.Ideal.mem_amalgamatedFst_iff`, `PaperLib.Ideal.mem_amalgamatedFst_iff_exists`,
  `PaperLib.Ideal.amalgamatedFst_eq_top_iff`, `PaperLib.Ideal.map_amalgamatedFst_amalgamatedFst`,
  `PaperLib.Ideal.amalgamatedFst_mono`, `PaperLib.Ideal.amalgamatedFst_le_iff`,
  `PaperLib.Ideal.amalgamatedFst_inf`, `PaperLib.Ideal.amalgamatedFst_iInf`: complete API for
  $I \bowtie^f J$.
- `PaperLib.Ideal.mem_amalgamatedSnd_iff`, `PaperLib.Ideal.amalgamatedSnd_eq_top_iff`,
  `PaperLib.Ideal.map_amalgamatedSnd_amalgamatedSnd`, `PaperLib.Ideal.amalgamatedSnd_mono`:
  complete API for $\overline{K}^f$.
- `PaperLib.RingHom.amalgamatedSubring_eq_pullback`,
  `PaperLib.RingHom.isPrime_amalgamatedFst_iff`, `PaperLib.RingHom.isMaximal_amalgamatedFst_iff`:
  fiber-product characterization and commutative prime/maximal ideal transfer.
- `PaperLib.TrivSqZeroExt.map_amalgamatedRingEquiv_comap_fstHom`,
  `PaperLib.TrivSqZeroExt.comap_amalgamatedRingEquiv_amalgamatedFst`: transport of `I ⊕ M` across
  `PaperLib.TrivSqZeroExt.amalgamatedRingEquiv`.
- `PaperLib.RingHom.isReduced_amalgamatedSubring_iff`,
  `PaperLib.Ideal.isReduced_amalgamatedDuplication_iff`: reducedness criteria for amalgamated
  algebras and amalgamated duplications.
- `PaperLib.Ideal.nontrivial_intTwoSpan_amalgamatedDuplication`,
  `PaperLib.Ideal.isReduced_intTwoSpan_amalgamatedDuplication`,
  `PaperLib.Ideal.not_isDomain_intTwoSpan_amalgamatedDuplication`: concrete reduced non-domain
  witness on $\mathbb{Z} \bowtie 2\mathbb{Z}$.

## References

- Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009, pp. 155–172,
  DOI `10.1515/9783110213188.155`.
- Jung Wook Lim and Dong Yeol Oh, *S-Noetherian properties on amalgamated algebras along an ideal*,
  Journal of Pure and Applied Algebra (2013), DOI `10.1016/j.jpaa.2013.11.003`.
* Mohammad Hamoda, Mohammed Issoual, *On weakly $(m,n)-$closed $\delta-$primary ideals of
  commutative rings*, arXiv:2212.01916 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Ideal

section LiftedIdeals

variable {A B : Type*} [Ring A] [Ring B]

/-- The lifted ideal $I \bowtie^f J$ in `PaperLib.RingHom.amalgamatedSubring f J` obtained by
pulling back an ideal `I : Ideal A` along `PaperLib.RingHom.amalgamatedFst f J`. -/
@[expose] def amalgamatedFst (I : _root_.Ideal A) (f : A →+* B) (J : _root_.Ideal B)
    [J.IsTwoSided] :
    _root_.Ideal (PaperLib.RingHom.amalgamatedSubring f J) :=
  I.comap (PaperLib.RingHom.amalgamatedFst f J)

/-- Definitional unfolding of `PaperLib.Ideal.amalgamatedFst`. -/
theorem amalgamatedFst_def (I : _root_.Ideal A) (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided] :
    amalgamatedFst I f J = I.comap (PaperLib.RingHom.amalgamatedFst f J) :=
  rfl

/-- An element `x : PaperLib.RingHom.amalgamatedSubring f J` belongs to `amalgamatedFst I f J` if
and only if its first coordinate `(x : A × B).1` belongs to `I`. -/
@[simp, grind =]
theorem mem_amalgamatedFst_iff {I : _root_.Ideal A} {f : A →+* B} {J : _root_.Ideal B}
    [J.IsTwoSided] {x : PaperLib.RingHom.amalgamatedSubring f J} :
    x ∈ amalgamatedFst I f J ↔ (x : A × B).1 ∈ I :=
  Iff.rfl

/-- Explicit element characterization of `amalgamatedFst I f J`: `x` lies in `amalgamatedFst I f J`
if and only if `(x : A × B) = (a, f a + j)` for some `a ∈ I` and `j ∈ J`. -/
theorem mem_amalgamatedFst_iff_exists {I : _root_.Ideal A} {f : A →+* B} {J : _root_.Ideal B}
    [J.IsTwoSided] {x : PaperLib.RingHom.amalgamatedSubring f J} :
    x ∈ amalgamatedFst I f J ↔ ∃ a ∈ I, ∃ j ∈ J, (x : A × B) = (a, f a + j) := by
  constructor
  · intro hx
    refine ⟨(x : A × B).1, hx, (x : A × B).2 - f (x : A × B).1, x.property, ?_⟩
    exact Prod.ext rfl (add_sub_cancel (f (x : A × B).1) (x : A × B).2).symm
  · rintro ⟨a, ha, j, _, h⟩
    rw [mem_amalgamatedFst_iff, h]
    exact ha

/-- The lifted ideal `amalgamatedFst I f J` equals `⊤` if and only if `I = ⊤`. -/
@[simp]
theorem amalgamatedFst_eq_top_iff {I : _root_.Ideal A} {f : A →+* B} {J : _root_.Ideal B}
    [J.IsTwoSided] :
    amalgamatedFst I f J = ⊤ ↔ I = ⊤ :=
  _root_.Ideal.comap_eq_top_iff (f := PaperLib.RingHom.amalgamatedFst f J)

/-- Pushing forward `amalgamatedFst I f J` along `PaperLib.RingHom.amalgamatedFst f J` recovers
`I`. -/
@[simp]
theorem map_amalgamatedFst_amalgamatedFst (I : _root_.Ideal A) (f : A →+* B) (J : _root_.Ideal B)
    [J.IsTwoSided] :
    (amalgamatedFst I f J).map (PaperLib.RingHom.amalgamatedFst f J) = I :=
  _root_.Ideal.map_comap_of_surjective (PaperLib.RingHom.amalgamatedFst f J)
    (PaperLib.RingHom.amalgamatedFst_surjective f J) I

/-- `PaperLib.Ideal.amalgamatedFst` is monotone in `I`. -/
@[gcongr, mono]
theorem amalgamatedFst_mono {I₁ I₂ : _root_.Ideal A} (h : I₁ ≤ I₂) (f : A →+* B)
    (J : _root_.Ideal B) [J.IsTwoSided] :
    amalgamatedFst I₁ f J ≤ amalgamatedFst I₂ f J :=
  _root_.Ideal.comap_mono h

/-- Inclusion of `amalgamatedFst` preserves and reflects ideal inclusion in `A`. -/
@[simp, grind =]
theorem amalgamatedFst_le_iff {I₁ I₂ : _root_.Ideal A} (f : A →+* B) (J : _root_.Ideal B)
    [J.IsTwoSided] :
    amalgamatedFst I₁ f J ≤ amalgamatedFst I₂ f J ↔ I₁ ≤ I₂ :=
  ⟨fun h a ha ↦ h (show PaperLib.RingHom.amalgamatedDiag f J a ∈ amalgamatedFst I₁ f J from ha),
    fun h ↦ amalgamatedFst_mono h f J⟩

/-- `PaperLib.Ideal.amalgamatedFst` commutes with binary infima. -/
theorem amalgamatedFst_inf (I₁ I₂ : _root_.Ideal A) (f : A →+* B) (J : _root_.Ideal B)
    [J.IsTwoSided] :
    amalgamatedFst (I₁ ⊓ I₂) f J = amalgamatedFst I₁ f J ⊓ amalgamatedFst I₂ f J :=
  rfl

/-- `PaperLib.Ideal.amalgamatedFst` commutes with arbitrary indexed infima. -/
theorem amalgamatedFst_iInf {ι : Sort*} (I : ι → _root_.Ideal A) (f : A →+* B)
    (J : _root_.Ideal B) [J.IsTwoSided] :
    amalgamatedFst (⨅ i, I i) f J = ⨅ i, amalgamatedFst (I i) f J := by
  ext x
  simp

/-- `amalgamatedFst I f J` is a two-sided ideal whenever `I` is two-sided. -/
instance instIsTwoSidedAmalgamatedFst (I : _root_.Ideal A) [I.IsTwoSided] (f : A →+* B)
    (J : _root_.Ideal B) [J.IsTwoSided] : (amalgamatedFst I f J).IsTwoSided :=
  inferInstanceAs (I.comap (PaperLib.RingHom.amalgamatedFst f J)).IsTwoSided

/-- The codomain-lifted ideal $\overline{K}^f$ in `PaperLib.RingHom.amalgamatedSubring f J`
obtained by pulling back an ideal `K : Ideal (PaperLib.RingHom.amalgamatedCodomain f J)` along
`PaperLib.RingHom.amalgamatedSnd f J`. -/
@[expose] def amalgamatedSnd (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided]
    (K : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)) :
    _root_.Ideal (PaperLib.RingHom.amalgamatedSubring f J) :=
  K.comap (PaperLib.RingHom.amalgamatedSnd f J)

/-- Definitional unfolding of `PaperLib.Ideal.amalgamatedSnd`. -/
theorem amalgamatedSnd_def (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided]
    (K : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)) :
    amalgamatedSnd f J K = K.comap (PaperLib.RingHom.amalgamatedSnd f J) :=
  rfl

/-- An element `x : PaperLib.RingHom.amalgamatedSubring f J` belongs to `amalgamatedSnd f J K` if
and only if `PaperLib.RingHom.amalgamatedSnd f J x ∈ K`. -/
@[simp, grind =]
theorem mem_amalgamatedSnd_iff {f : A →+* B} {J : _root_.Ideal B} [J.IsTwoSided]
    {K : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)}
    {x : PaperLib.RingHom.amalgamatedSubring f J} :
    x ∈ amalgamatedSnd f J K ↔ PaperLib.RingHom.amalgamatedSnd f J x ∈ K :=
  Iff.rfl

/-- The codomain-lifted ideal `amalgamatedSnd f J K` equals `⊤` if and only if `K = ⊤`. -/
@[simp]
theorem amalgamatedSnd_eq_top_iff {f : A →+* B} {J : _root_.Ideal B} [J.IsTwoSided]
    {K : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)} :
    amalgamatedSnd f J K = ⊤ ↔ K = ⊤ :=
  _root_.Ideal.comap_eq_top_iff (f := PaperLib.RingHom.amalgamatedSnd f J)

/-- Pushing forward `amalgamatedSnd f J K` along `PaperLib.RingHom.amalgamatedSnd f J` recovers
`K`. -/
@[simp]
theorem map_amalgamatedSnd_amalgamatedSnd (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided]
    (K : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)) :
    (amalgamatedSnd f J K).map (PaperLib.RingHom.amalgamatedSnd f J) = K :=
  _root_.Ideal.map_comap_of_surjective (PaperLib.RingHom.amalgamatedSnd f J)
    (PaperLib.RingHom.amalgamatedSnd_surjective f J) K

/-- `PaperLib.Ideal.amalgamatedSnd f J` is monotone in `K`. -/
@[gcongr, mono]
theorem amalgamatedSnd_mono (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided]
    {K₁ K₂ : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)} (h : K₁ ≤ K₂) :
    amalgamatedSnd f J K₁ ≤ amalgamatedSnd f J K₂ :=
  _root_.Ideal.comap_mono h

/-- `amalgamatedSnd f J K` is a two-sided ideal whenever `K` is two-sided. -/
instance instIsTwoSidedAmalgamatedSnd (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided]
    (K : _root_.Ideal (PaperLib.RingHom.amalgamatedCodomain f J)) [K.IsTwoSided] :
    (amalgamatedSnd f J K).IsTwoSided :=
  inferInstanceAs (K.comap (PaperLib.RingHom.amalgamatedSnd f J)).IsTwoSided

end LiftedIdeals

end Ideal

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section AmalgamatedIdealTransport

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsCentralScalar A M]

/-- Pulling back the lifted ideal `PaperLib.Ideal.amalgamatedFst I (inlHom A M) (kerIdeal A M)`
along `PaperLib.TrivSqZeroExt.amalgamatedRingEquiv A M` yields the split ideal
`I.comap (TrivSqZeroExt.fstHom A A M : TrivSqZeroExt A M →+* A)` ($I \oplus M$). -/
@[simp]
theorem comap_amalgamatedRingEquiv_amalgamatedFst (I : _root_.Ideal A) :
    (PaperLib.Ideal.amalgamatedFst I (inlHom A M) (kerIdeal A M)).comap
        (amalgamatedRingEquiv A M :
          _root_.TrivSqZeroExt A M →+*
            PaperLib.RingHom.amalgamatedSubring (inlHom A M) (kerIdeal A M)) =
      I.comap (fstHom A A M : _root_.TrivSqZeroExt A M →+* A) := by
  ext x
  rfl

/-- Transporting the split ideal `I.comap (TrivSqZeroExt.fstHom A A M : TrivSqZeroExt A M →+* A)`
($I \oplus M$) forward across `PaperLib.TrivSqZeroExt.amalgamatedRingEquiv A M` yields
`PaperLib.Ideal.amalgamatedFst I (inlHom A M) (kerIdeal A M)`. -/
@[simp]
theorem map_amalgamatedRingEquiv_comap_fstHom (I : _root_.Ideal A) :
    (I.comap (fstHom A A M : _root_.TrivSqZeroExt A M →+* A)).map
        (amalgamatedRingEquiv A M :
          _root_.TrivSqZeroExt A M →+*
            PaperLib.RingHom.amalgamatedSubring (inlHom A M) (kerIdeal A M)) =
      PaperLib.Ideal.amalgamatedFst I (inlHom A M) (kerIdeal A M) := by
  rw [← comap_amalgamatedRingEquiv_amalgamatedFst]
  exact _root_.Ideal.map_comap_of_surjective _ (amalgamatedRingEquiv A M).surjective _

end AmalgamatedIdealTransport

end TrivSqZeroExt

namespace RingHom

section QuotientEquivs

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided]

/-- Canonical ring isomorphism
`(amalgamatedSubring f J ⧸ PaperLib.Ideal.amalgamatedFst (⊥ : Ideal A) f J) ≃+* A` induced by the
first projection `amalgamatedFst f J` and its diagonal section `amalgamatedDiag f J`. -/
@[expose] def quotientAmalgamatedFstBotRingEquiv :
    (amalgamatedSubring f J ⧸ PaperLib.Ideal.amalgamatedFst (⊥ : _root_.Ideal A) f J) ≃+* A :=
  (_root_.Ideal.quotEquivOfEq
      (show PaperLib.Ideal.amalgamatedFst (⊥ : _root_.Ideal A) f J =
          _root_.RingHom.ker (amalgamatedFst f J) from rfl)).trans
    ((amalgamatedFst f J).quotientKerEquivOfRightInverse (amalgamatedFst_rightInverse f J))

/-- Definitional unfolding of `PaperLib.RingHom.quotientAmalgamatedFstBotRingEquiv`. -/
theorem quotientAmalgamatedFstBotRingEquiv_def :
    quotientAmalgamatedFstBotRingEquiv f J =
      (_root_.Ideal.quotEquivOfEq
          (show PaperLib.Ideal.amalgamatedFst (⊥ : _root_.Ideal A) f J =
              _root_.RingHom.ker (amalgamatedFst f J) from rfl)).trans
        ((amalgamatedFst f J).quotientKerEquivOfRightInverse
          (amalgamatedFst_rightInverse f J)) :=
  rfl

/-- Evaluating `quotientAmalgamatedFstBotRingEquiv f J` on the residue class of `x` yields
`(x : A × B).1`. -/
@[simp, grind =]
theorem quotientAmalgamatedFstBotRingEquiv_mk (x : amalgamatedSubring f J) :
    quotientAmalgamatedFstBotRingEquiv f J
        (_root_.Ideal.Quotient.mk (PaperLib.Ideal.amalgamatedFst (⊥ : _root_.Ideal A) f J) x) =
      (x : A × B).1 :=
  rfl

/-- The inverse of `quotientAmalgamatedFstBotRingEquiv f J` sends `a : A` to the residue class of
`amalgamatedDiag f J a`. -/
@[simp, grind =]
theorem quotientAmalgamatedFstBotRingEquiv_symm_apply (a : A) :
    (quotientAmalgamatedFstBotRingEquiv f J).symm a =
      _root_.Ideal.Quotient.mk (PaperLib.Ideal.amalgamatedFst (⊥ : _root_.Ideal A) f J)
        (amalgamatedDiag f J a) :=
  rfl

/-- Canonical ring isomorphism
`(amalgamatedSubring f J ⧸ PaperLib.Ideal.amalgamatedSnd f J ⊥) ≃+* amalgamatedCodomain f J`
induced by the surjective second projection `amalgamatedSnd f J`. -/
@[expose] noncomputable def quotientAmalgamatedSndBotRingEquiv :
    (amalgamatedSubring f J ⧸
        PaperLib.Ideal.amalgamatedSnd f J (⊥ : _root_.Ideal (amalgamatedCodomain f J))) ≃+*
      amalgamatedCodomain f J :=
  (_root_.Ideal.quotEquivOfEq
      (show PaperLib.Ideal.amalgamatedSnd f J (⊥ : _root_.Ideal (amalgamatedCodomain f J)) =
          _root_.RingHom.ker (amalgamatedSnd f J) from rfl)).trans
    ((amalgamatedSnd f J).quotientKerEquivOfSurjective (amalgamatedSnd_surjective f J))

/-- Definitional unfolding of `PaperLib.RingHom.quotientAmalgamatedSndBotRingEquiv`. -/
theorem quotientAmalgamatedSndBotRingEquiv_def :
    quotientAmalgamatedSndBotRingEquiv f J =
      (_root_.Ideal.quotEquivOfEq
          (show PaperLib.Ideal.amalgamatedSnd f J (⊥ : _root_.Ideal (amalgamatedCodomain f J)) =
              _root_.RingHom.ker (amalgamatedSnd f J) from rfl)).trans
        ((amalgamatedSnd f J).quotientKerEquivOfSurjective (amalgamatedSnd_surjective f J)) :=
  rfl

/-- Evaluating `quotientAmalgamatedSndBotRingEquiv f J` on the residue class of `x` yields
`amalgamatedSnd f J x`. -/
@[simp, grind =]
theorem quotientAmalgamatedSndBotRingEquiv_mk (x : amalgamatedSubring f J) :
    quotientAmalgamatedSndBotRingEquiv f J
        (_root_.Ideal.Quotient.mk
          (PaperLib.Ideal.amalgamatedSnd f J (⊥ : _root_.Ideal (amalgamatedCodomain f J))) x) =
      amalgamatedSnd f J x :=
  rfl

/-- The inverse of `quotientAmalgamatedSndBotRingEquiv f J` sends `amalgamatedSnd f J x` to the
residue class of `x`. -/
@[simp, grind =]
theorem quotientAmalgamatedSndBotRingEquiv_symm_apply (x : amalgamatedSubring f J) :
    (quotientAmalgamatedSndBotRingEquiv f J).symm (amalgamatedSnd f J x) =
      _root_.Ideal.Quotient.mk
        (PaperLib.Ideal.amalgamatedSnd f J (⊥ : _root_.Ideal (amalgamatedCodomain f J))) x := by
  simp only [quotientAmalgamatedSndBotRingEquiv, RingEquiv.symm_trans_apply,
    _root_.RingHom.quotientKerEquivOfSurjective_symm_apply]
  rfl

end QuotientEquivs

section CommQuotientAndPullback

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (J : _root_.Ideal B)

/-- As subrings of `A × B`, `amalgamatedSubring f J` equals the pullback of
`(_root_.Ideal.Quotient.mk J).comp f` and `_root_.Ideal.Quotient.mk J`. -/
theorem amalgamatedSubring_eq_pullback :
    amalgamatedSubring f J =
      ((_root_.Ideal.Quotient.mk J).comp f).pullback (_root_.Ideal.Quotient.mk J) := by
  ext p
  rw [mem_amalgamatedSubring_iff_sub, _root_.RingHom.mem_eqLocus]
  simp only [_root_.RingHom.comp_apply, _root_.RingHom.coe_fst, _root_.RingHom.coe_snd]
  rw [eq_comm, _root_.Ideal.Quotient.eq]

/-- Canonical ring isomorphism identifying `amalgamatedSubring f J` with the fiber product
`((_root_.Ideal.Quotient.mk J).comp f).pullback (_root_.Ideal.Quotient.mk J)`. -/
@[expose] def amalgamatedSubringPullbackEquiv :
    amalgamatedSubring f J ≃+*
      ((_root_.Ideal.Quotient.mk J).comp f).pullback (_root_.Ideal.Quotient.mk J) :=
  RingEquiv.subringCongr (amalgamatedSubring_eq_pullback f J)

/-- Applying `amalgamatedSubringPullbackEquiv` preserves underlying pairs in `A × B`. -/
@[simp, grind =]
theorem coe_amalgamatedSubringPullbackEquiv_apply (x : amalgamatedSubring f J) :
    ((amalgamatedSubringPullbackEquiv f J x : _) : A × B) = x.val :=
  rfl

/-- Applying `(amalgamatedSubringPullbackEquiv f J).symm` preserves underlying pairs in
`A × B`. -/
@[simp, grind =]
theorem coe_amalgamatedSubringPullbackEquiv_symm_apply
    (y : ((_root_.Ideal.Quotient.mk J).comp f).pullback (_root_.Ideal.Quotient.mk J)) :
    (((amalgamatedSubringPullbackEquiv f J).symm y : amalgamatedSubring f J) : A × B) = y.val :=
  rfl

/-- Canonical quotient ring isomorphism
`(amalgamatedSubring f J ⧸ PaperLib.Ideal.amalgamatedFst I f J) ≃+* (A ⧸ I)`. -/
@[expose] def quotientAmalgamatedFstRingEquiv (I : _root_.Ideal A) :
    (amalgamatedSubring f J ⧸ PaperLib.Ideal.amalgamatedFst I f J) ≃+* (A ⧸ I) where
  toFun := _root_.Ideal.Quotient.lift (PaperLib.Ideal.amalgamatedFst I f J)
    ((_root_.Ideal.Quotient.mk I).comp (amalgamatedFst f J)) fun _ hx ↦
      _root_.Ideal.Quotient.eq_zero_iff_mem.mpr hx
  invFun := _root_.Ideal.Quotient.lift I
    ((_root_.Ideal.Quotient.mk (PaperLib.Ideal.amalgamatedFst I f J)).comp
      (amalgamatedDiag f J)) fun _ ha ↦
      _root_.Ideal.Quotient.eq_zero_iff_mem.mpr ha
  left_inv x := Quotient.inductionOn x fun y ↦ by
    change _root_.Ideal.Quotient.mk (PaperLib.Ideal.amalgamatedFst I f J)
        (amalgamatedDiag f J y.val.1) =
      _root_.Ideal.Quotient.mk (PaperLib.Ideal.amalgamatedFst I f J) y
    rw [_root_.Ideal.Quotient.eq]
    change (amalgamatedDiag f J y.val.1 - y).val.1 ∈ I
    simp
  right_inv y := Quotient.inductionOn y fun _ ↦ rfl
  map_mul' := map_mul _
  map_add' := map_add _

/-- Evaluating `quotientAmalgamatedFstRingEquiv f J I` on the residue class of `x` applies
`amalgamatedFst f J`. -/
@[simp, grind =]
theorem quotientAmalgamatedFstRingEquiv_mk (I : _root_.Ideal A) (x : amalgamatedSubring f J) :
    quotientAmalgamatedFstRingEquiv f J I
        (_root_.Ideal.Quotient.mk (PaperLib.Ideal.amalgamatedFst I f J) x) =
      _root_.Ideal.Quotient.mk I (x : A × B).1 :=
  rfl

/-- Evaluating `(quotientAmalgamatedFstRingEquiv f J I).symm` on `_root_.Ideal.Quotient.mk I a`
yields the residue class of `amalgamatedDiag f J a`. -/
@[simp, grind =]
theorem quotientAmalgamatedFstRingEquiv_symm_mk (I : _root_.Ideal A) (a : A) :
    (quotientAmalgamatedFstRingEquiv f J I).symm (_root_.Ideal.Quotient.mk I a) =
      _root_.Ideal.Quotient.mk (PaperLib.Ideal.amalgamatedFst I f J) (amalgamatedDiag f J a) :=
  rfl

/-- `PaperLib.Ideal.amalgamatedFst I f J` is prime in `amalgamatedSubring f J` if and only if
`I` is prime in `A`. -/
@[grind =]
theorem isPrime_amalgamatedFst_iff (I : _root_.Ideal A) :
    (PaperLib.Ideal.amalgamatedFst I f J).IsPrime ↔ I.IsPrime := by
  rw [← _root_.Ideal.Quotient.isDomain_iff_prime, ← _root_.Ideal.Quotient.isDomain_iff_prime]
  exact (quotientAmalgamatedFstRingEquiv f J I).toMulEquiv.isDomain_iff

/-- `PaperLib.Ideal.amalgamatedFst I f J` is maximal in `amalgamatedSubring f J` if and only if
`I` is maximal in `A`. -/
@[grind =]
theorem isMaximal_amalgamatedFst_iff (I : _root_.Ideal A) :
    (PaperLib.Ideal.amalgamatedFst I f J).IsMaximal ↔ I.IsMaximal := by
  constructor
  · intro h
    have hmap :
        (PaperLib.Ideal.amalgamatedFst I f J).map (amalgamatedFst f J) = I :=
      PaperLib.Ideal.map_amalgamatedFst_amalgamatedFst I f J
    rw [← hmap]
    rcases _root_.Ideal.map_eq_top_or_isMaximal_of_surjective (amalgamatedFst f J)
      (amalgamatedFst_surjective f J) h with htop | hmax
    · rw [hmap] at htop
      exfalso
      exact h.ne_top (PaperLib.Ideal.amalgamatedFst_eq_top_iff.mpr htop)
    · exact hmax
  · intro _
    exact _root_.Ideal.comap_isMaximal_of_surjective (amalgamatedFst f J)
      (amalgamatedFst_surjective f J)

end CommQuotientAndPullback

section Reducedness

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (J : _root_.Ideal B) [J.IsTwoSided]

/-- The amalgamated algebra `amalgamatedSubring f J` is reduced if and only if `A` is reduced and
`J` contains no nonzero nilpotent elements. -/
theorem isReduced_amalgamatedSubring_iff :
    IsReduced (amalgamatedSubring f J) ↔ IsReduced A ∧ ∀ j ∈ J, IsNilpotent j → j = 0 := by
  constructor
  · intro hred
    refine ⟨isReduced_of_injective (amalgamatedDiag f J) (amalgamatedDiag_injective f J), ?_⟩
    intro j hj ⟨m, hm⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [pow_zero] at hm
      have h0 : (1 : B) = 0 := hm
      rw [← mul_one j, h0, mul_zero]
    · have hpow : (mkAmalgamated f J 0 hj) ^ m = 0 := by
        rw [mkAmalgamated_pow]
        ext <;> simp [zero_pow hm0, hm]
      have hx0 : mkAmalgamated f J 0 hj = 0 := hred.eq_zero _ ⟨m, hpow⟩
      exact ((mkAmalgamated_eq_zero_iff f J 0 hj).mp hx0).2
  · rintro ⟨hA, hJ⟩
    refine ⟨fun x ⟨m, hm⟩ ↦ ?_⟩
    rcases eq_or_ne m 0 with rfl | _
    · rw [pow_zero] at hm
      have hsub : Subsingleton (amalgamatedSubring f J) := subsingleton_of_zero_eq_one hm.symm
      exact Subsingleton.elim x 0
    · obtain ⟨a, j, hj, rfl⟩ := exists_mkAmalgamated_eq f J x
      have ha_pow : a ^ m = 0 := by
        simpa using congrArg (amalgamatedFst f J) hm
      have ha0 : a = 0 := hA.eq_zero a ⟨m, ha_pow⟩
      subst ha0
      have hj_pow : j ^ m = 0 := by
        have hsnd := congrArg (fun z : amalgamatedSubring f J ↦ (z : A × B).2) hm
        simpa [mkAmalgamated_pow] using hsnd
      have hj0 : j = 0 := hJ j hj ⟨m, hj_pow⟩
      subst hj0
      exact mkAmalgamated_zero f J

end Reducedness

end RingHom

namespace Ideal

section DuplicationReducedness

variable {A : Type*} [Ring A] (I : _root_.Ideal A) [I.IsTwoSided]

/-- The amalgamated duplication `amalgamatedDuplication I` ($A \bowtie I$) is reduced if and only
if `A` is reduced. -/
theorem isReduced_amalgamatedDuplication_iff :
    IsReduced (amalgamatedDuplication I) ↔ IsReduced A := by
  rw [amalgamatedDuplication_def, PaperLib.RingHom.isReduced_amalgamatedSubring_iff]
  exact ⟨fun h ↦ h.1, fun _ ↦ ⟨inferInstance, fun _ _ hj ↦ hj.eq_zero⟩⟩

end DuplicationReducedness

section Witness

/-- The principal ideal `2ℤ = Ideal.span {(2 : ℤ)}` in `ℤ`. -/
@[expose] def intTwoSpan : _root_.Ideal ℤ :=
  _root_.Ideal.span {(2 : ℤ)}

/-- Definitional unfolding of `PaperLib.Ideal.intTwoSpan`. -/
theorem intTwoSpan_def : intTwoSpan = _root_.Ideal.span {(2 : ℤ)} :=
  rfl

/-- `2` belongs to `PaperLib.Ideal.intTwoSpan`. -/
theorem two_mem_intTwoSpan : (2 : ℤ) ∈ intTwoSpan :=
  _root_.Ideal.subset_span rfl

/-- `-2` belongs to `PaperLib.Ideal.intTwoSpan`. -/
theorem neg_two_mem_intTwoSpan : (-2 : ℤ) ∈ intTwoSpan :=
  Submodule.neg_mem intTwoSpan two_mem_intTwoSpan

/-- The amalgamated duplication `ℤ ⋈ 2ℤ` (`amalgamatedDuplication intTwoSpan`) is nontrivial. -/
theorem nontrivial_intTwoSpan_amalgamatedDuplication :
    Nontrivial (amalgamatedDuplication intTwoSpan) :=
  inferInstance

/-- The amalgamated duplication `ℤ ⋈ 2ℤ` (`amalgamatedDuplication intTwoSpan`) is reduced. -/
theorem isReduced_intTwoSpan_amalgamatedDuplication :
    IsReduced (amalgamatedDuplication intTwoSpan) :=
  (isReduced_amalgamatedDuplication_iff intTwoSpan).mpr inferInstance

/-- The element `(0, 2)` in `ℤ ⋈ 2ℤ`. -/
@[expose] def intTwoSpanZeroTwo : amalgamatedDuplication intTwoSpan :=
  PaperLib.RingHom.mkAmalgamated (_root_.RingHom.id ℤ) intTwoSpan 0 two_mem_intTwoSpan

/-- The element `(2, 0)` in `ℤ ⋈ 2ℤ`. -/
@[expose] def intTwoSpanTwoZero : amalgamatedDuplication intTwoSpan :=
  PaperLib.RingHom.mkAmalgamated (_root_.RingHom.id ℤ) intTwoSpan 2 neg_two_mem_intTwoSpan

/-- Coercing `intTwoSpanZeroTwo` to `ℤ × ℤ` yields `(0, 2)`. -/
@[simp, grind =]
theorem coe_intTwoSpanZeroTwo : (intTwoSpanZeroTwo : ℤ × ℤ) = (0, 2) := by
  simp [intTwoSpanZeroTwo]

/-- Coercing `intTwoSpanTwoZero` to `ℤ × ℤ` yields `(2, 0)`. -/
@[simp, grind =]
theorem coe_intTwoSpanTwoZero : (intTwoSpanTwoZero : ℤ × ℤ) = (2, 0) := by
  simp [intTwoSpanTwoZero]

/-- `(0, 2)` is nonzero in `ℤ ⋈ 2ℤ`. -/
theorem intTwoSpanZeroTwo_ne_zero : intTwoSpanZeroTwo ≠ 0 := by
  intro h
  have hsnd := congrArg (fun x : amalgamatedDuplication intTwoSpan ↦ (x : ℤ × ℤ).2) h
  simp at hsnd

/-- `(2, 0)` is nonzero in `ℤ ⋈ 2ℤ`. -/
theorem intTwoSpanTwoZero_ne_zero : intTwoSpanTwoZero ≠ 0 := by
  intro h
  have hfst := congrArg (fun x : amalgamatedDuplication intTwoSpan ↦ (x : ℤ × ℤ).1) h
  simp at hfst

/-- The product of `(0, 2)` and `(2, 0)` in `ℤ ⋈ 2ℤ` is `(0, 0)`. -/
@[simp]
theorem intTwoSpanZeroTwo_mul_twoZero : intTwoSpanZeroTwo * intTwoSpanTwoZero = 0 := by
  ext <;> simp

/-- Concrete witness: the reduced nontrivial ring `ℤ ⋈ 2ℤ` is not an integral domain. -/
theorem not_isDomain_intTwoSpan_amalgamatedDuplication :
    ¬ IsDomain (amalgamatedDuplication intTwoSpan) := by
  intro _
  rcases mul_eq_zero.mp intTwoSpanZeroTwo_mul_twoZero with h | h
  · exact intTwoSpanZeroTwo_ne_zero h
  · exact intTwoSpanTwoZero_ne_zero h

end Witness

end Ideal

end PaperLib
