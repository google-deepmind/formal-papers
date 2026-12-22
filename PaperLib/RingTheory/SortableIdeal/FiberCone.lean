module

public import PaperLib.RingTheory.ReesAlgebra.FiberCone
public import PaperLib.RingTheory.SortableIdeal.Equigenerated
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.ReesAlgebra.BaseChange

/-!
# Graded Fiber Cones and Toric Presentations of Equigenerated Monomial Ideals

Defines the graded fiber cone `MvPolynomial.gradedFiberCone I` (at the homogeneous maximal ideal
`RingHom.ker MvPolynomial.constantCoeff`) and graded analytic spread
`MvPolynomial.gradedAnalyticSpread I` for an ideal `I` of `MvPolynomial σ K` over a field `K`.
Establishes finite-type generation and finite Krull dimension over `[Finite σ]`, extreme values at
`⊥` and `⊤`, compatibility with localization (`MvPolynomial.analyticSpread_localization_atPrime`),
and canonical `K`-algebra presentations onto the monomial subalgebra `K[x^α | α ∈ minExp(I)]`
(`MvPolynomial.gradedFiberConeAlgEquivAdjoin`) and the toric quotient
(`MvPolynomial.gradedFiberConeAlgEquivQuotientToricIdeal`).

## Main declarations

- `MvPolynomial.gradedFiberCone`, `MvPolynomial.gradedFiberCone.equivFiberCone`,
  `MvPolynomial.gradedFiberCone.mk`, `MvPolynomial.gradedFiberCone.mk_surjective`: graded fiber cone
  at the homogeneous maximal ideal and quotient projection from `reesAlgebra I`.
- `MvPolynomial.gradedAnalyticSpread`, `MvPolynomial.coe_gradedAnalyticSpread`,
  `MvPolynomial.gradedAnalyticSpread_bot`, `MvPolynomial.gradedAnalyticSpread_top`,
  `MvPolynomial.isMaximal_ker_constantCoeff`, `MvPolynomial.analyticSpread_localization_atPrime`:
  graded analytic spread and localization compatibility.
- `MvPolynomial.gradedFiberConeAlgEquivAdjoin`,
  `MvPolynomial.gradedFiberConeAlgEquivAdjoin_mk`, `MvPolynomial.evalMonomialFinsetAlgHom`,
  `MvPolynomial.gradedFiberConeAlgEquivQuotientToricIdeal`: monomial subalgebra and toric
  presentations of `gradedFiberCone I` for equigenerated monomial ideals of degree `1 ≤ d`.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial
open Finsupp
open scoped TensorProduct

/-! ### 1. Graded fiber cone and graded analytic spread -/

section GradedFiberCone

/-- Canonical `K`-algebra homomorphism `MvPolynomial σ K →ₐ[K] K` given by constant term. -/
private def constantCoeffAlgHom (σ K : Type*) [CommSemiring K] : MvPolynomial σ K →ₐ[K] K where
  toRingHom := MvPolynomial.constantCoeff; commutes' := MvPolynomial.constantCoeff_C σ

private lemma constantCoeffAlgHom_surjective (σ K : Type*) [CommSemiring K] : Function.Surjective
    (constantCoeffAlgHom σ K) := fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C σ c⟩

/-- Canonical `K`-algebra equivalence `K ≃ₐ[K] (MvPolynomial σ K ⧸ RingHom.ker constantCoeff)`. -/
@[no_expose] noncomputable def fieldEquivQuotientKerConstantCoeff (σ K : Type*) [Field K] :
    K ≃ₐ[K] (MvPolynomial σ K ⧸
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)) :=
  (Ideal.quotientKerAlgEquivOfSurjective (constantCoeffAlgHom_surjective σ K)).symm

variable {σ K : Type*} [Field K]

/-- The graded fiber cone `reesAlgebra.FiberCone I (RingHom.ker MvPolynomial.constantCoeff)` of an
ideal `I` in `MvPolynomial σ K` at the homogeneous maximal ideal. -/
def gradedFiberCone (I : Ideal (MvPolynomial σ K)) : Type _ :=
  reesAlgebra.FiberCone I (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))

/-- Canonical commutative ring structure on `gradedFiberCone I`. -/
noncomputable instance instCommRingGradedFiberCone (I : Ideal (MvPolynomial σ K)) :
    CommRing (gradedFiberCone I) :=
  reesAlgebra.instCommRingFiberCone I
    (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))

/-- Canonical `Inhabited` instance on `gradedFiberCone I`. -/
noncomputable instance instInhabitedGradedFiberCone (I : Ideal (MvPolynomial σ K)) :
    Inhabited (gradedFiberCone I) := ⟨0⟩

/-- Canonical ring equivalence between `gradedFiberCone I` and
`reesAlgebra.FiberCone I (RingHom.ker MvPolynomial.constantCoeff)`. -/
noncomputable def gradedFiberCone.equivFiberCone (I : Ideal (MvPolynomial σ K)) :
    gradedFiberCone I ≃+*
      reesAlgebra.FiberCone I
        (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)) :=
  RingEquiv.refl _

/-- Canonical `(MvPolynomial σ K ⧸ RingHom.ker MvPolynomial.constantCoeff)`-algebra structure on
`gradedFiberCone I`. -/
noncomputable instance instAlgebraQuotientGradedFiberCone (I : Ideal (MvPolynomial σ K)) :
    Algebra (MvPolynomial σ K ⧸
        RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
      (gradedFiberCone I) :=
  reesAlgebra.instAlgebraQuotientFiberCone I
    (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))

/-- Canonical `K`-algebra structure on `gradedFiberCone I`, pulled back along
`fieldEquivQuotientKerConstantCoeff σ K`. -/
noncomputable instance instAlgebraGradedFiberCone (I : Ideal (MvPolynomial σ K)) :
    Algebra K (gradedFiberCone I) :=
  ((algebraMap (MvPolynomial σ K ⧸
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)) (gradedFiberCone I)).comp
    (fieldEquivQuotientKerConstantCoeff σ K).toRingHom).toAlgebra

lemma algebraMap_gradedFiberCone_eq (I : Ideal (MvPolynomial σ K)) (c : K) :
    algebraMap K (gradedFiberCone I) c = (gradedFiberCone.equivFiberCone I).symm
      (reesAlgebra.FiberCone.mk I
        (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
        (algebraMap (MvPolynomial σ K) (reesAlgebra I) (MvPolynomial.C c))) := by
  change algebraMap (MvPolynomial σ K ⧸
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)) (gradedFiberCone I)
      (fieldEquivQuotientKerConstantCoeff σ K c) = _
  have h1 : fieldEquivQuotientKerConstantCoeff σ K c = Ideal.Quotient.mk _ (MvPolynomial.C c) := by
    apply (fieldEquivQuotientKerConstantCoeff σ K).symm.injective; rw [AlgEquiv.symm_apply_apply]
    change c = (Ideal.quotientKerAlgEquivOfSurjective (constantCoeffAlgHom_surjective σ K))
      (Ideal.Quotient.mk _ (MvPolynomial.C c))
    rw [Ideal.quotientKerAlgEquivOfSurjective_mk]; simp [constantCoeffAlgHom]
  rw [h1]
  change reesAlgebra.FiberCone.mk I _ (algebraMap (MvPolynomial σ K) (reesAlgebra I) (C c)) = _
  rfl

/-- The canonical surjective `K`-algebra quotient map `reesAlgebra I →ₐ[K] gradedFiberCone I`. -/
noncomputable def gradedFiberCone.mk (I : Ideal (MvPolynomial σ K)) :
    reesAlgebra I →ₐ[K] gradedFiberCone I where
  toRingHom := (gradedFiberCone.equivFiberCone I).symm.toRingHom.comp
    (reesAlgebra.FiberCone.mk I
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))).toRingHom
  commutes' c := by
    change (gradedFiberCone.equivFiberCone I).symm (reesAlgebra.FiberCone.mk I
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
      (algebraMap K (reesAlgebra I) c)) = algebraMap K (gradedFiberCone I) c
    rw [algebraMap_gradedFiberCone_eq, IsScalarTower.algebraMap_apply K (MvPolynomial σ K)
      (reesAlgebra I), MvPolynomial.algebraMap_eq]

/-- `gradedFiberCone.mk I` is surjective. -/
theorem gradedFiberCone.mk_surjective (I : Ideal (MvPolynomial σ K)) :
    Function.Surjective (gradedFiberCone.mk I) := fun y ↦ by
  obtain ⟨f, hf⟩ := reesAlgebra.FiberCone.mk_surjective I
    (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
    (gradedFiberCone.equivFiberCone I y)
  exact ⟨f, (gradedFiberCone.equivFiberCone I).injective hf⟩

lemma instAlgebraGradedFiberCone_isScalarTower (I : Ideal (MvPolynomial σ K)) : IsScalarTower K
      (MvPolynomial σ K ⧸ RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
      (gradedFiberCone I) := by
  refine IsScalarTower.of_algebraMap_eq (R := K)
    (S := MvPolynomial σ K ⧸ RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
    (A := gradedFiberCone I) fun c ↦ ?_
  rw [algebraMap_gradedFiberCone_eq]
  change reesAlgebra.FiberCone.mk I _ (algebraMap (MvPolynomial σ K) (reesAlgebra I) (C c)) =
    algebraMap _ (gradedFiberCone I) (Ideal.Quotient.mk _ (algebraMap K (MvPolynomial σ K) c))
  rw [MvPolynomial.algebraMap_eq]; rfl

private noncomputable def gradedFiberConeAugmentation (I : Ideal (MvPolynomial σ K)) :
    gradedFiberCone I →+* K :=
  let 𝔪 := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)
  let ev : reesAlgebra I →+* K := (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K).comp
      ((Polynomial.evalRingHom 0).comp (reesAlgebra I).val.toRingHom)
  let q := Ideal.Quotient.lift (𝔪.map (algebraMap (MvPolynomial σ K) (reesAlgebra I))) ev
    (fun f hf ↦ by
      have h0 := (reesAlgebra.mem_map_algebraMap_iff I 𝔪 f).mp hf 0
      rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top] at h0
      simpa only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Subalgebra.coe_val, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]
        using RingHom.mem_ker.mp h0)
  (q.comp (reesAlgebra.FiberCone.quotientEquiv I 𝔪).symm.toRingHom).comp
    (gradedFiberCone.equivFiberCone I).toRingHom

/-- Every graded fiber cone `gradedFiberCone I` is nontrivial. -/
instance instNontrivialGradedFiberCone (I : Ideal (MvPolynomial σ K)) : Nontrivial
    (gradedFiberCone I) := RingHom.domain_nontrivial (gradedFiberConeAugmentation I)

/-- When `[Finite σ]`, `gradedFiberCone I` is a finitely generated `K`-algebra. -/
instance instFiniteTypeGradedFiberCone [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    Algebra.FiniteType K (gradedFiberCone I) := by
  have : IsNoetherianRing (MvPolynomial σ K) := inferInstance
  have hft_quot := reesAlgebra.FiberCone.finiteType_of_fg (IsNoetherian.noetherian I)
    (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
  have hft_gf : Algebra.FiniteType
      (MvPolynomial σ K ⧸ RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
      (gradedFiberCone I) := hft_quot
  have := instAlgebraGradedFiberCone_isScalarTower I
  exact Algebra.FiniteType.trans (Algebra.FiniteType.equiv
    (RingHom.FiniteType.id K) (fieldEquivQuotientKerConstantCoeff σ K)) hft_gf

/-- When `[Finite σ]`, `gradedFiberCone I` has finite Krull dimension. -/
theorem finiteRingKrullDim_gradedFiberCone [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    FiniteRingKrullDim (gradedFiberCone I) := TauCeti.finiteRingKrullDim_of_finiteType K _

/-- The graded analytic spread `ℓ(I)` of an ideal `I` in `MvPolynomial σ K` over a field `K`,
defined as the natural-number Krull dimension of `gradedFiberCone I`. -/
noncomputable def gradedAnalyticSpread (I : Ideal (MvPolynomial σ K)) : ℕ :=
  ((ringKrullDim (gradedFiberCone I)).unbotD 0).toNat

lemma gradedAnalyticSpread_def (I : Ideal (MvPolynomial σ K)) : gradedAnalyticSpread I =
    ((ringKrullDim (gradedFiberCone I)).unbotD 0).toNat := rfl

/-- Over `[Finite σ]`, `(gradedAnalyticSpread I : WithBot ℕ∞) = ringKrullDim (gradedFiberCone I)`.
-/
@[simp] theorem coe_gradedAnalyticSpread [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    (gradedAnalyticSpread I : WithBot ℕ∞) = ringKrullDim (gradedFiberCone I) := by
  have hfin := finiteRingKrullDim_gradedFiberCone I
  lift ringKrullDim (gradedFiberCone I) to ℕ∞ using ringKrullDim_ne_bot with d hd
  have hnt := ringKrullDim_ne_top (R := gradedFiberCone I)
  lift d to ℕ using (by intro hdt; subst hdt; exact hnt (by rw [← hd]; rfl))
  simp [gradedAnalyticSpread_def, ← hd]

@[simp, grind =] theorem gradedAnalyticSpread_bot [Finite σ] :
    gradedAnalyticSpread (⊥ : Ideal (MvPolynomial σ K)) = 0 := by
  exact_mod_cast (by rw [coe_gradedAnalyticSpread,
    ringKrullDim_eq_of_ringEquiv (gradedFiberCone.equivFiberCone _),
    ringKrullDim_eq_of_ringEquiv (reesAlgebra.fiberConeBotEquiv _).toRingEquiv,
    ringKrullDim_eq_of_ringEquiv (fieldEquivQuotientKerConstantCoeff σ K).symm.toRingEquiv,
    ringKrullDim_eq_zero_of_field] : (gradedAnalyticSpread (⊥ : Ideal _) : WithBot ℕ∞) = 0)

@[simp, grind =] theorem gradedAnalyticSpread_top [Finite σ] :
    gradedAnalyticSpread (⊤ : Ideal (MvPolynomial σ K)) = 1 := by
  let 𝔪 := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)
  let ev := (Polynomial.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)).comp
    (reesAlgebra (⊤ : Ideal (MvPolynomial σ K))).val.toRingHom
  let toPoly : gradedFiberCone (⊤ : Ideal (MvPolynomial σ K)) →+* Polynomial K :=
    ((Ideal.Quotient.lift _ ev fun f hf ↦ by
      ext k; have hk := (reesAlgebra.mem_map_algebraMap_iff ⊤ 𝔪 f).mp hf k
      rw [show (⊤ : Ideal (MvPolynomial σ K)) ^ k = ⊤ by cases k <;> simp, Ideal.mul_top] at hk
      simpa [ev] using RingHom.mem_ker.mp hk).comp
      (reesAlgebra.FiberCone.quotientEquiv ⊤ 𝔪).symm.toRingHom).comp
      (gradedFiberCone.equivFiberCone _).toRingHom
  let fromPoly : Polynomial K →+* gradedFiberCone (⊤ : Ideal (MvPolynomial σ K)) :=
    (gradedFiberCone.mk ⊤).toRingHom.comp
      ((reesAlgebra.topEquiv (MvPolynomial σ K)).symm.toRingHom.comp
        (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)))
  have hring := RingEquiv.ofRingHom toPoly fromPoly
    (Polynomial.ringHom_ext (fun c ↦ by
        simp [toPoly, fromPoly, ev, gradedFiberCone.mk, RingEquiv.apply_symm_apply, 𝔪,
          reesAlgebra.FiberCone.quotientEquiv_symm_mk])
      (by simp [toPoly, fromPoly, ev, gradedFiberCone.mk, RingEquiv.apply_symm_apply, 𝔪,
          reesAlgebra.FiberCone.quotientEquiv_symm_mk]))
    (RingHom.ext fun y ↦ by
      obtain ⟨f, rfl⟩ := gradedFiberCone.mk_surjective ⊤ y
      change gradedFiberCone.mk ⊤ ((reesAlgebra.topEquiv (MvPolynomial σ K)).symm
        ((toPoly (gradedFiberCone.mk ⊤ f)).map C)) = gradedFiberCone.mk ⊤ f
      apply (gradedFiberCone.equivFiberCone ⊤).injective
      change reesAlgebra.FiberCone.mk ⊤ 𝔪 _ = reesAlgebra.FiberCone.mk ⊤ 𝔪 f
      rw [← sub_eq_zero, ← map_sub, reesAlgebra.FiberCone.mk_eq_zero_iff,
        reesAlgebra.mem_map_algebraMap_iff]; intro k
      rw [show (⊤ : Ideal (MvPolynomial σ K)) ^ k = ⊤ by cases k <;> simp, Ideal.mul_top]
      change MvPolynomial.constantCoeff (((reesAlgebra.topEquiv _).symm
        ((toPoly (gradedFiberCone.mk ⊤ f)).map C) - f : reesAlgebra ⊤).val.coeff k) = 0
      simp [toPoly, ev, gradedFiberCone.mk, RingEquiv.apply_symm_apply, 𝔪,
        reesAlgebra.FiberCone.quotientEquiv_symm_mk, reesAlgebra.coe_topEquiv_symm_apply])
  exact_mod_cast (by rw [coe_gradedAnalyticSpread, ringKrullDim_eq_of_ringEquiv hring,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] :
    (gradedAnalyticSpread (⊤ : Ideal _) : WithBot ℕ∞) = 1)

/-- Over a field `K`, `RingHom.ker MvPolynomial.constantCoeff` is a maximal ideal. -/
theorem isMaximal_ker_constantCoeff : (RingHom.ker
    (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)).IsMaximal := by
  rw [MvPolynomial.ker_constantCoeff]; exact MvPolynomial.isMaximal_idealOfVars σ K

/-- Compatibility of `gradedAnalyticSpread I` with `Ideal.analyticSpread` at the localization
`Localization.AtPrime (RingHom.ker MvPolynomial.constantCoeff)`. -/
theorem analyticSpread_localization_atPrime [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    (I.map (algebraMap (MvPolynomial σ K) (@Localization.AtPrime (MvPolynomial σ K) _
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K))
      isMaximal_ker_constantCoeff.isPrime))).analyticSpread =
      (gradedAnalyticSpread I : WithBot ℕ∞) := by
  classical
  let 𝔪 := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)
  have : 𝔪.IsMaximal := isMaximal_ker_constantCoeff
  let Rₘ := Localization.AtPrime 𝔪; let 𝔪ₘ := IsLocalRing.maximalIdeal Rₘ
  have hflat := IsLocalization.flat Rₘ 𝔪.primeCompl
  let _ := Ideal.Quotient.algebra (MvPolynomial σ K) (I := 𝔪ₘ)
  let _ := Ideal.Quotient.isScalarTower (MvPolynomial σ K) Rₘ 𝔪ₘ
  rw [Ideal.analyticSpread_def, coe_gradedAnalyticSpread]; exact ringKrullDim_eq_of_ringEquiv
    ((reesAlgebra.tensorQuotientEquivFiberCone (I.map (algebraMap _ Rₘ)) 𝔪ₘ).symm.toRingEquiv.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : (Rₘ ⧸ 𝔪ₘ) ≃ₐ[Rₘ] (Rₘ ⧸ 𝔪ₘ))
        (reesAlgebra.baseChangeEquiv I Rₘ).symm).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange (MvPolynomial σ K) Rₘ Rₘ (Rₘ ⧸ 𝔪ₘ)
        (reesAlgebra I)).toRingEquiv.trans
      ((Algebra.TensorProduct.congr (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 Rₘ).symm
        (AlgEquiv.refl : reesAlgebra I ≃ₐ[MvPolynomial σ K] reesAlgebra I)).toRingEquiv.trans
      ((reesAlgebra.tensorQuotientEquivFiberCone I 𝔪).toRingEquiv.trans
        (gradedFiberCone.equivFiberCone I).symm)))))

end GradedFiberCone

/-! ### 2. Explicit presentations of `gradedFiberCone` -/

section FiberConePresentation
variable {σ K : Type*} [Field K]

lemma gradedFiberCone_mem_span_monomial_pow {d : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hI : IsEquigeneratedOfDeg d I) {k : ℕ} {f : MvPolynomial σ K} (hf : f ∈ I ^ k) :
    homogeneousComponent (k * d) f ∈ Submodule.span K ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
        minimalMonomialExponents (I ^ k)) := by
  classical
  have hk_deg : ∀ γ ∈ minimalMonomialExponents (I ^ k), γ.degree = k * d := by
    rcases k with _ | k
    · rw [pow_zero, Ideal.one_eq_top, minimalMonomialExponents_top]; simp
    · exact (hI.pow (Nat.succ_pos k)).2
  rw [homogeneousComponent_apply]; refine Submodule.sum_mem _ fun β hβ ↦ ?_
  rw [Finset.mem_filter] at hβ; obtain ⟨α, hα, hαβ⟩ := exists_minimalMonomialExponents_le
    (mem_monomialUpperSet_iff.mpr ((hI.1.pow k).mem_iff.mp hf β hβ.1))
  obtain rfl : α = β := eq_of_le_of_degree_eq hαβ ((hk_deg α hα).trans hβ.2.symm)
  rw [show monomial α (f.coeff α) = f.coeff α • monomial α (1 : K) by simp [smul_monomial]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, rfl⟩)

lemma minimalMonomialExponents_pow_subset_nsmul {d : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hI : IsEquigeneratedOfDeg d I) (k : ℕ) :
    (fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' minimalMonomialExponents (I ^ k) ⊆
      (Algebra.adjoin K ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
        minimalMonomialExponents I) : Set (MvPolynomial σ K)) := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, minimalMonomialExponents_top]
    rintro _ ⟨α, hα, rfl⟩; rw [Set.mem_singleton_iff.mp hα]
    change monomial (0 : σ →₀ ℕ) (1 : K) ∈ _; rw [monomial_zero']; exact Subalgebra.one_mem _
  | succ m ih =>
    have hspan : I ^ (m + 1) = Ideal.span ((fun γ : σ →₀ ℕ ↦ monomial γ (1 : K)) ''
        Set.image2 (· + ·) (minimalMonomialExponents (I ^ m))
          (minimalMonomialExponents I)) := by
      rw [pow_succ, ← span_monomial_image_mul_span_monomial_image,
        ← (hI.1.pow m).eq_span_minimalMonomialExponents, ← hI.1.eq_span_minimalMonomialExponents]
    rintro _ ⟨γ, hγ, rfl⟩; obtain ⟨α, hα, β, hβ, rfl⟩ :=
      IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan hγ
    change monomial (α + β) (1 : K) ∈ _
    rw [show monomial (α + β) (1 : K) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    exact Subalgebra.mul_mem _ (ih ⟨α, hα, rfl⟩) (Algebra.subset_adjoin ⟨β, hβ, rfl⟩)

lemma homogeneousComponent_mem_adjoin {d : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hI : IsEquigeneratedOfDeg d I) {k : ℕ} {f : MvPolynomial σ K} (hf : f ∈ I ^ k) :
    homogeneousComponent (k * d) f ∈ Algebra.adjoin K ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
        minimalMonomialExponents I) :=
  (Submodule.span_le.mpr (minimalMonomialExponents_pow_subset_nsmul hI k) : Submodule.span K
    ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' minimalMonomialExponents (I ^ k)) ≤
    (Algebra.adjoin K ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
      minimalMonomialExponents I)).toSubmodule) (gradedFiberCone_mem_span_monomial_pow hI hf)

lemma homogeneousComponent_mul_of_le_degree {a b : ℕ} {p q : MvPolynomial σ K}
    (hp : ∀ α ∈ p.support, a ≤ α.degree) (hq : ∀ β ∈ q.support, b ≤ β.degree) :
    homogeneousComponent (a + b) (p * q) = homogeneousComponent a p * homogeneousComponent b q := by
  classical
  ext γ; rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]; split_ifs with hγ
  · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hdeg_sum : xy.1.degree + xy.2.degree = a + b := by
      rw [← map_add, Finset.mem_antidiagonal.mp hxy, hγ]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hx1 : xy.1 ∈ p.support <;> by_cases hx2 : xy.2 ∈ q.support
    · have := hp xy.1 hx1; have := hq xy.2 hx2
      simp [show xy.1.degree = a by omega, show xy.2.degree = b by omega]
    all_goals first | simp [notMem_support_iff.mp hx2] | simp [notMem_support_iff.mp hx1]
  · symm; refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]; split_ifs with h1 h2
    · exfalso; apply hγ; rw [← Finset.mem_antidiagonal.mp hxy, map_add, h1, h2]
    all_goals simp

lemma deg_ge_of_mem_pow {d : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hI : IsEquigeneratedOfDeg d I) {k : ℕ} {f : MvPolynomial σ K} (hf : f ∈ I ^ k)
    {β : σ →₀ ℕ} (hβ : β ∈ f.support) : k * d ≤ β.degree :=
  hI.mul_le_degree_of_mem (mem_monomialUpperSet_iff.mpr ((hI.1.pow k).mem_iff.mp hf β hβ))

private lemma sum_hc_eq_range (d : ℕ)
    (p : Polynomial (MvPolynomial σ K)) {N : ℕ} (hN : ∀ k ∈ p.support, k < N) :
    ∑ k ∈ p.support, homogeneousComponent (k * d) (p.coeff k) =
      ∑ k ∈ Finset.range N, homogeneousComponent (k * d) (p.coeff k) :=
  Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (hN k hk)) fun k _ hk ↦ by
    rw [Polynomial.notMem_support_iff.mp hk, map_zero]

/-- Canonical `K`-algebra map `reesAlgebra I →ₐ[K] K[x^α | α ∈ minExp(I)]` projecting degree-`k`
coefficients to their homogeneous degree-`kd` components. -/
noncomputable def reesToAdjoinAlgHom (d : ℕ) {I : Ideal (MvPolynomial σ K)}
    (hI : IsEquigeneratedOfDeg d I) :
    reesAlgebra I →ₐ[K] ↥(Algebra.adjoin K ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
        minimalMonomialExponents I)) where
  toFun f := ⟨∑ k ∈ (f : Polynomial (MvPolynomial σ K)).support,
      homogeneousComponent (k * d) ((f : Polynomial (MvPolynomial σ K)).coeff k),
      Subalgebra.sum_mem _ fun k _ ↦
        homogeneousComponent_mem_adjoin hI ((mem_reesAlgebra_iff I _).mp f.property k)⟩
  map_one' := by
    classical
    ext1; change ∑ k ∈ (Polynomial.C (1 : MvPolynomial σ K)).support,
      homogeneousComponent (k * d) ((Polynomial.C (1 : MvPolynomial σ K)).coeff k) = 1
    rw [Polynomial.support_C one_ne_zero, Finset.sum_singleton, zero_mul, Polynomial.coeff_C_zero,
      homogeneousComponent_zero]; simp
  map_mul' f g := by
    classical
    ext1; let fp := f.val; let gp := g.val
    let S := (fp.support ×ˢ gp.support).image (fun p : ℕ × ℕ ↦ p.1 + p.2)
    have hLHS : ∑ k ∈ (fp * gp).support, homogeneousComponent (k * d) ((fp * gp).coeff k) =
        ∑ k ∈ S, homogeneousComponent (k * d) ((fp * gp).coeff k) := by
      refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk ↦ by
        rw [Polynomial.notMem_support_iff.mp hk, map_zero]
      have hk0 := Polynomial.mem_support_iff.mp hk; rw [Polynomial.coeff_mul] at hk0
      obtain ⟨ij, hij_ad, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk0
      exact Finset.mem_image.mpr ⟨ij, Finset.mem_product.mpr
        ⟨Polynomial.mem_support_iff.mpr fun h0 ↦ hij_ne (by simp [h0]),
         Polynomial.mem_support_iff.mpr fun h0 ↦ hij_ne (by simp [h0])⟩,
        Finset.mem_antidiagonal.mp hij_ad⟩
    have hcoeff (k : ℕ) : homogeneousComponent (k * d) ((fp * gp).coeff k) =
        ∑ ij ∈ fp.support ×ˢ gp.support with ij.1 + ij.2 = k,
          homogeneousComponent (ij.1 * d) (fp.coeff ij.1) *
            homogeneousComponent (ij.2 * d) (gp.coeff ij.2) := by
      have h1 : ∑ x ∈ Finset.antidiagonal k,
          homogeneousComponent (k * d) (fp.coeff x.1 * gp.coeff x.2) =
          ∑ x ∈ (fp.support ×ˢ gp.support).filter (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 = k),
            homogeneousComponent (k * d) (fp.coeff x.1 * gp.coeff x.2) := by
        refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x) (fun x hx hx0 ↦ ?_)
          (fun _ _ _ _ _ _ h ↦ h) (fun x hx hx0 ↦
            ⟨x, Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2, hx0, rfl⟩)
          (fun _ _ _ ↦ rfl)
        simp only [Finset.mem_filter, Finset.mem_product, Polynomial.mem_support_iff]
        exact ⟨⟨fun h0 ↦ hx0 (by simp [h0]), fun h0 ↦ hx0 (by simp [h0])⟩,
          Finset.mem_antidiagonal.mp hx⟩
      rw [Polynomial.coeff_mul, map_sum, h1, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_; split_ifs with hijk
      · rw [← hijk, Nat.add_mul]
        exact homogeneousComponent_mul_of_le_degree
          (fun α hα ↦ deg_ge_of_mem_pow hI ((mem_reesAlgebra_iff I _).mp f.property ij.1) hα)
          (fun β hβ ↦ deg_ge_of_mem_pow hI ((mem_reesAlgebra_iff I _).mp g.property ij.2) hβ)
      · rfl
    change ∑ k ∈ (fp * gp).support, homogeneousComponent (k * d) ((fp * gp).coeff k) =
      (∑ i ∈ fp.support, homogeneousComponent (i * d) (fp.coeff i)) *
        (∑ j ∈ gp.support, homogeneousComponent (j * d) (gp.coeff j))
    rw [hLHS]; simp_rw [hcoeff]
    rw [Finset.sum_fiberwise_of_maps_to (s := fp.support ×ˢ gp.support) (t := S)
        (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (fun _ h ↦ Finset.mem_image_of_mem _ h)
        (fun ij ↦ homogeneousComponent (ij.1 * d) (fp.coeff ij.1) *
          homogeneousComponent (ij.2 * d) (gp.coeff ij.2)),
      Finset.sum_product, Finset.sum_mul_sum]
  map_zero' := by ext1; simp
  map_add' f g := by
    classical
    ext1; let N := max f.val.natDegree g.val.natDegree + 1
    have hlt : ∀ (p : Polynomial (MvPolynomial σ K)), p.natDegree < N → ∀ k ∈ p.support, k < N :=
      fun p hp k hk ↦ lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero
        (Polynomial.mem_support_iff.mp hk)) hp
    change ∑ k ∈ (f.val + g.val).support, homogeneousComponent (k * d) ((f.val + g.val).coeff k) =
      (∑ k ∈ f.val.support, homogeneousComponent (k * d) (f.val.coeff k)) +
      (∑ k ∈ g.val.support, homogeneousComponent (k * d) (g.val.coeff k))
    rw [sum_hc_eq_range d (f.val + g.val) (hlt _ (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
          (Nat.lt_succ_self _))),
      sum_hc_eq_range d f.val (hlt _ (Nat.lt_succ_of_le (le_max_left _ _))),
      sum_hc_eq_range d g.val (hlt _ (Nat.lt_succ_of_le (le_max_right _ _))),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_add, map_add]
  commutes' c := by
    classical
    ext1; change ∑ k ∈ (Polynomial.C (MvPolynomial.C c)).support,
        homogeneousComponent (k * d) ((Polynomial.C (MvPolynomial.C c)).coeff k) = MvPolynomial.C c
    rw [sum_hc_eq_range d (Polynomial.C (MvPolynomial.C c)) (fun k hk ↦ by
      have hle := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
      rw [Polynomial.natDegree_C] at hle; exact Nat.lt_succ_of_le hle), Finset.range_one,
      Finset.sum_singleton,
      zero_mul, Polynomial.coeff_C_zero, homogeneousComponent_zero, coeff_C, ite_eq_left rfl]

lemma reesToAdjoinAlgHom_surjective (d : ℕ) {I : Ideal (MvPolynomial σ K)}
    (hI : IsEquigeneratedOfDeg d I) : Function.Surjective (reesToAdjoinAlgHom d hI) := by
  classical
  rintro ⟨y, hy⟩; induction hy using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    have hαI : monomial α (1 : K) ∈ I := minimalMonomialExponents_subset_monomialUpperSet I hα
    refine ⟨reesAlgebra.monomialDegreeOne hαI, Subtype.ext ?_⟩
    change ∑ k ∈ ((reesAlgebra.monomialDegreeOne hαI : reesAlgebra I) :
          Polynomial (MvPolynomial σ K)).support,
        homogeneousComponent (k * d) (((reesAlgebra.monomialDegreeOne hαI : reesAlgebra I) :
            Polynomial (MvPolynomial σ K)).coeff k) = monomial α (1 : K)
    have hne : monomial α (1 : K) ≠ 0 := fun h0 ↦ one_ne_zero
      (by simpa using congrArg (fun p : MvPolynomial σ K ↦ p.coeff α) h0 : (1 : K) = 0)
    rw [reesAlgebra.coe_monomialDegreeOne]; simp only [Polynomial.support_monomial 1 hne,
      Finset.sum_singleton, one_mul, Polynomial.coeff_monomial_same]
    exact homogeneousComponent_eq_self (isHomogeneous_monomial 1 (hI.2 α hα))
  | algebraMap c => exact ⟨algebraMap K (reesAlgebra I) c, (reesToAdjoinAlgHom d hI).commutes c⟩
  | add _ _ _ _ ihx ihy => obtain ⟨fx, hfx⟩ := ihx; obtain ⟨fy, hfy⟩ := ihy
                           exact ⟨fx + fy, by rw [map_add, hfx, hfy]; rfl⟩
  | mul _ _ _ _ ihx ihy => obtain ⟨fx, hfx⟩ := ihx; obtain ⟨fy, hfy⟩ := ihy
                           exact ⟨fx * fy, by rw [map_mul, hfx, hfy]; rfl⟩

lemma ker_reesToAdjoinAlgHom {d : ℕ} (hd : 1 ≤ d) {I : Ideal (MvPolynomial σ K)}
    (hI : IsEquigeneratedOfDeg d I) :
    RingHom.ker (reesToAdjoinAlgHom d hI).toRingHom =
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)).map
        (algebraMap (MvPolynomial σ K) (reesAlgebra I)) := by
  classical
  let 𝔪 := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)
  ext f; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    reesAlgebra.mem_map_algebraMap_iff I 𝔪 f]
  have hcoeff_mem (k : ℕ) : f.val.coeff k ∈ 𝔪 * I ^ k ↔
      homogeneousComponent (k * d) (f.val.coeff k) = 0 := by
    have hfk := (mem_reesAlgebra_iff I _).mp f.property k; constructor
    · intro hmem
      have hsub : 𝔪 * I ^ k ≤ Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : K)) ''
          {β : σ →₀ ℕ | k * d + 1 ≤ β.degree}) := by
        rw [Submodule.mul_le]; intro a ha b hb
        rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq] at ha
        rw [b.as_sum, a.as_sum, Finset.sum_mul]; refine Ideal.sum_mem _ fun α hα ↦ ?_
        rw [Finset.mul_sum]; refine Ideal.sum_mem _ fun β hβ ↦ ?_; have hα_pos : 1 ≤ α.degree := by
          rw [Nat.one_le_iff_ne_zero, ne_eq, Finsupp.degree_eq_zero_iff]
          exact fun h0 ↦ MvPolynomial.mem_support_iff.mp hα (h0 ▸ ha)
        have hβ_deg := hI.mul_le_degree_of_mem
          (mem_monomialUpperSet_iff.mpr ((hI.1.pow k).mem_iff.mp hb β hβ))
        rw [monomial_mul_monomial, ← mul_one (a.coeff α * b.coeff β), ← C_mul_monomial]
        refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α + β, ?_, rfl⟩)
        rw [Set.mem_ofPred_eq, map_add]; omega
      have hmem' := hsub hmem; rw [mem_ideal_span_monomial_image] at hmem'
      apply homogeneousComponent_eq_zero'; intro γ hγ; obtain ⟨β, hβdeg, hβγ⟩ := hmem' γ hγ
      have hdeg_le := le_trans (Finset.sum_le_sum fun i _ ↦ hβγ i)
        (Finset.sum_le_sum_of_subset (Finsupp.support_mono hβγ))
      change k * d + 1 ≤ β.degree at hβdeg; change β.degree ≤ γ.degree at hdeg_le; omega
    · intro hzero
      have hsupp : ∀ γ ∈ (f.val.coeff k).support, k * d + 1 ≤ γ.degree := fun γ hγ ↦ by
        have hge := deg_ge_of_mem_pow hI hfk hγ
        have hne : γ.degree ≠ k * d := fun heq ↦ MvPolynomial.mem_support_iff.mp hγ (by
          simpa [coeff_homogeneousComponent, heq] using
            congrArg (fun p : MvPolynomial σ K ↦ p.coeff γ) hzero)
        omega
      rw [(f.val.coeff k).as_sum]; refine Ideal.sum_mem _ fun γ hγ ↦ ?_
      have hγ_mem := mem_monomialUpperSet_iff.mpr ((hI.1.pow k).mem_iff.mp hfk γ hγ)
      rcases k with _ | k
      · have hγ_deg : 1 ≤ γ.degree := by simpa using hsupp γ hγ
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
          (fun (h0 : γ = 0) ↦ by rw [h0] at hγ_deg; simp at hγ_deg)
        obtain ⟨δ, hδ⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)) : Finsupp.single i 1 ≤ γ)
        rw [show monomial γ ((f.val.coeff 0).coeff γ) =
            MvPolynomial.X i * monomial δ ((f.val.coeff 0).coeff γ) by
          rw [X, hδ, monomial_mul_monomial, one_mul], pow_zero, Ideal.one_eq_top, Ideal.mul_top]
        exact Ideal.mul_mem_right _ _ (by rw [RingHom.mem_ker, constantCoeff_X])
      · obtain ⟨α, hα, hα_le⟩ := exists_minimalMonomialExponents_le hγ_mem
        have hα_deg : α.degree = (k + 1) * d := (hI.pow (Nat.succ_pos k)).2 α hα
        have hγ_deg := hsupp γ hγ; obtain ⟨ε, hε⟩ := exists_add_of_le hα_le
        have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0, add_zero] at hε; rw [hε, hα_deg] at hγ_deg; omega
        rw [show monomial γ ((f.val.coeff (k + 1)).coeff γ) =
            monomial ε 1 * (C ((f.val.coeff (k + 1)).coeff γ) * monomial α 1) by
          rw [C_mul_monomial, mul_one, hε, monomial_mul_monomial, one_mul, add_comm]]
        exact Ideal.mul_mem_mul (by rw [RingHom.mem_ker, constantCoeff_monomial, ite_eq_right hε0])
          (Ideal.mul_mem_left _ _ (minimalMonomialExponents_subset_monomialUpperSet _ hα))
  constructor
  · intro hf0 k; rw [hcoeff_mem k]
    have hc : (∑ j ∈ f.val.support, homogeneousComponent (j * d) (f.val.coeff j)) = 0 :=
      congrArg Subtype.val hf0
    ext γ; rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_homogeneousComponent]
    split_ifs with hγ
    · have hcγ := congrArg (fun p : MvPolynomial σ K ↦ p.coeff γ) hc
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, zero_apply] at hcγ; rw [← hcγ]; symm
      by_cases hk : k ∈ f.val.support
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hnot ↦ absurd hk hnot),
          coeff_homogeneousComponent, ite_eq_left hγ]
        rw [coeff_homogeneousComponent, ite_eq_right fun heq ↦
          hjk (Nat.eq_of_mul_eq_mul_right hd (heq.symm.trans hγ))]
      · rw [Polynomial.notMem_support_iff.mp hk, AddMonoidAlgebra.coeff_zero, zero_apply]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [coeff_homogeneousComponent]; split_ifs with heq
          · exact absurd ((Nat.eq_of_mul_eq_mul_right hd (heq.symm.trans hγ)) ▸ hj) hk
          · rfl
    · rfl
  · intro hf; ext1; exact Finset.sum_eq_zero fun k _ ↦ (hcoeff_mem k).mp (hf k)

/-- **Presentation of the graded fiber cone as a monomial subalgebra.** For `1 ≤ d` and an
equigenerated monomial ideal `I` of degree `d`, `gradedFiberCone I` is canonically `K`-algebra
isomorphic to `K[x^α | α ∈ minimalMonomialExponents I]`. -/
noncomputable def gradedFiberConeAlgEquivAdjoin {d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial σ K)} (hI : IsEquigeneratedOfDeg d I) :
    gradedFiberCone I ≃ₐ[K] ↥(Algebra.adjoin K ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
        minimalMonomialExponents I)) :=
  let 𝔪 := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)
  let J := 𝔪.map (algebraMap (MvPolynomial σ K) (reesAlgebra I))
  have hJ_le : ∀ a ∈ J, reesToAdjoinAlgHom d hI a = 0 := fun a ha ↦
    RingHom.mem_ker.mp ((ker_reesToAdjoinAlgHom hd hI).symm ▸ ha)
  let q23_hom := Ideal.Quotient.liftₐ J (reesToAdjoinAlgHom d hI) hJ_le
  have hq23_inj : Function.Injective q23_hom :=
    (injective_iff_map_eq_zero q23_hom).mpr fun x hx ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change reesToAdjoinAlgHom d hI a = 0 at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((ker_reesToAdjoinAlgHom hd hI).le (RingHom.mem_ker.mpr hx))
  have hq23_surj : Function.Surjective q23_hom := fun y ↦ by
    obtain ⟨a, rfl⟩ := reesToAdjoinAlgHom_surjective d hI y
    exact ⟨Ideal.Quotient.mk J a, rfl⟩
  let q23 := AlgEquiv.ofBijective q23_hom ⟨hq23_inj, hq23_surj⟩
  AlgEquiv.ofCommutes
    ((gradedFiberCone.equivFiberCone I).trans
      ((reesAlgebra.FiberCone.quotientEquiv I 𝔪).symm.toRingEquiv.trans q23.toRingEquiv))
    fun c ↦ by
      change q23 ((reesAlgebra.FiberCone.quotientEquiv I 𝔪).symm
        (gradedFiberCone.equivFiberCone I (algebraMap K (gradedFiberCone I) c))) = algebraMap K _ c
      rw [algebraMap_gradedFiberCone_eq]; change q23 ((reesAlgebra.FiberCone.quotientEquiv I 𝔪).symm
        (reesAlgebra.FiberCone.mk I 𝔪 (algebraMap (MvPolynomial σ K) (reesAlgebra I) (C c)))) = _
      rw [reesAlgebra.FiberCone.quotientEquiv_symm_mk]; exact (AlgEquiv.commutes q23 c)

/-- Unfolding of `gradedFiberConeAlgEquivAdjoin` on `gradedFiberCone.mk`. -/
@[simp, grind =] theorem gradedFiberConeAlgEquivAdjoin_mk {d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial σ K)} (hI : IsEquigeneratedOfDeg d I) (f : reesAlgebra I) :
    (gradedFiberConeAlgEquivAdjoin hd hI (gradedFiberCone.mk I f) : MvPolynomial σ K) =
      ∑ k ∈ f.val.support, homogeneousComponent (k * d) (f.val.coeff k) := by
  let 𝔪 := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)
  let J := 𝔪.map (algebraMap (MvPolynomial σ K) (reesAlgebra I))
  have hJ_le : ∀ a ∈ J, reesToAdjoinAlgHom d hI a = 0 := fun a ha ↦
    RingHom.mem_ker.mp ((ker_reesToAdjoinAlgHom hd hI).symm ▸ ha)
  change (Ideal.Quotient.liftₐ J (reesToAdjoinAlgHom d hI) hJ_le
    ((reesAlgebra.FiberCone.quotientEquiv I 𝔪).symm (reesAlgebra.FiberCone.mk I 𝔪 f)) :
      MvPolynomial σ K) = _
  rw [reesAlgebra.FiberCone.quotientEquiv_symm_mk]
  rfl

/-- Evaluation map from `MvPolynomial ↥B K` onto `K[x^α | α ∈ B]`. -/
noncomputable def evalMonomialFinsetAlgHom (B : Finset (σ →₀ ℕ)) : MvPolynomial (↥B) K →ₐ[K]
      ↥(Algebra.adjoin K ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' (B : Set (σ →₀ ℕ)))) :=
  (aeval (fun α : ↥B ↦ monomial α.val (1 : K))).codRestrict _ (fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c => rw [algHom_C]; exact Subalgebra.algebraMap_mem _ c
    | add _ _ hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X _ α hp =>
      rw [map_mul, aeval_X]; exact Subalgebra.mul_mem _ hp
          (Algebra.subset_adjoin ⟨α.val, α.property, rfl⟩))

lemma evalMonomialFinsetAlgHom_surjective (B : Finset (σ →₀ ℕ)) :
    Function.Surjective (evalMonomialFinsetAlgHom (K := K) B) := by
  rintro ⟨y, hy⟩; induction hy using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    exact ⟨MvPolynomial.X ⟨α, hα⟩, Subtype.ext (by simp [evalMonomialFinsetAlgHom])⟩
  | algebraMap c => exact ⟨MvPolynomial.C c, Subtype.ext (by simp [evalMonomialFinsetAlgHom])⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨px, hpx⟩ := ihx; obtain ⟨py, hpy⟩ := ihy
    exact ⟨px + py, Subtype.ext (by simp [Subtype.ext_iff] at hpx hpy; simp [hpx, hpy])⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨px, hpx⟩ := ihx; obtain ⟨py, hpy⟩ := ihy
    exact ⟨px * py, Subtype.ext (by simp [Subtype.ext_iff] at hpx hpy; simp [hpx, hpy])⟩

lemma ker_evalMonomialFinsetAlgHom (B : Finset (σ →₀ ℕ)) :
    RingHom.ker (evalMonomialFinsetAlgHom (K := K) B).toRingHom =
      TauCeti.toricIdeal K (fun α : ↥B ↦ α.val) := by
  rw [TauCeti.toricIdeal_eq_ker_aeval_monomial]; ext p; exact Iff.trans (RingHom.mem_ker)
    (Subtype.ext_iff.trans (RingHom.mem_ker.symm))

/-- **Toric ideal presentation of the graded fiber cone.** Over `[Finite σ]`, for `1 ≤ d` and an
equigenerated monomial ideal `I` of degree `d`, `gradedFiberCone I` is canonically `K`-algebra
isomorphic to `MvPolynomial (↥(minimalMonomialFinset I)) K ⧸ toricIdeal K Subtype.val`. -/
noncomputable def gradedFiberConeAlgEquivQuotientToricIdeal [Finite σ] {d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial σ K)} (hI : IsEquigeneratedOfDeg d I) :
    gradedFiberCone I ≃ₐ[K] (MvPolynomial (↥(minimalMonomialFinset I)) K ⧸
        TauCeti.toricIdeal K (fun α : ↥(minimalMonomialFinset I) ↦ α.val)) :=
  let B := minimalMonomialFinset I
  let T := TauCeti.toricIdeal K (fun α : ↥B ↦ α.val)
  have hT_le : ∀ p ∈ T, evalMonomialFinsetAlgHom (K := K) B p = 0 := fun p hp ↦
    RingHom.mem_ker.mp ((ker_evalMonomialFinsetAlgHom (K := K) B).symm ▸ hp)
  let e_toric_hom := Ideal.Quotient.liftₐ T (evalMonomialFinsetAlgHom (K := K) B) hT_le
  have he_inj : Function.Injective e_toric_hom :=
    (injective_iff_map_eq_zero e_toric_hom).mpr fun x hx ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change evalMonomialFinsetAlgHom (K := K) B p = 0 at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((ker_evalMonomialFinsetAlgHom (K := K) B).le (RingHom.mem_ker.mpr hx))
  have he_surj : Function.Surjective e_toric_hom := fun y ↦ by
    obtain ⟨p, rfl⟩ := evalMonomialFinsetAlgHom_surjective (K := K) B y
    exact ⟨Ideal.Quotient.mk T p, rfl⟩
  let e_toric := AlgEquiv.ofBijective e_toric_hom ⟨he_inj, he_surj⟩
  (gradedFiberConeAlgEquivAdjoin hd hI).trans
    ((Subalgebra.equivOfEq _ _ (by rw [coe_minimalMonomialFinset])).trans e_toric.symm)

end FiberConePresentation

end MvPolynomial
