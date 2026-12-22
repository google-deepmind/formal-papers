module

public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient

import PaperLib.Algebra.Group.TwoPowerAction
import PaperLib.NumberTheory.Iwasawa.TwoHilbertField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.RamificationInertia.Unramified
import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Basic
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.IntermediateRing
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.IsGaloisGroup.Dedekind
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Class Group 2-Rank Stabilization in $\mathbb{Z}_2$-Extensions

This module establishes the archimedean unramifiedness of $\mathbb{Z}_2$-towers, the existence of
ramified finite primes in arbitrary $\mathbb{Z}_p$-extensions of number fields, and Fukuda's
2-rank stabilization theorem for class groups along $\mathbb{Z}_2$-towers.

## Main declarations

* `Iwasawa.isUnramifiedAtInfinitePlaces_zpLayer`: every layer extension $K_n / K_m$ ($m \le n$)
  in a $\mathbb{Z}_2$-extension of a number field is unramified at all infinite places.
* `Iwasawa.exists_ramifiedPrime_of_isZpExtension`: every $\mathbb{Z}_p$-extension of a number
  field ramifies at some finite prime at some finite layer.
* `Iwasawa.twoRank_classGroup_zpLayer_eq_of_le`: Fukuda's 2-rank stabilization theorem along
  $\mathbb{Z}_2$-towers once all primes ramifying in the tower are totally ramified above $K_{n_0}$
  and $\mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_n})) =
  \mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_{n+1}}))$.

## References

* Mohamed Mahmoud Chems-Eddin, *The rank of the 2-class group of some fields with large degree*,
  arXiv:2001.00865 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory TwoPowerAction
open scoped NumberField

namespace Iwasawa

/-! ### 1. Archimedean unramifiedness in $\mathbb{Z}_2$-extensions -/

section InfinitePlaces

private theorem isUnramifiedAtInfinitePlaces_of_ringEquiv
    {K₁ K₂ L M : Type*} [Field K₁] [Field K₂] [Field L] [Field M] [Algebra K₁ L] [Algebra K₂ M]
    [h : IsUnramifiedAtInfinitePlaces K₁ L] (f : K₁ ≃+* K₂) (ψ : L ≃+* M)
    (hcomm : (algebraMap K₂ M).comp (f : K₁ →+* K₂) = (ψ : L →+* M).comp (algebraMap K₁ L)) :
    IsUnramifiedAtInfinitePlaces K₂ M where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    rcases InfinitePlace.isUnramified_iff.mp (h.isUnramified (w.comap (ψ : L →+* M))) with hr | hc
    · exact .inl ((InfinitePlace.isReal_comap_iff ψ).mp hr)
    · rw [← InfinitePlace.comap_comp, ← hcomm, InfinitePlace.comap_comp,
        ← InfinitePlace.not_isReal_iff_isComplex] at hc
      exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦
        hc ((InfinitePlace.isReal_comap_iff f).mpr hr))

private theorem isUnramifiedAtInfinitePlaces_zpLayer_base
    {k K : Type*} [Field k] [Field K] [Algebra k K] [IsZpExtension 2 k K]
    (n : ℕ) : IsUnramifiedAtInfinitePlaces k (zpLayer 2 k K n) where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    by_cases hv : (w.comap (algebraMap k (zpLayer 2 k K n))).IsComplex
    · exact .inr hv
    · left
      have hv_real : (w.comap (algebraMap k (zpLayer 2 k K n))).IsReal :=
        InfinitePlace.not_isComplex_iff_isReal.mp hv
      let E := zpLayer 2 k K n
      let F := zpLayer 2 k K (n + 1)
      have hEF : E ≤ F := (zpLayer_le_zpLayer_iff 2 k K).mpr (Nat.le_succ n)
      let _ : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
      have _ : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : FiniteDimensional k F := finiteDimensional_zpLayer 2 k K (n + 1)
      have _ : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := k) E
      let φ : E →+* ℂ := w.embedding
      let ψ : F →+* ℂ := ComplexEmbedding.lift F φ
      have hψφ : ψ.comp (algebraMap E F) = φ := ComplexEmbedding.lift_comp_algebraMap F φ
      have hψ_real : ComplexEmbedding.IsReal (ψ.comp (algebraMap k F)) := by
        have hcomp : ψ.comp (algebraMap k F) = φ.comp (algebraMap k E) := by
          ext x; rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply k E F,
            ← RingHom.comp_apply ψ (algebraMap E F), hψφ]
        rw [hcomp, ← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk,
          InfinitePlace.mk_embedding]
        exact hv_real
      have hconj_eq : (ComplexEmbedding.conjugate ψ).comp (algebraMap k F) =
          ψ.comp (algebraMap k F) := by
        ext x; simpa [ComplexEmbedding.conjugate] using
          RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hψ_real) x
      obtain ⟨τ, hτ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
        (k := k) (K := F) (ComplexEmbedding.conjugate ψ) ψ hconj_eq
      have hτ_sq : τ.symm ^ 2 = 1 := AlgEquiv.ext fun x ↦ ψ.injective <| by
        have h1 : ∀ y : F, ψ (τ.symm y) = star (ψ y) := fun y ↦ by
          simpa using congrArg star (RingHom.congr_fun hτ y)
        rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply, h1, h1, star_star]
      let E' : IntermediateField k F := (IsScalarTower.toAlgHom k E F).fieldRange
      let U : Subgroup Gal(F/k) := E'.fixingSubgroup
      have _ : IsGalois k F := isGalois_zpLayer 2 k K (n + 1)
      have _ : IsGalois E' F := IsGalois.tower_top_of_isGalois k E' F
      have hU_card : Nat.card U = 2 := by
        have h1 := Module.finrank_mul_finrank k E' F
        have hE' : Module.finrank k E' = 2 ^ n := by
          rw [← (IsScalarTower.toAlgHom k E F).equivFieldRange.toLinearEquiv.finrank_eq,
            finrank_zpLayer]
        rw [hE', finrank_zpLayer, pow_succ] at h1
        have hE'F := mul_left_cancel₀ (pow_ne_zero n two_ne_zero) h1
        rw [← IsGalois.fixedField_fixingSubgroup E',
          IntermediateField.finrank_fixedField_eq_card] at hE'F
        exact hE'F
      obtain ⟨e⟩ := nonempty_galoisZpLayerMulEquiv 2 k K (n + 1)
      have hZMod_eq : ∀ a : ZMod (2 ^ (n + 1)), 2 * a = 0 → a.val = 0 ∨ a.val = 2 ^ n := by
        intro a ha
        have hdvd : 2 * 2 ^ n ∣ 2 * a.val := by
          rw [← pow_succ']; exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using ha)
        obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left zero_lt_two).mp hdvd
        have hlt : a.val < 2 * 2 ^ n := by rw [← pow_succ']; exact ZMod.val_lt a
        have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left (by linarith : 2 ^ n * q < 2 ^ n * 2)
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp [hq]
      have hτ_mem : τ.symm ∈ U := by
        have _ : Nontrivial U := (Subgroup.nontrivial_iff_ne_bot U).mpr fun hbot ↦ by
          rw [hbot, Subgroup.card_bot] at hU_card; omega
        obtain ⟨⟨u₀, hu₀U⟩, hu₀_ne⟩ := exists_ne (1 : U)
        have hu₀_sq : u₀ ^ 2 = 1 := by
          have _ : Finite U := Nat.finite_of_card_ne_zero (by omega)
          have _ : Fintype U := Fintype.ofFinite U
          have h := pow_card_eq_one (x := (⟨u₀, hu₀U⟩ : U))
          rw [Fintype.card_eq_nat_card, hU_card] at h
          exact congrArg Subtype.val h
        have hu₀_val : (e u₀).toAdd.val = 2 ^ n := by
          have h2 : 2 * (e u₀).toAdd = 0 := by
            simpa [map_pow, two_nsmul] using congrArg (fun g ↦ (e g).toAdd) hu₀_sq
          refine (hZMod_eq _ h2).resolve_left fun h0 ↦ hu₀_ne <| Subtype.ext <| e.injective <|
            Multiplicative.toAdd.injective
              (by simpa using ZMod.val_injective _ (h0.trans ZMod.val_zero.symm))
        have hτ2 : 2 * (e τ.symm).toAdd = 0 := by
          simpa [map_pow, two_nsmul] using congrArg (fun g ↦ (e g).toAdd) hτ_sq
        rcases hZMod_eq _ hτ2 with h0 | h2n
        · have h1 : τ.symm = 1 := e.injective <| Multiplicative.toAdd.injective <|
            by simpa using ZMod.val_injective _ (h0.trans ZMod.val_zero.symm)
          exact h1 ▸ U.one_mem
        · have h1 : τ.symm = u₀ := e.injective <| Multiplicative.toAdd.injective <|
            ZMod.val_injective _ (h2n.trans hu₀_val.symm)
          exact h1 ▸ hu₀U
      refine InfinitePlace.isReal_iff.mpr
        (ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦ ?_)
      have hfix : τ.symm (algebraMap E F x) = algebraMap E F x := hτ_mem ⟨algebraMap E F x, x, rfl⟩
      have h2 := RingHom.congr_fun hτ (algebraMap E F x)
      change star (ψ (τ.symm (algebraMap E F x))) = ψ (algebraMap E F x) at h2
      rw [hfix] at h2
      change star (ψ (algebraMap E F x)) = ψ (algebraMap E F x) at h2
      rwa [← RingHom.comp_apply ψ (algebraMap E F), hψφ] at h2

/-- Every layer extension $K_n / K_m$ ($m \le n$) in a $\mathbb{Z}_2$-extension of a number field
is unramified at all infinite places. -/
theorem isUnramifiedAtInfinitePlaces_zpLayer {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsZpExtension 2 k K] {m n : ℕ} (hmn : m ≤ n) :
    let _ : Algebra (zpLayer 2 k K m) (zpLayer 2 k K n) :=
      (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k K).mpr hmn)).toAlgebra
    IsUnramifiedAtInfinitePlaces (zpLayer 2 k K m) (zpLayer 2 k K n) := by
  let _ : Algebra (zpLayer 2 k K m) (zpLayer 2 k K n) :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k K).mpr hmn)).toAlgebra
  have _ : IsScalarTower k (zpLayer 2 k K m) (zpLayer 2 k K n) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsUnramifiedAtInfinitePlaces k (zpLayer 2 k K n) :=
    isUnramifiedAtInfinitePlaces_zpLayer_base n
  exact IsUnramifiedAtInfinitePlaces.top k (zpLayer 2 k K m) (zpLayer 2 k K n)

end InfinitePlaces

/-! ### 2. Existence of a ramified prime in any $\mathbb{Z}_p$-extension -/

section RamifiedPrime

private theorem ringOfIntegers_coe_algebraMap {A B : Type*} [Field A] [Field B] [Algebra A B]
    (y : 𝓞 A) : ((algebraMap (𝓞 A) (𝓞 B) y : 𝓞 B) : B) = algebraMap A B (y : A) := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 A) (𝓞 B) B,
    IsScalarTower.algebraMap_apply (𝓞 A) A B, ← RingOfIntegers.coe_eq_algebraMap]

private theorem mapRingEquiv_comm {A₁ A₂ B₁ B₂ : Type*} [Field A₁] [Field A₂] [Field B₁]
    [Field B₂] [Algebra A₁ B₁] [Algebra A₂ B₂] (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hcomm : (algebraMap A₂ B₂).comp (eA : A₁ →+* A₂) = (eB : B₁ →+* B₂).comp (algebraMap A₁ B₁)) :
    (algebraMap (𝓞 A₂) (𝓞 B₂)).comp (RingOfIntegers.mapRingEquiv eA : 𝓞 A₁ →+* 𝓞 A₂) =
      (RingOfIntegers.mapRingEquiv eB : 𝓞 B₁ →+* 𝓞 B₂).comp (algebraMap (𝓞 A₁) (𝓞 B₁)) := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  change ((algebraMap (𝓞 A₂) (𝓞 B₂) (RingOfIntegers.mapRingEquiv eA x) : 𝓞 B₂) : B₂) =
    ((RingOfIntegers.mapRingEquiv eB (algebraMap (𝓞 A₁) (𝓞 B₁) x) : 𝓞 B₂) : B₂)
  rw [ringOfIntegers_coe_algebraMap, NumberField.RingOfIntegers.mapRingEquiv_apply,
    NumberField.RingOfIntegers.mapRingEquiv_apply, ringOfIntegers_coe_algebraMap]
  exact RingHom.congr_fun hcomm (x : A₁)

private theorem isUnramifiedAt_of_square_ringEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L₁), Algebra.IsUnramifiedAt (𝓞 K₁) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 L₂)) : Algebra.IsUnramifiedAt (𝓞 K₂) w.asIdeal :=
  (RingEquiv.forall_heightOneSpectrum_isUnramifiedAt_iff (RingOfIntegers.mapRingEquiv eK)
    (RingOfIntegers.mapRingEquiv eL) (mapRingEquiv_comm eK eL hcomm)).mp hunr w

private theorem heightOneSpectrum_under_ne_bot {K L : Type*} [Field K] [Field L]
    [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.under (𝓞 K) ≠ ⊥ := by
  have _ : Algebra.IsIntegral (𝓞 K) (𝓞 L) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  exact Ideal.IsIntegral.under_ne_bot (R := 𝓞 K) w.ne_bot

private theorem finrank_eq_of_ringEquiv {E₁ E₂ M₁ M₂ : Type*} [Field E₁] [Field E₂] [Field M₁]
    [Field M₂] [NumberField E₁] [NumberField E₂] [NumberField M₁] [NumberField M₂]
    [Algebra E₁ M₁] [Algebra E₂ M₂] (eE : E₁ ≃+* E₂) (eM : M₁ ≃+* M₂) :
    Module.finrank E₂ M₂ = Module.finrank E₁ M₁ := by
  let lE : E₁ ≃ₗ[ℚ] E₂ :=
    { __ := eE, map_smul' := fun q z ↦ by
        change eE (q • z) = q • eE z; rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast] }
  let lM : M₁ ≃ₗ[ℚ] M₂ :=
    { __ := eM, map_smul' := fun q z ↦ by
        change eM (q • z) = q • eM z; rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast] }
  have hmul : Module.finrank ℚ E₁ * Module.finrank E₂ M₂ =
      Module.finrank ℚ E₁ * Module.finrank E₁ M₁ := by
    calc Module.finrank ℚ E₁ * Module.finrank E₂ M₂
        = Module.finrank ℚ E₂ * Module.finrank E₂ M₂ := by rw [lE.finrank_eq]
      _ = Module.finrank ℚ M₂ := Module.finrank_mul_finrank ℚ E₂ M₂
      _ = Module.finrank ℚ M₁ := lM.finrank_eq.symm
      _ = Module.finrank ℚ E₁ * Module.finrank E₁ M₁ := (Module.finrank_mul_finrank ℚ E₁ M₁).symm
  exact mul_left_cancel₀ (Module.finrank_pos (R := ℚ) (M := E₁)).ne' hmul

private def galEquivOfRingEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁)) :
    Gal(L₁/K₁) ≃* Gal(L₂/K₂) where
  toFun σ := AlgEquiv.ofCommutes (eL.symm.trans (σ.toRingEquiv.trans eL)) fun r ↦ by
    obtain ⟨r₀, rfl⟩ := eK.surjective r
    change eL (σ (eL.symm (algebraMap K₂ L₂ (eK r₀)))) = algebraMap K₂ L₂ (eK r₀)
    have h1 : algebraMap K₂ L₂ (eK r₀) = eL (algebraMap K₁ L₁ r₀) := RingHom.congr_fun hcomm r₀
    rw [h1, eL.symm_apply_apply, σ.commutes]
  invFun τ := AlgEquiv.ofCommutes (eL.trans (τ.toRingEquiv.trans eL.symm)) fun r ↦ by
    change eL.symm (τ (eL (algebraMap K₁ L₁ r))) = algebraMap K₁ L₁ r
    have h1 : algebraMap K₂ L₂ (eK r) = eL (algebraMap K₁ L₁ r) := RingHom.congr_fun hcomm r
    rw [← h1, τ.commutes, h1, eL.symm_apply_apply]
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' _ _ := by ext x; simp

private theorem isGalois_of_ringEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    [IsGalois K₁ L₁] [FiniteDimensional K₁ L₁] [FiniteDimensional K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    (hfin : Module.finrank K₂ L₂ = Module.finrank K₁ L₁) :
    IsGalois K₂ L₂ := by
  refine IsGalois.of_card_aut_eq_finrank K₂ L₂ ?_
  rw [← Nat.card_congr (galEquivOfRingEquiv eK eL hcomm).toEquiv,
    IsGalois.card_aut_eq_finrank K₁ L₁, hfin]

private theorem isAbelianGalois_of_ringEquiv {K₁ K₂ L₁ L₂ : Type*}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    [IsAbelianGalois K₁ L₁] [FiniteDimensional K₁ L₁] [FiniteDimensional K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp (eK : K₁ →+* K₂) = (eL : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    (hfin : Module.finrank K₂ L₂ = Module.finrank K₁ L₁) :
    IsAbelianGalois K₂ L₂ := by
  have _ : IsGalois K₂ L₂ := isGalois_of_ringEquiv eK eL hcomm hfin
  let eGal := galEquivOfRingEquiv eK eL hcomm
  have _ : IsMulCommutative Gal(L₂/K₂) := ⟨⟨fun σ τ ↦ by
    obtain ⟨σ₀, rfl⟩ := eGal.surjective σ; obtain ⟨τ₀, rfl⟩ := eGal.surjective τ
    rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm σ₀ τ₀]⟩⟩
  exact ⟨⟩

private theorem exists_typeZero_fieldEquiv (k : Type*) [Field k] [NumberField k] :
    ∃ (k₀ : Type) (_ : Field k₀) (_ : NumberField k₀), Nonempty (k ≃+* k₀) := by
  let ι₀ : k →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let k₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := ι₀.fieldRange
  have _ : FiniteDimensional ℚ k₀ := Module.Finite.equiv ι₀.equivFieldRange.toLinearEquiv
  exact ⟨k₀, inferInstance, ⟨⟩, ⟨ι₀.equivFieldRange.toRingEquiv⟩⟩

private theorem exists_typeZero_extension (k L : Type*) [Field k] [Field L]
    [NumberField k] [NumberField L] [Algebra k L] :
    ∃ (k₀ L₀ : Type) (_ : Field k₀) (_ : Field L₀) (_ : NumberField k₀) (_ : NumberField L₀)
      (_ : Algebra k₀ L₀) (eK : k ≃+* k₀) (eL : L ≃+* L₀),
      (algebraMap k₀ L₀).comp (eK : k →+* k₀) = (eL : L →+* L₀).comp (algebraMap k L) ∧
        Module.finrank k₀ L₀ = Module.finrank k L := by
  let ιL : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L_alg : IntermediateField ℚ (AlgebraicClosure ℚ) := ιL.fieldRange
  have _ : FiniteDimensional ℚ L_alg := Module.Finite.equiv ιL.equivFieldRange.toLinearEquiv
  have _ : NumberField L_alg := ⟨⟩
  let ιk := ιL.comp (IsScalarTower.toAlgHom ℚ k L)
  let k_alg : IntermediateField ℚ (AlgebraicClosure ℚ) := ιk.fieldRange
  have _ : FiniteDimensional ℚ k_alg := Module.Finite.equiv ιk.equivFieldRange.toLinearEquiv
  have _ : NumberField k_alg := ⟨⟩
  have hk_le_L : k_alg ≤ L_alg := by rintro x ⟨y, rfl⟩; exact ⟨algebraMap k L y, rfl⟩
  let _ : Algebra k_alg L_alg := (IntermediateField.inclusion hk_le_L).toAlgebra
  have _ : IsScalarTower ℚ k_alg L_alg := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eK : k ≃+* k_alg := ιk.equivFieldRange.toRingEquiv
  let eL : L ≃+* L_alg := ιL.equivFieldRange.toRingEquiv
  exact ⟨k_alg, L_alg, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    eK, eL, rfl, finrank_eq_of_ringEquiv eK eL⟩

/-- Any $\mathbb{Z}_p$-extension of a number field $k$ ramifies at some finite prime of $k$ at
some finite layer $K_r$. -/
theorem exists_ramifiedPrime_of_isZpExtension {p : ℕ} [hp : Fact p.Prime] {k K : Type*}
    [Field k] [Field K] [NumberField k] [Algebra k K] [IsZpExtension p k K] :
    ∃ v : HeightOneSpectrum (𝓞 k),
      ∃ (r : ℕ) (Q : Ideal (𝓞 (zpLayer p k K r))) (_ : Q.IsPrime),
        Q.LiesOver v.asIdeal ∧ ¬ Algebra.IsUnramifiedAt (𝓞 k) Q := by
  by_contra! h_unr
  obtain ⟨k', _, _, ⟨e_k'⟩⟩ := exists_typeZero_fieldEquiv k
  let r : ℕ := classNumber k'
  have hr_lt : classNumber k' < p ^ r := Nat.lt_pow_self hp.out.one_lt
  let L := zpLayer p k K r
  have _ : FiniteDimensional k L := finiteDimensional_zpLayer p k K r
  have _ : FiniteDimensional ℚ L := Module.Finite.trans k L
  have _ : NumberField L := ⟨⟩
  have hunr_kL : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal := fun w ↦
    h_unr ⟨w.asIdeal.under (𝓞 k), w.isPrime.under (𝓞 k), heightOneSpectrum_under_ne_bot w⟩
      r w.asIdeal w.isPrime ⟨rfl⟩
  have _ : IsGalois k L := isGalois_zpLayer p k K r
  have _ : IsMulCommutative Gal(L/k) := ⟨⟨fun σ τ ↦ by
    obtain ⟨e⟩ := nonempty_galoisZpLayerMulEquiv p k K r
    exact e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have _ : IsAbelianGalois k L := ⟨⟩
  have hinf_kL : IsUnramifiedAtInfinitePlaces k L := by
    by_cases hp2 : p = 2
    · subst hp2; exact isUnramifiedAtInfinitePlaces_zpLayer_base r
    · exact IsUnramifiedAtInfinitePlaces_of_odd_finrank
        (finrank_zpLayer p k K r ▸ (hp.out.odd_of_ne_two hp2).pow)
  obtain ⟨k₀, L₀, _, _, _, _, _, eK, eL, hcomm, hfin⟩ := exists_typeZero_extension k L
  have hk_class : classNumber k₀ = classNumber k' := (eK.symm.trans e_k').classNumber_eq
  have hunr_L₀ := isUnramifiedAt_of_square_ringEquiv eK eL hcomm hunr_kL
  have hinf_L₀ : IsUnramifiedAtInfinitePlaces k₀ L₀ :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv eK eL hcomm (h := hinf_kL)
  have _ : FiniteDimensional k₀ L₀ :=
    Module.finite_of_finrank_pos (hfin ▸ finrank_zpLayer p k K r ▸ pow_pos hp.out.pos r)
  have _ : Algebra.IsAlgebraic k₀ L₀ := Algebra.IsAlgebraic.of_finite k₀ L₀
  have _ : Algebra.IsSeparable k₀ L₀ := inferInstance
  have _ : IsAbelianGalois k₀ L₀ := isAbelianGalois_of_ringEquiv eK eL hcomm hfin
  let ι_sep : L₀ →ₐ[k₀] SeparableClosure k₀ := IsSepClosed.lift
  have hdeg_le := IntermediateField.finrank_le_of_le_right
    ((fieldRange_le_hilbertClassField_iff ι_sep).mpr ⟨hunr_L₀, hinf_L₀⟩)
  rw [finrank_hilbertClassField, ← ι_sep.equivFieldRange.toLinearEquiv.finrank_eq,
    hfin, finrank_zpLayer, hk_class] at hdeg_le
  exact (not_le_of_gt hr_lt) hdeg_le

end RamifiedPrime

/-! ### 3. Fukuda's 2-rank stabilization theorem -/

section Stabilization

private theorem not_isUnramifiedAt_base_of_not_isUnramifiedAt_intermediate
    {k k₀ E : Type*} [Field k] [Field k₀] [Field E] [NumberField k] [NumberField k₀]
    [NumberField E] [Algebra k k₀] [Algebra k₀ E] [Algebra k E] [IsScalarTower k k₀ E]
    [IsGalois k E] [IsGalois k₀ E] {Q : Ideal (𝓞 E)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hnot : ¬ Algebra.IsUnramifiedAt (𝓞 k₀) Q) : ¬ Algebra.IsUnramifiedAt (𝓞 k) Q := by
  intro hunr
  have _ : Q.IsMaximal := HeightOneSpectrum.isMaximal ⟨Q, inferInstance, hQ⟩
  have hbot : Q.inertia Gal(E/k) = ⊥ :=
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(E/k)) Q).mp hunr
  have hram1 : Q.ramificationIdx (𝓞 k) = 1 := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 k) Gal(E/k) Q, hbot, Subgroup.card_bot]
  have _ : Algebra.IsIntegral (𝓞 k) (𝓞 k₀) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  have _ : Algebra.IsIntegral (𝓞 k₀) (𝓞 E) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  have _ : (Q.under (𝓞 k₀)).IsPrime := Ideal.IsPrime.under (𝓞 k₀) Q
  have htower := Ideal.ramificationIdx_tower (R := 𝓞 k) (S := 𝓞 k₀) (T := 𝓞 E)
    (Q.under (𝓞 k₀)) Q
  rw [hram1] at htower
  have hram_k0 : Q.ramificationIdx (𝓞 k₀) = 1 := (mul_eq_one.mp htower.symm).2
  have hbot_k0 : Q.inertia Gal(E/k₀) = ⊥ :=
    Subgroup.card_eq_one.mp
      ((Ideal.card_inertia_eq_ramificationIdx (𝓞 k₀) Gal(E/k₀) Q).trans hram_k0)
  exact hnot ((Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(E/k₀)) Q).mpr hbot_k0)

private theorem isUnramifiedAt_intermediate_of_ramificationIdx_eq_one
    {E M H : Type*} [Field E] [Field M] [Field H] [NumberField E] [NumberField M]
    [NumberField H] [Algebra E M] [Algebra M H] [Algebra E H] [IsScalarTower E M H]
    [IsGalois E M] {w : Ideal (𝓞 M)} [w.IsPrime] (hw : w ≠ ⊥)
    {Q : Ideal (𝓞 H)} [Q.IsPrime] [Q.LiesOver w]
    (hram : Q.ramificationIdx (𝓞 E) = Q.ramificationIdx (𝓞 M)) :
    Algebra.IsUnramifiedAt (𝓞 E) w := by
  have _ : w.IsMaximal := HeightOneSpectrum.isMaximal ⟨w, inferInstance, hw⟩
  have _ : Algebra.IsIntegral (𝓞 E) (𝓞 M) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  have _ : Algebra.IsIntegral (𝓞 M) (𝓞 H) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  have htower := Ideal.ramificationIdx_tower (R := 𝓞 E) (S := 𝓞 M) (T := 𝓞 H) w Q
  have hQ_pos : 0 < Q.ramificationIdx (𝓞 M) := by
    have _ : IsNoetherianRing (Localization.AtPrime Q ⧸
        (Q.under (𝓞 M)).map (algebraMap (𝓞 M) (Localization.AtPrime Q))) := inferInstance
    exact Ideal.ramificationIdx_pos (R := 𝓞 M) (q := Q)
  have hw_ram : w.ramificationIdx (𝓞 E) = 1 := by
    have hmul : w.ramificationIdx (𝓞 E) * Q.ramificationIdx (𝓞 M) =
        1 * Q.ramificationIdx (𝓞 M) := by rw [one_mul, ← htower, hram]
    exact Nat.mul_right_cancel hQ_pos hmul
  have hbot : w.inertia Gal(M/E) = ⊥ :=
    Subgroup.card_eq_one.mp
      ((Ideal.card_inertia_eq_ramificationIdx (𝓞 E) Gal(M/E) w).trans hw_ram)
  exact (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(M/E)) w).mpr hbot

private theorem cyclic_zpowers_eq_of_card_eq {C : Type*} [Group C] [Finite C] {d : ℕ}
    {c : C} (hc : Subgroup.zpowers c = ⊤) (hc_ord : orderOf c = 2 ^ d)
    {H : Subgroup C} {j : ℕ} (hj : j ≤ d) (hcard : Nat.card H = 2 ^ (d - j)) :
    H = Subgroup.zpowers (c ^ (2 ^ j)) := by
  have hpow_le : H ≤ Subgroup.zpowers (c ^ (2 ^ j)) := by
    intro h hh
    have hord_h : h ^ (2 ^ (d - j)) = 1 := by
      have h1 : (⟨h, hh⟩ : H) ^ (2 ^ (d - j)) = 1 := by
        have _ : Fintype H := Fintype.ofFinite H
        rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      exact congrArg Subtype.val h1
    have hmem : h ∈ Subgroup.zpowers c := hc ▸ Subgroup.mem_top h
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hm1 : c ^ (m * ((2 ^ (d - j) : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, zpow_natCast]; exact hord_h
    have hdvd : ((2 ^ d : ℕ) : ℤ) ∣ m * ((2 ^ (d - j) : ℕ) : ℤ) := by
      rw [← hc_ord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hm1
    have hd_split : ((2 ^ d : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) * ((2 ^ (d - j) : ℕ) : ℤ) := by
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' hj] : 2 ^ d = 2 ^ j * 2 ^ (d - j))
    rw [hd_split, mul_comm ((2 ^ j : ℕ) : ℤ), mul_comm m] at hdvd
    obtain ⟨q, hq⟩ := Int.dvd_of_mul_dvd_mul_left
      (Int.natCast_ne_zero.mpr (Nat.two_pow_pos (d - j)).ne') hdvd
    refine Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, ← hq]
  have hord_pow : orderOf (c ^ (2 ^ j)) = 2 ^ (d - j) := by
    rw [orderOf_pow' c (pow_ne_zero j two_ne_zero), hc_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow 2 hj)]
    exact Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos j) (by rw [← pow_add, Nat.sub_add_cancel hj])
  refine SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hpow_le ?_)
  rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe, Nat.card_zpowers, hord_pow, hcard]

private theorem twoRank_classGroup_eq_of_algEquiv {A B : Type*} [Field A] [Field B]
    (e : A ≃+* B) :
    ClassGroup.twoRank (𝓞 A) = ClassGroup.twoRank (𝓞 B) :=
  ClassGroup.twoRank_eq_of_mulEquiv e.classGroupEquiv

private theorem zpowers_ramified_inter_subgroup {G C : Type*} [Group G] [Group C]
    (X : Subgroup G) (γ : G) (res : G →* C) (hker : res.ker = X)
    {d : ℕ} (hγ_ord : orderOf (res γ) = 2 ^ d) (j : ℕ) (hj : j ≤ d)
    (U : Subgroup G) (hU : U = X ⊔ Subgroup.zpowers (γ ^ (2 ^ j)))
    {g : G} (hg_ord : orderOf g = 2 ^ d)
    (hg_mul : ∀ t : ℕ, ∃ x : X, g ^ t = (x : G) * γ ^ t) :
    Subgroup.zpowers g ⊓ U = Subgroup.zpowers (g ^ (2 ^ j)) := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro u ⟨hku, huU⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hku
    have hk_mod : ∃ r : ℕ, g ^ k = g ^ r := by
      have hk' := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (Nat.two_pow_pos d).ne')
      refine ⟨(k % ((2 ^ d : ℕ) : ℤ)).toNat, ?_⟩
      have hdiv : ((k % ((2 ^ d : ℕ) : ℤ)).toNat : ℤ) +
          ((2 ^ d : ℕ) : ℤ) * (k / ((2 ^ d : ℕ) : ℤ)) = k := by
        rw [Int.toNat_of_nonneg hk', add_comm, Int.mul_ediv_add_emod]
      calc g ^ k
          = g ^ (((k % ((2 ^ d : ℕ) : ℤ)).toNat : ℤ) +
              ((2 ^ d : ℕ) : ℤ) * (k / ((2 ^ d : ℕ) : ℤ))) := by rw [hdiv]
        _ = g ^ (k % ((2 ^ d : ℕ) : ℤ)).toNat *
              (g ^ ((2 ^ d : ℕ) : ℤ)) ^ (k / ((2 ^ d : ℕ) : ℤ)) := by
            rw [zpow_add, zpow_mul, zpow_natCast]
        _ = g ^ (k % ((2 ^ d : ℕ) : ℤ)).toNat := by
            rw [zpow_natCast, ← hg_ord, pow_orderOf_eq_one, one_zpow, mul_one]
    obtain ⟨r, hr⟩ := hk_mod
    rw [hr] at huU ⊢
    obtain ⟨x, hgr⟩ := hg_mul r
    have hγrU : γ ^ r ∈ U := by
      have hxU : (x : G)⁻¹ ∈ U := by
        rw [hU]; exact Subgroup.mem_sup_left (X.inv_mem x.property)
      simpa [hgr] using U.mul_mem hxU huU
    rw [hU] at hγrU
    have hres_mem : res (γ ^ r) ∈ Subgroup.zpowers (res (γ ^ (2 ^ j))) := by
      have hsub : (X ⊔ Subgroup.zpowers (γ ^ (2 ^ j))).map res ≤
          Subgroup.zpowers (res (γ ^ (2 ^ j))) := by
        rw [Subgroup.map_le_iff_le_comap]
        refine sup_le (fun a ha ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
        · rw [← hker] at ha; exact Subgroup.mem_comap.mpr (by rw [ha]; exact Subgroup.one_mem _)
        · exact Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _)
      exact hsub ⟨γ ^ r, hγrU, rfl⟩
    rw [map_pow, map_pow] at hres_mem
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hres_mem
    have hdvd : ((2 ^ d : ℕ) : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) * m - r := by
      rw [← hγ_ord]
      apply orderOf_dvd_iff_zpow_eq_one.mpr
      rw [zpow_sub, zpow_mul, zpow_natCast, hm, zpow_natCast, mul_inv_cancel]
    have h2j_dvd_d : ((2 ^ j : ℕ) : ℤ) ∣ ((2 ^ d : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hj
    have h2j_dvd_r : (2 ^ j : ℕ) ∣ r := by
      have h1 : ((2 ^ j : ℕ) : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) * m - r := h2j_dvd_d.trans hdvd
      have h2 : ((2 ^ j : ℕ) : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) * m := dvd_mul_right _ _
      exact_mod_cast (by simpa using h2.sub h1 : ((2 ^ j : ℕ) : ℤ) ∣ (r : ℤ))
    obtain ⟨q, hq⟩ := h2j_dvd_r
    rw [hq, pow_mul]
    exact Subgroup.npow_mem_zpowers (g ^ (2 ^ j)) q
  · intro u hu; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    exact Subgroup.mem_zpowers_iff.mpr ⟨((2 ^ j : ℕ) : ℤ) * m, by rw [zpow_mul, zpow_natCast]⟩
  · suffices g ^ (2 ^ j) ∈ U by exact Subgroup.zpowers_le.mpr this
    obtain ⟨x, hxg⟩ := hg_mul (2 ^ j)
    rw [hU, hxg]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left x.property)
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))

private theorem inertia_inter_fixingSubgroup_eq_bot {k₀ E H₂ : Type*} [Field k₀] [Field E]
    [Field H₂] [NumberField k₀] [NumberField E] [NumberField H₂] [Algebra k₀ E] [Algebra E H₂]
    [Algebra k₀ H₂] [IsScalarTower k₀ E H₂] [IsGalois k₀ H₂]
    (hH₂_unr : ∀ w : HeightOneSpectrum (𝓞 H₂), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (Q : HeightOneSpectrum (𝓞 H₂)) :
    let E_H : IntermediateField k₀ H₂ := (IsScalarTower.toAlgHom k₀ E H₂).fieldRange
    Q.asIdeal.inertia Gal(H₂/k₀) ⊓ E_H.fixingSubgroup = ⊥ ∧
      Q.asIdeal.ramificationIdx (𝓞 k₀) = (Q.asIdeal.under (𝓞 E)).ramificationIdx (𝓞 k₀) := by
  intro E_H
  have _ : FiniteDimensional k₀ H₂ := Module.Finite.of_restrictScalars_finite ℚ k₀ H₂
  have _ : FiniteDimensional E H₂ := Module.Finite.of_restrictScalars_finite k₀ E H₂
  have _ : IsGalois E H₂ := IsGalois.tower_top_of_isGalois k₀ E H₂
  have _ : Q.asIdeal.IsMaximal := Q.isMaximal
  have hbot : Q.asIdeal.inertia Gal(H₂/E) = ⊥ :=
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(H₂/E)) Q.asIdeal).mp
      (hH₂_unr Q)
  constructor
  · rw [Subgroup.eq_bot_iff_forall]
    intro σ ⟨hσI, hσF⟩
    let τ : Gal(H₂/E) := AlgEquiv.ofCommutes σ.toRingEquiv fun r ↦ hσF ⟨algebraMap E H₂ r, r, rfl⟩
    have hτI : τ ∈ Q.asIdeal.inertia Gal(H₂/E) := Ideal.mem_inertia.mpr fun a ↦
      Ideal.mem_inertia.mp hσI a
    rw [hbot, Subgroup.mem_bot] at hτI
    exact AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun hτI x
  · have hQ_unr : Q.asIdeal.ramificationIdx (𝓞 E) = 1 := by
      rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 E) Gal(H₂/E) Q.asIdeal, hbot,
        Subgroup.card_bot]
    have _ : Algebra.IsIntegral (𝓞 k₀) (𝓞 E) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
    have _ : Algebra.IsIntegral (𝓞 E) (𝓞 H₂) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
    have _ : (Q.asIdeal.under (𝓞 E)).IsPrime := Ideal.IsPrime.under (𝓞 E) Q.asIdeal
    rw [Ideal.ramificationIdx_tower (R := 𝓞 k₀) (S := 𝓞 E) (T := 𝓞 H₂)
      (Q.asIdeal.under (𝓞 E)) Q.asIdeal, hQ_unr, mul_one]

private theorem inertia_eq_zpowers_of_ramified {k₀ E H₂ : Type*} [Field k₀] [Field E] [Field H₂]
    [NumberField k₀] [NumberField E] [NumberField H₂] [Algebra k₀ E] [Algebra E H₂]
    [Algebra k₀ H₂] [IsScalarTower k₀ E H₂] [IsGalois k₀ H₂]
    (hH₂_unr : ∀ w : HeightOneSpectrum (𝓞 H₂), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    {d : ℕ} (hcard_E : Nat.card Gal(E/k₀) = 2 ^ d) {c₀ : Gal(E/k₀)}
    (hc₀_ord : orderOf c₀ = 2 ^ d) (res : Gal(H₂/k₀) →* Gal(E/k₀))
    (hker : res.ker = ((IsScalarTower.toAlgHom k₀ E H₂).fieldRange).fixingSubgroup)
    (Q : HeightOneSpectrum (𝓞 H₂)) (hQ_ram : Q.asIdeal.ramificationIdx (𝓞 k₀) = 2 ^ d) :
    ∃ g : Gal(H₂/k₀), g ∈ Q.asIdeal.inertia Gal(H₂/k₀) ∧ res g = c₀ ∧ orderOf g = 2 ^ d ∧
      Q.asIdeal.inertia Gal(H₂/k₀) = Subgroup.zpowers g := by
  let I := Q.asIdeal.inertia Gal(H₂/k₀)
  let X := ((IsScalarTower.toAlgHom k₀ E H₂).fieldRange).fixingSubgroup
  have hIX : I ⊓ X = ⊥ := (inertia_inter_fixingSubgroup_eq_bot hH₂_unr Q).1
  have hI_card : Nat.card I = 2 ^ d := by
    rw [Ideal.card_inertia_eq_ramificationIdx (𝓞 k₀) Gal(H₂/k₀) Q.asIdeal, hQ_ram]
  let f : I →* Gal(E/k₀) := res.comp I.subtype
  have hf_inj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨σ, hσI⟩ hσ ↦ by
    have hσX : σ ∈ X := by
      change σ ∈ ((IsScalarTower.toAlgHom k₀ E H₂).fieldRange).fixingSubgroup
      rw [← hker]; exact hσ
    have hmem : σ ∈ I ⊓ X := ⟨hσI, hσX⟩
    rw [hIX, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have _ : Finite Gal(H₂/k₀) := inferInstance
  have _ : Fintype I := Fintype.ofFinite I
  have _ : Fintype Gal(E/k₀) := Fintype.ofFinite Gal(E/k₀)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hI_card, hcard_E]⟩
  obtain ⟨⟨g, hgI⟩, hg_eq⟩ := hf_bij.2 c₀
  have hg_res : res g = c₀ := hg_eq
  have hg_ord_pow : g ^ (2 ^ d) = 1 := by
    have hmem_I : g ^ (2 ^ d) ∈ I := I.pow_mem hgI _
    have hmem_X : g ^ (2 ^ d) ∈ X := by
      change g ^ (2 ^ d) ∈ ((IsScalarTower.toAlgHom k₀ E H₂).fieldRange).fixingSubgroup
      rw [← hker, MonoidHom.mem_ker, map_pow, hg_res, ← hc₀_ord, pow_orderOf_eq_one]
    have hmem : g ^ (2 ^ d) ∈ I ⊓ X := ⟨hmem_I, hmem_X⟩
    rwa [hIX, Subgroup.mem_bot] at hmem
  have hg_ord : orderOf g = 2 ^ d := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hg_ord_pow) ?_
    rw [← hc₀_ord, ← hg_res]; exact orderOf_map_dvd res g
  have hI_eq : I = Subgroup.zpowers g := by
    refine SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
      (Subgroup.zpowers_le.mpr hgI) ?_).symm
    rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe, Nat.card_zpowers, hg_ord, hI_card]
  exact ⟨g, hgI, hg_res, hg_ord, hI_eq⟩

private theorem card_inertia_inter_fixingSubgroup {k₀ H₂ : Type*} [Field k₀] [Field H₂]
    [NumberField k₀] [NumberField H₂] [Algebra k₀ H₂] [IsGalois k₀ H₂]
    (F : IntermediateField k₀ H₂) (Q : HeightOneSpectrum (𝓞 H₂)) :
    Q.asIdeal.ramificationIdx (𝓞 F) =
      Nat.card ↥(Q.asIdeal.inertia Gal(H₂/k₀) ⊓ F.fixingSubgroup) := by
  have _ : FiniteDimensional k₀ H₂ := Module.Finite.of_restrictScalars_finite ℚ k₀ H₂
  have _ : FiniteDimensional F H₂ := Module.Finite.of_restrictScalars_finite k₀ F H₂
  have _ : Q.asIdeal.IsMaximal := Q.isMaximal
  have _ : IsGalois F H₂ := IsGalois.tower_top_of_isGalois k₀ F H₂
  let eF := IntermediateField.fixingSubgroupEquiv F
  have hmap : (Q.asIdeal.inertia Gal(H₂/F)).map eF.symm.toMonoidHom =
      (Q.asIdeal.inertia Gal(H₂/k₀)).subgroupOf F.fixingSubgroup := by
    ext ⟨σ, hσF⟩
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨τ, hτI, hτσ⟩
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mk, Ideal.mem_inertia]
      intro x
      have hτ_eq : τ = eF ⟨σ, hσF⟩ := by
        have := congrArg eF hτσ; simpa using this
      rw [hτ_eq] at hτI
      exact Ideal.mem_inertia.mp hτI x
    · intro hσI
      refine ⟨eF ⟨σ, hσF⟩, Ideal.mem_inertia.mpr fun x ↦ ?_, by simp⟩
      exact Ideal.mem_inertia.mp hσI x
  have hcard1 : Nat.card ↥(Q.asIdeal.inertia Gal(H₂/F)) =
      Nat.card ↥((Q.asIdeal.inertia Gal(H₂/F)).map eF.symm.toMonoidHom) :=
    Nat.card_congr (Equiv.Set.image eF.symm _ eF.symm.injective)
  rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) Gal(H₂/F) Q.asIdeal, hcard1, hmap,
    ← Subgroup.subgroupOf_map_subtype]
  exact Nat.card_congr
    (Equiv.Set.image F.fixingSubgroup.subtype _ F.fixingSubgroup.subtype_injective)

private theorem finrank_zpLayer_of_tower {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsZpExtension 2 k K] (n₀ j : ℕ)
    [Algebra (zpLayer 2 k K n₀) (zpLayer 2 k K (n₀ + j))]
    [IsScalarTower k (zpLayer 2 k K n₀) (zpLayer 2 k K (n₀ + j))] :
    Module.finrank (zpLayer 2 k K n₀) (zpLayer 2 k K (n₀ + j)) = 2 ^ j := by
  have _ : FiniteDimensional k (zpLayer 2 k K n₀) := finiteDimensional_zpLayer 2 k K n₀
  have _ : FiniteDimensional k (zpLayer 2 k K (n₀ + j)) := finiteDimensional_zpLayer 2 k K (n₀ + j)
  have _ : FiniteDimensional (zpLayer 2 k K n₀) (zpLayer 2 k K (n₀ + j)) :=
    Module.Finite.of_restrictScalars_finite k _ _
  have _ : Module.Free (zpLayer 2 k K n₀) (zpLayer 2 k K (n₀ + j)) :=
    Module.Free.of_divisionRing _ _
  have hmul := Module.finrank_mul_finrank k (zpLayer 2 k K n₀) (zpLayer 2 k K (n₀ + j))
  rw [finrank_zpLayer, finrank_zpLayer, pow_add] at hmul
  exact mul_left_cancel₀ (pow_ne_zero n₀ two_ne_zero) hmul

private theorem card_fixingSubgroup_mul_finrank {k₀ E : Type*} [Field k₀] [Field E] [Algebra k₀ E]
    [FiniteDimensional k₀ E] [IsGalois k₀ E] (F : IntermediateField k₀ E) :
    Module.finrank k₀ F * Nat.card F.fixingSubgroup = Module.finrank k₀ E := by
  have _ : IsGalois F E := IsGalois.tower_top_of_isGalois k₀ F E
  rw [← IntermediateField.finrank_fixedField_eq_card, IntermediateField.fixedField_fixingSubgroup]
  exact Module.finrank_mul_finrank k₀ F E

private lemma numberField_of_finite {A B : Type*} [Field A] [Field B] [NumberField A] [Algebra A B]
    [FiniteDimensional A B] : NumberField B :=
  have _ : CharZero B :=
    ⟨fun m n h ↦ CharZero.cast_injective ((algebraMap A B).injective (by simpa using h))⟩
  have _ : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : FiniteDimensional ℚ B := Module.Finite.trans A B
  ⟨⟩

private theorem twoRank_intermediate_embed_H₂_F {k₀ E : Type*} (H₂ H₂_F : Type) [Field k₀]
    [Field E] [Field H₂] [Field H₂_F] [NumberField k₀] [NumberField E] [NumberField H₂]
    [NumberField H₂_F] [Algebra k₀ E] [Algebra E H₂] [Algebra k₀ H₂]
    [IsGalois k₀ H₂] {F : IntermediateField k₀ E}
    [Algebra F H₂_F] [IsAbelianGalois F H₂_F]
    (hH₂_F_unr : ∀ w : HeightOneSpectrum (𝓞 H₂_F), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (F_H : IntermediateField k₀ H₂) (e_F_H : F ≃ₐ[k₀] F_H)
    (hF_H_spec : ∀ x : F, (e_F_H x : H₂) = algebraMap E H₂ (x : E))
    (K_j : Subgroup Gal(H₂/k₀)) (M_j : IntermediateField F_H H₂)
    (hMj_fixed : ∀ z : H₂, (∀ σ ∈ K_j, σ z = z) → z ∈ M_j)
    (hK_le_ker : ∀ {φ_H : IntermediateField F_H H₂} [IsAbelianGalois F_H φ_H],
      (∀ w : HeightOneSpectrum (𝓞 φ_H), Algebra.IsUnramifiedAt (𝓞 F_H) w.asIdeal) →
      K_j ≤ ((AlgEquiv.restrictNormalHom φ_H).comp
        (IntermediateField.fixingSubgroupEquiv F_H).toMonoidHom).ker.map
          F_H.fixingSubgroup.subtype)
    (φ : H₂_F →ₐ[F] H₂) (z : H₂_F) : φ z ∈ M_j := by
  have _ : FiniteDimensional k₀ H₂ := Module.Finite.of_restrictScalars_finite ℚ k₀ H₂
  have _ : FiniteDimensional k₀ F := Module.Finite.of_restrictScalars_finite ℚ k₀ F
  have _ : NumberField F := numberField_of_finite (A := k₀)
  have _ : FiniteDimensional F_H H₂ := Module.Finite.of_restrictScalars_finite k₀ F_H H₂
  have _ : IsGalois F_H H₂ := IsGalois.tower_top_of_isGalois k₀ F_H H₂
  have _ : FiniteDimensional k₀ F_H := Module.Finite.equiv e_F_H.toLinearEquiv
  have _ : NumberField F_H := numberField_of_finite (A := k₀)
  let φ_H : IntermediateField F_H H₂ :=
    { carrier := Set.range φ
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul φ a b⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add φ a b⟩
      zero_mem' := ⟨0, map_zero φ⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ φ a⟩
      algebraMap_mem' := fun x ↦ ⟨algebraMap F H₂_F (e_F_H.symm x), by
        rw [φ.commutes]; change algebraMap E H₂ ((e_F_H.symm x : F) : E) = _
        rw [← hF_H_spec (e_F_H.symm x), e_F_H.apply_symm_apply]; rfl⟩ }
  let e_φ : H₂_F ≃+* φ_H :=
    { toFun := fun w ↦ ⟨φ w, w, rfl⟩
      invFun := fun w ↦ Classical.choose w.property
      left_inv := fun w ↦ φ.injective (Classical.choose_spec (⟨w, rfl⟩ : φ w ∈ φ_H))
      right_inv := fun w ↦ Subtype.ext (Classical.choose_spec w.property)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _) }
  have hcomm_φ : (algebraMap F_H φ_H).comp (e_F_H.toRingEquiv : F →+* F_H) =
      (e_φ : H₂_F →+* φ_H).comp (algebraMap F H₂_F) :=
    RingHom.ext fun w ↦ Subtype.ext <| by
      change (e_F_H w : H₂) = φ (algebraMap F H₂_F w)
      rw [φ.commutes, hF_H_spec w]; rfl
  have hfin_φ : Module.finrank F_H φ_H = Module.finrank F H₂_F :=
    finrank_eq_of_ringEquiv e_F_H.toRingEquiv e_φ
  have _ : FiniteDimensional F_H φ_H :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom F_H φ_H H₂).toLinearMap
      (RingHom.injective _)
  have _ : NumberField φ_H := numberField_of_finite (A := F_H)
  have _ : IsAbelianGalois F_H φ_H :=
    isAbelianGalois_of_ringEquiv e_F_H.toRingEquiv e_φ hcomm_φ hfin_φ
  have hφ_unr : ∀ w : HeightOneSpectrum (𝓞 φ_H), Algebra.IsUnramifiedAt (𝓞 F_H) w.asIdeal :=
    isUnramifiedAt_of_square_ringEquiv e_F_H.toRingEquiv e_φ hcomm_φ hH₂_F_unr
  have hK_le := hK_le_ker (φ_H := φ_H) hφ_unr
  refine hMj_fixed (φ z) fun σ hσK ↦ ?_
  obtain ⟨u, hu_ker, hu_eq⟩ := hK_le hσK
  have hc := AlgEquiv.restrictNormal_commutes (IntermediateField.fixingSubgroupEquiv F_H u)
    φ_H ⟨φ z, z, rfl⟩
  have hres1 : (IntermediateField.fixingSubgroupEquiv F_H u).restrictNormal φ_H = 1 := hu_ker
  rw [hres1, AlgEquiv.one_apply] at hc
  change φ z = (u : Gal(H₂/k₀)) (φ z) at hc
  have hσu : (u : Gal(H₂/k₀)) = σ := hu_eq
  exact (hσu ▸ hc).symm

private theorem twoRank_intermediate_finish {k₀ E : Type*} (H₂ : Type) [Field k₀] [Field E]
    [Field H₂] [NumberField k₀] [NumberField E] [NumberField H₂] [Algebra k₀ E] [Algebra E H₂]
    [Algebra k₀ H₂] [IsScalarTower k₀ E H₂] [IsGalois k₀ E] [IsGalois k₀ H₂]
    [IsAbelianGalois E H₂]
    (hH₂_univ : ∀ (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M],
      (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) →
      IsUnramifiedAtInfinitePlaces E M → IsPGroup 2 Gal(M/E) → Nonempty (M →ₐ[E] H₂))
    {F : IntermediateField k₀ E} [IsGalois k₀ F] (F_H : IntermediateField k₀ H₂)
    (e_F_H : F ≃ₐ[k₀] F_H) (hF_H_spec : ∀ x : F, (e_F_H x : H₂) = algebraMap E H₂ (x : E))
    (K_j : Subgroup Gal(H₂/k₀))
    (M_j : IntermediateField F_H H₂) [IsAbelianGalois F_H M_j]
    (hMj_fixed : ∀ z : H₂, (∀ σ ∈ K_j, σ z = z) → z ∈ M_j)
    (hMj_unr : ∀ w : HeightOneSpectrum (𝓞 M_j), Algebra.IsUnramifiedAt (𝓞 F_H) w.asIdeal)
    (hMj_inf : IsUnramifiedAtInfinitePlaces F_H M_j) (hMj_p2 : IsPGroup 2 Gal(M_j/F_H))
    (hK_le_ker : ∀ {φ_H : IntermediateField F_H H₂} [IsAbelianGalois F_H φ_H],
      (∀ w : HeightOneSpectrum (𝓞 φ_H), Algebra.IsUnramifiedAt (𝓞 F_H) w.asIdeal) →
      K_j ≤ ((AlgEquiv.restrictNormalHom φ_H).comp
        (IntermediateField.fixingSubgroupEquiv F_H).toMonoidHom).ker.map
          F_H.fixingSubgroup.subtype)
    {Q : Type*} [CommGroup Q] (e_Q : Gal(M_j/F_H) ≃* Q) :
    ClassGroup.twoRank (𝓞 F) = twoRank Q := by
  have _ : FiniteDimensional k₀ H₂ := Module.Finite.of_restrictScalars_finite ℚ k₀ H₂
  have _ : FiniteDimensional k₀ F := Module.Finite.of_restrictScalars_finite ℚ k₀ F
  have _ : NumberField F := numberField_of_finite (A := k₀)
  have _ : FiniteDimensional F_H H₂ := Module.Finite.of_restrictScalars_finite k₀ F_H H₂
  have _ : FiniteDimensional k₀ F_H := Module.Finite.equiv e_F_H.toLinearEquiv
  have _ : NumberField F_H := numberField_of_finite (A := k₀)
  have _ : FiniteDimensional F_H M_j :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom F_H M_j H₂).toLinearMap
      (RingHom.injective _)
  have _ : NumberField M_j := numberField_of_finite (A := F_H)
  let _ : Algebra F M_j := ((algebraMap F_H M_j).comp e_F_H.toRingHom).toAlgebra
  have _ : IsScalarTower ℚ F M_j := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ M_j q = algebraMap F_H M_j (e_F_H (algebraMap ℚ F q))
    simp only [eq_ratCast, map_ratCast]
  have hcomm_FM : (algebraMap F M_j).comp (e_F_H.symm.toRingEquiv : F_H →+* F) =
      (RingEquiv.refl M_j : M_j →+* M_j).comp (algebraMap F_H M_j) :=
    RingHom.ext fun x ↦ by
      change algebraMap F_H M_j (e_F_H (e_F_H.symm x)) = algebraMap F_H M_j x
      rw [e_F_H.apply_symm_apply]
  have _ : FiniteDimensional F M_j := Module.Finite.of_restrictScalars_finite ℚ F M_j
  have hfin_FM : Module.finrank F M_j = Module.finrank F_H M_j :=
    finrank_eq_of_ringEquiv e_F_H.symm.toRingEquiv (RingEquiv.refl M_j)
  have _ : IsAbelianGalois F M_j :=
    isAbelianGalois_of_ringEquiv e_F_H.symm.toRingEquiv (RingEquiv.refl M_j) hcomm_FM hfin_FM
  have hMj_unr' : ∀ w : HeightOneSpectrum (𝓞 M_j), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal :=
    isUnramifiedAt_of_square_ringEquiv e_F_H.symm.toRingEquiv (RingEquiv.refl M_j) hcomm_FM hMj_unr
  have hMj_inf' : IsUnramifiedAtInfinitePlaces F M_j :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv e_F_H.symm.toRingEquiv (RingEquiv.refl M_j) hcomm_FM
      (h := hMj_inf)
  let e_Gal_M : Gal(M_j/F_H) ≃* Gal(M_j/F) :=
    galEquivOfRingEquiv e_F_H.symm.toRingEquiv (RingEquiv.refl M_j) hcomm_FM
  have hMj_p2' : IsPGroup 2 Gal(M_j/F) := by
    obtain ⟨p_pow, hp_pow⟩ := isPGroup_iff_card_dvd_pow.mp hMj_p2
    exact isPGroup_iff_card_dvd_pow.mpr ⟨p_pow, by rwa [← Nat.card_congr e_Gal_M.toEquiv]⟩
  obtain ⟨H₂_F, _, _, _, _, _, _, _, hH₂_F_unr, hH₂_F_inf, hH₂_F_p2, ⟨e_H₂_F_Cl⟩, hH₂_F_univ⟩ :=
    twoHilbertClassField_exists k₀ F
  obtain ⟨ψ⟩ := hH₂_F_univ M_j hMj_unr' hMj_inf' hMj_p2'
  obtain ⟨φ⟩ := exists_compositum_twoHilbert_embedding k₀ E H₂ hH₂_univ F H₂_F
    hH₂_F_unr hH₂_F_inf hH₂_F_p2
  have hφ_mem_Mj : ∀ z : H₂_F, φ z ∈ M_j :=
    twoRank_intermediate_embed_H₂_F H₂ H₂_F hH₂_F_unr F_H e_F_H hF_H_spec K_j M_j hMj_fixed
      hK_le_ker φ
  let φ_M : H₂_F →ₐ[F] M_j :=
    { toFun := fun z ↦ ⟨φ z, hφ_mem_Mj z⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul φ a b)
      map_add' := fun a b ↦ Subtype.ext (map_add φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      commutes' := fun x ↦ Subtype.ext <| by
        change φ (algebraMap F H₂_F x) = ((algebraMap F M_j x : M_j) : H₂)
        rw [φ.commutes]; change algebraMap E H₂ (x : E) = _; rw [← hF_H_spec x]; rfl }
  have _ : FiniteDimensional F H₂_F := Module.Finite.of_injective φ_M.toLinearMap φ_M.injective
  have hfin_le1 : Module.finrank F H₂_F ≤ Module.finrank F M_j :=
    φ_M.toLinearMap.finrank_le_finrank_of_injective φ_M.injective
  have hfin_le2 : Module.finrank F M_j ≤ Module.finrank F H₂_F :=
    ψ.toLinearMap.finrank_le_finrank_of_injective ψ.injective
  have hφM_bij : Function.Bijective φ_M :=
    ⟨φ_M.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm hfin_le1 hfin_le2) (f := φ_M.toLinearMap)).mp φ_M.injective⟩
  let e_H₂_M : H₂_F ≃ₐ[F] M_j := AlgEquiv.ofBijective φ_M hφM_bij
  let e_Gal_HM : Gal(H₂_F/F) ≃* Gal(M_j/F) :=
    galEquivOfRingEquiv (RingEquiv.refl F) e_H₂_M.toRingEquiv
      (RingHom.ext fun x ↦ (e_H₂_M.commutes x).symm)
  let _ : CommGroup Gal(H₂_F/F) := { mul_comm := IsMulCommutative.is_comm.comm }
  let _ : CommGroup Gal(M_j/F) := { mul_comm := IsMulCommutative.is_comm.comm }
  let _ : CommGroup Gal(M_j/F_H) := { mul_comm := IsMulCommutative.is_comm.comm }
  have h1 : ClassGroup.twoRank (𝓞 F) =
      twoRank (ClassGroup (𝓞 F) ⧸ oddOrderSubgroup _ mul_comm) := by
    rw [twoRank_quotient_oddOrderSubgroup, ClassGroup.twoRank_def, TauCeti.twoRank_def]
  rw [h1]
  refine (twoRank_eq_of_mulEquiv
    ⟨e_H₂_F_Cl.symm.toEquiv, fun a b ↦ e_H₂_F_Cl.symm.map_mul a b⟩).trans ?_
  refine (twoRank_eq_of_mulEquiv ⟨e_Gal_HM.toEquiv, fun a b ↦ e_Gal_HM.map_mul a b⟩).trans ?_
  exact (twoRank_eq_of_mulEquiv
    ⟨e_Gal_M.symm.toEquiv, fun a b ↦ e_Gal_M.symm.map_mul a b⟩).trans
    (twoRank_eq_of_mulEquiv ⟨e_Q.toEquiv, fun a b ↦ e_Q.map_mul a b⟩)

private theorem twoRank_intermediate_eq {k₀ E : Type*} (H₂ : Type) [Field k₀] [Field E] [Field H₂]
    [NumberField k₀] [NumberField E] [NumberField H₂] [Algebra k₀ E] [Algebra E H₂] [Algebra k₀ H₂]
    [IsScalarTower k₀ E H₂] [IsGalois k₀ E] [IsGalois k₀ H₂] [IsAbelianGalois E H₂]
    (hH₂_inf : IsUnramifiedAtInfinitePlaces E H₂) (hH₂_p2 : IsPGroup 2 Gal(H₂/E))
    (hH₂_univ : ∀ (M : Type) [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M],
      (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal) →
      IsUnramifiedAtInfinitePlaces E M → IsPGroup 2 Gal(M/E) → Nonempty (M →ₐ[E] H₂))
    (X : Subgroup Gal(H₂/k₀)) [X.Normal] (hX : ∀ x y : X, x * y = y * x)
    (hX_eq : X = ((IsScalarTower.toAlgHom k₀ E H₂).fieldRange).fixingSubgroup)
    (res : Gal(H₂/k₀) →* Gal(E/k₀)) (hker : res.ker = X) (hsurj : Function.Surjective res)
    (hres_spec : ∀ σ (y : E), algebraMap E H₂ (res σ y) = σ (algebraMap E H₂ y))
    (γ : Gal(H₂/k₀)) {d : ℕ} (hE_finrank : Module.finrank k₀ E = 2 ^ d)
    (hγ_ord : orderOf (res γ) = 2 ^ d) (hγ_gen : Subgroup.zpowers (res γ) = ⊤)
    (hγ_disj : X ⊓ Subgroup.zpowers γ = ⊥)
    (hγ_inert : ∃ Q₀ : HeightOneSpectrum (𝓞 H₂), γ ∈ Q₀.asIdeal.inertia Gal(H₂/k₀))
    (yOf : { Q' : HeightOneSpectrum (𝓞 H₂) // ¬ Algebra.IsUnramifiedAt (𝓞 k₀) Q'.asIdeal } → X)
    (gOf : { Q' : HeightOneSpectrum (𝓞 H₂) // ¬ Algebra.IsUnramifiedAt (𝓞 k₀) Q'.asIdeal } →
      Gal(H₂/k₀))
    (hgOf : ∀ Q', Q'.val.asIdeal.inertia Gal(H₂/k₀) = Subgroup.zpowers (gOf Q') ∧
      orderOf (gOf Q') = 2 ^ d ∧
      ∀ t : ℕ, (gOf Q') ^ t = (nuPow X hX γ t (yOf Q') : Gal(H₂/k₀)) * γ ^ t)
    (Y : Subgroup X) (hY_eq : Y = (conjComm X hX γ).range ⊔ Subgroup.closure (Set.range yOf))
    {j : ℕ} (hj : j ≤ d) (F : IntermediateField k₀ E) [IsGalois k₀ F]
    (hF_fin : Module.finrank k₀ F = 2 ^ j) (hF_inf : IsUnramifiedAtInfinitePlaces F E) :
    let _ : CommGroup X := { mul_comm := hX }
    let _ : (Y.map (nuPow X hX γ (2 ^ j))).Normal := ⟨fun n hn g ↦ by simpa [hX g n] using hn⟩
    ClassGroup.twoRank (𝓞 F) = twoRank (X ⧸ Y.map (nuPow X hX γ (2 ^ j))) := by
  intro _ _
  have hconj : (conjComm X hX γ).range ≤ Y := hY_eq ▸ le_sup_left
  let G := Gal(H₂/k₀)
  let φ_EH : E →ₐ[k₀] H₂ := IsScalarTower.toAlgHom k₀ E H₂
  let E_H : IntermediateField k₀ H₂ := φ_EH.fieldRange
  have _ : FiniteDimensional k₀ H₂ := Module.Finite.of_restrictScalars_finite ℚ k₀ H₂
  have _ : FiniteDimensional k₀ E := Module.Finite.of_restrictScalars_finite ℚ k₀ E
  have _ : FiniteDimensional k₀ F := Module.Finite.of_restrictScalars_finite ℚ k₀ F
  have _ : NumberField F := numberField_of_finite (A := k₀)
  let F_H : IntermediateField k₀ H₂ := F.map φ_EH
  let e_F_H : F ≃ₐ[k₀] F_H :=
    { toFun := fun x ↦ ⟨φ_EH x.val, x.val, x.property, rfl⟩
      invFun := fun y ↦ ⟨Classical.choose y.property, (Classical.choose_spec y.property).1⟩
      left_inv := fun x ↦ Subtype.ext <| φ_EH.injective <|
        (Classical.choose_spec (⟨x.val, x.property, rfl⟩ : φ_EH x.val ∈ F_H)).2
      right_inv := fun y ↦ Subtype.ext <| (Classical.choose_spec y.property).2
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ_EH _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ_EH _ _)
      map_smul' := fun r x ↦ Subtype.ext (by
        change φ_EH (r • x.val) = r • φ_EH x.val
        simp [Algebra.smul_def, φ_EH.commutes]) }
  have _ : FiniteDimensional k₀ F_H := Module.Finite.equiv e_F_H.toLinearEquiv
  have _ : NumberField F_H := numberField_of_finite (A := k₀)
  let U_j : Subgroup G := F_H.fixingSubgroup
  have hFH_le_EH : F_H ≤ E_H := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hX_le_Uj : X ≤ U_j := hX_eq ▸ IntermediateField.fixingSubgroup_antitone hFH_le_EH
  have hUj_map : U_j.map res = F.fixingSubgroup := by
    ext τ
    rw [Subgroup.mem_map, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨σ, hσU, rfl⟩ y hy
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσU
      exact φ_EH.injective ((hres_spec σ y).trans (hσU (φ_EH y) ⟨y, hy, rfl⟩))
    · intro hτ
      obtain ⟨σ, hσ⟩ := hsurj τ
      refine ⟨σ, (IntermediateField.mem_fixingSubgroup_iff F_H σ).mpr ?_, hσ⟩
      rintro _ ⟨y, hy, rfl⟩
      change σ (algebraMap E H₂ y) = algebraMap E H₂ y
      rw [← hres_spec σ y, hσ, hτ y hy]
  have h_Uj_card : Nat.card (U_j.map res) = 2 ^ (d - j) := by
    rw [hUj_map]
    have hmul := card_fixingSubgroup_mul_finrank F
    rw [hF_fin, hE_finrank, show 2 ^ d = 2 ^ j * 2 ^ (d - j) from by
      rw [← pow_add, Nat.add_sub_cancel' hj]] at hmul
    exact mul_left_cancel₀ (pow_ne_zero j two_ne_zero) hmul
  have hUj_map_eq : U_j.map res = Subgroup.zpowers (res (γ ^ (2 ^ j))) :=
    (map_pow res γ (2 ^ j)).symm ▸ cyclic_zpowers_eq_of_card_eq hγ_gen hγ_ord hj h_Uj_card
  have hUj_eq : U_j = X ⊔ Subgroup.zpowers (γ ^ (2 ^ j)) := by
    refine le_antisymm ?_ (sup_le hX_le_Uj (Subgroup.zpowers_le.mpr ?_))
    · intro u huU
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hUj_map_eq ▸ Subgroup.mem_map_of_mem res huU)
      have hker_mem : u * ((γ ^ (2 ^ j)) ^ m)⁻¹ ∈ X := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
      rw [show u = (u * ((γ ^ (2 ^ j)) ^ m)⁻¹) * (γ ^ (2 ^ j)) ^ m by group]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hker_mem)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩))
    · obtain ⟨u, huU, hu_res⟩ := hUj_map_eq ▸ Subgroup.mem_zpowers (res (γ ^ (2 ^ j)))
      have hker_mem : γ ^ (2 ^ j) * u⁻¹ ∈ X := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hu_res, mul_inv_cancel]
      simpa using U_j.mul_mem (hX_le_Uj hker_mem) huU
  let U₀ : Subgroup G := X ⊔ Subgroup.zpowers (γ ^ (2 ^ j))
  have hU₀ : U_j = U₀ := hUj_eq
  let K_j : Subgroup G :=
    (Y.map (nuPow X hX γ (2 ^ j))).map X.subtype ⊔ Subgroup.zpowers (γ ^ (2 ^ j))
  have hKj_le_Uj : K_j ≤ U_j :=
    hUj_eq ▸ sup_le (fun _ ⟨y, _, hy⟩ ↦ hy ▸ Subgroup.mem_sup_left y.property) le_sup_right
  let N_j : Subgroup U_j := K_j.subgroupOf U_j
  have hN0 : (K_j.subgroupOf U₀).Normal := map_subtype_nuPow_sup_normal X hX γ Y hconj (2 ^ j)
  have hNj_norm : N_j.Normal :=
    ⟨fun ⟨a, haU⟩ haK ⟨u, huU⟩ ↦
      @Subgroup.Normal.conj_mem _ _ _ hN0 ⟨a, hU₀ ▸ haU⟩ haK ⟨u, hU₀ ▸ huU⟩⟩
  let e_Uj : U_j ≃* Gal(H₂/F_H) := IntermediateField.fixingSubgroupEquiv F_H
  let N_gal : Subgroup Gal(H₂/F_H) := N_j.map e_Uj.toMonoidHom
  have hN_gal_norm : N_gal.Normal :=
    Subgroup.Normal.map hNj_norm e_Uj.toMonoidHom e_Uj.surjective
  have _ : IsGalois F_H H₂ := IsGalois.tower_top_of_isGalois k₀ F_H H₂
  let M_j : IntermediateField F_H H₂ := IntermediateField.fixedField N_gal
  have _ : FiniteDimensional F_H H₂ := Module.Finite.of_restrictScalars_finite k₀ F_H H₂
  have _ : FiniteDimensional F_H M_j :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom F_H M_j H₂).toLinearMap (RingHom.injective _)
  have _ : NumberField M_j := numberField_of_finite (A := F_H)
  have _ : IsGalois F_H M_j := IsGalois.of_fixedField_normal_subgroup N_gal
  have h_q_equiv : Gal(M_j/F_H) ≃* (X ⧸ Y.map (nuPow X hX γ (2 ^ j))) := by
    let _ : (K_j.subgroupOf U₀).Normal := hN0
    let eU : U_j ≃* U₀ := MulEquiv.subgroupCongr hUj_eq
    have heU : N_j.map eU.toMonoidHom = K_j.subgroupOf U₀ := by
      ext ⟨x, hx⟩
      refine ⟨fun ⟨⟨a, _⟩, haN, hae⟩ ↦ ?_, fun hxK ↦ ⟨⟨x, hU₀.symm ▸ hx⟩, hxK, rfl⟩⟩
      have hax : a = x := congrArg (fun f : U₀ ↦ (f : G)) hae
      change a ∈ K_j at haN
      change x ∈ K_j
      exact hax ▸ haN
    exact (IsGalois.normalAutEquivQuotient N_gal).symm.trans
      ((QuotientGroup.congr N_j N_gal e_Uj rfl).symm.trans
        ((QuotientGroup.congr N_j (K_j.subgroupOf U₀) eU heU).trans
          (quotientNuPowEquiv X hX γ Y hconj hγ_disj (2 ^ j)).symm))
  have _ : IsMulCommutative Gal(M_j/F_H) := ⟨⟨fun a b ↦
    h_q_equiv.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have _ : IsAbelianGalois F_H M_j := ⟨⟩
  have hX_p2 : IsPGroup 2 X := by
    let e_EH : E ≃ₐ[k₀] E_H := φ_EH.equivFieldRange
    let φ_X : E_H.fixingSubgroup ≃* Gal(H₂/E) := (IntermediateField.fixingSubgroupEquiv E_H).trans
      (galEquivOfRingEquiv e_EH.symm.toRingEquiv (RingEquiv.refl H₂)
        (RingHom.ext fun z ↦ by
          change algebraMap E H₂ (e_EH.symm z) = algebraMap E_H H₂ z
          exact congrArg Subtype.val (e_EH.apply_symm_apply z)))
    obtain ⟨p_pow, hp_pow⟩ := isPGroup_iff_card_dvd_pow.mp hH₂_p2
    exact isPGroup_iff_card_dvd_pow.mpr ⟨p_pow, by
      rw [Nat.card_congr ((MulEquiv.subgroupCongr hX_eq).trans φ_X).toEquiv]; exact hp_pow⟩
  have hMj_p2 : IsPGroup 2 Gal(M_j/F_H) :=
    hX_p2.of_surjective
      (h_q_equiv.symm.toMonoidHom.comp (QuotientGroup.mk' (Y.map (nuPow X hX γ (2 ^ j)))))
      (h_q_equiv.symm.surjective.comp (QuotientGroup.mk'_surjective _))
  have hMj_inf : IsUnramifiedAtInfinitePlaces F_H M_j := by
    let _ : Algebra F_H E_H := (IntermediateField.inclusion hFH_le_EH).toAlgebra
    have _ : IsScalarTower k₀ F_H E_H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower F_H E_H H₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let e_EEH : E ≃+* E_H := φ_EH.equivFieldRange.toRingEquiv
    have _ : IsUnramifiedAtInfinitePlaces F_H E_H :=
      isUnramifiedAtInfinitePlaces_of_ringEquiv e_F_H.toRingEquiv e_EEH
        (RingHom.ext fun _ ↦ Subtype.ext rfl) (h := hF_inf)
    have _ : IsUnramifiedAtInfinitePlaces E_H H₂ :=
      isUnramifiedAtInfinitePlaces_of_ringEquiv e_EEH (RingEquiv.refl H₂)
        (RingHom.ext fun _ ↦ rfl)
    have _ : IsUnramifiedAtInfinitePlaces F_H H₂ := IsUnramifiedAtInfinitePlaces.trans F_H E_H H₂
    have _ : Algebra.IsAlgebraic M_j H₂ := Algebra.IsAlgebraic.of_finite M_j H₂
    exact IsUnramifiedAtInfinitePlaces.bot F_H M_j H₂
  let M_j_k₀ : IntermediateField k₀ H₂ := M_j.restrictScalars k₀
  have hMj_fix : M_j_k₀.fixingSubgroup = K_j := by
    ext σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun hσ ↦ ?_, fun hσK x hx ↦ ?_⟩
    · have hσU : σ ∈ U_j := (IntermediateField.mem_fixingSubgroup_iff F_H σ).mpr fun x hx ↦
        hσ x (M_j.algebraMap_mem ⟨x, hx⟩)
      have heσ : e_Uj ⟨σ, hσU⟩ ∈ M_j.fixingSubgroup :=
        (IntermediateField.mem_fixingSubgroup_iff M_j (e_Uj ⟨σ, hσU⟩)).mpr fun z hz ↦ hσ z hz
      rw [IntermediateField.fixingSubgroup_fixedField] at heσ
      obtain ⟨⟨a, haU⟩, haK, hae⟩ := heσ
      have hσa : σ = a := congrArg (fun f : U_j ↦ (f : G)) (e_Uj.injective hae.symm)
      exact hσa ▸ haK
    · exact (IntermediateField.mem_fixedField_iff N_gal x).mp hx
        (e_Uj ⟨σ, hKj_le_Uj hσK⟩) ⟨⟨σ, hKj_le_Uj hσK⟩, hσK, rfl⟩
  have hMj_unr : ∀ w : HeightOneSpectrum (𝓞 M_j), Algebra.IsUnramifiedAt (𝓞 F_H) w.asIdeal :=
    fun w ↦ by
    obtain ⟨Q'₀, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 H₂)))
    let Q' : HeightOneSpectrum (𝓞 H₂) :=
      ⟨Q'₀, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q'₀⟩
    have h_inter_le : Q'.asIdeal.inertia G ⊓ U_j ≤ K_j := by
      by_cases hQ_unr : Algebra.IsUnramifiedAt (𝓞 k₀) Q'.asIdeal
      · have _ : Q'.asIdeal.IsMaximal := Q'.isMaximal
        have hbot := (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := G) Q'.asIdeal).mp
          hQ_unr
        rw [hbot, bot_inf_eq]; exact bot_le
      · let Q_sub : { Q' : HeightOneSpectrum (𝓞 H₂) //
            ¬ Algebra.IsUnramifiedAt (𝓞 k₀) Q'.asIdeal } := ⟨Q', hQ_unr⟩
        obtain ⟨hg_inert, hg_ord, hg_mul⟩ := hgOf Q_sub
        rw [hg_inert, zpowers_ramified_inter_subgroup X γ res hker hγ_ord j hj U_j hUj_eq hg_ord
          (fun t ↦ ⟨nuPow X hX γ t (yOf Q_sub), hg_mul t⟩), Subgroup.zpowers_le, hg_mul (2 ^ j)]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left
          ⟨nuPow X hX γ (2 ^ j) (yOf Q_sub), Subgroup.mem_map_of_mem _
            (hY_eq ▸ Subgroup.mem_sup_right (Subgroup.subset_closure ⟨Q_sub, rfl⟩)), rfl⟩)
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    have hram_eq : Q'.asIdeal.ramificationIdx (𝓞 F_H) = Q'.asIdeal.ramificationIdx (𝓞 M_j) := by
      change Q'.asIdeal.ramificationIdx (𝓞 F_H) = Q'.asIdeal.ramificationIdx (𝓞 M_j_k₀)
      rw [card_inertia_inter_fixingSubgroup F_H Q', card_inertia_inter_fixingSubgroup M_j_k₀ Q',
        hMj_fix, le_antisymm (le_inf inf_le_left h_inter_le) (inf_le_inf_left _ hKj_le_Uj)]
    exact isUnramifiedAt_intermediate_of_ramificationIdx_eq_one w.ne_bot hram_eq
  have hMj_fixed : ∀ z : H₂, (∀ σ ∈ K_j, σ z = z) → z ∈ M_j := fun z hz ↦
    (IntermediateField.mem_fixedField_iff N_gal z).mpr fun τ hτ ↦ by
      obtain ⟨⟨σ, _⟩, hσK, rfl⟩ := hτ
      exact hz σ hσK
  have hK_le : ∀ {φ_H : IntermediateField F_H H₂} [IsAbelianGalois F_H φ_H],
      (∀ w : HeightOneSpectrum (𝓞 φ_H), Algebra.IsUnramifiedAt (𝓞 F_H) w.asIdeal) →
      K_j ≤ ((AlgEquiv.restrictNormalHom φ_H).comp
        (IntermediateField.fixingSubgroupEquiv F_H).toMonoidHom).ker.map
          F_H.fixingSubgroup.subtype := fun {φ_H} _ hφ_unr ↦ by
    let ρ : U_j →* Gal(φ_H/F_H) := (AlgEquiv.restrictNormalHom φ_H).comp e_Uj.toMonoidHom
    have hρ_inert : ∀ (Q' : HeightOneSpectrum (𝓞 H₂)) (u : U_j),
        (u : G) ∈ Q'.asIdeal.inertia G → u ∈ ρ.ker := fun Q' u huI ↦ by
      have _ : Q'.asIdeal.IsMaximal := Q'.isMaximal
      let q := Q'.asIdeal.under (𝓞 φ_H)
      have _ : Algebra.IsIntegral (𝓞 φ_H) (𝓞 H₂) :=
        ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
      have hq_ne : q ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (R := 𝓞 φ_H) Q'.ne_bot
      have _ : q.IsPrime := Q'.isPrime.under (𝓞 φ_H)
      have _ : q.IsMaximal := HeightOneSpectrum.isMaximal ⟨q, inferInstance, hq_ne⟩
      have hbot : q.inertia Gal(φ_H/F_H) = ⊥ :=
        (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(φ_H/F_H)) q).mp
          (hφ_unr ⟨q, inferInstance, hq_ne⟩)
      rw [MonoidHom.mem_ker, ← Subgroup.mem_bot, ← hbot, Ideal.mem_inertia]
      intro a
      have hsmul : algebraMap (𝓞 φ_H) (𝓞 H₂) ((ρ u) • a) =
          (u : G) • algebraMap (𝓞 φ_H) (𝓞 H₂) a := Subtype.ext <| by
        change (ρ u a : H₂) = (u : G) (a : H₂)
        exact AlgEquiv.restrictNormal_commutes (e_Uj u) φ_H a
      change algebraMap (𝓞 φ_H) (𝓞 H₂) ((ρ u) • a - a) ∈ Q'.asIdeal
      rw [map_sub, hsmul]
      exact Ideal.mem_inertia.mp huI (algebraMap (𝓞 φ_H) (𝓞 H₂) a)
    have hγj_U : γ ^ (2 ^ j) ∈ U_j := hKj_le_Uj (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    have hγj_mem : γ ^ (2 ^ j) ∈ ρ.ker.map U_j.subtype := by
      obtain ⟨Q₀, hQ₀⟩ := hγ_inert
      exact ⟨⟨γ ^ (2 ^ j), hγj_U⟩,
        hρ_inert Q₀ ⟨γ ^ (2 ^ j), hγj_U⟩ ((Q₀.asIdeal.inertia G).pow_mem hQ₀ _), rfl⟩
    refine sup_le ?_ (Subgroup.zpowers_le.mpr hγj_mem)
    rw [Subgroup.map_le_iff_le_comap, Subgroup.map_le_iff_le_comap, hY_eq]
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · rintro _ ⟨x, rfl⟩
      rw [Subgroup.mem_comap, Subgroup.mem_comap, Subgroup.coe_subtype]
      let u₁ : U_j := ⟨(x : G), hX_le_Uj x.property⟩
      let u₂ : U_j := ⟨γ ^ (2 ^ j), hγj_U⟩
      have hu_ker : u₁ * u₂ * u₁⁻¹ * u₂⁻¹ ∈ ρ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
          IsMulCommutative.is_comm.comm (ρ u₁) (ρ u₂)]
        group
      refine ⟨u₁ * u₂ * u₁⁻¹ * u₂⁻¹, hu_ker, ?_⟩
      · change ((u₁ * u₂ * u₁⁻¹ * u₂⁻¹ : U_j) : G) = _
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, u₁, u₂]
        rw [nuPow_conjComm, Subgroup.coe_mul, Subgroup.coe_inv, conjAct_iterate_coe]; group
    · rintro _ ⟨Q', rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_comap, Subgroup.coe_subtype]
      have hg_eq : (gOf Q') ^ (2 ^ j) = (nuPow X hX γ (2 ^ j) (yOf Q') : G) * γ ^ (2 ^ j) :=
        (hgOf Q').2.2 (2 ^ j)
      have hg_I : (gOf Q') ^ (2 ^ j) ∈ Q'.val.asIdeal.inertia G :=
        (Q'.val.asIdeal.inertia G).pow_mem ((hgOf Q').1 ▸ Subgroup.mem_zpowers (gOf Q')) _
      have hg_U : (gOf Q') ^ (2 ^ j) ∈ U_j :=
        hg_eq ▸ U_j.mul_mem (hX_le_Uj (nuPow X hX γ (2 ^ j) (yOf Q')).property) hγj_U
      have hg_mem : (gOf Q') ^ (2 ^ j) ∈ ρ.ker.map U_j.subtype :=
        ⟨⟨(gOf Q') ^ (2 ^ j), hg_U⟩, hρ_inert Q'.val ⟨(gOf Q') ^ (2 ^ j), hg_U⟩ hg_I, rfl⟩
      rw [show (nuPow X hX γ (2 ^ j) (yOf Q') : G) = (gOf Q') ^ (2 ^ j) * (γ ^ (2 ^ j))⁻¹ by
        rw [hg_eq]; group]
      exact (ρ.ker.map U_j.subtype).mul_mem hg_mem ((ρ.ker.map U_j.subtype).inv_mem hγj_mem)
  exact twoRank_intermediate_finish H₂ hH₂_univ F_H e_F_H (fun _ ↦ rfl) K_j M_j hMj_fixed
    hMj_unr hMj_inf hMj_p2 hK_le (Q := X ⧸ Y.map (nuPow X hX γ (2 ^ j)))
    ⟨h_q_equiv.toEquiv, fun a b ↦ h_q_equiv.map_mul a b⟩

private theorem intermediateField_of_le_aux {k₀ E_j E : Type*} [Field k₀] [Field E_j] [Field E]
    [Algebra k₀ E_j] [Algebra E_j E] [Algebra k₀ E] [IsScalarTower k₀ E_j E]
    [IsGalois k₀ E_j] {j : ℕ} (hfin : Module.finrank k₀ E_j = 2 ^ j)
    (hinf : IsUnramifiedAtInfinitePlaces E_j E) :
    ∃ (F : IntermediateField k₀ E), Nonempty (E_j ≃+* F) ∧ IsGalois k₀ F ∧
      Module.finrank k₀ F = 2 ^ j ∧ IsUnramifiedAtInfinitePlaces F E := by
  let φ : E_j →ₐ[k₀] E := IsScalarTower.toAlgHom k₀ E_j E
  let F : IntermediateField k₀ E := φ.fieldRange
  let e : E_j ≃ₐ[k₀] F := φ.equivFieldRange
  have hcomm : (algebraMap F E).comp (e.toRingEquiv : E_j →+* F) =
      (RingEquiv.refl E : E →+* E).comp (algebraMap E_j E) := rfl
  exact ⟨F, ⟨e.toRingEquiv⟩, IsGalois.of_algEquiv e, e.toLinearEquiv.finrank_eq.symm.trans hfin,
    isUnramifiedAtInfinitePlaces_of_ringEquiv e.toRingEquiv (RingEquiv.refl E) hcomm (h := hinf)⟩

private theorem finrank_zpLayer_of_le {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsZpExtension 2 k K] {n₀ m : ℕ} (hm : n₀ ≤ m)
    [Algebra (zpLayer 2 k K n₀) (zpLayer 2 k K m)]
    [IsScalarTower k (zpLayer 2 k K n₀) (zpLayer 2 k K m)] :
    Module.finrank (zpLayer 2 k K n₀) (zpLayer 2 k K m) = 2 ^ (m - n₀) := by
  have _ : FiniteDimensional k (zpLayer 2 k K n₀) := finiteDimensional_zpLayer 2 k K n₀
  have _ : FiniteDimensional k (zpLayer 2 k K m) := finiteDimensional_zpLayer 2 k K m
  have _ : FiniteDimensional (zpLayer 2 k K n₀) (zpLayer 2 k K m) :=
    Module.Finite.of_restrictScalars_finite k _ _
  have _ : Module.Free (zpLayer 2 k K n₀) (zpLayer 2 k K m) :=
    Module.Free.of_divisionRing _ _
  have hmul := Module.finrank_mul_finrank k (zpLayer 2 k K n₀) (zpLayer 2 k K m)
  rw [finrank_zpLayer, finrank_zpLayer] at hmul
  have hpow : 2 ^ m = 2 ^ n₀ * 2 ^ (m - n₀) := by rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [hpow] at hmul
  exact mul_left_cancel₀ (pow_ne_zero n₀ two_ne_zero) hmul

private theorem galois_zpLayer_isCyclic_of_le {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsZpExtension 2 k K] {n₀ N : ℕ} (hkN : n₀ ≤ N) :
    let k₀ := zpLayer 2 k K n₀
    let E := zpLayer 2 k K N
    let _ : Algebra k₀ E :=
      (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k K).mpr hkN)).toAlgebra
    ∃ c₀ : Gal(E/k₀), Subgroup.zpowers c₀ = ⊤ ∧ orderOf c₀ = 2 ^ (N - n₀) := by
  intro k₀ E _
  have _ : FiniteDimensional k k₀ := finiteDimensional_zpLayer 2 k K n₀
  have _ : FiniteDimensional k E := finiteDimensional_zpLayer 2 k K N
  have _ : IsScalarTower k k₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois k E := isGalois_zpLayer 2 k K N
  have _ : IsGalois k₀ E := IsGalois.tower_top_of_isGalois k k₀ E
  have _ : FiniteDimensional k₀ E := Module.Finite.of_restrictScalars_finite k k₀ E
  have hE_fin : Module.finrank k₀ E = 2 ^ (N - n₀) := finrank_zpLayer_of_le hkN
  have hcard_E : Nat.card Gal(E/k₀) = 2 ^ (N - n₀) := by
    rw [IsGalois.card_aut_eq_finrank, hE_fin]
  have hcyc : IsCyclic Gal(E/k₀) := by
    let φ_k₀E := IsScalarTower.toAlgHom k k₀ E
    let k₀_E := φ_k₀E.fieldRange
    let e_k₀ := φ_k₀E.equivFieldRange
    let e_gal : k₀_E.fixingSubgroup ≃* Gal(E/k₀) :=
      (IntermediateField.fixingSubgroupEquiv k₀_E).trans
        (galEquivOfRingEquiv e_k₀.symm.toRingEquiv (RingEquiv.refl E)
          (RingHom.ext fun z ↦ by
            change algebraMap k₀ E (e_k₀.symm z) = (z : E)
            exact congrArg Subtype.val (e_k₀.apply_symm_apply z)))
    have _ : IsCyclic Gal(E/k) := isCyclic_galois_zpLayer 2 k K N
    exact isCyclic_of_surjective e_gal.toMonoidHom e_gal.surjective
  obtain ⟨c₀, hc₀⟩ := hcyc.exists_generator
  have _ : Fintype Gal(E/k₀) := Fintype.ofFinite _
  exact ⟨c₀, by ext g; simp [hc₀ g], (orderOf_eq_card_of_forall_mem_zpowers hc₀).trans hcard_E⟩

private lemma numberField_zpLayer {k K : Type*} [Field k] [Field K] [NumberField k] [Algebra k K]
    [IsZpExtension 2 k K] (n : ℕ) : NumberField (zpLayer 2 k K n) :=
  have _ : FiniteDimensional k (zpLayer 2 k K n) := finiteDimensional_zpLayer 2 k K n
  have _ : FiniteDimensional ℚ (zpLayer 2 k K n) := Module.Finite.trans k _
  ⟨⟩

private theorem twoHilbert_restriction_data {k₀ E : Type*} (H₂ : Type) [Field k₀] [Field E]
    [Field H₂] [NumberField k₀] [NumberField H₂] [Algebra k₀ E] [Algebra E H₂]
    [Algebra k₀ H₂] [IsScalarTower k₀ E H₂] [IsGalois k₀ E] [IsGalois k₀ H₂]
    [IsAbelianGalois E H₂] :
    ∃ (X : Subgroup Gal(H₂/k₀)) (_ : X.Normal) (res : Gal(H₂/k₀) →* Gal(E/k₀)),
      (∀ x y : X, x * y = y * x) ∧
      X = ((IsScalarTower.toAlgHom k₀ E H₂).fieldRange).fixingSubgroup ∧
      res.ker = X ∧ Function.Surjective res ∧
      ∀ σ (y : E), algebraMap E H₂ (res σ y) = σ (algebraMap E H₂ y) := by
  let φ_EH : E →ₐ[k₀] H₂ := IsScalarTower.toAlgHom k₀ E H₂
  let E_H : IntermediateField k₀ H₂ := φ_EH.fieldRange
  let e_EH : E ≃ₐ[k₀] E_H := φ_EH.equivFieldRange
  let X : Subgroup Gal(H₂/k₀) := E_H.fixingSubgroup
  have _ : FiniteDimensional k₀ H₂ := Module.Finite.of_restrictScalars_finite ℚ k₀ H₂
  have _ : FiniteDimensional E H₂ := Module.Finite.of_restrictScalars_finite k₀ E H₂
  have _ : IsGalois E H₂ := IsGalois.tower_top_of_isGalois k₀ E H₂
  let res_EH : Gal(H₂/k₀) →* Gal(E_H/k₀) := AlgEquiv.restrictNormalHom E_H
  let e_gal_EH : Gal(E_H/k₀) ≃* Gal(E/k₀) :=
    galEquivOfRingEquiv (RingEquiv.refl k₀) e_EH.symm.toRingEquiv
      (RingHom.ext fun x ↦ by
        change algebraMap k₀ E x = e_EH.symm (algebraMap k₀ E_H x)
        rw [← e_EH.commutes x, e_EH.symm_apply_apply])
  let res : Gal(H₂/k₀) →* Gal(E/k₀) := e_gal_EH.toMonoidHom.comp res_EH
  have hres_spec : ∀ σ (y : E), algebraMap E H₂ (res σ y) = σ (algebraMap E H₂ y) := by
    intro σ y
    change ((e_EH (e_EH.symm ((res_EH σ) (e_EH y))) : E_H) : H₂) = σ (algebraMap E H₂ y)
    rw [e_EH.apply_symm_apply]
    exact AlgEquiv.restrictNormal_commutes σ E_H (e_EH y)
  have hker : res.ker = X := by
    ext σ
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ x hx
      obtain ⟨y, rfl⟩ := hx
      change σ (algebraMap E H₂ y) = algebraMap E H₂ y
      rw [← hres_spec σ y, hσ, AlgEquiv.one_apply]
    · intro hσ
      refine AlgEquiv.ext fun y ↦ φ_EH.injective ?_
      change algebraMap E H₂ (res σ y) = algebraMap E H₂ ((1 : Gal(E/k₀)) y)
      rw [hres_spec, AlgEquiv.one_apply]
      exact hσ (φ_EH y) ⟨y, rfl⟩
  have hnorm : X.Normal := hker ▸ res.normal_ker
  have hsurj : Function.Surjective res :=
    e_gal_EH.surjective.comp (AlgEquiv.restrictNormalHom_surjective H₂)
  have hX : ∀ x y : X, x * y = y * x := by
    let φ_X : X ≃* Gal(H₂/E) := (IntermediateField.fixingSubgroupEquiv E_H).trans
      (galEquivOfRingEquiv e_EH.symm.toRingEquiv (RingEquiv.refl H₂)
        (RingHom.ext fun z ↦ by
          change algebraMap E H₂ (e_EH.symm z) = algebraMap E_H H₂ z
          exact congrArg Subtype.val (e_EH.apply_symm_apply z)))
    intro x y
    exact φ_X.injective (by rw [map_mul, map_mul, IsMulCommutative.is_comm.comm])
  exact ⟨X, hnorm, res, hX, rfl, hker, hsurj, hres_spec⟩

private theorem twoRank_zpLayer_eq_intermediate {k K : Type*} [Field k] [Field K] [NumberField k]
    [Algebra k K] [IsZpExtension 2 k K] {n₀ r N : ℕ} (hr0 : n₀ ≤ r) (hrN : r ≤ N) :
    let _ : Algebra (zpLayer 2 k K n₀) (zpLayer 2 k K N) :=
      (IntermediateField.inclusion
        ((zpLayer_le_zpLayer_iff 2 k K).mpr (le_trans hr0 hrN))).toAlgebra
    ∃ (F : IntermediateField (zpLayer 2 k K n₀) (zpLayer 2 k K N))
      (_ : IsGalois (zpLayer 2 k K n₀) F),
      Module.finrank (zpLayer 2 k K n₀) F = 2 ^ (r - n₀) ∧
      IsUnramifiedAtInfinitePlaces F (zpLayer 2 k K N) ∧
      ClassGroup.twoRank (𝓞 (zpLayer 2 k K r)) = ClassGroup.twoRank (𝓞 F) := by
  intro _
  let k₀ := zpLayer 2 k K n₀
  let E := zpLayer 2 k K N
  let E_r := zpLayer 2 k K r
  have _ : NumberField k₀ := numberField_zpLayer n₀
  have _ : NumberField E := numberField_zpLayer N
  have _ : NumberField E_r := numberField_zpLayer r
  let _ : Algebra k₀ E_r :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k K).mpr hr0)).toAlgebra
  let _ : Algebra E_r E :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k K).mpr hrN)).toAlgebra
  have _ : IsScalarTower k k₀ E_r := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k₀ E_r E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois k E_r := isGalois_zpLayer 2 k K r
  have _ : IsGalois k₀ E_r := IsGalois.tower_top_of_isGalois k k₀ E_r
  have hEr_fin : Module.finrank k₀ E_r = 2 ^ (r - n₀) := finrank_zpLayer_of_le hr0
  have hEr_inf : IsUnramifiedAtInfinitePlaces E_r E := isUnramifiedAtInfinitePlaces_zpLayer hrN
  obtain ⟨F, ⟨e_r⟩, hF_gal, hF_fin, hF_inf⟩ :=
    intermediateField_of_le_aux (k₀ := k₀) (E_j := E_r) (E := E) hEr_fin hEr_inf
  exact ⟨F, hF_gal, hF_fin, hF_inf, twoRank_classGroup_eq_of_algEquiv e_r⟩

/-- **Fukuda's 2-rank stabilization theorem**: in a $\mathbb{Z}_2$-extension $K / k$ of a number
field, suppose every prime of $k$ that ramifies at some finite layer is totally ramified above
the layer $K_{n_0}$ (so every prime ideal above it at any layer $K_m$, $m \ge n_0$, has ramification
index $2^{m - n_0}$ over $K_{n_0}$). If $\mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_n})) =
\mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_{n+1}}))$ for some $n \ge n_0$, then
$\mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_m})) =
\mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_n}))$ for all $m \ge n$. -/
theorem twoRank_classGroup_zpLayer_eq_of_le {k K : Type*} [Field k] [Field K] [NumberField k]
    [Algebra k K] [IsZpExtension 2 k K] (n₀ : ℕ)
    (htot : ∀ (v : HeightOneSpectrum (𝓞 k)),
      (∃ (r : ℕ) (P : Ideal (𝓞 (zpLayer 2 k K r))) (_ : P.IsPrime),
        P.LiesOver v.asIdeal ∧ ¬ Algebra.IsUnramifiedAt (𝓞 k) P) →
      ∀ (m : ℕ) (hm : n₀ ≤ m),
        let _ : Algebra (zpLayer 2 k K n₀) (zpLayer 2 k K m) :=
          (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k K).mpr hm)).toAlgebra
        ∀ (Q : Ideal (𝓞 (zpLayer 2 k K m))),
          Q.IsPrime → Q.LiesOver v.asIdeal →
          Q.ramificationIdx (𝓞 (zpLayer 2 k K n₀)) = 2 ^ (m - n₀))
    {n : ℕ} (hn₀ : n₀ ≤ n)
    (heq : ClassGroup.twoRank (𝓞 (zpLayer 2 k K n)) =
      ClassGroup.twoRank (𝓞 (zpLayer 2 k K (n + 1))))
    {m : ℕ} (hnm : n ≤ m) :
    ClassGroup.twoRank (𝓞 (zpLayer 2 k K m)) = ClassGroup.twoRank (𝓞 (zpLayer 2 k K n)) := by
  let N := max m (n + 1)
  have hnN : n ≤ N := le_trans (Nat.le_succ n) (le_max_right m (n + 1))
  have hn1N : n + 1 ≤ N := le_max_right m (n + 1)
  have hmN : m ≤ N := le_max_left m (n + 1)
  have hkN : n₀ ≤ N := le_trans hn₀ hnN
  let k₀ := zpLayer 2 k K n₀
  let E := zpLayer 2 k K N
  have _ : NumberField k₀ := numberField_zpLayer n₀
  have _ : NumberField E := numberField_zpLayer N
  let _ : Algebra k₀ E :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k K).mpr hkN)).toAlgebra
  have _ : IsScalarTower k k₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois k E := isGalois_zpLayer 2 k K N
  have _ : IsGalois k₀ E := IsGalois.tower_top_of_isGalois k k₀ E
  have _ : FiniteDimensional k₀ E := Module.Finite.of_restrictScalars_finite k k₀ E
  obtain ⟨c₀, hc₀_gen, hc₀_ord⟩ := galois_zpLayer_isCyclic_of_le (k := k) (K := K) hkN
  obtain ⟨H₂, _, _, _, _, _, _, _, hH₂_unr, hH₂_inf, hH₂_p2, _, hH₂_univ⟩ :=
    twoHilbertClassField_exists k₀ E
  obtain ⟨X, _, res, hX, hX_eq, hker, hsurj, hres_spec⟩ :=
    twoHilbert_restriction_data (k₀ := k₀) (E := E) H₂
  let d := N - n₀
  have hE_fin : Module.finrank k₀ E = 2 ^ d := finrank_zpLayer_of_le hkN
  have hcard_E : Nat.card Gal(E/k₀) = 2 ^ d := by
    rw [IsGalois.card_aut_eq_finrank, hE_fin]
  have h_Q_ram : ∀ (Q' : HeightOneSpectrum (𝓞 H₂)),
      ¬ Algebra.IsUnramifiedAt (𝓞 k₀) Q'.asIdeal →
      Q'.asIdeal.ramificationIdx (𝓞 k₀) = 2 ^ d := by
    intro Q' hQ'
    have hbot_or := (inertia_inter_fixingSubgroup_eq_bot (k₀ := k₀) hH₂_unr Q').2
    let P_E : Ideal (𝓞 E) := Q'.asIdeal.under (𝓞 E)
    have _ : Algebra.IsIntegral (𝓞 E) (𝓞 H₂) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
    have _ : Algebra.IsIntegral (𝓞 k₀) (𝓞 E) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
    have _ : Algebra.IsIntegral (𝓞 k) (𝓞 E) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
    have hPE_ne : P_E ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (R := 𝓞 E) Q'.ne_bot
    have _ : P_E.IsPrime := Q'.isPrime.under (𝓞 E)
    have _ : P_E.IsMaximal := HeightOneSpectrum.isMaximal ⟨P_E, inferInstance, hPE_ne⟩
    have hPE_not_k₀ : ¬ Algebra.IsUnramifiedAt (𝓞 k₀) P_E := by
      intro hPE_unr
      have hbot_PE : P_E.inertia Gal(E/k₀) = ⊥ :=
        (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(E/k₀)) P_E).mp hPE_unr
      have hram1 : P_E.ramificationIdx (𝓞 k₀) = 1 := by
        rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 k₀) Gal(E/k₀) P_E, hbot_PE,
          Subgroup.card_bot]
      rw [hram1] at hbot_or
      have _ : Q'.asIdeal.IsMaximal := Q'.isMaximal
      have hbot_Q : Q'.asIdeal.inertia Gal(H₂/k₀) = ⊥ :=
        Subgroup.card_eq_one.mp
          ((Ideal.card_inertia_eq_ramificationIdx (𝓞 k₀) Gal(H₂/k₀) Q'.asIdeal).trans hbot_or)
      exact hQ' ((Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(H₂/k₀))
        Q'.asIdeal).mpr hbot_Q)
    have hPE_not_k : ¬ Algebra.IsUnramifiedAt (𝓞 k) P_E :=
      not_isUnramifiedAt_base_of_not_isUnramifiedAt_intermediate hPE_ne hPE_not_k₀
    let v' : HeightOneSpectrum (𝓞 k) :=
      ⟨P_E.under (𝓞 k), Ideal.IsPrime.under (𝓞 k) P_E,
        Ideal.IsIntegral.under_ne_bot (R := 𝓞 k) hPE_ne⟩
    exact hbot_or.trans (htot v' ⟨N, P_E, inferInstance, ⟨rfl⟩, hPE_not_k⟩ N hkN P_E inferInstance
      ⟨rfl⟩)
  obtain ⟨v₀, r₀, P₀, hP₀_prime, hP₀_lies, hP₀_not⟩ :=
    exists_ramifiedPrime_of_isZpExtension (p := 2) (k := k) (K := K)
  have _ : Algebra.IsIntegral (𝓞 k) (𝓞 E) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  have _ : Algebra.IsIntegral (𝓞 E) (𝓞 H₂) := ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  obtain ⟨PE₀, hPE₀_prime, hPE₀_lies⟩ := (inferInstance : Nonempty (v₀.asIdeal.primesOver (𝓞 E)))
  obtain ⟨Q₀_id, hQ₀_prime, hQ₀_lies⟩ := (inferInstance : Nonempty (PE₀.primesOver (𝓞 H₂)))
  let Q₀ : HeightOneSpectrum (𝓞 H₂) :=
    ⟨Q₀_id, hQ₀_prime,
      Ideal.ne_bot_of_liesOver_of_ne_bot
        (Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot PE₀) Q₀_id⟩
  have hQ₀_ram : Q₀.asIdeal.ramificationIdx (𝓞 k₀) = 2 ^ d := by
    have hunder : Q₀.asIdeal.under (𝓞 E) = PE₀ := hQ₀_lies.over.symm
    rw [(inertia_inter_fixingSubgroup_eq_bot (k₀ := k₀) hH₂_unr Q₀).2, hunder]
    exact htot v₀ ⟨r₀, P₀, hP₀_prime, hP₀_lies, hP₀_not⟩ N hkN PE₀ hPE₀_prime hPE₀_lies
  obtain ⟨γ, hγ_inert, hγ_res, hγ_ord, _⟩ :=
    inertia_eq_zpowers_of_ramified hH₂_unr hcard_E hc₀_ord res (hker.trans hX_eq) Q₀ hQ₀_ram
  have hγ_res_gen : Subgroup.zpowers (res γ) = ⊤ := hγ_res ▸ hc₀_gen
  have hγ_res_ord : orderOf (res γ) = 2 ^ d := hγ_res ▸ hc₀_ord
  have hγ_disj : X ⊓ Subgroup.zpowers γ = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro u ⟨huX, huγ⟩
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp huγ
    have hres_1 : c₀ ^ t = 1 := by
      have hu_ker : res (γ ^ t) = 1 := hker.ge huX
      rwa [map_zpow, hγ_res] at hu_ker
    have hdvd : ((2 ^ d : ℕ) : ℤ) ∣ t := by
      rw [← hc₀_ord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hres_1
    obtain ⟨q, rfl⟩ := hdvd
    rw [zpow_mul, zpow_natCast, ← hγ_ord, pow_orderOf_eq_one, one_zpow]
  let RamType := { Q' : HeightOneSpectrum (𝓞 H₂) // ¬ Algebra.IsUnramifiedAt (𝓞 k₀) Q'.asIdeal }
  have hQ'_choose : ∀ Q' : RamType,
      ∃ g : Gal(H₂/k₀), Q'.val.asIdeal.inertia Gal(H₂/k₀) = Subgroup.zpowers g ∧
        orderOf g = 2 ^ d ∧
        ∃ y : X, ∀ t : ℕ, g ^ t = (nuPow X hX γ t y : Gal(H₂/k₀)) * γ ^ t :=
    fun Q' ↦ by
      obtain ⟨g, _, hg_res, hg_ord, hg_inert⟩ := inertia_eq_zpowers_of_ramified hH₂_unr hcard_E
        hc₀_ord res (hker.trans hX_eq) Q'.val (h_Q_ram Q'.val Q'.property)
      have hy_mem : g * γ⁻¹ ∈ X := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hg_res, hγ_res, mul_inv_cancel]
      refine ⟨g, hg_inert, hg_ord, ⟨g * γ⁻¹, hy_mem⟩, fun t ↦ ?_⟩
      have hg_eq : g = ((⟨g * γ⁻¹, hy_mem⟩ : X) : Gal(H₂/k₀)) * γ := by simp
      conv_lhs => rw [hg_eq]
      exact mul_zpow_eq_nuPow X hX γ ⟨g * γ⁻¹, hy_mem⟩ t
  obtain ⟨gOf, yOf, hgOf⟩ :
      ∃ (gOf : RamType → Gal(H₂/k₀)) (yOf : RamType → X), ∀ Q' : RamType,
        Q'.val.asIdeal.inertia Gal(H₂/k₀) = Subgroup.zpowers (gOf Q') ∧
          orderOf (gOf Q') = 2 ^ d ∧
          ∀ t : ℕ, (gOf Q') ^ t = (nuPow X hX γ t (yOf Q') : Gal(H₂/k₀)) * γ ^ t :=
    ⟨fun Q' ↦ Classical.choose (hQ'_choose Q'),
      fun Q' ↦ Classical.choose (Classical.choose_spec (hQ'_choose Q')).2.2,
      fun Q' ↦ ⟨(Classical.choose_spec (hQ'_choose Q')).1,
        (Classical.choose_spec (hQ'_choose Q')).2.1,
        Classical.choose_spec (Classical.choose_spec (hQ'_choose Q')).2.2⟩⟩
  obtain ⟨Y, hY_eq⟩ : ∃ Y : Subgroup X,
      Y = (conjComm X hX γ).range ⊔ Subgroup.closure (Set.range yOf) := ⟨_, rfl⟩
  have hlayer : ∀ (r : ℕ) (hr0 : n₀ ≤ r) (hrN : r ≤ N),
      ClassGroup.twoRank (𝓞 (zpLayer 2 k K r)) =
        let _ : CommGroup X := { mul_comm := hX }
        let _ : (Y.map (nuPow X hX γ (2 ^ (r - n₀)))).Normal :=
          ⟨fun a ha g ↦ by simpa [hX g a] using ha⟩
        twoRank (X ⧸ Y.map (nuPow X hX γ (2 ^ (r - n₀)))) := fun r hr0 hrN ↦ by
    obtain ⟨F, _, hF_fin, hF_inf, hF_rank⟩ :=
      twoRank_zpLayer_eq_intermediate (k := k) (K := K) hr0 hrN
    rw [hF_rank]
    exact twoRank_intermediate_eq H₂ hH₂_inf hH₂_p2 hH₂_univ X hX hX_eq res hker hsurj hres_spec
      γ hE_fin hγ_res_ord hγ_res_gen hγ_disj ⟨Q₀, hγ_inert⟩ yOf gOf hgOf Y hY_eq
      (Nat.sub_le_sub_right hrN n₀) F hF_fin hF_inf
  let _ : CommGroup X := { mul_comm := hX }
  have hφ_pow : ∀ x : X, (conjAct X γ)^[2 ^ d] x = x := fun x ↦ Subtype.ext <| by
    rw [conjAct_iterate_coe, ← hγ_ord, pow_orderOf_eq_one, one_mul, inv_one, mul_one]
  have hconj_Y : ∀ x : X, x * (conjAct X γ x)⁻¹ ∈ Y := fun x ↦
    hY_eq ▸ Subgroup.mem_sup_left ⟨x, conjComm_apply X hX γ x⟩
  have heq_sub : n + 1 - n₀ = (n - n₀) + 1 := by omega
  have heq_rank :
      let _ : (Y.map (nuPow X hX γ (2 ^ (n - n₀)))).Normal :=
        ⟨fun a ha g ↦ by simpa [hX g a] using ha⟩
      let _ : (Y.map (nuPow X hX γ (2 ^ ((n - n₀) + 1)))).Normal :=
        ⟨fun a ha g ↦ by simpa [hX g a] using ha⟩
      twoRank (X ⧸ Y.map (nuPow X hX γ (2 ^ (n - n₀)))) =
        twoRank (X ⧸ Y.map (nuPow X hX γ (2 ^ ((n - n₀) + 1)))) := by
    rw [← heq_sub, ← hlayer n hn₀ hnN, ← hlayer (n + 1) (Nat.le_succ_of_le hn₀) hn1N]
    exact heq
  have hstab := twoRank_quotient_nuPow_stabilizes (conjAct X γ) d hφ_pow (nuPow X hX γ)
    (MonoidHom.ext fun x ↦ nuPow_zero X hX γ x) (fun t x ↦ nuPow_succ X hX γ t x) Y hconj_Y
    heq_rank (m - n₀) (Nat.sub_le_sub_right hnm n₀)
  rw [hlayer m (le_trans hn₀ hnm) hmN, hlayer n hn₀ hnN]
  exact hstab

end Stabilization

end Iwasawa

end
