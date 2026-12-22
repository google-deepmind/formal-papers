/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.SingularIntegrality
public import PaperLib.NumberTheory.ClassFieldHecke.PrimeIdealAction
public import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Shimura Reciprocity and the First Main Theorem of Complex Multiplication

This module combines the integrality of the Hilbert class polynomial (`SingularIntegrality`),
the prime-norm modular-polynomial action on ideal classes and global sign rigidity
(`PrimeIdealAction`), and TauCeti's global class field theory for ring class fields
(`TauCeti.ClassFieldTheory.ringClassField`, `ringClassArtinEquiv`) to prove the full
First Main Theorem of Complex Multiplication and Shimura reciprocity for ring class fields.

## Proof outline
1. Embed the abstract ring class field `H₀ := ringClassField O_{-n}` into `ℂ` over the
   distinguished embedding `φ : K₀ →ₐ[ℚ] ℂ`, yielding `H : IntermediateField K ℂ` with
   `Gal(H / K) ≃* Pic(O_{-n})`, and transport Frobenius elements across `(K₀, H₀) ≃ (K, H)`.
2. Construct a single bad-prime set `S_bad` in `𝓞 K` avoiding both the conductor of `O_{-n}`
   and pairwise differences `j(q₁) - j(q₂)` (`q₁ ≠ q₂`) in any number field `E ⊆ ℂ`
   containing all singular moduli.
3. Show `L ≤ H`, where `L = K({j(q)})`, by taking any `σ ∈ Gal(L ⊔ H / H)`, finding a
   degree-one Frobenius prime `𝔭_K ∉ S_bad` for `σ`, deducing `O.picClass J₀ = 1` from
   `σ|_H = 1`, and using `Φ_p(j(q), j(q)) = 0` + Kronecker's congruence to show `σ` fixes
   every `j(q)`.
4. For every `g ∈ Pic(O_{-n})`, find a degree-one Frobenius prime `𝔭_K ∉ S_bad` for `ψ(g)`
   in `H`, deduce `O.picClass J₀ = g`, and apply `Φ_p(j(g · y), j(y)) = 0` + Kronecker's
   congruence to get `act g y = g * y ∨ act g (g * y) = y`. Global sign rigidity yields an
   isomorphism `e : Gal(H / K) ≃* Pic(O_{-n})` with `σ(j(q)) = j(e σ * [q])`.
5. Deduce `K(j(q)) = H = L` for every `q` by Galois correspondence (`fixingSubgroup = ⊥`)
   and package all six conjuncts of `complexMultiplication_ringClassField`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.complexMultiplication_ringClassField_parametric`: parametric form
  of the First Main Theorem of Complex Multiplication and Shimura reciprocity for ring class
  fields.
-/

open scoped NumberField Polynomial Finset

namespace TauCeti.BinaryQuadraticForm

/-! ### 1. Embedding `H₀` into `ℂ` and Frobenius Transport -/

section RingClassEmbedding

private lemma exists_ringHom_extension_complex {K₀ H₀ : Type*} [Field K₀] [Field H₀]
    [Algebra K₀ H₀] [Algebra.IsAlgebraic K₀ H₀] (φ : K₀ →+* ℂ) :
    ∃ ι : H₀ →+* ℂ, ι.comp (algebraMap K₀ H₀) = φ := by
  let _ : Algebra K₀ ℂ := φ.toAlgebra
  let f : H₀ →ₐ[K₀] ℂ := IsAlgClosed.lift (R := K₀) (S := H₀) (M := ℂ)
  exact ⟨f.toRingHom, f.comp_algebraMap⟩

private noncomputable def complexEmbeddingEquivFieldRange (n : ℕ) [NeZero n] :
    QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 ≃ₐ[ℚ]
      (QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)).fieldRange :=
  let φ := QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)
  AlgEquiv.ofBijective
    { toFun := fun w ↦ ⟨φ w, ⟨w, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
      commutes' := fun r ↦ Subtype.ext (φ.commutes r) }
    ⟨fun _ _ h ↦ φ.injective (congrArg Subtype.val h),
      fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩

private lemma finiteDimensional_of_ringEquiv {K₀ H₀ K H : Type*} [Field K₀] [Field H₀]
    [Field K] [Field H] [Algebra K₀ H₀] [Algebra K H]
    [FiniteDimensional K₀ H₀] (eK : K₀ ≃+* K) (eH : H₀ ≃+* H)
    (hcomm : (algebraMap K H).comp (eK : K₀ →+* K) =
      (eH : H₀ →+* H).comp (algebraMap K₀ H₀)) :
    FiniteDimensional K H := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite K₀ H₀)
  refine Module.finite_def.mpr ⟨s.image eH, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hmem : ∀ x ∈ Submodule.span K₀ (s : Set H₀),
      eH x ∈ Submodule.span K ((s.image eH : Finset H) : Set H) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro a ha
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem eH ha))
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [Algebra.smul_def, map_mul]
      have hr : eH (algebraMap K₀ H₀ r) = algebraMap K H (eK r) :=
        (RingHom.congr_fun hcomm r).symm
      rw [hr, ← Algebra.smul_def]
      exact Submodule.smul_mem _ (eK r) ha
  have hx : eH.symm y ∈ Submodule.span K₀ (s : Set H₀) := hs.symm ▸ Submodule.mem_top
  simpa using hmem (eH.symm y) hx

private lemma mapRingEquiv_commutes_algebraMap {K₀ H₀ K H : Type*} [Field K₀] [Field H₀]
    [Field K] [Field H] [Algebra K₀ H₀] [Algebra K H]
    (eK : K₀ ≃+* K) (eH : H₀ ≃+* H)
    (hcomm : (algebraMap K H).comp (eK : K₀ →+* K) =
      (eH : H₀ →+* H).comp (algebraMap K₀ H₀)) (r : 𝓞 K₀) :
    NumberField.RingOfIntegers.mapRingEquiv eH (algebraMap (𝓞 K₀) (𝓞 H₀) r) =
      algebraMap (𝓞 K) (𝓞 H) (NumberField.RingOfIntegers.mapRingEquiv eK r) := by
  apply Subtype.ext
  change eH (algebraMap K₀ H₀ (r : K₀)) = algebraMap K H (eK (r : K₀))
  exact (RingHom.congr_fun hcomm (r : K₀)).symm

/-- Pulling back a degree-one Frobenius element on the embedded ring class field `H ⊆ ℂ`
along `(eK, eH)` identifies its Picard class with that of the pulled-back prime ideal `𝔭₀`. -/
private theorem frobenius_pullback_ringClassField (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K H : Type} [Field K] [NumberField K] [Field H] [Algebra K H]
    (eK : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 ≃+* K)
    (eH : TauCeti.ClassFieldTheory.ringClassField
      (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn) ≃+* H)
    (hcomm : (algebraMap K H).comp (eK : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 →+* K) =
      (eH : TauCeti.ClassFieldTheory.ringClassField
        (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn) →+* H).comp
        (algebraMap (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)
          (TauCeti.ClassFieldTheory.ringClassField
            (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn))))
    (𝔭_K : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (h𝔭_K : 𝔭_K ∉ TauCeti.primesDividing K
      (Ideal.absNorm (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn).conductor : ℤ)
      (absNorm_conductor_intCast_ne_zero _))
    (Q_H : Ideal (𝓞 H)) [Q_H.IsPrime] [Q_H.LiesOver 𝔭_K.asIdeal]
    (g : TauCeti.GlobalNumberFields.Pic (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn))
    (hτ : IsArithFrobAt (𝓞 K)
      (((TauCeti.ClassFieldTheory.ringClassArtinEquiv
        (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn)).trans
        (RingEquiv.algAutCongr eK eH fun c ↦ (RingHom.congr_fun hcomm c).symm)) g) Q_H) :
    let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
    ∃ (𝔭₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
      (hcop : 𝔭₀.asIdeal ⊔ O.conductor = ⊤),
      Ideal.absNorm 𝔭₀.asIdeal = Ideal.absNorm 𝔭_K.asIdeal ∧
      O.picClass ⟨𝔭₀.asIdeal,
        O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨𝔭₀.ne_bot, hcop⟩⟩ = g := by
  let K₀ := QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0
  let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
  let H₀ := TauCeti.ClassFieldTheory.ringClassField O
  let eOK := NumberField.RingOfIntegers.mapRingEquiv eK
  let eOH := NumberField.RingOfIntegers.mapRingEquiv eH
  let P₀ : Ideal (𝓞 K₀) := 𝔭_K.asIdeal.comap (eOK : 𝓞 K₀ →+* 𝓞 K)
  have hP₀_prime : P₀.IsPrime :=
    Ideal.comap_isPrime 𝔭_K.asIdeal (eOK : 𝓞 K₀ →+* 𝓞 K)
  have hP₀_ne_bot : P₀ ≠ ⊥ := by
    intro hbot
    apply 𝔭_K.ne_bot
    have hmap : 𝔭_K.asIdeal = P₀.map (eOK : 𝓞 K₀ →+* 𝓞 K) :=
      (Ideal.map_comap_of_surjective (eOK : 𝓞 K₀ →+* 𝓞 K) eOK.surjective _).symm
    rw [hmap, hbot, Ideal.map_bot]
  let 𝔭₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K₀) :=
    ⟨P₀, hP₀_prime, hP₀_ne_bot⟩
  have hN := absNorm_conductor_intCast_ne_zero O
  have h𝔭₀_notMem :
      𝔭₀ ∉ TauCeti.primesDividing K₀ (Ideal.absNorm O.conductor : ℤ) hN := by
    intro hmem
    apply h𝔭_K
    rw [TauCeti.mem_primesDividing, ← 𝔭_K.intCast_mem_asIdeal_iff]
    rw [TauCeti.mem_primesDividing, ← 𝔭₀.intCast_mem_asIdeal_iff] at hmem
    have hmem' : (eOK : 𝓞 K₀ →+* 𝓞 K) ((Ideal.absNorm O.conductor : ℤ) : 𝓞 K₀) ∈ 𝔭_K.asIdeal :=
      hmem
    rw [map_intCast] at hmem'
    exact hmem'
  have hJ₀_mem :=
    mem_integralIdealsPrimeTo_conductorModulus_of_notMem_primesDividing O hN h𝔭₀_notMem
  have hcop : 𝔭₀.asIdeal ⊔ O.conductor = ⊤ :=
    (O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp hJ₀_mem).2
  have hnorm_eq : Ideal.absNorm 𝔭₀.asIdeal = Ideal.absNorm 𝔭_K.asIdeal := by
    have hmap : 𝔭_K.asIdeal = 𝔭₀.asIdeal.map (eOK : 𝓞 K₀ →+* 𝓞 K) :=
      (Ideal.map_comap_of_surjective (eOK : 𝓞 K₀ →+* 𝓞 K) eOK.surjective _).symm
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv 𝔭₀.asIdeal 𝔭_K.asIdeal eOK hmap).toEquiv
  let Q₀ : Ideal (𝓞 H₀) := Q_H.comap (eOH : 𝓞 H₀ →+* 𝓞 H)
  have hQ₀_prime : Q₀.IsPrime := Ideal.comap_isPrime Q_H (eOH : 𝓞 H₀ →+* 𝓞 H)
  have hQ₀_lo : Q₀.LiesOver 𝔭₀.asIdeal := by
    rw [Ideal.liesOver_iff]
    ext r
    simp only [Q₀, 𝔭₀, P₀, Ideal.mem_comap, RingHom.coe_coe, eOH]
    rw [mapRingEquiv_commutes_algebraMap eK eH hcomm r]
    exact (Ideal.mem_of_liesOver Q_H 𝔭_K.asIdeal (eOK r))
  have hndvd : ¬ 𝔭₀.asIdeal ∣ O.conductor := by
    intro hdvd
    have hle : O.conductor ≤ 𝔭₀.asIdeal := Ideal.dvd_iff_le.mp hdvd
    have hsup : 𝔭₀.asIdeal ⊔ O.conductor = 𝔭₀.asIdeal := sup_eq_left.mpr hle
    exact 𝔭₀.isPrime.ne_top (hsup.symm.trans hcop)
  have hur : Algebra.IsUnramifiedAt (𝓞 K₀) Q₀ :=
    TauCeti.ClassFieldTheory.isUnramifiedAt_ringClassField O hndvd Q₀
  let J₀ : GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus :=
    ⟨𝔭₀.asIdeal, hJ₀_mem⟩
  have hQ₀_frob₁ : IsArithFrobAt (𝓞 K₀)
      (TauCeti.ClassFieldTheory.ringClassArtinEquiv O (O.picClass J₀)) Q₀ :=
    TauCeti.ClassFieldTheory.isArithFrobAt_ringClassArtinEquiv_picClass O J₀ Q₀
  have hQ₀_frob₂ : IsArithFrobAt (𝓞 K₀)
      (TauCeti.ClassFieldTheory.ringClassArtinEquiv O g) Q₀ := by
    have he : ∀ c : K₀, eH (algebraMap K₀ H₀ c) = algebraMap K H (eK c) :=
      fun c ↦ (RingHom.congr_fun hcomm c).symm
    have he_symm : ∀ c : K, eH.symm (algebraMap K H c) = algebraMap K₀ H₀ (eK.symm c) :=
      fun c ↦ eH.symm_apply_eq.2 (by rw [he, eK.apply_symm_apply])
    have hf := RingEquiv.isArithFrobAt_algAutCongr eK.symm eH.symm he_symm hτ
    rw [← RingEquiv.algAutCongr_symm eK eH he] at hf
    change IsArithFrobAt (𝓞 K₀)
      ((RingEquiv.algAutCongr eK eH he).symm
        ((RingEquiv.algAutCongr eK eH he)
          (TauCeti.ClassFieldTheory.ringClassArtinEquiv O g))) _ at hf
    rw [MulEquiv.symm_apply_apply] at hf
    have hsymm : (NumberField.RingOfIntegers.mapRingEquiv eH.symm).symm = eOH :=
      RingEquiv.ext fun _ ↦ NumberField.RingOfIntegers.ext rfl
    rwa [hsymm] at hf
  have heq₀ : TauCeti.ClassFieldTheory.ringClassArtinEquiv O (O.picClass J₀) =
      TauCeti.ClassFieldTheory.ringClassArtinEquiv O g :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hQ₀_frob₁ hQ₀_frob₂
  exact ⟨𝔭₀, hcop, hnorm_eq, (TauCeti.ClassFieldTheory.ringClassArtinEquiv O).injective heq₀⟩

end RingClassEmbedding

/-! ### 2. Integral Lifts of Singular Moduli and Bad-Prime Separation -/

section SingularModuliIntegers

private lemma isIntegral_of_mem_intermediateField {K : IntermediateField ℚ ℂ}
    {E : IntermediateField K ℂ} {z : ℂ} (hz : z ∈ E) (hint : IsIntegral ℤ z) :
    IsIntegral ℤ (⟨z, hz⟩ : E) := by
  obtain ⟨p, hp_mon, hp_eval⟩ := hint
  refine ⟨p, hp_mon, ?_⟩
  apply Subtype.ext
  change E.val.toRingHom (Polynomial.eval₂ (Int.castRingHom E) (⟨z, hz⟩ : E) p) = 0
  have hhom : (E.val.toRingHom).comp (Int.castRingHom E) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [Polynomial.hom_eval₂ p (Int.castRingHom E) E.val.toRingHom ⟨z, hz⟩, hhom]
  exact hp_eval

private noncomputable def singularModulusInt (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ} (E : IntermediateField K ℂ)
    (hmem : ∀ q : PosDefProperClass n, singularModulus n q ∈ E)
    (q : PosDefProperClass n) : 𝓞 E :=
  ⟨⟨singularModulus n q, hmem q⟩,
    isIntegral_of_mem_intermediateField (hmem q) (isIntegral_singularModulus n hn q)⟩

private lemma coe_singularModulusInt (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ} (E : IntermediateField K ℂ)
    (hmem : ∀ q : PosDefProperClass n, singularModulus n q ∈ E)
    (q : PosDefProperClass n) :
    (((singularModulusInt n hn E hmem q : 𝓞 E) : E) : ℂ) = singularModulus n q :=
  rfl

private lemma evalBivar_modularPoly_zero_ringOfIntegers (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ} (E : IntermediateField K ℂ)
    (hmem : ∀ q : PosDefProperClass n, singularModulus n q ∈ E)
    {m : ℕ} {q₁ q₂ : PosDefProperClass n}
    (h0 : ModularForm.evalBivar (ModularForm.modularPoly m)
      (singularModulus n q₁) (singularModulus n q₂) = 0) :
    ModularForm.evalBivar (ModularForm.modularPoly m)
      (singularModulusInt n hn E hmem q₁) (singularModulusInt n hn E hmem q₂) = 0 := by
  let f : 𝓞 E →+* ℂ := E.val.toRingHom.comp (algebraMap (𝓞 E) E)
  have hf_inj : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  apply hf_inj
  rw [ModularForm.map_evalBivar f, map_zero]
  exact h0

private lemma exists_singularModulus_eq_of_aut {n : ℕ} [NeZero n]
    {K : IntermediateField ℚ ℂ} {E : IntermediateField K ℂ}
    {P : ℤ[X]} (hP : P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n)
    (hmem : ∀ q : PosDefProperClass n, singularModulus n q ∈ E)
    (σ : E ≃ₐ[K] E) (q : PosDefProperClass n) :
    ∃ q' : PosDefProperClass n,
      (σ ⟨singularModulus n q, hmem q⟩ : ℂ) = singularModulus n q' := by
  let PK : K[X] := P.map (Int.castRingHom K)
  have haev_q : Polynomial.aeval (⟨singularModulus n q, hmem q⟩ : E) PK = 0 := by
    apply Subtype.ext
    change E.val (Polynomial.aeval (⟨singularModulus n q, hmem q⟩ : E) PK) = 0
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.eval₂ (algebraMap K ℂ) (singularModulus n q)
      (P.map (Int.castRingHom K)) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap K ℂ).comp (Int.castRingHom K) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval_map, hP]
    exact (isRoot_hilbertClassPolynomial_iff n).mpr ⟨q, rfl⟩
  have haev_σ : Polynomial.aeval (σ ⟨singularModulus n q, hmem q⟩) PK = 0 := by
    change Polynomial.aeval (σ.toAlgHom ⟨singularModulus n q, hmem q⟩) PK = 0
    rw [Polynomial.aeval_algHom_apply, haev_q, map_zero]
  have hroot : (hilbertClassPolynomial n).IsRoot (σ ⟨singularModulus n q, hmem q⟩ : ℂ) := by
    have h := congrArg E.val haev_σ
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h
    change Polynomial.eval₂ (algebraMap K ℂ) (σ ⟨singularModulus n q, hmem q⟩ : ℂ)
      (P.map (Int.castRingHom K)) = 0 at h
    rw [Polynomial.eval₂_map] at h
    have hcomp : (algebraMap K ℂ).comp (Int.castRingHom K) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval_map, hP] at h
    exact h
  obtain ⟨q', hq'⟩ := (isRoot_hilbertClassPolynomial_iff n).mp hroot
  exact ⟨q', hq'.symm⟩

private lemma smul_singularModulusInt_eq (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ} {E : IntermediateField K ℂ}
    (hmem : ∀ q : PosDefProperClass n, singularModulus n q ∈ E)
    {σ : E ≃ₐ[K] E} {q q' : PosDefProperClass n}
    (hσ : (σ ⟨singularModulus n q, hmem q⟩ : ℂ) = singularModulus n q') :
    σ • singularModulusInt n hn E hmem q = singularModulusInt n hn E hmem q' := by
  apply Subtype.ext
  apply Subtype.ext
  change ((algebraMap (𝓞 E) E (σ • singularModulusInt n hn E hmem q) : E) : ℂ) =
    singularModulus n q'
  rw [NumberField.algebraMap_smul_eq_apply]
  exact hσ

/-- Construct a finite set `S` of height-one primes of `𝓞 K` avoiding both the conductor of
`O_{-n}` and every nonzero difference `j(q₁) - j(q₂)` (`q₁ ≠ q₂`) in `𝓞 E`. -/
private lemma exists_badPrimes_separating_singularModuli (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (E : IntermediateField K ℂ) [NumberField E]
    (hmem : ∀ q : PosDefProperClass n, singularModulus n q ∈ E) :
    let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      TauCeti.primesDividing K (Ideal.absNorm O.conductor : ℤ)
        (absNorm_conductor_intCast_ne_zero O) ⊆ S ∧
      ∀ (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 𝔭 ∉ S →
        ∀ (Q : Ideal (𝓞 E)) [Q.LiesOver 𝔭.asIdeal] (q₁ q₂ : PosDefProperClass n),
          singularModulusInt n hn E hmem q₁ - singularModulusInt n hn E hmem q₂ ∈ Q →
          q₁ = q₂ := by
  classical
  let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
  let e : primitiveReducedForms n ≃ PosDefProperClass n :=
    Equiv.ofBijective _ (posDefProperClass_mk_primitiveReducedForms_bijective (D := n))
  let pairs := ((primitiveReducedForms n).attach ×ˢ (primitiveReducedForms n).attach).filter
    fun p ↦ p.1 ≠ p.2
  let normDiff :
      {x // x ∈ primitiveReducedForms n} × {x // x ∈ primitiveReducedForms n} → ℤ :=
    fun p ↦ (Ideal.absNorm (Ideal.span
      {singularModulusInt n hn E hmem (e p.1) - singularModulusInt n hn E hmem (e p.2)} :
        Ideal (𝓞 E)) : ℤ)
  have hnormDiff_ne : ∀ p ∈ pairs, normDiff p ≠ 0 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hdiff_ne :
        singularModulusInt n hn E hmem (e p.1) - singularModulusInt n hn E hmem (e p.2) ≠ 0 := by
      intro h0
      have heq : singularModulus n (e p.1) = singularModulus n (e p.2) := by
        have h1 := sub_eq_zero.mp h0
        simpa [coe_singularModulusInt] using congrArg (fun x : 𝓞 E ↦ ((x : E) : ℂ)) h1
      exact hne (e.injective (singularModulus_injective heq))
    have hspan_ne :
        (Ideal.span
          {singularModulusInt n hn E hmem (e p.1) - singularModulusInt n hn E hmem (e p.2)} :
          Ideal (𝓞 E)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hdiff_ne
    have hfin : Finite (𝓞 E ⧸ (Ideal.span
        {singularModulusInt n hn E hmem (e p.1) - singularModulusInt n hn E hmem (e p.2)} :
        Ideal (𝓞 E))) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ hspan_ne
    dsimp only [normDiff]
    exact_mod_cast (Ideal.absNorm_ne_zero_iff _).mpr hfin
  let N : ℤ := (Ideal.absNorm O.conductor : ℤ) * ∏ p ∈ pairs, normDiff p
  have hN_ne : N ≠ 0 :=
    mul_ne_zero (absNorm_conductor_intCast_ne_zero O) (Finset.prod_ne_zero_iff.mpr hnormDiff_ne)
  refine ⟨TauCeti.primesDividing K N hN_ne, ?_, ?_⟩
  · intro 𝔭 h𝔭
    rw [TauCeti.mem_primesDividing] at h𝔭 ⊢
    exact dvd_mul_of_dvd_left h𝔭 _
  · intro 𝔭 h𝔭 Q _ q₁ q₂ hmemQ
    by_contra hne
    let p : {x // x ∈ primitiveReducedForms n} × {x // x ∈ primitiveReducedForms n} :=
      (e.symm q₁, e.symm q₂)
    have hp_mem : p ∈ pairs := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
      intro heq
      exact hne (e.symm.injective heq)
    have hspan_le :
        Ideal.span {singularModulusInt n hn E hmem (e p.1) -
          singularModulusInt n hn E hmem (e p.2)} ≤ Q := by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [p] using hmemQ
    have hm_mem_Q : (normDiff p : 𝓞 E) ∈ Q := by
      have habs := Ideal.absNorm_mem (Ideal.span
        {singularModulusInt n hn E hmem (e p.1) - singularModulusInt n hn E hmem (e p.2)} :
          Ideal (𝓞 E))
      have hcast : (normDiff p : 𝓞 E) =
          ((Ideal.absNorm (Ideal.span
            {singularModulusInt n hn E hmem (e p.1) - singularModulusInt n hn E hmem (e p.2)} :
              Ideal (𝓞 E)) : ℕ) : 𝓞 E) := by
        simp [normDiff]
      rw [hcast]
      exact hspan_le habs
    have hm_mem_p : (normDiff p : 𝓞 K) ∈ 𝔭.asIdeal := by
      rw [Ideal.mem_of_liesOver Q 𝔭.asIdeal]
      simpa [map_intCast] using hm_mem_Q
    have hdvd_m : (TauCeti.rationalPrimeBelow 𝔭 : ℤ) ∣ normDiff p :=
      (𝔭.intCast_mem_asIdeal_iff (normDiff p)).mp hm_mem_p
    have hdvd_N : (TauCeti.rationalPrimeBelow 𝔭 : ℤ) ∣ N :=
      dvd_trans hdvd_m (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem normDiff hp_mem) _)
    exact h𝔭 ((TauCeti.mem_primesDividing hN_ne 𝔭).mpr hdvd_N)

end SingularModuliIntegers

/-! ### 3. Main Parametric Theorem: `L = H` and Shimura Reciprocity -/

private lemma singularModuliField_le_embeddedRingClassField (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (eK : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 ≃+* K)
    {H : IntermediateField K ℂ} [FiniteDimensional K H] [IsGalois K H]
    (eH : TauCeti.ClassFieldTheory.ringClassField
      (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn) ≃+* H)
    (hcomm : (algebraMap K H).comp (eK : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 →+* K) =
      (eH : TauCeti.ClassFieldTheory.ringClassField
        (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn) →+* H).comp
        (algebraMap (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)
          (TauCeti.ClassFieldTheory.ringClassField
            (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn))))
    {P : ℤ[X]} (hP : P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n)
    {L : IntermediateField K ℂ}
    (hL : L = IntermediateField.adjoin K (Set.range (singularModulus n)))
    [FiniteDimensional K L] [Normal K L]
    (hmemL : ∀ q : PosDefProperClass n, singularModulus n q ∈ L) :
    L ≤ H := by
  let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
  let ψ : TauCeti.GlobalNumberFields.Pic O ≃* (H ≃ₐ[K] H) :=
    (TauCeti.ClassFieldTheory.ringClassArtinEquiv O).trans
      (RingEquiv.algAutCongr eK eH fun c ↦ (RingHom.congr_fun hcomm c).symm)
  let M : IntermediateField K ℂ := L ⊔ H
  have hfd_M : FiniteDimensional K M := inferInstance
  have hnorm_M : Normal K M := inferInstance
  have hgal_M : IsGalois K M := ⟨⟩
  have hNF_M : NumberField M := NumberField.of_module_finite K M
  have hmemM : ∀ q : PosDefProperClass n, singularModulus n q ∈ M :=
    fun q ↦ (le_sup_left : L ≤ M) (hmemL q)
  let H_M : IntermediateField K M :=
    { carrier := {x : M | (x : ℂ) ∈ H}
      mul_mem' := fun hx hy ↦ H.mul_mem hx hy
      one_mem' := H.one_mem
      add_mem' := fun hx hy ↦ H.add_mem hx hy
      zero_mem' := H.zero_mem
      algebraMap_mem' := fun k ↦ H.algebraMap_mem k
      inv_mem' := fun _ hx ↦ H.inv_mem hx }
  obtain ⟨S_M, hS_M_sub, hS_M_sep⟩ :=
    exists_badPrimes_separating_singularModuli n hn M hmemM
  have hfix : ∀ q : PosDefProperClass n,
      (⟨singularModulus n q, hmemM q⟩ : M) ∈
        IntermediateField.fixedField H_M.fixingSubgroup := by
    intro q ⟨σ, hσ_mem⟩
    obtain ⟨𝔭_K, Q_M, h𝔭_notS, hp_prime, hQ_frob, _, hp_mem_M⟩ :=
      exists_degree_one_prime_isArithFrobAt σ S_M
    have h𝔭_notCond : 𝔭_K ∉ TauCeti.primesDividing K (Ideal.absNorm O.conductor : ℤ)
        (absNorm_conductor_intCast_ne_zero O) :=
      fun h ↦ h𝔭_notS (hS_M_sub h)
    let ιHM : H →ₐ[K] M := IntermediateField.inclusion (le_sup_right : H ≤ M)
    let ιHM_O : 𝓞 H →+* 𝓞 M := NumberField.RingOfIntegers.mapRingHom ιHM.toRingHom
    let Q_H : Ideal (𝓞 H) := Q_M.val.comap ιHM_O
    have hQ_H_prime : Q_H.IsPrime := Q_M.property.1.comap ιHM_O
    have hQ_H_lo : Q_H.LiesOver 𝔭_K.asIdeal := by
      rw [Ideal.liesOver_iff]
      ext r
      have hcomp : ιHM_O (algebraMap (𝓞 K) (𝓞 H) r) = algebraMap (𝓞 K) (𝓞 M) r := by
        apply Subtype.ext
        change ιHM (algebraMap K H (r : K)) = algebraMap K M (r : K)
        exact ιHM.commutes (r : K)
      have hloM : Q_M.val.LiesOver 𝔭_K.asIdeal := Q_M.property.2
      simp only [Q_H, Ideal.mem_comap, hcomp]
      exact Ideal.mem_of_liesOver Q_M.val 𝔭_K.asIdeal r
    have hQ_H_frob : IsArithFrobAt (𝓞 K) (1 : H ≃ₐ[K] H) Q_H := by
      have hunder : Q_H.under (𝓞 K) = Q_M.val.under (𝓞 K) := by
        have hloM : Q_M.val.LiesOver 𝔭_K.asIdeal := Q_M.property.2
        rw [← hQ_H_lo.over, ← hloM.over]
      intro x
      rw [MulSemiringAction.toAlgHom_apply, one_smul, hunder]
      change ιHM_O (x - x ^ Nat.card (𝓞 K ⧸ Q_M.val.under (𝓞 K))) ∈ Q_M.val
      rw [map_sub, map_pow]
      have hfix_x : σ • (ιHM_O x) = ιHM_O x := by
        apply Subtype.ext
        change algebraMap (𝓞 M) M (σ • ιHM_O x) = ιHM (x : H)
        rw [NumberField.algebraMap_smul_eq_apply]
        have hx_in : ιHM (x : H) ∈ H_M := (x : H).property
        exact hσ_mem ⟨ιHM (x : H), hx_in⟩
      have h := hQ_frob (ιHM_O x)
      rw [MulSemiringAction.toAlgHom_apply, hfix_x] at h
      exact h
    have hQ_H_frob' : IsArithFrobAt (𝓞 K) (ψ 1) Q_H := by rwa [map_one]
    obtain ⟨𝔭₀, hcop, hnorm_eq, hpic1⟩ :=
      frobenius_pullback_ringClassField n hn eK eH hcomm 𝔭_K h𝔭_notCond Q_H 1 hQ_H_frob'
    have hp₀_prime : (Ideal.absNorm 𝔭₀.asIdeal).Prime := hnorm_eq.symm ▸ hp_prime
    have hΦ0 := evalBivar_modularPoly_prime_picClass_mul n hn 𝔭₀ hcop hp₀_prime q
    dsimp only at hΦ0
    rw [hpic1, one_mul, ← posDefProperClassEquivPic_apply n hn q, Equiv.symm_apply_apply,
      hnorm_eq] at hΦ0
    have hΦ0_M := evalBivar_modularPoly_zero_ringOfIntegers n hn M hmemM hΦ0
    have hQ_M_prime : Q_M.val.IsPrime := Q_M.property.1
    have hQ_M_lo : Q_M.val.LiesOver 𝔭_K.asIdeal := Q_M.property.2
    have hkron := ModularForm.evalBivar_modularPoly_prime_mem_prime_ideal hp_prime hp_mem_M hΦ0_M
    have hsub_pow : singularModulusInt n hn M hmemM q -
        (singularModulusInt n hn M hmemM q) ^ Ideal.absNorm 𝔭_K.asIdeal ∈ Q_M.val := by
      rcases hkron with h | h
      · simpa using neg_mem h
      · exact h
    have hfrob_q : σ • singularModulusInt n hn M hmemM q -
        singularModulusInt n hn M hmemM q ^ Ideal.absNorm 𝔭_K.asIdeal ∈ Q_M.val :=
      isArithFrobAt_sub_pow_mem hQ_frob (singularModulusInt n hn M hmemM q)
    have hdiff_mem : σ • singularModulusInt n hn M hmemM q -
        singularModulusInt n hn M hmemM q ∈ Q_M.val := by
      have heq : σ • singularModulusInt n hn M hmemM q - singularModulusInt n hn M hmemM q =
          (σ • singularModulusInt n hn M hmemM q -
            singularModulusInt n hn M hmemM q ^ Ideal.absNorm 𝔭_K.asIdeal) -
          (singularModulusInt n hn M hmemM q -
            singularModulusInt n hn M hmemM q ^ Ideal.absNorm 𝔭_K.asIdeal) := by ring
      rw [heq]
      exact sub_mem hfrob_q hsub_pow
    obtain ⟨q', hq'⟩ := exists_singularModulus_eq_of_aut hP hmemM σ q
    have hsmul_q := smul_singularModulusInt_eq n hn hmemM hq'
    rw [hsmul_q] at hdiff_mem
    have hq_eq : q' = q := hS_M_sep 𝔭_K h𝔭_notS Q_M.val q' q hdiff_mem
    apply Subtype.ext
    change (σ ⟨singularModulus n q, hmemM q⟩ : ℂ) = singularModulus n q
    rw [hq', hq_eq]
  rw [hL, IntermediateField.adjoin_le_iff]
  rintro _ ⟨q, rfl⟩
  have hmem_HM : (⟨singularModulus n q, hmemM q⟩ : M) ∈ H_M := by
    rw [← IsGalois.fixedField_fixingSubgroup H_M]
    exact hfix q
  exact hmem_HM

private lemma exists_shimuraReciprocity_embeddedRingClassField (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (eK : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 ≃+* K)
    {H : IntermediateField K ℂ} [IsGalois K H] [NumberField H]
    (eH : TauCeti.ClassFieldTheory.ringClassField
      (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn) ≃+* H)
    (hcomm : (algebraMap K H).comp (eK : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 →+* K) =
      (eH : TauCeti.ClassFieldTheory.ringClassField
        (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn) →+* H).comp
        (algebraMap (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)
          (TauCeti.ClassFieldTheory.ringClassField
            (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn))))
    {P : ℤ[X]} (hP : P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n)
    (hmemH : ∀ q : PosDefProperClass n, singularModulus n q ∈ H) :
    ∃ eH_pic : (H ≃ₐ[K] H) ≃*
        TauCeti.GlobalNumberFields.Pic (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn),
      ∀ (σ : H ≃ₐ[K] H) (q : PosDefProperClass n),
        (σ ⟨singularModulus n q, hmemH q⟩ : ℂ) =
          singularModulus n
            ((posDefProperClassEquivPic n hn).symm
              (eH_pic σ * posDefProperClassToPic n hn q)) := by
  let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
  let ψ : TauCeti.GlobalNumberFields.Pic O ≃* (H ≃ₐ[K] H) :=
    (TauCeti.ClassFieldTheory.ringClassArtinEquiv O).trans
      (RingEquiv.algAutCongr eK eH fun c ↦ (RingHom.congr_fun hcomm c).symm)
  let ePic : PosDefProperClass n ≃ TauCeti.GlobalNumberFields.Pic O :=
    posDefProperClassEquivPic n hn
  have hact_ex : ∀ (g y : TauCeti.GlobalNumberFields.Pic O),
      ∃ z : TauCeti.GlobalNumberFields.Pic O,
        ((ψ g) ⟨singularModulus n (ePic.symm y), hmemH _⟩ : ℂ) =
          singularModulus n (ePic.symm z) := by
    intro g y
    obtain ⟨q', hq'⟩ := exists_singularModulus_eq_of_aut hP hmemH (ψ g) (ePic.symm y)
    exact ⟨ePic q', by rw [Equiv.symm_apply_apply]; exact hq'⟩
  let act : TauCeti.GlobalNumberFields.Pic O → TauCeti.GlobalNumberFields.Pic O →
      TauCeti.GlobalNumberFields.Pic O :=
    fun g y ↦ Classical.choose (hact_ex g y)
  have hact_spec : ∀ g y,
      ((ψ g) ⟨singularModulus n (ePic.symm y), hmemH _⟩ : ℂ) =
        singularModulus n (ePic.symm (act g y)) :=
    fun g y ↦ Classical.choose_spec (hact_ex g y)
  have hact_one : ∀ y, act 1 y = y := by
    intro y
    have h := hact_spec 1 y
    rw [map_one] at h
    exact ePic.symm.injective (singularModulus_injective h.symm)
  have hact_mul : ∀ g₁ g₂ y, act (g₁ * g₂) y = act g₁ (act g₂ y) := by
    intro g₁ g₂ y
    have h1 := hact_spec (g₁ * g₂) y
    have h2 := hact_spec g₂ y
    have h3 := hact_spec g₁ (act g₂ y)
    have hsub : (ψ g₂) ⟨singularModulus n (ePic.symm y), hmemH _⟩ =
        ⟨singularModulus n (ePic.symm (act g₂ y)), hmemH _⟩ := Subtype.ext h2
    rw [map_mul, AlgEquiv.mul_apply, hsub] at h1
    exact ePic.symm.injective (singularModulus_injective (h1.symm.trans h3))
  obtain ⟨S_H, hS_H_sub, hS_H_sep⟩ :=
    exists_badPrimes_separating_singularModuli n hn H hmemH
  have hact_or : ∀ g y, act g y = g * y ∨ act g (g * y) = y := by
    intro g
    obtain ⟨𝔭_K, Q_H, h𝔭_notS, hp_prime, hQ_frob, _, hp_mem_H⟩ :=
      exists_degree_one_prime_isArithFrobAt (ψ g) S_H
    have h𝔭_notCond : 𝔭_K ∉ TauCeti.primesDividing K (Ideal.absNorm O.conductor : ℤ)
        (absNorm_conductor_intCast_ne_zero O) :=
      fun h ↦ h𝔭_notS (hS_H_sub h)
    have hQ_H_prime : Q_H.val.IsPrime := Q_H.property.1
    have hQ_H_lo : Q_H.val.LiesOver 𝔭_K.asIdeal := Q_H.property.2
    obtain ⟨𝔭₀, hcop, hnorm_eq, hpic_eq⟩ :=
      frobenius_pullback_ringClassField n hn eK eH hcomm 𝔭_K h𝔭_notCond Q_H.val g hQ_frob
    have hp₀_prime : (Ideal.absNorm 𝔭₀.asIdeal).Prime := hnorm_eq.symm ▸ hp_prime
    intro y
    let q := ePic.symm y
    let q' := ePic.symm (g * y)
    have hΦ0 := evalBivar_modularPoly_prime_picClass_mul n hn 𝔭₀ hcop hp₀_prime q
    dsimp only at hΦ0
    rw [hpic_eq, ← posDefProperClassEquivPic_apply n hn q, hnorm_eq] at hΦ0
    have hq'_eq : (posDefProperClassEquivPic n hn).symm (g * ePic q) = q' := by
      change ePic.symm (g * ePic (ePic.symm y)) = q'
      rw [Equiv.apply_symm_apply]
    have hΦ0' : ModularForm.evalBivar (ModularForm.modularPoly (Ideal.absNorm 𝔭_K.asIdeal))
        (singularModulus n q') (singularModulus n q) = 0 := by
      rw [← hq'_eq]
      exact hΦ0
    have hΦ0_H := evalBivar_modularPoly_zero_ringOfIntegers n hn H hmemH hΦ0'
    have hkron := ModularForm.evalBivar_modularPoly_prime_mem_prime_ideal hp_prime hp_mem_H hΦ0_H
    have hfrob_q : (ψ g) • singularModulusInt n hn H hmemH q -
        singularModulusInt n hn H hmemH q ^ Ideal.absNorm 𝔭_K.asIdeal ∈ Q_H.val :=
      isArithFrobAt_sub_pow_mem hQ_frob (singularModulusInt n hn H hmemH q)
    have hfrob_q' : (ψ g) • singularModulusInt n hn H hmemH q' -
        singularModulusInt n hn H hmemH q' ^ Ideal.absNorm 𝔭_K.asIdeal ∈ Q_H.val :=
      isArithFrobAt_sub_pow_mem hQ_frob (singularModulusInt n hn H hmemH q')
    have hsmul_q : (ψ g) • singularModulusInt n hn H hmemH q =
        singularModulusInt n hn H hmemH (ePic.symm (act g y)) :=
      smul_singularModulusInt_eq n hn hmemH (hact_spec g y)
    have hsmul_q' : (ψ g) • singularModulusInt n hn H hmemH q' =
        singularModulusInt n hn H hmemH (ePic.symm (act g (g * y))) :=
      smul_singularModulusInt_eq n hn hmemH (hact_spec g (g * y))
    rcases hkron with h | h
    · right
      have hdiff : singularModulusInt n hn H hmemH (ePic.symm (act g (g * y))) -
          singularModulusInt n hn H hmemH q ∈ Q_H.val := by
        rw [← hsmul_q']
        have heq : (ψ g) • singularModulusInt n hn H hmemH q' -
            singularModulusInt n hn H hmemH q =
            ((ψ g) • singularModulusInt n hn H hmemH q' -
              singularModulusInt n hn H hmemH q' ^ Ideal.absNorm 𝔭_K.asIdeal) +
            (singularModulusInt n hn H hmemH q' ^ Ideal.absNorm 𝔭_K.asIdeal -
              singularModulusInt n hn H hmemH q) := by ring
        rw [heq]
        exact add_mem hfrob_q' h
      exact ePic.symm.injective (hS_H_sep 𝔭_K h𝔭_notS Q_H.val _ _ hdiff)
    · left
      have hdiff : singularModulusInt n hn H hmemH (ePic.symm (act g y)) -
          singularModulusInt n hn H hmemH q' ∈ Q_H.val := by
        rw [← hsmul_q]
        have heq : (ψ g) • singularModulusInt n hn H hmemH q -
            singularModulusInt n hn H hmemH q' =
            ((ψ g) • singularModulusInt n hn H hmemH q -
              singularModulusInt n hn H hmemH q ^ Ideal.absNorm 𝔭_K.asIdeal) -
            (singularModulusInt n hn H hmemH q' -
              singularModulusInt n hn H hmemH q ^ Ideal.absNorm 𝔭_K.asIdeal) := by ring
        rw [heq]
        exact sub_mem hfrob_q h
      exact ePic.symm.injective (hS_H_sep 𝔭_K h𝔭_notS Q_H.val _ _ hdiff)
  have hact_pm : ∀ g y, act g y = g * y ∨ act g y = g⁻¹ * y :=
    fun g ↦ act_eq_mul_or_inv_mul_of_or act hact_one hact_mul (hact_or g)
  have hact_rigid := sign_rigidity_abelian act hact_mul hact_pm
  rcases hact_rigid with hpos | hneg
  · refine ⟨ψ.symm, fun σ q ↦ ?_⟩
    have h := hact_spec (ψ.symm σ) (ePic q)
    rw [MulEquiv.apply_symm_apply, hpos] at h
    have hq : ePic.symm (ePic q) = q := ePic.symm_apply_apply q
    have hsub : (⟨singularModulus n (ePic.symm (ePic q)), hmemH _⟩ : H) =
        ⟨singularModulus n q, hmemH q⟩ := Subtype.ext (congrArg (singularModulus n) hq)
    have h1 : ePic q = posDefProperClassToPic n hn q := posDefProperClassEquivPic_apply n hn q
    rw [hsub, h1] at h
    exact h
  · refine ⟨ψ.symm.trans (MulEquiv.inv (TauCeti.GlobalNumberFields.Pic O)), fun σ q ↦ ?_⟩
    have h := hact_spec (ψ.symm σ) (ePic q)
    rw [MulEquiv.apply_symm_apply, hneg] at h
    have hq : ePic.symm (ePic q) = q := ePic.symm_apply_apply q
    have hsub : (⟨singularModulus n (ePic.symm (ePic q)), hmemH _⟩ : H) =
        ⟨singularModulus n q, hmemH q⟩ := Subtype.ext (congrArg (singularModulus n) hq)
    have h1 : ePic q = posDefProperClassToPic n hn q := posDefProperClassEquivPic_apply n hn q
    rw [hsub, h1] at h
    rw [MulEquiv.trans_apply, MulEquiv.inv_apply]
    exact h

public section

/-- **First Main Theorem of Complex Multiplication and Shimura Reciprocity (parametric form)**:
given `K = range(φ)` and `L = K({j(q)})` inside `ℂ`, proves all six conjuncts of
`complexMultiplication_ringClassField`. -/
theorem complexMultiplication_ringClassField_parametric (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {K : IntermediateField ℚ ℂ}
    (hK : K = (QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)).fieldRange)
    {L : IntermediateField K ℂ}
    (hL : L = IntermediateField.adjoin K (Set.range (singularModulus n)))
    (hmemL : ∀ q : PosDefProperClass n, singularModulus n q ∈ L) :
    (∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n) ∧
    (∀ q : PosDefProperClass n,
      IntermediateField.adjoin K {singularModulus n q} = L) ∧
    FiniteDimensional K L ∧
    IsGalois K L ∧
    IsMulCommutative (L ≃ₐ[K] L) ∧
    ∃ e : (L ≃ₐ[K] L) ≃*
        TauCeti.GlobalNumberFields.Pic (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn),
      ∀ (σ : L ≃ₐ[K] L) (q : PosDefProperClass n),
        (σ ⟨singularModulus n q, hmemL q⟩ : ℂ) =
          singularModulus n
            ((posDefProperClassEquivPic n hn).symm (e σ * posDefProperClassToPic n hn q)) := by
  rcases hK with rfl
  rcases hL with rfl
  -- Step 0: Set up `K₀`, `O`, `H₀`, `K`, `L`, and the Hilbert class polynomial `P ∈ ℤ[X]`.
  let K₀ := QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0
  let O := TauCeti.QuadraticOrder.numberFieldOrder (-n) hn
  let H₀ := TauCeti.ClassFieldTheory.ringClassField O
  let φ := QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)
  let K : IntermediateField ℚ ℂ := φ.fieldRange
  let L : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (singularModulus n))
  let eK : K₀ ≃ₐ[ℚ] K := complexEmbeddingEquivFieldRange n
  have hfd_K : FiniteDimensional ℚ K := eK.toLinearEquiv.finiteDimensional
  have hNF_K : NumberField K := ⟨⟩
  obtain ⟨P, hP⟩ := exists_intPoly_map_eq_hilbertClassPolynomial n hn
  let PK : K[X] := P.map (Int.castRingHom K)
  have hPK_map : PK.map (algebraMap K ℂ) = hilbertClassPolynomial n := by
    rw [Polynomial.map_map]
    have hcomp : (algebraMap K ℂ).comp (Int.castRingHom K) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp, hP]
  have hPK_ne : PK ≠ 0 := by
    intro h0
    have h1 : hilbertClassPolynomial n = 0 := by rw [← hPK_map, h0, Polynomial.map_zero]
    exact (monic_hilbertClassPolynomial n).ne_zero h1
  have hrootSet : PK.rootSet ℂ = Set.range (singularModulus n) := by
    ext z
    rw [Polynomial.mem_rootSet_of_ne hPK_ne]
    change Polynomial.eval₂ (algebraMap K ℂ) z PK = 0 ↔ _
    rw [← Polynomial.eval_map, hPK_map]
    exact isRoot_hilbertClassPolynomial_iff n
  have hL_split : PK.IsSplittingField K L := by
    have hL_eq : L = IntermediateField.adjoin K (PK.rootSet ℂ) := by rw [hrootSet]
    rw [hL_eq]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfd_L : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L PK
  have hnorm_L : Normal K L := Normal.of_isSplittingField PK
  have hgal_L : IsGalois K L := ⟨⟩
  -- Step 1: Embed `H₀` into `ℂ` over `φ`, producing `H : IntermediateField K ℂ`.
  obtain ⟨ι, hι⟩ :=
    exists_ringHom_extension_complex (K₀ := K₀) (H₀ := H₀) φ.toRingHom
  let H : IntermediateField K ℂ :=
    { ι.fieldRange with
      algebraMap_mem' := fun ⟨_, w, hw⟩ ↦ ⟨algebraMap K₀ H₀ w, by
        change ι (algebraMap K₀ H₀ w) = _
        rw [← RingHom.comp_apply, hι]
        exact hw⟩ }
  let eH : H₀ ≃+* H :=
    RingEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨ι x, ⟨x, rfl⟩⟩
         map_one' := Subtype.ext (map_one ι)
         map_mul' := fun x y ↦ Subtype.ext (map_mul ι x y)
         map_zero' := Subtype.ext (map_zero ι)
         map_add' := fun x y ↦ Subtype.ext (map_add ι x y) } : H₀ →+* H)
      ⟨fun _ _ h ↦ ι.injective (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hcomm : (algebraMap K H).comp (eK.toRingEquiv : K₀ →+* K) =
      (eH : H₀ →+* H).comp (algebraMap K₀ H₀) := by
    ext w
    change (eK w : ℂ) = ι (algebraMap K₀ H₀ w)
    rw [← RingHom.comp_apply, hι]
    rfl
  have hfd_H : FiniteDimensional K H := finiteDimensional_of_ringEquiv eK.toRingEquiv eH hcomm
  have hnorm_H : Normal K H := Normal.of_equiv_equiv hcomm
  have hgal_H : IsGalois K H := ⟨⟩
  have hNF_H : NumberField H := NumberField.of_module_finite K H
  -- Step 2: `L ≤ H`.
  have hLH : L ≤ H :=
    singularModuliField_le_embeddedRingClassField n hn eK.toRingEquiv eH hcomm hP rfl hmemL
  -- Step 3: Shimura reciprocity on `H`.
  have hmemH : ∀ q : PosDefProperClass n, singularModulus n q ∈ H := fun q ↦ hLH (hmemL q)
  obtain ⟨eH_pic, heH_pic⟩ :=
    exists_shimuraReciprocity_embeddedRingClassField n hn eK.toRingEquiv eH hcomm hP hmemH
  -- Step 4: Every single `singularModulus n q` generates `H`, so `K(j(q)) = H = L`.
  let ePic : PosDefProperClass n ≃ TauCeti.GlobalNumberFields.Pic O :=
    posDefProperClassEquivPic n hn
  have hgenH : ∀ q : PosDefProperClass n,
      IntermediateField.adjoin K {singularModulus n q} = H := by
    intro q₀
    let F : IntermediateField K ℂ := IntermediateField.adjoin K {singularModulus n q₀}
    have hFH : F ≤ H := IntermediateField.adjoin_le_iff.mpr (by simpa using hmemH q₀)
    let F_H : IntermediateField K H :=
      { carrier := {x : H | (x : ℂ) ∈ F}
        mul_mem' := fun hx hy ↦ F.mul_mem hx hy
        one_mem' := F.one_mem
        add_mem' := fun hx hy ↦ F.add_mem hx hy
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun k ↦ F.algebraMap_mem k
        inv_mem' := fun _ hx ↦ F.inv_mem hx }
    have hfix_bot : F_H.fixingSubgroup = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro σ hσ
      have hq₀_mem_FH : (⟨singularModulus n q₀, hmemH q₀⟩ : H) ∈ F_H :=
        IntermediateField.mem_adjoin_simple_self K (singularModulus n q₀)
      have hσ_fix : (σ ⟨singularModulus n q₀, hmemH q₀⟩ : ℂ) = singularModulus n q₀ :=
        congrArg Subtype.val (hσ ⟨⟨singularModulus n q₀, hmemH q₀⟩, hq₀_mem_FH⟩)
      rw [heH_pic σ q₀] at hσ_fix
      have hq_eq := singularModulus_injective hσ_fix
      have hpic_eq : eH_pic σ * posDefProperClassToPic n hn q₀ =
          posDefProperClassToPic n hn q₀ :=
        ((posDefProperClassEquivPic n hn).symm_apply_eq.mp hq_eq).trans
          (posDefProperClassEquivPic_apply n hn q₀)
      exact eH_pic.injective
        ((mul_right_cancel (hpic_eq.trans (one_mul _).symm)).trans (map_one eH_pic).symm)
    have hFH_top : F_H = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup F_H, hfix_bot, IntermediateField.fixedField_bot]
    refine le_antisymm hFH fun z hz ↦ ?_
    have hz' : (⟨z, hz⟩ : H) ∈ F_H := hFH_top.symm ▸ IntermediateField.mem_top
    exact hz'
  have hLH_eq : L = H := by
    refine le_antisymm hLH ?_
    let q₀ : PosDefProperClass n := ePic.symm 1
    rw [← hgenH q₀]
    exact IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin K _ ⟨q₀, rfl⟩))
  -- Step 5: Transport the reciprocity isomorphism from `H` to `L` and package all six conjuncts.
  let eLH : L ≃ₐ[K] H := IntermediateField.equivOfEq hLH_eq
  let e_final : (L ≃ₐ[K] L) ≃* TauCeti.GlobalNumberFields.Pic O :=
    (AlgEquiv.autCongr eLH).trans eH_pic
  have hcomm_gal : IsMulCommutative (L ≃ₐ[K] L) :=
    IsMulCommutative.of_comm fun σ τ ↦ e_final.injective (by rw [map_mul, map_mul, mul_comm])
  refine ⟨⟨P, hP⟩, fun q ↦ (hgenH q).trans hLH_eq.symm, hfd_L, hgal_L,
    hcomm_gal, e_final, ?_⟩
  intro σ q
  have h := heH_pic (AlgEquiv.autCongr eLH σ) q
  have hsub :
      eLH.symm ⟨singularModulus n q, hmemH q⟩ = ⟨singularModulus n q, hmemL q⟩ := rfl
  have hcoe : ((AlgEquiv.autCongr eLH σ) ⟨singularModulus n q, hmemH q⟩ : ℂ) =
      (σ ⟨singularModulus n q, hmemL q⟩ : ℂ) := by
    change (eLH (σ (eLH.symm ⟨singularModulus n q, hmemH q⟩)) : ℂ) = _
    rw [hsub]
    rfl
  rw [← hcoe]
  exact h

end

end TauCeti.BinaryQuadraticForm
