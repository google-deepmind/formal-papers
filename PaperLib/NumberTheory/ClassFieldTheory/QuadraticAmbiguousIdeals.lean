module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.RingTheory.DedekindDomain.Factorization

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Ambiguous Fractional Ideals and Hilbert 90 for Quadratic Extensions

For a quadratic extension `K / k` of number fields, this module develops the ideal-theoretic and
cohomological toolkit needed for Chevalley's ambiguous class number formula under standard Lean
axioms:

* Hilbert's Theorem 90 for elements (`NumberField.hilbert90_quadratic`) and for fractional ideals
  (`NumberField.frac_hilbert90`) of `K / k`;
* the norm-ideal formula `I * σ(I) = N_{K/k}(I) 𝓞 K` (`NumberField.ideal_mul_map_eq_relNorm_map`);
* the Galois action on height-one primes and fractional ideals (`NumberField.heightOneMap`,
  `NumberField.fracGal`, `NumberField.fixedFracSubgroup`);
* injectivity of ideal extension `NumberField.extFrac` and the index formula
  `[I_K^G : ext(I_k)] = 2 ^ r_fin` (`NumberField.extFrac_injective_and_index`).

## References

* Mohamed Mahmoud Chems-Eddin, *The rank of the 2-class group of some fields with large degree*,
  arXiv:2001.00865 (2020) (source licensed under CC BY 4.0).
-/

public section

open IsDedekindDomain NumberField TauCeti
open scoped NumberField nonZeroDivisors Pointwise

namespace NumberField

section QuadraticIdeals

private theorem quadratic_galois_props {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) :
    Algebra.IsQuadraticExtension k K ∧ IsGalois k K ∧ IsCyclic (K ≃ₐ[k] K) ∧
      IsAbelianGalois k K ∧ Nat.card (K ≃ₐ[k] K) = 2 := by
  have : Module.Finite k K := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  have : IsGalois k K := Algebra.IsQuadraticExtension.isGalois k K
  have hcard : Nat.card (K ≃ₐ[k] K) = 2 := Algebra.IsQuadraticExtension.card_algEquiv_eq_two k K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (K ≃ₐ[k] K) := isCyclic_of_prime_card hcard
  have : CommGroup (K ≃ₐ[k] K) := IsCyclic.commGroup
  exact ⟨‹_›, ‹_›, hcyc, IsAbelianGalois.mk, hcard⟩

/-- Hilbert's Theorem 90 for units of a quadratic extension `K / k`: if `N_{K/k}(x) = 1` and
`σ ≠ 1` is the nontrivial `k`-automorphism of `K`, then `x = σ(y) / y` for some `y : Kˣ`. -/
theorem hilbert90_quadratic {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2)
    {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1) {x : Kˣ} (hx : Algebra.norm k (x : K) = 1) :
    ∃ y : Kˣ, Units.map σ.toMonoidHom y / y = x := by
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  have hxσ : (x : K) * σ (x : K) = 1 := by
    rw [← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k K hσ (x : K), hx, map_one]
  have hσx : σ (x : K) = ((x⁻¹ : Kˣ) : K) := by
    apply mul_left_cancel₀ x.ne_zero
    rw [hxσ, Units.val_inv_eq_inv_val, mul_inv_cancel₀ x.ne_zero]
  by_cases hneg : (x : K) = -1
  · obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap k K
    have hne : σ θ - θ ≠ 0 := Algebra.IsQuadraticExtension.apply_sub_self_ne_zero k K hσ hθ
    refine ⟨Units.mk0 (σ θ - θ) hne, Units.ext ?_⟩
    have hσσ : σ (σ θ) = θ := by
      have hmul := DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self k K σ) θ
      rw [AlgEquiv.mul_apply, AlgEquiv.one_apply] at hmul
      exact hmul
    rw [Units.val_div_eq_div_val, Units.coe_map]
    change σ (σ θ - θ) / (σ θ - θ) = (x : K)
    rw [map_sub, hσσ, hneg, div_eq_iff hne]
    ring
  · have hne : 1 + (x : K) ≠ 0 := by
      intro h0
      exact hneg (eq_neg_of_add_eq_zero_right h0)
    let y : Kˣ := (Units.mk0 (1 + (x : K)) hne)⁻¹
    refine ⟨y, Units.ext ?_⟩
    rw [Units.val_div_eq_div_val, Units.coe_map]
    change σ (1 + (x : K))⁻¹ / (1 + (x : K))⁻¹ = (x : K)
    rw [map_inv₀, inv_div_inv, map_add, map_one, hσx, Units.val_inv_eq_inv_val]
    rw [div_eq_iff (by
      intro h0
      have : (x : K) = -1 := by
        have h1 : (x : K)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
        simpa using congrArg Inv.inv h1
      exact hneg this)]
    field_simp [x.ne_zero]
    ring

private theorem primesOver_card_mul_ramificationIdxIn_mul_inertiaDegIn_eq_two
    {k K : Type*} [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]
    (hdeg : Module.finrank k K = 2) (p : HeightOneSpectrum (𝓞 k)) :
    (p.asIdeal.primesOver (𝓞 K)).ncard *
      (p.asIdeal.ramificationIdxIn (𝓞 K) * p.asIdeal.inertiaDegIn (𝓞 K)) = 2 := by
  have ⟨_, _, _, _, hcard⟩ := quadratic_galois_props hdeg
  let _ : MulSemiringAction (K ≃ₐ[k] K) (𝓞 K) :=
    IsIntegralClosure.MulSemiringAction (𝓞 k) k K (𝓞 K)
  have : IsGaloisGroup (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) k K
  have hid :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 K) (K ≃ₐ[k] K)
  rwa [hcard] at hid

/-- For a quadratic extension `K / k` with nontrivial automorphism `σ`, every integral ideal
`I` of `𝓞 K` satisfies `I * σ(I) = (N_{K/k}(I)) 𝓞 K`. -/
theorem ideal_mul_map_eq_relNorm_map {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1)
    (I : Ideal (𝓞 K)) :
    I * I.map (RingOfIntegers.mapAlgEquiv σ) =
      (Ideal.relNorm (𝓞 k) I).map (algebraMap (𝓞 k) (𝓞 K)) := by
  suffices h : ∀ (g : 𝓞 K →+* 𝓞 K), (∀ x, g x = RingOfIntegers.mapAlgEquiv σ x) →
      I * I.map g = (Ideal.relNorm (𝓞 k) I).map (algebraMap (𝓞 k) (𝓞 K)) by
    exact h _ fun _ ↦ rfl
  intro g hg
  by_cases hI : I = ⊥
  · simp [hI]
  rw [← Ideal.prod_normalizedFactors_eq_self hI]
  refine Multiset.prod_induction (fun J : Ideal (𝓞 K) ↦
    J * J.map g = (Ideal.relNorm (𝓞 k) J).map (algebraMap (𝓞 k) (𝓞 K))) _ ?_ ?_ ?_
  · intro J₁ J₂ h₁ h₂
    rw [Ideal.map_mul, map_mul, Ideal.map_mul, ← h₁, ← h₂]
    exact mul_mul_mul_comm _ _ _ _
  · simp [Ideal.map_top]
  · intro P hP
    classical
    have ⟨_, _, _, _, hcard⟩ := quadratic_galois_props hdeg
    have hg_eq : g = (RingOfIntegers.mapAlgEquiv σ).toRingEquiv := RingHom.ext hg
    have hPne : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
    have hPp : P.IsPrime :=
      Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
    have hPm : P.IsMaximal := hPp.isMaximal hPne
    let p : Ideal (𝓞 k) := P.under (𝓞 k)
    have hpne : p ≠ ⊥ := fun hp0 ↦ hPne <| by
      have : P.LiesOver (⊥ : Ideal (𝓞 k)) := hp0 ▸ inferInstance
      exact Ideal.eq_bot_of_liesOver_bot (𝓞 k) P
    have hpp : p.IsPrime := Ideal.isPrime_of_liesOver P p
    have hpm : p.IsMaximal := hpp.isMaximal hpne
    have hid := primesOver_card_mul_ramificationIdxIn_mul_inertiaDegIn_eq_two hdeg ⟨p, hpp, hpne⟩
    have hrel : Ideal.relNorm (𝓞 k) P = p ^ P.inertiaDeg (𝓞 k) :=
      Ideal.relNorm_eq_pow_of_isMaximal P p
    let _ : MulSemiringAction (K ≃ₐ[k] K) (𝓞 K) :=
      IsIntegralClosure.MulSemiringAction (𝓞 k) k K (𝓞 K)
    have : IsGaloisGroup (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) :=
      IsGaloisGroup.of_isFractionRing (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) k K
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (K ≃ₐ[k] K),
      Ideal.inertiaDegIn_eq_inertiaDeg p P (K ≃ₐ[k] K)] at hid
    have hmap' : p.map (algebraMap (𝓞 k) (𝓞 K)) =
        (∏ Q ∈ (p.primesOver (𝓞 K)).toFinset, Q) ^ P.ramificationIdx (𝓞 k) := by
      rw [Ideal.map_algebraMap_eq_finsetProd_pow hpne, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun Q hQ ↦ congrArg (Q ^ ·) ?_
      rw [Set.mem_toFinset] at hQ
      have := hQ.1; have := hQ.2
      exact Ideal.ramificationIdx_eq_of_isGaloisGroup p Q P (K ≃ₐ[k] K)
    have hmap_sig : P.map g ∈ p.primesOver (𝓞 K) := by
      refine ⟨hg_eq ▸ Ideal.map_isPrime_of_equiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv, ?_⟩
      rw [Ideal.liesOver_iff, Ideal.under_def]; ext r
      simp only [Ideal.mem_comap]
      rw [Ideal.mem_map_iff_of_surjective g (fun y ↦ by
        obtain ⟨x, hx⟩ := (RingOfIntegers.mapAlgEquiv σ).surjective y
        exact ⟨x, (hg x).trans hx⟩)]
      refine ⟨fun hr ↦ ⟨algebraMap (𝓞 k) (𝓞 K) r, Ideal.mem_comap.mp hr,
        (hg _).trans ((RingOfIntegers.mapAlgEquiv σ).commutes r)⟩, fun ⟨y, hy, hyr⟩ ↦ ?_⟩
      rw [hg, ← (RingOfIntegers.mapAlgEquiv σ).commutes r] at hyr
      obtain rfl := (RingOfIntegers.mapAlgEquiv σ).injective hyr
      exact (P.over_def p).symm ▸ Ideal.mem_comap.mp hy
    have hr_pos := (IsDedekindDomain.primesOver_ncard_ne_zero p (𝓞 K)).bot_lt
    have he_pos := Ideal.ramificationIdx_pos (𝓞 k) P
    have hf_pos := Ideal.inertiaDeg_pos P (𝓞 k)
    have hr_le : (p.primesOver (𝓞 K)).ncard ≤ 2 :=
      hid ▸ Nat.le_mul_of_pos_right _ (mul_pos he_pos hf_pos)
    have he_le : P.ramificationIdx (𝓞 k) ≤ 2 :=
      hid ▸ le_trans (Nat.le_mul_of_pos_right _ hf_pos) (Nat.le_mul_of_pos_left _ hr_pos)
    have hcard_fin : (p.primesOver (𝓞 K)).toFinset.card = (p.primesOver (𝓞 K)).ncard :=
      (Set.ncard_eq_toFinset_card' _).symm
    have h_one (hr1 : (p.primesOver (𝓞 K)).ncard = 1) :
        (p.primesOver (𝓞 K)).toFinset = {P} ∧ P.map g = P := by
      have hset : (p.primesOver (𝓞 K)).toFinset = {P} := by
        have hmem : P ∈ (p.primesOver (𝓞 K)).toFinset := Set.mem_toFinset.mpr ⟨hPp, inferInstance⟩
        exact (Finset.card_eq_one.mp (hcard_fin.trans hr1)).elim fun Q hQ ↦
          (hQ ▸ Finset.mem_singleton.mp (hQ ▸ hmem) ▸ rfl)
      have hmem : P.map g ∈ (p.primesOver (𝓞 K)).toFinset :=
        Set.mem_toFinset.mpr hmap_sig
      exact ⟨hset, by rwa [hset, Finset.mem_singleton] at hmem⟩
    rcases (by omega : (p.primesOver (𝓞 K)).ncard = 1 ∨ (p.primesOver (𝓞 K)).ncard = 2) with
        hr1 | hr2
    · rcases (by omega : P.ramificationIdx (𝓞 k) = 1 ∨ P.ramificationIdx (𝓞 k) = 2) with
          he1 | he2
      · have hf2 : P.inertiaDeg (𝓞 k) = 2 := by rw [hr1, he1] at hid; omega
        rcases h_one hr1 with ⟨hset, hfix⟩
        rw [hfix, ← sq, hrel, hf2, Ideal.map_pow, hmap', he1, pow_one, hset,
          Finset.prod_singleton]
      · have hf1 : P.inertiaDeg (𝓞 k) = 1 := by rw [hr1, he2] at hid; omega
        rcases h_one hr1 with ⟨hset, hfix⟩
        rw [hfix, ← sq, hrel, hf1, pow_one, hmap', he2, hset, Finset.prod_singleton]
    · have he1 : P.ramificationIdx (𝓞 k) = 1 := by rw [hr2] at hid; nlinarith
      have hf1 : P.inertiaDeg (𝓞 k) = 1 := by rw [hr2, he1] at hid; nlinarith
      rw [hrel, hf1, pow_one, hmap', he1, pow_one]
      have hne_sig : P.map g ≠ P := fun heq ↦ by
        have horbit := Algebra.IsInvariant.orbit_eq_primesOver (𝓞 k) (𝓞 K) (K ≃ₐ[k] K) p P
        have hfix : ∀ τ : K ≃ₐ[k] K, τ • P = P := fun τ ↦ by
          rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k K hσ τ with rfl | hτ
          · exact one_smul _ P
          · rw [hτ, Ideal.pointwise_smul_def]
            have hring : MulSemiringAction.toRingHom (K ≃ₐ[k] K) (𝓞 K) σ = g := by
              ext x
              rw [hg x]
              change (algebraMap (𝓞 K) K) (galRestrict (𝓞 k) k K (𝓞 K) σ x) =
                (algebraMap (𝓞 K) K) (RingOfIntegers.mapAlgEquiv σ x)
              simp [galRestrict]
            rwa [hring]
        have hsub : p.primesOver (𝓞 K) = {P} := by
          rw [← horbit]; ext Q; simp [MulAction.mem_orbit_iff, hfix, eq_comm]
        rw [hsub, Set.ncard_singleton] at hr2; omega
      have hset : (p.primesOver (𝓞 K)).toFinset = {P, P.map g} := by
        symm
        refine Finset.eq_of_subset_of_card_le (fun Q hQ ↦ ?_)
          (by rw [Finset.card_pair hne_sig.symm, hcard_fin, hr2])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl
        · exact Set.mem_toFinset.mpr ⟨hPp, inferInstance⟩
        · exact Set.mem_toFinset.mpr hmap_sig
      rw [hset, Finset.prod_pair hne_sig.symm]

end QuadraticIdeals

section GaloisFractionalIdeals

/-- The action of a `k`-automorphism `σ` of `K` on height-one prime spectra of `𝓞 K`. -/
noncomputable def heightOneMap {k K : Type*} [Field k] [Field K]
    [Algebra k K] (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.map (RingOfIntegers.mapAlgEquiv σ : 𝓞 K →+* 𝓞 K)
  isPrime := by
    have h : w.asIdeal.map (RingOfIntegers.mapAlgEquiv σ : 𝓞 K →+* 𝓞 K) =
        w.asIdeal.map (RingOfIntegers.mapAlgEquiv σ).toRingEquiv := by ext x; rfl
    rw [h]
    exact Ideal.map_isPrime_of_equiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  ne_bot := by
    intro h0
    exact w.ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (RingOfIntegers.mapAlgEquiv σ).injective).mp h0)

/-- The underlying prime ideal of `heightOneMap σ w` is the image of `w.asIdeal` under `σ`. -/
@[simp]
theorem heightOneMap_asIdeal {k K : Type*} [Field k] [Field K]
    [Algebra k K] (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    (heightOneMap σ w).asIdeal = w.asIdeal.map (RingOfIntegers.mapAlgEquiv σ : 𝓞 K →+* 𝓞 K) := by
  rfl

/-- In a quadratic extension `K / k`, `heightOneMap σ` is an involution on `HeightOneSpectrum`. -/
theorem heightOneMap_involutive {k K : Type*} [Field k] [Field K]
    [Algebra k K] (hdeg : Module.finrank k K = 2) (σ : K ≃ₐ[k] K)
    (w : HeightOneSpectrum (𝓞 K)) :
    heightOneMap σ (heightOneMap σ w) = w := by
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  have hmul : σ * σ = 1 := Algebra.IsQuadraticExtension.algEquiv_mul_self k K σ
  apply HeightOneSpectrum.asIdeal_injective
  rw [heightOneMap_asIdeal, heightOneMap_asIdeal, Ideal.map_map]
  have hid : (RingOfIntegers.mapAlgEquiv σ : 𝓞 K →+* 𝓞 K).comp
      (RingOfIntegers.mapAlgEquiv σ : 𝓞 K →+* 𝓞 K) = RingHom.id (𝓞 K) := by
    ext x
    change σ (σ (x : K)) = (x : K)
    rw [← AlgEquiv.mul_apply, hmul, AlgEquiv.one_apply]
  rw [hid, Ideal.map_id]

/-- Applying a `k`-automorphism `σ` preserves the contracted prime ideal in `𝓞 k`. -/
@[simp]
theorem heightOneMap_under {k K : Type*} [Field k] [Field K]
    [Algebra k K] (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    (heightOneMap σ w).under (𝓞 k) = w.under (𝓞 k) := by
  apply HeightOneSpectrum.asIdeal_injective
  change (heightOneMap σ w).asIdeal.under (𝓞 k) = w.asIdeal.under (𝓞 k)
  rw [heightOneMap_asIdeal]
  ext r
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapAlgEquiv σ : 𝓞 K →+* 𝓞 K)
    (RingOfIntegers.mapAlgEquiv σ).surjective]
  constructor
  · rintro ⟨y, hy, hyr⟩
    rw [← (RingOfIntegers.mapAlgEquiv σ).commutes r] at hyr
    have hy' : y = algebraMap (𝓞 k) (𝓞 K) r := (RingOfIntegers.mapAlgEquiv σ).injective hyr
    rwa [hy'] at hy
  · intro hr
    exact ⟨algebraMap (𝓞 k) (𝓞 K) r, hr, (RingOfIntegers.mapAlgEquiv σ).commutes r⟩

/-- The multiplicative automorphism of invertible fractional ideals of `K` induced by `σ`. -/
noncomputable def fracGal {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (σ : K ≃ₐ[k] K) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ ≃* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mapEquiv
    (FractionalIdeal.ringEquivOfRingEquiv K K (RingOfIntegers.mapAlgEquiv σ).toRingEquiv).toMulEquiv

/-- Unfolding lemma for `fracGal`. -/
theorem fracGal_def {k K : Type*} [Field k] [Field K] [NumberField K]
    [Algebra k K] (σ : K ≃ₐ[k] K) :
    fracGal σ = Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K
      (RingOfIntegers.mapAlgEquiv σ).toRingEquiv).toMulEquiv := by
  rfl

/-- Underlying fractional ideal of `fracGal σ A`. -/
@[simp]
theorem coe_fracGal {k K : Type*} [Field k] [Field K] [NumberField K]
    [Algebra k K] (σ : K ≃ₐ[k] K) (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (fracGal σ A : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.ringEquivOfRingEquiv K K (RingOfIntegers.mapAlgEquiv σ).toRingEquiv
        (A : FractionalIdeal (𝓞 K)⁰ K) := by
  rfl

/-- `fracGal σ` permutes prime fractional ideals via `heightOneMap σ`. -/
@[simp]
theorem fracGal_unitOfPrime {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    fracGal σ (w.unitOfPrime K) = (heightOneMap σ w).unitOfPrime K := by
  apply Units.val_inj.mp
  rw [coe_fracGal, HeightOneSpectrum.coe_unitOfPrime, HeightOneSpectrum.coe_unitOfPrime,
    FractionalIdeal.ringEquivOfRingEquiv_coeIdeal]
  rfl

/-- In a quadratic extension `K / k`, `fracGal σ` is an involution. -/
theorem fracGal_involutive {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) (σ : K ≃ₐ[k] K)
    (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    fracGal σ (fracGal σ A) = A := by
  have : Algebra.IsQuadraticExtension k K := ⟨hdeg⟩
  have hmul : σ * σ = 1 := Algebra.IsQuadraticExtension.algEquiv_mul_self k K σ
  have hring : (RingOfIntegers.mapAlgEquiv σ).toRingEquiv.trans
      (RingOfIntegers.mapAlgEquiv σ).toRingEquiv = RingEquiv.refl (𝓞 K) := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    apply RingOfIntegers.ext
    change σ (σ (x : K)) = (x : K)
    rw [← AlgEquiv.mul_apply, hmul, AlgEquiv.one_apply]
  apply Units.val_inj.mp
  rw [coe_fracGal, coe_fracGal, ← FractionalIdeal.ringEquivOfRingEquiv_trans_apply, hring,
    FractionalIdeal.ringEquivOfRingEquiv_refl]
  rfl

/-- The `w`-adic valuation of `fracGal σ A` equals the `(heightOneMap σ w)`-adic valuation of
`A`. -/
theorem count_fracGal {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) (σ : K ≃ₐ[k] K)
    (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (w : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K w (fracGal σ A : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.count K (heightOneMap σ w) (A : FractionalIdeal (𝓞 K)⁰ K) := by
  let e : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K) :=
    { toFun := heightOneMap σ
      invFun := heightOneMap σ
      left_inv := heightOneMap_involutive hdeg σ
      right_inv := heightOneMap_involutive hdeg σ }
  have hfac := FractionalIdeal.finprod_unitOfPrime_zpow_count A
  have hsupp :=
    FractionalIdeal.hasFiniteMulSupport_zpow_count (A : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)
  have hee (v : HeightOneSpectrum (𝓞 K)) : e (e v) = v := heightOneMap_involutive hdeg σ v
  have hmap : fracGal σ A =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        v.unitOfPrime K ^ FractionalIdeal.count K (e v) (A : FractionalIdeal (𝓞 K)⁰ K) := by
    conv_lhs => rw [hfac]
    rw [map_finprod (fracGal σ) hsupp]
    have hcongr : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
          fracGal σ (v.unitOfPrime K ^
            FractionalIdeal.count K v (A : FractionalIdeal (𝓞 K)⁰ K))) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          (e v).unitOfPrime K ^
            FractionalIdeal.count K (e (e v)) (A : FractionalIdeal (𝓞 K)⁰ K) := by
      refine finprod_congr fun v ↦ ?_
      rw [map_zpow, fracGal_unitOfPrime, hee v]
      rfl
    rw [hcongr]
    exact finprod_comp_equiv e (f := fun u : HeightOneSpectrum (𝓞 K) ↦
      u.unitOfPrime K ^ FractionalIdeal.count K (e u) (A : FractionalIdeal (𝓞 K)⁰ K))
  have hfin_e : (Function.support fun v : HeightOneSpectrum (𝓞 K) ↦
      FractionalIdeal.count K (e v) (A : FractionalIdeal (𝓞 K)⁰ K)).Finite := by
    have hfin := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (K := K)
      (A : FractionalIdeal (𝓞 K)⁰ K))
    exact hfin.preimage e.injective.injOn
  have hcoe : ((fracGal σ A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          FractionalIdeal.count K (e v) (A : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hmap]
    change (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) _ = _
    rw [map_finprod]
    · refine finprod_congr fun v ↦ ?_
      simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
    · refine hfin_e.subset fun v hv ↦ ?_
      intro hc
      apply hv
      dsimp only at hc ⊢
      rw [hc, zpow_zero]
  rw [hcoe]
  exact FractionalIdeal.count_finprod K w _ (Filter.eventually_cofinite.mpr hfin_e)

/-- `fracGal σ` maps principal fractional ideals `(α)` to `(σ α)`. -/
@[simp]
theorem fracGal_toPrincipalIdeal {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (σ : K ≃ₐ[k] K) (α : Kˣ) :
    fracGal σ (toPrincipalIdeal (𝓞 K) K α) =
      toPrincipalIdeal (𝓞 K) K (Units.map σ.toMonoidHom α) := by
  apply Units.val_inj.mp
  rw [coe_fracGal, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton]
  congr 1
  have heq : (RingOfIntegers.mapAlgEquiv σ).toRingEquiv =
      RingOfIntegers.mapRingEquiv σ.toRingEquiv :=
    DFunLike.ext _ _ fun x ↦ rfl
  rw [heq, RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv]
  rfl

/-- Applying `ClassGroup.mk K ∘ fracGal σ` agrees with the induced automorphism on
`ClassGroup (𝓞 K)`. -/
theorem classGroupMk_fracGal {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (σ : K ≃ₐ[k] K) (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ClassGroup.mk K (fracGal σ A) =
      ClassGroup.mulEquiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv (ClassGroup.mk K A) := by
  rw [ClassGroup.mulEquiv_mk K (RingOfIntegers.mapAlgEquiv σ).toRingEquiv A]
  rfl

/-- Extension of invertible fractional ideals from `k` to `K`. -/
noncomputable def extFrac (k K : Type*) [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] :
    (FractionalIdeal (𝓞 k)⁰ k)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom

/-- Unfolding lemma for `extFrac`. -/
theorem extFrac_def (k K : Type*) [Field k] [Field K] [NumberField k] [NumberField K]
    [Algebra k K] :
    extFrac k K = Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom := by
  rfl

/-- Underlying fractional ideal of `extFrac k K J`. -/
@[simp]
theorem coe_extFrac {k K : Type*} [Field k] [Field K] [NumberField k] [NumberField K]
    [Algebra k K] (J : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    (extFrac k K J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.extendedHom K (𝓞 K) (J : FractionalIdeal (𝓞 k)⁰ k) := by
  rfl

/-- The `w`-adic valuation of `extFrac k K J` is `e(w | w ∩ 𝓞 k)` times the valuation of `J`
at `w ∩ 𝓞 k`. -/
theorem count_extFrac {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (J : (FractionalIdeal (𝓞 k)⁰ k)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K w (extFrac k K J : FractionalIdeal (𝓞 K)⁰ K) =
      (w.asIdeal.ramificationIdx (𝓞 k) : ℤ) *
        FractionalIdeal.count k (w.under (𝓞 k)) (J : FractionalIdeal (𝓞 k)⁰ k) := by
  rw [coe_extFrac]
  change FractionalIdeal.count K w (FractionalIdeal.extended K _
      (J : FractionalIdeal (𝓞 k)⁰ k)) = _
  rw [FractionalIdeal.count_extended]

/-- Every extended fractional ideal from `k` is fixed by `fracGal σ`. -/
@[simp]
theorem fracGal_extFrac {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (σ : K ≃ₐ[k] K) (J : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    fracGal σ (extFrac k K J) = extFrac k K J := by
  have hfac := FractionalIdeal.finprod_unitOfPrime_zpow_count J
  have hsupp :=
    FractionalIdeal.hasFiniteMulSupport_zpow_count (J : FractionalIdeal (𝓞 k)⁰ k) (·.unitOfPrime k)
  conv_lhs => rw [hfac]
  conv_rhs => rw [hfac]
  rw [map_finprod (extFrac k K) hsupp, map_finprod (fracGal σ)]
  · refine finprod_congr fun v ↦ ?_
    rw [map_zpow, map_zpow]
    congr 1
    apply Units.val_inj.mp
    rw [coe_fracGal, coe_extFrac, HeightOneSpectrum.coe_unitOfPrime,
      FractionalIdeal.extendedHom_coeIdeal_eq_map, FractionalIdeal.ringEquivOfRingEquiv_coeIdeal]
    congr 1
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext fun r ↦ (RingOfIntegers.mapAlgEquiv σ).commutes r
  · refine hsupp.subset fun v hv ↦ ?_
    intro hc
    apply hv
    dsimp only at hc ⊢
    rw [hc, map_one]

/-- Extension of fractional ideals maps principal fractional ideals `(x)` of `k` to principal
fractional ideals `(x)` of `K`. -/
@[simp]
theorem extFrac_toPrincipalIdeal {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (x : kˣ) :
    extFrac k K (toPrincipalIdeal (𝓞 k) k x) =
      toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap k K : k →* K) x) := by
  apply Units.val_inj.mp
  rw [coe_extFrac, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.extendedHom_spanSingleton]
  congr 1
  have hmap : IsLocalization.map (S := k) K (algebraMap (𝓞 k) (𝓞 K))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K))) =
      algebraMap k K := by
    refine IsLocalization.ringHom_ext (𝓞 k)⁰ ?_
    ext r
    simp only [RingHom.comp_apply, IsLocalization.map_eq]
    rfl
  exact DFunLike.congr_fun hmap (x : k)

/-- For every height-one prime `v` of `𝓞 k`, there exists a height-one prime `w` of `𝓞 K`
lying over `v`. -/
theorem exists_heightOne_over {k K : Type*} [Field k] [Field K] [NumberField k]
    [Algebra k K] (v : HeightOneSpectrum (𝓞 k)) :
    ∃ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 k) = v := by
  have : v.asIdeal.IsMaximal := HeightOneSpectrum.isMaximal v
  have hker : RingHom.ker (algebraMap (𝓞 k) (𝓞 K)) ≤ v.asIdeal := fun r hr ↦ by
    have h0 : r = 0 := FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K)
      ((RingHom.mem_ker.mp hr).trans (map_zero _).symm)
    rw [h0]; exact Ideal.zero_mem _
  obtain ⟨Q, hQm, hQlo⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) v.asIdeal hker
  have hQne : Q ≠ ⊥ := fun h0 ↦ v.ne_bot (by
    rw [← hQlo, h0, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K))])
  exact ⟨⟨Q, hQm.isPrime, hQne⟩, HeightOneSpectrum.asIdeal_injective hQlo⟩

/-- In a quadratic extension `K / k`, describes the ramification index and Galois orbit of primes
`w` of `𝓞 K` lying over a prime `v` of `𝓞 k`. -/
theorem quadratic_prime_trichotomy {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1)
    (v : HeightOneSpectrum (𝓞 k)) {w : HeightOneSpectrum (𝓞 K)} (hw : w.under (𝓞 k) = v) :
    (w.asIdeal.ramificationIdx (𝓞 k) = 1 ∨ w.asIdeal.ramificationIdx (𝓞 k) = 2) ∧
    (v ∈ Chebotarev.ramifiedPrimes k K ↔ w.asIdeal.ramificationIdx (𝓞 k) = 2) ∧
    (w.asIdeal.ramificationIdx (𝓞 k) = 2 →
      ∀ w' : HeightOneSpectrum (𝓞 K), w'.under (𝓞 k) = v → w' = w) ∧
    (w.asIdeal.ramificationIdx (𝓞 k) = 1 →
      ∀ w' : HeightOneSpectrum (𝓞 K), w'.under (𝓞 k) = v →
        w' = w ∨ w' = heightOneMap σ w) := by
  classical
  have ⟨_, _, _, _, hcard⟩ := quadratic_galois_props hdeg
  have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
  let _ : MulSemiringAction (K ≃ₐ[k] K) (𝓞 K) :=
    IsIntegralClosure.MulSemiringAction (𝓞 k) k K (𝓞 K)
  have : IsGaloisGroup (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) k K
  have hid := primesOver_card_mul_ramificationIdxIn_mul_inertiaDegIn_eq_two hdeg v
  have he : v.asIdeal.ramificationIdxIn (𝓞 K) = w.asIdeal.ramificationIdx (𝓞 k) :=
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (K ≃ₐ[k] K)
  have hf : v.asIdeal.inertiaDegIn (𝓞 K) = w.asIdeal.inertiaDeg (𝓞 k) :=
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (K ≃ₐ[k] K)
  rw [he, hf] at hid
  have hr_pos : 0 < (v.asIdeal.primesOver (𝓞 K)).ncard :=
    (IsDedekindDomain.primesOver_ncard_ne_zero v.asIdeal (𝓞 K)).bot_lt
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 k) :=
    Ideal.ramificationIdx_pos (𝓞 k) w.asIdeal
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 k) :=
    Ideal.inertiaDeg_pos w.asIdeal (𝓞 k)
  have he_le : w.asIdeal.ramificationIdx (𝓞 k) ≤ 2 := by
    have hpos : 0 < (v.asIdeal.primesOver (𝓞 K)).ncard * w.asIdeal.inertiaDeg (𝓞 k) :=
      mul_pos hr_pos hf_pos
    exact Nat.le_of_dvd (by decide)
      ⟨(v.asIdeal.primesOver (𝓞 K)).ncard * w.asIdeal.inertiaDeg (𝓞 k), by
        calc 2 = (v.asIdeal.primesOver (𝓞 K)).ncard *
              (w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k)) := hid.symm
          _ = w.asIdeal.ramificationIdx (𝓞 k) *
              ((v.asIdeal.primesOver (𝓞 K)).ncard * w.asIdeal.inertiaDeg (𝓞 k)) := by ring⟩
  have he_cases : w.asIdeal.ramificationIdx (𝓞 k) = 1 ∨
      w.asIdeal.ramificationIdx (𝓞 k) = 2 := by omega
  have hram_iff : v ∈ Chebotarev.ramifiedPrimes k K ↔ w.asIdeal.ramificationIdx (𝓞 k) = 2 := by
    rw [← hw, ← not_iff_not]
    rw [Chebotarev.under_notMem_ramifiedPrimes_iff_isUnramifiedAt,
      ← Ideal.ramificationIdx_eq_one_iff]
    rcases he_cases with h | h <;> simp [h]
  have horb : MulAction.orbit (K ≃ₐ[k] K) w.asIdeal = v.asIdeal.primesOver (𝓞 K) :=
    Algebra.IsInvariant.orbit_eq_primesOver (𝓞 k) (𝓞 K) (K ≃ₐ[k] K) v.asIdeal w.asIdeal
  have hsig_orb : ∀ w' : HeightOneSpectrum (𝓞 K), w'.under (𝓞 k) = v →
      w' = w ∨ w' = heightOneMap σ w := by
    intro w' hw'
    have hmem : w'.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) :=
      ⟨w'.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal hw'.symm⟩⟩
    rw [← horb, MulAction.mem_orbit_iff] at hmem
    obtain ⟨τ, hτ⟩ := hmem
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k K hσ τ with rfl | hτ_eq
    · left
      apply HeightOneSpectrum.asIdeal_injective
      simpa using hτ.symm
    · right
      apply HeightOneSpectrum.asIdeal_injective
      rw [← hτ, hτ_eq, Ideal.pointwise_smul_def, heightOneMap_asIdeal]
      congr 1
      ext x
      change (algebraMap (𝓞 K) K) (galRestrict (𝓞 k) k K (𝓞 K) σ x) =
        (algebraMap (𝓞 K) K) (RingOfIntegers.mapAlgEquiv σ x)
      simp [galRestrict]
  refine ⟨he_cases, hram_iff, ?_, fun _ w' hw' ↦ hsig_orb w' hw'⟩
  intro he2 w' hw'
  have hr1 : (v.asIdeal.primesOver (𝓞 K)).ncard = 1 := by
    rw [he2] at hid
    nlinarith
  obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp hr1
  have hw_mem : w.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) := ⟨w.isPrime, hlo⟩
  have hw'_mem : w'.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) :=
    ⟨w'.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal hw'.symm⟩⟩
  rw [hQ, Set.mem_singleton_iff] at hw_mem hw'_mem
  exact HeightOneSpectrum.asIdeal_injective (hw'_mem.trans hw_mem.symm)

/-- Hilbert's Theorem 90 for fractional ideals in a quadratic extension `K / k`: any fractional
ideal `D` with `D * σ(D) = 1` (and at most `n` prime factors in its support) equals `σ(A) / A`
for some fractional ideal `A`. -/
theorem frac_hilbert90 {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) (σ : K ≃ₐ[k] K) :
    ∀ n : ℕ, ∀ D : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (FractionalIdeal.hasFiniteMulSupport_zpow_count
        (D : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset.card ≤ n →
      D * fracGal σ D = 1 →
      ∃ A : (FractionalIdeal (𝓞 K)⁰ K)ˣ, fracGal σ A / A = D := by
  intro n
  induction n with
  | zero =>
    intro D hn _
    have hcard0 : (FractionalIdeal.hasFiniteMulSupport_zpow_count
        (D : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset.card = 0 :=
      Nat.eq_zero_of_le_zero hn
    have hemp : (FractionalIdeal.hasFiniteMulSupport_zpow_count
        (D : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset = ∅ :=
      Finset.card_eq_zero.mp hcard0
    have hD1 : D = 1 := by
      apply FractionalIdeal.units_ext_count
      intro w
      by_contra hne
      rw [Units.val_one, FractionalIdeal.count_one] at hne
      have hmem : w ∈ (FractionalIdeal.hasFiniteMulSupport_zpow_count
          (D : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset :=
        (Set.Finite.mem_toFinset _).mpr fun h1 ↦ by
          have hcnt := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
            FractionalIdeal.count K w (I : FractionalIdeal (𝓞 K)⁰ K)) h1
          simp only [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
            FractionalIdeal.count_zpow, FractionalIdeal.count_self, mul_one,
            Units.val_one, FractionalIdeal.count_one] at hcnt
          exact hne hcnt
      exact Finset.notMem_empty w (hemp ▸ hmem)
    subst hD1
    exact ⟨1, by simp⟩
  | succ n ih =>
    intro D hn hD
    classical
    by_cases hemp : (FractionalIdeal.hasFiniteMulSupport_zpow_count
        (D : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset = ∅
    · exact ih D (by rw [hemp]; simp) hD
    obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    have hw_ne : FractionalIdeal.count K w (D : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      intro hc
      have hmem := (Set.Finite.mem_toFinset _).mp hw
      exact hmem (by simp [hc])
    have hsum : FractionalIdeal.count K w (D : FractionalIdeal (𝓞 K)⁰ K) +
        FractionalIdeal.count K (heightOneMap σ w) (D : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
      have h1 := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
        FractionalIdeal.count K w (I : FractionalIdeal (𝓞 K)⁰ K)) hD
      rw [Units.val_mul, FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _),
        Units.val_one, FractionalIdeal.count_one, count_fracGal hdeg σ D w] at h1
      exact h1
    have hne_map : heightOneMap σ w ≠ w := by
      intro heq
      rw [heq] at hsum
      omega
    let m : ℤ := FractionalIdeal.count K w (D : FractionalIdeal (𝓞 K)⁰ K)
    let C : (FractionalIdeal (𝓞 K)⁰ K)ˣ := (heightOneMap σ w).unitOfPrime K ^ m
    let B : (FractionalIdeal (𝓞 K)⁰ K)ˣ := fracGal σ C / C
    have hB : B = w.unitOfPrime K ^ m / (heightOneMap σ w).unitOfPrime K ^ m := by
      dsimp only [B, C]
      rw [map_zpow, fracGal_unitOfPrime, heightOneMap_involutive hdeg σ]
    let D' := D / B
    have hD' : D' * fracGal σ D' = 1 := by
      have hB_inv : fracGal σ B = B⁻¹ := by
        dsimp only [B]
        rw [map_div, fracGal_involutive hdeg σ, inv_div]
      calc D' * fracGal σ D' = (D / B) * (fracGal σ D / fracGal σ B) := by
            dsimp only [D']
            rw [map_div]
        _ = (D * fracGal σ D) / (B * fracGal σ B) := div_mul_div_comm _ _ _ _
        _ = 1 := by rw [hD, hB_inv, mul_inv_cancel, div_one]
    have hcount_D' (u : HeightOneSpectrum (𝓞 K)) :
        FractionalIdeal.count K u (D' : FractionalIdeal (𝓞 K)⁰ K) =
          if u = w then 0 else if u = heightOneMap σ w then 0 else
            FractionalIdeal.count K u (D : FractionalIdeal (𝓞 K)⁰ K) := by
      have hdiv : ((D' : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
          (D : FractionalIdeal (𝓞 K)⁰ K) / (B : FractionalIdeal (𝓞 K)⁰ K) := by
        dsimp only [D']
        exact Units.val_div_eq_div_val D B
      have hBval : (B : FractionalIdeal (𝓞 K)⁰ K) =
          ((w.unitOfPrime K ^ m : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) /
            (((heightOneMap σ w).unitOfPrime K ^ m : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) := by
        rw [hB]
        exact Units.val_div_eq_div_val _ _
      rw [hdiv, FractionalIdeal.count_div _ _ (Units.ne_zero _) (Units.ne_zero _), hBval,
        FractionalIdeal.count_div _ _ (Units.ne_zero _) (Units.ne_zero _)]
      simp only [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
        FractionalIdeal.count_zpow, FractionalIdeal.count_maximal]
      by_cases h1 : u = w
      · subst h1
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_right_iff.mpr (fun he ↦ (hne_map he).elim)]
        dsimp only [m]
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 h.symm).elim)]
        by_cases h2 : u = heightOneMap σ w
        · subst h2
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
          dsimp only [m]
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h.symm).elim)]
          omega
    have hsub : (FractionalIdeal.hasFiniteMulSupport_zpow_count
          (D' : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset ⊆
        (FractionalIdeal.hasFiniteMulSupport_zpow_count
          (D : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset.erase w := by
      intro u hu
      have hu' := (Set.Finite.mem_toFinset _).mp hu
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, (Set.Finite.mem_toFinset _).mpr fun h1 ↦ ?_⟩
      · apply hu'
        dsimp only
        rw [heq, hcount_D' w]
        simp
      · apply hu'
        have hc : FractionalIdeal.count K u (D : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
          have := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
            FractionalIdeal.count K u (I : FractionalIdeal (𝓞 K)⁰ K)) h1
          simp only [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
            FractionalIdeal.count_zpow, FractionalIdeal.count_self, mul_one,
            Units.val_one, FractionalIdeal.count_one] at this
          exact this
        dsimp only
        rw [hcount_D' u, hc]
        split_ifs <;> simp
    have hcard_D' :
        (FractionalIdeal.hasFiniteMulSupport_zpow_count
          (D' : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)).toFinset.card ≤ n := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw] at hle
      omega
    obtain ⟨A', hA'⟩ := ih D' hcard_D' hD'
    refine ⟨A' * C, ?_⟩
    rw [map_mul, mul_div_mul_comm, hA', show fracGal σ C / C = B by rfl, div_mul_cancel]

/-- The subgroup of invertible fractional ideals of `K` fixed by a `k`-automorphism `σ`. -/
noncomputable def fixedFracSubgroup {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (σ : K ≃ₐ[k] K) :
    Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {A | fracGal σ A = A}
  mul_mem' hA hB := by change fracGal σ (_ * _) = _; rw [map_mul, hA, hB]
  one_mem' := map_one _
  inv_mem' hA := by change fracGal σ _⁻¹ = _; rw [map_inv, hA]

/-- Unfolding lemma for `fixedFracSubgroup`. -/
theorem fixedFracSubgroup_def {k K : Type*} [Field k] [Field K] [NumberField K]
    [Algebra k K] (σ : K ≃ₐ[k] K) :
    fixedFracSubgroup σ =
      { carrier := {A | fracGal σ A = A}
        mul_mem' := fun hA hB ↦ by change fracGal σ (_ * _) = _; rw [map_mul, hA, hB]
        one_mem' := map_one _
        inv_mem' := fun hA ↦ by change fracGal σ _⁻¹ = _; rw [map_inv, hA] } := by
  rfl

/-- An invertible fractional ideal `A` belongs to `fixedFracSubgroup σ` iff `fracGal σ A = A`. -/
@[simp]
theorem mem_fixedFracSubgroup_iff {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (σ : K ≃ₐ[k] K) (A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    A ∈ fixedFracSubgroup σ ↔ fracGal σ A = A := by
  rfl

/-- For a quadratic extension `K / k` with nontrivial automorphism `σ`, `extFrac k K` is
injective into `fixedFracSubgroup σ` and the index `[I_K^G : ext(I_k)]` equals `2 ^ r_fin`,
where `r_fin` is the number of finite primes of `k` that ramify in `K`. -/
theorem extFrac_injective_and_index {k K : Type*} [Field k] [Field K] [NumberField k]
    [NumberField K] [Algebra k K] (hdeg : Module.finrank k K = 2) {σ : K ≃ₐ[k] K} (hσ : σ ≠ 1) :
    Function.Injective (extFrac k K) ∧
      ((extFrac k K).range ≤ fixedFracSubgroup σ) ∧
      ((extFrac k K).range.subgroupOf (fixedFracSubgroup σ)).index =
        2 ^ (Chebotarev.ramifiedPrimes k K).card := by
  classical
  have hinj : Function.Injective (extFrac k K) := by
    intro J₁ J₂ hJ
    apply Units.val_inj.mp
    apply FractionalIdeal.extendedHom_injective (A := 𝓞 k) (K := k) (B := 𝓞 K) (L := K)
    have h1 := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦ (I : FractionalIdeal (𝓞 K)⁰ K)) hJ
    rwa [coe_extFrac, coe_extFrac] at h1
  have hle : (extFrac k K).range ≤ fixedFracSubgroup σ := by
    rintro _ ⟨J, rfl⟩
    exact fracGal_extFrac σ J
  let wOver : HeightOneSpectrum (𝓞 k) → HeightOneSpectrum (𝓞 K) :=
    fun v ↦ Classical.choose (exists_heightOne_over (K := K) v)
  have hwOver (v : HeightOneSpectrum (𝓞 k)) : (wOver v).under (𝓞 k) = v :=
    Classical.choose_spec (exists_heightOne_over (K := K) v)
  have hwOver_inj : Function.Injective wOver := fun v₁ v₂ h ↦ by
    rw [← hwOver v₁, ← hwOver v₂, h]
  let parityHom :
      fixedFracSubgroup σ →* (Chebotarev.ramifiedPrimes k K → Multiplicative (ZMod 2)) :=
    { toFun := fun A v ↦ Multiplicative.ofAdd
        (FractionalIdeal.count K (wOver v.val)
          ((A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ZMod 2)
      map_one' := by ext v; simp [FractionalIdeal.count_one]
      map_mul' := fun A B ↦ by
        ext v
        simp only [Pi.mul_apply, Subgroup.coe_mul, Units.val_mul,
          FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _),
          Int.cast_add, ofAdd_add] }
  have hsurj : Function.Surjective parityHom := by
    intro f
    let e : Chebotarev.ramifiedPrimes k K → ℤ :=
      fun v ↦ if f v = Multiplicative.ofAdd 1 then 1 else 0
    let A₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
      ∏ v : Chebotarev.ramifiedPrimes k K, (wOver v.val).unitOfPrime K ^ e v
    have hA₀_fix : A₀ ∈ fixedFracSubgroup σ := by
      rw [mem_fixedFracSubgroup_iff]
      dsimp only [A₀]
      rw [map_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [map_zpow, fracGal_unitOfPrime]
      have htri := quadratic_prime_trichotomy hdeg hσ v.val (hwOver v.val)
      have hram2 : (wOver v.val).asIdeal.ramificationIdx (𝓞 k) = 2 := htri.2.1.mp v.property
      have hfix_w : heightOneMap σ (wOver v.val) = wOver v.val :=
        htri.2.2.1 hram2 _ (by rw [heightOneMap_under, hwOver])
      rw [hfix_w]
    refine ⟨⟨A₀, hA₀_fix⟩, ?_⟩
    ext u
    have hA₀_coe : (A₀ : FractionalIdeal (𝓞 K)⁰ K) =
        ∏ v : Chebotarev.ramifiedPrimes k K,
          ((wOver v.val).asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ e v := by
      change (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) A₀ = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [HeightOneSpectrum.coe_unitOfPrime]
    have hcnt : FractionalIdeal.count K (wOver u.val) (A₀ : FractionalIdeal (𝓞 K)⁰ K) = e u := by
      rw [hA₀_coe, FractionalIdeal.count_prod]
      · rw [Finset.sum_eq_single u]
        · simp [FractionalIdeal.count_zpow, FractionalIdeal.count_self]
        · intro v _ hvu
          have hne : wOver v.val ≠ wOver u.val := fun h ↦ hvu (Subtype.ext (hwOver_inj h))
          rw [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal_coprime]
          · ring
          · exact hne
        · simp
      · intro v _
        exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr (wOver v.val).ne_bot)
    dsimp only [parityHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hcnt]
    dsimp only [e]
    have hx : f u = Multiplicative.ofAdd (Multiplicative.toAdd (f u)) := rfl
    have hlt : (Multiplicative.toAdd (f u)).val < 2 := ZMod.val_lt _
    rcases (by omega : (Multiplicative.toAdd (f u)).val = 0 ∨
        (Multiplicative.toAdd (f u)).val = 1) with h0 | h1
    · have hfu : Multiplicative.toAdd (f u) = 0 := ZMod.val_injective 2 h0
      have hne : f u ≠ Multiplicative.ofAdd 1 := fun heq ↦ by
        rw [heq] at hfu; exact absurd hfu (by decide)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), hx, hfu]
      simp
    · have hfu : Multiplicative.toAdd (f u) = 1 := ZMod.val_injective 2 h1
      have heq1 : f u = Multiplicative.ofAdd 1 := by rw [hx, hfu]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h heq1).elim), heq1]
      simp
  have hker : parityHom.ker = (extFrac k K).range.subgroupOf (fixedFracSubgroup σ) := by
    ext A
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hA
      have hsuppA := FractionalIdeal.hasFiniteMulSupport_zpow_count
        ((A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) (·.unitOfPrime K)
      let S : Finset (HeightOneSpectrum (𝓞 k)) :=
        hsuppA.toFinset.image (HeightOneSpectrum.under (𝓞 k))
      let e : HeightOneSpectrum (𝓞 k) → ℤ := fun v ↦
        if v ∈ Chebotarev.ramifiedPrimes k K then
          FractionalIdeal.count K (wOver v) ((A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) / 2
        else FractionalIdeal.count K (wOver v) ((A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K)
      let J : (FractionalIdeal (𝓞 k)⁰ k)ˣ := ∏ v ∈ S, v.unitOfPrime k ^ e v
      refine ⟨J, FractionalIdeal.units_ext_count fun w ↦ ?_⟩
      rw [count_extFrac]
      have hJ_coe : (J : FractionalIdeal (𝓞 k)⁰ k) =
          ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 k)⁰ k) ^ e v := by
        change (Units.coeHom (FractionalIdeal (𝓞 k)⁰ k)) J = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp [HeightOneSpectrum.coe_unitOfPrime]
      let v := w.under (𝓞 k)
      have htri := quadratic_prime_trichotomy hdeg hσ v (hwOver v)
      by_cases hvS : v ∈ S
      · have hcntJ : FractionalIdeal.count k v (J : FractionalIdeal (𝓞 k)⁰ k) = e v := by
          rw [hJ_coe, FractionalIdeal.count_prod]
          · rw [Finset.sum_eq_single v]
            · simp [FractionalIdeal.count_zpow, FractionalIdeal.count_self]
            · intro u _ huv
              rw [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal_coprime]
              · ring
              · exact huv
            · intro hnv; exact (hnv hvS).elim
          · intro u _; exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr u.ne_bot)
        rw [hcntJ]
        dsimp only [e]
        by_cases hram : v ∈ Chebotarev.ramifiedPrimes k K
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hram).elim)]
          have hw_ram : w.asIdeal.ramificationIdx (𝓞 k) = 2 :=
            (quadratic_prime_trichotomy hdeg hσ v (rfl : w.under (𝓞 k) = v)).2.1.mp hram
          have hw_eq : w = wOver v := htri.2.2.1 (htri.2.1.mp hram) w rfl
          have hdvd : (2 : ℤ) ∣ FractionalIdeal.count K (wOver v)
              ((A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
            have h0 := congrArg (fun x ↦ x ⟨v, hram⟩) hA
            dsimp only [parityHom, MonoidHom.coe_mk, OneHom.coe_mk] at h0
            rw [show (1 : ↥(Chebotarev.ramifiedPrimes k K) → Multiplicative (ZMod 2)) ⟨v, hram⟩ =
                Multiplicative.ofAdd 0 from rfl,
              Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
            simpa using h0
          rw [hw_ram, hw_eq]
          exact Int.mul_ediv_cancel' hdvd
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hram h).elim)]
          have htri_w := quadratic_prime_trichotomy hdeg hσ v (rfl : w.under (𝓞 k) = v)
          have hw_ram : w.asIdeal.ramificationIdx (𝓞 k) = 1 := by
            rcases htri_w.1 with h1 | h2
            · exact h1
            · exact absurd (htri_w.2.1.mpr h2) hram
          have hwOver_ram : (wOver v).asIdeal.ramificationIdx (𝓞 k) = 1 := by
            rcases htri.1 with h1 | h2
            · exact h1
            · exact absurd (htri.2.1.mpr h2) hram
          rw [hw_ram, Nat.cast_one, one_mul]
          rcases htri.2.2.2 hwOver_ram w rfl with hw_eq | hw_eq
          · rw [hw_eq]
          · rw [hw_eq, ← count_fracGal hdeg σ A.val (wOver v),
              (mem_fixedFracSubgroup_iff σ A.val).mp A.property]
      · have hcntJ : FractionalIdeal.count k v (J : FractionalIdeal (𝓞 k)⁰ k) = 0 := by
          rw [hJ_coe, FractionalIdeal.count_prod]
          · refine Finset.sum_eq_zero fun u hu ↦ ?_
            have huv : u ≠ v := fun heq ↦ hvS (heq ▸ hu)
            rw [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal_coprime]
            · ring
            · exact huv
          · intro u _; exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr u.ne_bot)
        have hcntA : FractionalIdeal.count K w
            ((A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
          by_contra hne
          apply hvS
          rw [Finset.mem_image]
          refine ⟨w, Set.Finite.mem_toFinset _ |>.mpr fun h1 ↦ ?_, rfl⟩
          have hc := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
            FractionalIdeal.count K w (I : FractionalIdeal (𝓞 K)⁰ K)) h1
          simp only [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
            FractionalIdeal.count_zpow, FractionalIdeal.count_self, mul_one,
            Units.val_one, FractionalIdeal.count_one] at hc
          exact hne hc
        rw [hcntJ, mul_zero, hcntA]
    · rintro ⟨J, hJ⟩
      ext v
      have htri := quadratic_prime_trichotomy hdeg hσ v.val (hwOver v.val)
      have hram2 : (wOver v.val).asIdeal.ramificationIdx (𝓞 k) = 2 := htri.2.1.mp v.property
      dsimp only [parityHom, MonoidHom.coe_mk, OneHom.coe_mk]
      change (FractionalIdeal.count K (wOver v.val)
        ((A : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ZMod 2) = 0
      rw [← hJ, count_extFrac, hram2, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hcard_eq :
      ((extFrac k K).range.subgroupOf (fixedFracSubgroup σ)).index =
        2 ^ (Chebotarev.ramifiedPrimes k K).card := by
    rw [← hker, Subgroup.index_eq_card]
    have heq := QuotientGroup.quotientKerEquivOfSurjective parityHom hsurj
    rw [Nat.card_congr heq.toEquiv, Nat.card_fun,
      Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_eq_fintype_card, ZMod.card 2,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  exact ⟨hinj, hle, hcard_eq⟩

end GaloisFractionalIdeals

end NumberField
