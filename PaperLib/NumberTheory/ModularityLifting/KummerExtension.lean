module

public import PaperLib.NumberTheory.ModularityLifting.KummerCongruence
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# Unramified Kummer Extensions and Galois-Equivariant Artin Reciprocity

This module supplies the class-field-theoretic and Kummer-theoretic machinery needed for Ribet's
converse:

1. **Unramified Artin reciprocity and Galois equivariance**:
   - `Iwasawa.unramArtinMap`: the surjective Artin homomorphism `Cl(K) →* Gal(L/K)` for any
     everywhere-unramified abelian extension `L/K` (`IsAdmissibleModulus K L (Modulus.one K)`).
   - `Iwasawa.unramArtinMap_gal_equivariant`: equivariance of `unramArtinMap` under conjugation
     `RingEquiv.algAutCongr` by lifts `σL : L ≃ₐ[ℚ] L` of `σ : K ≃ₐ[ℚ] K`.
   - `Iwasawa.exists_classGroup_eigenspace_of_equivariant_surj`: projection from an equivariant
     surjection `Cl(ℚ(ζ_p)) ↠ G` of prime order `p` to a nontrivial `p`-torsion class in the
     matching Teichmüller eigenspace.
2. **Unramifiedness of Kummer extensions `K(u^{1/p})/K`**:
   - `Iwasawa.kummer_adjoinRoot_isAdmissibleModulus_one`: if `u ∈ (𝓞 K)ˣ` satisfies
     `u ≡ 1 (mod (ζ_p - 1)^p)` and `u ∉ (Kˣ)^p`, then `L = K(u^{1/p})` is everywhere unramified
     over `K = ℚ(ζ_p)`.
3. **Case 1 of Ribet's converse**:
   - `Iwasawa.exists_classGroup_eigenspace_of_kummerUnit_not_pow`: if `p ∣ (bernoulli k).num` and
     the Kummer unit `η_k` is not a `p`-th power in `ℚ(ζ_p)`, then
     `Cl(ℚ(ζ_p))[p](ω_p^{1 - k})` is nontrivial.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open IsCyclotomicExtension.Rat TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

public section

namespace Iwasawa

/-! ### 1. Unramified Artin Map and Galois Equivariance -/

section UnramArtin

/-- The class-group Artin map `Cl(K) →* Gal(L/K)` for an everywhere-unramified finite abelian
extension `L/K` of number fields (`IsAdmissibleModulus K L (Modulus.one K)`). -/
noncomputable def unramArtinMap {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (h : IsAdmissibleModulus K L (Modulus.one K)) :
    ClassGroup (𝓞 K) →* Gal(L/K) :=
  (rayClassArtinMap (Modulus.one K) h).comp oneEquivClassGroup.symm.toMonoidHom

/-- On `oneEquivClassGroup x`, `unramArtinMap` agrees with `rayClassArtinMap (Modulus.one K)`. -/
@[simp]
lemma unramArtinMap_oneEquivClassGroup {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (h : IsAdmissibleModulus K L (Modulus.one K)) (x : RayClassGroup (Modulus.one K)) :
    unramArtinMap h (oneEquivClassGroup x) = rayClassArtinMap (Modulus.one K) h x := by
  simp [unramArtinMap]

/-- `unramArtinMap` is surjective onto `Gal(L/K)`. -/
lemma unramArtinMap_surjective {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (h : IsAdmissibleModulus K L (Modulus.one K)) :
    Function.Surjective (unramArtinMap h) :=
  (rayClassArtinMap_surjective h).comp oneEquivClassGroup.symm.surjective

/-- The unramified Artin symbol of a height-one prime `v` of `𝓞 K` is an arithmetic Frobenius at
every prime `Q` of `𝓞 L` lying over `v`. -/
lemma isArithFrobAt_unramArtinMap_classGroupMk {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (h : IsAdmissibleModulus K L (Modulus.one K))
    (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    IsArithFrobAt (𝓞 K) (unramArtinMap h v.classGroupMk) Q := by
  let I : integralIdealsPrimeTo (Modulus.one K) :=
    ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
      (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw ↦ by simp at hw⟩)⟩
  have hcls : oneEquivClassGroup (idealClass (Modulus.one K) I) = v.classGroupMk := by
    rw [idealClass_apply, oneEquivClassGroup_rayClassMk, v.classGroupMk_eq_mk K]
    refine congrArg (ClassGroup.mk K) (Units.ext ?_)
    exact NumberFieldArithmetic.coe_integralIdealsAwayHom (Modulus.one K).support I
  rw [← hcls, unramArtinMap_oneEquivClassGroup]
  exact isArithFrobAt_rayClassArtinMap_idealClass h I Q

/-- **Galois equivariance of the unramified Artin map**: for any `σ : K ≃ₐ[ℚ] K` lifting to
`σL : L ≃ₐ[ℚ] L`, the Artin map intertwines `RingEquiv.classGroupEquiv σ.toRingEquiv` with
conjugation by `σL`. -/
theorem unramArtinMap_gal_equivariant {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (h : IsAdmissibleModulus K L (Modulus.one K))
    (σ : K ≃ₐ[ℚ] K) (σL : L ≃ₐ[ℚ] L)
    (hσ : ∀ x : K, σL (algebraMap K L x) = algebraMap K L (σ x))
    (c : ClassGroup (𝓞 K)) :
    unramArtinMap h (RingEquiv.classGroupEquiv σ.toRingEquiv c) =
      RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσ (unramArtinMap h c) := by
  -- Reduce to prime ideal classes `[v]` since they generate `ClassGroup (𝓞 K)`.
  have hmem : c ∈
      Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' (Set.univ : Set (HeightOneSpectrum (𝓞 K)))) := by
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
    rw [← ClassGroup.mk_mk0 K]
    exact ClassGroup.mk_mem_closure_of_count_eq_zero (T := Set.univ) fun v hv ↦
      absurd (Set.mem_univ v) hv
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨v, -, rfl⟩
    let eK : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
    let eL : 𝓞 L ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv σL.toRingEquiv
    have he_comm (a : 𝓞 K) :
        eL (algebraMap (𝓞 K) (𝓞 L) a) = algebraMap (𝓞 K) (𝓞 L) (eK a) := by
      apply NumberField.RingOfIntegers.coe_injective
      change σL (algebraMap K L (a : K)) = algebraMap K L (σ (a : K))
      exact hσ (a : K)
    have he_symm_comm (a : 𝓞 K) :
        eL.symm (algebraMap (𝓞 K) (𝓞 L) a) = algebraMap (𝓞 K) (𝓞 L) (eK.symm a) := by
      apply eL.injective
      rw [RingEquiv.apply_symm_apply, he_comm, RingEquiv.apply_symm_apply]
    let P' : Ideal (𝓞 K) := v.asIdeal.map eK.toRingHom
    have hP'_prime : P'.IsPrime := Ideal.map_isPrime_of_equiv eK
    have hP'_ne_bot : P' ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective eK.injective).not.mpr v.ne_bot
    let v' : HeightOneSpectrum (𝓞 K) := ⟨P', hP'_prime, hP'_ne_bot⟩
    have hact_v : RingEquiv.classGroupEquiv σ.toRingEquiv v.classGroupMk = v'.classGroupMk := by
      rw [v.classGroupMk_eq_mk0, v'.classGroupMk_eq_mk0, RingEquiv.classGroupEquiv_mk0]
      rfl
    rw [hact_v]
    -- Choose a prime `Q` of `𝓞 L` lying over `v` and transport it to `Q' = eL(Q)` over `v'`.
    obtain ⟨Q, hQp, hQover⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
    let Q' : Ideal (𝓞 L) := Q.map eL.toRingHom
    have hQ'_prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv eL
    have hQ'_ne_bot : Q' ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective eL.injective).not.mpr
        (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
    have hQ'_over : Q'.LiesOver v'.asIdeal := by
      refine ⟨?_⟩
      ext a
      change a ∈ v.asIdeal.map eK.toRingHom ↔ algebraMap (𝓞 K) (𝓞 L) a ∈ Q.map eL.toRingHom
      rw [Ideal.mem_map_iff_of_surjective eK.toRingHom eK.surjective,
        Ideal.mem_map_iff_of_surjective eL.toRingHom eL.surjective]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨algebraMap (𝓞 K) (𝓞 L) b,
          (Ideal.mem_of_liesOver Q v.asIdeal b).mp hb, he_comm b⟩
      · rintro ⟨y, hy, hy_eq⟩
        refine ⟨eK.symm a, ?_, eK.apply_symm_apply a⟩
        rw [Ideal.mem_of_liesOver Q v.asIdeal, ← he_symm_comm a]
        have hy' : eL.symm (algebraMap (𝓞 K) (𝓞 L) a) = y := by
          rw [← hy_eq]
          exact eL.symm_apply_apply y
        rwa [hy']
    let w' : HeightOneSpectrum (𝓞 L) := ⟨Q', hQ'_prime, hQ'_ne_bot⟩
    have hQ'_unram : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
      (isAdmissibleModulus_one_iff.1 h).1 w'
    have hFrob1 : IsArithFrobAt (𝓞 K) (unramArtinMap h v'.classGroupMk) Q' :=
      isArithFrobAt_unramArtinMap_classGroupMk h v' Q'
    have hFrob0 : IsArithFrobAt (𝓞 K) (unramArtinMap h v.classGroupMk) Q :=
      isArithFrobAt_unramArtinMap_classGroupMk h v Q
    -- Transport `IsArithFrobAt` from `Q` to `Q'` along `eL`.
    have hcard_eq : Nat.card (𝓞 K ⧸ Q'.under (𝓞 K)) = Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
      have hu1 : Q'.under (𝓞 K) = P' := (Ideal.over_def Q' v'.asIdeal).symm
      have hu0 : Q.under (𝓞 K) = v.asIdeal := (Ideal.over_def Q v.asIdeal).symm
      rw [hu1, hu0]
      exact (Nat.card_congr (Ideal.quotientEquiv v.asIdeal P' eK rfl).toEquiv).symm
    have hFrob2 : IsArithFrobAt (𝓞 K)
        (RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσ
          (unramArtinMap h v.classGroupMk)) Q' := by
      intro y
      change (RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσ
          (unramArtinMap h v.classGroupMk)) • y -
          y ^ Nat.card (𝓞 K ⧸ Q'.under (𝓞 K)) ∈ Q'
      rw [hcard_eq]
      let x : 𝓞 L := eL.symm y
      have hy_eq : y = eL x := (eL.apply_symm_apply y).symm
      have hsmul : (RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσ
          (unramArtinMap h v.classGroupMk)) • y =
          eL (unramArtinMap h v.classGroupMk • x) := by
        apply NumberField.RingOfIntegers.coe_injective
        change (RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσ
            (unramArtinMap h v.classGroupMk)) (y : L) =
          σL (unramArtinMap h v.classGroupMk (x : L))
        rw [RingEquiv.algAutCongr_apply]
        rfl
      rw [hsmul, hy_eq, ← map_pow, ← map_sub]
      exact Ideal.mem_map_of_mem eL.toRingHom (hFrob0 x)
    exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt hFrob1 hFrob2
  | one => simp
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [hx]

/-- **Eigenspace projection from a Galois-equivariant surjection**: if `Cl(ℚ(ζ_p))` surjects onto a
group `G` with an element of order `p` via a homomorphism equivariant for `ω_p^m`, then
`Cl(ℚ(ζ_p))[p](ω_p^m)` contains a nontrivial element. -/
theorem exists_classGroup_eigenspace_of_equivariant_surj {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (m : ℤ) {G : Type*} [Group G] (g₀ : G) (hg₀_ord : orderOf g₀ = p)
    (φ : ClassGroup (𝓞 (CyclotomicField p ℚ)) →* G) (hφ_surj : Function.Surjective φ)
    (hφ_equiv : ∀ (σ : Gal(CyclotomicField p ℚ/ℚ)) (c : ClassGroup (𝓞 (CyclotomicField p ℚ))),
      φ (RingEquiv.classGroupEquiv σ.toRingEquiv c) =
        φ c ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ m : (ZMod p)ˣ) : ZMod p).val) :
    ∃ x : ClassGroup (𝓞 (CyclotomicField p ℚ)),
      x ≠ 1 ∧ x ^ p = 1 ∧
      ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
        RingEquiv.classGroupEquiv σ.toRingEquiv x =
          x ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ m : (ZMod p)ˣ) : ZMod p).val := by
  let K := CyclotomicField p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  let _ : Fintype Gal(K/ℚ) := Fintype.ofEquiv _ (galEquivZMod p K).symm.toEquiv
  -- Lift `g₀` to a `p`-primary class `y` with `φ y = g₀`.
  obtain ⟨c₀, hc₀⟩ := hφ_surj g₀
  let d := orderOf c₀
  have hd_pos : 0 < d := orderOf_pos c₀
  let a := d.factorization p
  let b := d / p ^ a
  have hpa_dvd : p ^ a ∣ d := Nat.ordProj_dvd d p
  have hd_eq : p ^ a * b = d := Nat.mul_div_cancel' hpa_dvd
  have hcop_pb : p.Coprime b := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hpb
    have hpow : p ^ (a + 1) ∣ d := by
      rcases hpb with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc d = p ^ a * b := hd_eq.symm
        _ = p ^ a * (p * t) := by rw [ht]
        _ = p ^ (a + 1) * t := by rw [pow_succ]; ring
    have hle : a + 1 ≤ a := (hp.out.pow_dvd_iff_le_factorization hd_pos.ne').mp hpow
    omega
  have hp_dvd_d : p ∣ d := by
    rw [← hg₀_ord]
    exact orderOf_dvd_of_pow_eq_one (by rw [← hc₀, ← map_pow, pow_orderOf_eq_one, map_one])
  have ha_ge : 1 ≤ a := by
    have h1 : p ^ 1 ∣ d := by simpa using hp_dvd_d
    exact (hp.out.pow_dvd_iff_le_factorization hd_pos.ne').mp h1
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0
    exact (hp.out.coprime_iff_not_dvd.mp hcop_pb) ((ZMod.natCast_eq_zero_iff b p).mp h0)
  let u : ℕ := ((b : ZMod p)⁻¹).val
  have hbu_mod : b * u ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp only [u, ZMod.natCast_zmod_val, mul_inv_cancel₀ hb_ne]
  let y : ClassGroup (𝓞 K) := c₀ ^ (b * u)
  have hy_pow : y ^ (p ^ a) = 1 := by
    dsimp only [y]
    rw [← pow_mul, show b * u * p ^ a = d * u by rw [← hd_eq]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have hφy : φ y = g₀ := by
    dsimp only [y]
    rw [map_pow, hc₀]
    have hgp : g₀ ^ p = 1 := by rw [← hg₀_ord, pow_orderOf_eq_one]
    simpa only [pow_one] using pow_eq_pow_of_modEq hbu_mod hgp
  -- Project `y` onto the `ω_p^m`-eigenspace modulo `p ^ a`.
  let ωa : Gal(K/ℚ) →* (ZMod (p ^ a))ˣ :=
    (teichmullerModPow p a).comp (galEquivZMod p K).toMonoidHom
  let eExp (σ : Gal(K/ℚ)) : ℕ := (((ωa σ ^ (-m) : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val)
  let z : ClassGroup (𝓞 K) :=
    ∏ σ : Gal(K/ℚ), (RingEquiv.classGroupEquiv σ.toRingEquiv y) ^ eExp σ
  have hconj_pow (σ : Gal(K/ℚ)) : (RingEquiv.classGroupEquiv σ.toRingEquiv y) ^ (p ^ a) = 1 := by
    rw [← map_pow, hy_pow, map_one]
  have hz_pow : z ^ (p ^ a) = 1 := by
    dsimp only [z]
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun σ _ ↦ by
      rw [← pow_mul, mul_comm, pow_mul, hconj_pow, one_pow]
  have hz_eig (τ : Gal(K/ℚ)) :
      RingEquiv.classGroupEquiv τ.toRingEquiv z =
        z ^ (((ωa τ ^ m : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val) := by
    dsimp only [z]
    rw [map_prod, ← Finset.prod_pow]
    have hmap :
        (∏ σ : Gal(K/ℚ),
          RingEquiv.classGroupEquiv τ.toRingEquiv
            ((RingEquiv.classGroupEquiv σ.toRingEquiv y) ^ eExp σ)) =
        ∏ σ : Gal(K/ℚ),
          (RingEquiv.classGroupEquiv (τ * σ).toRingEquiv y) ^ eExp σ := by
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [map_pow]
      congr 1
      have hcomp : (τ * σ).toRingEquiv = σ.toRingEquiv.trans τ.toRingEquiv := by
        ext t; rfl
      rw [hcomp, RingEquiv.classGroupEquiv_trans, MulEquiv.trans_apply]
    rw [hmap]
    have hreindex := Fintype.prod_equiv (Equiv.mulLeft τ)
      (fun σ : Gal(K/ℚ) ↦ (RingEquiv.classGroupEquiv (τ * σ).toRingEquiv y) ^ eExp σ)
      (fun σ' : Gal(K/ℚ) ↦ (RingEquiv.classGroupEquiv σ'.toRingEquiv y) ^ eExp (τ⁻¹ * σ'))
      (fun σ ↦ by simp)
    rw [hreindex]
    refine Finset.prod_congr rfl fun σ' _ ↦ ?_
    rw [← pow_mul]
    have hmod_pa :
        eExp (τ⁻¹ * σ') ≡
          eExp σ' * (((ωa τ ^ m : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val) [MOD p ^ a] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      simp only [eExp, ZMod.natCast_zmod_val, map_mul, map_inv, mul_zpow, inv_zpow, zpow_neg]
      rw [mul_inv_rev, inv_inv, Units.val_mul]
    exact pow_eq_pow_of_modEq hmod_pa (hconj_pow σ')
  -- Evaluate `φ z = g₀ ^ (p - 1) ≠ 1`, proving `z ≠ 1`.
  have hmod_teich (σ : Gal(K/ℚ)) (n : ℤ) :
      ((((ωa σ ^ n : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val : ℕ) : ZMod p) =
        ((galEquivZMod p K σ ^ n : (ZMod p)ˣ) : ZMod p) := by
    have hdvd_p : p ∣ p ^ a := dvd_pow_self p (by omega)
    have hcast : ZMod.castHom hdvd_p (ZMod p)
        (((ωa σ ^ n : (ZMod (p ^ a))ˣ) : ZMod (p ^ a))) =
        ((galEquivZMod p K σ ^ n : (ZMod p)ˣ) : ZMod p) := by
      have h1 : ZMod.castHom hdvd_p (ZMod p) ((ωa σ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) =
          (galEquivZMod p K σ : ZMod p) := teichmullerModPow_mod_p ha_ge (galEquivZMod p K σ)
      have h1u : Units.map (ZMod.castHom hdvd_p (ZMod p)).toMonoidHom (ωa σ) =
          galEquivZMod p K σ := Units.ext h1
      have hnu := congrArg (· ^ n) h1u
      rw [← map_zpow] at hnu
      exact congrArg Units.val hnu
    rw [← hcast]
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (((ωa σ ^ n : (ZMod (p ^ a))ˣ) : ZMod (p ^ a))), map_natCast]
  have hφz : φ z = g₀ ^ (p - 1) := by
    have hterm (σ : Gal(K/ℚ)) :
        φ ((RingEquiv.classGroupEquiv σ.toRingEquiv y) ^ eExp σ) = g₀ := by
      rw [map_pow, hφ_equiv σ y, hφy, ← pow_mul]
      have hgp : g₀ ^ p = 1 := by rw [← hg₀_ord, pow_orderOf_eq_one]
      have hmod1 :
          (((galEquivZMod p K σ ^ m : (ZMod p)ˣ) : ZMod p).val * eExp σ) ≡ 1 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp only [eExp]
        rw [hmod_teich σ (-m), ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_add,
          add_neg_cancel, zpow_zero, Units.val_one]
      simpa only [pow_one] using pow_eq_pow_of_modEq hmod1 hgp
    have hprod_ind (s : Finset Gal(K/ℚ)) :
        φ (∏ σ ∈ s, (RingEquiv.classGroupEquiv σ.toRingEquiv y) ^ eExp σ) = g₀ ^ s.card := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert σ s hσ ih =>
        rw [Finset.prod_insert hσ, map_mul, hterm σ, ih, Finset.card_insert_of_notMem hσ, pow_succ']
    have hcard : Fintype.card Gal(K/ℚ) = p - 1 := by
      let eGal : Gal(K/ℚ) ≃ (ZMod p)ˣ := (galEquivZMod p K).toEquiv
      rw [Fintype.card_congr eGal, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    simpa [z, Finset.card_univ, hcard] using hprod_ind Finset.univ
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [h1, map_one] at hφz
    have hdvd : p ∣ p - 1 := by
      have h1' : orderOf g₀ ∣ p - 1 := orderOf_dvd_of_pow_eq_one hφz.symm
      rwa [hg₀_ord] at h1'
    have hp2 : 2 ≤ p := hp.out.two_le
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Take `z ^ (p ^ (r - 1))` to get a `p`-torsion element in the `ω_p^m`-eigenspace.
  obtain ⟨r, -, hr_ord⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hz_pow)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr_ord
    exact hz_ne (orderOf_eq_one_iff.mp hr_ord)
  let x : ClassGroup (𝓞 K) := z ^ (p ^ (r - 1))
  refine ⟨x, ?_, ?_, ?_⟩
  · intro hx1
    have hdvd : orderOf z ∣ p ^ (r - 1) := orderOf_dvd_of_pow_eq_one hx1
    rw [hr_ord] at hdvd
    have hle := Nat.le_of_dvd (pow_pos hp.out.pos _) hdvd
    have hlt : p ^ (r - 1) < p ^ r := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  · dsimp only [x]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, ← hr_ord, pow_orderOf_eq_one]
  · intro σ
    have hxp : x ^ p = 1 := by
      dsimp only [x]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, ← hr_ord, pow_orderOf_eq_one]
    dsimp only [x]
    rw [map_pow, hz_eig σ, ← pow_mul, mul_comm, pow_mul]
    have hmod_p :
        (((ωa σ ^ m : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val) ≡
          ((galEquivZMod p K σ ^ m : (ZMod p)ˣ) : ZMod p).val [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      exact hmod_teich σ m
    exact pow_eq_pow_of_modEq hmod_p hxp

end UnramArtin

/-! ### 2. Unramifiedness of Kummer Extensions `K(u^{1/p})/K` When `u ≡ 1 (mod π^p)` -/

section KummerUnramified

private lemma adjoin_adjoinRoot_root_eq_top {K : Type*} [Field K] (f : K[X])
    [Fact (Irreducible f)] :
    IntermediateField.adjoin K {AdjoinRoot.root f} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hmk (P : K[X]) : AdjoinRoot.mk f P ∈ IntermediateField.adjoin K {AdjoinRoot.root f} := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem ?_
        (pow_mem (IntermediateField.mem_adjoin_simple_self K (AdjoinRoot.root f)) n)
      change algebraMap K (AdjoinRoot f) a ∈ IntermediateField.adjoin K {AdjoinRoot.root f}
      exact IntermediateField.algebraMap_mem _ a
  induction y using AdjoinRoot.induction_on with | ih P => exact hmk P

/-- **Unramifiedness of Kummer extensions from `π^p`-congruence**: for `K = ℚ(ζ_p)` (`p ≥ 5`),
if `u ∈ (𝓞 K)ˣ` satisfies `u ≡ 1 (mod (ζ_p - 1)^p)` and `X^p - u` is irreducible over `K`, then
`L = AdjoinRoot (X^p - u)` admits the trivial modulus `Modulus.one K`. -/
theorem kummer_adjoinRoot_isAdmissibleModulus_one {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp5 : 5 ≤ p)
    (u : (𝓞 (CyclotomicField p ℚ))ˣ)
    [hf : Fact (Irreducible (X ^ p - C (((u : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ))))]
    [NumberField (AdjoinRoot (X ^ p - C (((u : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ))))]
    [IsAbelianGalois (CyclotomicField p ℚ)
      (AdjoinRoot (X ^ p - C (((u : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ))))]
    (hcongr : (u : 𝓞 (CyclotomicField p ℚ)) - 1 ∈
      Ideal.span {((IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger -
        1) ^ p}) :
    IsAdmissibleModulus (CyclotomicField p ℚ)
      (AdjoinRoot (X ^ p - C (((u : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ))))
      (Modulus.one (CyclotomicField p ℚ)) := by
  let K := CyclotomicField p ℚ
  let f : K[X] := X ^ p - C (((u : 𝓞 K) : K))
  let L := AdjoinRoot f
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  let π : 𝓞 K := hζ.toInteger - 1
  let s : L := AdjoinRoot.root f
  have hs_pow : s ^ p = algebraMap K L ((u : 𝓞 K) : K) := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f) s f = 0 := AdjoinRoot.eval₂_root f
    have heval : Polynomial.eval₂ (AdjoinRoot.of f) s f =
        s ^ p - AdjoinRoot.of f ((u : 𝓞 K) : K) := by
      simp [f]
    exact sub_eq_zero.mp (heval.symm.trans h0)
  have hgen : IntermediateField.adjoin K {s} = ⊤ := adjoin_adjoinRoot_root_eq_top f
  -- Infinite places: `K = ℚ(ζ_p)` is totally complex, so `L/K` is unramified at infinity.
  have _ : IsTotallyComplex K :=
    NumberField.nrRealPlaces_eq_zero_iff.mp
      (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega : 2 < p) hζ)
  have hinf : IsUnramifiedAtInfinitePlaces K L := IsTotallyComplex.isUnramifiedAtInfinitePlaces
  -- Finite places: split according to whether `(p : 𝓞 K) ∈ w.under (𝓞 K)`.
  rw [isAdmissibleModulus_one_iff]
  refine ⟨fun w ↦ ?_, hinf⟩
  have hs_int : IsIntegral ℤ s := by
    have hu_int : IsIntegral ℤ (algebraMap K L ((u : 𝓞 K) : K)) :=
      ((u : 𝓞 K).property).map (IsScalarTower.toAlgHom ℤ K L)
    exact IsIntegral.of_pow hp.out.pos (hs_pow ▸ hu_int)
  let sO : 𝓞 L := ⟨s, hs_int⟩
  have hsO_pow : sO ^ p = algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) := by
    apply NumberField.RingOfIntegers.coe_injective
    change s ^ p = algebraMap K L ((u : 𝓞 K) : K)
    exact hs_pow
  let P : Ideal (𝓞 K) := w.asIdeal.under (𝓞 K)
  have hP_prime : P.IsPrime := Ideal.IsPrime.under (𝓞 K) w.asIdeal
  by_cases hpP : (p : 𝓞 K) ∈ P
  · -- Case B: `(p) ⊆ P`, hence `π ∈ P`. Prove `w.asIdeal.inertia Gal(L/K) = ⊥` via `θ = (s - 1)/π`.
    have hπ_mem_P : π ∈ P := by
      have hassoc : Associated (π ^ (p - 1)) (p : 𝓞 K) :=
        IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ
      have hpow_mem : π ^ (p - 1) ∈ P := by
        obtain ⟨e, he⟩ := hassoc
        have h1 : π ^ (p - 1) = (p : 𝓞 K) * ((e⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
          calc π ^ (p - 1) = π ^ (p - 1) * ((e : 𝓞 K) * ((e⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
            _ = (π ^ (p - 1) * (e : 𝓞 K)) * ((e⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by ring
            _ = (p : 𝓞 K) * ((e⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by rw [he]
        rw [h1]
        exact Ideal.mul_mem_right _ P hpP
      exact hP_prime.mem_of_pow_mem (p - 1) hpow_mem
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hcongr
    have hu_eq : (u : 𝓞 K) = 1 + π ^ p * z := by
      have hz' : (u : 𝓞 K) - 1 = π ^ p * z := hz
      linear_combination hz'
    have hπ_ne : (π : K) ≠ 0 := by
      intro h0
      exact hζ.zeta_sub_one_prime'.ne_zero (NumberField.RingOfIntegers.coe_injective h0)
    have hπL_ne : algebraMap K L (π : K) ≠ 0 :=
      (map_ne_zero (algebraMap K L)).mpr hπ_ne
    let θ : L := (s - 1) / algebraMap K L (π : K)
    -- Show `θ` is integral over `𝓞 K`, hence over `ℤ`.
    have hθ_int_OK : IsIntegral (𝓞 K) θ := by
      have hπ_dvd_p : π ^ (p - 1) ∣ (p : 𝓞 K) :=
        (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).dvd
      have hcoeff_dvd (j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
          π ^ p ∣ (p.choose j : 𝓞 K) * π ^ j := by
        have hp_cho : (p : 𝓞 K) ∣ (p.choose j : 𝓞 K) :=
          Nat.cast_dvd_cast (hp.out.dvd_choose_self (by omega) hjp)
        have h1 : π ^ (p - 1) ∣ (p.choose j : 𝓞 K) := dvd_trans hπ_dvd_p hp_cho
        have h2 : π ^ 1 ∣ π ^ j := pow_dvd_pow π hj1
        have h3 := mul_dvd_mul h1 h2
        rwa [← pow_add, Nat.sub_add_cancel hp.out.one_lt.le] at h3
      let c (j : ℕ) : 𝓞 K :=
        if hj : 1 ≤ j ∧ j < p then (hcoeff_dvd j hj.1 hj.2).choose else 0
      have hc_spec (j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
          (p.choose j : 𝓞 K) * π ^ j = π ^ p * c j := by
        dsimp only [c]
        rw [dite_eq_left_of_eq_true (eq_true ⟨hj1, hjp⟩)]
        exact (hcoeff_dvd j hj1 hjp).choose_spec
      let Qpoly : Polynomial (𝓞 K) :=
        X ^ p + (∑ j ∈ Finset.Ico 1 p, C (c j) * X ^ j) - C z
      have hQ_monic : Qpoly.Monic := by
        have hdeg_sum : (∑ j ∈ Finset.Ico 1 p, C (c j) * (X : Polynomial (𝓞 K)) ^ j).degree <
            ((X : Polynomial (𝓞 K)) ^ p).degree := by
          rw [Polynomial.degree_X_pow]
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          apply (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr
          intro j hj
          have hjp : j < p := (Finset.mem_Ico.mp hj).2
          calc (C (c j) * (X : Polynomial (𝓞 K)) ^ j).degree
              ≤ (C (c j)).degree + ((X : Polynomial (𝓞 K)) ^ j).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ 0 + (j : WithBot ℕ) :=
                add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
            _ = (j : WithBot ℕ) := zero_add _
            _ < (p : WithBot ℕ) := WithBot.coe_lt_coe.mpr hjp
        have hdeg_C : (C z : Polynomial (𝓞 K)).degree <
            ((X : Polynomial (𝓞 K)) ^ p).degree := by
          rw [Polynomial.degree_X_pow]
          exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hp.out.pos)
        have hdeg_sub :
            ((∑ j ∈ Finset.Ico 1 p, C (c j) * (X : Polynomial (𝓞 K)) ^ j) - C z).degree <
              ((X : Polynomial (𝓞 K)) ^ p).degree :=
          (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg_sum hdeg_C)
        have heq : Qpoly = X ^ p + ((∑ j ∈ Finset.Ico 1 p, C (c j) * X ^ j) - C z) := by
          dsimp only [Qpoly]; ring
        rw [heq]
        exact (Polynomial.monic_X_pow p).add_of_left hdeg_sub
      refine ⟨Qpoly, hQ_monic, ?_⟩
      -- Multiply `aeval θ Qpoly` by `(algebraMap K L π)^p` and match with `(1 + π * θ)^p = s^p`.
      apply mul_left_cancel₀ (pow_ne_zero p hπL_ne)
      rw [mul_zero]
      have hs_eq : s = algebraMap K L (π : K) * θ + 1 := by
        dsimp only [θ]
        rw [mul_div_cancel₀ _ hπL_ne, sub_add_cancel]
      have hbin : s ^ p =
          (algebraMap K L (π : K)) ^ p * θ ^ p +
            (∑ j ∈ Finset.Ico 1 p,
              algebraMap K L (((p.choose j : 𝓞 K) * π ^ j : 𝓞 K) : K) * θ ^ j) + 1 := by
        rw [hs_eq, add_pow, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp.out.pos]
        simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.choose_zero_right,
          one_pow, mul_pow]
        have hmid :
            (∑ j ∈ Finset.Ico 1 p,
              (algebraMap K L (π : K)) ^ j * θ ^ j * (p.choose j : L)) =
            ∑ j ∈ Finset.Ico 1 p,
              algebraMap K L (((p.choose j : 𝓞 K) * π ^ j : 𝓞 K) : K) * θ ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_mul, map_pow, map_natCast, NumberField.RingOfIntegers.coe_eq_algebraMap]
          ring
        rw [hmid]
        ring
      have hsu : s ^ p = 1 + (algebraMap K L (π : K)) ^ p * algebraMap K L (z : K) := by
        rw [hs_pow, hu_eq]
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, map_one, map_mul,
          map_pow]
        rfl
      have haeval : Polynomial.aeval θ Qpoly =
          θ ^ p + (∑ j ∈ Finset.Ico 1 p, algebraMap K L ((c j : 𝓞 K) : K) * θ ^ j) -
            algebraMap K L (z : K) := by
        dsimp only [Qpoly]
        simp only [map_sub, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X,
          Polynomial.aeval_C, IsScalarTower.algebraMap_apply (𝓞 K) K L,
          NumberField.RingOfIntegers.coe_eq_algebraMap]
        rfl
      rw [← Polynomial.aeval_def, haeval, mul_sub, mul_add, Finset.mul_sum]
      have hsum_eq :
          (∑ j ∈ Finset.Ico 1 p,
            (algebraMap K L (π : K)) ^ p * (algebraMap K L ((c j : 𝓞 K) : K) * θ ^ j)) =
          ∑ j ∈ Finset.Ico 1 p,
            algebraMap K L (((p.choose j : 𝓞 K) * π ^ j : 𝓞 K) : K) * θ ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hjp := (Finset.mem_Ico.mp hj).2
        rw [hc_spec j hj1 hjp]
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]
        ring
      rw [hsum_eq]
      linear_combination hbin.symm.trans hsu
    have hθ_int : IsIntegral ℤ θ := isIntegral_trans θ hθ_int_OK
    let θO : 𝓞 L := ⟨θ, hθ_int⟩
    -- Use `Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal`.
    have _ : w.asIdeal.IsMaximal := w.isMaximal
    have _ : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
    have _ : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
      IsGaloisGroup.of_isIntegralClosure_tower Gal(L/K) ℤ ℚ K L (𝓞 K) (𝓞 L)
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(L/K)) w.asIdeal,
      Subgroup.eq_bot_iff_forall]
    intro τ hτ
    by_contra hτ_ne
    obtain ⟨g, hg_gen, -, hgs⟩ := exists_forall_mem_zpowers_apply_eq hζ hs_pow hgen
    have hfin : Module.finrank K L = p := by
      simpa [K, L, f] using (AdjoinRoot.powerBasis hf.out.ne_zero).finrank
    rw [hfin, Nat.div_self hp.out.pos, pow_one] at hgs
    have hord_g : orderOf g = p := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, IsGalois.card_aut_eq_finrank, hfin]
    have hτ_mem : τ ∈ Subgroup.zpowers g := hg_gen τ
    obtain ⟨r, hr_lt, rfl⟩ : ∃ r < p, g ^ r = τ := by
      rw [Subgroup.mem_zpowers_iff] at hτ_mem
      obtain ⟨n, hn⟩ := hτ_mem
      have hmod_lt : (n % (p : ℤ)).toNat < p := by
        have h1 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hp.out.ne_zero)
        have h2 : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hp.out.pos)
        omega
      refine ⟨(n % (p : ℤ)).toNat, hmod_lt, ?_⟩
      have hgp : g ^ p = 1 := by simpa [hord_g] using pow_orderOf_eq_one g
      have hzpow : g ^ n = g ^ (n % (p : ℤ)) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod n (p : ℤ)]
        rw [zpow_add, zpow_mul, zpow_natCast, hgp, one_zpow, one_mul]
      rw [← hn, hzpow, ← zpow_natCast, Int.toNat_of_nonneg
        (Int.emod_nonneg n (Int.natCast_ne_zero.mpr hp.out.ne_zero))]
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      exact hτ_ne (by rw [hr0, pow_zero])
    have hgp_s : ∀ m : ℕ, (g ^ m) s = algebraMap K L (ζ ^ m) * s := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hgs, pow_succ',
          map_mul]
        ring
    have hgr_s : (g ^ r) s = algebraMap K L (ζ ^ r) * s := hgp_s r
    -- Compute `(g^r) • θO - θO = algebraMap (𝓞 K) (𝓞 L) (∑_{i < r} ζ^i) * sO ∈ w.asIdeal`.
    let S : 𝓞 K := ∑ i ∈ Finset.range r, hζ.toInteger ^ i
    have hgeom : (hζ.toInteger - 1) * S = hζ.toInteger ^ r - 1 := by
      dsimp only [S]
      simpa [mul_comm] using (geom_sum_mul hζ.toInteger r)
    have hsmul_θ : (g ^ r) • θO - θO = algebraMap (𝓞 K) (𝓞 L) S * sO := by
      apply NumberField.RingOfIntegers.coe_injective
      change (g ^ r) θ - θ = algebraMap K L (S : K) * s
      dsimp only [θ]
      rw [map_div₀, map_sub, map_one, AlgEquiv.commutes, hgr_s, ← sub_div]
      apply (div_eq_iff hπL_ne).mpr
      have hgeomL : algebraMap K L (π : K) * algebraMap K L (S : K) =
          algebraMap K L (ζ ^ r) - 1 := by
        rw [← map_mul]
        have h1 : ((π * S : 𝓞 K) : K) = ζ ^ r - 1 := by
          have h2 : (π : K) * (S : K) = ((hζ.toInteger : 𝓞 K) : K) ^ r - 1 := by
            simpa [π] using congrArg (fun a : 𝓞 K ↦ (a : K)) hgeom
          have hz_coe : ((hζ.toInteger : 𝓞 K) : K) = ζ := hζ.coe_toInteger
          rw [hz_coe] at h2
          simpa using h2
        simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap K L) h1
      calc algebraMap K L (ζ ^ r) * s - 1 - (s - 1)
          = (algebraMap K L (ζ ^ r) - 1) * s := by ring
        _ = (algebraMap K L (π : K) * algebraMap K L (S : K)) * s := by rw [hgeomL]
        _ = algebraMap K L (S : K) * s * algebraMap K L (π : K) := by ring
    have hS_mul_mem : algebraMap (𝓞 K) (𝓞 L) S * sO ∈ w.asIdeal := by
      rw [← hsmul_θ]
      exact Ideal.mem_inertia.mp hτ θO
    have hsO_not_mem : sO ∉ w.asIdeal := by
      intro hs_mem
      have hpow_mem : sO ^ p ∈ w.asIdeal := Ideal.pow_mem_of_mem w.asIdeal hs_mem p hp.out.pos
      rw [hsO_pow] at hpow_mem
      have h1_mem : (1 : 𝓞 L) ∈ w.asIdeal := by
        have hmul := Ideal.mul_mem_right (algebraMap (𝓞 K) (𝓞 L) ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
          w.asIdeal hpow_mem
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at hmul
        exact hmul
      exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1_mem isUnit_one)
    have hS_mem_P : S ∈ P :=
      (w.isPrime.mem_or_mem hS_mul_mem).resolve_right hsO_not_mem
    have hS_sub_r : S - (r : 𝓞 K) ∈ P := by
      have heq : S - (r : 𝓞 K) = ∑ i ∈ Finset.range r, (hζ.toInteger ^ i - 1) := by
        dsimp only [S]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [heq]
      refine Ideal.sum_mem P fun i _ ↦ ?_
      obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow hζ.toInteger 1 i
      rw [one_pow] at hq
      rw [hq]
      exact Ideal.mul_mem_right q P hπ_mem_P
    have hr_mem_P : (r : 𝓞 K) ∈ P := by
      have heq : (r : 𝓞 K) = S - (S - (r : 𝓞 K)) := by ring
      rw [heq]
      exact sub_mem hS_mem_P hS_sub_r
    have hcop_rp : Nat.Coprime r p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)).symm
    have hbez := Nat.gcd_eq_gcd_ab r p
    rw [hcop_rp.gcd_eq_one] at hbez
    have h1_mem_P : (1 : 𝓞 K) ∈ P := by
      have hcast : (1 : 𝓞 K) = (r : 𝓞 K) * (Nat.gcdA r p : 𝓞 K) +
          (p : 𝓞 K) * (Nat.gcdB r p : 𝓞 K) := by
        exact_mod_cast hbez
      rw [hcast]
      exact add_mem (Ideal.mul_mem_right _ P hr_mem_P) (Ideal.mul_mem_right _ P hpP)
    exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1_mem_P isUnit_one)
  · -- Case A: `(p) ⊄ P`. Apply `TauCeti.NumberField.isUnramifiedIn_of_pow_eq` directly.
    have hpu_not_mem : (p : 𝓞 K) * (u : 𝓞 K) ∉ P := by
      intro hmem
      rcases hP_prime.mem_or_mem hmem with hp_mem | hu_mem
      · exact hpP hp_mem
      · exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hu_mem u.isUnit)
    have hgen' : IntermediateField.adjoin K {(sO : L)} = ⊤ := hgen
    have hur : Algebra.IsUnramifiedIn (𝓞 L) P :=
      TauCeti.NumberField.isUnramifiedIn_of_pow_eq hgen' hsO_pow hpu_not_mem
    exact hur w.asIdeal w.isPrime (Ideal.LiesOver.mk rfl)

end KummerUnramified

/-! ### 3. Case 1 of Ribet's Converse -/

section CaseOne

/-- **Case 1 of Ribet's converse**: if `p ∣ (bernoulli k).num` (with prime `p ≥ 5` and
`2 ≤ k ≤ p - 3`) and the Kummer unit `η_k` is not a `p`-th power in `ℚ(ζ_p)`, then the
`ω_p^{1 - k}`-eigenspace of `Cl(ℚ(ζ_p))[p]` is nontrivial. -/
theorem exists_classGroup_eigenspace_of_kummerUnit_not_pow {p : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hp5 : 5 ≤ p) {k : ℕ} (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hB : (p : ℤ) ∣ (bernoulli k).num)
    (hnotpow : ∀ β : CyclotomicField p ℚ,
      (((kummerUnit p hp3 k : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
        CyclotomicField p ℚ) ≠ β ^ p) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    ∃ x : ClassGroup (𝓞 (CyclotomicField p ℚ)),
      x ≠ 1 ∧ x ^ p = 1 ∧
      ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
        RingEquiv.classGroupEquiv σ.toRingEquiv x =
          x ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ (1 - (k : ℤ)) :
            (ZMod p)ˣ) : ZMod p).val := by
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  let u : (𝓞 K)ˣ := Units.map (realRingOfIntegersMap p).toMonoidHom (kummerUnit p hp3 k)
  have hu_val : ((u : 𝓞 K) : K) =
      (((kummerUnit p hp3 k : 𝓞 Kp) : Kp) : K) := by
    change ((realRingOfIntegersMap p (kummerUnit p hp3 k : 𝓞 Kp) : 𝓞 K) : K) = _
    exact realRingOfIntegersMap_coe p _
  have hu_notpow : ∀ y : K, y ^ p ≠ ((u : 𝓞 K) : K) := by
    intro y hy
    exact hnotpow y (hu_val.symm.trans hy.symm)
  let f : K[X] := X ^ p - C ((u : 𝓞 K) : K)
  have hirr : Irreducible f := irreducible_X_pow_sub_C_of_prime hp.out hu_notpow
  let _ : Fact (Irreducible f) := ⟨hirr⟩
  let L := AdjoinRoot f
  have _ : Module.Finite K L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have _ : NumberField L := NumberField.of_module_finite K L
  let s : L := AdjoinRoot.root f
  have hs_pow : s ^ p = algebraMap K L ((u : 𝓞 K) : K) := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of f) s f = 0 := AdjoinRoot.eval₂_root f
    have heval : Polynomial.eval₂ (AdjoinRoot.of f) s f =
        s ^ p - AdjoinRoot.of f ((u : 𝓞 K) : K) := by
      simp [f]
    exact sub_eq_zero.mp (heval.symm.trans h0)
  have hgen : IntermediateField.adjoin K {s} = ⊤ := adjoin_adjoinRoot_root_eq_top f
  have _ : IsGalois K L := isGalois_of_pow_eq_of_adjoin_eq_top hζ hs_pow hgen
  have _ : IsCyclic Gal(L/K) := isCyclic_of_pow_eq_of_adjoin_eq_top hζ hs_pow hgen
  have _ : IsAbelianGalois K L := { is_comm := inferInstance }
  have hcongr : (u : 𝓞 K) - 1 ∈ Ideal.span {(hζ.toInteger - 1) ^ p} :=
    kummerUnit_sub_one_mem_prime_pow hp3 hp5 hk_ge hk_le hB
  have hadm : IsAdmissibleModulus K L (Modulus.one K) :=
    kummer_adjoinRoot_isAdmissibleModulus_one hp5 u hcongr
  -- Obtain the canonical generator `g₀` of `Gal(L/K)` with `g₀ s = ζ * s`.
  obtain ⟨g₀, hg₀_gen, -, hg₀_s⟩ := exists_forall_mem_zpowers_apply_eq hζ hs_pow hgen
  have hfin : Module.finrank K L = p := by
    have h1 : Module.finrank K L = f.natDegree := by
      simpa [L] using (AdjoinRoot.powerBasis hirr.ne_zero).finrank
    rw [h1, Polynomial.natDegree_X_pow_sub_C]
  rw [hfin, Nat.div_self hp.out.pos, pow_one] at hg₀_s
  have hg₀_ord : orderOf g₀ = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀_gen, IsGalois.card_aut_eq_finrank, hfin]
  have hg₀_pow (n : ℕ) : (g₀ ^ n) s = algebraMap K L (ζ ^ n) * s := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hg₀_s, pow_succ', map_mul]
      ring
  -- Apply `exists_classGroup_eigenspace_of_equivariant_surj` to `φ = unramArtinMap hadm`.
  refine exists_classGroup_eigenspace_of_equivariant_surj (1 - (k : ℤ)) g₀ hg₀_ord
    (unramArtinMap hadm) (unramArtinMap_surjective hadm) fun σ c ↦ ?_
  -- Lift `σ ∈ Gal(K/ℚ)` to `σL : L ≃ₐ[ℚ] L` sending `s ↦ s ^ e * cK`.
  obtain ⟨cKp, -, hgal_Kp⟩ := kummerUnit_gal_eigenspace hp3 (by omega : k ≤ p - 1) σ
  let e : ℕ := ((galEquivZMod p K σ : ZMod p) ^ k).val
  let cK : K := (((cKp : 𝓞 Kp) : Kp) : K)
  have hσu : σ ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) ^ e * cK ^ p := by
    have hmap := congrArg (fun v : (𝓞 Kp)ˣ ↦ (((v : 𝓞 Kp) : Kp) : K)) hgal_Kp
    have hlhs :
        (((Units.map (MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
          (AlgEquiv.restrictNormalHom Kp σ)).toRingHom (kummerUnit p hp3 k) : (𝓞 Kp)ˣ) :
            𝓞 Kp) : Kp) =
        (AlgEquiv.restrictNormalHom Kp σ) ((kummerUnit p hp3 k : 𝓞 Kp) : Kp) :=
      integralClosure.coe_smul (AlgEquiv.restrictNormalHom Kp σ) (kummerUnit p hp3 k : 𝓞 Kp)
    have hlhs' :
        ((((Units.map (MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
          (AlgEquiv.restrictNormalHom Kp σ)).toRingHom (kummerUnit p hp3 k) : (𝓞 Kp)ˣ) :
            𝓞 Kp) : Kp) : K) =
        σ ((u : 𝓞 K) : K) := by
      rw [hlhs]
      exact (AlgEquiv.restrictNormalHom_apply (F := ℚ) (K₁ := K) Kp σ
        ((kummerUnit p hp3 k : 𝓞 Kp) : Kp)).trans (congrArg σ hu_val.symm)
    rw [hlhs'] at hmap
    simpa [hu_val, cK, e] using hmap
  let xL : L := s ^ e * algebraMap K L cK
  have hxL_root : Polynomial.eval₂ ((algebraMap K L).comp σ.toRingHom) xL f = 0 := by
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      RingHom.coe_comp, Function.comp_apply]
    have hpow : xL ^ p = algebraMap K L (((u : 𝓞 K) : K) ^ e * cK ^ p) := by
      dsimp only [xL]
      rw [mul_pow, ← pow_mul, mul_comm e p, pow_mul, hs_pow, map_mul, map_pow, map_pow]
    rw [hpow, ← hσu]
    exact sub_self _
  let φRing : L →+* L := AdjoinRoot.lift ((algebraMap K L).comp σ.toRingHom) xL hxL_root
  let φAlg : L →ₐ[ℚ] L :=
    { φRing with
      commutes' := fun q ↦ by
        change φRing (algebraMap K L (algebraMap ℚ K q)) = algebraMap K L (algebraMap ℚ K q)
        change AdjoinRoot.lift ((algebraMap K L).comp σ.toRingHom) xL hxL_root
          (AdjoinRoot.of f (algebraMap ℚ K q)) = _
        rw [AdjoinRoot.lift_of]
        simp }
  have hφ_bij : Function.Bijective φAlg :=
    ⟨φAlg.injective, (LinearMap.injective_iff_surjective (f := φAlg.toLinearMap)).mp φAlg.injective⟩
  let σL : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φAlg hφ_bij
  have hσL_K (a : K) : σL (algebraMap K L a) = algebraMap K L (σ a) := by
    change AdjoinRoot.lift ((algebraMap K L).comp σ.toRingHom) xL hxL_root (AdjoinRoot.of f a) = _
    rw [AdjoinRoot.lift_of]
    rfl
  have hσL_s : σL s = xL := by
    change AdjoinRoot.lift ((algebraMap K L).comp σ.toRingHom) xL hxL_root (AdjoinRoot.root f) = _
    exact AdjoinRoot.lift_root hxL_root
  -- Show `RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσL_K g = g ^ val(ω(σ)^{1 - k})`.
  let mExp : ℕ := ((galEquivZMod p K σ ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val
  have hconj_g₀ : RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσL_K g₀ = g₀ ^ mExp := by
    have htop : Algebra.adjoin K {s} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic s), hgen, IntermediateField.top_toSubalgebra]
    have hagree_s : σL (g₀ s) = (g₀ ^ mExp) (σL s) := by
      rw [hg₀_s, map_mul, hσL_K, hσL_s]
      dsimp only [xL]
      rw [map_mul, map_pow, hg₀_pow mExp, AlgEquiv.commutes, mul_pow, ← map_pow, ← mul_assoc,
        ← pow_mul]
      have hσζ : σ ζ = ζ ^ (galEquivZMod p K σ : ZMod p).val :=
        galEquivZMod_apply_of_pow_eq p K σ hζ.pow_eq_one
      rw [hσζ]
      congr 2
      have hmod : (galEquivZMod p K σ : ZMod p).val ≡ mExp * e [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        simp only [mExp, e, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
        congr 1
        rw [← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_one]
      exact congrArg (algebraMap K L) (pow_eq_pow_of_modEq hmod hζ.pow_eq_one)
    have hagree_all (y : L) : σL (g₀ y) = (g₀ ^ mExp) (σL y) := by
      let ψ₁ : L →ₐ[ℚ] L := σL.toAlgHom.comp (g₀.restrictScalars ℚ).toAlgHom
      let ψ₂ : L →ₐ[ℚ] L := ((g₀ ^ mExp).restrictScalars ℚ).toAlgHom.comp σL.toAlgHom
      have hy_mem : y ∈ Algebra.adjoin K {s} := htop ▸ Algebra.mem_top
      change ψ₁ y = ψ₂ y
      induction hy_mem using Algebra.adjoin_induction with
      | mem z hz =>
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact hagree_s
      | algebraMap r =>
        change σL (g₀ (algebraMap K L r)) = (g₀ ^ mExp) (σL (algebraMap K L r))
        rw [AlgEquiv.commutes, hσL_K, AlgEquiv.commutes]
      | add a b _ _ ha hb => simp [map_add, ha, hb]
      | mul a b _ _ ha hb => simp [map_mul, ha, hb]
    ext y
    rw [RingEquiv.algAutCongr_apply]
    change σL (g₀ (σL.symm y)) = (g₀ ^ mExp) y
    rw [hagree_all, AlgEquiv.apply_symm_apply]
  have hconj_all (g : Gal(L/K)) :
      RingEquiv.algAutCongr σ.toRingEquiv σL.toRingEquiv hσL_K g = g ^ mExp := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_gen g)
    rw [map_zpow, hconj_g₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [unramArtinMap_gal_equivariant hadm σ σL hσL_K c, hconj_all]

end CaseOne

end Iwasawa
