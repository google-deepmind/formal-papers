module

public import PaperLib.RingTheory.Nullstellensatz.Quaternionic.MatrixEval

import PaperLib.RepresentationTheory.Algebra.CentralFinite
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Alon--Paran Weak and Strong Quaternionic Nullstellensatz

This module establishes the Alon--Paran weak and strong Nullstellensätze over Hamilton's real
quaternions `ℍ[ℝ]` for polynomial rings `AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)` in finitely many
central indeterminates:

* **Weak Nullstellensatz**: for finite `σ` and any left ideal `I`, the commuting zero locus
  `commZeroLocus ℍ[ℝ] I` is empty if and only if `I = ⊤`
  (`AddMonoidAlgebra.commZeroLocus_eq_empty_iff_eq_top_quaternion`,
  `AddMonoidAlgebra.commZeroLocus_nonempty_iff_ne_top_quaternion`).
* **Singleton maximal left ideals**: at any commuting point `p ∈ commPointSet ℍ[ℝ] σ`, the
  vanishing left ideal `commVanishingIdeal {p}` is maximal
  (`AddMonoidAlgebra.isMaximal_commVanishingIdeal_singleton_quaternion`).
* **Strong Nullstellensatz**: for finite `σ` and any left ideal `I`, the left radical
  `I.leftRadical` equals the commuting vanishing left ideal
  `commVanishingIdeal (commZeroLocus ℍ[ℝ] I)`
  (`AddMonoidAlgebra.leftRadical_eq_commVanishingIdeal`,
  `AddMonoidAlgebra.commVanishingIdeal_commZeroLocus_eq_leftRadical`).

## Main declarations

* `AddMonoidAlgebra.commZeroLocus_eq_empty_iff_eq_top_quaternion`,
  `AddMonoidAlgebra.commZeroLocus_nonempty_iff_ne_top_quaternion`: Alon--Paran weak quaternionic
  Nullstellensatz.
* `AddMonoidAlgebra.isMaximal_commVanishingIdeal_singleton_quaternion`: maximality of singleton
  commuting vanishing left ideals in `AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)`.
* `AddMonoidAlgebra.leftRadical_eq_commVanishingIdeal`,
  `AddMonoidAlgebra.commVanishingIdeal_commZeroLocus_eq_leftRadical`: Alon--Paran strong
  quaternionic Nullstellensatz.

## References

* Masood Aryapoor, *Hilbert's Nullstellensatz over quaternions*, arXiv:2312.10799 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Quaternion

namespace AddMonoidAlgebra

section WeakNullstellensatz

private lemma finiteDimensional_quotient_of_isMaximal {σ : Type*} [Finite σ]
    (M : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (hM : M.IsMaximal) :
    FiniteDimensional ℝ (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ) ⧸ M) := by
  classical
  let A := AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)
  let C := MvPolynomial σ ℝ
  let Q := A ⧸ M
  have hQsimple : IsSimpleModule A Q :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
  let ι : C →ₐ[ℝ] A := centralPolyAlgHom σ
  let instAlgCA : Algebra C A :=
    RingHom.toAlgebra' ι.toRingHom fun c a ↦ centralPolyAlgHom_mem_center c a
  have hfinCA : Module.Finite C A := by
    refine ⟨⟨{1, single 0 (Quaternion.basisI ℝ), single 0 (Quaternion.basisJ ℝ),
      single 0 (Quaternion.basisK ℝ)}, top_unique fun F _ ↦ ?_⟩⟩
    obtain ⟨c, rfl⟩ := exists_coordMvPoly_eq_sum_centralPolyAlgHom_mul F
    have hmem : ∀ (l : MvPolynomial σ ℝ) {q : A},
        q ∈ ({1, single 0 (Quaternion.basisI ℝ), single 0 (Quaternion.basisJ ℝ),
          single 0 (Quaternion.basisK ℝ)} : Finset A) →
        ι l * q ∈ Submodule.span C _ := fun l {q} hq ↦
      Submodule.smul_mem _ l (Submodule.subset_span (Finset.mem_coe.mpr hq))
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact hmem _ (by simp)
  let instModCQ : Module C Q := Module.compHom Q ι.toRingHom
  have htower_CAQ : @IsScalarTower C A Q instAlgCA.toSMul _ instModCQ.toSMul :=
    ⟨fun c a q ↦ mul_smul (ι c) a q⟩
  have htower_RCQ : @IsScalarTower ℝ C Q _ instModCQ.toSMul _ :=
    ⟨fun r c q ↦ by
      change ι (r • c) • q = r • (ι c • q)
      rw [map_smul]
      exact IsScalarTower.smul_assoc r (ι c) q⟩
  have htower_RAQ : @IsScalarTower ℝ A Q _ _ _ := inferInstance
  exact @PaperLib.IsSimpleModule.finiteDimensional_of_central_finiteType ℝ C A Q
    _ _ _ _ _ _ instAlgCA hfinCA _ _ instModCQ _ htower_RCQ htower_CAQ htower_RAQ hQsimple

private lemma exists_algHom_complex_of_maximal_leftIdeal {σ : Type*} [Finite σ]
    (M : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (hM : M.IsMaximal) :
    ∃ evC : MvPolynomial σ ℝ →ₐ[ℝ] ℂ,
      RingHom.ker evC.toRingHom = M.comap (centralPolyAlgHom σ).toRingHom := by
  classical
  let A := AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)
  let C := MvPolynomial σ ℝ
  let Q := A ⧸ M
  have hfinQ : FiniteDimensional ℝ Q := finiteDimensional_quotient_of_isMaximal M hM
  let ι : C →ₐ[ℝ] A := centralPolyAlgHom σ
  let 𝔪 : Ideal C := M.comap ι.toRingHom
  have h𝔪_prime : 𝔪.IsPrime :=
    Ideal.isPrime_comap_of_isCompletelyPrimeLeft ι.toRingHom
      centralPolyAlgHom_mem_center hM.isCompletelyPrimeLeft
  have _ : IsDomain (C ⧸ 𝔪) := Ideal.Quotient.isDomain 𝔪
  have _ : SMulCommClass A ℝ Q :=
    ⟨fun a r q ↦ by
      rw [← algebraMap_smul A r q, ← mul_smul, ← Algebra.commutes r a, mul_smul,
        algebraMap_smul]⟩
  let ψ : C →ₐ[ℝ] Module.End ℝ Q := (Algebra.lsmul ℝ ℝ Q : A →ₐ[ℝ] Module.End ℝ Q).comp ι
  have hker : RingHom.ker ψ.toRingHom = 𝔪 := by
    ext c
    simp only [RingHom.mem_ker, 𝔪, Ideal.mem_comap]
    constructor
    · intro hc
      have h1 := LinearMap.congr_fun hc (Submodule.Quotient.mk (1 : A) : Q)
      change (ι c • (Submodule.Quotient.mk (1 : A) : Q)) = 0 at h1
      change (Submodule.Quotient.mk (ι c * 1) : Q) = 0 at h1
      rw [mul_one, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    · intro hc
      ext q
      induction q using Submodule.Quotient.induction_on with
      | _ a =>
        change (ι c • (Submodule.Quotient.mk a : Q)) = 0
        change (Submodule.Quotient.mk (ι c * a) : Q) = 0
        rw [centralPolyAlgHom_mem_center, Submodule.Quotient.mk_eq_zero]
        exact M.mul_mem_left a hc
  let φ : (C ⧸ 𝔪) →ₐ[ℝ] Module.End ℝ Q :=
    Ideal.Quotient.liftₐ 𝔪 ψ fun c hc ↦ RingHom.mem_ker.mp (hker.symm ▸ hc)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hc_ker : c ∈ RingHom.ker ψ.toRingHom := by
      rw [RingHom.mem_ker]
      exact hx
    rw [hker] at hc_ker
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc_ker
  have _ : FiniteDimensional ℝ (C ⧸ 𝔪) :=
    Module.Finite.of_injective φ.toLinearMap hφ_inj
  have _ : Algebra.IsAlgebraic ℝ (C ⧸ 𝔪) := Algebra.IsAlgebraic.of_finite ℝ (C ⧸ 𝔪)
  have _ : Algebra.IsIntegral ℝ (C ⧸ 𝔪) := Algebra.IsIntegral.of_finite ℝ (C ⧸ 𝔪)
  have hfield : IsField (C ⧸ 𝔪) := isField_of_isIntegral_of_isField' (Field.toIsField ℝ)
  let σR : (C ⧸ 𝔪) →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hσR_inj : Function.Injective σR := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hx0
    have h1 := congrArg σR hy
    rw [map_mul, map_one, hx, zero_mul] at h1
    exact zero_ne_one h1
  let evC : C →ₐ[ℝ] ℂ := σR.comp (Ideal.Quotient.mkₐ ℝ 𝔪)
  refine ⟨evC, ?_⟩
  ext c
  change σR (Ideal.Quotient.mk 𝔪 c) = 0 ↔ c ∈ 𝔪
  rw [← map_zero σR, hσR_inj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem weak_nullstellensatz_aux {σ : Type*} [Finite σ]
    {I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))} (hI : I ≠ ⊤) :
    (commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)))).Nonempty := by
  classical
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨evC, hker_evC⟩ := exists_algHom_complex_of_maximal_leftIdeal M hM
  let z : σ → ℂ := fun s ↦ evC (MvPolynomial.X s)
  have hevC_eq : evC = MvPolynomial.aeval z :=
    MvPolynomial.algHom_ext fun s ↦ (MvPolynomial.aeval_X z s).symm
  by_cases him : ∀ s : σ, (z s).im = 0
  · let r : σ → ℝ := fun s ↦ (z s).re
    let p : σ → ℍ[ℝ] := fun s ↦ (r s : ℍ[ℝ])
    have hp_comm : p ∈ commPointSet ℍ[ℝ] σ := fun a b ↦ Quaternion.coe_commutes (r a) (r b)
    let evReal : MvPolynomial σ ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval r
    have hker_evReal : RingHom.ker evReal.toRingHom ≤
        M.comap (centralPolyAlgHom σ).toRingHom := by
      have hz_coe : ∀ s : σ, ((r s : ℝ) : ℂ) = z s := fun s ↦ Complex.ext rfl (him s).symm
      have hce : ∀ c : MvPolynomial σ ℝ, evC c = ((evReal c : ℝ) : ℂ) := fun c ↦ by
        rw [hevC_eq]
        dsimp only [evReal]
        induction c using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, map_add, Complex.ofReal_add, ha, hb]
        | mul_X a s ha =>
          rw [map_mul, map_mul, Complex.ofReal_mul, ha, MvPolynomial.aeval_X,
            MvPolynomial.aeval_X, hz_coe s]
      intro c hc
      rw [← hker_evC, RingHom.mem_ker]
      change evC c = 0
      rw [hce c, show evReal c = 0 from hc, Complex.ofReal_zero]
    have hker_eval : RingHom.ker (evalQuaternion evReal).toRingHom ≤ M :=
      ker_evalQuaternion_le_of_comap M evReal hker_evReal
    have hsurj : Function.Surjective (evalQuaternion evReal) :=
      evalQuaternion_surjective fun w ↦ ⟨MvPolynomial.C w, MvPolynomial.aeval_C r w⟩
    refine ⟨p, hp_comm, fun F hFI ↦ ?_⟩
    by_contra h0
    have h0' : evalQuaternion evReal F ≠ 0 := by rwa [← commEval_coe_eq_evalQuaternion]
    obtain ⟨G, hG⟩ := hsurj (evalQuaternion evReal F)⁻¹
    have hsub : 1 - G * F ∈ M := hker_eval (by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul]
      change 1 - evalQuaternion evReal G * evalQuaternion evReal F = 0
      rw [hG, inv_mul_cancel₀ h0', sub_self])
    have h1 : (1 : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) ∈ M := by
      simpa using M.add_mem hsub (M.mul_mem_left G (hIM hFI))
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)
  · push Not at him
    obtain ⟨s₀, hs₀⟩ := him
    have hker_comap : RingHom.ker (MvPolynomial.aeval (R := ℝ) z).toRingHom ≤
        M.comap (centralPolyAlgHom σ).toRingHom := by
      rw [← hevC_eq, hker_evC]
    have hker_eval : RingHom.ker (evalToComplexMatrix z).toRingHom ≤ M :=
      ker_evalToComplexMatrix_le_of_comap M z hker_comap
    let N := M.map (evalToComplexMatrix z).toRingHom
    have hN : N ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one]
      intro h1
      obtain ⟨m, hmM, hm1⟩ := (Ideal.mem_map_iff_of_surjective _
        (evalToComplexMatrix_surjective hs₀)).mp h1
      have hsub : 1 - m ∈ M := hker_eval (by
        rw [RingHom.mem_ker, map_sub, map_one]
        change 1 - (evalToComplexMatrix z).toRingHom m = 0
        rw [hm1, sub_self])
      have h1M : (1 : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) ∈ M := by
        simpa using M.add_mem hsub hmM
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
    obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_of_ne_top hN
    obtain ⟨p, hp_comm, hp_iff⟩ := exists_commPointSet_commEval_eq_zero_iff_mulVec_eq_zero z hv
    refine ⟨p, hp_comm, fun F hFI ↦ ?_⟩
    exact (hp_iff F).mpr (hNv _ (Ideal.mem_map_of_mem _ (hIM hFI)))

/-- **Alon--Paran weak quaternionic Nullstellensatz.** For any finite index type `σ` and left ideal
`I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))`, the commuting zero locus `commZeroLocus ℍ[ℝ] I` is
empty if and only if `I = ⊤`. -/
theorem commZeroLocus_eq_empty_iff_eq_top_quaternion {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) :
    commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ commZeroLocus_top⟩
  obtain ⟨p, hp⟩ := weak_nullstellensatz_aux hne
  rw [h] at hp
  exact hp

/-- **Nonemptiness form of the Alon--Paran weak quaternionic Nullstellensatz.** -/
theorem commZeroLocus_nonempty_iff_ne_top_quaternion {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) :
    (commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)))).Nonempty ↔ I ≠ ⊤ := by
  rw [← Set.ne_empty_iff_nonempty, not_iff_not]
  exact commZeroLocus_eq_empty_iff_eq_top_quaternion I

end WeakNullstellensatz

section StrongNullstellensatz

/-- Every singleton commuting vanishing left ideal `commVanishingIdeal {p}` at
`p ∈ commPointSet ℍ[ℝ] σ` is maximal (and hence completely prime). -/
theorem isMaximal_commVanishingIdeal_singleton_quaternion {σ : Type*} {p : σ → ℍ[ℝ]}
    (hp : p ∈ commPointSet ℍ[ℝ] σ) :
    (commVanishingIdeal ({p} : Set (σ → ℍ[ℝ]))).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_, fun J G _ hGp hGJ ↦ ?_⟩
  · rw [mem_commVanishingIdeal_iff]
    intro h
    have h1 := h p (Set.mem_singleton p) hp
    rw [commEval_one hp] at h1
    exact one_ne_zero h1
  · have hGp0 : commEval p G ≠ 0 := fun h0 ↦ hGp <| by
      rintro q rfl _
      exact h0
    have hrem : G - single (0 : σ →₀ ℕ) (commEval p G) ∈ commVanishingIdeal {p} := by
      rw [mem_commVanishingIdeal_iff]
      rintro q rfl hq
      exact commEval_eq_zero_of_mem_spanCentralXSubSingleZero hq
        (sub_commEval_mem_spanCentralXSubSingleZero hq G)
    have hcJ : single (0 : σ →₀ ℕ) (commEval p G) ∈ J := by
      simpa using J.sub_mem hGJ (‹_ ≤ J› hrem)
    simpa [hGp0, ← AddMonoidAlgebra.one_def] using
      J.mul_mem_left (single (0 : σ →₀ ℕ) (commEval p G)⁻¹) hcJ

private lemma clear_denom_quaternion {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (q : ℍ[K]) :
    ∃ (s : D) (q₀ : ℍ[D]), s ≠ 0 ∧
      Quaternion.mapRingHom (algebraMap D K) q₀ = ((algebraMap D K s : K) : ℍ[K]) * q := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors D)
    ({q.re, q.imI, q.imJ, q.imK} : Finset K)
  obtain ⟨r₀, hr₀⟩ := hb q.re (by simp)
  obtain ⟨r₁, hr₁⟩ := hb q.imI (by simp)
  obtain ⟨r₂, hr₂⟩ := hb q.imJ (by simp)
  obtain ⟨r₃, hr₃⟩ := hb q.imK (by simp)
  rw [Algebra.smul_def] at hr₀ hr₁ hr₂ hr₃
  refine ⟨b, ⟨r₀, r₁, r₂, r₃⟩, mem_nonZeroDivisors_iff_ne_zero.mp b.property, ?_⟩
  ext <;> simp [hr₀, hr₁, hr₂, hr₃]

private noncomputable def localizedLeftIdeal {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (P_D : Ideal ℍ[D]) : Ideal ℍ[K] where
  carrier := {x : ℍ[K] | ∃ (s : D) (p : ℍ[D]), s ≠ 0 ∧ p ∈ P_D ∧
    ((algebraMap D K s : K) : ℍ[K]) * x = Quaternion.mapRingHom (algebraMap D K) p}
  zero_mem' := ⟨1, 0, one_ne_zero, P_D.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨s₁, p₁, hs₁, hp₁, hx⟩ ⟨s₂, p₂, hs₂, hp₂, hy⟩
    refine ⟨s₁ * s₂, s₂ • p₁ + s₁ • p₂, mul_ne_zero hs₁ hs₂, ?_, ?_⟩
    · refine P_D.add_mem ?_ ?_ <;>
        · rw [Algebra.smul_def]
          exact P_D.mul_mem_left _ ‹_›
    · have hid₁ : Quaternion.mapRingHom (algebraMap D K) (s₂ • p₁) =
          ((algebraMap D K s₂ : K) : ℍ[K]) * Quaternion.mapRingHom (algebraMap D K) p₁ := by
        rw [Algebra.smul_def, map_mul, Quaternion.algebraMap_def, Quaternion.mapRingHom_apply_coe]
      have hid₂ : Quaternion.mapRingHom (algebraMap D K) (s₁ • p₂) =
          ((algebraMap D K s₁ : K) : ℍ[K]) * Quaternion.mapRingHom (algebraMap D K) p₂ := by
        rw [Algebra.smul_def, map_mul, Quaternion.algebraMap_def, Quaternion.mapRingHom_apply_coe]
      have hcomm : ((algebraMap D K s₁ : K) : ℍ[K]) * ((algebraMap D K s₂ : K) : ℍ[K]) =
          ((algebraMap D K s₂ : K) : ℍ[K]) * ((algebraMap D K s₁ : K) : ℍ[K]) := by
        rw [← Quaternion.coe_mul, mul_comm, Quaternion.coe_mul]
      calc
        ((algebraMap D K (s₁ * s₂) : K) : ℍ[K]) * (x + y)
            = ((algebraMap D K s₁ : K) : ℍ[K]) * ((algebraMap D K s₂ : K) : ℍ[K]) * x +
                ((algebraMap D K s₁ : K) : ℍ[K]) * ((algebraMap D K s₂ : K) : ℍ[K]) * y := by
              rw [map_mul, Quaternion.coe_mul, mul_add]
        _ = ((algebraMap D K s₂ : K) : ℍ[K]) * (((algebraMap D K s₁ : K) : ℍ[K]) * x) +
              ((algebraMap D K s₁ : K) : ℍ[K]) * (((algebraMap D K s₂ : K) : ℍ[K]) * y) := by
              congr 1
              · rw [hcomm, mul_assoc]
              · rw [mul_assoc]
        _ = Quaternion.mapRingHom (algebraMap D K) (s₂ • p₁ + s₁ • p₂) := by
              rw [hx, hy, map_add, hid₁, hid₂]
  smul_mem' := by
    rintro z x ⟨s, p, hs, hp, hx⟩
    obtain ⟨t, z₀, ht, hz⟩ := clear_denom_quaternion (D := D) z
    refine ⟨t * s, z₀ * p, mul_ne_zero ht hs, P_D.mul_mem_left z₀ hp, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, Quaternion.coe_mul, hz, ← hx]
    have hc : ((algebraMap D K s : K) : ℍ[K]) * z = z * ((algebraMap D K s : K) : ℍ[K]) :=
      Quaternion.coe_commutes _ _
    calc
      ((algebraMap D K t : K) : ℍ[K]) * ((algebraMap D K s : K) : ℍ[K]) * (z * x)
          = (((algebraMap D K t : K) : ℍ[K]) * z) * (((algebraMap D K s : K) : ℍ[K]) * x) := by
            rw [mul_assoc, mul_assoc, ← mul_assoc ((algebraMap D K s : K) : ℍ[K]) z x, hc,
              mul_assoc]

private lemma localizedLeftIdeal_isMaximal {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (h2K : (2 : K) ≠ 0) {P_D : Ideal ℍ[D]}
    (hP_D_cp : P_D.IsCompletelyPrimeLeft) (hcoe : ∀ s : D, (s : ℍ[D]) ∈ P_D → s = 0) :
    let P_K := localizedLeftIdeal (K := K) P_D
    let j := Quaternion.mapRingHom (algebraMap D K)
    P_K ≠ ⊤ ∧ P_K.comap j = P_D ∧ P_K.IsCompletelyPrimeLeft ∧ P_K.IsMaximal := by
  let P_K := localizedLeftIdeal (K := K) P_D
  let j := Quaternion.mapRingHom (algebraMap D K)
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have hj_inj : Function.Injective j := Quaternion.mapRingHom_injective hinj
  have hPK_def : ∀ x : ℍ[K], x ∈ P_K ↔ ∃ (s : D) (p : ℍ[D]), s ≠ 0 ∧ p ∈ P_D ∧
      ((algebraMap D K s : K) : ℍ[K]) * x = j p := fun _ ↦ Iff.rfl
  have hPK_ne_top : P_K ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    rintro ⟨s, p, hs, hp, h1⟩
    rw [mul_one] at h1
    have hs_eq : (s : ℍ[D]) = p := hj_inj (by simpa [j] using h1)
    exact hs (hcoe s (hs_eq ▸ hp))
  have hPK_comap : P_K.comap j = P_D := by
    ext q
    rw [Ideal.mem_comap, hPK_def]
    refine ⟨?_, fun hq ↦ ⟨1, q, one_ne_zero, hq, by simp⟩⟩
    rintro ⟨s, p, hs, hp, hmul⟩
    have hmul' : j ((s : ℍ[D]) * q) = j p := by
      simpa [j, map_mul, Quaternion.mapRingHom_apply_coe] using hmul
    have hqs : q * (s : ℍ[D]) ∈ P_D := by
      rw [← Quaternion.coe_commutes]
      exact (hj_inj hmul').symm ▸ hp
    have hid : ∀ p' ∈ P_D, p' * (s : ℍ[D]) ∈ P_D := fun p' hp' ↦ by
      rw [← Quaternion.coe_commutes]
      exact P_D.mul_mem_left (s : ℍ[D]) hp'
    rcases hP_D_cp.mem_or_mem_of_rightMul hid hqs with hq' | hs'
    · exact hq'
    · exact absurd (hcoe s hs') hs
  have hPK_cp : P_K.IsCompletelyPrimeLeft := by
    refine ⟨hPK_ne_top, fun {a b} hb hab ↦ ?_⟩
    obtain ⟨sₐ, a₀, hsₐ, ha⟩ := clear_denom_quaternion (D := D) a
    obtain ⟨s_b, b₀, hs_b, hb₀⟩ := clear_denom_quaternion (D := D) b
    have hb_id : ∀ p ∈ P_D, p * b₀ ∈ P_D := fun p hp ↦ by
      have hj_p : j p ∈ P_K := (hPK_def (j p)).mpr ⟨1, p, one_ne_zero, hp, by simp⟩
      have hmul : j (p * b₀) ∈ P_K := by
        rw [map_mul, hb₀, ← mul_assoc, ← Quaternion.coe_commutes, mul_assoc]
        exact P_K.mul_mem_left _ (hb (j p) hj_p)
      exact hPK_comap ▸ Ideal.mem_comap.mpr hmul
    have hab_PD : a₀ * b₀ ∈ P_D := by
      have hmul : j (a₀ * b₀) ∈ P_K := by
        rw [map_mul, ha, hb₀]
        have hc : ((algebraMap D K (sₐ * s_b) : K) : ℍ[K]) * (a * b) =
            (((algebraMap D K sₐ : K) : ℍ[K]) * a) *
              (((algebraMap D K s_b : K) : ℍ[K]) * b) := by
          rw [map_mul, Quaternion.coe_mul]
          have hc' : ((algebraMap D K s_b : K) : ℍ[K]) * a =
              a * ((algebraMap D K s_b : K) : ℍ[K]) := Quaternion.coe_commutes _ _
          calc
            ((algebraMap D K sₐ : K) : ℍ[K]) * ((algebraMap D K s_b : K) : ℍ[K]) * (a * b)
                = ((algebraMap D K sₐ : K) : ℍ[K]) *
                    (((algebraMap D K s_b : K) : ℍ[K]) * a) * b := by simp only [mul_assoc]
            _ = (((algebraMap D K sₐ : K) : ℍ[K]) * a) *
                  (((algebraMap D K s_b : K) : ℍ[K]) * b) := by rw [hc']; simp only [mul_assoc]
        rw [← hc]
        exact P_K.mul_mem_left _ hab
      exact hPK_comap ▸ Ideal.mem_comap.mpr hmul
    have hlift : ∀ (s : D) (x : ℍ[K]) (x₀ : ℍ[D]), s ≠ 0 → x₀ ∈ P_D →
        j x₀ = ((algebraMap D K s : K) : ℍ[K]) * x → x ∈ P_K := by
      intro s x x₀ hs hx₀ hxeq
      have hsK : algebraMap D K s ≠ 0 := fun h ↦ hs (hinj (h.trans (map_zero _).symm))
      have hinv : x = (((algebraMap D K s)⁻¹ : K) : ℍ[K]) * j x₀ := by
        rw [hxeq, ← mul_assoc, ← Quaternion.coe_mul, inv_mul_cancel₀ hsK,
          Quaternion.coe_one, one_mul]
      rw [hinv]
      exact P_K.mul_mem_left _ ((hPK_def (j x₀)).mpr ⟨1, x₀, one_ne_zero, hx₀, by simp⟩)
    rcases hP_D_cp.mem_or_mem_of_rightMul hb_id hab_PD with ha₀ | hb₀'
    · exact Or.inl (hlift sₐ a a₀ hsₐ ha₀ ha)
    · exact Or.inr (hlift s_b b b₀ hs_b hb₀' hb₀)
  exact ⟨hPK_ne_top, hPK_comap, hPK_cp, Quaternion.isMaximal_of_isCompletelyPrimeLeft h2K hPK_cp⟩

private lemma exists_linearIndependent_completion_quat {D K : Type*} [CommRing D] [Field K]
    [Algebra D K] {p₁ p₂ : ℍ[D]} {S : Submodule K ℍ[K]}
    (hS : S = Submodule.span K ({Quaternion.mapRingHom (algebraMap D K) p₁,
      Quaternion.mapRingHom (algebraMap D K) p₂} : Set ℍ[K]))
    (hSdim : Module.finrank K S = 2)
    (hli_01 : LinearIndependent K ![Quaternion.mapRingHom (algebraMap D K) p₁,
      Quaternion.mapRingHom (algebraMap D K) p₂]) :
    let E : Fin 4 → ℍ[D] := ![1, Quaternion.basisI D, Quaternion.basisJ D, Quaternion.basisK D]
    ∃ t₁ t₂ : Fin 4,
      LinearIndependent K (Quaternion.mapRingHom (algebraMap D K) ∘ ![p₁, p₂, E t₁, E t₂]) := by
  let j : ℍ[D] →+* ℍ[K] := Quaternion.mapRingHom (algebraMap D K)
  let E : Fin 4 → ℍ[D] := ![1, Quaternion.basisI D, Quaternion.basisJ D, Quaternion.basisK D]
  have hspan_E : Submodule.span K (Set.range (j ∘ E)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hq : q = q.re • (1 : ℍ[K]) + q.imI • Quaternion.basisI K +
        q.imJ • Quaternion.basisJ K + q.imK • Quaternion.basisK K := by
      ext <;> simp
    rw [hq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp [j, E]⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp [j, E]⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp [j, E]⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, by simp [j, E]⟩)
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    have h4 : Module.finrank K ℍ[K] = 2 := by rw [← finrank_top K ℍ[K], ← htop, hSdim]
    rw [Quaternion.finrank_quaternion_eq_four] at h4
    omega
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : Fin 4, j (E t₁) ∉ S := by
    by_contra hall
    apply hS_ne_top
    rw [eq_top_iff, ← hspan_E, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact not_not.mp fun h ↦ hall ⟨t, h⟩
  let S' : Submodule K ℍ[K] := S ⊔ Submodule.span K ({j (E t₁)} : Set ℍ[K])
  have hS'_ne_top : S' ≠ ⊤ := fun htop ↦ by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S
      (Submodule.span K ({j (E t₁)} : Set ℍ[K]))
    have hle1 : Module.finrank K (Submodule.span K ({j (E t₁)} : Set ℍ[K])) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({j (E t₁)} : Set ℍ[K])
    have h3 : Module.finrank K S' ≤ 3 := by
      change Module.finrank K ↥(S ⊔ Submodule.span K ({j (E t₁)} : Set ℍ[K])) ≤ 3
      omega
    have h4 : Module.finrank K ℍ[K] ≤ 3 := by rwa [← finrank_top K ℍ[K], ← htop]
    rw [Quaternion.finrank_quaternion_eq_four] at h4
    omega
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : Fin 4, j (E t₂) ∉ S' := by
    by_contra hall
    apply hS'_ne_top
    rw [eq_top_iff, ← hspan_E, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact not_not.mp fun h ↦ hall ⟨t, h⟩
  refine ⟨t₁, t₂, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  have hc3 : c 3 = 0 := by
    by_contra hc30
    apply ht₂
    have heq : j (E t₂) = (-(c 3)⁻¹ * c 0) • j p₁ + (-(c 3)⁻¹ * c 1) • j p₂ +
        (-(c 3)⁻¹ * c 2) • j (E t₁) := by
      have hsub : c 3 • j (E t₂) = -(c 0 • j p₁ + c 1 • j p₂ + c 2 • j (E t₁)) :=
        eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hc)
      have hinv := congrArg ((c 3)⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ hc30, one_smul, smul_neg, smul_add, smul_add, smul_smul,
        smul_smul, smul_smul] at hinv
      simpa only [neg_add, neg_mul, neg_smul, add_assoc] using hinv
    rw [heq]
    dsimp only [S']
    rw [hS]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ ?_ ?_))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [hc3, zero_smul, add_zero] at hc
  have hc2 : c 2 = 0 := by
    by_contra hc20
    apply ht₁
    have hsub : c 2 • j (E t₁) = -(c 0 • j p₁ + c 1 • j p₂) :=
      eq_neg_of_add_eq_zero_right (by simpa using hc)
    have hinv := congrArg ((c 2)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ hc20, one_smul, smul_neg, smul_add, smul_smul,
      smul_smul] at hinv
    have heq : j (E t₁) = (-(c 2)⁻¹ * c 0) • j p₁ + (-(c 2)⁻¹ * c 1) • j p₂ := by
      simpa only [neg_add, neg_mul, neg_smul] using hinv
    rw [heq, hS]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  rw [hc2, zero_smul, add_zero] at hc
  have h01 := Fintype.linearIndependent_iff.mp hli_01 ![c 0, c 1]
    (by simpa [Fin.sum_univ_two] using hc)
  intro i
  fin_cases i
  · exact h01 0
  · exact h01 1
  · exact hc2
  · exact hc3

private lemma exists_det_mul_mem_span_two {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {P_D : Ideal ℍ[D]} {P_K : Ideal ℍ[K]}
    (hPK_def : ∀ x, x ∈ P_K ↔ ∃ (s : D) (p : ℍ[D]), s ≠ 0 ∧ p ∈ P_D ∧
      ((algebraMap D K s : K) : ℍ[K]) * x = Quaternion.mapRingHom (algebraMap D K) p)
    (hfin2 : Module.finrank K (P_K.restrictScalars K) = 2) :
    ∃ (d_B : D) (u₁ u₂ : ℍ[D]), d_B ≠ 0 ∧ u₁ ∈ P_D ∧ u₂ ∈ P_D ∧
      ∀ p ∈ P_D, ∃ c₁ c₂ : D, d_B • p = c₁ • u₁ + c₂ • u₂ := by
  let j : ℍ[D] →+* ℍ[K] := Quaternion.mapRingHom (algebraMap D K)
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  let bK := Module.finBasisOfFinrankEq K (P_K.restrictScalars K) hfin2
  obtain ⟨s₁, p₁, hs₁, hp₁, hx₁⟩ := (hPK_def (bK 0).val).mp (bK 0).property
  obtain ⟨s₂, p₂, hs₂, hp₂, hx₂⟩ := (hPK_def (bK 1).val).mp (bK 1).property
  have hb0 : j p₁ = (algebraMap D K s₁) • (bK 0 : ℍ[K]) := by
    rw [← hx₁, Algebra.smul_def, Quaternion.algebraMap_def]
  have hb1 : j p₂ = (algebraMap D K s₂) • (bK 1 : ℍ[K]) := by
    rw [← hx₂, Algebra.smul_def, Quaternion.algebraMap_def]
  have hs₁K : algebraMap D K s₁ ≠ 0 := fun h ↦ hs₁ (hinj (h.trans (map_zero _).symm))
  have hs₂K : algebraMap D K s₂ ≠ 0 := fun h ↦ hs₂ (hinj (h.trans (map_zero _).symm))
  let S : Submodule K ℍ[K] := Submodule.span K ({j p₁, j p₂} : Set ℍ[K])
  have hS_eq : S = P_K.restrictScalars K := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro y (rfl | rfl)
      · rw [hb0]; exact (P_K.restrictScalars K).smul_mem _ (bK 0).property
      · rw [hb1]; exact (P_K.restrictScalars K).smul_mem _ (bK 1).property
    · let c := bK.repr ⟨x, hx⟩
      have hsum := congrArg Subtype.val (bK.sum_repr ⟨x, hx⟩)
      change ∑ i : Fin 2, c i • (bK i : ℍ[K]) = x at hsum
      rw [Fin.sum_univ_two] at hsum
      rw [← hsum]
      refine Submodule.add_mem _ ?_ ?_
      · rw [show c 0 • (bK 0 : ℍ[K]) = (c 0 * (algebraMap D K s₁)⁻¹) • j p₁ by
          rw [hb0, smul_smul, mul_assoc, inv_mul_cancel₀ hs₁K, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · rw [show c 1 • (bK 1 : ℍ[K]) = (c 1 * (algebraMap D K s₂)⁻¹) • j p₂ by
          rw [hb1, smul_smul, mul_assoc, inv_mul_cancel₀ hs₂K, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hli_01 : LinearIndependent K ![j p₁, j p₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hb0, hb1,
      smul_smul] at hc
    have hlin := Fintype.linearIndependent_iff.mp bK.linearIndependent
      ![c 0 * algebraMap D K s₁, c 1 * algebraMap D K s₂]
      (Subtype.ext (by simpa [Fin.sum_univ_two] using hc))
    intro i
    fin_cases i
    · exact (mul_eq_zero.mp (hlin 0)).resolve_right hs₁K
    · exact (mul_eq_zero.mp (hlin 1)).resolve_right hs₂K
  let E : Fin 4 → ℍ[D] := ![1, Quaternion.basisI D, Quaternion.basisJ D, Quaternion.basisK D]
  obtain ⟨t₁, t₂, hli⟩ :=
    exists_linearIndependent_completion_quat (S := S) rfl (hS_eq ▸ hfin2) hli_01
  let v : Fin 4 → ℍ[D] := ![p₁, p₂, E t₁, E t₂]
  let qCoord : ℍ[D] → Fin 4 → D := fun q ↦ ![q.re, q.imI, q.imJ, q.imK]
  let B : Matrix (Fin 4) (Fin 4) D := Matrix.of fun l k ↦ qCoord (v l) k
  have hBdet : B.det ≠ 0 := by
    intro hdet0
    have hmap : (B.map (algebraMap D K)).det = 0 := by
      rw [← (algebraMap D K).mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
    obtain ⟨c, hc0, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hmap
    have hm : ∀ i : Fin 4, ∑ l : Fin 4, c l * algebraMap D K (qCoord (v l) i) = 0 := fun i ↦ by
      simpa [Matrix.vecMul, dotProduct, B] using congrFun hvec i
    have hsum : ∑ l : Fin 4, c l • j (v l) = 0 := by
      rw [Fin.sum_univ_four]
      ext
      · have h0 := hm 0
        rw [Fin.sum_univ_four] at h0
        simpa [qCoord, j, smul_eq_mul] using h0
      · have h1 := hm 1
        rw [Fin.sum_univ_four] at h1
        simpa [qCoord, j, smul_eq_mul] using h1
      · have h2 := hm 2
        rw [Fin.sum_univ_four] at h2
        simpa [qCoord, j, smul_eq_mul] using h2
      · have h3 := hm 3
        rw [Fin.sum_univ_four] at h3
        simpa [qCoord, j, smul_eq_mul] using h3
    exact hc0 (funext (Fintype.linearIndependent_iff.mp hli c hsum))
  have hadj := Matrix.adjugate_mul B
  refine ⟨B.det, p₁, p₂, hBdet, hp₁, hp₂, fun p hp ↦ ?_⟩
  let c : Fin 4 → D := fun l ↦ ∑ m : Fin 4, qCoord p m * B.adjugate m l
  have hdecomp : B.det • p = ∑ l : Fin 4, c l • v l := by
    have hstd : ∀ q : ℍ[D], q = ∑ k : Fin 4, qCoord q k • E k := fun q ↦ by
      rw [Fin.sum_univ_four]
      ext <;> simp [qCoord, E]
    calc
      B.det • p = ∑ m : Fin 4, qCoord p m • (B.det • E m) := by
        conv_lhs => rw [hstd p]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _
      _ = ∑ m : Fin 4, qCoord p m • ∑ k : Fin 4, (B.adjugate * B) m k • E k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hadj]
        congr 1
        rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm.symm])
          (fun hm ↦ absurd (Finset.mem_univ m) hm)]
        simp
      _ = ∑ l : Fin 4, c l • v l := by
        have hrow : ∀ m : Fin 4, ∑ k : Fin 4, (B.adjugate * B) m k • E k =
            ∑ l : Fin 4, B.adjugate m l • v l := fun m ↦ by
          have hmul : ∀ l : Fin 4, v l = ∑ k : Fin 4, B l k • E k := fun l ↦ hstd (v l)
          calc
            ∑ k : Fin 4, (B.adjugate * B) m k • E k
                = ∑ k : Fin 4, ∑ l : Fin 4, (B.adjugate m l * B l k) • E k :=
                  Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
            _ = ∑ l : Fin 4, ∑ k : Fin 4, (B.adjugate m l * B l k) • E k := Finset.sum_comm
            _ = ∑ l : Fin 4, B.adjugate m l • v l :=
                  Finset.sum_congr rfl fun l _ ↦ by
                    rw [hmul l, Finset.smul_sum]
                    exact Finset.sum_congr rfl fun k _ ↦ (smul_smul _ _ _).symm
        simp only [c, Finset.sum_smul, hrow, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ smul_smul _ _ _
  have hj_mem : j p ∈ S := by
    rw [hS_eq]
    exact (hPK_def (j p)).mpr ⟨1, p, one_ne_zero, hp, by simp [j]⟩
  obtain ⟨k₁, k₂, hk⟩ := Submodule.mem_span_pair.mp hj_mem
  have hj_eq : ∑ l : Fin 4, algebraMap D K (c l) • j (v l) =
      (algebraMap D K B.det * k₁) • j (v 0) + (algebraMap D K B.det * k₂) • j (v 1) +
        (0 : K) • j (v 2) + (0 : K) • j (v 3) := by
    have hsm : ∀ (a : D) (q : ℍ[D]), j (a • q) = algebraMap D K a • j q := fun a q ↦ by
      rw [Algebra.smul_def, map_mul, Quaternion.algebraMap_def,
        Quaternion.mapRingHom_apply_coe, Algebra.smul_def, Quaternion.algebraMap_def]
    have h1 : ∑ l : Fin 4, algebraMap D K (c l) • j (v l) = j (B.det • p) := by
      rw [hdecomp, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (hsm (c l) (v l)).symm
    rw [h1, hsm B.det p, ← hk, smul_add, smul_smul, smul_smul]
    simp only [zero_smul, add_zero]
    rfl
  let diff : Fin 4 → K :=
    ![algebraMap D K (c 0) - algebraMap D K B.det * k₁,
      algebraMap D K (c 1) - algebraMap D K B.det * k₂,
      algebraMap D K (c 2), algebraMap D K (c 3)]
  have hdiff : ∑ l : Fin 4, diff l • j (v l) = 0 := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at hj_eq
    simp only [diff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_smul]
    have hsub := congrArg (· - ((algebraMap D K B.det * k₁) • j (v 0) +
      (algebraMap D K B.det * k₂) • j (v 1) + (0 : K) • j (v 2) + (0 : K) • j (v 3))) hj_eq
    rw [sub_self] at hsub
    simp only [zero_smul, add_zero] at hsub
    convert hsub using 1
    abel
  have hzero := Fintype.linearIndependent_iff.mp hli diff hdiff
  have hc2 : c 2 = 0 := hinj (by simpa [diff] using hzero 2)
  have hc3 : c 3 = 0 := hinj (by simpa [diff] using hzero 3)
  refine ⟨c 0, c 1, ?_⟩
  rw [hdecomp, Fin.sum_univ_four, hc2, hc3, zero_smul, zero_smul, add_zero, add_zero]
  rfl

private lemma exists_proper_specialization_witness {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (h2K : (2 : K) ≠ 0) {P_D : Ideal ℍ[D]}
    {P_K : Ideal ℍ[K]}
    (hPK_def : ∀ x, x ∈ P_K ↔ ∃ (s : D) (p : ℍ[D]), s ≠ 0 ∧ p ∈ P_D ∧
      ((algebraMap D K s : K) : ℍ[K]) * x = Quaternion.mapRingHom (algebraMap D K) p)
    (hPK_ne_top : P_K ≠ ⊤)
    (hPK_comap : P_K.comap (Quaternion.mapRingHom (algebraMap D K)) = P_D)
    {d : D} (hd0 : d ≠ 0) :
    ∃ (w : D), w ≠ 0 ∧ (d ∣ w) ∧
      ∀ (π : D →+* ℂ), π w ≠ 0 → P_D.map (Quaternion.mapRingHom π) ≠ ⊤ := by
  let j : ℍ[D] →+* ℍ[K] := Quaternion.mapRingHom (algebraMap D K)
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have hj_inj : Function.Injective j := Quaternion.mapRingHom_injective hinj
  by_cases hPK_bot : P_K = ⊥
  · refine ⟨d, hd0, dvd_rfl, fun π _ ↦ ?_⟩
    have hPD_bot : P_D = ⊥ := by
      rw [← hPK_comap, hPK_bot]
      ext q
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun hq ↦ hj_inj (hq.trans (map_zero j).symm), fun hq ↦ hq ▸ map_zero j⟩
    rw [hPD_bot, Ideal.map_bot]
    exact bot_ne_top
  · have hPK_fin2 : Module.finrank K (P_K.restrictScalars K) = 2 :=
      Quaternion.finrank_leftIdeal_eq_two_of_ne_bot h2K hPK_bot hPK_ne_top
    obtain ⟨dB, u₁, u₂, hdB, hu₁, hu₂, hspan_D⟩ :=
      exists_det_mul_mem_span_two hPK_def hPK_fin2
    have hPD_norm : ∀ p ∈ P_D, p.normSq = 0 := fun p hp ↦ by
      apply hinj
      rw [map_zero, ← Quaternion.normSq_mapRingHom (algebraMap D K)]
      have hpK : j p ∈ P_K := (hPK_def (j p)).mpr ⟨1, p, one_ne_zero, hp, by simp [j]⟩
      by_contra hnorm
      obtain ⟨u, hu⟩ := Quaternion.isUnit_iff_normSq_ne_zero.mpr hnorm
      have hu' : ((u⁻¹ : ℍ[K]ˣ) : ℍ[K]) * j p = 1 := by rw [← hu, Units.inv_mul]
      have h1 : (1 : ℍ[K]) ∈ P_K := hu' ▸ P_K.mul_mem_left ((u⁻¹ : ℍ[K]ˣ) : ℍ[K]) hpK
      exact hPK_ne_top ((Ideal.eq_top_iff_one P_K).mpr h1)
    refine ⟨dB * d, mul_ne_zero hdB hd0, dvd_mul_left d dB, fun π hπ ↦ ?_⟩
    rw [map_mul] at hπ
    have hπdB : π dB ≠ 0 := left_ne_zero_of_mul hπ
    let πH := Quaternion.mapRingHom π
    let W : Submodule ℂ ℍ[ℂ] := Submodule.span ℂ ({πH u₁, πH u₂} : Set ℍ[ℂ])
    have hin_W : ∀ q ∈ P_D, πH q ∈ W := fun q hq ↦ by
      obtain ⟨c₁, c₂, hqc⟩ := hspan_D q hq
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Quaternion.algebraMap_def] at hqc
      have heq := congrArg πH hqc
      simp only [map_add, map_mul, πH, Quaternion.mapRingHom_apply_coe] at heq
      rw [← Quaternion.algebraMap_def, ← Algebra.smul_def, ← Algebra.smul_def,
        ← Algebra.smul_def] at heq
      have hinv := congrArg ((π dB)⁻¹ • ·) heq
      rw [smul_smul, inv_mul_cancel₀ hπdB, one_smul, smul_add, smul_smul, smul_smul] at hinv
      rw [hinv]
      exact W.add_mem (W.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (W.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hmap_le : (P_D.map πH).restrictScalars ℂ ≤ W := by
      intro z hz
      change z ∈ Submodule.span ℍ[ℂ] (πH '' (P_D : Set ℍ[D])) at hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨p, hp, rfl⟩
        exact hin_W p hp
      | zero => exact W.zero_mem
      | add a b _ _ ha hb => exact W.add_mem ha hb
      | smul r y _ hy =>
        rw [smul_eq_mul]
        have hb1_1 : (1 : ℍ[ℂ]) * πH u₁ ∈ W := by
          rw [one_mul]; exact Submodule.subset_span (Set.mem_insert _ _)
        have hb1_2 : (1 : ℍ[ℂ]) * πH u₂ ∈ W := by
          rw [one_mul]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        have hbi_1 : Quaternion.basisI ℂ * πH u₁ ∈ W := by
          simpa [πH] using hin_W _ (P_D.mul_mem_left (Quaternion.basisI D) hu₁)
        have hbi_2 : Quaternion.basisI ℂ * πH u₂ ∈ W := by
          simpa [πH] using hin_W _ (P_D.mul_mem_left (Quaternion.basisI D) hu₂)
        have hbj_1 : Quaternion.basisJ ℂ * πH u₁ ∈ W := by
          simpa [πH] using hin_W _ (P_D.mul_mem_left (Quaternion.basisJ D) hu₁)
        have hbj_2 : Quaternion.basisJ ℂ * πH u₂ ∈ W := by
          simpa [πH] using hin_W _ (P_D.mul_mem_left (Quaternion.basisJ D) hu₂)
        have hbk_1 : Quaternion.basisK ℂ * πH u₁ ∈ W := by
          simpa [πH] using hin_W _ (P_D.mul_mem_left (Quaternion.basisK D) hu₁)
        have hbk_2 : Quaternion.basisK ℂ * πH u₂ ∈ W := by
          simpa [πH] using hin_W _ (P_D.mul_mem_left (Quaternion.basisK D) hu₂)
        have hr : r = r.re • (1 : ℍ[ℂ]) + r.imI • Quaternion.basisI ℂ +
            r.imJ • Quaternion.basisJ ℂ + r.imK • Quaternion.basisK ℂ := by ext <;> simp
        obtain ⟨a₁, a₂, rfl⟩ := Submodule.mem_span_pair.mp hy
        have h12 : ∀ b : ℍ[ℂ], b * πH u₁ ∈ W → b * πH u₂ ∈ W →
            b * (a₁ • πH u₁ + a₂ • πH u₂) ∈ W := fun b hb₁ hb₂ ↦ by
          rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
          exact W.add_mem (W.smul_mem _ hb₁) (W.smul_mem _ hb₂)
        rw [hr]
        simp only [add_mul, Algebra.smul_mul_assoc]
        refine W.add_mem (W.add_mem (W.add_mem ?_ ?_) ?_) ?_
        · exact W.smul_mem _ (h12 _ hb1_1 hb1_2)
        · exact W.smul_mem _ (h12 _ hbi_1 hbi_2)
        · exact W.smul_mem _ (h12 _ hbj_1 hbj_2)
        · exact W.smul_mem _ (h12 _ hbk_1 hbk_2)
    have hn1 : (πH u₁).normSq = 0 := by
      rw [Quaternion.normSq_mapRingHom, hPD_norm u₁ hu₁, map_zero]
    have hn2 : (πH u₂).normSq = 0 := by
      rw [Quaternion.normSq_mapRingHom, hPD_norm u₂ hu₂, map_zero]
    have hn12 : (πH u₁ + πH u₂).normSq = 0 := by
      rw [← map_add, Quaternion.normSq_mapRingHom, hPD_norm _ (P_D.add_mem hu₁ hu₂), map_zero]
    have hnormW : ∀ z ∈ W, z.normSq = 0 := fun z hz ↦ by
      obtain ⟨a₁, a₂, rfl⟩ := Submodule.mem_span_pair.mp hz
      exact Quaternion.normSq_smul_add_smul_eq_zero_of_add two_ne_zero hn1 hn2 hn12 a₁ a₂
    rw [Ideal.ne_top_iff_one]
    intro h1
    have h1W := hnormW 1 (hmap_le h1)
    rw [map_one] at h1W
    exact one_ne_zero h1W

private theorem strong_nullstellensatz_aux {σ : Type*} [Finite σ]
    {I P : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))} (hIP : I ≤ P) (hP : P.IsCompletelyPrimeLeft)
    {F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)} (hFP : F ∉ P) :
    ∃ p ∈ commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))), commEval p F ≠ 0 := by
  classical
  let C := MvPolynomial σ ℝ
  let ι : C →ₐ[ℝ] AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ) := centralPolyAlgHom σ
  let 𝔭 : Ideal C := P.comap ι.toRingHom
  have h𝔭_prime : 𝔭.IsPrime :=
    Ideal.isPrime_comap_of_isCompletelyPrimeLeft ι.toRingHom centralPolyAlgHom_mem_center hP
  let D := C ⧸ 𝔭
  have _ : IsDomain D := Ideal.Quotient.isDomain 𝔭
  let K := FractionRing D
  let φD := evalQuaternion (Ideal.Quotient.mkₐ ℝ 𝔭)
  have hφD_surj : Function.Surjective φD :=
    evalQuaternion_surjective Ideal.Quotient.mk_surjective
  have hker_φD : RingHom.ker φD.toRingHom ≤ P := by
    refine ker_evalQuaternion_le_of_comap P (Ideal.Quotient.mkₐ ℝ 𝔭) fun c hc ↦ ?_
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.Quotient.mkₐ_eq_mk] at hc
    exact Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem (I := 𝔭)).mp hc)
  let P_D : Ideal ℍ[D] := P.map φD.toRingHom
  have hP_D_comap : P_D.comap φD.toRingHom = P := by
    ext x
    dsimp only [P_D]
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective φD.toRingHom hφD_surj]
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hyP, hyx⟩
    have hsub : x - y ∈ P := hker_φD (by rw [RingHom.mem_ker, map_sub, hyx, sub_self])
    simpa using P.add_mem hsub hyP
  have hP_D_cp : P_D.IsCompletelyPrimeLeft :=
    (Ideal.comap_isCompletelyPrimeLeft_iff_of_surjective φD.toRingHom hφD_surj).mp
      (hP_D_comap ▸ hP)
  have hF_PD : φD F ∉ P_D := fun hmem ↦ hFP (hP_D_comap ▸ Ideal.mem_comap.mpr hmem)
  have hcoe_PD : ∀ s : D, (s : ℍ[D]) ∈ P_D → s = 0 := fun s hs ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hmem : φD (ι c) ∈ P_D := by
      dsimp only [φD, ι]
      rw [evalQuaternion_centralPolyAlgHom, Ideal.Quotient.mkₐ_eq_mk]
      exact hs
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (show ι c ∈ P from hP_D_comap ▸ Ideal.mem_comap.mpr hmem)
  let j : ℍ[D] →+* ℍ[K] := Quaternion.mapRingHom (algebraMap D K)
  have hj_inj : Function.Injective j :=
    Quaternion.mapRingHom_injective (IsFractionRing.injective D K)
  let P_K : Ideal ℍ[K] := localizedLeftIdeal P_D
  have hPK_def : ∀ x : ℍ[K], x ∈ P_K ↔ ∃ (s : D) (p : ℍ[D]), s ≠ 0 ∧ p ∈ P_D ∧
      ((algebraMap D K s : K) : ℍ[K]) * x = j p := fun _ ↦ Iff.rfl
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℝ K) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hPK_ne_top, hPK_comap, _, hPK_max⟩ := localizedLeftIdeal_isMaximal h2K hP_D_cp hcoe_PD
  have hjF_not : j (φD F) ∉ P_K := fun h ↦ hF_PD (hPK_comap ▸ Ideal.mem_comap.mpr h)
  have h1_sup : (1 : ℍ[K]) ∈ P_K ⊔ Ideal.span {j (φD F)} :=
    (Ideal.isMaximal_iff.mp hPK_max).2 (P_K ⊔ Ideal.span {j (φD F)}) (j (φD F))
      le_sup_left hjF_not (Submodule.mem_sup_right (Ideal.subset_span rfl))
  obtain ⟨x, hxPK, y, hy, hxy⟩ := Submodule.mem_sup.mp h1_sup
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨s₁, p₀, hs₁, hp₀, hx_eq⟩ := (hPK_def x).mp hxPK
  obtain ⟨s₂, g₀, hs₂, hg₀⟩ := clear_denom_quaternion (D := D) g
  change j g₀ = ((algebraMap D K s₂ : K) : ℍ[K]) * g at hg₀
  let d : D := s₁ * s₂
  have hd0 : d ≠ 0 := mul_ne_zero hs₁ hs₂
  let p₁ : ℍ[D] := (s₂ : ℍ[D]) * p₀
  let h₀ : ℍ[D] := (s₁ : ℍ[D]) * g₀
  have hp₁ : p₁ ∈ P_D := P_D.mul_mem_left _ hp₀
  have hrel : (d : ℍ[D]) = p₁ + h₀ * φD F := by
    apply hj_inj
    have hK_p₁ : j p₁ = ((algebraMap D K s₂ : K) : ℍ[K]) * j p₀ := by
      dsimp only [p₁]
      rw [map_mul, Quaternion.mapRingHom_apply_coe]
    have hK_h₀ : j h₀ = ((algebraMap D K s₁ : K) : ℍ[K]) * j g₀ := by
      dsimp only [h₀]
      rw [map_mul, Quaternion.mapRingHom_apply_coe]
    have ha₁a₂ : ((algebraMap D K s₁ : K) : ℍ[K]) * ((algebraMap D K s₂ : K) : ℍ[K]) =
        ((algebraMap D K s₂ : K) : ℍ[K]) * ((algebraMap D K s₁ : K) : ℍ[K]) := by
      rw [← Quaternion.coe_mul, mul_comm, Quaternion.coe_mul]
    calc
      j (d : ℍ[D]) = ((algebraMap D K d : K) : ℍ[K]) := Quaternion.mapRingHom_apply_coe _ d
      _ = ((algebraMap D K s₁ : K) : ℍ[K]) * ((algebraMap D K s₂ : K) : ℍ[K]) *
            (x + g * j (φD F)) := by
            rw [map_mul, Quaternion.coe_mul, hxy, mul_one]
      _ = ((algebraMap D K s₂ : K) : ℍ[K]) * (((algebraMap D K s₁ : K) : ℍ[K]) * x) +
            (((algebraMap D K s₁ : K) : ℍ[K]) *
              (((algebraMap D K s₂ : K) : ℍ[K]) * g)) * j (φD F) := by
            rw [mul_add]
            congr 1
            · rw [ha₁a₂, mul_assoc]
            · simp only [mul_assoc]
      _ = j p₁ + j h₀ * j (φD F) := by rw [hx_eq, ← hg₀, ← hK_p₁, ← hK_h₀]
      _ = j (p₁ + h₀ * φD F) := by rw [map_add, map_mul j h₀ (φD F)]
  obtain ⟨w, hw0, hd_dvd, hproper⟩ :=
    exists_proper_specialization_witness h2K hPK_def hPK_ne_top hPK_comap hd0
  have _ : IsJacobsonRing C := MvPolynomial.isJacobsonRing
  have _ : IsJacobsonRing D := isJacobsonRing_quotient
  have hbot_prime : (⊥ : Ideal D).IsPrime := ⟨bot_ne_top, fun h ↦ mul_eq_zero.mp h⟩
  obtain ⟨ℳ, hℳmax, hbot_eq⟩ :=
    (isJacobsonRing_iff_sInf_maximal (R := D)).mp inferInstance hbot_prime
  have hw_not_bot : w ∉ (⊥ : Ideal D) := by simpa using hw0
  rw [hbot_eq, Ideal.mem_sInf] at hw_not_bot
  push Not at hw_not_bot
  obtain ⟨𝔪D, h𝔪D_mem, hw_not_𝔪D⟩ := hw_not_bot
  have h𝔪D_max : 𝔪D.IsMaximal :=
    (hℳmax 𝔪D h𝔪D_mem).resolve_right fun htop ↦ hw_not_𝔪D (htop ▸ Submodule.mem_top)
  let L := D ⧸ 𝔪D
  let _ : Field L := Ideal.Quotient.field 𝔪D
  have _ : Algebra.FiniteType ℝ C := inferInstance
  have _ : Algebra.FiniteType ℝ D :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℝ 𝔭) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType ℝ L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℝ 𝔪D) Ideal.Quotient.mk_surjective
  have hfinL : FiniteDimensional ℝ L := finite_of_finite_type_of_isJacobsonRing ℝ L
  have _ : Algebra.IsAlgebraic ℝ L := Algebra.IsAlgebraic.of_finite ℝ L
  let σL : L →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let π : D →ₐ[ℝ] ℂ := σL.comp (Ideal.Quotient.mkₐ ℝ 𝔪D)
  have hπw : π w ≠ 0 := by
    change σL (Ideal.Quotient.mk 𝔪D w) ≠ 0
    exact (map_ne_zero σL).mpr ((Ideal.Quotient.eq_zero_iff_mem).not.mpr hw_not_𝔪D)
  have hπd : π d ≠ 0 := by
    obtain ⟨q, rfl⟩ := hd_dvd
    intro h0
    apply hπw
    rw [map_mul, h0, zero_mul]
  let πH : ℍ[D] →+* ℍ[ℂ] := Quaternion.mapRingHom π.toRingHom
  let Mℂ : Ideal ℍ[ℂ] := P_D.map πH
  have hMℂ : Mℂ ≠ ⊤ := hproper π.toRingHom hπw
  have hF_Mℂ : πH (φD F) ∉ Mℂ := fun hmem ↦ by
    have hrel' := congrArg πH hrel
    rw [map_add, map_mul πH h₀ (φD F), show πH (d : ℍ[D]) = ((π d : ℂ) : ℍ[ℂ]) from
      Quaternion.mapRingHom_apply_coe _ d] at hrel'
    have hd_mem : ((π d : ℂ) : ℍ[ℂ]) ∈ Mℂ :=
      hrel' ▸ Mℂ.add_mem (Ideal.mem_map_of_mem _ hp₁) (Mℂ.mul_mem_left _ hmem)
    have h1 : (1 : ℍ[ℂ]) ∈ Mℂ := by
      rw [show (1 : ℍ[ℂ]) = (((π d)⁻¹ : ℂ) : ℍ[ℂ]) * ((π d : ℂ) : ℍ[ℂ]) by
        rw [← Quaternion.coe_mul, inv_mul_cancel₀ hπd, Quaternion.coe_one]]
      exact Mℂ.mul_mem_left _ hd_mem
    exact hMℂ ((Ideal.eq_top_iff_one Mℂ).mpr h1)
  let z : σ → ℂ := fun s ↦ π (Ideal.Quotient.mk 𝔭 (MvPolynomial.X s))
  have hcomp : ∀ G : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ),
      evalToComplexMatrix z G = Quaternion.complexQuaternionEquivMatrix (πH (φD G)) := by
    intro G
    have hπ_comp : π.comp (Ideal.Quotient.mkₐ ℝ 𝔭) = MvPolynomial.aeval z :=
      MvPolynomial.algHom_ext fun s ↦ (MvPolynomial.aeval_X z s).symm
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single m q =>
      rw [evalToComplexMatrix_single, evalQuaternion_single, map_mul, map_mul,
        Quaternion.mapRingHom_apply_coe]
      have hscal : π (Ideal.Quotient.mkₐ ℝ 𝔭 (MvPolynomial.monomial m 1)) =
          ∏ s ∈ m.support, z s ^ m s := by
        have h1 : (π.comp (Ideal.Quotient.mkₐ ℝ 𝔭)) (MvPolynomial.monomial m 1) =
            MvPolynomial.aeval (R := ℝ) z (MvPolynomial.monomial m 1) :=
          DFunLike.congr_fun hπ_comp (MvPolynomial.monomial m 1)
        simpa only [AlgHom.comp_apply, MvPolynomial.aeval_monomial, map_one, one_mul,
          Finsupp.prod] using h1
      have hquat : πH (Quaternion.mapRingHom (algebraMap ℝ D) q) = Quaternion.toComplex q := by
        rw [Quaternion.toComplex_def]
        ext <;> simp [πH]
      have h1 : ((π (Ideal.Quotient.mkₐ ℝ 𝔭 (MvPolynomial.monomial m 1)) : ℂ) : ℍ[ℂ]) *
          πH (Quaternion.mapRingHom (algebraMap ℝ D) q) =
          (∏ s ∈ m.support, z s ^ m s) • Quaternion.toComplex q := by
        rw [hscal, hquat]
        ext <;> simp [zero_mul, sub_zero, add_zero]
      rw [← map_mul Quaternion.complexQuaternionEquivMatrix]
      change (∏ s ∈ m.support, z s ^ m s) • Quaternion.toComplexMatrix q =
        Quaternion.complexQuaternionEquivMatrix
          (((π (Ideal.Quotient.mkₐ ℝ 𝔭 (MvPolynomial.monomial m 1)) : ℂ) : ℍ[ℂ]) *
            πH (Quaternion.mapRingHom (algebraMap ℝ D) q))
      rw [h1, map_smul, Quaternion.complexQuaternionEquivMatrix_toComplex]
  let N : Ideal (Matrix (Fin 2) (Fin 2) ℂ) :=
    Mℂ.map Quaternion.complexQuaternionEquivMatrix.toRingHom
  have hN : N ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    intro h1
    obtain ⟨y, hy, hy1⟩ := (Ideal.mem_map_iff_of_surjective _
      Quaternion.complexQuaternionEquivMatrix.surjective).mp h1
    rw [← map_one Quaternion.complexQuaternionEquivMatrix.toRingHom] at hy1
    exact hMℂ ((Ideal.eq_top_iff_one Mℂ).mpr
      ((Quaternion.complexQuaternionEquivMatrix.injective hy1) ▸ hy))
  have hB₀ : evalToComplexMatrix z F ∉ N := by
    rw [hcomp F]
    intro hmem
    obtain ⟨y, hy, hyF⟩ := (Ideal.mem_map_iff_of_surjective _
      Quaternion.complexQuaternionEquivMatrix.surjective).mp hmem
    exact hF_Mℂ ((Quaternion.complexQuaternionEquivMatrix.injective hyF) ▸ hy)
  obtain ⟨v, hv, hkill, hBv⟩ := Matrix.exists_mulVec_eq_zero_and_ne_zero_of_ne_top hN hB₀
  obtain ⟨p, hp_comm, hp_iff⟩ := exists_commPointSet_commEval_eq_zero_iff_mulVec_eq_zero z hv
  refine ⟨p, ⟨hp_comm, fun G hGI ↦ (hp_iff G).mpr (hkill _ ?_)⟩, (hp_iff F).not.mpr hBv⟩
  rw [hcomp G]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hIP hGI)))

/-- **Alon--Paran strong quaternionic Nullstellensatz.** For any finite index type `σ` and any left
ideal `I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))`, the left radical `I.leftRadical` coincides with
the commuting vanishing left ideal `commVanishingIdeal (commZeroLocus ℍ[ℝ] I)`. -/
theorem leftRadical_eq_commVanishingIdeal {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) :
    I.leftRadical = commVanishingIdeal (commZeroLocus ℍ[ℝ] (I : Set _)) := by
  refine le_antisymm ?_ ?_
  · intro F hF p hpI hp_comm
    have hIp : I ≤ commVanishingIdeal ({p} : Set (σ → ℍ[ℝ])) :=
      (subset_commZeroLocus_iff_le_commVanishingIdeal
        (Set.singleton_subset_iff.mpr hp_comm)).mp (Set.singleton_subset_iff.mpr hpI)
    exact Ideal.mem_leftRadical_iff.mp hF (commVanishingIdeal {p}) hIp
      (isMaximal_commVanishingIdeal_singleton_quaternion hp_comm).isCompletelyPrimeLeft p
      (Set.mem_singleton p) hp_comm
  · intro F hF
    rw [Ideal.mem_leftRadical_iff]
    intro P hIP hP
    by_contra hFP
    obtain ⟨p, hpI, hpF⟩ := strong_nullstellensatz_aux hIP hP hFP
    exact hpF (hF p hpI hpI.1)

/-- Symmetric form of the Alon--Paran strong quaternionic Nullstellensatz:
`commVanishingIdeal (commZeroLocus ℍ[ℝ] I) = I.leftRadical`. -/
theorem commVanishingIdeal_commZeroLocus_eq_leftRadical {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) :
    commVanishingIdeal (commZeroLocus ℍ[ℝ] (I : Set _)) = I.leftRadical :=
  (leftRadical_eq_commVanishingIdeal I).symm

end StrongNullstellensatz

end AddMonoidAlgebra
