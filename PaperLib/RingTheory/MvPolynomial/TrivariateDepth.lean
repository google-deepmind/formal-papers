/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Depth.Grade
public import PaperLib.RingTheory.MvPolynomial.MonomialPrime

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Trivariate Depth and Bivariate-Section Criterion for Monomial Ideals

Building on `PaperLib.RingTheory.Depth.Grade` and
`PaperLib.RingTheory.MvPolynomial.MonomialPrime`, this module develops the depth theory of
monomial ideals in `MvPolynomial (Fin 3) K` over a field `K`:

1. **Grade-zero and non-principal trivariate depth bounds**:
   for any ideal `I ⊂ K[X_i : i ∈ σ]` (`[Finite σ]`), `depth_𝔪(R ⧸ I) = 0 ↔ 𝔪 ∈ Ass(R ⧸ I)`
   (`MvPolynomial.depth_idealOfVars_quotient_eq_zero_iff`); when `σ = Fin 3` and `I` is a
   non-principal monomial ideal, `depth_𝔪(R ⧸ I) ≤ 1`
   (`MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_le_one_of_not_isPrincipal`), so
   `depth_𝔪(R ⧸ I ^ t) = 0 ↔ 𝔪 ∈ Ass(R ⧸ I ^ t)` and
   `depth_𝔪(R ⧸ I ^ t) = 1 ↔ 𝔪 ∉ Ass(R ⧸ I ^ t)` for all `t ≥ 1`
   (`MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_pow_of_not_isPrincipal`,
   `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_pow_eq_one_iff`).
2. **Bivariate-section depth-one characterization**:
   an `x`-degree-stratified ideal `I = (x ^ a) + ∑_{j=0}^p x ^ i_j J_j` with `J_j ⊂ K[y, z]` has
   `depth_𝔪(R ⧸ I) = 1` iff every `J_j = (u_j)` is principal with `u_p ∣ ⋯ ∣ u_0` strictly
   (`MvPolynomial.depth_idealOfVars_quotient_eq_one_iff_of_fin_three_decomposition`).
3. **Explicit trivariate depth examples**:
   the `ℚ[x, y, z]` ideals `(x ^ 2, x * y, x * z)` (depth `0`) and `(x ^ 2, y * z)` (depth `1`).

## Main definitions

* `MvPolynomial.trivariateEmbeddedWitness`: the ideal `(x ^ 2, x * y, x * z)` in `ℚ[x, y, z]`.
* `MvPolynomial.trivariateUnmixedWitness`: the ideal `(x ^ 2, y * z)` in `ℚ[x, y, z]`.

## Main results

* `MvPolynomial.depth_idealOfVars_quotient_eq_zero_iff`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_le_one_of_not_isPrincipal`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_eq_one_iff_of_not_isPrincipal`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_pow_eq_one_iff`,
  `MvPolynomial.IsMonomialIdeal.depth_idealOfVars_quotient_pow_of_not_isPrincipal`:
  grade-zero characterization, trivariate depth `≤ 1` upper bound, and `{0, 1}` power-depth
  dichotomy for non-principal monomial ideals.
* `MvPolynomial.depth_idealOfVars_quotient_eq_one_iff_of_fin_three_decomposition`:
  bivariate-section characterization of `depth_𝔪(K[x, y, z] ⧸ I) = 1`.
* `MvPolynomial.trivariateEmbeddedWitness_def`, `MvPolynomial.trivariateUnmixedWitness_def`,
  `MvPolynomial.depth_trivariateEmbeddedWitness`, `MvPolynomial.depth_trivariateUnmixedWitness`:
  definitional unfoldings and depth evaluations (`0` and `1`) for the two explicit examples.

## References

* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics, vol. 260, Springer,
  2011, `doi:10.1007/978-0-85729-106-6`.
* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511608681`.
* Mircea Cimpoeas, Mehrdad Nasernejad, Ayesha Asloob Qureshi, *On the Fluctuations of Associated
  Primes and Depths of Powers of Monomial Ideals*, arXiv:2610.27916 (2026) (source licensed
  under CC BY 4.0).

## Tags

multivariate polynomial, monomial ideal, depth, grade, associated primes
-/

public section

namespace MvPolynomial

/-! ### 1. Trivariate depth bounds and power dichotomies -/

section TrivariateDepth

private lemma ringKrullDim_quotient_coordVarIdeal_le {σ K : Type*} [Field K] [Finite σ]
    (S : Finset σ) :
    ringKrullDim (MvPolynomial σ K ⧸ coordVarIdeal K (S : Set σ)) ≤
      (Nat.card {i : σ // i ∉ S} : WithBot ℕ∞) := by
  classical
  let τ := {i : σ // i ∉ S}
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
    aeval fun i : σ ↦ if hi : i ∈ S then 0 else X ⟨i, hi⟩
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    refine MvPolynomial.induction_on (motive := fun q ↦ q ∈ Set.range φ) q
      (fun c ↦ ⟨C c, by simp⟩) (fun p q ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]⟩)
      (fun p i ⟨a, ha⟩ ↦ ⟨a * X i.val, by simp [φ, ha, i.property]⟩)
  have hφ_ker : RingHom.ker φ.toRingHom = coordVarIdeal K (S : Set σ) := by
    refine le_antisymm ?_ (by
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨i, hiS, rfl⟩
      have hiS' : i ∈ S := Finset.mem_coe.mp hiS
      simp [RingHom.mem_ker, φ, hiS'])
    intro f hf
    let g : MvPolynomial σ K := rename (Subtype.val : τ → σ) (φ f)
    have hfg : f - g ∈ coordVarIdeal K (S : Set σ) := by
      have hdiff : ∀ p : MvPolynomial σ K,
          p - rename (Subtype.val : τ → σ) (φ p) ∈ coordVarIdeal K (S : Set σ) := fun p ↦ by
        refine MvPolynomial.induction_on
          (motive := fun p ↦ p - rename (Subtype.val : τ → σ) (φ p) ∈ coordVarIdeal K (S : Set σ))
          p (fun c ↦ by simp) (fun p q hp hq ↦ by
            convert Ideal.add_mem _ hp hq using 1; simp only [map_add]; ring)
          (fun p i hp ↦ by
            by_cases hi : i ∈ S
            · have hsub : p * X i - rename (Subtype.val : τ → σ) (φ (p * X i)) = p * X i := by
                simp [φ, hi]
              rw [hsub]
              have hXi : (X i : MvPolynomial σ K) ∈ coordVarIdeal K (S : Set σ) := by
                rw [coordVarIdeal_def]
                exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
              exact Ideal.mul_mem_left _ p hXi
            · have hsub : p * X i - rename (Subtype.val : τ → σ) (φ (p * X i)) =
                  (p - rename (Subtype.val : τ → σ) (φ p)) * X i := by
                simp only [map_mul, φ, aeval_X, dite_eq_right hi, rename_X]
                ring
              rw [hsub]
              exact Ideal.mul_mem_right _ _ hp)
      exact hdiff f
    have hφ0 : φ f = 0 := RingHom.mem_ker.mp hf
    simpa [g, hφ0] using hfg
  let e : (MvPolynomial σ K ⧸ coordVarIdeal K (S : Set σ)) ≃+* MvPolynomial τ K :=
    (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]

private lemma ringKrullDim_localization_quotient_le {R : Type*} [CommRing R] (𝔪 P : Ideal R)
    [𝔪.IsPrime] :
    ringKrullDim (Localization.AtPrime 𝔪 ⧸ P.map (algebraMap R (Localization.AtPrime 𝔪))) ≤
      ringKrullDim (R ⧸ P) := by
  let Rm := Localization.AtPrime 𝔪
  let f : R →+* Rm := algebraMap R Rm
  let q := P.map f
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  refine Order.krullDim_le_of_strictMono
    (fun Q ↦ ⟨⟨Q.val.asIdeal.comap f, Ideal.comap_isPrime Q.val.asIdeal f⟩, ?_⟩) ?_
  · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    exact Ideal.map_le_iff_le_comap.mp
      (SetLike.coe_subset_coe.mp ((PrimeSpectrum.mem_zeroLocus Q.val (q : Set Rm)).mp Q.property))
  · intro Q₁ Q₂ hQ
    change Q₁.val.asIdeal < Q₂.val.asIdeal at hQ
    change Q₁.val.asIdeal.comap f < Q₂.val.asIdeal.comap f
    refine lt_of_le_of_ne (Ideal.comap_mono hQ.le) fun heq ↦ hQ.ne ?_
    have hmap := congrArg (Ideal.map f) heq
    change (Q₁.val.asIdeal.under R).map f = (Q₂.val.asIdeal.under R).map f at hmap
    rwa [IsLocalization.map_under 𝔪.primeCompl Rm, IsLocalization.map_under 𝔪.primeCompl Rm] at hmap

private lemma mem_associatedPrimes_localization_map {R : Type*} [CommRing R] (𝔪 P : Ideal R)
    [𝔪.IsPrime] {J : Ideal R}
    (hcomap : (P.map (algebraMap R (Localization.AtPrime 𝔪))).comap
      (algebraMap R (Localization.AtPrime 𝔪)) = P)
    (hP : P ∈ associatedPrimes R (R ⧸ J)) :
    P.map (algebraMap R (Localization.AtPrime 𝔪)) ∈
      associatedPrimes (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl (R ⧸ J)) :=
  Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
    𝔪.primeCompl (LocalizedModule.mkLinearMap 𝔪.primeCompl (R ⧸ J)) _ (by rwa [hcomap])

private lemma le_of_monomial_one_mem_span_singleton {σ K : Type*} [Field K]
    {α δ : σ →₀ ℕ} (hmem : monomial α (1 : K) ∈ Ideal.span {monomial δ (1 : K)}) :
    δ ≤ α := by
  classical
  rw [← Set.image_singleton (f := fun m : σ →₀ ℕ ↦ monomial m (1 : K)),
    mem_ideal_span_monomial_image] at hmem
  obtain ⟨s, hs, hle⟩ := hmem α (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
  exact Set.mem_singleton_iff.mp hs ▸ hle

/-- **Grade zero vs. associated maximal ideal over `MvPolynomial σ K`.** Over a field `K` and
finite variable set `σ`, `idealOfVars σ K` has grade `0` on `MvPolynomial σ K ⧸ I` iff
`idealOfVars σ K ∈ Ass(MvPolynomial σ K ⧸ I)`. -/
theorem depth_idealOfVars_quotient_eq_zero_iff {σ K : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    Ideal.depth (idealOfVars σ K) (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I)) = 0 ↔
      idealOfVars σ K ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) := by
  have hmax : (idealOfVars σ K).IsMaximal := isMaximal_idealOfVars σ K
  rw [Ideal.depth_eq_zero_iff_exists_associatedPrimes]
  constructor
  · rintro ⟨p, hp, hmp⟩
    rwa [hmax.eq_of_le (AssociatedPrimes.mem_iff.mp hp).isPrime.ne_top hmp]
  · intro h
    exact ⟨idealOfVars σ K, h, le_rfl⟩

/-- **Trivariate depth upper bound for non-principal monomial ideals.** Over a field `K`, every
non-principal monomial ideal `I` in `MvPolynomial (Fin 3) K` satisfies
`Ideal.depth (idealOfVars (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I) ≤ 1`. -/
theorem IsMonomialIdeal.depth_idealOfVars_quotient_le_one_of_not_isPrincipal {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin 3) K)} (hI : IsMonomialIdeal I) (hnp : ¬ I.IsPrincipal) :
    Ideal.depth (idealOfVars (Fin 3) K)
      (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I)) ≤ 1 := by
  classical
  let R := MvPolynomial (Fin 3) K
  let 𝔪 := idealOfVars (Fin 3) K
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ hnp (hbot ▸ bot_isPrincipal)
  -- Step 1: Factor out the coordinatewise GCD exponent `g` and form `J' = (I : x^g)`.
  let G := minimalMonomialFinset I
  have hG_ne : G.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hI_ne_bot
    rw [hI.eq_span_minimalMonomialFinset]
    change Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' (G : Set (Fin 3 →₀ ℕ))) = ⊥
    rw [h0, Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  let g : Fin 3 →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i ↦ G.inf' hG_ne (fun α ↦ α i)) fun _ _ ↦ Finset.mem_univ _
  have hg_apply (i : Fin 3) : g i = G.inf' hG_ne (fun α ↦ α i) := rfl
  have hg_le : ∀ α ∈ G, g ≤ α := fun α hα i ↦ by
    rw [hg_apply]
    exact Finset.inf'_le (fun β ↦ β i) hα
  have hg_attained : ∀ i : Fin 3, ∃ α ∈ G, α i = g i := fun i ↦ by
    obtain ⟨α, hα, hmin⟩ := G.exists_min_image (fun β ↦ β i) hG_ne
    refine ⟨α, hα, le_antisymm ?_ ((hg_le α hα) i)⟩
    rw [hg_apply]
    exact Finset.le_inf' hG_ne _ fun β hβ ↦ hmin β hβ
  let J' : Ideal R := I.colon ({monomial g (1 : K)} : Set R)
  have hJ'_mon : IsMonomialIdeal J' := hI.isMonomialIdeal_colon_singleton_monomial g
  have hJ'_ne_top : J' ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ J' := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    have hG_sing : G = {g} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hG_ne, fun α hα ↦
      ((mem_minimalMonomialFinset_iff.mp hα).eq_of_le (mem_monomialUpperSet_iff.mpr h1)
        (hg_le α hα)).symm⟩
    apply hnp
    refine ⟨⟨monomial g (1 : K), ?_⟩⟩
    change I = Ideal.span {monomial g (1 : K)}
    rw [hI.eq_span_minimalMonomialFinset]
    change Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' (G : Set (Fin 3 →₀ ℕ))) = _
    rw [hG_sing, Finset.coe_singleton, Set.image_singleton]
  -- Step 2: Bound `depth_𝔪(R ⧸ J') ≤ 1` via associated prime Krull dimension.
  have hJ'_depth : 𝔪.depth (ModuleCat.of R (R ⧸ J')) ≤ 1 := by
    have : Nontrivial (R ⧸ J') := Ideal.Quotient.nontrivial_iff.mpr hJ'_ne_top
    obtain ⟨P, hP⟩ := associatedPrimes.nonempty R (R ⧸ J')
    obtain ⟨S, rfl⟩ := hJ'_mon.associatedPrimes_quotient_subset_range_coordVarIdeal hJ'_ne_top hP
    have hP_prime : (coordVarIdeal K (S : Set (Fin 3))).IsPrime := isPrime_coordVarIdeal K _
    have hJ'_le_P : J' ≤ coordVarIdeal K (S : Set (Fin 3)) := by
      have hann := (AssociatedPrimes.mem_iff.mp hP).annihilator_le
      rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at hann
    have hS_ge : 2 ≤ S.card := by
      by_contra! hlt
      have hsub1 : ∀ i : Fin 3, S.card ≤ 1 → S ⊆ {i} → False := fun i _ hSi ↦ by
        obtain ⟨α, hαG, hαi⟩ := hg_attained i
        have hmem_J' : monomial (α - g) (1 : K) ∈ J' := by
          rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul,
            add_comm, add_tsub_cancel_of_le (hg_le α hαG)]
          exact (mem_minimalMonomialFinset_iff.mp hαG).prop
        have hmem_P := hJ'_le_P hmem_J'
        rw [mem_coordVarIdeal_iff, support_monomial, ite_eq_right one_ne_zero] at hmem_P
        obtain ⟨j, hjS, hne0⟩ := hmem_P (α - g) (Finset.mem_singleton_self _)
        have hji : j = i := Finset.mem_singleton.mp (hSi (Finset.mem_coe.mp hjS))
        subst hji
        rw [Finsupp.tsub_apply, hαi, Nat.sub_self] at hne0
        exact hne0 rfl
      have hcard_le1 : S.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
      · exact hsub1 0 hcard_le1 (Finset.card_eq_zero.mp h0 ▸ Finset.empty_subset _)
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        exact hsub1 i hcard_le1 (hi ▸ Finset.Subset.rfl)
    have hPm : coordVarIdeal K (S : Set (Fin 3)) ≤ 𝔪 := by
      dsimp only [𝔪]
      rw [← coordVarIdeal_univ]
      exact coordVarIdeal_mono K (Set.subset_univ _)
    let Rm := Localization.AtPrime 𝔪
    let q := (coordVarIdeal K (S : Set (Fin 3))).map (algebraMap R Rm)
    have hq_comap : q.comap (algebraMap R Rm) = coordVarIdeal K (S : Set (Fin 3)) := by
      rw [Ideal.comap_map_algebraMap_eq_saturationBy 𝔪.primeCompl Rm _]
      refine le_antisymm ?_ fun r hr ↦
        Submodule.mem_saturationBy_iff.mpr ⟨1, 𝔪.primeCompl.one_mem, by
          simpa only [Submonoid.coe_one, one_smul] using hr⟩
      intro r hr
      obtain ⟨s, hs, hsr⟩ := Submodule.mem_saturationBy_iff.mp hr
      rw [smul_eq_mul] at hsr
      exact (hP_prime.mem_or_mem hsr).resolve_left fun hsP ↦ hs (hPm hsP)
    have hq_ass : q ∈ associatedPrimes Rm (LocalizedModule 𝔪.primeCompl (R ⧸ J')) :=
      mem_associatedPrimes_localization_map 𝔪 _ hq_comap hP
    have hfin_loc : Module.Finite Rm (LocalizedModule 𝔪.primeCompl (R ⧸ J')) := by
      let fsurj : Rm →ₗ[Rm] LocalizedModule 𝔪.primeCompl (R ⧸ J') :=
        LinearMap.toSpanSingleton Rm _ (LocalizedModule.mk (Ideal.Quotient.mk J' 1) 1)
      refine Module.Finite.of_surjective fsurj fun x ↦ ?_
      induction x using LocalizedModule.induction_on with | h q' s => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q'
      refine ⟨Localization.mk r s, ?_⟩
      change Localization.mk r s • LocalizedModule.mk (Ideal.Quotient.mk J' 1) 1 =
        LocalizedModule.mk (Ideal.Quotient.mk J' r) s
      rw [LocalizedModule.mk_smul_mk, mul_one]
      change LocalizedModule.mk (Ideal.Quotient.mk J' (r * 1)) s = _
      rw [mul_one]
    have hdepth_loc_le :
        (IsLocalRing.depth (ModuleCat.of Rm (LocalizedModule 𝔪.primeCompl (R ⧸ J'))) : WithBot ℕ∞) ≤
          ringKrullDim (Rm ⧸ q) :=
      IsLocalRing.depth_le_ringKrullDim_quotient_of_isAssociatedPrime hq_ass
    have hdim_le1 : ringKrullDim (R ⧸ coordVarIdeal K (S : Set (Fin 3))) ≤ (1 : WithBot ℕ∞) := by
      refine (ringKrullDim_quotient_coordVarIdeal_le S).trans ?_
      have hcard_tau : Nat.card {i : Fin 3 // i ∉ S} ≤ 1 := by
        have hcomp := Fintype.card_subtype_compl (· ∈ S)
        have hS_eq : Fintype.card {i : Fin 3 // i ∈ S} = S.card := Fintype.card_coe S
        have hfin3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
        rw [Nat.card_eq_fintype_card]
        omega
      exact_mod_cast hcard_tau
    have hdepth_grade_le : 𝔪.depth (ModuleCat.of R (R ⧸ J')) ≤
        IsLocalRing.depth (ModuleCat.of Rm (LocalizedModule 𝔪.primeCompl (R ⧸ J'))) :=
      (Ideal.le_depth_iff_forall_prime 𝔪 (ModuleCat.of R (R ⧸ J'))).mp le_rfl 𝔪 le_rfl
    have hdepth_bot : (𝔪.depth (ModuleCat.of R (R ⧸ J')) : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) :=
      (WithBot.coe_le_coe.mpr hdepth_grade_le).trans
        (hdepth_loc_le.trans ((ringKrullDim_localization_quotient_le 𝔪 _).trans hdim_le1))
    exact WithBot.coe_le_coe.mp hdepth_bot
  -- Step 3: Deduce `depth_𝔪(R ⧸ I) ≤ 1` from `0 → R ⧸ J' → R ⧸ I → R ⧸ (x^g) → 0`.
  by_cases hg0 : g = 0
  · have hJ'_eq : J' = I := by
      simp only [J', hg0]
      ext x
      simp [Submodule.mem_colon_singleton, smul_eq_mul]
    rwa [← hJ'_eq]
  · let x_g : R := monomial g (1 : K)
    let first : (R ⧸ J') →ₗ[R] (R ⧸ I) :=
      J'.liftQ (I.mkQ.comp (LinearMap.mulLeft R x_g))
        fun r hr ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            LinearMap.mulLeft_apply, Submodule.Quotient.mk_eq_zero]
          exact mul_comm r x_g ▸ (Submodule.mem_colon_singleton.mp hr)
    have hI_le : I ≤ Ideal.span {x_g} := by
      rw [hI.eq_span_minimalMonomialFinset, Ideal.span_le]
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨δ, hδ⟩ := exists_add_of_le (hg_le α hα)
      have hmul : monomial α (1 : K) = monomial δ 1 * x_g := by
        rw [hδ, monomial_mul_monomial, one_mul, add_comm]
      change monomial α (1 : K) ∈ Ideal.span {x_g}
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton x_g))
    let second : (R ⧸ I) →ₗ[R] (R ⧸ Ideal.span {x_g}) :=
      (Ideal.Quotient.factorₐ R hI_le).toLinearMap
    have hfirst_inj : Function.Injective first := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_ker] at hq
      change Ideal.Quotient.mk I (x_g * f) = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem] at hq
      refine (Ideal.Quotient.eq_zero_iff_mem).mpr (Submodule.mem_colon_singleton.mpr ?_)
      rw [smul_eq_mul, mul_comm]
      exact hq
    have hsecond_surj : Function.Surjective second :=
      Ideal.Quotient.factor_surjective hI_le
    have hexact : Function.Exact first second := by
      rw [LinearMap.exact_iff]
      ext q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      change Ideal.Quotient.mk (Ideal.span {x_g}) f = 0 ↔
        ∃ y : R ⧸ J', first y = Ideal.Quotient.mk I f
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨Ideal.Quotient.mk J' c, ?_⟩
        change Ideal.Quotient.mk I (x_g * c) = Ideal.Quotient.mk I (c * x_g)
        rw [mul_comm]
      · rintro ⟨y, hy⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk I (x_g * c) = Ideal.Quotient.mk I f at hy
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (by
          have hsub : f - x_g * c ∈ I := Ideal.Quotient.eq.mp hy.symm
          have hd' : f - x_g * c ∈ Ideal.span {x_g} := hI_le hsub
          have hadd := (Ideal.span {x_g}).add_mem hd'
            (Ideal.mul_mem_right c _ (Ideal.subset_span (Set.mem_singleton x_g)))
          simpa [sub_add_cancel] using hadd)
        exact ⟨d, hd⟩
    have hdepth_R : 3 ≤ 𝔪.depth (ModuleCat.of R R) := by
      have hreg := isWeaklyRegular_map_X (R := K) ([(0 : Fin 3), 1, 2]) (by decide)
      have hmem : ∀ r ∈ ([(0 : Fin 3), 1, 2].map (X (R := K))), r ∈ 𝔪 := fun r hr ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
        exact Ideal.subset_span ⟨i, rfl⟩
      simpa using 𝔪.length_le_depth_of_isWeaklyRegular (ModuleCat.of R R) _ hreg hmem
    have hxg_mem : x_g ∈ 𝔪 := by
      have h1 : 1 ≤ g.degree := by
        rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
        exact hg0
      simpa only [pow_one, x_g] using (mem_pow_idealOfVars_iff 1 (monomial g (1 : K))).mpr
        fun α hα ↦ by
          rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
          exact hα ▸ h1
    have hxg_reg : IsSMulRegular R x_g := fun a b h ↦ by
      have hne0 : x_g ≠ 0 := mt monomial_eq_zero.mp one_ne_zero
      exact mul_left_cancel₀ hne0 (by simpa [smul_eq_mul] using h)
    have hdepth_quot := 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of R R) hxg_mem hxg_reg
    have hequiv : QuotSMulTop x_g R ≃ₗ[R] R ⧸ Ideal.span {x_g} :=
      Submodule.quotEquivOfEq _ _ (by
        ext y
        simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
          smul_eq_mul, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, eq_comm])
    rw [Ideal.depth_eq_of_linearEquiv 𝔪 hequiv] at hdepth_quot
    have hdepth_Q : 2 ≤ 𝔪.depth (ModuleCat.of R (R ⧸ Ideal.span {x_g})) := by
      have h3 : (3 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of R (R ⧸ Ideal.span {x_g})) + 1 :=
        hdepth_quot ▸ hdepth_R
      cases hq : 𝔪.depth (ModuleCat.of R (R ⧸ Ideal.span {x_g})) with
      | top => simp
      | coe k =>
        rw [hq] at h3
        norm_cast at h3 ⊢
        omega
    have hbound := 𝔪.depth_min_snd_trd_add_one_le_fst_of_exact first second hexact hfirst_inj
      hsecond_surj
    have hdepth_Q1 : (3 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of R (R ⧸ Ideal.span {x_g})) + 1 :=
      (show (3 : ℕ∞) = 2 + 1 from rfl) ▸ add_le_add hdepth_Q le_rfl
    have hle1 : 𝔪.depth (ModuleCat.of R (R ⧸ I)) ⊓ 3 ≤ 1 :=
      (le_inf inf_le_left (inf_le_right.trans hdepth_Q1)).trans (hbound.trans hJ'_depth)
    by_contra! hgt1
    have h2 : (2 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of R (R ⧸ I)) := Order.add_one_le_of_lt hgt1
    have : (2 : ℕ∞) ≤ 1 := (le_inf h2 (by decide : (2 : ℕ∞) ≤ 3)).trans hle1
    exact absurd this (by decide)

/-- **Trivariate depth-one equivalence for non-principal monomial ideals.** A non-principal
monomial ideal `I ⊂ K[X₀, X₁, X₂]` has `depth_𝔪(R ⧸ I) = 1` iff `𝔪 ∉ Ass(R ⧸ I)`. -/
theorem IsMonomialIdeal.depth_idealOfVars_quotient_eq_one_iff_of_not_isPrincipal {K : Type*}
    [Field K] {I : Ideal (MvPolynomial (Fin 3) K)} (hI : IsMonomialIdeal I)
    (hnp : ¬ I.IsPrincipal) :
    Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I)) = 1 ↔
      idealOfVars (Fin 3) K ∉
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I) := by
  have hle1 := hI.depth_idealOfVars_quotient_le_one_of_not_isPrincipal hnp
  constructor
  · intro h1 hass
    rw [← depth_idealOfVars_quotient_eq_zero_iff] at hass
    rw [h1] at hass
    exact one_ne_zero hass
  · intro hnot
    have hne0 : Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I)) ≠ 0 :=
      mt (depth_idealOfVars_quotient_eq_zero_iff I).mp hnot
    exact le_antisymm hle1 (Order.one_le_iff_ne_zero.mpr hne0)

/-- **Trivariate depth-one characterization for powers of non-principal monomial ideals.** -/
theorem IsMonomialIdeal.depth_idealOfVars_quotient_pow_eq_one_iff {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin 3) K)} (hI : IsMonomialIdeal I) (hnp : ¬ I.IsPrincipal)
    {t : ℕ} (ht : 1 ≤ t) :
    Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t)) = 1 ↔
      idealOfVars (Fin 3) K ∉
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) :=
  (hI.pow t).depth_idealOfVars_quotient_eq_one_iff_of_not_isPrincipal
    (hI.not_isPrincipal_pow hnp ht)

/-- **Trivariate depth dichotomy for powers of non-principal monomial ideals.** For any
non-principal monomial ideal `I ⊂ K[X₀, X₁, X₂]` and any `t ≥ 1`, `depth_𝔪(R ⧸ I ^ t)` equals `0`
when `𝔪 ∈ Ass(R ⧸ I ^ t)` and `1` when `𝔪 ∉ Ass(R ⧸ I ^ t)`. -/
theorem IsMonomialIdeal.depth_idealOfVars_quotient_pow_of_not_isPrincipal {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin 3) K)} (hI : IsMonomialIdeal I) (hnp : ¬ I.IsPrincipal)
    {t : ℕ} (ht : 1 ≤ t) :
    (idealOfVars (Fin 3) K ∈
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) →
      Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t)) = 0) ∧
    (idealOfVars (Fin 3) K ∉
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) →
      Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t)) = 1) :=
  ⟨(depth_idealOfVars_quotient_eq_zero_iff (I ^ t)).mpr,
    (hI.depth_idealOfVars_quotient_pow_eq_one_iff hnp ht).mpr⟩

end TrivariateDepth

/-! ### 2. Bivariate-section depth-one criterion -/

section BivariateSection

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  Fin.forall_fin_succ.trans (and_congr_right fun _ ↦ Fin.forall_fin_two)

private noncomputable def emb2to3 : (Fin 2 →₀ ℕ) →+ (Fin 3 →₀ ℕ) :=
  Finsupp.mapDomain.addMonoidHom Fin.succ

private noncomputable def tail2 : (Fin 3 →₀ ℕ) →+ (Fin 2 →₀ ℕ) where
  toFun γ := Finsupp.single 0 (γ 1) + Finsupp.single 1 (γ 2)
  map_zero' := by simp
  map_add' α β := Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)

private lemma emb2to3_apply_zero (α : Fin 2 →₀ ℕ) : emb2to3 α 0 = 0 := by
  change Finsupp.mapDomain Fin.succ α 0 = 0
  exact Finsupp.mapDomain_of_notMem_range α 0 (by rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk)

private lemma emb2to3_apply_succ (α : Fin 2 →₀ ℕ) (k : Fin 2) :
    emb2to3 α k.succ = α k :=
  Finsupp.mapDomain_apply_of_injective (Fin.succ_injective 2) α k

private lemma tail2_emb2to3 (α : Fin 2 →₀ ℕ) : tail2 (emb2to3 α) = α := by
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [tail2, show emb2to3 α 1 = α 0 from emb2to3_apply_succ α 0]
  · simp [tail2, show emb2to3 α 2 = α 1 from emb2to3_apply_succ α 1]

private lemma tail2_single_zero (r : ℕ) : tail2 (Finsupp.single (0 : Fin 3) r) = 0 :=
  Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [tail2], by simp [tail2]⟩)

private lemma IsMonomialIdeal.exists_monomial_colon_eq_idealOfVars_of_not_isPrincipal_fin_two
    {K : Type*} [Field K] {J : Ideal (MvPolynomial (Fin 2) K)} (hJ : IsMonomialIdeal J)
    (hJ_ne_bot : J ≠ ⊥) (hnp : ¬ J.IsPrincipal) :
    ∃ β : Fin 2 →₀ ℕ, monomial β (1 : K) ∉ J ∧
      monomial (β + Finsupp.single 0 1) (1 : K) ∈ J ∧
      monomial (β + Finsupp.single 1 1) (1 : K) ∈ J := by
  classical
  have hfin : (minimalMonomialFinset J).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hJ_ne_bot
    rw [hJ.eq_span_minimalMonomialFinset, h0, Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  let G := minimalMonomialFinset J
  obtain ⟨α₂, hα₂G, hα₂_min⟩ := G.exists_min_image (fun α ↦ α 0) hfin
  have hG_gt1 : ∃ α ∈ G, α ≠ α₂ := by
    by_contra! hall
    have hsing : G = {α₂} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hfin, hall⟩
    refine hnp ⟨⟨monomial α₂ 1, ?_⟩⟩
    change J = Ideal.span {monomial α₂ (1 : K)}
    rw [hJ.eq_span_minimalMonomialFinset]
    change Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : K)) '' (G : Set (Fin 2 →₀ ℕ))) = _
    rw [hsing, Finset.coe_singleton, Set.image_singleton]
  let B := G.filter (fun α ↦ α 0 ≠ α₂ 0)
  have hB_ne : B.Nonempty := by
    obtain ⟨α, hαG, hαne⟩ := hG_gt1
    have h0ne : α 0 ≠ α₂ 0 := fun h0eq ↦ by
      have hle : α ≤ α₂ ∨ α₂ ≤ α := by
        rcases le_total (α 1) (α₂ 1) with h1 | h1
        · exact Or.inl (Fin.forall_fin_two.mpr ⟨h0eq.le, h1⟩)
        · exact Or.inr (Fin.forall_fin_two.mpr ⟨h0eq.symm.le, h1⟩)
      rcases hle with h | h
      · exact hαne ((mem_minimalMonomialFinset_iff.mp hα₂G).eq_of_le
          (mem_minimalMonomialFinset_iff.mp hαG).prop h)
      · exact hαne ((mem_minimalMonomialFinset_iff.mp hαG).eq_of_le
          (mem_minimalMonomialFinset_iff.mp hα₂G).prop h).symm
    exact ⟨α, Finset.mem_filter.mpr ⟨hαG, h0ne⟩⟩
  obtain ⟨α₁, hα₁B, hα₁_min⟩ := B.exists_min_image (fun α ↦ α 0) hB_ne
  obtain ⟨hα₁G, hα₁_ne0⟩ := Finset.mem_filter.mp hα₁B
  have hα₂_lt_α₁ : α₂ 0 < α₁ 0 :=
    lt_of_le_of_ne (hα₂_min α₁ hα₁G) hα₁_ne0.symm
  have hα₁_lt_α₂ : α₁ 1 < α₂ 1 := by
    by_contra! hle1
    have hle : α₂ ≤ α₁ := Fin.forall_fin_two.mpr ⟨hα₂_lt_α₁.le, hle1⟩
    exact hα₁_ne0 (by
      rw [(mem_minimalMonomialFinset_iff.mp hα₁G).eq_of_le
        (mem_minimalMonomialFinset_iff.mp hα₂G).prop hle])
  let β : Fin 2 →₀ ℕ := Finsupp.single 0 (α₁ 0 - 1) + Finsupp.single 1 (α₂ 1 - 1)
  have hβ0 : β 0 = α₁ 0 - 1 := by simp [β]
  have hβ1 : β 1 = α₂ 1 - 1 := by simp [β]
  refine ⟨β, ?_, ?_, ?_⟩
  · intro hβJ
    obtain ⟨α, hα_min, hα_le⟩ :=
      exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hβJ)
    have hα0_le : α 0 ≤ α₁ 0 - 1 := hβ0 ▸ hα_le 0
    have hα1_le : α 1 ≤ α₂ 1 - 1 := hβ1 ▸ hα_le 1
    have hα0_lt : α 0 < α₁ 0 := by omega
    have hα0_le2 : α 0 ≤ α₂ 0 := by
      by_contra! hgt2
      have hαB : α ∈ B := Finset.mem_filter.mpr ⟨mem_minimalMonomialFinset_iff.mpr hα_min, hgt2.ne'⟩
      exact absurd (hα₁_min α hαB) (not_le_of_gt hα0_lt)
    have hα_lt_α₂ : α < α₂ := lt_of_le_of_ne
      (Fin.forall_fin_two.mpr ⟨hα0_le2, le_trans hα1_le (Nat.sub_le _ 1)⟩)
      fun heq ↦ by have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; omega
    exact hα_lt_α₂.ne ((mem_minimalMonomialFinset_iff.mp hα₂G).eq_of_le hα_min.prop hα_lt_α₂.le)
  · refine monomial_one_mem_of_le (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      (mem_minimalMonomialFinset_iff.mp hα₁G).prop
    · change α₁ 0 ≤ β 0 + (Finsupp.single (0 : Fin 2) (1 : ℕ)) 0; simp [hβ0]; omega
    · change α₁ 1 ≤ β 1 + (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1; simp [hβ1]; omega
  · refine monomial_one_mem_of_le (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      (mem_minimalMonomialFinset_iff.mp hα₂G).prop
    · change α₂ 0 ≤ β 0 + (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0; simp [hβ0]; omega
    · change α₂ 1 ≤ β 1 + (Finsupp.single (1 : Fin 2) (1 : ℕ)) 1; simp [hβ1]; omega

/-- **Bivariate-section depth-one criterion.** For `a > i p > ⋯ > i 1 > i 0 = 0` and nonzero
monomial ideals `J j ⊂ K[y, z]` (automatically proper from the minimal-generator assumption on
`x ^ a` with `i j < a`) whose minimal generators compose the minimal generators of
`I = (x ^ a) + ∑ j, x ^ (i j) J j ⊂ K[x, y, z]`, one has `depth_𝔪(R ⧸ I) = 1` iff every `J j` is
generated by a single monomial `u j` with `u_p ∣ u_{p-1} ∣ ⋯ ∣ u_0` strictly. -/
theorem depth_idealOfVars_quotient_eq_one_iff_of_fin_three_decomposition {K : Type*} [Field K]
    {p a : ℕ} {i : Fin (p + 1) → ℕ} (hi0 : i 0 = 0) (hi_mono : StrictMono i)
    (hia : i ⟨p, Nat.lt_succ_self p⟩ < a)
    {J : Fin (p + 1) → Ideal (MvPolynomial (Fin 2) K)}
    (hJ_mon : ∀ j, IsMonomialIdeal (J j))
    (hJ_ne_bot : ∀ j, J j ≠ ⊥)
    (I : Ideal (MvPolynomial (Fin 3) K))
    (hI_eq : I = Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ a} ⊔
      ⨆ j : Fin (p + 1),
        Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ i j} *
          (J j).map (rename Fin.succ).toRingHom)
    (hG : minimalMonomialExponents I =
      insert (Finsupp.single 0 a)
        (⋃ j : Fin (p + 1), (fun α : Fin 2 →₀ ℕ ↦
          Finsupp.single 0 (i j) + Finsupp.mapDomain Fin.succ α) ''
            minimalMonomialExponents (J j))) :
    Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I)) = 1 ↔
      ∃ u : Fin (p + 1) → (Fin 2 →₀ ℕ),
        (∀ j, J j = Ideal.span {monomial (u j) (1 : K)}) ∧ StrictAnti u := by
  classical
  have hJ_span (j : Fin (p + 1)) :
      (J j).map (rename (R := K) Fin.succ).toRingHom =
        Ideal.span ((fun β : Fin 3 →₀ ℕ ↦ monomial β (1 : K)) ''
          (emb2to3 '' {α : Fin 2 →₀ ℕ | monomial α (1 : K) ∈ J j})) := by
    conv_lhs => rw [(hJ_mon j).eq_span_monomial, Ideal.map_span]
    congr 1; ext m
    simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      exists_exists_and_eq_and, Set.mem_ofPred_eq]
    refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
    change (rename Fin.succ) (monomial α (1 : K)) = _ ↔ _
    rw [rename_monomial]
    rfl
  have hI_mon : IsMonomialIdeal I := by
    rw [hI_eq]
    refine IsMonomialIdeal.sup ?_ (isMonomialIdeal_iSup fun j ↦ IsMonomialIdeal.mul ?_ ?_)
    · rw [X_pow_eq_monomial, ← Set.image_singleton (f := fun m : Fin 3 →₀ ℕ ↦ monomial m (1 : K))]
      exact isMonomialIdeal_span_monomial_image _
    · rw [X_pow_eq_monomial, ← Set.image_singleton (f := fun m : Fin 3 →₀ ℕ ↦ monomial m (1 : K))]
      exact isMonomialIdeal_span_monomial_image _
    · rw [hJ_span j]
      exact isMonomialIdeal_span_monomial_image _
  have hJ_mem_min (j : Fin (p + 1)) : (minimalMonomialExponents (J j)).Nonempty := by
    obtain ⟨f, hfJ, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hJ_ne_bot j)
    obtain ⟨α, hα⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hf0)
    obtain ⟨β, hβ, _⟩ := exists_minimalMonomialExponents_le ((hJ_mon j).mem_iff.mp hfJ α hα)
    exact ⟨β, hβ⟩
  -- Step 1: Show `I` is non-principal and characterize monomial membership in `I`.
  have hI_np : ¬ I.IsPrincipal := by
    intro hpr
    have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
      have ha_min : Finsupp.single (0 : Fin 3) a ∈ minimalMonomialExponents I := by
        rw [hG]; exact Set.mem_insert _ _
      have ha_mem := ha_min.prop
      rw [mem_monomialUpperSet_iff, hbot, Ideal.mem_bot] at ha_mem
      exact one_ne_zero (monomial_eq_zero.mp ha_mem)
    obtain ⟨δ, hδ_eq⟩ := hI_mon.eq_span_singleton_monomial_of_isPrincipal hpr hI_ne_bot
    obtain ⟨α₀, hα₀⟩ := hJ_mem_min 0
    have hα₀_min : Finsupp.single (0 : Fin 3) (i 0) + emb2to3 α₀ ∈ minimalMonomialExponents I := by
      rw [hG]; exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨0, α₀, hα₀, rfl⟩)
    have ha_min : Finsupp.single (0 : Fin 3) a ∈ minimalMonomialExponents I := by
      rw [hG]; exact Set.mem_insert _ _
    have hδ_le_a : δ ≤ Finsupp.single 0 a :=
      le_of_monomial_one_mem_span_singleton (hδ_eq ▸ ha_min.prop)
    have hδ_le_0 : δ ≤ Finsupp.single 0 (i 0) + emb2to3 α₀ :=
      le_of_monomial_one_mem_span_singleton (hδ_eq ▸ hα₀_min.prop)
    have hδ_mem : δ ∈ monomialUpperSet I :=
      mem_monomialUpperSet_iff.mpr (hδ_eq ▸ Ideal.subset_span (Set.mem_singleton _))
    have hδ_eq_a := ha_min.eq_of_le hδ_mem hδ_le_a
    have h0_lt_a : 0 < a :=
      lt_of_le_of_lt (Nat.zero_le _) (hi0 ▸ (hi_mono.monotone (Fin.zero_le _) |>.trans_lt hia))
    have hcoord0 : δ 0 ≤ 0 := by simpa [hi0, emb2to3_apply_zero] using hδ_le_0 0
    have hcoord_a : δ 0 = a := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hδ_eq_a
    omega
  have hdepth_one_iff :=
    hI_mon.depth_idealOfVars_quotient_eq_one_iff_of_not_isPrincipal hI_np
  have hmem_I_iff : ∀ γ : Fin 3 →₀ ℕ, monomial γ (1 : K) ∈ I ↔
      a ≤ γ 0 ∨ ∃ j : Fin (p + 1), i j ≤ γ 0 ∧ monomial (tail2 γ) (1 : K) ∈ J j := by
    intro γ
    constructor
    · intro hγ
      obtain ⟨δ, hδ_min, hδ_le⟩ :=
        exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hγ)
      rw [hG] at hδ_min
      rcases Set.mem_insert_iff.mp hδ_min with rfl | hmem_u
      · exact Or.inl (by simpa using hδ_le 0)
      · rw [Set.mem_iUnion] at hmem_u
        obtain ⟨j, α, hα_min, rfl⟩ := hmem_u
        refine Or.inr ⟨j, ?_, ?_⟩
        · have h0 := hδ_le 0
          change (Finsupp.single (0 : Fin 3) (i j) + emb2to3 α) 0 ≤ γ 0 at h0
          simpa [emb2to3_apply_zero] using h0
        · refine monomial_one_mem_of_le (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) hα_min.prop
          · have h1 := hδ_le 1
            change (Finsupp.single (0 : Fin 3) (i j) + emb2to3 α) 1 ≤ γ 1 at h1
            simpa [tail2, show emb2to3 α 1 = α 0 from emb2to3_apply_succ α 0] using h1
          · have h2 := hδ_le 2
            change (Finsupp.single (0 : Fin 3) (i j) + emb2to3 α) 2 ≤ γ 2 at h2
            simpa [tail2, show emb2to3 α 2 = α 1 from emb2to3_apply_succ α 1] using h2
    · rintro (ha | ⟨j, hij, htail⟩)
      · have hle : Finsupp.single 0 a ≤ γ :=
          forall_fin_three.mpr ⟨by simpa using ha, by simp, by simp⟩
        exact hI_eq ▸ Ideal.mem_sup_left (monomial_one_mem_of_le hle
          (by rw [← X_pow_eq_monomial]; exact Ideal.subset_span (Set.mem_singleton _)))
      · have hle : Finsupp.single 0 (i j) + emb2to3 (tail2 γ) ≤ γ := by
          refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩
          · simpa [emb2to3_apply_zero] using hij
          · rw [add_apply,
              show emb2to3 (tail2 γ) 1 = (tail2 γ) 0 from emb2to3_apply_succ _ 0]
            simp [tail2]
          · rw [add_apply,
              show emb2to3 (tail2 γ) 2 = (tail2 γ) 1 from emb2to3_apply_succ _ 1]
            simp [tail2]
        have hmem_prod : monomial (Finsupp.single 0 (i j) + emb2to3 (tail2 γ)) (1 : K) ∈
            Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ i j} *
              (J j).map (rename Fin.succ).toRingHom := by
          have hmul : monomial (Finsupp.single 0 (i j) + emb2to3 (tail2 γ)) (1 : K) =
              X 0 ^ i j * (rename Fin.succ) (monomial (tail2 γ) 1) := by
            rw [X_pow_eq_monomial, rename_monomial]
            rw [show Finsupp.mapDomain Fin.succ (tail2 γ) = emb2to3 (tail2 γ) from rfl,
              monomial_mul_monomial, mul_one]
          rw [hmul]
          exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.mem_map_of_mem _ htail)
        exact monomial_one_mem_of_le hle
          (hI_eq ▸ Ideal.mem_sup_right ((le_iSup (fun j ↦
            Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ i j} *
              (J j).map (rename Fin.succ).toRingHom) j) hmem_prod))
  have hno_prev : ∀ ⦃k j : Fin (p + 1)⦄, k < j → ∀ α ∈ minimalMonomialExponents (J j),
      monomial α (1 : K) ∉ J k := by
    intro k j hkj α hα hαk
    obtain ⟨β, hβ_min, hβ_le⟩ :=
      exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hαk)
    have hlt_exp : Finsupp.single 0 (i k) + emb2to3 β < Finsupp.single 0 (i j) + emb2to3 α := by
      refine lt_of_le_of_ne (forall_fin_three.mpr ⟨?_, ?_, ?_⟩) (fun heq ↦ ?_)
      · simp [emb2to3_apply_zero, (hi_mono hkj).le]
      · simp [show emb2to3 β 1 = β 0 from emb2to3_apply_succ β 0,
          show emb2to3 α 1 = α 0 from emb2to3_apply_succ α 0, hβ_le 0]
      · simp [show emb2to3 β 2 = β 1 from emb2to3_apply_succ β 1,
          show emb2to3 α 2 = α 1 from emb2to3_apply_succ α 1, hβ_le 1]
      · have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
        simp only [add_apply, Finsupp.single_eq_same, emb2to3_apply_zero, add_zero] at h0
        exact (hi_mono hkj).ne h0
    have hmem_k : Finsupp.single 0 (i k) + emb2to3 β ∈ minimalMonomialExponents I := by
      rw [hG]; exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, β, hβ_min, rfl⟩)
    have hmem_j : Finsupp.single 0 (i j) + emb2to3 α ∈ minimalMonomialExponents I := by
      rw [hG]; exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, α, hα, rfl⟩)
    exact hlt_exp.ne (hmem_j.eq_of_le hmem_k.prop hlt_exp.le)
  rw [hdepth_one_iff]
  constructor
  · intro hnot_ass
    let Jpref : Fin (p + 1) → Ideal (MvPolynomial (Fin 2) K) :=
      fun j ↦ (Finset.univ.filter (· ≤ j)).sup J
    have hsup_prop : ∀ s : Finset (Fin (p + 1)), IsMonomialIdeal (s.sup J) ∧
        ∀ α : Fin 2 →₀ ℕ,
          (monomial α (1 : K) ∈ s.sup J ↔ ∃ k ∈ s, monomial α (1 : K) ∈ J k) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [isMonomialIdeal_bot]
      | insert a s' ha ih =>
        rw [Finset.sup_insert]
        have hmon := (hJ_mon a).sup ih.1
        refine ⟨hmon, fun α ↦ ?_⟩
        rw [(hJ_mon a).monomial_mem_sup_iff ih.1, ih.2 α]
        constructor
        · rintro (h1 | ⟨k, hk, hmem⟩)
          · exact ⟨a, Finset.mem_insert_self a s', h1⟩
          · exact ⟨k, Finset.mem_insert_of_mem hk, hmem⟩
        · rintro ⟨k, hk, hmem⟩
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Or.inl hmem
          · exact Or.inr ⟨k, hk', hmem⟩
    have hJpref_mon (j : Fin (p + 1)) : IsMonomialIdeal (Jpref j) := (hsup_prop _).1
    have hJpref_le {k j : Fin (p + 1)} (hkj : k ≤ j) : J k ≤ Jpref j :=
      Finset.le_sup (f := J) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩)
    have hJpref_ne_bot (j : Fin (p + 1)) : Jpref j ≠ ⊥ := fun hbot ↦
      hJ_ne_bot 0 (le_antisymm (hbot ▸ hJpref_le (Fin.zero_le j)) bot_le)
    have hJpref_mem_iff (j : Fin (p + 1)) (α : Fin 2 →₀ ℕ) :
        monomial α (1 : K) ∈ Jpref j ↔ ∃ k ≤ j, monomial α (1 : K) ∈ J k := by
      simpa [Jpref] using (hsup_prop (Finset.univ.filter (· ≤ j))).2 α
    -- Step 2 (`→`): Show prefix ideals `Jpref j` are principal and collapse to `J j`.
    have hJpref_pr (j : Fin (p + 1)) : (Jpref j).IsPrincipal := by
      by_contra hnp_j
      obtain ⟨β, hβ_not, hβ_0, hβ_1⟩ :=
        IsMonomialIdeal.exists_monomial_colon_eq_idealOfVars_of_not_isPrincipal_fin_two
          (hJpref_mon j) (hJpref_ne_bot j) hnp_j
      let goodR : Finset ℕ := (Finset.range a).filter fun r ↦
        monomial (Finsupp.single 0 r + emb2to3 β) (1 : K) ∉ I
      have hij_lt_a : i j < a := lt_of_le_of_lt (hi_mono.monotone (Fin.le_last j)) hia
      have hij_in : i j ∈ goodR := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij_lt_a, fun hmem ↦ ?_⟩
        rcases (hmem_I_iff _).mp hmem with ha | ⟨k, hik, htail⟩
        · simp only [add_apply, Finsupp.single_eq_same, emb2to3_apply_zero, add_zero] at ha
          omega
        · simp only [add_apply, Finsupp.single_eq_same, emb2to3_apply_zero, add_zero] at hik
          have hkj : k ≤ j := hi_mono.le_iff_le.mp hik
          simp only [map_add, tail2_single_zero, tail2_emb2to3, zero_add] at htail
          exact hβ_not ((hJpref_mem_iff j β).mpr ⟨k, hkj, htail⟩)
      let r : ℕ := goodR.max' ⟨i j, hij_in⟩
      have hr_mem : r ∈ goodR := goodR.max'_mem ⟨i j, hij_in⟩
      have hij_le_r : i j ≤ r := goodR.le_max' (i j) hij_in
      let w : Fin 3 →₀ ℕ := Finsupp.single 0 r + emb2to3 β
      have hw_not : monomial w (1 : K) ∉ I := (Finset.mem_filter.mp hr_mem).2
      have hw_kill (t : Fin 3) : monomial (w + Finsupp.single t 1) (1 : K) ∈ I := by
        refine (forall_fin_three (P := fun t ↦
          monomial (w + Finsupp.single t 1) (1 : K) ∈ I)).mpr ⟨?_, ?_, ?_⟩ t
        · by_cases hr1 : r + 1 < a
          · by_contra hnot
            have hmem1 : r + 1 ∈ goodR := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hr1, fun h ↦ by
                apply hnot
                have hw_eq : w + Finsupp.single (0 : Fin 3) (1 : ℕ) =
                    Finsupp.single (0 : Fin 3) (r + 1) + emb2to3 β := by
                  dsimp only [w]
                  rw [add_right_comm, Finsupp.single_add]
                exact hw_eq.symm ▸ h⟩
            have hle_max := goodR.le_max' (r + 1) hmem1
            omega
          · refine (hmem_I_iff _).mpr (Or.inl ?_)
            have hw0 : (w + Finsupp.single (0 : Fin 3) (1 : ℕ)) 0 = r + 1 := by
              simp [w, emb2to3_apply_zero]
            omega
        · obtain ⟨k, hkj, hk_mem⟩ := (hJpref_mem_iff j _).mp hβ_0
          have hw_eq : tail2 (w + Finsupp.single (1 : Fin 3) 1) = β + Finsupp.single 0 1 := by
            refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
            · simp [w, tail2, show emb2to3 β 1 = β 0 from emb2to3_apply_succ β 0]
            · simp [w, tail2, show emb2to3 β 2 = β 1 from emb2to3_apply_succ β 1]
          refine (hmem_I_iff _).mpr (Or.inr ⟨k, (hi_mono.monotone hkj).trans hij_le_r |>.trans
            (by simp [w]), hw_eq ▸ hk_mem⟩)
        · obtain ⟨k, hkj, hk_mem⟩ := (hJpref_mem_iff j _).mp hβ_1
          have hw_eq : tail2 (w + Finsupp.single (2 : Fin 3) 1) = β + Finsupp.single 1 1 := by
            refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
            · simp [w, tail2, show emb2to3 β 1 = β 0 from emb2to3_apply_succ β 0]
            · simp [w, tail2, show emb2to3 β 2 = β 1 from emb2to3_apply_succ β 1]
          refine (hmem_I_iff _).mpr (Or.inr ⟨k, (hi_mono.monotone hkj).trans hij_le_r |>.trans
            (by simp [w]), hw_eq ▸ hk_mem⟩)
      exact hnot_ass ((hI_mon.idealOfVars_mem_associatedPrimes_iff).mpr ⟨w, hw_not, hw_kill⟩)
    choose u hu using fun j : Fin (p + 1) ↦
      (hJpref_mon j).eq_span_singleton_monomial_of_isPrincipal (hJpref_pr j) (hJpref_ne_bot j)
    have hJ_eq_pref : ∀ j : Fin (p + 1), J j = Jpref j := fun j ↦ by
      cases j using Fin.cases with
      | zero =>
        refine le_antisymm (hJpref_le le_rfl) (Finset.sup_le fun k hk ↦ ?_)
        have hk0 : k = 0 := le_antisymm (Finset.mem_filter.mp hk).2 (Fin.zero_le k)
        subst hk0; exact le_rfl
      | succ j' =>
        have hmem_u : monomial (u j'.succ) (1 : K) ∈ Jpref j'.succ :=
          (hu j'.succ) ▸ Ideal.subset_span (Set.mem_singleton _)
        obtain ⟨k, hkj, hmem_k⟩ := (hJpref_mem_iff j'.succ _).mp hmem_u
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · refine le_antisymm (hJpref_le le_rfl) ?_
          rw [hu j'.succ, Ideal.span_le, Set.singleton_subset_iff]
          exact hmem_k
        · exfalso
          have hle_k : J j'.succ ≤ J k := by
            have hle := hJpref_le (le_rfl : j'.succ ≤ j'.succ)
            rw [hu j'.succ] at hle
            exact hle.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem_k))
          obtain ⟨α, hα_min⟩ := hJ_mem_min j'.succ
          exact hno_prev hlt α hα_min (hle_k hα_min.prop)
    refine ⟨u, fun j ↦ (hJ_eq_pref j).trans (hu j), fun j k hjk ↦ ?_⟩
    have hle_j : J j ≤ J k := by
      have hj_pref := hJpref_le hjk.le
      rwa [← hJ_eq_pref k] at hj_pref
    rw [hJ_eq_pref j, hu j, hJ_eq_pref k, hu k, Ideal.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe] at hle_j
    have huk_le : u k ≤ u j := le_of_monomial_one_mem_span_singleton hle_j
    refine lt_of_le_of_ne huk_le fun heq ↦ ?_
    have hmem_k : monomial (u k) (1 : K) ∈ J k := by
      rw [hJ_eq_pref k, hu k]; exact Ideal.subset_span (Set.mem_singleton _)
    have hmin_k : u k ∈ minimalMonomialExponents (J k) :=
      ⟨mem_monomialUpperSet_iff.mpr hmem_k, fun β hβ _ ↦
        le_of_monomial_one_mem_span_singleton (by rwa [← hu k, ← hJ_eq_pref k])⟩
    have hmem_j : monomial (u k) (1 : K) ∈ J j := by
      rw [hJ_eq_pref j, hu j, ← heq]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hno_prev hjk (u k) hmin_k hmem_j
  -- Step 3 (`←`): Derive `𝔪 ∉ Ass(R ⧸ I)` from strict divisibility `u_p ∣ ⋯ ∣ u_0`.
  · rintro ⟨u, hu, hanti⟩ hass
    obtain ⟨γ, hγ_not, hγ_kill⟩ := (hI_mon.idealOfVars_mem_associatedPrimes_iff).mp hass
    have hγ0_lt : γ 0 < a := by
      by_contra! hge
      exact hγ_not ((hmem_I_iff γ).mpr (Or.inl hge))
    let S : Finset (Fin (p + 1)) := Finset.univ.filter fun j ↦ i j ≤ γ 0
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [hi0]⟩⟩
    let k : Fin (p + 1) := S.max' hS_ne
    have hk_le : i k ≤ γ 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have htail_le (j : Fin (p + 1)) (hjk : j ≤ k) : u k ≤ u j := hanti.antitone hjk
    have hy : monomial (γ + Finsupp.single 1 1) (1 : K) ∈ I := hγ_kill 1
    have hz : monomial (γ + Finsupp.single 2 1) (1 : K) ∈ I := hγ_kill 2
    rcases (hmem_I_iff _).mp hy with ha1 | ⟨j₁, hj₁_le, hj₁_mem⟩
    · simp only [add_apply] at ha1
      have h0 : (Finsupp.single (1 : Fin 3) (1 : ℕ)) 0 = 0 := by simp
      omega
    rcases (hmem_I_iff _).mp hz with ha2 | ⟨j₂, hj₂_le, hj₂_mem⟩
    · simp only [add_apply] at ha2
      have h0 : (Finsupp.single (2 : Fin 3) (1 : ℕ)) 0 = 0 := by simp
      omega
    have hj₁_le_k : j₁ ≤ k :=
      S.le_max' j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by simpa using hj₁_le⟩)
    have hj₂_le_k : j₂ ≤ k :=
      S.le_max' j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, by simpa using hj₂_le⟩)
    have hu₁ : u j₁ ≤ tail2 (γ + Finsupp.single 1 1) :=
      le_of_monomial_one_mem_span_singleton (hu j₁ ▸ hj₁_mem)
    have hu₂ : u j₂ ≤ tail2 (γ + Finsupp.single 2 1) :=
      le_of_monomial_one_mem_span_singleton (hu j₂ ▸ hj₂_mem)
    have hle_uk : u k ≤ tail2 γ := Fin.forall_fin_two.mpr ⟨
      calc (u k) 0 ≤ (u j₂) 0 := htail_le j₂ hj₂_le_k 0
        _ ≤ (tail2 (γ + Finsupp.single 2 1)) 0 := hu₂ 0
        _ = (tail2 γ) 0 := by simp [tail2],
      calc (u k) 1 ≤ (u j₁) 1 := htail_le j₁ hj₁_le_k 1
        _ ≤ (tail2 (γ + Finsupp.single 1 1)) 1 := hu₁ 1
        _ = (tail2 γ) 1 := by simp [tail2]⟩
    have htail_mem : monomial (tail2 γ) (1 : K) ∈ J k := by
      rw [hu k]
      exact monomial_one_mem_of_le hle_uk (Ideal.subset_span (Set.mem_singleton _))
    exact hγ_not ((hmem_I_iff γ).mpr (Or.inr ⟨k, hk_le, htail_mem⟩))

end BivariateSection

/-! ### 3. Explicit trivariate depth examples -/

section Witnesses

/-- Trivariate monomial ideal `(x ^ 2, x * y, x * z)` in `ℚ[x, y, z]`, which has an embedded
maximal ideal `𝔪 = (x, y, z)` (`depth = 0`). -/
@[expose] noncomputable def trivariateEmbeddedWitness : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X (0 : Fin 3) ^ 2, X 0 * X 1, X 0 * X 2}

/-- Definitional unfolding of `MvPolynomial.trivariateEmbeddedWitness`. -/
lemma trivariateEmbeddedWitness_def :
    trivariateEmbeddedWitness =
      Ideal.span ({X (0 : Fin 3) ^ 2, X 0 * X 1, X 0 * X 2} : Set (MvPolynomial (Fin 3) ℚ)) := rfl

/-- Trivariate monomial complete-intersection ideal `(x ^ 2, y * z)` in `ℚ[x, y, z]`, which is
unmixed of depth `1` (`𝔪 ∉ Ass`). -/
@[expose] noncomputable def trivariateUnmixedWitness : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X (0 : Fin 3) ^ 2, X 1 * X 2}

/-- Definitional unfolding of `MvPolynomial.trivariateUnmixedWitness`. -/
lemma trivariateUnmixedWitness_def :
    trivariateUnmixedWitness =
      Ideal.span ({X (0 : Fin 3) ^ 2, X 1 * X 2} : Set (MvPolynomial (Fin 3) ℚ)) := rfl

private lemma trivariateEmbeddedWitness_eq_span_monomial :
    trivariateEmbeddedWitness =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1,
          Finsupp.single 0 1 + Finsupp.single 2 1}) := by
  rw [trivariateEmbeddedWitness_def]; congr 1; ext p
  have hm1 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hm2 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  rw [X_pow_eq_monomial, hm1, hm2]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> simp

private lemma trivariateUnmixedWitness_eq_span_monomial :
    trivariateUnmixedWitness =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 1 1 + Finsupp.single 2 1}) := by
  rw [trivariateUnmixedWitness_def]; congr 1; ext p
  have hm1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 2 =
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  rw [X_pow_eq_monomial, hm1]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  · rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp

private lemma mem_trivariateEmbeddedWitness_iff {α : Fin 3 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ trivariateEmbeddedWitness ↔
      2 ≤ α 0 ∨ (1 ≤ α 0 ∧ 1 ≤ α 1) ∨ (1 ≤ α 0 ∧ 1 ≤ α 2) := by
  rw [trivariateEmbeddedWitness_eq_span_monomial, mem_ideal_span_monomial_image]
  have hsupp : (monomial α (1 : ℚ)).support = {α} := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left]
  refine or_congr ⟨fun h ↦ by simpa using h 0, fun h k ↦ by fin_cases k <;> simp [h]⟩
    (or_congr
      ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
        fun h k ↦ by fin_cases k <;> simp [h.1, h.2]⟩
      ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 2⟩,
        fun h k ↦ by fin_cases k <;> simp [h.1, h.2]⟩)

private lemma mem_trivariateUnmixedWitness_iff {α : Fin 3 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ trivariateUnmixedWitness ↔
      2 ≤ α 0 ∨ (1 ≤ α 1 ∧ 1 ≤ α 2) := by
  rw [trivariateUnmixedWitness_eq_span_monomial, mem_ideal_span_monomial_image]
  have hsupp : (monomial α (1 : ℚ)).support = {α} := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left]
  refine or_congr ⟨fun h ↦ by simpa using h 0, fun h k ↦ by fin_cases k <;> simp [h]⟩
    ⟨fun h ↦ ⟨by simpa using h 1, by simpa using h 2⟩,
      fun h k ↦ by fin_cases k <;> simp [h.1, h.2]⟩

/-- In `ℚ[x, y, z]`, `(x ^ 2, x * y, x * z)` has `depth_𝔪 = 0` (witnessed by `x ∉ I` with
`𝔪 · x ⊆ I`). -/
theorem depth_trivariateEmbeddedWitness :
    Ideal.depth (idealOfVars (Fin 3) ℚ)
        (ModuleCat.of (MvPolynomial (Fin 3) ℚ)
          (MvPolynomial (Fin 3) ℚ ⧸ trivariateEmbeddedWitness)) = 0 := by
  have hmon : IsMonomialIdeal trivariateEmbeddedWitness :=
    trivariateEmbeddedWitness_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _
  rw [depth_idealOfVars_quotient_eq_zero_iff, hmon.idealOfVars_mem_associatedPrimes_iff]
  refine ⟨Finsupp.single 0 1, ?_, fun i ↦ ?_⟩
  · rw [mem_trivariateEmbeddedWitness_iff]; simp
  · rw [mem_trivariateEmbeddedWitness_iff]
    fin_cases i <;> simp

/-- In `ℚ[x, y, z]`, `(x ^ 2, y * z)` is non-principal and has `depth_𝔪 = 1` (`𝔪 ∉ Ass`). -/
theorem depth_trivariateUnmixedWitness :
    Ideal.depth (idealOfVars (Fin 3) ℚ)
        (ModuleCat.of (MvPolynomial (Fin 3) ℚ)
          (MvPolynomial (Fin 3) ℚ ⧸ trivariateUnmixedWitness)) = 1 := by
  have hmon : IsMonomialIdeal trivariateUnmixedWitness :=
    trivariateUnmixedWitness_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _
  have hnp : ¬ trivariateUnmixedWitness.IsPrincipal := by
    intro hpr
    have hI_ne_bot : trivariateUnmixedWitness ≠ ⊥ := fun hbot ↦ by
      have hm : monomial (Finsupp.single (0 : Fin 3) 2) (1 : ℚ) ∈ trivariateUnmixedWitness :=
        mem_trivariateUnmixedWitness_iff.mpr (Or.inl (by simp))
      rw [hbot, Ideal.mem_bot] at hm
      exact one_ne_zero (monomial_eq_zero.mp hm)
    obtain ⟨δ, hδ⟩ := hmon.eq_span_singleton_monomial_of_isPrincipal hpr hI_ne_bot
    have hle₁ : δ ≤ Finsupp.single (0 : Fin 3) 2 :=
      le_of_monomial_one_mem_span_singleton
        (hδ ▸ mem_trivariateUnmixedWitness_iff.mpr (Or.inl (by simp)))
    have hle₂ : δ ≤ Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 :=
      le_of_monomial_one_mem_span_singleton
        (hδ ▸ mem_trivariateUnmixedWitness_iff.mpr (Or.inr (by simp)))
    have hδ0 : δ = 0 := Finsupp.ext (forall_fin_three.mpr ⟨
      by have h0 := hle₂ 0; simpa using h0,
      by have h1 := hle₁ 1; simpa using h1,
      by have h2 := hle₁ 2; simpa using h2⟩)
    have h1_mem : monomial (0 : Fin 3 →₀ ℕ) (1 : ℚ) ∈ trivariateUnmixedWitness := by
      rw [hδ, ← hδ0]; exact Ideal.subset_span (Set.mem_singleton _)
    rw [mem_trivariateUnmixedWitness_iff] at h1_mem
    simp at h1_mem
  have hnot_ass : idealOfVars (Fin 3) ℚ ∉
      associatedPrimes (MvPolynomial (Fin 3) ℚ)
        (MvPolynomial (Fin 3) ℚ ⧸ trivariateUnmixedWitness) := by
    rw [hmon.idealOfVars_mem_associatedPrimes_iff]
    rintro ⟨α, hα_not, hα_kill⟩
    rw [mem_trivariateUnmixedWitness_iff] at hα_not
    have h1 := hα_kill 1
    have h2 := hα_kill 2
    rw [mem_trivariateUnmixedWitness_iff] at h1 h2
    have h1' : 2 ≤ α 0 ∨ 1 ≤ α 1 + 1 ∧ 1 ≤ α 2 := by simpa using h1
    have h2' : 2 ≤ α 0 ∨ 1 ≤ α 1 ∧ 1 ≤ α 2 + 1 := by simpa using h2
    omega
  have hpow1 := (hmon.depth_idealOfVars_quotient_pow_eq_one_iff hnp (t := 1) le_rfl).mpr
    (by rwa [pow_one])
  rwa [pow_one] at hpow1

end Witnesses

end MvPolynomial
