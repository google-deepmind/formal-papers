module

public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Regulator

import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant
import TauCeti.NumberTheory.Multiquadratic.RamifiedPrimes
import TauCeti.NumberTheory.Multiquadratic.SquareClass.Rational
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Kubota's Sharp Biquadratic Unit-Index Bounds and Witnesses

For biquadratic number fields $K / \mathbb{Q}$ ($[K : \mathbb{Q}] = 4$,
$\mathrm{Gal}(K / \mathbb{Q}) \cong C_2 \times C_2$), this module proves Kubota's sharp
unit-index bounds: $Q(K) \mid 2$ ($Q(K) \in \{1, 2\}$) in the totally complex signature and
$Q(K) \mid 4$ ($Q(K) \in \{1, 2, 4\}$, excluding $Q(K) = 8$) in the totally real signature,
together with active `[Nontrivial]` witnesses in both signatures ($\mathbb{Q}(i, \sqrt{2})$ and
$\mathbb{Q}(\sqrt{2}, \sqrt{3})$).

## Main declarations

- `TauCeti.Multiquadratic.unitIndex_dvd_two_of_isTotallyComplex_of_finrank_eq_four`,
  `TauCeti.Multiquadratic.unitIndex_mem_finset_of_isTotallyComplex_of_finrank_eq_four`:
  Kubota's imaginary biquadratic bound $Q(K) \mid 2$ ($Q(K) \in \{1, 2\}$).
- `TauCeti.Multiquadratic.unitIndex_dvd_four_of_isTotallyReal_of_finrank_eq_four`,
  `TauCeti.Multiquadratic.unitIndex_mem_finset_of_isTotallyReal_of_finrank_eq_four`:
  Kubota's totally real biquadratic bound $Q(K) \mid 4$ ($Q(K) \in \{1, 2, 4\}$).
- `TauCeti.Multiquadratic.exists_totallyComplex_biquadratic_unitIndex_witness`,
  `TauCeti.Multiquadratic.exists_totallyReal_biquadratic_unitIndex_witness`: active
  `[Nontrivial]` witnesses in both biquadratic signatures.
-/

public section

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

namespace TauCeti.Multiquadratic

/-! ### Kubota's sharp biquadratic unit-index bounds and witnesses -/

section KubotaBiquadraticBounds

/-- **Kubota's biquadratic unit-index bound (imaginary signature):** $Q(K) \mid 2$ when $K$ is
totally complex of degree $4$. -/
theorem unitIndex_dvd_two_of_isTotallyComplex_of_finrank_eq_four
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4) : unitIndex K ∣ 2 := by
  have hrK : rank K = 1 := by
    have := NumberField.Units.rank_add_nrComplexPlaces_add_one K
    have := IsTotallyComplex.finrank K; omega
  simpa [hrK] using unitIndex_dvd_two_pow_mul_rank hexp (n := 2) (by omega) (by rw [hdeg]; norm_num)

/-- **Kubota's biquadratic unit-index bound (imaginary `Finset` form):** $Q(K) \in \{1, 2\}$. -/
theorem unitIndex_mem_finset_of_isTotallyComplex_of_finrank_eq_four
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4) :
    unitIndex K ∈ ({1, 2} : Finset ℕ) := by
  have hpos := unitIndex_pos hexp
  have hle := Nat.le_of_dvd (by omega)
    (unitIndex_dvd_two_of_isTotallyComplex_of_finrank_eq_four hexp hdeg)
  rw [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma eq_eight_of_isFundamentalDiscr_pos_of_no_odd_prime {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1) (hpos : 0 < D)
    (hnoodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ D) : D = 8 := by
  have hnodd_nat : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ D.natAbs := fun p hp hp2 hd ↦
    hnoodd p hp hp2 (Int.natCast_dvd.mpr hd)
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, _⟩ | ⟨hmod, _, hm⟩
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : D.natAbs ≠ 1)
    have hp2 : p = 2 := by by_contra hne; exact hnodd_nat p hp hne hpd
    subst hp2; have : (2 : ℤ) ∣ D := Int.natCast_dvd.mpr hpd; omega
  · have hnot16 := hD.not_sixteen_dvd
    set m := D / 4; have hDm : D = 4 * m := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m.natAbs ≠ 1)
    have hp2 : p = 2 := by_contra fun hne ↦
      hnoodd p hp hne (hDm ▸ dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpd) 4)
    subst hp2; set k := m / 2; have hmk : m = 2 * k := by omega
    rcases eq_or_lt_of_le (by omega : 1 ≤ k) with hk1 | hk_gt1; · omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : k.natAbs ≠ 1)
    have hq_dvd_k : (q : ℤ) ∣ k := Int.natCast_dvd.mpr hqd
    have hq2 : q = 2 := by_contra fun hne ↦ hnoodd q hq hne
      (hDm ▸ hmk ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq_dvd_k 2) 4)
    subst hq2
    exact absurd (by obtain ⟨r, hr⟩ := hq_dvd_k; exact ⟨r, by rw [hDm, hmk, hr]; ring⟩) hnot16

private lemma eq_of_discr_eq_eight {K : Type*} [Field K] [NumberField K]
    {F₁ F₂ : IntermediateField ℚ K} (h1 : finrank ℚ F₁ = 2) (h2 : finrank ℚ F₂ = 2)
    (hd1 : NumberField.discr F₁ = 8) (hd2 : NumberField.discr F₂ = 8) : F₁ = F₂ := by
  obtain ⟨θ₁, d₁, hmin₁, hgen₁, hsf₁⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top h1
  obtain ⟨θ₂, d₂, hmin₂, _, hsf₂⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top h2
  have hfd₁ := discr_eq_fundamentalDiscriminant hmin₁ hgen₁ hsf₁
  have hfd₂ := discr_eq_fundamentalDiscriminant hmin₂ ‹_› hsf₂
  rw [hd1, fundamentalDiscriminant_def] at hfd₁; rw [hd2, fundamentalDiscriminant_def] at hfd₂
  have hd1_eq : d₁ = 2 := by split_ifs at hfd₁ <;> omega
  have hd2_eq : d₂ = 2 := by split_ifs at hfd₂ <;> omega
  have hsq₁ : (F₁.val (θ₁ : F₁)) ^ 2 = 2 := by
    rw [← map_pow, NumberField.coe_gen_sq hmin₁, hd1_eq, eq_intCast, map_intCast, Int.cast_ofNat]
  have hsq₂ : (F₂.val (θ₂ : F₂)) ^ 2 = 2 := by
    rw [← map_pow, NumberField.coe_gen_sq hmin₂, hd2_eq, eq_intCast, map_intCast, Int.cast_ofNat]
  have hθ₁_mem : F₁.val (θ₁ : F₁) ∈ F₂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq₁.trans hsq₂.symm) with h | h
    · rw [h]; exact (θ₂ : F₂).property
    · rw [h]; exact neg_mem (θ₂ : F₂).property
  have hmap := congrArg (IntermediateField.map F₁.val)
    (IntermediateField.adjoin_eq_top_of_algebra ℚ _ hgen₁)
  rw [IntermediateField.adjoin_map, Set.image_singleton,
    ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val] at hmap
  exact eq_of_le_of_finrank_eq (by rwa [← hmap, adjoin_simple_le_iff]) (h1.trans h2.symm)

private lemma isUnramifiedIn_odd_of_sq_eq_fundUnit {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyReal K] (hdegK : finrank ℚ K = 4)
    (F : IntermediateField ℚ K) (hF : finrank ℚ F = 2)
    (ε : (𝓞 F)ˣ) (hgen : Subgroup.closure {ε} ⊔ torsion F = ⊤)
    (η : (𝓞 K)ˣ) (hsq : (η ^ 2 : (𝓞 K)ˣ) = subfieldUnitHom F ε)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (q : Ideal (𝓞 F))
    [q.LiesOver (Ideal.span {(p : ℤ)})] : Algebra.IsUnramifiedIn (𝓞 K) q := by
  let _ : IsTotallyReal F := IsTotallyReal.of_algebra F K
  obtain ⟨vF⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hrF : rank F = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hF (IsTotallyReal.isReal vF)
  have hnot_sq : ∀ (v : (𝓞 F)ˣ), v ^ 2 ≠ ε := fun v hv ↦ by
    obtain ⟨a, ha, ζ, hζ, hav⟩ := Subgroup.mem_sup.mp (hgen.symm ▸ Subgroup.mem_top v)
    obtain ⟨m, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
    have hε_pow : ε ^ (2 * m - 1) = (ζ ^ 2)⁻¹ := by
      have hsq' : ε ^ (2 * m) * ζ ^ 2 = ε := by
        rw [show (2 : ℤ) * m = m * (2 : ℕ) by omega, zpow_mul, zpow_natCast, ← mul_pow, hav, hv]
      rw [zpow_sub, zpow_one]
      apply eq_inv_of_mul_eq_one_left
      rw [mul_right_comm, hsq', mul_inv_cancel]
    have hε_tors : ε ∈ torsion F := by
      obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (show IsOfFinOrder (ε ^ (2 * m - 1)) from
          hε_pow ▸ (torsion F).inv_mem ((torsion F).pow_mem hζ 2))
      rw [← zpow_natCast, ← zpow_mul] at hpow
      set N : ℤ := (2 * m - 1) * (k : ℤ)
      have hN : N ≠ 0 := mul_ne_zero (by omega) (by omega)
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N.natAbs, Int.natAbs_pos.mpr hN, ?_⟩
      rcases Int.natAbs_eq N with h | h
      · rw [← zpow_natCast, ← h]; exact hpow
      · rw [← inv_eq_one, ← zpow_natCast, ← zpow_neg, ← h]; exact hpow
    have htors_top : torsion F = ⊤ := by
      rw [← hgen, eq_comm, sup_eq_right, Subgroup.closure_le, Set.singleton_subset_iff]
      exact hε_tors
    have hmem : fundSystem F ⟨0, by omega⟩ ∈ torsion F := htors_top.symm ▸ Subgroup.mem_top _
    have hprod : (∏ i : Fin (rank F), fundSystem F i ^ (if i = ⟨0, by omega⟩ then (1 : ℤ) else 0)) ∈
        torsion F := by
      simpa using hmem
    have h0 := congrFun
      (NumberField.Units.prod_fundSystem_zpow_mem_torsion_iff.mp hprod) ⟨0, by omega⟩
    simp at h0
  have hη_notMem : ((η : 𝓞 K) : K) ∉ F := fun hmem ↦ by
    have hmul : ((η : 𝓞 K) : K) * (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      rw [← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one]
    let y : F := ⟨((η : 𝓞 K) : K), hmem⟩
    let y_inv : F := ⟨(((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K), eq_inv_of_mul_eq_one_right hmul ▸ inv_mem hmem⟩
    have hmulF : y * y_inv = 1 := F.val.injective (by simp [y, y_inv])
    let v : (𝓞 F)ˣ :=
      { val := ⟨y, (isIntegral_algHom_iff
          (F.val.restrictScalars ℤ) F.val.injective).mp η.val.property⟩
        inv := ⟨y_inv,
          (isIntegral_algHom_iff (F.val.restrictScalars ℤ) F.val.injective).mp (η⁻¹).val.property⟩
        val_inv := RingOfIntegers.ext hmulF
        inv_val := RingOfIntegers.ext (by change y_inv * y = 1; rw [mul_comm, hmulF]) }
    apply hnot_sq v; apply NumberField.Units.coe_injective F; apply F.val.injective
    change F.val ((v ^ 2 : (𝓞 F)ˣ) : F) = F.val (ε : F)
    rw [NumberField.Units.coe_pow, map_pow]
    change ((η : 𝓞 K) : K) ^ 2 = ((subfieldUnitHom F ε : (𝓞 K)ˣ) : K)
    rw [← hsq, NumberField.Units.coe_pow]
  have hadj_top : IntermediateField.adjoin F {((η : 𝓞 K) : K)} = ⊤ := by
    have hmul := Module.finrank_mul_finrank ℚ F K; rw [hF, hdegK] at hmul
    apply eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.finrank_top', show finrank F K = 2 by omega]
    have hη_sq_F : ((η : 𝓞 K) : K) ^ 2 = algebraMap F K (ε : F) := by
      simpa [NumberField.Units.coe_pow, subfieldUnitHom_def] using
        congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) hsq
    refine TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hη_sq_F ?_
    rintro ⟨z, hz⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hη_sq_F, hz, map_mul, sq] :
        ((η : 𝓞 K) : K) ^ 2 = (algebraMap F K z) ^ 2) with h | h
    · exact hη_notMem (h ▸ z.property)
    · exact hη_notMem (h ▸ neg_mem z.property)
  have hsq_int : (η : 𝓞 K) ^ 2 = algebraMap (𝓞 F) (𝓞 K) (ε : 𝓞 F) := by
    apply RingOfIntegers.ext; change (((η : 𝓞 K) ^ 2 : 𝓞 K) : K) = F.val (ε : F)
    simpa [NumberField.Units.coe_pow, subfieldUnitHom_def] using
      congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) hsq
  refine TauCeti.NumberField.isUnramifiedIn_of_pow_eq hadj_top hsq_int fun hmem_q ↦ ?_
  have h2_mem_q : (2 : 𝓞 F) ∈ q := by
    have hmul_inv := q.mul_mem_right ((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F) hmem_q
    rwa [mul_assoc, Units.mul_inv, mul_one] at hmul_inv
  have h2_mem_p : (2 : ℤ) ∈ Ideal.span {(p : ℤ)} :=
    (Ideal.mem_of_liesOver q (Ideal.span {(p : ℤ)}) (2 : ℤ)).mpr (by simpa using h2_mem_q)
  rw [Ideal.mem_span_singleton] at h2_mem_p
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2_mem_p) |>.resolve_left hp.ne_one)

private lemma exists_quadraticSubfield_unramified_of_odd_prime
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdegK : finrank ℚ K = 4)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ F ∈ quadraticSubfields ℚ K, Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
  obtain ⟨n, a, root, hsf, hroot, hindep, _, hfin⟩ :=
    exists_squarefree_root_adjoin_range_eq_top hexp
  have hn : n = 2 := by
    rw [hdegK] at hfin; rcases n with _ | _ | _ | m <;> try norm_num at hfin; try rfl
    have : 8 ≤ 2 ^ (m + 3) := by rw [pow_add]; norm_num [Nat.one_le_pow]
    omega
  subst hn
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2) |>.intCast
  have hmk_sub : ∀ {d : ℤ} {r : K}, Squarefree d → r ^ 2 = algebraMap ℚ K (d : ℚ) →
      ¬ IsSquare d → ¬ (p : ℤ) ∣ d →
      ∃ F ∈ quadraticSubfields ℚ K, Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) :=
    fun {d r} hsfd hr hnsq hndvd ↦ by
      have hrZ : r ^ 2 = algebraMap ℤ K d := by rw [hr, IsScalarTower.algebraMap_apply ℤ ℚ K]; simp
      refine ⟨adjoin ℚ {r}, (mem_quadraticSubfields_iff _).mpr
        (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr
          (Rat.isSquare_intCast_iff.not.mpr hnsq)), ?_⟩
      have hram := (mem_ramifiedPrimes_adjoin_iff_dvd_fundamentalDiscriminant hsfd hrZ hp).not
      simp only [NumberField.mem_ramifiedPrimes_iff, hp, true_and, not_not,
        dvd_fundamentalDiscriminant_iff hcop] at hram
      exact hram.mpr hndvd
  by_cases h0 : ¬ (p : ℤ) ∣ a 0
  · exact hmk_sub (hsf 0) (hroot 0) (by simpa using hindep {0} (by simp)) h0
  · push Not at h0
    by_cases h1 : ¬ (p : ℤ) ∣ a 1
    · exact hmk_sub (hsf 1) (hroot 1) (by simpa using hindep {1} (by simp)) h1
    · push Not at h1; obtain ⟨m0, hm0⟩ := h0; obtain ⟨m1, hm1⟩ := h1
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hm0_ndvd : ¬ (p : ℤ) ∣ m0 := fun ⟨k, hk⟩ ↦
        absurd (hsf 0 (p : ℤ) ⟨k, by rw [hm0, hk]; ring⟩) hp_int.not_isUnit
      have hm1_ndvd : ¬ (p : ℤ) ∣ m1 := fun ⟨k, hk⟩ ↦
        absurd (hsf 1 (p : ℤ) ⟨k, by rw [hm1, hk]; ring⟩) hp_int.not_isUnit
      obtain ⟨e, c, hce', hsfc⟩ := exists_sq_mul_squarefree (m0 * m1)
      have hce : m0 * m1 = c * e ^ 2 := by rw [← hce', mul_comm]
      have he0 : e ≠ 0 := fun h ↦ by
        rw [h, zero_pow two_ne_zero, mul_zero] at hce
        exact mul_ne_zero (fun h0 ↦ (hsf 0).ne_zero (by rw [hm0, h0, mul_zero]))
          (fun h1 ↦ (hsf 1).ne_zero (by rw [hm1, h1, mul_zero])) hce
      have hp_ndvd_c : ¬ (p : ℤ) ∣ c := fun hpc ↦
        hp_int.not_dvd_mul hm0_ndvd hm1_ndvd (hce ▸ dvd_mul_of_dvd_left hpc _)
      have hp0_Q : ((p * e : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) he0
      let z : K := algebraMap ℚ K (((p * e : ℤ) : ℚ)⁻¹) * (root 0 * root 1)
      have hz_sq_Q : z ^ 2 = algebraMap ℚ K (c : ℚ) := by
        have hrat : (((p * e : ℤ) : ℚ)⁻¹) ^ 2 * ((a 0 : ℚ) * (a 1 : ℚ)) = (c : ℚ) := by
          have hprodQ : (a 0 : ℚ) * (a 1 : ℚ) = (c : ℚ) * ((p * e : ℤ) : ℚ) ^ 2 := by
            exact_mod_cast (by rw [hm0, hm1]; linear_combination p ^ 2 * hce :
              a 0 * a 1 = c * (p * e) ^ 2)
          field_simp; linear_combination hprodQ
        calc z ^ 2 = algebraMap ℚ K ((((p * e : ℤ) : ℚ)⁻¹) ^ 2) * (root 0 ^ 2 * root 1 ^ 2) := by
              dsimp only [z]; rw [map_pow]; ring
          _ = algebraMap ℚ K ((((p * e : ℤ) : ℚ)⁻¹) ^ 2 * ((a 0 : ℚ) * (a 1 : ℚ))) := by
              rw [hroot 0, hroot 1, map_mul, map_mul]
          _ = algebraMap ℚ K (c : ℚ) := by rw [hrat]
      have hnsqc : ¬ IsSquare c := fun ⟨r, hr⟩ ↦ hindep {0, 1} (by simp) <| by
        rw [Finset.prod_pair (by decide), hm0, hm1]
        exact ⟨p * e * r, by linear_combination p ^ 2 * hce + (p * e) ^ 2 * hr⟩
      exact hmk_sub hsfc hz_sq_Q hnsqc hp_ndvd_c

private lemma isUnramifiedIn_of_quadratic_unramified {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) {p : ℕ}
    (hunrF : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}))
    (hunrK : ∀ (q : Ideal (𝓞 F)) [q.IsPrime], q.LiesOver (Ideal.span {(p : ℤ)}) →
      Algebra.IsUnramifiedIn (𝓞 K) q) :
    Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hunrF ⊢
  intro P hP hPp; let _ := hP; let _ := hPp; let q : Ideal (𝓞 F) := P.under (𝓞 F)
  have _ : q.IsPrime := Ideal.IsPrime.under (𝓞 F) P
  have hqp : q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by rw [hPp.over, Ideal.under_under]⟩
  rw [Ideal.ramificationIdx_tower (R := ℤ) q P, hunrF q hqp,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp (hunrK q hqp) P ⟨rfl⟩, mul_one]

private lemma exists_pos_fundUnit_of_isTotallyReal {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (F : IntermediateField ℚ K) (hF : finrank ℚ F = 2) (w₀ : InfinitePlace K) :
    ∃ ε : (𝓞 F)ˣ, Subgroup.closure {ε} ⊔ torsion F = ⊤ ∧
      0 < InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w₀) (F.val (ε : F)) := by
  let _ : IsTotallyReal F := IsTotallyReal.of_algebra F K
  obtain ⟨vF⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨u, hu⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one
    (NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hF (IsTotallyReal.isReal vF))
  set φ₀ : K →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w₀)
  have hne0 : φ₀ (F.val (u : F)) ≠ 0 := fun h0 ↦ by
    have hu0 : (u : F) = 0 := F.val.injective (φ₀.injective (by simp at h0))
    exact Units.ne_zero u (RingOfIntegers.coe_injective (by simp at hu0))
  have hneg1_tors : (-1 : (𝓞 F)ˣ) ∈ torsion F :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩
  rcases lt_trichotomy 0 (φ₀ (F.val (u : F))) with hpos | heq | hneg
  · exact ⟨u, hu, hpos⟩
  · exact absurd heq.symm hne0
  · refine ⟨-u, ?_, ?_⟩
    · rw [← hu]; refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rw [Subgroup.closure_le, Set.singleton_subset_iff, neg_eq_neg_one_mul]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hneg1_tors)
          (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))
      · rw [Subgroup.closure_le, Set.singleton_subset_iff]
        have hprod := Subgroup.mul_mem _ (Subgroup.mem_sup_right hneg1_tors)
          (Subgroup.mem_sup_left (Subgroup.subset_closure rfl) : -u ∈ Subgroup.closure {-u} ⊔ _)
        rwa [neg_one_mul, neg_neg] at hprod
    · rw [show F.val ((-u : (𝓞 F)ˣ) : F) = -F.val (u : F) by
        rw [neg_eq_neg_one_mul, NumberField.Units.coe_mul, NumberField.Units.coe_neg_one,
          map_mul, map_neg, map_one, neg_one_mul], map_neg]
      linarith

/-- **Kubota's sharp biquadratic unit-index bound (totally real signature):** $Q(K) \mid 4$ when
$K$ is totally real of degree $4$ (excluding $Q(K) = 8$). -/
theorem unitIndex_dvd_four_of_isTotallyReal_of_finrank_eq_four
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyReal K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4) : unitIndex K ∣ 4 := by
  classical
  have hrK : rank K = 3 := by
    have := NumberField.Units.rank_add_nrComplexPlaces_add_one K
    have := IsTotallyReal.nrComplexPlaces_eq_zero (K := K); omega
  have h2pow : ∀ u : (𝓞 K)ˣ, u ^ 2 ∈ subfieldUnitSubgroup K ⊔ torsion K := fun u ↦
    Subgroup.mem_sup_left
      (pow_mem_subfieldUnitSubgroup hexp (n := 2) (by omega) (by rw [hdeg]; norm_num) u)
  obtain ⟨hdvd8, heq8_imp⟩ := unitIndex_dvd_and_eq_iff_pow_mem two_pos h2pow
  rw [hrK] at hdvd8 heq8_imp
  have hne8 : unitIndex K ≠ 8 := fun hQ8 ↦ by
    have hsurj := heq8_imp hQ8
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    set φ₀ : K →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w₀)
    have hexists_η : ∀ F ∈ quadraticSubfields ℚ K, ∃ (ε : (𝓞 F)ˣ) (η : (𝓞 K)ˣ),
        Subgroup.closure {ε} ⊔ torsion F = ⊤ ∧ (η ^ 2 : (𝓞 K)ˣ) = subfieldUnitHom F ε :=
      fun F hF ↦ by
        have hF_deg : finrank ℚ F = 2 := (mem_quadraticSubfields_iff F).mp hF
        obtain ⟨ε, hε_gen, hε_pos⟩ := exists_pos_fundUnit_of_isTotallyReal F hF_deg w₀
        obtain ⟨η, ζ, hηζ⟩ := hsurj (subfieldUnitHom F ε)
          (subfieldUnitHom_mem_subfieldUnitSubgroup hF ε)
        have hη0 : φ₀ ((η : 𝓞 K) : K) ≠ 0 := fun h0 ↦
          Units.ne_zero η (RingOfIntegers.coe_injective (φ₀.injective (by simp at h0)))
        have hη_sq_pos : 0 < φ₀ ((η : 𝓞 K) : K) ^ 2 := sq_pos_of_ne_zero hη0
        rcases NumberField.Units.torsion_eq_one_or_neg_one_of_nrRealPlaces_pos
          (by rw [← IsTotallyReal.finrank K, hdeg]; omega) ζ with hζ1 | hζ_neg1
        · rw [hζ1, one_mul] at hηζ; exact ⟨ε, η, hε_gen, hηζ.symm⟩
        · exfalso
          have hcoe_eq : ((subfieldUnitHom F ε : (𝓞 K)ˣ) : K) = ((-1 * η ^ 2 : (𝓞 K)ˣ) : K) := by
            rw [hηζ, hζ_neg1]
          rw [coe_subfieldUnitHom, NumberField.Units.coe_mul, NumberField.Units.coe_neg_one,
            NumberField.Units.coe_pow] at hcoe_eq
          have hval := congrArg φ₀ hcoe_eq
          rw [map_mul, map_neg, map_one, map_pow, neg_one_mul] at hval; linarith
    have hunrK_odd : ∀ (p : ℕ), p.Prime → p ≠ 2 →
        Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := fun p hp hp2 ↦ by
      obtain ⟨F, hF_mem, hunrF⟩ := exists_quadraticSubfield_unramified_of_odd_prime hexp hdeg hp hp2
      obtain ⟨ε, η, hε_gen, hsq⟩ := hexists_η F hF_mem
      exact isUnramifiedIn_of_quadratic_unramified F hunrF fun q _ hqp ↦
        isUnramifiedIn_odd_of_sq_eq_fundUnit hdeg F ((mem_quadraticSubfields_iff F).mp hF_mem)
          ε hε_gen η hsq hp hp2 q
    have hdiscr_prod := discr_eq_prod_quadraticSubfields hexp
    have hall_eight : ∀ F ∈ quadraticSubfields ℚ K, NumberField.discr F = 8 := fun F hF ↦ by
      have hF_deg : finrank ℚ F = 2 := (mem_quadraticSubfields_iff F).mp hF
      have hposF : 0 < NumberField.discr F :=
        (isTotallyReal_iff_forall_discr_pos hexp).mp ‹IsTotallyReal K› F hF
      have hne1F : NumberField.discr F ≠ 1 := fun h1 ↦ by
        obtain ⟨p, hp_mem⟩ := (NumberField.ramifiedPrimes_nonempty_iff (K := F)).mpr (by omega)
        have hp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hp_mem
        have hp_dvd := (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mp hp_mem
        rw [h1] at hp_dvd
        exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp (by simpa using hp_dvd)))
      have _ : Algebra.IsQuadraticExtension ℚ F := ⟨hF_deg⟩
      refine eq_eight_of_isFundamentalDiscr_pos_of_no_odd_prime
        (NumberField.QuadraticField.isFundamentalDiscr_discr F) hne1F hposF
        fun p hp hp2 hp_dvd_F ↦ ?_
      have hp_dvd_K : (p : ℤ) ∣ NumberField.discr K :=
        hdiscr_prod ▸ dvd_trans hp_dvd_F (Finset.dvd_prod_of_mem _ hF)
      have hramK := (NumberField.mem_ramifiedPrimes_iff_dvd_discr (K := K) hp).mpr hp_dvd_K
      exact (NumberField.mem_ramifiedPrimes_iff.mp hramK).2 (hunrK_odd p hp hp2)
    have : (quadraticSubfields ℚ K).card = 3 := by rw [card_quadraticSubfields hexp, hdeg]
    have : (quadraticSubfields ℚ K).card ≤ 1 := Finset.card_le_one_iff.mpr fun {F₁ F₂} h₁ h₂ ↦
      eq_of_discr_eq_eight ((mem_quadraticSubfields_iff F₁).mp h₁)
        ((mem_quadraticSubfields_iff F₂).mp h₂) (hall_eight F₁ h₁) (hall_eight F₂ h₂)
    omega
  have hpos := unitIndex_pos hexp
  rw [show 2 ^ 3 = 8 from rfl] at hdvd8; obtain ⟨k, hk⟩ := hdvd8
  have hk_le : k ≤ 8 := by nlinarith
  rcases (by interval_cases k <;> omega : unitIndex K = 1 ∨ unitIndex K = 2 ∨ unitIndex K = 4) with
    h | h | h <;> simp [h]

/-- **Kubota's sharp biquadratic unit-index bound (totally real `Finset` form):**
$Q(K) \in \{1, 2, 4\}$ when $K$ is totally real of degree $4$. -/
theorem unitIndex_mem_finset_of_isTotallyReal_of_finrank_eq_four
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyReal K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4) :
    unitIndex K ∈ ({1, 2, 4} : Finset ℕ) := by
  have hpos := unitIndex_pos hexp
  obtain ⟨k, hk⟩ := unitIndex_dvd_four_of_isTotallyReal_of_finrank_eq_four hexp hdeg
  have hk_le : k ≤ 4 := by nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton]; interval_cases k <;> omega

/-- Active `[Nontrivial]` imaginary biquadratic witness (`\mathbb{Q}(i, \sqrt{2})`) with
$Q(K) \in \{1, 2\}$ and $Q(K) R(K) = 2 \prod_{F \in \mathcal{Q}(K)} R(F)$. -/
theorem exists_totallyComplex_biquadratic_unitIndex_witness :
    ∃ (K : IntermediateField ℚ ℂ) (hfd : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K),
      let _ : NumberField K := { to_finiteDimensional := hfd }; have := hgal
      Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧ finrank ℚ K = 4 ∧ IsTotallyComplex K ∧ rank K = 1 ∧
      unitIndex K ∈ ({1, 2} : Finset ℕ) ∧
      (unitIndex K : ℝ) * regulator K = 2 * ∏ F ∈ quadraticSubfields ℚ K, regulator F := by
  obtain ⟨K, hfd, hgal, hexp, hdeg, hcomp, -, hrank, -⟩ :=
    exists_biquadratic_shared_ramification_witness
  let _ : NumberField K := { to_finiteDimensional := hfd }; let _ := hgal; let _ := hcomp
  have hreg := unitIndex_mul_regulator_of_isTotallyComplex hexp (n := 2) (by omega)
    (by rw [hdeg]; norm_num)
  exact ⟨K, hfd, hgal, hexp, hdeg, hcomp, hrank,
    unitIndex_mem_finset_of_isTotallyComplex_of_finrank_eq_four hexp hdeg,
    by norm_num at hreg; exact hreg⟩

/-- Active `[Nontrivial]` totally real biquadratic witness (`\mathbb{Q}(\sqrt{2}, \sqrt{3})
\subseteq \mathbb{R}`) satisfying $Q_{\mathrm{full}}(K) = Q(K) \in \{1, 2, 4\}$ and
$Q(K) R(K) = 4 \prod_{F \in \mathcal{Q}(K)} R(F)$. -/
theorem exists_totallyReal_biquadratic_unitIndex_witness :
    ∃ (K : IntermediateField ℚ ℝ) (hfd : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K),
      let _ : NumberField K := { to_finiteDimensional := hfd }; have := hgal
      Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧ finrank ℚ K = 4 ∧ IsTotallyReal K ∧ rank K = 3 ∧
      fullUnitIndex K = unitIndex K ∧ unitIndex K ∈ ({1, 2, 4} : Finset ℕ) ∧
      (unitIndex K : ℝ) * regulator K = 4 * ∏ F ∈ quadraticSubfields ℚ K, regulator F := by
  obtain ⟨K, hfd, hgal, hexp, hdeg, hreal, -, hrank, -, -⟩ :=
    exists_totallyReal_biquadratic_witness
  let _ : NumberField K := { to_finiteDimensional := hfd }; let _ := hgal; let _ := hreal
  have hreg := unitIndex_mul_regulator_of_isTotallyReal hexp (n := 2) (by omega)
    (by rw [hdeg]; norm_num)
  exact ⟨K, hfd, hgal, hexp, hdeg, hreal, hrank,
    fullUnitIndex_eq_unitIndex_of_isTotallyReal hexp (by omega),
    unitIndex_mem_finset_of_isTotallyReal_of_finrank_eq_four hexp hdeg,
    by norm_num at hreg; exact hreg⟩

end KubotaBiquadraticBounds

end TauCeti.Multiquadratic
