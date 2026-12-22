/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.IntegralClosure.Ideal
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer

/-!
# Integral Closure of Ideals over Prüfer, Valuation, and Principal Ideal Domains

This module develops closure and structural results for the integral closure of ideals
`Ideal.integralClosureIdeal` over Prüfer domains (`IsPruferDomain`), valuation domains
(`ValuationRing`), and integrally closed principal ideal domains (`IsPrincipalIdealRing` +
`IsIntegrallyClosed`).

## Main declarations

* `Ideal.integralClosureIdeal_eq_of_le_of_le_integralClosureIdeal`: equality
  `J.integralClosureIdeal = I.integralClosureIdeal` for any `I ≤ J ≤ I.integralClosureIdeal`
  over an arbitrary commutative ring.
* `Ideal.isIntegrallyClosedIdeal_bot_of_isReduced`,
  `Ideal.integralClosureIdeal_bot_of_isReduced`: over a reduced commutative ring, the zero ideal
  `⊥` is integrally closed (`(⊥ : Ideal R).integralClosureIdeal = ⊥`).
* `Ideal.isIntegrallyClosedIdeal_of_isPruferDomain`, `IsPruferDomain.isIntegrallyClosedIdeal`,
  `Ideal.isNormalIdeal_of_isPruferDomain`, `Ideal.isAsymptoticallyNormal_of_isPruferDomain`,
  `IsPruferDomain.iff_forall_isIntegrallyClosedIdeal`: every ideal (and hence every power) over a
  Prüfer domain is integrally closed, and an integral domain is a Prüfer domain if and only if
  every ideal of the domain is integrally closed.
* `Ideal.isIntegrallyClosedIdeal_of_valuationRing`, `ValuationRing.isIntegrallyClosedIdeal`:
  every ideal of a valuation domain is integrally closed.
* `Ideal.isIntegrallyClosedIdeal_of_isPrincipalIdealRing`: elementary proof via
  `Submodule.IsPrincipal` and `Ideal.isIntegrallyClosedIdeal_span_singleton` that every ideal of
  an integrally closed principal ideal domain is integrally closed.
* `Int.isIntegrallyClosedIdeal`, `Ideal.isIntegrallyClosedIdeal_span_six_int`,
  `Polynomial.rat_isIntegrallyClosedIdeal`,
  `HahnSeries.isIntegrallyClosedIdeal_valuation_integer_rat`,
  `Ideal.not_isIntegrallyClosedIdeal_span_X_sq_mvPolynomial`,
  `MvPolynomial.isIntegrallyClosed_and_not_isIntegrallyClosedIdeal_span_X_sq`,
  `Ideal.not_isReduced_and_not_isIntegrallyClosedIdeal_bot_zmod_four`: positive witnesses over
  `ℤ`, `ℚ[X]`, and the non-Noetherian valuation ring `(HahnSeries.valuation ℚ ℚ).integer`, and
  sharpness witnesses over `MvPolynomial (Fin 2) ℚ` and `ZMod 4` (reusing
  `Ideal.not_isIntegrallyClosedIdeal_monomialSquareIdeal` and re-exporting
  `Ideal.not_isIntegrallyClosedIdeal_bot_zmod_four` from
  `PaperLib.RingTheory.Filtration.IntegralClosure`).

## References

* Darij Grinberg, *Powers of matrices with all principal minors equal to 1*, arXiv:2606.28976
  (2026) (source licensed under CC0 1.0).
-/

public section

open scoped nonZeroDivisors

namespace Ideal

/-! ### Intermediate closure stability and reduced zero-ideal closure -/

section BasicClosure

variable {R : Type*} [CommRing R]

/-- If `I ≤ J` and `J ≤ I.integralClosureIdeal`, then `J` and `I` have the same integral
closure: `J.integralClosureIdeal = I.integralClosureIdeal`. -/
theorem integralClosureIdeal_eq_of_le_of_le_integralClosureIdeal {I J : Ideal R}
    (hIJ : I ≤ J) (hJI : J ≤ I.integralClosureIdeal) :
    J.integralClosureIdeal = I.integralClosureIdeal :=
  le_antisymm ((integralClosureIdeal_mono hJI).trans_eq (integralClosureIdeal_idem I))
    (integralClosureIdeal_mono hIJ)

/-- Over a reduced commutative ring `R`, the zero ideal `⊥` is integrally closed. -/
theorem isIntegrallyClosedIdeal_bot_of_isReduced [IsReduced R] :
    (⊥ : Ideal R).IsIntegrallyClosedIdeal :=
  isIntegrallyClosedIdeal_bot_iff.mpr inferInstance

/-- Over a reduced commutative ring `R`, `(⊥ : Ideal R).integralClosureIdeal = ⊥`. -/
theorem integralClosureIdeal_bot_of_isReduced [IsReduced R] :
    (⊥ : Ideal R).integralClosureIdeal = ⊥ :=
  isIntegrallyClosedIdeal_bot_of_isReduced.integralClosureIdeal_eq

end BasicClosure

/-! ### Integrally closed ideals over Prüfer domains -/

section PruferDomains

private lemma exists_finset_subset_mem_span_pow {R : Type*} [CommRing R] {I : Ideal R} :
    ∀ {m : ℕ} {c : R}, c ∈ I ^ m →
      ∃ S : Finset R, (S : Set R) ⊆ I ∧ c ∈ Ideal.span (S : Set R) ^ m := by
  intro m
  induction m with
  | zero =>
    intro c _
    exact ⟨∅, by simp only [Finset.coe_empty, Set.empty_subset],
      by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  | succ m ih =>
    intro c hc
    classical
    rw [pow_succ'] at hc
    refine Submodule.mul_induction_on hc (fun r hr s hs ↦ ?_) (fun s₁ s₂ ih₁ ih₂ ↦ ?_)
    · obtain ⟨S₀, hS₀I, hsS₀⟩ := ih hs
      refine ⟨insert r S₀, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS₀
        · exact hr
        · exact hS₀I hxS₀
      · rw [pow_succ']
        have hr_mem : r ∈ Ideal.span ((insert r S₀ : Finset R) : Set R) :=
          Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self r S₀))
        have hS₀_le : Ideal.span (S₀ : Set R) ≤ Ideal.span ((insert r S₀ : Finset R) : Set R) :=
          Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert r S₀))
        exact Ideal.mul_mem_mul hr_mem (Ideal.pow_right_mono hS₀_le m hsS₀)
    · obtain ⟨S₁, hS₁I, hs₁⟩ := ih₁
      obtain ⟨S₂, hS₂I, hs₂⟩ := ih₂
      refine ⟨S₁ ∪ S₂, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₁ | hx₂
        · exact hS₁I hx₁
        · exact hS₂I hx₂
      · have h₁ : Ideal.span (S₁ : Set R) ≤ Ideal.span ((S₁ ∪ S₂ : Finset R) : Set R) :=
          Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
        have h₂ : Ideal.span (S₂ : Set R) ≤ Ideal.span ((S₁ ∪ S₂ : Finset R) : Set R) :=
          Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
        exact add_mem (Ideal.pow_right_mono h₁ (m + 1) hs₁)
          (Ideal.pow_right_mono h₂ (m + 1) hs₂)

private lemma sup_pow_succ_le_mul_sup_pow_succ {R : Type*} [CommRing R] (A B : Ideal R)
    (k : ℕ) : (A ⊔ B) ^ (k + 1) ≤ A * (A ⊔ B) ^ k ⊔ B ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, mul_one, le_refl]
  | succ k ih =>
    calc
      (A ⊔ B) ^ (k + 2) = (A ⊔ B) ^ (k + 1) * (A ⊔ B) := pow_succ (A ⊔ B) (k + 1)
      _ ≤ (A * (A ⊔ B) ^ k ⊔ B ^ (k + 1)) * (A ⊔ B) := Ideal.mul_mono_left ih
      _ = (A * (A ⊔ B) ^ k) * (A ⊔ B) ⊔ B ^ (k + 1) * (A ⊔ B) := Submodule.sup_mul _ _ _
      _ = A * (A ⊔ B) ^ (k + 1) ⊔ (B ^ (k + 1) * A ⊔ B ^ (k + 1) * B) := by
          rw [mul_assoc, ← pow_succ, Submodule.mul_sup]
      _ ≤ A * (A ⊔ B) ^ (k + 1) ⊔ B ^ (k + 2) := by
          refine sup_le le_sup_left (sup_le ?_ ?_)
          · rw [mul_comm (B ^ (k + 1)) A]
            exact le_trans (Ideal.mul_mono_right (Ideal.pow_right_mono le_sup_right (k + 1)))
              le_sup_left
          · rw [← pow_succ]
            exact le_sup_right

/-- Every ideal `I` of a Prüfer domain `R` is integrally closed (`I.IsIntegrallyClosedIdeal`). -/
theorem isIntegrallyClosedIdeal_of_isPruferDomain {R : Type*} [CommRing R] [IsDomain R]
    [IsPruferDomain R] (I : Ideal R) : I.IsIntegrallyClosedIdeal := by
  classical
  rw [isIntegrallyClosedIdeal_iff_le]
  intro x hx
  obtain ⟨n, a, ha, heq⟩ :=
    (isIntegralOverIdeal_iff I x).mp ((mem_integralClosureIdeal_iff_isIntegralOverIdeal I x).mp hx)
  choose S hSI haS using fun k : Fin (n + 1) ↦
    exists_finset_subset_mem_span_pow (ha k.val (Nat.lt_succ_iff.mp k.isLt))
  let T : Finset R := Finset.univ.biUnion S
  have hTI : (T : Set R) ⊆ I := by
    intro r hr
    obtain ⟨k, -, hrk⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hr)
    exact hSI k hrk
  let J : Ideal R := Ideal.span (T : Set R)
  have hJI : J ≤ I := Ideal.span_le.mpr hTI
  have hJfg : J.FG := ⟨T, rfl⟩
  have haJ : ∀ k ≤ n, a k ∈ J ^ (k + 1) := by
    intro k hk
    let k' : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hSk : Ideal.span (S k' : Set R) ≤ J :=
      Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S (Finset.mem_univ k')))
    exact Ideal.pow_right_mono hSk (k + 1) (haS k')
  by_cases hJbot : J = ⊥
  · have ha0 : ∀ k ∈ Finset.range (n + 1), a k = 0 := by
      intro k hk
      have hak := haJ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [hJbot, Ideal.bot_pow (Nat.succ_ne_zero k), Ideal.mem_bot] at hak
      exact hak
    have hsum0 : ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [ha0 k hk, zero_mul]
    rw [hsum0, add_zero] at heq
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero heq
    rw [hx0]
    exact I.zero_mem
  · let L : Ideal R := J ⊔ Ideal.span {x}
    have hLfg : L.FG := Submodule.FG.sup hJfg (Submodule.fg_span_singleton x)
    have hLne : L ≠ ⊥ := fun h ↦ hJbot (le_bot_iff.mp (h ▸ le_sup_left))
    have hxpow_mem : x ^ (n + 1) ∈ J * L ^ n := by
      rw [eq_neg_of_add_eq_zero_left heq]
      refine neg_mem (Submodule.sum_mem _ fun k hk ↦ ?_)
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hak : a k ∈ J * L ^ k := by
        have hmem := haJ k hkle
        rw [pow_succ'] at hmem
        exact Ideal.mul_mono_right (Ideal.pow_right_mono le_sup_left k) hmem
      have hxnk : x ^ (n - k) ∈ L ^ (n - k) :=
        Ideal.pow_mem_pow (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)) (n - k)
      have hmul := Ideal.mul_mem_mul hak hxnk
      have hidx : k + (n - k) = n := by omega
      rwa [mul_assoc, ← pow_add, hidx] at hmul
    have hpow_le : L ^ (n + 1) ≤ J * L ^ n := by
      refine (sup_pow_succ_le_mul_sup_pow_succ J (Ideal.span {x}) n).trans (sup_le le_rfl ?_)
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hxpow_mem
    have hpow_eq : L ^ (n + 1) = J * L ^ n :=
      le_antisymm hpow_le (Ideal.mul_mono_left le_sup_left |>.trans_eq (pow_succ' L n).symm)
    let LF : FractionalIdeal R⁰ (FractionRing R) := L
    let JF : FractionalIdeal R⁰ (FractionRing R) := J
    have hF_eq : LF * LF ^ n = JF * LF ^ n := by
      rw [← pow_succ', ← FractionalIdeal.coeIdeal_pow, ← FractionalIdeal.coeIdeal_pow,
        ← FractionalIdeal.coeIdeal_mul, hpow_eq]
    have hLF_unit : IsUnit LF := IsPruferDomain.isUnit_coeIdeal hLfg hLne
    have hLFn_unit : IsUnit (LF ^ n) := hLF_unit.pow n
    have hL_eq_J_frac : LF = JF := hLFn_unit.mul_right_cancel hF_eq
    have hL_eq_J : L = J := FractionalIdeal.coeIdeal_injective hL_eq_J_frac
    have hxJ : x ∈ J := hL_eq_J ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)
    exact hJI hxJ

/-- Every ideal `I` of a Prüfer domain `R` is a normal ideal (`I.IsNormalIdeal`). -/
theorem isNormalIdeal_of_isPruferDomain {R : Type*} [CommRing R] [IsDomain R]
    [IsPruferDomain R] (I : Ideal R) : I.IsNormalIdeal where
  pow_isIntegrallyClosedIdeal n _ := isIntegrallyClosedIdeal_of_isPruferDomain (I ^ n)

/-- Every ideal `I` of a Prüfer domain `R` is asymptotically normal (`I.IsAsymptoticallyNormal`).
-/
theorem isAsymptoticallyNormal_of_isPruferDomain {R : Type*} [CommRing R] [IsDomain R]
    [IsPruferDomain R] (I : Ideal R) : I.IsAsymptoticallyNormal :=
  have := isNormalIdeal_of_isPruferDomain I
  IsNormalIdeal.isAsymptoticallyNormal

/-- Every ideal `I` of a valuation domain `R` is integrally closed (`I.IsIntegrallyClosedIdeal`).
-/
theorem isIntegrallyClosedIdeal_of_valuationRing {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] (I : Ideal R) : I.IsIntegrallyClosedIdeal :=
  have : IsPruferDomain R := IsBezout.toIsPruferDomain
  isIntegrallyClosedIdeal_of_isPruferDomain I

/-- Elementary characterization for principal ideal domains: every ideal `I` of an integrally
closed principal ideal domain `R` is integrally closed. -/
theorem isIntegrallyClosedIdeal_of_isPrincipalIdealRing {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [IsIntegrallyClosed R] (I : Ideal R) :
    I.IsIntegrallyClosedIdeal := by
  have hprinc : I.IsPrincipal := IsPrincipalIdealRing.principal I
  obtain ⟨a, rfl⟩ := hprinc.principal
  exact isIntegrallyClosedIdeal_span_singleton a

end PruferDomains

end Ideal

section DotNotationAndCharacterization

/-- Over a Prüfer domain `R`, every ideal `I : Ideal R` is integrally closed. -/
theorem IsPruferDomain.isIntegrallyClosedIdeal {R : Type*} [CommRing R] [IsDomain R]
    [IsPruferDomain R] (I : Ideal R) : I.IsIntegrallyClosedIdeal :=
  Ideal.isIntegrallyClosedIdeal_of_isPruferDomain I

/-- Over a valuation domain `V`, every ideal `I : Ideal V` is integrally closed. -/
theorem ValuationRing.isIntegrallyClosedIdeal {V : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] (I : Ideal V) : I.IsIntegrallyClosedIdeal :=
  Ideal.isIntegrallyClosedIdeal_of_valuationRing I

private lemma isIntegrallyClosed_of_forall_span_singleton_isIntegrallyClosedIdeal
    {R : Type*} [CommRing R] [IsDomain R]
    (h : ∀ a : R, (Ideal.span {a}).IsIntegrallyClosedIdeal) : IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr fun {x} hx ↦ ?_
  let K := FractionRing R
  obtain ⟨a, b, hb0, hx_eq⟩ := IsFractionRing.div_surjective (A := R) x
  have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb0
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hbne
  obtain ⟨P, hPmonic, hPeval⟩ := hx
  have hm0 : P.natDegree ≠ 0 := by
    intro hm
    have hP1 : P = 1 := hPmonic.natDegree_eq_zero.mp hm
    rw [hP1, Polynomial.eval₂_one] at hPeval
    exact one_ne_zero hPeval
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hlead : P.coeff (n + 1) = 1 := by
    have h := hPmonic.coeff_natDegree
    rwa [hn] at h
  have heq : a ^ (n + 1) +
      ∑ k ∈ Finset.range (n + 1), (P.coeff (n - k) * b ^ (k + 1)) * a ^ (n - k) = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, map_add, map_pow, map_sum]
    have hmul : Polynomial.eval₂ (algebraMap R K) x P * algebraMap R K b ^ (n + 1) = 0 := by
      rw [hPeval, zero_mul]
    rw [Polynomial.eval₂_eq_sum_range, hn, Nat.succ_eq_add_one, Finset.sum_range_succ,
      hlead, map_one, one_mul, ← hx_eq, add_mul, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hbK), Finset.sum_mul, add_comm] at hmul
    rw [← hmul]
    congr 1
    rw [← Finset.sum_range_reflect
      (fun j ↦ algebraMap R K (P.coeff j) * (algebraMap R K a / algebraMap R K b) ^ j *
        algebraMap R K b ^ (n + 1)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx1 : n + 1 - 1 - k = n - k := rfl
    have hpowb : algebraMap R K b ^ (n + 1) =
        algebraMap R K b ^ (k + 1) * algebraMap R K b ^ (n - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hidx1, div_pow, hpowb, map_mul, map_mul, map_pow, map_pow]
    have hbk : algebraMap R K b ^ (n - k) ≠ 0 := pow_ne_zero _ hbK
    field_simp [hbk]
  have ha_mem : a ∈ Ideal.span {b} := by
    rw [← (h b).integralClosureIdeal_eq, Ideal.mem_integralClosureIdeal_iff_isIntegralOverIdeal,
      Ideal.isIntegralOverIdeal_iff]
    refine ⟨n, fun k ↦ P.coeff (n - k) * b ^ (k + 1), fun k _ ↦ ?_, heq⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨P.coeff (n - k), mul_comm _ _⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha_mem
  refine ⟨c, ?_⟩
  rw [← hx_eq, hc, map_mul, mul_div_cancel_left₀ _ hbK]

private lemma localization_dvd_total_of_forall_isIntegrallyClosedIdeal
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (h : ∀ I : Ideal R, I.IsIntegrallyClosedIdeal)
    (P : Ideal R) [P.IsPrime] (a b : R) :
    algebraMap R (Localization.AtPrime P) a ∣ algebraMap R (Localization.AtPrime P) b ∨
      algebraMap R (Localization.AtPrime P) b ∣ algebraMap R (Localization.AtPrime P) a := by
  let V := Localization.AtPrime P
  have : IsIntegrallyClosed V := isIntegrallyClosed_of_isLocalization V P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  by_cases ha0 : a = 0
  · right; rw [ha0, map_zero]; exact dvd_zero _
  · by_cases hb0 : b = 0
    · left; rw [hb0, map_zero]; exact dvd_zero _
    · let I : Ideal R := Ideal.span {a ^ 2, b ^ 2}
      have hab_mem : a * b ∈ I.integralClosureIdeal := by
        refine Ideal.pow_mem_pow_imp_mem_integralClosureIdeal (n := 2) (by decide) ?_
        rw [mul_pow, sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have habI : a * b ∈ I := (h I).integralClosureIdeal_eq ▸ hab_mem
      obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp habI
      let a' := algebraMap R V a
      let b' := algebraMap R V b
      let r' := algebraMap R V r
      let s' := algebraMap R V s
      have ha'0 : a' ≠ 0 :=
        (map_ne_zero_iff _ (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors)).mpr ha0
      have hb'0 : b' ≠ 0 :=
        (map_ne_zero_iff _ (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors)).mpr hb0
      have hrs' : a' * b' = r' * a' ^ 2 + s' * b' ^ 2 := by
        have := congrArg (algebraMap R V) hrs
        simpa only [map_mul, map_add, map_pow] using this.symm
      let L := FractionRing V
      let aL := algebraMap V L a'
      let bL := algebraMap V L b'
      let rL := algebraMap V L r'
      let sL := algebraMap V L s'
      have haL0 : aL ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V L)).mpr ha'0
      have hbL0 : bL ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V L)).mpr hb'0
      let t : L := aL / bL
      have ht0 : t ≠ 0 := div_ne_zero haL0 hbL0
      have hrt_sum : rL * t + sL * t⁻¹ = 1 := by
        have hL := congrArg (algebraMap V L) hrs'
        simp only [map_mul, map_add, map_pow] at hL
        dsimp only [t]
        rw [inv_div]
        field_simp [haL0, hbL0]
        linear_combination -hL
      have hmonic_quad : (Polynomial.X ^ 2 + (-Polynomial.X + Polynomial.C (r' * s'))).Monic :=
        Polynomial.monic_X_pow_add <| by
          refine (Polynomial.degree_add_le _ _).trans_lt ?_
          refine max_lt ?_ (Polynomial.degree_C_le.trans_lt (by decide))
          rw [Polynomial.degree_neg]
          exact Polynomial.degree_X_le.trans_lt (by decide)
      have hint_alpha : IsIntegral V (rL * t) := by
        refine ⟨Polynomial.X ^ 2 + (-Polynomial.X + Polynomial.C (r' * s')), hmonic_quad, ?_⟩
        rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_neg, Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul]
        have h1 := congrArg (· * (rL * t)) hrt_sum
        have hmul_rs : (sL * t⁻¹) * (rL * t) = rL * sL := by
          rw [mul_mul_mul_comm, mul_comm sL rL, inv_mul_cancel₀ ht0, mul_one]
        linear_combination h1 - hmul_rs
      have hint_beta : IsIntegral V (sL * t⁻¹) := by
        refine ⟨Polynomial.X ^ 2 + (-Polynomial.X + Polynomial.C (r' * s')), hmonic_quad, ?_⟩
        rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_neg, Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul]
        have h2 := congrArg (· * (sL * t⁻¹)) hrt_sum
        have hmul_rs : (rL * t) * (sL * t⁻¹) = rL * sL := by
          rw [mul_mul_mul_comm, mul_inv_cancel₀ ht0, mul_one]
        linear_combination h2 - hmul_rs
      obtain ⟨α, hα⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_alpha
      obtain ⟨β, hβ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_beta
      have hsum1 : α + β = 1 := by
        apply IsFractionRing.injective V L
        rw [map_add, map_one, hα, hβ, hrt_sum]
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum1 with ⟨uα, huα⟩ | ⟨uβ, huβ⟩
      · left
        refine ⟨↑uα⁻¹ * r', IsFractionRing.injective V L ?_⟩
        have huαL : algebraMap V L (uα : V) = rL * t := by rw [huα, hα]
        have hinv : algebraMap V L (uα⁻¹ : Vˣ) * (rL * t) = 1 := by
          rw [← huαL, ← map_mul, Units.inv_mul, map_one]
        have hmul : aL * (algebraMap V L (uα⁻¹ : Vˣ) * rL) = bL := by
          calc aL * (algebraMap V L (uα⁻¹ : Vˣ) * rL)
              = bL * (t * (algebraMap V L (uα⁻¹ : Vˣ) * rL)) := by
                dsimp only [t]; field_simp [hbL0]
            _ = bL * (algebraMap V L (uα⁻¹ : Vˣ) * (rL * t)) := by ring
            _ = bL * 1 := by rw [hinv]
            _ = bL := mul_one bL
        change algebraMap V L b' = algebraMap V L (a' * (↑uα⁻¹ * r'))
        simpa only [map_mul] using hmul.symm
      · right
        refine ⟨↑uβ⁻¹ * s', IsFractionRing.injective V L ?_⟩
        have huβL : algebraMap V L (uβ : V) = sL * t⁻¹ := by rw [huβ, hβ]
        have hinv : algebraMap V L (uβ⁻¹ : Vˣ) * (sL * t⁻¹) = 1 := by
          rw [← huβL, ← map_mul, Units.inv_mul, map_one]
        have hmul : bL * (algebraMap V L (uβ⁻¹ : Vˣ) * sL) = aL := by
          calc bL * (algebraMap V L (uβ⁻¹ : Vˣ) * sL)
              = aL * (t⁻¹ * (algebraMap V L (uβ⁻¹ : Vˣ) * sL)) := by
                dsimp only [t]; rw [inv_div]; field_simp [haL0]
            _ = aL * (algebraMap V L (uβ⁻¹ : Vˣ) * (sL * t⁻¹)) := by ring
            _ = aL * 1 := by rw [hinv]
            _ = aL := mul_one aL
        change algebraMap V L a' = algebraMap V L (b' * (↑uβ⁻¹ * s'))
        simpa only [map_mul] using hmul.symm

/-- **Prüfer ideal-closure characterization**: an integral domain `R` is a Prüfer domain if and
only if every ideal `I : Ideal R` is integrally closed. -/
theorem IsPruferDomain.iff_forall_isIntegrallyClosedIdeal {R : Type*} [CommRing R] [IsDomain R] :
    IsPruferDomain R ↔ ∀ I : Ideal R, I.IsIntegrallyClosedIdeal := by
  refine ⟨fun _ I ↦ Ideal.isIntegrallyClosedIdeal_of_isPruferDomain I, fun h ↦ ?_⟩
  have : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_forall_span_singleton_isIntegrallyClosedIdeal fun a ↦ h (Ideal.span {a})
  rw [isPruferDomain_iff_forall_prime_valuationRing]
  intro P hP
  let V := Localization.AtPrime P
  rw [ValuationRing.iff_dvd_total]
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨⟨a₁, s₁⟩, hu⟩ := IsLocalization.surj P.primeCompl u
  obtain ⟨⟨a₂, s₂⟩, hv⟩ := IsLocalization.surj P.primeCompl v
  let a : R := a₁ * s₂.val
  let b : R := a₂ * s₁.val
  obtain ⟨w₁, hw₁⟩ := IsLocalization.map_units V s₁
  obtain ⟨w₂, hw₂⟩ := IsLocalization.map_units V s₂
  let w : Vˣ := w₁ * w₂
  have huw : u * ↑w = algebraMap R V a := by
    change u * (↑w₁ * ↑w₂) = algebraMap R V (a₁ * s₂.val)
    rw [← mul_assoc, hw₁, hu, hw₂, map_mul]
  have hvw : v * ↑w = algebraMap R V b := by
    change v * (↑w₁ * ↑w₂) = algebraMap R V (a₂ * s₁.val)
    rw [mul_comm (w₁ : V) ↑w₂, ← mul_assoc, hw₂, hv, hw₁, map_mul]
  rcases localization_dvd_total_of_forall_isIntegrallyClosedIdeal h P a b with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    refine ⟨c, ?_⟩
    rw [← huw, ← hvw] at hc
    calc v = (v * ↑w) * ↑w⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (u * ↑w * c) * ↑w⁻¹ := by rw [hc]
      _ = u * c * (↑w * ↑w⁻¹) := by ring
      _ = u * c := by rw [Units.mul_inv, mul_one]
  · right
    refine ⟨c, ?_⟩
    rw [← huw, ← hvw] at hc
    calc u = (u * ↑w) * ↑w⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (v * ↑w * c) * ↑w⁻¹ := by rw [hc]
      _ = v * c * (↑w * ↑w⁻¹) := by ring
      _ = v * c := by rw [Units.mul_inv, mul_one]

end DotNotationAndCharacterization

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: every ideal `I : Ideal ℤ` is integrally closed. -/
theorem Int.isIntegrallyClosedIdeal (I : Ideal ℤ) : I.IsIntegrallyClosedIdeal :=
  Ideal.isIntegrallyClosedIdeal_of_isPruferDomain I

/-- Positive concrete witness: the composite principal ideal `(6) : Ideal ℤ` is integrally
closed. -/
theorem Ideal.isIntegrallyClosedIdeal_span_six_int :
    (Ideal.span {(6 : ℤ)}).IsIntegrallyClosedIdeal :=
  Int.isIntegrallyClosedIdeal (Ideal.span {(6 : ℤ)})

/-- Positive witness: every ideal `I : Ideal ℚ[X]` over the rational polynomial ring is integrally
closed. -/
theorem Polynomial.rat_isIntegrallyClosedIdeal (I : Ideal (Polynomial ℚ)) :
    I.IsIntegrallyClosedIdeal :=
  Ideal.isIntegrallyClosedIdeal_of_isPrincipalIdealRing I

/-- Positive non-Noetherian witness: every ideal of the rational Hahn-series valuation ring
`(HahnSeries.valuation ℚ ℚ).integer` is integrally closed. -/
theorem HahnSeries.isIntegrallyClosedIdeal_valuation_integer_rat
    (I : Ideal (HahnSeries.valuation ℚ ℚ).integer) : I.IsIntegrallyClosedIdeal :=
  have : IsPruferDomain (HahnSeries.valuation ℚ ℚ).integer :=
    HahnSeries.isPruferDomain_valuation_integer_rat
  Ideal.isIntegrallyClosedIdeal_of_isPruferDomain I

/-- Negative witness over an integrally closed Noetherian UFD: the ideal `(X₀², X₁²)` in
`MvPolynomial (Fin 2) ℚ` is not integrally closed. -/
theorem Ideal.not_isIntegrallyClosedIdeal_span_X_sq_mvPolynomial :
    ¬ (Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 1 ^ 2} :
      Ideal (MvPolynomial (Fin 2) ℚ)).IsIntegrallyClosedIdeal := by
  rw [← Ideal.monomialSquareIdeal_def]
  exact Ideal.not_isIntegrallyClosedIdeal_monomialSquareIdeal

/-- Sharpness witness showing `IsIntegrallyClosed` alone does not make every ideal integrally
closed: `MvPolynomial (Fin 2) ℚ` is integrally closed, yet `(X₀², X₁²)` is not an integrally
closed ideal. -/
theorem MvPolynomial.isIntegrallyClosed_and_not_isIntegrallyClosedIdeal_span_X_sq :
    IsIntegrallyClosed (MvPolynomial (Fin 2) ℚ) ∧
      ¬ (Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 1 ^ 2} :
        Ideal (MvPolynomial (Fin 2) ℚ)).IsIntegrallyClosedIdeal :=
  ⟨inferInstance, Ideal.not_isIntegrallyClosedIdeal_span_X_sq_mvPolynomial⟩

/-- Sharpness witness for `Ideal.isIntegrallyClosedIdeal_bot_of_isReduced`: `ZMod 4` is not
reduced and `(⊥ : Ideal (ZMod 4))` is not integrally closed. -/
theorem Ideal.not_isReduced_and_not_isIntegrallyClosedIdeal_bot_zmod_four :
    ¬ IsReduced (ZMod 4) ∧ ¬ (⊥ : Ideal (ZMod 4)).IsIntegrallyClosedIdeal :=
  ⟨fun _ ↦ Ideal.not_isIntegrallyClosedIdeal_bot_zmod_four
    Ideal.isIntegrallyClosedIdeal_bot_of_isReduced,
    Ideal.not_isIntegrallyClosedIdeal_bot_zmod_four⟩

end Witnesses
