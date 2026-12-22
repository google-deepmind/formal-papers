module

public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Annihilator

import Mathlib.RingTheory.Ideal.Int

/-!
# Minimal Prime Two-Sided Ideals, Irredundant Decompositions, and Semiprime Annihilators

This module develops minimal prime two-sided ideals (`TwoSidedIdeal.minimalPrimes`), structural
bridges across quotients, ring equivalences, opposite rings, and commutative rings, finite
prime-product characterizations, irredundant zero-intersection sets (`TwoSidedIdeal.IsIrredundant`),
common two-sided annihilator properties in semiprime rings, and annihilator
complements (`TwoSidedIdeal.minimalPrimeCompl`), building on
`PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical`,
`PaperLib.RingTheory.QuasiFrobenius.Annihilator`, and
`TauCeti.RingTheory.TwoSidedIdeal.Annihilator`.

## Main declarations

* `TwoSidedIdeal.minimalPrimes`, `TwoSidedIdeal.minimalPrimes_def`,
  `TwoSidedIdeal.mem_minimalPrimes_iff`, `TwoSidedIdeal.mem_minimalPrimes_bot_iff`,
  `TwoSidedIdeal.isPrime_of_mem_minimalPrimes`, `TwoSidedIdeal.le_of_mem_minimalPrimes`,
  `TwoSidedIdeal.eq_of_mem_minimalPrimes_of_le`, `TwoSidedIdeal.minimalPrimes_top`.
* `TwoSidedIdeal.isPrime_sInf_of_isChain`, `TwoSidedIdeal.exists_mem_minimalPrimes_le`,
  `TwoSidedIdeal.minimalPrimes_nonempty_of_ne_top`, `TwoSidedIdeal.minimalPrimes_bot_nonempty`,
  `TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes`, `TwoSidedIdeal.minimalPrimes_primeRadical`,
  `TwoSidedIdeal.sInf_minimalPrimes_bot_eq_bot`.
* `TwoSidedIdeal.quotientMinimalPrimesEquiv`, `TwoSidedIdeal.minimalPrimes_finite_iff_quotient`,
  `TwoSidedIdeal.ncard_minimalPrimes_eq_quotient`,
  `TwoSidedIdeal.primeRadicalQuotientMinimalPrimesEquiv`, `RingEquiv.minimalPrimesEquiv`,
  `RingEquiv.minimalPrimesBotEquiv`, `TwoSidedIdeal.op_mem_minimalPrimes_iff`,
  `TwoSidedIdeal.mem_minimalPrimes_iff_asIdeal_mem_minimalPrimes`,
  `TwoSidedIdeal.minimalPrimesBotEquivComm`.
* `TwoSidedIdeal.exists_mem_le_of_list_prod_le`,
  `TwoSidedIdeal.minimalPrimes_eq_minimal_of_list_prod_le`,
  `TwoSidedIdeal.minimalPrimes_bot_eq_minimal_of_list_prod_eq_bot`,
  `TwoSidedIdeal.IsIrredundant`, `IsSemiprimeRing.isIrredundant_minimalPrimes`,
  `IsSemiprimeRing.eq_minimalPrimes_of_isIrredundant`.
* `IsSemiprimeRing.leftAnnihilator_eq_rightAnnihilator`,
  `TwoSidedIdeal.mem_annihilator_iff_mul_right`, `TwoSidedIdeal.mul_annihilator_eq_bot`,
  `TwoSidedIdeal.annihilator_mul_eq_bot`, `TwoSidedIdeal.le_annihilator_iff_mul_eq_bot`,
  `TwoSidedIdeal.le_annihilator_iff_mul_right_eq_bot`,
  `TwoSidedIdeal.minimalPrimeCompl`, `TwoSidedIdeal.minimalPrimeCompl_ne_bot`,
  `TwoSidedIdeal.annihilator_minimalPrimeCompl`, `TwoSidedIdeal.annihilator_eq_minimalPrimeCompl`,
  `TwoSidedIdeal.disjoint_nonZeroDivisors_of_mem_minimalPrimes`,
  `TwoSidedIdeal.isRegular_quotient_of_mem_minimalPrimes`.
* Concrete witnesses over `ℤ`, `ZMod 6`, and `Matrix (Fin 2) (Fin 2) ℤ`:
  `TwoSidedIdeal.minimalPrimes_bot_int`, `TwoSidedIdeal.minimalPrimes_span_six_int`,
  `TwoSidedIdeal.minimalPrimes_bot_zmod_six`, `TwoSidedIdeal.minimalPrimes_bot_matrix_int`,
  `TwoSidedIdeal.minimalPrimes_matrix_span_six_int`,
  `TwoSidedIdeal.isIrredundant_minimalPrimes_bot_zmod_six`,
  `TwoSidedIdeal.not_isIrredundant_bot_insert_span_two_int`.

## References

* Volodymur Bavula, *The minimal primes of localizations of rings*, arXiv:2312.17299 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TwoSidedIdeal

/-! ### 1. Minimal prime two-sided ideals (`TwoSidedIdeal.minimalPrimes`) -/

section MinimalPrimesNonUnital

variable {R : Type*} [NonUnitalRing R]

/-- The set of minimal prime two-sided ideals over a two-sided ideal `I` of an associative
(possibly non-unital) ring `R`. -/
def minimalPrimes (I : TwoSidedIdeal R) : Set (TwoSidedIdeal R) :=
  {P : TwoSidedIdeal R | Minimal (fun Q : TwoSidedIdeal R ↦ Q.IsPrime ∧ I ≤ Q) P}

/-- Definitional expansion of `TwoSidedIdeal.minimalPrimes`. -/
theorem minimalPrimes_def (I : TwoSidedIdeal R) :
    I.minimalPrimes =
      {P : TwoSidedIdeal R | Minimal (fun Q : TwoSidedIdeal R ↦ Q.IsPrime ∧ I ≤ Q) P} :=
  rfl

/-- Characterization of `P ∈ I.minimalPrimes` via `Minimal`. -/
theorem mem_minimalPrimes_iff_minimal {I P : TwoSidedIdeal R} :
    P ∈ I.minimalPrimes ↔ Minimal (fun Q : TwoSidedIdeal R ↦ Q.IsPrime ∧ I ≤ Q) P :=
  Iff.rfl

/-- Elementwise characterization of minimal prime two-sided ideals over `I`. -/
@[grind =]
theorem mem_minimalPrimes_iff {I P : TwoSidedIdeal R} :
    P ∈ I.minimalPrimes ↔
      P.IsPrime ∧ I ≤ P ∧ ∀ ⦃Q : TwoSidedIdeal R⦄, Q.IsPrime → I ≤ Q → Q ≤ P → Q = P := by
  rw [mem_minimalPrimes_iff_minimal, minimal_iff]
  refine ⟨fun ⟨⟨hP, hIP⟩, hmin⟩ ↦ ⟨hP, hIP, fun Q hQ hIQ hQP ↦ ?_⟩,
    fun ⟨hP, hIP, hmin⟩ ↦ ⟨⟨hP, hIP⟩, fun Q ⟨hQ, hIQ⟩ hQP ↦ (hmin hQ hIQ hQP).symm⟩⟩
  exact (hmin ⟨hQ, hIQ⟩ hQP).symm

/-- Elementwise characterization of minimal prime two-sided ideals of a ring (`I = ⊥`). -/
@[grind =]
theorem mem_minimalPrimes_bot_iff {P : TwoSidedIdeal R} :
    P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes ↔
      P.IsPrime ∧ ∀ ⦃Q : TwoSidedIdeal R⦄, Q.IsPrime → Q ≤ P → Q = P := by
  rw [mem_minimalPrimes_iff]
  simp only [bot_le, true_and, forall_const]

/-- Any minimal prime two-sided ideal over `I` is prime. -/
theorem isPrime_of_mem_minimalPrimes {I P : TwoSidedIdeal R} (hP : P ∈ I.minimalPrimes) :
    P.IsPrime :=
  (mem_minimalPrimes_iff.mp hP).1

/-- Any minimal prime two-sided ideal over `I` contains `I`. -/
theorem le_of_mem_minimalPrimes {I P : TwoSidedIdeal R} (hP : P ∈ I.minimalPrimes) : I ≤ P :=
  (mem_minimalPrimes_iff.mp hP).2.1

/-- Minimality property of `P ∈ I.minimalPrimes`: any prime `Q` with `I ≤ Q ≤ P` equals `P`. -/
theorem eq_of_mem_minimalPrimes_of_le {I P Q : TwoSidedIdeal R} (hP : P ∈ I.minimalPrimes)
    (hQ : Q.IsPrime) (hIQ : I ≤ Q) (hQP : Q ≤ P) : Q = P :=
  (mem_minimalPrimes_iff.mp hP).2.2 hQ hIQ hQP

/-- The improper two-sided ideal `⊤` has no minimal prime ideals above it. -/
@[simp]
theorem minimalPrimes_top : (⊤ : TwoSidedIdeal R).minimalPrimes = ∅ := by
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hP
  exact (isPrime_of_mem_minimalPrimes hP).ne_top (top_le_iff.mp (le_of_mem_minimalPrimes hP))

/-- The unique minimal prime two-sided ideal above a prime two-sided ideal `P` is `P` itself. -/
theorem minimalPrimes_eq_singleton_of_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    P.minimalPrimes = {P} := by
  ext Q
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hQ ↦ (eq_of_mem_minimalPrimes_of_le hQ hP le_rfl (le_of_mem_minimalPrimes hQ)).symm,
    fun hQ ↦ ?_⟩
  subst hQ
  exact mem_minimalPrimes_iff.mpr ⟨hP, le_rfl, fun _ _ hPQ hQP ↦ le_antisymm hQP hPQ⟩

/-- The intersection `sInf s` of a nonempty chain of prime two-sided ideals is prime. -/
theorem isPrime_sInf_of_isChain {s : Set (TwoSidedIdeal R)} (hs : s.Nonempty)
    (hc : IsChain (· ≤ ·) s) (H : ∀ P ∈ s, P.IsPrime) : (sInf s).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {I J} hIJ ↦ ?_⟩
  · obtain ⟨P, hPs⟩ := hs
    exact (H P hPs).ne_top (eq_top_iff.mpr (htop.symm.trans_le (sInf_le hPs)))
  · by_cases hI : I ≤ sInf s
    · exact Or.inl hI
    · right
      rw [le_sInf_iff] at hI ⊢
      push Not at hI
      obtain ⟨P₀, hP₀s, hIP₀⟩ := hI
      intro P hPs
      rcases hc.total hP₀s hPs with h0P | hP0
      · have hJP₀ : J ≤ P₀ := ((H P₀ hP₀s).le_or_le (hIJ.trans (sInf_le hP₀s))).resolve_left hIP₀
        exact hJP₀.trans h0P
      · have hIP : ¬ I ≤ P := fun hle ↦ hIP₀ (hle.trans hP0)
        exact ((H P hPs).le_or_le (hIJ.trans (sInf_le hPs))).resolve_left hIP

/-- **Downward Zorn existence of minimal primes**: every prime two-sided ideal `P` containing `I`
contains a minimal prime two-sided ideal `Q ∈ I.minimalPrimes`. -/
theorem exists_mem_minimalPrimes_le {I P : TwoSidedIdeal R} (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ Q ∈ I.minimalPrimes, Q ≤ P := by
  let S : Set (TwoSidedIdeal R)ᵒᵈ :=
    {Q : (TwoSidedIdeal R)ᵒᵈ | (OrderDual.ofDual Q).IsPrime ∧ I ≤ OrderDual.ofDual Q}
  have hmemP : OrderDual.toDual P ∈ S := ⟨hP, hIP⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ Q₀ ∈ c, ∃ ub ∈ S, ∀ Q ∈ c, Q ≤ ub := by
    intro c hcS hc Q₀ hQ₀
    let c' : Set (TwoSidedIdeal R) := OrderDual.ofDual '' c
    have hc'ne : c'.Nonempty := ⟨OrderDual.ofDual Q₀, Q₀, hQ₀, rfl⟩
    have hc'chain : IsChain (· ≤ ·) c' := by
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      rcases hc hx' hy' hne with hxy | hyx
      · exact Or.inr (OrderDual.ofDual_le_ofDual.mpr hxy)
      · exact Or.inl (OrderDual.ofDual_le_ofDual.mpr hyx)
    have hc'prime : ∀ K ∈ c', K.IsPrime := by
      rintro K ⟨K', hK', rfl⟩
      exact (hcS hK').1
    refine ⟨OrderDual.toDual (sInf c'),
      ⟨isPrime_sInf_of_isChain hc'ne hc'chain hc'prime,
        le_sInf fun K ⟨K', hK', hKK'⟩ ↦ hKK' ▸ (hcS hK').2⟩,
      fun Q hQ ↦ ?_⟩
    exact OrderDual.le_toDual.mpr (sInf_le ⟨Q, hQ, rfl⟩)
  obtain ⟨m, hmP, hmMax⟩ := zorn_le_nonempty₀ S hchain (OrderDual.toDual P) hmemP
  refine ⟨OrderDual.ofDual m, mem_minimalPrimes_iff.mpr ⟨hmMax.prop.1, hmMax.prop.2, ?_⟩,
    OrderDual.toDual_le.mp hmP⟩
  intro Q hQ hIQ hQm
  exact le_antisymm hQm (OrderDual.le_toDual.mp (hmMax.le_of_ge ⟨hQ, hIQ⟩ hQm))

/-- The prime radical of a two-sided ideal `I` equals the intersection of all minimal prime
two-sided ideals containing `I`. -/
theorem primeRadical_eq_sInf_minimalPrimes (I : TwoSidedIdeal R) :
    I.primeRadical = sInf I.minimalPrimes := by
  refine le_antisymm ?_ ?_
  · exact le_sInf fun P hP ↦
      primeRadical_le_of_isPrime (isPrime_of_mem_minimalPrimes hP) (le_of_mem_minimalPrimes hP)
  · rw [primeRadical_def]
    refine le_sInf fun P ⟨hP, hIP⟩ ↦ ?_
    obtain ⟨Q, hQ, hQP⟩ := exists_mem_minimalPrimes_le hP hIP
    exact (sInf_le hQ).trans hQP

/-- Taking the prime radical of `I` does not change its minimal prime two-sided ideals. -/
@[simp]
theorem minimalPrimes_primeRadical (I : TwoSidedIdeal R) :
    I.primeRadical.minimalPrimes = I.minimalPrimes := by
  have hiff : ∀ Q : TwoSidedIdeal R, (Q.IsPrime ∧ I.primeRadical ≤ Q) ↔ (Q.IsPrime ∧ I ≤ Q) :=
    fun Q ↦ and_congr_right fun hQ ↦
      ⟨fun h ↦ (le_primeRadical I).trans h, fun h ↦ primeRadical_le_of_isPrime hQ h⟩
  ext P
  simp only [mem_minimalPrimes_iff_minimal]
  have hpred : (fun Q : TwoSidedIdeal R ↦ Q.IsPrime ∧ I.primeRadical ≤ Q) =
      (fun Q : TwoSidedIdeal R ↦ Q.IsPrime ∧ I ≤ Q) :=
    funext fun Q ↦ propext (hiff Q)
  rw [hpred]

end MinimalPrimesNonUnital

section MinimalPrimesRing

variable {R : Type*} [Ring R]

/-- Every proper two-sided ideal `I ≠ ⊤` of a unital ring has at least one minimal prime
two-sided ideal above it. -/
theorem minimalPrimes_nonempty_of_ne_top {I : TwoSidedIdeal R} (hI : I ≠ ⊤) :
    I.minimalPrimes.Nonempty := by
  obtain ⟨M, hM, hIM⟩ := exists_le_isMaximal hI
  obtain ⟨P, hP, _⟩ := exists_mem_minimalPrimes_le hM.isPrime hIM
  exact ⟨P, hP⟩

/-- A two-sided ideal `I` of a unital ring has no minimal primes above it iff `I = ⊤`. -/
theorem minimalPrimes_eq_empty_iff (I : TwoSidedIdeal R) : I.minimalPrimes = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ minimalPrimes_top⟩
  by_contra hI
  obtain ⟨P, hP⟩ := minimalPrimes_nonempty_of_ne_top hI
  exact Set.notMem_empty P (h ▸ hP)

/-- Every nontrivial unital ring possesses at least one minimal prime two-sided ideal. -/
theorem minimalPrimes_bot_nonempty [Nontrivial R] :
    (⊥ : TwoSidedIdeal R).minimalPrimes.Nonempty :=
  minimalPrimes_nonempty_of_ne_top bot_ne_top

/-- In a prime unital ring `R`, the unique minimal prime two-sided ideal is `⊥`. -/
theorem minimalPrimes_bot_eq_singleton_of_isPrimeRing [IsPrimeRing R] :
    (⊥ : TwoSidedIdeal R).minimalPrimes = {⊥} :=
  minimalPrimes_eq_singleton_of_isPrime IsPrimeRing.isPrime_bot

/-- In a semiprime unital ring `R`, the intersection of minimal prime two-sided ideals is `⊥`. -/
theorem sInf_minimalPrimes_bot_eq_bot [IsSemiprimeRing R] :
    sInf (⊥ : TwoSidedIdeal R).minimalPrimes = ⊥ := by
  rw [← primeRadical_eq_sInf_minimalPrimes, ← isSemiprimeRing_iff_primeRadical_bot_eq_bot]
  infer_instance

end MinimalPrimesRing

/-! ### 2. Quotient, equivalence, opposite, and commutative bridges -/

section QuotientAndEquivBridges

variable {R : Type*} [NonUnitalRing R]

private lemma isPrime_map_quotient_mk_iff {I P : TwoSidedIdeal R} (hIP : I ≤ P) :
    (P.map (Quotient.mk I)).IsPrime ↔ P.IsPrime := by
  rw [← comap_isPrime_iff_of_surjective (Quotient.mk I) (Quotient.mk_surjective I),
    comap_map_eq_self_of_ker_le (Quotient.mk I) (Quotient.mk_surjective I)
      ((Quotient.ker_mk I).trans_le hIP)]

/-- Equivalence between minimal prime two-sided ideals over `I` and minimal prime two-sided ideals
of the quotient ring `R ⧸ I`. -/
def quotientMinimalPrimesEquiv (I : TwoSidedIdeal R) :
    I.minimalPrimes ≃ (⊥ : TwoSidedIdeal (R ⧸ I)).minimalPrimes where
  toFun P := ⟨(P : TwoSidedIdeal R).map (Quotient.mk I), by
    have hP := P.property
    have hprime : ((P : TwoSidedIdeal R).map (Quotient.mk I)).IsPrime :=
      (isPrime_map_quotient_mk_iff (le_of_mem_minimalPrimes hP)).mpr
        (isPrime_of_mem_minimalPrimes hP)
    refine mem_minimalPrimes_iff.mpr ⟨hprime, bot_le, fun Q' hQ' _ hQP ↦ ?_⟩
    let Q := Q'.comap (Quotient.mk I)
    have hQprime : Q.IsPrime :=
      (comap_isPrime_iff_of_surjective (Quotient.mk I) (Quotient.mk_surjective I)).mpr hQ'
    have hIQ : I ≤ Q := by
      rw [← Quotient.ker_mk I, ← comap_bot_eq_ker]
      exact comap_le_comap (Quotient.mk I) bot_le
    have hQP' : Q ≤ (P : TwoSidedIdeal R) := by
      calc
        Q = Q'.comap (Quotient.mk I) := rfl
        _ ≤ ((P : TwoSidedIdeal R).map (Quotient.mk I)).comap (Quotient.mk I) :=
          comap_le_comap (Quotient.mk I) hQP
        _ = (P : TwoSidedIdeal R) :=
          comap_map_eq_self_of_ker_le (Quotient.mk I) (Quotient.mk_surjective I)
            ((Quotient.ker_mk I).trans_le (le_of_mem_minimalPrimes hP))
    have hQeq : Q = (P : TwoSidedIdeal R) := eq_of_mem_minimalPrimes_of_le hP hQprime hIQ hQP'
    rw [← map_comap_of_surjective (Quotient.mk I) (Quotient.mk_surjective I) Q']
    exact congrArg (map (Quotient.mk I)) hQeq⟩
  invFun Q := ⟨(Q : TwoSidedIdeal (R ⧸ I)).comap (Quotient.mk I), by
    have hQ := Q.property
    have hIQ : I ≤ (Q : TwoSidedIdeal (R ⧸ I)).comap (Quotient.mk I) := by
      have h : (⊥ : TwoSidedIdeal (R ⧸ I)).comap (Quotient.mk I) ≤
          (Q : TwoSidedIdeal (R ⧸ I)).comap (Quotient.mk I) :=
        comap_le_comap (Quotient.mk I) bot_le
      rwa [comap_bot_eq_ker, Quotient.ker_mk] at h
    have hprime : ((Q : TwoSidedIdeal (R ⧸ I)).comap (Quotient.mk I)).IsPrime :=
      (comap_isPrime_iff_of_surjective (Quotient.mk I) (Quotient.mk_surjective I)).mpr
        (isPrime_of_mem_minimalPrimes hQ)
    refine mem_minimalPrimes_iff.mpr ⟨hprime, hIQ, fun K hK hIK hKQ ↦ ?_⟩
    have hK'prime : (K.map (Quotient.mk I)).IsPrime :=
      (isPrime_map_quotient_mk_iff hIK).mpr hK
    have hK'le : K.map (Quotient.mk I) ≤ (Q : TwoSidedIdeal (R ⧸ I)) := by
      calc
        K.map (Quotient.mk I) ≤ ((Q : TwoSidedIdeal (R ⧸ I)).comap (Quotient.mk I)).map
            (Quotient.mk I) := map_mono (Quotient.mk I) hKQ
        _ = (Q : TwoSidedIdeal (R ⧸ I)) :=
          map_comap_of_surjective (Quotient.mk I) (Quotient.mk_surjective I) _
    have hK'eq : K.map (Quotient.mk I) = (Q : TwoSidedIdeal (R ⧸ I)) :=
      eq_of_mem_minimalPrimes_of_le hQ hK'prime bot_le hK'le
    rw [← comap_map_eq_self_of_ker_le (Quotient.mk I) (Quotient.mk_surjective I)
      ((Quotient.ker_mk I).trans_le hIK)]
    exact congrArg (comap (Quotient.mk I)) hK'eq⟩
  left_inv P := Subtype.ext <|
    comap_map_eq_self_of_ker_le (Quotient.mk I) (Quotient.mk_surjective I)
      ((Quotient.ker_mk I).trans_le (le_of_mem_minimalPrimes P.property))
  right_inv Q := Subtype.ext <|
    map_comap_of_surjective (Quotient.mk I) (Quotient.mk_surjective I) _

/-- Forward evaluation of `TwoSidedIdeal.quotientMinimalPrimesEquiv`. -/
@[simp, grind =]
theorem quotientMinimalPrimesEquiv_apply (I : TwoSidedIdeal R) (P : I.minimalPrimes) :
    (quotientMinimalPrimesEquiv I P : TwoSidedIdeal (R ⧸ I)) =
      (P : TwoSidedIdeal R).map (Quotient.mk I) :=
  rfl

/-- Inverse evaluation of `TwoSidedIdeal.quotientMinimalPrimesEquiv`. -/
@[simp, grind =]
theorem quotientMinimalPrimesEquiv_symm_apply (I : TwoSidedIdeal R)
    (Q : (⊥ : TwoSidedIdeal (R ⧸ I)).minimalPrimes) :
    ((quotientMinimalPrimesEquiv I).symm Q : TwoSidedIdeal R) =
      (Q : TwoSidedIdeal (R ⧸ I)).comap (Quotient.mk I) :=
  rfl

/-- `I.minimalPrimes` is finite if and only if `(⊥ : TwoSidedIdeal (R ⧸ I)).minimalPrimes` is
finite. -/
theorem minimalPrimes_finite_iff_quotient (I : TwoSidedIdeal R) :
    I.minimalPrimes.Finite ↔ (⊥ : TwoSidedIdeal (R ⧸ I)).minimalPrimes.Finite := by
  simp only [← Set.finite_coe_iff]
  exact Equiv.finite_iff (quotientMinimalPrimesEquiv I)

/-- `I.minimalPrimes` and `(⊥ : TwoSidedIdeal (R ⧸ I)).minimalPrimes` have equal cardinalities. -/
theorem ncard_minimalPrimes_eq_quotient (I : TwoSidedIdeal R) :
    I.minimalPrimes.ncard = (⊥ : TwoSidedIdeal (R ⧸ I)).minimalPrimes.ncard :=
  Set.ncard_congr' (quotientMinimalPrimesEquiv I)

variable (R) in
/-- Equivalence between the minimal prime two-sided ideals of `R` and the minimal prime two-sided
ideals of the semiprime quotient `R ⧸ (⊥ : TwoSidedIdeal R).primeRadical`. -/
def primeRadicalQuotientMinimalPrimesEquiv :
    (⊥ : TwoSidedIdeal R).minimalPrimes ≃
      (⊥ : TwoSidedIdeal (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)).minimalPrimes where
  toFun P :=
    quotientMinimalPrimesEquiv (⊥ : TwoSidedIdeal R).primeRadical
      ⟨P.val, (minimalPrimes_primeRadical (⊥ : TwoSidedIdeal R)).symm ▸ P.property⟩
  invFun Q :=
    ⟨((quotientMinimalPrimesEquiv (⊥ : TwoSidedIdeal R).primeRadical).symm Q).val,
      (minimalPrimes_primeRadical (⊥ : TwoSidedIdeal R)) ▸
        ((quotientMinimalPrimesEquiv (⊥ : TwoSidedIdeal R).primeRadical).symm Q).property⟩
  left_inv P := Subtype.ext <| by
    simp only [quotientMinimalPrimesEquiv_symm_apply, quotientMinimalPrimesEquiv_apply]
    exact comap_map_eq_self_of_ker_le (Quotient.mk _) (Quotient.mk_surjective _)
      ((Quotient.ker_mk _).trans_le
        (primeRadical_le_of_isPrime (isPrime_of_mem_minimalPrimes P.property) bot_le))
  right_inv Q := Subtype.ext <| by
    simp only [quotientMinimalPrimesEquiv_apply, quotientMinimalPrimesEquiv_symm_apply]
    exact map_comap_of_surjective (Quotient.mk _) (Quotient.mk_surjective _) Q.val

/-- Forward evaluation of `TwoSidedIdeal.primeRadicalQuotientMinimalPrimesEquiv`. -/
@[simp, grind =]
theorem primeRadicalQuotientMinimalPrimesEquiv_apply
    (P : (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (primeRadicalQuotientMinimalPrimesEquiv R P :
        TwoSidedIdeal (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)) =
      (P : TwoSidedIdeal R).map (Quotient.mk (⊥ : TwoSidedIdeal R).primeRadical) :=
  rfl

/-- Inverse evaluation of `TwoSidedIdeal.primeRadicalQuotientMinimalPrimesEquiv`. -/
@[simp, grind =]
theorem primeRadicalQuotientMinimalPrimesEquiv_symm_apply
    (Q : (⊥ : TwoSidedIdeal (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)).minimalPrimes) :
    ((primeRadicalQuotientMinimalPrimesEquiv R).symm Q : TwoSidedIdeal R) =
      (Q : TwoSidedIdeal (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical)).comap
        (Quotient.mk (⊥ : TwoSidedIdeal R).primeRadical) :=
  rfl

/-- Opposite-ring invariance of prime two-sided ideals: `P.op` is prime in `Rᵐᵒᵖ` iff `P` is prime
in `R`. -/
theorem op_isPrime_iff {P : TwoSidedIdeal R} : P.op.IsPrime ↔ P.IsPrime := by
  rw [isPrime_iff, isPrime_iff]
  have htop : P.op = ⊤ ↔ P = ⊤ := by
    rw [← opOrderIso.map_top]
    exact opOrderIso.injective.eq_iff
  refine and_congr htop.not ⟨fun h {I J} hIJ ↦ ?_, fun h {I' J'} hIJ' ↦ ?_⟩
  · have hIJop : J.op * I.op ≤ P.op := by
      rw [← op_mul]
      exact opOrderIso.monotone hIJ
    exact (h hIJop).symm.imp (fun hI ↦ opOrderIso.map_rel_iff.mp hI)
      (fun hJ ↦ opOrderIso.map_rel_iff.mp hJ)
  · have hIJ : J'.unop * I'.unop ≤ P := by
      rw [← unop_mul]
      exact opOrderIso.symm.monotone hIJ'
    rcases h hIJ with hJ | hI
    · exact Or.inr (opOrderIso.symm.map_rel_iff.mp hJ)
    · exact Or.inl (opOrderIso.symm.map_rel_iff.mp hI)

/-- Opposite-ring duality for minimal prime two-sided ideals:
`P.op ∈ I.op.minimalPrimes ↔ P ∈ I.minimalPrimes`. -/
theorem op_mem_minimalPrimes_iff {I P : TwoSidedIdeal R} :
    P.op ∈ I.op.minimalPrimes ↔ P ∈ I.minimalPrimes := by
  simp only [mem_minimalPrimes_iff, op_isPrime_iff]
  refine and_congr_right fun _ ↦ and_congr (opOrderIso.map_rel_iff) ⟨fun h Q hQ hIQ hQP ↦ ?_,
    fun h Q' hQ' hIQ' hQP' ↦ ?_⟩
  · have hQop : Q.op = P.op :=
      h (op_isPrime_iff.mpr hQ) (opOrderIso.monotone hIQ) (opOrderIso.monotone hQP)
    exact opOrderIso.injective hQop
  · have hQ'unop : Q'.unop.IsPrime := by
      rw [← op_isPrime_iff]
      have heq : Q'.unop.op = Q' := opOrderIso.right_inv Q'
      rwa [heq]
    have hQ'eq : Q'.unop = P :=
      h hQ'unop (opOrderIso.symm.monotone hIQ') (opOrderIso.symm.monotone hQP')
    calc
      Q' = Q'.unop.op := (opOrderIso.right_inv Q').symm
      _ = P.op := congrArg op hQ'eq

end QuotientAndEquivBridges

section RingEquivBridges

variable {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]

/-- Pushing forward along a ring equivalence `e : R ≃+* S` agrees with pulling back along
`e.symm`. -/
theorem map_ringEquiv_eq_comap_symm (e : R ≃+* S) (I : TwoSidedIdeal R) :
    I.map e = I.comap e.symm := by
  ext y
  rw [mem_map_iff_of_surjective e.surjective, mem_comap]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [← hxy, e.symm_apply_apply]
  exact hx

/-- Applying `map e` followed by `map e.symm` along a ring equivalence `e : R ≃+* S` recovers the
original two-sided ideal. -/
theorem map_ringEquiv_symm_map (e : R ≃+* S) (I : TwoSidedIdeal R) :
    (I.map e).map e.symm = I := by
  rw [map_ringEquiv_eq_comap_symm e.symm, map_ringEquiv_eq_comap_symm e]
  ext x
  simp [mem_comap]

/-- Applying `map e.symm` followed by `map e` along a ring equivalence `e : R ≃+* S` recovers the
original two-sided ideal. -/
theorem map_ringEquiv_map_symm (e : R ≃+* S) (J : TwoSidedIdeal S) :
    (J.map e.symm).map e = J :=
  map_ringEquiv_symm_map e.symm J

/-- Pushing forward a two-sided ideal along a ring equivalence `e : R ≃+* S` preserves and reflects
primality. -/
theorem isPrime_map_ringEquiv_iff (e : R ≃+* S) {P : TwoSidedIdeal R} :
    (P.map e).IsPrime ↔ P.IsPrime := by
  rw [map_ringEquiv_eq_comap_symm]
  exact comap_isPrime_iff_of_surjective e.symm e.symm.surjective

/-- Pushing forward along a ring equivalence `e : R ≃+* S` preserves and reflects membership in
`minimalPrimes`: `P.map e ∈ (I.map e).minimalPrimes ↔ P ∈ I.minimalPrimes`. -/
theorem mem_map_minimalPrimes_iff (e : R ≃+* S) {I P : TwoSidedIdeal R} :
    P.map e ∈ (I.map e).minimalPrimes ↔ P ∈ I.minimalPrimes := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · refine mem_minimalPrimes_iff.mpr
      ⟨(isPrime_map_ringEquiv_iff e).mp (isPrime_of_mem_minimalPrimes hP),
        ?_, fun Q hQ hIQ hQP ↦ ?_⟩
    · rw [← map_ringEquiv_symm_map e I, ← map_ringEquiv_symm_map e P]
      exact map_mono e.symm (le_of_mem_minimalPrimes hP)
    · have hQeq : Q.map e = P.map e :=
        eq_of_mem_minimalPrimes_of_le hP ((isPrime_map_ringEquiv_iff e).mpr hQ)
          (map_mono e hIQ) (map_mono e hQP)
      rw [← map_ringEquiv_symm_map e Q, hQeq, map_ringEquiv_symm_map]
  · refine mem_minimalPrimes_iff.mpr
      ⟨(isPrime_map_ringEquiv_iff e).mpr (isPrime_of_mem_minimalPrimes hP),
        map_mono e (le_of_mem_minimalPrimes hP), fun Q hQ hIQ hQP ↦ ?_⟩
    have hQeq : Q.map e.symm = P := by
      refine eq_of_mem_minimalPrimes_of_le hP ((isPrime_map_ringEquiv_iff e.symm).mpr hQ) ?_ ?_
      · rw [← map_ringEquiv_symm_map e I]
        exact map_mono e.symm hIQ
      · rw [← map_ringEquiv_symm_map e P]
        exact map_mono e.symm hQP
    rw [← map_ringEquiv_map_symm e Q, hQeq]

/-- A ring equivalence `e : R ≃+* S` induces a bijection `I.minimalPrimes ≃ (I.map e).minimalPrimes`
sending `P ↦ P.map e`. -/
def _root_.RingEquiv.minimalPrimesEquiv (e : R ≃+* S) (I : TwoSidedIdeal R) :
    I.minimalPrimes ≃ (I.map e).minimalPrimes where
  toFun P := ⟨(P : TwoSidedIdeal R).map e, (mem_map_minimalPrimes_iff e).mpr P.property⟩
  invFun Q := ⟨(Q : TwoSidedIdeal S).map e.symm, by
    have hQ' := (mem_map_minimalPrimes_iff e.symm).mpr Q.property
    rwa [map_ringEquiv_symm_map e I] at hQ'⟩
  left_inv P := Subtype.ext (map_ringEquiv_symm_map e P.val)
  right_inv Q := Subtype.ext (map_ringEquiv_map_symm e Q.val)

/-- Forward evaluation of `RingEquiv.minimalPrimesEquiv`. -/
@[simp, grind =]
theorem _root_.RingEquiv.minimalPrimesEquiv_apply (e : R ≃+* S) (I : TwoSidedIdeal R)
    (P : I.minimalPrimes) :
    (e.minimalPrimesEquiv I P : TwoSidedIdeal S) = (P : TwoSidedIdeal R).map e :=
  rfl

/-- Inverse evaluation of `RingEquiv.minimalPrimesEquiv`. -/
@[simp, grind =]
theorem _root_.RingEquiv.minimalPrimesEquiv_symm_apply (e : R ≃+* S) (I : TwoSidedIdeal R)
    (Q : (I.map e).minimalPrimes) :
    ((e.minimalPrimesEquiv I).symm Q : TwoSidedIdeal R) = (Q : TwoSidedIdeal S).map e.symm :=
  rfl

/-- A ring equivalence `e : R ≃+* S` induces a bijection between the minimal prime two-sided
ideals of `R` and those of `S`. -/
def _root_.RingEquiv.minimalPrimesBotEquiv (e : R ≃+* S) :
    (⊥ : TwoSidedIdeal R).minimalPrimes ≃ (⊥ : TwoSidedIdeal S).minimalPrimes where
  toFun P := ⟨(P : TwoSidedIdeal R).map e, by
    rw [← map_bot e]
    exact (mem_map_minimalPrimes_iff e).mpr P.property⟩
  invFun Q := ⟨(Q : TwoSidedIdeal S).map e.symm, by
    rw [← map_bot e.symm]
    exact (mem_map_minimalPrimes_iff e.symm).mpr Q.property⟩
  left_inv P := Subtype.ext (map_ringEquiv_symm_map e P.val)
  right_inv Q := Subtype.ext (map_ringEquiv_map_symm e Q.val)

/-- Forward evaluation of `RingEquiv.minimalPrimesBotEquiv`. -/
@[simp, grind =]
theorem _root_.RingEquiv.minimalPrimesBotEquiv_apply (e : R ≃+* S)
    (P : (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (e.minimalPrimesBotEquiv P : TwoSidedIdeal S) = (P : TwoSidedIdeal R).map e :=
  rfl

/-- Inverse evaluation of `RingEquiv.minimalPrimesBotEquiv`. -/
@[simp, grind =]
theorem _root_.RingEquiv.minimalPrimesBotEquiv_symm_apply (e : R ≃+* S)
    (Q : (⊥ : TwoSidedIdeal S).minimalPrimes) :
    (e.minimalPrimesBotEquiv.symm Q : TwoSidedIdeal R) = (Q : TwoSidedIdeal S).map e.symm :=
  rfl

end RingEquivBridges

section CommRingBridges

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, `P` is a minimal prime two-sided ideal over `I` if and only if
`P.asIdeal` is a minimal prime ideal over `I.asIdeal`. -/
theorem mem_minimalPrimes_iff_asIdeal_mem_minimalPrimes {I P : TwoSidedIdeal R} :
    P ∈ I.minimalPrimes ↔ P.asIdeal ∈ I.asIdeal.minimalPrimes := by
  rw [mem_minimalPrimes_iff]
  refine ⟨fun ⟨hP, hIP, hmin⟩ ↦ ⟨⟨isPrime_iff_asIdeal_isPrime.mp hP, asIdeal.monotone hIP⟩,
    fun Q ⟨hQ, hIQ⟩ hQP ↦ ?_⟩, fun hP ↦ ⟨isPrime_iff_asIdeal_isPrime.mpr hP.isPrime,
    fun x hx ↦ mem_asIdeal.mp (hP.le (mem_asIdeal.mpr hx)), fun Q hQ hIQ hQP ↦ ?_⟩⟩
  · have hQeq : Q.toTwoSided = P :=
      hmin (isPrime_iff_asIdeal_isPrime.mpr (by simpa using hQ))
        (fun x hx ↦ Ideal.mem_toTwoSided.mpr (hIQ (mem_asIdeal.mpr hx)))
        (fun x hx ↦ mem_asIdeal.mp (hQP (Ideal.mem_toTwoSided.mp hx)))
    rw [← Ideal.asIdeal_toTwoSided Q, hQeq]
  · exact asIdeal_injective <| le_antisymm (asIdeal.monotone hQP)
      (hP.2 ⟨isPrime_iff_asIdeal_isPrime.mp hQ, asIdeal.monotone hIQ⟩ (asIdeal.monotone hQP))

variable (R) in
/-- Over a commutative ring `R`, `P ↦ P.asIdeal` defines a bijection between the minimal prime
two-sided ideals of `R` and Mathlib's `_root_.minimalPrimes R`. -/
def minimalPrimesBotEquivComm :
    (⊥ : TwoSidedIdeal R).minimalPrimes ≃ _root_.minimalPrimes R where
  toFun P := ⟨(P : TwoSidedIdeal R).asIdeal, by
    simpa [bot_asIdeal] using mem_minimalPrimes_iff_asIdeal_mem_minimalPrimes.mp P.property⟩
  invFun Q := ⟨(Q : Ideal R).toTwoSided, by
    rw [mem_minimalPrimes_iff_asIdeal_mem_minimalPrimes, Ideal.asIdeal_toTwoSided, bot_asIdeal]
    exact Q.property⟩
  left_inv P := Subtype.ext (Ideal.toTwoSided_asIdeal P.val)
  right_inv Q := Subtype.ext (Ideal.asIdeal_toTwoSided Q.val)

/-- Forward evaluation of `TwoSidedIdeal.minimalPrimesBotEquivComm`. -/
@[simp, grind =]
theorem minimalPrimesBotEquivComm_apply (P : (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (minimalPrimesBotEquivComm R P : Ideal R) = (P : TwoSidedIdeal R).asIdeal :=
  rfl

/-- Inverse evaluation of `TwoSidedIdeal.minimalPrimesBotEquivComm`. -/
@[simp, grind =]
theorem minimalPrimesBotEquivComm_symm_apply (Q : _root_.minimalPrimes R) :
    ((minimalPrimesBotEquivComm R).symm Q : TwoSidedIdeal R) = (Q : Ideal R).toTwoSided :=
  rfl

end CommRingBridges

/-! ### 3. Finite products of primes, irredundant sets, and annihilator complements -/

section ListProdMinimalPrimes

variable {R : Type*} [Ring R]

private lemma list_prod_le_of_mem {Q : TwoSidedIdeal R} :
    ∀ {L : List (TwoSidedIdeal R)}, Q ∈ L → L.prod ≤ Q
  | [], h => absurd h (List.not_mem_nil)
  | K :: L, h => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | hL
    · exact mul_le_left
    · exact mul_le_right.trans (list_prod_le_of_mem hL)

/-- If a prime two-sided ideal `P` contains a finite product `L.prod` of two-sided ideals, then `P`
contains some factor `Q ∈ L`. -/
theorem exists_mem_le_of_list_prod_le {P : TwoSidedIdeal R} (hP : P.IsPrime)
    {L : List (TwoSidedIdeal R)} (hL : L.prod ≤ P) : ∃ Q ∈ L, Q ≤ P := by
  induction L with
  | nil =>
    rw [List.prod_nil, one_eq_top, top_le_iff] at hL
    exact absurd hL hP.ne_top
  | cons Q L ih =>
    rw [List.prod_cons] at hL
    rcases hP.le_or_le hL with hQ | hLP
    · exact ⟨Q, List.mem_cons_self, hQ⟩
    · obtain ⟨K, hKL, hKP⟩ := ih hLP
      exact ⟨K, List.mem_cons_of_mem Q hKL, hKP⟩

/-- If `L` is a list of prime two-sided ideals above `I` whose product satisfies `L.prod ≤ I`, then
the minimal prime two-sided ideals above `I` are precisely the minimal elements of `L`. -/
theorem minimalPrimes_eq_minimal_of_list_prod_le {I : TwoSidedIdeal R} {L : List (TwoSidedIdeal R)}
    (hL : ∀ Q ∈ L, Q.IsPrime ∧ I ≤ Q) (hprod : L.prod ≤ I) :
    I.minimalPrimes = {P : TwoSidedIdeal R | Minimal (· ∈ L) P} := by
  ext P
  rw [mem_minimalPrimes_iff, Set.mem_ofPred_eq, minimal_iff]
  refine ⟨fun ⟨hP, hIP, hmin⟩ ↦ ?_, fun ⟨hPL, hmin⟩ ↦ ?_⟩
  · obtain ⟨Q, hQL, hQP⟩ := exists_mem_le_of_list_prod_le hP (hprod.trans hIP)
    have hQeq : Q = P := hmin (hL Q hQL).1 (hL Q hQL).2 hQP
    refine ⟨hQeq ▸ hQL, fun Q' hQ'L hQ'P ↦ ?_⟩
    exact (hmin (hL Q' hQ'L).1 (hL Q' hQ'L).2 hQ'P).symm
  · refine ⟨(hL P hPL).1, (hL P hPL).2, fun Q hQ hIQ hQP ↦ ?_⟩
    obtain ⟨K, hKL, hKQ⟩ := exists_mem_le_of_list_prod_le hQ (hprod.trans hIQ)
    exact le_antisymm hQP ((hmin hKL (hKQ.trans hQP)).le.trans hKQ)

/-- If `L` is a list of prime two-sided ideals above `I` with `L.prod ≤ I`, then `I.minimalPrimes`
is finite. -/
theorem minimalPrimes_finite_of_list_prod_le {I : TwoSidedIdeal R} {L : List (TwoSidedIdeal R)}
    (hL : ∀ Q ∈ L, Q.IsPrime ∧ I ≤ Q) (hprod : L.prod ≤ I) : I.minimalPrimes.Finite := by
  rw [minimalPrimes_eq_minimal_of_list_prod_le hL hprod]
  exact L.finite_toSet.subset fun P hP ↦ hP.prop

/-- If `L` is a list of prime two-sided ideals above `I` with `L.prod ≤ I`, then
`I.minimalPrimes.ncard ≤ L.length`. -/
theorem ncard_minimalPrimes_le_of_list_prod_le {I : TwoSidedIdeal R} {L : List (TwoSidedIdeal R)}
    (hL : ∀ Q ∈ L, Q.IsPrime ∧ I ≤ Q) (hprod : L.prod ≤ I) :
    I.minimalPrimes.ncard ≤ L.length := by
  classical
  rw [minimalPrimes_eq_minimal_of_list_prod_le hL hprod]
  have hsub : {P : TwoSidedIdeal R | Minimal (· ∈ L) P} ⊆ (L.toFinset : Set (TwoSidedIdeal R)) :=
    fun P hP ↦ List.mem_toFinset.mpr hP.prop
  calc
    {P : TwoSidedIdeal R | Minimal (· ∈ L) P}.ncard
      ≤ (L.toFinset : Set (TwoSidedIdeal R)).ncard := Set.ncard_le_ncard hsub
    _ = L.toFinset.card := Set.ncard_coe_finset L.toFinset
    _ ≤ L.length := List.toFinset_card_le L

/-- If `L` is a list of prime two-sided ideals of `R` whose product is `⊥`, then the minimal prime
two-sided ideals of `R` are precisely the minimal elements of `L`. -/
theorem minimalPrimes_bot_eq_minimal_of_list_prod_eq_bot {L : List (TwoSidedIdeal R)}
    (hL : ∀ Q ∈ L, Q.IsPrime) (hprod : L.prod = ⊥) :
    (⊥ : TwoSidedIdeal R).minimalPrimes = {P : TwoSidedIdeal R | Minimal (· ∈ L) P} :=
  minimalPrimes_eq_minimal_of_list_prod_le (fun Q hQ ↦ ⟨hL Q hQ, bot_le⟩) hprod.le

/-- If `L` is a list of prime two-sided ideals of `R` whose product is `⊥`, then
`(⊥ : TwoSidedIdeal R).minimalPrimes` is finite. -/
theorem minimalPrimes_bot_finite_of_list_prod_eq_bot {L : List (TwoSidedIdeal R)}
    (hL : ∀ Q ∈ L, Q.IsPrime) (hprod : L.prod = ⊥) :
    (⊥ : TwoSidedIdeal R).minimalPrimes.Finite :=
  minimalPrimes_finite_of_list_prod_le (fun Q hQ ↦ ⟨hL Q hQ, bot_le⟩) hprod.le

/-- If `L` is a list of prime two-sided ideals of `R` whose product is `⊥`, then
`(⊥ : TwoSidedIdeal R).minimalPrimes.ncard ≤ L.length`. -/
theorem ncard_minimalPrimes_bot_le_of_list_prod_eq_bot {L : List (TwoSidedIdeal R)}
    (hL : ∀ Q ∈ L, Q.IsPrime) (hprod : L.prod = ⊥) :
    (⊥ : TwoSidedIdeal R).minimalPrimes.ncard ≤ L.length :=
  ncard_minimalPrimes_le_of_list_prod_le (fun Q hQ ↦ ⟨hL Q hQ, bot_le⟩) hprod.le

private lemma prod_finite_toList_le_sInf {S : Set (TwoSidedIdeal R)} (hS : S.Finite) :
    hS.toFinset.toList.prod ≤ sInf S :=
  le_sInf fun _ hQ ↦ list_prod_le_of_mem (Finset.mem_toList.mpr (hS.mem_toFinset.mpr hQ))

end ListProdMinimalPrimes

section IrredundantDefs

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A set `Q` of two-sided ideals of `R` is *irredundant* (as a decomposition of `⊥`) if `Q` is
finite, `sInf Q = ⊥`, and omitting any element `P ∈ Q` strictly enlarges the intersection:
`sInf (Q \ {P}) ≠ ⊥`. -/
def IsIrredundant (Q : Set (TwoSidedIdeal R)) : Prop :=
  Q.Finite ∧ sInf Q = ⊥ ∧ ∀ P ∈ Q, sInf (Q \ {P}) ≠ ⊥

/-- Definitional expansion of `TwoSidedIdeal.IsIrredundant`. -/
theorem isIrredundant_def (Q : Set (TwoSidedIdeal R)) :
    IsIrredundant Q = (Q.Finite ∧ sInf Q = ⊥ ∧ ∀ P ∈ Q, sInf (Q \ {P}) ≠ ⊥) :=
  rfl

/-- Equivalence characterization of `TwoSidedIdeal.IsIrredundant`. -/
@[grind =]
theorem isIrredundant_iff {Q : Set (TwoSidedIdeal R)} :
    IsIrredundant Q ↔ Q.Finite ∧ sInf Q = ⊥ ∧ ∀ P ∈ Q, sInf (Q \ {P}) ≠ ⊥ :=
  Iff.rfl

end IrredundantDefs

section SemiprimeIrredundant

variable {R : Type*} [Ring R] [IsSemiprimeRing R]

/-- In a semiprime unital ring `R`, if `(⊥ : TwoSidedIdeal R).minimalPrimes` is finite, then it
forms an irredundant zero-intersection family. -/
theorem _root_.IsSemiprimeRing.isIrredundant_minimalPrimes
    (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    IsIrredundant (⊥ : TwoSidedIdeal R).minimalPrimes := by
  refine isIrredundant_iff.mpr ⟨hfin, sInf_minimalPrimes_bot_eq_bot, fun P hP hbot ↦ ?_⟩
  have hdiffFin : ((⊥ : TwoSidedIdeal R).minimalPrimes \ {P}).Finite := hfin.sdiff
  have hprodLe : hdiffFin.toFinset.toList.prod ≤ P := by
    calc
      hdiffFin.toFinset.toList.prod ≤ sInf ((⊥ : TwoSidedIdeal R).minimalPrimes \ {P}) :=
        prod_finite_toList_le_sInf hdiffFin
      _ = ⊥ := hbot
      _ ≤ P := bot_le
  obtain ⟨Q, hQL, hQP⟩ :=
    exists_mem_le_of_list_prod_le (isPrime_of_mem_minimalPrimes hP) hprodLe
  have hQdiff : Q ∈ (⊥ : TwoSidedIdeal R).minimalPrimes \ {P} :=
    hdiffFin.mem_toFinset.mp (Finset.mem_toList.mp hQL)
  exact hQdiff.2
    (eq_of_mem_minimalPrimes_of_le hP (isPrime_of_mem_minimalPrimes hQdiff.1) bot_le hQP)

/-- Uniqueness of finite irredundant prime decompositions of `⊥`: in a semiprime unital ring `R`,
any irredundant set `Q` of prime two-sided ideals equals `(⊥ : TwoSidedIdeal R).minimalPrimes`. -/
theorem _root_.IsSemiprimeRing.eq_minimalPrimes_of_isIrredundant
    {Q : Set (TwoSidedIdeal R)} (hQ : IsIrredundant Q) (hQp : ∀ P ∈ Q, P.IsPrime) :
    Q = (⊥ : TwoSidedIdeal R).minimalPrimes := by
  obtain ⟨hQfin, hQsInf, hQirr⟩ := isIrredundant_iff.mp hQ
  have hsub : (⊥ : TwoSidedIdeal R).minimalPrimes ⊆ Q := by
    intro P hP
    have hprodLe : hQfin.toFinset.toList.prod ≤ P :=
      (prod_finite_toList_le_sInf hQfin).trans (hQsInf.symm ▸ bot_le)
    obtain ⟨K, hKL, hKP⟩ :=
      exists_mem_le_of_list_prod_le (isPrime_of_mem_minimalPrimes hP) hprodLe
    have hKQ : K ∈ Q := hQfin.mem_toFinset.mp (Finset.mem_toList.mp hKL)
    have hKeq : K = P := eq_of_mem_minimalPrimes_of_le hP (hQp K hKQ) bot_le hKP
    exact hKeq ▸ hKQ
  refine Set.Subset.antisymm (fun K hK ↦ ?_) hsub
  by_contra hKmin
  have hsubdiff : (⊥ : TwoSidedIdeal R).minimalPrimes ⊆ Q \ {K} :=
    fun P hP ↦ ⟨hsub hP, fun hPK ↦ hKmin (hPK ▸ hP)⟩
  have hbot : sInf (Q \ {K}) = ⊥ :=
    le_bot_iff.mp ((sInf_le_sInf hsubdiff).trans sInf_minimalPrimes_bot_eq_bot.le)
  exact hQirr K hK hbot

end SemiprimeIrredundant

section SemiprimeAnnihilator

variable {R : Type*} [Ring R]

/-- In a semiprime ring `R`, the left and right annihilators of any two-sided ideal `I` have the
same underlying set. -/
theorem _root_.IsSemiprimeRing.leftAnnihilator_eq_rightAnnihilator [IsSemiprimeRing R]
    (I : TwoSidedIdeal R) :
    (Ring.leftAnnihilator (I : Set R) : Set R) =
      (Ring.rightAnnihilator (I : Set R) : Set R) := by
  ext x
  simp only [SetLike.mem_coe, Ring.mem_leftAnnihilator, Ring.mem_rightAnnihilator]
  refine ⟨fun hx a ha ↦ ?_, fun hx a ha ↦ ?_⟩
  · refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance) (a * x) fun r ↦ ?_
    calc
      a * x * r * (a * x) = a * (x * (r * a)) * x := by simp only [_root_.mul_assoc]
      _ = 0 := by rw [hx (r * a) (I.mul_mem_left r a ha), mul_zero, zero_mul]
  · refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance) (x * a) fun r ↦ ?_
    calc
      x * a * r * (x * a) = x * (a * r * x) * a := by simp only [_root_.mul_assoc]
      _ = 0 := by rw [hx (a * r) (I.mul_mem_right a r ha), mul_zero, zero_mul]

/-- In a semiprime ring, an element `x` lies in `I.annihilator` iff `a * x = 0` for all `a ∈ I`. -/
theorem mem_annihilator_iff_mul_right [IsSemiprimeRing R] {I : TwoSidedIdeal R} {x : R} :
    x ∈ I.annihilator ↔ ∀ a ∈ I, a * x = 0 := by
  rw [mem_annihilator]
  have hleft : (∀ a ∈ I, x * a = 0) ↔ x ∈ (Ring.leftAnnihilator (I : Set R) : Set R) := by
    simp [Ring.mem_leftAnnihilator]
  rw [hleft, IsSemiprimeRing.leftAnnihilator_eq_rightAnnihilator I, SetLike.mem_coe,
    Ring.mem_rightAnnihilator]
  simp only [SetLike.mem_coe]

/-- In a semiprime ring, `I * I.annihilator = ⊥`. -/
@[simp]
theorem mul_annihilator_eq_bot [IsSemiprimeRing R] (I : TwoSidedIdeal R) :
    I * I.annihilator = ⊥ :=
  le_bot_iff.mp <| mul_le.mpr fun a ha _ hx ↦ mem_annihilator_iff_mul_right.mp hx a ha

/-- In any unital ring, `I.annihilator * I = ⊥`. -/
@[simp]
theorem annihilator_mul_eq_bot (I : TwoSidedIdeal R) :
    I.annihilator * I = ⊥ :=
  le_bot_iff.mp <| mul_le.mpr fun _ hx a ha ↦ mem_annihilator.mp hx a ha

/-- Left ideal-multiplication adjunction for `TwoSidedIdeal.annihilator`:
`J ≤ I.annihilator ↔ J * I = ⊥`. -/
theorem le_annihilator_iff_mul_eq_bot {I J : TwoSidedIdeal R} :
    J ≤ I.annihilator ↔ J * I = ⊥ := by
  rw [← le_bot_iff, mul_le]
  refine ⟨fun h x hx a ha ↦ mem_annihilator.mp (h hx) a ha,
    fun h x hx ↦ mem_annihilator.mpr fun a ha ↦ (mem_bot R).mp (h x hx a ha)⟩

/-- Right ideal-multiplication adjunction for `TwoSidedIdeal.annihilator`:
`J ≤ I.annihilator ↔ I * J = ⊥`. -/
theorem le_annihilator_iff_mul_right_eq_bot [IsSemiprimeRing R] {I J : TwoSidedIdeal R} :
    J ≤ I.annihilator ↔ I * J = ⊥ := by
  rw [← le_bot_iff, mul_le]
  refine ⟨fun h x hx a ha ↦ mem_annihilator_iff_mul_right.mp (h ha) x hx,
    fun h x hx ↦ mem_annihilator_iff_mul_right.mpr fun a ha ↦ (mem_bot R).mp (h a ha x hx)⟩

end SemiprimeAnnihilator

section MinimalPrimeCompl

/-- The intersection `sInf ((⊥ : TwoSidedIdeal R).minimalPrimes \ {P})` of all minimal prime
two-sided ideals of `R` other than `P`. -/
def minimalPrimeCompl {R : Type*} [NonUnitalRing R] (P : TwoSidedIdeal R) : TwoSidedIdeal R :=
  sInf ((⊥ : TwoSidedIdeal R).minimalPrimes \ {P})

/-- Definitional expansion of `TwoSidedIdeal.minimalPrimeCompl`. -/
theorem minimalPrimeCompl_def {R : Type*} [NonUnitalRing R] (P : TwoSidedIdeal R) :
    P.minimalPrimeCompl = sInf ((⊥ : TwoSidedIdeal R).minimalPrimes \ {P}) :=
  rfl

variable {R : Type*} [Ring R] [IsSemiprimeRing R]

private lemma inf_minimalPrimeCompl_eq_bot {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    P ⊓ P.minimalPrimeCompl = ⊥ := by
  rw [minimalPrimeCompl_def, ← sInf_insert, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem hP, sInf_minimalPrimes_bot_eq_bot]

/-- When `(⊥ : TwoSidedIdeal R).minimalPrimes` is finite in a semiprime ring `R`, the complementary
intersection `P.minimalPrimeCompl` of any minimal prime `P` is nonzero. -/
theorem minimalPrimeCompl_ne_bot {P : TwoSidedIdeal R}
    (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    P.minimalPrimeCompl ≠ ⊥ := by
  rw [minimalPrimeCompl_def]
  exact (isIrredundant_iff.mp (IsSemiprimeRing.isIrredundant_minimalPrimes hfin)).2.2 P hP

/-- For any minimal prime `P` of a semiprime ring with finitely many minimal primes, the
annihilator of `P.minimalPrimeCompl` recovers `P`: `P.minimalPrimeCompl.annihilator = P`. -/
theorem annihilator_minimalPrimeCompl {P : TwoSidedIdeal R}
    (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    P.minimalPrimeCompl.annihilator = P := by
  refine le_antisymm ?_ ?_
  · have hmul : P.minimalPrimeCompl.annihilator * P.minimalPrimeCompl ≤ P :=
      (annihilator_mul_eq_bot P.minimalPrimeCompl).symm ▸ bot_le
    rcases (isPrime_of_mem_minimalPrimes hP).le_or_le hmul with hle | hcompl
    · exact hle
    · exfalso
      apply minimalPrimeCompl_ne_bot hfin hP
      have hbot : P.minimalPrimeCompl = P ⊓ P.minimalPrimeCompl :=
        (inf_of_le_right hcompl).symm
      rwa [inf_minimalPrimeCompl_eq_bot hP] at hbot
  · rw [le_annihilator_iff_mul_eq_bot, ← le_bot_iff]
    exact mul_le_inf.trans (inf_minimalPrimeCompl_eq_bot hP).le

/-- In a semiprime ring `R`, the annihilator of any minimal prime two-sided ideal `P` equals its
complementary intersection `P.minimalPrimeCompl`. -/
theorem annihilator_eq_minimalPrimeCompl {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    P.annihilator = P.minimalPrimeCompl := by
  refine le_antisymm ?_ ?_
  · rw [minimalPrimeCompl_def]
    refine le_sInf fun Q hQdiff ↦ ?_
    have hmul : P * P.annihilator ≤ Q := (mul_annihilator_eq_bot P).symm ▸ bot_le
    rcases (isPrime_of_mem_minimalPrimes hQdiff.1).le_or_le hmul with hPQ | hQle
    · exact absurd (eq_of_mem_minimalPrimes_of_le hQdiff.1 (isPrime_of_mem_minimalPrimes hP)
        bot_le hPQ).symm hQdiff.2
    · exact hQle
  · rw [le_annihilator_iff_mul_right_eq_bot, ← le_bot_iff]
    exact mul_le_inf.trans (inf_minimalPrimeCompl_eq_bot hP).le

/-- In a semiprime ring `R` with finitely many minimal primes, every minimal prime two-sided ideal
`P` is disjoint from `nonZeroDivisors R`. -/
theorem disjoint_nonZeroDivisors_of_mem_minimalPrimes {P : TwoSidedIdeal R}
    (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    Disjoint (P : Set R) (nonZeroDivisors R : Set R) := by
  rw [Set.disjoint_left]
  intro x hxP hxnzd
  have hne : P.minimalPrimeCompl ≠ ⊥ := minimalPrimeCompl_ne_bot hfin hP
  obtain ⟨y, hycompl, hy0⟩ : ∃ y ∈ P.minimalPrimeCompl, y ≠ 0 := by
    by_contra! hzero
    exact hne (le_bot_iff.mp fun z hz ↦ (mem_bot R).mpr (hzero z hz))
  have hyann : y ∈ P.annihilator := (annihilator_eq_minimalPrimeCompl hP).symm ▸ hycompl
  have hxy0 : x * y = 0 := mem_annihilator_iff_mul_right.mp hyann x hxP
  exact hy0 (hxnzd.1 y hxy0)

/-- In a semiprime ring `R` with finitely many minimal primes, every regular element
`c ∈ nonZeroDivisors R` remains a two-sided non-zero-divisor in the prime quotient `R ⧸ P` for
every minimal prime `P`. -/
theorem isRegular_quotient_of_mem_minimalPrimes {P : TwoSidedIdeal R}
    (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    ∀ c ∈ nonZeroDivisors R, Quotient.mk P c ∈ nonZeroDivisors (R ⧸ P) := by
  intro c hc
  rw [mem_nonZeroDivisors_iff]
  refine ⟨Quotient.forall.mpr fun x hx ↦ ?_, Quotient.forall.mpr fun x hx ↦ ?_⟩
  · rw [← map_mul, Quotient.eq_zero_iff_mem, ← annihilator_minimalPrimeCompl hfin hP,
      mem_annihilator] at hx
    rw [Quotient.eq_zero_iff_mem, ← annihilator_minimalPrimeCompl hfin hP,
      mem_annihilator]
    intro y hy
    exact hc.1 (x * y) (by rw [← _root_.mul_assoc]; exact hx y hy)
  · rw [← map_mul, Quotient.eq_zero_iff_mem, ← annihilator_minimalPrimeCompl hfin hP,
      mem_annihilator_iff_mul_right] at hx
    rw [Quotient.eq_zero_iff_mem, ← annihilator_minimalPrimeCompl hfin hP,
      mem_annihilator_iff_mul_right]
    intro y hy
    exact hc.2 (y * x) (by rw [_root_.mul_assoc]; exact hx y hy)

end MinimalPrimeCompl

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma isPrime_span_int_of_prime {p : ℤ} (hp : Prime p) :
    (Ideal.span {p}).toTwoSided.IsPrime := by
  rw [isPrime_iff_asIdeal_isPrime, Ideal.asIdeal_toTwoSided]
  exact Ideal.isPrime_span_singleton_of_prime hp

private lemma minimal_pair_eq_pair {R : Type*} [NonUnitalRing R] {P Q : TwoSidedIdeal R}
    (hPQ : ¬ P ≤ Q) (hQP : ¬ Q ≤ P) :
    {X : TwoSidedIdeal R | Minimal (· ∈ [P, Q]) X} = {P, Q} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, minimal_iff,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun ⟨hX, _⟩ ↦ hX, fun hX ↦ ⟨hX, fun K hK hKX ↦ ?_⟩⟩
  rcases hX with rfl | rfl <;> rcases hK with rfl | rfl
  · rfl
  · exact absurd hKX hQP
  · exact absurd hKX hPQ
  · rfl

/-- Concrete `[Nontrivial]` witness: `(⊥ : TwoSidedIdeal ℤ).minimalPrimes = {⊥}`. -/
theorem minimalPrimes_bot_int : (⊥ : TwoSidedIdeal ℤ).minimalPrimes = {⊥} :=
  minimalPrimes_eq_singleton_of_isPrime isCompletelyPrime_bot_int.isPrime

/-- Concrete witness over `ℤ`: the minimal primes above `6ℤ` are `2ℤ` and `3ℤ`. -/
theorem minimalPrimes_span_six_int :
    (Ideal.span {(6 : ℤ)}).toTwoSided.minimalPrimes =
      {(Ideal.span {(2 : ℤ)}).toTwoSided, (Ideal.span {(3 : ℤ)}).toTwoSided} := by
  let P₂ : TwoSidedIdeal ℤ := (Ideal.span {(2 : ℤ)}).toTwoSided
  let P₃ : TwoSidedIdeal ℤ := (Ideal.span {(3 : ℤ)}).toTwoSided
  let I₆ : TwoSidedIdeal ℤ := (Ideal.span {(6 : ℤ)}).toTwoSided
  have hprod : [P₂, P₃].prod ≤ I₆ := by
    simp only [List.prod_cons, List.prod_nil, one_eq_top, mul_top]
    exact mul_le.mpr fun x hx y hy ↦ by
      rw [Ideal.mem_toTwoSided, Ideal.mem_span_singleton] at hx hy ⊢
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, by ring⟩
  have h23 : ¬ P₂ ≤ P₃ := fun h ↦ by
    have hmem : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
      Ideal.mem_toTwoSided.mp (h (Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)))
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    omega
  have h32 : ¬ P₃ ≤ P₂ := fun h ↦ by
    have hmem : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
      Ideal.mem_toTwoSided.mp (h (Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)))
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    omega
  have hL : ∀ Q ∈ [P₂, P₃], Q.IsPrime ∧ I₆ ≤ Q := by
    intro Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl
    · refine ⟨isPrime_span_int_of_prime Int.prime_two, fun x hx ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx)
      exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨3 * k, by ring⟩)
    · refine ⟨isPrime_span_int_of_prime Int.prime_three, fun x hx ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx)
      exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨2 * k, by ring⟩)
  rw [minimalPrimes_eq_minimal_of_list_prod_le hL hprod]
  exact minimal_pair_eq_pair h23 h32

private lemma mem_span_two_zmod_six_iff {x : ZMod 6} :
    x ∈ (Ideal.span {(2 : ZMod 6)}).toTwoSided ↔ ∃ k : ZMod 6, x = 2 * k := by
  rw [Ideal.mem_toTwoSided, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, mul_comm]⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, mul_comm]⟩⟩

private lemma mem_span_three_zmod_six_iff {x : ZMod 6} :
    x ∈ (Ideal.span {(3 : ZMod 6)}).toTwoSided ↔ ∃ k : ZMod 6, x = 3 * k := by
  rw [Ideal.mem_toTwoSided, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, mul_comm]⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, mul_comm]⟩⟩

private lemma isPrime_span_two_zmod_six :
    (Ideal.span {(2 : ZMod 6)}).toTwoSided.IsPrime := by
  rw [isPrime_iff_isCompletelyPrime, isCompletelyPrime_iff, ne_eq, ← one_mem_iff]
  refine ⟨fun h1 ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_span_two_zmod_six_iff.mp h1
    revert k
    decide
  · simp only [mem_span_two_zmod_six_iff] at hab ⊢
    revert a b
    decide

private lemma isPrime_span_three_zmod_six :
    (Ideal.span {(3 : ZMod 6)}).toTwoSided.IsPrime := by
  rw [isPrime_iff_isCompletelyPrime, isCompletelyPrime_iff, ne_eq, ← one_mem_iff]
  refine ⟨fun h1 ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_span_three_zmod_six_iff.mp h1
    revert k
    decide
  · simp only [mem_span_three_zmod_six_iff] at hab ⊢
    revert a b
    decide

/-- `ZMod 6` is a semiprime ring. -/
theorem isSemiprimeRing_zmod_six : IsSemiprimeRing (ZMod 6) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  decide

/-- Concrete witness over `ZMod 6`: the minimal prime ideals of `ZMod 6` are `(2)` and `(3)`. -/
theorem minimalPrimes_bot_zmod_six :
    (⊥ : TwoSidedIdeal (ZMod 6)).minimalPrimes =
      {(Ideal.span {(2 : ZMod 6)}).toTwoSided, (Ideal.span {(3 : ZMod 6)}).toTwoSided} := by
  let P₂ : TwoSidedIdeal (ZMod 6) := (Ideal.span {(2 : ZMod 6)}).toTwoSided
  let P₃ : TwoSidedIdeal (ZMod 6) := (Ideal.span {(3 : ZMod 6)}).toTwoSided
  have hprod : [P₂, P₃].prod = ⊥ := by
    simp only [List.prod_cons, List.prod_nil, one_eq_top, mul_top]
    refine le_bot_iff.mp (mul_le.mpr fun x hx y hy ↦ ?_)
    obtain ⟨a, rfl⟩ := mem_span_two_zmod_six_iff.mp hx
    obtain ⟨b, rfl⟩ := mem_span_three_zmod_six_iff.mp hy
    rw [mem_bot]
    have h6 : (2 : ZMod 6) * 3 = 0 := by decide
    calc
      2 * a * (3 * b) = 2 * 3 * (a * b) := by ring
      _ = 0 := by rw [h6, zero_mul]
  have h23 : ¬ P₂ ≤ P₃ := fun h ↦ by
    have hmem : (2 : ZMod 6) ∈ P₃ :=
      h (mem_span_two_zmod_six_iff.mpr ⟨1, by rw [mul_one]⟩)
    obtain ⟨k, hk⟩ := mem_span_three_zmod_six_iff.mp hmem
    revert k
    decide
  have h32 : ¬ P₃ ≤ P₂ := fun h ↦ by
    have hmem : (3 : ZMod 6) ∈ P₂ :=
      h (mem_span_three_zmod_six_iff.mpr ⟨1, by rw [mul_one]⟩)
    obtain ⟨k, hk⟩ := mem_span_two_zmod_six_iff.mp hmem
    revert k
    decide
  have hL : ∀ Q ∈ [P₂, P₃], Q.IsPrime := by
    intro Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl
    · exact isPrime_span_two_zmod_six
    · exact isPrime_span_three_zmod_six
  rw [minimalPrimes_bot_eq_minimal_of_list_prod_eq_bot hL hprod]
  exact minimal_pair_eq_pair h23 h32

/-- `ZMod 6` has exactly `2` minimal prime ideals. -/
theorem ncard_minimalPrimes_bot_zmod_six :
    (⊥ : TwoSidedIdeal (ZMod 6)).minimalPrimes.ncard = 2 := by
  rw [minimalPrimes_bot_zmod_six, Set.ncard_pair]
  intro hEq
  have h2 : (2 : ZMod 6) ∈ (Ideal.span {(3 : ZMod 6)}).toTwoSided :=
    hEq ▸ mem_span_two_zmod_six_iff.mpr ⟨1, by rw [mul_one]⟩
  obtain ⟨k, hk⟩ := mem_span_three_zmod_six_iff.mp h2
  revert k
  decide

/-- Positive witness for `IsIrredundant` on the nontrivial semiprime ring `ZMod 6`: its two
minimal primes form an irredundant zero-intersection family. -/
theorem isIrredundant_minimalPrimes_bot_zmod_six :
    IsIrredundant (⊥ : TwoSidedIdeal (ZMod 6)).minimalPrimes := by
  let _ : IsSemiprimeRing (ZMod 6) := isSemiprimeRing_zmod_six
  refine IsSemiprimeRing.isIrredundant_minimalPrimes ?_
  rw [minimalPrimes_bot_zmod_six]
  exact Set.toFinite _

/-- In `ZMod 6`, the semiprime annihilator of `(2)` is `(3)`. -/
theorem annihilator_span_two_zmod_six :
    (Ideal.span {(2 : ZMod 6)}).toTwoSided.annihilator =
      (Ideal.span {(3 : ZMod 6)}).toTwoSided := by
  let _ : IsSemiprimeRing (ZMod 6) := isSemiprimeRing_zmod_six
  have hP₂ : (Ideal.span {(2 : ZMod 6)}).toTwoSided ∈ (⊥ : TwoSidedIdeal (ZMod 6)).minimalPrimes :=
    minimalPrimes_bot_zmod_six.symm ▸ Set.mem_insert _ _
  rw [annihilator_eq_minimalPrimeCompl hP₂, minimalPrimeCompl_def, minimalPrimes_bot_zmod_six]
  have hne : (Ideal.span {(3 : ZMod 6)}).toTwoSided ≠ (Ideal.span {(2 : ZMod 6)}).toTwoSided := by
    intro hEq
    have h3 : (3 : ZMod 6) ∈ (Ideal.span {(2 : ZMod 6)}).toTwoSided :=
      hEq ▸ mem_span_three_zmod_six_iff.mpr ⟨1, by rw [mul_one]⟩
    obtain ⟨k, hk⟩ := mem_span_two_zmod_six_iff.mp h3
    revert k
    decide
  have hdiff :
      ({(Ideal.span {(2 : ZMod 6)}).toTwoSided, (Ideal.span {(3 : ZMod 6)}).toTwoSided} :
        Set (TwoSidedIdeal (ZMod 6))) \ {(Ideal.span {(2 : ZMod 6)}).toTwoSided} =
      {(Ideal.span {(3 : ZMod 6)}).toTwoSided} := by
    ext Q
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd rfl h
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hne⟩
  rw [hdiff, sInf_singleton]

/-- In `ZMod 6`, the minimal prime `(2)` is disjoint from `nonZeroDivisors (ZMod 6)`. -/
theorem disjoint_nonZeroDivisors_span_two_zmod_six :
    Disjoint ((Ideal.span {(2 : ZMod 6)}).toTwoSided : Set (ZMod 6))
      (nonZeroDivisors (ZMod 6) : Set (ZMod 6)) := by
  let _ : IsSemiprimeRing (ZMod 6) := isSemiprimeRing_zmod_six
  refine disjoint_nonZeroDivisors_of_mem_minimalPrimes ?_ ?_
  · rw [minimalPrimes_bot_zmod_six]; exact Set.toFinite _
  · rw [minimalPrimes_bot_zmod_six]; exact Set.mem_insert _ _

/-- In `ZMod 6`, every non-zero-divisor maps to a non-zero-divisor in `ZMod 6 ⧸ (2)`. -/
theorem isRegular_quotient_span_two_zmod_six :
    ∀ c ∈ nonZeroDivisors (ZMod 6),
      Quotient.mk (Ideal.span {(2 : ZMod 6)}).toTwoSided c ∈
        nonZeroDivisors (ZMod 6 ⧸ (Ideal.span {(2 : ZMod 6)}).toTwoSided) := by
  let _ : IsSemiprimeRing (ZMod 6) := isSemiprimeRing_zmod_six
  refine isRegular_quotient_of_mem_minimalPrimes ?_ ?_
  · rw [minimalPrimes_bot_zmod_six]; exact Set.toFinite _
  · rw [minimalPrimes_bot_zmod_six]; exact Set.mem_insert _ _

/-- Concrete noncommutative `[Nontrivial]` witness: in `Matrix (Fin 2) (Fin 2) ℤ`, the unique
minimal prime two-sided ideal is `⊥`. -/
theorem minimalPrimes_bot_matrix_int :
    (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ)).minimalPrimes = {⊥} := by
  have _ : IsPrimeRing ℤ := ⟨isCompletelyPrime_bot_int.isPrime⟩
  have _ : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) := matrix_isPrimeRing_iff.mpr inferInstance
  exact minimalPrimes_bot_eq_singleton_of_isPrimeRing

/-- Positive noncommutative `[Nontrivial]` witness for `IsIrredundant` on
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem isIrredundant_minimalPrimes_bot_matrix_int :
    IsIrredundant (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ)).minimalPrimes := by
  have _ : IsPrimeRing ℤ := ⟨isCompletelyPrime_bot_int.isPrime⟩
  have _ : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) := matrix_isPrimeRing_iff.mpr inferInstance
  refine IsSemiprimeRing.isIrredundant_minimalPrimes ?_
  rw [minimalPrimes_bot_matrix_int]
  exact Set.finite_singleton ⊥

/-- Concrete noncommutative witness in `Matrix (Fin 2) (Fin 2) ℤ`: the minimal prime two-sided
ideals above `M₂(6ℤ)` are `M₂(2ℤ)` and `M₂(3ℤ)`. -/
theorem minimalPrimes_matrix_span_six_int :
    ((Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2)).minimalPrimes =
      {(Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2),
        (Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2)} := by
  let P₂ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ) :=
    (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)
  let P₃ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ) :=
    (Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2)
  let I₆ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ) :=
    (Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2)
  have hprod : [P₂, P₃].prod ≤ I₆ := by
    simp only [List.prod_cons, List.prod_nil, one_eq_top, mul_top]
    change (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2) *
        (Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2) ≤
      (Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2)
    rw [← matrix_mul (Fin 2)]
    refine matrix_monotone (Fin 2) (mul_le.mpr fun x hx y hy ↦ ?_)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hy)
    exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨a * b, by ring⟩)
  have h23 : ¬ P₂ ≤ P₃ := fun h ↦ by
    have hmem : Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℤ)) ∈ P₂ := by
      rw [mem_matrix]
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    have h00 := (mem_matrix _ _ _).mp (h hmem) 0 0
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp h00)
    simp at hk
    omega
  have h32 : ¬ P₃ ≤ P₂ := fun h ↦ by
    have hmem : Matrix.diagonal (fun _ : Fin 2 ↦ (3 : ℤ)) ∈ P₃ := by
      rw [mem_matrix]
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    have h00 := (mem_matrix _ _ _).mp (h hmem) 0 0
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp h00)
    simp at hk
    omega
  have hL : ∀ Q ∈ [P₂, P₃], Q.IsPrime ∧ I₆ ≤ Q := by
    intro Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl
    · refine ⟨matrix_isPrime_iff.mpr (isPrime_span_int_of_prime Int.prime_two),
        matrix_monotone (Fin 2) fun x hx ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx)
      exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨3 * k, by ring⟩)
    · refine ⟨matrix_isPrime_iff.mpr (isPrime_span_int_of_prime Int.prime_three),
        matrix_monotone (Fin 2) fun x hx ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx)
      exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨2 * k, by ring⟩)
  rw [minimalPrimes_eq_minimal_of_list_prod_le hL hprod]
  exact minimal_pair_eq_pair h23 h32

/-- Positive noncommutative `[Nontrivial]` witness for `IsIrredundant` with two minimal prime
ideals in the noncommutative semiprime quotient `M₂(ℤ) ⧸ M₂(6ℤ)`. -/
theorem isIrredundant_minimalPrimes_bot_quotient_matrix_span_six_int :
    IsIrredundant
      (⊥ : TwoSidedIdeal
        (Matrix (Fin 2) (Fin 2) ℤ ⧸
          (Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2))).minimalPrimes := by
  have _ : ((Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2)).IsSemiprime :=
    isSemiprime_matrix_span_six_int
  refine IsSemiprimeRing.isIrredundant_minimalPrimes ?_
  rw [← minimalPrimes_finite_iff_quotient, minimalPrimes_matrix_span_six_int]
  exact Set.toFinite _

/-- Negative `[Nontrivial]` witness for `IsIrredundant` over `ℤ`: `{⊥, 2ℤ}` is redundant
because removing `2ℤ` leaves `{⊥}` with intersection `⊥`. -/
theorem not_isIrredundant_bot_insert_span_two_int :
    ¬ IsIrredundant ({⊥, (Ideal.span {(2 : ℤ)}).toTwoSided} : Set (TwoSidedIdeal ℤ)) := by
  intro hirr
  have hne := (isIrredundant_iff.mp hirr).2.2
    (Ideal.span {(2 : ℤ)}).toTwoSided (Set.mem_insert_of_mem _ rfl)
  have hdiff : ({⊥, (Ideal.span {(2 : ℤ)}).toTwoSided} : Set (TwoSidedIdeal ℤ)) \
      {(Ideal.span {(2 : ℤ)}).toTwoSided} = {⊥} := by
    ext Q
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hQ, hne2⟩ ↦ hQ.resolve_right hne2, fun hQ ↦ ⟨Or.inl hQ, fun h0 ↦ ?_⟩⟩
    rw [hQ] at h0
    have h2 : (2 : ℤ) ∈ (⊥ : TwoSidedIdeal ℤ) :=
      h0 ▸ Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    rw [mem_bot] at h2
    omega
  rw [hdiff, sInf_singleton] at hne
  exact hne rfl

/-- Negative `[Nontrivial]` witness for `IsIrredundant` over `ℤ`: `{2ℤ, 3ℤ}` has nonzero
intersection `6ℤ ≠ ⊥`. -/
theorem not_isIrredundant_span_two_span_three_int :
    ¬ IsIrredundant
      ({(Ideal.span {(2 : ℤ)}).toTwoSided, (Ideal.span {(3 : ℤ)}).toTwoSided} :
        Set (TwoSidedIdeal ℤ)) := by
  intro hirr
  have hsInf := (isIrredundant_iff.mp hirr).2.1
  have h6 : (6 : ℤ) ∈ sInf
      ({(Ideal.span {(2 : ℤ)}).toTwoSided, (Ideal.span {(3 : ℤ)}).toTwoSided} :
        Set (TwoSidedIdeal ℤ)) := by
    rw [mem_sInf]
    rintro Q (rfl | rfl)
    · exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨3, by ring⟩)
    · exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨2, by ring⟩)
  rw [hsInf, mem_bot] at h6
  omega

/-- Negative noncommutative `[Nontrivial]` witness for `IsIrredundant` in
`Matrix (Fin 2) (Fin 2) ℤ`: `{⊥, M₂(2ℤ)}` is redundant. -/
theorem not_isIrredundant_bot_insert_matrix_span_two_int :
    ¬ IsIrredundant
      ({⊥, (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)} :
        Set (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ))) := by
  intro hirr
  have hne := (isIrredundant_iff.mp hirr).2.2
    ((Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)) (Set.mem_insert_of_mem _ rfl)
  have hdiff : ({⊥, (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)} :
        Set (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ))) \
      {(Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)} = {⊥} := by
    ext Q
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hQ, hne2⟩ ↦ hQ.resolve_right hne2, fun hQ ↦ ⟨Or.inl hQ, fun h0 ↦ ?_⟩⟩
    rw [hQ] at h0
    have hmem : Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℤ)) ∈
        (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2) := by
      rw [mem_matrix]
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [← h0, mem_bot] at hmem
    have h00 := congr($hmem 0 0)
    simp at h00
  rw [hdiff, sInf_singleton] at hne
  exact hne rfl

end Witnesses

end TwoSidedIdeal
