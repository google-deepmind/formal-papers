module

public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Associated Primes, Symbolic Powers, and Non-Principality of Monomial Ideals

Building on `PaperLib.RingTheory.MvPolynomial.MonomialIdeal` and
`PaperLib.RingTheory.Ideal.SymbolicPower`, this module develops the associated-prime,
symbolic-power, and non-principality theory of monomial ideals in `MvPolynomial σ R`:

1. **Symbolic powers of coordinate variable primes**:
   ordinary powers `coordVarIdeal R S ^ n` are characterized by `S`-degree
   (`MvPolynomial.mem_pow_coordVarIdeal_iff`), coincide with symbolic powers over reduced integral
   domains (`MvPolynomial.symbolicPow_coordVarIdeal`), and for any ideal `I` in a Noetherian
   ring the associated primes of `R ⧸ I.minimalSymbolicPow n` (`n ≠ 0`) equal `I.minimalPrimes`
   (`Ideal.associatedPrimes_quotient_minimalSymbolicPow`), yielding `Ass(R ⧸ I) = Min(I)` for
   squarefree monomial ideals
   (`IsSquarefreeMonomialIdeal.associatedPrimes_quotient_eq_minimalPrimes`).
2. **Monomial annihilators and associated primes of monomial ideals**:
   over a Noetherian integral domain and finite variable set `σ`, every prime monomial ideal and
   every associated or minimal prime of a proper monomial ideal `I` is a coordinate variable prime
   (`IsMonomialIdeal.eq_coordVarIdeal_of_isPrime`,
   `IsMonomialIdeal.associatedPrimes_quotient_subset_range_coordVarIdeal`,
   `IsMonomialIdeal.minimalPrimes_subset_range_coordVarIdeal`), every associated coordinate prime
   is realized as `I.colon {monomial α 1}`
   (`IsMonomialIdeal.exists_monomial_colon_eq_coordVarIdeal`), and
   `idealOfVars σ K ∈ Ass(R ⧸ I)` iff some monomial outside `I` is sent into `I` by every
   variable (`IsMonomialIdeal.idealOfVars_mem_associatedPrimes_iff`).
3. **Non-principality of powers**:
   every power `I ^ t` (`1 ≤ t`) of a non-principal monomial ideal over an integral domain remains
   non-principal (`IsMonomialIdeal.not_isPrincipal_pow`).

## Main declarations

- `MvPolynomial.mem_pow_coordVarIdeal_iff`, `MvPolynomial.mem_pow_coordVarIdeal_finset_iff`,
  `MvPolynomial.monomial_one_mem_pow_coordVarIdeal_finset_iff`,
  `MvPolynomial.symbolicPow_coordVarIdeal`
- `Ideal.associatedPrimes_quotient_minimalSymbolicPow`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.associatedPrimes_quotient_eq_minimalPrimes`
- `MvPolynomial.IsMonomialIdeal.eq_coordVarIdeal_of_isPrime`,
  `MvPolynomial.IsMonomialIdeal.associatedPrimes_quotient_subset_range_coordVarIdeal`,
  `MvPolynomial.IsMonomialIdeal.minimalPrimes_subset_range_coordVarIdeal`,
  `MvPolynomial.IsMonomialIdeal.exists_monomial_colon_eq_coordVarIdeal`,
  `MvPolynomial.IsMonomialIdeal.idealOfVars_mem_associatedPrimes_iff`
- `MvPolynomial.IsMonomialIdeal.not_isPrincipal_pow`

## References

* Mircea Cimpoeas, Mehrdad Nasernejad, Ayesha Asloob Qureshi, *On the Fluctuations of Associated
  Primes and Depths of Powers of Monomial Ideals*, arXiv:2610.27916 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Powers and symbolic powers of coordinate variable prime ideals -/

section CoordVarPowers

variable {σ R : Type*}

private lemma monomial_eq_C_mul_monomial_one [CommSemiring R] (m : σ →₀ ℕ) (r : R) :
    monomial m r = C r * monomial m (1 : R) := by
  rw [C_mul_monomial, mul_one]

private lemma coeff_filter_monomial_sum [CommSemiring R] (f : MvPolynomial σ R)
    (P : (σ →₀ ℕ) → Prop) [DecidablePred P] (m : σ →₀ ℕ) :
    (∑ α ∈ f.support with P α, monomial α (f.coeff α)).coeff m =
      if P m then f.coeff m else 0 := by
  classical
  rw [coeff_sum]
  split_ifs with hmP
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · rw [coeff_monomial, ite_eq_left rfl]
      · intro α _ hαm; rw [coeff_monomial, ite_eq_right hαm.symm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmP⟩))
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [coeff_monomial]
      exact ite_eq_right fun heq : m = α ↦ hm (heq.symm ▸ (Finset.mem_filter.mp hα).1)
  · refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [coeff_monomial]
    exact ite_eq_right fun heq : m = α ↦ hmP (heq.symm ▸ (Finset.mem_filter.mp hα).2)

private lemma sum_filter_support_add {S : Set σ} [DecidablePred (· ∈ S)] (α β : σ →₀ ℕ) :
    ∑ i ∈ (α + β).support with i ∈ S, (α + β) i =
      (∑ i ∈ α.support with i ∈ S, α i) + (∑ i ∈ β.support with i ∈ S, β i) := by
  classical
  set T : Finset σ := (α.support ∪ β.support).filter (· ∈ S)
  have hsub₁ : (α + β).support.filter (· ∈ S) ⊆ T := fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finsupp.support_add hi1, hi2⟩
  have hsub₂ : α.support.filter (· ∈ S) ⊆ T := fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi1, hi2⟩
  have hsub₃ : β.support.filter (· ∈ S) ⊆ T := fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi1, hi2⟩
  have heq₁ : ∑ i ∈ (α + β).support with i ∈ S, (α + β) i = ∑ i ∈ T, (α + β) i :=
    Finset.sum_subset hsub₁ fun i hiT hi ↦ by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne,
        (Finset.mem_filter.mp hiT).2⟩)
  have heq₂ : ∑ i ∈ α.support with i ∈ S, α i = ∑ i ∈ T, α i :=
    Finset.sum_subset hsub₂ fun i hiT hi ↦ by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne,
        (Finset.mem_filter.mp hiT).2⟩)
  have heq₃ : ∑ i ∈ β.support with i ∈ S, β i = ∑ i ∈ T, β i :=
    Finset.sum_subset hsub₃ fun i hiT hi ↦ by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne,
        (Finset.mem_filter.mp hiT).2⟩)
  rw [heq₁, heq₂, heq₃, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma monomial_one_mem_pow_coordVarIdeal [CommSemiring R] {S : Set σ}
    [DecidablePred (· ∈ S)] {n : ℕ} {m : σ →₀ ℕ}
    (hm : n ≤ ∑ i ∈ m.support with i ∈ S, m i) :
    monomial m (1 : R) ∈ coordVarIdeal R S ^ n := by
  classical
  induction n generalizing m with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have hpos : 0 < ∑ i ∈ m.support with i ∈ S, m i := Nat.lt_of_lt_of_le (Nat.succ_pos n) hm
    obtain ⟨j, hjf, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨hj_supp, hjS⟩ := Finset.mem_filter.mp hjf
    let m' : σ →₀ ℕ := m - Finsupp.single j 1
    have hmj : m = m' + Finsupp.single j 1 := by
      ext i
      rw [add_apply, Finsupp.tsub_apply]
      by_cases hij : i = j
      · subst hij; rw [Finsupp.single_eq_same]
        have hm_pos : 0 < m i := (Finsupp.mem_support_iff.mp hj_supp).pos
        omega
      · rw [Finsupp.single_eq_of_ne hij, Nat.sub_zero, add_zero]
    have hm'_sum : ∑ i ∈ m'.support with i ∈ S, m' i + 1 =
        ∑ i ∈ m.support with i ∈ S, m i := by
      have hsingle : ∑ i ∈ (Finsupp.single j 1 : σ →₀ ℕ).support with i ∈ S,
          (Finsupp.single j 1 : σ →₀ ℕ) i = 1 := by
        rw [Finsupp.support_single j one_ne_zero, Finset.filter_singleton,
          ite_eq_left hjS, Finset.sum_singleton, Finsupp.single_eq_same]
      have hadd := sum_filter_support_add (S := S) m' (Finsupp.single j 1)
      rw [← hmj, hsingle] at hadd
      exact hadd.symm
    have hm'_le : n ≤ ∑ i ∈ m'.support with i ∈ S, m' i := by omega
    have hmul : monomial m (1 : R) = monomial m' 1 * X j := by
      rw [hmj, X, monomial_mul_monomial, mul_one]
    have hXj : (X j : MvPolynomial σ R) ∈ coordVarIdeal R S := by
      rw [coordVarIdeal_def]
      exact Ideal.subset_span ⟨j, hjS, rfl⟩
    rw [hmul, pow_succ]
    exact Ideal.mul_mem_mul (ih hm'_le) hXj

/-- Membership characterization for ordinary powers `coordVarIdeal R S ^ n`: `f` belongs to
`(X_i : i ∈ S) ^ n` iff every monomial in `f.support` has total `S`-degree at least `n`. -/
@[grind =]
theorem mem_pow_coordVarIdeal_iff [CommSemiring R] {S : Set σ} [DecidablePred (· ∈ S)]
    {n : ℕ} {f : MvPolynomial σ R} :
    f ∈ coordVarIdeal R S ^ n ↔ ∀ m ∈ f.support, n ≤ ∑ i ∈ m.support with i ∈ S, m i := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · induction n generalizing f with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf
        (fun a ha b hb m hm ↦ ?_) (fun p q hp hq m hm ↦ ?_)
      · obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul a b hm)
        have h1 : n ≤ ∑ i ∈ m₁.support with i ∈ S, m₁ i := ih ha m₁ hm₁
        obtain ⟨i, hiS, him₂⟩ := (mem_coordVarIdeal_iff R).mp hb m₂ hm₂
        have h2 : 1 ≤ ∑ j ∈ m₂.support with j ∈ S, m₂ j := by
          have hmem : i ∈ m₂.support.filter (· ∈ S) :=
            Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr him₂, hiS⟩
          exact (Nat.one_le_iff_ne_zero.mpr him₂).trans
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
        rw [sum_filter_support_add]
        omega
      · rcases Finset.mem_union.mp (support_add hm) with hm' | hm'
        · exact hp m hm'
        · exact hq m hm'
  · rw [f.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    rw [monomial_eq_C_mul_monomial_one]
    exact Ideal.mul_mem_left _ _ (monomial_one_mem_pow_coordVarIdeal (hf m hm))

/-- Finite-subset specialization of `mem_pow_coordVarIdeal_iff`. -/
@[grind =]
theorem mem_pow_coordVarIdeal_finset_iff [CommSemiring R] {S : Finset σ} {n : ℕ}
    {f : MvPolynomial σ R} :
    f ∈ coordVarIdeal R (S : Set σ) ^ n ↔ ∀ m ∈ f.support, n ≤ ∑ i ∈ S, m i := by
  classical
  rw [mem_pow_coordVarIdeal_iff]
  refine forall₂_congr fun m _ ↦ ?_
  have heq : ∑ i ∈ m.support with i ∈ (S : Set σ), m i = ∑ i ∈ S, m i := by
    have h1 : m.support.filter (· ∈ (S : Set σ)) ⊆ S := fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine Finset.sum_subset h1 fun i hiS hi ↦ ?_
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hiS⟩)
  rw [heq]

/-- Monomial membership criterion for `coordVarIdeal R (S : Set σ) ^ n` over `[Nontrivial R]`. -/
@[simp, grind =]
theorem monomial_one_mem_pow_coordVarIdeal_finset_iff [CommSemiring R] [Nontrivial R]
    {S : Finset σ} {n : ℕ} {α : σ →₀ ℕ} :
    monomial α (1 : R) ∈ coordVarIdeal R (S : Set σ) ^ n ↔ n ≤ ∑ i ∈ S, α i := by
  classical
  rw [mem_pow_coordVarIdeal_finset_iff, support_monomial, ite_eq_right one_ne_zero]
  simp

private noncomputable def sDegOf (S : Set σ) [DecidablePred (· ∈ S)] (m : σ →₀ ℕ) : ℕ :=
  ∑ i ∈ m.support with i ∈ S, m i

private lemma sDegOf_add {S : Set σ} [DecidablePred (· ∈ S)] (m₁ m₂ : σ →₀ ℕ) :
    sDegOf S (m₁ + m₂) = sDegOf S m₁ + sDegOf S m₂ :=
  sum_filter_support_add m₁ m₂

/-- **Symbolic powers of coordinate variable prime ideals equal ordinary powers.**
Over `[CommSemiring R] [Nontrivial R] [NoZeroDivisors R]`, `(coordVarIdeal R S).symbolicPow n`
coincides with `coordVarIdeal R S ^ n` for every `n : ℕ`. -/
theorem symbolicPow_coordVarIdeal [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]
    (S : Set σ) (n : ℕ) :
    have : (coordVarIdeal R S).IsPrime := isPrime_coordVarIdeal R S
    (coordVarIdeal R S).symbolicPow n = coordVarIdeal R S ^ n := by
  classical
  have : (coordVarIdeal R S).IsPrime := isPrime_coordVarIdeal R S
  refine le_antisymm ?_ (Ideal.pow_le_symbolicPow _ n)
  intro f hf
  obtain ⟨s, hs, hsf⟩ := Ideal.mem_symbolicPow_iff.mp hf
  by_contra hf_not
  rw [mem_pow_coordVarIdeal_iff] at hf_not
  push Not at hf_not
  let B : Finset (σ →₀ ℕ) := f.support.filter fun m ↦ sDegOf S m < n
  have hB_ne : B.Nonempty := by
    obtain ⟨m, hm, hlt⟩ := hf_not
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩
  obtain ⟨m₀, hm₀B, hm₀_min⟩ := B.exists_min_image (sDegOf S) hB_ne
  let d : ℕ := sDegOf S m₀
  have hd_lt : d < n := (Finset.mem_filter.mp hm₀B).2
  have hm_ge : ∀ m ∈ f.support, d ≤ sDegOf S m := fun m hm ↦ by
    by_cases hlt : sDegOf S m < n
    · exact hm₀_min m (Finset.mem_filter.mpr ⟨hm, hlt⟩)
    · exact le_trans hd_lt.le (le_of_not_gt hlt)
  let s₀ := ∑ α ∈ s.support with sDegOf S α = 0, monomial α (s.coeff α)
  let fd := ∑ β ∈ f.support with sDegOf S β = d, monomial β (f.coeff β)
  have hs₀_ne : s₀ ≠ 0 := by
    rw [mem_coordVarIdeal_iff] at hs; push Not at hs
    obtain ⟨α₀, hα₀, hα₀z⟩ := hs
    have hα₀_deg : sDegOf S α₀ = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hα₀z i (Finset.mem_filter.mp hi).2]
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff α₀) h0
    rw [coeff_filter_monomial_sum, ite_eq_left hα₀_deg] at hc
    exact mem_support_iff.mp hα₀ (by simpa using hc)
  have hfd_ne : fd ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff m₀) h0
    rw [coeff_filter_monomial_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp (Finset.mem_filter.mp hm₀B).1 (by simpa using hc)
  have hmul_ne : s₀ * fd ≠ 0 := mul_ne_zero hs₀_ne hfd_ne
  obtain ⟨γ, hγ⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hmul_ne)
  have hγ_deg : sDegOf S γ = d := by
    obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (support_mul s₀ fd hγ)
    have hα0 : sDegOf S α = 0 := by
      by_contra hne
      have hc := mem_support_iff.mp hα
      rw [coeff_filter_monomial_sum, ite_eq_right hne] at hc
      exact hc rfl
    have hβd : sDegOf S β = d := by
      by_contra hne
      have hc := mem_support_iff.mp hβ
      rw [coeff_filter_monomial_sum, ite_eq_right hne] at hc
      exact hc rfl
    rw [sDegOf_add, hα0, hβd, zero_add]
  have hcoeff_eq : (s * f).coeff γ = (s₀ * fd).coeff γ := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = γ := Finset.mem_antidiagonal.mp hpq
    by_cases hs0 : s.coeff pq.1 = 0
    · change s.coeff pq.1 * f.coeff pq.2 = s₀.coeff pq.1 * fd.coeff pq.2
      rw [coeff_filter_monomial_sum, hs0, zero_mul]
      split_ifs <;> exact (zero_mul _).symm
    by_cases hf0 : f.coeff pq.2 = 0
    · change s.coeff pq.1 * f.coeff pq.2 = s₀.coeff pq.1 * fd.coeff pq.2
      rw [coeff_filter_monomial_sum (f := f), hf0, mul_zero]
      split_ifs <;> exact (mul_zero _).symm
    have hsum_deg : sDegOf S pq.1 + sDegOf S pq.2 = d := by
      rw [← sDegOf_add, hpq_eq, hγ_deg]
    have hge_d : d ≤ sDegOf S pq.2 := hm_ge pq.2 (mem_support_iff.mpr hf0)
    have h1 : sDegOf S pq.1 = 0 := by omega
    have h2 : sDegOf S pq.2 = d := by omega
    change s.coeff pq.1 * f.coeff pq.2 = s₀.coeff pq.1 * fd.coeff pq.2
    rw [coeff_filter_monomial_sum, coeff_filter_monomial_sum, ite_eq_left h1, ite_eq_left h2]
  have hγ_supp : γ ∈ (s * f).support :=
    mem_support_iff.mpr (hcoeff_eq ▸ mem_support_iff.mp hγ)
  have hle : sDegOf S γ ≥ n := (mem_pow_coordVarIdeal_iff.mp hsf) γ hγ_supp
  omega

end CoordVarPowers

end MvPolynomial

namespace Ideal

/-- **Associated primes of minimal-prime symbolic powers.** Over a Noetherian commutative ring `R`,
for every ideal `I` and every positive exponent `n ≠ 0`, the associated primes of
`R ⧸ I.minimalSymbolicPow n` coincide with `I.minimalPrimes`. -/
theorem associatedPrimes_quotient_minimalSymbolicPow {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {n : ℕ} (hn : n ≠ 0) :
    associatedPrimes R (R ⧸ I.minimalSymbolicPow n) = I.minimalPrimes := by
  classical
  have hfin : I.minimalPrimes.Finite := finite_minimalPrimes_of_isNoetherianRing R I
  let minFin : Finset (Ideal R) := hfin.toFinset
  have hprime_min : ∀ ⦃p⦄, p ∈ minFin → p.IsPrime := fun p hp ↦
    ((hfin.mem_toFinset).mp hp).isPrime
  let comp (p : Ideal R) : Ideal R :=
    if hp : p ∈ minFin then
      have : p.IsPrime := hprime_min hp
      p.symbolicPow n
    else ⊤
  have hcomp_eq : ∀ {p : Ideal R} [p.IsPrime] (hp : p ∈ minFin),
      comp p = p.symbolicPow n := fun hp ↦ by
    simp only [comp, dite_eq_left hp]
  let t : Finset (Ideal R) := minFin.image comp
  have ht_decomp : (I.minimalSymbolicPow n).IsMinimalPrimaryDecomposition t := by
    refine isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine le_antisymm ?_ ?_
      · intro x hx
        rw [mem_minimalSymbolicPow_iff]
        rintro ⟨p, hp⟩
        have hp_fin : p ∈ minFin := hfin.mem_toFinset.mpr hp
        have hmem_t : comp p ∈ t := Finset.mem_image_of_mem comp hp_fin
        have hx' := (Finset.inf_le (f := id) hmem_t) hx
        have : p.IsPrime := hp.isPrime
        simpa only [id_eq, hcomp_eq hp_fin] using hx'
      · refine Finset.le_inf fun Q hQt ↦ ?_
        obtain ⟨p, hp_fin, rfl⟩ := Finset.mem_image.mp hQt
        have hp : p ∈ I.minimalPrimes := hfin.mem_toFinset.mp hp_fin
        intro x hx
        rw [mem_minimalSymbolicPow_iff] at hx
        have : p.IsPrime := hp.isPrime
        rw [hcomp_eq hp_fin]
        exact hx ⟨p, hp⟩
    · intro Q hQ
      obtain ⟨p, hp_fin, rfl⟩ := Finset.mem_image.mp hQ
      have : p.IsPrime := hprime_min hp_fin
      rw [hcomp_eq hp_fin]
      exact isPrimary_symbolicPow hn
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
      have : p₁.IsPrime := hprime_min hp₁
      have : p₂.IsPrime := hprime_min hp₂
      rw [Function.onFun, hcomp_eq hp₁, hcomp_eq hp₂,
        radical_symbolicPow hn, radical_symbolicPow hn]
      intro heq
      cases heq
      exact hne rfl
    · intro Q hQ hle
      obtain ⟨p, hp_fin, rfl⟩ := Finset.mem_image.mp hQ
      have hp : p ∈ I.minimalPrimes := hfin.mem_toFinset.mp hp_fin
      have : p.IsPrime := hp.isPrime
      have hwit (q : minFin.erase p) : ∃ a ∈ q.val, a ∉ p := by
        obtain ⟨hqne, hq_fin⟩ := Finset.mem_erase.mp q.property
        have hq : q.val ∈ I.minimalPrimes := hfin.mem_toFinset.mp hq_fin
        have hnotle : ¬ q.val ≤ p := fun hqp ↦ hqne (le_antisymm hqp (hp.2 hq.1 hqp))
        exact not_le_iff_exists_mem_notMem.mp hnotle
      choose aq haq_mem haq_notMem using hwit
      let prodElem : R := ∏ q ∈ (minFin.erase p).attach, aq q ^ n
      have hprod_in_inf : prodElem ∈ (t.erase (comp p)).inf id := by
        rw [Submodule.mem_finsetInf]
        intro J hJ
        rw [id_eq]
        obtain ⟨hJne, hJt⟩ := Finset.mem_erase.mp hJ
        obtain ⟨q, hq_fin, rfl⟩ := Finset.mem_image.mp hJt
        have hqp_ne : q ≠ p := fun heq ↦ hJne (congrArg comp heq)
        let q' : minFin.erase p := ⟨q, Finset.mem_erase.mpr ⟨hqp_ne, hq_fin⟩⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : minFin.erase p ↦ aq x ^ n)
          (Finset.mem_attach _ q')
        have : q.IsPrime := hprime_min hq_fin
        rw [hcomp_eq hq_fin]
        have hmem_pow : aq q' ^ n ∈ q.symbolicPow n :=
          pow_le_symbolicPow q n (pow_mem_pow (haq_mem q') n)
        dsimp only [prodElem]
        rw [hc, mul_comm]
        exact Ideal.mul_mem_left _ c hmem_pow
      have hprod_in_p : prodElem ∈ p :=
        (hcomp_eq hp_fin ▸ symbolicPow_le_self hn) (hle hprod_in_inf)
      obtain ⟨q, _, hmem_q⟩ := ‹p.IsPrime›.prod_mem_iff.mp hprod_in_p
      exact haq_notMem q (‹p.IsPrime›.mem_of_pow_mem n hmem_q)
  rw [← ideal_associatedPrimes_eq_quotient, ← image_radical_eq_associatedPrimes_ideal ht_decomp]
  ext Q
  simp only [Set.mem_image, Finset.mem_coe, t, Finset.mem_image, minFin, hfin.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have : p.IsPrime := hp.isPrime
    rwa [hcomp_eq (hfin.mem_toFinset.mpr hp), radical_symbolicPow hn]
  · intro hQ
    have : Q.IsPrime := hQ.isPrime
    refine ⟨comp Q, ⟨Q, hQ, rfl⟩, ?_⟩
    rw [hcomp_eq (hfin.mem_toFinset.mpr hQ), radical_symbolicPow hn]

end Ideal

namespace MvPolynomial

/-! ### 2. Associated primes and monomial annihilators of monomial ideals -/

section MonomialAss

variable {σ R : Type*}

/-- Every prime monomial ideal over `[CommSemiring R]` is a coordinate variable ideal
`coordVarIdeal R S`. -/
theorem IsMonomialIdeal.eq_coordVarIdeal_of_isPrime [CommSemiring R]
    {P : Ideal (MvPolynomial σ R)} (hmon : IsMonomialIdeal P) (hprime : P.IsPrime) :
    P = coordVarIdeal R {i : σ | X i ∈ P} := by
  classical
  refine le_antisymm (fun f hf ↦ ?_)
    (by rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; exact hi)
  rw [mem_coordVarIdeal_iff]
  intro m hm
  have hm_mem : monomial m (1 : R) ∈ P := hmon.mem_iff.mp hf m hm
  have hprod : (∏ i ∈ m.support, (X i : MvPolynomial σ R) ^ m i) ∈ P := by
    simpa [monomial_eq] using hm_mem
  obtain ⟨i, hi_supp, hiP⟩ := hprime.prod_mem_iff.mp hprod
  exact ⟨i, hprime.mem_of_pow_mem _ hiP, Finsupp.mem_support_iff.mp hi_supp⟩

/-- Every squarefree monomial ideal over a Noetherian reduced commutative ring has
`Ass(R ⧸ I) = Min(I)`. -/
theorem IsSquarefreeMonomialIdeal.associatedPrimes_quotient_eq_minimalPrimes [CommRing R]
    [IsReduced R] [IsNoetherianRing R] [Finite σ] {I : Ideal (MvPolynomial σ R)}
    (hsq : IsSquarefreeMonomialIdeal I) :
    associatedPrimes (MvPolynomial σ R) (MvPolynomial σ R ⧸ I) = I.minimalPrimes := by
  have hrad : I.minimalSymbolicPow 1 = I := by
    rw [Ideal.minimalSymbolicPow_one_eq_radical, hsq.isRadical.radical]
  have hass := Ideal.associatedPrimes_quotient_minimalSymbolicPow (I := I) one_ne_zero
  rwa [hrad] at hass

private lemma associatedPrimes_quotient_inf_subset {A : Type*} [CommRing A] (I J : Ideal A) :
    associatedPrimes A (A ⧸ (I ⊓ J)) ⊆
      associatedPrimes A (A ⧸ I) ∪ associatedPrimes A (A ⧸ J) := by
  let φ : (A ⧸ (I ⊓ J)) →ₗ[A] (A ⧸ I) × (A ⧸ J) :=
    (Ideal.Quotient.factorₐ A inf_le_left).toLinearMap.prod
      (Ideal.Quotient.factorₐ A inf_le_right).toLinearMap
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Prod.ext_iff] at hxy
    exact Ideal.Quotient.eq.mpr ⟨Ideal.Quotient.eq.mp hxy.1, Ideal.Quotient.eq.mp hxy.2⟩
  exact (associatedPrimes.subset_of_injective hφ_inj).trans (associatedPrimes.prod A _ _).subset

private lemma associatedPrimes_quotient_finsetInf_subset {A ι : Type*} [CommRing A]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ideal A) :
    associatedPrimes A (A ⧸ s.inf f) ⊆ ⋃ i ∈ s, associatedPrimes A (A ⧸ f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.inf_singleton]
    exact Set.subset_iUnion_of_subset a (Set.subset_iUnion_of_subset (Finset.mem_singleton_self a)
      Set.Subset.rfl)
  | cons a s ha hs_ne ih =>
    rw [Finset.inf_cons, Finset.cons_eq_insert, Finset.set_biUnion_insert]
    exact (associatedPrimes_quotient_inf_subset (f a) (s.inf f)).trans
      (Set.union_subset Set.subset_union_left (ih.trans Set.subset_union_right))

/-- Over `[CommRing R] [IsDomain R] [IsNoetherianRing R] [Finite σ]`, every associated prime of
a proper monomial ideal `I` is a coordinate variable prime `coordVarIdeal R (S : Set σ)` for some
`S : Finset σ`. -/
theorem IsMonomialIdeal.associatedPrimes_quotient_subset_range_coordVarIdeal [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Finite σ] {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    associatedPrimes (MvPolynomial σ R) (MvPolynomial σ R ⧸ I) ⊆
      Set.range (fun S : Finset σ ↦ coordVarIdeal R (S : Set σ)) := by
  obtain ⟨s, hs_ne, hs_inf, _⟩ := hI.exists_finset_inf_purePowerIdeal_isPrimary hne
  intro P hP
  rw [hs_inf] at hP
  have hmem := associatedPrimes_quotient_finsetInf_subset s hs_ne (purePowerIdeal R) hP
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨a, _, haP⟩ := hmem
  rw [associatedPrimes.eq_singleton_of_isPrimary (isPrimary_purePowerIdeal R a),
    Set.mem_singleton_iff, radical_purePowerIdeal] at haP
  exact ⟨a.support, haP.symm⟩

/-- Over `[CommRing R] [IsDomain R] [IsNoetherianRing R] [Finite σ]`, every minimal prime of a
proper monomial ideal `I` is a coordinate variable prime `coordVarIdeal R (S : Set σ)` for some
`S : Finset σ`. -/
theorem IsMonomialIdeal.minimalPrimes_subset_range_coordVarIdeal [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Finite σ] {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I)
    (hne : I ≠ ⊤) :
    I.minimalPrimes ⊆ Set.range (fun S : Finset σ ↦ coordVarIdeal R (S : Set σ)) := by
  intro P hP
  have hP_ass : P ∈ associatedPrimes (MvPolynomial σ R) (MvPolynomial σ R ⧸ I) := by
    have hP_ann :
        P ∈ (Module.annihilator (MvPolynomial σ R) (MvPolynomial σ R ⧸ I)).minimalPrimes := by
      simpa only [Ideal.annihilator_quotient] using hP
    exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ hP_ann
  exact hI.associatedPrimes_quotient_subset_range_coordVarIdeal hne hP_ass

private lemma monomial_notMem_coordVarIdeal_iff [CommSemiring R] [Nontrivial R]
    {S : Set σ} {β : σ →₀ ℕ} :
    monomial β (1 : R) ∉ coordVarIdeal R S ↔ ∀ i ∈ S, β i = 0 := by
  classical
  rw [mem_coordVarIdeal_iff, support_monomial, ite_eq_right one_ne_zero]
  simp

/-- **Monomial annihilator witness for associated coordinate primes.** Over
`[CommRing R] [IsDomain R] [IsNoetherianRing R] [Finite σ]`, if `coordVarIdeal R S` is an
associated prime of `MvPolynomial σ R ⧸ I` for a monomial ideal `I`, then
`coordVarIdeal R S = I.colon {monomial α 1}` for some exponent `α` with `monomial α 1 ∉ I`. -/
theorem IsMonomialIdeal.exists_monomial_colon_eq_coordVarIdeal [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Finite σ] {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) {S : Set σ}
    (hP : coordVarIdeal R S ∈ associatedPrimes (MvPolynomial σ R) (MvPolynomial σ R ⧸ I)) :
    ∃ α : σ →₀ ℕ, monomial α (1 : R) ∉ I ∧
      I.colon ({monomial α (1 : R)} : Set (MvPolynomial σ R)) = coordVarIdeal R S := by
  classical
  rw [← Ideal.ideal_associatedPrimes_eq_quotient] at hP
  obtain ⟨_, f, hf⟩ :=
    (Submodule.isAssociatedPrime_iff (N := I)).mp (Submodule.AssociatePrimes.mem_iff.mp hP)
  have hf_notI : f ∉ I := fun hfI ↦
    (isPrime_coordVarIdeal R S).ne_top (hf ▸ (Ideal.eq_top_iff_one (I.colon {f})).mpr
      (Submodule.mem_colon_singleton.mpr (by simpa using hfI)))
  let f' : MvPolynomial σ R := ∑ α ∈ f.support with monomial α (1 : R) ∉ I, monomial α (f.coeff α)
  have hsub : f - f' ∈ I := by
    have heq : f - f' = ∑ α ∈ f.support with monomial α (1 : R) ∈ I, monomial α (f.coeff α) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not f.support
        (fun α ↦ monomial α (1 : R) ∈ I) (fun α ↦ monomial α (f.coeff α))
      rw [← f.as_sum] at hsplit
      exact sub_eq_of_eq_add hsplit.symm
    rw [heq]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    rw [monomial_eq_C_mul_monomial_one]
    exact Ideal.mul_mem_left _ _ (Finset.mem_filter.mp hα).2
  have hf'_eq : I.colon {f'} = coordVarIdeal R S := by
    rw [hf]
    ext r
    simp only [Submodule.mem_colon_singleton, smul_eq_mul]
    constructor
    · intro hr
      have hdiff : r * (f - f') ∈ I := Ideal.mul_mem_left _ r hsub
      have hadd := I.add_mem hr hdiff
      rwa [show r * f' + r * (f - f') = r * f by ring] at hadd
    · intro hr
      have hdiff : r * (f - f') ∈ I := Ideal.mul_mem_left _ r hsub
      have hsub' := I.sub_mem hr hdiff
      rwa [show r * f - r * (f - f') = r * f' by ring] at hsub'
  have hf'_ne : f' ≠ 0 := fun h0 ↦ hf_notI (by simpa [h0] using hsub)
  have hnotI_of_supp : ∀ α ∈ f'.support, monomial α (1 : R) ∉ I := fun α hα ↦ by
    by_contra hmem
    have hc := mem_support_iff.mp hα
    rw [coeff_filter_monomial_sum, ite_eq_right (not_not.mpr hmem)] at hc
    exact hc rfl
  have hP_le : ∀ α ∈ f'.support,
      coordVarIdeal R S ≤ I.colon ({monomial α (1 : R)} : Set (MvPolynomial σ R)) := by
    intro α hα
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hiS, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      mul_one]
    have hXi_col : X i * f' ∈ I := by
      have hiP : (X i : MvPolynomial σ R) ∈ coordVarIdeal R S := by
        rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i, hiS, rfl⟩
      rw [← hf'_eq, Submodule.mem_colon_singleton, smul_eq_mul] at hiP
      exact hiP
    have hsupp_shift : Finsupp.single i 1 + α ∈ (X i * f').support := by
      rw [mem_support_iff, X, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hα
    exact hI.mem_iff.mp hXi_col _ hsupp_shift
  by_contra! hnone
  have hwit (α : f'.support) : ∃ β : σ →₀ ℕ,
      monomial β (1 : R) ∈ I.colon ({monomial α.val (1 : R)} : Set (MvPolynomial σ R)) ∧
        monomial β (1 : R) ∉ coordVarIdeal R S := by
    have hne : I.colon ({monomial α.val (1 : R)} : Set (MvPolynomial σ R)) ≠ coordVarIdeal R S :=
      hnone α.val (hnotI_of_supp α.val α.property)
    have hstrict : coordVarIdeal R S < I.colon ({monomial α.val (1 : R)} : Set
        (MvPolynomial σ R)) :=
      lt_of_le_of_ne (hP_le α.val α.property) hne.symm
    obtain ⟨g, hg_col, hg_notP⟩ := exists_mem_notMem_of_lt hstrict
    have hg_mon : ∃ β ∈ g.support, monomial β (1 : R) ∉ coordVarIdeal R S := by
      by_contra! hall
      exact hg_notP ((isMonomialIdeal_coordVarIdeal R S).mem_iff.mpr hall)
    obtain ⟨β, hβ_supp, hβ_notP⟩ := hg_mon
    exact ⟨β, (hI.isMonomialIdeal_colon_singleton_monomial α.val).mem_iff.mp hg_col β hβ_supp,
      hβ_notP⟩
  choose β hβ_col hβ_notP using hwit
  let γ : σ →₀ ℕ := ∑ α ∈ f'.support.attach, β α
  have hγ_notP : monomial γ (1 : R) ∉ coordVarIdeal R S := by
    rw [monomial_notMem_coordVarIdeal_iff]
    intro i hiS
    have hsum_apply : ∀ (s : Finset f'.support), (∑ α ∈ s, β α) i = ∑ α ∈ s, β α i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [ha]
    dsimp only [γ]
    rw [hsum_apply]
    exact Finset.sum_eq_zero fun α _ ↦ monomial_notMem_coordVarIdeal_iff.mp (hβ_notP α) i hiS
  have hγ_col : monomial γ (1 : R) ∈ coordVarIdeal R S := by
    rw [← hf'_eq, Submodule.mem_colon_singleton, smul_eq_mul, f'.as_sum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    have hdiv : β ⟨α, hα⟩ ≤ γ :=
      Finset.single_le_sum (f := fun x : f'.support ↦ β x) (fun _ _ ↦ bot_le)
        (Finset.mem_attach _ ⟨α, hα⟩)
    obtain ⟨δ, hδ⟩ := exists_add_of_le hdiv
    have hmul : monomial γ (1 : R) * (monomial α (f'.coeff α)) =
        C (f'.coeff α) * monomial δ 1 * (monomial (β ⟨α, hα⟩) 1 * monomial α 1) := by
      rw [hδ, monomial_eq_C_mul_monomial_one α, mul_left_comm (monomial (β ⟨α, hα⟩ + δ) 1),
        monomial_mul_monomial, mul_assoc (C (f'.coeff α)), monomial_mul_monomial,
        monomial_mul_monomial, mul_one, mul_one, add_right_comm, add_comm _ δ]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Submodule.mem_colon_singleton.mp (hβ_col ⟨α, hα⟩))
  exact hγ_notP hγ_col

/-- **Maximal-ideal criterion for monomial ideals.** Over a field `K` and finite variable set `σ`,
`idealOfVars σ K ∈ Ass(R ⧸ I)` iff there exists a monomial `monomial α 1 ∉ I` such that
`X i * monomial α 1 ∈ I` for every `i : σ`. -/
theorem IsMonomialIdeal.idealOfVars_mem_associatedPrimes_iff {K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    idealOfVars σ K ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) ↔
      ∃ α : σ →₀ ℕ, monomial α (1 : K) ∉ I ∧
        ∀ i : σ, monomial (α + Finsupp.single i 1) (1 : K) ∈ I := by
  have hmax : (idealOfVars σ K).IsMaximal := isMaximal_idealOfVars σ K
  constructor
  · intro hmem
    have hmem' : coordVarIdeal K (Set.univ : Set σ) ∈
        associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) := by
      rwa [coordVarIdeal_univ]
    obtain ⟨α, hα_not, hα_eq⟩ := hI.exists_monomial_colon_eq_coordVarIdeal hmem'
    refine ⟨α, hα_not, fun i ↦ ?_⟩
    have hXi : (X i : MvPolynomial σ K) ∈ I.colon {monomial α 1} := by
      rw [hα_eq, coordVarIdeal_univ]
      exact Ideal.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul, add_comm]
      at hXi
    exact hXi
  · rintro ⟨α, hα_not, hα_kill⟩
    have hle : idealOfVars σ K ≤ I.colon ({monomial α (1 : K)} : Set (MvPolynomial σ K)) := by
      rw [← coordVarIdeal_univ, coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨i, _, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
        one_mul, add_comm]
      exact hα_kill i
    have hne_top : I.colon ({monomial α (1 : K)} : Set (MvPolynomial σ K)) ≠ ⊤ := fun htop ↦
      hα_not (by
        have h1 : (1 : MvPolynomial σ K) ∈ I.colon {monomial α 1} := htop ▸ Submodule.mem_top
        rwa [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1)
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_iff]
    exact ⟨hmax.isPrime, monomial α 1, hmax.eq_of_le hne_top hle⟩

end MonomialAss

/-! ### 3. Non-principality of powers of monomial ideals -/

section NotPrincipalPow

variable {σ R : Type*}

private lemma support_card_le_one_of_mul_eq_monomial [CommRing R] [IsDomain R]
    {f q : MvPolynomial σ R} {β : σ →₀ ℕ} (hfq : f * q = monomial β (1 : R)) :
    f.support.card ≤ 1 := by
  classical
  by_contra! hgt
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨i, hi⟩ : ∃ i : σ, δ₁ i ≠ δ₂ i := by
    by_contra! hall; exact hne (Finsupp.ext hall)
  have hq_ne : q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hfq
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff β) hfq
    simp at hc
  have hf_ne : f.support.Nonempty := ⟨δ₁, hδ₁⟩
  have hq_supp : q.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hq_ne)
  obtain ⟨δ_min, hδ_min_s, hδ_min⟩ := f.support.exists_min_image (fun α ↦ α i) hf_ne
  obtain ⟨δ_max, hδ_max_s, hδ_max⟩ := f.support.exists_max_image (fun α ↦ α i) hf_ne
  obtain ⟨ε_min, hε_min_s, hε_min⟩ := q.support.exists_min_image (fun α ↦ α i) hq_supp
  obtain ⟨ε_max, hε_max_s, hε_max⟩ := q.support.exists_max_image (fun α ↦ α i) hq_supp
  have hm_lt : δ_min i < δ_max i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact lt_of_le_of_lt (hδ_min δ₁ hδ₁) (lt_of_lt_of_le h (hδ_max δ₂ hδ₂))
    · exact lt_of_le_of_lt (hδ_min δ₂ hδ₂) (lt_of_lt_of_le h (hδ_max δ₁ hδ₁))
  let f_min := ∑ α ∈ f.support with α i = δ_min i, monomial α (f.coeff α)
  let q_min := ∑ α ∈ q.support with α i = ε_min i, monomial α (q.coeff α)
  let f_max := ∑ α ∈ f.support with α i = δ_max i, monomial α (f.coeff α)
  let q_max := ∑ α ∈ q.support with α i = ε_max i, monomial α (q.coeff α)
  have hf_min_ne : f_min ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff δ_min) h0
    rw [coeff_filter_monomial_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp hδ_min_s (by simpa using hc)
  have hq_min_ne : q_min ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff ε_min) h0
    rw [coeff_filter_monomial_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp hε_min_s (by simpa using hc)
  have hf_max_ne : f_max ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff δ_max) h0
    rw [coeff_filter_monomial_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp hδ_max_s (by simpa using hc)
  have hq_max_ne : q_max ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff ε_max) h0
    rw [coeff_filter_monomial_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp hε_max_s (by simpa using hc)
  obtain ⟨γ_min, hγ_min⟩ :=
    Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp (mul_ne_zero hf_min_ne hq_min_ne))
  obtain ⟨γ_max, hγ_max⟩ :=
    Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp (mul_ne_zero hf_max_ne hq_max_ne))
  have hγ_min_i : γ_min i = δ_min i + ε_min i := by
    obtain ⟨α, hα, ε, hε, rfl⟩ := Finset.mem_add.mp (support_mul f_min q_min hγ_min)
    have h1 : α i = δ_min i := by
      by_contra hne'; have hc := mem_support_iff.mp hα
      rw [coeff_filter_monomial_sum, ite_eq_right hne'] at hc; exact hc rfl
    have h2 : ε i = ε_min i := by
      by_contra hne'; have hc := mem_support_iff.mp hε
      rw [coeff_filter_monomial_sum, ite_eq_right hne'] at hc; exact hc rfl
    rw [add_apply, h1, h2]
  have hγ_max_i : γ_max i = δ_max i + ε_max i := by
    obtain ⟨α, hα, ε, hε, rfl⟩ := Finset.mem_add.mp (support_mul f_max q_max hγ_max)
    have h1 : α i = δ_max i := by
      by_contra hne'; have hc := mem_support_iff.mp hα
      rw [coeff_filter_monomial_sum, ite_eq_right hne'] at hc; exact hc rfl
    have h2 : ε i = ε_max i := by
      by_contra hne'; have hc := mem_support_iff.mp hε
      rw [coeff_filter_monomial_sum, ite_eq_right hne'] at hc; exact hc rfl
    rw [add_apply, h1, h2]
  have hcoeff_min : (f * q).coeff γ_min = (f_min * q_min).coeff γ_min := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = γ_min := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : f.coeff pq.1 = 0
    · change f.coeff pq.1 * q.coeff pq.2 = f_min.coeff pq.1 * q_min.coeff pq.2
      rw [coeff_filter_monomial_sum, hp0, zero_mul]; split_ifs <;> exact (zero_mul _).symm
    by_cases hq0 : q.coeff pq.2 = 0
    · change f.coeff pq.1 * q.coeff pq.2 = f_min.coeff pq.1 * q_min.coeff pq.2
      rw [coeff_filter_monomial_sum (f := q), hq0, mul_zero]; split_ifs <;> exact (mul_zero _).symm
    have hle1 : δ_min i ≤ pq.1 i := hδ_min pq.1 (mem_support_iff.mpr hp0)
    have hle2 : ε_min i ≤ pq.2 i := hε_min pq.2 (mem_support_iff.mpr hq0)
    have hsum : pq.1 i + pq.2 i = δ_min i + ε_min i := by
      rw [← add_apply, hpq_eq, hγ_min_i]
    have heq1 : pq.1 i = δ_min i := by omega
    have heq2 : pq.2 i = ε_min i := by omega
    change f.coeff pq.1 * q.coeff pq.2 = f_min.coeff pq.1 * q_min.coeff pq.2
    rw [coeff_filter_monomial_sum, coeff_filter_monomial_sum, ite_eq_left heq1, ite_eq_left heq2]
  have hcoeff_max : (f * q).coeff γ_max = (f_max * q_max).coeff γ_max := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = γ_max := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : f.coeff pq.1 = 0
    · change f.coeff pq.1 * q.coeff pq.2 = f_max.coeff pq.1 * q_max.coeff pq.2
      rw [coeff_filter_monomial_sum, hp0, zero_mul]; split_ifs <;> exact (zero_mul _).symm
    by_cases hq0 : q.coeff pq.2 = 0
    · change f.coeff pq.1 * q.coeff pq.2 = f_max.coeff pq.1 * q_max.coeff pq.2
      rw [coeff_filter_monomial_sum (f := q), hq0, mul_zero]; split_ifs <;> exact (mul_zero _).symm
    have hle1 : pq.1 i ≤ δ_max i := hδ_max pq.1 (mem_support_iff.mpr hp0)
    have hle2 : pq.2 i ≤ ε_max i := hε_max pq.2 (mem_support_iff.mpr hq0)
    have hsum : pq.1 i + pq.2 i = δ_max i + ε_max i := by
      rw [← add_apply, hpq_eq, hγ_max_i]
    have heq1 : pq.1 i = δ_max i := by omega
    have heq2 : pq.2 i = ε_max i := by omega
    change f.coeff pq.1 * q.coeff pq.2 = f_max.coeff pq.1 * q_max.coeff pq.2
    rw [coeff_filter_monomial_sum, coeff_filter_monomial_sum, ite_eq_left heq1, ite_eq_left heq2]
  have hmem_min : γ_min ∈ (monomial β (1 : R)).support := by
    rw [← hfq, mem_support_iff, hcoeff_min]
    exact mem_support_iff.mp hγ_min
  have hmem_max : γ_max ∈ (monomial β (1 : R)).support := by
    rw [← hfq, mem_support_iff, hcoeff_max]
    exact mem_support_iff.mp hγ_max
  rw [support_monomial, ite_eq_right one_ne_zero] at hmem_min hmem_max
  rw [Finset.mem_singleton] at hmem_min hmem_max
  have hle_eps : ε_min i ≤ ε_max i := hε_min ε_max hε_max_s
  have h_eq : γ_min i = γ_max i := by rw [hmem_min, hmem_max]
  omega

private lemma IsMonomialIdeal.exists_two_minimalMonomialExponents_of_not_isPrincipal
    [CommRing R] {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I)
    (hnp : ¬ I.IsPrincipal) :
    ∃ α₁ ∈ minimalMonomialExponents I, ∃ α₂ ∈ minimalMonomialExponents I, α₁ ≠ α₂ := by
  have hne_bot : I ≠ ⊥ := fun hbot ↦ hnp (hbot ▸ bot_isPrincipal)
  obtain ⟨p, hpI, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨γ₀, hγ₀⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hp0)
  obtain ⟨α₁, hα₁_min, _⟩ := exists_minimalMonomialExponents_le (hI.mem_iff.mp hpI γ₀ hγ₀)
  by_contra! hall
  have hset : minimalMonomialExponents I = {α₁} :=
    Set.Subset.antisymm (fun α hα ↦ Set.mem_singleton_iff.mpr (hall α hα α₁ hα₁_min))
      (Set.singleton_subset_iff.mpr hα₁_min)
  refine hnp ⟨⟨monomial α₁ 1, ?_⟩⟩
  change I = Ideal.span {monomial α₁ (1 : R)}
  rw [hI.eq_span_minimalMonomialExponents, hset, Set.image_singleton]

lemma IsMonomialIdeal.eq_span_singleton_monomial_of_isPrincipal [CommRing R] [IsDomain R]
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hpr : I.IsPrincipal)
    (hne : I ≠ ⊥) :
    ∃ δ : σ →₀ ℕ, I = Ideal.span {monomial δ (1 : R)} := by
  obtain ⟨⟨f, hf⟩⟩ := hpr
  have hf_ne : f ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hf)
  have hf_mem : f ∈ I := by
    rw [hf]
    exact Submodule.subset_span (Set.mem_singleton f)
  obtain ⟨γ, hγ⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hf_ne)
  obtain ⟨α, hα_min, _⟩ := exists_minimalMonomialExponents_le (hI.mem_iff.mp hf_mem γ hγ)
  have hα_mem : monomial α (1 : R) ∈ Ideal.span {f} := by
    change monomial α (1 : R) ∈ Submodule.span (MvPolynomial σ R) {f}
    rw [← hf]
    exact hα_min.prop
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hα_mem
  have hcard : f.support.card ≤ 1 :=
    support_card_le_one_of_mul_eq_monomial (mul_comm q f ▸ hq)
  obtain ⟨δ, hδ_supp⟩ : ∃ δ, f.support = {δ} :=
    Finset.card_eq_one.mp (le_antisymm hcard
      (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hf_ne))))
  have hf_eq : f = C (f.coeff δ) * monomial δ 1 := by
    conv_lhs => rw [f.as_sum, hδ_supp, Finset.sum_singleton, monomial_eq_C_mul_monomial_one]
  have hδ_mem : monomial δ (1 : R) ∈ I :=
    hI.mem_iff.mp hf_mem δ (hδ_supp ▸ Finset.mem_singleton_self δ)
  refine ⟨δ, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hδ_mem))⟩
  rw [hf, Ideal.span_le]
  rintro _ rfl
  rw [hf_eq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma IsMonomialIdeal.exists_nsmul_minimalMonomialExponents_le_of_pow [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) {t : ℕ} {δ : σ →₀ ℕ}
    (hδ : monomial δ (1 : R) ∈ I ^ t) :
    ∃ β : Fin t → σ →₀ ℕ, (∀ j, β j ∈ minimalMonomialExponents I) ∧ ∑ j : Fin t, β j ≤ δ := by
  induction t generalizing δ with
  | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
  | succ t ih =>
    rw [pow_succ'] at hδ
    rw [← mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_mul_iff (hI.pow t)] at hδ
    obtain ⟨α, hαI, γ, hγI, hle⟩ := hδ
    obtain ⟨α₀, hα₀_min, hα₀_le⟩ := exists_minimalMonomialExponents_le hαI
    obtain ⟨β, hβ_min, hβ_le⟩ := ih hγI
    refine ⟨Fin.cons α₀ β, ?_, ?_⟩
    · intro j; cases j using Fin.cases with
      | zero => exact hα₀_min
      | succ j => exact hβ_min j
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      exact (add_le_add hα₀_le hβ_le).trans hle

private lemma monomial_one_pow [CommSemiring R] (β : σ →₀ ℕ) (k : ℕ) :
    (monomial β (1 : R)) ^ k = monomial (k • β) (1 : R) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, one_def]
  | succ k ih => rw [pow_succ, ih, monomial_mul_monomial, mul_one, succ_nsmul, add_comm]

private lemma finsupp_degree_lt_of_lt {α β : σ →₀ ℕ} (hle : α ≤ β) (hlt : α < β) :
    α.degree < β.degree := by
  classical
  have hsupp : α.support ⊆ β.support := Finsupp.support_mono hle
  obtain ⟨i, hi⟩ : ∃ i, α i < β i := by
    by_contra! hall
    exact hlt.ne (le_antisymm hle hall)
  have hiβ : i ∈ β.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [Finsupp.degree_apply, Finsupp.degree_apply]
  calc ∑ j ∈ α.support, α j ≤ ∑ j ∈ β.support, α j :=
        Finset.sum_le_sum_of_subset hsupp
    _ < ∑ j ∈ β.support, β j :=
        Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, hiβ, hi⟩

/-- **Non-principality of powers of monomial ideals.** Over an integral domain `R`, if a monomial
ideal `I` is not principal, then `I ^ t` is not principal for any `t ≥ 1`. -/
theorem IsMonomialIdeal.not_isPrincipal_pow [CommRing R] [IsDomain R]
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hnp : ¬ I.IsPrincipal)
    {t : ℕ} (ht : 1 ≤ t) :
    ¬ (I ^ t).IsPrincipal := by
  intro hpr
  obtain ⟨α₁, hα₁, α₂, hα₂, hne⟩ := hI.exists_two_minimalMonomialExponents_of_not_isPrincipal hnp
  let S : Set ℕ := {d : ℕ | ∃ α ∈ minimalMonomialExponents I, α.degree = d}
  have hS_ne : S.Nonempty := ⟨α₁.degree, α₁, hα₁, rfl⟩
  let d₀ : ℕ := WellFounded.min Nat.lt_wfRel.wf S hS_ne
  have hd₀_mem : d₀ ∈ S := WellFounded.min_mem Nat.lt_wfRel.wf S hS_ne
  obtain ⟨β₁, hβ₁_min, hβ₁_deg⟩ := hd₀_mem
  have hd₀_le : ∀ α ∈ minimalMonomialExponents I, β₁.degree ≤ α.degree := fun α hα ↦ by
    rw [hβ₁_deg]
    exact not_lt.mp (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨α, hα, rfl⟩)
  obtain ⟨β₂, hβ₂_min, hβ₂_ne⟩ : ∃ β₂ ∈ minimalMonomialExponents I, β₂ ≠ β₁ := by
    by_cases h1 : α₁ = β₁
    · exact ⟨α₂, hα₂, fun h ↦ hne (h1.trans h.symm)⟩
    · exact ⟨α₁, hα₁, h1⟩
  have hIt_ne : I ^ t ≠ ⊥ := by
    have hne_bot : I ≠ ⊥ := fun hbot ↦ hnp (hbot ▸ bot_isPrincipal)
    exact pow_ne_zero t hne_bot
  obtain ⟨δ, hδ_eq⟩ := (hI.pow t).eq_span_singleton_monomial_of_isPrincipal hpr hIt_ne
  have hmon_mem (β : σ →₀ ℕ) (hβ : β ∈ minimalMonomialExponents I) :
      monomial (t • β) (1 : R) ∈ I ^ t :=
    (monomial_one_pow (R := R) β t) ▸ Ideal.pow_mem_pow hβ.prop t
  have hδ_le_of (β : σ →₀ ℕ) (hβ : β ∈ minimalMonomialExponents I) : δ ≤ t • β := by
    have hmem : monomial (t • β) (1 : R) ∈ Ideal.span {monomial δ (1 : R)} :=
      hδ_eq ▸ hmon_mem β hβ
    rw [← Set.image_singleton (f := fun m : σ →₀ ℕ ↦ monomial m (1 : R)),
      mem_ideal_span_monomial_image] at hmem
    classical
    obtain ⟨s, hs, hle⟩ := hmem (t • β) (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
    rwa [Set.mem_singleton_iff.mp hs] at hle
  have hδ_le₁ : δ ≤ t • β₁ := hδ_le_of β₁ hβ₁_min
  have hδ_le₂ : δ ≤ t • β₂ := hδ_le_of β₂ hβ₂_min
  have hnot_le : ¬ β₁ ≤ β₂ := fun hle ↦
    hβ₂_ne (hβ₂_min.eq_of_le hβ₁_min.prop hle).symm
  obtain ⟨i, hi⟩ : ∃ i : σ, β₂ i < β₁ i := by
    by_contra! hall; exact hnot_le hall
  have hδ_lt : δ < t • β₁ := by
    refine lt_of_le_of_ne hδ_le₁ fun heq ↦ ?_
    have hi_le : (t • β₁) i ≤ (t • β₂) i := heq ▸ hδ_le₂ i
    rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul] at hi_le
    nlinarith
  have hδ_deg_lt : δ.degree < t * β₁.degree := by
    have hdeg_lt := finsupp_degree_lt_of_lt hδ_le₁ hδ_lt
    simpa [map_nsmul, smul_eq_mul] using hdeg_lt
  have hδ_mem_It : monomial δ (1 : R) ∈ I ^ t :=
    hδ_eq ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨γ, hγ_min, hγ_le⟩ := hI.exists_nsmul_minimalMonomialExponents_le_of_pow hδ_mem_It
  have hsum_deg_ge : t * β₁.degree ≤ (∑ j : Fin t, γ j).degree := by
    rw [map_sum]
    calc t * β₁.degree = ∑ _j : Fin t, β₁.degree := by simp
      _ ≤ ∑ j : Fin t, (γ j).degree := Finset.sum_le_sum fun j _ ↦ hd₀_le (γ j) (hγ_min j)
  have hdeg_mono : (∑ j : Fin t, γ j).degree ≤ δ.degree :=
    Finsupp.degree_mono hγ_le
  omega

end NotPrincipalPow

end MvPolynomial
