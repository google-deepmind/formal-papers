module

public import PaperLib.NumberTheory.LehmerSequence.CyclotomicValuation
public import Mathlib.Data.Nat.MaxPrimeFac

import PaperLib.NumberTheory.LehmerSequence.FermatRank

/-!
# Stewart's Cross-Index GCD Bound and Primitive-Part Factorization for Lehmer Sequences

This module establishes Stewart's extrinsic-prime theorem, cross-index greatest common divisor
bound, and intrinsic/extrinsic primitive-part factorization for the integer cyclotomic Lehmer
numbers $\phi_k$ associated to a Lehmer pair $(\zeta, \eta, c_1, c_2)$, building on
`PaperLib.NumberTheory.LehmerSequence.CyclotomicValuation` and
`PaperLib.NumberTheory.LehmerSequence.FermatRank`:

1. **Intrinsic primitive part and extrinsic factor**: for every $c_1, c_2 \in \mathbb{Z}$ and
   $k \in \mathbb{N}$,
   $\Pi_k = \prod_{p \mid |\widetilde{u}_k|,\, p \text{ prime},\, \varrho(p) = k} p^{\kappa(p)}$
   and $\lambda_k = |\phi_k| / \Pi_k$ satisfy $\Pi_0 = \Pi_1 = \Pi_2 = 1$,
   $\lambda_0 = \lambda_1 = \lambda_2 = 1$, and $\Pi_k \ge 1$.
2. **Unique extrinsic prime divisor for $k \ge 13$**: for every $k \ge 13$ and any prime $p$
   dividing $\phi_k$ with $\varrho(p) \ne k$, we have $p = P^+(k / \gcd(k, 3))$ and
   $\nu_p(\phi_k) = 1$.
3. **Cross-index greatest common divisor bound**: for $1 \le h < k$ with $k \ge 13$,
   $\gcd(\phi_h, \phi_k) \mid P^+(k / \gcd(k, 3))$; symmetrically, for $h, k \ge 1$ with $h \ne k$
   and $\max(h, k) \ge 13$, $\gcd(\phi_h, \phi_k)$ divides
   $P^+(\max(h, k) / \gcd(\max(h, k), 3))$.
4. **Primitive-part factorization**: for every $k \in \mathbb{N}$, $\Pi_k \mid |\phi_k|$,
   $|\phi_k| = \lambda_k \Pi_k$, and $\lambda_k \ge 1$; for $k \ge 13$,
   $\lambda_k \in \{1, P^+(k / \gcd(k, 3))\}$ (so $\lambda_k \le P^+(k / \gcd(k, 3)) \le k$).

## Main declarations

* `lehmerIntrinsicPart`, `lehmerExtrinsicFactor`: intrinsic primitive part $\Pi_k$ and extrinsic
  factor $\lambda_k = |\phi_k| / \Pi_k$.
* `lehmerIntrinsicPart_zero`, `lehmerIntrinsicPart_one`, `lehmerIntrinsicPart_two`,
  `lehmerIntrinsicPart_pos`, `lehmerExtrinsicFactor_zero`, `lehmerExtrinsicFactor_one`,
  `lehmerExtrinsicFactor_two`: initial evaluations at $k = 0, 1, 2$ and positivity $\Pi_k \ge 1$.
* `IsLehmerPair.prime_eq_maxPrimeFac_and_padicValInt_eq_one_of_dvd_lehmerCyclotomicInt`: for
  $k \ge 13$, any prime $p \mid \phi_k$ with $\varrho(p) \ne k$ satisfies
  $p = P^+(k / \gcd(k, 3))$ and $\nu_p(\phi_k) = 1$.
* `IsLehmerPair.gcd_lehmerCyclotomicInt_dvd_maxPrimeFac`,
  `IsLehmerPair.gcd_lehmerCyclotomicInt_dvd_maxPrimeFac_max`: cross-index greatest common divisor
  divisibility bounds for $\gcd(\phi_h, \phi_k)$.
* `IsLehmerPair.factorization_lehmerIntrinsicPart`,
  `IsLehmerPair.lehmerIntrinsicPart_dvd_natAbs_lehmerCyclotomicInt`,
  `IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart`,
  `IsLehmerPair.lehmerExtrinsicFactor_pos`,
  `IsLehmerPair.factorization_lehmerExtrinsicFactor`,
  `IsLehmerPair.lehmerExtrinsicFactor_dvd_maxPrimeFac`,
  `IsLehmerPair.lehmerExtrinsicFactor_eq_one_or_maxPrimeFac`,
  `IsLehmerPair.lehmerExtrinsicFactor_le_maxPrimeFac`,
  `IsLehmerPair.lehmerExtrinsicFactor_le`: exact prime factorizations, divisibility
  $\Pi_k \mid |\phi_k|$, multiplicative decomposition $|\phi_k| = \lambda_k \Pi_k$, and rigid
  characterization $\lambda_k \in \{1, P^+(k / \gcd(k, 3))\}$ for $k \ge 13$.
-/

@[expose] public section

section LehmerIntrinsicAndExtrinsicDefs

/-- The intrinsic primitive part
$\Pi_k = \prod_{p \mid |\widetilde{u}_k|,\, p \text{ prime},\, \varrho(p) = k} p^{\kappa(p)}$
associated to integer Lehmer parameters $(c_1, c_2)$ and index $k \in \mathbb{N}$. -/
noncomputable def lehmerIntrinsicPart (c₁ c₂ : ℤ) (k : ℕ) : ℕ :=
  ∏ p ∈ (lehmerSeqInt c₁ c₂ k).natAbs.primeFactors.filter (fun p ↦ lehmerRank c₁ c₂ p = k),
    p ^ lehmerEntryVal c₁ c₂ p

/-- Definitional unfolding of `lehmerIntrinsicPart`. -/
lemma lehmerIntrinsicPart_def (c₁ c₂ : ℤ) (k : ℕ) :
    lehmerIntrinsicPart c₁ c₂ k =
      ∏ p ∈ (lehmerSeqInt c₁ c₂ k).natAbs.primeFactors.filter (fun p ↦ lehmerRank c₁ c₂ p = k),
        p ^ lehmerEntryVal c₁ c₂ p :=
  rfl

/-- At $k = 0$, $\widetilde{u}_0 = 0$ has empty prime factor set, so $\Pi_0 = 1$. -/
@[simp, grind =]
theorem lehmerIntrinsicPart_zero (c₁ c₂ : ℤ) : lehmerIntrinsicPart c₁ c₂ 0 = 1 := by
  simp [lehmerIntrinsicPart_def]

/-- At $k = 1$, $\widetilde{u}_1 = 1$ has empty prime factor set, so $\Pi_1 = 1$. -/
@[simp, grind =]
theorem lehmerIntrinsicPart_one (c₁ c₂ : ℤ) : lehmerIntrinsicPart c₁ c₂ 1 = 1 := by
  simp [lehmerIntrinsicPart_def]

/-- At $k = 2$, $\widetilde{u}_2 = 1$ has empty prime factor set, so $\Pi_2 = 1$. -/
@[simp, grind =]
theorem lehmerIntrinsicPart_two (c₁ c₂ : ℤ) : lehmerIntrinsicPart c₁ c₂ 2 = 1 := by
  simp [lehmerIntrinsicPart_def]

/-- Positivity $\Pi_k \ge 1$ of `lehmerIntrinsicPart` for all $c_1, c_2 \in \mathbb{Z}$ and
$k \in \mathbb{N}$. -/
theorem lehmerIntrinsicPart_pos (c₁ c₂ : ℤ) (k : ℕ) : 1 ≤ lehmerIntrinsicPart c₁ c₂ k := by
  rw [lehmerIntrinsicPart_def]
  exact Finset.one_le_prod fun p hp ↦
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos

/-- The extrinsic factor $\lambda_k = |\phi_k| / \Pi_k$ of the integer cyclotomic Lehmer number
associated to parameters $(c_1, c_2)$ and index $k \in \mathbb{N}$. -/
noncomputable def lehmerExtrinsicFactor (c₁ c₂ : ℤ) (k : ℕ) : ℕ :=
  (lehmerCyclotomicInt c₁ c₂ k).natAbs / lehmerIntrinsicPart c₁ c₂ k

/-- Definitional unfolding of `lehmerExtrinsicFactor`. -/
lemma lehmerExtrinsicFactor_def (c₁ c₂ : ℤ) (k : ℕ) :
    lehmerExtrinsicFactor c₁ c₂ k =
      (lehmerCyclotomicInt c₁ c₂ k).natAbs / lehmerIntrinsicPart c₁ c₂ k :=
  rfl

/-- At $k = 0$, $|\phi_0| = 1$ and $\Pi_0 = 1$, so $\lambda_0 = 1$. -/
@[simp, grind =]
theorem lehmerExtrinsicFactor_zero (c₁ c₂ : ℤ) : lehmerExtrinsicFactor c₁ c₂ 0 = 1 := by
  simp [lehmerExtrinsicFactor_def]

/-- At $k = 1$, $|\phi_1| = 1$ and $\Pi_1 = 1$, so $\lambda_1 = 1$. -/
@[simp, grind =]
theorem lehmerExtrinsicFactor_one (c₁ c₂ : ℤ) : lehmerExtrinsicFactor c₁ c₂ 1 = 1 := by
  simp [lehmerExtrinsicFactor_def]

/-- At $k = 2$, $|\phi_2| = 1$ and $\Pi_2 = 1$, so $\lambda_2 = 1$. -/
@[simp, grind =]
theorem lehmerExtrinsicFactor_two (c₁ c₂ : ℤ) : lehmerExtrinsicFactor c₁ c₂ 2 = 1 := by
  simp [lehmerExtrinsicFactor_def]

end LehmerIntrinsicAndExtrinsicDefs

section LehmerStewartPrimitiveDivisor

private lemma five_le_div_gcd_three {k : ℕ} (hk : 13 ≤ k) : 5 ≤ k / Nat.gcd k 3 := by
  have hkm : Nat.gcd k 3 * (k / Nat.gcd k 3) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k 3)
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right k 3) with hg | hg <;>
    (rw [hg] at hkm ⊢; omega)

private lemma eq_maxPrimeFac_of_dvd_of_forall_prime_le {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hdvd : p ∣ m) (hle : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) :
    p = m.maxPrimeFac :=
  le_antisymm (Nat.le_maxPrimeFac (by omega) hp hdvd) ((Nat.maxPrimeFac_le_iff hm).mpr hle)

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
private lemma dyadic_maxPrimeFac_and_val_eq_one [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 13 ≤ k) (hdvd : (2 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ k) :
    2 = (k / Nat.gcd k 3).maxPrimeFac ∧ padicValInt 2 (lehmerCyclotomicInt c₁ c₂ k) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h2c2, hr_dvd⟩ :=
    coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η Nat.prime_two hdvd
  set r := lehmerRank c₁ c₂ 2
  obtain ⟨t, hk_eq⟩ := hr_dvd
  have hr_cases : r = 3 ∨ r = 4 := lehmerRank_two_eq_three_or_four (c₁ := c₁) ζ η h2c2
  have ht4 : 4 ≤ t := by
    rcases hr_cases with hr3 | hr4
    · rw [hk_eq, hr3] at hk; omega
    · rw [hk_eq, hr4] at hk; omega
  have hval_pos : 1 ≤ padicValInt 2 (lehmerCyclotomicInt c₁ c₂ k) :=
    ((padicValInt_dvd_iff 1 _).mp (by simpa using hdvd)).resolve_left
      (lehmerCyclotomicInt_ne_zero ζ η k)
  have hpow_val :
      (∃ e : ℕ, 1 ≤ e ∧ t = 2 ^ e) ∧ padicValInt 2 (lehmerCyclotomicInt c₁ c₂ k) = 1 := by
    rcases lehmerRank_four_eq_or_eq_two_mul (c₁ := c₁) ζ η h2c2 with hr4_eq | hr4_two
    · have hv := padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
        ζ η h2c2 hr4_eq (t := t) (by omega)
      rw [← hk_eq, ite_eq_right_iff.mpr (by omega)] at hv
      by_cases hex : ∃ e : ℕ, 1 ≤ e ∧ t = 2 ^ e
      · simp only [hex, ↓reduceIte] at hv
        exact ⟨hex, hv⟩
      · simp only [hex, ↓reduceIte] at hv
        omega
    · have hv := padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
        ζ η h2c2 hr4_two (t := t) (by omega)
      rw [← hk_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hv
      by_cases hex : ∃ e : ℕ, 2 ≤ e ∧ t = 2 ^ e
      · obtain ⟨e, he2, hte⟩ := hex
        have hex' : ∃ e : ℕ, 2 ≤ e ∧ t = 2 ^ e := ⟨e, he2, hte⟩
        simp only [hex', ↓reduceIte] at hv
        exact ⟨⟨e, by omega, hte⟩, hv⟩
      · simp only [hex, ↓reduceIte] at hv
        omega
  obtain ⟨⟨e, he1, ht_eq⟩, hval1⟩ := hpow_val
  refine ⟨?_, hval1⟩
  set g := Nat.gcd k 3
  set m := k / g
  have hm5 : 5 ≤ m := five_le_div_gcd_three hk
  have hgm : g * m = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k 3)
  have hg_cases : g = 1 ∨ g = 3 := (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right k 3)
  have h2_cop_g : Nat.Coprime 2 g :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hg_cases with hg | hg <;> omega)
  have h2_dvd_k : 2 ∣ k := by
    rw [hk_eq, ht_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) r
  have h2_dvd_m : 2 ∣ m := h2_cop_g.dvd_of_dvd_mul_left (hgm.symm ▸ h2_dvd_k)
  refine eq_maxPrimeFac_of_dvd_of_forall_prime_le (by omega) Nat.prime_two h2_dvd_m
    fun q hq hqm ↦ ?_
  rcases hr_cases with hr3 | hr4
  · have h3k : 3 ∣ k := ⟨t, by rw [hk_eq, hr3]⟩
    have hg3 : g = 3 := Nat.dvd_antisymm (Nat.gcd_dvd_right k 3) (Nat.dvd_gcd h3k dvd_rfl)
    have h3m : 3 * m = k := hg3 ▸ hgm
    have hm_eq : m = 2 ^ e :=
      Nat.mul_left_cancel (by decide : 0 < 3) (by rw [h3m, hk_eq, hr3, ht_eq])
    exact Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow (hm_eq ▸ hqm))
  · have hk_pow : k = 2 ^ (e + 2) := by rw [hk_eq, hr4, ht_eq]; ring
    have hq_pow : q ∣ 2 ^ (e + 2) := dvd_trans hqm ⟨g, by rw [← hk_pow, ← hgm, mul_comm]⟩
    exact Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow hq_pow)

variable (ζ η) in
private lemma odd_prime_maxPrimeFac_and_val_eq_one [IsLehmerPair ζ η c₁ c₂]
    {k p : ℕ} (hk : 13 ≤ k) (hp : p.Prime) (hp_odd : p ≠ 2)
    (hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ k) (hr : lehmerRank c₁ c₂ p ≠ k) :
    p = (k / Nat.gcd k 3).maxPrimeFac ∧ padicValInt p (lehmerCyclotomicInt c₁ c₂ k) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpc2, hr_dvd⟩ := coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η hp hdvd
  set r := lehmerRank c₁ c₂ p
  have hr3 : 3 ≤ r := three_le_lehmerRank_of_prime c₁ hp hpc2
  obtain ⟨t, hk_eq⟩ := hr_dvd
  have ht2 : 2 ≤ t := by
    by_contra! hlt
    interval_cases t <;> omega
  have hval_pos : 1 ≤ padicValInt p (lehmerCyclotomicInt c₁ c₂ k) :=
    ((padicValInt_dvd_iff 1 _).mp (by simpa using hdvd)).resolve_left
      (lehmerCyclotomicInt_ne_zero ζ η k)
  have hv :=
    padicValInt_lehmerCyclotomicInt_lehmerRank_mul (c₁ := c₁) ζ η hp hp_odd hpc2 (t := t) (by omega)
  rw [← hk_eq, ite_eq_right_iff.mpr (by omega)] at hv
  have hpow_val :
      (∃ e : ℕ, 1 ≤ e ∧ t = p ^ e) ∧ padicValInt p (lehmerCyclotomicInt c₁ c₂ k) = 1 := by
    by_cases hex : ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e
    · simp only [hex, ↓reduceIte] at hv
      exact ⟨hex, hv⟩
    · simp only [hex, ↓reduceIte] at hv
      omega
  obtain ⟨⟨e, he1, ht_eq⟩, hval1⟩ := hpow_val
  refine ⟨?_, hval1⟩
  set g := Nat.gcd k 3
  set m := k / g
  have hm5 : 5 ≤ m := five_le_div_gcd_three hk
  have hgm : g * m = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k 3)
  have hp_dvd_m : p ∣ m := by
    rcases eq_or_ne p 3 with rfl | hp3
    · have h3k : 3 ∣ k := by
        rw [hk_eq, ht_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) r
      have hg3 : g = 3 := Nat.dvd_antisymm (Nat.gcd_dvd_right k 3) (Nat.dvd_gcd h3k dvd_rfl)
      have h3m : 3 * m = k := hg3 ▸ hgm
      rcases eq_or_ne e 1 with rfl | he_ne1
      · have hm_eq : m = r :=
          Nat.mul_left_cancel (by decide : 0 < 3)
            (by rw [h3m, hk_eq, ht_eq, pow_one, mul_comm])
        have hr5 : 5 ≤ r := by rw [← hm_eq]; exact hm5
        rcases lehmerRank_odd_prime_cases ζ η (c₁ := c₁) Nat.prime_three (by decide) hpc2 with
            hrc | hrc | hrc | hrc
        · omega
        · rw [hm_eq]
          exact ⟨2, by omega⟩
        · have := Nat.le_of_dvd (by decide) hrc
          omega
        · have := Nat.le_of_dvd (by decide) hrc
          omega
      · have hpow : 3 ^ e = 3 * 3 ^ (e - 1) := by
          rw [← pow_succ', show e - 1 + 1 = e by omega]
        have hm_eq : m = r * 3 ^ (e - 1) :=
          Nat.mul_left_cancel (by decide : 0 < 3)
            (by rw [h3m, hk_eq, ht_eq, hpow]; ring)
        rw [hm_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) r
    · have hp_cop_g : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr fun hpg ↦ by
        rcases (Nat.dvd_prime Nat.prime_three).mp (dvd_trans hpg (Nat.gcd_dvd_right k 3)) with
            h1 | h3
        · exact hp.ne_one h1
        · exact hp3 h3
      have hp_dvd_k : p ∣ k := by
        rw [hk_eq, ht_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) r
      exact hp_cop_g.dvd_of_dvd_mul_left (hgm.symm ▸ hp_dvd_k)
  refine eq_maxPrimeFac_of_dvd_of_forall_prime_le (by omega) hp hp_dvd_m fun q hq hqm ↦ ?_
  have hqk : q ∣ r * p ^ e := dvd_trans hqm ⟨g, by rw [← ht_eq, ← hk_eq, ← hgm, mul_comm]⟩
  rcases hq.dvd_mul.mp hqk with hqr | hqp
  · exact prime_le_of_dvd_lehmerRank ζ η hp hp_odd hpc2 hq hqr
  · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hqp)

variable (ζ η) in
/-- Stewart's extrinsic-prime characterization for cyclotomic Lehmer numbers: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$, every integer $k \ge 13$, and any prime $p$ dividing $\phi_k$ with
$\varrho(p) \ne k$, we have $p = P^+(k / \gcd(k, 3))$ and $\nu_p(\phi_k) = 1$. -/
theorem prime_eq_maxPrimeFac_and_padicValInt_eq_one_of_dvd_lehmerCyclotomicInt
    [IsLehmerPair ζ η c₁ c₂] {k p : ℕ} (hk : 13 ≤ k) (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ k) (hr : lehmerRank c₁ c₂ p ≠ k) :
    p = (k / Nat.gcd k 3).maxPrimeFac ∧ padicValInt p (lehmerCyclotomicInt c₁ c₂ k) = 1 := by
  rcases eq_or_ne p 2 with rfl | hp_odd
  · exact dyadic_maxPrimeFac_and_val_eq_one ζ η hk hdvd
  · exact odd_prime_maxPrimeFac_and_val_eq_one ζ η hk hp hp_odd hdvd hr

variable (ζ η) in
/-- Cross-index greatest common divisor bound for cyclotomic Lehmer numbers: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and integers $1 \le h < k$ with $k \ge 13$,
$\gcd(\phi_h, \phi_k)$ divides $P^+(k / \gcd(k, 3))$. -/
theorem gcd_lehmerCyclotomicInt_dvd_maxPrimeFac [IsLehmerPair ζ η c₁ c₂]
    {h k : ℕ} (hh : 1 ≤ h) (hhk : h < k) (hk : 13 ≤ k) :
    Int.gcd (lehmerCyclotomicInt c₁ c₂ h) (lehmerCyclotomicInt c₁ c₂ k) ∣
      (k / Nat.gcd k 3).maxPrimeFac := by
  set d := Int.gcd (lehmerCyclotomicInt c₁ c₂ h) (lehmerCyclotomicInt c₁ c₂ k)
  set Q := (k / Nat.gcd k 3).maxPrimeFac
  have hQ : Q.Prime := Nat.prime_maxPrimeFac_of_one_lt (by have := five_le_div_gcd_three hk; omega)
  have hφk_ne : (lehmerCyclotomicInt c₁ c₂ k).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (lehmerCyclotomicInt_ne_zero ζ η k)
  have hd_ne : d ≠ 0 := by
    dsimp [d]
    rw [Int.gcd_def]
    exact Nat.gcd_ne_zero_right hφk_ne
  rw [← Nat.factorization_prime_le_iff_dvd hd_ne hQ.ne_zero]
  intro p hp
  by_cases hpd_zero : d.factorization p = 0
  · rw [hpd_zero]
    exact Nat.zero_le _
  · have hpd : p ∣ d := Nat.dvd_of_factorization_pos hpd_zero
    have hd_dvd_h : d ∣ (lehmerCyclotomicInt c₁ c₂ h).natAbs := by
      dsimp [d]
      rw [Int.gcd_def]
      exact Nat.gcd_dvd_left _ _
    have hd_dvd_k : d ∣ (lehmerCyclotomicInt c₁ c₂ k).natAbs := by
      dsimp [d]
      rw [Int.gcd_def]
      exact Nat.gcd_dvd_right _ _
    have hp_φh : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ h :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd hd_dvd_h))
    have hp_φk : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ k :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd hd_dvd_k))
    have hr_le_h : lehmerRank c₁ c₂ p ≤ h :=
      Nat.le_of_dvd hh (lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η hp hp_φh)
    obtain ⟨hpQ, hval1⟩ :=
      prime_eq_maxPrimeFac_and_padicValInt_eq_one_of_dvd_lehmerCyclotomicInt
        ζ η hk hp hp_φk (by omega)
    have hdf_le : d.factorization p ≤ (lehmerCyclotomicInt c₁ c₂ k).natAbs.factorization p :=
      (Nat.factorization_le_iff_dvd hd_ne hφk_ne).mpr hd_dvd_k p
    rw [Nat.factorization_def (lehmerCyclotomicInt c₁ c₂ k).natAbs hp] at hdf_le
    change d.factorization p ≤ padicValInt p (lehmerCyclotomicInt c₁ c₂ k) at hdf_le
    rw [hval1] at hdf_le
    change d.factorization p ≤ (k / Nat.gcd k 3).maxPrimeFac.factorization p
    rw [← hpQ, hp.factorization_self]
    exact hdf_le

variable (ζ η) in
/-- Symmetric cross-index greatest common divisor bound for cyclotomic Lehmer numbers: for any
Lehmer pair $(\zeta, \eta, c_1, c_2)$ and integers $h, k \ge 1$ with $h \ne k$ and
$\max(h, k) \ge 13$, $\gcd(\phi_h, \phi_k)$ divides $P^+(\max(h, k) / \gcd(\max(h, k), 3))$. -/
theorem gcd_lehmerCyclotomicInt_dvd_maxPrimeFac_max [IsLehmerPair ζ η c₁ c₂]
    {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hne : h ≠ k) (hmax : 13 ≤ max h k) :
    Int.gcd (lehmerCyclotomicInt c₁ c₂ h) (lehmerCyclotomicInt c₁ c₂ k) ∣
      (max h k / Nat.gcd (max h k) 3).maxPrimeFac := by
  rcases lt_trichotomy h k with hlt | rfl | hgt
  · rw [max_eq_right hlt.le] at hmax ⊢
    exact gcd_lehmerCyclotomicInt_dvd_maxPrimeFac ζ η hh hlt hmax
  · exact absurd rfl hne
  · rw [max_eq_left hgt.le] at hmax ⊢
    rw [Int.gcd_comm]
    exact gcd_lehmerCyclotomicInt_dvd_maxPrimeFac ζ η hk hgt hmax

variable (ζ η) in
/-- Prime factorization of `lehmerIntrinsicPart` for a Lehmer pair $(\zeta, \eta, c_1, c_2)$ and
$k \ge 1$: at any prime $p$, the exponent of $p$ in $\Pi_k$ equals $\kappa(p)$ when
$\varrho(p) = k$ and $0$ otherwise. -/
theorem factorization_lehmerIntrinsicPart [IsLehmerPair ζ η c₁ c₂]
    {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    (lehmerIntrinsicPart c₁ c₂ k).factorization p =
      if lehmerRank c₁ c₂ p = k then lehmerEntryVal c₁ c₂ p else 0 := by
  set S := (lehmerSeqInt c₁ c₂ k).natAbs.primeFactors.filter (fun q ↦ lehmerRank c₁ c₂ q = k)
  have hp_mem_iff : p ∈ S ↔ lehmerRank c₁ c₂ p = k := by
    refine ⟨fun hmem ↦ (Finset.mem_filter.mp hmem).2, fun hrk ↦ ?_⟩
    have hpc2 : Nat.Coprime p c₂.natAbs := (pos_and_coprime_of_lehmerRank_pos (hrk ▸ hk)).2
    have hdvd : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k :=
      hrk ▸ dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hpc2
    have hu_ne : (lehmerSeqInt c₁ c₂ k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (lehmerSeqInt_ne_zero ζ η hk)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd), hu_ne⟩,
        hrk⟩
  have hS_ne : ∀ q ∈ S, q ^ lehmerEntryVal c₁ c₂ q ≠ 0 := fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).ne_zero
  rw [lehmerIntrinsicPart_def, Nat.factorization_prod_apply hS_ne]
  change (∑ q ∈ S, (q ^ lehmerEntryVal c₁ c₂ q).factorization p) = _
  by_cases hrk : lehmerRank c₁ c₂ p = k
  · simp only [hrk, ↓reduceIte]
    rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self hp
    · intro q hq hqp
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)
      have hqp_zero : q.factorization p = 0 := by
        by_contra hne
        exact hqp (hq_prime.eq_of_factorization_pos hne)
      simp [Nat.factorization_pow, hqp_zero]
    · intro hnot
      exact absurd (hp_mem_iff.mpr hrk) hnot
  · simp only [hrk, ↓reduceIte]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqp : q ≠ p := fun h ↦ hrk (h ▸ (Finset.mem_filter.mp hq).2)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)
    have hqp_zero : q.factorization p = 0 := by
      by_contra hne
      exact hqp (hq_prime.eq_of_factorization_pos hne)
    simp [Nat.factorization_pow, hqp_zero]

variable (ζ η) in
/-- Divisibility $\Pi_k \mid |\phi_k|$ of the absolute cyclotomic Lehmer number by its intrinsic
primitive part for any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every $k \in \mathbb{N}$. -/
theorem lehmerIntrinsicPart_dvd_natAbs_lehmerCyclotomicInt [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    lehmerIntrinsicPart c₁ c₂ k ∣ (lehmerCyclotomicInt c₁ c₂ k).natAbs := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hA_ne : lehmerIntrinsicPart c₁ c₂ k ≠ 0 := Nat.ne_of_gt (lehmerIntrinsicPart_pos c₁ c₂ k)
    have hB_ne : (lehmerCyclotomicInt c₁ c₂ k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (lehmerCyclotomicInt_ne_zero ζ η k)
    rw [← Nat.factorization_prime_le_iff_dvd hA_ne hB_ne]
    intro p hp
    rw [factorization_lehmerIntrinsicPart ζ η hk hp, Nat.factorization_def _ hp]
    change (if lehmerRank c₁ c₂ p = k then lehmerEntryVal c₁ c₂ p else 0) ≤
      padicValInt p (lehmerCyclotomicInt c₁ c₂ k)
    by_cases hrk : lehmerRank c₁ c₂ p = k
    · simp only [hrk, ↓reduceIte]
      have hpc2 : Nat.Coprime p c₂.natAbs := (pos_and_coprime_of_lehmerRank_pos (hrk ▸ hk)).2
      rw [← hrk, padicValInt_lehmerCyclotomicInt_lehmerRank ζ η hp hpc2]
    · simp [hrk]

variable (ζ η) in
/-- Multiplicative primitive-part decomposition $|\phi_k| = \lambda_k \Pi_k$ for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every $k \in \mathbb{N}$. -/
theorem natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    (lehmerCyclotomicInt c₁ c₂ k).natAbs =
      lehmerExtrinsicFactor c₁ c₂ k * lehmerIntrinsicPart c₁ c₂ k := by
  rw [lehmerExtrinsicFactor_def,
    Nat.div_mul_cancel (lehmerIntrinsicPart_dvd_natAbs_lehmerCyclotomicInt ζ η k)]

variable (ζ η) in
/-- Positivity $\lambda_k \ge 1$ of `lehmerExtrinsicFactor` for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every $k \in \mathbb{N}$. -/
theorem lehmerExtrinsicFactor_pos [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    1 ≤ lehmerExtrinsicFactor c₁ c₂ k := by
  by_contra! hlt
  have h0 : lehmerExtrinsicFactor c₁ c₂ k = 0 := by omega
  have hmul := natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart ζ η (c₁ := c₁) (c₂ := c₂) k
  rw [h0, zero_mul, Int.natAbs_eq_zero] at hmul
  exact lehmerCyclotomicInt_ne_zero ζ η k hmul

variable (ζ η) in
/-- Prime factorization of `lehmerExtrinsicFactor` for a Lehmer pair $(\zeta, \eta, c_1, c_2)$ and
$k \ge 1$: at any prime $p$, the exponent of $p$ in $\lambda_k$ equals $0$ when $\varrho(p) = k$
and $\nu_p(\phi_k)$ when $\varrho(p) \ne k$. -/
theorem factorization_lehmerExtrinsicFactor [IsLehmerPair ζ η c₁ c₂]
    {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    (lehmerExtrinsicFactor c₁ c₂ k).factorization p =
      if lehmerRank c₁ c₂ p = k then 0 else padicValInt p (lehmerCyclotomicInt c₁ c₂ k) := by
  have hlam_ne : lehmerExtrinsicFactor c₁ c₂ k ≠ 0 := Nat.ne_of_gt (lehmerExtrinsicFactor_pos ζ η k)
  have hpi_ne : lehmerIntrinsicPart c₁ c₂ k ≠ 0 := Nat.ne_of_gt (lehmerIntrinsicPart_pos c₁ c₂ k)
  have hmul := congrArg (fun n : ℕ ↦ n.factorization p)
    (natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart ζ η (c₁ := c₁) (c₂ := c₂) k)
  rw [Nat.factorization_mul hlam_ne hpi_ne, add_apply,
    Nat.factorization_def _ hp, factorization_lehmerIntrinsicPart ζ η hk hp] at hmul
  change padicValInt p (lehmerCyclotomicInt c₁ c₂ k) = _ at hmul
  by_cases hrk : lehmerRank c₁ c₂ p = k
  · have hpc2 : Nat.Coprime p c₂.natAbs := (pos_and_coprime_of_lehmerRank_pos (hrk ▸ hk)).2
    have hval : padicValInt p (lehmerCyclotomicInt c₁ c₂ k) = lehmerEntryVal c₁ c₂ p :=
      hrk ▸ padicValInt_lehmerCyclotomicInt_lehmerRank ζ η hp hpc2
    simp only [hrk, ↓reduceIte] at hmul ⊢
    omega
  · simp only [hrk, ↓reduceIte] at hmul ⊢
    omega

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every integer $k \ge 13$, the extrinsic
factor $\lambda_k$ divides $P^+(k / \gcd(k, 3))$. -/
theorem lehmerExtrinsicFactor_dvd_maxPrimeFac [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 13 ≤ k) :
    lehmerExtrinsicFactor c₁ c₂ k ∣ (k / Nat.gcd k 3).maxPrimeFac := by
  set Q := (k / Nat.gcd k 3).maxPrimeFac
  have hQ : Q.Prime := Nat.prime_maxPrimeFac_of_one_lt (by have := five_le_div_gcd_three hk; omega)
  have hlam_ne : lehmerExtrinsicFactor c₁ c₂ k ≠ 0 := Nat.ne_of_gt (lehmerExtrinsicFactor_pos ζ η k)
  rw [← Nat.factorization_prime_le_iff_dvd hlam_ne hQ.ne_zero]
  intro p hp
  rw [factorization_lehmerExtrinsicFactor ζ η (by omega) hp]
  by_cases hrk : lehmerRank c₁ c₂ p = k
  · simp [hrk]
  · simp only [hrk, ↓reduceIte]
    by_cases hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ k
    · obtain ⟨hpQ, hval1⟩ :=
        prime_eq_maxPrimeFac_and_padicValInt_eq_one_of_dvd_lehmerCyclotomicInt ζ η hk hp hdvd hrk
      rw [hval1, hpQ, hQ.factorization_self]
    · rw [padicValInt.eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _

variable (ζ η) in
/-- Stewart's dichotomy for the extrinsic factor: for any Lehmer pair $(\zeta, \eta, c_1, c_2)$
and every integer $k \ge 13$, either $\lambda_k = 1$ or $\lambda_k = P^+(k / \gcd(k, 3))$. -/
theorem lehmerExtrinsicFactor_eq_one_or_maxPrimeFac [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 13 ≤ k) :
    lehmerExtrinsicFactor c₁ c₂ k = 1 ∨
      lehmerExtrinsicFactor c₁ c₂ k = (k / Nat.gcd k 3).maxPrimeFac := by
  have hQ : (k / Nat.gcd k 3).maxPrimeFac.Prime :=
    Nat.prime_maxPrimeFac_of_one_lt (by have := five_le_div_gcd_three hk; omega)
  exact (Nat.dvd_prime hQ).mp (lehmerExtrinsicFactor_dvd_maxPrimeFac ζ η hk)

variable (ζ η) in
/-- Upper bound $\lambda_k \le P^+(k / \gcd(k, 3))$ on `lehmerExtrinsicFactor` for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and $k \ge 13$. -/
theorem lehmerExtrinsicFactor_le_maxPrimeFac [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 13 ≤ k) :
    lehmerExtrinsicFactor c₁ c₂ k ≤ (k / Nat.gcd k 3).maxPrimeFac := by
  have hQ : (k / Nat.gcd k 3).maxPrimeFac.Prime :=
    Nat.prime_maxPrimeFac_of_one_lt (by have := five_le_div_gcd_three hk; omega)
  exact Nat.le_of_dvd hQ.pos (lehmerExtrinsicFactor_dvd_maxPrimeFac ζ η hk)

variable (ζ η) in
/-- Coarse upper bound $\lambda_k \le k$ on `lehmerExtrinsicFactor` for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and $k \ge 13$. -/
theorem lehmerExtrinsicFactor_le [IsLehmerPair ζ η c₁ c₂]
    {k : ℕ} (hk : 13 ≤ k) :
    lehmerExtrinsicFactor c₁ c₂ k ≤ k :=
  (lehmerExtrinsicFactor_le_maxPrimeFac ζ η hk).trans
    (Nat.maxPrimeFac_le.trans (Nat.div_le_self k _))

-- Non-vacuity witness 1: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` at
-- `k = 25 = 5 * 5`, the prime `p = 5` satisfies `lehmerRank 1 (-1) 5 = 5 ≠ 25` and divides
-- `lehmerCyclotomicInt 1 (-1) 25`, actively realizing the extrinsic prime
-- `5 = (25 / Nat.gcd 25 3).maxPrimeFac`, `padicValInt 5 (lehmerCyclotomicInt 1 (-1) 25) = 1`,
-- `lehmerExtrinsicFactor 1 (-1) 25 = 5`, and `Int.gcd (lehmerCyclotomicInt 1 (-1) 5)
-- (lehmerCyclotomicInt 1 (-1) 25) = 5`.
example :
    lehmerRank 1 (-1) 5 = 5 ∧
      (5 : ℤ) ∣ lehmerCyclotomicInt 1 (-1) 25 ∧
      5 = (25 / Nat.gcd 25 3).maxPrimeFac ∧
      padicValInt 5 (lehmerCyclotomicInt 1 (-1) 25) = 1 ∧
      lehmerExtrinsicFactor 1 (-1) 25 = 5 ∧
      Int.gcd (lehmerCyclotomicInt 1 (-1) 5) (lehmerCyclotomicInt 1 (-1) 25) = 5 := by
  have hr5 : lehmerRank 1 (-1) 5 = 5 :=
    lehmerRank_eq_self_of_dvd_disc fibLehmerZeta fibLehmerEta
      (by decide) (by decide) (by decide) (by decide)
  have hval25 : padicValInt 5 (lehmerCyclotomicInt 1 (-1) 25) = 1 := by
    have hv := padicValInt_lehmerCyclotomicInt_lehmerRank_mul fibLehmerZeta fibLehmerEta
      (c₁ := 1) (c₂ := -1) (p := 5) (t := 5) (by decide) (by decide) (by decide) (by decide)
    rw [hr5, show 5 * 5 = 25 by decide] at hv
    have hpow : ∃ e : ℕ, 1 ≤ e ∧ 5 = 5 ^ e := ⟨1, le_rfl, rfl⟩
    simpa [hpow] using hv
  have hdvd25 : ((5 : ℕ) : ℤ) ∣ lehmerCyclotomicInt 1 (-1) 25 := by
    by_contra hndvd
    have h0 : padicValInt 5 (lehmerCyclotomicInt 1 (-1) 25) = 0 :=
      padicValInt.eq_zero_of_not_dvd hndvd
    omega
  obtain ⟨hmax, hval25'⟩ :=
    prime_eq_maxPrimeFac_and_padicValInt_eq_one_of_dvd_lehmerCyclotomicInt
      fibLehmerZeta fibLehmerEta (k := 25) (p := 5) (by decide) (by decide) hdvd25 (by omega)
  have hfac_ext : (lehmerExtrinsicFactor 1 (-1) 25).factorization 5 = 1 := by
    rw [factorization_lehmerExtrinsicFactor fibLehmerZeta fibLehmerEta (by decide) (by decide)]
    simp [hr5, hval25']
  have hext_ne1 : lehmerExtrinsicFactor 1 (-1) 25 ≠ 1 := by
    intro h1
    rw [h1, Nat.factorization_one, zero_apply] at hfac_ext
    omega
  have hext_eq : lehmerExtrinsicFactor 1 (-1) 25 = 5 := by
    rcases lehmerExtrinsicFactor_eq_one_or_maxPrimeFac fibLehmerZeta fibLehmerEta
        (c₁ := 1) (c₂ := -1) (k := 25) (by decide) with h1 | hQ
    · exact absurd h1 hext_ne1
    · exact hQ.trans hmax.symm
  have hdvd5 : (5 : ℤ) ∣ lehmerCyclotomicInt 1 (-1) 5 := by
    have hdvd_u5 : (5 : ℤ) ∣ lehmerSeqInt 1 (-1) 5 :=
      hr5 ▸ dvd_lehmerSeqInt_lehmerRank 1 (by decide) (by decide)
    have hκ_pos : 1 ≤ lehmerEntryVal 1 (-1) 5 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      rw [lehmerEntryVal_def, hr5]
      exact ((padicValInt_dvd_iff 1 _).mp (by simpa using hdvd_u5)).resolve_left
        (lehmerSeqInt_ne_zero fibLehmerZeta fibLehmerEta (by decide))
    have hval5 : 1 ≤ padicValInt 5 (lehmerCyclotomicInt 1 (-1) 5) := by
      have hv5 := padicValInt_lehmerCyclotomicInt_lehmerRank fibLehmerZeta fibLehmerEta
        (c₁ := 1) (c₂ := -1) (p := 5) (by decide) (by decide)
      rw [hr5] at hv5
      omega
    by_contra hndvd5
    have h0 : padicValInt 5 (lehmerCyclotomicInt 1 (-1) 5) = 0 :=
      padicValInt.eq_zero_of_not_dvd (by simpa using hndvd5)
    omega
  have hgcd_dvd_5 :
      Int.gcd (lehmerCyclotomicInt 1 (-1) 5) (lehmerCyclotomicInt 1 (-1) 25) ∣ 5 := by
    have hd := gcd_lehmerCyclotomicInt_dvd_maxPrimeFac fibLehmerZeta fibLehmerEta
      (c₁ := 1) (c₂ := -1) (h := 5) (k := 25) (by decide) (by decide) (by decide)
    rwa [← hmax] at hd
  have h5_dvd_gcd :
      5 ∣ Int.gcd (lehmerCyclotomicInt 1 (-1) 5) (lehmerCyclotomicInt 1 (-1) 25) := by
    rw [Int.gcd_def]
    exact Nat.dvd_gcd
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd5))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd25))
  exact ⟨hr5, hdvd25, hmax, hval25', hext_eq, Nat.dvd_antisymm hgcd_dvd_5 h5_dvd_gcd⟩

-- Non-vacuity witness 2: for the Fibonacci Lehmer pair `(1, -1)` at the prime index `k = 13`,
-- `lehmerExtrinsicFactor 1 (-1) 13 = 1` (realizing the trivial branch of
-- `lehmerExtrinsicFactor_eq_one_or_maxPrimeFac`), while `lehmerIntrinsicPart 1 (-1) 3 = 2 > 1`.
example : lehmerExtrinsicFactor 1 (-1) 13 = 1 ∧ lehmerIntrinsicPart 1 (-1) 3 = 2 := by
  have hext13 : lehmerExtrinsicFactor 1 (-1) 13 = 1 := by
    have hne0 : lehmerExtrinsicFactor 1 (-1) 13 ≠ 0 :=
      Nat.ne_of_gt (lehmerExtrinsicFactor_pos fibLehmerZeta fibLehmerEta 13)
    refine Nat.eq_of_factorization_eq hne0 one_ne_zero fun p ↦ ?_
    rw [Nat.factorization_one, zero_apply]
    by_cases hp : p.Prime
    · rw [factorization_lehmerExtrinsicFactor fibLehmerZeta fibLehmerEta (by decide) hp]
      by_cases hr13 : lehmerRank 1 (-1) p = 13
      · simp [hr13]
      · simp only [hr13, ↓reduceIte]
        refine padicValInt.eq_zero_of_not_dvd fun hdvd ↦ hr13 ?_
        obtain ⟨hpc2, hrd⟩ :=
          coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta
            hp hdvd
        have hr3 : 3 ≤ lehmerRank 1 (-1) p := three_le_lehmerRank_of_prime 1 hp hpc2
        exact ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hrd).resolve_left (by omega)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  have hint3 : lehmerIntrinsicPart 1 (-1) 3 = 2 := by
    have hr2 : lehmerRank 1 (-1) 2 = 3 :=
      (lehmerRank_two_and_four_of_not_two_dvd_c1 (c₁ := 1) (c₂ := -1)
        fibLehmerZeta fibLehmerEta (by decide) (by decide)).1
    have hκ2 : lehmerEntryVal 1 (-1) 2 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [lehmerEntryVal_def, hr2, lehmerSeqInt_three]
      exact padicValInt_self (p := 2)
    have hne0 : lehmerIntrinsicPart 1 (-1) 3 ≠ 0 :=
      Nat.ne_of_gt (lehmerIntrinsicPart_pos 1 (-1) 3)
    refine Nat.eq_of_factorization_eq hne0 (by decide) fun p ↦ ?_
    by_cases hp : p.Prime
    · rw [factorization_lehmerIntrinsicPart fibLehmerZeta fibLehmerEta (by decide) hp]
      rcases eq_or_ne p 2 with rfl | hp2
      · simp [hr2, hκ2, Nat.Prime.factorization_self Nat.prime_two]
      · have hr_ne3 : lehmerRank 1 (-1) p ≠ 3 := by
          intro hrp3
          have hdvd_u3 : (p : ℤ) ∣ lehmerSeqInt 1 (-1) 3 :=
            hrp3 ▸ dvd_lehmerSeqInt_lehmerRank 1 hp.one_lt.le (by simp)
          rw [lehmerSeqInt_three] at hdvd_u3
          have hp_dvd_2 : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using hdvd_u3)
          exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hp_dvd_2).resolve_left hp.ne_one)
        have hp2_zero : (2 : ℕ).factorization p = 0 := by
          by_contra hne
          exact hp2 (Nat.Prime.eq_of_factorization_pos Nat.prime_two hne).symm
        simp [hr_ne3, hp2_zero]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact ⟨hext13, hint3⟩

end IsLehmerPair

end LehmerStewartPrimitiveDivisor
