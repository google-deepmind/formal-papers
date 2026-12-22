module

public import PaperLib.NumberTheory.LSeries.Conditional
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# Non-Principal Pólya–Vinogradov Bounds and Ordered Dirichlet Series on `Re(s) > 0`

This module removes the primitivity restriction from the Pólya–Vinogradov character sum inequality
and establishes the ordered-sum Dirichlet series representation of `DirichletCharacter.LFunction`
and all its higher complex derivatives on the open half-plane $\{\mathrm{Re}(s) > 0\}$ for any
non-principal Dirichlet character $\chi \ne 1$:

- **Non-principal Pólya–Vinogradov inequality**: using Möbius inclusion--exclusion over the prime
  factors of the level $q$ that do not divide the conductor $d = \mathrm{cond}(\chi)$, together with
  the combinatorial prime-product bound $4^{\lvert S \rvert} \le 3 \prod_{p \in S} p$, any
  non-principal character modulo $q \ne 0$ satisfies
  $\left\|\sum_{A < n \le B} \chi(n)\right\| \le 2 \sqrt{q}\,(1 + \log q)$ (and the corresponding
  natural-interval bound on `Finset.Ico M N`).
- **Ordered Dirichlet series on $\mathrm{Re}(s) > 0$**: for $\chi \ne 1$, boundedness of partial
  sums gives $\sigma_c(\chi) \le 0$, so both $\sum \chi(n) n^{-s}$ and its iterated logarithmic
  weights $\sum (\log n)^\ell \chi(n) n^{-s}$ converge ordinarily for $\mathrm{Re}(s) > 0$, and
  analytic continuation from $\mathrm{Re}(s) > 1$ identifies $\chi.\mathrm{LFunction}(s)$ and
  $\mathrm{iteratedDeriv}\,\ell\,(\chi.\mathrm{LFunction})\,s$ with the ordered Dirichlet sums.
- **Non-vacuity and sharpness witnesses**: an imprimitive non-principal character modulo $6$ lifted
  from level $3$ certifying `¬ χ₆.IsPrimitive`, `χ₆ ≠ 1`, the Pólya–Vinogradov bound, and the
  ordered-sum representation at $s = 1 / 2$, together with a divergence witness at $s = 1$ for the
  principal character modulo $1$.

## Main declarations

- `DirichletCharacter.norm_sum_Ioc_le_polyaVinogradov`,
  `DirichletCharacter.norm_sum_Ico_le_polyaVinogradov`: Pólya–Vinogradov bounds for any
  non-principal complex Dirichlet character (without requiring primitivity).
- `DirichletCharacter.abscissaOfConv_le_zero`,
  `DirichletCharacter.LSeriesConverges_of_re_pos`,
  `DirichletCharacter.LSeriesConverges_logPowMul_of_re_pos`: conditional abscissa bound and
  ordinary convergence on $\{\mathrm{Re}(s) > 0\}$ for $\chi \ne 1$ and its logarithmic iterates.
- `DirichletCharacter.LFunction_eq_orderedSum`,
  `DirichletCharacter.iteratedDeriv_LFunction_eq_orderedSum`,
  `DirichletCharacter.LSeries_term_logPowMul_of_ne_zero`,
  `DirichletCharacter.tendsto_sum_Icc_logPow_mul_div_cpow_eq_iteratedDeriv_LFunction`: ordered
  Dirichlet series identities for $\chi.\mathrm{LFunction}$ and its higher derivatives on
  $\{\mathrm{Re}(s) > 0\}$.
- `DirichletCharacter.exists_imprimitive_modSix_witness`,
  `DirichletCharacter.not_LSeriesConverges_modOne_one`: imprimitive modulo-$6$ non-vacuity
  witness and principal modulo-$1$ divergence witness at $s = 1$.

## References

* Xinghua Cui, Zhifeng Peng, Yutong Song, Shengbo Zhao, *Extreme values of derivatives of
  Dirichlet $L$-functions*, arXiv:2607.04084 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Finset
open scoped Topology

namespace DirichletCharacter

/-! ### Non-principal Pólya–Vinogradov inequality -/

private lemma four_pow_card_le_three_mul_prod_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    4 ^ S.card ≤ 3 * ∏ p ∈ S, p := by
  let S₀ : Finset ℕ := S.filter (fun p ↦ p ≤ 3)
  let S₁ : Finset ℕ := S.filter (fun p ↦ 3 < p)
  have hdisj : Disjoint S₀ S₁ := by
    refine Finset.disjoint_filter.mpr fun p _ hp0 hp1 ↦ by omega
  have hunion : S₀ ∪ S₁ = S := by
    ext p
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
      rcases le_or_gt p 3 with hle | hlt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hlt⟩⟩
  have hS₀_sub : S₀ ∈ ({2, 3} : Finset ℕ).powerset := by
    rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨hpS, hp3⟩ := Finset.mem_filter.mp hp
    have hp2 : 2 ≤ p := (hS p hpS).two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsmall : 4 ^ S₀.card ≤ 3 * ∏ p ∈ S₀, p := by
    have hall : ∀ T ∈ ({2, 3} : Finset ℕ).powerset, 4 ^ T.card ≤ 3 * ∏ p ∈ T, p := by decide
    exact hall S₀ hS₀_sub
  have hlarge : 4 ^ S₁.card ≤ ∏ p ∈ S₁, p := by
    calc
      4 ^ S₁.card = ∏ _p ∈ S₁, 4 := by simp
      _ ≤ ∏ p ∈ S₁, p := Finset.prod_le_prod fun p hp ↦ by
          obtain ⟨hpS, hp3⟩ := Finset.mem_filter.mp hp
          have hp_prime : p.Prime := hS p hpS
          have hp4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp_prime; exact absurd hp_prime (by decide)
          omega
  calc
    4 ^ S.card = 4 ^ (S₀ ∪ S₁).card := by rw [hunion]
    _ = 4 ^ (S₀.card + S₁.card) := by rw [Finset.card_union_of_disjoint hdisj]
    _ = 4 ^ S₀.card * 4 ^ S₁.card := by rw [pow_add]
    _ ≤ (3 * ∏ p ∈ S₀, p) * (∏ p ∈ S₁, p) := Nat.mul_le_mul hsmall hlarge
    _ = 3 * ((∏ p ∈ S₀, p) * (∏ p ∈ S₁, p)) := by ring
    _ = 3 * ∏ p ∈ S, p := by rw [← Finset.prod_union hdisj, hunion]

private lemma prod_dvd_int_iff_forall_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (a : ℤ) :
    (∏ p ∈ T, (p : ℤ)) ∣ a ↔ ∀ p ∈ T, (p : ℤ) ∣ a := by
  classical
  refine ⟨fun h p hp ↦ (Finset.dvd_prod_of_mem _ hp).trans h, ?_⟩
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    intro h
    rw [Finset.prod_insert hpT]
    have hpa : (p : ℤ) ∣ a := h p (Finset.mem_insert_self p T)
    have hTa : (∏ r ∈ T, (r : ℤ)) ∣ a :=
      ih (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ h r (Finset.mem_insert_of_mem hr))
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p T)
    have hcop_nat : Nat.Coprime p (∏ r ∈ T, r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_prime : r.Prime := hT r (Finset.mem_insert_of_mem hr)
      have hne : p ≠ r := fun heq ↦ hpT (heq ▸ hr)
      exact (Nat.coprime_primes hp_prime hr_prime).mpr hne
    have hcop_int : IsCoprime (p : ℤ) (∏ r ∈ T, (r : ℤ)) := by
      simpa only [Nat.cast_prod] using Nat.isCoprime_iff_coprime.mpr hcop_nat
    exact hcop_int.mul_dvd hpa hTa

private lemma char_eq_sum_powerset_primitiveCharacter {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : ℤ) :
    χ a =
      ∑ T ∈ (q.primeFactors.filter (fun p ↦ ¬ p ∣ χ.conductor)).powerset,
        (-1 : ℂ) ^ T.card *
          (if (∏ p ∈ T, (p : ℤ)) ∣ a then χ.primitiveCharacter a else 0) := by
  classical
  let S : Finset ℕ := q.primeFactors.filter (fun p ↦ ¬ p ∣ χ.conductor)
  let d : ℕ := χ.conductor
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hprod_expand :
      ∏ p ∈ S, (1 - (if (p : ℤ) ∣ a then (1 : ℂ) else 0)) =
        ∑ T ∈ S.powerset,
          (-1 : ℂ) ^ T.card * (if (∏ p ∈ T, (p : ℤ)) ∣ a then (1 : ℂ) else 0) := by
    have hsub :
        ∏ p ∈ S, (1 - (if (p : ℤ) ∣ a then (1 : ℂ) else 0)) =
          ∏ p ∈ S, (-(if (p : ℤ) ∣ a then (1 : ℂ) else 0) + 1) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      ring
    rw [hsub, Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hS_prime p (Finset.mem_powerset.mp hT hp)
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    congr 1
    by_cases hdvd : (∏ p ∈ T, (p : ℤ)) ∣ a
    · simp only [hdvd, ↓reduceIte]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      simp [(prod_dvd_int_iff_forall_dvd hT_prime a).mp hdvd p hp]
    · simp only [hdvd, ↓reduceIte]
      have hnot : ∃ p ∈ T, ¬ (p : ℤ) ∣ a := by
        by_contra! hall
        exact hdvd ((prod_dvd_int_iff_forall_dvd hT_prime a).mpr hall)
      obtain ⟨p, hpT, hndvd⟩ := hnot
      exact Finset.prod_eq_zero hpT (by simp [hndvd])
  have hfactor :
      χ a = (∏ p ∈ S, (1 - (if (p : ℤ) ∣ a then (1 : ℂ) else 0))) * χ.primitiveCharacter a := by
    by_cases hex : ∃ p ∈ S, (p : ℤ) ∣ a
    · obtain ⟨p, hpS, hpa⟩ := hex
      have hprod0 : ∏ r ∈ S, (1 - (if (r : ℤ) ∣ a then (1 : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero hpS (by simp [hpa])
      have hp_prime : p.Prime := hS_prime p hpS
      have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      have hnotcop : ¬ IsCoprime a (q : ℤ) := by
        intro hcop
        obtain ⟨u, v, huv⟩ := hcop
        have hp1 : (p : ℤ) ∣ 1 := by
          rw [← huv]
          exact dvd_add (dvd_mul_of_dvd_right hpa u)
            (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpq) v)
        have hp_dvd1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hp1)
        exact hp_prime.not_dvd_one hp_dvd1
      have hχ0 : χ a = 0 := (DirichletCharacter.apply_eq_zero_iff χ a).mpr hnotcop
      rw [hχ0, hprod0, zero_mul]
    · push Not at hex
      have hprod1 : ∏ p ∈ S, (1 - (if (p : ℤ) ∣ a then (1 : ℂ) else 0)) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by simp [hex p hp]
      rw [hprod1, one_mul]
      by_cases hcopd : IsCoprime a (d : ℤ)
      · have hcopq : IsCoprime a (q : ℤ) := by
          have hcop_nat : a.natAbs.Coprime q := by
            by_contra hnotcop
            set g : ℕ := a.natAbs.gcd q
            have hg1 : g ≠ 1 := hnotcop
            set p : ℕ := g.minFac
            have hp_prime : p.Prime := Nat.minFac_prime hg1
            have hpg : p ∣ g := Nat.minFac_dvd g
            have hpa_nat : p ∣ a.natAbs := hpg.trans (Nat.gcd_dvd_left _ _)
            have hpq_nat : p ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
            have hpa_int : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa_nat
            by_cases hpd : p ∣ d
            · obtain ⟨u, v, huv⟩ := hcopd
              have hp1 : (p : ℤ) ∣ 1 := by
                rw [← huv]
                exact dvd_add (dvd_mul_of_dvd_right hpa_int u)
                  (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) v)
              exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hp1))
            · have hpS : p ∈ S := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpq_nat, NeZero.ne q⟩, hpd⟩
              exact hex p hpS hpa_int
          have hcop_abs : IsCoprime (a.natAbs : ℤ) (q : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr hcop_nat
          rcases Int.natAbs_eq a with ha | ha
          · exact ha ▸ hcop_abs
          · rw [ha]
            exact hcop_abs.neg_left
        exact (χ.primitiveCharacter_apply_of_isCoprime hcopq).symm
      · have hnotcopq : ¬ IsCoprime a (q : ℤ) := by
          intro hcopq
          obtain ⟨u, v, huv⟩ := hcopq
          refine hcopd ⟨u, v * ((q / d : ℕ) : ℤ), ?_⟩
          have hqd : (q : ℤ) = (d : ℤ) * ((q / d : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
          rw [← huv, hqd]
          ring
        have hχ0 : χ a = 0 := (DirichletCharacter.apply_eq_zero_iff χ a).mpr hnotcopq
        have hχ₀0 : χ.primitiveCharacter a = 0 :=
          (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter a).mpr hcopd
        rw [hχ0, hχ₀0]
  rw [hfactor, hprod_expand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split_ifs <;> ring

private lemma sum_Ioc_dvd_primitiveCharacter_eq {d : ℕ} (χ₀ : DirichletCharacter ℂ d)
    {P : ℤ} (hP : 0 < P) (A B : ℤ) :
    ∑ n ∈ Finset.Ioc A B, (if P ∣ n then χ₀ n else 0) =
      χ₀ P * ∑ m ∈ Finset.Ioc (A / P) (B / P), χ₀ m := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun m ↦ P * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Ioc] at hm
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have hltA : A < m * P := by
      by_contra! hle
      have : m ≤ A / P := (Int.le_ediv_iff_mul_le hP).mpr hle
      omega
    have hleB : m * P ≤ B := (Int.le_ediv_iff_mul_le hP).mp hm.2
    refine ⟨⟨by linarith [mul_comm P m], by linarith [mul_comm P m]⟩, dvd_mul_right P m⟩
  · intro m₁ _ m₂ _ heq
    exact mul_left_cancel₀ hP.ne' heq
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hnA, hnB⟩, ⟨m, rfl⟩⟩ := hn
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Ioc]
    have hmB : m ≤ B / P := (Int.le_ediv_iff_mul_le hP).mpr (by linarith [mul_comm P m])
    have hmA : A / P < m := by
      by_contra! hle
      have : m * P ≤ A := (Int.le_ediv_iff_mul_le hP).mp hle
      linarith [mul_comm P m]
    exact ⟨hmA, hmB⟩
  · intro m _
    push_cast
    exact (map_mul χ₀ (P : ZMod d) (m : ZMod d)).symm

/-- **Non-principal Pólya–Vinogradov inequality (integer intervals).** For any nonzero modulus
$q \ne 0$, any non-principal complex Dirichlet character $\chi \ne 1$ modulo $q$, and any integers
$A, B \in \mathbb{Z}$,
$\left\|\sum_{A < n \le B} \chi(n)\right\| \le 2\sqrt{q}\,(1 + \log q)$,
without requiring $\chi$ to be primitive. -/
theorem norm_sum_Ioc_le_polyaVinogradov {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (A B : ℤ) :
    ‖∑ n ∈ Finset.Ioc A B, χ n‖ ≤ 2 * Real.sqrt q * (1 + Real.log q) := by
  let d : ℕ := χ.conductor
  let χ₀ : DirichletCharacter ℂ d := χ.primitiveCharacter
  let S : Finset ℕ := q.primeFactors.filter (fun p ↦ ¬ p ∣ d)
  have hd0 : d ≠ 0 := χ.conductor_ne_zero
  have hd1 : d ≠ 1 := fun h1 ↦ hχ (eq_one_iff_conductor_eq_one.mpr h1)
  have hd2 : 2 ≤ d := by omega
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hd_le_q : d ≤ q := Nat.le_of_dvd (NeZero.pos q) hd_dvd
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hsum_eq :
      ∑ n ∈ Finset.Ioc A B, χ n =
        ∑ T ∈ S.powerset,
          (-1 : ℂ) ^ T.card *
            ∑ n ∈ Finset.Ioc A B, (if (∏ p ∈ T, (p : ℤ)) ∣ n then χ₀ n else 0) := by
    calc
      ∑ n ∈ Finset.Ioc A B, χ n
        = ∑ n ∈ Finset.Ioc A B, ∑ T ∈ S.powerset,
            (-1 : ℂ) ^ T.card * (if (∏ p ∈ T, (p : ℤ)) ∣ n then χ₀ n else 0) := by
          refine Finset.sum_congr rfl fun n _ ↦ char_eq_sum_powerset_primitiveCharacter χ n
      _ = ∑ T ∈ S.powerset, ∑ n ∈ Finset.Ioc A B,
            (-1 : ℂ) ^ T.card * (if (∏ p ∈ T, (p : ℤ)) ∣ n then χ₀ n else 0) :=
          Finset.sum_comm
      _ = ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card *
            ∑ n ∈ Finset.Ioc A B, (if (∏ p ∈ T, (p : ℤ)) ∣ n then χ₀ n else 0) := by
          refine Finset.sum_congr rfl fun T _ ↦ (Finset.mul_sum _ _ _).symm
  have hT_bound (T : Finset ℕ) (hT : T ∈ S.powerset) :
      ‖(-1 : ℂ) ^ T.card * ∑ n ∈ Finset.Ioc A B, (if (∏ p ∈ T, (p : ℤ)) ∣ n then χ₀ n else 0)‖ ≤
        Real.sqrt d * (1 + Real.log d) := by
    let P : ℤ := ∏ p ∈ T, (p : ℤ)
    have hP_pos : 0 < P := by
      refine Finset.prod_pos fun p hp ↦ ?_
      exact_mod_cast (hS_prime p (Finset.mem_powerset.mp hT hp)).pos
    have hreidx := sum_Ioc_dvd_primitiveCharacter_eq χ₀ hP_pos A B
    have hprim :=
      χ.primitiveCharacter_isPrimitive.norm_sum_Ioc_le_polyaVinogradov hd2 (A / P) (B / P)
    have hχ₀_le : ‖χ₀ P‖ ≤ 1 := χ₀.norm_le_one P
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hreidx, norm_mul]
    calc
      ‖χ₀ P‖ * ‖∑ m ∈ Finset.Ioc (A / P) (B / P), χ₀ m‖
        ≤ 1 * (Real.sqrt d * (1 + Real.log d)) :=
          mul_le_mul hχ₀_le hprim (norm_nonneg _) zero_le_one
      _ = Real.sqrt d * (1 + Real.log d) := one_mul _
  have hS_dvd : (∏ p ∈ S, p) ∣ q / d := by
    have hq_div_ne : q / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd_dvd) (Nat.pos_of_ne_zero hd0)).ne'
    have hS_sub : S ⊆ (q / d).primeFactors := by
      intro p hp
      have hp_prime : p.Prime := hS_prime p hp
      have hp_dvd_q : p ∣ q := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_not_d : ¬ p ∣ d := (Finset.mem_filter.mp hp).2
      have hp_dvd_mul : p ∣ d * (q / d) := by rwa [Nat.mul_div_cancel' hd_dvd]
      have hp_dvd_quot : p ∣ q / d := (hp_prime.dvd_mul.mp hp_dvd_mul).resolve_left hp_not_d
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_quot, hq_div_ne⟩
    have hprod_dvd : (∏ p ∈ S, p) ∣ ∏ p ∈ (q / d).primeFactors, p := by
      rw [← Finset.prod_sdiff hS_sub]
      exact dvd_mul_left _ _
    exact hprod_dvd.trans (Nat.prod_primeFactors_dvd (q / d))
  have hprod_mul_le : d * ∏ p ∈ S, p ≤ q := by
    have hq_div_pos : 0 < q / d := Nat.div_pos hd_le_q (Nat.pos_of_ne_zero hd0)
    have hle : ∏ p ∈ S, p ≤ q / d := Nat.le_of_dvd hq_div_pos hS_dvd
    calc
      d * ∏ p ∈ S, p ≤ d * (q / d) := Nat.mul_le_mul_left d hle
      _ = q := Nat.mul_div_cancel' hd_dvd
  have htwo_pow : (2 : ℝ) ^ S.card ≤ 2 * Real.sqrt (∏ p ∈ S, p : ℕ) := by
    have hnat : 4 ^ S.card ≤ 4 * ∏ p ∈ S, p :=
      (four_pow_card_le_three_mul_prod_primes hS_prime).trans (by omega)
    have hreal : ((2 : ℝ) ^ S.card) ^ 2 ≤ (2 * Real.sqrt (∏ p ∈ S, p : ℕ)) ^ 2 := by
      have hcast : ((4 ^ S.card : ℕ) : ℝ) ≤ ((4 * ∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hnat
      have hlhs : ((2 : ℝ) ^ S.card) ^ 2 = ((4 ^ S.card : ℕ) : ℝ) := by
        push_cast
        rw [← pow_mul, mul_comm S.card 2, pow_mul]
        norm_num
      have hrhs : (2 * Real.sqrt (∏ p ∈ S, p : ℕ)) ^ 2 = ((4 * ∏ p ∈ S, p : ℕ) : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        push_cast
        ring
      linarith
    have hnonneg : 0 ≤ 2 * Real.sqrt (∏ p ∈ S, p : ℕ) := by positivity
    exact (sq_le_sq₀ (by positivity) hnonneg).mp hreal
  have hsqrt_le : (2 : ℝ) ^ S.card * Real.sqrt d ≤ 2 * Real.sqrt q := by
    calc
      (2 : ℝ) ^ S.card * Real.sqrt d
        ≤ (2 * Real.sqrt (∏ p ∈ S, p : ℕ)) * Real.sqrt d :=
          mul_le_mul_of_nonneg_right htwo_pow (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (∏ p ∈ S, p : ℕ) * Real.sqrt d) := by ring
      _ = 2 * Real.sqrt ((∏ p ∈ S, p : ℕ) * (d : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      _ ≤ 2 * Real.sqrt q := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
          have : (∏ p ∈ S, p) * d ≤ q := by rw [mul_comm]; exact hprod_mul_le
          exact_mod_cast this
  have hlog_le : 1 + Real.log d ≤ 1 + Real.log q := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    exact add_le_add le_rfl (Real.log_le_log hd_pos (Nat.cast_le.mpr hd_le_q))
  have hlog_nonneg : 0 ≤ 1 + Real.log d := by
    have hd1_le : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith [Real.log_nonneg hd1_le]
  calc
    ‖∑ n ∈ Finset.Ioc A B, χ n‖
      ≤ ∑ T ∈ S.powerset,
          ‖(-1 : ℂ) ^ T.card *
            ∑ n ∈ Finset.Ioc A B, (if (∏ p ∈ T, (p : ℤ)) ∣ n then χ₀ n else 0)‖ := by
        rw [hsum_eq]
        exact norm_sum_le _ _
    _ ≤ ∑ _T ∈ S.powerset, Real.sqrt d * (1 + Real.log d) :=
        Finset.sum_le_sum hT_bound
    _ = (2 : ℝ) ^ S.card * Real.sqrt d * (1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_assoc]
    _ ≤ (2 * Real.sqrt q) * (1 + Real.log q) :=
        mul_le_mul hsqrt_le hlog_le hlog_nonneg (by positivity)

/-- **Non-principal Pólya–Vinogradov inequality (natural-number intervals).** For any nonzero
modulus $q \ne 0$, any non-principal complex Dirichlet character $\chi \ne 1$ modulo $q$, and any
$M, N \in \mathbb{N}$,
$\left\|\sum_{M \le n < N} \chi(n)\right\| \le 2\sqrt{q}\,(1 + \log q)$. -/
theorem norm_sum_Ico_le_polyaVinogradov {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ico M N, χ n‖ ≤ 2 * Real.sqrt q * (1 + Real.log q) := by
  have hbij : ∑ n ∈ Finset.Ico M N, χ n = ∑ k ∈ Finset.Ioc ((M : ℤ) - 1) ((N : ℤ) - 1), χ k := by
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      simp only [Finset.mem_Ioc]
      omega
    · intro n₁ _ n₂ _ heq
      exact Int.ofNat.inj heq
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ioc] at hk
      refine ⟨k.toNat, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]
        omega
      · dsimp only
        omega
    · intro n _
      simp
  rw [hbij]
  exact norm_sum_Ioc_le_polyaVinogradov hχ ((M : ℤ) - 1) ((N : ℤ) - 1)

/-! ### Ordered Dirichlet series representation on `Re(s) > 0` -/

/-- For any nonzero modulus $q \ne 0$ and non-principal character $\chi \ne 1$, the abscissa of
ordinary convergence of $\chi$ is at most $0$. -/
theorem abscissaOfConv_le_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ (χ n : ℂ)) ≤ 0 := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (χ k : ℂ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.IsBigO.of_bound q (.of_forall fun n ↦ by simpa using χ.norm_sum_Icc_le_level hχ n)
  exact_mod_cast TauCeti.LSeries.abscissaOfConv_le_of_sum_isBigO hO

/-- For any non-principal complex Dirichlet character $\chi \ne 1$ modulo $q \ne 0$, the Dirichlet
series $\sum \chi(n)\,n^{-s}$ converges ordinarily whenever $\mathrm{Re}(s) > 0$. -/
theorem LSeriesConverges_of_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    TauCeti.LSeriesConverges (fun n ↦ (χ n : ℂ)) s :=
  TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
    ((abscissaOfConv_le_zero hχ).trans_lt (by simpa using hs))

/-- For any non-principal complex Dirichlet character $\chi \ne 1$ modulo $q \ne 0$ and any
$\ell \in \mathbb{N}$, the logarithmically weighted Dirichlet series
$\sum (\log n)^\ell \chi(n)\,n^{-s}$ converges ordinarily whenever $\mathrm{Re}(s) > 0$. -/
theorem LSeriesConverges_logPowMul_of_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (ℓ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    TauCeti.LSeriesConverges (LSeries.logMul^[ℓ] (fun n ↦ (χ n : ℂ))) s :=
  TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re <| by
    rw [TauCeti.LSeries.abscissaOfConv_logPowMul]
    exact (abscissaOfConv_le_zero hχ).trans_lt (by simpa using hs)

/-- On the open right half-plane $\mathrm{Re}(s) > 0$, the analytic continuation
$\chi.\mathrm{LFunction}(s)$ of a non-principal Dirichlet character $\chi \ne 1$ coincides with its
ordered Dirichlet sum `LSeries.orderedSum (fun n ↦ (χ n : ℂ)) s`. -/
theorem LFunction_eq_orderedSum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = LSeries.orderedSum (fun n ↦ (χ n : ℂ)) s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab
        subst hab
        simpa using hy'
      · nlinarith
    exact hconv.isPreconnected
  have hL_an : AnalyticOnNhd ℂ χ.LFunction U :=
    (differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
  have hord_an : AnalyticOnNhd ℂ (LSeries.orderedSum (fun n ↦ (χ n : ℂ))) U :=
    (LSeries.analyticOnNhd_orderedSum _).mono fun z hz ↦
      (abscissaOfConv_le_zero hχ).trans_lt (by simpa using (show 0 < z.re from hz))
  have h2U : (2 : ℂ) ∈ U := by simp [U]
  have hev : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] LSeries.orderedSum (fun n ↦ (χ n : ℂ)) := by
    have h1_nhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h1_nhds] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
      (LSeriesSummable_of_one_lt_re χ hz).orderedSum_eq_LSeries]
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hord_an hU_pre h2U hev hs

/-- On the open right half-plane $\mathrm{Re}(s) > 0$, the $\ell$-th complex derivative of
$\chi.\mathrm{LFunction}$ ($\chi \ne 1$) equals $(-1)^\ell$ times the ordered Dirichlet sum of
`LSeries.logMul^[ℓ] (fun n ↦ (χ n : ℂ))`. -/
theorem iteratedDeriv_LFunction_eq_orderedSum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (ℓ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv ℓ (χ.LFunction) s =
      (-1) ^ ℓ * LSeries.orderedSum (LSeries.logMul^[ℓ] (fun n ↦ (χ n : ℂ))) s := by
  have heqOn : Set.EqOn χ.LFunction (LSeries.orderedSum (fun n ↦ (χ n : ℂ))) {z : ℂ | 0 < z.re} :=
    fun _ hz ↦ LFunction_eq_orderedSum hχ hz
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : χ.LFunction =ᶠ[𝓝 s] LSeries.orderedSum (fun n ↦ (χ n : ℂ)) :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hs) fun _ hz ↦ heqOn hz
  rw [hev.iteratedDeriv_eq]
  exact LSeries.iteratedDeriv_orderedSum ℓ
    ((abscissaOfConv_le_zero hχ).trans_lt (by simpa using hs))

/-- Evaluation of the $n$-th Dirichlet term (`n ≠ 0`) under iterated logarithmic multiplication
`LSeries.logMul^[ℓ]`. -/
@[simp 1100, grind =]
theorem LSeries_term_logPowMul_of_ne_zero (f : ℕ → ℂ) (ℓ : ℕ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (LSeries.logMul^[ℓ] f) s n = (Real.log n : ℂ) ^ ℓ * f n / (n : ℂ) ^ s := by
  have hlog : ∀ k : ℕ, (LSeries.logMul^[k] f) n = (Real.log n : ℂ) ^ k * f n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih, ← Complex.natCast_log, pow_succ']
      ring
  rw [LSeries.term_of_ne_zero hn, hlog]

/-- Partial-sum limit form on $\mathrm{Re}(s) > 0$ for $\chi \ne 1$: as $N \to \infty$,
$\sum_{n = 1}^N (\log n)^\ell \chi(n)\,n^{-s}$ converges to
$(-1)^\ell\,\mathrm{iteratedDeriv}\,\ell\,(\chi.\mathrm{LFunction})\,s$. -/
theorem tendsto_sum_Icc_logPow_mul_div_cpow_eq_iteratedDeriv_LFunction
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (ℓ : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ s)
      Filter.atTop (𝓝 ((-1) ^ ℓ * iteratedDeriv ℓ (χ.LFunction) s)) := by
  have hlim :
      Filter.Tendsto
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range (N + 1), LSeries.term (LSeries.logMul^[ℓ] (fun n ↦ (χ n : ℂ))) s n)
        Filter.atTop (𝓝 (LSeries.orderedSum (LSeries.logMul^[ℓ] (fun n ↦ (χ n : ℂ))) s)) :=
    (LSeriesConverges_logPowMul_of_re_pos hχ ℓ hs).tendsto_sum_term_orderedSum.comp
      (Filter.tendsto_add_atTop_nat 1)
  have hval :
      (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ (χ.LFunction) s =
        LSeries.orderedSum (LSeries.logMul^[ℓ] (fun n ↦ (χ n : ℂ))) s := by
    rw [iteratedDeriv_LFunction_eq_orderedSum hχ ℓ hs, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hval]
  refine hlim.congr fun N ↦ ?_
  rw [← LSeries.sum_Icc_one_term_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [LSeries_term_logPowMul_of_ne_zero _ ℓ s hn0]

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for imprimitive non-principal characters: lifting a primitive character
modulo $3$ to level $6$ yields an imprimitive non-principal character modulo $6$ satisfying both
the Pólya–Vinogradov bound and the ordered-sum representation of `LFunction` at $s = 1 / 2$. -/
theorem exists_imprimitive_modSix_witness :
    ∃ χ₆ : DirichletCharacter ℂ 6,
      ¬ χ₆.IsPrimitive ∧ χ₆ ≠ 1 ∧
        (∀ A B : ℤ, ‖∑ n ∈ Finset.Ioc A B, χ₆ n‖ ≤ 2 * Real.sqrt 6 * (1 + Real.log 6)) ∧
        χ₆.LFunction (1 / 2) = LSeries.orderedSum (fun n ↦ (χ₆ n : ℂ)) (1 / 2) := by
  obtain ⟨χ₃, hχ₃⟩ := exists_isPrimitive_mod_three
  let χ₆ : DirichletCharacter ℂ 6 := changeLevel (by decide : 3 ∣ 6) χ₃
  have hχ₃_ne : χ₃ ≠ 1 := by
    intro h1
    have hc : χ₃.conductor = 1 := eq_one_iff_conductor_eq_one.mp h1
    rw [(isPrimitive_def χ₃).mp hχ₃] at hc
    norm_num at hc
  have hχ₆_ne : χ₆ ≠ 1 := by
    simpa [χ₆, changeLevel_eq_one_iff (by decide : 3 ∣ 6)] using hχ₃_ne
  have hχ₆_imprim : ¬ χ₆.IsPrimitive := by
    rw [isPrimitive_def, conductor_changeLevel, (isPrimitive_def χ₃).mp hχ₃]
    decide
  refine ⟨χ₆, hχ₆_imprim, hχ₆_ne, fun A B ↦ norm_sum_Ioc_le_polyaVinogradov hχ₆_ne A B, ?_⟩
  exact LFunction_eq_orderedSum hχ₆_ne (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)

/-- Sharpness witness for the non-principal hypothesis: the principal character modulo $1$ does
not converge ordinarily at $s = 1$. -/
theorem not_LSeriesConverges_modOne_one :
    ¬ TauCeti.LSeriesConverges (fun n ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) 1 := by
  have h1 : (fun n : ℕ ↦ ((1 : DirichletCharacter ℂ 1) n : ℂ)) = 1 := modOne_eq_one
  rw [h1]
  exact TauCeti.not_LSeriesConverges_one_one

end DirichletCharacter
