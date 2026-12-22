module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.GroupTheory.Order.PrimeComplement
public import PaperLib.NumberTheory.Analytic.ChebyshevWindow

import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Tactic.NormNum.Prime

/-!
# The Prime Graph Complement of Alternating Groups

This module develops the structure theory of the prime graph complement
$\overline{\Gamma}(\mathfrak{A}_n)$ (`Monoid.primeGraphCompl (alternatingGroup (Fin n))`)
together with elementary abelian Sylow-subgroup obstructions in $\mathfrak{A}_n$:

1. **Prime spectrum and Vasil'ev–Vdovin criterion (`thm:fsg-alt-vasilev-vdovin`)**: exact prime
   spectra of $\mathrm{Sym}(\mathrm{Fin}\,n)$ and $\mathfrak{A}_n$ ($n \ge 4$, sharp at $n = 3$),
   the prime weight `alternatingGroup.primeWeight`, the unconditional product-order equivalence
   $p q \in \omega(\mathfrak{A}_n) \iff w(p) + w(q) \le n$, weighted threshold graph
   identification, pairwise adjacency characterization, and thresholdness.
2. **Upper prime clique, chromatic number, and $3$-colorability (`def:fsg-alt-upper-prime-clique`,
   `thm:fsg-alt-chromatic-number`)**: `Nat.nextPrime`, `alternatingGroup.thresholdPrime`,
   `alternatingGroup.upperPrimeClique`, exact clique and chromatic numbers for $n \ge 9$ (sharp at
   $n = 8$), dyadic half-window lower bound, (under standard Lean axioms) unbounded growth without
   the Prime Number
   Theorem, and the exact $3$-colorability boundary ($n = 17$ and $n \ge 19$ vs. $n = 18$).
3. **Small-degree prime graph complements (`prop:fsg-alt-small-degrees`)**: explicit spectra,
   adjacency formulas, triangle structure, and chromatic numbers for $\mathfrak{A}_{11}$,
   $\mathfrak{A}_{13}$, and $\mathfrak{A}_{17}$.
4. **Elementary abelian Sylow obstructions (`prop:fsg-alt-sylow-elem-abelian`)**: general Sylow
   embedding for finite $p$-groups and explicit embeddings of $(\mathbb{Z}/2\mathbb{Z})^3$
   ($n \ge 8$) and $(\mathbb{Z}/p\mathbb{Z})^2$ ($p$ odd prime, $n \ge 2 p$) into $\mathfrak{A}_n$
   and its Sylow subgroups.

## Main declarations

- `Equiv.Perm.mem_primeSpectrum_iff`, `alternatingGroup.mem_primeSpectrum_iff`,
  `alternatingGroup.primeSpectrum_eq_perm`, `alternatingGroup.two_notMem_primeSpectrum_three`
- `alternatingGroup.primeWeight`, `alternatingGroup.mul_mem_orderSpectrum_iff`,
  `alternatingGroup.primeGraphCompl_eq_weightedThresholdGraph`,
  `alternatingGroup.primeGraphCompl_adj_iff`, `alternatingGroup.isThresholdGraph_primeGraphCompl`
- `Nat.nextPrime`, `alternatingGroup.thresholdPrime`, `alternatingGroup.upperPrimeClique`,
  `alternatingGroup.five_le_thresholdPrime`, `alternatingGroup.four_add_thresholdPrime_le`,
  `alternatingGroup.cliqueNum_primeGraphCompl`, `alternatingGroup.chromaticNumber_primeGraphCompl`,
  `alternatingGroup.chromaticNumber_primeGraphCompl_eight`,
  `alternatingGroup.primesInIcc_half_subset_upperPrimeClique`,
  `alternatingGroup.exists_chromaticNumber_primeGraphCompl_ge`,
  `alternatingGroup.tendsto_cliqueNum_primeGraphCompl_atTop`,
  `alternatingGroup.not_colorable_three_primeGraphCompl`,
  `alternatingGroup.chromaticNumber_primeGraphCompl_eighteen`,
  `alternatingGroup.colorable_three_primeGraphCompl_eighteen`
- `alternatingGroup.mem_primeSpectrum_eleven_iff`,
  `alternatingGroup.primeGraphCompl_eleven_adj_iff`,
  `alternatingGroup.primeGraphCompl_eleven_triangle_eq`,
  `alternatingGroup.chromaticNumber_primeGraphCompl_eleven`,
  `alternatingGroup.colorable_three_primeGraphCompl_eleven`,
  `alternatingGroup.mem_primeSpectrum_thirteen_iff`,
  `alternatingGroup.primeGraphCompl_thirteen_adj_iff`,
  `alternatingGroup.primeGraphCompl_thirteen_indepSet`,
  `alternatingGroup.primeGraphCompl_thirteen_triangle_mem`,
  `alternatingGroup.chromaticNumber_primeGraphCompl_thirteen`,
  `alternatingGroup.colorable_three_primeGraphCompl_thirteen`,
  `alternatingGroup.primeGraphCompl_seventeen_clique_four`,
  `alternatingGroup.chromaticNumber_primeGraphCompl_seventeen`,
  `alternatingGroup.not_colorable_three_primeGraphCompl_seventeen`
- `Sylow.exists_injective_hom_of_isPGroup`,
  `alternatingGroup.exists_injective_hom_elemAbelian_two_three`,
  `alternatingGroup.exists_injective_hom_sylow_two_elemAbelian_three`,
  `alternatingGroup.exists_injective_hom_elemAbelian_odd`,
  `alternatingGroup.exists_injective_hom_sylow_odd_elemAbelian_two`
-/

@[expose] public section

/-! ### 1. Prime Spectrum and Vasil'ev–Vdovin Adjacency Criterion -/

namespace Equiv.Perm

/-- The prime spectrum of the symmetric group $\mathrm{Sym}(\mathrm{Fin}\,n)$ consists precisely of
the primes $p \le n$. -/
theorem mem_primeSpectrum_iff {n p : ℕ} :
    p ∈ Monoid.primeSpectrum (Equiv.Perm (Fin n)) ↔ p.Prime ∧ p ≤ n := by
  constructor
  · rintro ⟨⟨σ, _, hord⟩, hp⟩
    refine ⟨hp, ?_⟩
    have hne : σ.cycleType ≠ 0 := fun h0 ↦ hp.ne_one <|
      hord.symm.trans (by rw [← Equiv.Perm.lcm_cycleType, h0]; simp)
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hcp : c = p :=
      ((Nat.dvd_prime hp).mp (hord ▸ Equiv.Perm.dvd_of_mem_cycleType hc)).resolve_left (by omega)
    calc p = c := hcp.symm
      _ ≤ σ.cycleType.sum := Multiset.le_sum_of_mem hc
      _ ≤ Fintype.card (Fin n) := Equiv.Perm.sum_cycleType_le σ
      _ = n := Fintype.card_fin n
  · rintro ⟨hp, hpn⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ.cycleType = {p} :=
      (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
        ⟨by simpa using hpn, fun a ha ↦ Multiset.mem_singleton.mp ha ▸ hp.two_le⟩
    have hord : orderOf σ = p := by
      rw [← Equiv.Perm.lcm_cycleType, hσ, Multiset.lcm_singleton, normalize_eq]
    exact ⟨⟨σ, isOfFinOrder_of_finite σ, hord⟩, hp⟩

end Equiv.Perm

namespace alternatingGroup

private lemma mem_alternatingGroup_iff_even_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} :
    σ ∈ alternatingGroup α ↔ Even (σ.cycleType.sum + σ.cycleType.card) := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, ← Units.val_inj]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)]

/-- For every $n \ge 4$, the prime spectrum of $\mathfrak{A}_n$ consists precisely of the primes
$p \le n$. The threshold $n \ge 4$ is sharp since $2 \notin \pi(\mathfrak{A}_3)$. -/
theorem mem_primeSpectrum_iff {n p : ℕ} (hn : 4 ≤ n) :
    p ∈ Monoid.primeSpectrum (alternatingGroup (Fin n)) ↔ p.Prime ∧ p ≤ n := by
  constructor
  · intro hp
    exact Equiv.Perm.mem_primeSpectrum_iff.mp
      (Monoid.primeSpectrum_subset_of_injective (alternatingGroup (Fin n)).subtype
        (alternatingGroup (Fin n)).subtype_injective hp)
  · rintro ⟨hp, hpn⟩
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ.cycleType = 2 ::ₘ 2 ::ₘ 0 :=
        (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
          ⟨by simp only [Multiset.sum_cons, Multiset.sum_zero, Fintype.card_fin]; omega,
            fun a ha ↦ by
              simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
              rcases ha with rfl | rfl <;> omega⟩
      have hmem : σ ∈ alternatingGroup (Fin n) := by
        rw [mem_alternatingGroup_iff_even_cycleType, hσ]; decide
      have hord : orderOf (⟨σ, hmem⟩ : alternatingGroup (Fin n)) = 2 := by
        rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, hσ]; decide
      exact ⟨⟨⟨σ, hmem⟩, isOfFinOrder_of_finite _, hord⟩, hp⟩
    · obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ.cycleType = {p} :=
        (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
          ⟨by simpa using hpn, fun a ha ↦ Multiset.mem_singleton.mp ha ▸ hp.two_le⟩
      have hmem : σ ∈ alternatingGroup (Fin n) := by
        rw [mem_alternatingGroup_iff_even_cycleType, hσ]
        simpa using (hp.odd_of_ne_two hp2).add_odd odd_one
      have hord : orderOf (⟨σ, hmem⟩ : alternatingGroup (Fin n)) = p := by
        rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, hσ, Multiset.lcm_singleton,
          normalize_eq]
      exact ⟨⟨⟨σ, hmem⟩, isOfFinOrder_of_finite _, hord⟩, hp⟩

/-- For every $n \ge 4$, the alternating group $\mathfrak{A}_n$ and symmetric group
$\mathrm{Sym}(\mathrm{Fin}\,n)$ share the same prime spectrum. -/
theorem primeSpectrum_eq_perm {n : ℕ} (hn : 4 ≤ n) :
    Monoid.primeSpectrum (alternatingGroup (Fin n)) =
      Monoid.primeSpectrum (Equiv.Perm (Fin n)) := by
  ext p
  rw [mem_primeSpectrum_iff hn, Equiv.Perm.mem_primeSpectrum_iff]

/-- Sharpness witness for `alternatingGroup.mem_primeSpectrum_iff`: $2$ does not belong to
$\pi(\mathfrak{A}_3)$, because $|\mathfrak{A}_3| = 3$ is odd. -/
theorem two_notMem_primeSpectrum_three :
    2 ∉ Monoid.primeSpectrum (alternatingGroup (Fin 3)) := by
  intro h
  have hdvd : 2 ∣ Nat.card (alternatingGroup (Fin 3)) :=
    (Group.mem_primeSpectrum_iff_dvd_natCard.mp h).2
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard] at hdvd
  omega

/-- The Vasil'ev–Vdovin prime weight function for alternating groups: $w(2) = 4$ (reflecting that
an even involution requires at least two disjoint transpositions) and $w(p) = p$ for $p \neq 2$. -/
def primeWeight (p : ℕ) : ℕ :=
  if p = 2 then 4 else p

/-- Definitional expansion of `alternatingGroup.primeWeight`. -/
theorem primeWeight_def (p : ℕ) : primeWeight p = if p = 2 then 4 else p := rfl

/-- Evaluation of `alternatingGroup.primeWeight` at $p = 2$. -/
@[simp, grind =]
theorem primeWeight_two : primeWeight 2 = 4 := rfl

/-- Evaluation of `alternatingGroup.primeWeight` away from $2$. -/
@[simp, grind =]
theorem primeWeight_of_ne_two {p : ℕ} (hp : p ≠ 2) : primeWeight p = p := by
  simp [primeWeight, hp]

private lemma dvd_mul_primes_cases {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hc2 : 2 ≤ c)
    (hdvd : c ∣ p * q) : c = p ∨ c = q ∨ c = p * q := by
  by_cases hcp : p ∣ c
  · obtain ⟨k, rfl⟩ := hcp
    rcases (Nat.dvd_prime hq).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd) with rfl | rfl
    · exact Or.inl (mul_one p)
    · exact Or.inr (Or.inr rfl)
  · have hcq : c ∣ q := (hp.coprime_iff_not_dvd.mpr hcp).symm.dvd_of_dvd_mul_left hdvd
    exact Or.inr (Or.inl (((Nat.dvd_prime hq).mp hcq).resolve_left (by omega)))

private lemma multiset_eq_replicate_add_replicate {s : Multiset ℕ} {a b : ℕ} (hab : a ≠ b)
    (hs : ∀ x ∈ s, x = a ∨ x = b) :
    s = Multiset.replicate (s.count a) a + Multiset.replicate (s.count b) b := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hxa : x = a
  · subst hxa; simp [hab.symm]
  · by_cases hxb : x = b
    · subst hxb; simp [hab]
    · simp only [Ne.symm hxa, Ne.symm hxb, ↓reduceIte, add_zero]
      exact Multiset.count_eq_zero.mpr fun hmem ↦ (hs x hmem).elim hxa hxb

private lemma mul_mem_orderSpectrum_of_primeWeight_le {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hq2 : q ≠ 2) (hle : primeWeight p + primeWeight q ≤ n) :
    p * q ∈ Monoid.orderSpectrum (alternatingGroup (Fin n)) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [primeWeight_two, primeWeight_of_ne_two hq2] at hle
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ.cycleType = q ::ₘ 2 ::ₘ 2 ::ₘ 0 :=
      (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
        ⟨by simp only [Multiset.sum_cons, Multiset.sum_zero, Fintype.card_fin]; omega,
          fun a ha ↦ by
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · exact hq.two_le
            · omega
            · omega⟩
    have hmem : σ ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup_iff_even_cycleType, hσ]
      have heq : (q ::ₘ 2 ::ₘ 2 ::ₘ 0 : Multiset ℕ).sum +
          (q ::ₘ 2 ::ₘ 2 ::ₘ 0 : Multiset ℕ).card = q + 7 := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons, Multiset.card_zero]
        omega
      rw [heq]
      exact (hq.odd_of_ne_two hq2).add_odd (by decide : Odd 7)
    have hord : orderOf (⟨σ, hmem⟩ : alternatingGroup (Fin n)) = 2 * q := by
      rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, hσ]
      simp only [Multiset.lcm_cons, Multiset.lcm_zero, lcm_eq_nat_lcm,
        Nat.lcm_one_right, Nat.lcm_self]
      rw [Nat.lcm_comm, ((Nat.coprime_primes Nat.prime_two hq).mpr hpq).lcm_eq_mul]
    exact ⟨⟨σ, hmem⟩, isOfFinOrder_of_finite _, hord⟩
  · rw [primeWeight_of_ne_two hp2, primeWeight_of_ne_two hq2] at hle
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ.cycleType = p ::ₘ q ::ₘ 0 :=
      (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
        ⟨by simp only [Multiset.sum_cons, Multiset.sum_zero, Fintype.card_fin]; omega,
          fun a ha ↦ by
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
            rcases ha with rfl | rfl
            · exact hp.two_le
            · exact hq.two_le⟩
    have hmem : σ ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup_iff_even_cycleType, hσ]
      have heq : (p ::ₘ q ::ₘ 0 : Multiset ℕ).sum + (p ::ₘ q ::ₘ 0 : Multiset ℕ).card =
          (p + q) + 2 := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons, Multiset.card_zero]
        omega
      rw [heq]
      exact ((hp.odd_of_ne_two hp2).add_odd (hq.odd_of_ne_two hq2)).add even_two
    have hord : orderOf (⟨σ, hmem⟩ : alternatingGroup (Fin n)) = p * q := by
      rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, hσ]
      simp only [Multiset.lcm_cons, Multiset.lcm_zero, lcm_eq_nat_lcm, Nat.lcm_one_right]
      exact ((Nat.coprime_primes hp hq).mpr hpq).lcm_eq_mul
    exact ⟨⟨σ, hmem⟩, isOfFinOrder_of_finite _, hord⟩

private lemma primeWeight_add_le_of_mul_mem {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : p ≠ 2)
    (hmem : p * q ∈ Monoid.orderSpectrum (alternatingGroup (Fin n))) :
    primeWeight p + primeWeight q ≤ n := by
  obtain ⟨⟨σ, hσ⟩, _, hord⟩ := hmem
  rw [← Subgroup.orderOf_coe] at hord
  have hsum_le : σ.cycleType.sum ≤ n := by
    simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le σ
  have heven : Even (σ.cycleType.sum + σ.cycleType.card) :=
    mem_alternatingGroup_iff_even_cycleType.mp hσ
  have hcases : ∀ c ∈ σ.cycleType, c = p ∨ c = q ∨ c = p * q := fun c hc ↦
    dvd_mul_primes_cases hp hq (Equiv.Perm.two_le_of_mem_cycleType hc)
      (hord ▸ Equiv.Perm.dvd_of_mem_cycleType hc)
  by_cases hmul : p * q ∈ σ.cycleType
  · have hmul_le : p * q ≤ n := (Multiset.le_sum_of_mem hmul).trans hsum_le
    by_cases hq2 : q = 2
    · subst hq2
      rw [primeWeight_of_ne_two hp2, primeWeight_two]
      by_cases hp5 : 5 ≤ p
      · omega
      · have hp4 : p ≠ 4 := fun h4 ↦ (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hp)
        have hp3 : p = 3 := by have := hp.two_le; omega
        subst hp3
        have hne_single : σ.cycleType.erase 6 ≠ 0 := by
          intro hzero
          have hct : σ.cycleType = {6} := by rw [← Multiset.cons_erase hmul, hzero]; rfl
          rw [hct] at heven
          exact (by decide : ¬ Even (({6} : Multiset ℕ).sum + ({6} : Multiset ℕ).card)) heven
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne_single
        have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_of_mem_erase hc)
        have hsum_eq : σ.cycleType.sum = 6 + (σ.cycleType.erase 6).sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase hmul]
        have hc_le : c ≤ (σ.cycleType.erase 6).sum := Multiset.le_sum_of_mem hc
        omega
    · rw [primeWeight_of_ne_two hp2, primeWeight_of_ne_two hq2]
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      nlinarith
  · have htwo : ∀ c ∈ σ.cycleType, c = p ∨ c = q := fun c hc ↦
      (hcases c hc).elim Or.inl fun h ↦ h.elim Or.inr fun heq ↦ absurd (heq ▸ hc) hmul
    have hp_mem : p ∈ σ.cycleType := by
      by_contra hpnot
      have hdvd : σ.cycleType.lcm ∣ q := Multiset.lcm_dvd.mpr fun c hc ↦
        (htwo c hc).elim (fun h ↦ absurd (h ▸ hc) hpnot) (fun h ↦ h ▸ dvd_refl q)
      rw [Equiv.Perm.lcm_cycleType, hord] at hdvd
      exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_right hq.pos).mp (by simpa [one_mul] using hdvd))
    have hq_mem : q ∈ σ.cycleType := by
      by_contra hqnot
      have hdvd : σ.cycleType.lcm ∣ p := Multiset.lcm_dvd.mpr fun c hc ↦
        (htwo c hc).elim (fun h ↦ h ▸ dvd_refl p) (fun h ↦ absurd (h ▸ hc) hqnot)
      rw [Equiv.Perm.lcm_cycleType, hord] at hdvd
      exact hq.not_dvd_one ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_one] using hdvd))
    by_cases hq2 : q = 2
    · subst hq2
      rw [primeWeight_of_ne_two hp2, primeWeight_two]
      set a := σ.cycleType.count p
      set b := σ.cycleType.count 2
      have hct : σ.cycleType = Multiset.replicate a p + Multiset.replicate b 2 :=
        multiset_eq_replicate_add_replicate hpq htwo
      have ha1 : 1 ≤ a := Multiset.count_pos.mpr hp_mem
      have hb1 : 1 ≤ b := Multiset.count_pos.mpr hq_mem
      have hsum_eq : σ.cycleType.sum = a * p + b * 2 := by
        rw [hct, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
          smul_eq_mul, smul_eq_mul]
      have hcard_eq : σ.cycleType.card = a + b := by
        rw [hct, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
      rw [hsum_eq, hcard_eq] at heven
      have hb_even : Even b := by
        rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩
        have heq : a * (2 * k + 1) + b * 2 + (a + b) = 2 * (a * (k + 1) + b) + b := by ring
        rw [heq] at heven
        exact (Nat.even_add.mp heven).mp (even_two_mul _)
      have hb2 : 2 ≤ b := by rcases hb_even with ⟨m, hm⟩; omega
      have hap : p ≤ a * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    · rw [primeWeight_of_ne_two hp2, primeWeight_of_ne_two hq2]
      have hq_erase : q ∈ σ.cycleType.erase p := (Multiset.mem_erase_of_ne hpq.symm).mpr hq_mem
      have hsum_eq : σ.cycleType.sum = p + (σ.cycleType.erase p).sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hp_mem]
      have hq_le : q ≤ (σ.cycleType.erase p).sum := Multiset.le_sum_of_mem hq_erase
      omega

/-- **Vasil'ev–Vdovin product-order criterion for alternating groups**: for any $n \in \mathbb{N}$
and any two distinct primes $p \neq q$, the product $p q$ belongs to $\omega(\mathfrak{A}_n)$ if
and only if `primeWeight p + primeWeight q ≤ n`. -/
theorem mul_mem_orderSpectrum_iff {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p * q ∈ Monoid.orderSpectrum (alternatingGroup (Fin n)) ↔
      primeWeight p + primeWeight q ≤ n := by
  constructor
  · intro hmem
    by_cases hp2 : p = 2
    · have hq2 : q ≠ 2 := fun h ↦ hpq (hp2.trans h.symm)
      rw [add_comm]
      exact primeWeight_add_le_of_mul_mem hq hp hpq.symm hq2 (mul_comm p q ▸ hmem)
    · exact primeWeight_add_le_of_mul_mem hp hq hpq hp2 hmem
  · intro hle
    by_cases hq2 : q = 2
    · have hp2 : p ≠ 2 := fun h ↦ hpq (h.trans hq2.symm)
      rw [mul_comm]
      exact mul_mem_orderSpectrum_of_primeWeight_le hq hp hpq.symm hp2
        (add_comm (primeWeight p) (primeWeight q) ▸ hle)
    · exact mul_mem_orderSpectrum_of_primeWeight_le hp hq hpq hq2 hle

/-- The prime graph complement $\overline{\Gamma}(\mathfrak{A}_n)$ coincides identically with the
weighted threshold graph on $\pi(\mathfrak{A}_n)$ with vertex weights `primeWeight` and threshold
$n$. -/
theorem primeGraphCompl_eq_weightedThresholdGraph (n : ℕ) :
    Monoid.primeGraphCompl (alternatingGroup (Fin n)) =
      SimpleGraph.weightedThresholdGraph
        (fun v : Monoid.primeSpectrum (alternatingGroup (Fin n)) ↦ primeWeight v.val) n := by
  ext u v
  rw [Monoid.primeGraphCompl_adj_iff, SimpleGraph.weightedThresholdGraph_adj,
    ← Subtype.coe_ne_coe]
  constructor
  · rintro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    rw [mul_mem_orderSpectrum_iff u.property.2 v.property.2 hne] at hnot
    exact not_le.mp hnot
  · rintro ⟨hne, hlt⟩
    refine ⟨hne, ?_⟩
    rw [mul_mem_orderSpectrum_iff u.property.2 v.property.2 hne]
    exact not_le.mpr hlt

/-- Explicit Vasil'ev–Vdovin adjacency characterization in $\overline{\Gamma}(\mathfrak{A}_n)$:
for vertices $u, v \in \pi(\mathfrak{A}_n)$ with $u > v$, they are adjacent if and only if either
both are odd with $u + v > n$, or $v = 2$ and $u + 4 > n$. -/
theorem primeGraphCompl_adj_iff {n : ℕ}
    {u v : Monoid.primeSpectrum (alternatingGroup (Fin n))} (huv : (u : ℕ) > (v : ℕ)) :
    (Monoid.primeGraphCompl (alternatingGroup (Fin n))).Adj u v ↔
      (Odd (u : ℕ) ∧ Odd (v : ℕ) ∧ n < (u : ℕ) + (v : ℕ)) ∨
        ((v : ℕ) = 2 ∧ n < (u : ℕ) + 4) := by
  rw [primeGraphCompl_eq_weightedThresholdGraph, SimpleGraph.weightedThresholdGraph_adj]
  have hu2 : (u : ℕ) ≠ 2 := by have := v.property.2.two_le; omega
  have hu_odd : Odd (u : ℕ) := u.property.2.odd_of_ne_two hu2
  have hne : u ≠ v := fun h ↦ by simp [h] at huv
  rw [primeWeight_of_ne_two hu2]
  by_cases hv2 : (v : ℕ) = 2
  · simp [hne, hv2, Nat.not_odd_iff_even]
  · simp [hne, hv2, hu_odd, v.property.2.odd_of_ne_two hv2]

/-- For every $n \in \mathbb{N}$, the prime graph complement $\overline{\Gamma}(\mathfrak{A}_n)$ is
a threshold graph (and hence chordal and Berge-perfect). -/
theorem isThresholdGraph_primeGraphCompl (n : ℕ) :
    (Monoid.primeGraphCompl (alternatingGroup (Fin n))).IsThresholdGraph := by
  rw [primeGraphCompl_eq_weightedThresholdGraph]
  exact SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat _ n

end alternatingGroup

/-! ### 2. Next Prime, Upper Prime Clique, Chromatic Number, and Growth -/

namespace Nat

/-- The least prime strictly greater than `p`. -/
def nextPrime (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

/-- Definitional expansion of `Nat.nextPrime`. -/
theorem nextPrime_def (p : ℕ) :
    nextPrime p = Nat.find (Nat.exists_infinite_primes (p + 1)) := rfl

/-- `Nat.nextPrime p` is strictly greater than `p`. -/
theorem lt_nextPrime (p : ℕ) : p < nextPrime p :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1

/-- `Nat.nextPrime p` is always prime. -/
theorem prime_nextPrime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

/-- `Nat.nextPrime p` is the least prime strictly greater than `p`. -/
theorem nextPrime_le {p q : ℕ} (hpq : p < q) (hq : q.Prime) : nextPrime p ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpq, hq⟩

/-- `Nat.nextPrime` is monotone. -/
theorem nextPrime_mono : Monotone nextPrime := fun _ _ hab ↦
  nextPrime_le (lt_of_le_of_lt hab (lt_nextPrime _)) (prime_nextPrime _)

private lemma nextPrime_eq_of_forall {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (hmin : ∀ r, p < r → r < q → ¬ r.Prime) : nextPrime p = q :=
  le_antisymm (nextPrime_le hpq hq) <| by
    by_contra hlt
    exact hmin (nextPrime p) (lt_nextPrime p) (not_le.mp hlt) (prime_nextPrime p)

private lemma nextPrime_two : nextPrime 2 = 3 :=
  nextPrime_eq_of_forall (by decide) (by norm_num) fun _ h1 h2 ↦ by omega

private lemma nextPrime_three : nextPrime 3 = 5 :=
  nextPrime_eq_of_forall (by decide) (by norm_num) fun r h1 h2 ↦ by
    have : r = 4 := by omega
    subst this; norm_num

private lemma nextPrime_five : nextPrime 5 = 7 :=
  nextPrime_eq_of_forall (by decide) (by norm_num) fun r h1 h2 ↦ by
    have : r = 6 := by omega
    subst this; norm_num

private lemma nextPrime_seven : nextPrime 7 = 11 :=
  nextPrime_eq_of_forall (by decide) (by norm_num) fun r h1 h2 ↦ by
    interval_cases r <;> norm_num

private lemma nextPrime_eleven : nextPrime 11 = 13 :=
  nextPrime_eq_of_forall (by decide) (by norm_num) fun r h1 h2 ↦ by
    have : r = 12 := by omega
    subst this; norm_num

private lemma nextPrime_thirteen : nextPrime 13 = 17 :=
  nextPrime_eq_of_forall (by decide) (by norm_num) fun r h1 h2 ↦ by
    interval_cases r <;> norm_num

end Nat

namespace alternatingGroup

/-- Existence of a prime $p$ with $n < p + p^+$, justifying `alternatingGroup.thresholdPrime`. -/
theorem exists_prime_lt_add_nextPrime (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p + Nat.nextPrime p := by
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp, by have := Nat.lt_nextPrime p; omega⟩

/-- The smallest prime $p$ such that $p + p^+ > n$, where $p^+ = \mathrm{nextPrime}(p)$ is the
immediately succeeding prime. -/
def thresholdPrime (n : ℕ) : ℕ :=
  Nat.find (exists_prime_lt_add_nextPrime n)

/-- Definitional expansion of `alternatingGroup.thresholdPrime`. -/
theorem thresholdPrime_def (n : ℕ) :
    thresholdPrime n = Nat.find (exists_prime_lt_add_nextPrime n) := rfl

/-- `alternatingGroup.thresholdPrime n` is prime. -/
theorem prime_thresholdPrime (n : ℕ) : (thresholdPrime n).Prime :=
  (Nat.find_spec (exists_prime_lt_add_nextPrime n)).1

/-- `alternatingGroup.thresholdPrime n` satisfies $n < p + p^+$. -/
theorem lt_thresholdPrime_add_nextPrime (n : ℕ) :
    n < thresholdPrime n + Nat.nextPrime (thresholdPrime n) :=
  (Nat.find_spec (exists_prime_lt_add_nextPrime n)).2

/-- Minimality of `alternatingGroup.thresholdPrime n`. -/
theorem thresholdPrime_le_of_prime {n p : ℕ} (hp : p.Prime) (hlt : n < p + Nat.nextPrime p) :
    thresholdPrime n ≤ p :=
  Nat.find_min' (exists_prime_lt_add_nextPrime n) ⟨hp, hlt⟩

/-- For every $n \ge 2$, `alternatingGroup.thresholdPrime n ≤ n`. -/
theorem thresholdPrime_le {n : ℕ} (hn : 2 ≤ n) : thresholdPrime n ≤ n := by
  have hne : (Nat.primesInIcc 2 n).Nonempty :=
    ⟨2, Nat.mem_primesInIcc.mpr ⟨le_rfl, hn, Nat.prime_two⟩⟩
  set q := (Nat.primesInIcc 2 n).max' hne
  have hq_mem : q ∈ Nat.primesInIcc 2 n := Finset.max'_mem _ hne
  obtain ⟨_, hqn, hqp⟩ := Nat.mem_primesInIcc.mp hq_mem
  have hnext_gt : n < Nat.nextPrime q := by
    by_contra hle
    have hmem : Nat.nextPrime q ∈ Nat.primesInIcc 2 n :=
      Nat.mem_primesInIcc.mpr
        ⟨(Nat.prime_nextPrime q).two_le, not_lt.mp hle, Nat.prime_nextPrime q⟩
    exact (Nat.lt_nextPrime q).not_ge (Finset.le_max' _ _ hmem)
  exact (thresholdPrime_le_of_prime hqp (by omega)).trans hqn

/-- For every $n \ge 9$, `alternatingGroup.thresholdPrime n ≥ 5`. -/
theorem five_le_thresholdPrime {n : ℕ} (hn : 9 ≤ n) : 5 ≤ thresholdPrime n := by
  have hp := prime_thresholdPrime n
  have hlt := lt_thresholdPrime_add_nextPrime n
  have hne2 : thresholdPrime n ≠ 2 := fun h2 ↦ by rw [h2, Nat.nextPrime_two] at hlt; omega
  have hne3 : thresholdPrime n ≠ 3 := fun h3 ↦ by rw [h3, Nat.nextPrime_three] at hlt; omega
  have hne4 : thresholdPrime n ≠ 4 := fun h4 ↦ (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hp)
  have := hp.two_le
  omega

private lemma prev_prime_add_thresholdPrime_le {n : ℕ} (hn : 9 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ q < thresholdPrime n ∧
      (∀ r : ℕ, r.Prime → r < thresholdPrime n → r ≤ q) ∧
      q + thresholdPrime n ≤ n := by
  have h5 : 5 ≤ thresholdPrime n := five_le_thresholdPrime hn
  have hne : (Nat.primesInIcc 2 (thresholdPrime n - 1)).Nonempty :=
    ⟨3, Nat.mem_primesInIcc.mpr ⟨by omega, by omega, Nat.prime_three⟩⟩
  let q := (Nat.primesInIcc 2 (thresholdPrime n - 1)).max' hne
  obtain ⟨_, hq_le, hqp⟩ := Nat.mem_primesInIcc.mp (Finset.max'_mem _ hne)
  have hq_lt : q < thresholdPrime n := by omega
  have hmax : ∀ r : ℕ, r.Prime → r < thresholdPrime n → r ≤ q := fun r hr hlt ↦
    Finset.le_max' _ _ (Nat.mem_primesInIcc.mpr ⟨hr.two_le, by omega, hr⟩)
  have hnext : Nat.nextPrime q = thresholdPrime n :=
    le_antisymm (Nat.nextPrime_le hq_lt (prime_thresholdPrime n)) <| by
      by_contra hlt
      exact (Nat.lt_nextPrime q).not_ge (hmax _ (Nat.prime_nextPrime q) (not_le.mp hlt))
  have hsum : q + thresholdPrime n ≤ n := by
    by_contra hgt
    have := thresholdPrime_le_of_prime hqp (hnext.symm ▸ not_le.mp hgt)
    omega
  exact ⟨q, hqp, hq_lt, hmax, hsum⟩

/-- For every $n \ge 9$, the threshold prime satisfies $4 + p_{\mathrm{thr}}(n) \le n$, ensuring
that vertex $2$ (of weight $4$) is non-adjacent to $p_{\mathrm{thr}}(n)$ in
$\overline{\Gamma}(\mathfrak{A}_n)$. -/
theorem four_add_thresholdPrime_le {n : ℕ} (hn : 9 ≤ n) : 4 + thresholdPrime n ≤ n := by
  obtain ⟨q, _, _, hmax, hsum⟩ := prev_prime_add_thresholdPrime_le hn
  have h5 := five_le_thresholdPrime hn
  have h3_le : 3 ≤ q := hmax 3 Nat.prime_three (by omega)
  by_cases hq3 : q = 3
  · subst hq3
    have htp : thresholdPrime n = 5 := by
      by_contra hne5
      have := hmax 5 Nat.prime_five (by omega)
      omega
    rw [htp]; omega
  · omega

/-- The upper prime clique $P_>(n)$ of $\overline{\Gamma}(\mathfrak{A}_n)$, consisting of all primes
$p$ with `thresholdPrime n ≤ p ≤ n`. -/
def upperPrimeClique (n : ℕ) : Finset ℕ :=
  Nat.primesInIcc (thresholdPrime n) n

/-- Definitional expansion of `alternatingGroup.upperPrimeClique`. -/
theorem upperPrimeClique_def (n : ℕ) :
    upperPrimeClique n = Nat.primesInIcc (thresholdPrime n) n := rfl

/-- Membership characterization for `alternatingGroup.upperPrimeClique`. -/
@[simp, grind =]
theorem mem_upperPrimeClique_iff {n p : ℕ} :
    p ∈ upperPrimeClique n ↔ thresholdPrime n ≤ p ∧ p ≤ n ∧ p.Prime :=
  Nat.mem_primesInIcc

/-- Every prime in the dyadic half-window $[n / 2 + 1, n]$ lies in `upperPrimeClique n`. -/
theorem primesInIcc_half_subset_upperPrimeClique (n : ℕ) :
    Nat.primesInIcc (n / 2 + 1) n ⊆ upperPrimeClique n := by
  intro p hp
  obtain ⟨hlo, hhi, hpr⟩ := Nat.mem_primesInIcc.mp hp
  have hgt : n < p + Nat.nextPrime p := by have := Nat.lt_nextPrime p; omega
  exact mem_upperPrimeClique_iff.mpr ⟨thresholdPrime_le_of_prime hpr hgt, hhi, hpr⟩

private lemma finite_primeSpectrum (n : ℕ) :
    Finite (Monoid.primeSpectrum (alternatingGroup (Fin n))) := by
  have hsub : Monoid.primeSpectrum (alternatingGroup (Fin n)) ⊆ Set.Iic n := fun p hp ↦
    (Equiv.Perm.mem_primeSpectrum_iff.mp
      (Monoid.primeSpectrum_subset_of_injective (alternatingGroup (Fin n)).subtype
        (alternatingGroup (Fin n)).subtype_injective hp)).2
  exact ((Set.finite_Iic n).subset hsub).to_subtype

private lemma threshold_clique_data {n : ℕ} (hn : 9 ≤ n) :
    ∃ (S : Finset (Monoid.primeSpectrum (alternatingGroup (Fin n))))
      (s₀ : Monoid.primeSpectrum (alternatingGroup (Fin n))),
      S.card = (upperPrimeClique n).card ∧
      s₀ ∈ S ∧
      (SimpleGraph.weightedThresholdGraph
        (fun v : Monoid.primeSpectrum (alternatingGroup (Fin n)) ↦ primeWeight v.val) n).IsClique
        (S : Set _) ∧
      (∀ u ∉ S, primeWeight u.val ≤ primeWeight s₀.val) ∧
      (∀ u ∉ S, primeWeight u.val + primeWeight s₀.val ≤ n) := by
  have h4 : 4 ≤ n := by omega
  have h5 : 5 ≤ thresholdPrime n := five_le_thresholdPrime hn
  have hle_n : thresholdPrime n ≤ n := thresholdPrime_le (by omega)
  have h4add : 4 + thresholdPrime n ≤ n := four_add_thresholdPrime_le hn
  obtain ⟨q, _, _, hq_max, hq_sum⟩ := prev_prime_add_thresholdPrime_le hn
  let f : {p // p ∈ upperPrimeClique n} ↪ Monoid.primeSpectrum (alternatingGroup (Fin n)) :=
    ⟨fun p ↦ ⟨p.val, (mem_primeSpectrum_iff h4).mpr
        ⟨(mem_upperPrimeClique_iff.mp p.property).2.2,
            (mem_upperPrimeClique_iff.mp p.property).2.1⟩⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let S : Finset (Monoid.primeSpectrum (alternatingGroup (Fin n))) :=
    (upperPrimeClique n).attach.map f
  let s₀ : Monoid.primeSpectrum (alternatingGroup (Fin n)) :=
    ⟨thresholdPrime n, (mem_primeSpectrum_iff h4).mpr ⟨prime_thresholdPrime n, hle_n⟩⟩
  have hmemS : ∀ u : Monoid.primeSpectrum (alternatingGroup (Fin n)),
      u ∈ S ↔ thresholdPrime n ≤ u.val := by
    intro u
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, f, Subtype.ext_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (mem_upperPrimeClique_iff.mp hp).1
    · intro hu
      have hu' := (mem_primeSpectrum_iff h4).mp u.property
      exact ⟨u.val, mem_upperPrimeClique_iff.mpr ⟨hu, hu'.2, hu'.1⟩, rfl⟩
  refine ⟨S, s₀, by simp [S], (hmemS s₀).mpr le_rfl, ?_, ?_, ?_⟩
  · intro u hu v hv hne
    rw [Finset.mem_coe, hmemS] at hu hv
    rw [SimpleGraph.weightedThresholdGraph_adj]
    refine ⟨hne, ?_⟩
    rw [primeWeight_of_ne_two (by omega), primeWeight_of_ne_two (by omega)]
    have hlt_tp := lt_thresholdPrime_add_nextPrime n
    rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hlt | hgt
    · have := (Nat.nextPrime_mono hu).trans (Nat.nextPrime_le hlt v.property.2); omega
    · have := (Nat.nextPrime_mono hv).trans (Nat.nextPrime_le hgt u.property.2); omega
  · intro u hu
    have hlt : u.val < thresholdPrime n := not_le.mp (mt (hmemS u).mpr hu)
    have hs₀_w : primeWeight s₀.val = thresholdPrime n :=
      primeWeight_of_ne_two (by dsimp [s₀]; omega)
    rw [hs₀_w]
    by_cases hu2 : u.val = 2
    · rw [hu2, primeWeight_two]; omega
    · rw [primeWeight_of_ne_two hu2]; omega
  · intro u hu
    have hlt : u.val < thresholdPrime n := not_le.mp (mt (hmemS u).mpr hu)
    have hs₀_w : primeWeight s₀.val = thresholdPrime n :=
      primeWeight_of_ne_two (by dsimp [s₀]; omega)
    rw [hs₀_w]
    by_cases hu2 : u.val = 2
    · rw [hu2, primeWeight_two]; exact h4add
    · rw [primeWeight_of_ne_two hu2]
      have huq : u.val ≤ q := hq_max u.val u.property.2 hlt
      omega

/-- Exact clique number of $\overline{\Gamma}(\mathfrak{A}_n)$ for all $n \ge 9$:
$\omega(\overline{\Gamma}(\mathfrak{A}_n)) = |P_>(n)|$. -/
theorem cliqueNum_primeGraphCompl {n : ℕ} (hn : 9 ≤ n) :
    (Monoid.primeGraphCompl (alternatingGroup (Fin n))).cliqueNum =
      (upperPrimeClique n).card := by
  have : Finite (Monoid.primeSpectrum (alternatingGroup (Fin n))) := finite_primeSpectrum n
  obtain ⟨S, s₀, hcard, hs₀, hclique, hle, hsum⟩ := threshold_clique_data hn
  rw [primeGraphCompl_eq_weightedThresholdGraph,
    SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card_of_le hs₀ hclique hle hsum, hcard]

/-- Exact chromatic number of $\overline{\Gamma}(\mathfrak{A}_n)$ for all $n \ge 9$:
$\chi(\overline{\Gamma}(\mathfrak{A}_n)) = |P_>(n)|$. The threshold $n \ge 9$ is sharp since
$\chi(\overline{\Gamma}(\mathfrak{A}_8)) = 3 \neq 2 = |P_>(8)|$. -/
theorem chromaticNumber_primeGraphCompl {n : ℕ} (hn : 9 ≤ n) :
    (Monoid.primeGraphCompl (alternatingGroup (Fin n))).chromaticNumber =
      (upperPrimeClique n).card := by
  have : Finite (Monoid.primeSpectrum (alternatingGroup (Fin n))) := finite_primeSpectrum n
  obtain ⟨S, s₀, hcard, hs₀, hclique, hle, hsum⟩ := threshold_clique_data hn
  rw [primeGraphCompl_eq_weightedThresholdGraph,
    SimpleGraph.weightedThresholdGraph.chromaticNumber_eq_card_of_le hs₀ hclique hle hsum, hcard]

/-- Sharpness witness for `alternatingGroup.chromaticNumber_primeGraphCompl`: at $n = 8$, the
primes $\{2, 5, 7\}$ form a $3$-clique in $\overline{\Gamma}(\mathfrak{A}_8)$ while
$|P_>(8)| = |\{5, 7\}| = 2$, so $\chi(\overline{\Gamma}(\mathfrak{A}_8)) = 3$. -/
theorem chromaticNumber_primeGraphCompl_eight :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 8))).chromaticNumber = 3 := by
  have : Finite (Monoid.primeSpectrum (alternatingGroup (Fin 8))) := finite_primeSpectrum 8
  let u2 : Monoid.primeSpectrum (alternatingGroup (Fin 8)) :=
    ⟨2, (mem_primeSpectrum_iff (by decide)).mpr ⟨by norm_num, by decide⟩⟩
  let u5 : Monoid.primeSpectrum (alternatingGroup (Fin 8)) :=
    ⟨5, (mem_primeSpectrum_iff (by decide)).mpr ⟨by norm_num, by decide⟩⟩
  let u7 : Monoid.primeSpectrum (alternatingGroup (Fin 8)) :=
    ⟨7, (mem_primeSpectrum_iff (by decide)).mpr ⟨by norm_num, by decide⟩⟩
  let S : Finset (Monoid.primeSpectrum (alternatingGroup (Fin 8))) := {u2, u5, u7}
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [u2, u5, u7, Subtype.ext_iff]
  have hS : (SimpleGraph.weightedThresholdGraph
      (fun v : Monoid.primeSpectrum (alternatingGroup (Fin 8)) ↦ primeWeight v.val) 8).IsClique
      (S : Set _) := by
    intro a ha b hb hne
    rw [SimpleGraph.weightedThresholdGraph_adj]
    refine ⟨hne, ?_⟩
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  have hnotS : ∀ u : Monoid.primeSpectrum (alternatingGroup (Fin 8)), u ∉ S → u.val = 3 := by
    intro u hu
    obtain ⟨hp, hle⟩ := (mem_primeSpectrum_iff (by decide)).mp u.property
    have h2 : u.val ≠ 2 := fun h ↦ hu (by have : u = u2 := Subtype.ext h; simp [S, this])
    have h5 : u.val ≠ 5 := fun h ↦ hu (by have : u = u5 := Subtype.ext h; simp [S, this])
    have h7 : u.val ≠ 7 := fun h ↦ hu (by have : u = u7 := Subtype.ext h; simp [S, this])
    have hge := hp.two_le
    interval_cases h : u.val <;>
      first | rfl | omega | (exfalso; norm_num at hp)
  rw [primeGraphCompl_eq_weightedThresholdGraph,
    SimpleGraph.weightedThresholdGraph.chromaticNumber_eq_card_of_le (s₀ := u2)
      (by simp [S]) hS (fun u hu ↦ by rw [hnotS u hu]; decide)
      (fun u hu ↦ by rw [hnotS u hu]; decide), hcard]
  rfl

/-- Unbounded growth of $\chi(\overline{\Gamma}(\mathfrak{A}_n))$ (standard Lean axioms,
without the Prime
Number Theorem): for every $k \in \mathbb{N}$ there exists $n \ge 9$ such that
$k \le \chi(\overline{\Gamma}(\mathfrak{A}_n))$. -/
theorem exists_chromaticNumber_primeGraphCompl_ge (k : ℕ) :
    ∃ n : ℕ, 9 ≤ n ∧
      (k : ℕ∞) ≤ (Monoid.primeGraphCompl (alternatingGroup (Fin n))).chromaticNumber := by
  obtain ⟨N, hN⟩ := Nat.exists_card_primesInIcc_half_ge k
  refine ⟨max N 9, le_max_right N 9, ?_⟩
  rw [chromaticNumber_primeGraphCompl (le_max_right N 9)]
  exact Nat.cast_le.mpr
    ((hN (max N 9) (le_max_left N 9)).trans
      (Finset.card_le_card (primesInIcc_half_subset_upperPrimeClique (max N 9))))

/-- The clique number (and hence chromatic number) of $\overline{\Gamma}(\mathfrak{A}_n)$ tends to
infinity as $n \to \infty$, proved unconditionally under standard Lean axioms without the Prime
Number
Theorem. -/
theorem tendsto_cliqueNum_primeGraphCompl_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ (Monoid.primeGraphCompl (alternatingGroup (Fin n))).cliqueNum)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  obtain ⟨N, hN⟩ := Nat.exists_card_primesInIcc_half_ge k
  refine ⟨max N 9, fun n hn ↦ ?_⟩
  rw [cliqueNum_primeGraphCompl (le_trans (le_max_right N 9) hn)]
  exact (hN n (le_trans (le_max_left N 9) hn)).trans
    (Finset.card_le_card (primesInIcc_half_subset_upperPrimeClique n))

/-! ### 3. Exact $3$-Colorability Boundary and Small-Degree Prime Graph Complements -/

private lemma thresholdPrime_eq_of_bounds {n p : ℕ} (hp : p.Prime)
    (hlt : n < p + Nat.nextPrime p)
    (hbelow : ∀ r < p, r.Prime → r + Nat.nextPrime r ≤ n) :
    thresholdPrime n = p :=
  le_antisymm (thresholdPrime_le_of_prime hp hlt) <| by
    by_contra hlt'
    have := hbelow (thresholdPrime n) (not_le.mp hlt') (prime_thresholdPrime n)
    have := lt_thresholdPrime_add_nextPrime n
    omega

private lemma prime_add_nextPrime_le_eleven {r : ℕ} (hr : r < 5) (hpr : r.Prime) :
    r + Nat.nextPrime r ≤ 11 := by
  have := hpr.two_le
  interval_cases r
  · rw [Nat.nextPrime_two]; omega
  · rw [Nat.nextPrime_three]; omega
  · exfalso; norm_num at hpr

private lemma prime_add_nextPrime_le_thirteen {r : ℕ} (hr : r < 7) (hpr : r.Prime) :
    r + Nat.nextPrime r ≤ 13 := by
  by_cases h5 : r < 5
  · exact (prime_add_nextPrime_le_eleven h5 hpr).trans (by decide)
  · interval_cases r
    · rw [Nat.nextPrime_five]; omega
    · exfalso; norm_num at hpr

private lemma thresholdPrime_eleven : thresholdPrime 11 = 5 :=
  thresholdPrime_eq_of_bounds (by norm_num) (by rw [Nat.nextPrime_five]; omega)
    fun _ hr hpr ↦ prime_add_nextPrime_le_eleven hr hpr

private lemma thresholdPrime_thirteen : thresholdPrime 13 = 7 :=
  thresholdPrime_eq_of_bounds (by norm_num) (by rw [Nat.nextPrime_seven]; omega)
    fun _ hr hpr ↦ prime_add_nextPrime_le_thirteen hr hpr

private lemma thresholdPrime_seventeen : thresholdPrime 17 = 7 :=
  thresholdPrime_eq_of_bounds (by norm_num) (by rw [Nat.nextPrime_seven]; omega)
    fun _ hr hpr ↦ (prime_add_nextPrime_le_thirteen hr hpr).trans (by decide)

private lemma thresholdPrime_eighteen : thresholdPrime 18 = 11 :=
  thresholdPrime_eq_of_bounds (by norm_num) (by rw [Nat.nextPrime_eleven]; omega)
    fun r hr hpr ↦ by
      by_cases h7 : r < 7
      · exact (prime_add_nextPrime_le_thirteen h7 hpr).trans (by decide)
      · interval_cases r
        · rw [Nat.nextPrime_seven]
        · exfalso; norm_num at hpr
        · exfalso; norm_num at hpr
        · exfalso; norm_num at hpr

private lemma four_le_card_upperPrimeClique_of_primes {n p₁ p₂ p₃ p₄ : ℕ}
    (hlo : thresholdPrime n ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (hhi : p₄ ≤ n) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hp₄ : p₄.Prime) :
    4 ≤ (upperPrimeClique n).card := by
  have hsub : ({p₁, p₂, p₃, p₄} : Finset ℕ) ⊆ upperPrimeClique n := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact mem_upperPrimeClique_iff.mpr ⟨by omega, by omega, by assumption⟩
  have hcard : ({p₁, p₂, p₃, p₄} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- Exact non-$3$-colorability threshold for $\overline{\Gamma}(\mathfrak{A}_n)$: for $n = 17$ and
every $n \ge 19$, the prime graph complement $\overline{\Gamma}(\mathfrak{A}_n)$ is not
$3$-colorable. The exception $n = 18$ is genuine (`colorable_three_primeGraphCompl_eighteen`). -/
theorem not_colorable_three_primeGraphCompl {n : ℕ} (hn : n = 17 ∨ 19 ≤ n) :
    ¬ (Monoid.primeGraphCompl (alternatingGroup (Fin n))).Colorable 3 := by
  have hn9 : 9 ≤ n := by omega
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, chromaticNumber_primeGraphCompl hn9]
  norm_cast
  have h4 : 4 ≤ (upperPrimeClique n).card := by
    by_cases h29 : 29 ≤ n
    · exact (Nat.four_le_card_primesInIcc_half_of_ge_twentynine h29).trans
        (Finset.card_le_card (primesInIcc_half_subset_upperPrimeClique n))
    · by_cases h24 : 24 ≤ n
      · exact four_le_card_upperPrimeClique_of_primes (p₁ := 13) (p₂ := 17) (p₃ := 19)
          (p₄ := 23)
          (thresholdPrime_le_of_prime (by norm_num) (by rw [Nat.nextPrime_thirteen]; omega))
          (by decide) (by decide) (by decide) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · by_cases h19 : 19 ≤ n
        · exact four_le_card_upperPrimeClique_of_primes (p₁ := 11) (p₂ := 13) (p₃ := 17)
            (p₄ := 19)
            (thresholdPrime_le_of_prime (by norm_num) (by rw [Nat.nextPrime_eleven]; omega))
            (by decide) (by decide) (by decide) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h17 : n = 17 := by omega
          subst h17
          exact four_le_card_upperPrimeClique_of_primes (p₁ := 7) (p₂ := 11) (p₃ := 13)
            (p₄ := 17) (by rw [thresholdPrime_seventeen]) (by decide) (by decide) (by decide)
            (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  omega

/-- The chromatic number of $\overline{\Gamma}(\mathfrak{A}_{18})$ equals $3$, since
$P_>(18) = \{11, 13, 17\}$. -/
theorem chromaticNumber_primeGraphCompl_eighteen :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 18))).chromaticNumber = 3 := by
  rw [chromaticNumber_primeGraphCompl (by decide), upperPrimeClique_def, thresholdPrime_eighteen]
  have hcard : (Nat.primesInIcc 11 18).card = 3 := by decide
  rw [hcard]; rfl

/-- Sharp exception at $n = 18$: $\overline{\Gamma}(\mathfrak{A}_{18})$ is $3$-colorable. -/
theorem colorable_three_primeGraphCompl_eighteen :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 18))).Colorable 3 := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, chromaticNumber_primeGraphCompl_eighteen]
  exact le_rfl

/-! #### Concrete prime graph complements: $\mathfrak{A}_{11}$, $\mathfrak{A}_{13}$, and
$\mathfrak{A}_{17}$ -/

/-- Exact prime spectrum of $\mathfrak{A}_{11}$: $\pi(\mathfrak{A}_{11}) = \{2, 3, 5, 7, 11\}$. -/
theorem mem_primeSpectrum_eleven_iff {p : ℕ} :
    p ∈ Monoid.primeSpectrum (alternatingGroup (Fin 11)) ↔
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  rw [mem_primeSpectrum_iff (by decide)]
  constructor
  · rintro ⟨hp, hle⟩
    have := hp.two_le
    interval_cases p <;> first | decide | exact absurd hp (by norm_num)
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by norm_num, by decide⟩

/-- Exact edge characterization of $\overline{\Gamma}(\mathfrak{A}_{11})$: the edges are
$2$–$11$, $3$–$11$, $5$–$11$, $7$–$11$, and $5$–$7$. -/
theorem primeGraphCompl_eleven_adj_iff
    {u v : Monoid.primeSpectrum (alternatingGroup (Fin 11))} :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 11))).Adj u v ↔
      u ≠ v ∧ (((u : ℕ) = 11 ∨ (v : ℕ) = 11) ∨
        ((u : ℕ) = 5 ∧ (v : ℕ) = 7) ∨ ((u : ℕ) = 7 ∧ (v : ℕ) = 5)) := by
  rw [primeGraphCompl_eq_weightedThresholdGraph, SimpleGraph.weightedThresholdGraph_adj]
  have hu := mem_primeSpectrum_eleven_iff.mp u.property
  have hv := mem_primeSpectrum_eleven_iff.mp v.property
  rcases hu with hu | hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv | hv <;>
    simp [hu, hv, primeWeight, Subtype.ext_iff]

/-- Uniqueness of triangles in $\overline{\Gamma}(\mathfrak{A}_{11})$: every $3$-clique in
$\overline{\Gamma}(\mathfrak{A}_{11})$ has vertex set $\{5, 7, 11\}$. -/
theorem primeGraphCompl_eleven_triangle_eq
    {u v w : Monoid.primeSpectrum (alternatingGroup (Fin 11))}
    (huv : (Monoid.primeGraphCompl (alternatingGroup (Fin 11))).Adj u v)
    (hvw : (Monoid.primeGraphCompl (alternatingGroup (Fin 11))).Adj v w)
    (huw : (Monoid.primeGraphCompl (alternatingGroup (Fin 11))).Adj u w) :
    ({(u : ℕ), (v : ℕ), (w : ℕ)} : Finset ℕ) = {5, 7, 11} := by
  rw [primeGraphCompl_eleven_adj_iff] at huv hvw huw
  have hu := mem_primeSpectrum_eleven_iff.mp u.property
  have hv := mem_primeSpectrum_eleven_iff.mp v.property
  have hw := mem_primeSpectrum_eleven_iff.mp w.property
  have huv' : (u : ℕ) ≠ v := fun h ↦ huv.1 (Subtype.ext h)
  have hvw' : (v : ℕ) ≠ w := fun h ↦ hvw.1 (Subtype.ext h)
  have huw' : (u : ℕ) ≠ w := fun h ↦ huw.1 (Subtype.ext h)
  rcases hu with hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv <;>
    rcases hw with hw | hw | hw | hw | hw <;>
    simp only [hu, hv, hw] at huv hvw huw huv' hvw' huw' ⊢ <;>
    first | contradiction | omega | decide

/-- The chromatic number of $\overline{\Gamma}(\mathfrak{A}_{11})$ equals $3$. -/
theorem chromaticNumber_primeGraphCompl_eleven :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 11))).chromaticNumber = 3 := by
  rw [chromaticNumber_primeGraphCompl (by decide), upperPrimeClique_def, thresholdPrime_eleven]
  have hcard : (Nat.primesInIcc 5 11).card = 3 := by decide
  rw [hcard]; rfl

/-- $\overline{\Gamma}(\mathfrak{A}_{11})$ is $3$-colorable. -/
theorem colorable_three_primeGraphCompl_eleven :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 11))).Colorable 3 := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, chromaticNumber_primeGraphCompl_eleven]
  exact le_rfl

/-- Exact prime spectrum of $\mathfrak{A}_{13}$:
$\pi(\mathfrak{A}_{13}) = \{2, 3, 5, 7, 11, 13\}$. -/
theorem mem_primeSpectrum_thirteen_iff {p : ℕ} :
    p ∈ Monoid.primeSpectrum (alternatingGroup (Fin 13)) ↔
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  rw [mem_primeSpectrum_iff (by decide)]
  constructor
  · rintro ⟨hp, hle⟩
    have := hp.two_le
    interval_cases p <;> first | decide | exact absurd hp (by norm_num)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by norm_num, by decide⟩

/-- Exact edge characterization of $\overline{\Gamma}(\mathfrak{A}_{13})$: distinct vertices are
adjacent if and only if at least one of them belongs to $\{11, 13\}$. -/
theorem primeGraphCompl_thirteen_adj_iff
    {u v : Monoid.primeSpectrum (alternatingGroup (Fin 13))} :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 13))).Adj u v ↔
      u ≠ v ∧ ((u : ℕ) = 11 ∨ (u : ℕ) = 13 ∨ (v : ℕ) = 11 ∨ (v : ℕ) = 13) := by
  rw [primeGraphCompl_eq_weightedThresholdGraph, SimpleGraph.weightedThresholdGraph_adj]
  have hu := mem_primeSpectrum_thirteen_iff.mp u.property
  have hv := mem_primeSpectrum_thirteen_iff.mp v.property
  rcases hu with hu | hu | hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv | hv | hv <;>
    simp [hu, hv, primeWeight, Subtype.ext_iff]

/-- The set $\{2, 3, 5, 7\}$ is an independent set in $\overline{\Gamma}(\mathfrak{A}_{13})$. -/
theorem primeGraphCompl_thirteen_indepSet :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 13))).IsIndepSet
      {u : Monoid.primeSpectrum (alternatingGroup (Fin 13)) |
        (u : ℕ) ∈ ({2, 3, 5, 7} : Finset ℕ)} := by
  intro u hu v hv _ hadj
  rw [primeGraphCompl_thirteen_adj_iff] at hadj
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
    simp [hu, hv] at hadj

/-- Every triangle in $\overline{\Gamma}(\mathfrak{A}_{13})$ contains both $11$ and $13$ together
with a third vertex in $\{2, 3, 5, 7\}$. -/
theorem primeGraphCompl_thirteen_triangle_mem
    {u v w : Monoid.primeSpectrum (alternatingGroup (Fin 13))}
    (huv : (Monoid.primeGraphCompl (alternatingGroup (Fin 13))).Adj u v)
    (hvw : (Monoid.primeGraphCompl (alternatingGroup (Fin 13))).Adj v w)
    (huw : (Monoid.primeGraphCompl (alternatingGroup (Fin 13))).Adj u w) :
    11 ∈ ({(u : ℕ), (v : ℕ), (w : ℕ)} : Finset ℕ) ∧
      13 ∈ ({(u : ℕ), (v : ℕ), (w : ℕ)} : Finset ℕ) ∧
      ∃ p ∈ ({2, 3, 5, 7} : Finset ℕ),
        ({(u : ℕ), (v : ℕ), (w : ℕ)} : Finset ℕ) = {p, 11, 13} := by
  rw [primeGraphCompl_thirteen_adj_iff] at huv hvw huw
  have hu := mem_primeSpectrum_thirteen_iff.mp u.property
  have hv := mem_primeSpectrum_thirteen_iff.mp v.property
  have hw := mem_primeSpectrum_thirteen_iff.mp w.property
  have huv' : (u : ℕ) ≠ v := fun h ↦ huv.1 (Subtype.ext h)
  have hvw' : (v : ℕ) ≠ w := fun h ↦ hvw.1 (Subtype.ext h)
  have huw' : (u : ℕ) ≠ w := fun h ↦ huw.1 (Subtype.ext h)
  rcases hu with hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv | hv <;>
    rcases hw with hw | hw | hw | hw | hw | hw <;>
    simp only [hu, hv, hw] at huv hvw huw huv' hvw' huw' ⊢ <;>
    first
    | contradiction
    | omega
    | exact ⟨by decide, by decide, 2, by decide, by decide⟩
    | exact ⟨by decide, by decide, 3, by decide, by decide⟩
    | exact ⟨by decide, by decide, 5, by decide, by decide⟩
    | exact ⟨by decide, by decide, 7, by decide, by decide⟩

/-- The chromatic number of $\overline{\Gamma}(\mathfrak{A}_{13})$ equals $3$. -/
theorem chromaticNumber_primeGraphCompl_thirteen :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 13))).chromaticNumber = 3 := by
  rw [chromaticNumber_primeGraphCompl (by decide), upperPrimeClique_def, thresholdPrime_thirteen]
  have hcard : (Nat.primesInIcc 7 13).card = 3 := by decide
  rw [hcard]; rfl

/-- $\overline{\Gamma}(\mathfrak{A}_{13})$ is $3$-colorable. -/
theorem colorable_three_primeGraphCompl_thirteen :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 13))).Colorable 3 := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, chromaticNumber_primeGraphCompl_thirteen]
  exact le_rfl

/-- Explicit $4$-clique $\{7, 11, 13, 17\}$ in $\overline{\Gamma}(\mathfrak{A}_{17})$. -/
theorem primeGraphCompl_seventeen_clique_four :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 17))).IsClique
      {u : Monoid.primeSpectrum (alternatingGroup (Fin 17)) |
        (u : ℕ) ∈ ({7, 11, 13, 17} : Finset ℕ)} := by
  intro u hu v hv hne
  rw [primeGraphCompl_eq_weightedThresholdGraph, SimpleGraph.weightedThresholdGraph_adj]
  refine ⟨hne, ?_⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hval : (u : ℕ) ≠ v := fun h ↦ hne (Subtype.ext h)
  rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
    simp only [hu, hv] at hval ⊢ <;>
    first | exact absurd rfl hval | decide

/-- The chromatic number of $\overline{\Gamma}(\mathfrak{A}_{17})$ equals $4$. -/
theorem chromaticNumber_primeGraphCompl_seventeen :
    (Monoid.primeGraphCompl (alternatingGroup (Fin 17))).chromaticNumber = 4 := by
  rw [chromaticNumber_primeGraphCompl (by decide), upperPrimeClique_def, thresholdPrime_seventeen]
  have hcard : (Nat.primesInIcc 7 17).card = 4 := by decide
  rw [hcard]; rfl

/-- $\overline{\Gamma}(\mathfrak{A}_{17})$ is not $3$-colorable. -/
theorem not_colorable_three_primeGraphCompl_seventeen :
    ¬ (Monoid.primeGraphCompl (alternatingGroup (Fin 17))).Colorable 3 :=
  not_colorable_three_primeGraphCompl (Or.inl rfl)

end alternatingGroup

/-! ### 4. Elementary Abelian Subgroups and Sylow Obstructions -/

namespace Sylow

/-- If $K$ is a $p$-group ($p$ prime) admitting an injective homomorphism $f : K \to_* G$ into a
finite group $G$, then $K$ embeds injectively into every Sylow $p$-subgroup $R$ of $G$. -/
theorem exists_injective_hom_of_isPGroup {G K : Type*} [Group G] [Finite G] [Group K]
    {p : ℕ} (hp : p.Prime) (hK : IsPGroup p K) (f : K →* G) (hf : Function.Injective f)
    (R : Sylow p G) :
    ∃ φ : K →* R, Function.Injective φ := by
  have : Fact p.Prime := ⟨hp⟩
  have hrange : IsPGroup p f.range := MonoidHom.range_eq_map f ▸ (hK.to_subgroup ⊤).map f
  obtain ⟨Q, hQ⟩ := hrange.exists_le_sylow
  let e : K ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ hab ↦ hf (congrArg Subtype.val hab), f.rangeRestrict_surjective⟩
  refine ⟨((Q.equiv R).toMonoidHom.comp (Subgroup.inclusion hQ)).comp e.toMonoidHom, ?_⟩
  exact ((Q.equiv R).injective.comp (Subgroup.inclusion_injective hQ)).comp e.injective

end Sylow

namespace alternatingGroup

private lemma zmod_pow_add {G : Type*} [Group G] {p : ℕ} [NeZero p] {g : G} (hg : g ^ p = 1)
    (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) p]
  rw [pow_add, pow_mul, hg, one_pow, one_mul]

private lemma commute_mul_three {G : Type*} [Group G] {a₁ a₂ b₁ b₂ c₁ c₂ : G}
    (hab : Commute a₂ b₁) (hac : Commute a₂ c₁) (hbc : Commute b₂ c₁) :
    a₁ * a₂ * (b₁ * b₂) * (c₁ * c₂) = a₁ * b₁ * c₁ * (a₂ * b₂ * c₂) := by
  calc a₁ * a₂ * (b₁ * b₂) * (c₁ * c₂)
      = a₁ * (a₂ * b₁) * b₂ * (c₁ * c₂) := by group
    _ = a₁ * (b₁ * a₂) * b₂ * (c₁ * c₂) := by rw [hab.eq]
    _ = a₁ * b₁ * (a₂ * (b₂ * c₁)) * c₂ := by group
    _ = a₁ * b₁ * (a₂ * (c₁ * b₂)) * c₂ := by rw [hbc.eq]
    _ = a₁ * b₁ * ((a₂ * c₁) * b₂) * c₂ := by group
    _ = a₁ * b₁ * ((c₁ * a₂) * b₂) * c₂ := by rw [hac.eq]
    _ = a₁ * b₁ * c₁ * (a₂ * b₂ * c₂) := by group

private lemma swap_mul_swap_sq {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) ^ 2 = 1 := by
  have hdisj : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d) := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; right; exact Equiv.swap_apply_of_ne_of_ne hac had
    · by_cases hxb : x = b
      · subst hxb; right; exact Equiv.swap_apply_of_ne_of_ne hbc hbd
      · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb
  rw [sq, mul_assoc, ← mul_assoc (Equiv.swap c d), hdisj.commute.symm.eq, mul_assoc,
    Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self]

private lemma elemAbelian_two_three_eval {α : Type*} [DecidableEq α]
    (x : Fin 8 → α) (hx : Function.Injective x)
    {a b c : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (h0 : ((Equiv.swap (x 0) (x 1) * Equiv.swap (x 2) (x 3)) ^ a *
           (Equiv.swap (x 0) (x 2) * Equiv.swap (x 1) (x 3)) ^ b *
           (Equiv.swap (x 4) (x 5) * Equiv.swap (x 6) (x 7)) ^ c) (x 0) = x 0)
    (h4 : ((Equiv.swap (x 0) (x 1) * Equiv.swap (x 2) (x 3)) ^ a *
           (Equiv.swap (x 0) (x 2) * Equiv.swap (x 1) (x 3)) ^ b *
           (Equiv.swap (x 4) (x 5) * Equiv.swap (x 6) (x 7)) ^ c) (x 4) = x 4) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    simp [Equiv.swap_apply_def, hx.eq_iff] at h0 h4 ⊢

/-- For every $n \ge 8$, the alternating group $\mathfrak{A}_n$ contains an isomorphic copy of the
elementary abelian $2$-group $(\mathbb{Z}/2\mathbb{Z})^3$ of order $8$. -/
theorem exists_injective_hom_elemAbelian_two_three {n : ℕ} (hn : 8 ≤ n) :
    ∃ f : (Fin 3 → Multiplicative (ZMod 2)) →* alternatingGroup (Fin n),
      Function.Injective f := by
  let x : Fin 8 → Fin n := fun k ↦ ⟨k.val, by omega⟩
  have hx_inj : Function.Injective x := fun _ _ h ↦
    Fin.ext (by simpa [x] using congrArg Fin.val h)
  have hx_ne : ∀ i j : Fin 8, i ≠ j → x i ≠ x j := fun _ _ hij ↦ hx_inj.ne hij
  let p0 : Equiv.Perm (Fin n) := Equiv.swap (x 0) (x 1) * Equiv.swap (x 2) (x 3)
  let p1 : Equiv.Perm (Fin n) := Equiv.swap (x 0) (x 2) * Equiv.swap (x 1) (x 3)
  let p2 : Equiv.Perm (Fin n) := Equiv.swap (x 4) (x 5) * Equiv.swap (x 6) (x 7)
  let g0 : alternatingGroup (Fin n) := ⟨p0, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨x 0, x 1, hx_ne 0 1 (by decide), rfl⟩ ⟨x 2, x 3, hx_ne 2 3 (by decide), rfl⟩⟩
  let g1 : alternatingGroup (Fin n) := ⟨p1, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨x 0, x 2, hx_ne 0 2 (by decide), rfl⟩ ⟨x 1, x 3, hx_ne 1 3 (by decide), rfl⟩⟩
  let g2 : alternatingGroup (Fin n) := ⟨p2, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨x 4, x 5, hx_ne 4 5 (by decide), rfl⟩ ⟨x 6, x 7, hx_ne 6 7 (by decide), rfl⟩⟩
  have hg0_sq : g0 ^ 2 = 1 := Subtype.ext <| swap_mul_swap_sq (hx_ne 0 2 (by decide))
    (hx_ne 0 3 (by decide)) (hx_ne 1 2 (by decide)) (hx_ne 1 3 (by decide))
  have hg1_sq : g1 ^ 2 = 1 := Subtype.ext <| swap_mul_swap_sq (hx_ne 0 1 (by decide))
    (hx_ne 0 3 (by decide)) (hx_ne 2 1 (by decide)) (hx_ne 2 3 (by decide))
  have hg2_sq : g2 ^ 2 = 1 := Subtype.ext <| swap_mul_swap_sq (hx_ne 4 6 (by decide))
    (hx_ne 4 7 (by decide)) (hx_ne 5 6 (by decide)) (hx_ne 5 7 (by decide))
  have hfix_lo : ∀ i : Fin n, 4 ≤ i.val → p0 i = i ∧ p1 i = i := fun i hi ↦ by
    have hne : ∀ k : Fin 8, k.val < 4 → i ≠ x k := fun k hk heq ↦ by
      have := congrArg Fin.val heq; dsimp [x] at this; omega
    constructor <;>
      simp [p0, p1, Equiv.swap_apply_of_ne_of_ne, hne 0 (by decide), hne 1 (by decide),
        hne 2 (by decide), hne 3 (by decide)]
  have hfix_hi : ∀ i : Fin n, i.val < 4 → p2 i = i := fun i hi ↦ by
    have hne : ∀ k : Fin 8, 4 ≤ k.val → i ≠ x k := fun k hk heq ↦ by
      have := congrArg Fin.val heq; dsimp [x] at this; omega
    simp [p2, Equiv.swap_apply_of_ne_of_ne, hne 4 (by decide), hne 5 (by decide),
      hne 6 (by decide), hne 7 (by decide)]
  have hc01 : Commute g0 g1 := by
    apply Subtype.ext; ext i
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, g0, g1]
    by_cases hi : i.val < 4
    · rcases i with ⟨v, hv⟩
      interval_cases v <;>
        simp [p0, p1, Equiv.swap_apply_def, x]
    · obtain ⟨h0, h1⟩ := hfix_lo i (by omega); simp [h0, h1]
  have hc02 : Commute g0 g2 := Subtype.ext (Equiv.Perm.Disjoint.commute fun i ↦
    if hi : i.val < 4 then Or.inr (hfix_hi i hi) else Or.inl (hfix_lo i (by omega)).1).eq
  have hc12 : Commute g1 g2 := Subtype.ext (Equiv.Perm.Disjoint.commute fun i ↦
    if hi : i.val < 4 then Or.inr (hfix_hi i hi) else Or.inl (hfix_lo i (by omega)).2).eq
  let f : (Fin 3 → Multiplicative (ZMod 2)) →* alternatingGroup (Fin n) :=
    { toFun := fun v ↦
        g0 ^ (Multiplicative.toAdd (v 0)).val *
        g1 ^ (Multiplicative.toAdd (v 1)).val *
        g2 ^ (Multiplicative.toAdd (v 2)).val
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp only [Pi.mul_apply, toAdd_mul, zmod_pow_add hg0_sq, zmod_pow_add hg1_sq,
          zmod_pow_add hg2_sq]
        exact commute_mul_three (hc01.pow_pow _ _) (hc02.pow_pow _ _) (hc12.pow_pow _ _) }
  refine ⟨f, (injective_iff_map_eq_one f).mpr fun v hv ↦ ?_⟩
  have hv_val : (f v).val = 1 := congrArg Subtype.val hv
  have h0 : (f v).val (x 0) = x 0 := by rw [hv_val]; rfl
  have h4 : (f v).val (x 4) = x 4 := by rw [hv_val]; rfl
  obtain ⟨ha, hb, hc⟩ := elemAbelian_two_three_eval x hx_inj
    (Multiplicative.toAdd (v 0)).val_lt (Multiplicative.toAdd (v 1)).val_lt
    (Multiplicative.toAdd (v 2)).val_lt h0 h4
  ext i
  fin_cases i
  · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp ha)
  · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hb)
  · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hc)

/-- For every $n \ge 8$, every Sylow $2$-subgroup of $\mathfrak{A}_n$ contains an isomorphic copy
of the elementary abelian $2$-group $(\mathbb{Z}/2\mathbb{Z})^3$. -/
theorem exists_injective_hom_sylow_two_elemAbelian_three {n : ℕ} (hn : 8 ≤ n)
    (R : Sylow 2 (alternatingGroup (Fin n))) :
    ∃ φ : (Fin 3 → Multiplicative (ZMod 2)) →* R, Function.Injective φ := by
  obtain ⟨f, hf⟩ := exists_injective_hom_elemAbelian_two_three hn
  have hP : IsPGroup 2 (Fin 3 → Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 3) (by simp [Nat.card_eq_fintype_card, ZMod.card])
  exact Sylow.exists_injective_hom_of_isPGroup Nat.prime_two hP f hf R

/-- Explicit cyclic shift of length `p` supported on `{offset, ..., offset + p - 1}` inside
`Fin n`. -/
private def blockCycle (n offset p : ℕ) (hp : 0 < p) (h : offset + p ≤ n) :
    Equiv.Perm (Fin n) where
  toFun i :=
    if hi : offset ≤ i.val ∧ i.val < offset + p then
      ⟨offset + (i.val - offset + 1) % p, by have := Nat.mod_lt (i.val - offset + 1) hp; omega⟩
    else i
  invFun i :=
    if hi : offset ≤ i.val ∧ i.val < offset + p then
      ⟨offset + (i.val - offset + p - 1) % p,
        by have := Nat.mod_lt (i.val - offset + p - 1) hp; omega⟩
    else i
  left_inv i := by
    dsimp only
    by_cases hi : offset ≤ i.val ∧ i.val < offset + p
    · have hmod := Nat.mod_lt (i.val - offset + 1) hp
      have hi' : offset ≤ offset + (i.val - offset + 1) % p ∧
          offset + (i.val - offset + 1) % p < offset + p := by omega
      rw [dite_eq_left hi, dite_eq_left hi']
      apply Fin.ext; dsimp only
      rw [Nat.add_sub_cancel_left,
        show (i.val - offset + 1) % p + p - 1 = (i.val - offset + 1) % p + (p - 1) by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val - offset + 1 + (p - 1) = (i.val - offset) + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [dite_eq_right hi, dite_eq_right hi]
  right_inv i := by
    dsimp only
    by_cases hi : offset ≤ i.val ∧ i.val < offset + p
    · have hmod := Nat.mod_lt (i.val - offset + p - 1) hp
      have hi' : offset ≤ offset + (i.val - offset + p - 1) % p ∧
          offset + (i.val - offset + p - 1) % p < offset + p := by omega
      rw [dite_eq_left hi, dite_eq_left hi']
      apply Fin.ext; dsimp only
      rw [Nat.add_sub_cancel_left, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val - offset + p - 1 + 1 = (i.val - offset) + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [dite_eq_right hi, dite_eq_right hi]

private lemma blockCycle_pow_apply_mem {n offset p : ℕ} (hp : 0 < p) (h : offset + p ≤ n)
    (k j : ℕ) (hj : j < p) :
    ((blockCycle n offset p hp h) ^ k) ⟨offset + j, by omega⟩ =
      ⟨offset + (j + k) % p, by have := Nat.mod_lt (j + k) hp; omega⟩ := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    have hmod := Nat.mod_lt (j + k) hp
    have hi : offset ≤ offset + (j + k) % p ∧ offset + (j + k) % p < offset + p := by omega
    change (if hi' : offset ≤ offset + (j + k) % p ∧ offset + (j + k) % p < offset + p then _
      else _) = _
    rw [dite_eq_left hi]
    apply Fin.ext; dsimp only
    rw [Nat.add_sub_cancel_left, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma blockCycle_pow_apply_notMem {n offset p : ℕ} (hp : 0 < p) (h : offset + p ≤ n)
    (k : ℕ) (i : Fin n) (hi : ¬ (offset ≤ i.val ∧ i.val < offset + p)) :
    ((blockCycle n offset p hp h) ^ k) i = i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    change (if _ : offset ≤ i.val ∧ i.val < offset + p then _ else i) = i
    rw [dite_eq_right hi]

private lemma blockCycle_pow_eq_one {n offset p : ℕ} (hp : 0 < p) (h : offset + p ≤ n) :
    (blockCycle n offset p hp h) ^ p = 1 := by
  ext i
  by_cases hi : offset ≤ i.val ∧ i.val < offset + p
  · have hi_eq : i = ⟨offset + (i.val - offset), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, blockCycle_pow_apply_mem hp h p (i.val - offset) (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : i.val - offset < p)]
  · rw [blockCycle_pow_apply_notMem hp h p i hi]; rfl

private lemma blockCycle_isCycle {n offset p : ℕ} (hp : 2 ≤ p) (h : offset + p ≤ n) :
    (blockCycle n offset p (by omega) h).IsCycle := by
  have hp0 : 0 < p := by omega
  refine ⟨⟨offset, by omega⟩, ?_, fun y hy ↦ ?_⟩
  · have h1 := blockCycle_pow_apply_mem hp0 h 1 0 hp0
    simp only [pow_one, add_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < p)] at h1
    rw [h1]
    intro heq
    have := congrArg Fin.val heq; dsimp at this; omega
  · by_cases hmem : offset ≤ y.val ∧ y.val < offset + p
    · refine ⟨(y.val - offset : ℕ), ?_⟩
      rw [zpow_natCast]
      have hact := blockCycle_pow_apply_mem hp0 h (y.val - offset) 0 hp0
      simp only [add_zero, zero_add, Nat.mod_eq_of_lt (by omega : y.val - offset < p)] at hact
      exact hact.trans (Fin.ext (by dsimp; omega))
    · exfalso
      exact hy (by simpa [pow_one] using blockCycle_pow_apply_notMem hp0 h 1 y hmem)

private lemma blockCycle_card_support {n offset p : ℕ} (hp : 2 ≤ p) (h : offset + p ≤ n) :
    (blockCycle n offset p (by omega) h).supportFinset.card = p := by
  have hp0 : 0 < p := by omega
  let emb : Fin p ↪ Fin n :=
    ⟨fun j ↦ ⟨offset + j.val, by omega⟩,
      fun _ _ hab ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩
  have hsup : (blockCycle n offset p hp0 h).supportFinset = Finset.univ.map emb := by
    ext i
    simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hi : offset ≤ i.val ∧ i.val < offset + p := by
        by_contra hnot
        exact hne (by simpa [pow_one] using blockCycle_pow_apply_notMem hp0 h 1 i hnot)
      refine ⟨⟨i.val - offset, by omega⟩, Fin.ext ?_⟩
      change offset + (i.val - offset) = i.val
      omega
    · rintro ⟨j, rfl⟩
      have h1 := blockCycle_pow_apply_mem hp0 h 1 j.val j.isLt
      simp only [pow_one] at h1
      change blockCycle n offset p hp0 h ⟨offset + j.val, by omega⟩ ≠
        ⟨offset + j.val, by omega⟩
      rw [h1]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      have hmod : (j.val + 1) % p = j.val := by omega
      by_cases hj : j.val + 1 < p
      · rw [Nat.mod_eq_of_lt hj] at hmod; omega
      · rw [show j.val + 1 = p by omega, Nat.mod_self] at hmod; omega
  rw [hsup, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma blockCycle_mem_alternatingGroup {n offset p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : offset + p ≤ n) :
    blockCycle n offset p hp.pos h ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, (blockCycle_isCycle hp.two_le h).sign,
    blockCycle_card_support hp.two_le h, (hp.odd_of_ne_two hp2).neg_one_pow, neg_neg]

/-- For every odd prime $p$ and every $n \ge 2 p$, the alternating group $\mathfrak{A}_n$ contains
an isomorphic copy of the elementary abelian $p$-group $(\mathbb{Z}/p\mathbb{Z})^2$ of order
$p^2$. -/
theorem exists_injective_hom_elemAbelian_odd {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 * p ≤ n) :
    ∃ f : (Multiplicative (ZMod p) × Multiplicative (ZMod p)) →* alternatingGroup (Fin n),
      Function.Injective f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : 0 < p := hp.pos
  let c1 : Equiv.Perm (Fin n) := blockCycle n 0 p hp_pos (by omega)
  let c2 : Equiv.Perm (Fin n) := blockCycle n p p hp_pos (by omega)
  let g1 : alternatingGroup (Fin n) := ⟨c1, blockCycle_mem_alternatingGroup hp hp2 (by omega)⟩
  let g2 : alternatingGroup (Fin n) := ⟨c2, blockCycle_mem_alternatingGroup hp hp2 (by omega)⟩
  have hg1_pow : g1 ^ p = 1 := Subtype.ext (blockCycle_pow_eq_one hp_pos (by omega))
  have hg2_pow : g2 ^ p = 1 := Subtype.ext (blockCycle_pow_eq_one hp_pos (by omega))
  have hdisj : Equiv.Perm.Disjoint c1 c2 := fun i ↦ by
    by_cases hi : i.val < p
    · right
      simpa [pow_one] using
        blockCycle_pow_apply_notMem hp_pos (by omega : p + p ≤ n) 1 i (by omega)
    · left
      simpa [pow_one] using
        blockCycle_pow_apply_notMem hp_pos (by omega : 0 + p ≤ n) 1 i (by omega)
  have hcomm : Commute g1 g2 := Subtype.ext hdisj.commute.eq
  let f : (Multiplicative (ZMod p) × Multiplicative (ZMod p)) →* alternatingGroup (Fin n) :=
    { toFun := fun x ↦
        g1 ^ (Multiplicative.toAdd x.1).val * g2 ^ (Multiplicative.toAdd x.2).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zmod_pow_add hg1_pow,
          zmod_pow_add hg2_pow]
        have h12 := hcomm.pow_pow (Multiplicative.toAdd y.1).val (Multiplicative.toAdd x.2).val
        calc g1 ^ (Multiplicative.toAdd x.1).val * g1 ^ (Multiplicative.toAdd y.1).val *
              (g2 ^ (Multiplicative.toAdd x.2).val * g2 ^ (Multiplicative.toAdd y.2).val)
            = g1 ^ (Multiplicative.toAdd x.1).val *
              (g1 ^ (Multiplicative.toAdd y.1).val * g2 ^ (Multiplicative.toAdd x.2).val) *
              g2 ^ (Multiplicative.toAdd y.2).val := by group
          _ = g1 ^ (Multiplicative.toAdd x.1).val *
              (g2 ^ (Multiplicative.toAdd x.2).val * g1 ^ (Multiplicative.toAdd y.1).val) *
              g2 ^ (Multiplicative.toAdd y.2).val := by rw [h12.eq]
          _ = g1 ^ (Multiplicative.toAdd x.1).val * g2 ^ (Multiplicative.toAdd x.2).val *
              (g1 ^ (Multiplicative.toAdd y.1).val * g2 ^ (Multiplicative.toAdd y.2).val) := by
              group }
  refine ⟨f, (injective_iff_map_eq_one f).mpr fun x hx ↦ ?_⟩
  have hx_val : (f x).val = 1 := congrArg Subtype.val hx
  set a : ZMod p := Multiplicative.toAdd x.1
  set b : ZMod p := Multiplicative.toAdd x.2
  have ha : a.val = 0 := by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val) hx_val
    simp only [Equiv.Perm.coe_one, id_eq] at h0
    have hact : (f x).val ⟨0, by omega⟩ = (c1 ^ a.val) ((c2 ^ b.val) ⟨0, by omega⟩) := rfl
    rw [hact, blockCycle_pow_apply_notMem hp_pos (by omega : p + p ≤ n) b.val ⟨0, by omega⟩
      (by dsimp; omega)] at h0
    have hpow := blockCycle_pow_apply_mem hp_pos (by omega : 0 + p ≤ n) a.val 0 hp_pos
    simp only [zero_add, Nat.mod_eq_of_lt a.val_lt] at hpow
    rw [hpow] at h0
    exact h0
  have hb : b.val = 0 := by
    have hp_eq := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨p, by omega⟩).val) hx_val
    simp only [Equiv.Perm.coe_one, id_eq] at hp_eq
    have hact : (f x).val ⟨p, by omega⟩ = (c1 ^ a.val) ((c2 ^ b.val) ⟨p, by omega⟩) := rfl
    have hpow := blockCycle_pow_apply_mem hp_pos (by omega : p + p ≤ n) b.val 0 hp_pos
    simp only [add_zero, zero_add, Nat.mod_eq_of_lt b.val_lt] at hpow
    rw [hact, hpow, blockCycle_pow_apply_notMem hp_pos (by omega : 0 + p ≤ n) a.val
      ⟨p + b.val, by have := b.val_lt; omega⟩ (by dsimp; omega)] at hp_eq
    dsimp only at hp_eq
    omega
  ext
  · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero a).mp ha)
  · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero b).mp hb)

/-- For every odd prime $p$ and every $n \ge 2 p$, every Sylow $p$-subgroup of $\mathfrak{A}_n$
contains an isomorphic copy of the elementary abelian $p$-group $(\mathbb{Z}/p\mathbb{Z})^2$. -/
theorem exists_injective_hom_sylow_odd_elemAbelian_two {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 * p ≤ n) (R : Sylow p (alternatingGroup (Fin n))) :
    ∃ φ : (Multiplicative (ZMod p) × Multiplicative (ZMod p)) →* R,
      Function.Injective φ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f, hf⟩ := exists_injective_hom_elemAbelian_odd hp hp2 hn
  have hP : IsPGroup p (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 2) (by simp [Nat.card_eq_fintype_card, ZMod.card, sq])
  exact Sylow.exists_injective_hom_of_isPGroup hp hP f hf R

end alternatingGroup
