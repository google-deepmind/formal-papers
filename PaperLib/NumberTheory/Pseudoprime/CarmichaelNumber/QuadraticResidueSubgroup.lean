module

public import PaperLib.NumberTheory.CarmichaelNumber.Progression
public import PaperLib.NumberTheory.CarmichaelNumber.SubgroupSubproduct
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Units

/-!
# Quadratic-Residue Subgroup Trick and Carmichael Assembly Helpers

This module formalizes the congruence-class construction, Matomäki's quadratic-residue subgroup
trick via the Baker–Schmidt theorem, and the combinatorial, sieve, and group-theoretic assembly
helpers for constructing Carmichael numbers in quadratic-residue arithmetic progressions.

## Main results

- `PaperLib.Nat.lift_isSquare_zmod`: lifts a coprime square residue modulo $M$ to a coprime integer
  square root below $M$.
- `PaperLib.Nat.exists_coprime_modEq_three_four_and_two_odd_primeFactors`: constructs a coprime
  congruence
  class modulo $4 \prod_{r \in S} r$ that is $3 \pmod 4$ and $2 \pmod r$ for every odd prime
  $r \in S$.
- `PaperLib.Nat.gcd_lcm_sub_one_totient_dvd_two`: shows that if all primes $q \in \mathcal{Q}$ lie
  in the
  above congruence class for $S = \mathrm{primeFactors}(\varphi(M)) \setminus \{2\}$, then
  $\gcd(\mathrm{lcm}_{q \in \mathcal{Q}}(q - 1), \varphi(M)) \mid 2$.
- `PaperLib.Nat.zmod_units_pow_lcm_eq_one`: shows that $\mathrm{lcm}_{q \in \mathcal{Q}}(q - 1)$
  annihilates
  the unit group $(\mathbb{Z} / (\prod_{q \in \mathcal{Q}} q)\mathbb{Z})^\times$.
- `PaperLib.Nat.exists_mul_subproduct_modEq_one_and_sq`: Matomäki's quadratic-residue subgroup trick
  via the
  Baker–Schmidt theorem in a direct product of finite abelian groups $G_1 \times G_2$.
- `PaperLib.Nat.pow_mul_choose_sub_le`: binomial subset counting inequality for avoiding
  exceptional moduli.
- `PaperLib.Nat.lcm_sub_one_le_exp`: exponential upper bound on $\mathrm{lcm}_{q \in \mathcal{Q}}(q
  - 1)$
  for shifted-smooth primes.
- `PaperLib.Nat.exists_coprime_prime_subset_of_good_subsets`: extracts a large prime set
  $\mathcal{P}$ with
  a common coprime cofactor $k$ from a large family of good prime subsets via Brun–Titchmarsh and
  Mertens estimates.
- `PaperLib.Nat.carmichaelCountMod_ge_of_prime_set`: converts a prime set $\mathcal{P}$ into a lower
  bound
  on the count $C(X; M, a)$ of Carmichael numbers congruent to $a \pmod M$.

All results are proved under standard Lean axioms.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Real Nat
open scoped Topology

namespace PaperLib.Nat

/-! ### Section 1: Congruence-Class Construction and Matomäki's Subgroup Trick -/

/-- If $M \ge 1$, $\gcd(a, M) = 1$, and $a$ is a square in $\mathbb{Z}/M\mathbb{Z}$, then there
exists $b < M$ coprime to $M$ with $b^2 \equiv a \pmod M$. -/
theorem lift_isSquare_zmod {M a : ℕ} (hM : 1 ≤ M) (ha : a.Coprime M)
    (hsq : IsSquare (a : ZMod M)) :
    ∃ b : ℕ, b < M ∧ b.Coprime M ∧ b * b ≡ a [MOD M] := by
  have : NeZero M := ⟨by omega⟩
  rcases hsq with ⟨z, hz⟩
  have hmod : z.val * z.val ≡ a [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [ZMod.natCast_zmod_val, ← hz]
  have hcop : (z.val * z.val).Coprime M := by rw [Nat.Coprime, hmod.gcd_eq]; exact ha.gcd_eq_one
  exact ⟨z.val, z.val_lt, hcop.coprime_dvd_left (dvd_mul_right z.val z.val), hmod⟩

/-- Given a finite set $S$ of odd primes, there exists $c \in \mathbb{N}$ coprime to
$4 \prod_{r \in S} r$ such that $c \equiv 3 \pmod 4$ and $c \equiv 2 \pmod r$ for every
$r \in S$. -/
theorem exists_coprime_modEq_three_four_and_two_odd_primeFactors (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2) :
    ∃ c : ℕ, c.Coprime (4 * ∏ r ∈ S, r) ∧ c ≡ 3 [MOD 4] ∧ ∀ r ∈ S, c ≡ 2 [MOD r] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨3, by simp [Nat.Coprime], rfl, by simp⟩
  | @insert r S hrS ih =>
    have hS' : ∀ s ∈ S, s.Prime ∧ s ≠ 2 := fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
    obtain ⟨hrp, hr2⟩ := hS r (Finset.mem_insert_self r S)
    obtain ⟨c', -, hc'4, hc'S⟩ := ih hS'
    have hr_cop2 : r.Coprime 2 := hrp.coprime_iff_not_dvd.mpr fun hd ↦
      hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)
    have hr_cop4 : r.Coprime 4 := by
      simpa [show (4 : ℕ) = 2 * 2 by norm_num] using hr_cop2.mul_right hr_cop2
    have hr_copS : r.Coprime (∏ s ∈ S, s) := Nat.Coprime.prod_right fun s hs ↦
      (Nat.coprime_primes hrp (hS' s hs).1).mpr fun heq ↦ hrS (heq ▸ hs)
    let sol := Nat.chineseRemainder (hr_cop4.mul_right hr_copS) 2 c'
    have hsol4 : sol.val ≡ 3 [MOD 4] :=
      (sol.property.2.of_dvd (dvd_mul_right 4 _)).trans hc'4
    have hsolS : ∀ s ∈ insert r S, sol.val ≡ 2 [MOD s] := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact sol.property.1
      · exact (sol.property.2.of_dvd
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hs') 4)).trans (hc'S s hs')
    refine ⟨sol.val, ?_, hsol4, hsolS⟩
    rw [Finset.prod_insert hrS]
    have hc4 : sol.val.Coprime 4 := by rw [Nat.Coprime, hsol4.gcd_eq]; decide
    have hcr : sol.val.Coprime r := by
      rw [Nat.Coprime, sol.property.1.gcd_eq]; exact hr_cop2.symm
    have hcS : sol.val.Coprime (∏ s ∈ S, s) := Nat.Coprime.prod_right fun s hs ↦ by
      have ⟨hsp, hs2⟩ := hS' s hs
      rw [Nat.Coprime, (hsolS s (Finset.mem_insert_of_mem hs)).gcd_eq]
      exact (hsp.coprime_iff_not_dvd.mpr fun hd ↦
        hs2 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp hd)).symm
    exact hc4.mul_right (hcr.mul_right hcS)

private lemma prime_pow_dvd_finset_lcm {p k : ℕ} (hp : p.Prime) {α : Type*}
    (s : Finset α) (f : α → ℕ) (hf : ∀ a ∈ s, f a ≠ 0) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ s.lcm f) : ∃ a ∈ s, p ^ k ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have := Nat.le_of_dvd Nat.one_pos hdvd
    have := one_lt_pow₀ hp.one_lt (by omega : k ≠ 0)
    omega
  | @insert a s _ ih =>
    rw [Finset.lcm_insert] at hdvd
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : s.lcm f ≠ 0 := fun h0 ↦ by
      rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨b, hbs, hb0⟩
      exact hf b (Finset.mem_insert_of_mem hbs) hb0
    have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hs0)).mp hdvd
    rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply] at hfac
    rcases le_max_iff.mp hfac with hfa | hfs
    · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization ha0).mpr hfa⟩
    · obtain ⟨b, hbs, hbd⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        ((hp.pow_dvd_iff_le_factorization hs0).mpr hfs)
      exact ⟨b, Finset.mem_insert_of_mem hbs, hbd⟩

/-- If every prime $q \in \mathcal{Q}$ satisfies $q \equiv c \pmod{W_M}$ where
$W_M = 4 \prod_{r \in \mathrm{primeFactors}(\varphi(M)) \setminus \{2\}} r$, $c \equiv 3 \pmod 4$,
and $c \equiv 2 \pmod r$ for each odd prime $r \mid \varphi(M)$, then
$\gcd(\mathrm{lcm}_{q \in \mathcal{Q}}(q - 1), \varphi(M)) \mid 2$. -/
theorem gcd_lcm_sub_one_totient_dvd_two {M c : ℕ} (hM : 1 ≤ M) (hc4 : c ≡ 3 [MOD 4])
    (hcr : ∀ r ∈ M.totient.primeFactors.erase 2, c ≡ 2 [MOD r])
    {calQ : Finset ℕ}
    (hQ : ∀ q ∈ calQ, q.Prime ∧
      q ≡ c [MOD 4 * ∏ r ∈ M.totient.primeFactors.erase 2, r]) :
    Nat.gcd (calQ.lcm fun q ↦ q - 1) M.totient ∣ 2 := by
  set lam := calQ.lcm fun q ↦ q - 1
  set g := Nat.gcd lam M.totient
  have hphi_pos : 0 < M.totient := Nat.totient_pos.mpr (by omega)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right lam hphi_pos
  have hQnz : ∀ q ∈ calQ, q - 1 ≠ 0 := fun q hq ↦ by have := (hQ q hq).1.two_le; omega
  have hno_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ g := by
    intro p hp hp2 hpg
    have hp_mem : p ∈ M.totient.primeFactors.erase 2 := Finset.mem_erase.mpr
      ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by omega⟩⟩
    obtain ⟨q, hqQ, hpq⟩ := prime_pow_dvd_finset_lcm (k := 1) hp calQ _ hQnz le_rfl
      (by simpa using hpg.trans (Nat.gcd_dvd_left _ _))
    rw [pow_one] at hpq
    have hq_mod : q ≡ 2 [MOD p] :=
      ((hQ q hqQ).2.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp_mem) 4)).trans
        (hcr p hp_mem)
    have hq1 : q ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (hQ q hqQ).1.one_lt.le).mpr hpq).symm
    exact hp.not_dvd_one
      ((Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).mp (hq_mod.symm.trans hq1).symm)
  have hno4 : ¬ 4 ∣ g := by
    intro h4g
    obtain ⟨q, hqQ, h4q⟩ := prime_pow_dvd_finset_lcm (k := 2) Nat.prime_two calQ _ hQnz
      (by norm_num) (by simpa using h4g.trans (Nat.gcd_dvd_left _ _))
    have h4q' : 4 ∣ q - 1 := by simpa using h4q
    have hq_mod : q ≡ 3 [MOD 4] := ((hQ q hqQ).2.of_dvd (dvd_mul_right 4 _)).trans hc4
    have hq1 : q ≡ 1 [MOD 4] := ((Nat.modEq_iff_dvd' (hQ q hqQ).1.one_lt.le).mpr h4q').symm
    have : 3 % 4 = 1 % 4 := hq_mod.symm.trans hq1
    omega
  by_cases h2g : 2 ∣ g
  · rcases h2g with ⟨k, hk⟩
    have hk1 : k = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hne
      by_cases hp2 : p = 2
      · subst hp2; rcases hpk with ⟨m, rfl⟩; exact hno4 ⟨m, by omega⟩
      · exact hno_odd p hp hp2 (hpk.trans ⟨2, by omega⟩)
    rw [hk, hk1, mul_one]
  · have hg1 : g = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      by_cases hp2 : p = 2
      · exact h2g (hp2 ▸ hpg)
      · exact hno_odd p hp hp2 hpg
    rw [hg1]; exact one_dvd 2

private lemma prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {m : ℕ}
    (hs : ∀ q ∈ s, q.Prime) (hd : ∀ q ∈ s, q ∣ m) : (∏ q ∈ s, q) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hcop : q.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes (hs q (Finset.mem_insert_self q s))
        (hs r (Finset.mem_insert_of_mem hr))).mpr fun heq ↦ hqs (heq ▸ hr)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd q (Finset.mem_insert_self q s))
      (ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ hd r (Finset.mem_insert_of_mem hr)))

/-- For any finite set $\mathcal{Q}$ of primes and any unit $u$ modulo
$\prod_{q \in \mathcal{Q}} q$, raising $u$ to the exponent
$\mathrm{lcm}_{q \in \mathcal{Q}}(q - 1)$ yields $1$. -/
theorem zmod_units_pow_lcm_eq_one {calQ : Finset ℕ} (hQ : ∀ q ∈ calQ, q.Prime)
    (u : (ZMod (∏ q ∈ calQ, q))ˣ) :
    u ^ (calQ.lcm fun q ↦ q - 1) = 1 := by
  let L := ∏ q ∈ calQ, q
  let lam := calQ.lcm fun q ↦ q - 1
  have hL_pos : 0 < L := Finset.prod_pos fun q hq ↦ (hQ q hq).pos
  have : NeZero L := ⟨by omega⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  change (u : ZMod L) ^ lam = 1
  let n := (u : ZMod L).val
  have hn_cast : (n : ZMod L) = (u : ZMod L) := ZMod.natCast_zmod_val (u : ZMod L)
  rw [← hn_cast, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod L), ZMod.natCast_eq_natCast_iff]
  have hn_cop : n.Coprime L := ZMod.val_coe_unit_coprime u
  by_cases hL1 : L = 1
  · change n ^ lam ≡ 1 [MOD L]; rw [hL1]; exact Nat.modEq_one
  have h1le : 1 ≤ n ^ lam := by
    by_cases hlam0 : lam = 0
    · simp [hlam0]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        rw [hn0, Nat.coprime_zero_left] at hn_cop; exact hL1 hn_cop
      exact Nat.one_le_pow lam n hn_pos
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' h1le]
  refine prod_primes_dvd_of_forall_dvd hQ fun q hq ↦ ?_
  have hflt : n ^ (q - 1) ≡ 1 [MOD q] := by
    rw [← Nat.totient_prime (hQ q hq)]
    exact Nat.ModEq.pow_totient (hn_cop.coprime_dvd_right (Finset.dvd_prod_of_mem _ hq))
  have hq_dvd : q - 1 ∣ lam := Finset.dvd_lcm hq
  rcases hq_dvd with ⟨k, hk⟩
  have hpow : n ^ lam ≡ 1 [MOD q] := by rw [hk, pow_mul]; simpa [one_pow] using hflt.pow k
  exact (Nat.modEq_iff_dvd' h1le).mp hpow.symm

private lemma exists_mul_modEq_two_of_gcd_dvd_two {e₁ e₂ : ℕ} (he₂ : 1 ≤ e₂)
    (hg : Nat.gcd e₁ e₂ ∣ 2) :
    ∃ m : ℕ, e₁ ∣ m ∧ m ≡ 2 [MOD e₂] := by
  rcases hg with ⟨c, hc⟩
  set x : ℤ := (c : ℤ) * Nat.gcdA e₁ e₂
  set y : ℤ := (c : ℤ) * Nat.gcdB e₁ e₂
  have hbez : (e₁ : ℤ) * x + (e₂ : ℤ) * y = 2 := by
    have h0 := Nat.gcd_eq_gcd_ab e₁ e₂
    calc (e₁ : ℤ) * x + (e₂ : ℤ) * y
      _ = (c : ℤ) * ((e₁ : ℤ) * Nat.gcdA e₁ e₂ + (e₂ : ℤ) * Nat.gcdB e₁ e₂) := by ring
      _ = (Nat.gcd e₁ e₂ * c : ℕ) := by rw [← h0]; push_cast; ring
      _ = 2 := by rw [← hc]; norm_num
  set k : ℕ := (x % (e₂ : ℤ)).toNat
  have hk_cast : (k : ℤ) = x % (e₂ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
  refine ⟨e₁ * k, dvd_mul_right e₁ k, ?_⟩
  rw [← Int.natCast_modEq_iff]
  have hxk : (k : ℤ) ≡ x [ZMOD (e₂ : ℤ)] := hk_cast ▸ Int.mod_modEq x (e₂ : ℤ)
  have hsub : (e₁ : ℤ) * x ≡ 2 [ZMOD (e₂ : ℤ)] := Int.modEq_iff_dvd.mpr ⟨y, by linarith⟩
  simpa [Nat.cast_mul] using (hxk.mul_left (e₁ : ℤ)).trans hsub

/-- **Matomäki's Quadratic-Residue Subgroup Trick**: in a nontrivial finite abelian product group
$G_1 \times G_2$ with exponents dividing $e_1, e_2$ satisfying $\gcd(e_1, e_2) \mid 2$, if a
family $f : P \to G_1 \times G_2$ of size $|P| \ge B_{\mathrm{BS}}(G_1 \times G_2)$ has constant
second coordinate $u_2$, then there exists a nonempty subset $S_0 \subseteq P$ of size at most
$B_{\mathrm{BS}}(G_1 \times G_2)$ whose product is $(1, u_2^2)$. -/
theorem exists_mul_subproduct_modEq_one_and_sq
    {G₁ G₂ : Type*} [CommGroup G₁] [Fintype G₁] [CommGroup G₂] [Fintype G₂]
    [Nontrivial (G₁ × G₂)] {α : Type*} (P : Finset α) (f : α → G₁ × G₂) {u₂ : G₂}
    {e₁ e₂ : ℕ} (he₂ : 1 ≤ e₂) (hg : Nat.gcd e₁ e₂ ∣ 2)
    (h1 : ∀ x : G₁, x ^ e₁ = 1) (h2 : ∀ y : G₂, y ^ e₂ = 1)
    (hf2 : ∀ p ∈ P, (f p).2 = u₂)
    (hcard : CommGroup.bakerSchmidtBound (G₁ × G₂) ≤ P.card) :
    ∃ S₀ ⊆ P, S₀.Nonempty ∧ S₀.card ≤ CommGroup.bakerSchmidtBound (G₁ × G₂) ∧
      ∏ p ∈ S₀, f p = (1, u₂ ^ 2) := by
  classical
  have hB_pos : 1 ≤ CommGroup.bakerSchmidtBound (G₁ × G₂) :=
    CommGroup.one_le_bakerSchmidtBound (G₁ × G₂)
  by_cases hex : ∃ p ∈ P, f p = 1
  · rcases hex with ⟨p₀, hp₀P, hp₀1⟩
    have hu₂ : u₂ = 1 := by rw [← hf2 p₀ hp₀P, hp₀1]; rfl
    refine ⟨{p₀}, Finset.singleton_subset_iff.mpr hp₀P, Finset.singleton_nonempty p₀,
      by simpa using hB_pos, by rw [Finset.prod_singleton, hp₀1, hu₂, one_pow]; rfl⟩
  · push Not at hex
    obtain ⟨P₀, hP₀P, hP₀card⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨H, _, hHrep⟩ := CommGroup.exists_nontrivial_subgroup_subset_nonemptySubprodSet P₀ f
      (hP₀card.symm ▸ hB_pos) (fun p hp ↦ hex p (hP₀P hp)) (le_of_eq hP₀card.symm)
    obtain ⟨⟨h₁, hh₁H⟩, -⟩ := exists_ne (1 : H)
    obtain ⟨J₁, hJ₁P₀, ⟨p₁, hp₁J₁⟩, hJ₁H, -⟩ := hHrep h₁ hh₁H
    obtain ⟨m, hm1, hm2⟩ := exists_mul_modEq_two_of_gcd_dvd_two he₂ hg
    have hpow_eq : (f p₁) ^ m = (1, u₂ ^ 2) := by
      apply Prod.ext
      · change (f p₁).1 ^ m = 1
        rcases hm1 with ⟨k, rfl⟩; rw [pow_mul, h1, one_pow]
      · change (f p₁).2 ^ m = u₂ ^ 2
        rw [hf2 p₁ (hP₀P (hJ₁P₀ hp₁J₁))]
        have hmod : ∀ n : ℕ, u₂ ^ n = u₂ ^ (n % e₂) := fun n ↦ by
          conv_lhs => rw [← Nat.div_add_mod n e₂]
          rw [pow_add, pow_mul, h2, one_pow, one_mul]
        rw [hmod m, hm2, ← hmod 2]
    obtain ⟨S₀, hS₀P₀, hS₀ne, -, hS₀prod⟩ :=
      hHrep (1, u₂ ^ 2) (hpow_eq ▸ H.pow_mem (hJ₁H p₁ hp₁J₁) m)
    exact ⟨S₀, hS₀P₀.trans hP₀P, hS₀ne, (Finset.card_le_card hS₀P₀).trans_eq hP₀card, hS₀prod⟩

/-! ### Section 2: Combinatorial, Sieve, and Carmichael Assembly Helpers -/

/-- For $s \le r \le N$, the binomial inequality
$N^s \binom{N - s}{r - s} \le r^s \binom{N}{r}$ holds. -/
theorem pow_mul_choose_sub_le {N r s : ℕ} (hsr : s ≤ r) (hrN : r ≤ N) :
    N ^ s * (N - s).choose (r - s) ≤ r ^ s * N.choose r := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsr' : s ≤ r := by omega
    have hstep : N * (N - (s + 1)).choose (r - (s + 1)) ≤ r * (N - s).choose (r - s) := by
      have hEq1 : (N - s) * (N - (s + 1)).choose (r - (s + 1)) =
          (r - s) * (N - s).choose (r - s) := by
        have h1 : N - s = (N - (s + 1)) + 1 := by omega
        have h2 : r - s = (r - (s + 1)) + 1 := by omega
        conv_lhs => rw [h1]
        conv_rhs => rw [h1, h2]
        rw [Nat.add_one_mul_choose_eq, mul_comm]
      have hEq2 : N * (r - s) ≤ r * (N - s) := by
        have : s * r ≤ s * N := Nat.mul_le_mul_left s hrN
        zify [hsr', hrN, show s ≤ N by omega]; nlinarith
      have hmul : (N - s) * (N * (N - (s + 1)).choose (r - (s + 1))) ≤
          (N - s) * (r * (N - s).choose (r - s)) := by
        calc _ = N * ((N - s) * (N - (s + 1)).choose (r - (s + 1))) := by ring
          _ = (N * (r - s)) * (N - s).choose (r - s) := by rw [hEq1]; ring
          _ ≤ (r * (N - s)) * (N - s).choose (r - s) := Nat.mul_le_mul_right _ hEq2
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc N ^ (s + 1) * (N - (s + 1)).choose (r - (s + 1))
      _ = N ^ s * (N * (N - (s + 1)).choose (r - (s + 1))) := by ring
      _ ≤ N ^ s * (r * (N - s).choose (r - s)) := Nat.mul_le_mul_left _ hstep
      _ = r * (N ^ s * (N - s).choose (r - s)) := by ring
      _ ≤ r * (r ^ s * N.choose r) := Nat.mul_le_mul_left _ (ih hsr')
      _ = r ^ (s + 1) * N.choose r := by ring

/-- If every prime $q \in \mathcal{Q}$ satisfies $q \le Y$ and $q - 1$ is $y$-smooth (with
$1 \le Y$ and $1 < y$), then
$\mathrm{lcm}_{q \in \mathcal{Q}}(q - 1) \le \exp(9 (y / \log y) \log Y)$. -/
theorem lcm_sub_one_le_exp {calQ : Finset ℕ} {Y y : ℝ} (hY : 1 ≤ Y) (hy : 1 < y)
    (hQ : ∀ q ∈ calQ, q.Prime ∧ (q : ℝ) ≤ Y ∧ ∀ p ∈ (q - 1).primeFactors, (p : ℝ) ≤ y) :
    ((calQ.lcm fun q ↦ q - 1 : ℕ) : ℝ) ≤ Real.exp (9 * (y / Real.log y) * Real.log Y) := by
  set lam := calQ.lcm fun q ↦ q - 1
  have hQnz : ∀ q ∈ calQ, q - 1 ≠ 0 := fun q hq ↦ by have := (hQ q hq).1.two_le; omega
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨q, hq, hq0⟩; exact hQnz q hq hq0
  have hsub : lam.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨q, hqQ, hpq⟩ := prime_pow_dvd_finset_lcm (k := 1) hp.1 calQ _ hQnz le_rfl
      (by simpa using hp.2.1)
    rw [pow_one] at hpq
    have hpy := (hQ q hqQ).2.2 p (Nat.mem_primeFactors.mpr ⟨hp.1, hpq, hQnz q hqQ⟩)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpy, hp.1⟩
  have hpow_le : ∀ p ∈ lam.primeFactors, ((p ^ lam.factorization p : ℕ) : ℝ) ≤ Y := fun p hp ↦ by
    have hk : 1 ≤ lam.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp))
    obtain ⟨q, hqQ, hqd⟩ := prime_pow_dvd_finset_lcm (Nat.prime_of_mem_primeFactors hp) calQ _ hQnz
      hk (Nat.ordProj_dvd lam p)
    exact (Nat.cast_le.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero (hQnz q hqQ)) hqd).trans
      (Nat.sub_le q 1))).trans (hQ q hqQ).2.1
  have hlam_le_pow : (lam : ℝ) ≤ Y ^ lam.primeFactors.card := by
    have hnat : ∏ p ∈ lam.primeFactors, p ^ lam.factorization p = lam := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hlam_ne
    calc (lam : ℝ) = ∏ p ∈ lam.primeFactors, ((p ^ lam.factorization p : ℕ) : ℝ) := by
          conv_lhs => rw [← hnat]
          rw [Nat.cast_prod]
      _ ≤ ∏ _p ∈ lam.primeFactors, Y := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hpow_le
      _ = Y ^ lam.primeFactors.card := by simp
  have hpi : ((Nat.primesLE ⌊y⌋₊).card : ℝ) ≤ 9 * (y / Real.log y) := by
    have hy1 : ((1 : ℕ) : ℝ) < y := by simpa using hy
    have h1 := Nat.primeCountingMod_le_nine_mul_div (n := 1) le_rfl 0 hy1
    have heq : Nat.primeCountingMod y 1 0 = (Nat.primesLE ⌊y⌋₊).card := by
      rw [Nat.primeCountingMod_def]; congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE, Int.modEq_iff_dvd,
        Nat.cast_one, one_dvd, and_true]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨h2, hp⟩, fun ⟨h2, hp⟩ ↦ ⟨⟨hp.one_lt.le, h2⟩, hp⟩⟩
    simpa [heq, Nat.totient_one] using h1
  have hcard_le : (lam.primeFactors.card : ℝ) ≤ 9 * (y / Real.log y) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hpi
  calc (lam : ℝ) ≤ Y ^ lam.primeFactors.card := hlam_le_pow
    _ = Real.exp ((lam.primeFactors.card : ℝ) * Real.log Y) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
    _ ≤ Real.exp (9 * (y / Real.log y) * Real.log Y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard_le (Real.log_nonneg hY))

private lemma sum_inv_sub_one_le_mertens {calQ : Finset ℕ} {Y : ℝ}
    (hY : Real.exp 2 ≤ Y) (hZ : 2 ≤ Y / (Real.log Y) ^ 2)
    (hQ : ∀ q ∈ calQ, q.Prime ∧ Y / (Real.log Y) ^ 2 < (q : ℝ) ∧ (q : ℝ) ≤ Y) :
    (∑ q ∈ calQ, (1 / ((q - 1 : ℕ) : ℝ))) ≤
      2 * (Real.log (Real.log Y / Real.log (Y / (Real.log Y) ^ 2)) +
        15 / Real.log Y + 15 / Real.log (Y / (Real.log Y) ^ 2)) := by
  let Z := Y / (Real.log Y) ^ 2
  have hY2 : 2 ≤ Y := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hY
  have hlogY : 2 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 2) hY; rwa [Real.log_exp] at this
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hZ_le_Y : Z ≤ Y := by
    dsimp only [Z]; have hsq : 1 ≤ Real.log Y ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith [hY2, hsq]
  have hsub : calQ ⊆ Nat.primesLE ⌊Y⌋₊ \ Nat.primesLE ⌊Z⌋₊ := fun q hq ↦ by
    obtain ⟨hqp, hqZ, hqY⟩ := hQ q hq
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨⟨Nat.le_floor hqY, hqp⟩, fun ⟨hle, _⟩ ↦ ?_⟩
    linarith [(Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))]
  have hsum_inv : (∑ q ∈ calQ, (1 / ((q - 1 : ℕ) : ℝ))) ≤ 2 * ∑ q ∈ calQ, (1 / (q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq2 : 2 ≤ q := (hQ q hq).1.two_le
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - 1)
    rw [mul_one_div, div_le_div_iff₀ hq1_pos (by positivity)]
    have : (q : ℝ) ≤ 2 * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ 2 * (q - 1))
    linarith
  have hprimes_sub : Nat.primesLE ⌊Z⌋₊ ⊆ Nat.primesLE ⌊Y⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono hZ_le_Y), hp.2⟩
  have hsum_mert : (∑ q ∈ calQ, (1 / (q : ℝ))) ≤
      EulerProduct.mertensSecondSum Y - EulerProduct.mertensSecondSum Z := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
      ← Finset.sum_sdiff_eq_sub hprimes_sub]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hmY := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hY2)
  have hmZ := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hZ)
  have hdiff : EulerProduct.mertensSecondSum Y - EulerProduct.mertensSecondSum Z ≤
      Real.log (Real.log Y / Real.log Z) + 15 / Real.log Y + 15 / Real.log Z := by
    rw [Real.log_div (by linarith) hlogZ_pos.ne']; linarith [hmY.2, hmZ.1]
  linarith [hsum_inv, hsum_mert, hdiff]

private lemma totient_mul_prime_ge {n q : ℕ} (hq : q.Prime) :
    n.totient * (q - 1) ≤ (n * q).totient := by
  rw [mul_comm n q]
  by_cases hdvd : q ∣ n
  · rw [Nat.totient_mul_of_dvd hdvd, mul_comm q n.totient]
    exact Nat.mul_le_mul_left n.totient (Nat.sub_le q 1)
  · rw [Nat.totient_mul_of_prime_of_not_dvd hq hdvd, mul_comm]

/-- Given a family of good prime subsets $S \subseteq \mathcal{Q}$ satisfying prime-distribution
lower bounds modulo $M \prod_{q \in S} q$ together with Brun–Titchmarsh and Mertens bounds, there
exists a positive integer $k$ coprime to $L = \prod_{q \in \mathcal{Q}} q$ and a large set of
primes $\mathcal{P} \subseteq (Y, x]$ with $p \equiv b \pmod M$, $k \mid p - 1$, and
$p - 1 \mid k L$. -/
theorem exists_coprime_prime_subset_of_good_subsets
    {M b : ℕ} (hM : 1 ≤ M) (hb : b.Coprime M)
    {calQ : Finset ℕ} {Y x B : ℝ}
    (hY : Real.exp 2 ≤ Y) (hZ : 2 ≤ Y / (Real.log Y) ^ 2) (hx : Real.exp 2 ≤ x)
    (hB1 : B < 1)
    (hQ : ∀ q ∈ calQ, q.Prime ∧ Y / (Real.log Y) ^ 2 < (q : ℝ) ∧ (q : ℝ) ≤ Y ∧ M < q)
    {goodSubsets : Finset (Finset ℕ)}
    (hgood_sub : ∀ S ∈ goodSubsets, S ⊆ calQ)
    (hd_upper : ∀ S ∈ goodSubsets, ((M * ∏ q ∈ S, q : ℕ) : ℝ) ≤ x ^ B)
    (hd_lower : ∀ S ∈ goodSubsets, x ^ (B - 1 / 10000 : ℝ) ≤ ((∏ q ∈ S, q : ℕ) : ℝ))
    (hprim_lb : ∀ S ∈ goodSubsets, ∀ c : ℕ, c.Coprime (M * ∏ q ∈ S, q) →
      x / (2 * ((M * ∏ q ∈ S, q).totient : ℝ) * Real.log x) ≤
        (Nat.primeCountingMod x (M * ∏ q ∈ S, q) c : ℝ))
    (hY_small : Y ≤ x / (8 * x ^ B * Real.log x))
    (hxBY : x ^ B * Y ≤ x ^ (4 / 10 : ℝ))
    (hmert_small : 15 * (2 * (Real.log (Real.log Y / Real.log (Y / (Real.log Y) ^ 2)) +
      15 / Real.log Y + 15 / Real.log (Y / (Real.log Y) ^ 2))) ≤ 1 / 8) :
    ∃ k : ℕ, 1 ≤ k ∧ k.Coprime (∏ q ∈ calQ, q) ∧
      ∃ calP : Finset ℕ,
        (∀ p ∈ calP, p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD M] ∧
          k ∣ p - 1 ∧ p - 1 ∣ k * ∏ q ∈ calQ, q) ∧
        (goodSubsets.card : ℝ) / (4 * Real.log x * x ^ (1 / 10000 : ℝ)) ≤ (calP.card : ℝ) := by
  classical
  let L := ∏ q ∈ calQ, q
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx
  have hx1 : 1 < x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hML : M.Coprime L := Nat.Coprime.prod_right fun q hq ↦
    ((hQ q hq).1.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; linarith [(hQ q hq).2.2.2]).symm
  have hsum_q : (∑ q ∈ calQ, (1 / ((q - 1 : ℕ) : ℝ))) ≤ 1 / 120 := by
    have := sum_inv_sub_one_le_mertens hY hZ
      fun q hq ↦ ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1⟩
    linarith
  let calP_S : Finset ℕ → Finset ℕ := fun S ↦
    (Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ p.Prime ∧ Y < (p : ℝ) ∧ p ≡ b [MOD M] ∧
      (∏ q ∈ S, q) ∣ p - 1 ∧ ∀ q ∈ calQ, ¬ (∏ q' ∈ S, q') * q ∣ p - 1
  have hPS_lb : ∀ S ∈ goodSubsets, x / (4 * x ^ B * Real.log x) ≤ ((calP_S S).card : ℝ) := by
    intro S hS
    let dS := ∏ q ∈ S, q
    have hdS_pos : 0 < dS := Finset.prod_pos fun q hq ↦ (hQ q (hgood_sub S hS hq)).1.pos
    have hMdS : M.Coprime dS := hML.coprime_dvd_right (Finset.prod_dvd_prod_of_subset S calQ id
      (hgood_sub S hS))
    let sol := Nat.chineseRemainder hMdS b 1
    have hcS_cop : sol.val.Coprime (M * dS) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, sol.property.1.gcd_eq]; exact hb.gcd_eq_one
      · rw [Nat.Coprime, sol.property.2.gcd_eq]; simp
    let allP := (Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦
      p.Prime ∧ (p : ℤ) ≡ (sol.val : ℤ) [ZMOD ((M * dS : ℕ) : ℤ)]
    have hlb : (1 / 2 : ℝ) * (x / (((M * dS).totient : ℝ) * Real.log x)) ≤ (allP.card : ℝ) := by
      have h0 := hprim_lb S hS sol.val hcS_cop
      rw [Nat.primeCountingMod_def] at h0; convert h0 using 1; ring
    let badQ : ℕ → Finset ℕ := fun q ↦
      (Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ b [MOD M] ∧ dS * q ∣ p - 1
    have hcover : allP ⊆ calP_S S ∪ (Finset.Icc 1 ⌊Y⌋₊ ∪ calQ.biUnion badQ) := by
      intro p hp
      simp only [allP, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpmod : p ≡ sol.val [MOD M * dS] := Int.natCast_modEq_iff.mp hp.2.2
      have hpM : p ≡ b [MOD M] := (hpmod.of_dvd (dvd_mul_right M dS)).trans sol.property.1
      have hpd : dS ∣ p - 1 := (Nat.modEq_iff_dvd' hp.2.1.one_lt.le).mp
        ((hpmod.of_dvd (dvd_mul_left dS M)).trans sol.property.2).symm
      rw [Finset.mem_union]
      by_cases hpY : Y < (p : ℝ)
      · by_cases hnoq : ∀ q ∈ calQ, ¬ dS * q ∣ p - 1
        · exact Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr hp.1, hp.2.1, hpY, hpM, hpd, hnoq⟩)
        · push Not at hnoq; rcases hnoq with ⟨q, hqQ, hqd⟩
          exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨q, hqQ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp.1, hp.2.1, hpM, hqd⟩⟩))
      · push Not at hpY
        exact Or.inr (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hp.1.1, Nat.le_floor hpY⟩))
    have hphi_pos : (0 : ℝ) < ((M * dS).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (by omega) hdS_pos)
    have hphi_le : ((M * dS).totient : ℝ) ≤ x ^ B :=
      (Nat.cast_le.mpr (Nat.totient_le (M * dS))).trans (hd_upper S hS)
    have hbad_bound : ∀ q ∈ calQ, ((badQ q).card : ℝ) ≤
        15 * (x / (((M * dS).totient : ℝ) * Real.log x)) * (1 / ((q - 1 : ℕ) : ℝ)) := by
      intro q hqQ
      have hqp : q.Prime := (hQ q hqQ).1
      have hMdSq : M.Coprime (dS * q) :=
        hMdS.mul_right (hML.coprime_dvd_right (Finset.dvd_prod_of_mem _ hqQ))
      let solq := Nat.chineseRemainder hMdSq b 1
      have hcard_le : (badQ q).card ≤ Nat.primeCountingMod x (M * (dS * q)) solq.val := by
        rw [Nat.primeCountingMod_def]
        refine Finset.card_le_card fun p hp ↦ ?_
        simp only [badQ, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        refine ⟨hp.1, hp.2.1, Int.natCast_modEq_iff.mpr
          ((Nat.modEq_and_modEq_iff_modEq_mul hMdSq).mp ⟨hp.2.2.1.trans solq.property.1.symm,
            ((Nat.modEq_iff_dvd' hp.2.1.one_lt.le).mpr hp.2.2.2).symm.trans solq.property.2.symm⟩)⟩
      have hmod_le : ((M * (dS * q) : ℕ) : ℝ) ≤ x ^ (4 / 10 : ℝ) := by
        calc ((M * (dS * q) : ℕ) : ℝ) = ((M * dS : ℕ) : ℝ) * (q : ℝ) := by push_cast; ring
          _ ≤ x ^ B * Y :=
              mul_le_mul (hd_upper S hS) (hQ q hqQ).2.2.1 (by positivity) (by positivity)
          _ ≤ x ^ (4 / 10 : ℝ) := hxBY
      have hmod_lt : ((M * (dS * q) : ℕ) : ℝ) < x := hmod_le.trans_lt <| by
        simpa [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num : (4 / 10 : ℝ) < 1)
      have hbt := Nat.primeCountingMod_le_nine_mul_div (n := M * (dS * q))
        (Nat.mul_pos (by omega) (Nat.mul_pos hdS_pos hqp.pos)) solq.val hmod_lt
      have hmod_pos : (0 : ℝ) < ((M * (dS * q) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega) (Nat.mul_pos hdS_pos hqp.pos)
      have hlog_div : (3 / 5 : ℝ) * Real.log x ≤ Real.log (x / ((M * (dS * q) : ℕ) : ℝ)) := by
        have hdiv : x ^ (3 / 5 : ℝ) ≤ x / ((M * (dS * q) : ℕ) : ℝ) := by
          rw [le_div_iff₀ hmod_pos]
          calc _ ≤ x ^ (3 / 5 : ℝ) * x ^ (4 / 10 : ℝ) :=
                mul_le_mul_of_nonneg_left hmod_le (by positivity)
            _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
        have := Real.log_le_log (by positivity) hdiv; rwa [Real.log_rpow hx_pos] at this
      have htot_ge : ((M * dS).totient : ℝ) * ((q - 1 : ℕ) : ℝ) ≤
          ((M * (dS * q)).totient : ℝ) := by
        rw [← mul_assoc]; exact_mod_cast totient_mul_prime_ge hqp
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := hqp.two_le; omega : 1 ≤ q - 1)
      have hden := mul_le_mul htot_ge hlog_div (by positivity) (by positivity)
      refine ((Nat.cast_le.mpr hcard_le).trans hbt).trans ?_
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx_pos.le (by positivity) hden)
        (by norm_num : (0 : ℝ) ≤ 9)).trans_eq ?_
      field_simp; ring
    have hcard_union : (allP.card : ℝ) ≤ ((calP_S S).card : ℝ) +
        ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) + ∑ q ∈ calQ, ((badQ q).card : ℝ) := by
      have h1 : allP.card ≤ (calP_S S).card +
          ((Finset.Icc 1 ⌊Y⌋₊).card + ∑ q ∈ calQ, (badQ q).card) :=
        (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left Finset.card_biUnion_le _)) _))
      have h1r : (allP.card : ℝ) ≤ ((calP_S S).card : ℝ) +
          (((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) + ∑ q ∈ calQ, ((badQ q).card : ℝ)) := by
        exact_mod_cast h1
      linarith
    have hsmall_le : ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) ≤
        (1 / 8 : ℝ) * (x / (((M * dS).totient : ℝ) * Real.log x)) := by
      have hsc : ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) ≤ Y := by
        simpa using Nat.floor_le ((Real.exp_pos 2).trans_le hY).le
      refine (hsc.trans hY_small).trans ?_
      rw [show (1 / 8 : ℝ) * (x / (((M * dS).totient : ℝ) * Real.log x)) =
        x / (8 * ((M * dS).totient : ℝ) * Real.log x) by ring]
      exact div_le_div_of_nonneg_left hx_pos.le (by positivity) (by nlinarith [hphi_le, hlogx_pos])
    have hbad_sum : (∑ q ∈ calQ, ((badQ q).card : ℝ)) ≤
        (1 / 8 : ℝ) * (x / (((M * dS).totient : ℝ) * Real.log x)) := by
      calc _ ≤ 15 * (x / (((M * dS).totient : ℝ) * Real.log x)) *
            ∑ q ∈ calQ, (1 / ((q - 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hbad_bound
        _ ≤ 15 * (x / (((M * dS).totient : ℝ) * Real.log x)) * (1 / 120) :=
            mul_le_mul_of_nonneg_left hsum_q (by positivity)
        _ = (1 / 8 : ℝ) * (x / (((M * dS).totient : ℝ) * Real.log x)) := by ring
    have hquarter : x / (4 * x ^ B * Real.log x) ≤
        (1 / 4 : ℝ) * (x / (((M * dS).totient : ℝ) * Real.log x)) := by
      rw [show (1 / 4 : ℝ) * (x / (((M * dS).totient : ℝ) * Real.log x)) =
        x / (4 * ((M * dS).totient : ℝ) * Real.log x) by ring]
      exact div_le_div_of_nonneg_left hx_pos.le (by positivity) (by nlinarith [hphi_le, hlogx_pos])
    linarith [hlb, hcard_union, hsmall_le, hbad_sum, hquarter]
  let Kmax := ⌊x ^ (1 - B + 1 / 10000 : ℝ)⌋₊
  let calK := (Finset.Icc 1 Kmax).filter fun k ↦ k.Coprime L
  have hK_ne : calK.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,
    Nat.le_floor <| by
      simpa using Real.one_le_rpow hx1.le (by linarith : (0 : ℝ) ≤ 1 - B + 1 / 10000)⟩,
    Nat.coprime_one_left L⟩⟩
  let calP : ℕ → Finset ℕ := fun k ↦ (Finset.Icc 1 ⌊x⌋₊).filter fun p ↦
    p.Prime ∧ Y < (p : ℝ) ∧ p ≡ b [MOD M] ∧ k ∣ p - 1 ∧ p - 1 ∣ k * L
  have hsum_le : ∑ S ∈ goodSubsets, (calP_S S).card ≤ ∑ k ∈ calK, (calP k).card := by
    rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun sp : (S : Finset ℕ) × ℕ ↦ (⟨(sp.2 - 1) / ∏ q ∈ sp.1, q, sp.2⟩ : (k : ℕ) × ℕ)) ?_ ?_
    · intro ⟨S, p⟩ hsp
      simp only [Finset.mem_coe, Finset.mem_sigma] at hsp ⊢
      obtain ⟨hS, hp⟩ := hsp
      simp only [calP_S, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp1, hpx⟩, hpp, hpY, hpM, hpd, hnoq⟩ := hp
      let dS := ∏ q ∈ S, q; let k := (p - 1) / dS
      have hkd : dS * k = p - 1 := Nat.mul_div_cancel' hpd
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
        have := hpp.two_le; rw [hk0, mul_zero] at hkd; omega
      have hk_le : k ≤ Kmax := Nat.le_floor <| by
        have hdS_pos : (0 : ℝ) < (dS : ℝ) := by
          exact_mod_cast Finset.prod_pos fun q hq ↦ (hQ q (hgood_sub S hS hq)).1.pos
        have hp_le_x : ((p - 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.sub_le p 1)).trans
          ((Nat.cast_le.mpr hpx).trans (Nat.floor_le hx_pos.le))
        have hk_div : (k : ℝ) ≤ x / (dS : ℝ) := by
          rw [le_div_iff₀ hdS_pos, mul_comm]; exact_mod_cast hkd.symm ▸ hp_le_x
        calc (k : ℝ) ≤ x / (dS : ℝ) := hk_div
          _ ≤ x ^ (1 : ℝ) / x ^ (B - 1 / 10000 : ℝ) := by
              rw [Real.rpow_one]
              exact div_le_div_of_nonneg_left hx_pos.le (by positivity) (hd_lower S hS)
          _ = x ^ (1 - B + 1 / 10000 : ℝ) := by rw [← Real.rpow_sub hx_pos]; ring_nf
      have hkL : k.Coprime L := Nat.Coprime.prod_right fun q hqQ ↦
        ((hQ q hqQ).1.coprime_iff_not_dvd.mpr fun hqk ↦
          hnoq q hqQ (hkd ▸ Nat.mul_dvd_mul_left dS hqk)).symm
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hkL⟩, ?_⟩
      simp only [calP, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hp1, hpx⟩, hpp, hpY, hpM, ⟨dS, by rw [mul_comm, hkd]⟩, ?_⟩
      change p - 1 ∣ k * L; rw [show p - 1 = k * dS by rw [mul_comm, hkd]]
      exact Nat.mul_dvd_mul_left k (Finset.prod_dvd_prod_of_subset S calQ id (hgood_sub S hS))
    · intro ⟨S₁, p₁⟩ h₁ ⟨S₂, p₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma] at h₁ h₂
      have hp_eq : p₁ = p₂ := congrArg Sigma.snd heq; subst hp_eq
      have hk_eq : (p₁ - 1) / ∏ q ∈ S₁, q = (p₁ - 1) / ∏ q ∈ S₂, q := by
        simpa using congrArg Sigma.fst heq
      have hp1 := Finset.mem_filter.mp h₁.2; have hp2 := Finset.mem_filter.mp h₂.2
      have h1_mul := Nat.mul_div_cancel' hp1.2.2.2.2.1
      have h2_mul := Nat.mul_div_cancel' hp2.2.2.2.2.1
      have hk_pos : 0 < (p₁ - 1) / ∏ q ∈ S₁, q := Nat.pos_of_ne_zero fun h0 ↦ by
        have := hp1.2.1.two_le; rw [h0, mul_zero] at h1_mul; omega
      have hd_eq : ∏ q ∈ S₁, q = ∏ q ∈ S₂, q :=
        Nat.eq_of_mul_eq_mul_right hk_pos (h1_mul.trans (hk_eq ▸ h2_mul).symm)
      have hS_eq := eq_of_prod_prime_eq (fun q hq ↦ (hQ q (hgood_sub S₁ h₁.1 hq)).1)
        (fun q hq ↦ (hQ q (hgood_sub S₂ h₂.1 hq)).1) hd_eq
      subst hS_eq; rfl
  have hsum_lb : (goodSubsets.card : ℝ) * (x / (4 * x ^ B * Real.log x)) ≤
      ∑ k ∈ calK, ((calP k).card : ℝ) :=
    (by simpa using Finset.sum_le_sum hPS_lb : _ ≤ ∑ S ∈ goodSubsets, ((calP_S S).card : ℝ)).trans
      (by exact_mod_cast hsum_le)
  have hK_card_pos : (0 : ℝ) < (calK.card : ℝ) := by exact_mod_cast hK_ne.card_pos
  have hK_card_le : (calK.card : ℝ) ≤ x ^ (1 - B + 1 / 10000 : ℝ) := by
    have h1 : calK.card ≤ Kmax := by
      simpa using (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Nat.card_Icc 1 Kmax)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hex_k : ∃ k ∈ calK,
      (goodSubsets.card : ℝ) * (x / (4 * x ^ B * Real.log x)) / (calK.card : ℝ) ≤
        ((calP k).card : ℝ) := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hK_ne hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    rw [mul_div_cancel₀ _ hK_card_pos.ne'] at hlt; linarith
  obtain ⟨k, hkK, hklb⟩ := hex_k
  have hk_mem := Finset.mem_filter.mp hkK
  refine ⟨k, (Finset.mem_Icc.mp hk_mem.1).1, hk_mem.2, calP k, ?_, ?_⟩
  · intro p hp
    simp only [calP, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2.1, hp.2.2.1, (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx_pos.le),
      hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · refine le_trans ?_ hklb
    have hpow : x ^ B * x ^ (1 - B + 1 / 10000 : ℝ) = x * x ^ (1 / 10000 : ℝ) := by
      rw [← Real.rpow_add hx_pos, show B + (1 - B + 1 / 10000 : ℝ) = 1 + 1 / 10000 by ring,
        Real.rpow_add hx_pos, Real.rpow_one]
    have hratio : (goodSubsets.card : ℝ) / (4 * Real.log x * x ^ (1 / 10000 : ℝ)) =
        (goodSubsets.card : ℝ) * (x / (4 * x ^ B * Real.log x)) /
          x ^ (1 - B + 1 / 10000 : ℝ) := by
      have hne1 : x ^ B ≠ 0 := by positivity
      have hne2 : x ^ (1 - B + 1 / 10000 : ℝ) ≠ 0 := by positivity
      have hne4 : Real.log x ≠ 0 := hlogx_pos.ne'
      rw [div_eq_div_iff (by positivity) hne2]
      calc (goodSubsets.card : ℝ) * x ^ (1 - B + 1 / 10000 : ℝ)
        _ = (goodSubsets.card : ℝ) * (x * x ^ (1 / 10000 : ℝ) / x ^ B) := by
            rw [← hpow, mul_div_cancel_left₀ _ hne1]
        _ = _ := by field_simp
    rw [hratio]
    exact div_le_div_of_nonneg_left (by positivity) hK_card_pos hK_card_le

/-- Given a set of primes $\mathcal{Q} \le Y$ with $\gcd(\mathrm{lcm}_{q \in \mathcal{Q}}(q - 1),
\varphi(M)) \mid 2$, a coprime cofactor $k$, and a set of primes $\mathcal{P} \subseteq (Y, x]$
congruent to $b \pmod M$ (where $b^2 \equiv a \pmod M$) with $k \mid p - 1 \mid k L$, the
quadratic-residue subgroup trick produces a subset $S_0$ of size at most
$B_{\mathrm{BS}}((\mathbb{Z}/L\mathbb{Z})^\times \times (\mathbb{Z}/M\mathbb{Z})^\times)$ yielding
a lower bound on the Carmichael count $C(X; M, a)$. -/
theorem carmichaelCountMod_ge_of_prime_set
    {M a b k t : ℕ} {calQ calP : Finset ℕ} {Y x X : ℝ}
    [NeZero (∏ q ∈ calQ, q)] [NeZero M]
    (hM : 1 ≤ M) (hb : b.Coprime M) (hba : b * b ≡ a [MOD M])
    (hQ : ∀ q ∈ calQ, q.Prime ∧ (q : ℝ) ≤ Y)
    (hQ_nontriv : ∃ q ∈ calQ, 2 < q)
    (hgcd : Nat.gcd (calQ.lcm fun q ↦ q - 1) M.totient ∣ 2)
    (hkL : k.Coprime (∏ q ∈ calQ, q))
    (hP : ∀ p ∈ calP, p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD M] ∧
      k ∣ p - 1 ∧ p - 1 ∣ k * ∏ q ∈ calQ, q)
    (hxt : x ^ t ≤ X)
    (hBS_le_P : CommGroup.bakerSchmidtBound ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) ≤ calP.card)
    (hBS_t : 2 * CommGroup.bakerSchmidtBound ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) + 1 ≤ t)
    (ht_le_P : t ≤ calP.card) :
    ∃ S₀ : Finset ℕ,
      S₀.card ≤ CommGroup.bakerSchmidtBound ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) ∧
      (((calP.card - S₀.card : ℕ) : ℝ) / ((t - S₀.card : ℕ) : ℝ)) ^
        (t - S₀.card - CommGroup.davenportConstant ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ)) ≤
          (carmichaelCountMod a M X : ℝ) := by
  classical
  let L := ∏ q ∈ calQ, q
  let G := (ZMod L)ˣ × (ZMod M)ˣ
  have hL_pos : 0 < L := Finset.prod_pos fun q hq ↦ (hQ q hq).1.pos
  have hL_nontriv : Nontrivial (ZMod L)ˣ := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ZMod.card_units_eq_totient]
    rcases hQ_nontriv with ⟨q, hqQ, hq2⟩
    have hq_tot : 2 ≤ q.totient := by rw [Nat.totient_prime (hQ q hqQ).1]; omega
    exact lt_of_lt_of_le (by omega) (Nat.le_of_dvd (Nat.totient_pos.mpr hL_pos)
      (Nat.totient_dvd_of_dvd (Finset.dvd_prod_of_mem _ hqQ)))
  have : Nontrivial G := by
    obtain ⟨u₁, u₂, hu⟩ := exists_pair_ne (ZMod L)ˣ
    exact ⟨⟨(u₁, 1), (u₂, 1), fun h ↦ hu (congrArg Prod.fst h)⟩⟩
  let u_b : (ZMod M)ˣ := ZMod.unitOfCoprime b hb
  let f : ℕ → G := fun p ↦
    if hp : p.Coprime L then (ZMod.unitOfCoprime p hp, u_b) else (1, u_b)
  have hf2 : ∀ p ∈ calP, (f p).2 = u_b := fun p _ ↦ by dsimp only [f]; split_ifs <;> rfl
  obtain ⟨S₀, hS₀P, hS₀ne, hS₀card, hS₀prod⟩ :=
    exists_mul_subproduct_modEq_one_and_sq calP f (Nat.totient_pos.mpr (by omega)) hgcd
      (zmod_units_pow_lcm_eq_one fun q hq ↦ (hQ q hq).1)
      (fun v ↦ by rw [← ZMod.card_units_eq_totient]; exact pow_card_eq_one) hf2 hBS_le_P
  let r' := t - S₀.card
  have hS₀_card' : S₀.card ≤ CommGroup.bakerSchmidtBound ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) :=
    hS₀card
  have hD_le : CommGroup.davenportConstant G ≤ r' := by
    have hD_bs : CommGroup.davenportConstant ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) ≤
        CommGroup.bakerSchmidtBound ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) + 1 :=
      CommGroup.davenportConstant_le_bakerSchmidtBound_add_one G
    change CommGroup.davenportConstant ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) ≤ t - S₀.card
    omega
  have hcount := CommGroup.rpow_le_card_subprod_eq_of_subset f hS₀P hS₀ne hS₀prod hD_le
    (by omega : r' ≤ calP.card - S₀.card)
  refine ⟨S₀, hS₀card, hcount.trans ?_⟩
  rw [carmichaelCountMod_def]
  have hinj :
      (calP.powerset.filter fun S ↦
        2 ≤ S.card ∧ S.card ≤ S₀.card + r' ∧ ∏ p ∈ S, f p = (1, u_b ^ 2)).card ≤
        (carmichaelInAPFinset a M X).card := by
    refine Finset.card_le_card_of_injOn (fun S ↦ ∏ p ∈ S, p) ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
      obtain ⟨hSP, hS2, hSt, hSprod⟩ := hS
      rw [Finset.mem_coe, mem_carmichaelInAPFinset_iff]
      have hSprime : ∀ p ∈ S, p.Prime := fun p hp ↦ (hP p (hSP hp)).1
      have hScopL : ∀ p ∈ S, p.Coprime L := fun p hp ↦ Nat.Coprime.prod_right fun q hqQ ↦
        (Nat.coprime_primes (hSprime p hp) (hQ q hqQ).1).mpr fun heq ↦ by
          have hpY := (hP p (hSP hp)).2.1; have hqY := (hQ q hqQ).2; rw [heq] at hpY; linarith
      have hmodL : (∏ p ∈ S, p) ≡ 1 [MOD L] := by
        have h1 : (∏ p ∈ S, f p).1 = 1 := congrArg Prod.fst hSprod
        rw [Prod.fst_prod] at h1
        have hval : (Units.coeHom (ZMod L)) (∏ p ∈ S, (f p).1) = 1 := by rw [h1]; rfl
        rw [map_prod] at hval
        have hcongr : ∏ p ∈ S, (Units.coeHom (ZMod L)) (f p).1 =
            ((∏ p ∈ S, p : ℕ) : ZMod L) := by
          rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          dsimp only [f, Units.coeHom_apply]
          split_ifs with hc
          · exact ZMod.coe_unitOfCoprime p hc
          · exact absurd (hScopL p hp) hc
        rw [hcongr] at hval; rw [← ZMod.natCast_eq_natCast_iff]; simpa using hval
      have hmodk : (∏ p ∈ S, p) ≡ 1 [MOD k] := by
        have hcongr : ((∏ p ∈ S, p : ℕ) : ZMod k) = 1 := by
          rw [Nat.cast_prod]
          calc ∏ p ∈ S, (p : ZMod k) = ∏ _p ∈ S, (1 : ZMod k) :=
                Finset.prod_congr rfl fun p hp ↦ by
                  have h1 := ((Nat.modEq_iff_dvd' (hSprime p hp).one_lt.le).mpr
                    (hP p (hSP hp)).2.2.2.2.1).symm
                  simpa using (ZMod.natCast_eq_natCast_iff p 1 k).mpr h1
            _ = 1 := by simp
        exact (ZMod.natCast_eq_natCast_iff _ 1 k).mp (by simpa using hcongr)
      have hcarm := isCarmichael_prod_of_prime_of_dvd hS2 hSprime
        (fun p hp ↦ (hP p (hSP hp)).2.2.2.2.2)
        ((Nat.modEq_and_modEq_iff_modEq_mul hkL).mp ⟨hmodk, hmodL⟩)
      have hleX : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ X := by
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hx1 : 1 ≤ x := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hSprime p hp).two_le
          linarith [(hP p (hSP hp)).2.2.1]
        have hSt' : S.card ≤ t := by have : S.card ≤ S₀.card + (t - S₀.card) := hSt; omega
        calc ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := Nat.cast_prod _ _
          _ ≤ ∏ _p ∈ S, x := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
              fun p hp ↦ (hP p (hSP hp)).2.2.1
          _ = x ^ S.card := by simp
          _ ≤ x ^ t := pow_le_pow_right₀ hx1 hSt'
          _ ≤ X := hxt
      have hmodM : (∏ p ∈ S, p) ≡ a [MOD M] := by
        have h2 : (∏ p ∈ S, f p).2 = u_b ^ 2 := congrArg Prod.snd hSprod
        rw [Prod.snd_prod] at h2
        have hval := congrArg (Units.coeHom (ZMod M)) h2
        rw [map_prod, map_pow, Units.coeHom_apply, ZMod.coe_unitOfCoprime] at hval
        have hcongr : ∏ p ∈ S, (Units.coeHom (ZMod M)) (f p).2 =
            ((∏ p ∈ S, p : ℕ) : ZMod M) := by
          rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [Units.coeHom_apply, hf2 p (hSP hp), ZMod.coe_unitOfCoprime]
          exact ((ZMod.natCast_eq_natCast_iff p b M).mpr (hP p (hSP hp)).2.2.2.1).symm
        rw [hcongr] at hval
        rw [← ZMod.natCast_eq_natCast_iff, hval, sq, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
        exact hba
      exact ⟨hcarm, hleX, hmodM⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      exact eq_of_prod_prime_eq
        (fun p hp ↦ (hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) hp)).1)
        (fun p hp ↦ (hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) hp)).1) heq
  exact_mod_cast hinj

end PaperLib.Nat
