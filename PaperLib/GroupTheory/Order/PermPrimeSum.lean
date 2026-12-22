module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-Power Order Sums, Element Orders, and Centralizer Divisibility in Symmetric Groups

This module defines the prime-power order sum `Nat.primePowSum` and establishes the element-order
characterization and centralizer divisibility theorem for the finite symmetric groups
`Equiv.Perm (Fin n)` (following Dalal, Mukherjee, and Patra, *Discrete Mathematics* 347 (2024),
113728):

1. **Prime-power order sum (`Nat.primePowSum`)**: the sum
   `∑ p ∈ m.primeFactors, p ^ m.factorization p`, boundary evaluations at `0`, `1`, primes, prime
   powers, and products of distinct prime powers, subadditivity `L(lcm a b) ≤ L(a) + L(b)`, and
   prime-divisor lower bounds.
2. **Element orders in `Equiv.Perm (Fin n)`
   (`Equiv.Perm.exists_orderOf_eq_iff_sum_primeFactors_pow_le`)**: a natural number `m` is
   realized as `orderOf σ` for some `σ : Equiv.Perm (Fin n)` iff `m = 1` or `0 < m ∧ L(m) ≤ n`.
3. **Centralizer divisibility (`Equiv.Perm.orderOf_dvd_of_commute_of_sub_one_le_sum_prime_pow`)**:
   if `w, v : Equiv.Perm (Fin n)` commute and `orderOf w = ∏ p ∈ T₁, p ^ α p` realizes a saturated
   prime-power sum `n - 1 ≤ ∑ p ∈ T₁, p ^ α p`, then `orderOf v ∣ orderOf w`.

## Main declarations

* **Prime-power order sum**: `Nat.primePowSum`, `Nat.primePowSum_def`, `Nat.primePowSum_zero`,
  `Nat.primePowSum_one`, `Nat.primePowSum_prime_pow`, `Nat.primePowSum_prime`,
  `Nat.primePowSum_prod_prime_pow`, `Nat.primePowSum_lcm_le`, `Nat.minFac_le_primePowSum`,
  `Nat.prime_le_primePowSum_of_mem_primeFactors`.
* **Symmetric group orders and centralizer divisibility**:
  `Equiv.Perm.exists_orderOf_eq_iff_sum_primeFactors_pow_le`,
  `Equiv.Perm.orderOf_dvd_of_commute_of_sub_one_le_sum_prime_pow`.

## References

* Janko Bra ci c, Bojan Kuzma, *On the diameter of a super-order-commuting graph*,
  arXiv:2401.14335 (2024) (source licensed under CC BY 4.0).
-/

public section

section ArithmeticHelpers

private lemma sum_le_prod_of_two_le {ι : Type*} (S : Finset ι) (g : ι → ℕ)
    (hg : ∀ x ∈ S, 2 ≤ g x) : ∑ x ∈ S, g x ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha2 : 2 ≤ g a := hg a (Finset.mem_insert_self a S)
    have hS : ∀ x ∈ S, 2 ≤ g x := fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    rcases S.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hb2 : 2 ≤ g b := hS b hb
      have hprod : 2 ≤ ∏ x ∈ S, g x :=
        le_trans hb2 (Finset.single_le_prod (fun x hx ↦ by have := hS x hx; omega) hb)
      have hih := ih hS
      nlinarith

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} (S : Finset ι)
    (g : ι → ℕ) (m : ℕ) (hdvd : ∀ x ∈ S, g x ∣ m)
    (hcop : (S : Set ι).Pairwise fun x y ↦ Nat.Coprime (g x) (g y)) :
    (∏ x ∈ S, g x) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hcopS : (S : Set ι).Pairwise fun x y ↦ Nat.Coprime (g x) (g y) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    have h1 : g a ∣ m := hdvd a (Finset.mem_insert_self a S)
    have h2 : (∏ x ∈ S, g x) ∣ m :=
      ih (fun x hx ↦ hdvd x (Finset.mem_insert_of_mem hx)) hcopS
    have h3 : Nat.Coprime (g a) (∏ x ∈ S, g x) :=
      Nat.Coprime.prod_right fun x hx ↦
        hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hx)
          (fun hax ↦ ha (hax ▸ hx))
    exact h3.mul_dvd_of_dvd_of_dvd h1 h2

private lemma prime_pow_dvd_foldr_lcm_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {l : List ℕ} (hl : ∀ a ∈ l, a ≠ 0) :
    p ^ k ∣ l.foldr Nat.lcm 1 ↔ ∃ a ∈ l, p ^ k ∣ a := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega)
  | cons b bs ih =>
    rw [List.foldr_cons]
    have hb0 : b ≠ 0 := hl b List.mem_cons_self
    have hbs0 : ∀ a ∈ bs, a ≠ 0 := fun a ha ↦ hl a (List.mem_cons_of_mem b ha)
    have hbs_lcm0 : bs.foldr Nat.lcm 1 ≠ 0 := by
      clear hb0 ih hl b
      induction bs with
      | nil => simp
      | cons c cs ihc =>
        rw [List.foldr_cons]
        exact Nat.lcm_ne_zero (hbs0 c List.mem_cons_self)
          (ihc fun d hd ↦ hbs0 d (List.mem_cons_of_mem c hd))
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hb0 hbs_lcm0),
      Nat.factorization_lcm hb0 hbs_lcm0, Finsupp.sup_apply, le_max_iff,
      ← hp.pow_dvd_iff_le_factorization hb0, ← hp.pow_dvd_iff_le_factorization hbs_lcm0,
      ih hbs0]
    simp

private lemma multiset_lcm_coe_eq_foldr (l : List ℕ) :
    (l : Multiset ℕ).lcm = l.foldr Nat.lcm 1 := by
  induction l with
  | nil => simp
  | cons a as ih => rw [← Multiset.cons_coe, Multiset.lcm_cons, List.foldr_cons, ih]; rfl

private lemma multiset_lcm_map_prime_pow {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {α : ℕ → ℕ} : (T.val.map (fun p ↦ p ^ α p)).lcm = ∏ p ∈ T, p ^ α p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.insert_val_of_notMem hp, Multiset.map_cons, Multiset.lcm_cons,
      Finset.prod_insert hp, ih hS]
    exact (Nat.Coprime.prod_right fun q hq ↦
      ((Nat.coprime_primes (hT p (Finset.mem_insert_self p S)) (hS q hq)).mpr
        (fun hpq ↦ hp (hpq ▸ hq))).pow _ _).lcm_eq_mul

private lemma primeFactors_prod_prime_pow {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {α : ℕ → ℕ} (hα : ∀ p ∈ T, 1 ≤ α p) : (∏ p ∈ T, p ^ α p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hαS : ∀ q ∈ S, 1 ≤ α q := fun q hq ↦ hα q (Finset.mem_insert_of_mem hq)
    have h1 : p ^ α p ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
    have h2 : ∏ q ∈ S, q ^ α q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul h1 h2,
      Nat.primeFactors_prime_pow (by have := hα p (Finset.mem_insert_self p S); omega) hp_prime,
      ih hS hαS, Finset.singleton_union]

private lemma factorization_prod_prime_pow {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {α : ℕ → ℕ} {q : ℕ} (hq : q ∈ T) : (∏ p ∈ T, p ^ α p).factorization q = α q := by
  induction T using Finset.induction_on with
  | empty => exact absurd hq (Finset.notMem_empty q)
  | @insert p S hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p S)
    have hS : ∀ r ∈ S, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    have h1 : p ^ α p ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
    have h2 : ∏ r ∈ S, r ^ α r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero _ (hS r hr).ne_zero
    rw [Finset.prod_insert hp, Nat.factorization_mul h1 h2, add_apply,
      hp_prime.factorization_pow, Finsupp.single_apply]
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · have hcop : Nat.Coprime q (∏ r ∈ S, r ^ α r) :=
        Nat.Coprime.prod_right fun r hr ↦
          ((Nat.coprime_primes hp_prime (hS r hr)).mpr (fun hqr ↦ hp (hqr ▸ hr))).pow_right _
      simp [Nat.factorization_eq_zero_of_not_dvd (hp_prime.coprime_iff_not_dvd.mp hcop)]
    · simp [show q ≠ p from fun hqp ↦ hp (hqp ▸ hqS), ih hS hqS]

end ArithmeticHelpers

namespace Nat

section PrimePowSum

/-- The **prime-power order sum** `∑ p ∈ m.primeFactors, p ^ m.factorization p` of a natural
number `m` (equal to the minimal permutation degree supporting an element of order `m`, with
`primePowSum 0 = 0` and `primePowSum 1 = 0`). -/
def primePowSum (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, p ^ m.factorization p

/-- Definitional unfolding of `Nat.primePowSum`. -/
theorem primePowSum_def (m : ℕ) :
    primePowSum m = ∑ p ∈ m.primeFactors, p ^ m.factorization p := by rfl

/-- Boundary evaluation `Nat.primePowSum 0 = 0`. -/
@[simp]
theorem primePowSum_zero : primePowSum 0 = 0 := by
  simp [primePowSum]

/-- Boundary evaluation `Nat.primePowSum 1 = 0`. -/
@[simp]
theorem primePowSum_one : primePowSum 1 = 0 := by
  simp [primePowSum]

/-- On a prime power `p ^ k` (`p` prime, `1 ≤ k`), `Nat.primePowSum (p ^ k) = p ^ k`. -/
theorem primePowSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    primePowSum (p ^ k) = p ^ k := by
  rw [primePowSum, Nat.primeFactors_prime_pow (by omega) hp, Finset.sum_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

/-- On a prime `p`, `Nat.primePowSum p = p`. -/
theorem primePowSum_prime {p : ℕ} (hp : p.Prime) : primePowSum p = p := by
  simpa using primePowSum_prime_pow hp le_rfl

/-- On a product of distinct prime powers `∏ p ∈ T, p ^ α p` with `α p ≥ 1`,
`Nat.primePowSum` equals `∑ p ∈ T, p ^ α p`. -/
theorem primePowSum_prod_prime_pow {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {α : ℕ → ℕ} (hα : ∀ p ∈ T, 1 ≤ α p) :
    primePowSum (∏ p ∈ T, p ^ α p) = ∑ p ∈ T, p ^ α p := by
  rw [primePowSum, primeFactors_prod_prime_pow hT hα]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [factorization_prod_prime_pow hT hp]

/-- Subadditivity of `Nat.primePowSum` under `Nat.lcm` for nonzero `a, b`. -/
theorem primePowSum_lcm_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primePowSum (Nat.lcm a b) ≤ primePowSum a + primePowSum b := by
  classical
  let L := Nat.lcm a b
  have h1 : ∑ p ∈ L.primeFactors with b.factorization p ≤ a.factorization p,
      p ^ L.factorization p ≤ primePowSum a := by
    have hsub : L.primeFactors.filter (fun p ↦ b.factorization p ≤ a.factorization p) ⊆
        a.primeFactors := by
      intro p hp
      obtain ⟨hp_mem, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
      have hpos : 1 ≤ a.factorization p := by
        have hposL := (hpp.dvd_iff_one_le_factorization (Nat.lcm_ne_zero ha hb)).mp hdvd
        rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hposL; omega
      exact Nat.mem_primeFactors.mpr ⟨hpp, (hpp.dvd_iff_one_le_factorization ha).mpr hpos, ha⟩
    calc ∑ p ∈ L.primeFactors with b.factorization p ≤ a.factorization p, p ^ L.factorization p
        = ∑ p ∈ L.primeFactors with b.factorization p ≤ a.factorization p, p ^ a.factorization p :=
          Finset.sum_congr rfl fun p hp ↦ by
            rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply,
              max_eq_left (Finset.mem_filter.mp hp).2]
      _ ≤ primePowSum a := Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ p ∈ L.primeFactors with ¬ (b.factorization p ≤ a.factorization p),
      p ^ L.factorization p ≤ primePowSum b := by
    have hsub : L.primeFactors.filter (fun p ↦ ¬ (b.factorization p ≤ a.factorization p)) ⊆
        b.primeFactors := by
      intro p hp
      obtain ⟨hp_mem, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
      have hpos : 1 ≤ b.factorization p := by
        have hposL := (hpp.dvd_iff_one_le_factorization (Nat.lcm_ne_zero ha hb)).mp hdvd
        rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hposL; omega
      exact Nat.mem_primeFactors.mpr ⟨hpp, (hpp.dvd_iff_one_le_factorization hb).mpr hpos, hb⟩
    calc ∑ p ∈ L.primeFactors with ¬ (b.factorization p ≤ a.factorization p), p ^ L.factorization p
        = ∑ p ∈ L.primeFactors with ¬ (b.factorization p ≤ a.factorization p),
            p ^ b.factorization p :=
          Finset.sum_congr rfl fun p hp ↦ by
            have hle : a.factorization p ≤ b.factorization p := by
              have := (Finset.mem_filter.mp hp).2; omega
            rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply, max_eq_right hle]
      _ ≤ primePowSum b := Finset.sum_le_sum_of_subset hsub
  rw [primePowSum, ← Finset.sum_filter_add_sum_filter_not L.primeFactors
    (fun p ↦ b.factorization p ≤ a.factorization p)]
  exact add_le_add h1 h2

/-- The least prime factor `m.minFac` is at most `Nat.primePowSum m` whenever `1 < m`. -/
theorem minFac_le_primePowSum {m : ℕ} (hm : 1 < m) : m.minFac ≤ primePowSum m := by
  have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_mem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_prime, m.minFac_dvd, by omega⟩
  have h1 : 1 ≤ m.factorization m.minFac :=
    (hmin_prime.dvd_iff_one_le_factorization (by omega)).mp m.minFac_dvd
  calc m.minFac ≤ m.minFac ^ m.factorization m.minFac := Nat.le_self_pow (by omega) _
    _ ≤ primePowSum m :=
      Finset.single_le_sum (f := fun p ↦ p ^ m.factorization p) (fun _ _ ↦ Nat.zero_le _) hmin_mem

/-- Every prime factor `p ∈ m.primeFactors` (`m ≠ 0`) is at most `Nat.primePowSum m`. -/
theorem prime_le_primePowSum_of_mem_primeFactors {m p : ℕ} (hm : m ≠ 0)
    (hp : p ∈ m.primeFactors) : p ≤ primePowSum m := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_pos : m.factorization p ≠ 0 :=
    Nat.pos_iff_ne_zero.mp ((hpp.dvd_iff_one_le_factorization hm).mp
      (Nat.dvd_of_mem_primeFactors hp))
  exact le_trans (Nat.le_self_pow hp_pos p)
    (Finset.single_le_sum (f := fun r ↦ r ^ m.factorization r) (fun _ _ ↦ Nat.zero_le _) hp)

end PrimePowSum

end Nat

namespace Equiv.Perm

section PermOrderAndCentralizer

/-- **Prime-power sum criterion for element orders in `Equiv.Perm (Fin n)`**: a natural number `m`
is realized as `orderOf σ` for some `σ : Equiv.Perm (Fin n)` if and only if `m = 1`, or `0 < m` and
the sum of the maximal prime-power divisors `∑ p ∈ m.primeFactors, p ^ m.factorization p` is at
most `n`. -/
theorem exists_orderOf_eq_iff_sum_primeFactors_pow_le {n m : ℕ} :
    (∃ σ : Equiv.Perm (Fin n), orderOf σ = m) ↔
      m = 1 ∨ (0 < m ∧ ∑ p ∈ m.primeFactors, p ^ m.factorization p ≤ n) := by
  constructor
  · rintro ⟨σ, rfl⟩
    have hpos : 0 < orderOf σ := orderOf_pos σ
    rcases eq_or_ne (orderOf σ) 1 with h1 | hne1
    · exact Or.inl h1
    · refine Or.inr ⟨hpos, ?_⟩
      set M := orderOf σ; set l : List ℕ := σ.cycleType.toList
      have hl_sum : l.sum ≤ n := by
        rw [Multiset.sum_toList, Equiv.Perm.sum_cycleType]; simpa using σ.supportFinset.card_le_univ
      have hl_two : ∀ a ∈ l, 2 ≤ a := fun a ha ↦
        Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toList.mp ha)
      have hl_ne_zero : ∀ a ∈ l, a ≠ 0 := fun a ha ↦ by have := hl_two a ha; omega
      have hl_lcm : l.foldr Nat.lcm 1 = M := by
        rw [← multiset_lcm_coe_eq_foldr, Multiset.coe_toList, Equiv.Perm.lcm_cycleType]
      have hex : ∀ p ∈ M.primeFactors, ∃ i : Fin l.length, p ^ M.factorization p ∣ l[i] := by
        intro p hp
        obtain ⟨hp_prime, _, _⟩ := Nat.mem_primeFactors.mp hp
        have hk : 1 ≤ M.factorization p :=
          (hp_prime.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨a, ha_mem, ha_dvd⟩ :=
          (prime_pow_dvd_foldr_lcm_iff hp_prime hk hl_ne_zero).mp (hl_lcm ▸ Nat.ordProj_dvd M p)
        obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem ha_mem
        exact ⟨⟨i, hi_lt⟩, hi_eq ▸ ha_dvd⟩
      choose f hf using hex
      rw [← Finset.sum_attach M.primeFactors (fun p ↦ p ^ M.factorization p),
        ← Finset.sum_fiberwise_of_maps_to (g := fun p : M.primeFactors ↦ f p.val p.property)
          (fun _ _ ↦ Finset.mem_univ _)]
      calc ∑ i : Fin l.length,
            ∑ p ∈ M.primeFactors.attach with f p.val p.property =
              i, (p.val : ℕ) ^ M.factorization p.val
          ≤ ∑ i : Fin l.length, l[i] := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            set F := M.primeFactors.attach.filter (fun p ↦ f p.val p.property = i)
            have hF_two : ∀ p ∈ F, 2 ≤ (p.val : ℕ) ^ M.factorization p.val := fun p _ ↦ by
              have hp_prime := Nat.prime_of_mem_primeFactors p.property
              have hk : 1 ≤ M.factorization p.val :=
                (hp_prime.dvd_iff_one_le_factorization (by omega)).mp
                  (Nat.dvd_of_mem_primeFactors p.property)
              exact le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p.val)
            have hF_dvd : (∏ p ∈ F, (p.val : ℕ) ^ M.factorization p.val) ∣ l[i] :=
              prod_dvd_of_pairwise_coprime F
                (fun p : M.primeFactors ↦ (p.val : ℕ) ^ M.factorization p.val) l[i]
                (fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ hf p.val p.property) fun p _ q _ hpq ↦
                  ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
                    (Nat.prime_of_mem_primeFactors q.property)).mpr
                    (fun hval ↦ hpq (Subtype.ext hval))).pow _ _
            have hli_pos : 0 < l[i] := by have := hl_two l[i] (List.getElem_mem i.isLt); omega
            exact (sum_le_prod_of_two_le F
              (fun p : M.primeFactors ↦ (p.val : ℕ) ^ M.factorization p.val) hF_two).trans
              (Nat.le_of_dvd hli_pos hF_dvd)
        _ = l.sum := Fin.sum_univ_getElem l
        _ ≤ n := hl_sum
  · rintro (rfl | ⟨hm_pos, hsum⟩)
    · exact ⟨1, orderOf_one⟩
    · rcases eq_or_ne m 1 with rfl | hm1
      · exact ⟨1, orderOf_one⟩
      · set μ : Multiset ℕ := m.primeFactors.val.map (fun p ↦ p ^ m.factorization p)
        have hμ_sum : μ.sum ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hsum
        have hμ_two : ∀ a ∈ μ, 2 ≤ a := by
          intro a ha; obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hk : 1 ≤ m.factorization p :=
            (hp_prime.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp)
          exact le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
        obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hμ_sum, hμ_two⟩
        refine ⟨σ, ?_⟩
        rw [← Equiv.Perm.lcm_cycleType, hσ,
          multiset_lcm_map_prime_pow (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp),
          ← Nat.support_factorization m]
        exact Nat.factorization_inj (Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _
          (Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)).ne_zero)
          hm_pos.ne' (Nat.factorization_prod_pow_eq_self_of_le_factorization le_rfl)

/-- **Centralizer divisibility for saturated prime-power order sums**: if `T₁` is a finite set of
primes with exponents `α p ≥ 1` such that `n - 1 ≤ ∑ p ∈ T₁, p ^ α p`, and
`w, v : Equiv.Perm (Fin n)` commute with `orderOf w = ∏ p ∈ T₁, p ^ α p`, then
`orderOf v ∣ ∏ p ∈ T₁, p ^ α p`. -/
theorem orderOf_dvd_of_commute_of_sub_one_le_sum_prime_pow {n : ℕ}
    {T₁ : Finset ℕ} (hT₁ : ∀ p ∈ T₁, p.Prime) {α : ℕ → ℕ} (hα : ∀ p ∈ T₁, 1 ≤ α p)
    (hsum : n - 1 ≤ ∑ p ∈ T₁, p ^ α p) {w v : Equiv.Perm (Fin n)}
    (hw : orderOf w = ∏ p ∈ T₁, p ^ α p) (hcomm : Commute w v) :
    orderOf v ∣ ∏ p ∈ T₁, p ^ α p := by
  set M := ∏ p ∈ T₁, p ^ α p
  let S : Equiv.Perm (Fin n) → Finset ℕ :=
    fun c ↦ T₁.filter (fun p ↦ p ^ α p ∣ c.supportFinset.card)
  have hS_le : ∀ c ∈ w.cycleFactorsFinset, ∑ p ∈ S c, p ^ α p ≤ c.supportFinset.card := by
    intro c hc
    have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hc_pos : 0 < c.supportFinset.card :=
      Nat.lt_of_lt_of_le zero_lt_two hc_cyc.two_le_card_supportFinset
    have htwo : ∀ p ∈ S c, 2 ≤ p ^ α p := fun p hp ↦ by
      have hpT := (Finset.mem_filter.mp hp).1
      exact le_trans (hT₁ p hpT).two_le (Nat.le_self_pow (by have := hα p hpT; omega) p)
    have hdvd : (∏ p ∈ S c, p ^ α p) ∣ c.supportFinset.card :=
      prod_dvd_of_pairwise_coprime (S c) (fun p ↦ p ^ α p) c.supportFinset.card
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun p hp q hq hpq ↦
          ((Nat.coprime_primes (hT₁ p (Finset.mem_filter.mp hp).1)
            (hT₁ q (Finset.mem_filter.mp hq).1)).mpr hpq).pow _ _
    exact (sum_le_prod_of_two_le (S c) (fun p ↦ p ^ α p) htwo).trans (Nat.le_of_dvd hc_pos hdvd)
  have hC_sum : ∑ c ∈ w.cycleFactorsFinset, c.supportFinset.card = w.supportFinset.card := by
    have hsupp : w.supportFinset = w.cycleFactorsFinset.biUnion supportFinset := by
      ext x; rw [Finset.mem_biUnion]
      exact mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset
    rw [hsupp, Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (f := w) hc₁ hc₂ hne).disjoint_supportFinset]
  have hw_card_le : w.supportFinset.card ≤ n := by simpa using w.supportFinset.card_le_univ
  have hex_c : ∀ p ∈ T₁, ∃ c ∈ w.cycleFactorsFinset, p ∈ S c := by
    intro p hp
    have hdvd_lcm : p ^ α p ∣ w.cycleType.toList.foldr Nat.lcm 1 := by
      rw [← multiset_lcm_coe_eq_foldr, Multiset.coe_toList, Equiv.Perm.lcm_cycleType, hw]
      exact Finset.dvd_prod_of_mem (fun q ↦ q ^ α q) hp
    have hl_ne : ∀ a ∈ w.cycleType.toList, a ≠ 0 := fun a ha ↦ by
      have := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toList.mp ha); omega
    obtain ⟨a, ha_list, ha_dvd⟩ :=
      (prime_pow_dvd_foldr_lcm_iff (hT₁ p hp) (hα p hp) hl_ne).mp hdvd_lcm
    have ha_ct : a ∈ w.cycleType := Multiset.mem_toList.mp ha_list
    rw [Equiv.Perm.cycleType_def] at ha_ct
    obtain ⟨c, hcC, hc_card⟩ := Multiset.mem_map.mp ha_ct
    exact ⟨c, hcC, Finset.mem_filter.mpr ⟨hp, (show c.supportFinset.card =
      a from hc_card) ▸ ha_dvd⟩⟩
  let mult : ℕ → ℕ := fun p ↦ (w.cycleFactorsFinset.filter (fun c ↦ p ∈ S c)).card
  have hswap : ∑ c ∈ w.cycleFactorsFinset, ∑ p ∈ S c, p ^ α p = ∑ p ∈ T₁, mult p * p ^ α p := by
    have h1 : ∀ c ∈ w.cycleFactorsFinset, ∑ p ∈ S c, p ^ α p =
        ∑ p ∈ T₁, if p ∈ S c then p ^ α p else 0 := fun c _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
      simp only [S, Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hmult_pos : ∀ p ∈ T₁, 1 ≤ mult p := fun p hp ↦
    Finset.card_pos.mpr (let ⟨c, hcC, hpc⟩ := hex_c p hp; ⟨c, Finset.mem_filter.mpr ⟨hcC, hpc⟩⟩)
  have hT_le_swap : ∑ p ∈ T₁, p ^ α p ≤ ∑ c ∈ w.cycleFactorsFinset, ∑ p ∈ S c, p ^ α p := by
    rw [hswap]; exact Finset.sum_le_sum fun p hp ↦ Nat.le_mul_of_pos_left _ (hmult_pos p hp)
  have hswap_le_n : ∑ c ∈ w.cycleFactorsFinset, ∑ p ∈ S c, p ^ α p ≤ n :=
    (Finset.sum_le_sum hS_le).trans (hC_sum ▸ hw_card_le)
  have hw_supp_ge : n - 1 ≤ w.supportFinset.card := by
    have : ∑ c ∈ w.cycleFactorsFinset, ∑ p ∈ S c, p ^ α p ≤ w.supportFinset.card :=
      hC_sum ▸ Finset.sum_le_sum hS_le
    omega
  have hS_nonempty : ∀ c ∈ w.cycleFactorsFinset, (S c).Nonempty := by
    intro c hc; rw [← Finset.ne_empty_iff_nonempty]; intro hS0
    have h2 : 2 ≤ c.supportFinset.card :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_supportFinset
    have h_exc : (∑ c' ∈ w.cycleFactorsFinset, ∑ p ∈ S c', p ^ α p) + 2 ≤
        ∑ c' ∈ w.cycleFactorsFinset, c'.supportFinset.card := by
      have hsplit1 := Finset.add_sum_erase w.cycleFactorsFinset (fun c' ↦ ∑ p ∈ S c', p ^ α p) hc
      have hsplit2 := Finset.add_sum_erase w.cycleFactorsFinset (fun c' ↦ c'.supportFinset.card) hc
      have herase_le : ∑ c' ∈ w.cycleFactorsFinset.erase c, ∑ p ∈ S c', p ^ α p ≤
          ∑ c' ∈ w.cycleFactorsFinset.erase c, c'.supportFinset.card :=
        Finset.sum_le_sum fun c' hc' ↦ hS_le c' (Finset.mem_of_mem_erase hc')
      rw [← hsplit1, ← hsplit2, hS0]; simp only [Finset.sum_empty]; omega
    omega
  have hmult_le_one : ∀ p ∈ T₁, mult p ≤ 1 := by
    intro p hp; by_contra hgt
    have hp_two : 2 ≤ p ^ α p :=
      le_trans (hT₁ p hp).two_le (Nat.le_self_pow (by have := hα p hp; omega) p)
    have h_exc : (∑ q ∈ T₁, q ^ α q) + 2 ≤ ∑ q ∈ T₁, mult q * q ^ α q := by
      have hsplit1 := Finset.add_sum_erase T₁ (fun q ↦ q ^ α q) hp
      have hsplit2 := Finset.add_sum_erase T₁ (fun q ↦ mult q * q ^ α q) hp
      have herase_le : ∑ q ∈ T₁.erase p, q ^ α q ≤ ∑ q ∈ T₁.erase p, mult q * q ^ α q :=
        Finset.sum_le_sum fun q hq ↦
          Nat.le_mul_of_pos_left _ (hmult_pos q (Finset.mem_of_mem_erase hq))
      have hmul_ge : p ^ α p + 2 ≤ mult p * p ^ α p := by nlinarith
      omega
    omega
  have hcard_inj : ∀ c₁ ∈ w.cycleFactorsFinset, ∀ c₂ ∈ w.cycleFactorsFinset,
      c₁.supportFinset.card = c₂.supportFinset.card → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ hcard
    obtain ⟨p, hp1⟩ := hS_nonempty c₁ hc₁
    obtain ⟨hpT, hp_dvd1⟩ := Finset.mem_filter.mp hp1
    have hp2 : p ∈ S c₂ := Finset.mem_filter.mpr ⟨hpT, hcard ▸ hp_dvd1⟩
    exact Finset.card_le_one.mp (hmult_le_one p hpT)
      c₁ (Finset.mem_filter.mpr ⟨hc₁, hp1⟩) c₂ (Finset.mem_filter.mpr ⟨hc₂, hp2⟩)
  have hcomm_c : ∀ c ∈ w.cycleFactorsFinset, Commute c v := by
    intro c hc
    have hconj_w : v * w * v⁻¹ = w := mul_inv_eq_iff_eq_mul.mpr hcomm.symm.eq
    have hconj_mem : v * c * v⁻¹ ∈ w.cycleFactorsFinset := by
      simpa [hconj_w] using (Equiv.Perm.mem_cycleFactorsFinset_conj w v c).mpr hc
    have hconj_card : (v * c * v⁻¹).supportFinset.card = c.supportFinset.card := by
      rw [supportFinset_conj, Finset.card_map]
    exact (mul_inv_eq_iff_eq_mul.mp (hcard_inj _ hconj_mem c hc hconj_card)).symm
  rw [orderOf_dvd_iff_pow_eq_one]
  ext x : 1; simp only [Equiv.Perm.coe_one, id_eq]
  by_cases hx : x ∈ w.supportFinset
  · obtain ⟨c, hcC, hxc⟩ := mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hx
    have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcC).1
    have hcv : ∀ y : Fin n, c (v y) = v (c y) := fun y ↦ DFunLike.congr_fun (hcomm_c c hcC).eq y
    have hvc_mem : v x ∈ c.supportFinset := by
      rw [mem_supportFinset_iff] at hxc ⊢
      exact fun hfix ↦ hxc (v.injective (by rw [← hcv x]; exact hfix))
    obtain ⟨k, _, hk⟩ := (hc_cyc.sameCycle (mem_supportFinset_iff.mp hxc)
      (mem_supportFinset_iff.mp hvc_mem)).exists_pow_eq_of_mem_supportFinset hxc
    have hv_pow : ∀ t : ℕ, (v ^ t) x = (c ^ (k * t)) x := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        have hcpow : ∀ y : Fin n, v ((c ^ (k * t)) y) = (c ^ (k * t)) (v y) := fun y ↦
          DFunLike.congr_fun ((hcomm_c c hcC).symm.pow_right (k * t)).eq y
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hcpow x, ← hk, ← Equiv.Perm.mul_apply,
          ← pow_add, Nat.mul_succ, Nat.add_comm]
    rw [hv_pow M]
    have hc_dvd : orderOf c ∣ M := by
      have hc_ord : orderOf c = c.supportFinset.card := by
        rw [← Equiv.Perm.lcm_cycleType, hc_cyc.cycleType]; simp
      rw [hc_ord, ← hw, ← Equiv.Perm.lcm_cycleType]
      exact Multiset.dvd_lcm (Equiv.Perm.cycleType_def w ▸ Multiset.mem_map.mpr ⟨c, hcC, rfl⟩)
    rw [Nat.mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp hc_dvd, one_pow,
      Equiv.Perm.coe_one, id_eq]
  · have hvx : v x ∉ w.supportFinset := by
      intro hvx_mem
      obtain ⟨c, hcC, hvc⟩ :=
        mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hvx_mem
      have hcv : ∀ y : Fin n, c (v y) = v (c y) := fun y ↦ DFunLike.congr_fun (hcomm_c c hcC).eq y
      apply hx
      refine mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mpr ⟨c, hcC, ?_⟩
      rw [mem_supportFinset_iff] at hvc ⊢
      exact fun hcx ↦ hvc (by rw [hcv x, hcx])
    have hcompl_le : w.supportFinsetᶜ.card ≤ 1 := by
      have htot := w.supportFinset.card_add_card_compl; simp only [Fintype.card_fin] at htot; omega
    have hvx_eq : v x = x :=
      Finset.card_le_one.mp hcompl_le (v x) (Finset.mem_compl.mpr hvx) x (Finset.mem_compl.mpr hx)
    have hv_fix : ∀ t : ℕ, (v ^ t) x = x := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hvx_eq]
    exact hv_fix M

end PermOrderAndCentralizer

end Equiv.Perm
