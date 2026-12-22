module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Sierpiński's Theorem on Isolated Primes with Prescribed Bilateral Prime Gaps

This module formalizes isolated primes with prescribed bilateral prime-free neighborhoods and proves
Sierpiński's unconditional 1948 theorem (W. Sierpiński, *Remarque sur la répartition des nombres
premiers*, Colloq. Math. 1 (1948), 193–194) under standard Lean axioms:
* **Bilateral isolated primes (`Nat.IsIsolatedPrime`)**: a natural number `q` is an `H`-isolated
  prime if `H < q`, `q` is prime, and every prime `p` satisfying `q - H ≤ p ≤ q + H` equals `q`.
  We establish closed-interval characterizations on `Finset.Icc (q - H) (q + H)`, composite-shift
  consequences `¬ (q - k).Prime` and `¬ (q + k).Prime` for `1 ≤ k ≤ H`, strict bilateral prime-gap
  bounds `p < q - H` (`p < q`) and `q + H < p` (`q < p`), downward monotonicity in `H`, and the
  degenerate `H = 0` characterization `Nat.IsIsolatedPrime 0 q ↔ q.Prime`.
* **Sierpiński's theorem (`Nat.exists_prime_gt_isIsolatedPrime`)**: for every gap parameter `H : ℕ`
  and threshold `B : ℕ`, there exists a prime `q > B` that is `H`-isolated. The proof combines the
  Chinese Remainder Theorem (`Nat.chineseRemainderOfFinset`) over `2 * H` distinct primes strictly
  exceeding `H` with Dirichlet's theorem on primes in arithmetic progressions
  (`Nat.forall_exists_prime_gt_and_modEq`) so that each neighbor `q ± k` (`1 ≤ k ≤ H`) is a proper
  multiple of one of the chosen primes.
* **Infinitude, cofinality, and explicit benchmarks**: infinitude and filter cofinality of
  `H`-isolated primes (`Nat.infinite_isIsolatedPrime`, `Nat.infinite_gt_and_isIsolatedPrime`,
  `Nat.frequently_isIsolatedPrime`), obstructions at `q = 2` (`1 ≤ H`) and `(H, q) = (1, 3)`, and
  explicit isolated-prime witnesses `(1, 5)` and `(6, 211)`.

## Main declarations

* `Nat.IsIsolatedPrime`, `Nat.isIsolatedPrime_def`, `Nat.isIsolatedPrime_iff`,
  `Nat.isIsolatedPrime_iff_Icc`, `Nat.filter_prime_Icc_eq_singleton_of_isIsolatedPrime`:
  definition of `H`-isolated primes and finite-interval characterizations.
* `Nat.IsIsolatedPrime.gt`, `Nat.IsIsolatedPrime.prime`, `Nat.IsIsolatedPrime.eq_of_prime_mem`,
  `Nat.IsIsolatedPrime.not_prime_sub`, `Nat.IsIsolatedPrime.not_prime_add`,
  `Nat.IsIsolatedPrime.add_lt_of_prime_gt`, `Nat.IsIsolatedPrime.lt_sub_of_prime_lt`,
  `Nat.IsIsolatedPrime.mono_left`, `Nat.isIsolatedPrime_zero_iff`:
  projections, composite neighbors, bilateral prime-gap inequalities, and monotonicity in `H`.
* `Nat.exists_prime_gt_isIsolatedPrime`, `Nat.infinite_isIsolatedPrime`,
  `Nat.infinite_gt_and_isIsolatedPrime`, `Nat.frequently_isIsolatedPrime`:
  Sierpiński's unconditional existence, infinitude, and cofinality theorems for `H`-isolated primes.
* `Nat.not_isIsolatedPrime_two`, `Nat.not_isIsolatedPrime_one_three`,
  `Nat.isIsolatedPrime_one_five`, `Nat.isIsolatedPrime_six_211`:
  small prime-gap obstructions and concrete isolated-prime benchmarks.

## References

* John M. Campbell, *On a problem on partitions into distinct primes*, arXiv:2610.19534 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### 1. Bilateral Isolated Primes and Prime-Free Neighborhoods -/

/-- A natural number `q` is an *`H`-isolated prime* (for bilateral gap parameter `H : ℕ`) if
`H < q`, `q` is prime, and every prime `p` satisfying `q - H ≤ p ≤ q + H` equals `q`. -/
@[pp_nodot]
def IsIsolatedPrime (H q : ℕ) : Prop :=
  H < q ∧ q.Prime ∧ ∀ p : ℕ, q - H ≤ p → p ≤ q + H → p.Prime → p = q

/-- Definitional equality for `Nat.IsIsolatedPrime`. -/
lemma isIsolatedPrime_def (H q : ℕ) :
    IsIsolatedPrime H q =
      (H < q ∧ q.Prime ∧ ∀ p : ℕ, q - H ≤ p → p ≤ q + H → p.Prime → p = q) := by
  rfl

/-- Logical unfolding equivalence for `Nat.IsIsolatedPrime`. -/
@[grind =]
theorem isIsolatedPrime_iff {H q : ℕ} :
    IsIsolatedPrime H q ↔
      H < q ∧ q.Prime ∧ ∀ p : ℕ, q - H ≤ p → p ≤ q + H → p.Prime → p = q := by
  rfl

/-- Characterization of `Nat.IsIsolatedPrime` via bounded quantification over the closed finite
interval `Finset.Icc (q - H) (q + H)`. -/
theorem isIsolatedPrime_iff_Icc {H q : ℕ} :
    IsIsolatedPrime H q ↔
      H < q ∧ q.Prime ∧ ∀ p ∈ Finset.Icc (q - H) (q + H), p.Prime → p = q := by
  simp only [isIsolatedPrime_iff, Finset.mem_Icc, and_imp]

/-- An `H`-isolated prime `q` strictly exceeds the bilateral gap parameter `H`. -/
theorem IsIsolatedPrime.gt {H q : ℕ} (h : IsIsolatedPrime H q) : H < q :=
  h.1

/-- Every `H`-isolated prime is prime. -/
theorem IsIsolatedPrime.prime {H q : ℕ} (h : IsIsolatedPrime H q) : q.Prime :=
  h.2.1

/-- Any prime `p` satisfying `q - H ≤ p ≤ q + H` around an `H`-isolated prime `q` equals `q`. -/
theorem IsIsolatedPrime.eq_of_prime_mem {H q p : ℕ} (h : IsIsolatedPrime H q)
    (hlo : q - H ≤ p) (hhi : p ≤ q + H) (hp : p.Prime) : p = q :=
  h.2.2 p hlo hhi hp

/-- For an `H`-isolated prime `q`, filtering `Finset.Icc (q - H) (q + H)` by `Nat.Prime` yields the
singleton `{q}`. -/
theorem filter_prime_Icc_eq_singleton_of_isIsolatedPrime {H q : ℕ}
    (h : IsIsolatedPrime H q) :
    (Finset.Icc (q - H) (q + H)).filter Nat.Prime = {q} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  refine ⟨fun ⟨⟨hlo, hhi⟩, hp⟩ ↦ h.eq_of_prime_mem hlo hhi hp, ?_⟩
  rintro rfl
  exact ⟨⟨Nat.sub_le p H, Nat.le_add_right p H⟩, h.prime⟩

/-- Every lower shift `q - k` with `1 ≤ k ≤ H` below an `H`-isolated prime `q` is non-prime. -/
theorem IsIsolatedPrime.not_prime_sub {H q k : ℕ} (h : IsIsolatedPrime H q)
    (hk1 : 1 ≤ k) (hkH : k ≤ H) : ¬ (q - k).Prime := by
  intro hp
  have hgt : H < q := h.gt
  have heq : q - k = q := h.eq_of_prime_mem (by omega) (by omega) hp
  omega

/-- Every upper shift `q + k` with `1 ≤ k ≤ H` above an `H`-isolated prime `q` is non-prime. -/
theorem IsIsolatedPrime.not_prime_add {H q k : ℕ} (h : IsIsolatedPrime H q)
    (hk1 : 1 ≤ k) (hkH : k ≤ H) : ¬ (q + k).Prime := by
  intro hp
  have heq : q + k = q := h.eq_of_prime_mem (by omega) (by omega) hp
  omega

/-- Every prime `p > q` strictly above an `H`-isolated prime `q` satisfies `q + H < p`. -/
theorem IsIsolatedPrime.add_lt_of_prime_gt {H q p : ℕ} (h : IsIsolatedPrime H q)
    (hqp : q < p) (hp : p.Prime) : q + H < p := by
  by_contra! hle
  have heq : p = q := h.eq_of_prime_mem (by omega) hle hp
  omega

/-- Every prime `p < q` strictly below an `H`-isolated prime `q` satisfies `p < q - H`. -/
theorem IsIsolatedPrime.lt_sub_of_prime_lt {H q p : ℕ} (h : IsIsolatedPrime H q)
    (hpq : p < q) (hp : p.Prime) : p < q - H := by
  by_contra! hge
  have heq : p = q := h.eq_of_prime_mem hge (by omega) hp
  omega

/-- Downward monotonicity of `Nat.IsIsolatedPrime` in the bilateral gap parameter `H`. -/
theorem IsIsolatedPrime.mono_left {H₁ H₂ q : ℕ} (hle : H₁ ≤ H₂)
    (h : IsIsolatedPrime H₂ q) : IsIsolatedPrime H₁ q := by
  refine ⟨lt_of_le_of_lt hle h.gt, h.prime, fun p hlo hhi hp ↦ ?_⟩
  exact h.eq_of_prime_mem (by omega) (by omega) hp

/-- At gap parameter `H = 0`, `Nat.IsIsolatedPrime 0 q` is equivalent to primality of `q`. -/
@[simp]
theorem isIsolatedPrime_zero_iff {q : ℕ} : IsIsolatedPrime 0 q ↔ q.Prime := by
  refine ⟨IsIsolatedPrime.prime, fun hq ↦ ⟨hq.pos, hq, fun p hlo hhi _ ↦ ?_⟩⟩
  omega

/-! ### 2. Sierpiński's Theorem on Arbitrarily Large Isolated Primes -/

/-- **Sierpiński's Theorem** (1948): for every bilateral gap parameter `H : ℕ` and bound `B : ℕ`,
there exists an `H`-isolated prime `q` strictly greater than `B`. -/
theorem exists_prime_gt_isIsolatedPrime (H B : ℕ) :
    ∃ q : ℕ, B < q ∧ IsIsolatedPrime H q := by
  rcases eq_zero_or_pos H with rfl | hH
  · obtain ⟨q, hBq, hq⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨q, Nat.lt_of_succ_le hBq, isIsolatedPrime_zero_iff.mpr hq⟩
  · let ι := Fin H ⊕ Fin H
    let idx : ι → ℕ := Sum.elim (fun j ↦ H + j.val) (fun j ↦ 2 * H + j.val)
    have hidx_inj : Function.Injective idx := by
      rintro (j₁ | j₁) (j₂ | j₂) heq
      · simp only [idx, Sum.elim_inl] at heq
        exact congrArg Sum.inl (Fin.ext (by omega))
      · simp only [idx, Sum.elim_inl, Sum.elim_inr] at heq
        omega
      · simp only [idx, Sum.elim_inr, Sum.elim_inl] at heq
        omega
      · simp only [idx, Sum.elim_inr] at heq
        exact congrArg Sum.inr (Fin.ext (by omega))
    let s : ι → ℕ := fun i ↦ Nat.nth Nat.Prime (idx i)
    have hs_prime : ∀ i : ι, (s i).Prime := fun i ↦ Nat.prime_nth_prime (idx i)
    have hs_ne_zero : ∀ i : ι, s i ≠ 0 := fun i ↦ (hs_prime i).ne_zero
    have hs_gt_H : ∀ i : ι, H < s i := by
      rintro (j | j)
      · have hle := Nat.add_two_le_nth_prime (idx (Sum.inl j))
        simp only [s, idx, Sum.elim_inl] at hle ⊢
        omega
      · have hle := Nat.add_two_le_nth_prime (idx (Sum.inr j))
        simp only [s, idx, Sum.elim_inr] at hle ⊢
        omega
    have hs_inj : Function.Injective s :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp hidx_inj
    have hs_pairwise : Set.Pairwise (↑(Finset.univ : Finset ι)) (Function.onFun Nat.Coprime s) := by
      intro i₁ _ i₂ _ hne
      exact (Nat.coprime_primes (hs_prime i₁) (hs_prime i₂)).mpr (hs_inj.ne hne)
    let a : ι → ℕ := Sum.elim (fun j ↦ j.val + 1) (fun j ↦ s (Sum.inr j) - (j.val + 1))
    have ha_pos : ∀ i : ι, 0 < a i := by
      rintro (j | j)
      · simp only [a, Sum.elim_inl]
        omega
      · have hgt := hs_gt_H (Sum.inr j)
        simp only [a, Sum.elim_inr]
        omega
    have ha_lt : ∀ i : ι, a i < s i := by
      rintro (j | j)
      · have hgt := hs_gt_H (Sum.inl j)
        simp only [a, Sum.elim_inl]
        omega
      · have hgt := hs_gt_H (Sum.inr j)
        simp only [a, Sum.elim_inr]
        omega
    let crt :=
      Nat.chineseRemainderOfFinset a s Finset.univ (fun i _ ↦ hs_ne_zero i) hs_pairwise
    let r : ℕ := crt.val
    have hr_mod : ∀ i : ι, r ≡ a i [MOD s i] := fun i ↦ crt.property i (Finset.mem_univ i)
    let M : ℕ := ∏ i : ι, s i
    have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hs_ne_zero i)
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
    have hr_coprime : r.Coprime M := by
      refine Nat.coprime_prod_right_iff.mpr (fun i _ ↦ ?_)
      rw [Nat.coprime_comm, (hs_prime i).coprime_iff_not_dvd]
      intro hdvd
      have hdvd_a : s i ∣ a i := (Nat.ModEq.dvd_iff (hr_mod i) dvd_rfl).mp hdvd
      exact (Nat.le_of_dvd (ha_pos i) hdvd_a).not_gt (ha_lt i)
    obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max B (M + H)) hM_ne hr_coprime
    have hBq : B < q := (le_max_left B (M + H)).trans_lt hq_gt
    have hMHq : M + H < q := (le_max_right B (M + H)).trans_lt hq_gt
    refine ⟨q, hBq, by omega, hq_prime, fun p hlo hhi hp ↦ ?_⟩
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · let k : ℕ := q - p
      let j : Fin H := ⟨k - 1, by omega⟩
      let i : ι := Sum.inl j
      have hs_dvd_M : s i ∣ M := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
      have hsi_le_M : s i ≤ M := Nat.le_of_dvd hM_pos hs_dvd_M
      have hai : a i = k := by
        simp only [a, i, j, Sum.elim_inl]
        omega
      have hq_mod_si : q ≡ k [MOD s i] :=
        (hq_mod.of_dvd hs_dvd_M).trans (hai ▸ hr_mod i)
      have hpk : p + k = q := by omega
      have hp_mod_zero : p ≡ 0 [MOD s i] := by
        refine Nat.ModEq.add_right_cancel' k ?_
        simpa [hpk, Nat.zero_add] using hq_mod_si
      have hsi_dvd_p : s i ∣ p := Nat.modEq_zero_iff_dvd.mp hp_mod_zero
      have hsi_eq_p : s i = p := (Nat.prime_dvd_prime_iff_eq (hs_prime i) hp).mp hsi_dvd_p
      omega
    · rfl
    · let k : ℕ := p - q
      let j : Fin H := ⟨k - 1, by omega⟩
      let i : ι := Sum.inr j
      have hs_dvd_M : s i ∣ M := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
      have hsi_le_M : s i ≤ M := Nat.le_of_dvd hM_pos hs_dvd_M
      have hai : a i = s i - k := by
        simp only [a, i, j, Sum.elim_inr]
        omega
      have hq_mod_si : q ≡ s i - k [MOD s i] :=
        (hq_mod.of_dvd hs_dvd_M).trans (hai ▸ hr_mod i)
      have hqk : q + k = p := by omega
      have hgt_si : H < s i := hs_gt_H i
      have hsub_add : s i - k + k = s i := by omega
      have hp_mod_zero : p ≡ 0 [MOD s i] := by
        have hp_mod_si : p ≡ s i [MOD s i] := by
          simpa [hqk, hsub_add] using hq_mod_si.add_right k
        exact hp_mod_si.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      have hsi_dvd_p : s i ∣ p := Nat.modEq_zero_iff_dvd.mp hp_mod_zero
      have hsi_eq_p : s i = p := (Nat.prime_dvd_prime_iff_eq (hs_prime i) hp).mp hsi_dvd_p
      omega

/-- For every bilateral gap parameter `H : ℕ`, `H`-isolated primes occur frequently along
`Filter.atTop`. -/
theorem frequently_isIsolatedPrime (H : ℕ) :
    ∃ᶠ q in Filter.atTop, IsIsolatedPrime H q :=
  Filter.frequently_atTop'.mpr (exists_prime_gt_isIsolatedPrime H)

/-- For every bilateral gap parameter `H : ℕ`, the set `{q : ℕ | Nat.IsIsolatedPrime H q}` of
`H`-isolated primes is infinite. -/
theorem infinite_isIsolatedPrime (H : ℕ) :
    {q : ℕ | IsIsolatedPrime H q}.Infinite :=
  Nat.frequently_atTop_iff_infinite.mp (frequently_isIsolatedPrime H)

/-- For every lower bound `d : ℕ` and bilateral gap parameter `H : ℕ`, the set of `H`-isolated
primes strictly exceeding `d` is infinite. -/
theorem infinite_gt_and_isIsolatedPrime (d H : ℕ) :
    {q : ℕ | d < q ∧ IsIsolatedPrime H q}.Infinite := by
  refine Nat.frequently_atTop_iff_infinite.mp (Filter.frequently_atTop'.mpr fun B ↦ ?_)
  obtain ⟨q, hgt, hq⟩ := exists_prime_gt_isIsolatedPrime H (max B d)
  exact ⟨q, (le_max_left B d).trans_lt hgt, (le_max_right B d).trans_lt hgt, hq⟩

/-! ### 3. Small Obstructions and Explicit Isolated-Prime Benchmarks -/

/-- The prime `2` is never `H`-isolated for any positive gap parameter `1 ≤ H`, because its upper
neighbor `3 = 2 + 1` is prime. -/
theorem not_isIsolatedPrime_two {H : ℕ} (hH : 1 ≤ H) : ¬ IsIsolatedPrime H 2 :=
  fun h ↦ h.not_prime_add le_rfl hH Nat.prime_three

/-- The prime `3` is not `1`-isolated because its lower neighbor `2 = 3 - 1` is prime. -/
theorem not_isIsolatedPrime_one_three : ¬ IsIsolatedPrime 1 3 :=
  fun h ↦ h.not_prime_sub le_rfl le_rfl Nat.prime_two

/-- The prime `5` is `1`-isolated, as both neighbors `4` and `6` are composite. -/
theorem isIsolatedPrime_one_five : IsIsolatedPrime 1 5 := by
  refine ⟨by norm_num, by norm_num, fun p hlo hhi hp ↦ ?_⟩
  interval_cases p <;> first | rfl | exact absurd hp (by norm_num)

/-- The prime `211` is `6`-isolated, as `[205, 217]` contains no prime other than `211`. -/
theorem isIsolatedPrime_six_211 : IsIsolatedPrime 6 211 := by
  refine ⟨by norm_num, by norm_num, fun p hlo hhi hp ↦ ?_⟩
  interval_cases p <;> first | rfl | exact absurd hp (by norm_num)

end Nat
