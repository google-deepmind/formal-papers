module

public import PaperLib.GroupTheory.Order.CommutingGraph
public import PaperLib.GroupTheory.Order.PermPrimeSum

import PaperLib.NumberTheory.Analytic.PrimesModFour
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Universal Vertices, Connectedness, and Diameter of Reduced Order-Super-Commuting Graphs on Sym(n)

This module characterizes the universal (dominant) vertices, connectedness, extended diameter
bound `≤ 3`, and exact diameter `3` for the order-super-commuting graph
`Group.orderSuperCommutingGraph (Equiv.Perm (Fin n))` and its reduced graph
`Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))` (Dalal, Mukherjee, and Patra,
*Discrete Mathematics* 347 (2024), 113728):

1. **Universal vertices (`Equiv.Perm.isUniversal_orderSuperCommutingGraph_iff`)**: for `n ≥ 3`,
   the identity permutation `1` is the unique universal vertex (proved via Bertrand's postulate
   modulo `4` in doubling intervals), whereas at `n = 2` every element is universal.
2. **Connectedness and universal diameter bound
   (`Equiv.Perm.connected_reducedOrderSuperCommutingGraph_iff`,
   `Equiv.Perm.ediam_reducedOrderSuperCommutingGraph_le_three`)**: for `n ≥ 4`, the reduced graph
   is connected if and only if neither `n` nor `n - 1` is prime, in which case its extended and
   natural-number diameters are at most `3`.
3. **Exact diameter `3` (`Equiv.Perm.diam_reducedOrderSuperCommutingGraph_eq_three_iff`)**: for
   `n ≥ 4` with `n` and `n - 1` composite, exact arithmetic characterization of diameter `3` via
   disjoint prime-power partitions, together with the concrete realization on `Fin 9`.

## Main declarations

* **Universal vertices**: `Equiv.Perm.isUniversal_orderSuperCommutingGraph_iff`,
  `Equiv.Perm.universalVerts_orderSuperCommutingGraph`,
  `Equiv.Perm.universalVerts_orderSuperCommutingGraph_two`.
* **Connectedness and diameter `≤ 3`**:
  `Equiv.Perm.connected_reducedOrderSuperCommutingGraph_iff`,
  `Equiv.Perm.ediam_reducedOrderSuperCommutingGraph_le_three`,
  `Equiv.Perm.diam_reducedOrderSuperCommutingGraph_le_three`.
* **Exact diameter `3` criterion and witness**:
  `Equiv.Perm.diam_reducedOrderSuperCommutingGraph_eq_three_iff`,
  `Equiv.Perm.diam_reducedOrderSuperCommutingGraph_nine`.

## References

* Janko Bra ci c, Bojan Kuzma, *On the diameter of a super-order-commuting graph*,
  arXiv:2401.14335 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

section PermHelpers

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

private lemma primePowSum_orderOf_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.primePowSum (orderOf σ) ≤ n := by
  rcases eq_or_ne (orderOf σ) 1 with h1 | hne1
  · rw [h1, Nat.primePowSum_one]; exact Nat.zero_le n
  · rw [Nat.primePowSum_def]
    exact ((exists_orderOf_eq_iff_sum_primeFactors_pow_le.mp ⟨σ, rfl⟩).resolve_left hne1).2

end PermHelpers

/-! ### 1. Universal Vertices of the Order-Super-Commuting Graph on `Equiv.Perm (Fin n)` -/

section PermUniversal

private lemma exists_prime_pow_sum_avoiding_le_thirteen {n p : ℕ}
    (hn3 : 3 ≤ n) (hn13 : n ≤ 13) :
    ∃ (T : Finset ℕ) (α : ℕ → ℕ),
      (∀ q ∈ T, q.Prime) ∧ (∀ q ∈ T, 1 ≤ α q) ∧ p ∉ T ∧
      (∑ q ∈ T, q ^ α q = n - 1 ∨ ∑ q ∈ T, q ^ α q = n) := by
  have hsingle : ∀ q k m : ℕ, q.Prime → 1 ≤ k → p ≠ q → (q ^ k = m - 1 ∨ q ^ k = m) →
      ∃ (T : Finset ℕ) (α : ℕ → ℕ),
        (∀ r ∈ T, r.Prime) ∧ (∀ r ∈ T, 1 ≤ α r) ∧ p ∉ T ∧
        (∑ r ∈ T, r ^ α r = m - 1 ∨ ∑ r ∈ T, r ^ α r = m) :=
    fun q k _ hq hk hpq heq ↦
      ⟨{q}, fun _ ↦ k, by simpa using hq, by simpa using hk, by simpa using hpq, by simpa using heq⟩
  have hpair : ∀ q₁ q₂ k₁ m : ℕ, q₁.Prime → q₂.Prime → q₁ ≠ q₂ → 1 ≤ k₁ → p ≠ q₁ → p ≠ q₂ →
      (q₁ ^ k₁ + q₂ = m - 1 ∨ q₁ ^ k₁ + q₂ = m) →
      ∃ (T : Finset ℕ) (α : ℕ → ℕ),
        (∀ r ∈ T, r.Prime) ∧ (∀ r ∈ T, 1 ≤ α r) ∧ p ∉ T ∧
        (∑ r ∈ T, r ^ α r = m - 1 ∨ ∑ r ∈ T, r ^ α r = m) := by
    intro q₁ q₂ k₁ _ hq₁ hq₂ hq12 _ hp1 hp2 heq
    refine ⟨{q₁, q₂}, fun r ↦ if r = q₁ then k₁ else 1, ?_, ?_, by simp [hp1, hp2], ?_⟩
    · intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hq₁
      · exact (Finset.mem_singleton.mp hr') ▸ hq₂
    · intro r _; dsimp only; split_ifs <;> omega
    · rw [Finset.sum_pair hq12]; simpa [hq12.symm] using heq
  interval_cases n
  · exact if hp3 : p = 3 then
      hsingle 2 1 3 (by norm_num) le_rfl (by omega) (Or.inl (by norm_num))
    else hsingle 3 1 3 (by norm_num) le_rfl hp3 (Or.inr (by norm_num))
  · exact if hp2 : p = 2 then
      hsingle 3 1 4 (by norm_num) le_rfl (by omega) (Or.inl (by norm_num))
    else hsingle 2 2 4 (by norm_num) (by omega) hp2 (Or.inr (by norm_num))
  · exact if hp5 : p = 5 then
      hsingle 2 2 5 (by norm_num) (by omega) (by omega) (Or.inl (by norm_num))
    else hsingle 5 1 5 (by norm_num) le_rfl hp5 (Or.inr (by norm_num))
  · exact if hp5 : p = 5 then
      hpair 2 3 1 6 (by norm_num) (by norm_num) (by decide) le_rfl (by omega) (by omega)
        (Or.inl (by norm_num))
    else hsingle 5 1 6 (by norm_num) le_rfl hp5 (Or.inl (by norm_num))
  · exact if hp7 : p = 7 then
      hpair 2 3 2 7 (by norm_num) (by norm_num) (by decide) (by omega) (by omega) (by omega)
        (Or.inr (by norm_num))
    else hsingle 7 1 7 (by norm_num) le_rfl hp7 (Or.inr (by norm_num))
  · exact if hp7 : p = 7 then
      hpair 3 5 1 8 (by norm_num) (by norm_num) (by decide) le_rfl (by omega) (by omega)
        (Or.inr (by norm_num))
    else hsingle 7 1 8 (by norm_num) le_rfl hp7 (Or.inl (by norm_num))
  · exact if hp2 : p = 2 then
      hsingle 3 2 9 (by norm_num) (by omega) (by omega) (Or.inr (by norm_num))
    else hsingle 2 3 9 (by norm_num) (by omega) hp2 (Or.inl (by norm_num))
  · exact if hp3 : p = 3 then
      hpair 2 7 1 10 (by norm_num) (by norm_num) (by decide) le_rfl (by omega) (by omega)
        (Or.inl (by norm_num))
    else hsingle 3 2 10 (by norm_num) (by omega) hp3 (Or.inl (by norm_num))
  · exact if hp11 : p = 11 then
      hpair 3 7 1 11 (by norm_num) (by norm_num) (by decide) le_rfl (by omega) (by omega)
        (Or.inl (by norm_num))
    else hsingle 11 1 11 (by norm_num) le_rfl hp11 (Or.inr (by norm_num))
  · exact if hp11 : p = 11 then
      hpair 5 7 1 12 (by norm_num) (by norm_num) (by decide) le_rfl (by omega) (by omega)
        (Or.inr (by norm_num))
    else hsingle 11 1 12 (by norm_num) le_rfl hp11 (Or.inl (by norm_num))
  · exact if hp13 : p = 13 then
      hpair 5 7 1 13 (by norm_num) (by norm_num) (by decide) le_rfl (by omega) (by omega)
        (Or.inl (by norm_num))
    else hsingle 13 1 13 (by norm_num) le_rfl hp13 (Or.inr (by norm_num))

private lemma exists_prime_pow_sum_avoiding {n p : ℕ} (hn : 3 ≤ n) :
    ∃ (T : Finset ℕ) (α : ℕ → ℕ),
      (∀ q ∈ T, q.Prime) ∧ (∀ q ∈ T, 1 ≤ α q) ∧ p ∉ T ∧
      (∑ q ∈ T, q ^ α q = n - 1 ∨ ∑ q ∈ T, q ^ α q = n) := by
  have hstep : ∀ (m q r : ℕ) (T' : Finset ℕ) (α' : ℕ → ℕ),
      q.Prime → 3 ≤ m - q → m - q < q → q ≤ m → r ≠ q → r ∉ T' →
      (∀ s ∈ T', s.Prime) → (∀ s ∈ T', 1 ≤ α' s) →
      (∑ s ∈ T', s ^ α' s = (m - q) - 1 ∨ ∑ s ∈ T', s ^ α' s = m - q) →
      ∃ (T : Finset ℕ) (α : ℕ → ℕ),
        (∀ s ∈ T, s.Prime) ∧ (∀ s ∈ T, 1 ≤ α s) ∧ r ∉ T ∧
        (∑ s ∈ T, s ^ α s = m - 1 ∨ ∑ s ∈ T, s ^ α s = m) := by
    intro m q r T' α' hq hqm3 hlt hqm hrq hrT' hT' hα' hsum'
    have hqT' : q ∉ T' := by
      intro hq_mem
      have hpos : α' q ≠ 0 := Nat.pos_iff_ne_zero.mp (hα' q hq_mem)
      have hle_sum : q ≤ ∑ s ∈ T', s ^ α' s :=
        le_trans (Nat.le_self_pow hpos q)
          (Finset.single_le_sum (f := fun s ↦ s ^ α' s) (fun _ _ ↦ Nat.zero_le _) hq_mem)
      have hsum_le : ∑ s ∈ T', s ^ α' s ≤ m - q := by
        set S := ∑ s ∈ T', s ^ α' s; rcases hsum' with h | h <;> omega
      exact absurd (hle_sum.trans hsum_le) (not_le_of_gt hlt)
    refine ⟨insert q T', fun s ↦ if s = q then 1 else α' s, ?_, ?_, by simp [hrq, hrT'], ?_⟩
    · intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hq
      · exact hT' s hs'
    · intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
      · simp
      · simp [show s ≠ q from fun h ↦ hqT' (h ▸ hs'), hα' s hs']
    · rw [Finset.sum_insert hqT']
      dsimp only; simp only [↓reduceIte, pow_one]
      have hsum_eq : ∑ s ∈ T', s ^ (if s = q then 1 else α' s) = ∑ s ∈ T', s ^ α' s :=
        Finset.sum_congr rfl fun s hs ↦ by simp [show s ≠ q from fun h ↦ hqT' (h ▸ hs)]
      rw [hsum_eq]
      set S := ∑ s ∈ T', s ^ α' s
      rcases hsum' with h1 | h2 <;> omega
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hn13 : n ≤ 13
    · exact exists_prime_pow_sum_avoiding_le_thirteen hn hn13
    · have hk : 7 ≤ n / 2 := by omega
      obtain ⟨q₁, hq₁_gt, hq₁_le, hq₁_prime, _⟩ := Nat.exists_prime_mod_four_eq_one_in_double hk
      obtain ⟨q₃, hq₃_gt, hq₃_le, hq₃_prime, _⟩ := Nat.exists_prime_mod_four_eq_three_in_double hk
      have hq₁₃ : q₁ ≠ q₃ := by omega
      have hq_bounds : ∀ q, n / 2 < q → q ≤ 2 * (n / 2) → 8 ≤ q ∧ q ≤ n ∧ n - q < q :=
        fun _ _ _ ↦ by omega
      by_cases hp2 : p = 2
      · subst hp2
        have hex_q : ∃ q, q.Prime ∧ 8 ≤ q ∧ q ≤ n ∧ n - q < q ∧ q ≠ n - 2 :=
          if hq₁_eq : q₁ = n - 2 then
            let ⟨a, b, c⟩ := hq_bounds q₃ hq₃_gt hq₃_le; ⟨q₃, hq₃_prime, a, b, c, by omega⟩
          else
            let ⟨a, b, c⟩ := hq_bounds q₁ hq₁_gt hq₁_le; ⟨q₁, hq₁_prime, a, b, c, hq₁_eq⟩
        obtain ⟨q, hq_prime, _, hqn, hnq_lt, hnq_ne2⟩ := hex_q
        by_cases hrem : n - q ≤ 1
        · exact ⟨{q}, fun _ ↦ 1, by simpa using hq_prime, by simp, by simp; omega, by simp; omega⟩
        · have hrem3 : 3 ≤ n - q := by omega
          obtain ⟨T', α', hT', hα', h2T', hsum'⟩ := ih (n - q) (by omega) (p := 2) hrem3
          exact hstep n q 2 T' α' hq_prime hrem3 hnq_lt hqn (by omega) h2T' hT' hα' hsum'
      · have hex_q : ∃ q, q.Prime ∧ 8 ≤ q ∧ q ≤ n ∧ n - q < q ∧ q ≠ p :=
          if hq₁_eq : q₁ = p then
            let ⟨a, b, c⟩ := hq_bounds q₃ hq₃_gt hq₃_le; ⟨q₃, hq₃_prime, a, b, c, by omega⟩
          else
            let ⟨a, b, c⟩ := hq_bounds q₁ hq₁_gt hq₁_le; ⟨q₁, hq₁_prime, a, b, c, hq₁_eq⟩
        obtain ⟨q, hq_prime, _, hqn, hnq_lt, hqp⟩ := hex_q
        by_cases hrem1 : n - q ≤ 1
        · exact ⟨{q}, fun _ ↦ 1, by simpa using hq_prime, by simp,
            by simpa using hqp.symm, by simp; omega⟩
        · by_cases hrem2 : n - q = 2
          · refine ⟨{2, q}, fun _ ↦ 1, ?_, by simp, by simp [hp2, hqp.symm], Or.inr ?_⟩
            · intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact Nat.prime_two
              · simpa using (Finset.mem_singleton.mp hr') ▸ hq_prime
            · rw [Finset.sum_pair (by omega)]; simp; omega
          · have hrem3 : 3 ≤ n - q := by omega
            obtain ⟨T', α', hT', hα', hpT', hsum'⟩ := ih (n - q) (by omega) (p := p) hrem3
            exact hstep n q p T' α' hq_prime hrem3 hnq_lt hqn hqp.symm hpT' hT' hα' hsum'

/-- **Universal (dominant) vertices of the order-super-commuting graph on `Equiv.Perm (Fin n)`**:
for every `n ≥ 3`, the identity permutation `1` is the unique universal vertex of
`Group.orderSuperCommutingGraph (Equiv.Perm (Fin n))`. -/
theorem isUniversal_orderSuperCommutingGraph_iff {n : ℕ} (hn : 3 ≤ n)
    {x : Equiv.Perm (Fin n)} :
    (Group.orderSuperCommutingGraph (Equiv.Perm (Fin n))).IsUniversal x ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸
    Group.isUniversal_orderSuperCommutingGraph_of_mem_center (Subgroup.one_mem _)⟩
  by_contra hx1
  have hord_ne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
  set p := (orderOf x).minFac
  have hp : p.Prime := Nat.minFac_prime hord_ne1
  obtain ⟨T, α, hT, hα, hpT, hsum⟩ := exists_prime_pow_sum_avoiding (p := p) hn
  set M := ∏ q ∈ T, q ^ α q
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ pow_pos (hT q hq).pos _
  have hM_sum : ∑ r ∈ M.primeFactors, r ^ M.factorization r ≤ n := by
    rw [← Nat.primePowSum_def, Nat.primePowSum_prod_prime_pow hT hα]; omega
  obtain ⟨u, hu⟩ := exists_orderOf_eq_iff_sum_primeFactors_pow_le.mpr (Or.inr ⟨hM_pos, hM_sum⟩)
  have hp_not_dvd_M : ¬ (p ∣ M) := by
    intro hdvd
    have hp_mem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
    rw [primeFactors_prod_prime_pow hT hα] at hp_mem
    exact hpT hp_mem
  have hxu : x ≠ u := fun heq ↦ hp_not_dvd_M (hu ▸ heq ▸ Nat.minFac_dvd _)
  obtain ⟨-, w, v, hw, hv, hcomm⟩ := Group.orderSuperCommutingGraph_adj.mp (hx hxu)
  have hdvd : orderOf w ∣ M :=
    orderOf_dvd_of_commute_of_sub_one_le_sum_prime_pow hT hα (by omega) (hv.trans hu) hcomm.symm
  exact hp_not_dvd_M (dvd_trans (hw ▸ Nat.minFac_dvd _) hdvd)

/-- For every `n ≥ 3`, the universal vertex set of
`Group.orderSuperCommutingGraph (Equiv.Perm (Fin n))` is `{1}`. -/
theorem universalVerts_orderSuperCommutingGraph {n : ℕ} (hn : 3 ≤ n) :
    (Group.orderSuperCommutingGraph (Equiv.Perm (Fin n))).universalVerts = {1} :=
  Set.ext fun _ ↦ isUniversal_orderSuperCommutingGraph_iff hn

/-- Sharpness at `n = 2`: every element of `Equiv.Perm (Fin 2)` is universal in
`Group.orderSuperCommutingGraph (Equiv.Perm (Fin 2))`. -/
theorem universalVerts_orderSuperCommutingGraph_two :
    (Group.orderSuperCommutingGraph (Equiv.Perm (Fin 2))).universalVerts = _root_.Set.univ := by
  refine _root_.Set.eq_univ_of_forall fun x ↦
    Group.isUniversal_orderSuperCommutingGraph_of_mem_center
      (Subgroup.mem_center_iff.mpr fun g ↦ ?_)
  ext i; fin_cases i <;> revert x g <;> decide

end PermUniversal

/-! ### 2. Connectedness and Diameter of the Reduced Order-Super-Commuting Graph on `Sym(n)` -/

section PermConnectedAndDiam

@[reducible] private noncomputable def RVert (n : ℕ) : Type :=
  (Group.orderSuperCommutingGraph (Equiv.Perm (Fin n))).ReducedVerts

@[reducible] private noncomputable def RGraph (n : ℕ) : SimpleGraph (RVert n) :=
  Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))

private lemma exists_reducedVert_of_primePowSum_le (n : ℕ) {m : ℕ} (hn : 3 ≤ n)
    (hm : 1 < m) (hsum : Nat.primePowSum m ≤ n) :
    ∃ x : RVert n, orderOf x.val = m := by
  rw [Nat.primePowSum_def] at hsum
  obtain ⟨σ, hσ⟩ := exists_orderOf_eq_iff_sum_primeFactors_pow_le.mpr (Or.inr ⟨by omega, hsum⟩)
  have hσ1 : σ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hσ; omega
  exact ⟨⟨σ, mt (isUniversal_orderSuperCommutingGraph_iff hn).mp hσ1⟩, hσ⟩

private lemma reducedOrderSuperCommutingGraph_edist_le_one_of_dvd {n : ℕ} {x y : RVert n}
    (hdvd : orderOf y.val ∣ orderOf x.val) : (RGraph n).edist x y ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq, Group.reducedOrderSuperCommutingGraph_adj,
    Group.orderSuperCommutingGraph_adj, Subtype.ext_iff]
  rcases eq_or_ne x.val y.val with heq | hne
  · exact Or.inr heq
  · refine Or.inl
      ⟨hne, x.val, x.val ^ (orderOf x.val / orderOf y.val), rfl, ?_, Commute.self_pow _ _⟩
    have hx_pos := orderOf_pos x.val; have hy_pos := orderOf_pos y.val
    rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)]
    exact Nat.div_div_self hdvd (by omega)

private lemma reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le {n : ℕ} {x y : RVert n}
    (hsum : Nat.primePowSum (orderOf x.val) + Nat.primePowSum (orderOf y.val) ≤ n) :
    (RGraph n).edist x y ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq, Group.reducedOrderSuperCommutingGraph_adj,
    Group.orderSuperCommutingGraph_adj, Subtype.ext_iff]
  rcases eq_or_ne x.val y.val with heq | hne
  · exact Or.inr heq
  · set a := orderOf x.val; set b := orderOf y.val
    have ha_pos := orderOf_pos x.val; have hb_pos := orderOf_pos y.val
    set L := Nat.lcm a b
    have hL_pos : 0 < L := Nat.lcm_pos ha_pos hb_pos
    have hL_sum : ∑ p ∈ L.primeFactors, p ^ L.factorization p ≤ n := by
      rw [← Nat.primePowSum_def]
      exact (Nat.primePowSum_lcm_le (by omega) (by omega)).trans hsum
    obtain ⟨g, hg⟩ := exists_orderOf_eq_iff_sum_primeFactors_pow_le.mpr (Or.inr ⟨hL_pos, hL_sum⟩)
    refine Or.inl ⟨hne, g ^ (L / a), g ^ (L / b), ?_, ?_, (Commute.refl g).pow_pow _ _⟩
    · have haL : a ∣ L := Nat.dvd_lcm_left a b
      rw [orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd haL)]
      exact Nat.div_div_self haL (by omega)
    · have hbL : b ∣ L := Nat.dvd_lcm_right a b
      rw [orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hbL)]
      exact Nat.div_div_self hbL (by omega)

private lemma nine_le_of_four_le_of_not_prime {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) : 9 ≤ n := by
  by_contra hlt
  interval_cases n
  · exact hn1p (by norm_num)
  · exact hnp (by norm_num)
  · exact hn1p (by norm_num)
  · exact hnp (by norm_num)
  · exact hn1p (by norm_num)

private lemma two_mul_minFac_lt_of_sub_one_le_primePowSum {n m : ℕ} (hn : 9 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime)
    (hm_le : Nat.primePowSum m ≤ n) (hm_ge : n - 1 ≤ Nat.primePowSum m) :
    2 * m.minFac < n := by
  have hm1 : 1 < m := by
    by_contra hle1
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp at hm_ge <;> omega
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, m.minFac_dvd, by omega⟩
  by_cases hsingle : m.primeFactors = {p}
  · have hsum_eq : Nat.primePowSum m = p ^ m.factorization p := by
      rw [Nat.primePowSum_def, hsingle, Finset.sum_singleton]
    have hk_ne1 : m.factorization p ≠ 1 := by
      intro hk1
      rw [hsum_eq, hk1, pow_one] at hm_le hm_ge
      rcases (by omega : p = n - 1 ∨ p = n) with hp_sub | hp_eq
      · rw [hp_sub] at hp; exact hn1p hp
      · rw [hp_eq] at hp; exact hnp hp
    have hk_pos : 1 ≤ m.factorization p :=
      (hp.dvd_iff_one_le_factorization (by omega)).mp m.minFac_dvd
    have hp2_le : p ^ 2 ≤ n :=
      (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ m.factorization p)).trans (hsum_eq ▸ hm_le)
    rcases eq_or_ne p 2 with hp2 | hp_ne2
    · rw [hp2]; omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      nlinarith
  · have hex_q : ∃ q ∈ m.primeFactors, q ≠ p := by
      by_contra hall; push Not at hall; apply hsingle
      ext q; exact ⟨fun hq ↦ Finset.mem_singleton.mpr (hall q hq),
        fun hq ↦ Finset.mem_singleton.mp hq ▸ hp_mem⟩
    obtain ⟨q, hq_mem, hqp⟩ := hex_q
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_lt_q : p < q :=
      lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le (Nat.dvd_of_mem_primeFactors hq_mem)) hqp.symm
    have hq_pos : m.factorization q ≠ 0 :=
      Nat.pos_iff_ne_zero.mp ((hq.dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hq_mem))
    have hp_pos : m.factorization p ≠ 0 :=
      Nat.pos_iff_ne_zero.mp ((hp.dvd_iff_one_le_factorization (by omega)).mp m.minFac_dvd)
    have hq_le_pow : q ≤ q ^ m.factorization q := Nat.le_self_pow hq_pos q
    have hp_le_pow : p ≤ p ^ m.factorization p := Nat.le_self_pow hp_pos p
    have hpq_le : p ^ m.factorization p + q ^ m.factorization q ≤ Nat.primePowSum m := by
      have hpair : ({p, q} : Finset ℕ) ⊆ m.primeFactors := by
        intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hp_mem
        · exact (Finset.mem_singleton.mp hr') ▸ hq_mem
      calc p ^ m.factorization p + q ^ m.factorization q
          = ∑ r ∈ ({p, q} : Finset ℕ), r ^ m.factorization r :=
            (Finset.sum_pair (f := fun r ↦ r ^ m.factorization r) hqp.symm).symm
        _ ≤ Nat.primePowSum m := by
          rw [Nat.primePowSum_def]; exact Finset.sum_le_sum_of_subset hpair
    omega

/-- **Universal extended diameter bound `≤ 3` on `Equiv.Perm (Fin n)`**: whenever `n ≥ 4` and
neither `n` nor `n - 1` is prime, the reduced order-super-commuting graph of `Equiv.Perm (Fin n)`
has extended diameter at most `3`. -/
theorem ediam_reducedOrderSuperCommutingGraph_le_three {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).ediam ≤ 3 := by
  have hn9 : 9 ≤ n := nine_le_of_four_le_of_not_prime hn hnp hn1p
  obtain ⟨τ, hτ⟩ := exists_reducedVert_of_primePowSum_le n (by omega)
    (by decide : 1 < 2) (by rw [Nat.primePowSum_prime Nat.prime_two]; omega)
  have h_edist_tau_le_two : ∀ z : RVert n, (RGraph n).edist z τ ≤ 2 := by
    intro z
    have hz1 : z.val ≠ 1 := mt (isUniversal_orderSuperCommutingGraph_iff (by omega)).mpr z.property
    have hord_gt1 : 1 < orderOf z.val := by
      have := orderOf_pos z.val; have := mt orderOf_eq_one_iff.mp hz1; omega
    set r := (orderOf z.val).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hr_le_n : r ≤ n :=
      (Nat.minFac_le_primePowSum hord_gt1).trans (primePowSum_orderOf_le z.val)
    have hr_le_sub2 : r ≤ n - 2 := by
      by_contra hgt
      rcases (by omega : r = n - 1 ∨ r = n) with hr_sub | hr_eq
      · rw [hr_sub] at hr; exact hn1p hr
      · rw [hr_eq] at hr; exact hnp hr
    obtain ⟨zr, hzr⟩ := exists_reducedVert_of_primePowSum_le n (by omega) hr.one_lt
      (by rw [Nat.primePowSum_prime hr]; exact hr_le_n)
    have h1 : (RGraph n).edist z zr ≤ 1 :=
      reducedOrderSuperCommutingGraph_edist_le_one_of_dvd (hzr ▸ Nat.minFac_dvd _)
    have h2 : (RGraph n).edist zr τ ≤ 1 := by
      refine reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le ?_
      rw [hzr, hτ, Nat.primePowSum_prime hr, Nat.primePowSum_prime Nat.prime_two]; omega
    exact SimpleGraph.edist_triangle.trans (add_le_add h1 h2)
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  have hx1 : x.val ≠ 1 := mt (isUniversal_orderSuperCommutingGraph_iff (by omega)).mpr x.property
  have hy1 : y.val ≠ 1 := mt (isUniversal_orderSuperCommutingGraph_iff (by omega)).mpr y.property
  have hx_gt1 : 1 < orderOf x.val := by
    have := orderOf_pos x.val; have := mt orderOf_eq_one_iff.mp hx1; omega
  have hy_gt1 : 1 < orderOf y.val := by
    have := orderOf_pos y.val; have := mt orderOf_eq_one_iff.mp hy1; omega
  have hx_le : Nat.primePowSum (orderOf x.val) ≤ n := primePowSum_orderOf_le x.val
  have hy_le : Nat.primePowSum (orderOf y.val) ≤ n := primePowSum_orderOf_le y.val
  by_cases hx_small : Nat.primePowSum (orderOf x.val) ≤ n - 2
  · have hx_tau : (RGraph n).edist x τ ≤ 1 := by
      refine reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le ?_
      rw [hτ, Nat.primePowSum_prime Nat.prime_two]; omega
    calc (RGraph n).edist x y ≤ (RGraph n).edist x τ + (RGraph n).edist τ y :=
          SimpleGraph.edist_triangle
      _ = (RGraph n).edist x τ + (RGraph n).edist y τ := by
          rw [SimpleGraph.edist_comm (u := τ) (v := y)]
      _ ≤ 1 + 2 := add_le_add hx_tau (h_edist_tau_le_two y)
      _ = 3 := rfl
  · by_cases hy_small : Nat.primePowSum (orderOf y.val) ≤ n - 2
    · have hy_tau : (RGraph n).edist y τ ≤ 1 := by
        refine reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le ?_
        rw [hτ, Nat.primePowSum_prime Nat.prime_two]; omega
      calc (RGraph n).edist x y ≤ (RGraph n).edist x τ + (RGraph n).edist τ y :=
            SimpleGraph.edist_triangle
        _ = (RGraph n).edist x τ + (RGraph n).edist y τ := by
            rw [SimpleGraph.edist_comm (u := τ) (v := y)]
        _ ≤ 2 + 1 := add_le_add (h_edist_tau_le_two x) hy_tau
        _ = 3 := rfl
    · set p := (orderOf x.val).minFac; set q := (orderOf y.val).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have h2p : 2 * p < n :=
        two_mul_minFac_lt_of_sub_one_le_primePowSum hn9 hnp hn1p hx_le (by omega)
      have h2q : 2 * q < n :=
        two_mul_minFac_lt_of_sub_one_le_primePowSum hn9 hnp hn1p hy_le (by omega)
      obtain ⟨xp, hxp⟩ := exists_reducedVert_of_primePowSum_le n (by omega) hp.one_lt
        (by rw [Nat.primePowSum_prime hp]; omega)
      obtain ⟨yq, hyq⟩ := exists_reducedVert_of_primePowSum_le n (by omega) hq.one_lt
        (by rw [Nat.primePowSum_prime hq]; omega)
      have h1 : (RGraph n).edist x xp ≤ 1 :=
        reducedOrderSuperCommutingGraph_edist_le_one_of_dvd (hxp ▸ Nat.minFac_dvd _)
      have h2 : (RGraph n).edist xp yq ≤ 1 := by
        refine reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le ?_
        rw [hxp, hyq, Nat.primePowSum_prime hp, Nat.primePowSum_prime hq]; omega
      have h3 : (RGraph n).edist yq y ≤ 1 := by
        rw [SimpleGraph.edist_comm]
        exact reducedOrderSuperCommutingGraph_edist_le_one_of_dvd (hyq ▸ Nat.minFac_dvd _)
      calc (RGraph n).edist x y ≤ (RGraph n).edist x xp + (RGraph n).edist xp y :=
            SimpleGraph.edist_triangle
        _ ≤ (RGraph n).edist x xp + ((RGraph n).edist xp yq + (RGraph n).edist yq y) :=
            add_le_add_right SimpleGraph.edist_triangle _
        _ ≤ 1 + (1 + 1) := add_le_add h1 (add_le_add h2 h3)
        _ = 3 := rfl

/-- Natural-number diameter bound `diam ≤ 3` for the reduced order-super-commuting graph on
`Equiv.Perm (Fin n)` when `n ≥ 4` and neither `n` nor `n - 1` is prime. -/
theorem diam_reducedOrderSuperCommutingGraph_le_three {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam ≤ 3 := by
  have hed := ediam_reducedOrderSuperCommutingGraph_le_three hn hnp hn1p
  have hne_top : (RGraph n).ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed
  rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top]
  exact hed

private lemma not_connected_reducedOrderSuperCommutingGraph_of_prime_order {n m : ℕ}
    (hn : 4 ≤ n) (hm_prime : m.Prime) (hm_ge : n - 1 ≤ m) (hm_le : m ≤ n) :
    ¬ (RGraph n).Connected := by
  intro hconn
  obtain ⟨xw, hxw⟩ := exists_reducedVert_of_primePowSum_le n (by omega) hm_prime.one_lt
    (by rw [Nat.primePowSum_prime hm_prime]; exact hm_le)
  obtain ⟨xz, hxz⟩ := exists_reducedVert_of_primePowSum_le n (by omega) (by decide : 1 < 2)
    (by rw [Nat.primePowSum_prime Nat.prime_two]; omega)
  obtain ⟨p⟩ := hconn xw xz
  have hinv : ∀ {u v : RVert n}, (RGraph n).Walk u v → orderOf u.val = m → orderOf v.val = m := by
    intro u v walk
    induction walk with
    | nil => exact id
    | @cons a b c hadj q ih =>
      intro ha
      rw [Group.reducedOrderSuperCommutingGraph_adj, Group.orderSuperCommutingGraph_adj] at hadj
      obtain ⟨-, w', v', hw', hv', hcomm⟩ := hadj
      have hdvd : orderOf v' ∣ ∏ r ∈ ({m} : Finset ℕ), r ^ (fun _ ↦ 1) r := by
        refine orderOf_dvd_of_commute_of_sub_one_le_sum_prime_pow
          (by simpa using hm_prime) (by simp) (by simpa using hm_ge) ?_ hcomm
        simpa [ha] using hw'
      simp only [Finset.prod_singleton, pow_one] at hdvd
      have hb1 : b.val ≠ 1 :=
        mt (isUniversal_orderSuperCommutingGraph_iff (by omega)).mpr b.property
      have hvb_ne1 : orderOf v' ≠ 1 := by rw [hv']; exact mt orderOf_eq_one_iff.mp hb1
      exact ih (hv'.symm.trans (((Nat.dvd_prime hm_prime).mp hdvd).resolve_left hvb_ne1))
  have heq : orderOf xz.val = m := hinv p hxw
  rw [hxz] at heq; have := hm_prime.two_le; omega

/-- **Connectedness criterion for the reduced order-super-commuting graph on `Equiv.Perm (Fin n)`**:
for every `n ≥ 4`, `Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))` is connected if
and only if neither `n` nor `n - 1` is prime. -/
theorem connected_reducedOrderSuperCommutingGraph_iff {n : ℕ} (hn : 4 ≤ n) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).Connected ↔
      ¬ n.Prime ∧ ¬ (n - 1).Prime := by
  refine ⟨fun hconn ↦ ⟨fun hnp ↦ ?_, fun hn1p ↦ ?_⟩, fun ⟨hnp, hn1p⟩ ↦ ?_⟩
  · exact not_connected_reducedOrderSuperCommutingGraph_of_prime_order
      hn hnp (by omega) le_rfl hconn
  · exact not_connected_reducedOrderSuperCommutingGraph_of_prime_order
      hn hn1p le_rfl (by omega) hconn
  · obtain ⟨τ, _⟩ := exists_reducedVert_of_primePowSum_le n (by omega) (by decide : 1 < 2)
      (by rw [Nat.primePowSum_prime Nat.prime_two]; omega)
    have : Nonempty (RVert n) := ⟨τ⟩
    have hed := ediam_reducedOrderSuperCommutingGraph_le_three hn hnp hn1p
    exact SimpleGraph.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hed)

end PermConnectedAndDiam

/-! ### 3. Exact Diameter-`3` Criterion on `Equiv.Perm (Fin n)` and `Fin 9` Witness -/

section PermDiamThree

/-- **Exact arithmetic characterization of diameter `3` for `Equiv.Perm (Fin n)`**: for `n ≥ 4`
with `n` and `n - 1` composite, the reduced order-super-commuting graph of `Equiv.Perm (Fin n)`
has diameter `3` if and only if there exist nonempty disjoint sets of primes
`T₁, T₂ ⊆ {2, ..., n}` and positive exponents `α, β` such that
`∑ p ∈ T₁, p ^ α p ∈ {n - 1, n}`, `∑ q ∈ T₂, q ^ β q ≤ n`, and `n < p + ∑ q ∈ T₂, q ^ β q` for
every `p ∈ T₁`. -/
theorem diam_reducedOrderSuperCommutingGraph_eq_three_iff {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 ↔
      ∃ T₁ T₂ : Finset ℕ, T₁.Nonempty ∧ T₂.Nonempty ∧ _root_.Disjoint T₁ T₂ ∧
        (∀ p ∈ T₁, p.Prime ∧ p ≤ n) ∧ (∀ q ∈ T₂, q.Prime ∧ q ≤ n) ∧
        ∃ α β : ℕ → ℕ, (∀ p ∈ T₁, 0 < α p) ∧ (∀ q ∈ T₂, 0 < β q) ∧
          (∑ p ∈ T₁, p ^ α p = n - 1 ∨ ∑ p ∈ T₁, p ^ α p = n) ∧
          ∑ q ∈ T₂, q ^ β q ≤ n ∧
          ∀ p ∈ T₁, n < p + ∑ q ∈ T₂, q ^ β q := by
  have hed_le : (RGraph n).ediam ≤ 3 := ediam_reducedOrderSuperCommutingGraph_le_three hn hnp hn1p
  have hed_ne_top : (RGraph n).ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed_le
  constructor
  · intro hdiam
    have hed_eq : (RGraph n).ediam = 3 := by
      have hcast := SimpleGraph.natCast_diam_eq_ediam_iff.mpr hed_ne_top
      rw [← hcast, hdiam]; rfl
    obtain ⟨τ, hτ⟩ := exists_reducedVert_of_primePowSum_le n (by omega) (by decide : 1 < 2)
      (by rw [Nat.primePowSum_prime Nat.prime_two]; omega)
    have : Nonempty (RVert n) := ⟨τ⟩
    obtain ⟨x, y, hxy_edist⟩ := SimpleGraph.exists_edist_eq_ediam_of_finite (G := RGraph n)
    rw [hed_eq] at hxy_edist
    have h_not_both_small :
        ¬ (Nat.primePowSum (orderOf x.val) ≤ n - 2 ∧ Nat.primePowSum (orderOf y.val) ≤ n - 2) := by
      rintro ⟨hx_sm, hy_sm⟩
      have hx_tau : (RGraph n).edist x τ ≤ 1 := by
        refine reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le ?_
        rw [hτ, Nat.primePowSum_prime Nat.prime_two]; omega
      have hy_tau : (RGraph n).edist y τ ≤ 1 := by
        refine reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le ?_
        rw [hτ, Nat.primePowSum_prime Nat.prime_two]; omega
      have hle2 : (RGraph n).edist x y ≤ 2 := by
        calc (RGraph n).edist x y ≤ (RGraph n).edist x τ + (RGraph n).edist τ y :=
              SimpleGraph.edist_triangle
          _ = (RGraph n).edist x τ + (RGraph n).edist y τ := by
              rw [SimpleGraph.edist_comm (u := τ) (v := y)]
          _ ≤ 1 + 1 := add_le_add hx_tau hy_tau
          _ = 2 := rfl
      rw [hxy_edist] at hle2; exact absurd hle2 (by decide)
    suffices h_of_ge : ∀ a b : RVert n,
        (RGraph n).edist a b = 3 → n - 1 ≤ Nat.primePowSum (orderOf a.val) →
        ∃ T₁ T₂ : Finset ℕ, T₁.Nonempty ∧ T₂.Nonempty ∧ _root_.Disjoint T₁ T₂ ∧
          (∀ p ∈ T₁, p.Prime ∧ p ≤ n) ∧ (∀ q ∈ T₂, q.Prime ∧ q ≤ n) ∧
          ∃ α β : ℕ → ℕ, (∀ p ∈ T₁, 0 < α p) ∧ (∀ q ∈ T₂, 0 < β q) ∧
            (∑ p ∈ T₁, p ^ α p = n - 1 ∨ ∑ p ∈ T₁, p ^ α p = n) ∧
            ∑ q ∈ T₂, q ^ β q ≤ n ∧
            ∀ p ∈ T₁, n < p + ∑ q ∈ T₂, q ^ β q by
      have hx_le_n : Nat.primePowSum (orderOf x.val) ≤ n := primePowSum_orderOf_le x.val
      by_cases hx_ge : n - 1 ≤ Nat.primePowSum (orderOf x.val)
      · exact h_of_ge x y hxy_edist hx_ge
      · exact h_of_ge y x (by rw [SimpleGraph.edist_comm]; exact hxy_edist) (by omega)
    intro a b hab_edist ha_ge
    have ha1 : a.val ≠ 1 := mt (isUniversal_orderSuperCommutingGraph_iff (by omega)).mpr a.property
    have hb1 : b.val ≠ 1 := mt (isUniversal_orderSuperCommutingGraph_iff (by omega)).mpr b.property
    have ha_gt1 : 1 < orderOf a.val := by
      have := orderOf_pos a.val; have := mt orderOf_eq_one_iff.mp ha1; omega
    have hb_gt1 : 1 < orderOf b.val := by
      have := orderOf_pos b.val; have := mt orderOf_eq_one_iff.mp hb1; omega
    have ha_le : Nat.primePowSum (orderOf a.val) ≤ n := primePowSum_orderOf_le a.val
    have hb_le : Nat.primePowSum (orderOf b.val) ≤ n := primePowSum_orderOf_le b.val
    have hex_zp : ∀ {p : ℕ}, p ∈ (orderOf a.val).primeFactors →
        ∃ zp : RVert n, orderOf zp.val = p ∧ (RGraph n).edist a zp ≤ 1 := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_le_n : p ≤ n :=
        (Nat.prime_le_primePowSum_of_mem_primeFactors (by omega) hp).trans ha_le
      obtain ⟨zp, hzp⟩ := exists_reducedVert_of_primePowSum_le n (by omega) hpp.one_lt
        (by rw [Nat.primePowSum_prime hpp]; exact hp_le_n)
      exact ⟨zp, hzp, reducedOrderSuperCommutingGraph_edist_le_one_of_dvd
        (hzp ▸ Nat.dvd_of_mem_primeFactors hp)⟩
    refine ⟨(orderOf a.val).primeFactors, (orderOf b.val).primeFactors,
      Nat.nonempty_primeFactors.mpr ha_gt1, Nat.nonempty_primeFactors.mpr hb_gt1, ?_,
      fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.prime_le_primePowSum_of_mem_primeFactors (by omega) hp).trans ha_le⟩,
      fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.prime_le_primePowSum_of_mem_primeFactors (by omega) hq).trans hb_le⟩,
      (orderOf a.val).factorization, (orderOf b.val).factorization,
      fun p hp ↦ ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp),
      fun q hq ↦ ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hq),
      ?_, by rw [← Nat.primePowSum_def]; exact hb_le, ?_⟩
    · rw [Finset.disjoint_left]
      intro p hpa hpb
      obtain ⟨zp, hzp, h1⟩ := hex_zp hpa
      have h2 : (RGraph n).edist zp b ≤ 1 := by
        rw [SimpleGraph.edist_comm]
        exact reducedOrderSuperCommutingGraph_edist_le_one_of_dvd
          (hzp ▸ Nat.dvd_of_mem_primeFactors hpb)
      have hle2 : (RGraph n).edist a b ≤ 2 := SimpleGraph.edist_triangle.trans (add_le_add h1 h2)
      rw [hab_edist] at hle2; exact absurd hle2 (by decide)
    · rw [← Nat.primePowSum_def]; omega
    · intro p hp
      by_contra hle
      obtain ⟨zp, hzp, h1⟩ := hex_zp hp
      have h2 : (RGraph n).edist zp b ≤ 1 := by
        refine reducedOrderSuperCommutingGraph_edist_le_one_of_sum_le ?_
        rw [hzp, Nat.primePowSum_prime (Nat.prime_of_mem_primeFactors hp), Nat.primePowSum_def]
        omega
      have hle2 : (RGraph n).edist a b ≤ 2 := SimpleGraph.edist_triangle.trans (add_le_add h1 h2)
      rw [hab_edist] at hle2; exact absurd hle2 (by decide)
  · rintro ⟨T₁, T₂, ⟨p₁, hp₁⟩, ⟨q₂, hq₂⟩, hdisj, hT₁, hT₂, α, β, hα, hβ, hsum₁, hsum₂, hgt⟩
    set m₁ := ∏ p ∈ T₁, p ^ α p; set m₂ := ∏ q ∈ T₂, q ^ β q
    have hm₁_gt1 : 1 < m₁ := by
      have h1 : 2 ≤ p₁ ^ α p₁ := le_trans (hT₁ p₁ hp₁).1.two_le
        (Nat.le_self_pow (by have := hα p₁ hp₁; omega) p₁)
      have h2 : p₁ ^ α p₁ ≤ m₁ :=
        Finset.single_le_prod (f := fun p ↦ p ^ α p) (fun p hp ↦ pow_pos (hT₁ p hp).1.pos _) hp₁
      omega
    have hm₂_gt1 : 1 < m₂ := by
      have h1 : 2 ≤ q₂ ^ β q₂ := le_trans (hT₂ q₂ hq₂).1.two_le
        (Nat.le_self_pow (by have := hβ q₂ hq₂; omega) q₂)
      have h2 : q₂ ^ β q₂ ≤ m₂ :=
        Finset.single_le_prod (f := fun q ↦ q ^ β q) (fun q hq ↦ pow_pos (hT₂ q hq).1.pos _) hq₂
      omega
    obtain ⟨u, hu⟩ := exists_reducedVert_of_primePowSum_le n (by omega) hm₁_gt1
      (by rw [Nat.primePowSum_prod_prime_pow (fun p hp ↦ (hT₁ p hp).1) (fun p hp ↦ hα p hp)]; omega)
    obtain ⟨v, hv⟩ := exists_reducedVert_of_primePowSum_le n (by omega) hm₂_gt1
      (by
        rw [Nat.primePowSum_prod_prime_pow (fun q hq ↦ (hT₂ q hq).1) (fun q hq ↦ hβ q hq)]
        exact hsum₂)
    have h_not_le2 : ¬ ((RGraph n).edist u v ≤ 2) := by
      intro hle2
      have hne_top : (RGraph n).edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle2
      obtain ⟨walk, hwalk_len⟩ :=
        (SimpleGraph.edist_ne_top_iff_reachable.mp hne_top).exists_walk_length_eq_edist
      have hlen_le2 : walk.length ≤ 2 := by
        rw [← Nat.cast_le (α := ℕ∞), hwalk_len]; exact hle2
      have hdvd_m₁ : ∀ {w : RVert n}, (RGraph n).Adj u w → orderOf w.val ∣ m₁ := by
        intro w hadj
        rw [Group.reducedOrderSuperCommutingGraph_adj, Group.orderSuperCommutingGraph_adj] at hadj
        obtain ⟨-, u', w', hu', hw', hcomm⟩ := hadj
        rw [← hw']
        exact orderOf_dvd_of_commute_of_sub_one_le_sum_prime_pow
          (fun p hp ↦ (hT₁ p hp).1) (fun p hp ↦ hα p hp) (by omega) (hu'.trans hu) hcomm
      have hcontra_dvd : m₂ ∣ m₁ → False := by
        intro hdvd
        have hq₂_dvd : q₂ ∣ m₁ := dvd_trans
          (dvd_trans (dvd_pow_self q₂ (by have := hβ q₂ hq₂; omega))
            (Finset.dvd_prod_of_mem (fun q ↦ q ^ β q) hq₂)) hdvd
        have hq₂_mem : q₂ ∈ m₁.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨(hT₂ q₂ hq₂).1, hq₂_dvd, by omega⟩
        rw [primeFactors_prod_prime_pow (fun p hp ↦ (hT₁ p hp).1) (fun p hp ↦ hα p hp)] at hq₂_mem
        exact Finset.disjoint_left.mp hdisj hq₂_mem hq₂
      match walk with
      | .nil => exact hcontra_dvd ((hu.symm.trans hv) ▸ dvd_rfl)
      | .cons hadj .nil => exact hcontra_dvd (hv ▸ hdvd_m₁ hadj)
      | .cons hadj_uw (.cons hadj_wv .nil) =>
        have hw_dvd := hdvd_m₁ hadj_uw
        rename_i w
        have hw1 : w.val ≠ 1 :=
          mt (isUniversal_orderSuperCommutingGraph_iff (by omega)).mpr w.property
        have hw_gt1 : 1 < orderOf w.val := by
          have := orderOf_pos w.val; have := mt orderOf_eq_one_iff.mp hw1; omega
        set p₀ := (orderOf w.val).minFac
        have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
        have hp₀_T₁ : p₀ ∈ T₁ := by
          have hmem : p₀ ∈ m₁.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp₀, dvd_trans (Nat.minFac_dvd _) hw_dvd, by omega⟩
          rwa [primeFactors_prod_prime_pow (fun p hp ↦ (hT₁ p hp).1) (fun p hp ↦ hα p hp)] at hmem
        have hp₀_not_T₂ : p₀ ∉ T₂ := Finset.disjoint_left.mp hdisj hp₀_T₁
        rw [Group.reducedOrderSuperCommutingGraph_adj,
          Group.orderSuperCommutingGraph_adj] at hadj_wv
        obtain ⟨-, w₂, v', hw₂, hv', hcomm⟩ := hadj_wv
        have hw₂_pos := orderOf_pos w₂
        have hp₀_dvd_w₂ : p₀ ∣ orderOf w₂ := hw₂ ▸ Nat.minFac_dvd _
        set z := w₂ ^ (orderOf w₂ / p₀)
        have hz_ord : orderOf z = p₀ := by
          rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp₀_dvd_w₂)]
          exact Nat.div_div_self hp₀_dvd_w₂ (by omega)
        have hzv'_comm : Commute z v' := hcomm.pow_left _
        have hcop : Nat.Coprime (orderOf z) (orderOf v') := by
          rw [hz_ord, hv', hv]
          refine hp₀.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hmem : p₀ ∈ m₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hdvd, by omega⟩
          rw [primeFactors_prod_prime_pow (fun q hq ↦ (hT₂ q hq).1) (fun q hq ↦ hβ q hq)] at hmem
          exact hp₀_not_T₂ hmem
        have hprod_ord : orderOf (z * v') = p₀ * m₂ := by
          rw [hzv'_comm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hz_ord, hv', hv]
        have hprod_sum : Nat.primePowSum (p₀ * m₂) ≤ n :=
          hprod_ord ▸ primePowSum_orderOf_le (z * v')
        let β' : ℕ → ℕ := fun q ↦ if q = p₀ then 1 else β q
        have hprod_eq_val : ∏ q ∈ insert p₀ T₂, q ^ β' q = p₀ * m₂ := by
          rw [Finset.prod_insert hp₀_not_T₂]
          have h1 : p₀ ^ β' p₀ = p₀ := by simp [β']
          have h2 : ∏ q ∈ T₂, q ^ β' q = m₂ := Finset.prod_congr rfl fun q hq ↦ by
            simp [β', show q ≠ p₀ from fun e ↦ hp₀_not_T₂ (e ▸ hq)]
          rw [h1, h2]
        have hprod_eq : Nat.primePowSum (p₀ * m₂) = p₀ + ∑ q ∈ T₂, q ^ β q := by
          rw [← hprod_eq_val, Nat.primePowSum_prod_prime_pow]
          · rw [Finset.sum_insert hp₀_not_T₂]
            have h1 : p₀ ^ β' p₀ = p₀ := by simp [β']
            have h2 : ∑ q ∈ T₂, q ^ β' q = ∑ q ∈ T₂, q ^ β q := Finset.sum_congr rfl fun q hq ↦ by
              simp [β', show q ≠ p₀ from fun e ↦ hp₀_not_T₂ (e ▸ hq)]
            rw [h1, h2]
          · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hp₀
            · exact (hT₂ q hq').1
          · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
            · simp [β']
            · dsimp only [β']; split_ifs with h
              · exact absurd (h ▸ hq') hp₀_not_T₂
              · exact hβ q hq'
        have hlt := hgt p₀ hp₀_T₁
        omega
      | .cons _ (.cons _ (.cons _ _)) =>
        simp only [SimpleGraph.Walk.length_cons] at hlen_le2; omega
    have hed_ge3 : 3 ≤ (RGraph n).edist u v := by
      by_contra hlt3
      apply h_not_le2
      cases h : (RGraph n).edist u v with
      | top => rw [h] at hlt3; exact absurd hlt3 (by decide)
      | coe k =>
        rw [h, ← Nat.cast_ofNat, Nat.cast_le] at hlt3
        exact_mod_cast (by omega : k ≤ 2)
    have hed_eq : (RGraph n).ediam = 3 :=
      le_antisymm hed_le (hed_ge3.trans SimpleGraph.edist_le_ediam)
    have hcast := SimpleGraph.natCast_diam_eq_ediam_iff.mpr hed_ne_top
    rw [hed_eq] at hcast
    exact_mod_cast hcast

/-- Concrete diameter-`3` witness on `Equiv.Perm (Fin 9)` via `T₁ = {3}` (`3^2 = 9`) and
`T₂ = {7}` (`7^1 = 7 ≤ 9`, `3 + 7 = 10 > 9`). -/
theorem diam_reducedOrderSuperCommutingGraph_nine :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 9))).diam = 3 := by
  refine (diam_reducedOrderSuperCommutingGraph_eq_three_iff
    (by omega) (by norm_num) (by norm_num)).mpr ?_
  refine ⟨{3}, {7}, Finset.singleton_nonempty 3, Finset.singleton_nonempty 7,
    by decide, ?_, ?_, fun _ ↦ 2, fun _ ↦ 1, by simp, by simp,
    Or.inr (by norm_num), by norm_num, ?_⟩
  · intro p hp; rw [Finset.mem_singleton.mp hp]; exact ⟨by norm_num, by omega⟩
  · intro q hq; rw [Finset.mem_singleton.mp hq]; exact ⟨by norm_num, by omega⟩
  · intro p hp; rw [Finset.mem_singleton.mp hp]; norm_num

end PermDiamThree

end Equiv.Perm
