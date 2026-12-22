module

public import PaperLib.Combinatorics.ExtremalGraphTheory.WeightedHypergraphTuran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Positivity

/-!
# Multigraph Product Extremal Numbers and Turán Constructions

This module develops the discrete integral AM–GM inequality, multiplicity-product Turán extremal
numbers and densities for `(s, q)`-multigraphs (Mubayi–Terry 2019, 2020), the generalized
Turán multigraph family `T_{r,d}(a, n)` with its extremal edge-sum and edge-product invariants
`Σ_{r,d}(a, n)` and `Π_{r,d}(a, n)`, and the Day–Falgas-Ravry–Treglown (2022) conjecture on
`ex_Π(n, s, Σ_{r,d}(a, s)) = Π_{r,d}(a, n)`.

## Main declarations

- `Finset.prod_le_pow_mul_pow_of_sum_eq`, `Finset.prod_le_mul_pow_mul_pow_of_le_pred`,
  `Finset.prod_lt_mul_pow_mul_pow_of_lt_pred`,
  `Finset.eq_or_eq_succ_of_prod_eq_pow_mul_pow`: integral AM–GM bounds and equality
  characterization for integer sequences with fixed sum.
- `ExtremalMultigraph.uniformTotalProd`, `ExtremalMultigraph.IsSQMultigraph`,
  `ExtremalMultigraph.isSQMultigraph_iff_isWeightedFree`, `ExtremalMultigraph.prodExtremal`,
  `ExtremalMultigraph.prodDensity`: multiplicity product, `(s, q)`-multigraphs, product extremal
  numbers `ex_Π(n, s, q)`, and limiting product densities `ex_Π(s, q)` on canonical `Finset V → ℕ`
  edge-weightings.
- `ExtremalMultigraph.exists_isSQMultigraph_edgeTotalProd_eq`,
  `ExtremalMultigraph.prodExtremal_rpow_antitone_step`,
  `ExtremalMultigraph.tendsto_prodExtremal_rpow`,
  `ExtremalMultigraph.uniformTotalWeight_le_of_isSQMultigraph`: attainment, Katona–Nemetz–Simonovits
  averaging monotonicity for the normalized product `ex_Π(n, s, q)^{1 / C(n, 2)}`, and edge-sum
  averaging upper bounds.
- `ExtremalMultigraph.turanWeight`, `ExtremalMultigraph.IsTuranMultigraph`,
  `ExtremalMultigraph.turanMaxEdges`, `ExtremalMultigraph.turanMaxProd`,
  `ExtremalMultigraph.isSQMultigraph_of_isTuranMultigraph`,
  `ExtremalMultigraph.turanMaxProd_le_prodExtremal`: the Turán multigraph family `T_{r,d}(a, n)`,
  edge-sum/product maxima `Σ_{r,d}(a, n)` and `Π_{r,d}(a, n)`, and the canonical lower bound
  `Π_{r,d}(a, n) ≤ ex_Π(n, s, Σ_{r,d}(a, s))`.
- `ExtremalMultigraph.DayFalgasRavryTreglownConjecture`: the Day–Falgas-Ravry–Treglown
  conjecture asserting `ex_Π(n, s, Σ_{r,d}(a, s)) = Π_{r,d}(a, n)` for large `n`.

## References

* Ran Gu, Shuaichao Wang, *On extremal problems on multigraphs*, arXiv:2301.10430 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Filter Topology

namespace Finset

/-! ### 1. Integral AM–GM Inequalities -/

section IntegralAMGM

variable {ι : Type*}

private lemma sum_pair_erase_eq [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    ∑ k ∈ s, f k = f i + f j + ∑ k ∈ (s.erase i).erase j, f k := by
  have hj_mem : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  rw [← add_sum_erase s f hi, ← add_sum_erase (s.erase i) f hj_mem, add_assoc]

private lemma sum_swap_pair_eq [DecidableEq ι] {s : Finset ι} {ω : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (g : ℕ → ℕ) :
    ∑ k ∈ s, g (Function.update (Function.update ω i (ω i + 1)) j (ω j - 1) k) =
      g (ω i + 1) + g (ω j - 1) + ∑ k ∈ (s.erase i).erase j, g (ω k) := by
  let ω' := Function.update (Function.update ω i (ω i + 1)) j (ω j - 1)
  rw [sum_pair_erase_eq hi hj hne (f := fun k ↦ g (ω' k))]
  have hi' : ω' i = ω i + 1 := by simp [ω', hne]
  have hj' : ω' j = ω j - 1 := by simp [ω']
  have hrest : ∑ k ∈ (s.erase i).erase j, g (ω' k) = ∑ k ∈ (s.erase i).erase j, g (ω k) :=
    sum_congr rfl fun k hk ↦ by
      have h1 := mem_erase.mp hk
      have h2 := mem_erase.mp h1.2
      simp [ω', h2.1, h1.1]
  rw [hi', hj', hrest]

private lemma prod_pair_erase_eq [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    ∏ k ∈ s, f k = f i * f j * ∏ k ∈ (s.erase i).erase j, f k := by
  have hj_mem : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  rw [← mul_prod_erase s f hi, ← mul_prod_erase (s.erase i) f hj_mem, mul_assoc]

private lemma prod_swap_pair_eq [DecidableEq ι] {s : Finset ι} {ω : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    ∏ k ∈ s, Function.update (Function.update ω i (ω i + 1)) j (ω j - 1) k =
      (ω i + 1) * (ω j - 1) * ∏ k ∈ (s.erase i).erase j, ω k := by
  let ω' := Function.update (Function.update ω i (ω i + 1)) j (ω j - 1)
  rw [prod_pair_erase_eq hi hj hne (f := ω')]
  have hi' : ω' i = ω i + 1 := by simp [ω', hne]
  have hj' : ω' j = ω j - 1 := by simp [ω']
  have hrest : ∏ k ∈ (s.erase i).erase j, ω' k = ∏ k ∈ (s.erase i).erase j, ω k :=
    prod_congr rfl fun k hk ↦ by
      have h1 := mem_erase.mp hk
      have h2 := mem_erase.mp h1.2
      simp [ω', h2.1, h1.1]
  rw [hi', hj', hrest]

private lemma swap_sum_sq_lt [DecidableEq ι] {s : Finset ι} {ω : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : ω i + 2 ≤ ω j) :
    ∑ k ∈ s, (Function.update (Function.update ω i (ω i + 1)) j (ω j - 1) k) ^ 2 <
      ∑ k ∈ s, (ω k) ^ 2 := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rw [sum_swap_pair_eq hi hj hne (· ^ 2), sum_pair_erase_eq hi hj hne (f := fun k ↦ (ω k) ^ 2)]
  have hpair : (ω i + 1) ^ 2 + (ω j - 1) ^ 2 < (ω i) ^ 2 + (ω j) ^ 2 := by
    zify [show 1 ≤ ω j by omega]
    nlinarith
  omega

private lemma swap_sum_eq [DecidableEq ι] {s : Finset ι} {ω : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : ω i + 2 ≤ ω j) :
    ∑ k ∈ s, Function.update (Function.update ω i (ω i + 1)) j (ω j - 1) k = ∑ k ∈ s, ω k := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rw [sum_swap_pair_eq hi hj hne (fun x ↦ x), sum_pair_erase_eq hi hj hne]
  omega

private lemma swap_prod_ge [DecidableEq ι] {s : Finset ι} {ω : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : ω i + 2 ≤ ω j) :
    ∏ k ∈ s, ω k ≤
      ∏ k ∈ s, Function.update (Function.update ω i (ω i + 1)) j (ω j - 1) k := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rw [prod_pair_erase_eq hi hj hne, prod_swap_pair_eq hi hj hne]
  refine Nat.mul_le_mul_right _ ?_
  zify [show 1 ≤ ω j by omega]
  nlinarith

private lemma swap_prod_lt [DecidableEq ι] {s : Finset ι} {ω : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : ω i + 2 ≤ ω j)
    (hpos : ∀ k ∈ (s.erase i).erase j, 0 < ω k) :
    ∏ k ∈ s, ω k <
      ∏ k ∈ s, Function.update (Function.update ω i (ω i + 1)) j (ω j - 1) k := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rw [prod_pair_erase_eq hi hj hne, prod_swap_pair_eq hi hj hne]
  refine Nat.mul_lt_mul_of_pos_right ?_ (prod_pos hpos)
  zify [show 1 ≤ ω j by omega]
  nlinarith

private lemma prod_eq_pow_mul_pow_of_near_uniform {s : Finset ι} {ω : ι → ℕ} {a t : ℕ}
    (ht : t ≤ #s) (hsum : ∑ i ∈ s, ω i = a * #s + t)
    (hnear : ∀ i ∈ s, ∀ j ∈ s, ω j ≤ ω i + 1) :
    ∏ i ∈ s, ω i = a ^ (#s - t) * (a + 1) ^ t := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, himin⟩ := exists_min_image s ω hs
    set m := ω i₀
    have hrange : ∀ i ∈ s, ω i = m ∨ ω i = m + 1 := fun i hi ↦ by
      have h1 := himin i hi
      have h2 := hnear i₀ hi₀ i hi
      omega
    let s₁ := s.filter (fun i ↦ ω i = m + 1)
    let s₀ := s.filter (fun i ↦ ω i = m)
    have hdisj : Disjoint s₀ s₁ := Finset.disjoint_filter.mpr fun i _ h0 h1 ↦ by omega
    have hunion : s₀ ∪ s₁ = s := by
      ext i; simp only [mem_union, mem_filter, s₀, s₁]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hi ↦ (hrange i hi).elim (fun hm ↦ Or.inl ⟨hi, hm⟩) (fun hm ↦ Or.inr ⟨hi, hm⟩)⟩
    have hcard : #s₀ + #s₁ = #s := by rw [← card_union_of_disjoint hdisj, hunion]
    have hsum_m : ∑ i ∈ s, ω i = m * #s + #s₁ := by
      rw [← hunion, sum_union hdisj]
      have h0 : ∑ i ∈ s₀, ω i = #s₀ * m := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2
      have h1 : ∑ i ∈ s₁, ω i = #s₁ * (m + 1) := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2
      rw [h0, h1, hunion, ← hcard]
      nlinarith
    have hprod_m : ∏ i ∈ s, ω i = m ^ #s₀ * (m + 1) ^ #s₁ := by
      rw [← hunion, prod_union hdisj]
      have h0 : ∏ i ∈ s₀, ω i = m ^ #s₀ := by
        rw [← prod_const]
        exact prod_congr rfl fun i hi ↦ (mem_filter.mp hi).2
      have h1 : ∏ i ∈ s₁, ω i = (m + 1) ^ #s₁ := by
        rw [← prod_const]
        exact prod_congr rfl fun i hi ↦ (mem_filter.mp hi).2
      rw [h0, h1]
    have hm_cases : (m = a ∧ #s₁ = t) ∨ (m + 1 = a ∧ #s₁ = #s ∧ t = 0) ∨
        (m = a + 1 ∧ #s₁ = 0 ∧ t = #s) := by
      have hs₁_le : #s₁ ≤ #s := by omega
      have hmain : m * #s + #s₁ = a * #s + t := by omega
      rcases lt_or_eq_of_le hs₁_le with hk_lt | hk_eq
      · rcases lt_or_eq_of_le ht with ht_lt | ht_eq
        · have hm_le : m ≤ a := by nlinarith
          have ha_le : a ≤ m := by nlinarith
          have hm_eq : m = a := by omega
          rw [hm_eq] at hmain
          exact Or.inl ⟨hm_eq, by omega⟩
        · have h1 : m * #s + #s₁ = (a + 1) * #s := by rw [ht_eq] at hmain; linarith
          have hm_le : m ≤ a + 1 := by nlinarith
          have ha_le : a + 1 ≤ m := by nlinarith
          have hm_eq : m = a + 1 := by omega
          rw [hm_eq] at h1
          exact Or.inr (Or.inr ⟨hm_eq, by nlinarith, ht_eq⟩)
      · rcases lt_or_eq_of_le ht with ht_lt | ht_eq
        · have h1 : (m + 1) * #s = a * #s + t := by
            rw [hk_eq] at hmain; linarith
          have hm_le : m + 1 ≤ a := by nlinarith
          have ha_le : a ≤ m + 1 := by nlinarith
          have hm_eq : m + 1 = a := by omega
          rw [hm_eq] at h1
          exact Or.inr (Or.inl ⟨hm_eq, hk_eq, by nlinarith⟩)
        · exact Or.inl ⟨by nlinarith [hs.card_pos], hk_eq.trans ht_eq.symm⟩
    rw [hprod_m]
    rcases hm_cases with ⟨hm, h1⟩ | ⟨hm, h1, rfl⟩ | ⟨hm, h1, rfl⟩
    · rw [hm, h1, show #s₀ = #s - t by omega]
    · rw [← hm, h1, show #s₀ = 0 by omega]; simp
    · rw [hm, h1, show #s₀ = #s by omega]; simp
  · obtain rfl := not_nonempty_iff_eq_empty.mp hs
    simp at ht hsum ⊢
    simp [ht]

private lemma prod_le_pow_mul_pow_aux :
    ∀ (N : ℕ) {s : Finset ι} {ω : ι → ℕ} {a t : ℕ},
      ∑ k ∈ s, (ω k) ^ 2 ≤ N → t ≤ #s → ∑ i ∈ s, ω i = a * #s + t →
      ∏ i ∈ s, ω i ≤ a ^ (#s - t) * (a + 1) ^ t
  | N, s, ω, a, t, hN, ht, hsum => by
    classical
    by_cases hnear : ∀ i ∈ s, ∀ j ∈ s, ω j ≤ ω i + 1
    · exact (prod_eq_pow_mul_pow_of_near_uniform ht hsum hnear).le
    · push Not at hnear
      obtain ⟨i, hi, j, hj, hij⟩ := hnear
      let ω' := Function.update (Function.update ω i (ω i + 1)) j (ω j - 1)
      have hsq_lt : ∑ k ∈ s, (ω' k) ^ 2 < ∑ k ∈ s, (ω k) ^ 2 := swap_sum_sq_lt hi hj hij
      have hN' : ∑ k ∈ s, (ω' k) ^ 2 ≤ N - 1 := by omega
      have hih : ∏ k ∈ s, ω' k ≤ a ^ (#s - t) * (a + 1) ^ t :=
        prod_le_pow_mul_pow_aux (N - 1) hN' ht
          ((swap_sum_eq hi hj hij).trans hsum)
      exact (swap_prod_ge hi hj hij).trans hih
termination_by N => N
decreasing_by
  omega

/-- **Integral AM–GM inequality (part i)**: if `ω : ι → ℕ` satisfies `∑ i ∈ s, ω i = a * #s + t`
with `t ≤ #s`, then `∏ i ∈ s, ω i ≤ a ^ (#s - t) * (a + 1) ^ t`. -/
theorem prod_le_pow_mul_pow_of_sum_eq (s : Finset ι) (ω : ι → ℕ) {a t : ℕ}
    (ht : t ≤ #s) (hsum : ∑ i ∈ s, ω i = a * #s + t) :
    ∏ i ∈ s, ω i ≤ a ^ (#s - t) * (a + 1) ^ t :=
  prod_le_pow_mul_pow_aux (∑ k ∈ s, (ω k) ^ 2) le_rfl ht hsum

/-- If `1 ≤ a` and equality holds in `Finset.prod_le_pow_mul_pow_of_sum_eq`, then every `ω i`
belongs to `{a, a + 1}` (and hence exactly `t` terms equal `a + 1`). -/
theorem eq_or_eq_succ_of_prod_eq_pow_mul_pow (s : Finset ι) (ω : ι → ℕ) {a t : ℕ}
    (ha : 1 ≤ a) (ht : t ≤ #s) (hsum : ∑ i ∈ s, ω i = a * #s + t)
    (heq : ∏ i ∈ s, ω i = a ^ (#s - t) * (a + 1) ^ t) :
    ∀ i ∈ s, ω i = a ∨ ω i = a + 1 := by
  classical
  have hrhs_pos : 0 < a ^ (#s - t) * (a + 1) ^ t :=
    Nat.mul_pos (pow_pos ha _) (pow_pos (by omega) _)
  have hprod_pos : 0 < ∏ i ∈ s, ω i := heq ▸ hrhs_pos
  have hpos_all : ∀ k ∈ s, 0 < ω k := fun k hk ↦
    Nat.pos_of_ne_zero fun hk0 ↦ by
      have h0 : ∏ i ∈ s, ω i = 0 := prod_eq_zero hk hk0
      omega
  have hnear : ∀ i ∈ s, ∀ j ∈ s, ω j ≤ ω i + 1 := by
    by_contra h
    push Not at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    let ω' := Function.update (Function.update ω i (ω i + 1)) j (ω j - 1)
    have hlt : ∏ k ∈ s, ω k < ∏ k ∈ s, ω' k := swap_prod_lt hi hj hij fun k hk ↦
      hpos_all k (mem_of_mem_erase (mem_of_mem_erase hk))
    have hle : ∏ k ∈ s, ω' k ≤ a ^ (#s - t) * (a + 1) ^ t :=
      prod_le_pow_mul_pow_of_sum_eq s ω' ht ((swap_sum_eq hi hj hij).trans hsum)
    omega
  intro i hi
  by_contra hnot
  push Not at hnot
  rcases Nat.lt_or_gt_of_ne hnot.1 with hlt | hgt
  · have hex : ∃ j ∈ s, a + 1 ≤ ω j := by
      by_contra hle; push Not at hle
      have hsum_lt : ∑ k ∈ s, ω k < ∑ _k ∈ s, a :=
        sum_lt_sum (fun k hk ↦ Nat.le_of_lt_succ (hle k hk)) ⟨i, hi, hlt⟩
      simp only [sum_const, smul_eq_mul, mul_comm] at hsum_lt
      omega
    obtain ⟨j, hj, hja⟩ := hex
    have := hnear i hi j hj
    omega
  · have hga : a + 2 ≤ ω i := by omega
    have hex : ∃ j ∈ s, ω j ≤ a := by
      by_contra hgt'; push Not at hgt'
      have hsum_gt : ∑ _k ∈ s, (a + 1) < ∑ k ∈ s, ω k :=
        sum_lt_sum (fun k hk ↦ hgt' k hk) ⟨i, hi, by omega⟩
      simp only [sum_const, smul_eq_mul] at hsum_gt
      nlinarith
    obtain ⟨j, hj, hja⟩ := hex
    have := hnear j hj i hi
    omega

/-- **Integral AM–GM inequality (part ii, sharp form for `ω i₀ ≤ a - 1`)**: if `1 ≤ a`,
`t + 2 ≤ #s`, `i₀ ∈ s`, `ω i₀ ≤ a - 1`, and `∑ i ∈ s, ω i = a * #s + t`, then
`∏ i ∈ s, ω i ≤ (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1)`. -/
theorem prod_le_mul_pow_mul_pow_of_le_pred (s : Finset ι) (ω : ι → ℕ) {a t : ℕ}
    (ha : 1 ≤ a) (ht : t + 2 ≤ #s) {i₀ : ι} (hi₀ : i₀ ∈ s) (hω₀ : ω i₀ ≤ a - 1)
    (hsum : ∑ i ∈ s, ω i = a * #s + t) :
    ∏ i ∈ s, ω i ≤ (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1) := by
  classical
  by_cases hzero : ω i₀ = 0
  · rw [prod_eq_zero hi₀ hzero]
    exact Nat.zero_le _
  · suffices haux : ∀ k : ℕ, ∀ f : ι → ℕ,
        f i₀ ≤ a - 1 → a - 1 - f i₀ = k → ∑ i ∈ s, f i = a * #s + t →
        ∏ i ∈ s, f i ≤ (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1) from
      haux (a - 1 - ω i₀) ω hω₀ rfl hsum
    intro k
    induction k with
    | zero =>
      intro f hf₀ hfk hfsum
      have hf_eq : f i₀ = a - 1 := by omega
      have hcard_e : #(s.erase i₀) = #s - 1 := card_erase_of_mem hi₀
      have hmul_eq : a * (#s - 1) + a = a * #s := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hsum_e : ∑ i ∈ s.erase i₀, f i = a * #(s.erase i₀) + (t + 1) := by
        have := add_sum_erase s f hi₀
        rw [hcard_e]
        omega
      have ht_e : t + 1 ≤ #(s.erase i₀) := by rw [hcard_e]; omega
      have hle := prod_le_pow_mul_pow_of_sum_eq (s.erase i₀) f ht_e hsum_e
      rw [hcard_e, show #s - 1 - (t + 1) = #s - t - 2 by omega] at hle
      rw [← mul_prod_erase s f hi₀, hf_eq]
      calc (a - 1) * ∏ i ∈ s.erase i₀, f i
          ≤ (a - 1) * (a ^ (#s - t - 2) * (a + 1) ^ (t + 1)) := Nat.mul_le_mul_left _ hle
        _ = (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1) := by ring
    | succ k ih =>
      intro f hf₀ hfk hfsum
      have hflt : f i₀ + 1 ≤ a - 1 := by omega
      have hmul_eq : a * (#s - 1) + a = a * #s := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hsum_e : a * #(s.erase i₀) + (t + 1) < ∑ i ∈ s.erase i₀, f i := by
        have := add_sum_erase s f hi₀
        rw [card_erase_of_mem hi₀]
        omega
      have hex : ∃ j ∈ s.erase i₀, a + 1 ≤ f j := by
        by_contra hle; push Not at hle
        have hsum_le : ∑ j ∈ s.erase i₀, f j ≤ ∑ _j ∈ s.erase i₀, a :=
          sum_le_sum fun j hj ↦ Nat.le_of_lt_succ (hle j hj)
        simp only [sum_const, smul_eq_mul, mul_comm] at hsum_le
        omega
      obtain ⟨j, hj, hja⟩ := hex
      have hjs : j ∈ s := mem_of_mem_erase hj
      have hij : f i₀ + 2 ≤ f j := by omega
      let f' := Function.update (Function.update f i₀ (f i₀ + 1)) j (f j - 1)
      have hne_ij : i₀ ≠ j := (mem_erase.mp hj).1.symm
      have hf'₀ : f' i₀ = f i₀ + 1 := by simp [f', hne_ij]
      have hprod_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, f' i := swap_prod_ge hi₀ hjs hij
      have hf'sum : ∑ i ∈ s, f' i = a * #s + t := (swap_sum_eq hi₀ hjs hij).trans hfsum
      have ih_res := ih f' (by omega) (by omega) hf'sum
      exact hprod_le.trans ih_res

/-- **Strict integral AM–GM inequality (part ii)**: if `2 ≤ a`, `t + 2 ≤ #s`, `i₀ ∈ s`,
`ω i₀ < a - 1`, and `∑ i ∈ s, ω i = a * #s + t`, then
`∏ i ∈ s, ω i < (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1)`. -/
theorem prod_lt_mul_pow_mul_pow_of_lt_pred (s : Finset ι) (ω : ι → ℕ) {a t : ℕ}
    (ha : 2 ≤ a) (ht : t + 2 ≤ #s) {i₀ : ι} (hi₀ : i₀ ∈ s) (hω₀ : ω i₀ < a - 1)
    (hsum : ∑ i ∈ s, ω i = a * #s + t) :
    ∏ i ∈ s, ω i < (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1) := by
  classical
  have hrhs_pos : 0 < (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) _)) (pow_pos (by omega) _)
  by_cases hzero : ∃ k ∈ s, ω k = 0
  · obtain ⟨k, hk, hk0⟩ := hzero
    rw [prod_eq_zero hk hk0]
    exact hrhs_pos
  · push Not at hzero
    have hmul_eq : a * (#s - 1) + a = a * #s := by
      rw [← Nat.mul_succ]; congr 1; omega
    have hsum_e : a * #(s.erase i₀) + (t + 1) < ∑ i ∈ s.erase i₀, ω i := by
      have := add_sum_erase s ω hi₀
      rw [card_erase_of_mem hi₀]
      omega
    have hex : ∃ j ∈ s.erase i₀, a + 1 ≤ ω j := by
      by_contra hle; push Not at hle
      have hsum_le : ∑ j ∈ s.erase i₀, ω j ≤ ∑ _j ∈ s.erase i₀, a :=
        sum_le_sum fun j hj ↦ Nat.le_of_lt_succ (hle j hj)
      simp only [sum_const, smul_eq_mul, mul_comm] at hsum_le
      omega
    obtain ⟨j, hj, hja⟩ := hex
    have hjs : j ∈ s := mem_of_mem_erase hj
    have hij : ω i₀ + 2 ≤ ω j := by omega
    let ω' := Function.update (Function.update ω i₀ (ω i₀ + 1)) j (ω j - 1)
    have hne_ij : i₀ ≠ j := (mem_erase.mp hj).1.symm
    have hω'₀ : ω' i₀ = ω i₀ + 1 := by simp [ω', hne_ij]
    have hlt : ∏ i ∈ s, ω i < ∏ i ∈ s, ω' i :=
      swap_prod_lt hi₀ hjs hij fun k hk ↦
        Nat.pos_of_ne_zero (hzero k (mem_of_mem_erase (mem_of_mem_erase hk)))
    have hle : ∏ i ∈ s, ω' i ≤ (a - 1) * a ^ (#s - t - 2) * (a + 1) ^ (t + 1) :=
      prod_le_mul_pow_mul_pow_of_le_pred s ω' (by omega) ht hi₀ (by omega)
        ((swap_sum_eq hi₀ hjs hij).trans hsum)
    exact lt_of_lt_of_le hlt hle

end IntegralAMGM

end Finset

/-! ### 2. Multigraph Multiplicity Products and `(s, q)`-Multigraphs -/

namespace ExtremalMultigraph

open TauCeti.UniformHypergraph

section Definitions

variable {V : Type*}

/-- The **`r`-uniform multiplicity product** `∏_{e ∈ C(V, r)} w(e)` on a finite vertex type
`V`, represented as a weighting `w : Finset V → ℕ`; for `r = 2`, this is the multigraph
edge-multiplicity product `P(G) = ∏_{e ∈ C(V, 2)} w(e)`. -/
def uniformTotalProd (r : ℕ) [Fintype V] (w : Finset V → ℕ) : ℕ :=
  ∏ e ∈ (Finset.univ : Finset V).powersetCard r, w e

/-- Definitional unfolding of `uniformTotalProd r w`. -/
lemma uniformTotalProd_def (r : ℕ) [Fintype V] (w : Finset V → ℕ) :
    uniformTotalProd r w = ∏ e ∈ (Finset.univ : Finset V).powersetCard r, w e := by rfl

/-- Monotonicity of `uniformTotalProd r` in the edge-weighting on `r`-sets. -/
lemma uniformTotalProd_le_of_le [Fintype V] {r : ℕ} {w₁ w₂ : Finset V → ℕ}
    (hle : ∀ e : Finset V, #e = r → w₁ e ≤ w₂ e) :
    uniformTotalProd r w₁ ≤ uniformTotalProd r w₂ := by
  rw [uniformTotalProd_def, uniformTotalProd_def]
  gcongr with e he
  exact hle e (Finset.mem_powersetCard.mp he).2

/-- The `r`-uniform multiplicity product of a constant weighting `k` is `k ^ C(|V|, r)`. -/
@[simp] lemma uniformTotalProd_const [Fintype V] (r k : ℕ) :
    uniformTotalProd r (fun _ : Finset V ↦ k) = k ^ (Fintype.card V).choose r := by
  rw [uniformTotalProd_def, Finset.prod_const, Finset.card_powersetCard, Finset.card_univ]

/-- Positivity of `uniformTotalProd r w` when `w e > 0` on all `r`-subsets. -/
lemma uniformTotalProd_pos [Fintype V] {r : ℕ} {w : Finset V → ℕ}
    (hpos : ∀ e : Finset V, #e = r → 0 < w e) : 0 < uniformTotalProd r w := by
  rw [uniformTotalProd_def]
  exact Finset.prod_pos fun e he ↦ hpos e (Finset.mem_powersetCard.mp he).2

/-- A multigraph `(V, w)` (encoded by `w : Finset V → ℕ`) is an **`(s, q)`-multigraph** if every
`s`-element subset `X ⊆ V` spans at most `q` edges, i.e., `∑_{e ∈ C(X, 2)} w(e) ≤ q`. -/
def IsSQMultigraph (s q : ℕ) (w : Finset V → ℕ) : Prop :=
  ∀ X : Finset V, #X = s → ∑ e ∈ X.powersetCard 2, w e ≤ q

/-- Definitional unfolding of `IsSQMultigraph`. -/
lemma isSQMultigraph_def (s q : ℕ) (w : Finset V → ℕ) :
    IsSQMultigraph s q w = (∀ X : Finset V, #X = s → ∑ e ∈ X.powersetCard 2, w e ≤ q) := by rfl

/-- `IsSQMultigraph s q w` holds iff every `s`-element subset spans at most `q` edges. -/
lemma isSQMultigraph_iff (s q : ℕ) (w : Finset V → ℕ) :
    IsSQMultigraph s q w ↔ ∀ X : Finset V, #X = s → ∑ e ∈ X.powersetCard 2, w e ≤ q := by rfl

/-- Decreasing edge weights preserves `IsSQMultigraph s q`. -/
lemma isSQMultigraph_mono_weight {s q : ℕ} {w₁ w₂ : Finset V → ℕ}
    (hle : ∀ e : Finset V, #e = 2 → w₁ e ≤ w₂ e) (hw₂ : IsSQMultigraph s q w₂) :
    IsSQMultigraph s q w₁ := fun X hX ↦
  (Finset.sum_le_sum fun e he ↦ hle e (Finset.mem_powersetCard.mp he).2).trans (hw₂ X hX)

/-- `IsSQMultigraph` is monotone in the threshold `q`. -/
lemma isSQMultigraph_mono_q {s q₁ q₂ : ℕ} {w : Finset V → ℕ}
    (hq : q₁ ≤ q₂) (hw : IsSQMultigraph s q₁ w) : IsSQMultigraph s q₂ w :=
  fun X hX ↦ (hw X hX).trans hq

/-- Pulling back an `(s, q)`-multigraph along an embedding `g : U ↪ V` preserves
`IsSQMultigraph s q`. -/
lemma isSQMultigraph_comp_emb {U : Type*} {s q : ℕ} {w : Finset V → ℕ} (g : U ↪ V)
    (hw : IsSQMultigraph s q w) : IsSQMultigraph s q (fun e ↦ w (e.map g)) := by
  intro X hX
  have hle := hw (X.map g) (by rw [Finset.card_map, hX])
  have heq : ∑ e ∈ X.powersetCard 2, w (e.map g) =
      ∑ e' ∈ (X.map g).powersetCard 2, w e' := by
    refine Finset.sum_bij (fun e _ ↦ e.map g)
      (fun e he ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.map_subset_map.mpr (Finset.mem_powersetCard.mp he).1,
          by rw [Finset.card_map, (Finset.mem_powersetCard.mp he).2]⟩)
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding g).injective h) ?_ (fun _ _ ↦ rfl)
    intro e' he'
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he'
    classical
    refine ⟨X.filter (fun u ↦ g u ∈ e'), Finset.mem_powersetCard.mpr
      ⟨Finset.filter_subset _ X, ?_⟩, ?_⟩
    · have himg : (X.filter (fun u ↦ g u ∈ e')).map g = e' := by
        ext v
        simp only [Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨u, ⟨_, hu⟩, hgu⟩ ↦ hgu ▸ hu, fun hv ↦ ?_⟩
        obtain ⟨u, huX, rfl⟩ := Finset.mem_map.mp (hsub hv)
        exact ⟨u, ⟨huX, hv⟩, rfl⟩
      rw [← Finset.card_map g, himg, hcard]
    · ext v
      simp only [Finset.mem_map, Finset.mem_filter]
      refine ⟨fun ⟨u, ⟨_, hu⟩, hgu⟩ ↦ hgu ▸ hu, fun hv ↦ ?_⟩
      obtain ⟨u, huX, rfl⟩ := Finset.mem_map.mp (hsub hv)
      exact ⟨u, ⟨huX, hv⟩, rfl⟩
  rw [heq]
  exact hle

/-- The **multiplicity-product Turán extremal number** `ex_Π(n, s, q)`: the maximum of
`P(G) = ∏_{e ∈ C([n], 2)} w(e)` over all `(n, s, q)`-multigraphs `G ∈ F(n, s, q)`. -/
noncomputable def prodExtremal (n s q : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsSQMultigraph s q w ∧ uniformTotalProd 2 w = m}

/-- Definitional unfolding of `prodExtremal`. -/
lemma prodExtremal_def (n s q : ℕ) :
    prodExtremal n s q =
      sSup {m : ℕ |
        ∃ w : Finset (Fin n) → ℕ, IsSQMultigraph s q w ∧ uniformTotalProd 2 w = m} := by rfl

/-- The **multiplicity-product extremal density**
`ex_Π(s, q) = lim_{n → ∞} ex_Π(n, s, q)^{C(n, 2)^{-1}}`. -/
noncomputable def prodDensity (s q : ℕ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ (prodExtremal n s q : ℝ) ^ (((n.choose 2 : ℕ) : ℝ)⁻¹)

/-- Definitional unfolding of `prodDensity`. -/
lemma prodDensity_def (s q : ℕ) :
    prodDensity s q =
      limUnder atTop fun n : ℕ ↦ (prodExtremal n s q : ℝ) ^ (((n.choose 2 : ℕ) : ℝ)⁻¹) := by rfl

end Definitions

/-! ### 3. Bridge to `WeightedHypergraphTuran`, Attainment, and Averaging -/

section BridgesAndAveraging

variable {V : Type*}

/-- Exact equivalence between `IsSQMultigraph s q w` and the weighted `K_s`-freeness predicate
`IsWeightedFree (complete 2 (Fin s)) (q + 1) w`. -/
theorem isSQMultigraph_iff_isWeightedFree (s q : ℕ) (w : Finset V → ℕ) :
    IsSQMultigraph s q w ↔ IsWeightedFree (complete 2 (Fin s)) (q + 1) w := by
  classical
  rw [isSQMultigraph_def, isWeightedFree_iff_injective]
  refine ⟨fun hw f hf ↦ ?_, fun hw X hX ↦ ?_⟩
  · have hcard : #(Finset.univ.image f) = s := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    have hsum_eq :
        ∑ e ∈ (complete 2 (Fin s)).edges, w (e.image f) =
          ∑ e' ∈ (Finset.univ.image f).powersetCard 2, w e' := by
      refine Finset.sum_bij (fun e _ ↦ e.image f)
        (fun e he ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.image_subset_image (Finset.subset_univ e),
            by rw [Finset.card_image_of_injective _ hf, mem_edges_complete.mp he]⟩)
        (fun e₁ _ e₂ _ hEq ↦ by
          ext x
          have hmem : f x ∈ e₁.image f ↔ f x ∈ e₂.image f := by rw [hEq]
          simp only [Finset.mem_image] at hmem
          exact ⟨fun hx ↦ let ⟨_, hy, h⟩ := hmem.mp ⟨x, hx, rfl⟩; hf h ▸ hy,
            fun hx ↦ let ⟨_, hy, h⟩ := hmem.mpr ⟨x, hx, rfl⟩; hf h ▸ hy⟩)
        ?_ (fun _ _ ↦ rfl)
      intro e' he'
      obtain ⟨hsub, hcard2⟩ := Finset.mem_powersetCard.mp he'
      refine ⟨Finset.univ.filter (fun u ↦ f u ∈ e'), mem_edges_complete.mpr ?_, ?_⟩
      · have himg : (Finset.univ.filter (fun u ↦ f u ∈ e')).image f = e' := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ hu, fun hv ↦ ?_⟩
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hsub hv)
          exact ⟨u, hv, rfl⟩
        rw [← Finset.card_image_of_injective _ hf, himg, hcard2]
      · ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ hu, fun hv ↦ ?_⟩
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hsub hv)
        exact ⟨u, hv, rfl⟩
    rw [hsum_eq]
    exact Nat.lt_succ_of_le (hw (Finset.univ.image f) hcard)
  · have hbij : Nonempty (Fin s ≃ ↥X) := by
      rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hX]
    rcases hbij with ⟨e⟩
    let f : Fin s → V := fun i ↦ (e i).val
    have hfinj : Function.Injective f := fun i j h ↦ e.injective (Subtype.ext h)
    have himg : Finset.univ.image f = X := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
    have hsum_eq :
        ∑ e' ∈ X.powersetCard 2, w e' =
          ∑ ed ∈ (complete 2 (Fin s)).edges, w (ed.image f) := by
      rw [← himg]
      refine (Finset.sum_bij (fun ed _ ↦ ed.image f)
        (fun ed hed ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.image_subset_image (Finset.subset_univ ed),
            by rw [Finset.card_image_of_injective _ hfinj, mem_edges_complete.mp hed]⟩)
        (fun e₁ _ e₂ _ hEq ↦ by
          ext x
          have hmem : f x ∈ e₁.image f ↔ f x ∈ e₂.image f := by rw [hEq]
          simp only [Finset.mem_image] at hmem
          exact ⟨fun hx ↦ let ⟨_, hy, h⟩ := hmem.mp ⟨x, hx, rfl⟩; hfinj h ▸ hy,
            fun hx ↦ let ⟨_, hy, h⟩ := hmem.mpr ⟨x, hx, rfl⟩; hfinj h ▸ hy⟩)
        ?_ (fun _ _ ↦ rfl)).symm
      intro e' he'
      obtain ⟨hsub, hcard2⟩ := Finset.mem_powersetCard.mp he'
      refine ⟨Finset.univ.filter (fun u ↦ f u ∈ e'), mem_edges_complete.mpr ?_, ?_⟩
      · have h2 : (Finset.univ.filter (fun u ↦ f u ∈ e')).image f = e' := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ hu, fun hv ↦ ?_⟩
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hsub hv)
          exact ⟨u, hv, rfl⟩
        rw [← Finset.card_image_of_injective _ hfinj, h2, hcard2]
      · ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ hu, fun hv ↦ ?_⟩
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hsub hv)
        exact ⟨u, hv, rfl⟩
    rw [hsum_eq]
    exact Nat.le_of_lt_succ (hw f hfinj)

/-- For `2 ≤ s ≤ Fintype.card V`, every edge weight `w e` of an `(s, q)`-multigraph satisfies
`w e ≤ q`. -/
theorem weight_le_of_isSQMultigraph [Fintype V] {s q : ℕ} {w : Finset V → ℕ}
    (hs : 2 ≤ s) (hcard : s ≤ Fintype.card V) (hw : IsSQMultigraph s q w)
    {e : Finset V} (he : #e = 2) : w e ≤ q := by
  have hFne : (complete 2 (Fin s)).edges.Nonempty := by
    rw [← Finset.card_pos, card_edges_complete, Fintype.card_fin]
    exact Nat.choose_pos hs
  have hwf : IsWeightedFree (complete 2 (Fin s)) (q + 1) w :=
    (isSQMultigraph_iff_isWeightedFree s q w).mp hw
  have hlt := weight_lt_of_isWeightedFree hFne (by simpa using hcard) hwf he
  omega

/-- For `2 ≤ s`, the edge-sum of an `(s, q)`-multigraph satisfies the averaging bound
`C(|V| - 2, s - 2) * e(G) ≤ C(|V|, s) * q`. -/
theorem choose_mul_uniformTotalWeight_le_of_isSQMultigraph [Fintype V] {s q : ℕ}
    {w : Finset V → ℕ} (hs : 2 ≤ s) (hw : IsSQMultigraph s q w) :
    (Fintype.card V - 2).choose (s - 2) * uniformTotalWeight 2 w ≤
      (Fintype.card V).choose s * q := by
  classical
  have hdouble :
      ∑ X ∈ (Finset.univ : Finset V).powersetCard s, ∑ e ∈ X.powersetCard 2, w e =
        (Fintype.card V - 2).choose (s - 2) * uniformTotalWeight 2 w := by
    have hswap :
        ∑ X ∈ (Finset.univ : Finset V).powersetCard s, ∑ e ∈ X.powersetCard 2, w e =
          ∑ X ∈ (Finset.univ : Finset V).powersetCard s,
            ∑ e ∈ (Finset.univ : Finset V).powersetCard 2, if e ⊆ X then w e else 0 := by
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      exact ⟨fun ⟨heX, hc⟩ ↦ ⟨hc, heX⟩, fun ⟨hc, heX⟩ ↦ ⟨heX, hc⟩⟩
    rw [hswap, Finset.sum_comm, uniformTotalWeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_card : #e = 2 := (Finset.mem_powersetCard.mp he).2
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hbij :
        #(((Finset.univ : Finset V).powersetCard s).filter (e ⊆ ·)) =
          (Fintype.card V - 2).choose (s - 2) := by
      have hmap :
          #(((Finset.univ : Finset V).powersetCard s).filter (e ⊆ ·)) =
            #((Finset.univ \ e).powersetCard (s - 2)) := by
        refine Finset.card_bij (fun X _ ↦ X \ e)
          (fun X hX ↦ by
            have hX' := Finset.mem_filter.mp hX
            have hXc := (Finset.mem_powersetCard.mp hX'.1).2
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ X) Subset.rfl,
              by rw [Finset.card_sdiff_of_subset hX'.2, hXc, he_card]⟩)
          (fun X₁ hX₁ X₂ hX₂ hEq ↦ by
            have h1 := (Finset.mem_filter.mp hX₁).2
            have h2 := (Finset.mem_filter.mp hX₂).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq])
          (fun Y hY ↦ by
            obtain ⟨hYsub, hYc⟩ := Finset.mem_powersetCard.mp hY
            have hdisj : Disjoint Y e := Finset.disjoint_left.mpr fun _ hx he' ↦
              (Finset.mem_sdiff.mp (hYsub hx)).2 he'
            refine ⟨Y ∪ e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by
                rw [Finset.card_union_of_disjoint hdisj, hYc, he_card]; omega⟩,
              Finset.subset_union_right⟩, ?_⟩
            rw [Finset.union_sdiff_cancel_right hdisj])
      rw [hmap, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ e),
        Finset.card_univ, he_card]
    exact hbij
  rw [← hdouble]
  calc ∑ X ∈ (Finset.univ : Finset V).powersetCard s, ∑ e ∈ X.powersetCard 2, w e
      ≤ ∑ _X ∈ (Finset.univ : Finset V).powersetCard s, q :=
        Finset.sum_le_sum fun X hX ↦ hw X (Finset.mem_powersetCard.mp hX).2
    _ = (Fintype.card V).choose s * q := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]

/-- Averaging upper bound on `e(G) = uniformTotalWeight 2 w` for an `(s, q)`-multigraph on `V`
when `2 ≤ s ≤ Fintype.card V`. -/
theorem uniformTotalWeight_le_of_isSQMultigraph [Fintype V] {s q : ℕ} {w : Finset V → ℕ}
    (hs : 2 ≤ s) (hcard : s ≤ Fintype.card V) (hw : IsSQMultigraph s q w) :
    uniformTotalWeight 2 w ≤
      ((Fintype.card V).choose s * q) / (Fintype.card V - 2).choose (s - 2) := by
  have hpos : 0 < (Fintype.card V - 2).choose (s - 2) :=
    Nat.choose_pos (by omega)
  exact (Nat.le_div_iff_mul_le hpos).mpr
    (by rw [mul_comm]; exact choose_mul_uniformTotalWeight_le_of_isSQMultigraph hs hw)

/-- For `2 ≤ s ≤ n`, the set of multiplicity products of `(n, s, q)`-multigraphs is bounded
above by `q ^ (n.choose 2)`. -/
lemma bddAbove_prodExtremal_set {n s q : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    BddAbove
      {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsSQMultigraph s q w ∧ uniformTotalProd 2 w = m} := by
  refine ⟨q ^ n.choose 2, ?_⟩
  rintro m ⟨w, hw, rfl⟩
  calc uniformTotalProd 2 w
      ≤ uniformTotalProd 2 (fun _ : Finset (Fin n) ↦ q) :=
        uniformTotalProd_le_of_le fun e he ↦
          weight_le_of_isSQMultigraph hs (by simpa using hsn) hw he
    _ = q ^ n.choose 2 := by simp

/-- Every `(s, q)`-multigraph on a finite vertex type `V` with `2 ≤ s ≤ |V|` has
`uniformTotalProd 2 w ≤ prodExtremal (Fintype.card V) s q`. -/
theorem uniformTotalProd_le_prodExtremal [Fintype V] {s q : ℕ} {w : Finset V → ℕ}
    (hs : 2 ≤ s) (hcard : s ≤ Fintype.card V) (hw : IsSQMultigraph s q w) :
    uniformTotalProd 2 w ≤ prodExtremal (Fintype.card V) s q := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let w' : Finset (Fin (Fintype.card V)) → ℕ := fun s' ↦ w (s'.map e.toEmbedding)
  have hw' : IsSQMultigraph s q w' := isSQMultigraph_comp_emb e.toEmbedding hw
  have hprod : uniformTotalProd 2 w' = uniformTotalProd 2 w := by
    rw [uniformTotalProd_def, uniformTotalProd_def]
    refine Finset.prod_bij (fun s' _ ↦ s'.map e.toEmbedding)
      (fun s' hs' ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs').2]⟩)
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding e.toEmbedding).injective h)
      (fun s' hs' ↦ ⟨s'.map e.symm.toEmbedding,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs').2]⟩,
        by ext x; simp⟩)
      (fun _ _ ↦ rfl)
  rw [prodExtremal_def]
  exact le_csSup (bddAbove_prodExtremal_set hs hcard) ⟨w', hw', hprod⟩

/-- For `2 ≤ s ≤ n`, `prodExtremal n s q` is attained by some `(n, s, q)`-multigraph on
`Fin n`. -/
theorem exists_isSQMultigraph_edgeTotalProd_eq {n s q : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    ∃ w : Finset (Fin n) → ℕ, IsSQMultigraph s q w ∧ uniformTotalProd 2 w = prodExtremal n s q := by
  have hzero : IsSQMultigraph s q (fun _ : Finset (Fin n) ↦ 0) := fun X _ ↦ by simp
  have hne : Set.Nonempty
      {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsSQMultigraph s q w ∧ uniformTotalProd 2 w = m} :=
    ⟨uniformTotalProd 2 (fun _ : Finset (Fin n) ↦ 0), fun _ ↦ 0, hzero, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_prodExtremal_set hs hsn)

/-- The `r`-uniform multiplicity product is invariant under equivalences of the vertex type. -/
lemma uniformTotalProd_comp_equiv {U : Type*} [Fintype U] [Fintype V] (r : ℕ) (e : U ≃ V)
    (w : Finset V → ℕ) :
    uniformTotalProd r (fun s ↦ w (s.map e.toEmbedding)) = uniformTotalProd r w := by
  rw [uniformTotalProd_def, uniformTotalProd_def]
  refine Finset.prod_bij (fun s _ ↦ s.map e.toEmbedding)
    (fun s hs ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩)
    (fun _ _ _ _ h ↦ (Finset.mapEmbedding e.toEmbedding).injective h)
    (fun s hs ↦ ⟨s.map e.symm.toEmbedding,
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩,
      by ext x; simp⟩)
    (fun _ _ ↦ rfl)

private lemma map_succAbove_preimage_eq {n : ℕ} {v : Fin (n + 1)} {e : Finset (Fin (n + 1))}
    (hv : v ∉ e) :
    (e.preimage (Fin.succAbove v)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)).map (Fin.succAboveEmb v) = e := by
  ext x
  simp only [Finset.mem_map, Fin.succAboveEmb_apply]
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ hEq ▸ Finset.mem_preimage.mp hy, fun hx ↦ ?_⟩
  rcases Fin.exists_succAbove_eq (fun hEq ↦ hv (hEq ▸ hx) : x ≠ v) with ⟨y, rfl⟩
  exact ⟨y, Finset.mem_preimage.mpr hx, rfl⟩

private lemma card_avoid_pair_eq {n : ℕ} {e : Finset (Fin (n + 1))} (he : #e = 2) :
    #(Finset.univ.filter fun v : Fin (n + 1) ↦ v ∉ e) = n - 1 := by
  have hcompl : Finset.univ.filter (fun v : Fin (n + 1) ↦ v ∉ e) = Finset.univ \ e := by
    ext v; simp
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ,
    Fintype.card_fin, he]
  omega

/-- **Averaging monotonicity for multiplicity-product Turán numbers**: for `2 ≤ s ≤ n`, the
normalized quantity `ex_Π(n, s, q) ^ (1 / C(n, 2))` is nonincreasing in `n`. -/
theorem prodExtremal_rpow_antitone_step {n s q : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    (prodExtremal (n + 1) s q : ℝ) ^ (((((n + 1).choose 2 : ℕ) : ℝ))⁻¹) ≤
      (prodExtremal n s q : ℝ) ^ ((((n.choose 2 : ℕ) : ℝ))⁻¹) := by
  obtain ⟨w, hw, hwt⟩ := exists_isSQMultigraph_edgeTotalProd_eq hs (hsn.trans (Nat.le_succ n))
  let del (v : Fin (n + 1)) : Finset (Fin n) → ℕ := fun e ↦ w (e.map (Fin.succAboveEmb v))
  have hdel_prod : ∀ v : Fin (n + 1),
      uniformTotalProd 2 (del v) =
        ∏ e ∈ ((Finset.univ : Finset (Fin (n + 1))).powersetCard 2).filter (v ∉ ·), w e := by
    intro v
    rw [uniformTotalProd_def]
    refine Finset.prod_bij (fun e _ ↦ e.map (Fin.succAboveEmb v))
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp he).2]⟩,
        fun hv ↦ by
          obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hv
          exact Fin.succAbove_ne v y hy⟩)
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Fin.succAboveEmb v)).injective h)
      (fun e he ↦ by
        obtain ⟨heCard, hv⟩ := Finset.mem_filter.mp he
        have hmap := map_succAbove_preimage_eq hv
        refine ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
        have hc := (Finset.mem_powersetCard.mp heCard).2
        rwa [← hmap, Finset.card_map] at hc)
      (fun _ _ ↦ rfl)
  have hprod_eq : ∏ v : Fin (n + 1), uniformTotalProd 2 (del v) =
      (uniformTotalProd 2 w) ^ (n - 1) := by
    calc ∏ v : Fin (n + 1), uniformTotalProd 2 (del v)
        = ∏ v : Fin (n + 1),
            ∏ e ∈ ((Finset.univ : Finset (Fin (n + 1))).powersetCard 2).filter (v ∉ ·), w e :=
          Finset.prod_congr rfl fun v _ ↦ hdel_prod v
      _ = ∏ v : Fin (n + 1),
            ∏ e ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 2,
              if v ∉ e then w e else 1 := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [Finset.prod_filter]
      _ = ∏ e ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 2,
            ∏ v : Fin (n + 1), if v ∉ e then w e else 1 := Finset.prod_comm
      _ = ∏ e ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 2, w e ^ (n - 1) := by
          refine Finset.prod_congr rfl fun e he ↦ ?_
          rw [← Finset.prod_filter, Finset.prod_const,
            card_avoid_pair_eq (Finset.mem_powersetCard.mp he).2]
      _ = (uniformTotalProd 2 w) ^ (n - 1) := by rw [Finset.prod_pow, uniformTotalProd_def]
  have hprod_le : ∏ v : Fin (n + 1), uniformTotalProd 2 (del v) ≤
      (prodExtremal n s q) ^ (n + 1) := by
    calc ∏ v : Fin (n + 1), uniformTotalProd 2 (del v)
        ≤ ∏ _v : Fin (n + 1), prodExtremal n s q := by
          gcongr with v
          simpa only [Fintype.card_fin] using uniformTotalProd_le_prodExtremal hs
            (by simpa using hsn) (isSQMultigraph_comp_emb (Fin.succAboveEmb v) hw)
      _ = (prodExtremal n s q) ^ (n + 1) := by simp
  have hnat_le : (prodExtremal (n + 1) s q) ^ (n - 1) ≤ (prodExtremal n s q) ^ (n + 1) := by
    rw [← hwt, ← hprod_eq]; exact hprod_le
  have hreal_le :
      ((prodExtremal (n + 1) s q : ℝ) ^ (n - 1 : ℕ)) ≤ (prodExtremal n s q : ℝ) ^ (n + 1 : ℕ) :=
    by exact_mod_cast hnat_le
  have hn_pos : 0 < n - 1 := by omega
  have hch_n : 0 < ((n.choose 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_n1 : 0 < (((n + 1).choose 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcomb : (n - 1) * (n + 1).choose 2 = (n + 1) * n.choose 2 := by
    have h1 := Nat.choose_mul_succ_eq n 2
    have h2 : n + 1 - 2 = n - 1 := by omega
    rw [h2] at h1
    linarith
  have hexp_pos : (0 : ℝ) < (n - 1 : ℕ) * (((n + 1).choose 2 : ℕ) : ℝ) := by positivity
  have hreal_rpow :
      ((prodExtremal (n + 1) s q : ℝ) ^ (((((n + 1).choose 2 : ℕ) : ℝ))⁻¹)) ^
          (((n - 1 : ℕ) : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ)) ≤
        ((prodExtremal n s q : ℝ) ^ ((((n.choose 2 : ℕ) : ℝ))⁻¹)) ^
          (((n - 1 : ℕ) : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ)) := by
    have hlhs :
        ((prodExtremal (n + 1) s q : ℝ) ^ (((((n + 1).choose 2 : ℕ) : ℝ))⁻¹)) ^
            (((n - 1 : ℕ) : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ)) =
          (prodExtremal (n + 1) s q : ℝ) ^ (n - 1 : ℕ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_left_comm, inv_mul_cancel₀ hch_n1.ne', mul_one,
        Real.rpow_natCast]
    have hrhs :
        ((prodExtremal n s q : ℝ) ^ ((((n.choose 2 : ℕ) : ℝ))⁻¹)) ^
            (((n - 1 : ℕ) : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ)) =
          (prodExtremal n s q : ℝ) ^ (n + 1 : ℕ) := by
      have hid : (((n - 1 : ℕ) : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) * ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hcomb
      rw [← Real.rpow_mul (Nat.cast_nonneg _), hid, mul_left_comm, inv_mul_cancel₀ hch_n.ne',
        mul_one, Real.rpow_natCast]
    rw [hlhs, hrhs]
    exact hreal_le
  exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp_pos).mp hreal_rpow

/-- For `2 ≤ s`, the normalized multiplicity product `ex_Π(n, s, q)^{1 / C(n, 2)}` converges to
`prodDensity s q` as `n → ∞`. -/
theorem tendsto_prodExtremal_rpow {s q : ℕ} (hs : 2 ≤ s) :
    Tendsto (fun n : ℕ ↦ (prodExtremal n s q : ℝ) ^ (((n.choose 2 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (prodDensity s q)) := by
  let f : ℕ → ℝ := fun n ↦ (prodExtremal n s q : ℝ) ^ (((n.choose 2 : ℕ) : ℝ)⁻¹)
  let g : ℕ → ℝ := fun k ↦ f (k + s)
  have hg_anti : Antitone g := antitone_nat_of_succ_le fun k ↦ by
    simpa [g, Nat.add_right_comm] using
      prodExtremal_rpow_antitone_step (n := k + s) (q := q) hs (Nat.le_add_left s k)
  have hg_bdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hf_tend : Tendsto f atTop (𝓝 (⨅ k, g k)) :=
    (tendsto_add_atTop_iff_nat s).mp (tendsto_atTop_ciInf hg_anti hg_bdd)
  rw [prodDensity_def]
  exact hf_tend.limUnder_eq ▸ hf_tend

end BridgesAndAveraging

/-! ### 4. Turán Multigraph Family `T_{r,d}(a, n)` and Conjecture -/

section TuranMultigraph

variable {V : Type*}

/-- Canonical edge-weight function of a generalized Turán multigraph in `T_{r,d}(a, n)` induced
by a vertex partition `c : V → Fin r`: pairs in part `0` receive multiplicity `a - d`, pairs in
part `i ≥ 1` receive multiplicity `a`, and cross-part pairs receive multiplicity `a + 1`. -/
noncomputable def turanWeight (r d a : ℕ) (c : V → Fin r) (e : Finset V) : ℕ :=
  if _ : #e = 2 then
    if ∀ x ∈ e, (c x).val = 0 then a - d
    else if ∀ x ∈ e, ∀ y ∈ e, c x = c y then a
    else a + 1
  else 0

/-- Definitional unfolding of `turanWeight`. -/
lemma turanWeight_def (r d a : ℕ) (c : V → Fin r) (e : Finset V) :
    turanWeight r d a c e =
      if _ : #e = 2 then
        if ∀ x ∈ e, (c x).val = 0 then a - d
        else if ∀ x ∈ e, ∀ y ∈ e, c x = c y then a
        else a + 1
      else 0 := by rfl

/-- Evaluation of `turanWeight` on a two-element pair `{x, y}` (`x ≠ y`). -/
lemma turanWeight_pair [DecidableEq V] {r d a : ℕ} {c : V → Fin r} {x y : V} (hxy : x ≠ y) :
    turanWeight r d a c {x, y} =
      if (c x).val = 0 ∧ (c y).val = 0 then a - d
      else if c x = c y then a
      else a + 1 := by
  have hcard : #({x, y} : Finset V) = 2 := Finset.card_pair hxy
  have h0 : (∀ z ∈ ({x, y} : Finset V), (c z).val = 0) ↔
      ((c x).val = 0 ∧ (c y).val = 0) := by
    simp [Finset.mem_insert, Finset.mem_singleton]
  have h1 : (∀ u ∈ ({x, y} : Finset V), ∀ v ∈ ({x, y} : Finset V), c u = c v) ↔ c x = c y := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h x (Or.inl rfl) y (Or.inr rfl), fun heq u hu v hv ↦ ?_⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [heq]
  rw [turanWeight_def]
  simp only [hcard, ↓reduceDIte, h0, h1]

/-- Every edge weight in `turanWeight r d a c` is at most `a + 1`. -/
lemma turanWeight_le (r d a : ℕ) (c : V → Fin r) (e : Finset V) :
    turanWeight r d a c e ≤ a + 1 := by
  rw [turanWeight_def]
  split_ifs <;> omega

/-- Pulling back `turanWeight r d a c` along an injection `g : U ↪ V` yields
`turanWeight r d a (c ∘ g)`. -/
lemma turanWeight_map {U : Type*} (r d a : ℕ) (c : V → Fin r) (g : U ↪ V) (e : Finset U) :
    turanWeight r d a c (e.map g) = turanWeight r d a (c ∘ g) e := by
  have h0iff : (∀ x ∈ e.map g, (c x).val = 0) ↔ ∀ u ∈ e, ((c ∘ g) u).val = 0 := by
    simp [Finset.mem_map]
  have h1iff : (∀ x ∈ e.map g, ∀ y ∈ e.map g, c x = c y) ↔
      ∀ u ∈ e, ∀ v ∈ e, (c ∘ g) u = (c ∘ g) v := by
    simp [Finset.mem_map]
  rw [turanWeight_def, turanWeight_def, Finset.card_map]
  simp only [h0iff, h1iff]

/-- Membership in the generalized Turán multigraph family `T_{r,d}(a, n)`: `w` agrees on all
`2`-element subsets with `turanWeight r d a c` for some `r`-part partition `c : V → Fin r`. -/
def IsTuranMultigraph (r d a : ℕ) (w : Finset V → ℕ) : Prop :=
  ∃ c : V → Fin r, ∀ e : Finset V, #e = 2 → w e = turanWeight r d a c e

/-- Definitional unfolding of `IsTuranMultigraph`. -/
lemma isTuranMultigraph_def (r d a : ℕ) (w : Finset V → ℕ) :
    IsTuranMultigraph r d a w =
      (∃ c : V → Fin r, ∀ e : Finset V, #e = 2 → w e = turanWeight r d a c e) := by rfl

/-- `turanWeight r d a c` belongs to `IsTuranMultigraph r d a`. -/
lemma isTuranMultigraph_turanWeight (r d a : ℕ) (c : V → Fin r) :
    IsTuranMultigraph r d a (turanWeight r d a c) :=
  ⟨c, fun _ _ ↦ rfl⟩

/-- Pulling back `IsTuranMultigraph r d a w` along an embedding `g : U ↪ V` preserves
`IsTuranMultigraph r d a`. -/
lemma isTuranMultigraph_comp_emb {U : Type*} {r d a : ℕ} {w : Finset V → ℕ} (g : U ↪ V)
    (hw : IsTuranMultigraph r d a w) : IsTuranMultigraph r d a (fun e ↦ w (e.map g)) := by
  obtain ⟨c, hc⟩ := hw
  refine ⟨c ∘ g, fun e he ↦ ?_⟩
  change w (e.map g) = turanWeight r d a (c ∘ g) e
  rw [hc (e.map g) (by rw [Finset.card_map, he]), turanWeight_map]

/-- The extremal number of edges `Σ_{r,d}(a, n) = max { e(G) : G ∈ T_{r,d}(a, n) }`. -/
noncomputable def turanMaxEdges (r d a n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalWeight 2 w = m}

/-- Definitional unfolding of `turanMaxEdges`. -/
lemma turanMaxEdges_def (r d a n : ℕ) :
    turanMaxEdges r d a n =
      sSup {m : ℕ |
        ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalWeight 2 w = m} := by
  rfl

/-- The extremal multiplicity product `Π_{r,d}(a, n) = max { P(G) : G ∈ T_{r,d}(a, n) }`. -/
noncomputable def turanMaxProd (r d a n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalProd 2 w = m}

/-- Definitional unfolding of `turanMaxProd`. -/
lemma turanMaxProd_def (r d a n : ℕ) :
    turanMaxProd r d a n =
      sSup {m : ℕ |
        ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalProd 2 w = m} := by
  rfl

lemma bddAbove_turanMaxEdges_set (r d a n : ℕ) :
    BddAbove
      {m : ℕ |
        ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalWeight 2 w = m} := by
  refine ⟨(a + 1) * n.choose 2, ?_⟩
  rintro m ⟨w, ⟨c, hc⟩, rfl⟩
  calc uniformTotalWeight 2 w
      ≤ (a + 1) * (Fintype.card (Fin n)).choose 2 :=
        uniformTotalWeight_le_mul_choose_of_forall_le fun e he ↦ by
          rw [hc e he]; exact turanWeight_le r d a c e
    _ = (a + 1) * n.choose 2 := by simp

lemma bddAbove_turanMaxProd_set (r d a n : ℕ) :
    BddAbove
      {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalProd 2 w = m} := by
  refine ⟨(a + 1) ^ n.choose 2, ?_⟩
  rintro m ⟨w, ⟨c, hc⟩, rfl⟩
  calc uniformTotalProd 2 w
      ≤ uniformTotalProd 2 (fun _ : Finset (Fin n) ↦ a + 1) :=
        uniformTotalProd_le_of_le fun e he ↦ by
          rw [hc e he]; exact turanWeight_le r d a c e
    _ = (a + 1) ^ n.choose 2 := by simp

/-- Every multigraph in `T_{r,d}(a, |V|)` has edge-sum at most `Σ_{r,d}(a, |V|)`. -/
theorem uniformTotalWeight_le_turanMaxEdges [Fintype V] {r d a : ℕ} {w : Finset V → ℕ}
    (hw : IsTuranMultigraph r d a w) :
    uniformTotalWeight 2 w ≤ turanMaxEdges r d a (Fintype.card V) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let w' : Finset (Fin (Fintype.card V)) → ℕ := fun s ↦ w (s.map e.toEmbedding)
  have hw' : IsTuranMultigraph r d a w' := isTuranMultigraph_comp_emb e.toEmbedding hw
  have hwt : uniformTotalWeight 2 w' = uniformTotalWeight 2 w := by
    rw [uniformTotalWeight_def, uniformTotalWeight_def]
    refine Finset.sum_bij (fun s _ ↦ s.map e.toEmbedding)
      (fun s hs ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩)
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding e.toEmbedding).injective h)
      (fun s hs ↦ ⟨s.map e.symm.toEmbedding,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩,
        by ext x; simp⟩)
      (fun _ _ ↦ rfl)
  rw [turanMaxEdges_def]
  exact le_csSup (bddAbove_turanMaxEdges_set r d a (Fintype.card V)) ⟨w', hw', hwt⟩

/-- Every multigraph in `T_{r,d}(a, |V|)` has multiplicity product at most `Π_{r,d}(a, |V|)`. -/
theorem uniformTotalProd_le_turanMaxProd [Fintype V] {r d a : ℕ} {w : Finset V → ℕ}
    (hw : IsTuranMultigraph r d a w) :
    uniformTotalProd 2 w ≤ turanMaxProd r d a (Fintype.card V) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let w' : Finset (Fin (Fintype.card V)) → ℕ := fun s ↦ w (s.map e.toEmbedding)
  have hw' : IsTuranMultigraph r d a w' := isTuranMultigraph_comp_emb e.toEmbedding hw
  have hprod : uniformTotalProd 2 w' = uniformTotalProd 2 w :=
    uniformTotalProd_comp_equiv 2 e w
  rw [turanMaxProd_def]
  exact le_csSup (bddAbove_turanMaxProd_set r d a (Fintype.card V)) ⟨w', hw', hprod⟩

/-- For `1 ≤ r`, `Σ_{r,d}(a, n)` is attained by some multigraph in `T_{r,d}(a, n)`. -/
theorem exists_isTuranMultigraph_uniformTotalWeight_eq {r d a n : ℕ} (hr : 1 ≤ r) :
    ∃ w : Finset (Fin n) → ℕ,
      IsTuranMultigraph r d a w ∧ uniformTotalWeight 2 w = turanMaxEdges r d a n := by
  let c₀ : Fin n → Fin r := fun _ ↦ ⟨0, hr⟩
  have hne : Set.Nonempty
      {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalWeight 2 w = m} :=
    ⟨uniformTotalWeight 2 (turanWeight r d a c₀), turanWeight r d a c₀,
      isTuranMultigraph_turanWeight r d a c₀, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_turanMaxEdges_set r d a n)

/-- For `1 ≤ r`, `Π_{r,d}(a, n)` is attained by some multigraph in `T_{r,d}(a, n)`. -/
theorem exists_isTuranMultigraph_uniformTotalProd_eq {r d a n : ℕ} (hr : 1 ≤ r) :
    ∃ w : Finset (Fin n) → ℕ,
      IsTuranMultigraph r d a w ∧ uniformTotalProd 2 w = turanMaxProd r d a n := by
  let c₀ : Fin n → Fin r := fun _ ↦ ⟨0, hr⟩
  have hne : Set.Nonempty
      {m : ℕ | ∃ w : Finset (Fin n) → ℕ, IsTuranMultigraph r d a w ∧ uniformTotalProd 2 w = m} :=
    ⟨uniformTotalProd 2 (turanWeight r d a c₀), turanWeight r d a c₀,
      isTuranMultigraph_turanWeight r d a c₀, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_turanMaxProd_set r d a n)

/-- Every multigraph in `T_{r,d}(a, |V|)` is an `(s, Σ_{r,d}(a, s))`-multigraph. -/
theorem isSQMultigraph_of_isTuranMultigraph {r d a s : ℕ} {w : Finset V → ℕ}
    (hw : IsTuranMultigraph r d a w) : IsSQMultigraph s (turanMaxEdges r d a s) w := by
  intro X hX
  classical
  have hbij : Nonempty (Fin s ≃ ↥X) := by
    rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hX]
  rcases hbij with ⟨e⟩
  let g : Fin s ↪ V := ⟨fun i ↦ (e i).val, fun i j h ↦ e.injective (Subtype.ext h)⟩
  let w' : Finset (Fin s) → ℕ := fun ed ↦ w (ed.map g)
  have hw' : IsTuranMultigraph r d a w' := isTuranMultigraph_comp_emb g hw
  have hsum_eq : ∑ ed ∈ X.powersetCard 2, w ed = uniformTotalWeight 2 w' := by
    rw [uniformTotalWeight_def]
    refine (Finset.sum_bij (fun ed _ ↦ ed.map g)
      (fun ed hed ↦ Finset.mem_powersetCard.mpr
        ⟨fun v hv ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
          exact (e i).property,
          by rw [Finset.card_map, (Finset.mem_powersetCard.mp hed).2]⟩)
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding g).injective h)
      (fun ed hed ↦ by
        obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hed
        refine ⟨Finset.univ.filter (fun i ↦ (e i).val ∈ ed),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · have himg : (Finset.univ.filter (fun i ↦ (e i).val ∈ ed)).map g = ed := by
            ext v
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, g]
            refine ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ hi, fun hv ↦ ?_⟩
            have hval : (e (e.symm ⟨v, hsub hv⟩)).val = v :=
              congrArg Subtype.val (e.apply_symm_apply ⟨v, hsub hv⟩)
            exact ⟨e.symm ⟨v, hsub hv⟩, hval.symm ▸ hv, hval⟩
          rw [← Finset.card_map g, himg, hc]
        · ext v
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, g]
          refine ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ hi, fun hv ↦ ?_⟩
          have hval : (e (e.symm ⟨v, hsub hv⟩)).val = v :=
            congrArg Subtype.val (e.apply_symm_apply ⟨v, hsub hv⟩)
          exact ⟨e.symm ⟨v, hsub hv⟩, hval.symm ▸ hv, hval⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum_eq]
  simpa only [Fintype.card_fin] using uniformTotalWeight_le_turanMaxEdges hw'

/-- Canonical lower bound: for `1 ≤ r` and `2 ≤ s ≤ n`,
`Π_{r,d}(a, n) ≤ ex_Π(n, s, Σ_{r,d}(a, s))`. -/
theorem turanMaxProd_le_prodExtremal {r d a s n : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) (hsn : s ≤ n) :
    turanMaxProd r d a n ≤ prodExtremal n s (turanMaxEdges r d a s) := by
  obtain ⟨w, hw, hprod⟩ := exists_isTuranMultigraph_uniformTotalProd_eq (r := r) (d := d) (a := a)
    (n := n) hr
  rw [← hprod]
  simpa only [Fintype.card_fin] using uniformTotalProd_le_prodExtremal hs
    (by simpa using hsn) (isSQMultigraph_of_isTuranMultigraph hw)

/-- **Day–Falgas-Ravry–Treglown Conjecture (2022)**: for all integers `a, r ≥ 1`,
`0 ≤ d ≤ a - 1`, and `s ≥ (r - 1)(d + 1) + 2`, for all sufficiently large `n`,
`ex_Π(n, s, Σ_{r,d}(a, s)) = Π_{r,d}(a, n)`. -/
def DayFalgasRavryTreglownConjecture : Prop :=
  ∀ (a r s d : ℕ), 1 ≤ a → 1 ≤ r → d < a → (r - 1) * (d + 1) + 2 ≤ s →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      prodExtremal n s (turanMaxEdges r d a s) = turanMaxProd r d a n

/-- Definitional unfolding of `DayFalgasRavryTreglownConjecture`. -/
lemma dayFalgasRavryTreglownConjecture_def :
    DayFalgasRavryTreglownConjecture =
      (∀ (a r s d : ℕ), 1 ≤ a → 1 ≤ r → d < a → (r - 1) * (d + 1) + 2 ≤ s →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          prodExtremal n s (turanMaxEdges r d a s) = turanMaxProd r d a n) := by rfl

/-- Equivalence characterization of `DayFalgasRavryTreglownConjecture`. -/
lemma dayFalgasRavryTreglownConjecture_iff :
    DayFalgasRavryTreglownConjecture ↔
      ∀ (a r s d : ℕ), 1 ≤ a → 1 ≤ r → d < a → (r - 1) * (d + 1) + 2 ≤ s →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          prodExtremal n s (turanMaxEdges r d a s) = turanMaxProd r d a n := by rfl

end TuranMultigraph

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Sharpness witness for the integral AM–GM inequality (`Finset.prod_le_pow_mul_pow_of_sum_eq`)
and its `ω i₀ ≤ a - 1` refinement (`Finset.prod_le_mul_pow_mul_pow_of_le_pred`) on `Fin 4`. -/
theorem witness_integral_amgm_sharp :
    (∑ i : Fin 4, ![3, 3, 4, 4] i = 3 * 4 + 2 ∧
      ∏ i : Fin 4, ![3, 3, 4, 4] i = 3 ^ (4 - 2) * (3 + 1) ^ 2) ∧
    (∑ i : Fin 4, ![2, 4, 4, 4] i = 3 * 4 + 2 ∧
      ∏ i : Fin 4, ![2, 4, 4, 4] i = (3 - 1) * 3 ^ (4 - 2 - 2) * (3 + 1) ^ (2 + 1)) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Non-vacuity witness for `IsTuranMultigraph 4 2 5` on `Fin 4` (one vertex in each of the four
parts `V_0, V_1, V_2, V_3`) and `IsTuranMultigraph 4 2 5` on `Fin 5` (two vertices in `V_0`). -/
theorem witness_turanMultigraph_four_parts :
    let c₄ : Fin 4 → Fin 4 := id
    let c₅ : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]
    IsTuranMultigraph 4 2 5 (turanWeight 4 2 5 c₄) ∧
      uniformTotalProd 2 (turanWeight 4 2 5 c₄) = 6 ^ 6 ∧
      turanWeight 4 2 5 c₅ {0, 1} = 3 ∧
      turanWeight 4 2 5 c₅ {2, 3} = 6 := by
  refine ⟨isTuranMultigraph_turanWeight 4 2 5 id, ?_, ?_, ?_⟩
  · have h : ∀ e ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        turanWeight 4 2 5 id e = 6 := fun e he ↦ by
      have hc := (Finset.mem_powersetCard.mp he).2
      rw [Finset.card_eq_two] at hc
      obtain ⟨x, y, hxy, rfl⟩ := hc
      rw [turanWeight_pair hxy]
      split_ifs with h0 h1
      · exact False.elim (hxy (Fin.ext (h0.1.trans h0.2.symm)))
      · exact False.elim (hxy h1)
      · rfl
    rw [uniformTotalProd_def, Finset.prod_congr rfl h, Finset.prod_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    decide
  · rw [turanWeight_pair (by decide : (0 : Fin 5) ≠ 1)]
    decide
  · rw [turanWeight_pair (by decide : (2 : Fin 5) ≠ 3)]
    decide

end Witnesses

end ExtremalMultigraph
