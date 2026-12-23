module

public import PaperLib.Combinatorics.SimpleGraph.ConnectedSubsets
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Raney–Fuss–Catalan and Stirling Bounds for Rooted Connected Subsets

This module sharpens `PaperLib.Combinatorics.SimpleGraph.ConnectedSubsets` for fixed-size
rooted connected induced vertex subsets in bounded-degree graphs (Borgs–Chayes–Kahn–Lovász 2013,
*Left and right convergence of graphs with bounded degree*, Lemma 2.1):

1. **Raney cyclic-shift division**: for any simple graph $G = (V, E)$ of maximum degree at most
   $d$ and any $k \ge 1$ and $u \in V$, every connected $k$-element subset $W$ containing $u$
   has a breadth-first step code $C \subseteq \mathrm{Fin}\,k \times \mathrm{Fin}\,d$ of size
   $k - 1$ satisfying the ballot prefix invariant $m \le \sum_{j < m} |\{c \mid (j, c) \in C\}|$
   for every $m < k$. Because the $k$ cyclic row-shifts of distinct ballot codes are pairwise
   disjoint inside $\binom{\mathrm{Fin}\,k \times \mathrm{Fin}\,d}{k - 1}$, the exact count
   satisfies $k \cdot |\{W \subseteq V : u \in W,\ |W| = k,\ G[W]\text{ connected}\}| \le
   \binom{d k}{k - 1}$.
2. **Stirling asymptotic upper bound**: combining the Raney division bound with
   $(k - 1)!\,\binom{d k}{k - 1} \le (d k)^{k - 1}$ and Stirling's inequality
   $\sqrt{2\pi k}\,(k / e)^k \le k!$ yields the exact-$k$ Borgs–Chayes–Kahn–Lovász bound
   $e^k d^{k - 1} / (k^{3/2} \sqrt{2\pi})$ for every $d \in \mathbb{N}$ and $k \ge 1$.
3. **Witnesses and sharpness of exact cardinality**: explicit verification on $K_4$ ($d = 3,
   k = 2$), $K_1$ ($d = 0, k = 1$), and $K_2$ ($d = 1, k = 2$), where the exact-$2$ count is
   $1 \le e^2 / (2^{3/2}\sqrt{2\pi})$ whereas the cumulative at-most-$2$ count is $2$, strictly
   exceeding the bound.

## Main declarations

- `SimpleGraph.mul_card_filter_connected_induce_le_choose`,
  `SimpleGraph.card_filter_connected_induce_le_choose_div`,
  `SimpleGraph.ncard_setOf_finset_connected_induce_le_choose_div`,
  `SimpleGraph.ncard_setOf_connected_induce_le_choose_div`: exact Fuss–Catalan / Raney division
  bounds on rooted connected induced subsets of exact size $k \ge 1$.
- `SimpleGraph.card_filter_connected_induce_le_exp_mul_pow_div_rpow`,
  `SimpleGraph.ncard_setOf_finset_connected_induce_le_exp_mul_pow_div_rpow`,
  `SimpleGraph.ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow`,
  `SimpleGraph.ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow_of_degree_le`:
  Stirling-derived upper bounds $e^k d^{k - 1} / (k^{3/2} \sqrt{2\pi})$ for $k \ge 1$.
- `SimpleGraph.ncard_setOf_connected_induce_top_fin_two_two`,
  `SimpleGraph.not_ncard_setOf_connected_induce_le_two_top_fin_two`,
  `SimpleGraph.ncard_setOf_connected_induce_bot_fin_one_one`,
  `SimpleGraph.ncard_setOf_connected_induce_top_fin_four_raney`: concrete positive and
  sharpness witnesses.

## References

* Tobias Friedrich, Andreas Göbel, Martin S. Krejca, Marcus Pappik, *Polymer Dynamics via
  Cliques: New Conditions for Approximations*, arXiv:2007.08293 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators Finset Nat

namespace SimpleGraph

/-! ### 1. Cyclic-Shift Raney Argument -/

section RaneyRotation

private def rowCount {k d : ℕ} (C : Finset (Fin k × Fin d)) (j : ℕ) : ℕ :=
  #(C.filter fun p : Fin k × Fin d ↦ p.1.val = j)

private lemma sum_rowCount {k d : ℕ} (C : Finset (Fin k × Fin d)) :
    ∑ j ∈ Finset.range k, rowCount C j = #C := by
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint
      fun j ↦ C.filter fun p : Fin k × Fin d ↦ p.1.val = j :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ by
      simp only [Finset.mem_filter] at hpi hpj
      exact hij (hpi.2.symm.trans hpj.2)
  have hun :
      (Finset.range k).biUnion (fun j ↦ C.filter fun p : Fin k × Fin d ↦ p.1.val = j) = C := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp; exact ⟨p.1.val, p.1.isLt, hp, rfl⟩
  calc ∑ j ∈ Finset.range k, rowCount C j
      = #((Finset.range k).biUnion fun j ↦ C.filter fun p : Fin k × Fin d ↦ p.1.val = j) :=
        (Finset.card_biUnion hdisj).symm
    _ = #C := by rw [hun]

private def IsRaneyBallotCode (k d : ℕ) (C : Finset (Fin k × Fin d)) : Prop :=
  #C = k - 1 ∧ ∀ m < k, m ≤ ∑ j ∈ Finset.range m, rowCount C j

private def shiftBallotCode {k d : ℕ} (r : Fin k) (C : Finset (Fin k × Fin d)) :
    Finset (Fin k × Fin d) :=
  C.image fun p ↦ (p.1 - r, p.2)

private lemma card_shiftBallotCode {k d : ℕ} (r : Fin k) (C : Finset (Fin k × Fin d)) :
    #(shiftBallotCode r C) = #C := by
  let _ : NeZero k := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩
  refine Finset.card_image_of_injective C fun p₁ p₂ hp ↦ ?_
  have h1 : p₁.1 - r = p₂.1 - r := (Prod.mk.inj hp).1
  have h2 : p₁.2 = p₂.2 := (Prod.mk.inj hp).2
  have h1' : p₁.1 = p₂.1 := by simpa using congrArg (· + r) h1
  exact Prod.ext h1' h2

private lemma rowCount_shiftBallotCode {k d : ℕ} (r : Fin k) (C : Finset (Fin k × Fin d))
    {m : ℕ} (hm : m < k - r.val) :
    rowCount (shiftBallotCode r C) m = rowCount C (m + r.val) := by
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le m) (Nat.lt_of_lt_of_le hm (Nat.sub_le _ _))
  let _ : NeZero k := ⟨hk0.ne'⟩
  have hrlt : r.val < k := r.isLt
  have hm' : m + r.val < k := by omega
  have hm_lt : m < k := by omega
  let f : Fin k × Fin d → Fin k × Fin d := fun p ↦ (p.1 - r, p.2)
  have hf_inj : Function.Injective f := fun p₁ p₂ hp ↦ by
    have h1 : p₁.1 = p₂.1 := by simpa using congrArg (· + r) (Prod.mk.inj hp).1
    exact Prod.ext h1 (Prod.mk.inj hp).2
  have himg :
      (C.filter fun p ↦ p.1.val = m + r.val).image f =
        (shiftBallotCode r C).filter fun q ↦ q.1.val = m := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, shiftBallotCode, f]
    constructor
    · rintro ⟨p, ⟨hpC, hpval⟩, rfl⟩
      refine ⟨⟨p, hpC, rfl⟩, ?_⟩
      have hpeq : p.1 = (⟨m, hm_lt⟩ : Fin k) + r := by
        apply Fin.ext
        change p.1.val = (m + r.val) % k
        rw [hpval, Nat.mod_eq_of_lt hm']
      rw [hpeq, add_sub_cancel_right]
    · rintro ⟨⟨p, hpC, rfl⟩, hqval⟩
      refine ⟨p, ⟨hpC, ?_⟩, rfl⟩
      have hlhs : p.1 - r = ⟨m, hm_lt⟩ := Fin.ext hqval
      have hpr : p.1 = (⟨m, hm_lt⟩ : Fin k) + r := eq_add_of_sub_eq hlhs
      have hprval : p.1.val = (m + r.val) % k := by rw [hpr]; rfl
      rw [hprval, Nat.mod_eq_of_lt hm']
  rw [rowCount, ← himg, Finset.card_image_of_injective _ hf_inj, rowCount]

private lemma shiftBallotCode_injOn (k d : ℕ) (hk : 1 ≤ k) :
    Set.InjOn (fun x : Finset (Fin k × Fin d) × Fin k ↦ shiftBallotCode x.2 x.1)
      {x | IsRaneyBallotCode k d x.1} := by
  let _ : NeZero k := ⟨by omega⟩
  rintro ⟨C₁, r₁⟩ hC₁ ⟨C₂, r₂⟩ hC₂ heq
  simp only [Set.mem_ofPred_eq] at hC₁ hC₂
  change shiftBallotCode r₁ C₁ = shiftBallotCode r₂ C₂ at heq
  let r : Fin k := r₁ - r₂
  have hmem : ∀ (s : Fin k) (C : Finset (Fin k × Fin d)) (a : Fin k × Fin d),
      a ∈ shiftBallotCode s C ↔ (a.1 + s, a.2) ∈ C := by
    intro s C a
    simp only [shiftBallotCode, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hpeq⟩
      have h1 : p.1 - s = a.1 := (Prod.mk.inj hpeq).1
      have h2 : p.2 = a.2 := (Prod.mk.inj hpeq).2
      have hp1 : p.1 = a.1 + s := eq_add_of_sub_eq h1
      have hpeq' : p = (a.1 + s, a.2) := Prod.ext hp1 h2
      rwa [← hpeq']
    · intro h
      exact ⟨(a.1 + s, a.2), h, Prod.ext (add_sub_cancel_right a.1 s) rfl⟩
  have hC₂_eq : C₂ = shiftBallotCode r C₁ := by
    ext q
    have hL : (q.1 - r₂, q.2) ∈ shiftBallotCode r₂ C₂ ↔ q ∈ C₂ := by
      rw [hmem r₂ C₂, sub_add_cancel]
    have hR : (q.1 - r₂, q.2) ∈ shiftBallotCode r₁ C₁ ↔ q ∈ shiftBallotCode r C₁ := by
      rw [hmem r₁ C₁, hmem r C₁, show q.1 - r₂ + r₁ = q.1 + r by dsimp [r]; abel]
    exact (hL.symm.trans (by rw [heq])).trans hR
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr_ne (Fin.ext h)
    have hr_lt : r.val < k := r.isLt
    have h1 : r.val ≤ ∑ j ∈ Finset.range r.val, rowCount C₁ j := hC₁.2 r.val hr_lt
    have h2_raw : k - r.val ≤ ∑ j ∈ Finset.range (k - r.val), rowCount C₂ j :=
      hC₂.2 (k - r.val) (by omega)
    have h2 : k - r.val ≤ ∑ j ∈ Finset.Ico r.val k, rowCount C₁ j := by
      have hcongr :
          ∑ j ∈ Finset.range (k - r.val), rowCount C₂ j =
            ∑ j ∈ Finset.range (k - r.val), rowCount C₁ (j + r.val) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hC₂_eq, rowCount_shiftBallotCode r C₁ (Finset.mem_range.mp hj)]
      have h2_mid : k - r.val ≤ ∑ j ∈ Finset.range (k - r.val), rowCount C₁ (j + r.val) :=
        h2_raw.trans_eq hcongr
      refine h2_mid.trans_eq ?_
      have hcomm :
          ∑ j ∈ Finset.range (k - r.val), rowCount C₁ (j + r.val) =
            ∑ j ∈ Finset.Ico 0 (k - r.val), rowCount C₁ (r.val + j) := by
        rw [Finset.range_eq_Ico]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg (rowCount C₁) (Nat.add_comm j r.val)
      rw [hcomm, Finset.sum_Ico_add (fun i ↦ rowCount C₁ i) 0 (k - r.val) r.val]
      simp only [Nat.zero_add]
      congr 1
      ext x
      simp only [Finset.mem_Ico]
      omega
    have hsum :
        ∑ j ∈ Finset.range r.val, rowCount C₁ j + ∑ j ∈ Finset.Ico r.val k, rowCount C₁ j =
          #C₁ := by
      rw [Finset.sum_range_add_sum_Ico _ hr_lt.le, sum_rowCount]
    have hcontra : k ≤ k - 1 := by
      calc k = r.val + (k - r.val) := by omega
        _ ≤ ∑ j ∈ Finset.range r.val, rowCount C₁ j + ∑ j ∈ Finset.Ico r.val k, rowCount C₁ j :=
            add_le_add h1 h2
        _ = #C₁ := hsum
        _ = k - 1 := hC₁.1
    omega
  have hr_eq : r₁ = r₂ := sub_eq_zero.mp hr0
  subst hr_eq
  have hC_eq : C₁ = C₂ := by
    rw [hC₂_eq]
    ext p
    rw [hmem r C₁ p]
    simp [r]
  exact Prod.ext hC_eq rfl

end RaneyRotation

/-! ### 2. Exact-Size Raney Division Bounds -/

section RaneyBounds

variable {V : Type*}

/-- **Exact-size Raney–Fuss–Catalan bound (`Finset.filter` form)**: if every vertex of `G` has
degree at most `d` and `1 ≤ k`, then the number `c` of `k`-element vertex subsets `W : Finset V`
with `u ∈ W` and `(G.induce (W : Set V)).Connected` satisfies `k * c ≤ (d * k).choose (k - 1)`.
-/
theorem mul_card_filter_connected_induce_le_choose [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) {d k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hk : 1 ≤ k) :
    k * #(Finset.univ.filter fun W : Finset V ↦
      u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected) ≤ (d * k).choose (k - 1) := by
  let ℱ := Finset.univ.filter fun W : Finset V ↦
    u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected
  obtain ⟨code, hcode_inj, hcertificate⟩ := exists_injOn_connected_induce_ballotCode u d k hdeg hk
  have hballot : ∀ W ∈ ℱ, IsRaneyBallotCode k d (code W) := hcertificate
  let ψ : Finset V × Fin k → Finset (Fin k × Fin d) := fun p ↦ shiftBallotCode p.2 (code p.1)
  have hmaps :
      Set.MapsTo ψ ((ℱ ×ˢ (Finset.univ : Finset (Fin k)) : Finset _) : Set _)
        ((Finset.univ : Finset (Fin k × Fin d)).powersetCard (k - 1) : Set _) := by
    rintro ⟨W, r⟩ hWr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hWr
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    dsimp only [ψ]
    rw [card_shiftBallotCode, (hballot W hWr).1]
  have hinj : Set.InjOn ψ ((ℱ ×ˢ (Finset.univ : Finset (Fin k)) : Finset _) : Set _) := by
    rintro ⟨W₁, r₁⟩ h₁ ⟨W₂, r₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h₁ h₂
    dsimp only [ψ] at heq
    have hpair := @shiftBallotCode_injOn k d hk
      (code W₁, r₁) (hballot W₁ h₁) (code W₂, r₂) (hballot W₂ h₂) heq
    have hcode_eq : code W₁ = code W₂ := (Prod.mk.inj hpair).1
    have hr_eq : r₁ = r₂ := (Prod.mk.inj hpair).2
    exact Prod.ext (hcode_inj h₁ h₂ hcode_eq) hr_eq
  calc k * #ℱ
      = #ℱ * k := Nat.mul_comm k #ℱ
    _ = #(ℱ ×ˢ (Finset.univ : Finset (Fin k))) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ #((Finset.univ : Finset (Fin k × Fin d)).powersetCard (k - 1)) :=
        Finset.card_le_card_of_injOn ψ hmaps hinj
    _ = (#(Finset.univ : Finset (Fin k × Fin d))).choose (k - 1) :=
        Finset.card_powersetCard (k - 1) Finset.univ
    _ = (k * d).choose (k - 1) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ = (d * k).choose (k - 1) := by rw [Nat.mul_comm]

/-- **Divided Raney–Fuss–Catalan bound (`Finset.filter` form)**: for `1 ≤ k`, the number of
`k`-element connected vertex subsets containing `u` in a graph of degree at most `d` is at most
`(d * k).choose (k - 1) / k`. -/
theorem card_filter_connected_induce_le_choose_div [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) {d k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hk : 1 ≤ k) :
    #(Finset.univ.filter fun W : Finset V ↦
      u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected) ≤ (d * k).choose (k - 1) / k :=
  (Nat.le_div_iff_mul_le hk).mpr
    ((Nat.mul_comm _ k).trans_le (mul_card_filter_connected_induce_le_choose u hdeg hk))

/-- **Divided Raney–Fuss–Catalan bound (`Set (Finset V)` form)** for `1 ≤ k`. -/
theorem ncard_setOf_finset_connected_induce_le_choose_div [Finite V] {G : SimpleGraph V}
    (u : V) {d k : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hk : 1 ≤ k) :
    {W : Finset V | u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected}.ncard ≤
      (d * k).choose (k - 1) / k := by
  cases nonempty_fintype V
  classical
  rw [ncard_setOf_finset_connected_induce_eq_card_filter]
  exact card_filter_connected_induce_le_choose_div u
    (fun v ↦ (G.ncard_neighborSet v).symm.trans_le (hdeg v)) hk

/-- **Divided Raney–Fuss–Catalan bound (`Set V` form)** for `1 ≤ k`. -/
theorem ncard_setOf_connected_induce_le_choose_div [Finite V] {G : SimpleGraph V}
    (u : V) {d k : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hk : 1 ≤ k) :
    {W : Set V | u ∈ W ∧ W.ncard = k ∧ (G.induce W).Connected}.ncard ≤
      (d * k).choose (k - 1) / k := by
  rw [ncard_setOf_connected_induce_eq_ncard_finset]
  exact ncard_setOf_finset_connected_induce_le_choose_div u hdeg hk

end RaneyBounds

/-! ### 3. Stirling Asymptotic Upper Bound (Borgs–Chayes–Kahn–Lovász Lemma 2.1) -/

section StirlingBounds

variable {V : Type*}

private lemma choose_div_le_exp_mul_pow_div_rpow {d k : ℕ} (hk : 1 ≤ k) :
    (((d * k).choose (k - 1) / k : ℕ) : ℝ) ≤
      (Real.exp 1) ^ k * (d : ℝ) ^ (k - 1) / ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi) := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hpi_lt : 2 * Real.pi < (Real.exp 1) ^ 2 := by
        have h1 : Real.pi < 3.15 := Real.pi_lt_d2
        have h2 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        nlinarith
      have hsqrt_lt : √(2 * Real.pi) < Real.exp 1 := by
        rw [Real.sqrt_lt' (Real.exp_pos 1)]
        exact hpi_lt
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.div_self Nat.one_pos,
        Nat.cast_one, pow_one, pow_zero, mul_one, Real.one_rpow, one_mul]
      exact (one_le_div (Real.sqrt_pos.mpr (by positivity))).mpr hsqrt_lt.le
    · have hchoose0 : (0 * k).choose (k - 1) = 0 := by
        rw [Nat.zero_mul, Nat.choose_eq_zero_of_lt (by omega)]
      simp only [hchoose0, Nat.zero_div, Nat.cast_zero]
      have hpow0 : (0 : ℝ) ^ (k - 1) = 0 := zero_pow (by omega)
      simp [hpow0]
  · set q : ℕ := (d * k).choose (k - 1) / k
    have hq_mul : k * q ≤ (d * k).choose (k - 1) := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ k
    have hdesc : (k - 1)! * (d * k).choose (k - 1) ≤ (d * k) ^ (k - 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (d * k) (k - 1)
    have hfact : k * (k - 1)! = k ! := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.factorial_succ]
    have hnat : k ! * q ≤ d ^ (k - 1) * k ^ (k - 1) := by
      calc k ! * q
          = (k - 1)! * (k * q) := by rw [← hfact]; ring
        _ ≤ (k - 1)! * (d * k).choose (k - 1) := Nat.mul_le_mul_left _ hq_mul
        _ ≤ (d * k) ^ (k - 1) := hdesc
        _ = d ^ (k - 1) * k ^ (k - 1) := Nat.mul_pow d k (k - 1)
    have hreal : (q : ℝ) * (k ! : ℝ) ≤ (d : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 1) := by
      have h : (k ! : ℝ) * (q : ℝ) ≤ (d : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 1) := by
        exact_mod_cast hnat
      linarith [mul_comm (q : ℝ) (k ! : ℝ)]
    have hstir := Stirling.le_factorial_stirling k
    have hcomb :
        (q : ℝ) * (√(2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ≤
          (d : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 1) :=
      (mul_le_mul_of_nonneg_left hstir (Nat.cast_nonneg q)).trans hreal
    have hsqrt_split : √(2 * Real.pi * (k : ℝ)) = (k : ℝ) ^ ((1 : ℝ) / 2) * √(2 * Real.pi) := by
      rw [Real.sqrt_mul (by positivity), mul_comm (√(2 * Real.pi)), Real.sqrt_eq_rpow]
    have hk_pow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ']
    have hrpow_id : (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2)
          = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hk_pos 1 ((1 : ℝ) / 2)).symm
        _ = (k : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
    have hlhs_eq :
        (q : ℝ) * (√(2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) =
          (q : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) *
            ((k : ℝ) ^ (k - 1) / (Real.exp 1) ^ k) := by
      rw [hsqrt_split, div_pow, hk_pow, ← hrpow_id]
      ring
    rw [hlhs_eq] at hcomb
    have hdiv_pos : (0 : ℝ) < (k : ℝ) ^ (k - 1) / (Real.exp 1) ^ k := by positivity
    have hstep :
        (q : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) ≤
          (Real.exp 1) ^ k * (d : ℝ) ^ (k - 1) := by
      have hkpow_ne : (k : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hk_pos.ne'
      have hexp_ne : (Real.exp 1) ^ k ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
      have hmul := mul_le_mul_of_nonneg_right hcomb
        (by positivity : 0 ≤ (Real.exp 1) ^ k / (k : ℝ) ^ (k - 1))
      calc (q : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi))
          = (q : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) *
              ((k : ℝ) ^ (k - 1) / (Real.exp 1) ^ k) *
              ((Real.exp 1) ^ k / (k : ℝ) ^ (k - 1)) := by
            field_simp [hkpow_ne, hexp_ne]
        _ ≤ (d : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 1) *
              ((Real.exp 1) ^ k / (k : ℝ) ^ (k - 1)) := hmul
        _ = (Real.exp 1) ^ k * (d : ℝ) ^ (k - 1) := by field_simp [hkpow_ne]
    exact (le_div_iff₀ hden_pos).mpr hstep

/-- **Borgs–Chayes–Kahn–Lovász Lemma 2.1 (`Finset.filter` form)**: if every vertex of `G` has
degree at most `d` and `1 ≤ k`, then the number of connected induced `k`-vertex subsets containing
`u` is at most `e^k d^(k - 1) / (k^(3/2) √(2π))`. -/
theorem card_filter_connected_induce_le_exp_mul_pow_div_rpow [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) {d k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hk : 1 ≤ k) :
    (#(Finset.univ.filter fun W : Finset V ↦
        u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected) : ℝ) ≤
      (Real.exp 1) ^ k * (d : ℝ) ^ (k - 1) / ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
  have hnat : ((#(Finset.univ.filter fun W : Finset V ↦
      u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected) : ℕ) : ℝ) ≤
      (((d * k).choose (k - 1) / k : ℕ) : ℝ) := by
    exact_mod_cast card_filter_connected_induce_le_choose_div u hdeg hk
  exact hnat.trans (choose_div_le_exp_mul_pow_div_rpow hk)

/-- **Borgs–Chayes–Kahn–Lovász Lemma 2.1 (`Set (Finset V)` form)** for `1 ≤ k`. -/
theorem ncard_setOf_finset_connected_induce_le_exp_mul_pow_div_rpow [Finite V]
    {G : SimpleGraph V} (u : V) {d k : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (hk : 1 ≤ k) :
    ({W : Finset V | u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected}.ncard : ℝ) ≤
      (Real.exp 1) ^ k * (d : ℝ) ^ (k - 1) / ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
  have hnat :
      (({W : Finset V | u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected}.ncard : ℕ) : ℝ) ≤
        (((d * k).choose (k - 1) / k : ℕ) : ℝ) := by
    exact_mod_cast ncard_setOf_finset_connected_induce_le_choose_div u hdeg hk
  exact hnat.trans (choose_div_le_exp_mul_pow_div_rpow hk)

/-- **Borgs–Chayes–Kahn–Lovász Lemma 2.1 (`Set V` form)** for `1 ≤ k`. -/
theorem ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow [Finite V] {G : SimpleGraph V}
    (u : V) {d k : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hk : 1 ≤ k) :
    ({W : Set V | u ∈ W ∧ W.ncard = k ∧ (G.induce W).Connected}.ncard : ℝ) ≤
      (Real.exp 1) ^ k * (d : ℝ) ^ (k - 1) / ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
  rw [ncard_setOf_connected_induce_eq_ncard_finset]
  exact ncard_setOf_finset_connected_induce_le_exp_mul_pow_div_rpow u hdeg hk

/-- Convenience `G.degree` wrapper for
`SimpleGraph.ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow`. -/
theorem ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow_of_degree_le [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (u : V) {d k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hk : 1 ≤ k) :
    ({W : Set V | u ∈ W ∧ W.ncard = k ∧ (G.induce W).Connected}.ncard : ℝ) ≤
      (Real.exp 1) ^ k * (d : ℝ) ^ (k - 1) / ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) :=
  ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow u
    (fun v ↦ (G.ncard_neighborSet v).trans_le (hdeg v)) hk

end StirlingBounds

/-! ### 4. Concrete Positive and Exact-Size Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `⊤ : SimpleGraph (Fin 2)` (`d = 1`, `k = 2` at root `0`): there is
precisely `1` connected `2`-element subset containing `0` (namely `{0, 1}`), satisfying both
`2 * 1 ≤ (1 * 2).choose 1 = 2` and `1 ≤ exp 1 ^ 2 * 1 / (2 ^ (3/2) * √(2π))`. -/
theorem ncard_setOf_connected_induce_top_fin_two_two :
    (∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1) ∧
      {W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard =
        1 ∧
      2 * {W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard ≤
        (1 * 2).choose (2 - 1) ∧
      ({W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ W.ncard = 2 ∧
          ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard : ℝ) ≤
        (Real.exp 1) ^ 2 * (1 : ℝ) ^ (2 - 1) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
  have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1 := by decide
  have hncard_deg : ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1 := fun v ↦
    ((⊤ : SimpleGraph (Fin 2)).ncard_neighborSet v).trans_le (hdeg v)
  have hcount :
      {W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard =
        1 := by
    rw [ncard_setOf_connected_induce_eq_ncard_finset,
      ncard_setOf_finset_connected_induce_eq_card_filter]
    decide
  have hdiv :
      2 * {W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard ≤
        (1 * 2).choose (2 - 1) := by
    rw [hcount]
    decide
  exact ⟨hncard_deg, hcount, hdiv, by
    simpa using ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow (d := 1) (k := 2)
      0 hncard_deg (by omega)⟩

/-- Exact-size necessity witness on `⊤ : SimpleGraph (Fin 2)` (`d = 1`, `k = 2`): counting all
connected induced subsets of size *at most* `2` containing `0` gives `2` (`{0}` and `{0, 1}`),
which strictly exceeds `e^2 * 1^1 / (2^(3/2) * √(2π))`. -/
theorem not_ncard_setOf_connected_induce_le_two_top_fin_two :
    (∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1) ∧
      {W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ 1 ≤ W.ncard ∧ W.ncard ≤ 2 ∧
          ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard = 2 ∧
      ¬ (({W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ 1 ≤ W.ncard ∧ W.ncard ≤ 2 ∧
          ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard : ℝ) ≤
        (Real.exp 1) ^ 2 * (1 : ℝ) ^ (2 - 1) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi))) := by
  have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1 := by decide
  have hncard_deg : ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1 := fun v ↦
    ((⊤ : SimpleGraph (Fin 2)).ncard_neighborSet v).trans_le (hdeg v)
  have hcount :
      {W : Set (Fin 2) |
        (0 : Fin 2) ∈ W ∧ 1 ≤ W.ncard ∧ W.ncard ≤ 2 ∧
          ((⊤ : SimpleGraph (Fin 2)).induce W).Connected}.ncard = 2 := by
    have himg :
        (fun W : Finset (Fin 2) ↦ (W : Set (Fin 2))) ''
          {W : Finset (Fin 2) |
            (0 : Fin 2) ∈ W ∧ 1 ≤ #W ∧ #W ≤ 2 ∧
              ((⊤ : SimpleGraph (Fin 2)).induce (W : Set (Fin 2))).Connected} =
            {W : Set (Fin 2) |
              (0 : Fin 2) ∈ W ∧ 1 ≤ W.ncard ∧ W.ncard ≤ 2 ∧
                ((⊤ : SimpleGraph (Fin 2)).induce W).Connected} := by
      ext S
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨W, ⟨h0, h1, h2, hc⟩, rfl⟩
        exact ⟨h0, (Set.ncard_coe_finset W).symm ▸ h1, (Set.ncard_coe_finset W).symm ▸ h2, hc⟩
      · rintro ⟨h0, h1, h2, hc⟩
        have hfin : S.Finite := Set.toFinite S
        refine ⟨hfin.toFinset, ⟨hfin.mem_toFinset.mpr h0, ?_, ?_, ?_⟩, hfin.coe_toFinset⟩
        · rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]
        · rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]
        · rwa [hfin.coe_toFinset]
    rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective]
    have hcoe :
        ((Finset.univ.filter fun W : Finset (Fin 2) ↦
          (0 : Fin 2) ∈ W ∧ 1 ≤ #W ∧ #W ≤ 2 ∧
            ((⊤ : SimpleGraph (Fin 2)).induce (W : Set (Fin 2))).Connected :
              Finset (Finset (Fin 2))) : Set (Finset (Fin 2))) =
          {W : Finset (Fin 2) |
            (0 : Fin 2) ∈ W ∧ 1 ≤ #W ∧ #W ≤ 2 ∧
              ((⊤ : SimpleGraph (Fin 2)).induce (W : Set (Fin 2))).Connected} := by
      ext W; simp
    rw [← hcoe, Set.ncard_coe_finset]
    decide
  refine ⟨hncard_deg, hcount, ?_⟩
  rw [hcount]
  intro hle
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi) := by positivity
  have hle' : (2 : ℝ) ≤ (Real.exp 1) ^ 2 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
    simpa using hle
  have hcross : 2 * ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) ≤ (Real.exp 1) ^ 2 :=
    (le_div_iff₀ hden_pos).mp hle'
  have hden_lb : (4 : ℝ) * √Real.pi = (2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi) := by
    rw [h2pow, Real.sqrt_mul (by norm_num)]
    calc (4 : ℝ) * √Real.pi
        = 2 * (√2 ^ 2 * √Real.pi) := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ = 2 * √2 * (√2 * √Real.pi) := by ring
  rw [← hden_lb] at hcross
  have hsq : 64 * Real.pi ≤ (Real.exp 1) ^ 4 := by
    have h1 : (8 * √Real.pi) ^ 2 ≤ ((Real.exp 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith : 8 * √Real.pi ≤ (Real.exp 1) ^ 2) 2
    have hsq_lhs : (8 * √Real.pi) ^ 2 = 64 * Real.pi := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
    nlinarith
  have hlt1 : (192 : ℝ) < 64 * Real.pi := by linarith
  have hexp_nonneg : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hlt2 : (Real.exp 1) ^ 4 < (2.7183 : ℝ) ^ 4 := by gcongr
  have hlt3 : (2.7183 : ℝ) ^ 4 < 192 := by norm_num
  linarith

/-- Positive `d = 0, k = 1` witness on `⊥ : SimpleGraph (Fin 1)`: count `1 ≤ exp 1 / √(2π)`. -/
theorem ncard_setOf_connected_induce_bot_fin_one_one :
    (∀ v : Fin 1, ((⊥ : SimpleGraph (Fin 1)).neighborSet v).ncard ≤ 0) ∧
      {W : Set (Fin 1) |
        (0 : Fin 1) ∈ W ∧ W.ncard = 1 ∧ ((⊥ : SimpleGraph (Fin 1)).induce W).Connected}.ncard =
        1 ∧
      ({W : Set (Fin 1) |
        (0 : Fin 1) ∈ W ∧ W.ncard = 1 ∧
          ((⊥ : SimpleGraph (Fin 1)).induce W).Connected}.ncard : ℝ) ≤
        (Real.exp 1) ^ 1 * (0 : ℝ) ^ (1 - 1) /
          ((1 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
  have hdeg : ∀ v : Fin 1, (⊥ : SimpleGraph (Fin 1)).degree v ≤ 0 := by decide
  have hncard_deg : ∀ v : Fin 1, ((⊥ : SimpleGraph (Fin 1)).neighborSet v).ncard ≤ 0 := fun v ↦
    ((⊥ : SimpleGraph (Fin 1)).ncard_neighborSet v).trans_le (hdeg v)
  have hcount :
      {W : Set (Fin 1) |
        (0 : Fin 1) ∈ W ∧ W.ncard = 1 ∧ ((⊥ : SimpleGraph (Fin 1)).induce W).Connected}.ncard =
        1 := by
    rw [ncard_setOf_connected_induce_eq_ncard_finset,
      ncard_setOf_finset_connected_induce_eq_card_filter]
    decide
  exact ⟨hncard_deg, hcount, by
    simpa using ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow (d := 0) (k := 1)
      0 hncard_deg (by omega)⟩

/-- Positive `d = 3, k = 2` witness on `⊤ : SimpleGraph (Fin 4)`: exact count `3` satisfies
`2 * 3 ≤ (3 * 2).choose 1 = 6` and `3 ≤ exp 1 ^ 2 * 3 / (2 ^ (3/2) * √(2π))`. -/
theorem ncard_setOf_connected_induce_top_fin_four_raney :
    (∀ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborSet v).ncard ≤ 3) ∧
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 4)).induce W).Connected}.ncard =
        3 ∧
      ({W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧
          ((⊤ : SimpleGraph (Fin 4)).induce W).Connected}.ncard : ℝ) ≤
        (Real.exp 1) ^ 2 * (3 : ℝ) ^ (2 - 1) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v ≤ 3 := by decide
  have hncard_deg : ∀ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborSet v).ncard ≤ 3 := fun v ↦
    ((⊤ : SimpleGraph (Fin 4)).ncard_neighborSet v).trans_le (hdeg v)
  have hcount :
      {W : Set (Fin 4) |
        (0 : Fin 4) ∈ W ∧ W.ncard = 2 ∧ ((⊤ : SimpleGraph (Fin 4)).induce W).Connected}.ncard =
        3 := by
    rw [ncard_setOf_connected_induce_eq_ncard_finset,
      ncard_setOf_finset_connected_induce_eq_card_filter]
    decide
  exact ⟨hncard_deg, hcount, by
    simpa using ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow (d := 3) (k := 2)
      0 hncard_deg (by omega)⟩

end Witnesses

end SimpleGraph
