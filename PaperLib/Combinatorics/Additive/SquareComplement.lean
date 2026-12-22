module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Additive Complements of the Positive Squares

This module develops the theory of additive complements of the set of positive integer squares
`Set.positiveSquares = {s : ℕ | ∃ m ≥ 1, m ^ 2 = s}` under standard Lean axioms, establishing
counting and
representation-sum identities, order-enumeration (`Nat.nth`) and `EReal` lower-density bridges,
the sharp `4 / π` lower bound of Cilleruelo (1993) and Habsieger (1995) via the truncated-arcsine
Mean Value Theorem method of Balasubramanian and Ramana (2001), and an explicit sparse `O(√N)`
dyadic square-complement witness:

1. **Positive squares (`Set.positiveSquares`)**: membership, positivity, infinitude, discrete and
   real counting formulas `positiveSquares.natCount N = Nat.sqrt N` and
   `positiveSquares.realCount x = ⌊Real.sqrt x⌋₊`, zero-sum vanishing, and partial-sum identities
   relating `Set.sumRepCount` to shifted counting sums `B.natCount (N - m ^ 2)`.
2. **Order-enumeration bridges and general complement density**: bridges between `Set.natCount`,
   `Nat.count`, and `Nat.nth`, lower-density bound `1 ≤ liminf (∑_{n ≤ N} r_{A,B}(n)) / N` in
   `EReal` for arbitrary additive complements, and infinitude of any additive complement of
   `Set.positiveSquares`.
3. **Cilleruelo–Habsieger–Balasubramanian–Ramana `4 / π` lower bound**: eventual discrete bound
   `(4 / π - ε) * √N ≤ W.natCount N`, eventual real bound `(4 / π - ε) * √x ≤ W.realCount x`,
   and extended-real lower-density bound `(4 / π : EReal) ≤ liminf (W.natCount N / √N)`.
4. **Dyadic sparse square-complement witness (`Set.dyadicSquareComplement`)**: explicit union of
   dyadic intervals forming an infinite additive complement of `Set.positiveSquares` with uniform
   counting bound `(dyadicSquareComplement.natCount N : ℝ) ≤ 25 * √N` for all `N ≥ 1`.

## Main declarations

- `Set.positiveSquares`, `Set.positiveSquares_def`, `Set.mem_positiveSquares`,
  `Set.zero_notMem_positiveSquares`, `Set.one_mem_positiveSquares`,
  `Set.pow_two_mem_positiveSquares`, `Set.pos_of_mem_positiveSquares`,
  `Set.natCount_positiveSquares`, `Set.realCount_positiveSquares`,
  `Set.infinite_positiveSquares`, `Set.sumRepCount_positiveSquares_zero_left`,
  `Set.sumRepCount_positiveSquares_zero_right`,
  `Set.sum_Iic_sumRepCount_positiveSquares_eq_sum_Icc`,
  `Set.sum_Icc_sumRepCount_positiveSquares_eq_sum_natCount`: positive squares, counting formulas,
  and representation partial sums.
- `Set.natCount_eq_count_succ`, `Set.natCount_nth_of_infinite`,
  `Set.nth_sub_one_le_of_realCount_eq`,
  `Set.IsAdditiveComplement.one_le_liminf_sum_sumRepCount_div`,
  `Set.IsAdditiveComplement.infinite_of_positiveSquares_left`,
  `Set.IsAdditiveComplement.infinite_of_positiveSquares_right`: `Nat.nth` counting bridges,
  mean representation density, and square-complement infinitude.
- `Set.eventually_natCount_ge_of_isAdditiveComplement_positiveSquares`,
  `Set.eventually_realCount_ge_of_isAdditiveComplement_positiveSquares`,
  `Set.cilleruelo_liminf_natCount_div_sqrt_ge`: Cilleruelo–Habsieger–Balasubramanian–Ramana
  `4 / π` lower bounds.
- `Set.dyadicSquareComplement`, `Set.dyadicSquareComplement_def`,
  `Set.mem_dyadicSquareComplement`, `Set.isAdditiveComplement_dyadicSquareComplement`,
  `Set.infinite_dyadicSquareComplement`, `Set.natCount_dyadicSquareComplement_le`: concrete
  sparse `O(√N)` additive-complement witness for `Set.positiveSquares`.

## References

* Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, Yutong Xia, *A note on additive complements of the
  squares*, arXiv:2211.16810 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### 1. Positive squares, counting formulas, and representation partial sums -/

section PositiveSquares

/-- The set `{1, 4, 9, 16, ...}` of positive integer squares `m ^ 2` with `m ≥ 1`. -/
def positiveSquares : Set ℕ :=
  {s : ℕ | ∃ m ≥ 1, m ^ 2 = s}

/-- Definitional unfolding of `Set.positiveSquares`. -/
theorem positiveSquares_def :
    positiveSquares = {s : ℕ | ∃ m ≥ 1, m ^ 2 = s} := rfl

@[simp, grind =]
theorem mem_positiveSquares {s : ℕ} :
    s ∈ positiveSquares ↔ ∃ m ≥ 1, m ^ 2 = s := Iff.rfl

/-- `0` does not belong to `Set.positiveSquares`. -/
theorem zero_notMem_positiveSquares : 0 ∉ positiveSquares := by
  rintro ⟨m, hm, h⟩
  have hpos : 0 < m ^ 2 := by positivity
  omega

/-- `1` belongs to `Set.positiveSquares`. -/
theorem one_mem_positiveSquares : 1 ∈ positiveSquares :=
  ⟨1, le_rfl, one_pow 2⟩

/-- Every square `m ^ 2` with `1 ≤ m` belongs to `Set.positiveSquares`. -/
theorem pow_two_mem_positiveSquares {m : ℕ} (hm : 1 ≤ m) :
    m ^ 2 ∈ positiveSquares :=
  ⟨m, hm, rfl⟩

/-- Every element of `Set.positiveSquares` is strictly positive. -/
theorem pos_of_mem_positiveSquares {s : ℕ} (hs : s ∈ positiveSquares) : 0 < s := by
  obtain ⟨m, hm, rfl⟩ := hs
  positivity

/-- Discrete counting formula `positiveSquares.natCount N = Nat.sqrt N`. -/
theorem natCount_positiveSquares (N : ℕ) :
    positiveSquares.natCount N = Nat.sqrt N := by
  rw [natCount_def]
  have hcard : ((Finset.Icc 1 (Nat.sqrt N) : Finset ℕ) : Set ℕ).ncard = Nat.sqrt N := by
    rw [Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [← hcard]
  symm
  refine Set.ncard_congr (fun m _ ↦ m ^ 2) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm
    exact ⟨pow_two_mem_positiveSquares hm.1,
      Set.mem_Iic.mpr (by simpa only [sq] using Nat.le_sqrt.mp hm.2)⟩
  · intro m₁ m₂ _ _ hsq
    have hmul : m₁ * m₁ = m₂ * m₂ := by simpa only [sq] using hsq
    nlinarith
  · rintro s ⟨⟨m, hm1, rfl⟩, hsN⟩
    simp only [Set.mem_Iic] at hsN
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hm1, Nat.le_sqrt.mpr (by simpa only [sq] using hsN)⟩

/-- Real-threshold counting formula `positiveSquares.realCount x = ⌊Real.sqrt x⌋₊` for `0 ≤ x`. -/
theorem realCount_positiveSquares {x : ℝ} (hx : 0 ≤ x) :
    positiveSquares.realCount x = ⌊Real.sqrt x⌋₊ := by
  rw [positiveSquares.realCount_eq_natCount_floor hx, natCount_positiveSquares]
  symm
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg x)]
  set k := Nat.sqrt ⌊x⌋₊
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    have hk : k * k ≤ ⌊x⌋₊ := Nat.sqrt_le ⌊x⌋₊
    have hk_cast : (k : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) := by
      simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hk
    exact hk_cast.trans (Nat.floor_le hx)
  · have hk : ⌊x⌋₊ < (k + 1) * (k + 1) := Nat.lt_succ_sqrt ⌊x⌋₊
    have hk1 : ⌊x⌋₊ + 1 ≤ (k + 1) ^ 2 := by nlinarith
    have hlt : x < ((k : ℝ) + 1) ^ 2 :=
      (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hk1)
    have hpos : 0 ≤ (k : ℝ) + 1 := by positivity
    calc Real.sqrt x < Real.sqrt (((k : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt hx hlt
      _ = (k : ℝ) + 1 := Real.sqrt_sq hpos

/-- `Set.positiveSquares` is infinite. -/
theorem infinite_positiveSquares : positiveSquares.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  exact fun n ↦ ⟨(n + 1) ^ 2, pow_two_mem_positiveSquares (by omega), by nlinarith⟩

@[simp]
theorem sumRepCount_positiveSquares_zero_left (B : Set ℕ) :
    sumRepCount positiveSquares B 0 = 0 := by
  by_contra hne
  obtain ⟨s, hs, b, _, hsb⟩ := sumRepCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
  have hs_pos := pos_of_mem_positiveSquares hs
  omega

@[simp]
theorem sumRepCount_positiveSquares_zero_right (A : Set ℕ) :
    sumRepCount A positiveSquares 0 = 0 := by
  rw [sumRepCount_comm, sumRepCount_positiveSquares_zero_left]

/-- Dropping `n = 0` from the prefix sum of `sumRepCount positiveSquares B`. -/
theorem sum_Iic_sumRepCount_positiveSquares_eq_sum_Icc (B : Set ℕ) (N : ℕ) :
    (∑ n ∈ Finset.Iic N, sumRepCount positiveSquares B n) =
      ∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares B n := by
  have hpart : Finset.Iic N = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
  rw [hpart, Finset.sum_insert hnot, sumRepCount_positiveSquares_zero_left, zero_add]

private lemma sum_Icc_sumRepCount_positiveSquares_nsmul {M : Type*} [AddCommMonoid M]
    (B : Set ℕ) [DecidablePred (· ∈ B)] (N : ℕ) (g : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares B n • g n =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt N),
        ∑ b ∈ (Finset.Iic (N - m ^ 2)).filter (· ∈ B), g (m ^ 2 + b) := by
  classical
  have hL : ∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares B n • g n =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦
        (Finset.range (n + 1)).filter fun s ↦ s ∈ positiveSquares ∧ n - s ∈ B), g p.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only
    rw [sumRepCount_eq_card_filter, ← Finset.sum_const]
  rw [hL, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun q _ ↦ ⟨q.1 ^ 2 + q.2, q.1 ^ 2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, b⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic,
      Finset.mem_range] at hq ⊢
    have hmN : m ^ 2 ≤ N := by simpa only [sq] using Nat.le_sqrt.mp hq.1.2
    have hm1 : 1 ≤ m ^ 2 := by nlinarith [hq.1.1]
    exact ⟨⟨by omega, by omega⟩, by omega, pow_two_mem_positiveSquares hq.1.1,
      by simpa only [Nat.add_sub_cancel_left] using hq.2.2⟩
  · rintro ⟨m₁, b₁⟩ _ ⟨m₂, b₂⟩ _ heq
    simp only [Sigma.mk.injEq] at heq
    have hm : m₁ = m₂ := by
      have hsq : m₁ ^ 2 = m₂ ^ 2 := eq_of_heq heq.2
      have hmul : m₁ * m₁ = m₂ * m₂ := by simpa only [sq] using hsq
      nlinarith
    subst hm
    have hb : b₁ = b₂ := by omega
    subst hb
    rfl
  · rintro ⟨n, s⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Iic] at hp ⊢
    obtain ⟨m, hm1, rfl⟩ := hp.2.2.1
    have hm_le_n : m ^ 2 ≤ n := by omega
    have hmN : m ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      have : m ^ 2 ≤ N := hm_le_n.trans hp.1.2
      simpa only [sq] using this)
    have hsub_le : n - m ^ 2 ≤ N - m ^ 2 := Nat.sub_le_sub_right hp.1.2 (m ^ 2)
    have hadd_eq : m ^ 2 + (n - m ^ 2) = n := Nat.add_sub_of_le hm_le_n
    exact ⟨⟨m, n - m ^ 2⟩, ⟨⟨hm1, hmN⟩, hsub_le, hp.2.2.2⟩, Sigma.ext hadd_eq HEq.rfl⟩
  · rintro ⟨_, _⟩ _
    rfl

/-- Exact partial-sum identity expressing `∑_{1 ≤ n ≤ N} sumRepCount positiveSquares B n` in terms
of `B.natCount (N - m ^ 2)` over `1 ≤ m ≤ Nat.sqrt N`. -/
theorem sum_Icc_sumRepCount_positiveSquares_eq_sum_natCount (B : Set ℕ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares B n) =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), B.natCount (N - m ^ 2) := by
  classical
  have h := sum_Icc_sumRepCount_positiveSquares_nsmul B N (fun _ ↦ (1 : ℕ))
  simp only [smul_eq_mul, mul_one, Finset.sum_const] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [B.natCount_eq_card_filter]

end PositiveSquares

/-! ### 2. `Nat.nth` counting bridges and general complement density -/

section NthAndDensity

/-- Bridge between `Set.natCount` and `Nat.count`: `A.natCount n = Nat.count (· ∈ A) (n + 1)`. -/
theorem natCount_eq_count_succ (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    A.natCount n = Nat.count (· ∈ A) (n + 1) := by
  rw [A.natCount_eq_card_filter, Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]

/-- At the `k`-th element (`0`-indexed) of an infinite set `A ⊆ ℕ`, `A.natCount` equals `k + 1`. -/
theorem natCount_nth_of_infinite {A : Set ℕ} (hA : A.Infinite) (k : ℕ) :
    A.natCount (Nat.nth (· ∈ A) k) = k + 1 := by
  classical
  rw [natCount_eq_count_succ]
  exact Nat.count_nth_succ_of_infinite hA k

/-- If `A ⊆ ℕ` is infinite and `A.realCount x = ℓ` with `1 ≤ ℓ`, then the `(ℓ - 1)`-th element of
`A` is at most `x`. -/
theorem nth_sub_one_le_of_realCount_eq {A : Set ℕ} (hA : A.Infinite) {x : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hc : A.realCount x = ℓ) :
    (Nat.nth (· ∈ A) (ℓ - 1) : ℝ) ≤ x := by
  classical
  have hx : 0 ≤ x := by
    by_contra hneg
    have h0 := A.realCount_of_neg (lt_of_not_ge hneg)
    omega
  rw [A.realCount_eq_natCount_floor hx] at hc
  rw [← Nat.le_floor_iff hx]
  by_contra hgt
  set a := Nat.nth (· ∈ A) (ℓ - 1)
  have ha_mem : a ∈ A := Nat.nth_mem_of_infinite hA (ℓ - 1)
  have ha_cnt : A.natCount a = ℓ := by
    rw [← Nat.sub_add_cancel hℓ]
    exact natCount_nth_of_infinite hA (ℓ - 1)
  have ha_pos : 1 ≤ a := by omega
  have hpred : A.natCount (a - 1) + 1 = A.natCount a := by
    have hs := A.natCount_succ (a - 1)
    rw [Nat.sub_add_cancel ha_pos] at hs
    simp only [ha_mem, ↓reduceIte] at hs
    exact hs.symm
  have hmono : A.natCount ⌊x⌋₊ ≤ A.natCount (a - 1) := A.natCount_mono (by omega)
  omega

private lemma ereal_le_liminf_of_eventually_ge {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in l, c - ε ≤ f n) :
    (c : EReal) ≤ Filter.liminf (fun n ↦ (f n : EReal)) l := by
  have hle : ∀ ε > 0, ((c - ε : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ (f n : EReal)) l := by
    intro ε hε
    rw [Filter.liminf_eq]
    exact le_sSup (by simpa only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] using h ε hε)
  cases hlim : Filter.liminf (fun n ↦ (f n : EReal)) l using EReal.rec with
  | bot =>
    have h1 := hle 1 zero_lt_one
    rw [hlim] at h1
    exact (EReal.coe_ne_bot _ (le_bot_iff.mp h1)).elim
  | top => exact le_top
  | coe y =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    have hy := hle ((c - y) / 2) (by linarith)
    rw [hlim, EReal.coe_le_coe_iff] at hy
    linarith

/-- For any additive complement pair `(A, B)`, the average prefix representation count has `EReal`
limit inferior at least `1`. -/
theorem IsAdditiveComplement.one_le_liminf_sum_sumRepCount_div {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) :
    (1 : EReal) ≤ Filter.liminf
      (fun N : ℕ ↦ (((∑ n ∈ Finset.Iic N, (sumRepCount A B n : ℝ)) / (N : ℝ) : ℝ) : EReal))
      Filter.atTop := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (isAdditiveComplement_iff_eventually_sumRepCount_pos.mp hAB)
  rw [← EReal.coe_one]
  refine ereal_le_liminf_of_eventually_ge fun ε hε ↦ ?_
  rw [Filter.eventually_atTop]
  refine ⟨max (max N₀ 1) (⌈(N₀ : ℝ) / ε⌉₊ + 1), fun N hN ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := ((le_max_left N₀ 1).trans (le_max_left _ _)).trans hN
  have hN1 : 1 ≤ N := ((le_max_right N₀ 1).trans (le_max_left _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsub : Finset.Icc N₀ N ⊆ Finset.Iic N := fun k hk ↦
    Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2
  have hsum_ge : ((N + 1 - N₀ : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Iic N, (sumRepCount A B n : ℝ) := by
    calc ((N + 1 - N₀ : ℕ) : ℝ)
        = ∑ _n ∈ Finset.Icc N₀ N, (1 : ℝ) := by simp [Nat.card_Icc]
      _ ≤ ∑ n ∈ Finset.Icc N₀ N, (sumRepCount A B n : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ by exact_mod_cast hN₀ n (Finset.mem_Icc.mp hn).1
      _ ≤ ∑ n ∈ Finset.Iic N, (sumRepCount A B n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  have hcast : (N : ℝ) - (N₀ : ℝ) ≤ ((N + 1 - N₀ : ℕ) : ℝ) := by
    have : N ≤ N + 1 := Nat.le_succ N
    rw [Nat.cast_sub (hNN₀.trans this)]
    push_cast
    linarith
  have hN_eps : (N₀ : ℝ) ≤ ε * (N : ℝ) := by
    have hceil : (N₀ : ℝ) / ε ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hN))
    rwa [div_le_iff₀ hε, mul_comm] at hceil
  rw [le_div_iff₀ hNpos]
  linarith [hsum_ge, hcast]

/-- Any left additive complement `W` of `Set.positiveSquares` is infinite. -/
theorem IsAdditiveComplement.infinite_of_positiveSquares_left {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) : W.Infinite := by
  intro hfin
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (isAdditiveComplement_iff_eventually_sumRepCount_pos.mp hW.symm)
  set K := W.ncard
  set M := K + N₀ + 2
  have hM_sq_sqrt : Nat.sqrt (M ^ 2) = M := by
    simpa only [sq] using Nat.sqrt_eq M
  have hsub : Finset.Icc (max N₀ 1) (M ^ 2) ⊆ Finset.Icc 1 (M ^ 2) :=
    Finset.Icc_subset_Icc_left (le_max_right N₀ 1)
  have hlower : M ^ 2 + 1 - max N₀ 1 ≤
      ∑ n ∈ Finset.Icc 1 (M ^ 2), sumRepCount positiveSquares W n := by
    calc M ^ 2 + 1 - max N₀ 1
        = ∑ _n ∈ Finset.Icc (max N₀ 1) (M ^ 2), 1 := by simp [Nat.card_Icc]
      _ ≤ ∑ n ∈ Finset.Icc (max N₀ 1) (M ^ 2), sumRepCount positiveSquares W n :=
          Finset.sum_le_sum fun n hn ↦ hN₀ n ((le_max_left N₀ 1).trans (Finset.mem_Icc.mp hn).1)
      _ ≤ ∑ n ∈ Finset.Icc 1 (M ^ 2), sumRepCount positiveSquares W n :=
          Finset.sum_le_sum_of_subset hsub
  have hupper : ∑ n ∈ Finset.Icc 1 (M ^ 2), sumRepCount positiveSquares W n ≤ M * K := by
    rw [sum_Icc_sumRepCount_positiveSquares_eq_sum_natCount, hM_sq_sqrt]
    calc ∑ m ∈ Finset.Icc 1 M, W.natCount (M ^ 2 - m ^ 2)
        ≤ ∑ _m ∈ Finset.Icc 1 M, K := Finset.sum_le_sum fun m _ ↦ by
          rw [W.natCount_def]
          exact Set.ncard_le_ncard Set.inter_subset_left hfin
      _ = M * K := by simp [Nat.card_Icc]
  have hmax_le : max N₀ 1 ≤ N₀ + 1 := by omega
  have hle_add : M ^ 2 + 1 ≤ M * K + max N₀ 1 := by omega
  have hM_def : M = K + N₀ + 2 := rfl
  nlinarith

/-- Any right additive complement `W` of `Set.positiveSquares` is infinite. -/
theorem IsAdditiveComplement.infinite_of_positiveSquares_right {W : Set ℕ}
    (hW : positiveSquares.IsAdditiveComplement W) : W.Infinite :=
  hW.symm.infinite_of_positiveSquares_left

end NthAndDensity

/-! ### 3. Cilleruelo–Habsieger–Balasubramanian–Ramana `4 / π` lower bound -/

section CillerueloBound

private lemma sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hnonneg : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hmul : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  nlinarith

private lemma sum_Icc_sumRepCount_positiveSquares_mul_eq (W : Set ℕ) [DecidablePred (· ∈ W)]
    (L : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 L, (sumRepCount positiveSquares W n : ℝ) * g n =
      ∑ w ∈ (Finset.Iic L).filter (· ∈ W),
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt (L - w)), g (w + m ^ 2) := by
  have h := sum_Icc_sumRepCount_positiveSquares_nsmul W L g
  simp only [nsmul_eq_mul] at h
  rw [h, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    have hmL : m ^ 2 ≤ L := by simpa only [sq] using Nat.le_sqrt.mp hp.1.2
    have hmLw : m ≤ Nat.sqrt (L - w) := Nat.le_sqrt.mpr (by
      have : m ^ 2 ≤ L - w := by omega
      simpa only [sq] using this)
    exact ⟨⟨by omega, hp.2.2⟩, hp.1.1, hmLw⟩
  · rintro ⟨m₁, w₁⟩ _ ⟨m₂, w₂⟩ _ heq
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨rfl, hm⟩
    exact Sigma.ext (eq_of_heq hm) HEq.rfl
  · rintro ⟨w, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc] at hq ⊢
    have hmLw : m ^ 2 ≤ L - w := by simpa only [sq] using Nat.le_sqrt.mp hq.2.2
    have hmL : m ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by
      have : m ^ 2 ≤ L := hmLw.trans (Nat.sub_le L w)
      simpa only [sq] using this)
    have hw_le : w ≤ L - m ^ 2 := le_tsub_of_add_le_left (by omega)
    exact ⟨⟨m, w⟩, ⟨⟨hq.2.1, hmL⟩, hw_le, hq.1.2⟩, rfl⟩
  · rintro ⟨m, w⟩ _
    simp only [add_comm]

private lemma hasDerivAt_arcsin_div_sqrt {M t : ℝ} (hM : 0 < M)
    (ht1 : -Real.sqrt M < t) (ht2 : t < Real.sqrt M) :
    HasDerivAt (fun x ↦ Real.arcsin (x / Real.sqrt M)) (1 / Real.sqrt (M - t ^ 2)) t := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hu1 : t / Real.sqrt M ≠ -1 := by
    intro heq
    rw [div_eq_iff hsM.ne'] at heq
    linarith
  have hu2 : t / Real.sqrt M ≠ 1 := by
    intro heq
    rw [div_eq_iff hsM.ne'] at heq
    linarith
  have hd_inner : HasDerivAt (fun x ↦ x / Real.sqrt M) (1 / Real.sqrt M) t := by
    simpa only [id_eq] using (hasDerivAt_id t).div_const (Real.sqrt M)
  have hd := (Real.hasDerivAt_arcsin hu1 hu2).comp t hd_inner
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have ht_sq : t ^ 2 < M := by nlinarith
  have h1_nonneg : 0 ≤ 1 - t ^ 2 / M := by
    rw [sub_nonneg, div_le_one hM]
    exact ht_sq.le
  have hprod : Real.sqrt (1 - (t / Real.sqrt M) ^ 2) * Real.sqrt M = Real.sqrt (M - t ^ 2) := by
    rw [div_pow, hsqM, ← Real.sqrt_mul h1_nonneg M]
    congr 1
    field_simp
  have hval : 1 / Real.sqrt (1 - (t / Real.sqrt M) ^ 2) * (1 / Real.sqrt M) =
      1 / Real.sqrt (M - t ^ 2) := by
    rw [div_mul_div_comm, one_mul, hprod]
  rwa [hval] at hd

private lemma inv_sqrt_sub_sq_le_arcsin_sub {M : ℝ} {m : ℕ} (hM : 0 < M) (hm : 1 ≤ m)
    (hmM : (m : ℝ) + 1 < Real.sqrt M) :
    1 / Real.sqrt (M - (m : ℝ) ^ 2) ≤
      Real.arcsin (((m : ℝ) + 1) / Real.sqrt M) - Real.arcsin ((m : ℝ) / Real.sqrt M) := by
  let F : ℝ → ℝ := fun x ↦ Real.arcsin (x / Real.sqrt M)
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hderiv : ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt F (1 / Real.sqrt (M - x ^ 2)) x := by
    intro x hx
    exact hasDerivAt_arcsin_div_sqrt hM (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hmM)
  have hcont : ContinuousOn F (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hcm, hc1⟩, hslope⟩ := exists_hasDerivAt_eq_slope (f := F)
    (f' := fun x ↦ 1 / Real.sqrt (M - x ^ 2)) (by linarith) hcont
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  rw [add_sub_cancel_left, div_one] at hslope
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have hc_sq : c ^ 2 < M := by nlinarith
  have hm_lt_c : (m : ℝ) ^ 2 < c ^ 2 := by nlinarith
  have hsub_pos : 0 < Real.sqrt (M - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt (M - c ^ 2) ≤ Real.sqrt (M - (m : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact (one_div_le_one_div_of_le hsub_pos hsqrt_le).trans_eq hslope

private lemma sum_Ico_sub_nat {f : ℕ → ℝ} {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∑ m ∈ Finset.Ico 1 m₀, (f (m + 1) - f m) = f m₀ - f 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm₀
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico 1 (1 + (k + 1)) = insert (1 + k) (Finset.Ico 1 (1 + k)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : 1 + k ∉ Finset.Ico 1 (1 + k) := by simp
    rw [hsplit, Finset.sum_insert hnot, ih (Nat.le_add_right 1 k)]
    ring_nf

private lemma sum_Icc_inv_sqrt_sub_sq_le {M B : ℝ} (hB : 0 < B) {m₀ : ℕ}
    (hm₀ : (m₀ : ℝ) ^ 2 ≤ M - B) :
    ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (M - (m : ℝ) ^ 2) ≤
      Real.pi / 2 + 1 / Real.sqrt B := by
  rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀_pos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    have hpi := Real.pi_pos
    positivity
  · have hM : 0 < M := by nlinarith
    have hm₀_lt : (m₀ : ℝ) < Real.sqrt M := by
      have hpos : 0 ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
      calc (m₀ : ℝ) = Real.sqrt ((m₀ : ℝ) ^ 2) := (Real.sqrt_sq hpos).symm
        _ < Real.sqrt M := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hpart : Finset.Icc 1 m₀ = insert m₀ (Finset.Ico 1 m₀) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot : m₀ ∉ Finset.Ico 1 m₀ := by simp
    rw [hpart, Finset.sum_insert hnot]
    have hlast : 1 / Real.sqrt (M - (m₀ : ℝ) ^ 2) ≤ 1 / Real.sqrt B :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hB) (Real.sqrt_le_sqrt (by linarith))
    let F : ℕ → ℝ := fun k ↦ Real.arcsin ((k : ℝ) / Real.sqrt M)
    have hIco : ∑ m ∈ Finset.Ico 1 m₀, 1 / Real.sqrt (M - (m : ℝ) ^ 2) ≤ Real.pi / 2 := by
      calc ∑ m ∈ Finset.Ico 1 m₀, 1 / Real.sqrt (M - (m : ℝ) ^ 2)
          ≤ ∑ m ∈ Finset.Ico 1 m₀, (F (m + 1) - F m) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_Ico] at hm
            have hm1 : (m : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hm.2
            simpa only [F, Nat.cast_add, Nat.cast_one] using
              inv_sqrt_sub_sq_le_arcsin_sub hM hm.1 (hm1.trans_lt hm₀_lt)
        _ = F m₀ - F 1 := sum_Ico_sub_nat hm₀_pos
        _ ≤ Real.pi / 2 - 0 := sub_le_sub (Real.arcsin_le_pi_div_two _)
            (Real.arcsin_nonneg.mpr (by positivity))
        _ = Real.pi / 2 := sub_zero _
    linarith

private lemma hasDerivAt_neg_two_sqrt_sub {N x : ℝ} (hx : x < N) :
    HasDerivAt (fun t ↦ -2 * Real.sqrt (N - t)) (1 / Real.sqrt (N - x)) x := by
  have hNx : 0 < N - x := sub_pos.mpr hx
  have hd_inner : HasDerivAt (fun t ↦ N - t) (0 - 1) x :=
    (hasDerivAt_const x N).fun_sub (hasDerivAt_id x)
  have hd := (hd_inner.sqrt hNx.ne').const_mul (-2)
  have hs : Real.sqrt (N - x) ≠ 0 := (Real.sqrt_pos.mpr hNx).ne'
  have hval : -2 * ((0 - 1) / (2 * Real.sqrt (N - x))) = 1 / Real.sqrt (N - x) := by
    field_simp
    ring
  rwa [hval] at hd

private lemma sqrt_step_le_inv_sqrt {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    (-2 * Real.sqrt ((N : ℝ) - (n : ℝ))) -
        (-2 * Real.sqrt ((N : ℝ) - ((n - 1 : ℕ) : ℝ))) ≤
      1 / Real.sqrt ((N : ℝ) - (n : ℝ)) := by
  let G : ℝ → ℝ := fun t ↦ -2 * Real.sqrt ((N : ℝ) - t)
  have hn_lt : (n : ℝ) < (N : ℝ) := by exact_mod_cast hnN
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hderiv : ∀ x ∈ Set.Icc ((n : ℝ) - 1) (n : ℝ),
      HasDerivAt G (1 / Real.sqrt ((N : ℝ) - x)) x :=
    fun x hx ↦ hasDerivAt_neg_two_sqrt_sub (lt_of_le_of_lt hx.2 hn_lt)
  have hcont : ContinuousOn G (Set.Icc ((n : ℝ) - 1) (n : ℝ)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨_, hcn⟩, hslope⟩ := exists_hasDerivAt_eq_slope (f := G)
    (f' := fun x ↦ 1 / Real.sqrt ((N : ℝ) - x)) (by linarith) hcont
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hlen : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
  rw [hlen, div_one] at hslope
  have hsub_pos : 0 < Real.sqrt ((N : ℝ) - (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt ((N : ℝ) - (n : ℝ)) ≤ Real.sqrt ((N : ℝ) - c) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [hcast]
  exact hslope.symm.trans_le (one_div_le_one_div_of_le hsub_pos hsqrt_le)

private lemma sum_Icc_inv_sqrt_sub_ge {N K L : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) (hLN : L < N) :
    2 * Real.sqrt ((N : ℝ) - ((K - 1 : ℕ) : ℝ)) - 2 * Real.sqrt ((N : ℝ) - (L : ℝ)) ≤
      ∑ n ∈ Finset.Icc K L, 1 / Real.sqrt ((N : ℝ) - (n : ℝ)) := by
  let G : ℕ → ℝ := fun k ↦ -2 * Real.sqrt ((N : ℝ) - (k : ℝ))
  have htel : ∑ n ∈ Finset.Icc K L, (G n - G (n - 1)) = G L - G (K - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKL
    clear hLN
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : Finset.Icc K (K + (d + 1)) = insert (K + d + 1) (Finset.Icc K (K + d)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : K + d + 1 ∉ Finset.Icc K (K + d) := by simp
      rw [hsplit, Finset.sum_insert hnot, ih (Nat.le_add_right K d)]
      simp only [Nat.add_sub_cancel]
      ring_nf
  have hle : ∑ n ∈ Finset.Icc K L, (G n - G (n - 1)) ≤
      ∑ n ∈ Finset.Icc K L, 1 / Real.sqrt ((N : ℝ) - (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    exact sqrt_step_le_inv_sqrt (hK.trans hn.1) (lt_of_le_of_lt hn.2 hLN)
  rw [htel] at hle
  dsimp only [G] at hle
  linarith

/-- **Cilleruelo–Habsieger–Balasubramanian–Ramana lower bound (discrete form).**
If `W ⊆ ℕ` is an additive complement of `Set.positiveSquares`, then for every `ε > 0`,
`(4 / π - ε) * √N ≤ W.natCount N` holds for all sufficiently large `N : ℕ`. -/
theorem eventually_natCount_ge_of_isAdditiveComplement_positiveSquares {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (4 / Real.pi - ε) * Real.sqrt (N : ℝ) ≤ (W.natCount N : ℝ) := by
  classical
  by_cases hc_nonpos : 4 / Real.pi - ε ≤ 0
  · exact Filter.Eventually.of_forall fun N ↦
      (mul_nonpos_of_nonpos_of_nonneg hc_nonpos (Real.sqrt_nonneg _)).trans (Nat.cast_nonneg _)
  · push Not at hc_nonpos
    set c := 4 / Real.pi - ε
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    set α := ε * (Real.pi / 2)
    have hα_pos : 0 < α := by positivity
    have hc_pi : c * (Real.pi / 2) = 2 - α := by
      dsimp only [c, α]
      field_simp
      ring
    set r := min (1 / 2 : ℝ) (α / 4)
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hr_α : 2 * r ≤ α / 2 := by
      have : r ≤ α / 4 := min_le_right _ _
      linarith
    set η := r ^ 2
    have hη_pos : 0 < η := sq_pos_of_pos hr_pos
    have hη_le : η ≤ 1 / 4 := by nlinarith
    have hsqrt_η : Real.sqrt η = r := Real.sqrt_sq hr_pos.le
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (isAdditiveComplement_iff_eventually_sumRepCount_pos.mp hW.symm)
    set K := max N₀ 1
    have hK1 : 1 ≤ K := le_max_right N₀ 1
    set B₀ := (2 * Real.sqrt (K : ℝ) + 2 + c / r) / (α / 2)
    rw [Filter.eventually_atTop]
    refine ⟨max (2 * (K + 1)) (⌈B₀ ^ 2⌉₊ + 1), fun N hN ↦ ?_⟩
    have hNK2 : 2 * (K + 1) ≤ N := (le_max_left _ _).trans hN
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    set L := ⌊(1 - η) * (N : ℝ)⌋₊
    have hKL : K ≤ L := by
      refine Nat.le_floor ?_
      have hNK_cast : (2 * (K + 1) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNK2
      nlinarith
    have hL_le : (L : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by nlinarith)
    have hLN : L < N := by
      have : (L : ℝ) < (N : ℝ) := by nlinarith
      exact_mod_cast this
    let g : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((N : ℝ) - (n : ℝ))
    have hLHS : 2 * Real.sqrt ((N : ℝ) - ((K - 1 : ℕ) : ℝ)) - 2 * Real.sqrt ((N : ℝ) - (L : ℝ)) ≤
        ∑ n ∈ Finset.Icc K L, g n := sum_Icc_inv_sqrt_sub_ge hK1 hKL hLN
    have hmid : ∑ n ∈ Finset.Icc K L, g n ≤
        ∑ n ∈ Finset.Icc 1 L, (sumRepCount positiveSquares W n : ℝ) * g n := by
      calc ∑ n ∈ Finset.Icc K L, g n
          ≤ ∑ n ∈ Finset.Icc K L, (sumRepCount positiveSquares W n : ℝ) * g n := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hrep : (1 : ℝ) ≤ (sumRepCount positiveSquares W n : ℝ) := by
              exact_mod_cast hN₀ n ((le_max_left N₀ 1).trans (Finset.mem_Icc.mp hn).1)
            have hgn : 0 ≤ g n := one_div_nonneg.mpr (Real.sqrt_nonneg _)
            nlinarith
        _ ≤ ∑ n ∈ Finset.Icc 1 L, (sumRepCount positiveSquares W n : ℝ) * g n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hK1) fun _ _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    set D := Real.pi / 2 + 1 / Real.sqrt (η * (N : ℝ))
    have hD_pos : 0 < D := by positivity
    have hRHS : ∑ n ∈ Finset.Icc 1 L, (sumRepCount positiveSquares W n : ℝ) * g n ≤
        (W.natCount N : ℝ) * D := by
      rw [sum_Icc_sumRepCount_positiveSquares_mul_eq]
      calc ∑ w ∈ (Finset.Iic L).filter (· ∈ W),
            ∑ m ∈ Finset.Icc 1 (Nat.sqrt (L - w)), g (w + m ^ 2)
          ≤ ∑ _w ∈ (Finset.Iic L).filter (· ∈ W), D := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hwL : w ≤ L := Finset.mem_Iic.mp (Finset.mem_filter.mp hw).1
            set m₀ := Nat.sqrt (L - w)
            have hm₀_sq : m₀ * m₀ ≤ L - w := Nat.sqrt_le (L - w)
            have hm₀_real : (m₀ : ℝ) ^ 2 ≤ ((N : ℝ) - (w : ℝ)) - η * (N : ℝ) := by
              have h1 : (m₀ : ℝ) ^ 2 ≤ ((L - w : ℕ) : ℝ) := by
                simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hm₀_sq
              rw [Nat.cast_sub hwL] at h1
              linarith
            have heq : ∑ m ∈ Finset.Icc 1 m₀, g (w + m ^ 2) =
                ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (((N : ℝ) - (w : ℝ)) - (m : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              dsimp only [g]
              congr 2
              push_cast
              ring
            rw [heq]
            exact sum_Icc_inv_sqrt_sub_sq_le (by positivity) hm₀_real
        _ = (W.natCount L : ℝ) * D := by simp [W.natCount_eq_card_filter]
        _ ≤ (W.natCount N : ℝ) * D := by
            gcongr
            exact_mod_cast W.natCount_mono hLN.le
    have hsqrt_NK : Real.sqrt (N : ℝ) ≤
        Real.sqrt ((N : ℝ) - ((K - 1 : ℕ) : ℝ)) + Real.sqrt (K : ℝ) := by
      have hKN : (K - 1 : ℕ) ≤ N := by omega
      have hN_split : (N : ℝ) = ((N : ℝ) - ((K - 1 : ℕ) : ℝ)) + ((K - 1 : ℕ) : ℝ) := by ring
      calc Real.sqrt (N : ℝ)
          ≤ Real.sqrt ((N : ℝ) - ((K - 1 : ℕ) : ℝ)) + Real.sqrt ((K - 1 : ℕ) : ℝ) := by
            nth_rw 1 [hN_split]
            exact sqrt_add_le _ _ (sub_nonneg.mpr (by exact_mod_cast hKN)) (Nat.cast_nonneg _)
        _ ≤ Real.sqrt ((N : ℝ) - ((K - 1 : ℕ) : ℝ)) + Real.sqrt (K : ℝ) := by
            gcongr
            exact_mod_cast Nat.sub_le K 1
    have hsqrt_NL : Real.sqrt ((N : ℝ) - (L : ℝ)) ≤ r * Real.sqrt (N : ℝ) + 1 := by
      have hfloor_gt : (1 - η) * (N : ℝ) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
      have hNL_le : (N : ℝ) - (L : ℝ) ≤ η * (N : ℝ) + 1 := by linarith
      calc Real.sqrt ((N : ℝ) - (L : ℝ))
          ≤ Real.sqrt (η * (N : ℝ) + 1) := Real.sqrt_le_sqrt hNL_le
        _ ≤ Real.sqrt (η * (N : ℝ)) + Real.sqrt 1 := sqrt_add_le _ _ (by positivity) zero_le_one
        _ = r * Real.sqrt (N : ℝ) + 1 := by
            rw [Real.sqrt_mul hη_pos.le, hsqrt_η, Real.sqrt_one]
    have hB₀_le : B₀ ≤ Real.sqrt (N : ℝ) := by
      by_cases hB₀ : B₀ ≤ 0
      · exact hB₀.trans hsN_pos.le
      · push Not at hB₀
        have hsq_le : B₀ ^ 2 ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by
            exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hN))
        calc B₀ = Real.sqrt (B₀ ^ 2) := (Real.sqrt_sq hB₀.le).symm
          _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq_le
    have hα_sqrtN : 2 * Real.sqrt (K : ℝ) + 2 + c / r ≤ (α / 2) * Real.sqrt (N : ℝ) := by
      have := (div_le_iff₀ (half_pos hα_pos)).mp hB₀_le
      linarith
    have hprod_target : c * Real.sqrt (N : ℝ) * D = (2 - α) * Real.sqrt (N : ℝ) + c / r := by
      dsimp only [D]
      rw [Real.sqrt_mul hη_pos.le, hsqrt_η, mul_add]
      have h1 : c * Real.sqrt (N : ℝ) * (Real.pi / 2) = (2 - α) * Real.sqrt (N : ℝ) := by
        calc c * Real.sqrt (N : ℝ) * (Real.pi / 2)
            = c * (Real.pi / 2) * Real.sqrt (N : ℝ) := by ring
          _ = (2 - α) * Real.sqrt (N : ℝ) := by rw [hc_pi]
      have h2 : c * Real.sqrt (N : ℝ) * (1 / (r * Real.sqrt (N : ℝ))) = c / r := by
        have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := hsN_pos.ne'
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp
      rw [h1, h2]
    have hmul_le : c * Real.sqrt (N : ℝ) * D ≤ (W.natCount N : ℝ) * D := by
      nlinarith [hLHS, hmid, hRHS, hsqrt_NK, hsqrt_NL, hα_sqrtN, hr_α, hsN_pos, hprod_target]
    exact le_of_mul_le_mul_right hmul_le hD_pos

/-- **Cilleruelo–Habsieger–Balasubramanian–Ramana lower bound (real-threshold form).**
If `W ⊆ ℕ` is an additive complement of `Set.positiveSquares`, then for every `ε > 0`,
`(4 / π - ε) * √x ≤ W.realCount x` holds for all sufficiently large `x : ℝ`. -/
theorem eventually_realCount_ge_of_isAdditiveComplement_positiveSquares {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, (4 / Real.pi - ε) * Real.sqrt x ≤ (W.realCount x : ℝ) := by
  by_cases hc_nonpos : 4 / Real.pi - ε ≤ 0
  · exact Filter.Eventually.of_forall fun x ↦
      (mul_nonpos_of_nonpos_of_nonneg hc_nonpos (Real.sqrt_nonneg _)).trans (Nat.cast_nonneg _)
  · push Not at hc_nonpos
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (eventually_natCount_ge_of_isAdditiveComplement_positiveSquares hW (half_pos hε))
    set X₀ := ((4 / Real.pi) / (ε / 2)) ^ 2
    rw [Filter.eventually_atTop]
    refine ⟨max (max (N₁ : ℝ) 1) X₀, fun x hx ↦ ?_⟩
    have hxN₁ : (N₁ : ℝ) ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    have hx1 : 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hx0 : 0 ≤ x := by linarith
    have hxX₀ : X₀ ≤ x := (le_max_right _ _).trans hx
    rw [W.realCount_eq_natCount_floor hx0]
    have hfl_ge : N₁ ≤ ⌊x⌋₊ := Nat.le_floor hxN₁
    have hnat := hN₁ ⌊x⌋₊ hfl_ge
    have hsqrt_x : Real.sqrt x ≤ Real.sqrt (⌊x⌋₊ : ℝ) + 1 := by
      calc Real.sqrt x
          ≤ Real.sqrt ((⌊x⌋₊ : ℝ) + 1) := Real.sqrt_le_sqrt (Nat.lt_floor_add_one x).le
        _ ≤ Real.sqrt (⌊x⌋₊ : ℝ) + Real.sqrt 1 := sqrt_add_le _ _ (Nat.cast_nonneg _) zero_le_one
        _ = Real.sqrt (⌊x⌋₊ : ℝ) + 1 := by rw [Real.sqrt_one]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hratio_pos : 0 < (4 / Real.pi) / (ε / 2) := by positivity
    have hsqrt_ge : (4 / Real.pi) / (ε / 2) ≤ Real.sqrt x := by
      calc (4 / Real.pi) / (ε / 2)
          = Real.sqrt X₀ := (Real.sqrt_sq hratio_pos.le).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hxX₀
    have heps_mul : 4 / Real.pi ≤ (ε / 2) * Real.sqrt x := by
      have := (div_le_iff₀ (half_pos hε)).mp hsqrt_ge
      linarith
    have hc_half_pos : 0 < 4 / Real.pi - ε / 2 := by linarith
    nlinarith

/-- **Cilleruelo–Habsieger lower-density theorem.**
For any additive complement `W ⊆ ℕ` of `Set.positiveSquares`, the `EReal` limit inferior of
`W.natCount N / √N` as `N → ∞` is at least `4 / π`. -/
theorem cilleruelo_liminf_natCount_div_sqrt_ge {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ((4 / Real.pi : ℝ) : EReal) ≤ Filter.liminf
      (fun N : ℕ ↦ (((W.natCount N : ℝ) / Real.sqrt (N : ℝ) : ℝ) : EReal)) Filter.atTop := by
  refine ereal_le_liminf_of_eventually_ge fun ε hε ↦ ?_
  filter_upwards [eventually_natCount_ge_of_isAdditiveComplement_positiveSquares hW hε,
    Filter.Ici_mem_atTop 1] with N hW_ge hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by have : 1 ≤ N := hN1; omega)
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  rwa [le_div_iff₀ hsN]

end CillerueloBound

/-! ### 4. Concrete sparse `O(√N)` dyadic square-complement witness -/

section DyadicWitness

/-- Explicit dyadic sparse subset `W = [0, 8] ∪ ⋃_j [4 ^ j, 4 ^ j + 6 * 2 ^ j]` forming an
additive complement of `Set.positiveSquares` of growth order `O(√N)`. -/
def dyadicSquareComplement : Set ℕ :=
  Set.Icc 0 8 ∪ ⋃ j : ℕ, Set.Icc (4 ^ j) (4 ^ j + 6 * 2 ^ j)

/-- Definitional unfolding of `Set.dyadicSquareComplement`. -/
theorem dyadicSquareComplement_def :
    dyadicSquareComplement = Set.Icc 0 8 ∪ ⋃ j : ℕ, Set.Icc (4 ^ j) (4 ^ j + 6 * 2 ^ j) := rfl

@[simp, grind =]
theorem mem_dyadicSquareComplement {w : ℕ} :
    w ∈ dyadicSquareComplement ↔ w ≤ 8 ∨ ∃ j : ℕ, 4 ^ j ≤ w ∧ w ≤ 4 ^ j + 6 * 2 ^ j := by
  simp [dyadicSquareComplement_def]

/-- `Set.dyadicSquareComplement` is an additive complement of `Set.positiveSquares`. -/
theorem isAdditiveComplement_dyadicSquareComplement :
    dyadicSquareComplement.IsAdditiveComplement positiveSquares := by
  rw [isAdditiveComplement_iff]
  refine ⟨2, fun n hn ↦ ?_⟩
  set j := Nat.log 4 (n - 1)
  have h4j_le : 4 ^ j ≤ n - 1 := Nat.pow_log_le_self 4 (by omega)
  have hlt_4j1 : n - 1 < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
  set B := 2 ^ j
  have hB2 : B ^ 2 = 4 ^ j := by
    dsimp only [B]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hn_ge : B ^ 2 + 1 ≤ n := by omega
  have hn_le : n ≤ 4 * B ^ 2 := by
    have : 4 ^ (j + 1) = 4 * 4 ^ j := pow_succ' 4 j
    omega
  set m := Nat.sqrt (n - B ^ 2)
  have hm1 : 1 ≤ m := by
    rw [Nat.one_le_iff_ne_zero]
    intro hm0
    have := Nat.lt_succ_sqrt (n - B ^ 2)
    change n - B ^ 2 < (m + 1) * (m + 1) at this
    rw [hm0] at this
    omega
  have hm_mul : m * m ≤ n - B ^ 2 := Nat.sqrt_le (n - B ^ 2)
  have hlt_mul : n - B ^ 2 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n - B ^ 2)
  have hm_le_3B : m ≤ 3 * B := by
    have : n - B ^ 2 ≤ 3 * B ^ 2 := by omega
    nlinarith
  have hm_sq_le : m ^ 2 ≤ n - B ^ 2 := by nlinarith
  have hw_low : 4 ^ j ≤ n - m ^ 2 := by omega
  have hw_high : n - m ^ 2 ≤ 4 ^ j + 6 * 2 ^ j := by
    have h2m : n - B ^ 2 ≤ m ^ 2 + 2 * m := by nlinarith
    have h6B : 2 * m ≤ 6 * 2 ^ j := by
      dsimp only [B] at hm_le_3B
      omega
    omega
  refine ⟨n - m ^ 2, mem_dyadicSquareComplement.mpr (Or.inr ⟨j, hw_low, hw_high⟩),
    m ^ 2, pow_two_mem_positiveSquares hm1, by omega⟩

/-- `Set.dyadicSquareComplement` is infinite. -/
theorem infinite_dyadicSquareComplement : dyadicSquareComplement.Infinite :=
  isAdditiveComplement_dyadicSquareComplement.infinite_of_positiveSquares_left

private lemma dyadic_block_card_sum_le (J : ℕ) :
    9 + ∑ j ∈ Finset.range (J + 1), (6 * 2 ^ j + 1) ≤ 16 * 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hpow : 2 ^ (J + 1) = 2 * 2 ^ J := pow_succ' 2 J
    have hpos : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by decide)
    omega

/-- Explicit `O(√N)` sparsity bound `(dyadicSquareComplement.natCount N : ℝ) ≤ 25 * √N` for every
`N ≥ 1`. -/
theorem natCount_dyadicSquareComplement_le {N : ℕ} (hN : 1 ≤ N) :
    (dyadicSquareComplement.natCount N : ℝ) ≤ 25 * Real.sqrt (N : ℝ) := by
  classical
  set J := Nat.log 4 N
  have hsub : (Finset.Iic N).filter (· ∈ dyadicSquareComplement) ⊆
      Finset.Icc 0 8 ∪ (Finset.range (J + 1)).biUnion
        (fun j ↦ Finset.Icc (4 ^ j) (4 ^ j + 6 * 2 ^ j)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_Iic, mem_dyadicSquareComplement,
      Finset.mem_union, Finset.mem_Icc, zero_le, true_and, Finset.mem_biUnion,
      Finset.mem_range] at hw ⊢
    rcases hw.2 with hw8 | ⟨j, hj1, hj2⟩
    · exact Or.inl hw8
    · refine Or.inr ⟨j, Nat.lt_succ_of_le ?_, hj1, hj2⟩
      exact Nat.le_log_of_pow_le (by decide) (hj1.trans hw.1)
  have hcard_le : dyadicSquareComplement.natCount N ≤ 16 * 2 ^ J := by
    rw [dyadicSquareComplement.natCount_eq_card_filter]
    calc ((Finset.Iic N).filter (· ∈ dyadicSquareComplement)).card
        ≤ (Finset.Icc 0 8 ∪ (Finset.range (J + 1)).biUnion
            (fun j ↦ Finset.Icc (4 ^ j) (4 ^ j + 6 * 2 ^ j))).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 0 8).card +
            ((Finset.range (J + 1)).biUnion
              (fun j ↦ Finset.Icc (4 ^ j) (4 ^ j + 6 * 2 ^ j))).card := Finset.card_union_le _ _
      _ ≤ 9 + ∑ j ∈ Finset.range (J + 1), (Finset.Icc (4 ^ j) (4 ^ j + 6 * 2 ^ j)).card := by
            have h9 : (Finset.Icc (0 : ℕ) 8).card = 9 := by simp
            rw [h9]
            exact Nat.add_le_add_left Finset.card_biUnion_le 9
      _ = 9 + ∑ j ∈ Finset.range (J + 1), (6 * 2 ^ j + 1) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Nat.card_Icc]
            omega
      _ ≤ 16 * 2 ^ J := dyadic_block_card_sum_le J
  have h4J_le : 4 ^ J ≤ N := Nat.pow_log_le_self 4 (by omega)
  have h2J_sq : (2 ^ J) ^ 2 ≤ N := by
    have heq : (2 ^ J) ^ 2 = 4 ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    omega
  have h2J_sqrt : ((2 ^ J : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast h2J_sq
  have hcast_le : (dyadicSquareComplement.natCount N : ℝ) ≤ 16 * ((2 ^ J : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hsN_nonneg : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  linarith

end DyadicWitness

end Set
