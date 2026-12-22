module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Slice

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Nonnegative Partial Sums and the Manickam–Miklós–Singhi Conjecture

This module develops the extremal theory of nonnegative `k`-element subset sums of zero-sum real
vectors, the canonical open Manickam–Miklós–Singhi Conjecture, unconditional boundary and
divisibility theorems, and the Bier–Manickam cubic threshold counterexample construction under
standard Lean axioms:

1. **Nonnegative `k`-sum set family**: `Finset.nonnegSumPowersetCard k x` collecting all `k`-element
   subsets `S` of a finite ground type `α` with `0 ≤ ∑ i ∈ S, x i`, together with membership,
   uniformity, binomial upper bound, positive-scaling invariance (`nonnegSumPowersetCard_smul_pos`),
   zero-vector evaluation (`nonnegSumPowersetCard_zero`, `card_nonnegSumPowersetCard_zero`), and
   bijection invariance (`card_nonnegSumPowersetCard_comp_equiv`).
2. **Canonical Manickam–Miklós–Singhi Conjecture**: `Finset.ManickamMiklosSinghiAt n k` and
   `Finset.ManickamMiklosSinghiConjecture` (`4 * k ≤ n`) as `Prop` predicates, paired with `_def` /
   `@[simp, grind =] _iff` lemmas and arbitrary-`Fintype` equivalences and eliminators
   (`manickamMiklosSinghiAt_iff_fintype`, `ManickamMiklosSinghiAt.le_card_of_fintype`,
   `ManickamMiklosSinghiConjecture.le_card_of_fintype`).
3. **Unconditional boundary cases and extremal star sharpness**: proofs of
   `ManickamMiklosSinghiAt n 1`, `ManickamMiklosSinghiAt n n`, and `ManickamMiklosSinghiAt n k` for
   `n < k`, alongside the star weight vector `Finset.mmsStarVec n i₀` attaining exact cardinality
   `(n - 1).choose (k - 1)` whenever `1 ≤ k < n` (`card_nonnegSumPowersetCard_mmsStarVec`).
4. **Bier–Manickam divisibility theorem (1987)**: symmetric-group double-counting proof of
   `ManickamMiklosSinghiAt n k` whenever `1 ≤ n`, `1 ≤ k`, and `k ∣ n`
   (`manickamMiklosSinghiAt_of_dvd`), including the `n = 4 * k` boundary case
   (`manickamMiklosSinghiAt_four_mul`).
5. **Bier–Manickam cubic threshold and counterexamples**: the cubic polynomial
   `Finset.bierManickamPoly t = (t - 1) ^ 3 - t ^ 2`, its unique root
   `Finset.bierManickamAlpha ∈ Set.Ioo 3.1478 3.148` on `(3, ∞)`, the three-negative-entry vector
   `Finset.bierManickamVec n` having `(n - 3).choose k` nonnegative `k`-sums when `3 * k < n`, the
   exact polynomial criterion for `(n - 3).choose k < (n - 1).choose (k - 1)`
   (`choose_sub_three_lt_choose_pred_iff`), the concrete refutation
   `not_manickamMiklosSinghiAt_ten_three`, and asymptotic counterexamples for every rational ratio
   `c ∈ (3, bierManickamAlpha)` (`exists_not_manickamMiklosSinghiAt_of_rat_mem_Ioo`).

## Main declarations

* `Finset.nonnegSumPowersetCard`, `Finset.nonnegSumPowersetCard_def`,
  `Finset.mem_nonnegSumPowersetCard`, `Finset.nonnegSumPowersetCard_subset_powersetCard`,
  `Finset.sized_nonnegSumPowersetCard`, `Finset.card_nonnegSumPowersetCard_le_choose`,
  `Finset.nonnegSumPowersetCard_smul_pos`, `Finset.nonnegSumPowersetCard_zero`,
  `Finset.card_nonnegSumPowersetCard_zero`, `Finset.card_nonnegSumPowersetCard_comp_equiv`.
* `Finset.ManickamMiklosSinghiAt`, `Finset.manickamMiklosSinghiAt_def`,
  `Finset.manickamMiklosSinghiAt_iff`, `Finset.ManickamMiklosSinghiAt.le_card_of_fintype`,
  `Finset.manickamMiklosSinghiAt_iff_fintype`, `Finset.ManickamMiklosSinghiConjecture`,
  `Finset.manickamMiklosSinghiConjecture_def`, `Finset.manickamMiklosSinghiConjecture_iff`,
  `Finset.ManickamMiklosSinghiConjecture.le_card_of_fintype`.
* `Finset.manickamMiklosSinghiAt_one_right`, `Finset.manickamMiklosSinghiAt_self`,
  `Finset.manickamMiklosSinghiAt_of_lt`, `Finset.mmsStarVec`, `Finset.mmsStarVec_def`,
  `Finset.mmsStarVec_apply`, `Finset.sum_mmsStarVec_eq_zero`,
  `Finset.mem_nonnegSumPowersetCard_mmsStarVec`, `Finset.card_nonnegSumPowersetCard_mmsStarVec`.
* `Finset.manickamMiklosSinghiAt_of_dvd`, `Finset.manickamMiklosSinghiAt_four_mul`.
* `Finset.bierManickamPoly`, `Finset.bierManickamPoly_def`, `Finset.bierManickamPoly_apply`,
  `Finset.strictMonoOn_bierManickamPoly`, `Finset.bierManickamPoly_three_lt_zero`,
  `Finset.zero_lt_bierManickamPoly_of_ge`, `Finset.existsUnique_bierManickamAlpha`,
  `Finset.bierManickamAlpha`, `Finset.bierManickamAlpha_gt_three`,
  `Finset.bierManickamAlpha_spec`, `Finset.bierManickamPoly_bierManickamAlpha`,
  `Finset.bierManickamAlpha_eq_of_root`, `Finset.bierManickamAlpha_mem_Ioo`,
  `Finset.bierManickamPoly_lt_zero_iff`, `Finset.sub_one_cube_lt_sq_iff_lt_bierManickamAlpha`.
* `Finset.bierManickamVec`, `Finset.bierManickamVec_def`, `Finset.bierManickamVec_apply`,
  `Finset.sum_bierManickamVec_eq_zero`, `Finset.mem_nonnegSumPowersetCard_bierManickamVec`,
  `Finset.card_nonnegSumPowersetCard_bierManickamVec`,
  `Finset.choose_sub_three_lt_choose_pred_iff`, `Finset.not_manickamMiklosSinghiAt_ten_three`,
  `Finset.exists_not_manickamMiklosSinghiAt_of_rat_mem_Ioo`.

## Source correspondence

* `Finset.nonnegSumPowersetCard`,
  `Finset.nonnegSumPowersetCard_def`, `Finset.mem_nonnegSumPowersetCard`,
  `Finset.nonnegSumPowersetCard_subset_powersetCard`, `Finset.sized_nonnegSumPowersetCard`,
  `Finset.card_nonnegSumPowersetCard_le_choose`, `Finset.nonnegSumPowersetCard_smul_pos`,
  `Finset.nonnegSumPowersetCard_zero`, `Finset.card_nonnegSumPowersetCard_zero`,
  `Finset.card_nonnegSumPowersetCard_comp_equiv`.
* `Finset.ManickamMiklosSinghiAt`, `Finset.manickamMiklosSinghiAt_def`,
  `Finset.manickamMiklosSinghiAt_iff`, `Finset.ManickamMiklosSinghiAt.le_card_of_fintype`,
  `Finset.manickamMiklosSinghiAt_iff_fintype`, `Finset.ManickamMiklosSinghiConjecture`,
  `Finset.manickamMiklosSinghiConjecture_def`, `Finset.manickamMiklosSinghiConjecture_iff`,
  `Finset.ManickamMiklosSinghiConjecture.le_card_of_fintype`.
* `Finset.manickamMiklosSinghiAt_one_right`,
  `Finset.manickamMiklosSinghiAt_self`, `Finset.manickamMiklosSinghiAt_of_lt`,
  `Finset.mmsStarVec`, `Finset.mmsStarVec_def`, `Finset.mmsStarVec_apply`,
  `Finset.sum_mmsStarVec_eq_zero`, `Finset.mem_nonnegSumPowersetCard_mmsStarVec`,
  `Finset.card_nonnegSumPowersetCard_mmsStarVec`.
* `Finset.manickamMiklosSinghiAt_of_dvd`,
  `Finset.manickamMiklosSinghiAt_four_mul`.
* `Finset.bierManickamPoly`, `Finset.bierManickamPoly_def`,
  `Finset.bierManickamPoly_apply`, `Finset.strictMonoOn_bierManickamPoly`,
  `Finset.bierManickamPoly_three_lt_zero`, `Finset.zero_lt_bierManickamPoly_of_ge`,
  `Finset.existsUnique_bierManickamAlpha`, `Finset.bierManickamAlpha`,
  `Finset.bierManickamAlpha_gt_three`, `Finset.bierManickamAlpha_spec`,
  `Finset.bierManickamPoly_bierManickamAlpha`, `Finset.bierManickamAlpha_eq_of_root`,
  `Finset.bierManickamAlpha_mem_Ioo`, `Finset.bierManickamPoly_lt_zero_iff`,
  `Finset.sub_one_cube_lt_sq_iff_lt_bierManickamAlpha`, `Finset.bierManickamVec`,
  `Finset.bierManickamVec_def`, `Finset.bierManickamVec_apply`,
  `Finset.sum_bierManickamVec_eq_zero`, `Finset.mem_nonnegSumPowersetCard_bierManickamVec`,
  `Finset.card_nonnegSumPowersetCard_bierManickamVec`,
  `Finset.choose_sub_three_lt_choose_pred_iff`, `Finset.not_manickamMiklosSinghiAt_ten_three`,
  `Finset.exists_not_manickamMiklosSinghiAt_of_rat_mem_Ioo`.

## References

* Aleksa Milojevic, Benny Sudakov, *On the Probability a Weighted Bernoulli Sum Exceeds Its
  Mean*, arXiv:2606.30287 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace Finset

/-! ### Nonnegative `k`-sum set family -/

section NonnegSumPowersetCard

/-- The `k`-uniform family of finite subsets `S : Finset α` of cardinality `k` whose partial sum
`∑ i ∈ S, x i` is nonnegative. -/
noncomputable def nonnegSumPowersetCard {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) :
    Finset (Finset α) :=
  ((Finset.univ : Finset α).powersetCard k).filter (fun S ↦ 0 ≤ ∑ i ∈ S, x i)

/-- Definitional unfolding of `Finset.nonnegSumPowersetCard`. -/
theorem nonnegSumPowersetCard_def {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) :
    nonnegSumPowersetCard k x =
      ((Finset.univ : Finset α).powersetCard k).filter (fun S ↦ 0 ≤ ∑ i ∈ S, x i) := rfl

/-- Membership characterization for `Finset.nonnegSumPowersetCard`. -/
@[simp, grind =]
theorem mem_nonnegSumPowersetCard {α : Type*} [Fintype α] {k : ℕ} {x : α → ℝ} {S : Finset α} :
    S ∈ nonnegSumPowersetCard k x ↔ #S = k ∧ 0 ≤ ∑ i ∈ S, x i := by
  simp [nonnegSumPowersetCard_def]

/-- Every member of `nonnegSumPowersetCard k x` belongs to `Finset.univ.powersetCard k`. -/
theorem nonnegSumPowersetCard_subset_powersetCard {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) :
    nonnegSumPowersetCard k x ⊆ (Finset.univ : Finset α).powersetCard k :=
  filter_subset _ _

/-- The family `nonnegSumPowersetCard k x` is `k`-uniform. -/
theorem sized_nonnegSumPowersetCard {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) :
    (nonnegSumPowersetCard k x : Set (Finset α)).Sized k :=
  fun _S hS ↦ (mem_nonnegSumPowersetCard.mp hS).1

/-- Trivial binomial upper bound `#(nonnegSumPowersetCard k x) ≤ (Fintype.card α).choose k`. -/
theorem card_nonnegSumPowersetCard_le_choose {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) :
    #(nonnegSumPowersetCard k x) ≤ (Fintype.card α).choose k :=
  (card_filter_le _ _).trans (by simp [card_powersetCard])

/-- Scaling `x` by a strictly positive real constant `0 < c` preserves `nonnegSumPowersetCard`. -/
theorem nonnegSumPowersetCard_smul_pos {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) {c : ℝ}
    (hc : 0 < c) :
    nonnegSumPowersetCard k (c • x) = nonnegSumPowersetCard k x := by
  ext S
  simp only [mem_nonnegSumPowersetCard, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  rw [mul_nonneg_iff_of_pos_left hc]

/-- For the zero weight vector `0 : α → ℝ`, every `k`-subset has nonnegative sum `0`. -/
@[simp, grind =]
theorem nonnegSumPowersetCard_zero {α : Type*} [Fintype α] (k : ℕ) :
    nonnegSumPowersetCard k (0 : α → ℝ) = (Finset.univ : Finset α).powersetCard k := by
  ext S
  simp

/-- Cardinality of `nonnegSumPowersetCard k 0` equals `(Fintype.card α).choose k`. -/
theorem card_nonnegSumPowersetCard_zero {α : Type*} [Fintype α] (k : ℕ) :
    #(nonnegSumPowersetCard k (0 : α → ℝ)) = (Fintype.card α).choose k := by
  simp [card_powersetCard]

/-- Reindexing a weight vector along an equivalence `e : β ≃ α` preserves the number of nonnegative
`k`-sums. -/
theorem card_nonnegSumPowersetCard_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (k : ℕ) (x : α → ℝ) :
    #(nonnegSumPowersetCard k (x ∘ e)) = #(nonnegSumPowersetCard k x) := by
  refine card_bij (fun S _ ↦ S.map e.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [mem_nonnegSumPowersetCard] at hS ⊢
    rw [card_map, sum_map]
    exact hS
  · intro S₁ _ S₂ _ hEq
    exact map_injective e.toEmbedding hEq
  · intro T hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_nonnegSumPowersetCard] at hT ⊢
      rw [card_map, sum_map]
      simpa [Function.comp_apply] using hT
    · simp [map_map]

end NonnegSumPowersetCard

/-! ### Canonical Manickam–Miklós–Singhi Conjecture -/

section Conjecture

/-- The pointwise **Manickam–Miklós–Singhi property** at `(n, k)`: for every zero-sum vector
`x : Fin n → ℝ`, at least `(n - 1).choose (k - 1)` subsets of `Fin n` of size `k` have nonnegative
sum. -/
def ManickamMiklosSinghiAt (n k : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, ∑ i, x i = 0 → (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x)

/-- Definitional unfolding of `Finset.ManickamMiklosSinghiAt`. -/
theorem manickamMiklosSinghiAt_def (n k : ℕ) :
    ManickamMiklosSinghiAt n k =
      (∀ x : Fin n → ℝ, ∑ i, x i = 0 →
        (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x)) := rfl

/-- Characterization of `Finset.ManickamMiklosSinghiAt`. -/
@[simp, grind =]
theorem manickamMiklosSinghiAt_iff {n k : ℕ} :
    ManickamMiklosSinghiAt n k ↔
      ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
        (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x) := Iff.rfl

/-- Universe-polymorphic transfer of `ManickamMiklosSinghiAt n k` to any finite type `α` of
cardinality `n`. -/
theorem ManickamMiklosSinghiAt.le_card_of_fintype {α : Type*} [Fintype α] {n k : ℕ}
    (h : ManickamMiklosSinghiAt n k) (hn : Fintype.card α = n) {x : α → ℝ}
    (hx : ∑ i, x i = 0) :
    (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x) := by
  let e : Fin n ≃ α := (Fintype.equivFinOfCardEq hn).symm
  have hsum : ∑ i : Fin n, (x ∘ e) i = 0 := by
    simpa [Function.comp_apply, hx] using e.sum_comp x
  rw [← card_nonnegSumPowersetCard_comp_equiv e k x]
  exact h (x ∘ e) hsum

/-- Equivalence between `ManickamMiklosSinghiAt n k` on `Fin n` and the nonnegative `k`-sum lower
bound across all finite types `α : Type` of cardinality `n`. -/
theorem manickamMiklosSinghiAt_iff_fintype {n k : ℕ} :
    ManickamMiklosSinghiAt n k ↔
      ∀ (α : Type) [Fintype α], Fintype.card α = n →
        ∀ x : α → ℝ, ∑ i, x i = 0 →
          (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x) :=
  ⟨fun h _ _ hn _ hx ↦ h.le_card_of_fintype hn hx,
    fun h x hx ↦ h (Fin n) (Fintype.card_fin n) x hx⟩

/-- The **Manickam–Miklós–Singhi Conjecture** (Manickam–Miklós 1988; Manickam–Singhi 1988): for all
positive integers `n, k` satisfying `4 * k ≤ n`, every zero-sum vector `x : Fin n → ℝ` admits at
least `(n - 1).choose (k - 1)` subsets of size `k` with nonnegative partial sum. -/
def ManickamMiklosSinghiConjecture : Prop :=
  ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k → 4 * k ≤ n → ManickamMiklosSinghiAt n k

/-- Definitional unfolding of `Finset.ManickamMiklosSinghiConjecture`. -/
theorem manickamMiklosSinghiConjecture_def :
    ManickamMiklosSinghiConjecture =
      (∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k → 4 * k ≤ n → ManickamMiklosSinghiAt n k) := rfl

/-- Characterization of `Finset.ManickamMiklosSinghiConjecture`. -/
@[simp, grind =]
theorem manickamMiklosSinghiConjecture_iff :
    ManickamMiklosSinghiConjecture ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k → 4 * k ≤ n → ManickamMiklosSinghiAt n k := Iff.rfl

/-- Conditional application of `ManickamMiklosSinghiConjecture` on any finite type `α` with
`1 ≤ k` and `4 * k ≤ Fintype.card α`. -/
theorem ManickamMiklosSinghiConjecture.le_card_of_fintype {α : Type*} [Fintype α] {k : ℕ}
    (hconj : ManickamMiklosSinghiConjecture) (hk : 1 ≤ k) (h4k : 4 * k ≤ Fintype.card α)
    {x : α → ℝ} (hx : ∑ i, x i = 0) :
    (Fintype.card α - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x) :=
  (hconj (by omega) hk h4k).le_card_of_fintype rfl hx

end Conjecture

/-! ### Unconditional boundary cases and extremal star attainment -/

section BoundaryAndStar

/-- **Base case `k = 1`**: for `1 ≤ n`, every zero-sum vector on `Fin n` has at least one
nonnegative coordinate, giving `1 = (n - 1).choose 0 ≤ #(nonnegSumPowersetCard 1 x)`. -/
theorem manickamMiklosSinghiAt_one_right {n : ℕ} (hn : 1 ≤ n) : ManickamMiklosSinghiAt n 1 := by
  intro x hx
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have hex : ∃ i : Fin n, 0 ≤ x i := by
    by_contra! hlt
    have hneg : ∑ i ∈ (Finset.univ : Finset (Fin n)), x i < 0 :=
      sum_neg (fun i _ ↦ hlt i) hne
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hmem : ({i₀} : Finset (Fin n)) ∈ nonnegSumPowersetCard 1 x := by
    simp [hi₀]
  simpa using one_le_card.mpr ⟨{i₀}, hmem⟩

/-- **Boundary case `k = n`**: for `1 ≤ n`, the full ground set `Finset.univ` has sum `0 ≥ 0`,
giving `1 = (n - 1).choose (n - 1) ≤ #(nonnegSumPowersetCard n x)`. -/
theorem manickamMiklosSinghiAt_self {n : ℕ} (hn : 1 ≤ n) : ManickamMiklosSinghiAt n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro x hx
  have hmem : (Finset.univ : Finset (Fin (m + 1))) ∈ nonnegSumPowersetCard (m + 1) x := by
    simp [hx]
  simpa using one_le_card.mpr ⟨Finset.univ, hmem⟩

/-- **Degenerate case `n < k`**: when `1 ≤ n < k`, `(n - 1).choose (k - 1) = 0`, so
`ManickamMiklosSinghiAt n k` holds trivially. -/
theorem manickamMiklosSinghiAt_of_lt {n k : ℕ} (hn : 1 ≤ n) (hlt : n < k) :
    ManickamMiklosSinghiAt n k := by
  intro x _
  rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < k - 1)]
  exact Nat.zero_le _

/-- The **extremal star vector** on `Fin n` centered at `i₀`: assigns `(n : ℝ) - 1` to `i₀` and `-1`
to every other coordinate. -/
def mmsStarVec (n : ℕ) (i₀ : Fin n) : Fin n → ℝ :=
  fun i ↦ if i = i₀ then (n : ℝ) - 1 else -1

/-- Definitional unfolding of `Finset.mmsStarVec`. -/
theorem mmsStarVec_def (n : ℕ) (i₀ : Fin n) :
    mmsStarVec n i₀ = fun i ↦ if i = i₀ then (n : ℝ) - 1 else -1 := rfl

/-- Coordinate evaluation of `Finset.mmsStarVec`. -/
@[simp, grind =]
theorem mmsStarVec_apply (n : ℕ) (i₀ i : Fin n) :
    mmsStarVec n i₀ i = if i = i₀ then (n : ℝ) - 1 else -1 := rfl

/-- The extremal star vector `mmsStarVec n i₀` has total coordinate sum `0`. -/
theorem sum_mmsStarVec_eq_zero {n : ℕ} (i₀ : Fin n) :
    ∑ i, mmsStarVec n i₀ i = 0 := by
  have hn : 1 ≤ n := Nat.one_le_of_lt i₀.isLt
  rw [← add_sum_erase _ _ (mem_univ i₀)]
  have herase : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i₀, mmsStarVec n i₀ i =
      -((n : ℝ) - 1) := by
    have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase i₀, mmsStarVec n i₀ i = -1 :=
      fun i hi ↦ by simp [(mem_erase.mp hi).1]
    rw [sum_congr rfl hcongr, sum_const, card_erase_of_mem (mem_univ i₀), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
    push_cast
    ring
  rw [herase]
  simp

/-- For `1 ≤ k < n`, a subset `S : Finset (Fin n)` belongs to
`nonnegSumPowersetCard k (mmsStarVec n i₀)` if and only if `S ∈ Finset.univ.powersetCard k` and
`i₀ ∈ S`. -/
theorem mem_nonnegSumPowersetCard_mmsStarVec {n k : ℕ} (i₀ : Fin n) (hk : 1 ≤ k) (hlt : k < n)
    {S : Finset (Fin n)} :
    S ∈ nonnegSumPowersetCard k (mmsStarVec n i₀) ↔
      S ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧ i₀ ∈ S := by
  rw [mem_nonnegSumPowersetCard, mem_powersetCard_univ]
  refine ⟨fun ⟨hcard, hsum⟩ ↦ ⟨hcard, ?_⟩, fun ⟨hcard, hi₀⟩ ↦ ⟨hcard, ?_⟩⟩
  · by_contra hni₀
    have hcongr : ∀ i ∈ S, mmsStarVec n i₀ i = -1 := fun i hi ↦ by
      have hne : i ≠ i₀ := fun hEq ↦ hni₀ (hEq ▸ hi)
      simp [hne]
    rw [sum_congr rfl hcongr, sum_const, hcard, nsmul_eq_mul] at hsum
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
  · rw [← add_sum_erase _ _ hi₀]
    have hcongr : ∀ i ∈ S.erase i₀, mmsStarVec n i₀ i = -1 :=
      fun i hi ↦ by simp [(mem_erase.mp hi).1]
    rw [sum_congr rfl hcongr, sum_const, card_erase_of_mem hi₀, hcard, nsmul_eq_mul,
      Nat.cast_sub hk]
    push_cast
    simp only [mmsStarVec_apply, ↓reduceIte]
    have hlt_real : (k : ℝ) < n := Nat.cast_lt.mpr hlt
    linarith

/-- **Extremal Star Sharpness**: for `1 ≤ k < n`, `mmsStarVec n i₀` has exactly
`(n - 1).choose (k - 1)` subsets of size `k` with nonnegative partial sum. -/
theorem card_nonnegSumPowersetCard_mmsStarVec {n k : ℕ} (i₀ : Fin n) (hk : 1 ≤ k) (hlt : k < n) :
    #(nonnegSumPowersetCard k (mmsStarVec n i₀)) = (n - 1).choose (k - 1) := by
  have hn : 1 ≤ n := by omega
  have hbij : #(nonnegSumPowersetCard k (mmsStarVec n i₀)) =
      #(((Finset.univ : Finset (Fin n)).erase i₀).powersetCard (k - 1)) := by
    refine card_bij (fun S _ ↦ S.erase i₀) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS_pow, hi₀⟩ := (mem_nonnegSumPowersetCard_mmsStarVec i₀ hk hlt).mp hS
      have hScard : #S = k := mem_powersetCard_univ.mp hS_pow
      rw [mem_powersetCard]
      refine ⟨erase_subset_erase i₀ (subset_univ S), ?_⟩
      rw [card_erase_of_mem hi₀, hScard]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hi₁ := ((mem_nonnegSumPowersetCard_mmsStarVec i₀ hk hlt).mp hS₁).2
      have hi₂ := ((mem_nonnegSumPowersetCard_mmsStarVec i₀ hk hlt).mp hS₂).2
      rw [← insert_erase hi₁, ← insert_erase hi₂, hEq]
    · intro T hT
      rw [mem_powersetCard] at hT
      have hni₀ : i₀ ∉ T := fun hm ↦ (mem_erase.mp (hT.1 hm)).1 rfl
      refine ⟨insert i₀ T, ?_, erase_insert hni₀⟩
      rw [mem_nonnegSumPowersetCard_mmsStarVec i₀ hk hlt, mem_powersetCard_univ]
      refine ⟨?_, mem_insert_self i₀ T⟩
      rw [card_insert_of_notMem hni₀, hT.2, Nat.sub_add_cancel hk]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]

end BoundaryAndStar

/-! ### Bier–Manickam divisibility theorem -/

section Divisibility

private lemma exists_perm_map_eq_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : #S₁ = #S₂) :
    ∃ τ : Equiv.Perm (Fin n), S₁.map τ.toEmbedding = S₂ := by
  have hcard_coe : Fintype.card ↥S₁ = Fintype.card ↥S₂ := by simp [hcard]
  have hcard_compl : Fintype.card {x : Fin n // x ∉ S₁} = Fintype.card {x : Fin n // x ∉ S₂} := by
    have hc₁ : Fintype.card {x : Fin n // x ∉ S₁} = #(S₁ᶜ) := by
      rw [← Fintype.card_coe (S₁ᶜ)]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_compl.symm)
    have hc₂ : Fintype.card {x : Fin n // x ∉ S₂} = #(S₂ᶜ) := by
      rw [← Fintype.card_coe (S₂ᶜ)]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_compl.symm)
    rw [hc₁, hc₂, card_compl, card_compl, hcard]
  let e₁ : {x : Fin n // x ∈ S₁} ≃ {x : Fin n // x ∈ S₂} := Fintype.equivOfCardEq hcard_coe
  let e₂ : {x : Fin n // x ∉ S₁} ≃ {x : Fin n // x ∉ S₂} := Fintype.equivOfCardEq hcard_compl
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨τ, ?_⟩
  ext y
  simp only [mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hτx : τ x = (e₁ ⟨x, hx⟩).val := by
      simp [τ, hx]
    rw [hτx]
    exact (e₁ ⟨x, hx⟩).property
  · intro hy
    let x := e₁.symm ⟨y, hy⟩
    refine ⟨x.val, x.property, ?_⟩
    have hτx : τ x.val = (e₁ ⟨x.val, x.property⟩).val := by
      simp [τ, x.property]
    simpa [x] using hτx

private lemma card_perm_filter_map_eq_mul_choose {n k : ℕ} {A S : Finset (Fin n)}
    (hA : #A = k) (hS : #S = k) :
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ A.map σ.toEmbedding = S)) * n.choose k = n.factorial := by
  let fiber : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun T ↦ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ A.map σ.toEmbedding = T)
  have hfiber_eq : ∀ T : Finset (Fin n), #T = k → #(fiber T) = #(fiber S) := by
    intro T hT
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq_of_card_eq (hT.trans hS.symm)
    refine card_bij (fun σ _ ↦ σ.trans τ) ?_ ?_ ?_
    · intro σ hσ
      simp only [fiber, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Equiv.trans_toEmbedding, ← map_map, hσ, hτ]
    · intro σ₁ _ σ₂ _ hEq
      exact Equiv.ext fun x ↦ τ.injective (Equiv.congr_fun hEq x)
    · intro ρ hρ
      simp only [fiber, mem_filter, mem_univ, true_and] at hρ
      refine ⟨ρ.trans τ.symm, ?_, Equiv.ext fun x ↦ by simp⟩
      simp only [fiber, mem_filter, mem_univ, true_and]
      rw [Equiv.trans_toEmbedding, ← map_map, hρ, ← hτ]
      simp [map_map]
  have hpart : #(Finset.univ : Finset (Equiv.Perm (Fin n))) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, #(fiber T) := by
    refine card_eq_sum_card_fiberwise fun σ _ ↦ ?_
    rw [mem_coe, mem_powersetCard_univ, card_map, hA]
  have hsum_const : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, #(fiber T) =
      n.choose k * #(fiber S) := by
    rw [sum_congr rfl fun T hT ↦ hfiber_eq T (mem_powersetCard_univ.mp hT), sum_const,
      card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have hperm_card : #(Finset.univ : Finset (Equiv.Perm (Fin n))) = n.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [mul_comm]
  exact hsum_const.symm.trans (hpart.symm.trans hperm_card)

/-- **Bier–Manickam Divisibility Theorem** (Bier–Manickam, 1987): whenever `1 ≤ n`, `1 ≤ k`, and
`k ∣ n`, every zero-sum vector `x : Fin n → ℝ` admits at least `(n - 1).choose (k - 1)` subsets of
cardinality `k` with nonnegative partial sum. -/
theorem manickamMiklosSinghiAt_of_dvd {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hdvd : k ∣ n) :
    ManickamMiklosSinghiAt n k := by
  obtain ⟨q, hn_eq⟩ := hdvd
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · omega
    · exact hq_pos
  intro x hx
  let e : Fin q × Fin k ≃ Fin n :=
    finProdFinEquiv.trans (finCongr (by rw [mul_comm, ← hn_eq]))
  let B : Fin q → Finset (Fin n) := fun j ↦
    (Finset.univ : Finset (Fin k)).map
      ⟨fun r ↦ e (j, r), fun r₁ r₂ h ↦ by simpa using e.injective h⟩
  have hB_card : ∀ j : Fin q, #(B j) = k := fun j ↦ by
    simp [B]
  let ℱ : Finset (Finset (Fin n)) := nonnegSumPowersetCard k x
  have hex_block : ∀ σ : Equiv.Perm (Fin n), ∃ j : Fin q, (B j).map σ.toEmbedding ∈ ℱ := by
    intro σ
    have htot : ∑ j : Fin q, ∑ i ∈ (B j).map σ.toEmbedding, x i = 0 := by
      have hblock : ∀ j : Fin q,
          ∑ i ∈ (B j).map σ.toEmbedding, x i = ∑ r : Fin k, x (σ (e (j, r))) := fun j ↦ by
        rw [sum_map, sum_map]
        rfl
      simp_rw [hblock]
      rw [← Fintype.sum_prod_type (f := fun p : Fin q × Fin k ↦ x (σ (e p)))]
      simpa [hx] using (e.trans σ).sum_comp x
    have hne_q : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, mem_univ _⟩
    have hex_nonneg : ∃ j : Fin q, 0 ≤ ∑ i ∈ (B j).map σ.toEmbedding, x i := by
      by_contra! hlt
      have hneg : ∑ j ∈ (Finset.univ : Finset (Fin q)),
          ∑ i ∈ (B j).map σ.toEmbedding, x i < 0 :=
        sum_neg (fun j _ ↦ hlt j) hne_q
      linarith
    obtain ⟨j, hj⟩ := hex_nonneg
    refine ⟨j, mem_nonnegSumPowersetCard.mpr ⟨?_, hj⟩⟩
    rw [card_map, hB_card j]
  let G : Fin q → Finset (Equiv.Perm (Fin n)) := fun j ↦
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ (B j).map σ.toEmbedding ∈ ℱ)
  have hcov : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆ Finset.univ.biUnion G := by
    intro σ _
    obtain ⟨j, hj⟩ := hex_block σ
    exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ σ, hj⟩⟩
  have hcard_le_sum : n.factorial ≤ ∑ j : Fin q, #(G j) := by
    have hperm_card : #(Finset.univ : Finset (Equiv.Perm (Fin n))) = n.factorial := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    calc n.factorial
        = #(Finset.univ : Finset (Equiv.Perm (Fin n))) := hperm_card.symm
      _ ≤ #(Finset.univ.biUnion G) := card_le_card hcov
      _ ≤ ∑ j : Fin q, #(G j) := card_biUnion_le
  have hGj_mul : ∀ j : Fin q, #(G j) * n.choose k = #ℱ * n.factorial := by
    intro j
    have hfib : #(G j) = ∑ S ∈ ℱ,
        #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ (B j).map σ.toEmbedding = S)) := by
      have hG_part := card_eq_sum_card_fiberwise
        (f := fun σ : Equiv.Perm (Fin n) ↦ (B j).map σ.toEmbedding)
        (s := G j) (t := ℱ) (fun σ hσ ↦ (mem_filter.mp hσ).2)
      rw [hG_part]
      refine sum_congr rfl fun S hS ↦ congrArg card ?_
      ext σ
      simp only [G, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hEq
      exact hEq ▸ hS
    rw [hfib, sum_mul]
    have hcongr : ∀ S ∈ ℱ,
        #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ (B j).map σ.toEmbedding = S)) * n.choose k = n.factorial :=
      fun S hS ↦ card_perm_filter_map_eq_mul_choose (hB_card j)
        (mem_nonnegSumPowersetCard.mp hS).1
    rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
  have hfact_mul : n.factorial * n.choose k ≤ (q * #ℱ) * n.factorial := by
    calc n.factorial * n.choose k
        ≤ (∑ j : Fin q, #(G j)) * n.choose k := Nat.mul_le_mul_right _ hcard_le_sum
      _ = ∑ j : Fin q, #(G j) * n.choose k := sum_mul _ _ _
      _ = ∑ _j : Fin q, #ℱ * n.factorial := sum_congr rfl fun j _ ↦ hGj_mul j
      _ = (q * #ℱ) * n.factorial := by simp [mul_assoc]
  have hchoose_le : n.choose k ≤ q * #ℱ :=
    Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using hfact_mul) (Nat.factorial_pos n)
  have habsorb : n * (n - 1).choose (k - 1) = k * n.choose k := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [mul_comm] using Nat.add_one_mul_choose_eq n' k'
  have hmul_n : n * (n - 1).choose (k - 1) ≤ n * #ℱ := by
    calc n * (n - 1).choose (k - 1)
        = k * n.choose k := habsorb
      _ ≤ k * (q * #ℱ) := Nat.mul_le_mul_left k hchoose_le
      _ = n * #ℱ := by rw [← mul_assoc, ← hn_eq]
  exact Nat.le_of_mul_le_mul_left hmul_n hn

/-- Unconditional validity of the `n = 4 * k` boundary case of the Manickam–Miklós–Singhi
Conjecture for every `1 ≤ k`. -/
theorem manickamMiklosSinghiAt_four_mul {k : ℕ} (hk : 1 ≤ k) :
    ManickamMiklosSinghiAt (4 * k) k :=
  manickamMiklosSinghiAt_of_dvd (by omega) hk (dvd_mul_left k 4)

end Divisibility

/-! ### Bier–Manickam cubic threshold and counterexample construction -/

section CubicThreshold

/-- The Bier–Manickam cubic polynomial `P(t) = (t - 1) ^ 3 - t ^ 2` governing the asymptotic
threshold between `(n - 3).choose k` and `(n - 1).choose (k - 1)` along `n = t * k`. -/
def bierManickamPoly (t : ℝ) : ℝ :=
  (t - 1) ^ 3 - t ^ 2

/-- Definitional unfolding of `Finset.bierManickamPoly`. -/
theorem bierManickamPoly_def (t : ℝ) :
    bierManickamPoly t = (t - 1) ^ 3 - t ^ 2 := rfl

/-- Evaluation of `Finset.bierManickamPoly`. -/
@[simp, grind =]
theorem bierManickamPoly_apply (t : ℝ) :
    bierManickamPoly t = (t - 1) ^ 3 - t ^ 2 := rfl

/-- `bierManickamPoly` is strictly increasing on `[3, ∞)`. -/
theorem strictMonoOn_bierManickamPoly : StrictMonoOn bierManickamPoly (Set.Ici 3) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have hdiff : bierManickamPoly b - bierManickamPoly a =
      (b - a) * ((a - 3) ^ 2 + (a - 3) * (b - 3) + (b - 3) ^ 2 +
        5 * (a - 3) + 5 * (b - 3) + 6) := by
    simp only [bierManickamPoly_apply]
    ring
  have hpos_factor : 0 < (a - 3) ^ 2 + (a - 3) * (b - 3) + (b - 3) ^ 2 +
      5 * (a - 3) + 5 * (b - 3) + 6 := by
    nlinarith
  have hpos : 0 < bierManickamPoly b - bierManickamPoly a := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hab) hpos_factor
  linarith

/-- At `t = 3`, `bierManickamPoly 3 = -1 < 0`. -/
theorem bierManickamPoly_three_lt_zero : bierManickamPoly 3 < 0 := by
  norm_num [bierManickamPoly_apply]

private lemma bierManickamPoly_lower_lt_zero : bierManickamPoly 3.1478 < 0 := by
  norm_num [bierManickamPoly_apply]

private lemma zero_lt_bierManickamPoly_upper : 0 < bierManickamPoly 3.148 := by
  norm_num [bierManickamPoly_apply]

/-- For every `t ≥ 3.148`, `0 < bierManickamPoly t`. -/
theorem zero_lt_bierManickamPoly_of_ge {t : ℝ} (ht : (3.148 : ℝ) ≤ t) :
    0 < bierManickamPoly t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact zero_lt_bierManickamPoly_upper
  · exact zero_lt_bierManickamPoly_upper.trans
      (strictMonoOn_bierManickamPoly (by norm_num : (3 : ℝ) ≤ 3.148) (by linarith : (3 : ℝ) ≤ t)
        hlt)

/-- There exists a unique real root `α > 3` of `(α - 1) ^ 3 = α ^ 2`. -/
theorem existsUnique_bierManickamAlpha : ∃! α : ℝ, 3 < α ∧ (α - 1) ^ 3 = α ^ 2 := by
  have hcont : ContinuousOn bierManickamPoly (Set.Icc (3 : ℝ) 3.148) := by
    unfold bierManickamPoly
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (bierManickamPoly 3) (bierManickamPoly 3.148) :=
    ⟨bierManickamPoly_three_lt_zero.le, zero_lt_bierManickamPoly_upper.le⟩
  obtain ⟨α, hα_mem, hα_zero⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 3.148) hcont
    h0_mem
  have hα_root : (α - 1) ^ 3 = α ^ 2 := sub_eq_zero.mp hα_zero
  have hα_gt : 3 < α := by
    refine lt_of_le_of_ne hα_mem.1 fun hEq ↦ ?_
    rw [← hEq] at hα_zero
    linarith [bierManickamPoly_three_lt_zero]
  refine ⟨α, ⟨hα_gt, hα_root⟩, fun β ⟨hβ_gt, hβ_root⟩ ↦ ?_⟩
  have hβ_zero : bierManickamPoly β = 0 := sub_eq_zero.mpr hβ_root
  exact strictMonoOn_bierManickamPoly.injOn hβ_gt.le hα_gt.le (hβ_zero.trans hα_zero.symm)

/-- The **Bier–Manickam cubic threshold** `α ≈ 3.1479`: the unique real root `α > 3` of
`(α - 1) ^ 3 = α ^ 2`. -/
noncomputable def bierManickamAlpha : ℝ :=
  existsUnique_bierManickamAlpha.choose

/-- `bierManickamAlpha` is strictly greater than `3`. -/
theorem bierManickamAlpha_gt_three : 3 < bierManickamAlpha :=
  existsUnique_bierManickamAlpha.choose_spec.1.1

/-- Defining cubic identity `(bierManickamAlpha - 1) ^ 3 = bierManickamAlpha ^ 2`. -/
theorem bierManickamAlpha_spec : (bierManickamAlpha - 1) ^ 3 = bierManickamAlpha ^ 2 :=
  existsUnique_bierManickamAlpha.choose_spec.1.2

/-- `bierManickamPoly` vanishes at `bierManickamAlpha`. -/
theorem bierManickamPoly_bierManickamAlpha : bierManickamPoly bierManickamAlpha = 0 :=
  sub_eq_zero.mpr bierManickamAlpha_spec

/-- Uniqueness characterization of `bierManickamAlpha` as the root of `(α - 1) ^ 3 = α ^ 2` in
`(3, ∞)`. -/
theorem bierManickamAlpha_eq_of_root {α : ℝ} (hgt : 3 < α) (hroot : (α - 1) ^ 3 = α ^ 2) :
    α = bierManickamAlpha :=
  existsUnique_bierManickamAlpha.choose_spec.2 α ⟨hgt, hroot⟩

/-- Tight numerical enclosure `bierManickamAlpha ∈ (3.1478, 3.148)`. -/
theorem bierManickamAlpha_mem_Ioo : bierManickamAlpha ∈ Set.Ioo (3.1478 : ℝ) 3.148 := by
  have hα_ge : (3 : ℝ) ≤ bierManickamAlpha := bierManickamAlpha_gt_three.le
  have h0 := bierManickamPoly_bierManickamAlpha
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq] at h0
      linarith [bierManickamPoly_lower_lt_zero]
    · have hmono := strictMonoOn_bierManickamPoly hα_ge (by norm_num : (3 : ℝ) ≤ 3.1478) hlt
      linarith [bierManickamPoly_lower_lt_zero]
  · by_contra hge
    push Not at hge
    have hpos := zero_lt_bierManickamPoly_of_ge hge
    linarith

/-- Sign characterization of `bierManickamPoly` on `[3, ∞)`: for `3 ≤ t`,
`bierManickamPoly t < 0 ↔ t < bierManickamAlpha`. -/
theorem bierManickamPoly_lt_zero_iff {t : ℝ} (ht : 3 ≤ t) :
    bierManickamPoly t < 0 ↔ t < bierManickamAlpha := by
  rw [← bierManickamPoly_bierManickamAlpha]
  exact strictMonoOn_bierManickamPoly.lt_iff_lt ht bierManickamAlpha_gt_three.le

/-- Cubic inequality characterization on `[3, ∞)`: for `3 ≤ t`,
`(t - 1) ^ 3 < t ^ 2 ↔ t < bierManickamAlpha`. -/
theorem sub_one_cube_lt_sq_iff_lt_bierManickamAlpha {t : ℝ} (ht : 3 ≤ t) :
    (t - 1) ^ 3 < t ^ 2 ↔ t < bierManickamAlpha := by
  rw [← sub_neg, ← bierManickamPoly_apply, bierManickamPoly_lt_zero_iff ht]

end CubicThreshold

/-! ### Bier–Manickam counterexample vector and asymptotic refutation -/

section Counterexample

/-- The **Bier–Manickam counterexample vector** on `Fin n`: sets the first three coordinates equal
to `-1` and the remaining `n - 3` coordinates equal to `3 / (n - 3)`. -/
noncomputable def bierManickamVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) < 3 then -1 else 3 / ((n : ℝ) - 3)

/-- Definitional unfolding of `Finset.bierManickamVec`. -/
theorem bierManickamVec_def (n : ℕ) :
    bierManickamVec n = fun i : Fin n ↦ if (i : ℕ) < 3 then -1 else 3 / ((n : ℝ) - 3) := rfl

/-- Coordinate evaluation of `Finset.bierManickamVec`. -/
@[simp, grind =]
theorem bierManickamVec_apply (n : ℕ) (i : Fin n) :
    bierManickamVec n i = if (i : ℕ) < 3 then -1 else 3 / ((n : ℝ) - 3) := rfl

private lemma card_filter_val_lt_three {n : ℕ} (hn : 3 ≤ n) :
    #((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < 3)) = 3 := by
  let emb : Fin 3 ↪ Fin n :=
    ⟨fun r ↦ ⟨r.val, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hEq : (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < 3) =
      (Finset.univ : Finset (Fin 3)).map emb := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [hEq, card_map, card_univ, Fintype.card_fin]

private lemma card_filter_three_le_val {n : ℕ} (hn : 3 ≤ n) :
    #((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ¬ (i : ℕ) < 3)) = n - 3 := by
  have hEq : (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ¬ (i : ℕ) < 3) =
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ (i : ℕ) < 3))ᶜ := by
    ext i
    simp
  rw [hEq, card_compl, card_filter_val_lt_three hn, Fintype.card_fin]

/-- For `4 ≤ n`, the Bier–Manickam vector `bierManickamVec n` has coordinate sum `0`. -/
theorem sum_bierManickamVec_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    ∑ i, bierManickamVec n i = 0 := by
  have hn3 : 3 ≤ n := by omega
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (3 : ℝ) < n := Nat.cast_lt.mpr (by omega : 3 < n)
    linarith
  simp only [bierManickamVec_apply]
  rw [sum_ite, sum_const, sum_const, card_filter_val_lt_three hn3, card_filter_three_le_val hn3,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hn3]
  push_cast
  rw [mul_div_cancel₀ 3 hsub_pos.ne']
  norm_num

/-- For `4 ≤ n`, `1 ≤ k`, and `3 * k < n`, a subset `S : Finset (Fin n)` belongs to
`nonnegSumPowersetCard k (bierManickamVec n)` if and only if `#S = k` and every `i ∈ S` satisfies
`3 ≤ (i : ℕ)`. -/
theorem mem_nonnegSumPowersetCard_bierManickamVec {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (h3k : 3 * k < n) {S : Finset (Fin n)} :
    S ∈ nonnegSumPowersetCard k (bierManickamVec n) ↔ #S = k ∧ ∀ i ∈ S, 3 ≤ (i : ℕ) := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (3 : ℝ) < n := Nat.cast_lt.mpr (by omega : 3 < n)
    linarith
  have hpos_val : 0 ≤ 3 / ((n : ℝ) - 3) := div_nonneg (by norm_num) hsub_pos.le
  rw [mem_nonnegSumPowersetCard]
  refine ⟨fun ⟨hcard, hsum⟩ ↦ ⟨hcard, ?_⟩, fun ⟨hcard, hall⟩ ↦ ⟨hcard, ?_⟩⟩
  · intro i₀ hi₀
    by_contra hlt
    push Not at hlt
    have hupper : ∀ j ∈ S.erase i₀, bierManickamVec n j ≤ 3 / ((n : ℝ) - 3) := by
      intro j _
      rw [bierManickamVec_apply]
      split_ifs
      · linarith
      · exact le_rfl
    have hsum_le : ∑ j ∈ S, bierManickamVec n j ≤
        -1 + ((k : ℝ) - 1) * (3 / ((n : ℝ) - 3)) := by
      rw [← add_sum_erase _ _ hi₀]
      have hi₀_val : bierManickamVec n i₀ = -1 := by simp [hlt]
      have herase_le : ∑ j ∈ S.erase i₀, bierManickamVec n j ≤
          ((k : ℝ) - 1) * (3 / ((n : ℝ) - 3)) := by
        calc ∑ j ∈ S.erase i₀, bierManickamVec n j
            ≤ ∑ _j ∈ S.erase i₀, (3 / ((n : ℝ) - 3)) := sum_le_sum hupper
          _ = ((k : ℝ) - 1) * (3 / ((n : ℝ) - 3)) := by
              rw [sum_const, card_erase_of_mem hi₀, hcard, nsmul_eq_mul, Nat.cast_sub hk]
              push_cast
              rfl
      linarith
    have hprod_neg : (-1 + ((k : ℝ) - 1) * (3 / ((n : ℝ) - 3))) * ((n : ℝ) - 3) < 0 := by
      have hcalc : (-1 + ((k : ℝ) - 1) * (3 / ((n : ℝ) - 3))) * ((n : ℝ) - 3) =
          3 * (k : ℝ) - (n : ℝ) := by
        calc (-1 + ((k : ℝ) - 1) * (3 / ((n : ℝ) - 3))) * ((n : ℝ) - 3)
            = -((n : ℝ) - 3) + ((k : ℝ) - 1) * ((3 / ((n : ℝ) - 3)) * ((n : ℝ) - 3)) := by ring
          _ = -((n : ℝ) - 3) + ((k : ℝ) - 1) * 3 := by rw [div_mul_cancel₀ 3 hsub_pos.ne']
          _ = 3 * (k : ℝ) - (n : ℝ) := by ring
      have h3k_real : 3 * (k : ℝ) < (n : ℝ) := by exact_mod_cast h3k
      linarith
    have hneg : -1 + ((k : ℝ) - 1) * (3 / ((n : ℝ) - 3)) < 0 := by
      by_contra hnonneg
      push Not at hnonneg
      linarith [mul_nonneg hnonneg hsub_pos.le]
    linarith
  · refine sum_nonneg fun i hi ↦ ?_
    have hni : ¬ (i : ℕ) < 3 := not_lt.mpr (hall i hi)
    simpa [hni] using hpos_val

/-- For `4 ≤ n`, `1 ≤ k`, and `3 * k < n`, `bierManickamVec n` has exactly `(n - 3).choose k`
subsets of size `k` with nonnegative partial sum. -/
theorem card_nonnegSumPowersetCard_bierManickamVec {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (h3k : 3 * k < n) :
    #(nonnegSumPowersetCard k (bierManickamVec n)) = (n - 3).choose k := by
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ¬ (i : ℕ) < 3)
  have hEq : nonnegSumPowersetCard k (bierManickamVec n) = U.powersetCard k := by
    ext S
    rw [mem_nonnegSumPowersetCard_bierManickamVec hn hk h3k, mem_powersetCard, subset_iff]
    refine ⟨fun ⟨hcard, hall⟩ ↦ ⟨fun i hi ↦ ?_, hcard⟩, fun ⟨hsub, hcard⟩ ↦ ⟨hcard, fun i hi ↦ ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ i, not_lt.mpr (hall i hi)⟩
    · exact not_lt.mp (mem_filter.mp (hsub hi)).2
  rw [hEq, card_powersetCard, card_filter_three_le_val (by omega)]

/-- **Exact Binomial-Polynomial Inequality**: for `1 ≤ k` and `k + 3 ≤ n`,
`(n - 3).choose k < (n - 1).choose (k - 1)` holds if and only if
`(n - k) * (n - k - 1) * (n - k - 2) < k * (n - 1) * (n - 2)`. -/
theorem choose_sub_three_lt_choose_pred_iff {n k : ℕ} (hk : 1 ≤ k) (hn : k + 3 ≤ n) :
    (n - 3).choose k < (n - 1).choose (k - 1) ↔
      (n - k) * (n - k - 1) * (n - k - 2) < k * (n - 1) * (n - 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show j + 1 + 3 + m - (j + 1) - 1 = m + 2 by omega,
    show j + 1 + 3 + m - (j + 1) - 2 = m + 1 by omega,
    show j + 1 + 3 + m - (j + 1) = m + 3 by omega,
    show j + 1 + 3 + m - 3 = j + m + 1 by omega,
    show j + 1 + 3 + m - 1 = j + m + 3 by omega,
    show j + 1 - 1 = j by omega,
    show j + 1 + 3 + m - 2 = j + m + 2 by omega]
  have hid : (j + m + 1).choose (j + 1) * ((j + 1) * (j + m + 3) * (j + m + 2)) =
      (j + m + 3).choose j * ((m + 3) * (m + 2) * (m + 1)) := by
    have hfac_pos : 0 < j.factorial * m.factorial :=
      Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos m)
    refine Nat.mul_right_cancel hfac_pos ?_
    have hL : (j + m + 1).choose (j + 1) * ((j + 1) * (j + m + 3) * (j + m + 2)) *
        (j.factorial * m.factorial) = (j + m + 3).factorial := by
      have hc1 : (j + m + 1).choose (j + 1) * (j + 1).factorial * m.factorial =
          (j + m + 1).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ j + m + 1)
        have hm : j + m + 1 - (j + 1) = m := by omega
        rwa [hm] at h
      calc (j + m + 1).choose (j + 1) * ((j + 1) * (j + m + 3) * (j + m + 2)) *
              (j.factorial * m.factorial)
          = (j + m + 3) * ((j + m + 2) *
              ((j + m + 1).choose (j + 1) * ((j + 1) * j.factorial) * m.factorial)) := by ring
        _ = (j + m + 3).factorial := by
              rw [← Nat.factorial_succ j, hc1, ← Nat.factorial_succ (j + m + 1),
                ← Nat.factorial_succ (j + m + 2)]
    have hR : (j + m + 3).choose j * ((m + 3) * (m + 2) * (m + 1)) *
        (j.factorial * m.factorial) = (j + m + 3).factorial := by
      have hc2 : (j + m + 3).choose j * j.factorial * (m + 3).factorial =
          (j + m + 3).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ j + m + 3)
        have hm : j + m + 3 - j = m + 3 := by omega
        rwa [hm] at h
      calc (j + m + 3).choose j * ((m + 3) * (m + 2) * (m + 1)) * (j.factorial * m.factorial)
          = (j + m + 3).choose j * j.factorial *
              ((m + 3) * ((m + 2) * ((m + 1) * m.factorial))) := by ring
        _ = (j + m + 3).choose j * j.factorial * (m + 3).factorial := by
              rw [← Nat.factorial_succ m, ← Nat.factorial_succ (m + 1),
                ← Nat.factorial_succ (m + 2)]
        _ = (j + m + 3).factorial := hc2
    exact hL.trans hR.symm
  have hD_pos : 0 < (j + 1) * (j + m + 3) * (j + m + 2) := by positivity
  have hB_pos : 0 < (j + m + 3).choose j := Nat.choose_pos (by omega)
  rw [← Nat.mul_lt_mul_right hD_pos, hid, Nat.mul_lt_mul_left hB_pos]

/-- **Concrete Small Counterexample**: `ManickamMiklosSinghiAt 10 3` is false, since
`bierManickamVec 10` has `(10 - 3).choose 3 = 35 < 36 = (10 - 1).choose 2` subsets of size `3` with
nonnegative sum. -/
theorem not_manickamMiklosSinghiAt_ten_three : ¬ ManickamMiklosSinghiAt 10 3 := by
  intro h
  have hle := h (bierManickamVec 10) (sum_bierManickamVec_eq_zero (by omega))
  rw [card_nonnegSumPowersetCard_bierManickamVec (by omega) (by omega) (by omega)] at hle
  revert hle
  decide

/-- **Bier–Manickam Asymptotic Refutation**: for every rational ratio `c : ℚ` satisfying
`3 < (c : ℝ) < bierManickamAlpha` and every lower bound `N₀ : ℕ`, there exist integers `n, k : ℕ`
with `N₀ ≤ n`, `N₀ ≤ k`, `1 ≤ k`, `(n : ℝ) / (k : ℝ) = (c : ℝ)`, and
`¬ ManickamMiklosSinghiAt n k`. -/
theorem exists_not_manickamMiklosSinghiAt_of_rat_mem_Ioo {c : ℚ} (hc_gt : 3 < (c : ℝ))
    (hc_lt : (c : ℝ) < bierManickamAlpha) (N₀ : ℕ) :
    ∃ n k : ℕ, N₀ ≤ n ∧ N₀ ≤ k ∧ 1 ≤ k ∧ (n : ℝ) / (k : ℝ) = (c : ℝ) ∧
      ¬ ManickamMiklosSinghiAt n k := by
  have hc_pos_real : (0 : ℝ) < (c : ℝ) := by linarith
  have hc_pos : 0 < c := Rat.cast_pos.mp hc_pos_real
  let p : ℕ := c.num.natAbs
  let q : ℕ := c.den
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr c.den_nz
  have hQ_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hc_num : (c.num : ℝ) = (p : ℝ) := by
    have hnum_nonneg : 0 ≤ c.num := le_of_lt (Rat.num_pos.mpr hc_pos)
    have hnum_eq : c.num = (p : ℤ) := (Int.natAbs_of_nonneg hnum_nonneg).symm
    rw [hnum_eq, Int.cast_natCast]
  have hc_eq : (c : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def, hc_num]
  have hp_eq : (p : ℝ) = (c : ℝ) * (q : ℝ) := by
    rw [hc_eq, div_mul_cancel₀ _ hQ_pos.ne']
  have h3q_lt_p_real : 3 * (q : ℝ) < (p : ℝ) := by
    rw [hp_eq]
    exact mul_lt_mul_of_pos_right hc_gt hQ_pos
  have h3q_lt_p : 3 * q < p := by exact_mod_cast h3q_lt_p_real
  have hcube : ((c : ℝ) - 1) ^ 3 < (c : ℝ) ^ 2 :=
    (sub_one_cube_lt_sq_iff_lt_bierManickamAlpha hc_gt.le).mpr hc_lt
  have hδ_pos : 0 < (q : ℝ) * (p : ℝ) ^ 2 - ((p : ℝ) - (q : ℝ)) ^ 3 := by
    have hmul : (((c : ℝ) - 1) ^ 3) * (q : ℝ) ^ 3 < ((c : ℝ) ^ 2) * (q : ℝ) ^ 3 :=
      mul_lt_mul_of_pos_right hcube (pow_pos hQ_pos 3)
    have hL : (((c : ℝ) - 1) ^ 3) * (q : ℝ) ^ 3 = ((p : ℝ) - (q : ℝ)) ^ 3 := by
      rw [hp_eq]
      ring
    have hR : ((c : ℝ) ^ 2) * (q : ℝ) ^ 3 = (q : ℝ) * (p : ℝ) ^ 2 := by
      rw [hp_eq]
      ring
    linarith
  let δ : ℝ := (q : ℝ) * (p : ℝ) ^ 2 - ((p : ℝ) - (q : ℝ)) ^ 3
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (max (N₀ : ℝ) 1) ((3 * (q : ℝ) * (p : ℝ) + 1) / δ))
  have hm_ge_one_real : (1 : ℝ) ≤ (m : ℝ) :=
    (le_max_right (N₀ : ℝ) 1).trans ((le_max_left _ _).trans hm_gt.le)
  have hm_pos : 1 ≤ m := by exact_mod_cast hm_ge_one_real
  have hm_N₀_real : (N₀ : ℝ) ≤ (m : ℝ) :=
    (le_max_left (N₀ : ℝ) 1).trans ((le_max_left _ _).trans hm_gt.le)
  have hm_N₀ : N₀ ≤ m := by exact_mod_cast hm_N₀_real
  have hm_thresh : (3 * (q : ℝ) * (p : ℝ) + 1) / δ < (m : ℝ) :=
    (le_max_right _ _).trans_lt hm_gt
  let n : ℕ := m * p
  let k : ℕ := m * q
  have hk_ge_m : m ≤ k := Nat.le_mul_of_pos_right m hq_pos
  have hk_N₀ : N₀ ≤ k := hm_N₀.trans hk_ge_m
  have hk_pos : 1 ≤ k := hm_pos.trans hk_ge_m
  have h3k_lt_n : 3 * k < n := by
    change 3 * (m * q) < m * p
    calc 3 * (m * q) = m * (3 * q) := by ring
      _ < m * p := Nat.mul_lt_mul_of_pos_left h3q_lt_p hm_pos
  have hk3_le_n : k + 3 ≤ n := by
    have hp_ge : q + 3 ≤ p := by omega
    have hmp : m * (q + 3) ≤ m * p := Nat.mul_le_mul_left m hp_ge
    change m * q + 3 ≤ m * p
    nlinarith
  have hn_N₀ : N₀ ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hratio : (n : ℝ) / (k : ℝ) = (c : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    simp only [n, k, Nat.cast_mul]
    rw [mul_div_mul_left (p : ℝ) (q : ℝ) hm_ne, ← hc_eq]
  refine ⟨n, k, hn_N₀, hk_N₀, hk_pos, hratio, fun hmms ↦ ?_⟩
  have hpoly_real : ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 2) <
      (k : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hδm : 3 * (q : ℝ) * (p : ℝ) + 1 < δ * (m : ℝ) := by
      linarith [(div_lt_iff₀ hδ_pos).mp hm_thresh]
    have hpq_ge : (2 : ℝ) ≤ (p : ℝ) - (q : ℝ) := by
      have hcast : (q : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : q + 2 ≤ p)
      linarith
    let X : ℝ := (m : ℝ) * ((p : ℝ) - (q : ℝ))
    have hX_ge : 2 ≤ X := by nlinarith
    have hX_lt : X * (X - 1) * (X - 2) < X ^ 3 := by
      have hX_id : X ^ 3 - X * (X - 1) * (X - 2) = X * (3 * X - 2) := by ring
      nlinarith
    have hn_cast : (n : ℝ) = (m : ℝ) * (p : ℝ) := by simp [n]
    have hk_cast : (k : ℝ) = (m : ℝ) * (q : ℝ) := by simp [k]
    rw [show (n : ℝ) - (k : ℝ) = X by rw [hn_cast, hk_cast]; ring]
    have hRHS_gt : (q : ℝ) * (p : ℝ) ^ 2 * (m : ℝ) ^ 3 -
        3 * (q : ℝ) * (p : ℝ) * (m : ℝ) ^ 2 <
        (k : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      rw [hn_cast, hk_cast]
      have hid_rhs : ((m : ℝ) * (q : ℝ)) * ((m : ℝ) * (p : ℝ) - 1) * ((m : ℝ) * (p : ℝ) - 2) -
          ((q : ℝ) * (p : ℝ) ^ 2 * (m : ℝ) ^ 3 - 3 * (q : ℝ) * (p : ℝ) * (m : ℝ) ^ 2) =
          2 * (q : ℝ) * (m : ℝ) := by ring
      nlinarith
    have hX3_eq : X ^ 3 = ((p : ℝ) - (q : ℝ)) ^ 3 * (m : ℝ) ^ 3 := by dsimp only [X]; ring
    have hgap : 0 < ((q : ℝ) * (p : ℝ) ^ 2 * (m : ℝ) ^ 3 -
        3 * (q : ℝ) * (p : ℝ) * (m : ℝ) ^ 2) - ((p : ℝ) - (q : ℝ)) ^ 3 * (m : ℝ) ^ 3 := by
      rw [show ((q : ℝ) * (p : ℝ) ^ 2 * (m : ℝ) ^ 3 - 3 * (q : ℝ) * (p : ℝ) * (m : ℝ) ^ 2) -
          ((p : ℝ) - (q : ℝ)) ^ 3 * (m : ℝ) ^ 3 =
          (m : ℝ) ^ 2 * (δ * (m : ℝ) - 3 * (q : ℝ) * (p : ℝ)) by dsimp only [δ]; ring]
      exact mul_pos (by positivity) (by linarith)
    linarith
  have hpoly_nat : (n - k) * (n - k - 1) * (n - k - 2) < k * (n - 1) * (n - 2) := by
    have hcast_L : (((n - k) * (n - k - 1) * (n - k - 2) : ℕ) : ℝ) =
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 2) := by
      push_cast [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : 1 ≤ n - k),
        Nat.cast_sub (by omega : 2 ≤ n - k)]
      ring
    have hcast_R : ((k * (n - 1) * (n - 2) : ℕ) : ℝ) =
        (k : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
      ring
    exact Nat.cast_lt (α := ℝ).mp (by linarith)
  have hchoose_lt : (n - 3).choose k < (n - 1).choose (k - 1) :=
    (choose_sub_three_lt_choose_pred_iff hk_pos hk3_le_n).mpr hpoly_nat
  have hle := hmms (bierManickamVec n) (sum_bierManickamVec_eq_zero hn4)
  rw [card_nonnegSumPowersetCard_bierManickamVec hn4 hk_pos h3k_lt_n] at hle
  omega

end Counterexample

end Finset
