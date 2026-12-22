module

public import PaperLib.Probability.Exchangeability.Randomization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Kemperman's Cyclic Lemma, Cyclic Shifts on `Fin n → α`, and Positivity Conditioning Bounds

Combinatorial and probabilistic theory of cyclic shifts on finite tuples `Fin n → α` and finite
integer-valued random walks `Fin n → ℤ`:

1. **Cyclic shifts and finite walk sums**: `ProbabilityTheory.cyclicShiftFin`,
   `ProbabilityTheory.cyclicShiftFinPerm`, `ProbabilityTheory.walkPrefixSum`,
   `ProbabilityTheory.IsFirstHitNeg`, and `ProbabilityTheory.IsStrictPosPrefix`, together with their
   `_def`, `@[simp, grind =] _apply`/`_iff`, composition, sum-invariance, decidability, and
   measurability APIs.
2. **Kemperman's cyclic lemma**: for `1 ≤ n`, `x : Fin n → ℤ` with `∀ i, -1 ≤ x i`, and `1 ≤ m`
   with `∑ i, x i = -(m : ℤ)`, exactly `m` cyclic shifts of `x` satisfy `IsFirstHitNeg · m`
   (`ProbabilityTheory.card_filter_cyclicShiftFin_isFirstHitNeg`). For `m = 1`, the lower bound
   `∀ i, -1 ≤ x i` is unnecessary
   (`ProbabilityTheory.card_filter_cyclicShiftFin_isFirstHitNeg_one`,
   `ProbabilityTheory.existsUnique_cyclicShiftFin_isFirstHitNeg_one`). For positive-sum tuples,
   at most `min (∑ i, x i).toNat n` cyclic shifts satisfy `IsStrictPosPrefix`
   (`ProbabilityTheory.card_filter_cyclicShiftFin_isStrictPosPrefix_le`), and `0` when the total
   sum is nonpositive (`ProbabilityTheory.card_filter_cyclicShiftFin_isStrictPosPrefix_eq_zero`).
3. **Probabilistic cyclic lemma and positivity conditioning inequality**: under cyclic law
   invariance (implied by `ProbabilityTheory.IsExchangeable` or `iIndepFun` + `IdentDistrib`),
   `n * P(IsFirstHitNeg ξ m) = m * P(∑ i, ξ i = -m)`
   (`ProbabilityTheory.prob_isFirstHitNeg_eq_mul_prob_sum`), and for any nonnegative cyclically
   invariant measurable `F : (Fin n → ℤ) → ℝ`,
   `∫ ω in {IsStrictPosPrefix}, F (ξ ω) ∂P ≤ n⁻¹ * ∫ ω in {0 < ∑ ξ}, F (ξ ω) * min (∑ ξ) n ∂P`
   (`ProbabilityTheory.integral_indicator_isStrictPosPrefix_le`).
4. **Concrete `[Nontrivial]` positive, negative, and sharpness witnesses**: exact witnesses on
   `Fin 3` (`![(-1 : ℤ), 1, -1]` for `IsFirstHitNeg · 1`, `![(1 : ℤ), 1, -1]` for
   `IsStrictPosPrefix`) and a sharpness witness on `Fin 2` (`![(-2 : ℤ), 0]` has sum `-2` yet only
   `1 ≠ 2` cyclic shift satisfying `IsFirstHitNeg · 2`, showing `∀ i, -1 ≤ x i` is sharp for
   `m ≥ 2`, while `![(-2 : ℤ), 1]` has `1` shift satisfying `IsFirstHitNeg · 1`).

## Main declarations

- `ProbabilityTheory.cyclicShiftFin`, `ProbabilityTheory.cyclicShiftFin_def`,
  `ProbabilityTheory.cyclicShiftFin_apply`, `ProbabilityTheory.cyclicShiftFin_zero`,
  `ProbabilityTheory.cyclicShiftFin_add`, `ProbabilityTheory.cyclicShiftFinPerm`,
  `ProbabilityTheory.sum_cyclicShiftFin`, `ProbabilityTheory.measurable_cyclicShiftFin`,
  `ProbabilityTheory.aemeasurable_cyclicShiftFin_comp`.
- `ProbabilityTheory.walkPrefixSum`, `ProbabilityTheory.walkPrefixSum_def`,
  `ProbabilityTheory.walkPrefixSum_zero`, `ProbabilityTheory.walkPrefixSum_succ`,
  `ProbabilityTheory.walkPrefixSum_eq_sum_univ`, `ProbabilityTheory.measurable_walkPrefixSum`,
  `ProbabilityTheory.IsFirstHitNeg`, `ProbabilityTheory.isFirstHitNeg_def`,
  `ProbabilityTheory.isFirstHitNeg_iff`, `ProbabilityTheory.IsStrictPosPrefix`,
  `ProbabilityTheory.isStrictPosPrefix_def`, `ProbabilityTheory.isStrictPosPrefix_iff`.
- `ProbabilityTheory.card_filter_cyclicShiftFin_isFirstHitNeg`,
  `ProbabilityTheory.card_filter_cyclicShiftFin_isFirstHitNeg_one`,
  `ProbabilityTheory.existsUnique_cyclicShiftFin_isFirstHitNeg_one`,
  `ProbabilityTheory.card_filter_cyclicShiftFin_isStrictPosPrefix_eq_zero`,
  `ProbabilityTheory.card_filter_cyclicShiftFin_isStrictPosPrefix_le`.
- `ProbabilityTheory.map_cyclicShiftFin_eq_of_isExchangeable`,
  `ProbabilityTheory.map_cyclicShiftFin_eq_of_iIndepFun_of_identDistrib`,
  `ProbabilityTheory.prob_isFirstHitNeg_eq_mul_prob_sum`,
  `ProbabilityTheory.integral_indicator_isStrictPosPrefix_le`.
- `ProbabilityTheory.cyclicShiftFin_isFirstHitNeg_witness_fin3`,
  `ProbabilityTheory.cyclicShiftFin_isStrictPosPrefix_witness_fin3`,
  `ProbabilityTheory.cyclicShiftFin_isFirstHitNeg_sharpness_fin2`,
  `ProbabilityTheory.cyclicShiftFin_isFirstHitNeg_one_unbounded_fin2`.

## References

* Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking functions*,
  arXiv:2108.08661 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Cyclic shifts and finite walk sums on `Fin n → α` and `Fin n → ℤ` -/

section CyclicShift

/-- Cyclic shift of a finite tuple `x : Fin n → α` left by `r : Fin n`, sending index `i` to
`x ((r + i) mod n)`. -/
def cyclicShiftFin {α : Type*} {n : ℕ} (x : Fin n → α) (r : Fin n) : Fin n → α :=
  fun i ↦ x ⟨(r.val + i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional expansion of `ProbabilityTheory.cyclicShiftFin`. -/
theorem cyclicShiftFin_def {α : Type*} {n : ℕ} (x : Fin n → α) (r : Fin n) :
    cyclicShiftFin x r = fun i ↦ x ⟨(r.val + i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.cyclicShiftFin`. -/
@[simp, grind =]
theorem cyclicShiftFin_apply {α : Type*} {n : ℕ} (x : Fin n → α) (r i : Fin n) :
    cyclicShiftFin x r i = x ⟨(r.val + i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩ :=
  rfl

/-- Cyclic shift by `0` is the identity. -/
@[simp, grind =]
theorem cyclicShiftFin_zero {α : Type*} {n : ℕ} [NeZero n] (x : Fin n → α) :
    cyclicShiftFin x 0 = x := by
  ext i
  simp [Nat.mod_eq_of_lt i.isLt]

/-- Iterated cyclic shifts compose by addition in `Fin n`. -/
@[simp, grind =]
theorem cyclicShiftFin_add {α : Type*} {n : ℕ} (x : Fin n → α) (r s : Fin n) :
    cyclicShiftFin (cyclicShiftFin x r) s = cyclicShiftFin x (r + s) := by
  ext i
  simp only [cyclicShiftFin_apply, Fin.val_add]
  congr 1
  ext
  simp [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

/-- The cyclic shift index permutation `i ↦ (r + i) mod n` on `Fin n`. -/
def cyclicShiftFinPerm {n : ℕ} (r : Fin n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(r.val + i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩
  invFun i := ⟨(i.val + (n - r.val)) % n, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, show r.val + i.val + (n - r.val) = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.add_mod_mod, show r.val + (i.val + (n - r.val)) = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Definitional expansion of `ProbabilityTheory.cyclicShiftFinPerm`. -/
theorem cyclicShiftFinPerm_def {n : ℕ} (r : Fin n) :
    (cyclicShiftFinPerm r : Fin n → Fin n) =
      fun i ↦ ⟨(r.val + i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩ :=
  rfl

/-- Evaluation of `ProbabilityTheory.cyclicShiftFinPerm`. -/
@[simp, grind =]
theorem cyclicShiftFinPerm_apply {n : ℕ} (r i : Fin n) :
    cyclicShiftFinPerm r i = ⟨(r.val + i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩ :=
  rfl

/-- `cyclicShiftFin x r` is precomposition of `x` with `cyclicShiftFinPerm r`. -/
theorem cyclicShiftFin_eq_comp {α : Type*} {n : ℕ} (x : Fin n → α) (r : Fin n) :
    cyclicShiftFin x r = x ∘ cyclicShiftFinPerm r :=
  rfl

/-- Cyclic shifting preserves the total sum over `Fin n`. -/
@[grind =]
theorem sum_cyclicShiftFin {M : Type*} [AddCommMonoid M] {n : ℕ} (x : Fin n → M) (r : Fin n) :
    ∑ i : Fin n, cyclicShiftFin x r i = ∑ i : Fin n, x i :=
  Fintype.sum_equiv (cyclicShiftFinPerm r) _ _ fun _ ↦ rfl

/-- Measurability of `x ↦ cyclicShiftFin x r` on `(Fin n → α)`. -/
@[fun_prop]
theorem measurable_cyclicShiftFin {α : Type*} [MeasurableSpace α] {n : ℕ} (r : Fin n) :
    Measurable (fun x : Fin n → α ↦ cyclicShiftFin x r) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (cyclicShiftFinPerm r i)

/-- Measurability of `ω ↦ cyclicShiftFin (X ω) r` when `X` is measurable. -/
@[fun_prop]
theorem measurable_cyclicShiftFin_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n : ℕ} {X : Ω → Fin n → α} (hX : Measurable X) (r : Fin n) :
    Measurable (fun ω ↦ cyclicShiftFin (X ω) r) :=
  (measurable_cyclicShiftFin r).comp hX

/-- Almost-everywhere measurability of `ω ↦ cyclicShiftFin (X ω) r` when `X` is a.e. measurable. -/
theorem aemeasurable_cyclicShiftFin_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {n : ℕ} {X : Ω → Fin n → α} (hX : AEMeasurable X μ) (r : Fin n) :
    AEMeasurable (fun ω ↦ cyclicShiftFin (X ω) r) μ :=
  (measurable_cyclicShiftFin r).comp_aemeasurable hX

end CyclicShift

section WalkPrefix

/-- Clamped prefix sum `∑_{i < k} x i` of a finite integer-valued walk `x : Fin n → ℤ`. -/
def walkPrefixSum {n : ℕ} (x : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then x i else 0

/-- Definitional expansion of `ProbabilityTheory.walkPrefixSum`. -/
theorem walkPrefixSum_def {n : ℕ} (x : Fin n → ℤ) (k : ℕ) :
    walkPrefixSum x k = ∑ i : Fin n, if i.val < k then x i else 0 :=
  rfl

/-- At time `0`, the walk prefix sum is `0`. -/
@[simp, grind =]
theorem walkPrefixSum_zero {n : ℕ} (x : Fin n → ℤ) : walkPrefixSum x 0 = 0 := by
  simp [walkPrefixSum]

/-- One-step recurrence for `walkPrefixSum` strictly before horizon `n`. -/
theorem walkPrefixSum_succ {n : ℕ} (x : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    walkPrefixSum x (k + 1) = walkPrefixSum x k + x ⟨k, hk⟩ := by
  simp only [walkPrefixSum]
  rw [show x ⟨k, hk⟩ = ∑ i : Fin n, if i = ⟨k, hk⟩ then x i else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i.val < k
  · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hik
    have hik1 : i.val < k + 1 := Nat.lt_succ_of_lt hik
    simp [hik, hik1, hne]
  · by_cases heq : i = ⟨k, hk⟩
    · subst heq; simp
    · have hnot : ¬ i.val < k + 1 := fun hlt ↦ heq (Fin.ext (by
        have hne : i.val ≠ k := fun he ↦ heq (Fin.ext he)
        omega))
      simp [hik, hnot, heq]

/-- For `n ≤ k`, `walkPrefixSum x k` equals the total sum `∑ i, x i`. -/
theorem walkPrefixSum_eq_sum_univ {n : ℕ} (x : Fin n → ℤ) {k : ℕ} (hk : n ≤ k) :
    walkPrefixSum x k = ∑ i : Fin n, x i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd (lt_of_lt_of_le i.isLt hk) hnot

/-- At full horizon `n`, `walkPrefixSum x n` equals the total sum `∑ i, x i`. -/
@[simp, grind =]
theorem walkPrefixSum_self {n : ℕ} (x : Fin n → ℤ) :
    walkPrefixSum x n = ∑ i : Fin n, x i :=
  walkPrefixSum_eq_sum_univ x le_rfl

/-- Measurability of `x ↦ walkPrefixSum x k` on `Fin n → ℤ`. -/
@[fun_prop]
theorem measurable_walkPrefixSum {n : ℕ} (k : ℕ) :
    Measurable (fun x : Fin n → ℤ ↦ walkPrefixSum x k) := by
  classical
  change Measurable (fun x : Fin n → ℤ ↦ ∑ i : Fin n, if i.val < k then x i else 0)
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  by_cases hi : i.val < k
  · simp [hi, measurable_pi_apply]
  · simp [hi, measurable_const]

/-- Predicate expressing that the walk `x : Fin n → ℤ` hits `-m` for the first time at step `n`:
all proper positive-time prefix sums `1 ≤ k < n` stay strictly above `-m`, and
`walkPrefixSum x n = -m`. -/
def IsFirstHitNeg {n : ℕ} (x : Fin n → ℤ) (m : ℤ) : Prop :=
  (∀ k, 1 ≤ k → k < n → -m < walkPrefixSum x k) ∧ walkPrefixSum x n = -m

/-- Definitional expansion of `ProbabilityTheory.IsFirstHitNeg`. -/
theorem isFirstHitNeg_def {n : ℕ} (x : Fin n → ℤ) (m : ℤ) :
    IsFirstHitNeg x m ↔ (∀ k, 1 ≤ k → k < n → -m < walkPrefixSum x k) ∧ walkPrefixSum x n = -m :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsFirstHitNeg`. -/
@[simp, grind =]
theorem isFirstHitNeg_iff {n : ℕ} (x : Fin n → ℤ) (m : ℤ) :
    IsFirstHitNeg x m ↔ (∀ k, 1 ≤ k → k < n → -m < walkPrefixSum x k) ∧ walkPrefixSum x n = -m :=
  Iff.rfl

/-- Computable decidability instance for `ProbabilityTheory.IsFirstHitNeg`. -/
instance instDecidableIsFirstHitNeg {n : ℕ} (x : Fin n → ℤ) (m : ℤ) :
    Decidable (IsFirstHitNeg x m) :=
  decidable_of_iff
    ((∀ k : Fin n, 1 ≤ k.val → -m < walkPrefixSum x k.val) ∧ walkPrefixSum x n = -m)
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk1 hkn ↦ h1 ⟨k, hkn⟩ hk1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun k hk1 ↦ h1 k.val hk1 k.isLt, h2⟩⟩

/-- Predicate expressing that every positive-time prefix sum `1 ≤ k ≤ n` of `x : Fin n → ℤ` is
strictly positive. -/
def IsStrictPosPrefix {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → 0 < walkPrefixSum x k

/-- Definitional expansion of `ProbabilityTheory.IsStrictPosPrefix`. -/
theorem isStrictPosPrefix_def {n : ℕ} (x : Fin n → ℤ) :
    IsStrictPosPrefix x ↔ ∀ k, 1 ≤ k → k ≤ n → 0 < walkPrefixSum x k :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsStrictPosPrefix`. -/
@[simp, grind =]
theorem isStrictPosPrefix_iff {n : ℕ} (x : Fin n → ℤ) :
    IsStrictPosPrefix x ↔ ∀ k, 1 ≤ k → k ≤ n → 0 < walkPrefixSum x k :=
  Iff.rfl

/-- Computable decidability instance for `ProbabilityTheory.IsStrictPosPrefix`. -/
instance instDecidableIsStrictPosPrefix {n : ℕ} (x : Fin n → ℤ) :
    Decidable (IsStrictPosPrefix x) :=
  decidable_of_iff
    (∀ k : Fin n, 0 < walkPrefixSum x (k.val + 1))
    ⟨fun h k hk1 hkn ↦ by
      have hk := h ⟨k - 1, by omega⟩
      rwa [show (k - 1) + 1 = k by omega] at hk,
      fun h k ↦ h (k.val + 1) (Nat.succ_pos k.val) k.isLt⟩

private lemma measurableSet_isFirstHitNeg {n : ℕ} (m : ℤ) :
    MeasurableSet {x : Fin n → ℤ | IsFirstHitNeg x m} := by
  have h_eq : {x : Fin n → ℤ | IsFirstHitNeg x m} =
      (⋂ k ∈ Finset.Ico 1 n, {x : Fin n → ℤ | -m < walkPrefixSum x k}) ∩
        {x : Fin n → ℤ | walkPrefixSum x n = -m} := by
    ext x
    simp [IsFirstHitNeg, Finset.mem_Ico]
  rw [h_eq]
  refine (Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_lt measurable_const (measurable_walkPrefixSum k)).inter ?_
  exact measurableSet_eq_fun (measurable_walkPrefixSum n) measurable_const

private lemma measurableSet_isStrictPosPrefix {n : ℕ} :
    MeasurableSet {x : Fin n → ℤ | IsStrictPosPrefix x} := by
  have h_eq : {x : Fin n → ℤ | IsStrictPosPrefix x} =
      ⋂ k ∈ Finset.Icc 1 n, {x : Fin n → ℤ | 0 < walkPrefixSum x k} := by
    ext x
    simp [IsStrictPosPrefix, Finset.mem_Icc]
  rw [h_eq]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_lt measurable_const (measurable_walkPrefixSum k)

end WalkPrefix

/-! ### 2. Kemperman's cyclic lemma and cyclic strict-positivity bound -/

section CombinatorialCyclicLemma

private def periodicSum {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, x ⟨j % n, Nat.mod_lt j hn⟩

private lemma periodicSum_succ {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) (t : ℕ) :
    periodicSum hn x (t + 1) = periodicSum hn x t + x ⟨t % n, Nat.mod_lt t hn⟩ := by
  simp [periodicSum, Finset.sum_range_succ]

private lemma periodicSum_add {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) (r k : ℕ) :
    periodicSum hn x (r + k) =
      periodicSum hn x r + ∑ j ∈ Finset.range k, x ⟨(r + j) % n, Nat.mod_lt _ hn⟩ := by
  simp [periodicSum, Finset.sum_range_add]

private lemma periodicSum_add_period {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) (t : ℕ) :
    periodicSum hn x (t + n) = periodicSum hn x t + ∑ i : Fin n, x i := by
  rw [periodicSum_add, ← sum_cyclicShiftFin x ⟨t % n, Nat.mod_lt t hn⟩]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ x ⟨(t + j) % n, Nat.mod_lt _ hn⟩) n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [cyclicShiftFin_apply]
  congr 1
  ext
  simp [Nat.mod_add_mod]

private lemma walkPrefixSum_cyclicShiftFin {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) (r : Fin n)
    {k : ℕ} (hk : k ≤ n) :
    walkPrefixSum (cyclicShiftFin x r) k =
        periodicSum hn x (r.val + k) - periodicSum hn x r.val := by
  rw [periodicSum_add, add_sub_cancel_left, walkPrefixSum]
  simp_rw [cyclicShiftFin_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then x ⟨(r.val +
      i) % n, Nat.mod_lt _ hn⟩ else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hk, h⟩⟩

private lemma isFirstHitNeg_cyclicShiftFin_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ)
    {m : ℤ} (hm : 1 ≤ m) (h_sum : ∑ i : Fin n, x i = -m) (r : Fin n) :
    IsFirstHitNeg (cyclicShiftFin x r) m ↔
      ∀ u : ℕ, u < r.val + n → periodicSum hn x (r.val + n) < periodicSum hn x u := by
  rw [isFirstHitNeg_iff]
  have hper : periodicSum hn x (r.val + n) = periodicSum hn x r.val - m := by
    rw [periodicSum_add_period, h_sum]; ring
  constructor
  · intro ⟨hpre, _⟩ u hu
    rcases lt_trichotomy u r.val with hur | rfl | hur
    · have hk1 : 1 ≤ u + n - r.val := by omega
      have hkn : u + n - r.val < n := by omega
      have hp := hpre (u + n - r.val) hk1 hkn
      rw [walkPrefixSum_cyclicShiftFin hn x r hkn.le,
        show r.val + (u + n - r.val) = u + n by omega,
        periodicSum_add_period, h_sum] at hp
      linarith
    · linarith
    · have hk1 : 1 ≤ u - r.val := by omega
      have hkn : u - r.val < n := by omega
      have hp := hpre (u - r.val) hk1 hkn
      rw [walkPrefixSum_cyclicShiftFin hn x r hkn.le,
        show r.val + (u - r.val) = u by omega] at hp
      linarith
  · intro hall
    refine ⟨fun k hk1 hkn ↦ ?_, ?_⟩
    · rw [walkPrefixSum_cyclicShiftFin hn x r hkn.le]
      have hlt := hall (r.val + k) (by omega)
      linarith
    · rw [walkPrefixSum_self, sum_cyclicShiftFin, h_sum]

/-- **Kemperman's Cyclic Lemma** (purely combinatorial): for `1 ≤ n`, `x : Fin n → ℤ` with
`∀ i, -1 ≤ x i`, and `1 ≤ m` such that `∑ i, x i = -(m : ℤ)`, exactly `m` cyclic shifts of `x`
hit `-m` for the first time at step `n`. -/
theorem card_filter_cyclicShiftFin_isFirstHitNeg {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ}
    (h_ge : ∀ i, -1 ≤ x i) {m : ℕ} (hm : 1 ≤ m) (h_sum : ∑ i : Fin n, x i = -(m : ℤ)) :
    (Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x r) m).card = m := by
  have hn_pos : 0 < n := hn
  let S : ℕ → ℤ := periodicSum hn_pos x
  have hm_int : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hS_per : ∀ t, S (t + n) = S t - (m : ℤ) := fun t ↦ by
    simp only [S, periodicSum_add_period, h_sum]; ring
  have hS_step : ∀ t, S t - 1 ≤ S (t + 1) := fun t ↦ by
    simp only [S, periodicSum_succ]
    linarith [h_ge ⟨t % n, Nat.mod_lt t hn_pos⟩]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ (fun j ↦ S j.val)
  let L : ℤ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    (fun j ↦ S j.val)
  have hL_eq : L = S j₀.val := hj₀
  have hL_le : ∀ j : Fin n, L ≤ S j.val := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  let v : Fin m → ℤ := fun k ↦ L - 1 - (k.val : ℤ)
  have hex : ∀ k : Fin m, ∃ t : ℕ, S t ≤ v k := fun k ↦
    ⟨j₀.val + n, by rw [hS_per, ← hL_eq]; dsimp [v]; omega⟩
  let t₀ : Fin m → ℕ := fun k ↦ Nat.find (hex k)
  have ht₀_le : ∀ k : Fin m, S (t₀ k) ≤ v k := fun k ↦ Nat.find_spec (hex k)
  have ht₀_min : ∀ k : Fin m, ∀ u < t₀ k, v k < S u := fun k u hu ↦
    not_le.mp (Nat.find_min (hex k) hu)
  have ht₀_ge_n : ∀ k : Fin m, n ≤ t₀ k := fun k ↦ by
    by_contra hlt
    have h1 := ht₀_le k
    have h2 : L ≤ S (t₀ k) := hL_le ⟨t₀ k, Nat.lt_of_not_ge hlt⟩
    dsimp [v] at h1
    omega
  have ht₀_lt_2n : ∀ k : Fin m, t₀ k < 2 * n := fun k ↦ by
    have hle : t₀ k ≤ j₀.val + n := Nat.find_min' (hex k) (show S (j₀.val + n) ≤ v k by
      rw [hS_per, ← hL_eq]; dsimp [v]; omega)
    have hj0_lt : j₀.val < n := j₀.isLt
    omega
  have ht₀_eq : ∀ k : Fin m, S (t₀ k) = v k := fun k ↦ by
    have hpos : 1 ≤ t₀ k := le_trans hn (ht₀_ge_n k)
    have hprev := ht₀_min k (t₀ k - 1) (by omega)
    have hstep := hS_step (t₀ k - 1)
    rw [show t₀ k - 1 + 1 = t₀ k by omega] at hstep
    exact le_antisymm (ht₀_le k) (by omega)
  let f : Fin m → Fin n := fun k ↦ ⟨t₀ k - n, by have := ht₀_lt_2n k; omega⟩
  have hf_add : ∀ k : Fin m, (f k).val + n = t₀ k := fun k ↦ by
    dsimp [f]; exact Nat.sub_add_cancel (ht₀_ge_n k)
  have hf_mem : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      f k ∈ Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x r) m := by
    intro k _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (isFirstHitNeg_cyclicShiftFin_iff hn_pos x hm_int h_sum (f k)).mpr
      fun u hu ↦ ?_⟩
    rw [hf_add k] at hu ⊢
    change S (t₀ k) < S u
    rw [ht₀_eq k]
    exact ht₀_min k u hu
  have hf_inj : ∀ k₁ ∈ (Finset.univ : Finset (Fin m)), ∀ k₂ ∈ (Finset.univ : Finset (Fin m)),
      f k₁ = f k₂ → k₁ = k₂ := by
    intro k₁ _ k₂ _ heq
    have hval : t₀ k₁ = t₀ k₂ := by rw [← hf_add k₁, ← hf_add k₂, heq]
    have hv : v k₁ = v k₂ := by rw [← ht₀_eq k₁, ← ht₀_eq k₂, hval]
    dsimp [v] at hv
    ext
    omega
  have hf_surj : ∀ r ∈ Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x r) m,
      ∃ k, k ∈ (Finset.univ : Finset (Fin m)) ∧ f k = r := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hall := (isFirstHitNeg_cyclicShiftFin_iff hn_pos x hm_int h_sum r).mp hr.2
    have hlt_L : S (r.val + n) < L := by
      rw [hL_eq]
      exact hall j₀.val (by omega)
    have hge_L : L - (m : ℤ) ≤ S (r.val + n) := by
      have hrL := hL_le r
      rw [hS_per r.val]
      omega
    let k₀ : Fin m := ⟨(L - 1 - S (r.val + n)).toNat, by omega⟩
    have hv_eq : v k₀ = S (r.val + n) := by dsimp [v, k₀]; omega
    have ht_eq : t₀ k₀ = r.val + n := by
      refine le_antisymm (Nat.find_min' (hex k₀) (by rw [hv_eq])) ?_
      by_contra hlt
      have hbad : S (r.val + n) < S (t₀ k₀) := hall (t₀ k₀) (Nat.lt_of_not_ge hlt)
      rw [ht₀_eq k₀, hv_eq] at hbad
      exact lt_irrefl _ hbad
    refine ⟨k₀, Finset.mem_univ _, ?_⟩
    ext
    dsimp [f]
    omega
  symm
  calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
    _ = (Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x r) m).card :=
        Finset.card_bij (fun k _ ↦ f k) hf_mem hf_inj
          fun r hr ↦ let ⟨k, hk, heq⟩ := hf_surj r hr; ⟨k, hk, heq⟩

/-- **Raney's Unique Cyclic Shift Lemma** (`m = 1`, requiring no lower bound on `x i`): for any
`1 ≤ n` and `x : Fin n → ℤ` with `∑ i, x i = -1`, there is a unique cyclic shift satisfying
`IsFirstHitNeg · 1`. -/
theorem card_filter_cyclicShiftFin_isFirstHitNeg_one {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ}
    (h_sum : ∑ i : Fin n, x i = -1) :
    (Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x r) 1).card = 1 := by
  have hn_pos : 0 < n := hn
  let S : ℕ → ℤ := periodicSum hn_pos x
  have hS_per : ∀ t, S (t + n) = S t - 1 := fun t ↦ by
    simp only [S, periodicSum_add_period, h_sum]; ring
  let A := Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x r) 1
  have h_le_one : A.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
    rw [Finset.mem_filter] at hr₁ hr₂
    have ha₁ := (isFirstHitNeg_cyclicShiftFin_iff hn_pos x le_rfl h_sum r₁).mp hr₁.2
    have ha₂ := (isFirstHitNeg_cyclicShiftFin_iff hn_pos x le_rfl h_sum r₂).mp hr₂.2
    rcases lt_trichotomy r₁.val r₂.val with h12 | h12 | h21
    · exfalso
      have hA : S (r₂.val + n) < S (r₁.val + n) := ha₂ (r₁.val + n) (by omega)
      have hB : S (r₁.val + n) < S r₂.val := ha₁ r₂.val (by omega)
      rw [hS_per r₂.val] at hA
      omega
    · exact Fin.ext h12
    · exfalso
      have hA : S (r₁.val + n) < S (r₂.val + n) := ha₁ (r₂.val + n) (by omega)
      have hB : S (r₂.val + n) < S r₁.val := ha₂ r₁.val (by omega)
      rw [hS_per r₁.val] at hA
      omega
  let M : ℤ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    (fun j ↦ S j.val)
  have hM_le : ∀ j : Fin n, M ≤ S j.val := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  have hex : ∃ t : ℕ, t < n ∧ S t = M := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ (fun j ↦ S j.val)
    exact ⟨j.val, j.isLt, hj.symm⟩
  let r₀ : Fin n := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  have hr₀_eq : S r₀.val = M := (Nat.find_spec hex).2
  have hr₀_min : ∀ u < r₀.val, M < S u := fun u hu ↦ by
    have hnot := Nat.find_min hex hu
    push Not at hnot
    exact lt_of_le_of_ne (hM_le ⟨u, lt_trans hu r₀.isLt⟩) (Ne.symm (hnot (lt_trans hu r₀.isLt)))
  have hr₀_mem : r₀ ∈ A := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (isFirstHitNeg_cyclicShiftFin_iff hn_pos x le_rfl h_sum r₀).mpr
      fun u hu ↦ ?_⟩
    change S (r₀.val + n) < S u
    rw [hS_per r₀.val, hr₀_eq]
    by_cases hur : u < r₀.val
    · exact lt_trans (by omega) (hr₀_min u hur)
    · by_cases hun : u < n
      · have hle : M ≤ S u := hM_le ⟨u, hun⟩
        omega
      · have hsub := hM_le ⟨u - n, by omega⟩
        have hper' := hS_per (u - n)
        rw [show u - n + n = u by omega] at hper'
        have hlt_r : u - n < r₀.val := by omega
        have hgt := hr₀_min (u - n) hlt_r
        omega
  exact le_antisymm h_le_one (Finset.one_le_card.mpr ⟨r₀, hr₀_mem⟩)

/-- Unique-existence form of Raney's lemma (`m = 1`): for `1 ≤ n` and `x : Fin n → ℤ` with
`∑ i, x i = -1`, there exists a unique cyclic shift `r : Fin n` satisfying
`IsFirstHitNeg (cyclicShiftFin x r) 1`. -/
theorem existsUnique_cyclicShiftFin_isFirstHitNeg_one {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ}
    (h_sum : ∑ i : Fin n, x i = -1) :
    ∃! r : Fin n, IsFirstHitNeg (cyclicShiftFin x r) 1 := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (card_filter_cyclicShiftFin_isFirstHitNeg_one hn h_sum)
  have hr_mem : r ∈ Finset.univ.filter fun s : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x s) 1 := by
    rw [hr]; exact Finset.mem_singleton_self r
  refine ⟨r, (Finset.mem_filter.mp hr_mem).2, fun r' hr' ↦ ?_⟩
  have hmem : r' ∈ Finset.univ.filter fun s : Fin n ↦ IsFirstHitNeg (cyclicShiftFin x s) 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
  rw [hr, Finset.mem_singleton] at hmem
  exact hmem

private lemma isStrictPosPrefix_cyclicShiftFin_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ)
    (r : Fin n) :
    IsStrictPosPrefix (cyclicShiftFin x r) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → periodicSum hn x r.val < periodicSum hn x (r.val + k) := by
  rw [isStrictPosPrefix_iff]
  refine forall₃_congr fun k hk1 hkn ↦ ?_
  rw [walkPrefixSum_cyclicShiftFin hn x r hkn, sub_pos]

/-- When `∑ i, x i ≤ 0`, no cyclic shift of `x` satisfies `IsStrictPosPrefix`. -/
theorem card_filter_cyclicShiftFin_isStrictPosPrefix_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℤ} (h_sum : ∑ i : Fin n, x i ≤ 0) :
    (Finset.univ.filter fun r : Fin n ↦ IsStrictPosPrefix (cyclicShiftFin x r)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [Finset.mem_filter] at hr
  have hn_pos : 0 < n := hn
  have hpos := hr.2 n hn_pos le_rfl
  rw [walkPrefixSum_self, sum_cyclicShiftFin] at hpos
  omega

/-- **Cyclic strict-positivity upper bound**: for any `1 ≤ n` and `x : Fin n → ℤ` with
`0 < ∑ i, x i`, at most `min (∑ i, x i).toNat n` cyclic shifts of `x` satisfy
`IsStrictPosPrefix`. -/
theorem card_filter_cyclicShiftFin_isStrictPosPrefix_le {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ}
    (h_sum : 0 < ∑ i : Fin n, x i) :
    (Finset.univ.filter fun r : Fin n ↦ IsStrictPosPrefix (cyclicShiftFin x r)).card ≤
      min (∑ i : Fin n, x i).toNat n := by
  have hn_pos : 0 < n := hn
  let A := Finset.univ.filter fun r : Fin n ↦ IsStrictPosPrefix (cyclicShiftFin x r)
  have h_le_n : A.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  let S : ℕ → ℤ := periodicSum hn_pos x
  have hS_per : ∀ t, S (t + n) = S t + ∑ i : Fin n, x i := fun t ↦ by
    simp only [S, periodicSum_add_period]
  have h_lt : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁.val < r₂.val → S r₁.val < S r₂.val := by
    intro r₁ hr₁ r₂ _ h12
    rw [Finset.mem_filter] at hr₁
    have hpos := (isStrictPosPrefix_cyclicShiftFin_iff hn_pos x r₁).mp hr₁.2 (r₂.val - r₁.val)
      (by omega) (by omega)
    rwa [show r₁.val + (r₂.val - r₁.val) = r₂.val by omega] at hpos
  have h_le_sum : A.card ≤ (∑ i : Fin n, x i).toNat := by
    by_cases hA_empty : A = ∅
    · simp [hA_empty]
    obtain ⟨r₀, hr₀⟩ := Finset.ne_empty_iff_nonempty.mp hA_empty
    let m₀ : Fin n := A.min' ⟨r₀, hr₀⟩
    have hm₀_mem : m₀ ∈ A := Finset.min'_mem A ⟨r₀, hr₀⟩
    have hm₀_le : ∀ r ∈ A, m₀.val ≤ r.val := fun r hr ↦ Finset.min'_le A r hr
    let T : Finset ℤ := Finset.Ico (S m₀.val) (S m₀.val + ∑ i : Fin n, x i)
    have hT_card : T.card = (∑ i : Fin n, x i).toNat := by
      simp only [T, Int.card_Ico]
      omega
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun r ↦ S r.val) ?_ ?_
    · intro r hr
      simp only [T, Finset.mem_coe, Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le (hm₀_le r hr) with h_eq | h_lt'
        · rw [Fin.ext h_eq]
        · exact (h_lt m₀ hm₀_mem r hr h_lt').le
      · have hr' : r ∈ A := hr
        have hm₀_r : m₀.val ≤ r.val := hm₀_le r hr
        have hr_lt : r.val < n := r.isLt
        rw [Finset.mem_filter] at hr'
        have hpos := (isStrictPosPrefix_cyclicShiftFin_iff hn_pos x r).mp hr'.2
          (m₀.val + n - r.val) (by omega) (by omega)
        change S r.val < S (r.val + (m₀.val + n - r.val)) at hpos
        rw [show r.val + (m₀.val + n - r.val) = m₀.val + n by omega, hS_per m₀.val] at hpos
        exact hpos
    · intro r₁ hr₁ r₂ hr₂ heq
      rcases lt_trichotomy r₁.val r₂.val with h12 | h12 | h21
      · exact False.elim ((h_lt r₁ hr₁ r₂ hr₂ h12).ne heq)
      · exact Fin.ext h12
      · exact False.elim ((h_lt r₂ hr₂ r₁ hr₁ h21).ne heq.symm)
  exact le_min h_le_sum h_le_n

end CombinatorialCyclicLemma

/-! ### 3. Probabilistic cyclic lemma and positivity conditioning inequality -/

section ProbabilisticCyclicLemma

/-- Cyclic shift invariance follows from `ProbabilityTheory.IsExchangeable`. -/
theorem map_cyclicShiftFin_eq_of_isExchangeable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {n : ℕ} {ξ : Fin n → Ω → α}
    (h_exch : IsExchangeable (fun ω i ↦ ξ i ω) P) (r : Fin n) :
    P.map (fun ω ↦ cyclicShiftFin (fun i ↦ ξ i ω) r) = P.map (fun ω i ↦ ξ i ω) :=
  h_exch.map_comp_perm (cyclicShiftFinPerm r)

/-- Cyclic shift invariance follows from mutual independence (`iIndepFun`) and identical
distribution (`IdentDistrib`). -/
theorem map_cyclicShiftFin_eq_of_iIndepFun_of_identDistrib {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → α}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ i j : Fin n, IdentDistrib (ξ i) (ξ j) P P)
    (r : Fin n) :
    P.map (fun ω ↦ cyclicShiftFin (fun i ↦ ξ i ω) r) = P.map (fun ω i ↦ ξ i ω) :=
  (IsExchangeable.of_iIndepFun_of_identDistrib (ξ := fun ω i ↦ ξ i ω) h_indep h_ident)
    (cyclicShiftFinPerm r)

/-- **Probabilistic Kemperman Cyclic Lemma**: for cyclically shift-invariant increments
`ξ : Fin n → Ω → ℤ` (`1 ≤ n`) that are almost surely `≥ -1`, and any `1 ≤ m`,
`(n : ℝ) * P.real {ω | IsFirstHitNeg (fun i ↦ ξ i ω) m} =
  (m : ℝ) * P.real {ω | ∑ i, ξ i ω = -m}`. -/
theorem prob_isFirstHitNeg_eq_mul_prob_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {ξ : Fin n → Ω → ℤ}
    (h_meas : AEMeasurable (fun ω i ↦ ξ i ω) P)
    (h_ge : ∀ᵐ ω ∂P, ∀ i : Fin n, -1 ≤ ξ i ω)
    (h_cyc : ∀ r : Fin n, P.map (fun ω ↦ cyclicShiftFin (fun i ↦ ξ i ω) r) =
      P.map (fun ω i ↦ ξ i ω))
    {m : ℕ} (hm : 1 ≤ m) :
    (n : ℝ) * P.real {ω | IsFirstHitNeg (fun i ↦ ξ i ω) m} =
      (m : ℝ) * P.real {ω | ∑ i : Fin n, ξ i ω = -(m : ℤ)} := by
  let X : Ω → Fin n → ℤ := fun ω i ↦ ξ i ω
  let E₁ : Set (Fin n → ℤ) := {x | IsFirstHitNeg x m}
  let E₂ : Set (Fin n → ℤ) := {x | ∑ i : Fin n, x i = -(m : ℤ)}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_isFirstHitNeg (m : ℤ)
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  have hX_shift_meas : ∀ r : Fin n, AEMeasurable (fun ω ↦ cyclicShiftFin (X ω) r) P :=
    fun r ↦ aemeasurable_cyclicShiftFin_comp h_meas r
  have hshift_prob : ∀ r : Fin n,
      P.real {ω | IsFirstHitNeg (cyclicShiftFin (X ω) r) m} = P.real (X ⁻¹' E₁) := by
    intro r
    rw [measureReal_def, measureReal_def,
      show {ω | IsFirstHitNeg (cyclicShiftFin (X ω) r) m} =
        (fun ω ↦ cyclicShiftFin (X ω) r) ⁻¹' E₁ from rfl,
      ← Measure.map_apply_of_aemeasurable (hX_shift_meas r) hE₁_meas, h_cyc r,
      Measure.map_apply_of_aemeasurable h_meas hE₁_meas]
  let ind_r : Fin n → Ω → ℝ := fun r ↦
    ({ω | IsFirstHitNeg (cyclicShiftFin (X ω) r) m}).indicator fun _ ↦ (1 : ℝ)
  have hind_r_null : ∀ r : Fin n,
      NullMeasurableSet {ω | IsFirstHitNeg (cyclicShiftFin (X ω) r) m} P := fun r ↦
    (hX_shift_meas r).nullMeasurableSet_preimage hE₁_meas
  have hind_r_int : ∀ r : Fin n, Integrable (ind_r r) P := fun r ↦
    Integrable.of_bound (aestronglyMeasurable_const.indicator₀ (hind_r_null r)) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [ind_r]
        by_cases hmem : IsFirstHitNeg (cyclicShiftFin (X ω) r) m
        · rw [Set.indicator_of_mem hmem]; norm_num
        · rw [Set.indicator_of_notMem hmem]; norm_num)
  have hsum_ind_ae : (fun ω ↦ ∑ r : Fin n, ind_r r ω) =ᵐ[P]
      ({ω | ∑ i : Fin n, ξ i ω = -(m : ℤ)}).indicator fun _ ↦ (m : ℝ) := by
    filter_upwards [h_ge] with ω hω
    by_cases hsum : ∑ i : Fin n, ξ i ω = -(m : ℤ)
    · rw [Set.indicator_of_mem hsum]
      have hcard := card_filter_cyclicShiftFin_isFirstHitNeg hn hω hm hsum
      have hsum_eq : ∑ r : Fin n, ind_r r ω =
          ((Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin (X ω) r) m).card :
            ℝ) := by
        calc ∑ r : Fin n, ind_r r ω
            = ∑ r : Fin n, if IsFirstHitNeg (cyclicShiftFin (X ω) r) m then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                dsimp only [ind_r]
                by_cases hr : IsFirstHitNeg (cyclicShiftFin (X ω) r) m
                · rw [Set.indicator_of_mem hr, ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
                · rw [Set.indicator_of_notMem hr, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hr]
          _ = ((Finset.univ.filter fun r : Fin n ↦ IsFirstHitNeg (cyclicShiftFin (X ω) r) m).card :
                ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      exact_mod_cast hcard
    · rw [Set.indicator_of_notMem hsum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ IsFirstHitNeg (cyclicShiftFin (X ω) r) m := by
        intro hhit
        rw [isFirstHitNeg_iff, walkPrefixSum_self, sum_cyclicShiftFin] at hhit
        exact hsum hhit.2
      dsimp only [ind_r]
      exact Set.indicator_of_notMem hnot _
  have hE₂_null : NullMeasurableSet {ω | ∑ i : Fin n, ξ i ω = -(m : ℤ)} P :=
    h_meas.nullMeasurableSet_preimage hE₂_meas
  calc (n : ℝ) * P.real {ω | IsFirstHitNeg (fun i ↦ ξ i ω) m}
      = ∑ _r : Fin n, P.real (X ⁻¹' E₁) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    _ = ∑ r : Fin n, P.real {ω | IsFirstHitNeg (cyclicShiftFin (X ω) r) m} :=
          Finset.sum_congr rfl fun r _ ↦ (hshift_prob r).symm
    _ = ∑ r : Fin n, ∫ ω, ind_r r ω ∂P :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [integral_indicator₀ (hind_r_null r), setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ ω, ∑ r : Fin n, ind_r r ω ∂P :=
          (integral_finsetSum Finset.univ fun r _ ↦ hind_r_int r).symm
    _ = ∫ ω, ({ω | ∑ i : Fin n, ξ i ω = -(m : ℤ)}).indicator (fun _ ↦ (m : ℝ)) ω ∂P :=
          integral_congr_ae hsum_ind_ae
    _ = (m : ℝ) * P.real {ω | ∑ i : Fin n, ξ i ω = -(m : ℤ)} := by
          rw [integral_indicator₀ hE₂_null, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Positivity conditioning inequality**: for any `1 ≤ n`, cyclically shift-invariant
`AEMeasurable` increments `ξ : Fin n → Ω → ℤ`, and nonnegative cyclically invariant measurable
`F : (Fin n → ℤ) → ℝ` with `Integrable (fun ω ↦ F (fun i ↦ ξ i ω)) P`,
`∫ ω in {ω | IsStrictPosPrefix (fun i ↦ ξ i ω)}, F (fun i ↦ ξ i ω) ∂P ≤
  (n : ℝ)⁻¹ *
    ∫ ω in {ω | 0 < ∑ i, ξ i ω}, F (fun i ↦ ξ i ω) * (min (∑ i, ξ i ω) (n : ℤ) : ℝ) ∂P`. -/
theorem integral_indicator_isStrictPosPrefix_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ξ : Fin n → Ω → ℤ}
    (h_meas : AEMeasurable (fun ω i ↦ ξ i ω) P)
    (h_cyc : ∀ r : Fin n, P.map (fun ω ↦ cyclicShiftFin (fun i ↦ ξ i ω) r) =
      P.map (fun ω i ↦ ξ i ω))
    {F : (Fin n → ℤ) → ℝ} (hF_meas : Measurable F) (hF_nonneg : ∀ x, 0 ≤ F x)
    (hF_cyc : ∀ x r, F (cyclicShiftFin x r) = F x)
    (hF_int : Integrable (fun ω ↦ F (fun i ↦ ξ i ω)) P) :
    ∫ ω in {ω | IsStrictPosPrefix (fun i ↦ ξ i ω)}, F (fun i ↦ ξ i ω) ∂P ≤
      (n : ℝ)⁻¹ * ∫ ω in {ω | 0 < ∑ i : Fin n, ξ i ω},
        F (fun i ↦ ξ i ω) * ((min (∑ i : Fin n, ξ i ω) (n : ℤ) : ℤ) : ℝ) ∂P := by
  let X : Ω → Fin n → ℤ := fun ω i ↦ ξ i ω
  let S_pos : Set (Fin n → ℤ) := {x | IsStrictPosPrefix x}
  let S_sum : Set (Fin n → ℤ) := {x | 0 < ∑ i : Fin n, x i}
  have hS_pos_meas : MeasurableSet S_pos := measurableSet_isStrictPosPrefix
  have hS_sum_meas : MeasurableSet S_sum :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  let G : (Fin n → ℤ) → ℝ := S_pos.indicator F
  have hG_meas : Measurable G := hF_meas.indicator hS_pos_meas
  have hX_shift_meas : ∀ r : Fin n, AEMeasurable (fun ω ↦ cyclicShiftFin (X ω) r) P :=
    fun r ↦ aemeasurable_cyclicShiftFin_comp h_meas r
  have hG_ident : ∀ r : Fin n, IdentDistrib (fun ω ↦ G (cyclicShiftFin (X ω) r)) (G ∘ X) P P :=
    fun r ↦ ⟨(hG_meas.comp_aemeasurable (hX_shift_meas r)),
      (hG_meas.comp_aemeasurable h_meas), by
        change Measure.map (G ∘ fun ω ↦ cyclicShiftFin (X ω) r) P = Measure.map (G ∘ X) P
        rw [← AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable (hX_shift_meas r),
          h_cyc r, AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable h_meas]⟩
  have hG_int : Integrable (G ∘ X) P := by
    refine hF_int.mono' ((hG_meas.comp_aemeasurable h_meas).aestronglyMeasurable) ?_
    filter_upwards with ω
    dsimp only [Function.comp_def, G]
    by_cases hmem : X ω ∈ S_pos
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (hF_nonneg _)]
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact hF_nonneg _
  have hGr_int : ∀ r : Fin n, Integrable (fun ω ↦ G (cyclicShiftFin (X ω) r)) P :=
    fun r ↦ (hG_ident r).integrable_iff.mpr hG_int
  have hGr_eq : ∀ r : Fin n, ∫ ω, G (cyclicShiftFin (X ω) r) ∂P = ∫ ω, (G ∘ X) ω ∂P :=
    fun r ↦ (hG_ident r).integral_eq
  let R : Ω → ℝ := ({ω | 0 < ∑ i : Fin n, ξ i ω}).indicator
    fun ω ↦ F (X ω) * ((min (∑ i : Fin n, ξ i ω) (n : ℤ) : ℤ) : ℝ)
  have hR_meas : AEStronglyMeasurable R P := by
    have hmin_meas : Measurable (fun x : Fin n → ℤ ↦
        ((min (∑ i : Fin n, x i) (n : ℤ) : ℤ) : ℝ)) :=
      (Measurable.of_discrete (f := fun k : ℤ ↦ ((min k (n : ℤ) : ℤ) : ℝ))).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    have hsum_meas : Measurable (fun x : Fin n → ℤ ↦
        F x * ((min (∑ i : Fin n, x i) (n : ℤ) : ℤ) : ℝ)) :=
      hF_meas.mul hmin_meas
    have hR_eq : R = (S_sum.indicator fun x : Fin n → ℤ ↦
        F x * ((min (∑ i : Fin n, x i) (n : ℤ) : ℤ) : ℝ)) ∘ X := by
      ext ω
      dsimp only [R, Function.comp_def]
      by_cases hmem : 0 < ∑ i : Fin n, ξ i ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | 0 < ∑ i : Fin n, ξ i ω'} from hmem),
          Set.indicator_of_mem (show X ω ∈ S_sum from hmem)]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω' | 0 < ∑ i : Fin n, ξ i ω'} from hmem),
          Set.indicator_of_notMem (show X ω ∉ S_sum from hmem)]
    rw [hR_eq]
    exact ((hsum_meas.indicator hS_sum_meas).comp_aemeasurable h_meas).aestronglyMeasurable
  have hR_int : Integrable R P := by
    refine (hF_int.mul_const (n : ℝ)).mono' hR_meas ?_
    filter_upwards with ω
    dsimp only [R]
    by_cases hsum : 0 < ∑ i : Fin n, ξ i ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | 0 < ∑ i : Fin n, ξ i ω'} from hsum),
        Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hF_nonneg _) (by exact_mod_cast le_min hsum.le (by omega)))]
      refine mul_le_mul_of_nonneg_left ?_ (hF_nonneg _)
      exact_mod_cast min_le_right (∑ i : Fin n, ξ i ω) (n : ℤ)
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | 0 < ∑ i : Fin n, ξ i ω'} from hsum), norm_zero]
      exact mul_nonneg (hF_nonneg _) (Nat.cast_nonneg n)
  have hpt_le : ∀ ω : Ω, (∑ r : Fin n, G (cyclicShiftFin (X ω) r)) ≤ R ω := by
    intro ω
    have hsum_eq : ∑ r : Fin n, G (cyclicShiftFin (X ω) r) =
        F (X ω) * ((Finset.univ.filter fun r : Fin n ↦
          IsStrictPosPrefix (cyclicShiftFin (X ω) r)).card : ℝ) := by
      calc ∑ r : Fin n, G (cyclicShiftFin (X ω) r)
          = ∑ r : Fin n, if IsStrictPosPrefix (cyclicShiftFin (X ω) r) then F (X ω) else 0 := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [G]
              by_cases hr : IsStrictPosPrefix (cyclicShiftFin (X ω) r)
              · rw [Set.indicator_of_mem (show cyclicShiftFin (X ω) r ∈ S_pos from hr),
                  ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot, hF_cyc]
              · rw [Set.indicator_of_notMem (show cyclicShiftFin (X ω) r ∉ S_pos from hr),
                  ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hr]
        _ = F (X ω) * ((Finset.univ.filter fun r : Fin n ↦
              IsStrictPosPrefix (cyclicShiftFin (X ω) r)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]
    dsimp only [R]
    by_cases hsum : 0 < ∑ i : Fin n, ξ i ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | 0 < ∑ i : Fin n, ξ i ω'} from hsum)]
      refine mul_le_mul_of_nonneg_left ?_ (hF_nonneg _)
      have hcard := card_filter_cyclicShiftFin_isStrictPosPrefix_le hn hsum
      have hcard_cast : ((Finset.univ.filter fun r : Fin n ↦
          IsStrictPosPrefix (cyclicShiftFin (X ω) r)).card : ℝ) ≤
            ((min (∑ i : Fin n, ξ i ω).toNat n : ℕ) : ℝ) := by
        exact_mod_cast hcard
      refine hcard_cast.trans_eq ?_
      norm_cast
      omega
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | 0 < ∑ i : Fin n, ξ i ω'} from hsum)]
      have hcard := card_filter_cyclicShiftFin_isStrictPosPrefix_eq_zero hn (not_lt.mp hsum)
      change F (X ω) * ((Finset.univ.filter fun r : Fin n ↦
        IsStrictPosPrefix (cyclicShiftFin (X ω) r)).card : ℝ) ≤ 0
      rw [hcard]
      simp
  have h_sum_int : (n : ℝ) * ∫ ω, (G ∘ X) ω ∂P ≤ ∫ ω, R ω ∂P := by
    calc (n : ℝ) * ∫ ω, (G ∘ X) ω ∂P
        = ∑ _r : Fin n, ∫ ω, (G ∘ X) ω ∂P := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ r : Fin n, ∫ ω, G (cyclicShiftFin (X ω) r) ∂P :=
            Finset.sum_congr rfl fun r _ ↦ (hGr_eq r).symm
      _ = ∫ ω, ∑ r : Fin n, G (cyclicShiftFin (X ω) r) ∂P :=
            (integral_finsetSum Finset.univ fun r _ ↦ hGr_int r).symm
      _ ≤ ∫ ω, R ω ∂P :=
            integral_mono (integrable_finsetSum Finset.univ fun r _ ↦ hGr_int r) hR_int hpt_le
  have hlhs_null : NullMeasurableSet {ω | IsStrictPosPrefix (fun i ↦ ξ i ω)} P :=
    h_meas.nullMeasurableSet_preimage hS_pos_meas
  have hrhs_null : NullMeasurableSet {ω | 0 < ∑ i : Fin n, ξ i ω} P :=
    h_meas.nullMeasurableSet_preimage hS_sum_meas
  have hlhs_eq : ∫ ω in {ω | IsStrictPosPrefix (fun i ↦ ξ i ω)}, F (fun i ↦ ξ i ω) ∂P =
      ∫ ω, (G ∘ X) ω ∂P := by
    rw [← integral_indicator₀ hlhs_null]
    congr 1
  have hrhs_eq : ∫ ω in {ω | 0 < ∑ i : Fin n, ξ i ω},
        F (fun i ↦ ξ i ω) * ((min (∑ i : Fin n, ξ i ω) (n : ℤ) : ℤ) : ℝ) ∂P =
      ∫ ω, R ω ∂P := by
    rw [← integral_indicator₀ hrhs_null]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hlhs_eq, hrhs_eq]
  calc ∫ ω, (G ∘ X) ω ∂P
      = (n : ℝ)⁻¹ * ((n : ℝ) * ∫ ω, (G ∘ X) ω ∂P) := by rw [inv_mul_cancel_left₀ hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∫ ω, R ω ∂P :=
          mul_le_mul_of_nonneg_left h_sum_int (inv_nonneg.mpr hn_pos.le)

end ProbabilisticCyclicLemma

/-! ### 4. Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `![(-1 : ℤ), 1, -1]` has sum `-1`, all coordinates `≥ -1`, and
exactly `1` cyclic shift (`r = 1`, giving `![1, -1, -1]`) satisfying `IsFirstHitNeg · 1`, while
`r = 0` (`![-1, 1, -1]`) fails. -/
theorem cyclicShiftFin_isFirstHitNeg_witness_fin3 :
    let x : Fin 3 → ℤ := ![(-1 : ℤ), 1, -1]
    (∀ i, -1 ≤ x i) ∧ ∑ i : Fin 3, x i = -1 ∧
      (Finset.univ.filter fun r : Fin 3 ↦ IsFirstHitNeg (cyclicShiftFin x r) 1).card = 1 ∧
      IsFirstHitNeg (cyclicShiftFin x 1) 1 ∧ ¬ IsFirstHitNeg (cyclicShiftFin x 0) 1 := by
  intro x
  have hge : ∀ i, -1 ≤ x i := by intro i; fin_cases i <;> decide
  have hsum : ∑ i : Fin 3, x i = -1 := by decide
  refine ⟨hge, hsum, card_filter_cyclicShiftFin_isFirstHitNeg (by omega) hge le_rfl hsum, ?_, ?_⟩
  · decide
  · decide

/-- Positive/negative witness on `Fin 3` for `IsStrictPosPrefix` and
`card_filter_cyclicShiftFin_isStrictPosPrefix_le`: `![(1 : ℤ), 1, -1]` has sum `1`, with `r = 0`
satisfying `IsStrictPosPrefix`, `r = 2` failing, and good-shift count `≤ min 1 3 = 1`. -/
theorem cyclicShiftFin_isStrictPosPrefix_witness_fin3 :
    let x : Fin 3 → ℤ := ![(1 : ℤ), 1, -1]
    0 < ∑ i : Fin 3, x i ∧
      IsStrictPosPrefix (cyclicShiftFin x 0) ∧
      ¬ IsStrictPosPrefix (cyclicShiftFin x 2) ∧
      (Finset.univ.filter fun r : Fin 3 ↦ IsStrictPosPrefix (cyclicShiftFin x r)).card ≤ 1 := by
  intro x
  have hsum : 0 < ∑ i : Fin 3, x i := by decide
  refine ⟨hsum, by decide, by decide, ?_⟩
  exact (card_filter_cyclicShiftFin_isStrictPosPrefix_le (by omega) hsum).trans (by decide)

/-- Sharpness witness for `∀ i, -1 ≤ x i` in `card_filter_cyclicShiftFin_isFirstHitNeg` when
`m = 2`: on `Fin 2`, `x = ![(-2 : ℤ), 0]` satisfies `∑ i, x i = -2`, yet only `1` cyclic shift
(`r = 1`) satisfies `IsFirstHitNeg · 2` (`r = 0` gives `walkPrefixSum · 1 = -2`), whereas
`card = 2` fails. -/
theorem cyclicShiftFin_isFirstHitNeg_sharpness_fin2 :
    let x : Fin 2 → ℤ := ![(-2 : ℤ), 0]
    ∑ i : Fin 2, x i = -2 ∧
      (Finset.univ.filter fun r : Fin 2 ↦ IsFirstHitNeg (cyclicShiftFin x r) 2).card = 1 ∧
      (Finset.univ.filter fun r : Fin 2 ↦ IsFirstHitNeg (cyclicShiftFin x r) 2).card ≠ 2 := by
  intro x
  refine ⟨by decide, by decide, by decide⟩

/-- Complementary witness on `Fin 2`: when `m = 1`, Raney's lemma
(`card_filter_cyclicShiftFin_isFirstHitNeg_one`) holds even without `∀ i, -1 ≤ x i`, as illustrated
by `![(-2 : ℤ), 1]` (`∑ x = -1`, unique shift `r = 1` satisfies `IsFirstHitNeg · 1`). -/
theorem cyclicShiftFin_isFirstHitNeg_one_unbounded_fin2 :
    let x : Fin 2 → ℤ := ![(-2 : ℤ), 1]
    ∑ i : Fin 2, x i = -1 ∧
      (Finset.univ.filter fun r : Fin 2 ↦ IsFirstHitNeg (cyclicShiftFin x r) 1).card = 1 ∧
      IsFirstHitNeg (cyclicShiftFin x 1) 1 := by
  intro x
  have hsum : ∑ i : Fin 2, x i = -1 := by decide
  refine ⟨hsum, card_filter_cyclicShiftFin_isFirstHitNeg_one (by omega) hsum, by decide⟩

end Witnesses

end ProbabilityTheory
