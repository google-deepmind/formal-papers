module

public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs

import PaperLib.Combinatorics.Additive.PartitionRank.DiagonalRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Tensor Slice Rank and the `k`-Coloured Sum-Free Theorem

This module bridges order-`k` tensor slice rank (`HasMultiSliceRankLe`, `multiSliceRank`) to
`PaperLib.Function.HasSliceRankLe` / `PaperLib.Function.sliceRank` and Tao's diagonal theorem
(`PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card`), establishes analytic bounds on the
`k`-coloured sum-free constant `multicolorSumFreeConst` and the Sauermann–Zakharov repetition
constant `multicolorRepetitionConst`, and proves the Lovász–Sauermann / Tao `k`-coloured sum-free
theorem in `Fin n → ZMod p`:

1. **Order-`k` Tensor Slice Rank (`HasMultiSliceRankLe`, `multiSliceRank`)**:
   - `HasMultiSliceRankLe T r` and `multiSliceRank hk T` delegate to
     `PaperLib.Function.HasSliceRankLe` and `PaperLib.Function.sliceRank`, with characterizations
     `hasMultiSliceRankLe_def`, `hasMultiSliceRankLe_iff_restrict`, monotonicity, closure under `0`,
     `+`, scalar multiples, and finite sums, and the coordinate-slice bound
     `hasMultiSliceRankLe_card`.
   - `HasMultiSliceRankLe.diag_card_le` and `multiSliceRank_diag_eq_card` deduce the diagonal
     `k`-tensor lower bound from `PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card`.
2. **`k`-Coloured Sum-Free and Repetition Constants (`multicolorSumFreeConst`,
   `multicolorRepetitionConst`)**:
   - `multicolorSumFreeConst p k` is the infimum over `γ ∈ (0, 1)` of
     `(∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))`. We establish `BddBelow`,
     the evaluation upper bound `multicolorSumFreeConst_le_of_mem_Ioo`, `1 ≤ multicolorSumFreeConst`
     for `2 ≤ p` and `1 ≤ k` (`one_le_multicolorSumFreeConst`), the strict saving
     `multicolorSumFreeConst p k < p` for `2 ≤ p` and `3 ≤ k` (`multicolorSumFreeConst_lt_of_ge`,
     specialized to primes in `multicolorSumFreeConst_lt_prime`), and the sharp boundary equality
     `multicolorSumFreeConst 2 2 = 2`.
   - `multicolorRepetitionConst lam` is the infimum over `γ ∈ (0, 1)` of
     `1 / ((1 - γ) * γ ^ (1 / lam))`. For `0 < lam ≤ 1` we prove
     `4 ≤ multicolorRepetitionConst lam` (`four_le_multicolorRepetitionConst`, with equality at
     `lam = 1`) and the Sauermann–Zakharov comparison
     `multicolorSumFreeConst p k ≤ multicolorRepetitionConst lam` whenever
     `((p - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / lam` (`multicolorSumFreeConst_le_inv_one_sub_mul_rpow`).
3. **Lovász–Sauermann / Tao `k`-Coloured Sum-Free Theorem
   (`ZMod.card_le_multicolorSumFreeConst_pow_of_diag_zeroSum`)**:
   - Expanding `∏ r : Fin n, (1 - (∑ s : Fin k, x (j s) s r) ^ (p - 1))` via
     `MvPolynomial (Fin k) (ZMod p)` and pigeonholing coordinate degree sums into `k` buckets of
     size at most `(p - 1) * n / k` yields
     `Fintype.card J ≤ k * multicolorMonomialCount p k n`.
   - A real Chernoff bound (`multicolorMonomialCount_le_multicolorSumFreeConst_pow`) bounds
     `multicolorMonomialCount p k n` by `(multicolorSumFreeConst p k) ^ n`, and applying the bound
     to `m`-fold tensor concatenations in `Fin (m * n) → ZMod p` as `m → ∞` eliminates the factor
     `k`, proving `(Fintype.card J : ℝ) ≤ (multicolorSumFreeConst p k) ^ n` for all `2 ≤ k`.
4. **Non-Vacuity and Sharpness Witnesses**:
   - Concrete `k = 4` diagonal tensor witness on `Fin 2` (`multiSliceRank = 2`, no rank-`1`
     decomposition) and concrete `k = 3` and `k = 4` diagonal zero-sum witnesses over `ZMod 3` and
     `ZMod 5`.

## Main declarations

* `HasMultiSliceRankLe`, `hasMultiSliceRankLe_def`, `hasMultiSliceRankLe_iff_restrict`,
  `HasMultiSliceRankLe.mono`, `hasMultiSliceRankLe_zero`, `HasMultiSliceRankLe.add`,
  `HasMultiSliceRankLe.smul`, `hasMultiSliceRankLe_sum`, `hasMultiSliceRankLe_card`:
  order-`k` tensor slice-rank predicate and closure properties.
* `HasMultiSliceRankLe.diag_card_le`, `multiSliceRank`, `multiSliceRank_def`,
  `hasMultiSliceRankLe_multiSliceRank`, `multiSliceRank_le_iff`, `le_multiSliceRank_iff`,
  `multiSliceRank_le_card`, `multiSliceRank_diag_eq_card`:
  Tao's diagonal `k`-tensor slice-rank lemma and minimum slice rank.
* `multicolorSumFreeConst`, `multicolorSumFreeConst_def`, `bddBelow_multicolorSumFreeSet`,
  `multicolorSumFreeConst_nonneg`, `multicolorSumFreeConst_le_of_mem_Ioo`,
  `one_le_multicolorSumFreeConst`, `multicolorSumFreeConst_lt_of_ge`,
  `multicolorSumFreeConst_lt_prime`, `multicolorSumFreeConst_two_two`:
  `k`-coloured sum-free constant and sharp analytic bounds.
* `multicolorRepetitionConst`, `multicolorRepetitionConst_def`,
  `bddBelow_multicolorRepetitionSet`, `multicolorRepetitionConst_le_of_mem_Ioo`,
  `four_le_multicolorRepetitionConst`, `multicolorRepetitionConst_one`,
  `multicolorSumFreeConst_le_inv_one_sub_mul_rpow`:
  Sauermann–Zakharov repetition constant and comparison bound.
* `multicolorMonomialCount`, `multicolorMonomialCount_def`, `multicolorZeroSumTensor`,
  `hasMultiSliceRankLe_multicolorZeroSumTensor`,
  `ZMod.card_le_mul_multicolorMonomialCount_of_diag_zeroSum`,
  `multicolorMonomialCount_le_multicolorSumFreeConst_pow`,
  `ZMod.card_le_multicolorSumFreeConst_pow_of_diag_zeroSum`:
  monomial count, slice-rank bound, Chernoff bound, and tensor-power `k`-coloured sum-free theorem.
* `hasMultiSliceRankLe_diag_finFour_finTwo`, `not_hasMultiSliceRankLe_diag_finFour_finTwo_one`,
  `multiSliceRank_diag_finFour_finTwo`, `ZMod.exists_diag_zeroSum_four_zmod5`,
  `ZMod.exists_diag_zeroSum_three_zmod3`:
  concrete non-vacuity and sharpness witnesses.

## References

* Lisa Sauermann, Dmitrii Zakharov, *On the Erd\H{o}s--Ginzburg--Ziv Problem in large
  dimension*, arXiv:2302.14737 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Order-`k` Tensor Slice Rank and Tao's Diagonal Lemma -/

section MultiSliceRank

/-- An order-`k` tensor `T : (Fin k → I) → K` over a commutative semiring `K` has *slice rank at
most `r`* if it can be written as a sum of `s ≤ r` tensor slices. -/
@[expose]
def HasMultiSliceRankLe {k : ℕ} {I K : Type*} [CommSemiring K]
    (T : (Fin k → I) → K) (r : ℕ) : Prop :=
  PaperLib.Function.HasSliceRankLe T r

/-- Equivalent characterization of `HasMultiSliceRankLe` where each complementary factor `g a` is
given directly on restricted tuples `{i : Fin k // i ≠ c a} → I`. -/
theorem hasMultiSliceRankLe_iff_restrict {k : ℕ} {I K : Type*} [CommSemiring K]
    (T : (Fin k → I) → K) (r : ℕ) :
    HasMultiSliceRankLe T r ↔
      ∃ s ≤ r, ∃ (c : Fin s → Fin k) (f : Fin s → I → K)
        (g : ∀ a : Fin s, ({i : Fin k // i ≠ c a} → I) → K),
        ∀ x : Fin k → I,
          T x = ∑ a : Fin s, f a (x (c a)) * g a (fun i ↦ x i.val) := by
  constructor
  · rintro ⟨s, S, hsr, hS, hT⟩
    have hslice : ∀ a : Fin s, ∃ (ca : Fin k) (fa : I → K)
        (ga : ({i : Fin k // i ≠ ca} → I) → K),
        ∀ x : Fin k → I, S a x = fa (x ca) * ga (fun i ↦ x i.val) := fun a ↦ hS a
    choose c f g hfg using hslice
    refine ⟨s, hsr, c, f, g, fun x ↦ ?_⟩
    have hTx := congrFun hT x
    simp only [Finset.sum_apply] at hTx
    change T x = ∑ a : Fin s, S a x at hTx
    rw [hTx]
    exact Finset.sum_congr rfl fun a _ ↦ hfg a x
  · rintro ⟨s, hsr, c, f, g, hT⟩
    refine ⟨s, fun a x ↦ f a (x (c a)) * g a (fun i ↦ x i.val), hsr,
      fun a ↦ ⟨c a, f a, g a, fun _ ↦ rfl⟩, funext fun x ↦ ?_⟩
    simpa using hT x

/-- Definitional unfolding of `HasMultiSliceRankLe`. -/
theorem hasMultiSliceRankLe_def {k : ℕ} {I K : Type*} [CommSemiring K]
    (T : (Fin k → I) → K) (r : ℕ) :
    HasMultiSliceRankLe T r ↔
      ∃ s ≤ r, ∃ (c : Fin s → Fin k) (f : Fin s → I → K) (g : Fin s → (Fin k → I) → K),
        (∀ a : Fin s, ∀ x y : Fin k → I, (∀ i ≠ c a, x i = y i) → g a x = g a y) ∧
        ∀ x : Fin k → I, T x = ∑ a : Fin s, f a (x (c a)) * g a x := by
  classical
  rw [hasMultiSliceRankLe_iff_restrict]
  constructor
  · rintro ⟨s, hsr, c, f, g, hT⟩
    refine ⟨s, hsr, c, f, fun a x ↦ g a (fun i ↦ x i.val), fun a x y hxy ↦ ?_, hT⟩
    exact congrArg (g a) (funext fun i ↦ hxy i.val i.property)
  · rintro ⟨s, hsr, c, f, g, hg_indep, hT⟩
    by_cases hI : Nonempty I
    · obtain ⟨i₀⟩ := hI
      refine ⟨s, hsr, c, f,
        fun a u ↦ g a (fun i ↦ if hi : i ≠ c a then u ⟨i, hi⟩ else i₀), fun x ↦ ?_⟩
      rw [hT x]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg (f a (x (c a)) * ·) ?_
      exact hg_indep a x _ fun i hi ↦ by simp [hi]
    · refine ⟨0, Nat.zero_le r, Fin.elim0, Fin.elim0, fun a ↦ a.elim0, fun x ↦ ?_⟩
      by_cases hk : k = 0
      · subst hk
        have hs0 : s = 0 := by
          by_contra hs_ne
          exact Fin.elim0 (c ⟨0, Nat.pos_of_ne_zero hs_ne⟩)
        subst hs0
        simp [hT x]
      · exact False.elim (hI ⟨x ⟨0, Nat.pos_of_ne_zero hk⟩⟩)

/-- Monotonicity of `HasMultiSliceRankLe` in the rank bound `r`. -/
theorem HasMultiSliceRankLe.mono {k : ℕ} {I K : Type*} [CommSemiring K]
    {T : (Fin k → I) → K} {r₁ r₂ : ℕ} (h : HasMultiSliceRankLe T r₁) (hle : r₁ ≤ r₂) :
    HasMultiSliceRankLe T r₂ :=
  PaperLib.Function.HasSliceRankLe.mono h hle

/-- The zero `k`-tensor has slice rank `0`. -/
@[simp]
theorem hasMultiSliceRankLe_zero {k : ℕ} {I K : Type*} [CommSemiring K] (r : ℕ) :
    HasMultiSliceRankLe (0 : (Fin k → I) → K) r :=
  (PaperLib.Function.hasSliceRankLe_zero_iff.mpr rfl).mono (Nat.zero_le r)

/-- Scalar multiples preserve `HasMultiSliceRankLe`. -/
theorem HasMultiSliceRankLe.smul {k : ℕ} {I K : Type*} [CommSemiring K]
    {T : (Fin k → I) → K} {r : ℕ} (a₀ : K) (h : HasMultiSliceRankLe T r) :
    HasMultiSliceRankLe (a₀ • T) r := by
  rw [hasMultiSliceRankLe_iff_restrict] at h ⊢
  rcases h with ⟨s, hsr, c, f, g, hT⟩
  refine ⟨s, hsr, c, fun a x ↦ a₀ * f a x, g, fun x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hT x, Finset.mul_sum, mul_assoc]

/-- Subadditivity of `HasMultiSliceRankLe` under tensor addition. -/
theorem HasMultiSliceRankLe.add {k : ℕ} {I K : Type*} [CommSemiring K]
    {T₁ T₂ : (Fin k → I) → K} {r₁ r₂ : ℕ}
    (h₁ : HasMultiSliceRankLe T₁ r₁) (h₂ : HasMultiSliceRankLe T₂ r₂) :
    HasMultiSliceRankLe (T₁ + T₂) (r₁ + r₂) :=
  PaperLib.Function.HasSliceRankLe.add h₁ h₂

/-- Subadditivity of `HasMultiSliceRankLe` across finite sums. -/
theorem hasMultiSliceRankLe_sum {k : ℕ} {I K α : Type*} [CommSemiring K]
    (S : Finset α) (T : α → (Fin k → I) → K) (r : α → ℕ)
    (h : ∀ a ∈ S, HasMultiSliceRankLe (T a) (r a)) :
    HasMultiSliceRankLe (∑ a ∈ S, T a) (∑ a ∈ S, r a) :=
  PaperLib.Function.hasSliceRankLe_sum S h

/-- When `1 ≤ k`, every order-`k` tensor on a finite index set `I` has slice rank at most
`Fintype.card I` by slicing along coordinate `0`. -/
theorem hasMultiSliceRankLe_card {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (hk : 1 ≤ k) (T : (Fin k → I) → K) :
    HasMultiSliceRankLe T (Fintype.card I) := by
  classical
  rw [hasMultiSliceRankLe_def]
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let i₀ : Fin k := ⟨0, hk⟩
  refine ⟨Fintype.card I, le_rfl, fun _ ↦ i₀,
    fun a u ↦ if e a = u then 1 else 0,
    fun a x ↦ T (Function.update x i₀ (e a)),
    fun a x y hxy ↦ ?_, fun x ↦ ?_⟩
  · refine congrArg T (funext fun i ↦ ?_)
    by_cases hi : i = i₀
    · rw [hi, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, hxy i hi]
  · rw [Finset.sum_eq_single (e.symm (x i₀))]
    · simp
    · intro a _ hne
      have hne' : e a ≠ x i₀ := fun h ↦ hne (by rw [← h]; simp)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- **Tao's Diagonal `k`-Tensor Slice-Rank Lemma**: over any field `K` and finite index type `I`,
for `2 ≤ k`, if `T : (Fin k → I) → K` is nonzero on the main diagonal (`T (fun _ ↦ x) ≠ 0`) and
vanishes off the main diagonal (`T j ≠ 0 → ∀ a b, j a = j b`), then every slice-rank upper bound
`r` satisfies `Fintype.card I ≤ r`. -/
theorem HasMultiSliceRankLe.diag_card_le {k : ℕ} {I K : Type*} [Field K] [Fintype I]
    (hk : 2 ≤ k) {T : (Fin k → I) → K} {r : ℕ}
    (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ j : Fin k → I, T j ≠ 0 → ∀ a b : Fin k, j a = j b)
    (hr : HasMultiSliceRankLe T r) :
    Fintype.card I ≤ r :=
  (PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card (by simpa using hk)
    ⟨hdiag, hoff⟩).symm.trans_le (PaperLib.Function.HasSliceRankLe.sliceRank_le hr)

/-- **Minimum Slice Rank of an Order-`k` Tensor**: for `1 ≤ k` and a finite index type `I`, the
least `r : ℕ` such that `HasMultiSliceRankLe T r`. -/
noncomputable def multiSliceRank {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (_hk : 1 ≤ k) (T : (Fin k → I) → K) : ℕ :=
  min (PaperLib.Function.sliceRank T) (Fintype.card I)

private theorem multiSliceRank_eq_sliceRank {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (hk : 1 ≤ k) (T : (Fin k → I) → K) :
    multiSliceRank hk T = PaperLib.Function.sliceRank T :=
  Nat.min_eq_left (PaperLib.Function.HasSliceRankLe.sliceRank_le (hasMultiSliceRankLe_card hk T))

/-- Definitional unfolding of `multiSliceRank`. -/
theorem multiSliceRank_def {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (hk : 1 ≤ k) (T : (Fin k → I) → K) :
    multiSliceRank hk T =
      @Nat.find _ (Classical.decPred _) ⟨Fintype.card I, hasMultiSliceRankLe_card hk T⟩ := by
  classical
  have hex : ∃ n, HasMultiSliceRankLe T n := ⟨Fintype.card I, hasMultiSliceRankLe_card hk T⟩
  have hex_mem : {r : ℕ | PaperLib.Function.HasSliceRankLe T r}.Nonempty := hex
  rw [multiSliceRank_eq_sliceRank, PaperLib.Function.sliceRank_def]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le (@Nat.find_spec _ (Classical.decPred _) hex)
  · exact @Nat.find_min' _ (Classical.decPred _) hex _ (Nat.sInf_mem hex_mem)

/-- Every finite order-`k` tensor (`1 ≤ k`) admits a slice decomposition of size
`multiSliceRank hk T`. -/
theorem hasMultiSliceRankLe_multiSliceRank {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (hk : 1 ≤ k) (T : (Fin k → I) → K) :
    HasMultiSliceRankLe T (multiSliceRank hk T) := by
  rw [multiSliceRank_eq_sliceRank, PaperLib.Function.sliceRank_def]
  exact Nat.sInf_mem (s := {r : ℕ | PaperLib.Function.HasSliceRankLe T r})
    ⟨Fintype.card I, hasMultiSliceRankLe_card hk T⟩

@[simp, grind =]
theorem multiSliceRank_le_iff {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (hk : 1 ≤ k) (T : (Fin k → I) → K) (r : ℕ) :
    multiSliceRank hk T ≤ r ↔ HasMultiSliceRankLe T r :=
  ⟨fun hle ↦ (hasMultiSliceRankLe_multiSliceRank hk T).mono hle,
    fun hr ↦ (PaperLib.Function.HasSliceRankLe.sliceRank_le hr).trans' (Nat.min_le_left _ _)⟩

/-- Lower-bound characterization of `multiSliceRank`. -/
theorem le_multiSliceRank_iff {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (hk : 1 ≤ k) (T : (Fin k → I) → K) (r : ℕ) :
    r ≤ multiSliceRank hk T ↔ ∀ s < r, ¬ HasMultiSliceRankLe T s := by
  classical
  simpa only [multiSliceRank_def] using
    @Nat.le_find_iff (HasMultiSliceRankLe T) (Classical.decPred _)
      ⟨Fintype.card I, hasMultiSliceRankLe_card hk T⟩ r

/-- `multiSliceRank hk T` never exceeds `Fintype.card I`. -/
theorem multiSliceRank_le_card {k : ℕ} {I K : Type*} [CommSemiring K] [Fintype I]
    (hk : 1 ≤ k) (T : (Fin k → I) → K) :
    multiSliceRank hk T ≤ Fintype.card I :=
  (multiSliceRank_le_iff hk T _).mpr (hasMultiSliceRankLe_card hk T)

/-- Over any field `K` and finite index type `I`, every diagonal order-`k` tensor (`2 ≤ k`) has
slice rank equal to `Fintype.card I`. -/
theorem multiSliceRank_diag_eq_card {k : ℕ} {I K : Type*} [Field K] [Fintype I]
    (hk : 2 ≤ k) {T : (Fin k → I) → K}
    (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ j : Fin k → I, T j ≠ 0 → ∀ a b : Fin k, j a = j b) :
    multiSliceRank (by omega : 1 ≤ k) T = Fintype.card I := by
  rw [multiSliceRank_eq_sliceRank]
  exact PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card (by simpa using hk) ⟨hdiag, hoff⟩

end MultiSliceRank

/-! ### 2. The `k`-Coloured Sum-Free and Repetition Constants -/

section MulticolorConstants

/-- The **`k`-Coloured Sum-Free Constant** `Γ_{p, k}`, defined as the infimum over `γ ∈ (0, 1)` of
`(∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))`. -/
@[expose]
noncomputable def multicolorSumFreeConst (p k : ℕ) : ℝ :=
  sInf ((fun γ : ℝ ↦
    (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))) '' Set.Ioo 0 1)

/-- Definitional unfolding of `multicolorSumFreeConst`. -/
theorem multicolorSumFreeConst_def (p k : ℕ) :
    multicolorSumFreeConst p k =
      sInf ((fun γ : ℝ ↦
        (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))) '' Set.Ioo 0 1) :=
  rfl

/-- The defining image set of `multicolorSumFreeConst p k` is bounded below by `0`. -/
theorem bddBelow_multicolorSumFreeSet (p k : ℕ) :
    BddBelow ((fun γ : ℝ ↦
      (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))) '' Set.Ioo 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ_pos : 0 < γ := hγ.1
  have hnum : 0 ≤ ∑ i ∈ Finset.range p, γ ^ i :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg hγ_pos.le i
  have hden : 0 < γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hγ_pos _
  exact div_nonneg hnum hden.le

private lemma le_multicolorSumFreeConst_of_forall {p k : ℕ} {c : ℝ}
    (hc : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      c ≤ (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))) :
    c ≤ multicolorSumFreeConst p k := by
  rw [multicolorSumFreeConst_def]
  refine le_csInf ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hc γ hγ

/-- `multicolorSumFreeConst p k` is always nonnegative. -/
theorem multicolorSumFreeConst_nonneg (p k : ℕ) : 0 ≤ multicolorSumFreeConst p k :=
  le_multicolorSumFreeConst_of_forall fun _ hγ ↦
    div_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg hγ.1.le i)
      (Real.rpow_pos_of_pos hγ.1 _).le

/-- Evaluating at any `γ ∈ (0, 1)` bounds `multicolorSumFreeConst p k` from above. -/
theorem multicolorSumFreeConst_le_of_mem_Ioo (p k : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    multicolorSumFreeConst p k ≤
      (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ)) :=
  csInf_le (bddBelow_multicolorSumFreeSet p k) ⟨γ, hγ, rfl⟩

/-- When `2 ≤ p` and `1 ≤ k`, `1 ≤ multicolorSumFreeConst p k`. -/
theorem one_le_multicolorSumFreeConst {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    1 ≤ multicolorSumFreeConst p k := by
  refine le_multicolorSumFreeConst_of_forall fun γ ⟨hγ0, hγ1⟩ ↦ ?_
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hexp_pos : 0 < ((p - 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ p - 1 := by omega
      exact_mod_cast this
    exact div_pos hp1 hk_pos
  have hden_pos : 0 < γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hγ0 _
  have hden_le : γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
    Real.rpow_le_one hγ0.le hγ1.le hexp_pos.le
  have hnum_ge : 1 ≤ ∑ i ∈ Finset.range p, γ ^ i := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    calc (1 : ℝ) = γ ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range p, γ ^ i :=
        Finset.single_le_sum (fun i _ ↦ pow_nonneg hγ0.le i) h0
  exact (one_le_div hden_pos).mpr (hden_le.trans hnum_ge)

/-- Strict exponential saving: for every `2 ≤ p` and `3 ≤ k`,
`multicolorSumFreeConst p k < (p : ℝ)`. -/
theorem multicolorSumFreeConst_lt_of_ge {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k) :
    multicolorSumFreeConst p k < (p : ℝ) := by
  let a : ℝ := ((p - 1 : ℕ) : ℝ) / (k : ℝ)
  let F : ℝ → ℝ := fun γ ↦ (∑ i ∈ Finset.range p, γ ^ i) - (p : ℝ) * γ ^ a
  have hF1 : F 1 = 0 := by
    simp [F]
  have hsum_deriv : HasDerivAt (fun γ : ℝ ↦ ∑ i ∈ Finset.range p, γ ^ i)
      (∑ i ∈ Finset.range p, (i : ℝ) * (1 : ℝ) ^ (i - 1)) 1 := by
    have hS : ∀ S : Finset ℕ, HasDerivAt (fun γ : ℝ ↦ ∑ i ∈ S, γ ^ i)
        (∑ i ∈ S, (i : ℝ) * (1 : ℝ) ^ (i - 1)) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hasDerivAt_const]
      | insert i S hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hasDerivAt_pow i (1 : ℝ)).add ih
    exact hS (Finset.range p)
  have hsum_val : (∑ i ∈ Finset.range p, (i : ℝ) * (1 : ℝ) ^ (i - 1)) =
      (p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2 := by
    have h1 : (∑ i ∈ Finset.range p, (i : ℝ) * (1 : ℝ) ^ (i - 1)) =
        ((∑ i ∈ Finset.range p, i : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [h1]
    have hgauss := Finset.sum_range_id_mul_two p
    have hcast : ((∑ i ∈ Finset.range p, i : ℕ) : ℝ) * 2 =
        (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hgauss
    linarith
  rw [hsum_val] at hsum_deriv
  have hg_deriv : HasDerivAt (fun γ : ℝ ↦ (p : ℝ) * γ ^ a) ((p : ℝ) * a) 1 := by
    have hrpow := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := a) (Or.inl one_ne_zero)
    simpa using hrpow.const_mul (p : ℝ)
  have hF_deriv : HasDerivAt F ((p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2 - (p : ℝ) * a) 1 :=
    hsum_deriv.sub hg_deriv
  have hderiv_pos : 0 < (p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2 - (p : ℝ) * a := by
    have hp_pos : (0 : ℝ) < p := by positivity
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ p - 1 := by omega
      exact_mod_cast this
    have hk_ge3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have ha_lt : a < ((p - 1 : ℕ) : ℝ) / 2 := by
      simp only [a]
      rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    nlinarith
  have htend := hF_deriv.tendsto_slope_zero_left
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      0 < t⁻¹ • (F (1 + t) - F 1) :=
    htend.eventually (lt_mem_nhds hderiv_pos)
  have hIoo_mem : Set.Ioo (-1 : ℝ) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioi (-1 : ℝ), isOpen_Ioi, by norm_num, fun x hx ↦ ⟨hx.1, hx.2⟩⟩
  obtain ⟨t, ht_slope, ht_mem⟩ := (hev.and hIoo_mem).exists
  have ht_neg : t < 0 := ht_mem.2
  have ht_gt : -1 < t := ht_mem.1
  let γ : ℝ := 1 + t
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hFγ_neg : F γ < 0 := by
    rw [hF1, sub_zero, smul_eq_mul] at ht_slope
    have ht_inv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_neg
    by_contra hge
    push Not at hge
    have : t⁻¹ * F γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht_inv_neg.le hge
    linarith
  have hratio_lt : (∑ i ∈ Finset.range p, γ ^ i) / γ ^ a < (p : ℝ) := by
    have hden_pos : 0 < γ ^ a := Real.rpow_pos_of_pos hγ_mem.1 a
    rw [div_lt_iff₀ hden_pos]
    have : (∑ i ∈ Finset.range p, γ ^ i) - (p : ℝ) * γ ^ a < 0 := hFγ_neg
    linarith
  exact (multicolorSumFreeConst_le_of_mem_Ioo p k hγ_mem).trans_lt hratio_lt

/-- For every prime `p` and `3 ≤ k`, `multicolorSumFreeConst p k < (p : ℝ)`. -/
theorem multicolorSumFreeConst_lt_prime {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    multicolorSumFreeConst p k < (p : ℝ) :=
  multicolorSumFreeConst_lt_of_ge hp.two_le hk

/-- Sharpness of `3 ≤ k` in `multicolorSumFreeConst_lt_prime`: at `p = 2, k = 2`,
`multicolorSumFreeConst 2 2 = 2`. -/
theorem multicolorSumFreeConst_two_two : multicolorSumFreeConst 2 2 = 2 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    let δ : ℝ := multicolorSumFreeConst 2 2 - 2
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    let u : ℝ := 1 - min (1 / 2) (δ / 4)
    have hu_ge_half : 1 / 2 ≤ u := by
      have : min (1 / 2 : ℝ) (δ / 4) ≤ 1 / 2 := min_le_left _ _
      linarith
    have hu_lt1 : u < 1 := by
      have : 0 < min (1 / 2 : ℝ) (δ / 4) := lt_min (by norm_num) (by positivity)
      linarith
    let γ : ℝ := u ^ 2
    have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    have hrpow : γ ^ (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = u := by
      have hexp : ((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [hexp]
      have hu0 : 0 ≤ u := by linarith
      calc (u ^ 2) ^ (1 / 2 : ℝ)
          = (u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by norm_cast
        _ = u ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hu0 2 (1 / 2)).symm
        _ = u := by norm_num
    have hval : (∑ i ∈ Finset.range 2, γ ^ i) / γ ^ (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) =
        2 + (1 - u) ^ 2 / u := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hrpow]
      have hu_ne : u ≠ 0 := by linarith
      field_simp [γ]
      ring
    have herr_lt : (1 - u) ^ 2 / u < δ := by
      have h1u_eq : 1 - u = min (1 / 2) (δ / 4) := by simp [u]
      have h1u_le : 1 - u ≤ δ / 4 := h1u_eq ▸ min_le_right _ _
      have h1u_le_half : 1 - u ≤ 1 / 2 := h1u_eq ▸ min_le_left _ _
      have h1u_nonneg : 0 ≤ 1 - u := by linarith
      have hu0 : 0 < u := by linarith
      rw [div_lt_iff₀ hu0]
      nlinarith
    have hle := multicolorSumFreeConst_le_of_mem_Ioo 2 2 hγ_mem
    rw [hval] at hle
    linarith
  · refine le_multicolorSumFreeConst_of_forall fun γ ⟨hγ0, _⟩ ↦ ?_
    have hexp : ((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hexp]
    let u : ℝ := γ ^ (1 / 2 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hγ0 _
    have hu_sq : u ^ 2 = γ := by
      calc (γ ^ (1 / 2 : ℝ)) ^ 2
          = (γ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by norm_cast
        _ = γ ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul hγ0.le _ _).symm
        _ = γ := by norm_num
    change 2 ≤ (1 + γ) / u
    rw [← hu_sq, le_div_iff₀ hu_pos]
    nlinarith [sq_nonneg (u - 1)]

/-- The **Sauermann–Zakharov Repetition Constant** `R(λ)`, defined as the infimum over
`γ ∈ (0, 1)` of `1 / ((1 - γ) * γ ^ (1 / lam))`. -/
@[expose]
noncomputable def multicolorRepetitionConst (lam : ℝ) : ℝ :=
  sInf ((fun γ : ℝ ↦ 1 / ((1 - γ) * γ ^ (1 / lam))) '' Set.Ioo 0 1)

/-- Definitional unfolding of `multicolorRepetitionConst`. -/
theorem multicolorRepetitionConst_def (lam : ℝ) :
    multicolorRepetitionConst lam =
      sInf ((fun γ : ℝ ↦ 1 / ((1 - γ) * γ ^ (1 / lam))) '' Set.Ioo 0 1) :=
  rfl

/-- The defining image set of `multicolorRepetitionConst lam` is bounded below by `0`. -/
theorem bddBelow_multicolorRepetitionSet (lam : ℝ) :
    BddBelow ((fun γ : ℝ ↦ 1 / ((1 - γ) * γ ^ (1 / lam))) '' Set.Ioo 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
  have h2 : 0 < γ ^ (1 / lam) := Real.rpow_pos_of_pos hγ0 _
  positivity

private lemma le_multicolorRepetitionConst_of_forall {lam c : ℝ}
    (hc : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, c ≤ 1 / ((1 - γ) * γ ^ (1 / lam))) :
    c ≤ multicolorRepetitionConst lam := by
  rw [multicolorRepetitionConst_def]
  refine le_csInf ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hc γ hγ

/-- Evaluating at any `γ ∈ (0, 1)` bounds `multicolorRepetitionConst lam` from above. -/
theorem multicolorRepetitionConst_le_of_mem_Ioo (lam : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    multicolorRepetitionConst lam ≤ 1 / ((1 - γ) * γ ^ (1 / lam)) :=
  csInf_le (bddBelow_multicolorRepetitionSet lam) ⟨γ, hγ, rfl⟩

/-- For `0 < lam ≤ 1`, `4 ≤ multicolorRepetitionConst lam`. -/
theorem four_le_multicolorRepetitionConst {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    4 ≤ multicolorRepetitionConst lam := by
  refine le_multicolorRepetitionConst_of_forall fun γ ⟨hγ0, hγ1⟩ ↦ ?_
  have h1_sub_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hrpow_pos : 0 < γ ^ (1 / lam) := Real.rpow_pos_of_pos hγ0 _
  have hexp_ge_one : 1 ≤ 1 / lam := (one_le_div hlam_pos).mpr hlam_le
  have hrpow_le_self : γ ^ (1 / lam) ≤ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hexp_ge_one
  have hprod_le : (1 - γ) * γ ^ (1 / lam) ≤ 1 / 4 := by
    have h1 : (1 - γ) * γ ^ (1 / lam) ≤ (1 - γ) * γ :=
      mul_le_mul_of_nonneg_left hrpow_le_self h1_sub_pos.le
    have h2 : (1 - γ) * γ ≤ 1 / 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
    exact h1.trans h2
  rw [le_div_iff₀ (mul_pos h1_sub_pos hrpow_pos)]
  linarith

/-- At `lam = 1`, `multicolorRepetitionConst 1 = 4` (attained at `γ = 1 / 2`). -/
theorem multicolorRepetitionConst_one : multicolorRepetitionConst 1 = 4 := by
  apply le_antisymm
  · have hle := multicolorRepetitionConst_le_of_mem_Ioo 1
      (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at hle
    exact hle
  · exact four_le_multicolorRepetitionConst zero_lt_one le_rfl

/-- **Sauermann–Zakharov Bound**: whenever `((p - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / lam`, one has
`multicolorSumFreeConst p k ≤ multicolorRepetitionConst lam`. -/
theorem multicolorSumFreeConst_le_inv_one_sub_mul_rpow {p k : ℕ} {lam : ℝ}
    (hle_exp : ((p - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / lam) :
    multicolorSumFreeConst p k ≤ multicolorRepetitionConst lam := by
  refine le_multicolorRepetitionConst_of_forall fun γ ⟨hγ0, hγ1⟩ ↦ ?_
  refine (multicolorSumFreeConst_le_of_mem_Ioo p k ⟨hγ0, hγ1⟩).trans ?_
  have h1_sub_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsum_le : ∑ i ∈ Finset.range p, γ ^ i ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀ h1_sub_pos]
    have hgs := geom_sum_mul_neg γ p
    have hgp_nonneg : 0 ≤ γ ^ p := pow_nonneg hγ0.le p
    linarith
  have hrpow_le : γ ^ (1 / lam) ≤ γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hle_exp
  have hrpow_lam_pos : 0 < γ ^ (1 / lam) := Real.rpow_pos_of_pos hγ0 _
  calc (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))
      ≤ (1 / (1 - γ)) / γ ^ (1 / lam) :=
        div_le_div₀ (by positivity) hsum_le hrpow_lam_pos hrpow_le
    _ = 1 / ((1 - γ) * γ ^ (1 / lam)) := by rw [div_div]

end MulticolorConstants

/-! ### 3. The Lovász–Sauermann / Tao `k`-Coloured Sum-Free Theorem -/

section MulticolorSumFreeTheorem

/-- Number of multi-indices `α : Fin n → Fin p` whose total coordinate sum is at most
`(p - 1) * n / k`. -/
@[expose]
def multicolorMonomialCount (p k n : ℕ) : ℕ :=
  (Finset.univ.filter fun α : Fin n → Fin p ↦
    (∑ r : Fin n, (α r : ℕ)) ≤ (p - 1) * n / k).card

/-- Definitional unfolding of `multicolorMonomialCount`. -/
theorem multicolorMonomialCount_def (p k n : ℕ) :
    multicolorMonomialCount p k n =
      (Finset.univ.filter fun α : Fin n → Fin p ↦
        (∑ r : Fin n, (α r : ℕ)) ≤ (p - 1) * n / k).card :=
  rfl

@[simp]
theorem multicolorMonomialCount_zero_right (p k : ℕ) :
    multicolorMonomialCount p k 0 = 1 := by
  rw [multicolorMonomialCount_def]
  have hfilt : (Finset.univ.filter fun α : Fin 0 → Fin p ↦
      (∑ r : Fin 0, (α r : ℕ)) ≤ (p - 1) * 0 / k) = Finset.univ := by
    ext α
    simp
  rw [hfilt]
  simp

/-- The zero-sum indicator `k`-tensor over `ZMod p` associated to
`x : J → Fin k → (Fin n → ZMod p)`:
`multicolorZeroSumTensor x j = ∏ r : Fin n, (1 - (∑ s : Fin k, x (j s) s r) ^ (p - 1))`. -/
@[expose]
def multicolorZeroSumTensor {p k n : ℕ} {J : Type*}
    (x : J → Fin k → (Fin n → ZMod p)) (j : Fin k → J) : ZMod p :=
  ∏ r : Fin n, (1 - (∑ s : Fin k, x (j s) s r) ^ (p - 1))

/-- Definitional unfolding of `multicolorZeroSumTensor`. -/
theorem multicolorZeroSumTensor_def {p k n : ℕ} {J : Type*}
    (x : J → Fin k → (Fin n → ZMod p)) :
    multicolorZeroSumTensor x =
      fun j : Fin k → J ↦ ∏ r : Fin n, (1 - (∑ s : Fin k, x (j s) s r) ^ (p - 1)) :=
  rfl

@[simp, grind =]
theorem multicolorZeroSumTensor_apply {p k n : ℕ} {J : Type*}
    (x : J → Fin k → (Fin n → ZMod p)) (j : Fin k → J) :
    multicolorZeroSumTensor x j =
      ∏ r : Fin n, (1 - (∑ s : Fin k, x (j s) s r) ^ (p - 1)) :=
  rfl

private lemma totalDegree_sum_X_le_one (k : ℕ) (R : Type*) [CommSemiring R] :
    (∑ s : Fin k, (MvPolynomial.X s : MvPolynomial (Fin k) R)).totalDegree ≤ 1 := by
  classical
  by_cases hR : Nontrivial R
  · have h : ∀ S : Finset (Fin k),
        (∑ s ∈ S, (MvPolynomial.X s : MvPolynomial (Fin k) R)).totalDegree ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert s S hs ih =>
        rw [Finset.sum_insert hs]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (MvPolynomial.totalDegree_X s).le ih)
    exact h Finset.univ
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have hzero : (∑ s : Fin k, (MvPolynomial.X s : MvPolynomial (Fin k) R)) = 0 :=
      Subsingleton.elim _ _
    simp [hzero]

/-- Polynomial slice-rank upper bound for `multicolorZeroSumTensor x`: whenever `1 ≤ p` and `1 ≤ k`,
`multicolorZeroSumTensor x` has slice rank at most `k * multicolorMonomialCount p k n`. -/
theorem hasMultiSliceRankLe_multicolorZeroSumTensor {p k n : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    {J : Type*} (x : J → Fin k → (Fin n → ZMod p)) :
    HasMultiSliceRankLe (multicolorZeroSumTensor x) (k * multicolorMonomialCount p k n) := by
  classical
  rw [hasMultiSliceRankLe_def]
  let P : MvPolynomial (Fin k) (ZMod p) :=
    1 - (∑ s : Fin k, MvPolynomial.X s) ^ (p - 1)
  have hP_deg : P.totalDegree ≤ p - 1 := by
    have h1 : (1 : MvPolynomial (Fin k) (ZMod p)).totalDegree ≤ p - 1 := by simp
    have hpow : ((∑ s : Fin k, MvPolynomial.X s :
        MvPolynomial (Fin k) (ZMod p)) ^ (p - 1)).totalDegree ≤ p - 1 :=
      (MvPolynomial.totalDegree_pow _ _).trans
        (by simpa using Nat.mul_le_mul_left (p - 1) (totalDegree_sum_X_le_one k (ZMod p)))
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 hpow)
  have hd_sum : ∀ d ∈ P.support, (∑ s : Fin k, d s) ≤ p - 1 := fun d hd ↦ by
    have htd := (MvPolynomial.le_totalDegree hd).trans hP_deg
    have hsum : d.sum (fun _ e ↦ e) = ∑ s : Fin k, d s :=
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
    rwa [← hsum]
  have heval : ∀ u : Fin k → ZMod p,
      (1 : ZMod p) - (∑ s : Fin k, u s) ^ (p - 1) =
        ∑ d ∈ P.support, P.coeff d * ∏ s : Fin k, (u s) ^ (d s) := fun u ↦ by
    have hev : MvPolynomial.eval u P = (1 : ZMod p) - (∑ s : Fin k, u s) ^ (p - 1) := by
      simp [P]
    rw [← hev, MvPolynomial.eval_eq']
  let D := {d : Fin k →₀ ℕ // d ∈ P.support}
  let proj : (Fin n → D) → Fin k → Fin n → Fin p := fun φ s r ↦
    ⟨(φ r).val s, by
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans
        (hd_sum (φ r).val (φ r).property)
      omega⟩
  let degSum : (Fin n → Fin p) → ℕ := fun α ↦ ∑ r : Fin n, (α r : ℕ)
  have hpigeon : ∀ φ : Fin n → D, ∃ s : Fin k, degSum (proj φ s) ≤ (p - 1) * n / k := fun φ ↦ by
    by_contra hall
    push Not at hall
    have hgt : ∀ s : Fin k, (p - 1) * n / k + 1 ≤ degSum (proj φ s) := fun s ↦ hall s
    have hsum_gt : k * ((p - 1) * n / k + 1) ≤ ∑ s : Fin k, degSum (proj φ s) := by
      simpa [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) ↦ hgt s)
    have hsum_le : ∑ s : Fin k, degSum (proj φ s) ≤ (p - 1) * n := by
      simp only [degSum, proj]
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun r _ ↦ hd_sum (φ r).val (φ r).property).trans_eq ?_
      simp [mul_comm]
    have hdiv : k * ((p - 1) * n / k + 1) > (p - 1) * n := by
      have := Nat.div_add_mod ((p - 1) * n) k
      have := Nat.mod_lt ((p - 1) * n) hk
      nlinarith
    omega
  let lowSet : (Fin n → D) → Finset (Fin k) := fun φ ↦
    Finset.univ.filter fun s : Fin k ↦ degSum (proj φ s) ≤ (p - 1) * n / k
  have hlow_ne : ∀ φ : Fin n → D, (lowSet φ).Nonempty := fun φ ↦ by
    obtain ⟨s, hs⟩ := hpigeon φ
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  let minIdx : (Fin n → D) → Fin k := fun φ ↦ (lowSet φ).min' (hlow_ne φ)
  let Mlow : Finset (Fin n → Fin p) :=
    Finset.univ.filter fun α : Fin n → Fin p ↦ degSum α ≤ (p - 1) * n / k
  have hminIdx_mem : ∀ φ : Fin n → D, proj φ (minIdx φ) ∈ Mlow := fun φ ↦ by
    have hm := Finset.min'_mem (lowSet φ) (hlow_ne φ)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
  let ePair : Fin (k * multicolorMonomialCount p k n) ≃ Fin k × {α // α ∈ Mlow} :=
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl _)
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm)
  let mon : Fin k → (Fin n → Fin p) → J → ZMod p := fun s α u ↦
    ∏ r : Fin n, (x u s r) ^ (α r : ℕ)
  let cProd : (Fin n → D) → ZMod p := fun φ ↦ ∏ r : Fin n, P.coeff (φ r).val
  let Ω : Finset (Fin n → D) := Finset.univ
  let tag : (Fin n → D) → Fin k × {α // α ∈ Mlow} := fun φ ↦
    (minIdx φ, ⟨proj φ (minIdx φ), hminIdx_mem φ⟩)
  let cSlice : Fin (k * multicolorMonomialCount p k n) → Fin k := fun a ↦ (ePair a).1
  let fSlice : Fin (k * multicolorMonomialCount p k n) → J → ZMod p := fun a u ↦
    mon (ePair a).1 (ePair a).2.val u
  let gSlice : Fin (k * multicolorMonomialCount p k n) → (Fin k → J) → ZMod p := fun a j ↦
    ∑ φ ∈ Ω.filter (fun φ ↦ tag φ = ePair a),
      cProd φ * ∏ s ∈ Finset.univ.erase (ePair a).1, mon s (proj φ s) (j s)
  refine ⟨k * multicolorMonomialCount p k n, le_rfl, cSlice, fSlice, gSlice,
    fun a j₁ j₂ hj ↦ ?_, fun j ↦ ?_⟩
  · simp only [gSlice]
    refine Finset.sum_congr rfl fun φ _ ↦ congrArg (cProd φ * ·) ?_
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [hj s (Finset.ne_of_mem_erase hs)]
  · have hT_expand : multicolorZeroSumTensor x j =
        ∑ φ ∈ Ω, cProd φ * ∏ s : Fin k, mon s (proj φ s) (j s) := by
      rw [multicolorZeroSumTensor_apply]
      simp_rw [heval, ← Finset.sum_coe_sort P.support]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      simp only [cProd, mon, proj, Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_comm
    rw [hT_expand]
    have hmaps : ∀ φ ∈ Ω, tag φ ∈ (Finset.univ : Finset (Fin k × {α // α ∈ Mlow})) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Equiv.sum_comp ePair]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [fSlice, gSlice, cSlice, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have htag : tag φ = ePair a := (Finset.mem_filter.mp hφ).2
    have hs_eq : (ePair a).1 = minIdx φ := (congrArg Prod.fst htag).symm
    have hα_eq : (ePair a).2.val = proj φ (minIdx φ) :=
      congrArg Subtype.val (congrArg Prod.snd htag).symm
    rw [hs_eq, hα_eq]
    have hprod_split :
        ∏ s : Fin k, mon s (proj φ s) (j s) =
          mon (minIdx φ) (proj φ (minIdx φ)) (j (minIdx φ)) *
            ∏ s ∈ Finset.univ.erase (minIdx φ), mon s (proj φ s) (j s) :=
      (Finset.mul_prod_erase Finset.univ (fun s ↦ mon s (proj φ s) (j s))
        (Finset.mem_univ (minIdx φ))).symm
    rw [hprod_split]
    ring

/-- Monomial cardinality bound for diagonal `k`-coloured zero-sum families in `Fin n → ZMod p`:
for prime `p` and `2 ≤ k`, any `x : J → Fin k → (Fin n → ZMod p)` satisfying
`(∑ s, x (j s) s = 0) ↔ (∀ a b, j a = j b)` satisfies
`Fintype.card J ≤ k * multicolorMonomialCount p k n`. -/
theorem ZMod.card_le_mul_multicolorMonomialCount_of_diag_zeroSum {p k n : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) {J : Type*} [Fintype J]
    (x : J → Fin k → (Fin n → ZMod p))
    (h : ∀ j : Fin k → J, (∑ s : Fin k, x (j s) s = 0) ↔ ∀ a b : Fin k, j a = j b) :
    Fintype.card J ≤ k * multicolorMonomialCount p k n := by
  have hp : p.Prime := Fact.out
  have hdiag : ∀ u : J, multicolorZeroSumTensor x (fun _ ↦ u) ≠ 0 := fun u ↦ by
    have h0 : ∑ s : Fin k, x u s = 0 := (h (fun _ ↦ u)).mpr fun _ _ ↦ rfl
    have hval : multicolorZeroSumTensor x (fun _ ↦ u) = 1 := by
      rw [multicolorZeroSumTensor_apply]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      have hr : ∑ s : Fin k, x u s r = 0 := by
        simpa [Finset.sum_apply] using congrFun h0 r
      rw [hr, zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0), sub_zero]
    rw [hval]
    exact one_ne_zero
  have hoff : ∀ j : Fin k → J, multicolorZeroSumTensor x j ≠ 0 → ∀ a b : Fin k, j a = j b :=
    fun j hne ↦ by
      refine (h j).mp ?_
      ext r
      simp only [Finset.sum_apply, Pi.zero_apply]
      have hr : (1 : ZMod p) - (∑ s : Fin k, x (j s) s r) ^ (p - 1) ≠ 0 := fun hz ↦
        hne (by
          rw [multicolorZeroSumTensor_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ r) hz)
      by_contra hnz
      rw [ZMod.pow_card_sub_one_eq_one hnz, sub_self] at hr
      exact hr rfl
  exact (hasMultiSliceRankLe_multicolorZeroSumTensor hp.one_le (by omega) x).diag_card_le
    hk hdiag hoff

/-- Real Chernoff bound for `multicolorMonomialCount`: at every parameter `γ ∈ (0, 1)`,
`(multicolorMonomialCount p k n : ℝ) ≤
  ((∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))) ^ n`. -/
theorem multicolorMonomialCount_le_pow_of_mem_Ioo (p k n : ℕ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (multicolorMonomialCount p k n : ℝ) ≤
      ((∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))) ^ n := by
  rcases hγ with ⟨hγ0, hγ1⟩
  let Mlow : Finset (Fin n → Fin p) :=
    Finset.univ.filter fun α : Fin n → Fin p ↦ (∑ r : Fin n, (α r : ℕ)) ≤ (p - 1) * n / k
  let e : ℝ := ((p - 1 : ℕ) : ℝ) / (k : ℝ)
  have hden_pos : 0 < (γ ^ e) ^ n := pow_pos (Real.rpow_pos_of_pos hγ0 e) n
  rw [div_pow, le_div_iff₀ hden_pos]
  have hrpow_mul : (γ ^ e) ^ n = γ ^ (e * (n : ℝ)) := by
    rw [← Real.rpow_natCast (γ ^ e) n, ← Real.rpow_mul hγ0.le e (n : ℝ)]
  rw [hrpow_mul]
  have hsum_all : ∑ α : Fin n → Fin p, γ ^ (∑ r : Fin n, (α r : ℕ)) =
      (∑ i ∈ Finset.range p, γ ^ i) ^ n := by
    have h1 : ∀ α : Fin n → Fin p,
        γ ^ (∑ r : Fin n, (α r : ℕ)) = ∏ r : Fin n, γ ^ (α r : ℕ) :=
      fun α ↦ (Finset.prod_pow_eq_pow_sum Finset.univ (fun r ↦ (α r : ℕ)) γ).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin p) ↦ γ ^ (a : ℕ))]
    have hfin_range : ∑ a : Fin p, γ ^ (a : ℕ) = ∑ i ∈ Finset.range p, γ ^ i :=
      Fin.sum_univ_eq_sum_range (fun i ↦ γ ^ i) p
    simp [hfin_range]
  rw [← hsum_all]
  calc (multicolorMonomialCount p k n : ℝ) * γ ^ (e * (n : ℝ))
      = ∑ _α ∈ Mlow, γ ^ (e * (n : ℝ)) := by
        simp [Mlow, multicolorMonomialCount_def]
    _ ≤ ∑ α ∈ Mlow, γ ^ (∑ r : Fin n, (α r : ℕ)) := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        have hdeg_nat : (∑ r : Fin n, (α r : ℕ)) ≤ (p - 1) * n / k :=
          (Finset.mem_filter.mp hα).2
        have hdeg_real : ((∑ r : Fin n, (α r : ℕ) : ℕ) : ℝ) ≤ e * (n : ℝ) := by
          by_cases hk0 : k = 0
          · subst hk0
            simp only [Nat.div_zero, nonpos_iff_eq_zero] at hdeg_nat
            simp [hdeg_nat, e]
          · have hk_pos : (0 : ℝ) < k := by positivity
            have hmul_nat : (∑ r : Fin n, (α r : ℕ)) * k ≤ (p - 1) * n :=
              (Nat.mul_le_mul_right k hdeg_nat).trans (Nat.div_mul_le_self _ _)
            have hmul_real : ((∑ r : Fin n, (α r : ℕ) : ℕ) : ℝ) * (k : ℝ) ≤
                ((p - 1 : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hmul_nat
            simp only [e]
            rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
            exact hmul_real
        rw [← Real.rpow_natCast γ]
        exact Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hdeg_real
    _ ≤ ∑ α : Fin n → Fin p, γ ^ (∑ r : Fin n, (α r : ℕ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun α ↦ pow_nonneg hγ0.le _

/-- Taking the infimum over `γ ∈ (0, 1)` bounds `multicolorMonomialCount p k n` by
`(multicolorSumFreeConst p k) ^ n`. -/
theorem multicolorMonomialCount_le_multicolorSumFreeConst_pow (p k n : ℕ) :
    (multicolorMonomialCount p k n : ℝ) ≤ (multicolorSumFreeConst p k) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hroot : ((multicolorMonomialCount p k n : ℝ) ^ (1 / (n : ℝ))) ≤
        multicolorSumFreeConst p k := by
      refine le_multicolorSumFreeConst_of_forall fun γ hγ ↦ ?_
      have hpow := multicolorMonomialCount_le_pow_of_mem_Ioo p k n hγ
      have hbase_nonneg : 0 ≤
          (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have hγ0 := hγ.1
        exact div_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg hγ0.le i)
          (Real.rpow_pos_of_pos hγ0 _).le
      have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (by positivity : 0 ≤ 1 / (n : ℝ))
      have hrhs : (((∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ))) ^ n) ^
          (1 / (n : ℝ)) =
          (∑ i ∈ Finset.range p, γ ^ i) / γ ^ (((p - 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hn_ne,
          Real.rpow_one]
      rwa [hrhs] at hrpow_le
    have hpow_le := pow_le_pow_left₀ (by positivity) hroot n
    have hlhs : ((multicolorMonomialCount p k n : ℝ) ^ (1 / (n : ℝ))) ^ n =
        (multicolorMonomialCount p k n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel hn_ne, Real.rpow_one]
    rwa [hlhs] at hpow_le

/-- **Lovász–Sauermann / Tao `k`-Coloured Sum-Free Theorem**: for every prime `p`, every `2 ≤ k`,
and every `n : ℕ`, if `x : J → Fin k → (Fin n → ZMod p)` (`[Fintype J]`) satisfies
`(∑ s : Fin k, x (j s) s = 0) ↔ ∀ a b : Fin k, j a = j b` for all `j : Fin k → J`, then
`(Fintype.card J : ℝ) ≤ (multicolorSumFreeConst p k) ^ n`. -/
theorem ZMod.card_le_multicolorSumFreeConst_pow_of_diag_zeroSum {p k n : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) {J : Type*} [Fintype J]
    (x : J → Fin k → (Fin n → ZMod p))
    (h : ∀ j : Fin k → J, (∑ s : Fin k, x (j s) s = 0) ↔ ∀ a b : Fin k, j a = j b) :
    (Fintype.card J : ℝ) ≤ (multicolorSumFreeConst p k) ^ n := by
  by_cases hJ0 : Fintype.card J = 0
  · rw [hJ0, Nat.cast_zero]
    exact pow_nonneg (multicolorSumFreeConst_nonneg p k) n
  have hJ_pos : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ0)
  have hp : p.Prime := Fact.out
  have hC_ge_one : 1 ≤ multicolorSumFreeConst p k :=
    one_le_multicolorSumFreeConst hp.two_le (by omega)
  have hC_pos : 0 < (multicolorSumFreeConst p k) ^ n := by positivity
  -- Tensor-power construction x^(⊗ m) on J^m in Fin (m * n) → ZMod p
  have hpow_m : ∀ m : ℕ, 1 ≤ m →
      ((Fintype.card J : ℝ) / (multicolorSumFreeConst p k) ^ n) ≤ (k : ℝ) ^ (1 / (m : ℝ)) := by
    intro m hm
    let xm : (Fin m → J) → Fin k → (Fin (m * n) → ZMod p) :=
      fun u s idx ↦
        let pair := finProdFinEquiv.symm idx
        x (u pair.1) s pair.2
    have hxm : ∀ j : Fin k → (Fin m → J),
        (∑ s : Fin k, xm (j s) s = 0) ↔ ∀ a b : Fin k, j a = j b := by
      intro j
      constructor
      · intro hsum a b
        ext t
        have ht : ∑ s : Fin k, x (j s t) s = 0 := by
          ext r
          have hidx := congrFun hsum (finProdFinEquiv (t, r))
          simpa only [Finset.sum_apply, Pi.zero_apply, xm, Equiv.symm_apply_apply] using hidx
        exact (h (fun s ↦ j s t)).mp ht a b
      · intro hall
        ext idx
        let pair := finProdFinEquiv.symm idx
        have hconst : ∀ a b : Fin k, j a pair.1 = j b pair.1 :=
          fun a b ↦ congrFun (hall a b) pair.1
        have hzero := (h (fun s ↦ j s pair.1)).mpr hconst
        have hcoord : ∑ s : Fin k, x (j s pair.1) s pair.2 = 0 := by
          simpa [Finset.sum_apply] using congrFun hzero pair.2
        simpa only [Finset.sum_apply, Pi.zero_apply, xm, pair] using hcoord
    have hcard_nat := ZMod.card_le_mul_multicolorMonomialCount_of_diag_zeroSum hk xm hxm
    rw [Fintype.card_fun, Fintype.card_fin] at hcard_nat
    have hcard_real : ((Fintype.card J : ℝ) ^ m) ≤
        (k : ℝ) * (multicolorSumFreeConst p k) ^ (m * n) := by
      have h1 : (((Fintype.card J) ^ m : ℕ) : ℝ) ≤
          (k : ℝ) * (multicolorMonomialCount p k (m * n) : ℝ) := by exact_mod_cast hcard_nat
      have h2 := multicolorMonomialCount_le_multicolorSumFreeConst_pow p k (m * n)
      calc (Fintype.card J : ℝ) ^ m
          = (((Fintype.card J) ^ m : ℕ) : ℝ) := by norm_cast
        _ ≤ (k : ℝ) * (multicolorMonomialCount p k (m * n) : ℝ) := h1
        _ ≤ (k : ℝ) * (multicolorSumFreeConst p k) ^ (m * n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    have hdiv_pow : ((Fintype.card J : ℝ) / (multicolorSumFreeConst p k) ^ n) ^ m ≤ (k : ℝ) := by
      rw [div_pow, ← pow_mul (multicolorSumFreeConst p k) n m, mul_comm n m]
      have hden_pos : 0 < (multicolorSumFreeConst p k) ^ (m * n) := by positivity
      rwa [div_le_iff₀ hden_pos]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hratio_nonneg : 0 ≤ (Fintype.card J : ℝ) / (multicolorSumFreeConst p k) ^ n := by
      positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg hratio_nonneg m) hdiv_pow
      (by positivity : 0 ≤ 1 / (m : ℝ))
    have hlhs : (((Fintype.card J : ℝ) / (multicolorSumFreeConst p k) ^ n) ^ m) ^
        (1 / (m : ℝ)) =
        (Fintype.card J : ℝ) / (multicolorSumFreeConst p k) ^ n := by
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hratio_nonneg, mul_one_div_cancel hm_ne,
        Real.rpow_one]
    rwa [hlhs] at hrpow
  -- Take m → ∞: (k : ℝ) ^ (1 / (m : ℝ)) → (k : ℝ) ^ 0 = 1
  have htend_inv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_rpow : Filter.Tendsto (fun m : ℕ ↦ (k : ℝ) ^ (1 / ((m : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hcont : ContinuousAt (fun x : ℝ ↦ (k : ℝ) ^ x) 0 :=
      Real.continuousAt_const_rpow hk_ne
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp htend_inv
  have hle_lim : (Fintype.card J : ℝ) / (multicolorSumFreeConst p k) ^ n ≤ 1 := by
    refine ge_of_tendsto htend_rpow ?_
    filter_upwards with m
    have h := hpow_m (m + 1) (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using h
  rwa [div_le_iff₀ hC_pos, one_mul] at hle_lim

end MulticolorSumFreeTheorem

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma fin_three_const_of_chain {α : Type*} (j : Fin 3 → α)
    (h01 : j 0 = j 1) (h12 : j 1 = j 2) : ∀ a b : Fin 3, j a = j b := by
  have hj : ∀ a : Fin 3, j a = j 0 := fun a ↦ by
    fin_cases a
    · rfl
    · exact h01.symm
    · exact h12.symm.trans h01.symm
  intro a b
  exact (hj a).trans (hj b).symm

private lemma fin_four_const_of_chain {α : Type*} (j : Fin 4 → α)
    (h01 : j 0 = j 1) (h12 : j 1 = j 2) (h23 : j 2 = j 3) :
    ∀ a b : Fin 4, j a = j b := by
  have hj : ∀ a : Fin 4, j a = j 0 := fun a ↦ by
    fin_cases a
    · rfl
    · exact h01.symm
    · exact h12.symm.trans h01.symm
    · exact h23.symm.trans (h12.symm.trans h01.symm)
  intro a b
  exact (hj a).trans (hj b).symm

/-- The canonical main-diagonal order-`4` tensor on `Fin 2` over `ℚ`. -/
@[expose]
def diagFourTensorFinTwo (j : Fin 4 → Fin 2) : ℚ :=
  if j 0 = j 1 ∧ j 1 = j 2 ∧ j 2 = j 3 then 1 else 0

@[simp, grind =]
theorem diagFourTensorFinTwo_apply (j : Fin 4 → Fin 2) :
    diagFourTensorFinTwo j = if j 0 = j 1 ∧ j 1 = j 2 ∧ j 2 = j 3 then 1 else 0 :=
  rfl

/-- Positive slice-rank witness: `diagFourTensorFinTwo` has `HasMultiSliceRankLe` at `r = 2`. -/
theorem hasMultiSliceRankLe_diag_finFour_finTwo :
    HasMultiSliceRankLe diagFourTensorFinTwo 2 := by
  simpa using hasMultiSliceRankLe_card (by decide : 1 ≤ 4) diagFourTensorFinTwo

/-- Negative slice-rank witness: `diagFourTensorFinTwo` does NOT have slice rank at most `1`. -/
theorem not_hasMultiSliceRankLe_diag_finFour_finTwo_one :
    ¬ HasMultiSliceRankLe diagFourTensorFinTwo 1 := by
  intro h1
  have hdiag : ∀ x : Fin 2, diagFourTensorFinTwo (fun _ ↦ x) ≠ 0 := fun _ ↦ by simp
  have hoff : ∀ j : Fin 4 → Fin 2, diagFourTensorFinTwo j ≠ 0 → ∀ a b : Fin 4, j a = j b := by
    intro j hne
    simp only [diagFourTensorFinTwo_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hne
    exact fin_four_const_of_chain j hne.1 hne.2.1 hne.2.2
  have hle := h1.diag_card_le (by decide : 2 ≤ 4) hdiag hoff
  simp at hle

/-- Exact slice rank of `diagFourTensorFinTwo` equals `2`. -/
theorem multiSliceRank_diag_finFour_finTwo :
    multiSliceRank (by decide : 1 ≤ 4) diagFourTensorFinTwo = 2 := by
  have hdiag : ∀ x : Fin 2, diagFourTensorFinTwo (fun _ ↦ x) ≠ 0 := fun _ ↦ by simp
  have hoff : ∀ j : Fin 4 → Fin 2, diagFourTensorFinTwo j ≠ 0 → ∀ a b : Fin 4, j a = j b := by
    intro j hne
    simp only [diagFourTensorFinTwo_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hne
    exact fin_four_const_of_chain j hne.1 hne.2.1 hne.2.2
  simpa using multiSliceRank_diag_eq_card (by decide : 2 ≤ 4) hdiag hoff

/-- Concrete `3`-coloured diagonal zero-sum witness of size `4` in `Fin 2 → ZMod 3` via the unit
square `{0, 1}²` with `x u s = pts u` for all `s : Fin 3`. -/
theorem ZMod.exists_diag_zeroSum_three_zmod3 :
    ∃ x : Fin 4 → Fin 3 → (Fin 2 → ZMod 3),
      ∀ j : Fin 3 → Fin 4,
        (∑ s : Fin 3, x (j s) s = 0) ↔ ∀ a b : Fin 3, j a = j b := by
  let pts : Fin 4 → (Fin 2 → ZMod 3) :=
    ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
  have hcheck : ∀ j₀ j₁ j₂ : Fin 4,
      (pts j₀ + pts j₁ + pts j₂ = 0) ↔ (j₀ = j₁ ∧ j₁ = j₂) := by decide
  refine ⟨fun u _ ↦ pts u, fun j ↦ ?_⟩
  rw [Fin.sum_univ_three, hcheck (j 0) (j 1) (j 2)]
  exact ⟨fun ⟨h01, h12⟩ ↦ fin_three_const_of_chain j h01 h12,
    fun hall ↦ ⟨hall 0 1, hall 1 2⟩⟩

/-- Concrete `4`-coloured diagonal zero-sum witness of size `4` in `Fin 2 → ZMod 5` via the unit
square `{0, 1}²` with `(u, u, u, -3 • u)`. -/
theorem ZMod.exists_diag_zeroSum_four_zmod5 :
    ∃ x : Fin 4 → Fin 4 → (Fin 2 → ZMod 5),
      ∀ j : Fin 4 → Fin 4,
        (∑ s : Fin 4, x (j s) s = 0) ↔ ∀ a b : Fin 4, j a = j b := by
  let pts : Fin 4 → (Fin 2 → ZMod 5) :=
    ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
  let x : Fin 4 → Fin 4 → (Fin 2 → ZMod 5) := fun u s ↦
    if s = 3 then -(3 • pts u) else pts u
  have hcheck : ∀ j₀ j₁ j₂ j₃ : Fin 4,
      (x j₀ 0 + x j₁ 1 + x j₂ 2 + x j₃ 3 = 0) ↔
        (j₀ = j₁ ∧ j₁ = j₂ ∧ j₂ = j₃) := by decide
  refine ⟨x, fun j ↦ ?_⟩
  rw [Fin.sum_univ_four, hcheck (j 0) (j 1) (j 2) (j 3)]
  exact ⟨fun ⟨h01, h12, h23⟩ ↦ fin_four_const_of_chain j h01 h12 h23,
    fun hall ↦ ⟨hall 0 1, hall 1 2, hall 2 3⟩⟩

end Witnesses
