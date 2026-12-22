module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.WeakComposition

import Mathlib.Algebra.BigOperators.Field
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Sequence-Weighted Colored Partitions, Euler Products, and Kostant's Formula

Sequence-weighted colored integer partitions $p_\alpha(n)$, weighted divisor sums
$\sigma_\alpha(m) := \sum_{d \mid m} d\,\alpha(d)$, formal generating series and Euler infinite
products, plethystic exponential bridges, Euler's divisor-sum recurrence, Kostant's
ordered-composition formula, a fast quadratic-time dynamic-programming evaluator, and canonical
bridges to ordinary integer partitions and plane partitions.

## Main declarations
- `Combinatorics.weightedDivisorSum`, `Combinatorics.weightedDivisorSum_pow_pred`: weighted divisor
  sum $\sigma_\alpha(m)$ and bridge to `ArithmeticFunction.sigma`.
- `Combinatorics.weightedPartitionCount`, `Combinatorics.weightedPartitionCountOn`: colored
  partition counts (canonically via `Finset.weightedFinsuppAntidiag`, so `α 0` is never read) and
  subset-restricted counts via `Set.indicator` (no `[DecidablePred]`).
- `PowerSeries.weightedPartitionSeries`, `PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod`,
  `PowerSeries.hasProd_weightedPartitionSeries`, `PowerSeries.weightedPartitionSeries_eq_tprod`,
  `PowerSeries.weightedPartitionSeries_eq_plethysticExp`, `PowerSeries.map_weightedPartitionSeries`,
  `PowerSeries.logOf_weightedPartitionSeries`, `PowerSeries.derivative_weightedPartitionSeries`:
  formal generating series, Euler infinite product, base change, and plethystic exponential bridge.
- `Combinatorics.mul_weightedPartitionCount_eq_sum_Icc`,
  `Combinatorics.weightedPartitionCount_two`: Euler's divisor-sum recurrence and degree-2 formula.
- `Combinatorics.natCast_weightedPartitionCount_eq_sum_range`,
  `Combinatorics.natCast_weightedPartitionCount_eq_sum_Icc`,
  `Combinatorics.weightedPartitionCount_eq_sum_range`,
  `Combinatorics.weightedPartitionCount_eq_sum_Icc`: Kostant's ordered-composition formula over
  commutative $\mathbb{Q}$-algebras and fields containing $\mathbb{Q}$.
- `Combinatorics.weightedPartitionCompute`, `Combinatorics.weightedPartitionCompute_eq`: fast
  pure-`Nat` quadratic-time dynamic-programming evaluator.
- `Combinatorics.weightedPartitionCount_const_one`, `Combinatorics.weightedPartitionCount_id`,
  `PowerSeries.weightedPartitionSeries_const_one`, `PowerSeries.weightedPartitionSeries_id`,
  `Combinatorics.weightedPartitionCount_const_one_le_two_pow_sub_one`,
  `Combinatorics.weightedPartitionCount_const_one_le_two_pow`: bridges to `Nat.Partition`,
  `PlanePartition`, and exponential upper bounds.
- `Combinatorics.exists_distinct_weightedPartitionCount_witness`,
  `PowerSeries.weightedPartitionSeries_id_ne_const_one`: non-vacuity and separation witnesses.

## References

* Bernhard Heim, Markus Neuhauser, *Log-Concavity of Infinite Product Generating Functions*,
  arXiv:2202.00627 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Weighted divisor sums -/

namespace Combinatorics

/-- The **weighted divisor sum** $\sigma_\alpha(m) := \sum_{d \mid m} d\,\alpha(d)$ associated to a
color multiplicity sequence $\alpha : \mathbb{N} \to \mathbb{N}$. Since `0.divisors = ∅`, we have
$\sigma_\alpha(0) = 0$ and the value $\alpha(0)$ is never read. -/
def weightedDivisorSum (α : ℕ → ℕ) (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d * α d

/-- Definitional unfolding of `Combinatorics.weightedDivisorSum`. -/
theorem weightedDivisorSum_def (α : ℕ → ℕ) (m : ℕ) :
    weightedDivisorSum α m = ∑ d ∈ m.divisors, d * α d := rfl

/-- At `m = 0`, `weightedDivisorSum α 0 = 0`. -/
@[simp, grind =] theorem weightedDivisorSum_zero (α : ℕ → ℕ) : weightedDivisorSum α 0 = 0 := by
  simp [weightedDivisorSum]

/-- At `m = 1`, `weightedDivisorSum α 1 = α 1`. -/
@[simp, grind =] theorem weightedDivisorSum_one (α : ℕ → ℕ) : weightedDivisorSum α 1 = α 1 := by
  simp [weightedDivisorSum]

/-- For the zero weight sequence, `weightedDivisorSum` vanishes everywhere. -/
@[simp, grind =] theorem weightedDivisorSum_zero_fun (m : ℕ) :
    weightedDivisorSum (fun _ ↦ 0) m = 0 := by simp [weightedDivisorSum]

/-- Congruence of `weightedDivisorSum α m`: depends only on `α` on `m.divisors`. -/
theorem weightedDivisorSum_congr {α β : ℕ → ℕ} {m : ℕ} (h : ∀ d ∈ m.divisors, α d = β d) :
    weightedDivisorSum α m = weightedDivisorSum β m :=
  Finset.sum_congr rfl fun d hd ↦ by rw [h d hd]

/-- Monotonicity of `weightedDivisorSum α m` under pointwise domination on `m.divisors`. -/
theorem weightedDivisorSum_mono {α β : ℕ → ℕ} {m : ℕ} (h : ∀ d ∈ m.divisors, α d ≤ β d) :
    weightedDivisorSum α m ≤ weightedDivisorSum β m :=
  Finset.sum_le_sum fun d hd ↦ Nat.mul_le_mul_left d (h d hd)

/-- Additivity of `weightedDivisorSum` in the weight sequence `α`. -/
theorem weightedDivisorSum_add (α β : ℕ → ℕ) (m : ℕ) :
    weightedDivisorSum (fun k ↦ α k + β k) m =
      weightedDivisorSum α m + weightedDivisorSum β m := by
  simp [weightedDivisorSum, mul_add, Finset.sum_add_distrib]

/-- At `m = 2`, `weightedDivisorSum α 2 = α 1 + 2 * α 2`. -/
theorem weightedDivisorSum_two (α : ℕ → ℕ) : weightedDivisorSum α 2 = α 1 + 2 * α 2 := by
  rw [weightedDivisorSum, Nat.prime_two.divisors, Finset.sum_pair (by decide), one_mul]

/-- Specializing `weightedDivisorSum` to `k ↦ k ^ (d - 1)` for `1 ≤ d` recovers
`ArithmeticFunction.sigma d m`. -/
theorem weightedDivisorSum_pow_pred {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    weightedDivisorSum (fun k ↦ k ^ (d - 1)) m = ArithmeticFunction.sigma d m := by
  rw [weightedDivisorSum, ArithmeticFunction.sigma_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_succ', Nat.sub_add_cancel hd]

/-! ### Colored weighted partition counts -/

/-- The **sequence-weighted colored partition count** $p_\alpha(n)$, defined canonically via
`Finset.weightedFinsuppAntidiag` as the number of multiplicity assignments
$l : ((k : \mathrm{Fin}\, n) \times \mathrm{Fin}(\alpha(k + 1))) \to_0 \mathbb{N}$ of total weight
$\sum (k + 1)\, l(k, c) = n$. Only indices $k + 1 \in \{1, \dots, n\}$ appear, so $\alpha(0)$ is
never read. -/
noncomputable def weightedPartitionCount (α : ℕ → ℕ) (n : ℕ) : ℕ :=
  #(Finset.univ.weightedFinsuppAntidiag
    (fun p : (k : Fin n) × Fin (α (k.val + 1)) ↦ ⟨p.1.val + 1, Nat.succ_pos _⟩) n)

/-- Definitional unfolding of `Combinatorics.weightedPartitionCount`. -/
theorem weightedPartitionCount_def (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCount α n =
      #(Finset.univ.weightedFinsuppAntidiag
        (fun p : (k : Fin n) × Fin (α (k.val + 1)) ↦ ⟨p.1.val + 1, Nat.succ_pos _⟩) n) := rfl

private lemma prod_sigma_expand_eq_prod_range (R : Type*) [CommRing R] (α : ℕ → ℕ) (N : ℕ) :
    (∏ p : (k : Fin N) × Fin (α (k.val + 1)),
        PowerSeries.expand (p.1.val + 1) (Nat.succ_ne_zero p.1.val) (PowerSeries.mk 1 : R⟦X⟧)) =
      ∏ m ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [Fintype.prod_sigma, Fin.prod_univ_eq_prod_range
    (fun m ↦ ∏ _ : Fin (α (m + 1)),
      PowerSeries.expand (m + 1) m.succ_ne_zero (PowerSeries.mk 1 : R⟦X⟧))]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Units.val_pow_eq_pow_val, PowerSeries.val_inv_oneSubXPowUnit]

private lemma natCast_weightedPartitionCount_eq_coeff_prod_range (R : Type*) [CommRing R]
    (α : ℕ → ℕ) (n : ℕ) :
    (weightedPartitionCount α n : R) =
      PowerSeries.coeff n (∏ m ∈ Finset.range n,
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) :
          R⟦X⟧)) := by
  rw [weightedPartitionCount_def, ← prod_sigma_expand_eq_prod_range R α n]
  exact (PowerSeries.coeff_prod_expand_mk_one (R := R) Finset.univ
    (fun p : (k : Fin n) × Fin (α (k.val + 1)) ↦ ⟨p.1.val + 1, Nat.succ_pos _⟩) n).symm

private lemma natCast_weightedPartitionCount_eq_coeff_prod_of_le (R : Type*) [CommRing R]
    (α : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    (weightedPartitionCount α n : R) =
      PowerSeries.coeff n (∏ m ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) :
          R⟦X⟧)) := by
  rw [natCast_weightedPartitionCount_eq_coeff_prod_range R α n]; symm
  refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hn)
    fun m hm ↦ ?_
  have hnot : m ∉ Finset.range n := (Finset.mem_sdiff.mp hm).2
  rw [Finset.mem_range] at hnot
  have hdvd := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R)
    (m + 1) m.succ_ne_zero (α (m + 1) : ℤ)
  rw [zpow_natCast] at hdvd
  exact (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ m + 1)).trans hdvd

/-- Congruence of `weightedPartitionCount α n`: depends only on `α m` for `1 ≤ m ≤ n`. In
particular, `α 0` never affects `weightedPartitionCount α n`. -/
theorem weightedPartitionCount_congr {α β : ℕ → ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → α m = β m) :
    weightedPartitionCount α n = weightedPartitionCount β n := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [natCast_weightedPartitionCount_eq_coeff_prod_range ℤ α n,
    natCast_weightedPartitionCount_eq_coeff_prod_range ℤ β n]
  exact congrArg (PowerSeries.coeff n) <| Finset.prod_congr rfl fun m hm ↦ by
    rw [Finset.mem_range] at hm; rw [h (m + 1) (Nat.succ_pos m) (by omega)]

/-- At `n = 0`, `weightedPartitionCount α 0 = 1` for every weight sequence `α`. -/
@[simp, grind =] theorem weightedPartitionCount_zero (α : ℕ → ℕ) :
    weightedPartitionCount α 0 = 1 :=
  Nat.cast_injective (R := ℤ) <| by
    rw [natCast_weightedPartitionCount_eq_coeff_prod_range ℤ α 0, Finset.prod_range_zero,
      Nat.cast_one, PowerSeries.coeff_one, ite_eq_left rfl]

/-- For the identically zero weight sequence, `weightedPartitionCount (fun _ ↦ 0) n` is `1` at
`n = 0` and `0` for `n ≥ 1`. -/
@[simp, grind =] theorem weightedPartitionCount_zero_fun (n : ℕ) :
    weightedPartitionCount (fun _ ↦ 0) n = if n = 0 then 1 else 0 := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [natCast_weightedPartitionCount_eq_coeff_prod_range ℤ (fun _ ↦ 0) n]
  have hprod : (∏ m ∈ Finset.range n,
      (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^ (0 : ℕ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      1 := Finset.prod_eq_one fun _ _ ↦ by simp
  rw [hprod, PowerSeries.coeff_one]; split_ifs <;> simp

/-- **Cauchy convolution law** for adding two weight sequences:
$p_{\alpha + \beta}(n) = \sum_{i + j = n} p_\alpha(i)\, p_\beta(j)$. -/
theorem weightedPartitionCount_add (α β : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCount (fun k ↦ α k + β k) n =
      ∑ ij ∈ Finset.antidiagonal n,
        weightedPartitionCount α ij.1 * weightedPartitionCount β ij.2 := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [natCast_weightedPartitionCount_eq_coeff_prod_range ℤ (fun k ↦ α k + β k) n]
  have hprod :
      (∏ m ∈ Finset.range n,
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^ (α (m + 1) + β (m + 1)) :
            ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
        (∏ m ∈ Finset.range n,
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : ℤ⟦X⟧ˣ) :
            ℤ⟦X⟧)) *
        (∏ m ∈ Finset.range n,
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^ β (m + 1) : ℤ⟦X⟧ˣ) :
            ℤ⟦X⟧)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [pow_add, Units.val_mul]
  rw [hprod, PowerSeries.coeff_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [Nat.cast_mul,
    ← natCast_weightedPartitionCount_eq_coeff_prod_of_le ℤ α (by omega : ij.1 ≤ n),
    ← natCast_weightedPartitionCount_eq_coeff_prod_of_le ℤ β (by omega : ij.2 ≤ n)]

/-- Pointwise monotonicity of `weightedPartitionCount`: if `α m ≤ β m` for all `1 ≤ m ≤ n`, then
`weightedPartitionCount α n ≤ weightedPartitionCount β n`. -/
theorem weightedPartitionCount_mono {α β : ℕ → ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → α m ≤ β m) :
    weightedPartitionCount α n ≤ weightedPartitionCount β n := by
  let γ : ℕ → ℕ := fun m ↦ β m - α m
  rw [weightedPartitionCount_congr (β := fun m ↦ α m + γ m)
    (fun m hm1 hmn ↦ (Nat.add_sub_of_le (h m hm1 hmn)).symm), weightedPartitionCount_add]
  have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (add_zero n)
  calc weightedPartitionCount α n
      = weightedPartitionCount α n * weightedPartitionCount γ 0 := by simp
    _ ≤ ∑ ij ∈ Finset.antidiagonal n,
          weightedPartitionCount α ij.1 * weightedPartitionCount γ ij.2 :=
        Finset.single_le_sum
          (f := fun ij : ℕ × ℕ ↦ weightedPartitionCount α ij.1 * weightedPartitionCount γ ij.2)
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- Single-part specialization at weight supported only at `1` with `1 ≤ c`:
`weightedPartitionCount (fun k ↦ if k = 1 then c else 0) n = Nat.choose (c + n - 1) n`. -/
theorem weightedPartitionCount_singleton_one {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    weightedPartitionCount (fun k ↦ if k = 1 then c else 0) n = Nat.choose (c + n - 1) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
  refine Nat.cast_injective (R := ℤ) ?_
  rw [natCast_weightedPartitionCount_eq_coeff_prod_of_le ℤ _ (Nat.le_max_left n 1)]
  have hprod :
      (∏ m ∈ Finset.range (max n 1),
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            (if m + 1 = 1 then d + 1 else 0) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
        (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (d + 1) := by
    rw [Finset.prod_eq_single 0]
    · simp
    · intro m _ hm0; rw [ite_eq_right (by omega : m + 1 ≠ 1), pow_zero, Units.val_one]
    · exact fun h0 ↦
        absurd (Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1))) h0
  rw [hprod, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + n - 1 = d + n by omega, Nat.choose_symm_add]

/-- At `n = 1`, `weightedPartitionCount α 1 = α 1`. -/
@[simp, grind =] theorem weightedPartitionCount_one (α : ℕ → ℕ) :
    weightedPartitionCount α 1 = α 1 := by
  rcases Nat.eq_zero_or_pos (α 1) with h0 | hpos
  · rw [weightedPartitionCount_congr (β := fun _ ↦ 0) (fun m hm1 hm2 ↦ by
        obtain rfl : m = 1 := by omega
        exact h0),
      weightedPartitionCount_zero_fun, h0]; rfl
  · rw [weightedPartitionCount_congr (β := fun k ↦ if k = 1 then α 1 else 0) (fun m hm1 hm2 ↦ by
        obtain rfl : m = 1 := by omega
        simp),
      weightedPartitionCount_singleton_one hpos 1]; simp

/-- When `1 ≤ α 1`, every weighted partition count `weightedPartitionCount α n` is positive. -/
theorem weightedPartitionCount_pos {α : ℕ → ℕ} (h1 : 1 ≤ α 1) (n : ℕ) :
    0 < weightedPartitionCount α n := by
  have hle : weightedPartitionCount (fun k ↦ if k = 1 then 1 else 0) n ≤
      weightedPartitionCount α n :=
    weightedPartitionCount_mono fun m _ _ ↦ by
      split_ifs with hm
      · subst hm; exact h1
      · exact Nat.zero_le _
  rw [weightedPartitionCount_singleton_one le_rfl n, Nat.add_sub_cancel_left,
    Nat.choose_self] at hle
  omega

/-- Subset-restricted colored partition count $p_{\alpha|_S}(n)$ allowing only positive part sizes
in $S \subseteq \mathbb{N}$, defined via `Set.indicator S α` without any `[DecidablePred]`
assumption. -/
noncomputable def weightedPartitionCountOn (S : Set ℕ) (α : ℕ → ℕ) (n : ℕ) : ℕ :=
  weightedPartitionCount (S.indicator α) n

/-- Definitional unfolding of `Combinatorics.weightedPartitionCountOn`. -/
theorem weightedPartitionCountOn_def (S : Set ℕ) (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCountOn S α n = weightedPartitionCount (S.indicator α) n := rfl

@[simp, grind =] theorem weightedPartitionCountOn_zero (S : Set ℕ) (α : ℕ → ℕ) :
    weightedPartitionCountOn S α 0 = 1 := weightedPartitionCount_zero (S.indicator α)

@[simp, grind =] theorem weightedPartitionCountOn_one (S : Set ℕ) (α : ℕ → ℕ) :
    weightedPartitionCountOn S α 1 = S.indicator α 1 := weightedPartitionCount_one (S.indicator α)

/-- Restricting to `Set.univ` recovers `weightedPartitionCount α n`. -/
@[simp, grind =] theorem weightedPartitionCountOn_univ (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCountOn Set.univ α n = weightedPartitionCount α n := by
  rw [weightedPartitionCountOn_def, Set.indicator_univ]

/-- Restricting to `∅` gives `1` at `n = 0` and `0` for `n ≥ 1`. -/
@[simp, grind =] theorem weightedPartitionCountOn_empty (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCountOn ∅ α n = if n = 0 then 1 else 0 := by
  rw [weightedPartitionCountOn_def, Set.indicator_empty]; exact weightedPartitionCount_zero_fun n

/-- Congruence of `weightedPartitionCountOn S α n` on `1 ≤ m ≤ n` (`0 ∈ S` has no effect). -/
theorem weightedPartitionCountOn_congr {S T : Set ℕ} {α β : ℕ → ℕ} {n : ℕ}
    (hST : ∀ m, 1 ≤ m → m ≤ n → (m ∈ S ↔ m ∈ T))
    (hαβ : ∀ m, 1 ≤ m → m ≤ n → m ∈ S → α m = β m) :
    weightedPartitionCountOn S α n = weightedPartitionCountOn T β n := by
  classical
  refine weightedPartitionCount_congr fun m hm1 hmn ↦ ?_
  by_cases hmS : m ∈ S
  · rw [Set.indicator_of_mem hmS, Set.indicator_of_mem ((hST m hm1 hmn).mp hmS),
      hαβ m hm1 hmn hmS]
  · rw [Set.indicator_of_notMem hmS,
      Set.indicator_of_notMem fun hmT ↦ hmS ((hST m hm1 hmn).mpr hmT)]

/-- Joint monotonicity of `weightedPartitionCountOn` in `S` and `α` on `1 ≤ m ≤ n`. -/
theorem weightedPartitionCountOn_mono {S T : Set ℕ} {α β : ℕ → ℕ} {n : ℕ}
    (hST : ∀ m, 1 ≤ m → m ≤ n → m ∈ S → m ∈ T)
    (hαβ : ∀ m, 1 ≤ m → m ≤ n → m ∈ S → α m ≤ β m) :
    weightedPartitionCountOn S α n ≤ weightedPartitionCountOn T β n := by
  classical
  refine weightedPartitionCount_mono fun m hm1 hmn ↦ ?_
  by_cases hmS : m ∈ S
  · rw [Set.indicator_of_mem hmS, Set.indicator_of_mem (hST m hm1 hmn hmS)]; exact hαβ m hm1 hmn hmS
  · rw [Set.indicator_of_notMem hmS]; exact Nat.zero_le _

/-- Every subset-restricted count is bounded above by the unrestricted count. -/
theorem weightedPartitionCountOn_le (S : Set ℕ) (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCountOn S α n ≤ weightedPartitionCount α n := by
  rw [← weightedPartitionCountOn_univ]
  exact weightedPartitionCountOn_mono (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ le_rfl)

/-- Restricting to `{1}` with `1 ≤ α 1` yields `Nat.choose (α 1 + n - 1) n`. -/
theorem weightedPartitionCountOn_singleton_one {α : ℕ → ℕ} (h1 : 1 ≤ α 1) (n : ℕ) :
    weightedPartitionCountOn {1} α n = Nat.choose (α 1 + n - 1) n := by
  rw [weightedPartitionCountOn_def, weightedPartitionCount_congr
    (β := fun k ↦ if k = 1 then α 1 else 0) fun m _ _ ↦ by
      by_cases hm : m = 1
      · subst hm; simp
      · simp [Set.indicator_of_notMem, hm],
    weightedPartitionCount_singleton_one h1 n]

end Combinatorics

/-! ### Formal generating series, Euler product, and plethystic exponential bridge -/

namespace PowerSeries

/-- The **weighted partition generating series**
$\sum_{n = 0}^\infty p_\alpha(n) X^n \in R\llbracket X \rrbracket$ over any semiring $R$. -/
noncomputable def weightedPartitionSeries (R : Type*) [Semiring R] (α : ℕ → ℕ) : R⟦X⟧ :=
  mk fun n ↦ (Combinatorics.weightedPartitionCount α n : R)

/-- Definitional unfolding of `PowerSeries.weightedPartitionSeries`. -/
theorem weightedPartitionSeries_def (R : Type*) [Semiring R] (α : ℕ → ℕ) :
    weightedPartitionSeries R α = mk fun n ↦ (Combinatorics.weightedPartitionCount α n : R) := rfl

/-- The `n`-th coefficient of `weightedPartitionSeries R α` is `weightedPartitionCount α n`. -/
@[simp, grind =] theorem coeff_weightedPartitionSeries (R : Type*) [Semiring R]
    (α : ℕ → ℕ) (n : ℕ) :
    coeff n (weightedPartitionSeries R α) = (Combinatorics.weightedPartitionCount α n : R) :=
  coeff_mk n _

/-- The constant coefficient of `weightedPartitionSeries R α` equals `1`. -/
@[simp, grind =] theorem constantCoeff_weightedPartitionSeries (R : Type*) [Semiring R]
    (α : ℕ → ℕ) : constantCoeff (weightedPartitionSeries R α) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_weightedPartitionSeries,
    Combinatorics.weightedPartitionCount_zero, Nat.cast_one]

/-- Base change along any semiring homomorphism `φ : R →+* S` preserves
`weightedPartitionSeries`. -/
@[simp] theorem map_weightedPartitionSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (α : ℕ → ℕ) :
    map φ (weightedPartitionSeries R α) = weightedPartitionSeries S α := by ext n; simp

/-- **Finite-cutoff Euler product stability**: for every `n ≤ N`, the `n`-th coefficient of
`weightedPartitionSeries R α` equals the `n`-th coefficient of
$\prod_{m < N} ((1 - X^{m+1})^{-1})^{\alpha(m+1)}$. -/
theorem coeff_weightedPartitionSeries_eq_coeff_prod {R : Type*} [CommRing R]
    (α : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    coeff n (weightedPartitionSeries R α) =
      coeff n (∏ m ∈ Finset.range N,
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [coeff_weightedPartitionSeries]
  exact Combinatorics.natCast_weightedPartitionCount_eq_coeff_prod_of_le R α hn

/-- Every weighted partition generating series is a unit in `R⟦X⟧` (having constant term `1`). -/
theorem isUnit_weightedPartitionSeries (R : Type*) [CommRing R] (α : ℕ → ℕ) :
    IsUnit (weightedPartitionSeries R α) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_weightedPartitionSeries]; exact isUnit_one)

/-- Adding weight sequences pointwise multiplies their generating series:
$P_{\alpha + \beta}(X) = P_\alpha(X) \cdot P_\beta(X)$ in `R⟦X⟧`. -/
theorem weightedPartitionSeries_add (R : Type*) [CommRing R] (α β : ℕ → ℕ) :
    weightedPartitionSeries R (fun k ↦ α k + β k) =
      weightedPartitionSeries R α * weightedPartitionSeries R β := by
  ext n; rw [coeff_weightedPartitionSeries, Combinatorics.weightedPartitionCount_add, coeff_mul,
    Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Euler infinite product for weighted partition series (`HasProd` form)** in
`PowerSeries.WithPiTopology` over any topological commutative ring `R`. -/
theorem hasProd_weightedPartitionSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    (α : ℕ → ℕ) :
    HasProd
      (fun m : ℕ ↦
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))
      (weightedPartitionSeries R α) := by
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦
      (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))
    Finset.range fun n m hm ↦ by
      have hle : n + 1 ≤ m + 1 := by rw [Finset.mem_range] at hm; omega
      have hdvd := X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (m + 1) m.succ_ne_zero
        (α (m + 1) : ℤ)
      rw [zpow_natCast] at hdvd; exact (pow_dvd_pow (X : R⟦X⟧) hle).trans hdvd
  have heq : (mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
      (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))) =
      weightedPartitionSeries R α := by
    ext n; rw [coeff_mk, coeff_weightedPartitionSeries_eq_coeff_prod α le_rfl]
  rwa [heq] at hprod

/-- **Euler infinite product for weighted partition series (`tprod` form)** over any Hausdorff
topological commutative ring `R` (including discrete rings). -/
theorem weightedPartitionSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (α : ℕ → ℕ) :
    weightedPartitionSeries R α =
      ∏' m : ℕ,
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) :=
  (hasProd_weightedPartitionSeries (R := R) α).tprod_eq.symm

/-- Explicit coefficient evaluation of `divisorTransform` on $\sum_{m \ge 1} \alpha(m) X^m$: for
every $m \neq 0$, its $m$-th coefficient equals $\sigma_\alpha(m) / m$ in $A$. -/
theorem coeff_divisorTransform_mk_natCast {A : Type*} [CommRing A] [Algebra ℚ A]
    (α : ℕ → ℕ) {m : ℕ} (hm : m ≠ 0) :
    coeff m (divisorTransform (mk fun k ↦ if k = 0 then (0 : A) else (α k : A))) =
      algebraMap ℚ A ((Combinatorics.weightedDivisorSum α m : ℚ) / (m : ℚ)) := by
  rw [coeff_divisorTransform, ite_eq_right hm]
  have hsum :
      (∑ d ∈ m.divisors, algebraMap ℚ A (1 / (d : ℚ)) *
          coeff (m / d) (mk fun k ↦ if k = 0 then (0 : A) else (α k : A))) =
        algebraMap ℚ A (∑ d ∈ m.divisors, (1 / (d : ℚ)) * (α (m / d) : ℚ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmd : m / d ≠ 0 := fun h0 ↦
      hm (by rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), h0, zero_mul])
    rw [coeff_mk, ite_eq_right hmd, map_mul, map_natCast]
  rw [hsum]; congr 1
  have hbij :
      (∑ d ∈ m.divisors, (1 / (d : ℚ)) * (α (m / d) : ℚ)) =
        ∑ c ∈ m.divisors, ((c * α c : ℕ) : ℚ) / (m : ℚ) := by
    rw [← Nat.sum_div_divisors m (fun c ↦ ((c * α c : ℕ) : ℚ) / (m : ℚ))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hmd_ne : m / d ≠ 0 := fun h0 ↦ hm (by rw [← Nat.div_mul_cancel hd_dvd, h0, zero_mul])
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hmd0 : ((m / d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmd_ne
    have hm_eq : (m : ℚ) = ((m / d : ℕ) : ℚ) * (d : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
    push_cast; rw [hm_eq]; field_simp
  rw [hbij, ← Finset.sum_div, Combinatorics.weightedDivisorSum_def, Nat.cast_sum]

/-- Series-level evaluation of `divisorTransform` on $\sum_{m \ge 1} \alpha(m) X^m$: equals
$\sum_{m \ge 1} \frac{\sigma_\alpha(m)}{m} X^m$. -/
theorem divisorTransform_mk_natCast (A : Type*) [CommRing A] [Algebra ℚ A] (α : ℕ → ℕ) :
    divisorTransform (mk fun k ↦ if k = 0 then (0 : A) else (α k : A)) =
      mk fun m ↦ (m : ℚ)⁻¹ • (Combinatorics.weightedDivisorSum α m : A) := by
  ext m; rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [coeff_divisorTransform_mk_natCast α hm, coeff_mk, Algebra.smul_def,
      ← map_natCast (algebraMap ℚ A), ← map_mul, div_eq_inv_mul]

/-- **Plethystic exponential identity**: over any commutative $\mathbb{Q}$-algebra $A$, the
weighted partition generating series equals the plethystic exponential of
$\sum_{m \ge 1} \alpha(m) X^m$. -/
theorem weightedPartitionSeries_eq_plethysticExp (A : Type*) [CommRing A] [Algebra ℚ A]
    (α : ℕ → ℕ) :
    weightedPartitionSeries A α =
      plethysticExp (mk fun m ↦ if m = 0 then (0 : A) else (α m : A)) := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have h1 := hasProd_weightedPartitionSeries (R := A) α
  have h2 := hasProd_plethysticExp_euler_product (A := A) (fun k ↦ (α k : ℤ))
  simp only [zpow_natCast, Int.cast_natCast] at h2
  exact h1.unique h2

/-- Formal logarithm of `weightedPartitionSeries A α`:
$\log(\sum_{n \ge 0} p_\alpha(n) X^n) = \sum_{m \ge 1} \frac{\sigma_\alpha(m)}{m} X^m$. -/
theorem logOf_weightedPartitionSeries (A : Type*) [CommRing A] [Algebra ℚ A] (α : ℕ → ℕ) :
    logOf (weightedPartitionSeries A α) =
      mk fun m ↦ (m : ℚ)⁻¹ • (Combinatorics.weightedDivisorSum α m : A) := by
  rw [weightedPartitionSeries_eq_plethysticExp, plethysticExp_def,
    logOf_subst_exp (constantCoeff_divisorTransform _), divisorTransform_mk_natCast]

/-- For every `m ≠ 0`, `[X^m] log(weightedPartitionSeries A α) = σ_α(m) / m` in `A`. -/
theorem coeff_logOf_weightedPartitionSeries (A : Type*) [CommRing A] [Algebra ℚ A]
    (α : ℕ → ℕ) {m : ℕ} (hm : m ≠ 0) :
    coeff m (logOf (weightedPartitionSeries A α)) =
      algebraMap ℚ A ((Combinatorics.weightedDivisorSum α m : ℚ) / (m : ℚ)) := by
  rw [weightedPartitionSeries_eq_plethysticExp, plethysticExp_def,
    logOf_subst_exp (constantCoeff_divisorTransform _), coeff_divisorTransform_mk_natCast α hm]

end PowerSeries

/-! ### Euler's divisor-sum recurrence and formal derivative -/

namespace Combinatorics

private lemma sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range (k + 1), f (i + 1) (k - i)) =
      ∑ m ∈ Finset.Icc 1 (k + 1), f m (k + 1 - m) :=
  Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩)
    (fun _ _ ↦ by simp only [Nat.add_sub_add_right])

/-- **Euler's divisor-sum recurrence** for sequence-weighted colored partition numbers: for every
weight sequence $\alpha : \mathbb{N} \to \mathbb{N}$ and every $n \in \mathbb{N}$,
$$n\, p_\alpha(n) = \sum_{m = 1}^n \sigma_\alpha(m)\, p_\alpha(n - m).$$ -/
theorem mul_weightedPartitionCount_eq_sum_Icc (α : ℕ → ℕ) (n : ℕ) :
    n * weightedPartitionCount α n =
      ∑ m ∈ Finset.Icc 1 n, weightedDivisorSum α m * weightedPartitionCount α (n - m) := by
  cases n with
  | zero => simp
  | succ k =>
    have hderiv := (PowerSeries.logOf_eq_mk_iff
      (PowerSeries.constantCoeff_weightedPartitionSeries ℚ α)
      (fun m ↦ (weightedDivisorSum α m : ℚ))).mp (PowerSeries.logOf_weightedPartitionSeries ℚ α)
    have hcoeff := congrArg (PowerSeries.coeff k) hderiv
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_weightedPartitionSeries,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦
          PowerSeries.coeff i (PowerSeries.mk fun m ↦ (weightedDivisorSum α (m + 1) : ℚ)) *
            PowerSeries.coeff j (PowerSeries.weightedPartitionSeries ℚ α))] at hcoeff
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries] at hcoeff
    rw [sum_range_succ_eq_sum_Icc k
      (fun m r ↦ (weightedDivisorSum α m : ℚ) * (weightedPartitionCount α r : ℚ))] at hcoeff
    refine Nat.cast_injective (R := ℚ) ?_
    push_cast; rw [mul_comm, hcoeff]

/-- Power-weighted specialization of Euler's divisor-sum recurrence for `1 ≤ d`:
$n\, p_{k \mapsto k^{d-1}}(n) = \sum_{m = 1}^n \sigma_d(m)\, p_{k \mapsto k^{d-1}}(n - m)$. -/
theorem mul_weightedPartitionCount_pow_pred_eq_sum_Icc {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n * weightedPartitionCount (fun k ↦ k ^ (d - 1)) n =
      ∑ m ∈ Finset.Icc 1 n,
        ArithmeticFunction.sigma d m * weightedPartitionCount (fun k ↦ k ^ (d - 1)) (n - m) := by
  rw [mul_weightedPartitionCount_eq_sum_Icc]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [weightedDivisorSum_pow_pred hd m]

/-- Exact degree-`2` closed form: `weightedPartitionCount α 2 = α 2 + (α 1 + 1).choose 2`. -/
theorem weightedPartitionCount_two (α : ℕ → ℕ) :
    weightedPartitionCount α 2 = α 2 + (α 1 + 1).choose 2 := by
  have hrec := mul_weightedPartitionCount_eq_sum_Icc α 2
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hrec
  simp only [weightedDivisorSum_one, weightedDivisorSum_two, weightedPartitionCount_one,
    weightedPartitionCount_zero, Nat.reduceSub, mul_one] at hrec
  have hch : 2 * (α 1 + 1).choose 2 = α 1 * (α 1 + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self (α 1 + 1)).two_dvd).trans (mul_comm _ _)
  have h2 : 2 * weightedPartitionCount α 2 = 2 * (α 2 + (α 1 + 1).choose 2) := by
    calc 2 * weightedPartitionCount α 2 = α 1 * α 1 + (α 1 + 2 * α 2) := hrec
      _ = 2 * α 2 + α 1 * (α 1 + 1) := by ring
      _ = 2 * α 2 + 2 * (α 1 + 1).choose 2 := by rw [hch]
      _ = 2 * (α 2 + (α 1 + 1).choose 2) := by ring
  omega

end Combinatorics

namespace PowerSeries

/-- Formal logarithmic-derivative identity over **every** commutative ring `R`:
`d⁄dX (weightedPartitionSeries R α) = (∑_{m ≥ 0} σ_α(m + 1) X^m) * weightedPartitionSeries R α`. -/
theorem derivative_weightedPartitionSeries (R : Type*) [CommRing R] (α : ℕ → ℕ) :
    d⁄dX (weightedPartitionSeries R α) =
      (mk fun m ↦ (Combinatorics.weightedDivisorSum α (m + 1) : R)) *
        weightedPartitionSeries R α := by
  ext k
  rw [coeff_derivative, coeff_weightedPartitionSeries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (mk fun m ↦ (Combinatorics.weightedDivisorSum α (m + 1) : R)) *
        coeff j (weightedPartitionSeries R α))]
  simp only [coeff_mk, coeff_weightedPartitionSeries]
  rw [Combinatorics.sum_range_succ_eq_sum_Icc k
    (fun m r ↦ (Combinatorics.weightedDivisorSum α m : R) *
      (Combinatorics.weightedPartitionCount α r : R))]
  have hcast : (((k + 1) * Combinatorics.weightedPartitionCount α (k + 1) : ℕ) : R) =
      ((∑ m ∈ Finset.Icc 1 (k + 1),
        Combinatorics.weightedDivisorSum α m *
          Combinatorics.weightedPartitionCount α (k + 1 - m) : ℕ) : R) :=
    congrArg (Nat.cast (R := R)) (Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α (k + 1))
  push_cast at hcast; rw [mul_comm _ ((k : R) + 1), hcast]

end PowerSeries

/-! ### Kostant's ordered-composition formula -/

namespace Combinatorics

section QAlgebraKostant
variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Kostant's ordered-composition formula** over any commutative $\mathbb{Q}$-algebra $A$
(`Finset.range (n + 1)` form):
$$p_\alpha(n) = \sum_{k=0}^n \frac{1}{k!} \sum_{K \in \mathcal{C}_+(k, n)}
  \prod_{m \in K} \frac{\sigma_\alpha(m)}{m}.$$ -/
theorem natCast_weightedPartitionCount_eq_sum_range (α : ℕ → ℕ) (n : ℕ) :
    (weightedPartitionCount α n : A) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ A (1 / (k.factorial : ℚ)) *
          ∑ K ∈ posCompositionsOfLength k n,
            (K.map fun m ↦ algebraMap ℚ A ((weightedDivisorSum α m : ℚ) / (m : ℚ))).prod := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    (PowerSeries.weightedPartitionSeries_eq_plethysticExp A α)
  rw [PowerSeries.coeff_weightedPartitionSeries, PowerSeries.plethysticExp_def,
    coeff_subst_eq_sum_posCompositionsOfLength (PowerSeries.exp A)
      (PowerSeries.constantCoeff_divisorTransform _) n] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp]; congr 1
  refine Finset.sum_congr rfl fun K hK ↦ congrArg List.prod (List.map_congr_left fun m hm ↦ ?_)
  have hpos := (mem_posCompositionsOfLength_iff.mp hK).2.1 m hm
  exact PowerSeries.coeff_divisorTransform_mk_natCast (A := A) α (by omega)

/-- **Kostant's ordered-composition formula** over any commutative $\mathbb{Q}$-algebra $A$ for
$n \ge 1$ (`Finset.Icc 1 n` form, dropping the empty `k = 0` term). -/
theorem natCast_weightedPartitionCount_eq_sum_Icc (α : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (weightedPartitionCount α n : A) =
      ∑ k ∈ Finset.Icc 1 n,
        algebraMap ℚ A (1 / (k.factorial : ℚ)) *
          ∑ K ∈ posCompositionsOfLength k n,
            (K.map fun m ↦ algebraMap ℚ A ((weightedDivisorSum α m : ℚ) / (m : ℚ))).prod := by
  rw [natCast_weightedPartitionCount_eq_sum_range (A := A) α n,
    Finset.sum_range_eq_add_Ico _ (by omega), posCompositionsOfLength_zero_left,
    ite_eq_right (by omega), Finset.sum_empty, mul_zero, zero_add]; rfl

/-- Unstratified form of Kostant's formula over `posCompositions n` in any commutative
$\mathbb{Q}$-algebra $A$. -/
theorem natCast_weightedPartitionCount_eq_sum_posCompositions (α : ℕ → ℕ) (n : ℕ) :
    (weightedPartitionCount α n : A) =
      ∑ K ∈ posCompositions n,
        algebraMap ℚ A (1 / (K.length.factorial : ℚ)) *
          (K.map fun m ↦ algebraMap ℚ A ((weightedDivisorSum α m : ℚ) / (m : ℚ))).prod := by
  rw [sum_posCompositions_eq_sum_posCompositionsOfLength,
    natCast_weightedPartitionCount_eq_sum_range (A := A) α n]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun K hK ↦ by rw [(mem_posCompositionsOfLength_iff.mp hK).1]

end QAlgebraKostant

section FieldKostant
variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **Kostant's ordered-composition formula** over any field $K$ containing $\mathbb{Q}$ (covering
$\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$ uniformly), `Finset.range (n + 1)` form. -/
theorem weightedPartitionCount_eq_sum_range (α : ℕ → ℕ) (n : ℕ) :
    (weightedPartitionCount α n : K) =
      ∑ k ∈ Finset.range (n + 1),
        (1 / (k.factorial : K)) *
          ∑ L ∈ posCompositionsOfLength k n,
            (L.map fun m ↦ (weightedDivisorSum α m : K) / (m : K)).prod := by
  rw [natCast_weightedPartitionCount_eq_sum_range (A := K) α n]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_div₀, map_one, map_natCast]

/-- **Kostant's ordered-composition formula** over any field $K$ containing $\mathbb{Q}$ for
$n \ge 1$ (`Finset.Icc 1 n` form). -/
theorem weightedPartitionCount_eq_sum_Icc (α : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (weightedPartitionCount α n : K) =
      ∑ k ∈ Finset.Icc 1 n,
        (1 / (k.factorial : K)) *
          ∑ L ∈ posCompositionsOfLength k n,
            (L.map fun m ↦ (weightedDivisorSum α m : K) / (m : K)).prod := by
  rw [natCast_weightedPartitionCount_eq_sum_Icc (A := K) α hn]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_div₀, map_one, map_natCast]

/-- Power-weighted specialization of Kostant's formula over any field $K$ containing $\mathbb{Q}$:
for `1 ≤ d` and `1 ≤ n`, replaces `weightedDivisorSum` with `ArithmeticFunction.sigma d`. -/
theorem weightedPartitionCount_pow_pred_eq_sum_Icc {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    (weightedPartitionCount (fun k ↦ k ^ (d - 1)) n : K) =
      ∑ k ∈ Finset.Icc 1 n,
        (1 / (k.factorial : K)) *
          ∑ L ∈ posCompositionsOfLength k n,
            (L.map fun m ↦ (ArithmeticFunction.sigma d m : K) / (m : K)).prod := by
  rw [weightedPartitionCount_eq_sum_Icc (K := K) _ hn]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦
    congrArg List.prod (List.map_congr_left fun m _ ↦ by rw [weightedDivisorSum_pow_pred hd m]))

end FieldKostant

end Combinatorics

/-! ### Fast computable dynamic-programming evaluator -/

namespace Combinatorics

/-- Pure `Nat` structural recursion computing $\sum_{d \in [1, k],\, d \mid m} d\,\alpha(d)$ without
`Finset`/`Quotient` kernel reduction overhead. -/
def weightedDivisorSumLoop (α : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => weightedDivisorSumLoop α m d + if m % (d + 1) = 0 then (d + 1) * α (d + 1) else 0

private theorem weightedDivisorSumLoop_eq (α : ℕ → ℕ) (m k : ℕ) :
    weightedDivisorSumLoop α m k =
      ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ m), d * α d := by
  induction k with
  | zero => simp [weightedDivisorSumLoop]
  | succ k ih =>
    rw [weightedDivisorSumLoop, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert]
    have hdvd_iff : m % (k + 1) = 0 ↔ k + 1 ∣ m := Nat.dvd_iff_mod_eq_zero.symm
    by_cases hd : k + 1 ∣ m
    · rw [ite_eq_left (hdvd_iff.mpr hd), ite_eq_left hd, Finset.sum_insert, add_comm]
      exact fun hmem ↦ hnot (Finset.mem_filter.mp hmem).1
    · rw [ite_eq_right (fun h ↦ hd (hdvd_iff.mp h)), ite_eq_right hd, add_zero]

/-- For every `m ≥ 1`, `weightedDivisorSumLoop α m m = weightedDivisorSum α m`. -/
theorem weightedDivisorSumLoop_self (α : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    weightedDivisorSumLoop α m m = weightedDivisorSum α m := by
  rw [weightedDivisorSumLoop_eq, weightedDivisorSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun ⟨_, hdm⟩ ↦ ⟨hdm, by omega⟩,
    fun ⟨hdm, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), Nat.le_of_dvd (by omega) hdm⟩, hdm⟩⟩

/-- Tail-recursive dot product $\mathrm{acc} + \sum_i \sigma_\alpha(\mathrm{start} + i)\, l[i]$
over a reverse-ordered prefix list. -/
def weightedDivisorDot (α : ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | m, v :: vs, acc => weightedDivisorDot α (m + 1) vs (acc + weightedDivisorSumLoop α m m * v)

private theorem weightedDivisorDot_eq (α : ℕ → ℕ) (start : ℕ) (hstart : 1 ≤ start)
    (l : List ℕ) (acc : ℕ) :
    weightedDivisorDot α start l acc =
      acc + ∑ i ∈ Finset.range l.length, weightedDivisorSum α (start + i) * l.getD i 0 := by
  induction l generalizing start acc with
  | nil => simp [weightedDivisorDot]
  | cons v vs ih =>
    rw [weightedDivisorDot, ih (start + 1) (by omega), weightedDivisorSumLoop_self α hstart,
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
    have hshift :
        (∑ i ∈ Finset.range vs.length, weightedDivisorSum α (start + 1 + i) * vs.getD i 0) =
          ∑ i ∈ Finset.range vs.length, weightedDivisorSum α (start + (i + 1)) * vs.getD i 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i]
    rw [hshift]; omega

/-- Reverse-ordered dynamic-programming table `[p_α(n), p_α(n - 1), ..., p_α(0)]` built in
$O(n^2)$ arithmetic steps from Euler's divisor-sum recurrence. -/
def weightedPartitionRevList (α : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let prev := weightedPartitionRevList α k
    (weightedDivisorDot α 1 prev 0 / (k + 1)) :: prev

/-- Specification of `weightedPartitionRevList α n`: length `n + 1` and entry `i ≤ n` equal to
`weightedPartitionCount α (n - i)`. -/
theorem weightedPartitionRevList_spec (α : ℕ → ℕ) (n : ℕ) :
    (weightedPartitionRevList α n).length = n + 1 ∧
      ∀ i ≤ n, (weightedPartitionRevList α n).getD i 0 = weightedPartitionCount α (n - i) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [weightedPartitionRevList]
  | succ k ih =>
    obtain ⟨hlen, hget⟩ := ih
    set prev := weightedPartitionRevList α k
    have hdot : weightedDivisorDot α 1 prev 0 = (k + 1) * weightedPartitionCount α (k + 1) := by
      rw [weightedDivisorDot_eq α 1 le_rfl prev 0, zero_add, hlen,
        mul_weightedPartitionCount_eq_sum_Icc α (k + 1)]
      refine Finset.sum_bij (fun i _ ↦ 1 + i)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [hget i (by omega)]; congr 2; omega)
    refine ⟨by simp [weightedPartitionRevList, prev, hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [weightedPartitionRevList, List.getD_cons_zero, Nat.sub_zero]
      rw [hdot, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    | succ j =>
      simp only [weightedPartitionRevList, List.getD_cons_succ, Nat.succ_sub_succ]
      exact hget j (by omega)

/-- Computable quadratic-time dynamic-programming evaluator for `weightedPartitionCount α n`,
using pure `Nat` arithmetic and Euler's divisor-sum recurrence for fast kernel evaluation via
`rfl`/`decide`. -/
def weightedPartitionCompute (α : ℕ → ℕ) (n : ℕ) : ℕ := (weightedPartitionRevList α n).headD 1

/-- Definitional unfolding of `Combinatorics.weightedPartitionCompute`. -/
theorem weightedPartitionCompute_def (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCompute α n = (weightedPartitionRevList α n).headD 1 := rfl

/-- `weightedPartitionCompute α n` equals `weightedPartitionCount α n` for all `α` and `n`. -/
@[simp, grind =] theorem weightedPartitionCompute_eq (α : ℕ → ℕ) (n : ℕ) :
    weightedPartitionCompute α n = weightedPartitionCount α n := by
  obtain ⟨hlen, hget⟩ := weightedPartitionRevList_spec α n
  rw [weightedPartitionCompute_def]
  have h0 := hget 0 (Nat.zero_le n)
  cases h : weightedPartitionRevList α n with
  | nil => rw [h] at hlen; simp at hlen
  | cons x xs => simpa [h] using h0

end Combinatorics

/-! ### Canonical combinatorial bridges to integer partitions and plane partitions -/

namespace PowerSeries

/-- **Bridge to ordinary integer partitions**: at constant weight `1`, `weightedPartitionSeries`
recovers `Nat.Partition.partitionSeries R` over every commutative ring `R`. -/
theorem weightedPartitionSeries_const_one (R : Type*) [CommRing R] :
    weightedPartitionSeries R (fun _ ↦ 1) = Nat.Partition.partitionSeries R := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := hasProd_weightedPartitionSeries (R := R) (fun _ ↦ 1)
  have h2 := Nat.Partition.hasProd_partitionSeries R
  have hterm :
      (fun i : ℕ ↦ ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) =
        fun m : ℕ ↦ (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ 1 : R⟦X⟧ˣ) : R⟦X⟧) := by
    ext1 m
    have hmul : (∑' j : ℕ, (X : R⟦X⟧) ^ ((m + 1) * j)) *
        ((oneSubXPowUnit R (m + 1) m.succ_ne_zero : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
      rw [val_oneSubXPowUnit]; simp_rw [pow_mul]
      exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    rw [pow_one]
    calc (∑' j : ℕ, (X : R⟦X⟧) ^ ((m + 1) * j))
        = (∑' j : ℕ, (X : R⟦X⟧) ^ ((m + 1) * j)) *
            (((oneSubXPowUnit R (m + 1) m.succ_ne_zero : R⟦X⟧ˣ) : R⟦X⟧) *
              (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
            rw [Units.mul_inv, mul_one]
      _ = (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
            rw [← mul_assoc, hmul, one_mul]
  rw [hterm] at h2; exact h1.unique h2

/-- **Bridge to MacMahon's series**: at identity weight `id`, `weightedPartitionSeries R id`
equals `macMahonSeries R` over every commutative ring `R`. -/
theorem weightedPartitionSeries_id_eq_macMahonSeries (R : Type*) [CommRing R] :
    weightedPartitionSeries R id = macMahonSeries R := by
  ext n; rw [coeff_weightedPartitionSeries_eq_coeff_prod id le_rfl, macMahonSeries_def, coeff_mk]
  rfl

/-- **Bridge to plane partitions**: at identity weight `id`, `weightedPartitionSeries R id` equals
`PlanePartition.generatingSeries R` over every commutative ring `R`. -/
theorem weightedPartitionSeries_id (R : Type*) [CommRing R] :
    weightedPartitionSeries R id = PlanePartition.generatingSeries R := by
  rw [weightedPartitionSeries_id_eq_macMahonSeries,
    PlanePartition.generatingSeries_eq_macMahonSeries]

end PowerSeries

namespace Combinatorics

/-- **Euler's partition bridge**: at constant weight `1`, `weightedPartitionCount (fun _ ↦ 1) n`
equals the ordinary integer partition number `Fintype.card n.Partition`. -/
theorem weightedPartitionCount_const_one (n : ℕ) :
    weightedPartitionCount (fun _ ↦ 1) n = Fintype.card n.Partition :=
  Nat.cast_injective (R := ℤ) <| by
    simpa using congrArg (PowerSeries.coeff n) (PowerSeries.weightedPartitionSeries_const_one ℤ)

/-- **MacMahon's plane-partition bridge**: at identity weight `id`, `weightedPartitionCount id n`
equals the plane partition count `Nat.card {π : PlanePartition // π.volume = n}`. -/
theorem weightedPartitionCount_id (n : ℕ) :
    weightedPartitionCount id n = Nat.card {π : PlanePartition // π.volume = n} :=
  Nat.cast_injective (R := ℤ) <| by
    simpa using congrArg (PowerSeries.coeff n) (PowerSeries.weightedPartitionSeries_id ℤ)

/-- Composition-surjection upper bound: for every `n ≥ 1`,
`weightedPartitionCount (fun _ ↦ 1) n ≤ 2 ^ (n - 1)`. -/
theorem weightedPartitionCount_const_one_le_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    weightedPartitionCount (fun _ ↦ 1) n ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [weightedPartitionCount_const_one]
  simpa only [composition_card, Nat.add_sub_cancel] using
    Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := k + 1))

/-- Unconditional exponential upper bound: `weightedPartitionCount (fun _ ↦ 1) n ≤ 2 ^ n`. -/
theorem weightedPartitionCount_const_one_le_two_pow (n : ℕ) :
    weightedPartitionCount (fun _ ↦ 1) n ≤ 2 ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    exact (weightedPartitionCount_const_one_le_two_pow_sub_one (Nat.succ_pos k)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

/-! ### Non-vacuity and separation witnesses -/

/-- At `n = 2`, `weightedPartitionCount (fun _ ↦ 1) 2 = 2`. -/
theorem weightedPartitionCount_const_one_two : weightedPartitionCount (fun _ ↦ 1) 2 = 2 := by
  rw [← weightedPartitionCompute_eq]; decide

/-- At `n = 2`, `weightedPartitionCount id 2 = 3`. -/
theorem weightedPartitionCount_id_two : weightedPartitionCount id 2 = 3 := by
  rw [← weightedPartitionCompute_eq]; decide

/-- At `n = 2`, `weightedPartitionCount (· ^ 2) 2 = 5`. -/
theorem weightedPartitionCount_sq_two : weightedPartitionCount (· ^ 2) 2 = 5 := by
  rw [← weightedPartitionCompute_eq]; decide

/-- At `n = 5`, `weightedPartitionCount (fun _ ↦ 1) 5 = 7` (via `weightedPartitionCompute`). -/
theorem weightedPartitionCount_const_one_five : weightedPartitionCount (fun _ ↦ 1) 5 = 7 := by
  rw [← weightedPartitionCompute_eq]; decide

/-- Restricting `id` to `{1}` gives `weightedPartitionCountOn {1} id 2 = 1`. -/
theorem weightedPartitionCountOn_singleton_one_id_two :
    weightedPartitionCountOn {1} id 2 = 1 := by
  rw [weightedPartitionCountOn_singleton_one (by decide : 1 ≤ id 1) 2]; decide

/-- Bundled non-vacuity and separation witness: at `n = 2`, the constant-`1`, identity, and square
weight sequences yield pairwise distinct counts `2`, `3`, `5`, and subset restriction to `{1}`
strictly drops `weightedPartitionCount id 2 = 3` down to `1`. -/
theorem exists_distinct_weightedPartitionCount_witness :
    weightedPartitionCount (fun _ ↦ 1) 2 = 2 ∧
      weightedPartitionCount id 2 = 3 ∧
      weightedPartitionCount (· ^ 2) 2 = 5 ∧
      weightedPartitionCount (fun _ ↦ 1) 2 ≠ weightedPartitionCount id 2 ∧
      weightedPartitionCount (fun _ ↦ 1) 2 ≠ weightedPartitionCount (· ^ 2) 2 ∧
      weightedPartitionCount id 2 ≠ weightedPartitionCount (· ^ 2) 2 ∧
      weightedPartitionCountOn {1} id 2 = 1 ∧
      weightedPartitionCountOn {1} id 2 ≠ weightedPartitionCount id 2 := by
  refine ⟨weightedPartitionCount_const_one_two, weightedPartitionCount_id_two,
    weightedPartitionCount_sq_two, ?_, ?_, ?_,
    weightedPartitionCountOn_singleton_one_id_two, ?_⟩ <;>
    simp [weightedPartitionCount_const_one_two, weightedPartitionCount_id_two,
      weightedPartitionCount_sq_two, weightedPartitionCountOn_singleton_one_id_two]

end Combinatorics

namespace PowerSeries

/-- Series-level separation witness over **every** nontrivial commutative ring `R` (regardless of
characteristic, since `3 - 2 = 1 ≠ 0` in `R`): `weightedPartitionSeries R id` differs from
`weightedPartitionSeries R (fun _ ↦ 1)`. -/
theorem weightedPartitionSeries_id_ne_const_one (R : Type*) [CommRing R] [Nontrivial R] :
    weightedPartitionSeries R id ≠ weightedPartitionSeries R (fun _ ↦ 1) := by
  intro h
  have h2 := congrArg (coeff 2) h
  rw [coeff_weightedPartitionSeries, coeff_weightedPartitionSeries,
    Combinatorics.weightedPartitionCount_id_two,
    Combinatorics.weightedPartitionCount_const_one_two] at h2
  have h1 : (1 : R) = 0 := by
    calc (1 : R) = (3 : R) - (2 : R) := by norm_num
      _ = 0 := sub_eq_zero.mpr (by simpa using h2)
  exact one_ne_zero h1

end PowerSeries
