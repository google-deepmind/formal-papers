module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Minimum and Maximum Uniform Spacings and Bounded-Density Spacing Bounds

Boundary order statistics, uniform spacings, extremal spacings (`minUniformSpacing`,
`maxUniformSpacing`, `minInternalSpacing`), exact survival laws and exponential tails for
independent standard uniform samples (`TauCeti.Probability.uniformMeasure 0 1`), convergence in
probability, nested-sequence almost-sure divergence via dyadic Borel–Cantelli, and bounded-density
collision and minimum-spacing bounds for independent non-identically distributed real variables.

## Main declarations

- `PaperLib.ProbabilityTheory.orderStatBoundary`, `PaperLib.ProbabilityTheory.uniformSpacing`,
  `PaperLib.ProbabilityTheory.minUniformSpacing`, `PaperLib.ProbabilityTheory.maxUniformSpacing`,
  `PaperLib.ProbabilityTheory.minInternalSpacing`: spacing functionals with `_def`, `@[simp]`
  evaluation and permutation-invariance lemmas, measurability, comparison
  (`PaperLib.ProbabilityTheory.minUniformSpacing_le_minInternalSpacing`), and prefix antitonicity
  (`PaperLib.ProbabilityTheory.minUniformSpacing_antitone_prefix`,
  `PaperLib.ProbabilityTheory.minInternalSpacing_antitone_prefix`).
- `PaperLib.ProbabilityTheory.measureReal_minUniformSpacing_gt_pi_uniformMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_minUniformSpacing_ge_pi_uniformMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_minUniformSpacing_gt_of_iid_uniformMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_minUniformSpacing_le_pi_uniformMeasure_le`: exact
  survival laws and linear lower-tail bound.
- `PaperLib.ProbabilityTheory.tendsto_measureReal_minUniformSpacing_gt_pi_uniformMeasure`,
  `PaperLib.ProbabilityTheory.ae_tendsto_mul_minUniformSpacing_atTop`: convergence in probability
  and almost-sure divergence of `n ^ (2 + η) * minUniformSpacing`.
- `PaperLib.ProbabilityTheory.measureReal_maxUniformSpacing_ge_le_pi_uniformMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_maxUniformSpacing_ge_le_of_iid_uniformMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_mul_maxUniformSpacing_ge_zero`: exponential
  upper tail and convergence in probability of `n ^ (1 - δ) * maxUniformSpacing` to `0`.
- `PaperLib.ProbabilityTheory.map_le_smul_volume_of_hasPDF_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_le_of_indepFun_bdd_density`,
  `PaperLib.ProbabilityTheory.measureReal_minInternalSpacing_le_of_bdd_density`,
  `PaperLib.ProbabilityTheory.measureReal_minUniformSpacing_le_of_bdd_density`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_minInternalSpacing_gt_of_bdd_density`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_minUniformSpacing_gt_of_bdd_density`,
  `PaperLib.ProbabilityTheory.ae_tendsto_mul_minInternalSpacing_atTop_of_bdd_density`,
  `PaperLib.ProbabilityTheory.ae_tendsto_mul_minUniformSpacing_atTop_of_bdd_density`:
  bounded-density collision, minimum-spacing, and divergence bounds.

## References

* David L. Donoho, Alon Kipnis, *The Impossibility Region for Detecting Sparse Mixtures using
  the Higher Criticism*, arXiv:2103.03218 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Boundary Order Statistics and Spacings -/

section Spacings

variable {n : ℕ}

/-- The boundary-augmented order statistics of `x : Fin n → ℝ`, placing `0` at index `0`, `1` at
`Fin.last (n + 1)`, and `TauCeti.orderStatistic ⟨i.1 - 1, _⟩ x` at `1 ≤ i.1 ≤ n`. -/
def orderStatBoundary (x : Fin n → ℝ) (i : Fin (n + 2)) : ℝ :=
  if h0 : i.val = 0 then 0
  else if hlast : i.val = n + 1 then 1
  else TauCeti.orderStatistic ⟨i.val - 1, by omega⟩ x

theorem orderStatBoundary_def (x : Fin n → ℝ) (i : Fin (n + 2)) :
    orderStatBoundary x i = if h0 : i.val = 0 then 0
      else if hlast : i.val = n + 1 then 1 else TauCeti.orderStatistic ⟨i.val - 1, by omega⟩ x :=
        (rfl)

@[simp] theorem orderStatBoundary_zero (x : Fin n → ℝ) : orderStatBoundary x 0 = 0 := by
  simp [orderStatBoundary_def]

@[simp] theorem orderStatBoundary_last (x : Fin n → ℝ) :
    orderStatBoundary x (Fin.last (n + 1)) = 1 := by simp [orderStatBoundary_def]

@[simp] theorem orderStatBoundary_castSucc_succ (x : Fin n → ℝ) (k : Fin n) :
    orderStatBoundary x k.castSucc.succ = TauCeti.orderStatistic k x := by
  rw [orderStatBoundary_def, dite_eq_right (by simp), dite_eq_right (by simp; omega)]; congr 1

/-- Interior evaluation of `orderStatBoundary` at index `k + 1` for `k < n`. -/
theorem orderStatBoundary_interior (x : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    orderStatBoundary x ⟨k + 1, by omega⟩ = TauCeti.orderStatistic ⟨k, hk⟩ x := by
  simpa using orderStatBoundary_castSucc_succ x ⟨k, hk⟩

@[simp] theorem orderStatBoundary_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin (n + 2)) : orderStatBoundary (x ∘ σ) i = orderStatBoundary x i := by
  simp only [orderStatBoundary_def, TauCeti.orderStatistic_comp_perm]

/-- Each boundary order statistic is a measurable function of the tuple. -/
@[fun_prop] theorem measurable_orderStatBoundary (i : Fin (n + 2)) :
    Measurable fun x : Fin n → ℝ ↦ orderStatBoundary x i := by
  simp only [orderStatBoundary_def]; split_ifs <;> fun_prop

/-- If all entries of `x` lie in `[0, 1]`, then `orderStatBoundary x` is monotone. -/
theorem monotone_orderStatBoundary {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    Monotone (orderStatBoundary x) := by
  intro i j hij
  have hmem : ∀ k : Fin n, TauCeti.orderStatistic k x ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    rw [TauCeti.orderStatistic_def]; exact hx _
  simp only [orderStatBoundary_def]
  split_ifs
  · rfl
  · norm_num
  · exact (hmem _).1
  · omega
  · rfl
  · omega
  · omega
  · exact (hmem _).2
  · rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort x (show (⟨i.val - 1, by omega⟩ : Fin n) ≤ ⟨j.val - 1, by omega⟩ from
      Nat.sub_le_sub_right hij 1)

/-- If all entries of `x` lie in `[0, 1]`, then every boundary order statistic lies in `[0, 1]`. -/
theorem orderStatBoundary_mem_Icc {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (i : Fin (n + 2)) : orderStatBoundary x i ∈ Icc (0 : ℝ) 1 :=
  ⟨by simpa using monotone_orderStatBoundary hx (Fin.zero_le i),
    by simpa using monotone_orderStatBoundary hx (Fin.le_last i)⟩

/-- The `i`-th uniform spacing of `x : Fin n → ℝ`: the difference between consecutive boundary
order statistics. -/
def uniformSpacing (x : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  orderStatBoundary x i.succ - orderStatBoundary x i.castSucc

theorem uniformSpacing_def (x : Fin n → ℝ) (i : Fin (n + 1)) :
    uniformSpacing x i = orderStatBoundary x i.succ - orderStatBoundary x i.castSucc := (rfl)

@[simp] theorem uniformSpacing_zero_of_zero (x : Fin 0 → ℝ) : uniformSpacing x 0 = 1 := by
  rw [uniformSpacing_def, show (0 : Fin 1).succ = Fin.last 1 from rfl,
    show (0 : Fin 1).castSucc = 0 from rfl, orderStatBoundary_last, orderStatBoundary_zero,
    sub_zero]

/-- The first uniform spacing of a nonempty tuple equals its least order statistic. -/
theorem uniformSpacing_zero (x : Fin (n + 1) → ℝ) :
    uniformSpacing x 0 = TauCeti.orderStatistic 0 x := by
  rw [uniformSpacing_def,
    show (0 : Fin (n + 2)).succ = (0 : Fin (n + 1)).castSucc.succ by ext; simp,
    show (0 : Fin (n + 2)).castSucc = 0 by ext; simp,
    orderStatBoundary_castSucc_succ, orderStatBoundary_zero, sub_zero]

/-- The last uniform spacing of a nonempty tuple equals `1` minus its greatest order statistic. -/
theorem uniformSpacing_last (x : Fin (n + 1) → ℝ) :
    uniformSpacing x (Fin.last (n + 1)) = 1 - TauCeti.orderStatistic (Fin.last n) x := by
  rw [uniformSpacing_def,
    show (Fin.last (n + 1) : Fin (n + 2)).succ = Fin.last (n + 2) by ext; simp,
    show (Fin.last (n + 1) : Fin (n + 2)).castSucc = (Fin.last n).castSucc.succ by ext; simp,
    orderStatBoundary_last, orderStatBoundary_castSucc_succ]

/-- Interior uniform spacings agree with adjacent differences of order statistics. -/
theorem uniformSpacing_interior (x : Fin n → ℝ) {k : ℕ} (hk : k + 1 < n) :
    uniformSpacing x ⟨k + 1, by omega⟩ =
      TauCeti.orderStatistic ⟨k + 1, hk⟩ x - TauCeti.orderStatistic ⟨k, by omega⟩ x := by
  rw [uniformSpacing_def, show (⟨k + 1, by omega⟩ : Fin (n + 1)).succ = ⟨k + 2, by omega⟩ from rfl,
    show (⟨k + 1, by omega⟩ : Fin (n + 1)).castSucc = ⟨k + 1, by omega⟩ from rfl,
    orderStatBoundary_interior x hk, orderStatBoundary_interior x (by omega)]

@[simp] theorem uniformSpacing_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin (n + 1)) : uniformSpacing (x ∘ σ) i = uniformSpacing x i := by
  simp only [uniformSpacing_def, orderStatBoundary_comp_perm]

/-- Each uniform spacing is a measurable function of the tuple. -/
@[fun_prop] theorem measurable_uniformSpacing (i : Fin (n + 1)) :
    Measurable fun x : Fin n → ℝ ↦ uniformSpacing x i :=
  (measurable_orderStatBoundary i.succ).sub (measurable_orderStatBoundary i.castSucc)

private theorem sum_fin_sub_succ {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ f i.castSucc), show (Fin.last m).succ = Fin.last (m + 1) by ext; simp,
      show (0 : Fin (m + 1)).castSucc = 0 from rfl]; ring

/-- The `n + 1` uniform spacings of any tuple `x : Fin n → ℝ` sum to `1`. -/
theorem sum_uniformSpacing (x : Fin n → ℝ) : ∑ i : Fin (n + 1), uniformSpacing x i = 1 := by
  simp only [uniformSpacing_def]
  rw [sum_fin_sub_succ, orderStatBoundary_last, orderStatBoundary_zero, sub_zero]

/-- If all entries of `x` lie in `[0, 1]`, then every uniform spacing is nonnegative. -/
theorem uniformSpacing_nonneg {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (i : Fin (n + 1)) : 0 ≤ uniformSpacing x i :=
  sub_nonneg.mpr (monotone_orderStatBoundary hx (Fin.castSucc_le_succ i))

/-- If all entries of `x` lie in `[0, 1]`, then every uniform spacing is at most `1`. -/
theorem uniformSpacing_le_one {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (i : Fin (n + 1)) : uniformSpacing x i ≤ 1 := by
  rw [uniformSpacing_def]
  linarith [(orderStatBoundary_mem_Icc hx i.succ).2, (orderStatBoundary_mem_Icc hx i.castSucc).1]

/-- The minimum uniform spacing of a tuple `x : Fin n → ℝ`. -/
def minUniformSpacing (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (uniformSpacing x)

theorem minUniformSpacing_def (x : Fin n → ℝ) :
    minUniformSpacing x = Finset.univ.inf' Finset.univ_nonempty (uniformSpacing x) := (rfl)

/-- Every uniform spacing is bounded below by `minUniformSpacing`. -/
theorem minUniformSpacing_le (x : Fin n → ℝ) (i : Fin (n + 1)) :
    minUniformSpacing x ≤ uniformSpacing x i := Finset.inf'_le _ (Finset.mem_univ i)

theorem le_minUniformSpacing_iff (x : Fin n → ℝ) (t : ℝ) :
    t ≤ minUniformSpacing x ↔ ∀ i : Fin (n + 1), t ≤ uniformSpacing x i := by
  simp [minUniformSpacing_def]

theorem lt_minUniformSpacing_iff (x : Fin n → ℝ) (t : ℝ) :
    t < minUniformSpacing x ↔ ∀ i : Fin (n + 1), t < uniformSpacing x i := by
  simp [minUniformSpacing_def]

theorem minUniformSpacing_le_iff (x : Fin n → ℝ) (t : ℝ) :
    minUniformSpacing x ≤ t ↔ ∃ i : Fin (n + 1), uniformSpacing x i ≤ t := by
  simp [minUniformSpacing_def]

@[simp] theorem minUniformSpacing_zero (x : Fin 0 → ℝ) : minUniformSpacing x = 1 :=
  le_antisymm ((minUniformSpacing_le x 0).trans_eq (uniformSpacing_zero_of_zero x))
    ((le_minUniformSpacing_iff x 1).mpr fun i ↦ by
      rw [show i = 0 from Fin.ext (by omega), uniformSpacing_zero_of_zero])

@[simp] theorem minUniformSpacing_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    minUniformSpacing (x ∘ σ) = minUniformSpacing x := by
  simp only [minUniformSpacing_def, uniformSpacing_comp_perm]

/-- The minimum uniform spacing is a measurable function of the tuple. -/
@[fun_prop] theorem measurable_minUniformSpacing :
    Measurable (minUniformSpacing : (Fin n → ℝ) → ℝ) := by
  rw [show (minUniformSpacing : (Fin n → ℝ) → ℝ) =
      Finset.univ.inf' Finset.univ_nonempty fun i x ↦ uniformSpacing x i by
    funext x; simp [minUniformSpacing_def]]
  exact Finset.inf'_induction Finset.univ_nonempty _ (p := Measurable)
    (fun _ hf _ hg ↦ hf.inf hg) fun i _ ↦ measurable_uniformSpacing i

/-- If all entries of `x` lie in `[0, 1]`, then `minUniformSpacing x` is nonnegative. -/
theorem minUniformSpacing_nonneg {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    0 ≤ minUniformSpacing x := (le_minUniformSpacing_iff x 0).mpr (uniformSpacing_nonneg hx)

/-- The minimum uniform spacing of any tuple `x : Fin n → ℝ` is at most `1 / (n + 1)`. -/
theorem minUniformSpacing_le_div (x : Fin n → ℝ) :
    minUniformSpacing x ≤ 1 / ((n : ℝ) + 1) := by
  rw [le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  calc ((n : ℝ) + 1) * minUniformSpacing x = ∑ _i : Fin (n + 1), minUniformSpacing x := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : Fin (n + 1), uniformSpacing x i :=
        Finset.sum_le_sum fun i _ ↦ minUniformSpacing_le x i
    _ = 1 := sum_uniformSpacing x

/-- The maximum uniform spacing of a tuple `x : Fin n → ℝ`. -/
def maxUniformSpacing (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (uniformSpacing x)

theorem maxUniformSpacing_def (x : Fin n → ℝ) :
    maxUniformSpacing x = Finset.univ.sup' Finset.univ_nonempty (uniformSpacing x) := (rfl)

/-- Every uniform spacing is bounded above by `maxUniformSpacing`. -/
theorem le_maxUniformSpacing (x : Fin n → ℝ) (i : Fin (n + 1)) :
    uniformSpacing x i ≤ maxUniformSpacing x := Finset.le_sup' _ (Finset.mem_univ i)

theorem maxUniformSpacing_le_iff (x : Fin n → ℝ) (t : ℝ) :
    maxUniformSpacing x ≤ t ↔ ∀ i : Fin (n + 1), uniformSpacing x i ≤ t := by
  simp [maxUniformSpacing_def]

theorem le_maxUniformSpacing_iff (x : Fin n → ℝ) (t : ℝ) :
    t ≤ maxUniformSpacing x ↔ ∃ i : Fin (n + 1), t ≤ uniformSpacing x i := by
  simp [maxUniformSpacing_def]

@[simp] theorem maxUniformSpacing_zero (x : Fin 0 → ℝ) : maxUniformSpacing x = 1 :=
  le_antisymm ((maxUniformSpacing_le_iff x 1).mpr fun i ↦ by
      rw [show i = 0 from Fin.ext (by omega), uniformSpacing_zero_of_zero])
    ((uniformSpacing_zero_of_zero x).symm.le.trans (le_maxUniformSpacing x 0))

@[simp] theorem maxUniformSpacing_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    maxUniformSpacing (x ∘ σ) = maxUniformSpacing x := by
  simp only [maxUniformSpacing_def, uniformSpacing_comp_perm]

/-- The maximum uniform spacing is a measurable function of the tuple. -/
@[fun_prop] theorem measurable_maxUniformSpacing :
    Measurable (maxUniformSpacing : (Fin n → ℝ) → ℝ) := by
  rw [show (maxUniformSpacing : (Fin n → ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i x ↦ uniformSpacing x i by
    funext x; simp [maxUniformSpacing_def]]
  exact Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦ measurable_uniformSpacing i

/-- If all entries of `x` lie in `[0, 1]`, then `maxUniformSpacing x ≤ 1`. -/
theorem maxUniformSpacing_le_one {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    maxUniformSpacing x ≤ 1 := (maxUniformSpacing_le_iff x 1).mpr (uniformSpacing_le_one hx)

/-- The minimum internal spacing of `x : Fin n → ℝ`: the infimum of the `n - 1` adjacent
order-statistic gaps when `2 ≤ n`, and `1` when `n < 2`. -/
def minInternalSpacing (x : Fin n → ℝ) : ℝ :=
  if h : 2 ≤ n then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin (n - 1) ↦
      TauCeti.orderStatistic ⟨i.val + 1, by omega⟩ x - TauCeti.orderStatistic ⟨i.val, by omega⟩ x
  else 1

theorem minInternalSpacing_def (x : Fin n → ℝ) :
    minInternalSpacing x = if h : 2 ≤ n then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin (n - 1) ↦
        TauCeti.orderStatistic ⟨i.val + 1, by omega⟩ x - TauCeti.orderStatistic ⟨i.val, by omega⟩ x
    else 1 := (rfl)

/-- For tuples of length `n < 2`, `minInternalSpacing` takes the default value `1`. -/
theorem minInternalSpacing_of_lt (h : n < 2) (x : Fin n → ℝ) : minInternalSpacing x = 1 := by
  rw [minInternalSpacing_def, dite_eq_right (by omega)]

@[simp] theorem minInternalSpacing_zero (x : Fin 0 → ℝ) : minInternalSpacing x = 1 :=
  minInternalSpacing_of_lt (by omega) x

@[simp] theorem minInternalSpacing_one (x : Fin 1 → ℝ) : minInternalSpacing x = 1 :=
  minInternalSpacing_of_lt (by omega) x

theorem minInternalSpacing_le_iff (hn : 2 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    minInternalSpacing x ≤ t ↔ ∃ i : Fin (n - 1),
      TauCeti.orderStatistic ⟨i.val + 1, by omega⟩ x -
        TauCeti.orderStatistic ⟨i.val, by omega⟩ x ≤ t := by
  rw [minInternalSpacing_def, dite_eq_left hn, Finset.inf'_le_iff]; simp

@[simp] theorem minInternalSpacing_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    minInternalSpacing (x ∘ σ) = minInternalSpacing x := by
  simp only [minInternalSpacing_def, TauCeti.orderStatistic_comp_perm]

/-- The minimum internal spacing is a measurable function of the tuple. -/
@[fun_prop] theorem measurable_minInternalSpacing :
    Measurable (minInternalSpacing : (Fin n → ℝ) → ℝ) := by
  by_cases hn : 2 ≤ n
  · have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    rw [show (minInternalSpacing : (Fin n → ℝ) → ℝ) = Finset.univ.inf' hne fun i x ↦
        TauCeti.orderStatistic ⟨i.val +
          1, by omega⟩ x - TauCeti.orderStatistic ⟨i.val, by omega⟩ x by
      funext x; rw [minInternalSpacing_def, dite_eq_left hn]; simp]
    exact Finset.inf'_induction hne _ (p := Measurable) (fun _ hf _ hg ↦ hf.inf hg) fun i _ ↦
      (TauCeti.measurable_orderStatistic _).sub (TauCeti.measurable_orderStatistic _)
  · rw [show (minInternalSpacing : (Fin n → ℝ) → ℝ) = fun _ ↦ 1 from
      funext (minInternalSpacing_of_lt (by omega))]
    exact measurable_const

/-- For `2 ≤ n`, `minInternalSpacing x ≤ t` holds if and only if some pair of distinct entries
of `x` lies at distance at most `t`. -/
theorem minInternalSpacing_le_iff_exists_abs_sub_le (hn : 2 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    minInternalSpacing x ≤ t ↔ ∃ i j : Fin n, i ≠ j ∧ |x i - x j| ≤ t := by
  rw [minInternalSpacing_le_iff hn]; let σ := Tuple.sort x
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨σ ⟨k.val + 1, by omega⟩, σ ⟨k.val, by omega⟩, fun h ↦ by
      have := σ.injective h; simp [Fin.ext_iff] at this, ?_⟩
    have hle : x (σ ⟨k.val, by omega⟩) ≤ x (σ ⟨k.val + 1, by omega⟩) :=
      Tuple.monotone_sort x (Nat.le_succ _)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; simpa only [TauCeti.orderStatistic_def] using hk
  · rintro ⟨i, j, hij, hdist⟩
    wlog hlt : σ.symm i < σ.symm j generalizing i j
    · exact this j i hij.symm (by rwa [abs_sub_comm])
        (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hij (σ.symm.injective h.symm))
    refine ⟨⟨(σ.symm i).val, by omega⟩, ?_⟩
    have h1 : x (σ ⟨(σ.symm i).val + 1, by omega⟩) ≤ x (σ (σ.symm j)) :=
      Tuple.monotone_sort x (show (⟨(σ.symm i).val + 1, by omega⟩ : Fin n) ≤ σ.symm j from hlt)
    have hle : x (σ (σ.symm i)) ≤ x (σ (σ.symm j)) := Tuple.monotone_sort x hlt.le
    simp only [Equiv.apply_symm_apply] at h1 hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    simp only [TauCeti.orderStatistic_def]
    have h0 : x (σ ⟨(σ.symm i).val, by omega⟩) = x i := by simp [σ]
    linarith

/-- The minimum uniform spacing never exceeds the minimum internal spacing. -/
theorem minUniformSpacing_le_minInternalSpacing (x : Fin n → ℝ) :
    minUniformSpacing x ≤ minInternalSpacing x := by
  by_cases hn : 2 ≤ n
  · rw [minInternalSpacing_def, dite_eq_left hn, Finset.le_inf'_iff]
    exact fun i _ ↦ by
      rw [← uniformSpacing_interior x (k := i.val) (by omega)]
      exact minUniformSpacing_le x ⟨i.val + 1, by omega⟩
  · rw [minInternalSpacing_of_lt (by omega)]
    exact (minUniformSpacing_le_div x).trans
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- For `1 ≤ n`, `minUniformSpacing x ≤ t` holds if and only if some entry is at most `t`,
at least `1 - t`, or within `t` of another distinct entry. -/
theorem minUniformSpacing_le_iff_exists (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    minUniformSpacing x ≤ t ↔ (∃ i : Fin n, x i ≤ t) ∨ (∃ i : Fin n, 1 - x i ≤ t) ∨
      (∃ i j : Fin n, i ≠ j ∧ |x i - x j| ≤ t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  constructor
  · intro h; obtain ⟨k, hk⟩ := (minUniformSpacing_le_iff x t).mp h
    by_cases hk0 : k.val = 0
    · rw [show k = 0 from Fin.ext hk0, uniformSpacing_zero, TauCeti.orderStatistic_def] at hk
      exact Or.inl ⟨Tuple.sort x 0, hk⟩
    · by_cases hkl : k.val = m + 1
      · rw [show k = Fin.last (m + 1) from Fin.ext hkl, uniformSpacing_last,
          TauCeti.orderStatistic_def] at hk
        exact Or.inr (Or.inl ⟨Tuple.sort x (Fin.last m), hk⟩)
      · have hm2 : 2 ≤ m + 1 := by omega
        rw [show k = ⟨(k.val - 1) + 1, by omega⟩ by ext; simp; omega,
          uniformSpacing_interior x (by omega)] at hk
        exact Or.inr (Or.inr ((minInternalSpacing_le_iff_exists_abs_sub_le hm2 x t).mp
          ((minInternalSpacing_le_iff hm2 x t).mpr ⟨⟨k.val - 1, by omega⟩, hk⟩)))
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hdist⟩)
    · exact (minUniformSpacing_le x 0).trans (by
        rw [uniformSpacing_zero, TauCeti.orderStatistic_zero]
        exact (Finset.inf'_le x (Finset.mem_univ i)).trans hi)
    · exact (minUniformSpacing_le x (Fin.last (m + 1))).trans (by
        rw [uniformSpacing_last, TauCeti.orderStatistic_last]
        linarith [Finset.le_sup' x (Finset.mem_univ i)])
    · have hm2 : 2 ≤ m + 1 := by
        by_contra hlt; have : m = 0 := by omega
        subst this; exact hij (Fin.ext (by omega))
      exact (minUniformSpacing_le_minInternalSpacing x).trans
        ((minInternalSpacing_le_iff_exists_abs_sub_le hm2 x t).mpr ⟨i, j, hij, hdist⟩)

/-- Adding more points cannot increase the minimum uniform spacing. -/
theorem minUniformSpacing_antitone_prefix (x : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    minUniformSpacing (fun i : Fin n ↦ x i) ≤ minUniformSpacing (fun i : Fin m ↦ x i) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [minUniformSpacing_zero]
    exact (minUniformSpacing_le_div _).trans
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  · set t := minUniformSpacing (fun i : Fin m ↦ x i)
    rw [minUniformSpacing_le_iff_exists (by omega) _ t]
    rcases (minUniformSpacing_le_iff_exists hm _ t).mp le_rfl with
      ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hdist⟩
    · exact Or.inl ⟨Fin.castLE hmn i, hi⟩
    · exact Or.inr (Or.inl ⟨Fin.castLE hmn i, hi⟩)
    · exact Or.inr (Or.inr ⟨Fin.castLE hmn i, Fin.castLE hmn j,
        fun h ↦ hij (Fin.castLE_injective hmn h), hdist⟩)

/-- Adding more points cannot increase the minimum internal spacing once `2 ≤ m`. -/
theorem minInternalSpacing_antitone_prefix (x : ℕ → ℝ) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    minInternalSpacing (fun i : Fin n ↦ x i) ≤ minInternalSpacing (fun i : Fin m ↦ x i) := by
  set t := minInternalSpacing (fun i : Fin m ↦ x i)
  obtain ⟨i, j, hij, hdist⟩ := (minInternalSpacing_le_iff_exists_abs_sub_le hm _ t).mp le_rfl
  exact (minInternalSpacing_le_iff_exists_abs_sub_le (hm.trans hmn) _ t).mpr
    ⟨Fin.castLE hmn i, Fin.castLE hmn j, fun h ↦ hij (Fin.castLE_injective hmn h), hdist⟩

end Spacings

/-! ### Exact Survival Law of the Minimum Uniform Spacing -/

section MinSpacingLaw

private theorem ae_mem_Icc_pi_uniformMeasure (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) (i := i)
    |>.eventually TauCeti.Probability.ae_mem_Ioc_uniformMeasure).mono fun _ hx ↦
    Ioc_subset_Icc_self hx

private theorem orderStatistic_eq_self_of_monotone {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y)
    (k : Fin n) : TauCeti.orderStatistic k y = y k := by
  rw [TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort y)
    (show Monotone (y ∘ Equiv.refl (Fin n)) from hy)) k

private theorem pi_nnreal_smul_volume (n : ℕ) (a : ℝ≥0) :
    Measure.pi (fun _ : Fin n ↦ a • (volume : Measure ℝ)) =
      a ^ n • (volume : Measure (Fin n → ℝ)) := by
  change Measure.pi (fun _ : Fin n ↦ a • (volume : Measure ℝ)) =
    a ^ n • Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ a • (volume : Measure ℝ)) fun s _ ↦ ?_
  simp only [smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem preimage_affine_ordered_cube (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : ((n : ℝ) + 1) * t < 1) :
    (fun z : Fin n → ℝ ↦ fun i : Fin n ↦
        (1 - ((n : ℝ) + 1) * t) * z i + ((i.val : ℝ) + 1) * t) ⁻¹'
      {y : Fin n → ℝ | StrictMono y ∧ (∀ i, y i ∈ Ioo (0 : ℝ) 1) ∧ t < minUniformSpacing y} =
      {z : Fin n → ℝ | StrictMono z ∧ ∀ i, z i ∈ Ioo (0 : ℝ) 1} := by
  set c : ℝ := 1 - ((n : ℝ) + 1) * t; have hc : 0 < c := by linarith
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ c * z i + ((i.val : ℝ) + 1) * t
  ext z; simp only [mem_preimage, mem_ofPred_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ ⟨fun i _ _ ↦ i.elim0, fun i ↦ i.elim0⟩, fun _ ↦
      ⟨fun i _ _ ↦ i.elim0, fun i ↦ i.elim0, by rw [minUniformSpacing_zero]; simp at ht1; linarith⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hcast : ((m.succ : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    have hc' : 0 < 1 - ((m : ℝ) + 1 + 1) * t := by simpa only [c, hcast] using hc
    constructor
    · rintro ⟨hΦmono, -, hΦmin⟩
      have hΦord := orderStatistic_eq_self_of_monotone hΦmono.monotone
      have hsp := (lt_minUniformSpacing_iff (Φ z) t).mp hΦmin
      have hzmono : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
        have hk := hsp ⟨k.val + 1, by omega⟩
        rw [uniformSpacing_interior (Φ z) (by omega), hΦord, hΦord] at hk
        simp only [Nat.cast_add, Nat.cast_one] at hk
        rw [show (⟨k.val + 1, by omega⟩ : Fin (m + 1)) = k.succ from rfl,
          show (⟨k.val, by omega⟩ : Fin (m + 1)) = k.castSucc from rfl] at hk; nlinarith
      refine ⟨hzmono, fun i ↦ ?_⟩
      have h0 : 0 < z 0 := by
        have hk := hsp 0; rw [uniformSpacing_zero, hΦord] at hk
        simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul] at hk; nlinarith
      have hlast : z (Fin.last m) < 1 := by
        have hk := hsp (Fin.last (m + 1)); rw [uniformSpacing_last, hΦord] at hk
        simp only [Fin.val_last, c, hcast] at hk; nlinarith
      exact ⟨h0.trans_le (hzmono.monotone (Fin.zero_le i)),
        (hzmono.monotone (Fin.le_last i)).trans_lt hlast⟩
    · rintro ⟨hzmono, hzmem⟩
      have hΦmono : StrictMono (Φ z) := fun i j hij ↦ by
        have hzi := hzmono hij; have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
        simp only [Φ]; nlinarith
      have hΦmem : ∀ i : Fin (m + 1), Φ z i ∈ Ioo (0 : ℝ) 1 := fun i ↦ by
        have hi := hzmem i; have hi1 : (i.val : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast i.isLt
        have hct : c = 1 - ((m : ℝ) + 2) * t := by simp only [c, hcast]; ring
        exact ⟨by simp only [Φ]; nlinarith [hi.1, Nat.cast_nonneg (α := ℝ) i.val],
          by simp only [Φ]; nlinarith [hi.2, hct]⟩
      have hΦord := orderStatistic_eq_self_of_monotone hΦmono.monotone
      refine ⟨hΦmono, hΦmem, (lt_minUniformSpacing_iff (Φ z) t).mpr fun k ↦ ?_⟩
      by_cases hk0 : k.val = 0
      · rw [show k = 0 from Fin.ext hk0, uniformSpacing_zero, hΦord]
        simp only [Φ, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]; nlinarith [(hzmem 0).1]
      · by_cases hkl : k.val = m + 1
        · rw [show k = Fin.last (m + 1) from Fin.ext hkl, uniformSpacing_last, hΦord]
          simp only [Φ, Fin.val_last, c, hcast]; nlinarith [(hzmem (Fin.last m)).2]
        · rw [show k = ⟨(k.val - 1) + 1, by omega⟩ by ext; simp; omega,
            uniformSpacing_interior (Φ z) (by omega), hΦord, hΦord]
          have hlt := hzmono (show (⟨k.val - 1, by omega⟩ : Fin (m + 1)) < ⟨(k.val - 1) +
            1, by omega⟩
            from Nat.lt_succ_self _)
          simp only [Φ, Nat.cast_add, Nat.cast_one]; nlinarith

/-- Exact survival probability for `t < minUniformSpacing` on the `n`-fold standard uniform
product space whenever `0 ≤ t` and `(n + 1) * t < 1` (including `n = 0`). -/
theorem measureReal_minUniformSpacing_gt_pi_uniformMeasure_of_lt (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : ((n : ℝ) + 1) * t < 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | t < minUniformSpacing x} = (1 - ((n : ℝ) + 1) * t) ^ n := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  let Δ : Set (Fin n → ℝ) := {y | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}
  let Δt : Set (Fin n → ℝ) :=
    {y | StrictMono y ∧ (∀ i, y i ∈ Ioo (0 : ℝ) 1) ∧ t < minUniformSpacing y}
  have hS : Measurable S := by fun_prop
  have hΔ : MeasurableSet Δ :=
    TauCeti.measurableSet_setOf_strictMono_and_forall_mem measurableSet_Ioo
  have hgt : MeasurableSet {y : Fin n → ℝ | t < minUniformSpacing y} :=
    measurable_minUniformSpacing measurableSet_Ioi
  have hΔt : MeasurableSet Δt := by
    rw [show Δt = Δ ∩ {y | t < minUniformSpacing y} by ext y; simp [Δ, Δt, and_assoc]]
    exact hΔ.inter hgt
  have hmap : μ.map S = (n.factorial : ℝ≥0∞) • (volume : Measure (Fin n → ℝ)).restrict Δ := by
    rw [TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n,
      withDensity_indicator hΔ, withDensity_const]
  have hvolΔ : (n.factorial : ℝ≥0∞) * volume Δ = 1 := by
    have h1 : (μ.map S) univ = 1 := by
      rw [Measure.map_apply hS MeasurableSet.univ, preimage_univ, measure_univ]
    rwa [hmap, smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h1
  set c : ℝ := 1 - ((n : ℝ) + 1) * t; have hc : 0 < c := by linarith
  let φ : Fin n → ℝ → ℝ := fun i u ↦ c * u + ((i.val : ℝ) + 1) * t
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ φ i (z i)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun i ↦ (measurable_const.mul (measurable_pi_apply i)).add measurable_const
  let cinv : ℝ≥0 := Real.toNNReal c⁻¹
  have hcoord : ∀ i : Fin n, (volume : Measure ℝ).map (φ i) = cinv • volume := fun i ↦ by
    rw [TauCeti.map_volume_mul_add hc.ne', abs_of_pos (inv_pos.mpr hc), ENNReal.ofReal]; rfl
  have hΦ_map : (volume : Measure (Fin n → ℝ)).map Φ =
      (ENNReal.ofReal c⁻¹) ^ n • (volume : Measure (Fin n → ℝ)) := by
    have : ∀ i : Fin n, SigmaFinite ((volume : Measure ℝ).map (φ i)) := fun i ↦ by
      rw [hcoord i]; infer_instance
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).map (fun z i ↦ φ i (z i)) = _
    rw [Measure.pi_map_pi (f := φ) fun i ↦ by fun_prop]; simp_rw [hcoord]
    rw [pi_nnreal_smul_volume n cinv, ENNReal.ofReal]; rfl
  have hvolΔt : volume Δt = (ENNReal.ofReal c) ^ n * volume Δ := by
    have hpre : Φ ⁻¹' Δt = Δ := preimage_affine_ordered_cube n ht0 ht1
    have h1 : (ENNReal.ofReal c⁻¹) ^ n * volume Δt = volume Δ := by
      rw [← hpre, ← Measure.map_apply hΦ_meas hΔt, hΦ_map, smul_apply, smul_eq_mul]
    calc volume Δt = ((ENNReal.ofReal c) ^ n * (ENNReal.ofReal c⁻¹) ^ n) * volume Δt := by
          rw [← mul_pow, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
            ENNReal.ofReal_one, one_pow, one_mul]
      _ = (ENNReal.ofReal c) ^ n * volume Δ := by rw [mul_assoc, h1]
  have hpreS : S ⁻¹' {y | t < minUniformSpacing y} = {x | t < minUniformSpacing x} := by
    ext x; simp only [mem_preimage, mem_ofPred_eq]
    rw [show S x = x ∘ Tuple.sort x from funext fun i ↦ TauCeti.orderStatistic_def i x,
      minUniformSpacing_comp_perm]
  have hμ : μ {x | t < minUniformSpacing x} = ENNReal.ofReal (c ^ n) := calc
    μ {x | t < minUniformSpacing x}
        = (μ.map S) {y | t < minUniformSpacing y} := by rw [Measure.map_apply hS hgt, hpreS]
    _ = (n.factorial : ℝ≥0∞) * volume ({y | t < minUniformSpacing y} ∩ Δ) := by
        rw [hmap, smul_apply, smul_eq_mul, Measure.restrict_apply hgt]
    _ = (n.factorial : ℝ≥0∞) * volume Δt := by congr 2; ext y; simp [Δ, Δt]; tauto
    _ = (ENNReal.ofReal c) ^ n * ((n.factorial : ℝ≥0∞) * volume Δ) := by rw [hvolΔt]; ring
    _ = ENNReal.ofReal (c ^ n) := by rw [hvolΔ, mul_one, ENNReal.ofReal_pow hc.le]
  rw [measureReal_def, hμ, ENNReal.toReal_ofReal (pow_nonneg hc.le n)]

/-- **Exact survival law of the minimum uniform spacing** (`t < minUniformSpacing`):
for `1 ≤ n` independent standard uniform variables and `0 ≤ t` with `(n + 1) * t ≤ 1`,
the probability that every spacing strictly exceeds `t` equals `(1 - (n + 1) * t) ^ n`. -/
theorem measureReal_minUniformSpacing_gt_pi_uniformMeasure (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : ((n : ℝ) + 1) * t ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | t < minUniformSpacing x} = (1 - ((n : ℝ) + 1) * t) ^ n := by
  rcases ht1.lt_or_eq with hlt | heq
  · exact measureReal_minUniformSpacing_gt_pi_uniformMeasure_of_lt n ht0 hlt
  · have hempty : {x : Fin n → ℝ | t < minUniformSpacing x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [show t = 1 / ((n : ℝ) + 1) by rw [eq_div_iff (by positivity)]; linarith]
      exact minUniformSpacing_le_div x
    rw [hempty, measureReal_empty, heq, sub_self, zero_pow (by omega)]

/-- **Exact survival law of the minimum uniform spacing** (`t ≤ minUniformSpacing`):
for every `n : ℕ` (including `n = 0`) and `0 ≤ t` with `(n + 1) * t ≤ 1`, the probability that
every spacing is at least `t` equals `(1 - (n + 1) * t) ^ n`. -/
theorem measureReal_minUniformSpacing_ge_pi_uniformMeasure (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : ((n : ℝ) + 1) * t ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | t ≤ minUniformSpacing x} = (1 - ((n : ℝ) + 1) * t) ^ n := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  rcases ht0.eq_or_lt with rfl | htpos
  · rw [measureReal_congr (ae_eq_univ.mpr ((ae_mem_Icc_pi_uniformMeasure n).mono fun _ hx ↦
      minUniformSpacing_nonneg hx)), probReal_univ]; simp
  · apply le_antisymm
    · let s : ℕ → ℝ := fun k ↦ t * (1 - 1 / ((k : ℝ) + 2))
      have hle : ∀ k : ℕ, μ.real {x | t ≤ minUniformSpacing x} ≤
          (1 - ((n : ℝ) + 1) * s k) ^ n := fun k ↦ by
        have hs0 : 0 ≤ s k :=
          mul_nonneg htpos.le (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
        have hst : s k < t := by have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
                                 nlinarith
        exact (measureReal_mono fun _ hx ↦ hst.trans_le hx).trans_eq
          (measureReal_minUniformSpacing_gt_pi_uniformMeasure_of_lt n hs0
            (lt_of_lt_of_le (by nlinarith) ht1))
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, add_assoc, one_add_one_eq_two] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0)).comp
            (tendsto_add_atTop_nat 1)
      have hs_tendsto : Tendsto s atTop (𝓝 t) := by
        simpa only [s, sub_zero, mul_one] using
          (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
      exact ge_of_tendsto' ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hs_tendsto)).pow n) hle
    · rcases ht1.lt_or_eq with hlt | heq
      · rw [← measureReal_minUniformSpacing_gt_pi_uniformMeasure_of_lt n ht0 hlt]
        exact measureReal_mono fun _ (hx : t < _) ↦ hx.le
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [Nat.cast_zero, zero_add, one_mul] at heq; subst heq
          rw [show {x : Fin 0 → ℝ | (1 : ℝ) ≤ minUniformSpacing x} = univ by ext x; simp,
            probReal_univ]; simp
        · rw [heq, sub_self, zero_pow hn.ne']; exact measureReal_nonneg

/-- Random-variable form of `measureReal_minUniformSpacing_gt_pi_uniformMeasure` for an
independent family of `1 ≤ n` standard uniform variables. -/
theorem measureReal_minUniformSpacing_gt_of_iid_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : ((n : ℝ) + 1) * t ≤ 1) :
    P.real {ω | t < minUniformSpacing (fun i ↦ U i ω)} = (1 - ((n : ℝ) + 1) * t) ^ n := by
  rw [(hindep.hasLaw_pi hlaw).measureReal_eq (p := fun x ↦ t < minUniformSpacing x)
    (measurable_minUniformSpacing measurableSet_Ioi)]
  exact measureReal_minUniformSpacing_gt_pi_uniformMeasure n hn ht0 ht1

/-- Linear upper bound on the lower tail of `minUniformSpacing` under `1 ≤ n` independent
standard uniform coordinates. -/
theorem measureReal_minUniformSpacing_le_pi_uniformMeasure_le (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | minUniformSpacing x ≤ t} ≤ (n : ℝ) * ((n : ℝ) + 1) * t := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  by_cases ht1 : ((n : ℝ) + 1) * t ≤ 1
  · have hadd := measureReal_add_measureReal_compl (μ := μ)
      (s := {x | t < minUniformSpacing x}) (measurable_minUniformSpacing measurableSet_Ioi)
    rw [probReal_univ, show {x : Fin n → ℝ | t < minUniformSpacing x}ᶜ =
      {x | minUniformSpacing x ≤ t} by ext x; simp [not_lt]] at hadd
    have hgt := measureReal_minUniformSpacing_gt_pi_uniformMeasure n hn ht0 ht1
    have hbern : 1 - (n : ℝ) * ((n : ℝ) + 1) * t ≤ (1 - ((n : ℝ) + 1) * t) ^ n := by
      simpa only [sub_eq_add_neg, mul_neg, mul_assoc] using
        one_add_mul_le_pow (a := -(((n : ℝ) + 1) * t)) (by linarith) n
    linarith
  · push Not at ht1
    have hle1 : μ.real {x | minUniformSpacing x ≤ t} ≤ 1 := by
      rw [← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)
    linarith [one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) ht1.le]

/-- Non-vacuity witness for `measureReal_minUniformSpacing_gt_pi_uniformMeasure`: for `n = 2`
independent standard uniform samples, the probability that every spacing exceeds `1 / 6` is
exactly `1 / 4`. -/
private theorem measureReal_minUniformSpacing_gt_two_witness :
    (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {x | (1 / 6 : ℝ) < minUniformSpacing x} = 1 / 4 := by
  rw [measureReal_minUniformSpacing_gt_pi_uniformMeasure 2 (by omega) (by norm_num) (by norm_num)]
  norm_num

end MinSpacingLaw

/-! ### Asymptotics of the Minimum Uniform Spacing -/

section MinSpacingAsymptotics

private theorem ae_tendsto_mul_atTop_of_antitone_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ} {N₀ : ℕ} {A η : ℝ}
    (hA : 0 ≤ A) (hη : 0 < η)
    (hanti : ∀ᵐ ω ∂P, ∀ m n, N₀ ≤ m → m ≤ n → D n ω ≤ D m ω)
    (htail : ∀ n, N₀ ≤ n → ∀ t, 0 ≤ t → P.real {ω | D n ω ≤ t} ≤ A * (n : ℝ) ^ 2 * t) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 + η) * D n ω) atTop atTop := by
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ k in atTop, ((M : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ^ (2 + η) < D (2 ^ (k + 1)) ω := by
    intro M
    let s : ℕ → Set Ω := fun k ↦
      {ω | D (2 ^ (k + 1)) ω ≤ ((M : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ^ (2 + η)}
    let r : ℝ := (2 : ℝ) ^ (-η)
    let g : ℕ → ℝ := fun k ↦ (4 * A * ((M : ℝ) + 1)) * r ^ (k + N₀)
    have hr1 : r < 1 := by
      simpa [r] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (neg_lt_zero.mpr hη)
    have hg_sum : Summable g := ((summable_geometric_of_lt_one (by positivity) hr1).mul_left _
      |>.comp_injective (add_left_injective N₀))
    have hsum : ∑' k, P (s (k + N₀)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k, g k)) ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hg_sum]
      refine tsum_le_tsum fun k ↦ ?_
      have h2k : N₀ ≤ 2 ^ (k + N₀ + 1) := (Nat.le_add_left N₀ k).trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
      set tk : ℝ := ((M : ℝ) + 1) / ((2 ^ (k + N₀) : ℕ) : ℝ) ^ (2 + η)
      have halg : A * ((2 ^ (k + N₀ + 1) : ℕ) : ℝ) ^ 2 * tk = g k := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + N₀) := by positivity
        simp only [tk, g, Nat.cast_pow, Nat.cast_ofNat]
        rw [Real.rpow_add h2pos, Real.rpow_two, pow_succ, show r ^ (k + N₀) =
          (((2 : ℝ) ^ (k + N₀)) ^ η)⁻¹ by simp only [r, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ η), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 : ℝ) (k + N₀), mul_comm η ((k + N₀ : ℕ) : ℝ)]]
        field_simp [h2pos.ne']; ring
      rw [← ofReal_measureReal (μ := P) (s := s (k + N₀))]
      exact ENNReal.ofReal_le_ofReal ((htail _ h2k tk (by positivity)).trans_eq halg)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨K, hK⟩ := eventually_atTop.mp hω
    refine eventually_atTop.mpr ⟨K + N₀, fun k hk ↦ ?_⟩
    have h := hK (k - N₀) (by omega); rw [Nat.sub_add_cancel (by omega)] at h
    exact not_le.mp h
  filter_upwards [hanti, ae_all_iff.mpr hM] with ω hωanti hωM
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨M, hMb⟩ := exists_nat_gt b; obtain ⟨K, hK⟩ := eventually_atTop.mp (hωM M)
  refine ⟨max N₀ (2 ^ max K 1), fun n hn ↦ ?_⟩
  have hn2 : 2 ^ max K 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn2).ne'
  let k := Nat.log 2 n
  have hDlt := hK k ((le_max_left K 1).trans ((Nat.le_log_iff_pow_le (by omega) hn0).mpr hn2))
  have hDle : D (2 ^ (k + 1)) ω ≤ D n ω :=
    hωanti n (2 ^ (k + 1)) ((le_max_left _ _).trans hn) (Nat.lt_pow_succ_log_self (by omega) n).le
  have hpow_le : ((2 ^ k : ℕ) : ℝ) ^ (2 + η) ≤ (n : ℝ) ^ (2 + η) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn0) (by linarith)
  have hprod : (M : ℝ) + 1 < (n : ℝ) ^ (2 + η) * D n ω := calc
    (M : ℝ) + 1 = ((2 ^ k : ℕ) : ℝ) ^ (2 + η) * (((M : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ^ (2 + η)) := by
      field_simp [show ((2 ^ k : ℕ) : ℝ) ^ (2 + η) ≠ 0 by positivity]
    _ < ((2 ^ k : ℕ) : ℝ) ^ (2 + η) * D (2 ^ (k + 1)) ω :=
      mul_lt_mul_of_pos_left hDlt (by positivity)
    _ ≤ (n : ℝ) ^ (2 + η) * D n ω :=
      mul_le_mul hpow_le hDle (le_trans (by positivity) hDlt.le) (by positivity)
  linarith

private theorem tendsto_measureReal_mul_gt_one_of_tail {α : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] (μ : ∀ n, Measure (α n)) [∀ n, IsProbabilityMeasure (μ n)]
    (D : ∀ n, α n → ℝ) (N₀ : ℕ) {A η : ℝ} (hη : 0 < η)
    (hD : ∀ n, AEMeasurable (D n) (μ n))
    (htail : ∀ n, N₀ ≤ n → ∀ t, 0 ≤ t → (μ n).real {u | D n u ≤ t} ≤ A * (n : ℝ) ^ 2 * t)
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (μ n).real {u | x < (n : ℝ) ^ (2 + η) * D n u}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ 1 - A * max x 0 * ((n : ℝ) ^ η)⁻¹) (h := fun _ ↦ (1 : ℝ)) ?_
    tendsto_const_nhds ?_ (Eventually.of_forall fun n ↦ by
      rw [← probReal_univ (μ := μ n)]; exact measureReal_mono (subset_univ _))
  · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop))
  · filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hn
    have hpowpos : (0 : ℝ) < (n : ℝ) ^ (2 + η) := Real.rpow_pos_of_pos hnpos _
    set t : ℝ := max x 0 / (n : ℝ) ^ (2 + η)
    have hsub : {u | t < D n u} ⊆ {u | x < (n : ℝ) ^ (2 + η) * D n u} := fun _ hu ↦
      (le_max_left x 0).trans_lt ((div_lt_iff₀' hpowpos).mp hu)
    have hadd := measureReal_add_measureReal_compl₀ (μ := μ n) (s := {u | t < D n u})
      ((hD n).nullMeasurable measurableSet_Ioi)
    rw [probReal_univ, show {u | t < D n u}ᶜ = {u | D n u ≤ t} by ext u; simp [not_lt]] at hadd
    have hle := htail n ((le_max_left N₀ 1).trans hn) t (div_nonneg (le_max_right _ _) hpowpos.le)
    have halg : A * (n : ℝ) ^ 2 * t = A * max x 0 * ((n : ℝ) ^ η)⁻¹ := by
      simp only [t]; rw [show (n : ℝ) ^ (2 + η) = (n : ℝ) ^ 2 * (n : ℝ) ^ η by
        rw [Real.rpow_add hnpos, Real.rpow_two]]
      field_simp [hnpos.ne', (Real.rpow_pos_of_pos hnpos η).ne']
    linarith [measureReal_mono (μ := μ n) hsub]

/-- For any `η > 0` and any `x : ℝ`, the rescaled minimum uniform spacing
`n ^ (2 + η) * minUniformSpacing` exceeds `x` with probability tending to `1`. -/
theorem tendsto_measureReal_minUniformSpacing_gt_pi_uniformMeasure {η : ℝ} (hη : 0 < η) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u | x < (n : ℝ) ^ (2 + η) * minUniformSpacing u}) atTop (𝓝 1) :=
  tendsto_measureReal_mul_gt_one_of_tail
    (fun n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
    (fun _ ↦ minUniformSpacing) 1 (A := 2) hη
    (fun _ ↦ measurable_minUniformSpacing.aemeasurable) (fun n hn t ht ↦ by
      have h1 := measureReal_minUniformSpacing_le_pi_uniformMeasure_le n hn ht
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht; nlinarith) x

/-- For a nested sequence of independent standard uniform variables `U : ℕ → Ω → ℝ` and any
`η > 0`, `n ^ (2 + η) * minUniformSpacing (U 0, ..., U (n - 1))` diverges to `+∞` almost
surely. -/
theorem ae_tendsto_mul_minUniformSpacing_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (2 + η) * minUniformSpacing (fun i : Fin n ↦ U i ω))
      atTop atTop := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  refine ae_tendsto_mul_atTop_of_antitone_tail (N₀ := 1) (A := 2) (by norm_num) hη
    (Eventually.of_forall fun ω _ _ _ hmn ↦ minUniformSpacing_antitone_prefix (fun i ↦ U i ω) hmn)
    fun n hn t ht ↦ ?_
  have hindep_n : iIndepFun (fun i : Fin n ↦ U i) P := hindep.precomp Fin.val_injective
  have hlaw_n : ∀ i : Fin n, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun i ↦ hlaw i
  rw [(hindep_n.hasLaw_pi hlaw_n).measureReal_eq (p := fun x ↦ minUniformSpacing x ≤ t)
    (measurableSet_le measurable_minUniformSpacing measurable_const)]
  have h1 := measureReal_minUniformSpacing_le_pi_uniformMeasure_le n hn ht
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht; nlinarith

end MinSpacingAsymptotics

/-! ### Exponential Tail of the Maximum Uniform Spacing -/

section MaxSpacingTail

private theorem not_mem_Ioo_orderStatBoundary {n : ℕ} (x : Fin n → ℝ) (q : Fin (n + 1))
    (j : Fin n) : x j ∉ Ioo (orderStatBoundary x q.castSucc) (orderStatBoundary x q.succ) := by
  rintro ⟨hlo, hhi⟩; let σ := Tuple.sort x; let r : Fin n := σ.symm j
  have hxr : x (σ r) = x j := by simp [r]
  rcases lt_or_ge r.val q.val with hrlt | hrge
  · have hbd : orderStatBoundary x q.castSucc = TauCeti.orderStatistic ⟨q.val - 1, by omega⟩ x := by
      rw [orderStatBoundary_def, dite_eq_right (by rw [Fin.val_castSucc]; omega),
        dite_eq_right (by rw [Fin.val_castSucc]; omega)]; rfl
    have hle : x (σ r) ≤ TauCeti.orderStatistic ⟨q.val - 1, by omega⟩ x := by
      rw [TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort x
        (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hrlt) : r ≤ ⟨q.val - 1, by omega⟩)
    rw [hxr, ← hbd] at hle; exact not_lt_of_ge hle hlo
  · have hbd : orderStatBoundary x q.succ = TauCeti.orderStatistic ⟨q.val, by omega⟩ x := by
      rw [orderStatBoundary_def, dite_eq_right (by rw [Fin.val_succ]; omega),
        dite_eq_right (by rw [Fin.val_succ]; omega)]; rfl
    have hle : TauCeti.orderStatistic ⟨q.val, by omega⟩ x ≤ x (σ r) := by
      rw [TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort x (show (⟨q.val, by omega⟩ : Fin n) ≤ r from hrge)
    rw [hxr, ← hbd] at hle; exact not_lt_of_ge hle hhi

/-- **Exponential upper tail for the maximum uniform spacing**: for `n` independent standard
uniform coordinates and any `t > 0`, the probability that `maxUniformSpacing` is at least `t`
is bounded above by `⌈2 / t⌉ * exp (-n * t / 2)`. -/
theorem measureReal_maxUniformSpacing_ge_le_pi_uniformMeasure (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u | t ≤ maxUniformSpacing u} ≤ (Nat.ceil (2 / t) : ℝ) * Real.exp (-(n : ℝ) * t / 2) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  have hae := ae_mem_Icc_pi_uniformMeasure n
  by_cases ht1 : 1 < t
  · rw [(measureReal_congr (s := {u | t ≤ maxUniformSpacing u}) (t := ∅) (by
      rw [eventuallyEqSet_iff]; filter_upwards [hae] with u hu
      simp only [mem_empty_iff_false, iff_false, not_le]
      exact (maxUniformSpacing_le_one hu).trans_lt ht1)).trans measureReal_empty]; positivity
  · push Not at ht1
    set h : ℝ := t / 2; have h2h : 2 * h = t := by simp only [h]; ring
    have hhpos : 0 < h := half_pos ht; have hh1 : h ≤ 1 / 2 := by linarith
    set m : ℕ := Nat.ceil (2 / t)
    have h2t : (2 : ℝ) ≤ 2 / t := by rw [le_div_iff₀ ht]; linarith
    have hm_ge : (2 / t : ℝ) ≤ (m : ℝ) := Nat.le_ceil (2 / t)
    have hm_pos : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith)
    have hcancel : (2 / t) * h = 1 := by simp only [h]; field_simp [ht.ne']
    have hmh : 1 ≤ (m : ℝ) * h := by linarith [mul_le_mul_of_nonneg_right hm_ge hhpos.le]
    have hm1h : ((m - 1 : ℕ) : ℝ) * h < 1 := by
      have hm_lt : ((m - 1 : ℕ) : ℝ) < 2 / t := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (a := 2 / t) (by positivity)]
      linarith [mul_lt_mul_of_pos_right hm_lt hhpos]
    let J : Fin m → Set ℝ := fun k ↦
      if k.val + 1 < m then Ioo ((k.val : ℝ) * h) (((k.val : ℝ) + 1) * h) else Ioo (1 - h) 1
    have hJ_sub : ∀ k : Fin m, J k ⊆ Ioo (0 : ℝ) 1 := fun k z hz ↦ by
      simp only [J] at hz; split_ifs at hz with hk
      · have hk_le : ((k.val : ℝ) + 1) * h ≤ ((m - 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val + 1 ≤ m - 1 by omega)) hhpos.le
        exact ⟨lt_of_le_of_lt (by positivity) hz.1, hz.2.trans (hk_le.trans_lt hm1h)⟩
      · exact ⟨lt_trans (by linarith) hz.1, hz.2⟩
    have hJ_vol : ∀ k : Fin m, TauCeti.Probability.uniformMeasure 0 1 (J k) = ENNReal.ofReal h :=
      fun k ↦ by
        rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one,
          one_mul, inter_eq_left.mpr ((hJ_sub k).trans Ioo_subset_Ioc_self)]
        simp only [J]; split_ifs <;> (rw [Real.volume_Ioo]; congr 1; ring)
    have hJ_meas : ∀ k : Fin m, MeasurableSet (J k) := fun k ↦ by
      simp only [J]; split_ifs <;> exact measurableSet_Ioo
    have hcover : {u : Fin n → ℝ | t ≤ maxUniformSpacing u} ∩ {u | ∀ i, u i ∈ Icc (0 : ℝ) 1} ⊆
        ⋃ k : Fin m, {u : Fin n → ℝ | ∀ i : Fin n, u i ∉ J k} := by
      rintro u ⟨hmax, hu⟩; obtain ⟨q, hq⟩ := (le_maxUniformSpacing_iff u t).mp hmax
      set a := orderStatBoundary u q.castSucc; set b := orderStatBoundary u q.succ
      have ha0 : 0 ≤ a := (orderStatBoundary_mem_Icc hu q.castSucc).1
      have hb1 : b ≤ 1 := (orderStatBoundary_mem_Icc hu q.succ).2
      have hab : t ≤ b - a := hq; let j : ℕ := Nat.floor (a / h)
      have hj_le : (j : ℝ) * h ≤ a :=
        (le_div_iff₀ hhpos).mp (Nat.floor_le (div_nonneg ha0 hhpos.le))
      have ha_lt : a < ((j : ℝ) + 1) * h := (div_lt_iff₀ hhpos).mp (Nat.lt_floor_add_one (a / h))
      have hjb : ((j : ℝ) + 2) * h ≤ b := by linarith
      suffices ∃ k : Fin m, J k ⊆ Ioo a b by
        obtain ⟨k, hk⟩ := this
        exact mem_iUnion.mpr ⟨k, fun i hi ↦ not_mem_Ioo_orderStatBoundary u q i (hk hi)⟩
      by_cases hjm : j + 2 < m
      · refine ⟨⟨j + 1, by omega⟩, fun z hz ↦ ?_⟩
        simp only [J, show j + 1 + 1 < m by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hz
        exact ⟨ha_lt.trans hz.1, hz.2.trans_le (by linarith)⟩
      · have hb_eq : b = 1 := by
          have : (1 : ℝ) ≤ ((j : ℝ) + 2) * h := hmh.trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ j + 2 by omega)) hhpos.le)
          linarith
        refine ⟨⟨m - 1, by omega⟩, fun z hz ↦ ?_⟩
        simp only [J, show ¬ (m - 1 + 1 < m) by omega, ↓reduceIte] at hz
        exact ⟨lt_trans (by linarith) hz.1, hz.2.trans_eq hb_eq.symm⟩
    have hterm : ∀ k : Fin m,
        μ.real {u | ∀ i : Fin n, u i ∉ J k} ≤ Real.exp (-(n : ℝ) * t / 2) := fun k ↦ by
      have hcompl : TauCeti.Probability.uniformMeasure 0 1 (J k)ᶜ = ENNReal.ofReal (1 - h) := by
        rw [prob_compl_eq_one_sub (hJ_meas k), hJ_vol k, ENNReal.ofReal_sub _ hhpos.le,
          ENNReal.ofReal_one]
      have hmeas_eq : μ {u | ∀ i : Fin n, u i ∉ J k} = ENNReal.ofReal ((1 - h) ^ n) := by
        rw [show {u : Fin n → ℝ | ∀ i : Fin n, u i ∉ J k} = Set.univ.pi fun _ ↦ (J k)ᶜ by
          ext u; simp, Measure.pi_pi]
        simp_rw [hcompl]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by linarith)]
      rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)]
      exact (pow_le_pow_left₀ (b := Real.exp (-h)) (by linarith)
        (by linarith [Real.add_one_le_exp (-h)]) n).trans_eq
        (by rw [← Real.exp_natCast_mul]; congr 1; simp only [h]; ring)
    calc μ.real {u | t ≤ maxUniformSpacing u}
        = μ.real ({u | t ≤ maxUniformSpacing u} ∩ {u | ∀ i, u i ∈ Icc (0 : ℝ) 1}) :=
          measureReal_congr (eventuallyEqSet_iff.mpr
            (hae.mono fun _ hu ↦ iff_self_and.mpr fun _ ↦ hu))
      _ ≤ μ.real (⋃ k : Fin m, {u | ∀ i : Fin n, u i ∉ J k}) := measureReal_mono hcover
      _ ≤ ∑ k : Fin m, μ.real {u | ∀ i : Fin n, u i ∉ J k} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin m, Real.exp (-(n : ℝ) * t / 2) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (m : ℝ) * Real.exp (-(n : ℝ) * t / 2) := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Random-variable form of `measureReal_maxUniformSpacing_ge_le_pi_uniformMeasure` for an
independent family of `n` standard uniform variables. -/
theorem measureReal_maxUniformSpacing_ge_le_of_iid_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ maxUniformSpacing (fun i ↦ U i ω)} ≤
      (Nat.ceil (2 / t) : ℝ) * Real.exp (-(n : ℝ) * t / 2) := by
  rw [(hindep.hasLaw_pi hlaw).measureReal_eq (p := fun x ↦ t ≤ maxUniformSpacing x)
    (measurable_maxUniformSpacing measurableSet_Ici)]
  exact measureReal_maxUniformSpacing_ge_le_pi_uniformMeasure n ht

/-- For any `δ > 0` and `ε > 0`, `n ^ (1 - δ) * maxUniformSpacing` converges in probability to
`0`. -/
theorem tendsto_measureReal_mul_maxUniformSpacing_ge_zero {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u | ε ≤ (n : ℝ) ^ (1 - δ) * maxUniformSpacing u}) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun n ↦ (2 / ε + 1) * ((n : ℝ) * Real.exp (-(ε / 2) * (n : ℝ) ^ δ))
  refine squeeze_zero' (g := f) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpowpos : (0 : ℝ) < (n : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hnpos _
    set t : ℝ := ε / (n : ℝ) ^ (1 - δ)
    rw [show {u : Fin n → ℝ | ε ≤ (n : ℝ) ^ (1 - δ) * maxUniformSpacing u} =
      {u | t ≤ maxUniformSpacing u} by ext u; simp only [mem_ofPred_eq, t, div_le_iff₀' hpowpos]]
    have htail := measureReal_maxUniformSpacing_ge_le_pi_uniformMeasure n (div_pos hε hpowpos)
    have hexp_eq : -(n : ℝ) * t / 2 = -(ε / 2) * (n : ℝ) ^ δ := by
      have hdiv : (n : ℝ) / (n : ℝ) ^ (1 - δ) = (n : ℝ) ^ δ := by
        calc (n : ℝ) / (n : ℝ) ^ (1 - δ) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 - δ) := by
              rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 - (1 - δ)) := (Real.rpow_sub hnpos 1 (1 - δ)).symm
          _ = (n : ℝ) ^ δ := by ring_nf
      rw [← hdiv]; simp only [t]; ring
    have hceil_le : (Nat.ceil (2 / t) : ℝ) ≤ (2 / ε + 1) * (n : ℝ) := by
      have h1 : (Nat.ceil (2 / t) : ℝ) ≤ 2 / t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2t : 2 / t = (2 / ε) * (n : ℝ) ^ (1 - δ) := by
        simp only [t]; field_simp [hε.ne', hpowpos.ne']
      have hrpow_le : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _)
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
    rw [hexp_eq] at htail
    exact htail.trans (by
      simpa [f, mul_assoc] using mul_le_mul_of_nonneg_right hceil_le (Real.exp_pos _).le)
  · have hcomp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / δ) (ε / 2)
      (half_pos hε)).comp ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
    have hcongr : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(ε / 2) * (n : ℝ) ^ δ))
        atTop (𝓝 0) := hcomp.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ)),
        mul_one_div_cancel hδ.ne', Real.rpow_one])
    simpa [f] using hcongr.const_mul (2 / ε + 1)

end MaxSpacingTail

/-! ### Bounded-Density Minimum Spacing Bounds -/

section BoundedDensity

/-- If the law of `X` has density `ENNReal.ofReal ∘ f` against Lebesgue measure with `∀ x, f x ≤ C`,
then `P.map X ≤ ENNReal.ofReal C • volume`. -/
theorem map_le_smul_volume_of_hasPDF_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hpdf : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf : ∀ x, f x ≤ C) :
    P.map X ≤ ENNReal.ofReal C • volume := by
  rw [hpdf, Measure.le_iff]
  intro s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
  exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hf x)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Pairwise collision bound under a bounded density**: if `X` and `Y` are independent real
random variables on a probability space and `P.map X ≤ ENNReal.ofReal C • volume`, then
`P.real {ω | |X ω - Y ω| ≤ t} ≤ 2 * C * t` for all `0 ≤ t`. -/
theorem measureReal_abs_sub_le_of_indepFun_bdd_density {X Y : Ω → ℝ} (hindep : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {C : ℝ} (hC : 0 ≤ C)
    (hdom : P.map X ≤ ENNReal.ofReal C • volume) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |X ω - Y ω| ≤ t} ≤ 2 * C * t := by
  let S : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ t}
  have hS : MeasurableSet S := (isClosed_le
    (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const).measurableSet
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hmeas : P {ω | |X ω - Y ω| ≤ t} ≤ ENNReal.ofReal (2 * C * t) := calc
    P {ω | |X ω - Y ω| ≤ t} = ((P.map X).prod (P.map Y)) S := by
      rw [← (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hindep,
        Measure.map_apply_of_aemeasurable (hX.prodMk hY) hS]; rfl
    _ = ∫⁻ y, (P.map X) ((fun x ↦ (x, y)) ⁻¹' S) ∂(P.map Y) := Measure.prod_apply_symm hS
    _ ≤ ∫⁻ _y, ENNReal.ofReal (2 * C * t) ∂(P.map Y) := lintegral_mono fun y ↦ by
      rw [show (fun x ↦ (x, y)) ⁻¹' S = Icc (y - t) (y + t) by
        ext x; simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc, abs_sub_le_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
      exact (hdom _).trans_eq (by
        rw [smul_apply, smul_eq_mul, Real.volume_Icc, ← ENNReal.ofReal_mul hC]; congr 1; ring)
    _ = ENNReal.ofReal (2 * C * t) := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem two_mul_card_strictPairs (n : ℕ) :
    2 * ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
  rw [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] at h
  rw [h, Nat.choose_two_right]
  have hcast : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [hcast]; rcases n with _ | n <;> simp

private theorem measureReal_biUnion_strictPairs_le {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, P.map (X i) ≤ ENNReal.ofReal C • volume) {t : ℝ} (ht : 0 ≤ t) :
    P.real (⋃ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2,
        {ω | |X p.1 ω - X p.2 ω| ≤ t}) ≤ C * (n : ℝ) * ((n : ℝ) - 1) * t := by
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  calc P.real (⋃ p ∈ S, {ω | |X p.1 ω - X p.2 ω| ≤ t})
      ≤ ∑ p ∈ S, P.real {ω | |X p.1 ω - X p.2 ω| ≤ t} := measureReal_biUnion_finset_le S _
    _ ≤ ∑ _p ∈ S, (2 * C * t) := Finset.sum_le_sum fun p hp ↦
        measureReal_abs_sub_le_of_indepFun_bdd_density
          (hindep.indepFun (Finset.mem_filter.mp hp).2.ne) (hX p.1) (hX p.2) hC (hdom p.1) ht
    _ = C * (2 * (S.card : ℝ)) * t := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ = C * (n : ℝ) * ((n : ℝ) - 1) * t := by rw [two_mul_card_strictPairs n]; ring

/-- **Minimum internal spacing bound under bounded densities**: for `2 ≤ n` independent real
random variables whose laws are dominated by `ENNReal.ofReal C • volume`,
`P.real {ω | minInternalSpacing (X · ω) ≤ t} ≤ C * n * (n - 1) * t`. -/
theorem measureReal_minInternalSpacing_le_of_bdd_density {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, P.map (X i) ≤ ENNReal.ofReal C • volume) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | minInternalSpacing (fun i ↦ X i ω) ≤ t} ≤ C * (n : ℝ) * ((n : ℝ) - 1) * t := by
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hsub : {ω | minInternalSpacing (fun i ↦ X i ω) ≤ t} ⊆
      ⋃ p ∈ S, {ω | |X p.1 ω - X p.2 ω| ≤ t} := fun ω hω ↦ by
    obtain ⟨i, j, hij, hdist⟩ := (minInternalSpacing_le_iff_exists_abs_sub_le hn _ t).mp hω
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact mem_biUnion (x := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hdist
    · exact mem_biUnion (x := (j, i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        (by simpa [abs_sub_comm] using hdist)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_strictPairs_le hindep hX hC hdom ht)

/-- **Minimum uniform spacing bound under bounded densities**: for `1 ≤ n` independent random
variables taking values a.e. in `[0, 1]` whose laws are dominated by `ENNReal.ofReal C • volume`,
`P.real {ω | minUniformSpacing (X · ω) ≤ t} ≤ C * n * (n + 1) * t`. -/
theorem measureReal_minUniformSpacing_le_of_bdd_density {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hmem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, P.map (X i) ≤ ENNReal.ofReal C • volume) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | minUniformSpacing (fun i ↦ X i ω) ≤ t} ≤ C * (n : ℝ) * ((n : ℝ) + 1) * t := by
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hae_eq : {ω | minUniformSpacing (fun i ↦ X i ω) ≤ t} =ᵐ[P]
      {ω | minUniformSpacing (fun i ↦ X i ω) ≤ t} ∩ {ω | ∀ i, X i ω ∈ Icc (0 : ℝ) 1} :=
    eventuallyEqSet_iff.mpr ((ae_all_iff.mpr hmem).mono fun _ hω ↦ iff_self_and.mpr fun _ ↦ hω)
  have hsub : {ω | minUniformSpacing (fun i ↦ X i ω) ≤ t} ∩ {ω | ∀ i, X i ω ∈ Icc (0 : ℝ) 1} ⊆
      (⋃ i : Fin n, {ω | X i ω ∈ Icc 0 t}) ∪ (⋃ i : Fin n, {ω | X i ω ∈ Icc (1 - t) 1}) ∪
        (⋃ p ∈ S, {ω | |X p.1 ω - X p.2 ω| ≤ t}) := by
    rintro ω ⟨hmin, hω⟩
    rcases (minUniformSpacing_le_iff_exists hn _ t).mp hmin with
      ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hdist⟩
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨i, (hω i).1, hi⟩))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by linarith, (hω i).2⟩))
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr (mem_biUnion (x := (i, j))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hdist)
      · exact Or.inr (mem_biUnion (x := (j, i))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) (by simpa [abs_sub_comm] using hdist))
  have hbound_Icc : ∀ (a b : ℝ), b - a = t →
      P.real (⋃ i : Fin n, {ω | X i ω ∈ Icc a b}) ≤ (n : ℝ) * (C * t) := fun a b hab ↦ calc
    P.real (⋃ i : Fin n, {ω | X i ω ∈ Icc a b})
        ≤ ∑ i : Fin n, P.real {ω | X i ω ∈ Icc a b} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, (C * t) := Finset.sum_le_sum fun i _ ↦ by
        have hle : P {ω | X i ω ∈ Icc a b} ≤ ENNReal.ofReal (C * t) := by
          rw [show P {ω | X i ω ∈ Icc a b} = (P.map (X i)) (Icc a b) by
            rw [Measure.map_apply_of_aemeasurable (hX i) measurableSet_Icc]; rfl]
          exact (hdom i _).trans_eq (by
            rw [smul_apply, smul_eq_mul, Real.volume_Icc, hab, ENNReal.ofReal_mul hC])
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg hC ht))
    _ = (n : ℝ) * (C * t) := by simp [Finset.sum_const, nsmul_eq_mul]
  have h1 := hbound_Icc 0 t (by ring); have h2 := hbound_Icc (1 - t) 1 (by ring)
  have h3 := measureReal_biUnion_strictPairs_le hindep hX hC hdom ht
  have h4 : P.real {ω | minUniformSpacing (fun i ↦ X i ω) ≤ t} ≤
      P.real (⋃ i : Fin n, {ω | X i ω ∈ Icc 0 t}) +
        P.real (⋃ i : Fin n, {ω | X i ω ∈ Icc (1 - t) 1}) +
        P.real (⋃ p ∈ S, {ω | |X p.1 ω - X p.2 ω| ≤ t}) := by
    rw [measureReal_congr hae_eq]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (by
      linarith [measureReal_union_le (μ := P)
        ((⋃ i : Fin n, {ω | X i ω ∈ Icc 0 t}) ∪ (⋃ i : Fin n, {ω | X i ω ∈ Icc (1 - t) 1}))
        (⋃ p ∈ S, {ω | |X p.1 ω - X p.2 ω| ≤ t}),
        measureReal_union_le (μ := P)
        (⋃ i : Fin n, {ω | X i ω ∈ Icc 0 t}) (⋃ i : Fin n, {ω | X i ω ∈ Icc (1 - t) 1})])
  linarith

/-- Under uniformly bounded densities, `n ^ (2 + η) * minInternalSpacing` exceeds every real
threshold `x` with probability tending to `1`. -/
theorem tendsto_measureReal_minInternalSpacing_gt_of_bdd_density {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, P.map (X i) ≤ ENNReal.ofReal C • volume) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | x < (n : ℝ) ^ (2 + η) * minInternalSpacing (fun i : Fin n ↦ X i ω)})
      atTop (𝓝 1) :=
  tendsto_measureReal_mul_gt_one_of_tail (fun _ ↦ P)
    (fun n ω ↦ minInternalSpacing (fun i : Fin n ↦ X i ω)) 2 (A := C) hη
    (fun _ ↦ measurable_minInternalSpacing.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ hX i))
    (fun n hn t ht ↦ by
      have hle := measureReal_minInternalSpacing_le_of_bdd_density hn
        (hindep.precomp Fin.val_injective) (fun i ↦ hX i) hC (fun i ↦ hdom i) ht
      have hCnt : 0 ≤ C * (n : ℝ) * t := by positivity
      nlinarith) x

/-- Under uniformly bounded densities supported a.e. in `[0, 1]`,
`n ^ (2 + η) * minUniformSpacing` exceeds every real threshold `x` with probability tending to
`1`. -/
theorem tendsto_measureReal_minUniformSpacing_gt_of_bdd_density {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hmem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, P.map (X i) ≤ ENNReal.ofReal C • volume) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | x < (n : ℝ) ^ (2 + η) * minUniformSpacing (fun i : Fin n ↦ X i ω)})
      atTop (𝓝 1) :=
  tendsto_measureReal_mul_gt_one_of_tail (fun _ ↦ P)
    (fun n ω ↦ minUniformSpacing (fun i : Fin n ↦ X i ω)) 1 (A := 2 * C) hη
    (fun _ ↦ measurable_minUniformSpacing.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ hX i))
    (fun n hn t ht ↦ by
      have hle := measureReal_minUniformSpacing_le_of_bdd_density hn
        (hindep.precomp Fin.val_injective) (fun i ↦ hX i) (fun i ↦ hmem i) hC (fun i ↦ hdom i) ht
      have hCnt : 0 ≤ C * (n : ℝ) * t := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith) x

/-- Nested-sequence almost-sure divergence of `n ^ (2 + η) * minInternalSpacing` for independent
real random variables with uniformly bounded densities. -/
theorem ae_tendsto_mul_minInternalSpacing_atTop_of_bdd_density {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, P.map (X i) ≤ ENNReal.ofReal C • volume) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (2 + η) * minInternalSpacing (fun i : Fin n ↦ X i ω))
      atTop atTop :=
  ae_tendsto_mul_atTop_of_antitone_tail (N₀ := 2) (A := C) hC hη
    (Eventually.of_forall fun ω _ _ hm hmn ↦ minInternalSpacing_antitone_prefix (fun i ↦ X i ω)
      hm hmn) fun n hn t ht ↦ by
      have hle := measureReal_minInternalSpacing_le_of_bdd_density hn
        (hindep.precomp Fin.val_injective) (fun i ↦ hX i) hC (fun i ↦ hdom i) ht
      have hCnt : 0 ≤ C * (n : ℝ) * t := by positivity
      nlinarith

/-- Nested-sequence almost-sure divergence of `n ^ (2 + η) * minUniformSpacing` for independent
random variables supported a.e. in `[0, 1]` with uniformly bounded densities. -/
theorem ae_tendsto_mul_minUniformSpacing_atTop_of_bdd_density {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hmem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, P.map (X i) ≤ ENNReal.ofReal C • volume) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (2 + η) * minUniformSpacing (fun i : Fin n ↦ X i ω))
      atTop atTop :=
  ae_tendsto_mul_atTop_of_antitone_tail (N₀ := 1) (A := 2 * C) (by positivity) hη
    (Eventually.of_forall fun ω _ _ _ hmn ↦ minUniformSpacing_antitone_prefix (fun i ↦ X i ω) hmn)
    fun n hn t ht ↦ by
      have hle := measureReal_minUniformSpacing_le_of_bdd_density hn
        (hindep.precomp Fin.val_injective) (fun i ↦ hX i) (fun i ↦ hmem i) hC (fun i ↦ hdom i) ht
      have hCnt : 0 ≤ C * (n : ℝ) * t := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith

end BoundedDensity

end PaperLib.ProbabilityTheory
