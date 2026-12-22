module

public import PaperLib.Probability.MarkovChain.CyclicDecomposition
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reflecting Birth-and-Death Chains on `ℕ`: Scale, Exit Probabilities, and Poisson Systems

This module develops the potential theory and boundary-value formulas for discrete-time
reflecting birth-and-death Markov chains on `ℕ` governed by upward step parameters `p : ℕ → ℝ`:

1. **Reflecting birth-and-death kernel**: `ProbabilityTheory.birthDeathKernel p` extends the
   canonical `ProbabilityTheory.Kernel.reflectingBirthDeathKernel` (from
   `PaperLib.Probability.MarkovChain.CyclicDecomposition`) to arbitrary `p : ℕ → ℝ` by clamping
   to `0 ↦ 1` and `m + 1 ↦ max 0 (min 1 (p (m + 1)))`, coinciding identically with
   `Kernel.reflectingBirthDeathKernel p hp0 hp` whenever `p 0 = 1` and `p x ∈ [0, 1]`
   (`birthDeathKernel_eq_reflectingBirthDeathKernel`).
2. **Scale increments and natural scale function**: `ProbabilityTheory.birthDeathScaleStep p k`
   and `ProbabilityTheory.birthDeathScale p i` define the canonical discrete scale coordinate on
   `ℕ`, which is discrete-harmonic (`p i * s (i + 1) + (1 - p i) * s (i - 1) = s i` for `i ≥ 1`
   with `p i ≠ 0`) and strictly increasing when `0 < p i < 1` for all `i ≥ 1`.
3. **Two-barrier exit probabilities**: for `l ≤ i ≤ r` with `l < r`, the chain started at `i`
   enters `{l, r}` almost surely in finite time (`birthDeathKernel_hittingAfter_pair_ne_top`), and
   the exit-before probabilities `hitBeforeProb {r} {l} i` and `hitBeforeProb {l} {r} i` equal
   `(s i - s l) / (s r - s l)` and `(s r - s i) / (s r - s l)`
   (`birthDeathKernel_hitBeforeProb_right`, `birthDeathKernel_hitBeforeProb_left`, together with
   direct `reflectingBirthDeathKernel_*` forms).
4. **Recurrence criterion**: when `¬ Summable (birthDeathScaleStep p)`, every singleton `{l}` is
   entered almost surely in finite time from every starting state `i : ℕ`
   (`birthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable`,
   `reflectingBirthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable`).
5. **Dynkin–Yushkevich finite-interval Poisson system**: `ProbabilityTheory.birthDeathPoissonSum`
   yields explicit closed-form differences `birthDeathPoissonSum p A n - birthDeathPoissonSum p A j`
   solving the Dirichlet–Poisson boundary-value system on `{0, …, n}` with uniqueness, source
   monotonicity, and probabilistic occupation-sum representation up to hitting `{n}`
   (`birthDeathPoissonSum_sub_satisfies_system`, `eq_birthDeathPoissonSum_sub`,
   `birthDeathPoissonSum_sub_mono`, `birthDeathPoissonSum_sub_eq_integral`,
   `birthDeathPoissonSum_sub_eq_integral_reflectingBirthDeathKernel`).

## Main declarations

* `ProbabilityTheory.birthDeathKernel`,
  `ProbabilityTheory.birthDeathKernel_eq_reflectingBirthDeathKernel`,
  `ProbabilityTheory.instIsMarkovKernelBirthDeathKernel`, `ProbabilityTheory.birthDeathKernel_zero`,
  `ProbabilityTheory.birthDeathKernel_succ_of_nonneg_of_le_one`,
  `ProbabilityTheory.integral_birthDeathKernel_zero`,
  `ProbabilityTheory.integral_birthDeathKernel_succ_of_nonneg_of_le_one`: reflecting
  birth-and-death Markov kernel on `ℕ` extending `Kernel.reflectingBirthDeathKernel`.
* `ProbabilityTheory.birthDeathScaleStep`, `ProbabilityTheory.birthDeathScale`,
  `ProbabilityTheory.birthDeathScaleStep_pos`, `ProbabilityTheory.birthDeathScale_strictMono`,
  `ProbabilityTheory.birthDeathScale_harmonic`: scale increments, natural scale function,
  positivity/strict monotonicity, and discrete harmonicity.
* `ProbabilityTheory.birthDeathKernel_hittingAfter_pair_ne_top`,
  `ProbabilityTheory.birthDeathKernel_hitBeforeProb_right`,
  `ProbabilityTheory.birthDeathKernel_hitBeforeProb_left`,
  `ProbabilityTheory.reflectingBirthDeathKernel_hittingAfter_pair_ne_top`,
  `ProbabilityTheory.reflectingBirthDeathKernel_hitBeforeProb_right`,
  `ProbabilityTheory.reflectingBirthDeathKernel_hitBeforeProb_left`: two-barrier almost-sure exit
  and explicit scale-ratio exit probabilities.
* `ProbabilityTheory.birthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable`,
  `ProbabilityTheory.reflectingBirthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable`:
  almost-sure singleton entrance under non-summable scale increments.
* `ProbabilityTheory.birthDeathPoissonSum`,
  `ProbabilityTheory.birthDeathPoissonSum_sub_satisfies_system`,
  `ProbabilityTheory.eq_birthDeathPoissonSum_sub`,
  `ProbabilityTheory.birthDeathPoissonSum_sub_mono`,
  `ProbabilityTheory.birthDeathPoissonSum_sub_eq_integral`,
  `ProbabilityTheory.birthDeathPoissonSum_sub_eq_integral_reflectingBirthDeathKernel`:
  Dynkin–Yushkevich Poisson solver, uniqueness, source monotonicity, and expected pre-exit
  additive functional identity.

## References

* Andrey Pilipenko, Vadym Tkachenko, *Explosion and implosion of birth-and-death continuous-time
  random walks*, arXiv:2511.11076 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Reflecting birth-and-death kernel on `ℕ` -/

section BirthDeathKernel

/-- The **reflecting birth-and-death transition kernel** on `ℕ` with upward jump parameters
`p : ℕ → ℝ`: extends `ProbabilityTheory.Kernel.reflectingBirthDeathKernel` to arbitrary
sequences by mapping `0 ↦ 1` and `m + 1 ↦ max 0 (min 1 (p (m + 1)))`. -/
noncomputable def birthDeathKernel (p : ℕ → ℝ) : Kernel ℕ ℕ :=
  Kernel.reflectingBirthDeathKernel
    (fun x ↦ match x with | 0 => 1 | m + 1 => max 0 (min 1 (p (m + 1))))
    rfl
    (fun x ↦ match x with
      | 0 => ⟨zero_le_one, le_rfl⟩
      | _ + 1 => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩)

/-- Definitional expansion of `ProbabilityTheory.birthDeathKernel` in terms of
`ProbabilityTheory.Kernel.reflectingBirthDeathKernel`. -/
theorem birthDeathKernel_def (p : ℕ → ℝ) :
    birthDeathKernel p =
      Kernel.reflectingBirthDeathKernel
        (fun x ↦ match x with | 0 => 1 | m + 1 => max 0 (min 1 (p (m + 1))))
        rfl
        (fun x ↦ match x with
          | 0 => ⟨zero_le_one, le_rfl⟩
          | _ + 1 => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩) := (rfl)

/-- When `p 0 = 1` and `p x ∈ [0, 1]` for all `x`, `birthDeathKernel p` coincides identically
with `ProbabilityTheory.Kernel.reflectingBirthDeathKernel p hp0 hp`. -/
theorem birthDeathKernel_eq_reflectingBirthDeathKernel {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    birthDeathKernel p = Kernel.reflectingBirthDeathKernel p hp0 hp := by
  refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ ?_
  rw [birthDeathKernel_def, Kernel.reflectingBirthDeathKernel_apply_singleton,
    Kernel.reflectingBirthDeathKernel_apply_singleton]
  cases x with
  | zero => simp [hp0]
  | succ m =>
    have hclamp : max 0 (min 1 (p (m + 1))) = p (m + 1) := by
      rw [min_eq_right (hp (m + 1)).2, max_eq_right (hp (m + 1)).1]
    simp [hclamp]

/-- From state `0`, `birthDeathKernel p` transitions deterministically to `1`. -/
@[simp, grind =]
theorem birthDeathKernel_zero (p : ℕ → ℝ) : birthDeathKernel p 0 = Measure.dirac 1 :=
  Kernel.reflectingBirthDeathKernel_apply_zero _ _ _

/-- From state `m + 1`, `birthDeathKernel p` puts clamped mass `max 0 (min 1 (p (m + 1)))` on
`m + 2` and complementary mass on `m`. -/
theorem birthDeathKernel_succ (p : ℕ → ℝ) (m : ℕ) :
    birthDeathKernel p (m + 1) =
      ENNReal.ofReal (max 0 (min 1 (p (m + 1)))) • Measure.dirac (m + 2) +
        ENNReal.ofReal (1 - max 0 (min 1 (p (m + 1)))) • Measure.dirac m :=
  Kernel.reflectingBirthDeathKernel_apply_succ _ _ _ m

/-- When `0 ≤ p (m + 1) ≤ 1`, `birthDeathKernel p (m + 1)` has weights `p (m + 1)` at `m + 2` and
`1 - p (m + 1)` at `m`. -/
@[simp, grind =]
theorem birthDeathKernel_succ_of_nonneg_of_le_one {p : ℕ → ℝ} {m : ℕ}
    (h0 : 0 ≤ p (m + 1)) (h1 : p (m + 1) ≤ 1) :
    birthDeathKernel p (m + 1) =
      ENNReal.ofReal (p (m + 1)) • Measure.dirac (m + 2) +
        ENNReal.ofReal (1 - p (m + 1)) • Measure.dirac m := by
  rw [birthDeathKernel_succ, min_eq_right h1, max_eq_right h0]

/-- For every parameter sequence `p : ℕ → ℝ`, `birthDeathKernel p` is a Markov kernel. -/
instance instIsMarkovKernelBirthDeathKernel (p : ℕ → ℝ) : IsMarkovKernel (birthDeathKernel p) :=
  Kernel.instIsMarkovKernelReflectingBirthDeathKernel _ _ _

/-- Expectation of any real-valued function against `birthDeathKernel p 0`. -/
@[grind =]
theorem integral_birthDeathKernel_zero (p : ℕ → ℝ) (f : ℕ → ℝ) :
    ∫ y, f y ∂(birthDeathKernel p 0) = f 1 := by rw [birthDeathKernel_zero, integral_dirac]

/-- Expectation of any real-valued function against `birthDeathKernel p (m + 1)` when
`0 ≤ p (m + 1) ≤ 1`. -/
@[grind =]
theorem integral_birthDeathKernel_succ_of_nonneg_of_le_one {p : ℕ → ℝ} {m : ℕ}
    (h0 : 0 ≤ p (m + 1)) (h1 : p (m + 1) ≤ 1) (f : ℕ → ℝ) :
    ∫ y, f y ∂(birthDeathKernel p (m + 1)) = p (m + 1) * f (m + 2) + (1 - p (m + 1)) * f m := by
  rw [birthDeathKernel_succ_of_nonneg_of_le_one h0 h1,
    integral_add_measure ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.mpr h1), smul_eq_mul, smul_eq_mul]

/-- Lebesgue integral of any `ℝ≥0∞`-valued function against `birthDeathKernel p 0`. -/
@[grind =]
theorem lintegral_birthDeathKernel_zero (p : ℕ → ℝ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ y, g y ∂(birthDeathKernel p 0) = g 1 := by rw [birthDeathKernel_zero, lintegral_dirac]

/-- Lebesgue integral of any `ℝ≥0∞`-valued function against `birthDeathKernel p (m + 1)` when
`0 ≤ p (m + 1) ≤ 1`. -/
@[grind =]
theorem lintegral_birthDeathKernel_succ_of_nonneg_of_le_one {p : ℕ → ℝ} {m : ℕ}
    (h0 : 0 ≤ p (m + 1)) (h1 : p (m + 1) ≤ 1) (g : ℕ → ℝ≥0∞) :
    ∫⁻ y, g y ∂(birthDeathKernel p (m + 1)) =
      ENNReal.ofReal (p (m + 1)) * g (m + 2) + ENNReal.ofReal (1 - p (m + 1)) * g m := by
  rw [birthDeathKernel_succ_of_nonneg_of_le_one h0 h1, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    smul_eq_mul, smul_eq_mul]

private lemma lintegral_birthDeathKernel_succ (p : ℕ → ℝ) (m : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ y, g y ∂(birthDeathKernel p (m + 1)) =
      ENNReal.ofReal (max 0 (min 1 (p (m + 1)))) * g (m + 2) +
        ENNReal.ofReal (1 - max 0 (min 1 (p (m + 1)))) * g m := by
  rw [birthDeathKernel_succ, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

end BirthDeathKernel

/-! ### 2. Scale increments and natural scale function -/

section BirthDeathScale

/-- The **`k`-th scale increment** `∏_{j=1}^k (1 - p_j) / p_j` of a birth-and-death parameter
sequence `p : ℕ → ℝ`. -/
noncomputable def birthDeathScaleStep (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 k, ((1 - p j) / p j)

/-- The **natural scale function** `s(i) = ∑_{k=0}^{i-1} birthDeathScaleStep p k` of a
birth-and-death chain on `ℕ`. -/
noncomputable def birthDeathScale (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range i, birthDeathScaleStep p k

/-- Definitional expansion of `ProbabilityTheory.birthDeathScaleStep`. -/
theorem birthDeathScaleStep_def (p : ℕ → ℝ) (k : ℕ) :
    birthDeathScaleStep p k = ∏ j ∈ Finset.Icc 1 k, ((1 - p j) / p j) := (rfl)

/-- The zeroth scale increment equals `1`. -/
@[simp, grind =]
theorem birthDeathScaleStep_zero (p : ℕ → ℝ) : birthDeathScaleStep p 0 = 1 := by
  simp [birthDeathScaleStep_def]

/-- Successor recurrence for `birthDeathScaleStep`. -/
theorem birthDeathScaleStep_succ (p : ℕ → ℝ) (k : ℕ) :
    birthDeathScaleStep p (k + 1) = birthDeathScaleStep p k * ((1 - p (k + 1)) / p (k + 1)) := by
  rw [birthDeathScaleStep_def, birthDeathScaleStep_def, Finset.prod_Icc_succ_top (by omega)]

/-- Every scale increment is strictly positive when `0 < p i < 1` for all `i ≥ 1`. -/
theorem birthDeathScaleStep_pos {p : ℕ → ℝ} (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (k : ℕ) :
    0 < birthDeathScaleStep p k := by
  rw [birthDeathScaleStep_def]; refine Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨h0, h1⟩ := hp j (Finset.mem_Icc.mp hj).1; exact div_pos (sub_pos.mpr h1) h0

/-- Definitional expansion of `ProbabilityTheory.birthDeathScale`. -/
theorem birthDeathScale_def (p : ℕ → ℝ) (i : ℕ) :
    birthDeathScale p i = ∑ k ∈ Finset.range i, birthDeathScaleStep p k := (rfl)

/-- The scale function vanishes at `0`. -/
@[simp, grind =]
theorem birthDeathScale_zero (p : ℕ → ℝ) : birthDeathScale p 0 = 0 := by simp [birthDeathScale_def]

/-- The scale function takes value `1` at `1`. -/
@[simp, grind =]
theorem birthDeathScale_one (p : ℕ → ℝ) : birthDeathScale p 1 = 1 := by simp [birthDeathScale_def]

/-- Successor increment relation for `birthDeathScale`. -/
theorem birthDeathScale_succ (p : ℕ → ℝ) (i : ℕ) :
    birthDeathScale p (i + 1) = birthDeathScale p i + birthDeathScaleStep p i := by
  rw [birthDeathScale_def, birthDeathScale_def, Finset.sum_range_succ]

/-- The scale function is nonnegative everywhere when `0 < p i < 1` for all `i ≥ 1`. -/
theorem birthDeathScale_nonneg {p : ℕ → ℝ} (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (i : ℕ) :
    0 ≤ birthDeathScale p i := by
  rw [birthDeathScale_def]; exact Finset.sum_nonneg fun k _ ↦ (birthDeathScaleStep_pos hp k).le

/-- The scale function is strictly positive at every `i ≥ 1` when `0 < p j < 1` for `j ≥ 1`. -/
theorem birthDeathScale_pos {p : ℕ → ℝ} (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {i : ℕ} (hi : 1 ≤ i) :
    0 < birthDeathScale p i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [birthDeathScale_succ]; linarith [birthDeathScale_nonneg hp m, birthDeathScaleStep_pos hp m]

/-- The scale function is strictly increasing on `ℕ` when `0 < p i < 1` for all `i ≥ 1`. -/
theorem birthDeathScale_strictMono {p : ℕ → ℝ} (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) :
    StrictMono (birthDeathScale p) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [birthDeathScale_succ]; linarith [birthDeathScaleStep_pos hp i]

/-- **Discrete harmonicity of the natural scale function.** For every `i ≥ 1` with `p i ≠ 0`,
`p i * birthDeathScale p (i + 1) + (1 - p i) * birthDeathScale p (i - 1) = birthDeathScale p i`. -/
theorem birthDeathScale_harmonic {p : ℕ → ℝ} {i : ℕ} (hp : p i ≠ 0) (hi : 1 ≤ i) :
    p i * birthDeathScale p (i + 1) + (1 - p i) * birthDeathScale p (i - 1) =
      birthDeathScale p i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [Nat.succ_eq_add_one] at hp ⊢
  rw [Nat.add_sub_cancel, birthDeathScale_succ p (m + 1), birthDeathScale_succ p m,
    birthDeathScaleStep_succ p m]
  field_simp [hp]; ring

end BirthDeathScale

/-! ### 3. Right-clamped auxiliary kernel and uniform finite-time entrance -/

section ClampedKernel

private noncomputable def birthDeathClampRight (p : ℕ → ℝ) (N : ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun x ↦ if x < N then birthDeathKernel p x else Measure.dirac N

private lemma birthDeathClampRight_of_lt (p : ℕ → ℝ) {N x : ℕ} (hx : x < N) :
    birthDeathClampRight p N x = birthDeathKernel p x := by
  change (if x < N then birthDeathKernel p x else Measure.dirac N) = birthDeathKernel p x; simp [hx]

private lemma birthDeathClampRight_of_ge (p : ℕ → ℝ) {N x : ℕ} (hx : N ≤ x) :
    birthDeathClampRight p N x = Measure.dirac N := by
  change (if x < N then birthDeathKernel p x else Measure.dirac N) = Measure.dirac N
  simp [not_lt.mpr hx]

private instance instIsMarkovKernelBirthDeathClampRight (p : ℕ → ℝ) (N : ℕ) :
    IsMarkovKernel (birthDeathClampRight p N) where
  isProbabilityMeasure x := by
    by_cases hx : x < N
    · rw [birthDeathClampRight_of_lt p hx]; infer_instance
    · rw [birthDeathClampRight_of_ge p (not_lt.mp hx)]; infer_instance

private lemma withTop_one_add_le_succ_iff (t : WithTop ℕ) (n : ℕ) :
    1 + t ≤ ((n + 1 : ℕ) : WithTop ℕ) ↔ t ≤ (n : WithTop ℕ) := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    change WithTop.some (1 + k) ≤ WithTop.some (n + 1) ↔ WithTop.some k ≤ WithTop.some n
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

private lemma hittingAfter_pos_of_notMem_zero {A : Set ℕ} {ω : ℕ → ℕ} (h0 : ω 0 ∉ A) :
    (0 : WithTop ℕ) < Function.hittingAfter ω A 0 := by
  by_contra! hle
  obtain ⟨j, ⟨_, hj0⟩, hjA⟩ := Function.hittingAfter_le_iff.mp (hle : _ ≤ WithTop.some 0)
  exact h0 ((by omega : j = 0) ▸ hjA)

private lemma hittingAfter_eq_top_of_subset {A B : Set ℕ} (hAB : A ⊆ B) (ω : ℕ → ℕ)
    (htop : Function.hittingAfter ω B 0 = ⊤) :
    Function.hittingAfter ω A 0 = ⊤ := by
  cases h : Function.hittingAfter ω A 0 with
  | top => rfl
  | coe k =>
    have hle : Function.hittingAfter ω A 0 ≤ WithTop.some k := by
      change Function.hittingAfter ω A 0 ≤ (k : WithTop ℕ); rw [h]; exact le_rfl
    obtain ⟨j, ⟨_, hjk⟩, hjA⟩ := Function.hittingAfter_le_iff.mp hle
    have hleB : Function.hittingAfter ω B 0 ≤ WithTop.some k :=
      Function.hittingAfter_le_iff.mpr ⟨j, ⟨Nat.zero_le _, hjk⟩, hAB hjA⟩
    rw [htop] at hleB; exact absurd hleB (by simp)

private lemma hittingAfter_zero_eq_one_add_shift {A : Set ℕ} {ω : ℕ → ℕ} (h0 : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = 1 + Function.hittingAfter (shift ℕ ω) A 0 := by
  apply WithTop.eq_of_forall_le_coe_iff; rintro (_ | k)
  · refine iff_of_false (not_le_of_gt (hittingAfter_pos_of_notMem_zero h0)) ?_
    induction Function.hittingAfter (shift ℕ ω) A 0 using WithTop.recTopCoe with
    | top => simp
    | coe j => intro hj; have hj' : 1 + j ≤ 0 := WithTop.coe_le_coe.mp hj; omega
  · refine Iff.trans ?_ (withTop_one_add_le_succ_iff _ k).symm
    change Function.hittingAfter ω A 0 ≤ WithTop.some (k + 1) ↔
      Function.hittingAfter (shift ℕ ω) A 0 ≤ WithTop.some k
    rw [Function.hittingAfter_le_iff, Function.hittingAfter_le_iff]
    refine ⟨fun ⟨j, ⟨_, hjk⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjk⟩, hjA⟩ ↦
      ⟨j + 1, ⟨Nat.zero_le _, by omega⟩, by simpa [shift_apply] using hjA⟩⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd hjA h0
    · exact ⟨j - 1, ⟨Nat.zero_le _, by omega⟩,
        by simpa [shift_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hjA⟩

private lemma measurableSet_hittingAfter_le (A : Set ℕ) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | Function.hittingAfter ω A 0 ≤ (n : WithTop ℕ)} :=
  (measurableSet_Iic : MeasurableSet (Set.Iic (n : WithTop ℕ))).preimage
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      MeasurableSet.of_discrete).measurable'

private lemma markovChainLaw_dirac_shift_one_apply (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    (x : ℕ) {E : Set (ℕ → ℕ)} (hE : MeasurableSet E) :
    markovChainLaw (Measure.dirac x) κ ((shift ℕ)^[1] ⁻¹' E) =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ E ∂(κ x) := by
  rw [← Measure.map_apply (measurable_shift_iterate 1) hE,
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE κ.markovChainKernel.measurable.aemeasurable]
  exact lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply]

private lemma lintegral_markovChainLaw_dirac_shift_one (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    (x : ℕ) {G : (ℕ → ℕ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ((shift ℕ)^[1] ω) ∂(markovChainLaw (Measure.dirac x) κ) =
      ∫⁻ y, (∫⁻ ω, G ω ∂(markovChainLaw (Measure.dirac y) κ)) ∂(κ x) := by
  rw [← MeasureTheory.lintegral_map hG (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hG.aemeasurable]
  exact lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply]

private lemma markovChainLaw_dirac_null_of_zero_imp (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    (x : ℕ) {S : Set (ℕ → ℕ)} (h : ∀ ω ∈ S, ω 0 = x → False) :
    markovChainLaw (Measure.dirac x) κ S = 0 :=
  measure_mono_null (t := {ω : ℕ → ℕ | ω 0 ≠ x}) (fun ω hω hx ↦ h ω hω hx)
    (ae_iff.mp (κ.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete (Set.mem_singleton x)))

private lemma ae_hittingAfter_ne_top_of_law_eq_one (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    (A : Set ℕ) (x : ℕ)
    (h : markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≠ ⊤} = 1) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, Function.hittingAfter ω A 0 ≠ ⊤ := by
  have heq : {a : ℕ → ℕ | ¬Function.hittingAfter a A 0 ≠ ⊤} =
      ({ω : ℕ → ℕ | Function.hittingAfter ω A 0 ≠ ⊤})ᶜ := by ext ω; simp
  rw [ae_iff, heq,
    prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)]
  exact h

private lemma markovChainLaw_hittingAfter_le_succ_eq_integral (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    {A : Set ℕ} {x : ℕ} (hx : x ∉ A) (n : ℕ) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 ≤ ((n + 1 : ℕ) : WithTop ℕ)} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | Function.hittingAfter ω A 0 ≤ (n : WithTop ℕ)} ∂(κ x) := by
  let E : Set (ℕ → ℕ) := {ω | Function.hittingAfter ω A 0 ≤ (n : WithTop ℕ)}
  have hae : {ω : ℕ → ℕ | Function.hittingAfter ω A 0 ≤ ((n + 1 : ℕ) : WithTop ℕ)}
      =ᵐ[markovChainLaw (Measure.dirac x) κ] ((shift ℕ)^[1] ⁻¹' E) := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete (show x ∈ Aᶜ from hx)]
      with ω hω0
    simp only [Set.mem_preimage, Function.iterate_one, E, Set.mem_ofPred_eq,
      hittingAfter_zero_eq_one_add_shift hω0, withTop_one_add_le_succ_iff]
  rw [measure_congr hae,
    markovChainLaw_dirac_shift_one_apply κ x (measurableSet_hittingAfter_le A n)]

private lemma markovChainLaw_hittingAfter_le_of_mem (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    {A : Set ℕ} {x : ℕ} (hx : x ∈ A) (n : ℕ) :
    markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω A 0 ≤ (n : WithTop ℕ)} = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_le A n)]
  exact markovChainLaw_dirac_null_of_zero_imp κ x fun ω hle h0 ↦
    hle ((Function.hittingAfter_le_of_mem le_rfl (by simpa [h0] using hx)).trans
      (WithTop.coe_le_coe.mpr (Nat.zero_le n)))

private lemma prod_le_one_of_bounds {N : ℕ} {f : ℕ → ℝ} (h0 : ∀ j ∈ Finset.Icc 1 N, 0 ≤ f j)
    (h1 : ∀ j ∈ Finset.Icc 1 N, f j ≤ 1) {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 N) :
    ∏ j ∈ s, f j ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha' : a ∈ Finset.Icc 1 N := hs (Finset.mem_insert_self a t)
    have ht : t ⊆ Finset.Icc 1 N := fun j hj ↦ hs (Finset.mem_insert_of_mem hj)
    calc f a * ∏ j ∈ t, f j ≤ 1 * 1 :=
          mul_le_mul (h1 a ha') (ih ht) (Finset.prod_nonneg fun j hj ↦ h0 j (ht hj)) zero_le_one
      _ = 1 := mul_one 1

private lemma birthDeathClampRight_hittingAfter_le_of_le {p : ℕ → ℝ}
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (N : ℕ) :
    ∀ (d x : ℕ), x ≤ N → N - x ≤ d →
      ENNReal.ofReal (∏ j ∈ Finset.Ico (max x 1) N, p j) ≤
        markovChainLaw (Measure.dirac x) (birthDeathClampRight p N)
          {ω | Function.hittingAfter ω {N} 0 ≤ (d : WithTop ℕ)} := by
  intro d; induction d with
  | zero =>
    intro x hxN hdx; have hx_eq : x = N := by omega
    rw [hx_eq, markovChainLaw_hittingAfter_le_of_mem _ (Set.mem_singleton N) 0,
      Finset.Ico_eq_empty (by omega), Finset.prod_empty, ENNReal.ofReal_one]
  | succ d ih =>
    intro x hxN hdx
    rcases eq_or_lt_of_le hxN with rfl | hlt
    · rw [markovChainLaw_hittingAfter_le_of_mem _ (Set.mem_singleton x) (d + 1),
        Finset.Ico_eq_empty (by omega), Finset.prod_empty, ENNReal.ofReal_one]
    · rw [markovChainLaw_hittingAfter_le_succ_eq_integral _ (by simp; omega) d,
        birthDeathClampRight_of_lt p hlt]
      cases x with
      | zero => rw [lintegral_birthDeathKernel_zero]; simpa using ih 1 (by omega) (by omega)
      | succ m =>
        obtain ⟨hp0, hp1⟩ := hp (m + 1) (by omega)
        rw [lintegral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le]
        have hstep := ih (m + 2) (by omega) (by omega)
        rw [Nat.max_eq_left (by omega : 1 ≤ m + 1)]
        rw [Nat.max_eq_left (by omega : 1 ≤ m + 2)] at hstep
        have hsplit : Finset.Ico (m + 1) N = insert (m + 1) (Finset.Ico (m + 2) N) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.prod_insert (by simp), ENNReal.ofReal_mul hp0.le]
        exact (mul_le_mul_right hstep _).trans le_self_add

private lemma birthDeathClampRight_maxHittingTail_lt_one {p : ℕ → ℝ}
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (N : ℕ) :
    (birthDeathClampRight p N).maxHittingTail {N} (N + 2) < 1 := by
  let c : ℝ := ∏ j ∈ Finset.Icc 1 N, p j
  have hp0' : ∀ j ∈ Finset.Icc 1 N, 0 ≤ p j := fun j hj ↦ (hp j (Finset.mem_Icc.mp hj).1).1.le
  have hp1' : ∀ j ∈ Finset.Icc 1 N, p j ≤ 1 := fun j hj ↦ (hp j (Finset.mem_Icc.mp hj).1).2.le
  have hc_pos : 0 < c := Finset.prod_pos fun j hj ↦ (hp j (Finset.mem_Icc.mp hj).1).1
  have hc_le : c ≤ 1 := prod_le_one_of_bounds hp0' hp1' Finset.Subset.rfl
  have hpoint : ∀ x : ℕ,
      markovChainLaw (Measure.dirac x) (birthDeathClampRight p N)
        {ω | ((N + 2 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {N} 0} ≤
      ENNReal.ofReal (1 - c) := fun x ↦ by
    have hcompl :
        {ω : ℕ → ℕ | ((N + 2 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {N} 0} =
          {ω : ℕ → ℕ | Function.hittingAfter ω {N} 0 ≤ ((N + 1 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      induction Function.hittingAfter ω {N} 0 using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        change WithTop.some (N + 2) ≤ WithTop.some k ↔ WithTop.some (N + 1) < WithTop.some k
        rw [WithTop.coe_le_coe, WithTop.coe_lt_coe]; omega
    have hlow : ENNReal.ofReal c ≤
        markovChainLaw (Measure.dirac x) (birthDeathClampRight p N)
          {ω | Function.hittingAfter ω {N} 0 ≤ ((N + 1 : ℕ) : WithTop ℕ)} := by
      by_cases hxN : x ≤ N
      · have hc_sub : c ≤ ∏ j ∈ Finset.Ico (max x 1) N, p j := by
          have hsub : Finset.Ico (max x 1) N ⊆ Finset.Icc 1 N := by
            intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
          dsimp only [c]; rw [← Finset.prod_sdiff hsub]
          exact mul_le_of_le_one_left (Finset.prod_nonneg fun j hj ↦ hp0' j (hsub hj))
            (prod_le_one_of_bounds hp0' hp1' Finset.sdiff_subset)
        exact (ENNReal.ofReal_le_ofReal hc_sub).trans
          (birthDeathClampRight_hittingAfter_le_of_le hp N (N + 1) x hxN (by omega))
      · rw [markovChainLaw_hittingAfter_le_succ_eq_integral _ (by simp; omega) N,
          birthDeathClampRight_of_ge p (not_le.mp hxN).le, lintegral_dirac,
          markovChainLaw_hittingAfter_le_of_mem _ (Set.mem_singleton N) N]
        exact ENNReal.ofReal_le_one.mpr hc_le
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_hittingAfter_le {N} (N + 1)),
      ENNReal.ofReal_sub 1 hc_pos.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hlow 1
  rw [Kernel.maxHittingTail_def]; refine (iSup_le hpoint).trans_lt ?_
  rw [ENNReal.ofReal_lt_one]; linarith

private lemma birthDeathClampRight_hittingAfter_ne_top {p : ℕ → ℝ}
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (N x : ℕ) :
    markovChainLaw (Measure.dirac x) (birthDeathClampRight p N)
      {ω | Function.hittingAfter ω {N} 0 ≠ ⊤} = 1 := by
  have hlt := (birthDeathClampRight p N).iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one
    MeasurableSet.of_discrete (by omega : 0 < N + 2)
    (birthDeathClampRight_maxHittingTail_lt_one hp N)
  exact (birthDeathClampRight p N).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
    MeasurableSet.of_discrete
    ((le_iSup (fun y ↦ (birthDeathClampRight p N).meanSetHittingTime {N} y) x).trans_lt hlt).ne

private lemma birthDeathKernel_hittingAfter_le_eq_clampRight (p : ℕ → ℝ) {A : Set ℕ} {N : ℕ}
    (hNA : N ∈ A) :
    ∀ (k i : ℕ), i ≤ N →
      markovChainLaw (Measure.dirac i) (birthDeathKernel p)
          {ω | Function.hittingAfter ω A 0 ≤ (k : WithTop ℕ)} =
        markovChainLaw (Measure.dirac i) (birthDeathClampRight p N)
          {ω | Function.hittingAfter ω A 0 ≤ (k : WithTop ℕ)} := by
  intro k; induction k with
  | zero =>
    intro i hiN; by_cases hiA : i ∈ A
    · rw [markovChainLaw_hittingAfter_le_of_mem _ hiA 0,
        markovChainLaw_hittingAfter_le_of_mem _ hiA 0]
    · have h0 : ∀ (κ : Kernel ℕ ℕ) [IsMarkovKernel κ],
          markovChainLaw (Measure.dirac i) κ
            {ω | Function.hittingAfter ω A 0 ≤ ((0 : ℕ) : WithTop ℕ)} = 0 := fun κ _ ↦
        markovChainLaw_dirac_null_of_zero_imp κ i fun ω hle h0 ↦
          not_lt_of_ge hle (hittingAfter_pos_of_notMem_zero (by rwa [h0]))
      rw [h0 (birthDeathKernel p), h0 (birthDeathClampRight p N)]
  | succ k ih =>
    intro i hiN; by_cases hiA : i ∈ A
    · rw [markovChainLaw_hittingAfter_le_of_mem _ hiA (k + 1),
        markovChainLaw_hittingAfter_le_of_mem _ hiA (k + 1)]
    · have hilt : i < N := lt_of_le_of_ne hiN (fun h ↦ hiA (h ▸ hNA))
      rw [markovChainLaw_hittingAfter_le_succ_eq_integral _ hiA k,
        markovChainLaw_hittingAfter_le_succ_eq_integral _ hiA k,
        birthDeathClampRight_of_lt p hilt]
      cases i with
      | zero =>
        rw [lintegral_birthDeathKernel_zero, lintegral_birthDeathKernel_zero]; exact ih 1 (by omega)
      | succ m =>
        rw [lintegral_birthDeathKernel_succ, lintegral_birthDeathKernel_succ,
          ih (m + 2) (by omega), ih m (by omega)]

private lemma birthDeathKernel_hittingAfter_ne_top_of_mem {p : ℕ → ℝ}
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {A : Set ℕ} {N i : ℕ} (hNA : N ∈ A) (hiN : i ≤ N) :
    markovChainLaw (Measure.dirac i) (birthDeathKernel p)
      {ω | Function.hittingAfter ω A 0 ≠ ⊤} = 1 := by
  have hunion : ∀ (κ : Kernel ℕ ℕ) [IsMarkovKernel κ],
      markovChainLaw (Measure.dirac i) κ {ω | Function.hittingAfter ω A 0 ≠ ⊤} =
        ⨆ k : ℕ, markovChainLaw (Measure.dirac i) κ
          {ω | Function.hittingAfter ω A 0 ≤ (k : WithTop ℕ)} := fun κ _ ↦ by
    have hmon : Monotone fun k : ℕ ↦
        {ω : ℕ → ℕ | Function.hittingAfter ω A 0 ≤ (k : WithTop ℕ)} :=
      fun a b hab _ hω ↦ hω.trans (WithTop.coe_le_coe.mpr hab)
    have heq : (⋃ k : ℕ, {ω : ℕ → ℕ | Function.hittingAfter ω A 0 ≤ (k : WithTop ℕ)}) =
        {ω : ℕ → ℕ | Function.hittingAfter ω A 0 ≠ ⊤} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      induction Function.hittingAfter ω A 0 using WithTop.recTopCoe with
      | top => simp
      | coe k => exact ⟨fun _ ↦ WithTop.coe_ne_top, fun _ ↦ ⟨k, le_rfl⟩⟩
    rw [← heq, hmon.measure_iUnion]
  rw [hunion (birthDeathKernel p),
    iSup_congr fun k ↦ birthDeathKernel_hittingAfter_le_eq_clampRight p hNA k i hiN,
    ← hunion (birthDeathClampRight p N)]
  refine le_antisymm prob_le_one ?_
  rw [← birthDeathClampRight_hittingAfter_ne_top hp N i]
  exact measure_mono fun ω hω htop ↦
    hω (hittingAfter_eq_top_of_subset (Set.singleton_subset_iff.mpr hNA) ω htop)

private lemma birthDeathKernel_hitBeforeProb_eq_clampRight (p : ℕ → ℝ) {l i r : ℕ}
    (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    (birthDeathKernel p).hitBeforeProb {r} {l} i =
      (birthDeathClampRight p r).hitBeforeProb {r} {l} i := by
  let T (n : ℕ) : Set (ℕ → ℕ) :=
    {ω | ω ∈ hitBeforeEvent ({r} : Set ℕ) {l} ∧
      Function.hittingAfter ω {r} 0 ≤ (n : WithTop ℕ)}
  have hT_meas : ∀ n : ℕ, MeasurableSet (T n) := fun n ↦
    (measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete).inter
      (measurableSet_hittingAfter_le {r} n)
  have hT_step : ∀ (n x : ℕ) (κ : Kernel ℕ ℕ) [IsMarkovKernel κ], x ≠ r → x ≠ l →
      markovChainLaw (Measure.dirac x) κ (T (n + 1)) =
        ∫⁻ y, markovChainLaw (Measure.dirac y) κ (T n) ∂(κ x) := fun n x κ _ hxr hxl ↦ by
    have hae : (T (n + 1) : Set (ℕ → ℕ)) =ᵐ[markovChainLaw (Measure.dirac x) κ]
        ((shift ℕ)^[1] ⁻¹' T n) := by
      filter_upwards [κ.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
        (show x ∈ ({r, l} : Set ℕ)ᶜ by simp [hxr, hxl])] with ω hω0
      have h0r : ω 0 ∉ ({r} : Set ℕ) := Set.notMem_singleton_iff.mpr fun h ↦ hω0 (Or.inl h)
      have h0l : ω 0 ∉ ({l} : Set ℕ) := Set.notMem_singleton_iff.mpr fun h ↦ hω0 (Or.inr h)
      simp only [Set.mem_preimage, Function.iterate_one, T, mem_hitBeforeEvent_iff,
        Set.mem_ofPred_eq, hittingAfter_zero_eq_one_add_shift h0r,
        hittingAfter_zero_eq_one_add_shift h0l, withTop_one_add_le_succ_iff]
      refine and_congr_left' ?_
      induction Function.hittingAfter (shift ℕ ω) {r} 0 using WithTop.recTopCoe with
      | top => simp
      | coe a =>
        induction Function.hittingAfter (shift ℕ ω) {l} 0 using WithTop.recTopCoe with
        | top => simp
        | coe b =>
          change WithTop.some (1 + a) < WithTop.some (1 + b) ↔ WithTop.some a < WithTop.some b
          rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe]; omega
    rw [measure_congr hae, markovChainLaw_dirac_shift_one_apply κ x (hT_meas n)]
  have hT_r : ∀ (n : ℕ) (κ : Kernel ℕ ℕ) [IsMarkovKernel κ],
      markovChainLaw (Measure.dirac r) κ (T n) = 1 := fun n κ _ ↦ by
    rw [← prob_compl_eq_zero_iff (hT_meas n)]
    refine markovChainLaw_dirac_null_of_zero_imp κ r fun ω hnot h0 ↦ ?_
    have h0' : Function.hittingAfter ω {r} 0 = 0 :=
      le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl (by simpa using h0))
    refine hnot ⟨?_, h0' ▸ bot_le⟩; rw [mem_hitBeforeEvent_iff, h0']
    exact hittingAfter_pos_of_notMem_zero (by simp [h0]; omega)
  have hT_l : ∀ (n : ℕ) (κ : Kernel ℕ ℕ) [IsMarkovKernel κ],
      markovChainLaw (Measure.dirac l) κ (T n) = 0 := fun n κ _ ↦
    markovChainLaw_dirac_null_of_zero_imp κ l fun ω hmem h0 ↦ by
      have h0' : Function.hittingAfter ω {l} 0 = 0 :=
        le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl (by simpa using h0))
      exact not_lt_bot (h0' ▸ mem_hitBeforeEvent_iff.mp hmem.1)
  have heq_T : ∀ (n x : ℕ), l ≤ x → x ≤ r →
      markovChainLaw (Measure.dirac x) (birthDeathKernel p) (T n) =
        markovChainLaw (Measure.dirac x) (birthDeathClampRight p r) (T n) := by
    intro n; induction n with
    | zero =>
      intro x hlx hxr; rcases eq_or_lt_of_le hxr with hxr_eq | hxr_lt
      · rw [hxr_eq, hT_r, hT_r]
      · have hnone : ∀ (κ : Kernel ℕ ℕ) [IsMarkovKernel κ],
            markovChainLaw (Measure.dirac x) κ (T 0) = 0 := fun κ _ ↦
          markovChainLaw_dirac_null_of_zero_imp κ x fun ω hmem h0 ↦
            not_lt_of_ge hmem.2 (hittingAfter_pos_of_notMem_zero (by simp [h0]; omega))
        rw [hnone (birthDeathKernel p), hnone (birthDeathClampRight p r)]
    | succ n ih =>
      intro x hlx hxr; rcases eq_or_lt_of_le hxr with hxr_eq | hxr_lt
      · rw [hxr_eq, hT_r, hT_r]
      · rcases eq_or_lt_of_le hlx with hlx_eq | hlx_lt
        · rw [← hlx_eq, hT_l, hT_l]
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
          rw [hT_step n (m + 1) (birthDeathKernel p) (by omega) (by omega),
            hT_step n (m + 1) (birthDeathClampRight p r) (by omega) (by omega),
            birthDeathClampRight_of_lt p hxr_lt,
            lintegral_birthDeathKernel_succ, lintegral_birthDeathKernel_succ,
            ih (m + 2) (by omega) (by omega), ih m (by omega) (by omega)]
  have hunion_T : ∀ (κ : Kernel ℕ ℕ) [IsMarkovKernel κ],
      κ.ennrealHitBeforeProb {r} {l} i = ⨆ n : ℕ, markovChainLaw (Measure.dirac i) κ (T n) :=
    fun κ _ ↦ by
      have hmon : Monotone T := fun a b hab _ hω ↦ ⟨hω.1, hω.2.trans (WithTop.coe_le_coe.mpr hab)⟩
      have heq : (⋃ n : ℕ, T n) = hitBeforeEvent {r} {l} := by
        ext ω; simp only [Set.mem_iUnion, T, Set.mem_ofPred_eq]
        refine ⟨fun ⟨_, hω, _⟩ ↦ hω, fun hω ↦ ?_⟩
        cases hBω : Function.hittingAfter ω {r} 0 with
        | top =>
          have hlt := mem_hitBeforeEvent_iff.mp hω; rw [hBω] at hlt; exact absurd hlt not_top_lt
        | coe n => exact ⟨n, hω, le_rfl⟩
      rw [Kernel.ennrealHitBeforeProb_def, ← heq, hmon.measure_iUnion]
  rw [Kernel.hitBeforeProb_eq_toReal_ennrealHitBeforeProb,
    Kernel.hitBeforeProb_eq_toReal_ennrealHitBeforeProb,
    hunion_T (birthDeathKernel p), hunion_T (birthDeathClampRight p r),
    iSup_congr fun n ↦ heq_T n i hli hir]

end ClampedKernel

/-! ### 4. Two-barrier exit probabilities -/

section TwoBarrierExit

/-- Starting from any state `i` between `l` and `r` (`l ≤ i ≤ r`, `l < r`), the birth-and-death
chain enters `{l, r}` in finite time almost surely. -/
theorem birthDeathKernel_hittingAfter_pair_ne_top {p : ℕ → ℝ} (_hp0 : p 0 = 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {l i r : ℕ} (_hli : l ≤ i) (hir : i ≤ r) (_hlr : l < r) :
    markovChainLaw (Measure.dirac i) (birthDeathKernel p)
      {ω | Function.hittingAfter ω ({l, r} : Set ℕ) 0 ≠ ⊤} = 1 :=
  birthDeathKernel_hittingAfter_ne_top_of_mem hp (by simp) hir

/-- **Two-barrier upper exit probability.** For `l ≤ i ≤ r` with `l < r`, the probability that the
reflecting birth-and-death chain started at `i` hits `r` strictly before `l` equals
`(birthDeathScale p i - birthDeathScale p l) / (birthDeathScale p r - birthDeathScale p l)`. -/
theorem birthDeathKernel_hitBeforeProb_right {p : ℕ → ℝ} (_hp0 : p 0 = 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {l i r : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    (birthDeathKernel p).hitBeforeProb {r} {l} i =
      (birthDeathScale p i - birthDeathScale p l) /
        (birthDeathScale p r - birthDeathScale p l) := by
  let κ := birthDeathClampRight p r
  let D : ℝ := birthDeathScale p r - birthDeathScale p l
  have hD_pos : 0 < D := sub_pos.mpr (birthDeathScale_strictMono hp hlr)
  let u : ℕ → ℝ := fun x ↦
    if x ≤ l then 0 else if r ≤ x then 1 else (birthDeathScale p x - birthDeathScale p l) / D
  have hu_le_l : ∀ x ≤ l, u x = 0 := fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hu_ge_r : ∀ x, r ≤ x → u x = 1 := fun x hx ↦ by
    have hnl : ¬ x ≤ l := by omega
    dsimp only [u]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hu_mid : ∀ x, l ≤ x → x ≤ r → u x = (birthDeathScale p x - birthDeathScale p l) / D := by
    intro x hlx hxr; rcases eq_or_lt_of_le hlx with rfl | hlx'
    · rw [hu_le_l l le_rfl, sub_self, zero_div]
    · rcases eq_or_lt_of_le hxr with hxr_eq | hxr'
      · rw [hxr_eq, hu_ge_r r le_rfl, div_self hD_pos.ne']
      · dsimp only [u]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hu_bdd : ∀ x : ℕ, |u x| ≤ 1 := fun x ↦ by
    by_cases hxl : x ≤ l
    · rw [hu_le_l x hxl]; norm_num
    · by_cases hxr : r ≤ x
      · rw [hu_ge_r x hxr]; norm_num
      · rw [hu_mid x (by omega) (by omega), abs_of_nonneg]
        · rw [div_le_one hD_pos]
          linarith [(birthDeathScale_strictMono hp (show x < r by omega)).le]
        · exact div_nonneg (sub_nonneg.mpr (birthDeathScale_strictMono hp (show l < x by omega)).le)
            hD_pos.le
  have hhit : ∀ x : ℕ, markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω (({r} : Set ℕ) ∪ {l}) 0 ≠ ⊤} = 1 := fun x ↦ by
    refine le_antisymm prob_le_one ?_; rw [← birthDeathClampRight_hittingAfter_ne_top hp r x]
    exact measure_mono fun ω hω htop ↦
      hω (hittingAfter_eq_top_of_subset Set.subset_union_left ω htop)
  have hharm : ∀ x ∉ ({r} : Set ℕ) ∪ {l}, u x = ∫ y, u y ∂(κ x) := fun x hx ↦ by
    have hxr : x ≠ r := fun h ↦ hx (Or.inl h); have hxl : x ≠ l := fun h ↦ hx (Or.inr h)
    by_cases hlt_l : x < l
    · rw [hu_le_l x hlt_l.le, birthDeathClampRight_of_lt p (by omega : x < r)]
      cases x with
      | zero => rw [integral_birthDeathKernel_zero, hu_le_l 1 (by omega)]
      | succ m =>
        obtain ⟨hp0, hp1⟩ := hp (m + 1) (by omega)
        rw [integral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le,
          hu_le_l (m + 2) (by omega), hu_le_l m (by omega)]; ring
    · by_cases hgt_r : r < x
      · rw [hu_ge_r x hgt_r.le, birthDeathClampRight_of_ge p hgt_r.le, integral_dirac,
          hu_ge_r r le_rfl]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
        obtain ⟨hp0, hp1⟩ := hp (m + 1) (by omega)
        rw [birthDeathClampRight_of_lt p (by omega : m + 1 < r),
          integral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le,
          hu_mid (m + 1) (by omega) (by omega),
          hu_mid (m + 2) (by omega) (by omega), hu_mid m (by omega) (by omega)]
        have hscale := birthDeathScale_harmonic hp0.ne' (show 1 ≤ m + 1 by omega)
        simp only [Nat.add_sub_cancel] at hscale
        calc (birthDeathScale p (m + 1) - birthDeathScale p l) / D
            = (p (m + 1) * birthDeathScale p (m + 2) +
                (1 - p (m + 1)) * birthDeathScale p m - birthDeathScale p l) / D := by rw [hscale]
          _ = p (m + 1) * ((birthDeathScale p (m + 2) - birthDeathScale p l) / D) +
                (1 - p (m + 1)) * ((birthDeathScale p m - birthDeathScale p l) / D) := by
              field_simp [hD_pos.ne']; ring
  have heq := κ.eq_hitBeforeProb_of_bounded MeasurableSet.of_discrete MeasurableSet.of_discrete
    (Set.disjoint_singleton.mpr hlr.ne') hhit Measurable.of_discrete ⟨1, hu_bdd⟩
    (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, hu_ge_r r le_rfl])
    (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, hu_le_l l le_rfl]) hharm i
  rw [birthDeathKernel_hitBeforeProb_eq_clampRight p hli hir hlr, ← heq, hu_mid i hli hir]

/-- **Two-barrier lower exit probability.** For `l ≤ i ≤ r` with `l < r`, the probability that the
reflecting birth-and-death chain started at `i` hits `l` strictly before `r` equals
`(birthDeathScale p r - birthDeathScale p i) / (birthDeathScale p r - birthDeathScale p l)`. -/
theorem birthDeathKernel_hitBeforeProb_left {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {l i r : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    (birthDeathKernel p).hitBeforeProb {l} {r} i =
      (birthDeathScale p r - birthDeathScale p i) /
        (birthDeathScale p r - birthDeathScale p l) := by
  have hpair : markovChainLaw (Measure.dirac i) (birthDeathKernel p)
      {ω | Function.hittingAfter ω (({l} : Set ℕ) ∪ {r}) 0 ≠ ⊤} = 1 := by
    rw [Set.singleton_union]; exact birthDeathKernel_hittingAfter_pair_ne_top hp0 hp hli hir hlr
  have hsum := (birthDeathKernel p).hitBeforeProb_add_symm_eq_one
    MeasurableSet.of_discrete MeasurableSet.of_discrete (Set.disjoint_singleton.mpr hlr.ne) hpair
  have hright := birthDeathKernel_hitBeforeProb_right hp0 hp hli hir hlr
  have hD_ne : birthDeathScale p r - birthDeathScale p l ≠ 0 :=
    (sub_pos.mpr (birthDeathScale_strictMono hp hlr)).ne'
  calc (birthDeathKernel p).hitBeforeProb {l} {r} i
      = 1 - (birthDeathKernel p).hitBeforeProb {r} {l} i := by linarith
    _ = 1 - (birthDeathScale p i - birthDeathScale p l) /
          (birthDeathScale p r - birthDeathScale p l) := by rw [hright]
    _ = (birthDeathScale p r - birthDeathScale p i) /
          (birthDeathScale p r - birthDeathScale p l) := by field_simp [hD_ne]; ring

private lemma markovChainLaw_eq_of_kernel_eq {κ₁ κ₂ : Kernel ℕ ℕ}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) (ν : Measure ℕ) :
    markovChainLaw ν κ₁ = markovChainLaw ν κ₂ := by
  subst h; congr!

private lemma hitBeforeProb_eq_of_kernel_eq {κ₁ κ₂ : Kernel ℕ ℕ}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) (A B : Set ℕ) (i : ℕ) :
    κ₁.hitBeforeProb A B i = κ₂.hitBeforeProb A B i := by
  subst h; congr!

/-- Direct `Kernel.reflectingBirthDeathKernel` form of
`birthDeathKernel_hittingAfter_pair_ne_top`. -/
theorem reflectingBirthDeathKernel_hittingAfter_pair_ne_top {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp_icc : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1)
    {l i r : ℕ} (hir : i ≤ r) :
    markovChainLaw (Measure.dirac i) (Kernel.reflectingBirthDeathKernel p hp0 hp_icc)
      {ω | Function.hittingAfter ω ({l, r} : Set ℕ) 0 ≠ ⊤} = 1 := by
  rw [markovChainLaw_eq_of_kernel_eq
    (birthDeathKernel_eq_reflectingBirthDeathKernel hp0 hp_icc).symm]
  exact birthDeathKernel_hittingAfter_ne_top_of_mem hp (by simp) hir

/-- Direct `Kernel.reflectingBirthDeathKernel` form of `birthDeathKernel_hitBeforeProb_right`. -/
theorem reflectingBirthDeathKernel_hitBeforeProb_right {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp_icc : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1)
    {l i r : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    (Kernel.reflectingBirthDeathKernel p hp0 hp_icc).hitBeforeProb {r} {l} i =
      (birthDeathScale p i - birthDeathScale p l) /
        (birthDeathScale p r - birthDeathScale p l) := by
  rw [hitBeforeProb_eq_of_kernel_eq
    (birthDeathKernel_eq_reflectingBirthDeathKernel hp0 hp_icc).symm]
  exact birthDeathKernel_hitBeforeProb_right hp0 hp hli hir hlr

/-- Direct `Kernel.reflectingBirthDeathKernel` form of `birthDeathKernel_hitBeforeProb_left`. -/
theorem reflectingBirthDeathKernel_hitBeforeProb_left {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp_icc : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1)
    {l i r : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    (Kernel.reflectingBirthDeathKernel p hp0 hp_icc).hitBeforeProb {l} {r} i =
      (birthDeathScale p r - birthDeathScale p i) /
        (birthDeathScale p r - birthDeathScale p l) := by
  rw [hitBeforeProb_eq_of_kernel_eq
    (birthDeathKernel_eq_reflectingBirthDeathKernel hp0 hp_icc).symm]
  exact birthDeathKernel_hitBeforeProb_left hp0 hp hli hir hlr

end TwoBarrierExit

/-! ### 5. Recurrence criterion under non-summable scale increments -/

section Recurrence

/-- **Recurrence criterion for reflecting birth-and-death chains.** If `0 < p i < 1` for all
`i ≥ 1` and `¬ Summable (birthDeathScaleStep p)`, then from every starting state `i : ℕ`, the
chain hits every target state `l : ℕ` in finite time almost surely. -/
theorem birthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable {p : ℕ → ℝ}
    (hp0 : p 0 = 1) (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1)
    (hsum : ¬ Summable (birthDeathScaleStep p)) (l i : ℕ) :
    markovChainLaw (Measure.dirac i) (birthDeathKernel p)
      {ω | Function.hittingAfter ω {l} 0 ≠ ⊤} = 1 := by
  by_cases hil : i ≤ l
  · exact birthDeathKernel_hittingAfter_ne_top_of_mem hp (Set.mem_singleton l) hil
  · have hli : l < i := not_le.mp hil
    let E : Set (ℕ → ℕ) := {ω | Function.hittingAfter ω {l} 0 ≠ ⊤}
    have htend_scale : Tendsto (birthDeathScale p) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg
        fun k ↦ (birthDeathScaleStep_pos hp k).le).mp hsum
    have htend_inv : Tendsto (fun r : ℕ ↦ (birthDeathScale p r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htend_scale
    have htend_ratio : Tendsto
        (fun r : ℕ ↦ (birthDeathScale p r - birthDeathScale p i) /
          (birthDeathScale p r - birthDeathScale p l)) atTop (𝓝 1) := by
      have hev : ∀ᶠ r : ℕ in atTop,
          (birthDeathScale p r - birthDeathScale p i) /
            (birthDeathScale p r - birthDeathScale p l) =
          (1 - birthDeathScale p i * (birthDeathScale p r)⁻¹) /
            (1 - birthDeathScale p l * (birthDeathScale p r)⁻¹) := by
        filter_upwards [htend_scale.eventually_gt_atTop 0] with r hr
        have hr_ne : birthDeathScale p r ≠ 0 := hr.ne'; field_simp [hr_ne]
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      have hnum : Tendsto (fun r : ℕ ↦ 1 - birthDeathScale p i * (birthDeathScale p r)⁻¹)
          atTop (𝓝 (1 - birthDeathScale p i * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_inv)
      have hden : Tendsto (fun r : ℕ ↦ 1 - birthDeathScale p l * (birthDeathScale p r)⁻¹)
          atTop (𝓝 (1 - birthDeathScale p l * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_inv)
      have hdiv := hnum.div hden (by norm_num)
      change Tendsto (fun r : ℕ ↦ (1 - birthDeathScale p i * (birthDeathScale p r)⁻¹) /
        (1 - birthDeathScale p l * (birthDeathScale p r)⁻¹)) atTop
        (𝓝 ((1 - birthDeathScale p i * 0) / (1 - birthDeathScale p l * 0))) at hdiv
      simpa using hdiv
    have htend_enn : Tendsto
        (fun r : ℕ ↦ ENNReal.ofReal ((birthDeathScale p r - birthDeathScale p i) /
          (birthDeathScale p r - birthDeathScale p l))) atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_ratio
    have hle_all : ∀ᶠ r : ℕ in atTop,
        ENNReal.ofReal ((birthDeathScale p r - birthDeathScale p i) /
          (birthDeathScale p r - birthDeathScale p l)) ≤
        markovChainLaw (Measure.dirac i) (birthDeathKernel p) E := by
      filter_upwards [eventually_gt_atTop i] with r hir
      rw [← birthDeathKernel_hitBeforeProb_left hp0 hp hli.le hir.le (by omega),
        ← Kernel.ennrealHitBeforeProb_eq_ofReal_hitBeforeProb, Kernel.ennrealHitBeforeProb_def]
      refine measure_mono fun ω hω htop ↦ ?_
      have hlt := mem_hitBeforeEvent_iff.mp hω; rw [htop] at hlt; exact not_top_lt hlt
    exact le_antisymm prob_le_one (le_of_tendsto_of_tendsto htend_enn tendsto_const_nhds hle_all)

/-- Direct `Kernel.reflectingBirthDeathKernel` form of
`birthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable`. -/
theorem reflectingBirthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable {p : ℕ → ℝ}
    (hp0 : p 0 = 1) (hp_icc : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (hsum : ¬ Summable (birthDeathScaleStep p))
    (l i : ℕ) :
    markovChainLaw (Measure.dirac i) (Kernel.reflectingBirthDeathKernel p hp0 hp_icc)
      {ω | Function.hittingAfter ω {l} 0 ≠ ⊤} = 1 := by
  rw [markovChainLaw_eq_of_kernel_eq
    (birthDeathKernel_eq_reflectingBirthDeathKernel hp0 hp_icc).symm]
  exact birthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable hp0 hp hsum l i

end Recurrence

/-! ### 6. Dynkin–Yushkevich finite-interval Poisson system -/

section PoissonSystem

/-- The **Dynkin–Yushkevich cumulative Poisson sum** `F(j)` for step parameters `p : ℕ → ℝ` and
source weights `A : ℕ → ℝ`. -/
noncomputable def birthDeathPoissonSum (p A : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, ∑ i ∈ Finset.range (k + 1),
    A i * ((∏ m ∈ Finset.Icc (i + 1) k, (1 - p m)) / (∏ m ∈ Finset.Icc i k, p m))

/-- Definitional expansion of `ProbabilityTheory.birthDeathPoissonSum`. -/
theorem birthDeathPoissonSum_def (p A : ℕ → ℝ) (j : ℕ) :
    birthDeathPoissonSum p A j =
      ∑ k ∈ Finset.range j, ∑ i ∈ Finset.range (k + 1),
        A i * ((∏ m ∈ Finset.Icc (i + 1) k, (1 - p m)) / (∏ m ∈ Finset.Icc i k, p m)) := (rfl)

/-- The cumulative Poisson sum vanishes at `0`. -/
@[simp, grind =]
theorem birthDeathPoissonSum_zero (p A : ℕ → ℝ) : birthDeathPoissonSum p A 0 = 0 := by
  simp [birthDeathPoissonSum_def]

/-- Successor expansion for `birthDeathPoissonSum`. -/
theorem birthDeathPoissonSum_succ (p A : ℕ → ℝ) (j : ℕ) :
    birthDeathPoissonSum p A (j + 1) =
      birthDeathPoissonSum p A j +
        ∑ i ∈ Finset.range (j + 1),
          A i * ((∏ m ∈ Finset.Icc (i + 1) j, (1 - p m)) / (∏ m ∈ Finset.Icc i j, p m)) := by
  rw [birthDeathPoissonSum_def, birthDeathPoissonSum_def, Finset.sum_range_succ]

private noncomputable def birthDeathPoissonTerm (p A : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    A i * ((∏ m ∈ Finset.Icc (i + 1) k, (1 - p m)) / (∏ m ∈ Finset.Icc i k, p m))

private lemma birthDeathPoissonTerm_zero {p : ℕ → ℝ} (hp0 : p 0 = 1) (A : ℕ → ℝ) :
    birthDeathPoissonTerm p A 0 = A 0 := by simp [birthDeathPoissonTerm, hp0]

private lemma birthDeathPoissonTerm_succ {p : ℕ → ℝ} (hp : ∀ i ≥ 1, p i ≠ 0) (A : ℕ → ℝ) (k : ℕ) :
    p (k + 1) * birthDeathPoissonTerm p A (k + 1) =
      A (k + 1) + (1 - p (k + 1)) * birthDeathPoissonTerm p A k := by
  have hp_ne : p (k + 1) ≠ 0 := hp (k + 1) (by omega)
  dsimp only [birthDeathPoissonTerm]; rw [Finset.sum_range_succ]
  have hlast :
      A (k + 1) *
        ((∏ m ∈ Finset.Icc (k + 1 + 1) (k + 1), (1 - p m)) /
          (∏ m ∈ Finset.Icc (k + 1) (k + 1), p m)) = A (k + 1) / p (k + 1) := by
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, Finset.Icc_self, Finset.prod_singleton]
    field_simp [hp_ne]
  have hprev :
      ∑ i ∈ Finset.range (k + 1),
        A i * ((∏ m ∈ Finset.Icc (i + 1) (k + 1), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (k + 1), p m)) =
      ((1 - p (k + 1)) / p (k + 1)) *
        ∑ i ∈ Finset.range (k + 1),
          A i * ((∏ m ∈ Finset.Icc (i + 1) k, (1 - p m)) / (∏ m ∈ Finset.Icc i k, p m)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.prod_Icc_succ_top (by omega : i + 1 ≤ k + 1),
      Finset.prod_Icc_succ_top (by omega : i ≤ k + 1)]; ring
  rw [hlast, hprev, mul_add]; field_simp [hp_ne]; ring

/-- **Existence of finite-interval Dirichlet–Poisson solution.** When `p 0 = 1` and
`0 < p i < 1` for all `i ≥ 1`, the difference
`y j = birthDeathPoissonSum p A n - birthDeathPoissonSum p A j` solves the reflecting Poisson
system on `{0, …, n}`:
`y 0 = A 0 + y 1`, `y i = A i + p i * y (i + 1) + (1 - p i) * y (i - 1)` for `1 ≤ i < n`, and
`y n = 0`. -/
theorem birthDeathPoissonSum_sub_satisfies_system {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (A : ℕ → ℝ) (n : ℕ) :
    let y : ℕ → ℝ := fun j ↦ birthDeathPoissonSum p A n - birthDeathPoissonSum p A j
    y 0 = A 0 + y 1 ∧
      (∀ i, 1 ≤ i → i < n → y i = A i + p i * y (i + 1) + (1 - p i) * y (i - 1)) ∧
      y n = 0 := by
  intro y; refine ⟨?_, ?_, sub_self _⟩
  · dsimp only [y]
    rw [birthDeathPoissonSum_zero, birthDeathPoissonSum_succ, birthDeathPoissonSum_zero]
    have ht0 := birthDeathPoissonTerm_zero hp0 A
    dsimp only [birthDeathPoissonTerm] at ht0; linarith
  · intro i hi1 _hin
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hrec := birthDeathPoissonTerm_succ (fun k hk ↦ (hp k hk).1.ne') A m
    have hd1 : y (m + 1) - y (m + 2) = birthDeathPoissonTerm p A (m + 1) := by
      dsimp only [y, birthDeathPoissonTerm]; rw [birthDeathPoissonSum_succ p A (m + 1)]; ring
    have hd0 : y m - y (m + 1) = birthDeathPoissonTerm p A m := by
      dsimp only [y, birthDeathPoissonTerm]; rw [birthDeathPoissonSum_succ p A m]; ring
    rw [← hd1, ← hd0] at hrec; linarith

/-- **Uniqueness of finite-interval Dirichlet–Poisson solutions.** Any function `y : ℕ → ℝ`
solving `y 0 = A 0 + y 1`, `y i = A i + p i * y (i + 1) + (1 - p i) * y (i - 1)` for `1 ≤ i < n`,
and `y n = 0` coincides with `birthDeathPoissonSum p A n - birthDeathPoissonSum p A j` on
`0 ≤ j ≤ n`. -/
theorem eq_birthDeathPoissonSum_sub {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) (A : ℕ → ℝ) (n : ℕ) {y : ℕ → ℝ}
    (hy0 : y 0 = A 0 + y 1)
    (hy : ∀ i, 1 ≤ i → i < n → y i = A i + p i * y (i + 1) + (1 - p i) * y (i - 1))
    (hyn : y n = 0) {j : ℕ} (hjn : j ≤ n) :
    y j = birthDeathPoissonSum p A n - birthDeathPoissonSum p A j := by
  obtain ⟨hs0, hs, _⟩ := birthDeathPoissonSum_sub_satisfies_system hp0 hp A n
  let yStar : ℕ → ℝ := fun k ↦ birthDeathPoissonSum p A n - birthDeathPoissonSum p A k
  let d : ℕ → ℝ := fun k ↦ y k - yStar k
  have hd0 : d 0 = d 1 := by dsimp only [d, yStar]; linarith
  have hd_step : ∀ k, 1 ≤ k → k < n → d k = p k * d (k + 1) + (1 - p k) * d (k - 1) := by
    intro k hk1 hkn; have h1 := hy k hk1 hkn; have h2 := hs k hk1 hkn
    dsimp only [d, yStar] at *; linarith
  have hd_const : ∀ k ≤ n, d k = d 0 := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkn; rcases eq_or_ne k 0 with rfl | hk0
      · rfl
      · rcases eq_or_ne k 1 with rfl | hk1
        · exact hd0.symm
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have ihm := ih m (by omega) (by omega); have ihm1 := ih (m - 1) (by omega) (by omega)
          have hstep := hd_step m (by omega) (by omega); rw [ihm, ihm1] at hstep
          exact mul_left_cancel₀ (hp m (by omega)).1.ne' (by linarith)
  have hdn : d n = 0 := by dsimp only [d, yStar]; linarith
  exact sub_eq_zero.mp ((hd_const j hjn).trans (by linarith [hd_const n le_rfl]))

/-- **Source monotonicity of the finite-interval Poisson solution.** When `p 0 = 1` and
`0 < p m < 1` for `m ≥ 1`, if `A₁ i ≤ A₂ i` for all `i < n`, then
`birthDeathPoissonSum p A₁ n - birthDeathPoissonSum p A₁ j` is at most
`birthDeathPoissonSum p A₂ n - birthDeathPoissonSum p A₂ j` for every `j ≤ n`. -/
theorem birthDeathPoissonSum_sub_mono {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {A₁ A₂ : ℕ → ℝ} (n : ℕ)
    (hA : ∀ i < n, A₁ i ≤ A₂ i) {j : ℕ} (hjn : j ≤ n) :
    birthDeathPoissonSum p A₁ n - birthDeathPoissonSum p A₁ j ≤
      birthDeathPoissonSum p A₂ n - birthDeathPoissonSum p A₂ j := by
  rw [birthDeathPoissonSum_def, birthDeathPoissonSum_def, birthDeathPoissonSum_def,
    birthDeathPoissonSum_def, ← Finset.sum_Ico_eq_sub _ hjn, ← Finset.sum_Ico_eq_sub _ hjn]
  refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i < n := by
    have := (Finset.mem_Ico.mp hk).2; have := Finset.mem_range.mp hi; omega
  have hw_nn : 0 ≤ (∏ m ∈ Finset.Icc (i + 1) k, (1 - p m)) / (∏ m ∈ Finset.Icc i k, p m) := by
    refine div_nonneg (Finset.prod_nonneg fun m _ ↦ ?_) (Finset.prod_nonneg fun m _ ↦ ?_)
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp [hp0]
      · exact sub_nonneg.mpr (hp m (by omega)).2.le
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp [hp0]
      · exact (hp m (by omega)).1.le
  exact mul_le_mul_of_nonneg_right (hA i hin) hw_nn

private lemma measurable_stoppedRangeSum (B : ℕ → ℝ) (n : ℕ) :
    Measurable fun ω : ℕ → ℕ ↦
      ∑ k ∈ Finset.range ((Function.hittingAfter ω {n} 0).untopD 0), B (ω k) := by
  have hτ_meas : Measurable (fun ω : ℕ → ℕ ↦
      (Function.hittingAfter ω {n} 0).untopD 0) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        MeasurableSet.of_discrete).measurable'
  exact (measurable_from_prod_countable_right
    (f := fun q : ℕ × (ℕ → ℕ) ↦ ∑ k ∈ Finset.range q.1, B (q.2 k)) fun m ↦
      Finset.measurable_sum (Finset.range m) fun k _ ↦
        (Measurable.of_discrete : Measurable B).comp (measurable_pi_apply k)).comp
    (hτ_meas.prodMk measurable_id)

private lemma birthDeathClampRight_ae_le {p : ℕ → ℝ} (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1)
    {n i : ℕ} (hin : i ≤ n) (k : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac i) (birthDeathClampRight p n), ω k ≤ n := by
  let κ := birthDeathClampRight p n
  induction k with
  | zero =>
    filter_upwards [κ.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
      (Set.mem_singleton i)] with ω hω0; rw [Set.mem_singleton_iff.mp hω0]; exact hin
  | succ k ih =>
    have hnull : markovChainLaw (Measure.dirac i) κ {ω | ω k ≤ n ∧ n < ω (k + 1)} = 0 := by
      rw [show {ω : ℕ → ℕ | ω k ≤ n ∧ n < ω (k + 1)} =
            (fun ω : ℕ → ℕ ↦ (ω k, ω (k + 1))) ⁻¹' {q : ℕ × ℕ | q.1 ≤ n ∧ n < q.2} from rfl,
        ← Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
          MeasurableSet.of_discrete, markovChainLaw_map_pair_succ,
        Measure.compProd_apply MeasurableSet.of_discrete,
        lintegral_eq_zero_iff Measurable.of_discrete]
      refine Filter.Eventually.of_forall fun y ↦ ?_; dsimp only [Pi.zero_apply]
      by_cases hyn : y ≤ n
      · rcases eq_or_lt_of_le hyn with hyn_eq | hyn_lt
        · rw [hyn_eq, birthDeathClampRight_of_ge p le_rfl,
            show Prod.mk n ⁻¹' {q : ℕ × ℕ | q.1 ≤ n ∧ n < q.2} = {z : ℕ | n < z} by ext z; simp,
            Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem (by simp)]
        · rw [birthDeathClampRight_of_lt p hyn_lt]
          refine measure_mono_null (t := (Set.Iic n)ᶜ)
            (fun z (hz : y ≤ n ∧ n < z) ↦ not_le.mpr hz.2) ?_
          rw [prob_compl_eq_one_sub measurableSet_Iic]
          cases y with
          | zero =>
            rw [birthDeathKernel_zero, Measure.dirac_apply' _ measurableSet_Iic,
              Set.indicator_of_mem (by simp; omega), Pi.one_apply, tsub_self]
          | succ m =>
            obtain ⟨hp0', hp1'⟩ := hp (m + 1) (by omega)
            rw [birthDeathKernel_succ_of_nonneg_of_le_one hp0'.le hp1'.le]
            simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
              Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
            rw [Set.indicator_of_mem (by simp; omega), Set.indicator_of_mem (by simp; omega),
              Pi.one_apply, Pi.one_apply, mul_one, mul_one,
              ← ENNReal.ofReal_add hp0'.le (sub_nonneg.mpr hp1'.le),
              add_sub_cancel, ENNReal.ofReal_one, tsub_self]
      · rw [show Prod.mk y ⁻¹' {q : ℕ × ℕ | q.1 ≤ n ∧ n < q.2} = ∅ by
              ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false]; exact fun h ↦ hyn h.1, measure_empty]
    filter_upwards [ih, compl_mem_ae_iff.mpr hnull] with ω hk hω
    by_contra hgt; exact hω ⟨hk, not_le.mp hgt⟩

private lemma lintegral_stoppedRangeSum_eq_clampRight {p : ℕ → ℝ}
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {A : ℕ → ℝ} (hA : 0 ≤ A) {n i : ℕ} (hin : i ≤ n) :
    ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range
          ((Function.hittingAfter ω {n} 0).untopD 0), A (ω k))
        ∂(markovChainLaw (Measure.dirac i) (birthDeathKernel p)) =
      ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range
            ((Function.hittingAfter ω {n} 0).untopD 0), A (ω k))
          ∂(markovChainLaw (Measure.dirac i) (birthDeathClampRight p n)) := by
  let κ := birthDeathClampRight p n
  let τ : (ℕ → ℕ) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {n} 0
  let Fenn : (ℕ → ℕ) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (∑ k ∈ Finset.range ((τ ω).untopD 0), A (ω k))
  have hFf_meas : Measurable Fenn := (measurable_stoppedRangeSum A n).ennreal_ofReal
  let Henn : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun m ω ↦ {w | τ w ≤ (m : WithTop ℕ)}.indicator Fenn ω
  have hH_meas : ∀ m : ℕ, Measurable (Henn m) := fun m ↦
    hFf_meas.indicator (measurableSet_hittingAfter_le {n} m)
  have hH_eq : ∀ (m x : ℕ), x ≤ n →
      ∫⁻ ω, Henn m ω ∂(markovChainLaw (Measure.dirac x) (birthDeathKernel p)) =
        ∫⁻ ω, Henn m ω ∂(markovChainLaw (Measure.dirac x) κ) := by
    intro m; induction m with
    | zero =>
      intro x hxn
      have hzero : ∀ (κ' : Kernel ℕ ℕ) [IsMarkovKernel κ'],
          ∫⁻ ω, Henn 0 ω ∂(markovChainLaw (Measure.dirac x) κ') = 0 := fun κ' _ ↦ by
        rw [lintegral_eq_zero_iff (hH_meas 0)]
        by_cases hxn_eq : x = n
        · subst hxn_eq
          filter_upwards [κ'.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
            (Set.mem_singleton x)] with ω hω0
          have h0 : τ ω = 0 := le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl hω0)
          dsimp only [Henn, Fenn]
          rw [Set.indicator_of_mem (show τ ω ≤ ((0 : ℕ) : WithTop ℕ) by simp [h0]), h0]; simp
        · filter_upwards [κ'.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
            (show x ∈ ({n} : Set ℕ)ᶜ by simp [hxn_eq])] with ω hω0
          exact Set.indicator_of_notMem
            (show ω ∉ {w : ℕ → ℕ | τ w ≤ (0 : WithTop ℕ)} from
              not_le_of_gt (hittingAfter_pos_of_notMem_zero hω0)) _
      rw [hzero (birthDeathKernel p), hzero κ]
    | succ m ih =>
      intro x hxn; rcases eq_or_lt_of_le hxn with rfl | hxn_lt
      · have hzero : ∀ (κ' : Kernel ℕ ℕ) [IsMarkovKernel κ'],
            ∫⁻ ω, Henn (m + 1) ω ∂(markovChainLaw (Measure.dirac x) κ') = 0 := fun κ' _ ↦ by
          rw [lintegral_eq_zero_iff (hH_meas (m + 1))]
          filter_upwards [κ'.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
            (Set.mem_singleton x)] with ω hω0
          have h0 : τ ω = 0 := le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl hω0)
          dsimp only [Henn, Fenn]
          rw [Set.indicator_of_mem (show τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ) by simp [h0]), h0]; simp
        rw [hzero (birthDeathKernel p), hzero κ]
      · have hstep : ∀ (κ' : Kernel ℕ ℕ) [IsMarkovKernel κ'],
            ∫⁻ ω, Henn (m + 1) ω ∂(markovChainLaw (Measure.dirac x) κ') =
              ∫⁻ y, (ENNReal.ofReal (A x) * markovChainLaw (Measure.dirac y) κ'
                {w | τ w ≤ (m : WithTop ℕ)} +
                ∫⁻ ω, Henn m ω ∂(markovChainLaw (Measure.dirac y) κ')) ∂(κ' x) := fun κ' _ ↦ by
          let G : (ℕ → ℕ) → ℝ≥0∞ := fun ω ↦
            {w | τ w ≤ (m : WithTop ℕ)}.indicator (fun _ ↦ ENNReal.ofReal (A x)) ω + Henn m ω
          have hGm : Measurable G :=
            (measurable_const.indicator (measurableSet_hittingAfter_le {n} m)).add (hH_meas m)
          have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ',
              Henn (m + 1) ω = G ((shift ℕ)^[1] ω) := by
            filter_upwards [κ'.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
              (Set.mem_singleton x)] with ω hω0
            have hω0' : ω 0 = x := by simpa using hω0
            have hstep_τ : τ ω = 1 + τ (shift ℕ ω) :=
              hittingAfter_zero_eq_one_add_shift (by simp [hω0']; omega)
            have hiff : τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ) ↔ τ (shift ℕ ω) ≤ (m : WithTop ℕ) := by
              rw [hstep_τ, withTop_one_add_le_succ_iff]
            dsimp only [Henn, G, Fenn]; rw [Function.iterate_one]
            by_cases hm_le : τ (shift ℕ ω) ≤ (m : WithTop ℕ)
            · have huntop : (τ ω).untopD 0 = 1 + (τ (shift ℕ ω)).untopD 0 := by
                cases hτs : τ (shift ℕ ω) with
                | top => rw [hτs] at hm_le; exact absurd hm_le (by simp)
                | coe k => rw [hstep_τ, hτs]; rfl
              rw [Set.indicator_of_mem (hiff.mpr hm_le), Set.indicator_of_mem hm_le,
                Set.indicator_of_mem hm_le, huntop, Nat.add_comm 1, Finset.sum_range_succ',
                hω0', add_comm, ENNReal.ofReal_add (hA x) (Finset.sum_nonneg fun k _ ↦ hA _)]; rfl
            · rw [Set.indicator_of_notMem (fun h ↦ hm_le (hiff.mp h)),
                Set.indicator_of_notMem hm_le, Set.indicator_of_notMem hm_le, add_zero]
          rw [lintegral_congr_ae hae, lintegral_markovChainLaw_dirac_shift_one κ' x hGm]
          refine lintegral_congr fun y ↦ ?_; dsimp only [G]
          rw [lintegral_add_left (measurable_const.indicator (measurableSet_hittingAfter_le {n} m)),
            lintegral_indicator_const (measurableSet_hittingAfter_le {n} m)]
        rw [hstep (birthDeathKernel p), hstep κ, birthDeathClampRight_of_lt p hxn_lt]
        cases x with
        | zero =>
          rw [lintegral_birthDeathKernel_zero, lintegral_birthDeathKernel_zero,
            birthDeathKernel_hittingAfter_le_eq_clampRight p (Set.mem_singleton n) m 1 (by omega),
            ih 1 (by omega)]
        | succ k =>
          rw [lintegral_birthDeathKernel_succ, lintegral_birthDeathKernel_succ,
            birthDeathKernel_hittingAfter_le_eq_clampRight p (Set.mem_singleton n) m (k + 2)
              (by omega),
            birthDeathKernel_hittingAfter_le_eq_clampRight p (Set.mem_singleton n) m k (by omega),
            ih (k + 2) (by omega), ih k (by omega)]
  have hH_iSup : ∀ (κ' : Kernel ℕ ℕ) [IsMarkovKernel κ'],
      markovChainLaw (Measure.dirac i) κ' {ω | τ ω ≠ ⊤} = 1 →
      (⨆ m : ℕ, ∫⁻ ω, Henn m ω ∂(markovChainLaw (Measure.dirac i) κ')) =
        ∫⁻ ω, Fenn ω ∂(markovChainLaw (Measure.dirac i) κ') := fun κ' _ hfin_law ↦ by
    rw [← lintegral_iSup' (fun m ↦ (hH_meas m).aemeasurable)
      (Filter.Eventually.of_forall fun ω a b hab ↦ by
        dsimp only [Henn]; by_cases ha : τ ω ≤ (a : WithTop ℕ)
        · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (ha.trans (WithTop.coe_le_coe.mpr hab))]
        · rw [Set.indicator_of_notMem ha]; exact bot_le)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_hittingAfter_ne_top_of_law_eq_one κ' {n} i hfin_law] with ω hne
    cases hτ : τ ω with
    | top => exact absurd hτ hne
    | coe k =>
      refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ ω) (le_iSup_of_le k ?_)
      dsimp only [Henn]; rw [Set.indicator_of_mem (by simp [hτ])]
  rw [← hH_iSup (birthDeathKernel p)
        (birthDeathKernel_hittingAfter_ne_top_of_mem hp (Set.mem_singleton n) hin),
    ← hH_iSup κ (birthDeathClampRight_hittingAfter_ne_top hp n i),
    iSup_congr fun m ↦ hH_eq m i hin]

/-- **Probabilistic representation of the finite-interval Poisson solution.** For `p 0 = 1`,
`0 < p m < 1` (`m ≥ 1`), `i ≤ n`, and `0 ≤ A`, the difference
`birthDeathPoissonSum p A n - birthDeathPoissonSum p A i` equals the expected cumulative reward
`∑_{k < τ_n} A(ω_k)` prior to the first entrance time `τ_n` into `{n}` under the reflecting
birth-and-death chain started at `i`. -/
theorem birthDeathPoissonSum_sub_eq_integral {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {A : ℕ → ℝ} (hA : 0 ≤ A) {n i : ℕ} (hin : i ≤ n) :
    birthDeathPoissonSum p A n - birthDeathPoissonSum p A i =
      ∫ ω, (∑ k ∈ Finset.range ((Function.hittingAfter ω {n} 0).untopD 0), A (ω k))
        ∂(markovChainLaw (Measure.dirac i) (birthDeathKernel p)) := by
  let κ := birthDeathClampRight p n
  let τ : (ℕ → ℕ) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {n} 0
  let Atrunc : ℕ → ℝ := fun m ↦ if m < n then A m else 0
  let M_A : ℝ := ∑ m ∈ Finset.range n, A m
  have hAt_nn : ∀ m : ℕ, 0 ≤ Atrunc m := fun m ↦ by
    dsimp only [Atrunc]; split_ifs
    · exact hA m
    · exact le_rfl
  have hAt_le : ∀ m : ℕ, Atrunc m ≤ M_A := fun m ↦ by
    dsimp only [Atrunc]; split_ifs with hm
    · exact Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_range.mpr hm)
    · exact Finset.sum_nonneg fun k _ ↦ hA k
  have hmean_lt_top : (⨆ x : ℕ, κ.meanSetHittingTime {n} x) < ⊤ :=
    κ.iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one MeasurableSet.of_discrete
      (by omega : 0 < n + 2) (birthDeathClampRight_maxHittingTail_lt_one hp n)
  have hτ_int : ∀ x : ℕ, Integrable (fun ω : ℕ → ℕ ↦ (Nat.cast ((τ ω).untopD 0) : ℝ))
      (markovChainLaw (Measure.dirac x) κ) := fun x ↦ by
    have hτm : Measurable (fun ω : ℕ → ℕ ↦ (τ ω).untopD 0) :=
      (measurable_of_countable _).comp
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
          MeasurableSet.of_discrete).measurable'
    refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hτm).aestronglyMeasurable, ?_⟩
    have hlint : ∫⁻ ω, ‖(Nat.cast ((τ ω).untopD 0) : ℝ)‖ₑ
        ∂(markovChainLaw (Measure.dirac x) κ) ≤ κ.meanSetHittingTime {n} x := by
      rw [Kernel.meanSetHittingTime_def]; refine lintegral_mono fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _)]
      cases hτ : Function.hittingAfter ω {n} 0 with
      | top => simp [τ, hτ]
      | coe k => dsimp only [τ]; rw [hτ, WithTop.untopD_coe, ENNReal.ofReal_natCast]; exact le_rfl
    exact hlint.trans_lt ((le_iSup (fun y ↦ κ.meanSetHittingTime {n} y) x).trans_lt hmean_lt_top)
  let Ftrunc : (ℕ → ℕ) → ℝ := fun ω ↦ ∑ k ∈ Finset.range ((τ ω).untopD 0), Atrunc (ω k)
  have hFt_meas : Measurable Ftrunc := measurable_stoppedRangeSum Atrunc n
  have hFt_int : ∀ x : ℕ, Integrable Ftrunc (markovChainLaw (Measure.dirac x) κ) := fun x ↦
    ((hτ_int x).const_mul M_A).mono' hFt_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hAt_nn (ω k))]
        calc ∑ k ∈ Finset.range ((τ ω).untopD 0), Atrunc (ω k)
            ≤ ∑ _ ∈ Finset.range ((τ ω).untopD 0), M_A := Finset.sum_le_sum fun k _ ↦ hAt_le (ω k)
          _ = M_A * (Nat.cast ((τ ω).untopD 0) : ℝ) := by simp [mul_comm])
  let v : ℕ → ℝ := fun x ↦ ∫ ω, Ftrunc ω ∂(markovChainLaw (Measure.dirac x) κ)
  have hv_n : v n = 0 := by
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac n) κ, Ftrunc ω = 0 := by
      filter_upwards [κ.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
        (Set.mem_singleton n)] with ω hω0
      have h0 : τ ω = 0 := le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl hω0)
      dsimp only [Ftrunc]; rw [h0]; simp
    dsimp only [v]; rw [integral_congr_ae hae, integral_zero]
  have hbind_add : ∀ (μ₁ μ₂ : Measure ℕ), (μ₁ + μ₂).bind κ.markovChainKernel =
      μ₁.bind κ.markovChainKernel + μ₂.bind κ.markovChainKernel := fun μ₁ μ₂ ↦
    Measure.ext fun s hs ↦ by
      simp [Measure.bind_apply hs κ.markovChainKernel.measurable.aemeasurable]
  have hbind_smul : ∀ (c : ℝ≥0∞) (μ : Measure ℕ), (c • μ).bind κ.markovChainKernel =
      c • (μ.bind κ.markovChainKernel) := fun c μ ↦
    Measure.ext fun s hs ↦ by
      simp [Measure.bind_apply hs κ.markovChainKernel.measurable.aemeasurable]
  have hshift_eval : ∀ x : ℕ, Integrable (fun ω : ℕ → ℕ ↦ Ftrunc ((shift ℕ)^[1] ω))
      (markovChainLaw (Measure.dirac x) κ) ∧
      ∫ ω, Ftrunc ((shift ℕ)^[1] ω) ∂(markovChainLaw (Measure.dirac x) κ) = ∫ y, v y ∂(κ x) :=
    fun x ↦ by
      have hmap : Measure.map ((shift ℕ)^[1]) (markovChainLaw (Measure.dirac x) κ) =
          (κ x).bind κ.markovChainKernel := by
        rw [Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
          Measure.markovChainLaw_eq_comp]
      suffices h : Integrable Ftrunc ((κ x).bind κ.markovChainKernel) ∧
          ∫ ω, Ftrunc ω ∂((κ x).bind κ.markovChainKernel) = ∫ y, v y ∂(κ x) by
        refine ⟨?_, ?_⟩
        · change Integrable (Ftrunc ∘ (shift ℕ)^[1]) (markovChainLaw (Measure.dirac x) κ)
          exact (hmap ▸ h.1).comp_measurable (measurable_shift_iterate 1)
        · rw [← integral_map (measurable_shift_iterate 1).aemeasurable
              hFt_meas.aestronglyMeasurable, hmap]
          exact h.2
      by_cases hxn' : x < n
      · rw [birthDeathClampRight_of_lt p hxn']
        cases x with
        | zero =>
          rw [birthDeathKernel_zero, Measure.dirac_bind κ.markovChainKernel.measurable,
            Kernel.markovChainKernel_apply, integral_dirac]; exact ⟨hFt_int 1, rfl⟩
        | succ m =>
          obtain ⟨hp0', hp1'⟩ := hp (m + 1) (by omega)
          rw [birthDeathKernel_succ_of_nonneg_of_le_one hp0'.le hp1'.le, hbind_add, hbind_smul,
            hbind_smul, Measure.dirac_bind κ.markovChainKernel.measurable,
            Measure.dirac_bind κ.markovChainKernel.measurable, Kernel.markovChainKernel_apply,
            Kernel.markovChainKernel_apply,
            integral_add_measure ((hFt_int (m + 2)).smul_measure ENNReal.ofReal_ne_top)
              ((hFt_int m).smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure,
            integral_add_measure
              ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
              ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
          exact ⟨((hFt_int (m + 2)).smul_measure ENNReal.ofReal_ne_top).add_measure
            ((hFt_int m).smul_measure ENNReal.ofReal_ne_top), rfl⟩
      · rw [birthDeathClampRight_of_ge p (not_lt.mp hxn'),
          Measure.dirac_bind κ.markovChainKernel.measurable, Kernel.markovChainKernel_apply,
          integral_dirac]; exact ⟨hFt_int n, rfl⟩
  have hv_step : ∀ x : ℕ, x ≠ n → v x = Atrunc x + ∫ y, v y ∂(κ x) := fun x hxn ↦ by
    have hae_fin : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, τ (shift ℕ ω) ≠ ⊤ := by
      have htop_meas : MeasurableSet {ω : ℕ → ℕ | τ ω = ⊤} :=
        (measurableSet_singleton (⊤ : WithTop ℕ)).preimage
          (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
            MeasurableSet.of_discrete).measurable'
      have hcompl : ({ω : ℕ → ℕ | τ ω = ⊤})ᶜ =
          {ω : ℕ → ℕ | Function.hittingAfter ω {n} 0 ≠ ⊤} := by ext ω; simp [τ]
      have hnull : markovChainLaw (Measure.dirac x) κ ((shift ℕ)^[1] ⁻¹' {ω | τ ω = ⊤}) = 0 := by
        rw [markovChainLaw_dirac_shift_one_apply κ x htop_meas,
          lintegral_eq_zero_iff Measurable.of_discrete]
        refine Filter.Eventually.of_forall fun y ↦ ?_; dsimp only [Pi.zero_apply]
        rw [← prob_compl_eq_one_iff htop_meas, hcompl]
        exact birthDeathClampRight_hittingAfter_ne_top hp n y
      rw [ae_iff]; convert hnull using 2; ext ω; simp
    have hae_eq : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
        Ftrunc ω = Atrunc x + Ftrunc ((shift ℕ)^[1] ω) := by
      filter_upwards [κ.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete
        (Set.mem_singleton x), hae_fin] with ω hω0 hfin
      have hω0' : ω 0 = x := Set.mem_singleton_iff.mp hω0
      have hstep_τ : τ ω = 1 + τ (shift ℕ ω) :=
        hittingAfter_zero_eq_one_add_shift (by simp [hω0', hxn])
      have huntop : (τ ω).untopD 0 = 1 + (τ (shift ℕ ω)).untopD 0 := by
        cases hτs : τ (shift ℕ ω) with
        | top => exact absurd hτs hfin
        | coe k => rw [hstep_τ, hτs]; rfl
      dsimp only [Ftrunc]
      rw [huntop, Nat.add_comm 1, Finset.sum_range_succ', hω0', Function.iterate_one, add_comm]; rfl
    dsimp only [v]
    rw [integral_congr_ae hae_eq, integral_add (integrable_const _) (hshift_eval x).1,
      integral_const, probReal_univ, one_smul, (hshift_eval x).2]
  have hvi_eq : v i = birthDeathPoissonSum p A n - birthDeathPoissonSum p A i := by
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain rfl : i = 0 := Nat.le_zero.mp hin; rw [hv_n, sub_self]
    · refine eq_birthDeathPoissonSum_sub hp0 hp A n ?_ ?_ hv_n hin
      · have h0 := hv_step 0 (by omega); have h0_lt : (0 : ℕ) < n := Nat.pos_of_ne_zero hn0
        have hAt0 : Atrunc 0 = A 0 := ite_eq_left_iff.mpr fun nh ↦ absurd h0_lt nh
        rw [birthDeathClampRight_of_lt p h0_lt, integral_birthDeathKernel_zero, hAt0] at h0
        exact h0
      · intro m hm1 hmn
        obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [Nat.succ_eq_add_one] at hk_eq; subst hk_eq
        obtain ⟨hp0', hp1'⟩ := hp (k + 1) hm1; have hm := hv_step (k + 1) (by omega)
        have hAtm : Atrunc (k + 1) = A (k + 1) := ite_eq_left_iff.mpr fun nh ↦ absurd hmn nh
        rw [birthDeathClampRight_of_lt p hmn,
          integral_birthDeathKernel_succ_of_nonneg_of_le_one hp0'.le hp1'.le, hAtm] at hm
        rw [Nat.add_sub_cancel]; linarith
  let Ffull : (ℕ → ℕ) → ℝ := fun ω ↦ ∑ k ∈ Finset.range ((τ ω).untopD 0), A (ω k)
  let Fenn : (ℕ → ℕ) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Ffull ω)
  have hae_Ffull : ∀ᵐ ω ∂markovChainLaw (Measure.dirac i) κ, Ffull ω = Ftrunc ω := by
    filter_upwards [ae_all_iff.mpr (birthDeathClampRight_ae_le hp hin),
      ae_hittingAfter_ne_top_of_law_eq_one κ {n} i
        (birthDeathClampRight_hittingAfter_ne_top hp n i)] with ω hle hfin
    dsimp only [Ffull, Ftrunc]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < (τ ω).untopD 0 := Finset.mem_range.mp hk
    have hkne : ω k ≠ n := fun hkn ↦ by
      have hle_k : τ ω ≤ (k : WithTop ℕ) :=
        Function.hittingAfter_le_of_mem (Nat.zero_le k) (by simpa using hkn)
      cases hτ : τ ω with
      | top => exact hfin hτ
      | coe t =>
        rw [hτ] at hk_lt hle_k; have htk : t ≤ k := WithTop.coe_le_coe.mp hle_k
        simp only [WithTop.untopD_coe] at hk_lt; omega
    have hlt_n : ω k < n := lt_of_le_of_ne (hle k) hkne
    dsimp only [Atrunc]; exact (ite_eq_left_iff.mpr fun nh ↦ absurd hlt_n nh).symm
  have hlint_v : ∫⁻ ω, Fenn ω ∂(markovChainLaw (Measure.dirac i) κ) = ENNReal.ofReal (v i) := by
    dsimp only [Fenn]; rw [lintegral_congr_ae (hae_Ffull.mono fun ω hω ↦ by rw [hω])]
    exact (ofReal_integral_eq_lintegral_ofReal (hFt_int i)
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ hAt_nn (ω k))).symm
  have hlint_eq := lintegral_stoppedRangeSum_eq_clampRight hp hA hin
  have hFf_int : Integrable Ffull (markovChainLaw (Measure.dirac i) (birthDeathKernel p)) := by
    refine ⟨(measurable_stoppedRangeSum A n).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖Ffull ω‖ₑ ∂(markovChainLaw (Measure.dirac i) (birthDeathKernel p)) < ⊤
    rw [show (fun ω ↦ ‖Ffull ω‖ₑ) = Fenn by
          ext ω; dsimp only [Fenn, Ffull]
          rw [Real.eNorm_eq_ofReal (Finset.sum_nonneg fun k _ ↦ hA (ω k))],
      hlint_eq, hlint_v]
    exact ENNReal.ofReal_lt_top
  have h_ofReal_eq :
      ENNReal.ofReal (v i) =
        ENNReal.ofReal (∫ ω, Ffull ω ∂(markovChainLaw (Measure.dirac i) (birthDeathKernel p))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFf_int
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ hA (ω k)),
      hlint_eq, hlint_v]
  rw [← hvi_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ hAt_nn (ω k))
    (integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ hA (ω k))).mp h_ofReal_eq

/-- Direct `Kernel.reflectingBirthDeathKernel` form of `birthDeathPoissonSum_sub_eq_integral`. -/
theorem birthDeathPoissonSum_sub_eq_integral_reflectingBirthDeathKernel {p : ℕ → ℝ}
    (hp0 : p 0 = 1) (hp_icc : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i ≥ 1, 0 < p i ∧ p i < 1) {A : ℕ → ℝ} (hA : 0 ≤ A) {n i : ℕ} (hin : i ≤ n) :
    birthDeathPoissonSum p A n - birthDeathPoissonSum p A i =
      ∫ ω, (∑ k ∈ Finset.range ((Function.hittingAfter ω {n} 0).untopD 0), A (ω k))
        ∂(markovChainLaw (Measure.dirac i)
          (Kernel.reflectingBirthDeathKernel p hp0 hp_icc)) := by
  rw [markovChainLaw_eq_of_kernel_eq
    (birthDeathKernel_eq_reflectingBirthDeathKernel hp0 hp_icc).symm]
  exact birthDeathPoissonSum_sub_eq_integral hp0 hp hA hin

end PoissonSystem

end ProbabilityTheory

end
