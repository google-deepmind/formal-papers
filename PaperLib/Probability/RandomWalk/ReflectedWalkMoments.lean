module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.PartialSups
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Moments of Discrete-Time Reflected Random Walks

We define the one-dimensional reflected random walk $W_0 = 0$, $W_{t+1} = \max(0, W_t + X_t)$
driven by a real-valued increment sequence $(X_k)_{k \in \mathbb{N}}$, prove Skorokhod's
reflection representation $W_t = \max_{0 \le m \le t} (S_t - S_m)$ and its centered maximal
deviation bound, and establish quantitative $L^2$ and $(1 + \gamma)$-moment bounds
($0 < \gamma \le 1$) for both deterministic and independent random horizons.

## Main declarations

- `ProbabilityTheory.reflectedWalk`: discrete-time reflected random walk starting at `0`.
- `ProbabilityTheory.reflectedWalk_eq_sup_sub`: Skorokhod reflection identity
  $W_t = \max_{0 \le m \le t} (\sum_{k < t} X_k - \sum_{k < m} X_k)$.
- `ProbabilityTheory.reflectedWalk_le_drift_add_two_mul_partialSups`: pathwise bound by positive
  drift plus twice the running maximum of centered partial sums.
- `ProbabilityTheory.integral_reflectedWalk_sq_le`: $L^2$ moment bound for i.i.d.
  square-integrable increments over deterministic horizons $t \ge 1$.
- `ProbabilityTheory.integral_reflectedWalk_rpow_le`: $(1 + \gamma)$-moment bound
  ($0 < \gamma \le 1$) via concavity of $u \mapsto u^{(1 + \gamma)/2}$ on $[0, \infty)$.
- `ProbabilityTheory.integral_reflectedWalk_random_rpow_le`: $(1 + \gamma)$-moment bound at an
  independent positive integer-valued random horizon $\Delta \ge 1$.
- `ProbabilityTheory.rademacherWalk_reflectedWalk_witness`: concrete non-degenerate witness on the
  infinite Rademacher product space.

## References

* Rami Atar, Isaac Keslassy, Gal Mendelson, Ariel Orda, Shay Vargaftik, *On the Persistent-Idle
  Load Distribution Policy Under Batch Arrivals and Random Service Capacity*, arXiv:2103.12140
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Finset

namespace ProbabilityTheory

section Pathwise

variable {Ω : Type*}

/-- The discrete-time reflected random walk starting at `0` with increments `X : ℕ → Ω → ℝ`,
defined recursively by `W 0 ω = 0` and `W (t + 1) ω = max 0 (W t ω + X t ω)`. -/
def reflectedWalk (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  Nat.rec (fun _ ↦ 0) (fun t prev ω ↦ max 0 (prev ω + X t ω))

/-- At time `0`, `reflectedWalk X 0 ω` equals `0`. -/
@[simp, grind =]
theorem reflectedWalk_zero (X : ℕ → Ω → ℝ) (ω : Ω) : reflectedWalk X 0 ω = 0 := by
  unfold reflectedWalk; rfl

/-- One-step recursion for `reflectedWalk`. -/
@[simp, grind =]
theorem reflectedWalk_succ (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    reflectedWalk X (t + 1) ω = max 0 (reflectedWalk X t ω + X t ω) := by
  unfold reflectedWalk; rfl

/-- Nonnegativity of the reflected random walk at every time `t`. -/
@[simp]
theorem reflectedWalk_nonneg (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ reflectedWalk X t ω := by
  cases t with | zero => exact le_rfl | succ t => exact le_max_left 0 _

/-- Measurability of `reflectedWalk X t` when each increment `X k` is measurable. -/
@[simp]
theorem measurable_reflectedWalk [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (t : ℕ) : Measurable (reflectedWalk X t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact measurable_const.max (ih.add (hX t))

/-- Skorokhod's reflection identity: the reflected random walk at time `t` equals the maximum over
`0 ≤ m ≤ t` of the increment sum `∑ k ∈ range t, X k ω - ∑ k ∈ range m, X k ω`. -/
theorem reflectedWalk_eq_sup_sub (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    reflectedWalk X t ω =
      Finset.sup' (Finset.range (t + 1)) Finset.nonempty_range_add_one
        (fun m ↦ (∑ k ∈ Finset.range t, X k ω) - (∑ k ∈ Finset.range m, X k ω)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [reflectedWalk_succ, ih]
    conv_rhs => { arg 1; rw [Finset.range_add_one] }
    rw [Finset.sup'_insert (H := Finset.nonempty_range_add_one)]
    have hshift :
        Finset.sup' (Finset.range (t + 1)) Finset.nonempty_range_add_one
            (fun m ↦ (∑ k ∈ Finset.range t, X k ω) - (∑ k ∈ Finset.range m, X k ω)) +
          X t ω =
          Finset.sup' (Finset.range (t + 1)) Finset.nonempty_range_add_one
            (fun m ↦ (∑ k ∈ Finset.range (t + 1), X k ω) -
              (∑ k ∈ Finset.range m, X k ω)) := by
      rw [Finset.sup'_add]; congr 1; ext m; rw [Finset.sum_range_succ]; ring
    rw [hshift, sub_self]

/-- Pathwise upper bound on `reflectedWalk X t ω` in terms of the positive drift part `max 0 β`
and twice the running maximum of the centered partial sums `∑ i < k, (X i ω - β)`. -/
theorem reflectedWalk_le_drift_add_two_mul_partialSups (X : ℕ → Ω → ℝ) (β : ℝ) (t : ℕ) (ω : Ω) :
    reflectedWalk X t ω ≤
      (t : ℝ) * max 0 β +
        2 * partialSups (fun k ω ↦ |∑ i ∈ Finset.range k, (X i ω - β)|) t ω := by
  rw [reflectedWalk_eq_sup_sub, Pi.partialSups_apply]
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  have hmt : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  set M : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, (X i ω - β)
  have hS : ∀ k : ℕ, ∑ i ∈ Finset.range k, X i ω = M k + (k : ℝ) * β := fun k ↦ by
    simp only [M, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hdiff : (∑ k ∈ Finset.range t, X k ω) - (∑ k ∈ Finset.range m, X k ω) =
      ((t : ℝ) - (m : ℝ)) * β + (M t - M m) := by rw [hS t, hS m]; ring
  have hdrift : ((t : ℝ) - (m : ℝ)) * β ≤ (t : ℝ) * max 0 β :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 β) (sub_nonneg.mpr (Nat.cast_le.mpr hmt))).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg m)) (le_max_left 0 β))
  have hMt : |M t| ≤ (partialSups fun k ↦ |M k|) t := le_partialSups (fun k ↦ |M k|) t
  have hMm : |M m| ≤ (partialSups fun k ↦ |M k|) t :=
    (le_partialSups (fun k ↦ |M k|) m).trans ((partialSups fun k ↦ |M k|).monotone hmt)
  have hmart : M t - M m ≤ 2 * (partialSups fun k ↦ |M k|) t := by
    linarith [le_abs_self (M t), neg_le_abs (M m)]
  linarith

end Pathwise

section Moments

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_sum_range {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ k, Integrable (f k) P) (n : ℕ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range n, f i ω) P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun ω ↦ ∑ i ∈ Finset.range (n + 1), f i ω) =
        fun ω ↦ (∑ i ∈ Finset.range n, f i ω) + f n ω := by
      ext ω; exact Finset.sum_range_succ (fun i ↦ f i ω) n
    rw [heq]; exact ih.add (hf n)

private lemma memLp_sum_range {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ k, MemLp (f k) 2 P) (n : ℕ) :
    MemLp (fun ω ↦ ∑ i ∈ Finset.range n, f i ω) 2 P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun ω ↦ ∑ i ∈ Finset.range (n + 1), f i ω) =
        fun ω ↦ (∑ i ∈ Finset.range n, f i ω) + f n ω := by
      ext ω; exact Finset.sum_range_succ (fun i ↦ f i ω) n
    rw [heq]; exact ih.add (hf n)

private def shiftedNaturalFiltration (Y : ℕ → Ω → ℝ) (hY : ∀ k, StronglyMeasurable (Y k)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq | 0 => ⊥ | n + 1 => Filtration.natural Y hY n
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i => cases j with
      | zero => omega
      | succ j => exact (Filtration.natural Y hY).mono (Nat.succ_le_succ_iff.mp hij)
  le' i := by cases i with | zero => exact bot_le | succ i => exact (Filtration.natural Y hY).le i

private lemma partialSum_martingale {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : iIndepFun Y P) (hY_int : ∀ k, Integrable (Y k) P)
    (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0) :
    Martingale (fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω)
      (shiftedNaturalFiltration Y (fun k ↦ (hY_meas k).stronglyMeasurable)) P := by
  let hY_sm := fun k ↦ (hY_meas k).stronglyMeasurable
  let 𝒢 := shiftedNaturalFiltration Y hY_sm
  refine martingale_of_setIntegral_eq_succ ?_ (integrable_sum_range hY_int) ?_
  · intro k; cases k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
    | succ k =>
      refine Finset.stronglyMeasurable_fun_sum (Finset.range (k + 1)) fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (comap_measurable (Y i)).stronglyMeasurable.mono
        (le_iSup₂ (f := fun j (_ : j ≤ k) ↦ MeasurableSpace.comap (Y j) inferInstance) i hik)
  · intro k s hs
    have hsum : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), Y i ω) =
        fun ω ↦ (∑ i ∈ Finset.range k, Y i ω) + Y k ω := by
      ext ω; exact Finset.sum_range_succ (fun i ↦ Y i ω) k
    rw [hsum, integral_add (integrable_sum_range hY_int k).integrableOn (hY_int k).integrableOn]
    suffices hzero : ∫ ω in s, Y k ω ∂P = 0 by linarith
    cases k with
    | zero =>
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp [hY_mean 0]
    | succ m =>
      have hindep : Indep (𝒢 (m + 1)) (MeasurableSpace.comap (Y (m + 1)) inferInstance) P :=
        (hY_indep.indep_comap_natural_of_lt hY_sm (Nat.lt_succ_self m)).symm
      have hset := hindep.setIntegral_eq_mul (𝒢.le (m + 1)) (hY_meas (m + 1)).aemeasurable hs
        aestronglyMeasurable_id
      simp only [id_eq] at hset
      rw [hset, hY_mean (m + 1), mul_zero]

private lemma integral_sum_mul_eq_zero {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY_memLp : ∀ k, MemLp (Y k) 2 P)
    {Z : Ω → ℝ} (hZ_memLp : MemLp Z 2 P)
    (n : ℕ) (horth : ∀ i < n, ∫ ω, Y i ω * Z ω ∂P = 0) :
    ∫ ω, (∑ i ∈ Finset.range n, Y i ω) * Z ω ∂P = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (fun ω ↦ (∑ i ∈ Finset.range (n + 1), Y i ω) * Z ω) =
        fun ω ↦ (∑ i ∈ Finset.range n, Y i ω) * Z ω + Y n ω * Z ω := by
      ext ω; rw [Finset.sum_range_succ]; ring
    rw [hsplit, integral_add (f := fun ω ↦ (∑ i ∈ Finset.range n, Y i ω) * Z ω)
        (g := fun ω ↦ Y n ω * Z ω) ((memLp_sum_range hY_memLp n).integrable_mul hZ_memLp)
        ((hY_memLp n).integrable_mul hZ_memLp),
      ih (fun i hi ↦ horth i (Nat.lt_succ_of_lt hi)), horth n (Nat.lt_succ_self n), add_zero]

private lemma integral_partialSum_sq {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : iIndepFun Y P) (hY_memLp : ∀ k, MemLp (Y k) 2 P)
    (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0)
    {σsq : ℝ} (hY_var : ∀ k, ∫ ω, (Y k ω) ^ 2 ∂P = σsq) (t : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range t, Y i ω) ^ 2 ∂P = (t : ℝ) * σsq := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hMt_memLp := memLp_sum_range hY_memLp t
    have hcross_int : Integrable (fun ω ↦ 2 * ((∑ i ∈ Finset.range t, Y i ω) * Y t ω)) P :=
      (hMt_memLp.integrable_mul (hY_memLp t)).const_mul 2
    have hexp : (fun ω ↦ (∑ i ∈ Finset.range (t + 1), Y i ω) ^ 2) =
        fun ω ↦ (∑ i ∈ Finset.range t, Y i ω) ^ 2 +
          (2 * ((∑ i ∈ Finset.range t, Y i ω) * Y t ω) + (Y t ω) ^ 2) := by
      ext ω; rw [Finset.sum_range_succ]; ring
    rw [hexp, integral_add (f := fun ω ↦ (∑ i ∈ Finset.range t, Y i ω) ^ 2)
        (g := fun ω ↦ 2 * ((∑ i ∈ Finset.range t, Y i ω) * Y t ω) + (Y t ω) ^ 2)
        hMt_memLp.integrable_sq (hcross_int.add (hY_memLp t).integrable_sq),
      integral_add (f := fun ω ↦ 2 * ((∑ i ∈ Finset.range t, Y i ω) * Y t ω))
        (g := fun ω ↦ (Y t ω) ^ 2) hcross_int (hY_memLp t).integrable_sq,
      integral_const_mul]
    have hcross_zero : ∫ ω, (∑ i ∈ Finset.range t, Y i ω) * Y t ω ∂P = 0 := by
      refine integral_sum_mul_eq_zero hY_memLp (hY_memLp t) t fun i hi ↦ ?_
      have hmul := (hY_indep.indepFun (Nat.ne_of_lt hi)).integral_mul_eq_mul_integral
        (hY_meas i).aemeasurable.aestronglyMeasurable
        (hY_meas t).aemeasurable.aestronglyMeasurable
      change ∫ ω, Y i ω * Y t ω ∂P = (∫ ω, Y i ω ∂P) * (∫ ω, Y t ω ∂P) at hmul
      rw [hmul, hY_mean i, zero_mul]
    rw [ih, hcross_zero, hY_var t, Nat.cast_add, Nat.cast_one]; ring

private lemma centered_props {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_memLp : MemLp (X 0) 2 P) :
    let β := ∫ ω, X 0 ω ∂P
    let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - β
    (∀ k, Measurable (Y k)) ∧ iIndepFun Y P ∧ (∀ k, MemLp (Y k) 2 P) ∧
      (∀ k, Integrable (Y k) P) ∧ (∀ k, ∫ ω, Y k ω ∂P = 0) ∧
      (∀ k, ∫ ω, (Y k ω) ^ 2 ∂P = ∫ ω, (Y 0 ω) ^ 2 ∂P) := by
  intro β Y
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ (hX_ident k).comp (measurable_id.sub measurable_const)
  have hY_memLp : ∀ k, MemLp (Y k) 2 P := fun k ↦
    ((hX_ident k).memLp_iff.mpr hX_memLp).sub (memLp_const β)
  have hY0_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    change ∫ ω, (X 0 ω - β) ∂P = 0
    rw [integral_sub (hX_memLp.integrable one_le_two) (integrable_const β), integral_const]
    simp [β]
  exact ⟨fun k ↦ (hX_meas k).sub measurable_const,
    hX_indep.comp (fun _ x ↦ x - β) (fun _ ↦ measurable_id.sub measurable_const),
    hY_memLp, fun k ↦ (hY_memLp k).integrable one_le_two,
    fun k ↦ by rw [(hY_ident k).integral_eq, hY0_mean],
    fun k ↦ ((hY_ident k).comp (measurable_id.pow_const 2)).integral_eq⟩

private lemma partialSups_abs_eq_sup' (f : ℕ → ℝ) (t : ℕ) :
    (partialSups fun k ↦ |f k|) t =
      (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |f k|) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsucc : (partialSups fun k ↦ |f k|) (t + 1) =
        max ((partialSups fun k ↦ |f k|) t) |f (t + 1)| := partialSups_succ (fun k ↦ |f k|) t
    rw [hsucc, ih]
    conv_rhs => { arg 1; rw [Finset.range_add_one] }
    rw [Finset.sup'_insert (H := Finset.nonempty_range_add_one), max_comm]

private lemma partialSups_abs_memLp {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_memLp : ∀ k, MemLp (Y k) 2 P) (t : ℕ) :
    MemLp (partialSups (fun k ω ↦ |∑ i ∈ Finset.range k, Y i ω|) t) 2 P := by
  let M : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω
  have hM_meas : ∀ k, Measurable (M k) := fun k ↦ Finset.measurable_fun_sum _ fun i _ ↦ hY_meas i
  have hZ_meas : Measurable (partialSups (fun k ω ↦ |M k ω|) t) := by
    induction t with
    | zero => simpa using (hM_meas 0).norm
    | succ t ih =>
      have heq : partialSups (fun k ω ↦ |M k ω|) (t + 1) =
          fun ω ↦ max (partialSups (fun k ω ↦ |M k ω|) t ω) |M (t + 1) ω| := by
        ext ω; rw [Pi.partialSups_apply, Pi.partialSups_apply]; exact partialSups_succ _ t
      rw [heq]; exact ih.max (hM_meas (t + 1)).norm
  have hdom : MemLp (fun ω ↦ ∑ k ∈ Finset.range (t + 1), ‖M k ω‖) 2 P :=
    memLp_sum_range (fun k ↦ (memLp_sum_range hY_memLp k).norm) (t + 1)
  refine hdom.mono' hZ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.partialSups_apply]
  have hnonneg : 0 ≤ (partialSups fun k ↦ |M k ω|) t :=
    (abs_nonneg _).trans ((le_partialSups (fun k ↦ |M k ω|) 0).trans
      ((partialSups fun k ↦ |M k ω|).monotone (Nat.zero_le t)))
  rw [Real.norm_of_nonneg hnonneg, partialSups_abs_eq_sup']
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  simpa [Real.norm_eq_abs] using Finset.single_le_sum (fun j _ ↦ norm_nonneg (M j ω)) hk

private lemma reflectedWalk_memLp {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_memLp : MemLp (X 0) 2 P) (t : ℕ) :
    MemLp (reflectedWalk X t) 2 P := by
  have hdom : MemLp (fun ω ↦ ∑ k ∈ Finset.range t, ‖X k ω‖) 2 P :=
    memLp_sum_range (fun k ↦ ((hX_ident k).memLp_iff.mpr hX_memLp).norm) t
  refine hdom.mono' (measurable_reflectedWalk hX_meas t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (reflectedWalk_nonneg X t ω), reflectedWalk_eq_sup_sub]
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  have hmt : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Finset.sum_Ico_eq_sub _ hmt]
  have hsub : Finset.Ico m t ⊆ Finset.range t :=
    fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  calc
    ∑ k ∈ Finset.Ico m t, X k ω ≤ ∑ k ∈ Finset.Ico m t, |X k ω| :=
      Finset.sum_le_sum fun k _ ↦ le_abs_self _
    _ ≤ ∑ k ∈ Finset.range t, |X k ω| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)
    _ = ∑ k ∈ Finset.range t, ‖X k ω‖ := by simp [Real.norm_eq_abs]

/-- Second-moment upper bound for the discrete-time reflected random walk driven by i.i.d.
square-integrable increments at any deterministic horizon `t ≥ 1`. -/
theorem integral_reflectedWalk_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_memLp : MemLp (X 0) 2 P) (t : ℕ) (ht : 1 ≤ t) :
    ∫ ω, (reflectedWalk X t ω) ^ 2 ∂P ≤
      (t : ℝ) ^ 2 * (max 0 (∫ ω, X 0 ω ∂P)) ^ 2 +
        (16 * (∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P) +
          8 * Real.sqrt (∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P) *
            max 0 (∫ ω, X 0 ω ∂P)) * (t : ℝ) ^ ((3 : ℝ) / 2) := by
  set β : ℝ := ∫ ω, X 0 ω ∂P
  set Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - β
  set σsq : ℝ := ∫ ω, (Y 0 ω) ^ 2 ∂P
  obtain ⟨hY_meas, hY_indep, hY_memLp, hY_int, hY_mean, hY_var⟩ :=
    centered_props hX_meas hX_indep hX_ident hX_memLp
  set M : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω
  set Z : Ω → ℝ := partialSups (fun k ω ↦ |M k ω|) t
  have hmart := partialSum_martingale hY_meas hY_indep hY_int hY_mean
  have hdoob := hmart.integral_sq_partialSups_norm_le t (memLp_sum_range hY_memLp t)
  have hZ_sq_le : ∫ ω, Z ω ^ 2 ∂P ≤ 4 * ((t : ℝ) * σsq) := by
    have h1 : (fun ω ↦ (partialSups (fun k ω ↦ ‖M k ω‖) t ω) ^ 2) = fun ω ↦ Z ω ^ 2 := by
      ext ω; simp [Z, Real.norm_eq_abs]
    have h2 : (fun ω ↦ ‖M t ω‖ ^ 2) = fun ω ↦ M t ω ^ 2 := by ext ω; simp [Real.norm_eq_abs]
    rw [← h1]
    calc
      ∫ ω, (partialSups (fun k ω ↦ ‖M k ω‖) t ω) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M t ω‖ ^ 2 ∂P := hdoob
      _ = 4 * ∫ ω, M t ω ^ 2 ∂P := by rw [h2]
      _ = 4 * ((t : ℝ) * σsq) := by
        rw [integral_partialSum_sq hY_meas hY_indep hY_memLp hY_mean hY_var t]
  have hZ_memLp : MemLp Z 2 P := partialSups_abs_memLp hY_meas hY_memLp t
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    dsimp only [Z]; rw [Pi.partialSups_apply]
    exact (abs_nonneg _).trans ((le_partialSups (fun k ↦ |M k ω|) 0).trans
      ((partialSups fun k ↦ |M k ω|).monotone (Nat.zero_le t)))
  have hσ_nn : 0 ≤ σsq := integral_nonneg fun ω ↦ sq_nonneg (Y 0 ω)
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hZ_mean : ∫ ω, Z ω ∂P ≤ 2 * Real.sqrt σsq * Real.sqrt (t : ℝ) := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hZ_memLp
      (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
    have hsq : (∫ ω, Z ω ∂P) ^ 2 ≤ (2 * Real.sqrt σsq * Real.sqrt (t : ℝ)) ^ 2 := by
      calc
        (∫ ω, Z ω ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by linarith
        _ ≤ 4 * ((t : ℝ) * σsq) := hZ_sq_le
        _ = 4 * Real.sqrt σsq ^ 2 * Real.sqrt (t : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hσ_nn, Real.sq_sqrt ht_nn]; ring
        _ = (2 * Real.sqrt σsq * Real.sqrt (t : ℝ)) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  set b : ℝ := (t : ℝ) * max 0 β
  have hb_nn : 0 ≤ b := mul_nonneg ht_nn (le_max_left 0 β)
  have hW_sq_int := (reflectedWalk_memLp hX_meas hX_ident hX_memLp t).integrable_sq
  have hZ_int := hZ_memLp.integrable one_le_two
  have hZ_sq_int := hZ_memLp.integrable_sq
  have hrhs_int : Integrable (fun ω ↦ b ^ 2 + (4 * b * Z ω + 4 * Z ω ^ 2)) P :=
    (integrable_const _).add ((hZ_int.const_mul (4 * b)).add (hZ_sq_int.const_mul 4))
  have hint_le : ∫ ω, (reflectedWalk X t ω) ^ 2 ∂P ≤
      b ^ 2 + (4 * b * ∫ ω, Z ω ∂P + 4 * ∫ ω, Z ω ^ 2 ∂P) := by
    calc
      ∫ ω, (reflectedWalk X t ω) ^ 2 ∂P ≤ ∫ ω, (b ^ 2 + (4 * b * Z ω + 4 * Z ω ^ 2)) ∂P := by
        refine integral_mono hW_sq_int hrhs_int fun ω ↦ ?_
        have hsq := pow_le_pow_left₀ (reflectedWalk_nonneg X t ω)
          (reflectedWalk_le_drift_add_two_mul_partialSups X β t ω) 2
        linarith [show (b + 2 * Z ω) ^ 2 = b ^ 2 + (4 * b * Z ω + 4 * Z ω ^ 2) by ring]
      _ = b ^ 2 + (4 * b * ∫ ω, Z ω ∂P + 4 * ∫ ω, Z ω ^ 2 ∂P) := by
        rw [integral_add (f := fun _ ↦ b ^ 2) (g := fun ω ↦ 4 * b * Z ω + 4 * Z ω ^ 2)
            (integrable_const (b ^ 2)) ((hZ_int.const_mul (4 * b)).add (hZ_sq_int.const_mul 4)),
          integral_add (f := fun ω ↦ 4 * b * Z ω) (g := fun ω ↦ 4 * Z ω ^ 2)
            (hZ_int.const_mul (4 * b)) (hZ_sq_int.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const]
        simp
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht1
  have ht_le_rpow : (t : ℝ) ≤ (t : ℝ) ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (t : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have ht_sqrt_eq : (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) ^ ((3 : ℝ) / 2) := by
    calc
      (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (t : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add ht_pos]; norm_num
  have hmax_nn : 0 ≤ max 0 β := le_max_left 0 β
  calc
    ∫ ω, (reflectedWalk X t ω) ^ 2 ∂P ≤
        b ^ 2 + (4 * b * ∫ ω, Z ω ∂P + 4 * ∫ ω, Z ω ^ 2 ∂P) := hint_le
    _ ≤ b ^ 2 + (4 * b * (2 * Real.sqrt σsq * Real.sqrt (t : ℝ)) +
          4 * (4 * ((t : ℝ) * σsq))) := by
      have h1 := mul_le_mul_of_nonneg_left hZ_mean (show 0 ≤ 4 * b by positivity)
      have h2 := mul_le_mul_of_nonneg_left hZ_sq_le (show (0 : ℝ) ≤ 4 by norm_num)
      linarith
    _ = (t : ℝ) ^ 2 * (max 0 β) ^ 2 +
          8 * Real.sqrt σsq * max 0 β * ((t : ℝ) * Real.sqrt (t : ℝ)) +
            16 * σsq * (t : ℝ) := by simp only [b]; ring
    _ ≤ (t : ℝ) ^ 2 * (max 0 β) ^ 2 +
          8 * Real.sqrt σsq * max 0 β * (t : ℝ) ^ ((3 : ℝ) / 2) +
            16 * σsq * (t : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [ht_sqrt_eq]
      have h3 := mul_le_mul_of_nonneg_left ht_le_rpow (show 0 ≤ 16 * σsq by positivity)
      linarith
    _ = (t : ℝ) ^ 2 * (max 0 β) ^ 2 +
          (16 * σsq + 8 * Real.sqrt σsq * max 0 β) * (t : ℝ) ^ ((3 : ℝ) / 2) := by ring

private lemma rpow_integral_le_integral_rpow {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hfp_int : Integrable (fun ω ↦ f ω ^ p) P) :
    ∫ ω, f ω ^ p ∂P ≤ (∫ ω, f ω ∂P) ^ p := by
  have hjensen := (Real.concaveOn_rpow hp0 hp1).neg.map_integral_le
    (Real.continuous_rpow_const hp0).neg.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ω ↦ hf_nn ω) hf_int hfp_int.neg
  dsimp only [Pi.neg_apply] at hjensen
  have hneg : ∫ ω, -(f ω ^ p) ∂P = -(∫ ω, f ω ^ p ∂P) := integral_neg _
  linarith

private lemma reflectedWalk_rpow_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_memLp : MemLp (X 0) 2 P) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℕ) :
    Integrable (fun ω ↦ (reflectedWalk X t ω) ^ (1 + γ)) P := by
  have hdom : Integrable (fun ω ↦ (reflectedWalk X t ω) ^ 2 + 1) P :=
    (reflectedWalk_memLp hX_meas hX_ident hX_memLp t).integrable_sq.add (integrable_const 1)
  refine hdom.mono' ((measurable_reflectedWalk hX_meas t).pow_const _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hW_nn := reflectedWalk_nonneg X t ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hW_nn _)]
  by_cases h1 : reflectedWalk X t ω ≤ 1
  · have hle := Real.rpow_le_one hW_nn h1 (by linarith : 0 ≤ 1 + γ)
    linarith [sq_nonneg (reflectedWalk X t ω)]
  · push Not at h1
    have hle : (reflectedWalk X t ω) ^ (1 + γ) ≤ (reflectedWalk X t ω) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num; linarith)
    rw [Real.rpow_natCast] at hle; linarith

/-- `(1 + γ)`-moment upper bound (`0 < γ ≤ 1`) for the discrete-time reflected random walk driven by
i.i.d. square-integrable increments at any deterministic horizon `t ≥ 1`. -/
theorem integral_reflectedWalk_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_memLp : MemLp (X 0) 2 P) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : ℕ) (ht : 1 ≤ t) :
    ∫ ω, (reflectedWalk X t ω) ^ (1 + γ) ∂P ≤
      (max 0 (∫ ω, X 0 ω ∂P)) ^ (1 + γ) * (t : ℝ) ^ (1 + γ) +
        (16 * (∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P) +
          8 * Real.sqrt (∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P) *
            max 0 (∫ ω, X 0 ω ∂P)) ^ ((1 + γ) / 2) *
          (t : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) := by
  set p : ℝ := (1 + γ) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith
  have h2p : 2 * p = 1 + γ := by dsimp only [p]; ring
  have hW_sq_int := (reflectedWalk_memLp hX_meas hX_ident hX_memLp t).integrable_sq
  have hW_rpow_eq : (fun ω ↦ (reflectedWalk X t ω) ^ (1 + γ)) =
      fun ω ↦ ((reflectedWalk X t ω) ^ 2) ^ p := by
    ext ω; rw [← Real.rpow_natCast (reflectedWalk X t ω) 2,
      ← Real.rpow_mul (reflectedWalk_nonneg X t ω)]; norm_num [h2p]
  have hW_rpow_p_int : Integrable (fun ω ↦ ((reflectedWalk X t ω) ^ 2) ^ p) P := by
    rw [← hW_rpow_eq]; exact reflectedWalk_rpow_integrable hX_meas hX_ident hX_memLp hγ0 hγ1 t
  have hjensen : ∫ ω, (reflectedWalk X t ω) ^ (1 + γ) ∂P ≤
      (∫ ω, (reflectedWalk X t ω) ^ 2 ∂P) ^ p := by
    rw [hW_rpow_eq]
    exact rpow_integral_le_integral_rpow (fun ω ↦ sq_nonneg _) hW_sq_int hp0 hp1 hW_rpow_p_int
  set β : ℝ := ∫ ω, X 0 ω ∂P
  set σsq : ℝ := ∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P
  set C : ℝ := 16 * σsq + 8 * Real.sqrt σsq * max 0 β
  have hσ_nn : 0 ≤ σsq := integral_nonneg fun ω ↦ sq_nonneg _
  have hmax_nn : 0 ≤ max 0 β := le_max_left 0 β
  have hC_nn : 0 ≤ C := by positivity
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  calc
    ∫ ω, (reflectedWalk X t ω) ^ (1 + γ) ∂P ≤
        (∫ ω, (reflectedWalk X t ω) ^ 2 ∂P) ^ p := hjensen
    _ ≤ ((t : ℝ) ^ 2 * (max 0 β) ^ 2 + C * (t : ℝ) ^ ((3 : ℝ) / 2)) ^ p :=
      Real.rpow_le_rpow (integral_nonneg fun ω ↦ sq_nonneg _)
        (integral_reflectedWalk_sq_le hX_meas hX_indep hX_ident hX_memLp t ht) hp0
    _ ≤ ((t : ℝ) ^ 2 * (max 0 β) ^ 2) ^ p + (C * (t : ℝ) ^ ((3 : ℝ) / 2)) ^ p :=
      Real.rpow_add_le_add_rpow (by positivity)
        (mul_nonneg hC_nn (Real.rpow_nonneg ht_nn _)) hp0 hp1
    _ = ((t : ℝ) ^ 2) ^ p * ((max 0 β) ^ 2) ^ p + C ^ p * ((t : ℝ) ^ ((3 : ℝ) / 2)) ^ p := by
      rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
        Real.mul_rpow hC_nn (Real.rpow_nonneg ht_nn _)]
    _ = (max 0 β) ^ (1 + γ) * (t : ℝ) ^ (1 + γ) +
          C ^ ((1 + γ) / 2) * (t : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) := by
      have ht2p : ((t : ℝ) ^ 2) ^ p = (t : ℝ) ^ (1 + γ) := by
        rw [← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_mul ht_nn]; norm_num [h2p]
      have hmax2p : ((max 0 β) ^ 2) ^ p = (max 0 β) ^ (1 + γ) := by
        rw [← Real.rpow_natCast (max 0 β) 2, ← Real.rpow_mul hmax_nn]; norm_num [h2p]
      have ht32p : ((t : ℝ) ^ ((3 : ℝ) / 2)) ^ p = (t : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) := by
        rw [← Real.rpow_mul ht_nn]; dsimp only [p]; ring_nf
      rw [ht2p, hmax2p, ht32p]; ring

private lemma setIntegral_reflectedWalk_eq_probReal_mul {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    {Δ : Ω → ℕ} (hΔ_meas : Measurable Δ)
    (hΔ_indep : IndepFun Δ (fun ω k ↦ X k ω) P)
    (γ : ℝ) (t : ℕ) :
    ∫ ω in {ω | Δ ω = t}, (reflectedWalk X t ω) ^ (1 + γ) ∂P =
      P.real {ω | Δ ω = t} * ∫ ω, (reflectedWalk X t ω) ^ (1 + γ) ∂P := by
  let g : (ℕ → ℝ) → ℝ := fun x ↦ (reflectedWalk (fun k (y : ℕ → ℝ) ↦ y k) t x) ^ (1 + γ)
  have hg_meas : Measurable g :=
    (measurable_reflectedWalk (fun k ↦ measurable_pi_apply k) t).pow_const _
  have hcomp : (fun ω ↦ (reflectedWalk X t ω) ^ (1 + γ)) = fun ω ↦ g (fun k ↦ X k ω) := by
    ext ω
    have heq : ∀ s : ℕ, reflectedWalk X s ω =
        reflectedWalk (fun k (y : ℕ → ℝ) ↦ y k) s (fun k ↦ X k ω) := by
      intro s; induction s with | zero => rfl | succ s ih => simp [ih]
    simp [g, heq t]
  have hXseq_meas : Measurable (fun ω k ↦ X k ω) := measurable_pi_iff.mpr hX_meas
  have hmeas_comap : MeasurableSet[MeasurableSpace.comap Δ inferInstance] {ω | Δ ω = t} :=
    ⟨{t}, measurableSet_singleton t, rfl⟩
  have hind : Indep (MeasurableSpace.comap Δ inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ X k ω) inferInstance) P := hΔ_indep
  rw [hcomp, hind.setIntegral_eq_mul hΔ_meas.comap_le hXseq_meas.aemeasurable
    hmeas_comap hg_meas.aemeasurable.aestronglyMeasurable,
    ← integral_map hXseq_meas.aemeasurable hg_meas.aemeasurable.aestronglyMeasurable]

private lemma hasSum_probReal_mul_rpow {P : Measure Ω}
    {Δ : Ω → ℕ} (hΔ_meas : Measurable Δ) {q : ℝ}
    (hint : Integrable (fun ω ↦ (Δ ω : ℝ) ^ q) P) :
    HasSum (fun t : ℕ ↦ P.real {ω | Δ ω = t} * (t : ℝ) ^ q)
      (∫ ω, (Δ ω : ℝ) ^ q ∂P) := by
  let S : ℕ → Set Ω := fun t ↦ {ω | Δ ω = t}
  have hS_meas : ∀ t, MeasurableSet (S t) := fun t ↦ hΔ_meas (measurableSet_singleton t)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω (hi : Δ ω = i) (hj : Δ ω = j) ↦ hij (hi.symm.trans hj)
  have hS_union : (⋃ t : ℕ, S t) = Set.univ := by ext ω; simp [S]
  have hs := hasSum_integral_iUnion hS_meas hS_disj (by rw [hS_union]; exact hint.integrableOn)
  rw [hS_union, setIntegral_univ] at hs
  refine hs.congr_fun fun t ↦ ?_
  have heq : Set.EqOn (fun ω ↦ (Δ ω : ℝ) ^ q) (fun _ ↦ (t : ℝ) ^ q) (S t) :=
    fun ω (hω : Δ ω = t) ↦ by simp [hω]
  rw [setIntegral_congr_fun (hS_meas t) heq, setIntegral_const, smul_eq_mul]

/-- `(1 + γ)`-moment upper bound (`0 < γ ≤ 1`) for the discrete-time reflected random walk evaluated
at an independent positive integer-valued random horizon `Δ ≥ 1` with finite `(1 + γ)`-th moment. -/
theorem integral_reflectedWalk_random_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_memLp : MemLp (X 0) 2 P)
    {Δ : Ω → ℕ} (hΔ_meas : Measurable Δ) (hΔ_pos : ∀ ω, 1 ≤ Δ ω)
    (hΔ_indep : IndepFun Δ (fun ω k ↦ X k ω) P)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΔ_int : Integrable (fun ω ↦ (Δ ω : ℝ) ^ (1 + γ)) P) :
    ∫ ω, (reflectedWalk X (Δ ω) ω) ^ (1 + γ) ∂P ≤
      (max 0 (∫ ω, X 0 ω ∂P)) ^ (1 + γ) * ∫ ω, (Δ ω : ℝ) ^ (1 + γ) ∂P +
        (16 * (∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P) +
          8 * Real.sqrt (∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P) *
            max 0 (∫ ω, X 0 ω ∂P)) ^ ((1 + γ) / 2) *
          ∫ ω, (Δ ω : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂P := by
  let S : ℕ → Set Ω := fun t ↦ {ω | Δ ω = t}
  have hS_meas : ∀ t, MeasurableSet (S t) := fun t ↦ hΔ_meas (measurableSet_singleton t)
  have hΔ_int_low : Integrable (fun ω ↦ (Δ ω : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) P := by
    refine hΔ_int.mono' (((measurable_from_top.comp hΔ_meas).pow_const _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 : (1 : ℝ) ≤ (Δ ω : ℝ) := Nat.one_le_cast.mpr (hΔ_pos ω)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hsum_Δ1 := hasSum_probReal_mul_rpow hΔ_meas hΔ_int
  have hsum_Δ2 := hasSum_probReal_mul_rpow hΔ_meas hΔ_int_low
  set β : ℝ := ∫ ω, X 0 ω ∂P
  set σsq : ℝ := ∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P
  set A : ℝ := (max 0 β) ^ (1 + γ)
  set B : ℝ := (16 * σsq + 8 * Real.sqrt σsq * max 0 β) ^ ((1 + γ) / 2)
  have hσ_nn : 0 ≤ σsq := integral_nonneg fun ω ↦ sq_nonneg _
  have hmax_nn : 0 ≤ max 0 β := le_max_left 0 β
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hmax_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  let F : ℕ → Ω → ℝ := fun t ↦ (S t).indicator (fun ω ↦ (reflectedWalk X t ω) ^ (1 + γ))
  have hF_int : ∀ t : ℕ, Integrable (F t) P := fun t ↦
    (reflectedWalk_rpow_integrable hX_meas hX_ident hX_memLp hγ0 hγ1 t).indicator (hS_meas t)
  have hterm_le : ∀ t : ℕ,
      P.real (S t) * ∫ ω, (reflectedWalk X t ω) ^ (1 + γ) ∂P ≤
        A * (P.real (S t) * (t : ℝ) ^ (1 + γ)) +
          B * (P.real (S t) * (t : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) := by
    intro t; cases t with
    | zero =>
      have hS0 : S 0 = ∅ := by
        ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := hΔ_pos ω; omega
      simp [hS0]
    | succ t =>
      have hdet := integral_reflectedWalk_rpow_le hX_meas hX_indep hX_ident hX_memLp
        hγ0 hγ1 (t + 1) (Nat.succ_pos t)
      have hle := mul_le_mul_of_nonneg_left hdet (measureReal_nonneg (μ := P) (s := S (t + 1)))
      linarith
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖F t ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun ω ↦ norm_nonneg _)
      (fun t ↦ ?_) ((hsum_Δ1.summable.const_smul A).add (hsum_Δ2.summable.const_smul B))
    have hnorm : (fun ω ↦ ‖F t ω‖) = F t := by
      ext ω; exact Real.norm_of_nonneg (Set.indicator_nonneg
        (fun _ _ ↦ Real.rpow_nonneg (reflectedWalk_nonneg X t ω) _) ω)
    rw [hnorm, integral_indicator (hS_meas t),
      setIntegral_reflectedWalk_eq_probReal_mul hX_meas hΔ_meas hΔ_indep γ t]
    exact hterm_le t
  have hhasSum_W : HasSum (fun t : ℕ ↦ P.real (S t) * ∫ ω, (reflectedWalk X t ω) ^ (1 + γ) ∂P)
      (∫ ω, (reflectedWalk X (Δ ω) ω) ^ (1 + γ) ∂P) := by
    have hs := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have htsum : (fun ω ↦ ∑' t : ℕ, F t ω) = fun ω ↦ (reflectedWalk X (Δ ω) ω) ^ (1 + γ) := by
      ext ω; rw [tsum_eq_single (Δ ω) (fun t ht ↦ by simp [F, S, Ne.symm ht])]; simp [F, S]
    rw [htsum] at hs
    refine hs.congr_fun fun t ↦ ?_
    rw [integral_indicator (hS_meas t)]
    exact (setIntegral_reflectedWalk_eq_probReal_mul hX_meas hΔ_meas hΔ_indep γ t).symm
  have hhasSum_rhs : HasSum (fun t : ℕ ↦
      A * (P.real (S t) * (t : ℝ) ^ (1 + γ)) +
        B * (P.real (S t) * (t : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))))
      (A * ∫ ω, (Δ ω : ℝ) ^ (1 + γ) ∂P +
        B * ∫ ω, (Δ ω : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂P) :=
    (hsum_Δ1.mul_left A).add (hsum_Δ2.mul_left B)
  have htsum_le := Summable.tsum_le_tsum hterm_le hhasSum_W.summable hhasSum_rhs.summable
  rwa [hhasSum_W.tsum_eq, hhasSum_rhs.tsum_eq] at htsum_le

end Moments

section Witness

private def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

private def boolSign (b : Bool) : ℝ := if b = true then 1 else -1

private def boolStep (b : Bool) : ℕ := if b = true then 1 else 2

private lemma measurable_boolSign : Measurable boolSign := measurable_from_top

private def rademacherStep (k : ℕ) (ω : ℕ → Bool) : ℝ := boolSign (ω k)

/-- Non-degenerate witness on the infinite Rademacher product space `ℕ → Bool`: the space is
nontrivial, the shifted Rademacher walk `X k ω = ±1` is i.i.d. mean-zero with unit variance,
and both the deterministic `L²` bound and the randomized-horizon `(1 + γ)`-moment bound for the
non-constant independent horizon `Δ ω = if ω 0 then 1 else 2` hold explicitly. -/
theorem rademacherWalk_reflectedWalk_witness :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (X : ℕ → (ℕ → Bool) → ℝ) (Δ : (ℕ → Bool) → ℕ),
      Nontrivial (ℕ → Bool) ∧
        (∀ ω, 1 ≤ Δ ω) ∧
        ∫ ω, (reflectedWalk X 1 ω) ^ 2 ∂P ≤ 16 * (1 : ℝ) ^ ((3 : ℝ) / 2) ∧
        ∫ ω, (reflectedWalk X (Δ ω) ω) ^ ((3 : ℝ) / 2) ∂P ≤
          (16 : ℝ) ^ ((3 : ℝ) / 4) * ∫ ω, (Δ ω : ℝ) ^ ((3 : ℝ) / 8 * (3 : ℝ)) ∂P := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)
  let X : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ rademacherStep (k + 1) ω
  let Δ : (ℕ → Bool) → ℕ := fun ω ↦ boolStep (ω 0)
  have hstep_meas : ∀ k, Measurable (rademacherStep k) := fun k ↦
    measurable_boolSign.comp (measurable_pi_apply k)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hstep_meas (k + 1)
  have hX_indep : iIndepFun X P :=
    (iIndepFun_infinitePi (fun _ ↦ measurable_boolSign)).precomp
      (fun _ _ h ↦ Nat.succ_injective h)
  have hstep_map : ∀ k, P.map (rademacherStep k) = fairCoinMeasure.map boolSign := fun k ↦ by
    change (Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)).map
      (boolSign ∘ fun ω ↦ ω k) = _
    rw [← Measure.map_map measurable_boolSign (measurable_pi_apply k),
      Measure.infinitePi_map_eval]
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, by simp [X, hstep_map]⟩
  have hX_memLp : MemLp (X 0) 2 P :=
    MemLp.of_bound (hX_meas 0).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      simp only [X, rademacherStep, boolSign]; split_ifs <;> norm_num)
  have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
    change ∫ ω, boolSign (ω 1) ∂(Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)) = 0
    rw [← integral_map (measurable_pi_apply 1).aemeasurable
      measurable_boolSign.aestronglyMeasurable, Measure.infinitePi_map_eval]
    dsimp only [fairCoinMeasure]
    have hdirac_int : ∀ b : Bool,
        Integrable boolSign ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
      Integrable.smul_measure Integrable.of_finite (by simp)
    rw [integral_add_measure (hdirac_int true) (hdirac_int false),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [boolSign, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    norm_num
  have hX0_var : ∫ ω, (X 0 ω - ∫ z, X 0 z ∂P) ^ 2 ∂P = 1 := by
    rw [hX0_mean]
    have hsq : (fun ω ↦ (X 0 ω - 0) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp only [X, rademacherStep, boolSign, sub_zero]; split_ifs <;> norm_num
    rw [hsq, integral_const]; simp [P]
  have hΔ_meas : Measurable Δ := by
    change Measurable (boolStep ∘ fun ω : ℕ → Bool ↦ ω 0)
    exact measurable_from_top.comp (measurable_pi_apply 0)
  have hΔ_pos : ∀ ω, 1 ≤ Δ ω := fun ω ↦ by simp only [Δ, boolStep]; split_ifs <;> omega
  have hΔ_indep : IndepFun Δ (fun ω k ↦ X k ω) P := by
    have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := Set.disjoint_singleton_left.mpr (by simp)
    have hpair := TauCeti.Probability.infinitePi_map_pair_domRestrict
      (fun _ : ℕ ↦ fairCoinMeasure) hdisj
    have hindep_coords :
        IndepFun (({0} : Set ℕ).domRestrict) ((Set.Ici 1).domRestrict) P := by
      dsimp only [P]
      refine (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).aemeasurable
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).aemeasurable).mpr ?_
      rw [Measure.infinitePi_map_restrict', Measure.infinitePi_map_restrict']; exact hpair
    have hf1 : Measurable (fun u : ({0} : Set ℕ) → Bool ↦ boolStep (u ⟨0, rfl⟩)) := by
      change Measurable (boolStep ∘ fun u : ({0} : Set ℕ) → Bool ↦ u ⟨0, rfl⟩)
      exact measurable_from_top.comp (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ)))
    have hf2 : Measurable (fun v : Set.Ici (1 : ℕ) → Bool ↦
        fun k : ℕ ↦ boolSign (v ⟨k + 1, Nat.le_add_left 1 k⟩)) :=
      measurable_pi_iff.mpr fun k ↦
        measurable_boolSign.comp (measurable_pi_apply (⟨k + 1, Nat.le_add_left 1 k⟩ : Set.Ici 1))
    exact hindep_coords.comp hf1 hf2
  have hΔ_int : Integrable (fun ω ↦ (Δ ω : ℝ) ^ (1 + (1 / 2 : ℝ))) P :=
    Integrable.of_bound ((measurable_from_top.comp hΔ_meas).pow_const _).aestronglyMeasurable
      (2 ^ (3 / 2 : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by
        have hle : (Δ ω : ℝ) ≤ 2 := by simp only [Δ, boolStep]; split_ifs <;> norm_num
        have hexp : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), hexp]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num))
  refine ⟨P, inferInstance, X, Δ, inferInstance, hΔ_pos, ?_, ?_⟩
  · have hdet := integral_reflectedWalk_sq_le hX_meas hX_indep hX_ident hX_memLp 1 le_rfl
    rw [hX0_var, hX0_mean] at hdet; norm_num at hdet ⊢; exact hdet
  · have hrand := integral_reflectedWalk_random_rpow_le hX_meas hX_indep hX_ident hX_memLp
      hΔ_meas hΔ_pos hΔ_indep (γ := 1 / 2) (by norm_num) (by norm_num) hΔ_int
    rw [hX0_var, hX0_mean] at hrand; norm_num at hrand ⊢; exact hrand

end Witness

end ProbabilityTheory
