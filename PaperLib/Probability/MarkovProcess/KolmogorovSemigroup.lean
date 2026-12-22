/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.MinimalTransition

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Chapman-Kolmogorov Semigroup, Uniform Continuity, and Backward ODE

For a sub-conservative $Q$-matrix $Q$ on a countable discrete state space $S$, this module
establishes:

* **Chapman-Kolmogorov semigroup**: $P_{s + t}^{\infty}(x, y) = \sum_z P_s^{\infty}(x, z)
  P_t^{\infty}(z, y)$ and its real-valued version $P_{s + t}(x, y) = \sum_z P_s(x, z) P_t(z, y)$
  via two-way Volterra induction (without requiring non-explosiveness).
* **Uniform Lipschitz continuity**:
  $|P_{s + t}(x, y) - P_t(x, y)| \le 1 - P_s(x, x) \le Q(x) s$ and
  $|P_s(x, y) - P_t(x, y)| \le Q(x) |s - t|$ uniformly in $y$, yielding continuity of
  $t \mapsto P_t(x, y)$.
* **Kolmogorov backward differential equation**:
  $P_t(x, y) = e^{-Q(x)t}(\delta_{xy} + \int_0^t e^{Q(x)v} \sum_{z \neq x} Q(x, z)
  P_v(z, y)\,\mathrm{d}v)$ and $\frac{\mathrm{d}}{\mathrm{d}t} P_t(x, y) = \sum_z Q(x, z)
  P_t(z, y)$ on $[0, \infty)$.

## Main declarations

* `ProbabilityTheory.QMatrix.transProbENN_add`,
  `ProbabilityTheory.QMatrix.summable_transProb_mul`,
  `ProbabilityTheory.QMatrix.transProb_add`
* `ProbabilityTheory.QMatrix.abs_transProb_add_sub_le`,
  `ProbabilityTheory.QMatrix.abs_transProb_sub_le`,
  `ProbabilityTheory.QMatrix.continuous_transProb`,
  `ProbabilityTheory.QMatrix.continuous_transProb_real`
* `ProbabilityTheory.QMatrix.transProb_backward_integral`,
  `ProbabilityTheory.QMatrix.hasDerivWithinAt_transProb_backward`,
  `ProbabilityTheory.QMatrix.hasDerivAt_transProb_backward`

## References

* R. Loeffen, P. Patie, J. Wang, *Fluctuation theory of continuous-time skip-free downward
  Markov chains with applications to branching processes with immigration*, arXiv:2208.14425
  (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Interval

namespace ProbabilityTheory

namespace QMatrix

section Semigroup

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

private lemma setLIntegral_Ioo_add_split {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ioo (0 : ℝ) ((s + t : ℝ≥0) : ℝ), f u =
      (∫⁻ u in Set.Ioo (0 : ℝ) s, f u) +
        ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ), f u := by
  have hs_real : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hst_real : (s : ℝ) < ((s + t : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.mpr (lt_add_of_pos_right s ht)
  have hsub1 : Set.Ioo (0 : ℝ) s ∪ Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ) ⊆
      Set.Ioo (0 : ℝ) ((s + t : ℝ≥0) : ℝ) := by
    intro u hu
    rcases hu with ⟨hu0, hus⟩ | ⟨hsu, hust⟩
    · exact ⟨hu0, hus.trans hst_real⟩
    · exact ⟨hs_real.trans hsu, hust⟩
  have hsub2 : Set.Ioo (0 : ℝ) ((s + t : ℝ≥0) : ℝ) \
      (Set.Ioo (0 : ℝ) s ∪ Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ)) ⊆ {(s : ℝ)} := by
    intro u ⟨⟨hu0, hust⟩, hnot⟩
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff] at hnot ⊢
    push Not at hnot
    rcases lt_trichotomy u (s : ℝ) with hlt | rfl | hgt
    · linarith [hnot.left hu0]
    · rfl
    · linarith [hnot.right hgt]
  have hae : Set.Ioo (0 : ℝ) ((s + t : ℝ≥0) : ℝ) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) s ∪ Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ)) := by
    rw [ae_eq_set]
    have hdiff0 : (Set.Ioo (0 : ℝ) s ∪ Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ)) \
        Set.Ioo (0 : ℝ) ((s + t : ℝ≥0) : ℝ) = ∅ := Set.sdiff_eq_empty.mpr hsub1
    exact ⟨measure_mono_null hsub2 (by simp), by rw [hdiff0, measure_empty]⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) s) (Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ)) := by
    rw [Set.disjoint_iff]
    intro u ⟨⟨_, hus⟩, hsu, _⟩
    exact absurd (hus.trans hsu) (lt_irrefl u)
  rw [Measure.restrict_congr_set hae, Measure.restrict_union hdisj measurableSet_Ioo,
    lintegral_add_measure]

private lemma setLIntegral_Ioo_add_left (s t : ℝ≥0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ), f u =
      ∫⁻ v in Set.Ioo (0 : ℝ) t, f ((s : ℝ) + v) := by
  have hpre : (fun v : ℝ ↦ (s : ℝ) + v) ⁻¹' Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ) =
      Set.Ioo (0 : ℝ) t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_Ioo, NNReal.coe_add, lt_add_iff_pos_right,
      add_lt_add_iff_left]
  have hmp : MeasurePreserving (fun v : ℝ ↦ (s : ℝ) + v) volume volume :=
    measurePreserving_add_left volume (s : ℝ)
  have he := hmp.setLIntegral_comp_preimage_emb (Homeomorph.addLeft _).measurableEmbedding f
    (Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ))
  rw [hpre] at he
  exact he.symm

private lemma toNNReal_add_sub {s t : ℝ≥0} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) s) :
    (s + t) - u.toNNReal = (s - u.toNNReal) + t := by
  have hus : u.toNNReal ≤ s :=
    NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2.le)
  ext
  simp [NNReal.coe_sub (hus.trans (le_add_right le_rfl)), NNReal.coe_sub hus]
  ring

private lemma toNNReal_add_left_sub (s t : ℝ≥0) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) t) :
    (s + t) - ((s : ℝ) + v).toNNReal = t - v.toNNReal := by
  have hsv : 0 ≤ (s : ℝ) + v := add_nonneg s.coe_nonneg hv.1.le
  have heq : ((s : ℝ) + v).toNNReal = s + v.toNNReal := by
    ext
    rw [Real.coe_toNNReal _ hsv, NNReal.coe_add, Real.coe_toNNReal _ hv.1.le]
  rw [heq, add_tsub_add_eq_tsub_left]

private lemma transProbStep_add_le (n : ℕ) (s t : ℝ≥0) (x y : S) :
    Q.transProbStep n (s + t) x y ≤ ∑' z : S, Q.transProbENN s x z * Q.transProbENN t z y := by
  classical
  rcases eq_or_ne s 0 with rfl | hs_ne
  · rw [zero_add]
    have hrhs : (∑' z : S, Q.transProbENN 0 x z * Q.transProbENN t z y) = Q.transProbENN t x y := by
      have hite : ∀ z : S, Q.transProbENN 0 x z * Q.transProbENN t z y =
          if z = x then Q.transProbENN t x y else 0 := fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [hzx, Ne.symm hzx]
      simp_rw [hite, tsum_ite_eq]
    rw [hrhs]
    exact Q.transProbStep_le_transProbENN n t x y
  rcases eq_or_ne t 0 with rfl | ht_ne
  · rw [add_zero]
    have hrhs : (∑' z : S, Q.transProbENN s x z * Q.transProbENN 0 z y) = Q.transProbENN s x y := by
      have hite : ∀ z : S, Q.transProbENN s x z * Q.transProbENN 0 z y =
          if z = y then Q.transProbENN s x y else 0 := fun z ↦ by
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [hzy]
      simp_rw [hite, tsum_ite_eq]
    rw [hrhs]
    exact Q.transProbStep_le_transProbENN n s x y
  have hs : 0 < s := pos_iff_ne_zero.mpr hs_ne
  have ht : 0 < t := pos_iff_ne_zero.mpr ht_ne
  induction n generalizing s t x y hs ht with
  | zero =>
      rw [transProbStep_zero]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, NNReal.coe_add, mul_add, Real.exp_add]
        have hnn₁ : 0 ≤ Real.exp (-Q.totalRate x * (s : ℝ)) := Real.exp_nonneg _
        rw [ENNReal.ofReal_mul hnn₁]
        refine le_trans (mul_le_mul' (Q.transProbENN_diag_ge_exp s x)
          (Q.transProbENN_diag_ge_exp t x)) ?_
        exact le_tsum (fun z ↦ Q.transProbENN s x z * Q.transProbENN t z x) x
      · simp [hxy]
  | succ n ih =>
      rw [transProbStep_succ, setLIntegral_Ioo_add_split hs ht]
      have hright :
          (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ))) else 0) +
            ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ),
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y) ≤
            ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y := by
        rw [setLIntegral_Ioo_add_left]
        have hterm1 :
            (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ)))
              else 0) =
            ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) *
              (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0) := by
          by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte, NNReal.coe_add, mul_add, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
          · simp [hxy]
        have hterm2 :
            ∫⁻ v in Set.Ioo (0 : ℝ) t,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s : ℝ) + v))) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) *
                    Q.transProbStep n ((s + t) - ((s : ℝ) + v).toNNReal) w y) ≤
            ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) *
              ∫⁻ v in Set.Ioo (0 : ℝ) t,
                ENNReal.ofReal (Real.exp (-Q.totalRate x * v)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbENN (t - v.toNNReal) w y) := by
          rw [← lintegral_const_mul]
          · refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun v hv ↦ ?_)
            rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
              mul_assoc, toNNReal_add_left_sub s t hv]
            gcongr with w
            by_cases hwx : w = x
            · simp [hwx]
            · simp only [hwx, ↓reduceIte]
              gcongr
              exact Q.transProbStep_le_transProbENN n _ w y
          · refine (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun w ↦ ?_)
            by_cases hwx : w = x
            · simp only [hwx, ↓reduceIte]; exact measurable_const
            · simp only [hwx, ↓reduceIte]
              exact measurable_const.mul (Q.measurable_transProbENN_sub_real t w y)
        rw [hterm1]
        refine le_trans (add_le_add le_rfl hterm2) ?_
        rw [← mul_add, ← Q.transProbENN_backward_integral t x y]
      have hleft :
          ∫⁻ u in Set.Ioo (0 : ℝ) s,
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y) ≤
          ∑' z : S,
            (∫⁻ u in Set.Ioo (0 : ℝ) s,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
              Q.transProbENN t z y := by
        have hmono :
            ∫⁻ u in Set.Ioo (0 : ℝ) s,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y) ≤
            ∫⁻ u in Set.Ioo (0 : ℝ) s,
              ∑' z : S,
                (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                  Q.transProbENN t z y := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ ?_)
          have hinner :
              (∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y)) ≤
              ∑' z : S,
                (∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                  Q.transProbENN t z y := by
            calc ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y)
                ≤ ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) *
                      ∑' z : S, Q.transProbENN (s - u.toNNReal) w z * Q.transProbENN t z y) := by
                  gcongr with w
                  by_cases hwx : w = x
                  · simp [hwx]
                  · simp only [hwx, ↓reduceIte]
                    gcongr
                    rw [toNNReal_add_sub hu]
                    have hus_pos : 0 < s - u.toNNReal := tsub_pos_of_lt
                      (NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2))
                    exact ih (s - u.toNNReal) t w y hus_pos.ne' ht_ne hus_pos ht
              _ = ∑' w : S, ∑' z : S,
                    (@ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                      Q.transProbENN t z y := by
                  refine tsum_congr fun w ↦ ?_
                  by_cases hwx : w = x
                  · simp [hwx]
                  · simp only [hwx, ↓reduceIte, ← ENNReal.tsum_mul_left]
                    refine tsum_congr fun z ↦ by ring
              _ = ∑' z : S, ∑' w : S,
                    (@ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                      Q.transProbENN t z y := tsum_comm
              _ = ∑' z : S,
                    (∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                      Q.transProbENN t z y := by
                  refine tsum_congr fun z ↦ ENNReal.tsum_mul_right
          calc ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y)
              ≤ ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' z : S,
                    (∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                      Q.transProbENN t z y := mul_le_mul_right hinner _
            _ = ∑' z : S,
                  (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                    ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                    Q.transProbENN t z y := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun z ↦ by ring
        refine hmono.trans_eq ?_
        rw [lintegral_tsum]
        · refine tsum_congr fun z ↦ ?_
          exact lintegral_mul_const _ (by
            refine (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun w ↦ ?_)
            by_cases hwx : w = x
            · simp only [hwx, ↓reduceIte]; exact measurable_const
            · simp only [hwx, ↓reduceIte]
              exact measurable_const.mul (Q.measurable_transProbENN_sub_real s w z))
        · intro z
          refine ((Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun w ↦ ?_))
            |>.mul measurable_const |>.aemeasurable
          by_cases hwx : w = x
          · simp only [hwx, ↓reduceIte]; exact measurable_const
          · simp only [hwx, ↓reduceIte]
            exact measurable_const.mul (Q.measurable_transProbENN_sub_real s w z)
      calc (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ))) else 0) +
              ((∫⁻ u in Set.Ioo (0 : ℝ) s,
                  ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                    ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y)) +
                ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ),
                  ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                    ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y))
          = ((if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ)))
                else 0) +
              ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ),
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y)) +
            ∫⁻ u in Set.Ioo (0 : ℝ) s,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbStep n ((s + t) - u.toNNReal) w y) := by
            ring
        _ ≤ ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y +
              ∑' z : S,
                (∫⁻ u in Set.Ioo (0 : ℝ) s,
                  ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                    ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                  Q.transProbENN t z y := add_le_add hright hleft
        _ = ∑' z : S,
              ((if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) else 0) *
                Q.transProbENN t z y) +
            ∑' z : S,
              (∫⁻ u in Set.Ioo (0 : ℝ) s,
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbENN (s - u.toNNReal) w z)) *
                Q.transProbENN t z y := by
            congr 1
            have hite :
                (fun z : S ↦
                  (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) else 0) *
                    Q.transProbENN t z y) =
                fun z : S ↦ if z = x then
                  ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y else 0 := by
              funext z
              by_cases hxz : x = z
              · subst hxz; simp
              · simp [hxz, Ne.symm hxz]
            rw [hite, tsum_ite_eq]
        _ = ∑' z : S, Q.transProbENN s x z * Q.transProbENN t z y := by
            rw [← tsum_add]
            refine tsum_congr fun z ↦ ?_
            rw [← add_mul, ← Q.transProbENN_backward_integral s x z]

private lemma tsum_transProbStep_mul_transProbENN_le (n : ℕ) (s t : ℝ≥0) (x y : S) :
    (∑' z : S, Q.transProbStep n s x z * Q.transProbENN t z y) ≤ Q.transProbENN (s + t) x y := by
  classical
  rcases eq_or_ne s 0 with rfl | hs_ne
  · rw [zero_add]
    have hstep0 : ∀ z : S, Q.transProbStep n 0 x z = if x = z then 1 else 0 := fun z ↦ by
      cases n with
      | zero => simp [transProbStep_zero]
      | succ k => simp [transProbStep_succ]
    have heq : (∑' z : S, Q.transProbStep n 0 x z * Q.transProbENN t z y) =
        Q.transProbENN t x y := by
      have hite : ∀ z : S, Q.transProbStep n 0 x z * Q.transProbENN t z y =
          if z = x then Q.transProbENN t x y else 0 := fun z ↦ by
        rw [hstep0]
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [hzx, Ne.symm hzx]
      simp_rw [hite, tsum_ite_eq]
    exact heq.le
  rcases eq_or_ne t 0 with rfl | ht_ne
  · rw [add_zero]
    have heq : (∑' z : S, Q.transProbStep n s x z * Q.transProbENN 0 z y) =
        Q.transProbStep n s x y := by
      have hite : ∀ z : S, Q.transProbStep n s x z * Q.transProbENN 0 z y =
          if z = y then Q.transProbStep n s x y else 0 := fun z ↦ by
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [hzy]
      simp_rw [hite, tsum_ite_eq]
    rw [heq]
    exact Q.transProbStep_le_transProbENN n s x y
  have hs : 0 < s := pos_iff_ne_zero.mpr hs_ne
  have ht : 0 < t := pos_iff_ne_zero.mpr ht_ne
  induction n generalizing s t x y hs ht with
  | zero =>
      have hite : (∑' z : S, Q.transProbStep 0 s x z * Q.transProbENN t z y) =
          ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y := by
        have ht0 : ∀ z : S, Q.transProbStep 0 s x z * Q.transProbENN t z y =
            if z = x then ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y
            else 0 := fun z ↦ by
          rw [transProbStep_zero]
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [hzx, Ne.symm hzx]
        simp_rw [ht0, tsum_ite_eq]
      rw [hite, Q.transProbENN_backward_integral t x y, mul_add,
        Q.transProbENN_backward_integral (s + t) x y, setLIntegral_Ioo_add_split hs ht]
      have hterm1 :
          ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) *
            (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0) =
          if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ)))
          else 0 := by
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, NNReal.coe_add, mul_add, Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_nonneg _)]
        · simp [hxy]
      have hterm2 :
          ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) *
            ∫⁻ v in Set.Ioo (0 : ℝ) t,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * v)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbENN (t - v.toNNReal) w y) =
          ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ),
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x w) * Q.transProbENN ((s + t) - u.toNNReal) w y) := by
        rw [setLIntegral_Ioo_add_left, ← lintegral_const_mul]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
          rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc,
            toNNReal_add_left_sub s t hv]
        · refine (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun w ↦ ?_)
          by_cases hwx : w = x
          · simp only [hwx, ↓reduceIte]; exact measurable_const
          · simp only [hwx, ↓reduceIte]
            exact measurable_const.mul (Q.measurable_transProbENN_sub_real t w y)
      rw [hterm1, hterm2]
      calc (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ))) else 0) +
              ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ),
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbENN ((s + t) - u.toNNReal) w y)
          ≤ (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ)))
              else 0) +
            ((∫⁻ u in Set.Ioo (0 : ℝ) s,
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbENN ((s + t) - u.toNNReal) w y)) +
              ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ),
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbENN ((s + t) - u.toNNReal) w y)) :=
            add_le_add le_rfl le_add_self
  | succ n ih =>
      simp_rw [transProbStep_succ, add_mul, tsum_add]
      have hterm1 :
          (∑' z : S,
            (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) else 0) *
              Q.transProbENN t z y) =
          ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y := by
        have hite : ∀ z : S,
            (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) else 0) *
              Q.transProbENN t z y =
            if z = x then ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y
            else 0 := fun z ↦ by
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [hzx, Ne.symm hzx]
        simp_rw [hite, tsum_ite_eq]
      have hterm2 :
          (∑' z : S,
            (∫⁻ u in Set.Ioo (0 : ℝ) s,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
              Q.transProbENN t z y) ≤
          ∫⁻ u in Set.Ioo (0 : ℝ) s,
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x w) * Q.transProbENN ((s + t) - u.toNNReal) w y) := by
        have hm_inner : ∀ z : S, Measurable (fun u : ℝ ↦
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) := fun z ↦ by
          refine (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun w ↦ ?_)
          by_cases hwx : w = x
          · simp only [hwx, ↓reduceIte]; exact measurable_const
          · simp only [hwx, ↓reduceIte]
            have hsub_m : Measurable (fun u : ℝ ↦ (s - u.toNNReal : ℝ≥0)) :=
              measurable_const.sub continuous_real_toNNReal.measurable
            exact measurable_const.mul ((Q.measurable_transProbStep n w z).comp hsub_m)
        have hpull :
            (∑' z : S,
              (∫⁻ u in Set.Ioo (0 : ℝ) s,
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                Q.transProbENN t z y) =
            ∫⁻ u in Set.Ioo (0 : ℝ) s,
              ∑' z : S,
                (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                  Q.transProbENN t z y := by
          have hstep1 :
              (∑' z : S,
                (∫⁻ u in Set.Ioo (0 : ℝ) s,
                  ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                    ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                      (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                  Q.transProbENN t z y) =
              ∑' z : S, ∫⁻ u in Set.Ioo (0 : ℝ) s,
                (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                  Q.transProbENN t z y := by
            refine tsum_congr fun z ↦ (lintegral_mul_const _ (hm_inner z)).symm
          rw [hstep1, ← lintegral_tsum
            (f := fun z (u : ℝ) ↦
              (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                Q.transProbENN t z y)
            (fun z ↦ ((hm_inner z).mul measurable_const).aemeasurable)]
        rw [hpull]
        refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ ?_)
        have hswap :
            (∑' z : S,
              (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                Q.transProbENN t z y) =
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x w) *
                  ∑' z : S, Q.transProbStep n (s - u.toNNReal) w z * Q.transProbENN t z y) := by
          have h1 :
              (∑' z : S,
                (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                  Q.transProbENN t z y) =
              ∑' z : S, ∑' w : S,
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  (@ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbStep n (s - u.toNNReal) w z)) *
                    Q.transProbENN t z y := by
            refine tsum_congr fun z ↦ ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          rw [h1, tsum_comm, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun w ↦ ?_
          by_cases hwx : w = x
          · simp [hwx]
          · simp only [hwx, ↓reduceIte, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun z ↦ by ring
        rw [hswap]
        gcongr with w
        by_cases hwx : w = x
        · simp [hwx]
        · simp only [hwx, ↓reduceIte]
          gcongr
          rw [toNNReal_add_sub hu]
          have hus_pos : 0 < s - u.toNNReal := tsub_pos_of_lt
            (NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2))
          exact ih (s - u.toNNReal) t w y hus_pos.ne' ht_ne hus_pos ht
      have hterm1_split :
          ENNReal.ofReal (Real.exp (-Q.totalRate x * s)) * Q.transProbENN t x y =
            (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * ((s + t : ℝ≥0) : ℝ)))
            else 0) +
              ∫⁻ u in Set.Ioo (s : ℝ) ((s + t : ℝ≥0) : ℝ),
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x w) * Q.transProbENN ((s + t) - u.toNNReal) w y) := by
        rw [Q.transProbENN_backward_integral t x y, mul_add]
        congr 1
        · by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte, NNReal.coe_add, mul_add, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
          · simp [hxy]
        · rw [setLIntegral_Ioo_add_left, ← lintegral_const_mul]
          · refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
            rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc,
              toNNReal_add_left_sub s t hv]
          · refine (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun w ↦ ?_)
            by_cases hwx : w = x
            · simp only [hwx, ↓reduceIte]; exact measurable_const
            · simp only [hwx, ↓reduceIte]
              exact measurable_const.mul (Q.measurable_transProbENN_sub_real t w y)
      rw [hterm1]
      refine le_trans (add_le_add hterm1_split.le hterm2) ?_
      rw [Q.transProbENN_backward_integral (s + t) x y, setLIntegral_Ioo_add_split hs ht]
      ring_nf; exact le_rfl

private lemma finset_sum_iSup_ennreal_semigroup {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞)
    (hf : ∀ i ∈ s, Monotone (fun n ↦ f n i)) :
    (⨆ n : ℕ, ∑ i ∈ s, f n i) = ∑ i ∈ s, ⨆ n : ℕ, f n i := by
  classical
  refine le_antisymm (iSup_le fun n ↦ Finset.sum_le_sum fun i _ ↦ le_iSup (fun m ↦ f m i) n) ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h_ih : (∑ i ∈ s, ⨆ n : ℕ, f n i) ≤ ⨆ n : ℕ, ∑ i ∈ s, f n i :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine le_trans (add_le_add le_rfl h_ih) ?_
      rw [ENNReal.iSup_add]
      simp_rw [ENNReal.add_iSup]
      refine iSup_le fun m ↦ iSup_le fun k ↦ ?_
      refine le_iSup_of_le (max m k) ?_
      rw [Finset.sum_insert ha]
      refine add_le_add (hf a (Finset.mem_insert_self a s) (le_max_left m k)) ?_
      exact Finset.sum_le_sum fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi) (le_max_right m k)

/-- Chapman-Kolmogorov semigroup identity for extended minimal transition probabilities:
`Q.transProbENN (s + t) x y = ∑' z : S, Q.transProbENN s x z * Q.transProbENN t z y`. -/
theorem transProbENN_add (s t : ℝ≥0) (x y : S) :
    Q.transProbENN (s + t) x y = ∑' z : S, Q.transProbENN s x z * Q.transProbENN t z y := by
  refine le_antisymm ?_ ?_
  · rw [Q.transProbENN_eq_iSup_transProbStep]
    exact iSup_le fun n ↦ Q.transProbStep_add_le n s t x y
  · have hsup :
        (∑' z : S, Q.transProbENN s x z * Q.transProbENN t z y) =
          ⨆ n : ℕ, ∑' z : S, Q.transProbStep n s x z * Q.transProbENN t z y := by
      have hm : ∀ z : S, Monotone (fun n : ℕ ↦ Q.transProbStep n s x z * Q.transProbENN t z y) :=
        fun z _ _ hmn ↦ mul_le_mul_left (Q.transProbStep_mono s x z hmn) _
      calc (∑' z : S, Q.transProbENN s x z * Q.transProbENN t z y)
          = ⨆ F : Finset S, ∑ z ∈ F, Q.transProbENN s x z * Q.transProbENN t z y :=
            tsum_eq_iSup_sum
        _ = ⨆ F : Finset S, ∑ z ∈ F, ⨆ n : ℕ, Q.transProbStep n s x z * Q.transProbENN t z y := by
            refine iSup_congr fun F ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Q.transProbENN_eq_iSup_transProbStep, ENNReal.iSup_mul]
        _ = ⨆ F : Finset S, ⨆ n : ℕ, ∑ z ∈ F, Q.transProbStep n s x z * Q.transProbENN t z y :=
            iSup_congr fun F ↦ (finset_sum_iSup_ennreal_semigroup F _ (fun z _ ↦ hm z)).symm
        _ = ⨆ n : ℕ, ⨆ F : Finset S, ∑ z ∈ F, Q.transProbStep n s x z * Q.transProbENN t z y :=
            iSup_comm
        _ = ⨆ n : ℕ, ∑' z : S, Q.transProbStep n s x z * Q.transProbENN t z y :=
            iSup_congr fun n ↦ tsum_eq_iSup_sum.symm
    rw [hsup]
    exact iSup_le fun n ↦ Q.tsum_transProbStep_mul_transProbENN_le n s t x y

/-- Summability of `z ↦ Q.transProb s x z * Q.transProb t z y`. -/
lemma summable_transProb_mul (s t : ℝ≥0) (x y : S) :
    Summable (fun z : S ↦ Q.transProb s x z * Q.transProb t z y) := by
  refine Summable.of_nonneg_of_le
    (fun z ↦ mul_nonneg (Q.transProb_nonneg s x z) (Q.transProb_nonneg t z y))
    (fun z ↦ ?_) (Q.summable_transProb s x)
  exact mul_le_of_le_one_right (Q.transProb_nonneg s x z) (Q.transProb_le_one t z y)

/-- Chapman-Kolmogorov semigroup identity for real-valued transition probabilities:
`Q.transProb (s + t) x y = ∑' z : S, Q.transProb s x z * Q.transProb t z y`. -/
theorem transProb_add (s t : ℝ≥0) (x y : S) :
    Q.transProb (s + t) x y = ∑' z : S, Q.transProb s x z * Q.transProb t z y := by
  have h := Q.transProbENN_add s t x y
  rw [← Q.ofReal_transProb (s + t) x y] at h
  have hsum : (∑' z : S, Q.transProbENN s x z * Q.transProbENN t z y) =
      ENNReal.ofReal (∑' z : S, Q.transProb s x z * Q.transProb t z y) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ mul_nonneg (Q.transProb_nonneg s x z) (Q.transProb_nonneg t z y))
      (Q.summable_transProb_mul s t x y)]
    refine tsum_congr fun z ↦ ?_
    rw [← Q.ofReal_transProb s x z, ← Q.ofReal_transProb t z y,
      ENNReal.ofReal_mul (Q.transProb_nonneg s x z)]
  rw [hsum] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (Q.transProb_nonneg _ _ _)
    (tsum_nonneg fun z ↦ mul_nonneg (Q.transProb_nonneg _ _ _) (Q.transProb_nonneg _ _ _))).mp h

/-- Uniform increment bound from Chapman-Kolmogorov:
`|Q.transProb (s + t) x y - Q.transProb t x y| ≤ 1 - Q.transProb s x x`. -/
theorem abs_transProb_add_sub_le (s t : ℝ≥0) (x y : S) :
    |Q.transProb (s + t) x y - Q.transProb t x y| ≤ 1 - Q.transProb s x x := by
  classical
  have hsum : Q.transProb (s + t) x y = Q.transProb s x x * Q.transProb t x y +
      ∑' z : S, Set.indicator {x}ᶜ (fun z ↦ Q.transProb s x z * Q.transProb t z y) z := by
    rw [Q.transProb_add s t x y]
    have hsplit : (fun z : S ↦ Q.transProb s x z * Q.transProb t z y) =
        fun z ↦ Set.indicator {x} (fun z ↦ Q.transProb s x z * Q.transProb t z y) z +
          Set.indicator {x}ᶜ (fun z ↦ Q.transProb s x z * Q.transProb t z y) z := by
      ext z
      by_cases hz : z = x <;> simp [hz]
    have h1 : Summable (Set.indicator {x} (fun z ↦ Q.transProb s x z * Q.transProb t z y)) :=
      (Q.summable_transProb_mul s t x y).indicator {x}
    have h2 : Summable (Set.indicator {x}ᶜ (fun z ↦ Q.transProb s x z * Q.transProb t z y)) :=
      (Q.summable_transProb_mul s t x y).indicator {x}ᶜ
    conv_lhs => rw [hsplit]
    rw [Summable.tsum_add h1 h2]
    congr 1
    simp
  have hoff_sum : Summable (Set.indicator {x}ᶜ (fun z ↦ Q.transProb s x z)) :=
    (Q.summable_transProb s x).indicator {x}ᶜ
  have h1s : (∑' z : S, Set.indicator {x}ᶜ (fun z ↦ Q.transProb s x z) z) ≤
      1 - Q.transProb s x x := by
    have htot := Q.tsum_transProb_le_one s x
    have hsplit : (∑' z : S, Q.transProb s x z) = Q.transProb s x x +
        ∑' z : S, Set.indicator {x}ᶜ (fun z ↦ Q.transProb s x z) z := by
      have hs1 : Summable (Set.indicator {x} (fun z ↦ Q.transProb s x z)) :=
        (Q.summable_transProb s x).indicator {x}
      have heq : Q.transProb s x = fun z ↦ Set.indicator {x} (Q.transProb s x) z +
          Set.indicator {x}ᶜ (Q.transProb s x) z := by
        ext z; by_cases hz : z = x <;> simp [hz]
      conv_lhs => rw [heq]
      rw [Summable.tsum_add hs1 hoff_sum]
      simp
    linarith
  set A := ∑' z : S, Set.indicator {x}ᶜ (fun z ↦ Q.transProb s x z * Q.transProb t z y) z
  set B := (1 - Q.transProb s x x) * Q.transProb t x y
  have hdiff : Q.transProb (s + t) x y - Q.transProb t x y = A - B := by
    rw [hsum]; dsimp [A, B]; ring
  have hA0 : 0 ≤ A := tsum_nonneg fun z ↦ Set.indicator_nonneg (fun z _ ↦
    mul_nonneg (Q.transProb_nonneg _ _ _) (Q.transProb_nonneg _ _ _)) z
  have hA1 : A ≤ 1 - Q.transProb s x x := by
    refine le_trans (Summable.tsum_le_tsum (fun z ↦ ?_)
      ((Q.summable_transProb_mul s t x y).indicator {x}ᶜ) hoff_sum) h1s
    by_cases hz : z = x
    · simp [hz]
    · simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_singleton_iff, hz,
        not_false_eq_true, ↓reduceIte]
      exact mul_le_of_le_one_right (Q.transProb_nonneg s x z) (Q.transProb_le_one t z y)
  have hB0 : 0 ≤ B :=
    mul_nonneg (sub_nonneg.mpr (Q.transProb_le_one s x x)) (Q.transProb_nonneg t x y)
  have hB1 : B ≤ 1 - Q.transProb s x x :=
    mul_le_of_le_one_right (sub_nonneg.mpr (Q.transProb_le_one s x x)) (Q.transProb_le_one t x y)
  rw [hdiff, abs_sub_le_iff]
  constructor <;> linarith

/-- Uniform Lipschitz bound on transition probabilities:
`|Q.transProb s x y - Q.transProb t x y| ≤ Q.totalRate x * |(s : ℝ) - t|`. -/
theorem abs_transProb_sub_le (s t : ℝ≥0) (x y : S) :
    |Q.transProb s x y - Q.transProb t x y| ≤ Q.totalRate x * |(s : ℝ) - t| := by
  have hstep : ∀ u v : ℝ≥0, |Q.transProb (u + v) x y - Q.transProb v x y| ≤ Q.totalRate x * u := by
    intro u v
    have h1 := Q.abs_transProb_add_sub_le u v x y
    have h2 : 1 - Q.transProb u x x ≤ 1 - Real.exp (-Q.totalRate x * u) :=
      sub_le_sub_left (Q.transProb_diag_ge_exp u x) 1
    have h3 : 1 - Real.exp (-Q.totalRate x * u) ≤ Q.totalRate x * u := by
      have hexp := Real.add_one_le_exp (-Q.totalRate x * u)
      linarith
    exact h1.trans (h2.trans h3)
  rcases le_total s t with hst | hts
  · have heq : t = (t - s) + s := (tsub_add_cancel_of_le hst).symm
    conv_lhs => rw [heq, abs_sub_comm]
    have hsub : |(s : ℝ) - t| = (t - s : ℝ≥0) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
        NNReal.coe_sub hst]
    rw [hsub]
    exact hstep (t - s) s
  · have heq : s = (s - t) + t := (tsub_add_cancel_of_le hts).symm
    conv_lhs => rw [heq]
    have hsub : |(s : ℝ) - t| = (s - t : ℝ≥0) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts)), NNReal.coe_sub hts]
    rw [hsub]
    exact hstep (s - t) t

/-- Continuity of `t ↦ Q.transProb t x y` on `ℝ≥0`. -/
lemma continuous_transProb (x y : S) : Continuous (fun t : ℝ≥0 ↦ Q.transProb t x y) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  by_cases h0 : Q.totalRate x = 0
  · refine ⟨1, one_pos, fun s _ ↦ ?_⟩
    have hle := Q.abs_transProb_sub_le s t x y
    rw [h0, zero_mul] at hle
    exact (hle.trans_lt hε)
  · have hpos : 0 < Q.totalRate x := lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)
    refine ⟨ε / Q.totalRate x, div_pos hε hpos, fun s hs ↦ ?_⟩
    rw [NNReal.dist_eq] at hs
    rw [Real.dist_eq]
    have hle := Q.abs_transProb_sub_le s t x y
    have hlt : Q.totalRate x * |(s : ℝ) - t| < Q.totalRate x * (ε / Q.totalRate x) :=
      mul_lt_mul_of_pos_left hs hpos
    rw [mul_div_cancel₀ _ h0] at hlt
    exact hle.trans_lt hlt

/-- Continuity of `t ↦ Q.transProb t.toNNReal x y` on `ℝ`. -/
lemma continuous_transProb_real (x y : S) : Continuous (fun t : ℝ ↦ Q.transProb t.toNNReal x y) :=
  (Q.continuous_transProb x y).comp continuous_real_toNNReal

end Semigroup

/-! ### Kolmogorov backward differential equation -/

section BackwardODE

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

private lemma summable_offDiag_mul_transProb (v : ℝ) (x y : S) :
    Summable (fun z : S ↦ @ite _ (z = x) (Classical.propDecidable _) 0
      (Q x z * Q.transProb v.toNNReal z y)) := by
  refine Summable.of_norm_bounded (Q.summable_offDiag x) fun z ↦ ?_
  by_cases hzx : z = x
  · simp [hzx]
  · simp only [hzx, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (Q.nonneg_of_ne (Ne.symm hzx)), abs_of_nonneg (Q.transProb_nonneg _ _ _),
      Set.indicator_of_mem (by simp [hzx])]
    exact mul_le_of_le_one_right (Q.nonneg_of_ne (Ne.symm hzx)) (Q.transProb_le_one _ _ _)

private lemma continuous_offDiag_mul_transProb_sum (x y : S) :
    Continuous (fun v : ℝ ↦ ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
      (Q x z * Q.transProb v.toNNReal z y)) := by
  refine continuous_tsum (fun z ↦ ?_) (Q.summable_offDiag x) fun z v ↦ ?_
  · by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte]; exact continuous_const
    · simp only [hzx, ↓reduceIte]
      exact continuous_const.mul (Q.continuous_transProb_real z y)
  · by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (Q.nonneg_of_ne (Ne.symm hzx)), abs_of_nonneg (Q.transProb_nonneg _ _ _),
        Set.indicator_of_mem (by simp [hzx])]
      exact mul_le_of_le_one_right (Q.nonneg_of_ne (Ne.symm hzx)) (Q.transProb_le_one _ _ _)

/-- Real-valued Kolmogorov backward Volterra integral equation in exponential-integrating-factor
form:
`Q.transProb t x y = exp (-Q.totalRate x * t) * ((if x = y then 1 else 0) + ∫ v in 0..t, ...)` -/
theorem transProb_backward_integral (t : ℝ≥0) (x y : S) [Decidable (x = y)] :
    Q.transProb t x y = Real.exp (-Q.totalRate x * t) *
      ((if x = y then 1 else 0) +
        ∫ v in (0 : ℝ)..(t : ℝ), Real.exp (Q.totalRate x * v) *
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (Q x z * Q.transProb v.toNNReal z y)) := by
  classical
  have h := Q.transProbENN_backward_integral t x y
  have hsubst :
      ∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbENN (t - u.toNNReal) z y) =
      ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) *
        ∫⁻ v in Set.Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (Q.totalRate x * v)) *
            ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
              (ENNReal.ofReal (Q x z) * Q.transProbENN v.toNNReal z y) := by
    let g : ℝ → ℝ≥0∞ := fun v ↦
      ENNReal.ofReal (Real.exp (-Q.totalRate x * ((t : ℝ) - v))) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbENN v.toNNReal z y)
    have hpre : (fun u : ℝ ↦ (t : ℝ) - u) ⁻¹' Set.Ioo (0 : ℝ) t = Set.Ioo (0 : ℝ) t := by
      ext u; simp [and_comm]
    have hmp := Measure.measurePreserving_sub_left volume (t : ℝ)
    have he := hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft _).measurableEmbedding g
      (Set.Ioo (0 : ℝ) t)
    rw [hpre] at he
    have hlhs_eq :
        ∫⁻ u in Set.Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
              (ENNReal.ofReal (Q x z) * Q.transProbENN (t - u.toNNReal) z y) =
        ∫⁻ u in Set.Ioo (0 : ℝ) t, g ((t : ℝ) - u) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp [g]
      have hsub : ((t : ℝ) - u).toNNReal = t - u.toNNReal := by
        ext
        have hu' : u.toNNReal ≤ t :=
          NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2.le)
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le), NNReal.coe_sub hu',
          Real.coe_toNNReal _ hu.1.le]
      rw [sub_sub_cancel, hsub]
    rw [hlhs_eq, he, ← lintegral_const_mul]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      dsimp [g]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 3
      ring
    · refine (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun z ↦ ?_)
      by_cases hzx : z = x
      · simp only [hzx, ↓reduceIte]; exact measurable_const
      · simp only [hzx, ↓reduceIte]
        exact measurable_const.mul (Q.measurable_transProbENN_real z y)
  have heq_integrand : ∀ v : ℝ,
      ENNReal.ofReal (Real.exp (Q.totalRate x * v)) *
        (∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbENN v.toNNReal z y)) =
      ENNReal.ofReal (Real.exp (Q.totalRate x * v) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (Q x z * Q.transProb v.toNNReal z y)) := by
    intro v
    have htsum_ofReal :
        (∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbENN v.toNNReal z y)) =
        ENNReal.ofReal (∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (Q x z * Q.transProb v.toNNReal z y)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun z ↦ by
        by_cases hzx : z = x
        · simp [hzx]
        · simp only [hzx, ↓reduceIte]
          exact mul_nonneg (Q.nonneg_of_ne (Ne.symm hzx)) (Q.transProb_nonneg _ _ _))
        (Q.summable_offDiag_mul_transProb v x y)]
      refine tsum_congr fun z ↦ ?_
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]
        rw [← Q.ofReal_transProb v.toNNReal z y,
          ENNReal.ofReal_mul (Q.nonneg_of_ne (Ne.symm hzx))]
    rw [htsum_ofReal, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hcont : Continuous (fun v : ℝ ↦ Real.exp (Q.totalRate x * v) *
      ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
        (Q x z * Q.transProb v.toNNReal z y)) :=
    (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (Q.totalRate x * v)).mul
      (Q.continuous_offDiag_mul_transProb_sum x y)
  have hint_nn : ∀ v ∈ Set.Ioo (0 : ℝ) t, 0 ≤ Real.exp (Q.totalRate x * v) *
      ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
        (Q x z * Q.transProb v.toNNReal z y) := fun v _ ↦
    mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun z ↦ by
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]
        exact mul_nonneg (Q.nonneg_of_ne (Ne.symm hzx)) (Q.transProb_nonneg _ _ _))
  have hint : IntegrableOn (fun v : ℝ ↦ Real.exp (Q.totalRate x * v) *
      ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
        (Q x z * Q.transProb v.toNNReal z y)) (Set.Ioo (0 : ℝ) t) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hlint_eq :
      ∫⁻ v in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (Q.totalRate x * v)) *
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbENN v.toNNReal z y) =
      ENNReal.ofReal (∫ v in (0 : ℝ)..(t : ℝ), Real.exp (Q.totalRate x * v) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (Q x z * Q.transProb v.toNNReal z y)) := by
    simp_rw [heq_integrand]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo hint_nn),
      intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      integral_Ioc_eq_integral_Ioo]
  rw [hsubst, hlint_eq] at h
  have h_ite : (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0) =
      ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) *
        ENNReal.ofReal (if x = y then (1 : ℝ) else 0) := by
    split_ifs <;> simp
  have hint_pos : 0 ≤ ∫ v in (0 : ℝ)..(t : ℝ), Real.exp (Q.totalRate x * v) *
      ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
        (Q x z * Q.transProb v.toNNReal z y) := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    exact setIntegral_nonneg measurableSet_Ioc fun v _ ↦ by
      refine mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun z ↦ ?_)
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]
        exact mul_nonneg (Q.nonneg_of_ne (Ne.symm hzx)) (Q.transProb_nonneg _ _ _)
  rw [h_ite, ← mul_add, ← ENNReal.ofReal_add (by split_ifs <;> norm_num) hint_pos,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Q.ofReal_transProb t x y] at h
  have hrhs_nn : 0 ≤ Real.exp (-Q.totalRate x * t) * ((if x = y then 1 else 0) +
      ∫ v in (0 : ℝ)..(t : ℝ), Real.exp (Q.totalRate x * v) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (Q x z * Q.transProb v.toNNReal z y)) :=
    mul_nonneg (Real.exp_nonneg _) (add_nonneg (by split_ifs <;> norm_num) hint_pos)
  have heq_real := (ENNReal.ofReal_eq_ofReal_iff (Q.transProb_nonneg t x y) hrhs_nn).mp h
  simpa only [] using heq_real

/-- Kolmogorov backward differential equation on `[0, ∞)` (right derivative at `t = 0`, two-sided
for `t > 0`):
`HasDerivWithinAt (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
  (∑' z : S, Q x z * Q.transProb t.toNNReal z y) (Set.Ici 0) t`. -/
theorem hasDerivWithinAt_transProb_backward {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    HasDerivWithinAt (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
      (∑' z : S, Q x z * Q.transProb t.toNNReal z y) (Set.Ici 0) t := by
  classical
  let g : ℝ → ℝ := fun v ↦ Real.exp (Q.totalRate x * v) *
    ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0 (Q x z * Q.transProb v.toNNReal z y)
  let c : ℝ := if x = y then 1 else 0
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (Q.totalRate x * v)).mul
      (Q.continuous_offDiag_mul_transProb_sum x y)
  have hInt : HasDerivAt (fun u : ℝ ↦ c + ∫ v in (0 : ℝ)..u, g v) (g t) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    exact hftc.const_add c
  have hExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-Q.totalRate x * u))
      (Real.exp (-Q.totalRate x * t) * (-Q.totalRate x)) t := by
    simpa [neg_mul] using ((hasDerivAt_id t).const_mul (-Q.totalRate x)).exp
  have hprod := (hExp.mul hInt).hasDerivWithinAt (s := Set.Ici 0)
  have hcongr : Set.EqOn (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
      (fun u : ℝ ↦ Real.exp (-Q.totalRate x * u) * (c + ∫ v in (0 : ℝ)..u, g v)) (Set.Ici 0) := by
    intro u hu
    have hu_eq : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu
    simpa [c, g, hu_eq] using Q.transProb_backward_integral u.toNNReal x y
  have hval := hprod.congr hcongr (hcongr ht)
  have heq_RHS :
      Real.exp (-Q.totalRate x * t) * (-Q.totalRate x) * (c + ∫ v in (0 : ℝ)..t, g v) +
        Real.exp (-Q.totalRate x * t) * g t =
      ∑' z : S, Q x z * Q.transProb t.toNNReal z y := by
    have hpt : Real.exp (-Q.totalRate x * t) * (c + ∫ v in (0 : ℝ)..t, g v) =
        Q.transProb t.toNNReal x y := (hcongr ht).symm
    have hmul : Real.exp (-Q.totalRate x * t) * g t =
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (Q x z * Q.transProb t.toNNReal z y) := by
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -Q.totalRate x * t + Q.totalRate x * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    have hsplit : (∑' z : S, Q x z * Q.transProb t.toNNReal z y) =
        Q x x * Q.transProb t.toNNReal x y +
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (Q x z * Q.transProb t.toNNReal z y) := by
      have hs1 : Summable (fun z : S ↦ @ite _ (z = x) (Classical.propDecidable _)
          (Q x z * Q.transProb t.toNNReal z y) 0) :=
        (hasSum_ite_eq x (Q x x * Q.transProb t.toNNReal x y)).summable.congr fun z ↦ by
          by_cases hzx : z = x <;> simp [hzx]
      have hs2 : Summable (fun z : S ↦ @ite _ (z = x) (Classical.propDecidable _) 0
          (Q x z * Q.transProb t.toNNReal z y)) := Q.summable_offDiag_mul_transProb t x y
      have heq : (fun z : S ↦ Q x z * Q.transProb t.toNNReal z y) =
          fun z ↦ (@ite _ (z = x) (Classical.propDecidable _)
            (Q x z * Q.transProb t.toNNReal z y) 0) +
            (@ite _ (z = x) (Classical.propDecidable _) 0
              (Q x z * Q.transProb t.toNNReal z y)) := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      conv_lhs => rw [heq]
      rw [Summable.tsum_add hs1 hs2]
      congr 1
      have hcomm :
          (∑' z : S, @ite _ (z = x) (Classical.propDecidable _)
            (Q x z * Q.transProb t.toNNReal z y) 0) =
          ∑' z : S, if x = z then Q x z * Q.transProb t.toNNReal z y else 0 := by
        refine tsum_congr fun z ↦ ?_
        by_cases hzx : z = x
        · simp [hzx]
        · simp [hzx, Ne.symm hzx]
      rw [hcomm, tsum_ite_eq']
    calc Real.exp (-Q.totalRate x * t) * (-Q.totalRate x) * (c + ∫ v in (0 : ℝ)..t, g v) +
            Real.exp (-Q.totalRate x * t) * g t
        = -Q.totalRate x * (Real.exp (-Q.totalRate x * t) * (c + ∫ v in (0 : ℝ)..t, g v)) +
            Real.exp (-Q.totalRate x * t) * g t := by ring
      _ = Q x x * Q.transProb t.toNNReal x y +
            ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
              (Q x z * Q.transProb t.toNNReal z y) := by
          rw [hpt, hmul, Q.diag_eq_neg_totalRate]
      _ = ∑' z : S, Q x z * Q.transProb t.toNNReal z y := hsplit.symm
  rwa [heq_RHS] at hval

/-- Two-sided Kolmogorov backward differential equation at `t > 0`:
`HasDerivAt (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
  (∑' z : S, Q x z * Q.transProb t.toNNReal z y) t`. -/
theorem hasDerivAt_transProb_backward {t : ℝ} (ht : 0 < t) (x y : S) :
    HasDerivAt (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
      (∑' z : S, Q x z * Q.transProb t.toNNReal z y) t :=
  (Q.hasDerivWithinAt_transProb_backward ht.le x y).hasDerivAt (Ici_mem_nhds ht)

end BackwardODE

end QMatrix

end ProbabilityTheory
