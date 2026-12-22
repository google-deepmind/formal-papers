/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovProcess.KolmogorovSemigroup

/-!
# Kolmogorov Forward Equations and Forward Minimality

This module constructs the forward finite-jump transition iterates `Q.transProbForwardStep`,
proves that they coincide term-by-term with the backward iterates `Q.transProbStep` via
commutativity of the backward and forward Volterra integral operators, and derives:

1. **Forward Volterra integral equation** (`Q.transProbENN_forward_integral`):
   $$P_t^{\infty}(x, y) = \delta_{xy} e^{-Q(y) t}
     + \int_0^t \left(\sum_{w \neq y} P_u^{\infty}(x, w) Q(w, y)\right) e^{-Q(y)(t - u)} \, du.$$
2. **Forward minimality** (`Q.transProbENN_minimal_forward`): $P^{\infty}$ is the minimal
   nonnegative measurable solution of the forward Volterra inequality.
3. **Integrated Kolmogorov forward equation** (`Q.transProb_forward_integrated`):
   $$P_t(x, y) - \delta_{xy} = \int_0^t \sum_{w \in S} P_u(x, w) Q(w, y) \, du.$$
4. **Kolmogorov forward differential equation**: under continuity of
   $u \mapsto \sum_{w \in S} P_u(x, w) Q(w, y)$
   (`Q.hasDerivWithinAt_transProb_forward_of_continuousAt`),
   or unconditionally whenever $\sum_{w \in S} Q(w, y) < \infty$
   (`Q.hasDerivWithinAt_transProb_forward_of_summable`) or $\{w : Q(w, y) \neq 0\}$ is finite
   (`Q.hasDerivWithinAt_transProb_forward_of_finite_support`),
   $$\frac{d}{dt} P_t(x, y) = \sum_{w \in S} P_t(x, w) Q(w, y).$$

## References
* W. J. Anderson, *Continuous-Time Markov Chains: An Applications-Oriented Approach*,
  Springer, 1991, Sections 2.2–2.3.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Section 2.8.
* R. Loeffen, P. Patie, J. Wang, *Fluctuation theory of continuous-time skip-free downward
  Markov chains with applications to branching processes with immigration*, arXiv:2208.14425
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace ProbabilityTheory

namespace QMatrix

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The `n`-th forward jump-chain approximation `P_t^{fwd,(n)}(x, y)` to the minimal transition
probabilities of `Q` (paths from `x` to `y` in at most `n` jumps, conditioned on the last jump
into `y`). -/
noncomputable def transProbForwardStep (Q : QMatrix S) : ℕ → ℝ≥0 → S → S → ℝ≥0∞
  | 0, t, x, y =>
      @ite _ (x = y) (Classical.propDecidable _)
        (ENNReal.ofReal (Real.exp (-Q.totalRate y * t))) 0
  | n + 1, t, x, y =>
      @ite _ (x = y) (Classical.propDecidable _)
        (ENNReal.ofReal (Real.exp (-Q.totalRate y * t))) 0 +
        ∫⁻ u in Set.Ioo (0 : ℝ) t,
          (∑' w : S, @ite _ (w = y) (Classical.propDecidable _) 0
            (Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y))) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[simp]
lemma transProbForwardStep_zero (t : ℝ≥0) (x y : S) :
    Q.transProbForwardStep 0 t x y =
      by
        classical
        exact if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) else 0 := by
  conv_lhs => unfold transProbForwardStep

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
lemma transProbForwardStep_succ (n : ℕ) (t : ℝ≥0) (x y : S) :
    Q.transProbForwardStep (n + 1) t x y =
      by
        classical
        exact (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) else 0) +
          ∫⁻ u in Set.Ioo (0 : ℝ) t,
            (∑' w : S, if w = y then 0 else
              Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
  conv_lhs => unfold transProbForwardStep

private noncomputable def backOp (f : ℝ≥0 → S → S → ℝ≥0∞) (t : ℝ≥0) (x y : S) : ℝ≥0∞ :=
  @ite _ (x = y) (Classical.propDecidable _)
    (ENNReal.ofReal (Real.exp (-Q.totalRate x * t))) 0 +
    ∫⁻ u in Set.Ioo (0 : ℝ) t,
      ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
        ∑' w : S, @ite _ (w = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x w) * f (t - u.toNNReal) w y)

private noncomputable def fwdOp (f : ℝ≥0 → S → S → ℝ≥0∞) (t : ℝ≥0) (x y : S) : ℝ≥0∞ :=
  @ite _ (x = y) (Classical.propDecidable _)
    (ENNReal.ofReal (Real.exp (-Q.totalRate y * t))) 0 +
    ∫⁻ u in Set.Ioo (0 : ℝ) t,
      (∑' w : S, @ite _ (w = y) (Classical.propDecidable _) 0
        (f u.toNNReal x w * ENNReal.ofReal (Q w y))) *
        ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma backOp_transProbStep (n : ℕ) :
    backOp Q (Q.transProbStep n) = Q.transProbStep (n + 1) := by
  ext t x y
  classical
  simp [backOp, Q.transProbStep_succ]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma fwdOp_transProbForwardStep (n : ℕ) :
    fwdOp Q (Q.transProbForwardStep n) = Q.transProbForwardStep (n + 1) := by
  ext t x y
  classical
  simp [fwdOp, Q.transProbForwardStep_succ]

private lemma triangle_lintegral_swap {T : ℝ} (hT : 0 ≤ T) {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ u in Set.Ioo (0 : ℝ) T, ∫⁻ v in Set.Ioo (0 : ℝ) (T - u), F (u, u + v)) =
      ∫⁻ s in Set.Ioo (0 : ℝ) T, ∫⁻ u in Set.Ioo (0 : ℝ) s, F (u, s) := by
  have hshift :
      (∫⁻ u in Set.Ioo (0 : ℝ) T, ∫⁻ v in Set.Ioo (0 : ℝ) (T - u), F (u, u + v)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) T, ∫⁻ s in Set.Ioo u T, F (u, s) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hpre : (fun v : ℝ ↦ u + v) ⁻¹' Set.Ioo u T = Set.Ioo (0 : ℝ) (T - u) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro hv <;> constructor <;> linarith [hv.1, hv.2]
    have hmp : MeasurePreserving (fun v : ℝ ↦ u + v) volume volume :=
      measurePreserving_add_left volume u
    have he := hmp.setLIntegral_comp_preimage_emb (Homeomorph.addLeft u).measurableEmbedding
      (fun s ↦ F (u, s)) (Set.Ioo u T)
    rw [hpre] at he
    exact he
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have htri_meas : MeasurableSet tri := measurableSet_lt measurable_fst measurable_snd
  have hlhs :
      (∫⁻ u in Set.Ioo (0 : ℝ) T, ∫⁻ s in Set.Ioo u T, F (u, s)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) T, ∫⁻ s in Set.Ioo (0 : ℝ) T, tri.indicator F (u, s) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hset : Set.Ioi u ∩ Set.Ioo (0 : ℝ) T = Set.Ioo u T := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨hus, ⟨_, hsT⟩⟩ ↦ ⟨hus, hsT⟩, fun ⟨hus, hsT⟩ ↦ ⟨hus, ⟨hu.1.trans hus, hsT⟩⟩⟩
    have hind : (fun s ↦ tri.indicator F (u, s)) =
        (Set.Ioi u).indicator (fun s ↦ F (u, s)) := by
      funext s
      by_cases h : u < s <;> simp [tri, h]
    rw [← hset, ← Measure.restrict_restrict measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi, ← hind]
  have hrhs :
      (∫⁻ s in Set.Ioo (0 : ℝ) T, ∫⁻ u in Set.Ioo (0 : ℝ) s, F (u, s)) =
        ∫⁻ s in Set.Ioo (0 : ℝ) T, ∫⁻ u in Set.Ioo (0 : ℝ) T, tri.indicator F (u, s) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hset : Set.Iio s ∩ Set.Ioo (0 : ℝ) T = Set.Ioo (0 : ℝ) s := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨hus, ⟨hu0, _⟩⟩ ↦ ⟨hu0, hus⟩, fun ⟨hu0, hus⟩ ↦ ⟨hus, ⟨hu0, hus.trans hs.2⟩⟩⟩
    have hind : (fun u ↦ tri.indicator F (u, s)) =
        (Set.Iio s).indicator (fun u ↦ F (u, s)) := by
      funext u
      by_cases h : u < s <;> simp [tri, h]
    rw [← hset, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio, ← hind]
  have _ := hT
  rw [hshift, hlhs, hrhs]
  exact lintegral_lintegral_swap (hF.indicator htri_meas).aemeasurable

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma backOp_fwdOp_comm (f : ℝ≥0 → S → S → ℝ≥0∞)
    (hf_meas : ∀ x y : S, Measurable (fun u : ℝ ↦ f u.toNNReal x y)) :
    backOp Q (fwdOp Q f) = fwdOp Q (backOp Q f) := by
  ext t x y
  classical
  unfold backOp fwdOp
  dsimp only
  have hdiag :
      (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0) =
        if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) else 0 := by
    by_cases hxy : x = y <;> simp [hxy]
  rw [hdiag]
  congr 1
  -- Expand LHS integrand into single-jump and double-jump terms.
  have hlhs_inner :
      (∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
            ((if w = y then
                ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t - u.toNNReal : ℝ≥0) : ℝ)))
              else 0) +
              ∫⁻ v in Set.Ioo (0 : ℝ) ((t - u.toNNReal : ℝ≥0) : ℝ),
                (∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                  ENNReal.ofReal
                    (Real.exp (-Q.totalRate y * (((t - u.toNNReal : ℝ≥0) : ℝ) - v))))) =
      (∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
            (if w = y then
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t - u.toNNReal : ℝ≥0) : ℝ)))
            else 0)) +
      (∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
            ∫⁻ v in Set.Ioo (0 : ℝ) ((t - u.toNNReal : ℝ≥0) : ℝ),
              (∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                ENNReal.ofReal
                  (Real.exp (-Q.totalRate y * (((t - u.toNNReal : ℝ≥0) : ℝ) - v)))) := by
    have hfun :
        (fun u : ℝ ↦
          ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
              ((if w = y then
                  ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t - u.toNNReal : ℝ≥0) : ℝ)))
                else 0) +
                ∫⁻ v in Set.Ioo (0 : ℝ) ((t - u.toNNReal : ℝ≥0) : ℝ),
                  (∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                    ENNReal.ofReal
                      (Real.exp (-Q.totalRate y * (((t - u.toNNReal : ℝ≥0) : ℝ) - v))))) =
        (fun u : ℝ ↦
          ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
              (if w = y then
                ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t - u.toNNReal : ℝ≥0) : ℝ)))
              else 0)) +
        (fun u : ℝ ↦
          ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
              ∫⁻ v in Set.Ioo (0 : ℝ) ((t - u.toNNReal : ℝ≥0) : ℝ),
                (∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                  ENNReal.ofReal
                    (Real.exp (-Q.totalRate y * (((t - u.toNNReal : ℝ≥0) : ℝ) - v)))) := by
      funext u
      dsimp only [Pi.add_apply]
      rw [← mul_add]
      congr 1
      rw [← tsum_add]
      refine tsum_congr fun w ↦ ?_
      by_cases hwx : w = x
      · simp [hwx]
      · simp only [hwx, ↓reduceIte, mul_add]
    rw [hfun]
    refine lintegral_add_left ?_ _
    refine (Measurable.ennreal_ofReal (by fun_prop)).mul ?_
    refine Measurable.tsum fun w ↦ ?_
    by_cases hwx : w = x
    · simp only [hwx, ↓reduceIte]; exact measurable_const
    · simp only [hwx, ↓reduceIte]
      by_cases hwy : w = y
      · simp only [hwy, ↓reduceIte]
        exact measurable_const.mul (Measurable.ennreal_ofReal (by fun_prop))
      · simp [hwy]
  -- Expand RHS integrand into single-jump and double-jump terms.
  have hrhs_inner :
      (∫⁻ s in Set.Ioo (0 : ℝ) t,
        (∑' z : S, if z = y then 0 else
          ((if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s.toNNReal)) else 0) +
            ∫⁻ u in Set.Ioo (0 : ℝ) s.toNNReal,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, if w = x then 0 else
                  ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
            ENNReal.ofReal (Q z y)) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) =
      (∫⁻ s in Set.Ioo (0 : ℝ) t,
        (∑' z : S, if z = y then 0 else
          (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s.toNNReal)) else 0) *
            ENNReal.ofReal (Q z y)) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) +
      (∫⁻ s in Set.Ioo (0 : ℝ) t,
        (∑' z : S, if z = y then 0 else
          (∫⁻ u in Set.Ioo (0 : ℝ) s.toNNReal,
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, if w = x then 0 else
                ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
            ENNReal.ofReal (Q z y)) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) := by
    have hfun :
        (fun s : ℝ ↦
          (∑' z : S, if z = y then 0 else
            ((if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s.toNNReal)) else 0) +
              ∫⁻ u in Set.Ioo (0 : ℝ) s.toNNReal,
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' w : S, if w = x then 0 else
                    ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
              ENNReal.ofReal (Q z y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) =
        (fun s : ℝ ↦
          (∑' z : S, if z = y then 0 else
            (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * s.toNNReal)) else 0) *
              ENNReal.ofReal (Q z y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) +
        (fun s : ℝ ↦
          (∑' z : S, if z = y then 0 else
            (∫⁻ u in Set.Ioo (0 : ℝ) s.toNNReal,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, if w = x then 0 else
                  ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
              ENNReal.ofReal (Q z y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) := by
      funext s
      dsimp only [Pi.add_apply]
      rw [← add_mul]
      congr 1
      rw [← tsum_add]
      refine tsum_congr fun z ↦ ?_
      by_cases hzy : z = y
      · simp [hzy]
      · simp only [hzy, ↓reduceIte, add_mul]
    rw [hfun]
    refine lintegral_add_left ?_ _
    refine Measurable.mul ?_ (Measurable.ennreal_ofReal (by fun_prop))
    refine Measurable.tsum fun z ↦ ?_
    by_cases hzy : z = y
    · simp only [hzy, ↓reduceIte]; exact measurable_const
    · simp only [hzy, ↓reduceIte]
      by_cases hxz : x = z
      · simp only [hxz, ↓reduceIte]
        exact (Measurable.ennreal_ofReal (by fun_prop)).mul measurable_const
      · simp [hxz]
  rw [hlhs_inner, hrhs_inner]
  congr 1
  · -- Match single-jump terms.
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hus : u.toNNReal ≤ t :=
      NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2.le)
    have hsub_coe : ((t - u.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - u := by
      rw [NNReal.coe_sub hus, Real.coe_toNNReal _ hu.1.le]
    have hsu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1.le
    by_cases hxy : x = y
    · subst hxy
      have hl0 : (∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
          (if w = x then ENNReal.ofReal (Real.exp (-Q.totalRate x * (t - u.toNNReal)))
            else 0)) = 0 := by
        have hfun0 : (fun w : S ↦ if w = x then 0 else ENNReal.ofReal (Q x w) *
            (if w = x then ENNReal.ofReal (Real.exp (-Q.totalRate x * (t - u.toNNReal)))
              else 0)) = fun _ ↦ 0 := by
          funext w; by_cases hwx : w = x <;> simp [hwx]
        rw [hfun0, tsum_zero]
      have hr0 : (∑' z : S, if z = x then 0 else
          (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * u.toNNReal)) else 0) *
            ENNReal.ofReal (Q z x)) = 0 := by
        have hfun0 : (fun z : S ↦ if z = x then 0 else
            (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * u.toNNReal)) else 0) *
              ENNReal.ofReal (Q z x)) = fun _ ↦ 0 := by
          funext z
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [hzx, Ne.symm hzx]
        rw [hfun0, tsum_zero]
      simp only [hsub_coe, hsu_coe] at hl0 hr0 ⊢
      rw [hl0, hr0, mul_zero, zero_mul]
    · have hl : (∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
          (if w = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * (t - u.toNNReal)))
            else 0)) =
          ENNReal.ofReal (Q x y) * ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
        have hterm :
            (fun w : S ↦ if w = x then 0 else ENNReal.ofReal (Q x w) *
              (if w = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * (t - u.toNNReal)))
                else 0)) =
            fun w : S ↦ if y = w then
              ENNReal.ofReal (Q x y) * ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))
              else 0 := by
          funext w
          by_cases hwy : w = y
          · subst hwy
            simp [Ne.symm hxy, hsu_coe]
          · simp [hwy, Ne.symm hwy]
        rw [hterm, tsum_ite_eq']
      have hr : (∑' z : S, if z = y then 0 else
          (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * u.toNNReal)) else 0) *
            ENNReal.ofReal (Q z y)) =
          ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) * ENNReal.ofReal (Q x y) := by
        have hterm :
            (fun z : S ↦ if z = y then 0 else
              (if x = z then ENNReal.ofReal (Real.exp (-Q.totalRate x * u.toNNReal)) else 0) *
                ENNReal.ofReal (Q z y)) =
            fun z : S ↦ if x = z then
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) * ENNReal.ofReal (Q x y) else 0 := by
          funext z
          by_cases hxz : x = z
          · subst hxz
            simp [hxy, hsu_coe]
          · simp [hxz]
        rw [hterm, tsum_ite_eq']
      simp only [hsub_coe, hsu_coe] at hl hr ⊢
      rw [hl, hr]
      ring
  · -- Match double-jump terms via Fubini on the triangle `0 < u < s < t`.
    have htsum_eq : ∀ f1 f2 : S → ℝ≥0∞, (∀ a, f1 a = f2 a) → (∑' a, f1 a) = ∑' a, f2 a :=
      fun _ _ h ↦ by simp_rw [h]
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.exp (-Q.totalRate x * p.1)) *
        (∑' w : S, ∑' z : S,
          (if w = x then 0 else ENNReal.ofReal (Q x w)) *
            f (p.2 - p.1).toNNReal w z *
              (if z = y then 0 else ENNReal.ofReal (Q z y))) *
        ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - p.2)))
    have hF_meas : Measurable F := by
      refine ((Measurable.ennreal_ofReal (by fun_prop)).mul ?_).mul
        (Measurable.ennreal_ofReal (by fun_prop))
      refine Measurable.tsum fun w ↦ Measurable.tsum fun z ↦ ?_
      refine (measurable_const.mul ?_).mul measurable_const
      exact (hf_meas w z).comp (measurable_snd.sub measurable_fst)
    have hlhs_tri :
        (∫⁻ u in Set.Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
              ∫⁻ v in Set.Ioo (0 : ℝ) ((t - u.toNNReal : ℝ≥0) : ℝ),
                (∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                  ENNReal.ofReal
                    (Real.exp (-Q.totalRate y * (((t - u.toNNReal : ℝ≥0) : ℝ) - v)))) =
        ∫⁻ u in Set.Ioo (0 : ℝ) (t : ℝ),
          ∫⁻ v in Set.Ioo (0 : ℝ) ((t : ℝ) - u), F (u, u + v) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hus : u.toNNReal ≤ t :=
        NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2.le)
      have hsub_coe : ((t - u.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - u := by
        rw [NNReal.coe_sub hus, Real.coe_toNNReal _ hu.1.le]
      rw [hsub_coe]
      -- Pull `∑' w` and `exp(-Q(x)u)` inside `∫⁻ v`.
      have hpull_w :
          (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
              ∫⁻ v in Set.Ioo (0 : ℝ) ((t : ℝ) - u),
                (∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                  ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u - v)))) =
          ∫⁻ v in Set.Ioo (0 : ℝ) ((t : ℝ) - u), F (u, u + v) := by
        have hm_v : ∀ w : S, Measurable (fun v : ℝ ↦
            (if w = x then 0 else ENNReal.ofReal (Q x w)) *
              ((∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u - v))))) := by
          intro w
          refine measurable_const.mul (Measurable.mul ?_ (Measurable.ennreal_ofReal (by fun_prop)))
          refine Measurable.tsum fun z ↦ ?_
          by_cases hzy : z = y
          · simp only [hzy, ↓reduceIte]; exact measurable_const
          · simp only [hzy, ↓reduceIte]
            exact (hf_meas w z).mul measurable_const
        have h1 :
            (∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
              ∫⁻ v in Set.Ioo (0 : ℝ) ((t : ℝ) - u),
                (∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                  ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u - v)))) =
            ∑' w : S, ∫⁻ v in Set.Ioo (0 : ℝ) ((t : ℝ) - u),
              (if w = x then 0 else ENNReal.ofReal (Q x w)) *
                ((∑' z : S, if z = y then 0 else f v.toNNReal w z * ENNReal.ofReal (Q z y)) *
                  ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u - v)))) := by
          refine htsum_eq _ _ fun w ↦ ?_
          by_cases hwx : w = x
          · simp [hwx]
          · simp only [hwx, ↓reduceIte]
            rw [← lintegral_const_mul]
            refine Measurable.mul ?_ (Measurable.ennreal_ofReal (by fun_prop))
            refine Measurable.tsum fun z ↦ ?_
            by_cases hzy : z = y
            · simp only [hzy, ↓reduceIte]; exact measurable_const
            · simp only [hzy, ↓reduceIte]; exact (hf_meas w z).mul measurable_const
        rw [h1, ← lintegral_tsum (fun w ↦ (hm_v w).aemeasurable), ← lintegral_const_mul]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
          dsimp [F]
          simp only [add_sub_cancel_left]
          have hsub_t : (t : ℝ) - (u + v) = (t : ℝ) - u - v := by ring
          rw [hsub_t, mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
            ← ENNReal.tsum_mul_left]
          refine htsum_eq _ _ fun w ↦ ?_
          congr 1
          rw [← mul_assoc, ← ENNReal.tsum_mul_left]
          congr 1
          refine htsum_eq _ _ fun z ↦ ?_
          by_cases hwx : w = x <;> by_cases hzy : z = y <;> simp [hwx, hzy]; ring
        · exact Measurable.tsum hm_v
      exact hpull_w
    have hrhs_tri :
        (∫⁻ s in Set.Ioo (0 : ℝ) t,
          (∑' z : S, if z = y then 0 else
            (∫⁻ u in Set.Ioo (0 : ℝ) s.toNNReal,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, if w = x then 0 else
                  ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
              ENNReal.ofReal (Q z y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) =
        ∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), ∫⁻ u in Set.Ioo (0 : ℝ) s, F (u, s) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1.le
      rw [hs_coe]
      have hm_u : ∀ z : S, Measurable (fun u : ℝ ↦
          (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' w : S, if w = x then 0 else
              ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
            (if z = y then 0 else ENNReal.ofReal (Q z y))) := by
        intro z
        refine (Measurable.mul (Measurable.ennreal_ofReal (by fun_prop)) ?_).mul measurable_const
        refine Measurable.tsum fun w ↦ ?_
        by_cases hwx : w = x
        · simp only [hwx, ↓reduceIte]; exact measurable_const
        · simp only [hwx, ↓reduceIte]
          exact measurable_const.mul ((hf_meas w z).comp (by fun_prop))
      have h1 :
          (∑' z : S, if z = y then 0 else
            (∫⁻ u in Set.Ioo (0 : ℝ) s,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' w : S, if w = x then 0 else
                  ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
              ENNReal.ofReal (Q z y)) =
          ∑' z : S, ∫⁻ u in Set.Ioo (0 : ℝ) s,
            (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, if w = x then 0 else
                ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
              (if z = y then 0 else ENNReal.ofReal (Q z y)) := by
        refine htsum_eq _ _ fun z ↦ ?_
        by_cases hzy : z = y
        · simp [hzy]
        · simp only [hzy, ↓reduceIte]
          rw [← lintegral_mul_const]
          refine Measurable.mul (Measurable.ennreal_ofReal (by fun_prop)) ?_
          refine Measurable.tsum fun w ↦ ?_
          by_cases hwx : w = x
          · simp only [hwx, ↓reduceIte]; exact measurable_const
          · simp only [hwx, ↓reduceIte]
            exact measurable_const.mul ((hf_meas w z).comp (by fun_prop))
      rw [h1, ← lintegral_tsum (fun z ↦ (hm_u z).aemeasurable),
        ← lintegral_mul_const _ (Measurable.tsum hm_u)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp [F]
      have hus : u.toNNReal ≤ s.toNNReal :=
        NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le, hs_coe]; exact hu.2.le)
      have hsub_nn : s.toNNReal - u.toNNReal = (s - u).toNNReal := by
        ext
        rw [NNReal.coe_sub hus, Real.coe_toNNReal _ hu.1.le, hs_coe,
          Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le)]
      have hexp_pull :
          (∑' z : S,
            (ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ∑' w : S, if w = x then 0 else
                ENNReal.ofReal (Q x w) * f (s.toNNReal - u.toNNReal) w z) *
              (if z = y then 0 else ENNReal.ofReal (Q z y))) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s))) =
          ∑' z : S, ∑' w : S,
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
              ((if w = x then 0 else ENNReal.ofReal (Q x w)) *
                f (s - u).toNNReal w z *
                  (if z = y then 0 else ENNReal.ofReal (Q z y))) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s))) := by
        rw [← ENNReal.tsum_mul_right]
        refine htsum_eq _ _ fun z ↦ ?_
        rw [hsub_nn, mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        refine htsum_eq _ _ fun w ↦ ?_
        by_cases hwx : w = x <;> by_cases hzy : z = y <;> simp [hwx, hzy]; ring
      rw [hexp_pull, tsum_comm]
      symm
      rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine htsum_eq _ _ fun w ↦ ?_
      rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine htsum_eq _ _ fun z ↦ ?_
      ring
    rw [hlhs_tri, hrhs_tri]
    exact triangle_lintegral_swap t.coe_nonneg hF_meas

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma backOp_transProbStep_comm (n : ℕ) :
    backOp Q (Q.transProbStep n) = fwdOp Q (Q.transProbStep n) := by
  induction n with
  | zero =>
      ext t x y
      classical
      dsimp [backOp, fwdOp]
      have hdiag :
          (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0) =
            if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) else 0 := by
        by_cases hxy : x = y <;> simp [hxy]
      rw [hdiag]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hus : u.toNNReal ≤ t :=
        NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2.le)
      have hsub_coe : ((t - u.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - u := by
        rw [NNReal.coe_sub hus, Real.coe_toNNReal _ hu.1.le]
      have hsu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1.le
      by_cases hxy : x = y
      · subst hxy
        have hl0 : (∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
            Q.transProbStep 0 (t - u.toNNReal) w x) = 0 := by
          refine (tsum_congr fun w ↦ ?_).trans tsum_zero
          by_cases hwx : w = x <;> simp [hwx]
        have hr0 : (∑' z : S, if z = x then 0 else
            Q.transProbStep 0 u.toNNReal x z * ENNReal.ofReal (Q z x)) = 0 := by
          refine (tsum_congr fun z ↦ ?_).trans tsum_zero
          by_cases hzx : z = x
          · simp [hzx]
          · simp [hzx, Ne.symm hzx]
        simp [hl0, hr0]
      · have hl : (∑' w : S, if w = x then 0 else ENNReal.ofReal (Q x w) *
            Q.transProbStep 0 (t - u.toNNReal) w y) =
            ENNReal.ofReal (Q x y) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
          have hterm :
              (fun w : S ↦ if w = x then 0 else ENNReal.ofReal (Q x w) *
                Q.transProbStep 0 (t - u.toNNReal) w y) =
              fun w : S ↦ if y = w then
                ENNReal.ofReal (Q x y) *
                  ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))
                else 0 := by
            funext w
            by_cases hwy : w = y
            · subst hwy
              simp [Ne.symm hxy, hsub_coe]
            · simp [hwy, Ne.symm hwy]
          rw [hterm, tsum_ite_eq']
        have hr : (∑' z : S, if z = y then 0 else
            Q.transProbStep 0 u.toNNReal x z * ENNReal.ofReal (Q z y)) =
            ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) * ENNReal.ofReal (Q x y) := by
          have hterm :
              (fun z : S ↦ if z = y then 0 else
                Q.transProbStep 0 u.toNNReal x z * ENNReal.ofReal (Q z y)) =
              fun z : S ↦ if x = z then
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) * ENNReal.ofReal (Q x y) else 0 := by
            funext z
            by_cases hxz : x = z
            · subst hxz
              simp [hxy, hsu_coe]
            · simp [hxz]
          rw [hterm, tsum_ite_eq']
        rw [hl, hr]
        ring
  | succ n ih =>
      calc backOp Q (Q.transProbStep (n + 1))
          = backOp Q (backOp Q (Q.transProbStep n)) := by rw [backOp_transProbStep Q n]
        _ = backOp Q (fwdOp Q (Q.transProbStep n)) := by rw [ih]
        _ = fwdOp Q (backOp Q (Q.transProbStep n)) :=
            backOp_fwdOp_comm Q _ (Q.measurable_transProbStep_real n)
        _ = fwdOp Q (Q.transProbStep (n + 1)) := by rw [backOp_transProbStep Q n]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The `n`-th forward jump-chain iterate coincides identically with the `n`-th backward iterate. -/
theorem transProbForwardStep_eq_transProbStep (n : ℕ) (t : ℝ≥0) (x y : S) :
    Q.transProbForwardStep n t x y = Q.transProbStep n t x y := by
  have hfun : Q.transProbForwardStep n = Q.transProbStep n := by
    induction n with
    | zero =>
        ext s a b
        classical
        by_cases hab : a = b <;> simp [hab]
    | succ n ih =>
        rw [← fwdOp_transProbForwardStep Q n, ih, ← backOp_transProbStep_comm Q n,
          backOp_transProbStep Q n]
  exact congrFun (congrFun (congrFun hfun t) x) y

/-- The minimal transition probabilities equal the supremum of the forward iterates. -/
theorem transProbENN_eq_iSup_transProbForwardStep (t : ℝ≥0) (x y : S) :
    Q.transProbENN t x y = ⨆ n : ℕ, Q.transProbForwardStep n t x y := by
  simp_rw [Q.transProbForwardStep_eq_transProbStep]
  exact Q.transProbENN_eq_iSup_transProbStep t x y

/-- **Kolmogorov forward Volterra integral equation** for the minimal transition probabilities
in `ℝ≥0∞`. -/
theorem transProbENN_forward_integral (t : ℝ≥0) (x y : S) :
    Q.transProbENN t x y =
      by
        classical
        exact (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) else 0) +
          ∫⁻ u in Set.Ioo (0 : ℝ) t,
            (∑' w : S, if w = y then 0 else
              Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
  classical
  have hm : ∀ n : ℕ, Measurable (fun u : ℝ ↦
      (∑' w : S, if w = y then 0 else
        Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y)) *
        ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) := by
    intro n
    refine Measurable.mul ?_ (Measurable.ennreal_ofReal (by fun_prop))
    refine Measurable.tsum fun w ↦ ?_
    by_cases hwy : w = y
    · simp only [hwy, ↓reduceIte]; exact measurable_const
    · simp only [hwy, ↓reduceIte]
      have hm_step : Measurable (fun u : ℝ ↦ Q.transProbForwardStep n u.toNNReal x w) := by
        have heq : (fun u : ℝ ↦ Q.transProbForwardStep n u.toNNReal x w) =
            fun u : ℝ ↦ Q.transProbStep n u.toNNReal x w := by
          funext u; exact Q.transProbForwardStep_eq_transProbStep n u.toNNReal x w
        rw [heq]
        exact Q.measurable_transProbStep_real n x w
      exact hm_step.mul measurable_const
  have hmono_step : ∀ {m n : ℕ} (hmn : m ≤ n) (s : ℝ≥0) (a b : S),
      Q.transProbForwardStep m s a b ≤ Q.transProbForwardStep n s a b := by
    intro m n hmn s a b
    rw [Q.transProbForwardStep_eq_transProbStep, Q.transProbForwardStep_eq_transProbStep]
    exact Q.transProbStep_mono s a b hmn
  have hmono : Monotone (fun n : ℕ ↦ fun u : ℝ ↦
      (∑' w : S, if w = y then 0 else
        Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y)) *
        ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) := by
    intro m n hmn u
    dsimp only
    refine mul_le_mul_left (tsum_le_tsum fun w ↦ ?_) _
    by_cases hwy : w = y
    · simp [hwy]
    · simp only [hwy, ↓reduceIte]
      exact mul_le_mul_left (hmono_step hmn u.toNNReal x w) _
  have hsup :
      (⨆ n : ℕ, fun u : ℝ ↦
        (∑' w : S, if w = y then 0 else
          Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y)) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) =
      fun u : ℝ ↦
        (∑' w : S, if w = y then 0 else
          Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
    funext u
    rw [iSup_apply, ← ENNReal.iSup_mul]
    congr 1
    have hsum_sup :
        (⨆ n : ℕ, ∑' w : S, if w = y then 0 else
          Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y)) =
        ∑' w : S, ⨆ n : ℕ, if w = y then 0 else
          Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y) := by
      let mS : MeasurableSpace S := ⊤
      simp_rw [← @lintegral_count S mS]
      refine (lintegral_iSup (μ := @Measure.count S mS)
        (fun _ _ _ ↦ trivial)
        (fun m n hmn w ↦ ?_)).symm
      by_cases hwy : w = y
      · simp [hwy]
      · simp only [hwy, ↓reduceIte]
        exact mul_le_mul_left (hmono_step hmn u.toNNReal x w) _
    rw [hsum_sup]
    refine tsum_congr fun w ↦ ?_
    by_cases hwy : w = y
    · simp [hwy]
    · simp only [hwy, ↓reduceIte, ENNReal.iSup_mul, Q.transProbENN_eq_iSup_transProbForwardStep]
  have hshift : Q.transProbENN t x y = ⨆ n : ℕ, Q.transProbForwardStep (n + 1) t x y := by
    rw [Q.transProbENN_eq_iSup_transProbForwardStep]
    refine le_antisymm (iSup_le fun n ↦ ?_)
      (iSup_le fun n ↦ le_iSup (fun k ↦ Q.transProbForwardStep k t x y) (n + 1))
    cases n with
    | zero =>
        refine (hmono_step (Nat.zero_le 1) t x y).trans ?_
        exact le_iSup (fun k ↦ Q.transProbForwardStep (k + 1) t x y) 0
    | succ n => exact le_iSup (fun k ↦ Q.transProbForwardStep (k + 1) t x y) n
  rw [hshift]
  simp_rw [transProbForwardStep_succ]
  rw [← ENNReal.add_iSup]
  congr 1
  calc (⨆ n : ℕ, ∫⁻ a in Set.Ioo (0 : ℝ) t,
          (∑' w : S, if w = y then 0 else
            Q.transProbForwardStep n a.toNNReal x w * ENNReal.ofReal (Q w y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - a))))
      = ∫⁻ a in Set.Ioo (0 : ℝ) t,
          ⨆ n : ℕ, (∑' w : S, if w = y then 0 else
            Q.transProbForwardStep n a.toNNReal x w * ENNReal.ofReal (Q w y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - a))) :=
        (lintegral_iSup hm hmono).symm
    _ = ∫⁻ a in Set.Ioo (0 : ℝ) t,
          (⨆ n : ℕ, fun u : ℝ ↦
            (∑' w : S, if w = y then 0 else
              Q.transProbForwardStep n u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) a := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun a _ ↦ ?_
        rw [iSup_apply]
    _ = ∫⁻ a in Set.Ioo (0 : ℝ) t,
          (∑' w : S, if w = y then 0 else
            Q.transProbENN a.toNNReal x w * ENNReal.ofReal (Q w y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - a))) := by
        rw [hsup]

/-- **Forward minimality**: `Q.transProbENN` is the minimal nonnegative solution
of the forward Volterra integral inequality. -/
theorem transProbENN_minimal_forward (u : ℝ≥0 → S → S → ℝ≥0∞)
    (hu : ∀ (t : ℝ≥0) (x y : S),
      (by
        classical
        exact (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) else 0) +
          ∫⁻ s in Set.Ioo (0 : ℝ) t,
            (∑' w : S, if w = y then 0 else u s.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - s)))) ≤ u t x y)
    (t : ℝ≥0) (x y : S) :
    Q.transProbENN t x y ≤ u t x y := by
  classical
  rw [Q.transProbENN_eq_iSup_transProbForwardStep]
  refine iSup_le fun n ↦ ?_
  induction n generalizing t x y with
  | zero =>
      refine le_trans ?_ (hu t x y)
      simp
  | succ n ih =>
      refine le_trans ?_ (hu t x y)
      rw [transProbForwardStep_succ]
      refine add_le_add_right (setLIntegral_mono' measurableSet_Ioo fun s _ ↦ ?_) _
      refine mul_le_mul_left (tsum_le_tsum fun w ↦ ?_) _
      by_cases hwy : w = y
      · simp [hwy]
      · simp only [hwy, ↓reduceIte]
        exact mul_le_mul_left (ih s.toNNReal x w) _

/-- Integrability of the off-diagonal forward sum `u ↦ ∑'_{w ≠ y} P_u(x, w) Q(w, y)` on
`Set.Ioc 0 t` for every `t ≥ 0`. -/
theorem integrableOn_offDiag_transProb_mul_Q [DecidableEq S] (t : ℝ≥0) (x y : S) :
    IntegrableOn
      (fun u : ℝ ↦ ∑' w : S, if w = y then 0 else Q.transProb u.toNNReal x w * Q w y)
      (Set.Ioc (0 : ℝ) t) := by
  classical
  have hfin_int :
      (∫⁻ u in Set.Ioo (0 : ℝ) t,
        (∑' w : S, if w = y then 0 else
          Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) < ⊤ := by
    have heq := Q.transProbENN_forward_integral t x y
    have hle1 : Q.transProbENN t x y ≤ 1 := Q.transProbENN_le_one t x y
    have hpart :
        (∫⁻ u in Set.Ioo (0 : ℝ) t,
          (∑' w : S, if w = y then 0 else
            Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) ≤ Q.transProbENN t x y := by
      rw [heq]
      refine le_add_left (setLIntegral_mono' measurableSet_Ioo fun u _ ↦ ?_)
      exact mul_le_mul_left (tsum_le_tsum fun w ↦ by by_cases hwy : w = y <;> simp [hwy]) _
    exact (hpart.trans hle1).trans_lt ENNReal.one_lt_top
  have hc_pos : 0 < ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hc_ne_top : ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdom :
      ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) *
        (∫⁻ u in Set.Ioo (0 : ℝ) t,
          ∑' w : S, if w = y then 0 else
            Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) ≤
      ∫⁻ u in Set.Ioo (0 : ℝ) t,
        (∑' w : S, if w = y then 0 else
          Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
          ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
    rw [← lintegral_const_mul']
    · refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ ?_)
      rw [mul_comm]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        have htr := Q.totalRate_nonneg y
        nlinarith [hu.1, hu.2]))) _
    · exact hc_ne_top
  have hfin_sum_int :
      (∫⁻ u in Set.Ioo (0 : ℝ) t,
        ∑' w : S, if w = y then 0 else
          Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_pos.ne'] at hdom
    exact absurd hdom (not_le.mpr hfin_int)
  -- Almost everywhere on `Ioo 0 t`, the inner `tsum` is `< ⊤`.
  have hae_fin : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) t),
      (∑' w : S, if w = y then 0 else
        Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) ≠ ⊤ := by
    refine (ae_lt_top ?_ hfin_sum_int.ne).mono fun _ h ↦ h.ne
    refine Measurable.tsum fun w ↦ ?_
    by_cases hwy : w = y
    · simp only [hwy, ↓reduceIte]; exact measurable_const
    · simp only [hwy, ↓reduceIte]
      exact (Q.measurable_transProbENN_real x w).mul measurable_const
  -- Compare `ENNReal.ofReal (g u)` with the `ENNReal` `tsum` on `Ioo 0 t`.
  have hae_eq :
      (fun u : ℝ ↦ ENNReal.ofReal (∑' w : S, if w = y then 0 else
        Q.transProb u.toNNReal x w * Q w y)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t)]
      (fun u : ℝ ↦ ∑' w : S, if w = y then 0 else
        Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) := by
    filter_upwards [hae_fin] with u hu
    have hsum_enn : Summable (fun w : S ↦ (if w = y then (0 : ℝ≥0∞) else
        Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)).toReal) :=
      ENNReal.summable_toReal hu
    have hsum_real : Summable (fun w : S ↦ if w = y then (0 : ℝ) else
        Q.transProb u.toNNReal x w * Q w y) := by
      refine hsum_enn.congr fun w ↦ ?_
      by_cases hwy : w = y
      · simp [hwy]
      · simp [hwy, Q.transProb_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Q.nonneg_of_ne hwy)]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun w ↦ by
      by_cases hwy : w = y
      · simp [hwy]
      · simp only [hwy, ↓reduceIte]
        exact mul_nonneg (Q.transProb_nonneg u.toNNReal x w) (Q.nonneg_of_ne hwy)) hsum_real]
    refine tsum_congr fun w ↦ ?_
    by_cases hwy : w = y
    · simp [hwy]
    · simp [hwy, ENNReal.ofReal_mul (Q.transProb_nonneg u.toNNReal x w), Q.ofReal_transProb]
  have hae_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ ∑' w : S, if w = y then 0 else Q.transProb u.toNNReal x w * Q w y)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.tsum fun w ↦ ?_
    by_cases hwy : w = y
    · simp only [hwy, ↓reduceIte]; exact measurable_const
    · simp only [hwy, ↓reduceIte]
      exact (Q.measurable_transProb_real x w).mul measurable_const
  refine ⟨hae_meas, ?_⟩
  have hcongr_set : volume.restrict (Set.Ioc (0 : ℝ) t) = volume.restrict (Set.Ioo (0 : ℝ) t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hcongr_set, hasFiniteIntegral_iff_ofReal]
  · rw [lintegral_congr_ae hae_eq]
    exact hfin_sum_int
  · refine .of_forall fun u ↦ tsum_nonneg fun w ↦ ?_
    by_cases hwy : w = y
    · simp [hwy]
    · simp only [hwy, ↓reduceIte]
      exact mul_nonneg (Q.transProb_nonneg u.toNNReal x w) (Q.nonneg_of_ne hwy)

/-- **Integrated Kolmogorov forward equation**: for all `t ≥ 0` and `x, y ∈ S`,
`Q.transProb t x y - δ_{xy} = ∫_{u ∈ (0, t)} ∑'_{w ∈ S} Q.transProb u x w * Q w y`. -/
theorem transProb_forward_integrated (t : ℝ≥0) (x y : S) :
    Q.transProb t x y - (by classical exact if x = y then 1 else 0) =
      ∫ u in (0 : ℝ)..(t : ℝ),
        by
          classical
          exact ∑' w : S, Q.transProb u.toNNReal x w * Q w y := by
  classical
  -- Step 1: Real Volterra forward representation on `t : ℝ≥0`.
  have hreal_volterra : ∀ s : ℝ≥0,
      Q.transProb s x y =
        (if x = y then Real.exp (-Q.totalRate y * s) else 0) +
          ∫ u in (0 : ℝ)..(s : ℝ),
            (∑' w : S, if w = y then 0 else Q.transProb u.toNNReal x w * Q w y) *
              Real.exp (-Q.totalRate y * ((s : ℝ) - u)) := by
    intro s
    have hvol := Q.transProbENN_forward_integral s x y
    have hfin_lhs : Q.transProbENN s x y ≠ ⊤ :=
      ((Q.transProbENN_le_one s x y).trans_lt ENNReal.one_lt_top).ne
    have hfin_int :
        (∫⁻ u in Set.Ioo (0 : ℝ) s,
          (∑' w : S, if w = y then 0 else
            Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((s : ℝ) - u)))) ≠ ⊤ := by
      have hle :
          (∫⁻ u in Set.Ioo (0 : ℝ) s,
            (∑' w : S, if w = y then 0 else
              Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal
                (Real.exp (-Q.totalRate y * ((s : ℝ) - u)))) ≤ Q.transProbENN s x y := by
        rw [hvol]; exact le_add_of_nonneg_left zero_le
      exact (hle.trans_lt (lt_top_iff_ne_top.mpr hfin_lhs)).ne
    have hfin_d : (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate y * s)) else 0) ≠ ⊤ := by
      by_cases hxy : x = y <;> simp [hxy]
    rw [Q.transProb_def, hvol, ENNReal.toReal_add hfin_d hfin_int]
    congr 1
    · by_cases hxy : x = y <;> simp [hxy, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    · rw [intervalIntegral.integral_of_le s.coe_nonneg, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hae_fin : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) s),
          (∑' w : S, if w = y then 0 else
            Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((s : ℝ) - u))) ≠ ⊤ :=
        (ae_lt_top (by
          refine Measurable.mul ?_ (Measurable.ennreal_ofReal (by fun_prop))
          refine Measurable.tsum fun w ↦ ?_
          by_cases hwy : w = y
          · simp only [hwy, ↓reduceIte]; exact measurable_const
          · simp only [hwy, ↓reduceIte]
            exact (Q.measurable_transProbENN_real x w).mul measurable_const) hfin_int).mono
          fun _ h ↦ h.ne
      have hae_ofReal :
          (fun u : ℝ ↦ ENNReal.ofReal
            ((∑' w : S, if w = y then 0 else Q.transProb u.toNNReal x w * Q w y) *
              Real.exp (-Q.totalRate y * ((s : ℝ) - u)))) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) s)]
          (fun u : ℝ ↦
            (∑' w : S, if w = y then 0 else
              Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((s : ℝ) - u)))) := by
        filter_upwards [hae_fin] with u hu
        have hpos_exp : ENNReal.ofReal (Real.exp (-Q.totalRate y * ((s : ℝ) - u))) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        have hsum_ne_top :
            (∑' w : S, if w = y then 0 else
              Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) ≠ ⊤ := by
          intro htop
          rw [htop, ENNReal.top_mul hpos_exp] at hu
          exact hu rfl
        have hsum_enn : Summable (fun w : S ↦ (if w = y then (0 : ℝ≥0∞) else
            Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)).toReal) :=
          ENNReal.summable_toReal hsum_ne_top
        have hsum_real : Summable (fun w : S ↦ if w = y then (0 : ℝ) else
            Q.transProb u.toNNReal x w * Q w y) := by
          refine hsum_enn.congr fun w ↦ ?_
          by_cases hwy : w = y
          · simp [hwy]
          · simp [hwy, Q.transProb_def, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (Q.nonneg_of_ne hwy)]
        have hg_nonneg : 0 ≤ ∑' w : S, if w = y then 0 else Q.transProb u.toNNReal x w * Q w y := by
          refine tsum_nonneg fun w ↦ ?_
          by_cases hwy : w = y
          · simp [hwy]
          · simp only [hwy, ↓reduceIte]
            exact mul_nonneg (Q.transProb_nonneg u.toNNReal x w) (Q.nonneg_of_ne hwy)
        rw [ENNReal.ofReal_mul hg_nonneg,
          ENNReal.ofReal_tsum_of_nonneg (fun w ↦ by
            by_cases hwy : w = y
            · simp [hwy]
            · simp only [hwy, ↓reduceIte]
              exact mul_nonneg (Q.transProb_nonneg u.toNNReal x w) (Q.nonneg_of_ne hwy)) hsum_real]
        congr 1
        refine tsum_congr fun w ↦ ?_
        by_cases hwy : w = y
        · simp [hwy]
        · simp [hwy, ENNReal.ofReal_mul (Q.transProb_nonneg u.toNNReal x w), Q.ofReal_transProb]
      have hnonneg : ∀ u : ℝ,
          0 ≤ (∑' w : S, if w = y then 0 else Q.transProb u.toNNReal x w * Q w y) *
            Real.exp (-Q.totalRate y * ((s : ℝ) - u)) := fun u ↦ by
        refine mul_nonneg (tsum_nonneg fun w ↦ ?_) (Real.exp_nonneg _)
        by_cases hwy : w = y
        · simp [hwy]
        · simp only [hwy, ↓reduceIte]
          exact mul_nonneg (Q.transProb_nonneg u.toNNReal x w) (Q.nonneg_of_ne hwy)
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnonneg)
        (by
          refine (Measurable.mul ?_ (by fun_prop)).aestronglyMeasurable
          refine Measurable.tsum fun w ↦ ?_
          by_cases hwy : w = y
          · simp only [hwy, ↓reduceIte]; exact measurable_const
          · simp only [hwy, ↓reduceIte]
            exact (Q.measurable_transProb_real x w).mul measurable_const)]
      rw [lintegral_congr_ae hae_ofReal]
  -- Step 2: Integrate `Q(y) * P_s(x, y)` on `s ∈ (0, t)` and exchange integrals via Fubini.
  let g : ℝ → ℝ := fun u ↦ ∑' w : S, if w = y then 0 else Q.transProb u.toNNReal x w * Q w y
  have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) t) := Q.integrableOn_offDiag_transProb_mul_Q t x y
  have hg_nonneg : ∀ u : ℝ, 0 ≤ g u := fun u ↦ tsum_nonneg fun w ↦ by
    by_cases hwy : w = y
    · simp [hwy]
    · simp only [hwy, ↓reduceIte]
      exact mul_nonneg (Q.transProb_nonneg u.toNNReal x w) (Q.nonneg_of_ne hwy)
  have hcont_P_real : Continuous (fun u : ℝ ↦ Q.transProb u.toNNReal x y) :=
    (Q.continuous_transProb x y).comp continuous_real_toNNReal
  have hint_Q :
      (∫ s in (0 : ℝ)..(t : ℝ), Q.totalRate y * Q.transProb s.toNNReal x y) =
        (if x = y then 1 else 0) + (∫ u in (0 : ℝ)..(t : ℝ), g u) - Q.transProb t x y := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsub_s : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        Q.totalRate y * Q.transProb s.toNNReal x y =
          (if x = y then Q.totalRate y * Real.exp (-Q.totalRate y * s) else 0) +
            ∫ u in Set.Ioo (0 : ℝ) s,
              Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u))) := by
      intro s hs
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1.le
      rw [hreal_volterra s.toNNReal, hsc, mul_add]
      congr 1
      · by_cases hxy : x = y <;> simp [hxy]
      · rw [intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hsub_s]
    -- Split the sum of two integrable functions on `Set.Ioo 0 t`.
    have hint1 : IntegrableOn
        (fun s : ℝ ↦ if x = y then Q.totalRate y * Real.exp (-Q.totalRate y * s) else 0)
        (Set.Ioo (0 : ℝ) t) := by
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
      · simp only [hxy, ↓reduceIte]; exact integrableOn_zero
    have hint2 : IntegrableOn
        (fun s : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) s,
          Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u))))
        (Set.Ioo (0 : ℝ) t) := by
      have hint_tot : IntegrableOn (fun s : ℝ ↦ Q.totalRate y * Q.transProb s.toNNReal x y)
          (Set.Ioo (0 : ℝ) t) :=
        ((Continuous.integrableOn_Icc (continuous_const.mul hcont_P_real)).mono_set
          Set.Ioo_subset_Icc_self)
      have heq_sub :
          (fun s : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) s,
            Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u)))) =ᵐ[volume.restrict
              (Set.Ioo (0 : ℝ) t)]
          (fun s : ℝ ↦ Q.totalRate y * Q.transProb s.toNNReal x y -
            (if x = y then Q.totalRate y * Real.exp (-Q.totalRate y * s) else 0)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [hsub_s s hs]
        ring
      exact (hint_tot.sub hint1).congr_fun_ae heq_sub.symm
    rw [integral_add hint1 hint2]
    -- Evaluate first integral `∫_0^t Q(y) e^{-Q(y)s} ds = 1 - e^{-Q(y)t}`.
    have hval1 :
        (∫ s in Set.Ioo (0 : ℝ) t,
          if x = y then Q.totalRate y * Real.exp (-Q.totalRate y * s) else 0) =
          if x = y then 1 - Real.exp (-Q.totalRate y * t) else 0 := by
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le t.coe_nonneg]
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun r : ℝ ↦ -Real.exp (-Q.totalRate y * r))
              (Q.totalRate y * Real.exp (-Q.totalRate y * s)) s := by
          intro s _
          have hd : HasDerivAt (fun r : ℝ ↦ -Q.totalRate y * r) (-Q.totalRate y) s := by
            simpa using (hasDerivAt_id s).const_mul (-Q.totalRate y)
          have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-Q.totalRate y * r))
              (Real.exp (-Q.totalRate y * s) * (-Q.totalRate y)) s :=
            (Real.hasDerivAt_exp _).comp s hd
          convert hexp.neg using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp [sub_eq_add_neg, add_comm]
      · simp [hxy]
    -- Evaluate double integral via Tonelli (`ofReal`) on `0 < u < s < t`.
    have hval2 :
        (∫ s in Set.Ioo (0 : ℝ) t, ∫ u in Set.Ioo (0 : ℝ) s,
          Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u)))) =
        (∫ u in (0 : ℝ)..(t : ℝ), g u) -
          ∫ u in (0 : ℝ)..(t : ℝ), g u * Real.exp (-Q.totalRate y * ((t : ℝ) - u)) := by
      let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (Q.totalRate y * (g p.1 * Real.exp (-Q.totalRate y * (p.2 - p.1))))
      have hH_meas : Measurable H := by
        refine Measurable.ennreal_ofReal (measurable_const.mul (Measurable.mul ?_ (by fun_prop)))
        refine Measurable.tsum fun w ↦ ?_
        by_cases hwy : w = y
        · simp only [hwy, ↓reduceIte]; exact measurable_const
        · simp only [hwy, ↓reduceIte]
          have hm_w : Measurable (fun p : ℝ × ℝ ↦ Q.transProb p.1.toNNReal x w) :=
            (Q.measurable_transProb_real x w).comp measurable_fst
          exact hm_w.mul measurable_const
      have hg_Icc : IntegrableOn g (Set.Icc (0 : ℝ) t) := by
        unfold IntegrableOn
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        exact hg_int
      have hinner_enn : ∀ s ∈ Set.Ioo (0 : ℝ) t,
          ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) s,
            Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u)))) =
          ∫⁻ u in Set.Ioo (0 : ℝ) s, H (u, s) := by
        intro s hs
        refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun u ↦
          mul_nonneg (Q.totalRate_nonneg y) (mul_nonneg (hg_nonneg u) (Real.exp_nonneg _)))
        have hg_sub_Icc : IntegrableOn g (Set.Icc (0 : ℝ) s) :=
          hg_Icc.mono_set (Set.Icc_subset_Icc_right hs.2.le)
        have hcont_exp : ContinuousOn (fun u : ℝ ↦ Real.exp (-Q.totalRate y * (s - u)))
            (Set.Icc (0 : ℝ) s) := Continuous.continuousOn (by fun_prop)
        exact ((IntegrableOn.mul_continuousOn (hg_sub_Icc.const_mul (Q.totalRate y))
          hcont_exp isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun u _ ↦ mul_assoc _ _ _) measurableSet_Ioo
      have houter_enn :
          ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) t, ∫ u in Set.Ioo (0 : ℝ) s,
            Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u)))) =
          ∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), ∫⁻ u in Set.Ioo (0 : ℝ) s, H (u, s) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint2 (.of_forall fun s ↦ integral_nonneg fun u ↦
          mul_nonneg (Q.totalRate_nonneg y) (mul_nonneg (hg_nonneg u) (Real.exp_nonneg _)))]
        exact setLIntegral_congr_fun measurableSet_Ioo hinner_enn
      -- Swap `∫⁻ s` and `∫⁻ u` using `triangle_lintegral_swap`.
      have hswap_enn :
          (∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), ∫⁻ u in Set.Ioo (0 : ℝ) s, H (u, s)) =
          ∫⁻ u in Set.Ioo (0 : ℝ) (t : ℝ),
            ∫⁻ v in Set.Ioo (0 : ℝ) ((t : ℝ) - u), H (u, u + v) :=
        (triangle_lintegral_swap t.coe_nonneg hH_meas).symm
      have hinner_u : ∀ u ∈ Set.Ioo (0 : ℝ) (t : ℝ),
          (∫⁻ v in Set.Ioo (0 : ℝ) ((t : ℝ) - u), H (u, u + v)) =
          ENNReal.ofReal (g u * (1 - Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) := by
        intro u hu
        have hpos_tu : 0 ≤ (t : ℝ) - u := sub_nonneg.mpr hu.2.le
        have hderiv_v : ∀ v ∈ Set.uIcc (0 : ℝ) ((t : ℝ) - u),
            HasDerivAt (fun r : ℝ ↦ g u * (-Real.exp (-Q.totalRate y * r)))
              (Q.totalRate y * (g u * Real.exp (-Q.totalRate y * v))) v := by
          intro v _
          have hd : HasDerivAt (fun r : ℝ ↦ -Q.totalRate y * r) (-Q.totalRate y) v := by
            simpa using (hasDerivAt_id v).const_mul (-Q.totalRate y)
          have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-Q.totalRate y * r))
              (Real.exp (-Q.totalRate y * v) * (-Q.totalRate y)) v :=
            (Real.hasDerivAt_exp _).comp v hd
          convert hexp.neg.const_mul (g u) using 1
          ring
        have hint_v :
            (∫ v in (0 : ℝ)..((t : ℝ) - u),
              Q.totalRate y * (g u * Real.exp (-Q.totalRate y * v))) =
            g u * (1 - Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          simp; ring
        have hint_v_Ioo : IntegrableOn
            (fun v : ℝ ↦ Q.totalRate y * (g u * Real.exp (-Q.totalRate y * v)))
            (Set.Ioo (0 : ℝ) ((t : ℝ) - u)) :=
          (Continuous.integrableOn_Icc (a := 0) (b := (t : ℝ) - u) (by fun_prop)).mono_set
            Set.Ioo_subset_Icc_self
        rw [← hint_v, intervalIntegral.integral_of_le hpos_tu,
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hint_v_Ioo
            (.of_forall fun v ↦ mul_nonneg (Q.totalRate_nonneg y)
              (mul_nonneg (hg_nonneg u) (Real.exp_nonneg _)))]
        refine setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
        dsimp [H]
        simp only [add_sub_cancel_left]
      have hg_int_Ioo : IntegrableOn g (Set.Ioo (0 : ℝ) t) := by
        unfold IntegrableOn
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hg_int
      have hg_exp_int : IntegrableOn
          (fun u : ℝ ↦ g u * Real.exp (-Q.totalRate y * ((t : ℝ) - u))) (Set.Ioo (0 : ℝ) t) := by
        have hcont_exp : ContinuousOn (fun u : ℝ ↦ Real.exp (-Q.totalRate y * ((t : ℝ) - u)))
            (Set.Icc (0 : ℝ) t) := Continuous.continuousOn (by fun_prop)
        exact (IntegrableOn.mul_continuousOn hg_Icc hcont_exp isCompact_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have htot_real :
          (∫ u in Set.Ioo (0 : ℝ) (t : ℝ),
            g u * (1 - Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) =
          (∫ u in (0 : ℝ)..(t : ℝ), g u) -
            ∫ u in (0 : ℝ)..(t : ℝ), g u * Real.exp (-Q.totalRate y * ((t : ℝ) - u)) := by
        have hsub_fn :
            (fun u : ℝ ↦ g u * (1 - Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) =
            fun u : ℝ ↦ g u - g u * Real.exp (-Q.totalRate y * ((t : ℝ) - u)) := by
          funext u; ring
        rw [hsub_fn, integral_sub hg_int_Ioo hg_exp_int,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le t.coe_nonneg,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le t.coe_nonneg]
      have hnonneg_u : ∀ u ∈ Set.Ioo (0 : ℝ) (t : ℝ),
          0 ≤ g u * (1 - Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
        intro u hu
        refine mul_nonneg (hg_nonneg u) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_))
        have htr := Q.totalRate_nonneg y
        nlinarith [hu.2]
      have hlhs_nonneg : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) t, ∫ u in Set.Ioo (0 : ℝ) s,
          Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u))) :=
        integral_nonneg fun s ↦ integral_nonneg fun u ↦
          mul_nonneg (Q.totalRate_nonneg y) (mul_nonneg (hg_nonneg u) (Real.exp_nonneg _))
      have hrhs_nonneg : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) (t : ℝ),
          g u * (1 - Real.exp (-Q.totalRate y * ((t : ℝ) - u))) :=
        setIntegral_nonneg measurableSet_Ioo hnonneg_u
      have heq_ofReal :
          ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) t, ∫ u in Set.Ioo (0 : ℝ) s,
            Q.totalRate y * (g u * Real.exp (-Q.totalRate y * (s - u)))) =
          ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) (t : ℝ),
            g u * (1 - Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) := by
        rw [houter_enn, hswap_enn, setLIntegral_congr_fun measurableSet_Ioo hinner_u,
          ← ofReal_integral_eq_lintegral_ofReal (hg_int_Ioo.sub hg_exp_int |>.congr_fun
            (fun u _ ↦ by dsimp; ring) measurableSet_Ioo)
            ((ae_restrict_mem measurableSet_Ioo).mono hnonneg_u)]
      rw [← htot_real]
      exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nonneg hrhs_nonneg).mp heq_ofReal
    rw [hval1, hval2]
    have hvol_t := hreal_volterra t
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte] at hvol_t ⊢
      linarith
    · simp only [hxy, ↓reduceIte] at hvol_t ⊢
      linarith
  -- Step 3: Split `∑' w, P_u(x, w) Q(w, y) = g u - Q(y) * P_u(x, y)` a.e. on `Set.Ioc 0 t`.
  have hae_fin_Ioc : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) t),
      (∑' w : S, if w = y then 0 else
        Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) ≠ ⊤ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_lt_top ?_ (by
      have hle1 : Q.transProbENN t x y ≤ 1 := Q.transProbENN_le_one t x y
      have heq := Q.transProbENN_forward_integral t x y
      have hpart :
          (∫⁻ u in Set.Ioo (0 : ℝ) t,
            (∑' w : S, if w = y then 0 else
              Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) ≤
            Q.transProbENN t x y := by
        rw [heq]; exact le_add_of_nonneg_left zero_le
      have hfin_int :
          (∫⁻ u in Set.Ioo (0 : ℝ) t,
            (∑' w : S, if w = y then 0 else
              Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) < ⊤ :=
        (hpart.trans hle1).trans_lt ENNReal.one_lt_top
      have hc_pos : 0 < ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) :=
        ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      have hdom :
          ENNReal.ofReal (Real.exp (-Q.totalRate y * t)) *
            (∫⁻ u in Set.Ioo (0 : ℝ) t,
              ∑' w : S, if w = y then 0 else
                Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) ≤
          ∫⁻ u in Set.Ioo (0 : ℝ) t,
            (∑' w : S, if w = y then 0 else
              Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ ?_)
        rw [mul_comm]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
        have htr := Q.totalRate_nonneg y
        nlinarith [hu.1, hu.2]
      by_contra htop
      rw [htop, ENNReal.mul_top hc_pos.ne'] at hdom
      exact absurd hdom (not_le.mpr hfin_int))).mono fun _ h ↦ h.ne
    refine Measurable.tsum fun w ↦ ?_
    by_cases hwy : w = y
    · simp only [hwy, ↓reduceIte]; exact measurable_const
    · simp only [hwy, ↓reduceIte]
      exact (Q.measurable_transProbENN_real x w).mul measurable_const
  have hsplit_ae :
      (fun u : ℝ ↦ ∑' w : S, Q.transProb u.toNNReal x w * Q w y) =ᵐ[volume.restrict
        (Set.uIoc (0 : ℝ) t)]
      (fun u : ℝ ↦ g u - Q.totalRate y * Q.transProb u.toNNReal x y) := by
    rw [Set.uIoc_of_le t.coe_nonneg]
    filter_upwards [hae_fin_Ioc] with u hu
    have hs1 : Summable (fun w : S ↦ if w = y then Q.transProb u.toNNReal x w * Q w y else 0) :=
      (hasSum_ite_eq y (Q.transProb u.toNNReal x y * Q y y)).summable.congr fun w ↦ by
        by_cases hwy : w = y
        · simp [hwy]
        · simp [hwy]
    have hsum_enn : Summable (fun w : S ↦ (if w = y then (0 : ℝ≥0∞) else
        Q.transProbENN u.toNNReal x w * ENNReal.ofReal (Q w y)).toReal) :=
      ENNReal.summable_toReal hu
    have hs2 : Summable (fun w : S ↦ if w = y then 0 else Q.transProb u.toNNReal x w * Q w y) := by
      refine hsum_enn.congr fun w ↦ ?_
      by_cases hwy : w = y
      · simp [hwy]
      · simp [hwy, Q.transProb_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Q.nonneg_of_ne hwy)]
    have heq : (fun w : S ↦ Q.transProb u.toNNReal x w * Q w y) =
        fun w ↦ (if w = y then Q.transProb u.toNNReal x w * Q w y else 0) +
          (if w = y then 0 else Q.transProb u.toNNReal x w * Q w y) := by
      funext w; by_cases hwy : w = y <;> simp [hwy]
    rw [heq, Summable.tsum_add hs1 hs2]
    have hdiag : (∑' w : S, if w = y then Q.transProb u.toNNReal x w * Q w y else 0) =
        Q.transProb u.toNNReal x y * Q y y := by
      have hc : (fun w : S ↦ if w = y then Q.transProb u.toNNReal x w * Q w y else 0) =
          fun w : S ↦ if y = w then Q.transProb u.toNNReal x y * Q y y else 0 := by
        funext w; by_cases hwy : w = y
        · subst hwy; simp
        · simp [hwy, Ne.symm hwy]
      rw [hc, tsum_ite_eq']
    rw [hdiag, Q.diag_eq_neg_totalRate]
    dsimp [g]
    ring
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hsplit_ae)]
  have hg_interval : IntervalIntegrable g volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr hg_int
  have hQ_interval :
      IntervalIntegrable (fun u : ℝ ↦ Q.totalRate y * Q.transProb u.toNNReal x y)
        volume 0 (t : ℝ) :=
    Continuous.intervalIntegrable (continuous_const.mul hcont_P_real) _ _
  rw [intervalIntegral.integral_sub hg_interval hQ_interval, hint_Q]
  ring

/-- Continuity of the forward sum `u ↦ ∑' w : S, Q.transProb u.toNNReal x w * Q w y` whenever
the incoming column `w ↦ Q w y` is summable. -/
theorem continuous_tsum_transProb_mul_of_summable {x y : S}
    (hsum : Summable (fun w : S ↦ Q w y)) :
    Continuous (fun u : ℝ ↦ ∑' w : S, Q.transProb u.toNNReal x w * Q w y) := by
  refine continuous_tsum
    (fun w ↦ ((Q.continuous_transProb x w).comp continuous_real_toNNReal).mul continuous_const)
    hsum.abs (fun w u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.transProb_nonneg u.toNNReal x w)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Q.transProb_le_one u.toNNReal x w)

/-- **Kolmogorov forward differential equation** on `[0, ∞)` whenever
`u ↦ ∑' w : S, Q.transProb u.toNNReal x w * Q w y` is continuous. -/
theorem hasDerivWithinAt_transProb_forward_of_continuous {x y : S}
    (hcont : Continuous (fun u : ℝ ↦ ∑' w : S, Q.transProb u.toNNReal x w * Q w y))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
      (∑' w : S, Q.transProb t.toNNReal x w * Q w y) (Set.Ici 0) t := by
  classical
  let f : ℝ → ℝ := fun u ↦ ∑' w : S, Q.transProb u.toNNReal x w * Q w y
  let c : ℝ := if x = y then 1 else 0
  have hInt : HasDerivAt (fun u : ℝ ↦ c + ∫ v in (0 : ℝ)..u, f v) (f t) t := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (nhds t))
      hcont.continuousAt
    simpa [c] using hd.const_add c
  have hcongr : Set.EqOn (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
      (fun u : ℝ ↦ c + ∫ v in (0 : ℝ)..u, f v) (Set.Ici 0) := by
    intro u hu
    have h1 := Q.transProb_forward_integrated u.toNNReal x y
    have huc : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu
    rw [huc] at h1
    dsimp [c, f]
    linarith
  exact (hInt.hasDerivWithinAt (s := Set.Ici 0)).congr hcongr (hcongr ht)

/-- **Kolmogorov forward differential equation** on `[0, ∞)` whenever the incoming column
`w ↦ Q w y` is summable. -/
theorem hasDerivWithinAt_transProb_forward_of_summable {x y : S}
    (hsum : Summable (fun w : S ↦ Q w y)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
      (∑' w : S, Q.transProb t.toNNReal x w * Q w y) (Set.Ici 0) t :=
  Q.hasDerivWithinAt_transProb_forward_of_continuous
    (Q.continuous_tsum_transProb_mul_of_summable hsum) ht

/-- **Kolmogorov forward differential equation** on `[0, ∞)` whenever `y` has finitely many
incoming transitions `{w : S | Q w y ≠ 0}.Finite`. -/
theorem hasDerivWithinAt_transProb_forward_of_finite_support {x y : S}
    (hfin : {w : S | Q w y ≠ 0}.Finite) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ Q.transProb u.toNNReal x y)
      (∑' w : S, Q.transProb t.toNNReal x w * Q w y) (Set.Ici 0) t := by
  refine Q.hasDerivWithinAt_transProb_forward_of_summable ?_ ht
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun w hw ↦ ?_
  by_contra h0
  exact hw (hfin.mem_toFinset.mpr h0)

end QMatrix

end ProbabilityTheory


