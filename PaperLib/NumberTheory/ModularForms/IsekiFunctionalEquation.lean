module

public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Iseki's Three-Variable Functional Equation

This module establishes Iseki's three-variable functional equation for $\Lambda_3(\alpha, \beta, w)$
on the right half-plane $\mathrm{Re}(w) > 0$, together with its boundary specialization at
$\beta = 0, \alpha \to 1^-$.

## Main declarations

- `ModularForm.isekiLambdaThree`, `ModularForm.isekiLambdaThree_def`: Iseki's three-variable series
  $\Lambda_3(\alpha, \beta, w)$.
- `ModularForm.isekiG0Three`, `ModularForm.isekiG0Three_def`: the Bernoulli polynomial boundary
  correction $g_0(\alpha, \beta, w)$.
- `ModularForm.tsum_log_one_sub_exp_inv_eq`: boundary logarithm identity for $\mathrm{Re}(w) > 0$.
- `ModularForm.iseki_functional_equation`: Iseki's three-variable functional equation
  $\Lambda_3(\alpha, \beta, w) = \Lambda_3(1 - \beta, \alpha, w^{-1}) + g_0(\alpha, \beta, w)$.

T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Springer, 1990,
Chapter 3, Theorem 3.4
(:

 ).

## References

* Maher Me'meh, Ali Saraeb, *A generalization of Iseki Formula and the transformation of $θ_1(z,
  τ)$*, arXiv:2209.01131 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Real Filter MeasureTheory Set Finset
open scoped Topology Interval

namespace ModularForm

/-! ### 1. Iseki's Three-Variable Series and Bernoulli Correction Term -/

/-- Iseki's three-variable logarithmic series
$\Lambda_3(\alpha, \beta, w) := -\sum_{n=0}^\infty \bigl(\log(1 - e^{-2\pi((n+\alpha)w - i\beta)})
+ \log(1 - e^{-2\pi((n+1-\alpha)w + i\beta)})\bigr)$. -/
def isekiLambdaThree (α β : ℝ) (w : ℂ) : ℂ :=
  -∑' n : ℕ, (Complex.log (1 - Complex.exp (-2 * Real.pi * (((n : ℂ) + α) * w - Complex.I * β))) +
      Complex.log (1 - Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - α) * w + Complex.I * β))))

/-- Definitional unfolding of `ModularForm.isekiLambdaThree`. -/
theorem isekiLambdaThree_def (α β : ℝ) (w : ℂ) : isekiLambdaThree α β w = -∑' n : ℕ,
        (Complex.log (1 - Complex.exp (-2 * Real.pi * (((n : ℂ) + α) * w - Complex.I * β))) +
          Complex.log (1 - Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - α) * w + Complex.I * β)))) :=
  rfl

/-- The Bernoulli polynomial boundary correction
$g_0(\alpha, \beta, w) := \frac{\pi}{w} B_2(\beta) - \pi w B_2(\alpha)
+ 2\pi i B_1(\alpha) B_1(\beta)$. -/
def isekiG0Three (α β : ℝ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ) / w * (bernoulliFun 2 β : ℂ) - (Real.pi : ℂ) * w * (bernoulliFun 2 α : ℂ) +
    2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ)

/-- Definitional unfolding of `ModularForm.isekiG0Three`. -/
theorem isekiG0Three_def (α β : ℝ) (w : ℂ) :
    isekiG0Three α β w = (Real.pi : ℂ) / w * (bernoulliFun 2 β : ℂ) -
        (Real.pi : ℂ) * w * (bernoulliFun 2 α : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ) := rfl

/-! ### 2. Boundary Logarithm Identity at $\beta = 0, \alpha \to 1^-$ -/

section BoundaryLogIdentity

private lemma re_inv_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw)

private lemma neg_two_pi_mul_neg {x : ℝ} (hx : 0 < x) : -2 * Real.pi * x < 0 := by
  have : 0 < 2 * Real.pi * x := by positivity
  linarith

private lemma exp_add_int_two_pi_I (z : ℂ) (k : ℤ) :
    Complex.exp (z + (k : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma bernoulliFun_one_sub_complex (x : ℝ) :
    (bernoulliFun 1 (1 - x) : ℂ) = -(bernoulliFun 1 x : ℂ) := by
  have := @bernoulliFun_eval_one_sub 1 x; simp only [pow_one, neg_mul, one_mul] at this
  exact_mod_cast this

private lemma norm_nat_add_one (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  rw [(show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl),
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_exp_neg_two_pi_mul_lt_one {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.exp (-2 * Real.pi * (a : ℂ) * w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff,
    (show (-2 * (Real.pi : ℂ) * (a : ℂ) * w).re = -2 * Real.pi * a * w.re by simp [mul_assoc])]
  simpa [mul_assoc] using neg_two_pi_mul_neg (mul_pos ha hw)

private lemma norm_exp_neg_two_pi_nat_mul_lt_one (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w)‖ < 1 := by
  simpa [Nat.cast_add, Nat.cast_one] using
    norm_exp_neg_two_pi_mul_lt_one (by positivity : (0 : ℝ) < n + 1) hw

private lemma exp_tsum_log_one_sub_eq_tprod {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ < 1)
    (hs : Summable fun n ↦ ‖z n‖) :
    Complex.exp (∑' n : ℕ, Complex.log (1 - z n)) = ∏' n : ℕ, (1 - z n) := by
  have hlog : Summable fun n ↦ Complex.log (1 - z n) := by
    refine .of_norm_bounded_eventually (hs.mul_left (3 / 2)) ?_; rw [Nat.cofinite_eq_atTop]
    filter_upwards [hs.tendsto_atTop_zero.eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn; simpa [sub_eq_add_neg] using
      Complex.norm_log_one_add_half_le_self (by simpa using hn.le : ‖-z n‖ ≤ 1 / 2)
  have hne : ∀ n, 1 - z n ≠ 0 := fun n h ↦ by
    have : ‖z n‖ = 1 := by simp [← sub_eq_zero.mp h]
    linarith [hz n]
  refine (HasProd.tprod_eq ?_).symm; rw [HasProd]
  convert (Complex.continuous_exp.tendsto _).comp hlog.hasSum using 1
  ext s; simp [Complex.exp_sum, Complex.exp_log (hne _)]

private lemma csqrt_I_inv_mul_csqrt_I_mul {w : ℂ} (hw : 0 < w.re) :
    (Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (Complex.I * w) =
      Complex.exp (1 / 2 * Complex.log w) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  obtain ⟨hw1, hw2⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have harg : Complex.I.arg + w.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]; constructor <;> linarith [Real.pi_pos]
  rw [sqrt_eq_exp Complex.I_ne_zero, sqrt_eq_exp (mul_ne_zero Complex.I_ne_zero hw0),
    Complex.log_mul Complex.I_ne_zero hw0 harg, add_div, Complex.exp_add, ← mul_assoc,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul, div_eq_mul_inv, mul_comm, one_div]

private lemma norm_log_one_sub_le_div {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z)‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
  have hterm : ∀ m : ℕ, ‖z ^ (m + 1) / ((m : ℂ) + 1)‖ ≤ ‖z‖ * ‖z‖ ^ m := fun m ↦ by
    rw [norm_div, norm_pow, pow_succ', norm_nat_add_one]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← norm_neg, ← (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq, div_eq_mul_inv,
    ← tsum_geometric_of_lt_one (norm_nonneg z) hz, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hgeom)

private lemma continuousOn_tsum_log_one_sub_exp {f : ℂ → ℂ} (hf : ContinuousOn f {w | 0 < w.re})
    (hf_re : ∀ w, 0 < w.re → 0 < (f w).re) : ContinuousOn (fun w ↦ ∑' n : ℕ,
      Complex.log (1 - Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * f w))) {w | 0 < w.re} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨w₀, hw₀⟩ ↦ ?_
  let c : ℝ := (f w₀).re / 2; have hc : 0 < c := half_pos (hf_re w₀ hw₀)
  obtain ⟨U, hU_sub, hU_open, hw₀_mem⟩ := eventually_nhds_iff.mp
    ((Complex.continuous_re.continuousAt.comp
      ((continuousOn_iff_continuous_domRestrict.mp hf).continuousAt (x := ⟨w₀, hw₀⟩))).eventually
      (Ioi_mem_nhds
        (half_lt_self (show 0 < (re ∘ {w | 0 < w.re}.domRestrict f) ⟨w₀, hw₀⟩ from hf_re w₀ hw₀))))
  let r : ℝ := Real.exp (-2 * Real.pi * c)
  have hr_lt : r < 1 := by rw [Real.exp_lt_one_iff]; exact neg_two_pi_mul_neg hc
  have hr_pos : 0 < r := Real.exp_pos _
  refine (continuousOn_tsum (fun n ↦ ?_)
    ((((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (r * (1 - r)⁻¹)).congr
      fun n ↦ by rw [pow_succ']; ring :
      Summable fun n : ℕ ↦ r ^ (n + 1) / (1 - r))) (fun n w hwU ↦ ?_)).continuousAt
      (hU_open.mem_nhds hw₀_mem)
  · refine ContinuousOn.comp (g := Complex.log)
      (fun z hz ↦ (continuousAt_clog hz).continuousWithinAt)
      (continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_iff_continuous_domRestrict.mp hf).continuousOn)))
      fun w _ ↦ ?_
    rw [sub_eq_add_neg]; exact Complex.mem_slitPlane_of_norm_lt_one
      (by rw [norm_neg]; exact norm_exp_neg_two_pi_nat_mul_lt_one n (hf_re w w.property))
  · have hz_le : ‖Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * f w)‖ ≤ r ^ (n + 1) := by
      dsimp [r]; rw [Complex.norm_exp, ← Real.exp_natCast_mul, Real.exp_le_exp,
        (show (-2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * f w).re =
          -2 * Real.pi * ((n : ℝ) + 1) * (f w).re by simp [mul_assoc])]
      have hw_re : c ≤ (f w).re := le_of_lt (hU_sub w hwU)
      have := mul_le_mul_of_nonneg_left hw_re
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi * ((n : ℝ) + 1))
      push_cast; linarith
    exact (norm_log_one_sub_le_div
      (hz_le.trans_lt (pow_lt_one₀ hr_pos.le hr_lt (Nat.succ_ne_zero n)))).trans
      (div_le_div₀ (pow_nonneg hr_pos.le _) hz_le (by linarith)
        (by linarith [pow_le_pow_of_le_one hr_pos.le hr_lt.le (Nat.le_add_left 1 n)]))

private lemma summable_norm_exp_neg_two_pi_mul {z : ℂ} (hz : 0 < z.re) :
    Summable fun n : ℕ ↦ ‖Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * z)‖ := by
  have hr : Real.exp (-2 * Real.pi * z.re) < 1 := by
    rw [Real.exp_lt_one_iff]; exact neg_two_pi_mul_neg hz
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (-2 * Real.pi * z.re))).congr fun n ↦ ?_
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1
  rw [(show (-2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * z).re =
    -2 * Real.pi * ((n : ℝ) + 1) * z.re by simp [mul_assoc])]; ring

/-- Boundary specialization at $\beta = 0, \alpha \to 1^-$ of Iseki's transformation formula:
for all $w \in \mathbb{C}$ with $\mathrm{Re}(w) > 0$,
$\sum_{n=0}^\infty \log(1 - e^{-2\pi(n+1)/w}) = \sum_{n=0}^\infty \log(1 - e^{-2\pi(n+1)w})
- \frac{\pi}{12}(w - w^{-1}) + \frac{1}{2}\log w$. -/
theorem tsum_log_one_sub_exp_inv_eq {w : ℂ} (hw : 0 < w.re) :
    ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) / w)) =
      (∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w))) -
        Real.pi / 12 * (w - w⁻¹) + 1 / 2 * Complex.log w := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}; let L : ℂ → ℂ := fun u ↦
    ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * u))
  let lhs : ℂ → ℂ := fun z ↦ L z⁻¹
  let rhs : ℂ → ℂ := fun z ↦ L z - Real.pi / 12 * (z - z⁻¹) + 1 / 2 * Complex.log z
  have hexp_eq : ∀ z ∈ U, Complex.exp (lhs z) = Complex.exp (rhs z) := fun z hz ↦ by
    dsimp [U] at hz; have hprod_z := exp_tsum_log_one_sub_eq_tprod
      (fun n ↦ norm_exp_neg_two_pi_nat_mul_lt_one n hz) (summable_norm_exp_neg_two_pi_mul hz)
    have hprod_zinv := exp_tsum_log_one_sub_eq_tprod
      (fun n ↦ norm_exp_neg_two_pi_nat_mul_lt_one n (re_inv_pos_of_re_pos hz))
      (summable_norm_exp_neg_two_pi_mul (re_inv_pos_of_re_pos hz))
    have heta := eta_comp_eq_csqrt_I_inv (show Complex.I * z ∈ UpperHalfPlane.upperHalfPlaneSet by
      change 0 < (Complex.I * z).im; simpa using hz)
    simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at heta
    rw [show -1 / (Complex.I * z) = Complex.I * z⁻¹ by rw [div_eq_mul_inv, mul_inv, inv_I]; ring]
      at heta
    change Complex.exp (2 * Real.pi * Complex.I * (Complex.I * z⁻¹) / 24) *
        ∏' n : ℕ, (1 - eta_q n (Complex.I * z⁻¹)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (Complex.I * z) *
        (Complex.exp (2 * Real.pi * Complex.I * (Complex.I * z) / 24) *
          ∏' n : ℕ, (1 - eta_q n (Complex.I * z)))) at heta
    have hp : ∀ u : ℂ, (∏' n : ℕ, (1 - eta_q n (Complex.I * u))) =
        ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * u)) :=
          fun u ↦ tprod_congr fun n ↦ by
      rw [eta_q_eq_cexp]; congr 2; ring_nf; simp [Complex.I_sq]; ring
    have hexp_I : ∀ u : ℂ, Complex.exp (2 * Real.pi * Complex.I * (Complex.I * u) / 24) =
        Complex.exp (-Real.pi / 12 * u) := fun u ↦ by congr 1; ring_nf; simp [Complex.I_sq]; ring
    rw [hexp_I z⁻¹, hexp_I z, hp z⁻¹, hp z, ← hprod_z, ← hprod_zinv] at heta
    have h1 : Complex.exp ((Real.pi : ℂ) / 12 * z⁻¹) * Complex.exp (-Real.pi / 12 * z⁻¹) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    calc Complex.exp (lhs z)
        = Complex.exp ((Real.pi : ℂ) / 12 * z⁻¹) *
            (Complex.exp (-Real.pi / 12 * z⁻¹) * Complex.exp (L z⁻¹)) := by
          dsimp only [lhs]; rw [← mul_assoc, h1, one_mul]
      _ = Complex.exp ((Real.pi : ℂ) / 12 * z⁻¹) *
            ((Complex.sqrt Complex.I)⁻¹ *
              (Complex.sqrt (Complex.I * z) *
                (Complex.exp (-Real.pi / 12 * z) * Complex.exp (L z)))) := by
          rw [heta]
      _ = Complex.exp ((Real.pi : ℂ) / 12 * z⁻¹) *
            (((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (Complex.I * z)) *
              (Complex.exp (-Real.pi / 12 * z) * Complex.exp (L z))) := by ring
      _ = Complex.exp ((Real.pi : ℂ) / 12 * z⁻¹) *
            (Complex.exp (1 / 2 * Complex.log z) *
              (Complex.exp (-Real.pi / 12 * z) * Complex.exp (L z))) := by
          rw [csqrt_I_inv_mul_csqrt_I_mul hz]
      _ = Complex.exp (rhs z) := by
          dsimp only [rhs]; repeat rw [← Complex.exp_add]
          congr 1; ring
  let g : ℂ → ℂ := fun z ↦ (lhs z - rhs z) / (2 * Real.pi * Complex.I)
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h0 ↦ by rw [h0] at hz; simp [U] at hz
  have hg_cont : ContinuousOn g U :=
    ((continuousOn_tsum_log_one_sub_exp (continuousOn_inv₀.mono hne)
        (fun z hz ↦ re_inv_pos_of_re_pos hz)).sub
      (((continuousOn_tsum_log_one_sub_exp continuousOn_id (fun _ hz ↦ hz)).sub
        (continuousOn_const.mul (continuousOn_id.sub (continuousOn_inv₀.mono hne)))).add
        (continuousOn_const.mul fun z hz ↦ (continuousAt_clog
          (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).continuousWithinAt))).div_const _
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have : ConnectedSpace U :=
    isConnected_iff_connectedSpace.mp ((convex_halfSpace_re_gt 0).isConnected ⟨1, h1_mem⟩)
  have hclopen : IsClopen {u : U | g u = 0} :=
    ⟨isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hg_cont),
      isOpen_iff_mem_nhds.mpr fun u₀ hu₀ ↦ by
        have hu₀' : g u₀ = 0 := hu₀
        filter_upwards [(((continuousOn_iff_continuous_domRestrict.mp hg_cont).continuousAt
          (x := u₀)).sub continuousAt_const).norm.eventually
            (gt_mem_nhds (show ‖U.domRestrict g u₀ - U.domRestrict g u₀‖ < 1 by simp))] with u hu
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp_eq u u.property)
        have hgu : g u = (n : ℂ) := by
          dsimp [g]; rw [hn, add_sub_cancel_left, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
        simp only [Pi.sub_apply, Set.domRestrict_apply, hgu, hu₀', sub_zero,
          Complex.norm_intCast] at hu
        have : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hu); simp [hgu, this]⟩
  have hconst : g w = 0 := by
    have h0 := hclopen.eq_univ ⟨⟨1, h1_mem⟩, by simp [g, lhs, rhs, L]⟩
    exact (Set.ext_iff.mp h0 ⟨w, hw⟩).mpr trivial
  have hmul := congrArg (fun z : ℂ ↦ z * (2 * Real.pi * Complex.I)) hconst
  dsimp only [g, lhs, rhs, L] at hmul
  exact sub_eq_zero.mp (by simpa [div_eq_mul_inv, Complex.two_pi_I_ne_zero] using hmul)

end BoundaryLogIdentity

/-! ### 3. Abel Summation, Partial Fractions, and Iseki's Functional Equation -/

section IsekiFunctionalEquation

private lemma norm_sum_abel_le {a b : ℕ → ℂ} {M N : ℕ} (hMN : M ≤ N) {C : ℝ}
    (hA : ∀ k, M ≤ k → ‖∑ j ∈ Ico M k, a j‖ ≤ C) :
    ‖∑ k ∈ Ico M N, a k * b k‖ ≤ C * (‖b N‖ + ∑ k ∈ Ico M N, ‖b (k + 1) - b k‖) := by
  let A : ℕ → ℂ := fun k ↦ ∑ j ∈ Ico M k, a j; have hpart : ∀ n, M ≤ n →
      ∑ k ∈ Ico M n, a k * b k = A n * b n - ∑ k ∈ Ico M n, A (k + 1) * (b (k + 1) - b k) := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => simp [A]
    | succ n hn ih =>
      have ha_eq : a n = A (n + 1) - A n := by simp [A, sum_Ico_succ_top hn]
      rw [sum_Ico_succ_top hn, ih, sum_Ico_succ_top (by omega), ha_eq]; ring
  rw [hpart N hMN]
  calc ‖A N * b N - ∑ k ∈ Ico M N, A (k + 1) * (b (k + 1) - b k)‖
      ≤ ‖A N * b N‖ + ‖∑ k ∈ Ico M N, A (k + 1) * (b (k + 1) - b k)‖ := norm_sub_le _ _
    _ ≤ C * ‖b N‖ + ∑ k ∈ Ico M N, C * ‖b (k + 1) - b k‖ := add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hA N hMN) (norm_nonneg _)))
          ((norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right
              (hA (k + 1) (by have := (Finset.mem_Ico.mp hk).1; omega)) (norm_nonneg _))))
    _ = C * (‖b N‖ + ∑ k ∈ Ico M N, ‖b (k + 1) - b k‖) := by rw [← mul_sum, ← mul_add]

private lemma exp_two_pi_I_mul_ne_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    exp (2 * Real.pi * I * θ) ≠ 1 := by
  intro h; obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h; have hθ_int : θ = (n : ℝ) := by
    exact_mod_cast (mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn) :
      (θ : ℂ) = (n : ℂ))
  have : (1 : ℤ) ≤ n := Int.cast_pos.mp (hθ_int ▸ hθ0)
  have : n < 1 := Int.cast_lt.mp (by simpa using (hθ_int ▸ hθ1)); omega

private lemma norm_sum_exp_two_pi_I_Ico_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (M K : ℕ) :
    ‖∑ j ∈ Ico M K, exp (2 * Real.pi * I * ((j : ℂ) + 1) * θ)‖ ≤
      2 / ‖1 - exp (2 * Real.pi * I * θ)‖ := by
  by_cases hMK : M ≤ K
  · let q : ℂ := exp (2 * Real.pi * I * θ)
    have hq1 : q ≠ 1 := exp_two_pi_I_mul_ne_one hθ0 hθ1; have hgeom : ∀ d : ℕ,
        ∑ j ∈ Ico M (M + d), exp (2 * Real.pi * I * ((j : ℂ) + 1) * θ) =
          exp (2 * Real.pi * I * ((M : ℂ) + 1) * θ) * (1 - q ^ d) / (1 - q) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, sum_Ico_succ_top (by omega), ih,
          show exp (2 * Real.pi * I * (((M + d : ℕ) : ℂ) + 1) * θ) =
            exp (2 * Real.pi * I * ((M : ℂ) + 1) * θ) * q ^ d by
            rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring]
        field_simp [sub_ne_zero.mpr hq1.symm]; ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMK
    rw [hgeom d, norm_div, norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * I * ((M : ℂ) + 1) * θ).re = 0 by simp [mul_assoc],
      Real.exp_zero, one_mul]; gcongr
    have hq_norm : ‖q‖ = 1 := by
      dsimp [q]; rw [Complex.norm_exp,
        show (2 * (Real.pi : ℂ) * I * θ).re = 0 by simp [mul_assoc], Real.exp_zero]
    exact (norm_sub_le (1 : ℂ) (q ^ d)).trans_eq
      (by rw [norm_one, norm_pow, hq_norm, one_pow]; norm_num)
  · rw [Finset.Ico_eq_empty (by omega), sum_empty, norm_zero]; positivity

private lemma hasSum_one_div_sq_mul_cos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * x))
      (Real.pi ^ 2 * bernoulliFun 2 x) := by
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  simp only [mul_one, Nat.factorial_two, Nat.cast_ofNat] at hcos
  change HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * x))
    ((-1 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 / 2 / 2 * bernoulliFun 2 x) at hcos
  have hzero : (∑ i ∈ Finset.range 1, 1 / (i : ℝ) ^ 2 * Real.cos (2 * Real.pi * i * x)) = 0 := by
    simp
  have hsum_eq : (-1 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 / 2 / 2 * bernoulliFun 2 x -
      ∑ i ∈ Finset.range 1, 1 / (i : ℝ) ^ 2 * Real.cos (2 * Real.pi * i * x) =
      Real.pi ^ 2 * bernoulliFun 2 x := by
    rw [hzero]; ring
  rw [← hsum_eq]
  refine ((hasSum_nat_add_iff' 1).mpr hcos).congr_fun fun k ↦ ?_
  simp [Nat.cast_add, Nat.cast_one]

private lemma exp_two_pi_I_nat_re_im (j : ℕ) (θ : ℝ) :
    (exp (2 * Real.pi * I * ((j : ℂ) + 1) * θ)).re = Real.cos (2 * Real.pi * ((j : ℝ) + 1) * θ) ∧
    (exp (2 * Real.pi * I * ((j : ℂ) + 1) * θ)).im =
      Real.sin (2 * Real.pi * ((j : ℝ) + 1) * θ) := by
  rw [show 2 * (Real.pi : ℂ) * I * ((j : ℂ) + 1) * θ =
    ((2 * Real.pi * ((j : ℝ) + 1) * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private lemma tendsto_sum_range_sin_div_nat_add_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, Real.sin (2 * Real.pi * ((k : ℝ) + 1) * β) / ((k : ℝ) + 1))
      atTop (𝓝 (-Real.pi * bernoulliFun 1 β)) := by
  let a : ℝ := β / 2; let b : ℝ := (1 + β) / 2
  have ha0 : 0 < a := half_pos hβ0; have hab : a < b := by dsimp [a, b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hβ_mem : β ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let denomFn : ℝ → ℝ := fun x ↦ ‖1 - exp (2 * Real.pi * I * x)‖
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
      (Continuous.norm
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - exp (2 * Real.pi * I * x))).continuousOn
  have hx₀_pos : 0 < denomFn x₀ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (exp_two_pi_I_mul_ne_one (lt_of_lt_of_le ha0 hx₀_mem.1) (lt_of_le_of_lt hx₀_mem.2 hb1)).symm)
  let C : ℝ := 2 / denomFn x₀; have hC_nn : 0 ≤ C := by positivity
  let pR : ℕ → ℝ := fun k ↦ (k : ℝ) + 1; let pC : ℕ → ℂ := fun k ↦ (k : ℂ) + 1
  let term : ℕ → ℝ → ℝ := fun k x ↦ Real.sin (2 * Real.pi * pR k * x) / pR k
  have htail : ∀ (M N : ℕ) (x : ℝ), x ∈ Icc a b → M ≤ N → |∑ k ∈ Ico M N,
    term k x| ≤ C * (2 / pR M) := by
    intro M N x hx hMN
    have him : (∑ k ∈ Ico M N, term k x) =
        (∑ k ∈ Ico M N, exp (2 * Real.pi * I * pC k * x) * (1 / pC k)).im := by
      rw [Complex.im_sum]; exact sum_congr rfl fun k _ ↦ by
        rw [show 1 / pC k = ((1 / pR k : ℝ) : ℂ) by dsimp [pC, pR]; push_cast; rfl,
          mul_comm, Complex.im_ofReal_mul, (exp_two_pi_I_nat_re_im k x).2]; dsimp [term]; ring
    have habel := norm_sum_abel_le (a := fun k ↦ exp (2 * Real.pi * I * pC k * x))
      (b := fun k ↦ 1 / pC k) (C := C) hMN fun k _ ↦
        (norm_sum_exp_two_pi_I_Ico_le (lt_of_lt_of_le ha0 hx.1) (lt_of_le_of_lt hx.2 hb1) M k).trans
          (div_le_div_of_nonneg_left zero_le_two hx₀_pos (hx₀_min hx))
    have hb_norm : ‖1 / pC N‖ ≤ 1 / pR M := by
      dsimp [pC, pR]; rw [norm_div, norm_one, norm_nat_add_one]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMN 1)
    have hdiff_sum : (∑ k ∈ Ico M N, ‖1 / pC (k + 1) - 1 / pC k‖) ≤ 1 / pR M := by
      have hterm_diff : ∀ k : ℕ,
        ‖1 / pC (k + 1) - 1 / pC k‖ = -1 / pR (k + 1) - -1 / pR k := fun k ↦ by
        rw [show 1 / pC (k + 1) - 1 / pC k = ((1 / pR (k + 1) - 1 / pR k : ℝ) : ℂ) by
            dsimp [pC, pR]; push_cast; rfl, Complex.norm_real, Real.norm_of_nonpos]
        · ring
        · dsimp [pR]; linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
            (by push_cast; linarith : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1)]
      simp_rw [hterm_diff]; rw [Finset.sum_Ico_sub (f := fun k : ℕ ↦ -1 / pR k) hMN]
      dsimp [pR]; simp only [neg_div]; linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
    rw [him]; exact (Complex.abs_im_le_norm _).trans
      (habel.trans (mul_le_mul_of_nonneg_left
        ((add_le_add hb_norm hdiff_sum).trans_eq (by dsimp [pR]; ring)) hC_nn))
  have hlim : Tendsto (fun M : ℕ ↦ C * (2 / pR M)) atTop (𝓝 0) := by
    rw [← mul_zero C]; exact tendsto_const_nhds.mul
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hmono : Antitone fun M : ℕ ↦ C * (2 / pR M) := fun m n hmn ↦
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_two (by dsimp [pR]; positivity)
      (by dsimp [pR]; exact_mod_cast Nat.add_le_add_right hmn 1)) hC_nn
  have hsub_ico : ∀ (x : ℝ) {m n : ℕ}, m ≤ n →
      (∑ i ∈ range n, term i x) - (∑ i ∈ range m, term i x) = ∑ i ∈ Ico m n, term i x :=
    fun x {m n} hmn ↦ by rw [← sum_range_add_sum_Ico _ hmn]; ring
  have hpt : ∀ x ∈ Icc a b, ∃ y : ℝ, Tendsto (fun N ↦ ∑ k ∈ range N, term k x) atTop (𝓝 y) := by
    intro x hx; refine cauchySeq_tendsto_of_complete (cauchySeq_iff_le_tendsto_0.mpr
      ⟨fun n ↦ C * (2 / pR n), fun n ↦ by dsimp [pR]; positivity, fun m n k hkm hkn ↦ ?_, hlim⟩)
    rw [Real.dist_eq]; rcases le_total m n with hmn | hnm
    · rw [← abs_neg, neg_sub, hsub_ico x hmn]; exact (htail m n x hx hmn).trans (hmono hkm)
    · rw [hsub_ico x hnm]; exact (htail n m x hx hnm).trans (hmono hkn)
  choose g hg using hpt; let g₀ : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc a b then g x hx else 0
  have hg_unif : TendstoUniformlyOn (fun N : ℕ ↦ fun x : ℝ ↦ ∑ k ∈ range N,
    term k x) g₀ atTop (Ioo a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine eventually_atTop.mpr ⟨M, fun N hMN x hx_oo ↦ ?_⟩
    have hx : x ∈ Icc a b := Ioo_subset_Icc_self hx_oo
    simp only [g₀, hx, ↓reduceDIte, Real.dist_eq]
    have hle : |g x hx - ∑ k ∈ range N, term k x| ≤ C * (2 / pR N) :=
      le_of_tendsto ((continuous_abs.tendsto _).comp ((hg x hx).sub tendsto_const_nhds))
        (eventually_atTop.mpr ⟨N, fun K hNK ↦ by
          dsimp only [Function.comp_apply]; rw [hsub_ico x hNK]; exact htail N K x hx hNK⟩)
    linarith [hmono hMN, hM M le_rfl]
  let F_seq : ℕ → ℝ → ℝ := fun N x ↦ -∑ k ∈ range N,
    Real.cos (2 * Real.pi * pR k * x) / (2 * Real.pi * pR k ^ 2)
  let F : ℝ → ℝ := fun x ↦ -Real.pi / 2 * bernoulliFun 2 x
  have hF_deriv : ∀ (N : ℕ) (x : ℝ), HasDerivAt (F_seq N) (∑ k ∈ range N,
    term k x) x := fun N x ↦ by
    dsimp [F_seq, term]; simp_rw [← sum_neg_distrib]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    convert (((Real.hasDerivAt_cos _).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * pR k))).div_const (2 *
        Real.pi * pR k ^ 2)).neg using 1
    · rfl
    · field_simp [(by dsimp [pR]; positivity : (0 : ℝ) < pR k).ne', Real.pi_ne_zero]
  have hF_pt : ∀ x ∈ Ioo a b, Tendsto (fun N ↦ F_seq N x) atTop (𝓝 (F x)) := fun x hx_oo ↦ by
    have hscaled := ((hasSum_one_div_sq_mul_cos ⟨le_trans ha0.le hx_oo.1.le,
      le_trans hx_oo.2.le hb1.le⟩).div_const (2 * Real.pi)).neg
    have hF_eq : -(Real.pi ^ 2 * bernoulliFun 2 x / (2 * Real.pi)) = F x := by
      dsimp only [F]; field_simp [Real.pi_ne_zero]
    rw [hF_eq] at hscaled
    refine hscaled.tendsto_sum_nat.congr fun N ↦ ?_; dsimp [F_seq, pR]; rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne',
      Real.pi_ne_zero]
  have hderiv_g := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hg_unif
    (Eventually.of_forall fun N x _ ↦ hF_deriv N x) hF_pt hβ_mem
  have hderiv_B : HasDerivAt F (-Real.pi * bernoulliFun 1 β) β := by
    convert (hasDerivAt_bernoulliFun 2 β).const_mul (-Real.pi / 2) using 1; norm_num; ring
  have hβ_icc : β ∈ Icc a b := Ioo_subset_Icc_self hβ_mem
  have hg_lim := hg β hβ_icc
  have hg₀_eq : g₀ β = g β hβ_icc := by unfold g₀; split_ifs; rfl
  rw [← hg₀_eq, HasDerivAt.unique hderiv_g hderiv_B] at hg_lim
  exact hg_lim

private lemma norm_sum_trig_two_pi_Ico_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (M K : ℕ) :
    ‖∑ j ∈ Ico M K, (Real.cos (2 * Real.pi * ((j : ℝ) + 1) * θ) : ℂ)‖ ≤
      2 / ‖1 - exp (2 * Real.pi * I * θ)‖ ∧
    ‖∑ j ∈ Ico M K, (Real.sin (2 * Real.pi * ((j : ℝ) + 1) * θ) : ℂ)‖ ≤
      2 / ‖1 - exp (2 * Real.pi * I * θ)‖ := by
  have hb := norm_sum_exp_two_pi_I_Ico_le hθ0 hθ1 M K; refine ⟨?_, ?_⟩
  · rw [show (∑ j ∈ Ico M K, (Real.cos (2 * Real.pi * ((j : ℝ) + 1) * θ) : ℂ)) =
        ((∑ j ∈ Ico M K, exp (2 * Real.pi * I * ((j : ℂ) + 1) * θ)).re : ℂ) by
      rw [Complex.re_sum, Complex.ofReal_sum]
      exact sum_congr rfl fun j _ ↦ congrArg Complex.ofReal (exp_two_pi_I_nat_re_im j θ).1.symm,
      Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans hb
  · rw [show (∑ j ∈ Ico M K, (Real.sin (2 * Real.pi * ((j : ℝ) + 1) * θ) : ℂ)) =
        ((∑ j ∈ Ico M K, exp (2 * Real.pi * I * ((j : ℂ) + 1) * θ)).im : ℂ) by
      rw [Complex.im_sum, Complex.ofReal_sum]
      exact sum_congr rfl fun j _ ↦ congrArg Complex.ofReal (exp_two_pi_I_nat_re_im j θ).2.symm,
      Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans hb

private lemma hasDerivAt_exp_mul_ofReal_div {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ exp (c * (y : ℂ)) / c) (exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  convert h1.cexp.div_const c using 1
  field_simp [hc]

private lemma integral_exp_mul_ofReal {c : ℂ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..1, Complex.exp (c * (x : ℂ))) = (Complex.exp c - 1) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_exp_mul_ofReal_div hc x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; simp [sub_div]

private lemma integral_ofReal_mul_exp {c : ℂ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..1, (x : ℂ) * Complex.exp (c * (x : ℂ))) =
      ((c - 1) * Complex.exp c + 1) / c ^ 2 := by
  let G : ℝ → ℂ := fun y ↦ ((y : ℂ) / c - 1 / c ^ 2) * Complex.exp (c * (y : ℂ))
  have hG : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((x : ℂ) * Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have hmul := (((Complex.ofRealCLM.hasDerivAt (x := x)).div_const c).sub_const (1 / c ^ 2)).mul
      h1.cexp
    have hfun : ((fun y : ℝ ↦ (y : ℂ) / c - 1 / c ^ 2) *
        fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) = G := by ext y; dsimp [G]
    rw [← hfun]; refine hmul.congr_deriv ?_
    dsimp only [Complex.ofRealCLM_apply]; field_simp [hc]; simp only [Complex.ofReal_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [G]; simp only [mul_one, zero_div, zero_sub, mul_zero, Complex.exp_zero]
  field_simp [hc]; ring

private lemma partial_fraction_exp_neg_two_pi (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 < w.re) : HasSum (fun n : ℕ ↦ Complex.I * ((m : ℂ) + 1) * w /
          (2 * Real.pi * ((n : ℂ) + 1) * (((m : ℂ) + 1) * w + Complex.I * ((n : ℂ) + 1))) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * α) +
        Complex.I * ((m : ℂ) + 1) * w /
          (2 * Real.pi * (-((n : ℂ) + 1)) * (((m : ℂ) + 1) * w + Complex.I * (-((n : ℂ) + 1)))) *
          Complex.exp (2 * Real.pi * Complex.I * (-((n : ℂ) + 1)) * α))
      (Complex.exp (-2 * Real.pi * ((m : ℂ) + 1) * α * w) /
          (1 - Complex.exp (-2 * Real.pi * ((m : ℂ) + 1) * w)) -
        1 / (2 * Real.pi * ((m : ℂ) + 1) * w) + (bernoulliFun 1 α : ℂ)) := by
  let m' : ℂ := (m : ℂ) + 1; let twopi : ℂ := 2 * Real.pi; let twopiI : ℂ := 2 * Real.pi * Complex.I
  have hm'_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm'_ne : m' ≠ 0 := by dsimp [m']; exact_mod_cast hm'_pos.ne'
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi0 : twopi ≠ 0 := mul_ne_zero (by norm_num) hpi0
  let q : ℂ := Complex.exp (-twopi * m' * w)
  have h1q_ne : 1 - q ≠ 0 := fun h ↦ by
    have hq_lt : ‖q‖ < 1 := by
      dsimp only [q, twopi, m']
      rw [show -(2 * (Real.pi : ℂ)) * ((m : ℂ) + 1) * w =
        -2 * Real.pi * ((m : ℂ) + 1) * w by ring]
      exact norm_exp_neg_two_pi_nat_mul_lt_one m hw
    have : ‖q‖ = 1 := by simp [← sub_eq_zero.mp h]
    linarith
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-twopi * m' * x * w) - (q - 1) * x
  let F : C(UnitAddCircle, ℂ) := ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous
      (by dsimp [f, q]; simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]; ring)
      (by dsimp [f]; fun_prop)⟩
  let c : ℤ → ℂ := fun k ↦ if k = 0 then (1 - q) * (1 / (twopi * m' * w) + 1 / 2)
    else (1 - q) * (Complex.I * m' * w / (twopi * (k : ℂ) * (m' * w + Complex.I * k)))
  have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff F k = c k := by
    intro k; change AddCircle.fourierCoeff (AddCircle.liftIco 1 0 f) k = c k
    rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, div_one, AddCircle.fourier_coe_apply, smul_eq_mul]; norm_num
    have hint_lin : ∀ a b : ℝ → ℂ, Continuous a → Continuous b →
        (∫ x in (0 : ℝ)..1, (a x - (q - 1) * b x)) =
          (∫ x in (0 : ℝ)..1, a x) - (q - 1) * (∫ x in (0 : ℝ)..1, b x) := fun a b ha hb ↦ by
      rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
        ((hb.const_mul (q - 1)).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    by_cases hk0 : k = 0
    · subst hk0; simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
        one_mul, ↓reduceIte, c]
      let α0 : ℂ := -twopi * m' * w
      have hα0 : α0 ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2pi0) hm'_ne) hw0
      have hf_eq : (∫ x in (0 : ℝ)..1, f x) =
          (∫ x in (0 : ℝ)..1, (Complex.exp (α0 * (x : ℂ)) - (q - 1) * (x : ℂ))) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [f, α0]; congr 2; ring
      rw [hf_eq, hint_lin (fun x : ℝ ↦ Complex.exp (α0 * (x : ℂ))) (fun x : ℝ ↦ (x : ℂ))
            (by fun_prop) (by fun_prop),
        integral_exp_mul_ofReal hα0, show (∫ x in (0 : ℝ)..1, (x : ℂ)) = 1 / 2 by
          rw [intervalIntegral.integral_ofReal, integral_id]; norm_num]
      change (q - 1) / α0 - (q - 1) * (1 / 2) = _; dsimp [α0]; field_simp [h2pi0, hm'_ne, hw0]; ring
    · simp only [hk0, ↓reduceIte, c]; have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      have hden_ne : m' * w + Complex.I * k ≠ 0 := fun h ↦ by
        have hre : ((m : ℝ) + 1) * w.re = 0 := by
          simpa [m', Complex.add_re, Complex.mul_re] using congrArg Complex.re h
        rcases mul_eq_zero.mp hre with hm0 | hw0_re <;> linarith
      let α_k : ℂ := -twopi * (m' * w + Complex.I * k); let β_k : ℂ := -twopiI * k
      have hα_k : α_k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2pi0) hden_ne
      have hβ_k : β_k ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2pi0 Complex.I_ne_zero)) hk_ne
      have hexp_α : Complex.exp α_k = q := by
        dsimp only [α_k, q, twopi]
        rw [show -(2 * (Real.pi : ℂ)) * (m' * w + Complex.I * k) =
            -2 * Real.pi * m' * w + (-k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          exp_add_int_two_pi_I]; congr 1; ring
      have hexp_β : Complex.exp β_k = 1 := by
        dsimp [β_k, twopiI]; rw [show -(2 * (Real.pi : ℂ) * Complex.I) * k =
          (-k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
      rw [show (∫ x in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * Complex.I * k * x)) * f x) =
          (∫ x in (0 : ℝ)..1, Complex.exp (α_k * (x : ℂ))) -
            (q - 1) * (∫ x in (0 : ℝ)..1, (x : ℂ) * Complex.exp (β_k * (x : ℂ))) by
          rw [← hint_lin (fun x : ℝ ↦ Complex.exp (α_k * (x : ℂ)))
            (fun x : ℝ ↦ (x : ℂ) * Complex.exp (β_k * (x : ℂ))) (by fun_prop) (by fun_prop)]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp only [f, α_k, β_k, twopi, twopiI]
          rw [mul_sub]; congr 1
          · rw [← Complex.exp_add]; congr 1; ring
          · rw [mul_left_comm (Complex.exp _), mul_comm (Complex.exp _)]; congr 2; ring,
        integral_exp_mul_ofReal hα_k, integral_ofReal_mul_exp hβ_k, hexp_α, hexp_β]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      dsimp only [α_k, β_k, twopi, twopiI]; field_simp [h2pi0, hk_ne, hden_ne]; ring_nf
      simp only [hI3]; ring
  have hc_summable : Summable (AddCircle.fourierCoeff F) := by
    rw [summable_congr hcoeff, summable_int_iff_summable_nat_and_neg]
    let B : ℝ := ‖1 - q‖ * ‖m' * w‖ / Real.pi
    have hside : ∀ s : ℤ, s = 1 ∨ s = -1 →
        Summable fun n : ℕ ↦ c (s * ((n : ℤ) + 1)) := fun s hs ↦ by
      refine (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
        B).of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop (Nat.ceil (2 * ‖m' * w‖))] with n hn
      have hk_ne : s * ((n : ℤ) + 1) ≠ 0 :=
        mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) (by omega)
      have h_big : 2 * ‖m' * w‖ ≤ (n : ℝ) + 1 :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right_of_le hn)
      have hnorm_k : ‖((s * ((n : ℤ) + 1) : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
        rcases hs with rfl | rfl
        · simp [norm_nat_add_one]
        · simp only [Int.reduceNeg, neg_mul, one_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast,
            Int.cast_one, norm_neg, norm_nat_add_one]
      have hden_ge : ((n : ℝ) + 1) / 2 ≤ ‖m' * w + Complex.I * (s * ((n : ℤ) + 1) : ℤ)‖ := by
        have htri := norm_sub_norm_le (Complex.I * ((s * ((n : ℤ) + 1) : ℤ) : ℂ)) (-(m' * w))
        rw [sub_neg_eq_add, add_comm (Complex.I * _), norm_neg, norm_mul, Complex.norm_I, one_mul,
          hnorm_k] at htri
        linarith
      dsimp [c, B, twopi]; rw [ite_eq_right hk_ne]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, ← norm_mul m' w,
        norm_mul, norm_mul, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, hnorm_k]
      have h2pin : 0 < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
      have hbound_step : ‖1 - q‖ * (‖m'‖ * ‖w‖ / (2 * Real.pi * ((n : ℝ) + 1) *
            ‖m' * w + Complex.I * (s * ((n : ℤ) + 1) : ℤ)‖)) ≤
          ‖1 - q‖ * (‖m'‖ * ‖w‖ / (2 * Real.pi * ((n : ℝ) + 1) * (((n : ℝ) + 1) / 2))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg m') (norm_nonneg w))
            (mul_pos h2pin (by positivity)) (mul_le_mul_of_nonneg_left hden_ge h2pin.le))
          (norm_nonneg _)
      refine hbound_step.trans_eq ?_
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [Real.pi_ne_zero]
    exact ⟨(summable_nat_add_iff 1).mp (by simpa using hside 1 (Or.inl rfl)),
      (summable_nat_add_iff 1).mp (by simpa [neg_add_rev] using hside (-1) (Or.inr rfl))⟩
  have hfourier := AddCircle.hasSum_fourier_series_apply_of_summable hc_summable (α : UnitAddCircle)
  rw [show F (α : UnitAddCircle) = f α from
    AddCircle.liftIco_coe_apply (f := f) (a := 0) (p := 1) (x := α) ⟨hα0.le, by linarith⟩]
    at hfourier
  simp_rw [hcoeff] at hfourier; have hscaled := hfourier.mul_left (1 - q)⁻¹
  rw [show (1 - q)⁻¹ * f α = Complex.exp (-twopi * m' * α * w) / (1 - q) + (α : ℂ) by
    dsimp [f]; field_simp [h1q_ne]; ring] at hscaled
  have hsplit := hscaled.nat_add_neg; rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hsplit
  have hterm0 : (1 - q)⁻¹ * (c 0 • AddCircle.fourier 0 (α : UnitAddCircle)) =
      1 / (twopi * m' * w) + 1 / 2 := by
    rw [AddCircle.fourier_coe_apply]; dsimp [c]
    simp only [Int.cast_zero, mul_zero, zero_mul, div_one, Complex.exp_zero]; field_simp [h1q_ne]
  simp only [Nat.cast_zero, neg_zero] at hsplit
  rw [hterm0] at hsplit
  rw [show Complex.exp (-twopi * m' * α * w) / (1 - q) + (α : ℂ) + (1 / (twopi * m' * w) + 1 / 2) -
        ((1 / (twopi * m' * w) + 1 / 2) + (1 / (twopi * m' * w) + 1 / 2)) =
      Complex.exp (-2 * Real.pi * ((m : ℂ) + 1) * α * w) /
          (1 - Complex.exp (-2 * Real.pi * ((m : ℂ) + 1) * w)) -
        1 / (2 * Real.pi * ((m : ℂ) + 1) * w) + (bernoulliFun 1 α : ℂ) by
      dsimp [m', q, twopi]; rw [bernoulliFun_one]; push_cast; ring] at hsplit
  refine hsplit.congr_fun fun n ↦ ?_
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]; dsimp [c, m', twopi]
  rw [ite_eq_right (by omega : ((n : ℤ) + 1) ≠ 0), ite_eq_right (by omega : (-((n : ℤ) + 1)) ≠ 0)]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg, div_one]
  congr 1 <;> field_simp [h1q_ne]

private lemma norm_sq_mul_add_sq_ge {w : ℂ} (hw : 0 < w.re) :
    ∃ cw : ℝ, 0 < cw ∧ ∀ m n : ℕ, cw * (((m : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2) ≤
        ‖(((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2)‖ := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hnot_nonpos : ∀ t : ℝ, 0 ≤ t → t * w ^ 2 + 1 ≠ 0 := fun t ht h ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · norm_num at h
    · have hw2_neg : w ^ 2 = ((-1 / t : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
        exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr ht_pos.ne')
          (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left h)
      have harg_w := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
      have harg_w2 : (w ^ 2).arg = 2 * w.arg := by
        rw [sq, Complex.arg_mul hw0 hw0 (by constructor <;> linarith [harg_w.1, harg_w.2]), two_mul]
      rw [hw2_neg, Complex.arg_ofReal_of_neg (div_neg_of_neg_of_pos (by norm_num) ht_pos)]
        at harg_w2; linarith [harg_w.2, Real.pi_pos]
  let f1 : ℝ → ℝ := fun t ↦ ‖(t : ℂ) * w ^ 2 + 1‖; let f2 : ℝ → ℝ := fun t ↦ ‖w ^ 2 + (t : ℂ)‖
  obtain ⟨t1, ht1_mem, ht1_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (Continuous.norm (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * w ^ 2 + 1)).continuousOn
  obtain ⟨t2, ht2_mem, ht2_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (Continuous.norm (by fun_prop : Continuous fun t : ℝ ↦ w ^ 2 + (t : ℂ))).continuousOn
  have hδ1 : 0 < f1 t1 := norm_pos_iff.mpr (hnot_nonpos t1 ht1_mem.1)
  have hδ2 : 0 < f2 t2 := norm_pos_iff.mpr fun h ↦ by
    rcases eq_or_lt_of_le ht2_mem.1 with ht0 | ht_pos
    · rw [← ht0] at h; simp [pow_ne_zero 2 hw0] at h
    · refine hnot_nonpos t2⁻¹ (inv_nonneg.mpr ht2_mem.1) ?_
      have hmul := congrArg (· * (t2 : ℂ)⁻¹) h
      push_cast at hmul ⊢; field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne'] at hmul ⊢
      linear_combination hmul
  refine ⟨min (f1 t1 / 2) (f2 t2 / 2), by positivity, fun m n ↦ ?_⟩
  let x : ℝ := (m : ℝ) + 1; let y : ℝ := (n : ℝ) + 1; have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  rw [← show (x : ℂ) = (m : ℂ) + 1 by dsimp [x]; push_cast; rfl,
    ← show (y : ℂ) = (n : ℂ) + 1 by dsimp [y]; push_cast; rfl]
  rcases le_total x y with hxy | hyx
  · have ht_mem : (x / y) ^ 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, by have := (div_le_one hy).mpr hxy; nlinarith [div_nonneg hx.le hy.le]⟩
    rw [show (x : ℂ) ^ 2 * w ^ 2 + (y : ℂ) ^ 2 = (y : ℂ) ^ 2 * ((((x / y) ^ 2 : ℝ) : ℂ) * w ^ 2 + 1)
        by push_cast; field_simp [hy.ne'],
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le]
    have hmin := mul_le_mul_of_nonneg_left (ht1_min ht_mem) (sq_nonneg y)
    have hle := mul_le_mul (min_le_left (f1 t1 / 2) (f2 t2 / 2))
      (by nlinarith : x ^ 2 + y ^ 2 ≤ 2 * y ^ 2) (by positivity) (by positivity)
    dsimp [f1] at hmin hle; linarith
  · have ht_mem : (y / x) ^ 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, by have := (div_le_one hx).mpr hyx; nlinarith [div_nonneg hy.le hx.le]⟩
    rw [show (x : ℂ) ^ 2 * w ^ 2 + (y : ℂ) ^ 2 = (x : ℂ) ^ 2 * (w ^ 2 + (((y / x) ^ 2 : ℝ) : ℂ))
        by push_cast; field_simp [hx.ne'],
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have hmin := mul_le_mul_of_nonneg_left (ht2_min ht_mem) (sq_nonneg x)
    have hle := mul_le_mul (min_le_right (f1 t1 / 2) (f2 t2 / 2))
      (by nlinarith : x ^ 2 + y ^ 2 ≤ 2 * x ^ 2) (by positivity) (by positivity)
    dsimp [f2] at hmin hle; linarith

private def isekiDoubleTerm (α β : ℝ) (w : ℂ) (m n : ℕ) : ℂ :=
  2 * w / (Real.pi * (((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2)) *
    (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) *
    (Real.cos (2 * Real.pi * ((n : ℝ) + 1) * α) : ℂ) -
  2 * Complex.I * ((m : ℂ) + 1) * w ^ 2 /
    (Real.pi * ((n : ℂ) + 1) * (((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2)) *
    (Real.sin (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) *
    (Real.sin (2 * Real.pi * ((n : ℝ) + 1) * α) : ℂ)

private lemma exp_two_pi_I_ofReal (x : ℝ) : Complex.exp (2 * Real.pi * Complex.I * x) =
      (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma exp_neg_two_pi_I_ofReal (x : ℝ) : Complex.exp (-2 * Real.pi * Complex.I * x) =
      (Real.cos (2 * Real.pi * x) : ℂ) - (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * x = ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]; ring

private lemma isekiDoubleTerm_sub_swap {α β : ℝ} {w : ℂ} (hw : 0 < w.re) (m n : ℕ) :
    isekiDoubleTerm α β w m n - isekiDoubleTerm (1 - β) α w⁻¹ n m = -2 * Complex.I / Real.pi *
        ((Real.sin (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) / ((m : ℂ) + 1)) *
        ((Real.sin (2 * Real.pi * ((n : ℝ) + 1) * α) : ℂ) / ((n : ℂ) + 1)) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  obtain ⟨_, _, hbound1⟩ := norm_sq_mul_add_sq_ge hw
  have hD : ((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hbound1 m n))
  have hD_inv : ((n : ℂ) + 1) ^ 2 * w⁻¹ ^ 2 + ((m : ℂ) + 1) ^ 2 =
      (((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2) / w ^ 2 := by
    rw [eq_div_iff hw2, add_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0]; ring
  have harg : 2 * Real.pi * ((m : ℝ) + 1) * (1 - β) =
      ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * ((m : ℝ) + 1) * β := by push_cast; ring
  have hw_inv_sq : (w⁻¹ ^ 2 * w ^ 2 : ℂ) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
  dsimp [isekiDoubleTerm]
  rw [harg, Real.cos_nat_mul_two_pi_sub, Real.sin_nat_mul_two_pi_sub, Complex.ofReal_neg,
    hD_inv, ← mul_div_assoc (Real.pi : ℂ), div_div_eq_mul_div,
    show 2 * w⁻¹ * w ^ 2 = 2 * w by rw [sq, ← mul_assoc, mul_assoc 2, inv_mul_cancel₀ hw0, mul_one],
    ← mul_div_assoc (Real.pi * ((m : ℂ) + 1)), div_div_eq_mul_div,
    mul_assoc (2 * Complex.I * ((n : ℂ) + 1)) (w⁻¹ ^ 2) (w ^ 2), hw_inv_sq, mul_one]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hpi0, hm1, hn1]
  have hD_cancel : (((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2)⁻¹ *
      (((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2) = 1 := inv_mul_cancel₀ hD
  linear_combination (-Complex.I * (Real.sin (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) *
    (Real.sin (2 * Real.pi * ((n : ℝ) + 1) * α) : ℂ)) * hD_cancel

private lemma abel_telescoping_bound {a b : ℕ → ℂ} {f : ℕ → ℝ} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) {M L : ℕ} (hML : M ≤ L)
    (ha : ∀ k, M ≤ k → ‖∑ n ∈ Ico M k, a n‖ ≤ C) (hbL : ‖b L‖ ≤ D * f L)
    (hb_diff : ∀ n, M ≤ n → ‖b (n + 1) - b n‖ ≤ D * (f n - f (n + 1))) (_hfL : 0 ≤ f L) :
    ‖∑ n ∈ Ico M L, a n * b n‖ ≤ C * D * f M := by
  refine (norm_sum_abel_le hML ha).trans ?_
  have hdiff : (∑ n ∈ Ico M L, ‖b (n + 1) - b n‖) ≤ D * (f M - f L) := by
    refine (sum_le_sum fun n hn ↦ hb_diff n (Finset.mem_Ico.mp hn).1).trans ?_
    rw [← mul_sum]; have h := Finset.sum_Ico_sub (f := f) hML
    simp only [sum_sub_distrib] at h ⊢; exact mul_le_mul_of_nonneg_left (by linarith) hD
  have hadd : ‖b L‖ + ∑ n ∈ Ico M L, ‖b (n + 1) - b n‖ ≤ D * f M := by linarith [mul_nonneg hD _hfL]
  exact (mul_le_mul_of_nonneg_left hadd hC).trans_eq (by ring)

private lemma isekiDoubleTerm_ico_bound {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 < w.re) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m M L : ℕ), M ≤ L → ‖∑ n ∈ Ico M L, isekiDoubleTerm α β w m n‖ ≤
        K * (1 / (((m : ℝ) + 1) ^ 2 + (M : ℝ) ^ 2) +
          ((m : ℝ) + 1) / (((M : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 + (M : ℝ) ^ 2))) := by
  obtain ⟨cw, hcw, hden_ge⟩ := norm_sq_mul_add_sq_ge hw
  let Cα : ℝ := 2 / ‖1 - Complex.exp (2 * Real.pi * Complex.I * α)‖
  let D1 : ℝ := 1 / cw + 3 / cw ^ 2; let D2 : ℝ := 1 / cw + 9 / cw ^ 2
  let K1 : ℝ := (2 * ‖w‖ / Real.pi) * (Cα * D1); let K2 : ℝ := (2 * ‖w‖ ^ 2 / Real.pi) * (Cα * D2)
  refine ⟨K1 + K2, by positivity, fun m M L hML ↦ ?_⟩
  let p : ℕ → ℝ := fun n ↦ (n : ℝ) + 1; let pC : ℕ → ℂ := fun n ↦ (n : ℂ) + 1
  let A : ℝ := p m ^ 2; let AM : ℝ := A + (M : ℝ) ^ 2
  have hAM_pos : 0 < AM := by dsimp [AM, A, p]; positivity
  have hAM_le : ∀ k : ℕ, M ≤ k + 1 → AM ≤ A + p k ^ 2 := fun k hk ↦ by
    dsimp [AM, p]; have : (M : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  let c1 : ℂ := 2 * w * (Real.cos (2 * Real.pi * p m * β) : ℂ) / Real.pi
  let c2 : ℂ := -2 * Complex.I * pC m * w ^ 2 * (Real.sin (2 * Real.pi * p m * β) : ℂ) / Real.pi
  let u : ℕ → ℂ := fun n ↦ 1 / pC n; let g1 : ℕ → ℂ := fun n ↦ 1 / (pC m ^ 2 * w ^ 2 + pC n ^ 2)
  let g2 : ℕ → ℂ := fun n ↦ u n * g1 n
  have hc1_le : ‖c1‖ ≤ 2 * ‖w‖ / Real.pi := by
    dsimp [c1]; simp only [norm_div, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg zero_le_two (norm_nonneg w)) (Real.abs_cos_le_one _))
      Real.pi_pos.le
  have hc2_le : ‖c2‖ ≤ 2 * p m * ‖w‖ ^ 2 / Real.pi := by
    dsimp [c2, p, pC]; simp only [norm_div, norm_mul, norm_neg, norm_pow,
      (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, norm_nat_add_one]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) Real.pi_pos.le
  have hd_ne : ∀ n : ℕ, pC m ^ 2 * w ^ 2 + pC n ^ 2 ≠ 0 :=
    fun n ↦ norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge m n))
  let f1 : ℕ → ℝ := fun n ↦ 1 / (A + p n ^ 2)
  have hf1_sub : ∀ n : ℕ, f1 n - f1 (n + 1) =
      (2 * p n + 1) / ((A + p (n + 1) ^ 2) * (A + p n ^ 2)) := fun n ↦ by
    dsimp [f1, p]; push_cast
    have h1 : A + ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have h2 : A + ((n : ℝ) + 1 + 1) ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hg1_le : ∀ n : ℕ, ‖g1 n‖ ≤ (1 / cw) * f1 n := fun n ↦ by
    dsimp [g1, f1, A, p, pC]; rw [norm_div, norm_one]
    exact (one_div_le_one_div_of_le (by positivity) (hden_ge m n)).trans_eq
      (by simp only [one_div, mul_inv])
  have hg1_diff : ∀ n : ℕ, ‖g1 (n + 1) - g1 n‖ ≤ (3 / cw ^ 2) * (f1 n - f1 (n + 1)) := fun n ↦ by
    dsimp [g1]; rw [div_sub_div _ _ (hd_ne (n + 1)) (hd_ne n), one_mul, mul_one,
      add_sub_add_left_eq_sub, norm_div, norm_mul, hf1_sub]
    have hdiff_n : ‖pC n ^ 2 - pC (n + 1) ^ 2‖ ≤ 3 * p n := by
      rw [show pC n ^ 2 - pC (n + 1) ^ 2 = ((-(2 * p n + 1) : ℝ) : ℂ) by
          dsimp [pC, p]; push_cast; ring, Complex.norm_real,
        Real.norm_of_nonpos (by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) n])]
      dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden_prod : cw ^ 2 * (A + p (n + 1) ^ 2) * (A + p n ^ 2) ≤
        ‖pC m ^ 2 * w ^ 2 + pC (n + 1) ^ 2‖ * ‖pC m ^ 2 * w ^ 2 + pC n ^ 2‖ := by
      have := mul_le_mul (hden_ge m (n + 1)) (hden_ge m n) (by positivity) (by positivity)
      dsimp [A, p, pC]; linarith
    have h2n : p n ≤ 2 * p n + 1 := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (div_le_div₀ (by positivity) hdiff_n (by positivity) hden_prod).trans ?_
    have hrew : 3 * p n / (cw ^ 2 * (A + p (n + 1) ^ 2) * (A + p n ^ 2)) =
        (3 / cw ^ 2) * (p n / ((A + p (n + 1) ^ 2) * (A + p n ^ 2))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew]; gcongr
  have habel_apply : ∀ {c : ℂ} {cB : ℝ} {tr : ℕ → ℝ} {g : ℕ → ℂ} {f : ℕ → ℝ} {D : ℝ},
      0 ≤ cB → 0 ≤ D → ‖c‖ ≤ cB → (∀ k, M ≤ k → ‖∑ n ∈ Ico M k, (tr n : ℂ)‖ ≤ Cα) →
      ‖g L‖ ≤ D * f L → (∀ n, M ≤ n → ‖g (n + 1) - g n‖ ≤ D * (f n - f (n + 1))) → 0 ≤ f L →
      ‖c * ∑ n ∈ Ico M L, (tr n : ℂ) * g n‖ ≤ (cB * (Cα * D)) * f M :=
    fun hc hD hcb htr hgL hgd hfL ↦ by
      rw [norm_mul]
      exact (mul_le_mul hcb (abel_telescoping_bound (by positivity) hD hML htr hgL hgd hfL)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum1 : ‖c1 * ∑ n ∈ Ico M L, (Real.cos (2 * Real.pi * p n * α) : ℂ) * g1 n‖ ≤ K1 / AM := by
    have hf1_le : f1 M ≤ 1 / AM :=
      one_div_le_one_div_of_le hAM_pos (by dsimp [AM, p]; nlinarith [Nat.cast_nonneg (α := ℝ) M])
    refine (habel_apply (D := D1) (by positivity) (by positivity) hc1_le
      (fun k _ ↦ (norm_sum_trig_two_pi_Ico_le hα0 hα1 M k).1)
      ((hg1_le L).trans (mul_le_mul_of_nonneg_right
        (by dsimp [D1]; linarith [show 0 ≤ 3 / cw ^ 2 by positivity]) (by dsimp [f1]; positivity)))
      (fun n _ ↦ (hg1_diff n).trans (mul_le_mul_of_nonneg_right
        (by dsimp [D1]; linarith [show 0 ≤ 1 / cw by positivity]) (sub_nonneg.mpr
          (one_div_le_one_div_of_le (by positivity)
            (by dsimp [p]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])))))
      (by dsimp [f1]; positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left hf1_le (by positivity)).trans_eq
      (by dsimp [K1, D1]; simp only [div_eq_mul_inv, one_mul])
  let f2 : ℕ → ℝ := fun n ↦ (1 / AM) * (1 / p n)
  have hf2_sub : ∀ n : ℕ, f2 n - f2 (n + 1) = (1 / AM) * (1 / (p n * p (n + 1))) := fun n ↦ by
    dsimp [f2, p]; rw [← mul_sub]; congr 1
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0)]
    push_cast; ring
  have hg2_diff : ∀ n : ℕ, M ≤ n → ‖g2 (n + 1) - g2 n‖ ≤ D2 * (f2 n - f2 (n + 1)) := fun n hMn ↦ by
    have hud : ‖u (n + 1) - u n‖ = 1 / (p n * p (n + 1)) := by
      rw [show u (n + 1) - u n = (-1 : ℂ) / (pC n * pC (n + 1)) by
          dsimp [u, pC]; push_cast
          field_simp [(by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0),
            (by exact_mod_cast Nat.succ_ne_zero (n + 1) : (n : ℂ) + 1 + 1 ≠ 0)]
          ring, norm_div, norm_neg, norm_one, norm_mul]
      dsimp [p, pC]; rw [norm_nat_add_one, norm_nat_add_one]
    have ht1 : ‖u (n + 1)‖ * ‖g1 (n + 1) - g1 n‖ ≤ (9 / cw ^ 2) * (f2 n - f2 (n + 1)) := by
      have hu1 : ‖u (n + 1)‖ = 1 / p (n + 1) := by
        dsimp [u, p, pC]; rw [norm_div, norm_one, norm_nat_add_one]
      have h3x : 2 * p n + 1 ≤ 3 * p n := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hden_le : AM * p n ^ 2 ≤ (A + p (n + 1) ^ 2) * (A + p n ^ 2) :=
        mul_le_mul (hAM_le (n + 1) (by omega)) (le_add_of_nonneg_left (by dsimp [A]; positivity))
          (by positivity) (by positivity)
      rw [hu1, hf2_sub]
      refine (mul_le_mul_of_nonneg_left (hg1_diff n) (by dsimp [p]; positivity)).trans ?_
      rw [hf1_sub]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h3x
        (by positivity) hden_le) (by positivity)) (by positivity)).trans_eq ?_
      have hpn0 : p n ≠ 0 := by dsimp [p]; positivity
      have hpn1 : p (n + 1) ≠ 0 := by dsimp [p]; positivity
      have h3p : 3 * p n / (AM * p n ^ 2) = 3 / (AM * p n) := by field_simp [hpn0]
      rw [h3p]
      field_simp [hpn0, hpn1, hAM_pos.ne', hcw.ne']; ring
    have ht2 : ‖u (n + 1) - u n‖ * ‖g1 n‖ ≤ (1 / cw) * (f2 n - f2 (n + 1)) := by
      rw [hud, hf2_sub]; refine (mul_le_mul_of_nonneg_left
        ((hg1_le n).trans (mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hAM_pos (hAM_le n (by omega))) (by positivity)))
        (by dsimp [p]; positivity)).trans_eq (by ring)
    rw [show g2 (n + 1) - g2 n = u (n + 1) * (g1 (n + 1) - g1 n) + (u (n + 1) - u n) * g1 n by
      dsimp [g2]; ring]
    exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans
      ((add_le_add ht1 ht2).trans_eq (by dsimp [D2]; ring))
  have hsum2 : ‖c2 * ∑ n ∈ Ico M L, (Real.sin (2 * Real.pi * p n * α) : ℂ) * g2 n‖ ≤
      K2 * (p m / (p M * AM)) := by
    refine (habel_apply (D := D2) (by dsimp [p]; positivity) (by positivity) hc2_le
      (fun k _ ↦ (norm_sum_trig_two_pi_Ico_le hα0 hα1 M k).2)
      (by dsimp [g2, u, pC]; rw [norm_mul, norm_div, norm_one, norm_nat_add_one]
          have hL := (hg1_le L).trans (mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le hAM_pos (hAM_le L (by omega))) (by positivity))
          have hgoal : D2 * f2 L = (1 / ((L : ℝ) + 1)) * (D2 * (1 / AM)) := by dsimp [f2, p]; ring
          rw [hgoal]
          exact mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right
            (by dsimp [D2]; linarith [show (0 : ℝ) ≤ 9 / cw ^ 2 by positivity]) (by positivity)))
            (by positivity))
      hg2_diff (by positivity)).trans_eq (by dsimp [K2, D2, f2]; ring)
  have hsplit : ∑ n ∈ Ico M L, isekiDoubleTerm α β w m n =
      c1 * (∑ n ∈ Ico M L, (Real.cos (2 * Real.pi * p n * α) : ℂ) * g1 n) +
        c2 * (∑ n ∈ Ico M L, (Real.sin (2 * Real.pi * p n * α) : ℂ) * g2 n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by
      dsimp [isekiDoubleTerm, c1, c2, g1, g2, u, p, pC]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hsum1 hsum2).trans ?_); dsimp [AM, A, p] at *
  have h1 : 0 ≤ 1 / (((m : ℝ) + 1) ^ 2 + (M : ℝ) ^ 2) := by positivity
  have h2 : 0 ≤ ((m : ℝ) + 1) / (((M : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 + (M : ℝ) ^ 2)) := by positivity
  linarith [mul_nonneg (show 0 ≤ K1 by positivity) h2, mul_nonneg (show 0 ≤ K2 by positivity) h1,
    show K1 / (((m : ℝ) + 1) ^ 2 + (M : ℝ) ^ 2) = K1 * (1 / (((m : ℝ) + 1) ^ 2 +
      (M : ℝ) ^ 2)) by ring]

private lemma isekiDoubleTerm_hasSum_and_tail {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 < w.re) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ m : ℕ, Summable (isekiDoubleTerm α β w m)) ∧ (∀ m N : ℕ, m < N →
        ‖∑' n : ℕ, isekiDoubleTerm α β w m (n + N)‖ ≤ C / (((m : ℝ) + 1) ^ 2 + (N : ℝ) ^ 2)) := by
  obtain ⟨K, hK, hico_bound⟩ := isekiDoubleTerm_ico_bound (β := β) hα0 hα1 hw
  have hsummable : ∀ m : ℕ, Summable (isekiDoubleTerm α β w m) := fun m ↦ by
    rw [← summable_nat_add_iff 1]; let B : ℝ := K * (1 + ((m : ℝ) + 1))
    refine (by simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left B :
      Summable fun k : ℕ ↦ B / ((k : ℝ) + 1) ^ 2).of_norm_bounded fun k ↦ ?_
    have hico1 : (∑ n ∈ Ico (k + 1) (k + 2), isekiDoubleTerm α β w m n) =
        isekiDoubleTerm α β w m (k + 1) := by
      rw [Finset.sum_Ico_succ_top (le_refl (k + 1)), Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [← hico1]; refine (hico_bound m (k + 1) (k + 2) (by omega)).trans ?_
    have hk1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hden1 : ((k : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [sq_nonneg ((m : ℝ) + 1)]
    have hden2 : ((k : ℝ) + 1) ^ 2 ≤
        (((k + 1 : ℕ) : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    exact ((mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le hk1 hden1)
      (div_le_div_of_nonneg_left (by positivity) hk1 hden2)) hK)).trans_eq (by dsimp [B]; ring)
  refine ⟨2 * K, by positivity, hsummable, fun m N hmN ↦ ?_⟩
  refine le_of_tendsto ((continuous_norm.tendsto _).comp
    ((summable_nat_add_iff N).mpr (hsummable m)).hasSum.tendsto_sum_nat)
    (Eventually.of_forall fun L ↦ ?_)
  dsimp only [Function.comp_apply]; rw [show (∑ k ∈ range L, isekiDoubleTerm α β w m (k + N)) =
      ∑ n ∈ Ico N (N + L), isekiDoubleTerm α β w m n by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun k _ ↦ by ring_nf]
  refine (hico_bound m N (N + L) (by omega)).trans ?_
  have hle1 : ((m : ℝ) + 1) / (((N : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 + (N : ℝ) ^ 2)) ≤
      1 / (((m : ℝ) + 1) ^ 2 + (N : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN.le
    nlinarith [sq_nonneg ((m : ℝ) + 1), sq_nonneg (N : ℝ)]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hle1 _) hK).trans_eq
    (by simp only [div_eq_mul_inv]; ring)

private lemma norm_exp_shift_eq (a b : ℝ) (w : ℂ) (n : ℕ) :
    ‖exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * b))‖ =
      Real.exp (-2 * Real.pi * a * w.re) * Real.exp (-2 * Real.pi * w.re) ^ n := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; simp [mul_assoc]; ring

private lemma summable_neg_log_one_sub_exp_shift {a b : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    Summable fun n : ℕ ↦ -log (1 - exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * b))) := by
  let r : ℝ := Real.exp (-2 * Real.pi * a * w.re); let rw_r : ℝ := Real.exp (-2 * Real.pi * w.re)
  have hr_lt : r < 1 := by
    rw [Real.exp_lt_one_iff]; simpa [mul_assoc] using neg_two_pi_mul_neg (mul_pos ha hw)
  have hrw : rw_r < 1 := by rw [Real.exp_lt_one_iff]; exact neg_two_pi_mul_neg hw
  refine (((summable_geometric_of_lt_one (Real.exp_pos _).le hrw).mul_left
    (r * (1 - r)⁻¹)).congr fun n ↦ by ring :
    Summable fun n : ℕ ↦ r * rw_r ^ n / (1 - r)).of_norm_bounded fun n ↦ ?_
  rw [norm_neg]; have h1 : rw_r ^ n ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hrw.le
  refine (norm_log_one_sub_le_div
    (by rw [norm_exp_shift_eq]; nlinarith [Real.exp_pos (-2 * Real.pi * a * w.re)])).trans ?_
  rw [norm_exp_shift_eq]; exact div_le_div_of_nonneg_left (by positivity) (by linarith)
    (by nlinarith [Real.exp_pos (-2 * Real.pi * a * w.re)])

private def lambertShiftTerm (a b : ℝ) (w : ℂ) (m : ℕ) : ℂ :=
  (exp (-2 * Real.pi * I * ((m : ℂ) + 1) * b) *
    (exp (-2 * Real.pi * ((m : ℂ) + 1) * a * w) /
      (1 - exp (-2 * Real.pi * ((m : ℂ) + 1) * w)))) / ((m : ℂ) + 1)

private lemma hasSum_lambert_shift {a b : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    HasSum (lambertShiftTerm a b w)
      (∑' n : ℕ, -log (1 - exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * b)))) := by
  let z : ℕ → ℂ := fun n ↦ exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * b))
  let r : ℝ := Real.exp (-2 * Real.pi * a * w.re); let rw_r : ℝ := Real.exp (-2 * Real.pi * w.re)
  have hr_pos : 0 < r := Real.exp_pos _; have hrw_pos : 0 < rw_r := Real.exp_pos _
  have hr_lt : r < 1 := by
    rw [Real.exp_lt_one_iff]; simpa [mul_assoc] using neg_two_pi_mul_neg (mul_pos ha hw)
  have hrw : rw_r < 1 := by rw [Real.exp_lt_one_iff]; exact neg_two_pi_mul_neg hw
  have hqn_lt : ∀ n : ℕ, r * rw_r ^ n < 1 := fun n ↦ by
    have : rw_r ^ n ≤ 1 := pow_le_one₀ hrw_pos.le hrw.le; nlinarith
  have hq_nn : ∀ n : ℕ, 0 ≤ r * rw_r ^ n := fun n ↦ mul_nonneg hr_pos.le (pow_nonneg hrw_pos.le n)
  let q : ℝ := max r rw_r
  have hq_nonneg : 0 ≤ q := le_max_of_le_left hr_pos.le
  have hq_lt : q < 1 := max_lt hr_lt hrw
  have hprod : Summable (Function.uncurry fun n m : ℕ ↦ z n ^ (m + 1) / ((m : ℂ) + 1)) := by
    refine (Summable.mul_of_nonneg ((summable_geometric_of_lt_one hrw_pos.le hrw).mul_left r)
      (summable_geometric_of_lt_one hq_nonneg hq_lt) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).of_norm_bounded fun p ↦ ?_
    dsimp [Function.uncurry]; rw [norm_div, norm_pow, norm_exp_shift_eq, norm_nat_add_one]
    refine (div_le_self (pow_nonneg (hq_nn p.1) _)
      (by linarith [Nat.cast_nonneg (α := ℝ) p.2])).trans ?_
    rw [pow_succ']; refine mul_le_mul_of_nonneg_left ?_ (hq_nn p.1)
    refine pow_le_pow_left₀ (hq_nn p.1) ?_ p.2
    calc r * rw_r ^ p.1 ≤ r * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hrw_pos.le hrw.le (n := p.1)) hr_pos.le
      _ = r := mul_one r
      _ ≤ q := le_max_left r rw_r
  have hterm : ∀ m : ℕ,
      (∑' n : ℕ, z n ^ (m + 1) / ((m : ℂ) + 1)) = lambertShiftTerm a b w m := fun m ↦ by
    dsimp [lambertShiftTerm]
    have hgeom_eq := (((hasSum_geometric_of_norm_lt_one
      (norm_exp_neg_two_pi_nat_mul_lt_one m hw)).mul_left
        (exp (-2 * Real.pi * I * ((m : ℂ) + 1) * b) *
          exp (-2 * Real.pi * ((m : ℂ) + 1) * a * w))).div_const ((m : ℂ) + 1)).tsum_eq
    rw [← div_eq_mul_inv] at hgeom_eq
    refine (tsum_congr fun n ↦ ?_).trans (hgeom_eq.trans (by ring))
    dsimp [z]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsum_m : Summable (lambertShiftTerm a b w) := hprod.prod_symm.prod.congr hterm
  refine hsum_m.hasSum_iff.mpr ?_
  rw [tsum_congr fun n ↦ (Complex.hasSum_taylorSeries_neg_log'
    (by rw [norm_exp_shift_eq]; exact hqn_lt n)).tsum_eq.symm, ← hprod.tsum_comm]
  exact tsum_congr fun m ↦ (hterm m).symm

private lemma isekiLambdaThree_eq_tsum_and_tendsto {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, ∑ n ∈ range N, isekiDoubleTerm α β w m n) atTop
      (𝓝 (isekiLambdaThree α β w - (Real.pi : ℂ) / w * (bernoulliFun 2 β : ℂ) -
        2 * (Real.pi : ℂ) * I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ))) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨C, hC, hsummable_n, htail_n⟩ := isekiDoubleTerm_hasSum_and_tail (β := β) hα0 hα1 hw
  obtain ⟨_, _, hbd⟩ := norm_sq_mul_add_sq_ge hw
  have h1α0 : 0 < 1 - α := sub_pos.mpr hα1; have h1α1 : 1 - α < 1 := sub_lt_self 1 hα0
  let term1 := lambertShiftTerm α (-β) w; let term2 := lambertShiftTerm (1 - α) β w
  have hterm_eq : ∀ m : ℕ, (∑' n : ℕ, isekiDoubleTerm α β w m n) = term1 m + term2 m -
      (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) / (Real.pi * w * ((m : ℂ) + 1) ^ 2) +
      2 * I * (bernoulliFun 1 α : ℂ) *
        (Real.sin (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) / ((m : ℂ) + 1) := by
    intro m; have hcomb := (((partial_fraction_exp_neg_two_pi m hα0 hα1 hw).mul_left
        (exp (2 * Real.pi * I * ((m : ℂ) + 1) * β))).add
      ((partial_fraction_exp_neg_two_pi m h1α0 h1α1 hw).mul_left
        (exp (-2 * Real.pi * I * ((m : ℂ) + 1) * β)))).div_const ((m : ℂ) + 1)
    have hcomb' : HasSum (isekiDoubleTerm α β w m) _ := hcomb.congr_fun fun n ↦ ?_; swap
    · have hden_sq : ((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hbd m n))
      set d1 : ℂ := ((m : ℂ) + 1) * w + I * ((n : ℂ) + 1)
      set d2 : ℂ := ((m : ℂ) + 1) * w + I * -((n : ℂ) + 1)
      have hfac1 : ((m : ℂ) + 1) ^ 2 * w ^ 2 + ((n : ℂ) + 1) ^ 2 = d1 * d2 := by
        dsimp only [d1, d2]; ring_nf; simp only [Complex.I_sq]; ring
      have hd1 : d1 ≠ 0 := fun h ↦ hden_sq (by rw [hfac1, h, zero_mul])
      have hd2 : d2 ≠ 0 := fun h ↦ hden_sq (by rw [hfac1, h, mul_zero])
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [show 2 * (Real.pi : ℂ) * I * ((n : ℂ) + 1) * ((1 - α : ℝ) : ℂ) =
            -2 * Real.pi * I * ((n : ℂ) + 1) * α + ((n + 1 : ℕ) : ℤ) * (2 * Real.pi * I) by
            push_cast; ring, exp_add_int_two_pi_I,
        show 2 * (Real.pi : ℂ) * I * (-((n : ℂ) + 1)) * ((1 - α : ℝ) : ℂ) =
            2 * Real.pi * I * ((n : ℂ) + 1) * α + (-((n + 1 : ℕ) : ℤ) : ℤ) * (2 * Real.pi * I) by
            push_cast; ring, exp_add_int_two_pi_I,
        show 2 * (Real.pi : ℂ) * I * (-((n : ℂ) + 1)) * α = -2 * Real.pi * I * ((n : ℂ) + 1) * α by
          ring]
      simp_rw [show ∀ (k : ℕ) (x : ℝ), exp (2 * Real.pi * I * ((k : ℂ) + 1) * x) =
          (Real.cos (2 * Real.pi * ((k : ℝ) + 1) * x) : ℂ) +
            (Real.sin (2 * Real.pi * ((k : ℝ) + 1) * x) : ℂ) * I from fun k x ↦ by
          simpa [mul_assoc] using exp_two_pi_I_ofReal (((k : ℝ) + 1) * x),
        show ∀ (k : ℕ) (x : ℝ), exp (-2 * Real.pi * I * ((k : ℂ) + 1) * x) =
          (Real.cos (2 * Real.pi * ((k : ℝ) + 1) * x) : ℂ) -
            (Real.sin (2 * Real.pi * ((k : ℝ) + 1) * x) : ℂ) * I from fun k x ↦ by
          simpa [mul_assoc] using exp_neg_two_pi_I_ofReal (((k : ℝ) + 1) * x)]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      dsimp [isekiDoubleTerm]; rw [hfac1]; field_simp [hpi0, hm1, hn1, hd1, hd2]
      dsimp only [d1, d2]; ring_nf; simp only [Complex.I_sq, hI3]; ring
    rw [hcomb'.tsum_eq]; dsimp [term1, term2, lambertShiftTerm]
    rw [show -2 * (Real.pi : ℂ) * I * ((m : ℂ) + 1) * ((-β : ℝ) : ℂ) =
        2 * Real.pi * I * ((m : ℂ) + 1) * β by push_cast; ring, bernoulliFun_one_sub_complex]
    have hexp_p := exp_two_pi_I_ofReal (((m : ℝ) + 1) * β)
    have hexp_n := exp_neg_two_pi_I_ofReal (((m : ℝ) + 1) * β)
    push_cast at hexp_p hexp_n; simp only [← mul_assoc] at hexp_p hexp_n; rw [hexp_p, hexp_n]
    simp only [div_eq_mul_inv, mul_inv, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    rw [sq ((m : ℂ) + 1), mul_inv]; ring
  have hlam : HasSum (fun m ↦ term1 m + term2 m) (isekiLambdaThree α β w) := by
    have hsum_eq : isekiLambdaThree α β w =
        (∑' n : ℕ, -log (1 - exp (-2 * Real.pi * (((n : ℂ) + α) * w + I * (-β : ℝ))))) +
        (∑' n : ℕ, -log (1 - exp (-2 * Real.pi * (((n : ℂ) + (1 - α : ℝ)) * w + I * β)))) := by
      rw [isekiLambdaThree_def, ← tsum_neg,
        ← (summable_neg_log_one_sub_exp_shift (b := -β) hα0 hw).tsum_add
          (summable_neg_log_one_sub_exp_shift (b := β) h1α0 hw)]
      congr 1; ext n; push_cast; ring
    rw [hsum_eq]; exact (hasSum_lambert_shift hα0 hw).add (hasSum_lambert_shift h1α0 hw)
  have hcos : HasSum (fun m : ℕ ↦
      (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) / (Real.pi * w * ((m : ℂ) + 1) ^ 2))
      ((Real.pi : ℂ) / w * (bernoulliFun 2 β : ℂ)) := by
    have hs := (Complex.hasSum_ofReal.mpr (hasSum_one_div_sq_mul_cos ⟨hβ0.le, hβ1.le⟩)).div_const
      ((Real.pi : ℂ) * w)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one] at hs
    have h_rhs : ((Real.pi : ℂ) ^ 2 * (bernoulliFun 2 β : ℂ)) / ((Real.pi : ℂ) * w) =
        (Real.pi : ℂ) / w * (bernoulliFun 2 β : ℂ) := by field_simp [hpi0, hw0]
    rw [h_rhs] at hs
    exact hs.congr_fun fun m ↦ by
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      push_cast; field_simp [hpi0, hw0, hm1]
  have hsin : Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, 2 * Complex.I * (bernoulliFun 1 α : ℂ) *
      (Real.sin (2 * Real.pi * ((m : ℝ) + 1) * β) : ℂ) / ((m : ℂ) + 1)) atTop
      (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ))) := by
    rw [← show 2 * Complex.I * (bernoulliFun 1 α : ℂ) * ((-Real.pi * bernoulliFun 1 β : ℝ) : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) *
          (bernoulliFun 1 β : ℂ) by push_cast; ring]
    refine (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_sum_range_sin_div_nat_add_one hβ0 hβ1))).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]; rw [Complex.ofReal_sum, mul_sum]
    exact sum_congr rfl fun m _ ↦ by push_cast; ring
  have hrow : Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, ∑' n : ℕ, isekiDoubleTerm α β w m n) atTop
      (𝓝 (isekiLambdaThree α β w - (Real.pi : ℂ) / w * (bernoulliFun 2 β : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ))) := by
    have hcomb := (hlam.tendsto_sum_nat.sub hcos.tendsto_sum_nat).add hsin
    convert hcomb using 1
    · ext N; rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun m _ ↦ hterm_eq m
    · congr 1; ring
  have htail : Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, ∑' n : ℕ, isekiDoubleTerm α β w m n) -
      (∑ m ∈ range N, ∑ n ∈ range N, isekiDoubleTerm α β w m n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (g := fun N : ℕ ↦ if N = 0 then 0 else C / (N : ℝ)) (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((tendsto_const_nhds (x := C).div_atTop tendsto_natCast_atTop_atTop).congr'
        (by filter_upwards [eventually_ne_atTop 0] with N hN0; simp [hN0])))
    rcases eq_or_ne N 0 with rfl | hN0; · simp
    have hposN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN0, ← sum_sub_distrib,
      sum_congr rfl fun m _ ↦ show
        (∑' n : ℕ, isekiDoubleTerm α β w m n) - (∑ n ∈ range N, isekiDoubleTerm α β w m n) =
          ∑' n : ℕ, isekiDoubleTerm α β w m (n + N) by
        rw [← (hsummable_n m).sum_add_tsum_nat_add N]; ring]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun m hm ↦ (htail_n m N (mem_range.mp hm)).trans
      (div_le_div_of_nonneg_left hC (sq_pos_of_pos hposN)
        (by linarith [sq_nonneg ((m : ℝ) + 1)]))).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    simp only [div_eq_mul_inv]; field_simp [hNR]
  have hsub := hrow.sub htail; rw [sub_zero] at hsub
  exact hsub.congr fun N ↦ by ring

/-- Iseki's three-variable functional equation: for $\alpha, \beta \in (0, 1)$ and
$w \in \mathbb{C}$ with $\mathrm{Re}(w) > 0$,
$\Lambda_3(\alpha, \beta, w) = \Lambda_3(1 - \beta, \alpha, w^{-1}) + g_0(\alpha, \beta, w)$. -/
theorem iseki_functional_equation {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {w : ℂ} (hw : 0 < w.re) :
    isekiLambdaThree α β w = isekiLambdaThree (1 - β) α w⁻¹ + isekiG0Three α β w := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 := isekiLambdaThree_eq_tsum_and_tendsto hα0 hα1 hβ0 hβ1 hw
  have h2 := isekiLambdaThree_eq_tsum_and_tendsto (sub_pos.mpr hβ1) (sub_lt_self 1 hβ0)
    hα0 hα1 (re_inv_pos_of_re_pos hw)
  have hsin1 := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_sum_range_sin_div_nat_add_one hβ0 hβ1)
  have hsin2 := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_sum_range_sin_div_nat_add_one hα0 hα1)
  have hprod_tendsto : Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, ∑ n ∈ range N,
      (isekiDoubleTerm α β w m n - isekiDoubleTerm (1 - β) α w⁻¹ n m)) atTop
      (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ))) := by
    rw [← (show -2 * Complex.I / (Real.pi : ℂ) * ((-Real.pi * bernoulliFun 1 β : ℝ) : ℂ) *
        ((-Real.pi * bernoulliFun 1 α : ℝ) : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ) by
      push_cast; field_simp [hpi0])]
    refine ((tendsto_const_nhds.mul hsin1).mul hsin2).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun n _ ↦ by rw [isekiDoubleTerm_sub_swap hw n m]; push_cast; ring
  have hdiff_tendsto' : Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, ∑ n ∈ range N,
      (isekiDoubleTerm α β w m n - isekiDoubleTerm (1 - β) α w⁻¹ n m)) atTop
      (𝓝 ((isekiLambdaThree α β w - (Real.pi : ℂ) / w * (bernoulliFun 2 β : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 β : ℂ)) -
        (isekiLambdaThree (1 - β) α w⁻¹ - (Real.pi : ℂ) / w⁻¹ * (bernoulliFun 2 α : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (bernoulliFun 1 (1 - β) : ℂ) *
            (bernoulliFun 1 α : ℂ)))) := by
    refine (h1.sub h2).congr fun N ↦ ?_
    rw [Finset.sum_comm (f := fun m n ↦ isekiDoubleTerm (1 - β) α w⁻¹ m n), ← sum_sub_distrib]
    exact sum_congr rfl fun m _ ↦ (sum_sub_distrib ..).symm
  have huniq := tendsto_nhds_unique hdiff_tendsto' hprod_tendsto
  rw [bernoulliFun_one_sub_complex, div_inv_eq_mul] at huniq
  rw [isekiG0Three_def]; linear_combination huniq

end IsekiFunctionalEquation

end ModularForm
