module

public import PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.HerglotzVelocity

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Discrete Subordination Step and Chain Monotonicity

Establishes the uniform second-order discrete subordination-step lower bound
`-M_r (t₂ - t₁)² ≤ Φ_r(g₂, t₂) - Φ_r(g₁, t₁)` whenever `e^{t₁} g₁(𝔻) ⊆ e^{t₂} g₂(𝔻)`
(`0 < t₂ - t₁ ≤ 1 / 10`), and deduces Milin's logarithmic coefficient inequality at `t = 0` for
every normalized univalent subordination chain `(g_t)_{t ≥ 0}` in `Complex.IsSchlicht`.

## Main declarations

* `Complex.exists_subordination_step_deBrangesEnergy_bound`: uniform quadratic discrete
  subordination-step lower bound across `IsSchlicht`.
* `Complex.milin_inequality_of_subordination_chain`: Milin's inequality at `t = 0` for any
  normalized univalent subordination chain `(g_t)_{t ≥ 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology

namespace Complex

section SubordinationRemainderEstimates

private lemma iteratedDeriv_mul_div_factorial_eq_sum_sub {F G H : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (heq : (fun z ↦ F z * G z) =ᶠ[𝓝 (0 : ℂ)] H) (n : ℕ) :
    iteratedDeriv n H 0 / (n.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i F 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (n - i) G 0 / ((n - i).factorial : ℂ)) := by
  rw [← heq.iteratedDeriv_eq n]
  change iteratedDeriv n (F * G) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul hF.contDiffAt hG.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac :
      ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hcho : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  have hine : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hnjne : ((n - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  rw [← hfac]
  field_simp [hcho, hine, hnjne]

private lemma exists_holomorphic_log_unit_ball {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (Metric.ball 0 1) ∧ W 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (W z) = q z := by
  obtain ⟨H, hH⟩ := ((hq.deriv isOpen_ball).div hq hne).isExactOn_ball
  let W : ℂ → ℂ := fun z ↦ H z - H 0
  have hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt W (deriv q z / q z) z :=
    fun z hz ↦ (hH z hz).sub_const (H 0)
  let k : ℂ → ℂ := fun z ↦ q z * Complex.exp (-W z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦ by
    have hqz := hne z hz
    exact (((hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hW z hz).fun_neg.cexp).congr_deriv (by
        field_simp [hqz]
        ring)
  have hk0 : k 0 = 1 := by simp [k, W, hq0]
  refine ⟨W, fun z hz ↦ (hW z hz).differentiableAt.differentiableWithinAt, by simp [W],
    fun z hz ↦ ?_⟩
  have hkz : q z * Complex.exp (-W z) = 1 :=
    (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self one_pos)).trans hk0
  rw [← one_mul (Complex.exp (W z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma eqOn_ball_of_exp_eqOn {A B : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1))
    (hB : DifferentiableOn ℂ B (Metric.ball 0 1))
    (h0 : A 0 = B 0)
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (A z) = Complex.exp (B z)) :
    Set.EqOn A B (Metric.ball 0 1) := by
  intro z hz
  have hderiv0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv (fun u ↦ A u - B u) w = 0 := fun w hw ↦ by
    have hd_sub : HasDerivAt (fun u ↦ A u - B u) (deriv (fun u ↦ A u - B u) w) w :=
      ((hA.sub hB).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hd1 : HasDerivAt (fun u ↦ Complex.exp (A u - B u))
        (Complex.exp (A w - B w) * deriv (fun u ↦ A u - B u) w) w := hd_sub.cexp
    have hev : (fun u ↦ Complex.exp (A u - B u)) =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      rw [Complex.exp_sub, hexp u hu, div_self (Complex.exp_ne_zero _)]
    have hd2 : HasDerivAt (fun u ↦ Complex.exp (A u - B u)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq hev
    have heq := hd1.unique hd2
    exact (mul_eq_zero.mp heq).resolve_left (Complex.exp_ne_zero _)
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (hA.sub hB) hderiv0 hz (mem_ball_self one_pos)
  change A z - B z = A 0 - B 0 at hconst
  linear_combination hconst + h0

private lemma real_exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    have h := Real.add_one_le_exp (-1 / 6 : ℝ)
    linarith
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  have hexp6 : (Real.exp (-1 / 6)) ^ 6 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_natCast_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg]
  rw [hexp6] at hpow
  have hnum : (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
  have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := hnum.trans hpow
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 3) hexp_pos] at hinv
  linarith

private lemma norm_cexp_sub_one_le_three_mul {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ 3 * ‖w‖ := by
  let φ : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * w)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (w * Complex.exp ((s : ℂ) * w)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * w) w s := by
      simpa [one_mul] using ((hasDerivAt_id' s).ofReal_comp.mul_const w)
    exact (hlin.cexp).congr_deriv (mul_comm _ _)
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w * Complex.exp ((s : ℂ) * w)‖ ≤ 3 * ‖w‖ := by
    intro s hs
    rw [norm_mul, Complex.norm_exp]
    have hre : ((s : ℂ) * w).re ≤ 1 := by
      calc
        ((s : ℂ) * w).re ≤ ‖(s : ℂ) * w‖ := Complex.re_le_norm _
        _ = |s| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = s * ‖w‖ := by rw [abs_of_nonneg hs.1]
        _ ≤ 1 * 1 := mul_le_mul hs.2 hw (norm_nonneg w) zero_le_one
        _ = 1 := one_mul 1
    have hexp_le : Real.exp (((s : ℂ) * w).re) ≤ 3 :=
      (Real.exp_le_exp.mpr hre).trans real_exp_one_le_three
    nlinarith [norm_nonneg w]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun s ↦ w * Complex.exp ((s : ℂ) * w))
    (s := Set.Icc (0 : ℝ) 1) (C := 3 * ‖w‖)
    (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt)
    (fun s hs ↦ hbound s hs)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [φ] using hmvt

private lemma norm_cexp_sub_one_sub_le_three_sq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 := by
  let ψ : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * w) - 1 - (s : ℂ) * w
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (w * (Complex.exp ((s : ℂ) * w) - 1)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * w) w s := by
      simpa [one_mul] using ((hasDerivAt_id' s).ofReal_comp.mul_const w)
    exact ((hlin.cexp.sub_const 1).sub hlin).congr_deriv (by ring)
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖w * (Complex.exp ((s : ℂ) * w) - 1)‖ ≤ 3 * ‖w‖ ^ 2 := by
    intro s hs
    have hsw : ‖(s : ℂ) * w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_mul hs.2 hw (norm_nonneg w) zero_le_one).trans_eq (one_mul 1)
    have hsw_le : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg w) hs.2
    have h1 := norm_cexp_sub_one_le_three_mul hsw
    rw [norm_mul]
    nlinarith [norm_nonneg w, h1, hsw_le]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ψ) (f' := fun s ↦ w * (Complex.exp ((s : ℂ) * w) - 1))
    (s := Set.Icc (0 : ℝ) 1) (C := 3 * ‖w‖ ^ 2)
    (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt)
    (fun s hs ↦ hbound s hs)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [ψ] using hmvt

private lemma half_log_deriv_bounds_of_isSchlicht {g L : ℂ → ℂ} (hg : IsSchlicht g)
    (hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1))
    (hL_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (2 * L z) = dslope g 0 z) :
    (∀ w ∈ Metric.closedBall (0 : ℂ) (3 / 4), ‖deriv L w‖ ≤ 6) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 4), ‖deriv (deriv L) w‖ ≤ 12) := by
  have hdL_diff : DifferentiableOn ℂ (deriv L) (Metric.ball 0 1) := hL_diff.deriv isOpen_ball
  have hsub34 : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hdL_dc : DiffContOnCl ℂ (deriv L) (Metric.ball 0 (3 / 4)) :=
    (hdL_diff.mono (closure_ball_subset_closedBall.trans hsub34)).diffContOnCl
  have hsphere34 : ∀ z ∈ frontier (Metric.ball (0 : ℂ) (3 / 4)), ‖deriv L z‖ ≤ 6 := by
    rw [frontier_ball (0 : ℂ) (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    intro z hz
    have hnorm : ‖z‖ = 3 / 4 := mem_sphere_zero_iff_norm.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm]
      norm_num
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hg_eq : ∀ u ∈ Metric.ball (0 : ℂ) 1, g u = u * Complex.exp (2 * L u) := fun u hu ↦ by
      rw [hL_exp u hu, ← hg.isNormalizedAnalytic.eq_mul_dslope u]
    have hg_ev : g =ᶠ[𝓝 z] fun u ↦ u * Complex.exp (2 * L u) := by
      filter_upwards [isOpen_ball.mem_nhds hz_ball] with u hu using hg_eq u hu
    have hdLz : HasDerivAt L (deriv L z) z :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hd_prod : HasDerivAt (fun u ↦ u * Complex.exp (2 * L u))
        (1 * Complex.exp (2 * L z) + z * (Complex.exp (2 * L z) * (2 * deriv L z))) z :=
      (hasDerivAt_id' z).fun_mul ((hdLz.const_mul 2).cexp)
    have hdg : deriv g z = Complex.exp (2 * L z) * (1 + 2 * z * deriv L z) := by
      rw [hg_ev.deriv_eq, hd_prod.deriv]
      ring
    have hexp_ne : Complex.exp (2 * L z) ≠ 0 := Complex.exp_ne_zero _
    have hrel : 2 * z * deriv L z = z * deriv g z / g z - 1 := by
      rw [hg_eq z hz_ball, hdg]
      have hden_ne : z * Complex.exp (2 * L z) ≠ 0 := mul_ne_zero hz_ne hexp_ne
      calc
        2 * z * deriv L z =
            (z * Complex.exp (2 * L z)) * (1 + 2 * z * deriv L z) /
              (z * Complex.exp (2 * L z)) - 1 := by
          rw [mul_div_cancel_left₀ _ hden_ne]
          ring
        _ = z * (Complex.exp (2 * L z) * (1 + 2 * z * deriv L z)) /
              (z * Complex.exp (2 * L z)) - 1 := by ring
    have hkoebe := (norm_mul_deriv_div_bounds_of_isSchlicht hg hz_ball hz_ne).2
    rw [hnorm] at hkoebe
    have hn2 : ‖2 * z * deriv L z‖ ≤ 8 := by
      calc
        ‖2 * z * deriv L z‖ = ‖z * deriv g z / g z - 1‖ := by rw [hrel]
        _ ≤ ‖z * deriv g z / g z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ (1 + 3 / 4) / (1 - 3 / 4) + 1 := by
              rw [norm_one]
              linarith
        _ = 8 := by norm_num
    rw [norm_mul, norm_mul, Complex.norm_ofNat, hnorm] at hn2
    linarith
  have hb1 : ∀ w ∈ Metric.closedBall (0 : ℂ) (3 / 4), ‖deriv L w‖ ≤ 6 := by
    intro w hw
    rw [← closure_ball (0 : ℂ) (by norm_num : (3 / 4 : ℝ) ≠ 0)] at hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdL_dc hsphere34 hw
  refine ⟨hb1, fun w hw ↦ ?_⟩
  have hw_norm : ‖w‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hw
  have hsub_w : Metric.closedBall w (1 / 2) ⊆ Metric.closedBall (0 : ℂ) (3 / 4) := by
    intro u hu
    rw [mem_closedBall_iff_norm] at hu
    rw [mem_closedBall_zero_iff]
    calc
      ‖u‖ = ‖(u - w) + w‖ := by ring_nf
      _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 4 := add_le_add hu hw_norm
      _ = 3 / 4 := by norm_num
  have hdc_w : DiffContOnCl ℂ (deriv L) (Metric.ball w (1 / 2)) :=
    (hdL_diff.mono (closure_ball_subset_closedBall.trans (hsub_w.trans hsub34))).diffContOnCl
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2) hdc_w
    (C := 6) (fun u hu ↦ hb1 u (hsub_w (sphere_subset_closedBall hu)))
  exact hcauchy.trans_eq (by norm_num)

private lemma exists_caratheodory_subordination_step {g₁ g₂ : ℂ → ℂ}
    (hg₁ : IsSchlicht g₁) (hg₂ : IsSchlicht g₂) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (himg : (fun z ↦ Complex.exp (-(δ : ℂ)) * g₁ z) '' Metric.ball 0 1 ⊆
      g₂ '' Metric.ball 0 1) :
    ∃ P : ℂ → ℂ, IsNormalizedCaratheodory P ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖logCoeff g₂ k - logCoeff g₁ k -
          (δ : ℂ) * ((k : ℂ) * logCoeff g₂ k +
            (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (j : ℂ) * logCoeff g₂ j *
                (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)))‖ ≤
          45 * (4 : ℝ) ^ k * δ ^ 2 := by
  let f₁ : ℂ → ℂ := fun z ↦ Complex.exp (-(δ : ℂ)) * g₁ z
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball 0 1) :=
    hg₁.differentiableOn.const_mul _
  have hsub : IsSubordinate f₁ g₂ :=
    isSubordinate_of_injOn hf₁_diff hg₂.differentiableOn hg₂.injOn
      (by simp [f₁, hg₁.map_zero, hg₂.map_zero]) himg
  obtain ⟨ω, hω, hfg⟩ := isSubordinate_iff.mp hsub
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0_mem
  have hdω0 : deriv ω 0 = Complex.exp (-(δ : ℂ)) := by
    have hdf₁ : HasDerivAt f₁ (Complex.exp (-(δ : ℂ)) * 1) 0 := by
      have hdg₁ : HasDerivAt g₁ 1 0 := by
        rw [← hg₁.deriv_zero]
        exact (hg₁.differentiableOn.differentiableAt h0_nhds).hasDerivAt
      exact hdg₁.const_mul _
    have hdg₂ : HasDerivAt g₂ 1 (ω 0) := by
      rw [hω.map_zero, ← hg₂.deriv_zero]
      exact (hg₂.differentiableOn.differentiableAt h0_nhds).hasDerivAt
    have hd_comp : HasDerivAt (g₂ ∘ ω) (1 * deriv ω 0) 0 :=
      hdg₂.comp 0 (hω.differentiableOn.differentiableAt h0_nhds).hasDerivAt
    have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] g₂ ∘ ω := by
      filter_upwards [h0_nhds] with z hz using hfg hz
    have heq := (hdf₁.congr_of_eventuallyEq hev.symm).unique hd_comp
    linear_combination -heq
  let q : ℂ → ℂ := fun z ↦ Complex.exp (δ : ℂ) * dslope ω 0 z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((_root_.Complex.differentiableOn_dslope h0_nhds).mpr hω.differentiableOn).const_mul _
  have hq0 : q 0 = 1 := by
    simp only [q, dslope_same, hdω0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [hq0]
      exact one_ne_zero
    · refine mul_ne_zero (Complex.exp_ne_zero _) ?_
      rw [dslope_of_ne _ hz0, slope_def_field, hω.map_zero, sub_zero, sub_zero]
      refine div_ne_zero ?_ hz0
      intro hωz0
      have hfz : f₁ z = 0 := by
        have h := hfg hz
        rw [Function.comp_apply, hωz0, hg₂.map_zero] at h
        exact h
      have hg₁z0 : g₁ z = 0 :=
        (mul_eq_zero.mp hfz).resolve_left (Complex.exp_ne_zero _)
      exact hz0 (hg₁.injOn hz h0_mem (hg₁z0.trans hg₁.map_zero.symm))
  obtain ⟨W₀, hW₀_diff, hW₀0, hW₀_exp⟩ := exists_holomorphic_log_unit_ball hq_diff hq0 hq_ne
  let P : ℂ → ℂ := fun z ↦ ((δ : ℂ) - W₀ z) / (δ : ℂ)
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have hW_rel : ∀ z : ℂ, -(δ : ℂ) * P z = W₀ z - (δ : ℂ) := fun z ↦ by
    dsimp only [P]
    field_simp [hδ_ne]
    ring
  have hdslope_ω : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope ω 0 z = Complex.exp (-(δ : ℂ) * P z) := fun z hz ↦ by
    rw [hW_rel z, Complex.exp_sub, hW₀_exp z hz]
    dsimp only [q]
    field_simp [Complex.exp_ne_zero (δ : ℂ)]
  have hω_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z = z * Complex.exp (-(δ : ℂ) * P z) := by
    intro z hz
    have hsub_ω := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero, hdslope_ω z hz] at hsub_ω
    exact hsub_ω.symm
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    ((differentiableOn_const (δ : ℂ)).sub hW₀_diff).div_const _
  have hP0 : P 0 = 1 := by
    dsimp only [P]
    rw [hW₀0, sub_zero, div_self hδ_ne]
  have hP_cara : IsNormalizedCaratheodory P := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨hP_diff, fun z hz ↦ ?_⟩, hP0⟩
    have hnorm_le : ‖Complex.exp (-(δ : ℂ) * P z)‖ ≤ 1 := by
      rw [← hdslope_ω z hz]
      exact hω.norm_dslope_le_one hz
    rw [Complex.norm_exp, Real.exp_le_one_iff] at hnorm_le
    have hre : (-(δ : ℂ) * P z).re = -δ * (P z).re := by
      simp [Complex.mul_re]
    rw [hre] at hnorm_le
    nlinarith
  obtain ⟨L₁, hL₁_diff, hL₁0, hL₁_exp, hL₁_sum⟩ := hg₁.exists_holomorphic_half_log_dslope
  obtain ⟨L₂, hL₂_diff, hL₂0, hL₂_exp, hL₂_sum⟩ := hg₂.exists_holomorphic_half_log_dslope
  have hL₁_coeff : ∀ k : ℕ, iteratedDeriv k L₁ 0 / (k.factorial : ℂ) = logCoeff g₁ k :=
    fun k ↦ taylorCoeffZero_eq_of_hasSum_on_ball hL₁_sum k
  have hL₂_coeff : ∀ k : ℕ, iteratedDeriv k L₂ 0 / (k.factorial : ℂ) = logCoeff g₂ k :=
    fun k ↦ taylorCoeffZero_eq_of_hasSum_on_ball hL₂_sum k
  have h2L_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      2 * L₁ z = 2 * L₂ (ω z) + (δ : ℂ) * (1 - P z) := by
    refine eqOn_ball_of_exp_eqOn (hL₁_diff.const_mul 2)
      (((hL₂_diff.comp hω.differentiableOn hω.mapsTo).const_mul 2).add
        ((differentiableOn_const (δ : ℂ)).mul ((differentiableOn_const 1).sub hP_diff)))
      (by simp [hω.map_zero, hL₁0, hL₂0, hP0]) fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0
      simp [hω.map_zero, hL₁0, hL₂0, hP0]
    · apply mul_left_cancel₀ hz0
      apply mul_left_cancel₀ (Complex.exp_ne_zero (-(δ : ℂ)))
      have hg₁_eq : z * Complex.exp (2 * L₁ z) = g₁ z := by
        rw [hL₁_exp z hz, ← hg₁.isNormalizedAnalytic.eq_mul_dslope z]
      have hg₂_eq : ω z * Complex.exp (2 * L₂ (ω z)) = g₂ (ω z) := by
        rw [hL₂_exp (ω z) (hω.mapsTo hz), ← hg₂.isNormalizedAnalytic.eq_mul_dslope (ω z)]
      have hfg_z : Complex.exp (-(δ : ℂ)) * g₁ z = g₂ (ω z) := hfg hz
      calc
        Complex.exp (-(δ : ℂ)) * (z * Complex.exp (2 * L₁ z))
            = Complex.exp (-(δ : ℂ)) * g₁ z := by rw [hg₁_eq]
        _ = g₂ (ω z) := hfg_z
        _ = ω z * Complex.exp (2 * L₂ (ω z)) := hg₂_eq.symm
        _ = z * Complex.exp (-(δ : ℂ) * P z) * Complex.exp (2 * L₂ (ω z)) := by
              rw [hω_eq z hz]
        _ = Complex.exp (-(δ : ℂ)) *
              (z * Complex.exp (2 * L₂ (ω z) + (δ : ℂ) * (1 - P z))) := by
              have hexp_sum :
                  Complex.exp (-(δ : ℂ)) * Complex.exp (2 * L₂ (ω z) + (δ : ℂ) * (1 - P z)) =
                    Complex.exp (-(δ : ℂ) * P z) * Complex.exp (2 * L₂ (ω z)) := by
                rw [← Complex.exp_add, ← Complex.exp_add]
                congr 1
                ring
              linear_combination z * hexp_sum.symm
  let H : ℂ → ℂ := fun z ↦ z * deriv L₂ z * P z + (P z - 1) / 2
  let R : ℂ → ℂ := fun z ↦ L₂ z - L₁ z - (δ : ℂ) * H z
  have hR_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      R z = -(L₂ (ω z) - L₂ z + (δ : ℂ) * z * P z * deriv L₂ z) := fun z hz ↦ by
    have h1z : L₁ z = L₂ (ω z) + (δ : ℂ) * (1 - P z) / 2 := by
      calc
        L₁ z = (2 * L₁ z) / 2 := by ring
        _ = (2 * L₂ (ω z) + (δ : ℂ) * (1 - P z)) / 2 := by rw [h2L_eq z hz]
        _ = L₂ (ω z) + (δ : ℂ) * (1 - P z) / 2 := by ring
    change L₂ z - L₁ z - (δ : ℂ) * (z * deriv L₂ z * P z + (P z - 1) / 2) = _
    rw [h1z]
    ring
  have hR_diff : DifferentiableOn ℂ R (Metric.ball 0 1) :=
    (hL₂_diff.sub hL₁_diff).sub
      (((((differentiableOn_id.mul (hL₂_diff.deriv isOpen_ball)).mul hP_diff).add
        ((hP_diff.sub (differentiableOn_const 1)).div_const 2))).const_mul _)
  have hsub14 : Metric.closedBall (0 : ℂ) (1 / 4) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hR_dc : DiffContOnCl ℂ R (Metric.ball 0 (1 / 4)) :=
    (hR_diff.mono (closure_ball_subset_closedBall.trans hsub14)).diffContOnCl
  obtain ⟨hL₂_d1, hL₂_d2⟩ := half_log_deriv_bounds_of_isSchlicht hg₂ hL₂_diff hL₂_exp
  have hR_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖R z‖ ≤ 45 * δ ^ 2 := by
    intro z hz
    have hznorm : ‖z‖ = 1 / 4 := mem_sphere_zero_iff_norm.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hznorm]
      norm_num
    have hz_cb14 : z ∈ Metric.closedBall (0 : ℂ) (1 / 4) := sphere_subset_closedBall hz
    have hz_cb34 : z ∈ Metric.closedBall (0 : ℂ) (3 / 4) :=
      Metric.closedBall_subset_closedBall (by norm_num) hz_cb14
    have hPz : ‖P z‖ ≤ 2 := by
      have hp_up := hP_cara.norm_le_one_add_div_one_sub hz_ball
      rw [hznorm] at hp_up
      exact hp_up.trans (by norm_num)
    have hdPz_le1 : ‖-(δ : ℂ) * P z‖ ≤ 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      nlinarith
    have hdPz_le : ‖-(δ : ℂ) * P z‖ ≤ 2 * δ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      nlinarith
    have hω_diff1 : ‖ω z - z‖ ≤ (3 / 2 : ℝ) * δ := by
      have heq_w : ω z - z = z * (Complex.exp (-(δ : ℂ) * P z) - 1) := by
        rw [hω_eq z hz_ball]
        ring
      rw [heq_w, norm_mul, hznorm]
      have he1 := norm_cexp_sub_one_le_three_mul hdPz_le1
      nlinarith
    have hω_diff2 : ‖ω z - z + (δ : ℂ) * z * P z‖ ≤ 3 * δ ^ 2 := by
      have heq_w2 :
          ω z - z + (δ : ℂ) * z * P z =
            z * (Complex.exp (-(δ : ℂ) * P z) - 1 - (-(δ : ℂ) * P z)) := by
        rw [hω_eq z hz_ball]
        ring
      rw [heq_w2, norm_mul, hznorm]
      have he2 := norm_cexp_sub_one_sub_le_three_sq hdPz_le1
      have hsq_le : ‖-(δ : ℂ) * P z‖ ^ 2 ≤ 4 * δ ^ 2 := by
        nlinarith [norm_nonneg (-(δ : ℂ) * P z), hdPz_le]
      nlinarith
    have hω_cb14 : ω z ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
      rw [mem_closedBall_zero_iff]
      exact (hω.norm_le_norm hz_ball).trans_eq hznorm
    have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        z + (s : ℂ) * (ω z - z) ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
      intro s hs
      have hconv_eq : (1 - s) • z + s • ω z = z + (s : ℂ) * (ω z - z) := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [← hconv_eq]
      exact (convex_closedBall (0 : ℂ) (1 / 4)) hz_cb14 hω_cb14
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hL₂_taylor : ‖L₂ (ω z) - L₂ z - deriv L₂ z * (ω z - z)‖ ≤ 12 * ‖ω z - z‖ ^ 2 := by
      let γ_seg : ℝ → ℂ :=
        fun s ↦ L₂ (z + (s : ℂ) * (ω z - z)) - deriv L₂ z * ((s : ℂ) * (ω z - z))
      have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt γ_seg
            ((deriv L₂ (z + (s : ℂ) * (ω z - z)) - deriv L₂ z) * (ω z - z)) s := by
        intro s hs
        have hw_ball : z + (s : ℂ) * (ω z - z) ∈ Metric.ball (0 : ℂ) 1 :=
          hsub14 (hseg_mem s hs)
        have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (ω z - z)) (ω z - z) s := by
          simpa [one_mul] using ((hasDerivAt_id' s).ofReal_comp.mul_const (ω z - z))
        have hd1 := ((hL₂_diff.differentiableAt
          (isOpen_ball.mem_nhds hw_ball)).hasDerivAt.comp s (hlin.const_add z))
        have hd2 := hlin.const_mul (deriv L₂ z)
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hγ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖(deriv L₂ (z + (s : ℂ) * (ω z - z)) - deriv L₂ z) * (ω z - z)‖ ≤
            12 * ‖ω z - z‖ ^ 2 := by
        intro s hs
        let η : ℝ → ℂ := fun u ↦ deriv L₂ (z + (u : ℂ) * ((s : ℂ) * (ω z - z)))
        have hη_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt η
              (deriv (deriv L₂) (z + (u : ℂ) * ((s : ℂ) * (ω z - z))) *
                ((s : ℂ) * (ω z - z))) u := by
          intro u hu
          have hus : u * s ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hu.1 hs.1, by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩
          have hpt : z + (u : ℂ) * ((s : ℂ) * (ω z - z)) =
              z + ((u * s : ℝ) : ℂ) * (ω z - z) := by
            push_cast
            ring
          have hw_ball : z + (u : ℂ) * ((s : ℂ) * (ω z - z)) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [hpt]
            exact hsub14 (hseg_mem (u * s) hus)
          have hlin : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * ((s : ℂ) * (ω z - z)))
              ((s : ℂ) * (ω z - z)) u := by
            simpa [one_mul] using
              ((hasDerivAt_id' u).ofReal_comp.mul_const ((s : ℂ) * (ω z - z)))
          exact (((hL₂_diff.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hw_ball)).hasDerivAt.comp u (hlin.const_add z))
        have hη_b : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ‖deriv (deriv L₂) (z + (u : ℂ) * ((s : ℂ) * (ω z - z))) *
              ((s : ℂ) * (ω z - z))‖ ≤ 12 * ‖ω z - z‖ := by
          intro u hu
          have hus : u * s ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hu.1 hs.1, by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩
          have hpt : z + (u : ℂ) * ((s : ℂ) * (ω z - z)) =
              z + ((u * s : ℝ) : ℂ) * (ω z - z) := by
            push_cast
            ring
          have hd2_le := hL₂_d2 _ (hpt ▸ hseg_mem (u * s) hus)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          have hs_mul : s * ‖ω z - z‖ ≤ ‖ω z - z‖ :=
            mul_le_of_le_one_left (norm_nonneg _) hs.2
          exact mul_le_mul hd2_le hs_mul (mul_nonneg hs.1 (norm_nonneg _)) (by norm_num)
        have hmvt1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := η)
          (f' := fun u ↦ deriv (deriv L₂) (z + (u : ℂ) * ((s : ℂ) * (ω z - z))) *
            ((s : ℂ) * (ω z - z)))
          (s := Set.Icc (0 : ℝ) 1) (C := 12 * ‖ω z - z‖)
          (fun u hu ↦ (hη_deriv u hu).hasDerivWithinAt)
          (fun u hu ↦ hη_b u hu)
          (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        have hη_diff : ‖deriv L₂ (z + (s : ℂ) * (ω z - z)) - deriv L₂ z‖ ≤
            12 * ‖ω z - z‖ := by
          simpa [η] using hmvt1
        rw [norm_mul]
        nlinarith [norm_nonneg (ω z - z), hη_diff]
      have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ_seg)
        (f' := fun s ↦ (deriv L₂ (z + (s : ℂ) * (ω z - z)) - deriv L₂ z) * (ω z - z))
        (s := Set.Icc (0 : ℝ) 1) (C := 12 * ‖ω z - z‖ ^ 2)
        (fun s hs ↦ (hγ_deriv s hs).hasDerivWithinAt)
        (fun s hs ↦ hγ_bound s hs)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hmvt2' : ‖L₂ (ω z) - deriv L₂ z * (ω z - z) - L₂ z‖ ≤ 12 * ‖ω z - z‖ ^ 2 := by
        simpa [γ_seg] using hmvt2
      rwa [sub_right_comm] at hmvt2'
    have hsplit_R :
        L₂ (ω z) - L₂ z + (δ : ℂ) * z * P z * deriv L₂ z =
          (L₂ (ω z) - L₂ z - deriv L₂ z * (ω z - z)) +
            deriv L₂ z * (ω z - z + (δ : ℂ) * z * P z) := by
      ring
    have hdL₂_z : ‖deriv L₂ z‖ ≤ 6 := hL₂_d1 z hz_cb34
    have hω_sq : ‖ω z - z‖ ^ 2 ≤ (9 / 4 : ℝ) * δ ^ 2 := by
      nlinarith [norm_nonneg (ω z - z), hω_diff1]
    rw [hR_eq z hz_ball, norm_neg, hsplit_R]
    calc
      ‖(L₂ (ω z) - L₂ z - deriv L₂ z * (ω z - z)) +
          deriv L₂ z * (ω z - z + (δ : ℂ) * z * P z)‖
          ≤ ‖L₂ (ω z) - L₂ z - deriv L₂ z * (ω z - z)‖ +
              ‖deriv L₂ z * (ω z - z + (δ : ℂ) * z * P z)‖ := norm_add_le _ _
      _ = ‖L₂ (ω z) - L₂ z - deriv L₂ z * (ω z - z)‖ +
            ‖deriv L₂ z‖ * ‖ω z - z + (δ : ℂ) * z * P z‖ := by rw [norm_mul]
      _ ≤ 12 * ((9 / 4 : ℝ) * δ ^ 2) + 6 * (3 * δ ^ 2) := by
            nlinarith [norm_nonneg (ω z - z + (δ : ℂ) * z * P z), hL₂_taylor, hω_sq,
              hdL₂_z, hω_diff2]
      _ = 45 * δ ^ 2 := by ring
  refine ⟨P, hP_cara, fun k hk ↦ ?_⟩
  have hL₁_an : AnalyticAt ℂ L₁ 0 := hL₁_diff.analyticAt h0_nhds
  have hL₂_an : AnalyticAt ℂ L₂ 0 := hL₂_diff.analyticAt h0_nhds
  have hP_an : AnalyticAt ℂ P 0 := hP_diff.analyticAt h0_nhds
  have hhalf_an : AnalyticAt ℂ (fun z : ℂ ↦ (P z - 1) / 2) 0 := by
    have hmul : AnalyticAt ℂ (fun z : ℂ ↦ (P z - 1) * (1 / 2 : ℂ)) 0 :=
      (hP_an.fun_sub analyticAt_const).fun_mul analyticAt_const
    exact hmul.congr (Eventually.of_forall fun _ ↦ by ring)
  have hH_an : AnalyticAt ℂ H 0 :=
    ((analyticAt_id.fun_mul hL₂_an.deriv).fun_mul hP_an).fun_add hhalf_an
  have hH_coeff :
      iteratedDeriv k H 0 / (k.factorial : ℂ) =
        (k : ℂ) * logCoeff g₂ k +
          (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
          ∑ j ∈ Finset.Icc 1 (k - 1),
            (j : ℂ) * logCoeff g₂ j *
              (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)) := by
    have hprod_an : AnalyticAt ℂ (fun z : ℂ ↦ z * deriv L₂ z) 0 :=
      analyticAt_id.fun_mul hL₂_an.deriv
    have hadd_cd :
        iteratedDeriv k H 0 / (k.factorial : ℂ) =
          iteratedDeriv k (fun z : ℂ ↦ z * deriv L₂ z * P z) 0 / (k.factorial : ℂ) +
            iteratedDeriv k (fun z : ℂ ↦ (P z - 1) / 2) 0 / (k.factorial : ℂ) := by
      dsimp only [H]
      change iteratedDeriv k ((fun z : ℂ ↦ z * deriv L₂ z * P z) +
        (fun z : ℂ ↦ (P z - 1) / 2)) 0 / (k.factorial : ℂ) = _
      rw [iteratedDeriv_add (hprod_an.fun_mul hP_an).contDiffAt hhalf_an.contDiffAt, add_div]
    have hhalf_eq :
        iteratedDeriv k (fun z : ℂ ↦ (P z - 1) / 2) 0 / (k.factorial : ℂ) =
          (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 := by
      have hk0 : k ≠ 0 := by omega
      have hsub_P : iteratedDeriv k (fun z : ℂ ↦ P z - 1) 0 = iteratedDeriv k P 0 := by
        change iteratedDeriv k (P - fun _ ↦ (1 : ℂ)) 0 = _
        rw [iteratedDeriv_sub hP_an.contDiffAt contDiffAt_const, iteratedDeriv_const]
        simp [hk0]
      rw [iteratedDeriv_div_const, hsub_P, div_right_comm]
    have hzL_coeff : ∀ j : ℕ,
        iteratedDeriv j (fun z : ℂ ↦ z * deriv L₂ z) 0 / (j.factorial : ℂ) =
          (j : ℂ) * logCoeff g₂ j := by
      intro j
      cases j with
      | zero => simp
      | succ m =>
        have h1 := iteratedDeriv_mul_div_factorial_eq_sum_sub (F := fun z : ℂ ↦ z)
          analyticAt_id hL₂_an.deriv EventuallyEq.rfl (m + 1)
        rw [h1, Finset.sum_eq_single 1]
        · simp only [iteratedDeriv_fun_id_zero, ↓reduceIte, Nat.factorial_one, Nat.cast_one,
            div_one, one_mul, Nat.add_sub_cancel]
          rw [← iteratedDeriv_succ', ← hL₂_coeff (m + 1), Nat.factorial_succ, Nat.cast_mul]
          have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm1, hmfac]
        · intro i _ hi
          simp [iteratedDeriv_fun_id_zero, hi]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hmul_eq :
        iteratedDeriv k (fun z : ℂ ↦ z * deriv L₂ z * P z) 0 / (k.factorial : ℂ) =
          (k : ℂ) * logCoeff g₂ k +
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (j : ℂ) * logCoeff g₂ j *
                (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)) := by
      have h1 := iteratedDeriv_mul_div_factorial_eq_sum_sub hprod_an hP_an EventuallyEq.rfl k
      rw [h1]
      have hcong :
          (∑ j ∈ Finset.range (k + 1),
            (iteratedDeriv j (fun z : ℂ ↦ z * deriv L₂ z) 0 / (j.factorial : ℂ)) *
              (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))) =
            ∑ j ∈ Finset.range (k + 1),
              (j : ℂ) * logCoeff g₂ j *
                (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hzL_coeff j]
      rw [hcong, Finset.sum_range_succ, Nat.sub_self, iteratedDeriv_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, hP0, mul_one]
      have hrange_split :
          (∑ j ∈ Finset.range k,
            (j : ℂ) * logCoeff g₂ j *
              (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))) =
          ∑ j ∈ Finset.Icc 1 (k - 1),
            (j : ℂ) * logCoeff g₂ j *
              (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)) := by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, ← Nat.Ico_zero_eq_range (m + 1),
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
        simp [Finset.Ico_add_one_right_eq_Icc]
      rw [hrange_split, add_comm]
    rw [hadd_cd, hmul_eq, hhalf_eq]
    ring
  have hR_coeff :
      iteratedDeriv k R 0 / (k.factorial : ℂ) =
        logCoeff g₂ k - logCoeff g₁ k -
          (δ : ℂ) * ((k : ℂ) * logCoeff g₂ k +
            (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (j : ℂ) * logCoeff g₂ j *
                (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))) := by
    dsimp only [R]
    have hcd_dH : ContDiffAt ℂ k (fun z : ℂ ↦ (δ : ℂ) * H z) 0 :=
      contDiffAt_const.mul hH_an.contDiffAt
    change iteratedDeriv k ((L₂ - L₁) - fun z : ℂ ↦ (δ : ℂ) * H z) 0 / (k.factorial : ℂ) = _
    rw [iteratedDeriv_sub (hL₂_an.sub hL₁_an).contDiffAt hcd_dH,
      iteratedDeriv_sub hL₂_an.contDiffAt hL₁_an.contDiffAt,
      iteratedDeriv_const_mul _ hH_an.contDiffAt, sub_div, sub_div, mul_div_assoc,
      hL₂_coeff k, hL₁_coeff k, hH_coeff]
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0 : ℝ) < 1 / 4) hR_dc hR_sphere
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [← hR_coeff, norm_div, Complex.norm_natCast, div_le_iff₀ hfac_pos]
  have hrhs_eq :
      (k.factorial : ℝ) * (45 * δ ^ 2) / (1 / 4 : ℝ) ^ k =
        45 * (4 : ℝ) ^ k * δ ^ 2 * (k.factorial : ℝ) := by
    rw [one_div, inv_pow, div_inv_eq_mul]
    ring
  linarith [hcauchy, hrhs_eq]

private lemma norm_sq_sub_norm_sq_eq (a b : ℂ) :
    ‖a‖ ^ 2 - ‖b‖ ^ 2 =
      2 * (starRingEnd ℂ a * (a - b)).re - ‖a - b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma ofReal_mul_re_eq (c : ℝ) (z : ℂ) : ((c : ℂ) * z).re = c * z.re := by
  simp [Complex.mul_re]

private lemma natCast_mul_re_eq (k : ℕ) (z : ℂ) : ((k : ℂ) * z).re = (k : ℝ) * z.re := by
  rw [← Complex.ofReal_natCast, ofReal_mul_re_eq]

private noncomputable def stepVMax (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) + 1 + 2 * (k : ℝ) * (2 : ℝ) ^ (k + 1)

private noncomputable def stepDMax (k : ℕ) : ℝ :=
  stepVMax k + 45 * (4 : ℝ) ^ k

private noncomputable def stepAMax (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * k + 2) + 1

private noncomputable def stepTermConst (r : ℕ) (C_tau : ℝ) (k : ℕ) : ℝ :=
  stepAMax k * C_tau +
    ((r + 1 : ℕ) : ℝ) *
      (2 * (2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k) + (k : ℝ) * (stepDMax k) ^ 2) +
    (2 * (2 : ℝ) ^ (k + 1) * stepDMax k + (k : ℝ) * (stepDMax k) ^ 2) *
      ((k : ℝ) * ((r + 1 : ℕ) : ℝ) + C_tau)

private lemma deBranges_term_step_lower {r k : ℕ} (hk1 : 1 ≤ k)
    {γ₁ γ₂ V : ℂ} {τ₁ τ₂ dτ δ C_tau : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC_tau0 : 0 ≤ C_tau)
    (hτ₂_nn : 0 ≤ τ₂) (hτ₂_le : τ₂ ≤ ((r + 1 : ℕ) : ℝ))
    (hdτ_abs : |dτ| ≤ (k : ℝ) * ((r + 1 : ℕ) : ℝ))
    (htau_err : |τ₂ - τ₁ - dτ * δ| ≤ C_tau * δ ^ 2)
    (hknorm : (k : ℝ) * ‖γ₂‖ ≤ (2 : ℝ) ^ (k + 1))
    (hV_k : ‖V‖ ≤ stepVMax k)
    (hE_norm : ‖γ₂ - γ₁ - (δ : ℂ) * V‖ ≤ 45 * (4 : ℝ) ^ k * δ ^ 2) :
    δ * (((k : ℝ) * ‖γ₂‖ ^ 2 - 1 / (k : ℝ)) * dτ +
        2 * ((k : ℂ) * starRingEnd ℂ γ₂ * V).re * τ₂) -
      stepTermConst r C_tau k * δ ^ 2 ≤
      ((k : ℝ) * ‖γ₂‖ ^ 2 - 1 / (k : ℝ)) * τ₂ -
        ((k : ℝ) * ‖γ₁‖ ^ 2 - 1 / (k : ℝ)) * τ₁ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hδ2_le : δ ^ 2 ≤ δ := by
    calc
      δ ^ 2 = δ * δ := sq δ
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0.le
      _ = δ := mul_one δ
  set A₂ : ℝ := (k : ℝ) * ‖γ₂‖ ^ 2 - 1 / (k : ℝ)
  set A₁ : ℝ := (k : ℝ) * ‖γ₁‖ ^ 2 - 1 / (k : ℝ)
  set Δ : ℂ := γ₂ - γ₁
  set E : ℂ := Δ - (δ : ℂ) * V
  have hA₂_abs : |A₂| ≤ stepAMax k := by
    have hsq1 : ((k : ℝ) * ‖γ₂‖) ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hknorm 2
    have hsq2 : (k : ℝ) * ‖γ₂‖ ^ 2 ≤ ((k : ℝ) * ‖γ₂‖) ^ 2 := by
      calc
        (k : ℝ) * ‖γ₂‖ ^ 2 = 1 * ((k : ℝ) * ‖γ₂‖ ^ 2) := (one_mul _).symm
        _ ≤ (k : ℝ) * ((k : ℝ) * ‖γ₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hk_ge1 (by positivity)
        _ = ((k : ℝ) * ‖γ₂‖) ^ 2 := by ring
    have hsq3 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (2 * k + 2) := by
      rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    have hsq_g₂ : (k : ℝ) * ‖γ₂‖ ^ 2 ≤ (2 : ℝ) ^ (2 * k + 2) :=
      (hsq2.trans hsq1).trans_eq hsq3
    have hinv_le : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge1 hk_pos.le
    have hinv_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    have hsq_nn : 0 ≤ (k : ℝ) * ‖γ₂‖ ^ 2 := by positivity
    dsimp only [A₂, stepAMax]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hΔ_norm : ‖Δ‖ ≤ stepDMax k * δ := by
    have hΔ_eq : Δ = (δ : ℂ) * V + E := by
      dsimp only [E]
      ring
    have h45_le : 45 * (4 : ℝ) ^ k * δ ^ 2 ≤ 45 * (4 : ℝ) ^ k * δ :=
      mul_le_mul_of_nonneg_left hδ2_le (by positivity)
    calc
      ‖Δ‖ = ‖(δ : ℂ) * V + E‖ := by rw [hΔ_eq]
      _ ≤ ‖(δ : ℂ) * V‖ + ‖E‖ := norm_add_le _ _
      _ = δ * ‖V‖ + ‖E‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      _ ≤ δ * stepVMax k + 45 * (4 : ℝ) ^ k * δ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hV_k hδ0.le) hE_norm
      _ ≤ δ * stepVMax k + 45 * (4 : ℝ) ^ k * δ := by linarith [h45_le]
      _ = stepDMax k * δ := by
            dsimp only [stepDMax]
            ring
  have hΔ_sq : ‖Δ‖ ^ 2 ≤ (stepDMax k) ^ 2 * δ ^ 2 := by
    calc
      ‖Δ‖ ^ 2 ≤ (stepDMax k * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2
      _ = (stepDMax k) ^ 2 * δ ^ 2 := mul_pow _ _ 2
  have hpart1 : |A₂ * (τ₂ - τ₁) - δ * (A₂ * dτ)| ≤ stepAMax k * C_tau * δ ^ 2 := by
    have heq1 : A₂ * (τ₂ - τ₁) - δ * (A₂ * dτ) = A₂ * (τ₂ - τ₁ - dτ * δ) := by ring
    rw [heq1, abs_mul]
    calc
      |A₂| * |τ₂ - τ₁ - dτ * δ|
          ≤ stepAMax k * (C_tau * δ ^ 2) :=
            mul_le_mul hA₂_abs htau_err (abs_nonneg _) (by
              dsimp only [stepAMax]
              positivity)
      _ = stepAMax k * C_tau * δ ^ 2 := by ring
  have hA_diff :
      A₂ - A₁ =
        δ * (2 * ((k : ℂ) * starRingEnd ℂ γ₂ * V).re) +
          (2 * ((k : ℂ) * starRingEnd ℂ γ₂ * E).re - (k : ℝ) * ‖Δ‖ ^ 2) := by
    have hsq_id := norm_sq_sub_norm_sq_eq γ₂ γ₁
    change ‖γ₂‖ ^ 2 - ‖γ₁‖ ^ 2 = 2 * (starRingEnd ℂ γ₂ * Δ).re - ‖Δ‖ ^ 2 at hsq_id
    have hΔ_split : Δ = (δ : ℂ) * V + E := by
      dsimp only [E]
      ring
    have hm1 :
        (k : ℝ) * (starRingEnd ℂ γ₂ * ((δ : ℂ) * V)).re =
          δ * ((k : ℂ) * starRingEnd ℂ γ₂ * V).re := by
      rw [← natCast_mul_re_eq, ← mul_assoc,
        show (k : ℂ) * starRingEnd ℂ γ₂ * ((δ : ℂ) * V) =
          (δ : ℂ) * ((k : ℂ) * starRingEnd ℂ γ₂ * V) by ring,
        ofReal_mul_re_eq]
    have hm2 :
        (k : ℝ) * (starRingEnd ℂ γ₂ * E).re =
          ((k : ℂ) * starRingEnd ℂ γ₂ * E).re := by
      rw [← natCast_mul_re_eq, mul_assoc]
    have h1 : A₂ - A₁ = (k : ℝ) * (‖γ₂‖ ^ 2 - ‖γ₁‖ ^ 2) := by
      dsimp only [A₂, A₁]
      ring
    rw [h1, hsq_id, hΔ_split, mul_add, Complex.add_re]
    linarith [hm1, hm2]
  have hrem_A :
      |2 * ((k : ℂ) * starRingEnd ℂ γ₂ * E).re - (k : ℝ) * ‖Δ‖ ^ 2| ≤
        (2 * (2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k) +
          (k : ℝ) * (stepDMax k) ^ 2) * δ ^ 2 := by
    have hre_E :
        |2 * ((k : ℂ) * starRingEnd ℂ γ₂ * E).re| ≤
          2 * (2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k) * δ ^ 2 := by
      calc
        |2 * ((k : ℂ) * starRingEnd ℂ γ₂ * E).re|
            = 2 * |((k : ℂ) * starRingEnd ℂ γ₂ * E).re| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * ‖(k : ℂ) * starRingEnd ℂ γ₂ * E‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
        _ = 2 * (((k : ℝ) * ‖γ₂‖) * ‖E‖) := by
              rw [norm_mul, norm_mul, Complex.norm_natCast, RingHomIsometric.norm_map]
        _ ≤ 2 * ((2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k * δ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hknorm hE_norm (norm_nonneg _) (by positivity)) (by norm_num)
        _ = 2 * (2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k) * δ ^ 2 := by ring
    have htri_sub := abs_sub
      (2 * ((k : ℂ) * starRingEnd ℂ γ₂ * E).re) ((k : ℝ) * ‖Δ‖ ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * ‖Δ‖ ^ 2)] at htri_sub
    have hkΔ : (k : ℝ) * ‖Δ‖ ^ 2 ≤ (k : ℝ) * ((stepDMax k) ^ 2 * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hΔ_sq hk_pos.le
    linarith
  have hA_diff_lip :
      |A₂ - A₁| ≤
        (2 * (2 : ℝ) ^ (k + 1) * stepDMax k + (k : ℝ) * (stepDMax k) ^ 2) * δ := by
    have hsq_id := norm_sq_sub_norm_sq_eq γ₂ γ₁
    change ‖γ₂‖ ^ 2 - ‖γ₁‖ ^ 2 = 2 * (starRingEnd ℂ γ₂ * Δ).re - ‖Δ‖ ^ 2 at hsq_id
    have heq_A : A₂ - A₁ =
        2 * ((k : ℝ) * (starRingEnd ℂ γ₂ * Δ).re) - (k : ℝ) * ‖Δ‖ ^ 2 := by
      have h1 : A₂ - A₁ = (k : ℝ) * (‖γ₂‖ ^ 2 - ‖γ₁‖ ^ 2) := by
        dsimp only [A₂, A₁]
        ring
      rw [h1, hsq_id]
      ring
    rw [heq_A]
    have htri := abs_sub (2 * ((k : ℝ) * (starRingEnd ℂ γ₂ * Δ).re)) ((k : ℝ) * ‖Δ‖ ^ 2)
    have h1 : |2 * ((k : ℝ) * (starRingEnd ℂ γ₂ * Δ).re)| ≤
        2 * (2 : ℝ) ^ (k + 1) * stepDMax k * δ := by
      calc
        |2 * ((k : ℝ) * (starRingEnd ℂ γ₂ * Δ).re)|
            = 2 * ((k : ℝ) * |(starRingEnd ℂ γ₂ * Δ).re|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg hk_pos.le]
        _ ≤ 2 * ((k : ℝ) * ‖starRingEnd ℂ γ₂ * Δ‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hk_pos.le) (by norm_num)
        _ = 2 * (((k : ℝ) * ‖γ₂‖) * ‖Δ‖) := by
              rw [norm_mul, RingHomIsometric.norm_map, mul_assoc]
        _ ≤ 2 * ((2 : ℝ) ^ (k + 1) * (stepDMax k * δ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hknorm hΔ_norm (norm_nonneg _) (by positivity)) (by norm_num)
        _ = 2 * (2 : ℝ) ^ (k + 1) * stepDMax k * δ := by ring
    rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * ‖Δ‖ ^ 2)] at htri
    have hkΔ_d : (k : ℝ) * ‖Δ‖ ^ 2 ≤ (k : ℝ) * (stepDMax k) ^ 2 * δ := by
      calc
        (k : ℝ) * ‖Δ‖ ^ 2 ≤ (k : ℝ) * ((stepDMax k) ^ 2 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hΔ_sq hk_pos.le
        _ ≤ (k : ℝ) * ((stepDMax k) ^ 2 * δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hδ2_le (sq_nonneg _)) hk_pos.le
        _ = (k : ℝ) * (stepDMax k) ^ 2 * δ := by ring
    linarith
  have htau_lip : |τ₁ - τ₂| ≤ ((k : ℝ) * ((r + 1 : ℕ) : ℝ) + C_tau) * δ := by
    have htri_t : |τ₂ - τ₁| ≤ |dτ * δ| + |τ₂ - τ₁ - dτ * δ| := by
      have h := abs_add_le (dτ * δ) (τ₂ - τ₁ - dτ * δ)
      have hs : dτ * δ + (τ₂ - τ₁ - dτ * δ) = τ₂ - τ₁ := by ring
      rwa [hs] at h
    rw [abs_mul, abs_of_pos hδ0] at htri_t
    rw [abs_sub_comm τ₁ τ₂]
    have h1 : |dτ| * δ ≤ ((k : ℝ) * ((r + 1 : ℕ) : ℝ)) * δ :=
      mul_le_mul_of_nonneg_right hdτ_abs hδ0.le
    have h2 : C_tau * δ ^ 2 ≤ C_tau * δ :=
      mul_le_mul_of_nonneg_left hδ2_le hC_tau0
    linarith [htau_err, h1, h2]
  have hpart3 :
      |(A₂ - A₁) * (τ₁ - τ₂)| ≤
        (2 * (2 : ℝ) ^ (k + 1) * stepDMax k + (k : ℝ) * (stepDMax k) ^ 2) *
          ((k : ℝ) * ((r + 1 : ℕ) : ℝ) + C_tau) * δ ^ 2 := by
    rw [abs_mul]
    calc
      |A₂ - A₁| * |τ₁ - τ₂|
          ≤ ((2 * (2 : ℝ) ^ (k + 1) * stepDMax k + (k : ℝ) * (stepDMax k) ^ 2) * δ) *
              (((k : ℝ) * ((r + 1 : ℕ) : ℝ) + C_tau) * δ) :=
            mul_le_mul hA_diff_lip htau_lip (abs_nonneg _)
              (by
                dsimp only [stepDMax, stepVMax]
                positivity)
      _ = (2 * (2 : ℝ) ^ (k + 1) * stepDMax k + (k : ℝ) * (stepDMax k) ^ 2) *
            ((k : ℝ) * ((r + 1 : ℕ) : ℝ) + C_tau) * δ ^ 2 := by ring
  have hpart2 :
      |(A₂ - A₁) * τ₂ -
          δ * (2 * ((k : ℂ) * starRingEnd ℂ γ₂ * V).re * τ₂)| ≤
        ((r + 1 : ℕ) : ℝ) *
          (2 * (2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k) +
            (k : ℝ) * (stepDMax k) ^ 2) * δ ^ 2 := by
    have heq2 :
        (A₂ - A₁) * τ₂ -
          δ * (2 * ((k : ℂ) * starRingEnd ℂ γ₂ * V).re * τ₂) =
        (2 * ((k : ℂ) * starRingEnd ℂ γ₂ * E).re - (k : ℝ) * ‖Δ‖ ^ 2) * τ₂ := by
      rw [hA_diff]
      ring
    rw [heq2, abs_mul, abs_of_nonneg hτ₂_nn]
    calc
      |2 * ((k : ℂ) * starRingEnd ℂ γ₂ * E).re - (k : ℝ) * ‖Δ‖ ^ 2| * τ₂
          ≤ ((2 * (2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k) +
                (k : ℝ) * (stepDMax k) ^ 2) * δ ^ 2) *
              ((r + 1 : ℕ) : ℝ) :=
            mul_le_mul hrem_A hτ₂_le (by positivity)
              (by
                dsimp only [stepDMax, stepVMax]
                positivity)
      _ = ((r + 1 : ℕ) : ℝ) *
            (2 * (2 : ℝ) ^ (k + 1) * (45 * (4 : ℝ) ^ k) +
              (k : ℝ) * (stepDMax k) ^ 2) * δ ^ 2 := by
            ring
  have hident :
      A₂ * τ₂ - A₁ * τ₁ -
        δ * (A₂ * dτ + 2 * ((k : ℂ) * starRingEnd ℂ γ₂ * V).re * τ₂) =
      (A₂ * (τ₂ - τ₁) - δ * (A₂ * dτ)) +
        ((A₂ - A₁) * τ₂ -
          δ * (2 * ((k : ℂ) * starRingEnd ℂ γ₂ * V).re * τ₂)) +
        (A₂ - A₁) * (τ₁ - τ₂) := by
    ring
  have hlow1 := (abs_le.mp hpart1).1
  have hlow2 := (abs_le.mp hpart2).1
  have hlow3 := (abs_le.mp hpart3).1
  dsimp only [stepTermConst]
  linarith [hident, hlow1, hlow2, hlow3]

private lemma tendsto_sum_atTop_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ∑ i ∈ s, f i T) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum :
          (fun T : ℝ ↦ ∑ i ∈ insert a s, f i T) =
            fun T : ℝ ↦ f a T + ∑ i ∈ s, f i T :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      simpa using h1.add h2

end SubordinationRemainderEstimates

/-- **Uniform discrete subordination-step lower bound:** for every `r : ℕ`, there exists
`M ≥ 0` such that whenever `g₁, g₂ ∈ IsSchlicht`, `0 ≤ t₁ < t₂`, `t₂ - t₁ ≤ 1 / 10`, and
`e^{t₁} g₁(B(0, 1)) ⊆ e^{t₂} g₂(B(0, 1))`, one has
`-M * (t₂ - t₁) ^ 2 ≤ deBrangesEnergy r g₂ t₂ - deBrangesEnergy r g₁ t₁`. -/
theorem exists_subordination_step_deBrangesEnergy_bound (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {g₁ g₂ : ℂ → ℂ} {t₁ t₂ : ℝ},
        IsSchlicht g₁ → IsSchlicht g₂ → 0 ≤ t₁ → t₁ < t₂ → t₂ - t₁ ≤ 1 / 10 →
        (fun z ↦ Complex.exp (t₁ : ℂ) * g₁ z) '' Metric.ball 0 1 ⊆
          (fun z ↦ Complex.exp (t₂ : ℂ) * g₂ z) '' Metric.ball 0 1 →
        -M * (t₂ - t₁) ^ 2 ≤ deBrangesEnergy r g₂ t₂ - deBrangesEnergy r g₁ t₁ := by
  have htaylor_all :
      ∃ C_tau : ℝ, 0 ≤ C_tau ∧ ∀ k ∈ Finset.Icc 1 r, ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
        |Real.deBrangesWeight r k t₂ - Real.deBrangesWeight r k t₁ -
          deriv (Real.deBrangesWeight r k) t₂ * (t₂ - t₁)| ≤ C_tau * (t₂ - t₁) ^ 2 := by
    choose C_fn hC_nonneg hC_bound using fun k : ℕ ↦ Real.exists_taylor_bound_deBrangesWeight r k
    refine ⟨∑ k ∈ Finset.Icc 1 r, C_fn k, Finset.sum_nonneg fun k _ ↦ hC_nonneg k,
      fun k hk {t₁ t₂} ht₁ ht₁₂ ↦ ?_⟩
    have hle : C_fn k ≤ ∑ j ∈ Finset.Icc 1 r, C_fn j :=
      Finset.single_le_sum (fun j _ ↦ hC_nonneg j) hk
    exact (hC_bound k ht₁ ht₁₂).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  obtain ⟨C_tau, hC_tau0, hC_tau⟩ := htaylor_all
  refine ⟨∑ k ∈ Finset.Icc 1 r, stepTermConst r C_tau k,
    Finset.sum_nonneg fun k _ ↦ by
      dsimp only [stepTermConst, stepAMax, stepDMax, stepVMax]
      positivity,
    fun {g₁ g₂ t₁ t₂} hg₁ hg₂ ht₁ ht₁₂ hδ_small himg ↦ ?_⟩
  set δ : ℝ := t₂ - t₁
  have hδ0 : 0 < δ := sub_pos.mpr ht₁₂
  have ht₂0 : 0 ≤ t₂ := by linarith
  have himg_rel :
      (fun z ↦ Complex.exp (-(δ : ℂ)) * g₁ z) '' Metric.ball 0 1 ⊆
        g₂ '' Metric.ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hw_eq⟩ := himg ⟨z, hz, rfl⟩
    refine ⟨w, hw, ?_⟩
    dsimp only at hw_eq ⊢
    apply mul_left_cancel₀ (Complex.exp_ne_zero (t₂ : ℂ))
    calc
      Complex.exp (t₂ : ℂ) * g₂ w = Complex.exp (t₁ : ℂ) * g₁ z := hw_eq
      _ = Complex.exp (t₂ : ℂ) * (Complex.exp (-(δ : ℂ)) * g₁ z) := by
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2
            dsimp only [δ]
            push_cast
            ring
  obtain ⟨P, hP_cara, hstep_coeff⟩ :=
    exists_caratheodory_subordination_step hg₁ hg₂ hδ0 hδ_small himg_rel
  let V : ℕ → ℂ := fun k ↦
    (k : ℂ) * logCoeff g₂ k +
      (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
      ∑ j ∈ Finset.Icc 1 (k - 1),
        (j : ℂ) * logCoeff g₂ j *
          (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))
  have hpos_vel := herglotz_deBranges_velocity_nonneg r (logCoeff g₂) ht₂0 hP_cara
  have htau_bound : ∀ k ∈ Finset.Icc 1 r, ∀ s : ℝ, 0 ≤ s →
      Real.deBrangesWeight r k s ≤ ((r + 1 : ℕ) : ℝ) := by
    intro k hk s hs
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
    have hanti : AntitoneOn (Real.deBrangesWeight r k) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u _ ↦ (Real.hasDerivAt_deBrangesWeight hk1 hkr u).continuousAt.continuousWithinAt)
        (fun u _ ↦
          (Real.hasDerivAt_deBrangesWeight hk1 hkr u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ Real.deriv_deBrangesWeight_nonpos r k (interior_subset hu))
    have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have hle0 := hanti h0_mem hs hs
    rw [Real.deBrangesWeight_zero hk1 hkr] at hle0
    have hsub_le : ((r + 1 - k : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (r + 1) k
    exact hle0.trans hsub_le
  have hderiv_tau_abs : ∀ k ∈ Finset.Icc 1 r,
      |deriv (Real.deBrangesWeight r k) t₂| ≤ (k : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hd_np := Real.deriv_deBrangesWeight_nonpos r k ht₂0
    have hd1_np := Real.deriv_deBrangesWeight_nonpos r (k + 1) ht₂0
    have hode := Real.deBrangesWeight_sub_succ hk1 hkr t₂
    rw [neg_div] at hode
    have hsecond_le : deriv (Real.deBrangesWeight r (k + 1)) t₂ / ((k : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hd1_np hk1_pos.le
    have htau_next_nonneg : 0 ≤ Real.deBrangesWeight r (k + 1) t₂ :=
      Real.deBrangesWeight_nonneg r (k + 1) ht₂0
    have htau_k_le := htau_bound k hk t₂ ht₂0
    have hdiv_le : (-deriv (Real.deBrangesWeight r k) t₂) / (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      rw [neg_div]
      linarith [hode, hsecond_le, htau_next_nonneg, htau_k_le]
    rw [abs_of_nonpos hd_np, mul_comm ((k : ℝ)), ← div_le_iff₀ hk_pos]
    exact hdiv_le
  have hP_coeff_le : ∀ m : ℕ, 1 ≤ m →
      ‖iteratedDeriv m P 0 / (m.factorial : ℂ)‖ ≤ 2 := fun m hm ↦
    hP_cara.norm_iteratedDeriv_zero_div_factorial_le hm
  have hV_norm : ∀ k ∈ Finset.Icc 1 r, ‖V k‖ ≤ stepVMax k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have h1 : ‖(k : ℂ) * logCoeff g₂ k‖ ≤ (2 : ℝ) ^ (k + 1) := by
      rw [norm_mul, Complex.norm_natCast, mul_comm, ← le_div_iff₀ hk_pos]
      exact norm_logCoeff_le_of_isSchlicht hg₂ hk1
    have h2 : ‖(iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [hP_coeff_le k hk1]
    have h3 :
        ‖∑ j ∈ Finset.Icc 1 (k - 1),
          (j : ℂ) * logCoeff g₂ j *
            (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))‖ ≤
          2 * (k : ℝ) * (2 : ℝ) ^ (k + 1) := by
      calc
        ‖∑ j ∈ Finset.Icc 1 (k - 1),
            (j : ℂ) * logCoeff g₂ j *
              (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))‖
            ≤ ∑ j ∈ Finset.Icc 1 (k - 1),
                ‖(j : ℂ) * logCoeff g₂ j *
                  (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc 1 (k - 1), (2 * (2 : ℝ) ^ (k + 1)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hj_le : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
              have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
              have hj_lc : (j : ℝ) * ‖logCoeff g₂ j‖ ≤ (2 : ℝ) ^ (j + 1) := by
                rw [mul_comm, ← le_div_iff₀ hj_pos]
                exact norm_logCoeff_le_of_isSchlicht hg₂ hj1
              have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hp_kj : ‖iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)‖ ≤ 2 :=
                hP_coeff_le (k - j) (by omega)
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              calc
                (j : ℝ) * ‖logCoeff g₂ j‖ *
                    ‖iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)‖
                    ≤ (2 : ℝ) ^ (k + 1) * 2 :=
                      mul_le_mul (hj_lc.trans hpow_le) hp_kj (norm_nonneg _) (by positivity)
                _ = 2 * (2 : ℝ) ^ (k + 1) := by ring
        _ = ((k - 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (k + 1)) := by
              rw [Finset.sum_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega,
                nsmul_eq_mul]
        _ ≤ (k : ℝ) * (2 * (2 : ℝ) ^ (k + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Nat.sub_le k 1
        _ = 2 * (k : ℝ) * (2 : ℝ) ^ (k + 1) := by ring
    dsimp only [V, stepVMax]
    have htri1 := norm_add_le
      ((k : ℂ) * logCoeff g₂ k + (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2)
      (∑ j ∈ Finset.Icc 1 (k - 1),
        (j : ℂ) * logCoeff g₂ j * (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)))
    have htri2 := norm_add_le ((k : ℂ) * logCoeff g₂ k)
      ((iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2)
    linarith [htri1, htri2, h1, h2, h3]
  have hterm_lower : ∀ k ∈ Finset.Icc 1 r,
      δ * (((k : ℝ) * ‖logCoeff g₂ k‖ ^ 2 - 1 / (k : ℝ)) *
          deriv (Real.deBrangesWeight r k) t₂ +
        2 * ((k : ℂ) * starRingEnd ℂ (logCoeff g₂ k) * V k).re *
          Real.deBrangesWeight r k t₂) -
        stepTermConst r C_tau k * δ ^ 2 ≤
      ((k : ℝ) * ‖logCoeff g₂ k‖ ^ 2 - 1 / (k : ℝ)) * Real.deBrangesWeight r k t₂ -
        ((k : ℝ) * ‖logCoeff g₁ k‖ ^ 2 - 1 / (k : ℝ)) * Real.deBrangesWeight r k t₁ := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hknorm : (k : ℝ) * ‖logCoeff g₂ k‖ ≤ (2 : ℝ) ^ (k + 1) := by
      rw [mul_comm, ← le_div_iff₀ hk_pos]
      exact norm_logCoeff_le_of_isSchlicht hg₂ hk1
    exact deBranges_term_step_lower hk1 hδ0 (hδ_small.trans (by norm_num)) hC_tau0
      (Real.deBrangesWeight_nonneg r k ht₂0) (htau_bound k hk t₂ ht₂0)
      (hderiv_tau_abs k hk) (hC_tau k hk ht₁ ht₁₂.le)
      hknorm (hV_norm k hk) (hstep_coeff k hk1)
  rw [deBrangesEnergy_def, deBrangesEnergy_def, ← Finset.sum_sub_distrib]
  have hsum_low := Finset.sum_le_sum hterm_lower
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_low
  have hvel_nonneg : 0 ≤ δ * ∑ k ∈ Finset.Icc 1 r,
      (((k : ℝ) * ‖logCoeff g₂ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t₂ +
        2 * ((k : ℂ) * starRingEnd ℂ (logCoeff g₂ k) * V k).re *
          Real.deBrangesWeight r k t₂) :=
    mul_nonneg hδ0.le hpos_vel
  linarith

/-- **Milin's inequality along a normalized univalent subordination chain:** if `g : ℝ → ℂ → ℂ`
satisfies `IsSchlicht (g t)` for all `0 ≤ t` and
`e^{t₁} g(t₁)(B(0, 1)) ⊆ e^{t₂} g(t₂)(B(0, 1))` whenever `0 ≤ t₁ ≤ t₂`, then for every
`r : ℕ`, $\sum_{k=1}^r (r + 1 - k)(k |\gamma_k(g_0)|^2 - 1/k) \le 0$. -/
theorem milin_inequality_of_subordination_chain (g : ℝ → ℂ → ℂ)
    (hg : ∀ t : ℝ, 0 ≤ t → IsSchlicht (g t))
    (hchain : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      (fun z ↦ Complex.exp (t₁ : ℂ) * g t₁ z) '' Metric.ball 0 1 ⊆
        (fun z ↦ Complex.exp (t₂ : ℂ) * g t₂ z) '' Metric.ball 0 1)
    (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r,
      (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖logCoeff (g 0) k‖ ^ 2 - 1 / (k : ℝ)) ≤ 0 := by
  obtain ⟨M, hM0, hstep⟩ := exists_subordination_step_deBrangesEnergy_bound r
  have hmono : ∀ T : ℝ, 0 ≤ T → deBrangesEnergy r (g 0) 0 ≤ deBrangesEnergy r (g T) T := by
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact le_rfl
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (10 * T)
      have hN_bound : ∀ N : ℕ, N₀ + 1 ≤ N →
          deBrangesEnergy r (g 0) 0 - deBrangesEnergy r (g T) T ≤
            M * T ^ 2 / (N : ℝ) := by
        intro N hN
        have hN_pos_nat : 0 < N := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
        have hmesh : T / (N : ℝ) ≤ 1 / 10 := by
          rw [div_le_iff₀ hN_pos]
          have h1 : 10 * T < (N₀ : ℝ) := hN₀
          have h2 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast (show N₀ < N by omega)
          linarith
        let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / (N : ℝ)
        have hs0 : s 0 = 0 := by simp [s]
        have hsN : s N = T := by
          dsimp only [s]
          exact mul_div_cancel_left₀ T hN_pos.ne'
        have htel :
            (∑ j ∈ Finset.range N,
              (deBrangesEnergy r (g (s (j + 1))) (s (j + 1)) -
                deBrangesEnergy r (g (s j)) (s j))) =
              deBrangesEnergy r (g T) T - deBrangesEnergy r (g 0) 0 := by
          rw [Finset.sum_range_sub (fun j ↦ deBrangesEnergy r (g (s j)) (s j)) N, hsN, hs0]
        have heach : ∀ j ∈ Finset.range N,
            -(M * (T / (N : ℝ)) ^ 2) ≤
              deBrangesEnergy r (g (s (j + 1))) (s (j + 1)) -
                deBrangesEnergy r (g (s j)) (s j) := by
          intro j _
          have hsj_nn : 0 ≤ s j := by
            dsimp only [s]
            positivity
          have hs_diff : s (j + 1) - s j = T / (N : ℝ) := by
            dsimp only [s]
            push_cast
            ring
          have hs_lt : s j < s (j + 1) := by
            have hpos_step : 0 < T / (N : ℝ) := div_pos hT_pos hN_pos
            linarith
          have hsj1_nn : 0 ≤ s (j + 1) := by linarith
          have hlow := hstep (hg (s j) hsj_nn) (hg (s (j + 1)) hsj1_nn) hsj_nn hs_lt
            (hs_diff ▸ hmesh) (hchain hsj_nn hs_lt.le)
          rw [hs_diff] at hlow
          linarith
        have hsum_ge := Finset.sum_le_sum heach
        rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
        have hsimp : (N : ℝ) * -(M * (T / (N : ℝ)) ^ 2) = -(M * T ^ 2 / (N : ℝ)) := by
          field_simp [hN_pos.ne']
        linarith
      have hlim : Tendsto (fun N : ℕ ↦ M * T ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := M * T ^ 2)).div_atTop tendsto_natCast_atTop_atTop
      have hle_zero : deBrangesEnergy r (g 0) 0 - deBrangesEnergy r (g T) T ≤ 0 :=
        ge_of_tendsto hlim ((eventually_ge_atTop (N₀ + 1)).mono hN_bound)
      linarith
  have hlim_T :
      Tendsto
        (fun T : ℝ ↦ ∑ k ∈ Finset.Icc 1 r,
          ((2 : ℝ) ^ (2 * k + 2) + 1) * Real.deBrangesWeight r k T)
        atTop (𝓝 0) :=
    tendsto_sum_atTop_zero (Finset.Icc 1 r) fun k _ ↦ by
      simpa using (Real.tendsto_deBrangesWeight_atTop r k).const_mul ((2 : ℝ) ^ (2 * k + 2) + 1)
  have hupper_T : ∀ T : ℝ, 0 ≤ T →
      deBrangesEnergy r (g T) T ≤
        ∑ k ∈ Finset.Icc 1 r, ((2 : ℝ) ^ (2 * k + 2) + 1) * Real.deBrangesWeight r k T := by
    intro T hT
    rw [deBrangesEnergy_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hknorm : (k : ℝ) * ‖logCoeff (g T) k‖ ≤ (2 : ℝ) ^ (k + 1) := by
      rw [mul_comm, ← le_div_iff₀ hk_pos]
      exact norm_logCoeff_le_of_isSchlicht (hg T hT) hk1
    have hsq : (k : ℝ) * ‖logCoeff (g T) k‖ ^ 2 ≤ (2 : ℝ) ^ (2 * k + 2) := by
      have h1 : ((k : ℝ) * ‖logCoeff (g T) k‖) ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hknorm 2
      have h2 : (k : ℝ) * ‖logCoeff (g T) k‖ ^ 2 ≤ ((k : ℝ) * ‖logCoeff (g T) k‖) ^ 2 := by
        calc
          (k : ℝ) * ‖logCoeff (g T) k‖ ^ 2 = 1 * ((k : ℝ) * ‖logCoeff (g T) k‖ ^ 2) :=
            (one_mul _).symm
          _ ≤ (k : ℝ) * ((k : ℝ) * ‖logCoeff (g T) k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hk_ge1 (by positivity)
          _ = ((k : ℝ) * ‖logCoeff (g T) k‖) ^ 2 := by ring
      have h3 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (2 * k + 2) := by
        rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
      exact (h2.trans h1).trans_eq h3
    have hinv_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    have htau_nn : 0 ≤ Real.deBrangesWeight r k T := Real.deBrangesWeight_nonneg r k hT
    exact mul_le_mul_of_nonneg_right (by linarith) htau_nn
  have h0_le : deBrangesEnergy r (g 0) 0 ≤ 0 :=
    ge_of_tendsto hlim_T ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
      (hmono T hT).trans (hupper_T T hT))
  have h0_eq :
      deBrangesEnergy r (g 0) 0 =
        ∑ k ∈ Finset.Icc 1 r,
          (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖logCoeff (g 0) k‖ ^ 2 - 1 / (k : ℝ)) := by
    rw [deBrangesEnergy_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Real.deBrangesWeight_zero (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2, mul_comm]
  linarith [h0_le, h0_eq]

end Complex
