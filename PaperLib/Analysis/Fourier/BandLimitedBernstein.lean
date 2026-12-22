module

public import PaperLib.Analysis.Fourier.PaleyWienerEntire

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Phragmén–Lindelöf Propagation, Cauchy–Bernstein Bounds, and Finite-Difference Shrinkage

For a continuous $\sigma$-band-limited function $f \in B_\sigma(\mathbb{R})$ ($\sigma \ge 0$)
bounded on $\mathbb{R}$ by $\|f\|_\infty \le M$, the forward Paley–Wiener theorem supplies an
entire extension $F \colon \mathbb{C} \to \mathbb{C}$ satisfying $F|_{\mathbb{R}} = f$ and a
qualitative exponential-type growth bound $|F(z)| \le C e^{\sigma |\mathrm{Im}\,z|}$. This module
develops the quantitative complex-analytic and finite-difference estimates connecting
band-limitedness to uniform derivative bounds and iterated finite-difference shrinkage:

1. **Phragmén–Lindelöf exponential-type propagation**:
   `Complex.norm_le_mul_exp_of_upperHalfPlane_exp_type`,
   `Complex.norm_le_mul_exp_of_lowerHalfPlane_exp_type`,
   `Complex.norm_le_mul_exp_of_exp_type`, and
   `MeasureTheory.IsBandLimited.exists_entire_tight_exp_bound` propagate a real-axis bound
   $|F(x)| \le M$ and an a priori exponential-type bound $|F(z)| \le C e^{\sigma |\mathrm{Im}\,z|}$
   to the sharp global bound $|F(z)| \le M e^{\sigma |\mathrm{Im}\,z|}$ via the half-disk maximum
   modulus principle on $H_\eta(z) = F(z) e^{i\sigma z} (1 - i\eta z)^{-1}$.
2. **Cauchy–Bernstein iterated derivative estimates**:
   `Complex.norm_iteratedDeriv_le_of_exp_type`,
   `Complex.norm_iteratedDeriv_real_le_of_exp_type`,
   `MeasureTheory.IsBandLimited.contDiff_top_of_continuous`, and
   `MeasureTheory.IsBandLimited.norm_iteratedDeriv_le` prove that any entire function with
   $|F(z)| \le M e^{\sigma |\mathrm{Im}\,z|}$ (and hence any continuous $\sigma$-band-limited
   function bounded by $M$ on $\mathbb{R}$) is $C^\infty$ on $\mathbb{R}$ and satisfies
   $|f^{(N)}(x)| \le (\sigma e)^N M$ for all $N \in \mathbb{N}$ and $x \in \mathbb{R}$ by applying
   Cauchy's derivative estimate on the circle of radius $R = N / \sigma$.
3. **Iterated backward finite differences and band-limited shrinkage**:
   `MeasureTheory.bwdDiff`, `MeasureTheory.iteratedBwdDiff_eq_sum`,
   `MeasureTheory.norm_bwdDiff_le_of_norm_deriv_le`,
   `MeasureTheory.norm_iteratedBwdDiff_le_of_norm_iteratedDeriv_le`,
   `MeasureTheory.IsBandLimited.norm_iteratedBwdDiff_le`, and
   `MeasureTheory.IsBandLimited.norm_sum_choose_sample_le` establish the binomial expansion
   $(\nabla_T^N f)(x) = \sum_{j=0}^N (-1)^j \binom{N}{j} f(x - jT)$ and the uniform shrinkage bound
   $|(\nabla_T^N f)(x)| \le (T \sigma e)^N M$.
4. **Non-vacuity and sharpness witnesses**:
   `MeasureTheory.norm_iteratedBwdDiff_sinc_le` and
   `Complex.exists_exp_type_deriv_attains_sigma_pow`.

## Main declarations

* `Complex.norm_le_mul_exp_of_upperHalfPlane_exp_type`,
  `Complex.norm_le_mul_exp_of_lowerHalfPlane_exp_type`,
  `Complex.norm_le_mul_exp_of_exp_type`
* `MeasureTheory.IsBandLimited.exists_entire_tight_exp_bound`
* `Complex.norm_iteratedDeriv_le_of_exp_type`,
  `Complex.norm_iteratedDeriv_real_le_of_exp_type`
* `MeasureTheory.IsBandLimited.contDiff_top_of_continuous`,
  `MeasureTheory.IsBandLimited.norm_iteratedDeriv_le`
* `MeasureTheory.bwdDiff`, `MeasureTheory.bwdDiff_def`, `MeasureTheory.bwdDiff_apply`,
  `MeasureTheory.iteratedBwdDiff_eq_sum`
* `MeasureTheory.norm_bwdDiff_le_of_norm_deriv_le`,
  `MeasureTheory.norm_iteratedBwdDiff_le_of_norm_iteratedDeriv_le`,
  `MeasureTheory.IsBandLimited.norm_iteratedBwdDiff_le`,
  `MeasureTheory.IsBandLimited.norm_sum_choose_sample_le`
* `MeasureTheory.norm_iteratedBwdDiff_sinc_le`,
  `Complex.exists_exp_type_deriv_attains_sigma_pow`

## References

* Gal Shtendel, Ayush Bhandari, *Unlimited Sampling of Multiband Signals: Single-Channel
  Acquisition and Recovery*, arXiv:2510.27110 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace Complex

/-! ### 1. Phragmén–Lindelöf Propagation for Exponential-Type Entire Functions -/

private theorem sq_norm_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem sq_norm_one_sub_I_mul (η : ℝ) (z : ℂ) :
    ‖1 - Complex.I * (η : ℂ) * z‖ ^ 2 = 1 + 2 * η * z.im + η ^ 2 * ‖z‖ ^ 2 := by
  have hre : (1 - Complex.I * (η : ℂ) * z).re = 1 + η * z.im := by
    simp [Complex.sub_re, Complex.mul_re, Complex.mul_im]
  have him : (1 - Complex.I * (η : ℂ) * z).im = -(η * z.re) := by
    simp [Complex.sub_im, Complex.mul_im, Complex.mul_re]
  rw [sq_norm_eq_re_sq_add_im_sq, hre, him, sq_norm_eq_re_sq_add_im_sq]
  ring

/-- Auxiliary half-disk maximum-modulus estimate for the damped Phragmén–Lindelöf function
`z ↦ F z * exp (I * σ * z) * (1 - I * η * z)⁻¹`. -/
private theorem norm_mul_exp_le_of_upperHalfPlane_damped
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M C η : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hη : 0 < η)
    (h_real : ∀ x : ℝ, ‖F x‖ ≤ M)
    (h_exp : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * |z.im|))
    {z₀ : ℂ} (hz₀_pos : 0 < z₀.im) :
    ‖F z₀‖ * Real.exp (-σ * z₀.im) ≤ M * (1 + η * ‖z₀‖) := by
  have h_w_one : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖1 - Complex.I * (η : ℂ) * z‖ := fun z hz ↦
    (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp
      (by rw [sq_norm_one_sub_I_mul]; nlinarith)
  have h_w_ne : ∀ z : ℂ, 0 ≤ z.im → 1 - Complex.I * (η : ℂ) * z ≠ 0 := fun z hz hc ↦ by
    have h1 := h_w_one z hz
    rw [hc, norm_zero] at h1
    linarith
  have h_w_eta : ∀ z : ℂ, 0 ≤ z.im → η * ‖z‖ ≤ ‖1 - Complex.I * (η : ℂ) * z‖ := fun z hz ↦
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp
      (by rw [sq_norm_one_sub_I_mul]; nlinarith)
  let A : ℝ := C / (M * η)
  let R : ℝ := max (‖z₀‖ + 1) (max 1 (A + 1))
  have hR_gt_z0 : ‖z₀‖ < R := by linarith [le_max_left (‖z₀‖ + 1) (max 1 (A + 1))]
  have hR_ge_one : 1 ≤ R :=
    (le_max_left 1 (A + 1)).trans (le_max_right (‖z₀‖ + 1) (max 1 (A + 1)))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hR_ge_A : A ≤ R := by
    linarith [(le_max_right 1 (A + 1)).trans (le_max_right (‖z₀‖ + 1) (max 1 (A + 1)))]
  let D_R : Set ℂ := {z : ℂ | 0 < z.im} ∩ Metric.ball 0 R
  have hD_open : IsOpen D_R :=
    (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
  have hD_bdd : Bornology.IsBounded D_R := Metric.isBounded_ball.subset Set.inter_subset_right
  have hcl : closure D_R ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R} :=
    closure_minimal (fun z hz ↦ ⟨hz.1.le, (mem_ball_zero_iff.mp hz.2).le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const))
  let H : ℂ → ℂ := fun z ↦
    F z * Complex.exp (Complex.I * (σ : ℂ) * z) * (1 - Complex.I * (η : ℂ) * z)⁻¹
  have h_exp_norm : ∀ z : ℂ,
      ‖Complex.exp (Complex.I * (σ : ℂ) * z)‖ = Real.exp (-σ * z.im) := fun z ↦ by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hDiff : DifferentiableOn ℂ H (closure D_R) := by
    intro z hz
    have hz_im : 0 ≤ z.im := (hcl hz).1
    have h1 : DifferentiableAt ℂ F z := hF.differentiableAt
    have h2 : DifferentiableAt ℂ (fun w ↦ Complex.exp (Complex.I * (σ : ℂ) * w)) z :=
      ((differentiableAt_const (Complex.I * (σ : ℂ))).mul differentiableAt_id).cexp
    have h3 : DifferentiableAt ℂ (fun w ↦ (1 - Complex.I * (η : ℂ) * w)⁻¹) z :=
      ((differentiableAt_const 1).sub
        ((differentiableAt_const (Complex.I * (η : ℂ))).mul differentiableAt_id)).inv
        (h_w_ne z hz_im)
    exact ((h1.mul h2).mul h3).differentiableWithinAt
  have hDC : DiffContOnCl ℂ H D_R := ⟨hDiff.mono subset_closure, hDiff.continuousOn⟩
  have h_frontier : ∀ z ∈ frontier D_R, ‖H z‖ ≤ M := by
    intro z hz
    have hz_cl : 0 ≤ z.im ∧ ‖z‖ ≤ R := hcl hz.1
    have hz_not : ¬ (0 < z.im ∧ ‖z‖ < R) := by
      have hz2 : z ∉ interior D_R := hz.2
      rwa [hD_open.interior_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_ball_zero_iff] at hz2
    have h_cases : z.im = 0 ∨ ‖z‖ = R := by
      rcases hz_cl.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hz_cl.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact False.elim (hz_not ⟨h1, h2⟩)
    rcases h_cases with h_im_zero | h_norm_R
    · have hz_real : z = (z.re : ℂ) := Complex.ext rfl h_im_zero
      simp only [H, norm_mul, h_exp_norm, h_im_zero, mul_zero, Real.exp_zero, mul_one, norm_inv]
      have hw_inv : ‖1 - Complex.I * (η : ℂ) * z‖⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (h_w_one z hz_cl.1)
      calc ‖F z‖ * ‖1 - Complex.I * (η : ℂ) * z‖⁻¹ ≤ ‖F z‖ * 1 := by gcongr
        _ = ‖F (z.re : ℂ)‖ := by rw [mul_one, ← hz_real]
        _ ≤ M := h_real z.re
    · have h_Fz : ‖F z‖ * Real.exp (-σ * z.im) ≤ C := by
        have h1 := h_exp z
        rw [abs_of_nonneg hz_cl.1] at h1
        calc ‖F z‖ * Real.exp (-σ * z.im)
            ≤ C * Real.exp (σ * z.im) * Real.exp (-σ * z.im) := by gcongr
          _ = C * Real.exp (σ * z.im + (-σ * z.im)) := by rw [mul_assoc, ← Real.exp_add]
          _ = C := by simp
      have h_wR : η * R ≤ ‖1 - Complex.I * (η : ℂ) * z‖ := by
        simpa [h_norm_R] using h_w_eta z hz_cl.1
      have h_w_pos : 0 < ‖1 - Complex.I * (η : ℂ) * z‖ :=
        lt_of_lt_of_le (mul_pos hη hR_pos) h_wR
      simp only [H, norm_mul, h_exp_norm, norm_inv]
      rw [← div_eq_mul_inv, div_le_iff₀ h_w_pos]
      calc ‖F z‖ * Real.exp (-σ * z.im)
          ≤ C := h_Fz
        _ = M * A * η := by
            dsimp only [A]
            field_simp [hM.ne', hη.ne']
        _ ≤ M * R * η := by gcongr
        _ = M * (η * R) := by ring
        _ ≤ M * ‖1 - Complex.I * (η : ℂ) * z‖ := by gcongr
  have hz0_mem : z₀ ∈ closure D_R := subset_closure ⟨hz₀_pos, mem_ball_zero_iff.mpr hR_gt_z0⟩
  have h_max := Complex.norm_le_of_forall_mem_frontier_norm_le hD_bdd hDC h_frontier hz0_mem
  simp only [H, norm_mul, h_exp_norm, norm_inv] at h_max
  have hw0_pos : 0 < ‖1 - Complex.I * (η : ℂ) * z₀‖ :=
    lt_of_lt_of_le zero_lt_one (h_w_one z₀ hz₀_pos.le)
  rw [← div_eq_mul_inv, div_le_iff₀ hw0_pos] at h_max
  have hw0_le : ‖1 - Complex.I * (η : ℂ) * z₀‖ ≤ 1 + η * ‖z₀‖ := by
    calc ‖1 - Complex.I * (η : ℂ) * z₀‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (η : ℂ) * z₀‖ := norm_sub_le _ _
      _ = 1 + η * ‖z₀‖ := by simp [Complex.norm_real, abs_of_pos hη]
  exact h_max.trans (by gcongr)

/-- **Upper half-plane Phragmén–Lindelöf exponential-type bound**: if an entire function
`F : ℂ → ℂ` satisfies `‖F x‖ ≤ M` for all `x : ℝ` and `‖F z‖ ≤ C * Real.exp (σ * |z.im|)` for all
`z : ℂ`, then `‖F z‖ ≤ M * Real.exp (σ * z.im)` for all `z : ℂ` with `0 ≤ z.im`. -/
theorem norm_le_mul_exp_of_upperHalfPlane_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M C : ℝ}
    (h_real : ∀ x : ℝ, ‖F x‖ ≤ M)
    (h_exp : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * |z.im|))
    {z : ℂ} (hz : 0 ≤ z.im) :
    ‖F z‖ ≤ M * Real.exp (σ * z.im) := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg (F (0 : ℝ))).trans (h_real 0)
  have hC_nonneg : 0 ≤ C := by simpa using (norm_nonneg (F 0)).trans (h_exp 0)
  rcases hz.eq_or_lt with hz_eq | hz_pos
  · rw [← hz_eq, mul_zero, Real.exp_zero, mul_one,
      show z = (z.re : ℂ) from Complex.ext rfl hz_eq.symm]
    exact h_real z.re
  · suffices h_prod : ‖F z‖ * Real.exp (-σ * z.im) ≤ M by
      calc ‖F z‖ = ‖F z‖ * Real.exp (-σ * z.im) * Real.exp (σ * z.im) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ M * Real.exp (σ * z.im) := by gcongr
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let Mδ : ℝ := M + δ
    let Cδ : ℝ := C + 1
    have hMδ_pos : 0 < Mδ := by positivity
    have hCδ_pos : 0 < Cδ := by positivity
    have h_eta : ∀ η : ℝ, 0 < η → ‖F z‖ * Real.exp (-σ * z.im) ≤ Mδ * (1 + η * ‖z‖) :=
      fun η hη ↦ norm_mul_exp_le_of_upperHalfPlane_damped hF hMδ_pos hCδ_pos hη
        (fun x ↦ (h_real x).trans (by dsimp only [Mδ]; linarith))
        (fun w ↦ (h_exp w).trans (mul_le_mul_of_nonneg_right
          (by dsimp only [Cδ]; linarith) (Real.exp_nonneg _)))
        hz_pos
    have hcont_eta : Continuous (fun η : ℝ ↦ Mδ * (1 + η * ‖z‖)) := by fun_prop
    simpa [Mδ] using ge_of_tendsto
      ((hcont_eta.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun η (hη : η ∈ Set.Ioi 0) ↦ h_eta η hη)

/-- **Lower half-plane Phragmén–Lindelöf exponential-type bound**: if an entire function
`F : ℂ → ℂ` satisfies `‖F x‖ ≤ M` for all `x : ℝ` and `‖F z‖ ≤ C * Real.exp (σ * |z.im|)` for all
`z : ℂ`, then `‖F z‖ ≤ M * Real.exp (-σ * z.im)` for all `z : ℂ` with `z.im ≤ 0`. -/
theorem norm_le_mul_exp_of_lowerHalfPlane_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M C : ℝ}
    (h_real : ∀ x : ℝ, ‖F x‖ ≤ M)
    (h_exp : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * |z.im|))
    {z : ℂ} (hz : z.im ≤ 0) :
    ‖F z‖ ≤ M * Real.exp (-σ * z.im) := by
  have h_app := norm_le_mul_exp_of_upperHalfPlane_exp_type
    (F := fun w : ℂ ↦ F (-w)) (hF.comp differentiable_neg)
    (fun x : ℝ ↦ by simpa using h_real (-x))
    (fun w : ℂ ↦ by simpa using h_exp (-w))
    (z := -z) (by simp [hz])
  simpa [neg_mul] using h_app

/-- **Full-plane Phragmén–Lindelöf exponential-type bound**: if an entire function `F : ℂ → ℂ`
satisfies `‖F x‖ ≤ M` for all `x : ℝ` and `‖F z‖ ≤ C * Real.exp (σ * |z.im|)` for all `z : ℂ`,
then `‖F z‖ ≤ M * Real.exp (σ * |z.im|)` for all `z : ℂ`. -/
theorem norm_le_mul_exp_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M C : ℝ}
    (h_real : ∀ x : ℝ, ‖F x‖ ≤ M)
    (h_exp : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * |z.im|))
    (z : ℂ) :
    ‖F z‖ ≤ M * Real.exp (σ * |z.im|) := by
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact norm_le_mul_exp_of_upperHalfPlane_exp_type hF h_real h_exp hz
  · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]
    exact norm_le_mul_exp_of_lowerHalfPlane_exp_type hF h_real h_exp hz

end Complex

namespace MeasureTheory

/-- **Tight Paley–Wiener entire extension**: every continuous `σ`-band-limited function `f : ℝ → ℂ`
(`0 ≤ σ`) satisfying `‖f x‖ ≤ M` for all `x : ℝ` extends to an entire function `F : ℂ → ℂ` such
that `F (x : ℂ) = f x` on `ℝ` and `‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ`. -/
theorem IsBandLimited.exists_entire_tight_exp_bound
    {σ M : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf : IsBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ x : ℝ, F (x : ℂ) = f x) ∧
      (∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|)) := by
  obtain ⟨F, hF_diff, ⟨C, _, hC_bd⟩, _, hF_eq⟩ := hf.exists_entire_exp_bound hσ
  have h_real : ∀ x : ℝ, ‖F x‖ ≤ M := fun x ↦ by
    rw [hF_eq hcont x]
    exact hM x
  exact ⟨F, hF_diff, hF_eq hcont, Complex.norm_le_mul_exp_of_exp_type hF_diff h_real hC_bd⟩

end MeasureTheory

namespace Complex

/-! ### 2. Cauchy–Bernstein Derivative Estimates -/

/-- **Cauchy–Bernstein iterated derivative bound for entire functions of exponential type**: if
`F : ℂ → ℂ` is entire and satisfies `‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ` with `0 ≤ σ`, then
`‖iteratedDeriv N F (x : ℂ)‖ ≤ (σ * Real.exp 1) ^ N * M` for all `N : ℕ` and `x : ℝ`. -/
theorem norm_iteratedDeriv_le_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|))
    (N : ℕ) (x : ℝ) :
    ‖iteratedDeriv N F (x : ℂ)‖ ≤ (σ * Real.exp 1) ^ N * M := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (F 0)).trans (hbound 0)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simpa using hbound (x : ℂ)
  · rcases hσ.eq_or_lt with rfl | hσ_pos
    · rw [zero_mul, zero_pow hN_pos.ne', zero_mul]
      by_contra hne
      have hpos : 0 < ‖iteratedDeriv N F (x : ℂ)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun h0 ↦ hne (le_of_eq h0)))
      let K : ℝ := (N.factorial : ℝ) * M
      let R : ℝ := max 1 (K / ‖iteratedDeriv N F (x : ℂ)‖ + 1)
      have hR_ge_one : 1 ≤ R := le_max_left _ _
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
      have h_sphere : ∀ z ∈ Metric.sphere (x : ℂ) R, ‖F z‖ ≤ M := fun z _ ↦ by
        simpa using hbound z
      have h_cauchy :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N hR_pos hF.diffContOnCl h_sphere
      have hR_pow : R ≤ R ^ N := by
        simpa using pow_le_pow_right₀ hR_ge_one hN_pos
      have h1 : ‖iteratedDeriv N F (x : ℂ)‖ * R ^ N ≤ K :=
        (le_div_iff₀ (pow_pos hR_pos N)).mp h_cauchy
      have h2 : ‖iteratedDeriv N F (x : ℂ)‖ * R ≤ K :=
        (mul_le_mul_of_nonneg_left hR_pow (norm_nonneg _)).trans h1
      have hR_gt : K / ‖iteratedDeriv N F (x : ℂ)‖ + 1 ≤ R := le_max_right _ _
      have h3 : K ≤ (R - 1) * ‖iteratedDeriv N F (x : ℂ)‖ :=
        (div_le_iff₀ hpos).mp (by linarith)
      nlinarith
    · have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      let R : ℝ := (N : ℝ) / σ
      have hR_pos : 0 < R := div_pos hN_cast hσ_pos
      have h_sphere : ∀ z ∈ Metric.sphere (x : ℂ) R, ‖F z‖ ≤ M * Real.exp (N : ℝ) := by
        intro z hz
        have hz_dist : ‖z - (x : ℂ)‖ = R := by simpa [dist_eq_norm] using hz
        have hz_im : |z.im| ≤ R := by
          have him : z.im = (z - (x : ℂ)).im := by simp
          rw [him, ← hz_dist]
          exact Complex.abs_im_le_norm (z - (x : ℂ))
        have hσR : σ * |z.im| ≤ (N : ℝ) := by
          calc σ * |z.im| ≤ σ * R := mul_le_mul_of_nonneg_left hz_im hσ
            _ = (N : ℝ) := mul_div_cancel₀ (N : ℝ) hσ_pos.ne'
        exact (hbound z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hσR) hM)
      have h_cauchy :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N hR_pos hF.diffContOnCl h_sphere
      have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
        exact_mod_cast Nat.factorial_le_pow N
      have hexpN : Real.exp (N : ℝ) = Real.exp 1 ^ N := by
        rw [← Real.exp_natCast_mul, mul_one]
      calc ‖iteratedDeriv N F (x : ℂ)‖
          ≤ (N.factorial : ℝ) * (M * Real.exp (N : ℝ)) / R ^ N := h_cauchy
        _ ≤ (N : ℝ) ^ N * (M * (Real.exp 1 ^ N)) / ((N : ℝ) ^ N / σ ^ N) := by
            dsimp only [R]
            rw [div_pow, hexpN]
            gcongr
        _ = (σ * Real.exp 1) ^ N * M := by
            rw [mul_pow]
            field_simp [hN_cast.ne', hσ_pos.ne']

private theorem differentiable_iteratedDeriv_of_differentiable
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (N : ℕ) :
    Differentiable ℂ (iteratedDeriv N F) := by
  induction N with
  | zero => simpa using hF
  | succ N ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private theorem iteratedDeriv_comp_ofReal
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (N : ℕ) (x : ℝ) :
    iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x = iteratedDeriv N F (x : ℂ) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : (iteratedDeriv N fun t : ℝ ↦ F (t : ℂ)) =
        fun t : ℝ ↦ iteratedDeriv N F (t : ℂ) := funext ih
    rw [heq]
    have hdiff := differentiable_iteratedDeriv_of_differentiable hF N (x : ℂ)
    exact hdiff.hasDerivAt.comp_ofReal.deriv

/-- **Cauchy–Bernstein bound for the real restriction of an entire function of exponential type**:
if `F : ℂ → ℂ` is entire and satisfies `‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ` with `0 ≤ σ`,
then `‖iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x‖ ≤ (σ * Real.exp 1) ^ N * M` for all `N : ℕ`
and `x : ℝ`. -/
theorem norm_iteratedDeriv_real_le_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|))
    (N : ℕ) (x : ℝ) :
    ‖iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x‖ ≤ (σ * Real.exp 1) ^ N * M := by
  rw [iteratedDeriv_comp_ofReal hF N x]
  exact norm_iteratedDeriv_le_of_exp_type hF hσ hbound N x

end Complex

namespace MeasureTheory

/-- Every continuous `σ`-band-limited function `f : ℝ → ℂ` is smooth (`ContDiff ℝ ⊤ f`). -/
theorem IsBandLimited.contDiff_top_of_continuous
    {σ : ℝ} {f : ℝ → ℂ} (hf : IsBandLimited σ f) (hcont : Continuous f) :
    ContDiff ℝ ⊤ f := by
  obtain ⟨F, hF_diff, _, _, hF_eq⟩ :=
    (hf.mono (le_max_left σ 0)).exists_entire_exp_bound (le_max_right σ 0)
  have hfeq : f = fun x : ℝ ↦ F (x : ℂ) := funext fun x ↦ (hF_eq hcont x).symm
  rw [hfeq]
  exact (hF_diff.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

/-- **Cauchy–Bernstein iterated derivative bound for band-limited functions**: if `f : ℝ → ℂ` is
continuous, `σ`-band-limited (`0 ≤ σ`), and satisfies `‖f x‖ ≤ M` for all `x : ℝ`, then
`‖iteratedDeriv N f x‖ ≤ (σ * Real.exp 1) ^ N * M` for all `N : ℕ` and `x : ℝ`. -/
theorem IsBandLimited.norm_iteratedDeriv_le
    {σ M : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf : IsBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (N : ℕ) (x : ℝ) :
    ‖iteratedDeriv N f x‖ ≤ (σ * Real.exp 1) ^ N * M := by
  obtain ⟨F, hF_diff, hF_eq, hF_bd⟩ := hf.exists_entire_tight_exp_bound hσ hcont hM
  have hfeq : f = fun t : ℝ ↦ F (t : ℂ) := funext fun t ↦ (hF_eq t).symm
  rw [hfeq]
  exact Complex.norm_iteratedDeriv_real_le_of_exp_type hF_diff hσ hF_bd N x

/-! ### 3. Iterated Backward Finite Differences and Band-Limited Shrinkage -/

/-- The backward finite-difference operator `bwdDiff h g x = g x - g (x - h)` with step `h`. -/
def bwdDiff {E F : Type*} [Sub E] [Sub F] (h : E) (g : E → F) (x : E) : F :=
  g x - g (x - h)

/-- Definitional unfolding of `MeasureTheory.bwdDiff`. -/
theorem bwdDiff_def {E F : Type*} [Sub E] [Sub F] (h : E) (g : E → F) :
    bwdDiff h g = fun x ↦ g x - g (x - h) := rfl

/-- Pointwise evaluation formula for `MeasureTheory.bwdDiff`. -/
@[simp, grind =]
theorem bwdDiff_apply {E F : Type*} [Sub E] [Sub F] (h : E) (g : E → F) (x : E) :
    bwdDiff h g x = g x - g (x - h) := rfl

/-- **Binomial expansion of iterated backward finite differences**:
`(bwdDiff T)^[N] f x = ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j) * f (x - j * T)`. -/
theorem iteratedBwdDiff_eq_sum (T : ℝ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    (bwdDiff T)^[N] f x =
      ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * (N.choose j : ℂ) * f (x - (j : ℝ) * T) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', bwdDiff_apply, ih x, ih (x - T)]
    let term : ℕ → ℕ → ℂ := fun M j ↦ (-1 : ℂ) ^ j * (M.choose j : ℂ) * f (x - (j : ℝ) * T)
    have h_ext : ∑ j ∈ Finset.range (N + 1), term N j =
        ∑ j ∈ Finset.range (N + 2), term N j := by
      rw [Finset.sum_range_succ (n := N + 1)]
      simp [term]
    have h_lhs1 : ∑ j ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ j * (N.choose j : ℂ) * f (x - (j : ℝ) * T) =
        (∑ j ∈ Finset.range (N + 1), term N (j + 1)) + term N 0 := by
      change (∑ j ∈ Finset.range (N + 1), term N j) = _
      rw [h_ext, Finset.sum_range_succ']
    have h_rhs : ∑ j ∈ Finset.range (N + 1 + 1),
        (-1 : ℂ) ^ j * ((N + 1).choose j : ℂ) * f (x - (j : ℝ) * T) =
        (∑ j ∈ Finset.range (N + 1), term (N + 1) (j + 1)) + term (N + 1) 0 := by
      change (∑ j ∈ Finset.range (N + 2), term (N + 1) j) = _
      rw [Finset.sum_range_succ']
    have h_zero : term N 0 = term (N + 1) 0 := by simp [term]
    rw [h_lhs1, h_rhs, h_zero, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]
    have h_shift : x - T - (j : ℝ) * T = x - ((j + 1 : ℕ) : ℝ) * T := by
      push_cast
      ring
    rw [h_shift, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

/-- **One-step backward-difference mean-value bound**: if `g : ℝ → ℂ` is differentiable on `ℝ`
with `‖deriv g t‖ ≤ B` for all `t : ℝ`, then `‖bwdDiff T g x‖ ≤ |T| * B`. -/
theorem norm_bwdDiff_le_of_norm_deriv_le
    {g : ℝ → ℂ} (hg : Differentiable ℝ g) {B : ℝ}
    (hB : ∀ t : ℝ, ‖deriv g t‖ ≤ B) (T x : ℝ) :
    ‖bwdDiff T g x‖ ≤ |T| * B := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t _ ↦ hg t) (fun t _ ↦ hB t) (Set.mem_univ (x - T)) (Set.mem_univ x)
  simpa [bwdDiff_apply, Real.norm_eq_abs, mul_comm] using h

private theorem contDiff_bwdDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) {g : ℝ → F} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (bwdDiff T g) :=
  hg.sub (hg.comp (contDiff_id.sub contDiff_const))

private theorem deriv_bwdDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) {g : ℝ → F} (hg : Differentiable ℝ g) :
    deriv (bwdDiff T g) = bwdDiff T (deriv g) := by
  ext x
  have h1 : HasDerivAt g (deriv g x) x := (hg x).hasDerivAt
  have h2 : HasDerivAt (fun y ↦ g (y - T)) (deriv g (x - T)) x := by
    simpa [Function.comp_def] using
      (hg (x - T)).hasDerivAt.scomp x ((hasDerivAt_id' x).sub_const T)
  exact (h1.sub h2).deriv

private theorem iteratedDeriv_bwdDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (N : ℕ) {g : ℝ → F} (hg : ContDiff ℝ ⊤ g) :
    iteratedDeriv N (bwdDiff T g) = bwdDiff T (iteratedDeriv N g) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact deriv_bwdDiff T
      (hg.differentiable_iteratedDeriv N (WithTop.coe_lt_top (N : ℕ∞)))

/-- **Iterated backward-difference mean-value bound**: if `f : ℝ → ℂ` is smooth and satisfies
`‖iteratedDeriv N f t‖ ≤ B` for all `t : ℝ`, then `‖(bwdDiff T)^[N] f x‖ ≤ |T| ^ N * B` for all
`T x : ℝ`. -/
theorem norm_iteratedBwdDiff_le_of_norm_iteratedDeriv_le
    {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) {B : ℝ} (N : ℕ)
    (hB : ∀ t : ℝ, ‖iteratedDeriv N f t‖ ≤ B) (T x : ℝ) :
    ‖(bwdDiff T)^[N] f x‖ ≤ |T| ^ N * B := by
  induction N generalizing f B with
  | zero => simpa using hB x
  | succ N ih =>
    rw [Function.iterate_succ_apply]
    have hdiffN : Differentiable ℝ (iteratedDeriv N f) :=
      hf.differentiable_iteratedDeriv N (WithTop.coe_lt_top (N : ℕ∞))
    have hstep : ∀ t : ℝ, ‖iteratedDeriv N (bwdDiff T f) t‖ ≤ |T| * B := fun t ↦ by
      rw [iteratedDeriv_bwdDiff T N hf]
      refine norm_bwdDiff_le_of_norm_deriv_le hdiffN (fun s ↦ ?_) T t
      rw [← iteratedDeriv_succ]
      exact hB s
    have h_ih := ih (contDiff_bwdDiff T hf) hstep
    simpa [pow_succ, mul_assoc] using h_ih

/-- **Band-limited iterated finite-difference shrinkage**: if `f : ℝ → ℂ` is continuous,
`σ`-band-limited (`0 ≤ σ`), and satisfies `‖f x‖ ≤ M` on `ℝ`, then for every `0 ≤ T`, `N : ℕ`,
and `x : ℝ`, `‖(bwdDiff T)^[N] f x‖ ≤ (T * σ * Real.exp 1) ^ N * M`. -/
theorem IsBandLimited.norm_iteratedBwdDiff_le
    {σ T M : ℝ} (hσ : 0 ≤ σ) (hT : 0 ≤ T) {f : ℝ → ℂ} (hf : IsBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (N : ℕ) (x : ℝ) :
    ‖(bwdDiff T)^[N] f x‖ ≤ (T * σ * Real.exp 1) ^ N * M := by
  have h1 := norm_iteratedBwdDiff_le_of_norm_iteratedDeriv_le
    (hf.contDiff_top_of_continuous hcont) N
    (fun t ↦ hf.norm_iteratedDeriv_le hσ hcont hM N t) T x
  rw [abs_of_nonneg hT, ← mul_assoc, ← mul_pow, ← mul_assoc] at h1
  exact h1

/-- **Band-limited binomial sample-difference bound**: under the hypotheses of
`IsBandLimited.norm_iteratedBwdDiff_le`, for every `N : ℕ` and lattice index `k : ℤ`,
`‖∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j) * f ((k - j) * T)‖ ≤ (T * σ * e) ^ N * M`. -/
theorem IsBandLimited.norm_sum_choose_sample_le
    {σ T M : ℝ} (hσ : 0 ≤ σ) (hT : 0 ≤ T) {f : ℝ → ℂ} (hf : IsBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (N : ℕ) (k : ℤ) :
    ‖∑ j ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ j * (N.choose j : ℂ) * f (((k : ℝ) - (j : ℝ)) * T)‖ ≤
      (T * σ * Real.exp 1) ^ N * M := by
  have h1 := hf.norm_iteratedBwdDiff_le hσ hT hcont hM N ((k : ℝ) * T)
  rw [iteratedBwdDiff_eq_sum] at h1
  convert h1 using 3 with j
  rw [sub_mul]

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- **Non-vacuity witness on `Real.sinc`**: the complexified sinc function `t ↦ (Real.sinc t : ℂ)`
is continuous, `1`-band-limited, and bounded by `1` on `ℝ`, so its `N`-th backward difference with
step `T ≥ 0` satisfies `‖(bwdDiff T)^[N] (fun t ↦ (Real.sinc t : ℂ)) x‖ ≤ (T * Real.exp 1) ^ N`. -/
theorem norm_iteratedBwdDiff_sinc_le
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (x : ℝ) :
    ‖(bwdDiff T)^[N] (fun t : ℝ ↦ (Real.sinc t : ℂ)) x‖ ≤ (T * Real.exp 1) ^ N := by
  have hcont : Continuous (fun t : ℝ ↦ (Real.sinc t : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sinc
  have hbd : ∀ t : ℝ, ‖(Real.sinc t : ℂ)‖ ≤ 1 := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sinc_le_one t
  simpa using isBandLimited_sinc.norm_iteratedBwdDiff_le zero_le_one hT hcont hbd N x

end MeasureTheory

namespace Complex

private theorem iteratedDeriv_cexp_I_mul (σ : ℝ) (N : ℕ) :
    iteratedDeriv N (fun z : ℂ ↦ Complex.exp (Complex.I * (σ : ℂ) * z)) =
      fun z : ℂ ↦ (Complex.I * (σ : ℂ)) ^ N * Complex.exp (Complex.I * (σ : ℂ) * z) := by
  induction N with
  | zero =>
    ext z
    simp
  | succ N ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (σ : ℂ) * w) (Complex.I * (σ : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (Complex.I * (σ : ℂ))
    have hd : HasDerivAt
        (fun w : ℂ ↦ (Complex.I * (σ : ℂ)) ^ N * Complex.exp (Complex.I * (σ : ℂ) * w))
        ((Complex.I * (σ : ℂ)) ^ (N + 1) * Complex.exp (Complex.I * (σ : ℂ) * z)) z :=
      (hlin.cexp.const_mul ((Complex.I * (σ : ℂ)) ^ N)).congr_deriv (by rw [pow_succ]; ring)
    exact hd.deriv

/-- **Sharpness witness for exponential-type derivative growth**: for every `0 ≤ σ` and `N : ℕ`,
`F z = exp (I * σ * z)` is entire, satisfies `‖F z‖ ≤ Real.exp (σ * |z.im|)` on `ℂ` and
`‖F x‖ = 1` on `ℝ`, and attains `‖iteratedDeriv N F 0‖ = σ ^ N`. -/
theorem exists_exp_type_deriv_attains_sigma_pow
    {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ z : ℂ, ‖F z‖ ≤ Real.exp (σ * |z.im|)) ∧
      (∀ x : ℝ, ‖F x‖ = 1) ∧
      ‖iteratedDeriv N F 0‖ = σ ^ N := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (σ : ℂ) * z)
  have hF_diff : Differentiable ℂ F :=
    (differentiable_id.const_mul (Complex.I * (σ : ℂ))).cexp
  have hF_bd : ∀ z : ℂ, ‖F z‖ ≤ Real.exp (σ * |z.im|) := fun z ↦ by
    dsimp only [F]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * (σ : ℂ) * z).re = -(σ * z.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    calc -(σ * z.im) ≤ |-(σ * z.im)| := le_abs_self _
      _ = σ * |z.im| := by rw [abs_neg, abs_mul, abs_of_nonneg hσ]
  have hF_real : ∀ x : ℝ, ‖F x‖ = 1 := fun x ↦ by
    dsimp only [F]
    rw [show Complex.I * (σ : ℂ) * (x : ℂ) = ((σ * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (σ * x)
  have hF_deriv : ‖iteratedDeriv N F 0‖ = σ ^ N := by
    dsimp only [F]
    rw [congrFun (iteratedDeriv_cexp_I_mul σ N) 0, mul_zero, Complex.exp_zero, mul_one, norm_pow,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hσ]
  exact ⟨F, hF_diff, hF_bd, hF_real, hF_deriv⟩

end Complex
