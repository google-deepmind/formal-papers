module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Lerch's Uniqueness Theorem for the Laplace Transform

This module proves Lerch's uniqueness theorem for Laplace transforms of continuous functions on the
positive half-line $(0, \infty)$ via exponential-change-of-variables Weierstrass polynomial moments
and continuous quadratic bump test functions.

## Main declarations

- `laplaceBump`: continuous non-negative quadratic bump function supported on $[e^{-b}, e^{-a}]$.
- `integrableOn_exp_neg_mul_of_le`: monotonicity of Laplace-transform integrability on $(0, \infty)$
  for $s \ge s_0$.
- `eq_zero_of_laplace_eq_zero_of_continuousOn_nat`, `eq_zero_of_laplace_eq_zero_of_continuousOn`,
  `eq_of_laplace_eq_of_continuousOn`: Lerch's uniqueness theorem at integer shifts $s_0 + n$ and on
  half-lines $[s_0, \infty)$.

## References

* Shehu Maitama, Weidong Zhao, *New Laplace-type integral transform for solving steady
  heat-transfer problem*, arXiv:1905.06157 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

section LaplaceUniqueness

open Topology MeasureTheory Set

/-- If $t \mapsto e^{-s_0 t} h(t)$ is integrable on $(0, \infty)$, then $t \mapsto e^{-s t} h(t)$
is integrable on $(0, \infty)$ for every $s \ge s_0$. -/
lemma integrableOn_exp_neg_mul_of_le {h : ℝ → ℝ} {s₀ s : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0)) (hs : s₀ ≤ s) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * h t) (Ioi 0) := by
  have h_meas : AEStronglyMeasurable (fun t ↦ Real.exp (-(s * t)) * h t)
      (volume.restrict (Ioi 0)) := by
    have heq : (fun t ↦ Real.exp (-(s * t)) * h t) =
        fun t ↦ Real.exp (-((s - s₀) * t)) * (Real.exp (-(s₀ * t)) * h t) := by
      ext t
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable
  refine hint.norm.mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp ht])) (abs_nonneg (h t))

/-- Expands $e^{-s_0 t} P(e^{-t}) h(t)$ into shifted Laplace modes $e^{-(s_0 + n) t} h(t)$. -/
lemma laplace_shift_polynomial_integrand_eq (P : Polynomial ℝ) (h : ℝ → ℝ) (s₀ t : ℝ) :
    Real.exp (-(s₀ * t)) * P.eval (Real.exp (-t)) * h t =
      ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * (Real.exp (-((s₀ + n) * t)) * h t) := by
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : Real.exp (-(s₀ * t)) * Real.exp (-t) ^ n = Real.exp (-((s₀ + n) * t)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-(s₀ * t)) * (P.coeff n * Real.exp (-t) ^ n) * h t
    _ = P.coeff n * ((Real.exp (-(s₀ * t)) * Real.exp (-t) ^ n) * h t) := by ring
    _ = P.coeff n * (Real.exp (-((s₀ + n) * t)) * h t) := by rw [hexp]

/-- Integrability of $t \mapsto e^{-s_0 t} P(e^{-t}) h(t)$ on $(0, \infty)$ for
$P \in \mathbb{R}[X]$. -/
lemma integrableOn_laplace_shift_polynomial {h : ℝ → ℝ} {s₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0)) (P : Polynomial ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * P.eval (Real.exp (-t)) * h t) (Ioi 0) := by
  simp_rw [laplace_shift_polynomial_integrand_eq]
  refine MeasureTheory.integrable_finsetSum _ fun n _ ↦ ?_
  exact (integrableOn_exp_neg_mul_of_le hint (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul _

/-- Vanishing of $\int_0^\infty e^{-s_0 t} P(e^{-t}) h(t)\,dt$ when all integer shifts vanish. -/
lemma integral_laplace_shift_polynomial_eq_zero {h : ℝ → ℝ} {s₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * h t = 0) (P : Polynomial ℝ) :
    ∫ t in Ioi 0, Real.exp (-(s₀ * t)) * P.eval (Real.exp (-t)) * h t = 0 := by
  simp_rw [laplace_shift_polynomial_integrand_eq]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun n _ ↦ by rw [MeasureTheory.integral_const_mul, hlap n, mul_zero]
  · intro n _
    exact (integrableOn_exp_neg_mul_of_le hint
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul _

/-- Integrability of $t \mapsto e^{-s_0 t} \psi(e^{-t}) h(t)$ on $(0, \infty)$ for continuous
$\psi$. -/
lemma integrableOn_exp_neg_mul_comp_exp_of_continuous {ψ h : ℝ → ℝ} {s₀ : ℝ}
    (hψ : Continuous ψ) (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t) (Ioi 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hψ.continuousOn
  have h_meas : AEStronglyMeasurable (fun t ↦ Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t)
      (volume.restrict (Ioi 0)) := by
    have heq : (fun t ↦ Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t) =
        fun t ↦ ψ (Real.exp (-t)) * (Real.exp (-(s₀ * t)) * h t) := by
      ext t
      ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable
  refine (hint.norm.const_mul (max C 0)).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hexp_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])⟩
  have hψ_le : ‖ψ (Real.exp (-t))‖ ≤ max C 0 := (hC _ hexp_mem).trans (le_max_left C 0)
  calc ‖Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t‖
    _ = ‖ψ (Real.exp (-t))‖ * ‖Real.exp (-(s₀ * t)) * h t‖ := by
      rw [norm_mul, norm_mul, norm_mul]
      ring
    _ ≤ max C 0 * ‖Real.exp (-(s₀ * t)) * h t‖ := mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _)

/-- Vanishing of $\int_0^\infty e^{-s_0 t} \psi(e^{-t}) h(t)\,dt$ for every continuous
$\psi : \mathbb{R} \to \mathbb{R}$. -/
lemma integral_exp_neg_mul_comp_exp_eq_zero_of_continuous {ψ h : ℝ → ℝ} {s₀ : ℝ}
    (hψ : Continuous ψ) (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * h t = 0) :
    ∫ t in Ioi 0, Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M := (∫ t in Ioi 0, ‖Real.exp (-(s₀ * t)) * h t‖) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn
    (ε / M) (div_pos hε hM_pos)
  have hP_zero := integral_laplace_shift_polynomial_eq_zero hint hlap P
  have hint_ψ := integrableOn_exp_neg_mul_comp_exp_of_continuous hψ hint
  have hint_P := integrableOn_laplace_shift_polynomial hint P
  have h_int_eq : (∫ t in Ioi 0, Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t) =
      ∫ t in Ioi 0, (Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t -
        Real.exp (-(s₀ * t)) * P.eval (Real.exp (-t)) * h t) := by
    rw [integral_sub hint_ψ hint_P, hP_zero, sub_zero]
  rw [h_int_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h_le : ∫ t in Ioi 0, ‖Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t -
        Real.exp (-(s₀ * t)) * P.eval (Real.exp (-t)) * h t‖ ≤
      ∫ t in Ioi 0, (ε / M) * ‖Real.exp (-(s₀ * t)) * h t‖ := by
    refine integral_mono_ae (hint_ψ.sub hint_P).norm (hint.norm.const_mul (ε / M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hexp_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])⟩
    have h_diff : Real.exp (-(s₀ * t)) * ψ (Real.exp (-t)) * h t -
        Real.exp (-(s₀ * t)) * P.eval (Real.exp (-t)) * h t =
        (ψ (Real.exp (-t)) - P.eval (Real.exp (-t))) * (Real.exp (-(s₀ * t)) * h t) := by ring
    rw [h_diff, norm_mul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hP _ hexp_mem).le (norm_nonneg _)
  refine h_le.trans ?_
  rw [MeasureTheory.integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  nlinarith [le_of_lt hε]

/-- Continuous non-negative quadratic bump function supported on $[e^{-b}, e^{-a}]$. -/
noncomputable def laplaceBump (a b u : ℝ) : ℝ := max 0 ((u - Real.exp (-b)) * (Real.exp (-a) - u))

/-- Function-level unfolding of `laplaceBump`. -/
lemma laplaceBump_def (a b : ℝ) :
    laplaceBump a b = fun u ↦ max 0 ((u - Real.exp (-b)) * (Real.exp (-a) - u)) :=
  rfl

/-- Evaluates `laplaceBump` at $a$, $b$, and $u$ as
$\max\bigl(0, (u - e^{-b})(e^{-a} - u)\bigr)$. -/
@[simp, grind =]
lemma laplaceBump_apply (a b u : ℝ) :
    laplaceBump a b u = max 0 ((u - Real.exp (-b)) * (Real.exp (-a) - u)) :=
  (rfl)

/-- `laplaceBump a b` is continuous on $\mathbb{R}$. -/
lemma continuous_laplaceBump (a b : ℝ) : Continuous (laplaceBump a b) := by
  rw [funext (laplaceBump_apply a b)]
  fun_prop

/-- `laplaceBump` is pointwise nonnegative. -/
lemma laplaceBump_nonneg (a b u : ℝ) : 0 ≤ laplaceBump a b u := le_max_left 0 _

/-- `laplaceBump a b (exp (-t))` vanishes outside $(a, b)$ when $a \le b$. -/
lemma laplaceBump_exp_eq_zero_of_notMem_Ioo {a b t : ℝ} (hab : a ≤ b) (ht : t ∉ Ioo a b) :
    laplaceBump a b (Real.exp (-t)) = 0 := by
  rw [laplaceBump_apply, max_eq_left_iff]
  rcases le_or_gt t a with hta | hat
  · have h1 : Real.exp (-a) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-b) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · have hbt : b ≤ t := le_of_not_gt fun htb ↦ ht ⟨hat, htb⟩
    have h1 : Real.exp (-t) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-t) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- `laplaceBump a b (exp (-t))` is strictly positive for $t \in (a, b)$. -/
lemma laplaceBump_exp_pos_of_mem_Ioo {a b t : ℝ} (ht : t ∈ Ioo a b) :
    0 < laplaceBump a b (Real.exp (-t)) := by
  rw [laplaceBump_apply]
  refine lt_max_of_lt_right (mul_pos ?_ ?_)
  · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [ht.2]))
  · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [ht.1]))

/-- One-sided sign control: vanishing integer-shifted Laplace moments force $h \le 0$ on
$(0, \infty)$. -/
lemma nonpos_of_laplace_eq_zero_of_continuousOn {h : ℝ → ℝ} {s₀ : ℝ}
    (hcont : ContinuousOn h (Ioi 0))
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * h t = 0) :
    ∀ t ∈ Ioi (0 : ℝ), h t ≤ 0 := by
  intro t₀ ht₀
  by_contra! hpos
  have h_nhds : {t : ℝ | 0 < h t} ∩ Ioi 0 ∈ 𝓝 t₀ :=
    Filter.inter_mem
      ((hcont.continuousAt (Ioi_mem_nhds ht₀)).preimage_mem_nhds (Ioi_mem_nhds hpos))
      (Ioi_mem_nhds ht₀)
  obtain ⟨a, b, ht₀_ab, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h_nhds
  let g := fun t : ℝ ↦ Real.exp (-(s₀ * t)) * laplaceBump a b (Real.exp (-t)) * h t
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_exp_neg_mul_comp_exp_of_continuous (continuous_laplaceBump a b) hint
  have hg_zero : ∫ t in Ioi 0, g t = 0 :=
    integral_exp_neg_mul_comp_exp_eq_zero_of_continuous (continuous_laplaceBump a b) hint hlap
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    by_cases ht : t ∈ Ioo a b
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg a b _)) (hab_sub ht).1.le
    · simp only [Pi.zero_apply, g,
        laplaceBump_exp_eq_zero_of_notMem_Ioo (ht₀_ab.1.trans ht₀_ab.2).le ht,
        mul_zero, zero_mul, le_refl]
  have hg_ae := (setIntegral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_zero
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((continuous_laplaceBump a b).comp (by fun_prop)).continuousOn).mul hcont
  have hg_t₀ : g t₀ = 0 :=
    Measure.eqOn_open_of_ae_eq hg_ae isOpen_Ioi hg_cont continuousOn_const ht₀
  have hg_t₀_pos : 0 < g t₀ :=
    mul_pos (mul_pos (Real.exp_pos _) (laplaceBump_exp_pos_of_mem_Ioo ht₀_ab)) hpos
  linarith

/-- Lerch's theorem at integer shifts: if $h$ is continuous on $(0, \infty)$ with $t \mapsto
e^{-s_0 t} h(t)$ integrable on $(0, \infty)$ and $\int_0^\infty e^{-(s_0 + n) t} h(t) \,
\mathrm{d}t = 0$ for all $n \in \mathbb{N}$, then $h(t) = 0$ for all $t > 0$. -/
theorem eq_zero_of_laplace_eq_zero_of_continuousOn_nat {h : ℝ → ℝ} {s₀ : ℝ}
    (hcont : ContinuousOn h (Ioi 0))
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * h t = 0) :
    ∀ t ∈ Ioi (0 : ℝ), h t = 0 := by
  have h_le := nonpos_of_laplace_eq_zero_of_continuousOn hcont hint hlap
  have hint_neg : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * (-h t)) (Ioi 0) :=
    hint.neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hlap_neg : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * (-h t) = 0 := fun n ↦ by
    simp only [mul_neg, integral_neg, hlap n, neg_zero]
  have h_ge := nonpos_of_laplace_eq_zero_of_continuousOn hcont.neg hint_neg hlap_neg
  intro t ht
  have h_ge_t := h_ge t ht
  simp only [Pi.neg_apply] at h_ge_t
  linarith [h_le t ht]

/-- If $h$ is continuous on $(0, \infty)$ with $t \mapsto e^{-s_0 t} h(t)$ integrable on $(0,
\infty)$ and $\int_0^\infty e^{-s t} h(t) \, \mathrm{d}t = 0$ for all $s \ge s_0$, then $h(t) = 0$
for all $t > 0$. -/
theorem eq_zero_of_laplace_eq_zero_of_continuousOn {h : ℝ → ℝ} {s₀ : ℝ}
    (hcont : ContinuousOn h (Ioi 0))
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0))
    (hlap : ∀ s ≥ s₀, ∫ t in Ioi 0, Real.exp (-(s * t)) * h t = 0) :
    ∀ t ∈ Ioi (0 : ℝ), h t = 0 :=
  eq_zero_of_laplace_eq_zero_of_continuousOn_nat hcont hint fun n ↦
    hlap (s₀ + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Lerch's uniqueness theorem for Laplace transforms on $(0, \infty)$: if $f, g : \mathbb{R} \to
\mathbb{R}$ are continuous on $(0, \infty)$ such that $t \mapsto e^{-s_0 t} f(t)$ and $t \mapsto
e^{-s_0 t} g(t)$ are integrable on $(0, \infty)$ and $\int_0^\infty e^{-s t} f(t) \, \mathrm{d}t =
\int_0^\infty e^{-s t} g(t) \, \mathrm{d}t$ for all $s \ge s_0$, then $f(t) = g(t)$ for all $t >
0$. -/
theorem eq_of_laplace_eq_of_continuousOn {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * f t) (Ioi 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * g t) (Ioi 0))
    (hlap : ∀ s ≥ s₀,
      ∫ t in Ioi 0, Real.exp (-(s * t)) * f t = ∫ t in Ioi 0, Real.exp (-(s * t)) * g t) :
    EqOn f g (Ioi 0) := by
  have h_sub_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * (f t - g t)) (Ioi 0) :=
    (hf_int.sub hg_int).congr_fun (fun _ _ ↦ by simp [mul_sub]) measurableSet_Ioi
  have h_sub_lap : ∀ s ≥ s₀, ∫ t in Ioi 0, Real.exp (-(s * t)) * (f t - g t) = 0 := by
    intro s hs
    simp only [mul_sub]
    rw [integral_sub (integrableOn_exp_neg_mul_of_le hf_int hs)
      (integrableOn_exp_neg_mul_of_le hg_int hs), hlap s hs, sub_self]
  intro t ht
  exact sub_eq_zero.mp
    (eq_zero_of_laplace_eq_zero_of_continuousOn (hf_cont.sub hg_cont) h_sub_int h_sub_lap t ht)

example : 0 < laplaceBump 1 3 (Real.exp (-2)) :=
  laplaceBump_exp_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩

example : laplaceBump 1 3 (Real.exp (-4)) = 0 :=
  laplaceBump_exp_eq_zero_of_notMem_Ioo (by norm_num) (by norm_num)

end LaplaceUniqueness
