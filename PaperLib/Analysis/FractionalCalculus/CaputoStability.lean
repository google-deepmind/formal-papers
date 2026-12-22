module

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous
public import PaperLib.Analysis.ODE.FractionalStability

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Nonlinear Matignon Sectorial Stability for Autonomous Caputo Systems

Develops the $O((1 + \|z\|)^{-2})$ sectorial decay bound for $E_{\alpha, \alpha}(z)$ and the
nonlinear Matignon linearization stability theorem for autonomous Caputo fractional differential
systems of order $0 < q < 1$ on `EuclideanSpace ℝ ι`:

1. **Quadratic sectorial decay of $E_{\alpha, \alpha}$**:
   `Complex.exists_norm_mittagLeffler_self_le_div_one_add_norm_sq` establishes
   $\|E_{\alpha, \alpha}(z)\| \le C / (1 + \|z\|)^2$ on exterior sectors
   $\pi \alpha / 2 < r \le |\arg z|$ with $r < \min(\pi, \pi \alpha)$.
2. **Uniform $L^1$ and tail resolvent bounds**: combining the $O((1 + \|\lambda\| v^q)^{-2})$
   kernel bound with explicit antiderivative evaluation yields a time-uniform $L^1$ estimate on
   $[0, T]$ and asymptotic tail control on $[0, \infty)$ for the Mittag–Leffler convolution
   resolvent and arbitrary characteristic-root factorizations.
3. **Nonlinear Matignon asymptotic stability**:
   `ODE.isCaputoLocallyAsymptoticallyStable_of_isMatignonStable`,
   `ODE.isCaputoLocallyAsymptoticallyStable_of_odeIsMatignonStable`,
   `Matrix.isMatignonStable_of_eigenvalues_neg`, and
   `ODE.isCaputoLocallyAsymptoticallyStable_of_eigenvalues_neg` prove that if $f$ is continuous
   near an equilibrium $x_e$ with $f(x_e) = 0$ and Fréchet derivative $M$ at $x_e$ satisfying
   Matignon's sector condition $\pi q / 2 < |\arg z|$, then $x_e$ is locally asymptotically
   stable for ${}^C D_{0^+}^q y = f(y)$.

## Main declarations

- `Complex.exists_norm_mittagLeffler_self_le_div_one_add_norm_sq`: $O((1 + \|z\|)^{-2})$
  sectorial decay for $E_{\alpha, \alpha}(z)$.
- `ODE.isCaputoLocallyAsymptoticallyStable_of_isMatignonStable`,
  `ODE.isCaputoLocallyAsymptoticallyStable_of_odeIsMatignonStable`: nonlinear Matignon
  linearization theorem for local asymptotic stability of autonomous Caputo equilibria.
- `Matrix.isMatignonStable_of_eigenvalues_neg`,
  `ODE.isCaputoLocallyAsymptoticallyStable_of_eigenvalues_neg`: negative-real-eigenvalue
  sufficient criteria for matrix Matignon stability ($0 < q < 2$) and local asymptotic stability
  ($0 < q < 1$).

## References

* Gheorghe Ivan, *A general method for stability controllability in the theory of
  fractional-order differential systems*, arXiv:2210.12751 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Matrix Real Topology

/-! ### 1. Quadratic Sectorial Decay of $E_{\alpha, \alpha}(z)$ -/

namespace Complex

/-- **Quadratic sectorial decay of $E_{\alpha, \alpha}(z)$**: for $\alpha > 0$ and any angle
$r$ satisfying $\pi \alpha / 2 < r < \min(\pi, \pi \alpha)$, there exists $C > 0$ such that
$\|E_{\alpha, \alpha}(z)\| \le C / (1 + \|z\|)^2$ for all $z \in \mathbb{C}$ with
$r \le |\arg z|$. -/
theorem exists_norm_mittagLeffler_self_le_div_one_add_norm_sq {α : ℝ} (hα : 0 < α)
    {r : ℝ} (hr₁ : π * α / 2 < r) (hr₂ : r < min π (π * α)) :
    ∃ C > 0, ∀ z : ℂ, r ≤ |Complex.arg z| →
      ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ C / (1 + ‖z‖) ^ 2 := by
  have hαc : 0 < (α : ℂ).re := by simpa using hα
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_mittagLeffler_le_div_one_add_norm hα (-α : ℂ) hr₁ hr₂
  have hcont : Continuous fun w : ℂ ↦ mittagLeffler (α : ℂ) (α : ℂ) w :=
    (differentiable_mittagLeffler hαc (α : ℂ)).continuous
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  let C₂ : ℝ := max C₀ 0 + 1
  have hC₂_pos : 0 < C₂ := by positivity
  let C : ℝ := max (4 * (C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖)) (4 * C₂)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun z hz ↦ ?_⟩
  rcases lt_or_ge ‖z‖ 1 with hlt | hge
  · have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le
    have hml0 : ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ C₂ :=
      (hC₀ z hz_mem).trans ((le_max_left C₀ 0).trans (by linarith))
    have hden : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
    calc ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ C₂ := hml0
      _ = 4 * C₂ / 4 := by ring
      _ ≤ 4 * C₂ / (1 + ‖z‖) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ C / (1 + ‖z‖) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · have h1 := mittagLeffler_sub_inv_Gamma hαc 0 z
    rw [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at h1
    have h2 := mittagLeffler_sub_inv_Gamma hαc (-α : ℂ) z
    rw [show (α : ℂ) + (-α : ℂ) = 0 by ring] at h2
    have hsq_id : z ^ 2 * mittagLeffler (α : ℂ) (α : ℂ) z =
        mittagLeffler (α : ℂ) (-α : ℂ) z - (Complex.Gamma (-α : ℂ))⁻¹ := by
      calc z ^ 2 * mittagLeffler (α : ℂ) (α : ℂ) z
          = z * (z * mittagLeffler (α : ℂ) (α : ℂ) z) := by ring
        _ = z * mittagLeffler (α : ℂ) 0 z := by rw [← h1]
        _ = mittagLeffler (α : ℂ) (-α : ℂ) z - (Complex.Gamma (-α : ℂ))⁻¹ := h2.symm
    have hbd_neg : ‖mittagLeffler (α : ℂ) (-α : ℂ) z‖ ≤ C₁ := by
      have hle := hbd₁ z hz
      have h1z : 1 ≤ 1 + ‖z‖ := by linarith
      exact hle.trans (div_le_self hC₁.le h1z)
    have hnorm_sq : ‖z‖ ^ 2 * ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤
        C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖ := by
      rw [← norm_pow, ← norm_mul, hsq_id]
      exact (norm_sub_le _ _).trans (add_le_add hbd_neg le_rfl)
    have hz_pos : 0 < ‖z‖ ^ 2 := by positivity
    have hdiv : ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤
        (C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖) / ‖z‖ ^ 2 :=
      (le_div_iff₀' hz_pos).mpr hnorm_sq
    have hden : (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
    have hstep : (C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖) / ‖z‖ ^ 2 ≤
        4 * (C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖) / (1 + ‖z‖) ^ 2 := by
      rw [div_le_div_iff₀ hz_pos (by positivity)]
      calc (C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖) * (1 + ‖z‖) ^ 2
          ≤ (C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖) * (4 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = 4 * (C₁ + ‖(Complex.Gamma (-α : ℂ))⁻¹‖) * ‖z‖ ^ 2 := by ring
    exact hdiv.trans (hstep.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))

end Complex

/-! ### 2. Local Resolvent Calculus and Uniform $L^1$ / Tail Bounds -/

section LocalResolvent

private noncomputable def mlKernel (μ : ℝ) (lam : ℂ) (v : ℝ) : ℂ :=
  ((v ^ (μ - 1) : ℝ) : ℂ) * Complex.mittagLeffler (μ : ℂ) (μ : ℂ) (lam * ((v ^ μ : ℝ) : ℂ))

private lemma continuous_mlFactor {μ : ℝ} (hμ : 0 < μ) (lam : ℂ) :
    Continuous fun v : ℝ ↦ Complex.mittagLeffler (μ : ℂ) (μ : ℂ) (lam * ((v ^ μ : ℝ) : ℂ)) :=
  (Complex.differentiable_mittagLeffler (α := (μ : ℂ)) (by simpa using hμ) (μ : ℂ)).continuous.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.rpow_const fun _ ↦ Or.inr hμ.le)))

private lemma measurable_mlKernel {μ : ℝ} (hμ : 0 < μ) (lam : ℂ) : Measurable (mlKernel μ lam) :=
  (Complex.measurable_ofReal.comp (measurable_id.pow_const (μ - 1))).mul
    (continuous_mlFactor hμ lam).measurable

private lemma exists_bound_mlKernel {μ : ℝ} (hμ : 0 < μ) (lam : ℂ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ v ∈ Icc (0 : ℝ) L, ‖mlKernel μ lam v‖ ≤ C * v ^ (μ - 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 L) (continuous_mlFactor hμ lam).continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, hL⟩), fun v hv ↦ ?_⟩
  dsimp only [mlKernel]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hv.1 _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC v hv) (Real.rpow_nonneg hv.1 _)

private lemma integrableOn_rpow_Ioo_local {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) (r := α - 1) (by linarith))

private lemma integrableOn_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
      (r := α - 1) (by linarith)).comp_sub_left x).symm)

private lemma integrableOn_beta_Ioo_local {α β a x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hax : a < x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1) * (s - a) ^ (β - 1)) (Ioo a x) := by
  have hbeta := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
    (p := a) (q := x) (α := β - 1) (β := α - 1) (by linarith) (by linarith)
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp (hbeta.congr fun s hs ↦ ?_)
  rw [uIoc_of_le hax.le] at hs
  rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub, mul_comm]

private lemma integral_beta_Ioo_local {α β a x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
    (∫ s in Ioo a x, (x - s) ^ (α - 1) * (s - a) ^ (β - 1)) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (x - a) ^ (α + β - 1) := by
  have h := riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < β - 1) hax
  rw [riemannLiouvilleIntegral_def, show (∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) •
      (t - a) ^ (β - 1)) = (Real.Gamma α)⁻¹ * ∫ t in Ioo a x, (x - t) ^ (α - 1) *
        (t - a) ^ (β - 1) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
    show α + (β - 1) = α + β - 1 by ring] at h
  have h' := congrArg (Real.Gamma α * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα).ne', one_mul] at h'
  rw [h']; ring

private lemma setIntegral_Ioo_swap_smul_local {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]
    {α β C₁ C₂ a x : ℝ} {k₁ k₂ : ℝ → 𝕜} {f : ℝ → F}
    (hα : 0 < α) (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂)
    (hb₁ : ∀ v ∈ Icc (0 : ℝ) (x - a), ‖k₁ v‖ ≤ C₁ * v ^ (α - 1))
    (hb₂ : ∀ v ∈ Icc (0 : ℝ) (x - a), ‖k₂ v‖ ≤ C₂ * v ^ (β - 1))
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hf_dom : IntegrableOn (fun u ↦ (x - u) ^ (α + β - 1) * ‖f u‖) (Ioo a x)) :
    (∫ t in Ioo a x, k₁ (x - t) • ∫ u in Ioo a t, k₂ (t - u) • f u) =
      ∫ u in Ioo a x, (∫ t in Ioo u x, k₁ (x - t) * k₂ (t - u)) • f u := by
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let G : ℝ × ℝ → F := fun p ↦ (k₁ (x - p.1) * k₂ (p.1 - p.2)) • f p.2
  let K : ℝ × ℝ → F := S.indicator G
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Ioo a x)).prod (volume.restrict (Ioo a x))) :=
    (((hk₁.comp (measurable_const.sub measurable_fst)).mul
      (hk₂.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.smul
        hf_meas.comp_snd).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hpt : ∀ u ∈ Ioo a x, ∀ t ∈ Ioo u x,
      ‖G (t, u)‖ ≤ (C₁ * C₂ * ‖f u‖) * ((x - t) ^ (α - 1) * (t - u) ^ (β - 1)) := by
    intro u hu t ht
    have hm1 : x - t ∈ Icc (0 : ℝ) (x - a) := ⟨(sub_pos.mpr ht.2).le, by linarith [hu.1, ht.1]⟩
    have hm2 : t - u ∈ Icc (0 : ℝ) (x - a) := ⟨(sub_pos.mpr ht.1).le, by linarith [hu.1, ht.2]⟩
    rw [norm_smul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hb₁ _ hm1) (hb₂ _ hm2) (norm_nonneg _)
      (mul_nonneg hC₁ (Real.rpow_nonneg hm1.1 _))) (norm_nonneg _)).trans_eq (by ring)
  have hslice : ∀ u ∈ Ioo a x, IntegrableOn (fun t ↦ G (t, u)) (Ioo u x) := fun u hu ↦
    ((integrableOn_beta_Ioo_local hα hβ hu.2).const_mul _).mono'
      (((hk₁.comp (measurable_const.sub measurable_id)).mul
        (hk₂.comp (measurable_id.sub measurable_const))).aestronglyMeasurable.smul
          (aestronglyMeasurable_const (b := f u)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hpt u hu t ht)
  have hind_l : ∀ u ∈ Ioo a x, ∀ H : ℝ × ℝ → ℝ,
      (∫ t in Ioo a x, (S.indicator H) (t, u)) = ∫ t in Ioo u x, H (t, u) := fun u hu H ↦ by
    rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
      ← integral_indicator (s := Ioo u x) measurableSet_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      by_cases h : u < t <;> simp [S, h, ht.2]
  have hK_int : IntegrableOn K (Ioo a x ×ˢ Ioo a x) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff' hK_meas]
    refine ⟨?_, (hf_dom.const_mul (C₁ * C₂ *
        (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)))).mono'
      hK_meas.norm.prod_swap.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
        exact hslice u hu)).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          by_cases h : u < t <;> simp [K, S, h, ht.2])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (∫ t in Ioo a x, ‖K (t, u)‖) = ∫ t in Ioo u x, ‖G (t, u)‖ by
          simpa only [K, norm_indicator_eq_indicator_norm] using hind_l u hu fun p ↦ ‖G p‖]
      exact (setIntegral_mono_on (hslice u hu).norm
        ((integrableOn_beta_Ioo_local hα hβ hu.2).const_mul _)
        measurableSet_Ioo (hpt u hu)).trans_eq (by
          rw [integral_const_mul, integral_beta_Ioo_local hα hβ hu.2]; ring)
  have hlhs : (∫ t in Ioo a x, k₁ (x - t) • ∫ u in Ioo a t, k₂ (t - u) • f u) =
      ∫ t in Ioo a x, ∫ u in Ioo a x, K (t, u) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [← integral_smul, ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
        ← integral_indicator (s := Ioo a t) measurableSet_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        by_cases h : u < t <;> simp [K, S, G, h, hu.1, smul_smul]
  have hrhs : (∫ u in Ioo a x, ∫ t in Ioo a x, K (t, u)) =
      ∫ u in Ioo a x, (∫ t in Ioo u x, k₁ (x - t) * k₂ (t - u)) • f u :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
        ← integral_indicator (s := Ioo u x) measurableSet_Ioo, ← integral_smul_const]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        by_cases h : u < t <;> simp [K, S, G, h, ht.2]
  rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
  exact hrhs

private lemma integral_mlKernel_mul_sub_rpow {μ ν u t : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (lam : ℂ) (hut : u < t) :
    (∫ s in Ioo u t, mlKernel μ lam (t - s) * (((s - u) ^ (ν - 1) / Real.Gamma ν : ℝ) : ℂ)) =
      (((t - u) ^ (μ + ν - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (μ : ℂ) ((μ + ν : ℝ) : ℂ) (lam * (((t - u) ^ μ : ℝ) : ℂ)) := by
  have htu : 0 < t - u := sub_pos.mpr hut
  have hrp : ∀ n : ℕ, (t - u) ^ (μ * (n : ℝ) + μ + ν - 1) =
      (t - u) ^ (μ + ν - 1) * ((t - u) ^ μ) ^ n := fun n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htu.le, ← Real.rpow_add htu]; congr 1; ring
  let term : ℕ → ℝ → ℂ := fun n s ↦
    (lam ^ n / ((Real.Gamma (μ * (n : ℝ) + μ) : ℂ) * (Real.Gamma ν : ℂ))) *
      (((t - s) ^ (μ * (n : ℝ) + μ - 1) * (s - u) ^ (ν - 1) : ℝ) : ℂ)
  have hterm_int : ∀ n : ℕ, IntegrableOn (term n) (Ioo u t) := fun n ↦
    (Complex.ofRealCLM.integrable_comp
      (integrableOn_beta_Ioo_local (by positivity) hν hut)).const_mul _
  have hterm_eval : ∀ n : ℕ, (∫ s in Ioo u t, term n s) = (((t - u) ^ (μ + ν - 1) : ℝ) : ℂ) *
      ((lam * (((t - u) ^ μ : ℝ) : ℂ)) ^ n /
        Complex.Gamma ((μ : ℂ) * n + ((μ + ν : ℝ) : ℂ))) := fun n ↦ by
    have hG1 : (Real.Gamma (μ * ((n : ℝ) + 1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG2 : (Real.Gamma ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hν).ne'
    have hGc : Complex.Gamma ((μ : ℂ) * n + ((μ + ν : ℝ) : ℂ)) =
        (Real.Gamma (μ * (n : ℝ) + μ + ν) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    dsimp only [term]
    rw [integral_const_mul, integral_complex_ofReal,
      integral_beta_Ioo_local (by positivity) hν hut, hrp n, hGc, mul_pow,
      show μ * (n : ℝ) + μ = μ * ((n : ℝ) + 1) by ring]
    push_cast; field_simp [hG1, hG2]
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo u t, ‖term n s‖ := by
    refine ((Real.hasSum_mittagLeffler hμ (μ + ν)
      (‖lam‖ * (t - u) ^ μ)).summable.mul_left ((t - u) ^ (μ + ν - 1))).congr fun n ↦ ?_
    have hG1 : 0 < Real.Gamma (μ * (n : ℝ) + μ) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
    rw [show (∫ s in Ioo u t, ‖term n s‖) = (‖lam‖ ^ n / (Real.Gamma (μ * (n : ℝ) + μ) *
        Real.Gamma ν)) * ∫ s in Ioo u t, (t - s) ^ (μ * (n : ℝ) + μ - 1) * (s - u) ^ (ν - 1) by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [term]
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hG1.le, Real.norm_of_nonneg hG2.le,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (Real.rpow_nonneg (sub_pos.mpr hs.1).le _))],
      integral_beta_Ioo_local (by positivity) hν hut, hrp n,
      show μ * (n : ℝ) + μ + ν = μ * (n : ℝ) + (μ + ν) by ring, mul_pow]
    field_simp [hG1.ne', hG2.ne']
  have htsum := hasSum_integral_of_summable_integral_norm hterm_int hsum_norm
  rw [funext hterm_eval] at htsum
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun s ↦ ∑' n, term n s) fun s hs ↦ by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    dsimp only [mlKernel]
    rw [Complex.mittagLeffler_def, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hrp_s : (t - s) ^ (μ - 1) * ((t - s) ^ μ) ^ n = (t - s) ^ (μ * (n : ℝ) + μ - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hts.le, ← Real.rpow_add hts]; congr 1; ring
    have hGc : Complex.Gamma ((μ : ℂ) * n + (μ : ℂ)) = (Real.Gamma (μ * (n : ℝ) + μ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    dsimp only [term]; rw [hGc, mul_pow, ← Complex.ofReal_pow, ← hrp_s]; push_cast; ring]
  exact htsum.unique ((Complex.hasSum_mittagLeffler (α := (μ : ℂ)) (by simpa using hμ)
    ((μ + ν : ℝ) : ℂ) (lam * (((t - u) ^ μ : ℝ) : ℂ))).mul_left _)

private lemma ofReal_smul_pi_complex {ι : Type*} (c : ℝ) (v : ι → ℂ) : (c : ℂ) • v = c • v :=
  funext fun _ ↦ Complex.real_smul

section FintypeResolvent

variable {ι : Type*} [Fintype ι]

private noncomputable def mlResolvent (μ : ℝ) (lam : ℂ) (f : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  ∫ s in Ioo 0 t, mlKernel μ lam (t - s) • f s

private noncomputable def mlShift (μ : ℝ) (lam : ℂ) (f : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  f t + lam • mlResolvent μ lam f t

private lemma integrableOn_mlKernel_smul {μ t : ℝ} (hμ : 0 < μ) (lam : ℂ) {f : ℝ → ι → ℂ}
    (hf : ContinuousOn f (Icc 0 t)) :
    IntegrableOn (fun s ↦ mlKernel μ lam (t - s) • f s) (Ioo 0 t) := by
  rcases le_or_gt t 0 with hle | hlt
  · rw [Ioo_eq_empty_of_le hle]; exact integrableOn_empty
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_mlKernel hμ lam hlt.le
  refine ((integrableOn_sub_rpow_Ioo_local hμ hlt.le).const_mul (C * M)).mono'
    ((((measurable_mlKernel hμ lam).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).smul
      ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_smul]
  exact (mul_le_mul (hC (t - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hs.1]⟩)
    (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
    (mul_nonneg hC_nn (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))).trans_eq (by ring)

private lemma mlShift_riemannLiouvilleIntegral {μ t : ℝ} (hμ : 0 < μ) (lam : ℂ)
    {f : ℝ → ι → ℂ} (hf : ContinuousOn f (Icc 0 t)) (ht : 0 ≤ t) :
    mlShift μ lam (riemannLiouvilleIntegral μ 0 f) t = mlResolvent μ lam f t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [mlShift, mlResolvent]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_mlKernel hμ lam hlt.le
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hdom : IntegrableOn (fun u ↦ (t - u) ^ (μ + μ - 1) * ‖f u‖) (Ioo 0 t) :=
    ((integrableOn_sub_rpow_Ioo_local (add_pos hμ hμ) hlt.le).mul_const M).mono'
      (((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable.mul
        ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).norm)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
          (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hM u (Ioo_subset_Icc_self hu))
          (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))
  have hswap := setIntegral_Ioo_swap_smul_local (𝕜 := ℂ) (k₁ := mlKernel μ lam)
    (k₂ := fun v ↦ ((v ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) (f := f) hμ hμ hC_nn
    (measurable_mlKernel hμ lam)
    (Complex.measurable_ofReal.comp ((measurable_id.pow_const _).div_const _))
    (fun v hv ↦ hC v (by simpa only [sub_zero] using hv))
    (fun v hv ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg hv.1 _), abs_of_pos hGμ, div_eq_inv_mul])
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) hdom
  have hlhs : mlResolvent μ lam (riemannLiouvilleIntegral μ 0 f) t =
      ∫ u in Ioo 0 t, (∫ s in Ioo u t, mlKernel μ lam (t - s) *
        (((s - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) • f u := by
    refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans hswap
    rw [riemannLiouvilleIntegral_def]
    exact congrArg (mlKernel μ lam (t - s) • ·)
      (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (ofReal_smul_pi_complex _ _).symm)
  have hrhs : lam • (∫ u in Ioo 0 t, (∫ s in Ioo u t, mlKernel μ lam (t - s) *
      (((s - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) • f u) =
      mlResolvent μ lam f t - riemannLiouvilleIntegral μ 0 f t := by
    rw [← integral_smul, show (∫ u in Ioo 0 t, lam • (∫ s in Ioo u t, mlKernel μ lam (t - s) *
        (((s - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) • f u) =
        ∫ u in Ioo 0 t, (mlKernel μ lam (t - u) • f u -
          ((t - u) ^ (μ - 1) / Real.Gamma μ) • f u) from
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        have htu : 0 < t - u := sub_pos.mpr hu.2
        have hrec := Complex.mittagLeffler_sub_inv_Gamma (α := (μ : ℂ)) (by simpa using hμ)
          (μ : ℂ) (lam * (((t - u) ^ μ : ℝ) : ℂ))
        rw [smul_smul, integral_mlKernel_mul_sub_rpow hμ hμ lam hu.2,
          show (t - u) ^ (μ + μ - 1) = (t - u) ^ (μ - 1) * (t - u) ^ μ by
            rw [← Real.rpow_add htu]; congr 1; ring, Complex.ofReal_mul, Complex.ofReal_add,
          show lam * ((((t - u) ^ (μ - 1) : ℝ) : ℂ) * (((t - u) ^ μ : ℝ) : ℂ) *
              Complex.mittagLeffler (μ : ℂ) ((μ : ℂ) + (μ : ℂ))
                (lam * (((t - u) ^ μ : ℝ) : ℂ))) =
            (((t - u) ^ (μ - 1) : ℝ) : ℂ) * (lam * (((t - u) ^ μ : ℝ) : ℂ) *
              Complex.mittagLeffler (μ : ℂ) ((μ : ℂ) + (μ : ℂ))
                (lam * (((t - u) ^ μ : ℝ) : ℂ)))
            by ring, ← hrec, show (((t - u) ^ (μ - 1) : ℝ) : ℂ) *
              (Complex.mittagLeffler (μ : ℂ) (μ : ℂ) (lam * (((t - u) ^ μ : ℝ) : ℂ)) -
                (Complex.Gamma (μ : ℂ))⁻¹) =
              mlKernel μ lam (t - u) - (((t - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ) by
            dsimp only [mlKernel]; rw [Complex.Gamma_ofReal]; push_cast; ring,
          sub_smul, ofReal_smul_pi_complex],
      integral_sub (integrableOn_mlKernel_smul hμ lam hf) (hf.riemannLiouvilleIntegrable hμ),
      mlResolvent, riemannLiouvilleIntegral_def]
  dsimp only [mlShift]; rw [hlhs, hrhs, add_sub_cancel]

private lemma mlShift_add {μ t : ℝ} (hμ : 0 < μ) (lam : ℂ) {f g : ℝ → ι → ℂ}
    (hf : ContinuousOn f (Icc 0 t)) (hg : ContinuousOn g (Icc 0 t)) :
    mlShift μ lam (fun s ↦ f s + g s) t = mlShift μ lam f t + mlShift μ lam g t := by
  have hres : mlResolvent μ lam (fun s ↦ f s + g s) t =
      mlResolvent μ lam f t + mlResolvent μ lam g t := by
    dsimp only [mlResolvent]; simp_rw [smul_add]
    exact integral_add (integrableOn_mlKernel_smul hμ lam hf)
      (integrableOn_mlKernel_smul hμ lam hg)
  dsimp only [mlShift]; rw [hres, smul_add]; abel

private lemma mlShift_smul {μ t : ℝ} (lam c : ℂ) (f : ℝ → ι → ℂ) :
    mlShift μ lam (fun s ↦ c • f s) t = c • mlShift μ lam f t := by
  have hres : mlResolvent μ lam (fun s ↦ c • f s) t = c • mlResolvent μ lam f t := by
    dsimp only [mlResolvent]; rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_comm _ c _
  dsimp only [mlShift]; rw [hres, smul_add, smul_comm lam c]

private lemma mlShift_congr_Icc {μ t : ℝ} (lam : ℂ) {f g : ℝ → ι → ℂ}
    (hfg : EqOn f g (Icc 0 t)) (ht : 0 ≤ t) :
    mlShift μ lam f t = mlShift μ lam g t := by
  dsimp only [mlShift, mlResolvent]
  rw [hfg ⟨ht, le_rfl⟩]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hfg (Ioo_subset_Icc_self hs)]

private lemma mlShift_sub_riemannLiouvilleIntegral {μ t : ℝ} (hμ : 0 < μ) (lam : ℂ)
    {f : ℝ → ι → ℂ} (hf : ContinuousOn f (Icc 0 t)) (ht : 0 ≤ t) :
    mlShift μ lam (fun s ↦ f s - lam • riemannLiouvilleIntegral μ 0 f s) t = f t := by
  have hJ : ContinuousOn (fun s ↦ (-lam) • riemannLiouvilleIntegral μ 0 f s) (Icc 0 t) :=
    (continuousOn_riemannLiouvilleIntegral hμ ht hf).const_smul (-lam)
  rw [show (fun s ↦ f s - lam • riemannLiouvilleIntegral μ 0 f s) =
      fun s ↦ f s + (-lam) • riemannLiouvilleIntegral μ 0 f s by
        ext s; rw [neg_smul, sub_eq_add_neg],
    mlShift_add hμ lam hf hJ, mlShift_smul, mlShift_riemannLiouvilleIntegral hμ lam hf ht]
  dsimp only [mlShift]; rw [neg_smul, add_neg_cancel_right]

private lemma mlShift_const {μ t : ℝ} (hμ : 0 < μ) (lam : ℂ) (v : ι → ℂ) (ht : 0 ≤ t) :
    mlShift μ lam (fun _ ↦ v) t =
      Complex.mittagLefflerOne (μ : ℂ) (lam * ((t ^ μ : ℝ) : ℂ)) • v := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [mlShift, mlResolvent, Real.zero_rpow hμ.ne']
  have heval := integral_mlKernel_mul_sub_rpow hμ zero_lt_one lam hlt
  simp only [sub_zero, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, Complex.ofReal_one,
    mul_one, add_sub_cancel_right] at heval
  have hrec := Complex.mittagLeffler_sub_inv_Gamma (α := (μ : ℂ)) (by simpa using hμ) 1
    (lam * ((t ^ μ : ℝ) : ℂ))
  rw [Complex.Gamma_one, inv_one, ← Complex.mittagLefflerOne_def] at hrec
  dsimp only [mlShift, mlResolvent]
  rw [integral_smul_const, smul_smul, heval, Complex.ofReal_add, Complex.ofReal_one, ← mul_assoc,
    ← hrec]
  nth_rw 1 [← one_smul ℂ v]; rw [← add_smul, add_sub_cancel]

private lemma mlResolvent_one_step {μ t : ℝ} (hμ : 0 < μ) (L : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (lam : ℂ) {w : ℝ → ι → ℂ} (hw : ContinuousOn w (Icc 0 t)) (ht : 0 ≤ t) :
    w t = mlShift μ lam (fun s ↦ w s - L (riemannLiouvilleIntegral μ 0 w s)) t +
      mlResolvent μ lam (fun s ↦ L (w s) - lam • w s) t := by
  let g₁ : ℝ → ι → ℂ := fun s ↦ w s - L (riemannLiouvilleIntegral μ 0 w s)
  let h : ℝ → ι → ℂ := fun τ ↦ L (w τ) - lam • w τ
  let g₂ : ℝ → ι → ℂ := riemannLiouvilleIntegral μ 0 h
  have hh_cont : ContinuousOn h (Icc 0 t) :=
    (L.continuous.comp_continuousOn hw).sub (hw.const_smul lam)
  have hg₁_cont : ContinuousOn g₁ (Icc 0 t) :=
    hw.sub (L.continuous.comp_continuousOn (continuousOn_riemannLiouvilleIntegral hμ ht hw))
  have hg₂_cont : ContinuousOn g₂ (Icc 0 t) := continuousOn_riemannLiouvilleIntegral hμ ht hh_cont
  have hsum_eq : EqOn (fun s ↦ g₁ s + g₂ s)
      (fun s ↦ w s - lam • riemannLiouvilleIntegral μ 0 w s) (Icc 0 t) := fun s hs ↦ by
    have hw_s : ContinuousOn w (Icc 0 s) := hw.mono (Icc_subset_Icc_right hs.2)
    have hL_comm : L (riemannLiouvilleIntegral μ 0 w s) =
        riemannLiouvilleIntegral μ 0 (fun τ ↦ L (w τ)) s :=
      (L.restrictScalars ℝ).comp_riemannLiouvilleIntegral (x := s)
        (hw_s.riemannLiouvilleIntegrable hμ)
    have hlam_comm : lam • riemannLiouvilleIntegral μ 0 w s =
        riemannLiouvilleIntegral μ 0 (fun τ ↦ lam • w τ) s :=
      ((lam • ContinuousLinearMap.id ℂ (ι → ℂ)).restrictScalars ℝ).comp_riemannLiouvilleIntegral
        (x := s) (hw_s.riemannLiouvilleIntegrable hμ)
    have hsub : g₂ s = riemannLiouvilleIntegral μ 0 (fun τ ↦ L (w τ)) s -
        riemannLiouvilleIntegral μ 0 (fun τ ↦ lam • w τ) s :=
      riemannLiouvilleIntegral_sub (x := s)
        ((L.continuous.comp_continuousOn hw_s).riemannLiouvilleIntegrable hμ)
        ((hw_s.const_smul lam).riemannLiouvilleIntegrable hμ)
    dsimp only [g₁]; rw [hsub, ← hL_comm, ← hlam_comm]; abel
  calc w t = mlShift μ lam (fun s ↦ w s - lam • riemannLiouvilleIntegral μ 0 w s) t :=
        (mlShift_sub_riemannLiouvilleIntegral hμ lam hw ht).symm
    _ = mlShift μ lam (fun s ↦ g₁ s + g₂ s) t := (mlShift_congr_Icc lam hsum_eq ht).symm
    _ = mlShift μ lam g₁ t + mlShift μ lam g₂ t := mlShift_add hμ lam hg₁_cont hg₂_cont
    _ = _ := by rw [mlShift_riemannLiouvilleIntegral hμ lam hh_cont ht]

private lemma exists_mlKernel_norm_le_div_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam : ℂ}
    (hlam : π * q / 2 < |lam.arg|) :
    ∃ C > 0, ∀ v : ℝ, 0 < v →
      ‖mlKernel q lam v‖ ≤ C * (v ^ (q - 1) / (1 + ‖lam‖ * v ^ q) ^ 2) := by
  let r : ℝ := (π * q / 2 + min |lam.arg| (π * q)) / 2
  have hmin : π * q / 2 < min |lam.arg| (π * q) :=
    lt_min hlam (by nlinarith [Real.pi_pos])
  have hr₁ : π * q / 2 < r := by dsimp only [r]; linarith
  have hr₂ : r < min π (π * q) := by
    rw [min_eq_right (by nlinarith [Real.pi_pos] : π * q ≤ π)]
    dsimp only [r]; linarith [min_le_right |lam.arg| (π * q)]
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_self_le_div_one_add_norm_sq hq0 hr₁ hr₂
  refine ⟨C, hC, fun v hv ↦ ?_⟩
  have hvq : 0 < v ^ q := Real.rpow_pos_of_pos hv q
  have harg : r ≤ |(lam * ((v ^ q : ℝ) : ℂ)).arg| := by
    rw [Complex.arg_mul_ofReal lam hvq]
    dsimp only [r]; linarith [min_le_left |lam.arg| (π * q)]
  have hnorm : ‖lam * ((v ^ q : ℝ) : ℂ)‖ = ‖lam‖ * v ^ q := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hvq.le]
  have hml := hnorm ▸ hbd _ harg
  dsimp only [mlKernel]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _)]
  calc v ^ (q - 1) * ‖Complex.mittagLeffler (q : ℂ) (q : ℂ) (lam * ((v ^ q : ℝ) : ℂ))‖
      ≤ v ^ (q - 1) * (C / (1 + ‖lam‖ * v ^ q) ^ 2) :=
        mul_le_mul_of_nonneg_left hml (Real.rpow_nonneg hv.le _)
    _ = C * (v ^ (q - 1) / (1 + ‖lam‖ * v ^ q) ^ 2) := by ring

private lemma integrableOn_rpow_div_one_add_sq {q c t : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    IntegrableOn (fun v : ℝ ↦ v ^ (q - 1) / (1 + c * v ^ q) ^ 2) (Ioo 0 t) := by
  refine (integrableOn_rpow_Ioo_local hq ht).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioo
    have h1 : 0 < 1 + c * v ^ q := by positivity [Real.rpow_nonneg hv.1.le q]
    exact (((continuousAt_id.rpow_const (Or.inl hv.1.ne')).div
      (((continuousAt_const.add (continuousAt_const.mul
        (continuousAt_id.rpow_const (Or.inl hv.1.ne')))).pow 2))
      (sq_pos_of_pos h1).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hvq : 0 ≤ v ^ q := Real.rpow_nonneg hv.1.le q
    have h1 : 1 ≤ (1 + c * v ^ q) ^ 2 := by nlinarith [mul_nonneg hc hvq]
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hv.1.le _) (sq_nonneg _))]
    exact div_le_self (Real.rpow_nonneg hv.1.le _) h1

private lemma integral_rpow_div_one_add_sq_le {q c t : ℝ} (hq : 0 < q) (hc : 0 < c)
    (ht : 0 ≤ t) :
    (∫ v in Ioo 0 t, v ^ (q - 1) / (1 + c * v ^ q) ^ 2) ≤ (q * c)⁻¹ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp only [Ioo_self, setIntegral_empty]; positivity
  let k₀ : ℝ → ℝ := fun v ↦ v ^ (q - 1) / (1 + c * v ^ q) ^ 2
  have hk₀_int : IntegrableOn k₀ (Ioo 0 t) := integrableOn_rpow_div_one_add_sq hq hc.le ht
  let F : ℝ → ℝ := fun v ↦ -(q * c * (1 + c * v ^ q))⁻¹
  have hsub : ∀ ε ∈ Ioo 0 t, (∫ v in Ioo ε t, k₀ v) ≤ (q * c)⁻¹ := by
    intro ε hε
    have hk₀_cont : ContinuousOn k₀ (Icc ε t) := fun v hv ↦ by
      have hv0 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have h1 : 0 < 1 + c * v ^ q := by positivity [Real.rpow_pos_of_pos hv0 q]
      exact (((continuousAt_id.rpow_const (Or.inl hv0.ne')).div
        (((continuousAt_const.add (continuousAt_const.mul
          (continuousAt_id.rpow_const (Or.inl hv0.ne')))).pow 2))
        (sq_pos_of_pos h1).ne')).continuousWithinAt
    have hderiv : ∀ v ∈ uIcc ε t, HasDerivAt F (k₀ v) v := fun v hv ↦ by
      rw [uIcc_of_le hε.2.le] at hv
      have hv0 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have h1 : 0 < 1 + c * v ^ q := by positivity [Real.rpow_pos_of_pos hv0 q]
      have hden : q * c * (1 + c * v ^ q) ≠ 0 := by positivity
      have hd_in : HasDerivAt (fun x : ℝ ↦ q * c * (1 + c * x ^ q))
          (q * c * (c * (q * v ^ (q - 1)))) v := by
        simpa using (((Real.hasDerivAt_rpow_const (Or.inl hv0.ne')).const_mul c).const_add
          1).const_mul (q * c)
      refine (hd_in.inv hden).neg.congr_deriv ?_
      dsimp only [k₀]; field_simp [hq.ne', hc.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hk₀_cont.intervalIntegrable_of_Icc hε.2.le)
    rw [intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo] at hftc
    have hFt : F t ≤ 0 := by
      dsimp only [F]
      have hpos : 0 < q * c * (1 + c * t ^ q) := by positivity [Real.rpow_pos_of_pos hlt q]
      linarith [inv_pos.mpr hpos]
    have hFε : -F ε ≤ (q * c)⁻¹ := by
      dsimp only [F]; rw [neg_neg]
      have hge1 : 1 ≤ 1 + c * ε ^ q := by linarith [mul_nonneg hc.le (Real.rpow_nonneg hε.1.le q)]
      calc (q * c * (1 + c * ε ^ q))⁻¹ ≤ (q * c * 1)⁻¹ :=
            inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge1 (mul_pos hq hc).le)
        _ = (q * c)⁻¹ := by rw [mul_one]
    linarith
  have htend : Tendsto (fun ε : ℝ ↦ ∫ v in Ioo 0 t, (Ioo ε t).indicator k₀ v)
      (𝓝[>] 0) (𝓝 (∫ v in Ioo 0 t, k₀ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖k₀ v‖)
      (Eventually.of_forall fun ε ↦ hk₀_int.1.indicator measurableSet_Ioo)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
      hk₀_int.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hv.1] with ε hε
    exact (indicator_of_mem (s := Ioo ε t) ⟨hε.2, hv.2⟩ k₀).symm
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with ε hε
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hε.1.le)]
  exact hsub ε hε

private lemma exists_mlResolvent_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam : ℂ}
    (hlam : π * q / 2 < |lam.arg|) :
    ∃ M_E C_res : ℝ, 0 < M_E ∧ 0 < C_res ∧
      (∀ (t : ℝ) (v : ι → ℂ), 0 ≤ t →
        ‖Complex.mittagLefflerOne (q : ℂ) (lam * ((t ^ q : ℝ) : ℂ)) • v‖ ≤ M_E * ‖v‖) ∧
      (∀ v : ι → ℂ, Tendsto (fun t : ℝ ↦
        ‖Complex.mittagLefflerOne (q : ℂ) (lam * ((t ^ q : ℝ) : ℂ)) • v‖) atTop (𝓝 0)) ∧
      (∀ (t H : ℝ) (h : ℝ → ι → ℂ), 0 ≤ t → 0 ≤ H → ContinuousOn h (Icc 0 t) →
        (∀ s ∈ Icc 0 t, ‖h s‖ ≤ H) → ‖mlResolvent q lam h t‖ ≤ C_res * H) ∧
      (∀ (H₀ B : ℝ) (h : ℝ → ι → ℂ), 0 ≤ H₀ → 0 ≤ B → ContinuousOn h (Ici 0) →
        (∀ t ≥ 0, ‖h t‖ ≤ H₀) → (∀ᶠ t in atTop, ‖h t‖ ≤ B) →
        ∀ ε > 0, ∀ᶠ t in atTop, ‖mlResolvent q lam h t‖ ≤ C_res * B + ε) := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h ↦ by
    simp [h] at hlam; nlinarith [Real.pi_pos]
  let r : ℝ := (π * q / 2 + min |lam.arg| (π * q)) / 2
  have hmin : π * q / 2 < min |lam.arg| (π * q) := lt_min hlam (by nlinarith [Real.pi_pos])
  have hr₁ : π * q / 2 < r := by dsimp only [r]; linarith
  have hr₂ : r < min π (π * q) := by
    rw [min_eq_right (by nlinarith [Real.pi_pos] : π * q ≤ π)]
    dsimp only [r]; linarith [min_le_right |lam.arg| (π * q)]
  obtain ⟨CE, hCE, hbdE⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hq0 1 hr₁ hr₂
  obtain ⟨CK, hCK, hbdK⟩ := exists_mlKernel_norm_le_div_sq hq0 hq1 hlam
  let M_E : ℝ := max CE 1
  let C_res : ℝ := CK / (q * ‖lam‖)
  refine ⟨M_E, C_res, lt_of_lt_of_le zero_lt_one (le_max_right _ _), by positivity,
    ?_, ?_, ?_, ?_⟩
  · intro t v ht
    rw [norm_smul, Complex.mittagLefflerOne_def]
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp only [Real.zero_rpow hq0.ne', Complex.ofReal_zero, mul_zero,
        Complex.mittagLeffler_zero, Complex.Gamma_one, inv_one, norm_one]
      exact mul_le_mul_of_nonneg_right (le_max_right CE 1) (norm_nonneg v)
    · have htq : 0 < t ^ q := Real.rpow_pos_of_pos hpos q
      have harg : r ≤ |(lam * ((t ^ q : ℝ) : ℂ)).arg| := by
        rw [Complex.arg_mul_ofReal lam htq]
        dsimp only [r]; linarith [min_le_left |lam.arg| (π * q)]
      have hle : ‖Complex.mittagLeffler (q : ℂ) 1 (lam * ((t ^ q : ℝ) : ℂ))‖ ≤ CE := by
        have h1 : 1 ≤ 1 + ‖lam * ((t ^ q : ℝ) : ℂ)‖ := by
          linarith [norm_nonneg (lam * ((t ^ q : ℝ) : ℂ))]
        exact (hbdE _ harg).trans (div_le_self hCE.le h1)
      exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left CE 1)) (norm_nonneg v)
  · intro v
    have htop : Tendsto (fun t : ℝ ↦ 1 + ‖lam‖ * t ^ q) atTop atTop :=
      tendsto_const_nhds.add_atTop ((tendsto_rpow_atTop hq0).const_mul_atTop hlam_pos)
    have hlim : Tendsto (fun t : ℝ ↦ CE * ‖v‖ / (1 + ‖lam‖ * t ^ q)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := CE * ‖v‖)).mul htop.inv_tendsto_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
    have harg : r ≤ |(lam * ((t ^ q : ℝ) : ℂ)).arg| := by
      rw [Complex.arg_mul_ofReal lam htq]
      dsimp only [r]; linarith [min_le_left |lam.arg| (π * q)]
    have hnorm : ‖lam * ((t ^ q : ℝ) : ℂ)‖ = ‖lam‖ * t ^ q := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htq.le]
    rw [norm_smul, Complex.mittagLefflerOne_def]
    exact (mul_le_mul_of_nonneg_right (hnorm ▸ hbdE _ harg) (norm_nonneg v)).trans_eq (by ring)
  · intro t H h ht hH hh_cont hh_bd
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp only [mlResolvent, Ioo_self, setIntegral_empty, norm_zero]
      positivity
    let k₀ : ℝ → ℝ := fun v ↦ v ^ (q - 1) / (1 + ‖lam‖ * v ^ q) ^ 2
    have hk₀_int : IntegrableOn (fun s ↦ k₀ (t - s)) (Ioo 0 t) := by
      have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
        (integrableOn_rpow_div_one_add_sq hq0 hlam_pos.le ht)
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp ?_
      simpa [sub_self] using (h0.comp_sub_left t).symm
    have hswap_int : (∫ s in Ioo 0 t, k₀ (t - s)) = ∫ v in Ioo 0 t, k₀ v := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_comp_sub_left k₀ t, sub_self, sub_zero]
    have hle_int : ‖mlResolvent q lam h t‖ ≤ ∫ s in Ioo 0 t, (CK * H) * k₀ (t - s) := by
      refine norm_integral_le_of_norm_le (hk₀_int.const_mul (CK * H)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul]
      exact (mul_le_mul (hbdK (t - s) (sub_pos.mpr hs.2))
        (hh_bd s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
        (mul_nonneg hCK.le (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (sq_nonneg _)))).trans_eq (by ring)
    rw [integral_const_mul, hswap_int] at hle_int
    calc ‖mlResolvent q lam h t‖
        ≤ (CK * H) * ∫ v in Ioo 0 t, k₀ v := hle_int
      _ ≤ (CK * H) * (q * ‖lam‖)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (integral_rpow_div_one_add_sq_le hq0 hlam_pos ht) (by positivity)
      _ = C_res * H := by dsimp only [C_res]; ring
  · intro H₀ B h hH₀ hB hh_cont hh₀ hB_ev ε hε
    obtain ⟨T', hT'⟩ := eventually_atTop.mp hB_ev
    let T₀ : ℝ := max 0 T'
    have hT₀_nn : 0 ≤ T₀ := le_max_left _ _
    have hT₀_bd : ∀ s ≥ T₀, ‖h s‖ ≤ B := fun s hs ↦ hT' s ((le_max_right 0 T').trans hs)
    have hlim_head : Tendsto (fun t : ℝ ↦
        T₀ * (CK * H₀ / (‖lam‖ ^ 2 * (t - T₀) ^ (q + 1)))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ t - T₀) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hpow : Tendsto (fun t : ℝ ↦ (t - T₀) ^ (q + 1)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < q + 1)).comp hsub
      have hden : Tendsto (fun t : ℝ ↦ ‖lam‖ ^ 2 * (t - T₀) ^ (q + 1)) atTop atTop :=
        hpow.const_mul_atTop (sq_pos_of_pos hlam_pos)
      simpa [div_eq_mul_inv, mul_assoc] using
        (tendsto_const_nhds (x := T₀ * (CK * H₀))).mul hden.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop T₀, hlim_head (Iic_mem_nhds hε)] with t ht htail_eps
    have h0t : 0 ≤ t := hT₀_nn.trans ht.le
    let F : ℝ → ι → ℂ := fun s ↦ mlKernel q lam (t - s) • h s
    have hint_full : IntegrableOn F (Ioo 0 t) :=
      integrableOn_mlKernel_smul hq0 lam (hh_cont.mono Icc_subset_Ici_self)
    have hii_full : IntervalIntegrable F volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h0t).mpr hint_full
    have hii_1 : IntervalIntegrable F volume 0 T₀ :=
      hii_full.mono_set (by
        rw [uIcc_of_le hT₀_nn, uIcc_of_le h0t]; exact Icc_subset_Icc_right ht.le)
    have hii_2 : IntervalIntegrable F volume T₀ t :=
      hii_full.mono_set (by
        rw [uIcc_of_le ht.le, uIcc_of_le h0t]; exact Icc_subset_Icc_left hT₀_nn)
    have hsplit : mlResolvent q lam h t =
        (∫ s in Ioo 0 T₀, F s) + ∫ s in Ioo T₀ t, F s := by
      have hadd := (intervalIntegral.integral_add_adjacent_intervals hii_1 hii_2).symm
      rw [intervalIntegral.integral_of_le h0t, intervalIntegral.integral_of_le hT₀_nn,
        intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hadd
      exact hadd
    let M_head : ℝ := CK * H₀ / (‖lam‖ ^ 2 * (t - T₀) ^ (q + 1))
    have hhead_bd : ‖∫ s in Ioo 0 T₀, F s‖ ≤ T₀ * M_head := by
      have hint_const : IntegrableOn (fun _ : ℝ ↦ M_head) (Ioo 0 T₀) :=
        integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      refine (norm_integral_le_of_norm_le hint_const ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr (hs.2.trans ht)
        have hts_ge : t - T₀ ≤ t - s := by linarith [hs.2]
        have htsq_pos : 0 < (t - s) ^ q := Real.rpow_pos_of_pos hts q
        have hden_le : ‖lam‖ ^ 2 * ((t - s) ^ q) ^ 2 ≤ (1 + ‖lam‖ * (t - s) ^ q) ^ 2 := by
          have h1 : ‖lam‖ * (t - s) ^ q ≤ 1 + ‖lam‖ * (t - s) ^ q := by linarith
          nlinarith [mul_nonneg hlam_pos.le htsq_pos.le]
        have hrpow_id : (t - s) ^ (q - 1) / (‖lam‖ ^ 2 * ((t - s) ^ q) ^ 2) =
            (‖lam‖ ^ 2 * (t - s) ^ (q + 1))⁻¹ := by
          have hpow : (t - s) ^ (q - 1) * (t - s) ^ (q + 1) = ((t - s) ^ q) ^ 2 := by
            rw [← Real.rpow_add hts, sq, ← Real.rpow_add hts]; congr 1; ring
          have hne1 : (t - s) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hts _).ne'
          have hne2 : (t - s) ^ (q + 1) ≠ 0 := (Real.rpow_pos_of_pos hts _).ne'
          calc (t - s) ^ (q - 1) / (‖lam‖ ^ 2 * ((t - s) ^ q) ^ 2)
              = (t - s) ^ (q - 1) / (‖lam‖ ^ 2 * ((t - s) ^ (q - 1) * (t - s) ^ (q + 1))) := by
                rw [hpow]
            _ = (‖lam‖ ^ 2 * (t - s) ^ (q + 1))⁻¹ := by
                field_simp [hne1, hne2, hlam_pos.ne']
        have hker : ‖mlKernel q lam (t - s)‖ ≤ CK / (‖lam‖ ^ 2 * (t - T₀) ^ (q + 1)) := by
          calc ‖mlKernel q lam (t - s)‖
              ≤ CK * ((t - s) ^ (q - 1) / (1 + ‖lam‖ * (t - s) ^ q) ^ 2) :=
                hbdK (t - s) hts
            _ ≤ CK * ((t - s) ^ (q - 1) / (‖lam‖ ^ 2 * ((t - s) ^ q) ^ 2)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
                  (Real.rpow_nonneg hts.le _) (by positivity) hden_le) hCK.le
            _ = CK / (‖lam‖ ^ 2 * (t - s) ^ (q + 1)) := by
                rw [hrpow_id, div_eq_mul_inv]
            _ ≤ CK / (‖lam‖ ^ 2 * (t - T₀) ^ (q + 1)) := by gcongr
        rw [norm_smul]
        exact (mul_le_mul hker (hh₀ s hs.1.le) (norm_nonneg _)
          (by positivity)).trans_eq (by dsimp only [M_head]; ring)
      · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT₀_nn, sub_zero]
    let k₀ : ℝ → ℝ := fun v ↦ v ^ (q - 1) / (1 + ‖lam‖ * v ^ q) ^ 2
    have hk₀_int : IntegrableOn (fun s ↦ k₀ (t - s)) (Ioo 0 t) := by
      have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le h0t).mpr
        (integrableOn_rpow_div_one_add_sq hq0 hlam_pos.le h0t)
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le h0t).mp ?_
      simpa [sub_self] using (h0.comp_sub_left t).symm
    have hswap_int : (∫ s in Ioo 0 t, k₀ (t - s)) = ∫ v in Ioo 0 t, k₀ v := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h0t, ← intervalIntegral.integral_of_le h0t,
        intervalIntegral.integral_comp_sub_left k₀ t, sub_self, sub_zero]
    have htail_bd : ‖∫ s in Ioo T₀ t, F s‖ ≤ C_res * B := by
      have hsub_int : IntegrableOn (fun s ↦ (CK * B) * k₀ (t - s)) (Ioo T₀ t) :=
        (hk₀_int.mono_set (Ioo_subset_Ioo_left hT₀_nn)).const_mul (CK * B)
      have h1 : ‖∫ s in Ioo T₀ t, F s‖ ≤ ∫ s in Ioo T₀ t, (CK * B) * k₀ (t - s) := by
        refine norm_integral_le_of_norm_le hsub_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_smul]
        exact (mul_le_mul (hbdK (t - s) (sub_pos.mpr hs.2))
          (hT₀_bd s hs.1.le) (norm_nonneg _)
          (mul_nonneg hCK.le (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            (sq_nonneg _)))).trans_eq (by ring)
      have h2 : (∫ s in Ioo T₀ t, (CK * B) * k₀ (t - s)) ≤
          ∫ s in Ioo 0 t, (CK * B) * k₀ (t - s) := by
        refine setIntegral_mono_set (hk₀_int.const_mul _) ?_
          (Eventually.of_forall (Ioo_subset_Ioo_left hT₀_nn))
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun s hs ↦ by
          dsimp only [k₀]
          exact mul_nonneg (mul_nonneg hCK.le hB)
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (sq_nonneg _))
      refine h1.trans (h2.trans ?_)
      rw [integral_const_mul, hswap_int]
      calc (CK * B) * ∫ v in Ioo 0 t, k₀ v
          ≤ (CK * B) * (q * ‖lam‖)⁻¹ :=
            mul_le_mul_of_nonneg_left (integral_rpow_div_one_add_sq_le hq0 hlam_pos h0t)
              (mul_nonneg hCK.le hB)
        _ = C_res * B := by dsimp only [C_res]; ring
    calc ‖mlResolvent q lam h t‖
        ≤ ‖∫ s in Ioo 0 T₀, F s‖ + ‖∫ s in Ioo T₀ t, F s‖ := hsplit ▸ norm_add_le _ _
      _ ≤ T₀ * M_head + C_res * B := add_le_add hhead_bd htail_bd
      _ ≤ C_res * B + ε := by
          have hmem : M_head * T₀ ≤ ε := by simpa [M_head, mul_comm] using htail_eps
          linarith

private lemma exists_resolvent_bounds_of_list {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) :
    ∀ (l : List ℂ), (∀ r ∈ l, π * q / 2 < |r.arg|) →
      ∃ K > 0,
        (∀ (T : ℝ), 0 ≤ T → ∀ (w h : ℝ → ι → ℂ) (v : ι → ℂ) (H : ℝ),
          0 ≤ H → ContinuousOn w (Icc 0 T) → ContinuousOn h (Icc 0 T) →
          (∀ t ∈ Icc 0 T, w t - L (riemannLiouvilleIntegral q 0 w t) =
            v + riemannLiouvilleIntegral q 0 h t) →
          (∀ t ∈ Icc 0 T,
            (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod (w t) = 0) →
          (∀ s ∈ Icc 0 T, ‖h s‖ ≤ H) →
          ∀ t ∈ Icc 0 T, ‖w t‖ ≤ K * (‖v‖ + H)) ∧
        (∀ (w h : ℝ → ι → ℂ) (v : ι → ℂ) (H₀ B : ℝ),
          0 ≤ H₀ → 0 ≤ B → ContinuousOn w (Ici 0) → ContinuousOn h (Ici 0) →
          (∀ t ≥ 0, ‖h t‖ ≤ H₀) →
          (∀ t ≥ 0, w t - L (riemannLiouvilleIntegral q 0 w t) =
            v + riemannLiouvilleIntegral q 0 h t) →
          (∀ t ≥ 0,
            (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod (w t) = 0) →
          (∀ᶠ t in atTop, ‖h t‖ ≤ B) →
          ∀ ε > 0, ∀ᶠ t in atTop, ‖w t‖ ≤ K * B + ε)
  | [], _ => by
      refine ⟨1, zero_lt_one, ?_, ?_⟩
      · intro T _ w _ v H hH _ _ _ hprod _ t ht
        have hp := hprod t ht; simp only [List.map_nil, List.prod_nil, one_apply_eq_self] at hp
        rw [hp, norm_zero, one_mul]; exact add_nonneg (norm_nonneg v) hH
      · intro w _ _ _ B _ hB _ _ _ _ hprod _ ε hε
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hp := hprod t ht; simp only [List.map_nil, List.prod_nil, one_apply_eq_self] at hp
        rw [hp, norm_zero, one_mul]; linarith
  | lam :: l, hl => by
      obtain ⟨K_l, hK_l_pos, ih_icc, ih_tail⟩ := exists_resolvent_bounds_of_list hq0 hq1 L l
        fun r hr ↦ hl r (List.mem_cons_of_mem lam hr)
      obtain ⟨M_E, C_res, hM_E, hC_res, hE_bd, hE_lim, hR_icc, hR_tail⟩ :=
        exists_mlResolvent_bounds (ι := ι) hq0 hq1 (hl lam List.mem_cons_self)
      let T_op : (ι → ℂ) →L[ℂ] (ι → ℂ) := L - lam • ContinuousLinearMap.id ℂ (ι → ℂ)
      have hcomm_single : ∀ r : ℂ, Commute T_op (L - r • ContinuousLinearMap.id ℂ (ι → ℂ)) :=
        fun r ↦ ContinuousLinearMap.ext fun x ↦ by
          change T_op ((L - r • ContinuousLinearMap.id ℂ (ι → ℂ)) x) =
            (L - r • ContinuousLinearMap.id ℂ (ι → ℂ)) (T_op x)
          simp only [T_op, sub_apply, smul_apply,
            ContinuousLinearMap.id_apply, map_sub, map_smul, smul_sub]
          rw [smul_comm lam r]; abel
      have hcomm_prod : Commute T_op
          (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod :=
        Commute.list_prod_right _ _ fun A hA ↦ by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hA; exact hcomm_single r
      have hTL_comm : ∀ u : ι → ℂ, L (T_op u) = T_op (L u) := fun u ↦ by
        have hc := hcomm_single 0; simp only [zero_smul, sub_zero] at hc
        exact DFunLike.congr_fun hc.symm u
      let K : ℝ := M_E + C_res + C_res * K_l * ‖T_op‖
      refine ⟨K, by positivity, ?_, ?_⟩
      · intro T hT w h v H hH hw_cont hh_cont hw_vol hprod hh_bd t ht
        let w₁ : ℝ → ι → ℂ := fun s ↦ T_op (w s)
        let h₁ : ℝ → ι → ℂ := fun s ↦ T_op (h s)
        let v₁ : ι → ℂ := T_op v
        have hw₁_cont : ContinuousOn w₁ (Icc 0 T) := T_op.continuous.comp_continuousOn hw_cont
        have hh₁_cont : ContinuousOn h₁ (Icc 0 T) := T_op.continuous.comp_continuousOn hh_cont
        have hw₁_vol : ∀ s ∈ Icc 0 T,
            w₁ s - L (riemannLiouvilleIntegral q 0 w₁ s) =
              v₁ + riemannLiouvilleIntegral q 0 h₁ s := fun s hs ↦ by
          have hTw : T_op (riemannLiouvilleIntegral q 0 w s) = riemannLiouvilleIntegral q 0 w₁ s :=
            (T_op.restrictScalars ℝ).comp_riemannLiouvilleIntegral
              ((hw_cont.mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hq0)
          have hTh : T_op (riemannLiouvilleIntegral q 0 h s) = riemannLiouvilleIntegral q 0 h₁ s :=
            (T_op.restrictScalars ℝ).comp_riemannLiouvilleIntegral
              ((hh_cont.mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hq0)
          dsimp only [w₁, v₁]
          rw [← hTw, hTL_comm, ← map_sub, hw_vol s hs, map_add, hTh]
        have hw₁_prod : ∀ s ∈ Icc 0 T,
            (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod (w₁ s) = 0 :=
          fun s hs ↦ by
            simpa [List.map_cons, List.prod_cons, T_op, w₁] using
              (DFunLike.congr_fun hcomm_prod.symm (w s)).trans (hprod s hs)
        have hh₁_bd : ∀ s ∈ Icc 0 T, ‖h₁ s‖ ≤ ‖T_op‖ * H := fun s hs ↦
          (T_op.le_opNorm (h s)).trans (mul_le_mul_of_nonneg_left (hh_bd s hs) (norm_nonneg _))
        have hw₁_bd : ∀ s ∈ Icc 0 T, ‖w₁ s‖ ≤ K_l * (‖T_op‖ * (‖v‖ + H)) := fun s hs ↦
          (ih_icc T hT w₁ h₁ v₁ (‖T_op‖ * H) (mul_nonneg (norm_nonneg _) hH)
            hw₁_cont hh₁_cont hw₁_vol hw₁_prod hh₁_bd s hs).trans
            (mul_le_mul_of_nonneg_left
              ((add_le_add (T_op.le_opNorm v) le_rfl).trans_eq (mul_add ‖T_op‖ ‖v‖ H).symm)
              hK_l_pos.le)
        have hone := mlResolvent_one_step hq0 L lam (hw_cont.mono (Icc_subset_Icc_right ht.2)) ht.1
        have hh_t : ContinuousOn h (Icc 0 t) := hh_cont.mono (Icc_subset_Icc_right ht.2)
        have hI_cont : ContinuousOn (fun s ↦ v + riemannLiouvilleIntegral q 0 h s) (Icc 0 t) :=
          continuousOn_const.add (continuousOn_riemannLiouvilleIntegral hq0 ht.1 hh_t)
        have hm_eq : mlShift q lam (fun s ↦ w s - L (riemannLiouvilleIntegral q 0 w s)) t =
            Complex.mittagLefflerOne (q : ℂ) (lam * ((t ^ q : ℝ) : ℂ)) • v +
              mlResolvent q lam h t := by
          rw [mlShift_congr_Icc lam (fun s hs ↦ hw_vol s ⟨hs.1, hs.2.trans ht.2⟩) ht.1,
            mlShift_add hq0 lam continuousOn_const
              (continuousOn_riemannLiouvilleIntegral hq0 ht.1 hh_t),
            mlShift_const hq0 lam v ht.1, mlShift_riemannLiouvilleIntegral hq0 lam hh_t ht.1]
        rw [hm_eq] at hone
        have hres_h : ‖mlResolvent q lam h t‖ ≤ C_res * H :=
          hR_icc t H h ht.1 hH hh_t (fun s hs ↦ hh_bd s ⟨hs.1, hs.2.trans ht.2⟩)
        have hres_w₁ : ‖mlResolvent q lam w₁ t‖ ≤ C_res * (K_l * (‖T_op‖ * (‖v‖ + H))) :=
          hR_icc t (K_l * (‖T_op‖ * (‖v‖ + H))) w₁ ht.1 (by positivity)
            (hw₁_cont.mono (Icc_subset_Icc_right ht.2))
            (fun s hs ↦ hw₁_bd s ⟨hs.1, hs.2.trans ht.2⟩)
        have hw₁_eq : (fun s ↦ L (w s) - lam • w s) = w₁ := funext fun s ↦ by
          simp only [w₁, T_op, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
        calc ‖w t‖
            ≤ ‖Complex.mittagLefflerOne (q : ℂ) (lam * ((t ^ q : ℝ) : ℂ)) • v‖ +
                ‖mlResolvent q lam h t‖ + ‖mlResolvent q lam w₁ t‖ := by
              rw [hone, hw₁_eq]
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ M_E * ‖v‖ + C_res * H + C_res * (K_l * (‖T_op‖ * (‖v‖ + H))) :=
              add_le_add (add_le_add (hE_bd t v ht.1) hres_h) hres_w₁
          _ ≤ M_E * (‖v‖ + H) + C_res * (‖v‖ + H) + C_res * K_l * ‖T_op‖ * (‖v‖ + H) := by
              have hv0 : 0 ≤ M_E * H := mul_nonneg hM_E.le hH
              have hC0 : 0 ≤ C_res * ‖v‖ := mul_nonneg hC_res.le (norm_nonneg _)
              linarith
          _ = K * (‖v‖ + H) := by dsimp only [K]; ring
      · intro w h v H₀ B hH₀ hB hw_cont hh_cont hh₀ hw_vol hprod hB_ev ε hε
        let w₁ : ℝ → ι → ℂ := fun s ↦ T_op (w s)
        let h₁ : ℝ → ι → ℂ := fun s ↦ T_op (h s)
        let v₁ : ι → ℂ := T_op v
        have hw₁_cont : ContinuousOn w₁ (Ici 0) := T_op.continuous.comp_continuousOn hw_cont
        have hh₁_cont : ContinuousOn h₁ (Ici 0) := T_op.continuous.comp_continuousOn hh_cont
        have hw₁_vol : ∀ s ≥ 0,
            w₁ s - L (riemannLiouvilleIntegral q 0 w₁ s) =
              v₁ + riemannLiouvilleIntegral q 0 h₁ s := fun s hs ↦ by
          have hTw : T_op (riemannLiouvilleIntegral q 0 w s) = riemannLiouvilleIntegral q 0 w₁ s :=
            (T_op.restrictScalars ℝ).comp_riemannLiouvilleIntegral
              ((hw_cont.mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hq0)
          have hTh : T_op (riemannLiouvilleIntegral q 0 h s) = riemannLiouvilleIntegral q 0 h₁ s :=
            (T_op.restrictScalars ℝ).comp_riemannLiouvilleIntegral
              ((hh_cont.mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hq0)
          dsimp only [w₁, v₁]
          rw [← hTw, hTL_comm, ← map_sub, hw_vol s hs, map_add, hTh]
        have hw₁_prod : ∀ s ≥ 0,
            (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod (w₁ s) = 0 :=
          fun s hs ↦ by
            simpa [List.map_cons, List.prod_cons, T_op, w₁] using
              (DFunLike.congr_fun hcomm_prod.symm (w s)).trans (hprod s hs)
        have hh₁_bd : ∀ s ≥ 0, ‖h₁ s‖ ≤ ‖T_op‖ * H₀ := fun s hs ↦
          (T_op.le_opNorm (h s)).trans (mul_le_mul_of_nonneg_left (hh₀ s hs) (norm_nonneg _))
        have hw₁_glob : ∀ s ≥ 0, ‖w₁ s‖ ≤ K_l * (‖v₁‖ + ‖T_op‖ * H₀) := fun s hs ↦
          ih_icc s hs w₁ h₁ v₁ (‖T_op‖ * H₀) (mul_nonneg (norm_nonneg _) hH₀)
            (hw₁_cont.mono Icc_subset_Ici_self) (hh₁_cont.mono Icc_subset_Ici_self)
            (fun τ hτ ↦ hw₁_vol τ hτ.1) (fun τ hτ ↦ hw₁_prod τ hτ.1)
            (fun τ hτ ↦ hh₁_bd τ hτ.1) s ⟨hs, le_rfl⟩
        have hh₁_ev : ∀ᶠ s in atTop, ‖h₁ s‖ ≤ ‖T_op‖ * B := by
          filter_upwards [hB_ev] with s hs
          exact (T_op.le_opNorm (h s)).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
        have hw₁_ev := ih_tail w₁ h₁ v₁ (‖T_op‖ * H₀) (‖T_op‖ * B)
          (mul_nonneg (norm_nonneg _) hH₀) (mul_nonneg (norm_nonneg _) hB)
          hw₁_cont hh₁_cont hh₁_bd hw₁_vol hw₁_prod hh₁_ev
          (ε / (4 * C_res)) (div_pos hε (by positivity))
        have hR_w₁_ev := hR_tail (K_l * (‖v₁‖ + ‖T_op‖ * H₀))
          (K_l * (‖T_op‖ * B) + ε / (4 * C_res)) w₁ (by positivity) (by positivity)
          hw₁_cont hw₁_glob hw₁_ev (ε / 4) (by linarith)
        have hR_h_ev := hR_tail H₀ B h hH₀ hB hh_cont hh₀ hB_ev (ε / 4) (by linarith)
        have hE_ev := (hE_lim v) (Iic_mem_nhds (by linarith : 0 < ε / 4))
        filter_upwards [eventually_ge_atTop (0 : ℝ), hE_ev, hR_h_ev, hR_w₁_ev] with
          t ht hE_t hRh_t hRw₁_t
        have hone := mlResolvent_one_step hq0 L lam (hw_cont.mono Icc_subset_Ici_self) ht
        have hh_t : ContinuousOn h (Icc 0 t) := hh_cont.mono Icc_subset_Ici_self
        have hm_eq : mlShift q lam (fun s ↦ w s - L (riemannLiouvilleIntegral q 0 w s)) t =
            Complex.mittagLefflerOne (q : ℂ) (lam * ((t ^ q : ℝ) : ℂ)) • v +
              mlResolvent q lam h t := by
          rw [mlShift_congr_Icc lam (fun s hs ↦ hw_vol s hs.1) ht,
            mlShift_add hq0 lam continuousOn_const
              (continuousOn_riemannLiouvilleIntegral hq0 ht hh_t),
            mlShift_const hq0 lam v ht, mlShift_riemannLiouvilleIntegral hq0 lam hh_t ht]
        rw [hm_eq] at hone
        have hC_mul : C_res * (K_l * (‖T_op‖ * B) + ε / (4 * C_res)) =
            C_res * K_l * ‖T_op‖ * B + ε / 4 := by
          field_simp [hC_res.ne']
        have hE_t' : ‖Complex.mittagLefflerOne (q : ℂ) (lam * ((t ^ q : ℝ) : ℂ)) • v‖ ≤ ε / 4 :=
          hE_t
        have hK_le : (C_res + C_res * K_l * ‖T_op‖) * B ≤ K * B := by
          have : 0 ≤ M_E * B := mul_nonneg hM_E.le hB
          dsimp only [K]; nlinarith
        have hw₁_eq : (fun s ↦ L (w s) - lam • w s) = w₁ := funext fun s ↦ by
          simp only [w₁, T_op, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
        calc ‖w t‖
            ≤ ‖Complex.mittagLefflerOne (q : ℂ) (lam * ((t ^ q : ℝ) : ℂ)) • v‖ +
                ‖mlResolvent q lam h t‖ + ‖mlResolvent q lam w₁ t‖ := by
              rw [hone, hw₁_eq]
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ ε / 4 + (C_res * B + ε / 4) +
                (C_res * (K_l * (‖T_op‖ * B) + ε / (4 * C_res)) + ε / 4) :=
              add_le_add (add_le_add hE_t' hRh_t) hRw₁_t
          _ = (C_res + C_res * K_l * ‖T_op‖) * B + ε := by rw [hC_mul]; ring
          _ ≤ K * B + ε := add_le_add hK_le le_rfl

end FintypeResolvent

end LocalResolvent

/-! ### 3. Nonlinear Matignon Asymptotic Stability Theorems -/

namespace ODE

section NonlinearMatignon

private lemma isCaputoLocallyAsymptoticallyStable_pi_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q r₁ : ℝ} {M : Matrix ι ι ℝ}
    {f : (ι → ℝ) → (ι → ℝ)}
    (hq0 : 0 < q) (hq1 : q < 1) (hr₁ : 0 < r₁) (hM : M.IsMatignonStable q)
    (hf_cont : ContinuousOn f (Metric.ball 0 r₁)) (hf0 : f 0 = 0)
    (hf_diff : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) 0) :
    IsCaputoLocallyAsymptoticallyStable q f 0 := by
  let M_ℂ : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := LinearMap.toContinuousLinearMap M_ℂ.mulVecLin
  let ι_ℂ : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hι_norm : ∀ u : ι → ℝ, ‖ι_ℂ u‖ = ‖u‖ := fun u ↦ by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦ ?_
      simpa [ι_ℂ] using norm_le_pi_norm u i
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (ι_ℂ u))).mpr fun i ↦ ?_
      simpa [ι_ℂ] using norm_le_pi_norm (ι_ℂ u) i
  have hmul_comm : ∀ v : ι → ℝ, ι_ℂ (M *ᵥ v) = L (ι_ℂ v) := fun v ↦ by
    ext i; simp [ι_ℂ, L, M_ℂ, Matrix.mulVec, dotProduct]
  let p : ℂ[X] := M_ℂ.charpoly
  have hp_split : p = (p.roots.toList.map fun r : ℂ ↦ X - C r).prod := by
    have hs := (IsAlgClosed.splits p).eq_prod_roots_of_monic M_ℂ.charpoly_monic
    rwa [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at hs
  have haeval_L : aeval L p = 0 := by
    let φ : Matrix ι ι ℂ →ₐ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
      (Module.End.toContinuousLinearMap (ι → ℂ)).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom
    change aeval (φ M_ℂ) p = 0
    rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have hprod_zero :
      (p.roots.toList.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod = 0 := by
    have hm := map_list_prod (aeval L) (p.roots.toList.map fun r : ℂ ↦ X - C r)
    rw [← hp_split, haeval_L, List.map_map] at hm
    refine (congrArg List.prod (List.map_congr_left fun r _ ↦ ?_)).symm.trans hm.symm
    ext v i; simp [Algebra.algebraMap_eq_smul_one]
  have hroots : ∀ r ∈ p.roots.toList, π * q / 2 < |r.arg| := fun r hr ↦ by
    have hroot : p.eval r = 0 :=
      (Polynomial.mem_roots M_ℂ.charpoly_monic.ne_zero).mp (Multiset.mem_toList.mp hr)
    rw [show p = M.charpoly.map (algebraMap ℝ ℂ) from Matrix.charpoly_map M _,
      Polynomial.eval_map_algebraMap] at hroot
    exact hM r hroot
  obtain ⟨K, hK_pos, hK_icc, hK_tail⟩ :=
    exists_resolvent_bounds_of_list (ι := ι) hq0 hq1 L p.roots.toList hroots
  let η : ℝ := 1 / (2 * K)
  have hη_pos : 0 < η := by positivity
  have hKη : K * η = 1 / 2 := by dsimp only [η]; field_simp [hK_pos.ne']
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp (hf_diff.isLittleO.bound hη_pos)
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂_pos
  let g : (ι → ℝ) → (ι → ℝ) := fun x ↦ f x - M *ᵥ x
  have hg_bd : ∀ x : ι → ℝ, ‖x‖ < r → x ∈ Metric.ball (0 : ι → ℝ) r₁ ∧ ‖g x‖ ≤ η * ‖x‖ := by
    intro x hx
    refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hx.trans_le (min_le_left _ _), ?_⟩
    have hmem2 : x ∈ Metric.ball (0 : ι → ℝ) r₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hx.trans_le (min_le_right _ _)
    simpa [g, hf0, LinearMap.toContinuousLinearMap] using hr₂ hmem2
  have hvol_lift : ∀ {T : ℝ} {y : ℝ → ι → ℝ},
      0 ≤ T → IsCaputoLocalSol q f T y → (∀ s ∈ Icc 0 T, ‖y s‖ < r) →
      ContinuousOn (fun s ↦ ι_ℂ (g (y s))) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        ι_ℂ (y t) - L (riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (y s)) t) =
          ι_ℂ (y 0) + riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (g (y s))) t := by
    intro T y hT hy hball
    have hfy_cont : ContinuousOn (fun s ↦ f (y s)) (Icc 0 T) :=
      hf_cont.comp hy.continuousOn fun s hs ↦ (hg_bd (y s) (hball s hs)).1
    have hMy_cont : ContinuousOn (fun s ↦ M *ᵥ y s) (Icc 0 T) :=
      (LinearMap.toContinuousLinearMap M.mulVecLin).continuous.comp_continuousOn hy.continuousOn
    have hgy_cont : ContinuousOn (fun s ↦ g (y s)) (Icc 0 T) := hfy_cont.sub hMy_cont
    refine ⟨ι_ℂ.continuous.comp_continuousOn hgy_cont, fun t ht ↦ ?_⟩
    have hvol := hy.eq_add_riemannLiouvilleIntegral hq0 hq1 ht
    have hadd_rl : riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) t =
        riemannLiouvilleIntegral q 0 (fun s ↦ M *ᵥ y s) t +
          riemannLiouvilleIntegral q 0 (fun s ↦ g (y s)) t := by
      have h1 : RiemannLiouvilleIntegrable q 0 (fun s ↦ M *ᵥ y s) t :=
        (hMy_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hq0
      have h2 : RiemannLiouvilleIntegrable q 0 (fun s ↦ g (y s)) t :=
        (hgy_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hq0
      rw [← riemannLiouvilleIntegral_add h1 h2]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by
        simp only [Pi.add_apply, g, add_sub_cancel]
    have hMy_lift : ι_ℂ (riemannLiouvilleIntegral q 0 (fun s ↦ M *ᵥ y s) t) =
        L (riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (y s)) t) := by
      have h1 : ι_ℂ (riemannLiouvilleIntegral q 0 (fun s ↦ M *ᵥ y s) t) =
          riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (M *ᵥ y s)) t :=
        ι_ℂ.comp_riemannLiouvilleIntegral
          ((hMy_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hq0)
      have h2 : L (riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (y s)) t) =
          riemannLiouvilleIntegral q 0 (fun s ↦ L (ι_ℂ (y s))) t :=
        (L.restrictScalars ℝ).comp_riemannLiouvilleIntegral
          (((ι_ℂ.continuous.comp_continuousOn hy.continuousOn).mono
            (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hq0)
      rw [h1, h2]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ hmul_comm (y s)
    have hgy_lift : ι_ℂ (riemannLiouvilleIntegral q 0 (fun s ↦ g (y s)) t) =
        riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (g (y s))) t :=
      ι_ℂ.comp_riemannLiouvilleIntegral
        ((hgy_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hq0)
    refine sub_eq_of_eq_add ?_
    calc ι_ℂ (y t)
        = ι_ℂ (y 0) + ι_ℂ (riemannLiouvilleIntegral q 0 (fun s ↦ f (y s)) t) := by
          rw [← map_add]; exact congrArg ι_ℂ hvol
      _ = ι_ℂ (y 0) + ι_ℂ (riemannLiouvilleIntegral q 0 (fun s ↦ M *ᵥ y s) t) +
            ι_ℂ (riemannLiouvilleIntegral q 0 (fun s ↦ g (y s)) t) := by
          rw [hadd_rl, map_add, add_assoc]
      _ = ι_ℂ (y 0) + riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (g (y s))) t +
            L (riemannLiouvilleIntegral q 0 (fun s ↦ ι_ℂ (y s)) t) := by
          rw [hMy_lift, hgy_lift]; abel
  have hstab : IsCaputoLyapunovStable q f 0 := by
    rw [isCaputoLyapunovStable_iff]
    refine ⟨hf0, fun ε hε ↦ ?_⟩
    let ρ : ℝ := min (ε / 2) (r / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hε) (half_pos hr_pos)
    let δ : ℝ := ρ / (4 * max 1 K)
    have hδ_pos : 0 < δ := div_pos hρ_pos (by positivity)
    refine ⟨δ, hδ_pos, fun T hT y hy h0 t ht ↦ ?_⟩
    simp only [sub_zero] at h0 ⊢
    let S : Set ℝ := Icc 0 T ∩ (fun s ↦ ‖y s‖) ⁻¹' Ici ρ
    by_cases hS : S.Nonempty
    · exfalso
      have hS_closed : IsClosed S :=
        hy.continuousOn.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
      let t₁ : ℝ := sInf S
      have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS hS_bdd
      have ht₁_pos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht₁_mem.1.1 with h0eq | hpos
        · have hlt : ‖y 0‖ < ρ := by
            have h4 : δ ≤ ρ / 4 := div_le_div_of_nonneg_left hρ_pos.le (by positivity)
              (by linarith [le_max_left (1 : ℝ) K])
            linarith [h0]
          have hge : ρ ≤ ‖y 0‖ := h0eq ▸ ht₁_mem.2
          linarith
        · exact hpos
      have hioo_lt : ∀ s ∈ Ioo 0 t₁, ‖y s‖ < ρ := fun s hs ↦ by
        have hs_not : s ∉ S := fun hsm ↦ by linarith [csInf_le hS_bdd hsm, hs.2]
        have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩
        exact not_le.mp fun hle ↦ hs_not ⟨hs_icc, hle⟩
      have ht₁_le : ‖y t₁‖ ≤ ρ := by
        let seq : ℕ → ℝ := fun n ↦ t₁ - t₁ / ((n : ℝ) + 2)
        have hseq_tend : Tendsto seq atTop (𝓝 t₁) := by
          have hdiv : Tendsto (fun n : ℕ ↦ t₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [seq] using tendsto_const_nhds.sub hdiv
        have hseq_mem : ∀ n : ℕ, seq n ∈ Icc 0 T := fun n ↦ by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv_pos : 0 < t₁ / ((n : ℝ) + 2) := div_pos ht₁_pos (by linarith)
          have hdiv_lt : t₁ / ((n : ℝ) + 2) < t₁ :=
            (div_lt_iff₀ (by linarith : 0 < (n : ℝ) + 2)).mpr (by nlinarith)
          exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith [ht₁_mem.1.2]⟩
        have hseq_ioo : ∀ n : ℕ, seq n ∈ Ioo 0 t₁ := fun n ↦ by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv_pos : 0 < t₁ / ((n : ℝ) + 2) := div_pos ht₁_pos (by linarith)
          have hdiv_lt : t₁ / ((n : ℝ) + 2) < t₁ :=
            (div_lt_iff₀ (by linarith : 0 < (n : ℝ) + 2)).mpr (by nlinarith)
          exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩
        have hy_tend : Tendsto (fun n ↦ ‖y (seq n)‖) atTop (𝓝 ‖y t₁‖) :=
          ((hy.continuousOn.norm.continuousWithinAt ht₁_mem.1).tendsto).comp
            (tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Eventually.of_forall hseq_mem⟩)
        exact le_of_tendsto hy_tend (Eventually.of_forall fun n ↦ (hioo_lt _ (hseq_ioo n)).le)
      have hicc_lt_r : ∀ s ∈ Icc 0 t₁, ‖y s‖ < r := fun s hs ↦ by
        have hρ_lt_r : ρ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · have h4 : δ ≤ ρ / 4 := div_le_div_of_nonneg_left hρ_pos.le (by positivity)
            (by linarith [le_max_left (1 : ℝ) K])
          linarith [h0]
        · rcases eq_or_lt_of_le hs.2 with rfl | hst₁
          · exact ht₁_le.trans_lt hρ_lt_r
          · exact (hioo_lt s ⟨hs0, hst₁⟩).trans hρ_lt_r
      have hy_sub := hy.restrict_Icc ht₁_mem.1.1 ht₁_mem.1.2
      obtain ⟨hh_cont, hw_vol⟩ := hvol_lift ht₁_mem.1.1 hy_sub hicc_lt_r
      have hw_cont : ContinuousOn (fun s ↦ ι_ℂ (y s)) (Icc 0 t₁) :=
        ι_ℂ.continuous.comp_continuousOn hy_sub.continuousOn
      have hh_bd : ∀ s ∈ Icc 0 t₁, ‖ι_ℂ (g (y s))‖ ≤ η * ρ := fun s hs ↦ by
        rw [hι_norm]
        have hs_le_ρ : ‖y s‖ ≤ ρ := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · have h4 : δ ≤ ρ / 4 := div_le_div_of_nonneg_left hρ_pos.le (by positivity)
              (by linarith [le_max_left (1 : ℝ) K])
            linarith [h0]
          · rcases eq_or_lt_of_le hs.2 with rfl | hst₁
            · exact ht₁_le
            · exact (hioo_lt s ⟨hs0, hst₁⟩).le
        exact ((hg_bd (y s) (hicc_lt_r s hs)).2).trans
          (mul_le_mul_of_nonneg_left hs_le_ρ hη_pos.le)
      have hw_bd := hK_icc t₁ ht₁_mem.1.1 (fun s ↦ ι_ℂ (y s)) (fun s ↦ ι_ℂ (g (y s)))
        (ι_ℂ (y 0)) (η * ρ) (mul_nonneg hη_pos.le hρ_pos.le) hw_cont hh_cont hw_vol
        (fun _ _ ↦ by rw [hprod_zero]; rfl) hh_bd t₁ ⟨ht₁_mem.1.1, le_rfl⟩
      rw [hι_norm, hι_norm] at hw_bd
      have hK_y0 : K * ‖y 0‖ < ρ / 4 := by
        calc K * ‖y 0‖ < K * δ := mul_lt_mul_of_pos_left h0 hK_pos
          _ = (K / (4 * max 1 K)) * ρ := by dsimp only [δ]; ring
          _ ≤ (1 / 4) * ρ := by
              refine mul_le_mul_of_nonneg_right ?_ hρ_pos.le
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [le_max_right (1 : ℝ) K]
          _ = ρ / 4 := by ring
      have hK_ηρ : K * (η * ρ) = ρ / 2 := by rw [← mul_assoc, hKη]; ring
      have hge : ρ ≤ ‖y t₁‖ := ht₁_mem.2
      rw [mul_add, hK_ηρ] at hw_bd
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      have hnot : t ∉ S := by simp [hS]
      have hlt : ‖y t‖ < ρ := not_le.mp fun hle ↦ hnot ⟨ht, hle⟩
      exact hlt.trans_le ((min_le_left _ _).trans (by linarith))
  rw [isCaputoLocallyAsymptoticallyStable_iff]
  refine ⟨hstab, ?_⟩
  obtain ⟨δ₁, hδ₁_pos, hglob⟩ := hstab.norm_lt_of_global (half_pos hr_pos)
  refine ⟨δ₁, hδ₁_pos, fun y hy h0 ↦ ?_⟩
  simp only [sub_zero] at h0
  have hy_ball : ∀ t ≥ 0, ‖y t‖ < r / 2 := fun t ht ↦ by
    simpa only [sub_zero] using hglob y hy (by rw [sub_zero]; exact h0) t ht
  have hr2_lt_r : r / 2 < r := half_lt_self hr_pos
  let w : ℝ → ι → ℂ := fun t ↦ ι_ℂ (y t)
  let h : ℝ → ι → ℂ := fun t ↦ ι_ℂ (g (y t))
  have hw_cont : ContinuousOn w (Ici 0) := ι_ℂ.continuous.comp_continuousOn hy.continuousOn
  have hfy_cont : ContinuousOn (fun t ↦ f (y t)) (Ici 0) :=
    hf_cont.comp hy.continuousOn fun t ht ↦
      (hg_bd (y t) ((hy_ball t ht).trans hr2_lt_r)).1
  have hMy_cont : ContinuousOn (fun t ↦ M *ᵥ y t) (Ici 0) :=
    (LinearMap.toContinuousLinearMap M.mulVecLin).continuous.comp_continuousOn hy.continuousOn
  have hh_cont : ContinuousOn h (Ici 0) :=
    ι_ℂ.continuous.comp_continuousOn (hfy_cont.sub hMy_cont)
  have hh_glob : ∀ t ≥ 0, ‖h t‖ ≤ η * (r / 2) := fun t ht ↦ by
    dsimp only [h]; rw [hι_norm]
    exact ((hg_bd (y t) ((hy_ball t ht).trans hr2_lt_r)).2).trans
      (mul_le_mul_of_nonneg_left (hy_ball t ht).le hη_pos.le)
  have hw_vol : ∀ t ≥ 0,
      w t - L (riemannLiouvilleIntegral q 0 w t) =
        w 0 + riemannLiouvilleIntegral q 0 h t := fun t ht ↦
    (hvol_lift ht (hy.restrict_Icc ht) fun s hs ↦
      (hy_ball s hs.1).trans hr2_lt_r).2 t ⟨ht, le_rfl⟩
  let M_sup : ℕ → ℝ := fun N ↦ sSup ((fun t ↦ ‖y t‖) '' Ici (N : ℝ))
  have hM_bdd : ∀ N : ℕ, BddAbove ((fun t ↦ ‖y t‖) '' Ici (N : ℝ)) := fun N ↦
    ⟨r / 2, by rintro _ ⟨t, ht, rfl⟩; exact (hy_ball t ((Nat.cast_nonneg N).trans ht)).le⟩
  have hM_nn : ∀ N : ℕ, 0 ≤ M_sup N := fun N ↦
    (norm_nonneg (y N)).trans (le_csSup (hM_bdd N) ⟨(N : ℝ), le_rfl, rfl⟩)
  let L_lim : ℝ := ⨅ N : ℕ, M_sup N
  have hL_nn : 0 ≤ L_lim := le_ciInf hM_nn
  have hBdd_M : BddBelow (Set.range M_sup) := ⟨0, by rintro _ ⟨N, rfl⟩; exact hM_nn N⟩
  have hL_le : ∀ ε > 0, L_lim ≤ (L_lim + ε) / 2 + ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_lt_of_ciInf_lt (by linarith : (⨅ N : ℕ, M_sup N) < L_lim + ε)
    have hB_ev : ∀ᶠ t in atTop, ‖h t‖ ≤ η * (L_lim + ε) := by
      filter_upwards [eventually_ge_atTop (N₀ : ℝ)] with t ht
      dsimp only [h]; rw [hι_norm]
      have hyt_le : ‖y t‖ ≤ L_lim + ε :=
        (le_csSup (hM_bdd N₀) ⟨t, ht, rfl⟩).trans hN₀.le
      have hyt_lt : ‖y t‖ < r :=
        (hy_ball t ((Nat.cast_nonneg N₀).trans ht)).trans hr2_lt_r
      exact ((hg_bd (y t) hyt_lt).2).trans (mul_le_mul_of_nonneg_left hyt_le hη_pos.le)
    have hw_ev := hK_tail w h (w 0) (η * (r / 2)) (η * (L_lim + ε))
      (mul_nonneg hη_pos.le (half_pos hr_pos).le)
      (mul_nonneg hη_pos.le (by linarith))
      hw_cont hh_cont hh_glob hw_vol (fun _ _ ↦ by rw [hprod_zero]; rfl) hB_ev ε hε
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hw_ev
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge T₁
    have hM_N₁ : M_sup N₁ ≤ (L_lim + ε) / 2 + ε := by
      refine csSup_le ⟨‖y N₁‖, (N₁ : ℝ), le_rfl, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have hwt := hT₁ t (hN₁.trans ht)
      dsimp only [w] at hwt; rw [hι_norm] at hwt
      have hK_eq : K * (η * (L_lim + ε)) = (L_lim + ε) / 2 := by
        rw [← mul_assoc, hKη]; ring
      linarith
    exact (ciInf_le hBdd_M N₁).trans hM_N₁
  have hL_zero : L_lim = 0 := by
    by_contra hne
    have hL_pos : 0 < L_lim := lt_of_le_of_ne hL_nn (Ne.symm hne)
    have hcontra := hL_le (L_lim / 4) (by linarith)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinf_lt : (⨅ N : ℕ, M_sup N) < ε := by
    change L_lim < ε; rw [hL_zero]; exact hε
  obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt hinf_lt
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  rw [dist_zero_right]
  exact (le_csSup (hM_bdd N) ⟨t, ht, rfl⟩).trans_lt hN

/-- **Nonlinear Matignon linearization theorem** for autonomous Caputo fractional differential
systems of order $0 < q < 1$ on `EuclideanSpace ℝ ι`: if $f$ is continuous on an open ball around
$x_e$, $f(x_e) = 0$, $f$ is Fréchet differentiable at $x_e$ with Jacobian matrix $M$
(`HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap xₑ`), and `M.IsMatignonStable q`
($\pi q / 2 < |\arg z|$ for every complex eigenvalue $z$ of $M$), then $x_e$ is locally
asymptotically stable for ${}^C D_{0^+}^q y(t) = f(y(t))$. -/
theorem isCaputoLocallyAsymptoticallyStable_of_isMatignonStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q r₀ : ℝ} {M : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {xₑ : EuclideanSpace ℝ ι}
    (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀)
    (hM : M.IsMatignonStable q) (hf_cont : ContinuousOn f (Metric.ball xₑ r₀))
    (hxₑ : f xₑ = 0) (hf_diff : HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap xₑ) :
    IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  rw [← isCaputoLocallyAsymptoticallyStable_sub_const_iff]
  let f₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ f (xₑ + z)
  have hf₀_cont : ContinuousOn f₀ (Metric.ball 0 r₀) :=
    hf_cont.comp (continuous_const.add continuous_id).continuousOn fun z hz ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hf₀_diff : HasFDerivAt f₀ M.toEuclideanLin.toContinuousLinearMap 0 := by
    have hf' : HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap (xₑ + 0) := by
      simpa only [add_zero] using hf_diff
    have hcomp := hf'.comp 0 ((hasFDerivAt_id (0 : EuclideanSpace ℝ ι)).const_add xₑ)
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  rw [← isCaputoLocallyAsymptoticallyStable_conj_iff e, show e 0 = 0 from map_zero e]
  let f₁ : (ι → ℝ) → (ι → ℝ) := fun z ↦ e (f₀ (e.symm z))
  let C_e : ℝ := ‖(e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)‖ + 1
  have hCe_pos : 0 < C_e := by positivity
  let r₁ : ℝ := r₀ / C_e
  have hr₁_pos : 0 < r₁ := div_pos hr₀ hCe_pos
  have hf₁_cont : ContinuousOn f₁ (Metric.ball 0 r₁) := by
    refine e.continuous.comp_continuousOn (hf₀_cont.comp e.symm.continuous.continuousOn ?_)
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc ‖e.symm z‖
        ≤ ‖(e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)‖ * ‖z‖ :=
          (e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).le_opNorm z
      _ ≤ C_e * ‖z‖ := mul_le_mul_of_nonneg_right (by dsimp only [C_e]; linarith) (norm_nonneg _)
      _ < C_e * r₁ := mul_lt_mul_of_pos_left hz hCe_pos
      _ = r₀ := mul_div_cancel₀ r₀ hCe_pos.ne'
  have hf₁_diff : HasFDerivAt f₁ (LinearMap.toContinuousLinearMap M.mulVecLin) 0 := by
    have hcomp := (e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).hasFDerivAt.comp 0
      (hf₀_diff.comp 0 (e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt)
    have hlin :
        (e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).comp
          (M.toEuclideanLin.toContinuousLinearMap.comp
            (e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)) =
        LinearMap.toContinuousLinearMap M.mulVecLin := by
      ext v i
      simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin] at hcomp
    exact hcomp
  exact isCaputoLocallyAsymptoticallyStable_pi_zero hq0 hq1 hr₁_pos hM hf₁_cont
    (show e (f (xₑ + e.symm 0)) = 0 by rw [map_zero, add_zero, hxₑ, map_zero]) hf₁_diff

/-- Variant of `ODE.isCaputoLocallyAsymptoticallyStable_of_isMatignonStable` phrased with
`ODE.IsMatignonStable q M`. -/
theorem isCaputoLocallyAsymptoticallyStable_of_odeIsMatignonStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q r₀ : ℝ} {M : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {xₑ : EuclideanSpace ℝ ι}
    (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀)
    (hM : ODE.IsMatignonStable q M) (hf_cont : ContinuousOn f (Metric.ball xₑ r₀))
    (hxₑ : f xₑ = 0) (hf_diff : HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap xₑ) :
    IsCaputoLocallyAsymptoticallyStable q f xₑ :=
  isCaputoLocallyAsymptoticallyStable_of_isMatignonStable hq0 hq1 hr₀
    (by
      rw [Matrix.isMatignonStable_iff]
      intro z hz
      rw [mul_comm]
      exact (isMatignonStable_iff.mp hM) z hz)
    hf_cont hxₑ hf_diff

end NonlinearMatignon

end ODE

namespace Matrix

/-- Any real square matrix whose complex eigenvalues are all strictly negative real numbers is
Matignon stable for every fractional order $0 < q < 2$. -/
theorem isMatignonStable_of_eigenvalues_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) {M : Matrix ι ι ℝ}
    (heig : ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ∃ lam : ℝ, lam < 0 ∧ z = lam) :
    M.IsMatignonStable q := by
  intro z hz
  obtain ⟨lam, hlam, rfl⟩ := heig z hz
  rw [Complex.arg_ofReal_of_neg hlam, abs_of_pos Real.pi_pos]
  have hpos : 0 < π * q / 2 := by positivity
  have habs : |π * q / 2| < π := by rw [abs_of_pos hpos]; nlinarith [Real.pi_pos, hq2]
  exact (le_abs_self _).trans_lt habs

end Matrix

namespace ODE

/-- **Nonlinear Matignon stability for negative real spectrum**: if the Jacobian matrix $M$ at an
equilibrium $x_e$ has only strictly negative real eigenvalues, then $x_e$ is locally asymptotically
stable for ${}^C D_{0^+}^q y(t) = f(y(t))$ ($0 < q < 1$). -/
theorem isCaputoLocallyAsymptoticallyStable_of_eigenvalues_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q r₀ : ℝ} {M : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {xₑ : EuclideanSpace ℝ ι}
    (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀)
    (heig : ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ∃ lam : ℝ, lam < 0 ∧ z = lam)
    (hf_cont : ContinuousOn f (Metric.ball xₑ r₀))
    (hxₑ : f xₑ = 0) (hf_diff : HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap xₑ) :
    IsCaputoLocallyAsymptoticallyStable q f xₑ :=
  isCaputoLocallyAsymptoticallyStable_of_isMatignonStable hq0 hq1 hr₀
    (Matrix.isMatignonStable_of_eigenvalues_neg hq0 (by linarith) heig)
    hf_cont hxₑ hf_diff

end ODE

