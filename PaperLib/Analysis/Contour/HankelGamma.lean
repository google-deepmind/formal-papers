module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Branch-Cut Hankel Contour Integrals and Reciprocal Gamma Representations

This module develops oriented branch-cut Hankel contour integrals around $(-\infty, 0]$ for
two-argument integrands $G(t, w)$ tracking both the complex point $t$ and the logarithmic branch
coordinate $w = \mathrm{Log}\,t$ along the upper and lower banks of the negative real axis and the
circular arc $|t| = \kappa$.

## Main declarations

- `Complex.hankelBranchIntegral`: oriented branch-cut Hankel contour integral
  $\int_{\mathcal{H}(\kappa)} G(t, \mathrm{Log}\,t)\,dt$ of inner radius $\kappa > 0$.
- `Complex.IsHankelBranchIntegrable`: branchwise Bochner integrability predicate on
  $\mathcal{H}(\kappa)$, with linearity, congruence, and scaling lemmas.
- `Complex.hankelBranchIntegral_eq_of_differentiableOn`,
  `Complex.isHankelBranchIntegrable_iff_of_differentiableOn`: Cauchy $\kappa$-invariance and
  integrability transfer via polar-coordinate Fubini and 1D FTC on $[\log \kappa_1, \log \kappa_2]
  \times [-\pi, \pi]$.
- `Complex.hankelBranchIntegral_cpow_mul_exp`, `Complex.hankelBranchIntegral_cpow_mul_exp_one`:
  $\int_{\mathcal{H}(\kappa)} t^{s - 1} e^{a t}\,dt = \frac{2\pi i}{\Gamma(1 - s) a^s}$ for
  all $\mathrm{Re}(a) > 0$, $s \in \mathbb{C}$, and $\kappa > 0$.
- `Complex.hankelBranchIntegral_cpow_mul_exp_log`:
  $\int_{\mathcal{H}(\kappa)} t^{m - 1} (\mathrm{Log}\,t) e^{a t}\,dt =
  \frac{2\pi i (-1)^m (m - 1)!}{a^m}$ for all $m \ge 1$, $\mathrm{Re}(a) > 0$, and $\kappa > 0$.
- `Complex.hankelBranchIntegral_inv`, `Complex.not_isHankelBranchIntegrable_const`: concrete
  evaluation and sharpness witnesses.

## References

* Taekyun Kim, Dae San Kim, *Degenerate polyexponential functions and degenerate Bell
  polynomials*, arXiv:2002.02665 (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Complex

/-! ### Branch-cut Hankel contour integrals and basic API -/

section BranchIntegralAPI

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Oriented branch-cut Hankel contour integral
$\int_{\mathcal{H}(\kappa)} G(t, \mathrm{Log}\,t)\,dt$ around $(-\infty, 0]$ of loop radius
$\kappa > 0$, parameterized along the lower bank ($t = -r$, $w = \ln r - i\pi$, tangent $1$),
the circular arc ($t = \kappa e^{i\varphi}$, $w = \ln\kappa + i\varphi$,
tangent $i\kappa e^{i\varphi}$), and the upper bank ($t = -r$, $w = \ln r + i\pi$,
tangent $-1$). -/
noncomputable def hankelBranchIntegral (κ : ℝ) (G : ℂ → ℂ → H) : H :=
  (∫ r in Set.Ici κ, G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) +
    (∫ φ in (-Real.pi)..Real.pi,
      (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
        G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
          ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) +
    (∫ r in Set.Ici κ, (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))

/-- Definitional unfolding of `Complex.hankelBranchIntegral`. -/
theorem hankelBranchIntegral_def (κ : ℝ) (G : ℂ → ℂ → H) :
    hankelBranchIntegral κ G =
      (∫ r in Set.Ici κ, G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) +
        (∫ φ in (-Real.pi)..Real.pi,
          (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
            G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
              ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) +
        (∫ r in Set.Ici κ, (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I)) := by
  rfl

/-- Branchwise Bochner integrability of $G(t, \mathrm{Log}\,t)$ along the branch-cut Hankel
contour $\mathcal{H}(\kappa)$. -/
def IsHankelBranchIntegrable (κ : ℝ) (G : ℂ → ℂ → H) : Prop :=
  IntegrableOn (fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) (Set.Ici κ) ∧
    IntervalIntegrable
      (fun φ ↦
        (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
          G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))
      volume (-Real.pi) Real.pi ∧
    IntegrableOn
      (fun r : ℝ ↦ (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I)) (Set.Ici κ)

/-- Definitional characterization of `Complex.IsHankelBranchIntegrable`. -/
@[simp, grind =]
theorem isHankelBranchIntegrable_iff (κ : ℝ) (G : ℂ → ℂ → H) :
    IsHankelBranchIntegrable κ G ↔
      IntegrableOn (fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I))
          (Set.Ici κ) ∧
        IntervalIntegrable
          (fun φ ↦
            (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
              G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
                ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))
          volume (-Real.pi) Real.pi ∧
        IntegrableOn
          (fun r : ℝ ↦ (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))
          (Set.Ici κ) := by
  rfl

/-- The branch-cut Hankel contour integral of the zero map vanishes. -/
@[simp]
theorem hankelBranchIntegral_zero (κ : ℝ) :
    hankelBranchIntegral κ (fun _ _ : ℂ ↦ (0 : H)) = 0 := by
  simp [hankelBranchIntegral_def]

/-- Zero is integrable along every branch-cut Hankel contour. -/
theorem isHankelBranchIntegrable_zero (κ : ℝ) :
    IsHankelBranchIntegrable κ (fun _ _ : ℂ ↦ (0 : H)) := by
  refine ⟨integrableOn_zero, ?_, ?_⟩
  · simpa only [smul_zero] using intervalIntegrable_const
  · simpa only [smul_zero] using integrableOn_zero

/-- Scalar homogeneity of `Complex.IsHankelBranchIntegrable`. -/
theorem IsHankelBranchIntegrable.smul {κ : ℝ} {G : ℂ → ℂ → H} (c : ℂ)
    (hG : IsHankelBranchIntegrable κ G) :
    IsHankelBranchIntegrable κ (fun t w ↦ c • G t w) := by
  refine ⟨hG.1.smul c, ?_, ?_⟩
  · exact (hG.2.1.smul c).congr (fun φ _ ↦ by dsimp only [Pi.smul_apply]; rw [smul_comm])
  · exact IntegrableOn.congr_fun (hG.2.2.smul c)
      (fun r _ ↦ by dsimp only [Pi.smul_apply]; rw [smul_comm]) measurableSet_Ici

/-- Additivity of `Complex.IsHankelBranchIntegrable`. -/
theorem IsHankelBranchIntegrable.add {κ : ℝ} {G₁ G₂ : ℂ → ℂ → H}
    (h₁ : IsHankelBranchIntegrable κ G₁) (h₂ : IsHankelBranchIntegrable κ G₂) :
    IsHankelBranchIntegrable κ (fun t w ↦ G₁ t w + G₂ t w) := by
  refine ⟨h₁.1.add h₂.1, ?_, ?_⟩
  · simpa only [smul_add] using h₁.2.1.add h₂.2.1
  · exact IntegrableOn.congr_fun (h₁.2.2.add h₂.2.2)
      (fun r _ ↦ by simp only [Pi.add_apply, smul_add]) measurableSet_Ici

/-- Negation stability of `Complex.IsHankelBranchIntegrable`. -/
theorem IsHankelBranchIntegrable.neg {κ : ℝ} {G : ℂ → ℂ → H}
    (hG : IsHankelBranchIntegrable κ G) :
    IsHankelBranchIntegrable κ (fun t w ↦ -G t w) := by
  simpa using hG.smul (-1 : ℂ)

/-- Congruence of `Complex.IsHankelBranchIntegrable` for functions agreeing on the contour. -/
theorem IsHankelBranchIntegrable.congr {κ : ℝ} {G₁ G₂ : ℂ → ℂ → H}
    (h₁ : IsHankelBranchIntegrable κ G₁)
    (h_lo : ∀ r ≥ κ,
      G₁ (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I) =
        G₂ (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I))
    (h_arc : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      G₁ ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)) =
        G₂ ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
          ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))
    (h_hi : ∀ r ≥ κ,
      G₁ (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I) =
        G₂ (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I)) :
    IsHankelBranchIntegrable κ G₂ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨h₁.1.congr_fun h_lo measurableSet_Ici, ?_, ?_⟩
  · have h_arc_on : IntegrableOn (fun φ : ℝ ↦
        (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
          G₁ ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) (Set.Icc (-Real.pi) Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp h₁.2.1
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
      (h_arc_on.congr_fun (fun φ hφ ↦ by dsimp only; rw [h_arc φ hφ]) measurableSet_Icc)
  · exact h₁.2.2.congr_fun (fun r hr ↦ by dsimp only; rw [h_hi r hr]) measurableSet_Ici

/-- Scalar homogeneity of `Complex.hankelBranchIntegral`. -/
theorem hankelBranchIntegral_smul (κ : ℝ) (c : ℂ) (G : ℂ → ℂ → H) :
    hankelBranchIntegral κ (fun t w ↦ c • G t w) = c • hankelBranchIntegral κ G := by
  simp only [hankelBranchIntegral_def]
  have h1 : (∫ r in Set.Ici κ, c • G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) =
      c • ∫ r in Set.Ici κ, G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I) :=
    integral_smul c _
  have h2 : (∫ φ in (-Real.pi)..Real.pi,
        (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
          (c • G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))) =
      c • ∫ φ in (-Real.pi)..Real.pi,
        (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
          G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)) := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun φ _ ↦ smul_comm _ c _
  have h3 :
      (∫ r in Set.Ici κ,
          (-1 : ℂ) • (c • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))) =
      c • ∫ r in Set.Ici κ, (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ici fun r _ ↦ smul_comm (-1 : ℂ) c _
  rw [h1, h2, h3, smul_add, smul_add]

/-- Additivity of `Complex.hankelBranchIntegral`. -/
theorem hankelBranchIntegral_add {κ : ℝ} {G₁ G₂ : ℂ → ℂ → H}
    (h₁ : IsHankelBranchIntegrable κ G₁) (h₂ : IsHankelBranchIntegrable κ G₂) :
    hankelBranchIntegral κ (fun t w ↦ G₁ t w + G₂ t w) =
      hankelBranchIntegral κ G₁ + hankelBranchIntegral κ G₂ := by
  simp only [hankelBranchIntegral_def, smul_add]
  rw [integral_add h₁.1 h₂.1, intervalIntegral.integral_add h₁.2.1 h₂.2.1,
    integral_add h₁.2.2 h₂.2.2]
  abel

/-- Subtraction linearity of `Complex.hankelBranchIntegral`. -/
theorem hankelBranchIntegral_sub {κ : ℝ} {G₁ G₂ : ℂ → ℂ → H}
    (h₁ : IsHankelBranchIntegrable κ G₁) (h₂ : IsHankelBranchIntegrable κ G₂) :
    hankelBranchIntegral κ (fun t w ↦ G₁ t w - G₂ t w) =
      hankelBranchIntegral κ G₁ - hankelBranchIntegral κ G₂ := by
  simp only [hankelBranchIntegral_def, smul_sub]
  rw [integral_sub h₁.1 h₂.1, intervalIntegral.integral_sub h₁.2.1 h₂.2.1,
    integral_sub h₁.2.2 h₂.2.2]
  abel

/-- Congruence of `Complex.hankelBranchIntegral` for integrands agreeing on the contour. -/
theorem hankelBranchIntegral_congr {κ : ℝ} {G₁ G₂ : ℂ → ℂ → H}
    (h_lo : ∀ r ≥ κ,
      G₁ (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I) =
        G₂ (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I))
    (h_arc : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      G₁ ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)) =
        G₂ ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
          ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))
    (h_hi : ∀ r ≥ κ,
      G₁ (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I) =
        G₂ (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I)) :
    hankelBranchIntegral κ G₁ = hankelBranchIntegral κ G₂ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp only [hankelBranchIntegral_def]
  congr 1
  · congr 1
    · exact setIntegral_congr_fun measurableSet_Ici fun r hr ↦ h_lo r hr
    · exact intervalIntegral.integral_congr fun φ hφ ↦ by
        rw [uIcc_of_le hpi] at hφ; rw [h_arc φ hφ]
  · exact setIntegral_congr_fun measurableSet_Ici fun r hr ↦ by rw [h_hi r hr]

/-- Continuous $\mathbb{C}$-linear maps commute with `Complex.hankelBranchIntegral`. -/
theorem map_hankelBranchIntegral {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    [CompleteSpace H] [CompleteSpace H'] (L : H →L[ℂ] H') {κ : ℝ} {G : ℂ → ℂ → H}
    (hG : IsHankelBranchIntegrable κ G) :
    L (hankelBranchIntegral κ G) = hankelBranchIntegral κ (fun t w ↦ L (G t w)) := by
  simp only [hankelBranchIntegral_def, map_add, ← L.integral_comp_comm hG.1,
    ← L.intervalIntegral_comp_comm hG.2.1, ← L.integral_comp_comm hG.2.2, L.map_smul]

end BranchIntegralAPI

/-! ### Loop-radius invariance via polar-coordinate Fubini and 1D FTC -/

section RadiusInvariance

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private lemma hankel_exp_add_pi_mul_I (u : ℝ) :
    Complex.exp ((u : ℂ) + Real.pi * Complex.I) = -(Real.exp u : ℂ) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]; ring

private lemma hankel_exp_sub_pi_mul_I (u : ℝ) :
    Complex.exp ((u : ℂ) - Real.pi * Complex.I) = -(Real.exp u : ℂ) := by
  rw [Complex.exp_sub, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]; ring

private lemma hankel_exp_log_add_mul_I {κ : ℝ} (hκ : 0 < κ) (φ : ℝ) :
    Complex.exp ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)) =
      (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hκ]

private lemma split_Ici_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → E}
    (hg_ab : IntervalIntegrable g volume a b) (hg_b : IntegrableOn g (Set.Ici b)) :
    IntegrableOn g (Set.Ici a) ∧
      (∫ r in Set.Ici a, g r) = (∫ r in a..b, g r) + ∫ r in Set.Ici b, g r := by
  have hg_ab' : IntegrableOn g (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg_ab
  have hIoc : IntegrableOn g (Set.Ioc a b) := hg_ab'.mono_set Ioc_subset_Icc_self
  have hIoi_b : IntegrableOn g (Set.Ioi b) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg_b
  have hIoi_a : IntegrableOn g (Set.Ioi a) := by
    rw [← Ioc_union_Ioi_eq_Ioi hab]
    exact hIoc.union hIoi_b
  have hIci_a : IntegrableOn g (Set.Ici a) := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi_a
  refine ⟨hIci_a, ?_⟩
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
    intervalIntegral.integral_of_le hab, ← Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc hIoi_b]

private lemma integrable_of_split_Ici {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (hg_a : IntegrableOn g (Set.Ici a)) :
    IntegrableOn g (Set.Ici b) :=
  hg_a.mono_set (Set.Ici_subset_Ici.mpr hab)

private lemma polar_rect_fubini_ftc {f : ℂ → H} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂)
    (hrect : ∀ u ∈ Set.Icc u₁ u₂, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      (u : ℂ) + (φ : ℂ) * Complex.I ∈ U) :
    (∫ u in u₁..u₂, f ((u : ℂ) + (Real.pi : ℂ) * Complex.I) -
        f ((u : ℂ) - (Real.pi : ℂ) * Complex.I)) =
      (∫ φ in (-Real.pi)..Real.pi, Complex.I • f ((u₂ : ℂ) + (φ : ℂ) * Complex.I)) -
        (∫ φ in (-Real.pi)..Real.pi, Complex.I • f ((u₁ : ℂ) + (φ : ℂ) * Complex.I)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hdf_cont : ContinuousOn (deriv f) U := (hf_an.deriv).continuousOn
  have hS_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I • deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc u₁ u₂ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine ContinuousOn.smul continuousOn_const (hdf_cont.comp (by fun_prop) fun p hp ↦ ?_)
    exact hrect p.1 hp.1 p.2 hp.2
  have hS_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ Complex.I • deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc u₁ u₂ ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
    hS_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hS_prod : Integrable
      (Function.uncurry fun u φ : ℝ ↦
        Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I))
      ((volume.restrict (Set.Icc u₁ u₂)).prod (volume.restrict (Set.Icc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact hS_int
  have h_swap := MeasureTheory.integral_integral_swap hS_prod
  have h_inner_u : ∀ u ∈ Set.Icc u₁ u₂,
      (∫ φ in Set.Icc (-Real.pi) Real.pi,
        Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I)) =
      f ((u : ℂ) + (Real.pi : ℂ) * Complex.I) -
        f ((u : ℂ) - (Real.pi : ℂ) * Complex.I) := by
    intro u hu_mem
    have hcont_φ : ContinuousOn (fun φ : ℝ ↦ Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I))
        (Set.Icc (-Real.pi) Real.pi) :=
      ContinuousOn.smul continuousOn_const
        (hdf_cont.comp (by fun_prop) fun φ hφ ↦ hrect u hu_mem φ hφ)
    have h_deriv : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
        HasDerivAt (fun ψ : ℝ ↦ f ((u : ℂ) + (ψ : ℂ) * Complex.I))
          (Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I)) φ := by
      intro φ hφ
      have hw : (u : ℂ) + (φ : ℂ) * Complex.I ∈ U := hrect u hu_mem φ hφ
      have hdf : HasDerivAt f (deriv f ((u : ℂ) + (φ : ℂ) * Complex.I))
          ((u : ℂ) + (φ : ℂ) * Complex.I) :=
        (hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt
      have harg : HasDerivAt (fun ψ : ℝ ↦ (u : ℂ) + (ψ : ℂ) * Complex.I) Complex.I φ := by
        have h1 : HasDerivAt (fun ψ : ℂ ↦ (u : ℂ) + ψ * Complex.I) Complex.I (φ : ℂ) := by
          simpa using ((hasDerivAt_id (φ : ℂ)).mul_const Complex.I).const_add (u : ℂ)
        exact h1.comp_ofReal
      exact hdf.scomp φ harg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun φ hφ ↦ h_deriv φ (uIcc_of_le hpi ▸ hφ))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
        (hcont_φ.integrableOn_Icc))
    rw [intervalIntegral.integral_of_le hpi, ← integral_Icc_eq_integral_Ioc] at hftc
    simpa [sub_eq_add_neg, neg_mul] using hftc
  have h_inner_φ : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      (∫ u in Set.Icc u₁ u₂,
        Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I)) =
      Complex.I • f ((u₂ : ℂ) + (φ : ℂ) * Complex.I) -
        Complex.I • f ((u₁ : ℂ) + (φ : ℂ) * Complex.I) := by
    intro φ hφ_mem
    have hcont_u : ContinuousOn (fun u : ℝ ↦ Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I))
        (Set.Icc u₁ u₂) :=
      ContinuousOn.smul continuousOn_const
        (hdf_cont.comp (by fun_prop) fun u hu_mem ↦ hrect u hu_mem φ hφ_mem)
    have h_deriv : ∀ u ∈ Set.Icc u₁ u₂,
        HasDerivAt (fun v : ℝ ↦ Complex.I • f ((v : ℂ) + (φ : ℂ) * Complex.I))
          (Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I)) u := by
      intro u hu_mem
      have hw : (u : ℂ) + (φ : ℂ) * Complex.I ∈ U := hrect u hu_mem φ hφ_mem
      have hdf : HasDerivAt f (deriv f ((u : ℂ) + (φ : ℂ) * Complex.I))
          ((u : ℂ) + (φ : ℂ) * Complex.I) :=
        (hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt
      have harg : HasDerivAt (fun v : ℝ ↦ (v : ℂ) + (φ : ℂ) * Complex.I) (1 : ℂ) u := by
        have h1 : HasDerivAt (fun v : ℂ ↦ v + (φ : ℂ) * Complex.I) (1 : ℂ) (u : ℂ) := by
          simpa using (hasDerivAt_id (u : ℂ)).add_const ((φ : ℂ) * Complex.I)
        exact h1.comp_ofReal
      simpa [Pi.smul_def, Function.comp_def] using (hdf.scomp u harg).const_smul Complex.I
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu_mem ↦ h_deriv u (uIcc_of_le hu ▸ hu_mem))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr
        (hcont_u.integrableOn_Icc))
    rw [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc] at hftc
    exact hftc
  have hL : (∫ u in u₁..u₂, f ((u : ℂ) + (Real.pi : ℂ) * Complex.I) -
        f ((u : ℂ) - (Real.pi : ℂ) * Complex.I)) =
      ∫ u in Set.Icc u₁ u₂, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun u hu_mem ↦ (h_inner_u u hu_mem).symm
  have hR : (∫ φ in (-Real.pi)..Real.pi, Complex.I • f ((u₂ : ℂ) + (φ : ℂ) * Complex.I)) -
        (∫ φ in (-Real.pi)..Real.pi, Complex.I • f ((u₁ : ℂ) + (φ : ℂ) * Complex.I)) =
      ∫ φ in Set.Icc (-Real.pi) Real.pi, ∫ u in Set.Icc u₁ u₂,
        Complex.I • deriv f ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    have hi : ∀ u ∈ Set.Icc u₁ u₂,
        IntervalIntegrable (fun φ : ℝ ↦ Complex.I • f ((u : ℂ) + (φ : ℂ) * Complex.I))
          volume (-Real.pi) Real.pi := by
      intro u hu_mem
      have hcont : ContinuousOn (fun φ : ℝ ↦ Complex.I • f ((u : ℂ) + (φ : ℂ) * Complex.I))
          (Set.Icc (-Real.pi) Real.pi) :=
        continuousOn_const.smul (hf.continuousOn.comp (by fun_prop) fun φ hφ ↦ hrect u hu_mem φ hφ)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hcont.integrableOn_Icc
    rw [← intervalIntegral.integral_sub (hi u₂ (right_mem_Icc.mpr hu))
        (hi u₁ (left_mem_Icc.mpr hu)),
      intervalIntegral.integral_of_le hpi, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun φ hφ_mem ↦ (h_inner_φ φ hφ_mem).symm
  rw [hL, h_swap, ← hR]

omit [CompleteSpace H] in
/-- Equivalence of branch-cut Hankel integrability between two radii $0 < \kappa_1 \le \kappa_2$
when $w \mapsto e^w G(e^w, w)$ is complex-differentiable on a set $U$ containing the polar
rectangle $[\log \kappa_1, \log \kappa_2] \times [-\pi, \pi]$. -/
theorem isHankelBranchIntegrable_iff_of_differentiableOn {G : ℂ → ℂ → H} {U : Set ℂ}
    (hf : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp w • G (Complex.exp w) w) U)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₁₂ : κ₁ ≤ κ₂)
    (hrect : ∀ u ∈ Set.Icc (Real.log κ₁) (Real.log κ₂), ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      (u : ℂ) + (φ : ℂ) * Complex.I ∈ U) :
    IsHankelBranchIntegrable κ₁ G ↔ IsHankelBranchIntegrable κ₂ G := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le hκ₁₂
  set f : ℂ → H := fun w ↦ Complex.exp w • G (Complex.exp w) w
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have h_arc : ∀ κ ∈ Set.Icc κ₁ κ₂,
      IntervalIntegrable
        (fun φ : ℝ ↦
          (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
            G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
              ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))
        volume (-Real.pi) Real.pi := by
    intro κ hκ
    have hκ0 : 0 < κ := hκ₁.trans_le hκ.1
    have hu : Real.log κ ∈ Set.Icc (Real.log κ₁) (Real.log κ₂) :=
      ⟨Real.log_le_log hκ₁ hκ.1, Real.log_le_log hκ0 hκ.2⟩
    have hcont : ContinuousOn (fun φ : ℝ ↦ Complex.I • f ((Real.log κ : ℂ) + (φ : ℂ) * Complex.I))
        (Set.Icc (-Real.pi) Real.pi) :=
      continuousOn_const.smul (hf_cont.comp (by fun_prop) fun φ hφ ↦ hrect _ hu φ hφ)
    have hint : IntervalIntegrable
        (fun φ : ℝ ↦ Complex.I • f ((Real.log κ : ℂ) + (φ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hcont.integrableOn_Icc
    refine hint.congr (fun φ _ ↦ ?_)
    dsimp only [f]
    rw [mul_comm (φ : ℂ) Complex.I, hankel_exp_log_add_mul_I hκ0 φ, smul_smul, ← mul_assoc]
  have h_lo_ab : IntervalIntegrable
      (fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) volume κ₁ κ₂ := by
    have hcont : ContinuousOn (fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I))
        (Set.Icc κ₁ κ₂) := by
      have hrew : ∀ r ∈ Set.Icc κ₁ κ₂,
          G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I) =
            (-(Real.exp (-Real.log r) : ℂ)) •
              f ((Real.log r : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
        intro r hr
        have hr0 : 0 < r := hκ₁.trans_le hr.1
        dsimp only [f]
        have hexp_inv : (Real.exp (-Real.log r) : ℂ) = (r : ℂ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hr0, Complex.ofReal_inv]
        have hexp_r : -(Real.exp (Real.log r) : ℂ) = -(r : ℂ) := by rw [Real.exp_log hr0]
        rw [hexp_inv,
          show (Real.log r : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I =
            (Real.log r : ℂ) - Real.pi * Complex.I by push_cast; ring,
          hankel_exp_sub_pi_mul_I, hexp_r, smul_smul]
        have hmul : -((r : ℂ)⁻¹) * -(r : ℂ) = 1 := by
          field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
        rw [hmul, one_smul]
      have hlogc : ContinuousOn Real.log (Set.Icc κ₁ κ₂) :=
        Real.continuousOn_log.mono fun (r : ℝ) (hr : r ∈ Set.Icc κ₁ κ₂) ↦
          (hκ₁.trans_le hr.1).ne'
      have hc0 : ContinuousOn (fun r : ℝ ↦ (-(Real.exp (-Real.log r) : ℂ)) •
          f ((Real.log r : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) (Set.Icc κ₁ κ₂) := by
        refine ContinuousOn.smul ?_ (hf_cont.comp ?_ fun (r : ℝ) hr ↦ ?_)
        · exact ((Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp continuous_neg)).continuousOn.comp
              hlogc (fun _ _ ↦ Set.mem_univ _)).neg
        · exact (Complex.continuous_ofReal.continuousOn.comp
            hlogc (fun _ _ ↦ Set.mem_univ _)).add continuousOn_const
        · exact hrect (Real.log r) ⟨Real.log_le_log hκ₁ hr.1,
            Real.log_le_log (hκ₁.trans_le hr.1) hr.2⟩ (-Real.pi) ⟨le_rfl, hpi⟩
      exact hc0.congr hrew
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hκ₁₂).mpr hcont.integrableOn_Icc
  have h_hi_ab : IntervalIntegrable
      (fun r : ℝ ↦ (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))
      volume κ₁ κ₂ := by
    have hcont : ContinuousOn
        (fun r : ℝ ↦ (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))
        (Set.Icc κ₁ κ₂) := by
      have hrew : ∀ r ∈ Set.Icc κ₁ κ₂,
          (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I) =
            (Real.exp (-Real.log r) : ℂ) •
              f ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) := by
        intro r hr
        have hr0 : 0 < r := hκ₁.trans_le hr.1
        dsimp only [f]
        have hexp_inv : (Real.exp (-Real.log r) : ℂ) = (r : ℂ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hr0, Complex.ofReal_inv]
        have hexp_r : -(Real.exp (Real.log r) : ℂ) = -(r : ℂ) := by rw [Real.exp_log hr0]
        rw [hexp_inv, hankel_exp_add_pi_mul_I, hexp_r, smul_smul]
        have hmul : (r : ℂ)⁻¹ * -(r : ℂ) = -1 := by
          field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
        rw [hmul]
      have hlogc : ContinuousOn Real.log (Set.Icc κ₁ κ₂) :=
        Real.continuousOn_log.mono fun (r : ℝ) (hr : r ∈ Set.Icc κ₁ κ₂) ↦
          (hκ₁.trans_le hr.1).ne'
      have hc0 : ContinuousOn (fun r : ℝ ↦ (Real.exp (-Real.log r) : ℂ) •
          f ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I)) (Set.Icc κ₁ κ₂) := by
        refine ContinuousOn.smul ?_ (hf_cont.comp ?_ fun (r : ℝ) hr ↦ ?_)
        · exact (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp continuous_neg)).continuousOn.comp
              hlogc (fun _ _ ↦ Set.mem_univ _)
        · exact (Complex.continuous_ofReal.continuousOn.comp
            hlogc (fun _ _ ↦ Set.mem_univ _)).add continuousOn_const
        · exact hrect (Real.log r) ⟨Real.log_le_log hκ₁ hr.1,
            Real.log_le_log (hκ₁.trans_le hr.1) hr.2⟩ Real.pi ⟨hpi, le_rfl⟩
      exact hc0.congr hrew
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hκ₁₂).mpr hcont.integrableOn_Icc
  refine ⟨fun h₁ ↦ ⟨integrable_of_split_Ici hκ₁₂ h₁.1,
      h_arc κ₂ ⟨hκ₁₂, le_rfl⟩, integrable_of_split_Ici hκ₁₂ h₁.2.2⟩,
    fun h₂ ↦ ⟨(split_Ici_of_le hκ₁₂ h_lo_ab h₂.1).1,
      h_arc κ₁ ⟨le_rfl, hκ₁₂⟩, (split_Ici_of_le hκ₁₂ h_hi_ab h₂.2.2).1⟩⟩

/-- **Loop-radius invariance** of `Complex.hankelBranchIntegral`: if $0 < \kappa_1 \le \kappa_2$,
$w \mapsto e^w G(e^w, w)$ is holomorphic on an open neighborhood of
$[\log \kappa_1, \log \kappa_2] \times [-\pi, \pi]$, and $G$ is integrable along
$\mathcal{H}(\kappa_2)$, then $\int_{\mathcal{H}(\kappa_1)} G(t, \mathrm{Log}\,t)\,dt =
\int_{\mathcal{H}(\kappa_2)} G(t, \mathrm{Log}\,t)\,dt$. -/
theorem hankelBranchIntegral_eq_of_differentiableOn {G : ℂ → ℂ → H} {U : Set ℂ}
    (hU : IsOpen U)
    (hf : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp w • G (Complex.exp w) w) U)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₁₂ : κ₁ ≤ κ₂)
    (hrect : ∀ u ∈ Set.Icc (Real.log κ₁) (Real.log κ₂), ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      (u : ℂ) + (φ : ℂ) * Complex.I ∈ U)
    (hG₂ : IsHankelBranchIntegrable κ₂ G) :
    hankelBranchIntegral κ₁ G = hankelBranchIntegral κ₂ G := by
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le hκ₁₂
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hG₁ : IsHankelBranchIntegrable κ₁ G :=
    (isHankelBranchIntegrable_iff_of_differentiableOn hf hκ₁ hκ₁₂ hrect).mpr hG₂
  have h_lo_ab : IntervalIntegrable
      (fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) volume κ₁ κ₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hκ₁₂).mpr
      (hG₁.1.mono_set Icc_subset_Ici_self)
  have h_hi_ab : IntervalIntegrable
      (fun r : ℝ ↦ (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))
      volume κ₁ κ₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hκ₁₂).mpr
      (hG₁.2.2.mono_set Icc_subset_Ici_self)
  have h_split_lo := (split_Ici_of_le hκ₁₂ h_lo_ab hG₂.1).2
  have h_split_hi := (split_Ici_of_le hκ₁₂ h_hi_ab hG₂.2.2).2
  set f : ℂ → H := fun w ↦ Complex.exp w • G (Complex.exp w) w
  have hu₁₂ : Real.log κ₁ ≤ Real.log κ₂ := Real.log_le_log hκ₁ hκ₁₂
  have h_fub := polar_rect_fubini_ftc hU hf hu₁₂ hrect
  have hlogc : ContinuousOn Real.log (Set.Icc κ₁ κ₂) :=
    Real.continuousOn_log.mono fun (r : ℝ) (hr : r ∈ Set.Icc κ₁ κ₂) ↦ (hκ₁.trans_le hr.1).ne'
  have him_sub : ∀ r ∈ Real.exp '' [[Real.log κ₁, Real.log κ₂]], r ∈ Set.Icc κ₁ κ₂ := by
    rintro r ⟨u, hu_mem, rfl⟩
    rw [uIcc_of_le hu₁₂] at hu_mem
    exact ⟨Real.exp_le_exp.mpr hu_mem.1 |>.trans_eq' (Real.exp_log hκ₁),
      (Real.exp_le_exp.mpr hu_mem.2).trans_eq (Real.exp_log hκ₂)⟩
  have h_cov_hi :
      (∫ r in κ₁..κ₂, (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I)) =
        ∫ u in Real.log κ₁..Real.log κ₂, f ((u : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    have hcov := intervalIntegral.integral_deriv_smul_comp'
      (f := Real.exp) (f' := Real.exp)
      (g := fun r : ℝ ↦ (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))
      (a := Real.log κ₁) (b := Real.log κ₂)
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
      (by
        refine ContinuousOn.smul continuousOn_const ?_
        have hc : ContinuousOn (fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I))
            (Set.Icc κ₁ κ₂) := by
          refine ContinuousOn.congr
            (f := fun r : ℝ ↦ (-(Real.exp (-Real.log r) : ℂ)) •
              f ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I)) ?_ (fun r hr ↦ ?_)
          · exact ContinuousOn.smul
              (((Complex.continuous_ofReal.comp
                (Real.continuous_exp.comp continuous_neg)).continuousOn.comp
                hlogc (fun _ _ ↦ Set.mem_univ _)).neg)
              (hf.continuousOn.comp
                ((Complex.continuous_ofReal.continuousOn.comp
                  hlogc (fun _ _ ↦ Set.mem_univ _)).add continuousOn_const)
                fun (r : ℝ) hr ↦ hrect _ ⟨Real.log_le_log hκ₁ hr.1,
                  Real.log_le_log (hκ₁.trans_le hr.1) hr.2⟩ Real.pi ⟨hpi, le_rfl⟩)
          · have hr0 : 0 < r := hκ₁.trans_le hr.1
            dsimp only [f]
            have hexp_inv : (Real.exp (-Real.log r) : ℂ) = (r : ℂ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log hr0, Complex.ofReal_inv]
            have hexp_r : -(Real.exp (Real.log r) : ℂ) = -(r : ℂ) := by rw [Real.exp_log hr0]
            rw [hexp_inv, hankel_exp_add_pi_mul_I, hexp_r, smul_smul]
            have hmul : -(r : ℂ)⁻¹ * -(r : ℂ) = 1 := by
              field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
            rw [hmul, one_smul]
        exact hc.mono him_sub)
    rw [Real.exp_log hκ₁, Real.exp_log hκ₂] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Function.comp_apply, f]
    rw [Real.log_exp, hankel_exp_add_pi_mul_I, ← Complex.coe_smul, smul_smul, mul_neg_one]
  have h_cov_lo :
      (∫ r in κ₁..κ₂, G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) =
        -(∫ u in Real.log κ₁..Real.log κ₂, f ((u : ℂ) - (Real.pi : ℂ) * Complex.I)) := by
    have hcov := intervalIntegral.integral_deriv_smul_comp'
      (f := Real.exp) (f' := Real.exp)
      (g := fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I))
      (a := Real.log κ₁) (b := Real.log κ₂)
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
      (by
        have hc : ContinuousOn (fun r : ℝ ↦ G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I))
            (Set.Icc κ₁ κ₂) := by
          refine ContinuousOn.congr
            (f := fun r : ℝ ↦ (-(Real.exp (-Real.log r) : ℂ)) •
              f ((Real.log r : ℂ) - Real.pi * Complex.I)) ?_ (fun r hr ↦ ?_)
          · exact ContinuousOn.smul
              (((Complex.continuous_ofReal.comp
                (Real.continuous_exp.comp continuous_neg)).continuousOn.comp
                hlogc (fun _ _ ↦ Set.mem_univ _)).neg)
              (hf.continuousOn.comp
                ((Complex.continuous_ofReal.continuousOn.comp
                  hlogc (fun _ _ ↦ Set.mem_univ _)).sub continuousOn_const)
                fun (r : ℝ) hr ↦ by
                  have hsub : (Real.log r : ℂ) - Real.pi * Complex.I =
                      (Real.log r : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I := by
                    push_cast; ring
                  rw [hsub]
                  exact hrect _ ⟨Real.log_le_log hκ₁ hr.1,
                    Real.log_le_log (hκ₁.trans_le hr.1) hr.2⟩ (-Real.pi) ⟨le_rfl, hpi⟩)
          · have hr0 : 0 < r := hκ₁.trans_le hr.1
            dsimp only [f]
            have hexp_inv : (Real.exp (-Real.log r) : ℂ) = (r : ℂ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log hr0, Complex.ofReal_inv]
            have hexp_r : -(Real.exp (Real.log r) : ℂ) = -(r : ℂ) := by rw [Real.exp_log hr0]
            rw [hexp_inv, hankel_exp_sub_pi_mul_I, hexp_r, smul_smul]
            have hmul : -(r : ℂ)⁻¹ * -(r : ℂ) = 1 := by
              field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
            rw [hmul, one_smul]
        exact hc.mono him_sub)
    rw [Real.exp_log hκ₁, Real.exp_log hκ₂] at hcov
    rw [← hcov, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Function.comp_apply, f]
    rw [Real.log_exp, hankel_exp_sub_pi_mul_I, ← Complex.coe_smul, neg_smul, neg_neg]
  have h_arc_eq : ∀ (κ : ℝ) (hκ : 0 < κ),
      (∫ φ in (-Real.pi)..Real.pi,
        (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
          G ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) =
      ∫ φ in (-Real.pi)..Real.pi, Complex.I • f ((Real.log κ : ℂ) + (φ : ℂ) * Complex.I) := by
    intro κ hκ
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [f]
    rw [mul_comm (φ : ℂ) Complex.I, hankel_exp_log_add_mul_I hκ φ, smul_smul, ← mul_assoc]
  have h_sub_rays :
      (∫ r in κ₁..κ₂, G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) +
        (∫ r in κ₁..κ₂, (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I)) =
      ∫ u in Real.log κ₁..Real.log κ₂,
        f ((u : ℂ) + (Real.pi : ℂ) * Complex.I) - f ((u : ℂ) - (Real.pi : ℂ) * Complex.I) := by
    rw [h_cov_lo, h_cov_hi, add_comm, ← sub_eq_add_neg]
    have hhi_int : IntervalIntegrable
        (fun u : ℝ ↦ f ((u : ℂ) + (Real.pi : ℂ) * Complex.I)) volume
        (Real.log κ₁) (Real.log κ₂) := by
      have hc : ContinuousOn (fun u : ℝ ↦ f ((u : ℂ) + (Real.pi : ℂ) * Complex.I))
          (Set.Icc (Real.log κ₁) (Real.log κ₂)) :=
        hf.continuousOn.comp (by fun_prop) fun u hu_mem ↦ hrect u hu_mem Real.pi ⟨hpi, le_rfl⟩
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu₁₂).mpr hc.integrableOn_Icc
    have hlo_int : IntervalIntegrable
        (fun u : ℝ ↦ f ((u : ℂ) - (Real.pi : ℂ) * Complex.I)) volume
        (Real.log κ₁) (Real.log κ₂) := by
      have hc : ContinuousOn (fun u : ℝ ↦ f ((u : ℂ) - (Real.pi : ℂ) * Complex.I))
          (Set.Icc (Real.log κ₁) (Real.log κ₂)) :=
        hf.continuousOn.comp (by fun_prop) fun u hu_mem ↦ by
          have hsub : (u : ℂ) - (Real.pi : ℂ) * Complex.I =
              (u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hsub]
          exact hrect u hu_mem (-Real.pi) ⟨le_rfl, hpi⟩
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu₁₂).mpr hc.integrableOn_Icc
    exact (intervalIntegral.integral_sub hhi_int hlo_int).symm
  rw [hankelBranchIntegral_def, hankelBranchIntegral_def, h_split_lo, h_split_hi,
    h_arc_eq κ₁ hκ₁, h_arc_eq κ₂ hκ₂]
  have h_step :
      ∫ φ in (-Real.pi)..Real.pi, Complex.I • f ((Real.log κ₂ : ℂ) + (φ : ℂ) * Complex.I) =
        (∫ r in κ₁..κ₂, G (-r : ℂ) ((Real.log r : ℂ) - Real.pi * Complex.I)) +
          (∫ r in κ₁..κ₂, (-1 : ℂ) • G (-r : ℂ) ((Real.log r : ℂ) + Real.pi * Complex.I)) +
          ∫ φ in (-Real.pi)..Real.pi, Complex.I • f ((Real.log κ₁ : ℂ) + (φ : ℂ) * Complex.I) := by
    rw [h_sub_rays, h_fub]; abel
  rw [h_step]; abel

end RadiusInvariance

/-! ### Hankel Gamma and logarithmic integer evaluations -/

section HankelGammaEvaluation

private lemma integrableOn_rpow_mul_exp_neg_mul_Ici {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (p : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ p * Real.exp (-a * r)) (Set.Ici κ) := by
  let N : ℕ := Nat.ceil (max p 0)
  have hpN : p ≤ (N : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hgam : IntegrableOn (fun r : ℝ ↦ r ^ ((N + 1 : ℝ) - 1) * Real.exp (-a * r)) (Set.Ioi 0) := by
    have h0 := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((N + 1 : ℝ) - 1)) 0 ha).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent (s := (N + 1 : ℝ)) (by positivity))
    refine IntegrableOn.congr_fun (h0.const_mul (a ^ (1 - (N + 1 : ℝ))))
      (fun r hr ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow ha.le hr.le, ← neg_mul]
    have hca : a ^ (1 - (N + 1 : ℝ)) * a ^ ((N + 1 : ℝ) - 1) = 1 := by
      rw [← Real.rpow_add ha, show (1 - (N + 1 : ℝ)) + ((N + 1 : ℝ) - 1) = 0 by ring,
        Real.rpow_zero]
    linear_combination Real.exp (-a * r) * r ^ ((N + 1 : ℝ) - 1) * hca
  have hgam_tail : IntegrableOn (fun r : ℝ ↦ r ^ ((N + 1 : ℝ) - 1) * Real.exp (-a * r))
      (Set.Ici (max κ 1)) :=
    hgam.mono_set (Ici_subset_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_right κ 1)))
  have h_meas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ p * Real.exp (-a * r))
      (volume.restrict (Set.Ici (max κ 1))) :=
    (ContinuousOn.mul (continuousOn_id.rpow_const fun _ hr ↦
      Or.inl (lt_of_lt_of_le zero_lt_one ((le_max_right κ 1).trans hr)).ne')
      (Real.continuous_exp.comp (continuous_const.mul
        continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ici
  have h_tail : IntegrableOn (fun r : ℝ ↦ r ^ p * Real.exp (-a * r)) (Set.Ici (max κ 1)) := by
    refine hgam_tail.mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hr1 : 1 ≤ r := (le_max_right κ 1).trans hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.exp_pos _).le),
      show (N + 1 : ℝ) - 1 = (N : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr1 hpN)
      (Real.exp_pos _).le
  have h_mid : IntervalIntegrable (fun r : ℝ ↦ r ^ p * Real.exp (-a * r)) volume κ (max κ 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (le_max_left κ 1)]
    exact (continuousOn_id.rpow_const fun (r : ℝ) (hr : r ∈ Set.Icc κ (max κ 1)) ↦
      Or.inl (hκ.trans_le hr.1).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact (split_Ici_of_le (le_max_left κ 1) h_mid h_tail).1

private lemma integrableOn_cpow_mul_exp_neg_mul_Ici {κ : ℝ} (hκ : 0 < κ) {a : ℂ}
    (ha : 0 < a.re) (s : ℂ) :
    IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) * Complex.exp (-a * (r : ℂ))) (Set.Ici κ) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) * Complex.exp (-a * (r : ℂ)))
      (Set.Ici κ) :=
    (Complex.continuous_ofReal.continuousOn.cpow_const fun _ hr ↦
      ofReal_mem_slitPlane.mpr (hκ.trans_le hr)).mul (by fun_prop)
  refine (integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha (s.re - 1)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
  have hr0 : 0 < r := hκ.trans_le hr
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.norm_exp,
    show (-a * (r : ℂ)).re = -a.re * r by simp, sub_re, one_re]

private lemma exp_mul_log_sub_pi_I {r : ℝ} (hr : 0 < r) (s : ℂ) :
    Complex.exp ((s - 1) * ((Real.log r : ℂ) - Real.pi * Complex.I)) =
      -(r : ℂ) ^ (s - 1) * Complex.exp (-(Complex.I * Real.pi * s)) := by
  have hcpow : (r : ℂ) ^ (s - 1) = Complex.exp ((Real.log r : ℂ) * (s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le]
  rw [mul_sub, Complex.exp_sub, mul_comm (s - 1), ← hcpow,
    show (s - 1) * ((Real.pi : ℂ) * Complex.I) =
      Complex.I * (Real.pi : ℂ) * s - (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, div_neg, div_eq_mul_inv,
    ← Complex.exp_neg]
  ring

private lemma exp_mul_log_add_pi_I {r : ℝ} (hr : 0 < r) (s : ℂ) :
    Complex.exp ((s - 1) * ((Real.log r : ℂ) + Real.pi * Complex.I)) =
      -(r : ℂ) ^ (s - 1) * Complex.exp (Complex.I * Real.pi * s) := by
  have hcpow : (r : ℂ) ^ (s - 1) = Complex.exp ((Real.log r : ℂ) * (s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le]
  rw [mul_add, Complex.exp_add, mul_comm (s - 1), ← hcpow,
    show (s - 1) * ((Real.pi : ℂ) * Complex.I) =
      Complex.I * (Real.pi : ℂ) * s - (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  ring

private lemma exp_I_mul_sub_exp_neg_I_mul' (w : ℂ) :
    Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w)) =
      2 * Complex.I * Complex.sin w := by
  rw [Complex.sin, show -w * Complex.I = -(Complex.I * w) by ring,
    show w * Complex.I = Complex.I * w by ring]
  linear_combination
    -(Complex.exp (-(Complex.I * w)) - Complex.exp (Complex.I * w)) * Complex.I_mul_I

/-- Integrability of $t^{s - 1} e^{a t}$ along the branch-cut Hankel contour $\mathcal{H}(\kappa)$
for every $\kappa > 0$, $a \in \mathbb{C}$ with $\mathrm{Re}(a) > 0$, and $s \in \mathbb{C}$. -/
theorem isHankelBranchIntegrable_cpow_mul_exp {κ : ℝ} (hκ : 0 < κ) {a : ℂ} (ha : 0 < a.re)
    (s : ℂ) :
    IsHankelBranchIntegrable κ
      (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint := integrableOn_cpow_mul_exp_neg_mul_Ici hκ ha s
  refine ⟨?_, ?_, ?_⟩
  · refine IntegrableOn.congr_fun (hint.mul_const (-Complex.exp (-(Complex.I * Real.pi * s))))
      (fun r hr ↦ ?_) measurableSet_Ici
    have hr0 : 0 < r := hκ.trans_le hr
    dsimp only; rw [exp_mul_log_sub_pi_I hr0 s, show a * (-r : ℂ) = -a * (r : ℂ) by ring]; ring
  · refine (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr ?_
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  · refine IntegrableOn.congr_fun (hint.mul_const (Complex.exp (Complex.I * Real.pi * s)))
      (fun r hr ↦ ?_) measurableSet_Ici
    have hr0 : 0 < r := hκ.trans_le hr
    dsimp only; rw [exp_mul_log_add_pi_I hr0 s, show a * (-r : ℂ) = -a * (r : ℂ) by ring]; ring

private lemma hankelBranchIntegral_cpow_mul_exp_eq_sin_add_arc {κ : ℝ} (hκ : 0 < κ) {a : ℂ}
    (ha : 0 < a.re) (s : ℂ) :
    hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t)) =
      2 * Complex.I * Complex.sin (Real.pi * s) *
          (∫ r in Set.Ici κ, (r : ℂ) ^ (s - 1) * Complex.exp (-a * (r : ℂ))) +
        Complex.I * (κ : ℂ) ^ s *
          ∫ φ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * s * (φ : ℂ)) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
  have hG := isHankelBranchIntegrable_cpow_mul_exp hκ ha s
  rw [hankelBranchIntegral_def, add_right_comm, ← integral_add hG.1 hG.2.2]
  have h_rays :
      (∫ r in Set.Ici κ,
          Complex.exp ((s - 1) * ((Real.log r : ℂ) - Real.pi * Complex.I)) *
            Complex.exp (a * (-r : ℂ)) +
          (-1 : ℂ) • (Complex.exp ((s - 1) * ((Real.log r : ℂ) + Real.pi * Complex.I)) *
            Complex.exp (a * (-r : ℂ)))) =
        2 * Complex.I * Complex.sin (Real.pi * s) *
          ∫ r in Set.Ici κ, (r : ℂ) ^ (s - 1) * Complex.exp (-a * (r : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
    have hr0 : 0 < r := hκ.trans_le hr
    rw [exp_mul_log_sub_pi_I hr0 s, exp_mul_log_add_pi_I hr0 s,
      show a * (-r : ℂ) = -a * (r : ℂ) by ring, smul_eq_mul]
    have hsin : Complex.exp (Complex.I * Real.pi * s) -
        Complex.exp (-(Complex.I * Real.pi * s)) =
        2 * Complex.I * Complex.sin (Real.pi * s) := by
      simpa [mul_assoc, mul_comm (Real.pi : ℂ) s] using exp_I_mul_sub_exp_neg_I_mul' (Real.pi * s)
    rw [← hsin]; ring
  have h_arc :
      (∫ φ in (-Real.pi)..Real.pi,
          (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
            (Complex.exp ((s - 1) * ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) *
              Complex.exp (a * ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))))) =
        Complex.I * (κ : ℂ) ^ s *
          ∫ φ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * s * (φ : ℂ)) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hκ_cpow : (κ : ℂ) * Complex.exp ((s - 1) * (Real.log κ : ℂ)) = (κ : ℂ) ^ s := by
      have hκe : (κ : ℂ) = Complex.exp (Real.log κ : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hκ]
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hκ.ne'), ← Complex.ofReal_log hκ.le]
      nth_rw 1 [hκe]; rw [← Complex.exp_add]; congr 1; ring
    rw [smul_eq_mul, mul_add (s - 1), Complex.exp_add]
    calc (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (Complex.exp ((s - 1) * (Real.log κ : ℂ)) *
            Complex.exp ((s - 1) * (Complex.I * (φ : ℂ))) *
            Complex.exp (a * ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))))
        = Complex.I * ((κ : ℂ) * Complex.exp ((s - 1) * (Real.log κ : ℂ))) *
            ((Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp ((s - 1) * (Complex.I * (φ : ℂ)))) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) := by
          rw [mul_assoc a (κ : ℂ)]; ring
      _ = Complex.I * (κ : ℂ) ^ s *
            (Complex.exp (Complex.I * s * (φ : ℂ)) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) := by
          rw [hκ_cpow, ← Complex.exp_add, show Complex.I * (φ : ℂ) +
            (s - 1) * (Complex.I * (φ : ℂ)) = Complex.I * s * (φ : ℂ) by ring]
  rw [h_rays, h_arc]

private lemma differentiable_hankelRay_cpow {κ : ℝ} (hκ : 0 < κ) {a : ℂ} (ha : 0 < a.re) :
    Differentiable ℂ
      (fun s : ℂ ↦ ∫ r in Set.Ici κ, (r : ℂ) ^ (s - 1) * Complex.exp (-a * (r : ℂ))) := by
  intro s₀
  let A : ℝ := |s₀.re - 1| + 1
  let F : ℂ → ℝ → ℂ := fun s r ↦ (r : ℂ) ^ (s - 1) * Complex.exp (-a * (r : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s r ↦ (Real.log r : ℂ) * F s r
  let bound : ℝ → ℝ := fun r ↦ Real.exp (-a.re * r) * (|Real.log κ| + r) * (r ^ (-A) + r ^ A)
  have hb_int : IntegrableOn bound (Set.Ici κ) := by
    have h1 := (integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha (-A)).const_mul |Real.log κ|
    have h2 := (integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha A).const_mul |Real.log κ|
    have h3 := integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha (1 - A)
    have h4 := integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha (1 + A)
    refine IntegrableOn.congr_fun (((h1.add h2).add h3).add h4) (fun r hr ↦ ?_) measurableSet_Ici
    have hr0 : 0 < r := hκ.trans_le hr
    have hp1 : r ^ (1 - A) = r * r ^ (-A) := by
      rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one]
    have hp2 : r ^ (1 + A) = r * r ^ A := by rw [Real.rpow_add hr0, Real.rpow_one]
    dsimp only [bound, Pi.add_apply]; rw [hp1, hp2]; ring
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ici κ)) :=
    ((Complex.continuous_ofReal.continuousOn.comp
      (Real.continuousOn_log.mono fun _ hr ↦ (hκ.trans_le hr).ne')
      (fun _ _ ↦ Set.mem_univ _)).mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ hr ↦
        ofReal_mem_slitPlane.mpr (hκ.trans_le hr)).mul
        (by fun_prop))).aestronglyMeasurable measurableSet_Ici
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ hr ↦
        ofReal_mem_slitPlane.mpr (hκ.trans_le hr)).mul
        (by fun_prop)).aestronglyMeasurable measurableSet_Ici)
    (integrableOn_cpow_mul_exp_neg_mul_Ici hκ ha s₀) hF'_meas ?_ hb_int ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr s hs
    have hr0 : 0 < r := hκ.trans_le hr
    have hs_dist : |(s.re - 1) - (s₀.re - 1)| ≤ 1 := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [sub_re] using abs_re_le_norm (s - s₀)
      simpa [sub_sub_sub_cancel_right] using
        h1.trans (dist_eq_norm s s₀ ▸ (Metric.mem_ball.mp hs).le)
    have hlog : |Real.log r| ≤ |Real.log κ| + r := by
      rcases le_or_gt r 1 with hr1 | hr1
      · have hlt := Real.log_nonpos hr0.le hr1
        have hlkr := Real.log_le_log hκ hr
        rw [abs_of_nonpos hlt, abs_of_nonpos (hlkr.trans hlt)]; linarith
      · rw [abs_of_nonneg (Real.log_nonneg hr1.le)]
        linarith [Real.log_le_sub_one_of_pos hr0, abs_nonneg (Real.log κ)]
    have hrpow : r ^ (s.re - 1) ≤ r ^ (-A) + r ^ A := by
      rcases le_or_gt r 1 with hr1 | hr1
      · refine le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ?_)
          (Real.rpow_nonneg hr0.le A)
        dsimp only [A]; linarith [abs_le.mp hs_dist, le_abs_self (s₀.re - 1),
          neg_le_abs (s₀.re - 1)]
      · refine le_add_of_nonneg_of_le (Real.rpow_nonneg hr0.le (-A))
          (Real.rpow_le_rpow_of_exponent_le hr1.le ?_)
        dsimp only [A]; linarith [abs_le.mp hs_dist, le_abs_self (s₀.re - 1),
          neg_le_abs (s₀.re - 1)]
    dsimp only [F', F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hr0, sub_re, one_re, Complex.norm_exp,
      show (-a * (r : ℂ)).re = -a.re * r by simp]
    calc |Real.log r| * (r ^ (s.re - 1) * Real.exp (-a.re * r))
        = Real.exp (-a.re * r) * |Real.log r| * r ^ (s.re - 1) := by ring
      _ ≤ Real.exp (-a.re * r) * (|Real.log κ| + r) * (r ^ (-A) + r ^ A) := by gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr s _
    have hr0 : 0 < r := hκ.trans_le hr
    have hd1 := ((hasStrictDerivAt_const_cpow (Or.inl (ofReal_ne_zero.mpr hr0.ne'))).hasDerivAt.comp
      s ((hasDerivAt_id s).sub_const 1))
    rw [← Complex.ofReal_log hr0.le] at hd1
    exact (hd1.mul_const (Complex.exp (-a * (r : ℂ)))).congr_deriv
      (by dsimp only [F', F]; simp; ring)

private lemma differentiable_hankelArc_cpow (κ : ℝ) (a : ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ φ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * s * (φ : ℂ)) *
        Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s φ ↦
    Complex.exp (Complex.I * s * (φ : ℂ)) *
      Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun s φ ↦ (Complex.I * (φ : ℂ)) * F s φ
  let B : ℝ := Real.pi * Real.exp ((‖s₀‖ + 1) * Real.pi + ‖a‖ * |κ|)
  have hcontF : ∀ s : ℂ, Continuous (F s) := fun _ ↦ by dsimp only [F]; fun_prop
  have hcontF' : Continuous (F' s₀) := by dsimp only [F', F]; fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ (hcontF s).aestronglyMeasurable)
    ((hcontF s₀).intervalIntegrable (-Real.pi) Real.pi) hcontF'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2.differentiableAt
  · refine Eventually.of_forall fun φ hφ s hs ↦ ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hφ
    have hφ_abs : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
    have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have hsub := norm_sub_le s s₀
      linarith [dist_eq_norm s s₀ ▸ (Metric.mem_ball.mp hs).le, show ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ by
        simpa [sub_add_cancel] using norm_add_le (s - s₀) s₀]
    have hF_le : ‖F s φ‖ ≤ Real.exp ((‖s₀‖ + 1) * Real.pi + ‖a‖ * |κ|) := by
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
      · refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hs_norm hφ_abs (abs_nonneg φ) (by positivity)
      · refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp only [F', B]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  · refine Eventually.of_forall fun φ _ s _ ↦ ?_
    have hd_lin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (φ : ℂ)) (Complex.I * (φ : ℂ)) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id s).const_mul Complex.I).mul_const (φ : ℂ)
    exact ((hd_lin.cexp).mul_const _).congr_deriv (by dsimp only [F', F]; ring)

private lemma differentiable_hankelBranch_cpow {κ : ℝ} (hκ : 0 < κ) {a : ℂ} (ha : 0 < a.re) :
    Differentiable ℂ (fun s : ℂ ↦
      hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t))) := by
  rw [funext (hankelBranchIntegral_cpow_mul_exp_eq_sin_add_arc hκ ha)]
  have hsin : Differentiable ℂ (fun s : ℂ ↦ 2 * Complex.I * Complex.sin (Real.pi * s)) :=
    ((differentiable_id.const_mul (Real.pi : ℂ)).csin).const_mul (2 * Complex.I)
  have hκp : Differentiable ℂ (fun s : ℂ ↦ Complex.I * (κ : ℂ) ^ s) :=
    (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hκ.ne'))).const_mul Complex.I
  exact (hsin.mul (differentiable_hankelRay_cpow hκ ha)).add
    (hκp.mul (differentiable_hankelArc_cpow κ a))

private lemma hankelBranchIntegral_cpow_mul_exp_of_re_Ioo {κ : ℝ} (hκ : 0 < κ) {a s : ℂ}
    (ha : 0 < a.re) (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t)) =
      2 * Real.pi * Complex.I * a ^ (-s) * (Complex.Gamma (1 - s))⁻¹ := by
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have h_inv : ∀ κ' : ℝ, 0 < κ' → κ' ≤ κ →
      hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t)) =
        hankelBranchIntegral κ' (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t)) :=
    fun κ' hκ' hle ↦ (hankelBranchIntegral_eq_of_differentiableOn isOpen_univ
      (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp w *
        (Complex.exp ((s - 1) * w) * Complex.exp (a * Complex.exp w))) Set.univ)
      hκ' hle (fun _ _ _ _ ↦ trivial)
      (isHankelBranchIntegrable_cpow_mul_exp hκ ha s)).symm
  let g : ℝ → ℂ := fun r ↦ (r : ℂ) ^ (s - 1) * Complex.exp (-a * (r : ℂ))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ hr ↦
        ofReal_mem_slitPlane.mpr hr).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs₀ ha).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    dsimp only [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, sub_re, one_re, Complex.norm_exp,
      show (-a * (r : ℂ)).re = -a.re * r by simp]
    exact le_of_eq (by rw [neg_mul])
  have h_ray_lim : Tendsto (fun κ' : ℝ ↦ ∫ r in Set.Ici κ', g r)
      (𝓝[>] 0) (𝓝 (∫ r in Set.Ioi (0 : ℝ), g r)) := by
    have h_ind : (fun κ' : ℝ ↦ ∫ r in Set.Ici κ', g r) =ᶠ[𝓝[>] 0]
        fun κ' : ℝ ↦ ∫ r in Set.Ioi (0 : ℝ), (Set.Ici κ').indicator g r := by
      filter_upwards [self_mem_nhdsWithin] with κ' hκ'
      rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hκ')]
    refine Tendsto.congr' h_ind.symm
      (tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖g r‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun r ↦ norm_indicator_le_norm_self g r)
        hg_int.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with κ' hκ'
    exact (indicator_of_mem hκ'.le g).symm
  have h_arc_lim : Tendsto (fun κ' : ℝ ↦ Complex.I * (κ' : ℂ) ^ s *
      ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * s * (φ : ℂ)) *
          Complex.exp (a * (κ' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun κ' : ℝ ↦ κ' ^ s.re) (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hs₀)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with κ' hκ'
        dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hκ', mul_comm])
    let M : ℝ := 2 * Real.pi * Real.exp (‖s‖ * Real.pi + ‖a‖)
    refine squeeze_zero_norm' ?_ (by simpa using hrpow.mul_const M)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ' ⟨hκ'0, hκ'1⟩
    have hbd : ‖∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * s * (φ : ℂ)) *
          Complex.exp (a * (κ' : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤ M := by
      have hconst : ‖∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * s * (φ : ℂ)) *
            Complex.exp (a * (κ' : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
          Real.exp (‖s‖ * Real.pi + ‖a‖) * |Real.pi - -Real.pi| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ ?_
      · rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)] at hconst
        exact hconst.trans_eq (by dsimp only [M]; ring)
      · rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hφ
        have hφ_abs : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
        · refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hφ_abs (norm_nonneg s)
        · refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ'0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          nlinarith [norm_nonneg a]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hκ'0]
    exact mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hκ'0.le _)
  have h_comb := ((h_ray_lim.const_mul (2 * Complex.I * Complex.sin (Real.pi * s))).add
    h_arc_lim).trans_eq (by rw [add_zero])
  have h_lhs :
      hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t)) =
        2 * Complex.I * Complex.sin (Real.pi * s) * ∫ r in Set.Ioi (0 : ℝ), g r := by
    let F_lim : ℝ → ℂ := fun κ' ↦
      hankelBranchIntegral κ' (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t))
    refine tendsto_nhds_unique (Tendsto.congr' (f₂ := F_lim) ?_ tendsto_const_nhds)
      (Tendsto.congr' (f₂ := F_lim) ?_ h_comb)
    · filter_upwards [Ioo_mem_nhdsGT hκ] with κ' ⟨hκ'0, hκ'κ⟩
      exact h_inv κ' hκ'0 hκ'κ.le
    · filter_upwards [self_mem_nhdsWithin] with κ' hκ'
      exact (hankelBranchIntegral_cpow_mul_exp_eq_sin_add_arc hκ' ha s).symm
  have h_lap : ∫ r in Set.Ioi (0 : ℝ), g r = a ^ (-s) * Complex.Gamma s := by
    simpa [g, neg_mul, mul_comm] using
      Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs₀ ha
  have h_not_int : ∀ k : ℤ, s ≠ k := fun k hk ↦ by
    have hre := congrArg Complex.re hk; simp only [intCast_re] at hre
    rcases show k ≤ 0 ∨ 1 ≤ k by omega with h0 | h1
    · exact absurd hre (ne_of_gt (lt_of_le_of_lt (by exact_mod_cast h0) hs₀))
    · exact absurd hre (ne_of_lt (lt_of_lt_of_le hs₁ (by exact_mod_cast h1)))
  have hsin_ne : Complex.sin (Real.pi * s) ≠ 0 := by
    intro h0; obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    exact h_not_int k (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by linear_combination hk))
  have hG_ne : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
    have hre := congrArg Complex.re hn; simp only [sub_re, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrefl : Complex.Gamma s * Complex.Gamma (1 - s) = Real.pi / Complex.sin (Real.pi * s) := by
    simpa [mul_comm s (Real.pi : ℂ)] using Complex.Gamma_mul_Gamma_one_sub s
  rw [h_lhs, h_lap]
  have h2 : Complex.sin (Real.pi * s) * Complex.Gamma s * Complex.Gamma (1 - s) = Real.pi := by
    rw [mul_assoc, hrefl, mul_div_cancel₀ _ hsin_ne]
  have h_rel : 2 * Complex.I * Complex.sin (Real.pi * s) * Complex.Gamma s =
      2 * (Real.pi : ℂ) * Complex.I * (Complex.Gamma (1 - s))⁻¹ := by
    rw [← mul_inv_cancel_right₀ hG_ne (2 * Complex.I * Complex.sin (Real.pi * s) * Complex.Gamma s)]
    rw [show 2 * Complex.I * Complex.sin (Real.pi * s) * Complex.Gamma s * Complex.Gamma (1 - s) =
      2 * Complex.I * (Complex.sin (Real.pi * s) * Complex.Gamma s * Complex.Gamma (1 - s)) by ring,
      h2]; ring
  calc 2 * Complex.I * Complex.sin (Real.pi * s) * (a ^ (-s) * Complex.Gamma s)
      = (2 * Complex.I * Complex.sin (Real.pi * s) * Complex.Gamma s) * a ^ (-s) := by ring
    _ = 2 * Real.pi * Complex.I * a ^ (-s) * (Complex.Gamma (1 - s))⁻¹ := by rw [h_rel]; ring

/-- **Hankel contour representation of $a^{-s} / \Gamma(1 - s)$**: for every $\kappa > 0$,
$a \in \mathbb{C}$ with $\mathrm{Re}(a) > 0$, and $s \in \mathbb{C}$,
$$\int_{\mathcal{H}(\kappa)} t^{s - 1} e^{a t}\,dt =
  \frac{2\pi i}{\Gamma(1 - s)\, a^s},$$
where $t^{s - 1} = \exp((s - 1)\,\mathrm{Log}\,t)$ uses the branch coordinate on
$\mathcal{H}(\kappa)$. -/
theorem hankelBranchIntegral_cpow_mul_exp {κ : ℝ} (hκ : 0 < κ) {a : ℂ} (ha : 0 < a.re)
    (s : ℂ) :
    hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (a * t)) =
      2 * Real.pi * Complex.I * a ^ (-s) * (Complex.Gamma (1 - s))⁻¹ := by
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  let f : ℂ → ℂ := fun z ↦
    hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((z - 1) * w) * Complex.exp (a * t))
  let g : ℂ → ℂ := fun z ↦ 2 * Real.pi * Complex.I * a ^ (-z) * (Complex.Gamma (1 - z))⁻¹
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      (differentiable_hankelBranch_cpow hκ ha).differentiableOn
  have hg_diff : Differentiable ℂ g :=
    ((differentiable_neg.const_cpow (Or.inl ha0)).const_mul (2 * Real.pi * Complex.I)).mul
      (Complex.differentiable_one_div_Gamma.comp ((differentiable_const 1).sub differentiable_id))
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hg_diff.differentiableOn
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : f =ᶠ[𝓝 (1 / 2 : ℂ)] g := by
    filter_upwards [hopen.mem_nhds (by norm_num : (1 / 2 : ℂ) ∈ _)] with z ⟨hz0, hz1⟩
    exact hankelBranchIntegral_cpow_mul_exp_of_re_Ioo hκ ha hz0 hz1
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg isPreconnected_univ (mem_univ _)
    hev (mem_univ s)

/-- Normalized reciprocal Gamma Hankel contour integral at $a = 1$: for all $\kappa > 0$ and
$s \in \mathbb{C}$,
$\frac{1}{2\pi i} \int_{\mathcal{H}(\kappa)} t^{s - 1} e^t\,dt = \frac{1}{\Gamma(1 - s)}$. -/
theorem hankelBranchIntegral_cpow_mul_exp_one {κ : ℝ} (hκ : 0 < κ) (s : ℂ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp t) =
      (Complex.Gamma (1 - s))⁻¹ := by
  have h := hankelBranchIntegral_cpow_mul_exp hκ (by norm_num : (0 : ℝ) < (1 : ℂ).re) s
  simp only [one_mul, Complex.one_cpow, mul_one] at h
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [h, ← mul_assoc (2 * (Real.pi : ℂ) * Complex.I)⁻¹, inv_mul_cancel₀ h2pi, one_mul]

private lemma integrableOn_log_mul_rpow_mul_exp_neg_Ici {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (p : ℝ) :
    IntegrableOn (fun r : ℝ ↦ |Real.log r| * r ^ p * Real.exp (-a * r)) (Set.Ici κ) := by
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha p).const_mul |Real.log κ|
  have h2 := integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha (p + 1)
  have h_meas : AEStronglyMeasurable (fun r : ℝ ↦ |Real.log r| * r ^ p * Real.exp (-a * r))
      (volume.restrict (Set.Ici κ)) :=
    ((ContinuousOn.mul
      ((Real.continuousOn_log.mono fun _ hr ↦ (hκ.trans_le hr).ne').abs)
      (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (hκ.trans_le hr).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul
        continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ici
  refine (h1.add h2).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
  have hr0 : 0 < r := hκ.trans_le hr
  have hlog : |Real.log r| ≤ |Real.log κ| + r := by
    rcases le_or_gt r 1 with hr1 | hr1
    · have hlt := Real.log_nonpos hr0.le hr1
      have hkr := Real.log_le_log hκ hr
      rw [abs_of_nonpos hlt, abs_of_nonpos (hkr.trans hlt)]; linarith
    · rw [abs_of_nonneg (Real.log_nonneg hr1.le)]
      linarith [Real.log_le_sub_one_of_pos hr0, abs_nonneg (Real.log κ)]
  have hp1 : r ^ (p + 1) = r * r ^ p := by rw [Real.rpow_add hr0, Real.rpow_one, mul_comm]
  rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
  calc |Real.log r| * r ^ p * Real.exp (-a * r)
      ≤ (|Real.log κ| + r) * r ^ p * Real.exp (-a * r) := by gcongr
    _ = |Real.log κ| * (r ^ p * Real.exp (-a * r)) + r ^ (p + 1) * Real.exp (-a * r) := by
        rw [hp1]; ring

/-- Integrability of $t^{m - 1} (\mathrm{Log}\,t) e^{a t}$ along $\mathcal{H}(\kappa)$ for every
$m \in \mathbb{N}$, $\mathrm{Re}(a) > 0$, and $\kappa > 0$. -/
theorem isHankelBranchIntegrable_cpow_mul_exp_log {κ : ℝ} (hκ : 0 < κ) {a : ℂ} (ha : 0 < a.re)
    (m : ℕ) :
    IsHankelBranchIntegrable κ
      (fun t w : ℂ ↦ Complex.exp (((m : ℂ) - 1) * w) * Complex.exp (a * t) * w) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hdom := (integrableOn_log_mul_rpow_mul_exp_neg_Ici hκ ha ((m : ℝ) - 1)).add
    ((integrableOn_rpow_mul_exp_neg_mul_Ici hκ ha ((m : ℝ) - 1)).const_mul Real.pi)
  have h_ray_int : ∀ σ : ℝ, |σ| = Real.pi →
      IntegrableOn (fun r : ℝ ↦
        Complex.exp (((m : ℂ) - 1) * ((Real.log r : ℂ) + (σ : ℂ) * Complex.I)) *
          Complex.exp (a * (-r : ℂ)) * ((Real.log r : ℂ) + (σ : ℂ) * Complex.I))
        (Set.Ici κ) := by
    intro σ hσ
    have hcont : ContinuousOn (fun r : ℝ ↦
        Complex.exp (((m : ℂ) - 1) * ((Real.log r : ℂ) + (σ : ℂ) * Complex.I)) *
          Complex.exp (a * (-r : ℂ)) * ((Real.log r : ℂ) + (σ : ℂ) * Complex.I))
        (Set.Ici κ) := by
      have hlogc : ContinuousOn (fun r : ℝ ↦ (Real.log r : ℂ) + (σ : ℂ) * Complex.I)
          (Set.Ici κ) :=
        (Complex.continuous_ofReal.continuousOn.comp
          (Real.continuousOn_log.mono fun _ hr ↦ (hκ.trans_le hr).ne')
          (fun _ _ ↦ Set.mem_univ _)).add continuousOn_const
      exact ((ContinuousOn.cexp (continuousOn_const.mul hlogc)).mul (by fun_prop)).mul hlogc
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hr0 : 0 < r := hκ.trans_le hr
    have hexp :
        ‖Complex.exp (((m : ℂ) - 1) * ((Real.log r : ℂ) + (σ : ℂ) * Complex.I))‖ =
          r ^ ((m : ℝ) - 1) := by
      rw [Complex.norm_exp, mul_add, add_re]
      have hre1 : (((m : ℂ) - 1) * (Real.log r : ℂ)).re = ((m : ℝ) - 1) * Real.log r := by simp
      have hre2 : (((m : ℂ) - 1) * ((σ : ℂ) * Complex.I)).re = 0 := by simp
      rw [hre1, hre2, add_zero, mul_comm ((m : ℝ) - 1), ← Real.rpow_def_of_pos hr0]
    have haexp : ‖Complex.exp (a * (-r : ℂ))‖ = Real.exp (-a.re * r) := by
      rw [Complex.norm_exp, show (a * (-r : ℂ)).re = -a.re * r by simp]
    have hlogbd : ‖(Real.log r : ℂ) + (σ : ℂ) * Complex.I‖ ≤ |Real.log r| + Real.pi :=
      (norm_add_le _ _).trans (by simp [Complex.norm_real, hσ])
    rw [norm_mul, norm_mul, hexp, haexp]
    calc r ^ ((m : ℝ) - 1) * Real.exp (-a.re * r) * ‖(Real.log r : ℂ) + (σ : ℂ) * Complex.I‖
        ≤ r ^ ((m : ℝ) - 1) * Real.exp (-a.re * r) * (|Real.log r| + Real.pi) := by gcongr
      _ = |Real.log r| * r ^ ((m : ℝ) - 1) * Real.exp (-a.re * r) +
            Real.pi * (r ^ ((m : ℝ) - 1) * Real.exp (-a.re * r)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · refine (h_ray_int (-Real.pi) (by simp [abs_of_pos Real.pi_pos])).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ici
    dsimp only; push_cast; ring_nf
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  · exact (h_ray_int Real.pi (by simp [abs_of_pos Real.pi_pos])).smul (-1 : ℂ)

private lemma exp_sub_one_mul_pi_I {m : ℕ} (hm : 1 ≤ m) :
    Complex.exp (((m : ℂ) - 1) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ (m - 1) ∧
      Complex.exp (((m : ℂ) - 1) * -(Real.pi * Complex.I)) = (-1 : ℂ) ^ (m - 1) := by
  have hm1 : (m : ℂ) - 1 = ((m - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hm, Nat.cast_one]
  refine ⟨by rw [hm1, exp_natCast_mul, Complex.exp_pi_mul_I], ?_⟩
  rw [hm1, mul_neg, Complex.exp_neg, exp_natCast_mul, Complex.exp_pi_mul_I, ← inv_pow,
    inv_neg, inv_one]

private lemma hankelBranchIntegral_cpow_mul_exp_log_eq_ray_add_arc {κ : ℝ} (hκ : 0 < κ) {a : ℂ}
    (ha : 0 < a.re) {m : ℕ} (hm : 1 ≤ m) :
    hankelBranchIntegral κ
        (fun t w : ℂ ↦ Complex.exp (((m : ℂ) - 1) * w) * Complex.exp (a * t) * w) =
      2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) ^ m *
          (∫ r in Set.Ici κ, (r : ℂ) ^ ((m : ℂ) - 1) * Complex.exp (-a * (r : ℂ))) +
        Complex.I * (κ : ℂ) ^ (m : ℂ) *
          ∫ φ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)) := by
  have hG := isHankelBranchIntegrable_cpow_mul_exp_log hκ ha m
  rw [hankelBranchIntegral_def, add_right_comm, ← integral_add hG.1 hG.2.2]
  obtain ⟨hexp_p, hexp_m⟩ := exp_sub_one_mul_pi_I hm
  have hm_pow : (-1 : ℂ) ^ m = (-1 : ℂ) * (-1 : ℂ) ^ (m - 1) := by
    nth_rw 1 [show m = (m - 1) + 1 by omega, pow_succ']
  have h_rays :
      (∫ r in Set.Ici κ,
          Complex.exp (((m : ℂ) - 1) * ((Real.log r : ℂ) - Real.pi * Complex.I)) *
              Complex.exp (a * (-r : ℂ)) * ((Real.log r : ℂ) - Real.pi * Complex.I) +
            (-1 : ℂ) •
              (Complex.exp (((m : ℂ) - 1) * ((Real.log r : ℂ) + Real.pi * Complex.I)) *
                Complex.exp (a * (-r : ℂ)) * ((Real.log r : ℂ) + Real.pi * Complex.I))) =
        2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) ^ m *
          ∫ r in Set.Ici κ, (r : ℂ) ^ ((m : ℂ) - 1) * Complex.exp (-a * (r : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
    have hr0 : 0 < r := hκ.trans_le hr
    have hcpow : (r : ℂ) ^ ((m : ℂ) - 1) =
        Complex.exp (((m : ℂ) - 1) * (Real.log r : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr0.ne'), ← Complex.ofReal_log hr0.le,
        mul_comm]
    have hsub :
        Complex.exp (((m : ℂ) - 1) * ((Real.log r : ℂ) - Real.pi * Complex.I)) =
          (r : ℂ) ^ ((m : ℂ) - 1) * (-1 : ℂ) ^ (m - 1) := by
      rw [mul_sub, sub_eq_add_neg, ← mul_neg, Complex.exp_add, ← hcpow, hexp_m]
    have hadd :
        Complex.exp (((m : ℂ) - 1) * ((Real.log r : ℂ) + Real.pi * Complex.I)) =
          (r : ℂ) ^ ((m : ℂ) - 1) * (-1 : ℂ) ^ (m - 1) := by
      rw [mul_add, Complex.exp_add, ← hcpow, hexp_p]
    rw [hsub, hadd, show a * (-r : ℂ) = -a * (r : ℂ) by ring, smul_eq_mul, hm_pow]; ring
  have h_arc :
      (∫ φ in (-Real.pi)..Real.pi,
          (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) •
            (Complex.exp (((m : ℂ) - 1) * ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) *
              Complex.exp (a * ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))) =
        Complex.I * (κ : ℂ) ^ (m : ℂ) *
          ∫ φ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hκ_cpow :
        (κ : ℂ) * Complex.exp (((m : ℂ) - 1) * (Real.log κ : ℂ)) = (κ : ℂ) ^ (m : ℂ) := by
      have hκe : (κ : ℂ) = Complex.exp (Real.log κ : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hκ]
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hκ.ne'), ← Complex.ofReal_log hκ.le]
      nth_rw 1 [hκe]; rw [← Complex.exp_add]; congr 1; ring
    rw [smul_eq_mul, mul_add ((m : ℂ) - 1), Complex.exp_add]
    calc (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (Complex.exp (((m : ℂ) - 1) * (Real.log κ : ℂ)) *
            Complex.exp (((m : ℂ) - 1) * (Complex.I * (φ : ℂ))) *
            Complex.exp (a * ((κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
            ((Real.log κ : ℂ) + Complex.I * (φ : ℂ)))
        = Complex.I * ((κ : ℂ) * Complex.exp (((m : ℂ) - 1) * (Real.log κ : ℂ))) *
            ((Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp (((m : ℂ) - 1) * (Complex.I * (φ : ℂ)))) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) := by
          rw [mul_assoc a (κ : ℂ)]; ring
      _ = Complex.I * (κ : ℂ) ^ (m : ℂ) *
            (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
              Complex.exp (a * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) := by
          rw [hκ_cpow, ← Complex.exp_add, show Complex.I * (φ : ℂ) +
            ((m : ℂ) - 1) * (Complex.I * (φ : ℂ)) = Complex.I * (m : ℂ) * (φ : ℂ) by ring]
  rw [h_rays, h_arc]

/-- **Logarithmic Hankel contour representation of $(-1)^m (m - 1)! / a^m$**: for every
$m \ge 1$, $\mathrm{Re}(a) > 0$, and $\kappa > 0$,
$$\int_{\mathcal{H}(\kappa)} t^{m - 1} (\mathrm{Log}\,t) e^{a t}\,dt =
  \frac{2\pi i (-1)^m (m - 1)!}{a^m}.$$ -/
theorem hankelBranchIntegral_cpow_mul_exp_log {κ : ℝ} (hκ : 0 < κ) {a : ℂ} (ha : 0 < a.re)
    {m : ℕ} (hm : 1 ≤ m) :
    hankelBranchIntegral κ
        (fun t w : ℂ ↦ Complex.exp (((m : ℂ) - 1) * w) * Complex.exp (a * t) * w) =
      2 * Real.pi * Complex.I * (-1 : ℂ) ^ m * ((m - 1).factorial : ℂ) * a ^ (-(m : ℂ)) := by
  let G : ℂ → ℂ → ℂ := fun t w ↦ Complex.exp (((m : ℂ) - 1) * w) * Complex.exp (a * t) * w
  have h_inv : ∀ κ' : ℝ, 0 < κ' → κ' ≤ κ →
      hankelBranchIntegral κ G = hankelBranchIntegral κ' G :=
    fun κ' hκ' hle ↦ (hankelBranchIntegral_eq_of_differentiableOn isOpen_univ
      (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp w *
        (Complex.exp (((m : ℂ) - 1) * w) * Complex.exp (a * Complex.exp w) * w)) Set.univ)
      hκ' hle (fun _ _ _ _ ↦ trivial)
      (isHankelBranchIntegrable_cpow_mul_exp_log hκ ha m)).symm
  have hm_re : (0 : ℝ) < (m : ℂ).re := by simp [Nat.cast_pos.mpr (by omega : 0 < m)]
  let g : ℝ → ℂ := fun r ↦ (r : ℂ) ^ ((m : ℂ) - 1) * Complex.exp (-a * (r : ℂ))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ hr ↦
        ofReal_mem_slitPlane.mpr hr).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hm_re ha).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    dsimp only [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, sub_re, one_re, Complex.norm_exp,
      show (-a * (r : ℂ)).re = -a.re * r by simp]
    exact le_of_eq (by rw [neg_mul])
  have h_ray_lim : Tendsto (fun κ' : ℝ ↦ ∫ r in Set.Ici κ', g r)
      (𝓝[>] 0) (𝓝 (∫ r in Set.Ioi (0 : ℝ), g r)) := by
    have h_ind : (fun κ' : ℝ ↦ ∫ r in Set.Ici κ', g r) =ᶠ[𝓝[>] 0]
        fun κ' : ℝ ↦ ∫ r in Set.Ioi (0 : ℝ), (Set.Ici κ').indicator g r := by
      filter_upwards [self_mem_nhdsWithin] with κ' hκ'
      rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hκ')]
    refine Tendsto.congr' h_ind.symm
      (tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖g r‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun r ↦ norm_indicator_le_norm_self g r)
        hg_int.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with κ' hκ'
    exact (indicator_of_mem hκ'.le g).symm
  have h_arc_lim : Tendsto (fun κ' : ℝ ↦ Complex.I * (κ' : ℂ) ^ (m : ℂ) *
      ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
          Complex.exp (a * (κ' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((Real.log κ' : ℂ) + Complex.I * (φ : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul_log : Tendsto (fun κ' : ℝ ↦ κ' * Real.log κ') (𝓝[>] 0) (𝓝 0) := by
      simpa using (Continuous.tendsto Real.continuous_mul_log 0).mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun κ' : ℝ ↦ κ') (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.mono_left nhdsWithin_le_nhds
    let C : ℝ := 2 * Real.pi * Real.exp ‖a‖
    have hbd_lim : Tendsto (fun κ' : ℝ ↦ C * (-(κ' * Real.log κ') + Real.pi * κ'))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hmul_log.neg).add (hid.const_mul Real.pi)).const_mul C
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ' ⟨hκ'0, hκ'1⟩
    have h_int_bd :
        ‖∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
            Complex.exp (a * (κ' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((Real.log κ' : ℂ) + Complex.I * (φ : ℂ))‖ ≤
          2 * Real.pi * (Real.exp ‖a‖ * (-Real.log κ' + Real.pi)) := by
      have hconst : ‖∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
            Complex.exp (a * (κ' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((Real.log κ' : ℂ) + Complex.I * (φ : ℂ))‖ ≤
          Real.exp ‖a‖ * (-Real.log κ' + Real.pi) * |Real.pi - -Real.pi| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ ?_
      · rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)] at hconst
        exact hconst.trans_eq (by ring)
      · rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hφ
        have hφ_abs : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
        have h1 : ‖Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ = 1 := by
          rw [show Complex.I * (m : ℂ) * (φ : ℂ) = ((m * φ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖Complex.exp (a * (κ' : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
            Real.exp ‖a‖ := by
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ'0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          nlinarith [norm_nonneg a]
        have h3 : ‖(Real.log κ' : ℂ) + Complex.I * (φ : ℂ)‖ ≤ -Real.log κ' + Real.pi := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hκ'0.le hκ'1.le)]
          gcongr
        rw [norm_mul, norm_mul, h1, one_mul]
        exact mul_le_mul h2 h3 (norm_nonneg _) (Real.exp_pos _).le
    have h_norm_κ : ‖Complex.I * (κ' : ℂ) ^ (m : ℂ)‖ ≤ κ' := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hκ'0]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hκ'0 hκ'1.le hm1
    have h_nn : 0 ≤ 2 * Real.pi * (Real.exp ‖a‖ * (-Real.log κ' + Real.pi)) := by
      have := neg_nonneg.mpr (Real.log_nonpos hκ'0.le hκ'1.le)
      have := Real.pi_pos.le; positivity
    rw [norm_mul]
    exact (mul_le_mul h_norm_κ h_int_bd (norm_nonneg _) hκ'0.le).trans_eq
      (by dsimp only [C]; ring)
  have h_comb := ((h_ray_lim.const_mul (2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) ^ m)).add
    h_arc_lim).trans_eq (by rw [add_zero])
  have h_lhs :
      hankelBranchIntegral κ G =
        2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) ^ m * ∫ r in Set.Ioi (0 : ℝ), g r := by
    let F_lim : ℝ → ℂ := fun κ' ↦ hankelBranchIntegral κ' G
    refine tendsto_nhds_unique (Tendsto.congr' (f₂ := F_lim) ?_ tendsto_const_nhds)
      (Tendsto.congr' (f₂ := F_lim) ?_ h_comb)
    · filter_upwards [Ioo_mem_nhdsGT hκ] with κ' ⟨hκ'0, hκ'κ⟩
      exact h_inv κ' hκ'0 hκ'κ.le
    · filter_upwards [self_mem_nhdsWithin] with κ' hκ'
      exact (hankelBranchIntegral_cpow_mul_exp_log_eq_ray_add_arc hκ' ha hm).symm
  have h_lap : ∫ r in Set.Ioi (0 : ℝ), g r = a ^ (-(m : ℂ)) * Complex.Gamma (m : ℂ) := by
    simpa [g, neg_mul, mul_comm] using
      Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hm_re ha
  have h_gam : Complex.Gamma (m : ℂ) = ((m - 1).factorial : ℂ) := by
    have hm_eq : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hm).symm
    rw [hm_eq, Complex.Gamma_nat_eq_factorial]
  rw [h_lhs, h_lap, h_gam]; ring

/-- Concrete evaluation witness: $\int_{\mathcal{H}(\kappa)} t^{-1} e^t\,dt = 2\pi i$ for every
$\kappa > 0$. -/
theorem hankelBranchIntegral_inv {κ : ℝ} (hκ : 0 < κ) :
    hankelBranchIntegral κ (fun t _ : ℂ ↦ t⁻¹ * Complex.exp t) = 2 * Real.pi * Complex.I := by
  have h0 := hankelBranchIntegral_cpow_mul_exp hκ (by norm_num : (0 : ℝ) < (1 : ℂ).re) 0
  simp only [zero_sub, Complex.one_cpow, sub_zero, Complex.Gamma_one, inv_one, mul_one,
    one_mul] at h0
  refine (hankelBranchIntegral_congr ?_ ?_ ?_).symm.trans h0
  · intro r hr
    have hr0 : 0 < r := hκ.trans_le hr
    have hexp_r : -(Real.exp (Real.log r) : ℂ) = -(r : ℂ) := by rw [Real.exp_log hr0]
    rw [show ((-1 : ℂ) * ((Real.log r : ℂ) - Real.pi * Complex.I)) =
        -((Real.log r : ℂ) - Real.pi * Complex.I) by ring,
      Complex.exp_neg, hankel_exp_sub_pi_mul_I, hexp_r]
  · intro φ _
    rw [show ((-1 : ℂ) * ((Real.log κ : ℂ) + Complex.I * (φ : ℂ))) =
        -((Real.log κ : ℂ) + Complex.I * (φ : ℂ)) by ring,
      Complex.exp_neg, hankel_exp_log_add_mul_I hκ φ]
  · intro r hr
    have hr0 : 0 < r := hκ.trans_le hr
    have hexp_r : -(Real.exp (Real.log r) : ℂ) = -(r : ℂ) := by rw [Real.exp_log hr0]
    rw [show ((-1 : ℂ) * ((Real.log r : ℂ) + Real.pi * Complex.I)) =
        -((Real.log r : ℂ) + Real.pi * Complex.I) by ring,
      Complex.exp_neg, hankel_exp_add_pi_mul_I, hexp_r]

/-- Sharpness witness: the constant integrand $G(t, w) = 1$ is not integrable along
$\mathcal{H}(\kappa)$ for any $\kappa : \mathbb{R}$. -/
theorem not_isHankelBranchIntegrable_const (κ : ℝ) :
    ¬ IsHankelBranchIntegrable κ (fun _ _ : ℂ ↦ (1 : ℂ)) := by
  rintro ⟨h1, -, -⟩
  rw [integrableOn_const_iff] at h1
  rcases h1 with h0 | hfin
  · simp at h0
  · exact hfin.ne Real.volume_Ici

end HankelGammaEvaluation

end Complex
