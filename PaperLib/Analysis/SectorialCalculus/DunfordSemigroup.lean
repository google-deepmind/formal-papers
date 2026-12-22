module

public import PaperLib.Analysis.SectorialCalculus.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Dunford–Hankel Semigroups of Sectorial Operators

Constructs the indented Dunford–Hankel contour integral semigroup $e^{-z A}$ for a sectorial
operator $A$ of angle $\omega \in [0, \pi/2)$ on a complex Banach space `X`, establishes its
contour-radius and ray-angle independence, holomorphy, uniform sector bounds, strong continuity
at $0^+$, and generator differential equation, and identifies it on $(0, \infty)$ with any
complex-linear $C_0$-semigroup whose negative generator is $A$.

## Main declarations

- `LinearPMap.dunfordSemigroupOpAt`, `LinearPMap.dunfordSemigroupOpAt_def`,
  `LinearPMap.dunfordSemigroupOp`, `LinearPMap.dunfordSemigroupOp_def`: indented Dunford–Hankel
  contour integral at arc radius $\rho > 0$ and its canonical $\rho = 1$ specialization.
- `LinearPMap.dunfordSemigroupOpAt_eq_of_pos`, `LinearPMap.dunfordSemigroupOp_angle_independent`:
  independence from the indentation radius $\rho > 0$ and ray angle $\gamma \in (\omega, \pi/2)$.
- `LinearPMap.hasDerivAt_dunfordSemigroupOp`, `LinearPMap.deriv_dunfordSemigroupOp_eq_rayIntegral`,
  `LinearPMap.differentiableOn_dunfordSemigroupOp`, `LinearPMap.exists_norm_dunfordSemigroupOp_le`:
  holomorphy on $\Sigma_{\pi/2 - \gamma}$, ray-integral derivative formula, and uniform sector
  bounds on $\Sigma_\alpha$ ($\alpha < \pi/2 - \gamma$).
- `LinearPMap.dunfordSemigroupOp_apply_mem_domain`,
  `LinearPMap.apply_dunfordSemigroupOp_eq_neg_deriv`,
  `LinearPMap.deriv_dunfordSemigroupOp_apply_of_mem_domain`,
  `LinearPMap.tendsto_dunfordSemigroupOp_apply`: domain smoothing, generator intertwining, and
  strong continuity at $0^+$.
- `LinearPMap.dunfordSemigroupOp_eq_complexLinearOperator`: identification of
  `(-S.complexGenerator hS).dunfordSemigroupOp γ (t : ℂ)` with `S.complexLinearOperator hS t`
  for all $t > 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal Real

/-! ### Canonical Dunford–Hankel semigroup operator -/

namespace LinearPMap

section DunfordHankel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private abbrev arcPt (ρ φ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

private abbrev hankelRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ t : ℝ) : E :=
  Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) t) -
    Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t)

private abbrev hankelArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (ρ φ : ℝ) : E :=
  (Complex.I * arcPt ρ φ) • g (arcPt ρ φ)

private abbrev hankelInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ ρ : ℝ) : E :=
  (∫ t in Set.Ioi ρ, hankelRay g γ t) + ∫ φ in γ..(2 * Real.pi - γ), hankelArc g ρ φ

private abbrev dunfordG₀ (A : X →ₗ.[ℂ] X) (z w : ℂ) : X →L[ℂ] X :=
  Complex.exp (-(z * w)) • A.resolvent w

private abbrev dunfordG₁ (A : X →ₗ.[ℂ] X) (z w : ℂ) : X →L[ℂ] X :=
  (w * Complex.exp (-(z * w))) • A.resolvent w

private lemma polar_sector_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hg : ∀ r ∈ [[r₁, r₂]], ∀ φ ∈ [[a, b]], DifferentiableAt ℂ g (arcPt r φ)) :
    (∫ t in r₁..r₂, Complex.exp ((a : ℂ) * Complex.I) • g (Complex.sectorRay a t)) -
      (∫ t in r₁..r₂, Complex.exp ((b : ℂ) * Complex.I) • g (Complex.sectorRay b t)) +
      (∫ φ in a..b, hankelArc g r₂ φ) - (∫ φ in a..b, hankelArc g r₁ φ) = 0 := by
  let h : ℂ → E := fun ζ ↦ Complex.exp ζ • g (Complex.exp ζ)
  have hh_diff : DifferentiableOn ℂ h ([[Real.log r₁, Real.log r₂]] ×ℂ [[a, b]]) := fun ζ hζ ↦ by
    have hre : Real.exp ζ.re ∈ [[r₁, r₂]] := Set.mem_uIcc.mpr <| (Set.mem_uIcc.mp hζ.1).imp
      (fun ⟨h1, h2⟩ ↦ ⟨by simpa [Real.exp_log hr₁] using Real.exp_le_exp.mpr h1,
        by simpa [Real.exp_log hr₂] using Real.exp_le_exp.mpr h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨by simpa [Real.exp_log hr₂] using Real.exp_le_exp.mpr h1,
        by simpa [Real.exp_log hr₁] using Real.exp_le_exp.mpr h2⟩)
    have hexp : Complex.exp ζ = arcPt (Real.exp ζ.re) ζ.im := by
      conv_lhs => rw [← Complex.re_add_im ζ]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
    exact (Complex.differentiableAt_exp.smul
      ((hexp ▸ hg _ hre _ hζ.2).comp ζ Complex.differentiableAt_exp)).differentiableWithinAt
  have hside : ∀ γ : ℝ,
      (∫ s in Real.log r₁..Real.log r₂, h ((s : ℂ) + (γ : ℂ) * Complex.I)) =
        ∫ t in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t) := fun γ ↦ by
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Real.exp) (f' := Real.exp) (a := Real.log r₁) (b := Real.log r₂)
      (g := fun t : ℝ ↦ Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t))
      Real.continuous_exp.continuousOn (fun s _ ↦ Real.hasDerivAt_exp s)
      (fun s _ ↦ (Real.exp_pos s).le)
    rw [Real.exp_log hr₁, Real.exp_log hr₂] at hsub; rw [← hsub]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [h, Function.comp_apply]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.sectorRay_def,
        ← Complex.real_smul, smul_assoc]
  have harc : ∀ {r : ℝ}, 0 < r →
      Complex.I • (∫ φ in a..b, h ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)) =
        ∫ φ in a..b, hankelArc g r φ := fun {r} hr ↦ by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [h, hankelArc, arcPt]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, smul_smul]
  simpa only [hside a, hside b, harc hr₂, harc hr₁] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      (⟨Real.log r₁, a⟩ : ℂ) (⟨Real.log r₂, b⟩ : ℂ) hh_diff

private lemma arcPt_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : arcPt ρ φ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)

private lemma norm_arcPt {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : ‖arcPt ρ φ‖ = ρ := by
  simp [arcPt, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ]

private lemma sectorRay_ne_zero {t : ℝ} (ht : 0 < t) (σ : ℝ) : Complex.sectorRay σ t ≠ 0 := by
  rw [Complex.sectorRay_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (Complex.exp_ne_zero _)

private lemma exp_add_two_pi_mul_I (φ : ℝ) :
    Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [show ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_two_pi_sub_mul_I (γ : ℝ) :
    Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(γ : ℂ) * Complex.I) := by
  simpa [sub_eq_neg_add] using exp_add_two_pi_mul_I (-γ)

private lemma continuous_sectorRay (σ : ℝ) : Continuous (Complex.sectorRay σ) := by
  rw [show Complex.sectorRay σ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) from
    funext (Complex.sectorRay_def σ)]; fun_prop

private lemma notMem_closedSector_of_arc {ω γ ρ φ : ℝ} (hω : 0 ≤ ω) (hωγ : ω < γ)
    (hγπ : γ < Real.pi) (hρ : 0 < ρ) (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) :
    arcPt ρ φ ∉ Complex.closedSector ω := by
  rw [Complex.mem_closedSector_iff, not_or, not_le]
  refine ⟨arcPt_ne_zero hρ φ, ?_⟩
  rw [Complex.arg_ofReal_mul hρ]
  rcases le_or_gt φ Real.pi with hle | hgt
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [hφ.1, Real.pi_pos], hle⟩,
      abs_of_pos (lt_of_le_of_lt hω hωγ |>.trans_le hφ.1)]; linarith [hφ.1]
  · have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
        Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      simpa [sub_add_cancel] using exp_add_two_pi_mul_I (φ - 2 * Real.pi)
    rw [hexp, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hφ.2, hγπ, hω, hωγ]⟩,
      abs_of_neg (by linarith [hφ.2, hω, hωγ])]; linarith [hφ.2, hωγ]

private lemma sectorRay_mem_resolventSet {A : X →ₗ.[ℂ] X} {ω γ t σ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (ht : 0 < t) (hσ : |σ| = γ) : Complex.sectorRay σ t ∈ A.continuousResolventSet :=
  hA.mem_resolventSet (Complex.sectorRay_notMem_closedSector ht (by rw [hσ]; exact hωγ)
    (by rw [hσ]; linarith [Real.pi_pos]))

private lemma arcPt_mem_resolventSet {A : X →ₗ.[ℂ] X} {ω γ ρ φ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (hρ : 0 < ρ) (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) : arcPt ρ φ ∈ A.continuousResolventSet :=
  hA.mem_resolventSet (notMem_closedSector_of_arc hA.nonneg hωγ (by linarith [Real.pi_pos]) hρ hφ)

private lemma re_mul_sectorRay_eq (z : ℂ) (γ t : ℝ) :
    (z * Complex.sectorRay γ t).re = ‖z‖ * t * Real.cos (z.arg + γ) := by
  have h : z * Complex.sectorRay γ t =
      ((‖z‖ * t : ℝ) : ℂ) * Complex.exp (((z.arg + γ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, Complex.sectorRay_def]
    rw [mul_mul_mul_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private lemma re_mul_sectorRay_ge {γ : ℝ} {z : ℂ}
    (harg : γ + |z.arg| < Real.pi / 2) {t : ℝ} (ht : 0 ≤ t) {σ : ℝ} (hσ : |σ| ≤ γ) :
    Real.cos (γ + |z.arg|) * ‖z‖ * t ≤ (z * Complex.sectorRay σ t).re := by
  rw [re_mul_sectorRay_eq]
  have hcos : Real.cos (γ + |z.arg|) ≤ Real.cos (z.arg + σ) := by
    rw [← Real.cos_abs (z.arg + σ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      ((abs_add_le _ _).trans (by linarith))
  nlinarith [mul_nonneg (norm_nonneg z) ht]

private lemma cos_mul_norm_pos_of_mem_openSector {γ : ℝ} (hγ0 : 0 ≤ γ) {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    0 < Real.cos (γ + |z.arg|) * ‖z‖ := by
  obtain ⟨hz0, hzarg⟩ := Complex.mem_openSector_iff.mp hz
  exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], by linarith⟩)
    (norm_pos_iff.mpr hz0)

private lemma exists_uniform_re_mul_sectorRay_bound {γ : ℝ} (hγ0 : 0 ≤ γ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Complex.openSector (Real.pi / 2 - γ)) :
    ∃ δ > 0, ∃ c > 0, Metric.ball z₀ δ ⊆ Complex.openSector (Real.pi / 2 - γ) ∧
      ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, |σ| = γ →
        c * t ≤ (z * Complex.sectorRay σ t).re := by
  have hc0 := cos_mul_norm_pos_of_mem_openSector hγ0 hz₀
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (Complex.isOpen_openSector (Real.pi / 2 - γ)) z₀ hz₀
  let c : ℝ := Real.cos (γ + |z₀.arg|) * ‖z₀‖ / 2
  refine ⟨min δ₁ c, lt_min hδ₁ (half_pos hc0), c, half_pos hc0,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, fun z hz t ht σ hσ ↦ ?_⟩
  have hdist : ‖z - z₀‖ < c :=
    lt_of_lt_of_le (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz) (min_le_right _ _)
  have h0 := re_mul_sectorRay_ge (z := z₀) (by linarith [(Complex.mem_openSector_iff.mp hz₀).2])
    ht hσ.le
  have hlb := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_sectorRay σ ht]; exact mul_le_mul_of_nonneg_right hdist.le ht :
    ‖(z - z₀) * Complex.sectorRay σ t‖ ≤ c * t))
  have hsplit : (z * Complex.sectorRay σ t).re =
      (z₀ * Complex.sectorRay σ t).re + ((z - z₀) * Complex.sectorRay σ t).re := by
    rw [← Complex.add_re, ← add_mul, add_sub_cancel]
  dsimp only [c] at hlb ⊢; linarith

/-- Indented Dunford–Hankel contour integral at arc radius $\rho > 0$ and ray angle $\gamma$:
integrates $(2\pi i)^{-1} e^{-z w} R(w, A)\,\mathrm{d}w$ along the outgoing lower ray
$t e^{-i\gamma}$ ($t > \rho$), the negated incoming upper ray $t e^{i\gamma}$ ($t > \rho$), and
the counterclockwise left circular arc $\rho e^{i\varphi}$ ($\varphi \in [\gamma, 2\pi - \gamma]$).
-/
def dunfordSemigroupOpAt (A : X →ₗ.[ℂ] X) (γ ρ : ℝ) (z : ℂ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ((∫ t in Set.Ioi ρ,
        (Complex.exp (-(z * Complex.sectorRay (-γ) t)) *
          Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) t) -
        (Complex.exp (-(z * Complex.sectorRay γ t)) *
          Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ t)) +
      ∫ φ in γ..(2 * Real.pi - γ),
        (Complex.exp (-(z * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) *
          (Complex.I * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) •
          A.resolvent ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))

lemma dunfordSemigroupOpAt_def (A : X →ₗ.[ℂ] X) (γ ρ : ℝ) (z : ℂ) :
    A.dunfordSemigroupOpAt γ ρ z =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ((∫ t in Set.Ioi ρ,
            (Complex.exp (-(z * Complex.sectorRay (-γ) t)) *
              Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) t) -
            (Complex.exp (-(z * Complex.sectorRay γ t)) *
              Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ t)) +
          ∫ φ in γ..(2 * Real.pi - γ),
            (Complex.exp (-(z * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) *
              (Complex.I * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) •
              A.resolvent ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) := by
  rfl

/-- Canonical Dunford–Hankel semigroup operator $e^{-z A}$ at ray angle $\gamma$, defined via the
indented Hankel contour at unit arc radius $\rho = 1$. -/
def dunfordSemigroupOp (A : X →ₗ.[ℂ] X) (γ : ℝ) (z : ℂ) : X →L[ℂ] X :=
  A.dunfordSemigroupOpAt γ 1 z

lemma dunfordSemigroupOp_def (A : X →ₗ.[ℂ] X) (γ : ℝ) (z : ℂ) :
    A.dunfordSemigroupOp γ z = A.dunfordSemigroupOpAt γ 1 z := by
  rfl

private lemma dunfordSemigroupOpAt_eq_hankelInt (A : X →ₗ.[ℂ] X) (γ ρ : ℝ) (z : ℂ) :
    A.dunfordSemigroupOpAt γ ρ z =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • hankelInt (dunfordG₀ A z) γ ρ := by
  rw [dunfordSemigroupOpAt_def]; congr 1; congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [hankelRay, dunfordG₀]
      rw [smul_smul, smul_smul, mul_comm, mul_comm (Complex.exp ((γ : ℂ) * _))]
  · exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [hankelArc, dunfordG₀, arcPt]; rw [smul_smul, mul_comm]

private lemma norm_hankelRay_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {γ t C : ℝ} (hγ0 : 0 < γ)
    (hterm : ∀ σ : ℝ, |σ| = γ →
      ‖Complex.exp ((σ : ℂ) * Complex.I) • g (Complex.sectorRay σ t)‖ ≤ C) :
    ‖hankelRay g γ t‖ ≤ 2 * C := by
  have h1 := hterm (-γ) (by rw [abs_neg, abs_of_pos hγ0]); simp only [Complex.ofReal_neg] at h1
  exact (norm_sub_le _ _).trans <| by linarith [h1, hterm γ (abs_of_pos hγ0)]

private lemma norm_resolvent_sectorRay_le {A : X →ₗ.[ℂ] X} {ω γ K t σ : ℝ}
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (ht : 0 < t) (hσ : |σ| = γ)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K) :
    ‖A.resolvent (Complex.sectorRay σ t)‖ ≤ K / t := by
  have h1 := hbound _ (Complex.sectorRay_notMem_closedSector ht (by rw [hσ]; linarith)
    (by rw [hσ]; linarith [Real.pi_pos]))
  rw [norm_smul, Complex.norm_sectorRay σ ht.le] at h1; exact (le_div_iff₀ ht).mpr (by linarith)

private lemma norm_resolvent_arc_le {A : X →ₗ.[ℂ] X} {ω γ K ρ φ : ℝ}
    (hω : 0 ≤ ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hρ : 0 < ρ)
    (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ))
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K) :
    ‖A.resolvent (arcPt ρ φ)‖ ≤ K / ρ := by
  have h1 := hbound _ (notMem_closedSector_of_arc (by linarith : 0 ≤ (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos]) hρ hφ)
  rw [norm_smul, norm_arcPt hρ] at h1; exact (le_div_iff₀ hρ).mpr (by linarith)

private lemma norm_hankelRay_dunfordG₀_le {A : X →ₗ.[ℂ] X} {ω γ K c ρ t : ℝ} {z : ℂ}
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hγ0 : 0 < γ) (hK : 0 < K) (hρ : 0 < ρ) (ht : ρ < t)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K)
    (hre : ∀ σ : ℝ, |σ| = γ → c * t ≤ (z * Complex.sectorRay σ t).re) :
    ‖hankelRay (dunfordG₀ A z) γ t‖ ≤ (2 * K / ρ) * Real.exp (-(c * t)) :=
  (norm_hankelRay_le (C := Real.exp (-(c * t)) * (K / ρ)) hγ0 fun σ hσ ↦ by
    dsimp only [dunfordG₀]
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp,
      Complex.neg_re]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hre σ hσ]))
      ((norm_resolvent_sectorRay_le hωγ hγπ (lt_trans hρ ht) hσ hbound).trans
        (div_le_div_of_nonneg_left hK.le hρ ht.le))
      (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)

private lemma norm_hankelRay_dunfordG₁_le {A : X →ₗ.[ℂ] X} {ω γ K c t : ℝ} {z : ℂ}
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hγ0 : 0 < γ) (ht : 0 < t)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K)
    (hre : ∀ σ : ℝ, |σ| = γ → c * t ≤ (z * Complex.sectorRay σ t).re) :
    ‖hankelRay (dunfordG₁ A z) γ t‖ ≤ (2 * K) * Real.exp (-(c * t)) :=
  (norm_hankelRay_le (C := Real.exp (-(c * t)) * K) hγ0 fun σ hσ ↦ by
    have hnot := Complex.sectorRay_notMem_closedSector (ω := (ω + γ) / 2) ht (by rw [hσ]; linarith)
      (by rw [hσ]; linarith [Real.pi_pos])
    rw [show Complex.exp ((σ : ℂ) * Complex.I) • dunfordG₁ A z (Complex.sectorRay σ t) =
        (Complex.exp (-(z * Complex.sectorRay σ t)) * Complex.exp ((σ : ℂ) * Complex.I)) •
          (Complex.sectorRay σ t • A.resolvent (Complex.sectorRay σ t)) by
        dsimp only [dunfordG₁]; rw [smul_smul, smul_smul]; congr 1; ring,
      norm_smul, norm_mul, Complex.norm_exp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.neg_re]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hre σ hσ])) (hbound _ hnot)
      (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)

private lemma norm_hankelArc_dunfordG₀_le {A : X →ₗ.[ℂ] X} {ω γ K ρ φ B : ℝ} {z : ℂ}
    (hω : 0 ≤ ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hρ : 0 < ρ)
    (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) (hzB : ‖z‖ ≤ B)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K) :
    ‖hankelArc (dunfordG₀ A z) ρ φ‖ ≤ Real.exp (B * ρ) * K := by
  have hnot := notMem_closedSector_of_arc (by linarith : 0 ≤ (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos]) hρ hφ
  rw [show hankelArc (dunfordG₀ A z) ρ φ =
      (Complex.I * Complex.exp (-(z * arcPt ρ φ))) • (arcPt ρ φ • A.resolvent (arcPt ρ φ)) by
      dsimp only [hankelArc, dunfordG₀]; rw [smul_smul, smul_smul]; congr 1; ring,
    norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr <| (Complex.re_le_norm _).trans <| by
      rw [norm_neg, norm_mul, norm_arcPt hρ]; exact mul_le_mul_of_nonneg_right hzB hρ.le)
    (hbound _ hnot) (norm_nonneg _) (Real.exp_nonneg _)

private lemma norm_hankelArc_dunfordG₁_le {A : X →ₗ.[ℂ] X} {ω γ K ρ φ B : ℝ} {z : ℂ}
    (hω : 0 ≤ ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hρ : 0 < ρ)
    (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) (hzB : ‖z‖ ≤ B)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K) :
    ‖hankelArc (dunfordG₁ A z) ρ φ‖ ≤ ρ * Real.exp (B * ρ) * K := by
  rw [show hankelArc (dunfordG₁ A z) ρ φ = arcPt ρ φ • hankelArc (dunfordG₀ A z) ρ φ by
      dsimp only [hankelArc, dunfordG₁, dunfordG₀]
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring,
    norm_smul, norm_arcPt hρ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_hankelArc_dunfordG₀_le hω hωγ hγπ hρ hφ hzB hbound) hρ.le

section CompleteDunford

variable [CompleteSpace X]

private lemma continuousOn_hankelRay_smul_resolvent {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) {f : ℂ → ℂ}
    (hf : ∀ σ : ℝ, |σ| = γ → ∀ t : ℝ, 0 < t →
      ContinuousAt (fun u : ℝ ↦ f (Complex.sectorRay σ u)) t) :
    ContinuousOn (hankelRay (fun w ↦ f w • A.resolvent w) γ) (Set.Ioi 0) := fun t ht ↦ by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hterm : ∀ σ : ℝ, |σ| = γ → ContinuousAt (fun u : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) • (f (Complex.sectorRay σ u) •
        A.resolvent (Complex.sectorRay σ u))) t := fun σ hσ ↦
    (continuousAt_const (y := Complex.exp ((σ : ℂ) * Complex.I))).smul ((hf σ hσ t ht).smul <|
      (A.analyticOnNhd_resolvent _ (sectorRay_mem_resolventSet hA hωγ hγπ ht hσ)).continuousAt.comp
        (continuous_sectorRay σ).continuousAt)
  have h1 := hterm (-γ) (by rw [abs_neg, abs_of_pos hγ0]); simp only [Complex.ofReal_neg] at h1
  exact (h1.sub (hterm γ (abs_of_pos hγ0))).continuousWithinAt

private lemma continuousOn_hankelArc_smul_resolvent {A : X →ₗ.[ℂ] X} {ω γ ρ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ), ContinuousAt (fun ψ : ℝ ↦ f (arcPt ρ ψ)) φ) :
    ContinuousOn (hankelArc (fun w ↦ f w • A.resolvent w) ρ) [[γ, 2 * Real.pi - γ]] :=
  fun φ hφ ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
    have hw : Continuous (arcPt ρ) := by fun_prop
    exact ((continuousAt_const.mul hw.continuousAt).smul ((hf φ hφ).smul <|
      (A.analyticOnNhd_resolvent _ (arcPt_mem_resolventSet hA hωγ hγπ hρ hφ)).continuousAt.comp
        (f := arcPt ρ) hw.continuousAt)).continuousWithinAt

private lemma continuousOn_hankelRay_dunfordG₀ {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (z : ℂ) :
    ContinuousOn (hankelRay (dunfordG₀ A z) γ) (Set.Ioi 0) :=
  continuousOn_hankelRay_smul_resolvent hA hωγ hγπ fun σ _ _ _ ↦
    Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuous_sectorRay σ).continuousAt).neg

private lemma continuousOn_hankelRay_dunfordG₁ {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (z : ℂ) :
    ContinuousOn (hankelRay (dunfordG₁ A z) γ) (Set.Ioi 0) :=
  continuousOn_hankelRay_smul_resolvent hA hωγ hγπ fun σ _ _ _ ↦
    (continuous_sectorRay σ).continuousAt.mul (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuous_sectorRay σ).continuousAt).neg)

private lemma integrableOn_hankelRay_dunfordG₀ {A : X →ₗ.[ℂ] X} {ω γ ρ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    IntegrableOn (hankelRay (dunfordG₀ A z) γ) (Set.Ioi ρ) volume := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  have hc := cos_mul_norm_pos_of_mem_openSector hγ0.le hz
  exact ((integrableOn_exp_mul_Ioi (a := -(Real.cos (γ + |z.arg|) * ‖z‖))
    (by linarith) ρ).const_mul _).mono' (((continuousOn_hankelRay_dunfordG₀ hA hωγ hγπ z).mono
      (Set.Ioi_subset_Ioi hρ.le)).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ρ < t)
        simpa only [neg_mul] using norm_hankelRay_dunfordG₀_le hωγ hγπ hγ0 hK hρ ht hbound
          (fun σ hσ ↦ re_mul_sectorRay_ge (by linarith [(Complex.mem_openSector_iff.mp hz).2])
            (lt_trans hρ ht).le hσ.le))

private lemma integrableOn_hankelRay_dunfordG₁ {A : X →ₗ.[ℂ] X} {ω γ ρ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    IntegrableOn (hankelRay (dunfordG₁ A z) γ) (Set.Ioi ρ) volume := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  have hc := cos_mul_norm_pos_of_mem_openSector hγ0.le hz
  exact ((integrableOn_exp_mul_Ioi (a := -(Real.cos (γ + |z.arg|) * ‖z‖))
    (by linarith) ρ).const_mul _).mono' (((continuousOn_hankelRay_dunfordG₁ hA hωγ hγπ z).mono
      (Set.Ioi_subset_Ioi hρ)).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ρ < t)
        simpa only [neg_mul] using norm_hankelRay_dunfordG₁_le hωγ hγπ hγ0 (lt_of_le_of_lt hρ ht)
          hbound (fun σ hσ ↦ re_mul_sectorRay_ge
            (by linarith [(Complex.mem_openSector_iff.mp hz).2]) (lt_of_le_of_lt hρ ht).le hσ.le))

private lemma continuousOn_hankelArc_dunfordG₀ {A : X →ₗ.[ℂ] X} {ω γ ρ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hρ : 0 < ρ) (z : ℂ) :
    ContinuousOn (hankelArc (dunfordG₀ A z) ρ) [[γ, 2 * Real.pi - γ]] :=
  continuousOn_hankelArc_smul_resolvent hA hωγ hγπ hρ fun _ _ ↦
    (by dsimp only [arcPt]; fun_prop : Continuous fun ψ : ℝ ↦
      Complex.exp (-(z * arcPt ρ ψ))).continuousAt

private lemma continuousOn_hankelArc_dunfordG₁ {A : X →ₗ.[ℂ] X} {ω γ ρ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hρ : 0 < ρ) (z : ℂ) :
    ContinuousOn (hankelArc (dunfordG₁ A z) ρ) [[γ, 2 * Real.pi - γ]] :=
  continuousOn_hankelArc_smul_resolvent hA hωγ hγπ hρ fun _ _ ↦
    (by dsimp only [arcPt]; fun_prop : Continuous fun ψ : ℝ ↦
      arcPt ρ ψ * Complex.exp (-(z * arcPt ρ ψ))).continuousAt

private lemma hankelInt_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {g : ℂ → E} {γ ρ : ℝ}
    (hray : IntegrableOn (hankelRay g γ) (Set.Ioi ρ) volume)
    (harc : IntervalIntegrable (hankelArc g ρ) volume γ (2 * Real.pi - γ)) :
    L (hankelInt g γ ρ) = hankelInt (fun w ↦ L (g w)) γ ρ := by
  dsimp only [hankelInt]
  rw [L.map_add, ← L.integral_comp_comm hray, ← L.intervalIntegral_comp_comm harc]; congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [hankelRay]; rw [L.map_sub, L.map_smul, L.map_smul]
  · exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [hankelArc]; rw [L.map_smul]

private lemma hankelInt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g₁ g₂ : ℂ → E} {γ ρ : ℝ}
    (hr₁ : IntegrableOn (hankelRay g₁ γ) (Set.Ioi ρ) volume)
    (hr₂ : IntegrableOn (hankelRay g₂ γ) (Set.Ioi ρ) volume)
    (ha₁ : IntervalIntegrable (hankelArc g₁ ρ) volume γ (2 * Real.pi - γ))
    (ha₂ : IntervalIntegrable (hankelArc g₂ ρ) volume γ (2 * Real.pi - γ)) :
    hankelInt (fun w ↦ g₁ w + g₂ w) γ ρ = hankelInt g₁ γ ρ + hankelInt g₂ γ ρ := by
  dsimp only [hankelInt]
  rw [(setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        dsimp only [hankelRay]; simp only [smul_add]; abel).trans (integral_add hr₁ hr₂),
      (intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp only [hankelArc]; rw [smul_add]).trans (intervalIntegral.integral_add ha₁ ha₂)]
  abel

private lemma hankelInt_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (v : E) (γ ρ : ℝ) :
    hankelInt (fun w ↦ f w • v) γ ρ = hankelInt f γ ρ • v := by
  dsimp only [hankelInt]
  rw [add_smul, ← integral_smul_const, ← intervalIntegral.integral_smul_const]; congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [hankelRay]; rw [sub_smul, smul_assoc, smul_assoc]
  · exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [hankelArc]; rw [smul_assoc]

private lemma hankelInt_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g₁ g₂ : ℂ → E} {γ ρ : ℝ} (hγ : γ ≤ 2 * Real.pi - γ) (hγ0 : 0 ≤ γ)
    (hray : ∀ t : ℝ, ρ < t → ∀ σ : ℝ, |σ| = γ →
      g₁ (Complex.sectorRay σ t) = g₂ (Complex.sectorRay σ t))
    (harc : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ), g₁ (arcPt ρ φ) = g₂ (arcPt ρ φ)) :
    hankelInt g₁ γ ρ = hankelInt g₂ γ ρ := by
  dsimp only [hankelInt]; congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      dsimp only [hankelRay]
      rw [hray t ht (-γ) (by rw [abs_neg, abs_of_nonneg hγ0]), hray t ht γ (abs_of_nonneg hγ0)]
  · exact intervalIntegral.integral_congr fun φ hφ ↦ by
      rw [Set.uIcc_of_le hγ] at hφ; dsimp only [hankelArc]; rw [harc φ hφ]

private lemma hankelRay_intervalIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {γ r₁ r₂ : ℝ}
    (h1 : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) •
        g (Complex.sectorRay (2 * Real.pi - γ) t)) volume r₁ r₂)
    (h2 : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t)) volume r₁ r₂) :
    (∫ t in r₁..r₂, hankelRay g γ t) =
      (∫ t in r₁..r₂, Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) •
        g (Complex.sectorRay (2 * Real.pi - γ) t)) -
      ∫ t in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t) := by
  rw [← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    dsimp only [hankelRay]; rw [exp_two_pi_sub_mul_I]; congr 2
    rw [Complex.sectorRay_def, Complex.sectorRay_def, exp_two_pi_sub_mul_I, Complex.ofReal_neg]

private lemma intervalIntegrable_ray_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {r₁ r₂ φ : ℝ} (hg : ∀ t ∈ [[r₁, r₂]], DifferentiableAt ℂ g (arcPt t φ)) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((φ : ℂ) * Complex.I) • g (Complex.sectorRay φ t))
      volume r₁ r₂ :=
  ContinuousOn.intervalIntegrable fun t ht ↦
    ((continuousAt_const (y := Complex.exp ((φ : ℂ) * Complex.I))).smul
      ((by rw [Complex.sectorRay_def]; exact (hg t ht).continuousAt :
        ContinuousAt g (Complex.sectorRay φ t)).comp (f := Complex.sectorRay φ)
        (continuous_sectorRay φ).continuousAt)).continuousWithinAt

private lemma hankelInt_eq_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {γ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hg : ∀ r ∈ [[r₁, r₂]], ∀ φ ∈ [[γ, 2 * Real.pi - γ]], DifferentiableAt ℂ g (arcPt r φ))
    (hint : IntegrableOn (hankelRay g γ) (Set.Ioi r₁) volume) :
    hankelInt g γ r₁ = hankelInt g γ r₂ := by
  have hcauchy := polar_sector_cauchy hr₁ (lt_of_lt_of_le hr₁ hle) hg
  have hsplit : (∫ t in Set.Ioi r₁, hankelRay g γ t) =
      (∫ t in r₁..r₂, hankelRay g γ t) + ∫ t in Set.Ioi r₂, hankelRay g γ t := by
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hle)), Set.Ioc_union_Ioi_eq_Ioi hle]
  dsimp only [hankelInt]
  rw [hsplit, hankelRay_intervalIntegral_eq
      (intervalIntegrable_ray_term fun t ht ↦ hg t ht _ Set.right_mem_uIcc)
      (intervalIntegrable_ray_term fun t ht ↦ hg t ht _ Set.left_mem_uIcc)]
  exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hcauchy]; abel)

private lemma differentiableAt_dunfordG₀_arc {A : X →ₗ.[ℂ] X} {ω γ r φ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hr : 0 < r)
    (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) (z : ℂ) :
    DifferentiableAt ℂ (dunfordG₀ A z) (arcPt r φ) :=
  (Complex.differentiableAt_exp.comp _
      ((differentiableAt_const _).mul differentiableAt_id).neg).smul
    (A.analyticOnNhd_resolvent _ (arcPt_mem_resolventSet hA hωγ hγπ hr hφ)).differentiableAt

/-- For a sectorial operator $A$ of angle $\omega < \gamma < \pi/2$ and
$z \in \Sigma_{\pi/2 - \gamma}$, the indented Dunford–Hankel contour integral
`A.dunfordSemigroupOpAt γ ρ z` is independent of the arc radius $\rho > 0$. -/
theorem dunfordSemigroupOpAt_eq_of_pos {A : X →ₗ.[ℂ] X} {ω γ ρ₁ ρ₂ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    A.dunfordSemigroupOpAt γ ρ₁ z = A.dunfordSemigroupOpAt γ ρ₂ z := by
  suffices hle : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      A.dunfordSemigroupOpAt γ r₁ z = A.dunfordSemigroupOpAt γ r₂ z from
    (le_total ρ₁ ρ₂).elim (hle hρ₁) fun h ↦ (hle hρ₂ h).symm
  intro r₁ r₂ hr₁ hle
  rw [dunfordSemigroupOpAt_eq_hankelInt, dunfordSemigroupOpAt_eq_hankelInt]; congr 1
  refine hankelInt_eq_of_pos hr₁ hle (fun r hr φ hφ ↦ ?_)
    (integrableOn_hankelRay_dunfordG₀ hA hωγ hγπ hr₁ hz)
  rw [Set.uIcc_of_le hle] at hr
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
  exact differentiableAt_dunfordG₀_arc hA hωγ hγπ (lt_of_lt_of_le hr₁ hr.1) hφ z

/-- For a sectorial operator $A$ of angle $\omega < \gamma_1 \le \gamma_2 < \pi/2$, the
Dunford–Hankel semigroup operators at ray angles $\gamma_1$ and $\gamma_2$ agree on the common
open sector $\Sigma_{\pi/2 - \gamma_2}$. -/
theorem dunfordSemigroupOp_angle_independent {A : X →ₗ.[ℂ] X} {ω γ₁ γ₂ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ₁ : ω < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂π : γ₂ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ₂)) :
    A.dunfordSemigroupOp γ₁ z = A.dunfordSemigroupOp γ₂ z := by
  have hπ := Real.pi_pos; have hωγ₂ : ω < γ₂ := lt_of_lt_of_le hωγ₁ hγ₁₂
  have hγ₁π : γ₁ < Real.pi / 2 := lt_of_le_of_lt hγ₁₂ hγ₂π
  rw [dunfordSemigroupOp_def, dunfordSemigroupOp_def,
    dunfordSemigroupOpAt_eq_hankelInt, dunfordSemigroupOpAt_eq_hankelInt]; congr 1
  let g := dunfordG₀ A z
  let F : ℝ → X →L[ℂ] X := fun r ↦
    (∫ φ in γ₁..γ₂, hankelArc g r φ) +
      ∫ φ in (2 * Real.pi - γ₂)..(2 * Real.pi - γ₁), hankelArc g r φ
  have hdiff : ∀ {r : ℝ}, 0 < r → ∀ φ ∈ Set.Icc γ₁ (2 * Real.pi - γ₁),
      DifferentiableAt ℂ g (arcPt r φ) := fun hr _ hφ ↦
    differentiableAt_dunfordG₀_arc hA hωγ₁ hγ₁π hr hφ z
  have harc_int : ∀ a b : ℝ, a ∈ Set.Icc γ₁ (2 * Real.pi - γ₁) →
      b ∈ Set.Icc γ₁ (2 * Real.pi - γ₁) → IntervalIntegrable (hankelArc g 1) volume a b :=
    fun _ _ ha hb ↦ ((continuousOn_hankelArc_dunfordG₀ hA hωγ₁ hγ₁π zero_lt_one z).mono (by
      rw [Set.uIcc_of_le (by linarith : γ₁ ≤ 2 * Real.pi - γ₁)]
      exact Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have harc_split : (∫ φ in γ₁..(2 * Real.pi - γ₁), hankelArc g 1 φ) -
      (∫ φ in γ₂..(2 * Real.pi - γ₂), hankelArc g 1 φ) = F 1 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (harc_int γ₁ γ₂ ⟨le_rfl, by linarith⟩ ⟨hγ₁₂, by linarith⟩)
      (harc_int γ₂ (2 * Real.pi - γ₂) ⟨hγ₁₂, by linarith⟩ ⟨by linarith, by linarith⟩)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (harc_int γ₁ (2 * Real.pi - γ₂) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
      (harc_int (2 * Real.pi - γ₂) (2 * Real.pi - γ₁) ⟨by linarith, by linarith⟩
        ⟨by linarith, le_rfl⟩)
    dsimp only [F]; rw [← h2, ← h1]; abel
  have hR_eq : ∀ R : ℝ, 1 ≤ R →
      ((∫ t in (1 : ℝ)..R, hankelRay g γ₁ t) - (∫ t in (1 : ℝ)..R, hankelRay g γ₂ t)) + F 1 =
        F R := fun R hR ↦ by
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hc1 := polar_sector_cauchy zero_lt_one hR0 (g := g) (a := γ₁) (b := γ₂) fun r hr φ hφ ↦
      hdiff (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hR ▸ hr).1) φ
        ⟨(Set.uIcc_of_le hγ₁₂ ▸ hφ).1, by linarith [(Set.uIcc_of_le hγ₁₂ ▸ hφ).2]⟩
    have hc2 := polar_sector_cauchy zero_lt_one hR0 (g := g)
      (a := 2 * Real.pi - γ₂) (b := 2 * Real.pi - γ₁) fun r hr φ hφ ↦ by
        rw [Set.uIcc_of_le (by linarith : 2 * Real.pi - γ₂ ≤ 2 * Real.pi - γ₁)] at hφ
        exact hdiff (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hR ▸ hr).1) φ
          ⟨by linarith [hφ.1], hφ.2⟩
    have hray_int : ∀ φ ∈ Set.Icc γ₁ (2 * Real.pi - γ₁), IntervalIntegrable (fun t : ℝ ↦
        Complex.exp ((φ : ℂ) * Complex.I) • g (Complex.sectorRay φ t)) volume 1 R := fun φ hφ ↦
      intervalIntegrable_ray_term fun t ht ↦
        hdiff (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hR ▸ ht).1) φ hφ
    have hzero := congrArg₂ (· + ·) hc1 hc2; rw [add_zero] at hzero
    dsimp only [F]
    rw [hankelRay_intervalIntegral_eq (hray_int _ ⟨by linarith, le_rfl⟩)
          (hray_int _ ⟨le_rfl, by linarith⟩),
        hankelRay_intervalIntegral_eq (hray_int _ ⟨by linarith, by linarith⟩)
          (hray_int _ ⟨hγ₁₂, by linarith⟩)]
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hzero]; abel)
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ₁) / 2) (by linarith) (by linarith)
  have hθ_lt : γ₂ + |z.arg| < Real.pi / 2 := by linarith [(Complex.mem_openSector_iff.mp hz).2]
  let c : ℝ := Real.cos (γ₂ + |z.arg|) * ‖z‖
  have hc_pos : 0 < c := cos_mul_norm_pos_of_mem_openSector (by linarith [hA.nonneg]) hz
  have hout_tend : ∀ a b : ℝ, a ≤ b →
      (∀ φ ∈ Set.Icc a b, φ ∈ Set.Icc γ₁ (2 * Real.pi - γ₁) ∧
        c * 1 ≤ (z * Complex.sectorRay φ 1).re) →
      Tendsto (fun R : ℝ ↦ ∫ φ in a..b, hankelArc g R φ) atTop (𝓝 0) := fun a b hab hcond ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun R : ℝ ↦ (b - a) * (Real.exp (-c * R) * K))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))).mul_const K).const_mul _)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (-c * R) * K)
      fun φ hφ ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring)
    obtain ⟨hφ_arc, hφ_re⟩ := hcond φ ⟨(Set.uIoc_of_le hab ▸ hφ).1.le, (Set.uIoc_of_le hab ▸ hφ).2⟩
    have hreR : (z * arcPt R φ).re = R * (z * Complex.sectorRay φ 1).re := by
      rw [show z * arcPt R φ = (R : ℂ) * (z * Complex.sectorRay φ 1) by
          dsimp only [arcPt]; rw [Complex.sectorRay_def]; simp; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show hankelArc g R φ =
        (Complex.I * Complex.exp (-(z * arcPt R φ))) • (arcPt R φ • A.resolvent (arcPt R φ)) by
        dsimp only [hankelArc, g, dunfordG₀]; rw [smul_smul, smul_smul]; congr 1; ring,
      norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, Complex.neg_re, hreR]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (hbound _ (notMem_closedSector_of_arc (by linarith [hA.nonneg] : 0 ≤ (ω + γ₁) / 2)
        (by linarith) (by linarith) (lt_of_lt_of_le zero_lt_one hR) hφ_arc))
      (norm_nonneg _) (Real.exp_nonneg _)
  have hout1 := hout_tend γ₁ γ₂ hγ₁₂ fun φ hφ ↦
    ⟨⟨hφ.1, by linarith [hφ.2]⟩, re_mul_sectorRay_ge hθ_lt zero_le_one
      (by rw [abs_of_nonneg (by linarith [hA.nonneg, hφ.1])]; exact hφ.2)⟩
  have hout2 := hout_tend (2 * Real.pi - γ₂) (2 * Real.pi - γ₁) (by linarith) fun φ hφ ↦
    ⟨⟨by linarith [hφ.1], hφ.2⟩,
      (by rw [Complex.sectorRay_def, Complex.sectorRay_def]
          simpa [sub_add_cancel] using
            congrArg ((1 : ℂ) * ·) (exp_add_two_pi_mul_I (φ - 2 * Real.pi)) :
        Complex.sectorRay φ 1 = Complex.sectorRay (φ - 2 * Real.pi) 1) ▸
        re_mul_sectorRay_ge hθ_lt zero_le_one
          (abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2, hA.nonneg, hωγ₁]⟩)⟩
  have hlim_lhs : Tendsto (fun R : ℝ ↦
        ((∫ t in (1 : ℝ)..R, hankelRay g γ₁ t) - (∫ t in (1 : ℝ)..R, hankelRay g γ₂ t)) + F 1)
      atTop (𝓝 (hankelInt g γ₁ 1 - hankelInt g γ₂ 1)) := by
    rw [show hankelInt g γ₁ 1 - hankelInt g γ₂ 1 =
        ((∫ t in Set.Ioi (1 : ℝ), hankelRay g γ₁ t) - ∫ t in Set.Ioi (1 : ℝ), hankelRay g γ₂ t) +
          F 1 by dsimp only [hankelInt]; rw [← harc_split]; abel]
    exact ((intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_hankelRay_dunfordG₀ hA hωγ₁ hγ₁π zero_lt_one
        (Complex.openSector_mono (by linarith) hz)) tendsto_id).sub
      (intervalIntegral_tendsto_integral_Ioi 1
        (integrableOn_hankelRay_dunfordG₀ hA hωγ₂ hγ₂π zero_lt_one hz) tendsto_id)).add
      tendsto_const_nhds
  exact eq_of_sub_eq_zero (tendsto_nhds_unique hlim_lhs
    ((by simpa only [add_zero] using hout1.add hout2 : Tendsto F atTop (𝓝 0)).congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hR_eq R hR).symm)))

private lemma hasDerivAt_exp_neg_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w e : ℂ) (R : E) (z : ℂ) :
    HasDerivAt (fun u : ℂ ↦ e • (Complex.exp (-(u * w)) • R))
      (-(e • ((w * Complex.exp (-(z * w))) • R))) z := by
  have h1 : HasDerivAt (fun u : ℂ ↦ -(u * w)) (-w) z := by
    simpa only [mul_one, neg_mul] using ((hasDerivAt_id z).const_mul (-w)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp; ring)
  convert ((h1.cexp).smul_const R).const_smul e using 1
  rw [smul_smul, smul_smul, ← _root_.neg_smul]; congr 1; ring

private lemma hasDerivAt_dunfordSemigroupOpAt {A : X →ₗ.[ℂ] X} {ω γ ρ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (hρ : 0 < ρ) {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.openSector (Real.pi / 2 - γ)) :
    HasDerivAt (A.dunfordSemigroupOpAt γ ρ)
      (-((2 * Real.pi * Complex.I : ℂ)⁻¹ • hankelInt (dunfordG₁ A z₀) γ ρ)) z₀ := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨δ, hδ, c, hc, _, hre_ball⟩ := exists_uniform_re_mul_sectorRay_bound hγ0.le hz₀
  have hd_ray : HasDerivAt (fun z ↦ ∫ t in Set.Ioi ρ, hankelRay (dunfordG₀ A z) γ t)
      (∫ t in Set.Ioi ρ, -hankelRay (dunfordG₁ A z₀) γ t) z₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z t ↦ -hankelRay (dunfordG₁ A z) γ t)
      (bound := fun t : ℝ ↦ (2 * K) * Real.exp (-(c * t))) (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun z ↦ ((continuousOn_hankelRay_dunfordG₀ hA hωγ hγπ z).mono
        (Set.Ioi_subset_Ioi hρ.le)).aestronglyMeasurable measurableSet_Ioi)
      (integrableOn_hankelRay_dunfordG₀ hA hωγ hγπ hρ hz₀)
      (((continuousOn_hankelRay_dunfordG₁ hA hωγ hγπ z₀).neg.mono
        (Set.Ioi_subset_Ioi hρ.le)).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ρ < t) z hz
          rw [norm_neg]
          exact norm_hankelRay_dunfordG₁_le hωγ hγπ hγ0 (lt_trans hρ ht) hbound
            (fun σ hσ ↦ hre_ball z hz t (lt_trans hρ ht).le σ hσ))
      (by simpa only [neg_mul] using
        (integrableOn_exp_mul_Ioi (a := -c) (by linarith) ρ).const_mul (2 * K))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
          exact ((hasDerivAt_exp_neg_mul_smul (Complex.sectorRay (-γ) t)
            (Complex.exp (-(γ : ℂ) * Complex.I)) (A.resolvent (Complex.sectorRay (-γ) t)) z).sub
            (hasDerivAt_exp_neg_mul_smul (Complex.sectorRay γ t) (Complex.exp ((γ : ℂ) * Complex.I))
              (A.resolvent (Complex.sectorRay γ t)) z)).congr_deriv
            (by dsimp only [hankelRay, dunfordG₁]; abel))).2
  have hd_arc : HasDerivAt (fun z ↦ ∫ φ in γ..(2 * Real.pi - γ), hankelArc (dunfordG₀ A z) ρ φ)
      (∫ φ in γ..(2 * Real.pi - γ), -hankelArc (dunfordG₁ A z₀) ρ φ) z₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z φ ↦ -hankelArc (dunfordG₁ A z) ρ φ)
      (bound := fun _ : ℝ ↦ ρ * Real.exp ((‖z₀‖ + δ) * ρ) * K) (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun z ↦ ((continuousOn_hankelArc_dunfordG₀ hA hωγ hγπ hρ z).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (continuousOn_hankelArc_dunfordG₀ hA hωγ hγπ hρ z₀).intervalIntegrable
      (((continuousOn_hankelArc_dunfordG₁ hA hωγ hγπ hρ z₀).neg.mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun φ hφ z hz ↦ by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + δ := by
          have h1 : ‖z - z₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
          have h2 := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at h2; linarith
        rw [norm_neg]
        exact norm_hankelArc_dunfordG₁_le hA.nonneg hωγ hγπ hρ ⟨hφ.1.le, hφ.2⟩ hz_norm hbound)
      intervalIntegrable_const
      (Eventually.of_forall fun φ _ z _ ↦
        hasDerivAt_exp_neg_mul_smul (arcPt ρ φ) (Complex.I * arcPt ρ φ)
          (A.resolvent (arcPt ρ φ)) z)).2
  refine (((hd_ray.add hd_arc).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by
      simpa only [Pi.smul_apply, Pi.add_apply] using
        dunfordSemigroupOpAt_eq_hankelInt A γ ρ z)).congr_deriv ?_
  dsimp only [hankelInt]
  simp only [integral_neg, intervalIntegral.integral_neg, ← neg_add, _root_.smul_neg]

/-- The derivative of `A.dunfordSemigroupOp γ` at $z \in \Sigma_{\pi/2 - \gamma}$ is given by the
absolutely convergent ray integral over $\Gamma_\gamma$ (with the $1/w$ singularity cancelled by
the factor $-w$). -/
theorem hasDerivAt_dunfordSemigroupOp {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    HasDerivAt (A.dunfordSemigroupOp γ)
      (-((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ t in Set.Ioi (0 : ℝ),
          (Complex.sectorRay (-γ) t * Complex.exp (-(z * Complex.sectorRay (-γ) t)) *
            Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) t) -
          (Complex.sectorRay γ t * Complex.exp (-(z * Complex.sectorRay γ t)) *
            Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ t))) z := by
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  have hderiv_eq : ∀ ρ : ℝ, 0 < ρ → deriv (A.dunfordSemigroupOp γ) z =
      -((2 * Real.pi * Complex.I : ℂ)⁻¹ • hankelInt (dunfordG₁ A z) γ ρ) := fun ρ hρ ↦ by
    have hev : A.dunfordSemigroupOp γ =ᶠ[𝓝 z] A.dunfordSemigroupOpAt γ ρ := by
      filter_upwards [(Complex.isOpen_openSector (Real.pi / 2 - γ)).mem_nhds hz] with w hw
      exact dunfordSemigroupOpAt_eq_of_pos hA hωγ hγπ zero_lt_one hρ hw
    rw [hev.deriv_eq, (hasDerivAt_dunfordSemigroupOpAt hA hωγ hγπ hρ hz).deriv]
  have hray_tend : Tendsto (fun ρ : ℝ ↦ ∫ t in Set.Ioi ρ, hankelRay (dunfordG₁ A z) γ t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), hankelRay (dunfordG₁ A z) γ t)) :=
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun ρ t ↦ (Set.Ioi ρ).indicator (hankelRay (dunfordG₁ A z) γ) t)
      (bound := fun t : ℝ ↦ ‖hankelRay (dunfordG₁ A z) γ t‖)
      (Eventually.of_forall fun _ ↦ ((continuousOn_hankelRay_dunfordG₁ hA hωγ hγπ z)
        |>.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi)
      (Eventually.of_forall fun ρ ↦ Eventually.of_forall fun t ↦ by
        by_cases hρt : ρ < t <;> simp [Set.indicator, hρt])
      (integrableOn_hankelRay_dunfordG₁ hA hωγ hγπ le_rfl hz).norm
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          exact tendsto_const_nhds.congr' <| by
            filter_upwards [Ioo_mem_nhdsGT ht] with ρ hρ
            exact (Set.indicator_of_mem hρ.2 _).symm)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
            Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hρ.le)])
  have harc_tend : Tendsto
      (fun ρ : ℝ ↦ ∫ φ in γ..(2 * Real.pi - γ), hankelArc (dunfordG₁ A z) ρ φ) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun ρ : ℝ ↦ (2 * Real.pi - 2 * γ) * (ρ * Real.exp (‖z‖ * ρ) * K))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using ((by fun_prop : Continuous fun ρ : ℝ ↦
          (2 * Real.pi - 2 * γ) * (ρ * Real.exp (‖z‖ * ρ) * K)).tendsto 0).mono_left
          nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ρ * Real.exp (‖z‖ * ρ) * K)
      fun φ hφ ↦ ?_).trans_eq (by rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
    exact norm_hankelArc_dunfordG₁_le hA.nonneg hωγ hγπ hρ ⟨hφ.1.le, hφ.2⟩ le_rfl hbound
  have heq_deriv : deriv (A.dunfordSemigroupOp γ) z =
      -((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), hankelRay (dunfordG₁ A z) γ t) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact hderiv_eq ρ hρ))
      (by simpa only [add_zero] using
        ((hray_tend.add harc_tend).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).neg :
        Tendsto (fun ρ : ℝ ↦ -((2 * Real.pi * Complex.I : ℂ)⁻¹ • hankelInt (dunfordG₁ A z) γ ρ))
          (𝓝[>] 0) _)
  refine (hasDerivAt_dunfordSemigroupOpAt hA hωγ hγπ zero_lt_one hz).differentiableAt.hasDerivAt
    |>.congr_deriv ?_
  rw [show deriv (A.dunfordSemigroupOpAt γ 1) z = deriv (A.dunfordSemigroupOp γ) z from rfl,
    heq_deriv]; congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    dsimp only [hankelRay, dunfordG₁]; rw [smul_smul, smul_smul]; congr 2 <;> ring

/-- Explicit ray-integral formula for `deriv (A.dunfordSemigroupOp γ) z`. -/
theorem deriv_dunfordSemigroupOp_eq_rayIntegral {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    deriv (A.dunfordSemigroupOp γ) z =
      -((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ t in Set.Ioi (0 : ℝ),
          (Complex.sectorRay (-γ) t * Complex.exp (-(z * Complex.sectorRay (-γ) t)) *
            Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) t) -
          (Complex.sectorRay γ t * Complex.exp (-(z * Complex.sectorRay γ t)) *
            Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ t)) :=
  (hasDerivAt_dunfordSemigroupOp hA hωγ hγπ hz).deriv

/-- The Dunford–Hankel semigroup operator `A.dunfordSemigroupOp γ` is holomorphic on
$\Sigma_{\pi/2 - \gamma}$. -/
theorem differentiableOn_dunfordSemigroupOp {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) :
    DifferentiableOn ℂ (A.dunfordSemigroupOp γ) (Complex.openSector (Real.pi / 2 - γ)) :=
  fun _ hz ↦ (hasDerivAt_dunfordSemigroupOp hA hωγ hγπ hz).differentiableAt.differentiableWithinAt

/-- The Dunford–Hankel semigroup operator `A.dunfordSemigroupOp γ` is uniformly bounded in
operator norm on every strictly smaller sector $\Sigma_\alpha$ ($\alpha < \pi/2 - \gamma$). -/
theorem exists_norm_dunfordSemigroupOp_le {A : X →ₗ.[ℂ] X} {ω γ α : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (hα : α < Real.pi / 2 - γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.openSector α, ‖A.dunfordSemigroupOp γ z‖ ≤ M := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  let c : ℝ := Real.cos (γ + max α 0)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [le_max_right α 0, Real.pi_pos],
    by linarith [max_lt hα (by linarith : (0 : ℝ) < Real.pi / 2 - γ)]⟩
  have h2pi : 0 ≤ 2 * Real.pi - 2 * γ := by linarith [Real.pi_pos]
  refine ⟨(2 * Real.pi)⁻¹ * (2 * K / c + (2 * Real.pi - 2 * γ) * (Real.exp 1 * K)),
    by positivity, fun z hz ↦ ?_⟩
  obtain ⟨hz0, hzarg⟩ := Complex.mem_openSector_iff.mp hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hρ_pos : 0 < ‖z‖⁻¹ := inv_pos.mpr hz_pos
  rw [dunfordSemigroupOp_def,
    dunfordSemigroupOpAt_eq_of_pos hA hωγ hγπ zero_lt_one hρ_pos (Complex.openSector_mono hα.le hz),
    dunfordSemigroupOpAt_eq_hankelInt, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · have hcos_ge : c ≤ Real.cos (γ + |z.arg|) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [abs_nonneg z.arg])
        (by linarith [max_lt hα (by linarith : (0 : ℝ) < Real.pi / 2 - γ), Real.pi_pos])
        (by linarith [le_max_left α 0])
    calc ‖∫ t in Set.Ioi ‖z‖⁻¹, hankelRay (dunfordG₀ A z) γ t‖
        ≤ ∫ t in Set.Ioi ‖z‖⁻¹, (2 * K / ‖z‖⁻¹) * Real.exp (-(c * ‖z‖) * t) :=
          norm_integral_le_of_norm_le
            ((integrableOn_exp_mul_Ioi (a := -(c * ‖z‖)) (by nlinarith) ‖z‖⁻¹).const_mul _)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ‖z‖⁻¹ < t)
                simpa only [neg_mul] using norm_hankelRay_dunfordG₀_le hωγ hγπ hγ0 hK hρ_pos ht
                  hbound (fun σ hσ ↦ (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcos_ge hz_pos.le) (lt_trans hρ_pos ht).le).trans
                    (re_mul_sectorRay_ge (by linarith) (lt_trans hρ_pos ht).le hσ.le)))
      _ = (2 * K * ‖z‖) * (Real.exp (-(c * ‖z‖) * ‖z‖⁻¹) / (c * ‖z‖)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (a := -(c * ‖z‖)) (by nlinarith) ‖z‖⁻¹,
            div_inv_eq_mul]; ring
      _ ≤ (2 * K * ‖z‖) * (1 / (c * ‖z‖)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
            (by nlinarith [mul_inv_cancel₀ hz_pos.ne'])) (mul_pos hc hz_pos).le) (by positivity)
      _ = 2 * K / c := by field_simp [hc.ne', hz_pos.ne']
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp 1 * K)
      fun φ hφ ↦ ?_).trans_eq (by rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : γ ≤ 2 * Real.pi - γ)] at hφ
    simpa only [mul_inv_cancel₀ hz_pos.ne'] using
      norm_hankelArc_dunfordG₀_le (z := z) hA.nonneg hωγ hγπ hρ_pos ⟨hφ.1.le, hφ.2⟩ le_rfl hbound

private lemma ray_exp_neg {γ ρ σ : ℝ} {z : ℂ} (hγ0 : 0 < γ)
    (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) (hσ : |σ| = γ) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) • Complex.exp (-(z * Complex.sectorRay σ t)))
      (Set.Ioi ρ) volume ∧
    (∫ t in Set.Ioi ρ,
      Complex.exp ((σ : ℂ) * Complex.I) • Complex.exp (-(z * Complex.sectorRay σ t))) =
      Complex.exp (-(z * arcPt ρ σ)) / z := by
  have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
  have hc := cos_mul_norm_pos_of_mem_openSector hγ0.le hz
  let a : ℂ := -(z * Complex.exp ((σ : ℂ) * Complex.I))
  have hare : a.re < 0 := by
    have h1 : (z * Complex.sectorRay σ 1).re = -a.re := by
      dsimp only [a]; rw [Complex.sectorRay_def]; simp
    linarith [re_mul_sectorRay_ge (z := z) (by linarith [(Complex.mem_openSector_iff.mp hz).2])
      zero_le_one hσ.le]
  rw [show (fun t : ℝ ↦ Complex.exp ((σ : ℂ) * Complex.I) •
      Complex.exp (-(z * Complex.sectorRay σ t))) =
      fun t : ℝ ↦ Complex.exp ((σ : ℂ) * Complex.I) * Complex.exp (a * (t : ℂ)) by
    ext t; dsimp only [a]; rw [smul_eq_mul, Complex.sectorRay_def]; congr 2; ring]
  refine ⟨(integrableOn_exp_mul_complex_Ioi hare ρ).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hare ρ,
    show a * (ρ : ℂ) = -(z * arcPt ρ σ) by dsimp only [a, arcPt]; ring]
  have hne2 : Complex.exp ((σ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  dsimp only [a]; field_simp [hz0, hne2]

private lemma contour_exp_neg_eq_zero {γ ρ : ℝ} {z : ℂ} (hγ0 : 0 < γ)
    (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    hankelInt (fun w : ℂ ↦ Complex.exp (-(z * w))) γ ρ = 0 := by
  have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
  have h1 := ray_exp_neg (ρ := ρ) hγ0 hz (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  have h2 := ray_exp_neg (ρ := ρ) hγ0 hz (abs_of_pos hγ0)
  dsimp only [hankelInt, hankelRay, hankelArc]
  rw [integral_sub h1.1 h2.1, h1.2, h2.2]
  have harc_deriv : ∀ φ ∈ [[γ, 2 * Real.pi - γ]],
      HasDerivAt (fun ψ : ℝ ↦ -Complex.exp (-(z * arcPt ρ ψ)) / z)
        ((Complex.I * arcPt ρ φ) • Complex.exp (-(z * arcPt ρ φ))) φ := fun φ _ ↦ by
    have hpt : HasDerivAt (arcPt ρ) (Complex.I * arcPt ρ φ) φ :=
      (((((hasDerivAt_id φ).ofReal_comp).mul_const Complex.I).cexp).const_mul (ρ : ℂ)).congr_deriv
        (by simp [arcPt]; ring)
    refine (((hpt.const_mul (-z)).cexp).neg.div_const z |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply, neg_mul])).congr_deriv ?_
    rw [smul_eq_mul]; field_simp [hz0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt harc_deriv
    (by dsimp only [arcPt]; fun_prop : Continuous fun φ : ℝ ↦
      (Complex.I * arcPt ρ φ) • Complex.exp (-(z * arcPt ρ φ))).continuousOn.intervalIntegrable]
  dsimp only [arcPt]; rw [exp_two_pi_sub_mul_I, Complex.ofReal_neg]; ring

private lemma hankelInt_eq_of_eq_add_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g₁ g₂ : ℂ → E} {γ : ℝ} {z : ℂ} (v : E)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2) (hz : z ∈ Complex.openSector (Real.pi / 2 - γ))
    (hr₂ : IntegrableOn (hankelRay g₂ γ) (Set.Ioi 1) volume)
    (ha₂ : IntervalIntegrable (hankelArc g₂ 1) volume γ (2 * Real.pi - γ))
    (hray : ∀ t : ℝ, 1 < t → ∀ σ : ℝ, |σ| = γ →
      g₁ (Complex.sectorRay σ t) =
        g₂ (Complex.sectorRay σ t) + Complex.exp (-(z * Complex.sectorRay σ t)) • v)
    (harc : ∀ φ ∈ Set.Icc γ (2 * Real.pi - γ),
      g₁ (arcPt 1 φ) = g₂ (arcPt 1 φ) + Complex.exp (-(z * arcPt 1 φ)) • v) :
    hankelInt g₁ γ 1 = hankelInt g₂ γ 1 := by
  have h1 := (ray_exp_neg (ρ := 1) hγ0 hz (by rw [abs_neg, abs_of_pos hγ0])).1
  simp only [Complex.ofReal_neg] at h1
  rw [hankelInt_congr (g₂ := fun w ↦ g₂ w + Complex.exp (-(z * w)) • v)
      (by linarith [Real.pi_pos]) hγ0.le hray harc,
    hankelInt_add hr₂
      (((h1.sub (ray_exp_neg (ρ := 1) hγ0 hz (abs_of_pos hγ0)).1).smul_const v).congr
        (Eventually.of_forall fun _ ↦ by
          dsimp only [hankelRay, Pi.sub_apply]; rw [sub_smul, smul_assoc, smul_assoc]))
      ha₂ ((by dsimp only [arcPt]; fun_prop : Continuous fun φ : ℝ ↦
        (Complex.I * arcPt 1 φ) • (Complex.exp (-(z * arcPt 1 φ)) • v)).intervalIntegrable _ _),
    hankelInt_smul_const, contour_exp_neg_eq_zero hγ0 hz, zero_smul, add_zero]

private lemma hankelArc_inv_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℂ → ℂ) (v : ℂ → E) (φ : ℝ) :
    hankelArc (fun w ↦ (w⁻¹ * f w) • v w) ρ φ =
      (Complex.I * f (arcPt ρ φ)) • v (arcPt ρ φ) := by
  dsimp only [hankelArc]; rw [smul_smul]; congr 1
  rw [mul_assoc, ← mul_assoc (arcPt ρ φ), mul_inv_cancel₀ (arcPt_ne_zero hρ φ), one_mul]

private lemma integrableOn_hankelRay_inv_exp {γ s : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2)
    (hs : 0 < s) :
    IntegrableOn (hankelRay (fun w : ℂ ↦ w⁻¹ * Complex.exp (-((s : ℂ) * w))) γ)
      (Set.Ioi 1) volume := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  have hterm : ∀ σ : ℝ, |σ| = γ → IntegrableOn (fun t : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) •
        ((Complex.sectorRay σ t)⁻¹ * Complex.exp (-((s : ℂ) * Complex.sectorRay σ t))))
      (Set.Ioi 1) volume := fun σ hσ ↦
    (integrableOn_exp_mul_Ioi (a := -(s * Real.cos γ)) (by nlinarith) 1).mono'
      (ContinuousOn.aestronglyMeasurable (fun t (ht : 1 < t) ↦
        ((continuousAt_const (y := Complex.exp ((σ : ℂ) * Complex.I))).smul
          (((continuous_sectorRay σ).continuousAt.inv₀ (sectorRay_ne_zero (by linarith) σ)).mul
          (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
            (continuous_sectorRay σ).continuousAt).neg))).continuousWithinAt)
        measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          have hre : (-((s : ℂ) * Complex.sectorRay σ t)).re = -(s * Real.cos γ) * t := by
            rw [Complex.neg_re, show ((s : ℂ) * Complex.sectorRay σ t).re = s * t * Real.cos σ by
              rw [Complex.sectorRay_def]; simp [Complex.mul_re]; ring, ← Real.cos_abs σ, hσ]; ring
          rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv,
            Complex.norm_sectorRay σ (lt_trans zero_lt_one ht).le, Complex.norm_exp, hre,
            inv_mul_eq_div]
          exact div_le_self (Real.exp_nonneg _) ht.le)
  have h1 := hterm (-γ) (by rw [abs_neg, abs_of_pos hγ0]); simp only [Complex.ofReal_neg] at h1
  exact h1.sub (hterm γ (abs_of_pos hγ0))

private lemma contour_inv_mul_exp_neg_eq {γ s : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi / 2)
    (hs : 0 < s) :
    hankelInt (fun w : ℂ ↦ w⁻¹ * Complex.exp (-((s : ℂ) * w))) γ 1 =
      2 * Real.pi * Complex.I := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  let g : ℂ → ℂ := fun w ↦ w⁻¹ * Complex.exp (-((s : ℂ) * w))
  have harc_eq : ∀ {r : ℝ}, 0 < r → ∀ φ : ℝ,
      hankelArc g r φ = Complex.I * Complex.exp (-((s : ℂ) * arcPt r φ)) := fun hr φ ↦ by
    simpa only [smul_eq_mul, mul_one] using
      hankelArc_inv_mul_eq hr (fun w ↦ Complex.exp (-((s : ℂ) * w))) (fun _ ↦ (1 : ℂ)) φ
  have hsplit_circ : (∫ φ in (-γ)..γ, hankelArc g 1 φ) +
      (∫ φ in γ..(2 * Real.pi - γ), hankelArc g 1 φ) = 2 * Real.pi * Complex.I := by
    have harc_cont : Continuous (hankelArc g 1) := by
      rw [show hankelArc g 1 = fun φ ↦ Complex.I * Complex.exp (-((s : ℂ) * arcPt 1 φ)) from
        funext (harc_eq zero_lt_one)]; dsimp only [arcPt]; fun_prop
    have hper : Function.Periodic (hankelArc g 1) (2 * Real.pi) := fun φ ↦ by
      simp only [harc_eq zero_lt_one, arcPt, exp_add_two_pi_mul_I]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (harc_cont.intervalIntegrable _ _) (harc_cont.intervalIntegrable _ _)]
    have h1 := hper.intervalIntegral_add_eq (-γ) 0
    rw [show -γ + 2 * Real.pi = 2 * Real.pi - γ by ring, zero_add] at h1; rw [h1]
    have hc := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
      (R := 1) (c := 0) (f := fun w : ℂ ↦ Complex.exp (-((s : ℂ) * w))) zero_lt_one
      Set.countable_empty (by fun_prop : Continuous fun w : ℂ ↦
        Complex.exp (-((s : ℂ) * w))).continuousOn
      (fun w _ ↦ Complex.differentiableAt_exp.comp w
        (((differentiableAt_const _).mul differentiableAt_id).neg))
    simp only [sub_zero, smul_eq_mul, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hc
    rw [circleIntegral] at hc; rw [← hc]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, deriv_circleMap, hankelArc, g,
        arcPt, smul_eq_mul]; ring
  have hright_arc :
      (∫ φ in (-γ)..γ, hankelArc g 1 φ) = ∫ t in Set.Ioi (1 : ℝ), hankelRay g γ t := by
    have hR_eq : ∀ R : ℝ, 1 ≤ R → (∫ φ in (-γ)..γ, hankelArc g 1 φ) =
          (∫ t in (1 : ℝ)..R, hankelRay g γ t) + ∫ φ in (-γ)..γ, hankelArc g R φ := fun R hR ↦ by
      have hg_diff : ∀ r ∈ [[(1 : ℝ), R]], ∀ φ : ℝ, DifferentiableAt ℂ g (arcPt r φ) :=
        fun r hr φ ↦ ((differentiableAt_id (x := arcPt r φ)).inv
          (arcPt_ne_zero (lt_of_lt_of_le zero_lt_one ((Set.uIcc_of_le hR ▸ hr).1)) φ)).mul
          (Complex.differentiableAt_exp.comp _
            ((differentiableAt_const _).mul differentiableAt_id).neg)
      have hcauchy := polar_sector_cauchy zero_lt_one (lt_of_lt_of_le zero_lt_one hR)
        (g := g) (a := -γ) (b := γ) fun r hr φ _ ↦ hg_diff r hr φ
      simp only [smul_eq_mul, Complex.ofReal_neg] at hcauchy
      have h1 := intervalIntegrable_ray_term (g := g) (φ := -γ) fun t ht ↦ hg_diff t ht (-γ)
      simp only [Complex.ofReal_neg] at h1
      rw [intervalIntegral.integral_sub h1
        (intervalIntegrable_ray_term (g := g) (φ := γ) fun t ht ↦ hg_diff t ht γ)]
      simp only [smul_eq_mul]; exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hcauchy]; ring)
    have hout_tend : Tendsto (fun R : ℝ ↦ ∫ φ in (-γ)..γ, hankelArc g R φ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun R : ℝ ↦ (2 * γ) * Real.exp (-(s * Real.cos γ) * R))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
          simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
            (by nlinarith : -(s * Real.cos γ) < 0))).const_mul (2 * γ))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Real.exp (-(s * Real.cos γ) * R)) fun φ hφ ↦ ?_).trans_eq
        (by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring)
      rw [Set.uIoc_of_le (by linarith : -γ ≤ γ)] at hφ
      have hcos_ge : Real.cos γ ≤ Real.cos φ := by
        rw [← Real.cos_abs φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          (abs_le.mpr ⟨hφ.1.le, hφ.2⟩)
      rw [harc_eq hR0, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp,
        show (-((s : ℂ) * arcPt R φ)).re = -(s * R * Real.cos φ) by
          dsimp only [arcPt]; simp [Complex.mul_re]; ring]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hs hR0])
    have hint_g : IntegrableOn (hankelRay g γ) (Set.Ioi 1) volume :=
      integrableOn_hankelRay_inv_exp hγ0 hγπ hs
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact hR_eq R hR))
      (by simpa only [add_zero, id_eq] using
        (intervalIntegral_tendsto_integral_Ioi 1 hint_g tendsto_id).add hout_tend)
  dsimp only [hankelInt]; rw [← hright_arc, hsplit_circ]

private lemma dunfordSemigroupOp_apply_mem_domain_and_eq {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) (x : X) :
    ∃ hmem : A.dunfordSemigroupOp γ z x ∈ A.domain,
      A ⟨A.dunfordSemigroupOp γ z x, hmem⟩ = -(deriv (A.dunfordSemigroupOp γ) z) x := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hneg1 : (-1 : ℂ) ∈ A.continuousResolventSet := hA.mem_resolventSet <| by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    exact ⟨by norm_num, by rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos]; exact hA.lt_pi⟩
  let g₀ := dunfordG₀ A z; let g₁ := dunfordG₁ A z
  have hint0 := integrableOn_hankelRay_dunfordG₀ hA hωγ hγπ zero_lt_one hz
  have hint1 := integrableOn_hankelRay_dunfordG₁ hA hωγ hγπ zero_le_one hz
  have harc0 : IntervalIntegrable (hankelArc g₀ 1) volume γ (2 * Real.pi - γ) :=
    (continuousOn_hankelArc_dunfordG₀ hA hωγ hγπ zero_lt_one z).intervalIntegrable
  have harc1 : IntervalIntegrable (hankelArc g₁ 1) volume γ (2 * Real.pi - γ) :=
    (continuousOn_hankelArc_dunfordG₁ hA hωγ hγπ zero_lt_one z).intervalIntegrable
  let L : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) := ContinuousLinearMap.compL ℂ X X X (-A.resolvent (-1))
  have hres_id : ∀ w ∈ A.continuousResolventSet,
      L (g₀ w + g₁ w) = g₀ w + Complex.exp (-(z * w)) • (-A.resolvent (-1)) := fun w hw ↦ by
    rw [show g₀ w + g₁ w = Complex.exp (-(z * w)) • ((w - (-1)) • A.resolvent w) by
      dsimp only [g₁, g₀, dunfordG₁, dunfordG₀]; rw [smul_smul, ← add_smul]; congr 1; ring,
      L.map_smul, L.map_smul]
    change Complex.exp (-(z * w)) • ((w - (-1)) • ((-A.resolvent (-1)) ∘L A.resolvent w)) = _
    rw [ContinuousLinearMap.neg_comp, _root_.smul_neg,
      (LinearPMap.resolvent_sub_resolvent hneg1 hw).symm,
      neg_sub, smul_sub, _root_.smul_neg, sub_eq_add_neg]
  have hcomp_eq : L (A.dunfordSemigroupOp γ z - deriv (A.dunfordSemigroupOp γ) z) =
      A.dunfordSemigroupOp γ z := by
    change L (A.dunfordSemigroupOpAt γ 1 z - deriv (A.dunfordSemigroupOpAt γ 1) z) =
      A.dunfordSemigroupOpAt γ 1 z
    rw [(hasDerivAt_dunfordSemigroupOpAt hA hωγ hγπ zero_lt_one hz).deriv,
      dunfordSemigroupOpAt_eq_hankelInt, sub_neg_eq_add, ← smul_add,
      ← hankelInt_add hint0 hint1 harc0 harc1, L.map_smul,
      hankelInt_comp_clm L
        ((hint0.add hint1).congr_fun (fun _ _ ↦ by
          dsimp only [hankelRay, Pi.add_apply]; simp only [smul_add]; abel) measurableSet_Ioi)
        ((harc0.add harc1).congr fun _ _ ↦ by dsimp only [hankelArc, Pi.add_apply]; rw [smul_add])]
    congr 1
    exact hankelInt_eq_of_eq_add_exp_smul (-A.resolvent (-1)) hγ0 hγπ hz hint0 harc0
      (fun u hu σ hσ ↦ hres_id _ (sectorRay_mem_resolventSet hA hωγ hγπ (lt_trans zero_lt_one hu)
        hσ))
      (fun φ hφ ↦ hres_id _ (arcPt_mem_resolventSet hA hωγ hγπ zero_lt_one hφ))
  have hx_eq : A.resolvent (-1) ((deriv (A.dunfordSemigroupOp γ) z) x -
      A.dunfordSemigroupOp γ z x) = A.dunfordSemigroupOp γ z x := by
    have h := congrFun (congrArg DFunLike.coe hcomp_eq) x
    simp only [L, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      _root_.neg_apply, _root_.sub_apply] at h
    rw [← (A.resolvent (-1)).map_neg, neg_sub] at h; exact h
  have hmem : A.dunfordSemigroupOp γ z x ∈ A.domain :=
    hx_eq ▸ LinearPMap.resolvent_mem_domain hneg1 _
  refine ⟨hmem, ?_⟩
  have hres := LinearPMap.smul_sub_apply_resolvent hneg1
    ((deriv (A.dunfordSemigroupOp γ) z) x - A.dunfordSemigroupOp γ z x)
  rw [show (⟨A.resolvent (-1) _, LinearPMap.resolvent_mem_domain hneg1 _⟩ : A.domain) =
      ⟨A.dunfordSemigroupOp γ z x, hmem⟩ from Subtype.ext hx_eq, hx_eq, neg_one_smul] at hres
  exact eq_of_sub_eq_zero (by rw [sub_neg_eq_add]; calc
    A ⟨A.dunfordSemigroupOp γ z x, hmem⟩ + (deriv (A.dunfordSemigroupOp γ) z) x
      = -(-A.dunfordSemigroupOp γ z x - A ⟨A.dunfordSemigroupOp γ z x, hmem⟩ -
          ((deriv (A.dunfordSemigroupOp γ) z) x - A.dunfordSemigroupOp γ z x)) := by abel
    _ = 0 := by rw [hres, sub_self, neg_zero])

/-- For a sectorial operator $A$ of angle $\omega < \gamma < \pi/2$ and
$z \in \Sigma_{\pi/2 - \gamma}$, every vector $e^{-z A} x$ lies in the domain $D(A)$. -/
theorem dunfordSemigroupOp_apply_mem_domain {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) (x : X) :
    A.dunfordSemigroupOp γ z x ∈ A.domain :=
  (dunfordSemigroupOp_apply_mem_domain_and_eq hA hωγ hγπ hz x).1

/-- For a sectorial operator $A$ of angle $\omega < \gamma < \pi/2$ and
$z \in \Sigma_{\pi/2 - \gamma}$, the operator $A$ applied to $e^{-z A} x$ equals
$-\frac{\mathrm{d}}{\mathrm{d}z}(e^{-z A}) x$. -/
theorem apply_dunfordSemigroupOp_eq_neg_deriv {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) (x : X) :
    A ⟨A.dunfordSemigroupOp γ z x, dunfordSemigroupOp_apply_mem_domain hA hωγ hγπ hz x⟩ =
      -(deriv (A.dunfordSemigroupOp γ) z) x :=
  (dunfordSemigroupOp_apply_mem_domain_and_eq hA hωγ hγπ hz x).2

/-- For $x \in D(A)$, differentiating `A.dunfordSemigroupOp γ` at $z \in \Sigma_{\pi/2 - \gamma}$
intertwines with $-A$: $\frac{\mathrm{d}}{\mathrm{d}z}(e^{-z A}) x = -e^{-z A} (A x)$. -/
theorem deriv_dunfordSemigroupOp_apply_of_mem_domain {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) (x : A.domain) :
    (deriv (A.dunfordSemigroupOp γ) z) (x : X) = -A.dunfordSemigroupOp γ z (A x) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  let evX := ContinuousLinearMap.apply ℂ X (x : X)
  let evAx := ContinuousLinearMap.apply ℂ X (A x)
  have hint0 := integrableOn_hankelRay_dunfordG₀ hA hωγ hγπ zero_lt_one hz
  have hint1 := integrableOn_hankelRay_dunfordG₁ hA hωγ hγπ zero_le_one hz
  have hpt : ∀ w ∈ A.continuousResolventSet,
      evX (dunfordG₁ A z w) = evAx (dunfordG₀ A z w) + Complex.exp (-(z * w)) • (x : X) :=
    fun w hw ↦ by
      have h1 := LinearPMap.resolvent_smul_sub_apply hw x
      rw [(A.resolvent w).map_sub, (A.resolvent w).map_smul] at h1
      change (w * Complex.exp (-(z * w))) • A.resolvent w (x : X) =
        Complex.exp (-(z * w)) • A.resolvent w (A x) + Complex.exp (-(z * w)) • (x : X)
      rw [mul_comm, mul_smul, eq_add_of_sub_eq h1, add_comm (x : X), smul_add]
  change evX (deriv (A.dunfordSemigroupOpAt γ 1) z) = -evAx (A.dunfordSemigroupOpAt γ 1 z)
  rw [(hasDerivAt_dunfordSemigroupOpAt hA hωγ hγπ zero_lt_one hz).deriv,
    dunfordSemigroupOpAt_eq_hankelInt, evX.map_neg, evX.map_smul, evAx.map_smul,
    hankelInt_comp_clm evX hint1
      (continuousOn_hankelArc_dunfordG₁ hA hωγ hγπ zero_lt_one z).intervalIntegrable,
    hankelInt_comp_clm evAx hint0
      (continuousOn_hankelArc_dunfordG₀ hA hωγ hγπ zero_lt_one z).intervalIntegrable]
  congr 2
  refine hankelInt_eq_of_eq_add_exp_smul (x : X) hγ0 hγπ hz
    ((evAx.integrable_comp hint0).congr (Eventually.of_forall fun _ ↦ by
      dsimp only [hankelRay, Function.comp_apply]; simp only [evAx.map_sub, evAx.map_smul]))
    (((evAx.continuous.comp_continuousOn
      (continuousOn_hankelArc_dunfordG₀ hA hωγ hγπ zero_lt_one z)).intervalIntegrable).congr
      fun _ _ ↦ by dsimp only [hankelArc, Function.comp_apply]; rw [evAx.map_smul])
    (fun u hu σ hσ ↦ hpt _ (sectorRay_mem_resolventSet hA hωγ hγπ (lt_trans zero_lt_one hu) hσ))
    (fun φ hφ ↦ hpt _ (arcPt_mem_resolventSet hA hωγ hγπ zero_lt_one hφ))

private lemma tendsto_dunfordSemigroupOp_apply_of_mem_domain {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (x : A.domain) :
    Tendsto (fun s : ℝ ↦ A.dunfordSemigroupOp γ (s : ℂ) (x : X)) (𝓝[>] 0) (𝓝 (x : X)) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hγ_le : γ ≤ 2 * Real.pi - γ := by linarith [Real.pi_pos]
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  let y : X := A x; let evY : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X y
  let gRem : ℝ → ℂ → X := fun s w ↦ (w⁻¹ * Complex.exp (-((s : ℂ) * w))) • A.resolvent w y
  have hremRay_norm : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 < t →
      ‖hankelRay (gRem s) γ t‖ ≤ (2 * K * ‖y‖) * t ^ (-2 : ℝ) := fun s hs t ht ↦
    (norm_hankelRay_le (C := (K * ‖y‖) * t ^ (-2 : ℝ)) hγ0 fun σ hσ ↦ by
      have hexp_le : ‖Complex.exp (-((s : ℂ) * Complex.sectorRay σ t))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff,
          show (-((s : ℂ) * Complex.sectorRay σ t)).re = -(s * t * Real.cos σ) by
            rw [Complex.sectorRay_def]; simp [Complex.mul_re]; ring, ← Real.cos_abs σ, hσ]
        nlinarith [mul_nonneg hs ht.le, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩]
      dsimp only [gRem]
      rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_inv,
        Complex.norm_sectorRay σ ht.le]
      calc t⁻¹ * ‖Complex.exp (-((s : ℂ) * Complex.sectorRay σ t))‖ *
              ‖A.resolvent (Complex.sectorRay σ t) y‖
          ≤ (t⁻¹ * 1) * ((K / t) * ‖y‖) := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le
              (by positivity)) ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_resolvent_sectorRay_le hωγ hγπ ht hσ hbound)
                (norm_nonneg _))) (norm_nonneg _) (by positivity)
        _ = (K * ‖y‖) * t ^ (-2 : ℝ) := by
            rw [Real.rpow_neg ht.le, Real.rpow_two]; field_simp [ht.ne']).trans_eq (by ring)
  have hremRay_cont : ∀ s : ℝ, ContinuousOn (hankelRay (gRem s) γ) (Set.Ioi 0) := fun s ↦
    (evY.continuous.comp_continuousOn (continuousOn_hankelRay_smul_resolvent hA hωγ hγπ
      (f := fun w ↦ w⁻¹ * Complex.exp (-((s : ℂ) * w))) fun σ _ _ ht ↦
        ((continuous_sectorRay σ).continuousAt.inv₀ (sectorRay_ne_zero ht σ)).mul
          (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (continuous_sectorRay σ).continuousAt).neg))).congr
      fun _ _ ↦ by dsimp only [Function.comp_apply, hankelRay, gRem, evY]; simp
  have hremRay_int : ∀ s : ℝ, 0 ≤ s → ∀ ρ : ℝ, 0 < ρ →
      IntegrableOn (hankelRay (gRem s) γ) (Set.Ioi ρ) volume := fun s hs ρ hρ ↦
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ).const_mul _).mono'
      (((hremRay_cont s).mono (Set.Ioi_subset_Ioi hρ.le)).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ρ < t)
          exact hremRay_norm s hs t (lt_trans hρ ht))
  have hremArc_cont : ∀ s : ℝ, ContinuousOn (hankelArc (gRem s) 1) [[γ, 2 * Real.pi - γ]] :=
    fun s ↦ (evY.continuous.comp_continuousOn (continuousOn_hankelArc_smul_resolvent hA hωγ hγπ
      zero_lt_one (f := fun w ↦ w⁻¹ * Complex.exp (-((s : ℂ) * w))) fun φ _ ↦ by
        have hw : Continuous (arcPt 1) := by fun_prop
        exact (hw.continuousAt.inv₀ (arcPt_ne_zero zero_lt_one φ)).mul
          (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul hw.continuousAt).neg))).congr
      fun _ _ ↦ by dsimp only [Function.comp_apply, hankelArc, gRem, evY]; simp
  have hdecomp : ∀ s : ℝ, 0 < s → A.dunfordSemigroupOp γ (s : ℂ) (x : X) =
      (x : X) + (2 * Real.pi * Complex.I : ℂ)⁻¹ • hankelInt (gRem s) γ 1 := fun s hs ↦ by
    let ev := ContinuousLinearMap.apply ℂ X (x : X)
    let gS : ℂ → ℂ := fun w ↦ w⁻¹ * Complex.exp (-((s : ℂ) * w))
    have harcS : IntervalIntegrable (hankelArc (fun w ↦ gS w • (x : X)) 1) volume γ
        (2 * Real.pi - γ) := by
      rw [show hankelArc (fun w ↦ gS w • (x : X)) 1 =
          fun φ ↦ (Complex.I * Complex.exp (-((s : ℂ) * arcPt 1 φ))) • (x : X) from
        funext (hankelArc_inv_mul_eq zero_lt_one _ (fun _ ↦ (x : X)))]
      exact (by dsimp only [arcPt]; fun_prop : Continuous _).intervalIntegrable _ _
    have hpt : ∀ w ∈ A.continuousResolventSet, w ≠ 0 →
        ev (dunfordG₀ A (s : ℂ) w) = gS w • (x : X) + gRem s w := fun w hw hw0 ↦ by
      have h1 := LinearPMap.resolvent_smul_sub_apply hw x
      rw [(A.resolvent w).map_sub, (A.resolvent w).map_smul] at h1
      change Complex.exp (-((s : ℂ) * w)) • A.resolvent w (x : X) = _
      rw [show A.resolvent w (x : X) = w⁻¹ • (x : X) + w⁻¹ • A.resolvent w y by
        rw [← smul_add, ← eq_add_of_sub_eq h1, smul_smul, inv_mul_cancel₀ hw0, one_smul],
        smul_add, smul_smul, smul_smul, mul_comm (Complex.exp _)]
    change ev (A.dunfordSemigroupOp γ (s : ℂ)) = _
    rw [dunfordSemigroupOp_def, dunfordSemigroupOpAt_eq_hankelInt, ev.map_smul,
      hankelInt_comp_clm ev (integrableOn_hankelRay_dunfordG₀ hA hωγ hγπ zero_lt_one
        (Complex.ofReal_mem_openSector hs (by linarith)))
        (continuousOn_hankelArc_dunfordG₀ hA hωγ hγπ zero_lt_one (s : ℂ)).intervalIntegrable,
      hankelInt_congr (g₂ := fun w ↦ gS w • (x : X) + gRem s w) hγ_le hγ0.le
        (fun t ht σ hσ ↦ hpt _ (sectorRay_mem_resolventSet hA hωγ hγπ (lt_trans zero_lt_one ht) hσ)
          (sectorRay_ne_zero (lt_trans zero_lt_one ht) σ))
        (fun φ hφ ↦ hpt _ (arcPt_mem_resolventSet hA hωγ hγπ zero_lt_one hφ)
          (arcPt_ne_zero zero_lt_one φ)),
      hankelInt_add (((integrableOn_hankelRay_inv_exp hγ0 hγπ hs).smul_const (x : X)).congr
        (Eventually.of_forall fun _ ↦ by
          dsimp only [hankelRay]; rw [sub_smul, smul_assoc, smul_assoc]))
        (hremRay_int s hs.le 1 zero_lt_one) harcS (hremArc_cont s).intervalIntegrable,
      hankelInt_smul_const, smul_add, smul_smul, contour_inv_mul_exp_neg_eq hγ0 hγπ hs,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  have hray_tend : Tendsto (fun s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), hankelRay (gRem s) γ t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), hankelRay (gRem 0) γ t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun t : ℝ ↦ (2 * K * ‖y‖) * t ^ (-2 : ℝ))
      (Eventually.of_forall fun s ↦ ((hremRay_cont s).mono
        (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          exact hremRay_norm s hs.le t (lt_trans zero_lt_one ht))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          exact ((by dsimp only [hankelRay, gRem]; fun_prop :
            Continuous fun s : ℝ ↦ hankelRay (gRem s) γ t).tendsto 0).mono_left nhdsWithin_le_nhds)
  have harc_tend : Tendsto (fun s : ℝ ↦ ∫ φ in γ..(2 * Real.pi - γ), hankelArc (gRem s) 1 φ)
      (𝓝[>] 0) (𝓝 (∫ φ in γ..(2 * Real.pi - γ), hankelArc (gRem 0) 1 φ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : ℝ ↦ Real.exp 1 * K * ‖y‖)
      (Eventually.of_forall fun s ↦ ((hremArc_cont s).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
          refine Eventually.of_forall fun φ hφ ↦ ?_
          rw [Set.uIoc_of_le hγ_le] at hφ
          have hres : ‖A.resolvent (arcPt 1 φ)‖ ≤ K := by
            simpa only [div_one] using
              norm_resolvent_arc_le hA.nonneg hωγ hγπ zero_lt_one ⟨hφ.1.le, hφ.2⟩ hbound
          rw [hankelArc_inv_mul_eq zero_lt_one (fun w ↦ Complex.exp (-((s : ℂ) * w)))
            (fun w ↦ A.resolvent w y), norm_smul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_exp]
          exact (mul_le_mul (Real.exp_le_exp.mpr <| ((Complex.re_le_norm _).trans_eq (by
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
                norm_arcPt zero_lt_one, mul_one])).trans hs.2.le)
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hres
              (norm_nonneg _))) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring))
      intervalIntegrable_const
      (Eventually.of_forall fun φ _ ↦ ((by dsimp only [hankelArc, gRem]; fun_prop :
        Continuous fun s : ℝ ↦ hankelArc (gRem s) 1 φ).tendsto 0).mono_left nhdsWithin_le_nhds)
  have hrem0_zero : hankelInt (gRem 0) γ 1 = 0 := by
    have hI0_eq : ∀ ρ : ℝ, 1 ≤ ρ → hankelInt (gRem 0) γ 1 = hankelInt (gRem 0) γ ρ := fun ρ hρ ↦
      hankelInt_eq_of_pos zero_lt_one hρ (fun r hr φ hφ ↦
        (((differentiableAt_id (x := arcPt r φ)).inv
            (arcPt_ne_zero (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hρ ▸ hr).1) φ)).mul
          (Complex.differentiableAt_exp.comp _
            ((differentiableAt_const _).mul differentiableAt_id).neg)).smul
          (evY.differentiableAt.comp _ (A.analyticOnNhd_resolvent _
            (arcPt_mem_resolventSet hA hωγ hγπ
              (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hρ ▸ hr).1)
              (Set.uIcc_of_le hγ_le ▸ hφ))).differentiableAt))
        (hremRay_int 0 le_rfl 1 zero_lt_one)
    have hI0_tend : Tendsto (hankelInt (gRem 0) γ) atTop (𝓝 0) := by
      let M : ℝ := 2 * K * ‖y‖ + (2 * Real.pi - 2 * γ) * (K * ‖y‖)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun ρ : ℝ ↦ M * ρ⁻¹) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ?_ (by simpa using tendsto_inv_atTop_zero.const_mul M)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
      have h1 : ‖∫ t in Set.Ioi ρ, hankelRay (gRem 0) γ t‖ ≤ (2 * K * ‖y‖) * ρ⁻¹ :=
        (norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ0).const_mul _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ρ < t)
              exact hremRay_norm 0 le_rfl t (lt_trans hρ0 ht))).trans_eq <| by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hρ0,
            show ρ ^ ((-2 : ℝ) + 1) = ρ⁻¹ by norm_num; exact Real.rpow_neg_one ρ]; ring
      have h2 : ‖∫ φ in γ..(2 * Real.pi - γ), hankelArc (gRem 0) ρ φ‖ ≤
          (2 * Real.pi - 2 * γ) * (K * ‖y‖) * ρ⁻¹ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * ‖y‖ * ρ⁻¹)
          fun φ hφ ↦ ?_).trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
        rw [Set.uIoc_of_le hγ_le] at hφ
        rw [hankelArc_inv_mul_eq hρ0 (fun w ↦ Complex.exp (-(((0 : ℝ) : ℂ) * w)))
          (fun w ↦ A.resolvent w y), Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
          mul_one, norm_smul, Complex.norm_I, one_mul]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_resolvent_arc_le hA.nonneg hωγ hγπ hρ0 ⟨hφ.1.le, hφ.2⟩ hbound)
          (norm_nonneg _))).trans_eq (by ring)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [M]; ring))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ; exact hI0_eq ρ hρ)) hI0_tend
  have hsum := (tendsto_const_nhds (x := (x : X))).add
    ((hray_tend.add harc_tend).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹)
  dsimp only [hankelInt] at hrem0_zero; rw [hrem0_zero, smul_zero, add_zero] at hsum
  exact hsum.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hdecomp s hs).symm)

/-- The Dunford–Hankel semigroup operator `A.dunfordSemigroupOp γ` is strongly continuous at $0^+$
on the entire Banach space `X`. -/
theorem tendsto_dunfordSemigroupOp_apply {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (x : X) :
    Tendsto (fun s : ℝ ↦ A.dunfordSemigroupOp γ (s : ℂ) x) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨M, hM0, hbound⟩ := exists_norm_dunfordSemigroupOp_le hA hωγ hγπ
    (α := (Real.pi / 2 - γ) / 2) (by linarith)
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := M + 2; have hC : 0 < C := by dsimp only [C]; linarith
  obtain ⟨y, hy_mem, hyx⟩ := Metric.mem_closure_iff.mp (hA.dense_domain x) (ε / (2 * C))
    (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp (tendsto_dunfordSemigroupOp_apply_of_mem_domain hA hωγ hγπ ⟨y, hy_mem⟩))
      (ε / 2) (half_pos hε)] with s (hs : 0 < s) hys
  rw [dist_eq_norm] at hyx hys ⊢
  have h1 : ‖A.dunfordSemigroupOp γ (s : ℂ) (x - y)‖ ≤ M * ‖x - y‖ :=
    ((A.dunfordSemigroupOp γ (s : ℂ)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hbound _ (Complex.ofReal_mem_openSector hs (by linarith))) (norm_nonneg _))
  have h3 : (M + 1) * ‖x - y‖ < ε / 2 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hyx hC).trans_eq (by field_simp [hC.ne']))
  rw [show A.dunfordSemigroupOp γ (s : ℂ) x - x = A.dunfordSemigroupOp γ (s : ℂ) (x - y) +
      (A.dunfordSemigroupOp γ (s : ℂ) y - y) + (y - x) by
    rw [(A.dunfordSemigroupOp γ (s : ℂ)).map_sub]; abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt
    (by linarith [norm_sub_rev y x])

/-- If $S$ is a complex-linear $C_0$-semigroup on a complex Banach space `X` whose negative complex
generator $-G$ is sectorial of angle $\omega < \gamma < \pi/2$, then the Dunford–Hankel semigroup
operator `(-G).dunfordSemigroupOp γ` agrees with `S.complexLinearOperator hS` on $(0, \infty)$. -/
theorem dunfordSemigroupOp_eq_complexLinearOperator
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {ω γ : ℝ} (hA : (-S.complexGenerator hS).IsSectorialOfAngle ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) {t : ℝ} (ht : 0 < t) :
    (-S.complexGenerator hS).dunfordSemigroupOp γ (t : ℂ) =
      S.complexLinearOperator hS t.toNNReal := by
  set A : X →ₗ.[ℂ] X := -S.complexGenerator hS
  have hdom_eq : ∀ x : X, x ∈ A.domain ↔ x ∈ S.generator.domain := fun x ↦ by
    simp only [A, LinearPMap.neg_domain, S.complexGenerator_domain hS, S.mem_complexDomain_iff hS,
      S.generator_domain]
  have hgen_eq : ∀ (x : X) (hx : x ∈ A.domain),
      S.generator ⟨x, (hdom_eq x).mp hx⟩ = -A ⟨x, hx⟩ := fun x hx ↦ by
    change S.generator ⟨x, _⟩ = -(-S.complexGenerator hS ⟨x, hx⟩)
    rw [neg_neg, S.complexGenerator_apply hS]
  have hcont_ext : ∀ v : X, ContinuousOn
      (fun s : ℝ ↦ if s ≤ 0 then v else A.dunfordSemigroupOp γ (s : ℂ) v) (Set.Ici 0) :=
    fun v s hs ↦ (eq_or_lt_of_le hs).elim
      (fun h0 ↦ by
        subst h0
        have hnhds : 𝓝[Set.Ici (0 : ℝ)] 0 = 𝓝[>] 0 ⊔ pure 0 := by
          rw [← Set.Ioi_union_left, nhdsWithin_union, nhdsWithin_singleton]
        rw [ContinuousWithinAt, hnhds]; simp only [le_rfl, ↓reduceIte]
        exact Filter.tendsto_sup.mpr ⟨(tendsto_dunfordSemigroupOp_apply hA hωγ hγπ v).congr' (by
            filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); simp [not_le.mpr hr]),
          by
            simpa using tendsto_pure_nhds
              (fun r : ℝ ↦ if r ≤ 0 then v else A.dunfordSemigroupOp γ (r : ℂ) v) 0⟩)
      fun hs_pos ↦ ((((ContinuousLinearMap.apply ℂ X v).continuous.continuousAt.comp
        (hasDerivAt_dunfordSemigroupOp hA hωγ hγπ
          (Complex.ofReal_mem_openSector hs_pos (by linarith))).continuousAt).comp
        Complex.continuous_ofReal.continuousAt).congr (by
          filter_upwards [Ioi_mem_nhds hs_pos] with r hr; simp [not_le.mpr hr])).continuousWithinAt
  have hon_dom : ∀ x : A.domain,
      A.dunfordSemigroupOp γ (t : ℂ) (x : X) = S.complexLinearOperator hS t.toNNReal (x : X) := by
    intro x
    let u : ℝ → X := fun s ↦ if s ≤ 0 then (x : X) else A.dunfordSemigroupOp γ (s : ℂ) (x : X)
    let u' : ℝ → X := fun s ↦ if s ≤ 0 then -A x else -A.dunfordSemigroupOp γ (s : ℂ) (A x)
    have hu'_cont : ContinuousOn u' (Set.Ici 0) :=
      (hcont_ext (A x)).neg.congr fun s _ ↦ by dsimp [u']; split_ifs <;> rfl
    have hu_deriv_pos : ∀ s : ℝ, 0 < s → HasDerivAt u (u' s) s := fun s hs ↦ by
      have hs_mem := Complex.ofReal_mem_openSector hs (by linarith : 0 < Real.pi / 2 - γ)
      have hclm := (hasDerivAt_dunfordSemigroupOp hA hωγ hγπ hs_mem).differentiableAt.hasDerivAt
        |>.clm_apply (hasDerivAt_const (s : ℂ) (x : X))
      rw [ContinuousLinearMap.map_zero, add_zero] at hclm
      have hR : HasDerivAt u ((deriv (A.dunfordSemigroupOp γ) (s : ℂ)) (x : X)) s :=
        (by simpa only [Function.comp_def, id_eq, ContinuousLinearMap.coe_restrictScalars',
            ContinuousLinearMap.toSpanSingleton_apply, Complex.ofReal_one, one_smul] using
            (hclm.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
              (hasDerivAt_id s).ofReal_comp : HasDerivAt
            (fun r : ℝ ↦ A.dunfordSemigroupOp γ (r : ℂ) (x : X))
            ((deriv (A.dunfordSemigroupOp γ) (s : ℂ)) (x : X)) s).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hs] with r hr; simp [u, not_le.mpr hr])
      rw [deriv_dunfordSemigroupOp_apply_of_mem_domain hA hωγ hγπ hs_mem x] at hR
      simpa only [u', not_le.mpr hs, ↓reduceIte] using hR
    have hu_eq_int : ∀ r : ℝ, 0 ≤ r → u r = (x : X) + ∫ s in (0 : ℝ)..r, u' s := fun r hr ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
        ((hcont_ext (x : X)).mono Set.Icc_subset_Ici_self) (fun s hs ↦ hu_deriv_pos s hs.1)
        (hu'_cont.mono (Set.uIcc_of_le hr ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
      simp only [le_rfl, ↓reduceIte] at hftc; rw [hftc, add_sub_cancel]
    have hsol : TauCeti.Semigroups.IsClassicalSolution S.generator (x : X) u := by
      rw [TauCeti.Semigroups.isClassicalSolution_iff]
      refine ⟨by simp [u], u', hu'_cont, fun s hs ↦ (eq_or_lt_of_le hs).elim (fun h0 ↦ ?_)
        fun hs_pos ↦ ?_⟩
      · subst h0; have hu0 : u 0 = (x : X) := by simp [u]
        have hadd := (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (x : X)).add
          (intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
            ((hu'_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
              measurableSet_Ioi 0) ((hu'_cont 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self))
        rw [zero_add] at hadd
        refine ⟨hu0 ▸ (hdom_eq (x : X)).mp x.property,
          hadd.congr (fun r hr ↦ hu_eq_int r hr) (hu_eq_int 0 le_rfl), ?_⟩
        rw [show (⟨u 0, _⟩ : S.generator.domain) = ⟨(x : X), (hdom_eq _).mp x.property⟩ from
          Subtype.ext hu0, hgen_eq (x : X) x.property]; simp [u']
      · have hs_mem := Complex.ofReal_mem_openSector hs_pos (by linarith : 0 < Real.pi / 2 - γ)
        have hus : u s = A.dunfordSemigroupOp γ (s : ℂ) (x : X) := by simp [u, not_le.mpr hs_pos]
        have hAmem := hus ▸ dunfordSemigroupOp_apply_mem_domain hA hωγ hγπ hs_mem (x : X)
        refine ⟨(hdom_eq (u s)).mp hAmem, (hu_deriv_pos s hs_pos).hasDerivWithinAt, ?_⟩
        rw [hgen_eq (u s) hAmem, show (⟨u s, hAmem⟩ : A.domain) = ⟨A.dunfordSemigroupOp γ (s : ℂ)
            (x : X), dunfordSemigroupOp_apply_mem_domain hA hωγ hγπ hs_mem (x : X)⟩ from
            Subtype.ext hus,
          apply_dunfordSemigroupOp_eq_neg_deriv hA hωγ hγπ hs_mem (x : X), neg_neg,
          deriv_dunfordSemigroupOp_apply_of_mem_domain hA hωγ hγπ hs_mem x]
        simp [u', not_le.mpr hs_pos]
    have heq := hsol.eq_realOperator ht.le
    rw [S.realOperator_def, ← S.complexLinearOperator_apply hS] at heq
    simpa only [u, not_le.mpr ht, ↓reduceIte] using heq
  exact ContinuousLinearMap.ext fun x ↦ ((closure_minimal (fun x hx ↦ hon_dom ⟨x, hx⟩)
    (isClosed_eq (A.dunfordSemigroupOp γ (t : ℂ)).continuous
      (S.complexLinearOperator hS t.toNNReal).continuous)).trans_eq'
    hA.dense_domain.closure_eq) (Set.mem_univ x)

end CompleteDunford

end DunfordHankel

end LinearPMap

end
