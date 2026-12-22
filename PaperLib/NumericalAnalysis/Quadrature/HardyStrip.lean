module

public import Mathlib.Analysis.Asymptotics.Defs
public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Hardy-Type Analytic Strip Class $B(\mathcal{D}_d)$ and Infinite Sinc Quadrature Aliasing

This module formalizes the Lund–Bowers Hardy-type strip class $B(\mathcal{D}_d)$ on open
horizontal strips $\mathcal{D}_d = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < d\}$ ($d > 0$) under
standard Lean axioms, proving substrip horizontal integrability, boundary-$L^1$ monotonicity,
grid-sample summability, and the exponential infinite sinc quadrature aliasing error bound in
terms of the limiting boundary $L^1$ norm $\mathcal{N}(f, d) = \lim_{\eta \to d^-} N_1(f, \eta)$.

## Main declarations

- `Quadrature.MemHardyStrip`, `Quadrature.hardyStripNorm`: Hardy-type strip class
  $B(\mathcal{D}_d)$ with guarded vertical and horizontal integrability and limiting boundary
  $L^1$ norm $\mathcal{N}(f, d)$.
- `Quadrature.norm_mul_sq_le_integral_rect_of_openStrip`,
  `Quadrature.exists_norm_le_one_add_rpow_of_vertical_isBigO`,
  `Quadrature.MemHardyStrip.isBigO_closedStrip`: solid-disk and square area mean-value
  inequalities and substrip polynomial growth bounds from vertical $O(|x|^a)$ integrals.
- `Quadrature.integrable_and_stripBoundaryL1_le_of_substrip`,
  `Quadrature.memHardyStrip_of_eventually_le`, `Quadrature.memHardyStrip_of_uniform_bound`,
  `Quadrature.MemHardyStrip.integrable_horiz`, `Quadrature.MemHardyStrip.integrable_real`,
  `Quadrature.MemHardyStrip.monotoneOn_stripBoundaryL1`, `Quadrature.tendsto_horiz_of_uniform_l1`,
  `Quadrature.MemHardyStrip.tendsto_horiz`: Phragmén–Lindelöf duality proof of interior
  horizontal integrability, monotonicity of $\eta \mapsto N_1(f, \eta)$ on $[0, d)$,
  uniform-bound constructors, and uniform closed-substrip horizontal decay.
- `Quadrature.HasBiExpStripDecay.memHardyStrip`,
  `Quadrature.HasBiExpStripDecay.hardyStripNorm_eq`: embedding of closed-strip bi-exponential
  functions into `MemHardyStrip`.
- `Quadrature.MemHardyStrip.summable_sample`,
  `Quadrature.norm_integral_sub_sincQuadInf_le_of_memHardyStrip`,
  `Quadrature.abs_integral_re_sub_sincQuadInf_le_of_memHardyStrip`,
  `Quadrature.abs_integral_re_sub_sincQuadTrunc_le_of_memHardyStrip`: grid-sample summability,
  infinite sinc quadrature aliasing bounds on $B(\mathcal{D}_d)$, and truncated error bounds under
  real-axis bi-exponential decay.
- `Quadrature.memHardyStrip_inv_one_add_sq`, `Quadrature.not_hasBiExpStripDecay_inv_one_add_sq`,
  `Quadrature.not_memHardyStrip_const_one`: algebraic-decay witness $(1 + z^2)^{-1}$ separating
  `MemHardyStrip` from `HasBiExpStripDecay`, and constant-function non-membership witness.

## References

* Lidia Aceto, Paolo Novati, *Exponentially convergent trapezoidal rules to approximate
  fractional powers of operators*, arXiv:2107.05860 (2021) (source licensed under CC0 1.0). -/

public section

noncomputable section

namespace Quadrature

open Asymptotics Complex Filter MeasureTheory Metric Set intervalIntegral
open scoped Topology Real ENNReal

/-! ### Hardy-type strip class $B(\mathcal{D}_d)$ and limiting boundary $L^1$ norm -/

/-- Hardy-type analytic strip class $B(\mathcal{D}_d)$ on the open horizontal strip
$\mathcal{D}_d = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < d\}$: $d > 0$, $f$ is holomorphic on
$\mathcal{D}_d$, the vertical cross-section norm integrals
$\int_{-d}^d \|f(x + i \eta)\|\,\mathrm{d}\eta$ are eventually integrable and $O(|x|^a)$ as
$|x| \to \infty$ for some $a \in [0, 1)$, the horizontal slices $x \mapsto f(x \pm i \eta)$ are
integrable for $\eta$ near $d^-$, and the boundary $L^1$ sums $N_1(f, \eta)$ converge to a finite
limit as $\eta \to d^-$. -/
def MemHardyStrip (f : ℂ → ℂ) (d : ℝ) : Prop :=
  0 < d ∧ DifferentiableOn ℂ f (openStrip d) ∧
    (∃ a ∈ Ico (0 : ℝ) 1,
      (∀ᶠ x : ℝ in cocompact ℝ,
        IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d)) ∧
      (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
        (fun x : ℝ ↦ |x| ^ a)) ∧
    (∀ᶠ η : ℝ in 𝓝[<] d,
      Integrable (fun x : ℝ ↦ f (x + η * I)) ∧
        Integrable (fun x : ℝ ↦ f (x - η * I))) ∧
    ∃ N : ℝ, Tendsto (stripBoundaryL1 f) (𝓝[<] d) (𝓝 N)

theorem memHardyStrip_def (f : ℂ → ℂ) (d : ℝ) :
    MemHardyStrip f d =
      (0 < d ∧ DifferentiableOn ℂ f (openStrip d) ∧
        (∃ a ∈ Ico (0 : ℝ) 1,
          (∀ᶠ x : ℝ in cocompact ℝ,
            IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d)) ∧
          (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
            (fun x : ℝ ↦ |x| ^ a)) ∧
        (∀ᶠ η : ℝ in 𝓝[<] d,
          Integrable (fun x : ℝ ↦ f (x + η * I)) ∧
            Integrable (fun x : ℝ ↦ f (x - η * I))) ∧
        ∃ N : ℝ, Tendsto (stripBoundaryL1 f) (𝓝[<] d) (𝓝 N)) := by rfl

@[simp, grind =] theorem memHardyStrip_iff {f : ℂ → ℂ} {d : ℝ} :
    MemHardyStrip f d ↔
      0 < d ∧ DifferentiableOn ℂ f (openStrip d) ∧
        (∃ a ∈ Ico (0 : ℝ) 1,
          (∀ᶠ x : ℝ in cocompact ℝ,
            IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d)) ∧
          (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
            (fun x : ℝ ↦ |x| ^ a)) ∧
        (∀ᶠ η : ℝ in 𝓝[<] d,
          Integrable (fun x : ℝ ↦ f (x + η * I)) ∧
            Integrable (fun x : ℝ ↦ f (x - η * I))) ∧
        ∃ N : ℝ, Tendsto (stripBoundaryL1 f) (𝓝[<] d) (𝓝 N) := by rfl

/-- Strip half-width positivity for `MemHardyStrip f d`. -/
theorem MemHardyStrip.pos {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) : 0 < d := hf.1

/-- Complex differentiability on `openStrip d` for `MemHardyStrip f d`. -/
theorem MemHardyStrip.differentiableOn {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    DifferentiableOn ℂ f (openStrip d) := hf.2.1

/-- Continuity on `openStrip d` for `MemHardyStrip f d`. -/
theorem MemHardyStrip.continuousOn {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    ContinuousOn f (openStrip d) := hf.differentiableOn.continuousOn

/-- Vertical polynomial growth witness for `MemHardyStrip f d`. -/
theorem MemHardyStrip.exists_vertical_isBigO {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    ∃ a ∈ Ico (0 : ℝ) 1,
      (∀ᶠ x : ℝ in cocompact ℝ,
        IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d)) ∧
      (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
        (fun x : ℝ ↦ |x| ^ a) := hf.2.2.1

/-- Near-boundary horizontal integrability for `MemHardyStrip f d`. -/
theorem MemHardyStrip.eventually_integrable_nhdsLT {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    ∀ᶠ η : ℝ in 𝓝[<] d,
      Integrable (fun x : ℝ ↦ f (x + η * I)) ∧
        Integrable (fun x : ℝ ↦ f (x - η * I)) := hf.2.2.2.1

/-- Existence of the left-hand boundary $L^1$ limit for `MemHardyStrip f d`. -/
theorem MemHardyStrip.exists_tendsto_stripBoundaryL1 {f : ℂ → ℂ} {d : ℝ}
    (hf : MemHardyStrip f d) :
    ∃ N : ℝ, Tendsto (stripBoundaryL1 f) (𝓝[<] d) (𝓝 N) := hf.2.2.2.2

/-- Limiting Hardy strip boundary $L^1$ norm
$\mathcal{N}(f, d) = \lim_{\eta \to d^-} N_1(f, \eta)$. -/
def hardyStripNorm (f : ℂ → ℂ) (d : ℝ) : ℝ :=
  limUnder (𝓝[<] d) (stripBoundaryL1 f)

theorem hardyStripNorm_def (f : ℂ → ℂ) (d : ℝ) :
    hardyStripNorm f d = limUnder (𝓝[<] d) (stripBoundaryL1 f) := by rfl

/-- For `f` in `MemHardyStrip f d`, `stripBoundaryL1 f` tends to `hardyStripNorm f d` along
`𝓝[<] d`. -/
theorem MemHardyStrip.tendsto_stripBoundaryL1 {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    Tendsto (stripBoundaryL1 f) (𝓝[<] d) (𝓝 (hardyStripNorm f d)) := by
  obtain ⟨N, hN⟩ := hf.exists_tendsto_stripBoundaryL1
  rw [hardyStripNorm_def, hN.limUnder_eq]; exact hN

/-- `hardyStripNorm f d` is nonnegative whenever `MemHardyStrip f d` holds. -/
theorem MemHardyStrip.hardyStripNorm_nonneg {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    0 ≤ hardyStripNorm f d :=
  ge_of_tendsto hf.tendsto_stripBoundaryL1
    (Eventually.of_forall fun η ↦ stripBoundaryL1_nonneg f η)

/-- Upper bound on `hardyStripNorm f d` from an eventual upper bound on `stripBoundaryL1 f` along
`𝓝[<] d`. -/
theorem MemHardyStrip.hardyStripNorm_le_of_eventually_le {f : ℂ → ℂ} {d B : ℝ}
    (hf : MemHardyStrip f d) (hB : ∀ᶠ η : ℝ in 𝓝[<] d, stripBoundaryL1 f η ≤ B) :
    hardyStripNorm f d ≤ B :=
  le_of_tendsto hf.tendsto_stripBoundaryL1 hB

/-- Helper deducing vertical `IntegrableOn` and Bochner `IsBigO` on `Ioo (-d) d` from an `ℝ≥0∞`
lintegral bound for a function continuous on `openStrip d`. -/
theorem vertical_integrableOn_and_isBigO_of_lintegral_le {f : ℂ → ℂ} {d a C : ℝ}
    (hf : ContinuousOn f (openStrip d))
    (hle : ∀ᶠ x : ℝ in cocompact ℝ,
      (∫⁻ η in Ioo (-d) d, ‖f (x + η * I)‖ₑ) ≤ ENNReal.ofReal (C * |x| ^ a)) :
    (∀ᶠ x : ℝ in cocompact ℝ, IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d)) ∧
      (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
        (fun x : ℝ ↦ |x| ^ a) := by
  have hint_ev : ∀ᶠ x : ℝ in cocompact ℝ,
      IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d) := by
    filter_upwards [hle] with x hx
    have hcont : ContinuousOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d) :=
      hf.comp (by fun_prop) fun η hη ↦ by simpa [mem_openStrip_iff] using abs_lt.mpr hη
    exact ⟨hcont.aestronglyMeasurable measurableSet_Ioo,
      lt_of_le_of_lt hx ENNReal.ofReal_lt_top⟩
  refine ⟨hint_ev, IsBigO.of_bound (max C 0) ?_⟩
  filter_upwards [hle, hint_ev] with x hx hint
  have hnn : 0 ≤ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖ :=
    MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  have hrpow : 0 ≤ |x| ^ a := Real.rpow_nonneg (abs_nonneg x) a
  have hle' : (∫⁻ η in Ioo (-d) d, ‖f (x + η * I)‖ₑ) ≤ ENNReal.ofReal (max C 0 * |x| ^ a) :=
    hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hrpow))
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hrpow,
    integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle').trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (le_max_right C 0) hrpow))

/-! ### Solid-disk mean-value bound and uniform polynomial growth on substrips -/

private lemma norm_le_inv_pi_mul_sq_setIntegral_closedBall {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball z₀ r)) :
    ‖f z₀‖ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ z in closedBall z₀ r, ‖f z‖ := by
  have hcont_ball : ContinuousOn f (closedBall z₀ r) := by
    simpa [closure_ball z₀ hr.ne'] using hf.continuousOn
  have hann_set : {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r} = closedBall z₀ r := by
    ext z; simp [mem_closedBall, dist_eq_norm]
  have hann := TauCeti.integral_annulus_eq_integral_circleMap (z₀ := z₀) (a := 0) (b := r) le_rfl
    hr.le (hann_set ▸ hcont_ball.integrableOn_compact (isCompact_closedBall z₀ r))
  rw [hann_set] at hann
  have hslice : ∀ ρ ∈ Icc (0 : ℝ) r,
      ρ • (∫ θ in -Real.pi..Real.pi, f (circleMap z₀ ρ θ)) = (2 * Real.pi * ρ) • f z₀ := by
    intro ρ hρ
    have hsub : DiffContOnCl ℂ f (ball z₀ |ρ|) := by
      rw [abs_of_nonneg hρ.1]
      exact ⟨hf.differentiableOn.mono (ball_subset_ball hρ.2),
        hcont_ball.mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2))⟩
    have havg := hsub.circleAverage
    rw [Real.circleAverage_eq_integral_add (-Real.pi),
      intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap z₀ ρ θ)) (-Real.pi),
      zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring] at havg
    have hint_eq := congr_arg ((2 * Real.pi : ℝ) • ·) havg
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at hint_eq
    rw [hint_eq, smul_smul, mul_comm]
  have hderiv : ∀ ρ ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun t : ℝ ↦ Real.pi * t ^ 2) (2 * Real.pi * ρ) ρ := fun ρ _ ↦ by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 ρ).const_mul Real.pi
  have hdisk_eq : ∫ z in closedBall z₀ r, f z = (Real.pi * r ^ 2) • f z₀ := by
    rw [hann, intervalIntegral.integral_congr (by rw [uIcc_of_le hr.le]; exact hslice),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦ 2 * Real.pi * t).intervalIntegrable _ _)]
    simp
  have hnorm := congr_arg (‖·‖) hdisk_eq
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm
  have hle := hnorm.symm.le.trans (MeasureTheory.norm_integral_le_integral_norm _)
  exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)

private lemma setIntegral_reProdIm_eq_iterated {g : ℂ → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (hg : ContinuousOn g (Icc a₁ a₂ ×ℂ Icc b₁ b₂)) :
    IntegrableOn (fun x : ℝ ↦ ∫ y in Icc b₁ b₂, g (x + y * I)) (Icc a₁ a₂) ∧
      ∫ z in Icc a₁ a₂ ×ℂ Icc b₁ b₂, g z =
        ∫ x in Icc a₁ a₂, ∫ y in Icc b₁ b₂, g (x + y * I) := by
  have hmp := Complex.measurePreserving_measurableEquivRealProd_reProdIm
    (s := Icc a₁ a₂) (t := Icc b₁ b₂) measurableSet_Icc measurableSet_Icc
  have h_emb := hmp.symm.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding g
  have hz_eq : ∀ p : ℝ × ℝ,
      Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := fun p ↦ by
    apply Complex.ext <;> simp
  have hcont_symm : Continuous (fun p : ℝ × ℝ ↦ Complex.measurableEquivRealProd.symm p) := by
    simp_rw [hz_eq]; fun_prop
  have h_prod : Integrable (fun p : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm p))
      ((volume.restrict (Icc a₁ a₂)).prod (volume.restrict (Icc b₁ b₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (hg.comp hcont_symm.continuousOn ?_).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
    rintro ⟨x, y⟩ ⟨hx, hy⟩; dsimp only; rw [hz_eq]; exact ⟨by simp [hx], by simp [hy]⟩
  refine ⟨h_prod.integral_prod_left.congr (Eventually.of_forall fun x ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [hz_eq (x, y)]), ?_⟩
  rw [← h_emb, integral_prod _ h_prod]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦
    setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [hz_eq (x, y)]

/-- Area mean-value inequality on a closed square inside `Quadrature.openStrip d`: for `f`
holomorphic on `openStrip d`, `0 < r₀`, and `|y₀| ≤ d - 2 * r₀`,
`π * r₀ ^ 2 * ‖f (x₀ + y₀ * I)‖ ≤ ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀), ‖f‖`. -/
theorem norm_mul_sq_le_integral_rect_of_openStrip {f : ℂ → ℂ} {d r₀ : ℝ}
    (hf_diff : DifferentiableOn ℂ f (openStrip d))
    (hr₀_pos : 0 < r₀) (x₀ y₀ : ℝ) (hy₀ : |y₀| ≤ d - 2 * r₀) :
    Real.pi * r₀ ^ 2 * ‖f ((x₀ : ℂ) + (y₀ : ℂ) * I)‖ ≤
      ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
  let z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  have hball_strip : closedBall z₀ r₀ ⊆ openStrip d := fun w hw ↦ by
    have h1 := (abs_im_le_norm (w - z₀)).trans (mem_closedBall_iff_norm.mp hw)
    have h2 := abs_add_le z₀.im (w.im - z₀.im)
    simp only [sub_im, show z₀.im = y₀ by simp [z₀]] at h1
    rw [add_sub_cancel, show z₀.im = y₀ by simp [z₀]] at h2
    rw [mem_openStrip_iff]; linarith
  have hdisk := norm_le_inv_pi_mul_sq_setIntegral_closedBall hr₀_pos
    (hf_diff.diffContOnCl_ball hball_strip)
  let box : Set ℂ := Icc (x₀ - r₀) (x₀ + r₀) ×ℂ Icc (y₀ - r₀) (y₀ + r₀)
  have hball_box : closedBall z₀ r₀ ⊆ box := fun w hw ↦ by
    have hwn := mem_closedBall_iff_norm.mp hw
    have hre := abs_le.mp ((abs_re_le_norm (w - z₀)).trans hwn)
    have him := abs_le.mp ((abs_im_le_norm (w - z₀)).trans hwn)
    simp only [z₀, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hbox_strip : box ⊆ openStrip d := fun w hw ↦ by
    rw [Complex.mem_reProdIm] at hw; rw [mem_openStrip_iff]
    have h1 := abs_add_le y₀ (w.im - y₀)
    rw [add_sub_cancel] at h1
    have h2 : |w.im - y₀| ≤ r₀ := abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    linarith
  have hbox_cont := (hf_diff.continuousOn.mono hbox_strip).norm
  have hle1 : ∫ w in closedBall z₀ r₀, ‖f w‖ ≤ ∫ w in box, ‖f w‖ :=
    setIntegral_mono_set (hbox_cont.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc))
      (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ hball_box)
  obtain ⟨_, hiter⟩ := setIntegral_reProdIm_eq_iterated hbox_cont
  have hiter_ivl : ∫ u in Icc (x₀ - r₀) (x₀ + r₀),
        ∫ v in Icc (y₀ - r₀) (y₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ =
      ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  exact ((le_inv_mul_iff₀ (by positivity)).mp hdisk).trans (hle1.trans_eq (hiter.trans hiter_ivl))

/-- **Substrip uniform polynomial growth** from vertical cross-section $O(|x|^a)$ bounds: if $f$
is holomorphic on `openStrip d` and its vertical integrals over `Ioo (-d) d` are eventually
integrable and $O(|x|^a)$ ($a \ge 0$), then on every closed substrip `closedStrip η₁` with
$\eta_1 < d$ there exists $C \ge 0$ such that $\|f(z)\| \le C (1 + |\mathrm{Re}\, z|^a)$ for all
$z \in \mathrm{closedStrip}\,\eta_1$. -/
theorem exists_norm_le_one_add_rpow_of_vertical_isBigO {f : ℂ → ℂ} {d η₁ a : ℝ}
    (hf : DifferentiableOn ℂ f (openStrip d)) (ha0 : 0 ≤ a)
    (hvert_int : ∀ᶠ x : ℝ in cocompact ℝ,
      IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d))
    (hvert_O : (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ a))
    (hη₁d : η₁ < d) :
    ∃ C ≥ 0, ∀ z ∈ closedStrip η₁, ‖f z‖ ≤ C * (1 + |z.re| ^ a) := by
  set r : ℝ := (d - η₁) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hvert_O.exists_pos
  rw [isBigOWith_iff] at hC₀_ev
  have hcocomp : ∀ᶠ x : ℝ in cocompact ℝ,
      IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d) ∧
        (∫ η in Ioo (-d) d, ‖f (x + η * I)‖) ≤ C₀ * |x| ^ a := by
    filter_upwards [hvert_int, hC₀_ev] with x hint hle
    have hnn : 0 ≤ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖ :=
      MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
    exact ⟨hint, by simpa [Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a)] using hle⟩
  rw [cocompact_eq_atBot_atTop, eventually_sup] at hcocomp
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp hcocomp.1
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp hcocomp.2
  set M_cut : ℝ := max (max (-R₁) R₂) 0
  set R₀ : ℝ := M_cut + 3 * r + 1
  have h_far_u : ∀ u : ℝ, max (-R₁) R₂ ≤ |u| →
      IntegrableOn (fun η : ℝ ↦ f (u + η * I)) (Ioo (-d) d) ∧
        (∫ η in Ioo (-d) d, ‖f (u + η * I)‖) ≤ C₀ * |u| ^ a := fun u hu ↦ by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu; exact hR₂ u ((le_max_right _ _).trans hu)
    · rw [abs_of_neg hu0] at hu; exact hR₁ u (by linarith [(le_max_left (-R₁) R₂).trans hu])
  set C_far : ℝ := (2 * C₀ * (2 : ℝ) ^ a) / (Real.pi * r)
  have h_tail : ∀ z ∈ closedStrip η₁, R₀ ≤ |z.re| → ‖f z‖ ≤ C_far * |z.re| ^ a := by
    intro z hz hxR₀
    have hz_im : |z.im| ≤ η₁ := mem_closedStrip_iff.mp hz
    have hmv := norm_mul_sq_le_integral_rect_of_openStrip hf hr z.re z.im (by dsimp [r]; linarith)
    rw [Complex.re_add_im] at hmv
    set Bz : ℝ := C₀ * (2 : ℝ) ^ a * |z.re| ^ a
    have hslice_le : ∀ u ∈ Icc (z.re - r) (z.re + r),
        (∫ v in (z.im - r)..(z.im + r), ‖f ((u : ℂ) + (v : ℂ) * I)‖) ≤ Bz := fun u hu ↦ by
      have hdiff : |z.re - u| ≤ r := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h1 := abs_sub_abs_le_abs_sub z.re (z.re - u); rw [sub_sub_cancel] at h1
      have h2 := abs_add_le z.re (u - z.re); rw [add_sub_cancel] at h2
      have hdiff' : |u - z.re| ≤ r := by rwa [abs_sub_comm] at hdiff
      dsimp [R₀] at hxR₀
      obtain ⟨hu_int, hu_bound⟩ := h_far_u u (by linarith [le_max_left (max (-R₁) R₂) 0])
      have hu_two : |u| ≤ 2 * |z.re| := by linarith [le_max_right (max (-R₁) R₂) 0]
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_mono_set hu_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (ae_of_all _ fun v hv ↦ by
          rcases abs_le.mp hz_im with ⟨_, _⟩; dsimp [r] at hv
          exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)).trans (hu_bound.trans ?_)
      dsimp [Bz]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg u) hu_two ha0).trans_eq
        (Real.mul_rpow zero_le_two (abs_nonneg z.re))) hC₀_pos.le
    have hint_uv : IntervalIntegrable
        (fun u : ℝ ↦ ∫ v in (z.im - r)..(z.im + r), ‖f ((u : ℂ) + (v : ℂ) * I)‖)
        volume (z.re - r) (z.re + r) := by
      have hbox_cont : ContinuousOn (fun w : ℂ ↦ ‖f w‖)
          (Icc (z.re - r) (z.re + r) ×ℂ Icc (z.im - r) (z.im + r)) :=
        (hf.continuousOn.mono fun w hw ↦ by
          rw [Complex.mem_reProdIm] at hw; rw [mem_openStrip_iff]
          have := abs_le.mp hz_im; dsimp [r] at hw; exact abs_lt.mpr ⟨by linarith [hw.2.1],
            by linarith [hw.2.2]⟩).norm
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (((setIntegral_reProdIm_eq_iterated hbox_cont).1.congr_fun (fun u _ ↦ by
          rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc])
          measurableSet_Icc).mono_set Ioc_subset_Icc_self)
    have hbox_le : ∫ u in (z.re - r)..(z.re + r),
          ∫ v in (z.im - r)..(z.im + r), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤ 2 * r * Bz :=
      (intervalIntegral.integral_mono_on (by linarith) hint_uv intervalIntegrable_const
        hslice_le).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    exact ((le_inv_mul_iff₀ (by positivity : 0 < Real.pi * r ^ 2)).mpr
      (hmv.trans hbox_le)).trans_eq (by dsimp [C_far, Bz]; field_simp [Real.pi_ne_zero, hr.ne'])
  let K_mid : Set ℂ := Icc (-R₀) R₀ ×ℂ Icc (-η₁) η₁
  have hK_strip : K_mid ⊆ openStrip d := fun w hw ↦ by
    rw [Complex.mem_reProdIm] at hw; rw [mem_openStrip_iff, abs_lt]
    exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
  obtain ⟨M_mid, hM_mid⟩ := ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    ((hf.continuousOn.mono hK_strip).norm)).bddAbove
  set C : ℝ := max (max C_far M_mid) 0
  refine ⟨C, le_max_right _ _, fun z hz ↦ ?_⟩
  have hrpow_nn : 0 ≤ |z.re| ^ a := Real.rpow_nonneg (abs_nonneg z.re) a
  rcases le_or_gt R₀ |z.re| with hx | hx
  · have hC_far_le : C_far ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    exact (h_tail z hz hx).trans ((mul_le_mul_of_nonneg_right hC_far_le hrpow_nn).trans
      (by nlinarith [le_max_right (max C_far M_mid) 0]))
  · have hzK : z ∈ K_mid := ⟨abs_le.mp hx.le, abs_le.mp (mem_closedStrip_iff.mp hz)⟩
    have hM_le : M_mid ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hz_le : ‖f z‖ ≤ M_mid := hM_mid (mem_image_of_mem _ hzK)
    nlinarith [le_max_right (max C_far M_mid) 0]

/-- Every `f` in `MemHardyStrip f d` satisfies $\|f(z)\| = O(|\mathrm{Re}\, z|^a)$ uniformly on
every closed substrip `closedStrip η₁` ($\eta_1 < d$) for some $a \in [0, 1)$. -/
theorem MemHardyStrip.isBigO_closedStrip {f : ℂ → ℂ} {d η₁ : ℝ} (hf : MemHardyStrip f d)
    (hη₁d : η₁ < d) :
    ∃ a ∈ Ico (0 : ℝ) 1,
      f =O[comap (fun z : ℂ ↦ |z.re|) atTop ⊓ 𝓟 (closedStrip η₁)]
        (fun z : ℂ ↦ |z.re| ^ a) := by
  obtain ⟨a, ha, hvert_int, hvert_O⟩ := hf.exists_vertical_isBigO
  obtain ⟨C, _, hbound⟩ :=
    exists_norm_le_one_add_rpow_of_vertical_isBigO hf.differentiableOn ha.1 hvert_int hvert_O hη₁d
  refine ⟨a, ha, IsBigO.of_bound (2 * C) ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).comap (fun z : ℂ ↦ |z.re|)] with z hz1 hz
  have hrpow1 : 1 ≤ |z.re| ^ a := Real.one_le_rpow hz1 ha.1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.re) a)]
  nlinarith [hbound z hz]

/-! ### Phragmén–Lindelöf substrip horizontal integrability and boundary $L^1$ monotonicity -/

private lemma rpow_le_one_add_of_mem_Ico {t a : ℝ} (ht : 0 ≤ t) (ha : a ∈ Ico (0 : ℝ) 1) :
    t ^ a ≤ 1 + t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · rcases eq_or_lt_of_le ht with rfl | _
    · rcases eq_or_lt_of_le ha.1 with rfl | hap
      · simp
      · rw [Real.zero_rpow hap.ne']; norm_num
    · linarith [Real.rpow_le_one ht ht1 ha.1]
  · linarith [(Real.rpow_le_rpow_of_exponent_le ht1.le ha.2.le).trans_eq (Real.rpow_one t)]

private lemma differentiableOn_setIntegral_add_mul {f : ℂ → ℂ} {d R : ℝ}
    (hf : DifferentiableOn ℂ f (openStrip d)) {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Icc (-R) R)))
    (hψ_le : ∀ x, ‖ψ x‖ ≤ 1) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ x in Icc (-R) R, f (x + w) * ψ x) (openStrip d) := by
  have hdf_cont : ContinuousOn (deriv f) (openStrip d) :=
    (hf.contDiffOn (isOpen_openStrip d) (n := 1)).continuousOn_deriv_of_isOpen
      (isOpen_openStrip d) le_rfl
  intro w₀ hw₀
  have hw₀_im : |w₀.im| < d := mem_openStrip_iff.mp hw₀
  set δ : ℝ := (d - |w₀.im|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let K : Set ℂ := (fun p : ℝ × ℂ ↦ (p.1 : ℂ) + p.2) '' (Icc (-R) R ×ˢ closedBall w₀ δ)
  have hK_sub : K ⊆ openStrip d := by
    rintro _ ⟨⟨x, w⟩, ⟨_, hw⟩, rfl⟩
    rw [mem_openStrip_iff]
    have hw_im := (abs_im_le_norm (w - w₀)).trans (mem_closedBall_iff_norm.mp hw)
    have htri := abs_add_le w₀.im (w.im - w₀.im)
    rw [add_sub_cancel] at htri; simp only [add_im, ofReal_im, zero_add]
    dsimp [δ] at hw_im; linarith
  obtain ⟨M, hM⟩ := (((isCompact_Icc.prod (isCompact_closedBall w₀ δ)).image
    (by fun_prop)).image_of_continuousOn ((hdf_cont.mono hK_sub).norm)).bddAbove
  set B : ℝ := max M 0
  have hmem_strip : ∀ x ∈ Icc (-R) R, ∀ w ∈ closedBall w₀ δ, (x : ℂ) + w ∈ openStrip d :=
    fun x hx w hw ↦ hK_sub ⟨(x, w), ⟨hx, hw⟩, rfl⟩
  have hc_w₀ : ContinuousOn (fun x : ℝ ↦ f (x + w₀)) (Icc (-R) R) :=
    hf.continuousOn.comp (by fun_prop) fun x hx ↦
      hmem_strip x hx w₀ (mem_closedBall_self hδ.le)
  have hdf_w₀ : ContinuousOn (fun x : ℝ ↦ deriv f (x + w₀)) (Icc (-R) R) :=
    hdf_cont.comp (by fun_prop) fun x hx ↦ hmem_strip x hx w₀ (mem_closedBall_self hδ.le)
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (-R) R)) (s := closedBall w₀ δ) (x₀ := w₀)
    (F := fun w x ↦ f (x + w) * ψ x) (F' := fun w x ↦ deriv f (x + w) * ψ x) (bound := fun _ ↦ B)
    (closedBall_mem_nhds w₀ hδ)
    (by
      filter_upwards [closedBall_mem_nhds w₀ hδ] with w hw
      exact ((hf.continuousOn.comp (by fun_prop) fun x hx ↦
        hmem_strip x hx w hw).aestronglyMeasurable measurableSet_Icc).mul hψ_meas)
    ((hc_w₀.integrableOn_compact isCompact_Icc).norm.mono'
      ((hc_w₀.aestronglyMeasurable measurableSet_Icc).mul hψ_meas)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hψ_le x)))
    ((hdf_w₀.aestronglyMeasurable measurableSet_Icc).mul hψ_meas)
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx w hw ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hψ_le x)).trans
        ((hM (mem_image_of_mem _ ⟨(x, w), ⟨hx, hw⟩, rfl⟩)).trans (le_max_left M 0)))
    (integrableOn_const (by simp))
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx w hw ↦ by
      have hd_at := hf.differentiableAt ((isOpen_openStrip d).mem_nhds (hmem_strip x hx w hw))
      simpa using
        ((hd_at.hasDerivAt.comp w ((hasDerivAt_id w).const_add (x : ℂ))).mul_const (ψ x)))
  exact h_res.2.differentiableAt.differentiableWithinAt

private lemma setIntegral_norm_horiz_le_stripBoundaryL1 {f : ℂ → ℂ} {d η₀ η₂ C R : ℝ}
    (hf : DifferentiableOn ℂ f (openStrip d)) (hC0 : 0 ≤ C)
    (hf_lin : ∀ z ∈ closedStrip η₂, ‖f z‖ ≤ C * (2 + |z.re|))
    (hη₀ : 0 ≤ η₀) (hlt : η₀ < η₂) (hη₂d : η₂ < d)
    (hint_pos : Integrable (fun x : ℝ ↦ f (x + η₂ * I)))
    (hint_neg : Integrable (fun x : ℝ ↦ f (x - η₂ * I))) (hR : 0 ≤ R) :
    (∫ x in Icc (-R) R, ‖f (x + η₀ * I)‖) + (∫ x in Icc (-R) R, ‖f (x - η₀ * I)‖) ≤
      stripBoundaryL1 f η₂ := by
  have hη₂_pos : 0 < η₂ := hη₀.trans_lt hlt
  have hη₀d : η₀ < d := hlt.trans hη₂d
  have hcont_pos₀ : Continuous (fun x : ℝ ↦ f (x + η₀ * I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
      simp [mem_openStrip_iff, abs_of_nonneg hη₀, hη₀d]
  have hcont_neg₀ : Continuous (fun x : ℝ ↦ f (x - η₀ * I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
      simpa [mem_openStrip_iff, sub_eq_add_neg, abs_of_nonneg hη₀] using hη₀d
  let phase : ℂ → ℂ := fun z ↦ starRingEnd ℂ z / (‖z‖ : ℂ)
  have hphase_le : ∀ z : ℂ, ‖phase z‖ ≤ 1 := fun z ↦ by
    dsimp [phase]; rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hphase_mul : ∀ z : ℂ, z * phase z = (‖z‖ : ℂ) := fun z ↦ by
    dsimp [phase]; rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [← mul_div_assoc, Complex.mul_conj', sq,
        mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  let ψ₁ : ℝ → ℂ := fun x ↦ phase (f (x + η₀ * I))
  let ψ₂ : ℝ → ℂ := fun x ↦ phase (f (x - η₀ * I))
  have hψ₁_meas : AEStronglyMeasurable ψ₁ (volume.restrict (Icc (-R) R)) :=
    ((Complex.continuous_conj.comp hcont_pos₀).aestronglyMeasurable).div₀
      ((Complex.continuous_ofReal.comp hcont_pos₀.norm).aestronglyMeasurable)
  have hψ₂_meas : AEStronglyMeasurable ψ₂ (volume.restrict (Icc (-R) R)) :=
    ((Complex.continuous_conj.comp hcont_neg₀).aestronglyMeasurable).div₀
      ((Complex.continuous_ofReal.comp hcont_neg₀.norm).aestronglyMeasurable)
  let H₁ : ℂ → ℂ := fun w ↦ ∫ x in Icc (-R) R, f (x + w) * ψ₁ x
  let H₂ : ℂ → ℂ := fun w ↦ ∫ x in Icc (-R) R, f (x + w) * ψ₂ x
  let G : ℂ → ℂ := fun w ↦ H₁ w + H₂ (-w)
  have hH₁_diff : DifferentiableOn ℂ H₁ (openStrip d) :=
    differentiableOn_setIntegral_add_mul hf hψ₁_meas fun _ ↦ hphase_le _
  have hH₂_diff : DifferentiableOn ℂ H₂ (openStrip d) :=
    differentiableOn_setIntegral_add_mul hf hψ₂_meas fun _ ↦ hphase_le _
  have hG_diff : DifferentiableOn ℂ G (openStrip d) :=
    hH₁_diff.add (hH₂_diff.comp (differentiableOn_neg (openStrip d)) fun w hw ↦ by
      simpa [mem_openStrip_iff] using hw)
  let U : Set ℂ := im ⁻¹' Ioo (-η₂) η₂
  have hcl_U : closure U ⊆ openStrip d :=
    (closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_im)).trans fun _ hz ↦
      mem_openStrip_iff.mpr ((abs_le.mpr hz).trans_lt hη₂d)
  have hG_dc : DiffContOnCl ℂ G U := (hG_diff.mono hcl_U).diffContOnCl
  have hH_line_le : ∀ (ψ : ℝ → ℂ), AEStronglyMeasurable ψ (volume.restrict (Icc (-R) R)) →
      (∀ x, ‖ψ x‖ ≤ 1) → ∀ (u s : ℝ), |s| = η₂ → Integrable (fun t : ℝ ↦ f (t + (s : ℂ) * I)) →
      ‖∫ x in Icc (-R) R, f ((x : ℂ) + ((u : ℂ) + (s : ℂ) * I)) * ψ x‖ ≤
        ∫ t : ℝ, ‖f (t + (s : ℂ) * I)‖ := by
    intro ψ hψ_m hψ u s hs hint_s
    have hshift : Integrable (fun x : ℝ ↦ ‖f (((x + u : ℝ) : ℂ) + (s : ℂ) * I)‖) :=
      hint_s.norm.comp_add_right u
    have hc : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + ((u : ℂ) + (s : ℂ) * I))) (Icc (-R) R) :=
      hf.continuousOn.comp (by fun_prop) fun x _ ↦ by simp [mem_openStrip_iff, hs, hη₂d]
    have hprod_int : IntegrableOn
        (fun x : ℝ ↦ ‖f ((x : ℂ) + ((u : ℂ) + (s : ℂ) * I)) * ψ x‖) (Icc (-R) R) :=
      hshift.integrableOn.mono' ((hc.aestronglyMeasurable measurableSet_Icc).mul hψ_m).norm
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, ofReal_add, add_assoc]
          exact mul_le_of_le_one_right (norm_nonneg _) (hψ x))
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hprod_int hshift.integrableOn measurableSet_Icc
      fun x _ ↦ ?_).trans
      ((setIntegral_le_integral hshift (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans_eq
        (integral_add_right_eq_self (fun t : ℝ ↦ ‖f ((t : ℂ) + (s : ℂ) * I)‖) u))
    rw [norm_mul, ofReal_add, add_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ x)
  have hint_neg_s : Integrable (fun t : ℝ ↦ f ((t : ℂ) + ((-η₂ : ℝ) : ℂ) * I)) := by
    simpa [sub_eq_add_neg] using hint_neg
  have hG_bot : ∀ w : ℂ, w.im = -η₂ → ‖G w‖ ≤ stripBoundaryL1 f η₂ := fun w hw ↦ by
    have hw_eq : w = (w.re : ℂ) + ((-η₂ : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hnw_eq : -w = ((-w.re : ℝ) : ℂ) + (η₂ : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have h1 : ‖H₁ w‖ ≤ ∫ t : ℝ, ‖f ((t : ℂ) - (η₂ : ℂ) * I)‖ := by
      dsimp [H₁]; rw [hw_eq]
      simpa [sub_eq_add_neg] using hH_line_le ψ₁ hψ₁_meas (fun _ ↦ hphase_le _) w.re (-η₂)
        (by rw [abs_neg, abs_of_pos hη₂_pos]) hint_neg_s
    have h2 : ‖H₂ (-w)‖ ≤ ∫ t : ℝ, ‖f ((t : ℂ) + (η₂ : ℂ) * I)‖ := by
      dsimp [H₂]; rw [hnw_eq]
      exact hH_line_le ψ₂ hψ₂_meas (fun _ ↦ hphase_le _) (-w.re) η₂ (abs_of_pos hη₂_pos) hint_pos
    exact (norm_add_le _ _).trans (by rw [stripBoundaryL1_def]; linarith)
  have hG_top : ∀ w : ℂ, w.im = η₂ → ‖G w‖ ≤ stripBoundaryL1 f η₂ := fun w hw ↦ by
    have hw_eq : w = (w.re : ℂ) + (η₂ : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hnw_eq : -w = ((-w.re : ℝ) : ℂ) + ((-η₂ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hw]
    have h1 : ‖H₁ w‖ ≤ ∫ t : ℝ, ‖f ((t : ℂ) + (η₂ : ℂ) * I)‖ := by
      dsimp [H₁]; rw [hw_eq]
      exact hH_line_le ψ₁ hψ₁_meas (fun _ ↦ hphase_le _) w.re η₂ (abs_of_pos hη₂_pos) hint_pos
    have h2 : ‖H₂ (-w)‖ ≤ ∫ t : ℝ, ‖f ((t : ℂ) - (η₂ : ℂ) * I)‖ := by
      dsimp [H₂]; rw [hnw_eq]
      simpa [sub_eq_add_neg] using hH_line_le ψ₂ hψ₂_meas (fun _ ↦ hphase_le _) (-w.re) (-η₂)
        (by rw [abs_neg, abs_of_pos hη₂_pos]) hint_neg_s
    exact (norm_add_le _ _).trans (by rw [stripBoundaryL1_def]; linarith)
  set c : ℝ := Real.pi / (4 * η₂)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < Real.pi / (η₂ - -η₂) := by
    dsimp [c]; rw [show η₂ - -η₂ = 2 * η₂ by ring]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hG_growth : ∃ c' < Real.pi / (η₂ - -η₂), ∃ B : ℝ,
      G =O[comap (_root_.abs ∘ re) atTop ⊓ 𝓟 U]
        fun z ↦ Real.exp (B * Real.exp (c' * |z.re|)) := by
    refine ⟨c, hc_lt, 1, IsBigO.of_bound (4 * R * C * (2 + R + c⁻¹)) ?_⟩
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun w hw ↦ ?_
    have hw_im : |w.im| ≤ η₂ := (abs_lt.mpr hw).le
    have hH_pt : ∀ (ψ : ℝ → ℂ), (∀ x, ‖ψ x‖ ≤ 1) → ∀ v : ℂ, |v.im| ≤ η₂ → |v.re| = |w.re| →
        ‖∫ x in Icc (-R) R, f ((x : ℂ) + v) * ψ x‖ ≤ 2 * R * (C * (2 + R + |w.re|)) := by
      intro ψ hψ v hv_im hv_re
      refine (norm_setIntegral_le_of_norm_le_const (C := C * (2 + R + |w.re|))
        measure_Icc_lt_top fun x hx ↦ ?_).trans_eq ?_
      · rw [norm_mul]
        have hxv : (x : ℂ) + v ∈ closedStrip η₂ := by simpa [mem_closedStrip_iff] using hv_im
        have hre_le : |((x : ℂ) + v).re| ≤ R + |w.re| := by
          simp only [add_re, ofReal_re]
          exact (abs_add_le x v.re).trans (by rw [hv_re]; linarith [abs_le.mpr hx])
        exact (mul_le_of_le_one_right (norm_nonneg _) (hψ x)).trans
          ((hf_lin _ hxv).trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
      · rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hGw_le : ‖G w‖ ≤ 4 * R * C * (2 + R + |w.re|) :=
      (norm_add_le _ _).trans (by
        linarith [hH_pt ψ₁ (fun _ ↦ hphase_le _) w hw_im rfl,
          hH_pt ψ₂ (fun _ ↦ hphase_le _) (-w) (by simpa using hw_im) (by simp)])
    set E : ℝ := Real.exp (1 * Real.exp (c * |w.re|))
    have h1E : 1 ≤ E := Real.one_le_exp (by positivity)
    have hcE : c * |w.re| ≤ E := by
      have h1 := Real.add_one_le_exp (c * |w.re|)
      have h2 := Real.add_one_le_exp (1 * Real.exp (c * |w.re|))
      have h1m : 1 * Real.exp (c * |w.re|) = Real.exp (c * |w.re|) := one_mul _
      dsimp [E]; linarith
    have hwE : |w.re| ≤ c⁻¹ * E := by
      rw [← le_div_iff₀' hc_pos, div_eq_inv_mul] at hcE; exact hcE
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hGw_le.trans ((mul_le_mul_of_nonneg_left
      (show 2 + R + |w.re| ≤ (2 + R + c⁻¹) * E by nlinarith) (by positivity)).trans_eq (by ring))
  have hPL := PhragmenLindelof.horizontal_strip hG_dc hG_growth hG_bot hG_top
    (z := (η₀ : ℂ) * I) (by simp; linarith) (by simp; linarith)
  have hH₁_eval : H₁ ((η₀ : ℂ) * I) = ((∫ x in Icc (-R) R, ‖f (x + η₀ * I)‖ : ℝ) : ℂ) := by
    dsimp [H₁, ψ₁]; simp_rw [hphase_mul]; exact integral_complex_ofReal
  have hH₂_eval : H₂ (-((η₀ : ℂ) * I)) = ((∫ x in Icc (-R) R, ‖f (x - η₀ * I)‖ : ℝ) : ℂ) := by
    dsimp [H₂, ψ₂]
    have hsub_eq : ∀ x : ℝ, (x : ℂ) + -((η₀ : ℂ) * I) = (x : ℂ) - (η₀ : ℂ) * I :=
      fun _ ↦ sub_eq_add_neg _ _
    simp_rw [hsub_eq, hphase_mul]; exact integral_complex_ofReal
  have hG_eval : G ((η₀ : ℂ) * I) =
      (((∫ x in Icc (-R) R, ‖f (x + η₀ * I)‖) +
        ∫ x in Icc (-R) R, ‖f (x - η₀ * I)‖ : ℝ) : ℂ) := by
    dsimp [G]; rw [hH₁_eval, hH₂_eval, ← ofReal_add]
  have hsum_nn : 0 ≤ (∫ x in Icc (-R) R, ‖f (x + η₀ * I)‖) +
      ∫ x in Icc (-R) R, ‖f (x - η₀ * I)‖ :=
    add_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
  rw [hG_eval, Complex.norm_real, Real.norm_of_nonneg hsum_nn] at hPL
  exact hPL

/-- **Substrip horizontal integrability and boundary $L^1$ monotonicity**: if $f$ is holomorphic
on `openStrip d` with vertical $O(|x|^a)$ cross-section integrals ($a \in [0, 1)$), and
$x \mapsto f(x \pm i \eta_2)$ are integrable for some $\eta_2 \in [0, d)$, then for every
$\eta_0 \in [0, \eta_2]$ both $x \mapsto f(x \pm i \eta_0)$ are integrable on $\mathbb{R}$ and
$N_1(f, \eta_0) \le N_1(f, \eta_2)$. -/
theorem integrable_and_stripBoundaryL1_le_of_substrip {f : ℂ → ℂ} {d η₀ η₂ a : ℝ}
    (hf : DifferentiableOn ℂ f (openStrip d)) (ha : a ∈ Ico (0 : ℝ) 1)
    (hvert_int : ∀ᶠ x : ℝ in cocompact ℝ,
      IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d))
    (hvert_O : (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ a))
    (hη₀ : 0 ≤ η₀) (hη₀₂ : η₀ ≤ η₂) (hη₂d : η₂ < d)
    (hint_pos : Integrable (fun x : ℝ ↦ f (x + η₂ * I)))
    (hint_neg : Integrable (fun x : ℝ ↦ f (x - η₂ * I))) :
    (Integrable (fun x : ℝ ↦ f (x + η₀ * I)) ∧
      Integrable (fun x : ℝ ↦ f (x - η₀ * I))) ∧
      stripBoundaryL1 f η₀ ≤ stripBoundaryL1 f η₂ := by
  rcases eq_or_lt_of_le hη₀₂ with rfl | hlt
  · exact ⟨⟨hint_pos, hint_neg⟩, le_rfl⟩
  have hη₀d : η₀ < d := hlt.trans hη₂d
  obtain ⟨C, hC0, hC_bound⟩ :=
    exists_norm_le_one_add_rpow_of_vertical_isBigO hf ha.1 hvert_int hvert_O hη₂d
  have hf_lin : ∀ z ∈ closedStrip η₂, ‖f z‖ ≤ C * (2 + |z.re|) := fun z hz ↦
    (hC_bound z hz).trans (mul_le_mul_of_nonneg_left
      (by linarith [rpow_le_one_add_of_mem_Ico (abs_nonneg z.re) ha]) hC0)
  have hcont_pos₀ : Continuous (fun x : ℝ ↦ f (x + η₀ * I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
      simp [mem_openStrip_iff, abs_of_nonneg hη₀, hη₀d]
  have hcont_neg₀ : Continuous (fun x : ℝ ↦ f (x - η₀ * I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
      simpa [mem_openStrip_iff, sub_eq_add_neg, abs_of_nonneg hη₀] using hη₀d
  have h_ivl_bound : ∀ R : ℝ, 0 ≤ R →
      (∫ x in Icc (-R) R, ‖f (x + η₀ * I)‖) + (∫ x in Icc (-R) R, ‖f (x - η₀ * I)‖) ≤
        stripBoundaryL1 f η₂ := fun R hR ↦
    setIntegral_norm_horiz_le_stripBoundaryL1 hf hC0 hf_lin hη₀ hlt hη₂d hint_pos hint_neg hR
  have hint_pos₀ : Integrable (fun x : ℝ ↦ f (x + η₀ * I)) := by
    refine integrable_of_intervalIntegral_norm_bounded (stripBoundaryL1 f η₂)
      (fun R ↦ hcont_pos₀.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by dsimp; linarith),
      show id R = R from rfl, ← integral_Icc_eq_integral_Ioc]
    have hnn_neg : 0 ≤ ∫ x in Icc (-R) R, ‖f (x - η₀ * I)‖ :=
      MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
    linarith [h_ivl_bound R hR]
  have hint_neg₀ : Integrable (fun x : ℝ ↦ f (x - η₀ * I)) := by
    refine integrable_of_intervalIntegral_norm_bounded (stripBoundaryL1 f η₂)
      (fun R ↦ hcont_neg₀.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by dsimp; linarith),
      show id R = R from rfl, ← integral_Icc_eq_integral_Ioc]
    have hnn_pos : 0 ≤ ∫ x in Icc (-R) R, ‖f (x + η₀ * I)‖ :=
      MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
    linarith [h_ivl_bound R hR]
  refine ⟨⟨hint_pos₀, hint_neg₀⟩, ?_⟩
  have hlim := (intervalIntegral_tendsto_integral hint_pos₀.norm tendsto_neg_atTop_atBot
    tendsto_id).add (intervalIntegral_tendsto_integral hint_neg₀.norm tendsto_neg_atTop_atBot
      tendsto_id)
  rw [← stripBoundaryL1_def] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  simpa [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← integral_Icc_eq_integral_Ioc] using h_ivl_bound R hR

/-- **Sufficient constructor for `MemHardyStrip` from eventual boundary-$L^1$ boundedness**:
since $N_1(f, \eta)$ is monotone nondecreasing on $[0, d)$, any eventual upper bound
$N_1(f, \eta) \le B$ along `𝓝[<] d` automatically implies existence of
$\lim_{\eta \to d^-} N_1(f, \eta) \le B$. -/
theorem memHardyStrip_of_eventually_le {f : ℂ → ℂ} {d a B : ℝ} (hd : 0 < d)
    (hf : DifferentiableOn ℂ f (openStrip d)) (ha : a ∈ Ico (0 : ℝ) 1)
    (hvert_int : ∀ᶠ x : ℝ in cocompact ℝ,
      IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d))
    (hvert_O : (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ a))
    (h_ev : ∀ᶠ η : ℝ in 𝓝[<] d,
      (Integrable (fun x : ℝ ↦ f (x + η * I)) ∧
        Integrable (fun x : ℝ ↦ f (x - η * I))) ∧
        stripBoundaryL1 f η ≤ B) :
    MemHardyStrip f d ∧ hardyStripNorm f d ≤ B := by
  have h_Ico : ∀ η ∈ Ico (0 : ℝ) d,
      (Integrable (fun x : ℝ ↦ f (x + η * I)) ∧
        Integrable (fun x : ℝ ↦ f (x - η * I))) ∧
        stripBoundaryL1 f η ≤ B := fun η hη ↦ by
    obtain ⟨η₂, hη₂_mem, hη₂_int, hη₂_le⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT hη.2) h_ev)
    obtain ⟨hint₀, hle₀⟩ := integrable_and_stripBoundaryL1_le_of_substrip hf ha hvert_int hvert_O
      hη.1 hη₂_mem.1.le hη₂_mem.2 hη₂_int.1 hη₂_int.2
    exact ⟨hint₀, hle₀.trans hη₂_le⟩
  have hmono_Ico : MonotoneOn (stripBoundaryL1 f) (Ico 0 d) := fun η₀ hη₀ η₁ hη₁ hle ↦
    (integrable_and_stripBoundaryL1_le_of_substrip hf ha hvert_int hvert_O hη₀.1 hle hη₁.2
      (h_Ico η₁ hη₁).1.1 (h_Ico η₁ hη₁).1.2).2
  let Φ : ℝ → ℝ := fun η ↦ stripBoundaryL1 f (max η 0)
  have hΦ_mem : ∀ η ∈ Iio d, max η 0 ∈ Ico (0 : ℝ) d := fun η hη ↦
    ⟨le_max_right η 0, max_lt hη hd⟩
  have hΦ_mono : MonotoneOn Φ (Iio d) := fun η₀ hη₀ η₁ hη₁ hle ↦
    hmono_Ico (hΦ_mem η₀ hη₀) (hΦ_mem η₁ hη₁) (max_le_max_right 0 hle)
  have hΦ_bdd : BddAbove (Φ '' Iio d) :=
    ⟨B, by rintro _ ⟨η, hη, rfl⟩; exact (h_Ico _ (hΦ_mem η hη)).2⟩
  have hΦ_lim : Tendsto (stripBoundaryL1 f) (𝓝[<] d) (𝓝 (sSup (Φ '' Iio d))) :=
    (hΦ_mono.tendsto_nhdsLT hΦ_bdd).congr' (by
      filter_upwards [Ico_mem_nhdsLT hd] with η hη
      simp [Φ, max_eq_left hη.1])
  have hmem : MemHardyStrip f d :=
    ⟨hd, hf, ⟨a, ha, hvert_int, hvert_O⟩, h_ev.mono fun _ h ↦ h.1, ⟨_, hΦ_lim⟩⟩
  exact ⟨hmem, hmem.hardyStripNorm_le_of_eventually_le (h_ev.mono fun _ h ↦ h.2)⟩

/-- **Sufficient constructor for `MemHardyStrip` from a uniform substrip bound**: if $d > 0$, $f$
is holomorphic on `openStrip d` with vertical $O(|x|^a)$ cross-section integrals ($a \in [0, 1)$),
and $N_1(f, \eta) \le B$ with integrable horizontal slices for every $\eta \in (0, d)$, then
`MemHardyStrip f d` holds and $\mathcal{N}(f, d) \le B$. -/
theorem memHardyStrip_of_uniform_bound {f : ℂ → ℂ} {d a B : ℝ} (hd : 0 < d)
    (hf : DifferentiableOn ℂ f (openStrip d)) (ha : a ∈ Ico (0 : ℝ) 1)
    (hvert_int : ∀ᶠ x : ℝ in cocompact ℝ,
      IntegrableOn (fun η : ℝ ↦ f (x + η * I)) (Ioo (-d) d))
    (hvert_O : (fun x : ℝ ↦ ∫ η in Ioo (-d) d, ‖f (x + η * I)‖) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ a))
    (hhoriz : ∀ η ∈ Ioo (0 : ℝ) d,
      Integrable (fun x : ℝ ↦ f (x + η * I)) ∧ Integrable (fun x : ℝ ↦ f (x - η * I)))
    (hbound : ∀ η ∈ Ioo (0 : ℝ) d, stripBoundaryL1 f η ≤ B) :
    MemHardyStrip f d ∧ hardyStripNorm f d ≤ B :=
  memHardyStrip_of_eventually_le hd hf ha hvert_int hvert_O (by
    filter_upwards [Ioo_mem_nhdsLT hd] with η hη using ⟨hhoriz η hη, hbound η hη⟩)

/-- Every `f` in `MemHardyStrip f d` is integrable along every horizontal line
$x \mapsto f(x + i y)$ with $|y| < d$. -/
theorem MemHardyStrip.integrable_horiz {f : ℂ → ℂ} {d y : ℝ} (hf : MemHardyStrip f d)
    (hy : |y| < d) : Integrable (fun x : ℝ ↦ f (x + y * I)) := by
  obtain ⟨a, ha, hvert_int, hvert_O⟩ := hf.exists_vertical_isBigO
  obtain ⟨η₂, hη₂_mem, hη₂_int⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT hy) hf.eventually_integrable_nhdsLT)
  have hsub := integrable_and_stripBoundaryL1_le_of_substrip hf.differentiableOn ha hvert_int
    hvert_O (abs_nonneg y) hη₂_mem.1.le hη₂_mem.2 hη₂_int.1 hη₂_int.2
  rcases le_or_gt 0 y with hy0 | hy0
  · simpa [abs_of_nonneg hy0] using hsub.1.1
  · simpa [abs_of_neg hy0, sub_eq_add_neg] using hsub.1.2

/-- Every `f` in `MemHardyStrip f d` is integrable on the real axis $\mathbb{R}$. -/
theorem MemHardyStrip.integrable_real {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    Integrable (fun x : ℝ ↦ f x) := by
  simpa using hf.integrable_horiz (y := 0) (by simpa using hf.pos)

/-- For `f` in `MemHardyStrip f d`, the boundary $L^1$ sum $\eta \mapsto N_1(f, \eta)$ is monotone
nondecreasing on $[0, d)$. -/
theorem MemHardyStrip.monotoneOn_stripBoundaryL1 {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    MonotoneOn (stripBoundaryL1 f) (Ico 0 d) := by
  obtain ⟨a, ha, hvert_int, hvert_O⟩ := hf.exists_vertical_isBigO
  intro η₀ hη₀ η₁ hη₁ hle
  have hint_pos₁ : Integrable (fun x : ℝ ↦ f (x + η₁ * I)) :=
    hf.integrable_horiz (by rw [abs_of_nonneg hη₁.1]; exact hη₁.2)
  have hint_neg₁ : Integrable (fun x : ℝ ↦ f (x - η₁ * I)) := by
    simpa [sub_eq_add_neg] using
      hf.integrable_horiz (y := -η₁) (by rw [abs_neg, abs_of_nonneg hη₁.1]; exact hη₁.2)
  exact (integrable_and_stripBoundaryL1_le_of_substrip hf.differentiableOn ha hvert_int hvert_O
    hη₀.1 hle hη₁.2 hint_pos₁ hint_neg₁).2

/-- For `f` in `MemHardyStrip f d` and $0 \le \eta < d$, $N_1(f, \eta) \le \mathcal{N}(f, d)$. -/
theorem MemHardyStrip.stripBoundaryL1_le_hardyStripNorm {f : ℂ → ℂ} {d η : ℝ}
    (hf : MemHardyStrip f d) (hη0 : 0 ≤ η) (hηd : η < d) :
    stripBoundaryL1 f η ≤ hardyStripNorm f d := by
  refine ge_of_tendsto hf.tendsto_stripBoundaryL1 ?_
  filter_upwards [Ioo_mem_nhdsLT hηd] with η' hη'
  exact hf.monotoneOn_stripBoundaryL1 ⟨hη0, hηd⟩ ⟨hη0.trans hη'.1.le, hη'.2⟩ hη'.1.le

/-- For `f` in `MemHardyStrip f d`, $\int_{\mathbb{R}} \|f(x)\|\,\mathrm{d}x \le
\frac{1}{2} \mathcal{N}(f, d)$. -/
theorem MemHardyStrip.integral_norm_real_le {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    (∫ x : ℝ, ‖f x‖) ≤ (1 / 2 : ℝ) * hardyStripNorm f d := by
  have h0 := hf.stripBoundaryL1_le_hardyStripNorm le_rfl hf.pos
  rw [stripBoundaryL1_def] at h0
  simp only [ofReal_zero, zero_mul, add_zero, sub_zero] at h0; linarith

/-- For `f` in `MemHardyStrip f d` and $|y| < d$,
$\int_{\mathbb{R}} \|f(x + i y)\|\,\mathrm{d}x \le \mathcal{N}(f, d)$. -/
theorem MemHardyStrip.integral_norm_horiz_le {f : ℂ → ℂ} {d y : ℝ} (hf : MemHardyStrip f d)
    (hy : |y| < d) : (∫ x : ℝ, ‖f (x + y * I)‖) ≤ hardyStripNorm f d := by
  have h_abs := hf.stripBoundaryL1_le_hardyStripNorm (abs_nonneg y) hy
  rw [stripBoundaryL1_def] at h_abs
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at h_abs
    linarith [MeasureTheory.integral_nonneg (μ := volume)
      (f := fun x : ℝ ↦ ‖f ((x : ℂ) - y * I)‖) fun _ ↦ norm_nonneg _]
  · rw [abs_of_neg hy0] at h_abs
    have heq : (∫ x : ℝ, ‖f ((x : ℂ) - ((-y : ℝ) : ℂ) * I)‖) = ∫ x : ℝ, ‖f (x + y * I)‖ := by
      congr 1 with x; simp [sub_eq_add_neg]
    linarith [MeasureTheory.integral_nonneg (μ := volume)
      (f := fun x : ℝ ↦ ‖f ((x : ℂ) + (-y : ℝ) * I)‖) fun _ ↦ norm_nonneg _]

private lemma integrableOn_norm_closedStrip_of_bound {f : ℂ → ℂ} {d r M : ℝ}
    (hf : ContinuousOn f (openStrip d)) (hrd : r < d)
    (hint : ∀ y ∈ Icc (-r) r, Integrable (fun x : ℝ ↦ f (x + y * I)))
    (hM : ∀ y ∈ Icc (-r) r, (∫ x : ℝ, ‖f (x + y * I)‖) ≤ M) :
    IntegrableOn (fun w : ℂ ↦ ‖f w‖) (closedStrip r) := by
  rw [show closedStrip r = univ ×ℂ Icc (-r) r from by
    ext z; simp [mem_closedStrip_iff, Complex.mem_reProdIm, abs_le], IntegrableOn]
  have hmp := Complex.measurePreserving_measurableEquivRealProd_reProdIm
    (s := univ) (t := Icc (-r) r) MeasurableSet.univ measurableSet_Icc
  rw [← hmp.symm.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding,
    Measure.restrict_univ]
  have hz_eq : ∀ p : ℝ × ℝ,
      Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := fun p ↦ by
    apply Complex.ext <;> simp
  have hcont_p : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f (Complex.measurableEquivRealProd.symm p)‖)
      (univ ×ˢ Icc (-r) r) := by
    refine (hf.comp (by simp_rw [hz_eq]; fun_prop : Continuous
      (fun p : ℝ × ℝ ↦ Complex.measurableEquivRealProd.symm p)).continuousOn ?_).norm
    rintro ⟨x, y⟩ ⟨_, hy⟩
    dsimp only; rw [hz_eq]; simpa [mem_openStrip_iff] using (abs_le.mpr hy).trans_lt hrd
  have haesm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ‖f (Complex.measurableEquivRealProd.symm p)‖)
      (volume.prod (volume.restrict (Icc (-r) r))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖f (Complex.measurableEquivRealProd.symm p)‖)
        ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Icc (-r) r)) :=
      hcont_p.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  refine ⟨haesm.congr (Eventually.of_forall fun _ ↦ rfl), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  change (∫⁻ p : ℝ × ℝ, ‖‖f (Complex.measurableEquivRealProd.symm p)‖‖ₑ
    ∂volume.prod (Measure.restrict volume (Icc (-r) r))) < ⊤
  rw [lintegral_prod_symm _ haesm.aemeasurable.eNorm]
  have hline_le : ∀ y ∈ Icc (-r) r,
      (∫⁻ x : ℝ, ‖‖f (Complex.measurableEquivRealProd.symm (x, y))‖‖ₑ) ≤ ENNReal.ofReal M :=
    fun y hy ↦ by
      have heq_x : (∫⁻ x : ℝ, ‖‖f (Complex.measurableEquivRealProd.symm (x, y))‖‖ₑ) =
          ENNReal.ofReal (∫ x : ℝ, ‖f (x + y * I)‖) := by
        rw [ofReal_integral_norm_eq_lintegral_eNorm (hint y hy)]
        exact lintegral_congr fun x ↦ by simp [hz_eq (x, y)]
      exact heq_x ▸ ENNReal.ofReal_le_ofReal (hM y hy)
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc hline_le) ?_
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

/-- Uniform horizontal strip decay from holomorphy on `openStrip d` and a uniform horizontal
$L^1(\mathbb{R})$ bound on `Ioo (-d) d`. -/
theorem tendsto_horiz_of_uniform_l1 {f : ℂ → ℂ} {d M : ℝ} (_hd : 0 < d)
    (hf_diff : DifferentiableOn ℂ f (openStrip d))
    (hf_int : ∀ y ∈ Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)))
    (hM : ∀ y ∈ Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M) :
    ∀ b₀ ∈ Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε := by
  intro b₀ hb₀ ε hε
  let r₀ : ℝ := (d - b₀) / 2; let B : ℝ := (d + b₀) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [hb₀.2]
  have hB_lt : B < d := by dsimp [B]; linarith [hb₀.2]
  have hstrip : IntegrableOn (fun w : ℂ ↦ ‖f w‖) (closedStrip B) :=
    integrableOn_norm_closedStrip_of_bound hf_diff.continuousOn hB_lt
      (fun y hy ↦ hf_int y ⟨by linarith [hy.1, hB_lt], by linarith [hy.2, hB_lt]⟩)
      (fun y hy ↦ hM y ⟨by linarith [hy.1, hB_lt], by linarith [hy.2, hB_lt]⟩)
  let S : ℕ → Set ℂ := fun n ↦ {w : ℂ | (n : ℝ) ≤ |w.re|}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦
    (continuous_abs.comp Complex.continuous_re).measurable measurableSet_Ici
  let F : ℕ → ℂ → ℝ := fun n w ↦ (S n).indicator (fun w ↦ ‖f w‖) w
  have hlim : Tendsto (fun n : ℕ ↦ ∫ w in closedStrip B, F n w) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (μ := volume.restrict (closedStrip B))
      (F := F) (bound := fun w ↦ ‖f w‖) (f := fun _ ↦ 0)
      (fun n ↦ hstrip.aestronglyMeasurable.indicator (hS_meas n)) hstrip
      (fun n ↦ ae_of_all _ fun w ↦ by by_cases hw : w ∈ S n <;> simp [F, hw])
      (ae_of_all _ fun w ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |w.re|
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
          have hmem : w ∉ S n := by simpa [S, not_le] using hN.trans_le (Nat.cast_le.mpr hn)
          simp [F, hmem]⟩))
    simpa using h0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (Real.pi * r₀ ^ 2 * ε) (by positivity)
  refine ⟨(N : ℝ) + r₀, fun t ht b hb ↦ ?_⟩
  have hrect := norm_mul_sq_le_integral_rect_of_openStrip hf_diff hr₀_pos t b
    (by rw [show d - 2 * r₀ = b₀ by dsimp [r₀]; ring]; exact abs_le.mpr hb)
  let box : Set ℂ := Icc (t - r₀) (t + r₀) ×ℂ Icc (b - r₀) (b + r₀)
  have hbox_strip : box ⊆ closedStrip B := fun w hw ↦ by
    rw [Complex.mem_reProdIm] at hw; rw [mem_closedStrip_iff]
    dsimp [B, r₀] at *; exact abs_le.mpr ⟨by linarith [hw.2.1, hb.1], by linarith [hw.2.2, hb.2]⟩
  have hbox_S : box ⊆ S N := fun w hw ↦ by
    rw [Complex.mem_reProdIm] at hw
    have h1 := abs_sub_abs_le_abs_sub t (t - w.re); rw [sub_sub_cancel] at h1
    have h2 : |t - w.re| ≤ r₀ := abs_le.mpr ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩
    change (N : ℝ) ≤ |w.re|; linarith
  have hbox_cont : ContinuousOn (fun w : ℂ ↦ ‖f w‖) box :=
    (hf_diff.continuousOn.mono (hbox_strip.trans fun w hw ↦
      mem_openStrip_iff.mpr ((mem_closedStrip_iff.mp hw).trans_lt hB_lt))).norm
  have hbox_eq : ∫ u in (t - r₀)..(t + r₀), ∫ v in (b - r₀)..(b + r₀),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ = ∫ w in box, ‖f w‖ := by
    rw [(setIntegral_reProdIm_eq_iterated hbox_cont).2,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have htail_le : ∫ w in box, ‖f w‖ ≤ Real.pi * r₀ ^ 2 * ε := by
    have h1 := setIntegral_mono_set (hstrip.mono_set inter_subset_left)
      (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun w hw ↦ ⟨hbox_strip hw, hbox_S hw⟩)
    rw [← setIntegral_indicator (hS_meas N)] at h1
    have hdist : |∫ w in closedStrip B, F N w| ≤ Real.pi * r₀ ^ 2 * ε := by
      simpa [dist_zero_right, Real.norm_eq_abs] using (hN N le_rfl).le
    exact h1.trans ((le_abs_self _).trans hdist)
  exact le_of_mul_le_mul_left (hrect.trans (hbox_eq ▸ htail_le)) (by positivity)

/-- Every `f` in `MemHardyStrip f d` vanishes uniformly along closed substrips `|Im z| ≤ b₀ < d`
as `|Re z| → ∞`. -/
theorem MemHardyStrip.tendsto_horiz {f : ℂ → ℂ} {d : ℝ} (hf : MemHardyStrip f d) :
    ∀ b₀ ∈ Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε :=
  tendsto_horiz_of_uniform_l1 hf.pos hf.differentiableOn
    (fun _ hy ↦ hf.integrable_horiz (abs_lt.mpr hy))
    (fun _ hy ↦ hf.integral_norm_horiz_le (abs_lt.mpr hy))

/-! ### Bridge from `HasBiExpStripDecay` to `MemHardyStrip` -/

private def biExpMaj (α_neg α_pos C x : ℝ) : ℝ :=
  if x ≤ 0 then C * Real.exp (α_neg * x) else C * Real.exp (-α_pos * x)

private lemma norm_le_biExpMaj {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) {z : ℂ} (hz : z ∈ closedStrip d) :
    ‖g z‖ ≤ biExpMaj α_neg α_pos C z.re := by
  rw [hasBiExpStripDecay_iff] at hg
  dsimp [biExpMaj]; split_ifs with hx
  exacts [hg.2.2.1 z hz hx, hg.2.2.2 z hz (le_of_not_ge hx)]

private lemma integrable_biExpMaj {α_neg α_pos C : ℝ}
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) : Integrable (biExpMaj α_neg α_pos C) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hα_neg 0).const_mul C)
    (fun x (hx : x ≤ 0) ↦ by simp [biExpMaj, hx]) measurableSet_Iic).union
    (IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 0).const_mul C)
      (fun x (hx : 0 < x) ↦ by simp [biExpMaj, not_le_of_gt hx]) measurableSet_Ioi)

/-- Under `HasBiExpStripDecay g d α_neg α_pos C` with $d > 0$, $\alpha_- > 0$, and $\alpha_+ > 0$,
`stripBoundaryL1 g` converges to `stripBoundaryL1 g d` along `𝓝[<] d`. -/
theorem HasBiExpStripDecay.tendsto_stripBoundaryL1_nhdsLT {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) :
    Tendsto (stripBoundaryL1 g) (𝓝[<] d) (𝓝 (stripBoundaryL1 g d)) := by
  have hg_cont : ContinuousOn g (closedStrip d) := (hasBiExpStripDecay_iff.mp hg).2.1
  have h_branch : ∀ σ : ℝ, σ ^ 2 = 1 →
      Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖g ((x : ℂ) + (σ * y : ℝ) * I)‖)
        (𝓝[<] d) (𝓝 (∫ x : ℝ, ‖g ((x : ℂ) + (σ * d : ℝ) * I)‖)) := fun σ hσ ↦ by
    have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
    have hmem_y : ∀ {y : ℝ}, y ∈ Ioo 0 d → ∀ x : ℝ,
        (x : ℂ) + (σ * y : ℝ) * I ∈ closedStrip d := fun hy _ ↦ by
      rw [mem_closedStrip_iff]
      simp [abs_mul, hσ_abs, abs_of_pos hy.1, hy.2.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (biExpMaj α_neg α_pos C) ?_ ?_ (integrable_biExpMaj hα_neg hα_pos)
      (Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsLT hd] with y hy
      exact ((hg_cont.comp_continuous (by fun_prop) (hmem_y hy)).norm).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT hd] with y hy
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; simpa using norm_le_biExpMaj hg (hmem_y hy x)
    · have hmem_d : (x : ℂ) + (σ * d : ℝ) * I ∈ closedStrip d := by
        rw [mem_closedStrip_iff]; simp [abs_mul, hσ_abs, abs_of_pos hd]
      refine ((hg_cont _ hmem_d).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)).norm
      · exact ((by fun_prop : Continuous fun y : ℝ ↦
          (x : ℂ) + ((σ * y : ℝ) : ℂ) * I).tendsto d).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hd] with y hy using hmem_y hy x
  rw [show stripBoundaryL1 g = fun y : ℝ ↦
      (∫ x : ℝ, ‖g (x + y * I)‖) + ∫ x : ℝ, ‖g (x - y * I)‖ from funext (stripBoundaryL1_def g)]
  exact (show Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖g (x + y * I)‖) (𝓝[<] d) _ by
      simpa using h_branch 1 (by norm_num)).add
    (show Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖g (x - y * I)‖) (𝓝[<] d) _ by
      simpa [sub_eq_add_neg] using h_branch (-1) (by norm_num))

/-- Every function in `HasBiExpStripDecay g d α_neg α_pos C` with $d > 0$, $\alpha_- > 0$,
$\alpha_+ > 0$, and $C \ge 0$ belongs to `MemHardyStrip g d`. -/
theorem HasBiExpStripDecay.memHardyStrip {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) :
    MemHardyStrip g d := by
  obtain ⟨hg_diff, hg_cont, hg_neg, hg_pos⟩ := hasBiExpStripDecay_iff.mp hg
  have hg_le_C : ∀ z ∈ closedStrip d, ‖g z‖ ≤ C := fun z hz ↦ by
    rcases le_total z.re 0 with hx | hx
    · exact (hg_neg z hz hx).trans
        (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith)))
    · exact (hg_pos z hz hx).trans
        (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith)))
  refine ⟨hd, hg_diff, ⟨0, ⟨le_rfl, zero_lt_one⟩, Eventually.of_forall fun x ↦ ?_, ?_⟩, ?_,
    ⟨stripBoundaryL1 g d, hg.tendsto_stripBoundaryL1_nhdsLT hd hα_neg hα_pos⟩⟩
  · exact ((hg_cont.comp (by fun_prop : ContinuousOn (fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * I)
      (Icc (-d) d)) fun η hη ↦ by simpa [mem_closedStrip_iff] using abs_le.mpr hη
      ).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · refine IsBigO.of_bound (2 * d * C) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.rpow_zero, norm_one, mul_one]
    refine (norm_setIntegral_le_of_norm_le_const (C := C) measure_Ioo_lt_top fun η hη ↦ ?_
      ).trans_eq (by rw [Real.volume_real_Ioo_of_le (by linarith)]; ring)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hg_le_C _ (by simpa [mem_closedStrip_iff] using (abs_lt.mpr hη).le)
  · filter_upwards [Ioo_mem_nhdsLT hd] with η hη
    exact ⟨hg.integrable_horiz hα_neg hα_pos (by rw [abs_of_pos hη.1]; exact hη.2.le), by
      simpa [sub_eq_add_neg] using hg.integrable_horiz hα_neg hα_pos (y := -η)
        (by rw [abs_neg, abs_of_pos hη.1]; exact hη.2.le)⟩

/-- Under `HasBiExpStripDecay g d α_neg α_pos C` with $d > 0$, $\alpha_- > 0$, and $\alpha_+ > 0$,
`hardyStripNorm g d = stripBoundaryL1 g d`. -/
theorem HasBiExpStripDecay.hardyStripNorm_eq {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) :
    hardyStripNorm g d = stripBoundaryL1 g d := by
  rw [hardyStripNorm_def, (hg.tendsto_stripBoundaryL1_nhdsLT hd hα_neg hα_pos).limUnder_eq]

/-! ### Grid-sample summability and infinite sinc quadrature aliasing on $B(\mathcal{D}_d)$ -/

private lemma integrableOn_norm_closedStrip {f : ℂ → ℂ} {d r : ℝ} (hf : MemHardyStrip f d)
    (hrd : r < d) :
    IntegrableOn (fun w : ℂ ↦ ‖f w‖) (closedStrip r) :=
  integrableOn_norm_closedStrip_of_bound hf.continuousOn hrd
    (fun _ hy ↦ hf.integrable_horiz ((abs_le.mpr hy).trans_lt hrd))
    (fun _ hy ↦ hf.integral_norm_horiz_le ((abs_le.mpr hy).trans_lt hrd))

private lemma summable_disk_integral_grid {f : ℂ → ℂ} {d k : ℝ} (hf : MemHardyStrip f d)
    (hk : 0 < k) :
    let r : ℝ := min (d / 2) (k / 3)
    Summable (fun l : ℤ ↦ ∫ w in closedBall ((l : ℂ) * k) r, ‖f w‖) := by
  intro r
  have hrd : r < d := (min_le_left _ _).trans_lt (half_lt_self hf.pos)
  have h2r_lt : 2 * r < k := by linarith [min_le_right (d / 2) (k / 3)]
  have hstrip_int := integrableOn_norm_closedStrip hf hrd
  have hsub_strip : ∀ l : ℤ, closedBall ((l : ℂ) * k) r ⊆ closedStrip r := fun l w hw ↦ by
    rw [mem_closedStrip_iff]
    simpa using (abs_im_le_norm (w - (l : ℂ) * k)).trans (mem_closedBall_iff_norm.mp hw)
  have hdisj : (univ : Set ℤ).PairwiseDisjoint (fun l : ℤ ↦ closedBall ((l : ℂ) * k) r) := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro w ⟨hw₁, hw₂⟩
    have hdist : ‖(l₁ : ℂ) * k - (l₂ : ℂ) * k‖ ≤ 2 * r := by
      have h1 := mem_closedBall_iff_norm.mp hw₁
      have h2 := mem_closedBall_iff_norm.mp hw₂
      have htri := norm_sub_le_norm_sub_add_norm_sub ((l₁ : ℂ) * k) w ((l₂ : ℂ) * k)
      rw [norm_sub_rev] at h1; linarith
    have hgap : (1 : ℝ) ≤ |(l₁ : ℝ) - (l₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hnorm_eq : ‖(l₁ : ℂ) * k - (l₂ : ℂ) * k‖ = |(l₁ : ℝ) - (l₂ : ℝ)| * k := by
      rw [← sub_mul, norm_mul, ← ofReal_intCast, ← ofReal_intCast, ← ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hk.le]
    nlinarith
  refine summable_of_sum_le (c := ∫ w in closedStrip r, ‖f w‖)
    (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) fun F ↦ ?_
  rw [← MeasureTheory.integral_biUnion_finset F (fun _ _ ↦ isClosed_closedBall.measurableSet)
    (hdisj.subset (subset_univ _)) (fun l _ ↦ hstrip_int.mono_set (hsub_strip l))]
  exact setIntegral_mono_set hstrip_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall (iUnion₂_subset fun l _ ↦ hsub_strip l))

/-- Every `f` in `MemHardyStrip f d` has absolutely summable grid samples $l \mapsto \|f(l k)\|$
for every step size $k > 0$. -/
theorem MemHardyStrip.summable_norm_sample {f : ℂ → ℂ} {d k : ℝ} (hf : MemHardyStrip f d)
    (hk : 0 < k) : Summable (fun l : ℤ ↦ ‖f (l * k)‖) := by
  let r : ℝ := min (d / 2) (k / 3)
  have hr_pos : 0 < r := lt_min (half_pos hf.pos) (by positivity)
  have hrd : r < d := (min_le_left _ _).trans_lt (half_lt_self hf.pos)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    ((summable_disk_integral_grid hf hk).mul_left (Real.pi * r ^ 2)⁻¹)
  have hball_strip : closedBall ((l : ℂ) * k) r ⊆ openStrip d := fun w hw ↦ by
    rw [mem_openStrip_iff]
    have him := (abs_im_le_norm (w - (l : ℂ) * k)).trans (mem_closedBall_iff_norm.mp hw)
    simpa using him.trans_lt hrd
  exact norm_le_inv_pi_mul_sq_setIntegral_closedBall hr_pos
    (hf.differentiableOn.diffContOnCl_ball hball_strip)

/-- Every `f` in `MemHardyStrip f d` has summable grid samples $l \mapsto f(l k)$ for every step
size $k > 0$. -/
theorem MemHardyStrip.summable_sample {f : ℂ → ℂ} {d k : ℝ} (hf : MemHardyStrip f d)
    (hk : 0 < k) : Summable (fun l : ℤ ↦ f (l * k)) :=
  Summable.of_norm (hf.summable_norm_sample hk)

/-- Real-part grid-sample summability for `MemHardyStrip f d` and $k > 0$. -/
theorem MemHardyStrip.summable_re_sample {f : ℂ → ℂ} {d k : ℝ} (hf : MemHardyStrip f d)
    (hk : 0 < k) : Summable (fun l : ℤ ↦ (f (l * k)).re) :=
  Complex.reCLM.summable (hf.summable_sample hk)

/-- Under `MemHardyStrip f d` and $k > 0$,
`(sincQuadInfComplex f k).re = sincQuadInf (fun x ↦ (f x).re) k`. -/
theorem MemHardyStrip.re_sincQuadInfComplex {f : ℂ → ℂ} {d k : ℝ} (hf : MemHardyStrip f d)
    (hk : 0 < k) :
    (sincQuadInfComplex f k).re = sincQuadInf (fun x ↦ (f x).re) k := by
  rw [sincQuadInfComplex_def, sincQuadInf_def, Complex.re_ofReal_mul,
    Complex.re_tsum (hf.summable_sample hk)]
  exact congr_arg (k * ·) (tsum_congr fun l ↦ by simp)

private def gaussDamp (f : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  f z * Complex.exp (-(ε : ℂ) * z ^ 2)

private lemma norm_gaussDamp (f : ℂ → ℂ) (ε : ℝ) (z : ℂ) :
    ‖gaussDamp f ε z‖ = ‖f z‖ * Real.exp (-ε * z.re ^ 2 + ε * z.im ^ 2) := by
  rw [gaussDamp, norm_mul, Complex.norm_exp]; congr 2
  simp only [sq, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im]; ring

private lemma exists_hasBiExpStripDecay_gaussDamp {f : ℂ → ℂ} {d η ε : ℝ}
    (hf : MemHardyStrip f d) (hη0 : 0 ≤ η) (hηd : η < d) (hε : 0 < ε) :
    ∃ C ≥ 0, HasBiExpStripDecay (gaussDamp f ε) η 1 1 C := by
  obtain ⟨a, ha, hvert_int, hvert_O⟩ := hf.exists_vertical_isBigO
  obtain ⟨C₀, hC₀_nn, hC₀_bound⟩ :=
    exists_norm_le_one_add_rpow_of_vertical_isBigO hf.differentiableOn ha.1 hvert_int hvert_O hηd
  set C : ℝ := 2 * C₀ * Real.exp (ε * η ^ 2 + ε⁻¹)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hclosed_sub : closedStrip η ⊆ openStrip d := fun z hz ↦
    mem_openStrip_iff.mpr ((mem_closedStrip_iff.mp hz).trans_lt hηd)
  have hdiff_d : DifferentiableOn ℂ (gaussDamp f ε) (openStrip d) :=
    hf.differentiableOn.mul (Differentiable.differentiableOn (by fun_prop))
  have hbound_abs : ∀ z ∈ closedStrip η, ‖gaussDamp f ε z‖ ≤ C * Real.exp (-|z.re|) := by
    intro z hz
    have hz_im : |z.im| ≤ η := mem_closedStrip_iff.mp hz
    have h_im_sq : z.im ^ 2 ≤ η ^ 2 := by
      simpa using sq_le_sq.mpr (show |z.im| ≤ |η| by rwa [abs_of_nonneg hη0])
    have hf_le : ‖f z‖ ≤ 2 * C₀ * Real.exp |z.re| := by
      have h1 : 1 + |z.re| ^ a ≤ 2 + |z.re| :=
        by linarith [rpow_le_one_add_of_mem_Ico (abs_nonneg z.re) ha]
      have h2 : 2 + |z.re| ≤ 2 * Real.exp |z.re| :=
        by linarith [Real.add_one_le_exp |z.re|, abs_nonneg z.re]
      exact (hC₀_bound z hz).trans ((mul_le_mul_of_nonneg_left (h1.trans h2) hC₀_nn).trans_eq
        (by ring))
    have h_sq_complete : |z.re| + (-ε * z.re ^ 2 + ε * z.im ^ 2) ≤
        (ε * η ^ 2 + ε⁻¹) - |z.re| := by
      have hsq_nn : 0 ≤ ε * (|z.re| - ε⁻¹) ^ 2 := by positivity
      have hexp_id : ε * (|z.re| - ε⁻¹) ^ 2 = ε * z.re ^ 2 - 2 * |z.re| + ε⁻¹ := by
        calc
          ε * (|z.re| - ε⁻¹) ^ 2 = ε * |z.re| ^ 2 - 2 * (ε * ε⁻¹) * |z.re| + ε * ε⁻¹ * ε⁻¹ := by
            ring
          _ = ε * z.re ^ 2 - 2 * |z.re| + ε⁻¹ := by
            rw [sq_abs, mul_inv_cancel₀ hε.ne', one_mul, mul_one]
      nlinarith
    rw [norm_gaussDamp]
    calc
      ‖f z‖ * Real.exp (-ε * z.re ^ 2 + ε * z.im ^ 2)
          ≤ (2 * C₀ * Real.exp |z.re|) * Real.exp (-ε * z.re ^ 2 + ε * z.im ^ 2) :=
            mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le
      _ = 2 * C₀ * Real.exp (|z.re| + (-ε * z.re ^ 2 + ε * z.im ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]
      _ ≤ 2 * C₀ * Real.exp ((ε * η ^ 2 + ε⁻¹) - |z.re|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_sq_complete) (by positivity)
      _ = C * Real.exp (-|z.re|) := by
            dsimp [C]; rw [sub_eq_add_neg, Real.exp_add]; ring
  refine ⟨C, hC_nn, hasBiExpStripDecay_iff.mpr
    ⟨hdiff_d.mono (openStrip_subset_closedStrip η |>.trans hclosed_sub),
      hdiff_d.continuousOn.mono hclosed_sub, ?_, ?_⟩⟩
  · intro z hz hx; simpa [abs_of_nonpos hx] using hbound_abs z hz
  · intro z hz hx; simpa [abs_of_nonneg hx] using hbound_abs z hz

private lemma tendsto_tsum_gaussDamp_sample {f : ℂ → ℂ} {d k : ℝ} (hf : MemHardyStrip f d)
    (hk : 0 < k) :
    Tendsto (fun ε : ℝ ↦ ∑' l : ℤ, gaussDamp f ε (l * k))
      (𝓝[>] 0) (𝓝 (∑' l : ℤ, f (l * k))) := by
  let r : ℝ := min (d / 2) (k / 3)
  have hr_pos : 0 < r := lt_min (half_pos hf.pos) (by positivity)
  have hrd : r < d := (min_le_left _ _).trans_lt (half_lt_self hf.pos)
  refine tendsto_tsum_of_dominated_convergence
    ((summable_disk_integral_grid hf hk).mul_left (Real.exp (r ^ 2) / (Real.pi * r ^ 2)))
    (fun l ↦ by
      have hc : Continuous (fun ε : ℝ ↦ gaussDamp f ε (l * k)) := by dsimp [gaussDamp]; fun_prop
      simpa [gaussDamp] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε l
  have hball_strip : closedBall ((l : ℂ) * k) r ⊆ openStrip d := fun w hw ↦ by
    rw [mem_openStrip_iff]
    simpa using ((abs_im_le_norm (w -
      (l : ℂ) * k)).trans (mem_closedBall_iff_norm.mp hw)).trans_lt hrd
  have hdiff_ε : DifferentiableOn ℂ (gaussDamp f ε) (openStrip d) :=
    hf.differentiableOn.mul (Differentiable.differentiableOn (by fun_prop))
  have hdisk := norm_le_inv_pi_mul_sq_setIntegral_closedBall hr_pos
    (hdiff_ε.diffContOnCl_ball hball_strip)
  have hdom_ball : ∫ w in closedBall ((l : ℂ) * k) r, ‖gaussDamp f ε w‖ ≤
      Real.exp (r ^ 2) * ∫ w in closedBall ((l : ℂ) * k) r, ‖f w‖ := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on
      (((hdiff_ε.continuousOn.mono hball_strip).norm).integrableOn_compact
        (isCompact_closedBall _ _))
      (((hf.continuousOn.mono hball_strip).norm.integrableOn_compact
        (isCompact_closedBall _ _)).const_mul _)
      isClosed_closedBall.measurableSet fun w hw ↦ ?_
    rw [norm_gaussDamp, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have him : |w.im| ≤ r := by
      simpa using (abs_im_le_norm (w - (l : ℂ) * k)).trans (mem_closedBall_iff_norm.mp hw)
    have him_sq : w.im ^ 2 ≤ r ^ 2 := by
      simpa using sq_le_sq.mpr (show |w.im| ≤ |r| by rwa [abs_of_pos hr_pos])
    nlinarith [hε.1, hε.2, sq_nonneg w.re, sq_nonneg w.im]
  exact hdisk.trans ((mul_le_mul_of_nonneg_left hdom_ball (by positivity)).trans_eq (by ring))

/-- **Infinite sinc quadrature aliasing bound on $B(\mathcal{D}_d)$** (Lund–Bowers): for
`MemHardyStrip f d` and step size $k > 0$,
$\left\|\int_{\mathbb{R}} f(x)\,\mathrm{d}x - k \sum_{l \in \mathbb{Z}} f(l k)\right\| \le
\frac{e^{-\pi d / k}}{2 \sinh(\pi d / k)} \mathcal{N}(f, d)$. -/
theorem norm_integral_sub_sincQuadInf_le_of_memHardyStrip {f : ℂ → ℂ} {d k : ℝ}
    (hf : MemHardyStrip f d) (hk : 0 < k) :
    ‖(∫ x : ℝ, f x) - (k : ℂ) * ∑' l : ℤ, f (l * k)‖ ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) *
        hardyStripNorm f d := by
  have h_substrip : ∀ η ∈ Ioo (0 : ℝ) d,
      ‖(∫ x : ℝ, f x) - (k : ℂ) * ∑' l : ℤ, f (l * k)‖ ≤
        (Real.exp (-Real.pi * η / k) / (2 * Real.sinh (Real.pi * η / k))) *
          stripBoundaryL1 f η := fun η hη ↦ by
    have hint_real := hf.integrable_real
    have h_int_lim : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, gaussDamp f ε x)
        (𝓝[>] 0) (𝓝 (∫ x : ℝ, f x)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x : ℝ ↦ ‖f x‖) ?_ ?_ hint_real.norm (Eventually.of_forall fun x ↦ ?_)
      · filter_upwards [self_mem_nhdsWithin] with ε _
        exact hint_real.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact Eventually.of_forall fun x ↦ by
          rw [norm_gaussDamp]; simp only [ofReal_re, ofReal_im, sq, mul_zero, add_zero]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
      · have hc : Continuous (fun ε : ℝ ↦ gaussDamp f ε x) := by dsimp [gaussDamp]; fun_prop
        simpa [gaussDamp] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_lhs_lim :=
      (h_int_lim.sub ((tendsto_tsum_gaussDamp_sample hf hk).const_mul (k : ℂ))).norm
    have h_bd_branch : ∀ σ : ℝ, σ ^ 2 = 1 →
        Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, ‖gaussDamp f ε ((x : ℂ) + ((σ * η : ℝ) : ℂ) * I)‖)
          (𝓝[>] 0) (𝓝 (∫ x : ℝ, ‖f ((x : ℂ) + ((σ * η : ℝ) : ℂ) * I)‖)) := fun σ hσ ↦ by
      have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
      have hy_lt : |σ * η| < d := by rw [abs_mul, hσ_abs, one_mul, abs_of_pos hη.1]; exact hη.2
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x : ℝ ↦ Real.exp (η ^ 2) * ‖f ((x : ℂ) + ((σ * η : ℝ) : ℂ) * I)‖)
        ?_ ?_ ((hf.integrable_horiz hy_lt).norm.const_mul _) (Eventually.of_forall fun x ↦ ?_)
      · filter_upwards [self_mem_nhdsWithin] with ε _
        exact ((hf.continuousOn.comp_continuous (by fun_prop) (fun _ ↦ by
          simpa [mem_openStrip_iff] using hy_lt) |>.mul (by fun_prop)).norm).aestronglyMeasurable
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
        exact Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_gaussDamp, mul_comm]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          have hsq : (σ * η) ^ 2 = η ^ 2 := by rw [mul_pow, hσ, one_mul]
          nlinarith [hε.1, hε.2, sq_nonneg x, sq_nonneg η, hsq]
      · have hc : Continuous (fun ε : ℝ ↦
            ‖gaussDamp f ε ((x : ℂ) + ((σ * η : ℝ) : ℂ) * I)‖) := by dsimp [gaussDamp]; fun_prop
        simpa [gaussDamp] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_bd_lim : Tendsto (fun ε : ℝ ↦ stripBoundaryL1 (gaussDamp f ε) η)
        (𝓝[>] 0) (𝓝 (stripBoundaryL1 f η)) := by
      rw [show (fun ε : ℝ ↦ stripBoundaryL1 (gaussDamp f ε) η) = fun ε : ℝ ↦
          (∫ x : ℝ, ‖gaussDamp f ε (x + η * I)‖) + ∫ x : ℝ, ‖gaussDamp f ε (x - η * I)‖ from
        funext fun ε ↦ stripBoundaryL1_def (gaussDamp f ε) η, stripBoundaryL1_def]
      exact (show Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, ‖gaussDamp f ε (x + η * I)‖) (𝓝[>] 0) _ by
          simpa using h_bd_branch 1 (by norm_num)).add
        (show Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, ‖gaussDamp f ε (x - η * I)‖) (𝓝[>] 0) _ by
          simpa [sub_eq_add_neg] using h_bd_branch (-1) (by norm_num))
    refine le_of_tendsto_of_tendsto h_lhs_lim (h_bd_lim.const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨C, hC_nn, hg_ε⟩ := exists_hasBiExpStripDecay_gaussDamp hf hη.1.le hη.2 hε
    exact norm_integral_sub_sincQuadInf_le hg_ε hη.1 zero_lt_one zero_lt_one hC_nn hk
  have hfac :
      Tendsto (fun y : ℝ ↦ Real.exp (-Real.pi * y / k) / (2 * Real.sinh (Real.pi * y / k)))
        (𝓝[<] d) (𝓝 (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k)))) :=
    (((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-Real.pi * y / k)).continuousAt.div
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * Real.sinh (Real.pi * y / k)).continuousAt
      (mul_ne_zero two_ne_zero (Real.sinh_pos_iff.mpr (by have := hf.pos; positivity)).ne')).tendsto
      ).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hfac.mul hf.tendsto_stripBoundaryL1) ?_
  filter_upwards [Ioo_mem_nhdsLT hf.pos] with η hη using h_substrip η hη

/-- Wrapper form of `norm_integral_sub_sincQuadInf_le_of_memHardyStrip` using
`sincQuadInfComplex`. -/
theorem norm_integral_sub_sincQuadInfComplex_le_of_memHardyStrip {f : ℂ → ℂ} {d k : ℝ}
    (hf : MemHardyStrip f d) (hk : 0 < k) :
    ‖(∫ x : ℝ, f x) - sincQuadInfComplex f k‖ ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) * hardyStripNorm f d := by
  rw [sincQuadInfComplex_def]; exact norm_integral_sub_sincQuadInf_le_of_memHardyStrip hf hk

/-- Real-slice infinite sinc quadrature aliasing bound on $B(\mathcal{D}_d)$: for
`MemHardyStrip f d` and step size $k > 0$,
$\left|\int_{\mathbb{R}} \mathrm{Re}\, f(x)\,\mathrm{d}x -
\mathrm{sincQuadInf}(\mathrm{Re}\, f, k)\right| \le
\frac{e^{-\pi d / k}}{2 \sinh(\pi d / k)} \mathcal{N}(f, d)$. -/
theorem abs_integral_re_sub_sincQuadInf_le_of_memHardyStrip {f : ℂ → ℂ} {d k : ℝ}
    (hf : MemHardyStrip f d) (hk : 0 < k) :
    |(∫ x : ℝ, (f x).re) - sincQuadInf (fun x ↦ (f x).re) k| ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) * hardyStripNorm f d := by
  have hre_int : ∫ x : ℝ, (f x).re = (∫ x : ℝ, f x).re := by
    simpa using Complex.reCLM.integral_comp_comm hf.integrable_real
  rw [hre_int, ← hf.re_sincQuadInfComplex hk, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_integral_sub_sincQuadInfComplex_le_of_memHardyStrip hf hk)

/-! ### Truncated sinc quadrature on $B(\mathcal{D}_d)$ under real-axis bi-exponential decay -/

/-- **Real-axis bi-exponential truncation tail bound**: if $f : \mathbb{C} \to \mathbb{C}$ is
continuous along $\mathbb{R}$ and satisfies $\|f(x)\| \le C e^{\alpha_- x}$ for $x \le 0$ and
$\|f(x)\| \le C e^{-\alpha_+ x}$ for $x \ge 0$ ($\alpha_- > 0$, $\alpha_+ > 0$, $C \ge 0$), then
for all $k > 0$ and $M, N \in \mathbb{N}$,
$\|\mathrm{sincQuadInfComplex}(f, k) - \mathrm{sincQuadTruncComplex}(f, k, M, N)\| \le
\frac{C}{\alpha_-} e^{-\alpha_- M k} + \frac{C}{\alpha_+} e^{-\alpha_+ N k}$. -/
theorem norm_sincQuadInfComplex_sub_sincQuadTruncComplex_le_of_real_decay
    {f : ℂ → ℂ} {α_neg α_pos C k : ℝ}
    (hf_cont : Continuous (fun x : ℝ ↦ f x))
    (h_neg : ∀ x : ℝ, x ≤ 0 → ‖f x‖ ≤ C * Real.exp (α_neg * x))
    (h_pos : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C * Real.exp (-α_pos * x))
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    ‖sincQuadInfComplex f k - sincQuadTruncComplex f k M N‖ ≤
      (C / α_neg) * Real.exp (-α_neg * M * k) + (C / α_pos) * Real.exp (-α_pos * N * k) := by
  have hreal : ∀ z ∈ closedStrip 0, (z.re : ℂ) = z := fun z hz ↦ by
    apply Complex.ext <;> simp [abs_nonpos_iff.mp (mem_closedStrip_iff.mp hz)]
  refine norm_sincQuadInfComplex_sub_sincQuadTruncComplex_le (hasBiExpStripDecay_iff.mpr
    ⟨by rw [show openStrip 0 = ∅ from by ext z; simp [mem_openStrip_iff, abs_nonneg]];
        exact differentiableOn_empty,
      (hf_cont.comp Complex.continuous_re).continuousOn.congr fun z hz ↦
        congrArg f (hreal z hz).symm,
      fun z hz hx ↦ by rw [← hreal z hz]; exact h_neg z.re hx,
      fun z hz hx ↦ by rw [← hreal z hz]; exact h_pos z.re hx⟩) le_rfl hα_neg hα_pos hC hk M N

/-- **Truncated Lund–Bowers sinc quadrature bound on $B(\mathcal{D}_d)$** (complex-valued form):
combining strip membership `MemHardyStrip f d` with real-axis bi-exponential decay yields the sum
of the open-strip aliasing error and the step-uniform exponential truncation tails. -/
theorem norm_integral_sub_sincQuadTruncComplex_le_of_memHardyStrip
    {f : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hf : MemHardyStrip f d)
    (h_neg : ∀ x : ℝ, x ≤ 0 → ‖f x‖ ≤ C * Real.exp (α_neg * x))
    (h_pos : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C * Real.exp (-α_pos * x))
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    ‖(∫ x : ℝ, f x) - sincQuadTruncComplex f k M N‖ ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) * hardyStripNorm f d +
        (C / α_pos) * Real.exp (-α_pos * N * k) + (C / α_neg) * Real.exp (-α_neg * M * k) := by
  have hf_real_cont : Continuous (fun x : ℝ ↦ f x) := hf.continuousOn.comp_continuous
    Complex.continuous_ofReal fun _ ↦ by simpa [mem_openStrip_iff] using hf.pos
  linarith [norm_integral_sub_sincQuadInfComplex_le_of_memHardyStrip hf hk,
    norm_sincQuadInfComplex_sub_sincQuadTruncComplex_le_of_real_decay
      hf_real_cont h_neg h_pos hα_neg hα_pos hC hk M N,
    norm_sub_le_norm_sub_add_norm_sub (∫ x : ℝ, f x) (sincQuadInfComplex f k)
      (sincQuadTruncComplex f k M N)]

/-- **Truncated Lund–Bowers sinc quadrature bound on $B(\mathcal{D}_d)$** (real-slice form). -/
theorem abs_integral_re_sub_sincQuadTrunc_le_of_memHardyStrip
    {f : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hf : MemHardyStrip f d)
    (h_neg : ∀ x : ℝ, x ≤ 0 → ‖f x‖ ≤ C * Real.exp (α_neg * x))
    (h_pos : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C * Real.exp (-α_pos * x))
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    |(∫ x : ℝ, (f x).re) - sincQuadTrunc (fun x ↦ (f x).re) k M N| ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) * hardyStripNorm f d +
        (C / α_pos) * Real.exp (-α_pos * N * k) + (C / α_neg) * Real.exp (-α_neg * M * k) := by
  have hre_int : ∫ x : ℝ, (f x).re = (∫ x : ℝ, f x).re := by
    simpa using Complex.reCLM.integral_comp_comm hf.integrable_real
  rw [hre_int, ← re_sincQuadTruncComplex, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_integral_sub_sincQuadTruncComplex_le_of_memHardyStrip
      hf h_neg h_pos hα_neg hα_pos hC hk M N)

/-! ### Algebraic-decay separation witness $(1 + z^2)^{-1}$ and constant non-membership witness -/

/-- **Positive algebraic-decay witness**: for every $0 < d < 1$, the rational function
$z \mapsto (1 + z^2)^{-1}$ (which has poles at $\pm i$ and only $O(|x|^{-2})$ real-axis decay)
belongs to `MemHardyStrip (fun z ↦ (1 + z ^ 2)⁻¹) d`. -/
theorem memHardyStrip_inv_one_add_sq {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    MemHardyStrip (fun z : ℂ ↦ (1 + z ^ 2)⁻¹) d := by
  have h1d : 0 < 1 - d ^ 2 := by nlinarith
  have hre_lower : ∀ z ∈ closedStrip d, (1 - d ^ 2) * (1 + z.re ^ 2) ≤ ‖1 + z ^ 2‖ := fun z hz ↦ by
    have him_sq : z.im ^ 2 ≤ d ^ 2 := by
      simpa using sq_le_sq.mpr (show |z.im| ≤ |d| by rwa [abs_of_pos hd0, ← mem_closedStrip_iff])
    have hre_eq : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by
      simp only [sq, add_re, one_re, mul_re]; ring
    exact (show (1 - d ^ 2) * (1 + z.re ^ 2) ≤ 1 + z.re ^ 2 - z.im ^ 2 by
      nlinarith [sq_nonneg d, sq_nonneg z.re]).trans
      (hre_eq.symm.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  have hne : ∀ z ∈ closedStrip d, 1 + z ^ 2 ≠ 0 := fun z hz h0 ↦ by
    have h := hre_lower z hz; rw [h0, norm_zero] at h; nlinarith [sq_nonneg z.re]
  have hinv_le : ∀ z ∈ closedStrip d,
      ‖(1 + z ^ 2)⁻¹‖ ≤ (1 - d ^ 2)⁻¹ * (1 + z.re ^ 2)⁻¹ := fun z hz ↦ by
    rw [norm_inv, ← mul_inv]; exact inv_anti₀ (mul_pos h1d (by positivity)) (hre_lower z hz)
  have hcont_cl : ContinuousOn (fun z : ℂ ↦ (1 + z ^ 2)⁻¹) (closedStrip d) :=
    ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) hne
  have hmaj : Integrable (fun x : ℝ ↦ (1 - d ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (1 - d ^ 2)⁻¹
  have hbranch : ∀ {η : ℝ}, η ∈ Ioo 0 d → ∀ σ : ℝ, |σ| = 1 →
      Integrable (fun x : ℝ ↦ (1 + ((x : ℂ) + ((σ * η : ℝ) : ℂ) * I) ^ 2)⁻¹) ∧
        (∫ x : ℝ, ‖(1 + ((x : ℂ) + ((σ * η : ℝ) : ℂ) * I) ^ 2)⁻¹‖) ≤
          ∫ x : ℝ, (1 - d ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := fun {η} hη σ hσ ↦ by
    have hy_le : |σ * η| ≤ d := by rw [abs_mul, hσ, one_mul, abs_of_pos hη.1]; exact hη.2.le
    have hc := hcont_cl.comp_continuous (by fun_prop : Continuous
      fun x : ℝ ↦ (x : ℂ) + ((σ * η : ℝ) : ℂ) * I) fun _ ↦ by
      simpa [mem_closedStrip_iff] using hy_le
    have hpt : ∀ x : ℝ, ‖(1 + ((x : ℂ) + ((σ * η : ℝ) : ℂ) * I) ^ 2)⁻¹‖ ≤
        (1 - d ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := fun x ↦ by
      simpa using hinv_le ((x : ℂ) +
        ((σ * η : ℝ) : ℂ) * I) (by simpa [mem_closedStrip_iff] using hy_le)
    have hint := hmaj.mono' hc.aestronglyMeasurable (Eventually.of_forall hpt)
    exact ⟨hint, MeasureTheory.integral_mono hint.norm hmaj hpt⟩
  refine (memHardyStrip_of_uniform_bound (f := fun z : ℂ ↦ (1 + z ^ 2)⁻¹) hd0
    (DifferentiableOn.inv (Differentiable.differentiableOn (by fun_prop))
      fun z hz ↦ hne z (openStrip_subset_closedStrip d hz))
    (a := 0) (B := 2 * ∫ x : ℝ, (1 - d ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) ⟨le_rfl, zero_lt_one⟩
    (Eventually.of_forall fun x ↦ ((hcont_cl.comp (by fun_prop : ContinuousOn
      (fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * I) (Icc (-d) d)) fun η hη ↦ by
      simpa [mem_closedStrip_iff] using abs_le.mpr hη).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self) ?_ ?_ ?_).1
  · refine IsBigO.of_bound (2 * d * (1 - d ^ 2)⁻¹) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.rpow_zero, norm_one, mul_one]
    refine (norm_setIntegral_le_of_norm_le_const (C := (1 - d ^ 2)⁻¹) measure_Ioo_lt_top
      fun η hη ↦ ?_).trans_eq (by rw [Real.volume_real_Ioo_of_le (by linarith)]; ring)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hle := hinv_le ((x : ℂ) + η * I) (by simpa [mem_closedStrip_iff] using (abs_lt.mpr hη).le)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hle
    exact hle.trans (mul_le_of_le_one_right (inv_nonneg.mpr h1d.le)
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])))
  · exact fun η hη ↦ ⟨by simpa using (hbranch hη 1 (by norm_num)).1,
      by simpa [sub_eq_add_neg] using (hbranch hη (-1) (by norm_num)).1⟩
  · intro η hη; rw [stripBoundaryL1_def]
    linarith [show (∫ x : ℝ, ‖(1 + ((x : ℂ) + (η : ℂ) * I) ^ 2)⁻¹‖) ≤
        ∫ x : ℝ, (1 - d ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ by simpa using (hbranch hη 1 (by norm_num)).2,
      show (∫ x : ℝ, ‖(1 + ((x : ℂ) - (η : ℂ) * I) ^ 2)⁻¹‖) ≤
        ∫ x : ℝ, (1 - d ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ by
        simpa [sub_eq_add_neg] using (hbranch hη (-1) (by norm_num)).2]

/-- **Class separation**: $(1 + z^2)^{-1}$ fails `HasBiExpStripDecay` for every $d \ge 0$,
$\alpha_+ > 0$, and $C, \alpha_- \in \mathbb{R}$, proving that `MemHardyStrip` strictly extends
`HasBiExpStripDecay`. -/
theorem not_hasBiExpStripDecay_inv_one_add_sq {d α_neg α_pos C : ℝ}
    (hd : 0 ≤ d) (hα_pos : 0 < α_pos) :
    ¬ HasBiExpStripDecay (fun z : ℂ ↦ (1 + z ^ 2)⁻¹) d α_neg α_pos C := fun hg ↦ by
  have hg_pos := (hasBiExpStripDecay_iff.mp hg).2.2.2
  have h0_lim : Tendsto (fun x : ℝ ↦ C * Real.exp (-α_pos * x)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hα_pos))).congr fun _ ↦ by simp).const_mul C
  have hsum_lim : Tendsto (fun x : ℝ ↦ C * ((1 + x ^ 2) * Real.exp (-α_pos * x)))
      atTop (𝓝 0) := by
    have h2 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hα_pos)).const_mul (α_pos⁻¹ ^ 2)).const_mul C
    simpa using (h0_lim.add h2).congr fun x ↦ by
      simp only [Function.comp_apply, id_eq]; field_simp [hα_pos.ne']
  have hle_one : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ C * ((1 + x ^ 2) * Real.exp (-α_pos * x)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hpt := hg_pos (x : ℂ) (by simpa [mem_closedStrip_iff] using hd) (by simpa using hx)
    have hnorm : ‖(1 + (x : ℂ) ^ 2)⁻¹‖ = (1 + x ^ 2)⁻¹ := by
      rw [norm_inv, show (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm, ofReal_re, inv_le_iff_one_le_mul₀' (by positivity)] at hpt; linarith
  linarith [ge_of_tendsto hsum_lim hle_one]

/-- **Negative witness**: the constant function $z \mapsto 1$ fails `MemHardyStrip` for every
$d \in \mathbb{R}$. -/
theorem not_memHardyStrip_const_one (d : ℝ) :
    ¬ MemHardyStrip (fun _ : ℂ ↦ (1 : ℂ)) d := fun hf ↦ by
  have hint := hf.integrable_real
  rw [integrable_const_iff_isFiniteMeasure one_ne_zero] at hint
  exact absurd hint.measure_univ_lt_top (by simp)

/-- Witness that `MemHardyStrip` strictly contains `HasBiExpStripDecay` on `openStrip (1 / 2)`. -/
theorem exists_memHardyStrip_and_not_hasBiExpStripDecay :
    ∃ f : ℂ → ℂ, MemHardyStrip f (1 / 2) ∧
      ∀ α_neg α_pos C : ℝ, 0 < α_pos → ¬ HasBiExpStripDecay f (1 / 2) α_neg α_pos C :=
  ⟨fun z ↦ (1 + z ^ 2)⁻¹, memHardyStrip_inv_one_add_sq (by norm_num) (by norm_num),
    fun _ _ _ hα_pos ↦ not_hasBiExpStripDecay_inv_one_add_sq (by norm_num) hα_pos⟩

/-- Combined non-vacuity and non-tautology witness for `MemHardyStrip` on `openStrip (1 / 2)`. -/
theorem exists_and_exists_not_memHardyStrip :
    (∃ f : ℂ → ℂ, MemHardyStrip f (1 / 2)) ∧ ∃ f : ℂ → ℂ, ¬ MemHardyStrip f (1 / 2) :=
  ⟨⟨fun z ↦ (1 + z ^ 2)⁻¹, memHardyStrip_inv_one_add_sq (by norm_num) (by norm_num)⟩,
    ⟨fun _ ↦ 1, not_memHardyStrip_const_one (1 / 2)⟩⟩

end Quadrature

end
