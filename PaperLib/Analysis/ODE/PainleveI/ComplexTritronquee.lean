module

public import PaperLib.Analysis.ODE.PainleveI.ComplexFormal

import PaperLib.Analysis.PainleveI.OscillatoryVolterra
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Holomorphic Tritronquée Solution of Painlevé I via Shifted-Ray Contraction

This module constructs the unique holomorphic Boutroux tritronquée solution $y_0(z)$ of the first
Painlevé equation $y''(z) = 6 y(z)^2 - z$ on a large sector containing
$\{|\arg z| \le 7\pi / 15, |z| \ge R_0\}$ (strictly containing the $2\pi / 5$ Stokes rays):

1. **Shifted-ray Green's operator (`rayIntegral`, `shiftedRayOp`)**: for $g$ bounded, continuous on
   $D_R = \{t : \mathrm{Re} t + |\mathrm{Im} t| / 3 \ge R\}$, and holomorphic on
   $D_R^\circ$, $(\mathcal{T} g)(t) = \frac{1}{2i}(h_+(g)(t) - h_-(g)(t))$ is holomorphic on
   $D_R^\circ$, preserves conjugation symmetry, preserves $O(\|t\|^{-p})$ decay, and satisfies
   $(\mathcal{T} g)'' + \mathcal{T} g = g$.
2. **Banach fixed-point existence (`exists_complexBoutroux_sol`)**: for every $M \ge 1$, the
   nonlinear Boutroux integral operator has a unique holomorphic conjugation-symmetric fixed point
   $w_M$ on $D_{R_M}$ with $\|w_M(s)\| \le B_M \|s\|^{-(2M + 3/2)}$.
3. **Global holomorphic tritronquée solution (`exists_complexTritronquee`)**: pulling back $w_M$
   and identifying all orders via `ODE.eventuallyEq_of_painleveINeg_decay` and analytic continuation
   yields a single conjugation-symmetric holomorphic solution $y_0$ with uniform all-orders
   negative-branch asymptotics on $\{|\arg z| \le 7\pi / 15, |z| \ge R_N\}$.

## References

* P. Boutroux, *Recherches sur les transcendantes de M. Painlevé et l'étude asymptotique des
  équations différentielles du second ordre*, *Ann. Sci. Éc. Norm. Supér.* (3) **30** (1913),
  255–375, DOI: 10.24033/asens.661.
* N. Joshi and A. V. Kitaev, *On Boutroux's tritronquée solutions of the first Painlevé equation*,
  *Stud. Appl. Math.* **107** (2001), no. 3, 253–291, DOI: 10.1111/1467-9590.00187 (MR1854431).
* O. Costin, R. D. Costin, and M. Huang, *Proof of the Dubrovin conjecture and analysis of the
  tritronquée solutions of $P_I$*, *Duke Math. J.* **163** (2014), no. 10, 1859–1896,
  DOI: 10.1215/00127094-2738513 (MR3229043).
-/

namespace PaperLib.Analysis.ODE.PainleveI

open Complex Filter MeasureTheory Metric Set PaperLib.Analysis.PainleveI
open scoped Topology BoundedContinuousFunction

/-! ### 1. Shifted-Ray Green's Operator on `boutrouxDomain` -/

section ShiftedRay

/-- Direction vector $3 + s i$ of the shifted ray in Boutroux coordinates ($s = \pm 1$). -/
public noncomputable def rayDir (s : ℝ) : ℂ := (3 : ℂ) + (s : ℂ) * I

/-- Exponential decay rate $-1 + 3 s i = s i (3 + s i)$ along the shifted ray ($s = \pm 1$). -/
public noncomputable def rayRate (s : ℝ) : ℂ := (-1 : ℂ) + (3 * s : ℂ) * I

/-- Algebraic factorization $\lambda_s = s i\, d_s$ for $s = \pm 1$. -/
public lemma rayRate_eq {s : ℝ} (hs : s ^ 2 = 1) : rayRate s = (s : ℂ) * I * rayDir s := by
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [rayRate, rayDir]
  calc (-1 : ℂ) + (3 * s : ℂ) * I
    _ = 3 * (s : ℂ) * I + (s : ℂ) ^ 2 * I ^ 2 := by rw [hs', Complex.I_sq]; ring
    _ = (s : ℂ) * I * ((3 : ℂ) + (s : ℂ) * I) := by ring

/-- Complex conjugation reverses the shifted ray sign: $\overline{d_s} = d_{-s}$. -/
@[simp] public lemma rayDir_conj (s : ℝ) : starRingEnd ℂ (rayDir s) = rayDir (-s) := by
  simp [rayDir, map_ofNat]

/-- Complex conjugation reverses the ray rate sign: $\overline{\lambda_s} = \lambda_{-s}$. -/
public lemma rayRate_conj (s : ℝ) : starRingEnd ℂ (rayRate s) = rayRate (-s) := by
  simp [rayRate, map_ofNat]

private lemma norm_rayDir_le {s : ℝ} (hs : |s| ≤ 1) : ‖rayDir s‖ ≤ 4 := by
  have hsq : ‖rayDir s‖ ^ 2 = 9 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [rayDir]; ring
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs]
  nlinarith [norm_nonneg (rayDir s)]

private lemma norm_exp_rayRate (s τ : ℝ) :
    ‖Complex.exp (rayRate s * (τ : ℂ))‖ = Real.exp (-τ) := by
  rw [Complex.norm_exp]; congr 1; simp [rayRate]

/-- Single shifted-ray Laplace integral
$h_s(g)(t) = (3 + s i) \int_0^\infty e^{(-1 + 3 s i)\tau} g(t + (3 + s i)\tau)\, d\tau$. -/
public noncomputable def rayIntegral (s : ℝ) (g : ℂ → ℂ) (t : ℂ) : ℂ :=
  rayDir s * ∫ τ in Ioi (0 : ℝ),
    Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))

/-- Shifted-ray Green's operator $\mathcal{T} g = \frac{1}{2i}(h_+(g) - h_-(g))$ inverting
$D^2 + 1$ on `boutrouxOpenDomain R`. -/
public noncomputable def shiftedRayOp (g : ℂ → ℂ) (t : ℂ) : ℂ :=
  (1 / (2 * I)) * (rayIntegral 1 g t - rayIntegral (-1) g t)

private lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Ioi 0) volume := by
  have h := (integrableOn_exp_mul_complex_Ioi (a := (-1 : ℂ)) (by simp) 0).norm
  exact h.congr (ae_of_all _ fun τ ↦ by dsimp only; rw [Complex.norm_exp]; simp)

private lemma integrableOn_rayIntegrand {R B : ℝ} {g : ℂ → ℂ} {s : ℝ} (hs : |s| ≤ 1)
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B)
    {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ)))
      (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ)))
      (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn
        (fun τ : ℝ ↦ Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))) (Ioi 0) := by
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      refine hg_cont.comp (Continuous.continuousOn (by fun_prop)) ?_
      intro τ hτ
      exact add_ray_mem_boutrouxDomain ht (le_of_lt hτ) s hs
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_exp_neg_Ioi.mul_const B).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [norm_mul, norm_exp_rayRate]
  exact mul_le_mul_of_nonneg_left (hg_bound _ (add_ray_mem_boutrouxDomain ht (le_of_lt hτ) s hs))
    (Real.exp_pos _).le

private lemma norm_rayIntegral_le {R B : ℝ} {g : ℂ → ℂ} {s : ℝ} (hs : |s| ≤ 1)
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B)
    {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    ‖rayIntegral s g t‖ ≤ 4 * B := by
  rw [rayIntegral, norm_mul]
  have hI := integrableOn_rayIntegrand hs hg_cont hg_bound ht
  have hint : ‖∫ τ in Ioi (0 : ℝ),
      Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))‖ ≤ B := by
    calc ‖∫ τ in Ioi (0 : ℝ),
          Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))‖
      _ ≤ ∫ τ in Ioi (0 : ℝ), ‖Complex.exp (rayRate s * (τ : ℂ)) *
            g (t + rayDir s * (τ : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * B := by
        refine setIntegral_mono_on hI.norm (integrableOn_exp_neg_Ioi.mul_const B)
          measurableSet_Ioi fun τ hτ ↦ ?_
        rw [norm_mul, norm_exp_rayRate]
        exact mul_le_mul_of_nonneg_left
          (hg_bound _ (add_ray_mem_boutrouxDomain ht (le_of_lt hτ) s hs)) (Real.exp_pos _).le
      _ = B := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  exact mul_le_mul (norm_rayDir_le hs) hint (norm_nonneg _) (by norm_num)

/-- Uniform operator bound $\|(\mathcal{T} g)(t)\| \le 4 B$ for bounded continuous $g$ on
`boutrouxDomain R`. -/
public lemma norm_shiftedRayOp_le {R B : ℝ} {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B)
    {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    ‖shiftedRayOp g t‖ ≤ 4 * B := by
  rw [shiftedRayOp, norm_mul]
  have hcoef : ‖(1 : ℂ) / (2 * I)‖ = 1 / 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  rw [hcoef]
  have h1 := norm_rayIntegral_le (s := 1) (by norm_num) hg_cont hg_bound ht
  have h2 := norm_rayIntegral_le (s := -1) (by norm_num) hg_cont hg_bound ht
  have hsub : ‖rayIntegral 1 g t - rayIntegral (-1) g t‖ ≤ 8 * B :=
    (norm_sub_le _ _).trans (by linarith)
  linarith

/-- Weighted inverse-power preservation: for $R > 0$, $B \ge 0$, and $p \ge 0$, if
$\|g(w)\| \le B \|w\|^{-p}$ on `boutrouxDomain R`, then
$\|(\mathcal{T} g)(t)\| \le 4 \cdot 4^p B \|t\|^{-p}$ on `boutrouxDomain R`. -/
public lemma norm_shiftedRayOp_weighted_le {R B p : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hp : 0 ≤ p)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B * ‖w‖ ^ (-p))
    {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    ‖shiftedRayOp g t‖ ≤ 4 * (4 ^ p) * B * ‖t‖ ^ (-p) := by
  have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le (by positivity) (half_le_norm_of_mem_boutrouxDomain ht)
  have hglobal : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B * (R / 2) ^ (-p) := by
    intro w hw
    have hw_ge : R / 2 ≤ ‖w‖ := half_le_norm_of_mem_boutrouxDomain hw
    have hpow : ‖w‖ ^ (-p) ≤ (R / 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge (by linarith)
    exact (hg_bound w hw).trans (mul_le_mul_of_nonneg_left hpow hB)
  have hray : ∀ s : ℝ, |s| ≤ 1 → ‖rayIntegral s g t‖ ≤ 4 * (4 ^ p) * B * ‖t‖ ^ (-p) := by
    intro s hs
    rw [rayIntegral, norm_mul]
    have hI := integrableOn_rayIntegrand hs hg_cont hglobal ht
    have hint : ‖∫ τ in Ioi (0 : ℝ),
        Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))‖ ≤
        4 ^ p * B * ‖t‖ ^ (-p) := by
      calc ‖∫ τ in Ioi (0 : ℝ),
            Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))‖
        _ ≤ ∫ τ in Ioi (0 : ℝ), ‖Complex.exp (rayRate s * (τ : ℂ)) *
              g (t + rayDir s * (τ : ℂ))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * (4 ^ p * B * ‖t‖ ^ (-p)) := by
          refine setIntegral_mono_on hI.norm (integrableOn_exp_neg_Ioi.mul_const _)
            measurableSet_Ioi fun τ hτ ↦ ?_
          rw [norm_mul, norm_exp_rayRate]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hmem := add_ray_mem_boutrouxDomain ht (le_of_lt hτ) s hs
          have hq := norm_ge_quarter_of_mem_boutrouxDomain hR ht (le_of_lt hτ) hs
          have hpow : ‖t + rayDir s * (τ : ℂ)‖ ^ (-p) ≤ (‖t‖ / 4) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith)
          have hpow_eq : (‖t‖ / 4) ^ (-p) = 4 ^ p * ‖t‖ ^ (-p) := by
            rw [Real.div_rpow ht_pos.le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm]
          rw [hpow_eq] at hpow
          exact (hg_bound _ hmem).trans (by dsimp [rayDir] at hpow; nlinarith)
        _ = 4 ^ p * B * ‖t‖ ^ (-p) := by
          rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
    calc ‖rayDir s‖ * ‖∫ τ in Ioi (0 : ℝ),
          Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))‖
      _ ≤ 4 * (4 ^ p * B * ‖t‖ ^ (-p)) :=
        mul_le_mul (norm_rayDir_le hs) hint (norm_nonneg _) (by norm_num)
      _ = 4 * (4 ^ p) * B * ‖t‖ ^ (-p) := by ring
  rw [shiftedRayOp, norm_mul]
  have hcoef : ‖(1 : ℂ) / (2 * I)‖ = 1 / 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  rw [hcoef]
  have h1 := hray 1 (by norm_num)
  have h2 := hray (-1) (by norm_num)
  have hsub := (norm_sub_le _ _).trans (add_le_add h1 h2)
  linarith

private lemma continuousOn_rayIntegral {R B : ℝ} {g : ℂ → ℂ} {s : ℝ} (hs : |s| ≤ 1)
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B) :
    ContinuousOn (rayIntegral s g) (boutrouxDomain R) := by
  refine continuousOn_const.mul ?_
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun τ : ℝ ↦ Real.exp (-τ) * B) ?_ ?_ ?_ ?_
  · intro t ht
    exact (integrableOn_rayIntegrand hs hg_cont hg_bound ht).aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_mul, norm_exp_rayRate]
    exact mul_le_mul_of_nonneg_left
      (hg_bound _ (add_ray_mem_boutrouxDomain ht (le_of_lt hτ) s hs)) (Real.exp_pos _).le
  · exact integrableOn_exp_neg_Ioi.mul_const B
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    refine continuousOn_const.mul ?_
    refine hg_cont.comp (continuousOn_id.add continuousOn_const) ?_
    intro t ht
    exact add_ray_mem_boutrouxDomain ht (le_of_lt hτ) s hs

/-- Continuity of `shiftedRayOp g` on `boutrouxDomain R` for bounded continuous $g$. -/
public lemma continuousOn_shiftedRayOp {R B : ℝ} {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B) :
    ContinuousOn (shiftedRayOp g) (boutrouxDomain R) :=
  continuousOn_const.mul
    ((continuousOn_rayIntegral (by norm_num) hg_cont hg_bound).sub
      (continuousOn_rayIntegral (by norm_num) hg_cont hg_bound))

private lemma rayIntegral_conj {R B : ℝ} {g : ℂ → ℂ} {s : ℝ} (hs : |s| ≤ 1)
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B)
    (hg_conj : ∀ w ∈ boutrouxDomain R, g (starRingEnd ℂ w) = starRingEnd ℂ (g w))
    {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    rayIntegral (-s) g (starRingEnd ℂ t) = starRingEnd ℂ (rayIntegral s g t) := by
  have hI := integrableOn_rayIntegrand hs hg_cont hg_bound ht
  rw [rayIntegral, rayIntegral, map_mul, rayDir_conj]
  congr 1
  have hcomm : ∫ τ in Ioi (0 : ℝ),
      starRingEnd ℂ (Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))) =
      starRingEnd ℂ (∫ τ in Ioi (0 : ℝ),
        Complex.exp (rayRate s * (τ : ℂ)) * g (t + rayDir s * (τ : ℂ))) :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hI
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  have hmem := add_ray_mem_boutrouxDomain ht (le_of_lt hτ) s hs
  have harg : starRingEnd ℂ t + rayDir (-s) * (τ : ℂ) =
      starRingEnd ℂ (t + rayDir s * (τ : ℂ)) := by
    rw [map_add, map_mul, rayDir_conj, Complex.conj_ofReal]
  have hexp : Complex.exp (rayRate (-s) * (τ : ℂ)) =
      starRingEnd ℂ (Complex.exp (rayRate s * (τ : ℂ))) := by
    rw [← Complex.exp_conj, map_mul, rayRate_conj, Complex.conj_ofReal]
  rw [harg, hexp]
  dsimp only [rayDir] at hmem ⊢
  rw [hg_conj _ hmem, map_mul]

/-- Conjugation symmetry preservation of `shiftedRayOp` on `boutrouxDomain R`. -/
public lemma shiftedRayOp_conj {R B : ℝ} {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B)
    (hg_conj : ∀ w ∈ boutrouxDomain R, g (starRingEnd ℂ w) = starRingEnd ℂ (g w))
    {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    shiftedRayOp g (starRingEnd ℂ t) = starRingEnd ℂ (shiftedRayOp g t) := by
  have h1 := rayIntegral_conj (s := 1) (by norm_num) hg_cont hg_bound hg_conj ht
  have h2 := rayIntegral_conj (s := -1) (by norm_num) hg_cont hg_bound hg_conj ht
  simp only [neg_neg] at h2
  rw [shiftedRayOp, shiftedRayOp, map_mul, map_sub, h1, h2]
  have hcoef : starRingEnd ℂ ((1 : ℂ) / (2 * I)) = -((1 : ℂ) / (2 * I)) := by
    simp [map_ofNat]
  rw [hcoef]; ring

/-- Linearity under subtraction for `shiftedRayOp` on `boutrouxDomain R`. -/
public lemma shiftedRayOp_sub {R B₁ B₂ : ℝ} {g₁ g₂ : ℂ → ℂ}
    (h1c : ContinuousOn g₁ (boutrouxDomain R)) (h1b : ∀ w ∈ boutrouxDomain R, ‖g₁ w‖ ≤ B₁)
    (h2c : ContinuousOn g₂ (boutrouxDomain R)) (h2b : ∀ w ∈ boutrouxDomain R, ‖g₂ w‖ ≤ B₂)
    {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    shiftedRayOp g₁ t - shiftedRayOp g₂ t = shiftedRayOp (fun w ↦ g₁ w - g₂ w) t := by
  have hray : ∀ s : ℝ, |s| ≤ 1 →
      rayIntegral s g₁ t - rayIntegral s g₂ t = rayIntegral s (fun w ↦ g₁ w - g₂ w) t := by
    intro s hs
    have hI1 := integrableOn_rayIntegrand hs h1c h1b ht
    have hI2 := integrableOn_rayIntegrand hs h2c h2b ht
    rw [rayIntegral, rayIntegral, rayIntegral, ← mul_sub, ← integral_sub hI1 hI2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    ring
  rw [shiftedRayOp, shiftedRayOp, shiftedRayOp]
  have h1 := hray 1 (by norm_num)
  have h2 := hray (-1) (by norm_num)
  linear_combination (1 / (2 * I)) * h1 - (1 / (2 * I)) * h2

private lemma closedBall_add_ray_subset_boutrouxOpen {R : ℝ} {t : ℂ}
    (ht : t ∈ boutrouxOpenDomain R) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ ball t δ, ∀ τ : ℝ, 0 ≤ τ → ∀ s : ℝ, |s| ≤ 1 →
        closedBall (u + rayDir s * (τ : ℂ)) δ ⊆ boutrouxOpenDomain R := by
  have hgt : R < t.re + |t.im| / 3 := mem_boutrouxOpenDomain_iff.mp ht
  refine ⟨(t.re + |t.im| / 3 - R) / 4, by linarith, fun u hu τ hτ s hs v hv ↦ ?_⟩
  set δ := (t.re + |t.im| / 3 - R) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ_eq : 4 * δ = t.re + |t.im| / 3 - R := by dsimp [δ]; ring
  set w := v - rayDir s * (τ : ℂ)
  have hw_dist : ‖w - t‖ < 2 * δ := by
    have h1 : ‖v - (u + rayDir s * (τ : ℂ))‖ ≤ δ := by
      simpa [mem_closedBall, dist_eq_norm] using hv
    have h2 : ‖u - t‖ < δ := by simpa [mem_ball, dist_eq_norm] using hu
    have heq : w - t = (v - (u + rayDir s * (τ : ℂ))) + (u - t) := by dsimp [w]; ring
    rw [heq]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hw_open : R < w.re + |w.im| / 3 := by
    have hre : |w.re - t.re| ≤ ‖w - t‖ := by
      simpa using Complex.abs_re_le_norm (w - t)
    have him : |w.im - t.im| ≤ ‖w - t‖ := by
      simpa using Complex.abs_im_le_norm (w - t)
    have habs : |t.im| - |w.im| ≤ |w.im - t.im| := by
      have := abs_sub_abs_le_abs_sub t.im w.im
      rwa [abs_sub_comm] at this
    linarith [(abs_le.mp hre).1, hw_dist, habs, him, hδ_eq]
  have hv_eq : v = w + rayDir s * (τ : ℂ) := by dsimp [w]; ring
  rw [hv_eq, mem_boutrouxOpenDomain_iff]
  have hmem := add_ray_mem_boutrouxDomain (R := w.re + |w.im| / 3)
    (mem_boutrouxDomain_iff.mpr le_rfl) hτ s hs
  exact lt_of_lt_of_le hw_open (mem_boutrouxDomain_iff.mp hmem)

/-- Differentiability and exact first-order ODE for the shifted-ray integral:
for $g$ bounded continuous on $D_R$ and holomorphic on $D_R^\circ$,
$h_s(g)'(t) = -g(t) - s i\, h_s(g)(t)$ ($s^2 = 1$). -/
public theorem hasDerivAt_rayIntegral {R B : ℝ} {g : ℂ → ℂ} {s : ℝ} (hs : s ^ 2 = 1)
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B)
    (hg_diff : DifferentiableOn ℂ g (boutrouxOpenDomain R))
    {t : ℂ} (ht : t ∈ boutrouxOpenDomain R) :
    HasDerivAt (rayIntegral s g) (-g t - (s : ℂ) * I * rayIntegral s g t) t := by
  have hs_abs : |s| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨δ, hδ_pos, hball⟩ := closedBall_add_ray_subset_boutrouxOpen ht
  have hderiv_bound : ∀ u ∈ ball t δ, ∀ τ : ℝ, 0 ≤ τ →
      ‖deriv g (u + rayDir s * (τ : ℂ))‖ ≤ B / δ := by
    intro u hu τ hτ
    have hsub := hball u hu τ hτ s hs_abs
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ_pos ?_ ?_
    · refine ⟨hg_diff.mono (ball_subset_closedBall.trans hsub), ?_⟩
      rw [closure_ball _ hδ_pos.ne']
      exact (hg_diff.mono hsub).continuousOn
    · intro z hz
      exact hg_bound z
        (boutrouxOpenDomain_subset_boutrouxDomain R (hsub (sphere_subset_closedBall hz)))
  let F : ℂ → ℝ → ℂ := fun u τ ↦
    Complex.exp (rayRate s * (τ : ℂ)) * g (u + rayDir s * (τ : ℂ))
  let F' : ℂ → ℝ → ℂ := fun u τ ↦
    Complex.exp (rayRate s * (τ : ℂ)) * deriv g (u + rayDir s * (τ : ℂ))
  have hparam : IntegrableOn (F' t) (Ioi 0) volume ∧
      HasDerivAt (fun u ↦ ∫ τ in Ioi (0 : ℝ), F u τ) (∫ τ in Ioi (0 : ℝ), F' t τ) t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := ball t δ) (bound := fun τ : ℝ ↦ Real.exp (-τ) * (B / δ))
      (ball_mem_nhds t hδ_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [ball_mem_nhds t hδ_pos] with u hu
      have hu_mem : u ∈ boutrouxDomain R :=
        boutrouxOpenDomain_subset_boutrouxDomain R
          (by simpa using hball u hu 0 le_rfl s hs_abs (mem_closedBall_self hδ_pos.le))
      exact (integrableOn_rayIntegrand hs_abs hg_cont hg_bound hu_mem).aestronglyMeasurable
    · exact integrableOn_rayIntegrand hs_abs hg_cont hg_bound
        (boutrouxOpenDomain_subset_boutrouxDomain R ht)
    · have hcont' : ContinuousOn (F' t) (Ioi 0) := by
        refine (Continuous.continuousOn (by fun_prop)).mul ?_
        refine (hg_diff.deriv (isOpen_boutrouxOpenDomain R)).continuousOn.comp
          (Continuous.continuousOn (by fun_prop)) ?_
        intro τ hτ
        exact hball t (mem_ball_self hδ_pos) τ (le_of_lt hτ) s hs_abs
          (mem_closedBall_self hδ_pos.le)
      exact hcont'.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ u hu
      dsimp only [F']
      rw [norm_mul, norm_exp_rayRate]
      exact mul_le_mul_of_nonneg_left (hderiv_bound u hu τ (le_of_lt hτ)) (Real.exp_pos _).le
    · exact integrableOn_exp_neg_Ioi.mul_const (B / δ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ u hu
      have hmem := hball u hu τ (le_of_lt hτ) s hs_abs (mem_closedBall_self hδ_pos.le)
      have hgd : HasDerivAt g (deriv g (u + rayDir s * (τ : ℂ))) (u + rayDir s * (τ : ℂ)) :=
        (hg_diff.differentiableAt ((isOpen_boutrouxOpenDomain R).mem_nhds hmem)).hasDerivAt
      have hadd : HasDerivAt (fun w : ℂ ↦ w + rayDir s * (τ : ℂ)) 1 u :=
        (hasDerivAt_id u).add_const _
      have hcomp := hgd.comp u hadd
      rw [mul_one] at hcomp
      exact hcomp.const_mul _
  -- Integrate by parts in τ along [0, T] and let T → ∞
  have hI0 := integrableOn_rayIntegrand hs_abs hg_cont hg_bound
    (boutrouxOpenDomain_subset_boutrouxDomain R ht)
  have hI1 : IntegrableOn (F' t) (Ioi 0) volume := hparam.1
  have h_ibp : ∀ T : ℝ, 0 ≤ T →
      F t T - F t 0 =
        rayRate s * (∫ τ in (0 : ℝ)..T, F t τ) + rayDir s * (∫ τ in (0 : ℝ)..T, F' t τ) := by
    intro T hT
    have hderiv_τ : ∀ τ ∈ uIcc (0 : ℝ) T,
        HasDerivAt (F t) (rayRate s * F t τ + rayDir s * F' t τ) τ := by
      intro τ hτ
      rw [uIcc_of_le hT] at hτ
      have hmem := hball t (mem_ball_self hδ_pos) τ hτ.1 s hs_abs (mem_closedBall_self hδ_pos.le)
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (rayRate s * (x : ℂ)))
          (Complex.exp (rayRate s * (τ : ℂ)) * rayRate s) τ := by
        have hlin : HasDerivAt (fun x : ℝ ↦ rayRate s * (x : ℂ)) (rayRate s) τ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (rayRate s)
        exact hlin.cexp
      have hg_τ : HasDerivAt (fun x : ℝ ↦ g (t + rayDir s * (x : ℂ)))
          (deriv g (t + rayDir s * (τ : ℂ)) * rayDir s) τ := by
        have hgd : HasDerivAt g (deriv g (t + rayDir s * (τ : ℂ))) (t + rayDir s * (τ : ℂ)) :=
          (hg_diff.differentiableAt ((isOpen_boutrouxOpenDomain R).mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun x : ℝ ↦ t + rayDir s * (x : ℂ)) (rayDir s) τ := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (rayDir s)).const_add t
        exact hgd.comp τ hlin
      refine (hexp.mul hg_τ).congr_deriv ?_
      dsimp only [F, F']; ring
    have h1 : IntervalIntegrable (F t) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hI0.mono_set Ioc_subset_Ioi_self)
    have h2 : IntervalIntegrable (F' t) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hI1.mono_set Ioc_subset_Ioi_self)
    have hint_comb : IntervalIntegrable (fun τ : ℝ ↦ rayRate s * F t τ + rayDir s * F' t τ)
        volume 0 T := (h1.const_mul _).add (h2.const_mul _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_τ hint_comb
    rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have htend_lhs : Tendsto (fun T : ℝ ↦ F t T - F t 0) atTop (𝓝 (-g t)) := by
    have hF0 : F t 0 = g t := by simp [F]
    have hFT : Tendsto (fun T : ℝ ↦ F t T) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B).congr (fun _ ↦ rfl) |>.trans
          (by rw [zero_mul]))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      dsimp only [F]
      rw [norm_mul, norm_exp_rayRate]
      exact mul_le_mul_of_nonneg_left
        (hg_bound _ (add_ray_mem_boutrouxDomain (boutrouxOpenDomain_subset_boutrouxDomain R ht)
          hT s hs_abs)) (Real.exp_pos _).le
    simpa [hF0] using hFT.sub tendsto_const_nhds
  have htend_rhs : Tendsto
      (fun T : ℝ ↦ rayRate s * (∫ τ in (0 : ℝ)..T, F t τ) +
        rayDir s * (∫ τ in (0 : ℝ)..T, F' t τ)) atTop
      (𝓝 (rayRate s * (∫ τ in Ioi (0 : ℝ), F t τ) +
        rayDir s * (∫ τ in Ioi (0 : ℝ), F' t τ))) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hI0 tendsto_id).const_mul _).add
      ((intervalIntegral_tendsto_integral_Ioi 0 hI1 tendsto_id).const_mul _)
  have heq_lim : -g t = rayRate s * (∫ τ in Ioi (0 : ℝ), F t τ) +
      rayDir s * (∫ τ in Ioi (0 : ℝ), F' t τ) := by
    refine tendsto_nhds_unique (htend_lhs.congr' ?_) htend_rhs
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact h_ibp T hT
  have hderiv_val : rayDir s * (∫ τ in Ioi (0 : ℝ), F' t τ) =
      -g t - (s : ℂ) * I * rayIntegral s g t := by
    rw [rayIntegral]
    rw [rayRate_eq hs] at heq_lim
    linear_combination -heq_lim
  refine (hparam.2.const_mul (rayDir s)).congr_deriv hderiv_val

/-- Holomorphicity and exact second-order ODE $(\mathcal{T} g)'' + \mathcal{T} g = g$ on
`boutrouxOpenDomain R`. -/
public theorem shiftedRayOp_holomorphic_ode {R B : ℝ} {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (boutrouxDomain R))
    (hg_bound : ∀ w ∈ boutrouxDomain R, ‖g w‖ ≤ B)
    (hg_diff : DifferentiableOn ℂ g (boutrouxOpenDomain R)) :
    DifferentiableOn ℂ (shiftedRayOp g) (boutrouxOpenDomain R) ∧
      ∀ t ∈ boutrouxOpenDomain R,
        deriv (deriv (shiftedRayOp g)) t + shiftedRayOp g t = g t := by
  have h1 : ∀ t ∈ boutrouxOpenDomain R,
      HasDerivAt (rayIntegral 1 g) (-g t - I * rayIntegral 1 g t) t := fun t ht ↦ by
    simpa using hasDerivAt_rayIntegral (s := 1) (by norm_num) hg_cont hg_bound hg_diff ht
  have h2 : ∀ t ∈ boutrouxOpenDomain R,
      HasDerivAt (rayIntegral (-1) g) (-g t + I * rayIntegral (-1) g t) t := fun t ht ↦ by
    have := hasDerivAt_rayIntegral (s := -1) (by norm_num) hg_cont hg_bound hg_diff ht
    refine this.congr_deriv ?_; push_cast; ring
  have hT1 : ∀ t ∈ boutrouxOpenDomain R,
      HasDerivAt (shiftedRayOp g)
        (-(1 / 2 : ℂ) * (rayIntegral 1 g t + rayIntegral (-1) g t)) t := by
    intro t ht
    refine (((h1 t ht).sub (h2 t ht)).const_mul (1 / (2 * I))).congr_deriv ?_
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring
  refine ⟨fun t ht ↦ (hT1 t ht).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
  have hev : deriv (shiftedRayOp g) =ᶠ[𝓝 t]
      fun u ↦ -(1 / 2 : ℂ) * (rayIntegral 1 g u + rayIntegral (-1) g u) := by
    filter_upwards [(isOpen_boutrouxOpenDomain R).mem_nhds ht] with u hu
    exact (hT1 u hu).deriv
  have hT2 : HasDerivAt (deriv (shiftedRayOp g)) (g t - shiftedRayOp g t) t := by
    refine ((((h1 t ht).add (h2 t ht)).const_mul (-(1 / 2 : ℂ))).congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [shiftedRayOp]
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    field_simp [hI]
    ring_nf; rw [hI2]; ring
  rw [hT2.deriv]; ring

end ShiftedRay

/-! ### 2. Banach Fixed-Point Solution of the Complex Boutroux Equation -/

section BanachFixedPoint

/-- For every order $M \ge 1$, there exists a threshold $R \ge 2$ and a holomorphic,
conjugation-symmetric solution $w$ of $w''(s) + w(s) = G_M(s, w(s))$ on `boutrouxOpenDomain R`
satisfying $\|w(s)\| \le B \|s\|^{-(2M + 3/2)}$ uniformly on `boutrouxDomain R`. -/
public theorem exists_complexBoutroux_sol {M : ℕ} (hM : 1 ≤ M) :
    ∃ (R B : ℝ) (w : ℂ → ℂ), 2 ≤ R ∧ 0 < B ∧
      DifferentiableOn ℂ w (boutrouxOpenDomain R) ∧
      ContinuousOn w (boutrouxDomain R) ∧
      (∀ s ∈ boutrouxDomain R, ‖w s‖ ≤ B * ‖s‖ ^ (-(2 * (M : ℝ) + 3 / 2))) ∧
      (∀ s ∈ boutrouxDomain R, w (starRingEnd ℂ s) = starRingEnd ℂ (w s)) ∧
      (∀ s ∈ boutrouxOpenDomain R, deriv (deriv w) s + w s = complexBoutrouxRHS M s (w s)) := by
  obtain ⟨S₀, C_q, C_β, C_f, hS₀_1, hCq_pos, hCβ_pos, hCf_pos, hcoeff⟩ :=
    exists_complexBoutrouxCoeff_bounds hM
  let p : ℝ := 2 * (M : ℝ) + 3 / 2
  have hp_ge : (7 / 2 : ℝ) ≤ p := by
    dsimp [p]
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hp_pos : 0 < p := by linarith
  let B : ℝ := 8 * (4 ^ p) * C_f
  have hB_pos : 0 < B := by dsimp [B]; positivity
  -- Choose R large enough for self-mapping and 1/2-contraction in sup-norm
  let R : ℝ := max (max S₀ 4)
    (max (2 * (4 * C_q * B / C_f + 4 * C_β * B ^ 2 / C_f + 1))
      (2 * (16 * C_q + 32 * C_β * B + 1)))
  have hR_S₀ : S₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_4 : 4 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_2 : 2 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_half_ge2 : 2 ≤ R / 2 := by linarith
  have hR_half_pos : 0 < R / 2 := by linarith
  have hdom_sub : boutrouxDomain R ⊆ boutrouxDomain S₀ := boutrouxDomain_mono hR_S₀
  have hdom_slit : boutrouxDomain R ⊆ Complex.slitPlane := boutrouxDomain_subset_slitPlane hR_pos
  have hnorm_ge : ∀ s ∈ boutrouxDomain R, R / 2 ≤ ‖s‖ := fun _ hs ↦
    half_le_norm_of_mem_boutrouxDomain hs
  have hnorm_ge1 : ∀ s ∈ boutrouxDomain R, 1 ≤ ‖s‖ := fun s hs ↦
    le_trans (by linarith : (1 : ℝ) ≤ R / 2) (hnorm_ge s hs)
  have hnorm_pos : ∀ s ∈ boutrouxDomain R, 0 < ‖s‖ := fun s hs ↦
    lt_of_lt_of_le zero_lt_one (hnorm_ge1 s hs)
  have hrpow_le_inv : ∀ s ∈ boutrouxDomain R, ∀ q : ℝ, 1 ≤ q → ‖s‖ ^ (-q) ≤ 2 / R := by
    intro s hs q hq
    have hs1 := hnorm_ge1 s hs
    have hsp := hnorm_pos s hs
    calc ‖s‖ ^ (-q) ≤ ‖s‖ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      _ = 1 / ‖s‖ := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / (R / 2) := one_div_le_one_div_of_le hR_half_pos (hnorm_ge s hs)
      _ = 2 / R := by ring
  have hR_self1 : C_q * B * (2 / R) ≤ C_f / 2 := by
    have h1 : 2 * (4 * C_q * B / C_f + 4 * C_β * B ^ 2 / C_f + 1) ≤ R :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 8 * C_q * B / C_f ≤ R := by
      have : 0 ≤ 4 * C_β * B ^ 2 / C_f := by positivity
      linarith [show 2 * (4 * C_q * B / C_f) = 8 * C_q * B / C_f by ring]
    have h3 : 8 * C_q * B ≤ R * C_f := (div_le_iff₀ hCf_pos).mp h2
    rw [mul_div_assoc', div_le_iff₀ hR_pos]
    nlinarith
  have hR_self2 : C_β * B ^ 2 * (2 / R) ≤ C_f / 2 := by
    have h1 : 2 * (4 * C_q * B / C_f + 4 * C_β * B ^ 2 / C_f + 1) ≤ R :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 8 * C_β * B ^ 2 / C_f ≤ R := by
      have : 0 ≤ 4 * C_q * B / C_f := by positivity
      linarith [show 2 * (4 * C_β * B ^ 2 / C_f) = 8 * C_β * B ^ 2 / C_f by ring]
    have h3 : 8 * C_β * B ^ 2 ≤ R * C_f := (div_le_iff₀ hCf_pos).mp h2
    rw [mul_div_assoc', div_le_iff₀ hR_pos]
    nlinarith
  have hR_lip : 4 * (C_q * (2 / R) + 2 * B * C_β * (2 / R)) ≤ 1 / 2 := by
    have h1 : 2 * (16 * C_q + 32 * C_β * B + 1) ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 32 * C_q + 64 * C_β * B ≤ R := by linarith
    have h3 : 4 * (C_q * (2 / R) + 2 * B * C_β * (2 / R)) =
        (8 * C_q + 16 * C_β * B) / R := by ring
    rw [h3, div_le_iff₀ hR_pos]
    linarith
  -- Define the operator on functions and on the closed ball K ⊂ (boutrouxDomain R →ᵇ ℂ)
  let Φfn : (ℂ → ℂ) → (ℂ → ℂ) := fun u ↦
    shiftedRayOp (fun s ↦ complexBoutrouxRHS M s (u s))
  let K : Set (boutrouxDomain R →ᵇ ℂ) :=
    {u | ∀ s : boutrouxDomain R, ‖u s‖ ≤ B * ‖(s : ℂ)‖ ^ (-p)}
  have heval_cont : ∀ s : boutrouxDomain R, Continuous (fun u : boutrouxDomain R →ᵇ ℂ ↦ u s) :=
    fun s ↦ (LipschitzWith.of_dist_le_mul (K := 1) fun u₁ u₂ ↦ by
      simpa using BoundedContinuousFunction.dist_coe_le_dist (f := u₁) (g := u₂) s).continuous
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ s : boutrouxDomain R, {u : boutrouxDomain R →ᵇ ℂ |
        ‖u s‖ ≤ B * ‖(s : ℂ)‖ ^ (-p)} := by ext u; simp [K]
    rw [heq]
    refine isClosed_iInter fun s ↦ isClosed_le ?_ continuous_const
    exact continuous_norm.comp (heval_cont s)
  -- Helper: extend u : boutrouxDomain R →ᵇ ℂ to ℂ → ℂ by zero outside boutrouxDomain R
  let extU : (boutrouxDomain R →ᵇ ℂ) → ℂ → ℂ := fun u ↦
    Function.extend (Subtype.val : boutrouxDomain R → ℂ) (fun s ↦ u s) (fun _ ↦ 0)
  have hext_apply : ∀ (u : boutrouxDomain R →ᵇ ℂ) {s : ℂ} (hs : s ∈ boutrouxDomain R),
      extU u s = u ⟨s, hs⟩ := fun u {s} hs ↦
    Subtype.val_injective.extend_apply (fun x ↦ u x) (fun _ ↦ 0) ⟨s, hs⟩
  have hext_cont : ∀ u : boutrouxDomain R →ᵇ ℂ, ContinuousOn (extU u) (boutrouxDomain R) := by
    intro u
    rw [continuousOn_iff_continuous_domRestrict]
    have : (boutrouxDomain R).domRestrict (extU u) = u := by
      ext ⟨s, hs⟩
      exact hext_apply u hs
    rw [this]; exact u.continuous
  have hRHS_cont : ∀ u : ℂ → ℂ, ContinuousOn u (boutrouxDomain R) →
      ContinuousOn (fun s ↦ complexBoutrouxRHS M s (u s)) (boutrouxDomain R) := by
    intro u hu
    have hc := differentiableOn_complexBoutrouxCoeffs M
    have hq := (hc.1.mono hdom_slit).continuousOn
    have hβ := (hc.2.1.mono hdom_slit).continuousOn
    have hf := (hc.2.2.mono hdom_slit).continuousOn
    simp_rw [complexBoutrouxRHS_def]
    exact ((hq.mul hu).add (hβ.mul (hu.pow 2))).add hf
  have hRHS_weighted : ∀ u : ℂ → ℂ,
      (∀ s ∈ boutrouxDomain R, ‖u s‖ ≤ B * ‖s‖ ^ (-p)) →
      ∀ s ∈ boutrouxDomain R, ‖complexBoutrouxRHS M s (u s)‖ ≤ 2 * C_f * ‖s‖ ^ (-p) := by
    intro u hu s hs
    obtain ⟨hq, hβ, hf⟩ := hcoeff s (hdom_sub hs)
    have hu_s := hu s hs
    have hsp := hnorm_pos s hs
    have hr1 := hrpow_le_inv s hs 2 (by norm_num)
    have hr2 := hrpow_le_inv s hs (p + 1 / 2) (by linarith)
    have hpow_comb : ‖s‖ ^ (-(1 / 2 : ℝ)) * (‖s‖ ^ (-p)) ^ 2 =
        ‖s‖ ^ (-(p + 1 / 2)) * ‖s‖ ^ (-p) := by
      rw [sq, ← mul_assoc, ← Real.rpow_add hsp]; congr 2; ring
    have hterm1 : ‖complexBoutrouxLinCoeff M s * u s‖ ≤ (C_f / 2) * ‖s‖ ^ (-p) := by
      rw [norm_mul]
      calc ‖complexBoutrouxLinCoeff M s‖ * ‖u s‖
        _ ≤ (C_q * ‖s‖ ^ (-2 : ℝ)) * (B * ‖s‖ ^ (-p)) :=
          mul_le_mul hq hu_s (norm_nonneg _) (by positivity)
        _ = (C_q * B * ‖s‖ ^ (-2 : ℝ)) * ‖s‖ ^ (-p) := by ring
        _ ≤ (C_q * B * (2 / R)) * ‖s‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 (by positivity))
            (Real.rpow_nonneg hsp.le _)
        _ ≤ (C_f / 2) * ‖s‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right hR_self1 (Real.rpow_nonneg hsp.le _)
    have hterm2 : ‖complexBoutrouxQuadCoeff s * u s ^ 2‖ ≤ (C_f / 2) * ‖s‖ ^ (-p) := by
      rw [norm_mul, norm_pow]
      have hu2 : ‖u s‖ ^ 2 ≤ B ^ 2 * (‖s‖ ^ (-p)) ^ 2 := by
        calc ‖u s‖ ^ 2 ≤ (B * ‖s‖ ^ (-p)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_s 2
          _ = B ^ 2 * (‖s‖ ^ (-p)) ^ 2 := mul_pow _ _ 2
      calc ‖complexBoutrouxQuadCoeff s‖ * ‖u s‖ ^ 2
        _ ≤ (C_β * ‖s‖ ^ (-(1 / 2 : ℝ))) * (B ^ 2 * (‖s‖ ^ (-p)) ^ 2) :=
          mul_le_mul hβ hu2 (sq_nonneg _) (by positivity)
        _ = (C_β * B ^ 2) * (‖s‖ ^ (-(1 / 2 : ℝ)) * (‖s‖ ^ (-p)) ^ 2) := by ring
        _ = (C_β * B ^ 2 * ‖s‖ ^ (-(p + 1 / 2))) * ‖s‖ ^ (-p) := by rw [hpow_comb]; ring
        _ ≤ (C_β * B ^ 2 * (2 / R)) * ‖s‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (by positivity))
            (Real.rpow_nonneg hsp.le _)
        _ ≤ (C_f / 2) * ‖s‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right hR_self2 (Real.rpow_nonneg hsp.le _)
    rw [complexBoutrouxRHS_def]
    calc ‖complexBoutrouxLinCoeff M s * u s + complexBoutrouxQuadCoeff s * u s ^ 2 +
          complexBoutrouxForcing M s‖
      _ ≤ ‖complexBoutrouxLinCoeff M s * u s‖ + ‖complexBoutrouxQuadCoeff s * u s ^ 2‖ +
            ‖complexBoutrouxForcing M s‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C_f / 2) * ‖s‖ ^ (-p) + (C_f / 2) * ‖s‖ ^ (-p) + C_f * ‖s‖ ^ (-p) := by
        gcongr
      _ = 2 * C_f * ‖s‖ ^ (-p) := by ring
  have hRHS_unif : ∀ u : ℂ → ℂ,
      (∀ s ∈ boutrouxDomain R, ‖u s‖ ≤ B * ‖s‖ ^ (-p)) →
      ∀ s ∈ boutrouxDomain R, ‖complexBoutrouxRHS M s (u s)‖ ≤ 2 * C_f := by
    intro u hu s hs
    have h1 := hRHS_weighted u hu s hs
    have hpow : ‖s‖ ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hnorm_ge1 s hs) (by linarith)
    exact h1.trans (mul_le_of_le_one_right (by positivity) hpow)
  -- Build the contracting self-map on the complete subtype K
  have hΦ_maps : ∀ u ∈ K, ContinuousOn (Φfn (extU u)) (boutrouxDomain R) ∧
      ∀ s ∈ boutrouxDomain R, ‖Φfn (extU u) s‖ ≤ B * ‖s‖ ^ (-p) := by
    intro u hu
    have hu' : ∀ s ∈ boutrouxDomain R, ‖extU u s‖ ≤ B * ‖s‖ ^ (-p) := fun s hs ↦ by
      rw [hext_apply u hs]; exact hu ⟨s, hs⟩
    have hc := hRHS_cont (extU u) (hext_cont u)
    have hb := hRHS_unif (extU u) hu'
    refine ⟨continuousOn_shiftedRayOp hc hb, fun s hs ↦ ?_⟩
    have hw := norm_shiftedRayOp_weighted_le hR_pos (by positivity) hp_pos.le hc
      (hRHS_weighted (extU u) hu') hs
    calc ‖Φfn (extU u) s‖ ≤ 4 * (4 ^ p) * (2 * C_f) * ‖s‖ ^ (-p) := hw
      _ = B * ‖s‖ ^ (-p) := by dsimp [B]; ring
  let ΦK : K → K := fun ⟨u, hu⟩ ↦
    ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun s : boutrouxDomain R ↦ Φfn (extU u) s,
        continuousOn_iff_continuous_domRestrict.mp (hΦ_maps u hu).1⟩
      (2 * B) (fun s₁ s₂ ↦ by
        have hle : ∀ s : boutrouxDomain R, ‖Φfn (extU u) s‖ ≤ B := fun s ↦
          ((hΦ_maps u hu).2 s s.property).trans (mul_le_of_le_one_right hB_pos.le
            (Real.rpow_le_one_of_one_le_of_nonpos (hnorm_ge1 s s.property) (by linarith)))
        rw [dist_eq_norm]
        change ‖Φfn (extU u) s₁ - Φfn (extU u) s₂‖ ≤ 2 * B
        exact (norm_sub_le _ _).trans (by linarith [hle s₁, hle s₂])),
      fun s ↦ (hΦ_maps u hu).2 s s.property⟩
  have hΦK_contract : ContractingWith (1 / 2 : NNReal) ΦK := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
    change dist (ΦK ⟨u₁, hu₁⟩).val (ΦK ⟨u₂, hu₂⟩).val ≤ (1 / 2 : ℝ) * dist u₁ u₂
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro ⟨s, hs⟩
    have hu₁' : ∀ w ∈ boutrouxDomain R, ‖extU u₁ w‖ ≤ B * ‖w‖ ^ (-p) := fun w hw ↦ by
      rw [hext_apply u₁ hw]; exact hu₁ ⟨w, hw⟩
    have hu₂' : ∀ w ∈ boutrouxDomain R, ‖extU u₂ w‖ ≤ B * ‖w‖ ^ (-p) := fun w hw ↦ by
      rw [hext_apply u₂ hw]; exact hu₂ ⟨w, hw⟩
    have hc₁ := hRHS_cont (extU u₁) (hext_cont u₁)
    have hc₂ := hRHS_cont (extU u₂) (hext_cont u₂)
    have hb₁ := hRHS_unif (extU u₁) hu₁'
    have hb₂ := hRHS_unif (extU u₂) hu₂'
    have hdiff_bound : ∀ w ∈ boutrouxDomain R,
        ‖complexBoutrouxRHS M w (extU u₁ w) - complexBoutrouxRHS M w (extU u₂ w)‖ ≤
          (C_q * (2 / R) + 2 * B * C_β * (2 / R)) * dist u₁ u₂ := by
      intro w hw
      obtain ⟨hq, hβ, _⟩ := hcoeff w (hdom_sub hw)
      have hd_eq : complexBoutrouxRHS M w (extU u₁ w) - complexBoutrouxRHS M w (extU u₂ w) =
          (complexBoutrouxLinCoeff M w +
            complexBoutrouxQuadCoeff w * (extU u₁ w + extU u₂ w)) *
            (extU u₁ w - extU u₂ w) := by
        rw [complexBoutrouxRHS_def, complexBoutrouxRHS_def]; ring
      rw [hd_eq, norm_mul]
      have hdist : ‖extU u₁ w - extU u₂ w‖ ≤ dist u₁ u₂ := by
        rw [hext_apply u₁ hw, hext_apply u₂ hw, ← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := u₁) (g := u₂) ⟨w, hw⟩
      have hfac : ‖complexBoutrouxLinCoeff M w +
            complexBoutrouxQuadCoeff w * (extU u₁ w + extU u₂ w)‖ ≤
          C_q * (2 / R) + 2 * B * C_β * (2 / R) := by
        have h1 : ‖complexBoutrouxLinCoeff M w‖ ≤ C_q * (2 / R) :=
          hq.trans (mul_le_mul_of_nonneg_left (hrpow_le_inv w hw 2 (by norm_num)) hCq_pos.le)
        have h2 : ‖complexBoutrouxQuadCoeff w * (extU u₁ w + extU u₂ w)‖ ≤
            2 * B * C_β * (2 / R) := by
          rw [norm_mul]
          have hsum : ‖extU u₁ w + extU u₂ w‖ ≤ 2 * B * ‖w‖ ^ (-p) :=
            (norm_add_le _ _).trans (by linarith [hu₁' w hw, hu₂' w hw])
          have hwp := hnorm_pos w hw
          have hpow : ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖w‖ ^ (-p) = ‖w‖ ^ (-(p + 1 / 2)) := by
            rw [← Real.rpow_add hwp]; congr 1; ring
          calc ‖complexBoutrouxQuadCoeff w‖ * ‖extU u₁ w + extU u₂ w‖
            _ ≤ (C_β * ‖w‖ ^ (-(1 / 2 : ℝ))) * (2 * B * ‖w‖ ^ (-p)) :=
              mul_le_mul hβ hsum (norm_nonneg _) (by positivity)
            _ = 2 * B * C_β * (‖w‖ ^ (-(1 / 2 : ℝ)) * ‖w‖ ^ (-p)) := by ring
            _ = 2 * B * C_β * ‖w‖ ^ (-(p + 1 / 2)) := by rw [hpow]
            _ ≤ 2 * B * C_β * (2 / R) :=
              mul_le_mul_of_nonneg_left (hrpow_le_inv w hw (p + 1 / 2) (by linarith))
                (by positivity)
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      exact mul_le_mul hfac hdist (norm_nonneg _) (by positivity)
    rw [dist_eq_norm]
    change ‖Φfn (extU u₁) s - Φfn (extU u₂) s‖ ≤ (1 / 2 : ℝ) * dist u₁ u₂
    rw [show Φfn (extU u₁) s - Φfn (extU u₂) s =
        shiftedRayOp (fun w ↦ complexBoutrouxRHS M w (extU u₁ w) -
          complexBoutrouxRHS M w (extU u₂ w)) s from shiftedRayOp_sub hc₁ hb₁ hc₂ hb₂ hs]
    have hnorm := norm_shiftedRayOp_le (hc₁.sub hc₂) hdiff_bound hs
    exact hnorm.trans (by nlinarith [dist_nonneg (x := u₁) (y := u₂)])
  -- Apply Banach fixed-point theorem starting from 0 ∈ K
  have h0_mem : (0 : boutrouxDomain R →ᵇ ℂ) ∈ K := fun s ↦ by
    simp only [FunLike.coe_zero, Pi.zero_apply, norm_zero]
    positivity
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : Nonempty K := ⟨⟨0, h0_mem⟩⟩
  let wK : K := hΦK_contract.fixedPoint ΦK
  have hwK_fixed : ΦK wK = wK := hΦK_contract.fixedPoint_isFixedPt
  have htend_iter : Tendsto (fun n ↦ (ΦK^[n] ⟨0, h0_mem⟩).val) atTop (𝓝 wK.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp
      (hΦK_contract.tendsto_iterate_fixedPoint ⟨0, h0_mem⟩)
  -- Show by induction that every iterate is holomorphic on boutrouxOpenDomain R and conj-symmetric
  have hiter_props : ∀ n : ℕ,
      DifferentiableOn ℂ (extU (ΦK^[n] ⟨0, h0_mem⟩).val) (boutrouxOpenDomain R) ∧
      (∀ s ∈ boutrouxDomain R,
        extU (ΦK^[n] ⟨0, h0_mem⟩).val (starRingEnd ℂ s) =
          starRingEnd ℂ (extU (ΦK^[n] ⟨0, h0_mem⟩).val s)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun s hs ↦ ?_⟩
      · refine (differentiableOn_const (0 : ℂ)).congr fun s hs ↦ ?_
        rw [Function.iterate_zero_apply,
          hext_apply _ (boutrouxOpenDomain_subset_boutrouxDomain R hs)]
        rfl
      · rw [Function.iterate_zero_apply, hext_apply _ (conj_mem_boutrouxDomain hs),
          hext_apply _ hs]
        simp
    | succ n ih =>
      set u := ΦK^[n] ⟨0, h0_mem⟩
      have hsucc : ΦK^[n + 1] ⟨0, h0_mem⟩ = ΦK u := Function.iterate_succ_apply' ΦK n _
      rw [hsucc]
      have hu' : ∀ s ∈ boutrouxDomain R, ‖extU u.val s‖ ≤ B * ‖s‖ ^ (-p) := fun s hs ↦ by
        rw [hext_apply u.val hs]; exact u.property ⟨s, hs⟩
      have hc := hRHS_cont (extU u.val) (hext_cont u.val)
      have hb := hRHS_unif (extU u.val) hu'
      have hdiff_rhs : DifferentiableOn ℂ (fun s ↦ complexBoutrouxRHS M s (extU u.val s))
          (boutrouxOpenDomain R) := by
        have hopen_slit : boutrouxOpenDomain R ⊆ Complex.slitPlane :=
          (boutrouxOpenDomain_subset_boutrouxDomain R).trans hdom_slit
        have hco := differentiableOn_complexBoutrouxCoeffs M
        simp_rw [complexBoutrouxRHS_def]
        exact (((hco.1.mono hopen_slit).mul ih.1).add
          ((hco.2.1.mono hopen_slit).mul (ih.1.pow 2))).add (hco.2.2.mono hopen_slit)
      have hconj_rhs : ∀ s ∈ boutrouxDomain R,
          complexBoutrouxRHS M (starRingEnd ℂ s) (extU u.val (starRingEnd ℂ s)) =
            starRingEnd ℂ (complexBoutrouxRHS M s (extU u.val s)) := fun s hs ↦ by
        rw [ih.2 s hs, complexBoutrouxRHS_conj M (hdom_slit hs)]
      refine ⟨?_, ?_⟩
      · refine (shiftedRayOp_holomorphic_ode hc hb hdiff_rhs).1.congr fun s hs ↦ ?_
        rw [hext_apply _ (boutrouxOpenDomain_subset_boutrouxDomain R hs)]
        rfl
      · intro s hs
        have hsc := conj_mem_boutrouxDomain hs
        rw [hext_apply _ hsc, hext_apply _ hs]
        exact shiftedRayOp_conj hc hb hconj_rhs hs
  -- Pass holomorphicity and conjugation symmetry to the uniform limit w := extU wK.1
  let w : ℂ → ℂ := extU wK.val
  have hw_unif : TendstoUniformlyOn (fun n ↦ extU (ΦK^[n] ⟨0, h0_mem⟩).val) w atTop
      (boutrouxOpenDomain R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev := Metric.tendsto_atTop.mp htend_iter ε hε
    obtain ⟨N, hN⟩ := hev
    refine eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
    have hs_dom := boutrouxOpenDomain_subset_boutrouxDomain R hs
    have hd := BoundedContinuousFunction.dist_coe_le_dist
      (f := wK.val) (g := (ΦK^[n] ⟨0, h0_mem⟩).val) ⟨s, hs_dom⟩
    have hlt : dist wK.val (ΦK^[n] ⟨0, h0_mem⟩).val < ε := by
      rw [dist_comm]; exact hN n hn
    change dist (extU wK.val s) (extU (ΦK^[n] ⟨0, h0_mem⟩).val s) < ε
    rw [hext_apply wK.val hs_dom, hext_apply _ hs_dom]
    exact lt_of_le_of_lt hd hlt
  have hw_diff : DifferentiableOn ℂ w (boutrouxOpenDomain R) :=
    hw_unif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ (hiter_props n).1) (isOpen_boutrouxOpenDomain R)
  have hw_cont : ContinuousOn w (boutrouxDomain R) := hext_cont wK.val
  have hw_bound : ∀ s ∈ boutrouxDomain R, ‖w s‖ ≤ B * ‖s‖ ^ (-p) := fun s hs ↦ by
    change ‖extU wK.val s‖ ≤ B * ‖s‖ ^ (-p)
    rw [hext_apply wK.val hs]; exact wK.property ⟨s, hs⟩
  have hw_conj : ∀ s ∈ boutrouxDomain R, w (starRingEnd ℂ s) = starRingEnd ℂ (w s) := by
    intro s hs
    have hsc := conj_mem_boutrouxDomain hs
    have ht1 : Tendsto (fun n ↦ extU (ΦK^[n] ⟨0, h0_mem⟩).val (starRingEnd ℂ s)) atTop
        (𝓝 (w (starRingEnd ℂ s))) := by
      have hlim := (heval_cont ⟨starRingEnd ℂ s, hsc⟩).continuousAt.tendsto.comp htend_iter
      refine (hlim.congr fun n ↦ (hext_apply _ hsc).symm).trans ?_
      rw [show w (starRingEnd ℂ s) = wK.val ⟨starRingEnd ℂ s, hsc⟩ from hext_apply wK.val hsc]
    have ht2 : Tendsto (fun n ↦ starRingEnd ℂ (extU (ΦK^[n] ⟨0, h0_mem⟩).val s)) atTop
        (𝓝 (starRingEnd ℂ (w s))) := by
      have h0 : Tendsto (fun n ↦ extU (ΦK^[n] ⟨0, h0_mem⟩).val s) atTop (𝓝 (w s)) := by
        have hlim := (heval_cont ⟨s, hs⟩).continuousAt.tendsto.comp htend_iter
        refine (hlim.congr fun n ↦ (hext_apply _ hs).symm).trans ?_
        rw [show w s = wK.val ⟨s, hs⟩ from hext_apply wK.val hs]
      exact Complex.continuous_conj.continuousAt.tendsto.comp h0
    exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ ((hiter_props n).2 s hs).symm)
  have hw_eq_op : ∀ s ∈ boutrouxDomain R, w s = Φfn w s := by
    intro s hs
    have hpt := congrArg (fun u : K ↦ u.val ⟨s, hs⟩) hwK_fixed
    change extU wK.val s = Φfn (extU wK.val) s
    rw [hext_apply wK.val hs]
    exact hpt.symm
  have hw_ode : ∀ s ∈ boutrouxOpenDomain R,
      deriv (deriv w) s + w s = complexBoutrouxRHS M s (w s) := by
    have hc := hRHS_cont w hw_cont
    have hb := hRHS_unif w hw_bound
    have hdiff_rhs : DifferentiableOn ℂ (fun s ↦ complexBoutrouxRHS M s (w s))
        (boutrouxOpenDomain R) := by
      have hopen_slit : boutrouxOpenDomain R ⊆ Complex.slitPlane :=
        (boutrouxOpenDomain_subset_boutrouxDomain R).trans hdom_slit
      have hco := differentiableOn_complexBoutrouxCoeffs M
      simp_rw [complexBoutrouxRHS_def]
      exact (((hco.1.mono hopen_slit).mul hw_diff).add
        ((hco.2.1.mono hopen_slit).mul (hw_diff.pow 2))).add (hco.2.2.mono hopen_slit)
    have hT := shiftedRayOp_holomorphic_ode hc hb hdiff_rhs
    intro s hs
    have hev : w =ᶠ[𝓝 s] Φfn w := by
      filter_upwards [(isOpen_boutrouxOpenDomain R).mem_nhds hs] with u hu
      exact hw_eq_op u (boutrouxOpenDomain_subset_boutrouxDomain R hu)
    have hd1 : deriv w =ᶠ[𝓝 s] deriv (Φfn w) := hev.deriv
    have hd2 : deriv (deriv w) s = deriv (deriv (Φfn w)) s := hd1.deriv_eq
    rw [hd2]
    nth_rw 1 [hw_eq_op s (boutrouxOpenDomain_subset_boutrouxDomain R hs)]
    exact hT.2 s hs
  exact ⟨R, B, w, hR_2, hB_pos, hw_diff, hw_cont, hw_bound, hw_conj, hw_ode⟩

end BanachFixedPoint

/-! ### 3. Holomorphic Tritronquée Sector and All-Orders Uniqueness -/

section GlobalTritronquee

/-- Open sector in the $z$-plane mapped into `boutrouxOpenDomain R` by `complexBoutrouxVar`. -/
public def tritronqueeSector (R : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < 4 * Real.pi / 5 ∧
    complexBoutrouxVar z ∈ boutrouxOpenDomain R}

/-- The tritronquée sector `tritronqueeSector R` is open in `ℂ`. -/
public lemma isOpen_tritronqueeSector (R : ℝ) : IsOpen (tritronqueeSector R) := by
  have h1 : IsOpen {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < 4 * Real.pi / 5} := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzs, harg⟩
    have hcont : ContinuousAt (fun w : ℂ ↦ |w.arg|) z :=
      continuous_abs.continuousAt.comp (Complex.continuousAt_arg hzs)
    have h2 : {w : ℂ | |w.arg| < 4 * Real.pi / 5} ∈ 𝓝 z :=
      hcont.preimage_mem_nhds (Iio_mem_nhds harg)
    exact Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hzs) h2
  have h3 : IsOpen
      {z : ℂ | z ∈ Complex.slitPlane ∧ complexBoutrouxVar z ∈ boutrouxOpenDomain R} := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzs, hmem⟩
    have hcont : ContinuousAt complexBoutrouxVar z :=
      (hasDerivAt_complexBoutrouxVar hzs).continuousAt
    exact Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hzs)
      (hcont.preimage_mem_nhds ((isOpen_boutrouxOpenDomain R).mem_nhds hmem))
  have heq : tritronqueeSector R =
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < 4 * Real.pi / 5} ∩
      {z : ℂ | z ∈ Complex.slitPlane ∧ complexBoutrouxVar z ∈ boutrouxOpenDomain R} := by
    ext z; simp [tritronqueeSector]
  rw [heq]; exact h1.inter h3

/-- `tritronqueeSector R` is closed under complex conjugation. -/
public lemma conj_mem_tritronqueeSector {R : ℝ} {z : ℂ} (hz : z ∈ tritronqueeSector R) :
    starRingEnd ℂ z ∈ tritronqueeSector R := by
  rcases hz with ⟨hzs, harg, hmem⟩
  refine ⟨conj_mem_slitPlane hzs, ?_, ?_⟩
  · have harg_conj : (starRingEnd ℂ z).arg = -z.arg := by
      rw [Complex.arg_conj]
      split_ifs with h
      · exact absurd h (Complex.slitPlane_arg_ne_pi hzs)
      · rfl
    rw [harg_conj, abs_neg]; exact harg
  · have hvar_conj : complexBoutrouxVar (starRingEnd ℂ z) =
        starRingEnd ℂ (complexBoutrouxVar z) := by
      rw [complexBoutrouxVar_def, complexBoutrouxVar_def, map_mul, Complex.conj_ofReal,
        cpow_ofReal_conj hzs]
    rw [hvar_conj]
    exact conj_mem_boutrouxOpenDomain hmem

/-- Antitonicity of `tritronqueeSector R` in the radius parameter `R`. -/
public lemma tritronqueeSector_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    tritronqueeSector R₂ ⊆ tritronqueeSector R₁ := fun _ ⟨h1, h2, h3⟩ ↦
  ⟨h1, h2, boutrouxOpenDomain_mono h h3⟩

/-- Exact trigonometric lower bound: $\cos \varphi + |\sin \varphi| / 3 \ge 1 / 20$ whenever
$|\varphi| \le 7\pi / 12$. -/
private lemma cos_add_abs_sin_div_three_ge {φ : ℝ} (hφ : |φ| ≤ 7 * Real.pi / 12) :
    1 / 20 ≤ Real.cos φ + |Real.sin φ| / 3 := by
  wlog hφ0 : 0 ≤ φ generalizing φ
  · push Not at hφ0
    have h := this (φ := -φ) (by simpa using hφ) (by linarith)
    simpa [Real.cos_neg, Real.sin_neg] using h
  have hφ_le : φ ≤ 7 * Real.pi / 12 := by linarith [(abs_le.mp hφ).2]
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nn]
  by_cases hhalf : φ ≤ Real.pi / 2
  · have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf⟩
    have h1 : 1 ≤ Real.cos φ + Real.sin φ := by
      have hsq : (Real.cos φ + Real.sin φ) ^ 2 = 1 + 2 * Real.cos φ * Real.sin φ := by
        nlinarith [Real.sin_sq_add_cos_sq φ]
      nlinarith [mul_nonneg hcos_nn hsin_nn]
    linarith
  · push Not at hhalf
    have hcos_ge : Real.cos (7 * Real.pi / 12) ≤ Real.cos φ :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφ_le
    have hsin_ge : Real.sin (7 * Real.pi / 12) ≤ Real.sin φ := by
      rw [← Real.cos_sub_pi_div_two (7 * Real.pi / 12), ← Real.cos_sub_pi_div_two φ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    have h7 : 7 * Real.pi / 12 = Real.pi / 3 + Real.pi / 4 := by ring
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hcos7 : Real.cos (7 * Real.pi / 12) = (Real.sqrt 2 - Real.sqrt 6) / 4 := by
      rw [h7, Real.cos_add, Real.cos_pi_div_three, Real.cos_pi_div_four,
        Real.sin_pi_div_three, Real.sin_pi_div_four]; linarith
    have hsin7 : Real.sin (7 * Real.pi / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
      rw [h7, Real.sin_add, Real.cos_pi_div_three, Real.cos_pi_div_four,
        Real.sin_pi_div_three, Real.sin_pi_div_four]; linarith
    have hsum7 : Real.cos (7 * Real.pi / 12) + Real.sin (7 * Real.pi / 12) / 3 =
        (2 * Real.sqrt 2 - Real.sqrt 6) / 6 := by rw [hcos7, hsin7]; ring
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2lt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h6lt : Real.sqrt 6 < 3 := by nlinarith [Real.sqrt_nonneg 6]
    have hdiff_pos : 1 / 3 ≤ 2 * Real.sqrt 2 - Real.sqrt 6 := by
      have hprod : (2 * Real.sqrt 2 - Real.sqrt 6) * (2 * Real.sqrt 2 + Real.sqrt 6) = 2 := by
        nlinarith
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 6]
    linarith

/-- Any point $z$ in the sector $\{|\arg z| \le 7\pi / 15\}$ with sufficiently large norm lies in
`tritronqueeSector R`. -/
public lemma mem_tritronqueeSector_of_abs_arg_le {R : ℝ} (hR : 0 < R) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ z : ℂ, r₀ ≤ ‖z‖ → |z.arg| ≤ 7 * Real.pi / 15 →
      z ∈ tritronqueeSector R := by
  let c₀ : ℝ := 4 / 5 * ODE.boutrouxScale
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; have := ODE.boutrouxScale_pos; positivity
  let r₀ : ℝ := max 1 ((25 * R / c₀) ^ (4 / 5 : ℝ) + 1)
  refine ⟨r₀, le_max_left _ _, fun z hz harg ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hzs : z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    have hpi : z.arg = Real.pi := by
      rw [Complex.arg_eq_pi_iff]
      exact ⟨lt_of_le_of_ne hnot.1 (fun hre ↦ hz_ne (Complex.ext hre hnot.2)), hnot.2⟩
    linarith [(abs_le.mp harg).2, Real.pi_pos]
  have harg45 : |z.arg| < 4 * Real.pi / 5 := lt_of_le_of_lt harg (by linarith [Real.pi_pos])
  refine ⟨hzs, harg45, ?_⟩
  set s := complexBoutrouxVar z
  have hs_norm : ‖s‖ = c₀ * ‖z‖ ^ (5 / 4 : ℝ) := by
    dsimp only [s]
    rw [complexBoutrouxVar_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀_pos,
      norm_cpow_ofReal hz_ne]
  have hs_arg : s.arg = (5 / 4 : ℝ) * z.arg := by
    dsimp only [s]
    rw [complexBoutrouxVar_def, Complex.arg_ofReal_mul hc₀_pos _]
    exact arg_cpow_ofReal hz_ne (by linarith [(abs_le.mp harg).1, Real.pi_pos])
      (by linarith [(abs_le.mp harg).2, Real.pi_pos])
  have hs_arg_le : |s.arg| ≤ 7 * Real.pi / 12 := by
    rw [hs_arg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    linarith
  have htrig := cos_add_abs_sin_div_three_ge hs_arg_le
  have hs_re : s.re = ‖s‖ * Real.cos s.arg := (Complex.norm_mul_cos_arg s).symm
  have hs_im : s.im = ‖s‖ * Real.sin s.arg := (Complex.norm_mul_sin_arg s).symm
  have hs_large : 25 * R < ‖s‖ := by
    have h1 : (25 * R / c₀) ^ (4 / 5 : ℝ) < ‖z‖ := by
      have := le_max_right (1 : ℝ) ((25 * R / c₀) ^ (4 / 5 : ℝ) + 1)
      linarith
    have h2 : 25 * R / c₀ < ‖z‖ ^ (5 / 4 : ℝ) := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h1
        (by norm_num : (0 : ℝ) < 5 / 4)
      rw [← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      exact hpow
    rw [hs_norm]
    linarith [(div_lt_iff₀ hc₀_pos).mp h2]
  rw [mem_boutrouxOpenDomain_iff, hs_re, hs_im, abs_mul, abs_of_nonneg (norm_nonneg s)]
  have : ‖s‖ * Real.cos s.arg + ‖s‖ * |Real.sin s.arg| / 3 =
      ‖s‖ * (Real.cos s.arg + |Real.sin s.arg| / 3) := by ring
  rw [this]
  nlinarith [norm_nonneg s]

/-- Pullback of an order-$M$ complex Boutroux solution to a holomorphic Painlevé I solution on
`tritronqueeSector R_M` with remainder $O(\|z\|^{-(5M + 4)/2})$. -/
private theorem exists_tritronquee_order {M : ℕ} (hM : 1 ≤ M) :
    ∃ (R C : ℝ) (y : ℂ → ℂ), 2 ≤ R ∧ 0 < C ∧
      IsComplexPainleveIOn y (tritronqueeSector R) ∧
      (∀ z ∈ tritronqueeSector R, y (starRingEnd ℂ z) = starRingEnd ℂ (y z)) ∧
      (∀ z ∈ tritronqueeSector R,
        ‖y z - complexFormalSum (-1) M z‖ ≤ C * ‖z‖ ^ (-((5 * (M : ℝ) + 4) / 2))) := by
  obtain ⟨R, B, w, hR_2, hB_pos, hw_diff, _, hw_bound, hw_conj, hw_ode⟩ :=
    exists_complexBoutroux_sol hM
  let y : ℂ → ℂ := fun z ↦
    complexFormalSum (-1) M z + z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar z)
  have hpi : IsComplexPainleveIOn y (tritronqueeSector R) :=
    isComplexPainleveIOn_of_boutrouxEq (M := M) (isOpen_boutrouxOpenDomain R)
      (isOpen_tritronqueeSector R) (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2.1) (fun _ hz ↦ hz.2.2)
      hw_diff hw_ode
  let c₀ : ℝ := 4 / 5 * ODE.boutrouxScale
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; have := ODE.boutrouxScale_pos; positivity
  let p : ℝ := 2 * (M : ℝ) + 3 / 2
  let C : ℝ := B * c₀ ^ (-p)
  refine ⟨R, C, y, hR_2, by dsimp [C]; positivity, hpi, ?_, ?_⟩
  · intro z hz
    have hzs := hz.1
    have hs_mem := boutrouxOpenDomain_subset_boutrouxDomain R hz.2.2
    have hvar_conj : complexBoutrouxVar (starRingEnd ℂ z) =
        starRingEnd ℂ (complexBoutrouxVar z) := by
      rw [complexBoutrouxVar_def, complexBoutrouxVar_def, map_mul, Complex.conj_ofReal,
        cpow_ofReal_conj hzs]
    dsimp only [y]
    rw [complexFormalSum_conj (-1) M hzs, cpow_ofReal_conj hzs, hvar_conj,
      hw_conj _ hs_mem, map_add, map_mul]
  · intro z hz
    have hzs := hz.1
    have hz_ne := Complex.slitPlane_ne_zero hzs
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hs_mem := boutrouxOpenDomain_subset_boutrouxDomain R hz.2.2
    have hs_norm : ‖complexBoutrouxVar z‖ = c₀ * ‖z‖ ^ (5 / 4 : ℝ) := by
      rw [complexBoutrouxVar_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀_pos,
        norm_cpow_ofReal hz_ne]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_mul, norm_cpow_ofReal hz_ne]
    have hw_z := hw_bound _ hs_mem
    rw [hs_norm, Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg hz_pos.le _),
      ← Real.rpow_mul hz_pos.le] at hw_z
    calc ‖z‖ ^ (-(1 / 8 : ℝ)) * ‖w (complexBoutrouxVar z)‖
      _ ≤ ‖z‖ ^ (-(1 / 8 : ℝ)) * (B * (c₀ ^ (-p) * ‖z‖ ^ (5 / 4 * -p))) :=
        mul_le_mul_of_nonneg_left hw_z (Real.rpow_nonneg hz_pos.le _)
      _ = (B * c₀ ^ (-p)) * (‖z‖ ^ (-(1 / 8 : ℝ)) * ‖z‖ ^ (5 / 4 * -p)) := by ring
      _ = C * ‖z‖ ^ (-((5 * (M : ℝ) + 4) / 2)) := by
        rw [← Real.rpow_add hz_pos]
        congr 2; dsimp [p]; ring

/-- **Existence of the holomorphic Boutroux tritronquée solution $y_0$**:
there exists $R_0 \ge 2$ and a holomorphic, conjugation-symmetric solution $y_0$ of
$y'' = 6 y^2 - z$ on `tritronqueeSector R₀` (containing $\{|\arg z| \le 7\pi / 15, |z| \ge r_0\}$)
with uniform all-orders negative-branch asymptotic expansion
$y_0(z) = Y_N^{(-1)}(z) + O_N(|z|^{-(5N + 4)/2})$ for every $N \in \mathbb{N}$. -/
public theorem exists_complexTritronquee :
    ∃ (R₀ : ℝ) (y₀ : ℂ → ℂ), 2 ≤ R₀ ∧
      IsComplexPainleveIOn y₀ (tritronqueeSector R₀) ∧
      (∀ z ∈ tritronqueeSector R₀, y₀ (starRingEnd ℂ z) = starRingEnd ℂ (y₀ z)) ∧
      (∀ N : ℕ, ∃ (R_N C_N : ℝ), R₀ ≤ R_N ∧ 0 < C_N ∧
        ∀ z ∈ tritronqueeSector R_N,
          ‖y₀ z - complexFormalSum (-1) N z‖ ≤ C_N * ‖z‖ ^ (-((5 * (N : ℝ) + 4) / 2))) := by
  obtain ⟨R₁, C₁, y₁, hR₁_2, hC₁_pos, hy₁_pi, hy₁_conj, hy₁_rem⟩ :=
    exists_tritronquee_order (M := 1) le_rfl
  refine ⟨R₁, y₁, hR₁_2, hy₁_pi, hy₁_conj, fun N ↦ ?_⟩
  -- For any M ≥ 1, show y_M agrees with y₁ on tritronqueeSector (max R₁ R_M)
  have hagree : ∀ (M : ℕ) (hM : 1 ≤ M), ∃ (R_M C_M : ℝ), R₁ ≤ R_M ∧ 0 < C_M ∧
      ∀ z ∈ tritronqueeSector R_M,
        ‖y₁ z - complexFormalSum (-1) M z‖ ≤ C_M * ‖z‖ ^ (-((5 * (M : ℝ) + 4) / 2)) := by
    intro M hM
    obtain ⟨R_M, C_M, y_M, hRM_2, hCM_pos, hyM_pi, hyM_conj, hyM_rem⟩ :=
      exists_tritronquee_order hM
    let R' : ℝ := max R₁ R_M
    have hR'_pos : 0 < R' := lt_of_lt_of_le (by norm_num) (le_trans hR₁_2 (le_max_left _ _))
    have hsub1 : tritronqueeSector R' ⊆ tritronqueeSector R₁ := fun z ⟨h1, h2, h3⟩ ↦
      ⟨h1, h2, boutrouxOpenDomain_mono (le_max_left _ _) h3⟩
    have hsubM : tritronqueeSector R' ⊆ tritronqueeSector R_M := fun z ⟨h1, h2, h3⟩ ↦
      ⟨h1, h2, boutrouxOpenDomain_mono (le_max_right _ _) h3⟩
    -- Real-axis threshold x₀ above which ball(x, 1) ⊆ tritronqueeSector R'
    obtain ⟨r₀, hr₀_1, hr₀⟩ := mem_tritronqueeSector_of_abs_arg_le hR'_pos
    let x₀ : ℝ := max (r₀ + 2) 4
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hball_real : ∀ x : ℝ, x₀ < x → closedBall (x : ℂ) 1 ⊆ tritronqueeSector R' := by
      intro x hx w hw
      have hwx : ‖w - (x : ℂ)‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have hx_gt : r₀ + 2 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hx_gt4 : 4 < x := lt_of_le_of_lt (le_max_right _ _) hx
      have hw_re : x - 1 ≤ w.re := by
        have h := (abs_le.mp ((Complex.abs_re_le_norm (w - (x : ℂ))).trans hwx)).1
        simp only [Complex.sub_re, Complex.ofReal_re] at h; linarith
      have hw_im : |w.im| ≤ 1 := by
        have h := (Complex.abs_im_le_norm (w - (x : ℂ))).trans hwx
        simpa using h
      have hw_norm : r₀ ≤ ‖w‖ := by
        have : w.re ≤ ‖w‖ := (le_abs_self w.re).trans (Complex.abs_re_le_norm w)
        linarith
      have hw_arg : |w.arg| ≤ 7 * Real.pi / 15 := by
        have hre_pos : 0 < w.re := by linarith
        have hwn : 0 < ‖w‖ := lt_of_lt_of_le (by linarith) hw_norm
        have hcos_pos : 0 < Real.cos w.arg := by
          have h2 : w.re = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
          nlinarith
        have harg_lt : |w.arg| < Real.pi / 2 := by
          by_contra hge
          push Not at hge
          have habs_le : |w.arg| ≤ Real.pi :=
            abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
          have hle0 : Real.cos |w.arg| ≤ 0 := by
            have := Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨abs_nonneg w.arg, habs_le⟩ hge
            rwa [Real.cos_pi_div_two] at this
          rw [Real.cos_abs] at hle0; linarith
        have htan : |w.im| / w.re ≤ 1 := by rw [div_le_one hre_pos]; linarith
        have hsin_le : |Real.sin w.arg| ≤ Real.cos w.arg := by
          have h1 : |w.im| = ‖w‖ * |Real.sin w.arg| := by
            rw [← Complex.norm_mul_sin_arg w, abs_mul, abs_of_nonneg (norm_nonneg w)]
          have h2 : w.re = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
          nlinarith [htan, h1, h2]
        have hle_pi4 : |w.arg| ≤ Real.pi / 4 := by
          by_contra hgt
          push Not at hgt
          have hsin_gt : Real.sin (Real.pi / 4) < Real.sin |w.arg| :=
            Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [abs_nonneg w.arg, Real.pi_pos], harg_lt.le⟩ hgt
          have hcos_lt : Real.cos |w.arg| < Real.cos (Real.pi / 4) :=
            Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨abs_nonneg w.arg, by linarith [harg_lt, Real.pi_pos]⟩ hgt
          rw [Real.sin_pi_div_four] at hsin_gt
          rw [Real.cos_pi_div_four, Real.cos_abs] at hcos_lt
          have hsin_abs : Real.sin |w.arg| = |Real.sin w.arg| := by
            rcases le_total 0 w.arg with h | h
            · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
                (by linarith [(abs_lt.mp harg_lt).2, Real.pi_pos]))]
            · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos
                (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
                  (by linarith [(abs_lt.mp harg_lt).1, Real.pi_pos]))]
          linarith
        linarith [Real.pi_pos]
      exact hr₀ w hw_norm hw_arg
    have hreal_mem : ∀ x : ℝ, x₀ < x → (x : ℂ) ∈ tritronqueeSector R' := fun x hx ↦
      hball_real x hx (mem_closedBall_self zero_le_one)
    have hreal_im : ∀ (y : ℂ → ℂ),
        (∀ z ∈ tritronqueeSector R', y (starRingEnd ℂ z) = starRingEnd ℂ (y z)) →
        ∀ x : ℝ, x₀ < x → (y (x : ℂ)).im = 0 := by
      intro y hyc x hx
      have h := hyc (x : ℂ) (hreal_mem x hx)
      rw [Complex.conj_ofReal] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him
      linarith
    have hpi1_re := isPainleveIOn_re_of_isComplexPainleveIOn (isOpen_tritronqueeSector R')
      (isComplexPainleveIOn_mono hy₁_pi hsub1) hreal_mem
      (hreal_im y₁ fun z hz ↦ hy₁_conj z (hsub1 hz))
    have hpiM_re := isPainleveIOn_re_of_isComplexPainleveIOn (isOpen_tritronqueeSector R')
      (isComplexPainleveIOn_mono hyM_pi hsubM) hreal_mem
      (hreal_im y_M fun z hz ↦ hyM_conj z (hsubM hz))
    -- Asymptotic O(x^{-2}) and Cauchy derivative bound for y₁ and y_M
    have hbigO : ∀ (K : ℕ) (y : ℂ → ℂ) (C_K : ℝ), 1 ≤ K → 0 < C_K →
        (∀ z ∈ tritronqueeSector R',
          ‖y z - complexFormalSum (-1) K z‖ ≤ C_K * ‖z‖ ^ (-((5 * (K : ℝ) + 4) / 2))) →
        Asymptotics.IsBigO atTop (fun x : ℝ ↦ (y (x : ℂ)).re + Real.sqrt (x / 6))
          (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
      intro K y C_K hK hCK hyrem
      obtain ⟨D_K, hDK_nn, hDK⟩ := exists_norm_complexFormalTail_le (-1) K
      rw [Asymptotics.isBigO_iff]
      refine ⟨C_K + D_K, ?_⟩
      filter_upwards [eventually_gt_atTop (max x₀ 1)] with x hx
      have hx₀' : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
      have hx_pos : 0 < x := by linarith
      have hxs : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hnorm_x : ‖(x : ℂ)‖ = x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      have h0_eq : complexBranchTerm (-1) 0 (x : ℂ) = (-Real.sqrt (x / 6) : ℂ) := by
        rw [complexBranchTerm_zero, ← Complex.ofReal_cpow hx_pos.le]
        have : ((-1 : ℝ) / Real.sqrt 6) * x ^ (1 / 2 : ℝ) = -Real.sqrt (x / 6) := by
          rw [Real.sqrt_div hx_pos.le, Real.sqrt_eq_rpow x]; ring
        exact_mod_cast this
      have hdiff_c : ‖y (x : ℂ) + (Real.sqrt (x / 6) : ℂ)‖ ≤ (C_K + D_K) * x ^ (-2 : ℝ) := by
        have h1 := hyrem (x : ℂ) (hreal_mem x hx₀')
        have h2 := hDK (x : ℂ) hxs (by rw [hnorm_x]; exact hx1.le)
        rw [hnorm_x] at h1 h2
        have hexp : x ^ (-((5 * (K : ℝ) + 4) / 2)) ≤ x ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by
            have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
            linarith)
        have hsplit : y (x : ℂ) + (Real.sqrt (x / 6) : ℂ) =
            (y (x : ℂ) - complexFormalSum (-1) K (x : ℂ)) +
              (complexFormalSum (-1) K (x : ℂ) - complexBranchTerm (-1) 0 (x : ℂ)) := by
          rw [h0_eq]; ring
        rw [hsplit]
        calc ‖(y (x : ℂ) - complexFormalSum (-1) K (x : ℂ)) +
              (complexFormalSum (-1) K (x : ℂ) - complexBranchTerm (-1) 0 (x : ℂ))‖
          _ ≤ C_K * x ^ (-((5 * (K : ℝ) + 4) / 2)) + D_K * x ^ (-2 : ℝ) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
          _ ≤ (C_K + D_K) * x ^ (-2 : ℝ) := by nlinarith [hCK, hexp]
      have hre_le :
          |(y (x : ℂ)).re + Real.sqrt (x / 6)| ≤ ‖y (x : ℂ) + (Real.sqrt (x / 6) : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (y (x : ℂ) + (Real.sqrt (x / 6) : ℂ))
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      exact hre_le.trans hdiff_c
    have hO1 := hbigO 1 y₁ C₁ le_rfl hC₁_pos fun z hz ↦ hy₁_rem z (hsub1 hz)
    have hOM := hbigO M y_M C_M hM hCM_pos fun z hz ↦ hyM_rem z (hsubM hz)
    -- Derivative decay via Cauchy estimate on sphere(x, 1) ⊆ tritronqueeSector R'
    have hdv : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) *
        (deriv (fun t : ℝ ↦ (y₁ (t : ℂ)).re) x - deriv (fun t : ℝ ↦ (y_M (t : ℂ)).re) x))
        atTop (𝓝 0) := by
      obtain ⟨D₁, hD₁_nn, hD₁⟩ := exists_norm_complexFormalTail_le (-1) 1
      obtain ⟨DM, hDM_nn, hDM⟩ := exists_norm_complexFormalTail_le (-1) M
      let C_d : ℝ := C₁ + D₁ + C_M + DM
      have hCd_nn : 0 ≤ C_d := by dsimp [C_d]; positivity
      have hdom : ∀ᶠ x : ℝ in atTop,
          ‖x ^ (-(1 / 8 : ℝ)) *
            (deriv (fun t : ℝ ↦ (y₁ (t : ℂ)).re) x - deriv (fun t : ℝ ↦ (y_M (t : ℂ)).re) x)‖ ≤
            (4 * C_d) * x ^ (-(17 / 8 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (max x₀ 4)] with x hx
        have hx₀' : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hx4 : 4 < x := lt_of_le_of_lt (le_max_right _ _) hx
        have hx_pos : 0 < x := by linarith
        have hdiff_c : DifferentiableOn ℂ (fun w ↦ y₁ w - y_M w) (tritronqueeSector R') :=
          (hy₁_pi.differentiableOn.mono hsub1).sub (hyM_pi.differentiableOn.mono hsubM)
        have hsphere : ∀ w ∈ sphere (x : ℂ) 1, ‖y₁ w - y_M w‖ ≤ 4 * C_d * x ^ (-2 : ℝ) := by
          intro w hw
          have hw_mem := hball_real x hx₀' (sphere_subset_closedBall hw)
          have hwx : ‖w - (x : ℂ)‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
          have hw_norm_ge : x / 2 ≤ ‖w‖ := by
            have h1 : ‖(x : ℂ)‖ - ‖w‖ ≤ ‖(x : ℂ) - w‖ := norm_sub_norm_le _ _
            rw [norm_sub_rev, hwx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos] at h1
            linarith
          have hw_ge1 : 1 ≤ ‖w‖ := by linarith
          have hinv : ‖w‖ ^ (-2 : ℝ) ≤ 4 * x ^ (-2 : ℝ) := by
            calc ‖w‖ ^ (-2 : ℝ) ≤ (x / 2) ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hw_norm_ge (by norm_num)
              _ = 4 * x ^ (-2 : ℝ) := by
                rw [Real.div_rpow hx_pos.le (by norm_num)]; norm_num; ring
          have h1 := hy₁_rem w (hsub1 hw_mem)
          simp only [Nat.cast_one] at h1
          have h2 := hD₁ w hw_mem.1 hw_ge1
          have h3 := hyM_rem w (hsubM hw_mem)
          have h4 := hDM w hw_mem.1 hw_ge1
          have he1 : ‖w‖ ^ (-((5 * (1 : ℝ) + 4) / 2)) ≤ ‖w‖ ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hw_ge1 (by norm_num)
          have heM : ‖w‖ ^ (-((5 * (M : ℝ) + 4) / 2)) ≤ ‖w‖ ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hw_ge1 (by
              have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
              linarith)
          have hsplit : y₁ w - y_M w =
              ((y₁ w - complexFormalSum (-1) 1 w) +
                (complexFormalSum (-1) 1 w - complexBranchTerm (-1) 0 w)) -
              ((y_M w - complexFormalSum (-1) M w) +
                (complexFormalSum (-1) M w - complexBranchTerm (-1) 0 w)) := by ring
          rw [hsplit]
          calc ‖((y₁ w - complexFormalSum (-1) 1 w) +
                (complexFormalSum (-1) 1 w - complexBranchTerm (-1) 0 w)) -
                ((y_M w - complexFormalSum (-1) M w) +
                (complexFormalSum (-1) M w - complexBranchTerm (-1) 0 w))‖
            _ ≤ (C₁ * ‖w‖ ^ (-((5 * (1 : ℝ) + 4) / 2)) + D₁ * ‖w‖ ^ (-2 : ℝ)) +
                (C_M * ‖w‖ ^ (-((5 * (M : ℝ) + 4) / 2)) + DM * ‖w‖ ^ (-2 : ℝ)) :=
              (norm_sub_le _ _).trans (add_le_add
                ((norm_add_le _ _).trans (add_le_add h1 h2))
                ((norm_add_le _ _).trans (add_le_add h3 h4)))
            _ ≤ C_d * ‖w‖ ^ (-2 : ℝ) := by
              dsimp only [C_d]
              have := mul_le_mul_of_nonneg_left he1 hC₁_pos.le
              have := mul_le_mul_of_nonneg_left heM hCM_pos.le
              linarith
            _ ≤ 4 * C_d * x ^ (-2 : ℝ) := by nlinarith
        have hcauchy : ‖deriv (fun w ↦ y₁ w - y_M w) (x : ℂ)‖ ≤ 4 * C_d * x ^ (-2 : ℝ) := by
          have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
            ⟨hdiff_c.mono (ball_subset_closedBall.trans (hball_real x hx₀')), by
              rw [closure_ball _ one_ne_zero]
              exact (hdiff_c.mono (hball_real x hx₀')).continuousOn⟩
            hsphere
          simpa using h
        have hd_re :
            deriv (fun t : ℝ ↦ (y₁ (t : ℂ)).re) x - deriv (fun t : ℝ ↦ (y_M (t : ℂ)).re) x =
              (deriv (fun w ↦ y₁ w - y_M w) (x : ℂ)).re := by
          have hmem_nhds := (isOpen_tritronqueeSector R').mem_nhds (hreal_mem x hx₀')
          have hd1c := ((hy₁_pi.differentiableOn.mono hsub1).differentiableAt hmem_nhds).hasDerivAt
          have hdMc := ((hyM_pi.differentiableOn.mono hsubM).differentiableAt hmem_nhds).hasDerivAt
          have hd1 : HasDerivAt (fun t : ℝ ↦ (y₁ (t : ℂ)).re) (deriv y₁ (x : ℂ)).re x :=
            Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd1c.comp_ofReal
          have hdM : HasDerivAt (fun t : ℝ ↦ (y_M (t : ℂ)).re) (deriv y_M (x : ℂ)).re x :=
            Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdMc.comp_ofReal
          rw [hd1.deriv, hdM.deriv, (hd1c.fun_sub hdMc).deriv]; rfl
        rw [hd_re, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), Real.norm_eq_abs]
        calc x ^ (-(1 / 8 : ℝ)) * |(deriv (fun w ↦ y₁ w - y_M w) (x : ℂ)).re|
          _ ≤ x ^ (-(1 / 8 : ℝ)) * (4 * C_d * x ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hcauchy)
              (Real.rpow_nonneg hx_pos.le _)
          _ = 4 * C_d * (x ^ (-(1 / 8 : ℝ)) * x ^ (-2 : ℝ)) := by ring
          _ = 4 * C_d * x ^ (-(17 / 8 : ℝ)) := by rw [← Real.rpow_add hx_pos]; norm_num
      refine squeeze_zero_norm' hdom ?_
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(17 / 8 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa using h0.const_mul (4 * C_d)
    -- Apply ODE.eventuallyEq_of_painleveINeg_decay on ℝ, then analytic continuation
    have hev_re := ODE.eventuallyEq_of_painleveINeg_decay hpi1_re hpiM_re hO1 hOM hdv
    obtain ⟨X, hX⟩ := eventually_atTop.mp hev_re
    let X₀ : ℝ := max (max X x₀) 1
    have hX₀_gt : x₀ < X₀ + 1 := by
      have : x₀ ≤ X₀ := (le_max_right _ _).trans (le_max_left _ _); linarith
    have hX₀_X : X ≤ X₀ + 1 := by
      have : X ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _); linarith
    have hX₀_pos : 0 < X₀ + 1 := by
      have : (1 : ℝ) ≤ X₀ := le_max_right _ _; linarith
    -- Lift to boutrouxOpenDomain R' via complexBoutrouxInv
    let f₁ : ℂ → ℂ := fun s ↦ y₁ (complexBoutrouxInv s)
    let fM : ℂ → ℂ := fun s ↦ y_M (complexBoutrouxInv s)
    have hinv_maps : MapsTo complexBoutrouxInv (boutrouxOpenDomain R') (tritronqueeSector R') := by
      intro s hs
      have hs_slit : s ∈ Complex.slitPlane :=
        boutrouxDomain_subset_slitPlane hR'_pos (boutrouxOpenDomain_subset_boutrouxDomain R' hs)
      have hz_slit := complexBoutrouxInv_mem_slitPlane hs_slit
      have hz_arg : |(complexBoutrouxInv s).arg| < 4 * Real.pi / 5 := by
        have hc_pos : (0 : ℝ) < 5 / (4 * ODE.boutrouxScale) := by
          have := ODE.boutrouxScale_pos; positivity
        set w := ((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s
        have hws := pos_mul_mem_slitPlane hc_pos hs_slit
        have hw_ne := Complex.slitPlane_ne_zero hws
        have hlt : |w.arg| < Real.pi := abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,
          lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hws)⟩
        rw [complexBoutrouxInv_def, arg_cpow_ofReal hw_ne
          (by linarith [(abs_lt.mp hlt).1, Real.pi_pos])
          (by linarith [(abs_lt.mp hlt).2, Real.pi_pos]),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
        linarith
      refine ⟨hz_slit, hz_arg, ?_⟩
      rw [complexBoutrouxVar_complexBoutrouxInv hs_slit]; exact hs
    have hinv_diff : DifferentiableOn ℂ complexBoutrouxInv (boutrouxOpenDomain R') :=
      fun s hs ↦ (hasDerivAt_complexBoutrouxInv (boutrouxDomain_subset_slitPlane hR'_pos
        (boutrouxOpenDomain_subset_boutrouxDomain R' hs))).differentiableAt.differentiableWithinAt
    have hf1_ana : AnalyticOnNhd ℂ f₁ (boutrouxOpenDomain R') :=
      ((hy₁_pi.differentiableOn.mono hsub1).comp hinv_diff hinv_maps).analyticOnNhd
        (isOpen_boutrouxOpenDomain R')
    have hfM_ana : AnalyticOnNhd ℂ fM (boutrouxOpenDomain R') :=
      ((hyM_pi.differentiableOn.mono hsubM).comp hinv_diff hinv_maps).analyticOnNhd
        (isOpen_boutrouxOpenDomain R')
    let s₀ : ℂ := complexBoutrouxVar ((X₀ + 1 : ℝ) : ℂ)
    have hs₀_mem : s₀ ∈ boutrouxOpenDomain R' := (hreal_mem (X₀ + 1) hX₀_gt).2.2
    have hfreq : ∃ᶠ s in 𝓝[≠] s₀, f₁ s = fM s := by
      let xseq : ℕ → ℝ := fun n ↦ (X₀ + 1) + 1 / ((n : ℝ) + 1)
      let sseq : ℕ → ℂ := fun n ↦ complexBoutrouxVar (xseq n : ℂ)
      have htend : Tendsto sseq atTop (𝓝[≠] s₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · have hx_t : Tendsto (fun n : ℕ ↦ (xseq n : ℂ)) atTop (𝓝 ((X₀ + 1 : ℝ) : ℂ)) := by
            have h0 : Tendsto xseq atTop (𝓝 ((X₀ + 1) + 0)) :=
              tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
            rw [add_zero] at h0
            simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
          have hxs₀ : ((X₀ + 1 : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hX₀_pos)
          exact (hasDerivAt_complexBoutrouxVar hxs₀).continuousAt.tendsto.comp hx_t
        · simp only [mem_compl_iff, mem_singleton_iff, sseq, s₀]
          intro heq
          have hx_pos_n : 0 < xseq n := by dsimp [xseq]; positivity
          rw [complexBoutrouxVar_ofReal hx_pos_n, complexBoutrouxVar_ofReal hX₀_pos] at heq
          have heq_r : ODE.boutrouxVar (xseq n) = ODE.boutrouxVar (X₀ + 1) := by exact_mod_cast heq
          have h1 : xseq n = X₀ + 1 := by
            have := congrArg ODE.boutrouxInv heq_r
            rwa [ODE.boutrouxInv_boutrouxVar hx_pos_n.le,
              ODE.boutrouxInv_boutrouxVar hX₀_pos.le] at this
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          dsimp [xseq] at h1; linarith
      refine htend.frequently (Frequently.of_forall fun n ↦ ?_)
      have hx_pos_n : 0 < xseq n := by dsimp [xseq]; positivity
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hx_gt : x₀ < xseq n := by dsimp [xseq]; linarith
      have hx_geX : X ≤ xseq n := by dsimp [xseq]; linarith
      have hinv_n : complexBoutrouxInv (sseq n) = (xseq n : ℂ) := by
        dsimp [sseq]
        rw [complexBoutrouxVar_ofReal hx_pos_n,
          complexBoutrouxInv_ofReal (ODE.boutrouxVar_pos hx_pos_n),
          ODE.boutrouxInv_boutrouxVar hx_pos_n.le]
      dsimp only [f₁, fM]
      rw [hinv_n]
      have hre_eq := hX (xseq n) hx_geX
      have him1 := hreal_im y₁ (fun z hz ↦ hy₁_conj z (hsub1 hz)) (xseq n) hx_gt
      have himM := hreal_im y_M (fun z hz ↦ hyM_conj z (hsubM hz)) (xseq n) hx_gt
      exact Complex.ext hre_eq (by rw [him1, himM])
    have heq_on : EqOn f₁ fM (boutrouxOpenDomain R') :=
      hf1_ana.eqOn_of_preconnected_of_frequently_eq hfM_ana
        (isPreconnected_boutrouxOpenDomain R') hs₀_mem hfreq
    refine ⟨R', C_M, le_max_left _ _, hCM_pos, fun z hz ↦ ?_⟩
    have hy_eq : y₁ z = y_M z := by
      have h := heq_on hz.2.2
      dsimp only [f₁, fM] at h
      rwa [complexBoutrouxInv_complexBoutrouxVar (Complex.slitPlane_ne_zero hz.1) hz.2.1] at h
    rw [hy_eq]
    exact hyM_rem z (hsubM hz)
  rcases N with _ | k
  · -- N = 0: deduce from M = 1 plus the k = 1 branch term
    obtain ⟨R', C', hR', hC'_pos, hrem⟩ := hagree 1 le_rfl
    let c₀ : ℝ := 4 / 5 * ODE.boutrouxScale
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; have := ODE.boutrouxScale_pos; positivity
    let R0 : ℝ := max R' (2 * c₀)
    let C₀ : ℝ := C' + ‖complexBranchCoeff (-1) 1‖
    refine ⟨R0, C₀, le_trans hR' (le_max_left _ _), by dsimp [C₀]; positivity, fun z hz ↦ ?_⟩
    have hz' : z ∈ tritronqueeSector R' :=
      ⟨hz.1, hz.2.1, boutrouxOpenDomain_mono (le_max_left _ _) hz.2.2⟩
    have hz_ne := Complex.slitPlane_ne_zero hz.1
    have hnorm_s : c₀ ≤ ‖complexBoutrouxVar z‖ := by
      have h := half_le_norm_of_mem_boutrouxDomain
        (boutrouxOpenDomain_subset_boutrouxDomain _ hz.2.2)
      have : 2 * c₀ ≤ R0 := le_max_right _ _
      linarith
    have hnorm_s_eq : ‖complexBoutrouxVar z‖ = c₀ * ‖z‖ ^ (5 / 4 : ℝ) := by
      rw [complexBoutrouxVar_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀_pos,
        norm_cpow_ofReal hz_ne]
    have hz_ge1 : 1 ≤ ‖z‖ := by
      have hpow : 1 ≤ ‖z‖ ^ (5 / 4 : ℝ) := by
        have : c₀ * 1 ≤ c₀ * ‖z‖ ^ (5 / 4 : ℝ) := by linarith [hnorm_s, hnorm_s_eq]
        exact le_of_mul_le_mul_left this hc₀_pos
      by_contra hlt
      push Not at hlt
      have h1 : ‖z‖ ^ (5 / 4 : ℝ) < 1 ^ (5 / 4 : ℝ) :=
        Real.rpow_lt_rpow (norm_nonneg z) hlt (by norm_num)
      rw [Real.one_rpow] at h1; linarith
    have h_diff : y₁ z - complexFormalSum (-1) 0 z =
        (y₁ z - complexFormalSum (-1) 1 z) + complexBranchTerm (-1) 1 z := by
      simp [complexFormalSum_def, Finset.sum_range_succ]; ring
    rw [h_diff]
    have h1 := hrem z hz'
    simp only [Nat.cast_one] at h1
    have h2 : ‖complexBranchTerm (-1) 1 z‖ =
        ‖complexBranchCoeff (-1) 1‖ * ‖z‖ ^ (-((5 * (0 : ℝ) + 4) / 2)) := by
      rw [complexBranchTerm_def, norm_mul, norm_cpow_ofReal hz_ne]
      congr 2; norm_num
    have hexp : ‖z‖ ^ (-((5 * (1 : ℝ) + 4) / 2)) ≤ ‖z‖ ^ (-((5 * (0 : ℝ) + 4) / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hz_ge1 (by norm_num)
    simp only [Nat.cast_zero]
    calc ‖(y₁ z - complexFormalSum (-1) 1 z) + complexBranchTerm (-1) 1 z‖
      _ ≤ ‖y₁ z - complexFormalSum (-1) 1 z‖ + ‖complexBranchTerm (-1) 1 z‖ := norm_add_le _ _
      _ ≤ C₀ * ‖z‖ ^ (-((5 * (0 : ℝ) + 4) / 2)) := by
        rw [h2]; dsimp [C₀]; nlinarith [hC'_pos, hexp]
  · exact hagree (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

end GlobalTritronquee

end PaperLib.Analysis.ODE.PainleveI
