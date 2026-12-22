module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableKilledKernel
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import PaperLib.Probability.JumpDirichletHeatKernel.BrownianBallMoments
import PaperLib.Probability.JumpDirichletHeatKernel.StableExitProcess
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Ambient Brownian Newtonian Kernel, Killed Green Kernel, and Occupation Times

This module develops the killed Green kernel and occupation-time representation for standard
$d$-dimensional Brownian motion killed upon exiting an open domain $D \subseteq \mathbb{R}^d$,
proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.brownianNewtonianConst`, `ProbabilityTheory.brownianNewtonianKernel`:
  the Brownian Newtonian constant $c_d = \Gamma(d / 2 - 1) / (2 \pi^{d / 2}) =
  2 / (d (d - 2) \omega_d)$ and ambient Brownian Newtonian kernel $N_d(z) = c_d \|z\|^{2 - d}$
  ($d \ge 3$), equal to twice `TauCeti.newtonianKernel`.
* `ProbabilityTheory.greenFunction_gaussianWholeSpaceKernel`: ambient Gaussian time-integral
  identity $\int_0^\infty p(t, x, y)\,\mathrm{d}t = N_d(x - y)$ for $d \ge 3$ and $x \neq y$.
* `ProbabilityTheory.brownianGreenFunction`, `ProbabilityTheory.brownianGreenPotential`:
  killed Brownian Green kernel $G_D(x, y) = \int_0^\infty p_D(t, x, y)\,\mathrm{d}t$ and Green
  potential operator $(G_D f)(x) = \int_D G_D(x, y) f(y)\,\mathrm{d}y$.
* `ProbabilityTheory.brownianGreenFunction_le_newtonian`,
  `ProbabilityTheory.brownianGreenFunction_eq_sub`: Newtonian domination
  $0 \le G_D(x, y) \le N_d(x - y)$ (including diagonal vanishing $G_D(x, x) = 0$ via on-diagonal
  short-time divergence) and the Hunt–Doob Green subtraction identity on $D$.
* `ProbabilityTheory.lintegral_occupation_eq_green`,
  `ProbabilityTheory.integral_occupation_eq_brownianGreenPotential`: extended-nonnegative and
  signed Bochner occupation-time identities $\mathbb{E}^x[\int_0^{\tau_D} f(X_t)\,\mathrm{d}t] =
  (G_D f)(x)$.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Brownian Newtonian Constant and Ambient Kernel -/

section NewtonianKernel

/-- Brownian Newtonian constant $c_d = \Gamma(d / 2 - 1) / (2 \pi^{d / 2})$ governing the time
integral of the $d$-dimensional standard Brownian transition density for $d \ge 3$. -/
noncomputable def brownianNewtonianConst (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2))

/-- Definitional formula for `brownianNewtonianConst`. -/
lemma brownianNewtonianConst_def (d : ℕ) :
    brownianNewtonianConst d =
      Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2)) := rfl

/-- Strict positivity of `brownianNewtonianConst d` in dimensions $d \ge 3$. -/
theorem brownianNewtonianConst_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < brownianNewtonianConst d := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ : 0 < Real.Gamma ((d : ℝ) / 2 - 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hπ : 0 < 2 * Real.pi ^ ((d : ℝ) / 2) :=
    mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)
  exact div_pos hγ hπ

/-- Representation of `brownianNewtonianConst d` ($d \ge 3$) in terms of the Lebesgue volume
$\omega_d$ of the Euclidean unit ball: $c_d = 2 / (d (d - 2) \omega_d)$. -/
theorem brownianNewtonianConst_eq_two_div_unitBall {d : ℕ} (hd : 3 ≤ d) :
    brownianNewtonianConst d =
      2 / ((d : ℝ) * ((d : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have ha : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hb : 0 < (d : ℝ) / 2 := by linarith
  have hγ_pos : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos ha
  have hγ1 : Real.Gamma ((d : ℝ) / 2) =
      ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2 - 1) := by
    conv_lhs => rw [show (d : ℝ) / 2 = ((d : ℝ) / 2 - 1) + 1 by ring]
    exact Real.Gamma_add_one ha.ne'
  have hγ2 : Real.Gamma ((d : ℝ) / 2 + 1) =
      ((d : ℝ) / 2) * (((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2 - 1)) := by
    rw [Real.Gamma_add_one hb.ne', hγ1]
  have hsqrt : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hsqrt]
    exact ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        (Real.Gamma_pos_of_pos (by linarith)).le)
  rw [brownianNewtonianConst_def, hvol, hγ2]
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
  have hπ_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hd_ne, hd2_ne, ha.ne', hb.ne', hγ_pos.ne', hπ_ne]

/-- In dimension $d = 3$, the Brownian Newtonian constant equals $1 / (2 \pi)$. -/
theorem brownianNewtonianConst_three :
    brownianNewtonianConst 3 = 1 / (2 * Real.pi) := by
  rw [brownianNewtonianConst_def]
  have h1 : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  have h2 : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show ((3 : ℕ) : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h1, Real.Gamma_one_half_eq, h2]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [Real.pi_ne_zero, hsq]

/-- Ambient Brownian Newtonian kernel $N_d(z) = c_d \|z\|^{2 - d}$ on $\mathbb{R}^d$, totalized to
$0$ at the origin. -/
noncomputable def brownianNewtonianKernel (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  brownianNewtonianConst d * ‖z‖ ^ (2 - (d : ℝ))

/-- Definitional formula for `brownianNewtonianKernel`. -/
lemma brownianNewtonianKernel_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    brownianNewtonianKernel d z = brownianNewtonianConst d * ‖z‖ ^ (2 - (d : ℝ)) := rfl

/-- The ambient Brownian Newtonian kernel vanishes at the origin in every dimension. -/
@[simp]
theorem brownianNewtonianKernel_zero (d : ℕ) :
    brownianNewtonianKernel d 0 = 0 := by
  rcases eq_or_ne d 2 with rfl | hd
  · simp [brownianNewtonianKernel_def, brownianNewtonianConst_def]
  · have hexp : 2 - (d : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.symm)
    simp [brownianNewtonianKernel_def, Real.zero_rpow hexp]

/-- Nonnegativity of `brownianNewtonianKernel d` for $d \ge 3$. -/
theorem brownianNewtonianKernel_nonneg {d : ℕ} (hd : 3 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ brownianNewtonianKernel d z :=
  mul_nonneg (brownianNewtonianConst_pos hd).le (Real.rpow_nonneg (norm_nonneg z) _)

/-- Strict positivity of `brownianNewtonianKernel d z` away from the origin for $d \ge 3$. -/
theorem brownianNewtonianKernel_pos {d : ℕ} (hd : 3 ≤ d)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    0 < brownianNewtonianKernel d z :=
  mul_pos (brownianNewtonianConst_pos hd) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)

/-- Symmetry $N_d(x - y) = N_d(y - x)$ of the Brownian Newtonian kernel. -/
theorem brownianNewtonianKernel_sub_comm (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    brownianNewtonianKernel d (x - y) = brownianNewtonianKernel d (y - x) := by
  simp [brownianNewtonianKernel_def, norm_sub_rev]

/-- Measurability of `brownianNewtonianKernel d`. -/
lemma measurable_brownianNewtonianKernel (d : ℕ) :
    Measurable (brownianNewtonianKernel d) := by
  unfold brownianNewtonianKernel
  fun_prop

/-- For $d \ge 3$, the ambient Brownian Newtonian kernel equals twice the fundamental solution
`TauCeti.newtonianKernel` of $-\Delta$ (corresponding to the generator $-\frac{1}{2}\Delta$ of
standard Brownian motion). -/
theorem brownianNewtonianKernel_eq_two_mul_newtonianKernel {d : ℕ} (hd : 3 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) :
    brownianNewtonianKernel d z = 2 * TauCeti.newtonianKernel d z := by
  rw [brownianNewtonianKernel_def, brownianNewtonianConst_eq_two_div_unitBall hd,
    TauCeti.newtonianKernel_def, div_eq_mul_inv, mul_assoc]

/-- Three-dimensional formula $N_3(z) = (2 \pi \|z\|)^{-1}$. -/
theorem brownianNewtonianKernel_three (z : EuclideanSpace ℝ (Fin 3)) :
    brownianNewtonianKernel 3 z = (2 * Real.pi * ‖z‖)⁻¹ := by
  have hd : 3 ≤ 3 := le_rfl
  rw [brownianNewtonianKernel_eq_two_mul_newtonianKernel hd, TauCeti.newtonianKernel_three]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp [Real.pi_ne_zero, hn]
    norm_num

end NewtonianKernel

/-! ### 2. Ambient Gaussian Integral, Killed Green Kernel, and Hunt–Doob Formula -/

section GreenKernelAndHuntDoob

lemma volume_singleton_euclideanSpace_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    volume ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  exact measure_singleton x

private lemma gaussianWholeSpaceKernel_eq_invGamma_form {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t x y =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (t ^ (-(((d : ℝ) / 2 - 1) + 1)) * Real.exp (-((‖x - y‖ ^ 2 / 2) / t))) := by
  rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin]
  have h1 : 4 * Real.pi * (t / 2) = (2 * Real.pi) * t := by ring
  have h2 : -‖x - y‖ ^ 2 / (4 * (t / 2)) = -((‖x - y‖ ^ 2 / 2) / t) := by
    field_simp [ht.ne']; ring
  have h3 : -(d : ℝ) / 2 = -(((d : ℝ) / 2 - 1) + 1) := by ring
  rw [h1, h2, Real.mul_rpow (by positivity) ht.le, mul_assoc, h3]

/-- Off-diagonal time integrability of the ambient Brownian heat kernel on $(0, \infty)$ in
dimensions $d \ge 3$. -/
theorem integrableOn_gaussianWholeSpaceKernel_Ioi {d : ℕ} (hd : 3 ≤ d)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun t ↦ gaussianWholeSpaceKernel t x y) (Ioi 0) volume := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr : 0 < ‖x - y‖ ^ 2 / 2 := by positivity
  have hcm : IntegrableOn
      (fun t ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (t ^ (-(((d : ℝ) / 2 - 1) + 1)) * Real.exp (-((‖x - y‖ ^ 2 / 2) / t))))
      (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))
  exact hcm.congr_fun (fun t ht ↦ (gaussianWholeSpaceKernel_eq_invGamma_form ht x y).symm)
    measurableSet_Ioi

/-- Ambient Brownian time-integral formula: for $d \ge 3$ and $x \neq y$,
$\int_0^\infty p(t, x, y)\,\mathrm{d}t = c_d \|x - y\|^{2 - d} = N_d(x - y)$. -/
theorem greenFunction_gaussianWholeSpaceKernel {d : ℕ} (hd : 3 ≤ d)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    greenFunction gaussianWholeSpaceKernel x y = brownianNewtonianKernel d (x - y) := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr : 0 < ‖x - y‖ ^ 2 / 2 := by positivity
  rw [greenFunction_apply, setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ gaussianWholeSpaceKernel_eq_invGamma_form ht x y),
    integral_const_mul, TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr]
  have h2pi : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [Real.mul_rpow two_pos.le Real.pi_pos.le, neg_div, Real.rpow_neg Real.pi_pos.le,
      ← neg_div]
  have hinv_r : (1 / (‖x - y‖ ^ 2 / 2)) ^ ((d : ℝ) / 2 - 1) =
      (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * ‖x - y‖ ^ (2 - (d : ℝ)) := by
    have hdiv : 1 / (‖x - y‖ ^ 2 / 2) = 2 * (‖x - y‖ ^ 2)⁻¹ := by
      field_simp [hnorm.ne']
    rw [hdiv, Real.mul_rpow two_pos.le (by positivity)]
    congr 1
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast ‖x - y‖ 2,
      ← Real.rpow_mul hnorm.le, ← Real.rpow_neg hnorm.le]
    congr 1; push_cast; ring
  have h2pow : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) = 2⁻¹ := by
    rw [← Real.rpow_add two_pos, show -(d : ℝ) / 2 + ((d : ℝ) / 2 - 1) = -1 by ring,
      Real.rpow_neg_one]
  rw [h2pi, hinv_r, brownianNewtonianKernel_def, brownianNewtonianConst_def]
  calc (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.pi ^ ((d : ℝ) / 2))⁻¹ *
        ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * ‖x - y‖ ^ (2 - (d : ℝ)) *
          Real.Gamma ((d : ℝ) / 2 - 1))
      = ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1)) *
          (Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma ((d : ℝ) / 2 - 1) *
          ‖x - y‖ ^ (2 - (d : ℝ)) := by ring
    _ = Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
          ‖x - y‖ ^ (2 - (d : ℝ)) := by
        rw [h2pow]; field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne']

/-- Killed Brownian Green kernel $G_D(x, y) = \int_0^\infty p_D(t, x, y)\,\mathrm{d}t$ on an open
set $D \subseteq \mathbb{R}^d$, realized as `greenFunction (stableKilledKernel d 2 D)`. -/
noncomputable def brownianGreenFunction (d : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  greenFunction (stableKilledKernel d 2 D) x y

/-- Definitional relation between `brownianGreenFunction` and `greenFunction`. -/
lemma brownianGreenFunction_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    brownianGreenFunction d D x y = greenFunction (stableKilledKernel d 2 D) x y := rfl

/-- Integral evaluation formula for `brownianGreenFunction`. -/
@[simp, grind =]
lemma brownianGreenFunction_apply (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    brownianGreenFunction d D x y =
      ∫ t in Ioi (0 : ℝ), stableKilledKernel d 2 D t x y := rfl

/-- Killed Brownian Green potential $(G_D f)(x) = \int_D G_D(x, y) f(y)\,\mathrm{d}y$. -/
noncomputable def brownianGreenPotential (d : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in D, brownianGreenFunction d D x y * f y

/-- Definitional formula for `brownianGreenPotential`. -/
lemma brownianGreenPotential_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianGreenPotential d D f x =
      ∫ y in D, brownianGreenFunction d D x y * f y := rfl

/-- Integral evaluation formula for `brownianGreenPotential`. -/
@[simp, grind =]
lemma brownianGreenPotential_apply (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianGreenPotential d D f x =
      ∫ y in D, (∫ t in Ioi (0 : ℝ), stableKilledKernel d 2 D t x y) * f y := rfl

/-- Joint measurability of $(x, y) \mapsto G_D(x, y)$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem measurable_brownianGreenFunction (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      brownianGreenFunction d D q.1 q.2) := by
  by_cases hD : IsOpen D
  · have hm : Measurable
        (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
          stableKilledKernel d 2 D p.2 p.1.1 p.1.2) :=
      (measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst)))
    simpa only [brownianGreenFunction_apply] using
      hm.stronglyMeasurable.integral_prod_right'.measurable
  · have h0 : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        brownianGreenFunction d D q.1 q.2) = 0 := by
      ext ⟨x, y⟩
      simp [brownianGreenFunction_apply, stableKilledKernel_of_not_isOpen d 2 hD]
    rw [h0]; exact measurable_const

/-- Right-argument measurability of $y \mapsto G_D(x, y)$. -/
theorem measurable_brownianGreenFunction_right (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y ↦ brownianGreenFunction d D x y) :=
  (measurable_brownianGreenFunction d D).comp (measurable_const.prodMk measurable_id)

/-- Left-argument measurability of $x \mapsto G_D(x, y)$. -/
theorem measurable_brownianGreenFunction_left (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x ↦ brownianGreenFunction d D x y) :=
  (measurable_brownianGreenFunction d D).comp (measurable_id.prodMk measurable_const)

/-- Nonnegativity $0 \le G_D(x, y)$ of the killed Brownian Green kernel. -/
theorem brownianGreenFunction_nonneg (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ brownianGreenFunction d D x y :=
  integral_nonneg fun t ↦ stableKilledKernel_nonneg zero_lt_two le_rfl D t x y

/-- Spatial symmetry $G_D(x, y) = G_D(y, x)$ of the killed Brownian Green kernel. -/
theorem brownianGreenFunction_symm (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    brownianGreenFunction d D x y = brownianGreenFunction d D y x := by
  by_cases hD : IsOpen D
  · simp only [brownianGreenFunction_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      stableKilledKernel_symm zero_lt_two le_rfl hD ht x y
  · simp [brownianGreenFunction_apply, stableKilledKernel_of_not_isOpen d 2 hD]

/-- `brownianGreenFunction` vanishes identically on non-open sets. -/
lemma brownianGreenFunction_of_not_isOpen (d : ℕ) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : ¬ IsOpen D) (x y : EuclideanSpace ℝ (Fin d)) :
    brownianGreenFunction d D x y = 0 := by
  simp [brownianGreenFunction_apply, stableKilledKernel_of_not_isOpen d 2 hD]

/-- Exterior vanishing $G_D(x, y) = 0$ whenever $x \notin D$ or $y \notin D$. -/
theorem brownianGreenFunction_of_notMem (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ∉ D ∨ y ∉ D) :
    brownianGreenFunction d D x y = 0 := by
  simp [brownianGreenFunction_apply, stableKilledKernel_of_notMem d 2 D _ hxy]

/-- Off-diagonal time integrability of `stableKilledKernel d 2 D` on $(0, \infty)$ for $d \ge 3$. -/
theorem integrableOn_stableKilledKernel_Ioi {d : ℕ} (hd : 3 ≤ d)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun t ↦ stableKilledKernel d 2 D t x y) (Ioi 0) volume := by
  by_cases hD : IsOpen D
  · have hm : Measurable (fun t ↦ stableKilledKernel d 2 D t x y) :=
      (measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
        (measurable_id.prodMk (measurable_const (a := (x, y))))
    refine (integrableOn_gaussianWholeSpaceKernel_Ioi hd hxy).mono' hm.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)]
    have hle := stableKilledKernel_le_ambient (α := 2) D t x y
    rwa [isotropicStableKernel_two] at hle
  · simp [stableKilledKernel_of_not_isOpen d 2 hD]

/-- Domain monotonicity $G_{D_1}(x, y) \le G_{D_2}(x, y)$ for open sets $D_1 \subseteq D_2$ in
dimensions $d \ge 3$ and $x \neq y$. -/
theorem brownianGreenFunction_mono_domain {d : ℕ} (hd : 3 ≤ d)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    brownianGreenFunction d D₁ x y ≤ brownianGreenFunction d D₂ x y :=
  setIntegral_mono_on (integrableOn_stableKilledKernel_Ioi hd D₁ hxy)
    (integrableOn_stableKilledKernel_Ioi hd D₂ hxy) measurableSet_Ioi
    fun _ ht ↦ stableKilledKernel_mono_domain zero_lt_two le_rfl hD₁ hD₂ hsub ht x y

/-- On-diagonal short-time divergence: for $d \ge 2$, any open set $D \subseteq \mathbb{R}^d$, and
any interior point $x \in D$, $t \mapsto p_D(t, x, x)$ is not integrable on $(0, \infty)$ because
$p_D(t, x, x) \ge (2 \pi t)^{-d/2} - C$ while $\int_0^1 t^{-d/2}\,\mathrm{d}t = \infty$. -/
theorem not_integrableOn_stableKilledKernel_diag_Ioi {d : ℕ} (hd : 2 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ¬ IntegrableOn (fun t ↦ stableKilledKernel d 2 D t x x) (Ioi 0) volume := by
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD x hx
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_isotropicStableKernel_offDiag_le (d := d) zero_lt_two le_rfl hr
  have hint_Ioc : IntegrableOn (fun t ↦ stableKilledKernel d 2 D t x x + C) (Ioc 0 1) volume :=
    (hint.mono_set Ioc_subset_Ioi_self).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hdom : ∀ t ∈ Ioc (0 : ℝ) 1,
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) ≤
        stableKilledKernel d 2 D t x x + C := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hdiag : gaussianWholeSpaceKernel t x x =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
      rw [gaussianWholeSpaceKernel_of_pos ht0, sub_self, TauCeti.heatKernel_apply,
        finrank_euclideanSpace_fin]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one]
      rw [show 4 * Real.pi * (t / 2) = (2 * Real.pi) * t by ring,
        Real.mul_rpow (by positivity) ht0.le]
    let μ := stablePathMeasure d 2 x
    let τ := stableExitTime d 2 D
    have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
    have heval_m : Measurable (fun ω ↦ stablePathEval d 2 (τ ω).toReal ω) :=
      (measurable_uncurry_stablePathEval d 2).comp (hτ_m.ennreal_toReal.prodMk measurable_id)
    have hsub_int : IntegrableOn
        (fun ω ↦ isotropicStableKernel d 2 (t - (τ ω).toReal)
          (stablePathEval d 2 (τ ω).toReal ω) x)
        {ω | τ ω < ENNReal.ofReal t} μ := by
      refine (integrable_const C).integrableOn.mono'
        (((measurable_isotropicStableKernel zero_lt_two le_rfl).comp
          ((measurable_const.sub hτ_m.ennreal_toReal).prodMk
            (heval_m.prodMk measurable_const))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_of_ae (stableExitTime_ae_eval_notMem zero_lt_two le_rfl hD x),
        ae_restrict_mem (measurableSet_lt hτ_m measurable_const)] with ω hnot hω
      rw [Real.norm_of_nonneg (isotropicStableKernel_nonneg 2 _ _ _)]
      have hnotD : stablePathEval d 2 (τ ω).toReal ω ∉ D :=
        hnot (lt_trans hω ENNReal.ofReal_lt_top)
      have hdist : r ≤ ‖stablePathEval d 2 (τ ω).toReal ω - x‖ := by
        by_contra hlt
        rw [not_le] at hlt
        exact hnotD (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
      exact hC _ _ _ hdist
    have hsub_le : (∫ ω in {ω | τ ω < ENNReal.ofReal t},
        isotropicStableKernel d 2 (t - (τ ω).toReal)
          (stablePathEval d 2 (τ ω).toReal ω) x ∂μ) ≤ C := by
      calc ∫ ω in {ω | τ ω < ENNReal.ofReal t},
            isotropicStableKernel d 2 (t - (τ ω).toReal)
              (stablePathEval d 2 (τ ω).toReal ω) x ∂μ
          ≤ ∫ _ in {ω | τ ω < ENNReal.ofReal t}, C ∂μ := by
            refine integral_mono_ae hsub_int (integrable_const C).integrableOn ?_
            refine (ae_restrict_iff' (measurableSet_lt hτ_m measurable_const)).mpr ?_
            filter_upwards [stableExitTime_ae_eval_notMem zero_lt_two le_rfl hD x] with ω hnot hω
            have hnotD : stablePathEval d 2 (τ ω).toReal ω ∉ D :=
              hnot (lt_trans hω ENNReal.ofReal_lt_top)
            have hdist : r ≤ ‖stablePathEval d 2 (τ ω).toReal ω - x‖ := by
              by_contra hlt
              rw [not_le] at hlt
              exact hnotD (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
            exact hC _ _ _ hdist
        _ = μ.real {ω | τ ω < ENNReal.ofReal t} * C := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right
            ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) hC_pos.le
        _ = C := one_mul C
    rw [← hdiag, stableKilledKernel_of_mem d 2 hD ht0 hx hx]
    simp only [isotropicStableKernel_two] at hsub_le ⊢
    linarith
  have hm_pow : Measurable (fun t : ℝ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by
    fun_prop
  have hint_pow : IntegrableOn
      (fun t : ℝ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2))
      (Ioc 0 1) volume := by
    refine hint_Ioc.mono' hm_pow.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _))]
    exact hdom t ht
  have hc_ne : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2)) (Ioo 0 1) volume := by
    have hmul : IntegrableOn
        (fun t ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2))) (Ioc 0 1) volume :=
      hint_pow.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹
    have h1 := hmul.mono_set Ioo_subset_Ioc_self
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hint_t
  have hdℝ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- On the diagonal $x = y$, the Bochner Green kernel `brownianGreenFunction d D x x` evaluates to
$0$ for every $d \ge 2$ and every set $D \subseteq \mathbb{R}^d$. -/
theorem brownianGreenFunction_diag_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    brownianGreenFunction d D x x = 0 := by
  by_cases hD : IsOpen D
  · by_cases hx : x ∈ D
    · exact integral_undef (not_integrableOn_stableKilledKernel_diag_Ioi hd hD hx)
    · exact brownianGreenFunction_of_notMem d D (Or.inl hx)
  · exact brownianGreenFunction_of_not_isOpen d hD x x

/-- Pointwise Newtonian upper bound $G_D(x, y) \le N_d(x - y) = c_d \|x - y\|^{2 - d}$ for all
$d \ge 3$, every set $D \subseteq \mathbb{R}^d$, and all $x, y \in \mathbb{R}^d$ (including the
diagonal $x = y$, where both sides vanish). -/
theorem brownianGreenFunction_le_newtonian {d : ℕ} (hd : 3 ≤ d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) :
    brownianGreenFunction d D x y ≤ brownianNewtonianKernel d (x - y) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [brownianGreenFunction_diag_eq_zero (by omega) D x, sub_self,
      brownianNewtonianKernel_zero]
  · rw [← greenFunction_gaussianWholeSpaceKernel hd hxy, brownianGreenFunction_apply,
      greenFunction_apply]
    refine setIntegral_mono_on (integrableOn_stableKilledKernel_Ioi hd D hxy)
      (integrableOn_gaussianWholeSpaceKernel_Ioi hd hxy) measurableSet_Ioi fun t _ ↦ ?_
    have hle := stableKilledKernel_le_ambient (α := 2) D t x y
    rwa [isotropicStableKernel_two] at hle

/-- For $d \ge 3$, an open set $D \subseteq \mathbb{R}^d$, and an interior point $y \in D$, the
boundary Newtonian trace $\omega \mapsto N_d(X_{\tau_D}(\omega) - y)$ is integrable on
$\{\tau_D < \infty\}$ under $\mathbb{P}^x$. -/
theorem integrableOn_brownianNewtonianKernel_exit {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    IntegrableOn
      (fun ω ↦ brownianNewtonianKernel d
        (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω - y))
      {ω | stableExitTime d 2 D ω < ⊤} (stablePathMeasure d 2 x) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD y hy
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  have heval_m : Measurable (fun ω ↦ stablePathEval d 2 (τ ω).toReal ω) :=
    (measurable_uncurry_stablePathEval d 2).comp (hτ_m.ennreal_toReal.prodMk measurable_id)
  have hm : Measurable (fun ω ↦
      brownianNewtonianKernel d (stablePathEval d 2 (τ ω).toReal ω - y)) :=
    (measurable_brownianNewtonianKernel d).comp (heval_m.sub measurable_const)
  let M : ℝ := brownianNewtonianConst d * r ^ (2 - (d : ℝ))
  refine (integrable_const M).integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (stableExitTime_ae_eval_notMem zero_lt_two le_rfl hD x),
    ae_restrict_mem (measurableSet_lt hτ_m measurable_const)] with ω hnot hlt
  rw [Real.norm_of_nonneg (brownianNewtonianKernel_nonneg hd _), brownianNewtonianKernel_def]
  have hnotD : stablePathEval d 2 (τ ω).toReal ω ∉ D := hnot hlt
  have hdist : r ≤ ‖stablePathEval d 2 (τ ω).toReal ω - y‖ := by
    by_contra hlt_r
    rw [not_le] at hlt_r
    exact hnotD (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hdist (by linarith)) (brownianNewtonianConst_pos hd).le

/-- Hunt–Doob Green subtraction formula: for $d \ge 3$, an open set $D \subseteq \mathbb{R}^d$, and
distinct points $x, y \in D$,
$G_D(x, y) = N_d(x - y) - \mathbb{E}^x[\mathbf{1}_{\{\tau_D < \infty\}} N_d(X_{\tau_D} - y)]$. -/
theorem brownianGreenFunction_eq_sub {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    brownianGreenFunction d D x y =
      brownianNewtonianKernel d (x - y) -
        ∫ ω in {ω | stableExitTime d 2 D ω < ⊤},
          brownianNewtonianKernel d
            (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω - y)
          ∂(stablePathMeasure d 2 x) := by
  let μ := stablePathMeasure d 2 x
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  have heval_m : Measurable (fun ω ↦ stablePathEval d 2 (τ ω).toReal ω) :=
    (measurable_uncurry_stablePathEval d 2).comp (hτ_m.ennreal_toReal.prodMk measurable_id)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD y hy
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_isotropicStableKernel_offDiag_le (d := d) zero_lt_two le_rfl hr
  let g : ℝ → StablePathSpace d → ℝ := fun t ω ↦
    {ω' | τ ω' < ENNReal.ofReal t}.indicator
      (fun ω' ↦ gaussianWholeSpaceKernel (t - (τ ω').toReal)
        (stablePathEval d 2 (τ ω').toReal ω') y) ω
  have hg_nn : ∀ t ω, 0 ≤ g t ω := fun t ω ↦
    Set.indicator_nonneg (fun _ _ ↦ gaussianWholeSpaceKernel_nonneg _ _ _) ω
  have hg_m : Measurable (Function.uncurry g) := by
    have hker : Measurable (fun q : ℝ × StablePathSpace d ↦
        gaussianWholeSpaceKernel (q.1 - (τ q.2).toReal)
          (stablePathEval d 2 (τ q.2).toReal q.2) y) := by
      have hm2 := measurable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl
      rw [isotropicStableKernel_two] at hm2
      exact hm2.comp ((measurable_fst.sub (hτ_m.ennreal_toReal.comp measurable_snd)).prodMk
        ((heval_m.comp measurable_snd).prodMk measurable_const))
    have heq : Function.uncurry g = {q : ℝ × StablePathSpace d |
        τ q.2 < ENNReal.ofReal q.1}.indicator (fun q ↦
          gaussianWholeSpaceKernel (q.1 - (τ q.2).toReal)
            (stablePathEval d 2 (τ q.2).toReal q.2) y) := by
      ext ⟨t, ω⟩
      by_cases hω : τ ω < ENNReal.ofReal t <;> simp [Function.uncurry, g, hω]
    rw [heq]
    exact hker.indicator
      (measurableSet_lt (hτ_m.comp measurable_snd)
        (ENNReal.measurable_ofReal.comp measurable_fst))
  have hg_int_ω : ∀ t : ℝ, Integrable (g t) μ := fun t ↦ by
    refine (integrable_const C).mono'
      (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [stableExitTime_ae_eval_notMem zero_lt_two le_rfl hD x] with ω hnot
    rw [Real.norm_of_nonneg (hg_nn t ω)]
    by_cases hω : τ ω < ENNReal.ofReal t
    · simp only [g, Set.indicator_of_mem (show ω ∈ {ω' | τ ω' < ENNReal.ofReal t} from hω)]
      have hnotD : stablePathEval d 2 (τ ω).toReal ω ∉ D :=
        hnot (lt_trans hω ENNReal.ofReal_lt_top)
      have hdist : r ≤ ‖stablePathEval d 2 (τ ω).toReal ω - y‖ := by
        by_contra hlt_r
        rw [not_le] at hlt_r
        exact hnotD (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
      simpa only [isotropicStableKernel_two] using hC _ _ _ hdist
    · simp only [g, Set.indicator_of_notMem (show ω ∉ {ω' | τ ω' < ENNReal.ofReal t} from hω)]
      exact hC_pos.le
  let R : ℝ → ℝ := fun t ↦ ∫ ω, g t ω ∂μ
  have hR_nn : ∀ t, 0 ≤ R t := fun t ↦ integral_nonneg (hg_nn t)
  have hdecomp : ∀ t ∈ Ioi (0 : ℝ),
      stableKilledKernel d 2 D t x y = gaussianWholeSpaceKernel t x y - R t := by
    intro t ht
    rw [stableKilledKernel_of_mem d 2 hD ht hx hy, isotropicStableKernel_two]
    congr 1
    exact (integral_indicator (measurableSet_lt hτ_m measurable_const)).symm
  have hR_eq : ∀ t ∈ Ioi (0 : ℝ),
      R t = gaussianWholeSpaceKernel t x y - stableKilledKernel d 2 D t x y := by
    intro t ht; linarith [hdecomp t ht]
  have hR_int : IntegrableOn R (Ioi 0) volume :=
    ((integrableOn_gaussianWholeSpaceKernel_Ioi hd hxy).sub
      (integrableOn_stableKilledKernel_Ioi hd D hxy)).congr_fun
      (fun t ht ↦ (hR_eq t ht).symm) measurableSet_Ioi
  have hsplit : brownianGreenFunction d D x y =
      brownianNewtonianKernel d (x - y) - ∫ t in Ioi (0 : ℝ), R t := by
    rw [brownianGreenFunction_apply, setIntegral_congr_fun measurableSet_Ioi hdecomp,
      integral_sub (integrableOn_gaussianWholeSpaceKernel_Ioi hd hxy) hR_int,
      ← greenFunction_apply, greenFunction_gaussianWholeSpaceKernel hd hxy]
  rw [hsplit]
  congr 1
  have hLHS_enn : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), R t) =
      ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t ω)) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all _ hR_nn)]
    have hinner : ∀ t : ℝ, ENNReal.ofReal (R t) = ∫⁻ ω, ENNReal.ofReal (g t ω) ∂μ :=
      fun t ↦ ofReal_integral_eq_lintegral_ofReal (hg_int_ω t) (ae_of_all _ (hg_nn t))
    simp_rw [hinner]
    exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hg_m).aemeasurable
  have hω_eval : ∀ᵐ ω ∂μ,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t ω)) =
        {ω' | τ ω' < ⊤}.indicator
          (fun ω' ↦ ENNReal.ofReal (brownianNewtonianKernel d
            (stablePathEval d 2 (τ ω').toReal ω' - y))) ω := by
    filter_upwards [stableExitTime_ae_eval_notMem zero_lt_two le_rfl hD x] with ω hnot
    by_cases hlt : τ ω < ⊤
    · simp only [Set.indicator_of_mem (show ω ∈ {ω' | τ ω' < ⊤} from hlt)]
      have hnotD : stablePathEval d 2 (τ ω).toReal ω ∉ D := hnot hlt
      have hne : stablePathEval d 2 (τ ω).toReal ω ≠ y := fun heq ↦ hnotD (heq ▸ hy)
      set s₀ : ℝ := (τ ω).toReal
      have hs₀_nn : 0 ≤ s₀ := ENNReal.toReal_nonneg
      have hτ_eq : τ ω = ENNReal.ofReal s₀ := (ENNReal.ofReal_toReal hlt.ne).symm
      have hind_eq : ∀ t : ℝ,
          (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (g t ω)) t =
            ENNReal.ofReal (gaussianWholeSpaceKernel (t - s₀)
              (stablePathEval d 2 s₀ ω) y) := by
        intro t
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
          by_cases hωt : τ ω < ENNReal.ofReal t
          · simp [g, hωt, s₀]
          · simp only [g,
              Set.indicator_of_notMem (show ω ∉ {ω' | τ ω' < ENNReal.ofReal t} from hωt),
              ENNReal.ofReal_zero]
            have hts : t ≤ s₀ := by
              rw [hτ_eq] at hωt
              exact not_lt.mp fun hgt ↦ hωt ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hgt)
            rw [gaussianWholeSpaceKernel_of_nonpos (sub_nonpos.mpr hts), ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
            gaussianWholeSpaceKernel_of_nonpos (by linarith [not_lt.mp ht]), ENNReal.ofReal_zero]
      have hzero_le : ∀ u : ℝ,
          ENNReal.ofReal (gaussianWholeSpaceKernel u (stablePathEval d 2 s₀ ω) y) =
            (Ioi (0 : ℝ)).indicator
              (fun u ↦ ENNReal.ofReal (gaussianWholeSpaceKernel u
                (stablePathEval d 2 s₀ ω) y)) u := by
        intro u
        by_cases hu : 0 < u
        · simp [hu]
        · simp [hu, gaussianWholeSpaceKernel_of_nonpos (not_lt.mp hu)]
      rw [← lintegral_indicator measurableSet_Ioi, lintegral_congr hind_eq,
        lintegral_sub_right_eq_self
          (fun u ↦ ENNReal.ofReal (gaussianWholeSpaceKernel u (stablePathEval d 2 s₀ ω) y)) s₀,
        lintegral_congr hzero_le, lintegral_indicator measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_gaussianWholeSpaceKernel_Ioi hd hne)
          (ae_of_all _ fun u ↦ gaussianWholeSpaceKernel_nonneg u _ _),
        ← greenFunction_apply, greenFunction_gaussianWholeSpaceKernel hd hne]
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω' | τ ω' < ⊤} from hlt)]
      have hg0 : ∀ t : ℝ, g t ω = 0 := fun t ↦ by
        have hnot_lt : ¬ τ ω < ENNReal.ofReal t := fun h1 ↦ hlt (lt_trans h1 ENNReal.ofReal_lt_top)
        simp [g, hnot_lt]
      simp [hg0]
  have hint_exit := integrableOn_brownianNewtonianKernel_exit hd hD x hy
  have hRHS_enn : ENNReal.ofReal (∫ ω in {ω | τ ω < ⊤},
        brownianNewtonianKernel d (stablePathEval d 2 (τ ω).toReal ω - y) ∂μ) =
      ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t ω)) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_exit
        (ae_of_all _ fun _ ↦ brownianNewtonianKernel_nonneg hd _),
      ← lintegral_indicator (measurableSet_lt hτ_m measurable_const)]
    exact (lintegral_congr_ae hω_eval).symm
  have heq_enn := hLHS_enn.trans hRHS_enn.symm
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hR_nn)
    (integral_nonneg fun _ ↦ brownianNewtonianKernel_nonneg hd _)).mp heq_enn

end GreenKernelAndHuntDoob

/-! ### 3. Occupation-Time Formulas -/

section OccupationTime

private lemma killed_eval_map_eq_withDensity {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ((stablePathMeasure d 2 x).restrict
      {ω | ENNReal.ofReal t < stableExitTime d 2 D ω}).map (stablePathEval d 2 t) =
      (volume.restrict D).withDensity
        (fun y ↦ ENNReal.ofReal (stableKilledKernel d 2 D t x y)) := by
  let μ := stablePathMeasure d 2 x
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  have hE_m : MeasurableSet {ω | ENNReal.ofReal t < τ ω} :=
    measurableSet_lt measurable_const hτ_m
  have hE_ae : {ω | ENNReal.ofReal t < τ ω} =ᵐ[μ]
      {ω | ENNReal.ofReal t < τ ω ∧ stablePathEval d 2 t ω ∈ D} := by
    filter_upwards [stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x] with ω hω
    refine ⟨fun hgt ↦ ⟨hgt, ?_⟩, And.left⟩
    by_contra hnot
    have hle : trueExitTime d 2 D ω ≤ ENNReal.ofReal t := sInf_le ⟨t, ht.le, rfl, hnot⟩
    rw [← hω] at hle
    exact not_lt.mpr hle hgt
  ext A hA
  rw [Measure.map_apply (measurable_stablePathEval d 2 t) hA,
    Measure.restrict_apply (measurable_stablePathEval d 2 t hA),
    withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hpre_ae : (stablePathEval d 2 t ⁻¹' A ∩ {ω | ENNReal.ofReal t < τ ω} :
        Set (StablePathSpace d)) =ᵐ[μ]
      {ω | ENNReal.ofReal t < τ ω ∧ stablePathEval d 2 t ω ∈ A ∩ D} := by
    filter_upwards [hE_ae] with ω hω
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    tauto
  rw [measure_congr hpre_ae]
  have hlaw := stablePathMeasure_killed_transition_law (d := d) zero_lt_two le_rfl ht hD
    (hA.inter hD.measurableSet) Set.inter_subset_right x
  have hreal : μ {ω | ENNReal.ofReal t < τ ω ∧ stablePathEval d 2 t ω ∈ A ∩ D} =
      ENNReal.ofReal (∫ y in A ∩ D, stableKilledKernel d 2 D t x y) := by
    rw [← hlaw, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hreal, ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_stableKilledKernel zero_lt_two le_rfl hD ht x).mono_set Set.inter_subset_right)
    (ae_of_all _ fun y ↦ stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)]

/-- Fixed-time killed Brownian expectation of an extended-nonnegative Borel function $g$:
$\mathbb{E}^x[\mathbf{1}_{\{t < \tau_D\}} g(X_t)] = \int_D p_D(t, x, y) g(y)\,\mathrm{d}y$. -/
theorem lintegral_killed_transition_law {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | ENNReal.ofReal t < stableExitTime d 2 D ω},
        g (stablePathEval d 2 t ω) ∂(stablePathMeasure d 2 x) =
      ∫⁻ y in D, ENNReal.ofReal (stableKilledKernel d 2 D t x y) * g y := by
  have hdens : Measurable (fun y ↦ ENNReal.ofReal (stableKilledKernel d 2 D t x y)) :=
    ENNReal.measurable_ofReal.comp (measurable_stableKilledKernel_right zero_lt_two le_rfl hD ht x)
  rw [← lintegral_map hg (measurable_stablePathEval d 2 t),
    killed_eval_map_eq_withDensity hD ht x,
    lintegral_withDensity_eq_lintegral_mul _ hdens hg]
  rfl

/-- Extended-nonnegative occupation-time identity in every dimension: for any open set
$D \subseteq \mathbb{R}^d$, starting point $x \in \mathbb{R}^d$, and Borel measurable
$g \colon \mathbb{R}^d \to [0, \infty]$,
$\mathbb{E}^x\bigl[\int_{\{0 < t : t < \tau_D\}} g(X_t)\,\mathrm{d}t\bigr] =
\int_D \bigl(\int_0^\infty p_D(t, x, y)\,\mathrm{d}t\bigr) g(y)\,\mathrm{d}y$. -/
theorem lintegral_occupation_eq_green {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        g (stablePathEval d 2 t ω)) ∂(stablePathMeasure d 2 x) =
      ∫⁻ y in D, (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (stableKilledKernel d 2 D t x y)) * g y := by
  let μ := stablePathMeasure d 2 x
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  let F : StablePathSpace d → ℝ → ℝ≥0∞ := fun ω t ↦
    {ω' | ENNReal.ofReal t < τ ω'}.indicator (fun ω' ↦ g (stablePathEval d 2 t ω')) ω
  have hF_m : Measurable (Function.uncurry F) := by
    have hcomp : Measurable (fun p : StablePathSpace d × ℝ ↦ g (stablePathEval d 2 p.2 p.1)) :=
      hg.comp ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)
    have heq : Function.uncurry F = {p : StablePathSpace d × ℝ |
        ENNReal.ofReal p.2 < τ p.1}.indicator
          (fun p ↦ g (stablePathEval d 2 p.2 p.1)) := by
      ext ⟨ω, t⟩
      by_cases h : ENNReal.ofReal t < τ ω <;> simp [Function.uncurry, F, h]
    rw [heq]
    exact hcomp.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hτ_m.comp measurable_fst))
  have hLHS_ω : ∀ ω,
      (∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω}, g (stablePathEval d 2 t ω)) =
        ∫⁻ t in Ioi (0 : ℝ), F ω t := by
    intro ω
    have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} =
        {t : ℝ | ENNReal.ofReal t < τ ω} ∩ Ioi 0 := by
      ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hset, ← Measure.restrict_restrict
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      ← lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases h : ENNReal.ofReal t < τ ω <;> simp [F, h]
  have hLHS_fun :
      (fun ω ↦ ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω}, g (stablePathEval d 2 t ω)) =
        fun ω ↦ ∫⁻ t in Ioi (0 : ℝ), F ω t := funext hLHS_ω
  rw [hLHS_fun, lintegral_lintegral_swap hF_m.aemeasurable]
  have ht_slice : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ ω, F ω t ∂μ) = ∫⁻ y in D, ENNReal.ofReal (stableKilledKernel d 2 D t x y) * g y := by
    intro t ht
    dsimp only [F]
    rw [lintegral_indicator (measurableSet_lt measurable_const hτ_m)]
    exact lintegral_killed_transition_law hD ht x hg
  rw [setLIntegral_congr_fun measurableSet_Ioi ht_slice]
  have hK_m : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (stableKilledKernel d 2 D q.1 x q.2) * g q.2) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
      (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hK_m.aemeasurable]
  refine setLIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
  have hm_t : Measurable (fun t : ℝ ↦ ENNReal.ofReal (stableKilledKernel d 2 D t x y)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
        (measurable_id.prodMk (measurable_const (a := (x, y)))))
  exact lintegral_mul_const (g y) hm_t

private lemma lintegral_time_until_eq_self (r : ℝ≥0∞) :
    (∫⁻ _t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < r}, (1 : ℝ≥0∞)) = r := by
  simp only [setLIntegral_one]
  rcases eq_or_ne r 0 with rfl | hr0
  · have hemp : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < 0} = ∅ := by ext t; simp
    rw [hemp, measure_empty]
  · rcases eq_or_ne r ⊤ with rfl | hr_top
    · have hIoi : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ⊤} = Ioi 0 := by
        ext t; simp [ENNReal.ofReal_lt_top]
      rw [hIoi, Real.volume_Ioi]
    · have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
      have hIoo : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < r} = Ioo 0 r.toReal := by
        ext t
        simp only [Set.mem_ofPred_eq, mem_Ioo]
        refine ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩⟩
        · have h1 := ENNReal.toReal_strict_mono hr_top hlt
          rwa [ENNReal.toReal_ofReal ht.le] at h1
        · rw [← ENNReal.ofReal_toReal hr_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
      rw [hIoo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hr_top]

/-- On any bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), the first exit time $\tau_D$
has finite expectation $\int \tau_D\,\mathrm{d}\mathbb{P}^x < \infty$. -/
theorem lintegral_stableExitTime_lt_top {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, stableExitTime d 2 D ω ∂(stablePathMeasure d 2 x) < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hD_sub : D ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  have hsys := isIsotropicStableExitProcess_canonical hd zero_lt_two le_rfl
  obtain ⟨C, _, hmom⟩ := hsys.lintegral_exitTime_ball_rpow_le rfl (q := 1) le_rfl
  have hmono : ∀ᵐ ω ∂(stablePathMeasure d 2 x),
      stableExitTime d 2 D ω ≤ stableExitTime d 2 (Metric.ball 0 R) ω :=
    stableExitTime_ae_mono zero_lt_two le_rfl hD Metric.isOpen_ball hD_sub x
  calc ∫⁻ ω, stableExitTime d 2 D ω ∂(stablePathMeasure d 2 x)
      ≤ ∫⁻ ω, stableExitTime d 2 (Metric.ball 0 R) ω ^ (1 : ℝ) ∂(stablePathMeasure d 2 x) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmono] with ω hle
        simpa using hle
    _ ≤ ENNReal.ofReal (C * R ^ (2 * (1 : ℝ))) := hmom 0 hR_pos x
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma lintegral_killedKernel_eq_ofReal_greenFunction_ae_of_three_le {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun y ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y))
      =ᵐ[volume.restrict D] fun y ↦ ENNReal.ofReal (brownianGreenFunction d D x y) := by
  have hnull : volume.restrict D ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.singleton x)]
    exact measure_mono_null Set.inter_subset_left
      (volume_singleton_euclideanSpace_eq_zero (by omega) x)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  have hxy : x ≠ y := fun heq ↦ hy (heq ▸ rfl)
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_stableKilledKernel_Ioi hd D hxy)
    (ae_of_all _ fun t ↦ stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)).symm

private lemma lintegral_killedKernel_eq_ofReal_greenFunction_ae_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun y ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y))
      =ᵐ[volume.restrict D] fun y ↦ ENNReal.ofReal (brownianGreenFunction d D x y) := by
  let G_enn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y)
  have hG_m : Measurable G_enn := by
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ENNReal.ofReal (stableKilledKernel d 2 D p.2 x p.1)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
          (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))
    exact hm.lintegral_prod_right'
  have hfin : ∫⁻ y in D, G_enn y < ⊤ := by
    have hocc := lintegral_occupation_eq_green hD x (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    simp only [mul_one, lintegral_time_until_eq_self] at hocc
    rw [← hocc]
    exact lintegral_stableExitTime_lt_top hd hD hbdd x
  filter_upwards [ae_lt_top hG_m hfin.ne] with y hy
  have hm_t : Measurable (fun t : ℝ ↦ stableKilledKernel d 2 D t x y) :=
    (measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
      (measurable_id.prodMk (measurable_const (a := (x, y))))
  have hint_t : IntegrableOn (fun t ↦ stableKilledKernel d 2 D t x y) (Ioi 0) volume := by
    refine ⟨hm_t.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ t in Ioi (0 : ℝ), ‖stableKilledKernel d 2 D t x y‖ₑ) = G_enn y :=
      lintegral_congr fun t ↦
        Real.eNorm_eq_ofReal (stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)
    rw [heq]
    exact hy
  exact (ofReal_integral_eq_lintegral_ofReal hint_t
    (ae_of_all _ fun t ↦ stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)).symm

private lemma occupation_bochner_core {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hG_ae : (fun y ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y))
      =ᵐ[volume.restrict D] fun y ↦ ENNReal.ofReal (brownianGreenFunction d D x y))
    (hint : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * f y) D volume) :
    (∀ᵐ ω ∂(stablePathMeasure d 2 x),
        IntegrableOn (fun t ↦ f (stablePathEval d 2 t ω))
          {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω} volume) ∧
      Integrable
        (fun ω ↦ ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
          f (stablePathEval d 2 t ω))
        (stablePathMeasure d 2 x) ∧
      (∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
          f (stablePathEval d 2 t ω)) ∂(stablePathMeasure d 2 x)) =
        brownianGreenPotential d D f x := by
  let μ := stablePathMeasure d 2 x
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  let μT : Measure ℝ := volume.restrict (Ioi 0)
  let μD : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
  let F : StablePathSpace d × ℝ → ℝ := fun p ↦
    {ω' | ENNReal.ofReal p.2 < τ ω'}.indicator (fun ω' ↦ f (stablePathEval d 2 p.2 ω')) p.1
  have hF_m : Measurable F := by
    have hcomp : Measurable (fun p : StablePathSpace d × ℝ ↦ f (stablePathEval d 2 p.2 p.1)) :=
      hf_meas.comp ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)
    have heq : F = {p : StablePathSpace d × ℝ |
        ENNReal.ofReal p.2 < τ p.1}.indicator
          (fun p ↦ f (stablePathEval d 2 p.2 p.1)) := by
      ext ⟨ω, t⟩
      by_cases h : ENNReal.ofReal t < τ ω <;> simp [F, h]
    rw [heq]
    exact hcomp.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hτ_m.comp measurable_fst))
  have hfin_G : ∫⁻ y in D,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y)) *
        ENNReal.ofReal |f y| < ⊤ := by
    have hae_mul :
        (fun y ↦ (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y)) *
            ENNReal.ofReal |f y|) =ᵐ[μD]
          fun y ↦ ‖brownianGreenFunction d D x y * f y‖ₑ := by
      filter_upwards [hG_ae] with y hy
      rw [hy, ← ENNReal.ofReal_mul (brownianGreenFunction_nonneg d D x y),
        ← abs_of_nonneg (brownianGreenFunction_nonneg d D x y), ← abs_mul,
        ← Real.eNorm_eq_ofReal_abs, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
    rw [lintegral_congr_ae hae_mul]
    exact hint.2
  have hF_int : Integrable F (μ.prod μT) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_m.eNorm.aemeasurable]
    have hω_norm : ∀ ω, (∫⁻ t, ‖F (ω, t)‖ₑ ∂μT) =
        ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω},
          ENNReal.ofReal |f (stablePathEval d 2 t ω)| := by
      intro ω
      have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} =
          {t : ℝ | ENNReal.ofReal t < τ ω} ∩ Ioi 0 := by
        ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
      rw [hset, ← Measure.restrict_restrict
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
        ← lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      by_cases h : ENNReal.ofReal t < τ ω
      · simp [F, h, Real.eNorm_eq_ofReal_abs]
      · simp [F, h]
    have hocc := lintegral_occupation_eq_green hD x
      (g := fun y ↦ ENNReal.ofReal |f y|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf_meas))
    simp_rw [hω_norm]
    exact hocc.symm ▸ hfin_G
  have hω_slice_eq : ∀ ω, (∫ t, F (ω, t) ∂μT) =
      ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω}, f (stablePathEval d 2 t ω) := by
    intro ω
    have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} =
        {t : ℝ | ENNReal.ofReal t < τ ω} ∩ Ioi 0 := by
      ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hset, ← Measure.restrict_restrict
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      ← integral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases h : ENNReal.ofReal t < τ ω <;> simp [F, h]
  have hae_ω : ∀ᵐ ω ∂μ, IntegrableOn (fun t ↦ f (stablePathEval d 2 t ω))
      {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} volume := by
    filter_upwards [(integrable_prod_iff hF_m.aestronglyMeasurable).mp hF_int |>.1] with ω hω
    have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} =
        {t : ℝ | ENNReal.ofReal t < τ ω} ∩ Ioi 0 := by
      ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [IntegrableOn, hset, ← Measure.restrict_restrict
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    change Integrable (fun t ↦ f (stablePathEval d 2 t ω))
      (μT.restrict {t : ℝ | ENNReal.ofReal t < τ ω})
    exact (integrable_indicator_iff
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).mp
      (hω.congr (ae_of_all _ fun t ↦ by by_cases h : ENNReal.ofReal t < τ ω <;> simp [F, h]))
  have hint_outer : Integrable
      (fun ω ↦ ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω},
        f (stablePathEval d 2 t ω)) μ := by
    simpa only [hω_slice_eq] using hF_int.integral_prod_left
  refine ⟨hae_ω, hint_outer, ?_⟩
  let H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ stableKilledKernel d 2 D q.1 x q.2 * f q.2
  have hH_m : Measurable H :=
    ((measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (hf_meas.comp measurable_snd)
  have hH_int : Integrable H (μT.prod μD) := by
    refine ⟨hH_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hH_m.eNorm.aemeasurable]
    have heq_y : ∀ y,
        (∫⁻ t, ‖H (t, y)‖ₑ ∂μT) =
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y)) *
            ENNReal.ofReal |f y| := by
      intro y
      have hn : ∀ t, ‖H (t, y)‖ₑ =
          ENNReal.ofReal (stableKilledKernel d 2 D t x y) * ENNReal.ofReal |f y| := fun t ↦ by
        dsimp only [H]
        rw [Real.eNorm_eq_ofReal_abs, abs_mul,
          abs_of_nonneg (stableKilledKernel_nonneg zero_lt_two le_rfl D t x y),
          ENNReal.ofReal_mul (stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)]
      simp_rw [hn]
      have hm_t : Measurable (fun t : ℝ ↦ ENNReal.ofReal (stableKilledKernel d 2 D t x y)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_stableKilledKernel zero_lt_two le_rfl hD).comp
            (measurable_id.prodMk (measurable_const (a := (x, y)))))
      exact lintegral_mul_const (ENNReal.ofReal |f y|) hm_t
    simp_rw [heq_y]
    exact hfin_G
  have hslice_eq_t : ∀ᵐ t ∂μT, (∫ ω, F (ω, t) ∂μ) = ∫ y, H (t, y) ∂μD := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hmap := killed_eval_map_eq_withDensity hD ht0 x
    have hdens : Measurable (fun y ↦ ENNReal.ofReal (stableKilledKernel d 2 D t x y)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_stableKilledKernel_right zero_lt_two le_rfl hD ht0 x)
    have h1 : (∫ ω, F (ω, t) ∂μ) =
        ∫ ω in {ω' | ENNReal.ofReal t < τ ω'}, f (stablePathEval d 2 t ω) ∂μ := by
      have hFun : (fun ω ↦ F (ω, t)) =
          {ω' | ENNReal.ofReal t < τ ω'}.indicator (fun ω ↦ f (stablePathEval d 2 t ω)) := rfl
      rw [hFun]
      exact integral_indicator (measurableSet_lt measurable_const hτ_m)
    rw [h1, ← integral_map (measurable_stablePathEval d 2 t).aemeasurable
      hf_meas.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul hdens
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [H]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)]
  calc ∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω},
          f (stablePathEval d 2 t ω)) ∂μ
      = ∫ ω, (∫ t, F (ω, t) ∂μT) ∂μ := by simp_rw [hω_slice_eq]
    _ = ∫ t, (∫ ω, F (ω, t) ∂μ) ∂μT := integral_integral_swap hF_int
    _ = ∫ t, (∫ y, H (t, y) ∂μD) ∂μT := integral_congr_ae hslice_eq_t
    _ = ∫ y, (∫ t, H (t, y) ∂μT) ∂μD := integral_integral_swap hH_int
    _ = brownianGreenPotential d D f x := by
        rw [brownianGreenPotential_apply]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [H, μT]
        exact integral_mul_const (f y) (fun t ↦ stableKilledKernel d 2 D t x y)

/-- Signed Bochner occupation-time identity on any open set $D \subseteq \mathbb{R}^d$ in transient
dimensions $d \ge 3$: whenever $y \mapsto G_D(x, y) f(y)$ is integrable on $D$,
$\mathbb{E}^x\bigl[\int_{\{0 < t : t < \tau_D\}} f(X_t)\,\mathrm{d}t\bigr] = (G_D f)(x)$. -/
theorem integral_occupation_eq_brownianGreenPotential_unbounded {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hint : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * f y) D volume) :
    (∀ᵐ ω ∂(stablePathMeasure d 2 x),
        IntegrableOn (fun t ↦ f (stablePathEval d 2 t ω))
          {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω} volume) ∧
      Integrable
        (fun ω ↦ ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
          f (stablePathEval d 2 t ω))
        (stablePathMeasure d 2 x) ∧
      (∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
          f (stablePathEval d 2 t ω)) ∂(stablePathMeasure d 2 x)) =
        brownianGreenPotential d D f x :=
  occupation_bochner_core hD x hf_meas
    (lintegral_killedKernel_eq_ofReal_greenFunction_ae_of_three_le hd hD x) hint

/-- Bochner occupation-time identity on bounded open sets $D \subseteq \mathbb{R}^d$ in every
dimension $d \ge 1$: for any Borel measurable $f \colon \mathbb{R}^d \to \mathbb{R}$ such that
$y \mapsto G_D(x, y) f(y)$ is integrable on $D$, $t \mapsto f(X_t(\omega))$ is almost surely
integrable on $(0, \tau_D(\omega))$ and
$\mathbb{E}^x\bigl[\int_0^{\tau_D} f(X_t)\,\mathrm{d}t\bigr] = (G_D f)(x)$. -/
theorem integral_occupation_eq_brownianGreenPotential {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hint : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * f y) D volume) :
    (∀ᵐ ω ∂(stablePathMeasure d 2 x),
        IntegrableOn (fun t ↦ f (stablePathEval d 2 t ω))
          (Ioo 0 (stableExitTime d 2 D ω).toReal) volume) ∧
      Integrable
        (fun ω ↦ ∫ t in Ioo 0 (stableExitTime d 2 D ω).toReal,
          f (stablePathEval d 2 t ω))
        (stablePathMeasure d 2 x) ∧
      (∫ ω, (∫ t in Ioo 0 (stableExitTime d 2 D ω).toReal,
          f (stablePathEval d 2 t ω)) ∂(stablePathMeasure d 2 x)) =
        brownianGreenPotential d D f x := by
  obtain ⟨hae_int, hint_ω, heq⟩ := occupation_bochner_core hD x hf_meas
    (lintegral_killedKernel_eq_ofReal_greenFunction_ae_of_isBounded hd hD hbdd x) hint
  have hfin_ae := stableExitTime_lt_top_ae hd zero_lt_two le_rfl hD hbdd x
  have hset_eq : ∀ {ω : StablePathSpace d}, stableExitTime d 2 D ω < ⊤ →
      {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω} =
        Ioo 0 (stableExitTime d 2 D ω).toReal := by
    intro ω hlt
    ext t
    simp only [Set.mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨ht, h1⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, h1⟩ ↦ ⟨ht, ?_⟩⟩
    · have h2 := ENNReal.toReal_strict_mono hlt.ne h1
      rwa [ENNReal.toReal_ofReal ht.le] at h2
    · rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht h1)).mpr h1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae_int, hfin_ae] with ω hω hlt
    rwa [← hset_eq hlt]
  · refine hint_ω.congr ?_
    filter_upwards [hfin_ae] with ω hlt
    rw [hset_eq hlt]
  · rw [← heq]
    refine integral_congr_ae ?_
    filter_upwards [hfin_ae] with ω hlt
    rw [hset_eq hlt]

/-- On every bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), $y \mapsto G_D(x, y)$ is
Lebesgue integrable over $D$. -/
theorem integrableOn_brownianGreenFunction_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ brownianGreenFunction d D x y) D volume := by
  refine ⟨(measurable_brownianGreenFunction_right d D x).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hae : (fun y ↦ ‖brownianGreenFunction d D x y‖ₑ) =ᵐ[volume.restrict D]
      fun y ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y) := by
    filter_upwards [lintegral_killedKernel_eq_ofReal_greenFunction_ae_of_isBounded hd hD hbdd x]
      with y hy
    rw [Real.eNorm_eq_ofReal (brownianGreenFunction_nonneg d D x y), ← hy]
  rw [lintegral_congr_ae hae]
  have hocc := lintegral_occupation_eq_green hD x (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_time_until_eq_self] at hocc
  rw [← hocc]
  exact lintegral_stableExitTime_lt_top hd hD hbdd x

/-- Constant-$1$ specialization of the occupation-time identity on bounded open sets ($d \ge 1$):
$(G_D 1)(x) = \mathbb{E}^x[\tau_D]$. -/
theorem brownianGreenPotential_one_eq_integral_exitTime {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) :
    brownianGreenPotential d D 1 x =
      ∫ ω, (stableExitTime d 2 D ω).toReal ∂(stablePathMeasure d 2 x) := by
  have hint1 : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * (1 : ℝ)) D volume := by
    simpa only [mul_one] using integrableOn_brownianGreenFunction_of_isBounded hd hD hbdd x
  obtain ⟨_, _, heq⟩ :=
    integral_occupation_eq_brownianGreenPotential hd hD hbdd x (f := 1) measurable_const hint1
  rw [← heq]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [Real.volume_real_Ioo_of_le ENNReal.toReal_nonneg]

end OccupationTime


end ProbabilityTheory

end
