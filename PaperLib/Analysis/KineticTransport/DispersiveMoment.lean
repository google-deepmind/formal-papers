/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dispersive Kinetic Moments, Spatial Density Bounds, and Translated Moment Interpolation

General-$d$ ($d \ge 1$) translated kinetic moments $M_k(\tau)[f] = \iint \|x - \tau v\|^k
f(x, v)\,dv\,dx$ on `EuclideanSpace ℝ (Fin d)`: free-transport shear and mass conservation,
dispersive spatial density bounds in $L^\infty$ and $L^{(d+k)/d}$, combined dispersive Newtonian
field-decay exponents, Hölder moment interpolation, and non-vacuity and sharpness witnesses.

## Main declarations

- **Moments & shear**: `freeTransportEquiv`, `measurePreserving_freeTransportEquiv`,
  `integral_prod_shift_eq`, `integral_integral_shift_eq`, `translatedDensityMoment`,
  `translatedMoment`, `translatedMoment_zero_eq`, `translatedMoment_eq_integral_prod`,
  `translatedMoment_eq_integral_swap`, `translatedMoment_eq_integral_shift`.
- **Dispersive bounds**: `dispersiveDensityConst`, `integral_le_dispersiveDensityConst_mul`,
  `density_le_dispersiveDensityConst_mul`, `integrableOn_density_rpow_of_translatedMoment`,
  `setIntegral_density_rpow_le_of_translatedMoment`, `integral_density_rpow_le_of_translatedMoment`,
  `eLpNorm_density_le_of_translatedMoment`, `eLpNorm_density_le_of_translatedMoment_univ`,
  `dispersiveField_interp_exponents`.
- **Interpolation**: `translatedDensityMoment_interp_le`, `translatedMoment_interp_le`,
  `integrable_translatedDensityMoment_of_interp`, `translatedMoment_interp_le_of_prod`,
  `translatedMoment_interp_zero_zero`.
- **Witnesses**: `unitBall_dispersiveMoment_witness`, `ball_dispersiveDensity_scaling`,
  `not_dispersiveDensity_of_dim_zero`, `not_dispersiveDensity_of_tau_zero`,
  `not_dispersiveDensity_of_unbounded`, `not_translatedMoment_interp_of_p_q_zero`.

## References

* Stephen Pankavich, *Scattering and Asymptotic Behavior of Solutions to the Vlasov-Poisson
  System in High Dimension*, arXiv:2201.09464 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace KineticTransport

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Free-transport shear equivalence and translated kinetic moments -/

section FreeTransportAndMoments

/-- Free-transport phase-space shear equivalence $(x, v) \mapsto (x + \tau v, v)$ on
$\mathbb{R}^d \times \mathbb{R}^d$, with inverse $(x, v) \mapsto (x - \tau v, v)$. -/
def freeTransportEquiv (d : ℕ) (τ : ℝ) : Ed(d) × Ed(d) ≃ᵐ Ed(d) × Ed(d) where
  toFun p := (p.1 + τ • p.2, p.2)
  invFun p := (p.1 - τ • p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by change Measurable (fun p : Ed(d) × Ed(d) ↦ (p.1 + τ • p.2, p.2)); fun_prop
  measurable_invFun := by change Measurable (fun p : Ed(d) × Ed(d) ↦ (p.1 - τ • p.2, p.2)); fun_prop

@[simp] lemma freeTransportEquiv_apply (d : ℕ) (τ : ℝ) (p : Ed(d) × Ed(d)) :
    freeTransportEquiv d τ p = (p.1 + τ • p.2, p.2) := rfl

@[simp] lemma freeTransportEquiv_symm_apply (d : ℕ) (τ : ℝ) (p : Ed(d) × Ed(d)) :
    (freeTransportEquiv d τ).symm p = (p.1 - τ • p.2, p.2) := rfl

@[simp] lemma freeTransportEquiv_zero (d : ℕ) :
    freeTransportEquiv d 0 = MeasurableEquiv.refl _ := by ext p <;> simp

lemma freeTransportEquiv_trans (d : ℕ) (τ₁ τ₂ : ℝ) :
    (freeTransportEquiv d τ₁).trans (freeTransportEquiv d τ₂) = freeTransportEquiv d (τ₁ + τ₂) := by
  ext p <;> simp [add_smul, add_assoc]

/-- The free-transport shear $(x, v) \mapsto (x + \tau v, v)$ preserves Lebesgue product measure. -/
theorem measurePreserving_freeTransportEquiv (d : ℕ) (τ : ℝ) :
    MeasurePreserving (freeTransportEquiv d τ) volume volume := by
  rw [Measure.volume_eq_prod]
  have hskew : MeasurePreserving (fun p : Ed(d) × Ed(d) ↦ (p.1, p.2 + τ • p.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume) (by fun_prop)
      (Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (τ • v)).map_eq)
  exact Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap)

/-- Unconditional product-integral invariance under free-transport shear. -/
theorem integral_prod_shift_eq (d : ℕ) (τ : ℝ) (f : Ed(d) → Ed(d) → ℝ) :
    (∫ p : Ed(d) × Ed(d), f (p.1 + τ • p.2) p.2) = ∫ p : Ed(d) × Ed(d), f p.1 p.2 :=
  (measurePreserving_freeTransportEquiv d τ).integral_comp' (fun p : Ed(d) × Ed(d) ↦ f p.1 p.2)

/-- **Velocity-space total mass conservation under free transport / shear**: for
$f \in L^1(\mathbb{R}^d \times \mathbb{R}^d)$, $\iint f(x + \tau v, v)\,dv\,dx =
\iint f(x, v)\,dv\,dx$. -/
theorem integral_integral_shift_eq {d : ℕ} (τ : ℝ) {f : Ed(d) → Ed(d) → ℝ}
    (hf_int : Integrable (Function.uncurry f) volume) :
    (∫ x : Ed(d), ∫ v : Ed(d), f (x + τ • v) v) = ∫ x : Ed(d), ∫ v : Ed(d), f x v := by
  have hf_s : Integrable (fun p : Ed(d) × Ed(d) ↦ f (p.1 + τ • p.2) p.2) volume :=
    ((measurePreserving_freeTransportEquiv d τ).integrable_comp_emb
      (freeTransportEquiv d τ).measurableEmbedding).mpr hf_int
  have h1 : (∫ x, ∫ v, f (x + τ • v) v) = ∫ p : Ed(d) × Ed(d), f (p.1 + τ • p.2) p.2 := by
    rw [Measure.volume_eq_prod] at hf_s ⊢; exact (integral_prod _ hf_s).symm
  have h2 : (∫ x, ∫ v, f x v) = ∫ p : Ed(d) × Ed(d), f p.1 p.2 := by
    rw [Measure.volume_eq_prod] at hf_int ⊢; exact (integral_prod _ hf_int).symm
  rw [h1, h2]; exact integral_prod_shift_eq d τ f

/-- Pointwise translated velocity moment $m_k(\tau, x) = \int_{\mathbb{R}^d} \|x - \tau v\|^k
f(x, v)\,dv$ of order $k \in \mathbb{R}$ at shift $\tau \in \mathbb{R}$ and $x \in \mathbb{R}^d$. -/
def translatedDensityMoment (d : ℕ) (τ k : ℝ) (f : Ed(d) → Ed(d) → ℝ) (x : Ed(d)) : ℝ :=
  ∫ v : Ed(d), ‖x - τ • v‖ ^ k * f x v

/-- Unfolding lemma for `translatedDensityMoment`. -/
theorem translatedDensityMoment_def (d : ℕ) (τ k : ℝ) (f : Ed(d) → Ed(d) → ℝ) (x : Ed(d)) :
    translatedDensityMoment d τ k f x = ∫ v : Ed(d), ‖x - τ • v‖ ^ k * f x v := rfl

@[simp, grind =] lemma translatedDensityMoment_zero_fun (d : ℕ) (τ k : ℝ) (x : Ed(d)) :
    translatedDensityMoment d τ k (fun _ _ ↦ 0) x = 0 := by simp [translatedDensityMoment_def]

@[simp] lemma translatedDensityMoment_rpow_zero (d : ℕ) (τ : ℝ) (f : Ed(d) → Ed(d) → ℝ) (x) :
    translatedDensityMoment d τ 0 f x = ∫ v : Ed(d), f x v := by simp [translatedDensityMoment_def]

lemma translatedDensityMoment_zero_tau (d : ℕ) (k : ℝ) (f : Ed(d) → Ed(d) → ℝ) (x : Ed(d)) :
    translatedDensityMoment d 0 k f x = ‖x‖ ^ k * ∫ v : Ed(d), f x v := by
  simp [translatedDensityMoment_def, integral_const_mul]

lemma translatedDensityMoment_nonneg {d : ℕ} {τ k : ℝ} {f : Ed(d) → Ed(d) → ℝ} {x : Ed(d)}
    (hf : ∀ v, 0 ≤ f x v) : 0 ≤ translatedDensityMoment d τ k f x :=
  integral_nonneg fun v ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) (hf v)

lemma translatedDensityMoment_const_mul (d : ℕ) (τ k c : ℝ) (f : Ed(d) → Ed(d) → ℝ) (x : Ed(d)) :
    translatedDensityMoment d τ k (fun y v ↦ c * f y v) x = c * translatedDensityMoment d τ k f x :=
  by simp only [translatedDensityMoment_def, mul_left_comm _ c]; exact integral_const_mul c _

lemma translatedDensityMoment_mul_const (d : ℕ) (τ k c : ℝ) (f : Ed(d) → Ed(d) → ℝ) (x : Ed(d)) :
    translatedDensityMoment d τ k (fun y v ↦ f y v * c) x = translatedDensityMoment d τ k f x * c :=
  by simp only [translatedDensityMoment_def, ← mul_assoc]; exact integral_mul_const c _

lemma translatedDensityMoment_add {d : ℕ} {τ k : ℝ} {f g : Ed(d) → Ed(d) → ℝ} {x : Ed(d)}
    (hf : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hg : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * g x v) volume) :
    translatedDensityMoment d τ k (fun y v ↦ f y v + g y v) x =
      translatedDensityMoment d τ k f x + translatedDensityMoment d τ k g x := by
  simp only [translatedDensityMoment_def, mul_add]; exact integral_add hf hg

lemma translatedDensityMoment_mono {d : ℕ} {τ k : ℝ} {f g : Ed(d) → Ed(d) → ℝ} {x : Ed(d)}
    (hf : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hg : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * g x v) volume) (hle : ∀ v, f x v ≤ g x v) :
    translatedDensityMoment d τ k f x ≤ translatedDensityMoment d τ k g x :=
  integral_mono hf hg fun v ↦ mul_le_mul_of_nonneg_left (hle v) (Real.rpow_nonneg (norm_nonneg _) k)

lemma aestronglyMeasurable_translatedDensityMoment_of_prod {d : ℕ} {τ k : ℝ} {f : Ed(d) → Ed(d) → ℝ}
    (hf : AEStronglyMeasurable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - τ • p.2‖ ^ k * f p.1 p.2) volume) :
    AEStronglyMeasurable (translatedDensityMoment d τ k f) volume := by
  rw [Measure.volume_eq_prod] at hf; exact hf.integral_prod_right'

/-- Total translated kinetic moment $M_k(\tau)[f] = \int_{\mathbb{R}^d} m_k(\tau, x)\,dx$. -/
def translatedMoment (d : ℕ) (τ k : ℝ) (f : Ed(d) → Ed(d) → ℝ) : ℝ :=
  ∫ x : Ed(d), translatedDensityMoment d τ k f x

/-- Unfolding lemma for `translatedMoment`. -/
theorem translatedMoment_def (d : ℕ) (τ k : ℝ) (f : Ed(d) → Ed(d) → ℝ) :
    translatedMoment d τ k f = ∫ x : Ed(d), translatedDensityMoment d τ k f x := rfl

@[simp, grind =] lemma translatedMoment_zero_fun (d : ℕ) (τ k : ℝ) :
    translatedMoment d τ k (fun _ _ ↦ 0) = 0 := by simp [translatedMoment_def]

@[simp] lemma translatedMoment_rpow_zero (d : ℕ) (τ : ℝ) (f : Ed(d) → Ed(d) → ℝ) :
    translatedMoment d τ 0 f = ∫ x : Ed(d), ∫ v : Ed(d), f x v := by simp [translatedMoment_def]

/-- At $\tau = 0$, `translatedMoment` reduces to $\int \|x\|^k (\int f(x, v)\,dv)\,dx$. -/
theorem translatedMoment_zero_eq (d : ℕ) (k : ℝ) (f : Ed(d) → Ed(d) → ℝ) :
    translatedMoment d 0 k f = ∫ x : Ed(d), ‖x‖ ^ k * ∫ v : Ed(d), f x v := by
  simp [translatedMoment_def, translatedDensityMoment_zero_tau]

lemma translatedMoment_nonneg {d : ℕ} {τ k : ℝ} {f : Ed(d) → Ed(d) → ℝ} (hf : ∀ x v, 0 ≤ f x v) :
    0 ≤ translatedMoment d τ k f := integral_nonneg fun x ↦ translatedDensityMoment_nonneg (hf x)

lemma translatedMoment_const_mul (d : ℕ) (τ k c : ℝ) (f : Ed(d) → Ed(d) → ℝ) :
    translatedMoment d τ k (fun x v ↦ c * f x v) = c * translatedMoment d τ k f := by
  simp only [translatedMoment_def, translatedDensityMoment_const_mul]; exact integral_const_mul c _

lemma translatedMoment_add {d : ℕ} {τ k : ℝ} {f g : Ed(d) → Ed(d) → ℝ}
    (hf_v : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hg_v : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * g x v) volume)
    (hf_x : Integrable (translatedDensityMoment d τ k f) volume)
    (hg_x : Integrable (translatedDensityMoment d τ k g) volume) :
    translatedMoment d τ k (fun x v ↦ f x v + g x v) =
      translatedMoment d τ k f + translatedMoment d τ k g := by
  rw [translatedMoment_def, funext fun x ↦ translatedDensityMoment_add (hf_v x) (hg_v x)]
  exact integral_add hf_x hg_x

lemma translatedMoment_mono {d : ℕ} {τ k : ℝ} {f g : Ed(d) → Ed(d) → ℝ}
    (hf_v : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hg_v : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * g x v) volume)
    (hf_x : Integrable (translatedDensityMoment d τ k f) volume)
    (hg_x : Integrable (translatedDensityMoment d τ k g) volume) (hle : ∀ x v, f x v ≤ g x v) :
    translatedMoment d τ k f ≤ translatedMoment d τ k g :=
  integral_mono hf_x hg_x fun x ↦ translatedDensityMoment_mono (hf_v x) (hg_v x) (hle x)

/-- Fubini equivalence between `translatedMoment` and the phase-space product integral. -/
theorem translatedMoment_eq_integral_prod {d : ℕ} (τ k : ℝ) {f : Ed(d) → Ed(d) → ℝ}
    (hf_int : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - τ • p.2‖ ^ k * f p.1 p.2) volume) :
    translatedMoment d τ k f = ∫ p : Ed(d) × Ed(d), ‖p.1 - τ • p.2‖ ^ k * f p.1 p.2 := by
  rw [Measure.volume_eq_prod] at hf_int ⊢; exact (integral_prod _ hf_int).symm

/-- Fubini order swap for `translatedMoment`. -/
theorem translatedMoment_eq_integral_swap {d : ℕ} (τ k : ℝ) {f : Ed(d) → Ed(d) → ℝ}
    (hf_int : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - τ • p.2‖ ^ k * f p.1 p.2) volume) :
    translatedMoment d τ k f = ∫ v : Ed(d), ∫ x : Ed(d), ‖x - τ • v‖ ^ k * f x v := by
  rw [translatedMoment_eq_integral_prod τ k hf_int]; rw [Measure.volume_eq_prod] at hf_int ⊢
  exact integral_prod_symm _ hf_int

/-- Change of variables $y = x - \tau v$ in `translatedMoment`:
$M_k(\tau)[f] = \int_{\mathbb{R}^d} \|y\|^k (\int_{\mathbb{R}^d} f(y + \tau v, v)\,dv)\,dy$. -/
theorem translatedMoment_eq_integral_shift {d : ℕ} (τ k : ℝ) {f : Ed(d) → Ed(d) → ℝ}
    (hf_int : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - τ • p.2‖ ^ k * f p.1 p.2) volume) :
    translatedMoment d τ k f = ∫ y : Ed(d), ‖y‖ ^ k * ∫ v : Ed(d), f (y + τ • v) v := by
  have he := measurePreserving_freeTransportEquiv d τ
  have hf_s : Integrable (fun q : Ed(d) × Ed(d) ↦ ‖q.1‖ ^ k * f (q.1 + τ • q.2) q.2) volume := by
    simpa [Function.comp_def] using
      (he.integrable_comp_emb (freeTransportEquiv d τ).measurableEmbedding).mpr hf_int
  rw [translatedMoment_eq_integral_prod τ k hf_int,
    ← he.integral_comp' (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - τ • p.2‖ ^ k * f p.1 p.2)]
  simp only [freeTransportEquiv_apply, add_sub_cancel_right]
  rw [Measure.volume_eq_prod] at hf_s ⊢; rw [integral_prod _ hf_s]; dsimp only
  exact integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul _ _)

end FreeTransportAndMoments

/-! ### 2. Dispersive spatial density bounds -/

section DispersiveDensity

/-- Explicit dispersive density interpolation constant $\omega_d + 1$ on $\mathbb{R}^d$. -/
def dispersiveDensityConst (d : ℕ) : ℝ := (volume : Measure (Ed(d))).real (ball 0 1) + 1

/-- Definitional formula for `dispersiveDensityConst`. -/
theorem dispersiveDensityConst_def (d : ℕ) :
    dispersiveDensityConst d = (volume : Measure (Ed(d))).real (ball 0 1) + 1 := rfl

lemma one_le_dispersiveDensityConst (d : ℕ) : 1 ≤ dispersiveDensityConst d := by
  rw [dispersiveDensityConst_def]
  linarith [measureReal_nonneg (μ := (volume : Measure (Ed(d)))) (s := ball (0 : Ed(d)) 1)]

lemma one_lt_dispersiveDensityConst {d : ℕ} (hd : 1 ≤ d) : 1 < dispersiveDensityConst d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpos : 0 < (volume : Measure (Ed(d))).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [dispersiveDensityConst_def]; linarith

lemma dispersiveDensityConst_pos (d : ℕ) : 0 < dispersiveDensityConst d :=
  zero_lt_one.trans_le (one_le_dispersiveDensityConst d)

/-- Closed-form Gamma expression for `dispersiveDensityConst d` when $d \ge 1$. -/
theorem dispersiveDensityConst_eq {d : ℕ} (hd : 1 ≤ d) :
    dispersiveDensityConst d = Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) + 1 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [dispersiveDensityConst_def, measureReal_def, EuclideanSpace.volume_ball (Fin d) 0 1,
    Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal]; positivity

private lemma norm_sub_smul_eq {d : ℕ} (τ : ℝ) (hτ : 0 < τ) (x v : Ed(d)) :
    ‖x - τ • v‖ = τ * ‖τ⁻¹ • x - v‖ := by
  rw [show x - τ • v = τ • (τ⁻¹ • x - v) by rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ.ne',
    one_smul], norm_smul, Real.norm_of_nonneg hτ.le]

private lemma integrable_of_dispersive_moment {d : ℕ} {τ k F : ℝ} (hτ : 0 < τ) (hk : 0 ≤ k)
    (x : Ed(d)) {g : Ed(d) → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_le : ∀ v, g v ≤ F) (hg_int : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * g v) volume) :
    Integrable g volume := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simpa only [Real.rpow_zero, one_mul] using hg_int
  set c : Ed(d) := τ⁻¹ • x
  have hball : IntegrableOn g (ball c (1 / τ)) volume :=
    (integrableOn_const (C := F) (s := ball c (1 / τ)) measure_ball_lt_top.ne).mono'
      hg_meas.restrict (Eventually.of_forall fun v ↦ (Real.norm_of_nonneg (hg_nn v)).trans_le
        (hg_le v))
  have hcompl : IntegrableOn g (ball c (1 / τ))ᶜ volume :=
    hg_int.integrableOn.mono' hg_meas.restrict ((ae_restrict_mem measurableSet_ball.compl).mono
      fun v hv ↦ by
        have hge : 1 / τ ≤ ‖v - c‖ := by simpa [mem_compl_iff, mem_ball, dist_eq_norm] using hv
        have hnorm : 1 ≤ ‖x - τ • v‖ := by
          rw [norm_sub_smul_eq τ hτ x v, norm_sub_rev c v]
          exact (mul_one_div_cancel hτ.ne').symm ▸ mul_le_mul_of_nonneg_left hge hτ.le
        rw [Real.norm_of_nonneg (hg_nn v)]
        exact le_mul_of_one_le_left (hg_nn v) (Real.one_le_rpow hnorm hk_pos.le))
  rw [← integrableOn_univ, ← union_compl_self (ball c (1 / τ))]; exact hball.union hcompl

private lemma dispersive_split_identities {d : ℕ} (hd : 1 ≤ d) {τ k F m : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hF : 0 < F) (hm : 0 < m) :
    let R := (τ ^ (d : ℝ) * (m / F)) ^ (1 / ((d : ℝ) + k))
    0 < R ∧ F * (R / τ) ^ d = F ^ (k / ((d : ℝ) + k)) *
      τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) * m ^ ((d : ℝ) / ((d : ℝ) + k)) ∧
    R ^ (-k) * m = F * (R / τ) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hdk : 0 < (d : ℝ) + k := (by linarith)
  set R := (τ ^ (d : ℝ) * (m / F)) ^ (1 / ((d : ℝ) + k))
  have hbase : 0 < τ ^ (d : ℝ) * (m / F) := (by positivity); have hR_pos : 0 < R := by positivity
  have hF_term : F * (R / τ) ^ d = F ^ (k / ((d : ℝ) + k)) *
      τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) * m ^ ((d : ℝ) / ((d : ℝ) + k)) := by
    rw [div_pow, ← Real.rpow_natCast R d, ← Real.rpow_natCast τ d, ← Real.rpow_mul hbase.le,
      one_div_mul_eq_div, Real.mul_rpow (Real.rpow_nonneg hτ.le _) (div_nonneg hm.le hF.le),
      Real.div_rpow hm.le hF.le, ← Real.rpow_mul hτ.le]
    have hF1 : F / F ^ ((d : ℝ) / ((d : ℝ) + k)) = F ^ (k / ((d : ℝ) + k)) := by
      nth_rw 1 [← Real.rpow_one F]; rw [← Real.rpow_sub hF]; congr 1; field_simp [hdk.ne']; ring
    have hτ1 : τ ^ ((d : ℝ) * ((d : ℝ) / ((d : ℝ) + k))) / τ ^ (d : ℝ) =
        τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) := by
      rw [← Real.rpow_sub hτ]; congr 1; field_simp [hdk.ne']; ring
    rw [← hF1, ← hτ1]; ring
  have hm_term : R ^ (-k) * m = F * (R / τ) ^ d := by
    have hR_pow : R ^ ((d : ℝ) + k) = τ ^ (d : ℝ) * (m / F) := by
      rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hdk.ne', Real.rpow_one]
    have hm_eq : m = F * R ^ ((d : ℝ) + k) / τ ^ (d : ℝ) := by
      rw [hR_pow]; field_simp [hF.ne', (Real.rpow_pos_of_pos hτ (d : ℝ)).ne']
    rw [hm_eq, div_pow, ← Real.rpow_natCast R d, ← Real.rpow_natCast τ d,
      show R ^ (-k) * (F * R ^ ((d : ℝ) + k) / τ ^ (d : ℝ)) =
        F * (R ^ (-k) * R ^ ((d : ℝ) + k)) / τ ^ (d : ℝ) by ring,
      ← Real.rpow_add hR_pos, show -k + ((d : ℝ) + k) = (d : ℝ) by ring, mul_div_assoc]
  exact ⟨hR_pos, hF_term, hm_term⟩

/-- **Pointwise velocity-space dispersive density estimate**: for $d \ge 1$, $\tau > 0$, $k \ge 0$,
$F > 0$, $x \in \mathbb{R}^d$, and $0 \le g \le F$ with $\|x - \tau v\|^k g \in L^1(\mathbb{R}^d)$,
$g \in L^1(\mathbb{R}^d)$ and $\int g \le (\omega_d + 1) F^{k/(d+k)} \tau^{-kd/(d+k)}
(\int \|x - \tau v\|^k g)^{d/(d+k)}$. -/
theorem integral_le_dispersiveDensityConst_mul {d : ℕ} (hd : 1 ≤ d) {τ k F : ℝ}
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) (x : Ed(d)) {g : Ed(d) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_nonneg : ∀ v, 0 ≤ g v) (hg_le : ∀ v, g v ≤ F)
    (hg_int : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * g v) volume) :
    Integrable g volume ∧ ∫ v : Ed(d), g v ≤ dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) *
      τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
      (∫ v : Ed(d), ‖x - τ • v‖ ^ k * g v) ^ ((d : ℝ) / ((d : ℝ) + k)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hg := integrable_of_dispersive_moment hτ hk x hg_meas hg_nonneg hg_le hg_int; refine ⟨hg, ?_⟩
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp only [Real.rpow_zero, one_mul, zero_div, zero_mul, neg_zero, add_zero,
      div_self hd_pos.ne', Real.rpow_one, mul_one]
    exact le_mul_of_one_le_left (integral_nonneg hg_nonneg) (one_le_dispersiveDensityConst d)
  set m := ∫ v : Ed(d), ‖x - τ • v‖ ^ k * g v
  have hm_nn : 0 ≤ m := integral_nonneg fun v ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) (hg_nonneg v)
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have h_ae := (integral_eq_zero_iff_of_nonneg (fun v ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) (hg_nonneg v)) hg_int).mp hm0.symm
    have hg_ae : g =ᵐ[volume] 0 := by
      filter_upwards [h_ae, compl_mem_ae_iff.mpr
        (measure_singleton (μ := (volume : Measure (Ed(d)))) (τ⁻¹ • x))] with v hv hne
      have hnv : 0 < ‖x - τ • v‖ := (norm_sub_smul_eq τ hτ x v).symm ▸
        mul_pos hτ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
      exact (mul_eq_zero.mp hv).resolve_left (Real.rpow_pos_of_pos hnv k).ne'
    rw [integral_congr_ae hg_ae]; simp only [Pi.zero_apply, integral_zero]
    have := dispersiveDensityConst_pos d; positivity
  obtain ⟨hR_pos, hF_term, hm_term⟩ := dispersive_split_identities hd hτ hk_pos hF hm_pos
  set R := (τ ^ (d : ℝ) * (m / F)) ^ (1 / ((d : ℝ) + k)); set c : Ed(d) := τ⁻¹ • x
  have hRτ : 0 < R / τ := div_pos hR_pos hτ
  have hball_le : ∫ v in ball c (R / τ), g v ≤
      (volume : Measure (Ed(d))).real (ball 0 1) * (F * (R / τ) ^ d) := by
    refine (setIntegral_mono_on hg.integrableOn
      (integrableOn_const (C := F) (s := ball c (R / τ)) measure_ball_lt_top.ne) measurableSet_ball
      fun v _ ↦ hg_le v).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul,
      (volume : Measure (Ed(d))).addHaar_real_ball_of_pos c hRτ, finrank_euclideanSpace_fin]; ring
  have hcompl_le : ∫ v in (ball c (R / τ))ᶜ, g v ≤ R ^ (-k) * m := by
    have hpt : ∀ v ∈ (ball c (R / τ))ᶜ, g v ≤ R ^ (-k) * (‖x - τ • v‖ ^ k * g v) := fun v hv ↦ by
      have hge : R / τ ≤ ‖v - c‖ := by simpa [mem_compl_iff, mem_ball, dist_eq_norm] using hv
      have hR_le : R ≤ ‖x - τ • v‖ := by
        rw [norm_sub_smul_eq τ hτ x v, norm_sub_rev c v]
        exact (mul_div_cancel₀ R hτ.ne').symm ▸ mul_le_mul_of_nonneg_left hge hτ.le
      rw [← mul_assoc]; refine le_mul_of_one_le_left (hg_nonneg v) ?_
      rw [Real.rpow_neg hR_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hR_pos k)]
      exact Real.rpow_le_rpow hR_pos.le hR_le hk_pos.le
    refine ((setIntegral_mono_on hg.integrableOn (hg_int.const_mul (R ^ (-k))).integrableOn
      measurableSet_ball.compl hpt).trans_eq (integral_const_mul _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hg_int (Eventually.of_forall fun v ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) (hg_nonneg v))) (Real.rpow_nonneg hR_pos.le _)
  rw [← integral_add_compl measurableSet_ball hg]
  exact (add_le_add hball_le hcompl_le).trans_eq
    (by rw [hm_term, hF_term, dispersiveDensityConst_def]; ring)

/-- **Pointwise spatial density dispersive bound**: for $d \ge 1$, $\tau > 0$, $k \ge 0$, $F > 0$,
and $0 \le f(x, v) \le F$, $\int f(x, v)\,dv \le (\omega_d + 1) F^{k/(d+k)} \tau^{-kd/(d+k)}
m_k(\tau, x)^{d/(d+k)}$. -/
theorem density_le_dispersiveDensityConst_mul {d : ℕ} (hd : 1 ≤ d) {τ k F : ℝ}
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) {f : Ed(d) → Ed(d) → ℝ} {x : Ed(d)}
    (hf_meas : AEStronglyMeasurable (f x) volume) (hf_nonneg : ∀ v, 0 ≤ f x v)
    (hf_le : ∀ v, f x v ≤ F) (hf_int : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume) :
    ∫ v : Ed(d), f x v ≤ dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) *
      τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
      translatedDensityMoment d τ k f x ^ ((d : ℝ) / ((d : ℝ) + k)) :=
  (integral_le_dispersiveDensityConst_mul hd hτ hk hF x hf_meas hf_nonneg hf_le hf_int).2

section SetBounds

variable {d : ℕ} {O : Set (Ed(d))} {τ k F : ℝ} {f : Ed(d) → Ed(d) → ℝ}

private lemma density_rpow_pointwise_le (hd : 1 ≤ d) (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F)
    (hf_meas : ∀ x ∈ O, AEStronglyMeasurable (f x) volume) (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v)
    (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume) {x : Ed(d)}
    (hx : x ∈ O) : (∫ v : Ed(d), f x v) ^ (((d : ℝ) + k) / d) ≤
      (dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) *
        τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k)))) ^ (((d : ℝ) + k) / d) *
        translatedDensityMoment d τ k f x := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hc := dispersiveDensityConst_pos d
  have hdk : 0 < (d : ℝ) + k := by linarith
  have hpt := density_le_dispersiveDensityConst_mul hd hτ hk hF (hf_meas x hx) (hf_nonneg x hx)
    (hf_le x hx) (hf_int_v x hx)
  have hm_nn := translatedDensityMoment_nonneg (τ := τ) (k := k) (hf_nonneg x hx)
  refine (Real.rpow_le_rpow (integral_nonneg (hf_nonneg x hx)) hpt
    (div_pos hdk hd_pos).le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm_nn _), ← Real.rpow_mul hm_nn,
    show ((d : ℝ) / ((d : ℝ) + k)) * (((d : ℝ) + k) / d) = 1 by field_simp [hd_pos.ne', hdk.ne'],
    Real.rpow_one]

/-- Integrability of $\rho(x)^{(d+k)/d}$ over a measurable spatial set $O \subseteq \mathbb{R}^d$
from integrability of the translated moment $m_k(\tau, x)$. -/
theorem integrableOn_density_rpow_of_translatedMoment (hd : 1 ≤ d) (hO : MeasurableSet O)
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) (hf_meas : ∀ x ∈ O, AEStronglyMeasurable (f x) volume)
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hρ_meas : AEStronglyMeasurable (fun x ↦ ∫ v : Ed(d), f x v) (volume.restrict O))
    (hm_int : IntegrableOn (translatedDensityMoment d τ k f) O volume) :
    IntegrableOn (fun x ↦ (∫ v : Ed(d), f x v) ^ (((d : ℝ) + k) / d)) O volume :=
  (hm_int.const_mul ((dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) *
      τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k)))) ^ (((d : ℝ) + k) / d))).mono'
    (Continuous.comp_aestronglyMeasurable
      (Real.continuous_rpow_const (div_pos (by positivity) (Nat.cast_pos.mpr hd)).le) hρ_meas)
    ((ae_restrict_mem hO).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg (hf_nonneg x hx)) _)]
      exact density_rpow_pointwise_le hd hτ hk hF hf_meas hf_nonneg hf_le hf_int_v hx)

/-- **Spatial $L^{(d+k)/d}(O)$ dispersive density bound** (Bochner set-integral form). -/
theorem setIntegral_density_rpow_le_of_translatedMoment (hd : 1 ≤ d) (hO : MeasurableSet O)
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) (hf_meas : ∀ x ∈ O, AEStronglyMeasurable (f x) volume)
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hρ_meas : AEStronglyMeasurable (fun x ↦ ∫ v : Ed(d), f x v) (volume.restrict O))
    (hm_int : IntegrableOn (translatedDensityMoment d τ k f) O volume) :
    (∫ x in O, (∫ v : Ed(d), f x v) ^ (((d : ℝ) + k) / d)) ^ ((d : ℝ) / ((d : ℝ) + k)) ≤
      dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) * τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
        (∫ x in O, translatedDensityMoment d τ k f x) ^ ((d : ℝ) / ((d : ℝ) + k)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hdk : 0 < (d : ℝ) + k := (by linarith)
  set p := ((d : ℝ) + k) / d; have hc := dispersiveDensityConst_pos d
  set A := dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) * τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k)))
  have hA_nn : 0 ≤ A := by positivity
  have hint_le : ∫ x in O, (∫ v : Ed(d), f x v) ^ p ≤
      A ^ p * ∫ x in O, translatedDensityMoment d τ k f x :=
    (setIntegral_mono_on (integrableOn_density_rpow_of_translatedMoment hd hO hτ hk hF hf_meas
      hf_nonneg hf_le hf_int_v hρ_meas hm_int) (hm_int.const_mul (A ^ p)) hO fun x hx ↦
      density_rpow_pointwise_le hd hτ hk hF hf_meas hf_nonneg hf_le hf_int_v hx).trans_eq
      (integral_const_mul _ _)
  refine (Real.rpow_le_rpow (setIntegral_nonneg hO fun x hx ↦
    Real.rpow_nonneg (integral_nonneg (hf_nonneg x hx)) p) hint_le
    (div_pos hd_pos hdk).le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn p)
      (setIntegral_nonneg hO fun x hx ↦ translatedDensityMoment_nonneg (hf_nonneg x hx)),
    ← Real.rpow_mul hA_nn,
    show p * ((d : ℝ) / ((d : ℝ) + k)) = 1 by dsimp [p]; field_simp [hd_pos.ne', hdk.ne'],
    Real.rpow_one]

/-- **`eLpNorm` form of the spatial dispersive density bound** on `volume.restrict O`. -/
theorem eLpNorm_density_le_of_translatedMoment (hd : 1 ≤ d) (hO : MeasurableSet O)
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) (hf_meas : ∀ x ∈ O, AEStronglyMeasurable (f x) volume)
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hρ_meas : AEStronglyMeasurable (fun x ↦ ∫ v : Ed(d), f x v) (volume.restrict O))
    (hm_int : IntegrableOn (translatedDensityMoment d τ k f) O volume) :
    eLpNorm (fun x ↦ ∫ v : Ed(d), f x v) (ENNReal.ofReal (((d : ℝ) + k) / d)) (volume.restrict O) ≤
      ENNReal.ofReal (dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) *
        τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
        (∫ x in O, translatedDensityMoment d τ k f x) ^ ((d : ℝ) / ((d : ℝ) + k))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hdk : 0 < (d : ℝ) + k := (by linarith)
  set p := ((d : ℝ) + k) / d; have hp_pos : 0 < p := div_pos hdk hd_pos
  set ρ : Ed(d) → ℝ := fun x ↦ ∫ v : Ed(d), f x v
  have hρ_nn : ∀ᵐ x ∂(volume.restrict O), 0 ≤ ρ x :=
    (ae_restrict_mem hO).mono fun x hx ↦ integral_nonneg (hf_nonneg x hx)
  have hnorm_eq : (fun x ↦ ‖ρ x‖ ^ p) =ᵐ[volume.restrict O] (fun x ↦ (ρ x) ^ p) :=
    hρ_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx]
  have hlint : ∫⁻ x in O, ‖ρ x‖ₑ ^ p = ENNReal.ofReal (∫ x in O, (ρ x) ^ p) := by
    rw [← integral_congr_ae hnorm_eq, ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_density_rpow_of_translatedMoment hd hO hτ hk hF hf_meas hf_nonneg hf_le
        hf_int_v hρ_meas hm_int).congr hnorm_eq.symm)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun x ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
      Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hρ_meas, ENNReal.toReal_ofReal hp_pos.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg_of_ae (hρ_nn.mono fun _ hx ↦ Real.rpow_nonneg hx p)) (by positivity),
    show 1 / p = (d : ℝ) / ((d : ℝ) + k) by dsimp [p]; field_simp [hd_pos.ne', hdk.ne']]
  exact ENNReal.ofReal_le_ofReal (setIntegral_density_rpow_le_of_translatedMoment hd hO hτ hk hF
    hf_meas hf_nonneg hf_le hf_int_v hρ_meas hm_int)

end SetBounds

/-- **Whole-space $L^{(d+k)/d}(\mathbb{R}^d)$ dispersive density bound** (Bochner integral form). -/
theorem integral_density_rpow_le_of_translatedMoment {d : ℕ} (hd : 1 ≤ d) {τ k F : ℝ}
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) {f : Ed(d) → Ed(d) → ℝ}
    (hf_meas : ∀ x, AEStronglyMeasurable (f x) volume) (hf_nonneg : ∀ x v, 0 ≤ f x v)
    (hf_le : ∀ x v, f x v ≤ F) (hf_int_v : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hρ_meas : AEStronglyMeasurable (fun x ↦ ∫ v : Ed(d), f x v) volume)
    (hm_int : Integrable (translatedDensityMoment d τ k f) volume) :
    (∫ x : Ed(d), (∫ v : Ed(d), f x v) ^ (((d : ℝ) + k) / d)) ^ ((d : ℝ) / ((d : ℝ) + k)) ≤
      dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) * τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
        translatedMoment d τ k f ^ ((d : ℝ) / ((d : ℝ) + k)) := by
  simpa [translatedMoment_def] using setIntegral_density_rpow_le_of_translatedMoment hd
    MeasurableSet.univ hτ hk hF (fun x _ ↦ hf_meas x) (fun x _ ↦ hf_nonneg x) (fun x _ ↦ hf_le x)
    (fun x _ ↦ hf_int_v x) (by simpa using hρ_meas) (by simpa using hm_int)

/-- **Whole-space `eLpNorm` form of the dispersive density bound**:
$\|\rho\|_{L^{(d+k)/d}(\mathbb{R}^d)} \le (\omega_d + 1)\, F^{k/(d+k)}\,
\tau^{-kd/(d+k)} M_k(\tau)[f]^{d/(d+k)}$. -/
theorem eLpNorm_density_le_of_translatedMoment_univ {d : ℕ} (hd : 1 ≤ d) {τ k F : ℝ}
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) {f : Ed(d) → Ed(d) → ℝ}
    (hf_meas : ∀ x, AEStronglyMeasurable (f x) volume) (hf_nonneg : ∀ x v, 0 ≤ f x v)
    (hf_le : ∀ x v, f x v ≤ F) (hf_int_v : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume)
    (hρ_meas : AEStronglyMeasurable (fun x ↦ ∫ v : Ed(d), f x v) volume)
    (hm_int : Integrable (translatedDensityMoment d τ k f) volume) :
    eLpNorm (fun x ↦ ∫ v : Ed(d), f x v) (ENNReal.ofReal (((d : ℝ) + k) / d)) volume ≤
      ENNReal.ofReal (dispersiveDensityConst d * F ^ (k / ((d : ℝ) + k)) *
        τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
        translatedMoment d τ k f ^ ((d : ℝ) / ((d : ℝ) + k))) := by
  simpa [translatedMoment_def] using eLpNorm_density_le_of_translatedMoment hd MeasurableSet.univ
    hτ hk hF (fun x _ ↦ hf_meas x) (fun x _ ↦ hf_nonneg x) (fun x _ ↦ hf_le x)
    (fun x _ ↦ hf_int_v x) (by simpa using hρ_meas) (by simpa using hm_int)

/-- **Combined dispersive Newtonian field-decay exponents ($d \ge 4$, $k > d(d - 1)$)**: setting
$p = (d + 2)/d$ and $q = (d + k)/d$ gives $1 \le p < d < q$ and simplifies the $(L^p, L^q)$
Newtonian interpolation exponents of $M_2(\tau)$, $M_k(\tau)$, $F$, and $\tau$ to
$\frac{k - d(d - 1)}{d(k - 2)}$, $\frac{(d - 2)(d + 1)}{d(k - 2)}$, $\frac{d - 1}{d}$, and
$1 - d$. -/
theorem dispersiveField_interp_exponents {d : ℕ} (hd : 4 ≤ d) {k : ℝ}
    (hk : (d : ℝ) * ((d : ℝ) - 1) < k) :
    let p : ℝ := ((d : ℝ) + 2) / d; let q : ℝ := ((d : ℝ) + k) / d
    1 ≤ p ∧ p < d ∧ (d : ℝ) < q ∧
    p * (q - d) / (d * (q - p)) * ((d : ℝ) / ((d : ℝ) + 2)) =
      (k - (d : ℝ) * ((d : ℝ) - 1)) / ((d : ℝ) * (k - 2)) ∧
    q * (d - p) / (d * (q - p)) * ((d : ℝ) / ((d : ℝ) + k)) =
      ((d : ℝ) - 2) * ((d : ℝ) + 1) / ((d : ℝ) * (k - 2)) ∧
    p * (q - d) / (d * (q - p)) * (2 / ((d : ℝ) + 2)) +
      q * (d - p) / (d * (q - p)) * (k / ((d : ℝ) + k)) = ((d : ℝ) - 1) / d ∧
    p * (q - d) / (d * (q - p)) * (-(2 * (d : ℝ) / ((d : ℝ) + 2))) +
      q * (d - p) / (d * (q - p)) * (-(k * (d : ℝ) / ((d : ℝ) + k))) = 1 - (d : ℝ) := by
  intro p q; have hd4 : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := (by linarith); have hk2 : 0 < k - 2 := (by nlinarith)
  have hd2 : 0 < (d : ℝ) + 2 := (by linarith); have hdk : 0 < (d : ℝ) + k := (by linarith)
  have hqp : (d : ℝ) * (q - p) = k - 2 := by dsimp [p, q]; field_simp [hd_pos.ne']; ring
  refine ⟨(one_le_div hd_pos).mpr (by linarith), (div_lt_iff₀ hd_pos).mpr (by nlinarith),
    (lt_div_iff₀ hd_pos).mpr (by nlinarith), ?_, ?_, ?_, ?_⟩
  all_goals rw [hqp]; dsimp [p, q]; field_simp [hd_pos.ne', hk2.ne', hd2.ne', hdk.ne']; ring

end DispersiveDensity

/-! ### 3. Translated moment Hölder interpolation -/

section TranslatedMomentInterpolation

private lemma memLp_rpow_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {a : ℝ} (ha0 : 0 < a) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf_int : Integrable f μ) :
    MemLp (fun x ↦ f x ^ a) (ENNReal.ofReal (1 / a)) μ := by
  have hp_pos : 0 < 1 / a := div_pos zero_lt_one ha0
  refine (integrable_norm_rpow_iff (Continuous.comp_aestronglyMeasurable
      (Real.continuous_rpow_const ha0.le) hf_int.aestronglyMeasurable)
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp_pos.le]; exact hf_int.congr (hf_nn.mono fun x hx ↦ by
    dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg hx a), ← Real.rpow_mul hx,
      mul_one_div_cancel ha0.ne', Real.rpow_one])

private lemma integral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    Integrable (fun x ↦ f x ^ (1 - a) * g x ^ a) μ ∧
    ∫ x, f x ^ (1 - a) * g x ^ a ∂μ ≤ (∫ x, f x ∂μ) ^ (1 - a) * (∫ x, g x ∂μ) ^ a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have hmf := memLp_rpow_of_integrable h1a hf_nn hf_int
  have hinv : (1 / (1 - a))⁻¹ + (1 / a)⁻¹ = 1 := by rw [one_div, inv_inv, one_div, inv_inv]; ring
  have hconj : Real.HolderConjugate (1 / (1 - a)) (1 / a) :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div h1a]; linarith, hinv⟩
  have hmg := memLp_rpow_of_integrable ha0 hg_nn hg_int
  have : ENNReal.HolderTriple (.ofReal (1 / (1 - a))) (.ofReal (1 / a)) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (div_pos zero_lt_one h1a),
      ← ENNReal.ofReal_inv_of_pos (div_pos zero_lt_one ha0),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hinv, ENNReal.ofReal_one]⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
    hmf hmg
  have hc {h : α → ℝ} {b : ℝ} (hb : b ≠ 0) (hh : ∀ᵐ x ∂μ, 0 ≤ h x) :
      (∫ x, (h x ^ b) ^ (1 / b) ∂μ) = ∫ x, h x ∂μ :=
    integral_congr_ae (hh.mono fun x hx ↦ by
      dsimp only; rw [← Real.rpow_mul hx, mul_one_div_cancel hb, Real.rpow_one])
  rw [hc h1a.ne' hf_nn, hc ha0.ne' hg_nn, one_div_one_div, one_div_one_div] at hhold
  exact ⟨memLp_one_iff_integrable.mp (hmf.mul hmg), hhold⟩

private lemma rpow_interp_factor {r l p q y : ℝ} (hr : 0 ≤ r) (hpl : p ≤ l)
    (hp : 0 < p) (hq : 0 < q) (hy : 0 ≤ y) :
    r ^ l * y = (r ^ (l - p) * y) ^ (q / (p + q)) * (r ^ (l + q) * y) ^ (p / (p + q)) := by
  have hpq : 0 < p + q := add_pos hp hq
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [Real.zero_rpow (div_pos hq hpq).ne', Real.zero_rpow (div_pos hp hpq).ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hr _) hy_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hr _) hy_pos.le, ← Real.rpow_mul hr, ← Real.rpow_mul hr]
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hl : 0 < l := lt_of_lt_of_le hp hpl
    simp [Real.zero_rpow hl.ne', Real.zero_rpow (mul_pos (add_pos hl hq) (div_pos hp hpq)).ne']
  rw [mul_mul_mul_comm, ← Real.rpow_add hr_pos, ← Real.rpow_add hy_pos,
    show q / (p + q) + p / (p + q) = 1 by field_simp [hpq.ne']; ring, Real.rpow_one]
  congr 2; field_simp [hpq.ne']; ring

private lemma rpow_mul_interp_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w y : α → ℝ} {l p q : ℝ} (hp0 : 0 ≤ p) (hpl : p ≤ l) (hq0 : 0 ≤ q) (hpq : 0 < p + q)
    (hw : ∀ z, 0 ≤ w z) (hy : ∀ z, 0 ≤ y z) (hlo : Integrable (fun z ↦ w z ^ (l - p) * y z) μ)
    (hhi : Integrable (fun z ↦ w z ^ (l + q) * y z) μ) :
    Integrable (fun z ↦ w z ^ l * y z) μ ∧
    ∫ z, w z ^ l * y z ∂μ ≤ (∫ z, w z ^ (l - p) * y z ∂μ) ^ (q / (p + q)) *
      (∫ z, w z ^ (l + q) * y z ∂μ) ^ (p / (p + q)) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · have hq : 0 < q := (by linarith); exact ⟨by simpa using hlo, by simp [div_self hq.ne']⟩
  rcases hq0.eq_or_lt with rfl | hq_pos
  · exact ⟨by simpa using hhi, by simp [div_self hp_pos.ne']⟩
  set a := p / (p + q); have h1a : 1 - a = q / (p + q) := by dsimp [a]; field_simp [hpq.ne']; ring
  have hprod : (fun z ↦ w z ^ l * y z) =
      fun z ↦ (w z ^ (l - p) * y z) ^ (1 - a) * (w z ^ (l + q) * y z) ^ a := by
    ext z; rw [h1a]; exact rpow_interp_factor (hw z) hpl hp_pos hq_pos (hy z)
  have hnn (e : ℝ) : ∀ᵐ z ∂μ, 0 ≤ w z ^ e * y z :=
    Eventually.of_forall fun z ↦ mul_nonneg (Real.rpow_nonneg (hw z) e) (hy z)
  obtain ⟨hint, hhold⟩ := integral_rpow_mul_rpow_le (div_pos hp_pos hpq)
    ((div_lt_one hpq).mpr (by linarith)) (hnn _) (hnn _) hlo hhi
  rw [← hprod] at hint hhold; rw [h1a] at hhold; exact ⟨hint, hhold⟩

/-- **Pointwise velocity-space translated moment interpolation**: for $p \in [0, \ell]$ and
$q \ge 0$ with $p + q > 0$, $m_\ell(\tau, x) \le m_{\ell - p}(\tau, x)^{q/(p + q)}
m_{\ell + q}(\tau, x)^{p/(p + q)}$. -/
theorem translatedDensityMoment_interp_le {d : ℕ} {τ l p q : ℝ}
    (hp0 : 0 ≤ p) (hpl : p ≤ l) (hq0 : 0 ≤ q) (hpq : 0 < p + q) {f : Ed(d) → Ed(d) → ℝ} {x : Ed(d)}
    (hf_nn : ∀ v, 0 ≤ f x v) (hf_int_lo : Integrable (fun v ↦ ‖x - τ • v‖ ^ (l - p) * f x v) volume)
    (hf_int_hi : Integrable (fun v ↦ ‖x - τ • v‖ ^ (l + q) * f x v) volume) :
    Integrable (fun v ↦ ‖x - τ • v‖ ^ l * f x v) volume ∧
    translatedDensityMoment d τ l f x ≤ translatedDensityMoment d τ (l - p) f x ^ (q / (p + q)) *
      translatedDensityMoment d τ (l + q) f x ^ (p / (p + q)) :=
  rpow_mul_interp_integral_le hp0 hpl hq0 hpq (fun _ ↦ norm_nonneg _) hf_nn hf_int_lo hf_int_hi

section IteratedInterp

variable {d : ℕ} {τ l p q : ℝ} {f : Ed(d) → Ed(d) → ℝ}

private lemma translatedMoment_interp_aux (hp0 : 0 ≤ p) (hpl : p ≤ l) (hq0 : 0 ≤ q)
    (hpq : 0 < p + q) (hf_nn : ∀ x v, 0 ≤ f x v)
    (hf_int_lo : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ (l - p) * f x v) volume)
    (hf_int_hi : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ (l + q) * f x v) volume)
    (hm_meas : AEStronglyMeasurable (translatedDensityMoment d τ l f) volume)
    (hm_lo_int : Integrable (translatedDensityMoment d τ (l - p) f) volume)
    (hm_hi_int : Integrable (translatedDensityMoment d τ (l + q) f) volume) :
    Integrable (translatedDensityMoment d τ l f) volume ∧
    translatedMoment d τ l f ≤ translatedMoment d τ (l - p) f ^ (q / (p + q)) *
      translatedMoment d τ (l + q) f ^ (p / (p + q)) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · have hq : 0 < q := (by linarith)
    exact ⟨by simpa only [sub_zero] using hm_lo_int, by simp [div_self hq.ne']⟩
  rcases hq0.eq_or_lt with rfl | hq_pos
  · exact ⟨by simpa only [add_zero] using hm_hi_int, by simp [div_self hp_pos.ne']⟩
  set a := p / (p + q); have h1a : 1 - a = q / (p + q) := by dsimp [a]; field_simp [hpq.ne']; ring
  obtain ⟨hprod_int, hhold_x⟩ := integral_rpow_mul_rpow_le (div_pos hp_pos hpq)
    ((div_lt_one hpq).mpr (by linarith))
    (Eventually.of_forall fun x ↦ translatedDensityMoment_nonneg (hf_nn x))
    (Eventually.of_forall fun x ↦ translatedDensityMoment_nonneg (hf_nn x)) hm_lo_int hm_hi_int
  rw [h1a] at hprod_int hhold_x
  have hpt (x : Ed(d)) := (translatedDensityMoment_interp_le hp_pos.le hpl hq_pos.le hpq
    (hf_nn x) (hf_int_lo x) (hf_int_hi x)).2
  have hint_l : Integrable (translatedDensityMoment d τ l f) volume :=
    hprod_int.mono' hm_meas (Eventually.of_forall fun x ↦
      (Real.norm_of_nonneg (translatedDensityMoment_nonneg (hf_nn x))).trans_le (hpt x))
  exact ⟨hint_l, (integral_mono hint_l hprod_int hpt).trans hhold_x⟩

/-- Integrability of the intermediate translated density moment $x \mapsto m_\ell(\tau, x)$ from
integrability of $m_{\ell - p}(\tau, \cdot)$ and $m_{\ell + q}(\tau, \cdot)$. -/
theorem integrable_translatedDensityMoment_of_interp (hp0 : 0 ≤ p) (hpl : p ≤ l) (hq0 : 0 ≤ q)
    (hpq : 0 < p + q) (hf_nn : ∀ x v, 0 ≤ f x v)
    (hf_int_lo : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ (l - p) * f x v) volume)
    (hf_int_hi : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ (l + q) * f x v) volume)
    (hm_meas : AEStronglyMeasurable (translatedDensityMoment d τ l f) volume)
    (hm_lo_int : Integrable (translatedDensityMoment d τ (l - p) f) volume)
    (hm_hi_int : Integrable (translatedDensityMoment d τ (l + q) f) volume) :
    Integrable (translatedDensityMoment d τ l f) volume :=
  (translatedMoment_interp_aux hp0 hpl hq0 hpq hf_nn hf_int_lo hf_int_hi hm_meas hm_lo_int
    hm_hi_int).1

/-- **Translated moment Hölder interpolation**: for $0 \le p \le \ell$ and $q \ge 0$ with
$p + q > 0$, $M_\ell(\tau)[f] \le M_{\ell - p}(\tau)[f]^{q/(p + q)}
M_{\ell + q}(\tau)[f]^{p/(p + q)}$. -/
theorem translatedMoment_interp_le (hp0 : 0 ≤ p) (hpl : p ≤ l) (hq0 : 0 ≤ q) (hpq : 0 < p + q)
    (hf_nn : ∀ x v, 0 ≤ f x v)
    (hf_int_lo : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ (l - p) * f x v) volume)
    (hf_int_hi : ∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ (l + q) * f x v) volume)
    (hm_meas : AEStronglyMeasurable (translatedDensityMoment d τ l f) volume)
    (hm_lo_int : Integrable (translatedDensityMoment d τ (l - p) f) volume)
    (hm_hi_int : Integrable (translatedDensityMoment d τ (l + q) f) volume) :
    translatedMoment d τ l f ≤ translatedMoment d τ (l - p) f ^ (q / (p + q)) *
      translatedMoment d τ (l + q) f ^ (p / (p + q)) :=
  (translatedMoment_interp_aux hp0 hpl hq0 hpq hf_nn hf_int_lo hf_int_hi hm_meas hm_lo_int
    hm_hi_int).2

end IteratedInterp

/-- **Product-integrability form of translated moment Hölder interpolation**: assuming joint
product integrability of the $(\ell - p)$ and $(\ell + q)$ moments, establishes both product
integrability of the $\ell$th moment and the sharp constant-$1$ interpolation bound. -/
theorem translatedMoment_interp_le_of_prod {d : ℕ} {τ l p q : ℝ}
    (hp0 : 0 ≤ p) (hpl : p ≤ l) (hq0 : 0 ≤ q) (hpq : 0 < p + q) {f : Ed(d) → Ed(d) → ℝ}
    (hf_nn : ∀ x v, 0 ≤ f x v)
    (hf_int_lo : Integrable (fun r : Ed(d) × Ed(d) ↦ ‖r.1 - τ • r.2‖ ^ (l - p) * f r.1 r.2) volume)
    (hf_int_hi : Integrable (fun r : Ed(d) × Ed(d) ↦ ‖r.1 - τ • r.2‖ ^ (l + q) * f r.1 r.2) volume)
    : Integrable (fun r : Ed(d) × Ed(d) ↦ ‖r.1 - τ • r.2‖ ^ l * f r.1 r.2) volume ∧
    translatedMoment d τ l f ≤ translatedMoment d τ (l - p) f ^ (q / (p + q)) *
      translatedMoment d τ (l + q) f ^ (p / (p + q)) := by
  obtain ⟨hint, hhold⟩ := rpow_mul_interp_integral_le hp0 hpl hq0 hpq
    (fun r : Ed(d) × Ed(d) ↦ norm_nonneg (r.1 - τ • r.2)) (fun r ↦ hf_nn r.1 r.2) hf_int_lo
    hf_int_hi
  rw [← translatedMoment_eq_integral_prod τ l hint,
    ← translatedMoment_eq_integral_prod τ (l - p) hf_int_lo,
    ← translatedMoment_eq_integral_prod τ (l + q) hf_int_hi] at hhold; exact ⟨hint, hhold⟩

/-- Degenerate endpoint $p = q = 0$ of translated moment interpolation: the two endpoints coincide
with $M_\ell(\tau)[f]$, and the literal ratio formula holds iff $M_\ell(\tau)[f] \le 1$. -/
theorem translatedMoment_interp_zero_zero (d : ℕ) (τ l : ℝ) (f : Ed(d) → Ed(d) → ℝ) :
    translatedMoment d τ (l - 0) f = translatedMoment d τ l f ∧
    translatedMoment d τ (l + 0) f = translatedMoment d τ l f ∧
    (translatedMoment d τ l f ≤ translatedMoment d τ (l - 0) f ^ ((0 : ℝ) / (0 + 0)) *
      translatedMoment d τ (l + 0) f ^ ((0 : ℝ) / (0 + 0)) ↔ translatedMoment d τ l f ≤ 1) := by
  simp

end TranslatedMomentInterpolation

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private abbrev unitBallProd (d : ℕ) (x v : Ed(d)) : ℝ :=
  (ball 0 1).indicator (fun _ ↦ 1) x * (ball 0 1).indicator (fun _ ↦ 1) v

private lemma unitBall_prod_integrable {d : ℕ} (τ k : ℝ) (hk : 0 ≤ k) :
    Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - τ • p.2‖ ^ k * unitBallProd d p.1 p.2) volume := by
  have hB : Integrable ((ball (0 : Ed(d)) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hf : Integrable (Function.uncurry (unitBallProd d)) volume := by
    rw [Measure.volume_eq_prod]; exact hB.mul_prod hB
  have hm : Measurable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - τ • p.2‖ ^ k * unitBallProd d p.1 p.2) := by
    unfold unitBallProd; fun_prop (disch := exact measurableSet_ball)
  refine (hf.const_mul ((1 + |τ|) ^ k)).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  by_cases hx : p.1 ∈ ball (0 : Ed(d)) 1 <;> by_cases hv : p.2 ∈ ball (0 : Ed(d)) 1
  · have hx1 : ‖p.1‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    have hv1 : ‖p.2‖ < 1 := by simpa [mem_ball, dist_zero_right] using hv
    have hn : ‖p.1 - τ • p.2‖ ≤ 1 + |τ| := (norm_sub_le p.1 (τ • p.2)).trans (by
      rw [norm_smul, Real.norm_eq_abs]; linarith [mul_le_mul_of_nonneg_left hv1.le (abs_nonneg τ)])
    have hfxv : unitBallProd d p.1 p.2 = 1 := by simp [unitBallProd, hx, hv]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) (by simp [hfxv])),
      Function.uncurry_apply_pair, hfxv, mul_one, mul_one]
    exact Real.rpow_le_rpow (norm_nonneg _) hn hk
  all_goals simp [unitBallProd, Function.uncurry, hx, hv]

private lemma unitBall_translatedMoment_pos {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    0 < translatedMoment d τ k (unitBallProd d) := by
  have hmom := unitBall_prod_integrable (d := d) τ k hk
  rw [translatedMoment_eq_integral_prod τ k hmom, integral_pos_iff_support_of_nonneg_ae (.of_forall
    fun p ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) (mul_nonneg (indicator_nonneg
      (fun _ _ ↦ zero_le_one) _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))) hmom]
  let e0 : Ed(d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hc : ‖(1 / 2 : ℝ) • e0‖ = 1 / 2 := by rw [norm_smul, show ‖e0‖ = 1 by simp [e0]]; norm_num
  let δ : ℝ := min (1 / 2) (1 / (8 * (|τ| + 1))); have hδ : 0 < δ := by positivity
  refine lt_of_lt_of_le (b := volume (ball ((1 / 2 : ℝ) • e0) (1 / 4) ×ˢ ball (0 : Ed(d)) δ)) ?_
    (measure_mono ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (measure_ball_pos _ _ (by norm_num)).ne' (measure_ball_pos _ _ hδ).ne'
  · rintro ⟨x, v⟩ ⟨hx, hv⟩; simp only [mem_ball, dist_eq_norm, sub_zero] at hx hv
    have hx_in : x ∈ ball (0 : Ed(d)) 1 := by
      have h := norm_add_le (x - (1 / 2 : ℝ) • e0) ((1 / 2 : ℝ) • e0)
      rw [sub_add_cancel, hc] at h; rw [mem_ball, dist_zero_right]; linarith
    have hv_in : v ∈ ball (0 : Ed(d)) 1 := by
      rw [mem_ball, dist_zero_right]; linarith [min_le_left (1 / 2) (1 / (8 * (|τ| + 1)))]
    have hx_lb : 1 / 4 < ‖x‖ := by
      have h := norm_add_le ((1 / 2 : ℝ) • e0 - x) x
      rw [sub_add_cancel, norm_sub_rev, hc] at h; linarith
    have hτv : ‖τ • v‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (b := |τ| + 1) (by linarith) (hv.le.trans (min_le_right _ _))
        (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp [show (|τ| + 1 : ℝ) ≠ 0 by positivity])
    have hne : x - τ • v ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hx_lb; linarith
    simp [Function.mem_support, hx_in, hv_in, (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) k).ne']

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$)**: the product indicator
$f(x, v) = \mathbf{1}_{B_1(0)}(x)\mathbf{1}_{B_1(0)}(v)$ satisfies all hypotheses of the dispersive
density bound and translated moment interpolation, has strictly positive spatial $L^{(d+k)/d}$
norm and translated moment $M_k(\tau)[f]$, and preserves total mass $\omega_d^2 > 0$ under shear. -/
theorem unitBall_dispersiveMoment_witness {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    let B : Set (Ed(d)) := ball 0 1
    let f : Ed(d) → Ed(d) → ℝ := fun x v ↦
      (B.indicator (fun _ ↦ (1 : ℝ)) x) * (B.indicator (fun _ ↦ (1 : ℝ)) v)
    (∀ x, AEStronglyMeasurable (f x) volume) ∧ (∀ x v, 0 ≤ f x v) ∧ (∀ x v, f x v ≤ 1) ∧
    (∀ x, Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume) ∧
    Integrable (Function.uncurry f) volume ∧ Integrable (translatedDensityMoment d τ k f) volume ∧
    0 < ∫ x : Ed(d), (∫ v : Ed(d), f x v) ^ (((d : ℝ) + k) / d) ∧ 0 < translatedMoment d τ k f ∧
    (∫ x : Ed(d), ∫ v : Ed(d), f (x + τ • v) v) = (volume : Measure (Ed(d))).real B ^ 2 := by
  intro B f; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB_pos : 0 < (volume : Measure (Ed(d))).real B :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hB_int : Integrable (B.indicator (fun _ : Ed(d) ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hprod_int : Integrable (Function.uncurry f) volume := by
    rw [Measure.volume_eq_prod]; exact hB_int.mul_prod hB_int
  have hmom_prod := unitBall_prod_integrable (d := d) τ k hk
  have hm_int : Integrable (translatedDensityMoment d τ k f) volume := by
    rw [Measure.volume_eq_prod] at hmom_prod; exact hmom_prod.integral_prod_left
  have hint_v (x : Ed(d)) : Integrable (fun v ↦ ‖x - τ • v‖ ^ k * f x v) volume := by
    rw [show (fun v ↦ ‖x - τ • v‖ ^ k * f x v) =
        B.indicator (fun v ↦ B.indicator (fun _ ↦ (1 : ℝ)) x * ‖x - τ • v‖ ^ k) by
      ext v; by_cases hx : x ∈ B <;> by_cases hv : v ∈ B <;> simp [f, hx, hv],
      integrable_indicator_iff measurableSet_ball]
    exact ((by fun_prop : Continuous fun v : Ed(d) ↦
      B.indicator (fun _ ↦ (1 : ℝ)) x * ‖x - τ • v‖ ^ k).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hρ_eq (x : Ed(d)) :
      (∫ v : Ed(d), f x v) = B.indicator (fun _ ↦ (volume : Measure (Ed(d))).real B) x := by
    by_cases hx : x ∈ B
    · rw [show (fun v : Ed(d) ↦ f x v) = B.indicator (fun _ ↦ (1 : ℝ)) by
          ext v; by_cases hv : v ∈ B <;> simp [f, hx, hv],
        integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        indicator_of_mem hx]
    · simp [show (fun v : Ed(d) ↦ f x v) = 0 by ext v; simp [f, hx], hx]
  have hρ_pow_pos : 0 < ∫ x : Ed(d), (∫ v : Ed(d), f x v) ^ (((d : ℝ) + k) / d) := by
    rw [show (fun x ↦ (∫ v : Ed(d), f x v) ^ (((d : ℝ) + k) / d)) =
        B.indicator (fun _ ↦ ((volume : Measure (Ed(d))).real B) ^ (((d : ℝ) + k) / d)) by
      ext x; rw [hρ_eq x]; by_cases hx : x ∈ B <;>
        simp [hx, Real.zero_rpow (div_pos (add_pos_of_pos_of_nonneg hd_pos hk) hd_pos).ne'],
      integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    exact mul_pos hB_pos (Real.rpow_pos_of_pos hB_pos _)
  exact ⟨fun x ↦ ((Measurable.indicator measurable_const measurableSet_ball).const_mul
      (B.indicator (fun _ ↦ (1 : ℝ)) x)).aestronglyMeasurable,
    fun x v ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) v),
    fun x v ↦ by by_cases hx : x ∈ B <;> by_cases hv : v ∈ B <;> simp [f, hx, hv],
    hint_v, hprod_int, hm_int, hρ_pow_pos, unitBall_translatedMoment_pos hd τ hk, by
      rw [integral_integral_shift_eq τ hprod_int, funext hρ_eq,
        integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, sq]⟩

/-- **Exact scaling saturation of the dispersive density bound**: for $d \ge 1$, $\tau > 0$,
$k \ge 0$, $F > 0$, $R > 0$, and $g_{F, \tau, R}(v) = F \mathbf{1}_{B_{R/\tau}(\tau^{-1} x)}(v)$,
both $\int g$ and $\int \|x - \tau v\|^k g$ match the exact $(F, \tau)$ scaling exponents
$F^{k/(d + k)} \tau^{-kd/(d + k)} M^{d/(d + k)}$ with an $(F, \tau, R, x)$-independent constant. -/
theorem ball_dispersiveDensity_scaling {d : ℕ} (hd : 1 ≤ d) {τ k F R : ℝ}
    (hτ : 0 < τ) (hk : 0 ≤ k) (hF : 0 < F) (hR : 0 < R) (x : Ed(d)) :
    let ω := (volume : Measure (Ed(d))).real (ball 0 1)
    let g : Ed(d) → ℝ := (ball (τ⁻¹ • x) (R / τ)).indicator (fun _ ↦ F)
    ∫ v : Ed(d), g v = (ω * (((d : ℝ) + k) / ((d : ℝ) * ω)) ^ ((d : ℝ) / ((d : ℝ) + k))) *
      F ^ (k / ((d : ℝ) + k)) * τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
      (∫ v : Ed(d), ‖x - τ • v‖ ^ k * g v) ^ ((d : ℝ) / ((d : ℝ) + k)) := by
  intro ω g; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdk : 0 < (d : ℝ) + k := (by linarith); have hRτ : 0 < R / τ := div_pos hR hτ
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hg_val : ∫ v : Ed(d), g v = ω * F * (R / τ) ^ d := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      (volume : Measure (Ed(d))).addHaar_real_ball_of_pos (τ⁻¹ • x) hRτ, finrank_euclideanSpace_fin]
    ring
  have hm_val : ∫ v : Ed(d), ‖x - τ • v‖ ^ k * g v =
      ((d : ℝ) * ω / ((d : ℝ) + k)) * F * τ ^ k * (R / τ) ^ ((d : ℝ) + k) := by
    have hs : -(Module.finrank ℝ (Ed(d)) : ℝ) < k := by rw [finrank_euclideanSpace_fin]; linarith
    rw [show (fun v : Ed(d) ↦ ‖x - τ • v‖ ^ k * g v) =
        (ball (τ⁻¹ • x) (R / τ)).indicator (fun v ↦ (τ ^ k * F) * ‖τ⁻¹ • x - v‖ ^ k) by
      ext v; by_cases hv : v ∈ ball (τ⁻¹ • x) (R / τ)
      · simp [g, hv, norm_sub_smul_eq τ hτ x v, Real.mul_rpow hτ.le (norm_nonneg _)]; ring
      · simp [g, hv],
      integral_indicator measurableSet_ball, integral_const_mul,
      TauCeti.integral_norm_sub_rpow_ball hs hRτ.le (τ⁻¹ • x), finrank_euclideanSpace_fin]; ring
  rw [hg_val, hm_val]; have hdω_pos : 0 < (d : ℝ) * ω / ((d : ℝ) + k) := by positivity
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hRτ.le _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _),
    Real.mul_rpow hdω_pos.le hF.le, ← Real.rpow_mul hτ.le, ← Real.rpow_mul hRτ.le,
    mul_div_cancel₀ _ hdk.ne', Real.rpow_natCast, ← mul_div_assoc k]
  have hc_inv : (((d : ℝ) + k) / ((d : ℝ) * ω)) ^ ((d : ℝ) / ((d : ℝ) + k)) *
      ((d : ℝ) * ω / ((d : ℝ) + k)) ^ ((d : ℝ) / ((d : ℝ) + k)) = 1 := by
    rw [← Real.mul_rpow (by positivity) hdω_pos.le,
      div_mul_div_cancel₀ (mul_pos hd_pos hω_pos).ne', div_self hdk.ne', Real.one_rpow]
  have hF_pow : F ^ (k / ((d : ℝ) + k)) * F ^ ((d : ℝ) / ((d : ℝ) + k)) = F := by
    rw [← Real.rpow_add hF, ← add_div, add_comm k, div_self hdk.ne', Real.rpow_one]
  have hτ_pow : τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) * τ ^ (k * (d : ℝ) / ((d : ℝ) + k)) = 1 := by
    rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
  linear_combination -ω * (R / τ) ^ d * F * hτ_pow -
    ω * (R / τ) ^ d * τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) * τ ^ (k * (d : ℝ) / ((d : ℝ) + k)) *
      hF_pow - ω * (R / τ) ^ d * F ^ (k / ((d : ℝ) + k)) * F ^ ((d : ℝ) / ((d : ℝ) + k)) *
      τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) * τ ^ (k * (d : ℝ) / ((d : ℝ) + k)) * hc_inv

/-- **Sharpness of $d \ge 1$**: in dimension $d = 0$, the translated moment of any positive
order $k > 0$ vanishes identically while the density is positive. -/
theorem not_dispersiveDensity_of_dim_zero {τ k : ℝ} (hk : 0 < k) :
    let g : Ed(0) → ℝ := fun _ ↦ 1; (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧
    (∫ v : Ed(0), ‖(0 : Ed(0)) - τ • v‖ ^ k * g v) = 0 ∧ (0 < ∫ v : Ed(0), g v) := by
  intro g; refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl,
    by rw [show (fun v : Ed(0) ↦ ‖(0 : Ed(0)) - τ • v‖ ^ k * g v) = 0 by
      ext v; simp [Subsingleton.elim v 0, Real.zero_rpow hk.ne']]; simp, ?_⟩
  rw [show (∫ v : Ed(0), g v) = (volume : Measure (Ed(0))).real Set.univ by simp [g],
    show (Set.univ : Set (Ed(0))) = ball 0 1 by ext v; simp [Subsingleton.elim v 0]]
  exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- **Sharpness of $0 < \tau$**: at $\tau = 0$ and $x = 0$, the translated moment of order $k > 0$
vanishes for $g = \mathbf{1}_{B_1(0)}$ while the density $\int g = \omega_d > 0$. -/
theorem not_dispersiveDensity_of_tau_zero {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : 0 < k) :
    let g : Ed(d) → ℝ := (ball 0 1).indicator (fun _ ↦ 1); (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧
    (∫ v : Ed(d), ‖(0 : Ed(d)) - (0 : ℝ) • v‖ ^ k * g v) = 0 ∧ (0 < ∫ v : Ed(d), g v) := by
  intro g; have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine ⟨fun v ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) v,
    fun v ↦ by by_cases hv : v ∈ ball (0 : Ed(d)) 1 <;> simp [g, hv],
    by rw [show (fun v : Ed(d) ↦ ‖(0 : Ed(d)) - (0 : ℝ) • v‖ ^ k * g v) = 0 by
      ext v; simp [Real.zero_rpow hk.ne']]; simp, ?_⟩
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- **Sharpness of the uniform $L^\infty$ bound $F$**: for $d \ge 1$, $\tau > 0$, and $k > 0$, no
uniform constant $C$ bounds $\int g$ by $C \tau^{-kd/(d+k)} (\int \|\tau v\|^k g)^{d/(d+k)}$
without a uniform upper bound on $g$. -/
theorem not_dispersiveDensity_of_unbounded {d : ℕ} (hd : 1 ≤ d) {τ k : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) :
    ¬ ∃ C : ℝ, ∀ g : Ed(d) → ℝ, AEStronglyMeasurable g volume → (∀ v, 0 ≤ g v) →
      Integrable (fun v ↦ ‖(0 : Ed(d)) - τ • v‖ ^ k * g v) volume →
      ∫ v : Ed(d), g v ≤ C * τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
        (∫ v : Ed(d), ‖(0 : Ed(d)) - τ • v‖ ^ k * g v) ^ ((d : ℝ) / ((d : ℝ) + k)) := by
  rintro ⟨C, hC⟩; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdk : 0 < (d : ℝ) + k := (by linarith); set ω := (volume : Measure (Ed(d))).real (ball 0 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  set c₀ := ω * (((d : ℝ) + k) / ((d : ℝ) * ω)) ^ ((d : ℝ) / ((d : ℝ) + k))
  have hc₀_pos : 0 < c₀ := (by positivity); set F : ℝ := (max C 1 / c₀ + 1) ^ (((d : ℝ) + k) / k)
  have hF_pos : 0 < F := (by positivity)
  let g : Ed(d) → ℝ := (ball (τ⁻¹ • (0 : Ed(d))) (1 / τ)).indicator (fun _ ↦ F)
  have hs : -(Module.finrank ℝ (Ed(d)) : ℝ) < k := by rw [finrank_euclideanSpace_fin]; linarith
  have hg_int : Integrable (fun v ↦ ‖(0 : Ed(d)) - τ • v‖ ^ k * g v) volume := by
    rw [show (fun v : Ed(d) ↦ ‖(0 : Ed(d)) - τ • v‖ ^ k * g v) =
        (ball 0 (1 / τ)).indicator (fun v ↦ (τ ^ k * F) * ‖v‖ ^ k) by
      ext v; by_cases hv : v ∈ ball (0 : Ed(d)) (1 / τ)
      · simp only [g, smul_zero, indicator_of_mem hv, zero_sub, norm_neg, norm_smul,
          Real.norm_of_nonneg hτ.le, Real.mul_rpow hτ.le (norm_nonneg _)]; ring
      · simp only [g, smul_zero, indicator_of_notMem hv, mul_zero],
      integrable_indicator_iff measurableSet_ball]
    exact (TauCeti.integrableOn_norm_rpow_ball hs).const_mul _
  have hscale : ∫ v : Ed(d), g v = c₀ * F ^ (k / ((d : ℝ) + k)) *
      τ ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
      (∫ v : Ed(d), ‖(0 : Ed(d)) - τ • v‖ ^ k * g v) ^ ((d : ℝ) / ((d : ℝ) + k)) :=
    ball_dispersiveDensity_scaling hd hτ hk.le hF_pos zero_lt_one (0 : Ed(d))
  have hg_pos : 0 < ∫ v : Ed(d), g v := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, smul_zero,
      (volume : Measure (Ed(d))).addHaar_real_ball_of_pos 0 (div_pos zero_lt_one hτ)]; positivity
  have hm_pos : 0 < (∫ v : Ed(d), ‖(0 : Ed(d)) - τ • v‖ ^ k * g v) ^ ((d : ℝ) / ((d : ℝ) + k)) :=
    pos_of_mul_pos_right (hscale ▸ hg_pos) (by positivity)
  have hineq := hC g (Measurable.indicator measurable_const measurableSet_ball).aestronglyMeasurable
    (fun v ↦ indicator_nonneg (fun _ _ ↦ hF_pos.le) v) hg_int
  rw [hscale] at hineq
  have hcancel : c₀ * F ^ (k / ((d : ℝ) + k)) ≤ C :=
    le_of_mul_le_mul_right (by simpa only [mul_assoc] using hineq)
      (mul_pos (Real.rpow_pos_of_pos hτ _) hm_pos)
  have hFk : F ^ (k / ((d : ℝ) + k)) = max C 1 / c₀ + 1 := by
    dsimp [F]; rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hk.ne', div_self hdk.ne',
      Real.rpow_one]
  rw [hFk, mul_add, mul_div_cancel₀ _ hc₀_pos.ne', mul_one] at hcancel; linarith [le_max_left C 1]

/-- **Sharpness of $p + q > 0$ in translated moment interpolation**: when $p = q = 0$, the
literal ratio inequality fails whenever $M_\ell(\tau)[f] > 1$. -/
theorem not_translatedMoment_interp_of_p_q_zero {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {l : ℝ}
    (hl : 0 ≤ l) :
    ∃ f : Ed(d) → Ed(d) → ℝ, (∀ x v, 0 ≤ f x v) ∧
      Integrable (fun r : Ed(d) × Ed(d) ↦ ‖r.1 - τ • r.2‖ ^ (l - 0) * f r.1 r.2) volume ∧
      Integrable (fun r : Ed(d) × Ed(d) ↦ ‖r.1 - τ • r.2‖ ^ (l + 0) * f r.1 r.2) volume ∧
      ¬ (translatedMoment d τ l f ≤ translatedMoment d τ (l - 0) f ^ ((0 : ℝ) / (0 + 0)) *
          translatedMoment d τ (l + 0) f ^ ((0 : ℝ) / (0 + 0))) := by
  have hM0 : 0 < translatedMoment d τ l (unitBallProd d) := unitBall_translatedMoment_pos hd τ hl
  let c : ℝ := 2 / translatedMoment d τ l (unitBallProd d); have hc := div_pos zero_lt_two hM0
  have hint := (unitBall_prod_integrable (d := d) τ l hl).const_mul c
  refine ⟨fun x v ↦ c * unitBallProd d x v, fun x v ↦ mul_nonneg hc.le (mul_nonneg
      (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (indicator_nonneg (fun _ _ ↦ zero_le_one) v)),
    by simpa only [sub_zero, mul_left_comm _ c] using hint,
    by simpa only [add_zero, mul_left_comm _ c] using hint, ?_⟩
  rw [(translatedMoment_interp_zero_zero d τ l _).2.2, translatedMoment_const_mul]
  simp only [c, div_mul_cancel₀ _ hM0.ne']; norm_num

end Witnesses

end KineticTransport
