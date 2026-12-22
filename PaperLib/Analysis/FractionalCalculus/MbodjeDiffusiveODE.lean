module

public import PaperLib.Analysis.FractionalCalculus.MbodjeRepresentation
public import PaperLib.Analysis.FractionalCalculus.Substantial

import TauCeti.Analysis.Complex.SlitPlane

/-!
# Mbodje Diffusive ODE Realization and Exponentially Tempered Fractional Operators

Develops the Banach- and Hilbert-space Mbodje diffusive ODE realization for exponentially
tempered Riemann–Liouville fractional integrals and Caputo fractional derivatives, together with
the shifted slit-plane Stieltjes resolvent identity and $L^2(\mathbb{R}; H)$ inner-product and
norm identities for $(z + (\xi^2 + \eta))^{-1}$.

## Main declarations

- `MeasureTheory.riemannLiouvilleExpIntegral`, `MeasureTheory.RiemannLiouvilleExpIntegrable`,
  `MeasureTheory.caputoExpDeriv`: exponentially tempered fractional integral and Caputo
  derivative on real Banach spaces, with `E = ℂ` bridges to `Substantial`.
- `MeasureTheory.mbodjeDiffusiveState`, `MeasureTheory.continuousOn_mbodjeDiffusiveState`,
  `MeasureTheory.mbodjeDiffusiveState_hasDerivAt`,
  `MeasureTheory.eq_mbodjeDiffusiveState_of_hasDerivAt`: Mbodje diffusive ODE state, pointwise
  ODE, and uniqueness via integrating factor.
- `MeasureTheory.integrable_mbodjeWeight_smul_mbodjeDiffusiveState`,
  `MeasureTheory.memLp_mbodjeDiffusiveState`, `MeasureTheory.mbodje_diffusive_expIntegral`,
  `MeasureTheory.mbodje_diffusive_rlIntegral_zero`,
  `MeasureTheory.mbodje_diffusive_caputoExpDeriv`: $L^1$/$L^2$ frequency integrability and
  Mbodje diffusive realization of $I^{1-\alpha,\eta}$ and $\partial_t^{\alpha,\eta}$.
- `MeasureTheory.integrable_mbodjeWeight_sq_div_sq_add_eta_complex`,
  `MeasureTheory.integral_mbodjeWeight_sq_div_sq_add_eta_complex`,
  `MeasureTheory.integral_mbodjeWeight_sq_div_sq_add_eta_sq_complex`: shifted slit-plane Stieltjes
  resolvent identity and its complex derivative.
- `MeasureTheory.memLp_mbodjeWeight_div_add_sq_add`, `MeasureTheory.memLp_mbodjeResolvent_smul`,
  `MeasureTheory.mbodjeResolvent_output_integral`, `MeasureTheory.mbodjeResolvent_energy_integral`,
  `MeasureTheory.inner_mbodjeResolvent`, `MeasureTheory.norm_sq_mbodjeResolvent_of_im_ne_zero`,
  `MeasureTheory.norm_sq_mbodjeResolvent_ofReal`: $L^2(\mathbb{R}; H)$ diffusive resolvent
  inner-product, dissipation, and norm identities, plus non-vacuity and off-slit witnesses.

## References

* Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera, *Stability of the Rao-Nakra
  sandwich beam with a dissipation of fractional derivative type: theoretical and numerical
  study*, arXiv:2405.18619 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped ComplexInnerProductSpace NNReal Topology

namespace MeasureTheory

private lemma continuous_exp_neg_mul_sub (k t : ℝ) :
    Continuous (fun s : ℝ ↦ Real.exp (-k * (t - s))) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))

private lemma integrableOn_exp_neg_mul_sub (k t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-k * (t - s))) (Ioo 0 t) :=
  (continuous_exp_neg_mul_sub k t).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma continuous_exp_mul_max_zero_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) {U : ℝ → E} (hU : ContinuousOn U (Ici 0)) :
    Continuous (fun s : ℝ ↦ Real.exp (k * max 0 s) • U (max 0 s)) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_const.max continuous_id))).smul
    (hU.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _)

/-! ### Exponentially Tempered Fractional Integral and Caputo Derivative -/

section ExpTemperedOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponentially tempered left-sided Riemann–Liouville fractional integral of order $\alpha$ and
damping rate $\eta$: $(I^{\alpha,\eta} U)(t) =
\frac{1}{\Gamma(\alpha)}\int_0^t \mathrm{e}^{-\eta(t-s)}(t-s)^{\alpha-1}U(s)\,\mathrm{d}s$. -/
noncomputable def riemannLiouvilleExpIntegral (α η : ℝ) (U : ℝ → E) (t : ℝ) : E :=
  (Real.Gamma α)⁻¹ • ∫ s in Ioo 0 t, (Real.exp (-η * (t - s)) * (t - s) ^ (α - 1)) • U s

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleExpIntegral`. -/
lemma riemannLiouvilleExpIntegral_def (α η : ℝ) (U : ℝ → E) (t : ℝ) :
    riemannLiouvilleExpIntegral α η U t =
      (Real.Gamma α)⁻¹ •
        ∫ s in Ioo 0 t, (Real.exp (-η * (t - s)) * (t - s) ^ (α - 1)) • U s := rfl

/-- Integrability predicate for `MeasureTheory.riemannLiouvilleExpIntegral`. -/
def RiemannLiouvilleExpIntegrable (α η : ℝ) (U : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun s ↦ (Real.exp (-η * (t - s)) * (t - s) ^ (α - 1)) • U s) (Ioo 0 t)

/-- Unfolding equivalence for `MeasureTheory.RiemannLiouvilleExpIntegrable`. -/
@[simp, grind =] theorem riemannLiouvilleExpIntegrable_iff {α η t : ℝ} {U : ℝ → E} :
    RiemannLiouvilleExpIntegrable α η U t ↔
      IntegrableOn (fun s ↦ (Real.exp (-η * (t - s)) * (t - s) ^ (α - 1)) • U s) (Ioo 0 t) :=
  Iff.rfl

/-- Whenever $t \le 0$, every function satisfies `RiemannLiouvilleExpIntegrable α η U t`. -/
theorem riemannLiouvilleExpIntegrable_of_le {α η t : ℝ} (ht : t ≤ 0) (U : ℝ → E) :
    RiemannLiouvilleExpIntegrable α η U t := by
  rw [riemannLiouvilleExpIntegrable_iff, Ioo_eq_empty_of_le ht]; exact integrableOn_empty

/-- For $\alpha > 0$, any $U$ continuous on $[0, t]$ is `RiemannLiouvilleExpIntegrable`. -/
theorem ContinuousOn.riemannLiouvilleExpIntegrable {α η t : ℝ} {U : ℝ → E} (hα : 0 < α)
    (hU : ContinuousOn U (Icc 0 t)) : RiemannLiouvilleExpIntegrable α η U t := by
  let f : ℝ → E := fun s ↦ Real.exp (-η * (t - s)) • U s
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuous_exp_neg_mul_sub η t).continuousOn.smul hU
  have hrl := ContinuousOn.riemannLiouvilleIntegrable hα hf_cont
  rw [riemannLiouvilleIntegrable_iff] at hrl
  rw [riemannLiouvilleExpIntegrable_iff]
  refine Integrable.congr (hrl.smul (Real.Gamma α)) (ae_of_all _ fun s ↦ ?_)
  dsimp only [Pi.smul_apply, f]
  rw [smul_smul, smul_smul, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hα).ne',
    mul_comm ((t - s) ^ (α - 1))]

/-- Whenever $t \le 0$, `riemannLiouvilleExpIntegral α η U t = 0`. -/
@[grind =] theorem riemannLiouvilleExpIntegral_of_le {α η t : ℝ} (ht : t ≤ 0) (U : ℝ → E) :
    riemannLiouvilleExpIntegral α η U t = 0 := by
  rw [riemannLiouvilleExpIntegral_def, Ioo_eq_empty_of_le ht, setIntegral_empty, smul_zero]

/-- At $t = 0$, `riemannLiouvilleExpIntegral α η U 0 = 0`. -/
@[simp, grind =] theorem riemannLiouvilleExpIntegral_at_zero (α η : ℝ) (U : ℝ → E) :
    riemannLiouvilleExpIntegral α η U 0 = 0 := riemannLiouvilleExpIntegral_of_le le_rfl U

/-- `riemannLiouvilleExpIntegral` vanishes on the zero function. -/
@[simp, grind =] theorem riemannLiouvilleExpIntegral_zero (α η t : ℝ) :
    riemannLiouvilleExpIntegral α η (0 : ℝ → E) t = 0 := by simp [riemannLiouvilleExpIntegral_def]

/-- `riemannLiouvilleExpIntegral` commutes with negation. -/
@[simp, grind =] theorem riemannLiouvilleExpIntegral_neg (α η : ℝ) (U : ℝ → E) (t : ℝ) :
    riemannLiouvilleExpIntegral α η (-U) t = -riemannLiouvilleExpIntegral α η U t := by
  simp [riemannLiouvilleExpIntegral_def, integral_neg]

/-- `riemannLiouvilleExpIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem riemannLiouvilleExpIntegral_const_smul (α η c : ℝ) (U : ℝ → E) (t : ℝ) :
    riemannLiouvilleExpIntegral α η (c • U) t = c • riemannLiouvilleExpIntegral α η U t := by
  rw [riemannLiouvilleExpIntegral_def, riemannLiouvilleExpIntegral_def, smul_comm]; congr 1
  rw [← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
    smul_comm (Real.exp (-η * (t - s)) * (t - s) ^ (α - 1)) c (U s)

/-- Additivity of `riemannLiouvilleExpIntegral` on integrable functions. -/
theorem riemannLiouvilleExpIntegral_add {α η t : ℝ} {U₁ U₂ : ℝ → E}
    (hU₁ : RiemannLiouvilleExpIntegrable α η U₁ t) (hU₂ : RiemannLiouvilleExpIntegrable α η U₂ t) :
    riemannLiouvilleExpIntegral α η (U₁ + U₂) t =
      riemannLiouvilleExpIntegral α η U₁ t + riemannLiouvilleExpIntegral α η U₂ t := by
  simp only [riemannLiouvilleExpIntegral_def, Pi.add_apply, smul_add, integral_add hU₁ hU₂]

/-- Subtractivity of `riemannLiouvilleExpIntegral` on integrable functions. -/
theorem riemannLiouvilleExpIntegral_sub {α η t : ℝ} {U₁ U₂ : ℝ → E}
    (hU₁ : RiemannLiouvilleExpIntegrable α η U₁ t) (hU₂ : RiemannLiouvilleExpIntegrable α η U₂ t) :
    riemannLiouvilleExpIntegral α η (U₁ - U₂) t =
      riemannLiouvilleExpIntegral α η U₁ t - riemannLiouvilleExpIntegral α η U₂ t := by
  simp only [riemannLiouvilleExpIntegral_def, Pi.sub_apply, smul_sub, integral_sub hU₁ hU₂]

/-- `riemannLiouvilleExpIntegral α η U t` depends only on the values of `U` on `(0, t)`. -/
theorem riemannLiouvilleExpIntegral_congr {α η t : ℝ} {U₁ U₂ : ℝ → E} (h : EqOn U₁ U₂ (Ioo 0 t)) :
    riemannLiouvilleExpIntegral α η U₁ t = riemannLiouvilleExpIntegral α η U₂ t := by
  rw [riemannLiouvilleExpIntegral_def, riemannLiouvilleExpIntegral_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- At $\eta = 0$, `riemannLiouvilleExpIntegral` reduces to `riemannLiouvilleIntegral`. -/
@[simp, grind =] theorem riemannLiouvilleExpIntegral_eta_zero (α : ℝ) (U : ℝ → E) (t : ℝ) :
    riemannLiouvilleExpIntegral α 0 U t = riemannLiouvilleIntegral α 0 U t := by
  rw [riemannLiouvilleExpIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, smul_smul, div_eq_inv_mul, mul_comm]

/-- At $\alpha = 1$, `riemannLiouvilleExpIntegral 1 η U t` equals
$\int_{(0, t)} \mathrm{e}^{-\eta(t - s)} U(s)\,\mathrm{d}s$. -/
@[simp, grind =] theorem riemannLiouvilleExpIntegral_one (η : ℝ) (U : ℝ → E) (t : ℝ) :
    riemannLiouvilleExpIntegral 1 η U t = ∫ s in Ioo 0 t, Real.exp (-η * (t - s)) • U s := by
  simp [riemannLiouvilleExpIntegral_def]

/-- Relating `riemannLiouvilleExpIntegral` to `riemannLiouvilleIntegral` by conjugation. -/
theorem riemannLiouvilleExpIntegral_eq_smul_riemannLiouvilleIntegral (α η : ℝ) (U : ℝ → E)
    (t : ℝ) :
    riemannLiouvilleExpIntegral α η U t =
      Real.exp (-η * t) • riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (η * s) • U s) t := by
  rw [riemannLiouvilleExpIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, div_eq_inv_mul,
    show -η * (t - s) = -η * t + η * s by ring, Real.exp_add]
  congr 1; ring

/-- For `E = ℂ`, `riemannLiouvilleExpIntegral` equals `riemannLiouvilleSubstantialIntegral`. -/
theorem riemannLiouvilleExpIntegral_eq_riemannLiouvilleSubstantialIntegral
    (α η : ℝ) (U : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleExpIntegral α η U t = riemannLiouvilleSubstantialIntegral α (η : ℂ) U t := by
  rw [riemannLiouvilleExpIntegral_def, riemannLiouvilleSubstantialIntegral_eq_integral,
    Complex.real_smul, Complex.ofReal_inv]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring

/-- Exponentially tempered Caputo fractional derivative of order $\alpha$ and damping rate $\eta$:
$(\partial_t^{\alpha,\eta} U)(t) = (I^{1 - \alpha, \eta} U')(t)$. -/
noncomputable def caputoExpDeriv (α η : ℝ) (U : ℝ → E) (t : ℝ) : E :=
  riemannLiouvilleExpIntegral (1 - α) η (deriv U) t

/-- Definitional unfolding of `MeasureTheory.caputoExpDeriv`. -/
lemma caputoExpDeriv_def (α η : ℝ) (U : ℝ → E) (t : ℝ) :
    caputoExpDeriv α η U t = riemannLiouvilleExpIntegral (1 - α) η (deriv U) t := rfl

/-- Whenever $t \le 0$, `caputoExpDeriv α η U t = 0`. -/
@[grind =] theorem caputoExpDeriv_of_le {α η t : ℝ} (ht : t ≤ 0) (U : ℝ → E) :
    caputoExpDeriv α η U t = 0 := by rw [caputoExpDeriv_def, riemannLiouvilleExpIntegral_of_le ht]

/-- At $t = 0$, `caputoExpDeriv α η U 0 = 0`. -/
@[simp, grind =] theorem caputoExpDeriv_at_zero (α η : ℝ) (U : ℝ → E) :
    caputoExpDeriv α η U 0 = 0 := caputoExpDeriv_of_le le_rfl U

/-- `caputoExpDeriv` vanishes on the zero function. -/
@[simp, grind =] theorem caputoExpDeriv_zero (α η t : ℝ) :
    caputoExpDeriv α η (0 : ℝ → E) t = 0 := by
  rw [caputoExpDeriv_def, show deriv (0 : ℝ → E) = 0 from by ext s; exact deriv_const s 0,
    riemannLiouvilleExpIntegral_zero]

/-- `caputoExpDeriv` vanishes on constant functions. -/
theorem caputoExpDeriv_const (α η : ℝ) (c : E) (t : ℝ) :
    caputoExpDeriv α η (fun _ ↦ c) t = 0 := by
  rw [caputoExpDeriv_def, show deriv (fun _ : ℝ ↦ c) = 0 from by ext s; exact deriv_const s c,
    riemannLiouvilleExpIntegral_zero]

/-- `caputoExpDeriv` commutes with negation. -/
@[simp, grind =] theorem caputoExpDeriv_neg (α η : ℝ) (U : ℝ → E) (t : ℝ) :
    caputoExpDeriv α η (-U) t = -caputoExpDeriv α η U t := by
  rw [caputoExpDeriv_def, caputoExpDeriv_def,
    show deriv (-U) = -deriv U from by ext s; exact deriv.neg, riemannLiouvilleExpIntegral_neg]

/-- `caputoExpDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoExpDeriv_const_smul (α η c : ℝ) (U : ℝ → E) (t : ℝ) :
    caputoExpDeriv α η (c • U) t = c • caputoExpDeriv α η U t := by
  rw [caputoExpDeriv_def, caputoExpDeriv_def,
    show deriv (c • U) = c • deriv U from by ext s; exact deriv_const_smul_field c U,
    riemannLiouvilleExpIntegral_const_smul]

/-- `caputoExpDeriv α η U t` depends only on the values of `U` on `(0, t)`. -/
theorem caputoExpDeriv_congr {α η t : ℝ} {U₁ U₂ : ℝ → E} (h : EqOn U₁ U₂ (Ioo 0 t)) :
    caputoExpDeriv α η U₁ t = caputoExpDeriv α η U₂ t :=
  riemannLiouvilleExpIntegral_congr fun _ hs ↦
    Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun _ hy ↦ h hy)

/-- At $\eta = 0$, `caputoExpDeriv` reduces to `caputoDeriv α 0`. -/
@[simp, grind =] theorem caputoExpDeriv_eta_zero (α : ℝ) (U : ℝ → E) (t : ℝ) :
    caputoExpDeriv α 0 U t = caputoDeriv α 0 U t := by
  rw [caputoExpDeriv_def, riemannLiouvilleExpIntegral_eta_zero, caputoDeriv_def]

/-- For `E = ℂ`, `caputoExpDeriv` equals `riemannLiouvilleSubstantialIntegral` of `deriv U`. -/
theorem caputoExpDeriv_eq_riemannLiouvilleSubstantialIntegral
    (α η : ℝ) (U : ℝ → ℂ) (t : ℝ) :
    caputoExpDeriv α η U t = riemannLiouvilleSubstantialIntegral (1 - α) (η : ℂ) (deriv U) t := by
  rw [caputoExpDeriv_def, riemannLiouvilleExpIntegral_eq_riemannLiouvilleSubstantialIntegral]

/-- Bridge between `caputoSubstantialDeriv` and `caputoExpDeriv` on `ℂ`:
${}_0^C D_t^{\alpha, \eta} U(t) = \partial_t^{\alpha, \eta} U(t) + \eta (I^{1-\alpha,\eta} U)(t)$.
-/
theorem caputoSubstantialDeriv_eq_caputoExpDeriv_add {α η t : ℝ} {U : ℝ → ℂ}
    (hα : α < 1) (ht : 0 ≤ t) (hU : ContDiffOn ℝ 1 U (Icc 0 t)) :
    caputoSubstantialDeriv α (η : ℂ) U t =
      caputoExpDeriv α η U t + (η : ℂ) * riemannLiouvilleExpIntegral (1 - α) η U t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let V : ℝ → ℂ := derivWithin U (Icc 0 t)
    have hV_eq : EqOn V (deriv U) (Ioo 0 t) := fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hdiff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ U s := fun s hs ↦
      (hU.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
        (Icc_mem_nhds hs.1 hs.2)
    have hintV : RiemannLiouvilleExpIntegrable (1 - α) η V t :=
      (hU.continuousOn_derivWithin (uniqueDiffOn_Icc ht_pos) le_rfl).riemannLiouvilleExpIntegrable
        (by linarith)
    have hintU : RiemannLiouvilleExpIntegrable (1 - α) η (fun s ↦ (η : ℂ) * U s) t :=
      (continuousOn_const.mul hU.continuousOn : ContinuousOn (fun s ↦ (η : ℂ) * U s)
        (Icc 0 t)).riemannLiouvilleExpIntegrable (by linarith)
    rw [caputoSubstantialDeriv_eq_riemannLiouvilleSubstantialIntegral (α := α) (t := t) hdiff,
      ← riemannLiouvilleExpIntegral_eq_riemannLiouvilleSubstantialIntegral,
      riemannLiouvilleExpIntegral_congr (U₂ := V + fun s ↦ (η : ℂ) * U s) fun s hs ↦ by
        dsimp only [Pi.add_apply]; rw [hV_eq hs],
      riemannLiouvilleExpIntegral_add hintV hintU, caputoExpDeriv_def,
      riemannLiouvilleExpIntegral_congr hV_eq,
      show (fun s : ℝ ↦ (η : ℂ) * U s) = η • U from funext fun _ ↦ Complex.real_smul.symm,
      riemannLiouvilleExpIntegral_const_smul, Complex.real_smul]

end ExpTemperedOperators

/-! ### Mbodje Diffusive ODE State, Uniqueness, and Fractional Output -/

section MbodjeDiffusiveState

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mbodje diffusive ODE state driven by input $U : \mathbb{R} \to E$:
$\varphi(t, \xi) =
\int_0^t w_\alpha(\xi)\,\mathrm{e}^{-(\xi^2 + \eta)(t - s)} U(s)\,\mathrm{d}s$. -/
noncomputable def mbodjeDiffusiveState (α η : ℝ) (U : ℝ → E) (t ξ : ℝ) : E :=
  ∫ s in Ioo 0 t, (mbodjeWeight α ξ * Real.exp (-(ξ ^ 2 + η) * (t - s))) • U s

/-- Definitional unfolding of `MeasureTheory.mbodjeDiffusiveState`. -/
lemma mbodjeDiffusiveState_def (α η : ℝ) (U : ℝ → E) (t ξ : ℝ) :
    mbodjeDiffusiveState α η U t ξ =
      ∫ s in Ioo 0 t, (mbodjeWeight α ξ * Real.exp (-(ξ ^ 2 + η) * (t - s))) • U s := rfl

/-- Whenever $t \le 0$, `mbodjeDiffusiveState α η U t ξ = 0`. -/
@[grind =] theorem mbodjeDiffusiveState_of_le {α η t : ℝ} (ht : t ≤ 0) (U : ℝ → E) (ξ : ℝ) :
    mbodjeDiffusiveState α η U t ξ = 0 := by
  rw [mbodjeDiffusiveState_def, Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- Initial condition at $t = 0$: `mbodjeDiffusiveState α η U 0 ξ = 0`. -/
@[simp, grind =] theorem mbodjeDiffusiveState_at_zero (α η : ℝ) (U : ℝ → E) (ξ : ℝ) :
    mbodjeDiffusiveState α η U 0 ξ = 0 := mbodjeDiffusiveState_of_le le_rfl U ξ

/-- `mbodjeDiffusiveState` vanishes on the zero input. -/
@[simp, grind =] theorem mbodjeDiffusiveState_zero (α η t ξ : ℝ) :
    mbodjeDiffusiveState α η (0 : ℝ → E) t ξ = 0 := by simp [mbodjeDiffusiveState_def]

/-- `mbodjeDiffusiveState` commutes with negation of the input. -/
@[simp, grind =] theorem mbodjeDiffusiveState_neg (α η : ℝ) (U : ℝ → E) (t ξ : ℝ) :
    mbodjeDiffusiveState α η (-U) t ξ = -mbodjeDiffusiveState α η U t ξ := by
  simp [mbodjeDiffusiveState_def, integral_neg]

/-- `mbodjeDiffusiveState` commutes with real scalar multiplication of the input. -/
@[simp, grind =] theorem mbodjeDiffusiveState_const_smul (α η c : ℝ) (U : ℝ → E) (t ξ : ℝ) :
    mbodjeDiffusiveState α η (c • U) t ξ = c • mbodjeDiffusiveState α η U t ξ := by
  rw [mbodjeDiffusiveState_def, mbodjeDiffusiveState_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
    smul_comm (mbodjeWeight α ξ * Real.exp (-(ξ ^ 2 + η) * (t - s))) c (U s)

/-- Evenness of `mbodjeDiffusiveState` in the frequency variable $\xi$. -/
@[simp, grind =] theorem mbodjeDiffusiveState_neg_xi (α η : ℝ) (U : ℝ → E) (t ξ : ℝ) :
    mbodjeDiffusiveState α η U t (-ξ) = mbodjeDiffusiveState α η U t ξ := by
  simp only [mbodjeDiffusiveState_def, mbodjeWeight_neg, neg_sq]

/-- `mbodjeDiffusiveState α η U t ξ` depends only on the values of `U` on `(0, t)`. -/
theorem mbodjeDiffusiveState_congr {α η t : ℝ} {U₁ U₂ : ℝ → E}
    (h : EqOn U₁ U₂ (Ioo 0 t)) (ξ : ℝ) :
    mbodjeDiffusiveState α η U₁ t ξ = mbodjeDiffusiveState α η U₂ t ξ := by
  rw [mbodjeDiffusiveState_def, mbodjeDiffusiveState_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Factoring the diffusive weight `mbodjeWeight α ξ` out of `mbodjeDiffusiveState`. -/
theorem mbodjeDiffusiveState_eq_smul_integral (α η : ℝ) (U : ℝ → E) (t ξ : ℝ) :
    mbodjeDiffusiveState α η U t ξ =
      mbodjeWeight α ξ • ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2 + η) * (t - s)) • U s := by
  rw [mbodjeDiffusiveState_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (smul_smul _ _ _).symm

/-- Integrating-factor representation of `mbodjeDiffusiveState` for the ODE proof. -/
theorem mbodjeDiffusiveState_eq_exp_smul_integral (α η : ℝ) (U : ℝ → E) (t ξ : ℝ) :
    mbodjeDiffusiveState α η U t ξ =
      (mbodjeWeight α ξ * Real.exp (-(ξ ^ 2 + η) * t)) •
        ∫ s in Ioo 0 t, Real.exp ((ξ ^ 2 + η) * s) • U s := by
  rw [mbodjeDiffusiveState_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_smul, mul_assoc, ← Real.exp_add,
    show -(ξ ^ 2 + η) * t + (ξ ^ 2 + η) * s = -(ξ ^ 2 + η) * (t - s) by ring]

private lemma diffusivePrimitive_eq_intervalIntegral {k : ℝ} {U : ℝ → E} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, Real.exp (k * s) • U s) =
      ∫ s in (0 : ℝ)..t, Real.exp (k * max 0 s) • U (max 0 s) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs; rw [max_eq_right hs.1]

/-- Time continuity of `t ↦ mbodjeDiffusiveState α η U t ξ` on $[0, \infty)$ when $U$ is
continuous on $[0, \infty)$. -/
theorem continuousOn_mbodjeDiffusiveState {α η : ℝ} {U : ℝ → E}
    (hU : ContinuousOn U (Ici 0)) (ξ : ℝ) :
    ContinuousOn (fun t ↦ mbodjeDiffusiveState α η U t ξ) (Ici 0) := by
  let g : ℝ → E := fun s ↦ Real.exp ((ξ ^ 2 + η) * max 0 s) • U (max 0 s)
  have hg_cont : Continuous g := continuous_exp_mul_max_zero_smul (ξ ^ 2 + η) hU
  have hprim : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  have hcont : Continuous fun t : ℝ ↦
      (mbodjeWeight α ξ * Real.exp (-(ξ ^ 2 + η) * t)) • ∫ s in (0 : ℝ)..t, g s :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul hprim
  refine hcont.continuousOn.congr fun t ht ↦ ?_
  rw [mbodjeDiffusiveState_eq_exp_smul_integral, diffusivePrimitive_eq_intervalIntegral ht]

/-- Pointwise differential equation for `mbodjeDiffusiveState` on $(0, \infty)$:
$\frac{\mathrm{d}}{\mathrm{d}t}\varphi(t, \xi) =
-(\xi^2 + \eta)\varphi(t, \xi) + w_\alpha(\xi) U(t)$. -/
theorem mbodjeDiffusiveState_hasDerivAt [CompleteSpace E] {α η t : ℝ} {U : ℝ → E}
    (hU : ContinuousOn U (Ici 0)) (ht : 0 < t) (ξ : ℝ) :
    HasDerivAt (fun s ↦ mbodjeDiffusiveState α η U s ξ)
      (-(ξ ^ 2 + η) • mbodjeDiffusiveState α η U t ξ + mbodjeWeight α ξ • U t) t := by
  let k : ℝ := ξ ^ 2 + η
  let g : ℝ → E := fun s ↦ Real.exp (k * max 0 s) • U (max 0 s)
  have hg_cont : Continuous g := continuous_exp_mul_max_zero_smul k hU
  have hprim := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
    hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hev : (fun y : ℝ ↦ ∫ s in Ioo 0 y, Real.exp (k * s) • U s) =ᶠ[𝓝 t]
      fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, g s := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact diffusivePrimitive_eq_intervalIntegral (mem_Ioi.mp hy).le
  have hI_deriv : HasDerivAt (fun y : ℝ ↦ ∫ s in Ioo 0 y, Real.exp (k * s) • U s)
      (Real.exp (k * t) • U t) t := by
    rw [show Real.exp (k * t) • U t = g t by simp only [g, max_eq_right ht.le]]
    exact hprim.congr_of_eventuallyEq hev
  have hc_deriv : HasDerivAt (fun y : ℝ ↦ mbodjeWeight α ξ * Real.exp (-k * y))
      (-k * (mbodjeWeight α ξ * Real.exp (-k * t))) t := by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-k * y)) (-k * Real.exp (-k * t)) t :=
      (((hasDerivAt_id' t).const_mul (-k)).exp).congr_deriv (by ring)
    exact (hexp.const_mul (mbodjeWeight α ξ)).congr_deriv (by ring)
  have hprod := (hc_deriv.smul hI_deriv).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    mbodjeDiffusiveState_eq_exp_smul_integral α η U y ξ)
  refine hprod.congr_deriv ?_
  have hcancel : (mbodjeWeight α ξ * Real.exp (-k * t)) * Real.exp (k * t) = mbodjeWeight α ξ := by
    rw [mul_assoc, ← Real.exp_add, show -k * t + k * t = 0 by ring, Real.exp_zero, mul_one]
  rw [mbodjeDiffusiveState_eq_exp_smul_integral, smul_smul, hcancel, add_comm]
  congr 1; rw [smul_smul]

/-- Uniqueness for the Mbodje diffusive ODE on $[0, \infty)$ via integrating factor
$\mathrm{e}^{(\xi^2 + \eta)t}$. -/
theorem eq_mbodjeDiffusiveState_of_hasDerivAt [CompleteSpace E] {α η t ξ : ℝ} {U φ : ℝ → E}
    (hU : ContinuousOn U (Ici 0)) (hφ_cont : ContinuousOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hφ_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt φ (-(ξ ^ 2 + η) • φ s + mbodjeWeight α ξ • U s) s)
    (ht : 0 ≤ t) :
    φ t = mbodjeDiffusiveState α η U t ξ := by
  let k : ℝ := ξ ^ 2 + η
  let Δ : ℝ → E := fun s ↦ φ s - mbodjeDiffusiveState α η U s ξ
  let ψ : ℝ → E := fun s ↦ Real.exp (k * s) • Δ s
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((hφ_cont.sub (continuousOn_mbodjeDiffusiveState hU ξ)).mono Icc_subset_Ici_self)
  have hψ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt ψ 0 s := fun s hs ↦ by
    have hΔs : HasDerivAt Δ (-k • Δ s) s := by
      have hd := (hφ_deriv s hs.1).sub
        (mbodjeDiffusiveState_hasDerivAt (α := α) (η := η) hU hs.1 ξ)
      exact hd.congr_deriv (by dsimp only [Δ, k]; rw [add_sub_add_right_eq_sub, ← smul_sub])
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (k * y)) (k * Real.exp (k * s)) s :=
      (((hasDerivAt_id' s).const_mul k).exp).congr_deriv (by ring)
    exact (hexp.smul hΔs).congr_deriv (by
      rw [smul_smul, ← add_smul, show Real.exp (k * s) * -k + k * Real.exp (k * s) = 0 by ring,
        zero_smul])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hψ_cont hψ_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, show ψ 0 = 0 by simp [ψ, Δ, hφ0], sub_zero] at hftc
  have hinv := congr_arg (fun v : E ↦ Real.exp (-k * t) • v) hftc.symm
  dsimp only [ψ] at hinv
  rw [smul_smul, ← Real.exp_add, show -k * t + k * t = 0 by ring, Real.exp_zero, one_smul,
    smul_zero] at hinv
  exact sub_eq_zero.mp hinv

/-- Weighted Bochner integrability of $\xi \mapsto w_\alpha(\xi) \varphi(t, \xi)$ on $\mathbb{R}$
for $0 < \alpha < 1$, $t \ge 0$, and $U$ continuous on $[0, t]$. -/
theorem integrable_mbodjeWeight_smul_mbodjeDiffusiveState {α η t : ℝ}
    {U : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (hU : ContinuousOn U (Icc 0 t)) :
    Integrable (fun ξ : ℝ ↦ mbodjeWeight α ξ • mbodjeDiffusiveState α η U t ξ) volume := by
  let f : ℝ → E := fun s ↦ Real.exp (-η * (t - s)) • U s
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuous_exp_neg_mul_sub η t).continuousOn.smul hU
  have hint := integrable_mbodje_diffusive_state_rl (sub_pos.mpr hα1) (sub_lt_self 1 hα0) ht
    hf_cont
  refine hint.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [f]
  rw [sub_sub_cancel, mbodjeDiffusiveState_eq_smul_integral, smul_smul, ← sq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [smul_smul, ← Real.exp_add]; congr 2; ring

private lemma norm_integral_exp_neg_sq_add_le {η t ξ : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) :
    ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2 + η) * (t - s)) ≤ 2 * max t 1 / (ξ ^ 2 + 1) := by
  rcases le_or_gt (|ξ|) 1 with hle | hgt
  · have hxi_sq : ξ ^ 2 + 1 ≤ 2 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
    have hbound : ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2 + η) * (t - s)) ≤
        ∫ _ in Ioo 0 t, (1 : ℝ) :=
      setIntegral_mono_on (integrableOn_exp_neg_mul_sub (ξ ^ 2 + η) t)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs ↦
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ, hη, sub_pos.mpr hs.2])
    rw [setIntegral_const, Real.volume_real_Ioo_of_le ht, sub_zero, smul_eq_mul, mul_one] at hbound
    rw [le_div_iff₀ (by positivity)]
    calc (∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2 + η) * (t - s))) * (ξ ^ 2 + 1)
        ≤ t * 2 := mul_le_mul hbound hxi_sq (by positivity) ht
      _ ≤ 2 * max t 1 := by linarith [le_max_left t 1]
  · have hxi_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
    have hxi_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hxi_ne
    have hbound : ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2 + η) * (t - s)) ≤
        ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2) * (t - s)) :=
      setIntegral_mono_on (integrableOn_exp_neg_mul_sub (ξ ^ 2 + η) t)
        (integrableOn_exp_neg_mul_sub (ξ ^ 2) t) measurableSet_Ioo fun s hs ↦
        Real.exp_le_exp.mpr (by nlinarith [sub_pos.mpr hs.2, hη])
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r : ℝ ↦ Real.exp (ξ ^ 2 * (r - t)) / ξ ^ 2)
        (Real.exp (-(ξ ^ 2) * (t - s))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (ξ ^ 2 * (r - t)))
          (Real.exp (ξ ^ 2 * (s - t)) * ξ ^ 2) s :=
        (((hasDerivAt_id' s).sub_const t).const_mul (ξ ^ 2)).exp.congr_deriv (by ring)
      refine (h1.div_const (ξ ^ 2)).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hxi_pos.ne', show -(ξ ^ 2) * (t - s) = ξ ^ 2 * (s - t) by ring]
    have heval : ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2) * (t - s)) =
        (1 - Real.exp (-(ξ ^ 2) * t)) / ξ ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_exp_neg_mul_sub (ξ ^ 2) t).intervalIntegrable 0 t),
        sub_self, mul_zero, Real.exp_zero, show ξ ^ 2 * (0 - t) = -(ξ ^ 2) * t by ring]
      ring
    have hle_inv : (1 - Real.exp (-(ξ ^ 2) * t)) / ξ ^ 2 ≤ 1 / ξ ^ 2 := by
      gcongr; linarith [Real.exp_pos (-(ξ ^ 2) * t)]
    have hdiv : 1 / ξ ^ 2 ≤ 2 * max t 1 / (ξ ^ 2 + 1) := by
      rw [div_le_div_iff₀ hxi_pos (by positivity)]
      nlinarith [sq_abs ξ, abs_nonneg ξ, le_max_right t 1]
    exact hbound.trans (heval.le.trans (hle_inv.trans hdiv))

/-- $L^2(\mathbb{R}; E)$ membership of $\xi \mapsto \varphi(t, \xi)$ for $0 < \alpha < 1$,
$\eta \ge 0$, $t \ge 0$, and $U$ continuous on $[0, t]$. -/
theorem memLp_mbodjeDiffusiveState {α η t : ℝ} {U : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hη : 0 ≤ η) (ht : 0 ≤ t) (hU : ContinuousOn U (Icc 0 t)) :
    MemLp (mbodjeDiffusiveState α η U t) 2 volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  have hM_nn : 0 ≤ M := (norm_nonneg (U 0)).trans (hM 0 ⟨le_rfl, ht⟩)
  let I : ℝ → E := fun ξ ↦ ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2 + η) * (t - s)) • U s
  let bound : ℝ → ℝ := fun _ ↦ M
  have hbound_int : Integrable bound (volume.restrict (Ioo 0 t)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hI_cont : Continuous I := by
    refine continuous_iff_continuousAt.mpr fun ξ₀ ↦ continuousAt_of_dominated ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun ξ ↦
        ((continuous_exp_neg_mul_sub (ξ ^ 2 + η) t).continuousOn.smul
          (hU.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
    · refine Eventually.of_forall fun ξ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-(ξ ^ 2 + η) * (t - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ, hη, sub_pos.mpr hs.2])
      exact (mul_le_mul hexp1 (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _) zero_le_one).trans
        (one_mul M).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      exact ((Real.continuous_exp.comp (((continuous_id.pow 2).add continuous_const).neg.mul
        continuous_const)).smul continuous_const).continuousAt
  have haes : AEStronglyMeasurable (mbodjeDiffusiveState α η U t) volume := by
    rw [show mbodjeDiffusiveState α η U t = fun ξ ↦ mbodjeWeight α ξ • I ξ from
      funext (mbodjeDiffusiveState_eq_smul_integral α η U t)]
    exact (aestronglyMeasurable_mbodjeWeight α).smul hI_cont.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haes).mpr ?_
  let C : ℝ := M * (2 * max t 1)
  refine ((integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 zero_lt_one).const_mul (C ^ 2)).mono'
    (haes.norm.pow 2) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mbodjeDiffusiveState_eq_smul_integral, norm_smul,
    Real.norm_of_nonneg (mbodjeWeight_nonneg _ _), mul_pow]
  have hI_norm : ‖I ξ‖ ≤ C / (ξ ^ 2 + 1) := by
    have h1 : ‖I ξ‖ ≤ ∫ s in Ioo 0 t, Real.exp (-(ξ ^ 2 + η) * (t - s)) * M := by
      refine norm_integral_le_of_norm_le ((integrableOn_exp_neg_mul_sub (ξ ^ 2 + η) t).mul_const M)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM s (Ioo_subset_Icc_self hs)) (Real.exp_pos _).le
    rw [integral_mul_const, mul_comm _ M] at h1
    exact h1.trans (by simpa [C, mul_div_assoc'] using
      mul_le_mul_of_nonneg_left (norm_integral_exp_neg_sq_add_le (ξ := ξ) hη ht) hM_nn)
  have hI_sq : ‖I ξ‖ ^ 2 ≤ C ^ 2 / (ξ ^ 2 + 1) ^ 2 := by
    simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hI_norm 2
  have hdiv_sq : (1 : ℝ) / (ξ ^ 2 + 1) ^ 2 ≤ 1 / (ξ ^ 2 + 1) := by
    gcongr; nlinarith [sq_nonneg ξ]
  calc (mbodjeWeight α ξ) ^ 2 * ‖I ξ‖ ^ 2
      ≤ (mbodjeWeight α ξ) ^ 2 * (C ^ 2 / (ξ ^ 2 + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hI_sq (sq_nonneg _)
    _ = C ^ 2 * ((mbodjeWeight α ξ) ^ 2 * (1 / (ξ ^ 2 + 1) ^ 2)) := by ring
    _ ≤ C ^ 2 * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1)) := by
        rw [div_eq_mul_one_div ((mbodjeWeight α ξ) ^ 2) (ξ ^ 2 + 1)]; gcongr

/-- **Mbodje diffusive output theorem**: for $0 < \alpha < 1$, $t \ge 0$, and $U$ continuous on
$[0, t]$, $\mu(\alpha)\int_{\mathbb{R}} w_\alpha(\xi)\varphi(t,\xi)\,\mathrm{d}\xi =
(I^{1-\alpha,\eta} U)(t)$. -/
theorem mbodje_diffusive_expIntegral [CompleteSpace E] {α η t : ℝ} {U : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (hU : ContinuousOn U (Icc 0 t)) :
    mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η U t ξ =
      riemannLiouvilleExpIntegral (1 - α) η U t := by
  let f : ℝ → E := fun s ↦ Real.exp (-η * (t - s)) • U s
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuous_exp_neg_mul_sub η t).continuousOn.smul hU
  have hrep := mbodje_diffusive_riemannLiouvilleIntegral (sub_pos.mpr hα1) (sub_lt_self 1 hα0) ht
    hf_cont
  rw [mbodjeConstant_one_sub] at hrep
  have hLHS : ∫ ξ : ℝ, (mbodjeWeight (1 - (1 - α)) ξ) ^ 2 •
        ∫ s in Ioo 0 t, Real.exp (-(t - s) * ξ ^ 2) • f s =
      ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η U t ξ := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [f]
    rw [sub_sub_cancel, mbodjeDiffusiveState_eq_smul_integral, smul_smul, ← sq]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [smul_smul, ← Real.exp_add]; congr 2; ring
  have hRHS : ∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • f s =
      riemannLiouvilleExpIntegral (1 - α) η U t := by
    rw [riemannLiouvilleExpIntegral_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [f]; rw [smul_smul, smul_smul, div_eq_inv_mul]; congr 1; ring
  change mbodjeConstant α • (∫ ξ : ℝ, (mbodjeWeight (1 - (1 - α)) ξ) ^ 2 •
      ∫ s in Ioo 0 t, Real.exp (-(t - s) * ξ ^ 2) • f s) =
    ∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • f s at hrep
  rwa [hLHS, hRHS] at hrep

/-- Specialization of `mbodje_diffusive_expIntegral` at $\eta = 0$:
$\mu(\alpha) \int_{\mathbb{R}} w_\alpha(\xi) \varphi(t, \xi)\,\mathrm{d}\xi =
(I_{0^+}^{1 - \alpha} U)(t)$. -/
theorem mbodje_diffusive_rlIntegral_zero [CompleteSpace E] {α t : ℝ} {U : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (hU : ContinuousOn U (Icc 0 t)) :
    mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α 0 U t ξ =
      riemannLiouvilleIntegral (1 - α) 0 U t := by
  simpa using mbodje_diffusive_expIntegral (η := 0) hα0 hα1 ht hU

/-- Mbodje diffusive output theorem in exponentially tempered Caputo derivative form:
$\mu(\alpha) \int_{\mathbb{R}} w_\alpha(\xi) \varphi_{U'}(t, \xi)\,\mathrm{d}\xi =
(\partial_t^{\alpha,\eta} U)(t)$ for $U \in C^1([0, t]; E)$. -/
theorem mbodje_diffusive_caputoExpDeriv [CompleteSpace E] {α η t : ℝ} {U : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (hU : ContDiffOn ℝ 1 U (Icc 0 t)) :
    mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η (deriv U) t ξ =
      caputoExpDeriv α η U t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let V : ℝ → E := derivWithin U (Icc 0 t)
    have hV_eq : EqOn V (deriv U) (Ioo 0 t) := fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hrep := mbodje_diffusive_expIntegral (η := η) hα0 hα1 ht
      (hU.continuousOn_derivWithin (uniqueDiffOn_Icc ht_pos) le_rfl)
    have hL : (∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η V t ξ) =
        ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η (deriv U) t ξ :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [mbodjeDiffusiveState_congr hV_eq ξ])
    have hR : riemannLiouvilleExpIntegral (1 - α) η V t = caputoExpDeriv α η U t := by
      rw [caputoExpDeriv_def]; exact riemannLiouvilleExpIntegral_congr hV_eq
    change mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • mbodjeDiffusiveState α η V t ξ =
      riemannLiouvilleExpIntegral (1 - α) η V t at hrep
    rwa [hL, hR] at hrep

end MbodjeDiffusiveState

/-! ### Shifted Slit-Plane Resolvent Identity and $L^2(\mathbb{R}; H)$ Identities -/

section ShiftedSlitPlaneResolvent

/-- Characterization of the shifted slit plane:
$(\eta : \mathbb{C}) + z \in \mathbb{C} \setminus (-\infty, 0]$ iff
$\mathrm{Re}(z) + \eta > 0$ or $\mathrm{Im}(z) \ne 0$. -/
theorem add_ofReal_mem_slitPlane_iff (η : ℝ) (z : ℂ) :
    ((η : ℂ) + z) ∈ Complex.slitPlane ↔ 0 < z.re + η ∨ z.im ≠ 0 := by
  rw [Complex.mem_slitPlane_iff, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, zero_add, add_comm η z.re]

/-- Integrability of $\xi \mapsto w_\alpha(\xi)^2 / (\xi^2 + \eta + z)$ on $\mathbb{R}$
whenever $\mathrm{Re}(z) + \eta > 0$ or $\mathrm{Im}(z) \ne 0$. -/
theorem integrable_mbodjeWeight_sq_div_sq_add_eta_complex {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) :
    Integrable (fun ξ : ℝ ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z))
      volume := by
  simpa only [add_assoc] using integrable_mbodjeWeight_sq_div_sq_add_complex hα0 hα1
    ((add_ofReal_mem_slitPlane_iff η z).mpr hz)

/-- **Shifted slit-plane Mbodje resolvent identity**:
$\int_{\mathbb{R}} \frac{w_\alpha(\xi)^2}{\xi^2 + \eta + z}\,\mathrm{d}\xi
= \mu(\alpha)^{-1} (\eta + z)^{\alpha - 1}$ for $\mathrm{Re}(z) + \eta > 0$ or
$\mathrm{Im}(z) \ne 0$. -/
theorem integral_mbodjeWeight_sq_div_sq_add_eta_complex {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) :
    ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z) =
      ((mbodjeConstant α : ℝ) : ℂ)⁻¹ * ((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ) := by
  have hid := integral_mbodjeWeight_sq_div_sq_add_complex hα0 hα1
    ((add_ofReal_mem_slitPlane_iff η z).mpr hz)
  have hc : ((mbodjeConstant α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mbodjeConstant_ne_zero hα0 hα1)
  have heq : (∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + ((η : ℂ) + z))) =
      ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z) := by
    simp_rw [add_assoc]
  rw [← heq, ← hid, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Shifted slit-plane Mbodje resolvent identity for $\eta \ge 0$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem integral_mbodjeWeight_sq_div_sq_add_eta_complex_of_slitPlane {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z) =
      ((mbodjeConstant α : ℝ) : ℂ)⁻¹ * ((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ) :=
  integral_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1
    ((add_ofReal_mem_slitPlane_iff η z).mp (TauCeti.ofReal_add_mem_slitPlane hz hη))

/-- Squared shifted slit-plane Mbodje resolvent identity obtained by complex differentiation:
$\int_{\mathbb{R}} \frac{w_\alpha(\xi)^2}{(\xi^2 + \eta + z)^2}\,\mathrm{d}\xi
= \mu(\alpha)^{-1} (1 - \alpha) (\eta + z)^{\alpha - 2}$. -/
theorem integral_mbodjeWeight_sq_div_sq_add_eta_sq_complex {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) :
    ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z) ^ 2 =
      ((mbodjeConstant α : ℝ) : ℂ)⁻¹ *
        (((1 - α : ℝ) : ℂ) * ((η : ℂ) + z) ^ ((α - 2 : ℝ) : ℂ)) := by
  let w : ℂ := (η : ℂ) + z
  have hw : w ∈ Complex.slitPlane := (add_ofReal_mem_slitPlane_iff η z).mpr hz
  have hL := (hasDerivAt_integral_mbodjeWeight_sq_div_sq_add_complex hα0 hα1 hw).const_mul
    ((mbodjeConstant α : ℝ) : ℂ)
  have hR : HasDerivAt (fun u : ℂ ↦ u ^ ((α - 1 : ℝ) : ℂ))
      (((α - 1 : ℝ) : ℂ) * w ^ (((α - 1 : ℝ) : ℂ) - 1)) w := by
    simpa using (hasDerivAt_id w).cpow_const hw
  have heq : (fun u : ℂ ↦ ((mbodjeConstant α : ℝ) : ℂ) *
      ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + u)) =ᶠ[𝓝 w]
      fun u : ℂ ↦ u ^ ((α - 1 : ℝ) : ℂ) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with u hu
    exact integral_mbodjeWeight_sq_div_sq_add_complex hα0 hα1 hu
  have hneg := congr_arg Neg.neg ((hL.congr_of_eventuallyEq heq.symm).unique hR)
  rw [mul_neg, neg_neg, show (((α - 1 : ℝ) : ℂ) - 1) = ((α - 2 : ℝ) : ℂ) by push_cast; ring,
    show -(((α - 1 : ℝ) : ℂ) * w ^ ((α - 2 : ℝ) : ℂ)) =
      ((1 - α : ℝ) : ℂ) * w ^ ((α - 2 : ℝ) : ℂ) by push_cast; ring] at hneg
  have hc : ((mbodjeConstant α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mbodjeConstant_ne_zero hα0 hα1)
  have heq_sq : (∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + w) ^ 2) =
      ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z) ^ 2 := by
    simp_rw [w, add_assoc]
  rw [← heq_sq, ← hneg, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Real squared shifted Mbodje resolvent identity for $a + \eta > 0$:
$\mu(\alpha) \int_{\mathbb{R}} \frac{w_\alpha(\xi)^2}{(\xi^2 + \eta + a)^2}\,\mathrm{d}\xi =
(1 - \alpha)(\eta + a)^{\alpha - 2}$. -/
theorem integral_mbodjeWeight_sq_div_sq_add_eta_sq {α η a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 < a + η) :
    mbodjeConstant α * ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + a) ^ 2 =
      (1 - α) * (η + a) ^ (α - 2) := by
  have hmul := congr_arg (fun w : ℂ ↦ ((mbodjeConstant α : ℝ) : ℂ) * w)
    (integral_mbodjeWeight_sq_div_sq_add_eta_sq_complex (η := η) (z := (a : ℂ)) hα0 hα1
      (Or.inl (by simpa using ha)))
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mbodjeConstant_ne_zero hα0 hα1)),
    one_mul] at hmul
  have hL : ((mbodjeConstant α : ℝ) : ℂ) *
      ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + (a : ℂ)) ^ 2 =
      ((mbodjeConstant α * ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + a) ^ 2 : ℝ) : ℂ) := by
    push_cast; congr 1; rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by push_cast; rfl)
  have hR : ((1 - α : ℝ) : ℂ) * ((η : ℂ) + (a : ℂ)) ^ ((α - 2 : ℝ) : ℂ) =
      (((1 - α) * (η + a) ^ (α - 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_cpow (by linarith : 0 ≤ η + a)]; push_cast; rfl
  rw [hL, hR] at hmul
  exact Complex.ofReal_inj.mp hmul

private lemma exists_pos_mul_one_add_sq_le_norm_sq_add_eta {η : ℝ} {z : ℂ}
    (hz : 0 < z.re + η ∨ z.im ≠ 0) :
    ∃ c > 0, ∀ ξ : ℝ, c * (1 + ξ ^ 2) ≤ ‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖ := by
  obtain ⟨c, hc, hbound⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add
    ((add_ofReal_mem_slitPlane_iff η z).mpr hz)
  refine ⟨c, hc, fun ξ ↦ ?_⟩
  simpa only [Complex.ofReal_add, Complex.ofReal_pow, add_comm, add_left_comm, add_assoc] using
    hbound (ξ ^ 2) (sq_nonneg ξ)

private lemma norm_sq_mbodjeWeight_div_add_sq_add_le {α η : ℝ} {z : ℂ} {c : ℝ}
    (hc : 0 < c) (hbound : ∀ ξ : ℝ, c * (1 + ξ ^ 2) ≤ ‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖) (ξ : ℝ) :
    ‖((mbodjeWeight α ξ : ℝ) : ℂ) / (z + ((ξ ^ 2 + η : ℝ) : ℂ))‖ ^ 2 ≤
      (c ^ 2)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (1 + ξ ^ 2) ^ 2) := by
  have hlow := hbound ξ
  have hpos : 0 < c * (1 + ξ ^ 2) := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mbodjeWeight_nonneg _ _), div_pow]
  calc (mbodjeWeight α ξ) ^ 2 / ‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2
      ≤ (mbodjeWeight α ξ) ^ 2 / (c * (1 + ξ ^ 2)) ^ 2 := by gcongr
    _ = (c ^ 2)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (1 + ξ ^ 2) ^ 2) := by
        rw [mul_pow]; field_simp [hc.ne']

/-- $L^2(\mathbb{R}; \mathbb{C})$ membership of the scalar diffusive resolvent weight
$\xi \mapsto w_\alpha(\xi) / (z + \xi^2 + \eta)$. -/
theorem memLp_mbodjeWeight_div_add_sq_add {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 0 < z.re + η ∨ z.im ≠ 0) :
    MemLp (fun ξ : ℝ ↦ ((mbodjeWeight α ξ : ℝ) : ℂ) / (z + ((ξ ^ 2 + η : ℝ) : ℂ))) 2 volume := by
  have hm : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((mbodjeWeight α ξ : ℝ) : ℂ) / (z + ((ξ ^ 2 + η : ℝ) : ℂ))) volume :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_mbodjeWeight α)).div
      (measurable_const.add (Complex.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const 2).add_const η)))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_one_add_sq_le_norm_sq_add_eta hz
  refine ((integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 zero_lt_one).const_mul (c ^ 2)⁻¹).mono'
    (hm.norm.pow 2) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := norm_sq_mbodjeWeight_div_add_sq_add_le (α := α) hc hbound ξ
  have hsq : (1 : ℝ) + ξ ^ 2 ≤ (1 + ξ ^ 2) ^ 2 := by nlinarith [sq_nonneg ξ]
  calc ‖((mbodjeWeight α ξ : ℝ) : ℂ) / (z + ((ξ ^ 2 + η : ℝ) : ℂ))‖ ^ 2
      ≤ (c ^ 2)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (1 + ξ ^ 2) ^ 2) := h1
    _ ≤ (c ^ 2)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1)) := by
        rw [add_comm 1 (ξ ^ 2)] at hsq ⊢; gcongr

section HilbertResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- $L^2(\mathbb{R}; H)$ membership of the diffusive resolvent mode
$\xi \mapsto \frac{w_\alpha(\xi)}{z + \xi^2 + \eta} u$. -/
theorem memLp_mbodjeResolvent_smul {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 0 < z.re + η ∨ z.im ≠ 0) (u : H) :
    MemLp (fun ξ : ℝ ↦ (((mbodjeWeight α ξ : ℝ) : ℂ) / (z + ((ξ ^ 2 + η : ℝ) : ℂ))) • u) 2
      volume := by
  have hbase := memLp_mbodjeWeight_div_add_sq_add hα0 hα1 hz
  refine (memLp_two_iff_integrable_sq_norm (hbase.aestronglyMeasurable.smul_const u)).mpr
    (((memLp_two_iff_integrable_sq_norm hbase.aestronglyMeasurable).mp hbase).mul_const
      (‖u‖ ^ 2) |>.congr (ae_of_all _ fun ξ ↦ by dsimp only; rw [norm_smul, mul_pow]))

private lemma add_sq_add_eta_ne_zero {η : ℝ} {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) (ξ : ℝ) :
    z + ((ξ ^ 2 + η : ℝ) : ℂ) ≠ 0 := by
  have hmem : ((ξ ^ 2 + η : ℝ) : ℂ) + z ∈ Complex.slitPlane :=
    (add_ofReal_mem_slitPlane_iff (ξ ^ 2 + η) z).mpr (by
      rcases hz with hre | him
      · exact Or.inl (by linarith [sq_nonneg ξ])
      · exact Or.inr him)
  simpa only [add_comm] using Complex.slitPlane_ne_zero hmem

private lemma conj_add_sq_add_eta (η : ℝ) (z : ℂ) (ξ : ℝ) :
    (starRingEnd ℂ) (z + ((ξ ^ 2 + η : ℝ) : ℂ)) = (ξ : ℂ) ^ 2 + (η : ℂ) + star z := by
  rw [map_add, Complex.conj_ofReal, ← Complex.star_def]; push_cast; ring

private lemma ae_eq_mbodjeResolvent_smul {α η : ℝ} {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0)
    {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    ∀ᵐ ξ ∂volume,
      Φ ξ = (((mbodjeWeight α ξ : ℝ) : ℂ) / (z + ((ξ ^ 2 + η : ℝ) : ℂ))) • u := by
  filter_upwards [hΦ] with ξ hξ
  have h1 := congr_arg (fun v : H ↦ (z + ((ξ ^ 2 + η : ℝ) : ℂ))⁻¹ • v) hξ
  rwa [smul_smul, inv_mul_cancel₀ (add_sq_add_eta_ne_zero hz ξ), one_smul,
    ← Complex.coe_smul, smul_smul, inv_mul_eq_div] at h1

/-- Construction of an $L^2(\mathbb{R}; H)$ element solving
$(z + \xi^2 + \eta)\Phi(\xi) = w_\alpha(\xi) u$ almost everywhere. -/
theorem memLp_mbodjeResolvent_toLp_ae_eq {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : 0 < z.re + η ∨ z.im ≠ 0) (u : H) :
    ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) •
      ((memLp_mbodjeResolvent_smul hα0 hα1 hz u).toLp _ ξ) = (mbodjeWeight α ξ : ℝ) • u := by
  filter_upwards [(memLp_mbodjeResolvent_smul hα0 hα1 hz u).coeFn_toLp] with ξ hξ
  rw [hξ, smul_smul, mul_div_cancel₀ _ (add_sq_add_eta_ne_zero hz ξ), Complex.coe_smul]

/-- Weighted output integral of an $L^2(\mathbb{R}; H)$ diffusive resolvent solution:
$\mu(\alpha) \int_{\mathbb{R}} w_\alpha(\xi)\,\Phi(\xi)\,\mathrm{d}\xi =
(\eta + z)^{\alpha - 1} u$. -/
theorem mbodjeResolvent_output_integral [CompleteSpace H] {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    mbodjeConstant α • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ =
      (((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)) • u := by
  have heq : (∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ) =
      ∫ ξ : ℝ, ((((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z)) • u := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_mbodjeResolvent_smul hz hΦ] with ξ hξ
    rw [hξ, ← Complex.coe_smul, smul_smul]; congr 1
    rw [mul_div_assoc', ← sq, Complex.ofReal_pow,
      show z + ((ξ ^ 2 + η : ℝ) : ℂ) = (ξ : ℂ) ^ 2 + (η : ℂ) + z by push_cast; ring]
  rw [heq, integral_smul_const, ← Complex.coe_smul, smul_smul,
    integral_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mbodjeConstant_ne_zero hα0 hα1)), one_mul]

/-- Integrability of $\xi \mapsto (\xi^2 + \eta)\|\Phi(\xi)\|^2$ for any $L^2(\mathbb{R}; H)$
solution of $(z + \xi^2 + \eta)\Phi(\xi) = w_\alpha(\xi) u$. -/
theorem integrable_sq_add_eta_mul_norm_sq_mbodjeResolvent {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    Integrable (fun ξ : ℝ ↦ (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2) volume := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_one_add_sq_le_norm_sq_add_eta hz
  have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2) volume :=
    ((measurable_id.pow_const 2).add_const η).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable Φ).norm.pow 2)
  refine ((integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 zero_lt_one).const_mul
    ((1 + |η|) * (‖u‖ ^ 2 / c ^ 2))).mono' hm ?_
  filter_upwards [ae_eq_mbodjeResolvent_smul hz hΦ] with ξ hξ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖Φ ξ‖)), hξ, norm_smul, mul_pow]
  have habs : |ξ ^ 2 + η| ≤ (1 + |η|) * (1 + ξ ^ 2) := (abs_add_le _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_nonneg η, sq_nonneg ξ])
  have hnorm := mul_le_mul_of_nonneg_right
    (norm_sq_mbodjeWeight_div_add_sq_add_le (α := α) hc hbound ξ) (sq_nonneg ‖u‖)
  calc |ξ ^ 2 + η| * (‖((mbodjeWeight α ξ : ℝ) : ℂ) / (z + ((ξ ^ 2 + η : ℝ) : ℂ))‖ ^ 2 * ‖u‖ ^ 2)
      ≤ ((1 + |η|) * (1 + ξ ^ 2)) *
          ((c ^ 2)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (1 + ξ ^ 2) ^ 2) * ‖u‖ ^ 2) :=
        mul_le_mul habs hnorm (by positivity) (by positivity)
    _ = ((1 + |η|) * (‖u‖ ^ 2 / c ^ 2)) * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1)) := by
        have h1 : 1 + ξ ^ 2 ≠ 0 := by positivity
        rw [add_comm 1 (ξ ^ 2)] at h1 ⊢; field_simp [h1]

private lemma cpow_ofReal_add_star {α η : ℝ} {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) :
    ((η : ℂ) + star z) ^ ((α - 1 : ℝ) : ℂ) =
      star (((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)) := by
  have hconj := Complex.conj_cpow ((η : ℂ) + z) ((α - 1 : ℝ) : ℂ)
    (Complex.slitPlane_arg_ne_pi ((add_ofReal_mem_slitPlane_iff η z).mpr hz))
  simpa only [Complex.star_def, map_add, Complex.conj_ofReal] using hconj

/-- **Complex diffusive resolvent energy identity**:
$\mu(\alpha)\Bigl(z \|\Phi\|_{L^2}^2 +
\int_{\mathbb{R}} (\xi^2 + \eta)\|\Phi(\xi)\|^2\,\mathrm{d}\xi\Bigr) =
(\eta + \overline{z})^{\alpha - 1} \|u\|^2$. -/
theorem mbodjeResolvent_energy_integral {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    ((mbodjeConstant α : ℝ) : ℂ) *
        (z * ((‖Φ‖ ^ 2 : ℝ) : ℂ) + ((∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((η : ℂ) + star z) ^ ((α - 1 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  have hz_star : 0 < (star z).re + η ∨ (star z).im ≠ 0 := by
    simpa [Complex.star_def, Complex.conj_re, Complex.conj_im] using hz
  have hint_l2 : Integrable (fun ξ : ℝ ↦ ((‖Φ ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
    Integrable.congr (L2.integrable_inner Φ Φ) (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl)
  have hnorm_sq : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = ∫ ξ : ℝ, ((‖Φ ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hre : ‖Φ‖ ^ 2 = RCLike.re ⟪Φ, Φ⟫ := InnerProductSpace.norm_sq_eq_re_inner Φ
    have hin : ⟪Φ, Φ⟫ = ((∫ ξ : ℝ, ‖Φ ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl)
    rw [hre, hin]; simp only [RCLike.re_to_complex, Complex.ofReal_re, integral_complex_ofReal]
  have hint_damp : Integrable (fun ξ : ℝ ↦ (((ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp
      (integrable_sq_add_eta_mul_norm_sq_mbodjeResolvent hα0 hα1 hz hΦ)
  have hcomb : z * ((‖Φ‖ ^ 2 : ℝ) : ℂ) + ((∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ ξ : ℝ, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) * ((‖Φ ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm_sq, ← integral_const_mul, ← integral_complex_ofReal,
      ← integral_add (hint_l2.const_mul z) hint_damp]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by push_cast; ring)
  have heq : (∫ ξ : ℝ, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) * ((‖Φ ξ‖ ^ 2 : ℝ) : ℂ)) =
      (∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + star z)) *
        ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hΦ, ae_eq_mbodjeResolvent_smul hz hΦ] with ξ hξ₁ hξ₂
    have hinner : (z + ((ξ ^ 2 + η : ℝ) : ℂ)) * ((‖Φ ξ‖ ^ 2 : ℝ) : ℂ) =
        ⟪Φ ξ, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ⟫ := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [hinner, hξ₁, hξ₂, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, map_div₀, conj_add_sq_add_eta, Complex.conj_ofReal]
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow]; ring
  rw [hcomb, heq, ← mul_assoc, integral_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz_star,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mbodjeConstant_ne_zero hα0 hα1)),
    one_mul]

/-- Real part of the diffusive resolvent energy identity:
$\mu(\alpha)\Bigl(\mathrm{Re}(z)\,\|\Phi\|_{L^2}^2 +
\int_{\mathbb{R}} (\xi^2 + \eta)\|\Phi(\xi)\|^2\,\mathrm{d}\xi\Bigr) =
\mathrm{Re}\bigl((\eta + z)^{\alpha - 1}\bigr) \|u\|^2$. -/
theorem mbodjeResolvent_energy_re {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    mbodjeConstant α * (z.re * ‖Φ‖ ^ 2 + ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2) =
      (((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)).re * ‖u‖ ^ 2 := by
  have hid := congr_arg Complex.re (mbodjeResolvent_energy_integral hα0 hα1 hz hΦ)
  rw [cpow_ofReal_add_star hz] at hid
  simpa [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    ← Complex.ofReal_pow] using hid

/-- Imaginary part of the diffusive resolvent energy identity:
$\mu(\alpha)\,\mathrm{Im}(z)\,\|\Phi\|_{L^2}^2 =
-\mathrm{Im}\bigl((\eta + z)^{\alpha - 1}\bigr) \|u\|^2$. -/
theorem mbodjeResolvent_energy_im {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : 0 < z.re + η ∨ z.im ≠ 0) {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    mbodjeConstant α * (z.im * ‖Φ‖ ^ 2) =
      -(((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)).im * ‖u‖ ^ 2 := by
  have hid := congr_arg Complex.im (mbodjeResolvent_energy_integral hα0 hα1 hz hΦ)
  rw [cpow_ofReal_add_star hz] at hid
  simpa [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im,
    ← Complex.ofReal_pow] using hid

/-- **Two-point $L^2(\mathbb{R}; H)$ diffusive resolvent inner-product identity**:
$\mu(\alpha)\langle \Phi_1, \Phi_2\rangle_{L^2} =
\frac{(\eta + \overline{z_1})^{\alpha - 1} - (\eta + z_2)^{\alpha - 1}}{z_2 - \overline{z_1}}
\langle u, v\rangle_H$. -/
theorem inner_mbodjeResolvent {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.re + η ∨ z₁.im ≠ 0) (hz₂ : 0 < z₂.re + η ∨ z₂.im ≠ 0)
    (hz₁₂ : star z₁ ≠ z₂) {u v : H} {Φ₁ Φ₂ : Lp H 2 volume}
    (hΦ₁ : ∀ᵐ ξ ∂volume, (z₁ + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ₁ ξ = (mbodjeWeight α ξ : ℝ) • u)
    (hΦ₂ : ∀ᵐ ξ ∂volume, (z₂ + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ₂ ξ = (mbodjeWeight α ξ : ℝ) • v) :
    ((mbodjeConstant α : ℝ) : ℂ) * ⟪Φ₁, Φ₂⟫ =
      ((((η : ℂ) + star z₁) ^ ((α - 1 : ℝ) : ℂ) - ((η : ℂ) + z₂) ^ ((α - 1 : ℝ) : ℂ)) /
        (z₂ - star z₁)) * ⟪u, v⟫ := by
  have hz₁_star : 0 < (star z₁).re + η ∨ (star z₁).im ≠ 0 := by
    simpa [Complex.star_def, Complex.conj_re, Complex.conj_im] using hz₁
  have hsub_ne : z₂ - star z₁ ≠ 0 := sub_ne_zero.mpr hz₁₂.symm
  have hinner_eq : ⟪Φ₁, Φ₂⟫ =
      ((z₂ - star z₁)⁻¹ *
        ((∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + star z₁)) -
          ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (η : ℂ) + z₂))) *
        ⟪u, v⟫ := by
    rw [L2.inner_def,
      ← integral_sub (integrable_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz₁_star)
        (integrable_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz₂),
      ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_mbodjeResolvent_smul hz₁ hΦ₁,
      ae_eq_mbodjeResolvent_smul hz₂ hΦ₂] with ξ hξ₁ hξ₂
    have hne1 : (ξ : ℂ) ^ 2 + (η : ℂ) + star z₁ ≠ 0 := by
      have h1 := (map_ne_zero (starRingEnd ℂ)).mpr (add_sq_add_eta_ne_zero hz₁ ξ)
      rwa [conj_add_sq_add_eta] at h1
    have hne2 : (ξ : ℂ) ^ 2 + (η : ℂ) + z₂ ≠ 0 := by
      have h2 := add_sq_add_eta_ne_zero hz₂ ξ
      rwa [show z₂ + ((ξ ^ 2 + η : ℝ) : ℂ) = (ξ : ℂ) ^ 2 + (η : ℂ) + z₂ by push_cast; ring] at h2
    rw [hξ₁, hξ₂, inner_smul_left, inner_smul_right, map_div₀, conj_add_sq_add_eta,
      show z₂ + ((ξ ^ 2 + η : ℝ) : ℂ) = (ξ : ℂ) ^ 2 + (η : ℂ) + z₂ by push_cast; ring,
      Complex.conj_ofReal]
    push_cast; field_simp [hsub_ne, hne1, hne2]; ring
  rw [hinner_eq, integral_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz₁_star,
    integral_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz₂]
  have hc : ((mbodjeConstant α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mbodjeConstant_ne_zero hα0 hα1)
  field_simp [hc, hsub_ne]

/-- Exact $L^2(\mathbb{R}; H)$ norm-squared formula for non-real $z$:
$\mu(\alpha)\|\Phi\|_{L^2}^2 =
-\frac{\mathrm{Im}((\eta + z)^{\alpha - 1})}{\mathrm{Im}(z)} \|u\|^2$. -/
theorem norm_sq_mbodjeResolvent_of_im_ne_zero {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : z.im ≠ 0) {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume, (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    mbodjeConstant α * ‖Φ‖ ^ 2 =
      -(((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)).im / z.im * ‖u‖ ^ 2 := by
  have him := mbodjeResolvent_energy_im hα0 hα1 (Or.inr hz) hΦ
  rw [div_mul_eq_mul_div, eq_div_iff hz]; linarith [him]

/-- Exact $L^2(\mathbb{R}; H)$ norm-squared formula for real shift $z = a \in \mathbb{R}$ with
$a + \eta > 0$:
$\mu(\alpha)\|\Phi\|_{L^2}^2 = (1 - \alpha)(\eta + a)^{\alpha - 2}\|u\|^2$. -/
theorem norm_sq_mbodjeResolvent_ofReal {α η a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a + η)
    {u : H} {Φ : Lp H 2 volume}
    (hΦ : ∀ᵐ ξ ∂volume,
      ((a : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ = (mbodjeWeight α ξ : ℝ) • u) :
    mbodjeConstant α * ‖Φ‖ ^ 2 = (1 - α) * (η + a) ^ (α - 2) * ‖u‖ ^ 2 := by
  have hz : 0 < (a : ℂ).re + η ∨ (a : ℂ).im ≠ 0 := Or.inl (by simpa using ha)
  have hre : ‖Φ‖ ^ 2 = RCLike.re ⟪Φ, Φ⟫ := InnerProductSpace.norm_sq_eq_re_inner Φ
  have hin : ⟪Φ, Φ⟫ =
      (((∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + a) ^ 2) * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_mbodjeResolvent_smul hz hΦ] with ξ hξ
    have hconj : (starRingEnd ℂ) ((a : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ)) =
        ((ξ ^ 2 + η + a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, Complex.conj_ofReal]; push_cast; ring
    rw [hξ, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, map_div₀, hconj,
      Complex.conj_ofReal, show (a : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ) = ((ξ ^ 2 + η + a : ℝ) : ℂ) by
        push_cast; ring]
    simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_pow]; ring
  rw [hre, hin]
  change mbodjeConstant α * ((∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + a) ^ 2) * ‖u‖ ^ 2) =
    (1 - α) * (η + a) ^ (α - 2) * ‖u‖ ^ 2
  rw [← mul_assoc, integral_mbodjeWeight_sq_div_sq_add_eta_sq hα0 hα1 ha]

end HilbertResolvent

end ShiftedSlitPlaneResolvent

/-! ### Concrete Non-Vacuity and Off-Slit Sharpness Witnesses -/

section Witnesses

/-- Concrete constant-input witness at $\alpha = 1/2$, $\eta = 0$, $t = 1$, and $U(t) = 1$:
both the Mbodje diffusive output and the Riemann–Liouville half-integral equal
$2 / \sqrt{\pi}$. -/
theorem mbodje_diffusive_expIntegral_const_one_half :
    mbodjeConstant (1 / 2) • ∫ ξ : ℝ, mbodjeWeight (1 / 2) ξ •
        mbodjeDiffusiveState (1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) 1 ξ =
      2 / Real.sqrt Real.pi ∧
    riemannLiouvilleExpIntegral (1 - 1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) 1 =
      2 / Real.sqrt Real.pi := by
  have hrl : riemannLiouvilleExpIntegral (1 - 1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) 1 =
      2 / Real.sqrt Real.pi := by
    rw [riemannLiouvilleExpIntegral_eta_zero, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      riemannLiouvilleIntegral_const (by norm_num) zero_le_one (1 : ℝ)]
    simp only [sub_zero, Real.one_rpow, smul_eq_mul, mul_one]
    rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  exact ⟨(mbodje_diffusive_expIntegral (α := 1 / 2) (η := 0) (U := fun _ : ℝ ↦ (1 : ℝ))
    (by norm_num) (by norm_num) zero_le_one continuousOn_const).trans hrl, hrl⟩

/-- Off-slit sharpness witness at $\eta = 0$, $z = -1$:
$\xi \mapsto w_\alpha(\xi)^2 / (\xi^2 + 0 + (-1))$ is not Lebesgue integrable on $\mathbb{R}$. -/
theorem not_integrable_mbodjeWeight_sq_div_sq_add_eta_complex_neg_one (α : ℝ) :
    ¬ Integrable (fun ξ : ℝ ↦
      (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + ((0 : ℝ) : ℂ) + (-1))) volume := by
  simpa using not_integrable_mbodjeWeight_sq_div_sq_add_complex_neg_one α

/-- Real off-slit sharpness witness at $\eta = 0$, $z = -1$:
$\xi \mapsto w_\alpha(\xi)^2 / (\xi^2 + 0 + (-1))$ is not Lebesgue integrable on $\mathbb{R}$. -/
theorem not_integrable_mbodjeWeight_sq_div_sq_add_zero_neg_one (α : ℝ) :
    ¬ Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 0 + (-1))) volume := fun h ↦
  not_integrable_mbodjeWeight_sq_div_sq_add_eta_complex_neg_one α
    ((Complex.ofRealCLM.integrable_comp h).congr (ae_of_all _ fun ξ ↦ by
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; rfl))

/-- Concrete nonzero $L^2(\mathbb{R}; \mathbb{C})$ diffusive resolvent witness at $\alpha = 1/2$,
$\eta = 1$, $z = 1$, and $u = 1$. -/
theorem mbodjeResolvent_nonempty_witness :
    ∃ Φ : Lp ℂ 2 (volume : Measure ℝ),
      Φ ≠ 0 ∧ mbodjeConstant (1 / 2) * ‖Φ‖ ^ 2 = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hz : 0 < (1 : ℂ).re + 1 ∨ (1 : ℂ).im ≠ 0 := Or.inl (by norm_num)
  have hmem := memLp_mbodjeResolvent_smul (H := ℂ) (α := 1 / 2) (η := 1) (z := (1 : ℂ))
    (by norm_num) (by norm_num) hz (1 : ℂ)
  set Φ : Lp ℂ 2 volume := hmem.toLp _
  have hnorm := norm_sq_mbodjeResolvent_ofReal (H := ℂ) (α := 1 / 2) (η := 1) (a := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (memLp_mbodjeResolvent_toLp_ae_eq (by norm_num) (by norm_num) hz (1 : ℂ))
  change mbodjeConstant (1 / 2) * ‖Φ‖ ^ 2 = _ at hnorm
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num,
    show (1 / 2 - 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, norm_one, one_pow, mul_one] at hnorm
  refine ⟨Φ, fun h0 ↦ ?_, hnorm⟩
  rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hnorm
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  linarith

end Witnesses

end MeasureTheory

end
