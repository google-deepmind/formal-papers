module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Linear Caputo Fractional Differential Systems and Matignon Sectorial Stability

Develops the endpoint-singular Caputo–Volterra right-inverse on real Banach spaces, causal shifted
Mittag-Leffler eigenfunctions of the Caputo fractional derivative, linear Caputo differential
equations with global uniqueness via the weakly singular fractional Gronwall inequality, and
Matignon's sectorial asymptotic stability theorem ($|\arg \lambda| > \pi \mu / 2$, $0 < \mu < 1$)
with algebraic $O((1 + (t - a))^{-\beta})$ decay ($0 < \beta < \mu$) for arbitrary real square
matrices, including non-diagonalizable Jordan blocks.

## Main declarations

- `MeasureTheory.integrableOn_Ioo_of_norm_le_sub_rpow`,
  `MeasureTheory.riemannLiouvilleIntegrable_one_sub_of_norm_le_sub_rpow`,
  `MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv`: endpoint-singular
  Beta integrability and Caputo–Volterra right-inverse for $0 < \mu < 1$.
- `Real.causalMittagLeffler`, `MeasureTheory.caputoDeriv_causalMittagLeffler`: causal
  Mittag-Leffler eigenmodes and exact Caputo eigenvalue law.
- `ODE.IsCaputoLinearSol`, `ODE.eq_of_isCaputoLinearSol`: Banach-space linear Caputo trajectories
  and global uniqueness.
- `Matrix.IsCaputoLinearSol`, `Matrix.IsCaputoEuclideanSol`, `Matrix.IsMatignonStable`,
  `Matrix.IsMatignonStable.exists_rpow_decay`, `Matrix.IsMatignonStable.tendsto_atTop_zero`,
  `Matrix.isMatignonStable_jordanBlockNegOne`: Matignon sectorial stability, algebraic decay,
  and Jordan-block witness.

## References

* K. S. Ojo, S. T. Ogunjo, I. A. Fuwape, *Modified hybrid combination synchronization of chaotic
  fractional order systems*, arXiv:1809.09576 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Matrix Real Topology

namespace ContinuousLinearMap

section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear maps preserve `MeasureTheory.RiemannLiouvilleIntegrable`. -/
theorem riemannLiouvilleIntegrable_comp (T : E →L[ℝ] F) {α a x : ℝ} {f : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) :
    RiemannLiouvilleIntegrable α a (fun t ↦ T (f t)) x := by
  rw [riemannLiouvilleIntegrable_iff] at hf ⊢
  exact IntegrableOn.congr_fun (T.integrable_comp hf) (fun _ _ ↦ T.map_smul _ _) measurableSet_Ioo
end Normed

section Complete
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Continuous linear maps between real Banach spaces commute with
`MeasureTheory.riemannLiouvilleIntegral` on Riemann–Liouville integrable functions. -/
theorem comp_riemannLiouvilleIntegral (T : E →L[ℝ] F) {α a x : ℝ} {f : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) :
    T (riemannLiouvilleIntegral α a f x) =
      riemannLiouvilleIntegral α a (fun t ↦ T (f t)) x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← T.integral_comp_comm hf]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ T.map_smul _ _

/-- Continuous linear maps between real Banach spaces commute with `MeasureTheory.caputoDeriv`. -/
theorem comp_caputoDeriv (T : E →L[ℝ] F) {α a x : ℝ} {f : ℝ → E}
    (hdiff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv f) x) :
    T (caputoDeriv α a f x) = caputoDeriv α a (fun t ↦ T (f t)) x := by
  rw [caputoDeriv_def, caputoDeriv_def, T.comp_riemannLiouvilleIntegral hint]
  exact riemannLiouvilleIntegral_congr fun t ht ↦
    ((T.hasFDerivAt.comp_hasDerivAt t (hdiff t ht).hasDerivAt).deriv).symm
end Complete

end ContinuousLinearMap

namespace MeasureTheory

private lemma integrableOn_rpow_sub_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (s - a) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
      (r := α - 1) (by linarith)).comp_sub_right a)

private lemma integrableOn_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
      (r := α - 1) (by linarith)).comp_sub_left x).symm)

private lemma integrableOn_beta_Ioo {α β a x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1) * (s - a) ^ (β - 1)) (Ioo a x) := by
  have hbeta := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
    (p := a) (q := x) (α := β - 1) (β := α - 1) (by linarith) (by linarith)
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp (hbeta.congr fun s hs ↦ ?_)
  rw [uIoc_of_le hax.le] at hs
  rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub, mul_comm]

private lemma integral_beta_Ioo {α β a x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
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
  rw [← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα).ne', one_mul] at h'; rw [h']; ring

private lemma setIntegral_Ioo_swap_smul {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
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
      ‖G (t, u)‖ ≤ (C₁ * C₂ * ‖f u‖) * ((x - t) ^ (α - 1) * (t - u) ^ (β - 1)) := fun u hu t ht ↦ by
    have hm1 : x - t ∈ Icc (0 : ℝ) (x - a) := ⟨(sub_pos.mpr ht.2).le, by linarith [hu.1, ht.1]⟩
    have hm2 : t - u ∈ Icc (0 : ℝ) (x - a) := ⟨(sub_pos.mpr ht.1).le, by linarith [hu.1, ht.2]⟩
    rw [norm_smul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hb₁ _ hm1) (hb₂ _ hm2) (norm_nonneg _)
      (mul_nonneg hC₁ (Real.rpow_nonneg hm1.1 _))) (norm_nonneg _)).trans_eq (by ring)
  have hslice : ∀ u ∈ Ioo a x, IntegrableOn (fun t ↦ G (t, u)) (Ioo u x) := fun u hu ↦
    ((integrableOn_beta_Ioo hα hβ hu.2).const_mul _).mono'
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
      exact (setIntegral_mono_on (hslice u hu).norm ((integrableOn_beta_Ioo hα hβ hu.2).const_mul _)
        measurableSet_Ioo (hpt u hu)).trans_eq (by
          rw [integral_const_mul, integral_beta_Ioo hα hβ hu.2]; ring)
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
    setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]; exact hrhs

/-- Any continuous function on $(a, x)$ bounded by $C (s - a)^{\mu - 1}$ ($\mu > 0$) is integrable.
-/
theorem integrableOn_Ioo_of_norm_le_sub_rpow {E : Type*} [NormedAddCommGroup E] {μ a x : ℝ}
    {g : ℝ → E} (hμ : 0 < μ) (hax : a < x) (hcont : ContinuousOn g (Ioo a x))
    (hbd : ∃ C, ∀ s ∈ Ioo a x, ‖g s‖ ≤ C * (s - a) ^ (μ - 1)) : IntegrableOn g (Ioo a x) := by
  obtain ⟨C, hC⟩ := hbd
  refine ((integrableOn_rpow_sub_Ioo_local hμ hax.le).const_mul (max C 0)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (hC s hs).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (sub_pos.mpr hs.1).le _))

/-- Beta-kernel integrability criterion for `RiemannLiouvilleIntegrable (1 - μ) a g x`. -/
theorem riemannLiouvilleIntegrable_one_sub_of_norm_le_sub_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ a x : ℝ} {g : ℝ → E} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hax : a < x)
    (hcont : ContinuousOn g (Ioo a x)) (hbd : ∃ C, ∀ s ∈ Ioo a x, ‖g s‖ ≤ C * (s - a) ^ (μ - 1)) :
    RiemannLiouvilleIntegrable (1 - μ) a g x := by
  obtain ⟨C, hC⟩ := hbd; rw [riemannLiouvilleIntegrable_iff]
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hG : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos h1μ
  refine ((integrableOn_beta_Ioo h1μ hμ0 hax).const_mul (max C 0 / Real.Gamma (1 - μ))).mono'
    ((((((continuousOn_const (s := Ioo a x)).sub continuousOn_id).rpow_const fun _ hs ↦
      Or.inl (sub_ne_zero.mpr hs.2.ne')).div_const _).smul hcont).aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
    abs_of_pos hG]
  exact (mul_le_mul_of_nonneg_left ((hC s hs).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)))
      (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)).trans_eq (by ring)

/-- **Endpoint-singular Caputo–Volterra right-inverse**: on any real Banach space $E$, for
$0 < \mu < 1$ and $a \le x$, if $f$ is continuous on $[a, x]$, differentiable on $(a, x)$, and
`deriv f` is integrable on $(a, x)$, then $(I_{a^+}^\mu ({}^C D_{a^+}^\mu f))(x) = f(x) - f(a)$. -/
theorem riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ a x : ℝ} {f : ℝ → E} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hax : a ≤ x)
    (hcont : ContinuousOn f (Icc a x)) (hdiff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hint : IntegrableOn (deriv f) (Ioo a x)) :
    riemannLiouvilleIntegral μ a (caputoDeriv μ a f) x = f x - f a := by
  rcases eq_or_lt_of_le hax with rfl | hlt; · simp
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ0
  have hG1μ : 0 < Real.Gamma (1 - μ) := Real.Gamma_pos_of_pos h1μ
  have hswap := setIntegral_Ioo_swap_smul (𝕜 := ℝ) (k₁ := fun v ↦ v ^ (μ - 1) / Real.Gamma μ)
    (k₂ := fun v ↦ v ^ (1 - μ - 1) / Real.Gamma (1 - μ)) (f := deriv f) hμ0 h1μ
    (inv_nonneg.mpr hGμ.le) ((measurable_id.pow_const _).div_const _)
    ((measurable_id.pow_const _).div_const _)
    (fun v hv ↦ by rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hv.1 _),
      abs_of_pos hGμ, div_eq_inv_mul])
    (fun v hv ↦ by rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hv.1 _),
      abs_of_pos hG1μ, div_eq_inv_mul])
    hint.1 (IntegrableOn.congr_fun hint.norm (fun _ _ ↦ by simp) measurableSet_Ioo)
  have heval : ∀ u ∈ Ioo a x, (∫ t in Ioo u x, ((x - t) ^ (μ - 1) / Real.Gamma μ) *
      ((t - u) ^ (1 - μ - 1) / Real.Gamma (1 - μ))) = 1 := fun u hu ↦ by
    rw [show (∫ t in Ioo u x, ((x - t) ^ (μ - 1) / Real.Gamma μ) *
        ((t - u) ^ (1 - μ - 1) / Real.Gamma (1 - μ))) = (Real.Gamma μ * Real.Gamma (1 - μ))⁻¹ *
          ∫ t in Ioo u x, (x - t) ^ (μ - 1) * (t - u) ^ (1 - μ - 1) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
      integral_beta_Ioo hμ0 h1μ hu.2, show μ + (1 - μ) = 1 by ring, sub_self, Real.rpow_zero,
      Real.Gamma_one, div_one, mul_one, inv_mul_cancel₀ (mul_pos hGμ hG1μ).ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax hcont
    (fun t ht ↦ (hdiff t ht).hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mpr hint)
  rw [intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo] at hftc
  rw [riemannLiouvilleIntegral_def, show (∫ t in Ioo a x, ((x - t) ^ (μ - 1) / Real.Gamma μ) •
      caputoDeriv μ a f t) = ∫ t in Ioo a x, ((x - t) ^ (μ - 1) / Real.Gamma μ) •
        ∫ u in Ioo a t, ((t - u) ^ (1 - μ - 1) / Real.Gamma (1 - μ)) • deriv f u from rfl,
    hswap, setIntegral_congr_fun measurableSet_Ioo (g := deriv f) fun u hu ↦ by
      rw [heval u hu, one_smul], hftc]
end MeasureTheory

namespace Real
/-- Causal shifted Mittag-Leffler eigenmode $E_\mu(\omega \max(0, t - a)^\mu)$. -/
noncomputable def causalMittagLeffler (μ ω a t : ℝ) : ℝ :=
  mittagLefflerOne μ (ω * max 0 (t - a) ^ μ)

/-- Definitional unfolding of `Real.causalMittagLeffler`. -/
lemma causalMittagLeffler_def (μ ω a t : ℝ) :
    causalMittagLeffler μ ω a t = mittagLefflerOne μ (ω * max 0 (t - a) ^ μ) := rfl

/-- On $(-\infty, a]$, `Real.causalMittagLeffler μ ω a t = 1` whenever $\mu > 0$. -/
@[simp, grind =] theorem causalMittagLeffler_of_le {μ ω a t : ℝ} (hμ : 0 < μ) (ht : t ≤ a) :
    causalMittagLeffler μ ω a t = 1 := by
  rw [causalMittagLeffler_def, max_eq_left (sub_nonpos.mpr ht), zero_rpow hμ.ne', mul_zero,
    mittagLefflerOne_zero]

/-- At the initial point $t = a$, `Real.causalMittagLeffler μ ω a a = 1` whenever $\mu > 0$. -/
@[grind =] theorem causalMittagLeffler_same {μ ω a : ℝ} (hμ : 0 < μ) :
    causalMittagLeffler μ ω a a = 1 := causalMittagLeffler_of_le hμ le_rfl

/-- On $[a, \infty)$, `Real.causalMittagLeffler μ ω a t = E_μ(ω * (t - a) ^ μ)`. -/
theorem causalMittagLeffler_of_ge {μ ω a t : ℝ} (ht : a ≤ t) :
    causalMittagLeffler μ ω a t = mittagLefflerOne μ (ω * (t - a) ^ μ) := by
  rw [causalMittagLeffler_def, max_eq_right (sub_nonneg.mpr ht)]

/-- Global continuity of `Real.causalMittagLeffler μ ω a` on $\mathbb{R}$ for $\mu > 0$. -/
theorem continuous_causalMittagLeffler {μ : ℝ} (hμ : 0 < μ) (ω a : ℝ) :
    Continuous (causalMittagLeffler μ ω a) :=
  (contDiff_mittagLefflerOne hμ).continuous.comp
    (continuous_const.mul ((continuous_const.max (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hμ.le))

/-- Lower bound $1 + x / \Gamma(\mu + 1) \le E_\mu(x)$ for $\mu > 0$ and $x \ge 0$. -/
theorem one_add_div_Gamma_le_mittagLefflerOne {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) :
    1 + x / Gamma (μ + 1) ≤ mittagLefflerOne μ x := by
  rw [mittagLefflerOne_def]
  have hle := sum_le_hasSum ({0, 1} : Finset ℕ)
    (fun n _ ↦ div_nonneg (pow_nonneg hx n) (Gamma_pos_of_pos (by positivity)).le)
    (hasSum_mittagLeffler hμ 1 x)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle; simpa [Gamma_one] using hle

/-- Pointwise derivative of `Real.causalMittagLeffler` on $(a, \infty)$ for $\mu > 0$. -/
theorem hasDerivAt_causalMittagLeffler_of_gt {μ x : ℝ} (hμ : 0 < μ) (ω : ℝ) {a : ℝ} (hax : a < x) :
    HasDerivAt (causalMittagLeffler μ ω a)
      (ω * (x - a) ^ (μ - 1) * mittagLeffler μ μ (ω * (x - a) ^ μ)) x := by
  refine (((hasDerivAt_mittagLefflerOne_mul_rpow hμ ω (sub_pos.mpr hax)).comp x
    ((hasDerivAt_id x).sub_const a)).congr_deriv (mul_one _)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with t ht using causalMittagLeffler_of_ge ht.le

end Real

namespace MeasureTheory

private lemma exists_bound_deriv_causalMittagLeffler {μ : ℝ} (hμ : 0 < μ) (ω a T : ℝ) :
    ContinuousOn (deriv (Real.causalMittagLeffler μ ω a)) (Ioo a T) ∧
      ∃ C, ∀ s ∈ Ioo a T, ‖deriv (Real.causalMittagLeffler μ ω a) s‖ ≤ C * (s - a) ^ (μ - 1) := by
  have hcont_ml : Continuous fun u : ℝ ↦ ω * Real.mittagLeffler μ μ (ω * u ^ μ) :=
    continuous_const.mul ((Real.contDiff_mittagLeffler hμ μ).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hμ.le)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (T - a)) hcont_ml.continuousOn
  refine ⟨ContinuousOn.congr (f := fun s ↦ (s - a) ^ (μ - 1) *
      (ω * Real.mittagLeffler μ μ (ω * (s - a) ^ μ)))
    ((((continuousOn_id (s := Ioo a T)).sub continuousOn_const).rpow_const fun _ hs ↦
      Or.inl (sub_pos.mpr hs.1).ne').mul
        (hcont_ml.comp (continuous_id.sub continuous_const)).continuousOn)
    (fun s hs ↦ by rw [(Real.hasDerivAt_causalMittagLeffler_of_gt hμ ω hs.1).deriv]; ring),
    C, fun s hs ↦ ?_⟩
  rw [(Real.hasDerivAt_causalMittagLeffler_of_gt hμ ω hs.1).deriv,
    show ω * (s - a) ^ (μ - 1) * Real.mittagLeffler μ μ (ω * (s - a) ^ μ) =
      (ω * Real.mittagLeffler μ μ (ω * (s - a) ^ μ)) * (s - a) ^ (μ - 1) by ring,
    norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)]
  exact mul_le_mul_of_nonneg_right
    (hC (s - a) ⟨(sub_pos.mpr hs.1).le, sub_le_sub_right hs.2.le a⟩)
    (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)

/-- Bochner integrability of `deriv (Real.causalMittagLeffler μ ω a)` on $(a, T)$. -/
theorem integrableOn_deriv_causalMittagLeffler {μ : ℝ} (hμ : 0 < μ) (ω : ℝ) {a T : ℝ}
    (haT : a < T) : IntegrableOn (deriv (Real.causalMittagLeffler μ ω a)) (Ioo a T) :=
  let ⟨hc, hb⟩ := exists_bound_deriv_causalMittagLeffler hμ ω a T
  integrableOn_Ioo_of_norm_le_sub_rpow hμ haT hc hb

/-- `(1 - μ)`-Riemann–Liouville integrability of `deriv (Real.causalMittagLeffler μ ω a)`. -/
theorem riemannLiouvilleIntegrable_deriv_causalMittagLeffler {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (ω : ℝ) {a x : ℝ} (hax : a < x) :
    RiemannLiouvilleIntegrable (1 - μ) a (deriv (Real.causalMittagLeffler μ ω a)) x :=
  let ⟨hc, hb⟩ := exists_bound_deriv_causalMittagLeffler hμ0 ω a x
  riemannLiouvilleIntegrable_one_sub_of_norm_le_sub_rpow hμ0 hμ1 hax hc hb

/-- **Exact Caputo fractional eigenfunction law**: for $0 < \mu < 1$, $\omega \in \mathbb{R}$, and
$a < x$, $({}^C D_{a^+}^\mu E_\mu(\omega (\cdot - a)^\mu))(x) = \omega E_\mu(\omega (x - a)^\mu)$.
-/
theorem caputoDeriv_causalMittagLeffler {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (ω : ℝ)
    {a x : ℝ} (hax : a < x) :
    caputoDeriv μ a (Real.causalMittagLeffler μ ω a) x =
      ω * Real.causalMittagLeffler μ ω a x := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr (g := ω • fun s ↦
      Real.prabhakarKernel μ μ ω 1 (s - a)) (fun s hs ↦ by
        dsimp; rw [(Real.hasDerivAt_causalMittagLeffler_of_gt hμ0 ω hs.1).deriv,
          Real.prabhakarKernel_def, Real.prabhakar_one_gamma]; ring),
    riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    ← prabhakarIntegral_zero_gamma μ (1 - μ) ω a,
    prabhakarIntegral_prabhakarKernel_sub hμ0 (sub_pos.mpr hμ1) hμ0 hax,
    sub_add_cancel, zero_add, Real.prabhakarKernel_def, sub_self, Real.rpow_zero, one_mul,
    Real.prabhakar_one_gamma, ← Real.mittagLefflerOne_def, ← Real.causalMittagLeffler_of_ge hax.le]

/-- Banach-space vector Caputo eigenmode law for $0 < \mu < 1$ and $a < x$. -/
theorem caputoDeriv_causalMittagLeffler_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (ω : ℝ) (v : E) {a x : ℝ}
    (hax : a < x) :
    caputoDeriv μ a (fun t ↦ Real.causalMittagLeffler μ ω a t • v) x =
      (ω * Real.causalMittagLeffler μ ω a x) • v := by
  have hT := ((1 : ℝ →L[ℝ] ℝ).smulRight v).comp_caputoDeriv (α := μ) (a := a) (x := x)
    (f := Real.causalMittagLeffler μ ω a)
    (fun t ht ↦ (Real.hasDerivAt_causalMittagLeffler_of_gt hμ0 ω ht.1).differentiableAt)
    (riemannLiouvilleIntegrable_deriv_causalMittagLeffler hμ0 hμ1 ω hax)
  simpa [caputoDeriv_causalMittagLeffler hμ0 hμ1 ω hax] using hT.symm

end MeasureTheory

namespace ODE

section NormedDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global forward solution predicate on $[a, \infty)$ for ${}^C D_{a^+}^\mu y(t) = L(y(t))$. -/
def IsCaputoLinearSol (μ a : ℝ) (L : E →L[ℝ] E) (y : ℝ → E) : Prop :=
  ContinuousOn y (Ici a) ∧ (∀ t > a, DifferentiableAt ℝ y t) ∧
    (∀ T > a, IntegrableOn (deriv y) (Ioo a T)) ∧
    (∀ t > a, RiemannLiouvilleIntegrable (1 - μ) a (deriv y) t) ∧
    ∀ t > a, MeasureTheory.caputoDeriv μ a y t = L (y t)

/-- Definitional unfolding of `ODE.IsCaputoLinearSol`. -/
lemma isCaputoLinearSol_def (μ a : ℝ) (L : E →L[ℝ] E) (y : ℝ → E) :
    IsCaputoLinearSol μ a L y = (ContinuousOn y (Ici a) ∧ (∀ t > a, DifferentiableAt ℝ y t) ∧
      (∀ T > a, IntegrableOn (deriv y) (Ioo a T)) ∧
      (∀ t > a, RiemannLiouvilleIntegrable (1 - μ) a (deriv y) t) ∧
      ∀ t > a, MeasureTheory.caputoDeriv μ a y t = L (y t)) := rfl

/-- Characterization of `ODE.IsCaputoLinearSol`. -/
@[simp, grind =] theorem isCaputoLinearSol_iff {μ a : ℝ} {L : E →L[ℝ] E} {y : ℝ → E} :
    IsCaputoLinearSol μ a L y ↔ ContinuousOn y (Ici a) ∧ (∀ t > a, DifferentiableAt ℝ y t) ∧
      (∀ T > a, IntegrableOn (deriv y) (Ioo a T)) ∧
      (∀ t > a, RiemannLiouvilleIntegrable (1 - μ) a (deriv y) t) ∧
      ∀ t > a, MeasureTheory.caputoDeriv μ a y t = L (y t) := Iff.rfl

/-- The zero trajectory solves every homogeneous linear Caputo fractional equation. -/
theorem isCaputoLinearSol_zero (μ a : ℝ) (L : E →L[ℝ] E) : IsCaputoLinearSol μ a L 0 := by
  have hd : deriv (0 : ℝ → E) = 0 := funext fun _ ↦ deriv_const _ (0 : E)
  refine ⟨continuousOn_const, fun _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ by rw [hd]; exact integrableOn_zero,
    fun t _ ↦ by rw [hd]; exact riemannLiouvilleIntegrable_zero (1 - μ) a t, fun t _ ↦ ?_⟩
  change caputoDeriv μ a (fun _ ↦ (0 : E)) t = L 0; rw [caputoDeriv_const, map_zero]

/-- `ODE.IsCaputoLinearSol` is closed under addition. -/
theorem IsCaputoLinearSol.add {μ a : ℝ} {L : E →L[ℝ] E} {y₁ y₂ : ℝ → E}
    (hy₁ : IsCaputoLinearSol μ a L y₁) (hy₂ : IsCaputoLinearSol μ a L y₂) :
    IsCaputoLinearSol μ a L (y₁ + y₂) := by
  rcases hy₁ with ⟨hc₁, hd₁, hi₁, hrl₁, heq₁⟩; rcases hy₂ with ⟨hc₂, hd₂, hi₂, hrl₂, heq₂⟩
  have hd : ∀ s > a, deriv (y₁ + y₂) s = deriv y₁ s + deriv y₂ s := fun s hs ↦
    deriv_add (hd₁ s hs) (hd₂ s hs)
  refine ⟨hc₁.add hc₂, fun t ht ↦ (hd₁ t ht).add (hd₂ t ht),
    fun T hT ↦ IntegrableOn.congr_fun ((hi₁ T hT).add (hi₂ T hT))
      (fun s hs ↦ (hd s hs.1).symm) measurableSet_Ioo, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsum := (hrl₁ t ht).add (hrl₂ t ht); rw [riemannLiouvilleIntegrable_iff] at hsum ⊢
    exact IntegrableOn.congr_fun hsum (fun s hs ↦ by simp [Pi.add_apply, hd s hs.1])
      measurableSet_Ioo
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_congr (g := deriv y₁ + deriv y₂)
      (fun s hs ↦ hd s hs.1), riemannLiouvilleIntegral_add (hrl₁ t ht) (hrl₂ t ht),
      ← caputoDeriv_def, ← caputoDeriv_def, heq₁ t ht, heq₂ t ht, Pi.add_apply, map_add]

/-- `ODE.IsCaputoLinearSol` is closed under real scalar multiplication. -/
theorem IsCaputoLinearSol.const_smul {μ a : ℝ} {L : E →L[ℝ] E} {y : ℝ → E}
    (c : ℝ) (hy : IsCaputoLinearSol μ a L y) : IsCaputoLinearSol μ a L (c • y) := by
  rcases hy with ⟨hc, hdf, hi, hrl, heq⟩
  have hd : ∀ s > a, deriv (c • y) s = c • deriv y s := fun s hs ↦ deriv_const_smul c (hdf s hs)
  refine ⟨hc.const_smul c, fun t ht ↦ (hdf t ht).const_smul c,
    fun T hT ↦ IntegrableOn.congr_fun ((hi T hT).smul c)
      (fun s hs ↦ (hd s hs.1).symm) measurableSet_Ioo, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsm := (hrl t ht).smul c; rw [riemannLiouvilleIntegrable_iff] at hsm ⊢
    exact IntegrableOn.congr_fun hsm (fun s hs ↦ by simp [Pi.smul_apply, hd s hs.1])
      measurableSet_Ioo
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_congr (g := c • deriv y) (fun s hs ↦ hd s hs.1),
      riemannLiouvilleIntegral_const_smul, ← caputoDeriv_def, heq t ht, Pi.smul_apply, map_smul]

/-- `ODE.IsCaputoLinearSol` is closed under negation. -/
theorem IsCaputoLinearSol.neg {μ a : ℝ} {L : E →L[ℝ] E} {y : ℝ → E}
    (hy : IsCaputoLinearSol μ a L y) : IsCaputoLinearSol μ a L (-y) := by
  simpa using hy.const_smul (-1 : ℝ)

/-- `ODE.IsCaputoLinearSol` is closed under subtraction. -/
theorem IsCaputoLinearSol.sub {μ a : ℝ} {L : E →L[ℝ] E} {y₁ y₂ : ℝ → E}
    (hy₁ : IsCaputoLinearSol μ a L y₁) (hy₂ : IsCaputoLinearSol μ a L y₂) :
    IsCaputoLinearSol μ a L (y₁ - y₂) := by simpa [sub_eq_add_neg] using hy₁.add hy₂.neg
end NormedDefs
section BanachUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Caputo–Volterra integral equation for linear Caputo trajectories** ($0 < \mu < 1$). -/
theorem IsCaputoLinearSol.eq_add_riemannLiouvilleIntegral {μ a t : ℝ} {L : E →L[ℝ] E} {y : ℝ → E}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy : IsCaputoLinearSol μ a L y) (hat : a ≤ t) :
    y t = y a + riemannLiouvilleIntegral μ a (fun s ↦ L (y s)) t := by
  rcases hy with ⟨hc, hd, hi, _, heq⟩
  have hint : IntegrableOn (deriv y) (Ioo a t) := by
    rcases eq_or_lt_of_le hat with rfl | hlt; · simp
    exact hi t hlt
  have hinv := riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv hμ0 hμ1 hat
    (hc.mono Icc_subset_Ici_self) (fun s hs ↦ hd s hs.1) hint
  exact eq_add_of_sub_eq' (hinv.symm.trans (riemannLiouvilleIntegral_congr fun s hs ↦ heq s hs.1))

/-- **Global uniqueness for Banach-space linear Caputo fractional differential equations**
($0 < \mu < 1$). -/
theorem eq_of_isCaputoLinearSol {μ a : ℝ} {L : E →L[ℝ] E} {y₁ y₂ : ℝ → E}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₁ : IsCaputoLinearSol μ a L y₁)
    (hy₂ : IsCaputoLinearSol μ a L y₂) (hinit : y₁ a = y₂ a) {t : ℝ} (hat : a ≤ t) :
    y₁ t = y₂ t := by
  let d : ℝ → E := y₁ - y₂
  have hd : IsCaputoLinearSol μ a L d := hy₁.sub hy₂
  have hda : d a = 0 := sub_eq_zero.mpr hinit
  let b : ℝ := t - a
  have hb : 0 ≤ b := sub_nonneg.mpr hat
  let u : ℝ → ℝ := fun r ↦ ‖d (a + r)‖
  have hu_cont : ContinuousOn u (Icc 0 b) :=
    (hd.1.comp (Continuous.continuousOn (by fun_prop))
      fun r hr ↦ mem_Ici.mpr (by linarith [hr.1])).norm
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ0
  have hstep : ∀ r ∈ Ioc 0 b,
      u r ≤ 0 + (‖L‖ / Real.Gamma μ) * ∫ s in (0 : ℝ)..r, (r - s) ^ (μ - 1) * u s := fun r hr ↦ by
    have har : a ≤ a + r := by linarith [hr.1]
    have hvol := hd.eq_add_riemannLiouvilleIntegral hμ0 hμ1 har
    rw [hda, zero_add, riemannLiouvilleIntegral_def] at hvol
    have hrl := ContinuousOn.riemannLiouvilleIntegrable (α := μ) (a := a) (x := a + r) hμ0
      (f := fun τ ↦ ‖d τ‖) ((hd.1.mono Icc_subset_Ici_self).norm)
    rw [riemannLiouvilleIntegrable_iff] at hrl
    have hle : ‖d (a + r)‖ ≤
        ∫ τ in Ioo a (a + r), (‖L‖ / Real.Gamma μ) * ((a + r - τ) ^ (μ - 1) * ‖d τ‖) := by
      rw [hvol]
      refine norm_integral_le_of_norm_le (IntegrableOn.congr_fun (hrl.const_mul ‖L‖)
        (fun _ _ ↦ by rw [smul_eq_mul]; ring) measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos
        (sub_pos.mpr hτ.2) _), abs_of_pos hG]
      exact (mul_le_mul_of_nonneg_left (L.le_opNorm (d τ))
        (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _) hG.le)).trans_eq (by ring)
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ ↦ (a + r - τ) ^ (μ - 1) * ‖d τ‖) a (a := 0) (b := r)
    rw [add_zero] at hcomp
    rw [zero_add, ← show (∫ τ in Ioo a (a + r), (a + r - τ) ^ (μ - 1) * ‖d τ‖) =
        ∫ s in (0 : ℝ)..r, (r - s) ^ (μ - 1) * u s by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le har, ← hcomp]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [u]; rw [show a + r - (a + s) = r - s by ring], ← integral_const_mul]
    exact hle
  have hgron := fractional_gronwall_Icc_of_intervalIntegrable (a := fun _ ↦ (0 : ℝ)) (u := u)
    (g := fun _ ↦ ‖L‖ / Real.Gamma μ) hμ0 (fun _ _ ↦ le_rfl) (fun _ _ ↦ norm_nonneg _)
    intervalIntegrable_const (hu_cont.intervalIntegrable_of_Icc hb)
    (fun _ _ ↦ div_nonneg (norm_nonneg L) hG.le) monotoneOn_const
    (by simp [u, hda]) hstep ⟨hb, le_rfl⟩ (fun _ _ ↦ by simp)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgron
  have hdt : y₁ t - y₂ t = 0 := norm_le_zero_iff.mp (by simpa [u, b, d] using hgron)
  exact sub_eq_zero.mp hdt

/-- Banach-space eigenvector trajectory constructor for $0 < \mu < 1$ and $L(v) = \omega \cdot v$.
-/
theorem isCaputoLinearSol_causalMittagLeffler_smul {μ ω a : ℝ} {L : E →L[ℝ] E} {v : E}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hv : L v = ω • v) :
    IsCaputoLinearSol μ a L (fun t ↦ Real.causalMittagLeffler μ ω a t • v) := by
  let φ := Real.causalMittagLeffler μ ω a
  have hd : ∀ s > a, deriv (fun t ↦ φ t • v) s = deriv φ s • v := fun s hs ↦ by
    have h := (Real.hasDerivAt_causalMittagLeffler_of_gt hμ0 ω hs).smul_const v
    rw [(Real.hasDerivAt_causalMittagLeffler_of_gt hμ0 ω hs).deriv]; exact h.deriv
  refine ⟨((Real.continuous_causalMittagLeffler hμ0 ω a).smul continuous_const).continuousOn,
    fun t ht ↦ ((Real.hasDerivAt_causalMittagLeffler_of_gt hμ0 ω ht).smul_const v).differentiableAt,
    fun T hT ↦ IntegrableOn.congr_fun ((integrableOn_deriv_causalMittagLeffler hμ0 ω hT).smul_const
      v) (fun s hs ↦ (hd s hs.1).symm) measurableSet_Ioo, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrl := ((1 : ℝ →L[ℝ] ℝ).smulRight v).riemannLiouvilleIntegrable_comp
      (riemannLiouvilleIntegrable_deriv_causalMittagLeffler hμ0 hμ1 ω ht)
    rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
    exact IntegrableOn.congr_fun hrl (fun s hs ↦ by simp [φ, hd s hs.1]) measurableSet_Ioo
  · rw [caputoDeriv_causalMittagLeffler_smul hμ0 hμ1 ω v ht, mul_comm ω, mul_smul, ← hv, map_smul]
end BanachUniqueness
end ODE

namespace Matrix
section MatrixTrajectories
variable {ι : Type*} [Fintype ι]

/-- Solution predicate for ${}^C D_{a^+}^\mu y(t) = M y(t)$ on $\mathbb{R}^\iota$. -/
def IsCaputoLinearSol (μ a : ℝ) (M : Matrix ι ι ℝ) (y : ℝ → ι → ℝ) : Prop :=
  ODE.IsCaputoLinearSol μ a (LinearMap.toContinuousLinearMap M.mulVecLin) y

/-- Definitional unfolding of `Matrix.IsCaputoLinearSol`. -/
lemma isCaputoLinearSol_def (μ a : ℝ) (M : Matrix ι ι ℝ) (y : ℝ → ι → ℝ) :
    M.IsCaputoLinearSol μ a y =
      ODE.IsCaputoLinearSol μ a (LinearMap.toContinuousLinearMap M.mulVecLin) y := rfl

/-- Characterization of `Matrix.IsCaputoLinearSol`. -/
@[simp, grind =] theorem isCaputoLinearSol_iff {μ a : ℝ} {M : Matrix ι ι ℝ} {y : ℝ → ι → ℝ} :
    M.IsCaputoLinearSol μ a y ↔
      ODE.IsCaputoLinearSol μ a (LinearMap.toContinuousLinearMap M.mulVecLin) y := Iff.rfl

/-- Solution predicate for ${}^C D_{a^+}^\mu y(t) = M y(t)$ on `EuclideanSpace ℝ ι`. -/
def IsCaputoEuclideanSol (μ a : ℝ) (M : Matrix ι ι ℝ) (y : ℝ → EuclideanSpace ℝ ι) : Prop :=
  M.IsCaputoLinearSol μ a (fun t i ↦ y t i)

/-- Definitional unfolding of `Matrix.IsCaputoEuclideanSol`. -/
lemma isCaputoEuclideanSol_def (μ a : ℝ) (M : Matrix ι ι ℝ) (y : ℝ → EuclideanSpace ℝ ι) :
    M.IsCaputoEuclideanSol μ a y = M.IsCaputoLinearSol μ a (fun t i ↦ y t i) := rfl

/-- Characterization of `Matrix.IsCaputoEuclideanSol`. -/
@[simp, grind =] theorem isCaputoEuclideanSol_iff {μ a : ℝ} {M : Matrix ι ι ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} :
    M.IsCaputoEuclideanSol μ a y ↔ M.IsCaputoLinearSol μ a (fun t i ↦ y t i) := Iff.rfl

private lemma integrableOn_pi_iff_local {s : Set ℝ} {g : ℝ → ι → ℝ} :
    IntegrableOn g s ↔ ∀ i, IntegrableOn (fun t ↦ g t i) s := by
  refine ⟨fun hg i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).integrable_comp hg,
    fun h ↦ ?_⟩
  classical
  exact IntegrableOn.congr_fun_ae (integrable_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).integrable_comp (h i))
      (Eventually.of_forall fun _ ↦ funext fun _ ↦ by simp [Pi.single_apply])

/-- Coordinatewise characterization of `Matrix.IsCaputoLinearSol`. -/
theorem isCaputoLinearSol_iff_coord {μ a : ℝ} {M : Matrix ι ι ℝ} {y : ℝ → ι → ℝ} :
    M.IsCaputoLinearSol μ a y ↔ (∀ i, ContinuousOn (fun t ↦ y t i) (Ici a)) ∧
      (∀ i, ∀ t > a, DifferentiableAt ℝ (fun t ↦ y t i) t) ∧
      (∀ i, ∀ T > a, IntegrableOn (deriv fun t ↦ y t i) (Ioo a T)) ∧
      (∀ i, ∀ t > a, RiemannLiouvilleIntegrable (1 - μ) a (deriv fun t ↦ y t i) t) ∧
      ∀ i, ∀ t > a, caputoDeriv μ a (fun s ↦ y s i) t = (M *ᵥ y t) i := by
  rw [isCaputoLinearSol_iff, ODE.isCaputoLinearSol_iff]
  have hd_eq : (∀ t > a, DifferentiableAt ℝ y t) →
      ∀ i, ∀ s > a, deriv (fun τ ↦ y τ i) s = deriv y s i := fun hdiff i s hs ↦
    ((hasDerivAt_pi.1 (hdiff s hs).hasDerivAt) i).deriv
  refine ⟨fun ⟨hc, hdiff, hint, hrl, heq⟩ ↦ ?_, fun ⟨hc, hdiff, hint, hrl, heq⟩ ↦ ?_⟩
  · refine ⟨continuousOn_pi.mp hc, fun i t ht ↦ differentiableAt_pi.mp (hdiff t ht) i,
      fun i T hT ↦ IntegrableOn.congr_fun ((integrableOn_pi_iff_local.mp (hint T hT)) i)
        (fun s hs ↦ (hd_eq hdiff i s hs.1).symm) measurableSet_Ioo, fun i t ht ↦ ?_,
      fun i t ht ↦ ?_⟩
    · have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        i).riemannLiouvilleIntegrable_comp (hrl t ht)
      rw [riemannLiouvilleIntegrable_iff] at hi ⊢
      exact IntegrableOn.congr_fun hi (fun s hs ↦ by simp [hd_eq hdiff i s hs.1]) measurableSet_Ioo
    · simpa [heq t ht] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        i).comp_caputoDeriv (α := μ) (a := a) (x := t) (fun s hs ↦ hdiff s hs.1) (hrl t ht)).symm
  · have hdiff' : ∀ t > a, DifferentiableAt ℝ y t := fun t ht ↦
      differentiableAt_pi.mpr fun i ↦ hdiff i t ht
    have hrl' : ∀ t > a, RiemannLiouvilleIntegrable (1 - μ) a (deriv y) t := fun t ht ↦ by
      rw [riemannLiouvilleIntegrable_iff, integrableOn_pi_iff_local]; intro i
      have hi := hrl i t ht; rw [riemannLiouvilleIntegrable_iff] at hi
      exact IntegrableOn.congr_fun hi (fun s hs ↦ by simp [hd_eq hdiff' i s hs.1])
        measurableSet_Ioo
    refine ⟨continuousOn_pi.mpr hc, hdiff', fun T hT ↦ integrableOn_pi_iff_local.mpr fun i ↦
      IntegrableOn.congr_fun (hint i T hT) (fun s hs ↦ hd_eq hdiff' i s hs.1) measurableSet_Ioo,
      hrl', fun t ht ↦ funext fun i ↦ ?_⟩
    simpa [ContinuousLinearMap.proj_apply] using ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι ↦ ℝ) i).comp_caputoDeriv (α := μ) (a := a) (x := t)
      (fun s hs ↦ hdiff' s hs.1) (hrl' t ht)).trans (heq i t ht)

/-- Coordinatewise characterization of `Matrix.IsCaputoEuclideanSol`. -/
theorem isCaputoEuclideanSol_iff_coord {μ a : ℝ} {M : Matrix ι ι ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} :
    M.IsCaputoEuclideanSol μ a y ↔ (∀ i, ContinuousOn (fun t ↦ y t i) (Ici a)) ∧
      (∀ i, ∀ t > a, DifferentiableAt ℝ (fun t ↦ y t i) t) ∧
      (∀ i, ∀ T > a, IntegrableOn (deriv fun t ↦ y t i) (Ioo a T)) ∧
      (∀ i, ∀ t > a, RiemannLiouvilleIntegrable (1 - μ) a (deriv fun t ↦ y t i) t) ∧
      ∀ i, ∀ t > a, caputoDeriv μ a (fun s ↦ y s i) t = (M *ᵥ fun j ↦ y t j) i := by
  rw [isCaputoEuclideanSol_iff, isCaputoLinearSol_iff_coord]

/-- Uniqueness of trajectories for `Matrix.IsCaputoLinearSol` ($0 < \mu < 1$). -/
theorem eq_of_isCaputoLinearSol {μ a : ℝ} {M : Matrix ι ι ℝ} {y₁ y₂ : ℝ → ι → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₁ : M.IsCaputoLinearSol μ a y₁)
    (hy₂ : M.IsCaputoLinearSol μ a y₂) (hinit : y₁ a = y₂ a) {t : ℝ} (hat : a ≤ t) :
    y₁ t = y₂ t := ODE.eq_of_isCaputoLinearSol hμ0 hμ1 hy₁ hy₂ hinit hat

/-- Uniqueness of trajectories for `Matrix.IsCaputoEuclideanSol` ($0 < \mu < 1$). -/
theorem eq_of_isCaputoEuclideanSol {μ a : ℝ} {M : Matrix ι ι ℝ}
    {y₁ y₂ : ℝ → EuclideanSpace ℝ ι} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hy₁ : M.IsCaputoEuclideanSol μ a y₁) (hy₂ : M.IsCaputoEuclideanSol μ a y₂)
    (hinit : y₁ a = y₂ a) {t : ℝ} (hat : a ≤ t) : y₁ t = y₂ t := by
  ext i; exact congrFun (eq_of_isCaputoLinearSol hμ0 hμ1 hy₁ hy₂ (by simp [hinit]) hat) i

/-- Real eigenvector trajectory constructor for `Matrix.IsCaputoLinearSol` ($0 < \mu < 1$). -/
theorem isCaputoLinearSol_smul_eigenvector {μ ω a : ℝ} {M : Matrix ι ι ℝ} {v : ι → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hv : M *ᵥ v = ω • v) :
    M.IsCaputoLinearSol μ a (fun t ↦ Real.causalMittagLeffler μ ω a t • v) :=
  ODE.isCaputoLinearSol_causalMittagLeffler_smul hμ0 hμ1 (by simpa using hv)
end MatrixTrajectories

section DiagonalAndMatignonDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Decoupled trajectory constructor for diagonal Caputo systems ($0 < \mu < 1$). -/
theorem isCaputoLinearSol_diagonal {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (d y₀ : ι → ℝ) :
    (Matrix.diagonal d).IsCaputoLinearSol μ a
      (fun t i ↦ Real.causalMittagLeffler μ (d i) a t * y₀ i) := by
  rw [isCaputoLinearSol_iff_coord]
  have hsol : ∀ i, ODE.IsCaputoLinearSol μ a (d i • ContinuousLinearMap.id ℝ ℝ)
      (fun t ↦ Real.causalMittagLeffler μ (d i) a t • y₀ i) := fun i ↦
    ODE.isCaputoLinearSol_causalMittagLeffler_smul hμ0 hμ1 (by simp)
  exact ⟨fun i ↦ (hsol i).1, fun i _ ht ↦ (hsol i).2.1 _ ht, fun i _ hT ↦ (hsol i).2.2.1 _ hT,
    fun i _ ht ↦ (hsol i).2.2.2.1 _ ht, fun i t ht ↦ by
      simpa [Matrix.mulVec_diagonal, smul_eq_mul] using (hsol i).2.2.2.2 t ht⟩

/-- A real square matrix `M : Matrix ι ι ℝ` is **Matignon stable** of order $\mu \in \mathbb{R}$ if
every complex root $z$ of `M.charpoly` satisfies $\pi \mu / 2 < |\arg z|$. -/
def IsMatignonStable (μ : ℝ) (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ℂ, aeval z M.charpoly = 0 → Real.pi * μ / 2 < |z.arg|

/-- Definitional unfolding of `Matrix.IsMatignonStable`. -/
lemma isMatignonStable_def (μ : ℝ) (M : Matrix ι ι ℝ) :
    M.IsMatignonStable μ = (∀ z : ℂ, aeval z M.charpoly = 0 → Real.pi * μ / 2 < |z.arg|) := rfl

/-- Characterization of `Matrix.IsMatignonStable`. -/
@[simp, grind =] theorem isMatignonStable_iff {μ : ℝ} {M : Matrix ι ι ℝ} :
    M.IsMatignonStable μ ↔ ∀ z : ℂ, aeval z M.charpoly = 0 → Real.pi * μ / 2 < |z.arg| := Iff.rfl

private lemma charpoly_aeval_eq_zero_iff_eigenvector (M : Matrix ι ι ℝ) (z : ℂ) :
    aeval z M.charpoly = 0 ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  rw [show aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap],
    Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- Complex eigenvector characterization of `Matrix.IsMatignonStable`. -/
theorem isMatignonStable_iff_forall_eigenvector (μ : ℝ) (M : Matrix ι ι ℝ) :
    M.IsMatignonStable μ ↔ ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v →
      Real.pi * μ / 2 < |z.arg| := by
  rw [isMatignonStable_iff]
  simp_rw [charpoly_aeval_eq_zero_iff_eigenvector, forall_exists_index, and_imp]

/-- At classical order $\mu = 1$, Matignon stability coincides with Hurwitz stability. -/
theorem isMatignonStable_one_iff_isHurwitzStable (M : Matrix ι ι ℝ) :
    M.IsMatignonStable 1 ↔ M.IsHurwitzStable := by
  rw [isMatignonStable_iff, Matrix.isHurwitzStable_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by
    rw [mul_one, ← not_le, Complex.abs_arg_le_pi_div_two_iff, not_le]

/-- Monotonicity of `Matrix.IsMatignonStable` in the fractional order ($\mu_1 \le \mu_2$). -/
theorem IsMatignonStable.mono_order {μ₁ μ₂ : ℝ} {M : Matrix ι ι ℝ} (hμ : μ₁ ≤ μ₂)
    (hM : M.IsMatignonStable μ₂) : M.IsMatignonStable μ₁ :=
  fun z hz ↦ (by nlinarith [Real.pi_pos] : Real.pi * μ₁ / 2 ≤ Real.pi * μ₂ / 2).trans_lt (hM z hz)

/-- Every Hurwitz-stable real matrix is Matignon stable for all fractional orders $\mu \le 1$. -/
theorem IsHurwitzStable.isMatignonStable {μ : ℝ} {M : Matrix ι ι ℝ} (hμ : μ ≤ 1)
    (hM : M.IsHurwitzStable) : M.IsMatignonStable μ :=
  ((isMatignonStable_one_iff_isHurwitzStable M).mpr hM).mono_order hμ

/-- Diagonal matrix characterization of Matignon stability for $0 < \mu < 2$. -/
theorem isMatignonStable_diagonal_iff {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2) (d : ι → ℝ) :
    (Matrix.diagonal d).IsMatignonStable μ ↔ ∀ i, d i < 0 := by
  rw [isMatignonStable_iff]
  refine ⟨fun h i ↦ ?_, fun h z hz ↦ ?_⟩
  · have hi : aeval (d i : ℂ) (Matrix.diagonal d).charpoly = 0 := by
      rw [Matrix.charpoly_diagonal, map_prod, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, by simp [map_sub, aeval_X, aeval_C]⟩
    have harg := h (d i : ℂ) hi
    by_contra hge
    rw [Complex.arg_ofReal_of_nonneg (not_lt.mp hge), abs_zero] at harg; nlinarith [Real.pi_pos]
  · rw [Matrix.charpoly_diagonal, map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    have hzi : z = (d i : ℂ) := sub_eq_zero.mp (by simpa [map_sub, aeval_X, aeval_C] using hi)
    rw [hzi, Complex.arg_ofReal_of_neg (h i), abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
end DiagonalAndMatignonDefs

section MatignonResolventProof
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

private lemma continuousOn_Ici_of_forall_Icc {X : Type*} [TopologicalSpace X] {a : ℝ} {f : ℝ → X}
    (h : ∀ b > a, ContinuousOn f (Icc a b)) : ContinuousOn f (Ici a) := fun t ht ↦
  (h (t + 1) (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩)

private lemma continuousOn_riemannLiouvilleIntegral_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ a : ℝ} (hμ : 0 < μ) {f : ℝ → E} (hf : ContinuousOn f (Ici a)) :
    ContinuousOn (riemannLiouvilleIntegral μ a f) (Ici a) :=
  continuousOn_Ici_of_forall_Icc fun _ hb ↦
    continuousOn_riemannLiouvilleIntegral hμ hb.le (hf.mono Icc_subset_Ici_self)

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
      (MeasureTheory.integrableOn_beta_Ioo (by positivity) hν hut)).const_mul _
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
      MeasureTheory.integral_beta_Ioo (by positivity) hν hut, hrp n, hGc, mul_pow,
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
      MeasureTheory.integral_beta_Ioo (by positivity) hν hut, hrp n,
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

private lemma exists_norm_mittagLeffler_mul_rpow_le {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (b : ℂ) {lam : ℂ} (hlam : Real.pi * μ / 2 < |lam.arg|) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u →
      ‖Complex.mittagLeffler (μ : ℂ) b (lam * ((u ^ μ : ℝ) : ℂ))‖ ≤ C / (1 + ‖lam‖ * u ^ μ) := by
  let r : ℝ := (Real.pi * μ / 2 + min |lam.arg| (Real.pi * μ)) / 2
  have hmin : Real.pi * μ / 2 < min |lam.arg| (Real.pi * μ) :=
    lt_min hlam (by nlinarith [Real.pi_pos])
  have hr₂ : r < min Real.pi (Real.pi * μ) := by
    rw [min_eq_right (by nlinarith [Real.pi_pos] : Real.pi * μ ≤ Real.pi)]
    dsimp only [r]; linarith [min_le_right |lam.arg| (Real.pi * μ)]
  obtain ⟨C₀, hC₀, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hμ0 b
    (by dsimp only [r]; linarith) hr₂
  refine ⟨max C₀ (‖(Complex.Gamma b)⁻¹‖ + 1), lt_of_lt_of_le hC₀ (le_max_left _ _), fun u hu ↦ ?_⟩
  rcases hu.eq_or_lt with rfl | hupos
  · simp only [Real.zero_rpow hμ0.ne', Complex.ofReal_zero, mul_zero, add_zero, div_one,
      Complex.mittagLeffler_zero]
    exact (by linarith : ‖(Complex.Gamma b)⁻¹‖ ≤ ‖(Complex.Gamma b)⁻¹‖ + 1).trans (le_max_right _ _)
  have hge : r ≤ |(lam * ((u ^ μ : ℝ) : ℂ)).arg| := by
    rw [Complex.arg_mul_ofReal _ (Real.rpow_pos_of_pos hupos μ)]
    dsimp only [r]; linarith [min_le_left |lam.arg| (Real.pi * μ)]
  have hnorm : ‖lam * ((u ^ μ : ℝ) : ℂ)‖ = ‖lam‖ * u ^ μ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hupos μ).le]
  exact (hnorm ▸ hbd _ hge).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma rpow_two_mul_neg (β : ℝ) : (2 : ℝ) ^ β * 2 ^ (-β) = 1 := by
  rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]

private lemma inv_one_add_mul_rpow_le {μ β c u : ℝ} (hβ0 : 0 < β) (hβμ : β < μ)
    (hc : 0 < c) (hu : 0 ≤ u) :
    1 / (1 + c * u ^ μ) ≤ (2 ^ β * (1 + c⁻¹)) * (1 + u) ^ (-β) := by
  have h2β : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos zero_lt_two β
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1 : 1 / (1 + c * u ^ μ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [mul_nonneg hc.le (Real.rpow_nonneg hu μ)]) (by positivity)
    have h2 : (2 : ℝ) ^ (-β) ≤ (1 + u) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have h3 : 1 ≤ 2 ^ β * (1 + u) ^ (-β) :=
      (rpow_two_mul_neg β).symm.trans_le (mul_le_mul_of_nonneg_left h2 h2β.le)
    exact h1.trans (h3.trans (by
      have := Real.rpow_pos_of_pos (by linarith : 0 < 1 + u) (-β)
      have := inv_pos.mpr hc; nlinarith))
  · have hrp1 : (1 + u) ^ β ≤ 2 ^ β * u ^ μ := ((Real.rpow_le_rpow (by positivity)
      (by linarith : 1 + u ≤ 2 * u) hβ0.le).trans_eq (Real.mul_rpow zero_le_two hu)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1.le hβμ.le) h2β.le)
    have hden : c * 2 ^ (-β) * (1 + u) ^ β ≤ 1 + c * u ^ μ := by
      have hmul := mul_le_mul_of_nonneg_left hrp1
        (mul_pos hc (Real.rpow_pos_of_pos zero_lt_two (-β))).le
      have h2c : c * 2 ^ (-β) * (2 ^ β * u ^ μ) = c * u ^ μ := by
        rw [← mul_assoc, mul_assoc c, mul_comm (2 ^ (-β)), rpow_two_mul_neg, mul_one]
      linarith
    calc 1 / (1 + c * u ^ μ) ≤ 1 / (c * 2 ^ (-β) * (1 + u) ^ β) :=
          one_div_le_one_div_of_le (mul_pos (mul_pos hc (Real.rpow_pos_of_pos zero_lt_two (-β)))
            (Real.rpow_pos_of_pos (by positivity) β)) hden
      _ = (2 ^ β * c⁻¹) * (1 + u) ^ (-β) := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_neg (by positivity : 0 ≤ 1 + u)]
          field_simp [hc.ne', h2β.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 1 + u) β).ne']
      _ ≤ (2 ^ β * (1 + c⁻¹)) * (1 + u) ^ (-β) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_pos_of_pos (by positivity) _).le

private lemma rpow_div_one_add_mul_rpow_le {μ δ c v : ℝ} (hδ0 : 0 < δ) (hδμ : δ < μ)
    (hc : 0 < c) (hv : 0 < v) :
    v ^ (μ - 1) / (1 + c * v ^ μ) ≤ (1 + c⁻¹) * v ^ (δ - 1) := by
  rcases le_or_gt v 1 with hv1 | hv1
  · calc v ^ (μ - 1) / (1 + c * v ^ μ) ≤ v ^ (μ - 1) := div_le_self (Real.rpow_nonneg hv.le _)
          (by linarith [mul_nonneg hc.le (Real.rpow_nonneg hv.le μ)])
      _ ≤ v ^ (δ - 1) := Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)
      _ ≤ (1 + c⁻¹) * v ^ (δ - 1) := by nlinarith [inv_pos.mpr hc, Real.rpow_pos_of_pos hv (δ - 1)]
  · calc v ^ (μ - 1) / (1 + c * v ^ μ) ≤ v ^ (μ - 1) / (c * v ^ μ) := div_le_div_of_nonneg_left
          (Real.rpow_nonneg hv.le _) (mul_pos hc (Real.rpow_pos_of_pos hv μ)) (by linarith)
      _ = c⁻¹ * v ^ (-1 : ℝ) := by
          rw [mul_comm c, ← div_div, ← Real.rpow_sub hv, show μ - 1 - μ = -1 by ring,
            div_eq_inv_mul]
      _ ≤ c⁻¹ * v ^ (δ - 1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)) (inv_pos.mpr hc).le
      _ ≤ (1 + c⁻¹) * v ^ (δ - 1) := by nlinarith [Real.rpow_pos_of_pos hv (δ - 1)]

private lemma ofReal_smul_pi_complex {ι : Type*} (c : ℝ) (v : ι → ℂ) : (c : ℂ) • v = c • v :=
  funext fun _ ↦ Complex.real_smul
section FintypeResolvent
variable {ι : Type*} [Fintype ι]
private noncomputable def mlResolvent (μ a : ℝ) (lam : ℂ) (f : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  ∫ s in Ioo a t, mlKernel μ lam (t - s) • f s

private noncomputable def mlShift (μ a : ℝ) (lam : ℂ) (f : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  f t + lam • mlResolvent μ a lam f t

private lemma integrableOn_mlKernel_smul {μ a t : ℝ} (hμ : 0 < μ) (lam : ℂ) {f : ℝ → ι → ℂ}
    (hf : ContinuousOn f (Icc a t)) :
    IntegrableOn (fun s ↦ mlKernel μ lam (t - s) • f s) (Ioo a t) := by
  rcases le_or_gt t a with hle | hlt; · rw [Ioo_eq_empty_of_le hle]; exact integrableOn_empty
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_mlKernel hμ lam (sub_pos.mpr hlt).le
  refine ((MeasureTheory.integrableOn_sub_rpow_Ioo_local hμ hlt.le).const_mul (C * M)).mono'
    ((((measurable_mlKernel hμ lam).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).smul
      ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; rw [norm_smul]
  exact (mul_le_mul (hC (t - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hs.1]⟩)
    (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
    (mul_nonneg hC_nn (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))).trans_eq (by ring)

private lemma continuousOn_mlResolvent_Ici {μ a : ℝ} (hμ : 0 < μ) (lam : ℂ) {f : ℝ → ι → ℂ}
    (hf : ContinuousOn f (Ici a)) : ContinuousOn (mlResolvent μ a lam f) (Ici a) := by
  refine continuousOn_Ici_of_forall_Icc fun b hb ↦ ?_
  let k := mlKernel μ lam
  let fext : ℝ → ι → ℂ := fun t ↦ f (max a (min b t))
  have hfext : Continuous fext := hf.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦ le_max_left _ _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.mono Icc_subset_Ici_self)
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_mlKernel hμ lam (sub_pos.mpr hb).le
  let F : ℝ → ℝ → ι → ℂ := fun x u ↦ (Ioo 0 (x - a)).indicator (fun u ↦ k u • fext (x - u)) u
  have hcont : Continuous fun x ↦ ∫ u in Ioo 0 (b - a), F x u :=
    continuous_iff_continuousAt.mpr fun x₀ ↦ continuousAt_of_dominated
      (Eventually.of_forall fun _ ↦ (((measurable_mlKernel hμ lam).aestronglyMeasurable).smul
        (hfext.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).indicator
        measurableSet_Ioo)
      (Eventually.of_forall fun x ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hux : u ∈ Ioo 0 (x - a)
        · simp only [F, indicator_of_mem hux, norm_smul]
          exact (mul_le_mul (hC u (Ioo_subset_Icc_self hu))
            (hM _ ⟨le_max_left _ _, max_le hb.le (min_le_left _ _)⟩) (norm_nonneg _)
            (mul_nonneg hC_nn (Real.rpow_nonneg hu.1.le _))).trans_eq (by ring)
        · simp only [F, indicator_of_notMem hux, norm_zero]
          exact mul_nonneg (mul_nonneg hC_nn ((norm_nonneg (f a)).trans (hM a ⟨le_rfl, hb.le⟩)))
            (Real.rpow_nonneg hu.1.le _))
      ((IntegrableOn.congr_fun
        (MeasureTheory.integrableOn_rpow_sub_Ioo_local (a := 0) hμ (sub_pos.mpr hb).le)
        (g := fun u ↦ u ^ (μ - 1)) (fun _ _ ↦ by simp) measurableSet_Ioo).const_mul (C * M))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (show ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x₀ - a by rw [ae_iff]; simp)]
          with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · refine ((continuousAt_const (y := k u)).smul (hfext.continuousAt.comp
            (f := fun x ↦ x - u) (continuousAt_id.sub continuousAt_const))).congr ?_
          filter_upwards [Ioi_mem_nhds (by linarith : u + a < x₀)] with x hx
          exact (indicator_of_mem (s := Ioo 0 (x - a)) ⟨hu.1, by linarith [mem_Ioi.mp hx]⟩
            (fun v ↦ k v • fext (x - v))).symm
        · refine (continuousAt_const (y := (0 : ι → ℂ))).congr ?_
          filter_upwards [Iio_mem_nhds (by linarith : x₀ < u + a)] with x hx
          exact (indicator_of_notMem (fun h : u ∈ Ioo 0 (x - a) ↦ by
            linarith [h.2, mem_Iio.mp hx]) _).symm)
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  dsimp only [F]; rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (sub_le_sub_right hx.2 a))]
  rcases eq_or_lt_of_le hx.1 with rfl | hax; · simp [mlResolvent]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ k u • fext (x - u)) x
    (a := a) (b := x)
  simp only [sub_self] at hcomp
  have h1 : mlResolvent μ a lam f x = ∫ t in Ioo a x, k (x - t) • fext (x - (x - t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      dsimp only [fext]
      rw [sub_sub_cancel, min_eq_right (ht.2.le.trans hx.2), max_eq_right ht.1.le]
  rw [h1]; symm; rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_pos.mpr hax).le,
    ← intervalIntegral.integral_of_le hax.le, ← hcomp]

private lemma mlShift_riemannLiouvilleIntegral {μ a t : ℝ} (hμ : 0 < μ) (lam : ℂ)
    {f : ℝ → ι → ℂ} (hf : ContinuousOn f (Ici a)) (hat : a ≤ t) :
    mlShift μ a lam (riemannLiouvilleIntegral μ a f) t = mlResolvent μ a lam f t := by
  rcases eq_or_lt_of_le hat with rfl | hlt; · simp [mlShift, mlResolvent]
  have hf_at : ContinuousOn f (Icc a t) := hf.mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_at
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_mlKernel hμ lam (sub_pos.mpr hlt).le
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hdom : IntegrableOn (fun u ↦ (t - u) ^ (μ + μ - 1) * ‖f u‖) (Ioo a t) :=
    ((MeasureTheory.integrableOn_sub_rpow_Ioo_local (add_pos hμ hμ) hlt.le).mul_const M).mono'
      (((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable.mul
        ((hf_at.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).norm)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
            (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hM u (Ioo_subset_Icc_self hu))
            (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))
  have hswap := MeasureTheory.setIntegral_Ioo_swap_smul (𝕜 := ℂ) (k₁ := mlKernel μ lam)
    (k₂ := fun v ↦ ((v ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) (f := f) hμ hμ hC_nn
    (measurable_mlKernel hμ lam)
    (Complex.measurable_ofReal.comp ((measurable_id.pow_const _).div_const _)) hC
    (fun v hv ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.rpow_nonneg hv.1 _), abs_of_pos hGμ, div_eq_inv_mul])
    ((hf_at.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) hdom
  have hlhs : mlResolvent μ a lam (riemannLiouvilleIntegral μ a f) t =
      ∫ u in Ioo a t, (∫ s in Ioo u t, mlKernel μ lam (t - s) *
        (((s - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) • f u := by
    refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans hswap
    rw [riemannLiouvilleIntegral_def]
    exact congrArg (mlKernel μ lam (t - s) • ·)
      (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (ofReal_smul_pi_complex _ _).symm)
  have hrhs : lam • (∫ u in Ioo a t, (∫ s in Ioo u t, mlKernel μ lam (t - s) *
      (((s - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) • f u) =
      mlResolvent μ a lam f t - riemannLiouvilleIntegral μ a f t := by
    rw [← integral_smul, show (∫ u in Ioo a t, lam • (∫ s in Ioo u t, mlKernel μ lam (t - s) *
        (((s - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ)) • f u) =
        ∫ u in Ioo a t, (mlKernel μ lam (t - u) • f u -
          ((t - u) ^ (μ - 1) / Real.Gamma μ) • f u) from
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        have htu : 0 < t - u := sub_pos.mpr hu.2
        have hrec := Complex.mittagLeffler_sub_inv_Gamma (α := (μ : ℂ)) (by simpa using hμ)
          (μ : ℂ) (lam * (((t - u) ^ μ : ℝ) : ℂ))
        rw [smul_smul, integral_mlKernel_mul_sub_rpow hμ hμ lam hu.2,
          show (t - u) ^ (μ + μ - 1) = (t - u) ^ (μ - 1) * (t - u) ^ μ by
            rw [← Real.rpow_add htu]; congr 1; ring, Complex.ofReal_mul, Complex.ofReal_add,
          show lam * ((((t - u) ^ (μ - 1) : ℝ) : ℂ) * (((t - u) ^ μ : ℝ) : ℂ) *
              Complex.mittagLeffler (μ : ℂ) ((μ : ℂ) + (μ : ℂ)) (lam * (((t - u) ^ μ : ℝ) : ℂ))) =
            (((t - u) ^ (μ - 1) : ℝ) : ℂ) * (lam * (((t - u) ^ μ : ℝ) : ℂ) *
              Complex.mittagLeffler (μ : ℂ) ((μ : ℂ) + (μ : ℂ)) (lam * (((t - u) ^ μ : ℝ) : ℂ)))
            by ring, ← hrec, show (((t - u) ^ (μ - 1) : ℝ) : ℂ) *
              (Complex.mittagLeffler (μ : ℂ) (μ : ℂ) (lam * (((t - u) ^ μ : ℝ) : ℂ)) -
                (Complex.Gamma (μ : ℂ))⁻¹) =
              mlKernel μ lam (t - u) - (((t - u) ^ (μ - 1) / Real.Gamma μ : ℝ) : ℂ) by
            dsimp only [mlKernel]; rw [Complex.Gamma_ofReal]; push_cast; ring,
          sub_smul, ofReal_smul_pi_complex],
      integral_sub (integrableOn_mlKernel_smul hμ lam hf_at)
        (hf_at.riemannLiouvilleIntegrable hμ), mlResolvent, riemannLiouvilleIntegral_def]
  dsimp only [mlShift]; rw [hlhs, hrhs, add_sub_cancel]

private lemma mlShift_add {μ a t : ℝ} (hμ : 0 < μ) (lam : ℂ) {f g : ℝ → ι → ℂ}
    (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a)) :
    mlShift μ a lam (fun s ↦ f s + g s) t = mlShift μ a lam f t + mlShift μ a lam g t := by
  have hres : mlResolvent μ a lam (fun s ↦ f s + g s) t =
      mlResolvent μ a lam f t + mlResolvent μ a lam g t := by
    dsimp only [mlResolvent]; simp_rw [smul_add]
    exact integral_add (integrableOn_mlKernel_smul hμ lam (hf.mono Icc_subset_Ici_self))
      (integrableOn_mlKernel_smul hμ lam (hg.mono Icc_subset_Ici_self))
  dsimp only [mlShift]; rw [hres, smul_add]; abel

private lemma mlShift_smul {μ a t : ℝ} (lam c : ℂ) (f : ℝ → ι → ℂ) :
    mlShift μ a lam (fun s ↦ c • f s) t = c • mlShift μ a lam f t := by
  have hres : mlResolvent μ a lam (fun s ↦ c • f s) t = c • mlResolvent μ a lam f t := by
    dsimp only [mlResolvent]; rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_comm _ c _
  dsimp only [mlShift]; rw [hres, smul_add, smul_comm lam c]

private lemma mlShift_congr_Ici {μ a t : ℝ} (lam : ℂ) {f g : ℝ → ι → ℂ}
    (hfg : EqOn f g (Ici a)) (hat : a ≤ t) :
    mlShift μ a lam f t = mlShift μ a lam g t := by
  dsimp only [mlShift, mlResolvent]; rw [hfg hat]; congr 2
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hfg (mem_Ici.mpr hs.1.le)]

private lemma mlShift_sub_riemannLiouvilleIntegral {μ a t : ℝ} (hμ : 0 < μ) (lam : ℂ)
    {f : ℝ → ι → ℂ} (hf : ContinuousOn f (Ici a)) (hat : a ≤ t) :
    mlShift μ a lam (fun s ↦ f s - lam • riemannLiouvilleIntegral μ a f s) t = f t := by
  have hJ : ContinuousOn (fun s ↦ (-lam) • riemannLiouvilleIntegral μ a f s) (Ici a) :=
    (continuousOn_riemannLiouvilleIntegral_Ici hμ hf).const_smul (-lam)
  rw [show (fun s ↦ f s - lam • riemannLiouvilleIntegral μ a f s) =
      fun s ↦ f s + (-lam) • riemannLiouvilleIntegral μ a f s by
        ext s; rw [neg_smul, sub_eq_add_neg],
    mlShift_add hμ lam hf hJ, mlShift_smul, mlShift_riemannLiouvilleIntegral hμ lam hf hat]
  dsimp only [mlShift]; rw [neg_smul, add_neg_cancel_right]

private lemma mlShift_const {μ a t : ℝ} (hμ : 0 < μ) (lam : ℂ) (v : ι → ℂ) (hat : a ≤ t) :
    mlShift μ a lam (fun _ ↦ v) t =
      Complex.mittagLefflerOne (μ : ℂ) (lam * (((t - a) ^ μ : ℝ) : ℂ)) • v := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp [mlShift, mlResolvent, Real.zero_rpow hμ.ne']
  have heval := integral_mlKernel_mul_sub_rpow hμ zero_lt_one lam hlt
  simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, Complex.ofReal_one, mul_one,
    add_sub_cancel_right] at heval
  have hrec := Complex.mittagLeffler_sub_inv_Gamma (α := (μ : ℂ)) (by simpa using hμ) 1
    (lam * (((t - a) ^ μ : ℝ) : ℂ))
  rw [Complex.Gamma_one, inv_one, ← Complex.mittagLefflerOne_def] at hrec
  dsimp only [mlShift, mlResolvent]
  rw [integral_smul_const, smul_smul, heval, Complex.ofReal_add, Complex.ofReal_one, ← mul_assoc,
    ← hrec]
  nth_rw 1 [← one_smul ℂ v]; rw [← add_smul, add_sub_cancel]

private lemma mlResolvent_one_step {μ a t : ℝ} (hμ : 0 < μ) (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) (lam : ℂ)
    {w : ℝ → ι → ℂ} (hw : ContinuousOn w (Ici a)) (hat : a ≤ t) :
    w t = mlShift μ a lam (fun s ↦ w s - L (riemannLiouvilleIntegral μ a w s)) t +
      mlResolvent μ a lam (fun s ↦ L (w s) - lam • w s) t := by
  let g₁ : ℝ → ι → ℂ := fun s ↦ w s - L (riemannLiouvilleIntegral μ a w s)
  let h : ℝ → ι → ℂ := fun τ ↦ L (w τ) - lam • w τ
  let g₂ : ℝ → ι → ℂ := riemannLiouvilleIntegral μ a h
  have hh_cont : ContinuousOn h (Ici a) :=
    (L.continuous.comp_continuousOn hw).sub (hw.const_smul lam)
  have hg₁_cont : ContinuousOn g₁ (Ici a) :=
    hw.sub (L.continuous.comp_continuousOn (continuousOn_riemannLiouvilleIntegral_Ici hμ hw))
  have hg₂_cont : ContinuousOn g₂ (Ici a) := continuousOn_riemannLiouvilleIntegral_Ici hμ hh_cont
  have hsum_eq : EqOn (fun s ↦ g₁ s + g₂ s)
      (fun s ↦ w s - lam • riemannLiouvilleIntegral μ a w s) (Ici a) := fun s _ ↦ by
    have hw_s : ContinuousOn w (Icc a s) := hw.mono Icc_subset_Ici_self
    have hL_comm : L (riemannLiouvilleIntegral μ a w s) =
        riemannLiouvilleIntegral μ a (fun τ ↦ L (w τ)) s :=
      (L.restrictScalars ℝ).comp_riemannLiouvilleIntegral (x := s)
        (hw_s.riemannLiouvilleIntegrable hμ)
    have hlam_comm : lam • riemannLiouvilleIntegral μ a w s =
        riemannLiouvilleIntegral μ a (fun τ ↦ lam • w τ) s :=
      ((lam • ContinuousLinearMap.id ℂ (ι → ℂ)).restrictScalars ℝ).comp_riemannLiouvilleIntegral
        (x := s) (hw_s.riemannLiouvilleIntegrable hμ)
    have hsub : g₂ s = riemannLiouvilleIntegral μ a (fun τ ↦ L (w τ)) s -
        riemannLiouvilleIntegral μ a (fun τ ↦ lam • w τ) s :=
      riemannLiouvilleIntegral_sub (x := s)
        ((L.continuous.comp_continuousOn hw_s).riemannLiouvilleIntegrable hμ)
        ((hw_s.const_smul lam).riemannLiouvilleIntegrable hμ)
    dsimp only [g₁]; rw [hsub, ← hL_comm, ← hlam_comm]; abel
  calc w t = mlShift μ a lam (fun s ↦ w s - lam • riemannLiouvilleIntegral μ a w s) t :=
        (mlShift_sub_riemannLiouvilleIntegral hμ lam hw hat).symm
    _ = mlShift μ a lam (fun s ↦ g₁ s + g₂ s) t := (mlShift_congr_Ici lam hsum_eq hat).symm
    _ = mlShift μ a lam g₁ t + mlShift μ a lam g₂ t := mlShift_add hμ lam hg₁_cont hg₂_cont
    _ = _ := by rw [mlShift_riemannLiouvilleIntegral hμ lam hh_cont hat]

private def IsRpowDecaying (μ a : ℝ) (w : ℝ → ι → ℂ) : Prop :=
  ContinuousOn w (Ici a) ∧ ∀ β ∈ Ioo 0 μ, ∃ C > 0, ∀ t ≥ a, ‖w t‖ ≤ C * (1 + (t - a)) ^ (-β)

private lemma isRpowDecaying_congr {μ a : ℝ} {w₁ w₂ : ℝ → ι → ℂ}
    (hw₁ : IsRpowDecaying μ a w₁) (heq : EqOn w₁ w₂ (Ici a)) : IsRpowDecaying μ a w₂ :=
  ⟨hw₁.1.congr heq.symm, fun β hβ ↦ let ⟨C, hC, hbd⟩ := hw₁.2 β hβ
    ⟨C, hC, fun t ht ↦ by rw [← heq ht]; exact hbd t ht⟩⟩

private lemma isRpowDecaying_zero (μ a : ℝ) : IsRpowDecaying μ a (0 : ℝ → ι → ℂ) :=
  ⟨continuousOn_const, fun β _ ↦ ⟨1, zero_lt_one, fun t ht ↦ by
    simp only [Pi.zero_apply, norm_zero, one_mul]; exact Real.rpow_nonneg (by linarith) (-β)⟩⟩

private lemma IsRpowDecaying.add {μ a : ℝ} {w₁ w₂ : ℝ → ι → ℂ}
    (h₁ : IsRpowDecaying μ a w₁) (h₂ : IsRpowDecaying μ a w₂) :
    IsRpowDecaying μ a (fun t ↦ w₁ t + w₂ t) :=
  ⟨h₁.1.add h₂.1, fun β hβ ↦ by
    obtain ⟨C₁, hC₁, hbd₁⟩ := h₁.2 β hβ; obtain ⟨C₂, hC₂, hbd₂⟩ := h₂.2 β hβ
    exact ⟨C₁ + C₂, add_pos hC₁ hC₂, fun t ht ↦ by
      rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hbd₁ t ht) (hbd₂ t ht))⟩⟩

private lemma isRpowDecaying_mlShift_const {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam : ℂ}
    (hlam : Real.pi * μ / 2 < |lam.arg|) (v : ι → ℂ) :
    IsRpowDecaying μ a (mlShift μ a lam (fun _ ↦ v)) := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hlam; nlinarith [Real.pi_pos]
  obtain ⟨CE, hCE, hbdE⟩ := exists_norm_mittagLeffler_mul_rpow_le hμ0 hμ1 1 hlam
  refine ⟨continuousOn_const.add
    ((continuousOn_mlResolvent_Ici hμ0 lam continuousOn_const).const_smul lam), fun β hβ ↦ ?_⟩
  let K : ℝ := CE * (‖v‖ + 1) * (2 ^ β * (1 + ‖lam‖⁻¹))
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  rw [mlShift_const hμ0 lam v ht, norm_smul, Complex.mittagLefflerOne_def]
  have hu : 0 ≤ t - a := sub_nonneg.mpr ht
  exact ((mul_le_mul (hbdE (t - a) hu) (by linarith : ‖v‖ ≤ ‖v‖ + 1) (norm_nonneg _)
    (by positivity)).trans_eq (by ring : (CE / (1 + ‖lam‖ * (t - a) ^ μ)) * (‖v‖ + 1) =
      CE * (‖v‖ + 1) * (1 / (1 + ‖lam‖ * (t - a) ^ μ)))).trans
    ((mul_le_mul_of_nonneg_left (inv_one_add_mul_rpow_le hβ.1 hβ.2 hlam_pos hu)
      (by positivity)).trans_eq (by dsimp only [K]; ring))

private lemma IsRpowDecaying.mlResolvent {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam : ℂ}
    (hlam : Real.pi * μ / 2 < |lam.arg|) {g : ℝ → ι → ℂ} (hg : IsRpowDecaying μ a g) :
    IsRpowDecaying μ a (Matrix.mlResolvent μ a lam g) := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hlam; nlinarith [Real.pi_pos]
  obtain ⟨CE, hCE, hbdE⟩ := exists_norm_mittagLeffler_mul_rpow_le hμ0 hμ1 (μ : ℂ) hlam
  have hcont : ContinuousOn (Matrix.mlResolvent μ a lam g) (Ici a) :=
    continuousOn_mlResolvent_Ici hμ0 lam hg.1
  refine ⟨hcont, fun β hβ ↦ ?_⟩
  let β₁ : ℝ := (β + μ) / 2; let δ : ℝ := (μ - β) / 2
  have hβ₁ : β₁ ∈ Ioo 0 μ := ⟨by dsimp [β₁]; linarith [hβ.1], by dsimp [β₁]; linarith [hβ.2]⟩
  have hδ0 : 0 < δ := by dsimp [δ]; linarith [hβ.2]
  have hδμ : δ < μ := by dsimp [δ]; linarith [hβ.1]
  have h1β₁ : 0 < 1 - β₁ := by dsimp [β₁]; linarith [hβ.2]
  obtain ⟨Cg, hCg, hbdg⟩ := hg.2 β₁ hβ₁
  let A : ℝ := CE * (1 + ‖lam‖⁻¹) * Cg
  let K₁ : ℝ := A * (Real.Gamma δ * Real.Gamma (1 - β₁) / Real.Gamma (δ + (1 - β₁)))
  have hK₁_pos : 0 < K₁ := by
    dsimp only [K₁, A]; have := Real.Gamma_pos_of_pos hδ0; have := Real.Gamma_pos_of_pos h1β₁
    have := Real.Gamma_pos_of_pos (add_pos hδ0 h1β₁); positivity
  have hfar : ∀ t > a, ‖Matrix.mlResolvent μ a lam g t‖ ≤ K₁ * (t - a) ^ (-β) := fun t ht ↦ by
    dsimp only [Matrix.mlResolvent]
    refine (norm_integral_le_of_norm_le
      ((MeasureTheory.integrableOn_beta_Ioo hδ0 h1β₁ ht).const_mul A) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hk : ‖mlKernel μ lam (t - s)‖ ≤ CE * (1 + ‖lam‖⁻¹) * (t - s) ^ (δ - 1) := by
        dsimp only [mlKernel]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _)]
        exact ((mul_le_mul_of_nonneg_left (hbdE (t - s) hts.le)
          (Real.rpow_nonneg hts.le _)).trans_eq (by ring : (t - s) ^ (μ - 1) *
            (CE / (1 + ‖lam‖ * (t - s) ^ μ)) =
              CE * ((t - s) ^ (μ - 1) / (1 + ‖lam‖ * (t - s) ^ μ)))).trans
          ((mul_le_mul_of_nonneg_left (rpow_div_one_add_mul_rpow_le hδ0 hδμ hlam_pos hts)
            hCE.le).trans_eq (by ring))
      have hgs : ‖g s‖ ≤ Cg * (s - a) ^ (1 - β₁ - 1) := (hbdg s hs.1.le).trans (by
        rw [show 1 - β₁ - 1 = -β₁ by ring]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.1)
          (by linarith) (by linarith [hβ₁.1])) hCg.le)
      rw [norm_smul]
      exact (mul_le_mul hk hgs (norm_nonneg _) (by positivity)).trans_eq (by dsimp [A]; ring)
    · rw [integral_const_mul, MeasureTheory.integral_beta_Ioo hδ0 h1β₁ ht,
        show δ + (1 - β₁) - 1 = -β by dsimp [δ, β₁]; ring]
      exact le_of_eq (by dsimp [K₁]; ring)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a (a + 1)) (hcont.mono Icc_subset_Ici_self)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, by linarith⟩)
  let C : ℝ := max ((M + 1) * 2 ^ β) (K₁ * 2 ^ β)
  refine ⟨C, lt_of_lt_of_le (mul_pos hK₁_pos (Real.rpow_pos_of_pos zero_lt_two β))
    (le_max_right _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t (a + 1) with ht1 | ht1
  · have h2 : (2 : ℝ) ^ (-β) ≤ (1 + (t - a)) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith [hβ.1])
    calc ‖Matrix.mlResolvent μ a lam g t‖ ≤ M + 1 := by linarith [hM t ⟨ht, ht1⟩]
      _ = (M + 1) * 2 ^ β * 2 ^ (-β) := by rw [mul_assoc, rpow_two_mul_neg, mul_one]
      _ ≤ (M + 1) * 2 ^ β * (1 + (t - a)) ^ (-β) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ C * (1 + (t - a)) ^ (-β) := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by linarith) _)
  · have hle : 2 ^ (-β) * (t - a) ^ (-β) ≤ (1 + (t - a)) ^ (-β) := by
      rw [← Real.mul_rpow zero_le_two (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith [hβ.1])
    have hrp : (t - a) ^ (-β) ≤ 2 ^ β * (1 + (t - a)) ^ (-β) := by
      calc (t - a) ^ (-β) = 2 ^ β * (2 ^ (-β) * (t - a) ^ (-β)) := by
            rw [← mul_assoc, rpow_two_mul_neg, one_mul]
        _ ≤ 2 ^ β * (1 + (t - a)) ^ (-β) := mul_le_mul_of_nonneg_left hle (by positivity)
    exact ((hfar t (by linarith)).trans (mul_le_mul_of_nonneg_left hrp hK₁_pos.le)).trans
      ((le_of_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (by linarith) _)))

private lemma isRpowDecaying_of_list_prod_eq_zero {μ a : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) :
    ∀ (l : List ℂ), (∀ r ∈ l, Real.pi * μ / 2 < |r.arg|) →
      ∀ (w : ℝ → ι → ℂ), ContinuousOn w (Ici a) →
        (∃ v : ι → ℂ, ∀ t ≥ a, w t - L (riemannLiouvilleIntegral μ a w t) = v) →
        (∀ t ≥ a, (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod (w t) = 0) →
        IsRpowDecaying μ a w
  | [], _, w, _, _, hprod => isRpowDecaying_congr (isRpowDecaying_zero μ a) fun t ht ↦ by
      have hp := hprod t ht; simp at hp; exact hp.symm
  | lam :: l, hl, w, hw_cont, ⟨v, hv⟩, hprod => by
      let T : (ι → ℂ) →L[ℂ] (ι → ℂ) := L - lam • ContinuousLinearMap.id ℂ (ι → ℂ)
      have hcomm_single : ∀ r : ℂ, Commute T (L - r • ContinuousLinearMap.id ℂ (ι → ℂ)) :=
        fun r ↦ ContinuousLinearMap.ext fun x ↦ by
          change T ((L - r • ContinuousLinearMap.id ℂ (ι → ℂ)) x) =
            (L - r • ContinuousLinearMap.id ℂ (ι → ℂ)) (T x)
          simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
            smul_sub]
          rw [smul_comm lam r]; abel
      have hcomm_prod : Commute T
          (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod :=
        Commute.list_prod_right _ _ fun A hA ↦ by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hA; exact hcomm_single r
      let w₁ : ℝ → ι → ℂ := fun t ↦ T (w t)
      have hw₁_cont : ContinuousOn w₁ (Ici a) := T.continuous.comp_continuousOn hw_cont
      have hw₁_vol : ∃ v₁ : ι → ℂ, ∀ t ≥ a,
          w₁ t - L (riemannLiouvilleIntegral μ a w₁ t) = v₁ := ⟨T v, fun t ht ↦ by
        have hT_comm : T (riemannLiouvilleIntegral μ a w t) = riemannLiouvilleIntegral μ a w₁ t :=
          (T.restrictScalars ℝ).comp_riemannLiouvilleIntegral (x := t)
            ((hw_cont.mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hμ0)
        have hc := hcomm_single 0; simp only [zero_smul, sub_zero] at hc
        have hTL : L (T (riemannLiouvilleIntegral μ a w t)) =
            T (L (riemannLiouvilleIntegral μ a w t)) := DFunLike.congr_fun hc.symm _
        dsimp only [w₁]; rw [← hT_comm, hTL, ← map_sub, hv t ht]⟩
      have hw₁_prod : ∀ t ≥ a,
          (l.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod (w₁ t) = 0 := fun t ht ↦ by
        simpa [List.map_cons, List.prod_cons, T, w₁] using
          (DFunLike.congr_fun hcomm_prod.symm (w t)).trans (hprod t ht)
      have ih := isRpowDecaying_of_list_prod_eq_zero hμ0 hμ1 L l
        (fun r hr ↦ hl r (List.mem_cons_of_mem lam hr)) w₁ hw₁_cont hw₁_vol hw₁_prod
      refine isRpowDecaying_congr
        ((isRpowDecaying_mlShift_const hμ0 hμ1 (hl lam List.mem_cons_self) v).add
          (ih.mlResolvent hμ0 hμ1 (hl lam List.mem_cons_self))) fun t ht ↦ ?_
      have hone := mlResolvent_one_step hμ0 L lam hw_cont ht
      rw [mlShift_congr_Ici (μ := μ) (a := a) (t := t) lam
        (f := fun s ↦ w s - L (riemannLiouvilleIntegral μ a w s)) (g := fun _ ↦ v) hv ht] at hone
      exact hone.symm
end FintypeResolvent

section MainMatignonTheorems
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matignon's sectorial asymptotic stability theorem (algebraic decay)**: for any real square
matrix `M : Matrix ι ι ℝ`, if $0 < \mu < 1$, `M.IsMatignonStable μ`, and $0 < \beta < \mu$, then
every solution $y$ of `M.IsCaputoLinearSol μ a y` satisfies
$\|y(t)\| \le C (1 + (t - a))^{-\beta}$ on $[a, \infty)$ for some $C > 0$. -/
theorem IsMatignonStable.exists_rpow_decay {μ β : ℝ} {M : Matrix ι ι ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : M.IsMatignonStable μ)
    (hβ0 : 0 < β) (hβμ : β < μ) {a : ℝ} {y : ℝ → ι → ℝ} (hy : M.IsCaputoLinearSol μ a y) :
    ∃ C > 0, ∀ t ≥ a, ‖y t‖ ≤ C * (1 + (t - a)) ^ (-β) := by
  let M_ℂ : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := LinearMap.toContinuousLinearMap M_ℂ.mulVecLin
  let ι_ℂ : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let z : ℝ → ι → ℂ := fun t ↦ ι_ℂ (y t)
  have hz_cont : ContinuousOn z (Ici a) := ι_ℂ.continuous.comp_continuousOn hy.1
  have hmul_comm : ∀ v : ι → ℝ, ι_ℂ (M *ᵥ v) = L (ι_ℂ v) := fun v ↦ by
    ext i; simp [ι_ℂ, L, M_ℂ, Matrix.mulVec, dotProduct]
  have hz_vol : ∀ t ≥ a, z t - L (riemannLiouvilleIntegral μ a z t) = z a := fun t ht ↦ by
    have hvol := hy.eq_add_riemannLiouvilleIntegral hμ0 hμ1 ht
    have h1 : ι_ℂ (riemannLiouvilleIntegral μ a (fun s ↦ M *ᵥ y s) t) =
        riemannLiouvilleIntegral μ a (fun s ↦ ι_ℂ (M *ᵥ y s)) t :=
      ι_ℂ.comp_riemannLiouvilleIntegral
        (((LinearMap.toContinuousLinearMap M.mulVecLin).continuous.comp_continuousOn
          (hy.1.mono Icc_subset_Ici_self)).riemannLiouvilleIntegrable hμ0)
    have h2 : L (riemannLiouvilleIntegral μ a z t) =
        riemannLiouvilleIntegral μ a (fun s ↦ L (z s)) t :=
      (L.restrictScalars ℝ).comp_riemannLiouvilleIntegral
        ((hz_cont.mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hμ0)
    refine sub_eq_of_eq_add ?_
    calc z t = ι_ℂ (y a) + ι_ℂ (riemannLiouvilleIntegral μ a (fun s ↦ M *ᵥ y s) t) := by
          rw [← map_add]; exact congrArg ι_ℂ hvol
      _ = z a + riemannLiouvilleIntegral μ a (fun s ↦ L (z s)) t := by
          rw [h1]; congr 1; exact riemannLiouvilleIntegral_congr fun s _ ↦ hmul_comm (y s)
      _ = z a + L (riemannLiouvilleIntegral μ a z t) := by rw [← h2]
  let p : ℂ[X] := M_ℂ.charpoly
  have hp_split : p = (p.roots.toList.map fun r : ℂ ↦ X - C r).prod := by
    have hs := (IsAlgClosed.splits p).eq_prod_roots_of_monic M_ℂ.charpoly_monic
    rwa [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at hs
  have haeval_L : aeval L p = 0 := by
    let φ : Matrix ι ι ℂ →ₐ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
      (Module.End.toContinuousLinearMap (ι → ℂ)).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom
    change aeval (φ M_ℂ) p = 0
    rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have hprod_zero : (p.roots.toList.map fun r ↦ L - r • ContinuousLinearMap.id ℂ (ι → ℂ)).prod =
      0 := by
    have hm := map_list_prod (aeval L) (p.roots.toList.map fun r : ℂ ↦ X - C r)
    rw [← hp_split, haeval_L, List.map_map] at hm
    refine (congrArg List.prod (List.map_congr_left fun r _ ↦ ?_)).symm.trans hm.symm
    ext v i; simp [Algebra.algebraMap_eq_smul_one]
  have hroots : ∀ r ∈ p.roots.toList, Real.pi * μ / 2 < |r.arg| := fun r hr ↦ by
    have hroot : p.eval r = 0 := (Polynomial.mem_roots M_ℂ.charpoly_monic.ne_zero).mp
      (Multiset.mem_toList.mp hr)
    rw [show p = M.charpoly.map (algebraMap ℝ ℂ) from Matrix.charpoly_map M _,
      Polynomial.eval_map_algebraMap] at hroot
    exact hM r hroot
  obtain ⟨C, hC, hbd⟩ := (isRpowDecaying_of_list_prod_eq_zero hμ0 hμ1 L p.roots.toList hroots z
    hz_cont ⟨z a, hz_vol⟩ fun _ _ ↦ by rw [hprod_zero]; rfl).2 β ⟨hβ0, hβμ⟩
  exact ⟨C, hC, fun t ht ↦ le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg (z t))).mpr fun i ↦ by
    simpa [z, ι_ℂ] using norm_le_pi_norm (z t) i) (hbd t ht)⟩

/-- **Matignon asymptotic convergence to zero** ($0 < \mu < 1$). -/
theorem IsMatignonStable.tendsto_atTop_zero {μ : ℝ} {M : Matrix ι ι ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : M.IsMatignonStable μ) {a : ℝ} {y : ℝ → ι → ℝ}
    (hy : M.IsCaputoLinearSol μ a y) : Tendsto y atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := hM.exists_rpow_decay hμ0 hμ1 (half_pos hμ0) (half_lt_self hμ0) hy
  refine squeeze_zero_norm' (a := fun t ↦ C * (1 + (t - a)) ^ (-(μ / 2))) ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with t ht using hbd t ht
  · have htop : Tendsto (fun t : ℝ ↦ 1 + (t - a)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop (half_pos hμ0)).comp htop).const_mul C

/-- Algebraic $O((1 + (t - a))^{-\beta})$ decay in Euclidean $L^2$ norm ($0 < \beta < \mu < 1$). -/
theorem IsMatignonStable.exists_euclidean_rpow_decay {μ β : ℝ} {M : Matrix ι ι ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : M.IsMatignonStable μ) (hβ0 : 0 < β) (hβμ : β < μ) {a : ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} (hy : M.IsCaputoEuclideanSol μ a y) :
    ∃ C > 0, ∀ t ≥ a, ‖y t‖ ≤ C * (1 + (t - a)) ^ (-β) := by
  obtain ⟨C₀, hC₀, hbd⟩ := hM.exists_rpow_decay hμ0 hμ1 hβ0 hβμ hy
  let T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap
  refine ⟨(‖T‖ + 1) * C₀, mul_pos (by positivity) hC₀, fun t ht ↦ ?_⟩
  exact ((congrArg norm (by ext i; rfl : y t = T (fun i ↦ y t i))).trans_le (T.le_opNorm _)).trans
    ((mul_le_mul (by linarith) (hbd t ht) (norm_nonneg _) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)

/-- Asymptotic convergence to `0` in `EuclideanSpace ℝ ι` ($0 < \mu < 1$). -/
theorem IsMatignonStable.tendsto_euclidean_atTop_zero {μ : ℝ} {M : Matrix ι ι ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : M.IsMatignonStable μ) {a : ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} (hy : M.IsCaputoEuclideanSol μ a y) : Tendsto y atTop (𝓝 0) :=
  (((EuclideanSpace.equiv ι ℝ).symm.continuous.continuousAt.tendsto.comp
    (hM.tendsto_atTop_zero hμ0 hμ1 hy)).congr fun _ ↦ by ext i; rfl).trans (by simp)

/-- Asymptotic convergence `‖y t‖ → 0` in Euclidean norm ($0 < \mu < 1$). -/
theorem IsMatignonStable.tendsto_norm_euclidean_atTop_zero {μ : ℝ} {M : Matrix ι ι ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : M.IsMatignonStable μ) {a : ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} (hy : M.IsCaputoEuclideanSol μ a y) :
    Tendsto (fun t ↦ ‖y t‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (hM.tendsto_euclidean_atTop_zero hμ0 hμ1 hy)
end MainMatignonTheorems
end MatignonResolventProof

section SharpnessAndWitnesses

/-- **Nonnegative-eigenvalue obstruction to Matignon stability**: if $M v = \omega v$ with $v \ne 0$
and $\omega \ge 0$, then $M$ is not Matignon stable for any order $\mu > 0$. -/
theorem not_isMatignonStable_of_nonneg_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ω : ℝ} {M : Matrix ι ι ℝ} {v : ι → ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω) (hv : v ≠ 0)
    (hmv : M *ᵥ v = ω • v) : ¬ M.IsMatignonStable μ := by
  rw [isMatignonStable_iff_forall_eigenvector]; intro h
  let vc : ι → ℂ := fun i ↦ (v i : ℂ)
  have hvc_ne : vc ≠ 0 := fun h0 ↦ hv (funext fun i ↦ Complex.ofReal_injective (congrFun h0 i))
  have hmvc : (M.map (algebraMap ℝ ℂ)) *ᵥ vc = (ω : ℂ) • vc := by
    ext i; simpa [vc, Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) (congrFun hmv i)
  have harg := h (ω : ℂ) vc hvc_ne hmvc
  rw [Complex.arg_ofReal_of_nonneg hω, abs_zero] at harg; nlinarith [Real.pi_pos]

/-- **Instability witness for nonnegative real eigenvalues** ($0 < \mu < 1$, $\omega \ge 0$). -/
theorem exists_isCaputoLinearSol_not_tendsto_zero_of_nonneg_eigenvector {ι : Type*} [Fintype ι]
    {μ ω a : ℝ} {M : Matrix ι ι ℝ} {v : ι → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hω : 0 ≤ ω)
    (hv : v ≠ 0) (hmv : M *ᵥ v = ω • v) :
    ∃ y : ℝ → ι → ℝ, y a = v ∧ M.IsCaputoLinearSol μ a y ∧ ¬ Tendsto y atTop (𝓝 0) := by
  refine ⟨fun t ↦ Real.causalMittagLeffler μ ω a t • v, by simp [hμ0],
    isCaputoLinearSol_smul_eigenvector hμ0 hμ1 hmv, fun htend ↦ ?_⟩
  have hge : ∀ᶠ t : ℝ in atTop, ‖v‖ ≤ ‖Real.causalMittagLeffler μ ω a t • v‖ := by
    filter_upwards [eventually_ge_atTop a] with t ht
    have hx : 0 ≤ ω * (t - a) ^ μ := mul_nonneg hω (Real.rpow_nonneg (sub_nonneg.mpr ht) μ)
    have h1 : 1 ≤ Real.causalMittagLeffler μ ω a t := by
      rw [Real.causalMittagLeffler_of_ge ht]
      have hlb := Real.one_add_div_Gamma_le_mittagLefflerOne hμ0 hx
      linarith [div_nonneg hx (Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)).le]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg v) h1
  linarith [ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mp htend) hge, norm_pos_iff.mpr hv]

/-- **Norm blow-up for strictly positive real eigenvalues** ($\mu > 0$, $\omega > 0$, $v \ne 0$). -/
theorem tendsto_norm_causalMittagLeffler_smul_atTop_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ ω a : ℝ} {v : E} (hμ : 0 < μ) (hω : 0 < ω) (hv : v ≠ 0) :
    Tendsto (fun t ↦ ‖Real.causalMittagLeffler μ ω a t • v‖) atTop atTop := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hG : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrp : Tendsto (fun t : ℝ ↦ (t - a) ^ μ) atTop atTop :=
    (tendsto_rpow_atTop hμ).comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine tendsto_atTop_mono' atTop ?_ (((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
    ((hrp.const_mul_atTop' hω).atTop_div_const hG)).atTop_mul_const hv_pos)
  filter_upwards [eventually_ge_atTop a] with t ht
  have hx : 0 ≤ ω * (t - a) ^ μ := mul_nonneg hω.le (Real.rpow_nonneg (sub_nonneg.mpr ht) μ)
  have hlb := Real.one_add_div_Gamma_le_mittagLefflerOne hμ hx
  have hnn : 0 ≤ Real.mittagLefflerOne μ (ω * (t - a) ^ μ) := by linarith [div_nonneg hx hG.le]
  rw [norm_smul, Real.causalMittagLeffler_of_ge ht, Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right hlb hv_pos.le

/-- Concrete $2 \times 2$ non-diagonalizable Jordan block with repeated eigenvalue $-1$. -/
def jordanBlockNegOne : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -1]]

private lemma eigenvalue_eq_neg_one_of_jordanBlockNegOne {z : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (hmv : (jordanBlockNegOne.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : z = -1 := by
  have h0 := congrFun hmv 0; have h1 := congrFun hmv 1
  simp only [jordanBlockNegOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, Pi.smul_apply, smul_eq_mul,
    zero_mul, zero_add, one_mul] at h0 h1
  by_cases hv1 : v 1 = 0
  · rw [hv1, add_zero] at h0
    have hv0 : v 0 ≠ 0 := fun h0' ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    exact mul_right_cancel₀ hv0 (by linear_combination -h0)
  · exact mul_right_cancel₀ hv1 (by linear_combination -h1)

/-- `jordanBlockNegOne` satisfies `IsMatignonStable μ` for every fractional order $\mu < 2$. -/
theorem isMatignonStable_jordanBlockNegOne {μ : ℝ} (hμ : μ < 2) :
    jordanBlockNegOne.IsMatignonStable μ := by
  rw [isMatignonStable_iff_forall_eigenvector]; intro z v hv hmv
  rw [eigenvalue_eq_neg_one_of_jordanBlockNegOne hv hmv,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_neg (by norm_num),
    abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- `jordanBlockNegOne` is genuinely non-diagonalizable over $\mathbb{C}$. -/
theorem not_exists_diagonalization_jordanBlockNegOne :
    ¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      P.det ≠ 0 ∧ (jordanBlockNegOne.map (algebraMap ℝ ℂ)) * P = P * Matrix.diagonal d := by
  rintro ⟨P, d, hdet, hdiag⟩
  have hd : d = fun _ ↦ -1 := funext fun j ↦ by
    have hcol_ne : (fun i ↦ P i j) ≠ 0 := fun h0 ↦ hdet <|
      Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ congrFun h0 i
    refine eigenvalue_eq_neg_one_of_jordanBlockNegOne hcol_ne (funext fun i ↦ ?_)
    have hi := congrFun (congrFun hdiag i) j
    rw [Matrix.mul_diagonal, mul_comm (P i j)] at hi
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  have hneg : P * Matrix.diagonal d = -P := by ext i j; simp [hd, Matrix.mul_diagonal]
  have hsum : ((jordanBlockNegOne.map (algebraMap ℝ ℂ)) + 1) * P = 0 := by
    rw [add_mul, one_mul, hdiag, hneg, neg_add_cancel]
  have hzero : (jordanBlockNegOne.map (algebraMap ℝ ℂ)) + 1 = 0 := by
    ext i j
    have hcol := Matrix.eq_zero_of_mulVec_eq_zero (M := Pᵀ) (by rwa [Matrix.det_transpose])
      (v := fun k ↦ ((jordanBlockNegOne.map (algebraMap ℝ ℂ)) + 1) i k) (by
        ext k; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using
          congrFun (congrFun hsum i) k)
    exact congrFun hcol j
  have h01 := congrFun (congrFun hzero 0) 1
  simp [jordanBlockNegOne] at h01

end SharpnessAndWitnesses

end Matrix
