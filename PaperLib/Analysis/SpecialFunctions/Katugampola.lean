module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Katugampola Fractional Integral on Banach Spaces

Develops the left-sided Katugampola fractional integral
$({}_a^\rho \mathfrak{D}^\nu f)(t) = \frac{(\rho + 1)^{1 - \nu}}{\Gamma(\nu)}
\int_{(a, t)} (t^{\rho + 1} - x^{\rho + 1})^{\nu - 1} x^\rho f(x)\,\mathrm{d}x$
for functions $f : \mathbb{R} \to E$ taking values in a real Banach space $E$, together with
integrability guards, algebraic and order properties, specialization to the Riemann--Liouville
fractional integral at $\rho = 0$, exact kernel evaluation, $L^\infty$ norm bounds, continuity
on compact intervals $[a, b]$, and Lipschitz regularity for $\nu > 1$ and $\rho \ge 0$.

## Main declarations

- `MeasureTheory.katugampolaIntegral`, `MeasureTheory.KatugampolaIntegrable`: left-sided
  Katugampola fractional integral and integrability predicate.
- `MeasureTheory.katugampolaIntegral_zero_param`: specialization at $\rho = 0$ to
  `MeasureTheory.riemannLiouvilleIntegral`.
- `MeasureTheory.integrableOn_katugampolaKernel`,
  `MeasureTheory.katugampolaIntegral_kernel_eq`: integrability and exact evaluation of the
  Katugampola kernel on $(a, t)$.
- `MeasureTheory.norm_katugampolaIntegral_le`, `MeasureTheory.norm_katugampolaIntegral_sub_le`,
  `MeasureTheory.lipschitzOnWith_katugampolaIntegral`,
  `MeasureTheory.continuousOn_katugampolaIntegral`: $L^\infty$ bound, difference bound,
  Lipschitz continuity on $[a, b]$ for $\nu > 1, \rho \ge 0$, and continuity on $[a, b]$ for
  $\nu > 0, \rho > -1$.

## References

* Parneet Kaur, Rattan Lal, Ankit Kumar, *On the Set-Valued Katugampola Fractional Integral:
  Properties and Regular Selections*, arXiv:2609.00702 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped NNReal Topology

namespace MeasureTheory

section BanachDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Katugampola fractional integral
$({}_a^\rho \mathfrak{D}^\nu f)(t) = \frac{(\rho + 1)^{1 - \nu}}{\Gamma(\nu)}
\int_{(a, t)} (t^{\rho + 1} - x^{\rho + 1})^{\nu - 1} x^\rho f(x)\,\mathrm{d}x$
of order $\nu \in \mathbb{R}$ and parameter $\rho \in \mathbb{R}$ anchored at $a \in \mathbb{R}$. -/
noncomputable def katugampolaIntegral (ρ ν a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ((ρ + 1) ^ (1 - ν) / Real.Gamma ν) •
    ∫ x in Ioo a t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x

/-- Definitional unfolding of `MeasureTheory.katugampolaIntegral`. -/
lemma katugampolaIntegral_def (ρ ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    katugampolaIntegral ρ ν a f t =
      ((ρ + 1) ^ (1 - ν) / Real.Gamma ν) •
        ∫ x in Ioo a t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x :=
  rfl

/-- Integrability predicate for the left-sided Katugampola fractional integral of order $\nu$ and
parameter $\rho$ anchored at $a$ evaluated at $t$. -/
def KatugampolaIntegrable (ρ ν a : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) (Ioo a t)

/-- Unfolding equivalence for `MeasureTheory.KatugampolaIntegrable`. -/
@[simp, grind =]
lemma katugampolaIntegrable_iff {ρ ν a : ℝ} {f : ℝ → E} {t : ℝ} :
    KatugampolaIntegrable ρ ν a f t ↔
      IntegrableOn (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) (Ioo a t) :=
  Iff.rfl

/-- Whenever $t \le a$, every function is vacuously Katugampola integrable at
$(\rho, \nu, a, t)$. -/
theorem katugampolaIntegrable_of_le {ρ ν a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    KatugampolaIntegrable ρ ν a f t := by
  rw [katugampolaIntegrable_iff, Ioo_eq_empty_of_le h]
  exact integrableOn_empty

/-- The zero function is Katugampola integrable for all parameters. -/
theorem katugampolaIntegrable_zero (ρ ν a t : ℝ) :
    KatugampolaIntegrable ρ ν a (0 : ℝ → E) t := by
  rw [katugampolaIntegrable_iff]
  simp

/-- Negation preserves Katugampola integrability. -/
theorem KatugampolaIntegrable.neg {ρ ν a t : ℝ} {f : ℝ → E}
    (hf : KatugampolaIntegrable ρ ν a f t) :
    KatugampolaIntegrable ρ ν a (-f) t := by
  rw [katugampolaIntegrable_iff] at hf ⊢
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (-f) x) =
      fun x ↦ -(((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) := by
    ext x; simp
  rw [h]
  exact hf.neg

/-- Scalar multiplication preserves Katugampola integrability. -/
theorem KatugampolaIntegrable.smul {ρ ν a t : ℝ} (c : ℝ) {f : ℝ → E}
    (hf : KatugampolaIntegrable ρ ν a f t) :
    KatugampolaIntegrable ρ ν a (c • f) t := by
  rw [katugampolaIntegrable_iff] at hf ⊢
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (c • f) x) =
      fun x ↦ c • (((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) := by
    ext x; dsimp only [Pi.smul_apply]; exact smul_comm _ c (f x)
  rw [h]
  exact hf.smul c

/-- Addition preserves Katugampola integrability. -/
theorem KatugampolaIntegrable.add {ρ ν a t : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ ν a f t) (hg : KatugampolaIntegrable ρ ν a g t) :
    KatugampolaIntegrable ρ ν a (f + g) t := by
  rw [katugampolaIntegrable_iff] at hf hg ⊢
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (f + g) x) =
      fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x +
        ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • g x := by
    ext x; simp [smul_add]
  rw [h]
  exact hf.add hg

/-- Subtraction preserves Katugampola integrability. -/
theorem KatugampolaIntegrable.sub {ρ ν a t : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ ν a f t) (hg : KatugampolaIntegrable ρ ν a g t) :
    KatugampolaIntegrable ρ ν a (f - g) t := by
  rw [katugampolaIntegrable_iff] at hf hg ⊢
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (f - g) x) =
      fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x -
        ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • g x := by
    ext x; simp [smul_sub]
  rw [h]
  exact hf.sub hg

/-- Whenever $t \le a$, the left-sided Katugampola fractional integral vanishes. -/
theorem katugampolaIntegral_of_le {ρ ν a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    katugampolaIntegral ρ ν a f t = 0 := by
  rw [katugampolaIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty, smul_zero]

/-- At the lower endpoint $t = a$, the left-sided Katugampola fractional integral vanishes. -/
theorem katugampolaIntegral_same (ρ ν a : ℝ) (f : ℝ → E) :
    katugampolaIntegral ρ ν a f a = 0 :=
  katugampolaIntegral_of_le le_rfl f

/-- The Katugampola fractional integral of the zero function is zero. -/
theorem katugampolaIntegral_zero (ρ ν a t : ℝ) :
    katugampolaIntegral ρ ν a (0 : ℝ → E) t = 0 := by
  rw [katugampolaIntegral_def]
  simp

/-- Negation commutes with the Katugampola fractional integral. -/
theorem katugampolaIntegral_neg (ρ ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    katugampolaIntegral ρ ν a (-f) t = -katugampolaIntegral ρ ν a f t := by
  rw [katugampolaIntegral_def, katugampolaIntegral_def]
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (-f) x) =
      fun x ↦ -(((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) := by
    ext x; simp
  rw [h, integral_neg, smul_neg]

/-- Scalar multiplication commutes with the Katugampola fractional integral. -/
theorem katugampolaIntegral_const_smul (ρ ν a c : ℝ) (f : ℝ → E) (t : ℝ) :
    katugampolaIntegral ρ ν a (c • f) t = c • katugampolaIntegral ρ ν a f t := by
  rw [katugampolaIntegral_def, katugampolaIntegral_def]
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (c • f) x) =
      fun x ↦ c • (((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) := by
    ext x; dsimp only [Pi.smul_apply]; exact smul_comm _ c (f x)
  rw [h, integral_smul, smul_comm]

/-- Additivity of the Katugampola fractional integral. -/
theorem katugampolaIntegral_add {ρ ν a t : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ ν a f t) (hg : KatugampolaIntegrable ρ ν a g t) :
    katugampolaIntegral ρ ν a (f + g) t =
      katugampolaIntegral ρ ν a f t + katugampolaIntegral ρ ν a g t := by
  rw [katugampolaIntegral_def, katugampolaIntegral_def, katugampolaIntegral_def]
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (f + g) x) =
      fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x +
        ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • g x := by
    ext x; simp [smul_add]
  rw [h, integral_add hf hg, smul_add]

/-- Subtractivity of the Katugampola fractional integral. -/
theorem katugampolaIntegral_sub {ρ ν a t : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ ν a f t) (hg : KatugampolaIntegrable ρ ν a g t) :
    katugampolaIntegral ρ ν a (f - g) t =
      katugampolaIntegral ρ ν a f t - katugampolaIntegral ρ ν a g t := by
  rw [katugampolaIntegral_def, katugampolaIntegral_def, katugampolaIntegral_def]
  have h : (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • (f - g) x) =
      fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x -
        ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • g x := by
    ext x; simp [smul_sub]
  rw [h, integral_sub hf hg, smul_sub]

/-- Congruence of the Katugampola fractional integral on $(a, t)$. -/
theorem katugampolaIntegral_congr {ρ ν a t : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a t)) :
    katugampolaIntegral ρ ν a f t = katugampolaIntegral ρ ν a g t := by
  rw [katugampolaIntegral_def, katugampolaIntegral_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [h hx]

/-- At $\rho = 0$ and $0 \le a \le t$, the Katugampola fractional integral coincides with the
left-sided Riemann--Liouville fractional integral. -/
theorem katugampolaIntegral_zero_param {ν a t : ℝ} (_ha : 0 ≤ a) (f : ℝ → E) :
    katugampolaIntegral 0 ν a f t = riemannLiouvilleIntegral ν a f t := by
  rcases le_total t a with hta | _
  · rw [katugampolaIntegral_of_le hta, riemannLiouvilleIntegral_of_le hta]
  · rw [katugampolaIntegral_def, riemannLiouvilleIntegral_def]
    simp only [zero_add, Real.one_rpow, one_div, Real.rpow_one, Real.rpow_zero, mul_one]
    have hsmul : (Real.Gamma ν)⁻¹ • ∫ x in Ioo a t, (t - x) ^ (ν - 1) • f x =
        ∫ x in Ioo a t, (Real.Gamma ν)⁻¹ • ((t - x) ^ (ν - 1) • f x) :=
      (integral_smul (Real.Gamma ν)⁻¹ _).symm
    rw [hsmul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [smul_smul, mul_comm, div_eq_mul_inv]

end BanachDefs

section RealOrder

/-- Nonnegativity of the real-valued Katugampola fractional integral for $\rho > -1$, $\nu > 0$,
and $0 \le a$. -/
theorem katugampolaIntegral_nonneg {ρ ν a t : ℝ} (hρ : -1 < ρ) (hν : 0 < ν) (ha : 0 ≤ a)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Ioo a t, 0 ≤ f x) :
    0 ≤ katugampolaIntegral ρ ν a f t := by
  rcases le_total t a with hta | _
  · rw [katugampolaIntegral_of_le hta]
  · rw [katugampolaIntegral_def, smul_eq_mul]
    have hρ1 : 0 < ρ + 1 := by linarith
    refine mul_nonneg (div_nonneg (Real.rpow_nonneg hρ1.le _) (Real.Gamma_pos_of_pos hν).le) ?_
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 ≤ x := le_trans ha hx.1.le
    have hsub : 0 ≤ t ^ (ρ + 1) - x ^ (ρ + 1) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hx0 hx.2.le hρ1.le)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hsub _) (Real.rpow_nonneg hx0 _)) (hf x hx)

/-- Monotonicity of the real-valued Katugampola fractional integral for $\rho > -1$, $\nu > 0$,
and $0 \le a$. -/
theorem katugampolaIntegral_mono_on {ρ ν a t : ℝ} (hρ : -1 < ρ) (hν : 0 < ν) (ha : 0 ≤ a)
    {f g : ℝ → ℝ} (hf : KatugampolaIntegrable ρ ν a f t) (hg : KatugampolaIntegrable ρ ν a g t)
    (hfg : ∀ x ∈ Ioo a t, f x ≤ g x) :
    katugampolaIntegral ρ ν a f t ≤ katugampolaIntegral ρ ν a g t := by
  have hdiff : 0 ≤ katugampolaIntegral ρ ν a (g - f) t :=
    katugampolaIntegral_nonneg hρ hν ha fun x hx ↦ sub_nonneg.mpr (hfg x hx)
  rw [katugampolaIntegral_sub hg hf] at hdiff
  linarith

end RealOrder

section KernelAndBounds

private lemma katugampolaKernel_nonneg {ρ ν a t x : ℝ} (hρ : -1 < ρ) (ha : 0 ≤ a)
    (hx : x ∈ Ioo a t) :
    0 ≤ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hx0 : 0 ≤ x := le_trans ha hx.1.le
  have hsub : 0 ≤ t ^ (ρ + 1) - x ^ (ρ + 1) :=
    sub_nonneg.mpr (Real.rpow_le_rpow hx0 hx.2.le hρ1.le)
  exact mul_nonneg (Real.rpow_nonneg hsub _) (Real.rpow_nonneg hx0 _)

private lemma hasDerivAt_katugampolaAntideriv {ρ ν t x : ℝ} (hρ : -1 < ρ) (hν : 0 < ν)
    (hx0 : 0 < x) (hxt : x < t) :
    HasDerivAt (fun y : ℝ ↦ -((t ^ (ρ + 1) - y ^ (ρ + 1)) ^ ν) / ((ρ + 1) * ν))
      ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) x := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hsub_pos : 0 < t ^ (ρ + 1) - x ^ (ρ + 1) :=
    sub_pos.mpr (Real.rpow_lt_rpow hx0.le hxt hρ1)
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (ρ + 1)) ((ρ + 1) * x ^ (ρ + 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have h2 : HasDerivAt (fun y : ℝ ↦ t ^ (ρ + 1) - y ^ (ρ + 1)) (-((ρ + 1) * x ^ ρ)) x := by
    simpa [add_sub_cancel_right] using h1.const_sub (t ^ (ρ + 1))
  have h3 : HasDerivAt (fun y : ℝ ↦ (t ^ (ρ + 1) - y ^ (ρ + 1)) ^ ν)
      (ν * (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * (-((ρ + 1) * x ^ ρ))) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hsub_pos.ne')).comp x h2
  have h4 : HasDerivAt (fun y : ℝ ↦ -((t ^ (ρ + 1) - y ^ (ρ + 1)) ^ ν) / ((ρ + 1) * ν))
      (-(ν * (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * (-((ρ + 1) * x ^ ρ))) / ((ρ + 1) * ν)) x :=
    h3.neg.div_const ((ρ + 1) * ν)
  have hne : (ρ + 1) * ν ≠ 0 := mul_ne_zero hρ1.ne' hν.ne'
  convert h4 using 1
  field_simp [hne]

private lemma katugampolaKernel_integrableOn_and_eq {ρ ν a t : ℝ} (hρ : -1 < ρ) (hν : 0 < ν)
    (ha : 0 ≤ a) (hat : a ≤ t) :
    IntegrableOn (fun x ↦ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) (Ioo a t) ∧
      ∫ x in Ioo a t, (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ =
        (t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν / ((ρ + 1) * ν) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp [Real.zero_rpow hν.ne']
  have hρ1 : 0 < ρ + 1 := by linarith
  have ht0 : 0 < t := lt_of_le_of_lt ha hlt
  let F : ℝ → ℝ := fun y ↦ -((t ^ (ρ + 1) - y ^ (ρ + 1)) ^ ν) / ((ρ + 1) * ν)
  let f' : ℝ → ℝ := fun x ↦ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ
  have hderiv : ∀ x ∈ Ioo a t, HasDerivAt F (f' x) x := fun x hx ↦
    hasDerivAt_katugampolaAntideriv hρ hν (lt_of_le_of_lt ha hx.1) hx.2
  have hnonneg : ∀ x ∈ Ioo a t, 0 ≤ f' x := fun x hx ↦ katugampolaKernel_nonneg hρ ha hx
  have hcont_F : ContinuousOn F (Icc a t) := by
    refine ContinuousOn.div_const (ContinuousOn.neg ?_) _
    refine ContinuousOn.rpow_const (ContinuousOn.sub continuousOn_const ?_) fun _ _ ↦
      Or.inr hν.le
    exact ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hρ1.le
  have hint_ioc : IntegrableOn f' (Ioc a t) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont_F hderiv hnonneg
  have hint_ioo : IntegrableOn f' (Ioo a t) := hint_ioc.mono_set Ioo_subset_Ioc_self
  have hint_iv : IntervalIntegrable f' volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr hint_ioc
  have hsub_a_pos : 0 < t ^ (ρ + 1) - a ^ (ρ + 1) :=
    sub_pos.mpr (Real.rpow_lt_rpow ha hlt hρ1)
  have htend_a : Tendsto F (𝓝[>] a) (𝓝 (F a)) := by
    have hc1 : ContinuousAt (fun y : ℝ ↦ y ^ (ρ + 1)) a :=
      Real.continuousAt_rpow_const a (ρ + 1) (Or.inr hρ1.le)
    have hc2 : ContinuousAt (fun z : ℝ ↦ z ^ ν) (t ^ (ρ + 1) - a ^ (ρ + 1)) :=
      Real.continuousAt_rpow_const _ ν (Or.inl hsub_a_pos.ne')
    have hc : ContinuousAt F a :=
      ((ContinuousAt.comp (g := fun z : ℝ ↦ z ^ ν) (f := fun y : ℝ ↦ t ^ (ρ + 1) - y ^ (ρ + 1))
        hc2 ((continuousAt_const (x := a) (y := t ^ (ρ + 1))).sub hc1)).neg).div_const
        ((ρ + 1) * ν)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hFa : F a = -((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) / ((ρ + 1) * ν) := rfl
  have htend_t : Tendsto F (𝓝[<] t) (𝓝 0) := by
    have hc1 : ContinuousAt (fun y : ℝ ↦ y ^ (ρ + 1)) t :=
      Real.continuousAt_rpow_const t (ρ + 1) (Or.inl ht0.ne')
    have hc2 : ContinuousAt (fun z : ℝ ↦ z ^ ν) 0 :=
      Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)
    have hFt : F t = 0 := by simp [F, Real.zero_rpow hν.ne']
    have hc : ContinuousAt F t := by
      have hsub_t : t ^ (ρ + 1) - t ^ (ρ + 1) = 0 := sub_self _
      have hc2' : ContinuousAt (fun z : ℝ ↦ z ^ ν) (t ^ (ρ + 1) - t ^ (ρ + 1)) := by
        rwa [hsub_t]
      exact ((ContinuousAt.comp (g := fun z : ℝ ↦ z ^ ν)
        (f := fun y : ℝ ↦ t ^ (ρ + 1) - y ^ (ρ + 1))
        hc2' ((continuousAt_const (x := t) (y := t ^ (ρ + 1))).sub hc1)).neg).div_const
        ((ρ + 1) * ν)
    rw [← hFt]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq_ioc : ∫ x in a..t, f' x = 0 - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv hint_iv htend_a htend_t
  rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo (μ := volume)] at heq_ioc
  refine ⟨hint_ioo, ?_⟩
  rw [heq_ioc, hFa, zero_sub, neg_div, neg_neg]

/-- Integrability of the Katugampola kernel
$x \mapsto (t^{\rho + 1} - x^{\rho + 1})^{\nu - 1} x^\rho$
on $(a, t)$ for $\rho > -1$, $\nu > 0$, and $0 \le a \le t$. -/
theorem integrableOn_katugampolaKernel {ρ ν a t : ℝ} (hρ : -1 < ρ) (hν : 0 < ν)
    (ha : 0 ≤ a) (hat : a ≤ t) :
    IntegrableOn (fun x ↦ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) (Ioo a t) :=
  (katugampolaKernel_integrableOn_and_eq hρ hν ha hat).1

/-- Exact evaluation of the Katugampola kernel integral on $(a, t)$ for $\rho > -1$, $\nu > 0$,
and $0 \le a \le t$. -/
theorem katugampolaIntegral_kernel_eq {ρ ν a t : ℝ} (hρ : -1 < ρ) (hν : 0 < ν)
    (ha : 0 ≤ a) (hat : a ≤ t) :
    ∫ x in Ioo a t, (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ =
      (t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν / ((ρ + 1) * ν) :=
  (katugampolaKernel_integrableOn_and_eq hρ hν ha hat).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any strongly measurable function bounded almost everywhere on $(a, t)$ is Katugampola
integrable when $\rho > -1$, $\nu > 0$, and $0 \le a \le t$. -/
theorem AEStronglyMeasurable.katugampolaIntegrable_of_bound {ρ ν a t M : ℝ}
    (hρ : -1 < ρ) (hν : 0 < ν) (ha : 0 ≤ a) (hat : a ≤ t) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a t)))
    (hM : ∀ᵐ x ∂volume.restrict (Ioo a t), ‖f x‖ ≤ M) :
    KatugampolaIntegrable ρ ν a f t := by
  have hk := integrableOn_katugampolaKernel hρ hν ha hat
  refine (hk.mul_const M).mono' (hk.aestronglyMeasurable.smul hf) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hM] with x hx hfx
  rw [norm_smul, Real.norm_of_nonneg (katugampolaKernel_nonneg hρ ha hx)]
  exact mul_le_mul_of_nonneg_left hfx (katugampolaKernel_nonneg hρ ha hx)

/-- $L^\infty$ norm bound for the Katugampola fractional integral: if $\lVert f(x) \rVert \le M$
almost everywhere on $(a, t)$ with $0 \le a \le t$, $\rho > -1$, $\nu > 0$, and $0 \le M$, then
$\lVert ({}_a^\rho \mathfrak{D}^\nu f)(t) \rVert \le
\frac{M (\rho + 1)^{-\nu}}{\Gamma(\nu + 1)} (t^{\rho + 1} - a^{\rho + 1})^\nu$. -/
theorem norm_katugampolaIntegral_le {ρ ν a t M : ℝ} (hρ : -1 < ρ) (hν : 0 < ν)
    (ha : 0 ≤ a) (hat : a ≤ t) (_hM0 : 0 ≤ M) {f : ℝ → E}
    (hM : ∀ᵐ x ∂volume.restrict (Ioo a t), ‖f x‖ ≤ M) :
    ‖katugampolaIntegral ρ ν a f t‖ ≤
      M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1) * (t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hΓ : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  rw [katugampolaIntegral_def, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hρ1.le _) hΓ.le)]
  have hint_norm : ‖∫ x in Ioo a t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x‖ ≤
      ∫ x in Ioo a t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) * M := by
    refine norm_integral_le_of_norm_le
      ((integrableOn_katugampolaKernel hρ hν ha hat).mul_const M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hM] with x hx hfx
    rw [norm_smul, Real.norm_of_nonneg (katugampolaKernel_nonneg hρ ha hx)]
    exact mul_le_mul_of_nonneg_left hfx (katugampolaKernel_nonneg hρ ha hx)
  rw [integral_mul_const, katugampolaIntegral_kernel_eq hρ hν ha hat] at hint_norm
  calc
    (ρ + 1) ^ (1 - ν) / Real.Gamma ν *
        ‖∫ x in Ioo a t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x‖
      ≤ (ρ + 1) ^ (1 - ν) / Real.Gamma ν *
          ((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν / ((ρ + 1) * ν) * M) :=
        mul_le_mul_of_nonneg_left hint_norm
          (div_nonneg (Real.rpow_nonneg hρ1.le _) hΓ.le)
    _ = M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1) * (t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν := by
        have hrpow : (ρ + 1) ^ (1 - ν) = (ρ + 1) * (ρ + 1) ^ (-ν) := by
          rw [sub_eq_add_neg, Real.rpow_add hρ1, Real.rpow_one]
        rw [Real.Gamma_add_one hν.ne', hrpow]
        have hne1 : ρ + 1 ≠ 0 := hρ1.ne'
        have hne2 : ν ≠ 0 := hν.ne'
        have hne3 : Real.Gamma ν ≠ 0 := hΓ.ne'
        field_simp [hne1, hne2, hne3]

/-- Difference bound for the Katugampola fractional integral when $\nu > 1$ and $\rho > -1$:
for $0 \le a \le s \le t$ and $\lVert f(x) \rVert \le M$ almost everywhere on $(a, t)$,
$\lVert ({}_a^\rho \mathfrak{D}^\nu f)(t) - ({}_a^\rho \mathfrak{D}^\nu f)(s) \rVert \le
\frac{M (\rho + 1)^{-\nu}}{\Gamma(\nu + 1)}
\bigl((t^{\rho + 1} - a^{\rho + 1})^\nu - (s^{\rho + 1} - a^{\rho + 1})^\nu\bigr)$. -/
theorem norm_katugampolaIntegral_sub_le {ρ ν a s t M : ℝ} (hρ : -1 < ρ) (hν : 1 < ν)
    (ha : 0 ≤ a) (has : a ≤ s) (hst : s ≤ t) (_hM0 : 0 ≤ M) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a t)))
    (hM : ∀ᵐ x ∂volume.restrict (Ioo a t), ‖f x‖ ≤ M) :
    ‖katugampolaIntegral ρ ν a f t - katugampolaIntegral ρ ν a f s‖ ≤
      M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1) *
        ((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν - (s ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  have hν0 : 0 < ν := lt_trans zero_lt_one hν
  have hρ1 : 0 < ρ + 1 := by linarith
  have hΓ : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν0
  have hat : a ≤ t := le_trans has hst
  have hsub_ioo : Ioo a s ⊆ Ioo a t := Ioo_subset_Ioo_right hst
  have hf_as : AEStronglyMeasurable f (volume.restrict (Ioo a s)) :=
    hf.mono_measure (Measure.restrict_mono hsub_ioo le_rfl)
  have hM_as : ∀ᵐ x ∂volume.restrict (Ioo a s), ‖f x‖ ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hsub_ioo hM
  have hint_t : IntegrableOn
      (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) (Ioo a t) :=
    hf.katugampolaIntegrable_of_bound hρ hν0 ha hat hM
  have hint_s : IntegrableOn
      (fun x ↦ ((s ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) (Ioo a s) :=
    hf_as.katugampolaIntegrable_of_bound hρ hν0 ha has hM_as
  have hint_ts : IntegrableOn
      (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) (Ioo a s) :=
    hint_t.mono_set hsub_ioo
  have hint_st : IntegrableOn
      (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) (Ioo s t) :=
    hint_t.mono_set (Ioo_subset_Ioo_left has)
  have hsplit : ∫ x in Ioo a t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x =
      (∫ x in Ioo a s, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x) +
        ∫ x in Ioo s t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x := by
    let φg : ℝ → E := fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x
    have hiv_as : IntervalIntegrable φg volume a s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le has).mpr hint_ts
    have hiv_st : IntervalIntegrable φg volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr hint_st
    have hadj := intervalIntegral.integral_add_adjacent_intervals hiv_as hiv_st
    rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le has,
      intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo (μ := volume),
      integral_Ioc_eq_integral_Ioo (μ := volume),
      integral_Ioc_eq_integral_Ioo (μ := volume)] at hadj
    exact hadj.symm
  rw [katugampolaIntegral_def, katugampolaIntegral_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hρ1.le _) hΓ.le), hsplit,
    add_sub_right_comm, ← integral_sub hint_ts hint_s]
  have hnorm1 : ‖∫ x in Ioo a s, (((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x -
      ((s ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x)‖ ≤
      ∫ x in Ioo a s, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ -
        (s ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) * M := by
    have hk_sub : IntegrableOn (fun x ↦ ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ -
        (s ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) * M) (Ioo a s) :=
      (((integrableOn_katugampolaKernel hρ hν0 ha hat).mono_set hsub_ioo).sub
        (integrableOn_katugampolaKernel hρ hν0 ha has)).mul_const M
    refine norm_integral_le_of_norm_le hk_sub ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hM_as] with x hx hfx
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hx0 : 0 ≤ x := le_trans ha hx.1.le
    have hdiff_k : 0 ≤ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ -
        (s ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ := by
      rw [← sub_mul]
      refine mul_nonneg (sub_nonneg.mpr ?_) (Real.rpow_nonneg hx0 _)
      refine Real.rpow_le_rpow (sub_nonneg.mpr (Real.rpow_le_rpow hx0 hx.2.le hρ1.le)) ?_
        (by linarith)
      linarith [Real.rpow_le_rpow (le_trans ha has) hst hρ1.le]
    rw [abs_of_nonneg hdiff_k]
    exact mul_le_mul_of_nonneg_left hfx hdiff_k
  have hnorm2 : ‖∫ x in Ioo s t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x‖ ≤
      ∫ x in Ioo s t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) * M := by
    have hk_st := ((integrableOn_katugampolaKernel hρ hν0 ha hat).mono_set
      (Ioo_subset_Ioo_left has)).mul_const M
    refine norm_integral_le_of_norm_le hk_st ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left has) hM] with x hx hfx
    have hx_at : x ∈ Ioo a t := ⟨lt_of_le_of_lt has hx.1, hx.2⟩
    rw [norm_smul, Real.norm_of_nonneg (katugampolaKernel_nonneg hρ ha hx_at)]
    exact mul_le_mul_of_nonneg_left hfx (katugampolaKernel_nonneg hρ ha hx_at)
  have hsplit_k : ∫ x in Ioo a s, (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ =
      (t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν / ((ρ + 1) * ν) -
        (t ^ (ρ + 1) - s ^ (ρ + 1)) ^ ν / ((ρ + 1) * ν) := by
    have hk_all := katugampolaIntegral_kernel_eq hρ hν0 ha hat
    have hk_t := integrableOn_katugampolaKernel hρ hν0 ha hat
    have hs_eq : ∫ x in Ioo s t, (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ =
        (t ^ (ρ + 1) - s ^ (ρ + 1)) ^ ν / ((ρ + 1) * ν) :=
      katugampolaIntegral_kernel_eq hρ hν0 (le_trans ha has) hst
    let φk : ℝ → ℝ := fun x ↦ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ
    have hiv_as : IntervalIntegrable φk volume a s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le has).mpr (hk_t.mono_set hsub_ioo)
    have hiv_st : IntervalIntegrable φk volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
        (hk_t.mono_set (Ioo_subset_Ioo_left has))
    have hunion : ∫ x in Ioo a t, φk x = (∫ x in Ioo a s, φk x) + ∫ x in Ioo s t, φk x := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals hiv_as hiv_st
      rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le has,
        intervalIntegral.integral_of_le hst,
        integral_Ioc_eq_integral_Ioo (μ := volume),
        integral_Ioc_eq_integral_Ioo (μ := volume),
        integral_Ioc_eq_integral_Ioo (μ := volume)] at hadj
      exact hadj.symm
    linarith
  have h1_eval : ∫ x in Ioo a s, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ -
      (s ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) * M =
      ((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν - (t ^ (ρ + 1) - s ^ (ρ + 1)) ^ ν -
        (s ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) / ((ρ + 1) * ν) * M := by
    rw [integral_mul_const, integral_sub
      ((integrableOn_katugampolaKernel hρ hν0 ha hat).mono_set hsub_ioo)
      (integrableOn_katugampolaKernel hρ hν0 ha has),
      hsplit_k, katugampolaIntegral_kernel_eq hρ hν0 ha has]
    ring
  have h2_eval : ∫ x in Ioo s t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) * M =
      (t ^ (ρ + 1) - s ^ (ρ + 1)) ^ ν / ((ρ + 1) * ν) * M := by
    rw [integral_mul_const, katugampolaIntegral_kernel_eq hρ hν0 (le_trans ha has) hst]
  have htri : ‖(∫ x in Ioo a s, (((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x -
      ((s ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x)) +
      ∫ x in Ioo s t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x‖ ≤
      ((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν - (s ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) /
        ((ρ + 1) * ν) * M := by
    calc
      ‖_ + _‖ ≤ ‖∫ x in Ioo a s, _‖ + ‖∫ x in Ioo s t, _‖ := norm_add_le _ _
      _ ≤ _ + _ := add_le_add hnorm1 hnorm2
      _ = ((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν - (s ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) /
            ((ρ + 1) * ν) * M := by rw [h1_eval, h2_eval]; ring
  calc
    (ρ + 1) ^ (1 - ν) / Real.Gamma ν * ‖_ + _‖
      ≤ (ρ + 1) ^ (1 - ν) / Real.Gamma ν *
          (((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν - (s ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) /
            ((ρ + 1) * ν) * M) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg (Real.rpow_nonneg hρ1.le _) hΓ.le)
    _ = M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1) *
          ((t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν - (s ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) := by
        have hrpow : (ρ + 1) ^ (1 - ν) = (ρ + 1) * (ρ + 1) ^ (-ν) := by
          rw [sub_eq_add_neg, Real.rpow_add hρ1, Real.rpow_one]
        rw [Real.Gamma_add_one hν0.ne', hrpow]
        have hne1 : ρ + 1 ≠ 0 := hρ1.ne'
        have hne2 : ν ≠ 0 := hν0.ne'
        have hne3 : Real.Gamma ν ≠ 0 := hΓ.ne'
        field_simp [hne1, hne2, hne3]

/-- Lipschitz continuity on $[a, b]$ of the Katugampola fractional integral when $\nu > 1$ and
$\rho \ge 0$ for a bounded measurable function $f$ ($\lVert f(x) \rVert \le M$ a.e. on $(a, b)$). -/
theorem lipschitzOnWith_katugampolaIntegral {ρ ν a b M : ℝ} (hρ : 0 ≤ ρ) (hν : 1 < ν)
    (ha : 0 ≤ a) (hab : a ≤ b) (hM0 : 0 ≤ M) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hM : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖f x‖ ≤ M) :
    LipschitzOnWith
      ⟨M * (ρ + 1) ^ (1 - ν) / Real.Gamma ν * b ^ ρ * (b ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1),
        by
          have hρ1 : 0 < ρ + 1 := by linarith
          have hb0 : 0 ≤ b := le_trans ha hab
          exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hM0 (Real.rpow_nonneg hρ1.le _))
            (Real.Gamma_pos_of_pos (lt_trans zero_lt_one hν)).le) (Real.rpow_nonneg hb0 _))
            (Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hρ1.le)) _)⟩
      (katugampolaIntegral ρ ν a f) (Icc a b) := by
  have hρ_gt : -1 < ρ := by linarith
  have hρ1 : 0 < ρ + 1 := by linarith
  have hν0 : 0 < ν := lt_trans zero_lt_one hν
  have hb0 : 0 ≤ b := le_trans ha hab
  let C : ℝ :=
    M * (ρ + 1) ^ (1 - ν) / Real.Gamma ν * b ^ ρ * (b ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1)
  have hC0 : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hM0 (Real.rpow_nonneg hρ1.le _))
      (Real.Gamma_pos_of_pos hν0).le) (Real.rpow_nonneg hb0 _))
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hρ1.le)) _)
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t ht s hs (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  rw [dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  change ‖katugampolaIntegral ρ ν a f s - katugampolaIntegral ρ ν a f t‖ ≤ C * (t - s)
  rw [norm_sub_rev]
  have hf_at : AEStronglyMeasurable f (volume.restrict (Ioo a t)) :=
    hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
  have hM_at : ∀ᵐ x ∂volume.restrict (Ioo a t), ‖f x‖ ≤ M :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hM
  have hdiff := norm_katugampolaIntegral_sub_le hρ_gt hν ha hs.1 hst hM0 hf_at hM_at
  let φ : ℝ → ℝ := fun r ↦ (r ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν
  have hφ_deriv : ∀ r ∈ Ioo s t,
      HasDerivAt φ (ν * (ρ + 1) * r ^ ρ * (r ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt (le_trans ha hs.1) hr.1
    have hsub_pos : 0 < r ^ (ρ + 1) - a ^ (ρ + 1) :=
      sub_pos.mpr (Real.rpow_lt_rpow ha (lt_of_le_of_lt hs.1 hr.1) hρ1)
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (ρ + 1) - a ^ (ρ + 1)) ((ρ + 1) * r ^ ρ) r := by
      convert (Real.hasDerivAt_rpow_const (p := ρ + 1) (Or.inl hr_pos.ne')).sub_const
        (a ^ (ρ + 1)) using 2
      ring_nf
    have h2 : HasDerivAt φ
        (ν * (r ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1) * ((ρ + 1) * r ^ ρ)) r := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl hsub_pos.ne')).comp r h1
    convert h2 using 1
    ring
  have hφ_cont : ContinuousOn φ (Icc s t) := by
    refine ContinuousOn.rpow_const (ContinuousOn.sub ?_ continuousOn_const) fun _ _ ↦ Or.inr hν0.le
    exact ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hρ1.le
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ _ hst_lt hφ_cont hφ_deriv
  have hξ_pos : 0 ≤ ξ := le_trans (le_trans ha hs.1) hξ.1.le
  have hξ_le_b : ξ ≤ b := le_trans hξ.2.le ht.2
  have hξ_bound : ν * (ρ + 1) * ξ ^ ρ * (ξ ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1) ≤
      ν * (ρ + 1) * b ^ ρ * (b ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hξ_pos hξ_le_b hρ)
      (mul_nonneg hν0.le hρ1.le)) ?_
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha (le_trans hs.1 hξ.1.le) hρ1.le)) _)
      (mul_nonneg (mul_nonneg hν0.le hρ1.le) (Real.rpow_nonneg hb0 _))
    exact Real.rpow_le_rpow
      (sub_nonneg.mpr (Real.rpow_le_rpow ha (le_trans hs.1 hξ.1.le) hρ1.le))
      (sub_le_sub_right (Real.rpow_le_rpow hξ_pos hξ_le_b hρ1.le) _) (by linarith)
  have hslope : φ t - φ s ≤
      ν * (ρ + 1) * b ^ ρ * (b ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1) * (t - s) := by
    have hmul := mul_le_mul_of_nonneg_right hξ_bound (sub_nonneg.mpr hst)
    rwa [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hst_lt.ne')] at hmul
  have hpref_nonneg : 0 ≤ M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1) :=
    div_nonneg (mul_nonneg hM0 (Real.rpow_nonneg hρ1.le _))
      (Real.Gamma_pos_of_pos (by linarith)).le
  calc
    ‖katugampolaIntegral ρ ν a f t - katugampolaIntegral ρ ν a f s‖
      ≤ M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1) * (φ t - φ s) := hdiff
    _ ≤ M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1) *
          (ν * (ρ + 1) * b ^ ρ * (b ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1) * (t - s)) :=
        mul_le_mul_of_nonneg_left hslope hpref_nonneg
    _ = C * (t - s) := by
        dsimp [C]
        have hrpow : (ρ + 1) ^ (1 - ν) = (ρ + 1) * (ρ + 1) ^ (-ν) := by
          rw [sub_eq_add_neg, Real.rpow_add hρ1, Real.rpow_one]
        rw [Real.Gamma_add_one hν0.ne', hrpow]
        have hne1 : ρ + 1 ≠ 0 := hρ1.ne'
        have hne2 : ν ≠ 0 := hν0.ne'
        have hne3 : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν0).ne'
        field_simp [hne1, hne2, hne3]

/-- Continuity on $[a, b]$ of the Katugampola fractional integral for any $\nu > 0$ and
$\rho > -1$ when $f$ is strongly measurable and bounded almost everywhere on $(a, b)$. -/
theorem continuousOn_katugampolaIntegral {ρ ν a b M : ℝ} (hρ : -1 < ρ) (hν : 0 < ν)
    (ha : 0 ≤ a) (hab : a ≤ b) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hM : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖f x‖ ≤ M) :
    ContinuousOn (katugampolaIntegral ρ ν a f) (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have hM0 : 0 ≤ M := by
    by_contra hlt
    push Not at hlt
    have : NeBot (ae (volume.restrict (Ioo a b))) := ae_neBot.mpr (by simp [hab_lt])
    obtain ⟨x, hx⟩ := hM.exists
    linarith [norm_nonneg (f x)]
  have hρ1 : 0 < ρ + 1 := by linarith
  have hΓ : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  let c0 : ℝ := (ρ + 1) ^ (1 - ν) / Real.Gamma ν
  let C_tail : ℝ := M * (ρ + 1) ^ (-ν) / Real.Gamma (ν + 1)
  have hC_tail : 0 ≤ C_tail :=
    div_nonneg (mul_nonneg hM0 (Real.rpow_nonneg hρ1.le _)) (Real.Gamma_pos_of_pos (by linarith)).le
  have htail_bound : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
      ‖c0 • ∫ x in Ioo s t, ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x‖ ≤
        C_tail * (t ^ (ρ + 1) - s ^ (ρ + 1)) ^ ν := by
    intro s t has hst htb
    have hsub : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo has htb
    have hM_st : ∀ᵐ x ∂volume.restrict (Ioo s t), ‖f x‖ ≤ M :=
      ae_restrict_of_ae_restrict_of_subset hsub hM
    simpa [katugampolaIntegral_def, c0, C_tail] using
      norm_katugampolaIntegral_le hρ hν (le_trans ha has) hst hM0 hM_st
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  -- Case 1: `t₀ = a` (pure right-tail bound)
  rcases eq_or_lt_of_le ht₀.1 with rfl | hat₀
  · have htend0 : Tendsto (fun t : ℝ ↦ C_tail * (t ^ (ρ + 1) - a ^ (ρ + 1)) ^ ν) (𝓝 a) (𝓝 0) := by
      have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ (ρ + 1)) a :=
        Real.continuousAt_rpow_const a (ρ + 1) (Or.inr hρ1.le)
      have hc2 : ContinuousAt (fun z : ℝ ↦ z ^ ν) 0 :=
        Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)
      have hsub : Tendsto (fun t : ℝ ↦ t ^ (ρ + 1) - a ^ (ρ + 1)) (𝓝 a) (𝓝 0) := by
        simpa using hc1.tendsto.sub_const (a ^ (ρ + 1))
      simpa [Real.zero_rpow hν.ne'] using (hc2.tendsto.comp hsub).const_mul C_tail
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend0 ε hε
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have h1 := hδ hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_tail
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha ht.1 hρ1.le)) _))] at h1
    rw [dist_eq_norm, katugampolaIntegral_same, sub_zero, katugampolaIntegral_def]
    exact lt_of_le_of_lt (htail_bound le_rfl ht.1 ht.2) h1
  -- Case 2: `a < t₀` (choose a fixed cutoff `δ₀ ∈ (a, t₀)` so the tail is `< ε / 8`)
  · have htend_left : Tendsto (fun s : ℝ ↦ C_tail * (t₀ ^ (ρ + 1) - s ^ (ρ + 1)) ^ ν)
        (𝓝 t₀) (𝓝 0) := by
      have hc1 : ContinuousAt (fun s : ℝ ↦ s ^ (ρ + 1)) t₀ :=
        Real.continuousAt_rpow_const t₀ (ρ + 1) (Or.inl (lt_of_le_of_lt ha hat₀).ne')
      have hc2 : ContinuousAt (fun z : ℝ ↦ z ^ ν) 0 :=
        Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)
      have hsub : Tendsto (fun s : ℝ ↦ t₀ ^ (ρ + 1) - s ^ (ρ + 1)) (𝓝 t₀) (𝓝 0) := by
        simpa using hc1.tendsto.const_sub (t₀ ^ (ρ + 1))
      simpa [Real.zero_rpow hν.ne'] using (hc2.tendsto.comp hsub).const_mul C_tail
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.tendsto_nhds_nhds.mp htend_left (ε / 8) (by linarith)
    let δ₀ : ℝ := max ((a + t₀) / 2) (t₀ - η₁ / 2)
    have haδ₀ : a < δ₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hδ₀t₀ : δ₀ < t₀ := max_lt (by linarith) (by linarith)
    have hδ₀_dist : dist δ₀ t₀ < η₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hδ₀t₀)]
      have : t₀ - η₁ / 2 ≤ δ₀ := le_max_right _ _
      linarith
    have htail_t₀ : C_tail * (t₀ ^ (ρ + 1) - δ₀ ^ (ρ + 1)) ^ ν < ε / 8 := by
      have h1 := hη₁ hδ₀_dist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_tail
        (Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (le_trans ha haδ₀.le)
          hδ₀t₀.le hρ1.le)) _))] at h1
    have htend_right : Tendsto (fun t : ℝ ↦ C_tail * (t ^ (ρ + 1) - δ₀ ^ (ρ + 1)) ^ ν)
        (𝓝 t₀) (𝓝 (C_tail * (t₀ ^ (ρ + 1) - δ₀ ^ (ρ + 1)) ^ ν)) := by
      have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ (ρ + 1)) t₀ :=
        Real.continuousAt_rpow_const t₀ (ρ + 1) (Or.inl (lt_of_le_of_lt ha hat₀).ne')
      have hsub_pos : 0 < t₀ ^ (ρ + 1) - δ₀ ^ (ρ + 1) :=
        sub_pos.mpr (Real.rpow_lt_rpow (le_trans ha haδ₀.le) hδ₀t₀ hρ1)
      have hc2 : ContinuousAt (fun z : ℝ ↦ z ^ ν) (t₀ ^ (ρ + 1) - δ₀ ^ (ρ + 1)) :=
        Real.continuousAt_rpow_const _ ν (Or.inl hsub_pos.ne')
      have hsub : Tendsto (fun t : ℝ ↦ t ^ (ρ + 1) - δ₀ ^ (ρ + 1)) (𝓝 t₀)
          (𝓝 (t₀ ^ (ρ + 1) - δ₀ ^ (ρ + 1))) := hc1.tendsto.sub_const _
      simpa [Function.comp_def] using (hc2.tendsto.comp hsub).const_mul C_tail
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.tendsto_nhds_nhds.mp htend_right (ε / 8) (by linarith)
    let g : ℝ → ℝ → E := fun t x ↦
      ((t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ) • f x
    let dom : ℝ → ℝ := fun x ↦
      (if 1 ≤ ν then ((b + 1) ^ (ρ + 1) - a ^ (ρ + 1)) ^ (ν - 1)
       else (δ₀ ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1)) * x ^ ρ * M
    have hδ₀b : δ₀ ≤ b := le_trans hδ₀t₀.le ht₀.2
    have hsub_aδ₀_ab : Ioo a δ₀ ⊆ Ioo a b := Ioo_subset_Ioo_right hδ₀b
    have hdom_int : IntegrableOn dom (Ioo a δ₀) := by
      by_cases hν1 : 1 ≤ ν
      · simp only [dom, hν1, ↓reduceIte]
        have h1 : IntegrableOn (fun x ↦ x ^ ρ) (Ioo a δ₀) := by
          simpa using integrableOn_katugampolaKernel hρ zero_lt_one ha haδ₀.le
        exact (h1.const_mul _).mul_const M
      · simp only [dom, hν1, ↓reduceIte]
        exact (integrableOn_katugampolaKernel hρ hν ha haδ₀.le).mul_const M
    have hg_meas : ∀ t ∈ Ioo δ₀ (b + 1),
        AEStronglyMeasurable (g t) (volume.restrict (Ioo a δ₀)) := by
      intro t ht
      have hsub_ioo : Ioo a δ₀ ⊆ Ioo a t := Ioo_subset_Ioo_right ht.1.le
      have hf_sub : AEStronglyMeasurable f (volume.restrict (Ioo a δ₀)) :=
        hf.mono_measure (Measure.restrict_mono hsub_aδ₀_ab le_rfl)
      have hk_sub :=
        (integrableOn_katugampolaKernel hρ hν ha (le_trans haδ₀.le ht.1.le)).mono_set hsub_ioo
      exact hk_sub.aestronglyMeasurable.smul hf_sub
    have hg_bound : ∀ t ∈ Ioo δ₀ (b + 1),
        ∀ᵐ x ∂volume.restrict (Ioo a δ₀), ‖g t x‖ ≤ dom x := by
      intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub_aδ₀_ab hM] with x hx hfx
      have hx0 : 0 ≤ x := le_trans ha hx.1.le
      have hxt : x < t := lt_trans hx.2 ht.1
      have hkn : 0 ≤ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1) * x ^ ρ :=
        katugampolaKernel_nonneg hρ ha ⟨hx.1, hxt⟩
      rw [norm_smul, Real.norm_of_nonneg hkn]
      dsimp [dom]
      split_ifs with hν1
      · refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0 _)) hfx
          (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg
            (sub_nonneg.mpr (Real.rpow_le_rpow ha (by linarith [hab]) hρ1.le)) _)
            (Real.rpow_nonneg hx0 _))
        exact Real.rpow_le_rpow (sub_nonneg.mpr (Real.rpow_le_rpow hx0 hxt.le hρ1.le))
          (sub_le_sub (Real.rpow_le_rpow (le_trans ha (le_trans haδ₀.le ht.1.le))
            (by linarith [ht.2]) hρ1.le) (Real.rpow_le_rpow ha hx.1.le hρ1.le)) (by linarith)
      · push Not at hν1
        have hδ_pos : 0 < δ₀ ^ (ρ + 1) - x ^ (ρ + 1) :=
          sub_pos.mpr (Real.rpow_lt_rpow hx0 hx.2 hρ1)
        refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0 _)) hfx
          (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg hx0 _))
        exact Real.rpow_le_rpow_of_nonpos hδ_pos
          (sub_le_sub_right (Real.rpow_le_rpow (le_trans ha haδ₀.le) ht.1.le hρ1.le) _)
          (by linarith)
    have hg_tend : ∀ᵐ x ∂volume.restrict (Ioo a δ₀),
        Tendsto (fun t : ℝ ↦ g t x) (𝓝 t₀) (𝓝 (g t₀ x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxt₀ : x < t₀ := lt_trans hx.2 hδ₀t₀
      have hsub_pos : 0 < t₀ ^ (ρ + 1) - x ^ (ρ + 1) :=
        sub_pos.mpr (Real.rpow_lt_rpow (le_trans ha hx.1.le) hxt₀ hρ1)
      have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ (ρ + 1)) t₀ :=
        Real.continuousAt_rpow_const t₀ (ρ + 1) (Or.inl (lt_of_le_of_lt ha hat₀).ne')
      have hc2 : ContinuousAt (fun z : ℝ ↦ z ^ (ν - 1)) (t₀ ^ (ρ + 1) - x ^ (ρ + 1)) :=
        Real.continuousAt_rpow_const _ (ν - 1) (Or.inl hsub_pos.ne')
      have hsub : Tendsto (fun t : ℝ ↦ t ^ (ρ + 1) - x ^ (ρ + 1)) (𝓝 t₀)
          (𝓝 (t₀ ^ (ρ + 1) - x ^ (ρ + 1))) := hc1.tendsto.sub_const _
      have hc_pow : Tendsto (fun t : ℝ ↦ (t ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1)) (𝓝 t₀)
          (𝓝 ((t₀ ^ (ρ + 1) - x ^ (ρ + 1)) ^ (ν - 1))) := hc2.tendsto.comp hsub
      exact (hc_pow.mul_const (x ^ ρ)).smul_const (f x)
    have hIoo_mem : Ioo δ₀ (b + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds hδ₀t₀ (by linarith [ht₀.2])
    have hint_tend : Tendsto (fun t : ℝ ↦ ∫ x in Ioo a δ₀, g t x) (𝓝 t₀)
        (𝓝 (∫ x in Ioo a δ₀, g t₀ x)) :=
      tendsto_integral_filter_of_dominated_convergence dom
        (Eventually.mono hIoo_mem hg_meas) (Eventually.mono hIoo_mem hg_bound) hdom_int hg_tend
    have hint_tend_smul : Tendsto (fun t : ℝ ↦ c0 • ∫ x in Ioo a δ₀, g t x) (𝓝 t₀)
        (𝓝 (c0 • ∫ x in Ioo a δ₀, g t₀ x)) :=
      hint_tend.const_smul c0
    obtain ⟨η₃, hη₃_pos, hη₃⟩ := Metric.tendsto_nhds_nhds.mp hint_tend_smul (ε / 4) (by linarith)
    refine ⟨min (t₀ - δ₀) (min η₂ η₃), lt_min (sub_pos.mpr hδ₀t₀) (lt_min hη₂_pos hη₃_pos), ?_⟩
    intro t ht hdist
    rw [Real.dist_eq] at hdist
    have hdt_δ₀ : |t - t₀| < t₀ - δ₀ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdt_η₂ : |t - t₀| < η₂ :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    have hdt_η₃ : |t - t₀| < η₃ :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδ₀t : δ₀ < t := by linarith [(abs_lt.mp hdt_δ₀).1]
    have hsplit_any : ∀ {r : ℝ}, δ₀ ≤ r → r ≤ b →
        katugampolaIntegral ρ ν a f r =
          (c0 • ∫ x in Ioo a δ₀, g r x) + (c0 • ∫ x in Ioo δ₀ r, g r x) := by
      intro r hδr hrb
      have har : a ≤ r := le_trans haδ₀.le hδr
      have hf_ar : AEStronglyMeasurable f (volume.restrict (Ioo a r)) :=
        hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hrb) le_rfl)
      have hM_ar : ∀ᵐ x ∂volume.restrict (Ioo a r), ‖f x‖ ≤ M :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hrb) hM
      have hint_ar := hf_ar.katugampolaIntegrable_of_bound hρ hν ha har hM_ar
      have hiv_aδ : IntervalIntegrable (g r) volume a δ₀ :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le haδ₀.le).mpr
          (hint_ar.mono_set (Ioo_subset_Ioo_right hδr))
      have hiv_δr : IntervalIntegrable (g r) volume δ₀ r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hδr).mpr
          (hint_ar.mono_set (Ioo_subset_Ioo_left haδ₀.le))
      have hadj := intervalIntegral.integral_add_adjacent_intervals hiv_aδ hiv_δr
      rw [intervalIntegral.integral_of_le har, intervalIntegral.integral_of_le haδ₀.le,
        intervalIntegral.integral_of_le hδr,
        integral_Ioc_eq_integral_Ioo (μ := volume),
        integral_Ioc_eq_integral_Ioo (μ := volume),
        integral_Ioc_eq_integral_Ioo (μ := volume)] at hadj
      rw [katugampolaIntegral_def]
      change c0 • ∫ x in Ioo a r, g r x = _
      rw [← hadj, smul_add]
    have htail_t_lt : ‖c0 • ∫ x in Ioo δ₀ t, g t x‖ < ε / 4 := by
      have h1 := hη₂ (by simpa [Real.dist_eq] using hdt_η₂)
      rw [Real.dist_eq] at h1
      have h2 : ‖c0 • ∫ x in Ioo δ₀ t, g t x‖ ≤ C_tail * (t ^ (ρ + 1) - δ₀ ^ (ρ + 1)) ^ ν :=
        htail_bound haδ₀.le hδ₀t.le ht.2
      have hlt_t : C_tail * (t ^ (ρ + 1) - δ₀ ^ (ρ + 1)) ^ ν < ε / 4 := by
        linarith [(abs_lt.mp h1).2, htail_t₀]
      linarith
    have htail_t₀_lt : ‖c0 • ∫ x in Ioo δ₀ t₀, g t₀ x‖ < ε / 4 := by
      have h2 : ‖c0 • ∫ x in Ioo δ₀ t₀, g t₀ x‖ ≤ C_tail * (t₀ ^ (ρ + 1) - δ₀ ^ (ρ + 1)) ^ ν :=
        htail_bound haδ₀.le hδ₀t₀.le ht₀.2
      linarith
    have hmain_lt :
        ‖(c0 • ∫ x in Ioo a δ₀, g t x) - (c0 • ∫ x in Ioo a δ₀, g t₀ x)‖ < ε / 4 := by
      simpa [dist_eq_norm] using hη₃ (by simpa [Real.dist_eq] using hdt_η₃)
    rw [dist_eq_norm, hsplit_any hδ₀t.le ht.2, hsplit_any hδ₀t₀.le ht₀.2]
    calc
      ‖((c0 • ∫ x in Ioo a δ₀, g t x) + (c0 • ∫ x in Ioo δ₀ t, g t x)) -
          ((c0 • ∫ x in Ioo a δ₀, g t₀ x) + (c0 • ∫ x in Ioo δ₀ t₀, g t₀ x))‖
        = ‖((c0 • ∫ x in Ioo a δ₀, g t x) - (c0 • ∫ x in Ioo a δ₀, g t₀ x)) +
            ((c0 • ∫ x in Ioo δ₀ t, g t x) - (c0 • ∫ x in Ioo δ₀ t₀, g t₀ x))‖ := by
          congr 1; abel
      _ ≤ ‖(c0 • ∫ x in Ioo a δ₀, g t x) - (c0 • ∫ x in Ioo a δ₀, g t₀ x)‖ +
            ‖(c0 • ∫ x in Ioo δ₀ t, g t x) - (c0 • ∫ x in Ioo δ₀ t₀, g t₀ x)‖ :=
          norm_add_le _ _
      _ ≤ ‖(c0 • ∫ x in Ioo a δ₀, g t x) - (c0 • ∫ x in Ioo a δ₀, g t₀ x)‖ +
            (‖c0 • ∫ x in Ioo δ₀ t, g t x‖ + ‖c0 • ∫ x in Ioo δ₀ t₀, g t₀ x‖) :=
          add_le_add_right (norm_sub_le _ _) _
      _ < ε / 4 + (ε / 4 + ε / 4) := by linarith
      _ < ε := by linarith

end KernelAndBounds

end MeasureTheory
