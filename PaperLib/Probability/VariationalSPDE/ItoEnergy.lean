module

public import PaperLib.Probability.VariationalSPDE.MonotoneCoercive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exponentially Weighted Itô Energy Calculus, Uniqueness, and Dissipativity

Analytic and measure-theoretic energy calculus for variational stochastic partial differential
equations in a Gelfand triple $V \hookrightarrow H \equiv H^* \hookrightarrow V^*$, covering
variable-rate and constant-rate exponentially weighted primitive identities and subsolution
inequalities, mean and two-solution variational Itô energy balances, Krylov–Rozovskii coercive a
priori estimates, Burkholder–Davis–Gundy maximal square-norm Young absorption, global monotone
$L^2(\Omega; H)$ stability and Liu–Röckner pathwise locally monotone uniqueness, strictly
dissipative absorbing balls, stationary moments, synchronous coupling uniqueness of invariant laws,
and concrete witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `exp_neg_integral_mul_sub_eq_integral`, `exp_neg_mul_sub_eq_integral`,
  `exp_neg_integral_mul_le_add_integral`, `exp_neg_mul_le_add_integral`
* `SatisfiesMeanVariationalEnergy`, `SatisfiesTwoSolutionMeanEnergy`,
  `SatisfiesTwoSolutionMeanEnergy.symm`
* `exp_neg_mul_integral_norm_sq_add_coercive_le`, `integral_norm_sq_le_of_isVariationalCoercive`,
  `integrable_sqrt_mul_of_nonneg`, `integral_le_two_mul_add_sq_mul_of_bdg`
* `integral_norm_sub_sq_le_exp_mul`, `ae_eq_of_isVariationalMonotone`,
  `integral_exp_neg_local_mul_norm_sub_sq_le`, `ae_eq_of_isLocallyVariationalMonotone`
* `integral_norm_sq_le_absorbing_of_neg_two_mul`, `integral_norm_sq_le_div_of_le_div`,
  `integral_norm_sq_le_div_of_stationary`, `two_mul_stationary_add_coercive_le`,
  `stationary_coercive_le`, `ae_eq_zero_and_map_eq_of_synchronous_contraction`
* `exists_satisfiesMeanVariationalEnergy_damped_euclideanFinTwo`,
  `exists_not_satisfiesMeanVariationalEnergy_euclideanFinTwo`,
  `exists_not_absorbing_bound_of_pos_drift_euclideanFinTwo`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Interval ENNReal Topology

namespace ProbabilityTheory

/-! ### Variable-rate exponentially weighted integral energy calculus -/

section ExponentialEnergyCalculus

/-- **Exact variable-rate exponentially weighted primitive identity.** If $G, \Lambda : \mathbb{R}
\to \mathbb{R}$ are integrable on $[a, b]$ and $\Phi(s) = \Phi(a) + \int_a^s G(r)\,\mathrm{d}r$ on
$[a, b]$, then $\exp\bigl(-\int_a^t \Lambda(r)\,\mathrm{d}r\bigr)\Phi(t) - \Phi(a) =
\int_a^t \exp\bigl(-\int_a^r \Lambda(\sigma)\,\mathrm{d}\sigma\bigr)
(G(r) - \Lambda(r)\Phi(r))\,\mathrm{d}r$ for every $t \in [a, b]$. -/
theorem exp_neg_integral_mul_sub_eq_integral {a b : ℝ} {Φ G Λ : ℝ → ℝ}
    (hG : IntegrableOn G (Icc a b)) (hΛ : IntegrableOn Λ (Icc a b))
    (hΦ : ∀ s ∈ Icc a b, Φ s = Φ a + ∫ r in a..s, G r) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.exp (-∫ r in a..t, Λ r) * Φ t - Φ a =
      ∫ r in a..t, Real.exp (-∫ σ in a..r, Λ σ) * (G r - Λ r * Φ r) := by
  rcases ht.1.eq_or_lt with rfl | hat
  · simp
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hGt := (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mpr (hG.mono_set hsub)
  have hΛt := (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mpr (hΛ.mono_set hsub)
  let E : ℝ → ℝ := fun s ↦ Real.exp (-∫ σ in a..s, Λ σ)
  have hE_ac : AbsolutelyContinuousOnInterval E a t :=
    (hΛt.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).comp_of_contDiffAt
      (φ := fun x ↦ Real.exp (-x)) fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
    (((LipschitzWith.const (Φ a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hGt.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))).congr fun s hs ↦ by
      rw [uIcc_of_le hat.le] at hs; exact (hΦ s (hsub hs)).symm
  have hE_deriv : ∀ᵐ r, r ∈ uIoc a t → HasDerivAt E (-Λ r * E r) r := by
    filter_upwards [hΛt.ae_hasDerivAt_integral] with r hr hmem
    simpa [E, mul_comm] using (hr (uIoc_subset_uIcc hmem) a (by simp)).neg.exp
  have hne_t : ∀ᵐ r : ℝ, r ≠ t := by rw [ae_iff]; simp
  have hΦ_deriv : ∀ᵐ r, r ∈ uIoc a t → HasDerivAt Φ (G r) r := by
    filter_upwards [hGt.ae_hasDerivAt_integral, hne_t] with r hr hrt hmem
    rw [uIoc_of_le hat.le] at hmem
    have hr_oo : r ∈ Ioo a t := ⟨hmem.1, lt_of_le_of_ne hmem.2 hrt⟩
    refine ((hr (uIcc_of_le hat.le ▸ Ioo_subset_Icc_self hr_oo) a (by simp)).const_add
      (Φ a)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hr_oo.1 hr_oo.2] with s hs using hΦ s (hsub hs)
  have hibp := hE_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hΦ_ac hE_deriv hΦ_deriv
  have hint2 : IntervalIntegrable (fun r ↦ -Λ r * E r * Φ r) volume a t :=
    (hΛt.neg.mul_continuousOn hE_ac.continuousOn).mul_continuousOn hΦ_ac.continuousOn
  rw [show E a = 1 by simp [E], one_mul] at hibp
  have hcomb : ∫ r in a..t, E r * (G r - Λ r * Φ r) =
      (∫ r in a..t, E r * G r) + ∫ r in a..t, -Λ r * E r * Φ r := by
    rw [← intervalIntegral.integral_add (hGt.continuousOn_mul hE_ac.continuousOn) hint2]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  linarith [hibp, hcomb]

/-- **Constant-rate exponentially weighted primitive identity.** For any $\lambda \in \mathbb{R}$,
if $G$ is integrable on $[a, b]$ and $\Phi(s) = \Phi(a) + \int_a^s G(r)\,\mathrm{d}r$ on $[a, b]$,
then $e^{-\lambda (t - a)} \Phi(t) - \Phi(a) =
\int_a^t e^{-\lambda (r - a)} (G(r) - \lambda \Phi(r))\,\mathrm{d}r$ for all $t \in [a, b]$. -/
theorem exp_neg_mul_sub_eq_integral {a b : ℝ} {Φ G : ℝ → ℝ} (lam : ℝ)
    (hG : IntegrableOn G (Icc a b)) (hΦ : ∀ s ∈ Icc a b, Φ s = Φ a + ∫ r in a..s, G r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.exp (-lam * (t - a)) * Φ t - Φ a =
      ∫ r in a..t, Real.exp (-lam * (r - a)) * (G r - lam * Φ r) := by
  have hid := exp_neg_integral_mul_sub_eq_integral
    (Λ := fun _ ↦ lam) hG (integrableOn_const (hs := measure_Icc_lt_top.ne)) hΦ ht
  have hc : ∀ r : ℝ, Real.exp (-∫ _ in a..r, lam) = Real.exp (-lam * (r - a)) := fun r ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; ring
  simpa only [hc] using hid

/-- **Variable-rate exponentially damped primitive subsolution inequality.** If $G, \Lambda, H$ are
integrable on $[a, b]$, $\Phi(s) = \Phi(a) + \int_a^s G(r)\,\mathrm{d}r$ on $[a, b]$, and
$G(r) \le \Lambda(r) \Phi(r) + H(r)$ a.e. on $[a, b]$ (with no sign restriction), then
$\exp(-\int_a^t \Lambda(r)\,\mathrm{d}r)\Phi(t) \le
\Phi(a) + \int_a^t \exp(-\int_a^r \Lambda(\sigma)\,\mathrm{d}\sigma) H(r)\,\mathrm{d}r$. -/
theorem exp_neg_integral_mul_le_add_integral {a b : ℝ} {Φ G Λ H : ℝ → ℝ}
    (hG : IntegrableOn G (Icc a b)) (hΛ : IntegrableOn Λ (Icc a b)) (hH : IntegrableOn H (Icc a b))
    (hΦ : ∀ s ∈ Icc a b, Φ s = Φ a + ∫ r in a..s, G r)
    (hle : ∀ᵐ r ∂volume.restrict (Icc a b), G r ≤ Λ r * Φ r + H r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.exp (-∫ r in a..t, Λ r) * Φ t ≤
      Φ a + ∫ r in a..t, Real.exp (-∫ σ in a..r, Λ σ) * H r := by
  have hid := exp_neg_integral_mul_sub_eq_integral hG hΛ hΦ ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hGt := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hG.mono_set hsub)
  have hΛt := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hΛ.mono_set hsub)
  have hHt := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hH.mono_set hsub)
  let E : ℝ → ℝ := fun r ↦ Real.exp (-∫ σ in a..r, Λ σ)
  have hE_cont : ContinuousOn E (uIcc a t) :=
    ((hΛt.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).comp_of_contDiffAt
      (φ := fun x ↦ Real.exp (-x))
      fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt).continuousOn
  have hΨ_cont : ContinuousOn (fun s ↦ Φ a + ∫ r in a..s, G r) (uIcc a t) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hGt left_mem_uIcc)
  have hΦ_cont : ContinuousOn Φ (uIcc a t) := hΨ_cont.congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; exact hΦ s (hsub hs)
  have hint_lhs : IntervalIntegrable (fun r ↦ E r * (G r - Λ r * Φ r)) volume a t :=
    (hGt.sub (hΛt.mul_continuousOn hΦ_cont)).continuousOn_mul hE_cont
  have hle_Icc : (fun r ↦ E r * (G r - Λ r * Φ r)) ≤ᵐ[volume.restrict (Icc a t)]
      fun r ↦ E r * H r := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle] with r hr
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  linarith [hid, intervalIntegral.integral_mono_ae_restrict ht.1 hint_lhs
    (hHt.continuousOn_mul hE_cont) hle_Icc]

/-- **Constant-rate exponentially damped primitive subsolution inequality.** For any $\lambda \in
\mathbb{R}$, if $G, H$ are integrable on $[a, b]$, $\Phi(s) = \Phi(a) + \int_a^s G(r)\,\mathrm{d}r$
on $[a, b]$, and $G(r) \le \lambda \Phi(r) + H(r)$ a.e. on $[a, b]$, then
$e^{-\lambda (t - a)} \Phi(t) \le \Phi(a) + \int_a^t e^{-\lambda (r - a)} H(r)\,\mathrm{d}r$. -/
theorem exp_neg_mul_le_add_integral {a b : ℝ} {Φ G H : ℝ → ℝ} (lam : ℝ)
    (hG : IntegrableOn G (Icc a b)) (hH : IntegrableOn H (Icc a b))
    (hΦ : ∀ s ∈ Icc a b, Φ s = Φ a + ∫ r in a..s, G r)
    (hle : ∀ᵐ r ∂volume.restrict (Icc a b), G r ≤ lam * Φ r + H r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.exp (-lam * (t - a)) * Φ t ≤
      Φ a + ∫ r in a..t, Real.exp (-lam * (r - a)) * H r := by
  have hbound := exp_neg_integral_mul_le_add_integral
    (Λ := fun _ ↦ lam) hG (integrableOn_const (hs := measure_Icc_lt_top.ne)) hH hΦ hle ht
  have hc : ∀ r : ℝ, Real.exp (-∫ _ in a..r, lam) = Real.exp (-lam * (r - a)) := fun r ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; ring
  simpa only [hc] using hbound

end ExponentialEnergyCalculus

/-! ### Mean and two-solution variational Itô energy balances -/

section VariationalEnergyBalance

variable {V H U Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {mΩ : MeasurableSpace Ω}

/-- **Mean variational Itô energy balance** on $[a, b]$ ($a \le b$) in $\iota : V \to_L H$ for
$(A, B)$ under $P$: $Y_r = \iota \circ X_r$ $P$-a.e. and $\|Y_r\|_H^2 \in L^1(P)$ for a.e. $r$;
$t \mapsto \mathbb{E}[\|Y_t\|_H^2]$ is continuous on $[a, b]$; the drift-trace rate is integrable on
$[a, b]$ and in $L^1(P)$ a.e.; and $\mathbb{E}[\|Y_t\|_H^2] = \mathbb{E}[\|Y_a\|_H^2] +
\int_a^t \mathbb{E}[2 \langle A(X_r), X_r \rangle + \|B(X_r)\|_{\mathrm{HS}}^2]\,\mathrm{d}r$. -/
def SatisfiesMeanVariationalEnergy (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (P : Measure Ω) (a b : ℝ) (X : ℝ → Ω → V) (Y : ℝ → Ω → H) : Prop :=
  a ≤ b ∧ (∀ᵐ r ∂volume.restrict (Icc a b),
      (Y r =ᵐ[P] fun ω ↦ ι (X r ω)) ∧ Integrable (fun ω ↦ ‖Y r ω‖ ^ 2) P) ∧
    ContinuousOn (fun t ↦ ∫ ω, ‖Y t ω‖ ^ 2 ∂P) (Icc a b) ∧
    IntegrableOn (fun r ↦ ∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P)
      (Icc a b) ∧
    (∀ᵐ r ∂volume.restrict (Icc a b),
      Integrable (fun ω ↦ 2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) P) ∧
    ∀ t ∈ Icc a b, ∫ ω, ‖Y t ω‖ ^ 2 ∂P = (∫ ω, ‖Y a ω‖ ^ 2 ∂P) +
      ∫ r in a..t, (∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P)

/-- Definitional expansion of `ProbabilityTheory.SatisfiesMeanVariationalEnergy`. -/
theorem satisfiesMeanVariationalEnergy_def (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (P : Measure Ω) (a b : ℝ) (X : ℝ → Ω → V) (Y : ℝ → Ω → H) :
    SatisfiesMeanVariationalEnergy ι A B P a b X Y =
      (a ≤ b ∧ (∀ᵐ r ∂volume.restrict (Icc a b),
          (Y r =ᵐ[P] fun ω ↦ ι (X r ω)) ∧ Integrable (fun ω ↦ ‖Y r ω‖ ^ 2) P) ∧
        ContinuousOn (fun t ↦ ∫ ω, ‖Y t ω‖ ^ 2 ∂P) (Icc a b) ∧
        IntegrableOn (fun r ↦ ∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P)
          (Icc a b) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          Integrable (fun ω ↦ 2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) P) ∧
        ∀ t ∈ Icc a b, ∫ ω, ‖Y t ω‖ ^ 2 ∂P = (∫ ω, ‖Y a ω‖ ^ 2 ∂P) +
          ∫ r in a..t, (∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P)) :=
  rfl

/-- Characterization of `ProbabilityTheory.SatisfiesMeanVariationalEnergy` via endpoint ordering,
a.e. pivot identification and square-integrability, continuity, rate integrability, and the mean
energy balance identity. -/
@[simp, grind =]
theorem satisfiesMeanVariationalEnergy_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (P : Measure Ω) (a b : ℝ) (X : ℝ → Ω → V) (Y : ℝ → Ω → H) :
    SatisfiesMeanVariationalEnergy ι A B P a b X Y ↔
      a ≤ b ∧ (∀ᵐ r ∂volume.restrict (Icc a b),
          (Y r =ᵐ[P] fun ω ↦ ι (X r ω)) ∧ Integrable (fun ω ↦ ‖Y r ω‖ ^ 2) P) ∧
        ContinuousOn (fun t ↦ ∫ ω, ‖Y t ω‖ ^ 2 ∂P) (Icc a b) ∧
        IntegrableOn (fun r ↦ ∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P)
          (Icc a b) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          Integrable (fun ω ↦ 2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) P) ∧
        ∀ t ∈ Icc a b, ∫ ω, ‖Y t ω‖ ^ 2 ∂P = (∫ ω, ‖Y a ω‖ ^ 2 ∂P) +
          ∫ r in a..t, (∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P) :=
  Iff.rfl

section
variable {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)}
  {P : Measure Ω} {a b : ℝ} {X : ℝ → Ω → V} {Y : ℝ → Ω → H}

/-- Endpoint ordering $a \le b$ extracted from
`ProbabilityTheory.SatisfiesMeanVariationalEnergy`. -/
theorem SatisfiesMeanVariationalEnergy.le
    (h : SatisfiesMeanVariationalEnergy ι A B P a b X Y) : a ≤ b := h.1

/-- For a.e. $r \in [a, b]$, $Y_r = \iota \circ X_r$ $P$-a.e. and
$\|Y_r\|_H^2 \in L^1(P)$. -/
theorem SatisfiesMeanVariationalEnergy.ae_pivot_and_integrable
    (h : SatisfiesMeanVariationalEnergy ι A B P a b X Y) : ∀ᵐ r ∂volume.restrict (Icc a b),
      (Y r =ᵐ[P] fun ω ↦ ι (X r ω)) ∧ Integrable (fun ω ↦ ‖Y r ω‖ ^ 2) P := h.2.1

/-- Continuity of $t \mapsto \mathbb{E}[\|Y_t\|_H^2]$ on $[a, b]$. -/
theorem SatisfiesMeanVariationalEnergy.continuousOn_energy
    (h : SatisfiesMeanVariationalEnergy ι A B P a b X Y) :
    ContinuousOn (fun t ↦ ∫ ω, ‖Y t ω‖ ^ 2 ∂P) (Icc a b) := h.2.2.1

/-- Time integrability on $[a, b]$ of the expected variational energy rate
$r \mapsto \mathbb{E}[2 \langle A(X_r), X_r \rangle + \|B(X_r)\|_{\mathrm{HS}}^2]$. -/
theorem SatisfiesMeanVariationalEnergy.integrableOn_rate
    (h : SatisfiesMeanVariationalEnergy ι A B P a b X Y) : IntegrableOn
      (fun r ↦ ∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P) (Icc a b) :=
  h.2.2.2.1

/-- For a.e. $r \in [a, b]$, the variational energy rate
$\omega \mapsto 2 \langle A(X_r(\omega)), X_r(\omega) \rangle +
\|B(X_r(\omega))\|_{\mathrm{HS}}^2$ is $P$-integrable. -/
theorem SatisfiesMeanVariationalEnergy.ae_integrable_rate
    (h : SatisfiesMeanVariationalEnergy ι A B P a b X Y) : ∀ᵐ r ∂volume.restrict (Icc a b),
      Integrable (fun ω ↦ 2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) P :=
  h.2.2.2.2.1

/-- Integral mean variational energy identity on $[a, t]$ for every $t \in [a, b]$. -/
theorem SatisfiesMeanVariationalEnergy.energy_eq
    (h : SatisfiesMeanVariationalEnergy ι A B P a b X Y) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ ω, ‖Y t ω‖ ^ 2 ∂P = (∫ ω, ‖Y a ω‖ ^ 2 ∂P) +
      ∫ r in a..t, (∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P) :=
  h.2.2.2.2.2 t ht

end

/-- **Mean two-solution variational Itô energy balance** on $[a, b]$ in $\iota : V \to_L H$ for
$(A, B)$ under $P$, governing $\mathbb{E}[\|Y_1(t) - Y_2(t)\|_H^2]$ via the expected rate
$2 \langle A(X_1) - A(X_2), X_1 - X_2 \rangle + \|B(X_1) - B(X_2)\|_{\mathrm{HS}}^2$. -/
def SatisfiesTwoSolutionMeanEnergy (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (P : Measure Ω) (a b : ℝ)
    (X₁ : ℝ → Ω → V) (Y₁ : ℝ → Ω → H) (X₂ : ℝ → Ω → V) (Y₂ : ℝ → Ω → H) : Prop :=
  a ≤ b ∧ (∀ᵐ r ∂volume.restrict (Icc a b), (Y₁ r =ᵐ[P] fun ω ↦ ι (X₁ r ω)) ∧
      (Y₂ r =ᵐ[P] fun ω ↦ ι (X₂ r ω)) ∧ Integrable (fun ω ↦ ‖Y₁ r ω - Y₂ r ω‖ ^ 2) P) ∧
    ContinuousOn (fun t ↦ ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P) (Icc a b) ∧
    IntegrableOn (fun r ↦ ∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
      (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P) (Icc a b) ∧
    (∀ᵐ r ∂volume.restrict (Icc a b), Integrable
      (fun ω ↦ 2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
        (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) P) ∧
    ∀ t ∈ Icc a b, ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P = (∫ ω, ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ∂P) +
      ∫ r in a..t, (∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
        (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P)

/-- Definitional expansion of `ProbabilityTheory.SatisfiesTwoSolutionMeanEnergy`. -/
theorem satisfiesTwoSolutionMeanEnergy_def (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (P : Measure Ω) (a b : ℝ)
    (X₁ : ℝ → Ω → V) (Y₁ : ℝ → Ω → H) (X₂ : ℝ → Ω → V) (Y₂ : ℝ → Ω → H) :
    SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂ =
      (a ≤ b ∧ (∀ᵐ r ∂volume.restrict (Icc a b), (Y₁ r =ᵐ[P] fun ω ↦ ι (X₁ r ω)) ∧
          (Y₂ r =ᵐ[P] fun ω ↦ ι (X₂ r ω)) ∧ Integrable (fun ω ↦ ‖Y₁ r ω - Y₂ r ω‖ ^ 2) P) ∧
        ContinuousOn (fun t ↦ ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P) (Icc a b) ∧
        IntegrableOn (fun r ↦ ∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
          (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P) (Icc a b) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b), Integrable
          (fun ω ↦ 2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
            (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) P) ∧
        ∀ t ∈ Icc a b, ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P = (∫ ω, ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ∂P) +
          ∫ r in a..t, (∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
            (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P)) := rfl

/-- Characterization of `ProbabilityTheory.SatisfiesTwoSolutionMeanEnergy` via endpoint ordering,
a.e. pivot identification and difference square-integrability, continuity, rate integrability, and
the two-solution mean energy balance identity. -/
@[simp, grind =]
theorem satisfiesTwoSolutionMeanEnergy_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (B : V → (U →L[ℝ] H)) (P : Measure Ω) (a b : ℝ)
    (X₁ : ℝ → Ω → V) (Y₁ : ℝ → Ω → H) (X₂ : ℝ → Ω → V) (Y₂ : ℝ → Ω → H) :
    SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂ ↔
      a ≤ b ∧ (∀ᵐ r ∂volume.restrict (Icc a b), (Y₁ r =ᵐ[P] fun ω ↦ ι (X₁ r ω)) ∧
          (Y₂ r =ᵐ[P] fun ω ↦ ι (X₂ r ω)) ∧ Integrable (fun ω ↦ ‖Y₁ r ω - Y₂ r ω‖ ^ 2) P) ∧
        ContinuousOn (fun t ↦ ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P) (Icc a b) ∧
        IntegrableOn (fun r ↦ ∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
          (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P) (Icc a b) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b), Integrable
          (fun ω ↦ 2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
            (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) P) ∧
        ∀ t ∈ Icc a b, ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P = (∫ ω, ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ∂P) +
          ∫ r in a..t, (∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
            (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P) := Iff.rfl

section
variable {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {P : Measure Ω}
  {a b : ℝ} {X₁ : ℝ → Ω → V} {Y₁ : ℝ → Ω → H} {X₂ : ℝ → Ω → V} {Y₂ : ℝ → Ω → H}

/-- Endpoint ordering $a \le b$ extracted from
`ProbabilityTheory.SatisfiesTwoSolutionMeanEnergy`. -/
theorem SatisfiesTwoSolutionMeanEnergy.le
    (h : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂) : a ≤ b := h.1

/-- For a.e. $r \in [a, b]$, $Y_1(r) = \iota \circ X_1(r)$ and $Y_2(r) = \iota \circ X_2(r)$
$P$-a.e., and $\|Y_1(r) - Y_2(r)\|_H^2 \in L^1(P)$. -/
theorem SatisfiesTwoSolutionMeanEnergy.ae_pivot_and_integrable
    (h : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂) : ∀ᵐ r ∂volume.restrict (Icc a b),
      (Y₁ r =ᵐ[P] fun ω ↦ ι (X₁ r ω)) ∧ (Y₂ r =ᵐ[P] fun ω ↦ ι (X₂ r ω)) ∧
      Integrable (fun ω ↦ ‖Y₁ r ω - Y₂ r ω‖ ^ 2) P := h.2.1

/-- Continuity of $t \mapsto \mathbb{E}[\|Y_1(t) - Y_2(t)\|_H^2]$ on $[a, b]$. -/
theorem SatisfiesTwoSolutionMeanEnergy.continuousOn_energy
    (h : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂) :
    ContinuousOn (fun t ↦ ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P) (Icc a b) := h.2.2.1

/-- Time integrability on $[a, b]$ of the expected two-solution energy rate
$r \mapsto \mathbb{E}[2 \langle A(X_1(r)) - A(X_2(r)), X_1(r) - X_2(r) \rangle +
\|B(X_1(r)) - B(X_2(r))\|_{\mathrm{HS}}^2]$. -/
theorem SatisfiesTwoSolutionMeanEnergy.integrableOn_rate
    (h : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂) : IntegrableOn
      (fun r ↦ ∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
        (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P) (Icc a b) := h.2.2.2.1

/-- For a.e. $r \in [a, b]$, the two-solution variational energy rate is $P$-integrable. -/
theorem SatisfiesTwoSolutionMeanEnergy.ae_integrable_rate
    (h : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂) : ∀ᵐ r ∂volume.restrict (Icc a b),
      Integrable (fun ω ↦ 2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
        (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) P := h.2.2.2.2.1

/-- Integral two-solution mean energy identity on $[a, t]$ for every $t \in [a, b]$. -/
theorem SatisfiesTwoSolutionMeanEnergy.energy_eq
    (h : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P = (∫ ω, ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ∂P) +
      ∫ r in a..t, (∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
        (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P) := h.2.2.2.2.2 t ht

/-- Symmetry of `ProbabilityTheory.SatisfiesTwoSolutionMeanEnergy` under exchanging $(X_1, Y_1)$
and $(X_2, Y_2)$. -/
theorem SatisfiesTwoSolutionMeanEnergy.symm
    (h : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂) :
    SatisfiesTwoSolutionMeanEnergy ι A B P a b X₂ Y₂ X₁ Y₁ := by
  have hpair : ∀ u v : V, 2 * (A v - A u) (v - u) + (B v - B u).hilbertSchmidtNorm ^ 2 =
      2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 := fun u v ↦ by
    rw [(neg_sub (A u) (A v)).symm, (neg_sub u v).symm, neg_apply, map_neg, neg_neg,
      show B v - B u = (-1 : ℝ) • (B u - B v) by rw [neg_one_smul, neg_sub],
      ContinuousLinearMap.hilbertSchmidtNorm_smul, norm_neg, norm_one, one_mul]
  have hnorm_eq (s : ℝ) : (∫ ω, ‖Y₂ s ω - Y₁ s ω‖ ^ 2 ∂P) = ∫ ω, ‖Y₁ s ω - Y₂ s ω‖ ^ 2 ∂P := by
    simp_rw [norm_sub_rev]
  have hrate_eq (r : ℝ) :
      (∫ ω, (2 * (A (X₂ r ω) - A (X₁ r ω)) (X₂ r ω - X₁ r ω) +
          (B (X₂ r ω) - B (X₁ r ω)).hilbertSchmidtNorm ^ 2) ∂P) =
        ∫ ω, (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
          (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P := by
    simp_rw [hpair (X₁ r _) (X₂ r _)]
  refine ⟨h.le, ?_, by simp_rw [hnorm_eq]; exact h.continuousOn_energy,
    by simp_rw [hrate_eq]; exact h.integrableOn_rate, ?_, fun t ht ↦ ?_⟩
  · filter_upwards [h.ae_pivot_and_integrable] with r hr
    exact ⟨hr.2.1, hr.1, by simp_rw [norm_sub_rev (Y₂ r _) (Y₁ r _)]; exact hr.2.2⟩
  · filter_upwards [h.ae_integrable_rate] with r hr
    simp_rw [hpair (X₁ r _) (X₂ r _)]; exact hr
  · simp_rw [hnorm_eq, hrate_eq]; exact h.energy_eq ht

end

end VariationalEnergyBalance

/-! ### Krylov–Rozovskii coercive a priori estimates and BDG maximal absorption -/

section CoerciveApriori

variable {V H U Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Krylov–Rozovskii exponentially weighted joint $H + V$ coercive energy inequality.** On a
probability space under `IsVariationalCoercive` with $(p, \alpha, c, K)$ and
`SatisfiesMeanVariationalEnergy` on $[a, b]$, if $\|X_r\|_V^p \in L^1(P)$ for a.e. $r$ and
$r \mapsto \mathbb{E}[\|X_r\|_V^p]$ is integrable on $[a, b]$, then for every $t \in [a, b]$,
$e^{-c(t - a)} \mathbb{E}[\|Y_t\|_H^2] +
\alpha \int_a^t e^{-c(r - a)} \mathbb{E}[\|X_r\|_V^p]\,\mathrm{d}r \le
\mathbb{E}[\|Y_a\|_H^2] + K \int_a^t e^{-c(r - a)}\,\mathrm{d}r$. -/
theorem exp_neg_mul_integral_norm_sq_add_coercive_le {ι : V →L[ℝ] H}
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p α c K a b : ℝ}
    {X : ℝ → Ω → V} {Y : ℝ → Ω → H} (hcoerc : IsVariationalCoercive ι A B p α c K)
    (henergy : SatisfiesMeanVariationalEnergy ι A B P a b X Y)
    (hXp_ae : ∀ᵐ r ∂volume.restrict (Icc a b), Integrable (fun ω ↦ ‖X r ω‖ ^ p) P)
    (hXp_int : IntegrableOn (fun r ↦ ∫ ω, ‖X r ω‖ ^ p ∂P) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.exp (-c * (t - a)) * (∫ ω, ‖Y t ω‖ ^ 2 ∂P) +
        α * ∫ r in a..t, Real.exp (-c * (r - a)) * (∫ ω, ‖X r ω‖ ^ p ∂P) ≤
      (∫ ω, ‖Y a ω‖ ^ 2 ∂P) + K * ∫ r in a..t, Real.exp (-c * (r - a)) := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖Y s ω‖ ^ 2 ∂P
  let G : ℝ → ℝ := fun r ↦ ∫ ω, (2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ∂P
  let H : ℝ → ℝ := fun r ↦ K - α * ∫ ω, ‖X r ω‖ ^ p ∂P
  have hH_int : IntegrableOn H (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub (hXp_int.const_mul α)
  have hle : ∀ᵐ r ∂volume.restrict (Icc a b), G r ≤ c * Φ r + H r := by
    filter_upwards [henergy.ae_pivot_and_integrable, henergy.ae_integrable_rate, hXp_ae] with
      r ⟨hpiv, hY_int⟩ hrate_int hXr_int
    let fYK : Ω → ℝ := fun ω ↦ c * ‖Y r ω‖ ^ 2 + K
    let fX : Ω → ℝ := fun ω ↦ α * ‖X r ω‖ ^ p
    have hpt : (fun ω ↦ 2 * A (X r ω) (X r ω) + (B (X r ω)).hilbertSchmidtNorm ^ 2) ≤ᵐ[P]
        fYK - fX := by
      filter_upwards [hpiv] with ω hω
      have hcb := hcoerc.coercive_bound (X r ω)
      rw [← hω] at hcb; change _ ≤ (c * ‖Y r ω‖ ^ 2 + K) - α * ‖X r ω‖ ^ p; linarith
    have hYK_int : Integrable fYK P := (hY_int.const_mul c).add (integrable_const K)
    have hfX_int : Integrable fX P := hXr_int.const_mul α
    have hint_le := (integral_mono_ae hrate_int (hYK_int.sub hfX_int) hpt).trans_eq
      (integral_sub hYK_int hfX_int)
    have hYK_eq : ∫ ω, fYK ω ∂P = c * Φ r + K := by
      dsimp [fYK, Φ]
      rw [integral_add (hY_int.const_mul c) (integrable_const K),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    have hfX_eq : ∫ ω, fX ω ∂P = α * ∫ ω, ‖X r ω‖ ^ p ∂P := integral_const_mul α _
    dsimp [G, H]; linarith [hint_le, hYK_eq, hfX_eq]
  have hdamp := exp_neg_mul_le_add_integral c henergy.integrableOn_rate hH_int
    (fun s hs ↦ henergy.energy_eq hs) hle ht
  have hexp_cont : ContinuousOn (fun r ↦ Real.exp (-c * (r - a))) (uIcc a t) :=
    Continuous.continuousOn (by fun_prop)
  have hint_K : IntervalIntegrable (fun r ↦ Real.exp (-c * (r - a)) * K) volume a t :=
    (intervalIntegrable_const (μ := volume) (c := K)).continuousOn_mul hexp_cont
  have hint_X : IntervalIntegrable
      (fun r ↦ Real.exp (-c * (r - a)) * (α * ∫ ω, ‖X r ω‖ ^ p ∂P)) volume a t :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hXp_int.mono_set (Icc_subset_Icc_right ht.2))).const_mul α).continuousOn_mul hexp_cont
  have hsplit : ∫ r in a..t, Real.exp (-c * (r - a)) * H r =
      K * (∫ r in a..t, Real.exp (-c * (r - a))) -
        α * ∫ r in a..t, Real.exp (-c * (r - a)) * (∫ ω, ‖X r ω‖ ^ p ∂P) := by
    rw [show (fun r ↦ Real.exp (-c * (r - a)) * H r) = fun r ↦ Real.exp (-c * (r - a)) * K -
          Real.exp (-c * (r - a)) * (α * ∫ ω, ‖X r ω‖ ^ p ∂P) by ext r; dsimp [H]; ring,
      intervalIntegral.integral_sub hint_K hint_X,
      show (fun r ↦ Real.exp (-c * (r - a)) * K) = fun r ↦ K * Real.exp (-c * (r - a)) by
        ext r; ring,
      show (fun r ↦ Real.exp (-c * (r - a)) * (α * ∫ ω, ‖X r ω‖ ^ p ∂P)) =
        fun r ↦ α * (Real.exp (-c * (r - a)) * ∫ ω, ‖X r ω‖ ^ p ∂P) by ext r; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith [hdamp, hsplit]

/-- **Krylov–Rozovskii $H$-norm coercive a priori bound.** Under the hypotheses of
`ProbabilityTheory.exp_neg_mul_integral_norm_sq_add_coercive_le`, for every $t \in [a, b]$,
$\mathbb{E}[\|Y_t\|_H^2] \le e^{c(t - a)} \mathbb{E}[\|Y_a\|_H^2] +
K e^{c(t - a)} \int_a^t e^{-c(r - a)}\,\mathrm{d}r$. -/
theorem integral_norm_sq_le_of_isVariationalCoercive {ι : V →L[ℝ] H}
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p α c K a b : ℝ}
    {X : ℝ → Ω → V} {Y : ℝ → Ω → H} (hcoerc : IsVariationalCoercive ι A B p α c K)
    (henergy : SatisfiesMeanVariationalEnergy ι A B P a b X Y)
    (hXp_ae : ∀ᵐ r ∂volume.restrict (Icc a b), Integrable (fun ω ↦ ‖X r ω‖ ^ p) P)
    (hXp_int : IntegrableOn (fun r ↦ ∫ ω, ‖X r ω‖ ^ p ∂P) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ ω, ‖Y t ω‖ ^ 2 ∂P ≤ Real.exp (c * (t - a)) * (∫ ω, ‖Y a ω‖ ^ 2 ∂P) +
      K * Real.exp (c * (t - a)) * ∫ r in a..t, Real.exp (-c * (r - a)) := by
  have hjoint := exp_neg_mul_integral_norm_sq_add_coercive_le hcoerc henergy hXp_ae hXp_int ht
  have hcoerc_nonneg : 0 ≤ α * ∫ r in a..t, Real.exp (-c * (r - a)) * (∫ ω, ‖X r ω‖ ^ p ∂P) :=
    mul_nonneg hcoerc.alpha_pos.le <| intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : Real.exp (-c * (t - a)) * (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤
      (∫ ω, ‖Y a ω‖ ^ 2 ∂P) + K * ∫ r in a..t, Real.exp (-c * (r - a)))
    (Real.exp_pos (c * (t - a))).le
  rw [← mul_assoc, ← Real.exp_add, show c * (t - a) + -c * (t - a) = 0 by ring,
    Real.exp_zero, one_mul] at hmul
  linarith

end CoerciveApriori

section BDGMaximalAbsorption

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If $S, J : \Omega \to \mathbb{R}$ are $P$-integrable and $P$-a.e. nonnegative, then
$\omega \mapsto \sqrt{S(\omega) J(\omega)}$ is $P$-integrable. -/
theorem integrable_sqrt_mul_of_nonneg {S J : Ω → ℝ} (hS : Integrable S P) (hJ : Integrable J P)
    (hS_nonneg : 0 ≤ᵐ[P] S) (hJ_nonneg : 0 ≤ᵐ[P] J) : Integrable (fun ω ↦ √(S ω * J ω)) P := by
  refine Integrable.mono' ((hS.add hJ).div_const 2)
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hS.aestronglyMeasurable.mul hJ.aestronglyMeasurable)) ?_
  filter_upwards [hS_nonneg, hJ_nonneg] with ω (hSω : 0 ≤ S ω) (hJω : 0 ≤ J ω)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  have hsq : 0 ≤ (√(S ω) - √(J ω)) ^ 2 := sq_nonneg _
  have hexp : (√(S ω) - √(J ω)) ^ 2 = S ω + J ω - 2 * √(S ω * J ω) := by
    calc (√(S ω) - √(J ω)) ^ 2 = √(S ω) ^ 2 - 2 * (√(S ω) * √(J ω)) + √(J ω) ^ 2 := by ring
      _ = S ω + J ω - 2 * √(S ω * J ω) := by
          rw [Real.sq_sqrt hSω, Real.sq_sqrt hJω, (Real.sqrt_mul hSω (J ω)).symm]; ring
  linarith

/-- **Burkholder–Davis–Gundy maximal square-norm Young absorption.** Let $S, Z_0, D, J : \Omega \to
\mathbb{R}$ be $P$-integrable with $S, J \ge 0$ $P$-a.e. and $C_{\mathrm{BDG}} \ge 0$. If
$\mathbb{E}[S] \le \mathbb{E}[Z_0] + \mathbb{E}[D] + C_{\mathrm{BDG}} \mathbb{E}[\sqrt{S \cdot J}]$,
then $\sqrt{S \cdot J}, Z_0 + D \in L^1(P)$ and
$\mathbb{E}[S] \le 2 \mathbb{E}[Z_0] + 2 \mathbb{E}[D] + C_{\mathrm{BDG}}^2 \mathbb{E}[J]$. -/
theorem integral_le_two_mul_add_sq_mul_of_bdg {S Z₀ D J : Ω → ℝ} {cBDG : ℝ}
    (hS : Integrable S P) (hZ₀ : Integrable Z₀ P) (hD : Integrable D P) (hJ : Integrable J P)
    (hS_nonneg : 0 ≤ᵐ[P] S) (hJ_nonneg : 0 ≤ᵐ[P] J) (hc : 0 ≤ cBDG)
    (hbdg : ∫ ω, S ω ∂P ≤ (∫ ω, Z₀ ω ∂P) + (∫ ω, D ω ∂P) + cBDG * ∫ ω, √(S ω * J ω) ∂P) :
    Integrable (fun ω ↦ √(S ω * J ω)) P ∧ Integrable (fun ω ↦ Z₀ ω + D ω) P ∧
      ∫ ω, S ω ∂P ≤ 2 * (∫ ω, (Z₀ ω + D ω) ∂P) + cBDG ^ 2 * ∫ ω, J ω ∂P ∧
      ∫ ω, S ω ∂P ≤ 2 * (∫ ω, Z₀ ω ∂P) + 2 * (∫ ω, D ω ∂P) + cBDG ^ 2 * ∫ ω, J ω ∂P := by
  have hsqrt := integrable_sqrt_mul_of_nonneg hS hJ hS_nonneg hJ_nonneg
  have hZD : Integrable (fun ω ↦ Z₀ ω + D ω) P := hZ₀.add hD
  have hZD_eq : ∫ ω, (Z₀ ω + D ω) ∂P = (∫ ω, Z₀ ω ∂P) + ∫ ω, D ω ∂P := integral_add hZ₀ hD
  let gS : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * S ω
  let gJ : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * cBDG ^ 2 * J ω
  have hyoung_ae : (fun ω ↦ cBDG * √(S ω * J ω)) ≤ᵐ[P] gS + gJ := by
    filter_upwards [hS_nonneg, hJ_nonneg] with ω (hSω : 0 ≤ S ω) (hJω : 0 ≤ J ω)
    have hsq : 0 ≤ (√(S ω) - cBDG * √(J ω)) ^ 2 := sq_nonneg _
    have hexp :
        (√(S ω) - cBDG * √(J ω)) ^ 2 = S ω + cBDG ^ 2 * J ω - 2 * (cBDG * √(S ω * J ω)) := by
      calc (√(S ω) - cBDG * √(J ω)) ^ 2
          = √(S ω) ^ 2 - 2 * cBDG * (√(S ω) * √(J ω)) + cBDG ^ 2 * √(J ω) ^ 2 := by ring
        _ = S ω + cBDG ^ 2 * J ω - 2 * (cBDG * √(S ω * J ω)) := by
            rw [Real.sq_sqrt hSω, Real.sq_sqrt hJω, (Real.sqrt_mul hSω (J ω)).symm]; ring
    change _ ≤ (1 / 2 : ℝ) * S ω + (1 / 2 : ℝ) * cBDG ^ 2 * J ω; linarith
  have hyoung_int := (integral_mono_ae (hsqrt.const_mul cBDG)
    ((hS.const_mul _).add (hJ.const_mul _)) hyoung_ae).trans_eq
    (integral_add (hS.const_mul _) (hJ.const_mul _))
  rw [integral_const_mul] at hyoung_int
  have hgS_eq : ∫ ω, gS ω ∂P = (1 / 2 : ℝ) * ∫ ω, S ω ∂P := integral_const_mul _ _
  have hgJ_eq : ∫ ω, gJ ω ∂P = ((1 / 2 : ℝ) * cBDG ^ 2) * ∫ ω, J ω ∂P := integral_const_mul _ _
  have hnonneg_c : 0 ≤ cBDG * ∫ ω, √(S ω * J ω) ∂P :=
    mul_nonneg hc (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
  exact ⟨hsqrt, hZD, by linarith, by linarith⟩

end BDGMaximalAbsorption

/-! ### Two-solution Lipschitz stability and Liu–Röckner locally monotone uniqueness -/

section UniquenessAndStability

variable {V H U Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Global variational monotone $L^2(\Omega; H)$ Lipschitz stability.** If $(A, B)$ satisfies
`ProbabilityTheory.IsVariationalMonotone` with constant $c \in \mathbb{R}$ and $(X_1, Y_1)$,
$(X_2, Y_2)$ satisfy `ProbabilityTheory.SatisfiesTwoSolutionMeanEnergy` on $[a, b]$, then
$\mathbb{E}[\|Y_1(t) - Y_2(t)\|_H^2] \le e^{c(t - a)} \mathbb{E}[\|Y_1(a) - Y_2(a)\|_H^2]$ on
$[a, b]$. -/
theorem integral_norm_sub_sq_le_exp_mul {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {c a b : ℝ}
    {X₁ : ℝ → Ω → V} {Y₁ : ℝ → Ω → H} {X₂ : ℝ → Ω → V} {Y₂ : ℝ → Ω → H}
    (hmono : IsVariationalMonotone ι A B c)
    (henergy : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P ≤
      Real.exp (c * (t - a)) * ∫ ω, ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ∂P := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖Y₁ s ω - Y₂ s ω‖ ^ 2 ∂P
  let G : ℝ → ℝ := fun r ↦ ∫ ω,
    (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
      (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ∂P
  have hle : ∀ᵐ r ∂volume.restrict (Icc a b), G r ≤ c * Φ r + 0 := by
    filter_upwards [henergy.ae_pivot_and_integrable, henergy.ae_integrable_rate] with
      r ⟨hpiv₁, hpiv₂, hdiff_int⟩ hrate_int
    have hpt : (fun ω ↦ 2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
        (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2) ≤ᵐ[P]
          fun ω ↦ c * ‖Y₁ r ω - Y₂ r ω‖ ^ 2 := by
      filter_upwards [hpiv₁, hpiv₂] with ω hω₁ hω₂
      have hm := hmono.two_mul_sub_add_hilbertSchmidtNorm_sq_le (X₁ r ω) (X₂ r ω)
      have hnorm : ‖ι (X₁ r ω - X₂ r ω)‖ = ‖Y₁ r ω - Y₂ r ω‖ := by rw [map_sub, ← hω₁, ← hω₂]
      rwa [hnorm] at hm
    have hint_le := integral_mono_ae hrate_int (hdiff_int.const_mul c) hpt
    rw [integral_const_mul] at hint_le; dsimp [G, Φ]; linarith [hint_le]
  have hdamp := exp_neg_mul_le_add_integral c henergy.integrableOn_rate
    integrableOn_zero (fun s hs ↦ henergy.energy_eq hs) hle ht
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hdamp
  have hmul := mul_le_mul_of_nonneg_left hdamp (Real.exp_pos (c * (t - a))).le
  rwa [← mul_assoc, ← Real.exp_add, show c * (t - a) + -c * (t - a) = 0 by ring,
    Real.exp_zero, one_mul] at hmul

/-- **Uniqueness under global variational monotonicity.** Under the hypotheses of
`ProbabilityTheory.integral_norm_sub_sq_le_exp_mul`, if $Y_1(a) = Y_2(a)$ $P$-a.e. and
$Y_1(t) - Y_2(t) \in L^2(\Omega, P; H)$, then $Y_1(t) = Y_2(t)$ $P$-a.e. -/
theorem ae_eq_of_isVariationalMonotone {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {c a b : ℝ}
    {X₁ : ℝ → Ω → V} {Y₁ : ℝ → Ω → H} {X₂ : ℝ → Ω → V} {Y₂ : ℝ → Ω → H}
    (hmono : IsVariationalMonotone ι A B c)
    (henergy : SatisfiesTwoSolutionMeanEnergy ι A B P a b X₁ Y₁ X₂ Y₂)
    (hinit : Y₁ a =ᵐ[P] Y₂ a) {t : ℝ} (ht : t ∈ Icc a b)
    (hL2 : MemLp (fun ω ↦ Y₁ t ω - Y₂ t ω) 2 P) : Y₁ t =ᵐ[P] Y₂ t := by
  have hstab := integral_norm_sub_sq_le_exp_mul hmono henergy ht
  have hae : (fun ω ↦ ‖Y₁ a ω - Y₂ a ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hinit] with ω hω using by simp [hω]
  rw [integral_congr_ae hae, integral_zero, mul_zero] at hstab
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ ‖Y₁ t ω - Y₂ t ω‖ ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (hL2.integrable_norm_pow (by norm_num))).mp (le_antisymm hstab (integral_nonneg_of_ae hnonneg))
  filter_upwards [hae_zero] with ω (hω : ‖Y₁ t ω - Y₂ t ω‖ ^ 2 = 0)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- **Liu–Röckner pathwise exponentially weighted two-solution expectation bound.** Under
`IsLocallyVariationalMonotone` with $(c, \rho, \eta)$ at $t \in [a, b]$, if $Y_i = \iota \circ X_i$
a.e. on $[a, t]$ and the pathwise exponentially damped difference satisfies the Itô inequality with
$N_t \in L^1(P)$ satisfying $\mathbb{E}[N_t] \le 0$, then
$\mathbb{E}[\exp(-\int_a^t (c + \rho(X_1(r)) + \eta(X_2(r)))\,\mathrm{d}r) \|Y_1(t) - Y_2(t)\|_H^2]
\le \mathbb{E}[\|Y_1(a) - Y_2(a)\|_H^2]$. -/
theorem integral_exp_neg_local_mul_norm_sub_sq_le {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {c a b t : ℝ} {ρ η : V → ℝ}
    {X₁ : ℝ → Ω → V} {Y₁ : ℝ → Ω → H} {X₂ : ℝ → Ω → V} {Y₂ : ℝ → Ω → H} {N : Ω → ℝ}
    (hloc : IsLocallyVariationalMonotone ι A B c ρ η) (ht : t ∈ Icc a b)
    (hpivot : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Icc a t),
      Y₁ r ω = ι (X₁ r ω) ∧ Y₂ r ω = ι (X₂ r ω))
    (hpath : ∀ᵐ ω ∂P,
      Real.exp (-∫ r in a..t, (c + ρ (X₁ r ω) + η (X₂ r ω))) * ‖Y₁ t ω - Y₂ t ω‖ ^ 2 -
          ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ≤
        (∫ r in a..t, Real.exp (-∫ σ in a..r, (c + ρ (X₁ σ ω) + η (X₂ σ ω))) *
          (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
            (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2 -
            (c + ρ (X₁ r ω) + η (X₂ r ω)) * ‖Y₁ r ω - Y₂ r ω‖ ^ 2)) + N ω)
    (hN_int : Integrable N P) (hN_le : ∫ ω, N ω ∂P ≤ 0)
    (ha_int : Integrable (fun ω ↦ ‖Y₁ a ω - Y₂ a ω‖ ^ 2) P)
    (ht_int : Integrable (fun ω ↦ Real.exp (-∫ r in a..t, (c + ρ (X₁ r ω) + η (X₂ r ω))) *
      ‖Y₁ t ω - Y₂ t ω‖ ^ 2) P) :
    ∫ ω, Real.exp (-∫ r in a..t, (c + ρ (X₁ r ω) + η (X₂ r ω))) *
        ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ∂P := by
  let g₀ : Ω → ℝ := fun ω ↦ ‖Y₁ a ω - Y₂ a ω‖ ^ 2
  have hpath_le : (fun ω ↦ Real.exp (-∫ r in a..t, (c + ρ (X₁ r ω) + η (X₂ r ω))) *
      ‖Y₁ t ω - Y₂ t ω‖ ^ 2) ≤ᵐ[P] g₀ + N := by
    filter_upwards [hpivot, hpath] with ω hpivω hpathω
    let fω : ℝ → ℝ := fun r ↦
      Real.exp (-∫ σ in a..r, (c + ρ (X₁ σ ω) + η (X₂ σ ω))) *
        (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
          (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2 -
          (c + ρ (X₁ r ω) + η (X₂ r ω)) * ‖Y₁ r ω - Y₂ r ω‖ ^ 2)
    have hfω_nonpos : fω ≤ᵐ[volume.restrict (Icc a t)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpivω] with r ⟨hY₁r, hY₂r⟩
      have hm := hloc.two_mul_sub_add_hilbertSchmidtNorm_sq_le (X₁ r ω) (X₂ r ω)
      have hnorm : ‖ι (X₁ r ω - X₂ r ω)‖ = ‖Y₁ r ω - Y₂ r ω‖ := by rw [map_sub, ← hY₁r, ← hY₂r]
      rw [hnorm] at hm
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hint_nonpos : ∫ r in a..t, fω r ≤ 0 := by
      by_cases hfi : IntervalIntegrable fω volume a t
      · simpa using intervalIntegral.integral_mono_ae_restrict ht.1 hfi intervalIntegrable_const
          hfω_nonpos
      · rw [intervalIntegral.integral_undef hfi]
    change _ ≤ ‖Y₁ a ω - Y₂ a ω‖ ^ 2 + N ω; linarith [hpathω, hint_nonpos]
  linarith [(integral_mono_ae ht_int (ha_int.add hN_int) hpath_le).trans_eq
    (integral_add ha_int hN_int), hN_le]

/-- **Liu–Röckner pathwise locally monotone uniqueness.** Under the hypotheses of
`ProbabilityTheory.integral_exp_neg_local_mul_norm_sub_sq_le`, if $Y_1(a) = Y_2(a)$ $P$-a.e., then
$Y_1(t) = Y_2(t)$ $P$-a.e., with no deterministic upper bound required on $\rho(X_1)$ or
$\eta(X_2)$. -/
theorem ae_eq_of_isLocallyVariationalMonotone {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {c a b t : ℝ} {ρ η : V → ℝ}
    {X₁ : ℝ → Ω → V} {Y₁ : ℝ → Ω → H} {X₂ : ℝ → Ω → V} {Y₂ : ℝ → Ω → H} {N : Ω → ℝ}
    (hloc : IsLocallyVariationalMonotone ι A B c ρ η) (ht : t ∈ Icc a b)
    (hpivot : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Icc a t),
      Y₁ r ω = ι (X₁ r ω) ∧ Y₂ r ω = ι (X₂ r ω))
    (hpath : ∀ᵐ ω ∂P,
      Real.exp (-∫ r in a..t, (c + ρ (X₁ r ω) + η (X₂ r ω))) * ‖Y₁ t ω - Y₂ t ω‖ ^ 2 -
          ‖Y₁ a ω - Y₂ a ω‖ ^ 2 ≤
        (∫ r in a..t, Real.exp (-∫ σ in a..r, (c + ρ (X₁ σ ω) + η (X₂ σ ω))) *
          (2 * (A (X₁ r ω) - A (X₂ r ω)) (X₁ r ω - X₂ r ω) +
            (B (X₁ r ω) - B (X₂ r ω)).hilbertSchmidtNorm ^ 2 -
            (c + ρ (X₁ r ω) + η (X₂ r ω)) * ‖Y₁ r ω - Y₂ r ω‖ ^ 2)) + N ω)
    (hN_int : Integrable N P) (hN_le : ∫ ω, N ω ∂P ≤ 0)
    (ht_int : Integrable (fun ω ↦ Real.exp (-∫ r in a..t, (c + ρ (X₁ r ω) + η (X₂ r ω))) *
      ‖Y₁ t ω - Y₂ t ω‖ ^ 2) P)
    (hinit : Y₁ a =ᵐ[P] Y₂ a) : Y₁ t =ᵐ[P] Y₂ t := by
  have ha_zero_ae : (fun ω ↦ ‖Y₁ a ω - Y₂ a ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hinit] with ω hω using by simp [hω]
  have hbound := integral_exp_neg_local_mul_norm_sub_sq_le hloc ht hpivot hpath hN_int hN_le
    ((integrable_zero _ _ P).congr ha_zero_ae.symm) ht_int
  rw [integral_congr_ae ha_zero_ae, integral_zero] at hbound
  let W : Ω → ℝ :=
    fun ω ↦ Real.exp (-∫ r in a..t, (c + ρ (X₁ r ω) + η (X₂ r ω))) * ‖Y₁ t ω - Y₂ t ω‖ ^ 2
  have hW_nonneg : 0 ≤ᵐ[P] W :=
    Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hW_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hW_nonneg ht_int).mp
    (le_antisymm hbound (integral_nonneg_of_ae hW_nonneg))
  filter_upwards [hW_ae_zero] with ω (hω : W ω = 0)
  exact (mul_eq_zero.mp hω).elim (fun h ↦ absurd h (Real.exp_ne_zero _)) fun h ↦
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

end UniquenessAndStability

/-! ### Strictly dissipative absorbing balls, stationary moments, and unique invariant laws -/

section DissipativeAndStationary

section AbsorbingAndStationaryMoments

variable {V H U Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Strictly dissipative absorbing-ball envelope.** Under joint variational $p$-coercivity with
strictly dissipative shift $c = -2 \gamma$ ($\gamma > 0$) on a probability space, if $(X, Y)$
satisfies the mean variational Itô energy balance on $[a, b]$, then
$\mathbb{E}[\|Y_t\|_H^2] \le e^{-2\gamma(t - a)} \mathbb{E}[\|Y_a\|_H^2] +
\frac{K}{2\gamma} (1 - e^{-2\gamma(t - a)})$ for every $t \in [a, b]$. -/
theorem integral_norm_sq_le_absorbing_of_neg_two_mul {ι : V →L[ℝ] H}
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p α γ K a b : ℝ}
    {X : ℝ → Ω → V} {Y : ℝ → Ω → H} (hγ : 0 < γ)
    (hcoerc : IsVariationalCoercive ι A B p α (-2 * γ) K)
    (henergy : SatisfiesMeanVariationalEnergy ι A B P a b X Y)
    (hXp_ae : ∀ᵐ r ∂volume.restrict (Icc a b), Integrable (fun ω ↦ ‖X r ω‖ ^ p) P)
    (hXp_int : IntegrableOn (fun r ↦ ∫ ω, ‖X r ω‖ ^ p ∂P) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ ω, ‖Y t ω‖ ^ 2 ∂P ≤ Real.exp (-2 * γ * (t - a)) * (∫ ω, ‖Y a ω‖ ^ 2 ∂P) +
      K / (2 * γ) * (1 - Real.exp (-2 * γ * (t - a))) := by
  have hbound := integral_norm_sq_le_of_isVariationalCoercive hcoerc henergy hXp_ae hXp_int ht
  have h2γ : (2 * γ : ℝ) ≠ 0 := by positivity
  have hneg : ∀ r : ℝ, -(-2 * γ) * (r - a) = (2 * γ) * (r - a) := fun _ ↦ by ring
  simp_rw [hneg] at hbound
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ Real.exp (2 * γ * x)) a, sub_self,
    TauCeti.integral_exp_mul h2γ, mul_zero, Real.exp_zero] at hbound
  have hexp1 : Real.exp (-2 * γ * (t - a)) * Real.exp (2 * γ * (t - a)) = 1 := by
    rw [← Real.exp_add, show -2 * γ * (t - a) + 2 * γ * (t - a) = 0 by ring, Real.exp_zero]
  have hprod : K * Real.exp (-2 * γ * (t - a)) * ((Real.exp (2 * γ * (t - a)) - 1) / (2 * γ)) =
      K / (2 * γ) * (1 - Real.exp (-2 * γ * (t - a))) := by
    calc K * Real.exp (-2 * γ * (t - a)) * ((Real.exp (2 * γ * (t - a)) - 1) / (2 * γ))
        = K / (2 * γ) * (Real.exp (-2 * γ * (t - a)) * Real.exp (2 * γ * (t - a)) -
            Real.exp (-2 * γ * (t - a))) := by ring
      _ = K / (2 * γ) * (1 - Real.exp (-2 * γ * (t - a))) := by rw [hexp1]
  linarith [hbound, hprod]

/-- **Forward invariance of $\{ \mathbb{E}[\|Y\|_H^2] \le K / (2\gamma) \}$.** Under the
hypotheses of `ProbabilityTheory.integral_norm_sq_le_absorbing_of_neg_two_mul`, if
$\mathbb{E}[\|Y_a\|_H^2] \le K / (2\gamma)$, then $\mathbb{E}[\|Y_t\|_H^2] \le K / (2\gamma)$ on
$[a, b]$. -/
theorem integral_norm_sq_le_div_of_le_div {ι : V →L[ℝ] H}
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p α γ K a b : ℝ}
    {X : ℝ → Ω → V} {Y : ℝ → Ω → H} (hγ : 0 < γ)
    (hcoerc : IsVariationalCoercive ι A B p α (-2 * γ) K)
    (henergy : SatisfiesMeanVariationalEnergy ι A B P a b X Y)
    (hXp_ae : ∀ᵐ r ∂volume.restrict (Icc a b), Integrable (fun ω ↦ ‖X r ω‖ ^ p) P)
    (hXp_int : IntegrableOn (fun r ↦ ∫ ω, ‖X r ω‖ ^ p ∂P) (Icc a b))
    (ha_le : ∫ ω, ‖Y a ω‖ ^ 2 ∂P ≤ K / (2 * γ)) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ ω, ‖Y t ω‖ ^ 2 ∂P ≤ K / (2 * γ) := by
  have habs := integral_norm_sq_le_absorbing_of_neg_two_mul hγ hcoerc henergy hXp_ae hXp_int ht
  linarith [habs, mul_le_mul_of_nonneg_left ha_le (Real.exp_pos (-2 * γ * (t - a))).le]

/-- **Stationary endpoint $H$-second-moment bound.** On a nondegenerate horizon $a < b$ with
$\gamma > 0$, if $\mathbb{E}[\|Y_b\|_H^2] = \mathbb{E}[\|Y_a\|_H^2]$, then
$\mathbb{E}[\|Y_a\|_H^2] \le K / (2\gamma)$. -/
theorem integral_norm_sq_le_div_of_stationary {ι : V →L[ℝ] H}
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p α γ K a b : ℝ}
    {X : ℝ → Ω → V} {Y : ℝ → Ω → H} (hγ : 0 < γ) (hab : a < b)
    (hcoerc : IsVariationalCoercive ι A B p α (-2 * γ) K)
    (henergy : SatisfiesMeanVariationalEnergy ι A B P a b X Y)
    (hXp_ae : ∀ᵐ r ∂volume.restrict (Icc a b), Integrable (fun ω ↦ ‖X r ω‖ ^ p) P)
    (hXp_int : IntegrableOn (fun r ↦ ∫ ω, ‖X r ω‖ ^ p ∂P) (Icc a b))
    (hstat : ∫ ω, ‖Y b ω‖ ^ 2 ∂P = ∫ ω, ‖Y a ω‖ ^ 2 ∂P) :
    ∫ ω, ‖Y a ω‖ ^ 2 ∂P ≤ K / (2 * γ) := by
  have habs := integral_norm_sq_le_absorbing_of_neg_two_mul hγ hcoerc henergy hXp_ae hXp_int
    ⟨hab.le, le_rfl⟩
  rw [hstat] at habs
  exact le_of_mul_le_mul_left (by linarith [habs] :
    (1 - Real.exp (-2 * γ * (b - a))) * (∫ ω, ‖Y a ω‖ ^ 2 ∂P) ≤
      (1 - Real.exp (-2 * γ * (b - a))) * (K / (2 * γ)))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))

/-- **Joint stationary $H + V$ moment bound.** On a nondegenerate horizon $a < b$ with $\gamma > 0$,
if $\mathbb{E}[\|Y_b\|_H^2] = \mathbb{E}[\|Y_a\|_H^2] = M_H$ and
$\mathbb{E}[\|X_r\|_V^p] = M_V$ for almost every $r \in [a, b]$, then
$2 \gamma M_H + \alpha M_V \le K$. -/
theorem two_mul_stationary_add_coercive_le {ι : V →L[ℝ] H}
    {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)} {p α γ K a b MH MV : ℝ}
    {X : ℝ → Ω → V} {Y : ℝ → Ω → H} (hγ : 0 < γ) (hab : a < b)
    (hcoerc : IsVariationalCoercive ι A B p α (-2 * γ) K)
    (henergy : SatisfiesMeanVariationalEnergy ι A B P a b X Y)
    (hXp_ae : ∀ᵐ r ∂volume.restrict (Icc a b), Integrable (fun ω ↦ ‖X r ω‖ ^ p) P)
    (hYa : ∫ ω, ‖Y a ω‖ ^ 2 ∂P = MH) (hYb : ∫ ω, ‖Y b ω‖ ^ 2 ∂P = MH)
    (hXV : ∀ᵐ r ∂volume.restrict (Icc a b), ∫ ω, ‖X r ω‖ ^ p ∂P = MV) :
    2 * γ * MH + α * MV ≤ K := by
  have hXV_eq : (fun _ : ℝ ↦ MV) =ᵐ[volume.restrict (Icc a b)] fun r ↦ ∫ ω, ‖X r ω‖ ^ p ∂P := by
    filter_upwards [hXV] with _ hr using hr.symm
  have hjoint := exp_neg_mul_integral_norm_sq_add_coercive_le hcoerc henergy hXp_ae
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun_ae hXV_eq) ⟨hab.le, le_rfl⟩
  rw [hYa, hYb] at hjoint
  have hneg : ∀ r : ℝ, -(-2 * γ) * (r - a) = (2 * γ) * (r - a) := fun _ ↦ by ring
  simp_rw [hneg] at hjoint
  have hXV_Ioc : ∀ᵐ r ∂volume.restrict (Ioc a b),
      Real.exp ((2 * γ) * (r - a)) * (∫ ω, ‖X r ω‖ ^ p ∂P) = Real.exp ((2 * γ) * (r - a)) * MV := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hXV] with _ hr
    rw [hr]
  have hcongr : (∫ r in a..b, Real.exp ((2 * γ) * (r - a)) * (∫ ω, ‖X r ω‖ ^ p ∂P)) =
      MV * ∫ r in a..b, Real.exp ((2 * γ) * (r - a)) := by
    rw [intervalIntegral.integral_of_le hab.le, integral_congr_ae hXV_Ioc,
      ← intervalIntegral.integral_of_le hab.le]; simp_rw [mul_comm _ MV]
    exact intervalIntegral.integral_const_mul MV _
  have h2γ : (2 * γ : ℝ) ≠ 0 := by positivity
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun x ↦ Real.exp (2 * γ * x)) a, sub_self,
    TauCeti.integral_exp_mul h2γ, mul_zero, Real.exp_zero] at hjoint
  let W : ℝ := (Real.exp ((2 * γ) * (b - a)) - 1) / (2 * γ)
  have hW_pos : 0 < W :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))) (by positivity)
  have hexp_eq : Real.exp ((2 * γ) * (b - a)) = 1 + 2 * γ * W := by
    dsimp [W]; field_simp [h2γ]; ring
  change Real.exp ((2 * γ) * (b - a)) * MH + α * (MV * W) ≤ MH + K * W at hjoint
  rw [hexp_eq] at hjoint
  exact le_of_mul_le_mul_left (by linarith : W * (2 * γ * MH + α * MV) ≤ W * K) hW_pos

/-- **Stationary coercive $V$-moment bound $\alpha M_V \le K$.** Under the hypotheses of
`ProbabilityTheory.two_mul_stationary_add_coercive_le`, $\alpha M_V \le K$. -/
theorem stationary_coercive_le {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {B : V → (U →L[ℝ] H)}
    {p α γ K a b MH MV : ℝ} {X : ℝ → Ω → V} {Y : ℝ → Ω → H} (hγ : 0 < γ) (hab : a < b)
    (hcoerc : IsVariationalCoercive ι A B p α (-2 * γ) K)
    (henergy : SatisfiesMeanVariationalEnergy ι A B P a b X Y)
    (hXp_ae : ∀ᵐ r ∂volume.restrict (Icc a b), Integrable (fun ω ↦ ‖X r ω‖ ^ p) P)
    (hYa : ∫ ω, ‖Y a ω‖ ^ 2 ∂P = MH) (hYb : ∫ ω, ‖Y b ω‖ ^ 2 ∂P = MH)
    (hXV : ∀ᵐ r ∂volume.restrict (Icc a b), ∫ ω, ‖X r ω‖ ^ p ∂P = MV) : α * MV ≤ K := by
  nlinarith [two_mul_stationary_add_coercive_le hγ hab hcoerc henergy hXp_ae hYa hYb hXV,
    show 0 ≤ MH from hYa ▸ integral_nonneg fun _ ↦ sq_nonneg _]

end AbsorbingAndStationaryMoments

section SynchronousCouplingUniqueness

/-- **Uniqueness of synchronously coupled invariant laws.** If
$\mathbb{E}[\|Y_1(t) - Y_2(t)\|_H^2] \le e^{-2\gamma t} \mathbb{E}[\|Y_1(0) - Y_2(0)\|_H^2]$ for
$t \ge 0$ ($\gamma > 0$), $Y_1(0) - Y_2(0) \in L^2(P)$, and the difference second moment is
stationary at $T > 0$, then $Y_1(0) = Y_2(0)$ $P$-a.e. and their pushforward laws coincide. -/
theorem ae_eq_zero_and_map_eq_of_synchronous_contraction {H Ω : Type*}
    [NormedAddCommGroup H] [MeasurableSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y₁ Y₂ : ℝ → Ω → H} {γ T : ℝ}
    (hγ : 0 < γ) (hT : 0 < T)
    (hcontr : ∀ t : ℝ, 0 ≤ t →
      ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P ≤ Real.exp (-2 * γ * t) * ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂P)
    (hL2 : MemLp (fun ω ↦ Y₁ 0 ω - Y₂ 0 ω) 2 P)
    (hstat : ∫ ω, ‖Y₁ T ω - Y₂ T ω‖ ^ 2 ∂P = ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂P) :
    (Y₁ 0 =ᵐ[P] Y₂ 0) ∧ Measure.map (Y₁ 0) P = Measure.map (Y₂ 0) P := by
  let D₀ : ℝ := ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂P
  have hT_le := hcontr T hT.le
  rw [hstat] at hT_le
  have hD₀_nonpos : D₀ ≤ 0 := le_of_mul_le_mul_left
    (by dsimp [D₀]; linarith [hT_le] : (1 - Real.exp (-2 * γ * T)) * D₀ ≤
      (1 - Real.exp (-2 * γ * T)) * 0)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hae_sq := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (hL2.integrable_norm_pow (by norm_num))).mp
    (le_antisymm hD₀_nonpos (integral_nonneg_of_ae hnonneg))
  have hae : Y₁ 0 =ᵐ[P] Y₂ 0 := by
    filter_upwards [hae_sq] with ω (hω : ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 = 0)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  exact ⟨hae, Measure.map_congr hae⟩

end SynchronousCouplingUniqueness

/-! ### Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

private lemma satisfiesMeanVariationalEnergy_exp_single (γ : ℝ) :
    SatisfiesMeanVariationalEnergy (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun v ↦ innerSL ℝ ((-γ) • v))
      (0 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (Measure.dirac (0 : ℝ)) 0 1
      (fun t _ ↦ Real.exp (-γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (fun t _ ↦ Real.exp (-γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have hnorm_e : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hnorm_sq (t : ℝ) :
      ‖Real.exp (-γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 =
        Real.exp (-2 * γ * t) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hnorm_e, mul_one,
      ← Real.exp_natCast_mul]; congr 1; ring
  have hpair (t : ℝ) :
      2 * (innerSL ℝ ((-γ) • (Real.exp (-γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
          (Real.exp (-γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hilbertSchmidtNorm ^ 2 =
        (-2 * γ) * Real.exp (-2 * γ * t) := by
    simp only [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.hilbertSchmidtNorm_zero, hnorm_sq]; ring
  refine ⟨zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun _ ↦ ⟨Eventually.of_forall fun _ ↦ rfl, integrable_const _⟩
  · refine (Continuous.continuousOn (by fun_prop : Continuous fun t ↦ Real.exp (-2 * γ * t))).congr
      fun t _ ↦ by rw [integral_dirac]; exact hnorm_sq t
  · refine (Continuous.integrableOn_Icc
      (by fun_prop : Continuous fun r ↦ (-2 * γ) * Real.exp (-2 * γ * r))).congr_fun
      (fun r _ ↦ by rw [integral_dirac]; dsimp only [Pi.zero_apply]; exact (hpair r).symm)
      measurableSet_Icc
  · exact Eventually.of_forall fun _ ↦ integrable_const _
  · intro t _
    rw [integral_dirac, integral_dirac]; dsimp only [Pi.zero_apply]
    have hcongr :
        (∫ r in (0 : ℝ)..t,
          (∫ ω, (2 * (innerSL ℝ ((-γ) •
                (Real.exp (-γ * r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
              (Real.exp (-γ * r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
            (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hilbertSchmidtNorm ^ 2)
              ∂Measure.dirac (0 : ℝ))) =
          ∫ r in (0 : ℝ)..t, (-2 * γ) * Real.exp (-2 * γ * r) :=
      intervalIntegral.integral_congr fun r _ ↦ by rw [integral_dirac, hpair]
    rw [hnorm_sq, hnorm_sq, mul_zero, Real.exp_zero, hcongr]
    rcases eq_or_ne γ 0 with rfl | hγ
    · simp
    · have h2γ : (-2 * γ : ℝ) ≠ 0 := fun h0 ↦ hγ (by linarith)
      rw [intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul h2γ,
        mul_div_cancel₀ _ h2γ, mul_zero, Real.exp_zero]; ring

/-- **Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)`**: for $\gamma > 0$, the linear
damped drift $v \mapsto -\gamma v$ with zero diffusion satisfies `IsVariationalCoercive` with
$(2, \gamma, -\gamma, 0)$ and admits a trajectory on $[0, 1]$ under `Measure.dirac (0 : ℝ)` with
`SatisfiesMeanVariationalEnergy` and $\mathbb{E}[\|Y_1\|^2] < \mathbb{E}[\|Y_0\|^2] = 1$. -/
theorem exists_satisfiesMeanVariationalEnergy_damped_euclideanFinTwo {γ : ℝ} (hγ : 0 < γ) :
    IsVariationalCoercive (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun v ↦ innerSL ℝ ((-γ) • v))
      (0 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      2 γ (-γ) 0 ∧
    ∃ X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      SatisfiesMeanVariationalEnergy (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun v ↦ innerSL ℝ ((-γ) • v))
        (0 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        (Measure.dirac (0 : ℝ)) 0 1 X Y ∧
      (∫ ω, ‖Y 0 ω‖ ^ 2 ∂(Measure.dirac (0 : ℝ)) = 1) ∧
      (∫ ω, ‖Y 1 ω‖ ^ 2 ∂(Measure.dirac (0 : ℝ)) < 1) := by
  have hnorm_e : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  refine ⟨⟨by norm_num, hγ, fun _ ↦ by simp, fun v ↦ ?_⟩,
    fun t _ ↦ Real.exp (-γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    fun t _ ↦ Real.exp (-γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    satisfiesMeanVariationalEnergy_exp_single γ,
    by rw [integral_dirac]; simp [hnorm_e], ?_⟩
  · simp only [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Pi.zero_apply, ContinuousLinearMap.hilbertSchmidtNorm_zero, ContinuousLinearMap.id_apply,
      Real.rpow_two]; linarith
  · rw [integral_dirac, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hnorm_e, mul_one]
    nlinarith [Real.exp_lt_one_iff.mpr (by linarith : -γ * 1 < 0), Real.exp_pos (-γ * 1)]

/-- **Nontrivial negative witness on `EuclideanSpace ℝ (Fin 2)`**: for $\gamma \ne 0$, there exists
a constant nonzero trajectory $(X, Y)$ with $Y = X$ and $\mathbb{E}[\|Y_0\|^2] = 1$ violating
`ProbabilityTheory.SatisfiesMeanVariationalEnergy` on $[0, 1]$ for $v \mapsto -\gamma v$. -/
theorem exists_not_satisfiesMeanVariationalEnergy_euclideanFinTwo {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ω, Y t ω = X t ω) ∧ (∫ ω, ‖Y 0 ω‖ ^ 2 ∂(Measure.dirac (0 : ℝ)) = 1) ∧
      ¬ SatisfiesMeanVariationalEnergy (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (fun v ↦ innerSL ℝ ((-γ) • v))
          (0 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
          (Measure.dirac (0 : ℝ)) 0 1 X Y := by
  have hnorm_e : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  refine ⟨fun _ _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    fun _ _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun _ _ ↦ rfl,
    by rw [integral_dirac, hnorm_e, one_pow], fun h ↦ ?_⟩
  have h1 := h.energy_eq (t := 1) ⟨zero_le_one, le_rfl⟩
  simp only [integral_dirac, hnorm_e, one_pow, Pi.zero_apply, innerSL_apply_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq, ContinuousLinearMap.hilbertSchmidtNorm_zero,
    intervalIntegral.integral_const, sub_zero, one_smul] at h1
  exact hγ (by linarith)

/-- **Sharp necessity of strict dissipativity ($\gamma > 0$) on `EuclideanSpace ℝ (Fin 2)`**: for
the unstable linear drift $v \mapsto \gamma v$ ($\gamma > 0$), there exists $(X, Y)$ satisfying
`ProbabilityTheory.SatisfiesMeanVariationalEnergy` on $[0, 1]$ under `Measure.dirac (0 : ℝ)` with
$\mathbb{E}[\|Y_0\|^2] = 1 < \mathbb{E}[\|Y_1\|^2]$. -/
theorem exists_not_absorbing_bound_of_pos_drift_euclideanFinTwo {γ : ℝ} (hγ : 0 < γ) :
    ∃ X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      SatisfiesMeanVariationalEnergy (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun v ↦ innerSL ℝ (γ • v))
        (0 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        (Measure.dirac (0 : ℝ)) 0 1 X Y ∧
      (∫ ω, ‖Y 0 ω‖ ^ 2 ∂(Measure.dirac (0 : ℝ)) = 1) ∧
      1 < ∫ ω, ‖Y 1 ω‖ ^ 2 ∂(Measure.dirac (0 : ℝ)) := by
  have hnorm_e : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  refine ⟨fun t _ ↦ Real.exp (γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    fun t _ ↦ Real.exp (γ * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    by simpa [neg_neg] using satisfiesMeanVariationalEnergy_exp_single (-γ),
    by rw [integral_dirac]; simp [hnorm_e], ?_⟩
  rw [integral_dirac, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hnorm_e, mul_one]
  nlinarith [Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < γ * 1)]

end EuclideanFinTwoWitnesses

end DissipativeAndStationary

end ProbabilityTheory
