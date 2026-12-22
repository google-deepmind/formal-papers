module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential Memory Kernels and Weighted Past-History Hilbert Spaces

This module defines exponential viscoelastic memory kernels and the Dafermos weighted
past-history Hilbert space $L^2_g(\mathbb{R}^+; H)$ over an arbitrary complex Hilbert space $H$:

1. **Exponential memory kernels (`MeasureTheory.IsExponentialMemoryKernel`)**: nonnegativity,
   continuity on $[0, \infty)$, $L^1(0, \infty)$ integrability, $C^1$ decay
   $g'(s) \le -\kappa_1 g(s)$ on $(0, \infty)$, antitonicity, exponential domination
   $g(s) \le g(0) e^{-\kappa_1 s}$, $g(s) \to 0$ as $s \to \infty$, $g' \in L^1(0, \infty)$, and
   $\int_0^\infty (-g'(s))\,\mathrm{d}s = g(0)$.
2. **Weighted measure and Hilbert space (`MeasureTheory.pastHistoryMeasure`,
   `MeasureTheory.PastHistorySpace`)**: finiteness of $\mu_g = (g\,\mathrm{d}s)\llcorner(0,\infty)$
   for $g \in L^1(0, \infty)$, automatic Hilbert completeness of $L^2_g(\mathbb{R}^+; H)$, and
   weighted Lebesgue integral identities for the squared norm and inner product.
3. **Memory integral and constant embedding (`MeasureTheory.pastHistoryIntegralCLM`,
   `MeasureTheory.pastHistoryConstCLM`)**: boundedness of
   $\eta \mapsto \int_0^\infty g(s)\eta(s)\,\mathrm{d}s$, exact norm of the constant embedding
   $v \mapsto (s \mapsto v)$, and their Hilbert adjointness identities.
4. **Positive and degenerate witnesses**: explicit scaled exponential kernels
   $\alpha e^{-\kappa_1 s}$ ($\alpha, \kappa_1 > 0$) yielding nontrivial spaces, contrasted with the
   degenerate zero kernel $g \equiv 0$ yielding a subsingleton past-history space.

## Main declarations

- `MeasureTheory.IsExponentialMemoryKernel`, `MeasureTheory.isExponentialMemoryKernel_def`,
  `MeasureTheory.isExponentialMemoryKernel_iff`
- `MeasureTheory.pastHistoryMeasure`, `MeasureTheory.PastHistorySpace`,
  `MeasureTheory.isFiniteMeasure_pastHistoryMeasure`,
  `MeasureTheory.norm_sq_eq_integral_pastHistorySpace`,
  `MeasureTheory.inner_eq_integral_pastHistorySpace`
- `MeasureTheory.pastHistoryConstCLM`, `MeasureTheory.norm_pastHistoryConstCLM_apply`,
  `MeasureTheory.pastHistoryIntegralCLM`, `MeasureTheory.pastHistoryIntegralCLM_apply`,
  `MeasureTheory.norm_pastHistoryIntegralCLM_apply_le`,
  `MeasureTheory.inner_pastHistoryConstCLM_left`,
  `MeasureTheory.inner_pastHistoryConstCLM_right`
- `MeasureTheory.expMemoryKernel_isExponentialMemoryKernel`,
  `MeasureTheory.pastHistoryConstCLM_expMemoryKernel_ne_zero`,
  `MeasureTheory.zero_isExponentialMemoryKernel`,
  `MeasureTheory.subsingleton_pastHistorySpace_zero`

## References

* Jun Zhou, Jiamin He, *Well-posedness and Stability of Thermoelastic Suspension Bridges with
  Cattaneo Heat Conduction: The Role of Viscoelastic Memory*, arXiv:2606.12786 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Exponential Memory Kernel Predicate and Decay Properties -/

section ExponentialMemoryKernel

/-- Predicate characterizing an exponential viscoelastic memory kernel `g : ℝ → ℝ` with
derivative `g'` on `(0, ∞)` and exponential decay rate `κ₁ > 0`: `g` is continuous and
nonnegative on `[0, ∞)`, integrable on `(0, ∞)`, continuously differentiable on `(0, ∞)` with
derivative `g'`, and satisfies the differential inequality `g' s ≤ -κ₁ * g s` on `(0, ∞)`. -/
def IsExponentialMemoryKernel (g g' : ℝ → ℝ) (κ₁ : ℝ) : Prop :=
  0 < κ₁ ∧ ContinuousOn g (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ g s) ∧ IntegrableOn g (Ioi 0) volume ∧
    (∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s) ∧ ContinuousOn g' (Ioi 0) ∧
    (∀ s ∈ Ioi (0 : ℝ), g' s ≤ -κ₁ * g s)

/-- Definitional equality for `MeasureTheory.IsExponentialMemoryKernel`. -/
theorem isExponentialMemoryKernel_def (g g' : ℝ → ℝ) (κ₁ : ℝ) :
    IsExponentialMemoryKernel g g' κ₁ =
      (0 < κ₁ ∧ ContinuousOn g (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ g s) ∧ IntegrableOn g (Ioi 0) volume ∧
        (∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s) ∧ ContinuousOn g' (Ioi 0) ∧
        (∀ s ∈ Ioi (0 : ℝ), g' s ≤ -κ₁ * g s)) := by
  rfl

/-- Characterization of `MeasureTheory.IsExponentialMemoryKernel`. -/
@[simp, grind =]
theorem isExponentialMemoryKernel_iff {g g' : ℝ → ℝ} {κ₁ : ℝ} :
    IsExponentialMemoryKernel g g' κ₁ ↔
      0 < κ₁ ∧ ContinuousOn g (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ g s) ∧ IntegrableOn g (Ioi 0) volume ∧
        (∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s) ∧ ContinuousOn g' (Ioi 0) ∧
        (∀ s ∈ Ioi (0 : ℝ), g' s ≤ -κ₁ * g s) :=
  Iff.rfl

namespace IsExponentialMemoryKernel

variable {g g' : ℝ → ℝ} {κ₁ : ℝ}

/-- Strict positivity of the exponential decay rate `κ₁`. -/
theorem decayRate_pos (hg : IsExponentialMemoryKernel g g' κ₁) : 0 < κ₁ := hg.1

/-- Continuity of `g` on `[0, ∞)`. -/
theorem continuousOn (hg : IsExponentialMemoryKernel g g' κ₁) : ContinuousOn g (Ici 0) := hg.2.1

/-- Nonnegativity of `g` on `[0, ∞)`. -/
theorem nonneg (hg : IsExponentialMemoryKernel g g' κ₁) : ∀ s ≥ 0, 0 ≤ g s := hg.2.2.1

/-- Integrability of `g` on `(0, ∞)`. -/
theorem integrableOn (hg : IsExponentialMemoryKernel g g' κ₁) : IntegrableOn g (Ioi 0) volume :=
  hg.2.2.2.1

/-- Classical differentiability `HasDerivAt g (g' s) s` on `(0, ∞)`. -/
theorem hasDerivAt (hg : IsExponentialMemoryKernel g g' κ₁) :
    ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (g' s) s :=
  hg.2.2.2.2.1

/-- Continuity of the derivative `g'` on `(0, ∞)`. -/
theorem continuousOn_deriv (hg : IsExponentialMemoryKernel g g' κ₁) : ContinuousOn g' (Ioi 0) :=
  hg.2.2.2.2.2.1

/-- Differential decay inequality `g' s ≤ -κ₁ * g s` on `(0, ∞)`. -/
theorem deriv_le (hg : IsExponentialMemoryKernel g g' κ₁) :
    ∀ s ∈ Ioi (0 : ℝ), g' s ≤ -κ₁ * g s :=
  hg.2.2.2.2.2.2

/-- Nonpositivity of `g'` on `(0, ∞)`. -/
theorem deriv_nonpos (hg : IsExponentialMemoryKernel g g' κ₁) {s : ℝ} (hs : s ∈ Ioi (0 : ℝ)) :
    g' s ≤ 0 :=
  (hg.deriv_le s hs).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.decayRate_pos.le)
    (hg.nonneg s hs.out.le))

/-- Almost-everywhere strong measurability of `g` on `(0, ∞)`. -/
theorem aestronglyMeasurable_Ioi (hg : IsExponentialMemoryKernel g g' κ₁) :
    AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
  hg.integrableOn.aestronglyMeasurable

/-- Almost-everywhere nonnegativity of `g` on `(0, ∞)`. -/
theorem ae_nonneg_Ioi (hg : IsExponentialMemoryKernel g g' κ₁) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] g :=
  (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hg.nonneg s (mem_Ioi.mp hs).le

/-- Monotonicity: `g` is antitone on `[0, ∞)`. -/
theorem antitoneOn (hg : IsExponentialMemoryKernel g g' κ₁) : AntitoneOn g (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ici (0 : ℝ)) hg.continuousOn
    ?_ ?_
  · exact fun s hs ↦ (hg.hasDerivAt s (by simpa [interior_Ici] using hs)).hasDerivWithinAt
  · intro s hs
    exact hg.deriv_nonpos (by simpa [interior_Ici] using hs)

/-- Pointwise exponential domination `g s ≤ g 0 * Real.exp (-κ₁ * s)` for all `s ≥ 0`. -/
theorem le_mul_exp (hg : IsExponentialMemoryKernel g g' κ₁) {s : ℝ} (hs : 0 ≤ s) :
    g s ≤ g 0 * Real.exp (-κ₁ * s) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (κ₁ * t) * g t
  let h' : ℝ → ℝ := fun t ↦ Real.exp (κ₁ * t) * κ₁ * g t + Real.exp (κ₁ * t) * g' t
  have h_cont : ContinuousOn h (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hg.continuousOn
  have h_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (κ₁ * u)) (Real.exp (κ₁ * t) * κ₁) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul κ₁).exp
    exact hexp.mul (hg.hasDerivAt t ht)
  have h_anti : AntitoneOn h (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Ici (0 : ℝ)) h_cont ?_ ?_
    · exact fun t ht ↦ (h_deriv t (by simpa [interior_Ici] using ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioi (0 : ℝ) := by simpa [interior_Ici] using ht
      have h_le : κ₁ * g t + g' t ≤ 0 := by linarith [hg.deriv_le t ht']
      calc
        h' t = Real.exp (κ₁ * t) * (κ₁ * g t + g' t) := by dsimp [h']; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h_le
  have h_le_zero : h s ≤ h 0 := h_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  calc
    g s = Real.exp (-κ₁ * s) * h s := by
      simp only [h, ← mul_assoc, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-κ₁ * s) * h 0 := mul_le_mul_of_nonneg_left h_le_zero (Real.exp_pos _).le
    _ = g 0 * Real.exp (-κ₁ * s) := by simp [h, mul_comm]

/-- Asymptotic decay `g s → 0` as `s → ∞`. -/
theorem tendsto_zero (hg : IsExponentialMemoryKernel g g' κ₁) : Tendsto g atTop (𝓝 0) := by
  have hexp_tend : Tendsto (fun s : ℝ ↦ g 0 * Real.exp (-κ₁ * s)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun s : ℝ ↦ -κ₁ * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hg.decayRate_pos) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hmul).const_mul (g 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs using hg.nonneg s hs
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs using hg.le_mul_exp hs

/-- Integrability of the kernel derivative `g'` on `(0, ∞)`. -/
theorem integrableOn_deriv (hg : IsExponentialMemoryKernel g g' κ₁) :
    IntegrableOn g' (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonpos (hg.continuousOn 0 self_mem_Ici) hg.hasDerivAt
    (fun _ hs ↦ hg.deriv_nonpos hs) hg.tendsto_zero

/-- Integrability of `-g'` on `(0, ∞)`. -/
theorem integrableOn_neg_deriv (hg : IsExponentialMemoryKernel g g' κ₁) :
    IntegrableOn (fun s ↦ -g' s) (Ioi 0) volume :=
  hg.integrableOn_deriv.neg

/-- Exact total dissipation mass identity `∫ s in Ioi 0, (-g' s) = g 0`. -/
theorem integral_Ioi_neg_deriv (hg : IsExponentialMemoryKernel g g' κ₁) :
    ∫ s in Ioi (0 : ℝ), (-g' s) = g 0 := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonpos (hg.continuousOn 0 self_mem_Ici) hg.hasDerivAt
    (fun _ hs ↦ hg.deriv_nonpos hs) hg.tendsto_zero
  rw [integral_neg, hint, zero_sub, neg_neg]

end IsExponentialMemoryKernel

end ExponentialMemoryKernel

/-! ### 2. Weighted Measure and Past-History Hilbert Space -/

section WeightedMeasureAndSpace

/-- Weighted past-history Borel measure
`(volume.withDensity (fun s ↦ ENNReal.ofReal (g s))).restrict (Set.Ioi 0)` on `ℝ`. -/
def pastHistoryMeasure (g : ℝ → ℝ) : Measure ℝ :=
  (volume.withDensity (fun s ↦ ENNReal.ofReal (g s))).restrict (Ioi 0)

/-- Definitional equality for `MeasureTheory.pastHistoryMeasure`. -/
theorem pastHistoryMeasure_def (g : ℝ → ℝ) :
    pastHistoryMeasure g = (volume.withDensity (fun s ↦ ENNReal.ofReal (g s))).restrict (Ioi 0) :=
  by rfl

/-- Rewrite `pastHistoryMeasure g` as a density measure over `volume.restrict (Ioi 0)`. -/
theorem pastHistoryMeasure_eq_restrict_withDensity (g : ℝ → ℝ) :
    pastHistoryMeasure g = (volume.restrict (Ioi 0)).withDensity (fun s ↦ ENNReal.ofReal (g s)) :=
  by rw [pastHistoryMeasure_def, restrict_withDensity measurableSet_Ioi]

/-- The zero kernel induces the zero past-history measure. -/
@[simp]
theorem pastHistoryMeasure_zero : pastHistoryMeasure (0 : ℝ → ℝ) = 0 := by
  simp [pastHistoryMeasure_def]

/-- Weighted past-history Hilbert space $L^2_g(\mathbb{R}^+; H)$ modeled as
`Lp H 2 (pastHistoryMeasure g)`. -/
abbrev PastHistorySpace (g : ℝ → ℝ) (H : Type*) [NormedAddCommGroup H] :=
  Lp H 2 (pastHistoryMeasure g)

/-- Finiteness of `pastHistoryMeasure g` whenever `g` is integrable on `(0, ∞)`. -/
theorem isFiniteMeasure_pastHistoryMeasure {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0) volume) :
    IsFiniteMeasure (pastHistoryMeasure g) := by
  refine ⟨?_⟩
  rw [pastHistoryMeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    withDensity_apply _ measurableSet_Ioi]
  refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hg_int.hasFiniteIntegral
  exact (ENNReal.ofReal_le_ofReal (Real.le_norm_self (g s))).trans (by simp [eNorm_eq_nnNorm])

/-- Total measure of `pastHistoryMeasure g` when `g` is nonnegative and integrable on `(0, ∞)`. -/
theorem pastHistoryMeasure_univ {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) :
    pastHistoryMeasure g univ = ENNReal.ofReal (∫ s in Ioi (0 : ℝ), g s) := by
  rw [pastHistoryMeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    withDensity_apply _ measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]

/-- Real total measure `(pastHistoryMeasure g).real univ = ∫ s in Ioi 0, g s`. -/
theorem pastHistoryMeasure_real_univ {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) :
    (pastHistoryMeasure g).real univ = ∫ s in Ioi (0 : ℝ), g s := by
  rw [Measure.real_def, pastHistoryMeasure_univ hg_int hg_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]

/-- Equivalence between integrability wrt `pastHistoryMeasure g` and weighted integrability on
`(0, ∞)` wrt `volume`. -/
theorem integrable_pastHistoryMeasure_iff {g : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) {F : ℝ → E} :
    Integrable F (pastHistoryMeasure g) ↔ IntegrableOn (fun s ↦ g s • F s) (Ioi 0) volume := by
  rw [pastHistoryMeasure_eq_restrict_withDensity,
    integrable_withDensity_iff_integrable_smul₀' hg_meas.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (hg_nn.mono fun s hs ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hs]

/-- Integral reduction from `pastHistoryMeasure g` to `volume.restrict (Ioi 0)`. -/
theorem integral_pastHistoryMeasure_eq {g : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (F : ℝ → E) :
    ∫ s, F s ∂(pastHistoryMeasure g) = ∫ s in Ioi (0 : ℝ), g s • F s := by
  rw [pastHistoryMeasure_eq_restrict_withDensity,
    integral_withDensity_eq_integral_toReal_smul₀ hg_meas.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hg_nn.mono fun s hs ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hs]

/-- Almost-everywhere property transfer from `pastHistoryMeasure g` to `{s > 0 | 0 < g s}`. -/
theorem ae_imp_of_ae_pastHistoryMeasure {g : ℝ → ℝ} {p : ℝ → Prop}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hp : ∀ᵐ s ∂pastHistoryMeasure g, p s) :
    ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < g s → p s := by
  rw [pastHistoryMeasure_eq_restrict_withDensity,
    ae_withDensity_iff' hg_meas.aemeasurable.ennreal_ofReal] at hp
  filter_upwards [hp] with s hs hgs
  exact hs (by simp [hgs])

/-- Almost-everywhere equality transfer from `pastHistoryMeasure g` to `{s > 0 | g s ≠ 0}`. -/
theorem ae_eq_of_ae_pastHistoryMeasure {g : ℝ → ℝ} {E : Type*} {f₁ f₂ : ℝ → E}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hf : f₁ =ᵐ[pastHistoryMeasure g] f₂) :
    ∀ᵐ s ∂volume.restrict (Ioi 0), g s ≠ 0 → f₁ s = f₂ s := by
  filter_upwards [ae_imp_of_ae_pastHistoryMeasure hg_meas hf, hg_nn] with s hs hnn hne
  exact hs (lt_of_le_of_ne hnn hne.symm)

/-- Absolute continuity `pastHistoryMeasure g ≪ volume`. -/
theorem pastHistoryMeasure_absolutelyContinuous_volume (g : ℝ → ℝ) :
    pastHistoryMeasure g ≪ volume := by
  rw [pastHistoryMeasure_def]
  exact (Measure.restrict_le_self.absolutelyContinuous).trans
    (withDensity_absolutelyContinuous _ _)

section InnerAndNorm

variable {g : ℝ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Integrability of `(g s : ℂ) * ⟪η₁ s, η₂ s⟫_ℂ` on `(0, ∞)` for
`η₁, η₂ : PastHistorySpace g H`. -/
theorem integrableOn_mul_inner_pastHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η₁ η₂ : PastHistorySpace g H) :
    IntegrableOn (fun s ↦ (g s : ℂ) * ⟪η₁ s, η₂ s⟫_ℂ) (Ioi 0) volume := by
  have hint : Integrable (fun s ↦ ⟪η₁ s, η₂ s⟫_ℂ) (pastHistoryMeasure g) :=
    L2.integrable_inner η₁ η₂
  rw [integrable_pastHistoryMeasure_iff hg_meas hg_nn] at hint
  simpa only [Complex.real_smul] using hint

/-- Integrability of `g s * ‖η s‖ ^ 2` on `(0, ∞)` for `η : PastHistorySpace g H`. -/
theorem integrableOn_mul_norm_sq_pastHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) :
    IntegrableOn (fun s ↦ g s * ‖η s‖ ^ 2) (Ioi 0) volume := by
  have hint := (integrableOn_mul_inner_pastHistorySpace hg_meas hg_nn η η).re
  refine hint.congr (Eventually.of_forall fun s ↦ ?_)
  dsimp only [RCLike.re_eq_complex_re]
  rw [inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  norm_cast

/-- Exact weighted integral formula for the inner product on `PastHistorySpace g H`. -/
theorem inner_eq_integral_pastHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η₁ η₂ : PastHistorySpace g H) :
    ⟪η₁, η₂⟫_ℂ = ∫ s in Ioi (0 : ℝ), (g s : ℂ) * ⟪η₁ s, η₂ s⟫_ℂ := by
  rw [L2.inner_def, integral_pastHistoryMeasure_eq hg_meas hg_nn]
  simp_rw [Complex.real_smul]

/-- Exact weighted integral formula for the squared norm on `PastHistorySpace g H`. -/
theorem norm_sq_eq_integral_pastHistorySpace
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) :
    ‖η‖ ^ 2 = ∫ s in Ioi (0 : ℝ), g s * ‖η s‖ ^ 2 := by
  have hsq : ‖η‖ ^ 2 = RCLike.re ⟪η, η⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) η).symm
  rw [hsq, inner_eq_integral_pastHistorySpace hg_meas hg_nn,
    ← integral_re (integrableOn_mul_inner_pastHistorySpace hg_meas hg_nn η η)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [RCLike.re_eq_complex_re]
  rw [inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  norm_cast

end InnerAndNorm

end WeightedMeasureAndSpace

/-! ### 3. Memory Integral and Constant Embedding Operators -/

section MemoryIntegralAndConst

variable {g : ℝ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Constant embedding `H →L[ℂ] PastHistorySpace g H` mapping `v` to the equivalence class of the
constant function `fun _ ↦ v`. -/
def pastHistoryConstCLM (hg_int : IntegrableOn g (Ioi 0) volume) :
    H →L[ℂ] PastHistorySpace g H :=
  have : IsFiniteMeasure (pastHistoryMeasure g) := isFiniteMeasure_pastHistoryMeasure hg_int
  LinearMap.mkContinuous
    { toFun v := (memLp_const v).toLp (fun _ : ℝ ↦ v)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        rfl
      map_smul' c v := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        rfl }
    (Real.sqrt ((pastHistoryMeasure g).real univ)) fun v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
        eLpNorm_const' v two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofNat, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ← Measure.real_def, ← Real.sqrt_eq_rpow, mul_comm, eNorm_eq_nnNorm,
        ENNReal.coe_toReal, coe_nnNorm]

/-- Definitional formula for `MeasureTheory.pastHistoryConstCLM`. -/
theorem pastHistoryConstCLM_def (hg_int : IntegrableOn g (Ioi 0) volume) (v : H) :
    pastHistoryConstCLM hg_int v =
      (have : IsFiniteMeasure (pastHistoryMeasure g) := isFiniteMeasure_pastHistoryMeasure hg_int
       (memLp_const v).toLp (fun _ : ℝ ↦ v)) := by
  rfl

/-- Almost-everywhere representative of `MeasureTheory.pastHistoryConstCLM`. -/
theorem pastHistoryConstCLM_coeFn (hg_int : IntegrableOn g (Ioi 0) volume) (v : H) :
    (pastHistoryConstCLM hg_int v : ℝ → H) =ᵐ[pastHistoryMeasure g] fun _ ↦ v :=
  have : IsFiniteMeasure (pastHistoryMeasure g) := isFiniteMeasure_pastHistoryMeasure hg_int
  MemLp.coeFn_toLp (memLp_const v)

/-- Exact norm of the constant history `pastHistoryConstCLM hg_int v`. -/
theorem norm_pastHistoryConstCLM_apply (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (v : H) :
    ‖pastHistoryConstCLM hg_int v‖ = Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * ‖v‖ := by
  have hsq : ‖pastHistoryConstCLM hg_int v‖ ^ 2 = (∫ s in Ioi (0 : ℝ), g s) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq_integral_pastHistorySpace hg_int.aestronglyMeasurable hg_nn]
    have h_ae :
        (fun s : ℝ ↦ g s * ‖(pastHistoryConstCLM hg_int v) s‖ ^ 2)
          =ᵐ[volume.restrict (Ioi 0)] fun s ↦ g s * ‖v‖ ^ 2 := by
      filter_upwards [ae_eq_of_ae_pastHistoryMeasure hg_int.aestronglyMeasurable hg_nn
        (pastHistoryConstCLM_coeFn hg_int v)] with s hs
      by_cases hgs : g s = 0
      · simp [hgs]
      · rw [hs hgs]
    rw [integral_congr_ae h_ae, integral_mul_const]
  have h_int_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), g s := integral_nonneg_of_ae hg_nn
  calc
    ‖pastHistoryConstCLM hg_int v‖ = Real.sqrt (‖pastHistoryConstCLM hg_int v‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((∫ s in Ioi (0 : ℝ), g s) * ‖v‖ ^ 2) := by rw [hsq]
    _ = Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * Real.sqrt (‖v‖ ^ 2) :=
      Real.sqrt_mul h_int_nn _
    _ = Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Bochner integrability of `s ↦ g s • η s` on `(0, ∞)` for `η : PastHistorySpace g H`. -/
theorem integrableOn_smul_pastHistorySpace (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) :
    IntegrableOn (fun s ↦ g s • η s) (Ioi 0) volume := by
  have : IsFiniteMeasure (pastHistoryMeasure g) := isFiniteMeasure_pastHistoryMeasure hg_int
  have hint : Integrable (fun s ↦ η s) (pastHistoryMeasure g) :=
    (Lp.memLp η).integrable one_le_two
  exact (integrable_pastHistoryMeasure_iff hg_int.aestronglyMeasurable hg_nn).mp hint

section Complete

variable [CompleteSpace H]

private lemma inner_pastHistoryConstCLM_integral (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (v : H) (η : PastHistorySpace g H) :
    ⟪pastHistoryConstCLM hg_int v, η⟫_ℂ = ⟪v, ∫ s in Ioi (0 : ℝ), g s • η s⟫_ℂ := by
  rw [inner_eq_integral_pastHistorySpace hg_int.aestronglyMeasurable hg_nn]
  have h_ae :
      (fun s : ℝ ↦ (g s : ℂ) * ⟪(pastHistoryConstCLM hg_int v) s, η s⟫_ℂ)
        =ᵐ[volume.restrict (Ioi 0)] fun s ↦ ⟪v, g s • η s⟫_ℂ := by
    filter_upwards [ae_eq_of_ae_pastHistoryMeasure hg_int.aestronglyMeasurable hg_nn
      (pastHistoryConstCLM_coeFn hg_int v)] with s hs
    by_cases hgs : g s = 0
    · simp [hgs]
    · rw [hs hgs, ← Complex.coe_smul, inner_smul_right]
  rw [integral_congr_ae h_ae, integral_inner (integrableOn_smul_pastHistorySpace hg_int hg_nn η)]

private lemma norm_integral_smul_pastHistorySpace_le (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) :
    ‖∫ s in Ioi (0 : ℝ), g s • η s‖ ≤ Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * ‖η‖ := by
  set I : H := ∫ s in Ioi (0 : ℝ), g s • η s
  rcases eq_or_ne I 0 with hI0 | hIne
  · rw [hI0, norm_zero]
    positivity
  · have hsq : ‖I‖ ^ 2 ≤ Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * ‖I‖ * ‖η‖ := by
      calc
        ‖I‖ ^ 2 = (⟪I, I⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) I).symm
        _ = (⟪pastHistoryConstCLM hg_int I, η⟫_ℂ).re := by
          rw [inner_pastHistoryConstCLM_integral hg_int hg_nn I η]
        _ ≤ ‖⟪pastHistoryConstCLM hg_int I, η⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖pastHistoryConstCLM hg_int I‖ * ‖η‖ := norm_inner_le_norm _ _
        _ = Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * ‖I‖ * ‖η‖ := by
          rw [norm_pastHistoryConstCLM_apply hg_int hg_nn I]
    have hI_pos : 0 < ‖I‖ := norm_pos_iff.mpr hIne
    have hsq' : ‖I‖ * ‖I‖ ≤ (Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * ‖η‖) * ‖I‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hsq' hI_pos

/-- Memory integral operator `PastHistorySpace g H →L[ℂ] H` mapping
`η ↦ ∫ s in Ioi 0, g s • η s`. -/
def pastHistoryIntegralCLM (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) :
    PastHistorySpace g H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun η := ∫ s in Ioi (0 : ℝ), g s • η s
      map_add' η₁ η₂ := by
        have h_ae : (fun s : ℝ ↦ g s • (η₁ + η₂) s) =ᵐ[volume.restrict (Ioi 0)]
            fun s ↦ g s • η₁ s + g s • η₂ s := by
          filter_upwards [ae_eq_of_ae_pastHistoryMeasure hg_int.aestronglyMeasurable hg_nn
            (Lp.coeFn_add η₁ η₂)] with s hs
          by_cases hgs : g s = 0
          · simp [hgs]
          · rw [hs hgs, Pi.add_apply, smul_add]
        rw [integral_congr_ae h_ae,
          integral_add (integrableOn_smul_pastHistorySpace hg_int hg_nn η₁)
            (integrableOn_smul_pastHistorySpace hg_int hg_nn η₂)]
      map_smul' c η := by
        have h_ae : (fun s : ℝ ↦ g s • (c • η) s) =ᵐ[volume.restrict (Ioi 0)]
            fun s ↦ c • (g s • η s) := by
          filter_upwards [ae_eq_of_ae_pastHistoryMeasure hg_int.aestronglyMeasurable hg_nn
            (Lp.coeFn_smul c η)] with s hs
          by_cases hgs : g s = 0
          · simp [hgs]
          · rw [hs hgs, Pi.smul_apply, smul_comm]
        rw [RingHom.id_apply, integral_congr_ae h_ae, integral_smul] }
    (Real.sqrt (∫ s in Ioi (0 : ℝ), g s))
    (norm_integral_smul_pastHistorySpace_le hg_int hg_nn)

/-- Definitional formula for `MeasureTheory.pastHistoryIntegralCLM`. -/
theorem pastHistoryIntegralCLM_def (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) :
    pastHistoryIntegralCLM hg_int hg_nn η = ∫ s in Ioi (0 : ℝ), g s • η s := by
  rfl

/-- Evaluation of `MeasureTheory.pastHistoryIntegralCLM`. -/
@[simp, grind =]
theorem pastHistoryIntegralCLM_apply (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) :
    pastHistoryIntegralCLM hg_int hg_nn η = ∫ s in Ioi (0 : ℝ), g s • η s := by
  rfl

/-- Cauchy--Schwarz norm bound `‖pastHistoryIntegralCLM hg_int hg_nn η‖ ≤ √(∫ g) * ‖η‖`. -/
theorem norm_pastHistoryIntegralCLM_apply_le (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) :
    ‖pastHistoryIntegralCLM hg_int hg_nn η‖ ≤ Real.sqrt (∫ s in Ioi (0 : ℝ), g s) * ‖η‖ :=
  norm_integral_smul_pastHistorySpace_le hg_int hg_nn η

/-- Left adjoint identity
`⟪pastHistoryConstCLM hg_int v, η⟫_ℂ = ⟪v, pastHistoryIntegralCLM hg_int hg_nn η⟫_ℂ`. -/
theorem inner_pastHistoryConstCLM_left (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (v : H) (η : PastHistorySpace g H) :
    ⟪pastHistoryConstCLM hg_int v, η⟫_ℂ = ⟪v, pastHistoryIntegralCLM hg_int hg_nn η⟫_ℂ :=
  inner_pastHistoryConstCLM_integral hg_int hg_nn v η

/-- Right adjoint identity
`⟪η, pastHistoryConstCLM hg_int v⟫_ℂ = ⟪pastHistoryIntegralCLM hg_int hg_nn η, v⟫_ℂ`. -/
theorem inner_pastHistoryConstCLM_right (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) (η : PastHistorySpace g H) (v : H) :
    ⟪η, pastHistoryConstCLM hg_int v⟫_ℂ = ⟪pastHistoryIntegralCLM hg_int hg_nn η, v⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) η (pastHistoryConstCLM hg_int v),
    inner_pastHistoryConstCLM_left hg_int hg_nn v η, inner_conj_symm]

end Complete

end MemoryIntegralAndConst

/-! ### 4. Positive and Degenerate Kernel Witnesses -/

section Witnesses

/-- Positive witness: the scaled exponential kernel `s ↦ α * Real.exp (-κ₁ * s)` (`α > 0`,
`κ₁ > 0`) satisfies `IsExponentialMemoryKernel` with derivative `s ↦ -κ₁ * (α * Real.exp (-κ₁ * s))`
and decay rate `κ₁`. -/
theorem expMemoryKernel_isExponentialMemoryKernel {α κ₁ : ℝ} (hα : 0 < α) (hκ : 0 < κ₁) :
    IsExponentialMemoryKernel (fun s ↦ α * Real.exp (-κ₁ * s))
      (fun s ↦ -κ₁ * (α * Real.exp (-κ₁ * s))) κ₁ := by
  have hint_exp : IntegrableOn (fun s : ℝ ↦ α * Real.exp (-κ₁ * s)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) 0).const_mul α
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ α * Real.exp (-κ₁ * t)) (-κ₁ * (α * Real.exp (-κ₁ * s))) s := by
    intro s _
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ₁ * t))
        (Real.exp (-κ₁ * s) * (-κ₁ * 1)) s :=
      ((hasDerivAt_id' s).const_mul (-κ₁)).exp
    simpa [mul_assoc, mul_comm, mul_left_comm] using hexp.const_mul α
  refine ⟨hκ, (Continuous.continuousOn (by fun_prop)), fun s _ ↦ by positivity, hint_exp,
    hderiv, (Continuous.continuousOn (by fun_prop)), fun s _ ↦ le_rfl⟩

/-- Exact $L^1(0, \infty)$ integral `∫ s in Ioi 0, α * Real.exp (-κ₁ * s) = α / κ₁` for
`α > 0, κ₁ > 0`. -/
theorem integral_Ioi_scaledExpMemoryKernel {α κ₁ : ℝ} (hα : 0 < α) (hκ : 0 < κ₁) :
    ∫ s in Ioi (0 : ℝ), α * Real.exp (-κ₁ * s) = α / κ₁ := by
  have hk := expMemoryKernel_isExponentialMemoryKernel hα hκ
  have hid := hk.integral_Ioi_neg_deriv
  have h_eq : (fun s : ℝ ↦ -(-κ₁ * (α * Real.exp (-κ₁ * s)))) =
      fun s ↦ κ₁ * (α * Real.exp (-κ₁ * s)) := by
    ext s; ring
  rw [h_eq, integral_const_mul] at hid
  rw [eq_div_iff hκ.ne', mul_comm]
  simpa using hid

/-- Nontriviality witness: for `α > 0, κ₁ > 0`, the constant embedding of `1 : ℂ` into
`PastHistorySpace (fun s ↦ α * Real.exp (-κ₁ * s)) ℂ` is nonzero, and the space is `Nontrivial`. -/
theorem pastHistoryConstCLM_expMemoryKernel_ne_zero {α κ₁ : ℝ} (hα : 0 < α) (hκ : 0 < κ₁) :
    pastHistoryConstCLM (expMemoryKernel_isExponentialMemoryKernel hα hκ).integrableOn (1 : ℂ) ≠
      0 := by
  have hk := expMemoryKernel_isExponentialMemoryKernel hα hκ
  intro hzero
  have hnorm : ‖pastHistoryConstCLM hk.integrableOn (1 : ℂ)‖ = Real.sqrt (α / κ₁) := by
    rw [norm_pastHistoryConstCLM_apply hk.integrableOn hk.ae_nonneg_Ioi (1 : ℂ),
      integral_Ioi_scaledExpMemoryKernel hα hκ, norm_one, mul_one]
  rw [hzero, norm_zero] at hnorm
  have hpos : 0 < Real.sqrt (α / κ₁) := Real.sqrt_pos.mpr (div_pos hα hκ)
  linarith

/-- Positive witness of nontriviality of `PastHistorySpace (fun s ↦ α * Real.exp (-κ₁ * s)) ℂ`. -/
theorem nontrivial_pastHistorySpace_expMemoryKernel {α κ₁ : ℝ} (hα : 0 < α) (hκ : 0 < κ₁) :
    Nontrivial (PastHistorySpace (fun s ↦ α * Real.exp (-κ₁ * s)) ℂ) :=
  ⟨⟨pastHistoryConstCLM (expMemoryKernel_isExponentialMemoryKernel hα hκ).integrableOn (1 : ℂ), 0,
    pastHistoryConstCLM_expMemoryKernel_ne_zero hα hκ⟩⟩

/-- Degenerate witness: the zero kernel satisfies `IsExponentialMemoryKernel 0 0 1`. -/
theorem zero_isExponentialMemoryKernel :
    IsExponentialMemoryKernel (0 : ℝ → ℝ) (0 : ℝ → ℝ) 1 := by
  refine ⟨zero_lt_one, continuousOn_const, fun _ _ ↦ le_rfl, integrableOn_zero,
    fun s _ ↦ hasDerivAt_const s (0 : ℝ), continuousOn_const, fun _ _ ↦ by simp⟩

/-- Degenerate witness: `PastHistorySpace 0 H` is a `Subsingleton` for every normed group `H`,
demonstrating that `0 < g 0` is essential for nontriviality. -/
theorem subsingleton_pastHistorySpace_zero {H : Type*} [NormedAddCommGroup H] :
    Subsingleton (PastHistorySpace (0 : ℝ → ℝ) H) := by
  refine ⟨fun η₁ η₂ ↦ Lp.ext ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (subset_univ _) (by simp)

end Witnesses

end MeasureTheory
