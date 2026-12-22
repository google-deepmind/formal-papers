module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Marsaglia's Normal Tail Rejection Method

This module formalizes Marsaglia's normal tail rejection algorithm (1964) for exact sampling from
the standard normal law `ProbabilityTheory.gaussianReal 0 1` conditioned on $(r, \infty)$ or
$\{x \in \mathbb{R} \mid r < |x|\}$ for any threshold $r > 0$:

* `ProbabilityTheory.marsagliaTailProposal`: bivariate exponential proposal map
  $(u_1, u_2) \mapsto (r - \ln u_1 / r, -\ln u_2)$.
* `ProbabilityTheory.marsagliaTailAcceptSet`: acceptance region
  $\{(u_1, u_2) \in (0, 1)^2 \mid (-\ln u_1 / r)^2 < 2(-\ln u_2)\}$ and its measurability
  `ProbabilityTheory.measurableSet_marsagliaTailAcceptSet`.
* `ProbabilityTheory.marsagliaTailAcceptProb_eq`: exact single-trial acceptance probability
  $r e^{r^2/2} \sqrt{2\pi}\,Q(r)$.
* `ProbabilityTheory.marsagliaTailLaw` and
  `ProbabilityTheory.marsagliaTailLaw_eq_cond_gaussianReal`:
  conditioned positive-tail law and its exact identification with
  `ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi r)`.
* `ProbabilityTheory.marsagliaTailSignedLaw` and
  `ProbabilityTheory.marsagliaTailSignedLaw_eq_cond_gaussianReal`: symmetric signed tail law and its
  exact identification with `ProbabilityTheory.cond (gaussianReal 0 1) {x | r < |x|}`.

## Main declarations

* `ProbabilityTheory.marsagliaTailProposal`, `ProbabilityTheory.marsagliaTailProposal_apply`
* `ProbabilityTheory.marsagliaTailAcceptSet`, `ProbabilityTheory.marsagliaTailAcceptSet_def`,
  `ProbabilityTheory.mem_marsagliaTailAcceptSet`,
  `ProbabilityTheory.measurableSet_marsagliaTailAcceptSet`
* `ProbabilityTheory.marsagliaTailLaw`, `ProbabilityTheory.marsagliaTailLaw_def`,
  `ProbabilityTheory.marsagliaTailAcceptProb_eq`,
  `ProbabilityTheory.marsagliaTailLaw_eq_cond_gaussianReal`,
  `ProbabilityTheory.isProbabilityMeasure_marsagliaTailLaw`,
  `ProbabilityTheory.ae_Ioi_marsagliaTailLaw`
* `ProbabilityTheory.marsagliaTailSignedLaw`, `ProbabilityTheory.marsagliaTailSignedLaw_def`,
  `ProbabilityTheory.marsagliaTailSignedLaw_apply`,
  `ProbabilityTheory.marsagliaTailSignedLaw_eq_cond_gaussianReal`,
  `ProbabilityTheory.isProbabilityMeasure_marsagliaTailSignedLaw`,
  `ProbabilityTheory.ae_abs_gt_marsagliaTailSignedLaw`

## References

* Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, et al.,
  *Reversible random number generation for adjoint Monte Carlo simulation of the heat equation*,
  arXiv:2302.02778 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

namespace ProbabilityTheory

section MarsagliaTailRejection

/-- Marsaglia's bivariate tail proposal map $(u_1, u_2) \mapsto (r - \ln u_1 / r, -\ln u_2)$
for threshold $r > 0$. -/
noncomputable def marsagliaTailProposal (r : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (r - Real.log u.1 / r, -Real.log u.2)

/-- Evaluation lemma for `ProbabilityTheory.marsagliaTailProposal`. -/
@[simp, grind =]
theorem marsagliaTailProposal_apply (r : ℝ) (u : ℝ × ℝ) :
    marsagliaTailProposal r u = (r - Real.log u.1 / r, -Real.log u.2) := rfl

/-- Acceptance region for Marsaglia's normal tail rejection algorithm at threshold $r$:
$\{(u_1, u_2) \in (0, 1)^2 \mid (-\ln u_1 / r)^2 < 2(-\ln u_2)\}$. -/
def marsagliaTailAcceptSet (r : ℝ) : Set (ℝ × ℝ) :=
  {u | u.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ u.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
    (-Real.log u.1 / r) ^ 2 < 2 * (-Real.log u.2)}

/-- Definitional unfolding of `ProbabilityTheory.marsagliaTailAcceptSet`. -/
theorem marsagliaTailAcceptSet_def (r : ℝ) :
    marsagliaTailAcceptSet r = {u | u.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ u.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (-Real.log u.1 / r) ^ 2 < 2 * (-Real.log u.2)} := rfl

/-- Membership characterization for `ProbabilityTheory.marsagliaTailAcceptSet`. -/
@[simp, grind =]
theorem mem_marsagliaTailAcceptSet {r : ℝ} {u : ℝ × ℝ} :
    u ∈ marsagliaTailAcceptSet r ↔
      u.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ u.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        (-Real.log u.1 / r) ^ 2 < 2 * (-Real.log u.2) := Iff.rfl

/-- Measurability of `ProbabilityTheory.marsagliaTailAcceptSet`. -/
theorem measurableSet_marsagliaTailAcceptSet (r : ℝ) :
    MeasurableSet (marsagliaTailAcceptSet r) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_lt ((Real.measurable_log.comp measurable_fst).neg.div_const r |>.pow_const 2)
        ((Real.measurable_log.comp measurable_snd).neg.const_mul 2)))

/-- Pushforward law of Marsaglia's accepted normal tail draws on $(r, \infty)$. -/
noncomputable def marsagliaTailLaw (r : ℝ) : Measure ℝ :=
  (ProbabilityTheory.cond
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (marsagliaTailAcceptSet r)).map
    fun u ↦ (marsagliaTailProposal r u).1

/-- Definitional unfolding of `ProbabilityTheory.marsagliaTailLaw`. -/
theorem marsagliaTailLaw_def (r : ℝ) :
    marsagliaTailLaw r =
      (ProbabilityTheory.cond
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
        (marsagliaTailAcceptSet r)).map
        fun u ↦ (marsagliaTailProposal r u).1 := rfl

private lemma volume_restrict_Ioo_zero_one_slice {r u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1))
        {u₂ : ℝ | (u₁, u₂) ∈ marsagliaTailAcceptSet r} =
      ENNReal.ofReal (Real.exp (-(-Real.log u₁ / r) ^ 2 / 2)) := by
  set y : ℝ := -Real.log u₁ / r
  have hexp_le : Real.exp (-y ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg y])
  have hset : {u₂ : ℝ | (u₁, u₂) ∈ marsagliaTailAcceptSet r} ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) (Real.exp (-y ^ 2 / 2)) := by
    ext u₂
    simp only [mem_inter_iff, mem_ofPred_eq, mem_marsagliaTailAcceptSet, mem_Ioo]
    constructor
    · rintro ⟨⟨_, ⟨hu₂0, _⟩, hlt⟩, _⟩
      refine ⟨hu₂0, (Real.log_lt_iff_lt_exp hu₂0).mp ?_⟩
      change y ^ 2 < 2 * (-Real.log u₂) at hlt; linarith
    · rintro ⟨hu₂0, hu₂e⟩
      refine ⟨⟨hu₁, ⟨hu₂0, hu₂e.trans_le hexp_le⟩, ?_⟩, ⟨hu₂0, hu₂e.trans_le hexp_le⟩⟩
      change y ^ 2 < 2 * (-Real.log u₂); linarith [(Real.log_lt_iff_lt_exp hu₂0).mpr hu₂e]
  rw [Measure.restrict_apply' measurableSet_Ioo, hset, Real.volume_Ioo, sub_zero]

private lemma prod_Ioo_marsagliaTailAcceptSet_inter {r : ℝ} (hr : 0 < r)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
        (marsagliaTailAcceptSet r ∩ (fun u ↦ (marsagliaTailProposal r u).1) ⁻¹' s) =
      ENNReal.ofReal (r * Real.exp (r ^ 2 / 2) * Real.sqrt (2 * Real.pi)) *
        (gaussianReal 0 1) (s ∩ Set.Ioi r) := by
  classical
  have hmeas_g : Measurable fun u : ℝ × ℝ ↦ (marsagliaTailProposal r u).1 :=
    measurable_const.sub ((Real.measurable_log.comp measurable_fst).div_const r)
  rw [Measure.prod_apply ((measurableSet_marsagliaTailAcceptSet r).inter (hs.preimage hmeas_g))]
  have hcongr : ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1,
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
          (Prod.mk u₁ ⁻¹'
            (marsagliaTailAcceptSet r ∩ (fun u ↦ (marsagliaTailProposal r u).1) ⁻¹' s)) =
        if r - Real.log u₁ / r ∈ s then
          ENNReal.ofReal (Real.exp (-(-Real.log u₁ / r) ^ 2 / 2))
        else 0 := by
    intro u₁ hu₁
    by_cases hmem : r - Real.log u₁ / r ∈ s
    · rw [ite_eq_left hmem, show Prod.mk u₁ ⁻¹'
          (marsagliaTailAcceptSet r ∩ (fun u ↦ (marsagliaTailProposal r u).1) ⁻¹' s) =
          {u₂ : ℝ | (u₁, u₂) ∈ marsagliaTailAcceptSet r} by ext u₂; simp [hmem],
        volume_restrict_Ioo_zero_one_slice hu₁]
    · rw [ite_eq_right hmem, show Prod.mk u₁ ⁻¹'
          (marsagliaTailAcceptSet r ∩ (fun u ↦ (marsagliaTailProposal r u).1) ⁻¹' s) = ∅ by
        ext u₂; simp [hmem], measure_empty]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
  let f : ℝ → ℝ := fun x ↦ Real.exp (-r * (x - r))
  let f' : ℝ → ℝ := fun x ↦ -r * Real.exp (-r * (x - r))
  have himg : f '' Set.Ioi r = Set.Ioo (0 : ℝ) 1 := by
    ext u₁; simp only [mem_image, mem_Ioi, mem_Ioo, f]; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hr)
        (sub_pos.mpr hx))⟩
    · rintro ⟨hu₁0, hu₁1⟩
      refine ⟨r - Real.log u₁ / r, by linarith [div_neg_of_neg_of_pos (Real.log_neg hu₁0 hu₁1) hr],
        ?_⟩
      rw [show -r * (r - Real.log u₁ / r - r) = Real.log u₁ by field_simp [hr.ne']; ring,
        Real.exp_log hu₁0]
  have hf' : ∀ x ∈ Set.Ioi r, HasDerivWithinAt f (f' x) (Set.Ioi r) x := fun x _ ↦
    (by simpa [f, f', mul_comm] using (((hasDerivAt_id x).sub_const r).const_mul (-r)).exp :
      HasDerivAt f (f' x) x).hasDerivWithinAt
  have hinj : InjOn f (Set.Ioi r) := fun x₁ _ x₂ _ hfx ↦ by
    linarith [mul_left_cancel₀ (neg_ne_zero.mpr hr.ne') (Real.exp_injective hfx)]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj]
  let c : ℝ := r * Real.exp (r ^ 2 / 2) * Real.sqrt (2 * Real.pi)
  have hc_nonneg : 0 ≤ c := by positivity
  have hintegrand : ∀ x ∈ Set.Ioi r,
      ENNReal.ofReal (|f' x|) *
          (if r - Real.log (f x) / r ∈ s then
            ENNReal.ofReal (Real.exp (-(-Real.log (f x) / r) ^ 2 / 2))
          else 0) =
        ENNReal.ofReal c *
          s.indicator (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y)) x := by
    intro x _
    have hf'_neg : f' x < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hr) (Real.exp_pos _)
    have hlog : Real.log (f x) = -r * (x - r) := Real.log_exp _
    have hprop : r - Real.log (f x) / r = x := by rw [hlog]; field_simp [hr.ne']; ring
    have hneglog : -Real.log (f x) / r = x - r := by rw [hlog]; field_simp [hr.ne']
    rw [abs_of_neg hf'_neg, hprop, hneglog]
    by_cases hxs : x ∈ s
    · rw [ite_eq_left hxs, indicator_of_mem hxs,
        ← ENNReal.ofReal_mul (neg_pos.mpr hf'_neg).le, ← ENNReal.ofReal_mul hc_nonneg]
      congr 1; rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp : Real.exp (-r * (x - r)) * Real.exp (-(x - r) ^ 2 / 2) =
          Real.exp (r ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      dsimp [f', c]
      calc -(-r * Real.exp (-r * (x - r))) * Real.exp (-(x - r) ^ 2 / 2)
          = r * (Real.exp (-r * (x - r)) * Real.exp (-(x - r) ^ 2 / 2)) := by ring
        _ = (r * Real.exp (r ^ 2 / 2) * Real.sqrt (2 * Real.pi)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by
            rw [hexp]; field_simp [hsqrt_ne]
    · rw [ite_eq_right hxs, indicator_of_notMem hxs, mul_zero, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hintegrand,
    lintegral_const_mul _ ((measurable_gaussianPDFReal 0 1).ennreal_ofReal.indicator hs)]
  congr 1
  rw [setLIntegral_indicator hs,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs.inter measurableSet_Ioi)]
  simp_rw [gaussianPDF_def]

/-- Single-trial acceptance probability of Marsaglia's normal tail rejection method at threshold
$r > 0$: $(\mathrm{Unif}(0, 1)^2)_{\mathbb{R}}(\mathcal{A}_{\mathrm{tail}}(r)) =
r e^{r^2/2} \sqrt{2\pi}\,Q(r)$. -/
theorem marsagliaTailAcceptProb_eq {r : ℝ} (hr : 0 < r) :
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))).real (marsagliaTailAcceptSet r) =
      r * Real.exp (r ^ 2 / 2) * Real.sqrt (2 * Real.pi) * gaussianQ r := by
  have huniv : marsagliaTailAcceptSet r ∩
      (fun u ↦ (marsagliaTailProposal r u).1) ⁻¹' Set.univ = marsagliaTailAcceptSet r := by
    ext u; simp
  have h := prod_Ioo_marsagliaTailAcceptSet_inter hr MeasurableSet.univ
  rw [huniv, univ_inter] at h
  rw [Measure.real, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← Measure.real, ← gaussianQ_eq_measureReal_Ioi r]

/-- Exactness of Marsaglia's normal tail rejection algorithm: for $r > 0$,
`ProbabilityTheory.marsagliaTailLaw r` equals the standard normal law conditioned on
$(r, \infty)$. -/
theorem marsagliaTailLaw_eq_cond_gaussianReal {r : ℝ} (hr : 0 < r) :
    marsagliaTailLaw r = ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi r) := by
  have hmeas_g : Measurable fun u : ℝ × ℝ ↦ (marsagliaTailProposal r u).1 :=
    measurable_const.sub ((Real.measurable_log.comp measurable_fst).div_const r)
  have huniv : marsagliaTailAcceptSet r ∩
      (fun u ↦ (marsagliaTailProposal r u).1) ⁻¹' Set.univ = marsagliaTailAcceptSet r := by
    ext u; simp
  have hacc := prod_Ioo_marsagliaTailAcceptSet_inter hr MeasurableSet.univ
  rw [huniv, univ_inter] at hacc
  set c : ℝ≥0∞ := ENNReal.ofReal (r * Real.exp (r ^ 2 / 2) * Real.sqrt (2 * Real.pi))
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  ext s hs
  rw [marsagliaTailLaw_def, Measure.map_apply hmeas_g hs, cond_apply' (hs.preimage hmeas_g),
    prod_Ioo_marsagliaTailAcceptSet_inter hr hs, hacc, cond_apply' hs, inter_comm (Set.Ioi r) s,
    ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc_top), mul_assoc c⁻¹, ← mul_assoc _⁻¹ c,
    mul_comm _⁻¹ c, mul_assoc c, ← mul_assoc c⁻¹ c, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]

/-- For $r > 0$, `ProbabilityTheory.marsagliaTailLaw r` is a probability measure. -/
theorem isProbabilityMeasure_marsagliaTailLaw {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (marsagliaTailLaw r) := by
  rw [marsagliaTailLaw_eq_cond_gaussianReal hr]
  refine cond_isProbabilityMeasure_of_finite ?_ (measure_ne_top _ _)
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioi r) := by
    rw [← gaussianQ_eq_measureReal_Ioi]; exact gaussianQ_pos r
  intro h0; simp [Measure.real, h0] at hpos

/-- For $r > 0$, draws from `ProbabilityTheory.marsagliaTailLaw r` lie strictly above $r$
almost surely. -/
theorem ae_Ioi_marsagliaTailLaw {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(marsagliaTailLaw r), r < x := by
  rw [marsagliaTailLaw_eq_cond_gaussianReal hr]; exact ae_cond_mem measurableSet_Ioi

/-- Symmetric signed Marsaglia normal tail law on $\{x \in \mathbb{R} \mid |x| > r\}$, obtained by
attaching an independent fair sign to `ProbabilityTheory.marsagliaTailLaw r`. -/
noncomputable def marsagliaTailSignedLaw (r : ℝ) : Measure ℝ :=
  ((marsagliaTailLaw r).prod (TauCeti.Probability.uniformMeasure 0 1)).map
    fun p : ℝ × ℝ ↦ if p.2 < 1 / 2 then p.1 else -p.1

/-- Definitional unfolding of `ProbabilityTheory.marsagliaTailSignedLaw`. -/
theorem marsagliaTailSignedLaw_def (r : ℝ) :
    marsagliaTailSignedLaw r =
      ((marsagliaTailLaw r).prod (TauCeti.Probability.uniformMeasure 0 1)).map
        fun p : ℝ × ℝ ↦ if p.2 < 1 / 2 then p.1 else -p.1 := rfl

/-- Set evaluation of `ProbabilityTheory.marsagliaTailSignedLaw` as a symmetric half-sum. -/
theorem marsagliaTailSignedLaw_apply (r : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    marsagliaTailSignedLaw r s =
      (2⁻¹ : ℝ≥0∞) * marsagliaTailLaw r s + (2⁻¹ : ℝ≥0∞) * marsagliaTailLaw r (-s) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ if p.2 < 1 / 2 then p.1 else -p.1
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      measurable_fst measurable_fst.neg
  have hpre : f ⁻¹' s = (s ×ˢ Set.Iio (1 / 2 : ℝ)) ∪ ((-s) ×ˢ Set.Ici (1 / 2 : ℝ)) := by
    ext ⟨x, v⟩; simp only [mem_preimage, mem_union, mem_prod, mem_Iio, mem_Ici, Set.mem_neg, f]
    split_ifs with hv
    · exact ⟨fun hx ↦ Or.inl ⟨hx, hv⟩, fun h ↦ h.elim And.left fun h2 ↦ absurd h2.2 hv.not_ge⟩
    · have hv' : (1 / 2 : ℝ) ≤ v := not_lt.mp hv
      exact ⟨fun hx ↦ Or.inr ⟨hx, hv'⟩, fun h ↦ h.elim (fun h1 ↦ absurd h1.2 hv) And.left⟩
  have hdisj : Disjoint (s ×ˢ Set.Iio (1 / 2 : ℝ)) ((-s) ×ˢ Set.Ici (1 / 2 : ℝ)) := by
    rw [disjoint_left]; rintro ⟨x, v⟩ ⟨_, hv1⟩ ⟨_, hv2⟩; linarith [mem_Iio.mp hv1, mem_Ici.mp hv2]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hu1 : TauCeti.Probability.uniformMeasure 0 1 (Set.Iio (1 / 2 : ℝ)) = 2⁻¹ := by
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by norm_num)]; norm_num [hhalf]
  have hu2 : TauCeti.Probability.uniformMeasure 0 1 (Set.Ici (1 / 2 : ℝ)) = 2⁻¹ := by
    rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by norm_num)]; norm_num [hhalf]
  rw [marsagliaTailSignedLaw_def, Measure.map_apply hf hs, hpre,
    measure_union hdisj (hs.neg.prod measurableSet_Ici),
    Measure.prod_prod, Measure.prod_prod, hu1, hu2, mul_comm _ (2⁻¹ : ℝ≥0∞),
    mul_comm _ (2⁻¹ : ℝ≥0∞)]

/-- Exactness of the symmetric signed Marsaglia normal tail law: for $r > 0$,
`ProbabilityTheory.marsagliaTailSignedLaw r` equals the standard normal law conditioned on
$\{x \in \mathbb{R} \mid r < |x|\}$. -/
theorem marsagliaTailSignedLaw_eq_cond_gaussianReal {r : ℝ} (hr : 0 < r) :
    marsagliaTailSignedLaw r =
      ProbabilityTheory.cond (gaussianReal 0 1) {x : ℝ | r < |x|} := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hneg : γ.map Neg.neg = γ := by
    simpa only [γ, neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have htail : {x : ℝ | r < |x|} = Set.Iio (-r) ∪ Set.Ioi r := by
    ext x; rw [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]; exact or_comm
  have hdisj : Disjoint (Set.Iio (-r)) (Set.Ioi r) := by
    rw [disjoint_left]; intro x hx1 hx2; linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  have hsymm : ∀ (t : Set ℝ), MeasurableSet t → γ (t ∩ Set.Iio (-r)) = γ ((-t) ∩ Set.Ioi r) := by
    intro t ht
    have hpre : Neg.neg ⁻¹' ((-t) ∩ Set.Ioi r) = t ∩ Set.Iio (-r) := by
      ext x; simp only [mem_preimage, mem_inter_iff, Set.mem_neg, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨by simpa using hx1, by linarith⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨by simpa using hx1, by linarith⟩⟩
    calc γ (t ∩ Set.Iio (-r))
        = (γ.map Neg.neg) ((-t) ∩ Set.Ioi r) := by
          rw [Measure.map_apply measurable_neg (ht.neg.inter measurableSet_Ioi), hpre]
      _ = γ ((-t) ∩ Set.Ioi r) := by rw [hneg]
  have hIio_eq : γ (Set.Iio (-r)) = γ (Set.Ioi r) := by
    simpa using hsymm Set.univ MeasurableSet.univ
  have htot : γ {x : ℝ | r < |x|} = 2 * γ (Set.Ioi r) := by
    rw [htail, measure_union hdisj measurableSet_Ioi, hIio_eq, two_mul]
  have hmeas_abs : MeasurableSet {x : ℝ | r < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  ext s hs
  rw [marsagliaTailSignedLaw_apply r hs, marsagliaTailLaw_eq_cond_gaussianReal hr,
    cond_apply measurableSet_Ioi, cond_apply measurableSet_Ioi, cond_apply hmeas_abs, htot,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by norm_num))]
  have hs_split : γ ({x : ℝ | r < |x|} ∩ s) = γ (Set.Ioi r ∩ s) + γ (Set.Ioi r ∩ -s) := by
    rw [htail, union_inter_distrib_right,
      measure_union (hdisj.mono inter_subset_left inter_subset_left) (measurableSet_Ioi.inter hs),
      inter_comm (Set.Iio (-r)) s, hsymm s hs, inter_comm (Set.Ioi r) (-s), add_comm]
  rw [hs_split, mul_add]; ring

/-- For $r > 0$, `ProbabilityTheory.marsagliaTailSignedLaw r` is a probability measure. -/
theorem isProbabilityMeasure_marsagliaTailSignedLaw {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (marsagliaTailSignedLaw r) := by
  rw [marsagliaTailSignedLaw_eq_cond_gaussianReal hr]
  refine cond_isProbabilityMeasure_of_finite ?_ (measure_ne_top _ _)
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioi r) := by
    rw [← gaussianQ_eq_measureReal_Ioi]; exact gaussianQ_pos r
  intro h0
  have h0' : gaussianReal 0 1 (Set.Ioi r) = 0 :=
    measure_mono_null (fun x hx ↦ lt_of_lt_of_le hx (le_abs_self x)) h0
  simp [Measure.real, h0'] at hpos

/-- For $r > 0$, draws from `ProbabilityTheory.marsagliaTailSignedLaw r` satisfy $r < |x|$
almost surely. -/
theorem ae_abs_gt_marsagliaTailSignedLaw {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(marsagliaTailSignedLaw r), r < |x| := by
  rw [marsagliaTailSignedLaw_eq_cond_gaussianReal hr]
  exact ae_cond_mem (measurableSet_lt measurable_const continuous_abs.measurable)

end MarsagliaTailRejection

end ProbabilityTheory
