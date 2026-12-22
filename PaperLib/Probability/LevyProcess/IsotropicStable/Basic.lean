module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.JumpDirichletHeatKernel.StablePathProcess
public import PaperLib.Probability.LevyProcess.Basic
public import TauCeti.Probability.BrownianMotion.Vector.Basic

import PaperLib.Probability.JumpDirichletHeatKernel.StableMarkovFiltration
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.Fourier.Convention

/-!
# Isotropic $\alpha$-Stable Lévy Processes: Definition, Densities, and Canonical Realizations

Multidimensional isotropic $\alpha$-stable càdlàg Lévy processes on `EuclideanSpace ℝ (Fin d)`
($0 < \alpha \le 2$, $C > 0$), joint measurability, time-one transition densities and characteristic
functions, self-similarity and symmetry, and canonical Brownian ($\alpha = 2$) and subordinated
Brownian ($0 < \alpha \le 2$) realizations.

## Main declarations

- `ProbabilityTheory.IsIsotropicStableLevyProcess`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.eq_of_isIsotropicStableLevyProcess`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.measurable_uncurry`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.measurable_path`.
- `ProbabilityTheory.stableTimeOneDensity`,
  `ProbabilityTheory.charFun_withDensity_gaussianWholeSpaceKernel`,
  `ProbabilityTheory.charFun_withDensity_isotropicStableKernel`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.map_eq_withDensity`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.map_one_eq_withDensity`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.map_mul_eq_map_smul`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.map_eq_smul_map_one`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.map_neg`,
  `ProbabilityTheory.stableTimeOneDensity_scale`.
- `TauCeti.Probability.IsBrownianVector.isIsotropicStableLevyProcess`,
  `TauCeti.Probability.IsBrownianVector.exists_isIsotropicStableLevyProcess_modification`,
  `ProbabilityTheory.isIsotropicStableLevyProcess_piGluedWienerProcess`,
  `ProbabilityTheory.canonicalStableProcess`,
  `ProbabilityTheory.isIsotropicStableLevyProcess_canonicalStableProcess`,
  `ProbabilityTheory.exists_nontrivial_isotropicStableLevyProcess_nonBrownian`,
  `ProbabilityTheory.not_isIsotropicStableLevyProcess_zero`.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Definition, Uniqueness, and Joint Measurability -/

section Definition

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}

/-- An **isotropic $\alpha$-stable Lévy process** on `EuclideanSpace ℝ (Fin d)` with stability
index `α ∈ (0, 2]` and scale `C > 0` is a càdlàg Lévy process whose marginal characteristic
functions satisfy $\mathbb{E}[e^{i\langle X_t, \xi\rangle}] = \exp(-t C \|\xi\|^\alpha)$ for
all $t \ge 0$ and $\xi \in \mathbb{R}^d$. -/
def IsIsotropicStableLevyProcess (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α C : ℝ) : Prop :=
  IsLevyProcess P X ∧ 0 < α ∧ α ≤ 2 ∧ 0 < C ∧
    ∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin d),
      charFun (P.map (X t)) ξ = Complex.exp (-(t * C * ‖ξ‖ ^ α : ℝ))

theorem isIsotropicStableLevyProcess_def (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α C : ℝ) :
    IsIsotropicStableLevyProcess P X α C ↔
      IsLevyProcess P X ∧ 0 < α ∧ α ≤ 2 ∧ 0 < C ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin d),
          charFun (P.map (X t)) ξ = Complex.exp (-(t * C * ‖ξ‖ ^ α : ℝ)) := Iff.rfl

@[simp, grind =]
theorem isIsotropicStableLevyProcess_iff :
    IsIsotropicStableLevyProcess P X α C ↔
      IsLevyProcess P X ∧ 0 < α ∧ α ≤ 2 ∧ 0 < C ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin d),
          charFun (P.map (X t)) ξ = Complex.exp (-(t * C * ‖ξ‖ ^ α : ℝ)) := Iff.rfl

namespace IsIsotropicStableLevyProcess

theorem isLevyProcess (h : IsIsotropicStableLevyProcess P X α C) : IsLevyProcess P X := h.1

theorem alpha_pos (h : IsIsotropicStableLevyProcess P X α C) : 0 < α := h.2.1

theorem alpha_le_two (h : IsIsotropicStableLevyProcess P X α C) : α ≤ 2 := h.2.2.1

theorem scale_pos (h : IsIsotropicStableLevyProcess P X α C) : 0 < C := h.2.2.2.1

theorem charFun_map (h : IsIsotropicStableLevyProcess P X α C) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map (X t)) ξ = Complex.exp (-(t * C * ‖ξ‖ ^ α : ℝ)) := h.2.2.2.2 t ht ξ

/-- When `d ≥ 1`, the stability index `α` and scale `C` are uniquely determined by `(P, X)`. -/
theorem eq_of_isIsotropicStableLevyProcess [NeZero d] {α₁ C₁ α₂ C₂ : ℝ}
    (h₁ : IsIsotropicStableLevyProcess P X α₁ C₁)
    (h₂ : IsIsotropicStableLevyProcess P X α₂ C₂) : α₁ = α₂ ∧ C₁ = C₂ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hC : C₁ = C₂ := by
    simpa [he₀, ← Complex.ofReal_neg, ← Complex.ofReal_exp] using
      (h₁.charFun_map zero_le_one e₀).symm.trans (h₂.charFun_map zero_le_one e₀)
  have hα : α₁ = α₂ := by
    have hc := (h₁.charFun_map zero_le_one ((2 : ℝ) • e₀)).symm.trans
      (h₂.charFun_map zero_le_one ((2 : ℝ) • e₀))
    simp only [one_mul, norm_smul, Real.norm_ofNat, he₀, mul_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_inj, Real.exp_eq_exp, neg_inj, hC] at hc
    exact (Real.rpow_right_inj (by positivity) (by norm_num)).mp
      (mul_left_cancel₀ h₂.scale_pos.ne' hc)
  exact ⟨hα, hC⟩

end IsIsotropicStableLevyProcess

/-- Right-continuity at `t ≥ 0` on `Ioi t` for any function càdlàg on `ℝ≥0`. -/
theorem continuousWithinAt_Ioi_of_isCadlag {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ioi t) t := by
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hlim : Tendsto Real.toNNReal (𝓝[>] t) (𝓝 t') := by
    have hc := (continuous_real_toNNReal.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    rwa [show Real.toNNReal t = t' from Nonneg.ext (Real.coe_toNNReal t ht)] at hc
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          change t' < Real.toNNReal s
          rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hs.le)])
  exact ((hf.isRightContinuous t').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [Real.coe_toNNReal s (ht.trans hs.le)])

namespace IsIsotropicStableLevyProcess

/-- Joint measurability of `(t, ω) ↦ X (max t 0) ω` for any isotropic stable Lévy process. -/
theorem measurable_uncurry (h : IsIsotropicStableLevyProcess P X α C) :
    Measurable (fun p : ℝ × Ω ↦ X (max p.1 0) p.2) := by
  let dy (k : ℕ) (s : ℝ) : ℝ := ((⌊(2 : ℝ) ^ k * max s 0⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k (p : ℝ × Ω) ↦ X (dy k p.1) p.2)
    (fun k ↦ (measurable_from_prod_countable_left
      (f := fun q : Ω × ℕ ↦ X (((q.2 : ℝ) + 1) / (2 : ℝ) ^ k) q.1)
      fun m : ℕ ↦ h.isLevyProcess.measurable_eval
        (show 0 ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ k by positivity)).comp
      (measurable_snd.prodMk (Measurable.nat_floor ((measurable_const (a := (2 : ℝ) ^ k)).mul
        (measurable_fst.max (measurable_const (a := (0 : ℝ))))))))
    (tendsto_pi_nhds.mpr fun ⟨s, ω⟩ ↦ ?_)
  have hgt (k : ℕ) : max s 0 < dy k s := by
    rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
  have hle (k : ℕ) : dy k s ≤ max s 0 + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc dy k s = (⌊(2 : ℝ) ^ k * max s 0⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          simp [dy, add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * max s 0) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = max s 0 + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  exact (continuousWithinAt_Ioi_of_isCadlag (f := fun r ↦ X r ω) (h.isLevyProcess.isCadlag ω)
    (le_max_right s 0)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (max s 0))
        (fun k ↦ (hgt k).le) hle) (.of_forall hgt))

/-- For every fixed `ω`, `t ↦ X (max t 0) ω` is Borel measurable. -/
theorem measurable_path (h : IsIsotropicStableLevyProcess P X α C) (ω : Ω) :
    Measurable (fun t : ℝ ↦ X (max t 0) ω) :=
  h.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

end IsIsotropicStableLevyProcess

end Definition

/-! ### Time-One Transition Density, Characteristic Functions, and Self-Similarity -/

section DensityAndCharFun

/-- Unit-time transition density of an isotropic $\alpha$-stable Lévy process on
`EuclideanSpace ℝ (Fin d)` with stability index $\alpha \in (0, 2]$ and scale $C > 0$. -/
def stableTimeOneDensity (d : ℕ) (α C : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if α = 2 then gaussianWholeSpaceKernel (2 * C) 0 x else isotropicStableKernel d α C 0 x

theorem stableTimeOneDensity_def (d : ℕ) (α C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stableTimeOneDensity d α C x =
      if α = 2 then gaussianWholeSpaceKernel (2 * C) 0 x
      else isotropicStableKernel d α C 0 x := rfl

@[simp]
theorem stableTimeOneDensity_two (d : ℕ) (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stableTimeOneDensity d 2 C x = gaussianWholeSpaceKernel (2 * C) 0 x := by
  simp [stableTimeOneDensity_def]

theorem stableTimeOneDensity_of_lt_two {d : ℕ} {α : ℝ} (hα : α < 2) (C : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stableTimeOneDensity d α C x = isotropicStableKernel d α C 0 x := by
  simp [stableTimeOneDensity_def, hα.ne]

private lemma isProb_map_of_meas {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → β} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

private lemma isProbabilityMeasure_withDensity_isotropicStableKernel {d : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t) :
    IsProbabilityMeasure (volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (isotropicStableKernel d α t 0 y))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicStableKernel hα0 hα2 ht 0)
      (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg α t 0 y),
    integral_isotropicStableKernel_eq_one hα0 hα2 ht 0, ENNReal.ofReal_one]⟩

private lemma measurable_ofReal_isotropicStableKernel_slice {d : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (isotropicStableKernel d α t 0 y)) := by
  have h1 := (measurable_isotropicStableKernel (d := d) hα0 hα2).comp
    ((measurable_const (a := t)).prodMk ((measurable_const (a := (0 : _))).prodMk measurable_id))
  simpa only [Function.comp_def, id_eq] using h1.ennreal_ofReal

/-- Characteristic function of `gaussianWholeSpaceKernel t 0`. -/
theorem charFun_withDensity_gaussianWholeSpaceKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussianWholeSpaceKernel t 0 y))) ξ =
      Complex.exp (-(t * ‖ξ‖ ^ 2 / 2 : ℝ)) := by
  have hm := measurable_ofReal_isotropicStableKernel_slice (d := d) (t := t) zero_lt_two le_rfl
  simp only [isotropicStableKernel_two] at hm
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (gaussianWholeSpaceKernel t 0 y)).toReal •
        Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I)) =
      fun y ↦ TauCeti.fourierAtom ((-(2 * Real.pi)⁻¹) • ξ) y *
        (TauCeti.heatKernel (t / 2) y : ℂ) := by
    ext y
    rw [ENNReal.toReal_ofReal (gaussianWholeSpaceKernel_nonneg t 0 y),
      gaussianWholeSpaceKernel_of_pos ht, zero_sub, TauCeti.heatKernel_neg,
      Complex.real_smul, TauCeti.fourierAtom_apply, mul_comm]
    congr 2; simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_inv, Complex.ofReal_ofNat]; field_simp [Real.pi_ne_zero]
  rw [heq, ← TauCeti.fourier_eq_integral_fourierAtom_mul, TauCeti.fourier_heatKernel (half_pos ht),
    norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    mul_pow, inv_pow, Complex.ofReal_exp, ← Complex.ofReal_neg]
  congr 2; field_simp [Real.pi_ne_zero]; ring

/-- Characteristic function of `isotropicStableKernel d α t 0` for $0 < \alpha < 2$ and $t > 0$. -/
theorem charFun_withDensity_isotropicStableKernel {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (isotropicStableKernel d α t 0 y))) ξ =
      Complex.exp (-(t * ‖ξ‖ ^ α : ℝ)) := by
  have hm := measurable_ofReal_isotropicStableKernel_slice (d := d) (t := t) hα0 hα2.le
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew1 : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (isotropicStableKernel d α t 0 y)).toReal •
        Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I)) =
      fun y ↦ ∫ s in Ioi (0 : ℝ),
        ((gaussianWholeSpaceKernel (2 * s) 0 y * stableSubDensity α t s : ℝ) : ℂ) *
          Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) := by
    ext y
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ gaussianWholeSpaceKernel (2 * s) 0 y * stableSubDensity α t s)
        (Ioi 0) volume := Integrable.of_integral_ne_zero (by
      rw [← isotropicStableKernel_of_lt_two hα2 ht]
      exact (isotropicStableKernel_pos hα0 hα2.le ht 0 y).ne')
    rw [ENNReal.toReal_ofReal (isotropicStableKernel_nonneg α t 0 y),
      isotropicStableKernel_of_lt_two hα2 ht, Complex.real_smul,
      show ((∫ s in Ioi (0 : ℝ), gaussianWholeSpaceKernel (2 * s) 0 y *
          stableSubDensity α t s : ℝ) : ℂ) = ∫ s in Ioi (0 : ℝ),
          ((gaussianWholeSpaceKernel (2 * s) 0 y * stableSubDensity α t s : ℝ) : ℂ) from
        (Complex.ofRealCLM.integral_comp_comm hint_s).symm, ← integral_mul_const]
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p ↦
    ((gaussianWholeSpaceKernel (2 * p.2) 0 p.1 * stableSubDensity α t p.2 : ℝ) : ℂ) *
      Complex.exp (((⟪p.1, ξ⟫ : ℝ) : ℂ) * Complex.I)
  have hg_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      gaussianWholeSpaceKernel (2 * p.2) 0 p.1) := by
    have h1 := (measurable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl).comp
      ((measurable_snd.const_mul (2 : ℝ)).prodMk
        ((measurable_const (a := (0 : _))).prodMk measurable_fst))
    simpa only [isotropicStableKernel_two, Function.comp_def] using h1
  have hF_meas : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp
      (hg_m.mul ((measurable_stableSubDensity α t).comp measurable_snd))).mul
      (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (continuous_fst.inner continuous_const).measurable).mul measurable_const))
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    have hnorm (p : EuclideanSpace ℝ (Fin d) × ℝ) :
        ‖F p‖ = gaussianWholeSpaceKernel (2 * p.2) 0 p.1 * stableSubDensity α t p.2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
        (gaussianWholeSpaceKernel_nonneg _ _ _) (stableSubDensity_nonneg α t p.2)),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_, ?_⟩
    · have hint_g : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          gaussianWholeSpaceKernel (2 * s) 0 y) volume := by
        simpa only [isotropicStableKernel_two] using
          integrable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl (by positivity) 0
      exact ((hint_g.mul_const (stableSubDensity α t s)).ofReal).mono'
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [hnorm (y, s)]; rfl)
    · refine (integrableOn_stableSubDensity α t).mono'
        hF_meas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (fun y ↦ ‖F (y, s)‖) = fun y ↦ gaussianWholeSpaceKernel (2 * s) 0 y *
          stableSubDensity α t s from funext fun y ↦ hnorm (y, s),
        integral_mul_const, integral_gaussianWholeSpaceKernel_eq_one (by positivity) 0, one_mul]
  rw [hrew1, integral_integral_swap hF_int]
  have hinner : ∀ s ∈ Ioi (0 : ℝ), (∫ y : EuclideanSpace ℝ (Fin d), F (y, s)) =
      ((Real.exp (-(‖ξ‖ ^ 2 * s)) * stableSubDensity α t s : ℝ) : ℂ) := by
    intro s (hs : 0 < s)
    have hgauss :=
      charFun_withDensity_gaussianWholeSpaceKernel (d := d) (by positivity : 0 < 2 * s) ξ
    have hm_g := measurable_ofReal_isotropicStableKernel_slice (d := d) (t := 2 * s)
      zero_lt_two le_rfl
    simp only [isotropicStableKernel_two] at hm_g
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm_g
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hgauss
    have hgauss' : ∫ y : EuclideanSpace ℝ (Fin d),
          (gaussianWholeSpaceKernel (2 * s) 0 y : ℂ) *
            Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(2 * s * ‖ξ‖ ^ 2 / 2 : ℝ)) := by
      rw [← hgauss]; exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (gaussianWholeSpaceKernel_nonneg _ _ _),
          Complex.real_smul])
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ F (y, s)) = fun y ↦ (stableSubDensity α t s : ℂ) *
        ((gaussianWholeSpaceKernel (2 * s) 0 y : ℂ) *
          Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I)) from funext fun y ↦ by
        dsimp only [F]; push_cast; ring,
      integral_const_mul, hgauss', ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1; ring_nf
  have hint_exp_sub : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(‖ξ‖ ^ 2 * s)) * stableSubDensity α t s) (Ioi 0) volume := by
    refine (integrableOn_stableSubDensity α t).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity α t)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α t s))]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg α t s)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖, hs.le]))
  have hexp : (‖ξ‖ ^ 2) ^ (α / 2) = ‖ξ‖ ^ α := by
    rcases eq_or_ne ‖ξ‖ 0 with h0 | hne
    · simp [h0, Real.zero_rpow (by linarith : α / 2 ≠ 0), Real.zero_rpow hα0.ne']
    · rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ξ)]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    show (∫ s in Ioi (0 : ℝ), ((Real.exp (-(‖ξ‖ ^ 2 * s)) * stableSubDensity α t s : ℝ) : ℂ)) =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-(‖ξ‖ ^ 2 * s)) * stableSubDensity α t s : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm hint_exp_sub,
    laplace_stableSubDensity hα0 hα2 ht (sq_nonneg ‖ξ‖), Complex.ofReal_exp, hexp,
    Complex.ofReal_neg]

namespace IsIsotropicStableLevyProcess

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}

/-- Exact Lebesgue transition density of `X t` (`t > 0`) for any isotropic $\alpha$-stable Lévy
process. -/
theorem map_eq_withDensity (h : IsIsotropicStableLevyProcess P X α C) {t : ℝ} (ht : 0 < t) :
    P.map (X t) = volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (if α = 2 then gaussianWholeSpaceKernel (2 * C * t) 0 y
        else isotropicStableKernel d α (C * t) 0 y)) := by
  have : IsProbabilityMeasure P := h.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X t)) :=
    isProb_map_of_meas (h.isLevyProcess.measurable_eval ht.le)
  rcases h.alpha_le_two.eq_or_lt with rfl | hαlt
  · have h2Ct : 0 < 2 * C * t := mul_pos (mul_pos two_pos h.scale_pos) ht
    have hprob := isProbabilityMeasure_withDensity_isotropicStableKernel (d := d) zero_lt_two le_rfl
      h2Ct
    simp only [isotropicStableKernel_two] at hprob
    have : IsProbabilityMeasure (volume.withDensity fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (if (2 : ℝ) = 2 then gaussianWholeSpaceKernel (2 * C * t) 0 y
          else isotropicStableKernel d 2 (C * t) 0 y)) := by simpa only [↓reduceIte] using hprob
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    simp only [↓reduceIte, h.charFun_map ht.le ξ,
      charFun_withDensity_gaussianWholeSpaceKernel h2Ct ξ, Real.rpow_two]
    rw [show 2 * C * t * ‖ξ‖ ^ 2 / 2 = t * C * ‖ξ‖ ^ 2 by ring]
  · have hCt : 0 < C * t := mul_pos h.scale_pos ht
    have hprob := isProbabilityMeasure_withDensity_isotropicStableKernel (d := d) h.alpha_pos
      hαlt.le hCt
    have : IsProbabilityMeasure (volume.withDensity fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (if α = 2 then gaussianWholeSpaceKernel (2 * C * t) 0 y
          else isotropicStableKernel d α (C * t) 0 y)) := by
      simpa only [hαlt.ne, ↓reduceIte] using hprob
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    simp only [hαlt.ne, ↓reduceIte, h.charFun_map ht.le ξ,
      charFun_withDensity_isotropicStableKernel h.alpha_pos hαlt hCt ξ]
    rw [show C * t * ‖ξ‖ ^ α = t * C * ‖ξ‖ ^ α by ring]

/-- Exact unit-time Lebesgue density `stableTimeOneDensity d α C` for `P.map (X 1)`. -/
theorem map_one_eq_withDensity (h : IsIsotropicStableLevyProcess P X α C) :
    P.map (X 1) = volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (stableTimeOneDensity d α C y)) := by
  convert h.map_eq_withDensity zero_lt_one using 4; simp only [stableTimeOneDensity_def, mul_one]

/-- Self-similarity: `X (c * t)` has the law of `c ^ (1 / α) • X t` for all `c, t ≥ 0`. -/
theorem map_mul_eq_map_smul (h : IsIsotropicStableLevyProcess P X α C) {c t : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    P.map (X (c * t)) = (P.map (X t)).map (fun x : EuclideanSpace ℝ (Fin d) ↦ c ^ (1 / α) • x) := by
  have : IsProbabilityMeasure P := h.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X (c * t))) :=
    isProb_map_of_meas (h.isLevyProcess.measurable_eval (mul_nonneg hc ht))
  have : IsProbabilityMeasure (P.map (X t)) :=
    isProb_map_of_meas (h.isLevyProcess.measurable_eval ht)
  have : IsProbabilityMeasure
      ((P.map (X t)).map (fun x : EuclideanSpace ℝ (Fin d) ↦ c ^ (1 / α) • x)) :=
    isProb_map_of_meas (continuous_const_smul _).measurable
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_map_smul, h.charFun_map (mul_nonneg hc ht), h.charFun_map ht, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hc _),
    Real.mul_rpow (Real.rpow_nonneg hc _) (norm_nonneg ξ), ← Real.rpow_mul hc,
    one_div_mul_cancel h.alpha_pos.ne', Real.rpow_one,
    show t * C * (c * ‖ξ‖ ^ α) = c * t * C * ‖ξ‖ ^ α by ring]

/-- Self-similarity specialization: `X t` has the law of `t ^ (1 / α) • X 1` for all `t ≥ 0`. -/
theorem map_eq_smul_map_one (h : IsIsotropicStableLevyProcess P X α C) {t : ℝ} (ht : 0 ≤ t) :
    P.map (X t) = (P.map (X 1)).map (fun x : EuclideanSpace ℝ (Fin d) ↦ t ^ (1 / α) • x) := by
  simpa only [mul_one] using h.map_mul_eq_map_smul ht zero_le_one

/-- Symmetry of marginals: `-X t` has the same law as `X t` for every `t ≥ 0`. -/
theorem map_neg (h : IsIsotropicStableLevyProcess P X α C) {t : ℝ} (ht : 0 ≤ t) :
    P.map (fun ω ↦ -X t ω) = P.map (X t) := by
  have : IsProbabilityMeasure P := h.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (fun ω ↦ -X t ω)) :=
    isProb_map_of_meas (h.isLevyProcess.measurable_eval ht).neg
  have : IsProbabilityMeasure (P.map (X t)) :=
    isProb_map_of_meas (h.isLevyProcess.measurable_eval ht)
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hneg : (fun ω ↦ -X t ω) = Neg.neg ∘ X t := rfl
  have hsmul : (Neg.neg : EuclideanSpace ℝ (Fin d) → _) = ((-1 : ℝ) • ·) := funext fun _ ↦ by simp
  rw [hneg, ← Measure.map_map measurable_neg (h.isLevyProcess.measurable_eval ht),
    hsmul, charFun_map_smul, h.charFun_map ht, h.charFun_map ht]; simp

end IsIsotropicStableLevyProcess

/-- Density self-similarity scaling for `stableTimeOneDensity` at any positive time `t > 0`. -/
theorem stableTimeOneDensity_scale {d : ℕ} {α C t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C)
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    (if α = 2 then gaussianWholeSpaceKernel (2 * C * t) 0 x
      else isotropicStableKernel d α (C * t) 0 x) =
      t ^ (-(d : ℝ) / α) * stableTimeOneDensity d α C (t ^ (-1 / α) • x) := by
  have hscale_heat (r a : ℝ) (hr : 0 < r) (ha : 0 < a) (z : EuclideanSpace ℝ (Fin d)) :
      gaussianWholeSpaceKernel (2 * r * a) 0 z =
        r ^ (-(d : ℝ) / 2) * gaussianWholeSpaceKernel (2 * a) 0 (r ^ (-(1 / 2 : ℝ)) • z) := by
    rw [gaussianWholeSpaceKernel_of_pos (by positivity),
      gaussianWholeSpaceKernel_of_pos (by positivity), zero_sub, zero_sub, TauCeti.heatKernel_neg,
      show 2 * r * a / 2 = r * a by ring, show 2 * a / 2 = a by ring,
      TauCeti.heatKernel_mul_eq_mul_heatKernel_smul hr.le, finrank_euclideanSpace_fin,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, TauCeti.heatKernel_neg]
    congr 2; ring
  rcases hα2.eq_or_lt with rfl | hαlt
  · simp only [↓reduceIte, stableTimeOneDensity_two]
    simpa [neg_div, show 2 * t * C = 2 * C * t by ring] using hscale_heat t C ht hC x
  · simp only [hαlt.ne, ↓reduceIte, stableTimeOneDensity_of_lt_two hαlt]
    rw [isotropicStableKernel_eq_scaled_integral hα0 hαlt (mul_pos hC ht),
      isotropicStableKernel_eq_scaled_integral hα0 hαlt hC, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hmul : (C * t) ^ (2 / α) * s = t ^ (2 / α) * (C ^ (2 / α) * s) := by
      rw [Real.mul_rpow hC.le ht.le]; ring
    rw [mul_assoc, hmul, ← mul_assoc 2 (t ^ (2 / α)) _, hscale_heat (t ^ (2 / α))
      (C ^ (2 / α) * s) (Real.rpow_pos_of_pos ht _) (by positivity) x,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      show (2 / α) * (-(d : ℝ) / 2) = -(d : ℝ) / α by field_simp [hα0.ne'],
      show (2 / α) * -(1 / 2 : ℝ) = -1 / α by field_simp [hα0.ne'],
      mul_assoc, mul_assoc 2 (C ^ (2 / α)) s]

end DensityAndCharFun

/-! ### Canonical Brownian ($\alpha = 2$) and Subordinated Brownian ($0 < \alpha \le 2$) -/

section CanonicalWitnesses

private lemma tendsto_measure_norm_sub_gt_of_isCadlag {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → E}
    (hmeas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) (hzero : ∀ ω, X 0 ω = 0)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω))
    (hstat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → P.map (fun ω ↦ X t ω - X s ω) = P.map (X (t - s)))
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := by
  have hlim0 : Tendsto (fun u : ℝ ↦ ∫ ω, min (‖X u ω‖ / ε) 1 ∂P) (𝓝[Ici 0] 0) (𝓝 0) := by
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun u : ℝ ↦ min (‖X u ω‖ / ε) 1) (𝓝[Ici 0] 0) (𝓝 0) :=
      ae_of_all _ fun ω ↦ by
        have hrc : ContinuousWithinAt (fun u : ℝ ↦ X u ω) (Ici 0) 0 := by
          rw [Metric.continuousWithinAt_iff]; intro δ hδ
          obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp
            ((continuousWithinAt_Ioi_of_isCadlag (f := fun u ↦ X u ω) (hcad ω) le_rfl).tendsto
              (Metric.ball_mem_nhds _ hδ))
          exact ⟨η, hη, fun u (hu : 0 ≤ u) hdist ↦ eq_or_lt_of_le hu |>.elim
            (fun h0 ↦ by simpa [← h0, hzero ω] using hδ) (fun hp ↦ hball ⟨hdist, hp⟩)⟩
        simpa [hzero ω] using
          ((hrc.tendsto.norm).div_const ε).min (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := P) (l := 𝓝[Ici (0 : ℝ)] 0)
      (F := fun u ω ↦ min (‖X u ω‖ / ε) 1) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 ≤ u)
          exact (((hmeas hu).norm.div_const ε).min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (div_nonneg (norm_nonneg _) hε.le) zero_le_one)]
        exact min_le_right _ _) (integrable_const (1 : ℝ)) hpt
  have hreal0 : Tendsto (fun u : ℝ ↦ P.real {ω | ε < ‖X u ω‖}) (𝓝[Ici 0] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 ≤ u)
    have hsub : {ω | ε < ‖X u ω‖} ⊆ {ω | (1 : ℝ) ≤ min (‖X u ω‖ / ε) 1} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢; exact le_min ((one_le_div hε).mpr hω.le) le_rfl
    have hmul := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun ω ↦ le_min (div_nonneg (norm_nonneg _) hε.le) zero_le_one)
      ((integrable_const (1 : ℝ)).mono'
        ((((hmeas hu).norm.div_const ε).min measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (div_nonneg (norm_nonneg _) hε.le) zero_le_one)]
          exact min_le_right _ _)) 1
    rw [one_mul] at hmul; exact (measureReal_mono hsub).trans hmul
  have heq : ∀ s ∈ Ici (0 : ℝ), P {ω | ε < ‖X s ω - X t ω‖} =
      ENNReal.ofReal (P.real {ω | ε < ‖X |s - t| ω‖}) := fun s (hhs : 0 ≤ s) ↦ by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rcases le_total s t with hst | hts
    · rw [show {ω | ε < ‖X s ω - X t ω‖} = (fun ω ↦ X t ω - X s ω) ⁻¹' {y : E | ε < ‖y‖} from
          by ext ω; simp [norm_sub_rev],
        ← Measure.map_apply ((hmeas ht).fun_sub (hmeas hhs))
          (measurableSet_lt measurable_const measurable_norm),
        hstat hhs hst, Measure.map_apply (hmeas (sub_nonneg.mpr hst))
          (measurableSet_lt measurable_const measurable_norm),
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; rfl
    · rw [show {ω | ε < ‖X s ω - X t ω‖} = (fun ω ↦ X s ω - X t ω) ⁻¹' {y : E | ε < ‖y‖} from rfl,
        ← Measure.map_apply ((hmeas hhs).fun_sub (hmeas ht))
          (measurableSet_lt measurable_const measurable_norm),
        hstat ht hts, Measure.map_apply (hmeas (sub_nonneg.mpr hts))
          (measurableSet_lt measurable_const measurable_norm),
        abs_of_nonneg (sub_nonneg.mpr hts)]; rfl
  have hlim_abs₀ : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝[Ici 0] t) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := t))).abs.tendsto t).mono_left
      (nhdsWithin_le_nhds (s := Ici 0))
  have hfin := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hreal0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_abs₀
      (Eventually.of_forall fun _ ↦ abs_nonneg _)))
  simp only [Function.comp_def, ENNReal.ofReal_zero] at hfin
  exact hfin.congr'
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (heq s hs).symm))

end CanonicalWitnesses

end ProbabilityTheory

namespace TauCeti.Probability.IsBrownianVector

open ProbabilityTheory

/-- A `Fin d`-indexed family of independent continuous Brownian motions starting identically at `0`
yields a canonical `EuclideanSpace ℝ (Fin d)`-valued isotropic `2`-stable Lévy process with scale
`C = 1 / 2`. -/
theorem isIsotropicStableLevyProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W P)
    (hmeas : ∀ i (t : ℝ≥0), Measurable (W i t)) (hcont : ∀ i ω, Continuous (fun t ↦ W i t ω))
    (hzero : ∀ i ω, W i 0 ω = 0) :
    IsIsotropicStableLevyProcess P
      (fun t ω ↦ WithLp.toLp 2 (fun i ↦ W i (Real.toNNReal t) ω)) 2 (1 / 2) := by
  let X : ℝ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ WithLp.toLp 2 (fun i ↦ W i (Real.toNNReal t) ω)
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hX_meas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t) := fun t _ ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hmeas i (Real.toNNReal t))
  have hX_zero : ∀ ω, X 0 ω = 0 := fun ω ↦ by ext i; simp [X, hzero i ω]
  have hX_cad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω) := fun ω ↦
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦
      (hcont i ω).comp (continuous_real_toNNReal.comp NNReal.continuous_coe))).isCadlag
  have hchar_toLp : ∀ (V : Fin d → Ω → ℝ), (∀ i, Measurable (V i)) → iIndepFun V P →
      ∀ (v : ℝ≥0), (∀ i, HasLaw (V i) (gaussianReal 0 v) P) →
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ V i ω))) ξ =
          Complex.exp (-((v : ℝ) * (1 / 2) * ‖ξ‖ ^ 2 : ℝ)) := by
    intro V hVm hVi v hVlaw ξ
    rw [(iIndepFun_iff_charFun_pi (fun i ↦ (hVm i).aemeasurable)).mp hVi ξ]
    have hprod : ∏ i : Fin d, charFun (P.map (V i)) (ξ i) =
        ∏ i : Fin d, Complex.exp (-((v : ℝ) * (ξ i) ^ 2 / 2 : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [(hVlaw i).map_eq, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_neg]
    rw [hprod, ← Complex.exp_sum]; congr 1
    simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
    congr 1; rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]; ring
  have hX_char : ∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin d),
      charFun (P.map (X t)) ξ = Complex.exp (-(t * (1 / 2) * ‖ξ‖ ^ (2 : ℝ) : ℝ)) := fun t ht ξ ↦ by
    simpa only [X, Real.coe_toNNReal t ht, Real.rpow_two] using
      hchar_toLp (fun i ω ↦ W i (Real.toNNReal t) ω) (fun i ↦ hmeas i _)
        (hW.toIsPreBrownianVector.iIndepFun_eval _) (Real.toNNReal t)
        (fun i ↦ (hW.isPreBrownianReal i).hasLaw_eval _) ξ
  have hX_stat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      P.map (fun ω ↦ X t ω - X s ω) = P.map (X (t - s)) := by
    intro s t hs hst
    have hst_nn : (Real.toNNReal s : ℝ≥0) ≤ Real.toNNReal t := Real.toNNReal_le_toNNReal hst
    have : IsProbabilityMeasure (P.map (fun ω ↦ X t ω - X s ω)) :=
      isProb_map_of_meas ((hX_meas (hs.trans hst)).sub (hX_meas hs))
    have : IsProbabilityMeasure (P.map (X (t - s))) :=
      isProb_map_of_meas (hX_meas (sub_nonneg.mpr hst))
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    have hsub_eq : (fun ω ↦ X t ω - X s ω) =
        fun ω ↦ WithLp.toLp 2 (fun i ↦ W i (Real.toNNReal t) ω - W i (Real.toNNReal s) ω) := rfl
    rw [hsub_eq, hchar_toLp (fun i ω ↦ W i (Real.toNNReal t) ω - W i (Real.toNNReal s) ω)
        (fun i ↦ (hmeas i _).sub (hmeas i _)) (hW.toIsPreBrownianVector.iIndepFun_sub _ _)
        (Real.toNNReal t - Real.toNNReal s)
        (fun i ↦ (hW.isPreBrownianReal i).hasLaw_sub_of_le hst_nn) ξ,
      hX_char (t - s) (sub_nonneg.mpr hst) ξ, NNReal.coe_sub hst_nn,
      Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs, Real.rpow_two]
  have hX_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ X (t : ℝ)) P := by
    intro n t ht
    let Δ : Fin d → Fin n → Ω → ℝ := fun i k ω ↦ W i (t k.succ) ω - W i (t k.castSucc) ω
    have hΔm : ∀ i k, Measurable (Δ i k) := fun i k ↦ (hmeas i _).sub (hmeas i _)
    have h1 : iIndepFun (fun i ω ↦ (Δ i · ω)) P := hW.iIndepFun.comp
      (fun _ (f : ℝ≥0 → ℝ) (k : Fin n) ↦ f (t k.succ) - f (t k.castSucc))
      (fun _ ↦ measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
    have hprod : iIndepFun (fun (p : Fin d × Fin n) ω ↦ Δ p.1 p.2 ω) P :=
      iIndepFun_uncurry' hΔm h1 fun i ↦ (hW.isPreBrownianReal i).hasIndepIncrements n t ht
    let Y : Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ X (t k.succ : ℝ) ω - X (t k.castSucc : ℝ) ω
    have hYm : ∀ k, Measurable (Y k) := fun k ↦
      (hX_meas (t k.succ).val_nonneg).sub (hX_meas (t k.castSucc).val_nonneg)
    rw [iIndepFun_iff_charFun_pi (fun k ↦ (hYm k).aemeasurable)]
    intro ξ
    let η : EuclideanSpace ℝ (Fin d × Fin n) := WithLp.toLp 2 (fun p ↦ ξ p.2 p.1)
    have hinner : ∀ ω, ⟪WithLp.toLp 2 (fun k ↦ Y k ω), ξ⟫ =
        ⟪WithLp.toLp 2 (fun p : Fin d × Fin n ↦ Δ p.1 p.2 ω), η⟫ := fun ω ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, η, Y, Δ, X,
        Real.toNNReal_coe]; rw [Fintype.sum_prod_type_right]; rfl
    have hm1 : Measurable (fun ω ↦ WithLp.toLp 2 (fun k ↦ Y k ω)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).measurable.comp
        (measurable_pi_iff.mpr hYm)
    have hm2 : Measurable (fun ω ↦ WithLp.toLp 2 (fun p : Fin d × Fin n ↦ Δ p.1 p.2 ω)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin n ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun p ↦ hΔm p.1 p.2)
    have hlhs : charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun k ↦ Y k ω))) ξ =
        charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun p : Fin d × Fin n ↦ Δ p.1 p.2 ω))) η := by
      rw [charFun_apply, charFun_apply, integral_map hm1.aemeasurable (by fun_prop),
        integral_map hm2.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [hinner ω])
    rw [hlhs, (iIndepFun_iff_charFun_pi (fun p ↦ (hΔm p.1 p.2).aemeasurable)).mp hprod η,
      Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hind_k : iIndepFun (fun i ω ↦ Δ i k ω) P := hW.iIndepFun.comp
      (fun _ (f : ℝ≥0 → ℝ) ↦ f (t k.succ) - f (t k.castSucc))
      (fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
    have hY_eq : Y k = fun ω ↦ WithLp.toLp 2 (fun i ↦ Δ i k ω) := by
      ext ω i; simp [Y, Δ, X, Real.toNNReal_coe]
    rw [hY_eq, (iIndepFun_iff_charFun_pi (fun i ↦ (hΔm i k).aemeasurable)).mp hind_k (ξ k)]
  exact ⟨⟨⟨inferInstance, hX_meas, ae_of_all _ hX_zero, hX_ind, hX_stat, fun t ht ε hε ↦
    tendsto_measure_norm_sub_gt_of_isCadlag hX_meas hX_zero hX_cad hX_stat ht hε⟩,
    hX_cad, hX_zero⟩, zero_lt_two, le_rfl, by norm_num, hX_char⟩

/-- Every `Fin d`-indexed `IsBrownianVector` family with measurable time slices admits a pathwise
continuous, zero-started modification that is an isotropic `2`-stable Lévy process of scale
`1 / 2`. -/
theorem exists_isIsotropicStableLevyProcess_modification {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W P) (hmeas : ∀ i (t : ℝ≥0), Measurable (W i t)) :
    ∃ X : ℝ → Ω → EuclideanSpace ℝ (Fin d),
      (∀ t ≥ 0, X t =ᵐ[P] fun ω ↦ WithLp.toLp 2 (fun i ↦ W i (Real.toNNReal t) ω)) ∧
      IsIsotropicStableLevyProcess P X 2 (1 / 2) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin d, Continuous (fun t ↦ W i t ω) ∧ W i 0 ω = 0 := by
    rw [ae_all_iff]
    exact fun i ↦ (hW.ae_continuous i).and (hW.eval_zero_ae_eq_zero i)
  obtain ⟨N, hN_sub, hNm, hNP⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  have hnotN : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hNP
  have hgood : ∀ {ω}, ω ∉ N → ∀ i : Fin d, Continuous (fun t ↦ W i t ω) ∧ W i 0 ω = 0 :=
    fun hω ↦ by_contra fun hbad ↦ hω (hN_sub hbad)
  classical
  let W' : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ if ω ∈ N then 0 else W i t ω
  have hW'_pre : IsPreBrownianVector W' P :=
    hW.toIsPreBrownianVector.congr fun i s ↦ hnotN.mono fun ω hω ↦ by simp [W', hω]
  have hW'_cont : ∀ i ω, Continuous (fun t ↦ W' i t ω) := fun i ω ↦ by
    by_cases hω : ω ∈ N <;> [simp [W', hω, continuous_const]; simpa [W', hω] using (hgood hω i).1]
  have hW'_zero : ∀ i ω, W' i 0 ω = 0 := fun i ω ↦ by
    by_cases hω : ω ∈ N <;> [simp [W', hω]; simpa [W', hω] using (hgood hω i).2]
  refine ⟨fun t ω ↦ WithLp.toLp 2 (fun i ↦ W' i (Real.toNNReal t) ω), fun t _ ↦
      hnotN.mono fun ω hω ↦ by ext i; simp [W', hω],
    isIsotropicStableLevyProcess
      ⟨hW'_pre, fun i ↦ Eventually.of_forall (hW'_cont i)⟩
      (fun i t ↦ Measurable.ite hNm measurable_const (hmeas i t)) hW'_cont hW'_zero⟩

end TauCeti.Probability.IsBrownianVector

namespace ProbabilityTheory

section CanonicalWitnesses

/-- Canonical $d$-dimensional standard Brownian motion `piGluedWienerProcess (Fin d)` under
`piGluedWienerMeasure (Fin d)` is an isotropic `2`-stable Lévy process with scale `1 / 2`. -/
theorem isIsotropicStableLevyProcess_piGluedWienerProcess (d : ℕ) :
    IsIsotropicStableLevyProcess (piGluedWienerMeasure (Fin d))
      (fun t ω ↦ WithLp.toLp 2 (fun i ↦ piGluedWienerProcess (Fin d) i (Real.toNNReal t) ω))
      2 (1 / 2) :=
  (isBrownianVector_piGluedWienerProcess (Fin d)).isIsotropicStableLevyProcess
    (fun i t ↦ (measurable_gluedWienerProcess t).comp (measurable_pi_apply i))
    (fun i ω ↦ continuous_gluedWienerProcess (ω i)) (fun i ω ↦ gluedWienerProcess_zero (ω i))

/-- Canonical zeroed subordinated Brownian path process on `StablePathSpace d`:
`stablePathEval d α t ω - stablePathEval d α 0 ω`, vanishing identically at `t = 0`, everywhere
càdlàg on `[0, ∞)`, and a.s. equal to `stablePathEval d α` under `stablePathMeasure d α 0`. -/
def canonicalStableProcess (d : ℕ) (α t : ℝ) (ω : StablePathSpace d) :
    EuclideanSpace ℝ (Fin d) := stablePathEval d α t ω - stablePathEval d α 0 ω

theorem canonicalStableProcess_def (d : ℕ) (α t : ℝ) (ω : StablePathSpace d) :
    canonicalStableProcess d α t ω = stablePathEval d α t ω - stablePathEval d α 0 ω := rfl

@[simp]
theorem canonicalStableProcess_zero (d : ℕ) (α : ℝ) (ω : StablePathSpace d) :
    canonicalStableProcess d α 0 ω = 0 := by simp [canonicalStableProcess_def]

theorem canonicalStableProcess_ae_eq {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∀ᵐ ω ∂(stablePathMeasure d α 0), ∀ t : ℝ,
      canonicalStableProcess d α t ω = stablePathEval d α t ω := by
  filter_upwards [stablePathEval_zero_ae hα0 hα2 0] with ω hω t
  simp [canonicalStableProcess_def, hω]

theorem isCadlag_canonicalStableProcess (d : ℕ) (α : ℝ) (ω : StablePathSpace d) :
    IsCadlag (fun t : ℝ≥0 ↦ canonicalStableProcess d α (t : ℝ) ω) := by
  have hcad : IsCadlag (fun t : ℝ≥0 ↦ stablePathEval d α (t : ℝ) ω) := by
    refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
    · exact (continuousWithinAt_stablePathEval d α ω t₀.val_nonneg).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t); exact ht.le))
    · rcases eq_or_lt_of_le t₀.val_nonneg with ht0 | htpos
      · refine ⟨stablePathEval d α 0 ω, fun s _ ↦ ?_⟩
        have h0 : t₀ = 0 := Nonneg.ext ht0.symm; subst h0
        rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨univ, univ_mem, fun y ⟨_, hy⟩ ↦ absurd hy (not_lt_of_ge (bot_le : (0 : ℝ≥0) ≤ y))⟩
      · obtain ⟨L, hL⟩ := exists_leftLimit_stablePathEval d α ω htpos
        exact ⟨L, hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀); exact ht))⟩
  exact hcad.sub IsCadlag.const

theorem measurable_canonicalStableProcess (d : ℕ) (α t : ℝ) :
    Measurable (canonicalStableProcess d α t) :=
  (measurable_stablePathEval d α t).sub (measurable_stablePathEval d α 0)

private lemma stablePathMeasure_markov_mul_complex {d : ℕ} {α s t CH Cg : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hs : 0 ≤ s) (ht : 0 < t)
    {H : StablePathSpace d → ℂ} (hH : Measurable[stableFiltrationPlus d α s] H)
    (hHb : ∀ ω, ‖H ω‖ ≤ CH) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Measurable g)
    (hgb : ∀ y, ‖g y‖ ≤ Cg) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, H ω * g (stablePathEval d α (s + t) ω) ∂(stablePathMeasure d α x) =
      ∫ ω, H ω * (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y)
        ∂(stablePathMeasure d α x) := by
  let μ := stablePathMeasure d α x
  have hHm : Measurable H := hH.mono (stableFiltrationPlus_le d α s) le_rfl
  have hint_g : ∀ z, Integrable (fun y ↦ (isotropicStableKernel d α t z y : ℂ) * g y) volume :=
    fun z ↦ ((integrable_isotropicStableKernel hα0 hα2 ht z).mul_const (max Cg 0)).mono'
      (((Complex.continuous_ofReal.measurable.comp ((measurable_isotropicStableKernel hα0 hα2).comp
        ((measurable_const (a := t)).prodMk
          ((measurable_const (a := z)).prodMk measurable_id)))).mul hg).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (isotropicStableKernel_nonneg α t z y)]
        exact mul_le_mul_of_nonneg_left ((hgb y).trans (le_max_left Cg 0))
          (isotropicStableKernel_nonneg α t z y))
  have hK_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ y, (isotropicStableKernel d α t z y : ℂ) * g y) :=
    ((Complex.continuous_ofReal.measurable.comp ((measurable_isotropicStableKernel hα0 hα2).comp
      ((measurable_const (a := t)).prodMk measurable_id))).mul
        (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hK_bd : ∀ z, ‖∫ y, (isotropicStableKernel d α t z y : ℂ) * g y‖ ≤ max Cg 0 := fun z ↦
    (norm_integral_le_integral_norm _).trans <| by
      calc ∫ y, ‖(isotropicStableKernel d α t z y : ℂ) * g y‖
          ≤ ∫ y, isotropicStableKernel d α t z y * max Cg 0 :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrable_isotropicStableKernel hα0 hα2 ht z).mul_const _) (ae_of_all _ fun y ↦ by
                dsimp only; rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (isotropicStableKernel_nonneg α t z y)]
                exact mul_le_mul_of_nonneg_left ((hgb y).trans (le_max_left Cg 0))
                  (isotropicStableKernel_nonneg α t z y))
        _ = max Cg 0 := by
            rw [integral_mul_const, integral_isotropicStableKernel_eq_one hα0 hα2 ht z, one_mul]
  have hint_prod {F : Type} [NormedAddCommGroup F] [MeasurableSpace F]
      [SecondCountableTopology F] [BorelSpace F] (f : StablePathSpace d → F)
      (hm : Measurable f) (hb : ∀ ω, ‖f ω‖ ≤ max CH 0 * max Cg 0) : Integrable f μ :=
    (integrable_const (max CH 0 * max Cg 0)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hint_L : Integrable (fun ω ↦ H ω * g (stablePathEval d α (s + t) ω)) μ :=
    hint_prod (F := ℂ) _ (hHm.mul (hg.comp (measurable_stablePathEval d α (s + t)))) fun ω ↦ by
      rw [norm_mul]; exact mul_le_mul ((hHb ω).trans (le_max_left CH 0))
        ((hgb _).trans (le_max_left Cg 0)) (norm_nonneg (g _)) (le_max_right CH 0)
  have hint_R : Integrable (fun ω ↦
      H ω * (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y)) μ :=
    hint_prod (F := ℂ) _ (hHm.mul (hK_meas.comp (measurable_stablePathEval d α s))) fun ω ↦ by
      rw [norm_mul]; exact mul_le_mul ((hHb ω).trans (le_max_left CH 0)) (hK_bd _)
        (norm_nonneg (∫ _, _)) (le_max_right CH 0)
  have hpart (L₁ L₂ : ℂ →L[ℝ] ℝ) (hL₁ : ∀ z, ‖L₁ z‖ ≤ ‖z‖) (hL₂ : ∀ z, ‖L₂ z‖ ≤ ‖z‖) :
      Integrable (fun ω ↦ L₁ (H ω) * L₂ (g (stablePathEval d α (s + t) ω))) μ ∧
      Integrable (fun ω ↦ L₁ (H ω) *
        L₂ (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y)) μ ∧
      ∫ ω, L₁ (H ω) * L₂ (g (stablePathEval d α (s + t) ω)) ∂μ =
        ∫ ω, L₁ (H ω) *
          L₂ (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y) ∂μ := by
    have hK_eq : ∀ z, L₂ (∫ y, (isotropicStableKernel d α t z y : ℂ) * g y) =
        ∫ y, isotropicStableKernel d α t z y * L₂ (g y) := fun z ↦ by
      rw [← L₂.integral_comp_comm (hint_g z)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        change L₂ ((isotropicStableKernel d α t z y : ℝ) • g y) = _; rw [map_smul, smul_eq_mul])
    refine ⟨hint_prod (F := ℝ) (fun ω ↦ L₁ (H ω) * L₂ (g (stablePathEval d α (s + t) ω)))
        ((L₁.continuous.measurable.comp hHm).mul
          ((L₂.continuous.measurable.comp hg).comp (measurable_stablePathEval d α (s + t))))
        (fun ω ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hL₁ _).trans ((hHb ω).trans (le_max_left CH 0)))
            ((hL₂ _).trans ((hgb _).trans (le_max_left Cg 0))) (norm_nonneg (L₂ _))
            (le_max_right CH 0)),
      hint_prod (F := ℝ) (fun ω ↦ L₁ (H ω) *
          L₂ (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y))
        ((L₁.continuous.measurable.comp hHm).mul
          (L₂.continuous.measurable.comp (hK_meas.comp (measurable_stablePathEval d α s))))
        (fun ω ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hL₁ _).trans ((hHb ω).trans (le_max_left CH 0)))
            ((hL₂ _).trans (hK_bd _)) (norm_nonneg (L₂ _)) (le_max_right CH 0)), ?_⟩
    simp_rw [hK_eq]
    exact stablePathMeasure_markovPlus_mul hα0 hα2 hs ht
      (L₁.continuous.measurable.comp hH) (fun ω ↦ (hL₁ _).trans (hHb ω))
      (L₂.continuous.measurable.comp hg) (fun y ↦ (hL₂ _).trans (hgb y)) x
  have hre1 (z : ℂ) : ‖Complex.reCLM z‖ ≤ ‖z‖ :=
    (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm z)
  have him1 (z : ℂ) : ‖Complex.imCLM z‖ ≤ ‖z‖ :=
    (Real.norm_eq_abs _).le.trans (Complex.abs_im_le_norm z)
  obtain ⟨hLr1, hRr1, hrr⟩ := hpart Complex.reCLM Complex.reCLM hre1 hre1
  obtain ⟨hLr2, hRr2, hii⟩ := hpart Complex.imCLM Complex.imCLM him1 him1
  obtain ⟨hLi1, hRi1, hri⟩ := hpart Complex.reCLM Complex.imCLM hre1 him1
  obtain ⟨hLi2, hRi2, hir⟩ := hpart Complex.imCLM Complex.reCLM him1 hre1
  apply Complex.ext
  · rw [show (∫ ω, H ω * g (stablePathEval d α (s + t) ω) ∂μ).re =
        Complex.reCLM (∫ ω, H ω * g (stablePathEval d α (s + t) ω) ∂μ) from rfl,
      ← Complex.reCLM.integral_comp_comm hint_L,
      show (∫ ω, H ω * (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y)
          ∂μ).re = Complex.reCLM (∫ ω, H ω *
          (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y) ∂μ) from rfl,
      ← Complex.reCLM.integral_comp_comm hint_R]
    simp_rw [Complex.reCLM_apply, Complex.mul_re]
    exact (integral_sub hLr1 hLr2).trans (by rw [hrr, hii, ← integral_sub hRr1 hRr2]; rfl)
  · rw [show (∫ ω, H ω * g (stablePathEval d α (s + t) ω) ∂μ).im =
        Complex.imCLM (∫ ω, H ω * g (stablePathEval d α (s + t) ω) ∂μ) from rfl,
      ← Complex.imCLM.integral_comp_comm hint_L,
      show (∫ ω, H ω * (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y)
          ∂μ).im = Complex.imCLM (∫ ω, H ω *
          (∫ y, (isotropicStableKernel d α t (stablePathEval d α s ω) y : ℂ) * g y) ∂μ) from rfl,
      ← Complex.imCLM.integral_comp_comm hint_R]
    simp_rw [Complex.imCLM_apply, Complex.mul_im]
    exact (integral_add hLi1 hLi2).trans (by rw [hri, hir, ← integral_add hRi1 hRi2]; rfl)

/-- The canonical subordinated Brownian path process `canonicalStableProcess d α` under
`stablePathMeasure d α 0` is an isotropic $\alpha$-stable Lévy process for every $\alpha \in (0, 2]$
with scale `C = 1 / 2` when $\alpha = 2$ and `C = 1` when $\alpha < 2$. -/
theorem isIsotropicStableLevyProcess_canonicalStableProcess {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    IsIsotropicStableLevyProcess (stablePathMeasure d α 0) (canonicalStableProcess d α) α
      (if α = 2 then 1 / 2 else 1) := by
  let μ := stablePathMeasure d α 0
  let C : ℝ := if α = 2 then 1 / 2 else 1
  let X := canonicalStableProcess d α
  let E := stablePathEval d α
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ y ↦ Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I)
  have hC_pos : 0 < C := by dsimp [C]; split_ifs <;> norm_num
  have hφ_m : ∀ ξ, Measurable (φ ξ) := fun ξ ↦ Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      (continuous_id.inner continuous_const).measurable).mul measurable_const)
  have hφ_norm : ∀ ξ y, ‖φ ξ y‖ = 1 := fun ξ y ↦ Complex.norm_exp_ofReal_mul_I _
  have hker_char : ∀ {r : ℝ}, 0 < r → ∀ (z ξ : EuclideanSpace ℝ (Fin d)),
      ∫ y, (isotropicStableKernel d α r z y : ℂ) * φ ξ y =
        φ ξ z * Complex.exp (-(r * C * ‖ξ‖ ^ α : ℝ)) := by
    intro r hr z ξ
    rw [← integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y ↦ (isotropicStableKernel d α r z y : ℂ) * φ ξ y) z]
    have htrans (u : EuclideanSpace ℝ (Fin d)) :
        (isotropicStableKernel d α r z (z + u) : ℂ) * φ ξ (z + u) =
          φ ξ z * ((isotropicStableKernel d α r 0 u : ℂ) * φ ξ u) := by
      have hk : isotropicStableKernel d α r z (z + u) =
          isotropicStableKernel d α r 0 u := by
        simpa [zero_add, add_comm] using isotropicStableKernel_translate α r 0 u z
      simp only [φ, hk, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    simp_rw [htrans, integral_const_mul]; congr 1
    have hm := measurable_ofReal_isotropicStableKernel_slice (d := d) (t := r) hα0 hα2
    have heval : ∫ u, (isotropicStableKernel d α r 0 u : ℂ) * φ ξ u =
        charFun (volume.withDensity fun u ↦
          ENNReal.ofReal (isotropicStableKernel d α r 0 u)) ξ := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (isotropicStableKernel_nonneg α r 0 u), Complex.real_smul])
    rw [heval]
    rcases hα2.eq_or_lt with rfl | hαlt
    · simp only [isotropicStableKernel_two, C, ↓reduceIte,
        charFun_withDensity_gaussianWholeSpaceKernel hr ξ, Real.rpow_two]
      rw [show r * (1 / 2) * ‖ξ‖ ^ 2 = r * ‖ξ‖ ^ 2 / 2 by ring]
    · simp only [C, hαlt.ne, ↓reduceIte, mul_one,
        charFun_withDensity_isotropicStableKernel hα0 hαlt hr ξ]
  have hjoint : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
      ∀ ξ : Fin n → EuclideanSpace ℝ (Fin d),
      ∫ ω, ∏ k : Fin n, φ (ξ k) (X (t k.succ : ℝ) ω - X (t k.castSucc : ℝ) ω) ∂μ =
        ∏ k : Fin n, Complex.exp (-(((t k.succ : ℝ) - (t k.castSucc : ℝ)) * C *
          ‖ξ k‖ ^ α : ℝ)) := by
    intro n; induction n with
    | zero => intro _ _ _; simp
    | succ n ih =>
      intro t ht ξ
      have hinc_eq (k : Fin (n + 1)) (ω : StablePathSpace d) :
          X (t k.succ : ℝ) ω - X (t k.castSucc : ℝ) ω =
            E (t k.succ : ℝ) ω - E (t k.castSucc : ℝ) ω := by
        simp [X, E, canonicalStableProcess_def]
      simp_rw [hinc_eq, Fin.prod_univ_castSucc]
      let s : ℝ := (t (Fin.last n).castSucc : ℝ)
      let t_hi : ℝ := (t (Fin.last n).succ : ℝ)
      have hs0 : 0 ≤ s := (t (Fin.last n).castSucc).val_nonneg
      have hsucc_eq : ∀ j : Fin n, j.succ.castSucc = j.castSucc.succ := fun j ↦ Fin.ext (by simp)
      rcases (ht (Fin.castSucc_le_succ (Fin.last n))).eq_or_lt with heq | hlt
      · have heq' : (t (Fin.last n).succ : ℝ) = (t (Fin.last n).castSucc : ℝ) :=
          congrArg NNReal.toReal heq.symm
        simp_rw [show ∀ ω, φ (ξ (Fin.last n)) (E (t (Fin.last n).succ : ℝ) ω -
            E (t (Fin.last n).castSucc : ℝ) ω) = 1 from fun ω ↦ by
          rw [heq', sub_self]; simp [φ], mul_one]
        have hrec := ih (fun k : Fin (n + 1) ↦ t k.castSucc)
          (fun a b hab ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hab)) (fun j ↦ ξ j.castSucc)
        simp_rw [hsucc_eq, hinc_eq] at hrec; rw [hrec, heq']
        simp only [sub_self, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      · let r : ℝ := t_hi - s
        have hr : 0 < r := sub_pos.mpr hlt
        have hsr : s + r = t_hi := by dsimp [r]; ring
        let H₀ : StablePathSpace d → ℂ := fun ω ↦
          ∏ j : Fin n, φ (ξ j.castSucc) (E (t j.castSucc.succ : ℝ) ω -
            E (t j.castSucc.castSucc : ℝ) ω)
        let H : StablePathSpace d → ℂ := fun ω ↦ H₀ ω * φ (-ξ (Fin.last n)) (E s ω)
        have hH₀_meas : Measurable[stableFiltration d α s] H₀ :=
          Finset.measurable_prod Finset.univ fun j _ ↦ (hφ_m _).comp
            ((measurable_stablePathEval_filtration d α (t j.castSucc.succ).val_nonneg
              (ht (Fin.le_iff_val_le_val.mpr (by simp)))).sub
            (measurable_stablePathEval_filtration d α (t j.castSucc.castSucc).val_nonneg
              (ht (Fin.le_iff_val_le_val.mpr (by simp)))))
        have hH_meas : Measurable[stableFiltrationPlus d α s] H :=
          Measurable.mono (hH₀_meas.mul
            ((hφ_m _).comp (measurable_stablePathEval_filtration d α hs0 le_rfl)))
            (stableFiltration_le_plus d α s) le_rfl
        have hH_bd : ∀ ω, ‖H ω‖ ≤ 1 := fun ω ↦ by
          dsimp only [H, H₀]
          rw [norm_mul, norm_prod, Finset.prod_eq_one (fun j _ ↦ hφ_norm _ _), one_mul, hφ_norm]
        have hrew : (fun ω ↦ (∏ j : Fin n, φ (ξ j.castSucc)
              (E (t j.castSucc.succ : ℝ) ω - E (t j.castSucc.castSucc : ℝ) ω)) *
            φ (ξ (Fin.last n)) (E (t (Fin.last n).succ : ℝ) ω -
              E (t (Fin.last n).castSucc : ℝ) ω)) =
            fun ω ↦ H ω * φ (ξ (Fin.last n)) (E (s + r) ω) := by
          ext ω; dsimp only [H, H₀, φ]; rw [hsr]; dsimp only [t_hi, s]
          rw [inner_sub_left, inner_neg_right, Complex.ofReal_sub, Complex.ofReal_neg,
            sub_mul, neg_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]; ring
        rw [hrew, stablePathMeasure_markov_mul_complex hα0 hα2 hs0 hr hH_meas hH_bd (hφ_m _)
          (fun y ↦ (hφ_norm _ _).le) 0]
        simp_rw [hker_char hr]
        have hcancel : (fun ω ↦ H ω * (φ (ξ (Fin.last n)) (E s ω) *
            Complex.exp (-(r * C * ‖ξ (Fin.last n)‖ ^ α : ℝ)))) =
            fun ω ↦ Complex.exp (-(r * C * ‖ξ (Fin.last n)‖ ^ α : ℝ)) * H₀ ω := by
          ext ω; simp only [H, φ, inner_neg_right, Complex.ofReal_neg, neg_mul]
          rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add, mul_comm (H₀ ω)]
          exact congrArg (· * H₀ ω) (congrArg Complex.exp (by ring))
        rw [hcancel, integral_const_mul]
        have hrec := ih (fun k : Fin (n + 1) ↦ t k.castSucc)
          (fun a b hab ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hab)) (fun j ↦ ξ j.castSucc)
        simp_rw [hsucc_eq, hinc_eq] at hrec
        change Complex.exp (-(r * C * ‖ξ (Fin.last n)‖ ^ α : ℝ)) * ∫ ω, H₀ ω ∂μ = _
        rw [hrec, mul_comm]
  have hX_char : ∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin d),
      charFun (μ.map (X t)) ξ = Complex.exp (-(t * C * ‖ξ‖ ^ α : ℝ)) := by
    intro t ht ξ
    let tv : Fin 2 → ℝ≥0 := ![0, ⟨t, ht⟩]
    have htv : Monotone tv := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact le_rfl | exact bot_le | exact absurd hij (by decide)
    have hj := hjoint 1 tv htv (fun _ ↦ ξ)
    simp only [Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one] at hj
    rw [show (tv 1 : ℝ) = t from rfl, show (tv 0 : ℝ) = 0 from rfl] at hj
    simp only [X, canonicalStableProcess_zero, sub_zero] at hj
    rw [charFun_apply, integral_map (measurable_canonicalStableProcess d α t).aemeasurable
      (by fun_prop)]; exact hj
  have hX_stat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      μ.map (fun ω ↦ X t ω - X s ω) = μ.map (X (t - s)) := by
    intro s t hs hst
    have : IsProbabilityMeasure (μ.map (fun ω ↦ X t ω - X s ω)) := isProb_map_of_meas (P := μ)
      ((measurable_canonicalStableProcess d α t).sub (measurable_canonicalStableProcess d α s))
    have : IsProbabilityMeasure (μ.map (X (t - s))) :=
      isProb_map_of_meas (P := μ) (measurable_canonicalStableProcess d α (t - s))
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    let tv : Fin 2 → ℝ≥0 := ![⟨s, hs⟩, ⟨t, hs.trans hst⟩]
    have htv : Monotone tv := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact le_rfl | exact Nonneg.mk_le_mk.mpr hst | exact absurd hij (by decide)
    have hj := hjoint 1 tv htv (fun _ ↦ ξ)
    simp only [Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one] at hj
    rw [charFun_apply, integral_map (φ := fun ω ↦ X t ω - X s ω)
      ((measurable_canonicalStableProcess d α t).sub
        (measurable_canonicalStableProcess d α s)).aemeasurable (by fun_prop),
      show (∫ ω, Complex.exp (((⟪X t ω - X s ω, ξ⟫ : ℝ) : ℂ) * Complex.I) ∂μ) =
        ∫ ω, φ ξ (X (tv 1 : ℝ) ω - X (tv 0 : ℝ) ω) ∂μ from rfl,
      hj, hX_char (t - s) (sub_nonneg.mpr hst) ξ]; rfl
  have hX_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ X (t : ℝ)) μ := by
    intro n t ht
    let Y : Fin n → StablePathSpace d → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ X (t k.succ : ℝ) ω - X (t k.castSucc : ℝ) ω
    have hYm : ∀ k, Measurable (Y k) := fun k ↦
      (measurable_canonicalStableProcess d α _).sub (measurable_canonicalStableProcess d α _)
    rw [iIndepFun_iff_charFun_pi (fun k ↦ (hYm k).aemeasurable)]
    intro ξ
    have hm : Measurable (fun ω ↦ WithLp.toLp 2 (fun k ↦ Y k ω)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).measurable.comp
        (measurable_pi_iff.mpr hYm)
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [show ∀ ω, Complex.exp (((⟪WithLp.toLp 2 (fun k ↦ Y k ω), ξ⟫ : ℝ) : ℂ) *
        Complex.I) = ∏ k : Fin n, φ (ξ k) (Y k ω) from fun ω ↦ by
      simp only [φ, PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
        real_inner_comm]]
    rw [hjoint n t ht ξ]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hlaw : μ.map (Y k) = μ.map (X ((t k.succ : ℝ) - (t k.castSucc : ℝ))) :=
      hX_stat (t k.castSucc).val_nonneg (ht (Fin.castSucc_le_succ k))
    rw [hlaw]; exact (hX_char _ (sub_nonneg.mpr (ht (Fin.castSucc_le_succ k))) (ξ k)).symm
  exact ⟨⟨⟨inferInstance, fun t _ ↦ measurable_canonicalStableProcess d α t,
    ae_of_all _ (canonicalStableProcess_zero d α), hX_ind, hX_stat, fun t ht ε hε ↦
      tendsto_measure_norm_sub_gt_of_isCadlag
        (fun s _ ↦ measurable_canonicalStableProcess d α s) (canonicalStableProcess_zero d α)
        (isCadlag_canonicalStableProcess d α) hX_stat ht hε⟩,
    isCadlag_canonicalStableProcess d α, canonicalStableProcess_zero d α⟩,
    hα0, hα2, hC_pos, hX_char⟩

/-- Genuine `[Nontrivial]` non-Brownian witness for every `d ≥ 1` and `0 < α < 2`. -/
theorem exists_nontrivial_isotropicStableLevyProcess_nonBrownian {d : ℕ} [NeZero d] {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    Nontrivial (StablePathSpace d) ∧
      IsIsotropicStableLevyProcess (stablePathMeasure d α 0) (canonicalStableProcess d α) α 1 ∧
      0 < (stablePathMeasure d α 0) {ω | canonicalStableProcess d α 1 ω ≠ 0} ∧
      ∀ C' : ℝ, ¬ IsIsotropicStableLevyProcess (stablePathMeasure d α 0)
        (canonicalStableProcess d α) 2 C' := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hnt : Nontrivial (StablePathSpace d) :=
    ⟨⟨(0, fun _ ↦ 0, fun _ ↦ 0), (e₀, fun _ ↦ 0, fun _ ↦ 0), fun h ↦ by
      have h1 := congrArg (fun p : StablePathSpace d ↦ p.1 ⟨0, NeZero.pos d⟩) h
      simp [e₀] at h1⟩⟩
  have hproc : IsIsotropicStableLevyProcess (stablePathMeasure d α 0)
      (canonicalStableProcess d α) α 1 := by
    simpa [hα2.ne] using isIsotropicStableLevyProcess_canonicalStableProcess (d := d) hα0 hα2.le
  have hpos : 0 < (stablePathMeasure d α 0) {ω | canonicalStableProcess d α 1 ω ≠ 0} := by
    by_contra h0
    have hae0 : ∀ᵐ ω ∂(stablePathMeasure d α 0), canonicalStableProcess d α 1 ω = 0 := by
      rw [ae_iff]; exact le_antisymm (not_lt.mp h0) bot_le
    have hint1 : (fun ω ↦ Complex.exp (((⟪canonicalStableProcess d α 1 ω, e₀⟫ : ℝ) : ℂ) *
        Complex.I)) =ᵐ[stablePathMeasure d α 0] fun _ ↦ (1 : ℂ) :=
      hae0.mono fun ω hω ↦ by simp [hω]
    have hcf : charFun ((stablePathMeasure d α 0).map (canonicalStableProcess d α 1)) e₀ = 1 := by
      rw [charFun_apply, integral_map (measurable_canonicalStableProcess d α 1).aemeasurable
        (by fun_prop), integral_congr_ae hint1, integral_const]; simp
    have hcf2 := hproc.charFun_map zero_le_one e₀
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [hcf, one_mul, he₀, Real.one_rpow, mul_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp] at hcf2
    have hre := congrArg Complex.re hcf2
    simp only [Complex.one_re, Complex.ofReal_re] at hre
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  exact ⟨hnt, hproc, hpos, fun C' h2 ↦ hα2.ne (hproc.eq_of_isIsotropicStableLevyProcess h2).1⟩

/-- Negative witness: the identically zero process on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) is
never an isotropic stable Lévy process. -/
theorem not_isIsotropicStableLevyProcess_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (P : Measure Ω) (α C : ℝ) :
    ¬ IsIsotropicStableLevyProcess P (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) α C := by
  intro h
  have : IsProbabilityMeasure P := h.isLevyProcess.isProbabilityMeasure
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcf := h.charFun_map zero_le_one e₀
  rw [show charFun (P.map (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d)))) e₀ = 1 from by
      rw [charFun_apply, integral_map measurable_const.aemeasurable (by fun_prop)]; simp] at hcf
  simp only [one_mul, he₀, Real.one_rpow, mul_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp] at hcf
  have hre := congrArg Complex.re hcf
  simp only [Complex.one_re, Complex.ofReal_re] at hre
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.scale_pos)]

end CanonicalWitnesses

end ProbabilityTheory
