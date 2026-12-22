module

public import PaperLib.Analysis.PDE.PastHistory.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Past-History Differentiation Inverse Operator

This module constructs the past-history differentiation inverse operator
`MeasureTheory.pastHistoryPrimitive` on $L^2_g(\mathbb{R}^+; H)$ for an exponential memory kernel
$g$ with decay rate $\kappa_1 > 0$ over an arbitrary complex Hilbert space $H$:

1. **Positivity support (`MeasureTheory.pastHistoryPosSet`)**: openness, downward closure in
   $(0, \infty)$, and mutual absolute continuity of `pastHistoryMeasure g` and Lebesgue measure
   restricted to $\{s > 0 : g(s) > 0\}$.
2. **Local integrability**: for every $\zeta \in L^2_g(\mathbb{R}^+; H)$ and $s > 0$ with
   $g(s) > 0$, $\zeta$ is Bochner integrable on $[0, s]$.
3. **Primitive operator (`MeasureTheory.pastHistoryPrimitive`)**: bounded $\mathbb{C}$-linear
   operator sending $\zeta$ to $\eta(s) = \int_0^s \zeta(\tau)\,\mathrm{d}\tau$ on
   $\{s > 0 : g(s) > 0\}$, with operator bound $\|\eta\| \le (2/\kappa_1)\|\zeta\|$ and
   injectivity.

## Main declarations

- `MeasureTheory.intervalIntegrable_of_pastHistorySpace`,
  `MeasureTheory.restrict_Ioc_absolutelyContinuous_pastHistoryMeasure`,
  `MeasureTheory.pastHistoryPrimitive`, `MeasureTheory.pastHistoryPrimitive_coeFn`,
  `MeasureTheory.norm_pastHistoryPrimitive_le`, `MeasureTheory.pastHistoryPrimitive_injective`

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

section PastHistoryPrimitiveHelpers

/-- Cauchy--Schwarz inequality for the set integral of a product of two nonnegative functions. -/
theorem setIntegral_mul_le_sqrt {S : Set ℝ} {u v : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict S))
    (hv_meas : AEStronglyMeasurable v (volume.restrict S))
    (hu_nn : 0 ≤ᵐ[volume.restrict S] u) (hv_nn : 0 ≤ᵐ[volume.restrict S] v)
    (hu_sq : IntegrableOn (fun s ↦ u s ^ 2) S volume)
    (hv_sq : IntegrableOn (fun s ↦ v s ^ 2) S volume) :
    ∫ s in S, u s * v s ≤ Real.sqrt (∫ s in S, u s ^ 2) * Real.sqrt (∫ s in S, v s ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hu_mem : MemLp u (ENNReal.ofReal 2) (volume.restrict S) := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num, memLp_two_iff_integrable_sq hu_meas]
    exact hu_sq
  have hv_mem : MemLp v (ENNReal.ofReal 2) (volume.restrict S) := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num, memLp_two_iff_integrable_sq hv_meas]
    exact hv_sq
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hu_nn hv_nn hu_mem hv_mem
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hcs

private lemma hasDerivAt_norm_sq_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ℝ → H} {f' : H} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2) (2 * RCLike.re ⟪f s, f'⟫_ℂ) s := by
  have hre : HasDerivAt (fun t ↦ RCLike.re ⟪f t, f t⟫_ℂ)
      (RCLike.re (⟪f s, f'⟫_ℂ + ⟪f', f s⟫_ℂ)) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hf.inner ℂ hf)
  have h_eq : (fun t ↦ RCLike.re ⟪f t, f t⟫_ℂ) = fun t ↦ ‖f t‖ ^ 2 :=
    funext fun t ↦ inner_self_eq_norm_sq (f t)
  rw [h_eq] at hre
  refine hre.congr_deriv ?_
  have hconj : RCLike.re ⟪f', f s⟫_ℂ = RCLike.re ⟪f s, f'⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) f' (f s), RCLike.re_eq_complex_re, Complex.conj_re]
  simp [map_add, hconj, two_mul]

end PastHistoryPrimitiveHelpers

section PositivitySupport

variable {g g' : ℝ → ℝ} {κ₁ : ℝ}

/-- Positivity support `{s ∈ Ioi (0 : ℝ) | 0 < g s}` of a memory kernel `g`. -/
def pastHistoryPosSet (g : ℝ → ℝ) : Set ℝ := {s ∈ Ioi (0 : ℝ) | 0 < g s}

/-- Definitional membership characterization for `MeasureTheory.pastHistoryPosSet`. -/
@[simp]
theorem mem_pastHistoryPosSet_iff {g : ℝ → ℝ} {s : ℝ} :
    s ∈ pastHistoryPosSet g ↔ 0 < s ∧ 0 < g s :=
  Iff.rfl

/-- Openness of `pastHistoryPosSet g` for an exponential memory kernel `g`. -/
theorem isOpen_pastHistoryPosSet (hg : IsExponentialMemoryKernel g g' κ₁) :
    IsOpen (pastHistoryPosSet g) := by
  have hcont : ContinuousOn g (Ioi 0) := hg.continuousOn.mono Ioi_subset_Ici_self
  have h_eq : pastHistoryPosSet g = Ioi 0 ∩ g ⁻¹' Ioi 0 := by ext s; simp
  rw [h_eq]
  exact hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi

/-- Downward closure of `pastHistoryPosSet g` in `(0, ∞)`. -/
theorem pastHistoryPosSet_mem_of_le (hg : IsExponentialMemoryKernel g g' κ₁) {t s : ℝ}
    (ht : t ∈ pastHistoryPosSet g) (hs0 : 0 < s) (hst : s ≤ t) : s ∈ pastHistoryPosSet g :=
  mem_pastHistoryPosSet_iff.mpr ⟨hs0, (mem_pastHistoryPosSet_iff.mp ht).2.trans_le
    (hg.antitoneOn (mem_Ici.mpr hs0.le) (mem_Ici.mpr (mem_pastHistoryPosSet_iff.mp ht).1.le) hst)⟩

/-- On `(0, ∞) \ pastHistoryPosSet g`, an exponential memory kernel vanishes. -/
theorem eq_zero_of_notMem_pastHistoryPosSet (hg : IsExponentialMemoryKernel g g' κ₁) {s : ℝ}
    (hs0 : 0 < s) (hs : s ∉ pastHistoryPosSet g) : g s = 0 := by
  have hle : g s ≤ 0 := by
    by_contra! hpos
    exact hs (mem_pastHistoryPosSet_iff.mpr ⟨hs0, hpos⟩)
  exact le_antisymm hle (hg.nonneg s hs0.le)

private lemma posSet_eq_Ioi_of_not_bddAbove (hg : IsExponentialMemoryKernel g g' κ₁)
    (hnb : ¬ BddAbove (pastHistoryPosSet g)) : pastHistoryPosSet g = Ioi 0 := by
  refine Subset.antisymm (fun _ hs ↦ (mem_pastHistoryPosSet_iff.mp hs).1) fun s hs ↦ ?_
  obtain ⟨t, ht_mem, hst⟩ := not_bddAbove_iff.mp hnb s
  exact pastHistoryPosSet_mem_of_le hg ht_mem hs hst.le

private lemma posSet_eq_Ioo_of_bddAbove (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) (hb : BddAbove (pastHistoryPosSet g)) :
    pastHistoryPosSet g = Ioo 0 (sSup (pastHistoryPosSet g)) := by
  refine Subset.antisymm ?_ ?_
  · intro s hs
    refine ⟨(mem_pastHistoryPosSet_iff.mp hs).1, lt_of_le_of_ne (le_csSup hb hs) fun heq ↦ ?_⟩
    have hopen : pastHistoryPosSet g ∈ 𝓝 (sSup (pastHistoryPosSet g)) :=
      (isOpen_pastHistoryPosSet hg).mem_nhds (heq ▸ hs)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hopen
    have hmem : sSup (pastHistoryPosSet g) + δ / 2 ∈ pastHistoryPosSet g := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)
    linarith [le_csSup hb hmem]
  · intro s hs
    obtain ⟨t, ht_mem, hst⟩ := exists_lt_of_lt_csSup hne hs.2
    exact pastHistoryPosSet_mem_of_le hg ht_mem hs.1 hst.le

private lemma pos_sSup_posSet (hne : (pastHistoryPosSet g).Nonempty)
    (hb : BddAbove (pastHistoryPosSet g)) :
    0 < sSup (pastHistoryPosSet g) := by
  obtain ⟨s, hs⟩ := hne
  exact lt_of_lt_of_le (mem_pastHistoryPosSet_iff.mp hs).1 (le_csSup hb hs)

private lemma deriv_eq_zero_of_gt_sSup (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) (hb : BddAbove (pastHistoryPosSet g)) {s : ℝ}
    (hs : sSup (pastHistoryPosSet g) < s) : g' s = 0 := by
  have hs0 : 0 < s := (pos_sSup_posSet hne hb).trans hs
  have hev : g =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact eq_zero_of_notMem_pastHistoryPosSet hg ((pos_sSup_posSet hne hb).trans ht)
      (notMem_of_csSup_lt ht hb)
  exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).unique
    (hg.hasDerivAt s hs0) |>.symm

/-- Almost everywhere on `(0, ∞)`, `g' s ≠ 0` implies `s ∈ pastHistoryPosSet g`. -/
theorem ae_pastHistoryPosSet_of_deriv_ne_zero (hg : IsExponentialMemoryKernel g g' κ₁) :
    ∀ᵐ s ∂volume.restrict (Ioi 0), g' s ≠ 0 → s ∈ pastHistoryPosSet g := by
  rcases (pastHistoryPosSet g).eq_empty_or_nonempty with hemp | hne
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs hne' ↦ False.elim (hne' ?_)
    have hev : g =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hs)] with t ht
      exact eq_zero_of_notMem_pastHistoryPosSet hg ht (by simp [hemp])
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).unique
      (hg.hasDerivAt s hs) |>.symm
  · by_cases hb : BddAbove (pastHistoryPosSet g)
    · have hne_pt : ∀ᵐ s ∂volume.restrict (Ioi 0), s ≠ sSup (pastHistoryPosSet g) :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_pt] with s hs hs_ne hderiv
      rcases lt_trichotomy s (sSup (pastHistoryPosSet g)) with hlt | rfl | hgt
      · rw [posSet_eq_Ioo_of_bddAbove hg hne hb]
        exact ⟨hs, hlt⟩
      · exact False.elim (hs_ne rfl)
      · exact False.elim (hderiv (deriv_eq_zero_of_gt_sSup hg hne hb hgt))
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs _ ↦ ?_
      rwa [posSet_eq_Ioi_of_not_bddAbove hg hb]

private lemma measure_restrict_Ioc_le_pastHistoryMeasure (hg : IsExponentialMemoryKernel g g' κ₁)
    {s : ℝ} (hs : s ∈ pastHistoryPosSet g) :
    volume.restrict (Ioc 0 s) ≤ (ENNReal.ofReal (g s))⁻¹ • pastHistoryMeasure g := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, pastHistoryMeasure_def,
    Measure.restrict_apply hA, withDensity_apply _ (hA.inter measurableSet_Ioi)]
  have hs' := mem_pastHistoryPosSet_iff.mp hs
  have hgs_pos : 0 < ENNReal.ofReal (g s) := ENNReal.ofReal_pos.mpr hs'.2
  have hgs_ne_top : ENNReal.ofReal (g s) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : ENNReal.ofReal (g s) * volume (A ∩ Ioc 0 s) ≤
      ∫⁻ τ in A ∩ Ioi 0, ENNReal.ofReal (g τ) ∂volume := by
    calc
      ENNReal.ofReal (g s) * volume (A ∩ Ioc 0 s)
        = ∫⁻ _ in A ∩ Ioc 0 s, ENNReal.ofReal (g s) ∂volume := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ τ in A ∩ Ioc 0 s, ENNReal.ofReal (g τ) ∂volume := by
          refine setLIntegral_mono_ae' (hA.inter measurableSet_Ioc) ?_
          filter_upwards with τ hτ
          exact ENNReal.ofReal_le_ofReal (hg.antitoneOn (mem_Ici.mpr hτ.2.1.le)
            (mem_Ici.mpr hs'.1.le) hτ.2.2)
      _ ≤ ∫⁻ τ in A ∩ Ioi 0, ENNReal.ofReal (g τ) ∂volume :=
          lintegral_mono_set (inter_subset_inter_right A Ioc_subset_Ioi_self)
  calc
    volume (A ∩ Ioc 0 s)
      = (ENNReal.ofReal (g s))⁻¹ * (ENNReal.ofReal (g s) * volume (A ∩ Ioc 0 s)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hgs_pos.ne' hgs_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (g s))⁻¹ * ∫⁻ τ in A ∩ Ioi 0, ENNReal.ofReal (g τ) ∂volume :=
        mul_le_mul_right hle _

/-- Absolute continuity of `volume.restrict (Ioc 0 s)` with respect to `pastHistoryMeasure g`
whenever `s > 0` and `0 < g s`. -/
theorem restrict_Ioc_absolutelyContinuous_pastHistoryMeasure
    (hg : IsExponentialMemoryKernel g g' κ₁) {s : ℝ} (hs0 : 0 < s) (hgs : 0 < g s) :
    volume.restrict (Ioc 0 s) ≪ pastHistoryMeasure g := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hμA ↦ ?_
  have hle := measure_restrict_Ioc_le_pastHistoryMeasure hg
    (mem_pastHistoryPosSet_iff.mpr ⟨hs0, hgs⟩) A
  rw [smul_apply, hμA, smul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Rational approximation from above inside `pastHistoryPosSet g`. -/
theorem exists_rat_pastHistoryPosSet_gt (hg : IsExponentialMemoryKernel g g' κ₁) {s : ℝ}
    (hs : s ∈ pastHistoryPosSet g) : ∃ q : ℚ, s < q ∧ (q : ℝ) ∈ pastHistoryPosSet g := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_pastHistoryPosSet hg).mem_nhds hs)
  obtain ⟨q, hsq, hq_lt⟩ := exists_rat_btwn (show s < s + δ by linarith)
  have hqP : (q : ℝ) ∈ pastHistoryPosSet g := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]
    linarith)
  exact ⟨q, hsq, hqP⟩

/-- Absolute continuity of `volume.restrict (pastHistoryPosSet g)` wrt `pastHistoryMeasure g`. -/
theorem restrict_pastHistoryPosSet_absolutelyContinuous_pastHistoryMeasure
    (hg : IsExponentialMemoryKernel g g' κ₁) :
    volume.restrict (pastHistoryPosSet g) ≪ pastHistoryMeasure g := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [Measure.restrict_apply hA]
  have hsub : A ∩ pastHistoryPosSet g ⊆
      ⋃ q : {q : ℚ // (q : ℝ) ∈ pastHistoryPosSet g}, A ∩ Ioc 0 (q : ℝ) := by
    intro s ⟨hsA, hsP⟩
    obtain ⟨q, hsq, hqP⟩ := exists_rat_pastHistoryPosSet_gt hg hsP
    exact mem_iUnion.mpr ⟨⟨q, hqP⟩, hsA, (mem_pastHistoryPosSet_iff.mp hsP).1, hsq.le⟩
  refine measure_mono_null hsub (measure_iUnion_null fun q ↦ ?_)
  have hq' := mem_pastHistoryPosSet_iff.mp q.property
  have h0 : (volume.restrict (Ioc 0 (q.val : ℝ))) A = 0 :=
    (restrict_Ioc_absolutelyContinuous_pastHistoryMeasure hg hq'.1 hq'.2) hμA
  rwa [Measure.restrict_apply hA] at h0

/-- Absolute continuity of `pastHistoryMeasure g` wrt `volume.restrict (pastHistoryPosSet g)`. -/
theorem pastHistoryMeasure_absolutelyContinuous_restrict_pastHistoryPosSet (g : ℝ → ℝ) :
    pastHistoryMeasure g ≪ volume.restrict (pastHistoryPosSet g) := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
  rw [Measure.restrict_apply hA] at hvol
  rw [pastHistoryMeasure_def, Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter measurableSet_Ioi)]
  have hnull : (fun s ↦ ENNReal.ofReal (g s)) =ᵐ[volume.restrict (A ∩ Ioi 0)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (hA.inter measurableSet_Ioi)]
    have h_ae : ∀ᵐ s ∂volume, s ∉ A ∩ pastHistoryPosSet g := by
      rw [ae_iff]
      convert hvol using 2
      ext s
      simp [and_left_comm]
      tauto
    filter_upwards [h_ae] with s hs hsAI
    have hs_not : ¬ 0 < g s :=
      fun hpos ↦ hs ⟨hsAI.1, mem_pastHistoryPosSet_iff.mpr ⟨hsAI.2, hpos⟩⟩
    simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hs_not)]
  rw [lintegral_congr_ae hnull]
  simp

/-- Canonical upward-approaching filter along `pastHistoryPosSet g`. -/
def pastHistoryLimitFilter (g : ℝ → ℝ) : Filter ℝ := by
  classical
  exact if BddAbove (pastHistoryPosSet g) then 𝓝[<] (sSup (pastHistoryPosSet g)) else atTop

private lemma limitFilter_of_bddAbove {g : ℝ → ℝ} (hb : BddAbove (pastHistoryPosSet g)) :
    pastHistoryLimitFilter g = 𝓝[<] (sSup (pastHistoryPosSet g)) := by
  classical
  simp [pastHistoryLimitFilter, hb]

private lemma limitFilter_of_not_bddAbove {g : ℝ → ℝ} (hb : ¬ BddAbove (pastHistoryPosSet g)) :
    pastHistoryLimitFilter g = atTop := by
  classical
  simp [pastHistoryLimitFilter, hb]

/-- `NeBot` instance for `pastHistoryLimitFilter g`. -/
theorem neBot_pastHistoryLimitFilter (g : ℝ → ℝ) : (pastHistoryLimitFilter g).NeBot := by
  by_cases hb : BddAbove (pastHistoryPosSet g)
  · rw [limitFilter_of_bddAbove hb]; infer_instance
  · rw [limitFilter_of_not_bddAbove hb]; infer_instance

/-- Countable generation of `pastHistoryLimitFilter g`. -/
theorem isCountablyGenerated_pastHistoryLimitFilter (g : ℝ → ℝ) :
    (pastHistoryLimitFilter g).IsCountablyGenerated := by
  by_cases hb : BddAbove (pastHistoryPosSet g)
  · rw [limitFilter_of_bddAbove hb]; infer_instance
  · rw [limitFilter_of_not_bddAbove hb]; infer_instance

/-- Eventually along `pastHistoryLimitFilter g`, points lie in `pastHistoryPosSet g`. -/
theorem eventually_mem_pastHistoryPosSet_limitFilter (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) :
    ∀ᶠ b in pastHistoryLimitFilter g, b ∈ pastHistoryPosSet g := by
  by_cases hb : BddAbove (pastHistoryPosSet g)
  · rw [limitFilter_of_bddAbove hb]
    have hIoo := posSet_eq_Ioo_of_bddAbove hg hne hb
    filter_upwards [Ioo_mem_nhdsLT (pos_sSup_posSet hne hb)] with b hb_mem
    exact hIoo.symm ▸ hb_mem
  · rw [limitFilter_of_not_bddAbove hb]
    have hIoi := posSet_eq_Ioi_of_not_bddAbove hg hb
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with b hb_mem
    exact hIoi.symm ▸ hb_mem

/-- Kernel decay `g b → 0` along `pastHistoryLimitFilter g`. -/
theorem tendsto_zero_pastHistoryLimitFilter (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) : Tendsto g (pastHistoryLimitFilter g) (𝓝 0) := by
  by_cases hb : BddAbove (pastHistoryPosSet g)
  · rw [limitFilter_of_bddAbove hb]
    have hs_pos : 0 < sSup (pastHistoryPosSet g) := pos_sSup_posSet hne hb
    have hcont : ContinuousAt g (sSup (pastHistoryPosSet g)) :=
      (hg.continuousOn.continuousAt (Ici_mem_nhds hs_pos))
    have hg_sup : g (sSup (pastHistoryPosSet g)) = 0 := by
      have hlim : Tendsto g (𝓝[>] (sSup (pastHistoryPosSet g)))
          (𝓝 (g (sSup (pastHistoryPosSet g)))) := hcont.continuousWithinAt
      have hev : g =ᶠ[𝓝[>] (sSup (pastHistoryPosSet g))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : sSup (pastHistoryPosSet g) < s)
        exact eq_zero_of_notMem_pastHistoryPosSet hg (hs_pos.trans hs) (notMem_of_csSup_lt hs hb)
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    simpa only [hg_sup] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [limitFilter_of_not_bddAbove hb]
    exact hg.tendsto_zero

/-- `AECover` exhausting `pastHistoryPosSet g` via `Ioc 0 b` along `pastHistoryLimitFilter g`. -/
theorem aecover_pastHistoryPosSet_limitFilter (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) :
    AECover (volume.restrict (pastHistoryPosSet g)) (pastHistoryLimitFilter g)
      (fun b ↦ Ioc 0 b) := by
  refine ⟨?_, fun _ ↦ measurableSet_Ioc⟩
  filter_upwards [ae_restrict_mem (isOpen_pastHistoryPosSet hg).measurableSet] with s hs
  by_cases hb : BddAbove (pastHistoryPosSet g)
  · rw [limitFilter_of_bddAbove hb]
    rw [posSet_eq_Ioo_of_bddAbove hg hne hb] at hs
    filter_upwards [Ioo_mem_nhdsLT hs.2] with b hb_mem
    exact ⟨hs.1, hb_mem.1.le⟩
  · rw [limitFilter_of_not_bddAbove hb]
    filter_upwards [Ici_mem_atTop s] with b hb_mem
    exact ⟨(mem_pastHistoryPosSet_iff.mp hs).1, hb_mem⟩

/-- Tail integral vanishing along `pastHistoryLimitFilter g` for functions supported on
`pastHistoryPosSet g`. -/
theorem tendsto_integral_Ioi_zero_pastHistoryLimitFilter (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) {F : ℝ → ℝ} (hF_int : IntegrableOn F (Ioi 0) volume)
    (hF_supp : ∀ τ ∈ Ioi (0 : ℝ), τ ∉ pastHistoryPosSet g → F τ = 0) :
    Tendsto (fun b ↦ ∫ τ in Ioi b, F τ) (pastHistoryLimitFilter g) (𝓝 0) := by
  by_cases hb : BddAbove (pastHistoryPosSet g)
  · rw [limitFilter_of_bddAbove hb]
    have hs_pos : 0 < sSup (pastHistoryPosSet g) := pos_sSup_posSet hne hb
    have h_eq : ∀ b ∈ Ioo 0 (sSup (pastHistoryPosSet g)),
        ∫ τ in Ioi b, F τ =
          ∫ τ in Ioi 0, (Ioo b (sSup (pastHistoryPosSet g))).indicator F τ := by
      intro b hb_mem
      have h_sub : Ioo b (sSup (pastHistoryPosSet g)) ⊆ Ioi 0 :=
        Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hb_mem.1.le)
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr h_sub]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi (a := b))
        (fun _ h ↦ h.1) fun τ hτ ↦ ?_
      rw [Set.mem_sdiff, mem_Ioi, mem_Ioo, not_and, not_lt] at hτ
      refine hF_supp τ (hb_mem.1.trans hτ.1) ?_
      rw [posSet_eq_Ioo_of_bddAbove hg hne hb, mem_Ioo, not_and, not_lt]
      exact fun _ ↦ hτ.2 hτ.1
    have hdct : Tendsto
        (fun b ↦ ∫ τ in Ioi 0, (Ioo b (sSup (pastHistoryPosSet g))).indicator F τ)
        (𝓝[<] (sSup (pastHistoryPosSet g))) (𝓝 (∫ _ : ℝ in Ioi 0, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖F τ‖) ?_ ?_ hF_int.norm ?_
      · filter_upwards with b
        exact hF_int.aestronglyMeasurable.indicator measurableSet_Ioo
      · filter_upwards with b
        filter_upwards with τ
        exact norm_indicator_le_norm_self F τ
      · filter_upwards with τ
        by_cases hτ : τ < sSup (pastHistoryPosSet g)
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hτ] with b hb_mem
          simp [indicator_of_notMem (fun (h : τ ∈ Ioo b (sSup (pastHistoryPosSet g))) ↦
            not_lt_of_ge h.1.le hb_mem.1)]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards with b
          simp [indicator_of_notMem (fun (h : τ ∈ Ioo b (sSup (pastHistoryPosSet g))) ↦ hτ h.2)]
    rw [integral_zero] at hdct
    refine hdct.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs_pos] with b hb_mem
    exact (h_eq b hb_mem).symm
  · rw [limitFilter_of_not_bddAbove hb]
    exact tendsto_integral_Ioi_zero tendsto_id

/-- Any fixed point `s₀ ∈ pastHistoryPosSet g` is eventually strictly exceeded along
`pastHistoryLimitFilter g`. -/
theorem eventually_gt_pastHistoryLimitFilter (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) {s₀ : ℝ} (hs₀ : s₀ ∈ pastHistoryPosSet g) :
    ∀ᶠ b in pastHistoryLimitFilter g, s₀ < b := by
  by_cases hb : BddAbove (pastHistoryPosSet g)
  · rw [limitFilter_of_bddAbove hb]
    have hlt : s₀ < sSup (pastHistoryPosSet g) := by
      rw [posSet_eq_Ioo_of_bddAbove hg hne hb] at hs₀
      exact hs₀.2
    filter_upwards [Ioo_mem_nhdsLT hlt] with _ h
    exact h.1
  · rw [limitFilter_of_not_bddAbove hb]
    exact Ioi_mem_atTop s₀

/-- Existence of a sequence inside `pastHistoryPosSet g` along `pastHistoryLimitFilter g`. -/
theorem exists_seq_tendsto_pastHistoryLimitFilter (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ pastHistoryPosSet g) ∧
      Tendsto b atTop (pastHistoryLimitFilter g) := by
  have := neBot_pastHistoryLimitFilter g
  have := isCountablyGenerated_pastHistoryLimitFilter g
  obtain ⟨u, hu⟩ := (pastHistoryLimitFilter g).exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hu.eventually (eventually_mem_pastHistoryPosSet_limitFilter hg hne))
  exact ⟨fun n ↦ u (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
    hu.comp (tendsto_add_atTop_nat N)⟩

end PositivitySupport

section RawPrimitiveAndIBP

variable {g g' : ℝ → ℝ} {κ₁ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma memLp_Ioc_of_pastHistorySpace (hg : IsExponentialMemoryKernel g g' κ₁)
    {s : ℝ} (hs0 : 0 < s) (hgs : 0 < g s) (ζ : PastHistorySpace g H) :
    MemLp ζ 2 (volume.restrict (Ioc 0 s)) := by
  have hm : AEStronglyMeasurable ζ (volume.restrict (Ioc 0 s)) :=
    (Lp.aestronglyMeasurable ζ).mono_ac
      (restrict_Ioc_absolutelyContinuous_pastHistoryMeasure hg hs0 hgs)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hint_full : IntegrableOn (fun τ ↦ g τ * ‖ζ τ‖ ^ 2) (Ioi 0) volume :=
    integrableOn_mul_norm_sq_pastHistorySpace hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi ζ
  refine ((hint_full.mono_set Ioc_subset_Ioi_self).const_mul (g s)⁻¹).mono'
    (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hle : g s ≤ g τ := hg.antitoneOn (mem_Ici.mpr hτ.1.le) (mem_Ici.mpr hs0.le) hτ.2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_inv_mul_iff₀ hgs).mpr (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

/-- Every `ζ : PastHistorySpace g H` is Bochner interval integrable on `[0, s]` whenever
`s > 0` and `0 < g s`. -/
theorem intervalIntegrable_of_pastHistorySpace (hg : IsExponentialMemoryKernel g g' κ₁)
    {s : ℝ} (hs0 : 0 < s) (hgs : 0 < g s) (ζ : PastHistorySpace g H) :
    IntervalIntegrable ζ volume 0 s :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).mpr
    ((memLp_Ioc_of_pastHistorySpace hg hs0 hgs ζ).integrable one_le_two)

/-- Raw primitive representative `(pastHistoryPosSet g).indicator (fun s ↦ ∫ τ in 0..s, ζ τ)`. -/
def pastHistoryRawPrimitive (g : ℝ → ℝ) (ζ : ℝ → H) : ℝ → H :=
  (pastHistoryPosSet g).indicator fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ

/-- Evaluation of `pastHistoryRawPrimitive` inside `pastHistoryPosSet g`. -/
theorem pastHistoryRawPrimitive_eq_of_mem (g : ℝ → ℝ) (ζ : ℝ → H) {s : ℝ}
    (hs : s ∈ pastHistoryPosSet g) :
    pastHistoryRawPrimitive g ζ s = ∫ τ in (0 : ℝ)..s, ζ τ :=
  indicator_of_mem hs _

/-- Evaluation of `pastHistoryRawPrimitive` outside `pastHistoryPosSet g`. -/
theorem pastHistoryRawPrimitive_eq_of_notMem (g : ℝ → ℝ) (ζ : ℝ → H) {s : ℝ}
    (hs : s ∉ pastHistoryPosSet g) : pastHistoryRawPrimitive g ζ s = 0 :=
  indicator_of_notMem hs _

/-- Agreement of `pastHistoryRawPrimitive` with `∫ τ in 0..s, ζ τ` on `[0, b]` for
`b ∈ pastHistoryPosSet g`. -/
theorem pastHistoryRawPrimitive_eq_integral_of_Icc (hg : IsExponentialMemoryKernel g g' κ₁)
    (ζ : ℝ → H) {b s : ℝ} (hb : b ∈ pastHistoryPosSet g) (hs : s ∈ Icc 0 b) :
    pastHistoryRawPrimitive g ζ s = ∫ τ in (0 : ℝ)..s, ζ τ := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [pastHistoryRawPrimitive_eq_of_notMem g ζ
      (fun h ↦ lt_irrefl _ (mem_pastHistoryPosSet_iff.mp h).1)]
  · exact pastHistoryRawPrimitive_eq_of_mem g ζ (pastHistoryPosSet_mem_of_le hg hb hs0 hs.2)

private lemma pastHistoryRawPrimitive_congr_ae (hg : IsExponentialMemoryKernel g g' κ₁)
    {ζ₁ ζ₂ : ℝ → H} (hζ : ζ₁ =ᵐ[pastHistoryMeasure g] ζ₂) (s : ℝ) :
    pastHistoryRawPrimitive g ζ₁ s = pastHistoryRawPrimitive g ζ₂ s := by
  by_cases hs : s ∈ pastHistoryPosSet g
  · rw [pastHistoryRawPrimitive_eq_of_mem g ζ₁ hs, pastHistoryRawPrimitive_eq_of_mem g ζ₂ hs]
    refine intervalIntegral.integral_congr_ae ?_
    have hs' := mem_pastHistoryPosSet_iff.mp hs
    rw [uIoc_of_le hs'.1.le]
    have hae : ∀ᵐ τ ∂volume.restrict (Ioc 0 s), ζ₁ τ = ζ₂ τ :=
      (restrict_Ioc_absolutelyContinuous_pastHistoryMeasure hg hs'.1 hs'.2).ae_eq hζ
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    exact hae
  · simp [pastHistoryRawPrimitive_eq_of_notMem, hs]

/-- Almost-everywhere strong measurability of `pastHistoryRawPrimitive g ζ` wrt Lebesgue measure. -/
theorem aestronglyMeasurable_pastHistoryRawPrimitive
    (hg : IsExponentialMemoryKernel g g' κ₁) (ζ : PastHistorySpace g H) :
    AEStronglyMeasurable (pastHistoryRawPrimitive g ζ) volume := by
  have hcont : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ) (pastHistoryPosSet g) := by
    intro s hs
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_pastHistoryPosSet hg).mem_nhds hs)
    have hb_mem : s + δ / 2 ∈ pastHistoryPosSet g := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)
    have hb' := mem_pastHistoryPosSet_iff.mp hb_mem
    have hint : IntervalIntegrable ζ volume 0 (s + δ / 2) :=
      intervalIntegrable_of_pastHistorySpace hg hb'.1 hb'.2 ζ
    have hcont_Icc : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, ζ τ) (Icc 0 (s + δ / 2)) := by
      simpa only [uIcc_of_le hb'.1.le] using
        intervalIntegral.continuousOn_primitive_interval' hint (by simp [hb'.1.le])
    have hnhds : Icc 0 (s + δ / 2) ∈ 𝓝 s :=
      Icc_mem_nhds (mem_pastHistoryPosSet_iff.mp hs).1 (by linarith)
    exact (hcont_Icc.continuousAt hnhds).continuousWithinAt
  rw [pastHistoryRawPrimitive,
    aestronglyMeasurable_indicator_iff (isOpen_pastHistoryPosSet hg).measurableSet]
  exact hcont.aestronglyMeasurable (isOpen_pastHistoryPosSet hg).measurableSet

private lemma absCont_intervalIntegral_norm_sq {ζ : ℝ → H} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable ζ volume 0 b) :
    AbsolutelyContinuousOnInterval (fun s ↦ ‖∫ τ in (0 : ℝ)..s, ζ τ‖ ^ 2) a b := by
  let F : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, ‖ζ τ‖
  have hint_norm : IntervalIntegrable (fun τ ↦ ‖ζ τ‖) volume 0 b := hint.norm
  have hF_ac : AbsolutelyContinuousOnInterval F a b := by
    refine (hint_norm.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by rw [uIcc_of_le (ha.trans hab)]; exact ⟨le_rfl, ha.trans hab⟩)).mono ?_
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha
  let B : ℝ := ∫ τ in (0 : ℝ)..b, ‖ζ τ‖
  have hbound : ∀ x ∈ Icc a b, ‖∫ τ in (0 : ℝ)..x, ζ τ‖ ≤ B := fun x hx ↦ by
    have hx0 : 0 ≤ x := ha.trans hx.1
    refine (intervalIntegral.norm_integral_le_integral_norm hx0).trans ?_
    dsimp only [B]
    rw [intervalIntegral.integral_of_le hx0, intervalIntegral.integral_of_le (ha.trans hab)]
    exact setIntegral_mono_set hint_norm.1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Ioc_subset_Ioc_right hx.2).eventuallySubset
  have hdiff_le : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖∫ τ in (0 : ℝ)..x, ζ τ‖ - ‖∫ τ in (0 : ℝ)..y, ζ τ‖ ≤ |F x - F y| := by
    intro x hx y hy
    have h0b_x : uIcc 0 x ⊆ uIcc 0 b := by
      rw [uIcc_of_le (ha.trans hx.1), uIcc_of_le (ha.trans hab)]
      exact Icc_subset_Icc_right hx.2
    have h0b_y : uIcc 0 y ⊆ uIcc 0 b := by
      rw [uIcc_of_le (ha.trans hy.1), uIcc_of_le (ha.trans hab)]
      exact Icc_subset_Icc_right hy.2
    calc
      ‖∫ τ in (0 : ℝ)..x, ζ τ‖ - ‖∫ τ in (0 : ℝ)..y, ζ τ‖
        ≤ ‖(∫ τ in (0 : ℝ)..x, ζ τ) - ∫ τ in (0 : ℝ)..y, ζ τ‖ := norm_sub_norm_le _ _
      _ = ‖∫ τ in y..x, ζ τ‖ := by
        rw [intervalIntegral.integral_interval_sub_left (hint.mono_set h0b_x) (hint.mono_set h0b_y)]
      _ ≤ |∫ τ in y..x, ‖ζ τ‖| := intervalIntegral.norm_integral_le_abs_integral_norm
      _ = |F x - F y| := by
        rw [intervalIntegral.integral_interval_sub_left
          (hint_norm.mono_set h0b_x) (hint_norm.mono_set h0b_y)]
  rw [AbsolutelyContinuousOnInterval]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ (by simpa using Tendsto.const_mul (2 * B) hF_ac)
  rw [eventually_inf_principal]
  filter_upwards with ⟨n, I⟩ hnI
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 : (I i).1 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).1
  have h2 : (I i).2 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).2
  have hdiff_abs : |‖∫ τ in (0 : ℝ)..(I i).1, ζ τ‖ - ‖∫ τ in (0 : ℝ)..(I i).2, ζ τ‖| ≤
      |F (I i).1 - F (I i).2| :=
    abs_le.mpr ⟨by have := hdiff_le _ h2 _ h1; rw [abs_sub_comm] at this; linarith,
      hdiff_le _ h1 _ h2⟩
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_comm (‖∫ τ in (0 : ℝ)..(I i).1, ζ τ‖ + _)]
  calc
    |‖∫ τ in (0 : ℝ)..(I i).1, ζ τ‖ - ‖∫ τ in (0 : ℝ)..(I i).2, ζ τ‖| *
        (‖∫ τ in (0 : ℝ)..(I i).1, ζ τ‖ + ‖∫ τ in (0 : ℝ)..(I i).2, ζ τ‖)
      ≤ |F (I i).1 - F (I i).2| * (B + B) := mul_le_mul hdiff_abs
        (add_le_add (hbound _ h1) (hbound _ h2)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (abs_nonneg _)
    _ = (2 * B) * |F (I i).1 - F (I i).2| := by ring

/-- Absolute continuity of an exponential memory kernel on `[a, b]` (`0 < a ≤ b`). -/
theorem absCont_kernel_on_Icc (hg : IsExponentialMemoryKernel g g' κ₁)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval g a b := by
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ ha.trans_le hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn_deriv.mono hsub)
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hlip : LipschitzOnWith K g (Icc a b) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun x hx ↦ (hg.hasDerivAt x (hsub hx)).hasDerivWithinAt) fun x hx ↦ ?_
    change ‖g' x‖ ≤ (K : ℝ)
    exact (hM x hx).trans (le_max_left M 0)
  exact (uIcc_of_le hab ▸ hlip).absolutelyContinuousOnInterval

/-- Right-hand-endpoint continuity of `a ↦ ∫ s in a..b, φ s` as `a → 0⁺`. -/
theorem tendsto_nhdsGT_zero_primitive_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → E} {b : ℝ} (hb : 0 < b) (hφ : IntegrableOn φ (Ioc 0 b) volume) :
    Tendsto (fun a ↦ ∫ s in a..b, φ s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..b, φ s)) := by
  have hi : IntervalIntegrable φ volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hφ
  have hcont : ContinuousOn (fun a ↦ ∫ s in a..b, φ s) (Icc 0 b) := by
    have h0 : ContinuousOn (fun a ↦ ∫ s in b..a, φ s) (uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval' hi (by simp [hb.le])
    have h1 : ContinuousOn (fun a ↦ -∫ s in b..a, φ s) (Icc 0 b) := uIcc_of_le hb.le ▸ h0.neg
    exact h1.congr fun a _ ↦ intervalIntegral.integral_symm b a
  exact (hcont 0 ⟨le_rfl, hb.le⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT hb)))

private lemma integrableOn_rawPrimitive_Ioc (hg : IsExponentialMemoryKernel g g' κ₁)
    (ζ : PastHistorySpace g H) {b : ℝ} (hb : b ∈ pastHistoryPosSet g) :
    IntegrableOn (fun s ↦ g s * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2) (Ioc 0 b) volume ∧
      IntegrableOn (fun s ↦ (-g' s) * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2) (Ioc 0 b) volume ∧
      IntegrableOn (fun s ↦ g s * RCLike.re ⟪ζ s, pastHistoryRawPrimitive g ζ s⟫_ℂ)
        (Ioc 0 b) volume := by
  let f := pastHistoryRawPrimitive g ζ
  have hb' := mem_pastHistoryPosSet_iff.mp hb
  have hint_b : IntervalIntegrable ζ volume 0 b :=
    intervalIntegrable_of_pastHistorySpace hg hb'.1 hb'.2 ζ
  have hf_cont : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ) (Icc 0 b) := by
    simpa only [uIcc_of_le hb'.1.le] using
      intervalIntegral.continuousOn_primitive_interval' hint_b (by simp [hb'.1.le])
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.norm
  have hf_le : ∀ s ∈ Ioc 0 b, ‖f s‖ ≤ B := fun s hs ↦ by
    dsimp only [f]
    rw [pastHistoryRawPrimitive_eq_integral_of_Icc hg ζ hb (Ioc_subset_Icc_self hs)]
    simpa using hB s (Ioc_subset_Icc_self hs)
  have hm_f : AEStronglyMeasurable f (volume.restrict (Ioc 0 b)) :=
    (aestronglyMeasurable_pastHistoryRawPrimitive hg ζ).mono_measure Measure.restrict_le_self
  refine ⟨?_, ?_, ?_⟩
  · have hg_loc : IntegrableOn g (Ioc 0 b) volume := hg.integrableOn.mono_set Ioc_subset_Ioi_self
    refine (hg_loc.mul_const (B ^ 2)).mono'
      (hg_loc.aestronglyMeasurable.mul (hm_f.norm.aemeasurable.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (hg.nonneg s hs.1.le) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf_le s hs) 2) (hg.nonneg s hs.1.le)
  · have hnd_loc : IntegrableOn (fun s ↦ -g' s) (Ioc 0 b) volume :=
      hg.integrableOn_neg_deriv.mono_set Ioc_subset_Ioi_self
    refine (hnd_loc.mul_const (B ^ 2)).mono'
      (hnd_loc.aestronglyMeasurable.mul
        (hm_f.norm.aemeasurable.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnd_nn : 0 ≤ -g' s := neg_nonneg.mpr (hg.deriv_nonpos hs.1)
    rw [Real.norm_of_nonneg (mul_nonneg hnd_nn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf_le s hs) 2) hnd_nn
  · have hζ_loc : IntegrableOn ζ (Ioc 0 b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb'.1.le).mp hint_b
    have hg_m : AEStronglyMeasurable g (volume.restrict (Ioc 0 b)) :=
      (hg.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioc
    refine (hζ_loc.norm.const_mul (g 0 * B)).mono'
      (hg_m.mul (Complex.continuous_re.comp_aestronglyMeasurable
        (hζ_loc.aestronglyMeasurable.inner hm_f))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hg_le : g s ≤ g 0 := hg.antitoneOn self_mem_Ici (mem_Ici.mpr hs.1.le) hs.1.le
    calc
      ‖g s * RCLike.re ⟪ζ s, f s⟫_ℂ‖ = g s * |RCLike.re ⟪ζ s, f s⟫_ℂ| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg s hs.1.le)]
      _ ≤ g s * (‖ζ s‖ * ‖f s‖) :=
        mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm ⟪ζ s, f s⟫_ℂ).trans (norm_inner_le_norm _ _))
          (hg.nonneg s hs.1.le)
      _ ≤ g 0 * (‖ζ s‖ * B) :=
        mul_le_mul hg_le (mul_le_mul_of_nonneg_left (hf_le s hs) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hg.nonneg 0 le_rfl)
      _ = g 0 * B * ‖ζ s‖ := by ring

/-- Integration-by-parts identity on `(0, b]` for `pastHistoryRawPrimitive`. -/
theorem ibp_pastHistoryRawPrimitive_Ioc (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) {b : ℝ} (hb : b ∈ pastHistoryPosSet g) :
    g b * ‖pastHistoryRawPrimitive g ζ b‖ ^ 2 +
        ∫ s in Ioc 0 b, (-g' s) * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2 =
      2 * ∫ s in Ioc 0 b, g s * RCLike.re ⟪ζ s, pastHistoryRawPrimitive g ζ s⟫_ℂ := by
  let f : ℝ → H := fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ
  have hb' := mem_pastHistoryPosSet_iff.mp hb
  have hint_b : IntervalIntegrable ζ volume 0 b :=
    intervalIntegrable_of_pastHistorySpace hg hb'.1 hb'.2 ζ
  have hf_cont : ContinuousOn f (Icc 0 b) := by
    simpa only [uIcc_of_le hb'.1.le] using
      intervalIntegral.continuousOn_primitive_interval' hint_b (by simp [hb'.1.le])
  obtain ⟨_, hint_nd_raw, hint_ip_raw⟩ := integrableOn_rawPrimitive_Ioc hg ζ hb
  have hint_nd : IntegrableOn (fun s ↦ (-g' s) * ‖f s‖ ^ 2) (Ioc 0 b) volume :=
    hint_nd_raw.congr_fun (fun s hs ↦ by
      dsimp only; rw [pastHistoryRawPrimitive_eq_integral_of_Icc hg ζ hb (Ioc_subset_Icc_self hs)])
      measurableSet_Ioc
  have hint_ip : IntegrableOn (fun s ↦ g s * RCLike.re ⟪ζ s, f s⟫_ℂ) (Ioc 0 b) volume :=
    hint_ip_raw.congr_fun (fun s hs ↦ by
      dsimp only; rw [pastHistoryRawPrimitive_eq_integral_of_Icc hg ζ hb (Ioc_subset_Icc_self hs)])
      measurableSet_Ioc
  have h_ab : ∀ a ∈ Ioo 0 b,
      g b * ‖f b‖ ^ 2 + ∫ s in a..b, (-g' s) * ‖f s‖ ^ 2 =
        g a * ‖f a‖ ^ 2 + 2 * ∫ s in a..b, g s * RCLike.re ⟪ζ s, f s⟫_ℂ := by
    intro a ha
    have h_ac : AbsolutelyContinuousOnInterval (fun s ↦ g s * ‖f s‖ ^ 2) a b :=
      (absCont_kernel_on_Icc hg ha.1 ha.2.le).mul
        (absCont_intervalIntegral_norm_sq ha.1.le ha.2.le hint_b)
    have hae_deriv : ∀ᵐ s, s ∈ Ioc a b →
        deriv (fun t ↦ g t * ‖f t‖ ^ 2) s =
          g' s * ‖f s‖ ^ 2 + 2 * g s * RCLike.re ⟪ζ s, f s⟫_ℂ := by
      filter_upwards [hint_b.ae_hasDerivAt_integral] with s hs_f hsI
      have hsI_u : s ∈ uIcc 0 b := by
        rw [uIcc_of_le hb'.1.le]; exact ⟨ha.1.le.trans hsI.1.le, hsI.2⟩
      have hds_f : HasDerivAt f (ζ s) s :=
        hs_f hsI_u 0 (by rw [uIcc_of_le hb'.1.le]; exact ⟨le_rfl, hb'.1.le⟩)
      have hds_prod :=
        (hg.hasDerivAt s (ha.1.trans hsI.1)).fun_mul (hasDerivAt_norm_sq_complex hds_f)
      have hconj : RCLike.re ⟪f s, ζ s⟫_ℂ = RCLike.re ⟪ζ s, f s⟫_ℂ := by
        rw [← inner_conj_symm (𝕜 := ℂ) (f s) (ζ s), RCLike.re_eq_complex_re, Complex.conj_re]
      rw [hds_prod.deriv, hconj]
      ring
    have h1 : IntervalIntegrable (fun s ↦ g' s * ‖f s‖ ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      simpa [neg_mul] using (hint_nd.mono_set (Ioc_subset_Ioc_left ha.1.le)).neg
    have h2 : IntervalIntegrable (fun s ↦ 2 * (g s * RCLike.re ⟪ζ s, f s⟫_ℂ)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      exact (hint_ip.mono_set (Ioc_subset_Ioc_left ha.1.le)).const_mul 2
    have h_ae_eq : ∀ᵐ s, s ∈ uIoc a b → deriv (fun t ↦ g t * ‖f t‖ ^ 2) s =
        g' s * ‖f s‖ ^ 2 + 2 * (g s * RCLike.re ⟪ζ s, f s⟫_ℂ) := by
      filter_upwards [hae_deriv] with s hs hsI
      rw [hs (uIoc_of_le ha.2.le ▸ hsI)]
      ring
    have h_split := intervalIntegral.integral_congr_ae h_ae_eq |>.trans
      (intervalIntegral.integral_add h1 h2)
    have h1' : ∫ s in a..b, g' s * ‖f s‖ ^ 2 = -∫ s in a..b, (-g' s) * ‖f s‖ ^ 2 := by
      have h_eq : (fun s ↦ g' s * ‖f s‖ ^ 2) = fun s ↦ -((-g' s) * ‖f s‖ ^ 2) := by ext s; ring
      rw [h_eq, intervalIntegral.integral_neg]
    have h2' : ∫ s in a..b, 2 * (g s * RCLike.re ⟪ζ s, f s⟫_ℂ) =
        2 * ∫ s in a..b, g s * RCLike.re ⟪ζ s, f s⟫_ℂ := intervalIntegral.integral_const_mul 2 _
    linarith [h_ac.integral_deriv_eq_sub, h_split, h1', h2']
  have h_lim_lhs := (tendsto_const_nhds (x := g b * ‖f b‖ ^ 2)).add
    (tendsto_nhdsGT_zero_primitive_left hb'.1 hint_nd)
  have h_ga : Tendsto (fun a ↦ g a * ‖f a‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hg0 : ContinuousWithinAt g (Ioi 0) 0 :=
      (hg.continuousOn 0 self_mem_Ici).mono Ioi_subset_Ici_self
    have hf0 : ContinuousWithinAt f (Ioi 0) 0 := (hf_cont 0 ⟨le_rfl, hb'.1.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT hb'.1)))
    have hf0_val : f 0 = 0 := by simp [f]
    simpa [hf0_val] using hg0.tendsto.mul ((hf0.tendsto.norm).pow 2)
  have h_lim_rhs := h_ga.add ((tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_nhdsGT_zero_primitive_left hb'.1 hint_ip))
  have heq : g b * ‖f b‖ ^ 2 + ∫ s in (0 : ℝ)..b, (-g' s) * ‖f s‖ ^ 2 =
      2 * ∫ s in (0 : ℝ)..b, g s * RCLike.re ⟪ζ s, f s⟫_ℂ :=
    tendsto_nhds_unique_of_eventuallyEq h_lim_lhs (by simpa only [zero_add] using h_lim_rhs)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb'.1) h_ab)
  rw [pastHistoryRawPrimitive_eq_of_mem g ζ hb]
  rw [intervalIntegral.integral_of_le hb'.1.le, intervalIntegral.integral_of_le hb'.1.le] at heq
  have hc1 : ∫ s in Ioc 0 b, (-g' s) * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2 =
      ∫ s in Ioc 0 b, (-g' s) * ‖f s‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [pastHistoryRawPrimitive_eq_integral_of_Icc hg ζ hb (Ioc_subset_Icc_self hs)]
  have hc2 : ∫ s in Ioc 0 b, g s * RCLike.re ⟪ζ s, pastHistoryRawPrimitive g ζ s⟫_ℂ =
      ∫ s in Ioc 0 b, g s * RCLike.re ⟪ζ s, f s⟫_ℂ :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [pastHistoryRawPrimitive_eq_integral_of_Icc hg ζ hb (Ioc_subset_Icc_self hs)]
  rw [hc1, hc2]
  exact heq

private lemma ibp_bounds_Ioc (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) {b : ℝ} (hb : b ∈ pastHistoryPosSet g) :
    ∫ s in Ioc 0 b, g s * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2 ≤ (2 / κ₁) ^ 2 * ‖ζ‖ ^ 2 ∧
      ∫ s in Ioc 0 b, (-g' s) * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2 ≤ (4 / κ₁) * ‖ζ‖ ^ 2 := by
  let f := pastHistoryRawPrimitive g ζ
  have hb' := mem_pastHistoryPosSet_iff.mp hb
  obtain ⟨hint_g, hint_nd, hint_ip⟩ := integrableOn_rawPrimitive_Ioc hg ζ hb
  have hm_f : AEStronglyMeasurable f (volume.restrict (Ioc 0 b)) :=
    (aestronglyMeasurable_pastHistoryRawPrimitive hg ζ).mono_measure Measure.restrict_le_self
  have hm_ζ : AEStronglyMeasurable ζ (volume.restrict (Ioc 0 b)) :=
    (Lp.aestronglyMeasurable ζ).mono_ac
      (restrict_Ioc_absolutelyContinuous_pastHistoryMeasure hg hb'.1 hb'.2)
  have hsqrt_m : AEStronglyMeasurable (fun s ↦ Real.sqrt (g s)) (volume.restrict (Ioc 0 b)) :=
    (Real.continuous_sqrt.comp_continuousOn
      (hg.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))).aestronglyMeasurable
      measurableSet_Ioc
  have hu_sq : IntegrableOn (fun s ↦ (Real.sqrt (g s) * ‖ζ s‖) ^ 2) (Ioc 0 b) volume := by
    have hfull := integrableOn_mul_norm_sq_pastHistorySpace hg.aestronglyMeasurable_Ioi
      hg.ae_nonneg_Ioi ζ
    refine (hfull.mono_set Ioc_subset_Ioi_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    rw [mul_pow, Real.sq_sqrt (hg.nonneg s hs.1.le)]
  have hv_sq : IntegrableOn (fun s ↦ (Real.sqrt (g s) * ‖f s‖) ^ 2) (Ioc 0 b) volume := by
    refine hint_g.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    rw [mul_pow, Real.sq_sqrt (hg.nonneg s hs.1.le)]
  have hcs : ∫ s in Ioc 0 b, g s * RCLike.re ⟪ζ s, f s⟫_ℂ ≤
      ‖ζ‖ * Real.sqrt (∫ s in Ioc 0 b, g s * ‖f s‖ ^ 2) := by
    have hm_prod : AEStronglyMeasurable
        (fun s ↦ (Real.sqrt (g s) * ‖ζ s‖) * (Real.sqrt (g s) * ‖f s‖))
        (volume.restrict (Ioc 0 b)) :=
      (hsqrt_m.mul hm_ζ.norm).mul (hsqrt_m.mul hm_f.norm)
    have h_int_prod : IntegrableOn (fun s ↦ (Real.sqrt (g s) * ‖ζ s‖) * (Real.sqrt (g s) * ‖f s‖))
        (Ioc 0 b) volume := by
      refine (hu_sq.add hv_sq).mono' hm_prod ?_
      filter_upwards with s
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
      nlinarith [sq_nonneg (Real.sqrt (g s) * ‖ζ s‖ - Real.sqrt (g s) * ‖f s‖)]
    have h1 : ∫ s in Ioc 0 b, g s * RCLike.re ⟪ζ s, f s⟫_ℂ ≤
        ∫ s in Ioc 0 b, (Real.sqrt (g s) * ‖ζ s‖) * (Real.sqrt (g s) * ‖f s‖) := by
      refine setIntegral_mono_on hint_ip h_int_prod measurableSet_Ioc fun s hs ↦ ?_
      have hg_nn : 0 ≤ g s := hg.nonneg s hs.1.le
      calc
        g s * RCLike.re ⟪ζ s, f s⟫_ℂ ≤ g s * (‖ζ s‖ * ‖f s‖) :=
          mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) hg_nn
        _ = (Real.sqrt (g s) * ‖ζ s‖) * (Real.sqrt (g s) * ‖f s‖) := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hg_nn]
    have h2 := setIntegral_mul_le_sqrt (hsqrt_m.mul hm_ζ.norm) (hsqrt_m.mul hm_f.norm)
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      hu_sq hv_sq
    have hu_eq : ∫ s in Ioc 0 b, (Real.sqrt (g s) * ‖ζ s‖) ^ 2 ≤ ‖ζ‖ ^ 2 := by
      rw [norm_sq_eq_integral_pastHistorySpace hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi]
      calc
        ∫ s in Ioc 0 b, (Real.sqrt (g s) * ‖ζ s‖) ^ 2
          = ∫ s in Ioc 0 b, g s * ‖ζ s‖ ^ 2 :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              rw [mul_pow, Real.sq_sqrt (hg.nonneg s hs.1.le)]
        _ ≤ ∫ s in Ioi 0, g s * ‖ζ s‖ ^ 2 :=
            setIntegral_mono_set
              (integrableOn_mul_norm_sq_pastHistorySpace
                hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi ζ)
              (hg.ae_nonneg_Ioi.mono fun s hs ↦ mul_nonneg hs (sq_nonneg _))
              Ioc_subset_Ioi_self.eventuallySubset
    have hv_eq : ∫ s in Ioc 0 b, (Real.sqrt (g s) * ‖f s‖) ^ 2 = ∫ s in Ioc 0 b, g s * ‖f s‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [mul_pow, Real.sq_sqrt (hg.nonneg s hs.1.le)]
    calc
      ∫ s in Ioc 0 b, g s * RCLike.re ⟪ζ s, f s⟫_ℂ
        ≤ Real.sqrt (∫ s in Ioc 0 b, (Real.sqrt (g s) * ‖ζ s‖) ^ 2) *
            Real.sqrt (∫ s in Ioc 0 b, (Real.sqrt (g s) * ‖f s‖) ^ 2) := h1.trans h2
      _ ≤ Real.sqrt (‖ζ‖ ^ 2) * Real.sqrt (∫ s in Ioc 0 b, g s * ‖f s‖ ^ 2) := by
          rw [hv_eq]; gcongr
      _ = ‖ζ‖ * Real.sqrt (∫ s in Ioc 0 b, g s * ‖f s‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
  let Ig := ∫ s in Ioc 0 b, g s * ‖f s‖ ^ 2
  let Ind := ∫ s in Ioc 0 b, (-g' s) * ‖f s‖ ^ 2
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    mul_nonneg (hg.nonneg s hs.1.le) (sq_nonneg _)
  have hgb_nn : 0 ≤ g b * ‖f b‖ ^ 2 := mul_nonneg (hg.nonneg b hb'.1.le) (sq_nonneg _)
  have hInd_le : Ind ≤ 2 * ‖ζ‖ * Real.sqrt Ig := by
    linarith [ibp_pastHistoryRawPrimitive_Ioc hg ζ hb]
  have hkIg_le : κ₁ * Ig ≤ Ind := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_g.const_mul κ₁) hint_nd measurableSet_Ioc fun s hs ↦ ?_
    have hle : κ₁ * g s ≤ -g' s := by linarith [hg.deriv_le s hs.1]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hIg_bound : Ig ≤ (2 / κ₁) ^ 2 * ‖ζ‖ ^ 2 := by
    rcases eq_or_lt_of_le hIg_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hsqrt_pos : 0 < Real.sqrt Ig := Real.sqrt_pos.mpr hpos
      have hsq : κ₁ * Real.sqrt Ig * Real.sqrt Ig ≤ (2 * ‖ζ‖) * Real.sqrt Ig := by
        rw [mul_assoc, Real.mul_self_sqrt hIg_nn]; linarith
      have hle_sqrt : Real.sqrt Ig ≤ (2 / κ₁) * ‖ζ‖ := by
        have h1 : κ₁ * Real.sqrt Ig ≤ 2 * ‖ζ‖ := le_of_mul_le_mul_right hsq hsqrt_pos
        rw [div_mul_eq_mul_div, le_div_iff₀ hg.decayRate_pos]; linarith
      calc
        Ig = (Real.sqrt Ig) ^ 2 := (Real.sq_sqrt hIg_nn).symm
        _ ≤ ((2 / κ₁) * ‖ζ‖) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg Ig]) hle_sqrt
        _ = (2 / κ₁) ^ 2 * ‖ζ‖ ^ 2 := by ring
  have hInd_bound : Ind ≤ (4 / κ₁) * ‖ζ‖ ^ 2 := by
    have hsqrt_le : Real.sqrt Ig ≤ (2 / κ₁) * ‖ζ‖ := by
      calc
        Real.sqrt Ig ≤ Real.sqrt ((2 / κ₁) ^ 2 * ‖ζ‖ ^ 2) := Real.sqrt_le_sqrt hIg_bound
        _ = Real.sqrt (((2 / κ₁) * ‖ζ‖) ^ 2) := by rw [mul_pow]
        _ = (2 / κ₁) * ‖ζ‖ := Real.sqrt_sq (by positivity [hg.decayRate_pos.le])
    calc
      Ind ≤ 2 * ‖ζ‖ * Real.sqrt Ig := hInd_le
      _ ≤ 2 * ‖ζ‖ * ((2 / κ₁) * ‖ζ‖) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (4 / κ₁) * ‖ζ‖ ^ 2 := by ring
  exact ⟨hIg_bound, hInd_bound⟩

private lemma integrableOn_Ioi_of_posSet {F : ℝ → ℝ} (hg : IsExponentialMemoryKernel g g' κ₁)
    (hF_pos : IntegrableOn F (pastHistoryPosSet g) volume)
    (hF_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), s ∉ pastHistoryPosSet g → F s = 0) :
    IntegrableOn F (Ioi 0) volume := by
  have hsub : pastHistoryPosSet g ⊆ Ioi 0 := fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1
  have hind : IntegrableOn ((pastHistoryPosSet g).indicator F) (Ioi 0) volume := by
    rw [integrableOn_indicator_iff (isOpen_pastHistoryPosSet hg).measurableSet.nullMeasurableSet,
      inter_eq_left.mpr hsub]
    exact hF_pos
  refine hind.congr (hF_ae.mono fun s hs ↦ ?_)
  by_cases hmem : s ∈ pastHistoryPosSet g
  · exact indicator_of_mem hmem F
  · rw [indicator_of_notMem hmem, hs hmem]

/-- Global integrability and `L²` norm bound for `pastHistoryRawPrimitive`. -/
theorem rawPrimitive_integrable_and_bound (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) :
    IntegrableOn (fun s ↦ g s * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2) (Ioi 0) volume ∧
      IntegrableOn (fun s ↦ (-g' s) * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2) (Ioi 0) volume ∧
      (∫ s in Ioi (0 : ℝ), g s * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2) ≤
        (2 / κ₁) ^ 2 * ‖ζ‖ ^ 2 := by
  let f := pastHistoryRawPrimitive g ζ
  rcases (pastHistoryPosSet g).eq_empty_or_nonempty with hemp | hne
  · have hf0 : ∀ s, f s = 0 := fun s ↦ pastHistoryRawPrimitive_eq_of_notMem g ζ (by simp [hemp])
    have h1 : (fun s ↦ g s * ‖f s‖ ^ 2) = 0 := funext fun s ↦ by simp [hf0 s]
    have h2 : (fun s ↦ (-g' s) * ‖f s‖ ^ 2) = 0 := funext fun s ↦ by simp [hf0 s]
    rw [h1, h2]
    exact ⟨integrableOn_zero, integrableOn_zero, by simp only [integral_zero']; positivity⟩
  · obtain ⟨b, hb_mem, hb_lim⟩ := exists_seq_tendsto_pastHistoryLimitFilter hg hne
    have hcov : AECover (volume.restrict (pastHistoryPosSet g)) atTop (fun n ↦ Ioc 0 (b n)) :=
      (aecover_pastHistoryPosSet_limitFilter hg hne).comp_tendsto hb_lim
    have hIoc_sub : ∀ n, Ioc 0 (b n) ⊆ pastHistoryPosSet g := fun n s hs ↦
      pastHistoryPosSet_mem_of_le hg (hb_mem n) hs.1 hs.2
    have h_res : ∀ n, (volume.restrict (pastHistoryPosSet g)).restrict (Ioc 0 (b n)) =
        volume.restrict (Ioc 0 (b n)) := fun n ↦
      Measure.restrict_restrict_of_subset (hIoc_sub n)
    have h_int_g_pos :
        IntegrableOn (fun s ↦ g s * ‖f s‖ ^ 2) (pastHistoryPosSet g) volume := by
      refine hcov.integrable_of_integral_bounded_of_nonneg_ae ((2 / κ₁) ^ 2 * ‖ζ‖ ^ 2) ?_ ?_ ?_
      · intro n; rw [IntegrableOn, h_res n]; exact (integrableOn_rawPrimitive_Ioc hg ζ (hb_mem n)).1
      · filter_upwards [ae_restrict_mem (isOpen_pastHistoryPosSet hg).measurableSet] with s hs
        exact mul_nonneg (hg.nonneg s (mem_pastHistoryPosSet_iff.mp hs).1.le) (sq_nonneg _)
      · refine Eventually.of_forall fun n ↦ ?_
        rw [h_res n]; exact (ibp_bounds_Ioc hg ζ (hb_mem n)).1
    have h_int_nd_pos :
        IntegrableOn (fun s ↦ (-g' s) * ‖f s‖ ^ 2) (pastHistoryPosSet g) volume := by
      refine hcov.integrable_of_integral_bounded_of_nonneg_ae ((4 / κ₁) * ‖ζ‖ ^ 2) ?_ ?_ ?_
      · intro n
        rw [IntegrableOn, h_res n]
        exact (integrableOn_rawPrimitive_Ioc hg ζ (hb_mem n)).2.1
      · filter_upwards [ae_restrict_mem (isOpen_pastHistoryPosSet hg).measurableSet] with s hs
        exact mul_nonneg (neg_nonneg.mpr (hg.deriv_nonpos (mem_pastHistoryPosSet_iff.mp hs).1))
          (sq_nonneg _)
      · refine Eventually.of_forall fun n ↦ ?_
        rw [h_res n]; exact (ibp_bounds_Ioc hg ζ (hb_mem n)).2
    have h_int_g_Ioi : IntegrableOn (fun s ↦ g s * ‖f s‖ ^ 2) (Ioi 0) volume := by
      refine integrableOn_Ioi_of_posSet hg h_int_g_pos ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs hnot
      simp [eq_zero_of_notMem_pastHistoryPosSet hg hs hnot]
    have h_int_nd_Ioi : IntegrableOn (fun s ↦ (-g' s) * ‖f s‖ ^ 2) (Ioi 0) volume := by
      refine integrableOn_Ioi_of_posSet hg h_int_nd_pos ?_
      filter_upwards [ae_pastHistoryPosSet_of_deriv_ne_zero hg] with s hs hnot
      by_cases hder : g' s = 0
      · simp [hder]
      · exact False.elim (hnot (hs hder))
    have h_int_le : ∫ s in Ioi (0 : ℝ), g s * ‖f s‖ ^ 2 ≤ (2 / κ₁) ^ 2 * ‖ζ‖ ^ 2 := by
      have h_eq : ∫ s in Ioi (0 : ℝ), g s * ‖f s‖ ^ 2 =
          ∫ s in pastHistoryPosSet g, g s * ‖f s‖ ^ 2 :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1)
          fun s hs ↦ by rw [eq_zero_of_notMem_pastHistoryPosSet hg hs.1 hs.2, zero_mul]
      rw [h_eq]
      refine le_of_tendsto (hcov.integral_tendsto_of_countably_generated h_int_g_pos)
        (Eventually.of_forall fun n ↦ ?_)
      rw [h_res n]; exact (ibp_bounds_Ioc hg ζ (hb_mem n)).1
    exact ⟨h_int_g_Ioi, h_int_nd_Ioi, h_int_le⟩

private lemma memLp_pastHistoryRawPrimitive (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) :
    MemLp (pastHistoryRawPrimitive g ζ) 2 (pastHistoryMeasure g) := by
  have hm : AEStronglyMeasurable (pastHistoryRawPrimitive g ζ) (pastHistoryMeasure g) :=
    (aestronglyMeasurable_pastHistoryRawPrimitive hg ζ).mono_ac
      (pastHistoryMeasure_absolutelyContinuous_volume g)
  rw [memLp_two_iff_integrable_sq_norm hm,
    integrable_pastHistoryMeasure_iff hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi]
  simpa only [smul_eq_mul] using (rawPrimitive_integrable_and_bound hg ζ).1

private lemma norm_toLp_rawPrimitive_le (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) :
    ‖(memLp_pastHistoryRawPrimitive hg ζ).toLp (pastHistoryRawPrimitive g ζ)‖ ≤
      (2 / κ₁) * ‖ζ‖ := by
  have hsq : ‖(memLp_pastHistoryRawPrimitive hg ζ).toLp (pastHistoryRawPrimitive g ζ)‖ ^ 2 ≤
      ((2 / κ₁) * ‖ζ‖) ^ 2 := by
    rw [norm_sq_eq_integral_pastHistorySpace hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi]
    have h_ae :
        (fun s ↦ g s *
          ‖((memLp_pastHistoryRawPrimitive hg ζ).toLp (pastHistoryRawPrimitive g ζ)) s‖ ^ 2)
          =ᵐ[volume.restrict (Ioi 0)] fun s ↦ g s * ‖pastHistoryRawPrimitive g ζ s‖ ^ 2 := by
      filter_upwards [ae_eq_of_ae_pastHistoryMeasure hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi
        (memLp_pastHistoryRawPrimitive hg ζ).coeFn_toLp] with s hs
      by_cases hgs : g s = 0
      · simp [hgs]
      · rw [hs hgs]
    rw [integral_congr_ae h_ae, mul_pow]
    exact (rawPrimitive_integrable_and_bound hg ζ).2.2
  exact le_of_sq_le_sq hsq (by positivity [hg.decayRate_pos.le])

/-- Past-history differentiation inverse operator `PastHistorySpace g H →L[ℂ] PastHistorySpace g H`
sending `ζ` to the `L^2_g` equivalence class of `s ↦ ∫ τ in 0..s, ζ τ` on `{s > 0 : g s > 0}`. -/
def pastHistoryPrimitive (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H] :
    PastHistorySpace g H →L[ℂ] PastHistorySpace g H :=
  LinearMap.mkContinuous
    { toFun ζ := (memLp_pastHistoryRawPrimitive hg ζ).toLp (pastHistoryRawPrimitive g ζ)
      map_add' ζ₁ ζ₂ := by
        rw [← MemLp.toLp_add]
        refine (MemLp.toLp_eq_toLp_iff (memLp_pastHistoryRawPrimitive hg (ζ₁ + ζ₂)) _).mpr ?_
        refine Eventually.of_forall fun s ↦ ?_
        rw [Pi.add_apply, pastHistoryRawPrimitive_congr_ae hg (Lp.coeFn_add ζ₁ ζ₂)]
        by_cases hs : s ∈ pastHistoryPosSet g
        · have hs' := mem_pastHistoryPosSet_iff.mp hs
          rw [pastHistoryRawPrimitive_eq_of_mem _ _ hs, pastHistoryRawPrimitive_eq_of_mem _ _ hs,
            pastHistoryRawPrimitive_eq_of_mem _ _ hs]
          simpa only [Pi.add_apply] using intervalIntegral.integral_add
            (intervalIntegrable_of_pastHistorySpace hg hs'.1 hs'.2 ζ₁)
            (intervalIntegrable_of_pastHistorySpace hg hs'.1 hs'.2 ζ₂)
        · simp [pastHistoryRawPrimitive_eq_of_notMem, hs]
      map_smul' c ζ := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine (MemLp.toLp_eq_toLp_iff (memLp_pastHistoryRawPrimitive hg (c • ζ)) _).mpr ?_
        refine Eventually.of_forall fun s ↦ ?_
        rw [Pi.smul_apply, pastHistoryRawPrimitive_congr_ae hg (Lp.coeFn_smul c ζ)]
        by_cases hs : s ∈ pastHistoryPosSet g
        · rw [pastHistoryRawPrimitive_eq_of_mem _ _ hs, pastHistoryRawPrimitive_eq_of_mem _ _ hs]
          simpa only [Pi.smul_apply] using intervalIntegral.integral_smul c (fun τ ↦ ζ τ)
        · simp [pastHistoryRawPrimitive_eq_of_notMem, hs] }
    (2 / κ₁) (norm_toLp_rawPrimitive_le hg)

/-- Almost-everywhere evaluation of `pastHistoryPrimitive hg ζ` wrt `pastHistoryMeasure g`. -/
theorem pastHistoryPrimitive_coeFn (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H]
    (ζ : PastHistorySpace g H) :
    (pastHistoryPrimitive hg ζ : ℝ → H) =ᵐ[pastHistoryMeasure g]
      fun s ↦ if 0 < g s then ∫ τ in (0 : ℝ)..s, ζ τ else 0 := by
  have h1 : (pastHistoryPrimitive hg ζ : ℝ → H) =ᵐ[pastHistoryMeasure g]
      pastHistoryRawPrimitive g ζ :=
    (memLp_pastHistoryRawPrimitive hg ζ).coeFn_toLp
  have h2 : ∀ᵐ s ∂pastHistoryMeasure g, s ∈ Ioi (0 : ℝ) := by
    rw [pastHistoryMeasure_def]
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [h1, h2] with s hs hs0
  rw [hs]
  by_cases hgs : 0 < g s
  · simp [hgs, pastHistoryRawPrimitive_eq_of_mem _ _ (mem_pastHistoryPosSet_iff.mpr ⟨hs0, hgs⟩)]
  · simp [hgs, pastHistoryRawPrimitive_eq_of_notMem _ _
      fun h ↦ hgs (mem_pastHistoryPosSet_iff.mp h).2]

/-- Almost-everywhere agreement of `(pastHistoryPrimitive hg ζ : ℝ → H)` with
`pastHistoryRawPrimitive g ζ` on `pastHistoryPosSet g`. -/
theorem pastHistoryPrimitive_ae_eq_posSet (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) :
    (pastHistoryPrimitive hg ζ : ℝ → H) =ᵐ[volume.restrict (pastHistoryPosSet g)]
      pastHistoryRawPrimitive g ζ :=
  (restrict_pastHistoryPosSet_absolutelyContinuous_pastHistoryMeasure hg).ae_eq
    (memLp_pastHistoryRawPrimitive hg ζ).coeFn_toLp

/-- Operator norm bound `‖pastHistoryPrimitive hg ζ‖ ≤ (2 / κ₁) * ‖ζ‖`. -/
theorem norm_pastHistoryPrimitive_le (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H]
    (ζ : PastHistorySpace g H) :
    ‖pastHistoryPrimitive hg ζ‖ ≤ (2 / κ₁) * ‖ζ‖ :=
  norm_toLp_rawPrimitive_le hg ζ

/-- Injectivity of `pastHistoryPrimitive hg`. -/
theorem pastHistoryPrimitive_injective (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H] :
    Function.Injective (pastHistoryPrimitive hg (H := H)) := by
  rw [injective_iff_map_eq_zero]
  intro ζ hζ
  have hae_prim : (pastHistoryPrimitive hg ζ : ℝ → H) =ᵐ[pastHistoryMeasure g] 0 := by
    rw [hζ]; exact Lp.coeFn_zero H 2 (pastHistoryMeasure g)
  have hae_pos : (fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ) =ᵐ[volume.restrict (pastHistoryPosSet g)] 0 := by
    have hae_raw := (restrict_pastHistoryPosSet_absolutelyContinuous_pastHistoryMeasure hg).ae_eq
      (hae_prim.symm.trans (pastHistoryPrimitive_coeFn hg ζ)).symm
    filter_upwards [ae_restrict_mem (isOpen_pastHistoryPosSet hg).measurableSet, hae_raw]
      with s hs hraw
    simpa [(mem_pastHistoryPosSet_iff.mp hs).2] using hraw
  have hζ_pos : ∀ᵐ s ∂volume.restrict (pastHistoryPosSet g), ζ s = 0 := by
    rw [ae_restrict_iff' (isOpen_pastHistoryPosSet hg).measurableSet]
    have h_all : ∀ q : {q : ℚ // (q : ℝ) ∈ pastHistoryPosSet g},
        ∀ᵐ s ∂volume, s ∈ Ioo 0 (q.val : ℝ) → ζ s = 0 := by
      intro q
      have hq' := mem_pastHistoryPosSet_iff.mp q.property
      have hint_q : IntervalIntegrable ζ volume 0 (q.val : ℝ) :=
        intervalIntegrable_of_pastHistorySpace hg hq'.1 hq'.2 ζ
      have hf_cont : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ) (Ioo 0 (q.val : ℝ)) := by
        have h_Icc : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ) (Icc 0 (q.val : ℝ)) := by
          simpa only [uIcc_of_le hq'.1.le] using
            intervalIntegral.continuousOn_primitive_interval' hint_q
              (by rw [uIcc_of_le hq'.1.le]; exact ⟨le_rfl, hq'.1.le⟩)
        exact h_Icc.mono Ioo_subset_Icc_self
      have hae_q :
          (fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ) =ᵐ[volume.restrict (Ioo 0 (q.val : ℝ))] 0 :=
        hae_pos.filter_mono (ae_mono (Measure.restrict_mono
          (fun _ (h : _ ∈ Ioo 0 (q.val : ℝ)) ↦ pastHistoryPosSet_mem_of_le hg q.property h.1 h.2.le)
          le_rfl))
      have hzero_q : ∀ s ∈ Ioo 0 (q.val : ℝ), ∫ τ in (0 : ℝ)..s, ζ τ = 0 := by
        intro s hs
        by_contra hne
        let U : Set ℝ := Ioo 0 (q.val : ℝ) ∩ (fun t ↦ ∫ τ in (0 : ℝ)..t, ζ τ) ⁻¹' {0}ᶜ
        have hU_open : IsOpen U :=
          hf_cont.isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl
        have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨s, hs, hne⟩
        have hU_zero : volume U = 0 := by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae_q
          have hsub_U : U ⊆ {t | ¬ (t ∈ Ioo 0 (q.val : ℝ) → (∫ τ in (0 : ℝ)..t, ζ τ) = 0)} :=
            fun t ht h ↦ ht.2 (h ht.1)
          exact measure_mono_null hsub_U (ae_iff.mp hae_q)
        exact hU_pos.ne' hU_zero
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae hint_q.ae_hasDerivAt_integral] with s hs hderiv
      have hs_u : s ∈ uIcc 0 (q.val : ℝ) := uIcc_of_le hq'.1.le ▸ Ioo_subset_Icc_self hs
      have hds1 : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, ζ τ) (ζ s) s :=
        hderiv hs_u 0 (by rw [uIcc_of_le hq'.1.le]; exact ⟨le_rfl, hq'.1.le⟩)
      have hds0 : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, ζ τ) 0 s := by
        refine (hasDerivAt_const s (0 : H)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
        exact hzero_q t ht
      exact hds1.unique hds0
    filter_upwards [ae_all_iff.mpr h_all] with s hs hsP
    obtain ⟨q, hsq, hqP⟩ := exists_rat_pastHistoryPosSet_gt hg hsP
    exact hs ⟨q, hqP⟩ ⟨(mem_pastHistoryPosSet_iff.mp hsP).1, hsq⟩
  exact Lp.ext
    (((pastHistoryMeasure_absolutelyContinuous_restrict_pastHistoryPosSet g).ae_eq hζ_pos).trans
      (Lp.coeFn_zero H 2 (pastHistoryMeasure g)).symm)

end RawPrimitiveAndIBP

end MeasureTheory
