module

public import PaperLib.Probability.CentralLimitTheorem.StablePolarBridge

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Stable.LevyKhintchine
import TauCeti.Probability.Distributions.Stable.SmallJump.Basic

/-!
# Shift Invariance of Vague Convergence and Shifted Truncated Moment Limits

Develops shift invariance of vague convergence away from zero and truncated covariance/drift
limits for centered rescaled laws in a finite-dimensional real inner product space $E$:

1. **Shift invariance of vague convergence away from zero**
   (`ProbabilityTheory.TendstoVagueAwayFromZero.map_add`,
   `ProbabilityTheory.tendstoVagueAwayFromZero_map_add_iff`): deterministic translations `b n → 0`
   preserve vague convergence away from zero.
2. **Shifted truncated moment convergence**
   (`ProbabilityTheory.tendsto_nat_mul_norm_sq_centering`,
   `ProbabilityTheory.tendsto_truncatedCov_shifted`,
   `ProbabilityTheory.tendsto_truncatedDrift_shifted`): quadratic smallness of centering shifts
   `n * ‖n⁻¹ • iso (δ_n)‖^2 → 0` and convergence of shifted truncated covariances and drifts
   under `HasMultivariateStableTail μ α Γ`.

## Main declarations

* `ProbabilityTheory.TendstoVagueAwayFromZero.map_add`,
  `ProbabilityTheory.tendstoVagueAwayFromZero_map_add_iff`.
* `ProbabilityTheory.tendsto_nat_mul_norm_sq_centering`,
  `ProbabilityTheory.tendsto_truncatedCov_shifted`,
  `ProbabilityTheory.tendsto_truncatedDrift_shifted`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : ℝ) (n : ℕ) : E → Euc (Module.finrank ℝ E) :=
  (stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·)

private lemma measurable_scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α : ℝ) (n : ℕ) :
    Measurable (scaledIsoMap (E := E) α n) :=
  (stdOrthonormalBasis ℝ E).repr.continuous.measurable.comp
    (continuous_const.smul continuous_id).measurable

private abbrev scaledIsoMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E) (α : ℝ) (n : ℕ) :
    Measure (Euc (Module.finrank ℝ E)) :=
  μ.map (scaledIsoMap (E := E) α n)

private lemma isProbabilityMeasure_scaledIsoMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (α : ℝ) (n : ℕ) :
    IsProbabilityMeasure (scaledIsoMeasure μ α n) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr inferInstance

private lemma abs_apply_le_norm {d : ℕ} (z : Euc d) (i : Fin d) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

/-! ### Shift invariance of vague convergence away from zero -/

section VagueShift

private lemma frontier_norm_ge_subset {d : ℕ} (r : ℝ) :
    frontier {z : Euc d | r ≤ ‖z‖} ⊆ {z : Euc d | ‖z‖ = r} := by
  intro z hz
  have hcl : r ≤ ‖z‖ := (isClosed_le continuous_const continuous_norm).closure_subset hz.1
  have hsub : {w : Euc d | r < ‖w‖} ⊆ {w : Euc d | r ≤ ‖w‖} :=
    fun _ hw ↦ le_of_lt (Set.mem_ofPred_eq.mp hw)
  have hint : ¬ (r < ‖z‖) := fun hlt ↦ hz.2 (interior_maximal hsub
    (isOpen_lt continuous_const continuous_norm) hlt)
  exact le_antisymm (not_lt.mp hint) hcl

private lemma frontier_norm_annulus_subset {d : ℕ} (a b : ℝ) :
    frontier {z : Euc d | a ≤ ‖z‖ ∧ ‖z‖ < b} ⊆
      {z : Euc d | ‖z‖ = a} ∪ {z : Euc d | ‖z‖ = b} := by
  intro z hz
  have hsub_cl : {w : Euc d | a ≤ ‖w‖ ∧ ‖w‖ < b} ⊆ {w : Euc d | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} :=
    fun _ hw ↦ ⟨hw.1, hw.2.le⟩
  have hcl : a ≤ ‖z‖ ∧ ‖z‖ ≤ b :=
    ((isClosed_le (continuous_const : Continuous fun _ : Euc d ↦ a) continuous_norm).inter
      (isClosed_le continuous_norm
        (continuous_const : Continuous fun _ : Euc d ↦ b))).closure_subset_iff.mpr hsub_cl hz.1
  have hsub_int : {w : Euc d | a < ‖w‖ ∧ ‖w‖ < b} ⊆ {w : Euc d | a ≤ ‖w‖ ∧ ‖w‖ < b} :=
    fun _ hw ↦ ⟨hw.1.le, hw.2⟩
  have hint : ¬ (a < ‖z‖ ∧ ‖z‖ < b) := fun h ↦ hz.2 (interior_mono hsub_int
    (((isOpen_lt (continuous_const : Continuous fun _ : Euc d ↦ a) continuous_norm).inter
      (isOpen_lt continuous_norm
        (continuous_const : Continuous fun _ : Euc d ↦ b))).interior_eq.symm ▸ h))
  rcases hcl.1.eq_or_lt with hza | hza
  · exact Or.inl hza.symm
  · exact Or.inr (le_antisymm hcl.2 (not_lt.mp fun hzb ↦ hint ⟨hza, hzb⟩))

private lemma frontier_norm_open_annulus_subset {d : ℕ} (a b : ℝ) :
    frontier {z : Euc d | a < ‖z‖ ∧ ‖z‖ < b} ⊆
      {z : Euc d | ‖z‖ = a} ∪ {z : Euc d | ‖z‖ = b} := by
  intro z hz
  have hsub_cl : {w : Euc d | a < ‖w‖ ∧ ‖w‖ < b} ⊆ {w : Euc d | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} :=
    fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩
  have hcl : a ≤ ‖z‖ ∧ ‖z‖ ≤ b :=
    ((isClosed_le (continuous_const : Continuous fun _ : Euc d ↦ a) continuous_norm).inter
      (isClosed_le continuous_norm
        (continuous_const : Continuous fun _ : Euc d ↦ b))).closure_subset_iff.mpr hsub_cl hz.1
  have hint : ¬ (a < ‖z‖ ∧ ‖z‖ < b) := fun h ↦ hz.2
    (((isOpen_lt (continuous_const : Continuous fun _ : Euc d ↦ a) continuous_norm).inter
      (isOpen_lt continuous_norm
        (continuous_const : Continuous fun _ : Euc d ↦ b))).interior_eq.symm ▸ h)
  rcases hcl.1.eq_or_lt with hza | hza
  · exact Or.inl hza.symm
  · exact Or.inr (le_antisymm hcl.2 (not_lt.mp fun hzb ↦ hint ⟨hza, hzb⟩))

/-- Vague convergence away from zero is invariant under vanishing deterministic translations
`b n → 0`. -/
theorem TendstoVagueAwayFromZero.map_add {d : ℕ}
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (htend : TendstoVagueAwayFromZero μs ν)
    {b : ℕ → EuclideanSpace ℝ (Fin d)} (hb : Tendsto b atTop (𝓝 0)) :
    TendstoVagueAwayFromZero (fun n ↦ (μs n).map (· + b n)) ν := by
  rw [tendstoVagueAwayFromZero_iff]
  intro f ⟨ε, hε, hf⟩
  have hdiff : Tendsto (fun n ↦ ∫ x, (f (x + b n) - f x) ∂(μs n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨r, hr, hr_null⟩ := hν.exists_norm_sphere_eq_zero (by linarith : ε / 4 < ε / 3)
    have hrpos : 0 < r := by linarith [hr.1]
    have htail_k : Tendsto (fun k : ℕ ↦ ν.real {z : Euc d | (k + 1 : ℝ) ≤ ‖z‖}) atTop (𝓝 0) := by
      let A : ℕ → Set (Euc d) := fun k ↦ {z | (k + 1 : ℝ) ≤ ‖z‖}
      have h0 : ν (A 0) ≠ ⊤ := by simpa [A] using (hν.measure_norm_ge_lt_top zero_lt_one).ne
      have hinter : ⋂ k : ℕ, A k = ∅ := by
        ext z; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_le]
        exact ⟨Nat.floor ‖z‖, by linarith [Nat.lt_floor_add_one ‖z‖]⟩
      have hmeas_tend : Tendsto (fun k : ℕ ↦ ν (A k)) atTop (𝓝 0) := by
        have ht := tendsto_measure_iInter_atTop (μ := ν) (s := A)
          (fun k ↦ (isClosed_le (continuous_const : Continuous fun _ : Euc d ↦ (k + 1 : ℝ))
            continuous_norm).measurableSet.nullMeasurableSet)
          (fun k l hkl z (hz : (l + 1 : ℝ) ≤ ‖z‖) ↦ by
            have hk : (k : ℝ) ≤ l := Nat.cast_le.mpr hkl
            exact le_trans (by linarith) hz)
          ⟨0, h0⟩
        simpa [Function.comp_def, hinter] using ht
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
    have hK_ev : ∀ᶠ k : ℕ in atTop,
        r + 1 < (k + 1 : ℝ) ∧
          (2 * ‖f‖ + 1) * ν.real {z : Euc d | (k + 1 : ℝ) ≤ ‖z‖} < η / 3 :=
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (r + 1) |>.mono fun k hk ↦
        by linarith).and ((((htail_k.const_mul (2 * ‖f‖ + 1))).eventually
          (gt_mem_nhds (by rw [mul_zero]; positivity))))
    obtain ⟨K, hKr, hKtail⟩ := hK_ev.exists
    obtain ⟨R, hR, hR_null⟩ := hν.exists_norm_sphere_eq_zero (by linarith : (K + 1 : ℝ) < K + 2)
    have hrR : r < R := by linarith [hR.1]
    have hRtail : (2 * ‖f‖ + 1) * ν.real {z : Euc d | R ≤ ‖z‖} < η / 3 := by
      have hle : ν.real {z : Euc d | R ≤ ‖z‖} ≤ ν.real {z : Euc d | (K + 1 : ℝ) ≤ ‖z‖} :=
        measureReal_mono (fun z hz ↦ hR.1.le.trans hz)
          (hν.measure_norm_ge_lt_top (by positivity)).ne
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt hKtail
    let M : ℝ := ν.real {z : Euc d | r ≤ ‖z‖} + 1
    have hMpos : 0 < M := by positivity
    have hmass_r : Tendsto (fun n ↦ (μs n).real {z : Euc d | r ≤ ‖z‖}) atTop
        (𝓝 (ν.real {z : Euc d | r ≤ ‖z‖})) :=
      htend.tendsto_measureReal hν hrpos
        (isClosed_le continuous_const continuous_norm).measurableSet
        (fun _ hz ↦ hz) (measure_mono_null (frontier_norm_ge_subset r) hr_null)
    have hmass_R : Tendsto (fun n ↦ (μs n).real {z : Euc d | R ≤ ‖z‖}) atTop
        (𝓝 (ν.real {z : Euc d | R ≤ ‖z‖})) :=
      htend.tendsto_measureReal hν (hrpos.trans hrR)
        (isClosed_le continuous_const continuous_norm).measurableSet
        (fun _ hz ↦ hz) (measure_mono_null (frontier_norm_ge_subset R) hR_null)
    have huc := (isCompact_closedBall (0 : Euc d) (R + 1)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (2 * M)) (by positivity)
    have hb_norm : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hb
    filter_upwards
      [hb_norm.eventually
         (gt_mem_nhds (lt_min (lt_min (by positivity : 0 < ε / 3) zero_lt_one) hδ)),
       hmass_r.eventually (gt_mem_nhds (by linarith : ν.real {z : Euc d | r ≤ ‖z‖} < M)),
       (hmass_R.const_mul (2 * ‖f‖ + 1)).eventually
         (gt_mem_nhds (by linarith : (2 * ‖f‖ + 1) * ν.real {z : Euc d | R ≤ ‖z‖} < η / 2))] with
      n hbn hmr hmR
    have hbn_eps : ‖b n‖ < ε / 3 := lt_of_lt_of_le hbn ((min_le_left _ _).trans (min_le_left _ _))
    have hbn_one : ‖b n‖ < 1 := lt_of_lt_of_le hbn ((min_le_left _ _).trans (min_le_right _ _))
    have hbn_del : ‖b n‖ < δ := lt_of_lt_of_le hbn (min_le_right _ _)
    let A₁ : Set (Euc d) := {z | r ≤ ‖z‖ ∧ ‖z‖ < R}
    let A₂ : Set (Euc d) := {z | R ≤ ‖z‖}
    have hm1 : MeasurableSet A₁ :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hm2 : MeasurableSet A₂ := (isClosed_le continuous_const continuous_norm).measurableSet
    have hdiff_int : Integrable (fun x ↦ f (x + b n) - f x) (μs n) :=
      ((integrable_const ‖f‖).mono'
        (f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ f.norm_coe_le_norm (x + b n))).sub (f.integrable _)
    have hpt : ∀ x : Euc d, |f (x + b n) - f x| ≤
        A₁.indicator (fun _ ↦ η / (2 * M)) x + A₂.indicator (fun _ ↦ 2 * ‖f‖) x := by
      intro x
      by_cases hxR : R ≤ ‖x‖
      · rw [Set.indicator_of_notMem (fun (hx : r ≤ ‖x‖ ∧ ‖x‖ < R) ↦ hxR.not_gt hx.2),
          Set.indicator_of_mem (show x ∈ A₂ from hxR), zero_add]
        calc |f (x + b n) - f x| ≤ |f (x + b n)| + |f x| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _)
              (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring
      · have hxltR : ‖x‖ < R := not_le.mp hxR
        rw [Set.indicator_of_notMem (show x ∉ A₂ from hxR), add_zero]
        by_cases hxr : r ≤ ‖x‖
        · rw [Set.indicator_of_mem (show x ∈ A₁ from ⟨hxr, hxltR⟩)]
          have hx_mem : x ∈ Metric.closedBall (0 : Euc d) (R + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith
          have hxb_mem : x + b n ∈ Metric.closedBall (0 : Euc d) (R + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_add_le x (b n)).trans (by linarith)
          have hdist : dist (x + b n) x < δ := by simpa [dist_eq_norm] using hbn_del
          exact (hδ_unif (x + b n) hxb_mem x hx_mem hdist).le
        · rw [Set.indicator_of_notMem (fun (hx : r ≤ ‖x‖ ∧ ‖x‖ < R) ↦ hxr hx.1)]
          have hxlt_r : ‖x‖ < r := not_le.mp hxr
          have hx_eps : ‖x‖ < ε := hxlt_r.trans (by linarith [hr.2])
          have hxb_eps : ‖x + b n‖ < ε := (norm_add_le x (b n)).trans_lt (by linarith [hr.2])
          rw [hf _ hxb_eps, hf _ hx_eps, sub_zero, abs_zero]
    have hbd : |∫ x, (f (x + b n) - f x) ∂(μs n)| < η := by
      have hint_bnd : ∫ x, |f (x + b n) - f x| ∂(μs n) ≤
          (η / (2 * M)) * (μs n).real A₁ + (2 * ‖f‖) * (μs n).real A₂ := by
        have h_mono := integral_mono hdiff_int.abs
          (((integrable_const (η / (2 * M))).indicator hm1).add
            ((integrable_const (2 * ‖f‖)).indicator hm2)) hpt
        change ∫ x, |f (x + b n) - f x| ∂(μs n) ≤
          ∫ x, (A₁.indicator (fun _ ↦ η / (2 * M)) x + A₂.indicator (fun _ ↦ 2 * ‖f‖) x)
            ∂(μs n) at h_mono
        rw [integral_add ((integrable_const (η / (2 * M))).indicator hm1)
          ((integrable_const (2 * ‖f‖)).indicator hm2),
          integral_indicator hm1, integral_indicator hm2,
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h_mono
        linarith
      have hA₁_le : (μs n).real A₁ ≤ M :=
        (measureReal_mono (fun (z : Euc d) (hz : z ∈ A₁) ↦ hz.1) (measure_ne_top _ _)).trans hmr.le
      have hterm1 : (η / (2 * M)) * (μs n).real A₁ ≤ η / 2 := by
        calc (η / (2 * M)) * (μs n).real A₁ ≤ (η / (2 * M)) * M :=
              mul_le_mul_of_nonneg_left hA₁_le (by positivity)
          _ = η / 2 := by field_simp [hMpos.ne']
      have hterm2 : (2 * ‖f‖) * (μs n).real A₂ < η / 2 := by
        calc (2 * ‖f‖) * (μs n).real A₂ ≤ (2 * ‖f‖ + 1) * (μs n).real A₂ :=
              mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
          _ < η / 2 := hmR
      calc |∫ x, (f (x + b n) - f x) ∂(μs n)|
            ≤ ∫ x, |f (x + b n) - f x| ∂(μs n) := abs_integral_le_integral_abs
        _ ≤ (η / (2 * M)) * (μs n).real A₁ + (2 * ‖f‖) * (μs n).real A₂ := hint_bnd
        _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
        _ = η := add_halves η
    simpa [Real.dist_eq, sub_zero] using hbd
  have hsum_tend := ((tendstoVagueAwayFromZero_iff _ _).mp htend f ⟨ε, hε, hf⟩).add hdiff
  rw [add_zero] at hsum_tend
  refine hsum_tend.congr' ?_
  filter_upwards with n
  have hf_shift : Integrable (fun x ↦ f (x + b n)) (μs n) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.comp (continuous_add_const (b n))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm (x + b n))
  rw [integral_map (continuous_add_const (b n)).aemeasurable
    f.continuous.aestronglyMeasurable, integral_sub hf_shift (f.integrable _)]
  ring

/-- Equivalence between vague convergence away from zero of shifted measures
`(μs n).map (· + b n)` and the original sequence `μs n` whenever `b n → 0`. -/
theorem tendstoVagueAwayFromZero_map_add_iff {d : ℕ}
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    {b : ℕ → EuclideanSpace ℝ (Fin d)} (hb : Tendsto b atTop (𝓝 0)) :
    TendstoVagueAwayFromZero (fun n ↦ (μs n).map (· + b n)) ν ↔
      TendstoVagueAwayFromZero μs ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_add hν hb⟩
  have hrev := h.map_add hν (by simpa using hb.neg)
  have heq : (fun n ↦ ((μs n).map (· + b n)).map (· + -b n)) = μs := by
    funext n
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  simpa [heq] using hrev

end VagueShift

/-! ### Shifted truncated covariance and drift limits -/

section ShiftedTruncatedLimits

private lemma sq_setIntegral_le_setIntegral_sq {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {A : Set X} (hAm : MeasurableSet A)
    {g : X → ℝ} (hg : IntegrableOn g A P) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) A P) :
    (∫ x in A, g x ∂P) ^ 2 ≤ ∫ x in A, g x ^ 2 ∂P := by
  let t : ℝ := ∫ x in A, g x ∂P
  let p : ℝ := P.real A
  have hp1 : p ≤ 1 := measureReal_le_one
  have hnn : 0 ≤ ∫ x in A, (g x - t) ^ 2 ∂P :=
    setIntegral_nonneg hAm (fun _ _ ↦ sq_nonneg _)
  have heq : ∫ x in A, (g x - t) ^ 2 ∂P = (∫ x in A, g x ^ 2 ∂P) - (2 - p) * t ^ 2 := by
    have hfun : (fun x ↦ (g x - t) ^ 2) = fun x ↦ (g x ^ 2 - 2 * t * g x) + t ^ 2 := by
      ext x; ring
    rw [hfun]
    have hg1 : IntegrableOn (fun x ↦ g x ^ 2 - 2 * t * g x) A P :=
      hg2.sub (hg.const_mul (2 * t))
    have heq' : ∫ x in A, ((fun x ↦ g x ^ 2 - 2 * t * g x) x + (fun _ ↦ t ^ 2) x) ∂P =
        ∫ x in A, (g x ^ 2 - 2 * t * g x) ∂P + ∫ _ in A, t ^ 2 ∂P :=
      integral_add hg1 integrableOn_const
    rw [heq', integral_sub hg2 (hg.const_mul (2 * t)), integral_const_mul, setIntegral_const,
      smul_eq_mul]
    change (∫ x in A, g x ^ 2 ∂P) - 2 * t * t + p * t ^ 2 = _
    ring
  rw [heq] at hnn
  have hsq : t ^ 2 ≤ (2 - p) * t ^ 2 := by nlinarith [sq_nonneg t]
  linarith

private lemma iso_centering_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {α : ℝ}
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) {n : ℕ} (hn : 1 ≤ n) :
    (stdOrthonormalBasis ℝ E).repr (stableAttractionCentering μ α Γ n) =
      (n : ℝ) • (∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z
        ∂(scaledIsoMeasure μ α n)) - (stableInfDivChar α Γ hΓ).drift := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < (n : ℝ) ^ (-(1 / α)) := Real.rpow_pos_of_pos hn_pos _
  have hmE : MeasurableSet {y : E | ‖y‖ < (n : ℝ) ^ (1 / α)} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmZ : MeasurableSet {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hint_ball : IntegrableOn (fun y : E ↦ ((n : ℝ) ^ (-(1 / α))) • y)
      {y : E | ‖y‖ < (n : ℝ) ^ (1 / α)} μ := by
    refine (integrableOn_const (C := (1 : ℝ))).mono'
      (continuous_const.smul continuous_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmE] with y hy
    have hy' : ‖y‖ < (n : ℝ) ^ (1 / α) := hy
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    calc (n : ℝ) ^ (-(1 / α)) * ‖y‖ ≤ (n : ℝ) ^ (-(1 / α)) * (n : ℝ) ^ (1 / α) :=
          mul_le_mul_of_nonneg_left hy'.le hr_pos.le
      _ = 1 := by rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
  have hpre : scaledIsoMap (E := E) α n ⁻¹' {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} =
      {y : E | ‖y‖ < (n : ℝ) ^ (1 / α)} := by
    ext y
    change ‖(stdOrthonormalBasis ℝ E).repr ((n : ℝ) ^ (-(1 / α)) • y)‖ < 1 ↔
      ‖y‖ < (n : ℝ) ^ (1 / α)
    rw [(stdOrthonormalBasis ℝ E).repr.norm_map, norm_smul, Real.norm_of_nonneg hr_pos.le,
      Real.rpow_neg hn_pos.le, inv_mul_eq_div, div_lt_one (Real.rpow_pos_of_pos hn_pos _)]
  have hint_z : ∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z ∂(scaledIsoMeasure μ α n) =
      ∫ y in {y : E | ‖y‖ < (n : ℝ) ^ (1 / α)}, iso (((n : ℝ) ^ (-(1 / α))) • y) ∂μ := by
    have hm_eq := integral_map (measurable_scaledIsoMap (E := E) α n).aemeasurable
      (measurable_id.indicator hmZ).aestronglyMeasurable (μ := μ)
    rw [← integral_indicator hmZ, ← integral_indicator hmE]
    change ∫ z, {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}.indicator id z
        ∂(μ.map (scaledIsoMap (E := E) α n)) = _
    rw [hm_eq]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ {y : E | ‖y‖ < (n : ℝ) ^ (1 / α)}
    · have hy' : scaledIsoMap (E := E) α n y ∈ {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} := by
        rwa [← hpre] at hy
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]; rfl
    · have hy' : scaledIsoMap (E := E) α n y ∉ {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} := by
        rwa [← hpre] at hy
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  rw [stableAttractionCentering_def, map_sub, map_smul, stableInfDivChar_drift]
  congr 2
  rw [hint_z]
  exact (iso.toContinuousLinearMap.integral_comp_comm hint_ball).symm

/-- The centering shifts `b_n := n⁻¹ • iso (δ_n)` satisfy `n * ‖b_n‖^2 → 0` for all
`α ∈ (0, 2)` when `HasMultivariateStableTail μ α Γ` holds. -/
theorem tendsto_nat_mul_norm_sq_centering {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (htail : HasMultivariateStableTail μ α Γ) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * ‖(n : ℝ)⁻¹ • (stdOrthonormalBasis ℝ E).repr
          (stableAttractionCentering μ α Γ n)‖ ^ 2)
      atTop (𝓝 0) := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  let c := stableInfDivChar α Γ hΓ
  let b : ℕ → Euc (Module.finrank ℝ E) := fun n ↦
    (n : ℝ)⁻¹ • iso (stableAttractionCentering μ α Γ n)
  let μs := scaledIsoMeasure μ α
  have _ : ∀ n, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  obtain ⟨M, hM, hbd⟩ := tail_rpow_le_of_hasMultivariateStableTail hα.1 hΓ htail
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2α : 0 < 2 - α := sub_pos.mpr hα.2
  have hden : 0 < 1 - α / 2 := by linarith [hα.2]
  have hr₀_ev : ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, 3 * (M / (1 - α / 2)) * r₀ ^ (2 - α) < ε / 2 := by
    have ht0 : Tendsto (fun k : ℕ ↦ 3 * (M / (1 - α / 2)) * (1 / (k + 2 : ℝ)) ^ (2 - α))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹) ^ (2 - α)) atTop (𝓝 0) := by
        refine ((tendsto_rpow_atTop h2α).inv_tendsto_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).congr
          fun k ↦ ?_
        exact (Real.inv_rpow (by positivity) _).symm
      simpa [one_div] using hpow.const_mul (3 * (M / (1 - α / 2)))
    obtain ⟨K, hK⟩ := (ht0.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨1 / (K + 2 : ℝ), ⟨by positivity, ?_⟩, hK⟩
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨r₀, hr₀, hr₀_bd⟩ := hr₀_ev
  let t₁ : ℕ → ℝ := fun n ↦ ∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < r₀}, ‖z‖ ∂(μs n)
  let t₂ : ℕ → ℝ := fun n ↦
    ∫ z in {z : Euc (Module.finrank ℝ E) | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖z‖ ∂(μs n)
  let t₃ : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ‖c.drift‖
  let C₂ : ℝ := M * (r₀ / 2) ^ (-α)
  have hm_ball : MeasurableSet {z : Euc (Module.finrank ℝ E) | ‖z‖ < r₀} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hm_ann : MeasurableSet {z : Euc (Module.finrank ℝ E) | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1} :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hm_unit : MeasurableSet {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have htail_ev : Tendsto (fun n : ℕ ↦ 3 * C₂ ^ 2 * (n : ℝ)⁻¹ + 3 * ‖c.drift‖ ^ 2 * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (3 * C₂ ^ 2)).add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3 * ‖c.drift‖ ^ 2))
    simpa [mul_zero, add_zero] using h1
  filter_upwards [eventually_ge_atTop 1, htail_ev.eventually (gt_mem_nhds (half_pos hε))]
    with n hn htail_bd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_unit : IntegrableOn (fun z : Euc (Module.finrank ℝ E) ↦ z) {z | ‖z‖ < 1} (μs n) :=
    (integrableOn_const (C := (1 : ℝ))).mono' aestronglyMeasurable_id
      ((ae_restrict_mem hm_unit).mono fun z hz ↦ (show ‖z‖ < 1 from hz).le)
  have hint_norm_unit : IntegrableOn (fun z : Euc (Module.finrank ℝ E) ↦ ‖z‖)
      {z | ‖z‖ < 1} (μs n) := hint_unit.norm
  have hsplit : {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} =
      {z | ‖z‖ < r₀} ∪ {z | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1} := by
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h1 ↦ (lt_or_ge ‖z‖ r₀).imp id (fun h ↦ ⟨h, h1⟩),
      fun h ↦ h.elim (fun h ↦ h.trans hr₀.2) And.right⟩
  have hdisj : Disjoint {z : Euc (Module.finrank ℝ E) | ‖z‖ < r₀}
      {z | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge h2.1
  have hbn_eq : b n = (∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z ∂(μs n)) -
      (n : ℝ)⁻¹ • c.drift := by
    dsimp only [b]
    rw [iso_centering_eq μ hΓ hn, smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hb_norm : ‖b n‖ ≤ t₁ n + t₂ n + t₃ n := by
    rw [hbn_eq]
    have h1 : ‖∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z ∂(μs n)‖ ≤
        ∫ z in {z | ‖z‖ < 1}, ‖z‖ ∂(μs n) := norm_integral_le_integral_norm _
    have h2 : ∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, ‖z‖ ∂(μs n) = t₁ n + t₂ n := by
      rw [hsplit, setIntegral_union hdisj hm_ann
        (hint_norm_unit.mono_set (fun z (hz : ‖z‖ < r₀) ↦ hz.trans hr₀.2))
        (hint_norm_unit.mono_set (fun z hz ↦ hz.2))]
    have h3 : ‖(n : ℝ)⁻¹ • c.drift‖ = t₃ n := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc ‖(∫ z in {z | ‖z‖ < 1}, z ∂(μs n)) - (n : ℝ)⁻¹ • c.drift‖
          ≤ ‖∫ z in {z | ‖z‖ < 1}, z ∂(μs n)‖ + ‖(n : ℝ)⁻¹ • c.drift‖ := norm_sub_le _ _
      _ ≤ (t₁ n + t₂ n) + t₃ n := add_le_add (h1.trans_eq h2) h3.le
  have ht1_nn : 0 ≤ t₁ n := setIntegral_nonneg hm_ball (fun _ _ ↦ norm_nonneg _)
  have ht2_nn : 0 ≤ t₂ n := setIntegral_nonneg hm_ann (fun _ _ ↦ norm_nonneg _)
  have ht3_nn : 0 ≤ t₃ n := by positivity
  have hsq_le : ‖b n‖ ^ 2 ≤ 3 * (t₁ n ^ 2 + t₂ n ^ 2 + t₃ n ^ 2) := by
    calc ‖b n‖ ^ 2 ≤ (t₁ n + t₂ n + t₃ n) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (b n)]) hb_norm
      _ ≤ 3 * (t₁ n ^ 2 + t₂ n ^ 2 + t₃ n ^ 2) := by
          nlinarith [sq_nonneg (t₁ n - t₂ n), sq_nonneg (t₂ n - t₃ n), sq_nonneg (t₁ n - t₃ n)]
  have ht1_int : IntegrableOn (fun z : Euc (Module.finrank ℝ E) ↦ ‖z‖) {z | ‖z‖ < r₀} (μs n) :=
    hint_norm_unit.mono_set (fun z (hz : ‖z‖ < r₀) ↦ hz.trans hr₀.2)
  have ht1_sq_int : IntegrableOn (fun z : Euc (Module.finrank ℝ E) ↦ ‖z‖ ^ 2)
      {z | ‖z‖ < r₀} (μs n) :=
    (integrableOn_const (C := r₀ ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
      ((ae_restrict_mem hm_ball).mono fun z hz ↦ by
        have hz' : ‖z‖ < r₀ := hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg z]) hz'.le)
  have hn_t1 : 3 * (n : ℝ) * t₁ n ^ 2 < ε / 2 := by
    have hcs := sq_setIntegral_le_setIntegral_sq hm_ball ht1_int ht1_sq_int
    have hmom := nat_mul_setIntegral_norm_sq_ball_le hα hM hbd n hr₀.1
    change (n : ℝ) * ∫ z in {z | ‖z‖ < r₀}, ‖z‖ ^ 2 ∂(μs n) ≤
      (M / (1 - α / 2)) * r₀ ^ (2 - α) at hmom
    calc 3 * (n : ℝ) * t₁ n ^ 2
          ≤ 3 * ((n : ℝ) * ∫ z in {z | ‖z‖ < r₀}, ‖z‖ ^ 2 ∂(μs n)) := by
            nlinarith [hcs, hn_pos]
      _ ≤ 3 * ((M / (1 - α / 2)) * r₀ ^ (2 - α)) := mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = 3 * (M / (1 - α / 2)) * r₀ ^ (2 - α) := by ring
      _ < ε / 2 := hr₀_bd
  have ht2_bd : t₂ n ≤ (n : ℝ)⁻¹ * C₂ := by
    have h1 : t₂ n ≤ ∫ z in {z | r₀ / 2 < ‖z‖}, (1 : ℝ) ∂(μs n) := by
      have hm1 : ∫ z in {z | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖z‖ ∂(μs n) ≤
          ∫ z in {z | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1}, (1 : ℝ) ∂(μs n) :=
        setIntegral_mono_on (hint_norm_unit.mono_set (fun z hz ↦ hz.2)) integrableOn_const
          hm_ann fun _ hz ↦ hz.2.le
      have hsub : {z : Euc (Module.finrank ℝ E) | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆
          {z | r₀ / 2 < ‖z‖} := fun z hz ↦ by
        have hz1 : r₀ ≤ ‖z‖ := hz.1
        change r₀ / 2 < ‖z‖
        linarith [hr₀.1]
      exact hm1.trans (setIntegral_mono_set integrableOn_const (ae_of_all _ fun _ ↦ zero_le_one)
        hsub.eventuallySubset)
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    have htail_r₀ := nat_mul_norm_gt_le_of_tail hα.1 hM hbd n (by linarith [hr₀.1] : 0 < r₀ / 2)
    change (n : ℝ) * (μs n).real {z | r₀ / 2 < ‖z‖} ≤ C₂ at htail_r₀
    have hle_inv : (μs n).real {z | r₀ / 2 < ‖z‖} ≤ (n : ℝ)⁻¹ * C₂ := by
      rw [inv_mul_eq_div, le_div_iff₀ hn_pos]; linarith
    exact h1.trans hle_inv
  have hn_t2_t3 : 3 * (n : ℝ) * (t₂ n ^ 2 + t₃ n ^ 2) < ε / 2 := by
    have ht2_sq : t₂ n ^ 2 ≤ ((n : ℝ)⁻¹ * C₂) ^ 2 :=
      sq_le_sq' (by linarith) ht2_bd
    have hsimp1 : (n : ℝ) * ((n : ℝ)⁻¹ * C₂) ^ 2 = C₂ ^ 2 * (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
    have hsimp2 : (n : ℝ) * t₃ n ^ 2 = ‖c.drift‖ ^ 2 * (n : ℝ)⁻¹ := by
      dsimp only [t₃]; field_simp [hn_pos.ne']
    calc 3 * (n : ℝ) * (t₂ n ^ 2 + t₃ n ^ 2)
          ≤ 3 * (n : ℝ) * (((n : ℝ)⁻¹ * C₂) ^ 2 + t₃ n ^ 2) := by
            nlinarith [ht2_sq, hn_pos]
      _ = 3 * ((n : ℝ) * ((n : ℝ)⁻¹ * C₂) ^ 2) + 3 * ((n : ℝ) * t₃ n ^ 2) := by ring
      _ = 3 * C₂ ^ 2 * (n : ℝ)⁻¹ + 3 * ‖c.drift‖ ^ 2 * (n : ℝ)⁻¹ := by
            rw [hsimp1, hsimp2]; ring
      _ < ε / 2 := htail_bd
  have hres : (n : ℝ) * ‖b n‖ ^ 2 < ε := by
    have h0 : 0 ≤ (n : ℝ) * ‖b n‖ ^ 2 := by positivity
    calc (n : ℝ) * ‖b n‖ ^ 2
          ≤ (n : ℝ) * (3 * (t₁ n ^ 2 + t₂ n ^ 2 + t₃ n ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_le hn_pos.le
      _ = 3 * (n : ℝ) * t₁ n ^ 2 + 3 * (n : ℝ) * (t₂ n ^ 2 + t₃ n ^ 2) := by ring
      _ < ε / 2 + ε / 2 := add_lt_add hn_t1 hn_t2_t3
      _ = ε := add_halves ε
  simpa [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ (n : ℝ) * ‖b n‖ ^ 2 by positivity)]
    using hres

private def clampCoord (d : ℕ) (i : Fin d) (R : ℝ) (hR : 0 ≤ R) :
    BoundedContinuousFunction (Euc d) ℝ where
  toFun z := max (-R) (min R (z i))
  continuous_toFun := continuous_const.max
    (continuous_const.min (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous)
  map_bounded' := ⟨2 * R, fun x y ↦ by
    rw [Real.dist_eq]
    have hx : |max (-R) (min R (x i))| ≤ R :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hy : |max (-R) (min R (y i))| ≤ R :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    linarith [abs_sub (max (-R) (min R (x i))) (max (-R) (min R (y i)))]⟩

private lemma clampCoord_apply_of_norm_le {d : ℕ} (i : Fin d) {R : ℝ} (hR : 0 ≤ R)
    {z : Euc d} (hz : ‖z‖ ≤ R) : clampCoord d i R hR z = z i := by
  have hzi : |z i| ≤ R := (abs_apply_le_norm z i).trans hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hzi
  change max (-R) (min R (z i)) = z i
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma abs_clampCoord_le {d : ℕ} (i : Fin d) {R : ℝ} (hR : 0 ≤ R) (z : Euc d) :
    |clampCoord d i R hR z| ≤ R := by
  change |max (-R) (min R (z i))| ≤ R
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Convergence of the shifted truncated covariance matrices for centered rescaled laws
`(μ_n).map (· - b n)` under `HasMultivariateStableTail μ α Γ`, `b n → 0`, and
`n * ‖b n‖^2 → 0`. -/
theorem tendsto_truncatedCov_shifted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (htail : HasMultivariateStableTail μ α Γ)
    {b : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hb0 : Tendsto b atTop (𝓝 0))
    (hb2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖b n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) • Matrix.of fun i j ↦
        ∫ x in {x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖x‖ < 1}, x i * x j
          ∂((μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))).map
            (· - b n)))
      atTop (𝓝 (modifiedCov (stableInfDivChar α Γ hΓ) 1)) := by
  let d := Module.finrank ℝ E
  let μs := scaledIsoMeasure μ α
  let νs : ℕ → Measure (Euc d) := fun n ↦ (μs n).map (· - b n)
  let c := stableInfDivChar α Γ hΓ
  let ν := radialLevyMeasure α Γ
  have hν_levy : IsLevyMeasure ν := radialLevyMeasure_isLevyMeasure hΓ
  have _ : ∀ n : ℕ, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsProbabilityMeasure (νs n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • νs n) := fun n ↦ ⟨by simp⟩
  have hvague_μ : TendstoVagueAwayFromZero (fun n ↦ (n : ℝ≥0∞) • μs n) ν :=
    tendstoVagueAwayFromZero_of_hasMultivariateStableTail hα hΓ htail
  have hvague_ν : TendstoVagueAwayFromZero (fun n ↦ (n : ℝ≥0∞) • νs n) ν := by
    have hmap : (fun n : ℕ ↦ ((n : ℝ≥0∞) • μs n).map (· + -b n)) =
        fun n : ℕ ↦ (n : ℝ≥0∞) • νs n := by
      funext n
      rw [Measure.map_smul]
      · rfl
      · exact (continuous_add_const (-b n)).aemeasurable
    rw [← hmap]
    exact hvague_μ.map_add hν_levy (by simpa using hb0.neg)
  obtain ⟨M, hM, hbd⟩ := tail_rpow_le_of_hasMultivariateStableTail hα.1 hΓ htail
  have hcov_eq : modifiedCov c 1 =
      Matrix.of fun i j ↦ ∫ x in {x : Euc d | ‖x‖ < 1}, x i * x j ∂ν := by
    rw [modifiedCov_def, stableInfDivChar_cov, stableInfDivChar_levyMeasure, zero_add]
  rw [hcov_eq]
  change Tendsto (fun n : ℕ ↦ fun i j ↦ (n : ℝ) *
      ∫ x in {x : Euc d | ‖x‖ < 1}, x i * x j ∂(νs n))
    atTop (𝓝 (fun i j ↦ ∫ x in {x : Euc d | ‖x‖ < 1}, x i * x j ∂ν))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hν_ball : Tendsto (fun k : ℕ ↦
      ∫ z in {z : Euc d | ‖z‖ < (1 / (k + 3 : ℝ))}, ‖z‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    let g : ℕ → Euc d → ℝ := fun k z ↦ if ‖z‖ < (1 / (k + 3 : ℝ)) then ‖z‖ ^ 2 else 0
    have hdom_int : Integrable (fun z : Euc d ↦ if ‖z‖ < 1 then ‖z‖ ^ 2 else 0) ν := by
      refine hν_levy.integrable_min_one_norm_sq.mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · exact (Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
          (continuous_norm.pow 2).measurable measurable_const).aestronglyMeasurable
      · by_cases hz : ‖z‖ < 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim), Real.norm_of_nonneg (sq_nonneg _),
            min_eq_right (pow_le_one₀ (norm_nonneg z) hz.le)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), norm_zero]
          exact le_min zero_le_one (sq_nonneg _)
    have hg_meas : ∀ k, AEStronglyMeasurable (g k) ν := fun k ↦
      (Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
        (continuous_norm.pow 2).measurable measurable_const).aestronglyMeasurable
    have hg_bd : ∀ k, ∀ᵐ z ∂ν, ‖g k z‖ ≤ (if ‖z‖ < 1 then ‖z‖ ^ 2 else 0) :=
      fun k ↦ ae_of_all _ fun z ↦ by
        dsimp only [g]
        have hk1 : (1 / (k + 3 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        split_ifs with h1 h2
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
        · exact absurd (h1.trans hk1) h2
        · rw [norm_zero]; positivity
        · rw [norm_zero]
    have hg_lim : ∀ᵐ z ∂ν, Tendsto (fun k ↦ g k z) atTop (𝓝 0) := by
      filter_upwards [(by rw [ae_iff]; simpa using hν_levy.1 : ∀ᵐ z ∂ν, z ≠ 0)] with z hz0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hinv : Tendsto (fun k : ℕ ↦ (1 / (k + 3 : ℝ))) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hinv.eventually (gt_mem_nhds hzn)] with k hk
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ (h.not_ge hk.le).elim)]
    have hlim : Tendsto (fun k : ℕ ↦ ∫ z : Euc d, g k z ∂ν) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence _ hg_meas hdom_int hg_bd hg_lim
    refine hlim.congr fun k ↦ ?_
    rw [← integral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]
    rfl
  have h2α : 0 < 2 - α := sub_pos.mpr hα.2
  have hmom_lim : Tendsto (fun k : ℕ ↦
      2 * (M / (1 - α / 2)) * (3 * (1 / (k + 3 : ℝ)) / 2) ^ (2 - α)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (3 * (1 / (k + 3 : ℝ)) / 2) ^ (2 - α)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun k : ℕ ↦ 3 * (1 / (k + 3 : ℝ)) / 2) atTop (𝓝 0) := by
        have ht : Tendsto (fun k : ℕ ↦ (1 / (k + 3 : ℝ))) atTop (𝓝 0) := by
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
        simpa using (ht.const_mul 3).div_const 2
      have hpow := (Real.continuous_rpow_const h2α.le).tendsto 0 |>.comp hbase
      simpa [Real.zero_rpow h2α.ne', Function.comp_def] using hpow
    simpa using hinv.const_mul (2 * (M / (1 - α / 2)))
  obtain ⟨K, hK1, hK2⟩ :=
    ((hν_ball.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).and
      (hmom_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)))).exists
  let r₀ : ℝ := 1 / (K + 3 : ℝ)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_half : r₀ ≤ 1 / 2 := by
    dsimp only [r₀]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hr₀_lt : r₀ < 1 := by linarith
  let A : Set (Euc d) := {z | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1}
  let B₀ : Set (Euc d) := {z | ‖z‖ < r₀}
  let B₁ : Set (Euc d) := {z | ‖z‖ < 1}
  have hmA : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmB₀ : MeasurableSet B₀ := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmB₁ : MeasurableSet B₁ := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hsplit_set : B₁ = B₀ ∪ A := by
    ext z; simp only [B₁, B₀, A, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h1 ↦ (lt_or_ge ‖z‖ r₀).imp id (fun h ↦ ⟨h, h1⟩),
      fun h ↦ h.elim (fun h ↦ h.trans hr₀_lt) And.right⟩
  have hdisj_set : Disjoint B₀ A := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge h2.1
  let f : BoundedContinuousFunction (Euc d) ℂ :=
    { toFun := fun z ↦
        ((clampCoord d i 1 zero_le_one z * clampCoord d j 1 zero_le_one z : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        ((clampCoord d i 1 zero_le_one).continuous.mul (clampCoord d j 1 zero_le_one).continuous)
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
        have hx : |clampCoord d i 1 zero_le_one x * clampCoord d j 1 zero_le_one x| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (abs_clampCoord_le i zero_le_one x)
            (abs_clampCoord_le j zero_le_one x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hy : |clampCoord d i 1 zero_le_one y * clampCoord d j 1 zero_le_one y| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (abs_clampCoord_le i zero_le_one y)
            (abs_clampCoord_le j zero_le_one y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc |_ - _| ≤ |_| + |_| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add hx hy
          _ = 2 := by norm_num⟩ }
  have hA_front : ν (frontier A) = 0 :=
    measure_mono_null (frontier_norm_annulus_subset r₀ 1)
      (measure_union_null (radialLevyMeasure_sphere_eq_zero hΓ r₀)
        (radialLevyMeasure_sphere_eq_zero hΓ 1))
  have hann_c : Tendsto (fun n : ℕ ↦ ∫ x in A, f x ∂((n : ℝ≥0∞) • νs n)) atTop
      (𝓝 (∫ x in A, f x ∂ν)) :=
    hvague_ν.tendsto_setIntegral_complex hν_levy hr₀_pos hmA (fun _ hz ↦ hz.1) hA_front f
  have hann_r : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ x in A, x i * x j ∂(νs n)) atTop
      (𝓝 (∫ x in A, x i * x j ∂ν)) := by
    have hre := (Complex.continuous_re.tendsto _).comp hann_c
    have h_lhs : ∀ n : ℕ, (∫ x in A, f x ∂((n : ℝ≥0∞) • νs n)).re =
        (n : ℝ) * ∫ x in A, x i * x j ∂(νs n) := fun n ↦ by
      have hf_eq : Set.EqOn (fun x : Euc d ↦ (f x).re) (fun x : Euc d ↦ x i * x j) A :=
        fun x hx ↦ by
          change ((clampCoord d i 1 zero_le_one x * clampCoord d j 1 zero_le_one x : ℝ) : ℂ).re = _
          rw [Complex.ofReal_re, clampCoord_apply_of_norm_le i zero_le_one hx.2.le,
            clampCoord_apply_of_norm_le j zero_le_one hx.2.le]
      have hre_int : (∫ x in A, f x ∂((n : ℝ≥0∞) • νs n)).re =
          ∫ x in A, (f x).re ∂((n : ℝ≥0∞) • νs n) := by
        simpa using (Complex.reCLM.integral_comp_comm
          (f.integrable (((n : ℝ≥0∞) • νs n).restrict A))).symm
      rw [hre_int, setIntegral_congr_fun hmA hf_eq, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_natCast, smul_eq_mul]
    have h_rhs : (∫ x in A, f x ∂ν).re = ∫ x in A, x i * x j ∂ν := by
      have hν_fin : IsFiniteMeasure (ν.restrict A) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (fun (z : Euc d) (hz : z ∈ A) ↦ hz.1)).trans_lt
          (hν_levy.measure_norm_ge_lt_top hr₀_pos)⟩
      have hf_eq : Set.EqOn (fun x : Euc d ↦ (f x).re) (fun x : Euc d ↦ x i * x j) A :=
        fun x hx ↦ by
          change ((clampCoord d i 1 zero_le_one x * clampCoord d j 1 zero_le_one x : ℝ) : ℂ).re = _
          rw [Complex.ofReal_re, clampCoord_apply_of_norm_le i zero_le_one hx.2.le,
            clampCoord_apply_of_norm_le j zero_le_one hx.2.le]
      have hre_int : (∫ x in A, f x ∂ν).re = ∫ x in A, (f x).re ∂ν := by
        simpa using (Complex.reCLM.integral_comp_comm (f.integrable (ν.restrict A))).symm
      rw [hre_int, setIntegral_congr_fun hmA hf_eq]
    rw [h_rhs] at hre
    exact hre.congr (fun n ↦ h_lhs n)
  have hb0_norm : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hb0
  have hprod_meas : AEStronglyMeasurable (fun z : Euc d ↦ z i * z j) ν :=
    ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.mul
      (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous).aestronglyMeasurable
  have hprod_meas_n : ∀ n : ℕ, AEStronglyMeasurable (fun z : Euc d ↦ z i * z j) (νs n) := fun n ↦
    ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.mul
      (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous).aestronglyMeasurable
  filter_upwards
    [hb0_norm.eventually (gt_mem_nhds (by positivity : 0 < r₀ / 2)),
     hb2.eventually (gt_mem_nhds (by positivity : 0 < ε / 12)),
     hann_r.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))] with
    n hbn hbn2 hann_n
  have hν_intSqB₁ : IntegrableOn (fun z : Euc d ↦ ‖z‖ ^ 2) B₁ ν :=
    hν_levy.integrable_min_one_norm_sq.integrableOn.mono'
      (continuous_norm.pow 2).aestronglyMeasurable
      ((ae_restrict_mem hmB₁).mono fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := hz
        rw [Real.norm_of_nonneg (sq_nonneg _), min_eq_right (pow_le_one₀ (norm_nonneg z) hz1.le)])
  have hν_intB₁ : IntegrableOn (fun z : Euc d ↦ z i * z j) B₁ ν :=
    hν_intSqB₁.mono' hprod_meas.restrict
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (abs_apply_le_norm z i) (abs_apply_le_norm z j)
          (abs_nonneg _) (norm_nonneg _))
  have hν_intB₀ : IntegrableOn (fun z : Euc d ↦ z i * z j) B₀ ν :=
    hν_intB₁.mono_set (fun z (hz : ‖z‖ < r₀) ↦ hz.trans hr₀_lt)
  have hν_intA : IntegrableOn (fun z : Euc d ↦ z i * z j) A ν :=
    hν_intB₁.mono_set (fun z hz ↦ hz.2)
  have hν_B₀_bd : |∫ z in B₀, z i * z j ∂ν| < ε / 6 := by
    have h1 : |∫ z in B₀, z i * z j ∂ν| ≤ ∫ z in B₀, ‖z‖ ^ 2 ∂ν := by
      calc |∫ z in B₀, z i * z j ∂ν|
            = ‖∫ z in B₀, z i * z j ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in B₀, ‖z i * z j‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ z in B₀, ‖z‖ ^ 2 ∂ν :=
            setIntegral_mono_on hν_intB₀.norm (hν_intSqB₁.mono_set
              (fun z (hz : ‖z‖ < r₀) ↦ hz.trans hr₀_lt)) hmB₀ fun z _ ↦ by
                rw [Real.norm_eq_abs, abs_mul, sq]
                exact mul_le_mul (abs_apply_le_norm z i) (abs_apply_le_norm z j)
                  (abs_nonneg _) (norm_nonneg _)
    exact h1.trans_lt hK1
  have hνs_intB₁ : IntegrableOn (fun z : Euc d ↦ z i * z j) B₁ (νs n) :=
    (integrableOn_const (C := (1 : ℝ))).mono' (hprod_meas_n n).restrict
      ((ae_restrict_mem hmB₁).mono fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := hz
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |z i| ≤ 1 := (abs_apply_le_norm z i).trans hz1.le
        have h2 : |z j| ≤ 1 := (abs_apply_le_norm z j).trans hz1.le
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hνs_intB₀ : IntegrableOn (fun z : Euc d ↦ z i * z j) B₀ (νs n) :=
    hνs_intB₁.mono_set (fun z (hz : ‖z‖ < r₀) ↦ hz.trans hr₀_lt)
  have hνs_intA : IntegrableOn (fun z : Euc d ↦ z i * z j) A (νs n) :=
    hνs_intB₁.mono_set (fun z hz ↦ hz.2)
  have hνs_B₀_bd : |(n : ℝ) * ∫ w in B₀, w i * w j ∂(νs n)| < ε / 3 := by
    have hsq_ball : IntegrableOn (fun w : Euc d ↦ ‖w‖ ^ 2) B₀ (νs n) :=
      (integrableOn_const (C := r₀ ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
        ((ae_restrict_mem hmB₀).mono fun w hw ↦ by
          have hw' : ‖w‖ < r₀ := hw
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [norm_nonneg w]) hw'.le)
    have h1 : |∫ w in B₀, w i * w j ∂(νs n)| ≤ ∫ w in B₀, ‖w‖ ^ 2 ∂(νs n) := by
      calc |∫ w in B₀, w i * w j ∂(νs n)|
            = ‖∫ w in B₀, w i * w j ∂(νs n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ w in B₀, ‖w i * w j‖ ∂(νs n) := norm_integral_le_integral_norm _
        _ ≤ ∫ w in B₀, ‖w‖ ^ 2 ∂(νs n) :=
            setIntegral_mono_on hνs_intB₀.norm hsq_ball hmB₀ fun w _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, sq]
              exact mul_le_mul (abs_apply_le_norm w i) (abs_apply_le_norm w j)
                (abs_nonneg _) (norm_nonneg _)
    let B3 : Set (Euc d) := {z | ‖z‖ < 3 * r₀ / 2}
    have hmB3 : MeasurableSet B3 := (isOpen_lt continuous_norm continuous_const).measurableSet
    have hB3_int : IntegrableOn (fun z : Euc d ↦ ‖z‖ ^ 2) B3 (μs n) :=
      (integrableOn_const (C := (3 * r₀ / 2) ^ 2)).mono'
        (continuous_norm.pow 2).aestronglyMeasurable
        ((ae_restrict_mem hmB3).mono fun z hz ↦ by
          have hz' : ‖z‖ < 3 * r₀ / 2 := hz
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [norm_nonneg z]) hz'.le)
    have hshift_le : ∫ w in B₀, ‖w‖ ^ 2 ∂(νs n) ≤
        2 * (∫ z in B3, ‖z‖ ^ 2 ∂(μs n)) + 2 * ‖b n‖ ^ 2 := by
      have hmap : ∫ w in B₀, ‖w‖ ^ 2 ∂(νs n) =
          ∫ z, B₀.indicator (fun w : Euc d ↦ ‖w‖ ^ 2) (z - b n) ∂(μs n) := by
        rw [← integral_indicator hmB₀]
        exact integral_map (continuous_sub_right (b n)).aemeasurable
          ((continuous_norm.pow 2).measurable.indicator hmB₀).aestronglyMeasurable
      have hpt : ∀ z : Euc d, B₀.indicator (fun w : Euc d ↦ ‖w‖ ^ 2) (z - b n) ≤
          B3.indicator (fun z : Euc d ↦ 2 * ‖z‖ ^ 2) z + 2 * ‖b n‖ ^ 2 := by
        intro z
        by_cases hzb : ‖z - b n‖ < r₀
        · have hz3 : ‖z‖ < 3 * r₀ / 2 := by
            have := norm_add_le (z - b n) (b n)
            rw [sub_add_cancel] at this
            linarith [this, hbn]
          rw [Set.indicator_of_mem (show z - b n ∈ B₀ from hzb), Set.indicator_of_mem hz3]
          have htri : ‖z - b n‖ ≤ ‖z‖ + ‖b n‖ := norm_sub_le z (b n)
          nlinarith [sq_nonneg (‖z‖ - ‖b n‖), norm_nonneg (z - b n)]
        · rw [Set.indicator_of_notMem (show z - b n ∉ B₀ from hzb)]
          have hnn : 0 ≤ B3.indicator (fun z : Euc d ↦ 2 * ‖z‖ ^ 2) z :=
            Set.indicator_nonneg (fun _ _ ↦ by positivity) z
          linarith [sq_nonneg ‖b n‖]
      have hint1 : Integrable (fun z : Euc d ↦ B₀.indicator (fun w : Euc d ↦ ‖w‖ ^ 2) (z - b n))
          (μs n) :=
        (integrable_const (r₀ ^ 2)).mono'
          (((continuous_norm.pow 2).measurable.indicator hmB₀).comp
            (continuous_sub_right (b n)).measurable).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            by_cases hzb : z - b n ∈ B₀
            · have hzb' : ‖z - b n‖ < r₀ := hzb
              rw [Set.indicator_of_mem hzb, Real.norm_of_nonneg (sq_nonneg _)]
              exact sq_le_sq' (by linarith [norm_nonneg (z - b n)]) hzb'.le
            · rw [Set.indicator_of_notMem hzb, norm_zero]; positivity)
      have hint_b3 : Integrable (B3.indicator fun z : Euc d ↦ 2 * ‖z‖ ^ 2) (μs n) :=
        (integrable_indicator_iff hmB3).mpr (hB3_int.const_mul 2)
      have hint2 : Integrable (fun z : Euc d ↦ B3.indicator (fun z : Euc d ↦ 2 * ‖z‖ ^ 2) z +
          2 * ‖b n‖ ^ 2) (μs n) := hint_b3.add (integrable_const _)
      have hm_le := integral_mono hint1 hint2 hpt
      have := isProbabilityMeasure_scaledIsoMeasure μ α n
      rw [integral_add hint_b3 (integrable_const _),
        integral_indicator hmB3, integral_const_mul, integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hm_le
      exact hmap.le.trans hm_le
    have hmom := nat_mul_setIntegral_norm_sq_ball_le hα hM hbd n (by positivity : 0 < 3 * r₀ / 2)
    change (n : ℝ) * ∫ z in B3, ‖z‖ ^ 2 ∂(μs n) ≤
      (M / (1 - α / 2)) * (3 * r₀ / 2) ^ (2 - α) at hmom
    calc |(n : ℝ) * ∫ w in B₀, w i * w j ∂(νs n)|
          = (n : ℝ) * |∫ w in B₀, w i * w j ∂(νs n)| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * ∫ w in B₀, ‖w‖ ^ 2 ∂(νs n) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (2 * (∫ z in B3, ‖z‖ ^ 2 ∂(μs n)) + 2 * ‖b n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hshift_le (Nat.cast_nonneg n)
      _ = 2 * ((n : ℝ) * ∫ z in B3, ‖z‖ ^ 2 ∂(μs n)) + 2 * ((n : ℝ) * ‖b n‖ ^ 2) := by ring
      _ ≤ 2 * ((M / (1 - α / 2)) * (3 * r₀ / 2) ^ (2 - α)) + 2 * ((n : ℝ) * ‖b n‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hmom zero_le_two) le_rfl
      _ < ε / 6 + 2 * (ε / 12) := add_lt_add (by linarith) (by linarith)
      _ = ε / 3 := by ring
  have hsplit_νs : ∫ w in B₁, w i * w j ∂(νs n) =
      ∫ w in B₀, w i * w j ∂(νs n) + ∫ w in A, w i * w j ∂(νs n) := by
    rw [hsplit_set, setIntegral_union hdisj_set hmA hνs_intB₀ hνs_intA]
  have hsplit_ν : ∫ z in B₁, z i * z j ∂ν =
      ∫ z in B₀, z i * z j ∂ν + ∫ z in A, z i * z j ∂ν := by
    rw [hsplit_set, setIntegral_union hdisj_set hmA hν_intB₀ hν_intA]
  change dist ((n : ℝ) * ∫ w in B₁, w i * w j ∂(νs n)) (∫ z in B₁, z i * z j ∂ν) < ε
  rw [Real.dist_eq, hsplit_νs, hsplit_ν, mul_add]
  have hann_dist : |(n : ℝ) * ∫ w in A, w i * w j ∂(νs n) - ∫ z in A, z i * z j ∂ν| < ε / 3 :=
    by simpa [Real.dist_eq] using hann_n
  calc |((n : ℝ) * ∫ w in B₀, w i * w j ∂(νs n) + (n : ℝ) * ∫ w in A, w i * w j ∂(νs n)) -
          (∫ z in B₀, z i * z j ∂ν + ∫ z in A, z i * z j ∂ν)|
        = |((n : ℝ) * ∫ w in B₀, w i * w j ∂(νs n)) - (∫ z in B₀, z i * z j ∂ν) +
            ((n : ℝ) * ∫ w in A, w i * w j ∂(νs n) - ∫ z in A, z i * z j ∂ν)| := by
              congr 1; ring
    _ ≤ |(n : ℝ) * ∫ w in B₀, w i * w j ∂(νs n) - ∫ z in B₀, z i * z j ∂ν| +
          |(n : ℝ) * ∫ w in A, w i * w j ∂(νs n) - ∫ z in A, z i * z j ∂ν| := abs_add_le _ _
    _ ≤ (|(n : ℝ) * ∫ w in B₀, w i * w j ∂(νs n)| + |∫ z in B₀, z i * z j ∂ν|) +
          |(n : ℝ) * ∫ w in A, w i * w j ∂(νs n) - ∫ z in A, z i * z j ∂ν| :=
          add_le_add (abs_sub _ _) le_rfl
    _ < (ε / 3 + ε / 6) + ε / 3 := add_lt_add (add_lt_add hνs_B₀_bd hν_B₀_bd) hann_dist
    _ < ε := by linarith

/-- Convergence of the shifted truncated drift vectors centered by `stableAttractionCentering`
under `HasMultivariateStableTail μ α Γ`. -/
theorem tendsto_truncatedDrift_shifted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (htail : HasMultivariateStableTail μ α Γ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) • ∫ w in {w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖w‖ < 1},
        w ∂((μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))).map
          (· - (n : ℝ)⁻¹ • (stdOrthonormalBasis ℝ E).repr
            (stableAttractionCentering μ α Γ n))))
      atTop (𝓝 (modifiedDrift (stableInfDivChar α Γ hΓ) 1)) := by
  let d := Module.finrank ℝ E
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  let b : ℕ → Euc d := fun n ↦ (n : ℝ)⁻¹ • iso (stableAttractionCentering μ α Γ n)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h0 := (iso.continuous.tendsto 0).comp
      (tendsto_inv_smul_stableAttractionCentering μ hα.1 Γ)
    simpa [b, Function.comp_def, map_smul, map_zero] using h0
  let νs : ℕ → Measure (Euc d) := fun n ↦ (μs n).map (· - b n)
  let c := stableInfDivChar α Γ hΓ
  let ν := radialLevyMeasure α Γ
  have hν_levy : IsLevyMeasure ν := radialLevyMeasure_isLevyMeasure hΓ
  have _ : ∀ n : ℕ, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsProbabilityMeasure (νs n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hvague_μ : TendstoVagueAwayFromZero (fun n ↦ (n : ℝ≥0∞) • μs n) ν :=
    tendstoVagueAwayFromZero_of_hasMultivariateStableTail hα hΓ htail
  obtain ⟨M, hM, hbd⟩ := tail_rpow_le_of_hasMultivariateStableTail hα.1 hΓ htail
  rw [modifiedDrift_eq_self_of_one c
      (by rw [stableInfDivChar_levyMeasure]; exact radialLevyMeasure_sphere_eq_zero hΓ 1),
    ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hr_ev : ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      2 * ν.real {z : Euc d | 1 - r < ‖z‖ ∧ ‖z‖ < 1 + r} < ε / 2 := by
    let S : ℕ → Set (Euc d) := fun k ↦
      {z | 1 - 1 / (k + 3 : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + 1 / (k + 3 : ℝ)}
    have hS0 : ν (S 0) ≠ ⊤ := by
      have hsub : S 0 ⊆ {z : Euc d | (1 / 2 : ℝ) ≤ ‖z‖} := fun z hz ↦ by
        have h1 : 1 - 1 / ((0 : ℕ) + 3 : ℝ) < ‖z‖ := hz.1
        norm_num at h1
        change (1 / 2 : ℝ) ≤ ‖z‖
        linarith
      exact ((measure_mono hsub).trans_lt (hν_levy.measure_norm_ge_lt_top (by norm_num))).ne
    have hinter : ⋂ k : ℕ, S k = {z : Euc d | ‖z‖ = 1} := by
      ext z
      simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hz ↦ le_antisymm ?_ ?_, fun hz k ↦ ?_⟩
      · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        have hkz := (hz k).2
        have hle : (1 : ℝ) / (k + 3 : ℝ) ≤ 1 / (k + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        have hkz := (hz k).1
        have hle : (1 : ℝ) / (k + 3 : ℝ) ≤ 1 / (k + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · rw [hz]; constructor <;> linarith [show (0 : ℝ) < 1 / (k + 3 : ℝ) by positivity]
    have hSm : ∀ k : ℕ, NullMeasurableSet (S k) ν := fun k ↦
      ((isOpen_lt (continuous_const (y := 1 - 1 / (k + 3 : ℝ))) continuous_norm).inter
        (isOpen_lt continuous_norm
          (continuous_const (y := 1 + 1 / (k + 3 : ℝ))))).measurableSet.nullMeasurableSet
    have hSanti : Antitone S := fun k l hkl z hz ↦ by
      have hle : (1 : ℝ) / (l + 3 : ℝ) ≤ 1 / (k + 3 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 3)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hlim_e : Tendsto (fun k : ℕ ↦ ν (S k)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (μ := ν) (s := S) hSm hSanti ⟨0, hS0⟩
      rw [hinter, radialLevyMeasure_sphere_eq_zero hΓ 1] at ht
      exact ht
    have hlim_r : Tendsto (fun k : ℕ ↦ 2 * ν.real (S k)) atTop (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_e).const_mul 2
    obtain ⟨K, hK⟩ := (hlim_r.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨1 / (K + 3 : ℝ), ⟨by positivity, ?_⟩, hK⟩
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  obtain ⟨r, hr, hr_bd⟩ := hr_ev
  let Ann : Set (Euc d) := {z | 1 - r < ‖z‖ ∧ ‖z‖ < 1 + r}
  have hmAnn : MeasurableSet Ann :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hAnn_front : ν (frontier Ann) = 0 :=
    measure_mono_null (frontier_norm_open_annulus_subset (1 - r) (1 + r))
      (measure_union_null (radialLevyMeasure_sphere_eq_zero hΓ (1 - r))
        (radialLevyMeasure_sphere_eq_zero hΓ (1 + r)))
  have hAnn_lim : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * (μs n).real Ann)) atTop
      (𝓝 (2 * ν.real Ann)) := by
    have ht := hvague_μ.tendsto_measureReal hν_levy (by linarith [hr.2] : 0 < 1 - r) hmAnn
      (fun _ hz ↦ hz.1.le) hAnn_front
    refine (ht.const_mul 2).congr fun n ↦ ?_
    change 2 * ((n : ℝ≥0∞) • μs n).real Ann = _
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← measureReal_def]
  let C_tail : ℝ := M * (1 / 4 : ℝ) ^ (-α)
  have hb0_norm : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hb0
  have hC_pos : 0 < C_tail + 1 := by positivity
  filter_upwards
    [eventually_ge_atTop 1,
     hb0_norm.eventually (gt_mem_nhds hr.1),
     hb0_norm.eventually (gt_mem_nhds (by positivity : 0 < (ε / 2) / (C_tail + 1))),
     hAnn_lim.eventually (gt_mem_nhds hr_bd)] with
    n hn hbn_r hbn_eps hAnn_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbn_half : ‖b n‖ ≤ 1 / 2 := hbn_r.le.trans hr.2.le
  let B₁ : Set (Euc d) := {w | ‖w‖ < 1}
  let Bs : Set (Euc d) := {z | ‖z - b n‖ < 1}
  have hmB₁ : MeasurableSet B₁ := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmBs : MeasurableSet Bs :=
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hint_Bs : IntegrableOn (fun z : Euc d ↦ z) Bs (μs n) :=
    (integrableOn_const (C := 1 + ‖b n‖)).mono' aestronglyMeasurable_id
      ((ae_restrict_mem hmBs).mono fun z hz ↦ by
        have h1 : ‖z - b n‖ < 1 := hz
        have htri := norm_add_le (z - b n) (b n)
        rw [sub_add_cancel] at htri
        linarith)
  have hint_B₁ : IntegrableOn (fun z : Euc d ↦ z) B₁ (μs n) :=
    (integrableOn_const (C := (1 : ℝ))).mono' aestronglyMeasurable_id
      ((ae_restrict_mem hmB₁).mono fun z hz ↦ (show ‖z‖ < 1 from hz).le)
  have hshift_int : ∫ w in B₁, w ∂(νs n) =
      (∫ z in Bs, z ∂(μs n)) - (μs n).real Bs • b n := by
    have hmap : ∫ w in B₁, w ∂(νs n) =
        ∫ z, Bs.indicator (fun z : Euc d ↦ z - b n) z ∂(μs n) := by
      have hm := integral_map (continuous_sub_right (b n)).aemeasurable
        (measurable_id.indicator hmB₁).aestronglyMeasurable (μ := μs n)
      rw [← integral_indicator hmB₁]
      change ∫ w, B₁.indicator id w ∂((μs n).map (· - b n)) = _
      rw [hm]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ Bs
      · have hz' : z - b n ∈ B₁ := hz
        rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]; rfl
      · have hz' : z - b n ∉ B₁ := hz
        rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
    rw [hmap, show (fun z : Euc d ↦ Bs.indicator (fun w ↦ w - b n) z) =
        fun z ↦ Bs.indicator (fun w ↦ w) z - Bs.indicator (fun _ ↦ b n) z from by
      ext z; by_cases hz : z ∈ Bs <;> simp [hz],
      integral_sub (hint_Bs.integrable_indicator hmBs)
        ((integrableOn_const (C := b n) (hs := measure_ne_top _ _)).integrable_indicator hmBs),
      integral_indicator hmBs, integral_indicator hmBs, setIntegral_const]
  have h_nb : (n : ℝ) • b n = (n : ℝ) • ∫ z in B₁, z ∂(μs n) - c.drift := by
    dsimp only [b]
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    exact iso_centering_eq μ hΓ hn
  have hdecomp : (n : ℝ) • ∫ w in B₁, w ∂(νs n) - c.drift =
      (n : ℝ) • ((∫ z in Bs, z ∂(μs n)) - ∫ z in B₁, z ∂(μs n)) +
        ((n : ℝ) * (μs n).real Bsᶜ) • b n := by
    have hcompl : 1 - (μs n).real Bs = (μs n).real Bsᶜ := by
      have := isProbabilityMeasure_scaledIsoMeasure μ α n
      rw [measureReal_compl hmBs]; simp [measureReal_def]
    have hcd : c.drift = (n : ℝ) • ∫ z in B₁, z ∂(μs n) - (n : ℝ) • b n := by
      rw [h_nb]; abel
    rw [hshift_int, hcd, ← hcompl]
    module
  have hterm1 : ‖(n : ℝ) • ((∫ z in Bs, z ∂(μs n)) - ∫ z in B₁, z ∂(μs n))‖ < ε / 2 := by
    have hdiff_eq : (∫ z in Bs, z ∂(μs n)) - ∫ z in B₁, z ∂(μs n) =
        ∫ z, (Bs.indicator id z - B₁.indicator id z) ∂(μs n) := by
      rw [← integral_indicator hmBs, ← integral_indicator hmB₁,
        ← integral_sub (hint_Bs.integrable_indicator hmBs) (hint_B₁.integrable_indicator hmB₁)]
      rfl
    have hpt : ∀ z : Euc d, ‖Bs.indicator id z - B₁.indicator id z‖ ≤
        Ann.indicator (fun _ ↦ (2 : ℝ)) z := by
      intro z
      by_cases hzAnn : z ∈ Ann
      · rw [Set.indicator_of_mem hzAnn]
        have hz2 : ‖z‖ ≤ 2 := by linarith [hzAnn.2, hr.2]
        by_cases h1 : z ∈ Bs <;> by_cases h2 : z ∈ B₁
        · simp [h1, h2]
        · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, id_eq, sub_zero]
          exact hz2
        · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, id_eq, zero_sub,
            norm_neg]
          exact hz2
        · simp [h1, h2]
      · rw [Set.indicator_of_notMem hzAnn]
        have hnot : ¬ (1 - r < ‖z‖ ∧ ‖z‖ < 1 + r) := hzAnn
        rcases le_or_gt ‖z‖ (1 - r) with hlo | hhi
        · have h1 : z ∈ Bs := by
            change ‖z - b n‖ < 1
            exact (norm_sub_le z (b n)).trans_lt (by linarith)
          have h2 : z ∈ B₁ := by
            change ‖z‖ < 1; linarith [hr.1]
          simp [h1, h2]
        · have hge : 1 + r ≤ ‖z‖ := not_lt.mp fun hlt ↦ hnot ⟨hhi, hlt⟩
          have h1 : z ∉ Bs := fun (h : ‖z - b n‖ < 1) ↦ by
            have := norm_add_le (z - b n) (b n)
            rw [sub_add_cancel] at this
            linarith [this, hbn_r]
          have h2 : z ∉ B₁ := fun (h : ‖z‖ < 1) ↦ by linarith [hr.1]
          simp [h1, h2]
    have h1 : ‖∫ z, (Bs.indicator id z - B₁.indicator id z) ∂(μs n)‖ ≤
        2 * (μs n).real Ann := by
      have hm_le := (norm_integral_le_integral_norm _).trans
        (integral_mono
          ((hint_Bs.integrable_indicator hmBs).sub (hint_B₁.integrable_indicator hmB₁)).norm
          ((integrable_const (2 : ℝ)).indicator hmAnn) hpt)
      rw [integral_indicator hmAnn, setIntegral_const, smul_eq_mul] at hm_le
      exact hm_le.trans_eq (mul_comm _ _)
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hn_pos.le]
    calc (n : ℝ) * ‖∫ z, (Bs.indicator id z - B₁.indicator id z) ∂(μs n)‖
          ≤ (n : ℝ) * (2 * (μs n).real Ann) := mul_le_mul_of_nonneg_left h1 hn_pos.le
      _ = 2 * ((n : ℝ) * (μs n).real Ann) := by ring
      _ < ε / 2 := hAnn_n
  have hterm2 : ‖((n : ℝ) * (μs n).real Bsᶜ) • b n‖ < ε / 2 := by
    have hsub : Bsᶜ ⊆ {z : Euc d | 1 / 4 < ‖z‖} := fun z hz ↦ by
      have hge : 1 ≤ ‖z - b n‖ := not_lt.mp hz
      have htri : ‖z - b n‖ ≤ ‖z‖ + ‖b n‖ := norm_sub_le z (b n)
      change (1 / 4 : ℝ) < ‖z‖
      linarith
    have htail_bd : (n : ℝ) * (μs n).real Bsᶜ ≤ C_tail := by
      calc (n : ℝ) * (μs n).real Bsᶜ
            ≤ (n : ℝ) * (μs n).real {z | 1 / 4 < ‖z‖} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) hn_pos.le
        _ ≤ C_tail := nat_mul_norm_gt_le_of_tail hα.1 hM hbd n (by norm_num : (0 : ℝ) < 1 / 4)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hn_pos.le measureReal_nonneg)]
    calc (n : ℝ) * (μs n).real Bsᶜ * ‖b n‖
          ≤ C_tail * ‖b n‖ := mul_le_mul_of_nonneg_right htail_bd (norm_nonneg _)
      _ ≤ (C_tail + 1) * ‖b n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C_tail + 1) * ((ε / 2) / (C_tail + 1)) := mul_lt_mul_of_pos_left hbn_eps hC_pos
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hC_pos.ne'
  have hdist_lt : ‖(n : ℝ) • ∫ w in B₁, w ∂(νs n) - c.drift‖ < ε := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans_lt (add_lt_add hterm1 hterm2 |>.trans_eq (add_halves ε))
  dsimp only [νs, μs, B₁, scaledIsoMeasure, scaledIsoMap, b, iso] at hdist_lt
  simpa [one_div, Real.dist_eq, dist_eq_norm] using hdist_lt

end ShiftedTruncatedLimits

end ProbabilityTheory

end
