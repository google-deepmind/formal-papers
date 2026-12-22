module

public import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Total-Variation Functoriality, Density Formulas, and Coordinate-Retraction Dobrushin Uniqueness

Data-processing inequality and measurable-equivalence invariance for normalized total-variation
distance `probTvDist`, exact Radon–Nikodym density representations in both `ℝ≥0∞` and `ℝ`,
coordinate retractions `coordRetract` on arbitrary dependent product spaces
$\Omega = \prod_{k \in I} \Xi_k$, and Dobrushin's uniqueness theorem on measurable
coordinate-update closed subsets $A \subseteq \Omega$ **without** the kernel invariance hypothesis
`hA_inv`, together with the extended-real ($\mathbb{R}_{\ge 0}^\infty$) characterization of
`SatisfiesDobrushinOn`.

## Main declarations (`ProbabilityTheory.*`)

- `probTvDist_map_le`, `probTvDist_map_eq_of_measurableEquiv`: pushforward contraction and
  measurable-equivalence invariance for `probTvDist`.
- `probTvDist_withDensity_eq_lintegral_sub_of_eq`, `probTvDist_withDensity_eq_lintegral_sub`,
  `probTvDist_withDensity_eq_lintegral_sub_symm`, `probTvDist_withDensity_eq_one_sub_lintegral_min`,
  `probTvDist_withDensity_eq_integral_posPart`, `probTvDist_withDensity_eq_half_integral_abs_sub`,
  `probTvDist_withDensity_eq_one_sub_integral_min`: `ℝ≥0∞` and real-valued density identities.
- `updateCoord_mem_iff_of_isCoordUpdateClosed`, `coordRetract`, `coordRetract_def`,
  `coordRetract_eq_self`, `coordRetract_eq_base`, `coordRetract_base`, `coordRetract_idem`,
  `coordRetract_univ`, `coordRetract_empty`, `updateCoord_base_coordRetract_mem`,
  `updateCoord_coordRetract_mem`, `measurable_coordRetract`, `IsSiteDLRCompatible.map_coordRetract`,
  `IsSiteDLRCompatible.map_coordRetract_of_compl_eq_zero`: coordinate retraction and DLR invariance.
- `IsBoundaryOnlySiteKernel.map`, `dobrushinEntryOn_map_le`, `IsTVQuasilocalOn.map`,
  `SatisfiesDobrushinOn.map`, `eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet`,
  `eq_of_isVolDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet`,
  `eq_of_isSiteDLRCompatible_univ_pi_of_measurableSet`: pushforward stability and retraction
  Dobrushin uniqueness without `hA_inv`.
- `satisfiesDobrushinOn_iff_iSup_tsum_ofReal_lt_one`, `tsum_ofReal_dobrushinEntryOn_eq_tsum_ne`,
  `satisfiesDobrushinOn_iff_iSup_tsum_ne_ofReal_lt_one`,
  `satisfiesDobrushin_iff_iSup_tsum_ofReal_lt_one`,
  `satisfiesDobrushin_iff_iSup_tsum_ne_ofReal_lt_one`: `ℝ≥0∞` supremum-of-row-sums criteria.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Data-processing inequality and Radon–Nikodym density identities for `probTvDist` -/

section TVFunctorialityAndDensity
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- **Data-processing inequality** for normalized total-variation distance: pushing forward two
measures along a measurable map $f : E \to F$ does not increase `probTvDist`. -/
theorem probTvDist_map_le {f : E → F} (hf : Measurable f) (μ ν : Measure E) :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    have := Measure.isFiniteMeasure_map μ f; have := Measure.isFiniteMeasure_map ν f
    have hetv : etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
      rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
      refine add_le_add (iSup₂_le fun B hB ↦ ?_) (iSup₂_le fun B hB ↦ ?_)
      · rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
        exact le_iSup₂ (f := fun (A : Set E) (_ : MeasurableSet A) ↦ μ A - ν A) (f ⁻¹' B) (hf hB)
      · rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
        exact le_iSup₂ (f := fun (A : Set E) (_ : MeasurableSet A) ↦ ν A - μ A) (f ⁻¹' B) (hf hB)
    exact (ENNReal.ofReal_le_ofReal_iff tvDist_nonneg).mp (by rwa [ofReal_tvDist, ofReal_tvDist])
  · have hmap : ¬ (IsFiniteMeasure (μ.map f) ∧ IsFiniteMeasure (ν.map f)) := fun ⟨h1, h2⟩ ↦ hfin
      ⟨⟨by simpa [Measure.map_apply hf MeasurableSet.univ] using h1.measure_univ_lt_top⟩,
       ⟨by simpa [Measure.map_apply hf MeasurableSet.univ] using h2.measure_univ_lt_top⟩⟩
    rw [tvDist_of_not_isFiniteMeasure hmap, tvDist_of_not_isFiniteMeasure hfin]

/-- Exact invariance of normalized total-variation distance under a measurable equivalence
$e : E \simeq^m F$. -/
theorem probTvDist_map_eq_of_measurableEquiv (e : E ≃ᵐ F) (μ ν : Measure E) :
    probTvDist (μ.map e) (ν.map e) = probTvDist μ ν := by
  refine le_antisymm (probTvDist_map_le e.measurable μ ν) ?_
  calc probTvDist μ ν
    _ = probTvDist ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
          rw [Measure.map_map e.symm.measurable e.measurable,
            Measure.map_map e.symm.measurable e.measurable]; simp
    _ ≤ probTvDist (μ.map e) (ν.map e) := probTvDist_map_le e.symm.measurable (μ.map e) (ν.map e)

private lemma etvDist_withDensity_eq_two_mul_lintegral_sub (ρ : Measure E) {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∫⁻ x, f x ∂ρ = ∫⁻ x, g x ∂ρ)
    (hfin : ∫⁻ x, f x ∂ρ ≠ ∞) :
    etvDist (ρ.withDensity f) (ρ.withDensity g) = 2 * ∫⁻ x, (f x - g x) ∂ρ := by
  have hμ_univ : (ρ.withDensity f) univ = ∫⁻ x, f x ∂ρ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hν_univ : (ρ.withDensity g) univ = ∫⁻ x, g x ∂ρ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : IsFiniteMeasure (ρ.withDensity f) := isFiniteMeasure_withDensity hfin
  have : IsFiniteMeasure (ρ.withDensity g) := isFiniteMeasure_withDensity (hfg ▸ hfin)
  rw [etvDist_eq_two_mul_iSup_sub (by rw [hμ_univ, hν_univ, hfg])]; congr 1; apply le_antisymm
  · refine iSup₂_le fun B hB ↦ ?_
    rw [withDensity_apply _ hB, withDensity_apply _ hB, tsub_le_iff_left]
    calc ∫⁻ x in B, f x ∂ρ
      _ ≤ ∫⁻ x in B, (g x + (f x - g x)) ∂ρ := lintegral_mono fun x ↦ le_add_tsub
      _ = (∫⁻ x in B, g x ∂ρ) + ∫⁻ x in B, (f x - g x) ∂ρ := lintegral_add_left hg _
      _ ≤ (∫⁻ x in B, g x ∂ρ) + ∫⁻ x, (f x - g x) ∂ρ :=
          add_le_add le_rfl (setLIntegral_le_lintegral B _)
  · let S : Set E := {x : E | g x ≤ f x}; have hS : MeasurableSet S := measurableSet_le hg hf
    have hfinS : ∫⁻ x in S, g x ∂ρ ≠ ∞ :=
      ne_of_lt ((setLIntegral_le_lintegral S g).trans_lt (lt_top_iff_ne_top.mpr (hfg ▸ hfin)))
    have hsplit : ∫⁻ x in S, f x ∂ρ = (∫⁻ x in S, g x ∂ρ) + ∫⁻ x in S, (f x - g x) ∂ρ := by
      rw [← lintegral_add_left hg]
      exact setLIntegral_congr_fun hS fun _ hx ↦ (add_tsub_cancel_of_le hx).symm
    have hcompl : ∫⁻ x in Sᶜ, (f x - g x) ∂ρ = 0 := by
      rw [setLIntegral_congr_fun hS.compl fun _ hx ↦ tsub_eq_zero_of_le (not_le.mp hx).le]; simp
    have hfull : ∫⁻ x, (f x - g x) ∂ρ = ∫⁻ x in S, (f x - g x) ∂ρ := by
      rw [← lintegral_add_compl _ hS, hcompl, add_zero]
    have hval : (ρ.withDensity f) S - (ρ.withDensity g) S = ∫⁻ x, (f x - g x) ∂ρ := by
      rw [withDensity_apply _ hS, withDensity_apply _ hS, hsplit,
        ENNReal.add_sub_cancel_left hfinS, hfull]
    exact hval ▸ le_iSup₂ (f := fun (B : Set E) (_ : MeasurableSet B) ↦
      (ρ.withDensity f) B - (ρ.withDensity g) B) S hS

/-- Equal-finite-mass `ℝ≥0∞` density formula: if `∫⁻ x, f x ∂ρ = ∫⁻ x, g x ∂ρ < ∞`, then
`probTvDist (ρ.withDensity f) (ρ.withDensity g) = (∫⁻ x, (f x - g x) ∂ρ).toReal`. -/
theorem probTvDist_withDensity_eq_lintegral_sub_of_eq (ρ : Measure E) {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∫⁻ x, f x ∂ρ = ∫⁻ x, g x ∂ρ)
    (hfin : ∫⁻ x, f x ∂ρ ≠ ∞) :
    probTvDist (ρ.withDensity f) (ρ.withDensity g) = (∫⁻ x, (f x - g x) ∂ρ).toReal := by
  have : IsFiniteMeasure (ρ.withDensity f) := isFiniteMeasure_withDensity hfin
  have : IsFiniteMeasure (ρ.withDensity g) := isFiniteMeasure_withDensity (hfg ▸ hfin)
  have h := congrArg ENNReal.toReal (ofReal_tvDist (ρ.withDensity f) (ρ.withDensity g))
  rw [ENNReal.toReal_ofReal tvDist_nonneg,
    etvDist_withDensity_eq_two_mul_lintegral_sub ρ hf hg hfg hfin,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  rw [probTvDist_def, h]; ring

/-- For probability densities $f, g : E \to \mathbb{R}_{\ge 0}^\infty$ with respect to $\rho$,
$d_{\mathrm{TV}}(f\rho, g\rho) = (\int (f - g)_+ \, d\rho)_{\mathbb{R}}$. -/
theorem probTvDist_withDensity_eq_lintegral_sub (ρ : Measure E) {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ x, f x ∂ρ = 1) (hg1 : ∫⁻ x, g x ∂ρ = 1) :
    probTvDist (ρ.withDensity f) (ρ.withDensity g) = (∫⁻ x, (f x - g x) ∂ρ).toReal :=
  probTvDist_withDensity_eq_lintegral_sub_of_eq ρ hf hg (hf1.trans hg1.symm) (by simp [hf1])

/-- Symmetric form of `probTvDist_withDensity_eq_lintegral_sub`:
$d_{\mathrm{TV}}(f\rho, g\rho) = (\int (g - f)_+ \, d\rho)_{\mathbb{R}}$. -/
theorem probTvDist_withDensity_eq_lintegral_sub_symm (ρ : Measure E) {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ x, f x ∂ρ = 1) (hg1 : ∫⁻ x, g x ∂ρ = 1) :
    probTvDist (ρ.withDensity f) (ρ.withDensity g) = (∫⁻ x, (g x - f x) ∂ρ).toReal := by
  rw [probTvDist_comm]; exact probTvDist_withDensity_eq_lintegral_sub ρ hg hf hg1 hf1

/-- Overlap-complement identity for `ℝ≥0∞` probability densities:
$d_{\mathrm{TV}}(f\rho, g\rho) = 1 - (\int \min(f, g) \, d\rho)_{\mathbb{R}}$. -/
theorem probTvDist_withDensity_eq_one_sub_lintegral_min (ρ : Measure E) {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ x, f x ∂ρ = 1) (hg1 : ∫⁻ x, g x ∂ρ = 1) :
    probTvDist (ρ.withDensity f) (ρ.withDensity g) = 1 - (∫⁻ x, min (f x) (g x) ∂ρ).toReal := by
  have hpw : ∀ x, min (f x) (g x) + (f x - g x) = f x := fun x ↦ by
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have hsum : (∫⁻ x, min (f x) (g x) ∂ρ) + (∫⁻ x, (f x - g x) ∂ρ) = 1 := by
    rw [← lintegral_add_left (hf.min hg)]; simpa [hpw] using hf1
  have hmin_ne : (∫⁻ x, min (f x) (g x) ∂ρ) ≠ ∞ :=
    ne_of_lt ((lintegral_mono fun _ ↦ min_le_left _ _).trans_lt (hf1 ▸ ENNReal.one_lt_top))
  have hsub_ne : (∫⁻ x, (f x - g x) ∂ρ) ≠ ∞ :=
    ne_of_lt ((lintegral_mono fun _ ↦ tsub_le_self).trans_lt (hf1 ▸ ENNReal.one_lt_top))
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hmin_ne hsub_ne, ENNReal.toReal_one] at hr
  rw [probTvDist_withDensity_eq_lintegral_sub ρ hf hg hf1 hg1]; linarith

/-- Real-valued density formula for `probTvDist` in terms of the positive part $\max(f - g, 0)$:
$d_{\mathrm{TV}}(f\rho, g\rho) = \int \max(f(x) - g(x), 0)\, d\rho$. -/
theorem probTvDist_withDensity_eq_integral_posPart (ρ : Measure E) {f g : E → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ)
    (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) :
    probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, max (f x - g x) 0 ∂ρ := by
  have hf_l : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn), hf1,
      ENNReal.ofReal_one]
  have hg_l : ∫⁻ x, ENNReal.ofReal (g x) ∂ρ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn), hg1,
      ENNReal.ofReal_one]
  rw [probTvDist_withDensity_eq_lintegral_sub ρ hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal
    hf_l hg_l]
  have hpw : (fun x ↦ ENNReal.ofReal (f x) - ENNReal.ofReal (g x)) =
      fun x ↦ ENNReal.ofReal (max (f x - g x) 0) := by
    ext x; rw [← ENNReal.ofReal_sub _ (hg_nn x)]
    rcases le_total (f x - g x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have hpos_int : Integrable (fun x ↦ max (f x - g x) 0) ρ :=
    (hf_int.sub hg_int).sup (integrable_zero _ _ _)
  have hli : ∫⁻ x, ENNReal.ofReal (max (f x - g x) 0) ∂ρ =
      ENNReal.ofReal (∫ x, max (f x - g x) 0 ∂ρ) :=
    (ofReal_integral_eq_lintegral_ofReal hpos_int
      (Eventually.of_forall fun x ↦ le_max_right (f x - g x) (0 : ℝ))).symm
  rw [hpw, hli, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ le_max_right (f x - g x) (0 : ℝ))]

/-- Real-valued density formula for `probTvDist` as half the $L^1$ distance:
$d_{\mathrm{TV}}(f\rho, g\rho) = \frac{1}{2} \int |f(x) - g(x)|\, d\rho$. -/
theorem probTvDist_withDensity_eq_half_integral_abs_sub (ρ : Measure E) {f g : E → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ)
    (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) :
    probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ρ := by
  have h1 := probTvDist_withDensity_eq_integral_posPart ρ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1
  have h2 := probTvDist_withDensity_eq_integral_posPart ρ hg_meas hf_meas hg_nn hf_nn
    hg_int hf_int hg1 hf1
  rw [probTvDist_comm] at h2
  have hi1 : Integrable (fun x ↦ max (f x - g x) 0) ρ :=
    (hf_int.sub hg_int).sup (integrable_zero _ _ _)
  have hi2 : Integrable (fun x ↦ max (g x - f x) 0) ρ :=
    (hg_int.sub hf_int).sup (integrable_zero _ _ _)
  have hadd : ∫ x, max (f x - g x) 0 ∂ρ + ∫ x, max (g x - f x) 0 ∂ρ = ∫ x, |f x - g x| ∂ρ := by
    rw [← integral_add hi1 hi2]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
        abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

/-- Real-valued density formula for `probTvDist` via the overlap integral:
$d_{\mathrm{TV}}(f\rho, g\rho) = 1 - \int \min(f(x), g(x))\, d\rho$. -/
theorem probTvDist_withDensity_eq_one_sub_integral_min (ρ : Measure E) {f g : E → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ)
    (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) :
    probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = 1 - ∫ x, min (f x) (g x) ∂ρ := by
  rw [probTvDist_withDensity_eq_integral_posPart ρ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1]
  have hpw : (fun x ↦ max (f x - g x) 0) = fun x ↦ f x - min (f x) (g x) := by
    ext x; rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
  have hmin_int : Integrable (fun x ↦ min (f x) (g x)) ρ := hf_int.inf hg_int
  rw [hpw, integral_sub hf_int hmin_int, hf1]
end TVFunctorialityAndDensity

/-! ### Coordinate retraction on dependent products `∀ k : I, Ξ k` -/

section CoordRetract
variable {I : Type*} {Ξ : I → Type*}

/-- For a coordinate-update closed subset $A \subseteq \prod_k \Xi_k$ and any two points
$\zeta_0, \eta \in A$, admissibility of a single-site update at coordinate $i$ is independent of the
ambient configuration in $A$: $\eta^{i \leftarrow x} \in A \iff \zeta_0^{i \leftarrow x} \in A$. -/
theorem updateCoord_mem_iff_of_isCoordUpdateClosed {A : Set (∀ k, Ξ k)}
    (hA : IsCoordUpdateClosed A) {ζ₀ η : ∀ k, Ξ k} (hζ₀ : ζ₀ ∈ A) (hη : η ∈ A)
    (i : I) (x : Ξ i) : updateCoord η i x ∈ A ↔ updateCoord ζ₀ i x ∈ A :=
  ⟨fun h ↦ by simpa [updateCoord_same] using hA.updateCoord_mem hζ₀ h i,
   fun h ↦ by simpa [updateCoord_same] using hA.updateCoord_mem hη h i⟩

/-- Coordinatewise retraction of $\Xi_i$ onto the admissible slice
$\{x \in \Xi_i \mid \zeta_0^{i \leftarrow x} \in A\}$, sending outside values to $\zeta_0(i)$. -/
noncomputable def coordRetract (A : Set (∀ k, Ξ k)) (ζ₀ : ∀ k, Ξ k) (i : I) (x : Ξ i) : Ξ i :=
  @ite _ (updateCoord ζ₀ i x ∈ A) (Classical.propDecidable (updateCoord ζ₀ i x ∈ A)) x (ζ₀ i)

/-- Definitional unfolding of the coordinate retraction `coordRetract`. -/
theorem coordRetract_def (A : Set (∀ k, Ξ k)) (ζ₀ : ∀ k, Ξ k) (i : I) (x : Ξ i) :
    coordRetract A ζ₀ i x =
      @ite _ (updateCoord ζ₀ i x ∈ A) (Classical.propDecidable (updateCoord ζ₀ i x ∈ A))
        x (ζ₀ i) := rfl

/-- When $\zeta_0^{i \leftarrow x} \in A$, `coordRetract A ζ₀ i` fixes $x$. -/
@[simp, grind =] theorem coordRetract_eq_self {A : Set (∀ k, Ξ k)} {ζ₀ : ∀ k, Ξ k}
    {i : I} {x : Ξ i} (hx : updateCoord ζ₀ i x ∈ A) : coordRetract A ζ₀ i x = x := by
  simp [coordRetract_def, hx]

/-- When $\zeta_0^{i \leftarrow x} \notin A$, `coordRetract A ζ₀ i` maps $x$ to $\zeta_0(i)$. -/
@[simp, grind =] theorem coordRetract_eq_base {A : Set (∀ k, Ξ k)} {ζ₀ : ∀ k, Ξ k}
    {i : I} {x : Ξ i} (hx : updateCoord ζ₀ i x ∉ A) : coordRetract A ζ₀ i x = ζ₀ i := by
  simp [coordRetract_def, hx]

/-- `coordRetract A ζ₀ i` unconditionally fixes the base coordinate $\zeta_0(i)$. -/
@[simp, grind =] theorem coordRetract_base (A : Set (∀ k, Ξ k)) (ζ₀ : ∀ k, Ξ k) (i : I) :
    coordRetract A ζ₀ i (ζ₀ i) = ζ₀ i := by by_cases h : ζ₀ ∈ A <;> simp [h]

/-- `coordRetract A ζ₀ i` is idempotent. -/
@[simp, grind =] theorem coordRetract_idem (A : Set (∀ k, Ξ k)) (ζ₀ : ∀ k, Ξ k) (i : I)
    (x : Ξ i) : coordRetract A ζ₀ i (coordRetract A ζ₀ i x) = coordRetract A ζ₀ i x := by
  by_cases hx : updateCoord ζ₀ i x ∈ A <;> simp [hx]

/-- On `Set.univ`, `coordRetract` is the identity map. -/
@[grind =] theorem coordRetract_univ (ζ₀ : ∀ k, Ξ k) (i : I) (x : Ξ i) :
    coordRetract Set.univ ζ₀ i x = x := coordRetract_eq_self (mem_univ _)

/-- On `∅`, `coordRetract` is the constant map to $\zeta_0(i)$. -/
@[grind =] theorem coordRetract_empty (ζ₀ : ∀ k, Ξ k) (i : I) (x : Ξ i) :
    coordRetract ∅ ζ₀ i x = ζ₀ i := coordRetract_eq_base (notMem_empty _)

/-- Updating $\zeta_0 \in A$ at site $i$ by `coordRetract A ζ₀ i x` always lands inside $A$. -/
theorem updateCoord_base_coordRetract_mem {A : Set (∀ k, Ξ k)} {ζ₀ : ∀ k, Ξ k} (hζ₀ : ζ₀ ∈ A)
    (i : I) (x : Ξ i) : updateCoord ζ₀ i (coordRetract A ζ₀ i x) ∈ A := by
  by_cases hx : updateCoord ζ₀ i x ∈ A <;> [rwa [coordRetract_eq_self hx]; simpa [hx] using hζ₀]

/-- For coordinate-update closed $A$ and $\zeta_0, \eta \in A$, updating $\eta$ at site $i$ by
`coordRetract A ζ₀ i x` always lands inside $A$. -/
theorem updateCoord_coordRetract_mem {A : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    {ζ₀ η : ∀ k, Ξ k} (hζ₀ : ζ₀ ∈ A) (hη : η ∈ A) (i : I) (x : Ξ i) :
    updateCoord η i (coordRetract A ζ₀ i x) ∈ A :=
  (updateCoord_mem_iff_of_isCoordUpdateClosed hA hζ₀ hη i _).mpr
    (updateCoord_base_coordRetract_mem hζ₀ i x)
end CoordRetract

section MeasurableCoordRetract
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Measurability of `coordRetract A ζ₀ i` whenever $A$ is a measurable subset of
$\prod_k \Xi_k$. -/
theorem measurable_coordRetract {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A)
    (ζ₀ : ∀ k, Ξ k) (i : I) : Measurable (coordRetract A ζ₀ i) := by
  classical
  have hS : MeasurableSet {x : Ξ i | updateCoord ζ₀ i x ∈ A} :=
    hA_meas.preimage (measurable_updateCoord_right ζ₀ i)
  have heq : (fun x : Ξ i ↦ if updateCoord ζ₀ i x ∈ A then x else ζ₀ i) = coordRetract A ζ₀ i := by
    ext x; by_cases hx : updateCoord ζ₀ i x ∈ A <;> simp [hx]
  exact heq ▸ Measurable.ite hS measurable_id measurable_const

/-- If $Q$ is single-site DLR compatible with $\pi$ and assigns full measure $Q(A) = 1$ to a
measurable coordinate-update closed subset $A$ containing $\zeta_0$, then $Q$ remains single-site
DLR compatible with the retracted kernel family $i \mapsto (\pi_i)_* \mathrm{coordRetract}_i$. -/
theorem IsSiteDLRCompatible.map_coordRetract {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A)
    (hA : IsCoordUpdateClosed A) {ζ₀ : ∀ k, Ξ k} (hζ₀ : ζ₀ ∈ A)
    {Q : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q]
    (hQ : IsSiteDLRCompatible π Q) (hQA : Q A = 1) :
    IsSiteDLRCompatible (fun i ↦ (π i).map (coordRetract A ζ₀ i)) Q := by
  have hm_ret : ∀ i, Measurable (coordRetract A ζ₀ i) :=
    fun i ↦ measurable_coordRetract hA_meas ζ₀ i
  have : ∀ i, IsMarkovKernel ((π i).map (coordRetract A ζ₀ i)) :=
    fun i ↦ Kernel.IsMarkovKernel.map (π i) (hm_ret i)
  have hQA_compl : Q Aᶜ = 0 := (prob_compl_eq_zero_iff hA_meas).mpr hQA
  rw [isSiteDLRCompatible_iff_forall_measurableSet]; intro i E hE
  have hQ_meas : ∀ F, MeasurableSet F → Q F = ∫⁻ ξ, π i ξ {x | updateCoord ξ i x ∈ F} ∂Q :=
    fun F hF ↦ (isSiteDLRCompatible_iff_forall_measurableSet.mp hQ) i F hF
  have hmeas_compl : Measurable fun ξ ↦ π i ξ {x | updateCoord ξ i x ∈ Aᶜ} :=
    Kernel.measurable_kernel_prodMk_left (hA_meas.compl.preimage (measurable_uncurry_updateCoord i))
  have hae_null : ∀ᵐ ξ ∂Q, π i ξ {x | updateCoord ξ i x ∈ Aᶜ} = 0 :=
    (lintegral_eq_zero_iff hmeas_compl).mp (by rw [← hQ_meas Aᶜ hA_meas.compl, hQA_compl])
  rw [hQ_meas E hE]; refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr hQA_compl, hae_null] with ξ hξ hnull
  have hEx : MeasurableSet {x : Ξ i | updateCoord ξ i x ∈ E} :=
    hE.preimage (measurable_updateCoord_right ξ i)
  rw [Kernel.map_apply (π i) (hm_ret i) ξ, Measure.map_apply (hm_ret i) hEx]
  refine (measure_congr ?_).symm
  filter_upwards [ae_iff.mpr hnull] with x hx
  have hx0 : updateCoord ζ₀ i x ∈ A :=
    (updateCoord_mem_iff_of_isCoordUpdateClosed hA hζ₀ hξ i x).mp hx
  simp [coordRetract_eq_self hx0]

/-- Complement-zero formulation of `IsSiteDLRCompatible.map_coordRetract`. -/
theorem IsSiteDLRCompatible.map_coordRetract_of_compl_eq_zero
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A) (hA : IsCoordUpdateClosed A)
    {ζ₀ : ∀ k, Ξ k} (hζ₀ : ζ₀ ∈ A)
    {Q : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q]
    (hQ : IsSiteDLRCompatible π Q) (hQA : Q Aᶜ = 0) :
    IsSiteDLRCompatible (fun i ↦ (π i).map (coordRetract A ζ₀ i)) Q :=
  hQ.map_coordRetract hA_meas hA hζ₀ ((prob_compl_eq_zero_iff hA_meas).mp hQA)
end MeasurableCoordRetract

/-! ### Stability under pushforward, Dobrushin uniqueness without `hA_inv`, and `ℝ≥0∞` criterion -/

section DobrushinRetractionUniqueness
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Pushing forward a boundary-only single-site kernel family along coordinatewise measurable maps
preserves boundary-only invariance. -/
theorem IsBoundaryOnlySiteKernel.map {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) {f : ∀ i : I, Ξ i → Ξ i} (hf : ∀ i, Measurable (f i)) :
    IsBoundaryOnlySiteKernel (fun i ↦ (π i).map (f i)) :=
  isBoundaryOnlySiteKernel_iff.mpr fun i η ζ heq ↦ by
    rw [Kernel.map_apply (π i) (hf i), Kernel.map_apply (π i) (hf i), hπ i η ζ heq]

/-- Coordinatewise measurable pushforward cannot increase Dobrushin matrix entries
$C_{i, j}^A(\pi)$. -/
theorem dobrushinEntryOn_map_le {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] {f : ∀ i : I, Ξ i → Ξ i} (hf : ∀ i, Measurable (f i))
    (A : Set (∀ k, Ξ k)) (i j : I) :
    dobrushinEntryOn (fun k ↦ (π k).map (f k)) A i j ≤ dobrushinEntryOn π A i j := by
  refine dobrushinEntryOn_le_of_forall (dobrushinEntryOn_nonneg π A i j) fun η hη ζ hζ heq ↦ ?_
  rw [Kernel.map_apply (π i) (hf i), Kernel.map_apply (π i) (hf i)]
  exact (probTvDist_map_le (hf i) (π i η) (π i ζ)).trans
    (probTvDist_le_dobrushinEntryOn π A i j hη hζ heq)

/-- Coordinatewise measurable pushforward preserves total-variation quasilocality on $A$. -/
theorem IsTVQuasilocalOn.map {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} {A : Set (∀ k, Ξ k)}
    (hql : IsTVQuasilocalOn π A) {f : ∀ i : I, Ξ i → Ξ i} (hf : ∀ i, Measurable (f i)) :
    IsTVQuasilocalOn (fun k ↦ (π k).map (f k)) A :=
  isTVQuasilocalOn_iff.mpr fun i ε hε ↦
    let ⟨W, hW⟩ := isTVQuasilocalOn_iff.mp hql i ε hε
    ⟨W, fun η hη ζ hζ heq ↦ by
      rw [Kernel.map_apply (π i) (hf i), Kernel.map_apply (π i) (hf i)]
      exact (probTvDist_map_le (hf i) (π i η) (π i ζ)).trans (hW η hη ζ hζ heq)⟩

/-- Coordinatewise measurable pushforward preserves Dobrushin's uniqueness condition on $A$. -/
theorem SatisfiesDobrushinOn.map {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π i)] {A : Set (∀ k, Ξ k)} (hdob : SatisfiesDobrushinOn π A)
    {f : ∀ i : I, Ξ i → Ξ i} (hf : ∀ i, Measurable (f i)) :
    SatisfiesDobrushinOn (fun k ↦ (π k).map (f k)) A := by
  obtain ⟨hsumm, c, hc, hrow⟩ := satisfiesDobrushinOn_iff.mp hdob
  have hle : ∀ i j, dobrushinEntryOn (fun k ↦ (π k).map (f k)) A i j ≤
      dobrushinEntryOn π A i j := fun i j ↦ dobrushinEntryOn_map_le hf A i j
  have hsumm' : ∀ i, Summable (dobrushinEntryOn (fun k ↦ (π k).map (f k)) A i) := fun i ↦
    Summable.of_nonneg_of_le (fun j ↦ dobrushinEntryOn_nonneg _ A i j) (hle i) (hsumm i)
  exact satisfiesDobrushinOn_iff.mpr ⟨hsumm', c, hc, fun i ↦
    ((hsumm' i).tsum_le_tsum (hle i) (hsumm i)).trans (hrow i)⟩

/-- **Restricted Dobrushin uniqueness via coordinate retraction (without `hA_inv`)**: if $\pi$ is a
boundary-only single-site Markov kernel family and $A \subseteq \Omega$ is a measurable
coordinate-update closed subset on which $\pi$ is total-variation quasilocal and satisfies
Dobrushin's uniqueness condition, then at most one $\pi$-compatible probability measure gives full
mass to $A$. Unlike `eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn`, no pointwise kernel
invariance assumption $\pi_i(\eta, \{x \mid \eta^{i \leftarrow x} \in A\}) = 1$ on $A$ is required.
-/
theorem eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A) (hA : IsCoordUpdateClosed A)
    (hql : IsTVQuasilocalOn π A) (hdob : SatisfiesDobrushinOn π A)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsSiteDLRCompatible π Q₁) (hQ₂ : IsSiteDLRCompatible π Q₂)
    (hQ₁A : Q₁ A = 1) (hQ₂A : Q₂ A = 1) : Q₁ = Q₂ := by
  obtain ⟨ζ₀, hζ₀⟩ : A.Nonempty := nonempty_of_measure_ne_zero (hQ₁A.symm ▸ one_ne_zero)
  have hm_ret : ∀ i, Measurable (coordRetract A ζ₀ i) :=
    fun i ↦ measurable_coordRetract hA_meas ζ₀ i
  let π' : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i) := fun i ↦ (π i).map (coordRetract A ζ₀ i)
  have : ∀ i, IsMarkovKernel (π' i) := fun i ↦ Kernel.IsMarkovKernel.map (π i) (hm_ret i)
  have hA_inv' : ∀ i, ∀ η ∈ A, π' i η {x | updateCoord η i x ∈ A} = 1 := fun i η hη ↦ by
    have hEx : MeasurableSet {x : Ξ i | updateCoord η i x ∈ A} :=
      hA_meas.preimage (measurable_updateCoord_right η i)
    have huniv : coordRetract A ζ₀ i ⁻¹' {x : Ξ i | updateCoord η i x ∈ A} = Set.univ :=
      eq_univ_of_forall fun y ↦ updateCoord_coordRetract_mem hA hζ₀ hη i y
    rw [Kernel.map_apply (π i) (hm_ret i) η, Measure.map_apply (hm_ret i) hEx, huniv, measure_univ]
  exact eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn (hπ.map hm_ret) hA_meas hA hA_inv'
    (hql.map hm_ret) (hdob.map hm_ret)
    (hQ₁.map_coordRetract hA_meas hA hζ₀ hQ₁A)
    (hQ₂.map_coordRetract hA_meas hA hζ₀ hQ₂A) hQ₁A hQ₂A

/-- **Finite-volume restricted Dobrushin uniqueness without `hA_inv`**: finite-volume specification
corollary via `inducedSiteKernel γ`. -/
theorem eq_of_isVolDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ i, IsMarkovKernel (γ {i})]
    (hγ : IsBoundaryOnlyVolKernel γ)
    {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A) (hA : IsCoordUpdateClosed A)
    (hql : IsTVQuasilocalOn (inducedSiteKernel γ) A)
    (hdob : SatisfiesDobrushinOn (inducedSiteKernel γ) A)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsVolDLRCompatible γ Q₁) (hQ₂ : IsVolDLRCompatible γ Q₂)
    (hQ₁A : Q₁ A = 1) (hQ₂A : Q₂ A = 1) : Q₁ = Q₂ :=
  eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet hγ.inducedSiteKernel
    hA_meas hA hql hdob hQ₁.isSiteDLRCompatible_inducedSiteKernel
    hQ₂.isSiteDLRCompatible_inducedSiteKernel hQ₁A hQ₂A

/-- **Product-subset Dobrushin uniqueness without `hS_inv`**: on any measurable product subset
$A = \prod_{i \in I} S_i$ (`Set.univ.pi S`), quasilocality and Dobrushin's condition on $A$ suffice
for uniqueness of compatible probability measures concentrated on $A$. -/
theorem eq_of_isSiteDLRCompatible_univ_pi_of_measurableSet
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π)
    {S : ∀ i, Set (Ξ i)} (hS_meas : MeasurableSet (Set.univ.pi S))
    (hql : IsTVQuasilocalOn π (Set.univ.pi S))
    (hdob : SatisfiesDobrushinOn π (Set.univ.pi S))
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsSiteDLRCompatible π Q₁) (hQ₂ : IsSiteDLRCompatible π Q₂)
    (hQ₁S : Q₁ (Set.univ.pi S) = 1) (hQ₂S : Q₂ (Set.univ.pi S) = 1) : Q₁ = Q₂ :=
  eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet hπ hS_meas
    (isCoordUpdateClosed_univ_pi S) hql hdob hQ₁ hQ₂ hQ₁S hQ₂S

/-- Extended-real characterization of `SatisfiesDobrushinOn π A`:
`SatisfiesDobrushinOn π A ↔ (⨆ i : I, ∑' j : I, ENNReal.ofReal (dobrushinEntryOn π A i j)) < 1`.
-/
theorem satisfiesDobrushinOn_iff_iSup_tsum_ofReal_lt_one
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} {A : Set (∀ k, Ξ k)} :
    SatisfiesDobrushinOn π A ↔
      (⨆ i : I, ∑' j : I, ENNReal.ofReal (dobrushinEntryOn π A i j)) < 1 := by
  rw [satisfiesDobrushinOn_iff]; constructor
  · rintro ⟨hsumm, c, hc, hrow⟩
    refine lt_of_le_of_lt (b := ENNReal.ofReal c) (iSup_le fun i ↦ ?_) ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ dobrushinEntryOn_nonneg π A i j) (hsumm i)]
      exact ENNReal.ofReal_le_ofReal (hrow i)
    · simpa [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hc
  · intro hlt
    set M := ⨆ i : I, ∑' j : I, ENNReal.ofReal (dobrushinEntryOn π A i j) with hM
    have hM_top : M ≠ ∞ := ne_top_of_lt (hlt.trans ENNReal.one_lt_top)
    have hM_lt : M.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hM_top ENNReal.one_ne_top).mpr hlt
    have hrow_le : ∀ i : I, (∑' j : I, ENNReal.ofReal (dobrushinEntryOn π A i j)) ≤ M := fun i ↦
      le_iSup (fun k ↦ ∑' j : I, ENNReal.ofReal (dobrushinEntryOn π A k j)) i
    have hsumm : ∀ i : I, Summable (dobrushinEntryOn π A i) := fun i ↦ by
      have h := ENNReal.summable_toReal (ne_top_of_le_ne_top hM_top (hrow_le i))
      simpa [ENNReal.toReal_ofReal (dobrushinEntryOn_nonneg π A i _)] using h
    refine ⟨hsumm, M.toReal, hM_lt, fun i ↦ ?_⟩
    have hts : (∑' j : I, ENNReal.ofReal (dobrushinEntryOn π A i j)).toReal =
        ∑' j : I, dobrushinEntryOn π A i j := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ dobrushinEntryOn_nonneg π A i j) (hsumm i),
        ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ dobrushinEntryOn_nonneg π A i j)]
    exact hts ▸ ENNReal.toReal_mono hM_top (hrow_le i)

/-- Under boundary-only invariance, the $i$-th row sum in `ℝ≥0∞` equals the off-diagonal sum over
`{j : I // j ≠ i}`. -/
theorem tsum_ofReal_dobrushinEntryOn_eq_tsum_ne {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) (A : Set (∀ k, Ξ k)) (i : I) :
    (∑' j : I, ENNReal.ofReal (dobrushinEntryOn π A i j)) =
      ∑' j : {j : I // j ≠ i}, ENNReal.ofReal (dobrushinEntryOn π A i j.val) := by
  refine (Subtype.val_injective.tsum_eq fun j hj ↦ ?_).symm
  by_cases hji : j = i
  · subst hji; rw [Function.mem_support, dobrushinEntryOn_self_eq_zero hπ A j,
      ENNReal.ofReal_zero] at hj; exact (hj rfl).elim
  · exact ⟨⟨j, hji⟩, rfl⟩

/-- Off-diagonal `ℝ≥0∞` characterization of `SatisfiesDobrushinOn π A` for boundary-only kernels:
`SatisfiesDobrushinOn π A ↔ (⨆ i, ∑' j ≠ i, ENNReal.ofReal (dobrushinEntryOn π A i j)) < 1`. -/
theorem satisfiesDobrushinOn_iff_iSup_tsum_ne_ofReal_lt_one
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} :
    SatisfiesDobrushinOn π A ↔
      (⨆ i : I, ∑' j : {j : I // j ≠ i}, ENNReal.ofReal (dobrushinEntryOn π A i j.val)) < 1 := by
  rw [satisfiesDobrushinOn_iff_iSup_tsum_ofReal_lt_one]
  simp_rw [tsum_ofReal_dobrushinEntryOn_eq_tsum_ne hπ A]

/-- Global extended-real characterization of `SatisfiesDobrushin π`. -/
theorem satisfiesDobrushin_iff_iSup_tsum_ofReal_lt_one
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} :
    SatisfiesDobrushin π ↔
      (⨆ i : I, ∑' j : I, ENNReal.ofReal (dobrushinEntry π i j)) < 1 := by
  have hfun : ∀ i j, dobrushinEntryOn π Set.univ i j = dobrushinEntry π i j := fun _ _ ↦ rfl
  rw [satisfiesDobrushin_def, satisfiesDobrushinOn_iff_iSup_tsum_ofReal_lt_one]; simp_rw [hfun]

/-- Global off-diagonal extended-real characterization of `SatisfiesDobrushin π` for boundary-only
kernels. -/
theorem satisfiesDobrushin_iff_iSup_tsum_ne_ofReal_lt_one
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π) :
    SatisfiesDobrushin π ↔
      (⨆ i : I, ∑' j : {j : I // j ≠ i}, ENNReal.ofReal (dobrushinEntry π i j.val)) < 1 := by
  have hfun : ∀ i j, dobrushinEntryOn π Set.univ i j = dobrushinEntry π i j := fun _ _ ↦ rfl
  rw [satisfiesDobrushin_def, satisfiesDobrushinOn_iff_iSup_tsum_ne_ofReal_lt_one hπ]
  simp_rw [hfun]
end DobrushinRetractionUniqueness

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Concrete witness for `coordRetract` on `Fin 2 → Bool`: on the proper coordinate-update closed
subset `A = {ξ | ξ 0 = true}`, `coordRetract` strictly retracts `false ↦ true` at site `0` while
fixing `false ↦ false` at site `1`. -/
theorem exists_nontrivial_coordRetract_witness :
    Nontrivial (Fin 2 → Bool) ∧ ∃ (A : Set (Fin 2 → Bool)) (ζ₀ : Fin 2 → Bool),
      ζ₀ ∈ A ∧ IsCoordUpdateClosed A ∧
        coordRetract A ζ₀ 0 true = true ∧
        coordRetract A ζ₀ 0 false = true ∧
        coordRetract A ζ₀ 1 false = false := by
  let S : Fin 2 → Set Bool := ![{true}, Set.univ]
  let A : Set (Fin 2 → Bool) := Set.univ.pi S; let ζ₀ : Fin 2 → Bool := fun _ ↦ true
  have hζ₀ : ζ₀ ∈ A := fun k _ ↦ by fin_cases k <;> simp [S, ζ₀]
  have h0f : updateCoord ζ₀ 0 false ∉ A := fun h ↦ by
    have h0 := h 0 (mem_univ 0); simp [S, updateCoord_same] at h0
  have h1f : updateCoord ζ₀ 1 false ∈ A := fun k _ ↦ by
    fin_cases k; · simp [S, ζ₀, updateCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · simp [S]
  exact ⟨inferInstance, A, ζ₀, hζ₀, isCoordUpdateClosed_univ_pi S,
    coordRetract_base A ζ₀ 0, coordRetract_eq_base h0f, coordRetract_eq_self h1f⟩

/-- Concrete witness for `probTvDist_withDensity` on `Bool` with counting measure: the densities
`(3/4, 1/4)` and `(1/4, 3/4)` have exact total-variation distance `1/2`, strictly contracting to `0`
under pushforward along the constant map to `PUnit`. -/
theorem exists_nontrivial_probTvDist_withDensity_witness :
    Nontrivial Bool ∧ ∃ (f g : Bool → ℝ),
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      ∫ x, f x ∂Measure.count = 1 ∧ ∫ x, g x ∂Measure.count = 1 ∧
      probTvDist (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x))
          (Measure.count.withDensity fun x ↦ ENNReal.ofReal (g x)) = 1 / 2 ∧
      probTvDist ((Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)).map fun _ ↦ PUnit.unit)
          ((Measure.count.withDensity fun x ↦ ENNReal.ofReal (g x)).map fun _ ↦ PUnit.unit) =
        0 := by
  let f : Bool → ℝ := fun b ↦ if b then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  let g : Bool → ℝ := fun b ↦ if b then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  have hf_nn : ∀ b, 0 ≤ f b := fun b ↦ by cases b <;> norm_num [f]
  have hg_nn : ∀ b, 0 ≤ g b := fun b ↦ by cases b <;> norm_num [g]
  have hf_int : Integrable f Measure.count := Integrable.of_finite
  have hg_int : Integrable g Measure.count := Integrable.of_finite
  have hf1 : ∫ b, f b ∂Measure.count = 1 := by rw [integral_fintype hf_int]; simp [f]; norm_num
  have hg1 : ∫ b, g b ∂Measure.count = 1 := by rw [integral_fintype hg_int]; simp [g]; norm_num
  have htv : probTvDist (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x))
      (Measure.count.withDensity fun x ↦ ENNReal.ofReal (g x)) = 1 / 2 := by
    rw [probTvDist_withDensity_eq_integral_posPart Measure.count
      Measurable.of_discrete Measurable.of_discrete hf_nn hg_nn hf_int hg_int hf1 hg1,
      integral_fintype Integrable.of_finite]; simp [f, g]; norm_num
  have hmap_eq : (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)).map
        (fun _ ↦ PUnit.unit) =
      (Measure.count.withDensity fun x ↦ ENNReal.ofReal (g x)).map (fun _ ↦ PUnit.unit) := by
    have hlf : ∫⁻ x, ENNReal.ofReal (f x) ∂Measure.count = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn), hf1,
        ENNReal.ofReal_one]
    have hlg : ∫⁻ x, ENNReal.ofReal (g x) ∂Measure.count = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn), hg1,
        ENNReal.ofReal_one]
    ext s hs; rw [Measure.map_apply measurable_const hs, Measure.map_apply measurable_const hs]
    by_cases hp : PUnit.unit ∈ s
    · have hpre : (fun _ : Bool ↦ PUnit.unit) ⁻¹' s = Set.univ := eq_univ_of_forall fun _ ↦ hp
      rw [hpre, withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, hlf, hlg]
    · have hpre : (fun _ : Bool ↦ PUnit.unit) ⁻¹' s = ∅ := eq_empty_of_forall_notMem fun _ ↦ hp
      simp [hpre]
  exact ⟨inferInstance, f, g, hf_nn, hg_nn, hf1, hg1, htv, by rw [hmap_eq, probTvDist_self]⟩

/-- **Sharp separation witness for retraction Dobrushin uniqueness**: on `Fin 2 → Fin 3`, we exhibit
a measurable coordinate-update closed subset `A = {0, 1}²`, a boundary-only Markov kernel family `π`
that genuinely **violates** pointwise kernel invariance `hA_inv` on `A` (at `η = (1, 1) ∈ A`,
`π 0 η` puts mass `1 / 2` on the forbidden spin `2`), yet satisfies `SatisfiesDobrushinOn π A`
(row sums `1 / 2 < 1`) and `IsTVQuasilocalOn π A`, so
`eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet` uniquely determines
`Q = Measure.dirac (fun _ ↦ 0)`. -/
theorem exists_nontrivial_dobrushin_retraction_witness :
    Nontrivial (Fin 2 → Fin 3) ∧
      ∃ (A : Set (Fin 2 → Fin 3)) (π : ∀ _ : Fin 2, Kernel (Fin 2 → Fin 3) (Fin 3))
        (Q : Measure (Fin 2 → Fin 3)),
        MeasurableSet A ∧ IsCoordUpdateClosed A ∧
        (∀ i, IsMarkovKernel (π i)) ∧ IsBoundaryOnlySiteKernel π ∧
        (¬ ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1) ∧
        IsTVQuasilocalOn π A ∧ SatisfiesDobrushinOn π A ∧
        IsProbabilityMeasure Q ∧ IsSiteDLRCompatible π Q ∧ Q A = 1 ∧
        ∀ Q' : Measure (Fin 2 → Fin 3), IsProbabilityMeasure Q' →
          IsSiteDLRCompatible π Q' → Q' A = 1 → Q' = Q := by
  let S : Fin 2 → Set (Fin 3) := fun _ ↦ ({0, 1} : Set (Fin 3))
  let A : Set (Fin 2 → Fin 3) := Set.univ.pi S; let other : Fin 2 → Fin 2 := ![1, 0]
  have hother_ne : ∀ i : Fin 2, other i ≠ i := by decide
  let μ₀ : Measure (Fin 3) := Measure.dirac 0
  let μ₁ : Measure (Fin 3) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : Fin 3)
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  let E₀ : Fin 2 → Set (Fin 2 → Fin 3) := fun i ↦ {ξ | ξ (other i) = 0}
  let π : ∀ _ : Fin 2, Kernel (Fin 2 → Fin 3) (Fin 3) :=
    fun i ↦ Kernel.piecewise (MeasurableSet.of_discrete (s := E₀ i))
      (Kernel.const _ μ₀) (Kernel.const _ μ₁)
  have hπ_eq_zero : ∀ i ξ, ξ (other i) = 0 → π i ξ = μ₀ := fun i ξ h ↦ by
    have : ξ ∈ E₀ i := h; simp [π, Kernel.piecewise_apply, this]
  have hπ_eq_ne : ∀ i ξ, ξ (other i) ≠ 0 → π i ξ = μ₁ := fun i ξ h ↦ by
    have : ξ ∉ E₀ i := h; simp [π, Kernel.piecewise_apply, this]
  have hbo : IsBoundaryOnlySiteKernel π := isBoundaryOnlySiteKernel_iff.mpr fun i η ζ heq ↦ by
    have hval : η (other i) = ζ (other i) := heq (other i) (hother_ne i)
    by_cases h0 : η (other i) = 0
    · rw [hπ_eq_zero i η h0, hπ_eq_zero i ζ (hval ▸ h0)]
    · rw [hπ_eq_ne i η h0, hπ_eq_ne i ζ (hval ▸ h0)]
  have htv_μ₀_μ₁ : probTvDist μ₀ μ₁ = 1 / 2 := by
    rw [show μ₀ = Measure.dirac (0 : Fin 3) from rfl, probTvDist_dirac_left, measureReal_def,
      show μ₁ {0} = (1 / 2 : ℝ≥0∞) by simp [μ₁, Measure.dirac_apply' _ MeasurableSet.of_discrete],
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num
  have htv_le : ∀ i η ζ, probTvDist (π i η) (π i ζ) ≤ 1 / 2 := fun i η ζ ↦ by
    by_cases hη : η (other i) = 0 <;> by_cases hζ : ζ (other i) = 0
    · rw [hπ_eq_zero i η hη, hπ_eq_zero i ζ hζ, probTvDist_self]; norm_num
    · rw [hπ_eq_zero i η hη, hπ_eq_ne i ζ hζ, htv_μ₀_μ₁]
    · rw [hπ_eq_ne i η hη, hπ_eq_zero i ζ hζ, probTvDist_comm, htv_μ₀_μ₁]
    · rw [hπ_eq_ne i η hη, hπ_eq_ne i ζ hζ, probTvDist_self]; norm_num
  have hdob : SatisfiesDobrushinOn π A := by
    rw [satisfiesDobrushinOn_iff]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, 1 / 2, by norm_num, fun i ↦ ?_⟩
    rw [tsum_fintype]; fin_cases i
    · dsimp; rw [Fin.sum_univ_two, dobrushinEntryOn_self_eq_zero hbo A 0, zero_add]
      exact dobrushinEntryOn_le_of_forall (by norm_num) fun η _ ζ _ _ ↦ htv_le 0 η ζ
    · dsimp; rw [Fin.sum_univ_two, dobrushinEntryOn_self_eq_zero hbo A 1, add_zero]
      exact dobrushinEntryOn_le_of_forall (by norm_num) fun η _ ζ _ _ ↦ htv_le 1 η ζ
  have hql : IsTVQuasilocalOn π A := isTVQuasilocalOn_of_finite π A
  let ξ₀ : Fin 2 → Fin 3 := fun _ ↦ 0; let Q : Measure (Fin 2 → Fin 3) := Measure.dirac ξ₀
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hA_closed : IsCoordUpdateClosed A := isCoordUpdateClosed_univ_pi S
  have hQ_dlr : IsSiteDLRCompatible π Q := by
    rw [isSiteDLRCompatible_iff_forall_measurableSet]; intro i E hE
    have hmeas : Measurable fun ξ ↦ π i ξ {x | updateCoord ξ i x ∈ E} :=
      Kernel.measurable_kernel_prodMk_left (hE.preimage (measurable_uncurry_updateCoord i))
    have hEx : MeasurableSet {x : Fin 3 | updateCoord ξ₀ i x ∈ E} :=
      hE.preimage (measurable_updateCoord_right ξ₀ i)
    rw [Measure.dirac_apply' _ hE, lintegral_dirac' _ hmeas, hπ_eq_zero i ξ₀ rfl,
      Measure.dirac_apply' _ hEx]
    classical rw [Set.indicator_apply, Set.indicator_apply]
    by_cases h : ξ₀ ∈ E <;> simp [h, show updateCoord ξ₀ i 0 = ξ₀ from updateCoord_self ξ₀ i]
  have hQA : Q A = 1 := by
    rw [Measure.dirac_apply' _ hA_meas]
    simp [show ξ₀ ∈ A from fun _ _ ↦ by simp [ξ₀, S]]
  have hnot_inv : ¬ ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1 := fun hinv ↦ by
    let η₁ : Fin 2 → Fin 3 := fun _ ↦ 1
    have h0 := hinv 0 η₁ fun _ _ ↦ by simp [η₁, S]
    rw [hπ_eq_ne 0 η₁ (by decide)] at h0
    have hset : {x : Fin 3 | updateCoord η₁ 0 x ∈ A} = ({0, 1} : Set (Fin 3)) := by
      ext x; simp only [mem_ofPred_eq, A, mem_univ_pi, S]
      refine ⟨fun h ↦ by simpa [updateCoord_same] using h 0, fun hx k ↦ ?_⟩
      fin_cases k; · simpa [updateCoord_same] using hx
      · simp [updateCoord_of_ne (by decide : (1 : Fin 2) ≠ 0), η₁]
    rw [hset, show μ₁ ({0, 1} : Set (Fin 3)) = (1 / 2 : ℝ≥0∞) by
      simp [μ₁, Measure.dirac_apply' _ MeasurableSet.of_discrete]] at h0
    have hreal := congrArg ENNReal.toReal h0; norm_num at hreal
  exact ⟨inferInstance, A, π, Q, hA_meas, hA_closed, fun _ ↦ inferInstance, hbo, hnot_inv, hql,
    hdob, inferInstance, hQ_dlr, hQA, fun Q' hQ'_prob hQ'_dlr hQ'A ↦
      @eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn_of_measurableSet _ _ _ _ _ hbo _ hA_meas
        hA_closed hql hdob Q' Q hQ'_prob inferInstance hQ'_dlr hQ_dlr hQ'A hQA⟩
end Witnesses

end ProbabilityTheory
