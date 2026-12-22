module

public import PaperLib.Analysis.Gabor.SetFrame

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Gabor Analysis: Semi-Irregular and Regular Ron--Shen Frame Characterizations

Necessary-and-sufficient Ron--Shen pre-Gramian characterization for `(0, β)`-invariant
semi-irregular Gabor sets `semiIrregularSet β Λ c` with countable `Λ : Set ℝ` and exact optimal
frame bounds `(β * A, β * B)`, specialization to zero-shift product sets
`Set.range (fun p : ℤ × ℤ ↦ (lam p.1, β * p.2))`, the regular-lattice Ron--Shen frame
characterization (`isGaborFrame_iff_ronShen_matrix` and `isGaborFrame_iff_ronShen_matrix_sq`), and
concrete positive and negative indicator witnesses.

## Main declarations

- Semi-irregular Ron--Shen (`Gabor`): `isGaborSetFrameWithBounds_semiIrregular_iff`,
  `isGaborSetFrame_semiIrregular_iff`, `isGaborSetFrame_range_prod_iff`.
- Regular Ron--Shen (`Gabor`): `isGaborFrame_iff_ronShen_matrix_sq`,
  `isGaborFrame_iff_ronShen_matrix`.
- Concrete witnesses (`Gabor`): `semiIrregularPreGramian_indicator_Ico_half_two_norm_sq`,
  `isGaborSetFrameWithBounds_indicator_Ico_half_two`, `not_isGaborSetFrame_indicator_Ico_two_one`.

## References

* Yurii Belov, Aleksei Kulikov, *Gabor frames for functions supported on a semi-axis*,
  arXiv:2505.14207 (2025) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Periodicity and core forward/backward Ron--Shen equivalences -/

private lemma norm_exp_c_div' (b : ℝ) (n : ℤ) (β : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * b * ((n : ℝ) / β))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * b * ((n : ℝ) / β) =
    ((2 * Real.pi * b * ((n : ℝ) / β) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma semiIrregularPreGramian_shift_eq {g : ℝ → ℂ} {β : ℝ} {Λ : Set ℝ} {c : Λ → ℝ}
    (k m : ℤ) (x : ℝ) (v : ℤ → ℂ) (lam : Λ) :
    g ((x + (k : ℝ) / β) + ((m - k : ℤ) : ℝ) / β - (lam : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * c lam * (((m - k : ℤ) : ℝ) / β)) * v (m - k) =
    Complex.exp (-(2 * Real.pi * Complex.I * c lam * ((k : ℝ) / β))) *
      (g (x + (m : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((m : ℝ) / β)) * v (m - k)) := by
  calc g ((x + (k : ℝ) / β) + ((m - k : ℤ) : ℝ) / β - (lam : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * c lam * (((m - k : ℤ) : ℝ) / β)) * v (m - k)
      = g (x + (m : ℝ) / β - (lam : ℝ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * c lam * ((k : ℝ) / β))) *
            Complex.exp (2 * Real.pi * Complex.I * c lam * ((m : ℝ) / β))) * v (m - k) := by
          rw [show (x + (k : ℝ) / β) + ((m - k : ℤ) : ℝ) / β - (lam : ℝ) =
              x + (m : ℝ) / β - (lam : ℝ) by push_cast; ring, ← Complex.exp_add]
          congr 3; push_cast; ring
    _ = _ := by ring

private lemma semiIrregularPreGramian_shift_summable_iff {g : ℝ → ℂ} {β : ℝ} {Λ : Set ℝ}
    {c : Λ → ℝ} (k : ℤ) (x : ℝ) (v : ℤ → ℂ) (lam : Λ) :
    (Summable fun n : ℤ ↦ g ((x + (k : ℝ) / β) + (n : ℝ) / β - (lam : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ↔
    (Summable fun m : ℤ ↦ g (x + (m : ℝ) / β - (lam : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * c lam * ((m : ℝ) / β)) * v (m - k)) := by
  rw [← (Equiv.subRight k).summable_iff]
  simp_rw [Function.comp_def, Equiv.subRight_apply, semiIrregularPreGramian_shift_eq k _ x v lam]
  exact summable_mul_left_iff (Complex.exp_ne_zero _)

private lemma norm_semiIrregularPreGramian_shift {g : ℝ → ℂ} {β : ℝ} {Λ : Set ℝ}
    {c : Λ → ℝ} (k : ℤ) (x : ℝ) (v : ℤ → ℂ) (lam : Λ) :
    ‖semiIrregularPreGramian g β Λ c (x + (k : ℝ) / β) v lam‖ =
      ‖semiIrregularPreGramian g β Λ c x (fun m ↦ v (m - k)) lam‖ := by
  rw [semiIrregularPreGramian_def, semiIrregularPreGramian_def, ← (Equiv.subRight k).tsum_eq]
  simp_rw [Equiv.subRight_apply, semiIrregularPreGramian_shift_eq k _ x v lam, tsum_mul_left,
    norm_mul, show -(2 * Real.pi * Complex.I * c lam * ((k : ℝ) / β)) =
      2 * Real.pi * Complex.I * (-c lam : ℝ) * ((k : ℝ) / β) by push_cast; ring,
    norm_exp_c_div' (-c lam) k β, one_mul]

private lemma semiIrregular_preGramian_ae_periodic {g : ℝ → ℂ} {β : ℝ} (hβ : 0 < β)
    {Λ : Set ℝ} {c : Λ → ℝ} {A B : ℝ} :
    (∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ, Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
      (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2)) ↔
    (∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)), ∀ v : ℤ → ℂ,
      Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
      (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2)) := by
  refine ae_iff_ae_restrict_Ico_div hβ fun k x ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h (fun j ↦ v (j + k)) ((Equiv.addRight k).summable_iff.mpr hv)
    have h1' : ∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n := fun lam ↦ by
      simpa only [sub_add_cancel] using (semiIrregularPreGramian_shift_summable_iff k x
        (fun j ↦ v (j + k)) lam).mp (h1 lam)
    have hts : (∑' j : ℤ, ‖v (j + k)‖ ^ 2) = ∑' j : ℤ, ‖v j‖ ^ 2 :=
      (Equiv.addRight k).tsum_eq (fun j ↦ ‖v j‖ ^ 2)
    have h2' : Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) := by
      simpa only [norm_semiIrregularPreGramian_shift k x, sub_add_cancel] using h2
    have h3' : (β * A) * (∑' j : ℤ, ‖v j‖ ^ 2) ≤
        ∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2 := by
      simpa only [norm_semiIrregularPreGramian_shift k x, sub_add_cancel, hts] using h3
    have h4' : (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
        (β * B) * (∑' j : ℤ, ‖v j‖ ^ 2) := by
      simpa only [norm_semiIrregularPreGramian_shift k x, sub_add_cancel, hts] using h4
    exact ⟨h1', h2', h3', h4'⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h (fun j ↦ v (j - k)) ((Equiv.subRight k).summable_iff.mpr hv)
    have h1' : ∀ lam : Λ, Summable fun n : ℤ ↦ g ((x + (k : ℝ) / β) + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n := fun lam ↦
      (semiIrregularPreGramian_shift_summable_iff k x v lam).mpr (h1 lam)
    have hts : (∑' j : ℤ, ‖v (j - k)‖ ^ 2) = ∑' j : ℤ, ‖v j‖ ^ 2 :=
      (Equiv.subRight k).tsum_eq (fun j ↦ ‖v j‖ ^ 2)
    simp_rw [← norm_semiIrregularPreGramian_shift k x v, hts] at h2 h3 h4
    exact ⟨h1', h2, h3, h4⟩

private lemma qmp_add_restrict_Ico' {β : ℝ} (c : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ ↦ x + c)
      (volume.restrict (Set.Ico (0 : ℝ) β⁻¹)) volume :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.comp
    ⟨measurable_id.aemeasurable,
      by rw [Measure.map_id']; exact Measure.restrict_le_self.absolutelyContinuous⟩

private def fiberSliceFun (β : ℝ) (v : ℤ → ℂ) (E : Set ℝ) (y : ℝ) : ℂ :=
  E.indicator (fun _ ↦ star (v ⌊β * y⌋)) (y - (⌊β * y⌋ : ℝ) / β)

private lemma fiberSliceFun_shift_eq {β : ℝ} (hβ : 0 < β) (v : ℤ → ℂ) (E : Set ℝ)
    (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) β⁻¹) :
    fiberSliceFun β v E (x + (k : ℝ) / β) = E.indicator (fun _ ↦ star (v k)) x := by
  have hfl : ⌊β * (x + (k : ℝ) / β)⌋ = k := by
    have hlt : β * x < 1 := (mul_lt_mul_of_pos_left hx.2 hβ).trans_eq (mul_inv_cancel₀ hβ.ne')
    rw [show β * (x + (k : ℝ) / β) = β * x + (k : ℝ) by field_simp [hβ.ne'],
      Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨mul_nonneg hβ.le hx.1, hlt⟩, zero_add]
  rw [fiberSliceFun, hfl, add_sub_cancel_right]

private lemma memLp_fiberSliceFun {β : ℝ} (hβ : 0 < β) (v : ℤ → ℂ)
    (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Ico (0 : ℝ) β⁻¹) :
    ∃ hmem : MemLp (fiberSliceFun β v E) 2 volume,
      ‖hmem.toLp (fiberSliceFun β v E)‖ ^ 2 = volume.real E * ∑' k : ℤ, ‖v k‖ ^ 2 := by
  classical
  have hfl_meas : Measurable fun y : ℝ ↦ ⌊β * y⌋ := measurable_to_countable' fun k ↦ by
    rw [show (fun y : ℝ ↦ ⌊β * y⌋) ⁻¹' {k} =
        (fun y : ℝ ↦ β * y) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) from
      Set.ext fun y ↦ by simp [Int.floor_eq_iff]]
    exact measurableSet_Ico.preimage (measurable_const.mul measurable_id)
  have hdiv_meas : Measurable fun y : ℝ ↦ (⌊β * y⌋ : ℝ) / β :=
    (continuous_id.div_const β).measurable.comp (measurable_from_top.comp hfl_meas)
  have hmeas : Measurable (fiberSliceFun β v E) := by
    rw [show fiberSliceFun β v E = fun y ↦
        if y - (⌊β * y⌋ : ℝ) / β ∈ E then star (v ⌊β * y⌋) else 0 from
      funext fun y ↦ by rw [fiberSliceFun, Set.indicator_apply]]
    exact Measurable.ite (hE_meas.preimage (measurable_id.sub hdiv_meas))
      ((measurable_from_top : Measurable fun k : ℤ ↦ star (v k)).comp hfl_meas) measurable_const
  have hvol_E : volume E < ⊤ := (measure_mono hE_sub).trans_lt (by simp)
  have hlint : ∫⁻ y : ℝ, ‖fiberSliceFun β v E y‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (volume.real E * ∑' k : ℤ, ‖v k‖ ^ 2) := by
    rw [lintegral_eq_tsum_Ico_div hβ]
    simp_rw [show ∀ k : ℤ, ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹,
        ‖fiberSliceFun β v E (x + (k : ℝ) / β)‖ₑ ^ 2 ∂volume = ‖v k‖ₑ ^ 2 * volume E from fun k ↦ by
      rw [setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        rw [fiberSliceFun_shift_eq hβ v E k hx]]
      have hite : ∀ x : ℝ, ‖E.indicator (fun _ ↦ star (v k)) x‖ₑ ^ 2 =
          E.indicator (fun _ ↦ ‖v k‖ₑ ^ 2) x := fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]
      simp_rw [hite, lintegral_indicator hE_meas, Measure.restrict_restrict hE_meas,
        Set.inter_eq_left.mpr hE_sub, setLIntegral_const]]
    have hsum_en : (∑' k : ℤ, ‖v k‖ₑ ^ 2) = ENNReal.ofReal (∑' k : ℤ, ‖v k‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hv]
      exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [ENNReal.tsum_mul_right, mul_comm, ← ofReal_measureReal hvol_E.ne, hsum_en,
      ← ENNReal.ofReal_mul measureReal_nonneg]
  have hmem : MemLp (fiberSliceFun β v E) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas.aestronglyMeasurable, eLpNorm']
    have hlint' : ∫⁻ a : ℝ, ‖fiberSliceFun β v E a‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume =
        ENNReal.ofReal (volume.real E * ∑' k : ℤ, ‖v k‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlint
    rw [hlint']
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hmem, (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (mul_nonneg measureReal_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _))).mp ?_⟩
  rw [← hlint]
  have hsq : ∫ x : ℝ, ‖(hmem.toLp (fiberSliceFun β v E) : ℝ → ℂ) x‖ ^ 2 ∂volume =
      ‖hmem.toLp (fiberSliceFun β v E)‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ))
      (L2.inner_def (f := hmem.toLp (fiberSliceFun β v E)) (g := hmem.toLp (fiberSliceFun β v E)))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at h
    simpa only [inner_self_eq_norm_sq] using h.symm
  rw [← hsq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp _).norm.integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma ae_eq_fiberSliceFun_restrict_Ico {β : ℝ} (hβ : 0 < β) (v : ℤ → ℂ) (E : Set ℝ)
    (hmem : MemLp (fiberSliceFun β v E) 2 volume) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)), ∀ k : ℤ,
      (hmem.toLp (fiberSliceFun β v E) : ℝ → ℂ) (x + (k : ℝ) / β) =
        E.indicator (fun _ ↦ star (v k)) x := by
  have hae_k : ∀ k : ℤ, ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)),
      (hmem.toLp (fiberSliceFun β v E) : ℝ → ℂ) (x + (k : ℝ) / β) =
        fiberSliceFun β v E (x + (k : ℝ) / β) := fun k ↦
    (qmp_add_restrict_Ico' _).ae_eq_comp hmem.coeFn_toLp
  filter_upwards [ae_all_iff.mpr hae_k, ae_restrict_mem measurableSet_Ico] with x hxk hx_mem k
  rw [hxk k, fiberSliceFun_shift_eq hβ v E k hx_mem]

private lemma semiIrregular_forward_fixed_seq {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ} [Countable Λ] (c : Λ → ℝ) {A B : ℝ}
    (hframe : InnerProductSpace.IsHilbertFrame ℂ
      (gaborFamilyLp (hg.toLp g) (fun q : Λ × ℤ ↦ ((q.1 : ℝ), β * q.2 + c q.1))) A B)
    (v : ℤ → ℂ) (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)),
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) := by
  classical
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) β⁻¹)
  let γ : Λ × ℤ → ℝ × ℝ := fun q ↦ ((q.1 : ℝ), β * q.2 + c q.1)
  obtain ⟨_, _, hfx⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe
  have hE_id : ∀ {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ico (0 : ℝ) β⁻¹)
      (lam : Λ),
      Integrable (fun x ↦ E.indicator (fun y ↦
        ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x) μ₀ ∧
      ∫ x in Set.Ico (0 : ℝ) β⁻¹, E.indicator (fun y ↦
        ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x ∂volume =
        β * ∑' m : ℤ, ‖⟪gaborFamilyLp (hg.toLp g) γ (lam, m),
          (memLp_fiberSliceFun hβ v hv hE_meas hE_sub).choose.toLp
            (fiberSliceFun β v E)⟫_ℂ‖ ^ 2 := by
    intro E hE_meas hE_sub lam
    let hslice := (memLp_fiberSliceFun hβ v hv hE_meas hE_sub).choose
    let F_E : Lp ℂ 2 (volume : Measure ℝ) := hslice.toLp (fiberSliceFun β v E)
    obtain ⟨hΦ_int, hcoeff_eq⟩ := periodized_gabor_fourierCoeffOn hg hβ (lam : ℝ) (c lam) F_E
    have hF_E_ae := ae_eq_fiberSliceFun_restrict_Ico hβ v E hslice
    let Φ_lam : ℝ → ℂ := fun x ↦ ∑' n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * c lam * (x + (n : ℝ) / β)) *
      star ((F_E : ℝ → ℂ) (x + (n : ℝ) / β))
    have hΦ_eq : ∀ᵐ x ∂μ₀, ‖Φ_lam x‖ ^ 2 =
        E.indicator (fun y ↦ ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x := by
      filter_upwards [hF_E_ae] with x hxF
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE]
        exact norm_sq_periodization_eq_preGramian fun n ↦ by
          rw [hxF n, Set.indicator_of_mem hxE, star_star]
      · rw [Set.indicator_of_notMem hxE]
        have hzero : ∀ n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * c lam * (x + (n : ℝ) / β)) *
            star ((F_E : ℝ → ℂ) (x + (n : ℝ) / β)) = 0 := fun n ↦ by
          rw [hxF n, Set.indicator_of_notMem hxE, star_zero, mul_zero]
        dsimp only [Φ_lam]; simp_rw [hzero, tsum_zero, norm_zero]; norm_num
    have hcol_sum : Summable (fun m : ℤ ↦
        ‖⟪timeFreqShiftLp (lam : ℝ) (β * m + c lam) (hg.toLp g), F_E⟫_ℂ‖ ^ 2) := by
      have hinj : Function.Injective (fun m : ℤ ↦ (lam, m)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
      have hcomp : (fun m : ℤ ↦
          ‖⟪timeFreqShiftLp (lam : ℝ) (β * m + c lam) (hg.toLp g), F_E⟫_ℂ‖ ^ 2) =
          (fun p : Λ × ℤ ↦ ‖⟪gaborFamilyLp (hg.toLp g) γ p, F_E⟫_ℂ‖ ^ 2) ∘
            fun m : ℤ ↦ (lam, m) := funext fun m ↦ by simp [gaborFamilyLp_apply, γ]
      rw [hcomp]; exact (hfx F_E).1.comp_injective hinj
    have hcoeff_sum : Summable (fun m : ℤ ↦ ‖AddCircle.fourierCoeffOn
        (inv_pos.mpr hβ) Φ_lam m‖ ^ 2) := by
      rw [← (Equiv.neg ℤ).summable_iff]
      dsimp only [Φ_lam]
      simp_rw [Function.comp_def, Equiv.neg_apply, hcoeff_eq, norm_mul, norm_inner_symm F_E]
      simp only [Complex.norm_real, Real.norm_of_nonneg hβ.le, mul_pow]
      exact hcol_sum.mul_left (β ^ 2)
    have hΦ_mem : MemLp Φ_lam 2 (volume.restrict (Set.Ioc (0 : ℝ) β⁻¹)) :=
      memLp_two_of_integrable_of_summable_fourierCoeffOn (inv_pos.mpr hβ) hΦ_int hcoeff_sum
    have hΦ_sq_int : Integrable (fun x ↦ ‖Φ_lam x‖ ^ 2) μ₀ := by
      dsimp only [μ₀]; rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact hΦ_mem.norm.integrable_sq
    have hP := hasSum_inner_sq_of_memLp_periodization hg hβ (lam : ℝ) (c lam) F_E hΦ_mem
    refine ⟨hΦ_sq_int.congr hΦ_eq, ?_⟩
    simp only [gaborFamilyLp_apply, γ]
    rw [← integral_congr_ae hΦ_eq, hP.tsum_eq, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  let F_all : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_fiberSliceFun hβ v hv measurableSet_Ico Subset.rfl).choose.toLp
      (fiberSliceFun β v (Set.Ico 0 β⁻¹))
  have hsum_lam_all : Summable (fun lam : Λ ↦ ∫ x in Set.Ico (0 : ℝ) β⁻¹,
      (Set.Ico (0 : ℝ) β⁻¹).indicator (fun y ↦
        ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x ∂volume) := by
    simp_rw [fun lam ↦ (hE_id measurableSet_Ico Subset.rfl lam).2]
    exact (((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp (hfx F_all).1).2).mul_left β
  obtain ⟨hS_ae_ite, hS_int_ite, _⟩ := tsum_integral_nonneg_of_summable_integral
    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    (fun lam ↦ (hE_id measurableSet_Ico Subset.rfl lam).1) hsum_lam_all
  have hS_ae : ∀ᵐ x ∂μ₀,
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) := by
    filter_upwards [hS_ae_ite, ae_restrict_mem measurableSet_Ico] with x hx hx_mem
    exact hx.congr fun lam ↦ by rw [Set.indicator_of_mem hx_mem]
  have hS_int : Integrable (fun x ↦
      ∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) μ₀ :=
    hS_int_ite.congr (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
                         exact tsum_congr fun lam ↦ by rw [Set.indicator_of_mem hx])
  have hset_bounds : ∀ (s : Set ℝ), MeasurableSet s → μ₀ s < ∞ →
      (∫ x in s, (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ∂μ₀ ≤
        ∫ x in s, (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∂μ₀) ∧
      (∫ x in s, (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∂μ₀ ≤
        ∫ x in s, (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) ∂μ₀) := by
    intro s hs _
    let E : Set ℝ := s ∩ Set.Ico (0 : ℝ) β⁻¹
    have hE_meas : MeasurableSet E := hs.inter measurableSet_Ico
    have hE_sub : E ⊆ Set.Ico (0 : ℝ) β⁻¹ := Set.inter_subset_right
    let hslice := memLp_fiberSliceFun hβ v hv hE_meas hE_sub
    let F_E : Lp ℂ 2 (volume : Measure ℝ) := hslice.choose.toLp (fiberSliceFun β v E)
    have hF_E_frame := hfx F_E
    have hsum_lam_E : Summable (fun lam : Λ ↦ ∫ x in Set.Ico (0 : ℝ) β⁻¹,
        E.indicator (fun y ↦ ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x ∂volume) := by
      simp_rw [fun lam ↦ (hE_id hE_meas hE_sub lam).2]
      exact (((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hF_E_frame.1).2).mul_left β
    obtain ⟨_, _, hswap_E⟩ := tsum_integral_nonneg_of_summable_integral
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      (fun lam ↦ (hE_id hE_meas hE_sub lam).1) hsum_lam_E
    have htsum_eq_ite : ∀ x : ℝ, (∑' lam : Λ, E.indicator (fun y ↦
        ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x) =
        E.indicator (fun y ↦ ∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x :=
      fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]
    have hE_eq_int : ∫ x in s, (∑' lam : Λ,
        ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∂μ₀ =
        β * ∑' p : Λ × ℤ, ‖⟪gaborFamilyLp (hg.toLp g) γ p, F_E⟫_ℂ‖ ^ 2 := by
      rw [Measure.restrict_restrict hs, show ∫ x in E, (∑' lam : Λ,
          ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∂volume =
          ∫ x in Set.Ico (0 : ℝ) β⁻¹, (∑' lam : Λ, E.indicator (fun y ↦
            ‖semiIrregularPreGramian g β Λ c y v lam‖ ^ 2) x) ∂volume from by
        simp_rw [htsum_eq_ite, ← integral_indicator measurableSet_Ico, ← integral_indicator hE_meas]
        congr 1; ext x; by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem (hE_sub hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          by_cases hx' : x ∈ Set.Ico (0 : ℝ) β⁻¹
          · rw [Set.indicator_of_mem hx', Set.indicator_of_notMem hx]
          · rw [Set.indicator_of_notMem hx']]
      rw [hswap_E]; dsimp only [μ₀]
      simp_rw [fun lam ↦ (hE_id hE_meas hE_sub lam).2, tsum_mul_left]
      congr 1; exact hF_E_frame.1.tsum_prod.symm
    have hvol_E : μ₀.real s = volume.real E := by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply hs]
    have hconst : ∀ C : ℝ, ∫ x in s, (β * C) * (∑' k : ℤ, ‖v k‖ ^ 2) ∂μ₀ =
        β * (C * ‖F_E‖ ^ 2) := fun C ↦ by
      rw [setIntegral_const, smul_eq_mul, hvol_E, hslice.choose_spec]; ring
    rw [hE_eq_int, hconst A, hconst B]
    exact ⟨mul_le_mul_of_nonneg_left hF_E_frame.2.1 hβ.le,
      mul_le_mul_of_nonneg_left hF_E_frame.2.2 hβ.le⟩
  have hlow_ae := ae_le_of_forall_setIntegral_le
    (integrable_const ((β * A) * (∑' k : ℤ, ‖v k‖ ^ 2))) hS_int
    fun s hs hμs ↦ (hset_bounds s hs hμs).1
  have hup_ae := ae_le_of_forall_setIntegral_le hS_int
    (integrable_const ((β * B) * (∑' k : ℤ, ‖v k‖ ^ 2)))
    fun s hs hμs ↦ (hset_bounds s hs hμs).2
  filter_upwards [hS_ae, hlow_ae, hup_ae] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

private lemma semiIrregular_backward_of_ae {g : ℝ → ℂ} (hg : MemLp g 2 volume) {β : ℝ} (hβ : 0 < β)
    {Λ : Set ℝ} [Countable Λ] (c : Λ → ℝ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hae : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)), ∀ v : ℤ → ℂ,
      Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
      (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2)) :
    InnerProductSpace.IsHilbertFrame ℂ
      (gaborFamilyLp (hg.toLp g) (fun q : Λ × ℤ ↦ ((q.1 : ℝ), β * q.2 + c q.1))) A B := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) β⁻¹)
  let γ : Λ × ℤ → ℝ × ℝ := fun q ↦ ((q.1 : ℝ), β * q.2 + c q.1)
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, hAB, fun f ↦ ?_⟩
  obtain ⟨hfib_sum, hfib_int, hfib_eq⟩ := fiber_l2_decomp_div hβ f
  have hae_f : ∀ᵐ x ∂μ₀,
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x
        (fun k ↦ star ((f : ℝ → ℂ) (x + (k : ℝ) / β))) lam‖ ^ 2) ∧
      (β * A) * (∑' k : ℤ, ‖(f : ℝ → ℂ) (x + (k : ℝ) / β)‖ ^ 2) ≤
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x
          (fun k ↦ star ((f : ℝ → ℂ) (x + (k : ℝ) / β))) lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x
        (fun k ↦ star ((f : ℝ → ℂ) (x + (k : ℝ) / β))) lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖(f : ℝ → ℂ) (x + (k : ℝ) / β)‖ ^ 2) := by
    filter_upwards [hae, hfib_sum] with x hx hsum_x
    have h := hx (fun k ↦ star ((f : ℝ → ℂ) (x + (k : ℝ) / β))) (hsum_x.congr fun k ↦ by simp)
    simpa only [norm_star] using h.2
  let Φ : Λ → ℝ → ℂ := fun lam x ↦ ∑' n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
    Complex.exp (2 * Real.pi * Complex.I * c lam * (x + (n : ℝ) / β)) *
    star ((f : ℝ → ℂ) (x + (n : ℝ) / β))
  have hΦ_eq : ∀ lam : Λ, ∀ᵐ x ∂μ₀, ‖Φ lam x‖ ^ 2 = ‖semiIrregularPreGramian g β Λ c x
      (fun k ↦ star ((f : ℝ → ℂ) (x + (k : ℝ) / β))) lam‖ ^ 2 := fun lam ↦
    .of_forall fun x ↦ norm_sq_periodization_eq_preGramian fun _ ↦ rfl
  have hΦ_mem : ∀ lam : Λ, MemLp (Φ lam) 2 (volume.restrict (Set.Ioc (0 : ℝ) β⁻¹)) := fun lam ↦ by
    obtain ⟨hΦ_int, _⟩ := periodized_gabor_fourierCoeffOn hg hβ (lam : ℝ) (c lam) f
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    refine (memLp_two_iff_integrable_sq_norm hΦ_int.aestronglyMeasurable).mpr
      ((hfib_int.const_mul (β * B)).mono' (hΦ_int.aestronglyMeasurable.norm.pow 2) ?_)
    filter_upwards [hΦ_eq lam, hae_f] with x hxeq hx
    rw [Real.norm_of_nonneg (sq_nonneg _), hxeq]
    exact (hx.1.le_tsum lam fun _ _ ↦ sq_nonneg _).trans hx.2.2
  have hΦ_sq_int : ∀ lam : Λ, Integrable (fun x ↦ ‖Φ lam x‖ ^ 2) μ₀ := fun lam ↦ by
    dsimp only [μ₀]; rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (hΦ_mem lam).norm.integrable_sq
  let S : ℝ → ℝ := fun x ↦ ∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x
    (fun k ↦ star ((f : ℝ → ℂ) (x + (k : ℝ) / β))) lam‖ ^ 2
  have hS_int : Integrable S μ₀ := by
    have hS_meas : AEStronglyMeasurable S μ₀ := by
      have h_en : AEMeasurable (fun x ↦ ∑' lam : Λ, ‖Φ lam x‖ₑ ^ 2) μ₀ :=
        AEMeasurable.tsum fun lam ↦ by
          simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
            (hΦ_sq_int lam).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      refine h_en.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [hae_f, ae_all_iff.mpr hΦ_eq] with x hx hxeq
      have hsum_phi : Summable (fun lam : Λ ↦ ‖Φ lam x‖ ^ 2) :=
        hx.1.congr fun lam ↦ (hxeq lam).symm
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_phi,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact tsum_congr fun lam ↦ hxeq lam
    refine (hfib_int.const_mul (β * B)).mono' hS_meas ?_
    filter_upwards [hae_f] with x hx
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hx.2.2
  obtain ⟨hsum_lam, hswap⟩ := summable_integral_nonneg_of_integrable_tsum
    (fun _ _ ↦ sq_nonneg _) (fun lam ↦ (hΦ_sq_int lam).congr (hΦ_eq lam))
    (hae_f.mono fun _ hx ↦ hx.1) hS_int
  have hrow_hasSum : ∀ lam : Λ, HasSum (fun m : ℤ ↦
      ‖⟪gaborFamilyLp (hg.toLp g) γ (lam, m), f⟫_ℂ‖ ^ 2)
      (β⁻¹ * ∫ x in Set.Ico (0 : ℝ) β⁻¹, ‖semiIrregularPreGramian g β Λ c x
        (fun k ↦ star ((f : ℝ → ℂ) (x + (k : ℝ) / β))) lam‖ ^ 2 ∂volume) := fun lam ↦ by
    have hP := hasSum_inner_sq_of_memLp_periodization hg hβ (lam : ℝ) (c lam) f (hΦ_mem lam)
    rw [integral_congr_ae (hΦ_eq lam)] at hP
    simpa only [gaborFamilyLp_apply, γ] using hP
  have hsum_prod : Summable (fun p : Λ × ℤ ↦ ‖⟪gaborFamilyLp (hg.toLp g) γ p, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun lam ↦ (hrow_hasSum lam).summable,
      by simp_rw [(hrow_hasSum _).tsum_eq]; exact hsum_lam.mul_left β⁻¹⟩
  have htsum_eq : ∑' p : Λ × ℤ, ‖⟪gaborFamilyLp (hg.toLp g) γ p, f⟫_ℂ‖ ^ 2 =
      β⁻¹ * ∫ x in Set.Ico (0 : ℝ) β⁻¹, S x ∂volume := by
    rw [hsum_prod.tsum_prod]; simp_rw [(hrow_hasSum _).tsum_eq, tsum_mul_left]
    rw [hswap]
  refine ⟨hsum_prod, ?_, ?_⟩
  · calc A * ‖f‖ ^ 2 = β⁻¹ * (β * A * ‖f‖ ^ 2) := by field_simp [hβ.ne']
      _ = β⁻¹ * ∫ x in Set.Ico (0 : ℝ) β⁻¹,
            (β * A) * ∑' n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2 ∂volume := by
          rw [integral_const_mul, hfib_eq, mul_assoc]
      _ ≤ β⁻¹ * ∫ x in Set.Ico (0 : ℝ) β⁻¹, S x ∂volume :=
          mul_le_mul_of_nonneg_left (integral_mono_ae (hfib_int.const_mul (β * A)) hS_int
            (hae_f.mono fun _ hx ↦ hx.2.1)) (inv_nonneg.mpr hβ.le)
      _ = ∑' p : Λ × ℤ, ‖⟪gaborFamilyLp (hg.toLp g) γ p, f⟫_ℂ‖ ^ 2 := htsum_eq.symm
  · calc ∑' p : Λ × ℤ, ‖⟪gaborFamilyLp (hg.toLp g) γ p, f⟫_ℂ‖ ^ 2 =
          β⁻¹ * ∫ x in Set.Ico (0 : ℝ) β⁻¹, S x ∂volume := htsum_eq
      _ ≤ β⁻¹ * ∫ x in Set.Ico (0 : ℝ) β⁻¹,
            (β * B) * ∑' n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2 ∂volume :=
          mul_le_mul_of_nonneg_left (integral_mono_ae hS_int (hfib_int.const_mul (β * B))
            (hae_f.mono fun _ hx ↦ hx.2.2)) (inv_nonneg.mpr hβ.le)
      _ = B * ‖f‖ ^ 2 := by rw [integral_const_mul, hfib_eq]; field_simp [hβ.ne']

/-! ### Semi-irregular and regular Ron--Shen characterizations -/

/-- **Ron--Shen frame characterization for `(0, β)`-invariant semi-irregular sets**:
for any `g ∈ L²(ℝ, ℂ)`, `β > 0`, countable `Λ ⊆ ℝ`, frequency shifts `c : Λ → ℝ`, and bounds
`A, B : ℝ`, the semi-irregular Gabor system over `semiIrregularSet β Λ c` is an `(A, B)`-frame
of `L²(ℝ, ℂ)` if and only if `0 < A ≤ B` and for almost every `x ∈ ℝ` and every `v ∈ ℓ²(ℤ)`, the
pre-Gramian series `semiIrregularPreGramian g β Λ c x v` converges entrywise and satisfies the
two-sided `ℓ²` bounds `(β * A) * ‖v‖² ≤ ‖G_x v‖² ≤ (β * B) * ‖v‖²`. -/
theorem isGaborSetFrameWithBounds_semiIrregular_iff {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ} (hΛ : Λ.Countable) (c : Λ → ℝ) {A B : ℝ} :
    IsGaborSetFrameWithBounds g (semiIrregularSet β Λ c) A B ↔
      0 < A ∧ A ≤ B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ, Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
        (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
        Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
          (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
          (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) := by
  have : Countable Λ := hΛ.to_subtype
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) β⁻¹)
  let σ := semiIrregularEquiv hβ Λ c
  let γ : Λ × ℤ → ℝ × ℝ := fun q ↦ ((q.1 : ℝ), β * q.2 + c q.1)
  have hfam : IsGaborSetFrameWithBounds g (semiIrregularSet β Λ c) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (gaborFamilyLp (hg.toLp g) γ) A B := by
    rw [isGaborSetFrameWithBounds_iff_family (γ := γ) σ (fun _ ↦ by simp [σ, γ])]
    exact ⟨fun ⟨hg', h⟩ ↦ by rwa [MemLp.toLp_congr hg' hg .rfl] at h, fun h ↦ ⟨hg, h⟩⟩
  rw [hfam, semiIrregular_preGramian_ae_periodic hβ]
  constructor
  · intro hframe
    obtain ⟨hA, hAB, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe
    refine ⟨hA, hAB, ?_⟩
    have hrow_g := ae_summable_shift_sq_restrict_Ico hg hβ hΛ
    have hrat_ae : ∀ᵐ x ∂μ₀, ∀ d : RatFinSeq,
        Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x (ratFinSeq d) lam‖ ^ 2) ∧
        (β * A) * (∑' k : ℤ, ‖ratFinSeq d k‖ ^ 2) ≤
          (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x (ratFinSeq d) lam‖ ^ 2) ∧
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x (ratFinSeq d) lam‖ ^ 2) ≤
          (β * B) * (∑' k : ℤ, ‖ratFinSeq d k‖ ^ 2) := by
      rw [ae_all_iff]; intro d
      exact semiIrregular_forward_fixed_seq hg hβ c hframe (ratFinSeq d) (summable_ratFinSeq_sq d)
    filter_upwards [hrow_g, hrat_ae] with x hx_row hx_rat v hv
    exact preGramian_rat_approx_extension hx_row hx_rat v hv
  · intro ⟨hA, hAB, hae⟩
    exact semiIrregular_backward_of_ae hg hβ c hA hAB hae

/-- Existential Ron--Shen frame characterization for `(0, β)`-invariant semi-irregular
sets `semiIrregularSet β Λ c` with countable `Λ : Set ℝ`. -/
theorem isGaborSetFrame_semiIrregular_iff {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ} (hΛ : Λ.Countable) (c : Λ → ℝ) :
    IsGaborSetFrame g (semiIrregularSet β Λ c) ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ,
        Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
        (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
        Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
          (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
          (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) := by
  rw [isGaborSetFrame_iff_exists_bounds]
  exact exists₂_congr fun _ _ ↦ isGaborSetFrameWithBounds_semiIrregular_iff hg hβ hΛ c

/-- Specialization of the semi-irregular Ron--Shen characterization to zero-shift product sets
`Set.range (fun p : ℤ × ℤ ↦ (lam p.1, β * p.2))` with injective `lam : ℤ → ℝ`. -/
theorem isGaborSetFrame_range_prod_iff {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {lam : ℤ → ℝ} (hlam : Function.Injective lam) :
    IsGaborSetFrame g (Set.range (fun p : ℤ × ℤ ↦ (lam p.1, β * p.2))) ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ,
        Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) →
        (∀ k : ℤ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - lam k) * v n) ∧
        Summable (fun k : ℤ ↦ ‖∑' n : ℤ, g (x + (n : ℝ) / β - lam k) * v n‖ ^ 2) ∧
        (β * A) * (∑' n : ℤ, ‖v n‖ ^ 2) ≤
          (∑' k : ℤ, ‖∑' n : ℤ, g (x + (n : ℝ) / β - lam k) * v n‖ ^ 2) ∧
        (∑' k : ℤ, ‖∑' n : ℤ, g (x + (n : ℝ) / β - lam k) * v n‖ ^ 2) ≤
          (β * B) * (∑' n : ℤ, ‖v n‖ ^ 2) := by
  have hset : Set.range (fun p : ℤ × ℤ ↦ (lam p.1, β * p.2)) =
      semiIrregularSet β (Set.range lam) 0 := by
    rw [semiIrregularSet_zero_eq_prod]; ext ⟨a, b⟩
    simp only [mem_range, Prod.mk.injEq, Prod.exists, mem_prod]
    exact ⟨fun ⟨k, n, ha, hb⟩ ↦ ⟨⟨k, ha⟩, ⟨n, hb⟩⟩, fun ⟨⟨k, ha⟩, ⟨n, hb⟩⟩ ↦ ⟨k, n, ha, hb⟩⟩
  let e : ℤ ≃ Set.range lam := Equiv.ofInjective lam hlam
  rw [hset, isGaborSetFrame_semiIrregular_iff hg hβ (Set.countable_range lam) 0]
  refine exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    eventually_congr (.of_forall fun x ↦ forall₂_congr fun v _ ↦ ?_)
  have hterm : ∀ k n : ℤ,
      g (x + (n : ℝ) / β - (e k : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (0 : Set.range lam → ℝ) (e k) * ((n : ℝ) / β)) *
        v n = g (x + (n : ℝ) / β - lam k) * v n := fun k n ↦ by simp [e]
  have hpre : ∀ k : ℤ, semiIrregularPreGramian g β (Set.range lam) 0 x v (e k) =
      ∑' n : ℤ, g (x + (n : ℝ) / β - lam k) * v n := fun k ↦ by
    rw [semiIrregularPreGramian_apply]; exact tsum_congr (hterm k)
  rw [← e.forall_congr_right, ← e.summable_iff, ← e.tsum_eq]
  simp_rw [Function.comp_def, hterm, hpre]

/-- **Regular Ron--Shen characterization (squared bounds)**: for `g ∈ L²(ℝ, ℂ)` and `α, β > 0`,
`IsGaborFrame g α β` holds if and only if there exist `A, B > 0` such that for a.e. `x ∈ ℝ` and
every `v ∈ ℓ²(ℤ)`, the regular pre-Gramian satisfies
`A² * ‖v‖² ≤ ∑' n, ‖∑' m, g (x - α n + m / β) * v m‖² ≤ B² * ‖v‖²`. -/
theorem isGaborFrame_iff_ronShen_matrix_sq {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame g α β ↔
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ,
        Summable (fun m : ℤ ↦ ‖v m‖ ^ 2) →
        (∀ n : ℤ, Summable fun m : ℤ ↦ g (x - α * n + (m : ℝ) / β) * v m) ∧
        Summable (fun n : ℤ ↦ ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ∧
        A ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2) ≤
          (∑' n : ℤ, ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ∧
        (∑' n : ℤ, ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ≤
          B ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2) := by
  let lam : ℤ → ℝ := fun n ↦ α * n
  have hlam : Function.Injective lam := fun _ _ h ↦ Int.cast_injective (mul_left_cancel₀ hα.ne' h)
  rw [isGaborFrame_iff_isGaborSetFrame_range hα hβ, isGaborSetFrame_range_prod_iff hg hβ hlam]
  simp_rw [show ∀ (x : ℝ) (n m : ℤ), x + (m : ℝ) / β - lam n = x - α * n + (m : ℝ) / β from
    fun x n m ↦ by dsimp only [lam]; ring]
  constructor
  · rintro ⟨A₀, B₀, hA₀, hAB₀, hae⟩
    have hB₀ : 0 < B₀ := hA₀.trans_le hAB₀
    refine ⟨Real.sqrt (β * A₀), Real.sqrt (β * B₀),
      Real.sqrt_pos.mpr (mul_pos hβ hA₀), Real.sqrt_pos.mpr (mul_pos hβ hB₀), ?_⟩
    rwa [Real.sq_sqrt (mul_pos hβ hA₀).le, Real.sq_sqrt (mul_pos hβ hB₀).le]
  · rintro ⟨A, B, hA, hB, hae⟩
    obtain ⟨_, hx₀⟩ := hae.exists
    let v₀ : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    have hv₀ : Summable (fun m : ℤ ↦ ‖v₀ m‖ ^ 2) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp [v₀, Finset.mem_singleton.not.mp hm]
    have hv₀_sum : ∑' m : ℤ, ‖v₀ m‖ ^ 2 = 1 := by
      rw [tsum_eq_single (0 : ℤ) fun m hm ↦ by simp [v₀, hm]]; simp [v₀]
    obtain ⟨_, _, hlow₀, hup₀⟩ := hx₀ v₀ hv₀
    simp only [hv₀_sum, mul_one] at hlow₀ hup₀
    refine ⟨A ^ 2 / β, B ^ 2 / β, div_pos (sq_pos_of_pos hA) hβ,
      div_le_div_of_nonneg_right (hlow₀.trans hup₀) hβ.le, ?_⟩
    simpa only [mul_div_cancel₀ _ hβ.ne'] using hae

/-- **Regular Ron--Shen characterization**: for `g ∈ L²(ℝ, ℂ)` and `α, β > 0`, `IsGaborFrame g α β`
holds if and only if there exist `A, B > 0` such that for a.e. `x ∈ ℝ` and every `v ∈ ℓ²(ℤ)`,
the regular pre-Gramian satisfies
`A * ‖v‖ ≤ √(∑' n, ‖∑' m, g (x - α n + m / β) * v m‖²) ≤ B * ‖v‖`. -/
theorem isGaborFrame_iff_ronShen_matrix {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame g α β ↔
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᵐ x : ℝ ∂volume, ∀ v : ℤ → ℂ,
        Summable (fun m : ℤ ↦ ‖v m‖ ^ 2) →
        (∀ n : ℤ, Summable fun m : ℤ ↦ g (x - α * n + (m : ℝ) / β) * v m) ∧
        Summable (fun n : ℤ ↦ ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ∧
        A * Real.sqrt (∑' m : ℤ, ‖v m‖ ^ 2) ≤
          Real.sqrt (∑' n : ℤ, ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ∧
        Real.sqrt (∑' n : ℤ, ‖∑' m : ℤ, g (x - α * n + (m : ℝ) / β) * v m‖ ^ 2) ≤
          B * Real.sqrt (∑' m : ℤ, ‖v m‖ ^ 2) := by
  rw [isGaborFrame_iff_ronShen_matrix_sq hg hα hβ]
  refine exists₂_congr fun A B ↦ and_congr_right fun hA ↦ and_congr_right fun hB ↦
    eventually_congr (.of_forall fun x ↦ forall₂_congr fun v _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  have hsq_iff : ∀ {C a b : ℝ}, 0 < C → 0 ≤ a → 0 ≤ b →
      (C ^ 2 * a ≤ b ↔ C * Real.sqrt a ≤ Real.sqrt b) ∧
      (b ≤ C ^ 2 * a ↔ Real.sqrt b ≤ C * Real.sqrt a) := fun {C a b} hC ha hb ↦ by
    have hmul : C ^ 2 * a = (C * Real.sqrt a) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
    rw [hmul]
    exact ⟨⟨fun h ↦ by simpa [Real.sqrt_sq (mul_nonneg hC.le (Real.sqrt_nonneg a))] using
        Real.sqrt_le_sqrt h,
      fun h ↦ by simpa [Real.sq_sqrt hb] using pow_le_pow_left₀ (by positivity) h 2⟩,
      ⟨fun h ↦ by simpa [Real.sqrt_sq (mul_nonneg hC.le (Real.sqrt_nonneg a))] using
        Real.sqrt_le_sqrt h,
      fun h ↦ by simpa [Real.sq_sqrt hb] using pow_le_pow_left₀ (Real.sqrt_nonneg b) h 2⟩⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hsq_iff hA (tsum_nonneg fun _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _)).1.mp h1,
    (hsq_iff hB (tsum_nonneg fun _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _)).2.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(hsq_iff hA (tsum_nonneg fun _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _)).1.mpr h1,
    (hsq_iff hB (tsum_nonneg fun _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _)).2.mpr h2⟩⟩

/-! ### Concrete positive and negative witnesses -/

/-- Exact unitary pre-Gramian identity `‖G_x v‖² = ‖v‖²` for `1_{[0, 1/2)}` on
`Λ = (1/2)ℤ` at `β = 2`, `c = 0`. -/
theorem semiIrregularPreGramian_indicator_Ico_half_two_norm_sq (x : ℝ) (v : ℤ → ℂ)
    (hv : Summable (fun n : ℤ ↦ ‖v n‖ ^ 2)) :
    let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))
    let Λ : Set ℝ := Set.range fun k : ℤ ↦ (1 / 2 : ℝ) * k
    (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / 2 - (lam : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * (0 : Λ → ℝ) lam * ((n : ℝ) / 2)) * v n) ∧
    Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g 2 Λ 0 x v lam‖ ^ 2) ∧
    ∑' lam : Λ, ‖semiIrregularPreGramian g 2 Λ 0 x v lam‖ ^ 2 = ∑' n : ℤ, ‖v n‖ ^ 2 := by
  intro g Λ
  let f : ℤ → ℝ := fun k ↦ (1 / 2 : ℝ) * k
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Int.cast_injective (mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)
  let e : ℤ ≃ Λ := Equiv.ofInjective f hf_inj
  have hmem_iff : ∀ (k n : ℤ),
      x + (n : ℝ) / 2 - (e k : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) ↔ n = k - ⌊2 * x⌋ := by
    intro k n; change x + (n : ℝ) / 2 - (1 / 2 : ℝ) * k ∈ Set.Ico (0 : ℝ) (1 / 2) ↔ _
    rw [Set.mem_Ico]; have hfl1 := Int.floor_le (2 * x); have hfl2 := Int.lt_floor_add_one (2 * x)
    constructor
    · intro ⟨_, _⟩
      have hi1 : (-1 : ℤ) < ⌊2 * x⌋ + n - k := by
        exact_mod_cast (show (-1 : ℝ) < ((⌊2 * x⌋ + n - k : ℤ) : ℝ) by push_cast; linarith)
      have hi2 : ⌊2 * x⌋ + n - k < 1 := by
        exact_mod_cast (show ((⌊2 * x⌋ + n - k : ℤ) : ℝ) < 1 by push_cast; linarith)
      omega
    · rintro rfl; push_cast; constructor <;> linarith
  have hterm : ∀ (k n : ℤ),
      g (x + (n : ℝ) / 2 - (e k : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (0 : Λ → ℝ) (e k) * ((n : ℝ) / 2)) * v n =
        if n = k - ⌊2 * x⌋ then v (k - ⌊2 * x⌋) else 0 := fun k n ↦ by
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    by_cases hn : n = k - ⌊2 * x⌋
    · subst hn; simp only [↓reduceIte]; dsimp only [g]
      rw [Set.indicator_of_mem ((hmem_iff k (k - ⌊2 * x⌋)).mpr rfl), one_mul]
    · simp only [hn, ↓reduceIte]; dsimp only [g]
      rw [Set.indicator_of_notMem (mt (hmem_iff k n).mp hn), zero_mul]
  have hrow_k : ∀ k : ℤ, Summable (fun n : ℤ ↦ g (x + (n : ℝ) / 2 - (e k : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * (0 : Λ → ℝ) (e k) * ((n : ℝ) / 2)) * v n) ∧
      semiIrregularPreGramian g 2 Λ 0 x v (e k) = v (k - ⌊2 * x⌋) := fun k ↦ by
    refine ⟨(summable_of_ne_finset_zero (s := {k - ⌊2 * x⌋}) fun n hn ↦ by
      simp_all).congr fun n ↦ (hterm k n).symm, ?_⟩
    rw [semiIrregularPreGramian_apply, tsum_congr fun n ↦ by simpa using hterm k n,
      tsum_eq_single (k - ⌊2 * x⌋) fun n hn ↦ by simp [hn]]
    simp only [↓reduceIte]
  refine ⟨fun lam ↦ by simpa [Equiv.apply_symm_apply] using (hrow_k (e.symm lam)).1, ?_, ?_⟩
  · rw [← e.summable_iff]; simp_rw [Function.comp_def, (hrow_k _).2]
    exact (Equiv.subRight ⌊2 * x⌋).summable_iff.mpr hv
  · rw [← e.tsum_eq]; simp_rw [(hrow_k _).2]
    exact (Equiv.subRight ⌊2 * x⌋).tsum_eq (fun n ↦ ‖v n‖ ^ 2)

/-- Positive tight-frame witness: `1_{[0, 1/2)}` generates a tight Gabor frame over `(1/2)ℤ × 2ℤ`
with exact optimal frame bounds `A = B = 1 / 2`. -/
theorem isGaborSetFrameWithBounds_indicator_Ico_half_two :
    IsGaborSetFrameWithBounds
      (Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ)))
      (Set.range fun km : ℤ × ℤ ↦ ((1 / 2 : ℝ) * km.1, (2 : ℝ) * km.2)) (1 / 2) (1 / 2) := by
  let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))
  let Λ : Set ℝ := Set.range fun k : ℤ ↦ (1 / 2 : ℝ) * k
  have hg_mem : MemLp g 2 volume := by
    have heq : g = fun x ↦ Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) (2 * x) := by
      ext x; simp only [g, Set.indicator_apply, Set.mem_Ico]
      by_cases h1 : 0 ≤ x ∧ x < 1 / 2
      · have h2 : 0 ≤ 2 * x ∧ 2 * x < 1 := ⟨by linarith, by linarith⟩
        simp only [h1, h2]
      · have h2 : ¬ (0 ≤ 2 * x ∧ 2 * x < 1) := fun ⟨a, b⟩ ↦ h1 ⟨by linarith, by linarith⟩
        simp only [h1, h2, ↓reduceIte]
    rw [heq]
    exact (memWienerShiftSpace_indicator_Ico.comp_mul_left (by norm_num : (2 : ℝ) ≠ 0)).memLp_two
  have hset : Set.range (fun km : ℤ × ℤ ↦ ((1 / 2 : ℝ) * km.1, (2 : ℝ) * km.2)) =
      semiIrregularSet 2 Λ 0 := by
    rw [semiIrregularSet_zero_eq_prod]; ext ⟨a, b⟩
    simp only [mem_range, Prod.mk.injEq, Prod.exists, mem_prod, Λ]
    exact ⟨fun ⟨k, m, ha, hb⟩ ↦ ⟨⟨k, ha⟩, ⟨m, hb⟩⟩, fun ⟨⟨k, ha⟩, ⟨m, hb⟩⟩ ↦ ⟨k, m, ha, hb⟩⟩
  rw [hset, isGaborSetFrameWithBounds_semiIrregular_iff hg_mem (by norm_num : (0 : ℝ) < 2)
    (Set.countable_range _) 0]
  refine ⟨by norm_num, le_rfl, .of_forall fun x v hv ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := semiIrregularPreGramian_indicator_Ico_half_two_norm_sq x v hv
  refine ⟨h1, h2, ?_, ?_⟩ <;> · rw [h3]; norm_num

/-- Negative non-frame witness: `1_{[0, 1)}` does not generate a Gabor set frame over `2ℤ × ℤ`. -/
theorem not_isGaborSetFrame_indicator_Ico_two_one :
    ¬ IsGaborSetFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
      (Set.range fun km : ℤ × ℤ ↦ ((2 : ℝ) * km.1, (km.2 : ℝ))) := by
  have hset : Set.range (fun km : ℤ × ℤ ↦ ((2 : ℝ) * km.1, (km.2 : ℝ))) =
      Set.range fun km : ℤ × ℤ ↦ ((2 : ℝ) * km.1, (1 : ℝ) * km.2) := by simp only [one_mul]
  rw [hset, ← isGaborFrame_iff_isGaborSetFrame_range (by norm_num : (0 : ℝ) < 2) zero_lt_one]
  exact not_isGaborFrame_indicator_Ico_two_one

end Gabor
