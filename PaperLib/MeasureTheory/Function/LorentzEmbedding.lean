module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Subrepresentation
import PaperLib.MeasureTheory.Function.Basic
import PaperLib.MeasureTheory.Function.IncreasingRearrangement
import PaperLib.MeasureTheory.Function.LorentzDecomposition
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lorentz Embeddings, Schwarz-Symmetrization Equivalence, Interpolation, and Scaling

Reusable Lorentz-space embedding, symmetrization, interpolation, partition, and scaling
infrastructure built over `PaperLib.MeasureTheory.Function.LorentzSpace` and
`PaperLib.MeasureTheory.Function.SymmetricRearrangement`:

1. **Schwarz-symmetrization Lorentz norm identity**: extremal `sSup`/`sInf` characterizations of
   `μ.decreasingRearrangement` and `symmDecreasingRearr`
   (`MeasureTheory.decreasingRearrangement_eq_sSup`,
   `MeasureTheory.decreasingRearrangement_eq_sInf`,
   `MeasureTheory.symmDecreasingRearr_eq_sInf`, `MeasureTheory.symmDecreasingRearr_eq_sSup`,
   `MeasureTheory.symmDecreasingRearr_univ_eq_decreasingRearrangement`), polar integration on
   finite-dimensional real normed spaces (`MeasureTheory.lintegral_fun_norm_addHaar`), and exact
   identification of `eLorentzNorm f p q μ` with the weighted integral of
   `symmDecreasingRearr μ Set.univ (‖f ·‖ₑ)`
   (`MeasureTheory.eLorentzNorm_eq_lintegral_symmDecreasingRearr`).
2. **Garling's finite-measure Lorentz inclusion (`0 < p₁ < p₂ ≤ ∞`)**: explicit embedding constant
   `MeasureTheory.garlingEmbeddingConst` across all exponent regimes (`p₂ = ∞` vs `p₂ < ∞`,
   `q₁ = ∞` vs `q₁ < ∞`, `q₂ = ∞` vs `q₂ < ∞`), dichotomy for `L^{∞, q}` with `0 < q < ∞`
   (`MeasureTheory.eLorentzNorm_top_left_eq_zero_or_top`,
   `MeasureTheory.ae_enorm_eq_zero_of_eLorentzNorm_top_left_lt_top`), and sharp quantitative
   finite-measure inclusion (`MeasureTheory.eLorentzNorm_le_of_primary_lt`,
   `MeasureTheory.MemLorentz.mono_primary`) without atomlessness assumptions.
3. **Restriction monotonicity and secondary-exponent interpolation**: measure and restriction
   monotonicity (`MeasureTheory.eLorentzNorm_mono_measure`,
   `MeasureTheory.eLorentzNorm_restrict_le`, `MeasureTheory.MemLorentz.restrict`), Hölder
   interpolation in the secondary exponent (`MeasureTheory.eLorentzNorm_le_rpow_mul_rpow_of_lt`,
   `MeasureTheory.eLorentzNorm_le_rpow_one_mul_rpow_self`,
   `MeasureTheory.eLorentzNorm_le_rpow_one_mul_eLpNorm_rpow`,
   `MeasureTheory.eLorentzNorm_le_rpow_mul_top_of_lt`).
4. **Countable disjoint-partition subadditivity and superadditivity**: for a countable measurable
   a.e. partition `A`, `eLorentzNorm f p q μ ^ q ≤ ∑' i, eLorentzNorm f p q (μ.restrict (A i)) ^ q`
   when `0 < q ≤ p < ∞` (`MeasureTheory.eLorentzNorm_rpow_le_tsum_restrict`) and the reverse
   inequality when `0 < p ≤ q < ∞` (`MeasureTheory.tsum_restrict_le_eLorentzNorm_rpow`).
5. **Rescaling/translation isometry and `‖x‖⁻¹ ∈ L^{d, ∞}`**: scale-invariant dilation-translation
   action (`MeasureTheory.eLorentzNorm_comp_sub_smul`,
   `MeasureTheory.eLorentzNorm_mul_comp_sub_smul`, `MeasureTheory.MemLorentz.comp_sub_smul`), exact
   weak-`L^d` evaluation (`MeasureTheory.eLorentzNorm_inv_norm_top`,
   `MeasureTheory.memLorentz_inv_norm_top`), and concrete Euclidean witnesses.

## Main declarations

* `MeasureTheory.decreasingRearrangement_eq_sSup`, `MeasureTheory.decreasingRearrangement_eq_sInf`,
  `MeasureTheory.symmDecreasingRearr_eq_sInf`, `MeasureTheory.symmDecreasingRearr_eq_sSup`,
  `MeasureTheory.symmDecreasingRearr_univ_eq_decreasingRearrangement`,
  `MeasureTheory.lintegral_fun_norm_addHaar`,
  `MeasureTheory.eLorentzNorm_eq_lintegral_symmDecreasingRearr`.
* `MeasureTheory.garlingEmbeddingConst`, `MeasureTheory.garlingEmbeddingConst_def`,
  `MeasureTheory.garlingEmbeddingConst_top_top`, `MeasureTheory.garlingEmbeddingConst_pos`,
  `MeasureTheory.garlingEmbeddingConst_lt_top`,
  `MeasureTheory.eLorentzNorm_top_left_eq_zero_or_top`,
  `MeasureTheory.ae_enorm_eq_zero_of_eLorentzNorm_top_left_lt_top`,
  `MeasureTheory.eLorentzNorm_le_of_primary_lt`, `MeasureTheory.MemLorentz.mono_primary`.
* `MeasureTheory.eLorentzNorm_mono_measure`, `MeasureTheory.eLorentzNorm_restrict_le`,
  `MeasureTheory.MemLorentz.restrict`, `MeasureTheory.eLorentzNorm_le_rpow_mul_rpow_of_lt`,
  `MeasureTheory.eLorentzNorm_le_rpow_one_mul_rpow_self`,
  `MeasureTheory.eLorentzNorm_le_rpow_one_mul_eLpNorm_rpow`,
  `MeasureTheory.eLorentzNorm_le_rpow_mul_top_of_lt`,
  `MeasureTheory.eLorentzNorm_rpow_le_tsum_restrict`,
  `MeasureTheory.tsum_restrict_le_eLorentzNorm_rpow`.
* `MeasureTheory.eLorentzNorm_comp_sub_smul`, `MeasureTheory.eLorentzNorm_mul_comp_sub_smul`,
  `MeasureTheory.MemLorentz.comp_sub_smul`, `MeasureTheory.eLorentzNorm_inv_norm_top`,
  `MeasureTheory.memLorentz_inv_norm_top`, `MeasureTheory.eLorentzNorm_inv_norm_euclidean3`,
  `MeasureTheory.exists_garling_embedding_witness`.

## References

* Lin Zhao, *Cocompact imbedding theorem for functions of bounded variation into Lorentz
  spaces*, arXiv:2112.02327 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Metric Module Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Schwarz-Symmetrization Lorentz Norm Identity -/

section SchwarzEquivalence

/-- Extremal `sSup` characterization of `μ.decreasingRearrangement (‖f ·‖ₑ) t` over strictly
positive thresholds `lam > 0`. -/
theorem decreasingRearrangement_eq_sSup {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (f : α → E) (t : ℝ) :
    μ.decreasingRearrangement (‖f ·‖ₑ) t =
      sSup {lam : ℝ≥0∞ | 0 < lam ∧ ENNReal.ofReal t < μ {x | lam < ‖f x‖ₑ}} := by
  refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_) (sSup_le fun lam ⟨_, hlam⟩ ↦ ?_)
  · obtain ⟨d, hcd, hd⟩ := exists_between hc
    exact hcd.trans_le (le_sSup ⟨zero_le.trans_lt hcd, μ.lt_decreasingRearrangement_iff.1 hd⟩)
  · exact (μ.lt_decreasingRearrangement_iff.2 hlam).le

/-- Extremal `sInf` characterization of `μ.decreasingRearrangement (‖f ·‖ₑ) t` over strictly
positive thresholds `lam > 0`. -/
theorem decreasingRearrangement_eq_sInf {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (f : α → E) (t : ℝ) :
    μ.decreasingRearrangement (‖f ·‖ₑ) t =
      sInf {lam : ℝ≥0∞ | 0 < lam ∧ μ {x | lam < ‖f x‖ₑ} ≤ ENNReal.ofReal t} := by
  refine le_antisymm (le_sInf fun lam ⟨_, hlam⟩ ↦ μ.decreasingRearrangement_le_iff.2 hlam) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hcd, hd⟩ := exists_between hlt
  exact hd.not_ge (sInf_le ⟨zero_le.trans_lt hcd, μ.decreasingRearrangement_le_iff.1 hcd.le⟩)

/-- Extremal `sInf` characterization of the whole-space Schwarz rearrangement
`symmDecreasingRearr μ Set.univ (‖f ·‖ₑ) x` over strictly positive thresholds `lam > 0`. -/
theorem symmDecreasingRearr_eq_sInf {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [ENorm F] (μ : Measure E) (f : E → F) (x : E) :
    symmDecreasingRearr μ univ (‖f ·‖ₑ) x =
      sInf {lam : ℝ≥0∞ | 0 < lam ∧ μ {y | lam < ‖f y‖ₑ} ≤ μ (ball (0 : E) ‖x‖)} := by
  refine le_antisymm (le_sInf fun lam ⟨_, hlam⟩ ↦ le_of_not_gt fun hlt ↦ ?_) ?_
  · exact hlam.not_gt (by simpa only [inter_univ] using (lt_symmDecreasingRearr_iff μ univ).1 hlt)
  · by_contra hlt
    push Not at hlt
    obtain ⟨d, hcd, hd⟩ := exists_between hlt
    have hdm : μ {y | d < ‖f y‖ₑ} ≤ μ (ball (0 : E) ‖x‖) := by
      by_contra hgt
      push Not at hgt
      exact hcd.not_gt
        ((lt_symmDecreasingRearr_iff μ univ).2 (by simpa only [inter_univ] using hgt))
    exact hd.not_ge (sInf_le ⟨zero_le.trans_lt hcd, hdm⟩)

/-- Extremal `sSup` characterization of `symmDecreasingRearr μ Set.univ (‖f ·‖ₑ) x` over strictly
positive thresholds `lam > 0`. -/
theorem symmDecreasingRearr_eq_sSup {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [ENorm F] (μ : Measure E) (f : E → F) (x : E) :
    symmDecreasingRearr μ univ (‖f ·‖ₑ) x =
      sSup {lam : ℝ≥0∞ | 0 < lam ∧ μ (ball (0 : E) ‖x‖) < μ {y | lam < ‖f y‖ₑ}} := by
  refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_) (sSup_le fun lam ⟨_, hlam⟩ ↦ ?_)
  · obtain ⟨d, hcd, hd⟩ := exists_between hc
    have hdm : μ (ball (0 : E) ‖x‖) < μ {y | d < ‖f y‖ₑ} := by
      simpa only [inter_univ] using (lt_symmDecreasingRearr_iff μ univ).1 hd
    exact hcd.trans_le (le_sSup ⟨zero_le.trans_lt hcd, hdm⟩)
  · exact ((lt_symmDecreasingRearr_iff μ univ).2 (by simpa only [inter_univ] using hlam)).le

/-- Pointwise radial-volume identification between whole-space `symmDecreasingRearr` and
`μ.decreasingRearrangement` for an additive Haar measure on a finite-dimensional real normed
space. -/
theorem symmDecreasingRearr_univ_eq_decreasingRearrangement {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (x : E) :
    symmDecreasingRearr μ univ (‖f ·‖ₑ) x =
      μ.decreasingRearrangement (‖f ·‖ₑ) (μ (ball (0 : E) ‖x‖)).toReal := by
  simpa only [Measure.restrict_univ] using
    μ.symmDecreasingRearr_eq_decreasingRearrangement nullMeasurableSet_univ (‖f ·‖ₑ)
      measure_ball_lt_top.ne

/-- Generalized polar lower integral (`∫⁻`) of a radial function `x ↦ g ‖x‖` against an additive
Haar measure `μ` on a nontrivial finite-dimensional real normed space `E`. -/
theorem lintegral_fun_norm_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E, g ‖x‖ ∂μ =
      (finrank ℝ E : ℝ≥0∞) * μ (ball (0 : E) 1) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g r := by
  have _ : NullSingletonClass μ := ⟨measure_singleton⟩
  have h1 : ∫⁻ x : E, g ‖x‖ ∂μ =
      ∫⁻ x : ({(0 : E)}ᶜ : Set E), g ‖x.val‖ ∂(μ.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x ↦ g ‖x‖,
      restrict_compl_singleton]
  have h2 : ∫⁻ x : ({(0 : E)}ᶜ : Set E), g ‖x.val‖ ∂(μ.comap Subtype.val) =
      ∫⁻ p, g p.2.val ∂(μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) := by
    have hmp := μ.measurePreserving_homeomorphUnitSphereProd
    simpa [Function.comp_def] using
      hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) (fun p ↦ g p.2.val)
  have h3 : ∫⁻ p, g p.2.val ∂(μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) =
      μ.toSphere univ * ∫⁻ r : Ioi (0 : ℝ), g r.val ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) := by
    rw [lintegral_prod (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g p.2.val)
      (hg.comp (measurable_subtypeVal.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const, mul_comm]
  have h4 : ∫⁻ r : Ioi (0 : ℝ), g r.val ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g r := by
    rw [Measure.volumeIoiPow,
      lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume)
        (f := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (finrank ℝ E - 1)))
        (g := fun r : Ioi (0 : ℝ) ↦ g r.val)
        (ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const _))
        (hg.comp measurable_subtypeVal)]
    simp only [Pi.mul_apply]
    exact lintegral_subtype_comap measurableSet_Ioi
      fun r ↦ ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g r
  rw [h1, h2, h3, h4, μ.toSphere_apply_univ]

/-- **Schwarz-symmetrization Lorentz norm identity.** On a nontrivial finite-dimensional real normed
space `E` equipped with an additive Haar measure `μ`, for `0 < p < ∞` and `0 < q < ∞`,
`eLorentzNorm f p q μ` equals
`μ (ball 0 1) ^ ((p⁻¹).toReal - (q⁻¹).toReal) *`
`(∫⁻ x, (‖x‖ₑ ^ (d / p) * f♯ x) ^ q * (‖x‖ₑ ^ d)⁻¹ ∂μ) ^ (1 / q)`. -/
theorem eLorentzNorm_eq_lintegral_symmDecreasingRearr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [ENorm F] (f : E → F)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    eLorentzNorm f p q μ =
      μ (ball (0 : E) 1) ^ ((p⁻¹).toReal - (q⁻¹).toReal) *
        (∫⁻ x : E,
          (‖x‖ₑ ^ ((finrank ℝ E : ℝ) / p.toReal) *
            symmDecreasingRearr μ univ (‖f ·‖ₑ) x) ^ q.toReal *
          (‖x‖ₑ ^ (finrank ℝ E : ℝ))⁻¹ ∂μ) ^ (q⁻¹).toReal := by
  let d : ℕ := finrank ℝ E
  have hd_pos : 0 < d := finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  let ω : ℝ≥0∞ := μ (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωtop : ω ≠ ∞ := measure_ball_lt_top.ne
  let ωR : ℝ := ω.toReal
  have hωR_pos : 0 < ωR := ENNReal.toReal_pos hω0 hωtop
  have hω_eq : ENNReal.ofReal ωR = ω := ENNReal.ofReal_toReal hωtop
  let G : ℝ → ℝ≥0∞ := fun r ↦
    (ENNReal.ofReal r ^ ((d : ℝ) / p.toReal) *
      μ.decreasingRearrangement (‖f ·‖ₑ) (ωR * r ^ d)) ^ q.toReal *
      (ENNReal.ofReal r ^ (d : ℝ))⁻¹
  have hG_meas : Measurable G :=
    ((((ENNReal.measurable_ofReal.pow_const _).mul
      ((μ.measurable_decreasingRearrangement _).comp
        (measurable_const.mul (measurable_id.pow_const d)))).pow_const _).mul
      ((ENNReal.measurable_ofReal.pow_const _).inv))
  have hrhs_eq : ∫⁻ x : E,
      (‖x‖ₑ ^ ((d : ℝ) / p.toReal) * symmDecreasingRearr μ univ (‖f ·‖ₑ) x) ^ q.toReal *
        (‖x‖ₑ ^ (d : ℝ))⁻¹ ∂μ =
      (d : ℝ≥0∞) * ω * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * G r := by
    have hcongr : (fun x : E ↦
        (‖x‖ₑ ^ ((d : ℝ) / p.toReal) * symmDecreasingRearr μ univ (‖f ·‖ₑ) x) ^ q.toReal *
          (‖x‖ₑ ^ (d : ℝ))⁻¹) = fun x : E ↦ G ‖x‖ := by
      ext x
      have hball : (μ (ball (0 : E) ‖x‖)).toReal = ωR * ‖x‖ ^ d := by
        rw [μ.addHaar_ball 0 (norm_nonneg x), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg x) d), mul_comm]
      rw [symmDecreasingRearr_univ_eq_decreasingRearrangement μ f x, hball, ← ofReal_norm]
    rw [hcongr, lintegral_fun_norm_addHaar μ hG_meas]
  let φ : ℝ → ℝ := fun r ↦ ωR * r ^ d
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨r, hr, hrt⟩ ↦ hrt ▸ mul_pos hωR_pos (pow_pos hr d), fun ht ↦ ?_⟩
    refine ⟨(t / ωR) ^ (d : ℝ)⁻¹, Real.rpow_pos_of_pos (div_pos ht hωR_pos) _, ?_⟩
    dsimp only [φ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht hωR_pos).le,
      inv_mul_cancel₀ hd_ne, Real.rpow_one, mul_div_cancel₀ _ hωR_pos.ne']
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (ωR * (d : ℝ) * r ^ (d - 1)) (Ioi (0 : ℝ)) r := fun r _ ↦ by
    simpa only [φ, mul_assoc] using ((hasDerivAt_pow d r).const_mul ωR).hasDerivWithinAt
  have hinj : InjOn φ (Ioi (0 : ℝ)) :=
    StrictMonoOn.injOn fun a ha b _ hab ↦
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.out.le hd_pos.ne') hωR_pos
  let H : ℝ → ℝ≥0∞ := fun t ↦
    (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ q.toReal *
      (ENNReal.ofReal t)⁻¹
  have hH_meas : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)) * H (ωR * r ^ d) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((((((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const d))).pow_const _).mul
          ((μ.measurable_decreasingRearrangement _).comp
            (measurable_const.mul (measurable_id.pow_const d)))).pow_const _).mul
        ((ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.pow_const d))).inv)))
  have hint_sub : ∫⁻ t in Ioi (0 : ℝ), H t =
      (d : ℝ≥0∞) * ω *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * H (ωR * r ^ d) := by
    conv_lhs => rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj H]
    have hcongr : ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (|ωR * (d : ℝ) * r ^ (d - 1)|) * H (ωR * r ^ d) =
        ∫⁻ r in Ioi (0 : ℝ),
          ((d : ℝ≥0∞) * ω) * (ENNReal.ofReal (r ^ (d - 1)) * H (ωR * r ^ d)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [abs_of_pos (by positivity), mul_comm ωR (d : ℝ), mul_assoc (d : ℝ),
        ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_mul hωR_pos.le,
        ENNReal.ofReal_natCast, hω_eq]
      ring
    rw [hcongr, lintegral_const_mul _ hH_meas]
  have hH_eq : ∀ r ∈ Ioi (0 : ℝ),
      H (ωR * r ^ d) = ω ^ (q.toReal * (p⁻¹).toReal - 1) * G r := fun r (hr : 0 < r) ↦ by
    dsimp only [H, G]
    have hof : ENNReal.ofReal (ωR * r ^ d) = ω * ENNReal.ofReal r ^ (d : ℝ) := by
      rw [ENNReal.ofReal_mul hωR_pos.le, hω_eq, ENNReal.ofReal_pow hr.le, ENNReal.rpow_natCast]
    have hpow1 : (ω * ENNReal.ofReal r ^ (d : ℝ)) ^ (p⁻¹).toReal =
        ω ^ (p⁻¹).toReal * ENNReal.ofReal r ^ ((d : ℝ) / p.toReal) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.rpow_mul,
        ENNReal.toReal_inv, div_eq_mul_inv]
    have hinv1 : (ω * ENNReal.ofReal r ^ (d : ℝ))⁻¹ = ω⁻¹ * (ENNReal.ofReal r ^ (d : ℝ))⁻¹ :=
      ENNReal.mul_inv (Or.inl hω0) (Or.inl hωtop)
    have hω_exp : (ω ^ (p⁻¹).toReal) ^ q.toReal * ω⁻¹ = ω ^ (q.toReal * (p⁻¹).toReal - 1) := by
      rw [← ENNReal.rpow_mul, mul_comm (p⁻¹).toReal, ← ENNReal.rpow_neg_one ω,
        ← ENNReal.rpow_add _ _ hω0 hωtop, sub_eq_add_neg]
    rw [hof, hpow1, hinv1, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← hω_exp]
    ring
  have hint_factor : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * H (ωR * r ^ d) =
      ω ^ (q.toReal * (p⁻¹).toReal - 1) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * G r := by
    calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * H (ωR * r ^ d)
        = ∫⁻ r in Ioi (0 : ℝ),
            ω ^ (q.toReal * (p⁻¹).toReal - 1) * (ENNReal.ofReal (r ^ (d - 1)) * G r) :=
          setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hH_eq r hr]; ring
      _ = ω ^ (q.toReal * (p⁻¹).toReal - 1) *
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * G r :=
          lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp
            (measurable_id.pow_const _)).mul hG_meas)
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ]
  change (∫⁻ t in Ioi (0 : ℝ), H t) ^ (q⁻¹).toReal = _
  rw [hint_sub, hint_factor, mul_left_comm ((d : ℝ≥0∞) * ω), ← hrhs_eq,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.rpow_mul]
  congr 2
  simp only [ENNReal.toReal_inv]
  rw [sub_mul, one_mul, mul_assoc, mul_comm p.toReal⁻¹, ← mul_assoc, mul_inv_cancel₀ hq.ne',
    one_mul]

end SchwarzEquivalence

/-! ### Garling's Finite-Measure Lorentz Inclusion (`0 < p₁ < p₂ ≤ ∞`) -/

section GarlingInclusion

/-- Explicit constant in Garling's finite-measure Lorentz inclusion `L^{p₂, q₂}(μ) ⊆ L^{p₁, q₁}(μ)`
for `0 < p₁ < p₂ ≤ ∞` on a measure space of total measure `M = μ Set.univ < ∞`. -/
def garlingEmbeddingConst (p₁ p₂ q₁ q₂ M : ℝ≥0∞) : ℝ≥0∞ :=
  (if q₁ = ∞ then 1
    else ENNReal.ofReal ((q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) ^ (-(q₁⁻¹).toReal))) *
  M ^ ((p₁⁻¹).toReal - (p₂⁻¹).toReal) *
  (if p₂ = ∞ ∨ q₂ = ∞ then 1
    else ENNReal.ofReal ((q₂.toReal / p₂.toReal) ^ (q₂⁻¹).toReal))

/-- Definitional unfolding of `MeasureTheory.garlingEmbeddingConst`. -/
theorem garlingEmbeddingConst_def (p₁ p₂ q₁ q₂ M : ℝ≥0∞) :
    garlingEmbeddingConst p₁ p₂ q₁ q₂ M =
      (if q₁ = ∞ then 1
        else ENNReal.ofReal ((q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) ^ (-(q₁⁻¹).toReal))) *
      M ^ ((p₁⁻¹).toReal - (p₂⁻¹).toReal) *
      (if p₂ = ∞ ∨ q₂ = ∞ then 1
        else ENNReal.ofReal ((q₂.toReal / p₂.toReal) ^ (q₂⁻¹).toReal)) := (rfl)

/-- Evaluation of `MeasureTheory.garlingEmbeddingConst` at `(p₂, q₁, q₂) = (∞, ∞, ∞)`. -/
@[simp, grind =]
theorem garlingEmbeddingConst_top_top (p₁ M : ℝ≥0∞) :
    garlingEmbeddingConst p₁ ∞ ∞ ∞ M = M ^ (p₁⁻¹).toReal := by
  simp [garlingEmbeddingConst]

private lemma sub_inv_toReal_pos {p₁ p₂ : ℝ≥0∞} (hp₁0 : p₁ ≠ 0) (hp₁₂ : p₁ < p₂) :
    0 < (p₁⁻¹).toReal - (p₂⁻¹).toReal := by
  have hp₁top : p₁ ≠ ∞ := hp₁₂.ne_top
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top
  rw [sub_pos, ENNReal.toReal_inv, ENNReal.toReal_inv]
  rcases eq_or_ne p₂ ∞ with rfl | hp₂top
  · simp [inv_pos.2 hp₁_pos]
  · exact inv_strictAnti₀ hp₁_pos (ENNReal.toReal_strict_mono hp₂top hp₁₂)

/-- Strict positivity of `MeasureTheory.garlingEmbeddingConst` for `0 < p₁ < p₂ ≤ ∞`, `0 < q₁, q₂`,
and `0 < M`. -/
theorem garlingEmbeddingConst_pos {p₁ p₂ q₁ q₂ M : ℝ≥0∞} (hp₁0 : p₁ ≠ 0) (hp₁₂ : p₁ < p₂)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hM0 : M ≠ 0) :
    0 < garlingEmbeddingConst p₁ p₂ q₁ q₂ M := by
  have hδ : 0 < (p₁⁻¹).toReal - (p₂⁻¹).toReal := sub_inv_toReal_pos hp₁0 hp₁₂
  have hp₂0 : p₂ ≠ 0 := (pos_iff_ne_zero.2 hp₁0 |>.trans hp₁₂).ne'
  rw [garlingEmbeddingConst_def]
  refine ENNReal.mul_pos (ENNReal.mul_pos ?_ ?_).ne' ?_
  · split_ifs with hq₁top
    · exact one_ne_zero
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
        (mul_pos (ENNReal.toReal_pos hq₁0 hq₁top) hδ) _)).ne'
  · rcases eq_or_ne M ∞ with rfl | hMtop
    · rw [ENNReal.top_rpow_of_pos hδ]; exact ENNReal.top_ne_zero
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hM0) hMtop).ne'
  · split_ifs with h
    · exact one_ne_zero
    · push Not at h
      exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
        (div_pos (ENNReal.toReal_pos hq₂0 h.2) (ENNReal.toReal_pos hp₂0 h.1)) _)).ne'

/-- Finiteness of `MeasureTheory.garlingEmbeddingConst` for `0 < p₁ < p₂ ≤ ∞` and `M ≠ ∞`. -/
theorem garlingEmbeddingConst_lt_top {p₁ p₂ q₁ q₂ M : ℝ≥0∞} (hp₁0 : p₁ ≠ 0) (hp₁₂ : p₁ < p₂)
    (hMtop : M ≠ ∞) : garlingEmbeddingConst p₁ p₂ q₁ q₂ M < ∞ := by
  have hδ : 0 < (p₁⁻¹).toReal - (p₂⁻¹).toReal := sub_inv_toReal_pos hp₁0 hp₁₂
  rw [garlingEmbeddingConst_def]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg hδ.le hMtop)) ?_
  · split_ifs <;> simp [ENNReal.one_lt_top]
  · split_ifs <;> simp [ENNReal.one_lt_top]

/-- Dichotomy for `L^{∞, q}(μ)` when `0 < q < ∞`: `eLorentzNorm f ∞ q μ` is either `0` or `∞`,
equating finite `L^{∞, q}(μ)` norm with `μ`-almost everywhere vanishing. -/
theorem eLorentzNorm_top_left_eq_zero_or_top {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eLorentzNorm f ∞ q μ = 0 ∨ eLorentzNorm f ∞ q μ = ∞ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hqinv : 0 < (q⁻¹).toReal := ENNReal.toReal_inv q ▸ inv_pos.2 hq_pos
  rcases eq_or_ne (essSup (‖f ·‖ₑ) μ) 0 with hess0 | hess0
  · refine Or.inl ?_
    have hrearr0 : μ.decreasingRearrangement (‖f ·‖ₑ) = fun _ ↦ 0 := by
      ext s
      exact le_antisymm ((μ.decreasingRearrangement_le_essSup (‖f ·‖ₑ) s).trans_eq hess0) zero_le
    rw [eLorentzNorm_eq_lintegral_rpow f ENNReal.top_ne_zero hq0 hqtop μ, hrearr0]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul,
      ENNReal.zero_rpow_of_pos hq_pos, zero_mul, lintegral_zero, ENNReal.zero_rpow_of_pos hqinv]
  · refine Or.inr ?_
    obtain ⟨s₀, hs₀_gt, hs₀⟩ :=
      (((tendsto_order.1 (μ.tendsto_decreasingRearrangement_nhdsGT_zero (‖f ·‖ₑ))).1 0
        (pos_iff_ne_zero.2 hess0)).and self_mem_nhdsWithin).exists
    have hc_ne : μ.decreasingRearrangement (‖f ·‖ₑ) s₀ ^ q.toReal ≠ 0 := by
      rcases eq_or_ne (μ.decreasingRearrangement (‖f ·‖ₑ) s₀) ∞ with htop | hntop
      · rw [htop, ENNReal.top_rpow_of_pos hq_pos]; exact ENNReal.top_ne_zero
      · exact (ENNReal.rpow_pos hs₀_gt hntop).ne'
    have hint_top : ∫⁻ s in Ioi (0 : ℝ),
        μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ = ∞ := by
      refine top_le_iff.1 ?_
      calc (∞ : ℝ≥0∞) = ∫⁻ s in Ioo (0 : ℝ) s₀,
              μ.decreasingRearrangement (‖f ·‖ₑ) s₀ ^ q.toReal * (ENNReal.ofReal s)⁻¹ := by
            rw [lintegral_const_mul _ ENNReal.measurable_ofReal.fun_inv,
              lintegral_Ioo_ofReal_inv_eq_top hs₀, ENNReal.mul_top hc_ne]
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) s₀,
              μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
            setLIntegral_mono (((μ.measurable_decreasingRearrangement _).pow_const _).mul
              ENNReal.measurable_ofReal.fun_inv) fun s hs ↦ mul_le_mul_left
              (ENNReal.rpow_le_rpow (μ.antitone_decreasingRearrangement _ hs.2.le) hq_pos.le) _
        _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
    rw [eLorentzNorm_eq_lintegral_rpow f ENNReal.top_ne_zero hq0 hqtop μ]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul, hint_top,
      ENNReal.top_rpow_of_pos hqinv]

/-- If `eLorentzNorm f ∞ q μ < ∞` for `0 < q < ∞`, then `‖f x‖ₑ = 0` for `μ`-almost every `x`. -/
theorem ae_enorm_eq_zero_of_eLorentzNorm_top_left_lt_top {α E : Type*} [MeasurableSpace α] [ENorm E]
    {f : α → E} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) {μ : Measure α}
    (hf : eLorentzNorm f ∞ q μ < ∞) : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have h0 : eLorentzNorm f ∞ q μ = 0 :=
    (eLorentzNorm_top_left_eq_zero_or_top f hq0 hqtop μ).resolve_right hf.ne
  rw [eLorentzNorm_eq_lintegral_rpow f ENNReal.top_ne_zero hq0 hqtop μ] at h0
  have hint0 : ∫⁻ s in Ioi (0 : ℝ),
      μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ = 0 := by
    have hpow := (ENNReal.rpow_eq_zero_iff.1 h0).resolve_right fun ⟨_, hlt⟩ ↦ by
      rw [ENNReal.toReal_inv] at hlt; linarith [inv_pos.2 hq_pos]
    simpa only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul] using hpow.1
  have hrearr0 : ∀ s : ℝ, 0 < s → μ.decreasingRearrangement (‖f ·‖ₑ) s = 0 := fun s hs ↦ by
    have hcle : μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ *
        volume (Ioo (s / 2) s) ≤ 0 := by
      rw [← setLIntegral_const, ← hint0]
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul'
        (ENNReal.rpow_le_rpow (μ.antitone_decreasingRearrangement _ ht.2.le) hq_pos.le)
        (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ht.2.le))).trans
        (lintegral_mono_set fun _ ht ↦ (half_pos hs).trans ht.1)
    rw [Real.volume_Ioo, show s - s / 2 = s / 2 by ring, nonpos_iff_eq_zero, mul_eq_zero] at hcle
    have h1 := hcle.resolve_right (ENNReal.ofReal_pos.2 (half_pos hs)).ne'
    have h2 := (mul_eq_zero.1 h1).resolve_right (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    exact (ENNReal.rpow_eq_zero_iff.1 h2).resolve_right (fun ⟨_, hlt⟩ ↦ by linarith) |>.1
  have hnull : μ {x | (0 : ℝ≥0∞) < ‖f x‖ₑ} = 0 :=
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      rw [zero_add]
      exact (μ.decreasingRearrangement_le_iff.1 (hrearr0 ε (NNReal.coe_pos.2 hε)).le).trans_eq
        ENNReal.ofReal_coe_nnreal) zero_le
  exact (Filter.Eventually.mono (compl_mem_ae_iff.2 hnull) fun _ hx ↦
    nonpos_iff_eq_zero.1 (not_lt.1 hx))

private lemma eLorentzNorm_le_garling_mul_top_right {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p₁ p₂ q₁ : ℝ≥0∞} (hp₁0 : p₁ ≠ 0) (hp₁₂ : p₁ < p₂) (hq₁0 : q₁ ≠ 0)
    {μ : Measure α} (hμ : μ univ ≠ ∞) :
    eLorentzNorm f p₁ q₁ μ ≤
      (if q₁ = ∞ then 1
        else ENNReal.ofReal ((q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) ^ (-(q₁⁻¹).toReal))) *
      (μ univ) ^ ((p₁⁻¹).toReal - (p₂⁻¹).toReal) * eLorentzNorm f p₂ ∞ μ := by
  have hp₁top : p₁ ≠ ∞ := hp₁₂.ne_top
  have hp₂0 : p₂ ≠ 0 := (pos_iff_ne_zero.2 hp₁0 |>.trans hp₁₂).ne'
  have hδ : 0 < (p₁⁻¹).toReal - (p₂⁻¹).toReal := sub_inv_toReal_pos hp₁0 hp₁₂
  rcases eq_or_ne (μ univ) 0 with hμ0 | hμpos
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
    rw [hzero, eLorentzNorm_zero_measure]
    exact zero_le
  let M : ℝ := (μ univ).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hμpos hμ
  have hM_eq : ENNReal.ofReal M = μ univ := ENNReal.ofReal_toReal hμ
  have hrearr0 : ∀ s : ℝ, M ≤ s → μ.decreasingRearrangement (‖f ·‖ₑ) s = 0 := fun s hs ↦
    le_antisymm (μ.decreasingRearrangement_le_iff.2
      ((measure_mono (subset_univ _)).trans (hM_eq.symm.trans_le (ENNReal.ofReal_le_ofReal hs))))
      zero_le
  have hsplit_pow : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal s ^ (p₁⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s ≤
        ENNReal.ofReal s ^ ((p₁⁻¹).toReal - (p₂⁻¹).toReal) * eLorentzNorm f p₂ ∞ μ :=
    fun s hs ↦ by
      have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
      have hexp : (p₁⁻¹).toReal = ((p₁⁻¹).toReal - (p₂⁻¹).toReal) + (p₂⁻¹).toReal := by ring
      conv_lhs => rw [hexp, ENNReal.rpow_add _ _ hs0 ENNReal.ofReal_ne_top, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [eLorentzNorm_top_right f hp₂0 μ]
      exact le_iSup₂_of_le s hs le_rfl
  rcases eq_or_ne q₁ ∞ with rfl | hq₁top
  · simp only [↓reduceIte, one_mul]
    rw [eLorentzNorm_top_right f hp₁0 μ]
    refine iSup₂_le fun s (hs : 0 < s) ↦ ?_
    rcases le_or_gt M s with hMs | hsM
    · simp [hrearr0 s hMs]
    · exact (hsplit_pow s hs).trans (mul_le_mul_left (ENNReal.rpow_le_rpow
        ((ENNReal.ofReal_le_ofReal hsM.le).trans_eq hM_eq) hδ.le) _)
  · have hq₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁top
    have hq₁inv : 0 < (q₁⁻¹).toReal := ENNReal.toReal_inv q₁ ▸ inv_pos.2 hq₁
    simp only [hq₁top, ↓reduceIte]
    rw [eLorentzNorm_eq_lintegral_rpow f hp₁0 hq₁0 hq₁top μ]
    have hIoi : Ioo (0 : ℝ) M ∪ Ici M = Ioi (0 : ℝ) := by
      ext s; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
      exact ⟨fun h ↦ h.elim And.left hM_pos.trans_le,
        fun h ↦ (lt_or_ge s M).imp (fun hsM ↦ ⟨h, hsM⟩) id⟩
    have hzero_Ici : ∫⁻ s in Ici M,
        (ENNReal.ofReal s ^ (p₁⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
          (ENNReal.ofReal s)⁻¹ = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ici fun s (hs : M ≤ s) ↦ by
        rw [hrearr0 s hs, mul_zero, ENNReal.zero_rpow_of_pos hq₁, zero_mul], lintegral_zero]
    have hIoo_le : ∫⁻ s in Ioo (0 : ℝ) M,
        (ENNReal.ofReal s ^ (p₁⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
          (ENNReal.ofReal s)⁻¹ ≤
        eLorentzNorm f p₂ ∞ μ ^ q₁.toReal *
          ENNReal.ofReal (M ^ (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) /
            (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal))) := by
      have hint_pow : ∫⁻ s in Ioo (0 : ℝ) M,
          ENNReal.ofReal (s ^ (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal) - 1)) =
          ENNReal.ofReal (M ^ (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) /
            (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal))) := by
        have hgt : -1 < q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal) - 1 := by
          have := mul_pos hq₁ hδ; linarith
        simpa only [sub_add_cancel] using TauCeti.lintegral_ofReal_rpow_Ioo hgt hM_pos.le
      rw [← hint_pow, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono' measurableSet_Ioo fun s ⟨hs0, _⟩ ↦ ?_
      have hrew : ENNReal.ofReal (s ^ (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal) - 1)) =
          ENNReal.ofReal s ^ (((p₁⁻¹).toReal - (p₂⁻¹).toReal) * q₁.toReal) *
            (ENNReal.ofReal s)⁻¹ := by
        rw [mul_comm q₁.toReal, ← ENNReal.ofReal_inv_of_pos hs0,
          ENNReal.ofReal_rpow_of_pos hs0,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
          ← Real.rpow_neg_one, ← Real.rpow_add hs0, sub_eq_add_neg]
      rw [hrew]
      calc (ENNReal.ofReal s ^ (p₁⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
              (ENNReal.ofReal s)⁻¹
          ≤ (ENNReal.ofReal s ^ ((p₁⁻¹).toReal - (p₂⁻¹).toReal) *
              eLorentzNorm f p₂ ∞ μ) ^ q₁.toReal * (ENNReal.ofReal s)⁻¹ :=
            mul_le_mul' (ENNReal.rpow_le_rpow (hsplit_pow s hs0) hq₁.le) le_rfl
        _ = eLorentzNorm f p₂ ∞ μ ^ q₁.toReal *
              (ENNReal.ofReal s ^ (((p₁⁻¹).toReal - (p₂⁻¹).toReal) * q₁.toReal) *
                (ENNReal.ofReal s)⁻¹) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq₁.le, ← ENNReal.rpow_mul]; ring
    have hint_le : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p₁⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
          (ENNReal.ofReal s)⁻¹ ≤
        eLorentzNorm f p₂ ∞ μ ^ q₁.toReal *
          ENNReal.ofReal (M ^ (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) /
            (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal))) := by
      have hdisj : Disjoint (Ioo (0 : ℝ) M) (Ici M) :=
        disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2
      rw [← hIoi, lintegral_union measurableSet_Ici hdisj, hzero_Ici, add_zero]
      exact hIoo_le
    refine (ENNReal.rpow_le_rpow hint_le hq₁inv.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₁inv.le, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv, mul_inv_cancel₀ hq₁.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos hM_pos _) (mul_pos hq₁ hδ)),
      div_eq_inv_mul, Real.mul_rpow (inv_nonneg.2 (mul_pos hq₁ hδ).le)
        (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hM_pos.le,
      show (q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) * q₁.toReal⁻¹ =
        (p₁⁻¹).toReal - (p₂⁻¹).toReal by field_simp [hq₁.ne'],
      Real.inv_rpow (mul_pos hq₁ hδ).le, ← Real.rpow_neg (mul_pos hq₁ hδ).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hq₁ hδ).le _),
      ← ENNReal.ofReal_rpow_of_pos hM_pos, hM_eq, ← ENNReal.toReal_inv q₁, mul_comm]

/-- **Garling's finite-measure Lorentz inclusion (`0 < p₁ < p₂ ≤ ∞`).** For any finite measure `μ`
(`μ Set.univ ≠ ∞`), `0 < p₁ < p₂ ≤ ∞`, `0 < q₁, q₂ ≤ ∞`, and every function `f : α → E`,
`eLorentzNorm f p₁ q₁ μ ≤ garlingEmbeddingConst p₁ p₂ q₁ q₂ (μ Set.univ) * eLorentzNorm f p₂ q₂ μ`.
No atomlessness or measurability hypothesis is required. -/
theorem eLorentzNorm_le_of_primary_lt {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p₁ p₂ q₁ q₂ : ℝ≥0∞} (hp₁0 : p₁ ≠ 0) (hp₁₂ : p₁ < p₂)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) {μ : Measure α} (hμ : μ univ ≠ ∞) :
    eLorentzNorm f p₁ q₁ μ ≤
      garlingEmbeddingConst p₁ p₂ q₁ q₂ (μ univ) * eLorentzNorm f p₂ q₂ μ := by
  have hp₂0 : p₂ ≠ 0 := (pos_iff_ne_zero.2 hp₁0 |>.trans hp₁₂).ne'
  rcases eq_or_ne p₂ ∞ with rfl | hp₂top
  · rcases eq_or_ne q₂ ∞ with rfl | hq₂top
    · simpa [garlingEmbeddingConst_def] using
        eLorentzNorm_le_garling_mul_top_right f hp₁0 hp₁₂ hq₁0 hμ
    · rcases eLorentzNorm_top_left_eq_zero_or_top f hq₂0 hq₂top μ with h0 | htop
      · have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 :=
          ae_enorm_eq_zero_of_eLorentzNorm_top_left_lt_top hq₂0 hq₂top (h0 ▸ ENNReal.zero_lt_top)
        have hnull : μ {x | (0 : ℝ≥0∞) < ‖f x‖ₑ} = 0 :=
          measure_mono_null (fun x (hx : x ∈ {x | (0 : ℝ≥0∞) < ‖f x‖ₑ}) ↦
            (pos_iff_ne_zero.1 hx : ‖f x‖ₑ ≠ 0)) (ae_iff.1 hae)
        have hrearr0 : μ.decreasingRearrangement (‖f ·‖ₑ) = fun _ ↦ 0 := by
          ext s
          exact le_antisymm (μ.decreasingRearrangement_le_iff.2 (hnull.le.trans zero_le)) zero_le
        have hnorm0 : eLorentzNorm f p₁ q₁ μ = 0 := by
          rw [eLorentzNorm_def, ← lorentzRearrFunctional_def, hrearr0, lorentzRearrFunctional_zero]
        rw [hnorm0]; exact zero_le
      · rcases eq_or_ne (μ univ) 0 with hμ0 | hμpos
        · have hzero : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
          rw [hzero, eLorentzNorm_zero_measure]; exact zero_le
        · rw [htop, ENNReal.mul_top
            (garlingEmbeddingConst_pos hp₁0 hp₁₂ hq₁0 hq₂0 hμpos).ne']
          exact le_top
  · have h1 := eLorentzNorm_le_garling_mul_top_right f hp₁0 hp₁₂ hq₁0 hμ
    have h2 := eLorentzNorm_le_of_exponent_le f hp₂0 hp₂top hq₂0 le_top μ
    rcases eq_or_ne q₂ ∞ with rfl | hq₂top
    · simpa only [garlingEmbeddingConst_def, or_true, ↓reduceIte, mul_one] using h1
    · have h3 : garlingEmbeddingConst p₁ p₂ q₁ q₂ (μ univ) =
          ((if q₁ = ∞ then 1 else ENNReal.ofReal
            ((q₁.toReal * ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) ^ (-(q₁⁻¹).toReal))) *
          (μ univ) ^ ((p₁⁻¹).toReal - (p₂⁻¹).toReal)) *
          ENNReal.ofReal ((q₂.toReal / p₂.toReal) ^ ((q₂⁻¹).toReal - ((∞ : ℝ≥0∞)⁻¹).toReal)) := by
        simp [garlingEmbeddingConst_def, hp₂top, hq₂top]
      rw [h3, mul_assoc]
      exact h1.trans (mul_le_mul_right h2 _)

/-- **Garling's finite-measure Lorentz membership inclusion (`0 < p₁ < p₂ ≤ ∞`).** On any finite
measure space (`μ Set.univ ≠ ∞`), `MemLorentz f p₂ q₂ μ` implies `MemLorentz f p₁ q₁ μ` for all
`0 < p₁ < p₂ ≤ ∞` and `0 < q₁, q₂ ≤ ∞`. -/
theorem MemLorentz.mono_primary {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ENorm E]
    {μ : Measure α} (hμ : μ univ ≠ ∞) {f : α → E} {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    (hf : MemLorentz f p₂ q₂ μ) (hp₁0 : p₁ ≠ 0) (hp₁₂ : p₁ < p₂)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) : MemLorentz f p₁ q₁ μ :=
  memLorentz_iff.2 ⟨(memLorentz_iff.1 hf).1,
    (eLorentzNorm_le_of_primary_lt f hp₁0 hp₁₂ hq₁0 hq₂0 hμ).trans_lt
      (ENNReal.mul_lt_top (garlingEmbeddingConst_lt_top hp₁0 hp₁₂ hμ) (memLorentz_iff.1 hf).2)⟩

end GarlingInclusion

/-! ### Restriction Monotonicity, Secondary Interpolation, and Disjoint Partitions -/

section InterpolationAndPartition

/-- Monotonicity of `MeasureTheory.eLorentzNorm` with respect to the underlying measure
(`ν ≤ μ`). -/
theorem eLorentzNorm_mono_measure {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) {ν μ : Measure α} (hνμ : ν ≤ μ) :
    eLorentzNorm f p q ν ≤ eLorentzNorm f p q μ := by
  have hrearr : ∀ s : ℝ, ν.decreasingRearrangement (‖f ·‖ₑ) s ≤
      μ.decreasingRearrangement (‖f ·‖ₑ) s := fun s ↦ le_of_forall_lt fun c hc ↦
    μ.lt_decreasingRearrangement_iff.2 ((ν.lt_decreasingRearrangement_iff.1 hc).trans_le (hνμ _))
  rw [eLorentzNorm_def, eLorentzNorm_def,
    ← lorentzRearrFunctional_def, ← lorentzRearrFunctional_def]
  exact lorentzRearrFunctional_mono hrearr p q

/-- Monotonicity of `MeasureTheory.eLorentzNorm` under measure restriction:
`eLorentzNorm f p q (μ.restrict s) ≤ eLorentzNorm f p q μ`. -/
theorem eLorentzNorm_restrict_le {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) (s : Set α) :
    eLorentzNorm f p q (μ.restrict s) ≤ eLorentzNorm f p q μ :=
  eLorentzNorm_mono_measure f p q Measure.restrict_le_self

/-- Membership in `L^{p,q}(μ)` is preserved under restriction to any subset `s : Set α`. -/
theorem MemLorentz.restrict {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ENorm E]
    {f : α → E} {p q : ℝ≥0∞} {μ : Measure α} (hf : MemLorentz f p q μ) (s : Set α) :
    MemLorentz f p q (μ.restrict s) :=
  memLorentz_iff.2 ⟨(memLorentz_iff.1 hf).1.mono_measure Measure.restrict_le_self,
    (eLorentzNorm_restrict_le f p q μ s).trans_lt (memLorentz_iff.1 hf).2⟩

/-- **Secondary-exponent Hölder interpolation for Lorentz functionals.** For `p ≠ 0` and
`0 < q₀ < q < q₂ < ∞`, letting `θ = (q₀⁻¹ - q⁻¹) / (q₀⁻¹ - q₂⁻¹) ∈ (0, 1)`,
`eLorentzNorm f p q μ ≤ eLorentzNorm f p q₀ μ ^ (1 - θ) * eLorentzNorm f p q₂ μ ^ θ`. -/
theorem eLorentzNorm_le_rpow_mul_rpow_of_lt {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p q₀ q q₂ : ℝ≥0∞} (hp0 : p ≠ 0) (hq₀0 : q₀ ≠ 0) (hq₀q : q₀ < q)
    (hqq₂ : q < q₂) (hq₂top : q₂ ≠ ∞) (μ : Measure α) :
    let θ := (q₀.toReal⁻¹ - q.toReal⁻¹) / (q₀.toReal⁻¹ - q₂.toReal⁻¹)
    eLorentzNorm f p q μ ≤ eLorentzNorm f p q₀ μ ^ (1 - θ) * eLorentzNorm f p q₂ μ ^ θ := by
  intro θ
  have hqtop : q ≠ ∞ := hqq₂.ne_top
  have hq₀top : q₀ ≠ ∞ := (hq₀q.trans hqq₂).ne_top
  have hq0 : q ≠ 0 := (pos_iff_ne_zero.2 hq₀0 |>.trans hq₀q).ne'
  have hq₂0 : q₂ ≠ 0 := (pos_iff_ne_zero.2 hq0 |>.trans hqq₂).ne'
  have hr₀ : 0 < q₀.toReal := ENNReal.toReal_pos hq₀0 hq₀top
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hr₂ : 0 < q₂.toReal := ENNReal.toReal_pos hq₂0 hq₂top
  have hr₀r : q₀.toReal < q.toReal := ENNReal.toReal_strict_mono hqtop hq₀q
  have hrr₂ : q.toReal < q₂.toReal := ENNReal.toReal_strict_mono hq₂top hqq₂
  have hinv_r₀r : q.toReal⁻¹ < q₀.toReal⁻¹ := inv_strictAnti₀ hr₀ hr₀r
  have hinv_rr₂ : q₂.toReal⁻¹ < q.toReal⁻¹ := inv_strictAnti₀ hr hrr₂
  have hden : 0 < q₀.toReal⁻¹ - q₂.toReal⁻¹ := sub_pos.2 (hinv_rr₂.trans hinv_r₀r)
  have hθ_pos : 0 < θ := div_pos (sub_pos.2 hinv_r₀r) hden
  have h1θ_eq : 1 - θ = (q.toReal⁻¹ - q₂.toReal⁻¹) / (q₀.toReal⁻¹ - q₂.toReal⁻¹) := by
    dsimp only [θ]; rw [one_sub_div hden.ne']; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos (sub_pos.2 hinv_rr₂) hden
  have hinv_sum : (1 - θ) / q₀.toReal + θ / q₂.toReal = q.toReal⁻¹ := by
    rw [h1θ_eq]; dsimp only [θ]
    have hr₀₂_ne : q₂.toReal - q₀.toReal ≠ 0 := (sub_pos.2 (hr₀r.trans hrr₂)).ne'
    field_simp [hden.ne', hr₀.ne', hr.ne', hr₂.ne', hr₀₂_ne]; ring
  let a : ℝ := q₀.toReal / ((1 - θ) * q.toReal)
  let b : ℝ := q₂.toReal / (θ * q.toReal)
  have hab_inv : a⁻¹ + b⁻¹ = 1 := by
    dsimp only [a, b]
    rw [inv_div, inv_div, div_eq_mul_inv ((1 - θ) * q.toReal),
      div_eq_mul_inv (θ * q.toReal),
      show (1 - θ) * q.toReal * q₀.toReal⁻¹ + θ * q.toReal * q₂.toReal⁻¹ =
        q.toReal * ((1 - θ) / q₀.toReal + θ / q₂.toReal) by ring,
      hinv_sum, mul_inv_cancel₀ hr.ne']
  have ha_gt1 : 1 < a := by
    have hb_pos : 0 < b⁻¹ := by
      dsimp only [b]; rw [inv_div]; exact div_pos (mul_pos hθ_pos hr) hr₂
    have ha_pos : 0 < a⁻¹ := by
      dsimp only [a]; rw [inv_div]; exact div_pos (mul_pos h1θ_pos hr) hr₀
    have ha_lt1 : a⁻¹ < 1 := by rw [← hab_inv]; linarith
    simpa only [inv_inv] using (one_lt_inv₀ ha_pos).2 ha_lt1
  have hconj : a.HolderConjugate b := Real.holderConjugate_iff.2 ⟨ha_gt1, hab_inv⟩
  let H : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s
  have hH_meas : Measurable H :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
  have hsplit : ∫⁻ s, H s ^ q.toReal ∂TauCeti.multHaar =
      ∫⁻ s, ((fun s ↦ H s ^ ((1 - θ) * q.toReal)) * (fun s ↦ H s ^ (θ * q.toReal))) s
        ∂TauCeti.multHaar := by
    refine lintegral_congr fun s ↦ ?_
    simp only [Pi.mul_apply,
      ← ENNReal.rpow_add_of_nonneg _ _ (mul_pos h1θ_pos hr).le (mul_pos hθ_pos hr).le,
      ← add_mul, sub_add_cancel, one_mul]
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq TauCeti.multHaar hconj
    (hH_meas.pow_const ((1 - θ) * q.toReal)).aemeasurable
    (hH_meas.pow_const (θ * q.toReal)).aemeasurable
  simp only [← ENNReal.rpow_mul, show (1 - θ) * q.toReal * a = q₀.toReal by
    dsimp only [a]; field_simp [(mul_pos h1θ_pos hr).ne'],
    show θ * q.toReal * b = q₂.toReal by
      dsimp only [b]; field_simp [(mul_pos hθ_pos hr).ne']] at hhol
  rw [← hsplit, lintegral_multHaar_eq (fun s ↦ H s ^ q.toReal) (hH_meas.pow_const _),
    lintegral_multHaar_eq (fun s ↦ H s ^ q₀.toReal) (hH_meas.pow_const _),
    lintegral_multHaar_eq (fun s ↦ H s ^ q₂.toReal) (hH_meas.pow_const _)] at hhol
  have hrpow := ENNReal.rpow_le_rpow hhol (inv_nonneg.2 hr.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hrpow
  have hq0_exp : (1 / a) * q.toReal⁻¹ = (q₀⁻¹).toReal * (1 - θ) := by
    dsimp only [a]; rw [ENNReal.toReal_inv]; field_simp [hr₀.ne', hr.ne']
  have hq2_exp : (1 / b) * q.toReal⁻¹ = (q₂⁻¹).toReal * θ := by
    dsimp only [b]; rw [ENNReal.toReal_inv]; field_simp [hr₂.ne', hr.ne']
  rw [hq0_exp, hq2_exp, ENNReal.rpow_mul, ENNReal.rpow_mul] at hrpow
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ,
    eLorentzNorm_eq_lintegral_rpow f hp0 hq₀0 hq₀top μ,
    eLorentzNorm_eq_lintegral_rpow f hp0 hq₂0 hq₂top μ, ENNReal.toReal_inv q]
  exact hrpow

/-- **Secondary-exponent interpolation between `L^{p, 1}` and `L^{p, p}`** (`1 < q < p < ∞`). -/
theorem eLorentzNorm_le_rpow_one_mul_rpow_self {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p q : ℝ≥0∞} (hq1 : 1 < q) (hqp : q < p) (hptop : p ≠ ∞) (μ : Measure α) :
    let θ := (1 - q.toReal⁻¹) / (1 - p.toReal⁻¹)
    eLorentzNorm f p q μ ≤ eLorentzNorm f p 1 μ ^ (1 - θ) * eLorentzNorm f p p μ ^ θ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans (hq1.trans hqp)).ne'
  simpa only [ENNReal.toReal_one, inv_one] using
    eLorentzNorm_le_rpow_mul_rpow_of_lt f hp0 one_ne_zero hq1 hqp hptop μ

/-- **Secondary-exponent interpolation between `L^{p, 1}` and `L^p`** (`1 < q < p < ∞`) for
almost everywhere strongly measurable functions. -/
theorem eLorentzNorm_le_rpow_one_mul_eLpNorm_rpow {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ContinuousENorm E] {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) {p q : ℝ≥0∞} (hq1 : 1 < q) (hqp : q < p) (hptop : p ≠ ∞) :
    let θ := (1 - q.toReal⁻¹) / (1 - p.toReal⁻¹)
    eLorentzNorm f p q μ ≤ eLorentzNorm f p 1 μ ^ (1 - θ) * eLpNorm f p μ ^ θ := by
  simpa only [eLorentzNorm_same_eq_eLpNorm hf p] using
    eLorentzNorm_le_rpow_one_mul_rpow_self f hq1 hqp hptop μ

/-- **Endpoint secondary-exponent interpolation (`0 < q₀ < q < ∞`) against `L^{p, ∞}`.** -/
theorem eLorentzNorm_le_rpow_mul_top_of_lt {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p q₀ q : ℝ≥0∞} (hp0 : p ≠ 0) (hq₀0 : q₀ ≠ 0) (hq₀q : q₀ < q) (hqtop : q ≠ ∞)
    (μ : Measure α) :
    let θ := 1 - q₀.toReal / q.toReal
    eLorentzNorm f p q μ ≤ eLorentzNorm f p q₀ μ ^ (1 - θ) * eLorentzNorm f p ∞ μ ^ θ := by
  intro θ
  have hq0 : q ≠ 0 := (pos_iff_ne_zero.2 hq₀0 |>.trans hq₀q).ne'
  have hq₀top : q₀ ≠ ∞ := (hq₀q.trans (lt_top_iff_ne_top.2 hqtop)).ne
  have hr₀ : 0 < q₀.toReal := ENNReal.toReal_pos hq₀0 hq₀top
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hrr₀ : q₀.toReal < q.toReal := ENNReal.toReal_strict_mono hqtop hq₀q
  have hsub : 0 ≤ q.toReal - q₀.toReal := sub_nonneg.2 hrr₀.le
  have h1θ : 1 - θ = q₀.toReal / q.toReal := by dsimp only [θ]; ring
  let I₀ : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ),
    (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₀.toReal *
      (ENNReal.ofReal s)⁻¹
  have hmeas : Measurable fun s : ℝ ↦
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₀.toReal *
        (ENNReal.ofReal s)⁻¹ :=
    (((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).pow_const _).mul ENNReal.measurable_ofReal.fun_inv
  have hint_le : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹ ≤
      eLorentzNorm f p ∞ μ ^ (q.toReal - q₀.toReal) * I₀ := by
    rw [← lintegral_const_mul _ hmeas]
    refine setLIntegral_mono (hmeas.const_mul _) fun s (hs : 0 < s) ↦ ?_
    have huM : ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s ≤
        eLorentzNorm f p ∞ μ := by
      rw [eLorentzNorm_top_right f hp0 μ]; exact le_iSup₂_of_le s hs le_rfl
    conv_lhs => rw [← sub_add_cancel q.toReal q₀.toReal,
      ENNReal.rpow_add_of_nonneg _ _ hsub hr₀.le, mul_assoc]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow huM hsub) _
  have hrpow := ENNReal.rpow_le_rpow hint_le (ENNReal.toReal_nonneg (a := q⁻¹))
  rw [← eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ,
    ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q⁻¹)),
    ← ENNReal.rpow_mul] at hrpow
  have he1 : (q.toReal - q₀.toReal) * (q⁻¹).toReal = θ := by
    dsimp only [θ]; rw [ENNReal.toReal_inv]; field_simp
  have hI₀ : I₀ ^ (q⁻¹).toReal = eLorentzNorm f p q₀ μ ^ (1 - θ) := by
    have he2 : (q⁻¹).toReal = (q₀⁻¹).toReal * (1 - θ) := by
      rw [h1θ, ENNReal.toReal_inv, ENNReal.toReal_inv]; field_simp
    rw [he2, ENNReal.rpow_mul, ← eLorentzNorm_eq_lintegral_rpow f hp0 hq₀0 hq₀top μ]
  rw [he1, hI₀, mul_comm] at hrpow
  exact hrpow

private lemma rpow_tsum_le_tsum_rpow {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (d : ι → ℝ≥0∞) : (∑' j, d j) ^ p ≤ ∑' j, d j ^ p := by
  classical
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_nonneg hp0.le]
  refine iSup_le fun s ↦ (?_ : (∑ j ∈ s, d j) ^ p ≤ ∑ j ∈ s, d j ^ p).trans (sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add_right ih _)

private lemma tsum_rpow_le_rpow_tsum {ι : Type*} {p : ℝ} (hp1 : 1 ≤ p) (d : ι → ℝ≥0∞) :
    ∑' j, d j ^ p ≤ (∑' j, d j) ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  calc ∑ j ∈ s, d j ^ p ≤ (∑ j ∈ s, d j) ^ p := by
        induction s using Finset.induction_on with
        | empty => simp [ENNReal.zero_rpow_of_pos hp0]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (add_le_add_right ih _).trans (ENNReal.add_rpow_le_rpow_add _ _ hp1)
    _ ≤ (∑' j, d j) ^ p := ENNReal.rpow_le_rpow (sum_le_tsum s) hp0.le

private lemma measure_eq_tsum_restrict {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α) {A : ι → Set α} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) (hAcov : μ (⋃ i, A i)ᶜ = 0) (S : Set α) :
    μ S = ∑' i, (μ.restrict (A i)) S := by
  refine le_antisymm ?_ ?_
  · have hsub : S ⊆ (⋃ i, S ∩ A i) ∪ (⋃ i, A i)ᶜ := fun x hx ↦ by
      by_cases hxU : x ∈ ⋃ i, A i
      · rcases mem_iUnion.1 hxU with ⟨i, hi⟩
        exact Or.inl (mem_iUnion.2 ⟨i, hx, hi⟩)
      · exact Or.inr hxU
    calc μ S ≤ μ ((⋃ i, S ∩ A i) ∪ (⋃ i, A i)ᶜ) := measure_mono hsub
      _ ≤ μ (⋃ i, S ∩ A i) + μ (⋃ i, A i)ᶜ := measure_union_le _ _
      _ = μ (⋃ i, S ∩ A i) := by rw [hAcov, add_zero]
      _ ≤ ∑' i, μ (S ∩ A i) := measure_iUnion_le _
      _ = ∑' i, (μ.restrict (A i)) S :=
          tsum_congr fun i ↦ (Measure.restrict_apply' (hAm i)).symm
  · calc ∑' i, (μ.restrict (A i)) S
        = ∑' i, (μ.restrict S) (A i) := tsum_congr fun i ↦ by
          rw [Measure.restrict_apply' (hAm i), Measure.restrict_apply (hAm i), inter_comm]
      _ = (μ.restrict S) (⋃ i, A i) := (measure_iUnion hAd hAm).symm
      _ ≤ (μ.restrict S) univ := measure_mono (subset_univ _)
      _ = μ S := Measure.restrict_apply_univ S

/-- **Countable disjoint-partition subadditivity (`0 < q ≤ p < ∞`).** If `A : ι → Set α` is a
countable measurable pairwise disjoint cover of `μ`-almost all of `α`, then for `0 < q ≤ p`,
`eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q ≤
  ∑' i, eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) (μ.restrict (A i)) ^ q`. -/
theorem eLorentzNorm_rpow_le_tsum_restrict {α E ι : Type*} [MeasurableSpace α] [ENorm E]
    [Countable ι] (f : α → E) (μ : Measure α) {A : ι → Set α}
    (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAcov : μ (⋃ i, A i)ᶜ = 0) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q ≤
      ∑' i, eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) (μ.restrict (A i)) ^ q := by
  have hp : 0 < p := hq.trans_le hqp
  have hdiv_pos : 0 < q / p := div_pos hq hp
  have hdiv_le1 : q / p ≤ 1 := (div_le_one hp).2 hqp
  rw [eLorentzNorm_rpow_eq_lintegral_meas_lt f hp hq μ]
  simp_rw [eLorentzNorm_rpow_eq_lintegral_meas_lt f hp hq (μ.restrict (A _))]
  have hanti_i : ∀ i : ι,
      Antitone fun t : ℝ ↦ (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} :=
    fun i _ _ ht ↦ measure_mono
      (ofPred_subset_ofPred.2 fun _ hy ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hy)
  have hmeas_i : ∀ i : ι, Measurable fun t : ℝ ↦
      ENNReal.ofReal (t ^ (q - 1)) * (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p) :=
    fun i ↦ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((hanti_i i).measurable.pow_const _)
  calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (q - 1)) * μ {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p)
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∑' i,
          ENNReal.ofReal (t ^ (q - 1)) *
            (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p) := by
        gcongr with t
        rw [ENNReal.tsum_mul_left]
        gcongr
        rw [measure_eq_tsum_restrict μ hAm hAd hAcov {y | ENNReal.ofReal t < ‖f y‖ₑ}]
        exact rpow_tsum_le_tsum_rpow hdiv_pos hdiv_le1 _
    _ = ∑' i, ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (q - 1)) *
            (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p) := by
        rw [lintegral_tsum fun i ↦ (hmeas_i i).aemeasurable, ENNReal.tsum_mul_left]

/-- **Countable disjoint-partition superadditivity (`0 < p ≤ q < ∞`).** Dual to
`MeasureTheory.eLorentzNorm_rpow_le_tsum_restrict` in the regime `0 < p ≤ q`. -/
theorem tsum_restrict_le_eLorentzNorm_rpow {α E ι : Type*} [MeasurableSpace α] [ENorm E]
    [Countable ι] (f : α → E) (μ : Measure α) {A : ι → Set α}
    (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAcov : μ (⋃ i, A i)ᶜ = 0) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∑' i, eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) (μ.restrict (A i)) ^ q ≤
      eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q := by
  have hq : 0 < q := hp.trans_le hpq
  have hdiv_ge1 : 1 ≤ q / p := (one_le_div hp).2 hpq
  rw [eLorentzNorm_rpow_eq_lintegral_meas_lt f hp hq μ]
  simp_rw [eLorentzNorm_rpow_eq_lintegral_meas_lt f hp hq (μ.restrict (A _))]
  have hanti_i : ∀ i : ι,
      Antitone fun t : ℝ ↦ (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} :=
    fun i _ _ ht ↦ measure_mono
      (ofPred_subset_ofPred.2 fun _ hy ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hy)
  have hmeas_i : ∀ i : ι, Measurable fun t : ℝ ↦
      ENNReal.ofReal (t ^ (q - 1)) * (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p) :=
    fun i ↦ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((hanti_i i).measurable.pow_const _)
  calc ∑' i, ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (q - 1)) *
            (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p)
      = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∑' i,
          ENNReal.ofReal (t ^ (q - 1)) *
            (μ.restrict (A i)) {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p) := by
        rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun i ↦ (hmeas_i i).aemeasurable]
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (q - 1)) * μ {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (q / p) := by
        gcongr with t
        rw [ENNReal.tsum_mul_left]
        gcongr
        rw [measure_eq_tsum_restrict μ hAm hAd hAcov {y | ENNReal.ofReal t < ‖f y‖ₑ}]
        exact tsum_rpow_le_rpow_tsum hdiv_ge1 _

end InterpolationAndPartition

/-! ### Rescaling/Translation Isometry and `‖x‖⁻¹ ∈ L^{d, ∞}` -/

section ScalingAndInvNorm

/-- **Scale-invariant dilation–translation isometry in `L^{p, q}(μ)`.** On a finite-dimensional
real normed space `V` equipped with an additive Haar measure `μ`, for `c > 0`, `y : V`,
`0 < p < ∞`, and `q : ℝ≥0∞`,
`eLorentzNorm (fun x ↦ c ^ (finrank ℝ V / p) • f (c • (x - y))) p q μ = eLorentzNorm f p q μ`. -/
theorem eLorentzNorm_comp_sub_smul {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) {c : ℝ} (hc : 0 < c) (y : V)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (q : ℝ≥0∞) :
    eLorentzNorm (fun x ↦ c ^ ((finrank ℝ V : ℝ) / p.toReal) • f (c • (x - y))) p q μ =
      eLorentzNorm f p q μ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hc_pow_pos : 0 < c ^ ((finrank ℝ V : ℝ) / p.toReal) := Real.rpow_pos_of_pos hc _
  have hshift : (fun x ↦ c ^ ((finrank ℝ V : ℝ) / p.toReal) • f (c • (x - y))) =
      c ^ ((finrank ℝ V : ℝ) / p.toReal) • (fun x ↦ f (c • (x + (-y)))) := by
    ext x; simp [sub_eq_add_neg]
  rw [hshift, eLorentzNorm_const_smul, eLorentzNorm_comp_add_right μ (fun z ↦ f (c • z)) (-y),
    eLorentzNorm_comp_smul μ f hc.ne', ← mul_assoc, ← ofReal_norm,
    Real.norm_of_nonneg hc_pow_pos.le, abs_of_pos hc, ← ENNReal.ofReal_mul hc_pow_pos.le,
    ← Real.rpow_add hc, ENNReal.toReal_inv, div_eq_mul_inv, neg_mul, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- Scalar-valued `ℝ`-multiplication variant of `MeasureTheory.eLorentzNorm_comp_sub_smul`. -/
theorem eLorentzNorm_mul_comp_sub_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → ℝ) {c : ℝ} (hc : 0 < c) (y : V)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (q : ℝ≥0∞) :
    eLorentzNorm (fun x ↦ c ^ ((finrank ℝ V : ℝ) / p.toReal) * f (c • (x - y))) p q μ =
      eLorentzNorm f p q μ := by
  simpa only [smul_eq_mul] using eLorentzNorm_comp_sub_smul μ f hc y hp0 hptop q

/-- Membership in `L^{p, q}(μ)` is preserved by the dilation–translation rescaling
`x ↦ c ^ (finrank ℝ V / p) • f (c • (x - y))`. -/
theorem MemLorentz.comp_sub_smul {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ : Measure V} [μ.IsAddHaarMeasure] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {p q : ℝ≥0∞} (hf : MemLorentz f p q μ) {c : ℝ} (hc : 0 < c) (y : V)
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    MemLorentz (fun x ↦ c ^ ((finrank ℝ V : ℝ) / p.toReal) • f (c • (x - y))) p q μ := by
  have hqmp_smul : QuasiMeasurePreserving (fun z : V ↦ c • z) μ μ := by
    refine ⟨(measurable_const_smul c).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul μ hc.ne']
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hqmp_add : QuasiMeasurePreserving (fun x : V ↦ x + (-y)) μ μ :=
    (measurePreserving_add_right μ (-y)).quasiMeasurePreserving
  have hmeas : AEStronglyMeasurable
      (fun x ↦ c ^ ((finrank ℝ V : ℝ) / p.toReal) • f (c • (x - y))) μ := by
    have hcomp : (fun x : V ↦ f (c • (x - y))) = (f ∘ (fun z ↦ c • z)) ∘ (fun x ↦ x + (-y)) := by
      ext x; simp [sub_eq_add_neg]
    have h1 := ((memLorentz_iff.1 hf).1.comp_quasiMeasurePreserving hqmp_smul
      ).comp_quasiMeasurePreserving hqmp_add
    rw [← hcomp] at h1
    exact h1.const_smul _
  exact memLorentz_iff.2
    ⟨hmeas, (eLorentzNorm_comp_sub_smul μ f hc y hp0 hptop q).symm ▸ (memLorentz_iff.1 hf).2⟩

/-- **Exact weak-`L^d` norm of `‖x‖⁻¹`.** On a nontrivial finite-dimensional real normed space `V`
of dimension `d = Module.finrank ℝ V` equipped with an additive Haar measure `μ`,
`eLorentzNorm (fun x : V ↦ ‖x‖⁻¹) d ∞ μ = μ (Metric.ball 0 1) ^ ((d : ℝ)⁻¹)`. -/
theorem eLorentzNorm_inv_norm_top {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    eLorentzNorm (fun x : V ↦ ‖x‖⁻¹) (finrank ℝ V : ℝ≥0∞) ∞ μ =
      μ (ball (0 : V) 1) ^ ((finrank ℝ V : ℝ)⁻¹) := by
  let d : ℕ := finrank ℝ V
  have hd_pos : 0 < d := finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
  have hdtop : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hd0 hdtop μ]
  have hterm : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal t * μ {x : V | ENNReal.ofReal t < ‖‖x‖⁻¹‖ₑ} ^ ((d : ℝ≥0∞)⁻¹).toReal =
        μ (ball (0 : V) 1) ^ ((d : ℝ)⁻¹) := fun t (ht : 0 < t) ↦ by
    have hset : {x : V | ENNReal.ofReal t < ‖‖x‖⁻¹‖ₑ} = ball (0 : V) t⁻¹ \ {0} := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · simp only [hx0, mem_ball_zero_iff, mem_singleton_iff, not_false_eq_true, and_true]
        rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
          ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (norm_pos_iff.2 hx0))]
        exact lt_inv_comm₀ ht (norm_pos_iff.2 hx0)
    rw [hset, measure_sdiff_null (measure_singleton (0 : V)),
      μ.addHaar_ball_of_pos 0 (inv_pos.2 ht), ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 (Nat.cast_nonneg d)),
      ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.2 ht) d),
      ← Real.rpow_natCast t⁻¹ d, ← Real.rpow_mul (inv_pos.2 ht).le,
      mul_inv_cancel₀ hd_ne, Real.rpow_one, ← mul_assoc,
      ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]
  refine le_antisymm (iSup₂_le fun t ht ↦ (hterm t ht).le) ?_
  exact le_iSup₂_of_le (1 : ℝ) one_pos (hterm 1 one_pos).ge

/-- On a nontrivial finite-dimensional real normed space `V` of dimension `d`, `x ↦ ‖x‖⁻¹` belongs
to weak `L^d` (`MemLorentz (fun x : V ↦ ‖x‖⁻¹) d ∞ μ`). -/
theorem memLorentz_inv_norm_top {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    MemLorentz (fun x : V ↦ ‖x‖⁻¹) (finrank ℝ V : ℝ≥0∞) ∞ μ := by
  refine memLorentz_iff.2 ⟨(measurable_norm.inv).aestronglyMeasurable, ?_⟩
  rw [eLorentzNorm_inv_norm_top]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) measure_ball_lt_top.ne

end ScalingAndInvNorm

/-! ### Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- Concrete Euclidean specialization of `MeasureTheory.memLorentz_inv_norm_top` in dimension `3`:
`x ↦ ‖x‖⁻¹` belongs to `L^{3, ∞}(ℝ³)` with weak-`L^3` norm `volume (ball 0 1) ^ (1 / 3)`. -/
theorem eLorentzNorm_inv_norm_euclidean3 :
    eLorentzNorm (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) 3 ∞ volume =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ^ ((3 : ℝ)⁻¹) ∧
    MemLorentz (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) 3 ∞ volume := by
  have h1 := eLorentzNorm_inv_norm_top (V := EuclideanSpace ℝ (Fin 3)) volume
  have h2 := memLorentz_inv_norm_top (V := EuclideanSpace ℝ (Fin 3)) volume
  rw [finrank_euclideanSpace_fin] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Non-vacuity witness for Garling's finite-measure inclusion on `((0, 1), dx)`:
`weakLpPowerProfile 3` belongs to `L^{3, ∞}((0, 1))`, hence to `L^{2, 1}((0, 1))` by
`MemLorentz.mono_primary`, despite failing to belong to `L^{3, 1}((0, 1))` on `(0, ∞)`. -/
theorem exists_garling_embedding_witness :
    let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    MemLorentz (weakLpPowerProfile 3) 3 ∞ ν ∧
    MemLorentz (weakLpPowerProfile 3) 2 1 ν ∧
    0 < eLorentzNorm (weakLpPowerProfile 3) 2 1 ν := by
  intro ν
  have hν_fin : ν univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have h3_inf : MemLorentz (weakLpPowerProfile 3) 3 ∞ ν := by
    have h0 := (memLorentz_weakLpPowerProfile_top (p := 3) (by norm_num) (by norm_num)).restrict
      (Ioo 0 1)
    rwa [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self] at h0
  have h2_1 : MemLorentz (weakLpPowerProfile 3) 2 1 ν :=
    h3_inf.mono_primary hν_fin (by norm_num) (by norm_num) one_ne_zero ENNReal.top_ne_zero
  have hpos : 0 < eLorentzNorm (weakLpPowerProfile 3) 2 1 ν := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hrearr : 0 < eLorentzNorm (weakLpPowerProfile 3) 2 ∞ ν := by
      have hsub : {x : ℝ | ENNReal.ofReal 1 < ‖weakLpPowerProfile 3 x‖ₑ} ∩ Ioo 0 1 = Ioo 0 1 := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, and_iff_right_iff_imp]
        rintro ⟨hx0, hx1⟩
        rw [weakLpPowerProfile_of_pos 3 hx0, ← ofReal_norm,
          Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one]
        exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx0 hx1
          (by rw [ENNReal.toReal_inv]; norm_num)
      have hge := meas_enorm_gt_le_eLorentzNorm_top (weakLpPowerProfile 3)
        (r := 2) (by norm_num) (by norm_num) one_pos ν
      rw [Measure.restrict_apply' measurableSet_Ioo, hsub, Real.volume_Ioo] at hge
      simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.one_rpow] at hge
      exact zero_lt_one.trans_le hge
    have htop_le := eLorentzNorm_le_of_exponent_le (weakLpPowerProfile 3)
      (p := 2) (q₁ := 1) (q₂ := ∞) (by norm_num) (by norm_num) one_ne_zero le_top ν
    rw [h0, mul_zero] at htop_le
    exact (hrearr.trans_le htop_le).false
  exact ⟨h3_inf, h2_1, hpos⟩

end Witnesses

end MeasureTheory
