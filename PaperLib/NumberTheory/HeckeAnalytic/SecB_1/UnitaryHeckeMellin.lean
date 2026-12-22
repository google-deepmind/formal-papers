module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.LSeries.MellinGrowth

/-!
# Reciprocal Hecke Gamma Factors, Weighted Mellin Tail Decay, and Vertical Stirling Bounds

For every number field `K` (`K : Type*`), this module provides the archimedean and Mellin-kernel
infrastructure for global unitary Hecke L-functions (including infinite-order Grössencharaktere):

1. Growth-order preservation under the divided difference at `0` (`Complex.orderLE_dslope_zero`),
   together with entirety, growth order `≤ 1`, and vanishing at `0` for the reciprocal Hecke
   Gamma factor `HeckeAnalytic.invHeckeGammaFactor p m v := (heckeGammaFactor p m v)⁻¹`.
2. Sub-exponential tail decay (`O(exp(-c₀ u^(1/[K:ℚ])))`) for canonical weighted Mellin kernels
   `weightedMellinKernel p m v D M c` on bounded subsets of the norm-one surface
   (`HeckeAnalytic.exists_norm_weightedMellinKernel_sub_const_le_exp_Ioi_one`), and existence of an
   order-`≤ 1` Mellin functional-equation pair with explicit factored dual kernel on finite-index
   sublattices (`HeckeAnalytic.exists_weightedMellinFEPair`).
3. Harmonic symmetries and trace-dual ideal-lattice scaling for canonical weighted Mellin kernels
   (`HeckeAnalytic.harmonicPlaceDeg_neg`,
   `HeckeAnalytic.harmonicPoly_eq_one_of_harmonicDeg_eq_zero`,
   `HeckeAnalytic.harmonicPoly_traceToEuclidean`, `HeckeAnalytic.archChar_mul_archChar_neg`,
   `HeckeAnalytic.dual_idealLattice_scaling`).
4. Uniform two-sided vertical Stirling comparability for `heckeGammaFactor` ratios on compact
   vertical strips (`HeckeAnalytic.exists_heckeGammaFactor_ratio_strip_bounds`).

## Main declarations

* `Complex.orderLE_dslope_zero`.
* `HeckeAnalytic.invHeckeGammaFactor`, `HeckeAnalytic.invHeckeGammaFactor_def`,
  `HeckeAnalytic.differentiable_invHeckeGammaFactor`,
  `HeckeAnalytic.orderLE_invHeckeGammaFactor`,
  `HeckeAnalytic.isFiniteOrder_invHeckeGammaFactor`,
  `HeckeAnalytic.invHeckeGammaFactor_zero_eq_zero`.
* `HeckeAnalytic.exists_norm_weightedMellinKernel_sub_const_le_exp_Ioi_one`,
  `HeckeAnalytic.exists_weightedMellinFEPair`.
* `HeckeAnalytic.harmonicPlaceDeg_neg`, `HeckeAnalytic.harmonicPoly_eq_one_of_harmonicDeg_eq_zero`,
  `HeckeAnalytic.harmonicPoly_traceToEuclidean`, `HeckeAnalytic.archChar_mul_archChar_neg`,
  `HeckeAnalytic.dual_idealLattice_scaling`,
  `HeckeAnalytic.exists_heckeGammaFactor_ratio_strip_bounds`.

## References

* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units Set Submodule TauCeti TauCeti.LFunctions
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate Pointwise Real nonZeroDivisors

namespace Complex

/-- Growth order at most `1` is preserved under the divided difference `dslope f 0`. -/
theorem orderLE_dslope_zero {f : ℂ → ℂ} (hf : TauCeti.OrderLE f 1) :
    TauCeti.OrderLE (dslope f 0) 1 := by
  refine Asymptotics.IsBigO.orderLE (Asymptotics.IsBigO.of_bound 1 ?_)
    (hf.sub (TauCeti.orderLE_const (f 0) 1))
  filter_upwards [(tendsto_norm_atTop_iff_cobounded.mpr tendsto_id).eventually_ge_atTop (1 : ℝ)]
    with s hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [dslope_of_ne f hs0, slope_def_field, sub_zero, norm_div, one_mul]
  exact div_le_self (norm_nonneg _) hs

end Complex

namespace HeckeAnalytic

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Reciprocal Hecke Gamma factor: entirety and finite order -/

private theorem nonempty_infinitePlace : Nonempty (InfinitePlace K) := by
  by_contra h
  have : IsEmpty (InfinitePlace K) := not_nonempty_iff.mp h
  have hsum := sum_mult_eq_finrank (K := K)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))).ne hsum

/-- The reciprocal of the archimedean Hecke Gamma factor `heckeGammaFactor p m v`. -/
def invHeckeGammaFactor (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) (s : ℂ) : ℂ :=
  (heckeGammaFactor p m v s)⁻¹

/-- Definitional expansion of `invHeckeGammaFactor`. -/
theorem invHeckeGammaFactor_def (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) (s : ℂ) :
    invHeckeGammaFactor p m v s = (heckeGammaFactor p m v s)⁻¹ := (rfl)

private theorem invHeckeGammaFactor_eq_prod (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) (s : ℂ) :
    invHeckeGammaFactor p m v s = ∏ w : InfinitePlace K,
      (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹ :=
  by rw [invHeckeGammaFactor_def, heckeGammaFactor_def, Finset.prod_inv_distrib]

/-- The reciprocal Hecke Gamma factor is entire on `ℂ`. -/
theorem differentiable_invHeckeGammaFactor (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) :
    Differentiable ℂ (invHeckeGammaFactor p m v) := by
  rw [show invHeckeGammaFactor p m v = _ from funext (invHeckeGammaFactor_eq_prod p m v)]
  exact Differentiable.fun_finsetProd fun _ _ ↦ Complex.differentiable_Gammaℝ_inv.comp
    (((differentiable_id.sub (differentiable_const _)).const_mul _).add (differentiable_const _))

/-- The reciprocal Hecke Gamma factor has growth order at most `1`. -/
theorem orderLE_invHeckeGammaFactor (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) :
    TauCeti.OrderLE (invHeckeGammaFactor p m v) 1 := by
  rw [show invHeckeGammaFactor p m v = _ from funext (invHeckeGammaFactor_eq_prod p m v)]
  refine TauCeti.OrderLE.prod fun w _ ↦ ?_
  rw [show (fun s : ℂ ↦ (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
        (harmonicPlaceDeg p m w : ℂ)))⁻¹) = fun s : ℂ ↦ (Gammaℝ ((mult w : ℂ) * s +
        ((harmonicPlaceDeg p m w : ℂ) - (mult w : ℂ) * Complex.I * (v w : ℂ))))⁻¹ from
    funext fun s ↦ by congr 2; ring]
  exact (TauCeti.orderLE_one_of_norm_le_exp_mul_log
    Complex.norm_inv_Gammaℝ_le_exp_mul_log).comp_mul_add _ _

/-- The reciprocal Hecke Gamma factor has finite order. -/
theorem isFiniteOrder_invHeckeGammaFactor (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) :
    TauCeti.IsFiniteOrder (invHeckeGammaFactor p m v) :=
  (orderLE_invHeckeGammaFactor p m v).isFiniteOrder

/-- When `harmonicDeg p m = 0` and `v = 0`, `invHeckeGammaFactor p m v 0 = 0`. -/
theorem invHeckeGammaFactor_zero_eq_zero {p : {w : InfinitePlace K // w.IsReal} → Bool}
    {m : {w : InfinitePlace K // w.IsComplex} → ℤ} {v : InfinitePlace K → ℝ}
    (hdeg : harmonicDeg p m = 0) (hv : v = 0) : invHeckeGammaFactor p m v 0 = 0 := by
  obtain ⟨w₀⟩ := nonempty_infinitePlace (K := K)
  rw [invHeckeGammaFactor_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ w₀) <| by
    simp [harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w₀, congrFun hv w₀,
      Complex.Gammaℝ_eq_zero_iff]

/-! ### 2. Sub-exponential tail decay for canonical weighted Mellin kernels -/

/-- For any bounded measurable subset `D ⊆ normOneSurface K`, discrete lattice `M`, and bounded
weight `c : M → ℂ`, the subtracted canonical weighted Mellin kernel decays as
`O(exp(-c₀ * u ^ ([K : ℚ]⁻¹)))` on `(1, ∞)`. -/
theorem exists_norm_weightedMellinKernel_sub_const_le_exp_Ioi_one
    (p : {w : InfinitePlace K // w.IsReal} → Bool) (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hDm : MeasurableSet D) (hD : Bornology.IsBounded D)
    (hDS : D ⊆ normOneSurface K) (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B) :
    ∃ c₀ > 0, ∃ C ≥ 0, ∀ u ∈ Set.Ioi (1 : ℝ),
      ‖weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c‖ ≤
        C * Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  set ninv : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hninv0 : 0 ≤ ninv := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h2pow : ((2 : ℝ) ^ Module.finrank ℚ K) ^ ninv = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]
  obtain ⟨α, hα, C₀, hC₀, hdec⟩ := exists_norm_latticeTheta_surfaceScale_sub_one_le M hD hDS
  have hfin_m : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
    isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD).ne
  set C_tail : ℝ := B * harmonicDomConst p m * C₀ * (surfaceHaar K (Subtype.val ⁻¹' D)).toReal
  have hC_tail : 0 ≤ C_tail :=
    mul_nonneg (mul_nonneg (mul_nonneg hB0 (harmonicDomConst_pos p m).le) hC₀) ENNReal.toReal_nonneg
  have hbound : ∀ᶠ u : ℝ in atTop,
      ‖weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c‖ ≤
        C_tail * Real.exp (-(α / 2) * u ^ ninv) := by
    filter_upwards [(tendsto_id.atTop_div_const (pow_pos zero_lt_two _)).eventually hdec,
      eventually_gt_atTop (0 : ℝ)] with u hu_dec hu
    let θ₀ (x : normOneSurface K) := if harmonicDeg p m = 0 then c 0 * archWeight p m v x.val else 0
    have hconst_intbl : IntegrableOn θ₀ (Subtype.val ⁻¹' D) (surfaceHaar K) := by
      dsimp only [θ₀]; split_ifs with hdeg
      · exact Integrable.of_bound ((continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦
          (continuousAt_archWeight p m v (mem_normOneSurface.mp x.property).1).comp
            continuous_subtypeVal.continuousAt)).aestronglyMeasurable) ‖c 0‖
          (Filter.Eventually.of_forall fun x ↦ by
            rw [norm_mul, norm_archWeight p m v (mem_normOneSurface.mp x.property).1]
            simp [harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg])
      · exact integrable_zero _ _ _
    have hpt_bound : ∀ᵐ x : normOneSurface K ∂(surfaceHaar K).restrict (Subtype.val ⁻¹' D),
        ‖weightedLatticeTheta p m v M c (surfaceScale x.val u) - θ₀ x‖ ≤
          B * harmonicDomConst p m * C₀ * Real.exp (-(α / 2) * u ^ ninv) := by
      filter_upwards [ae_restrict_mem (measurable_subtypeVal hDm)] with x hx
      have h1 := norm_weightedLatticeTheta_sub_const_le p m v M hB0 hc
        (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu)
      have hθ₀_eq : weightedLatticeThetaConst p m v M c (surfaceScale x.val u) = θ₀ x := by
        dsimp only [θ₀]; rw [weightedLatticeThetaConst_def]; split_ifs with hdeg
        · rw [archWeight_surfaceScale_of_deg_zero hdeg hv (mem_normOneSurface.mp x.property).1 hu]
        · rfl
      rw [hθ₀_eq, show (1 / 2 : ℝ) • surfaceScale x.val u =
          surfaceScale x.val (u / (2 : ℝ) ^ Module.finrank ℚ K) from funext fun w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply, one_div]
        rw [Real.div_rpow hu.le (pow_nonneg zero_le_two _), h2pow]; ring] at h1
      have h2 := hu_dec x.val hx; dsimp only [id] at h2
      rw [Real.div_rpow hu.le (pow_nonneg zero_le_two _), h2pow,
        show -α * (u ^ ninv / 2) = -(α / 2) * u ^ ninv by ring] at h2
      exact h1.trans ((mul_le_mul_of_nonneg_left h2
        (mul_nonneg hB0 (harmonicDomConst_pos p m).le)).trans_eq (by ring))
    have hdiff_intbl : IntegrableOn (fun x ↦ weightedLatticeTheta p m v M c (surfaceScale x.val u) -
        θ₀ x) (Subtype.val ⁻¹' D) (surfaceHaar K) :=
      Integrable.of_bound (((continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.comp
        (g := weightedLatticeTheta p m v M c) (continuousAt_weightedLatticeTheta p m v M hB0 hc
          (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu))
        (continuous_surfaceScale.comp (continuous_subtypeVal.prodMk
          continuous_const)).continuousAt).aestronglyMeasurable).sub
        hconst_intbl.aestronglyMeasurable) _ hpt_bound
    rw [weightedMellinKernel_def, show weightedMellinConst p m v D M c =
        ∫ x in Subtype.val ⁻¹' D, θ₀ x ∂surfaceHaar K from by
        rw [weightedMellinConst_def]; by_cases hdeg : harmonicDeg p m = 0 <;>
          simp [θ₀, hdeg, integral_const_mul],
      ← integral_sub ((hdiff_intbl.add hconst_intbl).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp)) hconst_intbl]
    exact (norm_integral_le_of_norm_le_const hpt_bound).trans_eq <| by
      rw [measureReal_restrict_apply_univ, Measure.real_def]; dsimp only [C_tail]; ring
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hbound; set R : ℝ := max R₀ 1
  obtain ⟨M_cpt, hM_cpt⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuousOn_weightedMellinKernel p m v hDm hD M hB0 hc).sub
      (continuousOn_const (c := weightedMellinConst p m v D M c))).mono
      fun u (hu : u ∈ Icc 1 R) ↦ zero_lt_one.trans_le hu.1)
  refine ⟨α / 2, half_pos hα, max C_tail (max M_cpt 0 * Real.exp ((α / 2) * R ^ ninv)),
    le_max_of_le_left hC_tail, fun u hu ↦ ?_⟩
  rcases le_total R u with hRu | huR
  · exact (hR₀ u ((le_max_left R₀ 1).trans hRu)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp1 : 1 ≤ Real.exp ((α / 2) * R ^ ninv) * Real.exp (-(α / 2) * u ^ ninv) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        have hpow := Real.rpow_le_rpow (zero_le_one.trans hu.le) huR hninv0
        nlinarith [half_pos hα])
    exact ((hM_cpt u ⟨hu.le, huR⟩).trans (le_max_left M_cpt 0)).trans
      ((le_mul_of_one_le_right (le_max_right M_cpt 0) hexp1).trans <|
        (mul_assoc _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

private def cosetDualWeightAux (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

private theorem norm_cosetDualWeightAux_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖cosetDualWeightAux L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun q _ ↦ by
    rw [norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0
        by simp [Complex.mul_re], Real.exp_zero, mul_one]

omit [NumberField K] in
private theorem periodic_weight_bdd {L M : Submodule ℤ (mixedSpace K)} (hLM : L ≤ M)
    [Fintype (M ⧸ L.comap M.subtype)] {c : M → ℂ}
    (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    ∀ x : M, ‖c x‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := fun x ↦ by
  set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
  have hdiff : x - q.out ∈ L.comap M.subtype :=
    (Submodule.Quotient.eq _).mp (Submodule.Quotient.mk_out q).symm
  rw [show x = q.out + ⟨(x - q.out : M).val, hLM hdiff⟩ from Subtype.ext (by simp),
    hc_per q.out ⟨(x - q.out : M).val, hdiff⟩]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)

private def mixedCovolume (L : Submodule ℤ (mixedSpace K)) : ℝ := by
  classical exact ZLattice.covolume L

private theorem heckeCoset_pois
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    {L : Submodule ℤ (mixedSpace K)} [DiscreteTopology L]
    (hL : Submodule.span ℝ (L : Set (mixedSpace K)) = ⊤)
    {y : realSpace K} (hy : ∀ w, 0 < y w) (a : mixedSpace K) :
    (∑' ℓ : L, archGaussianHarmonic p m y (a + (ℓ : mixedSpace K))) =
      (mixedCovolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∑' ξ : mixedDual K L,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
  classical
  have : IsZLattice ℝ L := ⟨hL⟩
  have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L (archGaussianHarmonicSchwartz p m y hy) a
  simp only [archGaussianHarmonicSchwartz_apply] at h1
  rw [h1, mixedCovolume]
  have h2 : (fun ξ : mixedDual K L ↦
      mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K a (ξ : mixedSpace K) : ℂ))) =
      fun ξ : mixedDual K L ↦
        ((-Complex.I) ^ harmonicDeg p m *
          (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    funext ξ; rw [mixedFourier_archGaussianHarmonic p m y hy]; ring
  have hf_eq : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
    funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
  rw [hf_eq, h2, tsum_mul_left]; ring

private theorem heckeWeightedLatticeTheta_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] (hL : Submodule.span ℝ (L : Set (mixedSpace K)) = ⊤) [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y =
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((mixedCovolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ cosetDualWeightAux L M c (ξ : mixedSpace K)) y⁻¹) := by
  classical
  have : IsZLattice ℝ L := ⟨hL⟩
  let Q := M ⧸ L.comap M.subtype
  have hB : ∀ x : M, ‖c x‖ ≤ ∑ q : Q, ‖c q.out‖ := periodic_weight_bdd hLM hc_per
  let e : Q × L ≃ M :=
    { toFun := fun z ↦ z.1.out + ⟨z.2.val, hLM z.2.property⟩
      invFun := fun x ↦
        (Submodule.Quotient.mk x,
          ⟨(x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out : M).val, by
            have hmem : x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out ∈
                L.comap M.subtype := by
              rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out _).symm
            exact hmem⟩)
      left_inv := fun ⟨q, ℓ⟩ ↦ by
        have hmk : Submodule.Quotient.mk (p := L.comap M.subtype)
            (q.out + ⟨ℓ.val, hLM ℓ.property⟩) = q := by
          have hℓ0 : Submodule.Quotient.mk (p := L.comap M.subtype) ⟨ℓ.val, hLM ℓ.property⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ℓ.property
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hℓ0, add_zero]
        exact Prod.ext hmk (Subtype.ext (by simp [hmk]))
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have hsum_M : Summable fun x : M ↦ c x * archGaussianHarmonic p m y (x : mixedSpace K) := by
    have hW : archWeight p m v y ≠ 0 := by
      rw [archWeight_def, Finset.prod_ne_zero_iff]
      intro w _
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
    exact ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
      (archWeight p m v y)⁻¹).congr fun x ↦ by field_simp [hW]
  have hsum_QL : Summable fun z : Q × L ↦
      c (e z) * archGaussianHarmonic p m y ((e z : M) : mixedSpace K) :=
    e.summable_iff.mpr hsum_M
  have htsum_split :
      (∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)) =
        ∑ q : Q, c q.out *
          ∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K)) := by
    rw [← e.tsum_eq, Summable.tsum_prod' hsum_QL (fun q ↦ hsum_QL.comp_injective
      (fun _ _ h ↦ by simpa using h)), tsum_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun ℓ ↦ by simp only [e, Equiv.coe_fn_mk, hc_per, Submodule.coe_add]
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  have hsum_dual (q : Q) :
      Summable fun ξ : mixedDual K L ↦
        c q.out * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    refine Summable.of_norm_bounded
      ((summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖) fun ξ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 by
        simp [Complex.mul_re],
      Real.exp_zero, one_mul]
  rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum_split]
  simp_rw [heckeCoset_pois p m hL hy]
  have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) =
      ∑' ξ : mixedDual K L, cosetDualWeightAux L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
    refine tsum_congr fun ξ ↦ ?_
    rw [cosetDualWeightAux, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  set C₀ : ℂ := (mixedCovolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
  have hpull : (∑ q : Q, c q.out * (C₀ * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K))) =
      C₀ * ∑' ξ : mixedDual K L, cosetDualWeightAux L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    rw [← hswap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull]
  have hW := archWeight_mul_inv_pow p m v hy
  set S_dual : ℂ := ∑' ξ : mixedDual K L,
    cosetDualWeightAux L M c (ξ : mixedSpace K) *
      archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)
  change archWeight p m v y * (C₀ * S_dual) =
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * ((mixedCovolume L : ℂ)⁻¹ *
      (-Complex.I) ^ harmonicDeg p m * (archWeight p m (-v) y⁻¹ * S_dual))
  rw [← hW]
  dsimp only [C₀]
  ring

private theorem heckeDualMellinConst_eq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K)) [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) :
    weightedDualMellinConst p m v D L M c =
      (mixedCovolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ cosetDualWeightAux L M c ξ.val) := by
  classical
  rw [weightedDualMellinConst_def, weightedMellinConst_def, mixedCovolume]
  by_cases hdeg : harmonicDeg p m = 0
  · have hinner0 (x : mixedSpace K) : mixedInner K x 0 = 0 := by
      rw [← mixedInnerBilin_apply, map_zero]
    simp only [hdeg, ↓reduceIte, pow_zero, mul_one, cosetDualWeightAux,
      ZeroMemClass.coe_zero, hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · simp [hdeg]

/-- For any finite-index lattice inclusion `L ≤ M` in `mixedSpace K` and `L`-periodic weight
`c : M → ℂ`, there exists a Mellin `WeakFEPair ℂ` of weight `1 / 2` and root number `1` together
with a nonzero dual scaling constant `κ : ℂ` giving explicit primal and factored dual weighted
Mellin kernels and order-`≤ 1` holomorphic Mellin remainder `Λ₀`. -/
theorem exists_weightedMellinFEPair
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L]
    (hL : Submodule.span ℝ (L : Set (mixedSpace K)) = ⊤) [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    ∃ (P : WeakFEPair ℂ) (κ : ℂ),
      let c_dual : mixedSpace K → ℂ := fun ξ ↦ ∑ q : M ⧸ L.comap M.subtype, c q.out *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ))
      κ ≠ 0 ∧ P.k = 1 / 2 ∧ P.ε = 1 ∧
      P.f = weightedMellinKernel p m v D M c ∧
      P.f₀ = weightedMellinConst p m v D M c ∧
      P.g = (fun u ↦ κ *
        weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L) (fun ξ ↦ c_dual ξ.val) u) ∧
      P.g₀ = κ * weightedMellinConst p m (-v) D⁻¹ (mixedDual K L) (fun ξ ↦ c_dual ξ.val) ∧
      TauCeti.OrderLE P.Λ₀ 1 := by
  classical
  have : IsZLattice ℝ L := ⟨hL⟩
  have hB0 : 0 ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have hDinv := hD.inv
  set K₀ : ℂ := (mixedCovolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m
  have hK₀_ne : K₀ ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr ?_))
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
    rw [mixedCovolume]
    exact (ZLattice.covolume_pos L volume).ne'
  let P : WeakFEPair ℂ :=
    { f := weightedMellinKernel p m v D M c
      g := fun u ↦ K₀ * weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
        (fun ξ ↦ cosetDualWeightAux L M c (ξ : mixedSpace K)) u
      f₀ := weightedMellinConst p m v D M c
      g₀ := weightedDualMellinConst p m v D L M c
      k := 1 / 2
      hk := by norm_num
      ε := 1
      hε := one_ne_zero
      hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
        hB0 (periodic_weight_bdd hLM hc_per)).locallyIntegrableOn measurableSet_Ioi
      hg_int := (continuousOn_const.mul (continuousOn_weightedMellinKernel p m (-v)
        hDinv.measurableSet hDinv.isBounded (mixedDual K L) hB0
        (fun ξ ↦ norm_cosetDualWeightAux_le L M c ξ.val))).locallyIntegrableOn measurableSet_Ioi
      hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv hD.measurableSet
        hD.isBounded hD.subset M hB0 (periodic_weight_bdd hLM hc_per) r
      hg_top := fun r ↦ by
        have hfun : (fun u ↦ K₀ * weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ cosetDualWeightAux L M c (ξ : mixedSpace K)) u -
            weightedDualMellinConst p m v D L M c) =
            fun u ↦ K₀ * (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
                (fun ξ ↦ cosetDualWeightAux L M c (ξ : mixedSpace K)) u -
              weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
                (fun ξ ↦ cosetDualWeightAux L M c (ξ : mixedSpace K))) :=
          funext fun u ↦ by rw [heckeDualMellinConst_eq, ← mul_sub]
        rw [hfun]
        exact (isBigO_weightedMellinKernel_sub_const p m (-v) hnegv hDinv.measurableSet
          hDinv.isBounded hDinv.subset (mixedDual K L) hB0
          (fun ξ ↦ norm_cosetDualWeightAux_le L M c ξ.val) r).const_mul_left _
      h_feq := fun u hu ↦ by
        rw [one_mul, smul_eq_mul]
        have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by ext x; simp
        have hpt (x : normOneSurface K) :
            weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) (1 / u)) =
              ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (K₀ * weightedLatticeTheta p m (-v) (mixedDual K L)
                (fun ξ ↦ cosetDualWeightAux L M c (ξ : mixedSpace K))
                (surfaceScale (surfaceInv K x : realSpace K) u)) := by
          have hpos := surfaceScale_pos (mem_normOneSurface.mp x.property).1 (one_div_pos.mpr hu)
          rw [heckeWeightedLatticeTheta_inv p m v hL hLM hc_per hpos,
            archNorm_surfaceScale_of_mem_normOneSurface x.property (one_div_pos.mpr hu).le,
            surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv, surfaceInv_apply,
            Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, ← Complex.cpow_neg,
            neg_neg, Complex.ofReal_cpow hu.le]
          dsimp only [K₀]
          norm_num
        rw [weightedMellinKernel_def, weightedMellinKernel_def,
          integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
          integral_const_mul, ← hpre,
          measurePreserving_surfaceInv.setIntegral_preimage_emb (surfaceInv K).measurableEmbedding
            (fun x : normOneSurface K ↦ weightedLatticeTheta p m (-v) (mixedDual K L)
              (fun ξ ↦ cosetDualWeightAux L M c (ξ : mixedSpace K)) (surfaceScale x.val u))] }
  refine ⟨P, K₀, hK₀_ne, rfl, rfl, rfl, rfl, rfl, heckeDualMellinConst_eq p m v D L M c, ?_⟩
  obtain ⟨c₁, hc₁, C₁, _, hf⟩ := exists_norm_weightedMellinKernel_sub_const_le_exp_Ioi_one
    p m v hv hD.measurableSet hD.isBounded hD.subset M hB0 (periodic_weight_bdd hLM hc_per)
  obtain ⟨c₂, hc₂, C₂, _, hg⟩ := exists_norm_weightedMellinKernel_sub_const_le_exp_Ioi_one
    p m (-v) hnegv hDinv.measurableSet hDinv.isBounded hDinv.subset (mixedDual K L) hB0
    (fun ξ ↦ norm_cosetDualWeightAux_le L M c ξ.val)
  have hα : 0 < (Module.finrank ℚ K : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  refine P.orderLE_Λ₀ hc₁ hα hc₂ hα
    (Asymptotics.IsBigO.of_bound C₁ ?_) (Asymptotics.IsBigO.of_bound (‖K₀‖ * C₂) ?_)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hf u hu
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    change ‖K₀ * weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
        (fun ξ ↦ cosetDualWeightAux L M c ξ.val) u - weightedDualMellinConst p m v D L M c‖ ≤ _
    rw [heckeDualMellinConst_eq, ← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg u hu) (norm_nonneg K₀)

/-! ### 3. Harmonic symmetries, trace-dual scaling, and uniform vertical Stirling bounds -/

omit [NumberField K] in
/-- Negating the complex frequency tuple `m` preserves the local harmonic place degree. -/
theorem harmonicPlaceDeg_neg (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (w : InfinitePlace K) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  by_cases hw : w.IsReal
  · rw [harmonicPlaceDeg_isReal p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isReal p m ⟨w, hw⟩]
  · simp [harmonicPlaceDeg_isComplex p _ ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩]

/-- When `harmonicDeg p m = 0`, the harmonic polynomial `harmonicPoly p m` is identically `1`. -/
theorem harmonicPoly_eq_one_of_harmonicDeg_eq_zero
    {p : {w : InfinitePlace K // w.IsReal} → Bool} {m : {w : InfinitePlace K // w.IsComplex} → ℤ}
    (hdeg : harmonicDeg p m = 0) (x : mixedSpace K) : harmonicPoly p m x = 1 := by
  have hd0 := harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg
  rw [harmonicPoly_def, Finset.prod_eq_one fun w _ ↦ by
      have h := hd0 w.val; rw [harmonicPlaceDeg_isReal] at h; cases hp : p w <;> simp [hp] at h ⊢,
    Finset.prod_eq_one fun w _ ↦ by
      have h := hd0 w.val; rw [harmonicPlaceDeg_isComplex] at h; simp [h], mul_one]

/-- Pulling back the harmonic polynomial `harmonicPoly p m` along the trace-to-Euclidean isomorphism
negates the complex frequency tuple `m` and introduces the local multiplicity power factor. -/
theorem harmonicPoly_traceToEuclidean
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (x : mixedSpace K) :
    harmonicPoly p m (traceToEuclidean K x) =
      (∏ w : InfinitePlace K, (mult w : ℂ) ^ harmonicPlaceDeg p m w) * harmonicPoly p (-m) x := by
  classical
  rw [harmonicPoly_def, harmonicPoly_def, InfinitePlace.prod_eq_prod_mul_prod]
  have hr : (∏ w : {w : InfinitePlace K // w.IsReal},
      (mult w.val : ℂ) ^ harmonicPlaceDeg p m w.val) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp
  have hc : (∏ w : {w : InfinitePlace K // w.IsComplex}, if 0 ≤ m w then
        ((traceToEuclidean K x).2 w) ^ (m w).natAbs
        else conj ((traceToEuclidean K x).2 w) ^ (m w).natAbs) =
      (∏ w : {w : InfinitePlace K // w.IsComplex}, (mult w.val : ℂ) ^ harmonicPlaceDeg p m w.val) *
        ∏ w : {w : InfinitePlace K // w.IsComplex}, if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs
          else conj (x.2 w) ^ ((-m) w).natAbs := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [traceToEuclidean_apply_isComplex, mult_isComplex, harmonicPlaceDeg_isComplex]
    simp only [Pi.neg_apply, Int.natAbs_neg, Nat.cast_ofNat]
    rcases lt_trichotomy (m w) 0 with h | h | h
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left (by omega : 0 ≤ -m w), map_mul,
        Complex.conj_ofNat, Complex.conj_conj, mul_pow]
    · simp [h]
    · rw [ite_eq_left h.le, ite_eq_right (by omega : ¬ 0 ≤ -m w), mul_pow]
  rw [hr, one_mul, Finset.prod_congr rfl fun _ _ ↦ by rw [traceToEuclidean_apply_isReal], hc]; ring

/-- On points of nonzero norm in `mixedSpace K`, `archChar p (-m) (-v)` is the inverse of
`archChar p m v`. -/
theorem archChar_mul_archChar_neg (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ)
    {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    archChar p m v x * archChar p (-m) (-v) x = 1 := by
  classical
  have hpos (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have h1 : (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
      (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) =
      ∏ w : {w : InfinitePlace K // w.IsReal},
        (normAtPlace w.val x : ℂ) ^ (2 * harmonicPlaceDeg p m w.val) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isReal, normAtPlace_apply_of_isReal w.property, Real.norm_eq_abs]
    cases p w <;> simp [← Complex.ofReal_mul, sq]
  have h2 : (∏ w : {w : InfinitePlace K // w.IsComplex},
        if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else conj (x.2 w) ^ (m w).natAbs) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs else conj (x.2 w) ^ ((-m) w).natAbs) =
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        (normAtPlace w.val x : ℂ) ^ (2 * harmonicPlaceDeg p m w.val) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isComplex, normAtPlace_apply_of_isComplex w.property]
    simp only [Pi.neg_apply, Int.natAbs_neg]
    have hmc : x.2 w * conj (x.2 w) = (‖x.2 w‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rcases lt_trichotomy (m w) 0 with h | h | h
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left (by omega : 0 ≤ -m w), ← mul_pow,
        mul_comm, hmc, ← pow_mul]
    · simp [h]
    · rw [ite_eq_left h.le, ite_eq_right (by omega : ¬ 0 ≤ -m w), ← mul_pow, hmc, ← pow_mul]
  rw [archChar_def, archChar_def, mul_mul_mul_comm,
    show harmonicPoly p m x * harmonicPoly p (-m) x = ∏ w : InfinitePlace K,
      (normAtPlace w x : ℂ) ^ (2 * harmonicPlaceDeg p m w) from by
      rw [harmonicPoly_def, harmonicPoly_def, InfinitePlace.prod_eq_prod_mul_prod,
        mul_mul_mul_comm, h1, h2], ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  rw [harmonicPlaceDeg_neg, Pi.neg_apply, ← Complex.cpow_natCast,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hpos w).ne'),
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hpos w).ne'),
    show ((2 * harmonicPlaceDeg p m w : ℕ) : ℂ) + (-(harmonicPlaceDeg p m w : ℂ) +
      Complex.I * (mult w : ℂ) * (v w : ℂ) + (-(harmonicPlaceDeg p m w : ℂ) +
      Complex.I * (mult w : ℂ) * ((-v w : ℝ) : ℂ))) = 0 by push_cast; ring, Complex.cpow_zero]

/-- Trace-dual scaling of canonical weighted Mellin kernels and zero-mode constants: transferring
from the Euclidean dual lattice `mixedDual K L` of an ideal lattice `L = idealLattice K I_L` to an
integral ideal lattice `idealLattice K (mk0 K J_dual)` via `I_dual = α⁻¹ * J_dual`. -/
theorem dual_idealLattice_scaling
    (p : {w : InfinitePlace K // w.IsReal} → Bool) (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    (L : Submodule ℤ (mixedSpace K)) {I_L I_dual : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hL_eq : L = idealLattice K I_L)
    (hdual_fr : (I_dual : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I_L : FractionalIdeal (𝓞 K)⁰ K))
    (α : Kˣ) (J_dual : (Ideal (𝓞 K))⁰)
    (hI_eq : (I_dual : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((α⁻¹ : Kˣ) : K) *
        (FractionalIdeal.mk0 K J_dual : FractionalIdeal (𝓞 K)⁰ K))
    (c_dual : mixedSpace K → ℂ) :
    let a_inv_emb := mixedEmbedding K ((α⁻¹ : Kˣ) : K)
    let lamVec : realSpace K := fun w ↦ (mult w : ℝ) ^ 2 * normAtPlace w a_inv_emb ^ 2
    let D_dual := (surfacePart lamVec * ·) '' (unitFundamentalDomain K)⁻¹
    let C_dual : ℂ := (archWeight p (-m) (-v) lamVec)⁻¹ *
      ((∏ w : InfinitePlace K, (mult w : ℂ) ^ harmonicPlaceDeg p m w) *
        harmonicPoly p (-m) a_inv_emb)
    let c_J : idealLattice K (FractionalIdeal.mk0 K J_dual) → ℂ := fun x' ↦
      c_dual (traceToEuclidean K (a_inv_emb * x'.val))
    (∀ u > 0, weightedMellinKernel p m (-v) (unitFundamentalDomain K)⁻¹ (mixedDual K L)
        (fun ξ ↦ c_dual ξ.val) u =
      C_dual * weightedMellinKernel p (-m) (-v) D_dual
        (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_J (archNorm lamVec * u)) ∧
    weightedMellinConst p m (-v) (unitFundamentalDomain K)⁻¹ (mixedDual K L)
        (fun ξ ↦ c_dual ξ.val) =
      C_dual * weightedMellinConst p (-m) (-v) D_dual
        (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_J := by
  intro a_inv_emb lamVec D_dual C_dual c_J
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have hlam_pos (w : InfinitePlace K) : 0 < lamVec w :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))) 2)
      (sq_pos_of_pos <| by
        rw [normAtPlace_apply]; exact InfinitePlace.pos_iff.mpr (Units.ne_zero α⁻¹))
  have hrLam : 0 < archNorm lamVec := archNorm_pos hlam_pos
  set sLam : normOneSurface K := ⟨surfacePart lamVec, surfacePart_mem_normOneSurface hlam_pos⟩
  have harchW_ne : archWeight p (-m) (-v) lamVec ≠ 0 :=
    (archWeight_def p (-m) (-v) lamVec).symm ▸ Finset.prod_ne_zero_iff.mpr fun w _ ↦
      Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (hlam_pos w).ne'))
  have harchW_negm (y : realSpace K) : archWeight p m (-v) y = archWeight p (-m) (-v) y := by
    rw [archWeight_def, archWeight_def]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [harmonicPlaceDeg_neg]
  have hpre : surfaceMul sLam ⁻¹' (Subtype.val ⁻¹' D_dual) =
      Subtype.val ⁻¹' (unitFundamentalDomain K)⁻¹ := by
    ext x; simp only [Set.mem_preimage, surfaceMul_apply, D_dual]
    exact Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦
      mul_left_cancel₀ ((mem_normOneSurface.mp sLam.property).1 w).ne' (congrFun hab w)
  let e_dual : idealLattice K (FractionalIdeal.mk0 K J_dual) ≃ mixedDual K L :=
    Equiv.ofBijective
      (fun x' ↦ ⟨traceToEuclidean K (a_inv_emb * x'.val), by
        rw [hL_eq, mixedDual_idealLattice hdual_fr, Submodule.mem_map]
        obtain ⟨b, hb, hbx⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J_dual)).mp x'.property
        refine ⟨a_inv_emb * x'.val, (mem_idealLattice K I_dual).mpr ⟨((α⁻¹ : Kˣ) : K) * b, ?_,
          by rw [map_mul, hbx]⟩, rfl⟩
        change ((α⁻¹ : Kˣ) : K) * b ∈ (I_dual : FractionalIdeal (𝓞 K)⁰ K)
        rw [hI_eq, FractionalIdeal.mem_singleton_mul]; exact ⟨b, hb, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext <| by
          have hmul1 : mixedEmbedding K (α : K) * a_inv_emb = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          simpa [← mul_assoc, hmul1] using congrArg (mixedEmbedding K (α : K) * ·)
            ((traceToEuclidean K).injective (congrArg Subtype.val h)),
       fun ξ ↦ by
          obtain ⟨y, hy, hyξ⟩ := Submodule.mem_map.mp
            (by rw [← mixedDual_idealLattice hdual_fr, ← hL_eq]; exact ξ.property)
          obtain ⟨z, hz, rfl⟩ := (mem_idealLattice K I_dual).mp hy
          change z ∈ (I_dual : FractionalIdeal (𝓞 K)⁰ K) at hz
          rw [hI_eq, FractionalIdeal.mem_singleton_mul] at hz; obtain ⟨b, hb, rfl⟩ := hz
          exact ⟨⟨mixedEmbedding K b, (mem_idealLattice K _).mpr ⟨b, hb, rfl⟩⟩,
            Subtype.ext <| by
              change traceToEuclidean K (a_inv_emb * mixedEmbedding K b) = ξ.val
              rw [← map_mul]; exact hyξ⟩⟩
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have htheta (y : realSpace K) (hy : ∀ w, 0 < y w) :
        weightedLatticeTheta p m (-v) (mixedDual K L) (fun ξ ↦ c_dual ξ.val) y = C_dual *
          weightedLatticeTheta p (-m) (-v)
            (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_J (lamVec * y) := by
      rw [weightedLatticeTheta_def, weightedLatticeTheta_def, ← e_dual.tsum_eq, harchW_negm y]
      have hterm (x' : idealLattice K (FractionalIdeal.mk0 K J_dual)) :
          c_dual (e_dual x' : mixedSpace K) *
              archGaussianHarmonic p m y (e_dual x' : mixedSpace K) =
            ((∏ w : InfinitePlace K, (mult w : ℂ) ^ harmonicPlaceDeg p m w) *
              harmonicPoly p (-m) a_inv_emb) *
              (c_J x' * archGaussianHarmonic p (-m) (lamVec * y) x'.val) := by
        have hg_eq : archGaussian y (e_dual x' : mixedSpace K) =
            archGaussian (lamVec * y) x'.val := by
          rw [archGaussian_apply, archGaussian_apply]; congr 3
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          change y w * normAtPlace w (traceToEuclidean K (a_inv_emb * x'.val)) ^ 2 =
            (lamVec w * y w) * normAtPlace w x'.val ^ 2
          rw [normAtPlace_traceToEuclidean, map_mul]; dsimp only [lamVec]; ring
        rw [archGaussianHarmonic_apply, archGaussianHarmonic_apply, hg_eq]
        change c_dual (traceToEuclidean K (a_inv_emb * x'.val)) *
            (harmonicPoly p m (traceToEuclidean K (a_inv_emb * x'.val)) * _) = _
        rw [harmonicPoly_traceToEuclidean, harmonicPoly_mul]; dsimp only [c_J]; ring
      simp_rw [hterm, tsum_mul_left]; rw [archWeight_mul p (-m) (-v) hlam_pos hy]
      dsimp only [C_dual]; field_simp [harchW_ne]
    have hlam_scale (x : normOneSurface K) : lamVec * surfaceScale x.val u =
        surfaceScale (surfaceMul sLam x : realSpace K) (archNorm lamVec * u) := by
      ext w
      have hrp : archNorm lamVec ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hrLam _).ne'
      simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, sLam]
      change lamVec w * (x.val w * _) = (surfacePart lamVec w * x.val w) * _
      rw [surfacePart_apply _ hrLam.le w, Real.mul_rpow hrLam.le hu.le]; field_simp [hrp]
    rw [weightedMellinKernel_def, weightedMellinKernel_def,
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [htheta _ (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu), hlam_scale x]),
      integral_const_mul, ← hpre, (measurePreserving_surfaceMul sLam).setIntegral_preimage_emb
        (surfaceMul sLam).measurableEmbedding fun x : normOneSurface K ↦
          weightedLatticeTheta p (-m) (-v)
            (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_J
            (surfaceScale x.val (archNorm lamVec * u))]
  · have hdeg_neg : harmonicDeg p (-m) = harmonicDeg p m := by
      rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]; simp [Int.natAbs_neg]
    rw [weightedMellinConst_def, weightedMellinConst_def, hdeg_neg]
    by_cases hdeg : harmonicDeg p m = 0
    · rw [ite_eq_left hdeg, ite_eq_left hdeg]
      have hC_simp : C_dual = (archWeight p (-m) (-v) sLam.val)⁻¹ := by
        have hlam_sc : lamVec = surfaceScale sLam.val (archNorm lamVec) := funext fun w ↦ by
          rw [surfaceScale_apply, show (sLam : realSpace K) w = surfacePart lamVec w from rfl,
            surfacePart_apply _ hrLam.le w, one_div]
          exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrLam _).ne').symm
        dsimp only [C_dual]
        rw [Finset.prod_eq_one fun w _ ↦ by
              rw [harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w, pow_zero],
          harmonicPoly_eq_one_of_harmonicDeg_eq_zero (hdeg_neg ▸ hdeg), mul_one, mul_one]
        conv_lhs => rw [hlam_sc]
        rw [archWeight_surfaceScale_of_deg_zero (hdeg_neg ▸ hdeg) hnegv
            (mem_normOneSurface.mp sLam.property).1 hrLam]
      have hint_dual : ∫ x in Subtype.val ⁻¹' D_dual, archWeight p (-m) (-v) x.val ∂surfaceHaar K =
          archWeight p (-m) (-v) sLam.val *
            ∫ x in Subtype.val ⁻¹' (unitFundamentalDomain K)⁻¹,
              archWeight p m (-v) x.val ∂surfaceHaar K := by
        rw [← (measurePreserving_surfaceMul sLam).setIntegral_preimage_emb
            (surfaceMul sLam).measurableEmbedding
            (fun x : normOneSurface K ↦ archWeight p (-m) (-v) x.val), hpre, ← integral_const_mul]
        exact setIntegral_congr_fun (measurable_subtypeVal hD.inv.measurableSet) fun x _ ↦ by
          rw [surfaceMul_apply, archWeight_mul p (-m) (-v) (mem_normOneSurface.mp sLam.property).1
            (mem_normOneSurface.mp x.property).1, harchW_negm]
      have hWs_ne : archWeight p (-m) (-v) sLam.val ≠ 0 :=
        (archWeight_def p (-m) (-v) sLam.val).symm ▸ Finset.prod_ne_zero_iff.mpr fun w _ ↦
          Complex.cpow_ne_zero_iff.mpr
            (.inl (ofReal_ne_zero.mpr ((mem_normOneSurface.mp sLam.property).1 w).ne'))
      have hc0 : c_J 0 = c_dual 0 := by simp [c_J]
      rw [hc0, ZeroMemClass.coe_zero, hC_simp, hint_dual]; field_simp [hWs_ne]
    · simp [hdeg]

private lemma rpow_abs_exp_le {a x E e : ℝ} (ha1 : 1 ≤ a) (hax : a⁻¹ ≤ x) (hxa : x ≤ a)
    (he : |e| ≤ E) : x ^ e ≤ a ^ E := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr ha0) hax
  obtain ⟨hlo, hhi⟩ := abs_le.mp he
  rcases le_or_gt 0 e with he0 | he0
  · exact (Real.rpow_le_rpow hx0.le hxa he0).trans (Real.rpow_le_rpow_of_exponent_le ha1 hhi)
  · exact (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ha0) hax he0.le).trans <| by
      rw [Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)

private lemma rpow_abs_exp_bounds {a x E e : ℝ} (ha1 : 1 ≤ a) (hax : a⁻¹ ≤ x) (hxa : x ≤ a)
    (he : |e| ≤ E) : a ^ (-E) ≤ x ^ e ∧ x ^ e ≤ a ^ E := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr ha0) hax
  refine ⟨?_, rpow_abs_exp_le ha1 hax hxa he⟩
  have hup : x ^ (-e) ≤ a ^ E := rpow_abs_exp_le ha1 hax hxa (by rwa [abs_neg])
  rw [Real.rpow_neg hx0.le] at hup
  rw [Real.rpow_neg ha0.le, ← inv_inv (x ^ e)]
  exact inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hx0 e)) hup

omit [NumberField K] in
private theorem single_place_heckeGammaFactor_ratio_strip_bounds
    (p : {w : InfinitePlace K // w.IsReal} → Bool) (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (σ₁ σ₂ : ℝ) (w : InfinitePlace K) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, max 4 (2 * |v w| + 4) ≤ |t| →
      let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      let z₁ : ℂ := (mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)
      let z₂ : ℂ := (mult w : ℂ) * ((1 - s) - Complex.I * ((-v) w : ℂ)) +
        (harmonicPlaceDeg p (-m) w : ℂ)
      Gammaℝ z₁ ≠ 0 ∧ Gammaℝ z₂ ≠ 0 ∧
      c₁ * |t| ^ ((mult w : ℝ) * (1 / 2 - σ)) ≤ ‖Gammaℝ z₂ / Gammaℝ z₁‖ ∧
      ‖Gammaℝ z₂ / Gammaℝ z₁‖ ≤ c₂ * |t| ^ ((mult w : ℝ) * (1 / 2 - σ)) := by
  set μ : ℝ := (mult w : ℝ); set d : ℝ := (harmonicPlaceDeg p m w : ℝ)
  have hμ_pos : 0 < μ := by linarith [show 1 ≤ μ from one_le_mult]
  obtain ⟨g₁, g₂, hg₁, hg₂, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds
    (min ((μ * σ₁ + d) / 2) ((μ * (1 - σ₂) + d) / 2))
    (max ((μ * σ₂ + d) / 2) ((μ * (1 - σ₁) + d) / 2))
  set E : ℝ := μ * max |1 / 2 - σ₁| |1 / 2 - σ₂|
  set q := μ / (2 * Real.pi); set aq := max q q⁻¹
  have haq1 : 1 ≤ aq := (le_total 1 q).elim (fun h ↦ le_max_of_le_left h)
    fun h ↦ le_max_of_le_right ((one_le_inv₀ (by positivity)).mpr h)
  refine ⟨aq ^ (-E) * (g₁ / g₂) * (2 : ℝ) ^ (-E), by positivity,
    aq ^ E * (g₂ / g₁) * (2 : ℝ) ^ E, by positivity, fun σ hσ t ht ↦ ?_⟩
  intro s z₁ z₂
  have ht4 : 4 ≤ |t| := (le_max_left 4 _).trans ht
  have hv_le : |v w| ≤ |t| / 2 := by linarith [(le_max_right 4 _).trans ht]
  set b₁ : ℝ := μ * (t - v w) / 2
  have hb₁_abs : |b₁| = (μ / 2) * |t - v w| := by
    dsimp only [b₁]; rw [abs_div, abs_mul, abs_of_pos hμ_pos, abs_of_pos (zero_lt_two' ℝ)]; ring
  have htv_lo : (1 / 2 : ℝ) * |t| ≤ |t - v w| := by linarith [abs_sub_abs_le_abs_sub t (v w)]
  have htv_hi : |t - v w| ≤ 2 * |t| := (abs_sub t (v w)).trans (by linarith)
  have hb₁_ge : 1 ≤ |b₁| := by rw [hb₁_abs]; nlinarith [show 1 ≤ μ from one_le_mult]
  have hz1_half : z₁ / 2 = (((μ * σ + d) / 2 : ℝ) : ℂ) + (b₁ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z₁, s, μ, b₁, d]
  have hz2_half : z₂ / 2 = (((μ * (1 - σ) + d) / 2 : ℝ) : ℂ) + ((-b₁ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z₂, s, μ, b₁, d, harmonicPlaceDeg_neg]; ring
  have hB1 := hG ((μ * σ + d) / 2) ⟨le_trans (min_le_left _ _) (by nlinarith [hσ.1]),
    le_trans (by nlinarith [hσ.2]) (le_max_left _ _)⟩ b₁ hb₁_ge
  have hB2 := hG ((μ * (1 - σ) + d) / 2) ⟨le_trans (min_le_right _ _) (by nlinarith [hσ.2]),
    le_trans (by nlinarith [hσ.1]) (le_max_right _ _)⟩ (-b₁) (by rwa [abs_neg])
  rw [← hz1_half] at hB1; rw [← hz2_half, abs_neg] at hB2
  have hneG {z : ℂ} {a : ℝ} (h : g₁ * |b₁| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b₁| / 2) ≤
      ‖Complex.Gamma z‖) : Complex.Gamma z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at h
    linarith [show 0 < g₁ * |b₁| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b₁| / 2) by positivity]
  have hneR (z : ℂ) (hz : Complex.Gamma (z / 2) ≠ 0) : Gammaℝ z ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) hz
  set e : ℝ := μ * (1 / 2 - σ)
  have he_abs : |e| ≤ E := by
    rw [abs_mul, abs_of_pos hμ_pos]; exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [neg_abs_le (1 / 2 - σ₂), le_max_right |1 / 2 - σ₁| |1 / 2 - σ₂|, hσ.2],
       by linarith [le_abs_self (1 / 2 - σ₁), le_max_left |1 / 2 - σ₁| |1 / 2 - σ₂|, hσ.1]⟩)
      hμ_pos.le
  have hnorm_split : ‖Gammaℝ z₂ / Gammaℝ z₁‖ =
      Real.pi ^ (-e) * (‖Complex.Gamma (z₂ / 2)‖ / ‖Complex.Gamma (z₁ / 2)‖) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm, norm_mul, norm_div, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
    congr 2
    rw [show (-z₂ / 2).re = -(μ * (1 - σ) + d) / 2 by rw [neg_div, neg_re, hz2_half]; simp; ring,
      show (-z₁ / 2).re = -(μ * σ + d) / 2 by rw [neg_div, neg_re, hz1_half]; simp; ring]
    dsimp only [e]; ring
  have hpow_b : |b₁| ^ ((μ * (1 - σ) + d) / 2 - 1 / 2) / |b₁| ^ ((μ * σ + d) / 2 - 1 / 2) =
      (μ / 2) ^ e * |t - v w| ^ e := by
    rw [← Real.rpow_sub (by linarith : 0 < |b₁|),
      show (μ * (1 - σ) + d) / 2 - 1 / 2 - ((μ * σ + d) / 2 - 1 / 2) = e by dsimp only [e]; ring,
      hb₁_abs, Real.mul_rpow (half_pos hμ_pos).le (abs_nonneg _)]
  have hq_fac : Real.pi ^ (-e) * (μ / 2) ^ e = q ^ e := by
    rw [Real.rpow_neg Real.pi_pos.le, ← Real.inv_rpow Real.pi_pos.le,
      ← Real.mul_rpow (inv_nonneg.mpr Real.pi_pos.le) (half_pos hμ_pos).le]
    congr 1; dsimp only [q]; ring
  have hq_inv : aq⁻¹ ≤ q :=
    (inv_anti₀ (inv_pos.mpr (by positivity : 0 < q)) (le_max_right q q⁻¹)).trans_eq (inv_inv q)
  have hqb := rpow_abs_exp_bounds haq1 hq_inv (le_max_left q q⁻¹) he_abs
  have htv_rat := rpow_abs_exp_bounds one_le_two
    (by rw [one_div] at htv_lo; exact (le_div_iff₀ (by linarith)).mpr (by linarith))
    ((div_le_iff₀ (by linarith)).mpr htv_hi) he_abs
  have htv_eq : |t - v w| ^ e = (|t - v w| / |t|) ^ e * |t| ^ e := by
    rw [← Real.mul_rpow (by positivity) (abs_nonneg _), div_mul_cancel₀ _ (by linarith)]
  have hq_lo : (g₁ / g₂) * ((μ / 2) ^ e * |t - v w| ^ e) ≤
      ‖Complex.Gamma (z₂ / 2)‖ / ‖Complex.Gamma (z₁ / 2)‖ :=
    (div_le_div₀ (by positivity) hB2.1 (norm_pos_iff.mpr (hneG hB1.1)) hB1.2).trans_eq' <| by
      rw [← hpow_b]; field_simp
  have hq_hi : ‖Complex.Gamma (z₂ / 2)‖ / ‖Complex.Gamma (z₁ / 2)‖ ≤
      (g₂ / g₁) * ((μ / 2) ^ e * |t - v w| ^ e) :=
    (div_le_div₀ (by positivity) hB2.2 (by positivity) hB1.1).trans_eq <| by
      rw [← hpow_b]; field_simp
  refine ⟨hneR z₁ (hneG hB1.1), hneR z₂ (hneG hB2.1), ?_, ?_⟩
  · rw [hnorm_split]
    calc aq ^ (-E) * (g₁ / g₂) * (2 : ℝ) ^ (-E) * |t| ^ e
        = (g₁ / g₂) * (aq ^ (-E) * ((2 : ℝ) ^ (-E) * |t| ^ e)) := by ring
      _ ≤ (g₁ / g₂) * (q ^ e * ((|t - v w| / |t|) ^ e * |t| ^ e)) := by
          gcongr
          · exact hqb.1
          · exact htv_rat.1
      _ = Real.pi ^ (-e) * ((g₁ / g₂) * ((μ / 2) ^ e * |t - v w| ^ e)) := by
          rw [← htv_eq, ← hq_fac]; ring
      _ ≤ Real.pi ^ (-e) * (‖Complex.Gamma (z₂ / 2)‖ / ‖Complex.Gamma (z₁ / 2)‖) :=
          mul_le_mul_of_nonneg_left hq_lo (Real.rpow_pos_of_pos Real.pi_pos _).le
  · rw [hnorm_split]
    calc Real.pi ^ (-e) * (‖Complex.Gamma (z₂ / 2)‖ / ‖Complex.Gamma (z₁ / 2)‖)
        ≤ Real.pi ^ (-e) * ((g₂ / g₁) * ((μ / 2) ^ e * |t - v w| ^ e)) :=
          mul_le_mul_of_nonneg_left hq_hi (Real.rpow_pos_of_pos Real.pi_pos _).le
      _ = (g₂ / g₁) * (q ^ e * ((|t - v w| / |t|) ^ e * |t| ^ e)) := by
          rw [← hq_fac, ← htv_eq]; ring
      _ ≤ (g₂ / g₁) * (aq ^ E * ((2 : ℝ) ^ E * |t| ^ e)) := by
          gcongr
          · exact hqb.2
          · exact htv_rat.2
      _ = aq ^ E * (g₂ / g₁) * (2 : ℝ) ^ E * |t| ^ e := by ring

/-- **Uniform vertical Stirling bounds for `heckeGammaFactor` ratios**: for any infinity parameters
`(p, m, v)` and any compact real interval `[σ₁, σ₂]`, the ratio
`heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s` is nonvanishing and uniformly
comparable to `|Im s| ^ ([K : ℚ] * (1 / 2 - Re s))` for sufficiently large `|Im s|`. -/
theorem exists_heckeGammaFactor_ratio_strip_bounds
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (σ₁ σ₂ : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ T₀ ≥ 1,
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        heckeGammaFactor p m v s ≠ 0 ∧ heckeGammaFactor p (-m) (-v) (1 - s) ≠ 0 ∧
        c₁ * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) ≤
          ‖heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s‖ ∧
        ‖heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s‖ ≤
          c₂ * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) := by
  choose c₁ hc₁ c₂ hc₂ hplace using
    fun w : InfinitePlace K ↦ single_place_heckeGammaFactor_ratio_strip_bounds p m v σ₁ σ₂ w
  set T₀ : ℝ := 2 * (∑ w : InfinitePlace K, |v w|) + 4
  have hT₀_ge4 : 4 ≤ T₀ := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun w (_ : w ∈ Finset.univ) ↦ abs_nonneg (v w)]
  refine ⟨∏ w, c₁ w, Finset.prod_pos fun w _ ↦ hc₁ w, ∏ w, c₂ w, Finset.prod_pos fun w _ ↦ hc₂ w,
    T₀, by linarith, fun σ hσ t ht ↦ ?_⟩
  intro s
  have hw (w : InfinitePlace K) := hplace w σ hσ t (max_le (hT₀_ge4.trans ht) <| by
    linarith [Finset.single_le_sum (fun u _ ↦ abs_nonneg (v u)) (Finset.mem_univ w)])
  have hrat : ‖heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s‖ =
      ∏ w : InfinitePlace K, ‖Gammaℝ ((mult w : ℂ) * ((1 - s) - Complex.I * ((-v) w : ℂ)) +
          (harmonicPlaceDeg p (-m) w : ℂ)) /
        Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ))‖ := by
    rw [heckeGammaFactor_def, heckeGammaFactor_def, ← Finset.prod_div_distrib, norm_prod]
  have hpow : (∏ w : InfinitePlace K, |t| ^ ((mult w : ℝ) * (1 / 2 - σ))) =
      |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) := by
    rw [← Real.rpow_sum_of_pos (by linarith), ← Finset.sum_mul, sum_mult_eq_finrank]
  refine ⟨by rw [heckeGammaFactor_def, Finset.prod_ne_zero_iff]; exact fun w _ ↦ (hw w).1,
    by rw [heckeGammaFactor_def, Finset.prod_ne_zero_iff]; exact fun w _ ↦ (hw w).2.1, ?_, ?_⟩
  · rw [hrat, ← hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun w _ ↦ mul_nonneg (hc₁ w).le (Real.rpow_nonneg (abs_nonneg _) _))
      fun w _ ↦ (hw w).2.2.1
  · rw [hrat, ← hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ (hw w).2.2.2

end HeckeAnalytic
