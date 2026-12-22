module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.GridExponential.Basic
import TauCeti.Probability.BrownianMotion.GridExponential.Congruence
import TauCeti.Probability.BrownianMotion.GridExponential.Girsanov
import TauCeti.Probability.BrownianMotion.GridExponential.Limit
import TauCeti.Probability.BrownianMotion.GridExponential.Process
import TauCeti.Probability.BrownianMotion.GridExponential.Stability
import TauCeti.Probability.Moments.Determinacy

/-!
# Brownian Martingale Representation Theorem

This module proves the **Brownian Martingale Representation Theorem** on a finite horizon `[0, T]`
under standard Lean axioms on `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral` and
`TauCeti.BrownianIntegrable`, without ambient completeness or right-continuity hypotheses.

Given a continuous filtered Brownian motion `(ℱ, W, P)` satisfying
`ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T` (which uniformly covers `Filtration.natural`,
`(Filtration.natural W hmeas).ambientNullAugmentation P`, and
`(Filtration.natural W hmeas).nullAugment P`), every `ℱ T`-strongly measurable `ξ ∈ L²(P)` admits
a `((timeMeasure T).prod P)`-a.e. unique `Z ∈ BrownianIntegrable ℱ P` vanishing after `T` such that
$$\xi = \mathbb{E}[\xi] + \int_0^T Z_s \, \mathrm{d}W_s \quad P\text{-a.s.},$$
and hence `P[ξ | ℱ t] =ᵐ[P] E[ξ] + ∫_0^t Z_s dW_s` for all `t ≤ T`.

The proof proceeds in three Hilbert-space steps:
1. **Closedness**: the subspace `S ⊆ L²(P)` of functionals `c + ∫_0^T Z_s dW_s` is closed in
   `L²(P)` via Itô isometry, completeness of `L²((timeMeasure T).prod P)`, and an `EReal`-limsup
   predictable limit integrand.
2. **Grid exponentials**: the linear SDE `stochasticExp_eq_one_add_localItoIntegral_indist` and
   `L²` moment bounds place every deterministic `gridExponential` on `[0, T]` inside `S`.
3. **Vanishing orthogonal complement**: splitting an orthogonal `η = η⁺ - η⁻` and applying 1D MGF
   determinacy (`TauCeti.charFun_eq_of_mgf_eq`) with `Measure.ext_of_charFun` and Dynkin's π-λ
   theorem forces `∫_E η ∂P = 0` on `Filtration.natural W hmeas T`, hence on `ℱ T`, so `η =ᵐ[P] 0`.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.brownianIntegrable_ae_eq_of_itoIntegral_ae_eq`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eq_and_ae_eq_of_const_add_itoIntegral_ae_eq`
* `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_sub_integral_eq_of_repr`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_eq_sq_integral_add_of_repr`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_ae_eq_integral_add_itoIntegral_of_repr`
* `TauCeti.Probability.IsFilteredPreBrownianReal`:
  `exists_brownianIntegrable_ae_eq_integral_add_itoIntegral`,
  `exists_brownianIntegrable_condExp_ae_eq`, `exists_brownianIntegrable_martingale_ae_eq`
* `TauCeti.Probability.IsFilteredPreBrownianReal.martingaleReprIntegrand`,
  `martingaleReprIntegrand_def`, `brownianIntegrable_martingaleReprIntegrand`,
  `martingaleReprIntegrand_eq_zero_of_gt`, `martingaleReprIntegrand_ae_eq`,
  `martingaleReprIntegrand_condExp_ae_eq`, `martingaleReprIntegrand_ae_eq_of_repr`,
  `martingaleReprIntegrand_congr_ae`, `martingaleReprIntegrand_const_ae_eq`,
  `martingaleReprIntegrand_add_ae_eq`, `martingaleReprIntegrand_const_mul_ae_eq`
* `TauCeti.Probability.IsFilteredPreBrownianReal.exists_brownianIntegrable_natural`,
  `exists_brownianIntegrable_ambientNullAugmentation_natural`
* `ProbabilityTheory.exists_brownian_martingale_repr_terminal`,
  `ProbabilityTheory.exists_not_representable_enlarged_filtration`

## References

* R. Vilela Mendes, *The fractional volatility model and rough volatility*, arXiv:2206.02205
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Private Helpers: Closedness, Exponential Martingales, and Orthogonality -/

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma brownianIntegrable_add {H K : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (H + K) :=
  ⟨hH.isStronglyPredictable.add hK.isStronglyPredictable, fun T ↦ by
    have hfun : Function.uncurry (H + K) = Function.uncurry H + Function.uncurry K := rfl
    rw [hfun]; exact (hH.memLp T).add (hK.memLp T)⟩

private lemma brownianIntegrable_zero [IsProbabilityMeasure P] :
    BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
  ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩

private def reprSubmodule (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {x : Lp ℝ 2 P | ∃ (c : ℝ) (Z : ℝ≥0 → Ω → ℝ),
    BrownianIntegrable ℱ P Z ∧ (x : Ω → ℝ) =ᵐ[P] fun ω ↦ c + hW.itoIntegral Z T ω}
  zero_mem' := by
    have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
    refine ⟨0, 0, brownianIntegrable_zero, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 P, (hW.itoIntegral_zero_indist hc).ae_eq_eval T] with ω h0 hI
    rw [h0, hI]; simp
  add_mem' := by
    rintro x y ⟨c₁, Z₁, hZ₁, hx⟩ ⟨c₂, Z₂, hZ₂, hy⟩
    refine ⟨c₁ + c₂, Z₁ + Z₂, brownianIntegrable_add hZ₁ hZ₂, ?_⟩
    filter_upwards [Lp.coeFn_add x y, hx, hy,
      (hW.itoIntegral_add_indist hc hZ₁ hZ₂).ae_eq_eval T] with ω hadd h1 h2 hI
    simp only [Pi.add_apply] at hadd hI
    rw [hadd, h1, h2, hI]; ring
  smul_mem' := by
    rintro r x ⟨c, Z, hZ, hx⟩
    refine ⟨r * c, fun t ω ↦ r * Z t ω, hZ.const_mul r, ?_⟩
    filter_upwards [Lp.coeFn_smul r x, hx,
      (hW.itoIntegral_const_mul_indist hc hZ r).ae_eq_eval T] with ω hsmul h1 hI
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul, h1, hI]; ring

/-- Extracting a `BrownianIntegrable` predictable limit vanishing after `T` from an `L²` limit
of `BrownianIntegrable` integrands on `((timeMeasure T).prod P)`. -/
private lemma exists_brownianIntegrable_ae_eq_of_tendsto_eLpNorm [IsProbabilityMeasure P]
    {T : ℝ≥0} {Z : ℕ → ℝ≥0 → Ω → ℝ} (hZ : ∀ k, BrownianIntegrable ℱ P (Z k))
    {g : Lp ℝ 2 ((timeMeasure T).prod P)}
    (hg_eLp : Tendsto (fun k ↦ eLpNorm (Function.uncurry (Z k) - (g : ℝ≥0 × Ω → ℝ)) 2
      ((timeMeasure T).prod P)) atTop (𝓝 0)) :
    ∃ ZLim : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P ZLim ∧
      Function.uncurry ZLim =ᵐ[(timeMeasure T).prod P] (g : ℝ≥0 × Ω → ℝ) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  obtain ⟨φ, _, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hg_eLp).exists_seq_tendsto_ae
  let ZLim : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if t ≤ T then (Filter.limsup (fun j ↦ (Z (φ j) t ω : EReal)) atTop).toReal else 0
  have hZLim_pred : IsStronglyPredictable ℱ ZLim := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hmeas_seq (j : ℕ) : Measurable (fun q : ℝ≥0 × Ω ↦ (Z (φ j) q.1 q.2 : EReal)) :=
      continuous_coe_real_ereal.measurable.comp (hZ (φ j)).isStronglyPredictable.measurable
    have hmeas_lim : Measurable
        (fun q : ℝ≥0 × Ω ↦ (Filter.limsup (fun j ↦ (Z (φ j) q.1 q.2 : EReal)) atTop).toReal) :=
      (Measurable.limsup hmeas_seq).ereal_toReal
    exact (Measurable.ite (ℱ.measurable_fst_predictable measurableSet_Iic)
      hmeas_lim measurable_const).stronglyMeasurable
  have hZLim_ae : Function.uncurry ZLim =ᵐ[μ] (g : ℝ≥0 × Ω → ℝ) := by
    have hnull : μ ((Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    have hle_ae : ∀ᵐ q ∂μ, q.1 ≤ T := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
      exact (by by_contra hnot; exact hq ⟨hnot, trivial⟩ : q.1 ∈ Ioc 0 T).2
    filter_upwards [hφ_ae, hle_ae] with q hlim hqle
    change (if q.1 ≤ T then (Filter.limsup (fun j ↦ (Z (φ j) q.1 q.2 : EReal)) atTop).toReal
      else 0) = g q
    have hlim_e : Tendsto (fun j ↦ (Z (φ j) q.1 q.2 : EReal)) atTop (𝓝 (g q : EReal)) :=
      (continuous_coe_real_ereal.tendsto (g q)).comp hlim
    rw [ite_eq_left hqle, hlim_e.limsup_eq, EReal.toReal_coe]
  refine ⟨ZLim, ⟨hZLim_pred, fun S' ↦ ?_⟩, hZLim_ae⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def,
    memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  have hg_mem : MemLp (Function.uncurry ZLim) 2 μ := (Lp.memLp g).ae_eq hZLim_ae.symm
  have haesm (S'' : ℝ≥0) :
      AEStronglyMeasurable (Function.uncurry ZLim) ((timeMeasure S'').prod P) :=
    (hZLim_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine lt_of_le_of_lt ?_ hg_mem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm S'),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm T)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hsub_meas : ((timeMeasure S').prod P).restrict (Iic T ×ˢ Set.univ) ≤ μ := by
    rw [← Measure.prod_restrict]
    refine Measure.prod_mono ?_ Measure.restrict_le_self
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S') (s' := Ioc 0 T)
      (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
  calc ∫⁻ q, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂((timeMeasure S').prod P)
      = ∫⁻ q in Iic T ×ˢ Set.univ, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂((timeMeasure S').prod P) := by
        symm
        refine setLIntegral_eq_of_support_subset fun q hq ↦ ?_
        rw [Set.mem_prod]
        refine ⟨?_, trivial⟩
        simp only [Function.mem_support, ne_eq] at hq
        by_contra hnot; apply hq
        have hnot' : ¬ q.1 ≤ T := hnot
        have h0 : Function.uncurry ZLim q = 0 := by
          change (if q.1 ≤ T then _ else 0) = 0; rw [ite_eq_right hnot']
        rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    _ ≤ ∫⁻ q, ‖Function.uncurry ZLim q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ :=
        lintegral_mono' hsub_meas le_rfl

/-- Step 1: The representable subspace `reprSubmodule hW hc T` is closed in `Lp ℝ 2 P`. -/
private lemma isClosed_reprSubmodule (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) :
    IsClosed (reprSubmodule hW hc T : Set (Lp ℝ 2 P)) := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← isSeqClosed_iff_isClosed]
  intro x y hx htend
  have hex (k : ℕ) : ∃ p : ℝ × (ℝ≥0 → Ω → ℝ), BrownianIntegrable ℱ P p.2 ∧
      ((x k : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ p.1 + hW.itoIntegral p.2 T ω := by
    obtain ⟨c, Z, hZ, hEq⟩ := hx k; exact ⟨⟨c, Z⟩, hZ, hEq⟩
  choose p hp_bi hp_eq using hex
  let c (k : ℕ) : ℝ := (p k).1
  let Z (k : ℕ) : ℝ≥0 → Ω → ℝ := (p k).2
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hone_ae : (oneLp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hc_eq (k : ℕ) : c k = ∫ ω, (x k : Ω → ℝ) ω ∂P := by
    rw [integral_congr_ae (hp_eq k),
      integral_add (integrable_const _)
        ((hW.memLp_itoIntegral hc (hp_bi k) T).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hW.integral_itoIntegral_eq_zero hc (hp_bi k) T, add_zero]
  have hinner_eq (u : Lp ℝ 2 P) : ⟪oneLp, u⟫_ℝ = ∫ ω, (u : Ω → ℝ) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae (hone_ae.mono fun ω h1 ↦ ?_)
    dsimp only at h1 ⊢
    rw [h1, RCLike.inner_apply, conj_trivial, mul_one]
  let cLim : ℝ := ∫ ω, (y : Ω → ℝ) ω ∂P
  have hc_tend : Tendsto c atTop (𝓝 cLim) := by
    have hcont : Continuous (fun u : Lp ℝ 2 P ↦ ⟪oneLp, u⟫_ℝ) :=
      continuous_const.inner continuous_id
    change Tendsto c atTop (𝓝 (∫ ω, (y : Ω → ℝ) ω ∂P))
    rw [← hinner_eq y]
    exact ((hcont.tendsto y).comp htend).congr fun k ↦ (hinner_eq (x k)).trans (hc_eq k).symm
  let ILp (k : ℕ) : Lp ℝ 2 P :=
    (hW.memLp_itoIntegral hc (hp_bi k) T).toLp (hW.itoIntegral (Z k) T)
  have hILp_eq (k : ℕ) : ILp k = x k - c k • oneLp := by
    apply Lp.ext
    filter_upwards [hp_eq k, (hW.memLp_itoIntegral hc (hp_bi k) T).coeFn_toLp,
      Lp.coeFn_sub (x k) (c k • oneLp), Lp.coeFn_smul (c k) oneLp, hone_ae]
      with ω hxk hI hsub hsmul h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
    rw [hI, hsub, hxk, hsmul, h1]; ring
  have hILp_tend : Tendsto ILp atTop (𝓝 (y - cLim • oneLp)) :=
    (htend.sub (hc_tend.smul (tendsto_const_nhds (x := oneLp)))).congr fun k ↦ (hILp_eq k).symm
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  let gLp (k : ℕ) : Lp ℝ 2 μ :=
    ((hp_bi k).memLp_timeMeasure T).toLp (Function.uncurry (Z k))
  have hdist_eq (m k : ℕ) : dist (gLp m) (gLp k) = dist (ILp m) (ILp k) := by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    have hsub_g : ((gLp m - gLp k : Lp ℝ 2 μ) : ℝ≥0 × Ω → ℝ) =ᵐ[μ]
        Function.uncurry (Z m - Z k) := by
      filter_upwards [Lp.coeFn_sub (gLp m) (gLp k),
        ((hp_bi m).memLp_timeMeasure T).coeFn_toLp,
        ((hp_bi k).memLp_timeMeasure T).coeFn_toLp] with q hsub hm hk
      simp only [Pi.sub_apply] at hsub; rw [hsub, hm, hk]; rfl
    have hsub_I : ((ILp m - ILp k : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        hW.itoIntegral (Z m - Z k) T := by
      filter_upwards [Lp.coeFn_sub (ILp m) (ILp k),
        (hW.memLp_itoIntegral hc (hp_bi m) T).coeFn_toLp,
        (hW.memLp_itoIntegral hc (hp_bi k) T).coeFn_toLp,
        (hW.itoIntegral_sub_indist hc (hp_bi m) (hp_bi k)).ae_eq_eval T] with ω hsub hm hk hI
      simp only [Pi.sub_apply] at hsub hI; rw [hsub, hm, hk, hI]
    rw [eLpNorm_congr_ae hsub_g, eLpNorm_congr_ae hsub_I,
      hW.eLpNorm_itoIntegral_eq hc ((hp_bi m).sub (hp_bi k)) T]
  have hg_cauchy : CauchySeq gLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hILp_tend.cauchySeq ε hε
    exact ⟨N, fun m hm k hk ↦ by rw [hdist_eq]; exact hN m hm k hk⟩
  obtain ⟨g, hg_tend⟩ := cauchySeq_tendsto_of_complete hg_cauchy
  have hg_eLp : Tendsto (fun k ↦ eLpNorm (Function.uncurry (Z k) - (g : ℝ≥0 × Ω → ℝ)) 2 μ)
      atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' gLp g).mp hg_tend).congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [((hp_bi k).memLp_timeMeasure T).coeFn_toLp] with q hq
    change (gLp k : ℝ≥0 × Ω → ℝ) q - g q = Z k q.1 q.2 - g q; rw [hq]; rfl
  obtain ⟨ZLim, hZLim_bi, hZLim_ae⟩ :=
    exists_brownianIntegrable_ae_eq_of_tendsto_eLpNorm hp_bi hg_eLp
  have hILim_tend : Tendsto (fun k ↦ eLpNorm
      (hW.itoIntegral (Z k) T - hW.itoIntegral ZLim T) 2 P) atTop (𝓝 0) := by
    refine hg_eLp.congr fun k ↦ ?_
    have hIsub : hW.itoIntegral (Z k) T - hW.itoIntegral ZLim T =ᵐ[P]
        hW.itoIntegral (Z k - ZLim) T :=
      ((hW.itoIntegral_sub_indist hc (hp_bi k) hZLim_bi).ae_eq_eval T).symm
    rw [eLpNorm_congr_ae hIsub, hW.eLpNorm_itoIntegral_eq hc ((hp_bi k).sub hZLim_bi) T]
    refine eLpNorm_congr_ae (hZLim_ae.mono fun q hq ↦ ?_)
    change Z k q.1 q.2 - g q = Z k q.1 q.2 - ZLim q.1 q.2
    have hq' : ZLim q.1 q.2 = g q := hq
    rw [hq']
  have hILp_eLp : Tendsto (fun k ↦ eLpNorm
      (hW.itoIntegral (Z k) T - ((y - cLim • oneLp : Lp ℝ 2 P) : Ω → ℝ)) 2 P) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' ILp (y - cLim • oneLp)).mp hILp_tend).congr fun k ↦
      eLpNorm_congr_ae ?_
    filter_upwards [(hW.memLp_itoIntegral hc (hp_bi k) T).coeFn_toLp] with ω hω
    change (ILp k : Ω → ℝ) ω - _ = hW.itoIntegral (Z k) T ω - _; rw [hω]
  have hI_ae : ((y - cLim • oneLp : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] hW.itoIntegral ZLim T :=
    ae_eq_of_tendsto_eLpNorm_two (fun k ↦ hW.memLp_itoIntegral hc (hp_bi k) T)
      (Lp.memLp (y - cLim • oneLp)) (hW.memLp_itoIntegral hc hZLim_bi T) hILp_eLp hILim_tend
  refine ⟨cLim, ZLim, hZLim_bi, ?_⟩
  filter_upwards [hI_ae, Lp.coeFn_sub y (cLim • oneLp), Lp.coeFn_smul cLim oneLp, hone_ae]
    with ω hI hsub hsmul h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
  rw [h1, mul_one] at hsmul
  linarith

private lemma abs_simpleHolding_const_le {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (c : ℕ → ℝ) (s : ℝ≥0) (ω : Ω) :
    |simpleHolding τ n (fun j _ ↦ c j) s ω| ≤ ∑ j ∈ range n, |c j| := by
  by_cases hex : ∃ j ∈ range n, s ∈ Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, hsj⟩ := hex
    rw [simpleHolding_of_mem_Ioc (hτ.monotoneOn _) (Finset.mem_range.mp hj) hsj ω]
    exact Finset.single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _) hj
  · rw [show simpleHolding τ n (fun j _ ↦ c j) s ω = 0 by
      rw [simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hsj ↦ hex ⟨j, hj, hsj⟩) _,
      abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma brownianIntegrable_stochasticExp_mul_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    BrownianIntegrable ℱ P (fun s ω ↦ hW.stochasticExp H s ω * H s ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb p.1 p.2)⟩
  have hH_loc := hH_bi.locallyBrownianIntegrable
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ hW.stochasticExp H s ω * H s ω) :=
    (hW.isStronglyPredictable_stochasticExp hH_pred).mul hH_pred
  refine ⟨hpred, fun u ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def,
    memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable]
  have hqv (s : ℝ≥0) (hs : s ≤ u) : ∀ᵐ ω ∂P, itoQuadVar H s ω ≤ K ^ 2 * (u : ℝ) :=
    hH_loc.ae_integrableOn_sq.mono fun ω hsq ↦ by
      rw [itoQuadVar_apply]
      calc ∫ r in Ioc 0 s, (H r ω) ^ 2 ∂nnvolume
          ≤ ∫ _ in Ioc 0 s, K ^ 2 ∂nnvolume :=
            setIntegral_mono_on (hsq s)
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun r _ ↦ sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hHb r ω)
        _ = K ^ 2 * (s : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, mul_comm]
        _ ≤ K ^ 2 * (u : ℝ) :=
            mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (sq_nonneg K)
  have hZ_lint (s : ℝ≥0) (hs : s ≤ u) :
      ∫⁻ ω, ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ))) := by
    have hmp := hW.memLp_stochasticExp_of_itoQuadVar_le hc hH_loc (hqv s hs) (p := 2) one_le_two
    have hmem2 : MemLp (hW.stochasticExp H s) 2 P := by
      simpa only [ENNReal.ofReal_ofNat] using hmp.1
    have hcongr : ∫⁻ ω, ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((hW.stochasticExp H s ω) ^ 2) ∂P := lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg H s ω), ENNReal.rpow_two,
        ENNReal.ofReal_pow (hW.stochasticExp_nonneg H s ω) 2]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hmem2.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    have hbd : ∫ ω, (hW.stochasticExp H s ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (u : ℝ)) := by
      simpa [show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num] using hmp.2
    exact ENNReal.ofReal_le_ofReal hbd
  have hprod_lt : ∫⁻ q, ‖hW.stochasticExp H q.1 q.2 * H q.1 q.2‖ₑ ^ (2 : ℝ)
      ∂((timeMeasure u).prod P) < ∞ := by
    have hmeas_e : Measurable
        (fun q : ℝ≥0 × Ω ↦ ‖hW.stochasticExp H q.1 q.2 * H q.1 q.2‖ₑ ^ (2 : ℝ)) :=
      ((hpred.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const (2 : ℝ)
    rw [lintegral_prod _ hmeas_e.aemeasurable]
    have hnull : (timeMeasure u) (Ioc 0 u)ᶜ = 0 := by
      rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty]
    have hle : ∫⁻ s, (∫⁻ ω, ‖hW.stochasticExp H s ω * H s ω‖ₑ ^ (2 : ℝ) ∂P) ∂timeMeasure u ≤
        ∫⁻ _s, ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ)))
          ∂timeMeasure u := by
      have hae_s : ∀ᵐ s ∂timeMeasure u, s ∈ Ioc 0 u := mem_ae_iff.mpr hnull
      refine lintegral_mono_ae ?_
      filter_upwards [hae_s] with s hs
      have hsu : s ≤ u := hs.2
      calc ∫⁻ ω, ‖hW.stochasticExp H s ω * H s ω‖ₑ ^ (2 : ℝ) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (K ^ 2) * ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ two_pos.le, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
              sq_abs]
            exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hHb s ω))
        _ = ENNReal.ofReal (K ^ 2) * ∫⁻ ω, ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P :=
            lintegral_const_mul _ (((hW.stronglyAdapted_stochasticExp hH_pred s).mono
              (ℱ.le s)).measurable.eNorm.pow_const _)
        _ ≤ ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ))) :=
            mul_le_mul_of_nonneg_left (hZ_lint s hsu) bot_le
    refine hle.trans_lt ?_
    rw [lintegral_const, timeMeasure_def, Measure.restrict_apply_univ, ← nnvolume_def, nnvolume_Ioc,
      tsub_zero]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.coe_lt_top
  simpa only [ENNReal.toReal_ofNat, Function.uncurry_def] using
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hprod_lt.ne

/-- Step 2: Every deterministic grid exponential on `[0, T]` lies in the representable subspace. -/
private lemma gridExponential_eq_one_add_itoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T) (c : ℕ → ℝ) :
    ∃ G : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P G ∧
      gridExponential τ (fun j _ ↦ c j) W n =ᵐ[P] fun ω ↦ 1 + hW.itoIntegral G T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := simpleHolding τ n (fun j _ ↦ c j)
  let K : ℝ := ∑ j ∈ range n, |c j|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hHb : ∀ s ω, |H s ω| ≤ K := abs_simpleHolding_const_le hτ_mono c
  have hH_bi : BrownianIntegrable ℱ P H :=
    brownianIntegrable_simpleHolding (fun _ _ ↦ stronglyMeasurable_const)
      (fun j _ ↦ memLp_const (c j))
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ hW.stochasticExp H s ω * H s ω
  have hG_bi : BrownianIntegrable ℱ P G :=
    brownianIntegrable_stochasticExp_mul_of_bdd hW hc hH_bi.isStronglyPredictable hK0 hHb
  refine ⟨G, hG_bi, ?_⟩
  have hsde := (hW.stochasticExp_eq_one_add_localItoIntegral_indist hc
    hH_bi.locallyBrownianIntegrable).ae_eq_eval T
  have hlocG := (hW.localItoIntegral_eq_itoIntegral_indist hc hG_bi).ae_eq_eval T
  have hlocH := (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval T
  have hsimp := (hW.itoIntegral_simpleHolding_indist hc (n := n) (hτ_mono.monotoneOn (Set.Iic n))
    (fun _ _ ↦ stronglyMeasurable_const) (fun j _ ↦ memLp_const (c j))).ae_eq_eval T
  filter_upwards [hsde, hlocG, hlocH, hsimp] with ω h1 h2 h3 h4
  rw [← h2, ← h1, hW.stochasticExp_apply, h3, h4, itoQuadVar_apply, nnvolume_def,
    setIntegral_sq_simpleHolding (hτ_mono.monotoneOn (Set.Iic n)), simpleGains_def,
    gridExponential_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < n := Finset.mem_range.mp hj
  have h1 : τ j ≤ T := (hτ_mono hj'.le).trans hτ_le
  have h2 : τ (j + 1) ≤ T := (hτ_mono hj').trans hτ_le
  rw [min_eq_left h1, min_eq_left h2, min_eq_left (NNReal.coe_le_coe.mpr h1),
    min_eq_left (NNReal.coe_le_coe.mpr h2)]
  ring

private lemma memLp_exp_sum_and_integral_mul_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {η : Ω → ℝ} (hη2 : MemLp η 2 P)
    (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z, BrownianIntegrable ℱ P Z → ∫ ω, η ω * hW.itoIntegral Z T ω ∂P = 0)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T) (c : ℕ → ℝ) :
    MemLp (fun ω ↦ Real.exp (∑ j ∈ range n, c j * (W (τ (j + 1)) ω - W (τ j) ω))) 2 P ∧
      ∫ ω, η ω * Real.exp (∑ j ∈ range n, c j * (W (τ (j + 1)) ω - W (τ j) ω)) ∂P = 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Q : ℝ := ∑ j ∈ range n, c j ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2
  let K : ℝ := ∑ j ∈ range n, |c j|
  let θ : ℕ → Ω → ℝ := fun j _ ↦ if j < n then c j else 0
  have hθ_bdd (j : ℕ) : ∀ᵐ ω ∂P, |θ j ω| ≤ K := .of_forall fun _ ↦ by
    dsimp only [θ]
    split_ifs with hj
    · exact Finset.single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hj)
    · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hgrid_eq (ω : Ω) :
      gridExponential τ θ W n ω =
        Real.exp (-Q) * Real.exp (∑ j ∈ range n, c j * (W (τ (j + 1)) ω - W (τ j) ω)) := by
    rw [gridExponential_def, ← Real.exp_add]
    congr 1; dsimp only [Q, θ]; rw [Finset.sum_sub_distrib]
    have h1 : ∑ j ∈ range n, (if j < n then c j else 0) * (W (τ (j + 1)) ω - W (τ j) ω) =
        ∑ j ∈ range n, c j * (W (τ (j + 1)) ω - W (τ j) ω) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]
    have h2 : ∑ j ∈ range n, (if j < n then c j else 0) ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2 =
        ∑ j ∈ range n, c j ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]
    rw [h1, h2]; ring
  have hexp_eq (ω : Ω) :
      Real.exp (∑ j ∈ range n, c j * (W (τ (j + 1)) ω - W (τ j) ω)) =
        Real.exp Q * gridExponential τ θ W n ω := by
    rw [hgrid_eq ω, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hgrid_L2 : MemLp (gridExponential τ θ W n) 2 P :=
    hW.memLp_two_gridExponential (hτ_mono.monotoneOn _) (fun _ _ ↦ measurable_const)
      (fun j _ ↦ hθ_bdd j)
  refine ⟨by simpa only [← hexp_eq] using hgrid_L2.const_mul (Real.exp Q), ?_⟩
  obtain ⟨G, hG_bi, hG_ae⟩ := gridExponential_eq_one_add_itoIntegral hW hc hτ_mono hτ_le c
  have hgrid_θ_eq : gridExponential τ θ W n = gridExponential τ (fun j _ ↦ c j) W n := by
    ext ω; rw [gridExponential_def, gridExponential_def]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by simp [θ, Finset.mem_range.mp hj]
  have hint_grid : ∫ ω, η ω * gridExponential τ θ W n ω ∂P = 0 := by
    rw [hgrid_θ_eq]
    have hae : (fun ω ↦ η ω * gridExponential τ (fun j _ ↦ c j) W n ω) =ᵐ[P]
        fun ω ↦ η ω + η ω * hW.itoIntegral G T ω :=
      hG_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring
    have hmul_int : Integrable (fun ω ↦ η ω * hW.itoIntegral G T ω) P :=
      hη2.integrable_mul (hW.memLp_itoIntegral hc hG_bi T)
    rw [integral_congr_ae hae,
      integral_add (hη2.integrable one_le_two) hmul_int,
      hη_const, hη_ito G hG_bi, add_zero]
  have : (fun ω ↦ η ω * Real.exp (∑ j ∈ range n, c j * (W (τ (j + 1)) ω - W (τ j) ω))) =
      fun ω ↦ Real.exp Q * (η ω * gridExponential τ θ W n ω) := by
    ext ω; rw [hexp_eq ω]; ring
  rw [this, integral_const_mul, hint_grid, mul_zero]

/-- Step 3a: For any monotone grid on `[0, T]`, `η dP` vanishes on every increment cylinder. -/
private lemma setIntegral_preimage_increments_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z, BrownianIntegrable ℱ P Z → ∫ ω, η ω * hW.itoIntegral Z T ω ∂P = 0)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : τ n ≤ T)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    let ΔW : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ WithLp.toLp 2 (fun j : Fin n ↦ W (τ (j.val + 1)) ω - W (τ j.val) ω)
    ∫ ω in ΔW ⁻¹' B, η ω ∂P = 0 := by
  intro ΔW
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ηp : Ω → ℝ := fun ω ↦ max (η ω) 0
  let ηm : Ω → ℝ := fun ω ↦ max (-η ω) 0
  have hηp_L2 : MemLp ηp 2 P := hη2.sup (memLp_const 0)
  have hηm_L2 : MemLp ηm 2 P := hη2.neg.sup (memLp_const 0)
  have hηp_int : Integrable ηp P := hηp_L2.integrable one_le_two
  have hηm_int : Integrable ηm P := hηm_L2.integrable one_le_two
  let dp : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (ηp ω)
  let dm : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (ηm ω)
  have hdp_aem : AEMeasurable dp P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hηp_int.aemeasurable
  have hdm_aem : AEMeasurable dm P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hηm_int.aemeasurable
  let Pp : Measure Ω := P.withDensity dp
  let Pm : Measure Ω := P.withDensity dm
  have hPp_fin : IsFiniteMeasure Pp := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hηp_int (.of_forall fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have hPm_fin : IsFiniteMeasure Pm := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hηm_int (.of_forall fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have hΔW_meas : Measurable ΔW :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ (hmeas (τ (j.val + 1))).measurable.sub
        (hmeas (τ j.val)).measurable)
  have hsplit_pt (ω : Ω) : ηp ω - ηm ω = η ω := by
    dsimp only [ηp, ηm]
    by_cases h : 0 ≤ η ω
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · push Not at h; rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]; ring
  have hchar : charFun (Pp.map ΔW) = charFun (Pm.map ΔW) := by
    ext v
    rw [charFun_map_eq_charFun_map_inner_one hΔW_meas.aemeasurable v,
      charFun_map_eq_charFun_map_inner_one hΔW_meas.aemeasurable v]
    let X : Ω → ℝ := fun ω ↦ ⟪ΔW ω, v⟫_ℝ
    have hX_meas : Measurable X :=
      (continuous_id.inner continuous_const).measurable.comp hΔW_meas
    have hX_eq (ω : Ω) : X ω = ∑ j ∈ range n,
        (if h : j < n then v ⟨j, h⟩ else 0) * (W (τ (j + 1)) ω - W (τ j) ω) := by
      dsimp only [X, ΔW]
      rw [PiLp.inner_apply]
      have hterm (i : Fin n) :
          ⟪(WithLp.toLp 2 fun j : Fin n ↦ W (τ (j.val + 1)) ω - W (τ j.val) ω).ofLp i, v.ofLp i⟫_ℝ =
            (if h : i.val < n then v ⟨i.val, h⟩ else 0) * (W (τ (i.val +
                1)) ω - W (τ i.val) ω) := by
        simp only [i.isLt, ↓reduceDIte, RCLike.inner_apply, conj_trivial]
      simp_rw [hterm]
      exact Fin.sum_univ_eq_sum_range
        (fun j ↦ (if h : j < n then v ⟨j, h⟩ else 0) * (W (τ (j + 1)) ω - W (τ j) ω)) n
    have hexp_all (t : ℝ) :
        MemLp (fun ω ↦ Real.exp (t * X ω)) 2 P ∧
          ∫ ω, η ω * Real.exp (t * X ω) ∂P = 0 := by
      let ct : ℕ → ℝ := fun j ↦ t * (if h : j < n then v ⟨j, h⟩ else 0)
      have hsum_eq (ω : Ω) : t * X ω = ∑ j ∈ range n, ct j * (W (τ (j + 1)) ω - W (τ j) ω) := by
        rw [hX_eq ω, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [ct]; ring
      simpa only [← hsum_eq] using
        memLp_exp_sum_and_integral_mul_eq_zero hW hc hη2 hη_const hη_ito hτ_mono hτ_le ct
    have hcont_exp (t : ℝ) : Continuous (fun x : ℝ ↦ Real.exp (t * x)) := by fun_prop
    have hmem_exp (t : ℝ) : t ∈ integrableExpSet id (Pp.map X) := by
      change Integrable (fun x : ℝ ↦ Real.exp (t * x)) (Pp.map X)
      rw [integrable_map_measure (hcont_exp t).aestronglyMeasurable hX_meas.aemeasurable]
      refine (integrable_withDensity_iff_integrable_smul₀' hdp_aem
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
      exact (hηp_L2.integrable_mul (hexp_all t).1).congr (.of_forall fun ω ↦ by
        dsimp only [dp, ηp, Pi.mul_apply, Function.comp_apply]
        rw [ENNReal.toReal_ofReal (le_max_right (η ω) 0), smul_eq_mul])
    have h0_int : (0 : ℝ) ∈ interior (integrableExpSet id (Pp.map X)) := by
      rw [show integrableExpSet id (Pp.map X) = Set.univ from eq_univ_of_forall hmem_exp,
        interior_univ]
      trivial
    have hmgf_eq : mgf id (Pp.map X) = mgf id (Pm.map X) := by
      ext t
      rw [mgf, mgf]
      simp only [id_eq]
      rw [integral_map hX_meas.aemeasurable (hcont_exp t).aestronglyMeasurable,
        integral_map hX_meas.aemeasurable (hcont_exp t).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hdp_aem
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul₀ hdm_aem
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hp_eq : (fun ω ↦ (dp ω).toReal • Real.exp (t * X ω)) =
          fun ω ↦ ηp ω * Real.exp (t * X ω) := by
        ext ω; dsimp only [dp, ηp]
        rw [ENNReal.toReal_ofReal (le_max_right (η ω) 0), smul_eq_mul]
      have hm_eq : (fun ω ↦ (dm ω).toReal • Real.exp (t * X ω)) =
          fun ω ↦ ηm ω * Real.exp (t * X ω) := by
        ext ω; dsimp only [dm, ηm]
        rw [ENNReal.toReal_ofReal (le_max_right (-η ω) 0), smul_eq_mul]
      rw [hp_eq, hm_eq]
      have hp_int : Integrable (fun ω ↦ ηp ω * Real.exp (t * X ω)) P :=
        hηp_L2.integrable_mul (hexp_all t).1
      have hm_int : Integrable (fun ω ↦ ηm ω * Real.exp (t * X ω)) P :=
        hηm_L2.integrable_mul (hexp_all t).1
      have hdiff : (∫ ω, ηp ω * Real.exp (t * X ω) ∂P) -
          (∫ ω, ηm ω * Real.exp (t * X ω) ∂P) = 0 := by
        rw [← integral_sub hp_int hm_int]
        have hsub : (fun ω ↦ ηp ω * Real.exp (t * X ω) - ηm ω * Real.exp (t * X ω)) =
            fun ω ↦ η ω * Real.exp (t * X ω) := by
          ext ω; rw [← sub_mul, hsplit_pt ω]
        rw [hsub, (hexp_all t).2]
      linarith
    exact congrFun (TauCeti.charFun_eq_of_mgf_eq h0_int (EventuallyEq.of_eq hmgf_eq)) 1
  have hmeas_eq : Pp (ΔW ⁻¹' B) = Pm (ΔW ⁻¹' B) := by
    rw [← Measure.map_apply hΔW_meas hB, ← Measure.map_apply hΔW_meas hB,
      Measure.ext_of_charFun hchar]
  rw [withDensity_apply _ (hΔW_meas hB), withDensity_apply _ (hΔW_meas hB),
    ← ofReal_integral_eq_lintegral_ofReal hηp_int.integrableOn
      (.of_forall fun _ ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal hηm_int.integrableOn
      (.of_forall fun _ ↦ le_max_right _ _)] at hmeas_eq
  have hpos_eq : ∫ ω in ΔW ⁻¹' B, ηp ω ∂P = ∫ ω in ΔW ⁻¹' B, ηm ω ∂P :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ le_max_right _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)).mp hmeas_eq
  rw [show η = fun ω ↦ ηp ω - ηm ω from funext fun ω ↦ (hsplit_pt ω).symm,
    integral_sub hηp_int.integrableOn hηm_int.integrableOn, hpos_eq, sub_self]

/-- Step 3b: `η dP` vanishes on every finite coordinate cylinder `⋂ t ∈ s, W t ⁻¹' A t` (`t ≤ T`).
-/
private lemma setIntegral_iInter_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z, BrownianIntegrable ℱ P Z → ∫ ω, η ω * hW.itoIntegral Z T ω ∂P = 0)
    {s : Finset ℝ≥0} (hsT : ∀ t ∈ s, t ≤ T) {A : ℝ≥0 → Set ℝ}
    (hA : ∀ t ∈ s, MeasurableSet (A t)) :
    ∫ ω in ⋂ t ∈ s, W t ⁻¹' A t, η ω ∂P = 0 := by
  classical
  let s' : Finset ℝ≥0 := insert 0 s
  have hs'_pos : 0 < s'.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 s⟩
  let n : ℕ := s'.card - 1
  have hcard : s'.card = n + 1 := (Nat.sub_add_cancel hs'_pos).symm
  let e : Fin (n + 1) ↪o ℝ≥0 := s'.orderEmbOfFin hcard
  have he_mem (k : Fin (n + 1)) : e k ∈ s' := Finset.orderEmbOfFin_mem s' hcard k
  have he0 : e 0 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), e k = 0 := by
      have : (0 : ℝ≥0) ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 s
      exact this
    exact le_antisymm (hk ▸ e.monotone (Fin.zero_le k)) zero_le
  have he_le_T (k : Fin (n + 1)) : e k ≤ T := by
    rcases Finset.mem_insert.mp (he_mem k) with h0 | hmem
    · rw [h0]; exact zero_le
    · exact hsT _ hmem
  let τ : ℕ → ℝ≥0 := fun j ↦
    if h : j ≤ n then e ⟨j, Nat.lt_succ_of_le h⟩ else e ⟨n, Nat.lt_succ_self n⟩
  have hτ_mono : Monotone τ := by
    intro a b hab; dsimp only [τ]
    split_ifs with ha hb hb
    · exact e.monotone (Fin.mk_le_mk.mpr hab)
    · exact e.monotone (Fin.mk_le_mk.mpr ha)
    · omega
    · exact le_rfl
  have hτ_le : τ n ≤ T := by
    dsimp only [τ]; rw [dite_eq_left le_rfl]; exact he_le_T ⟨n, Nat.lt_succ_self n⟩
  let ΔW : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ WithLp.toLp 2 (fun j : Fin n ↦ W (τ (j.val + 1)) ω - W (τ j.val) ω)
  let L : EuclideanSpace ℝ (Fin n) → (Fin (n + 1) → ℝ) :=
    fun x k ↦ ∑ j : Fin n, if j.val < k.val then x j else 0
  have hL_meas : Measurable L :=
    measurable_pi_iff.mpr fun k ↦ Finset.measurable_sum Finset.univ fun j _ ↦ by
      by_cases hjk : j.val < k.val
      · simp only [hjk, ↓reduceIte]; exact (EuclideanSpace.proj j).continuous.measurable
      · simp only [hjk, ↓reduceIte]; exact measurable_const
  let C : Set (Fin (n + 1) → ℝ) := ⋂ k : Fin (n + 1),
    if e k ∈ s then (fun y : Fin (n + 1) → ℝ ↦ y k) ⁻¹' A (e k) else Set.univ
  have hC_meas : MeasurableSet C := MeasurableSet.iInter fun k ↦ by
    split_ifs with hk
    · exact (measurable_pi_apply k) (hA (e k) hk)
    · exact MeasurableSet.univ
  have hset_ae : (⋂ t ∈ s, W t ⁻¹' A t) =ᵐ[P] ΔW ⁻¹' (L ⁻¹' C) := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hW0
    have hLΔ (k : Fin (n + 1)) : L (ΔW ω) k = W (e k) ω := by
      dsimp only [L, ΔW]
      have hsum : (∑ j : Fin n, if j.val < k.val then W (τ (j.val + 1)) ω - W (τ j.val) ω else 0) =
          ∑ j ∈ range k.val, (W (τ (j + 1)) ω - W (τ j) ω) := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < k.val then W (τ (j +
            1)) ω - W (τ j) ω else 0)]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.lt_succ_iff.mp k.isLt)) (fun j _ hj ↦ by
          rw [ite_eq_right (by simpa [Finset.mem_range] using hj)])]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]
      rw [hsum, Finset.sum_range_sub (fun j ↦ W (τ j) ω)]
      have hτ0 : τ 0 = 0 := by dsimp only [τ]; rw [dite_eq_left (Nat.zero_le n)]; exact he0
      have hτk : τ k.val = e k := by dsimp only [τ]; rw [dite_eq_left (Nat.lt_succ_iff.mp k.isLt)]
      rw [hτk, hτ0, hW0, sub_zero]
    simp only [Set.mem_preimage, C, Set.mem_iInter]
    constructor
    · intro hmem k
      by_cases hk : e k ∈ s
      · rw [ite_eq_left hk]; simpa only [Set.mem_preimage, hLΔ k] using hmem (e k) hk
      · rw [ite_eq_right hk]; trivial
    · intro hmem t ht
      obtain ⟨k, rfl⟩ : t ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem ht
      have hk := hmem k
      rw [ite_eq_left ht] at hk
      simpa only [Set.mem_preimage, hLΔ k] using hk
  rw [setIntegral_congr_set hset_ae]
  exact setIntegral_preimage_increments_eq_zero hW hc hmeas hη2 hη_const hη_ito hτ_mono hτ_le
    (hL_meas hC_meas)

/-- Step 3c: By Dynkin's π-λ theorem, `η dP` vanishes on `Filtration.natural W hmeas T`. -/
private lemma setIntegral_eq_zero_of_measurableSet_natural
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0} {η : Ω → ℝ}
    (hη2 : MemLp η 2 P) (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z, BrownianIntegrable ℱ P Z → ∫ ω, η ω * hW.itoIntegral Z T ω ∂P = 0)
    {E : Set Ω} (hE : MeasurableSet[Filtration.natural W hmeas T] E) :
    ∫ ω in E, η ω ∂P = 0 := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒞 : Set (Set Ω) := {E | ∃ (s : Finset ℝ≥0) (A : ℝ≥0 → Set ℝ),
    (∀ t ∈ s, t ≤ T) ∧ (∀ t ∈ s, MeasurableSet (A t)) ∧ E = ⋂ t ∈ s, W t ⁻¹' A t}
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨s₁, A₁, hs₁, hA₁, rfl⟩ _ ⟨s₂, A₂, hs₂, hA₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, fun t ↦ (if t ∈ s₁ then A₁ t else Set.univ) ∩
        (if t ∈ s₂ then A₂ t else Set.univ),
      fun t ht ↦ (Finset.mem_union.mp ht).elim (hs₁ t) (hs₂ t),
      fun t _ ↦ MeasurableSet.inter
        (by by_cases h1 : t ∈ s₁ <;> [rw [ite_eq_left h1]; rw [ite_eq_right h1]] <;>
          [exact hA₁ t h1; exact MeasurableSet.univ])
        (by by_cases h2 : t ∈ s₂ <;> [rw [ite_eq_left h2]; rw [ite_eq_right h2]] <;>
          [exact hA₂ t h2; exact MeasurableSet.univ]), ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ t (ht1 | ht2)
      · refine ⟨by rw [ite_eq_left ht1]; exact h1 t ht1, ?_⟩
        by_cases ht2' : t ∈ s₂
        · rw [ite_eq_left ht2']; exact h2 t ht2'
        · rw [ite_eq_right ht2']; trivial
      · refine ⟨?_, by rw [ite_eq_left ht2]; exact h2 t ht2⟩
        by_cases ht1' : t ∈ s₁
        · rw [ite_eq_left ht1']; exact h1 t ht1'
        · rw [ite_eq_right ht1']; trivial
    · intro h
      refine ⟨fun t ht1 ↦ ?_, fun t ht2 ↦ ?_⟩
      · have := (h t (Or.inl ht1)).1; rwa [ite_eq_left ht1] at this
      · have := (h t (Or.inr ht2)).2; rwa [ite_eq_left ht2] at this
  have hgen : Filtration.natural W hmeas T = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · refine iSup₂_le fun t ht ↦ ?_
      rintro _ ⟨U, hU, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ ↦ U,
        fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact ht, fun _ _ ↦ hU, by ext ω; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, A, hsT, hA, rfl⟩
      refine MeasurableSet.biInter s.countable_toSet fun t ht ↦ ?_
      exact ((Filtration.stronglyAdapted_natural hmeas t).measurable.mono
        ((Filtration.natural W hmeas).mono (hsT t ht)) le_rfl) (hA t ht)
  refine MeasurableSpace.induction_on_inter hgen hpi (C := fun s _ ↦ ∫ ω in s, η ω ∂P = 0)
    (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨s, A, hsT, hA, rfl⟩
    exact setIntegral_iInter_eq_zero hW hc hmeas hη2 hη_const hη_ito hsT hA
  · intro s hs hzero
    have hadd := integral_add_compl ((Filtration.natural W hmeas).le T s hs)
      (hη2.integrable one_le_two)
    linarith
  · intro f hdisj hf hzero
    rw [integral_iUnion (fun n ↦ (Filtration.natural W hmeas).le T (f n) (hf n)) hdisj
      (hη2.integrable one_le_two).integrableOn]
    simp [hzero]

/-- Step 3d: Orthogonal `ℱ T`-measurable `η ∈ L²(P)` vanishes `P`-a.e. under `hnat`. -/
private lemma ae_eq_zero_of_orthogonal_to_repr
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {η : Ω → ℝ} (hηm : StronglyMeasurable[ℱ T] η) (hη2 : MemLp η 2 P)
    (hη_const : ∫ ω, η ω ∂P = 0)
    (hη_ito : ∀ Z, BrownianIntegrable ℱ P Z → ∫ ω, η ω * hW.itoIntegral Z T ω ∂P = 0) :
    η =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hset (E : Set Ω) (hE : MeasurableSet[ℱ T] E) : ∫ ω in E, η ω ∂P = 0 := by
    obtain ⟨E', hE', hEE'⟩ := (Filtration.measurableSet_nullAugment_iff _ P T E).mp (hnat E hE)
    rw [setIntegral_congr_set hEE']
    exact setIntegral_eq_zero_of_measurableSet_natural hW hc hmeas hη2 hη_const hη_ito hE'
  have hpos_set : MeasurableSet[ℱ T] {ω | 0 ≤ η ω} := hηm.measurable measurableSet_Ici
  have hneg_set : MeasurableSet[ℱ T] {ω | η ω ≤ 0} := hηm.measurable measurableSet_Iic
  have hpos_ae : ∀ᵐ ω ∂P.restrict {ω | 0 ≤ η ω}, η ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (ℱ.le T _ hpos_set)).mono fun _ hω ↦ hω)
      (hη2.integrable one_le_two).integrableOn).mp (hset _ hpos_set)
  have hneg_ae : ∀ᵐ ω ∂P.restrict {ω | η ω ≤ 0}, -η ω = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (ℱ.le T _ hneg_set)).mono fun _ hω ↦ neg_nonneg.mpr hω)
      (hη2.integrable one_le_two).neg.integrableOn).mp ?_
    rw [integral_neg, hset _ hneg_set, neg_zero]
  rw [ae_restrict_iff' (ℱ.le T _ hpos_set)] at hpos_ae
  rw [ae_restrict_iff' (ℱ.le T _ hneg_set)] at hneg_ae
  filter_upwards [hpos_ae, hneg_ae] with ω hp hn
  rcases le_total 0 (η ω) with h | h
  · exact hp h
  · exact neg_eq_zero.mp (hn h)

end PrivateHelpers

/-! ### Public API: Brownian Martingale Representation Theorem -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Uniqueness of the representing integrand**: if two `BrownianIntegrable` integrands have
`P`-a.e. equal Itô integrals at horizon `T`, they agree `((timeMeasure T).prod P)`-a.e. -/
theorem brownianIntegrable_ae_eq_of_itoIntegral_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z₁ Z₂ : ℝ≥0 → Ω → ℝ} (hZ₁ : BrownianIntegrable ℱ P Z₁) (hZ₂ : BrownianIntegrable ℱ P Z₂)
    {T : ℝ≥0} (heq : hW.itoIntegral Z₁ T =ᵐ[P] hW.itoIntegral Z₂ T) :
    Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have hsub0 : hW.itoIntegral (Z₁ - Z₂) T =ᵐ[P] 0 := by
    filter_upwards [(hW.itoIntegral_sub_indist hc hZ₁ hZ₂).ae_eq_eval T, heq] with ω hsub h
    simp only [Pi.sub_apply] at hsub; simp [hsub, h]
  have hnorm0 : eLpNorm (Function.uncurry (Z₁ - Z₂)) 2 ((timeMeasure T).prod P) = 0 := by
    rw [← hW.eLpNorm_itoIntegral_eq hc (hZ₁.sub hZ₂) T, eLpNorm_congr_ae hsub0, eLpNorm_zero]
  exact ((eLpNorm_eq_zero_iff two_ne_zero).mp hnorm0).mono fun _ hp ↦ sub_eq_zero.mp hp

/-- **Joint uniqueness of constant and integrand**: if `c₁ + I(Z₁)_T =ᵐ[P] c₂ + I(Z₂)_T`, then
`c₁ = c₂` and `Z₁ = Z₂` `((timeMeasure T).prod P)`-a.e. -/
theorem eq_and_ae_eq_of_const_add_itoIntegral_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {c₁ c₂ : ℝ} {Z₁ Z₂ : ℝ≥0 → Ω → ℝ}
    (hZ₁ : BrownianIntegrable ℱ P Z₁) (hZ₂ : BrownianIntegrable ℱ P Z₂) {T : ℝ≥0}
    (heq : (fun ω ↦ c₁ + hW.itoIntegral Z₁ T ω) =ᵐ[P] fun ω ↦ c₂ + hW.itoIntegral Z₂ T ω) :
    c₁ = c₂ ∧ Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc_eq : c₁ = c₂ := by
    have hint := integral_congr_ae heq
    rw [integral_add (integrable_const c₁) ((hW.memLp_itoIntegral hc hZ₁ T).integrable one_le_two),
      integral_add (integrable_const c₂) ((hW.memLp_itoIntegral hc hZ₂ T).integrable one_le_two),
      integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul,
      hW.integral_itoIntegral_eq_zero hc hZ₁ T, hW.integral_itoIntegral_eq_zero hc hZ₂ T,
      add_zero, add_zero] at hint
    exact hint
  refine ⟨hc_eq, hW.brownianIntegrable_ae_eq_of_itoIntegral_ae_eq hc hZ₁ hZ₂ ?_⟩
  filter_upwards [heq] with ω hω; linarith

/-- **Variance / Itô-isometry identity** for any martingale representation on `[0, T]`. -/
theorem integral_sq_sub_integral_eq_of_repr
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ξ : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} (hZ : BrownianIntegrable ℱ P Z) {T : ℝ≥0}
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z T ω) :
    ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) ^ 2 ∂P = ∫ p, (Z p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  rw [← hW.integral_sq_itoIntegral hc hZ T]
  exact integral_congr_ae (hrepr.mono fun _ hω ↦ by
    dsimp only at hω ⊢; rw [hω, add_sub_cancel_left])

/-- **Second-moment Pythagoras identity** for any martingale representation on `[0, T]`. -/
theorem integral_sq_eq_sq_integral_add_of_repr
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ξ : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} (hZ : BrownianIntegrable ℱ P Z) {T : ℝ≥0}
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z T ω) :
    ∫ ω, ξ ω ^ 2 ∂P = (∫ ω, ξ ω ∂P) ^ 2 + ∫ p, (Z p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := ∫ ω', ξ ω' ∂P
  have hI_L2 := hW.memLp_itoIntegral hc hZ T
  have h12 : Integrable (fun ω ↦ c ^ 2 + 2 * c * hW.itoIntegral Z T ω) P :=
    (integrable_const (c ^ 2)).add ((hI_L2.integrable one_le_two).const_mul (2 * c))
  have hsq_ae : (fun ω ↦ ξ ω ^ 2) =ᵐ[P]
      fun ω ↦ (c ^ 2 + 2 * c * hW.itoIntegral Z T ω) + hW.itoIntegral Z T ω ^ 2 :=
    hrepr.mono fun ω hω ↦ by change ξ ω ^ 2 = _; rw [hω]; ring
  rw [integral_congr_ae hsq_ae, integral_add h12 hI_L2.integrable_sq,
    integral_add (integrable_const (c ^ 2)) ((hI_L2.integrable one_le_two).const_mul (2 * c)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    hW.integral_itoIntegral_eq_zero hc hZ T, mul_zero, add_zero,
    hW.integral_sq_itoIntegral hc hZ T]

/-- **Conditional expectation process form**: if `ξ =ᵐ[P] E[ξ] + I(Z)_T`, then for every `t ≤ T`,
`P[ξ | ℱ t] =ᵐ[P] E[ξ] + I(Z)_t`. -/
theorem condExp_ae_eq_integral_add_itoIntegral_of_repr
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ξ : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} (hZ : BrownianIntegrable ℱ P Z) {T : ℝ≥0}
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z T ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := ∫ ω', ξ ω' ∂P
  have hI_int : Integrable (hW.itoIntegral Z T) P :=
    (hW.memLp_itoIntegral hc hZ T).integrable one_le_two
  have h1 := condExp_congr_ae (m := ℱ t) hrepr
  have h2 : P[fun ω ↦ c + hW.itoIntegral Z T ω | ℱ t] =ᵐ[P]
      P[fun _ ↦ c | ℱ t] + P[hW.itoIntegral Z T | ℱ t] :=
    condExp_add (m := ℱ t) (integrable_const (μ := P) c) hI_int
  have h3 := (hW.martingale_itoIntegral hc hZ).condExp_ae_eq ht
  filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
  rw [h1ω, h2ω, Pi.add_apply, condExp_const (ℱ.le t) c, h3ω]

/-- **Brownian Martingale Representation Theorem (terminal form)**: for a continuous filtered
Brownian motion `(ℱ, W, P)` satisfying `ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T`,
every `ℱ T`-strongly measurable `ξ ∈ L²(P)` is `P`-a.e. equal to `E[ξ] + ∫_0^T Z_s dW_s` for some
`Z ∈ BrownianIntegrable ℱ P` vanishing for `t > T`. -/
theorem exists_brownianIntegrable_ae_eq_integral_add_itoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S : Submodule ℝ (Lp ℝ 2 P) := reprSubmodule hW hc T
  have : CompleteSpace S := (isClosed_reprSubmodule hW hc T).completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let x : Lp ℝ 2 P := hξ2.toLp ξ
  obtain ⟨u, huS, hxu_orth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := S) x
  obtain ⟨c, Z, hZ, hu_ae⟩ := huS
  let η : Ω → ℝ := fun ω ↦ ξ ω - (c + hW.itoIntegral Z T ω)
  have hηm : StronglyMeasurable[ℱ T] η :=
    hξm.sub (stronglyMeasurable_const.add ((hW.martingale_itoIntegral hc hZ).stronglyAdapted T))
  have hη2 : MemLp η 2 P := hξ2.sub ((memLp_const c).add (hW.memLp_itoIntegral hc hZ T))
  have hxu_ae : ((x - u : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] η := by
    filter_upwards [Lp.coeFn_sub x u, hξ2.coeFn_toLp, hu_ae] with ω hsub hx hu
    simp only [Pi.sub_apply] at hsub; rw [hsub, hx, hu]
  have horth_inner (v : Lp ℝ 2 P) (hv : v ∈ S) : ∫ ω, η ω * (v : Ω → ℝ) ω ∂P = 0 := by
    have h0 : ⟪v, x - u⟫_ℝ = 0 := hxu_orth v hv
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae (hxu_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hω]
  have hη_const : ∫ ω, η ω ∂P = 0 := by
    let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    have hone_ae : (oneLp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hone_mem : oneLp ∈ S := ⟨1, 0, brownianIntegrable_zero, by
      filter_upwards [hone_ae, (hW.itoIntegral_zero_indist hc).ae_eq_eval T] with ω h1 h0
      rw [h1, h0]; simp⟩
    rw [← horth_inner oneLp hone_mem]
    exact integral_congr_ae (hone_ae.mono fun ω h1 ↦ by dsimp only at h1 ⊢; rw [h1, mul_one])
  have hη_ito (H : ℝ≥0 → Ω → ℝ) (hH : BrownianIntegrable ℱ P H) :
      ∫ ω, η ω * hW.itoIntegral H T ω ∂P = 0 := by
    let HLp : Lp ℝ 2 P := (hW.memLp_itoIntegral hc hH T).toLp (hW.itoIntegral H T)
    have hH_ae : (HLp : Ω → ℝ) =ᵐ[P] hW.itoIntegral H T :=
      (hW.memLp_itoIntegral hc hH T).coeFn_toLp
    have hH_mem : HLp ∈ S := ⟨0, H, hH, hH_ae.mono fun _ hω ↦ by dsimp only; rw [hω, zero_add]⟩
    rw [← horth_inner HLp hH_mem]
    exact integral_congr_ae (hH_ae.mono fun _ hω ↦ by dsimp only; rw [hω])
  have hη0 : η =ᵐ[P] 0 :=
    ae_eq_zero_of_orthogonal_to_repr hW hc hmeas hnat hηm hη2 hη_const hη_ito
  have hξ_eq : ξ =ᵐ[P] fun ω ↦ c + hW.itoIntegral Z T ω :=
    hη0.mono fun _ hω ↦ sub_eq_zero.mp hω
  have hc_eq : c = ∫ ω', ξ ω' ∂P := by
    rw [integral_congr_ae hξ_eq,
      integral_add (integrable_const c) ((hW.memLp_itoIntegral hc hZ T).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hW.integral_itoIntegral_eq_zero hc hZ T, add_zero]
  refine ⟨fun t ω ↦ if t ≤ T then Z t ω else 0, hZ.ite_le_const T,
    fun _ _ ht ↦ ite_eq_right (not_le_of_gt ht), ?_⟩
  have hcut := (hW.itoIntegral_indicator_Iic_indist hc hZ T).ae_eq_eval T
  simp only [min_self] at hcut
  filter_upwards [hξ_eq, hcut] with ω hξω hcutω
  rw [hξω, hc_eq, hcutω]

/-- **Brownian Martingale Representation Theorem (conditional expectation process form)**:
under `ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T`, there exists `Z ∈ BrownianIntegrable`
vanishing after `T` such that `P[ξ | ℱ t] =ᵐ[P] E[ξ] + ∫_0^t Z_s dW_s` for all `t ≤ T`. -/
theorem exists_brownianIntegrable_condExp_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z t ω := by
  obtain ⟨Z, hZ, hZ0, hrepr⟩ :=
    hW.exists_brownianIntegrable_ae_eq_integral_add_itoIntegral hc hmeas hnat hξm hξ2
  exact ⟨Z, hZ, hZ0, fun _ ht ↦ hW.condExp_ae_eq_integral_add_itoIntegral_of_repr hc hZ hrepr ht⟩

/-- **Brownian Martingale Representation Theorem (`L²`-martingale form)**: every `(ℱ, P)`-martingale
`M` with `M T ∈ L²(P)` is `P`-a.e. represented on `[0, T]` as `E[M 0] + ∫_0^t Z_s dW_s`. -/
theorem exists_brownianIntegrable_martingale_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hMT2 : MemLp (M T) 2 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + hW.itoIntegral Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Z, hZ, hZ0, hce⟩ :=
    hW.exists_brownianIntegrable_condExp_ae_eq hc hmeas hnat (hM.stronglyAdapted T) hMT2
  have hmean : ∫ ω', M T ω' ∂P = ∫ ω', M 0 ω' ∂P := by
    have hset := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hset.symm
  refine ⟨Z, hZ, hZ0, fun t ht ↦ ?_⟩
  filter_upwards [(hM.condExp_ae_eq ht).symm, hce t ht] with ω h1 h2
  rw [h1, h2, hmean]

/-! ### Canonical Representing Integrand API -/

/-- Canonical Brownian martingale representation integrand for `ξ` on `[0, T]` (returns a
`BrownianIntegrable ℱ P` process vanishing after `T` representing `ξ` when one exists, and `0`
otherwise). -/
noncomputable def martingaleReprIntegrand (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : ∃ Z : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z T ω then
    h.choose
  else 0

/-- Definitional unfolding lemma for `martingaleReprIntegrand`. -/
theorem martingaleReprIntegrand_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) :
    hW.martingaleReprIntegrand T ξ = by
      classical
      exact if h : ∃ Z : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Z ∧
          (∀ t ω, T < t → Z t ω = 0) ∧
          ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z T ω then
        h.choose
      else 0 := by
  rfl

/-- `hW.martingaleReprIntegrand T ξ` is always `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_martingaleReprIntegrand (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) :
    BrownianIntegrable ℱ P (hW.martingaleReprIntegrand T ξ) := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [martingaleReprIntegrand_def]
  split_ifs with h
  · exact h.choose_spec.1
  · exact brownianIntegrable_zero

/-- `hW.martingaleReprIntegrand T ξ` vanishes identically strictly after the horizon `T`. -/
theorem martingaleReprIntegrand_eq_zero_of_gt (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    hW.martingaleReprIntegrand T ξ t ω = 0 := by
  classical
  rw [martingaleReprIntegrand_def]
  split_ifs with h
  · exact h.choose_spec.2.1 t ω ht
  · rfl

/-- Terminal representation identity for `hW.martingaleReprIntegrand T ξ`. -/
theorem martingaleReprIntegrand_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral (hW.martingaleReprIntegrand T ξ) T ω := by
  classical
  have hex := hW.exists_brownianIntegrable_ae_eq_integral_add_itoIntegral hc hmeas hnat hξm hξ2
  rw [martingaleReprIntegrand_def, dite_eq_left hex]
  exact hex.choose_spec.2.2

/-- Conditional expectation process identity for `hW.martingaleReprIntegrand T ξ` (`t ≤ T`). -/
theorem martingaleReprIntegrand_condExp_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P)
    {t : ℝ≥0} (ht : t ≤ T) :
    P[ξ | ℱ t] =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P) + hW.itoIntegral (hW.martingaleReprIntegrand T ξ) t ω :=
  hW.condExp_ae_eq_integral_add_itoIntegral_of_repr hc
    (hW.brownianIntegrable_martingaleReprIntegrand T ξ)
    (hW.martingaleReprIntegrand_ae_eq hc hmeas hnat hξm hξ2) ht

/-- Uniqueness of `martingaleReprIntegrand` against any representing `BrownianIntegrable`
process. -/
theorem martingaleReprIntegrand_ae_eq_of_repr
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {ξ : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} (hZ : BrownianIntegrable ℱ P Z)
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z T ω) :
    Function.uncurry (hW.martingaleReprIntegrand T ξ) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry Z := by
  classical
  have hcut := (hW.itoIntegral_indicator_Iic_indist hc hZ T).ae_eq_eval T
  simp only [min_self] at hcut
  have hex : ∃ Z' : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Z' ∧
      (∀ t ω, T < t → Z' t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.itoIntegral Z' T ω :=
    ⟨fun t ω ↦ if t ≤ T then Z t ω else 0, hZ.ite_le_const T,
      fun _ _ ht ↦ ite_eq_right (not_le_of_gt ht),
      hrepr.trans (hcut.symm.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])⟩
  have hspec : ξ =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P) + hW.itoIntegral (hW.martingaleReprIntegrand T ξ) T ω := by
    rw [martingaleReprIntegrand_def, dite_eq_left hex]; exact hex.choose_spec.2.2
  exact (hW.eq_and_ae_eq_of_const_add_itoIntegral_ae_eq hc
    (hW.brownianIntegrable_martingaleReprIntegrand T ξ) hZ (hspec.symm.trans hrepr)).2

/-- `P`-a.e. equal terminal functionals have `((timeMeasure T).prod P)`-a.e. equal canonical
representing integrands. -/
theorem martingaleReprIntegrand_congr_ae
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ₁ ξ₂ : Ω → ℝ} (hξ₁m : StronglyMeasurable[ℱ T] ξ₁) (hξ₁2 : MemLp ξ₁ 2 P)
    (heq : ξ₁ =ᵐ[P] ξ₂) :
    Function.uncurry (hW.martingaleReprIntegrand T ξ₁) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (hW.martingaleReprIntegrand T ξ₂) := by
  have hrepr₂ : ξ₂ =ᵐ[P] fun ω ↦
      (∫ ω', ξ₂ ω' ∂P) + hW.itoIntegral (hW.martingaleReprIntegrand T ξ₁) T ω := by
    rw [← integral_congr_ae heq]
    exact heq.symm.trans (hW.martingaleReprIntegrand_ae_eq hc hmeas hnat hξ₁m hξ₁2)
  exact (hW.martingaleReprIntegrand_ae_eq_of_repr hc
    (hW.brownianIntegrable_martingaleReprIntegrand T ξ₁) hrepr₂).symm

/-- Constant terminal payoffs have zero representing integrand `((timeMeasure T).prod P)`-a.e. -/
theorem martingaleReprIntegrand_const_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (c : ℝ) :
    Function.uncurry (hW.martingaleReprIntegrand T (fun _ ↦ c)) =ᵐ[(timeMeasure T).prod P] 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hrepr : (fun _ : Ω ↦ c) =ᵐ[P] fun ω ↦
      (∫ _ : Ω, c ∂P) + hW.itoIntegral (0 : ℝ≥0 → Ω → ℝ) T ω :=
    ((hW.itoIntegral_zero_indist hc).ae_eq_eval T).mono fun _ h0 ↦ by simp [h0]
  exact hW.martingaleReprIntegrand_ae_eq_of_repr hc brownianIntegrable_zero hrepr

/-- Additivity of `martingaleReprIntegrand` up to `((timeMeasure T).prod P)`-a.e. equality. -/
theorem martingaleReprIntegrand_add_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ₁ ξ₂ : Ω → ℝ} (hξ₁m : StronglyMeasurable[ℱ T] ξ₁) (hξ₁2 : MemLp ξ₁ 2 P)
    (hξ₂m : StronglyMeasurable[ℱ T] ξ₂) (hξ₂2 : MemLp ξ₂ 2 P) :
    Function.uncurry (hW.martingaleReprIntegrand T (ξ₁ + ξ₂)) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (hW.martingaleReprIntegrand T ξ₁ + hW.martingaleReprIntegrand T ξ₂) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hZ₁ := hW.brownianIntegrable_martingaleReprIntegrand T ξ₁
  have hZ₂ := hW.brownianIntegrable_martingaleReprIntegrand T ξ₂
  have hrepr : (ξ₁ + ξ₂) =ᵐ[P] fun ω ↦
      (∫ ω', (ξ₁ + ξ₂) ω' ∂P) +
        hW.itoIntegral (hW.martingaleReprIntegrand T ξ₁ + hW.martingaleReprIntegrand T ξ₂) T ω := by
    rw [show (∫ ω', (ξ₁ + ξ₂) ω' ∂P) = (∫ ω', ξ₁ ω' ∂P) + ∫ ω', ξ₂ ω' ∂P from
      integral_add (hξ₁2.integrable one_le_two) (hξ₂2.integrable one_le_two)]
    filter_upwards [hW.martingaleReprIntegrand_ae_eq hc hmeas hnat hξ₁m hξ₁2,
      hW.martingaleReprIntegrand_ae_eq hc hmeas hnat hξ₂m hξ₂2,
      (hW.itoIntegral_add_indist hc hZ₁ hZ₂).ae_eq_eval T] with ω h1ω h2ω hI
    simp only [Pi.add_apply] at hI ⊢; rw [h1ω, h2ω, hI]; ring
  exact hW.martingaleReprIntegrand_ae_eq_of_repr hc (brownianIntegrable_add hZ₁ hZ₂) hrepr

/-- Scalar-multiplication linearity of `martingaleReprIntegrand` up to
`((timeMeasure T).prod P)`-a.e. equality. -/
theorem martingaleReprIntegrand_const_mul_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) (a : ℝ) :
    Function.uncurry (hW.martingaleReprIntegrand T (fun ω ↦ a * ξ ω)) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (fun t ω ↦ a * hW.martingaleReprIntegrand T ξ t ω) := by
  have hZ := hW.brownianIntegrable_martingaleReprIntegrand T ξ
  have hrepr : (fun ω ↦ a * ξ ω) =ᵐ[P] fun ω ↦
      (∫ ω', a * ξ ω' ∂P) +
        hW.itoIntegral (fun t ω' ↦ a * hW.martingaleReprIntegrand T ξ t ω') T ω := by
    rw [integral_const_mul]
    filter_upwards [hW.martingaleReprIntegrand_ae_eq hc hmeas hnat hξm hξ2,
      (hW.itoIntegral_const_mul_indist hc hZ a).ae_eq_eval T] with ω h1ω hI
    rw [h1ω, hI]; ring
  exact hW.martingaleReprIntegrand_ae_eq_of_repr hc (hZ.const_mul a) hrepr

/-! ### Convenience Corollaries for Natural and Ambient-Null-Augmented Filtrations -/

/-- Brownian Martingale Representation Theorem for the raw natural filtration
`Filtration.natural W hmeas`. -/
theorem exists_brownianIntegrable_natural
    (hW : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[Filtration.natural W hmeas T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, BrownianIntegrable (Filtration.natural W hmeas) P Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) +
        (hW.isFilteredPreBrownianReal_natural hmeas).itoIntegral Z T ω :=
  IsFilteredPreBrownianReal.exists_brownianIntegrable_ae_eq_integral_add_itoIntegral
    (hW.isFilteredPreBrownianReal_natural hmeas) hc hmeas
    ((Filtration.natural W hmeas).le_nullAugment P T) hξm hξ2

/-- Brownian Martingale Representation Theorem for the ambient-measurable null augmentation
`(Filtration.natural W hmeas).ambientNullAugmentation P`. -/
theorem exists_brownianIntegrable_ambientNullAugmentation_natural
    (hW : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : Ω → ℝ}
    (hξm : StronglyMeasurable[(Filtration.natural W hmeas).ambientNullAugmentation P T] ξ)
    (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ,
      BrownianIntegrable ((Filtration.natural W hmeas).ambientNullAugmentation P) P Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) +
        (hW.isFilteredPreBrownianReal_natural hmeas).ambientNullAugmentation.itoIntegral
          Z T ω := by
  have hnat : (Filtration.natural W hmeas).ambientNullAugmentation P T ≤
      (Filtration.natural W hmeas).nullAugment P T := by
    rw [Filtration.ambientNullAugmentation_apply]; exact inf_le_right
  let hW_aug := (hW.isFilteredPreBrownianReal_natural hmeas).ambientNullAugmentation
  exact hW_aug.exists_brownianIntegrable_ae_eq_integral_add_itoIntegral hc hmeas hnat hξm hξ2

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

namespace ProbabilityTheory

/-- **Positive witness**: on the nontrivial Wiener space, `W T` admits the explicit martingale
representation `W T =ᵐ[P] E[W T] + ∫_0^T 1 dW_s` with `E[W T] = 0` and canonical representing
integrand agreeing with `1` `((timeMeasure T).prod P)`-a.e. -/
theorem exists_brownian_martingale_repr_terminal (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      (∀ t, StronglyMeasurable (W t)) ∧ (∫ ω, W T ω ∂P = 0) ∧
      (Function.uncurry (hW.martingaleReprIntegrand T (W T)) =ᵐ[(timeMeasure T).prod P]
        (fun _ ↦ (1 : ℝ))) ∧
      W T =ᵐ[P] fun ω ↦ (∫ ω', W T ω' ∂P) +
        hW.itoIntegral (hW.martingaleReprIntegrand T (W T)) T ω := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have h1 : BrownianIntegrable ℱ stdWienerInfinitePi (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) :=
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hI1 : hW.itoIntegral 1 T =ᵐ[stdWienerInfinitePi] gluedWienerProcess T :=
    ((hW.itoIntegral_one_indist hc).ae_eq_eval T).mono fun ω hω ↦ by
      simpa [gluedWienerProcess_zero] using hω
  have hmean : ∫ ω, gluedWienerProcess T ω ∂stdWienerInfinitePi = 0 := by
    rw [← integral_congr_ae hI1]; exact hW.integral_itoIntegral_eq_zero hc h1 T
  have hrepr : gluedWienerProcess T =ᵐ[stdWienerInfinitePi] fun ω ↦
      (∫ ω', gluedWienerProcess T ω' ∂stdWienerInfinitePi) + hW.itoIntegral 1 T ω := by
    rw [hmean]; exact hI1.symm.mono fun _ hω ↦ by dsimp only; rw [zero_add, hω]
  have hWTm : StronglyMeasurable[ℱ T] (gluedWienerProcess T) :=
    Filtration.stronglyAdapted_natural hm T
  have hWT2 : MemLp (gluedWienerProcess T) 2 stdWienerInfinitePi :=
    (hW.memLp_itoIntegral hc h1 T).ae_eq hI1
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, hW,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    continuous_gluedWienerProcess, hm, hmean, ?_,
    hW.martingaleReprIntegrand_ae_eq hc hm (ℱ.le_nullAugment stdWienerInfinitePi T) hWTm hWT2⟩
  exact hW.martingaleReprIntegrand_ae_eq_of_repr hc h1 hrepr

/-- **Sharpness counterexample (negative witness)**: enlarging the Brownian filtration by an
independent fair coin flip breaks martingale representation — the coin flip is `ℱ 0`-measurable
and in `L²(P)`, yet cannot be represented as `c + ∫_0^1 Z_s dW_s` for any `c : ℝ` and
`Z ∈ BrownianIntegrable ℱ P`. -/
theorem exists_not_representable_enlarged_filtration :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P) (ξ : Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      StronglyMeasurable[ℱ 1] ξ ∧ MemLp ξ 2 P ∧
      ¬ ∃ (c : ℝ) (Z : ℝ≥0 → Ω → ℝ), BrownianIntegrable ℱ P Z ∧
        ξ =ᵐ[P] fun ω ↦ c + hW.itoIntegral Z 1 ω := by
  let Ω₁ := ℕ → C(unitInterval, ℝ)
  let P₁ : Measure Ω₁ := stdWienerInfinitePi
  let P₂ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP₂_prob : IsProbabilityMeasure P₂ := ⟨by
    simp only [P₂, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let Ω := Ω₁ × Bool
  let P : Measure Ω := P₁.prod P₂
  have hm₁ : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₁ := Filtration.natural gluedWienerProcess hm₁
  let hW₁ := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm₁
  let W : ℝ≥0 → Ω → ℝ := fun t p ↦ gluedWienerProcess t p.1
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ (ℱ₁ t).comap Prod.fst ⊔ MeasurableSpace.comap Prod.snd inferInstance
      mono' := fun _ _ hst ↦ sup_le_sup_right (MeasurableSpace.comap_mono (ℱ₁.mono hst)) _
      le' := fun t ↦ sup_le ((MeasurableSpace.comap_mono (ℱ₁.le t)).trans measurable_fst.comap_le)
        measurable_snd.comap_le }
  have hW_pre : IsPreBrownianReal W P := by
    have hmap : Measure.map Prod.fst P = P₁ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    refine ⟨fun I ↦ ?_⟩
    have hmeas_res : Measurable (fun ω : Ω₁ ↦ I.restrict fun x ↦ gluedWienerProcess x ω) :=
      measurable_pi_iff.mpr fun i ↦ (hm₁ i).measurable
    have hcomp : (fun p : Ω ↦ I.restrict fun x ↦ W x p) =
        (fun ω : Ω₁ ↦ I.restrict fun x ↦ gluedWienerProcess x ω) ∘ Prod.fst := rfl
    refine ⟨hmeas_res.aemeasurable.comp_measurable measurable_fst, ?_⟩
    rw [hcomp, ← Measure.map_map hmeas_res measurable_fst, hmap]
    exact (hW₁.toIsPreBrownianReal.hasLaw I).map_eq
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    { toIsPreBrownianReal := hW_pre
      adapted := fun t ↦ by
        have hcomp : Measurable[(ℱ₁ t).comap Prod.fst] (W t) :=
          (hW₁.adapted t).comp (comap_measurable Prod.fst)
        exact hcomp.mono le_sup_left le_rfl
      indep_sub := fun s t hst ↦ by
        let 𝒞₁ : Set (Set Ω) := {E | ∃ A, MeasurableSet[MeasurableSpace.comap
          (gluedWienerProcess t - gluedWienerProcess s) inferInstance] A ∧ E = Prod.fst ⁻¹' A}
        let 𝒞₂ : Set (Set Ω) := {E | ∃ A B, MeasurableSet[ℱ₁ s] A ∧ MeasurableSet B ∧ E = A ×ˢ B}
        have hgen₁ : MeasurableSpace.comap (W t - W s) inferInstance =
            MeasurableSpace.generateFrom 𝒞₁ := by
          apply le_antisymm
          · rintro _ ⟨U, hU, rfl⟩
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨(gluedWienerProcess t - gluedWienerProcess s) ⁻¹' U, ⟨U, hU, rfl⟩, rfl⟩
          · refine MeasurableSpace.generateFrom_le ?_
            rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩; exact ⟨U, hU, rfl⟩
        have hgen₂ : ℱ s = MeasurableSpace.generateFrom 𝒞₂ := by
          apply le_antisymm
          · refine sup_le ?_ ?_
            · rintro _ ⟨A, hA, rfl⟩
              exact MeasurableSpace.measurableSet_generateFrom
                ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.prod_univ).symm⟩
            · rintro _ ⟨B, hB, rfl⟩
              exact MeasurableSpace.measurableSet_generateFrom
                ⟨Set.univ, B, @MeasurableSet.univ Ω₁ (ℱ₁ s), hB, (Set.univ_prod).symm⟩
          · refine MeasurableSpace.generateFrom_le ?_
            rintro _ ⟨A, B, hA, hB, rfl⟩
            have hA' : MeasurableSet[ℱ s] (Prod.fst ⁻¹' A) :=
              (le_sup_left : (ℱ₁ s).comap Prod.fst ≤ ℱ s) _ ⟨A, hA, rfl⟩
            have hB' : MeasurableSet[ℱ s] (Prod.snd ⁻¹' B) :=
              (le_sup_right : MeasurableSpace.comap Prod.snd inferInstance ≤ ℱ s) _ ⟨B, hB, rfl⟩
            exact hA'.inter hB'
        have hpi₁ : IsPiSystem 𝒞₁ := by
          rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
          exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, rfl⟩
        have hpi₂ : IsPiSystem 𝒞₂ := by
          rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
          exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
        have hind_sets : IndepSets 𝒞₁ 𝒞₂ P := by
          rw [IndepSets_iff]
          rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, B₂, hA₂, hB₂, rfl⟩
          have hind_eq : P₁ (A₁ ∩ A₂) = P₁ A₁ * P₁ A₂ :=
            (Indep_iff _ _ _).mp (hW₁.indep_sub hst) A₁ A₂ hA₁ hA₂
          rw [show Prod.fst ⁻¹' A₁ ∩ (A₂ ×ˢ B₂) = (A₁ ∩ A₂) ×ˢ B₂ by
              ext ⟨_, _⟩; simp [and_assoc],
            show Prod.fst ⁻¹' A₁ = A₁ ×ˢ (Set.univ : Set Bool) by ext ⟨_, _⟩; simp,
            Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hind_eq, measure_univ, mul_one]
          ring
        exact hind_sets.indep
          (((hm₁ t).measurable.sub (hm₁ s).measurable).comp measurable_fst).comap_le (ℱ.le s)
          hpi₁ hpi₂ hgen₁ hgen₂ }
  have hc : ∀ᵐ p ∂P, Continuous (fun t ↦ W t p) :=
    .of_forall fun p ↦ continuous_gluedWienerProcess p.1
  let ξ : Ω → ℝ := fun p ↦ if p.2 then 1 else -1
  have hξ0 : StronglyMeasurable[ℱ 0] ξ :=
    (((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (comap_measurable Prod.snd)).stronglyMeasurable).mono le_sup_right
  have hξ1 : StronglyMeasurable[ℱ 1] ξ := hξ0.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ 1))
  have hξ2 : MemLp ξ 2 P := MemLp.of_bound (hξ1.mono (ℱ.le 1)).aestronglyMeasurable 1
    (.of_forall fun ⟨_, b⟩ ↦ by cases b <;> simp [ξ])
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, ξ,
    ⟨⟨0, false⟩, ⟨0, true⟩, fun h ↦ by cases h⟩,
    fun p ↦ continuous_gluedWienerProcess p.1, hξ1, hξ2, ?_⟩
  rintro ⟨c, Z, hZ, hrepr⟩
  have hξ_mean : ∫ p, ξ p ∂P = 0 := by
    have hval : ∫ p, ξ p ∂P = ∫ b, (if b then (1 : ℝ) else -1) ∂P₂ := by
      have hprod := integral_prod_mul (μ := P₁) (ν := P₂)
        (f := fun _ : Ω₁ ↦ (1 : ℝ)) (g := fun b : Bool ↦ if b then (1 : ℝ) else -1)
      simpa [P, ξ, integral_const, probReal_univ] using hprod
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [hval, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hc0 : c = 0 := by
    have hint := integral_congr_ae hrepr
    rw [hξ_mean, integral_add (integrable_const c)
      ((hW.memLp_itoIntegral hc hZ 1).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hW.integral_itoIntegral_eq_zero hc hZ 1, add_zero] at hint
    exact hint.symm
  have hξ_sq : ∫ p, ξ p ^ 2 ∂P = 1 := by
    have : (fun p : Ω ↦ ξ p ^ 2) = fun _ ↦ (1 : ℝ) := by ext ⟨_, b⟩; cases b <;> norm_num [ξ]
    rw [this, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have horth : ∫ p, ξ p * hW.itoIntegral Z 1 p ∂P = 0 := by
    have hI_int := (hW.memLp_itoIntegral hc hZ 1).integrable one_le_two
    have hmul_int := hξ2.integrable_mul (hW.memLp_itoIntegral hc hZ 1)
    have hce0 : P[ξ * hW.itoIntegral Z 1 | ℱ 0] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ 0) hξ0 hmul_int hI_int,
        (hW.martingale_itoIntegral hc hZ).condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ 1),
        hW.itoIntegral_zero_ae_eq hc hZ] with p h1 h2 h0
      rw [h1, Pi.mul_apply, h2, h0, Pi.zero_apply, mul_zero]
    change ∫ p, (ξ * hW.itoIntegral Z 1) p ∂P = 0
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae hce0, integral_const, smul_zero]
  have hsq0 : ∫ p, ξ p ^ 2 ∂P = 0 := by
    rw [← horth]
    exact integral_congr_ae (hrepr.mono fun p hp ↦ by
      dsimp only at hp ⊢; rw [hp, hc0, zero_add]; ring)
  linarith

end ProbabilityTheory

end
end
