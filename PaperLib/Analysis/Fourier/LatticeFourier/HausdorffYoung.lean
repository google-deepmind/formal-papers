/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LatticeFourier.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Analysis.HarmonicAnalysis.Duren.Continuous
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Hausdorff–Young Inequality on Lattice Fundamental Domains and Iterated Coordinate Differences

This module proves the Hausdorff–Young inequality on any additive fundamental domain `Ω` of a full
lattice `L` in a finite-dimensional real inner product space `E`, specializes lattices to
`PaperLib.ZLattice.stdLattice d` and `PaperLib.ZLattice.matrixLattice A` on
`EuclideanSpace ℝ (Fin d)`, and develops coordinate-wise iterated difference operators together with
their exact Fourier modulation formulas.

## Main definitions

* `PaperLib.ZLattice.stdLattice`, `PaperLib.ZLattice.matrixCLE`,
  `PaperLib.ZLattice.matrixLattice`: the standard integer lattice
  `ℤᵈ ⊆ EuclideanSpace ℝ (Fin d)` and general linear image lattices `A ℤᵈ` for `A : GL (Fin d) ℝ`.
* `PaperLib.MeasureTheory.coordDiff`, `PaperLib.MeasureTheory.iteratedCoordDiff`,
  `PaperLib.MeasureTheory.iteratedCoordDiffFD`: coordinate-wise and iterated difference operators
  on `EuclideanSpace ℝ (Fin d)` and on `Ω`.

## Main results

* `PaperLib.MeasureTheory.eLpNorm_fourierCoeffFD_le`: **Hausdorff–Young inequality on `Ω`** for
  `1 ≤ p ≤ 2`, `‖fourierCoeffFD L Ω f‖_{p'} ≤ ‖f‖_{L^p(Ω)}`.
* `PaperLib.MeasureTheory.summable_norm_fourierCoeffFD_rpow`,
  `PaperLib.MeasureTheory.tsum_norm_fourierCoeffFD_rpow_le`: series form of Hausdorff–Young for
  `1 < p ≤ 2`.
* `PaperLib.ZLattice.dual_stdLattice`, `PaperLib.ZLattice.covolume_stdLattice`,
  `PaperLib.ZLattice.dual_matrixLattice`, `PaperLib.ZLattice.covolume_matrixLattice`: duals
  `((A⁻¹)ᵀ ℤᵈ)` and covolumes `1`, `|det A|`.
* `PaperLib.MeasureTheory.iteratedCoordDiff_eq_fold`,
  `PaperLib.MeasureTheory.fourierCoeffFD_iteratedCoordDiffFD`,
  `PaperLib.MeasureTheory.norm_prod_fourierChar_sub_one`: fold identity, exact Fourier multiplier
  formula for `iteratedCoordDiffFD`, and product modulus identity.

## References

* L. Grafakos, *Classical Fourier Analysis*, Springer, 2014, DOI `10.1007/978-1-4939-1194-3`.
* L. Grafakos, *Modern Fourier Analysis*, Springer, 2014, DOI `10.1007/978-1-4939-1230-8`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman & Hall/CRC, 2016,
  DOI `10.1201/b19172`.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, DOI `10.1002/9781118165621`.
* H. Li and Y. Xu, *Discrete Fourier Analysis on Fundamental Domain and Simplex of A d Lattice in
  d-Variables*, J. Fourier Anal. Appl. (2009), DOI `10.1007/s00041-009-9106-9`.
* Arne Hendrickx, *Titchmarsh theorems for Hölder-Lipschitz functions on fundamental domains of
  lattices in $\mathbb{R}^{d}$ with applications to boundedness of Fourier multipliers*,
  arXiv:2512.20158 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Topology Set Module
open scoped ENNReal NNReal InnerProductSpace Matrix Real

/-! ### Hausdorff–Young inequality on fundamental domains -/

namespace PaperLib.MeasureTheory

section HausdorffYoungFD

open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem countable_dual : Countable (ZLattice.dual L) :=
  Set.countable_univ_iff.mp isLindelof_univ.countable_of_discrete

private theorem memLp_fourierCoeffFD_two (hΩ : IsAddFundamentalDomain L Ω volume)
    (f : Lp ℂ 2 (fundamentalDomainMeasure Ω)) :
    MemLp (fourierCoeffFD L Ω f) 2 Measure.count := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_fourierCoeffFD_two_eq L hΩ (Lp.memLp f)]
  exact Lp.eLpNorm_lt_top f

private def fourierTransformFDL2 (hΩ : IsAddFundamentalDomain L Ω volume) :
    Lp ℂ 2 (fundamentalDomainMeasure Ω) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ZLattice.dual L)) := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  have hmem := memLp_fourierCoeffFD_two (E := E) (L := L) hΩ
  let Lmap : Lp ℂ 2 (fundamentalDomainMeasure Ω) →ₗ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ZLattice.dual L)) :=
    { toFun := fun f ↦ (hmem f).toLp (fourierCoeffFD L Ω f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with κ h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3,
          fourierCoeffFD_congr_ae (Lp.coeFn_add f g),
          fourierCoeffFD_add ((Lp.memLp f).integrable one_le_two)
            ((Lp.memLp g).integrable one_le_two)]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _)] with κ h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2,
          fourierCoeffFD_congr_ae (Lp.coeFn_smul c f), fourierCoeffFD_smul, smul_eq_mul] }
  refine Lmap.mkContinuous 1 fun f ↦ ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  change (eLpNorm ((hmem f).toLp (fourierCoeffFD L Ω f)) 2 Measure.count).toReal ≤ _
  rw [eLpNorm_congr_ae (hmem f).coeFn_toLp, eLpNorm_fourierCoeffFD_two_eq L hΩ (Lp.memLp f)]

private theorem coeFn_fourierTransformFDL2 (hΩ : IsAddFundamentalDomain L Ω volume)
    (f : Lp ℂ 2 (fundamentalDomainMeasure Ω)) :
    (fourierTransformFDL2 hΩ f : ZLattice.dual L → ℂ) =ᵐ[Measure.count] fourierCoeffFD L Ω f :=
  (memLp_fourierCoeffFD_two hΩ f).coeFn_toLp

private theorem norm_fourierTransformFDL2_le (hΩ : IsAddFundamentalDomain L Ω volume) :
    ‖fourierTransformFDL2 (L := L) hΩ‖ ≤ (1 : ℝ≥0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [NNReal.coe_one, one_mul, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_fourierTransformFDL2 hΩ f),
    eLpNorm_fourierCoeffFD_two_eq L hΩ (Lp.memLp f)]

private theorem eLpNorm_fourierCoeffFD_le_of_memLp_two (hΩ : IsAddFundamentalDomain L Ω volume)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {f : E → ℂ}
    (hf₂ : MemLp f 2 (fundamentalDomainMeasure Ω)) :
    eLpNorm (fourierCoeffFD L Ω f) p.conjExponent Measure.count ≤
      eLpNorm f p (fundamentalDomainMeasure Ω) := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  have hq₂ : 2 ≤ p.conjExponent := by
    rw [ENNReal.conjExponent]
    have hsub : p - 1 ≤ 1 := tsub_le_iff_left.mpr (by rwa [one_add_one_eq_two])
    have hinv : (1 : ℝ≥0∞) ≤ (p - 1)⁻¹ := by simpa using ENNReal.inv_le_inv.mpr hsub
    rw [← one_add_one_eq_two]
    exact add_le_add le_rfl hinv
  let g := hf₂.toLp f
  have h0 : ∀ u : Lp ℂ 2 (fundamentalDomainMeasure Ω),
      Integrable u (fundamentalDomainMeasure Ω) →
      eLpNorm (fourierTransformFDL2 hΩ u) ∞ Measure.count ≤
        (1 : ℝ≥0) * eLpNorm u 1 (fundamentalDomainMeasure Ω) := fun u _ ↦ by
    rw [eLpNorm_congr_ae (coeFn_fourierTransformFDL2 hΩ u), ENNReal.coe_one, one_mul]
    exact eLpNorm_fourierCoeffFD_top_le L Ω u
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (p := p) (fourierTransformFDL2 hΩ) h0 (norm_fourierTransformFDL2_le hΩ) hq₂ g
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul,
    eLpNorm_congr_ae (coeFn_fourierTransformFDL2 hΩ g)] at hRT
  have hfg : fourierCoeffFD L Ω f = fourierCoeffFD L Ω g :=
    funext fun κ ↦ fourierCoeffFD_congr_ae hf₂.coeFn_toLp.symm κ
  rw [eLpNorm_congr_ae hf₂.coeFn_toLp] at hRT
  rwa [hfg]

/-- **Hausdorff–Young inequality on a fundamental domain.** For `1 ≤ p ≤ 2` and any
`f ∈ L^p(Ω)` (with respect to the normalized probability measure `fundamentalDomainMeasure Ω`),
the sequence of Fourier coefficients `fourierCoeffFD L Ω f` satisfies
`‖fourierCoeffFD L Ω f‖_{p'} ≤ ‖f‖_{L^p(Ω)}`, where `p' = p.conjExponent`. -/
theorem eLpNorm_fourierCoeffFD_le (hΩ : IsAddFundamentalDomain L Ω volume)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {f : E → ℂ}
    (hf : MemLp f p (fundamentalDomainMeasure Ω)) :
    eLpNorm (fourierCoeffFD L Ω f) p.conjExponent Measure.count ≤
      eLpNorm f p (fundamentalDomainMeasure Ω) := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  have : Countable (ZLattice.dual L) := countable_dual (L := L)
  have hfm := hf.aestronglyMeasurable
  set f' := hfm.mk f
  have hff' : f =ᵐ[fundamentalDomainMeasure Ω] f' := hfm.ae_eq_mk
  have hf'p : MemLp f' p (fundamentalDomainMeasure Ω) := hf.ae_eq hff'
  have hf'₁ : Integrable f' (fundamentalDomainMeasure Ω) := hf'p.integrable hp₁
  have hf'm : StronglyMeasurable f' := hfm.stronglyMeasurable_mk
  rw [show fourierCoeffFD L Ω f = fourierCoeffFD L Ω f' from
      funext fun κ ↦ fourierCoeffFD_congr_ae hff' κ,
    eLpNorm_congr_ae hff']
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  set g : ℕ → SimpleFunc E ℂ := fun n ↦
    SimpleFunc.approxOn f' hf'm.measurable (range f' ∪ {0}) 0 (by simp) n
  have hcl : ∀ᵐ x ∂(fundamentalDomainMeasure Ω), f' x ∈ closure (range f' ∪ {0}) :=
    ae_of_all _ fun x ↦ subset_closure (Or.inl (mem_range_self x))
  have hg₁ : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') 1 (fundamentalDomainMeasure Ω))
      atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ ENNReal.one_ne_top hcl
      (by simpa using (memLp_one_iff_integrable.mpr hf'₁).eLpNorm_lt_top)
  have hgp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') p (fundamentalDomainMeasure Ω))
      atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ hp_top hcl
      (by simpa using hf'p.eLpNorm_lt_top)
  have hlim : ∀ κ : ZLattice.dual L,
      Tendsto (fun n ↦ fourierCoeffFD L Ω (g n) κ) atTop (𝓝 (fourierCoeffFD L Ω f' κ)) := by
    intro κ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hg₁ (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hg_int : Integrable (g n) (fundamentalDomainMeasure Ω) :=
      (g n).integrable_of_isFiniteMeasure
    have hdiff : fourierCoeffFD L Ω (g n) κ - fourierCoeffFD L Ω f' κ =
        fourierCoeffFD L Ω (⇑(g n) - f') κ :=
      (fourierCoeffFD_sub hg_int hf'₁ κ).symm
    rw [hdiff]
    have hle : ‖fourierCoeffFD L Ω (⇑(g n) - f') κ‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
      (norm_fourierCoeffFD_le_eLpNorm_one L Ω _ κ).trans (hN n hn)
    have hreal : ‖fourierCoeffFD L Ω (⇑(g n) - f') κ‖ ≤ ε / 2 := by
      rw [← ofReal_norm] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hle
    linarith
  have hm : ∀ u : ZLattice.dual L → ℂ, AEStronglyMeasurable u Measure.count :=
    fun u ↦ (measurable_of_countable u).aestronglyMeasurable
  calc
    eLpNorm (fourierCoeffFD L Ω f') p.conjExponent Measure.count
      ≤ atTop.liminf fun n ↦ eLpNorm (fourierCoeffFD L Ω (g n)) p.conjExponent Measure.count :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hm _) _ (hm _) (ae_of_all _ hlim)
    _ ≤ atTop.liminf fun n ↦ eLpNorm f' p (fundamentalDomainMeasure Ω) +
          eLpNorm (⇑(g n) - f') p (fundamentalDomainMeasure Ω) := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        have hgn₂ : MemLp (g n) 2 (fundamentalDomainMeasure Ω) :=
          ((g n).memLp_top (fundamentalDomainMeasure Ω)).mono_exponent le_top
        refine (eLpNorm_fourierCoeffFD_le_of_memLp_two hΩ hp₁ hp₂ hgn₂).trans ?_
        calc
          eLpNorm (g n) p (fundamentalDomainMeasure Ω)
            = eLpNorm (f' + (⇑(g n) - f')) p (fundamentalDomainMeasure Ω) := by rw [add_sub_cancel]
          _ ≤ _ := eLpNorm_add_le hp₁
    _ = eLpNorm f' p (fundamentalDomainMeasure Ω) := by
        simpa using (tendsto_const_nhds.add hgp).liminf_eq

private theorem ofReal_conjExponent_eq {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q := by
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.mpr (by
      rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one])
  exact ENNReal.HolderConjugate.conjExponent_eq

/-- For conjugate real exponents `1 < p ≤ 2` and `q = p / (p - 1)`, the `q`-th powers of the
Fourier coefficients of `f ∈ L^p(Ω)` are summable over `L^∨`. -/
theorem summable_norm_fourierCoeffFD_rpow (hΩ : IsAddFundamentalDomain L Ω volume)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2) {f : E → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (fundamentalDomainMeasure Ω)) :
    Summable fun κ : ZLattice.dual L ↦ ‖fourierCoeffFD L Ω f κ‖ ^ q := by
  have : Countable (ZLattice.dual L) := countable_dual (L := L)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp2 : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂
  have hhy := eLpNorm_fourierCoeffFD_le hΩ hp1 hp2 hf
  rw [ofReal_conjExponent_eq hpq] at hhy
  have hlt : eLpNorm (fourierCoeffFD L Ω f) (ENNReal.ofReal q) Measure.count < ∞ :=
    hhy.trans_lt hf.eLpNorm_lt_top
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hm : AEStronglyMeasurable (fourierCoeffFD L Ω f) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hm, eLpNorm',
    ENNReal.toReal_ofReal hpq.symm.pos.le, lintegral_count] at hlt
  have htsum_lt : (∑' κ : ZLattice.dual L, ‖fourierCoeffFD L Ω f κ‖ₑ ^ q) < ∞ := by
    by_contra htop
    push Not at htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpq.symm.pos)] at hlt
    exact lt_irrefl ∞ hlt
  refine (ENNReal.summable_toReal htsum_lt.ne).congr fun κ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Series form of the Hausdorff–Young inequality on `Ω`: for real Hölder conjugate exponents
`1 < p ≤ 2` and `q = p / (p - 1)`,
`∑' κ : L^∨, ‖fourierCoeffFD L Ω f κ‖ ^ q ≤ (∫ x, ‖f x‖ ^ p ∂μ_Ω) ^ (q / p)`. -/
theorem tsum_norm_fourierCoeffFD_rpow_le (hΩ : IsAddFundamentalDomain L Ω volume)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2) {f : E → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (fundamentalDomainMeasure Ω)) :
    ∑' κ : ZLattice.dual L, ‖fourierCoeffFD L Ω f κ‖ ^ q ≤
      (∫ x, ‖f x‖ ^ p ∂(fundamentalDomainMeasure Ω)) ^ (q / p) := by
  have : Countable (ZLattice.dual L) := countable_dual (L := L)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp2 : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂
  have hhy := eLpNorm_fourierCoeffFD_le hΩ hp1 hp2 hf
  rw [ofReal_conjExponent_eq hpq] at hhy
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hm : AEStronglyMeasurable (fourierCoeffFD L Ω f) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm', eLpNorm', ENNReal.toReal_ofReal hpq.symm.pos.le,
    ENNReal.toReal_ofReal hpq.pos.le, lintegral_count] at hhy
  have hpow := ENNReal.rpow_le_rpow hhy hpq.symm.pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.pos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
  have hsumm := summable_norm_fourierCoeffFD_rpow hΩ hpq hp₂ hf
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p) (fundamentalDomainMeasure Ω) := by
    simpa [ENNReal.toReal_ofReal hpq.pos.le] using
      hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hL : ∑' κ : ZLattice.dual L, ‖fourierCoeffFD L Ω f κ‖ₑ ^ q =
      ENNReal.ofReal (∑' κ : ZLattice.dual L, ‖fourierCoeffFD L Ω f κ‖ ^ q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm]
    exact tsum_congr fun κ ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le]
  have hR : ∫⁻ x, ‖f x‖ₑ ^ p ∂(fundamentalDomainMeasure Ω) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂(fundamentalDomainMeasure Ω)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le])
  rw [hL, hR] at hpow
  have hR_nn : 0 ≤ ∫ x, ‖f x‖ ^ p ∂(fundamentalDomainMeasure Ω) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_nonneg hR_nn (div_nonneg hpq.symm.pos.le hpq.pos.le)] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hR_nn _)).mp hpow

end HausdorffYoungFD

end PaperLib.MeasureTheory

/-! ### Standard and matrix-generated lattices on `EuclideanSpace ℝ (Fin d)` -/

namespace PaperLib.ZLattice

section MatrixLattices

open _root_.ZLattice
open _root_.ZLattice (comap)

/-- The standard integer lattice `ℤᵈ ⊆ EuclideanSpace ℝ (Fin d)` spanned by the standard
orthonormal basis. -/
@[expose] def stdLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))

theorem stdLattice_def (d : ℕ) :
    stdLattice d = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) :=
  rfl

instance instDiscreteTopologyStdLattice (d : ℕ) : DiscreteTopology (stdLattice d) :=
  instDiscreteTopologySpanOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)

instance instIsZLatticeStdLattice (d : ℕ) : IsZLattice ℝ (stdLattice d) :=
  instIsZLatticeSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)

/-- The standard integer lattice `ℤᵈ` is self-dual. -/
@[simp]
theorem dual_stdLattice (d : ℕ) : dual (stdLattice d) = stdLattice d :=
  dual_span_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)

/-- The standard integer lattice `ℤᵈ` has covolume `1`. -/
@[simp]
theorem covolume_stdLattice (d : ℕ) : covolume (stdLattice d) volume = 1 := by
  let hb := basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)
  have hfd : IsAddFundamentalDomain (stdLattice d)
      (ZSpan.fundamentalDomain (hb.ofZLatticeBasis ℝ (stdLattice d))) volume :=
    isAddFundamentalDomain hb volume
  have hof : hb.ofZLatticeBasis ℝ (stdLattice d) = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    rw [hb.ofZLatticeBasis_apply ℝ (stdLattice d)]
    exact coe_basisSpanOrthonormalBasis_apply (EuclideanSpace.basisFun (Fin d) ℝ) i
  rw [covolume_eq_measure_fundamentalDomain (stdLattice d) volume hfd, hof]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).volume_real_fundamentalDomain

/-- The continuous linear equivalence of `EuclideanSpace ℝ (Fin d)` induced by an invertible matrix
`A : GL (Fin d) ℝ`. -/
@[expose] def matrixCLE {d : ℕ} (A : GL (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := Matrix.toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)
      invFun := Matrix.toEuclideanLin ((A⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      left_inv := fun x ↦ by
        change (Matrix.toEuclideanLin ((A⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) ∘ₗ
          Matrix.toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)) x = x
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]
        have hmul : ((A⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
            (A : Matrix (Fin d) (Fin d) ℝ) = 1 := by
          exact_mod_cast Units.inv_mul A
        rw [hmul, Matrix.toLin_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (Matrix.toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ) ∘ₗ
          Matrix.toEuclideanLin ((A⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) x = x
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]
        have hmul : (A : Matrix (Fin d) (Fin d) ℝ) *
            ((A⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
          exact_mod_cast Units.mul_inv A
        rw [hmul, Matrix.toLin_one, LinearMap.id_apply] }

@[simp]
theorem matrixCLE_toLinearMap {d : ℕ} (A : GL (Fin d) ℝ) :
    (matrixCLE A).toLinearMap = Matrix.toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

@[simp]
theorem matrixCLE_symm {d : ℕ} (A : GL (Fin d) ℝ) :
    (matrixCLE A).symm = matrixCLE A⁻¹ := by
  ext x
  rfl

/-- The full lattice `A ℤᵈ ⊆ EuclideanSpace ℝ (Fin d)` generated by an invertible matrix
`A : GL (Fin d) ℝ`, represented as the pullback `ZLattice.comap` of `stdLattice d` along `A⁻¹`. -/
@[expose] def matrixLattice {d : ℕ} (A : GL (Fin d) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  comap ℝ (stdLattice d) (matrixCLE A⁻¹).toLinearMap

theorem matrixLattice_def {d : ℕ} (A : GL (Fin d) ℝ) :
    matrixLattice A = comap ℝ (stdLattice d) (matrixCLE A⁻¹).toLinearMap :=
  rfl

instance instDiscreteTopologyMatrixLattice {d : ℕ} (A : GL (Fin d) ℝ) :
    DiscreteTopology (matrixLattice A) :=
  inferInstanceAs (DiscreteTopology (comap ℝ (stdLattice d) (matrixCLE A⁻¹).toLinearMap))

instance instIsZLatticeMatrixLattice {d : ℕ} (A : GL (Fin d) ℝ) :
    IsZLattice ℝ (matrixLattice A) :=
  inferInstanceAs (IsZLattice ℝ (comap ℝ (stdLattice d) (matrixCLE A⁻¹).toLinearMap))

/-- The dual lattice of `A ℤᵈ` is `(A⁻¹)ᵀ ℤᵈ`. -/
theorem dual_matrixLattice {d : ℕ} (A : GL (Fin d) ℝ) :
    dual (matrixLattice A) =
      matrixLattice (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin d) A⁻¹).unop := by
  rw [matrixLattice_def, matrixLattice_def, dual_comap_continuousLinearEquiv,
    dual_stdLattice, matrixCLE_symm, inv_inv]
  congr 1
  have hadj : (ContinuousLinearMap.adjoint (matrixCLE A :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))).toLinearMap =
      Matrix.toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    have h1 := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint
      (A : Matrix (Fin d) (Fin d) ℝ)).symm
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    change ⟪ContinuousLinearMap.adjoint (matrixCLE A :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) x, y⟫_ℝ =
      ⟪Matrix.toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)ᵀ x, y⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ← h1, LinearMap.adjoint_inner_left]
    rfl
  have hcoe : (((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin d) A⁻¹).unop)⁻¹ :
      GL (Fin d) ℝ) = (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin d) A).unop := by
    have h := MulOpposite.unop_inj.mpr
      (map_inv (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin d)) A⁻¹)
    rw [inv_inv] at h
    simp [MulOpposite.unop_inv, h]
  have hinv_tr :
      ((((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin d) A⁻¹).unop)⁻¹ : GL (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) = (A : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [hcoe]
    exact Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin d) A
  rw [hadj, matrixCLE_toLinearMap, hinv_tr]

/-- The covolume of `A ℤᵈ` equals `|det A|`. -/
theorem covolume_matrixLattice {d : ℕ} (A : GL (Fin d) ℝ) :
    covolume (matrixLattice A) volume = |(A : Matrix (Fin d) (Fin d) ℝ).det| := by
  rw [matrixLattice_def,
    covolume_comap_continuousLinearEquiv (stdLattice d) (matrixCLE A⁻¹) volume,
    covolume_stdLattice, mul_one, matrixCLE_toLinearMap,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hdet : (((A⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).det) =
      ((A : Matrix (Fin d) (Fin d) ℝ).det)⁻¹ := by
    have hmul : ((A⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
        (A : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      exact_mod_cast Units.inv_mul A
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact eq_inv_of_mul_eq_one_left hd
  rw [hdet, abs_inv, inv_inv]

end MatrixLattices

end PaperLib.ZLattice

/-! ### Coordinate-wise iterated differences on `EuclideanSpace ℝ (Fin d)` -/

namespace PaperLib.MeasureTheory

section IteratedDiff

open _root_.ZLattice (dual isAddFundamentalDomain basisSpanOrthonormalBasis
  coe_basisSpanOrthonormalBasis_apply)
open _root_.Real (fourierChar sin)

/-- Forward difference in coordinate `j : Fin d` with step `h : ℝ`. -/
@[expose] def coordDiff {d : ℕ} (j : Fin d) (h : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x ↦ f (x + h • EuclideanSpace.single j 1) - f x

theorem coordDiff_def {d : ℕ} (j : Fin d) (h : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    coordDiff j h f = fun x ↦ f (x + h • EuclideanSpace.single j 1) - f x :=
  rfl

theorem coordDiff_apply {d : ℕ} (j : Fin d) (h : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDiff j h f x = f (x + h • EuclideanSpace.single j 1) - f x :=
  rfl

/-- Iterated forward difference across all coordinates `Fin d` with step vector `h : Fin d → ℝ`. -/
@[expose] def iteratedCoordDiff {d : ℕ} (h : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x ↦ ∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) *
    f (x + ∑ j ∈ S, h j • EuclideanSpace.single j 1)

theorem iteratedCoordDiff_def {d : ℕ} (h : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedCoordDiff h f = fun x ↦ ∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) *
      f (x + ∑ j ∈ S, h j • EuclideanSpace.single j 1) :=
  rfl

theorem iteratedCoordDiff_apply {d : ℕ} (h : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedCoordDiff h f x = ∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) *
      f (x + ∑ j ∈ S, h j • EuclideanSpace.single j 1) :=
  rfl

private def iteratedCoordDiffFinset {d : ℕ} (T : Finset (Fin d)) (h : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) *
    f (x + ∑ j ∈ S, h j • EuclideanSpace.single j 1)

private theorem iteratedCoordDiffFinset_insert {d : ℕ} {T : Finset (Fin d)} {j : Fin d}
    (hj : j ∉ T) (h : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedCoordDiffFinset (insert j T) h f =
      coordDiff j (h j) (iteratedCoordDiffFinset T h f) := by
  funext x
  have hdisj : Disjoint T.powerset (T.powerset.image (insert j)) :=
    Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
      obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hS2
      exact hj (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j S'))
  simp only [iteratedCoordDiffFinset, coordDiff_apply, Finset.powerset_insert,
    Finset.sum_union hdisj, Finset.card_insert_of_notMem hj]
  rw [Finset.sum_image fun S₁ hS₁ S₂ hS₂ heq ↦ by
    have h1 : j ∉ S₁ := fun hmem ↦ hj (Finset.mem_powerset.mp hS₁ hmem)
    have h2 : j ∉ S₂ := fun hmem ↦ hj (Finset.mem_powerset.mp hS₂ hmem)
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase j) heq]
  have h1 : ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card + 1 - (insert j S).card) *
      f (x + ∑ k ∈ insert j S, h k • EuclideanSpace.single k 1) =
      ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) *
        f ((x + h j • EuclideanSpace.single j 1) + ∑ k ∈ S, h k • EuclideanSpace.single k 1) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hjS : j ∉ S := fun hmem ↦ hj (Finset.mem_powerset.mp hS hmem)
    rw [Finset.card_insert_of_notMem hjS, Nat.add_sub_add_right, Finset.sum_insert hjS, add_assoc]
  have h2 : ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card + 1 - S.card) *
      f (x + ∑ k ∈ S, h k • EuclideanSpace.single k 1) =
      -(∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) *
        f (x + ∑ k ∈ S, h k • EuclideanSpace.single k 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hle : S.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Nat.sub_add_comm hle, pow_succ]
    ring
  rw [add_comm, h1, h2, sub_eq_add_neg]

/-- `iteratedCoordDiff h f` equals the successive composition of `coordDiff j (h j)` over all
coordinates `j ∈ List.finRange d`. -/
theorem iteratedCoordDiff_eq_fold {d : ℕ} (h : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedCoordDiff h f = (List.finRange d).foldr (fun j g ↦ coordDiff j (h j) g) f := by
  have hfold : ∀ (l : List (Fin d)), l.Nodup →
      l.foldr (fun j g ↦ coordDiff j (h j) g) f = iteratedCoordDiffFinset l.toFinset h f := by
    intro l hl
    induction l with
    | nil =>
      funext x
      simp [iteratedCoordDiffFinset]
    | cons j tl ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, List.toFinset_cons]
      rw [ih hl.2, ← iteratedCoordDiffFinset_insert (by simpa using hl.1)]
  rw [hfold (List.finRange d) (List.nodup_finRange d)]
  funext x
  simp [iteratedCoordDiff_apply, iteratedCoordDiffFinset, List.toFinset_finRange]

/-- Iterated coordinate-wise difference of the periodic extension of `f` on a fundamental domain
`Ω` of a lattice `L ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[expose] def iteratedCoordDiffFD {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (h : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  iteratedCoordDiff h (periodicExtend L Ω f)

theorem iteratedCoordDiffFD_def {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (h : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedCoordDiffFD L Ω h f = iteratedCoordDiff h (periodicExtend L Ω f) :=
  rfl

/-- Exact Fourier coefficient modulation formula for `iteratedCoordDiffFD`:
`fourierCoeffFD L Ω (iteratedCoordDiffFD L Ω h f) κ =
  (∏ j, (𝐞(κ j * h j) - 1)) * fourierCoeffFD L Ω f κ`. -/
theorem fourierCoeffFD_iteratedCoordDiffFD {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAddFundamentalDomain L Ω volume)
    (h : Fin d → ℝ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f (fundamentalDomainMeasure Ω)) (κ : dual L) :
    fourierCoeffFD L Ω (iteratedCoordDiffFD L Ω h f) κ =
      (∏ j : Fin d,
        ((fourierChar ((κ : EuclideanSpace ℝ (Fin d)) j * h j) : ℂ) - 1)) *
        fourierCoeffFD L Ω f κ := by
  have hsum_fn : iteratedCoordDiffFD L Ω h f =
      ∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) •
        periodicTranslate L Ω (∑ j ∈ S, h j • EuclideanSpace.single j 1) f := by
    funext x
    simp [iteratedCoordDiffFD_def, iteratedCoordDiff_apply, periodicTranslate_apply]
  have hcoeff_sum : ∀ (s : Finset (Finset (Fin d))) (F : Finset (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ S ∈ s, Integrable (F S) (fundamentalDomainMeasure Ω)) →
      fourierCoeffFD L Ω (∑ S ∈ s, F S) κ = ∑ S ∈ s, fourierCoeffFD L Ω (F S) κ := by
    classical
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hint_t : Integrable (∑ S ∈ t, F S) (fundamentalDomainMeasure Ω) := by
        have h := integrable_finsetSum t fun S hS ↦ hF S (Finset.mem_insert_of_mem hS)
        exact h.congr (ae_of_all _ fun x ↦ (Finset.sum_apply x t F).symm)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        fourierCoeffFD_add (hF a (Finset.mem_insert_self a t)) hint_t,
        ih fun S hS ↦ hF S (Finset.mem_insert_of_mem hS)]
  rw [hsum_fn, hcoeff_sum Finset.univ _ fun S _ ↦
    (integrable_periodicTranslate hΩ _ hf).smul _]
  simp_rw [fourierCoeffFD_smul, fourierCoeffFD_periodicTranslate hΩ, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have hprod : ∏ j : Fin d,
      ((fourierChar ((κ : EuclideanSpace ℝ (Fin d)) j * h j) : ℂ) - 1) =
      ∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) *
        ∏ j ∈ S, (fourierChar ((κ : EuclideanSpace ℝ (Fin d)) j * h j) : ℂ) := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  rw [hprod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  have hinner : ⟪(κ : EuclideanSpace ℝ (Fin d)),
      ∑ j ∈ S, h j • EuclideanSpace.single j 1⟫_ℝ =
      ∑ j ∈ S, (κ : EuclideanSpace ℝ (Fin d)) j * h j := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [RCLike.conj_to_real]
    ring
  rw [hinner]
  clear hinner
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul,
      ih (Finset.mem_univ t)]

/-- Product modulus identity `‖∏ j, (𝐞(t j) - 1)‖ = ∏ j, (2 |sin(π t j)|)`. -/
theorem norm_prod_fourierChar_sub_one {d : ℕ} (t : Fin d → ℝ) :
    ‖∏ j : Fin d, ((fourierChar (t j) : ℂ) - 1)‖ =
      ∏ j : Fin d, (2 * |sin (π * t j)|) := by
  rw [norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ PaperLib.Real.norm_fourierChar_sub_one (t j)

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 1)` with `stdLattice 1` and its fundamental
parallelepiped, the constant function `1` has nonzero `0`-th Fourier coefficient. -/
private theorem exists_nonzero_fourierCoeffFD_stdLattice :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (_ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume)
      (f : EuclideanSpace ℝ (Fin 1) → ℂ)
      (κ : dual (PaperLib.ZLattice.stdLattice 1)),
      fourierCoeffFD (PaperLib.ZLattice.stdLattice 1) Ω f κ ≠ 0 := by
  let Ω := ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let hb := basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin 1) ℝ)
  have hof : hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice 1) =
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    rw [hb.ofZLatticeBasis_apply ℝ (PaperLib.ZLattice.stdLattice 1)]
    exact coe_basisSpanOrthonormalBasis_apply (EuclideanSpace.basisFun (Fin 1) ℝ) i
  have hΩ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume := by
    have h : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1)
        (ZSpan.fundamentalDomain (hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice 1)))
        volume :=
      isAddFundamentalDomain hb volume
    rwa [hof] at h
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  refine ⟨Ω, hΩ, fun _ ↦ 1, 0, ?_⟩
  simp [fourierCoeffFD_def]

end IteratedDiff

end PaperLib.MeasureTheory
