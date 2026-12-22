module

public import PaperLib.Analysis.Sobolev.SharpStability.SpectralGap
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Dilation
public import TauCeti.Analysis.Sobolev.D1p0.Translation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Canonical Talenti Elements and Weak Euler–Lagrange Identity in `D^{1,p}_0(ℝⁿ)`

This module constructs the canonical Talenti profile and `(n + 2)`-parameter bubble elements in the
homogeneous Sobolev space `TauCeti.D1p0 volume ⊤ (ENNReal.ofReal p)` on `EuclideanSpace ℝ (Fin n)`
(`1 < p < n`), establishes their Sobolev-embedding, weak-gradient, and norm characterizations, and
proves the weak Euler–Lagrange identity on `D^{1,p}_0(ℝⁿ)` by polar integration on `C_c^1(ℝⁿ)` and
density of smooth compactly supported test functions.

## Main declarations

* `TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos`, `TauCeti.one_le_ofReal_of_one_lt`,
  `TauCeti.one_le_ofReal_sobolevConjugate`, `TauCeti.holderConjugate_ofReal_div_sub_one`,
  `TauCeti.D1p0.integral_norm_rpow_eq_norm_rpow`,
  `TauCeti.Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow`:
  `ℝ≥0∞` Sobolev conjugate exponent plumbing and integral norm identities.
* `TauCeti.memLp_talentiProfile`, `TauCeti.memLp_gradient_talentiProfile`,
  `TauCeti.exists_testFunction_approx_of_contDiff_hasCompactSupport`,
  `TauCeti.exists_testFunction_tendsto_talentiProfile`,
  `TauCeti.exists_talentiProfileD1p0`:
  `L^{p*}` and gradient `L^p` membership and smooth test-function approximation of `talentiProfile`.
* `TauCeti.talentiProfileD1p0`, `TauCeti.talentiBubbleD1p0`,
  `TauCeti.sobolevEmbeddingL_talentiProfileD1p0_ae`, `TauCeti.coe_talentiProfileD1p0_ae`,
  `TauCeti.norm_talentiProfileD1p0`, `TauCeti.norm_talentiBubbleD1p0`,
  `TauCeti.sobolevEmbeddingL_talentiBubbleD1p0_ae`, `TauCeti.coe_talentiBubbleD1p0_ae`:
  canonical Talenti profile and bubble elements in `D^{1,p}_0(ℝⁿ)`.
* `TauCeti.memLp_pLaplaceVec_gradient_talentiProfile`,
  `TauCeti.memLp_talentiProfile_rpow_sub_one`,
  `TauCeti.talenti_eulerLagrange_of_contDiff_hasCompactSupport`,
  `TauCeti.talenti_eulerLagrange_d1p0`:
  weak Euler–Lagrange identity `∫ ⟪pLaplaceVec p (∇V), v⟫ = S_{n,p}^{-p} ∫ V^{p*-1} u_v`
  for all `v ∈ D^{1,p}_0(ℝⁿ)`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Convolution Distributions ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. `ℝ≥0∞` Sobolev exponent plumbing and `D^{1,p}_0` norm identities -/

section ExponentPlumbing

/-- The `ℝ≥0∞` Sobolev conjugate exponent identity
`(ENNReal.ofReal (sobolevConjugate n p))⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ =
(ENNReal.ofReal p)⁻¹` for `0 < p < n`. -/
theorem sobolevConjugate_inv_add_finrank_inv_of_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
      (ENNReal.ofReal p)⁻¹ := by
  have hn0 : (0 : ℝ) < n := hp.trans hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp hpn
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_inv_of_pos hn0,
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_add (inv_nonneg.mpr hpstar_pos.le)
      (inv_nonneg.mpr hn0.le)]
  congr 1
  simpa only [one_div] using one_div_sobolevConjugate_add_one_div hp hpn

/-- `ENNReal.ofReal p` satisfies `1 ≤ ENNReal.ofReal p` whenever `1 < p`. -/
theorem one_le_ofReal_of_one_lt {p : ℝ} (hp : 1 < p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp.le

/-- `ENNReal.ofReal (sobolevConjugate n p)` satisfies `1 ≤ ...` whenever `1 < p < n`. -/
theorem one_le_ofReal_sobolevConjugate {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p) :=
  one_le_ofReal_of_one_lt (one_lt_sobolevConjugate hp hpn)

/-- Dual Hölder conjugate `(ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1)))`
for `1 < p`. -/
theorem holderConjugate_ofReal_div_sub_one {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  refine ENNReal.holderConjugate_iff.mpr ?_
  rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum : p⁻¹ + (p / (p - 1))⁻¹ = 1 := by field_simp [hp0.ne', hp1.ne']; ring
  rw [hsum, ENNReal.ofReal_one]

/-- For `u ∈ D^{1,p}_0(ℝⁿ)` (`1 < p`), `‖u‖ ^ p = ∫ ‖(u : Lp ...)(y)‖ ^ p dy`. -/
theorem D1p0.integral_norm_rpow_eq_norm_rpow {n : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        ‖(u : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y‖ ^ p =
      ‖u‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h := Lp.integral_norm_rpow_eq_norm_rpow hne0 ENNReal.ofReal_ne_top
    (u : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n)))))
  rw [ENNReal.toReal_ofReal hp0.le, Submodule.norm_coe] at h
  rw [← h, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ False.elim (hy trivial)]

/-- For `f ∈ L^{p*}(ℝⁿ)` (`1 < p < n`), `‖f‖ ^ p* = ∫ |f(y)| ^ p* dy`. -/
theorem Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n)
    (f : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
    ∫ y : EuclideanSpace ℝ (Fin n), |f y| ^ sobolevConjugate n p =
      ‖f‖ ^ sobolevConjugate n p := by
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos (zero_lt_one.trans hp) hpn
  have hne0 : ENNReal.ofReal (sobolevConjugate n p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have h := Lp.integral_norm_rpow_eq_norm_rpow hne0 ENNReal.ofReal_ne_top f
  rw [ENNReal.toReal_ofReal hpstar_pos.le] at h
  rw [← h, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ False.elim (hy trivial)]
  rfl

end ExponentPlumbing

/-! ### 2. Canonical Talenti elements in `D^{1,p}_0(ℝⁿ)` -/

section TalentiD1p0

/-- `talentiProfile p` belongs to `L^{p*}(ℝⁿ)`. -/
theorem memLp_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    MemLp (talentiProfile p : EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal (sobolevConjugate n p)) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have hmeas : AEStronglyMeasurable (talentiProfile p : EuclideanSpace ℝ (Fin n) → ℝ) volume :=
    (contDiff_talentiProfile hp).continuous.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpstar_pos.le]
  refine (integrable_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn).congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (talentiProfile_nonneg hp hpn y)]

/-- `gradient (talentiProfile p)` belongs to `L^p(ℝⁿ, ℝⁿ)`. -/
theorem memLp_gradient_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    MemLp (gradient (talentiProfile p : EuclideanSpace ℝ (Fin n) → ℝ))
      (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : Continuous (gradient (talentiProfile p : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  refine (integrable_norm_fderiv_talentiProfile_rpow (n := n) hp hpn).congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [norm_gradient_eq_norm_fderiv]

private lemma talentiProfile_le_mul_norm_fderiv_of_one_le {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {y : EuclideanSpace ℝ (Fin n)} (hy : 1 ≤ ‖y‖) :
    ‖y‖⁻¹ * talentiProfile p y ≤ (2 * (p - 1) / ((n : ℝ) - p)) *
      ‖fderiv ℝ (talentiProfile p) y‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy
  have hq : 0 < p / (p - 1) := div_pos hp0 hp1
  have h1y : 1 ≤ ‖y‖ ^ (p / (p - 1)) := Real.one_le_rpow hy hq.le
  have hbase_pos : 0 < 1 + ‖y‖ ^ (p / (p - 1)) := by linarith
  rw [norm_fderiv_talentiProfile hp hpn y, talentiProfile_def, talentiRaw_def]
  have hexp : (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) =
      (1 + ‖y‖ ^ (p / (p - 1))) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by
    have hsplit : -((n : ℝ) - p) / p = 1 + (-(n : ℝ) / p) := by field_simp [hp0.ne']; ring
    rw [hsplit, Real.rpow_add hbase_pos, Real.rpow_one]
  have hyexp : ‖y‖⁻¹ * ‖y‖ ^ (p / (p - 1)) = ‖y‖ ^ (1 / (p - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy0]
    congr 1; field_simp [hp1.ne']; ring
  rw [hexp]
  have h2 : 1 + ‖y‖ ^ (p / (p - 1)) ≤ 2 * ‖y‖ ^ (p / (p - 1)) := by linarith
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  calc ‖y‖⁻¹ * (talentiNormConst n p *
        ((1 + ‖y‖ ^ (p / (p - 1))) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p)))
      ≤ ‖y‖⁻¹ * (talentiNormConst n p *
          ((2 * ‖y‖ ^ (p / (p - 1))) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p))) := by
        gcongr
    _ = 2 * talentiNormConst n p * (‖y‖⁻¹ * ‖y‖ ^ (p / (p - 1))) *
          (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by ring
    _ = 2 * talentiNormConst n p * ‖y‖ ^ (1 / (p - 1)) *
          (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by rw [hyexp]
    _ = (2 * (p - 1) / ((n : ℝ) - p)) *
          (talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ (1 / (p - 1)) *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) := by
        field_simp [hp1.ne', hnp.ne']

/-- Every `C¹` compactly supported function `g : ℝⁿ → ℝ` can be approximated in both `L^{p*}(ℝⁿ)`
and gradient `L^p(ℝⁿ)` by smooth test functions `𝓓(⊤, ℝ)` via `ContDiffBump` mollification. -/
theorem exists_testFunction_approx_of_contDiff_hasCompactSupport {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      eLpNorm ((phi : EuclideanSpace ℝ (Fin n) → ℝ) - g)
        (ENNReal.ofReal (sobolevConjugate n p)) volume < ε ∧
      eLpNorm (gradient (phi : EuclideanSpace ℝ (Fin n) → ℝ) - gradient g)
        (ENNReal.ofReal p) volume < ε := by
  let E := EuclideanSpace ℝ (Fin n)
  let pE := ENNReal.ofReal p
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  have hp_fact : Fact ((1 : ℝ≥0∞) ≤ pE) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  have hgrad_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_c1.continuous_fderiv one_ne_zero)
  have hgrad_supp : HasCompactSupport (gradient g) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp fun y hy ↦ by
      by_contra hnot
      have heq : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [gradient, heq.fderiv_eq])
  have hg_mem : MemLp g psE volume := hg_c1.continuous.memLp_of_hasCompactSupport hg_supp
  have hgrad_mem : MemLp (gradient g) pE volume :=
    hgrad_cont.memLp_of_hasCompactSupport hgrad_supp
  let b : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨1 / ((m : ℝ) + 1) / 2, 1 / ((m : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hb_lim : Tendsto (fun m ↦ (b m).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let Phi : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun m ↦
    ⟨(b m).normed volume ⋆[lsmul ℝ ℝ, volume] g,
      (b m).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (b m).contDiff_normed hg_c1.continuous.locallyIntegrable,
      (b m).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hg_supp, subset_univ _⟩
  have hwfd : HasWeakFDerivOn (volume : Measure E) ⊤ g (fderiv ℝ g) := by
    have h := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := (⊤ : Opens E))
      hg_c1.contDiffOn
    rwa [show (fun x ↦ innerSL ℝ (gradient g x)) = fderiv ℝ g from funext fun _ ↦ toDual_gradient]
      at h
  have hgrad_Phi (m : ℕ) (x : E) :
      gradient (Phi m : E → ℝ) x = ((b m).normed volume ⋆[lsmul ℝ ℝ, volume] gradient g) x := by
    have hflip : (Phi m : E → ℝ) = g ⋆[(lsmul ℝ ℝ (E := ℝ)).flip, volume] (b m).normed volume := by
      ext1 z; rw [convolution_flip]; rfl
    have hfd := hwfd.fderiv_convolution_right hg_c1.continuous.locallyIntegrable
      (hg_c1.continuous_fderiv one_ne_zero).locallyIntegrable ((b m).normed volume)
      (b m).contDiff_normed (b m).hasCompactSupport_normed x (fun _ _ ↦ trivial)
    rw [← hflip] at hfd
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, hfd, convolution_flip]
    have hInt := ((b m).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      ((b m).continuous_normed (μ := volume))
      (hgrad_cont.locallyIntegrable (μ := volume)) x).integrable
    simp only [convolution_def]
    let toDualCLM := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have hcomm := toDualCLM.integral_comp_comm hInt
    dsimp only [toDualCLM, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_def] at hcomm
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [toDual_gradient]
  have hval_tendsto : Tendsto (fun m ↦ eLpNorm ((Phi m : E → ℝ) - g) psE volume) atTop (𝓝 0) := by
    have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (tendsto_normedBumpLp (p := psE) ENNReal.ofReal_ne_top hb_lim (hg_mem.toLp g))
    refine hlp.congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [normedBumpLp_ae_eq_convolution (p := psE) ENNReal.ofReal_ne_top (b m) hg_mem,
      hg_mem.coeFn_toLp] with x hx1 hx2
    change _ - _ = ((b m).normed volume ⋆[lsmul ℝ ℝ, volume] g) x - g x
    rw [hx1, hx2]
  have hgrad_tendsto : Tendsto (fun m ↦
      eLpNorm (gradient (Phi m : E → ℝ) - gradient g) pE volume) atTop (𝓝 0) := by
    have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (tendsto_normedBumpLp (p := pE) ENNReal.ofReal_ne_top hb_lim (hgrad_mem.toLp (gradient g)))
    refine hlp.congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [normedBumpLp_ae_eq_convolution (p := pE) ENNReal.ofReal_ne_top (b m) hgrad_mem,
      hgrad_mem.coeFn_toLp] with x hx1 hx2
    change _ - _ = gradient (Phi m : E → ℝ) x - gradient g x
    rw [hx1, hx2, hgrad_Phi m x]
  obtain ⟨m, hm1, hm2⟩ := ((hval_tendsto.eventually (gt_mem_nhds hε)).and
    (hgrad_tendsto.eventually (gt_mem_nhds hε))).exists
  exact ⟨Phi m, hm1, hm2⟩

/-- Smooth compactly supported test-function approximations of `talentiProfile p` converging in
`L^{p*}(ℝⁿ)` and in gradient `L^p(ℝⁿ)`. -/
theorem exists_testFunction_tendsto_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    ∃ phi : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      Tendsto (fun k ↦ eLpNorm ((phi k : EuclideanSpace ℝ (Fin n) → ℝ) - talentiProfile p)
        (ENNReal.ofReal (sobolevConjugate n p)) volume) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (gradient (phi k : EuclideanSpace ℝ (Fin n) → ℝ) -
        gradient (talentiProfile p)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hpstar_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ_rIn : χ.rIn = 1 := rfl
  have hχd : Continuous (fun z : E ↦ ‖z‖ * ‖fderiv ℝ χ z‖) :=
    continuous_norm.mul ((χ.contDiff : ContDiff ℝ (⊤ : ℕ∞) χ).continuous_fderiv (by simp)).norm
  obtain ⟨Cχ, hCχ⟩ := hχd.bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ).norm.mul_left
  have hCχ0 : 0 ≤ Cχ := by simpa using hCχ 0
  let ψ : ℕ → E → ℝ := fun k y ↦ χ (((k : ℝ) + 1)⁻¹ • y)
  let g : ℕ → E → ℝ := fun k y ↦ ψ k y * talentiProfile p y
  have hψ_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) :=
    χ.contDiff.comp (contDiff_const_smul _)
  have hg_c1 (k : ℕ) : ContDiff ℝ 1 (g k) :=
    ((hψ_smooth k).of_le (by simp)).mul (contDiff_talentiProfile hp)
  have hg_supp (k : ℕ) : HasCompactSupport (g k) :=
    (χ.hasCompactSupport.comp_smul (by positivity : ((k : ℝ) + 1)⁻¹ ≠ 0)).mul_right
  have hg_eq_ev (y : E) : ∀ᶠ k : ℕ in atTop, g k =ᶠ[𝓝 y] talentiProfile p := by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop K] with k hk
    have hyk : ‖y‖ < (k : ℝ) + 1 := by
      calc ‖y‖ < K := hK
        _ ≤ k := Nat.cast_le.mpr hk
        _ < (k : ℝ) + 1 := by linarith
    have hrk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyk)] with z hz
    have hψ1 : ψ k z = 1 := by
      apply χ.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le),
        hχ_rIn, inv_mul_le_iff₀ hrk, mul_one]
      exact (mem_ball_zero_iff.mp hz).le
    simp [g, hψ1]
  have hg_val_lim : Tendsto (fun k ↦ eLpNorm (g k - talentiProfile p)
      (ENNReal.ofReal (sobolevConjugate n p)) volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun k ↦ (hg_c1 k).continuous.aestronglyMeasurable)
      (memLp_talentiProfile hp hpn)
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ (tendsto_congr'
        ((hg_eq_ev y).mono fun k hk ↦ hk.eq_of_nhds)).mpr tendsto_const_nhds)
    have h0 : 0 ≤ ψ k y := χ.nonneg
    have h1 : ψ k y ≤ 1 := χ.le_one
    have hV : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
    have hsub : |g k y - talentiProfile p y| ≤ talentiProfile p y := by
      dsimp only [g]; rw [abs_le]; constructor <;> nlinarith
    simpa only [ENNReal.coe_one, one_mul, Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hV] using ENNReal.ofReal_le_ofReal hsub
  let A : ℝ := 2 * (p - 1) / ((n : ℝ) - p)
  have hA_pos : 0 < A := div_pos (mul_pos two_pos (sub_pos.mpr hp)) (sub_pos.mpr hpn)
  let B : ℝ := Cχ * A + 2
  have hB_nn : 0 ≤ B := by positivity
  have hg_grad_bound (k : ℕ) (y : E) :
      ‖gradient (g k) y - gradient (talentiProfile p) y‖ ≤
        B * ‖gradient (talentiProfile p) y‖ := by
    let r : ℝ := (k : ℝ) + 1
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hd_prod : fderiv ℝ (g k) y =
        ψ k y • fderiv ℝ (talentiProfile p) y + talentiProfile p y • fderiv ℝ (ψ k) y :=
      fderiv_mul ((hψ_smooth k).differentiable (by simp) y)
        ((contDiff_talentiProfile hp).differentiable one_ne_zero y)
    have hψ_fderiv_bound : ‖fderiv ℝ (ψ k) y‖ * talentiProfile p y ≤
        Cχ * A * ‖fderiv ℝ (talentiProfile p) y‖ := by
      by_cases hyr : r ≤ ‖y‖
      · have hy1 : 1 ≤ ‖y‖ := hr1.trans hyr
        have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
        have hcomp : fderiv ℝ (ψ k) y = r⁻¹ • fderiv ℝ χ (r⁻¹ • y) := by
          change fderiv ℝ (fun z ↦ χ (r⁻¹ • z)) y = _
          rw [fderiv_comp_smul]
        have hs : ‖fderiv ℝ (ψ k) y‖ * ‖y‖ ≤ Cχ := by
          rw [hcomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
          have h := (Real.le_norm_self _).trans (hCχ (r⁻¹ • y))
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)] at h
          linarith
        have hV' := talentiProfile_le_mul_norm_fderiv_of_one_le hp hpn hy1
        have hsplit : ‖fderiv ℝ (ψ k) y‖ * talentiProfile p y =
            (‖fderiv ℝ (ψ k) y‖ * ‖y‖) * (‖y‖⁻¹ * talentiProfile p y) := by
          field_simp [hy0.ne']
        rw [hsplit]
        have hnn_lhs : 0 ≤ ‖y‖⁻¹ * talentiProfile p y :=
          mul_nonneg (inv_nonneg.mpr hy0.le) (talentiProfile_nonneg hp hpn y)
        calc (‖fderiv ℝ (ψ k) y‖ * ‖y‖) * (‖y‖⁻¹ * talentiProfile p y)
            ≤ Cχ * (A * ‖fderiv ℝ (talentiProfile p) y‖) :=
              mul_le_mul hs hV' hnn_lhs hCχ0
          _ = Cχ * A * ‖fderiv ℝ (talentiProfile p) y‖ := by ring
      · have hy_lt : ‖y‖ < r := lt_of_not_ge hyr
        have hev : ψ k =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy_lt)] with z hz
          apply χ.one_of_mem_closedBall
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
            hχ_rIn, inv_mul_le_iff₀ hr0, mul_one]
          exact (mem_ball_zero_iff.mp hz).le
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_mul]
        positivity
    rw [← (InnerProductSpace.toDual ℝ E).norm_map, map_sub, toDual_gradient, toDual_gradient,
      norm_gradient_eq_norm_fderiv, hd_prod]
    have hψ_abs : |ψ k y| ≤ 1 := abs_le.mpr ⟨by linarith [χ.nonneg (x := r⁻¹ • y)], χ.le_one⟩
    calc ‖ψ k y • fderiv ℝ (talentiProfile p) y + talentiProfile p y • fderiv ℝ (ψ k) y -
            fderiv ℝ (talentiProfile p) y‖
        ≤ ‖ψ k y • fderiv ℝ (talentiProfile p) y + talentiProfile p y • fderiv ℝ (ψ k) y‖ +
            ‖fderiv ℝ (talentiProfile p) y‖ := norm_sub_le _ _
      _ ≤ ‖ψ k y • fderiv ℝ (talentiProfile p) y‖ + ‖talentiProfile p y • fderiv ℝ (ψ k) y‖ +
            ‖fderiv ℝ (talentiProfile p) y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ B * ‖fderiv ℝ (talentiProfile p) y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (talentiProfile_nonneg hp hpn y), mul_comm (talentiProfile p y)]
        dsimp only [B]
        nlinarith [mul_le_mul_of_nonneg_right hψ_abs
          (norm_nonneg (fderiv ℝ (talentiProfile p) y))]
  have hg_grad_lim : Tendsto (fun k ↦ eLpNorm (gradient (g k) - gradient (talentiProfile p))
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := B.toNNReal) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun k ↦
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hg_c1 k).continuous_fderiv one_ne_zero)).aestronglyMeasurable)
      (memLp_gradient_talentiProfile hp hpn)
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ by
        simpa only [ofReal_norm, ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_mul hB_nn] using
          ENNReal.ofReal_le_ofReal (hg_grad_bound k y))
      (Eventually.of_forall fun y ↦ (tendsto_congr'
        ((hg_eq_ev y).mono fun k hk ↦ hk.gradient_eq)).mpr tendsto_const_nhds)
  have hex_phi (k : ℕ) : ∃ phi : 𝓓((⊤ : Opens E), ℝ),
      eLpNorm ((phi : E → ℝ) - g k) (ENNReal.ofReal (sobolevConjugate n p)) volume <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      eLpNorm (gradient (phi : E → ℝ) - gradient (g k)) (ENNReal.ofReal p) volume <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    exists_testFunction_approx_of_contDiff_hasCompactSupport hp hpn (hg_c1 k) (hg_supp k)
      (ENNReal.ofReal_pos.mpr (by positivity))
  choose phi hphi_val hphi_grad using hex_phi
  have hinv_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨phi, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hinv_lim.add hg_val_lim)
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun k ↦ ?_)
    have hsplit : (phi k : E → ℝ) - talentiProfile p =
        ((phi k : E → ℝ) - g k) + (g k - talentiProfile p) := by
      ext y; simp
    rw [hsplit]
    exact (eLpNorm_add_le (f := (phi k : E → ℝ) - g k) (g := g k - talentiProfile p)
      hpstar_fact.out).trans (add_le_add (hphi_val k).le le_rfl)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hinv_lim.add hg_grad_lim)
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun k ↦ ?_)
    have hsplit : gradient (phi k : E → ℝ) - gradient (talentiProfile p) =
        (gradient (phi k : E → ℝ) - gradient (g k)) +
          (gradient (g k) - gradient (talentiProfile p)) := by
      ext y; simp
    rw [hsplit]
    exact (eLpNorm_add_le (f := gradient (phi k : E → ℝ) - gradient (g k))
      (g := gradient (g k) - gradient (talentiProfile p)) hp_fact.out).trans
      (add_le_add (hphi_grad k).le le_rfl)

/-- Existence of the Talenti profile element in `D^{1,p}_0(ℝⁿ)` (`1 < p < n`). -/
theorem exists_talentiProfileD1p0 {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ V : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) V :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] talentiProfile p ∧
      (V : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) =ᵐ[volume] gradient (talentiProfile p) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨phi, hval, hgrad⟩ := exists_testFunction_tendsto_talentiProfile (n := n) hp hpn
  have hle : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) ≤ volume :=
    Measure.restrict_le_self
  have heq_val (k : ℕ) : eLpNorm ((phi k : E → ℝ) - talentiProfile p)
      (ENNReal.ofReal (sobolevConjugate n p)) (volume.restrict (⊤ : Opens E)) =
      eLpNorm ((phi k : E → ℝ) - talentiProfile p)
      (ENNReal.ofReal (sobolevConjugate n p)) volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have heq_grad (k : ℕ) : eLpNorm (gradient (phi k : E → ℝ) - gradient (talentiProfile p))
      (ENNReal.ofReal p) (volume.restrict (⊤ : Opens E)) =
      eLpNorm (gradient (phi k : E → ℝ) - gradient (talentiProfile p))
      (ENNReal.ofReal p) volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨V, hV_val, hV_grad⟩ := D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    (mu := volume) (Omega := ⊤) (p := ENNReal.ofReal p)
    (pstar := ENNReal.ofReal (sobolevConjugate n p)) ENNReal.ofReal_ne_top
    (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
    ((memLp_talentiProfile hp hpn).mono_measure hle)
    ((memLp_gradient_talentiProfile hp hpn).mono_measure hle) phi
    (hval.congr fun k ↦ (heq_val k).symm) (hgrad.congr fun k ↦ (heq_grad k).symm)
  exact ⟨V, ae_restrict_iff' MeasurableSet.univ |>.mp hV_val |>.mono fun _ h ↦ h trivial,
    ae_restrict_iff' MeasurableSet.univ |>.mp hV_grad |>.mono fun _ h ↦ h trivial⟩

/-- **Canonical Talenti profile element in `D^{1,p}_0(ℝⁿ)`** (`1 < p < n`), defined via
`exists_talentiProfileD1p0` (and `0` outside `1 < p < n`). -/
def talentiProfileD1p0 (n : ℕ) (p : ℝ)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) :=
  if h : 1 < p ∧ p < n then (exists_talentiProfileD1p0 h.1 h.2).choose else 0

/-- Unfolding lemma for `TauCeti.talentiProfileD1p0`. -/
theorem talentiProfileD1p0_def (n : ℕ) (p : ℝ)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    talentiProfileD1p0 n p =
      if h : 1 < p ∧ p < n then (exists_talentiProfileD1p0 h.1 h.2).choose else 0 := by rfl

/-- Sobolev embedding of `talentiProfileD1p0 n p` equals `talentiProfile p` almost everywhere. -/
theorem sobolevEmbeddingL_talentiProfileD1p0_ae {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
        (talentiProfileD1p0 n p) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] talentiProfile p := by
  have hcond : 1 < p ∧ p < n := ⟨hp, hpn⟩
  rw [talentiProfileD1p0_def, dite_eq_left hcond]
  exact (exists_talentiProfileD1p0 hp hpn).choose_spec.1

/-- The recorded gradient of `talentiProfileD1p0 n p` equals `gradient (talentiProfile p)` a.e. -/
theorem coe_talentiProfileD1p0_ae {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ((talentiProfileD1p0 n p :
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      gradient (talentiProfile p) := by
  have hcond : 1 < p ∧ p < n := ⟨hp, hpn⟩
  rw [talentiProfileD1p0_def, dite_eq_left hcond]
  exact (exists_talentiProfileD1p0 hp hpn).choose_spec.2

/-- Exact `D^{1,p}_0` norm of `talentiProfileD1p0 n p`: `‖V‖ = (sharpSobolevConst n p)⁻¹`. -/
theorem norm_talentiProfileD1p0 {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ‖talentiProfileD1p0 n p‖ = (sharpSobolevConst n p)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have hrpow : ‖talentiProfileD1p0 n p‖ ^ p = ((sharpSobolevConst n p)⁻¹) ^ p := by
    rw [← D1p0.integral_norm_rpow_eq_norm_rpow hp,
      Real.inv_rpow hS.le, ← Real.rpow_neg hS.le, ← integral_norm_fderiv_talentiProfile_rpow hp hpn]
    refine integral_congr_ae ?_
    filter_upwards [coe_talentiProfileD1p0_ae hp hpn] with y hy
    rw [hy, norm_gradient_eq_norm_fderiv]
  exact (Real.rpow_left_inj (norm_nonneg _) (inv_nonneg.mpr hS.le) hp0.ne').mp hrpow

/-- **Canonical Talenti bubble element in `D^{1,p}_0(ℝⁿ)`**:
`c • translate (-y₀) (dilate lam hlam (talentiProfileD1p0 n p))` when `0 < lam`, and `0` when
`lam ≤ 0`. -/
def talentiBubbleD1p0 (n : ℕ) (p c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) :=
  if hlam : 0 < lam then
    c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
      (D1p0.dilate volume (ENNReal.ofReal p) lam hlam (talentiProfileD1p0 n p))
  else 0

/-- Unfolding lemma for `TauCeti.talentiBubbleD1p0`. -/
theorem talentiBubbleD1p0_def (n : ℕ) (p c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    talentiBubbleD1p0 n p c lam y₀ =
      if hlam : 0 < lam then
        c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
          (D1p0.dilate volume (ENNReal.ofReal p) lam hlam (talentiProfileD1p0 n p))
      else 0 := by rfl

@[simp]
theorem talentiBubbleD1p0_one_one_zero (n : ℕ) (p : ℝ)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    talentiBubbleD1p0 n p 1 1 0 = talentiProfileD1p0 n p := by
  rw [talentiBubbleD1p0_def, dite_eq_left one_pos,
    neg_zero, D1p0.dilate_one, D1p0.translate_zero, one_smul]

/-- Norm of `talentiBubbleD1p0 n p c lam y₀` for `0 < lam`: `|c| * (sharpSobolevConst n p)⁻¹`. -/
theorem norm_talentiBubbleD1p0 {n : ℕ} {p c lam : ℝ} (hp : 1 < p) (hpn : p < n) (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ‖talentiBubbleD1p0 n p c lam y₀‖ = |c| * (sharpSobolevConst n p)⁻¹ := by
  rw [talentiBubbleD1p0_def, dite_eq_left hlam, norm_smul,
    Real.norm_eq_abs, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    norm_talentiProfileD1p0 hp hpn]

/-- The Sobolev embedding of `talentiBubbleD1p0 n p c lam y₀` (`0 < lam`) equals
`talentiBubble p c lam y₀` almost everywhere. -/
theorem sobolevEmbeddingL_talentiBubbleD1p0_ae {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
        (talentiBubbleD1p0 n p c lam y₀) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      talentiBubble p c lam y₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_haar : nu.IsAddHaarMeasure := by
    dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  have hae_of_nu {P : E → Prop} (h : ∀ᵐ x ∂nu, P x) : ∀ᵐ x ∂(volume : Measure E), P x :=
    (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  rw [talentiBubbleD1p0_def, dite_eq_left hlam, map_smul,
    D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top hexp,
    D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top hexp hlam]
  set fV : Lp ℝ psE nu := D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p)
  have hV_ae : (fV : E → ℝ) =ᵐ[volume] talentiProfile p :=
    sobolevEmbeddingL_talentiProfileD1p0_ae hp hpn
  have hdil_ae : ⇑(nu.dilateLp ℝ psE lam hlam fV) =ᵐ[volume]
      fun x ↦ lam ^ (-((n : ℝ) / sobolevConjugate n p)) • talentiProfile p (lam⁻¹ • x) := by
    have h1 := hae_of_nu (Measure.coeFn_dilateLp (μ := nu) (𝕜 := ℝ) hlam fV)
    have h2 : (fun x ↦ fV (lam⁻¹ • x)) =ᵐ[volume] fun x ↦ talentiProfile p (lam⁻¹ • x) :=
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hlam.ne')).ae_eq_comp hV_ae
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hpstar_pos.le]
    exact congrArg _ hx2
  set fdil := nu.dilateLp ℝ psE lam hlam fV
  have htr_ae : ⇑(nu.translateLp psE (-y₀) fdil) =ᵐ[volume] fun x ↦ fdil (x + -y₀) :=
    hae_of_nu (Measure.coeFn_translateLp (mu := nu) (-y₀) fdil)
  have htr_dil := (measurePreserving_add_right volume (-y₀)).quasiMeasurePreserving.ae_eq_comp
    hdil_ae
  filter_upwards [hae_of_nu (Lp.coeFn_smul c (nu.translateLp psE (-y₀) fdil)),
    htr_ae, htr_dil] with y hy1 hy2 hy3
  have hexp_eq : -((n : ℝ) / sobolevConjugate n p) = -((n : ℝ) - p) / p := by
    rw [sobolevConjugate_def]
    have hn0 : (n : ℝ) ≠ 0 := (hp0.trans hpn).ne'
    have hnp : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
    field_simp [hp0.ne', hn0, hnp]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hy1 hy3 ⊢
  rw [hy1, hy2, hy3, hexp_eq, ← sub_eq_add_neg, talentiBubble_def, mul_assoc]

/-- The recorded gradient of `talentiBubbleD1p0 n p c lam y₀` (`0 < lam`) equals
`gradient (talentiBubble p c lam y₀)` almost everywhere. -/
theorem coe_talentiBubbleD1p0_ae {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ((talentiBubbleD1p0 n p c lam y₀ :
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      gradient (talentiBubble p c lam y₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_haar : nu.IsAddHaarMeasure := by
    dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  have hae_of_nu {P : E → Prop} (h : ∀ᵐ x ∂nu, P x) : ∀ᵐ x ∂(volume : Measure E), P x :=
    (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
  let pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [talentiBubbleD1p0_def, dite_eq_left hlam,
    Submodule.coe_smul_of_tower]
  set gV : Lp E pE nu := (talentiProfileD1p0 n p : Lp E pE nu)
  have hgV_ae : (gV : E → E) =ᵐ[volume] gradient (talentiProfile p) :=
    coe_talentiProfileD1p0_ae hp hpn
  have hdil_ae : ⇑(nu.dilateLp ℝ pE lam hlam gV) =ᵐ[volume]
      fun x ↦ lam ^ (-((n : ℝ) / p)) • gradient (talentiProfile p) (lam⁻¹ • x) := by
    have h1 := hae_of_nu (Measure.coeFn_dilateLp (μ := nu) (𝕜 := ℝ) hlam gV)
    have h2 := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hlam.ne')).ae_eq_comp hgV_ae
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hp0.le]
    exact congrArg _ hx2
  set gdil := nu.dilateLp ℝ pE lam hlam gV
  have htr_ae : ⇑(nu.translateLp pE (-y₀) gdil) =ᵐ[volume] fun x ↦ gdil (x + -y₀) :=
    hae_of_nu (Measure.coeFn_translateLp (mu := nu) (-y₀) gdil)
  have htr_dil := (measurePreserving_add_right volume (-y₀)).quasiMeasurePreserving.ae_eq_comp
    hdil_ae
  have hcoe : ((D1p0.translate volume pE (-y₀) (D1p0.dilate volume pE lam hlam
      (talentiProfileD1p0 n p)) : D1p0 volume ⊤ pE) : Lp E pE nu) =
      nu.translateLp pE (-y₀) gdil := by
    rw [D1p0.coe_translate, D1p0.coe_dilate]
  rw [hcoe]
  filter_upwards [hae_of_nu (Lp.coeFn_smul c (nu.translateLp pE (-y₀) gdil)),
    htr_ae, htr_dil] with y hy1 hy2 hy3
  simp only [Pi.smul_apply, Function.comp_apply] at hy1 hy3 ⊢
  rw [hy1, hy2, hy3, ← sub_eq_add_neg, smul_smul]
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, (hasFDerivAt_talentiBubble hp c lam y₀ y).fderiv, smul_apply,
    ← inner_gradient_left, real_inner_smul_left, smul_eq_mul]
  congr 1
  have hexp : lam ^ (-((n : ℝ) - p) / p) * lam⁻¹ = lam ^ (-((n : ℝ) / p)) := by
    rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    congr 1; field_simp [hp0.ne']; ring
  rw [mul_assoc c, hexp]

end TalentiD1p0

/-! ### 3. Weak Euler–Lagrange identity on `D^{1,p}_0(ℝⁿ)` -/

section EulerLagrange

/-- `PDE.pLaplaceVec p (gradient (talentiProfile p) ·)` belongs to `L^{p/(p-1)}(ℝⁿ, ℝⁿ)`. -/
theorem memLp_pLaplaceVec_gradient_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ PDE.pLaplaceVec p (gradient (talentiProfile p) y))
      (ENNReal.ofReal (p / (p - 1))) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hgrad_cont : Continuous (gradient (talentiProfile p : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      PDE.pLaplaceVec p (gradient (talentiProfile p) y)) :=
    (PDE.continuous_pLaplaceVec hp).comp hgrad_cont
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
  refine (integrable_norm_fderiv_talentiProfile_rpow (n := n) hp hpn).congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [PDE.norm_pLaplaceVec hp, norm_gradient_eq_norm_fderiv,
    ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp1.ne']

/-- `talentiProfile p ^ (sobolevConjugate n p - 1)` belongs to `L^{p*/(p*-1)}(ℝⁿ)`. -/
theorem memLp_talentiProfile_rpow_sub_one {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ talentiProfile p y ^ (sobolevConjugate n p - 1))
      (ENNReal.ofReal (sobolevConjugate n p / (sobolevConjugate n p - 1))) volume := by
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hps0 : 0 < sobolevConjugate n p := zero_lt_one.trans hps1
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hq0 : 0 < sobolevConjugate n p / (sobolevConjugate n p - 1) := div_pos hps0 hps_sub
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ (sobolevConjugate n p - 1)) :=
    (contDiff_talentiProfile hp).continuous.rpow_const fun _ ↦ Or.inr hps_sub.le
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
  refine (integrable_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn).congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hVnn := talentiProfile_nonneg hp hpn y
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hVnn _),
    ← Real.rpow_mul hVnn, mul_div_cancel₀ _ hps_sub.ne']

/-- Euler–Lagrange identity on `C_c^1(ℝⁿ)`:
`∫ ⟪J_p(∇V), ∇φ⟫ = S_{n,p}^{-p} ∫ V^{p*-1} φ`. -/
theorem talenti_eulerLagrange_of_contDiff_hasCompactSupport {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {phi : EuclideanSpace ℝ (Fin n) → ℝ}
    (hphi : ContDiff ℝ 1 phi) (hsupp : HasCompactSupport phi) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gradient phi y⟫ =
      sharpSobolevConst n p ^ (-p) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ (sobolevConjugate n p - 1) * phi y := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set μ := (volume : Measure E).toSphere
  have hgrad_phi_cont : Continuous (gradient phi) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hphi.continuous_fderiv one_ne_zero)
  have hgrad_phi_supp : HasCompactSupport (gradient phi) :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun y hy ↦ by
      by_contra hnot
      have heq : phi =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport phi).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [gradient, heq.fderiv_eq])
  have hgrad_V_cont : Continuous (gradient (talentiProfile p : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)
  have hJp_cont : Continuous (fun y : E ↦ PDE.pLaplaceVec p (gradient (talentiProfile p) y)) :=
    (PDE.continuous_pLaplaceVec hp).comp hgrad_V_cont
  have hlhs_int : Integrable (fun y : E ↦
      ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gradient phi y⟫) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_support_subset_isCompact hgrad_phi_supp fun y hy ↦ by
        by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hVp_cont : Continuous (fun y : E ↦ talentiProfile p y ^ (sobolevConjugate n p - 1)) :=
    (contDiff_talentiProfile hp).continuous.rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr (one_lt_sobolevConjugate hp hpn).le)
  have hrhs_int : Integrable (fun y : E ↦
      talentiProfile p y ^ (sobolevConjugate n p - 1) * phi y) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hsupp.mul_left
  let f : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : E) 1, phi (r • u.val) ∂μ
  let f' : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : E) 1, ⟪gradient phi (r • u.val), u.val⟫ ∂μ
  have hf_deriv (r : ℝ) : HasDerivAt f (f' r) r := by
    simpa [f, f'] using MvPolynomial.hasDerivAt_sphere_integral hphi (1 : C(sphere (0 : E) 1, ℝ)) r
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun r ↦ (hf_deriv r).continuousAt
  have hf'_cont : Continuous f' :=
    MvPolynomial.continuous_integral_toSphere_of_continuous
      (F := fun (r : ℝ) (u : sphere (0 : E) 1) ↦ ⟪gradient phi (r • u.val), u.val⟫)
      (by
        change Continuous (fun p : ℝ × sphere (0 : E) 1 ↦ ⟪gradient phi (p.1 • p.2.val), p.2.val⟫)
        fun_prop)
  set W : ℝ → ℝ := fun s ↦
    s ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p s| ^ (p - 2) * talentiRadialDeriv n p s
  set M : ℝ → ℝ := fun s ↦
    sharpSobolevConst n p ^ (-p) * s ^ ((n : ℝ) - 1) *
      talentiRadial n p s ^ (sobolevConjugate n p - 1)
  have hpol_int {g : E → ℝ} (hg : Integrable g volume) :
      IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
        ∫ u : sphere (0 : E) 1, g (r • u.val) ∂μ) (Ioi 0) := by
    have h1 :=
      (TauCeti.integrable_and_integral_eq_integral_prod_toSphere g hg).1.integral_prod_right
    rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) •
        ∫ u : sphere (0 : E) 1, g (r • u.val) ∂μ) (Ioi 0) := by
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
      exact h1.congr (ae_of_all _ fun r ↦ by
        dsimp only [μ]
        simp [ENNReal.toReal_ofReal (pow_nonneg r.property.le _)])
    exact h2.congr_fun (fun r _ ↦ by
      dsimp only
      rw [smul_eq_mul, finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1,
        Nat.cast_one]) measurableSet_Ioi
  have hlhs_pt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ ((n : ℝ) - 1) * (∫ u : sphere (0 : E) 1,
        ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) (r • u.val)),
          gradient phi (r • u.val)⟫ ∂μ) = W r * f' r := by
    have hr0 : 0 < r := hr
    have hpt (u : sphere (0 : E) 1) :
        ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) (r • u.val)), gradient phi (r • u.val)⟫ =
          (|talentiRadialDeriv n p r| ^ (p - 2) * talentiRadialDeriv n p r) *
            ⟪gradient phi (r • u.val), u.val⟫ := by
      have hru_ne : r • u.val ≠ 0 := smul_ne_zero hr0.ne' (norm_ne_zero_iff.mp (by simp))
      have hnorm_ru : ‖r • u.val‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
      have hunit : r⁻¹ • (r • u.val) = u.val := inv_smul_smul₀ hr0.ne' u.val
      rw [PDE.pLaplaceVec_def, norm_gradient_talentiProfile hp hpn,
        gradient_talentiProfile_of_ne hp hru_ne, hnorm_ru, hunit,
        real_inner_smul_left, real_inner_smul_left, real_inner_comm u.val]
      ring
    dsimp only [W, f']
    simp_rw [hpt, integral_const_mul]; ring
  have hrhs_pt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      sharpSobolevConst n p ^ (-p) * (r ^ ((n : ℝ) - 1) *
        ∫ u : sphere (0 : E) 1,
          talentiProfile p (r • u.val) ^ (sobolevConjugate n p - 1) * phi (r • u.val) ∂μ) =
        M r * f r := by
    have hr0 : 0 < r := hr
    have hpt (u : sphere (0 : E) 1) :
        talentiProfile p (r • u.val) ^ (sobolevConjugate n p - 1) * phi (r • u.val) =
          talentiRadial n p r ^ (sobolevConjugate n p - 1) * phi (r • u.val) := by
      rw [talentiProfile_eq_talentiRadial, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_eq_of_mem_sphere u, mul_one]
    dsimp only [M, f]
    simp_rw [hpt, integral_const_mul]; ring
  have hWf'_int : IntegrableOn (fun r ↦ W r * f' r) (Ioi 0) :=
    (hpol_int hlhs_int).congr_fun hlhs_pt measurableSet_Ioi
  have hMf_int : IntegrableOn (fun r ↦ M r * f r) (Ioi 0) :=
    IntegrableOn.congr_fun ((hpol_int hrhs_int).const_mul (sharpSobolevConst n p ^ (-p))) hrhs_pt
      measurableSet_Ioi
  have hlhs_polar : ∫ y : E,
      ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gradient phi y⟫ =
      ∫ r in Ioi (0 : ℝ), W r * f' r := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hlhs_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [smul_eq_mul, show r ^ (Module.finrank ℝ E - 1) = r ^ ((n : ℝ) - 1) by
      rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one]]
    exact hlhs_pt r hr
  have hrhs_polar : sharpSobolevConst n p ^ (-p) *
      (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 1) * phi y) =
      ∫ r in Ioi (0 : ℝ), M r * f r := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hrhs_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [smul_eq_mul, show r ^ (Module.finrank ℝ E - 1) = r ^ ((n : ℝ) - 1) by
      rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one]]
    exact hrhs_pt r hr
  rw [hlhs_polar, hrhs_polar]
  -- Integrate `(W * f)' = -M * f + W * f'` on `Ioo (1/(k+2)) (k+2)` and pass to `k → ∞`.
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall 0
  have hf_atTop : ∀ᶠ r : ℝ in atTop, W r * f r = 0 := by
    refine eventually_ge_atTop (max R₀ 1 + 1) |>.mono fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
    have h0 (u : sphere (0 : E) 1) : phi (r • u.val) = 0 := by
      by_contra hne
      have hm := mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport _ hne))
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one] at hm
      linarith [le_max_left R₀ 1]
    simp [f, h0]
  have hWf_atTop : Tendsto (fun r : ℝ ↦ W r * f r) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hf_atTop.mono fun _ h ↦ h.symm)
  have hWf_zero : Tendsto (fun ε : ℝ ↦ W ε * f ε) (𝓝[>] 0) (𝓝 0) := by
    have hW_lim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hn_pos : (0 : ℝ) < n := hp0.trans hpn
      let W_alt : ℝ → ℝ := fun s ↦ -((talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^
        (p - 1)) * (s ^ (n : ℝ) * (1 + s ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p))
      have hrew : ∀ s ∈ Ioi (0 : ℝ), W s = W_alt s := fun s hs ↦ by
        have hs0 : 0 < s := hs
        have hV' := talentiRadialDeriv_neg hp hpn hs0
        have habs : |talentiRadialDeriv n p s| ^ (p - 2) * talentiRadialDeriv n p s =
            -(|talentiRadialDeriv n p s| ^ (p - 1)) := by
          calc |talentiRadialDeriv n p s| ^ (p - 2) * talentiRadialDeriv n p s
              = |talentiRadialDeriv n p s| ^ (p - 2) * (-|talentiRadialDeriv n p s|) := by
                rw [abs_of_neg hV', neg_neg]
            _ = -(|talentiRadialDeriv n p s| ^ (p - 2) * |talentiRadialDeriv n p s|) := mul_neg _ _
            _ = -(|talentiRadialDeriv n p s| ^ (p - 1)) := by
                rw [← Real.rpow_add_one (abs_pos.mpr hV'.ne).ne']; congr 2; ring
        dsimp only [W, W_alt]
        rw [mul_assoc, habs, abs_talentiRadialDeriv_eq hp hpn hs0.le]
        have h1s : 0 < 1 + s ^ (p / (p - 1)) :=
          add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hs0.le _)
        have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
        have hα : 0 < ((n : ℝ) - p) / (p - 1) := div_pos (sub_pos.mpr hpn) hp1
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg hκ.le hα.le) (Real.rpow_nonneg hs0.le _))
            (Real.rpow_nonneg h1s.le _),
          Real.mul_rpow (mul_nonneg hκ.le hα.le) (Real.rpow_nonneg hs0.le _),
          ← Real.rpow_mul hs0.le, one_div_mul_cancel hp1.ne', Real.rpow_one,
          ← Real.rpow_mul h1s.le]
        have h1 : -(n : ℝ) / p * (p - 1) = -(n : ℝ) * (p - 1) / p := by ring
        have h2 : s ^ ((n : ℝ) - 1) * s = s ^ (n : ℝ) := by
          rw [← Real.rpow_add_one hs0.ne']; congr 1; ring
        rw [h1]
        calc s ^ ((n : ℝ) - 1) * -((talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ (p - 1) *
                s * (1 + s ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p))
            = -((talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ (p - 1)) *
                ((s ^ ((n : ℝ) - 1) * s) * (1 + s ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p)) := by
              ring
          _ = _ := by rw [h2]
      have hcont0 : ContinuousAt W_alt 0 := by
        refine ContinuousAt.mul continuousAt_const (ContinuousAt.mul ?_ ?_)
        · exact Real.continuousAt_rpow_const 0 _ (Or.inr hn_pos.le)
        · refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl ?_)
          · exact continuousAt_const.add
              (Real.continuousAt_rpow_const 0 _ (Or.inr (div_pos hp0 hp1).le))
          · simp [Real.zero_rpow (div_pos hp0 hp1).ne']
      have hval0 : W_alt 0 = 0 := by
        dsimp [W_alt]; rw [Real.zero_rpow hn_pos.ne', zero_mul, mul_zero]
      have ht0 : Tendsto W_alt (𝓝[>] 0) (𝓝 0) := by
        simpa [hval0] using hcont0.continuousWithinAt (s := Ioi 0) |>.tendsto
      exact ht0.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hrew s hs).symm)
    simpa using hW_lim.mul hf_cont.continuousAt.continuousWithinAt.tendsto
  have hWf_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ W s * f s) (W r * f' r - M r * f r) r :=
    fun r hr ↦ by
      have hdW : HasDerivAt W (-M r) r := talenti_radial_el_ode hp hpn hr
      exact ((hdW.mul (hf_deriv r)).congr_deriv (by ring))
  have hW_cont : ContinuousOn W (Ioi 0) := fun r hr ↦
    (talenti_radial_el_ode hp hpn hr).continuousAt.continuousWithinAt
  have hM_cont : ContinuousOn M (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ (hr : 0 < _) ↦ Or.inl hr.ne')).mul
      ((continuousOn_talentiRadial n p).rpow_const fun _ hr ↦
        Or.inl (talentiRadial_pos hp hpn hr.le).ne')
  have hIoo_eq : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      ∫ r in Ioo ε R, (W r * f' r - M r * f r) = W R * f R - W ε * f ε := by
    intro ε R hε hεR
    have hsub : Icc ε R ⊆ Ioi (0 : ℝ) := fun r hr ↦ hε.trans_le hr.1
    have hcont_prod : ContinuousOn (fun s ↦ W s * f s) (Icc ε R) :=
      (hW_cont.mono hsub).mul hf_cont.continuousOn
    have hcont_d : ContinuousOn (fun s ↦ W s * f' s - M s * f s) (Icc ε R) :=
      ((hW_cont.mono hsub).mul hf'_cont.continuousOn).sub
        ((hM_cont.mono hsub).mul hf_cont.continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεR hcont_prod
      (fun r hr ↦ hWf_deriv r (hsub ⟨hr.1.le, hr.2.le⟩))
      (hcont_d.intervalIntegrable_of_Icc (μ := volume) hεR)
    rwa [intervalIntegral.integral_of_le hεR, integral_Ioc_eq_integral_Ioo] at hftc
  have hunion : (⋃ k : ℕ, Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2)) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]; constructor
    · rintro ⟨k, hx1, _⟩; exact lt_trans (by positivity) hx1
    · intro hx
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt x⁻¹
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt x
      refine ⟨max k₁ k₂, ?_, ?_⟩
      · rw [one_div_lt (by positivity) hx, one_div]
        calc x⁻¹ < (k₁ : ℝ) := hk₁
          _ ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
          _ < ((max k₁ k₂ : ℕ) : ℝ) + 2 := by linarith
      · calc x < (k₂ : ℝ) := hk₂
          _ ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right k₁ k₂
          _ < ((max k₁ k₂ : ℕ) : ℝ) + 2 := by linarith
  have hlim_seq : ∀ (g : ℝ → ℝ), IntegrableOn g (Ioi 0) →
      Tendsto (fun k : ℕ ↦ ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2), g r)
        atTop (𝓝 (∫ r in Ioi (0 : ℝ), g r)) := fun g hg ↦ by
    have h0 := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
      (s := fun k : ℕ ↦ Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2))
      (fun _ ↦ measurableSet_Ioo)
      (fun k₁ k₂ hk ↦ Ioo_subset_Ioo
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) (by gcongr))
      (by rwa [hunion])
    rwa [hunion] at h0
  have hR_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop hR_top)
      (Eventually.of_forall fun k ↦ by change (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 2); positivity)
  have hlhs_seq : Tendsto (fun k : ℕ ↦ ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2),
      (W r * f' r - M r * f r)) atTop (𝓝 (∫ r in Ioi (0 : ℝ), (W r * f' r - M r * f r))) :=
    hlim_seq (fun r ↦ W r * f' r - M r * f r) (hWf'_int.sub hMf_int)
  have hrhs_seq : Tendsto (fun k : ℕ ↦ W ((k : ℝ) + 2) * f ((k : ℝ) + 2) -
      W ((1 : ℝ) / ((k : ℝ) + 2)) * f ((1 : ℝ) / ((k : ℝ) + 2))) atTop (𝓝 0) := by
    simpa using (hWf_atTop.comp hR_top).sub (hWf_zero.comp hε_zero)
  have heq_seq : (fun k : ℕ ↦ ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2),
        (W r * f' r - M r * f r)) =
      fun k : ℕ ↦ W ((k : ℝ) + 2) * f ((k : ℝ) + 2) -
        W ((1 : ℝ) / ((k : ℝ) + 2)) * f ((1 : ℝ) / ((k : ℝ) + 2)) := by
    ext k
    exact hIoo_eq ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2) (by positivity) (by
      have hge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one hge
        _ = 1 := one_div_one
        _ ≤ (k : ℝ) + 2 := hge)
  rw [heq_seq] at hlhs_seq
  have hzero := tendsto_nhds_unique hlhs_seq hrhs_seq
  rw [integral_sub hWf'_int hMf_int] at hzero
  exact sub_eq_zero.mp hzero

/-- **Weak Euler–Lagrange identity on `D^{1,p}_0(ℝⁿ)`**:
for every `v ∈ D^{1,p}_0(ℝⁿ)` (`1 < p < n`), both sides are integrable and
`∫ ⟪PDE.pLaplaceVec p (∇V), v⟫ = S_{n,p}^{-p} ∫ V^{p*-1} (sobolevEmbeddingL v)`. -/
theorem talenti_eulerLagrange_d1p0 {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y),
          (v : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
              (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y⟫) volume ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        talentiProfile p y ^ (sobolevConjugate n p - 1) *
          (D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) v :
            EuclideanSpace ℝ (Fin n) → ℝ) y) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n),
          ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y),
            (v : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
                (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y⟫ =
        sharpSobolevConst n p ^ (-p) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            talentiProfile p y ^ (sobolevConjugate n p - 1) *
              (D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) v :
                  EuclideanSpace ℝ (Fin n) → ℝ) y := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_eq : nu = volume := Measure.restrict_univ
  let pE := ENNReal.ofReal p
  let qE := ENNReal.ofReal (p / (p - 1))
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let qsE := ENNReal.ofReal (sobolevConjugate n p / (sobolevConjugate n p - 1))
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hq_fact : Fact ((1 : ℝ≥0∞) ≤ qE) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by
      have hp1 : 0 < p - 1 := sub_pos.mpr hp; rw [le_div_iff₀ hp1]; linarith)⟩
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  have hqs_fact : Fact ((1 : ℝ≥0∞) ≤ qsE) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by
      have hs1 : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
      rw [le_div_iff₀ hs1]; linarith)⟩
  have hpq : pE.HolderConjugate qE := holderConjugate_ofReal_div_sub_one hp
  have hpsqs : psE.HolderConjugate qsE := holderConjugate_ofReal_div_sub_one hps1
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
  let Jp_mem : MemLp (fun y : E ↦ PDE.pLaplaceVec p (gradient (talentiProfile p) y)) qE nu := by
    rw [hnu_eq]; exact memLp_pLaplaceVec_gradient_talentiProfile hp hpn
  let Vp_mem : MemLp (fun y : E ↦ talentiProfile p y ^ (sobolevConjugate n p - 1)) qsE nu := by
    rw [hnu_eq]; exact memLp_talentiProfile_rpow_sub_one hp hpn
  let Jp_Lp : Lp E qE nu := Jp_mem.toLp _
  let Vp_Lp : Lp ℝ qsE nu := Vp_mem.toLp _
  let B_grad : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let B_mass : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let L₁ : D1p0 volume ⊤ pE →L[ℝ] ℝ :=
    (B_grad.lpPairing nu qE pE Jp_Lp).comp (d1p0Submodule volume ⊤ pE).toSubmodule.subtypeL
  let L₂ : D1p0 volume ⊤ pE →L[ℝ] ℝ :=
    sharpSobolevConst n p ^ (-p) •
      (B_mass.lpPairing nu qsE psE Vp_Lp).comp (D1p0.sobolevEmbeddingL hexp)
  have hL₁_val (w : D1p0 volume ⊤ pE) :
      L₁ w = ∫ y : E, ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y),
        (w : Lp E pE nu) y⟫ := by
    change B_grad.lpPairing nu qE pE Jp_Lp (w : Lp E pE nu) = _
    rw [B_grad.lpPairing_eq_integral]
    have hcongr : ∫ y, B_grad (Jp_Lp y) ((w : Lp E pE nu) y) ∂nu =
        ∫ y, ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), (w : Lp E pE nu) y⟫ ∂nu := by
      refine integral_congr_ae ?_
      filter_upwards [Jp_mem.coeFn_toLp] with y hy
      dsimp only [B_grad, Jp_Lp]
      rw [innerSL_apply_apply, hy]
    rw [hcongr, hnu_eq]
  have hL₂_val (w : D1p0 volume ⊤ pE) :
      L₂ w = sharpSobolevConst n p ^ (-p) * ∫ y : E,
        talentiProfile p y ^ (sobolevConjugate n p - 1) *
          (D1p0.sobolevEmbeddingL hexp w : E → ℝ) y := by
    change sharpSobolevConst n p ^ (-p) *
      B_mass.lpPairing nu qsE psE Vp_Lp (D1p0.sobolevEmbeddingL hexp w) = _
    rw [B_mass.lpPairing_eq_integral]
    congr 1
    have hcongr : ∫ y, B_mass (Vp_Lp y) ((D1p0.sobolevEmbeddingL hexp w : Lp ℝ psE nu) y) ∂nu =
        ∫ y, talentiProfile p y ^ (sobolevConjugate n p - 1) *
          (D1p0.sobolevEmbeddingL hexp w : E → ℝ) y ∂nu := by
      refine integral_congr_ae ?_
      filter_upwards [Vp_mem.coeFn_toLp] with y hy
      dsimp only [B_mass, Vp_Lp]
      rw [ContinuousLinearMap.mul_apply', hy]
    rw [hcongr, hnu_eq]
  have hint_of_nu {g : E → ℝ} (hg : Integrable g nu) : Integrable g volume := by
    rwa [← hnu_eq]
  have hint₁ : Integrable (fun y : E ↦
      ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), (v : Lp E pE nu) y⟫) volume := by
    refine hint_of_nu ?_
    have h1 : Integrable (fun y : E ↦ B_grad (Jp_Lp y) ((v : Lp E pE nu) y)) nu :=
      L1.integrable_coeFn (B_grad.holderL nu qE pE 1 Jp_Lp (v : Lp E pE nu))
        |>.congr (B_grad.coeFn_holder Jp_Lp (v : Lp E pE nu))
    refine h1.congr ?_
    filter_upwards [Jp_mem.coeFn_toLp] with y hy
    dsimp only [B_grad, Jp_Lp]
    rw [innerSL_apply_apply, hy]
  have hint₂ : Integrable (fun y : E ↦
      talentiProfile p y ^ (sobolevConjugate n p - 1) *
        (D1p0.sobolevEmbeddingL hexp v : E → ℝ) y) volume := by
    refine hint_of_nu ?_
    have h2 : Integrable (fun y : E ↦
        B_mass (Vp_Lp y) ((D1p0.sobolevEmbeddingL hexp v : Lp ℝ psE nu) y)) nu :=
      L1.integrable_coeFn (B_mass.holderL nu qsE psE 1 Vp_Lp (D1p0.sobolevEmbeddingL hexp v))
        |>.congr (B_mass.coeFn_holder Vp_Lp (D1p0.sobolevEmbeddingL hexp v))
    refine h2.congr ?_
    filter_upwards [Vp_mem.coeFn_toLp] with y hy
    dsimp only [B_mass, Vp_Lp]
    rw [ContinuousLinearMap.mul_apply', hy]
  refine ⟨hint₁, hint₂, ?_⟩
  rw [← hL₁_val v, ← hL₂_val v]
  suffices hEq : L₁ = L₂ by rw [hEq]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  refine DenseRange.induction_on D1p0.denseRange_ofTestFunctionₗ (p := fun w ↦ L₁ w = L₂ w) w
    (isClosed_eq L₁.continuous L₂.continuous) fun phi ↦ ?_
  rw [hL₁_val, hL₂_val]
  have h1 : ∫ y : E, ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y),
      (D1p0.ofTestFunctionₗ volume ⊤ pE phi : Lp E pE nu) y⟫ =
      ∫ y : E, ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gradient (phi : E → ℝ) y⟫ := by
    refine integral_congr_ae ?_
    have hae := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) pE phi
    have hae_vol : ∀ᵐ y ∂(volume : Measure E),
        (D1p0.ofTestFunctionₗ volume ⊤ pE phi : Lp E pE nu) y = gradient (phi : E → ℝ) y := by
      rw [D1p0.coe_ofTestFunctionₗ]
      exact (ae_restrict_iff' MeasurableSet.univ).mp hae |>.mono fun _ hx ↦ hx trivial
    filter_upwards [hae_vol] with y hy
    rw [hy]
  have h2 : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 1) *
      (D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ volume ⊤ pE phi) : E → ℝ) y =
      ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 1) * (phi : E → ℝ) y := by
    refine integral_congr_ae ?_
    have hae : (D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ volume ⊤ pE phi) : E → ℝ) =ᵐ[nu]
        (phi : E → ℝ) := by
      rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top]
      exact testFunctionLp_apply_ae (mu := volume) psE phi
    have hae_vol : ∀ᵐ y ∂(volume : Measure E),
        (D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ volume ⊤ pE phi) : E → ℝ) y =
          (phi : E → ℝ) y :=
      (ae_restrict_iff' MeasurableSet.univ).mp hae |>.mono fun _ hx ↦ hx trivial
    filter_upwards [hae_vol] with y hy
    rw [hy]
  rw [h1, h2]
  exact talenti_eulerLagrange_of_contDiff_hasCompactSupport hp hpn
    (phi.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) phi.hasCompactSupport

end EulerLagrange


end TauCeti
