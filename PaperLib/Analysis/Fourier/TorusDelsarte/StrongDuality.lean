module

public import PaperLib.Analysis.Fourier.TorusDelsarte.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Delsarte Strong Duality and Extremal Witnesses on `UnitAddTorus`

This module proves **Delsarte strong duality** on the compact `d`-dimensional unit torus
`UnitAddTorus ι = (ℝ / ℤ)^ι` (`[Fintype ι]`) for any open symmetric neighborhood `Ω` of `0`:
`delsarteConstant Ω * delsarteDualConstant Ω = 1` (equivalently
`delsarteDualConstant Ω = (delsarteConstant Ω)⁻¹`).

The proof separates the point `-ψ₀` (for an even Urysohn bump `ψ₀` supported in `Ω`) from the
norm-closed convex cone `closure (C_{\ge 0} + V_0 + P + ℝ≥0 (t • 1 - ψ₀))` in
`C(UnitAddTorus ι, ℝ)` via `geometric_hahn_banach_closed_point`, represents the resulting positive
functional by a regular Borel measure via `RealRMK.rieszMeasure`, symmetrizes under `Neg.neg`,
and normalizes at `{0}`.

In addition, this module provides concrete intended-domain witnesses on `UnitAddTorus (Fin 1)`:
exact saturation for the open half-circle arc (`delsarteConstant = 1/2`,
`delsarteDualConstant = 2`) and the open quarter-circle arc (`delsarteConstant = 1/4`,
`delsarteDualConstant = 4`), plus a sharpness counterexample at the non-open symmetric zero set
`Ω = {0}` where `DelsartePrimalSet {0} = ∅`, `delsarteConstant {0} = 0`, and dual masses are
unbounded above. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.UnitAddTorus.delsarte_strongDuality`:
  `delsarteConstant Ω * delsarteDualConstant Ω = 1` for open symmetric zero neighborhoods
  `Ω ⊆ UnitAddTorus ι`.
* `PaperLib.UnitAddTorus.delsarteDualConstant_eq_inv_delsarteConstant`:
  `delsarteDualConstant Ω = (delsarteConstant Ω)⁻¹`.
* `PaperLib.UnitAddTorus.delsarteConstant_halfArc_finOne`,
  `PaperLib.UnitAddTorus.delsarteDualConstant_halfArc_finOne`: exact saturation `1/2` and `2` on
  the open half-circle arc `{x | dist x 0 < 1 / 2} ⊆ UnitAddTorus (Fin 1)`.
* `PaperLib.UnitAddTorus.delsarteConstant_quarterArc_finOne`,
  `PaperLib.UnitAddTorus.delsarteDualConstant_quarterArc_finOne`: exact saturation `1/4` and `4`
  on the open quarter-circle arc `{x | dist x 0 < 1 / 4} ⊆ UnitAddTorus (Fin 1)`.
* `PaperLib.UnitAddTorus.delsartePrimalSet_singleton_zero_eq_empty`,
  `PaperLib.UnitAddTorus.delsarteConstant_singleton_zero`,
  `PaperLib.UnitAddTorus.not_bddAbove_delsarteDualSet_singleton_zero`,
  `PaperLib.UnitAddTorus.delsarte_strongDuality_fails_singleton_zero`: negative sharpness witness at
  `Ω = {0}` showing openness cannot be dropped.

## References

* Henry Cohn and Noam Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003),
  DOI `10.4007/annals.2003.157.689`.
* Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge Univ. Press, 2004,
  DOI `10.1017/cbo9780511804441`.
* R. McEliece, E. Rodemich, H. Rumsey, and L. Welch, *New upper bounds on the rate of a code via
  the Delsarte-MacWilliams inequalities*, IEEE Trans. Inform. Theory 23 (1977),
  DOI `10.1109/tit.1977.1055688`.
* Xian-Jin Li and J. D. Vaaler, *Some trigonometric extremal functions and the Erdős-Turán type
  inequalities*, Indiana Univ. Math. J. 48 (1999), DOI `10.1512/iumj.1999.48.1508`.
* Frederik Broucke, Máté Matolcsi, Szilárd Gy. Révész, *On a question of Gowers related to
  Littlewood's conjecture*, arXiv:2607.27780 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter MeasureTheory Set
open scoped ComplexConjugate CompactlySupported ENNReal NNReal Topology

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### 1. Strong Duality via Hahn–Banach Separation and Riesz–Markov–Kakutani -/

section StrongDuality

variable {ι : Type*} [Fintype ι]

private def realCosMode (k : ι → ℤ) : C(UnitAddTorus ι, ℝ) where
  toFun x := (mFourier (-k) x).re
  continuous_toFun := Complex.continuous_re.comp (mFourier (-k)).continuous

private lemma mFourier_apply_neg_local (k : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier k (-x) = mFourier (-k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, AddCircle.fourier_apply, smul_neg,
    neg_smul]

private lemma ofReal_realCosMode (k : ι → ℤ) (x : UnitAddTorus ι) :
    ((realCosMode k x : ℝ) : ℂ) = (2 : ℂ)⁻¹ * (mFourier (-k) x + mFourier k x) := by
  change (((mFourier (-k) x).re : ℝ) : ℂ) = _
  rw [Complex.re_eq_add_conj, ← mFourier_neg, neg_neg]
  ring

private lemma isPosDefFourier_realCosMode (k : ι → ℤ) :
    IsPosDefFourier (realCosMode k) := by
  classical
  rw [isPosDefFourier_iff]
  intro m
  have hcoeff : mFourierCoeff (fun x ↦ ((realCosMode k x : ℝ) : ℂ)) m =
      (2 : ℂ)⁻¹ * (mFourierCoeff (mFourier (-k)) m + mFourierCoeff (mFourier k) m) := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ofReal_realCosMode,
      smul_eq_mul]
    have h1 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-m) x * mFourier (-k) x) :=
      ((mFourier (-m)).continuous.mul (mFourier (-k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h2 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-m) x * mFourier k x) :=
      ((mFourier (-m)).continuous.mul (mFourier k).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hrew (x : UnitAddTorus ι) :
        mFourier (-m) x * ((2 : ℂ)⁻¹ * (mFourier (-k) x + mFourier k x)) =
          (2 : ℂ)⁻¹ * (mFourier (-m) x * mFourier (-k) x + mFourier (-m) x * mFourier k x) := by
      ring
    simp_rw [hrew, integral_const_mul, integral_add h1 h2]
  rw [hcoeff, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

private lemma isPosDefFourier_sub_integral {φ : C(UnitAddTorus ι, ℝ)}
    (hφ : IsPosDefFourier φ) :
    IsPosDefFourier (φ - (∫ x, φ x) • (1 : C(UnitAddTorus ι, ℝ))) := by
  classical
  rw [isPosDefFourier_iff] at hφ ⊢
  let c : ℝ := ∫ x, φ x
  intro k
  have h1 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-k) x * (φ x : ℂ)) :=
    ((mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp φ.continuous))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-k) x * (c : ℂ)) :=
    ((mFourier (-k)).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsub : mFourierCoeff (fun x ↦ ((φ x - c : ℝ) : ℂ)) k =
      mFourierCoeff (fun x ↦ (φ x : ℂ)) k -
        (c : ℂ) * mFourierCoeff (mFourier (0 : ι → ℤ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Complex.ofReal_sub,
      mFourier_zero, one_apply, smul_eq_mul, mul_one, mul_sub]
    rw [integral_sub h1 h2, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  have hfun : (fun x : UnitAddTorus ι ↦
      (((φ - c • (1 : C(UnitAddTorus ι, ℝ))) x : ℝ) : ℂ)) =
      fun x ↦ ((φ x - c : ℝ) : ℂ) := by
    funext x; simp
  rw [hfun, hsub, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
  by_cases hk : k = 0
  · subst hk
    have h0re : (mFourierCoeff (fun x ↦ (φ x : ℂ)) 0).re = c := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      simp only [neg_zero, mFourier_zero, one_apply, one_smul]
      have hint : Integrable φ := φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      simpa [c] using
        (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)).symm
    have h0eq : mFourierCoeff (fun x ↦ (φ x : ℂ)) 0 = (c : ℂ) :=
      Complex.ext h0re (hφ 0).1
    simp [h0eq]
  · simp [hk, (hφ k).1, (hφ k).2]

/-- The convex cone `C_{\ge 0} + V_0 + P + ℝ≥0 (t • 1 - ψ₀)` in `C(UnitAddTorus ι, ℝ)` used in the
Hahn–Banach separation proof of strong duality. -/
private def dualityCone (Ω : Set (UnitAddTorus ι)) (ψ₀ : C(UnitAddTorus ι, ℝ)) (t : ℝ) :
    Set C(UnitAddTorus ι, ℝ) :=
  { f | ∃ (g v φ : C(UnitAddTorus ι, ℝ)) (r : ℝ),
      (∀ x, 0 ≤ g x) ∧ (v 0 = 0 ∧ ∀ x ∉ Ω, v x = 0) ∧ IsPosDefFourier φ ∧ 0 ≤ r ∧
        f = g + v + φ + r • (t • (1 : C(UnitAddTorus ι, ℝ)) - ψ₀) }

private lemma zero_mem_dualityCone (Ω : Set (UnitAddTorus ι)) (ψ₀ : C(UnitAddTorus ι, ℝ)) (t : ℝ) :
    (0 : C(UnitAddTorus ι, ℝ)) ∈ dualityCone Ω ψ₀ t :=
  ⟨0, 0, 0, 0, fun _ ↦ le_rfl, ⟨rfl, fun _ _ ↦ rfl⟩, isPosDefFourier_zero, le_rfl, by simp⟩

private lemma dualityCone_add {Ω : Set (UnitAddTorus ι)} {ψ₀ : C(UnitAddTorus ι, ℝ)} {t : ℝ}
    {f₁ f₂ : C(UnitAddTorus ι, ℝ)} (hf₁ : f₁ ∈ dualityCone Ω ψ₀ t)
    (hf₂ : f₂ ∈ dualityCone Ω ψ₀ t) : f₁ + f₂ ∈ dualityCone Ω ψ₀ t := by
  obtain ⟨g₁, v₁, φ₁, r₁, hg₁, ⟨hv₁0, hv₁c⟩, hφ₁, hr₁, rfl⟩ := hf₁
  obtain ⟨g₂, v₂, φ₂, r₂, hg₂, ⟨hv₂0, hv₂c⟩, hφ₂, hr₂, rfl⟩ := hf₂
  refine ⟨g₁ + g₂, v₁ + v₂, φ₁ + φ₂, r₁ + r₂,
    fun x ↦ add_nonneg (hg₁ x) (hg₂ x),
    ⟨by simp [hv₁0, hv₂0], fun x hx ↦ by simp [hv₁c x hx, hv₂c x hx]⟩,
    hφ₁.add (φ₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (φ₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hφ₂,
    add_nonneg hr₁ hr₂, ?_⟩
  ext x
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    one_apply, smul_eq_mul]
  ring

private lemma dualityCone_smul {Ω : Set (UnitAddTorus ι)} {ψ₀ : C(UnitAddTorus ι, ℝ)} {t : ℝ}
    {c : ℝ} (hc : 0 ≤ c) {f : C(UnitAddTorus ι, ℝ)} (hf : f ∈ dualityCone Ω ψ₀ t) :
    c • f ∈ dualityCone Ω ψ₀ t := by
  obtain ⟨g, v, φ, r, hg, ⟨hv0, hvc⟩, hφ, hr, rfl⟩ := hf
  refine ⟨c • g, c • v, c • φ, c * r,
    fun x ↦ mul_nonneg hc (hg x),
    ⟨by simp [hv0], fun x hx ↦ by simp [hvc x hx]⟩,
    hφ.smul hc, mul_nonneg hc hr, ?_⟩
  ext x
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    one_apply, smul_eq_mul]
  ring

private lemma convex_dualityCone (Ω : Set (UnitAddTorus ι)) (ψ₀ : C(UnitAddTorus ι, ℝ)) (t : ℝ) :
    Convex ℝ (dualityCone Ω ψ₀ t) := fun _ hx _ hy _ _ ha hb _ ↦
  dualityCone_add (dualityCone_smul ha hx) (dualityCone_smul hb hy)

private lemma neg_bump_notMem_closure_dualityCone {Ω : Set (UnitAddTorus ι)}
    (hΩopen : IsOpen Ω) (hΩ0 : 0 ∈ Ω) {ψ₀ : C(UnitAddTorus ι, ℝ)}
    (hψ0 : ψ₀ 0 = 1) (hψc : ∀ x ∉ Ω, ψ₀ x = 0) {t : ℝ} (ht : delsarteConstant Ω < t) :
    -ψ₀ ∉ closure (dualityCone Ω ψ₀ t) := by
  have hd_pos : 0 < delsarteConstant Ω := delsarteConstant_pos hΩopen hΩ0
  have hd_le_one : delsarteConstant Ω ≤ 1 := delsarteConstant_le_one Ω
  let ε : ℝ := delsarteConstant Ω / 4
  have hε_pos : 0 < ε := by positivity
  intro hmem
  obtain ⟨f, hf_cone, hf_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε_pos
  obtain ⟨g, v, φ, r, hg, ⟨hv0, hvc⟩, hφ, hr, rfl⟩ := hf_cone
  have hpt (x : UnitAddTorus ι) :
      g x + v x + φ x + r * (t - ψ₀ x) + ψ₀ x < ε := by
    have hnorm : ‖(g + v + φ + r • (t • (1 : C(UnitAddTorus ι, ℝ)) - ψ₀)) - (-ψ₀)‖ < ε := by
      rw [← dist_eq_norm, dist_comm]
      exact hf_dist
    have hx := (ContinuousMap.norm_coe_le_norm _ x).trans_lt hnorm
    have hle := le_abs_self
      (((g + v + φ + r • (t • (1 : C(UnitAddTorus ι, ℝ)) - ψ₀)) - (-ψ₀)) x)
    have hval : ((g + v + φ + r • (t • (1 : C(UnitAddTorus ι, ℝ)) - ψ₀)) - (-ψ₀)) x =
        g x + v x + φ x + r * (t - ψ₀ x) + ψ₀ x := by
      simp [sub_neg_eq_add]
    rw [Real.norm_eq_abs] at hx
    linarith
  let c : ℝ := ∫ x, φ x
  have hc_nn : 0 ≤ c := by
    have h0 := (isPosDefFourier_iff.mp hφ 0).2
    have hre : (mFourierCoeff (fun x ↦ (φ x : ℂ)) 0).re = c := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      simp only [neg_zero, mFourier_zero, one_apply, one_smul]
      have hint : Integrable φ := φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      simpa [c] using
        (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)).symm
    linarith
  let p : C(UnitAddTorus ι, ℝ) := φ - c • (1 : C(UnitAddTorus ι, ℝ))
  have hp_pd : IsPosDefFourier p := isPosDefFourier_sub_integral hφ
  have hp_int : ∫ x, p x = 0 := by
    change ∫ x, (φ x - c * 1) = 0
    have hint : Integrable φ := φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_sub hint (integrable_const _)]
    simp [c]
  have hp0_nn : 0 ≤ p 0 := by linarith [integral_le_eval_zero hp_pd]
  have hpt' (x : UnitAddTorus ι) :
      (g x + c) + v x + p x + r * t - (r - 1) * ψ₀ x < ε := by
    have h1 := hpt x
    have hpx : p x = φ x - c := by simp [p]
    linarith
  have hrt_ge : ε ≤ r * t := by
    by_contra hlt
    push Not at hlt
    have h0 := hpt' 0
    rw [hv0, hψ0] at h0
    have hg0 : 0 ≤ g 0 := hg 0
    have hrt_nn : 0 ≤ r * t := mul_nonneg hr (hd_pos.trans ht).le
    have hr_gt : 1 - ε < r := by linarith
    have hε_le : ε ≤ 1 / 4 := by dsimp only [ε]; linarith
    have h1 : (3 / 4 : ℝ) < r := by linarith [hr_gt, hε_le]
    have h2 : (3 / 4 : ℝ) * t < r * t := mul_lt_mul_of_pos_right h1 (hd_pos.trans ht)
    have hε_lt_t : ε < t / 4 := by dsimp only [ε]; linarith
    linarith
  let φ' : C(UnitAddTorus ι, ℝ) := p + (r * t - ε) • (1 : C(UnitAddTorus ι, ℝ))
  have hconst_pd : IsPosDefFourier ⇑((r * t - ε) • (1 : C(UnitAddTorus ι, ℝ))) := by
    have hfun : (⇑((r * t - ε) • (1 : C(UnitAddTorus ι, ℝ))) : UnitAddTorus ι → ℝ) =
        fun _ ↦ r * t - ε := by
      funext x; simp
    rw [hfun]
    exact isPosDefFourier_const (sub_nonneg.mpr hrt_ge)
  have hφ'_pd : IsPosDefFourier φ' :=
    hp_pd.add (p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (((r * t - ε) • (1 : C(UnitAddTorus ι, ℝ))).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)) hconst_pd
  have hφ'_int : ∫ x, φ' x = r * t - ε := by
    change ∫ x, (p x + (r * t - ε) * 1) = r * t - ε
    rw [integral_add (p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), hp_int]
    simp
  have hφ'_compl : ∀ x ∉ Ω, φ' x ≤ 0 := by
    intro x hxΩ
    have hx := hpt' x
    rw [hvc x hxΩ, hψc x hxΩ] at hx
    have hgx : 0 ≤ g x := hg x
    have hval : φ' x = p x + (r * t - ε) := by simp [φ']
    linarith
  have hφ'0_lt : φ' 0 < r - 1 := by
    have h0 := hpt' 0
    rw [hv0, hψ0] at h0
    have hg0 : 0 ≤ g 0 := hg 0
    have hval : φ' 0 = p 0 + (r * t - ε) := by simp [φ']
    linarith
  have hφ'0_nn : 0 ≤ φ' 0 := by
    have hval : φ' 0 = p 0 + (r * t - ε) := by simp [φ']
    linarith
  rcases eq_or_lt_of_le hφ'0_nn with hzero | hpos
  · have hrt_eq : r * t - ε ≤ 0 := by linarith [integral_le_eval_zero hφ'_pd]
    have hrt_exact : r * t = ε := by linarith
    have hr_gt1 : 1 < r := by linarith
    have h2 : t < r * t := by nlinarith [hr_gt1]
    have hε_lt_t : ε < t := by dsimp only [ε]; linarith
    linarith [hrt_exact, h2, hε_lt_t]
  · let φ_norm : C(UnitAddTorus ι, ℝ) := (φ' 0)⁻¹ • φ'
    have hφ_mem : φ_norm ∈ DelsartePrimalSet Ω := by
      rw [mem_delsartePrimalSet_iff]
      refine ⟨fun x hxΩ ↦ ?_, ?_, hφ'_pd.smul (inv_nonneg.mpr hpos.le)⟩
      · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (hφ'_compl x hxΩ)
      · simp [φ_norm, inv_mul_cancel₀ hpos.ne']
    have hint_le : ∫ x, φ_norm x ≤ delsarteConstant Ω := integral_le_delsarteConstant hφ_mem
    have hnorm_int : ∫ x, φ_norm x = (φ' 0)⁻¹ * (r * t - ε) := by
      change ∫ x, (φ' 0)⁻¹ * φ' x = _
      rw [integral_const_mul, hφ'_int]
    rw [hnorm_int] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    have hstep : r * t - ε ≤ delsarteConstant Ω * (r - 1) :=
      hmul.trans (by nlinarith)
    have hcontra : r * (t - delsarteConstant Ω) ≤ ε - delsarteConstant Ω := by linarith
    have hnonneg : 0 ≤ r * (t - delsarteConstant Ω) := mul_nonneg hr (sub_nonneg.mpr ht.le)
    have hneg_rhs : ε - delsarteConstant Ω < 0 := by dsimp only [ε]; linarith
    linarith [hcontra, hnonneg, hneg_rhs]

private lemma exists_dual_measure_univ_ge_inv {Ω : Set (UnitAddTorus ι)} (hΩopen : IsOpen Ω)
    (hΩ0 : 0 ∈ Ω) (hΩsym : ∀ x ∈ Ω, -x ∈ Ω) {t : ℝ} (ht : delsarteConstant Ω < t) :
    ∃ ν ∈ DelsarteDualSet Ω, t⁻¹ ≤ (ν Set.univ).toReal := by
  have hd_pos : 0 < delsarteConstant Ω := delsarteConstant_pos hΩopen hΩ0
  have ht_pos : 0 < t := hd_pos.trans ht
  have hdisj : Disjoint Ωᶜ ({0} : Set (UnitAddTorus ι)) :=
    Set.disjoint_singleton_right.mpr (notMem_compl_iff.mpr hΩ0)
  obtain ⟨ψ₁, hψ₁_compl, hψ₁_0, -⟩ :=
    exists_continuous_zero_one_of_isClosed hΩopen.isClosed_compl isClosed_singleton hdisj
  let ψ₀ : C(UnitAddTorus ι, ℝ) :=
    ⟨fun x ↦ (ψ₁ x + ψ₁ (-x)) / 2,
      ((ψ₁.continuous.add (ψ₁.continuous.comp continuous_neg)).div_const 2)⟩
  have hψ₀_0 : ψ₀ 0 = 1 := by
    change (ψ₁ 0 + ψ₁ (-0)) / 2 = 1
    simp [hψ₁_0 (Set.mem_singleton 0)]
  have hψ₀_neg (x : UnitAddTorus ι) : ψ₀ (-x) = ψ₀ x := by
    change (ψ₁ (-x) + ψ₁ (- -x)) / 2 = (ψ₁ x + ψ₁ (-x)) / 2
    rw [neg_neg, add_comm]
  have hψ₀_compl : ∀ x ∉ Ω, ψ₀ x = 0 := by
    intro x hxΩ
    have hnegΩ : -x ∉ Ω := fun hneg ↦ hxΩ (by simpa using hΩsym (-x) hneg)
    change (ψ₁ x + ψ₁ (-x)) / 2 = 0
    rw [hψ₁_compl hxΩ, hψ₁_compl hnegΩ]
    simp
  have hnotmem : -ψ₀ ∉ closure (dualityCone Ω ψ₀ t) :=
    neg_bump_notMem_closure_dualityCone hΩopen hΩ0 hψ₀_0 hψ₀_compl ht
  obtain ⟨ℓ, u, hℓ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
    (convex_dualityCone Ω ψ₀ t).closure isClosed_closure hnotmem
  have hu_pos : 0 < u := by
    have h0 := hℓ_lt 0 (subset_closure (zero_mem_dualityCone Ω ψ₀ t))
    simpa using h0
  have hℓ_nonpos : ∀ a ∈ dualityCone Ω ψ₀ t, ℓ a ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    have hbig : ℓ ((u / ℓ a + 1) • a) < u :=
      hℓ_lt _ (subset_closure (dualityCone_smul (by positivity) ha))
    rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hbig
    linarith
  let Λ : C_c(UnitAddTorus ι, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ -ℓ f.toContinuousMap
      map_add' := fun f g ↦ by
        change -ℓ (f.toContinuousMap + g.toContinuousMap) =
          -ℓ f.toContinuousMap + -ℓ g.toContinuousMap
        rw [map_add]; ring
      map_smul' := fun c f ↦ by
        change -ℓ (c • f.toContinuousMap) = c * -ℓ f.toContinuousMap
        rw [map_smul, smul_eq_mul]; ring
      monotone' := fun f g hfg ↦ by
        have hdiff_cone : g.toContinuousMap - f.toContinuousMap ∈ dualityCone Ω ψ₀ t :=
          ⟨g.toContinuousMap - f.toContinuousMap, 0, 0, 0, fun x ↦ sub_nonneg.mpr (hfg x),
            ⟨rfl, fun _ _ ↦ rfl⟩, isPosDefFourier_zero, le_rfl, by simp⟩
        have hle := hℓ_nonpos _ hdiff_cone
        rw [map_sub] at hle
        change -ℓ f.toContinuousMap ≤ -ℓ g.toContinuousMap
        linarith }
  let ν₀ : Measure (UnitAddTorus ι) := RealRMK.rieszMeasure Λ
  have hν₀_int (f : C(UnitAddTorus ι, ℝ)) : ∫ x, f x ∂ν₀ = -ℓ f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hΛ_v (v : C(UnitAddTorus ι, ℝ)) (hv0 : v 0 = 0) (hvc : ∀ x ∉ Ω, v x = 0) :
      -ℓ v = 0 := by
    have h1 : v ∈ dualityCone Ω ψ₀ t :=
      ⟨0, v, 0, 0, fun _ ↦ le_rfl, ⟨hv0, hvc⟩, isPosDefFourier_zero, le_rfl, by simp⟩
    have h2 : -v ∈ dualityCone Ω ψ₀ t :=
      ⟨0, -v, 0, 0, fun _ ↦ le_rfl, ⟨by simp [hv0], fun x hx ↦ by simp [hvc x hx]⟩,
        isPosDefFourier_zero, le_rfl, by simp⟩
    have hle1 := hℓ_nonpos v h1
    have hle2 := hℓ_nonpos (-v) h2
    rw [map_neg] at hle2
    linarith
  have hν₀_diff : ν₀ (Ω \ {0}) = 0 := by
    have hopen : IsOpen (Ω \ {0}) := hΩopen.sdiff isClosed_singleton
    rw [hopen.measure_eq_iSup_isCompact ν₀, ENNReal.iSup_eq_zero]
    intro K
    rw [ENNReal.iSup_eq_zero]
    intro hK_sub
    rw [ENNReal.iSup_eq_zero]
    intro hK_comp
    have hdisjK : Disjoint (Ω \ {0})ᶜ K :=
      Set.disjoint_compl_left_iff_subset.mpr hK_sub
    obtain ⟨χ, hχ_compl, hχ_K, hχ_Icc⟩ :=
      exists_continuous_zero_one_of_isClosed hopen.isClosed_compl hK_comp.isClosed hdisjK
    let χc : C_c(UnitAddTorus ι, ℝ) := ⟨χ, HasCompactSupport.of_compactSpace χ⟩
    have hle : ν₀ K ≤ ENNReal.ofReal (Λ χc) :=
      RealRMK.rieszMeasure_le_of_eq_one Λ (fun x ↦ (hχ_Icc x).1) hK_comp hχ_K
    have hΛχ : Λ χc = 0 := by
      refine hΛ_v χ ?_ ?_
      · exact hχ_compl (by simp)
      · intro x hxΩ
        exact hχ_compl (fun hm ↦ hxΩ hm.1)
    rw [hΛχ, ENNReal.ofReal_zero] at hle
    exact le_antisymm hle (by positivity)
  let ν₁ : Measure (UnitAddTorus ι) := (2 : ℝ≥0∞)⁻¹ • (ν₀ + ν₀.map Neg.neg)
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    constructor
    simp only [ν₁, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp)
      (ENNReal.add_lt_top.mpr
        ⟨measure_lt_top ν₀ Set.univ, measure_lt_top (ν₀.map Neg.neg) Set.univ⟩)
  have hν₁_diff : ν₁ (Ω \ {0}) = 0 := by
    have hpre : Neg.neg ⁻¹' (Ω \ {0}) ⊆ Ω \ {0} := by
      intro x hx
      refine ⟨by simpa using hΩsym (-x) hx.1, fun hx0 ↦ hx.2 ?_⟩
      rw [Set.mem_singleton_iff] at hx0 ⊢
      simp [hx0]
    have hmap : (ν₀.map Neg.neg) (Ω \ {0}) = 0 := by
      rw [Measure.map_apply measurable_neg (hΩopen.sdiff isClosed_singleton).measurableSet]
      exact measure_mono_null hpre hν₀_diff
    simp [ν₁, hν₀_diff, hmap]
  have hν₁_int (f : C(UnitAddTorus ι, ℝ)) :
      ∫ x, f x ∂ν₁ = (∫ x, f x ∂ν₀ + ∫ x, f (-x) ∂ν₀) / 2 := by
    have hf₀ : Integrable f ν₀ :=
      f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hfneg : Integrable f (ν₀.map Neg.neg) :=
      f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    dsimp only [ν₁]
    rw [integral_smul_measure, integral_add_measure hf₀ hfneg,
      integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable]
    simp [ENNReal.toReal_inv, div_eq_inv_mul]
  have hν₁_pd : IsPosDefMeasure ν₁ := by
    rw [isPosDefMeasure_iff]
    refine ⟨hν₁_fin, fun k ↦ ?_⟩
    have hcm_cone : realCosMode k ∈ dualityCone Ω ψ₀ t :=
      ⟨0, 0, realCosMode k, 0, fun _ ↦ le_rfl, ⟨rfl, fun _ _ ↦ rfl⟩,
        isPosDefFourier_realCosMode k, le_rfl, by simp⟩
    have hcm_nn : 0 ≤ -ℓ (realCosMode k) := by linarith [hℓ_nonpos _ hcm_cone]
    have hmf0 : Integrable (mFourier (-k)) ν₀ :=
      (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hmfneg : Integrable (mFourier (-k)) (ν₀.map Neg.neg) :=
      (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcalc : ∫ x, mFourier (-k) x ∂ν₁ = (((-ℓ (realCosMode k)) : ℝ) : ℂ) := by
      dsimp only [ν₁]
      rw [integral_smul_measure, integral_add_measure hmf0 hmfneg,
        integral_map measurable_neg.aemeasurable (mFourier (-k)).continuous.aestronglyMeasurable]
      have hsum : (∫ x, mFourier (-k) x ∂ν₀) + ∫ x, mFourier (-k) (-x) ∂ν₀ =
          ∫ x, (mFourier (-k) x + mFourier k x) ∂ν₀ := by
        have hmfneg_eval : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-k) (-x)) ν₀ :=
          ((mFourier (-k)).continuous.comp continuous_neg).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        rw [← integral_add hmf0 hmfneg_eval]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [mFourier_apply_neg_local, neg_neg]
      rw [hsum]
      have h2inv : (((2 : ℝ≥0∞)⁻¹).toReal : ℂ) = (2 : ℂ)⁻¹ := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      rw [Complex.real_smul, h2inv, ← integral_const_mul]
      have heq_integrand (x : UnitAddTorus ι) :
          (2 : ℂ)⁻¹ * (mFourier (-k) x + mFourier k x) = ((realCosMode k x : ℝ) : ℂ) :=
        (ofReal_realCosMode k x).symm
      simp_rw [heq_integrand]
      have hcm_int : Integrable (realCosMode k) ν₀ :=
        (realCosMode k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hofR := Complex.ofRealCLM.integral_comp_comm hcm_int
      simpa [hν₀_int] using hofR
    rw [hcalc]
    exact ⟨Complex.ofReal_im _, hcm_nn⟩
  have hν₁_psi : ∫ x, ψ₀ x ∂ν₁ = -ℓ ψ₀ := by
    rw [hν₁_int]
    simp_rw [hψ₀_neg, hν₀_int]
    ring
  have hν₁_zero_real : (ν₁ {0}).toReal = -ℓ ψ₀ := by
    have hint : Integrable ψ₀ ν₁ :=
      ψ₀.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsplit : ∫ x, ψ₀ x ∂ν₁ =
        (∫ x in ({0} : Set (UnitAddTorus ι)), ψ₀ x ∂ν₁) +
          ∫ x in ({0} : Set (UnitAddTorus ι))ᶜ, ψ₀ x ∂ν₁ :=
      (integral_add_compl (measurableSet_singleton 0) hint).symm
    have hae0 : ∀ᵐ x ∂ν₁.restrict ({0} : Set (UnitAddTorus ι))ᶜ, ψ₀ x = 0 := by
      rw [ae_restrict_iff' (measurableSet_singleton 0).compl, Filter.Eventually, mem_ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hν₁_diff
      change ¬ (x ∈ ({0} : Set (UnitAddTorus ι))ᶜ → ψ₀ x = 0) at hx
      push Not at hx
      exact ⟨by by_contra hxΩ; exact hx.2 (hψ₀_compl x hxΩ), hx.1⟩
    have hcompl0 : ∫ x in ({0} : Set (UnitAddTorus ι))ᶜ, ψ₀ x ∂ν₁ = 0 := by
      rw [integral_congr_ae hae0, integral_zero]
    rw [hsplit, hcompl0, add_zero, integral_singleton, measureReal_def, smul_eq_mul, hψ₀_0,
      mul_one] at hν₁_psi
    exact hν₁_psi
  have hν₁_zero_pos : 0 < -ℓ ψ₀ := by
    have hneg := map_neg ℓ ψ₀
    linarith
  have hν₁_univ_real : (ν₁ Set.univ).toReal = -ℓ 1 := by
    have h1 := hν₁_int 1
    simp only [one_apply, integral_const, measureReal_def, smul_eq_mul,
      mul_one] at h1
    have h0 := hν₀_int 1
    simp only [one_apply, integral_const, measureReal_def, smul_eq_mul,
      mul_one] at h0
    linarith
  have ht_ineq : -ℓ ψ₀ ≤ t * (-ℓ 1) := by
    have hcone : t • (1 : C(UnitAddTorus ι, ℝ)) - ψ₀ ∈ dualityCone Ω ψ₀ t :=
      ⟨0, 0, 0, 1, fun _ ↦ le_rfl, ⟨rfl, fun _ _ ↦ rfl⟩, isPosDefFourier_zero, zero_le_one,
        by simp⟩
    have hle := hℓ_nonpos _ hcone
    rw [map_sub, map_smul, smul_eq_mul] at hle
    linarith
  have hν₁_zero_ne0 : ν₁ {0} ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hν₁_zero_real
    linarith
  have hν₁_zero_ne_top : ν₁ {0} ≠ ⊤ := measure_ne_top ν₁ {0}
  let ν : Measure (UnitAddTorus ι) := (ν₁ {0})⁻¹ • ν₁
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    simp only [ν, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hν₁_zero_ne0))
      (measure_lt_top ν₁ Set.univ)
  have hν_mem : ν ∈ DelsarteDualSet Ω := by
    rw [mem_delsarteDualSet_iff]
    refine ⟨hν_fin, ?_, ?_, ?_⟩
    · simp [ν, hν₁_diff]
    · simp [ν, ENNReal.inv_mul_cancel hν₁_zero_ne0 hν₁_zero_ne_top]
    · rw [show ν = (((ν₁ {0})⁻¹.toNNReal : ℝ≥0)) • ν₁ from by
        change (ν₁ {0})⁻¹ • ν₁ = (((ν₁ {0})⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) • ν₁
        rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hν₁_zero_ne0)]]
      exact hν₁_pd.smul _
  refine ⟨ν, hν_mem, ?_⟩
  simp only [ν, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    hν₁_zero_real, hν₁_univ_real]
  have h1 : t⁻¹ * (-ℓ ψ₀) ≤ -ℓ 1 := by
    have hm := mul_le_mul_of_nonneg_left ht_ineq (inv_nonneg.mpr ht_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hm
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν₁_zero_pos.le)
  have hsimp : (-ℓ ψ₀)⁻¹ * (t⁻¹ * (-ℓ ψ₀)) = t⁻¹ := by
    rw [mul_left_comm, inv_mul_cancel₀ hν₁_zero_pos.ne', mul_one]
  linarith

/-- **Delsarte Strong Duality on `UnitAddTorus ι`**: for every open symmetric neighborhood `Ω` of
`0`, the primal and dual Delsarte constants are exact reciprocals:
`delsarteConstant Ω * delsarteDualConstant Ω = 1`. -/
theorem delsarte_strongDuality {Ω : Set (UnitAddTorus ι)} (hΩopen : IsOpen Ω) (hΩ0 : 0 ∈ Ω)
    (hΩsym : ∀ x ∈ Ω, -x ∈ Ω) :
    delsarteConstant Ω * delsarteDualConstant Ω = 1 := by
  refine le_antisymm (delsarteConstant_mul_delsarteDualConstant_le_one Ω) ?_
  have hd_pos : 0 < delsarteConstant Ω := delsarteConstant_pos hΩopen hΩ0
  have hbdd : BddAbove
      ((fun ν : Measure (UnitAddTorus ι) ↦ (ν Set.univ).toReal) '' DelsarteDualSet Ω) :=
    bddAbove_image_delsarteDualSet hΩopen hΩ0
  have hge (t : ℝ) (ht : delsarteConstant Ω < t) : t⁻¹ ≤ delsarteDualConstant Ω := by
    obtain ⟨ν, hν, hmass⟩ := exists_dual_measure_univ_ge_inv hΩopen hΩ0 hΩsym ht
    rw [delsarteDualConstant_def]
    exact hmass.trans (le_csSup hbdd ⟨ν, hν, rfl⟩)
  have hinv_le : (delsarteConstant Ω)⁻¹ ≤ delsarteDualConstant Ω := by
    by_contra hlt
    push Not at hlt
    have hdual_pos : 0 < delsarteDualConstant Ω :=
      lt_of_lt_of_le zero_lt_one (one_le_delsarteDualConstant hΩopen hΩ0)
    have hlt_inv : delsarteConstant Ω < (delsarteDualConstant Ω)⁻¹ := by
      have hm := mul_lt_mul_of_pos_left hlt hd_pos
      rw [mul_inv_cancel₀ hd_pos.ne'] at hm
      have hm2 := mul_lt_mul_of_pos_right hm (inv_pos.mpr hdual_pos)
      rwa [mul_assoc, mul_inv_cancel₀ hdual_pos.ne', mul_one, one_mul] at hm2
    obtain ⟨t, ht1, ht2⟩ := exists_between hlt_inv
    have ht_pos : 0 < t := hd_pos.trans ht1
    have hbound := hge t ht1
    have hcontra : t * delsarteDualConstant Ω < 1 := by
      have hm := mul_lt_mul_of_pos_right ht2 hdual_pos
      rwa [inv_mul_cancel₀ hdual_pos.ne'] at hm
    have h1 : 1 ≤ t * delsarteDualConstant Ω := by
      have hm := mul_le_mul_of_nonneg_left hbound ht_pos.le
      rwa [mul_inv_cancel₀ ht_pos.ne'] at hm
    linarith
  have hm := mul_le_mul_of_nonneg_left hinv_le hd_pos.le
  rwa [mul_inv_cancel₀ hd_pos.ne'] at hm

/-- Corollary of `PaperLib.UnitAddTorus.delsarte_strongDuality`:
`delsarteDualConstant Ω = (delsarteConstant Ω)⁻¹` for every open symmetric neighborhood `Ω` of
`0`. -/
theorem delsarteDualConstant_eq_inv_delsarteConstant {Ω : Set (UnitAddTorus ι)}
    (hΩopen : IsOpen Ω) (hΩ0 : 0 ∈ Ω) (hΩsym : ∀ x ∈ Ω, -x ∈ Ω) :
    delsarteDualConstant Ω = (delsarteConstant Ω)⁻¹ :=
  eq_inv_of_mul_eq_one_right (delsarte_strongDuality hΩopen hΩ0 hΩsym)

end StrongDuality

/-! ### 2. Concrete Extremal Witnesses on `UnitAddTorus (Fin 1)` -/

section Witnesses

private def ptFin1 (t : ℝ) : UnitAddTorus (Fin 1) :=
  fun _ ↦ (t : UnitAddCircle)

private lemma dist_ptFin1_zero_eq (t : ℝ) :
    dist (ptFin1 t) (0 : UnitAddTorus (Fin 1)) = ‖(t : UnitAddCircle)‖ := by
  rw [dist_eq_norm, sub_zero, Pi.norm_def]
  simp [ptFin1]

private lemma norm_fin1_eq (x : UnitAddTorus (Fin 1)) :
    dist x (0 : UnitAddTorus (Fin 1)) = ‖x 0‖ := by
  rw [dist_eq_norm, sub_zero, Pi.norm_def]
  simp

private def halfArcFin1 : Set (UnitAddTorus (Fin 1)) :=
  { x | dist x 0 < 1 / 2 }

private def quarterArcFin1 : Set (UnitAddTorus (Fin 1)) :=
  { x | dist x 0 < 1 / 4 }

private lemma isOpen_halfArcFin1 : IsOpen halfArcFin1 :=
  isOpen_lt (continuous_id.dist continuous_const) continuous_const

private lemma zero_mem_halfArcFin1 : (0 : UnitAddTorus (Fin 1)) ∈ halfArcFin1 := by
  simp [halfArcFin1]

private lemma isOpen_quarterArcFin1 : IsOpen quarterArcFin1 :=
  isOpen_lt (continuous_id.dist continuous_const) continuous_const

private lemma zero_mem_quarterArcFin1 : (0 : UnitAddTorus (Fin 1)) ∈ quarterArcFin1 := by
  simp [quarterArcFin1]

private lemma norm_sub_ptFin1 (a b : ℝ) :
    dist (ptFin1 a - ptFin1 b) (0 : UnitAddTorus (Fin 1)) = ‖((a - b : ℝ) : UnitAddCircle)‖ := by
  rw [norm_fin1_eq]
  simp [ptFin1]

private lemma norm_unitAddCircle_coe_eq_abs {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(t : UnitAddCircle)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using ht)

private lemma re_fourier_one (u : UnitAddCircle) :
    (AddCircle.fourier (T := 1) 1 u).re =
      Real.cos (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u : ℝ)) := by
  have hu : ((AddCircle.equivIoc (1 : ℝ) (-1 / 2) u : ℝ) : UnitAddCircle) = u :=
    AddCircle.coe_equivIoc
  conv_lhs => rw [← hu]
  rw [AddCircle.fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
      ((AddCircle.equivIoc (1 : ℝ) (-1 / 2) u : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        ((2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma re_fourier_two (u : UnitAddCircle) :
    (AddCircle.fourier (T := 1) 2 u).re =
      2 * (AddCircle.fourier (T := 1) 1 u).re ^ 2 - 1 := by
  have h2 : AddCircle.fourier (T := 1) 2 u =
      AddCircle.fourier (T := 1) 1 u * AddCircle.fourier (T := 1) 1 u := by
    rw [← AddCircle.fourier_add]
    norm_num
  have hnorm : (AddCircle.fourier (T := 1) 1 u).re ^ 2 +
      (AddCircle.fourier (T := 1) 1 u).im ^ 2 = 1 := by
    have hsq := Complex.normSq_eq_norm_sq (AddCircle.fourier (T := 1) 1 u)
    have h1 : ‖AddCircle.fourier (T := 1) 1 u‖ = 1 := by simp [AddCircle.fourier_apply]
    rw [h1, one_pow, Complex.normSq_apply] at hsq
    linarith
  rw [h2, Complex.mul_re]
  linarith

private lemma re_fourier_one_nonpos_of_quarter_le {u : UnitAddCircle} (hu : 1 / 4 ≤ ‖u‖) :
    (AddCircle.fourier (T := 1) 1 u).re ≤ 0 := by
  rw [re_fourier_one]
  set t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u : ℝ)
  have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u).property
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hnorm_t : ‖u‖ = |t| := by
    have hcoe : (t : UnitAddCircle) = u := AddCircle.coe_equivIoc
    rw [← hcoe, norm_unitAddCircle_coe_eq_abs ht_abs]
  have hlo : 1 / 4 ≤ |t| := hnorm_t ▸ hu
  have hcos_eq : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * |t|) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
    · rw [abs_of_neg ht0, mul_neg, Real.cos_neg]
  rw [hcos_eq]
  have hge : Real.pi / 2 ≤ 2 * Real.pi * |t| := by nlinarith [Real.pi_pos, hlo]
  have hle : 2 * Real.pi * |t| ≤ Real.pi := by nlinarith [Real.pi_pos]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])

private lemma re_fourier_one_eq_neg_one_of_half_le {u : UnitAddCircle} (hu : 1 / 2 ≤ ‖u‖) :
    (AddCircle.fourier (T := 1) 1 u).re = -1 := by
  rw [re_fourier_one]
  set t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u : ℝ)
  have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u).property
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hnorm_t : ‖u‖ = |t| := by
    have hcoe : (t : UnitAddCircle) = u := AddCircle.coe_equivIoc
    rw [← hcoe, norm_unitAddCircle_coe_eq_abs ht_abs]
  have habs_eq : |t| = 1 / 2 := le_antisymm ht_abs (hnorm_t ▸ hu)
  have ht_eq : t = 1 / 2 := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2) |>.mp habs_eq with h | h
    · exact h
    · linarith [ht_mem.1]
  rw [ht_eq]
  have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [harg, Real.cos_pi]

private lemma integral_realCosMode_of_ne_zero {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    ∫ x : UnitAddTorus (Fin 1), realCosMode k x = 0 := by
  have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-k) x) volume :=
    (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint
  have hm : ∫ x : UnitAddTorus (Fin 1), mFourier (-k) x = 0 := by
    have h0 := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (-k) (0 : Fin 1 → ℤ)
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.single_apply] at h0
    have hne : (0 : Fin 1 → ℤ) ≠ -k := fun h ↦ hk (by simpa using congrArg Neg.neg h.symm)
    simpa [mFourier_zero, hne] using h0
  change ∫ x : UnitAddTorus (Fin 1), (mFourier (-k) x).re = 0
  simpa [hm] using hre

/-- Concrete nontrivial witness 1 (primal): on the open half-circle arc
`{x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 2}`, the primal Delsarte constant equals `1 / 2`. -/
theorem delsarteConstant_halfArc_finOne :
    delsarteConstant { x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 2 } = 1 / 2 := by
  let Ω : Set (UnitAddTorus (Fin 1)) := halfArcFin1
  let k1 : Fin 1 → ℤ := fun _ ↦ 1
  let φ : C(UnitAddTorus (Fin 1), ℝ) :=
    (1 / 2 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ)) + (1 / 2 : ℝ) • realCosMode (-k1)
  have hφ_apply (x : UnitAddTorus (Fin 1)) :
      φ x = (1 + (AddCircle.fourier (T := 1) 1 (x 0)).re) / 2 := by
    change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (mFourier (- -k1) x).re = _
    rw [neg_neg]
    have hm : mFourier k1 x = AddCircle.fourier (T := 1) 1 (x 0) := by simp [mFourier, k1]
    rw [hm]; ring
  have hφ_mem : φ ∈ DelsartePrimalSet Ω := by
    rw [mem_delsartePrimalSet_iff]
    refine ⟨fun x hxΩ ↦ ?_, ?_, ?_⟩
    · have hge : 1 / 2 ≤ ‖x 0‖ := by
        have : ¬ dist x 0 < 1 / 2 := hxΩ
        rw [norm_fin1_eq] at this
        linarith
      rw [hφ_apply, re_fourier_one_eq_neg_one_of_half_le hge]
      norm_num
    · rw [hφ_apply]
      simp
    · have hconst_pd : IsPosDefFourier ⇑((1 / 2 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ))) := by
        have hfun : (⇑((1 / 2 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ))) :
            UnitAddTorus (Fin 1) → ℝ) = fun _ ↦ 1 / 2 := by
          funext x; simp
        rw [hfun]
        exact isPosDefFourier_const (by norm_num)
      exact hconst_pd.add
        (((1 / 2 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ))).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _))
        (((realCosMode (-k1)).continuous.const_smul _).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((isPosDefFourier_realCosMode (-k1)).smul (by norm_num))
  have hφ_int : ∫ x : UnitAddTorus (Fin 1), φ x = 1 / 2 := by
    have hk1_ne : -k1 ≠ 0 := by
      intro h
      have := congr_fun h 0
      simp [k1] at this
    change ∫ x : UnitAddTorus (Fin 1),
      ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * realCosMode (-k1) x) = 1 / 2
    rw [integral_add (integrable_const _)
      (((realCosMode (-k1)).continuous.const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    have hterm2 : ∫ x : UnitAddTorus (Fin 1), (1 / 2 : ℝ) * realCosMode (-k1) x = 0 := by
      rw [integral_const_mul, integral_realCosMode_of_ne_zero hk1_ne, mul_zero]
    rw [hterm2]
    simp
  have hlow : 1 / 2 ≤ delsarteConstant Ω := hφ_int ▸ integral_le_delsarteConstant hφ_mem
  let Z : Finset (UnitAddTorus (Fin 1)) := {ptFin1 0, ptFin1 (1 / 2)}
  have h0_ne_half : ptFin1 0 ≠ ptFin1 (1 / 2) := by
    intro h
    have hnorm := congrArg (fun p : UnitAddTorus (Fin 1) ↦ dist p 0) h
    rw [dist_ptFin1_zero_eq, dist_ptFin1_zero_eq, AddCircle.coe_zero, norm_zero,
      norm_unitAddCircle_coe_eq_abs (by norm_num)] at hnorm
    norm_num at hnorm
  have hZ_card : Z.card = 2 := by
    rw [Finset.card_pair h0_ne_half]
  have hZ_avoid : Finset.IsDifferenceAvoiding Ω Z := by
    rw [Finset.isDifferenceAvoiding_iff]
    intro x hx y hy hxy
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · change ¬ dist (ptFin1 0 - ptFin1 (1 / 2)) 0 < 1 / 2
      rw [norm_sub_ptFin1, norm_unitAddCircle_coe_eq_abs (by norm_num)]
      norm_num
    · change ¬ dist (ptFin1 (1 / 2) - ptFin1 0) 0 < 1 / 2
      rw [norm_sub_ptFin1, norm_unitAddCircle_coe_eq_abs (by norm_num)]
      norm_num
    · exact absurd rfl hxy
  have hdual_ge : (2 : ℝ) ≤ delsarteDualConstant Ω := by
    have h := card_le_delsarteDualConstant_of_isOpen isOpen_halfArcFin1 zero_mem_halfArcFin1
      hZ_avoid
    simpa [hZ_card] using h
  have hweak := delsarteConstant_mul_delsarteDualConstant_le_one Ω
  have hhigh : delsarteConstant Ω ≤ 1 / 2 := by nlinarith
  exact le_antisymm hhigh hlow

/-- Concrete nontrivial witness 1 (dual): on the open half-circle arc
`{x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 2}`, the dual Delsarte constant equals `2`. -/
theorem delsarteDualConstant_halfArc_finOne :
    delsarteDualConstant { x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 2 } = 2 := by
  have hsym : ∀ x ∈ halfArcFin1, -x ∈ halfArcFin1 := by
    intro x hx
    simpa [halfArcFin1, dist_eq_norm] using hx
  change delsarteDualConstant halfArcFin1 = 2
  rw [delsarteDualConstant_eq_inv_delsarteConstant isOpen_halfArcFin1 zero_mem_halfArcFin1 hsym]
  change (delsarteConstant { x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 2 })⁻¹ = 2
  rw [delsarteConstant_halfArc_finOne]
  norm_num

/-- Concrete nontrivial witness 2 (primal): on the open quarter-circle arc
`{x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 4}`, the primal Delsarte constant equals `1 / 4`. -/
theorem delsarteConstant_quarterArc_finOne :
    delsarteConstant { x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 4 } = 1 / 4 := by
  let Ω : Set (UnitAddTorus (Fin 1)) := quarterArcFin1
  let k1 : Fin 1 → ℤ := fun _ ↦ 1
  let k2 : Fin 1 → ℤ := fun _ ↦ 2
  let φ : C(UnitAddTorus (Fin 1), ℝ) :=
    (1 / 4 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ)) +
      (1 / 2 : ℝ) • realCosMode (-k1) + (1 / 4 : ℝ) • realCosMode (-k2)
  have hφ_apply (x : UnitAddTorus (Fin 1)) :
      φ x = (AddCircle.fourier (T := 1) 1 (x 0)).re *
        (1 + (AddCircle.fourier (T := 1) 1 (x 0)).re) / 2 := by
    change (1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * (mFourier (- -k1) x).re +
      (1 / 4 : ℝ) * (mFourier (- -k2) x).re = _
    rw [neg_neg, neg_neg]
    have hm1 : mFourier k1 x = AddCircle.fourier (T := 1) 1 (x 0) := by simp [mFourier, k1]
    have hm2 : mFourier k2 x = AddCircle.fourier (T := 1) 2 (x 0) := by simp [mFourier, k2]
    rw [hm1, hm2, re_fourier_two]
    ring
  have hφ_mem : φ ∈ DelsartePrimalSet Ω := by
    rw [mem_delsartePrimalSet_iff]
    refine ⟨fun x hxΩ ↦ ?_, ?_, ?_⟩
    · have hge : 1 / 4 ≤ ‖x 0‖ := by
        have : ¬ dist x 0 < 1 / 4 := hxΩ
        rw [norm_fin1_eq] at this
        linarith
      have hc_le : (AddCircle.fourier (T := 1) 1 (x 0)).re ≤ 0 :=
        re_fourier_one_nonpos_of_quarter_le hge
      have hc_ge : -1 ≤ (AddCircle.fourier (T := 1) 1 (x 0)).re := by
        have h1 := Complex.abs_re_le_norm (AddCircle.fourier (T := 1) 1 (x 0))
        rw [AddCircle.fourier_apply, Circle.norm_coe] at h1
        exact (abs_le.mp h1).1
      rw [hφ_apply]
      nlinarith
    · rw [hφ_apply]
      simp
    · have hconst_pd : IsPosDefFourier ⇑((1 / 4 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ))) := by
        have hfun : (⇑((1 / 4 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ))) :
            UnitAddTorus (Fin 1) → ℝ) = fun _ ↦ 1 / 4 := by
          funext x; simp
        rw [hfun]
        exact isPosDefFourier_const (by norm_num)
      have hpart1 : IsPosDefFourier
          ⇑((1 / 4 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ)) +
            (1 / 2 : ℝ) • realCosMode (-k1)) :=
        hconst_pd.add
          (((1 / 4 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ)))
            |>.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (((realCosMode (-k1)).continuous.const_smul _).integrable_of_hasCompactSupport
            (.of_compactSpace _))
          ((isPosDefFourier_realCosMode (-k1)).smul (by norm_num))
      exact hpart1.add
        (((1 / 4 : ℝ) • (1 : C(UnitAddTorus (Fin 1), ℝ)) + (1 / 2 : ℝ) • realCosMode (-k1))
          |>.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (((realCosMode (-k2)).continuous.const_smul _).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((isPosDefFourier_realCosMode (-k2)).smul (by norm_num))
  have hφ_int : ∫ x : UnitAddTorus (Fin 1), φ x = 1 / 4 := by
    have hk1_ne : -k1 ≠ 0 := by intro h; have := congr_fun h 0; simp [k1] at this
    have hk2_ne : -k2 ≠ 0 := by intro h; have := congr_fun h 0; simp [k2] at this
    have h1 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        (1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * realCosMode (-k1) x) volume :=
      (continuous_const.add ((realCosMode (-k1)).continuous.const_mul _))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h2 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        (1 / 4 : ℝ) * realCosMode (-k2) x) volume :=
      ((realCosMode (-k2)).continuous.const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change ∫ x : UnitAddTorus (Fin 1),
      (((1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * realCosMode (-k1) x) +
        (1 / 4 : ℝ) * realCosMode (-k2) x) = 1 / 4
    rw [integral_add h1 h2, integral_add (integrable_const _)
      (((realCosMode (-k1)).continuous.const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    have ht1 : ∫ x : UnitAddTorus (Fin 1), (1 / 2 : ℝ) * realCosMode (-k1) x = 0 := by
      rw [integral_const_mul, integral_realCosMode_of_ne_zero hk1_ne, mul_zero]
    have ht2 : ∫ x : UnitAddTorus (Fin 1), (1 / 4 : ℝ) * realCosMode (-k2) x = 0 := by
      rw [integral_const_mul, integral_realCosMode_of_ne_zero hk2_ne, mul_zero]
    rw [ht1, ht2]
    simp
  have hlow : 1 / 4 ≤ delsarteConstant Ω := hφ_int ▸ integral_le_delsarteConstant hφ_mem
  let Z : Finset (UnitAddTorus (Fin 1)) := Finset.univ.image fun j : ZMod 4 ↦
    fun _ : Fin 1 ↦ ZMod.toAddCircle j
  have hinj : Function.Injective (fun (j : ZMod 4) (_ : Fin 1) ↦ ZMod.toAddCircle j) := by
    intro a b hab
    exact ZMod.toAddCircle_injective 4 (congr_fun hab 0)
  have hZ_card : Z.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hZ_avoid : Finset.IsDifferenceAvoiding Ω Z := by
    rw [Finset.isDifferenceAvoiding_iff]
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, -, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (by rw [h])
    change ¬ dist ((fun _ : Fin 1 ↦ ZMod.toAddCircle a) -
      (fun _ : Fin 1 ↦ ZMod.toAddCircle b)) 0 < 1 / 4
    rw [norm_fin1_eq, Pi.sub_apply, ← map_sub]
    have hne0 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hc_cases : ∀ c : ZMod 4, c ≠ 0 → c = 1 ∨ c = 2 ∨ c = -1 := by decide
    rcases hc_cases (a - b) hne0 with h1 | h2 | h3
    · rw [h1, show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by norm_num, ZMod.toAddCircle_intCast]
      have harg : (((1 : ℤ) : ℝ) / (4 : ℕ) : ℝ) = 1 / 4 := by norm_num
      rw [harg, norm_unitAddCircle_coe_eq_abs (by norm_num)]
      norm_num
    · rw [h2, show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by norm_num, ZMod.toAddCircle_intCast]
      have harg : (((2 : ℤ) : ℝ) / (4 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [harg, norm_unitAddCircle_coe_eq_abs (by norm_num)]
      norm_num
    · rw [h3, show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by norm_num, ZMod.toAddCircle_intCast]
      have harg : (((-1 : ℤ) : ℝ) / (4 : ℕ) : ℝ) = -1 / 4 := by norm_num
      rw [harg, norm_unitAddCircle_coe_eq_abs (by norm_num)]
      norm_num
  have hdual_ge : (4 : ℝ) ≤ delsarteDualConstant Ω := by
    have h := card_le_delsarteDualConstant_of_isOpen isOpen_quarterArcFin1 zero_mem_quarterArcFin1
      hZ_avoid
    simpa [hZ_card] using h
  have hweak := delsarteConstant_mul_delsarteDualConstant_le_one Ω
  have hhigh : delsarteConstant Ω ≤ 1 / 4 := by nlinarith
  exact le_antisymm hhigh hlow

/-- Concrete nontrivial witness 2 (dual): on the open quarter-circle arc
`{x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 4}`, the dual Delsarte constant equals `4`. -/
theorem delsarteDualConstant_quarterArc_finOne :
    delsarteDualConstant { x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 4 } = 4 := by
  have hsym : ∀ x ∈ quarterArcFin1, -x ∈ quarterArcFin1 := by
    intro x hx
    simpa [quarterArcFin1, dist_eq_norm] using hx
  change delsarteDualConstant quarterArcFin1 = 4
  rw [delsarteDualConstant_eq_inv_delsarteConstant isOpen_quarterArcFin1 zero_mem_quarterArcFin1
    hsym]
  change (delsarteConstant { x : UnitAddTorus (Fin 1) | dist x 0 < 1 / 4 })⁻¹ = 4
  rw [delsarteConstant_quarterArc_finOne]
  norm_num

/-- Negative sharpness witness: at the non-open symmetric zero set `{0} ⊆ UnitAddTorus (Fin 1)`,
the primal Delsarte admissible set is empty. -/
theorem delsartePrimalSet_singleton_zero_eq_empty :
    DelsartePrimalSet ({0} : Set (UnitAddTorus (Fin 1))) = ∅ := by
  ext φ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  obtain ⟨hcompl, hφ0, -⟩ := mem_delsartePrimalSet_iff.mp hmem
  have hseq :
      Tendsto (fun n : ℕ ↦ ptFin1 ((n + 3 : ℝ)⁻¹)) atTop (𝓝 (0 : UnitAddTorus (Fin 1))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_ptFin1_zero_eq]
    have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have hle_half : |(n + 3 : ℝ)⁻¹| ≤ (1 : ℝ) / 2 := by
      rw [abs_of_pos (inv_pos.mpr hpos)]
      rw [inv_le_comm₀ hpos (by norm_num)]
      norm_num
      linarith
    rw [norm_unitAddCircle_coe_eq_abs hle_half, abs_of_pos (inv_pos.mpr hpos)]
    have hlt : ε⁻¹ < (n + 3 : ℝ) := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    exact (inv_lt_comm₀ hε hpos).mp hlt
  have hne (n : ℕ) : ptFin1 ((n + 3 : ℝ)⁻¹) ≠ (0 : UnitAddTorus (Fin 1)) := by
    intro h0
    have hnorm := congrArg (fun p : UnitAddTorus (Fin 1) ↦ dist p 0) h0
    rw [dist_ptFin1_zero_eq, dist_self] at hnorm
    have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have hle_half : |(n + 3 : ℝ)⁻¹| ≤ (1 : ℝ) / 2 := by
      rw [abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos (by norm_num)]
      norm_num; linarith
    rw [norm_unitAddCircle_coe_eq_abs hle_half, abs_of_pos (inv_pos.mpr hpos)] at hnorm
    exact (inv_pos.mpr hpos).ne' hnorm
  have hle0 : φ 0 ≤ 0 :=
    le_of_tendsto (φ.continuous.tendsto 0 |>.comp hseq)
      (Eventually.of_forall fun n ↦ hcompl _ (by simp [hne n]))
  linarith

/-- At the non-open symmetric zero set `{0} ⊆ UnitAddTorus (Fin 1)`, `delsarteConstant {0} = 0`. -/
theorem delsarteConstant_singleton_zero :
    delsarteConstant ({0} : Set (UnitAddTorus (Fin 1))) = 0 := by
  rw [delsarteConstant_def, delsartePrimalSet_singleton_zero_eq_empty]
  simp

/-- At `{0} ⊆ UnitAddTorus (Fin 1)`, the dual Delsarte masses are unbounded above because every
finite subset is `{0}`-difference-avoiding. -/
theorem not_bddAbove_delsarteDualSet_singleton_zero :
    ¬ BddAbove ((fun ν : Measure (UnitAddTorus (Fin 1)) ↦ (ν Set.univ).toReal) ''
      DelsarteDualSet ({0} : Set (UnitAddTorus (Fin 1)))) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
  have : NeZero n := ⟨by
    intro h0
    subst h0
    have h0' : max M 1 < 0 := by simpa using hn
    have : (1 : ℝ) ≤ max M 1 := le_max_right M 1
    linarith⟩
  let Z : Finset (UnitAddTorus (Fin 1)) := Finset.univ.image fun j : ZMod n ↦
    fun _ : Fin 1 ↦ ZMod.toAddCircle j
  have hinj : Function.Injective (fun (j : ZMod n) (_ : Fin 1) ↦ ZMod.toAddCircle j) := by
    intro a b hab
    exact ZMod.toAddCircle_injective n (congr_fun hab 0)
  have hZ_card : Z.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hZ_ne : Z.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, Finset.card_empty] at hZ_card
    exact NeZero.ne n hZ_card.symm
  have hZ_avoid : Finset.IsDifferenceAvoiding ({0} : Set (UnitAddTorus (Fin 1))) Z := by
    rw [Finset.isDifferenceAvoiding_iff]
    exact fun x _ y _ hxy hmem ↦ hxy (sub_eq_zero.mp (Set.mem_singleton_iff.mp hmem))
  have hle : (Z.card : ℝ) ≤ M := by
    rw [← toReal_delsarteMeasureOfFinset_univ hZ_ne]
    exact hM ⟨delsarteMeasureOfFinset Z,
      delsarteMeasureOfFinset_mem_delsarteDualSet hZ_ne hZ_avoid, rfl⟩
  rw [hZ_card] at hle
  have hM_le : M ≤ max M 1 := le_max_left M 1
  linarith

/-- Strong duality fails when `IsOpen` is dropped at `Ω = {0} ⊆ UnitAddTorus (Fin 1)`:
`delsarteConstant {0} * delsarteDualConstant {0} ≠ 1`. -/
theorem delsarte_strongDuality_fails_singleton_zero :
    delsarteConstant ({0} : Set (UnitAddTorus (Fin 1))) *
      delsarteDualConstant ({0} : Set (UnitAddTorus (Fin 1))) ≠ 1 := by
  rw [delsarteConstant_singleton_zero, zero_mul]
  norm_num

end Witnesses

end PaperLib.UnitAddTorus
