module

public import PaperLib.Analysis.Sobolev.OneDimComplex.Interval
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Gagliardo--Nirenberg and Higher-Order Sobolev Interpolation

Under standard Lean axioms, this module develops domain restriction, the one-dimensional
Gagliardo--Nirenberg $L^\infty$ interpolation inequality, higher-order $H^k$ Sobolev interpolation
(Adams and Fournier, *Sobolev Spaces*, 2003, Theorem 5.2) on arbitrary intervals (bounded and
unbounded), top-derivative norm equivalence on bounded intervals, and scaling-sharpness benchmarks
on the complex Hilbert Sobolev scale `Sobolev.HkOpen1D`.

## Main declarations

* `Sobolev.interiorOpens`, `Sobolev.hkRestrictL`
* `Sobolev.hkGagliardoConst`, `Sobolev.norm_hkRepL_le_gagliardo`,
  `Sobolev.norm_hkIterEvalL_sq_le_gagliardo`, `Sobolev.exists_eLpNorm_top_le_gagliardo`
* `Sobolev.exists_norm_hkLowerOrderLeL_le_interpolation_interval`,
  `Sobolev.exists_norm_hkLowerOrderLeL_le_interpolation`
* `Sobolev.exists_norm_hkOpen1D_le_lower_add_topDeriv`,
  `Sobolev.exists_norm_hkOpen1D_le_value_add_topDeriv`
* `Sobolev.rpow_neg_half_le_of_gagliardo_bound`, `Sobolev.one_le_of_interpolation_bound`

## References

* Matteo Caggio, Filippo Dell'Oro, *Gevrey regularity for the Euler-Bernoulli beam equation with
  localized structural damping*, arXiv:2212.07110 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sobolev

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### 1. Interior Open Set of an Interval and Sobolev Restriction -/

section InteriorAndRestriction

/-- The interior of a real subset `I : Set ℝ` viewed as an open set `Opens ℝ`. -/
@[expose] def interiorOpens (I : Set ℝ) : Opens ℝ := ⟨interior I, isOpen_interior⟩

theorem interiorOpens_def (I : Set ℝ) : interiorOpens I = ⟨interior I, isOpen_interior⟩ := rfl

@[simp, grind =]
theorem coe_interiorOpens (I : Set ℝ) :
    ((interiorOpens I : Opens ℝ) : Set ℝ) = interior I := rfl

@[simp, grind =]
theorem mem_interiorOpens_iff {I : Set ℝ} {x : ℝ} : x ∈ interiorOpens I ↔ x ∈ interior I := Iff.rfl

@[simp, grind =]
theorem interiorOpens_Ioo (a b : ℝ) : interiorOpens (Set.Ioo a b) = intervalOpens a b :=
  Opens.ext interior_Ioo

@[simp, grind =]
theorem interiorOpens_Icc (a b : ℝ) : interiorOpens (Set.Icc a b) = intervalOpens a b :=
  Opens.ext interior_Icc

@[simp, grind =]
theorem interiorOpens_Ico (a b : ℝ) : interiorOpens (Set.Ico a b) = intervalOpens a b :=
  Opens.ext interior_Ico

@[simp, grind =]
theorem interiorOpens_Ioc (a b : ℝ) : interiorOpens (Set.Ioc a b) = intervalOpens a b := by
  apply Opens.ext
  exact Set.Subset.antisymm
    ((interior_mono Set.Ioc_subset_Icc_self).trans_eq interior_Icc)
    (isOpen_Ioo.subset_interior_iff.mpr Set.Ioo_subset_Ioc_self)

private def liftWkpRestrictCLM {Ω₁ Ω₂ : Opens ℝ} {k₁ k₂ : ℕ}
    (T : Wkp (volume : Measure ℝ) Ω₁ 2 k₁ →L[ℝ] Wkp (volume : Measure ℝ) Ω₂ 2 k₂) :
    HkOpen1D Ω₁ k₁ →L[ℂ] HkOpen1D Ω₂ k₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨T f.re, T f.im⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp [map_sub, map_add, map_smul] }
    ‖T‖ fun f ↦ by
      have hre : ‖T f.re‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f.re‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f.re) 2
      have him : ‖T f.im‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f.im‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f.im) 2
      have hsq : ‖(⟨T f.re, T f.im⟩ : HkOpen1D Ω₂ k₂)‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
        rw [HkOpen1D.norm_sq_eq, mul_pow, HkOpen1D.norm_sq_eq, mul_add]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma opNorm_liftWkpRestrictCLM_le {Ω₁ Ω₂ : Opens ℝ} {k₁ k₂ : ℕ}
    (T : Wkp (volume : Measure ℝ) Ω₁ 2 k₁ →L[ℝ] Wkp (volume : Measure ℝ) Ω₂ 2 k₂) :
    ‖liftWkpRestrictCLM T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Continuous `ℂ`-linear restriction operator `H^k(Ω₂; ℂ) →L[ℂ] H^k(Ω₁; ℂ)` for open subsets
`Ω₁ ⊆ Ω₂` of `ℝ`. -/
def hkRestrictL {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ) :
    HkOpen1D Ω₂ k →L[ℂ] HkOpen1D Ω₁ k :=
  liftWkpRestrictCLM (Wkp.restrictL (mu := (volume : Measure ℝ)) (p := 2)
    (show Ω₁ ≤ Ω₂ from hsub) k)

theorem hkRestrictL_def {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ)
    (f : HkOpen1D Ω₂ k) :
    hkRestrictL hsub k f =
      ⟨Wkp.restrictL (mu := (volume : Measure ℝ)) (p := 2) (show Ω₁ ≤ Ω₂ from hsub) k f.re,
        Wkp.restrictL (mu := (volume : Measure ℝ)) (p := 2) (show Ω₁ ≤ Ω₂ from hsub) k f.im⟩ := by
  simp only [hkRestrictL, liftWkpRestrictCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

@[simp, grind =]
theorem re_hkRestrictL {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ) (f : HkOpen1D Ω₂ k) :
    (hkRestrictL hsub k f).re =
      Wkp.restrictL (mu := (volume : Measure ℝ)) (p := 2) (show Ω₁ ≤ Ω₂ from hsub) k f.re := by
  rw [hkRestrictL_def]

@[simp, grind =]
theorem im_hkRestrictL {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ) (f : HkOpen1D Ω₂ k) :
    (hkRestrictL hsub k f).im =
      Wkp.restrictL (mu := (volume : Measure ℝ)) (p := 2) (show Ω₁ ≤ Ω₂ from hsub) k f.im := by
  rw [hkRestrictL_def]

/-- `hkRestrictL` is contractive in operator norm (`‖hkRestrictL hsub k‖ ≤ 1`). -/
theorem opNorm_hkRestrictL_le {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ) :
    ‖hkRestrictL hsub k‖ ≤ 1 :=
  (opNorm_liftWkpRestrictCLM_le _).trans
    (Wkp.norm_restrictL_le_one (mu := (volume : Measure ℝ)) (p := 2) (show Ω₁ ≤ Ω₂ from hsub) k)

/-- Pointwise contractivity `‖hkRestrictL hsub k f‖ ≤ ‖f‖`. -/
theorem norm_hkRestrictL_le {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ)
    (f : HkOpen1D Ω₂ k) :
    ‖hkRestrictL hsub k f‖ ≤ ‖f‖ := by
  have h := (hkRestrictL hsub k).le_opNorm f
  have h1 := opNorm_hkRestrictL_le hsub k
  nlinarith [norm_nonneg f]

/-- Restriction preserves the `L²` value almost everywhere on the smaller domain. -/
theorem hkValueL_hkRestrictL_ae {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ)
    (f : HkOpen1D Ω₂ k) :
    (hkValueL Ω₁ k (hkRestrictL hsub k f) : ℝ → ℂ) =ᵐ[volume.restrict Ω₁]
      (hkValueL Ω₂ k f : ℝ → ℂ) := by
  have hval2 := ae_restrict_of_ae_restrict_of_subset hsub (hkValueL_apply_ae Ω₂ k f)
  have hre := Wkp.value_restrictL_ae (mu := (volume : Measure ℝ)) (p := 2)
    (show Ω₁ ≤ Ω₂ from hsub) k f.re
  have him := Wkp.value_restrictL_ae (mu := (volume : Measure ℝ)) (p := 2)
    (show Ω₁ ≤ Ω₂ from hsub) k f.im
  filter_upwards [hkValueL_apply_ae Ω₁ k (hkRestrictL hsub k f), hval2, hre, him]
    with x h1 h2 hr hi
  rw [h1, h2, re_hkRestrictL, im_hkRestrictL, hr, hi]

@[simp, grind =]
theorem hkLowerOrderL_hkRestrictL {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ)
    (f : HkOpen1D Ω₂ (k + 1)) :
    hkLowerOrderL Ω₁ k (hkRestrictL hsub (k + 1) f) =
      hkRestrictL hsub k (hkLowerOrderL Ω₂ k f) := by
  apply HkOpen1D.ext
  · rw [re_hkLowerOrderL, re_hkRestrictL, re_hkRestrictL, re_hkLowerOrderL,
      Wkp.lowerOrder_restrictL]
  · rw [im_hkLowerOrderL, im_hkRestrictL, im_hkRestrictL, im_hkLowerOrderL,
      Wkp.lowerOrder_restrictL]

/-- Restriction commutes with `hkLowerOrderLeL`. -/
@[simp, grind =]
theorem hkLowerOrderLeL_hkRestrictL {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (j : ℕ) :
    ∀ (k : ℕ) (hjk : j ≤ k) (f : HkOpen1D Ω₂ k),
      hkLowerOrderLeL Ω₁ j k hjk (hkRestrictL hsub k f) =
        hkRestrictL hsub j (hkLowerOrderLeL Ω₂ j k hjk f)
  | 0, hjk, f => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    simp
  | k + 1, hjk, f => by
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · rw [hkLowerOrderLeL_succ_of_le Ω₁ j k (Nat.le_of_lt_succ hlt),
        hkLowerOrderLeL_succ_of_le Ω₂ j k (Nat.le_of_lt_succ hlt),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hkLowerOrderL_hkRestrictL, hkLowerOrderLeL_hkRestrictL hsub j k (Nat.le_of_lt_succ hlt)]

private lemma wkpOpenDeriv1D_restrictL {Ω₁ Ω₂ : Opens ℝ} (hU : Ω₁ ≤ Ω₂) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω₂ 2 (k + 1)) :
    wkpOpenDeriv1D Ω₁ k (Wkp.restrictL (mu := (volume : Measure ℝ)) (p := 2) hU (k + 1) u) =
      Wkp.restrictL (mu := (volume : Measure ℝ)) (p := 2) hU k (wkpOpenDeriv1D Ω₂ k u) := by
  refine wkpOpenDeriv1D_eq_of_hasWeakLineDerivOn Ω₁ k _ _ ?_
  have hw := (hasWeakLineDerivOn_wkpOpenDeriv1D Ω₂ k u).mono hU
  exact (hw.congr_ae (Wkp.value_restrictL_ae hU (k + 1) u).symm).congr_ae_deriv
    (Wkp.value_restrictL_ae hU k (wkpOpenDeriv1D Ω₂ k u)).symm

/-- Restriction commutes with the spatial weak derivative `hkDerivL`. -/
@[simp, grind =]
theorem hkDerivL_hkRestrictL {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) (k : ℕ)
    (f : HkOpen1D Ω₂ (k + 1)) :
    hkDerivL Ω₁ k (hkRestrictL hsub (k + 1) f) = hkRestrictL hsub k (hkDerivL Ω₂ k f) := by
  apply HkOpen1D.ext
  · rw [re_hkDerivL, re_hkRestrictL, re_hkRestrictL, re_hkDerivL, wkpOpenDeriv1D_restrictL]
  · rw [im_hkDerivL, im_hkRestrictL, im_hkRestrictL, im_hkDerivL, wkpOpenDeriv1D_restrictL]

/-- Restriction preserves every iterated weak derivative `hkIterDerivL` almost everywhere on `Ω₁`.
-/
theorem hkIterDerivL_hkRestrictL_ae {Ω₁ Ω₂ : Opens ℝ} (hsub : (Ω₁ : Set ℝ) ⊆ Ω₂) :
    ∀ (j k : ℕ) (hjk : j ≤ k) (f : HkOpen1D Ω₂ k),
      (hkIterDerivL Ω₁ j k hjk (hkRestrictL hsub k f) : ℝ → ℂ) =ᵐ[volume.restrict Ω₁]
        (hkIterDerivL Ω₂ j k hjk f : ℝ → ℂ)
  | 0, k, _, f => hkValueL_hkRestrictL_ae hsub k f
  | j + 1, k + 1, hjk, f => by
    rw [hkIterDerivL_succ_apply, hkIterDerivL_succ_apply, hkDerivL_hkRestrictL]
    exact hkIterDerivL_hkRestrictL_ae hsub j k (Nat.le_of_succ_le_succ hjk) (hkDerivL Ω₂ k f)

end InteriorAndRestriction

/-! ### 2. One-Dimensional Gagliardo--Nirenberg Inequality -/

section GagliardoNirenberg

/-- Explicit positive Gagliardo--Nirenberg constant `√((b - a)⁻¹ + 2)` on `(a, b)`. -/
def hkGagliardoConst (a b : ℝ) : ℝ := Real.sqrt ((b - a)⁻¹ + 2)

theorem hkGagliardoConst_def (a b : ℝ) :
    hkGagliardoConst a b = Real.sqrt ((b - a)⁻¹ + 2) := by
  rfl

/-- Positivity of `hkGagliardoConst a b` for `a < b`. -/
theorem hkGagliardoConst_pos {a b : ℝ} (hab : a < b) : 0 < hkGagliardoConst a b := by
  rw [hkGagliardoConst_def]; exact Real.sqrt_pos.mpr (by positivity [sub_pos.mpr hab])

/-- Squared explicit formula `(hkGagliardoConst a b) ^ 2 = (b - a)⁻¹ + 2` for `a < b`. -/
theorem hkGagliardoConst_sq {a b : ℝ} (hab : a < b) :
    (hkGagliardoConst a b) ^ 2 = (b - a)⁻¹ + 2 := by
  rw [hkGagliardoConst_def]; exact Real.sq_sqrt (by positivity [sub_pos.mpr hab])

private lemma isInH1Interval_mono_sub {a b c d : ℝ} {F : ℝ → ℂ} (hF : IsInH1Interval a b F)
    (hac : a ≤ c) (hdb : d ≤ b) : IsInH1Interval c d F := by
  obtain ⟨hcont, w', hw', hmem⟩ := isInH1Interval_iff.mp hF
  exact isInH1Interval_iff.mpr ⟨hcont.mono (Set.Icc_subset_Icc hac hdb), w',
    hw'.mono (show (⟨Set.Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Set.Ioo a b, isOpen_Ioo⟩ from
      Set.Ioo_subset_Ioo hac hdb),
    hmem.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo hac hdb) le_rfl)⟩

private lemma integral_norm_mul_le_norm_mul_norm {Ω : Opens ℝ}
    (u v : Lp ℂ 2 ((volume : Measure ℝ).restrict Ω)) :
    ∫ t in (Ω : Set ℝ), ‖u t‖ * ‖v t‖ ≤ ‖u‖ * ‖v‖ := by
  let hu := (Lp.memLp u).norm.toLp (fun x ↦ ‖u x‖)
  let hv := (Lp.memLp v).norm.toLp (fun x ↦ ‖v x‖)
  have h1 : ∫ t in (Ω : Set ℝ), ‖u t‖ * ‖v t‖ = ⟪hu, hv⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp] with t htu htv
    change ‖u t‖ * ‖v t‖ = ⟪((Lp.memLp u).norm.toLp (fun x ↦ ‖u x‖)) t,
      ((Lp.memLp v).norm.toLp (fun x ↦ ‖v x‖)) t⟫_ℝ
    rw [htu, htv, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hnu : ‖hu‖ = ‖u‖ := by
    dsimp only [hu]; rw [Lp.norm_toLp, Lp.norm_def u, eLpNorm_norm]; exact Lp.aestronglyMeasurable u
  have hnv : ‖hv‖ = ‖v‖ := by
    dsimp only [hv]; rw [Lp.norm_toLp, Lp.norm_def v, eLpNorm_norm]; exact Lp.aestronglyMeasurable v
  rw [h1, ← hnu, ← hnv]; exact real_inner_le_norm hu hv

private lemma norm_sq_hkRepL_sub_le {a b : ℝ} (hab : a < b)
    (f : HkOpen1D (intervalOpens a b) 1) (x y : Set.Icc a b) :
    ‖hkRepL hab le_rfl f x‖ ^ 2 ≤ ‖hkRepL hab le_rfl f y‖ ^ 2 +
      2 * ‖hkValueL (intervalOpens a b) 1 f‖ * ‖hkIterDerivL (intervalOpens a b) 1 1 le_rfl f‖ := by
  let Ω := intervalOpens a b
  set F : ℝ → ℂ := fun t ↦ hkRepL hab le_rfl f (Set.projIcc a b hab.le t)
  have hF : IsInH1Interval a b F := isInH1Interval_hkIterRepL hab zero_lt_one f
  have hF0_ae : (hkValueL Ω 1 f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] F :=
    hkValueL_ae_eq_hkRepL hab le_rfl f
  have hF1_ae : (hkIterDerivL Ω 1 1 le_rfl f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] deriv F :=
    hF.ae_eq_deriv ((hasWeakLineDerivOn_hkIterDerivL Ω 0 1 le_rfl f).congr_ae hF0_ae)
  have hdiff : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b →
      |‖F d‖ ^ 2 - ‖F c‖ ^ 2| ≤ 2 * ‖hkValueL Ω 1 f‖ * ‖hkIterDerivL Ω 1 1 le_rfl f‖ := by
    intro c d hac hcd hdb
    have hFcd := isInH1Interval_mono_sub hF hac hdb
    have hibp := integral_deriv_mul_star_add_mul_deriv_star hcd hFcd hFcd
    have hsq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_sub : ‖F d * star (F d) - F c * star (F c)‖ = |‖F d‖ ^ 2 - ‖F c‖ ^ 2| := by
      rw [hsq (F d), hsq (F c), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hint_prod : IntegrableOn
        (fun t ↦ ‖hkValueL Ω 1 f t‖ * ‖hkIterDerivL Ω 1 1 le_rfl f t‖) (Set.Ioo a b) volume :=
      (L2.integrable_inner (𝕜 := ℂ) (hkValueL Ω 1 f) (hkIterDerivL Ω 1 1 le_rfl f)).norm.congr <|
        Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
    have hsub : Set.Ioo c d ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hac hdb
    have hbound : ∀ ψ : ℝ → ℂ,
        (∀ᵐ t ∂volume.restrict (Set.Ioo c d),
          ‖ψ t‖ = ‖hkValueL Ω 1 f t‖ * ‖hkIterDerivL Ω 1 1 le_rfl f t‖) →
        ‖∫ t in c..d, ψ t‖ ≤
          ∫ t in Set.Ioo a b, ‖hkValueL Ω 1 f t‖ * ‖hkIterDerivL Ω 1 1 le_rfl f t‖ := fun ψ hψ ↦ by
      rw [intervalIntegral.integral_of_le hcd, ← restrict_Ioo_eq_restrict_Ioc]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans <| by
        rw [integral_congr_ae hψ]
        exact setIntegral_mono_set hint_prod
          (Filter.Eventually.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
    have hae0 := ae_restrict_of_ae_restrict_of_subset hsub hF0_ae
    have hae1 := ae_restrict_of_ae_restrict_of_subset hsub hF1_ae
    have hb1 := hbound (fun t ↦ deriv F t * star (F t)) <| by
      filter_upwards [hae0, hae1] with t ht0 ht1; rw [norm_mul, norm_star, ← ht0, ← ht1, mul_comm]
    have hb2 := hbound (fun t ↦ F t * star (deriv F t)) <| by
      filter_upwards [hae0, hae1] with t ht0 ht1; rw [norm_mul, norm_star, ← ht0, ← ht1]
    have hcs : ∫ t in Set.Ioo a b, ‖hkValueL Ω 1 f t‖ * ‖hkIterDerivL Ω 1 1 le_rfl f t‖ ≤
        ‖hkValueL Ω 1 f‖ * ‖hkIterDerivL Ω 1 1 le_rfl f‖ :=
      integral_norm_mul_le_norm_mul_norm (hkValueL Ω 1 f) (hkIterDerivL Ω 1 1 le_rfl f)
    have hle : |‖F d‖ ^ 2 - ‖F c‖ ^ 2| ≤
        2 * ∫ t in Set.Ioo a b, ‖hkValueL Ω 1 f t‖ * ‖hkIterDerivL Ω 1 1 le_rfl f t‖ := by
      rw [← hnorm_sub, ← hibp]; exact (norm_add_le _ _).trans (by linarith)
    linarith
  have hFx : F x.val = hkRepL hab le_rfl f x := by
      simp only [F, Set.projIcc_of_mem hab.le x.property]
  have hFy : F y.val = hkRepL hab le_rfl f y := by
      simp only [F, Set.projIcc_of_mem hab.le y.property]
  rw [← hFx, ← hFy]
  rcases le_total x.val y.val with hxy | hyx
  · linarith [(abs_le.mp (hdiff x.property.1 hxy y.property.2)).1]
  · linarith [(abs_le.mp (hdiff y.property.1 hyx x.property.2)).2]

/-- Pointwise squared-norm Gagliardo--Nirenberg estimate on `[a, b]` for `f ∈ H¹((a, b); ℂ)`. -/
theorem norm_sq_hkRepL_le_gagliardo {a b : ℝ} (hab : a < b)
    (f : HkOpen1D (intervalOpens a b) 1) (x : Set.Icc a b) :
    ‖hkRepL hab le_rfl f x‖ ^ 2 ≤
      (b - a)⁻¹ * ‖hkValueL (intervalOpens a b) 1 f‖ ^ 2 +
        2 * ‖hkValueL (intervalOpens a b) 1 f‖ *
          ‖hkIterDerivL (intervalOpens a b) 1 1 le_rfl f‖ := by
  let Ω := intervalOpens a b
  set u := hkRepL hab le_rfl f
  set C := 2 * ‖hkValueL Ω 1 f‖ * ‖hkIterDerivL Ω 1 1 le_rfl f‖
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ y ∈ Set.Ioo a b, ‖u x‖ ^ 2 ≤ ‖u (Set.projIcc a b hab.le y)‖ ^ 2 + C := fun y hy ↦ by
    have hmem : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
    simpa only [u, C, Set.projIcc_of_mem hab.le hmem] using norm_sq_hkRepL_sub_le hab f x ⟨y, hmem⟩
  have hF_sq_int : IntegrableOn (fun y ↦ ‖u (Set.projIcc a b hab.le y)‖ ^ 2) (Set.Ioo a b) volume :=
    (((u.continuous.comp continuous_projIcc).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_le : ∫ _ in Set.Ioo a b, ‖u x‖ ^ 2 ≤
      ∫ y in Set.Ioo a b, (‖u (Set.projIcc a b hab.le y)‖ ^ 2 + C) :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hF_sq_int.add (integrableOn_const (by simp))) measurableSet_Ioo hpt
  have hvol : (volume.real (Set.Ioo a b)) = b - a := by
    rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal hlen.le]
  have hF_eq : ∫ y in Set.Ioo a b, ‖u (Set.projIcc a b hab.le y)‖ ^ 2 = ‖hkValueL Ω 1 f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (hkValueL Ω 1 f)]
    refine integral_congr_ae ?_
    filter_upwards [hkValueL_ae_eq_hkRepL hab le_rfl f] with y hy; rw [hy]
  rw [setIntegral_const, smul_eq_mul, hvol, integral_add hF_sq_int (integrableOn_const (by simp)),
    hF_eq, setIntegral_const, smul_eq_mul, hvol] at hint_le
  have hdiv := (le_div_iff₀' hlen).mpr hint_le
  have hrew : (‖hkValueL Ω 1 f‖ ^ 2 + (b - a) * C) / (b - a) =
      (b - a)⁻¹ * ‖hkValueL Ω 1 f‖ ^ 2 + C := by field_simp [hlen.ne']
  linarith

/-- **One-dimensional Gagliardo--Nirenberg inequality on `(a, b)`**:
`‖hkRepL hab le_rfl f‖ ≤ hkGagliardoConst a b * ‖hkValueL _ 1 f‖^(1/2) * ‖f‖^(1/2)`. -/
theorem norm_hkRepL_le_gagliardo {a b : ℝ} (hab : a < b)
    (f : HkOpen1D (intervalOpens a b) 1) :
    ‖hkRepL hab le_rfl f‖ ≤
      hkGagliardoConst a b *
        ‖hkValueL (intervalOpens a b) 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
  let Ω := intervalOpens a b
  have hC_pos := hkGagliardoConst_pos hab
  have hR_nn : 0 ≤ hkGagliardoConst a b *
      ‖hkValueL Ω 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by positivity
  refine (ContinuousMap.norm_le _ hR_nn).2 fun x ↦ ?_
  have hsq_pt := norm_sq_hkRepL_le_gagliardo hab f x
  have h0_le : ‖hkValueL Ω 1 f‖ ≤ ‖f‖ := norm_hkValueL_le Ω 1 f
  have h1_le : ‖hkIterDerivL Ω 1 1 le_rfl f‖ ≤ ‖f‖ := norm_hkIterDerivL_le Ω 1 1 le_rfl f
  have hpow2 : ∀ r : ℝ, 0 ≤ r → (r ^ (1 / 2 : ℝ)) ^ 2 = r := fun r hr ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
  have hsq_bound : ‖hkRepL hab le_rfl f x‖ ^ 2 ≤
      (hkGagliardoConst a b * ‖hkValueL Ω 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, hkGagliardoConst_sq hab, hpow2 _ (norm_nonneg _), hpow2 _ (norm_nonneg _)]
    have hlen_inv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hab).le
    have hterm1 : (b - a)⁻¹ * ‖hkValueL Ω 1 f‖ ^ 2 ≤ (b - a)⁻¹ * ‖hkValueL Ω 1 f‖ * ‖f‖ := by
      nlinarith [mul_nonneg hlen_inv (norm_nonneg (hkValueL Ω 1 f))]
    have hterm2 : 2 * ‖hkValueL Ω 1 f‖ * ‖hkIterDerivL Ω 1 1 le_rfl f‖ ≤
        2 * ‖hkValueL Ω 1 f‖ * ‖f‖ := mul_le_mul_of_nonneg_left h1_le (by positivity)
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero hR_nn hsq_bound

private lemma hkRepL_hkLowerOrderLeL {a b : ℝ} (hab : a < b) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (f : HkOpen1D (intervalOpens a b) k) :
    hkRepL hab hj (hkLowerOrderLeL (intervalOpens a b) j k hjk f) =
      hkRepL hab (hj.trans hjk) f := by
  refine (hkRepL_eq_iff hab hj _ _).2 ?_
  rw [hkValueL_hkLowerOrderLeL]
  exact hkValueL_ae_eq_hkRepL hab (hj.trans hjk) f

/-- **Higher-order pointwise trace Gagliardo--Nirenberg bound on `[a, b]`**: for `j + 1 ≤ k` and
`x ∈ [a, b]`,
`‖∂_x^j f(x)‖² ≤ C(a, b)² * ‖∂_x^j f‖_{L²} * (‖∂_x^j f‖_{L²} + ‖∂_x^{j+1} f‖_{L²})`. -/
theorem norm_hkIterEvalL_sq_le_gagliardo {a b : ℝ} (hab : a < b) :
    ∀ {j k : ℕ} (hj : j + 1 ≤ k) (x : Set.Icc a b) (f : HkOpen1D (intervalOpens a b) k),
      ‖hkIterEvalL hab hj x f‖ ^ 2 ≤
        (hkGagliardoConst a b) ^ 2 *
          ‖hkIterDerivL (intervalOpens a b) j k (Nat.le_of_succ_le hj) f‖ *
          (‖hkIterDerivL (intervalOpens a b) j k (Nat.le_of_succ_le hj) f‖ +
            ‖hkIterDerivL (intervalOpens a b) (j + 1) k hj f‖)
  | 0, k, hk, x, f => by
    let Ω := intervalOpens a b
    let g := hkLowerOrderLeL Ω 1 k hk f
    have heval : hkIterEvalL hab hk x f = hkRepL hab le_rfl g x := by
      rw [hkIterEvalL_def, hkIterRepL_zero, hkRepL_hkLowerOrderLeL hab le_rfl hk f]
    have h0 : hkValueL Ω 1 g = hkIterDerivL Ω 0 k (Nat.le_of_succ_le hk) f := by simp [g]
    have h1 : hkIterDerivL Ω 1 1 le_rfl g = hkIterDerivL Ω 1 k hk f :=
      hkIterDerivL_hkLowerOrderLeL Ω le_rfl hk f
    rw [heval, ← h0, ← h1, hkGagliardoConst_sq hab]
    have hsq := norm_sq_hkRepL_le_gagliardo hab g x
    have hlen_inv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hab).le
    nlinarith [mul_nonneg (norm_nonneg (hkValueL Ω 1 g))
      (norm_nonneg (hkIterDerivL Ω 1 1 le_rfl g))]
  | j + 1, k + 1, hj, x, f => by
    rw [hkIterEvalL_succ_apply, hkIterDerivL_succ_apply, hkIterDerivL_succ_apply]
    exact norm_hkIterEvalL_sq_le_gagliardo hab (Nat.le_of_succ_le_succ hj) x
      (hkDerivL (intervalOpens a b) k f)

private lemma exists_sub_add_mem_of_mem_interior {I : Set ℝ} {x : ℝ} (hx : x ∈ interior I) :
    ∃ ε > 0, x - ε ∈ I ∧ x + ε ∈ I := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨r / 2, half_pos hr, interior_subset (hball ?_), interior_subset (hball ?_)⟩ <;>
    (simp only [Metric.mem_ball, Real.dist_eq, show x - r / 2 - x = -(r / 2) by ring,
      show x + r / 2 - x = r / 2 by ring, abs_neg, abs_of_pos (half_pos hr)]; linarith)

private lemma interior_eq_Ioo_of_ordConnected_bounded {I : Set ℝ} (hI : I.OrdConnected)
    (hbdd : Bornology.IsBounded I) (hne : (interior I).Nonempty) :
    sInf I < sSup I ∧ interior I = Set.Ioo (sInf I) (sSup I) := by
  have hIne : I.Nonempty := hne.mono interior_subset
  have hsub1 : interior I ⊆ Set.Ioo (sInf I) (sSup I) := fun x hx ↦ by
    obtain ⟨ε, hε, hlt, hgt⟩ := exists_sub_add_mem_of_mem_interior hx
    exact ⟨lt_of_le_of_lt (csInf_le hbdd.bddBelow hlt) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hbdd.bddAbove hgt)⟩
  have hsub2 : Set.Ioo (sInf I) (sSup I) ⊆ interior I :=
    isOpen_Ioo.subset_interior_iff.mpr fun x hx ↦ by
      obtain ⟨y, hyI, hyx⟩ := exists_lt_of_csInf_lt hIne hx.1
      obtain ⟨z, hzI, hxz⟩ := exists_lt_of_lt_csSup hIne hx.2
      exact hI.out hyI hzI ⟨hyx.le, hxz.le⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨(hsub1 hx₀).1.trans (hsub1 hx₀).2, Set.Subset.antisymm hsub1 hsub2⟩

private lemma memLp_top_and_eLpNorm_top_le_gagliardo_interval {a b : ℝ} (hab : a < b)
    (f : HkOpen1D (intervalOpens a b) 1) :
    MemLp (hkValueL (intervalOpens a b) 1 f) ⊤
        ((volume : Measure ℝ).restrict (intervalOpens a b)) ∧
      (eLpNorm (hkValueL (intervalOpens a b) 1 f) ⊤
          ((volume : Measure ℝ).restrict (intervalOpens a b))).toReal ≤
        hkGagliardoConst a b *
          ‖hkValueL (intervalOpens a b) 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
  let Ω := intervalOpens a b
  have hbound_ae : ∀ᵐ t ∂(volume : Measure ℝ).restrict Ω,
      ‖hkValueL Ω 1 f t‖ ≤ ‖hkRepL hab le_rfl f‖ := by
    filter_upwards [hkValueL_ae_eq_hkRepL hab le_rfl f] with t ht
    rw [ht]; exact ContinuousMap.norm_coe_le_norm (hkRepL hab le_rfl f) _
  have hel : eLpNorm (hkValueL Ω 1 f) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal ‖hkRepL hab le_rfl f‖ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact eLpNormEssSup_le_of_ae_bound hbound_ae
  have htoReal : (eLpNorm (hkValueL Ω 1 f) ⊤ (volume.restrict Ω)).toReal ≤
      ‖hkRepL hab le_rfl f‖ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hel
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  exact ⟨memLp_top_of_bound (Lp.aestronglyMeasurable _) _ hbound_ae,
    htoReal.trans (norm_hkRepL_le_gagliardo hab f)⟩

/-- **One-dimensional Gagliardo--Nirenberg inequality on an arbitrary bounded interval**:
for every bounded order-connected subset `I : Set ℝ`, there exists `c > 0` such that every
`f ∈ H¹(interior I; ℂ)` belongs to `L^∞(interior I; ℂ)` with
`‖f‖_{L^∞} ≤ c * ‖f‖_{L²}^(1/2) * ‖f‖_{H¹}^(1/2)`. -/
theorem exists_eLpNorm_top_le_gagliardo {I : Set ℝ} (hI : I.OrdConnected)
    (hbdd : Bornology.IsBounded I) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (interiorOpens I) 1,
      MemLp (hkValueL (interiorOpens I) 1 f) ⊤
          ((volume : Measure ℝ).restrict (interiorOpens I)) ∧
        (eLpNorm (hkValueL (interiorOpens I) 1 f) ⊤
            ((volume : Measure ℝ).restrict (interiorOpens I))).toReal ≤
          c * ‖hkValueL (interiorOpens I) 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
  by_cases hne : (interior I).Nonempty
  · obtain ⟨hab, hint⟩ := interior_eq_Ioo_of_ordConnected_bounded hI hbdd hne
    refine ⟨hkGagliardoConst (sInf I) (sSup I), hkGagliardoConst_pos hab, ?_⟩
    rw [show interiorOpens I = intervalOpens (sInf I) (sSup I) from Opens.ext hint]
    exact fun f ↦ memLp_top_and_eLpNorm_top_le_gagliardo_interval hab f
  · have hzero : (volume : Measure ℝ).restrict (interiorOpens I) = 0 := by
      simp [coe_interiorOpens, Set.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨1, zero_lt_one, fun f ↦ ⟨?_, ?_⟩⟩
    · simpa only [hzero] using
        (memLp_measure_zero (f := (hkValueL (interiorOpens I) 1 f : ℝ → ℂ)) (p := ⊤))
    · have hel : eLpNorm (hkValueL (interiorOpens I) 1 f) ⊤
          ((volume : Measure ℝ).restrict (interiorOpens I)) = 0 := by
        simpa only [hzero] using
          (eLpNorm_measure_zero (f := (hkValueL (interiorOpens I) 1 f : ℝ → ℂ)) (p := ⊤))
      rw [hel, ENNReal.toReal_zero]; positivity

end GagliardoNirenberg

/-! ### 3. Higher-Order Sobolev Interpolation on Bounded and Arbitrary Intervals -/

section HigherOrderInterpolation

private lemma lintegral_shift_Ioo_le {a b c d s : ℝ} (hsub : ∀ x ∈ Set.Ioo c d, x + s ∈ Set.Ioo a b)
    {φ : ℝ → ENNReal} :
    ∫⁻ x in Set.Ioo c d, φ (x + s) ≤ ∫⁻ y in Set.Ioo a b, φ y := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_sub_right_eq_self _ s,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y - s ∈ Set.Ioo c d
  · have hyab : y ∈ Set.Ioo a b := by simpa only [sub_add_cancel] using hsub (y - s) hy
    simp [Set.indicator_of_mem hy, Set.indicator_of_mem hyab]
  · simp [Set.indicator_of_notMem hy]

private lemma lintegral_window_Ioo_le {a b c d h δ : ℝ}
    (hsub : ∀ x ∈ Set.Ioo c d, ∀ u ∈ Set.Ioo 0 h, x + δ + u ∈ Set.Ioo a b)
    {φ : ℝ → ENNReal} (hφ : Measurable φ) :
    ∫⁻ x in Set.Ioo c d, ∫⁻ t in Set.Ioo (x + δ) (x + δ + h), φ t ≤
      ENNReal.ofReal h * ∫⁻ t in Set.Ioo a b, φ t := by
  have hchange : ∀ x ∈ Set.Ioo c d, ∫⁻ t in Set.Ioo (x + δ) (x + δ + h), φ t =
      ∫⁻ u in Set.Ioo 0 h, φ (x + (δ + u)) := fun x _ ↦ by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_add_left_eq_self _ (x + δ),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioo 0 h
    · have hxu : x + δ + u ∈ Set.Ioo (x + δ) (x + δ + h) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hxu, add_assoc]
    · have hxu : x + δ + u ∉ Set.Ioo (x + δ) (x + δ + h) := fun hm ↦
        hu ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hxu]
  have hmeas : Measurable (Function.uncurry fun x u : ℝ ↦ φ (x + (δ + u))) :=
    hφ.comp (measurable_fst.add (measurable_const.add measurable_snd))
  rw [setLIntegral_congr_fun measurableSet_Ioo hchange, lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ u in Set.Ioo 0 h, ∫⁻ x in Set.Ioo c d, φ (x + (δ + u))
      ≤ ∫⁻ _ in Set.Ioo 0 h, ∫⁻ y in Set.Ioo a b, φ y :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
          lintegral_shift_Ioo_le fun x hx ↦ by simpa only [add_assoc] using hsub x hx u hu)
    _ = ENNReal.ofReal h * ∫⁻ y in Set.Ioo a b, φ y := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]

private lemma sq_integral_norm_le_len_mul_integral_sq {c d : ℝ} (hcd : c ≤ d)
    {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Set.Ioo c d))) :
    (∫ t in c..d, ‖w t‖) ^ 2 ≤ (d - c) * ∫ t in Set.Ioo c d, ‖w t‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo c d)) := ⟨by simp⟩
  rw [intervalIntegral.integral_of_le hcd, ← restrict_Ioo_eq_restrict_Ioc]
  let Ω : Opens ℝ := ⟨Set.Ioo c d, isOpen_Ioo⟩
  let u : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := hw.toLp w
  let v : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) := Lp.const 2 (volume.restrict (Ω : Set ℝ)) (1 : ℂ)
  have h1 : ∫ t in Set.Ioo c d, ‖w t‖ = ∫ t in (Ω : Set ℝ), ‖u t‖ * ‖v t‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp,
      Lp.coeFn_const 2 (volume.restrict (Ω : Set ℝ)) (1 : ℂ)] with t hu hv
    change ‖w t‖ = ‖(hw.toLp w) t‖ * ‖(Lp.const 2 (volume.restrict (Ω : Set ℝ)) (1 : ℂ)) t‖
    rw [hu, hv, Function.const_apply, norm_one, mul_one]
  have hsq := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ ↦ by positivity)
    (integral_norm_mul_le_norm_mul_norm u v) 2
  have hnu : ‖u‖ ^ 2 = ∫ t in Set.Ioo c d, ‖w t‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq u]; refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with t ht; change ‖(hw.toLp w) t‖ ^ 2 = ‖w t‖ ^ 2; rw [ht]
  have hnv : ‖v‖ ^ 2 = d - c := by
    rw [Lp.norm_const' (p := 2) (μ := volume.restrict (Ω : Set ℝ)) (c := (1 : ℂ))
        (by norm_num) (by norm_num), norm_one, one_mul, Measure.real_def,
      Measure.restrict_apply_univ, show (Ω : Set ℝ) = Set.Ioo c d from rfl, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), ENNReal.toReal_ofNat,
      ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hcd)]
    norm_num
  rw [← h1, mul_pow, hnu, hnv, mul_comm] at hsq
  exact hsq

private lemma pointwise_deriv1_bound_on_subinterval {a b c d : ℝ} (hab : a < b) (hac : a ≤ c)
    (hdb : d ≤ b) (hcd : c < d) (g : HkOpen1D (intervalOpens a b) 2) {x : ℝ}
    (hx : x ∈ Set.Icc c d) :
    ‖hkIterRepL hab (by omega : 1 < 2) g ⟨x, ⟨hac.trans hx.1, hx.2.trans hdb⟩⟩‖ ^ 2 ≤
      (6 / (d - c) ^ 2) * (‖hkRepL hab (by omega : 1 ≤ 2) g ⟨d, ⟨hac.trans hcd.le, hdb⟩⟩‖ ^ 2 +
          ‖hkRepL hab (by omega : 1 ≤ 2) g ⟨c, ⟨hac, hcd.le.trans hdb⟩⟩‖ ^ 2) +
      3 * (d - c) * ∫ t in Set.Ioo c d, ‖hkIterDerivL (intervalOpens a b) 2 2 le_rfl g t‖ ^ 2 := by
  let Ω := intervalOpens a b
  set u := hkRepL hab (by omega : 1 ≤ 2) g; set v := hkIterRepL hab (by omega : 1 < 2) g
  set w := hkIterDerivL Ω 2 2 le_rfl g; set h := d - c
  have hh : 0 < h := sub_pos.mpr hcd
  have hc_mem : c ∈ Set.Icc a b := ⟨hac, hcd.le.trans hdb⟩
  have hd_mem : d ∈ Set.Icc a b := ⟨hac.trans hcd.le, hdb⟩
  have hx_mem : x ∈ Set.Icc a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
  have hsub_oo : Set.Ioo c d ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hac hdb
  have hftc0 : u ⟨d, hd_mem⟩ - u ⟨c, hc_mem⟩ = ∫ s in c..d, v (Set.projIcc a b hab.le s) := by
    have h0 := hkIterEvalL_sub_eq_intervalIntegral hab (by omega : 0 < 2) ⟨c, hc_mem⟩ ⟨d, hd_mem⟩ g
    change u ⟨d, hd_mem⟩ - u ⟨c, hc_mem⟩ = ∫ s in c..d, hkIterDerivL Ω 1 2 (by omega) g s at h0
    rw [h0, intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hcd.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_oo
      (hkIterDerivL_ae_eq_hkIterRepL hab (by omega : 1 < 2) g))
  have hv_cont : Continuous (fun s ↦ v (Set.projIcc a b hab.le s)) :=
    v.continuous.comp continuous_projIcc
  have hdiff_id : h • v ⟨x, hx_mem⟩ = (u ⟨d, hd_mem⟩ - u ⟨c, hc_mem⟩) -
      ∫ s in c..d, (v (Set.projIcc a b hab.le s) - v ⟨x, hx_mem⟩) := by
    rw [intervalIntegral.integral_sub (hv_cont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, ← hftc0]; abel
  have hw_mem : MemLp (w : ℝ → ℂ) 2 (volume.restrict (Set.Ioo c d)) :=
    (Lp.memLp w).mono_measure (Measure.restrict_mono hsub_oo le_rfl)
  have hw_int : IntegrableOn (fun t ↦ ‖w t‖) (Set.Ioo c d) volume :=
    hw_mem.norm.integrable one_le_two
  have hpt_v : ∀ s ∈ Set.uIoc c d,
      ‖v (Set.projIcc a b hab.le s) - v ⟨x, hx_mem⟩‖ ≤ ∫ t in c..d, ‖w t‖ := by
    intro s hs; rw [Set.uIoc_of_le hcd.le] at hs
    have hs_mem : s ∈ Set.Icc a b := ⟨hac.trans hs.1.le, hs.2.trans hdb⟩
    rw [show v (Set.projIcc a b hab.le s) = hkIterEvalL hab (by omega : 1 < 2) ⟨s, hs_mem⟩ g by
      simp only [hkIterEvalL_def, v, Set.projIcc_of_mem hab.le hs_mem],
      show v ⟨x, hx_mem⟩ = hkIterEvalL hab (by omega : 1 < 2) ⟨x, hx_mem⟩ g from rfl,
      hkIterEvalL_sub_eq_intervalIntegral hab (by omega : 1 < 2) ⟨x, hx_mem⟩ ⟨s, hs_mem⟩ g]
    have hint_sub : ∀ {p q : ℝ}, c ≤ p → p ≤ q → q ≤ d →
        ‖∫ t in p..q, w t‖ ≤ ∫ t in c..d, ‖w t‖ := fun {p q} hcp hpq hqd ↦ by
      refine (intervalIntegral.norm_integral_le_integral_norm hpq).trans ?_
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hcd.le,
        ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc]
      exact setIntegral_mono_set hw_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Set.Ioo_subset_Ioo hcp hqd).eventuallySubset
    rcases le_total x s with hxs | hsx
    · exact hint_sub hx.1 hxs hs.2
    · rw [intervalIntegral.integral_symm, norm_neg]; exact hint_sub hs.1.le hsx hx.2
  have hint_sub_le : ‖∫ s in c..d, (v (Set.projIcc a b hab.le s) - v ⟨x, hx_mem⟩)‖ ≤
      h * ∫ t in c..d, ‖w t‖ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt_v
    rw [abs_of_pos hh] at h1; linarith
  have hnorm_hv : h * ‖v ⟨x, hx_mem⟩‖ ≤
      ‖u ⟨d, hd_mem⟩‖ + ‖u ⟨c, hc_mem⟩‖ + h * ∫ t in c..d, ‖w t‖ := by
    rw [← show ‖h • v ⟨x, hx_mem⟩‖ = h * ‖v ⟨x, hx_mem⟩‖ by
      rw [norm_smul, Real.norm_of_nonneg hh.le], hdiff_id]
    linarith [norm_sub_le (u ⟨d, hd_mem⟩ - u ⟨c, hc_mem⟩)
      (∫ s in c..d, (v (Set.projIcc a b hab.le s) - v ⟨x, hx_mem⟩)),
      norm_sub_le (u ⟨d, hd_mem⟩) (u ⟨c, hc_mem⟩)]
  have hdiv_v : ‖v ⟨x, hx_mem⟩‖ ≤
      ‖u ⟨d, hd_mem⟩‖ / h + ‖u ⟨c, hc_mem⟩‖ / h + ∫ t in c..d, ‖w t‖ := by
    linarith [(le_div_iff₀' hh).mpr hnorm_hv, (show
      (‖u ⟨d, hd_mem⟩‖ + ‖u ⟨c, hc_mem⟩‖ + h * ∫ t in c..d, ‖w t‖) / h =
      ‖u ⟨d, hd_mem⟩‖ / h + ‖u ⟨c, hc_mem⟩‖ / h + ∫ t in c..d, ‖w t‖ by field_simp [hh.ne'])]
  have hcs := sq_integral_norm_le_len_mul_integral_sq hcd.le hw_mem
  have hnorm_sq : ‖v ⟨x, hx_mem⟩‖ ^ 2 ≤
      3 * ((‖u ⟨d, hd_mem⟩‖ / h) ^ 2 + (‖u ⟨c, hc_mem⟩‖ / h) ^ 2 + (∫ t in c..d, ‖w t‖) ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hdiv_v 2).trans <| by
      nlinarith [sq_nonneg (‖u ⟨d, hd_mem⟩‖ / h - ‖u ⟨c, hc_mem⟩‖ / h),
        sq_nonneg (‖u ⟨c, hc_mem⟩‖ / h - ∫ t in c..d, ‖w t‖),
        sq_nonneg ((∫ t in c..d, ‖w t‖) - ‖u ⟨d, hd_mem⟩‖ / h)]
  have h3eq : 3 * ((‖u ⟨d, hd_mem⟩‖ / h) ^ 2 + (‖u ⟨c, hc_mem⟩‖ / h) ^ 2) =
      (3 / h ^ 2) * (‖u ⟨d, hd_mem⟩‖ ^ 2 + ‖u ⟨c, hc_mem⟩‖ ^ 2) := by field_simp [hh.ne']
  have h3le6 : (3 / h ^ 2) * (‖u ⟨d, hd_mem⟩‖ ^ 2 + ‖u ⟨c, hc_mem⟩‖ ^ 2) ≤
      (6 / h ^ 2) * (‖u ⟨d, hd_mem⟩‖ ^ 2 + ‖u ⟨c, hc_mem⟩‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg h))
      (by positivity)
  nlinarith

private lemma norm_sq_deriv1_le_step_h {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hh2 : h ≤ (b - a) / 2) (g : HkOpen1D (intervalOpens a b) 2) :
    ‖hkIterDerivL (intervalOpens a b) 1 2 (by omega) g‖ ^ 2 ≤
      (24 / h ^ 2) * ‖hkValueL (intervalOpens a b) 2 g‖ ^ 2 +
        6 * h ^ 2 * ‖hkIterDerivL (intervalOpens a b) 2 2 le_rfl g‖ ^ 2 := by
  let Ω := intervalOpens a b
  set u := hkRepL hab (by omega : 1 ≤ 2) g; set v := hkIterRepL hab (by omega : 1 < 2) g
  set w := hkIterDerivL Ω 2 2 le_rfl g
  set φU : ℝ → ENNReal := fun y ↦ ENNReal.ofReal (‖u (Set.projIcc a b hab.le y)‖ ^ 2)
  set φV : ℝ → ENNReal := fun y ↦ ENNReal.ofReal (‖v (Set.projIcc a b hab.le y)‖ ^ 2)
  obtain ⟨ψ0, hψ0_meas, hψ0_ae⟩ := (Lp.memLp w).norm.integrable_sq.aestronglyMeasurable
  set ψ : ℝ → ENNReal := fun t ↦ ENNReal.ofReal (max (ψ0 t) 0)
  have hψ_meas : Measurable ψ :=
    ENNReal.measurable_ofReal.comp (hψ0_meas.measurable.max measurable_const)
  have hψ_eq : ψ =ᵐ[volume.restrict (Set.Ioo a b)] fun t ↦ ENNReal.ofReal (‖w t‖ ^ 2) := by
    filter_upwards [hψ0_ae] with t ht
    change ENNReal.ofReal (max (ψ0 t) 0) = ENNReal.ofReal (‖w t‖ ^ 2)
    rw [← ht, max_eq_left (sq_nonneg _)]
  have hlp_int : ∀ (F : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) (φ : ℝ → ENNReal),
      (∀ᵐ y ∂volume.restrict (Ω : Set ℝ), φ y = ENNReal.ofReal (‖F y‖ ^ 2)) →
      ∫⁻ y in Set.Ioo a b, φ y = ENNReal.ofReal (‖F‖ ^ 2) := fun F φ hφ ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq F,
      ofReal_integral_eq_lintegral_ofReal (Lp.memLp F).norm.integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae hφ
  have hU_int : ∫⁻ y in Set.Ioo a b, φU y = ENNReal.ofReal (‖hkValueL Ω 2 g‖ ^ 2) :=
    hlp_int (hkValueL Ω 2 g) φU <| by
      filter_upwards [hkValueL_ae_eq_hkRepL hab (by omega : 1 ≤ 2) g] with y hy
      change ENNReal.ofReal (‖u (Set.projIcc a b hab.le y)‖ ^ 2) = _; rw [hy]
  have hV_int : ∫⁻ y in Set.Ioo a b, φV y =
      ENNReal.ofReal (‖hkIterDerivL Ω 1 2 (by omega) g‖ ^ 2) :=
    hlp_int (hkIterDerivL Ω 1 2 (by omega) g) φV <| by
      filter_upwards [hkIterDerivL_ae_eq_hkIterRepL hab (by omega : 1 < 2) g] with y hy
      change ENNReal.ofReal (‖v (Set.projIcc a b hab.le y)‖ ^ 2) = _; rw [hy]
  have hW_int : ∫⁻ t in Set.Ioo a b, ψ t = ENNReal.ofReal (‖w‖ ^ 2) := hlp_int w ψ hψ_eq
  have hφU_meas : Measurable φU :=
    ENNReal.measurable_ofReal.comp (((u.continuous.comp continuous_projIcc).norm.pow 2).measurable)
  have h6h : 0 ≤ 6 / h ^ 2 := by positivity
  have h3h : 0 ≤ 3 * h := by positivity
  have hhalf_int : ∀ {p q δ : ℝ}, (∀ x ∈ Set.Ioo p q, a ≤ x + δ ∧ x + δ + h ≤ b ∧
      x ∈ Set.Icc (x + δ) (x + δ + h)) →
      (∀ x ∈ Set.Ioo p q, x + δ ∈ Set.Ioo a b ∧ x + (δ + h) ∈ Set.Ioo a b) →
      (∀ x ∈ Set.Ioo p q, ∀ u ∈ Set.Ioo 0 h, x + δ + u ∈ Set.Ioo a b) →
      ∫⁻ x in Set.Ioo p q, φV x ≤
        ENNReal.ofReal (12 / h ^ 2) * ENNReal.ofReal (‖hkValueL Ω 2 g‖ ^ 2) +
          ENNReal.ofReal (3 * h ^ 2) * ENNReal.ofReal (‖w‖ ^ 2) := by
    intro p q δ hdom hsh_in hwin_in
    have hpt : ∀ x ∈ Set.Ioo p q, φV x ≤ ENNReal.ofReal (6 / h ^ 2) *
        (φU (x + (δ + h)) + φU (x + δ)) +
        ENNReal.ofReal (3 * h) * ∫⁻ t in Set.Ioo (x + δ) (x + δ + h), ψ t := by
      intro x hx; obtain ⟨hac, hdb, hxm⟩ := hdom x hx
      have hcd : x + δ < x + δ + h := by linarith
      have hpt' : ‖v ⟨x, ⟨hac.trans hxm.1, hxm.2.trans hdb⟩⟩‖ ^ 2 ≤
          (6 / h ^ 2) * (‖u ⟨x + δ + h, ⟨hac.trans hcd.le, hdb⟩⟩‖ ^ 2 +
            ‖u ⟨x + δ, ⟨hac, hcd.le.trans hdb⟩⟩‖ ^ 2) +
          3 * h * ∫ t in Set.Ioo (x + δ) (x + δ + h), ‖w t‖ ^ 2 := by
        simpa only [show x + δ + h - (x + δ) = h by ring] using
          pointwise_deriv1_bound_on_subinterval hab hac hdb hcd g hxm
      have hsub_oo : Set.Ioo (x + δ) (x + δ + h) ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hac hdb
      have hwin : ENNReal.ofReal (∫ t in Set.Ioo (x + δ) (x + δ + h), ‖w t‖ ^ 2) =
          ∫⁻ t in Set.Ioo (x + δ) (x + δ + h), ψ t := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (((Lp.memLp w).norm.integrable_sq).mono_measure (Measure.restrict_mono hsub_oo le_rfl))
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact lintegral_congr_ae
          ((ae_restrict_of_ae_restrict_of_subset hsub_oo hψ_eq).mono fun _ h ↦ h.symm)
      have h1 := ENNReal.ofReal_le_ofReal hpt'
      rw [ENNReal.ofReal_add (by positivity)
          (mul_nonneg h3h (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)),
        ENNReal.ofReal_mul h6h, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_mul h3h, hwin] at h1
      have hxa : x ∈ Set.Icc a b := ⟨hac.trans hxm.1, hxm.2.trans hdb⟩
      have hca : x + δ ∈ Set.Icc a b := ⟨hac, hcd.le.trans hdb⟩
      have hda : x + (δ + h) ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
      rw [show (⟨x + δ + h, ⟨hac.trans hcd.le, hdb⟩⟩ : Set.Icc a b) = ⟨x + (δ + h), hda⟩ from
        Subtype.ext (add_assoc x δ h)] at h1
      simpa only [φV, φU, Set.projIcc_of_mem hab.le hxa, Set.projIcc_of_mem hab.le hca,
        Set.projIcc_of_mem hab.le hda] using h1
    have hm1 : Measurable (fun x ↦ φU (x + (δ + h))) := hφU_meas.comp (measurable_id.add_const _)
    have hm2 : Measurable (fun x ↦ φU (x + δ)) := hφU_meas.comp (measurable_id.add_const _)
    have hmul_u : ENNReal.ofReal (6 / h ^ 2) * ((∫⁻ y in Set.Ioo a b, φU y) +
        ∫⁻ y in Set.Ioo a b, φU y) = ENNReal.ofReal (12 / h ^ 2) * ∫⁻ y in Set.Ioo a b, φU y := by
      rw [← two_mul, ← mul_assoc, show ENNReal.ofReal (6 / h ^ 2) * 2 =
          ENNReal.ofReal (12 / h ^ 2) by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul h6h]; congr 1; ring]
    have hmul_w : ENNReal.ofReal (3 * h) * (ENNReal.ofReal h * ∫⁻ t in Set.Ioo a b, ψ t) =
        ENNReal.ofReal (3 * h ^ 2) * ∫⁻ t in Set.Ioo a b, ψ t := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul h3h]; congr 2; ring
    calc ∫⁻ x in Set.Ioo p q, φV x
        ≤ ∫⁻ x in Set.Ioo p q, (ENNReal.ofReal (6 / h ^ 2) * (φU (x + (δ + h)) + φU (x + δ)) +
            ENNReal.ofReal (3 * h) * ∫⁻ t in Set.Ioo (x + δ) (x + δ + h), ψ t) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioo hpt)
      _ = (∫⁻ x in Set.Ioo p q, ENNReal.ofReal (6 / h ^ 2) * (φU (x + (δ + h)) + φU (x + δ))) +
            ∫⁻ x in Set.Ioo p q,
              ENNReal.ofReal (3 * h) * ∫⁻ t in Set.Ioo (x + δ) (x + δ + h), ψ t :=
          lintegral_add_left (measurable_const.mul (hm1.add hm2)) _
      _ = ENNReal.ofReal (6 / h ^ 2) *
            ((∫⁻ x in Set.Ioo p q, φU (x + (δ + h))) + ∫⁻ x in Set.Ioo p q, φU (x + δ)) +
          ENNReal.ofReal (3 * h) *
            ∫⁻ x in Set.Ioo p q, ∫⁻ t in Set.Ioo (x + δ) (x + δ + h), ψ t := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1 _,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (6 / h ^ 2) * ((∫⁻ y in Set.Ioo a b, φU y) + ∫⁻ y in Set.Ioo a b, φU y) +
            ENNReal.ofReal (3 * h) * (ENNReal.ofReal h * ∫⁻ t in Set.Ioo a b, ψ t) :=
          add_le_add (mul_le_mul_right (add_le_add
              (lintegral_shift_Ioo_le fun x hx ↦ (hsh_in x hx).2)
              (lintegral_shift_Ioo_le fun x hx ↦ (hsh_in x hx).1)) _)
            (mul_le_mul_right (lintegral_window_Ioo_le hwin_in hψ_meas) _)
      _ = _ := by rw [hmul_u, hmul_w, hU_int, hW_int]
  have hleft_int := hhalf_int (p := a) (q := (a + b) / 2) (δ := 0)
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2], ⟨by linarith, by linarith⟩⟩)
    (fun x hx ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩)
    (fun x hx u hu ↦ ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩)
  have hright_int := hhalf_int (p := (a + b) / 2) (q := b) (δ := -h)
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2], ⟨by linarith, by linarith⟩⟩)
    (fun x hx ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩)
    (fun x hx u hu ↦ ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩)
  have hsplit : ∫⁻ x in Set.Ioo a b, φV x =
      (∫⁻ x in Set.Ioo a ((a + b) / 2), φV x) + ∫⁻ x in Set.Ioo ((a + b) / 2) b, φV x := by
    have hae_set : (Set.Ioo a b : Set ℝ) =ᵐ[volume]
        Set.Ioo a ((a + b) / 2) ∪ Set.Ioo ((a + b) / 2) b := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton ((a + b) / 2)),
        measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))⟩
      · simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and, not_lt] at hx
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hx.2.1 hx.1.1]
        · linarith [hx.2.2 hgt]
      · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo] at hx
        rcases hx.1 with h1 | h2 <;> [exact hx.2 ⟨h1.1, by linarith [h1.2]⟩;
          exact hx.2 ⟨by linarith [h2.1], h2.2⟩]
    rw [setLIntegral_congr hae_set, lintegral_union measurableSet_Ioo
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1])]
  have htot : ENNReal.ofReal (‖hkIterDerivL Ω 1 2 (by omega) g‖ ^ 2) ≤
      ENNReal.ofReal ((24 / h ^ 2) * ‖hkValueL Ω 2 g‖ ^ 2 + 6 * h ^ 2 * ‖w‖ ^ 2) := by
    rw [← hV_int, hsplit]; refine (add_le_add hleft_int hright_int).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 12 / h ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * h ^ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

/-- Translation-invariant base interpolation constant for the three-term `H² → H¹ → L²` estimate
on an interval of length `L > 0`. -/
private def hkStepInterpConst (L : ℝ) : ℝ :=
  1 + 24 / (min (L / 2) 1) ^ 2 + 6 * (min (L / 2) 1) ^ 2

private lemma hkStepInterpConst_pos {L : ℝ} (hL : 0 < L) : 0 < hkStepInterpConst L := by
  have : 0 < min (L / 2) 1 := lt_min (half_pos hL) zero_lt_one
  unfold hkStepInterpConst; positivity

private lemma norm_sq_hkLowerOrderL_one_le_mul {a b : ℝ} (hab : a < b)
    (g : HkOpen1D (intervalOpens a b) 2) :
    ‖hkLowerOrderL (intervalOpens a b) 1 g‖ ^ 2 ≤
      hkStepInterpConst (b - a) * ‖hkValueL (intervalOpens a b) 2 g‖ * ‖g‖ := by
  let Ω := intervalOpens a b
  have hlen : 0 < b - a := sub_pos.mpr hab
  rcases eq_or_lt_of_le (norm_nonneg (hkValueL Ω 2 g)) with hg0 | hvpos
  · have hg_zero : g = 0 := hkValueL_injective Ω 2 (by simpa using norm_eq_zero.mp hg0.symm)
    subst hg_zero; simp
  · have hv_le : ‖hkValueL Ω 2 g‖ ≤ ‖g‖ := norm_hkValueL_le Ω 2 g
    have hgpos : 0 < ‖g‖ := hvpos.trans_le hv_le
    set δ : ℝ := min ((b - a) / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hlen) zero_lt_one
    set h : ℝ := δ * Real.sqrt (‖hkValueL Ω 2 g‖ / ‖g‖)
    have hsqrt_le : Real.sqrt (‖hkValueL Ω 2 g‖ / ‖g‖) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt ((div_le_one hgpos).mpr hv_le)
    have hh_pos : 0 < h := mul_pos hδ_pos (Real.sqrt_pos.mpr (div_pos hvpos hgpos))
    have hh_le : h ≤ (b - a) / 2 :=
      ((mul_le_mul_of_nonneg_left hsqrt_le hδ_pos.le).trans_eq (mul_one _)).trans (min_le_left _ _)
    have hstep := norm_sq_deriv1_le_step_h hab hh_pos hh_le g
    have hh_sq : h ^ 2 = δ ^ 2 * (‖hkValueL Ω 2 g‖ / ‖g‖) := by
      rw [show h = δ * Real.sqrt (‖hkValueL Ω 2 g‖ / ‖g‖) from rfl, mul_pow,
        Real.sq_sqrt (div_nonneg hvpos.le hgpos.le)]
    have hterm1 : (24 / h ^ 2) * ‖hkValueL Ω 2 g‖ ^ 2 = (24 / δ ^ 2) * ‖hkValueL Ω 2 g‖ * ‖g‖ := by
      rw [hh_sq]; field_simp [hδ_pos.ne', hvpos.ne', hgpos.ne']
    have hterm2 : 6 * h ^ 2 * ‖hkIterDerivL Ω 2 2 le_rfl g‖ ^ 2 ≤
        6 * δ ^ 2 * ‖hkValueL Ω 2 g‖ * ‖g‖ := by
      have hw_le : ‖hkIterDerivL Ω 2 2 le_rfl g‖ ^ 2 ≤ ‖g‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_hkIterDerivL_le Ω 2 2 le_rfl g) 2
      have h1 := mul_le_mul_of_nonneg_left hw_le (by positivity : 0 ≤ 6 * h ^ 2)
      have h2 : 6 * h ^ 2 * ‖g‖ ^ 2 = 6 * δ ^ 2 * ‖hkValueL Ω 2 g‖ * ‖g‖ := by
        rw [hh_sq]; field_simp [hgpos.ne']
      linarith
    have hnorm1 : ‖hkLowerOrderL Ω 1 g‖ ^ 2 =
        ‖hkValueL Ω 2 g‖ ^ 2 + ‖hkIterDerivL Ω 1 2 (by omega) g‖ ^ 2 := by
      rw [norm_sq_hkOpen1D_eq_sum Ω 1 (hkLowerOrderL Ω 1 g), Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, hkIterDerivL_zero, hkValueL_hkLowerOrderL,
        hkIterDerivL_hkLowerOrderL]
    change ‖hkLowerOrderL Ω 1 g‖ ^ 2 ≤ hkStepInterpConst (b - a) * ‖hkValueL Ω 2 g‖ * ‖g‖
    rw [hnorm1, show hkStepInterpConst (b - a) = 1 + 24 / δ ^ 2 + 6 * δ ^ 2 from rfl]
    nlinarith [hvpos]

private lemma norm_hkLowerOrderLeL_le {Ω : Opens ℝ} {j k : ℕ} (hjk : j ≤ k) (f : HkOpen1D Ω k) :
    ‖hkLowerOrderLeL Ω j k hjk f‖ ≤ ‖f‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) ?_
  rw [norm_sq_hkOpen1D_eq_sum Ω j, norm_sq_hkOpen1D_eq_sum Ω k]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (s := Finset.image (Fin.castLE (Nat.succ_le_succ hjk)) Finset.univ) (t := Finset.univ)
    (f := fun i : Fin (k + 1) ↦ ‖hkIterDerivL Ω i.val k (Nat.lt_succ_iff.mp i.isLt) f‖ ^ 2)
    (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)] at hsum
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hsum
  rw [show hkIterDerivL Ω i.val j (Nat.lt_succ_iff.mp i.isLt) (hkLowerOrderLeL Ω j k hjk f) =
      hkIterDerivL Ω (Fin.castLE (Nat.succ_le_succ hjk) i).val k
        (Nat.lt_succ_iff.mp (Fin.castLE (Nat.succ_le_succ hjk) i).isLt) f by
    simpa only [Fin.val_castLE] using hkIterDerivL_hkLowerOrderLeL Ω
        (Nat.lt_succ_iff.mp i.isLt) hjk f]

private lemma norm_hkLowerOrderLeL_zero {Ω : Opens ℝ} {m : ℕ} (f : HkOpen1D Ω m) :
    ‖hkLowerOrderLeL Ω 0 m (Nat.zero_le m) f‖ = ‖hkValueL Ω m f‖ := by
  rw [show hkLowerOrderLeL Ω 0 m (Nat.zero_le m) f = (hkZeroEquivLp Ω).symm (hkValueL Ω m f) from
    hkValueL_injective Ω 0 (by rw [hkValueL_hkLowerOrderLeL, hkValueL_zero_symm_hkZeroEquivLp]),
    LinearIsometryEquiv.norm_map]

private lemma norm_sq_hkOpen1D_adjacent_step {a b : ℝ} (hab : a < b) :
    ∀ {n : ℕ} (f : HkOpen1D (intervalOpens a b) (n + 2)),
      ‖hkLowerOrderL (intervalOpens a b) (n + 1) f‖ ^ 2 ≤
        (1 + hkStepInterpConst (b - a)) *
          ‖hkLowerOrderLeL (intervalOpens a b) n (n + 2) (by omega) f‖ * ‖f‖
  | 0, f => by
    rw [norm_hkLowerOrderLeL_zero]
    nlinarith [norm_sq_hkLowerOrderL_one_le_mul hab f,
      norm_nonneg (hkValueL (intervalOpens a b) 2 f), norm_nonneg f]
  | n + 1, f => by
    let Ω := intervalOpens a b
    have hsplit : ‖hkLowerOrderL Ω (n + 2) f‖ ^ 2 =
        ‖hkLowerOrderLeL Ω (n + 1) (n + 3) (by omega) f‖ ^ 2 +
          ‖hkIterDerivL Ω (n + 2) (n + 3) (by omega) f‖ ^ 2 := by
      rw [norm_sq_hkOpen1D_eq_sum Ω (n + 2), Fin.sum_univ_castSucc,
        norm_sq_hkOpen1D_eq_sum Ω (n + 1)]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Fin.val_castSucc, hkIterDerivL_hkLowerOrderL, hkIterDerivL_hkLowerOrderLeL]
      · simp only [Fin.val_last, hkIterDerivL_hkLowerOrderL]
    have hCnn := (hkStepInterpConst_pos (sub_pos.mpr hab)).le
    have hiter_step : ∀ (r : ℕ) (u : HkOpen1D Ω (r + 2)),
        ‖hkIterDerivL Ω (r + 1) (r + 2) (by omega) u‖ ^ 2 ≤
          hkStepInterpConst (b - a) * ‖hkIterDerivL Ω r (r + 2) (by omega) u‖ * ‖u‖ := by
      intro r; induction r with
      | zero =>
        intro u; rw [← hkIterDerivL_hkLowerOrderL Ω 1 1 le_rfl u]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_hkIterDerivL_le Ω 1 1 le_rfl _) 2).trans
          (norm_sq_hkLowerOrderL_one_le_mul hab u)
      | succ r ihr =>
        intro u; rw [hkIterDerivL_succ_apply, hkIterDerivL_succ_apply]
        have hdu : ‖hkDerivL Ω (r + 2) u‖ ≤ ‖u‖ := by
          nlinarith [(hkDerivL Ω (r + 2)).le_opNorm u, opNorm_hkDerivL_le Ω (r + 2), norm_nonneg u]
        exact (ihr (hkDerivL Ω (r + 2) u)).trans (mul_le_mul_of_nonneg_left hdu (by positivity))
    have hr_le : ‖hkIterDerivL Ω (n + 1) (n + 3) (by omega) f‖ ≤
        ‖hkLowerOrderLeL Ω (n + 1) (n + 3) (by omega) f‖ := by
      rw [← hkIterDerivL_hkLowerOrderLeL Ω (le_rfl : n + 1 ≤ n + 1) (by omega : n + 1 ≤ n + 3) f]
      exact norm_hkIterDerivL_le Ω (n + 1) (n + 1) le_rfl _
    have hterm2 := (hiter_step (n + 1) f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hCnn) (norm_nonneg f))
    nlinarith [norm_hkLowerOrderLeL_le (by omega : n + 1 ≤ n + 3) f,
      norm_nonneg (hkLowerOrderLeL Ω (n + 1) (n + 3) (by omega) f)]

private lemma discrete_convex_interp {N : ℕ} {φ : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ i : ℕ, i + 2 ≤ N → 2 * φ (i + 1) ≤ φ i + φ (i + 2) + 2 * B)
    {j k m : ℕ} (hjk : j < k) (hkm : k < m) (hmN : m ≤ N) :
    φ k ≤ (1 - ((k - j : ℝ) / (m - j : ℝ))) * φ j +
      ((k - j : ℝ) / (m - j : ℝ)) * φ m + B * ((k - j : ℝ) * (m - k : ℝ)) := by
  let ψ : ℕ → ℝ := fun i ↦ φ i + B * (i : ℝ) ^ 2
  have hconv : ∀ i : ℕ, i + 2 ≤ N → ψ (i + 1) - ψ i ≤ ψ (i + 2) - ψ (i + 1) := fun i hi ↦ by
    have := hstep i hi; dsimp only [ψ]; push_cast; linarith
  have hdiff_mono : ∀ {p q : ℕ}, p ≤ q → q + 1 ≤ N → ψ (p + 1) - ψ p ≤ ψ (q + 1) - ψ q := by
    intro p q hpq; induction hpq with
    | refl => exact fun _ ↦ le_rfl
    | @step r _ ih => exact fun hr ↦ (ih (by omega)).trans (hconv r (by omega))
  have htele : ∀ {p q : ℕ}, p ≤ q → ψ q - ψ p = ∑ i ∈ Finset.Ico p q, (ψ (i + 1) - ψ i) := by
    intro p q hpq; induction hpq with
    | refl => simp
    | @step r hpr ih => rw [Finset.sum_Ico_succ_top hpr, ← ih]; ring
  have hleft : ψ k - ψ j ≤ (k - j : ℝ) * (ψ k - ψ (k - 1)) := by
    rw [htele hjk.le]
    have hle : ∑ i ∈ Finset.Ico j k, (ψ (i + 1) - ψ i) ≤
        ∑ _i ∈ Finset.Ico j k, (ψ k - ψ (k - 1)) := Finset.sum_le_sum fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
        hdiff_mono (p := i) (q := k - 1) (by omega) (by omega)
    rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjk.le] at hle
  have hright : (m - k : ℝ) * (ψ (k + 1) - ψ k) ≤ ψ m - ψ k := by
    rw [htele hkm.le]
    have hle : ∑ _i ∈ Finset.Ico k m, (ψ (k + 1) - ψ k) ≤
        ∑ i ∈ Finset.Ico k m, (ψ (i + 1) - ψ i) := Finset.sum_le_sum fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; exact hdiff_mono (p := k) (q := i) hi.1 (by omega)
    rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkm.le] at hle
  have hmid : ψ k - ψ (k - 1) ≤ ψ (k + 1) - ψ k := by
    have h := hconv (k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at h
  have hkj_pos : (0 : ℝ) < (k - j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjk)
  have hmk_pos : (0 : ℝ) < (m - k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have hmj_pos : (0 : ℝ) < (m - j : ℝ) := by linarith
  have hcross : (m - k : ℝ) * (ψ k - ψ j) ≤ (k - j : ℝ) * (ψ m - ψ k) :=
    (mul_le_mul_of_nonneg_left hleft hmk_pos.le).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid hkj_pos.le) hmk_pos.le).trans <| by
        rw [show (m - k : ℝ) * ((k - j : ℝ) * (ψ (k + 1) - ψ k)) =
          (k - j : ℝ) * ((m - k : ℝ) * (ψ (k + 1) - ψ k)) by ring]
        exact mul_le_mul_of_nonneg_left hright hkj_pos.le
  have hpsi_div : ψ k ≤ ((m - k : ℝ) / (m - j : ℝ)) * ψ j + ((k - j : ℝ) / (m - j : ℝ)) * ψ m := by
    linarith [(le_div_iff₀' hmj_pos).mpr (by linarith : (m - j : ℝ) * ψ k ≤
      (m - k : ℝ) * ψ j + (k - j : ℝ) * ψ m), (show
      ((m - k : ℝ) * ψ j + (k - j : ℝ) * ψ m) / (m - j : ℝ) =
      ((m - k : ℝ) / (m - j : ℝ)) * ψ j + ((k - j : ℝ) / (m - j : ℝ)) * ψ m by
      field_simp [hmj_pos.ne'])]
  rw [show 1 - (k - j : ℝ) / (m - j : ℝ) = (m - k : ℝ) / (m - j : ℝ) by
    field_simp [hmj_pos.ne']; ring]
  dsimp only [ψ] at hpsi_div
  linarith [show B * (((m - k : ℝ) / (m - j : ℝ)) * (j : ℝ) ^ 2 +
      ((k - j : ℝ) / (m - j : ℝ)) * (m : ℝ) ^ 2 - (k : ℝ) ^ 2) =
      B * ((k - j : ℝ) * (m - k : ℝ)) by congr 1; field_simp [hmj_pos.ne']; ring]

private def hkInterpConst (L : ℝ) (j k m : ℕ) : ℝ :=
  (1 + hkStepInterpConst L) ^ (((k - j : ℝ) * (m - k : ℝ)) / 2)

private lemma hkInterpConst_pos {L : ℝ} (hL : 0 < L) (j k m : ℕ) :
    0 < hkInterpConst L j k m :=
  Real.rpow_pos_of_pos (by linarith [hkStepInterpConst_pos hL]) _

private lemma norm_hkLowerOrderLeL_le_interpolation_explicit {a b : ℝ} (hab : a < b)
    {j k m : ℕ} (hjk : j < k) (hkm : k < m) (f : HkOpen1D (intervalOpens a b) m) :
    ‖hkLowerOrderLeL (intervalOpens a b) k m hkm.le f‖ ≤
      hkInterpConst (b - a) j k m *
        ‖hkLowerOrderLeL (intervalOpens a b) j m (hjk.trans hkm).le f‖ ^
          (1 - ((k - j : ℝ) / (m - j : ℝ))) *
        ‖f‖ ^ ((k - j : ℝ) / (m - j : ℝ)) := by
  let Ω := intervalOpens a b
  have hlen : 0 < b - a := sub_pos.mpr hab
  set θ : ℝ := (k - j : ℝ) / (m - j : ℝ)
  have hkj_pos : (0 : ℝ) < (k - j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjk)
  have hmk_pos : (0 : ℝ) < (m - k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have hmj_pos : (0 : ℝ) < (m - j : ℝ) := by linarith
  have hθ_pos : 0 < θ := div_pos hkj_pos hmj_pos
  have hθ_lt : θ < 1 := (div_lt_one hmj_pos).mpr (by linarith)
  by_cases hf0 : f = 0
  · subst hf0; simp [Real.zero_rpow (by linarith : 1 - θ ≠ 0), Real.zero_rpow hθ_pos.ne']
  · have hpos : ∀ i : ℕ, (hi : i ≤ m) → 0 < ‖hkLowerOrderLeL Ω i m hi f‖ := fun i hi ↦
      norm_pos_iff.mpr fun hzero ↦ hf0 (hkLowerOrderLeL_injective Ω i m hi (by simpa using hzero))
    set A : ℝ := 1 + hkStepInterpConst (b - a)
    have hA_pos : 0 < A := by dsimp only [A]; linarith [hkStepInterpConst_pos hlen]
    let φ : ℕ → ℝ := fun i ↦ if hi : i ≤ m then Real.log ‖hkLowerOrderLeL Ω i m hi f‖ else 0
    have hstep_φ : ∀ i : ℕ, i + 2 ≤ m →
        2 * φ (i + 1) ≤ φ i + φ (i + 2) + 2 * (Real.log A / 2) := fun i hi ↦ by
      have h0 : i ≤ m := by omega
      have h1 : i + 1 ≤ m := by omega
      simp only [φ, dite_eq_left h0, dite_eq_left h1, dite_eq_left hi]
      set u := hkLowerOrderLeL Ω (i + 2) m hi f
      have hstep_u := norm_sq_hkOpen1D_adjacent_step hab (n := i) u
      rw [show hkLowerOrderL Ω (i + 1) u = hkLowerOrderLeL Ω (i + 1) m h1 f by
          rw [← hkLowerOrderLeL_succ_self Ω (i + 1), hkLowerOrderLeL_apply_hkLowerOrderLeL],
        show hkLowerOrderLeL Ω i (i + 2) (by omega) u = hkLowerOrderLeL Ω i m h0 f from
          hkLowerOrderLeL_apply_hkLowerOrderLeL Ω _ _ f] at hstep_u
      have hlog := Real.log_le_log (sq_pos_of_pos (hpos (i + 1) h1)) hstep_u
      rw [Real.log_pow, Real.log_mul (mul_pos hA_pos (hpos i h0)).ne' (hpos (i + 2) hi).ne',
        Real.log_mul hA_pos.ne' (hpos i h0).ne'] at hlog
      push_cast at hlog; linarith
    have hconv := discrete_convex_interp (N := m) (φ := φ) (B := Real.log A / 2)
      hstep_φ hjk hkm le_rfl
    have hj_le : j ≤ m := (hjk.trans hkm).le; have hk_le : k ≤ m := hkm.le
    rw [show φ j = Real.log ‖hkLowerOrderLeL Ω j m hj_le f‖ from dite_eq_left hj_le,
      show φ k = Real.log ‖hkLowerOrderLeL Ω k m hk_le f‖ from dite_eq_left hk_le,
      (show φ m = Real.log ‖f‖ by simp only [φ, dite_eq_left le_rfl, hkLowerOrderLeL_self_apply])]
      at hconv
    have hexp := Real.exp_le_exp.mpr hconv
    have he1 : Real.exp ((1 - θ) * Real.log ‖hkLowerOrderLeL Ω j m hj_le f‖) =
        ‖hkLowerOrderLeL Ω j m hj_le f‖ ^ (1 - θ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (hpos j hj_le)]
    have he2 : Real.exp (θ * Real.log ‖f‖) = ‖f‖ ^ θ := by
      rw [mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hf0)]
    have he3 : Real.exp (Real.log A / 2 * ((k - j : ℝ) * (m - k : ℝ))) =
        hkInterpConst (b - a) j k m := by
      change Real.exp _ = A ^ (((k - j : ℝ) * (m - k : ℝ)) / 2)
      rw [show Real.log A / 2 * ((k - j : ℝ) * (m - k : ℝ)) =
          Real.log A * (((k - j : ℝ) * (m - k : ℝ)) / 2) by ring, ← Real.rpow_def_of_pos hA_pos]
    dsimp only [θ] at he1 he2 hexp
    rw [Real.exp_log (hpos k hk_le), Real.exp_add, Real.exp_add, he1, he2, he3] at hexp
    linarith [show ‖hkLowerOrderLeL Ω j m hj_le f‖ ^ (1 - θ) * ‖f‖ ^ θ *
          hkInterpConst (b - a) j k m =
        hkInterpConst (b - a) j k m * ‖hkLowerOrderLeL Ω j m hj_le f‖ ^ (1 - θ) * ‖f‖ ^ θ by ring]

/-- **1D Higher-Order Sobolev Interpolation on bounded intervals `(a, b)`**
(Adams & Fournier, *Sobolev Spaces*, 2003, Theorem 5.2): for `a < b` and `0 ≤ j < k < m`,
there exists `c > 0` such that every `f ∈ H^m((a, b); ℂ)` satisfies
`‖f‖_{H^k} ≤ c * ‖f‖_{H^j}^{1 - θ} * ‖f‖_{H^m}^θ` with `θ = (k - j) / (m - j)`. -/
theorem exists_norm_hkLowerOrderLeL_le_interpolation_interval {a b : ℝ} (hab : a < b)
    {j k m : ℕ} (hjk : j < k) (hkm : k < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (intervalOpens a b) m,
      ‖hkLowerOrderLeL (intervalOpens a b) k m hkm.le f‖ ≤
        c * ‖hkLowerOrderLeL (intervalOpens a b) j m (hjk.trans hkm).le f‖ ^
            (1 - ((k - j : ℝ) / (m - j : ℝ))) *
          ‖f‖ ^ ((k - j : ℝ) / (m - j : ℝ)) :=
  ⟨hkInterpConst (b - a) j k m, hkInterpConst_pos (sub_pos.mpr hab) j k m,
    fun f ↦ norm_hkLowerOrderLeL_le_interpolation_explicit hab hjk hkm f⟩

private lemma hasSum_norm_sq_hkRestrictL {ι : Type*} [Countable ι] {Ω : Opens ℝ}
    {U : ι → Opens ℝ} (hsub : ∀ n, (U n : Set ℝ) ⊆ Ω)
    (hdisj : Pairwise (Function.onFun Disjoint fun n ↦ (U n : Set ℝ)))
    (hae : (Ω : Set ℝ) =ᵐ[volume] ⋃ n, (U n : Set ℝ)) {r : ℕ} (f : HkOpen1D Ω r) :
    HasSum (fun n ↦ ‖hkRestrictL (hsub n) r f‖ ^ 2) (‖f‖ ^ 2) := by
  have hcomp : ∀ i : Fin (r + 1),
      HasSum (fun n ↦ ‖hkIterDerivL (U n) i.val r (Nat.lt_succ_iff.mp i.isLt)
          (hkRestrictL (hsub n) r f)‖ ^ 2)
        (‖hkIterDerivL Ω i.val r (Nat.lt_succ_iff.mp i.isLt) f‖ ^ 2) := fun i ↦ by
    set g := hkIterDerivL Ω i.val r (Nat.lt_succ_iff.mp i.isLt) f
    have hint_Ω : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Ω : Set ℝ) volume :=
      (Lp.memLp g).norm.integrable_sq
    have hsum := hasSum_integral_iUnion (fun n ↦ (U n).isOpen.measurableSet) hdisj
      (hint_Ω.congr_set_ae hae.symm)
    rw [setIntegral_congr_set hae.symm, Lp.integral_norm_sq_eq_norm_sq g] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [hkIterDerivL_hkRestrictL_ae (hsub n) i.val r (Nat.lt_succ_iff.mp i.isLt) f]
      with t ht; rw [ht]
  have htot := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i
  rw [← norm_sq_hkOpen1D_eq_sum Ω r f] at htot
  exact htot.congr_fun fun n ↦ norm_sq_hkOpen1D_eq_sum (U n) r (hkRestrictL (hsub n) r f)

private lemma rpow_sq_mul_eq {C a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (C * a ^ (1 - θ) * b ^ θ) ^ 2 = C ^ 2 * ((a ^ 2) ^ (1 - θ) * (b ^ 2) ^ θ) := by
  have hsq : ∀ {r t : ℝ}, 0 ≤ r → (r ^ t) ^ 2 = (r ^ 2) ^ t := fun {r t} hr ↦ by
    rw [← Real.rpow_natCast (r ^ t) 2, ← Real.rpow_mul hr,
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr, mul_comm]
  rw [mul_pow, mul_pow, hsq ha, hsq hb, mul_assoc]

private lemma exists_interp_of_unit_tiling {ι : Type*} [Countable ι]
    {Ω : Opens ℝ} {a : ι → ℝ} (hsub : ∀ n, (intervalOpens (a n) (a n + 1) : Set ℝ) ⊆ Ω)
    (hsep : ∀ p q, p ≠ q → a p + 1 ≤ a q ∨ a q + 1 ≤ a p)
    (hcov : ∀ x ∈ (Ω : Set ℝ), x ∈ Set.range a ∨ ∃ n, x ∈ Set.Ioo (a n) (a n + 1))
    {j k m : ℕ} (hjk : j < k) (hkm : k < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D Ω m,
      ‖hkLowerOrderLeL Ω k m hkm.le f‖ ≤
        c * ‖hkLowerOrderLeL Ω j m (hjk.trans hkm).le f‖ ^ (1 - ((k - j : ℝ) / (m - j : ℝ))) *
          ‖f‖ ^ ((k - j : ℝ) / (m - j : ℝ)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦
      (intervalOpens (a n) (a n + 1) : Set ℝ)) := fun p q hpq ↦
    Set.disjoint_left.2 fun x hp hq ↦ by
      simp only [coe_intervalOpens, Set.mem_Ioo] at hp hq
      rcases hsep p q hpq with h | h <;> linarith
  have hae : (Ω : Set ℝ) =ᵐ[volume] ⋃ n, (intervalOpens (a n) (a n + 1) : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range a).measure_zero volume),
      measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))⟩
    · rw [Set.mem_sdiff, Set.mem_iUnion] at hx
      exact (hcov x hx.1).elim id fun ⟨n, hn⟩ ↦ False.elim (hx.2 ⟨n, hn⟩)
    · rw [Set.mem_sdiff, Set.mem_iUnion] at hx; obtain ⟨n, hn⟩ := hx.1; exact hx.2 (hsub n hn)
  set θ : ℝ := (k - j : ℝ) / (m - j : ℝ)
  have hkj_pos : (0 : ℝ) < (k - j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjk)
  have hmj_pos : (0 : ℝ) < (m - j : ℝ) := by
    linarith [sub_pos.mpr (Nat.cast_lt.mpr hkm : (k : ℝ) < m)]
  have hθ_pos : 0 < θ := div_pos hkj_pos hmj_pos
  have hθ_lt : θ < 1 := (div_lt_one hmj_pos).mpr
    (by linarith [sub_pos.mpr (Nat.cast_lt.mpr hkm : (k : ℝ) < m)])
  set C := hkInterpConst 1 j k m
  have hC_pos : 0 < C := hkInterpConst_pos zero_lt_one j k m
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  have hsum_k := hasSum_norm_sq_hkRestrictL hsub hdisj hae (hkLowerOrderLeL Ω k m hkm.le f)
  have hsum_j := hasSum_norm_sq_hkRestrictL hsub hdisj hae
    (hkLowerOrderLeL Ω j m (hjk.trans hkm).le f)
  have hsum_m := hasSum_norm_sq_hkRestrictL hsub hdisj hae f
  let u : ι → ℝ := fun n ↦
    (‖hkRestrictL (hsub n) j (hkLowerOrderLeL Ω j m (hjk.trans hkm).le f)‖ ^ 2) ^ (1 - θ)
  let v : ι → ℝ := fun n ↦ (‖hkRestrictL (hsub n) m f‖ ^ 2) ^ θ
  have hpt : ∀ n, ‖hkRestrictL (hsub n) k (hkLowerOrderLeL Ω k m hkm.le f)‖ ^ 2 ≤
      C ^ 2 * (u n * v n) := fun n ↦ by
    have hloc := norm_hkLowerOrderLeL_le_interpolation_explicit (lt_add_one (a n)) hjk hkm
      (hkRestrictL (hsub n) m f)
    rw [show a n + 1 - a n = 1 by ring, hkLowerOrderLeL_hkRestrictL,
      hkLowerOrderLeL_hkRestrictL] at hloc
    exact (pow_le_pow_left₀ (norm_nonneg _) hloc 2).trans_eq
      (rpow_sq_mul_eq (norm_nonneg _) (norm_nonneg _))
  have hpq : Real.HolderConjugate (1 / (1 - θ)) (1 / θ) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div (by linarith)).mpr (by linarith), by
      field_simp [hθ_pos.ne', (show 1 - θ ≠ 0 by linarith)]; ring⟩
  have hfin : ∀ s : Finset ι,
      ∑ n ∈ s, ‖hkRestrictL (hsub n) k (hkLowerOrderLeL Ω k m hkm.le f)‖ ^ 2 ≤
        (C * ‖hkLowerOrderLeL Ω j m (hjk.trans hkm).le f‖ ^ (1 - θ) * ‖f‖ ^ θ) ^ 2 := fun s ↦ by
    have h1 : ∑ n ∈ s, ‖hkRestrictL (hsub n) k (hkLowerOrderLeL Ω k m hkm.le f)‖ ^ 2 ≤
        C ^ 2 * ∑ n ∈ s, u n * v n := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ hpt n
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (f := u) (g := v) s hpq
      (fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
    have hu_pow : ∀ n, u n ^ (1 / (1 - θ)) =
        ‖hkRestrictL (hsub n) j (hkLowerOrderLeL Ω j m (hjk.trans hkm).le f)‖ ^ 2 := fun n ↦ by
      dsimp only [u]
      rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel (by linarith), Real.rpow_one]
    have hv_pow : ∀ n, v n ^ (1 / θ) = ‖hkRestrictL (hsub n) m f‖ ^ 2 := fun n ↦ by
      dsimp only [v]
      rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
    simp_rw [hu_pow, hv_pow, one_div_one_div] at hhold
    have hprod_le : (∑ n ∈ s,
          ‖hkRestrictL (hsub n) j (hkLowerOrderLeL Ω j m (hjk.trans hkm).le f)‖ ^ 2) ^ (1 - θ) *
        (∑ n ∈ s, ‖hkRestrictL (hsub n) m f‖ ^ 2) ^ θ ≤
        (‖hkLowerOrderLeL Ω j m (hjk.trans hkm).le f‖ ^ 2) ^ (1 - θ) * (‖f‖ ^ 2) ^ θ :=
      mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hsum_j) (by linarith))
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hsum_m) hθ_pos.le)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
        (Real.rpow_nonneg (sq_nonneg _) _)
    exact h1.trans <| (mul_le_mul_of_nonneg_left (hhold.trans hprod_le) (sq_nonneg C)).trans_eq
      (rpow_sq_mul_eq (norm_nonneg _) (norm_nonneg _)).symm
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (le_of_tendsto hsum_k (Filter.Eventually.of_forall hfin))

private lemma ordConnected_interior_cases {I : Set ℝ} (hI : I.OrdConnected) :
    interior I = ∅ ∨ (∃ a b : ℝ, a < b ∧ interior I = Set.Ioo a b) ∨
      (∃ a : ℝ, interior I = Set.Ioi a) ∨ (∃ b : ℝ, interior I = Set.Iio b) ∨
      interior I = Set.univ := by
  by_cases hne : (interior I).Nonempty
  · have hIne : I.Nonempty := hne.mono interior_subset
    by_cases hlow : BddBelow I <;> by_cases hup : BddAbove I
    · obtain ⟨hab, heq⟩ := interior_eq_Ioo_of_ordConnected_bounded hI
        (Metric.isBounded_iff_subset_closedBall 0 |>.mpr <| by
          obtain ⟨m, hm⟩ := hlow; obtain ⟨M, hM⟩ := hup
          refine ⟨max |m| |M|, fun x hx ↦ ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hm hx, neg_abs_le m, le_max_left |m| |M|],
            by linarith [hM hx, le_abs_self M, le_max_right |m| |M|]⟩) hne
      exact Or.inr (Or.inl ⟨sInf I, sSup I, hab, heq⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨sInf I, Set.Subset.antisymm (fun x hx ↦ ?_)
        (isOpen_Ioi.subset_interior_iff.mpr fun x (hx : sInf I < x) ↦ ?_)⟩))
      · obtain ⟨ε, hε, hlt, _⟩ := exists_sub_add_mem_of_mem_interior hx
        exact lt_of_le_of_lt (csInf_le hlow hlt) (by linarith)
      · obtain ⟨y, hyI, hyx⟩ := exists_lt_of_csInf_lt hIne hx
        obtain ⟨z, hzI, hxz⟩ := not_bddAbove_iff.mp hup x
        exact hI.out hyI hzI ⟨hyx.le, hxz.le⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨sSup I, Set.Subset.antisymm (fun x hx ↦ ?_)
        (isOpen_Iio.subset_interior_iff.mpr fun x (hx : x < sSup I) ↦ ?_)⟩)))
      · obtain ⟨ε, hε, _, hgt⟩ := exists_sub_add_mem_of_mem_interior hx
        exact lt_of_lt_of_le (by linarith) (le_csSup hup hgt)
      · obtain ⟨y, hyI, hyx⟩ := not_bddBelow_iff.mp hlow x
        obtain ⟨z, hzI, hxz⟩ := exists_lt_of_lt_csSup hIne hx
        exact hI.out hyI hzI ⟨hyx.le, hxz.le⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      have hIuniv : I = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
        obtain ⟨y, hyI, hyx⟩ := not_bddBelow_iff.mp hlow x
        obtain ⟨z, hzI, hxz⟩ := not_bddAbove_iff.mp hup x
        exact hI.out hyI hzI ⟨hyx.le, hxz.le⟩
      simp [hIuniv]
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- **1D Higher-Order Sobolev Interpolation on arbitrary intervals**
(Adams & Fournier, *Sobolev Spaces*, 2003, Theorem 5.2): for every order-connected subset
`I : Set ℝ` (bounded, half-infinite, or all of `ℝ`) and `0 ≤ j < k < m`, there exists `c > 0`
such that every `f ∈ H^m(interior I; ℂ)` satisfies
`‖f‖_{H^k} ≤ c * ‖f‖_{H^j}^{1 - θ} * ‖f‖_{H^m}^θ` with `θ = (k - j) / (m - j)`. -/
theorem exists_norm_hkLowerOrderLeL_le_interpolation {I : Set ℝ} (hI : I.OrdConnected)
    {j k m : ℕ} (hjk : j < k) (hkm : k < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (interiorOpens I) m,
      ‖hkLowerOrderLeL (interiorOpens I) k m hkm.le f‖ ≤
        c * ‖hkLowerOrderLeL (interiorOpens I) j m (hjk.trans hkm).le f‖ ^
            (1 - ((k - j : ℝ) / (m - j : ℝ))) *
          ‖f‖ ^ ((k - j : ℝ) / (m - j : ℝ)) := by
  rcases ordConnected_interior_cases hI with
      hemp | ⟨a, b, hab, hIoo⟩ | ⟨a, hIoi⟩ | ⟨b, hIio⟩ | huniv
  · refine ⟨1, zero_lt_one, fun f ↦ ?_⟩
    have hfn0 : ∀ (r : ℕ) (u : HkOpen1D (interiorOpens I) r), ‖u‖ = 0 := fun r u ↦ by
      have hae0 : ((interiorOpens I : Opens ℝ) : Set ℝ) =ᵐ[volume] (∅ : Set ℝ) := by
        simp [coe_interiorOpens, hemp]
      refine sq_eq_zero_iff.mp ?_
      rw [norm_sq_hkOpen1D_eq_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_congr_set hae0, setIntegral_empty]
    rw [hfn0 k _, hfn0 j _, hfn0 m f]; positivity
  · rw [show interiorOpens I = intervalOpens a b from Opens.ext hIoo]
    exact exists_norm_hkLowerOrderLeL_le_interpolation_interval hab hjk hkm
  · refine exists_interp_of_unit_tiling (a := fun n : ℕ ↦ a + n) (fun n x hx ↦ ?_)
      (fun p q hpq ↦ ?_) (fun x hx ↦ ?_) hjk hkm
    · rw [coe_interiorOpens, hIoi]; change a < x; linarith [hx.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rcases lt_or_gt_of_ne hpq with h | h
      · left; linarith [show (p : ℝ) + 1 ≤ q by exact_mod_cast Nat.succ_le_of_lt h]
      · right; linarith [show (q : ℝ) + 1 ≤ p by exact_mod_cast Nat.succ_le_of_lt h]
    · rw [coe_interiorOpens, hIoi] at hx; set n := Nat.floor (x - a)
      have hfl := Nat.floor_le (sub_nonneg.mpr hx.le); have hlt := Nat.lt_floor_add_one (x - a)
      exact (eq_or_ne (a + n) x).elim (fun h ↦ Or.inl ⟨n, h⟩) fun h ↦
        Or.inr ⟨n, lt_of_le_of_ne (by linarith) h, by linarith⟩
  · refine exists_interp_of_unit_tiling (a := fun n : ℕ ↦ b - (n + 1 : ℕ)) (fun n x hx ↦ ?_)
      (fun p q hpq ↦ ?_) (fun x hx ↦ ?_) hjk hkm
    · rw [coe_interiorOpens, hIio]; change x < b; push_cast at hx
      linarith [hx.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rcases lt_or_gt_of_ne hpq with h | h
      · right; push_cast; linarith [show (p : ℝ) + 1 ≤ q by exact_mod_cast Nat.succ_le_of_lt h]
      · left; push_cast; linarith [show (q : ℝ) + 1 ≤ p by exact_mod_cast Nat.succ_le_of_lt h]
    · rw [coe_interiorOpens, hIio, Set.mem_Iio] at hx; set n := Nat.floor (b - x)
      have hfl := Nat.floor_le (sub_nonneg.mpr hx.le); have hlt := Nat.lt_floor_add_one (b - x)
      by_cases heq : x = b - n
      · rcases n with _ | n'
        · exfalso; rw [Nat.cast_zero, sub_zero] at heq; linarith
        · exact Or.inl ⟨n', heq.symm⟩
      · exact Or.inr ⟨n, by push_cast; linarith,
          by push_cast; linarith [lt_of_le_of_ne (by linarith : x ≤ b - n) heq]⟩
  · refine exists_interp_of_unit_tiling (a := fun z : ℤ ↦ (z : ℝ))
      (fun _ _ _ ↦ by rw [coe_interiorOpens, huniv]; trivial) (fun p q hpq ↦ ?_)
      (fun x _ ↦ ?_) hjk hkm
    · rcases lt_or_gt_of_ne hpq with h | h
      · left; exact_mod_cast Int.add_one_le_iff.mpr h
      · right; exact_mod_cast Int.add_one_le_iff.mpr h
    · set z := Int.floor x
      exact (eq_or_ne (z : ℝ) x).elim (fun h ↦ Or.inl ⟨z, h⟩) fun h ↦
        Or.inr ⟨z, lt_of_le_of_ne (Int.floor_le x) h, Int.lt_floor_add_one x⟩

end HigherOrderInterpolation

/-! ### 4. Top-Derivative Norm Equivalence on Bounded Intervals -/

section TopDerivativeEquivalence

/-- **Top-derivative norm equivalence on `(a, b)` relative to order `j ≤ m`**: the full `H^m` norm
is controlled by the sum of the lower-order `H^j` norm and the top derivative `L²` norm
`‖∂_x^m f‖_{L²}`. -/
theorem exists_norm_hkOpen1D_le_lower_add_topDeriv {a b : ℝ} (hab : a < b) {j m : ℕ}
    (hjm : j ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (intervalOpens a b) m,
      ‖f‖ ≤ c * (‖hkLowerOrderLeL (intervalOpens a b) j m hjm f‖ +
        ‖hkIterDerivL (intervalOpens a b) m m le_rfl f‖) := by
  let Ω := intervalOpens a b
  rcases eq_or_lt_of_le hjm with rfl | hlt
  · exact ⟨1, zero_lt_one, fun f ↦ by
      rw [hkLowerOrderLeL_self_apply, one_mul]
      linarith [norm_nonneg (hkIterDerivL Ω j j le_rfl f)]⟩
  · rcases m with _ | m'
    · omega
    · have hnorm_split : ∀ f : HkOpen1D Ω (m' + 1),
          ‖f‖ ≤ ‖hkLowerOrderL Ω m' f‖ + ‖hkIterDerivL Ω (m' + 1) (m' + 1) le_rfl f‖ := fun f ↦ by
        have hsq : ‖f‖ ^ 2 = ‖hkLowerOrderL Ω m' f‖ ^ 2 +
            ‖hkIterDerivL Ω (m' + 1) (m' + 1) le_rfl f‖ ^ 2 := by
          rw [norm_sq_hkOpen1D_eq_sum Ω (m' + 1) f, Fin.sum_univ_castSucc,
            norm_sq_hkOpen1D_eq_sum Ω m' (hkLowerOrderL Ω m' f)]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Fin.val_castSucc, hkIterDerivL_hkLowerOrderL]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
          nlinarith [norm_nonneg (hkLowerOrderL Ω m' f),
            norm_nonneg (hkIterDerivL Ω (m' + 1) (m' + 1) le_rfl f)])
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hjm'
      · exact ⟨1, zero_lt_one, fun f ↦ by
          rw [hkLowerOrderLeL_succ_self, one_mul]; exact hnorm_split f⟩
      · obtain ⟨C, hC, hinterp⟩ :=
          exists_norm_hkLowerOrderLeL_le_interpolation_interval hab hjm' (Nat.lt_succ_self m')
        set θ : ℝ := ((m' : ℝ) - j) / ((m' + 1 : ℕ) - j : ℝ)
        have hkj_pos : (0 : ℝ) < (m' : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr hjm')
        have hmj_pos : (0 : ℝ) < ((m' + 1 : ℕ) - j : ℝ) := by push_cast; linarith
        have hθ_pos : 0 < θ := div_pos hkj_pos hmj_pos
        have hθ_lt : θ < 1 := (div_lt_one hmj_pos).mpr (by push_cast; linarith)
        set K : ℝ := (2 * C) ^ (1 / (1 - θ))
        have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) _
        refine ⟨max (2 * K) 2, by positivity, fun f ↦ ?_⟩
        have h1 := hinterp f; rw [hkLowerOrderLeL_succ_self] at h1
        have hyoung := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ) (w₂ := θ)
          (p₁ := K * ‖hkLowerOrderLeL Ω j (m' + 1) hjm f‖) (p₂ := ‖f‖ / 2)
          (by linarith) hθ_pos.le (by positivity) (by positivity) (by ring)
        have hK_pow : K ^ (1 - θ) = 2 * C := by
          dsimp only [K]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
        have hscale : C * ‖hkLowerOrderLeL Ω j (m' + 1) hjm f‖ ^ (1 - θ) * ‖f‖ ^ θ ≤
            (K * ‖hkLowerOrderLeL Ω j (m' + 1) hjm f‖) ^ (1 - θ) * (‖f‖ / 2) ^ θ := by
          rw [Real.mul_rpow hK_pos.le (norm_nonneg _), Real.div_rpow (norm_nonneg _) zero_le_two,
            hK_pow, show 2 * C * ‖hkLowerOrderLeL Ω j (m' + 1) hjm f‖ ^ (1 - θ) *
                (‖f‖ ^ θ / (2 : ℝ) ^ θ) = (2 / (2 : ℝ) ^ θ) *
                (C * ‖hkLowerOrderLeL Ω j (m' + 1) hjm f‖ ^ (1 - θ) * ‖f‖ ^ θ) by ring]
          exact le_mul_of_one_le_left (by positivity) ((one_le_div
            (Real.rpow_pos_of_pos two_pos θ)).mpr
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ_lt.le))
        have hhalf_le : C * ‖hkLowerOrderLeL Ω j (m' + 1) hjm f‖ ^ (1 - θ) * ‖f‖ ^ θ ≤
            K * ‖hkLowerOrderLeL Ω j (m' + 1) hjm f‖ + ‖f‖ / 2 :=
          hscale.trans (hyoung.trans (add_le_add
            (mul_le_of_le_one_left (by positivity) (by linarith))
            (mul_le_of_le_one_left (by positivity) hθ_lt.le)))
        have hsp := hnorm_split f; dsimp only [θ] at hhalf_le
        nlinarith [le_max_left (2 * K) 2, le_max_right (2 * K) 2,
          norm_nonneg (hkLowerOrderLeL Ω j (m' + 1) hjm f),
          norm_nonneg (hkIterDerivL Ω (m' + 1) (m' + 1) le_rfl f)]

/-- **Top-derivative norm equivalence on `(a, b)` relative to `L²`**: for every `m : ℕ` and
`a < b`, there exists `c > 0` such that
`‖f‖_{H^m} ≤ c * (‖f‖_{L²} + ‖∂_x^m f‖_{L²})` for all `f ∈ H^m((a, b); ℂ)`. -/
theorem exists_norm_hkOpen1D_le_value_add_topDeriv {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (intervalOpens a b) m,
      ‖f‖ ≤ c * (‖hkValueL (intervalOpens a b) m f‖ +
        ‖hkIterDerivL (intervalOpens a b) m m le_rfl f‖) := by
  obtain ⟨c, hc, hbd⟩ := exists_norm_hkOpen1D_le_lower_add_topDeriv hab (Nat.zero_le m)
  exact ⟨c, hc, fun f ↦ by simpa only [norm_hkLowerOrderLeL_zero] using hbd f⟩

end TopDerivativeEquivalence

/-! ### 5. Scaling-Sharpness and Non-Vacuity Benchmarks -/

section SharpnessBenchmarks

private lemma eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero hy h.le)
    (le_of_pow_le_pow_left₀ two_ne_zero hx h.ge)

private def wkpConstWithGrad {Ω : Opens ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict Ω)]
    (c : ℝ) : (k : ℕ) →
      { u : Wkp (volume : Measure ℝ) Ω 2 (k + 1) //
        Wkp.value (k + 1) u = Lp.const 2 ((volume : Measure ℝ).restrict Ω) c ∧
        Wkp.iteratedGradient k u = 0 ∧
        ‖u‖ = ‖Lp.const 2 ((volume : Measure ℝ).restrict Ω) c‖ }
  | 0 => ⟨W1p.const c, (Wkp.value_one _).trans (W1p.value_const c),
      (Wkp.iteratedGradient_zero _).trans (W1p.gradient_const c), eq_of_sq_eq (norm_nonneg _)
        (norm_nonneg _) (show ‖(W1p.const c : W1p (volume : Measure ℝ) Ω 2)‖ ^ 2 =
          ‖Lp.const 2 ((volume : Measure ℝ).restrict Ω) c‖ ^ 2 by
          rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, W1p.value_const,
            W1p.gradient_const]; simp)⟩
  | k + 1 =>
    let p := wkpConstWithGrad (Ω := Ω) c k
    let u := Wkp.mk k p.val 0 (by
      rw [p.property.2.1]; exact (TauCeti.hasWeakFDerivOn_zero.congr_ae
        (Lp.coeFn_zero _ 2 _).symm).congr_ae_deriv (Lp.coeFn_zero _ 2 _).symm)
    ⟨u, (Wkp.value_mk k p.val 0 _).trans p.property.1, Wkp.iteratedGradient_mk k p.val 0 _, by
      rw [← p.property.2.2]; exact eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) (by
        rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u,
          Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk]; simp)⟩

private def wkpConst {Ω : Opens ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict Ω)]
    (c : ℝ) : (k : ℕ) → Wkp (volume : Measure ℝ) Ω 2 k
  | 0 => Lp.const 2 ((volume : Measure ℝ).restrict Ω) c
  | k + 1 => (wkpConstWithGrad (Ω := Ω) c k).val

private lemma value_wkpConst {Ω : Opens ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict Ω)]
    (c : ℝ) : ∀ k : ℕ, Wkp.value k (wkpConst (Ω := Ω) c k) =
      Lp.const 2 ((volume : Measure ℝ).restrict Ω) c
  | 0 => Wkp.value_zero _
  | k + 1 => (wkpConstWithGrad (Ω := Ω) c k).property.1

private lemma norm_wkpConst {Ω : Opens ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict Ω)]
    (c : ℝ) : ∀ k : ℕ, ‖wkpConst (Ω := Ω) c k‖ = ‖Lp.const 2 ((volume : Measure ℝ).restrict Ω) c‖
  | 0 => rfl
  | k + 1 => (wkpConstWithGrad (Ω := Ω) c k).property.2.2

private lemma wkpValue_zero {Ω : Opens ℝ} (k : ℕ) :
    Wkp.value k (0 : Wkp (volume : Measure ℝ) Ω 2 k) = 0 := by rw [← Wkp.valueL_apply, map_zero]

private lemma norm_const_one_hkOpen1D {a b : ℝ} (hab : a < b) (k : ℕ)
    [IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b))] :
    ‖(⟨wkpConst (Ω := intervalOpens a b) 1 k, 0⟩ : HkOpen1D (intervalOpens a b) k)‖ =
        Real.sqrt (b - a) ∧
      ‖hkValueL (intervalOpens a b) k
          (⟨wkpConst (Ω := intervalOpens a b) 1 k, 0⟩ : HkOpen1D (intervalOpens a b) k)‖ =
        Real.sqrt (b - a) := by
  let Ω := intervalOpens a b
  have hL2 : ‖Lp.const (2 : ENNReal) ((volume : Measure ℝ).restrict (Ω : Set ℝ)) (1 : ℝ)‖ =
      Real.sqrt (b - a) := by
    rw [Lp.norm_const' (p := 2) (μ := (volume : Measure ℝ).restrict (Ω : Set ℝ)) (c := (1 : ℝ))
        (by norm_num) (by norm_num), norm_one, one_mul, Measure.real_def,
      Measure.restrict_apply_univ, coe_intervalOpens, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hab).le, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  exact ⟨eq_of_sq_eq (norm_nonneg _) (Real.sqrt_nonneg _) (by
      rw [HkOpen1D.norm_sq_eq, norm_zero, zero_pow two_ne_zero, add_zero, norm_wkpConst, hL2]),
    eq_of_sq_eq (norm_nonneg _) (Real.sqrt_nonneg _) (by
      rw [norm_sq_hkValueL, wkpValue_zero, norm_zero, zero_pow two_ne_zero, add_zero,
        value_wkpConst, hL2])⟩

/-- **Length-scaling sharpness of 1D Gagliardo--Nirenberg**: testing on the constant function `1`
on `(a, b)` shows that any valid Gagliardo--Nirenberg constant `c` must satisfy
`(b - a)^(-1/2) ≤ c`. -/
theorem rpow_neg_half_le_of_gagliardo_bound {a b c : ℝ} (hab : a < b)
    (hbd : ∀ f : HkOpen1D (intervalOpens a b) 1,
      ‖hkRepL hab le_rfl f‖ ≤
        c * ‖hkValueL (intervalOpens a b) 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ)) :
    (b - a) ^ (-1 / 2 : ℝ) ≤ c := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  let Ω := intervalOpens a b; let f : HkOpen1D Ω 1 := ⟨wkpConst (Ω := Ω) 1 1, 0⟩
  have ⟨hnorm, hval⟩ := norm_const_one_hkOpen1D hab 1
  have hrep : hkRepL hab le_rfl f = ContinuousMap.const _ (1 : ℂ) :=
    (hkRepL_eq_iff hab le_rfl f _).2 <| by
      filter_upwards [hkValueL_apply_ae Ω 1 f,
        Lp.coeFn_const 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ)) (1 : ℝ),
        Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict (Ω : Set ℝ))] with x hx h1 h0
      rw [hx, show f.re = wkpConst (Ω := Ω) 1 1 from rfl, show f.im = 0 from rfl,
        value_wkpConst, wkpValue_zero, h1, h0]; simp
  have h1 : ‖hkRepL hab le_rfl f‖ = 1 := hrep ▸ le_antisymm
    ((ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp) (by
      simpa using ContinuousMap.norm_coe_le_norm (ContinuousMap.const (Set.Icc a b) (1 : ℂ))
        ⟨a, Set.left_mem_Icc.mpr hab.le⟩)
  have hspec := hbd f; have hlen : 0 < b - a := sub_pos.mpr hab
  rw [h1, hnorm, hval, mul_assoc, ← Real.rpow_add (Real.sqrt_pos.mpr hlen),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, Real.sqrt_eq_rpow] at hspec
  exact (show (b - a) ^ (-1 / 2 : ℝ) = 1 / (b - a) ^ (1 / 2 : ℝ) by
    rw [one_div, ← Real.rpow_neg hlen.le]; congr 1; ring).trans_le
    ((div_le_iff₀ (Real.rpow_pos_of_pos hlen (1 / 2 : ℝ))).mpr hspec)

/-- **Lower bound on Sobolev interpolation constants**: testing on the constant function `1` on
`(a, b)` shows that every valid interpolation constant satisfies `1 ≤ c`. -/
theorem one_le_of_interpolation_bound {a b c : ℝ} (hab : a < b) {j k m : ℕ}
    (hjk : j < k) (hkm : k < m)
    (hbd : ∀ f : HkOpen1D (intervalOpens a b) m,
      ‖hkLowerOrderLeL (intervalOpens a b) k m hkm.le f‖ ≤
        c * ‖hkLowerOrderLeL (intervalOpens a b) j m (hjk.trans hkm).le f‖ ^
            (1 - ((k - j : ℝ) / (m - j : ℝ))) *
          ‖f‖ ^ ((k - j : ℝ) / (m - j : ℝ))) :
    1 ≤ c := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  let Ω := intervalOpens a b; let f : HkOpen1D Ω m := ⟨wkpConst (Ω := Ω) 1 m, 0⟩
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hlow : ∀ (r : ℕ) (hrm : r ≤ m),
      hkLowerOrderLeL Ω r m hrm f = ⟨wkpConst (Ω := Ω) 1 r, 0⟩ := fun r hrm ↦ by
    apply hkValueL_injective Ω r; rw [hkValueL_hkLowerOrderLeL]; apply Lp.ext
    filter_upwards [hkValueL_apply_ae Ω m f,
      hkValueL_apply_ae Ω r ⟨wkpConst (Ω := Ω) 1 r, 0⟩] with x hx1 hx2
    rw [hx1, hx2]; change (Wkp.value m _ x : ℂ) + Complex.I * (Wkp.value m 0 x : ℂ) =
      (Wkp.value r _ x : ℂ) + Complex.I * (Wkp.value r 0 x : ℂ)
    rw [value_wkpConst, value_wkpConst, wkpValue_zero, wkpValue_zero]
  have hspec := hbd f
  rw [hlow k hkm.le, hlow j (hjk.trans hkm).le, (norm_const_one_hkOpen1D hab k).1,
    (norm_const_one_hkOpen1D hab j).1, (norm_const_one_hkOpen1D hab m).1, mul_assoc,
    ← Real.rpow_add (Real.sqrt_pos.mpr hlen),
    show 1 - (k - j : ℝ) / (m - j : ℝ) + (k - j : ℝ) / (m - j : ℝ) = 1 by ring,
    Real.rpow_one] at hspec
  nlinarith [Real.sqrt_pos.mpr hlen]

/-- Concrete non-vacuity check on `(0, 1)`: `hkGagliardoConst 0 1 = √3`. -/
theorem hkGagliardoConst_zero_one : hkGagliardoConst 0 1 = Real.sqrt 3 := by
  rw [hkGagliardoConst_def]; norm_num

end SharpnessBenchmarks

end Sobolev

end
