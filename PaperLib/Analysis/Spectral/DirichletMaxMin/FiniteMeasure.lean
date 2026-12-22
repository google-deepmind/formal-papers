/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Order.Northcott.Enumeration

/-!
# Finite-Measure Compactness and Discrete Variational Spectrum on `W^{1,2}_0(Ω)`

Rellich–Kondrachov compactness, Poincaré inequalities, Laplacian coercivity, and Courant–Fischer
max-min spectral theory on arbitrary nonempty open sets `Ω ⊆ ℝ^d` (`d ≥ 1`) of finite Lebesgue
measure, with no boundedness or boundary regularity assumptions on `Ω`.

## Main declarations

* `TauCeti.W1p0.isCompactOperator_valueL_of_measure_ne_top`: Rellich–Kondrachov compactness of
  `W^{1,p}_0(Ω) → L^p(Ω, μ)` (`1 ≤ p < ∞`) whenever `μ(Ω) < ∞`.
* `TauCeti.W1p0.not_isCompactOperator_valueL_top`: sharpness witness showing non-compactness of
  `W^{1,p}_0(E) → L^p(E, μ)` (`1 ≤ p < ∞`) on a nontrivial space `E`.
* `TauCeti.PDE.norm_value_le_mul_norm_gradient_of_measure_ne_top`,
  `TauCeti.PDE.exists_isCoercive_laplacian_of_measure_ne_top`: explicit finite-measure `L²`
  Poincaré inequality `‖u‖_{L²(Ω)} ≤ |B(0,1)|^{-1/d} |Ω|^{1/d} ‖∇u‖_{L²(Ω)}` and coercivity of the
  Dirichlet Laplacian energy form on `W^{1,2}_0(Ω)`.
* `TauCeti.PDE.exists_hilbertBasis_dirichletVariationalEigenvalue`: orthonormal `L²(Ω)` eigenbasis
  realizing the variational max-min sequence `dirichletVariationalEigenvalue Ω (j + 1)` and
  exhausting the weak Dirichlet spectrum of `-Δ` on any nonempty finite-measure open set `Ω`.
* `TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_measure_ne_top`,
  `TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_atTop_of_measure_ne_top`,
  `TauCeti.PDE.isDirichletEigenvalue_dirichletVariationalEigenvalue_of_measure_ne_top`:
  positivity, divergence to `+∞`, and weak-eigenvalue realization for all `k ≥ 1`.
* `TauCeti.PDE.unboundedShrinkingBallsDomain`,
  `TauCeti.PDE.unboundedShrinkingBallsDomain_nonempty`,
  `TauCeti.PDE.volume_unboundedShrinkingBallsDomain_pos`,
  `TauCeti.PDE.volume_unboundedShrinkingBallsDomain_lt_top`,
  `TauCeti.PDE.not_isBounded_unboundedShrinkingBallsDomain`: explicit unbounded open subset of
  `ℝ^d` (`d ≥ 1`) of positive finite Lebesgue measure.

## References

* Yifan Wang, Hehu Xie, *Improved leading coefficient in the individual Berezin-Li-Yau bound via
  energy orthogonality*, arXiv:2609.23923 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Finite-Measure Rellich–Kondrachov Compactness and Whole-Space Sharpness -/

section RellichKondrachovFiniteMeasure

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
private theorem restrict_coe_top_eq (nu : Measure E) :
    nu.restrict ((⊤ : Opens E) : Set E) = nu := by
  rw [Opens.coe_top, Measure.restrict_univ]

private def W1p0.valueExtendByZeroFiniteL : W1p0 mu Omega p →L[ℝ] Lp ℝ p mu :=
  (castLpₗᵢ (𝕜 := ℝ) (restrict_coe_top_eq mu)).toLinearIsometry.toContinuousLinearMap.comp <|
    (W1p0.valueL (Omega := ⊤)).comp (W1p0.extendByZeroL le_top)

private theorem W1p0.valueExtendByZeroFiniteL_apply (u : W1p0 mu Omega p) :
    W1p0.valueExtendByZeroFiniteL u =
      castLpₗᵢ (𝕜 := ℝ) (restrict_coe_top_eq mu)
        (W1p0.valueL (W1p0.extendByZeroL le_top u)) :=
  rfl

private theorem W1p0.norm_valueExtendByZeroFiniteL_le (u : W1p0 mu Omega p) :
    ‖W1p0.valueExtendByZeroFiniteL u‖ ≤ ‖u‖ := by
  calc
    ‖W1p0.valueExtendByZeroFiniteL u‖
        = ‖W1p.value (W1p0.extendByZeroL le_top u : W1p mu (⊤ : Opens E) p)‖ := by
      rw [W1p0.valueExtendByZeroFiniteL_apply, LinearIsometryEquiv.norm_map, W1p0.valueL_apply]
    _ ≤ ‖W1p0.extendByZeroL le_top u‖ := W1p.norm_value_le _
    _ = ‖u‖ := W1p0.norm_extendByZeroL le_top u

private theorem W1p0.coeFn_valueExtendByZeroFiniteL_eq_value (u : W1p0 mu Omega p) :
    (W1p0.valueExtendByZeroFiniteL u : E → ℝ) =
      (W1p.value (W1p0.extendByZeroL le_top u : W1p mu (⊤ : Opens E) p) : E → ℝ) :=
  funext fun _ ↦ by
    rw [W1p0.valueExtendByZeroFiniteL_apply, coeFn_castLpₗᵢ, W1p0.valueL_apply]

private theorem W1p0.isCompactOperator_valueExtendByZeroFiniteL (hp : p ≠ ∞)
    (hOmega : mu (Omega : Set E) ≠ ∞) :
    IsCompactOperator
      (W1p0.valueExtendByZeroFiniteL (mu := mu) (Omega := Omega) (p := p)).toLinearMap := by
  let T : W1p0 mu Omega p →L[ℝ] Lp ℝ p mu :=
    W1p0.valueExtendByZeroFiniteL (mu := mu) (Omega := Omega) (p := p)
  let S : Set (Lp ℝ p mu) := T '' ball (0 : W1p0 mu Omega p) 1
  have hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_ball, dist_zero_right] at hu
    rw [← MeasureTheory.Lp.eNorm_def]
    calc
      ‖W1p0.valueExtendByZeroFiniteL u‖ₑ ≤ ‖(1 : ℝ)‖ₑ := eNorm_le_iff_norm_le.2
        ((W1p0.norm_valueExtendByZeroFiniteL_le (mu := mu) (Omega := Omega) (p := p) u).trans
          (by simpa using hu.le))
      _ = 1 := by simp
  have htrans : ∀ epsilon : ENNReal, 0 < epsilon → ∃ delta > 0, ∀ f ∈ S, ∀ h : E,
      ‖h‖ < delta → eLpNorm (fun x ↦ f (x + h) - f x) p mu ≤ epsilon := by
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hbound⟩ :=
      W1p0.exists_pos_forall_eLpNorm_value_extendByZeroL_comp_add_sub_le_of_norm_le
        (S := ball (0 : W1p0 mu Omega p) 1) (C := 1)
        (fun u hu ↦ (mem_ball_zero_iff.1 hu).le) hepsilon
    refine ⟨delta, hdelta, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ h hh
    rw [W1p0.coeFn_valueExtendByZeroFiniteL_eq_value]
    exact hbound u hu h hh
  have htight : UnifTight (fun i : S ↦ ⇑(i : Lp ℝ p mu)) p mu := by
    refine (unifTight_iff_real _ _ _).2 fun _ _ ↦ ⟨(Omega : Set E), hOmega, fun i ↦ ?_⟩
    obtain ⟨u, _, hu⟩ := i.property
    have hae : (Omega : Set E)ᶜ.indicator ⇑(i : Lp ℝ p mu) =ᵐ[mu] 0 := by
      have hi : (i : Lp ℝ p mu) = T u := hu.symm
      rw [hi, W1p0.coeFn_valueExtendByZeroFiniteL_eq_value]
      filter_upwards [W1p0.value_extendByZeroL_ae_eq_zero_compl u] with x hx
      by_cases hxO : x ∈ (Omega : Set E)ᶜ
      · rw [Set.indicator_of_mem hxO, Pi.zero_apply, hx hxO]
      · rw [Set.indicator_of_notMem hxO, Pi.zero_apply]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact zero_le
  have hcompact : IsCompact (closure S) :=
    isCompact_closure_of_comp_add_sub_of_unifTight hp ENNReal.one_ne_top hbdd htrans htight
  apply (isCompactOperator_iff_isCompact_closure_image_ball T.toLinearMap one_pos).2
  rw [ContinuousLinearMap.coe_coe T]
  simpa only [S] using hcompact

/-- **Finite-measure Rellich–Kondrachov compactness on `W^{1,p}_0(Ω)`.** For `1 ≤ p < ∞` and any
open subset `Ω` of finite Haar measure `μ(Ω) < ∞` in a finite-dimensional real inner-product
space `E`, the canonical value map `W^{1,p}_0(Ω) → L^p(Ω, μ)` is a compact linear operator. -/
theorem W1p0.isCompactOperator_valueL_of_measure_ne_top (hp : p ≠ ∞)
    (hOmega : mu (Omega : Set E) ≠ ∞) :
    IsCompactOperator (W1p0.valueL (mu := mu) (Omega := Omega) (p := p)) := by
  let T : W1p0 mu Omega p →L[ℝ] Lp ℝ p mu :=
    W1p0.valueExtendByZeroFiniteL (mu := mu) (Omega := Omega) (p := p)
  have hT : IsCompactOperator T.toLinearMap :=
    W1p0.isCompactOperator_valueExtendByZeroFiniteL hp hOmega
  have hrestrict :
      (LpToLpRestrictCLM E ℝ ℝ mu p (Omega : Set E)).comp T = W1p0.valueL := by
    dsimp only [T]
    ext u
    have hvalue : (W1p0.valueExtendByZeroFiniteL u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)]
        (W1p0.valueL u : E → ℝ) := by
      rw [W1p0.coeFn_valueExtendByZeroFiniteL_eq_value, W1p0.value_extendByZeroL, W1p0.valueL_apply]
      exact coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.2 (le_top : Omega ≤ ⊤)) (W1p.value (u : W1p mu Omega p))
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Omega : Set E) (T u), hvalue] with x hx hvaluex
    rw [ContinuousLinearMap.comp_apply, hx]
    exact hvaluex
  rw [← hrestrict]
  exact hT.clm_comp (LpToLpRestrictCLM E ℝ ℝ mu p (Omega : Set E))

/-- **Sharpness on the whole space**: on any nontrivial finite-dimensional real inner-product
space `E` equipped with an additive Haar measure `μ` and `1 ≤ p < ∞`, the canonical value map
`W^{1,p}_0(E) → L^p(E, μ)` is not a compact operator. -/
theorem W1p0.not_isCompactOperator_valueL_top [Nontrivial E] (hp : p ≠ ∞) :
    ¬ IsCompactOperator (W1p0.valueL (mu := mu) (Omega := (⊤ : Opens E)) (p := p)) := by
  intro hcomp
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  let bump₀ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  let φ₀ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨bump₀, bump₀.contDiff, bump₀.hasCompactSupport, subset_univ _⟩
  let shift : ℕ → E := fun n ↦ (3 * (n : ℝ)) • e₀
  have htop (n : ℕ) : MapsTo (· + shift n) (⊤ : Opens E) (⊤ : Opens E) := fun _ _ ↦ mem_univ _
  let φ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun n ↦ translateTestFunction (htop n) φ₀
  let u : ℕ → W1p0 mu (⊤ : Opens E) p := fun n ↦
    ⟨W1p.ofTestFunctionₗ mu (⊤ : Opens E) p (φ n), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ n)⟩
  set ν : Measure E := mu.restrict ((⊤ : Opens E) : Set E)
  have hν : ν = mu := restrict_coe_top_eq mu
  have hval_ae (n : ℕ) : ⇑(W1p0.valueL (u n)) =ᵐ[ν] fun x ↦ (φ₀ : E → ℝ) (x - shift n) := by
    rw [W1p0.valueL_apply]
    exact (testFunctionLp_apply_ae (mu := mu) p (φ n)).mono fun x hx ↦ by
      simpa only [u, W1p.value_ofTestFunctionₗ, φ, translateTestFunction_apply] using hx
  have hval_enorm (n : ℕ) : ‖W1p.value (u n : W1p mu (⊤ : Opens E) p)‖ₑ =
      eLpNorm (φ₀ : E → ℝ) p mu := by
    rw [← W1p0.valueL_apply, MeasureTheory.Lp.eNorm_def, eLpNorm_congr_ae (hval_ae n), hν]
    simpa only [sub_eq_add_neg, Function.comp_def] using eLpNorm_comp_measurePreserving
      φ₀.contDiff.continuous.aestronglyMeasurable (measurePreserving_add_right mu (-shift n))
  have hgrad_enorm (n : ℕ) : ‖W1p.gradient (u n : W1p mu (⊤ : Opens E) p)‖ₑ =
      eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu := by
    rw [W1p.gradient_ofTestFunctionₗ, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
    have hfd : fderiv ℝ (φ n : E → ℝ) = fun x ↦ fderiv ℝ (φ₀ : E → ℝ) (x + -shift n) := by
      ext1 x
      simpa only [φ, sub_eq_add_neg] using fderiv_translateTestFunction (htop n) φ₀ x
    rw [hfd]
    simpa only [Function.comp_def] using eLpNorm_comp_measurePreserving
      ((φ₀.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).aestronglyMeasurable
      (measurePreserving_add_right mu (-shift n))
  have hbdd : Bornology.IsBounded (Set.range u) := by
    refine isBounded_iff_forall_norm_le.2 ⟨(eLpNorm (φ₀ : E → ℝ) p mu).toReal +
      (eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      ‖u n‖ = ‖(u n : W1p mu (⊤ : Opens E) p)‖ := rfl
      _ ≤ ‖W1p.value (u n : W1p mu (⊤ : Opens E) p)‖ +
            ‖W1p.gradient (u n : W1p mu (⊤ : Opens E) p)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ = (eLpNorm (φ₀ : E → ℝ) p mu).toReal +
            (eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu).toReal := by
          rw [← toReal_eNorm, ← toReal_eNorm, hval_enorm n, hgrad_enorm n]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hφ₀_pos : 0 < (eLpNorm (φ₀ : E → ℝ) p mu).toReal := by
    have hfin : eLpNorm (φ₀ : E → ℝ) p mu ≠ ∞ := by
      rw [← hval_enorm 0]
      exact eNorm_ne_top
    refine ENNReal.toReal_pos ?_ hfin
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp φ₀.contDiff.continuous.aestronglyMeasurable]
    have hball_rpow_pos : (0 : ℝ≥0∞) < mu (ball (0 : E) (1 / 2)) ^ (1 / p.toReal) :=
      ENNReal.rpow_pos (measure_ball_pos mu 0 (by positivity)) measure_ball_lt_top.ne
    refine (hball_rpow_pos.trans_le (ENNReal.rpow_le_rpow ?_ (by positivity))).ne'
    calc
      mu (ball (0 : E) (1 / 2)) = ∫⁻ _ in ball (0 : E) (1 / 2), (1 : ℝ≥0∞) ∂mu := by simp
      _ ≤ ∫⁻ x in ball (0 : E) (1 / 2), ‖(φ₀ : E → ℝ) x‖ₑ ^ p.toReal ∂mu := by
          refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
          have h1 : (φ₀ : E → ℝ) x = 1 :=
            bump₀.one_of_mem_closedBall (ball_subset_closedBall hx)
          simp [h1]
      _ ≤ ∫⁻ x, ‖(φ₀ : E → ℝ) x‖ₑ ^ p.toReal ∂mu := setLIntegral_le_lintegral _ _
  have hsep {m n : ℕ} (hmn : m ≠ n) :
      (eLpNorm (φ₀ : E → ℝ) p mu).toReal ≤
        dist (W1p0.valueL (u m)) (W1p0.valueL (u n)) := by
    rw [dist_eq_norm, ← toReal_eNorm, MeasureTheory.Lp.eNorm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne ?_
    rw [← hval_enorm m, MeasureTheory.Lp.eNorm_def, ← W1p0.valueL_apply]
    have hsub_ae : ⇑(W1p0.valueL (u m) - W1p0.valueL (u n)) =ᵐ[ν]
        fun x ↦ (φ₀ : E → ℝ) (x - shift m) - (φ₀ : E → ℝ) (x - shift n) := by
      filter_upwards [Lp.coeFn_sub (W1p0.valueL (u m)) (W1p0.valueL (u n)),
        hval_ae m, hval_ae n] with x hx hm hn
      rw [hx, Pi.sub_apply, hm, hn]
    rw [eLpNorm_congr_ae (hval_ae m), eLpNorm_congr_ae hsub_ae]
    refine eLpNorm_mono_eNorm
      ((φ₀.contDiff.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      fun x ↦ ?_
    rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hxm : x - shift m ∈ closedBall (0 : E) 1
    · have hxn : x - shift n ∉ tsupport (bump₀ : E → ℝ) := by
        rw [bump₀.tsupport_eq]
        intro hxn
        have hdist : ‖shift m - shift n‖ ≤ 2 := by
          calc
            ‖shift m - shift n‖ = ‖(x - shift n) - (x - shift m)‖ := by congr 1; abel
            _ ≤ ‖x - shift n‖ + ‖x - shift m‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.1 hxn)
                  (mem_closedBall_zero_iff.1 hxm)
            _ = 2 := by norm_num
        have hge : (3 : ℝ) ≤ ‖shift m - shift n‖ := by
          have hdiff : shift m - shift n = (3 * ((m : ℝ) - (n : ℝ))) • e₀ := by
            dsimp only [shift]
            rw [← sub_smul]
            congr 1
            ring
          have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
            exact_mod_cast
              (Int.one_le_abs (sub_ne_zero.2 fun h ↦ hmn (Int.natCast_inj.1 h)) :
                (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)|)
          rw [hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul]
          norm_num at *
          linarith
        linarith
      have hzn : (φ₀ : E → ℝ) (x - shift n) = 0 := image_eq_zero_of_notMem_tsupport hxn
      rw [hzn, sub_zero]
    · have hzm : (φ₀ : E → ℝ) (x - shift m) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hxm (bump₀.tsupport_eq.subset h)
      rw [hzm, zero_sub, abs_neg, abs_zero]
      exact abs_nonneg _
  have hcomp_img : IsCompact (closure (W1p0.valueL '' Set.range u)) :=
    (hcomp : IsCompactOperator
      (W1p0.valueL (mu := mu) (Omega := (⊤ : Opens E)) (p := p)).toLinearMap)
      |>.isCompact_closure_image_of_bounded hbdd
  obtain ⟨z, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp_img.tendsto_subseq (x := fun n ↦ W1p0.valueL (u n))
      fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩
  have hdist_lim : Tendsto (fun k ↦ dist (W1p0.valueL (u (ψ (k + 1)))) (W1p0.valueL (u (ψ k))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, dist_self] using
      Filter.Tendsto.dist (hψ_lim.comp (tendsto_add_atTop_nat 1)) hψ_lim
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hdist_lim).2 _ hφ₀_pos).exists
  exact hk.not_ge (hsep (hψ_mono (Nat.lt_succ_self k)).ne')

end RellichKondrachovFiniteMeasure

namespace PDE

/-! ### Finite-Measure Poincaré Inequality and Coercivity of `-Δ` -/

section PoincareAndCoercivity

variable {d : ℕ} [NeZero d] {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Finite-measure `L²` Poincaré inequality on `W^{1,2}_0(Ω)`.** For any `d ≥ 1` and any open
set `Ω ⊆ ℝ^d` of finite Lebesgue measure, every `u ∈ W^{1,2}_0(Ω)` satisfies
`‖u‖_{L²(Ω)} ≤ |B(0, 1)|^{-1/d} |Ω|^{1/d} ‖∇u‖_{L²(Ω)}`. -/
theorem norm_value_le_mul_norm_gradient_of_measure_ne_top
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    (u : W1p0 volume Omega 2) :
    ‖W1p.value (u : W1p volume Omega 2)‖ ≤
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) *
        (volume.real (Omega : Set (EuclideanSpace ℝ (Fin d)))) ^ ((d : ℝ)⁻¹) *
        ‖W1p.gradient (u : W1p volume Omega 2)‖ := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hd_rank]; exact hd_pos)
  have hsob := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
    (mu := volume) (Omega := Omega) (p := 2) hfin (q := 2) le_rfl
    (δ := 0) (by simp) (by rw [hd_rank]; positivity) u.property
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hconst : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)⁻¹ *
      ω ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)⁻¹) *
      ((1 - (0 : ℝ)) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)⁻¹ - 0)) ^
        (1 - (0 : ℝ)) = ω ^ (-(d : ℝ)⁻¹) := by
    simp only [hd_rank, sub_zero, Real.rpow_one, one_div, inv_inv]
    field_simp
  rw [hconst, hd_rank, sub_zero] at hsob
  have htop : ENNReal.ofReal (ω ^ (-(d : ℝ)⁻¹)) *
      volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ^ ((d : ℝ)⁻¹) *
      ‖W1p.gradient (u : W1p volume Omega 2)‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin))
      eNorm_ne_top
  have hreal := ENNReal.toReal_mono htop hsob
  have hω_nn : 0 ≤ ω ^ (-(d : ℝ)⁻¹) := Real.rpow_nonneg measureReal_nonneg _
  simpa only [← Lp.norm_def, ENNReal.coe_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofReal hω_nn,
    ← ENNReal.toReal_rpow, Measure.real_def, toReal_eNorm] using hreal

/-- **Coercivity of the Dirichlet Laplacian on a finite-measure open set.** For `d ≥ 1` and any
open set `Ω ⊆ ℝ^d` of finite Lebesgue measure, the energy density of `-Δ` is essentially bounded
on `Ω` and its Dirichlet energy form is coercive on `W^{1,2}_0(Ω)`. -/
theorem exists_isCoercive_laplacian_of_measure_ne_top
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    ∃ hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))),
      IsCoercive (energyFormH1L0 hcoeff) := by
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin d)
    (Omega : Set (EuclideanSpace ℝ (Fin d)))
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  set P : ℝ :=
    (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) *
      (volume.real (Omega : Set (EuclideanSpace ℝ (Fin d)))) ^ ((d : ℝ)⁻¹)
  have hP_nn : 0 ≤ P := mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_nonneg measureReal_nonneg _)
  refine ⟨hcoeff, isCoercive_energyFormH1L0 hcoeff (C := 1 / (P ^ 2 + 1)) (by positivity)
    fun w ↦ ?_⟩
  rw [← dirichletEnergy_eq_energyFormH1, dirichletEnergy_def]
  have hpoinc := norm_value_le_mul_norm_gradient_of_measure_ne_top hfin w
  have hsq : ‖W1p.value (w : W1p volume Omega 2)‖ ^ 2 ≤
      P ^ 2 * ‖W1p.gradient (w : W1p volume Omega 2)‖ ^ 2 := by
    have hmul := mul_le_mul hpoinc hpoinc (norm_nonneg _)
      (mul_nonneg hP_nn (norm_nonneg _))
    linarith [show P * ‖W1p.gradient (w : W1p volume Omega 2)‖ *
        (P * ‖W1p.gradient (w : W1p volume Omega 2)‖) =
        P ^ 2 * ‖W1p.gradient (w : W1p volume Omega 2)‖ ^ 2 by ring,
      show ‖W1p.value (w : W1p volume Omega 2)‖ * ‖W1p.value (w : W1p volume Omega 2)‖ =
        ‖W1p.value (w : W1p volume Omega 2)‖ ^ 2 by ring]
  have hnorm : ‖w‖ ^ 2 = ‖W1p.value (w : W1p volume Omega 2)‖ ^ 2 +
      ‖W1p.gradient (w : W1p volume Omega 2)‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : W1p volume Omega 2)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

end PoincareAndCoercivity

/-! ### Discrete Variational Spectrum and Orthonormal Eigenbasis on Finite-Measure Open Sets -/

section EigenSpanBound

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private theorem norm_sq_linearMap_sum {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (L : V →ₗ[ℝ] H) (Φ : Fin N → V) (c : Fin N → ℝ) :
    ‖L (∑ i, c i • Φ i)‖ ^ 2 = ∑ i, ∑ k, c i * c k * ⟪L (Φ i), L (Φ k)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, real_inner_smul_right]; ring

private theorem rayleigh_le_on_eigenSpan
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {lam : ℕ → ℝ} {φ : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone lam)
    (hval : ∀ j, W1p.value (φ j : W1p volume Omega 2) = basis j)
    (heq : ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      dirichletBilin (φ j) v = lam j * dirichletL2Inner (φ j) v)
    (j : ℕ) :
    LinearIndependent ℝ (fun i : Fin (j + 1) ↦ φ i.val) ∧
      ∀ u ∈ Submodule.span ℝ (Set.range (fun i : Fin (j + 1) ↦ φ i.val)),
        u ≠ 0 → dirichletRayleighQuotient u ≤ lam j := by
  let Φ : Fin (j + 1) → W1p0 volume Omega 2 := fun i ↦ φ i.val
  have horth (i k : Fin (j + 1)) :
      dirichletL2Inner (Φ i) (Φ k) = if i = k then 1 else 0 := by
    rw [dirichletL2Inner_def, hval i.val, hval k.val]
    split_ifs with hik
    · subst hik
      rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 i.val, one_pow]
    · exact basis.orthonormal.2 (Fin.val_ne_of_ne hik)
  have hli : LinearIndependent ℝ Φ :=
    linearIndependent_of_almostOrthonormalL2 (ε₀ := 0) le_rfl (by simp) fun i k ↦ by
      rw [horth i k, sub_self, abs_zero]
  refine ⟨hli, fun u huL hu0 ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huL
  have hL2 : dirichletL2NormSq (∑ i, c i • Φ i) = ∑ i : Fin (j + 1), c i ^ 2 := by
    have hexp : dirichletL2NormSq (∑ i, c i • Φ i) =
        ∑ i, ∑ k, c i * c k * dirichletL2Inner (Φ i) (Φ k) := by
      simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply, ← dirichletL2NormSq_def,
        ← dirichletL2Inner_def] using
        norm_sq_linearMap_sum
          (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap Φ c
    rw [hexp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [horth i k]; simp [hki.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim), horth i i]
    simp
    ring
  have hEn : dirichletEnergy (∑ i, c i • Φ i) = ∑ i : Fin (j + 1), lam i.val * c i ^ 2 := by
    have hexp : dirichletEnergy (∑ i, c i • Φ i) =
        ∑ i, ∑ k, c i * c k * dirichletBilin (Φ i) (Φ k) := by
      simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
        Submodule.coe_subtype, ← dirichletEnergy_def, ← dirichletBilin_def] using
        norm_sq_linearMap_sum
          ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
            (w1p0Submodule volume Omega 2).toSubmodule.subtype) Φ c
    rw [hexp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun k _ hki ↦ by rw [heq i.val (Φ k), horth i k]; simp [hki.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim), heq i.val (Φ i), horth i i]
    simp
    ring
  rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hu0),
    hEn, hL2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hmono (Nat.lt_succ_iff.1 i.isLt)) (sq_nonneg _)

end EigenSpanBound

section AbstractBesselParseval

private theorem hasSum_inner_sq_hilbertBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) (f : H) :
    HasSum (fun m ↦ ⟪b m, f⟫_ℝ ^ 2) (‖f‖ ^ 2) := by
  have h1 := (b.hasSum_repr f).mapL (innerSL ℝ f)
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h1
  refine h1.congr_fun fun m ↦ ?_
  simp only [innerSL_apply_apply, real_inner_smul_right,
    HilbertBasis.repr_apply_apply, real_inner_comm f (b m), sq]

private theorem bessel_parseval_lower_bound {V H₁ H₂ : Type*}
    [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (b : HilbertBasis ℕ ℝ H₁) (lam : ℕ → ℝ) (φ : ℕ → V)
    (Vmap : V →ₗ[ℝ] H₁) (Gmap : V →ₗ[ℝ] H₂)
    (hmono : Monotone lam)
    (hval : ∀ m, Vmap (φ m) = b m)
    (heq : ∀ (m : ℕ) (v : V), ⟪Gmap (φ m), Gmap v⟫_ℝ = lam m * ⟪Vmap (φ m), Vmap v⟫_ℝ)
    (j : ℕ) (u : V)
    (horth : ∀ m : Fin j, ⟪b m.val, Vmap u⟫_ℝ = 0) :
    lam j * ‖Vmap u‖ ^ 2 ≤ ‖Gmap u‖ ^ 2 := by
  let c : ℕ → ℝ := fun m ↦ ⟪b m, Vmap u⟫_ℝ
  have horth_φ (m n : ℕ) : ⟪Vmap (φ m), Vmap (φ n)⟫_ℝ = if m = n then 1 else 0 := by
    rw [hval m, hval n]
    split_ifs with hmn
    · subst hmn
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 m, one_pow]
    · exact b.orthonormal.2 hmn
  have hsum_le (s : Finset ℕ) : ∑ m ∈ s, lam j * c m ^ 2 ≤ ‖Gmap u‖ ^ 2 := by
    let w : V := ∑ m ∈ s, c m • φ m
    have hwu : ⟪Gmap w, Gmap u⟫_ℝ = ∑ m ∈ s, lam m * c m ^ 2 := by
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, real_inner_smul_left, heq m u, hval m]
      change c m * (lam m * c m) = lam m * c m ^ 2
      ring
    have hww : ‖Gmap w‖ ^ 2 = ∑ m ∈ s, lam m * c m ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪Gmap w, Gmap w⟫_ℝ = ⟪∑ m ∈ s, Gmap (c m • φ m), Gmap w⟫_ℝ by
          congr 1; exact map_sum Gmap _ _,
        sum_inner]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_smul, real_inner_smul_left, heq m w, map_sum, inner_sum]
      have hvw : ∑ n ∈ s, ⟪Vmap (φ m), Vmap (c n • φ n)⟫_ℝ = c m := by
        rw [Finset.sum_eq_single m
          (fun n _ hnm ↦ by
            rw [map_smul, real_inner_smul_right, horth_φ m n]
            simp [hnm.symm])
          (fun h ↦ (h hm).elim), map_smul, real_inner_smul_right, horth_φ m m]
        simp
      rw [hvw]
      ring
    have hbessel : ∑ m ∈ s, lam m * c m ^ 2 ≤ ‖Gmap u‖ ^ 2 := by
      have hsub := norm_sub_sq_real (Gmap u) (Gmap w)
      rw [real_inner_comm (Gmap w) (Gmap u), hwu, hww] at hsub
      linarith [sq_nonneg ‖Gmap u - Gmap w‖]
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans hbessel
    rcases lt_or_ge m j with hmj | hjm
    · have hcm : c m = 0 := horth ⟨m, hmj⟩
      simp [hcm]
    · exact mul_le_mul_of_nonneg_right (hmono hjm) (sq_nonneg _)
  have hparseval : HasSum (fun m ↦ lam j * c m ^ 2) (lam j * ‖Vmap u‖ ^ 2) := by
    simpa only [smul_eq_mul] using
      (hasSum_inner_sq_hilbertBasis b (Vmap u)).const_smul (lam j)
  exact le_of_tendsto' hparseval hsum_le

end AbstractBesselParseval

section MaxMinIdentification

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private theorem rayleigh_ge_of_ortho_prefix
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {lam : ℕ → ℝ} {φ : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone lam)
    (hval : ∀ j, W1p.value (φ j : W1p volume Omega 2) = basis j)
    (heq : ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      dirichletBilin (φ j) v = lam j * dirichletL2Inner (φ j) v)
    (j : ℕ) {u : W1p0 volume Omega 2} (hu0 : u ≠ 0)
    (horth : ∀ m : Fin j, ⟪basis m.val, W1p.value (u : W1p volume Omega 2)⟫_ℝ = 0) :
    lam j ≤ dirichletRayleighQuotient u := by
  have hmul := bessel_parseval_lower_bound basis lam φ
    (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap
    ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
      (w1p0Submodule volume Omega 2).toSubmodule.subtype)
    hmono
    (fun m ↦ by simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply] using hval m)
    (fun m v ↦ by
      simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
        Submodule.coe_subtype, W1p0.valueL_apply,
        ← dirichletBilin_def, ← dirichletL2Inner_def] using heq m v)
    j u
    (fun m ↦ by simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply] using horth m)
  rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hu0),
    dirichletEnergy_def, dirichletL2NormSq_def]
  simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, W1p0.valueL_apply] using hmul

private theorem dirichletVariationalEigenvalue_eq_of_ordered_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {lam : ℕ → ℝ} {φ : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone lam) (hne_φ : ∀ j, φ j ≠ 0)
    (hval : ∀ j, W1p.value (φ j : W1p volume Omega 2) = basis j)
    (heq : ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      dirichletBilin (φ j) v = lam j * dirichletL2Inner (φ j) v)
    (j : ℕ) :
    dirichletVariationalEigenvalue Omega (j + 1) = lam j := by
  obtain ⟨hli, hspan_le⟩ := rayleigh_le_on_eigenSpan hmono hval heq j
  let Φ : Fin (j + 1) → W1p0 volume Omega 2 := fun i ↦ φ i.val
  let L : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hrank : Module.finrank ℝ L = j + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle : dirichletVariationalEigenvalue Omega (j + 1) ≤ lam j :=
    dirichletVariationalEigenvalue_le_of_finrank (Nat.succ_pos j) hrank hspan_le
  refine le_antisymm hle ?_
  have hbdd : BddAbove {m : ℝ | ∃ (G : W1p0 volume Omega 2 →ₗ[ℝ] (Fin ((j + 1) - 1) → ℝ)),
      (LinearMap.ker G : Set (W1p0 volume Omega 2)).Nontrivial ∧
      subspaceRayleighInf (LinearMap.ker G) = m} := by
    refine ⟨lam j, ?_⟩
    rintro _ ⟨G, _, rfl⟩
    let G' : L →ₗ[ℝ] (Fin j → ℝ) := G.comp L.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker G'
    have hrg : Module.finrank ℝ (LinearMap.range G') ≤ j :=
      (Submodule.finrank_le _).trans_eq (by simp)
    have : Nontrivial (LinearMap.ker G') :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨⟨⟨u, huL⟩, huG⟩, hune⟩ := exists_ne (0 : LinearMap.ker G')
    have hu0 : u ≠ 0 := fun h ↦ hune (Subtype.ext (Subtype.ext h))
    have huF : u ∈ LinearMap.ker G := by simpa [G', LinearMap.mem_ker] using huG
    exact (subspaceRayleighInf_le huF hu0).trans (hspan_le u huL hu0)
  let F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin j → ℝ) :=
    LinearMap.pi fun i : Fin j ↦
      ((innerSL ℝ (basis i.val)).comp
        (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))).toLinearMap
  have hφj_ker : φ j ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    ext i
    simp only [F, LinearMap.pi_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, W1p0.valueL_apply, hval j, Pi.zero_apply]
    exact basis.orthonormal.2 i.isLt.ne
  have hker_nt : (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial :=
    ⟨φ j, hφj_ker, 0, (LinearMap.ker F).zero_mem, hne_φ j⟩
  rw [dirichletVariationalEigenvalue_def]
  refine (le_subspaceRayleighInf hker_nt fun u huF hu0 ↦ ?_).trans
    (le_csSup hbdd ⟨F, hker_nt, rfl⟩)
  refine rayleigh_ge_of_ortho_prefix hmono hval heq j hu0 fun m ↦ ?_
  have hm := congrFun (LinearMap.mem_ker.1 huF) m
  simpa only [F, LinearMap.pi_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p0.valueL_apply, Pi.zero_apply]
    using hm

end MaxMinIdentification

section CoerciveSpectralHelpers

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

private theorem exists_ordered_eigenbasis_abstract
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Bform : V →L[ℝ] V →L[ℝ] ℝ} (hcoercive : IsCoercive Bform)
    {J : V →L[ℝ] H} (hJcomp : IsCompactOperator J) (hJdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ H)
    (hsymm : ∀ u v : V, Bform u v = Bform v u) :
    ∃ (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (φ : ℕ → V),
      (∀ j, 0 < lam j) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ j, φ j ≠ 0) ∧
      (∀ j, J (φ j) = basis j) ∧
      (∀ (j : ℕ) (v : V), Bform (φ j) v = lam j * ⟪J (φ j), J v⟫_ℝ) ∧
      ∀ κ : ℝ, (∃ w : V, w ≠ 0 ∧ ∀ v : V, Bform w v = κ * ⟪J w, J v⟫_ℝ) ↔
        ∃ j, lam j = κ := by
  obtain ⟨s, B, kappa, u, hB, hpos, hune, hvalue, heq, -⟩ :=
    hcoercive.exists_hilbertBasis_forall_apply_eq_smul_inner hJcomp hJdense hsymm
  have hfin_sub (R : ℝ) : {g : s | kappa g ≤ R}.Finite :=
    hcoercive.finite_setOf_le_of_orthonormal hJcomp B.orthonormal hpos (u := u)
      (fun g ↦ by rw [hB]; exact hvalue g) heq R
  have : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis B.toOrthonormalBasis.toBasis)
  obtain ⟨e, he⟩ := exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin_sub
  let basis : HilbertBasis ℕ ℝ H :=
    HilbertBasis.mk (B.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, B.dense_span])
  have hbasis (k : ℕ) : basis k = B (e k) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  have hvalue' (g : s) : J (u g) = B g := by rw [hvalue g, hB]
  have hiff (κ : ℝ) :
      (∃ w : V, w ≠ 0 ∧ ∀ v : V, Bform w v = κ * ⟪J w, J v⟫_ℝ) ↔ ∃ k, kappa (e k) = κ := by
    refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ⟨u (e k), hune (e k), heq (e k)⟩⟩
    by_contra! hne_eig
    have hwJ : J w ≠ 0 := hcoercive.apply_ne_zero_of_forall_apply_eq_smul_inner J hw hweq
    refine hwJ (B.repr.map_eq_zero_iff.1 (lp.ext (funext fun g ↦ ?_)))
    have hg : kappa g ≠ κ := by simpa using hne_eig (e.symm g)
    have h1 := (hweq (u g)).symm.trans ((hsymm w (u g)).trans (heq g w))
    rw [hvalue' g, real_inner_comm (B g) (J w)] at h1
    rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
    exact (mul_eq_mul_right_iff.1 h1.symm).resolve_left hg
  exact ⟨basis, kappa ∘ e, u ∘ e, fun j ↦ hpos (e j), he,
    tendsto_comp_atTop_of_finite_setOf_le hfin_sub e.injective, fun j ↦ hune (e j),
    fun j ↦ (hvalue' (e j)).trans (hbasis j).symm, fun j v ↦ heq (e j) v, hiff⟩

private theorem exists_ordered_eigenbasis_of_measure_ne_top [Nonempty ι]
    (hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hfin : mu (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤
        (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm_form : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2)) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))))
      (lam : ℕ → ℝ) (φ : ℕ → W1p0 mu Omega 2),
      (∀ j, 0 < lam j) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ j, φ j ≠ 0) ∧
      (∀ j, W1p.value (φ j : W1p mu Omega 2) = basis j) ∧
      (∀ (j : ℕ) (v : W1p0 mu Omega 2),
        energyFormH1 a b c (φ j : W1p mu Omega 2) (v : W1p mu Omega 2) =
          lam j * ⟪W1p.value (φ j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      ∀ κ : ℝ, IsDirichletEigenvalue mu Omega a b c κ ↔ ∃ j, lam j = κ := by
  obtain ⟨basis, lam, φ, hpos, hmono, htend, hne_φ, hval, heq, hiff⟩ :=
    exists_ordered_eigenbasis_abstract hcoercive
      (W1p0.isCompactOperator_valueL_of_measure_ne_top (by simp) hfin)
      W1p0.denseRange_valueL_two
      (L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) mu Omega.isOpen hne)
      (energyFormH1L0_comm hcoeff hsymm_form)
  refine ⟨basis, lam, φ, hpos, hmono, htend, hne_φ,
    fun j ↦ by simpa only [W1p0.valueL_apply] using hval j,
    fun j v ↦ by simpa only [energyFormH1L0_apply, W1p0.valueL_apply] using heq j v,
    fun κ ↦ ?_⟩
  rw [isDirichletEigenvalue_iff, ← hiff κ]
  simp only [energyFormH1L0_apply, W1p0.valueL_apply]

end CoerciveSpectralHelpers

section DiscreteVariationalSpectrum

variable {d : ℕ} [NeZero d] {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private theorem exists_hilbertBasis_and_tendsto_dirichletVariationalEigenvalue
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    (∃ (basis : HilbertBasis ℕ ℝ
          (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
        (φ : ℕ → W1p0 volume Omega 2),
        (∀ j, W1p.value (φ j : W1p volume Omega 2) = basis j) ∧
        (∀ (j : ℕ) (v : W1p0 volume Omega 2),
          dirichletBilin (φ j) v =
            dirichletVariationalEigenvalue Omega (j + 1) * dirichletL2Inner (φ j) v) ∧
        (∀ κ : ℝ, IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 κ ↔
          ∃ k ≥ 1, dirichletVariationalEigenvalue Omega k = κ)) ∧
      Tendsto (dirichletVariationalEigenvalue Omega) atTop atTop := by
  have hsymm (u v : W1p0 volume Omega 2) :
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
          (v : W1p volume Omega 2) (u : W1p volume Omega 2) :=
    energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (NeZero.pos d)
  refine (exists_isCoercive_laplacian_of_measure_ne_top hfin).elim fun hcoeff hcoercive ↦ ?_
  refine (exists_ordered_eigenbasis_of_measure_ne_top (mu := volume)
      (a := fun _ ↦ 1) (b := 0) (c := 0) hne hfin hcoeff hcoercive hsymm).elim
    fun basis h ↦ h.elim fun lam h ↦ h.elim fun φ h ↦ ?_
  have hmono := h.2.1
  have htend := h.2.2.1
  have hne_φ := h.2.2.2.1
  have hval := h.2.2.2.2.1
  have heq_form := h.2.2.2.2.2.1
  have hiff := h.2.2.2.2.2.2
  have heq (j : ℕ) (v : W1p0 volume Omega 2) :
      dirichletBilin (φ j) v = lam j * dirichletL2Inner (φ j) v := by
    rw [dirichletBilin_eq_energyFormH1, dirichletL2Inner_def]
    exact heq_form j v
  have hid (j : ℕ) : dirichletVariationalEigenvalue Omega (j + 1) = lam j :=
    dirichletVariationalEigenvalue_eq_of_ordered_eigenbasis hmono hne_φ hval heq j
  refine ⟨⟨basis, φ, hval, fun j v ↦ by rw [hid j]; exact heq j v, fun κ ↦ ?_⟩, ?_⟩
  · rw [hiff κ]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j + 1, Nat.succ_pos j, (hid j).trans hj⟩,
      fun ⟨k, hk, hκ⟩ ↦ ⟨k - 1, ?_⟩⟩
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    rw [← hid (k - 1), hk_eq, hκ]
  · have hfun : (fun j ↦ dirichletVariationalEigenvalue Omega (j + 1)) = lam := funext hid
    exact (tendsto_add_atTop_iff_nat 1).1 (hfun ▸ htend)

/-- **Discrete variational spectrum and orthonormal eigenbasis on finite-measure open sets.**
For `d ≥ 1` and any nonempty open set `Ω ⊆ ℝ^d` of finite Lebesgue measure, there exist an
orthonormal Hilbert basis `basis` of `L²(Ω)` and weak eigenfunctions `φ : ℕ → W^{1,2}_0(Ω)` such
that `W1p.value (φ j) = basis j`, `dirichletBilin (φ j) v = λ_{j+1}(Ω) dirichletL2Inner (φ j) v`
for all `v ∈ W^{1,2}_0(Ω)`, and the weak Dirichlet eigenvalues of `-Δ` on `Ω` are precisely the
variational eigenvalues `{λ_k(Ω) : k ≥ 1}`. -/
theorem exists_hilbertBasis_dirichletVariationalEigenvalue
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
      (φ : ℕ → W1p0 volume Omega 2),
      (∀ j, W1p.value (φ j : W1p volume Omega 2) = basis j) ∧
      (∀ (j : ℕ) (v : W1p0 volume Omega 2),
        dirichletBilin (φ j) v =
          dirichletVariationalEigenvalue Omega (j + 1) * dirichletL2Inner (φ j) v) ∧
      (∀ κ : ℝ, IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 κ ↔
        ∃ k ≥ 1, dirichletVariationalEigenvalue Omega k = κ) :=
  (exists_hilbertBasis_and_tendsto_dirichletVariationalEigenvalue hne hfin).1

/-- Every variational Dirichlet eigenvalue `λ_k(Ω)` (`k ≥ 1`) of a nonempty finite-measure open
set `Ω ⊆ ℝ^d` (`d ≥ 1`) is a weak Dirichlet eigenvalue of `-Δ` on `Ω`. -/
theorem isDirichletEigenvalue_dirichletVariationalEigenvalue_of_measure_ne_top
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    {k : ℕ} (hk : 1 ≤ k) :
    IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0
      (dirichletVariationalEigenvalue Omega k) := by
  obtain ⟨_, _, _, _, hiff⟩ := exists_hilbertBasis_dirichletVariationalEigenvalue hne hfin
  exact (hiff _).2 ⟨k, hk, rfl⟩

/-- Every variational Dirichlet eigenvalue `λ_k(Ω)` (`k ≥ 1`) of a nonempty finite-measure open
set `Ω ⊆ ℝ^d` (`d ≥ 1`) is strictly positive. -/
theorem dirichletVariationalEigenvalue_pos_of_measure_ne_top
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < dirichletVariationalEigenvalue Omega k :=
  (exists_isCoercive_laplacian_of_measure_ne_top hfin).elim fun hcoeff hcoercive ↦
    pos_of_isDirichletEigenvalue hcoeff hcoercive
      (isDirichletEigenvalue_dirichletVariationalEigenvalue_of_measure_ne_top hne hfin hk)

/-- On any nonempty finite-measure open set `Ω ⊆ ℝ^d` (`d ≥ 1`), the variational Dirichlet
eigenvalues `λ_k(Ω)` diverge to `+∞` as `k → ∞`. -/
theorem tendsto_dirichletVariationalEigenvalue_atTop_of_measure_ne_top
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    Tendsto (dirichletVariationalEigenvalue Omega) atTop atTop :=
  (exists_hilbertBasis_and_tendsto_dirichletVariationalEigenvalue hne hfin).2

end DiscreteVariationalSpectrum

/-! ### Unbounded Finite-Measure Open Witness -/

section UnboundedWitness

/-- An explicit unbounded open subset of `ℝ^d` of finite Lebesgue measure: for `d ≥ 1`, the
union `⋃ m : ℕ, B(4 m e₁, (1/2)^{m+2})` of shrinking open balls escaping along the first coordinate
axis; `⊥` when `d = 0`. -/
def unboundedShrinkingBallsDomain (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  if hd : 0 < d then
    ⟨⋃ m : ℕ, Metric.ball
        ((4 * (m : ℝ)) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
        ((1 / 2 : ℝ) ^ (m + 2)),
      isOpen_iUnion fun _ ↦ Metric.isOpen_ball⟩
  else ⊥

/-- Definitional unfolding of `unboundedShrinkingBallsDomain`. -/
theorem unboundedShrinkingBallsDomain_def (d : ℕ) :
    unboundedShrinkingBallsDomain d =
      if hd : 0 < d then
        ⟨⋃ m : ℕ, Metric.ball
            ((4 * (m : ℝ)) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
            ((1 / 2 : ℝ) ^ (m + 2)),
          isOpen_iUnion fun _ ↦ Metric.isOpen_ball⟩
      else ⊥ := by
  rfl

/-- For `d ≥ 1`, the underlying set of `unboundedShrinkingBallsDomain d` is the countable union of
balls `B(4 m e₁, (1/2)^{m+2})`. -/
@[simp]
theorem coe_unboundedShrinkingBallsDomain {d : ℕ} [NeZero d] :
    (unboundedShrinkingBallsDomain d : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ m : ℕ, Metric.ball
        ((4 * (m : ℝ)) • EuclideanSpace.single (0 : Fin d) (1 : ℝ))
        ((1 / 2 : ℝ) ^ (m + 2)) := by
  have hd : 0 < d := NeZero.pos d
  have h0 : (⟨0, hd⟩ : Fin d) = 0 := rfl
  simp only [unboundedShrinkingBallsDomain_def, hd, ↓reduceDIte, h0]
  rfl

/-- For `d ≥ 1`, `unboundedShrinkingBallsDomain d` is nonempty. -/
theorem unboundedShrinkingBallsDomain_nonempty {d : ℕ} [NeZero d] :
    (unboundedShrinkingBallsDomain d : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  refine ⟨0, ?_⟩
  rw [coe_unboundedShrinkingBallsDomain]
  exact mem_iUnion.2 ⟨0, by simp⟩

/-- For `d ≥ 1`, `unboundedShrinkingBallsDomain d` has strictly positive Lebesgue measure. -/
theorem volume_unboundedShrinkingBallsDomain_pos {d : ℕ} [NeZero d] :
    0 < volume (unboundedShrinkingBallsDomain d : Set (EuclideanSpace ℝ (Fin d))) :=
  (unboundedShrinkingBallsDomain d).isOpen.measure_pos volume
    unboundedShrinkingBallsDomain_nonempty

/-- For `d ≥ 1`, `unboundedShrinkingBallsDomain d` has finite Lebesgue measure. -/
theorem volume_unboundedShrinkingBallsDomain_lt_top {d : ℕ} [NeZero d] :
    volume (unboundedShrinkingBallsDomain d : Set (EuclideanSpace ℝ (Fin d))) < ∞ := by
  rw [coe_unboundedShrinkingBallsDomain]
  have hd : 1 ≤ d := NeZero.pos d
  have hd_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  set ω : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : ω < ∞ := measure_ball_lt_top
  calc
    volume (⋃ m : ℕ, Metric.ball
        ((4 * (m : ℝ)) • EuclideanSpace.single (0 : Fin d) (1 : ℝ))
        ((1 / 2 : ℝ) ^ (m + 2)))
        ≤ ∑' m : ℕ, volume (Metric.ball
            ((4 * (m : ℝ)) • EuclideanSpace.single (0 : Fin d) (1 : ℝ))
            ((1 / 2 : ℝ) ^ (m + 2))) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ m) * ω := by
        refine tsum_le_tsum fun m ↦ ?_
        rw [volume.addHaar_ball_of_pos _ (by positivity), hd_rank]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hr_le : ((1 / 2 : ℝ) ^ (m + 2)) ^ d ≤ (1 / 2 : ℝ) ^ m := by
          calc
            ((1 / 2 : ℝ) ^ (m + 2)) ^ d
                ≤ ((1 / 2 : ℝ) ^ (m + 2)) ^ 1 :=
                  pow_le_pow_of_le_one (by positivity)
                    (pow_le_one₀ (by positivity) (by norm_num)) hd
            _ = (1 / 2 : ℝ) ^ (m + 2) := pow_one _
            _ ≤ (1 / 2 : ℝ) ^ m :=
                  pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right m 2)
        calc
          ENNReal.ofReal (((1 / 2 : ℝ) ^ (m + 2)) ^ d)
              ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := ENNReal.ofReal_mono hr_le
          _ = (1 / 2 : ℝ≥0∞) ^ m := by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
                ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    _ = (∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m) * ω := ENNReal.tsum_mul_right
    _ < ∞ := by
        rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num]
        exact ENNReal.mul_lt_top (by norm_num) hω

/-- For `d ≥ 1`, `unboundedShrinkingBallsDomain d` is unbounded in `ℝ^d`. -/
theorem not_isBounded_unboundedShrinkingBallsDomain {d : ℕ} [NeZero d] :
    ¬ Bornology.IsBounded (unboundedShrinkingBallsDomain d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
  obtain ⟨m, hm⟩ := exists_nat_gt (R / 4)
  let x : EuclideanSpace ℝ (Fin d) := (4 * (m : ℝ)) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hx_mem : x ∈ (unboundedShrinkingBallsDomain d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_unboundedShrinkingBallsDomain]
    exact mem_iUnion.2 ⟨m, mem_ball_self (by positivity)⟩
  have hx_norm : ‖x‖ = 4 * (m : ℝ) := by
    simp [x, norm_smul]
  have hle := hR x hx_mem
  rw [hx_norm] at hle
  have hgt : R < 4 * (m : ℝ) := by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).1 hm
    linarith
  linarith

end UnboundedWitness

end PDE

end TauCeti
