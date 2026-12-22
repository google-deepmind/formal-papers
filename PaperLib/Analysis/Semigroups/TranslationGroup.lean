module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.Analysis.Semigroups.Group.Generator
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Whole-Line Translation $C_0$-Groups and Dilation Operators

Isometric right-shift $C_0$-groups $S_0(t) f(x) = f(x - g t)$, exact infinitesimal generator
characterizations, bounded spatial scaling operators $\mathcal{H} f(x) = c f(\alpha x)$ with exact
operator norms, nonnegative cones, and $(-\infty, 0]$-vanishing closed subspaces on
`Lp ℝ p (volume : Measure ℝ)` ($1 \le p < \infty$, generator domain characterized by
`HasLocallyACDerivLp`) and `BoundedUniformContinuousFun` ($C_{\mathrm{ub}}(\mathbb{R})$, modeled on
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ ℝ ℝ`).

## Main declarations

* `lpShiftGroup`, `coeFn_lpShiftGroup`, `norm_lpShiftGroup`, `lpShiftGroup_hasGrowthBound`,
  `HasLocallyACDerivLp`, `mem_lpShiftGroup_domain_iff`, `lpShiftGroup_generator_apply`
* `lpScaleCLM`, `norm_lpScaleCLM`, `norm_l1ScaleCLM`, `integral_l1ScaleCLM`,
  `lpNonnegCone`, `lpSupportIciZeroSubmodule`, `lpZeroNonposCLM`
* `BoundedUniformContinuousFun`, `bucEvalCLM`, `bucShiftGroup`, `norm_bucShiftGroup`,
  `mem_bucShiftGroup_domain_iff`, `bucShiftGroup_generator_apply`
* `bucScaleCLM`, `norm_bucScaleCLM`, `bucNonnegCone`, `bucSupportIciZeroSubmodule`,
  `norm_eq_sSup_Ici_zero_of_mem_bucSupportIciZeroSubmodule`

## References

* Adolf Mirotin, *Some remarks on the solution of the cell growth equation*, arXiv:2307.03255
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

open TauCeti.Semigroups

namespace OperatorSemigroup

private abbrev LpR (p : ℝ≥0∞) := Lp ℝ p (volume : Measure ℝ)

/-! ### 1. Whole-line right-shift $C_0$-group on $L^p(\mathbb{R})$ -/

/-- `Lp ℝ p (volume : Measure ℝ)` is nontrivial, witnessed by the indicator of `(0, 1]`. -/
theorem nontrivial_lp_real_volume (p : ℝ≥0∞) : Nontrivial (Lp ℝ p (volume : Measure ℝ)) := by
  have hfin : (volume : Measure ℝ) (Ioc 0 1) ≠ ∞ := by simp [Real.volume_Ioc]
  refine ⟨⟨indicatorConstLp p measurableSet_Ioc hfin (1 : ℝ), 0, fun hu ↦ ?_⟩⟩
  have hind : (Ioc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume] (0 : ℝ → ℝ) :=
    indicatorConstLp_coeFn.symm.trans (hu ▸ Lp.coeFn_zero ℝ p volume)
  have hnull : (volume : Measure ℝ) (Ioc 0 1) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hind] with x hx hxmem
    simp [indicator_of_mem hxmem] at hx
  simp [Real.volume_Ioc] at hnull

/-- Standard `Nontrivial` instance on `Lp ℝ p (volume : Measure ℝ)`. -/
scoped instance instNontrivialLpRealVolume (p : ℝ≥0∞) : Nontrivial (Lp ℝ p (volume : Measure ℝ)) :=
  nontrivial_lp_real_volume p

/-- Isometric right-shift $C_0$-group `(lpShiftGroup p hp g t f) x = f (x - g * t)` on `L^p(ℝ)`. -/
def lpShiftGroup (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ) :
    StronglyContinuousGroup (Lp ℝ p (volume : Measure ℝ)) where
  toFun t := (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x - g * t)
    (measurePreserving_sub_right volume (g * t))).toContinuousLinearMap
  map_zero' := by
    ext f : 1; change Lp.compMeasurePreserving (fun x : ℝ ↦ x - g * 0) _ f = f
    have hid : (fun x : ℝ ↦ x - g * 0) = id := by funext x; simp
    simp_rw [hid]; exact Lp.compMeasurePreserving_id_apply f
  map_add' s t := by
    ext f : 1; change Lp.compMeasurePreserving (fun x : ℝ ↦ x - g * (s + t)) _ f =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x - g * s) _
        (Lp.compMeasurePreserving (fun x : ℝ ↦ x - g * t) _ f)
    have hcomp : (fun x : ℝ ↦ x - g * (s + t)) =
        (fun x : ℝ ↦ x - g * t) ∘ fun x : ℝ ↦ x - g * s := by funext x; dsimp; ring
    simp_rw [hcomp]; exact Lp.compMeasurePreserving_comp_apply f
      (measurePreserving_sub_right volume (g * t)) (measurePreserving_sub_right volume (g * s))
  continuousAt_zero' f := by
    let φ : ℝ → C(ℝ, ℝ) := fun t ↦ ⟨fun x ↦ x - g * t, by fun_prop⟩
    have hφ := ContinuousMap.continuous_of_continuous_uncurry φ
      (by dsimp only [φ, Function.uncurry_apply_pair, ContinuousMap.coe_mk]; fun_prop)
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ f) 0).compMeasurePreservingLp
      hφ.continuousAt (fun t ↦ measurePreserving_sub_right volume (g * t)) hp

theorem lpShiftGroup_apply_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g t : ℝ) :
    lpShiftGroup p hp g t = (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x - g * t)
      (measurePreserving_sub_right volume (g * t))).toContinuousLinearMap := by
  rw [lpShiftGroup]; rfl

/-- `lpShiftGroup p hp g t f` agrees almost everywhere with `x ↦ f (x - g * t)`. -/
theorem coeFn_lpShiftGroup (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g t : ℝ)
    (f : Lp ℝ p (volume : Measure ℝ)) :
    (lpShiftGroup p hp g t f : ℝ → ℝ) =ᵐ[volume] fun x ↦ (f : ℝ → ℝ) (x - g * t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume (g * t))

/-- Each operator of `lpShiftGroup` is an isometry on `Lp ℝ p volume`. -/
@[simp, grind =] theorem norm_lpShiftGroup_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g t : ℝ)
    (f : Lp ℝ p (volume : Measure ℝ)) : ‖lpShiftGroup p hp g t f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x - g * t)
    (measurePreserving_sub_right volume (g * t))).norm_map f

/-- Every operator in `lpShiftGroup` has exact operator norm `1`. -/
@[simp, grind =] theorem norm_lpShiftGroup (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g t : ℝ) :
    ‖lpShiftGroup p hp g t‖ = 1 := LinearIsometry.norm_toContinuousLinearMap _

/-- `lpShiftGroup` has the isometric two-sided growth bound `(0, 1)`. -/
theorem lpShiftGroup_hasGrowthBound (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ) :
    (lpShiftGroup p hp g).HasGrowthBound 0 1 :=
  (lpShiftGroup p hp g).hasGrowthBound_zero_one_iff.mpr fun t ↦ (norm_lpShiftGroup p hp g t).le

/-! ### 2. Locally absolutely continuous $L^p$ derivatives and generator of `lpShiftGroup` -/

/-- `f : Lp ℝ p volume` has locally absolutely continuous representative with `L^p` derivative
`f'` if `f =ᵐ[volume] F` for a locally AC `F` satisfying `F b - F a = ∫ y in a..b, f' y`. -/
def HasLocallyACDerivLp (p : ℝ≥0∞) (f f' : Lp ℝ p (volume : Measure ℝ)) : Prop :=
  ∃ F : ℝ → ℝ, (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b) ∧
    (f : ℝ → ℝ) =ᵐ[volume] F ∧ ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y

theorem hasLocallyACDerivLp_def (p : ℝ≥0∞) (f f' : Lp ℝ p (volume : Measure ℝ)) :
    HasLocallyACDerivLp p f f' =
      ∃ F : ℝ → ℝ, (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b) ∧
        (f : ℝ → ℝ) =ᵐ[volume] F ∧ ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y := by
  rw [HasLocallyACDerivLp]

theorem hasLocallyACDerivLp_iff (p : ℝ≥0∞) (f f' : Lp ℝ p (volume : Measure ℝ)) :
    HasLocallyACDerivLp p f f' ↔
      ∃ F : ℝ → ℝ, (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b) ∧
        (f : ℝ → ℝ) =ᵐ[volume] F ∧ ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y := by
  rw [HasLocallyACDerivLp]

private lemma continuous_of_forall_ac {F : ℝ → ℝ}
    (hAC : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b) : Continuous F := by
  rw [continuous_iff_continuousAt]; intro x
  have hcont : ContinuousOn F (Icc (x - 1) (x + 1)) := by
    rw [← uIcc_of_le (by linarith)]; exact (hAC (x - 1) (x + 1) (by linarith)).continuousOn
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Two locally absolutely continuous representatives of the same `Lp` class `f` agree on `ℝ`. -/
theorem HasLocallyACDerivLp.representative_unique {p : ℝ≥0∞} {f : Lp ℝ p (volume : Measure ℝ)}
    {F₁ F₂ : ℝ → ℝ} (hAC₁ : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F₁ a b)
    (hf₁ : (f : ℝ → ℝ) =ᵐ[volume] F₁)
    (hAC₂ : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F₂ a b)
    (hf₂ : (f : ℝ → ℝ) =ᵐ[volume] F₂) : F₁ = F₂ :=
  ((continuous_of_forall_ac hAC₁).ae_eq_iff_eq volume (continuous_of_forall_ac hAC₂)).mp
    (hf₁.symm.trans hf₂)

private lemma intervalIntegrable_coeFn_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : LpR p) (a b : ℝ) :
    IntervalIntegrable (w : ℝ → ℝ) volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  exact ((Lp.memLp w).restrict (uIoc a b)).integrable Fact.out

/-- Any `F` with `F b - F a = ∫ y in a..b, f' y` (`f' : Lp ℝ p volume`, `1 ≤ p`) has derivative
`f' x` at almost every `x : ℝ`. -/
theorem HasLocallyACDerivLp.ae_hasDerivAt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f' : Lp ℝ p (volume : Measure ℝ)) {F : ℝ → ℝ}
    (hFTC : ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y) :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt F ((f' : ℝ → ℝ) x) x := by
  have hF_eq : F = fun x ↦ F 0 + ∫ y in (0 : ℝ)..x, (f' : ℝ → ℝ) y := by
    funext x; linarith [hFTC 0 x]
  have hall : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) → HasDerivAt F ((f' : ℝ → ℝ) x) x := by
    intro n; have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hab : -(n : ℝ) - 1 ≤ (n : ℝ) + 1 := by linarith
    have h0mem : (0 : ℝ) ∈ uIcc (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
      rw [uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩
    filter_upwards [(intervalIntegrable_coeFn_lp f' _ _).ae_hasDerivAt_integral] with x hx hxmem
    rw [hF_eq]; exact (hx (uIcc_of_le hab ▸ Ioo_subset_Icc_self hxmem) 0 h0mem).const_add (F 0)
  filter_upwards [ae_all_iff.mpr hall] with x hx; obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact hx n ⟨by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩

/-- The `Lp` derivative `f'` in `HasLocallyACDerivLp p f f'` is unique. -/
theorem HasLocallyACDerivLp.deriv_unique {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f f₁' f₂' : Lp ℝ p (volume : Measure ℝ)}
    (h₁ : HasLocallyACDerivLp p f f₁') (h₂ : HasLocallyACDerivLp p f f₂') : f₁' = f₂' := by
  obtain ⟨F₁, hAC₁, hf₁, hFTC₁⟩ := h₁; obtain ⟨F₂, hAC₂, hf₂, hFTC₂⟩ := h₂
  have hFeq : F₁ = F₂ := HasLocallyACDerivLp.representative_unique hAC₁ hf₁ hAC₂ hf₂
  subst hFeq; apply Lp.ext; filter_upwards [HasLocallyACDerivLp.ae_hasDerivAt f₁' hFTC₁,
    HasLocallyACDerivLp.ae_hasDerivAt f₂' hFTC₂] with x hx₁ hx₂; exact hx₁.unique hx₂

private lemma ae_setIntegral_Ioc_shift_congr {φ ψ : ℝ → ℝ} (hφψ : φ =ᵐ[volume] ψ) (g t : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ∫ s in Ioc 0 t, φ (x - g * s) = ∫ s in Ioc 0 t, ψ (x - g * s) := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hφψ)
  have hcomm : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ s ∂volume.restrict (Ioc 0 t), x - g * s ∉ N := by
    rw [Measure.ae_ae_comm (μ := volume) (ν := volume.restrict (Ioc 0 t))
      (p := fun x s ↦ x - g * s ∉ N) (hNm.preimage (by fun_prop)).compl]
    refine Eventually.of_forall fun s ↦ ?_
    rw [ae_iff, show {x : ℝ | ¬x - g * s ∉ N} = (fun x : ℝ ↦ x - g * s) ⁻¹' N by ext; simp,
      (measurePreserving_sub_right volume (g * s)).measure_preimage hNm.nullMeasurableSet]
    exact hN0
  filter_upwards [hcomm] with x hx
  exact integral_congr_ae (hx.mono fun s hs ↦ Classical.not_not.mp fun hne ↦ hs (hNsub hne))

private lemma integrable_uncurry_shift_on_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g t : ℝ)
    (w : LpR p) {w₀ : ℝ → ℝ} (hw₀_meas : Measurable w₀) (hw_ae : (w : ℝ → ℝ) =ᵐ[volume] w₀)
    {A : Set ℝ} (hA : volume A < ∞) : Integrable (Function.uncurry fun s x ↦ w₀ (x - g * s))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict A)) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let R := Set.LpToL1RestrictCLM (E := ℝ) (F := ℝ) (𝕜 := ℝ) (μ := volume) (p := p) A hA
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun s x ↦ w₀ (x - g * s))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict A)) :=
    (hw₀_meas.comp (by fun_prop : Measurable fun q : ℝ × ℝ ↦ q.2 - g * q.1)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas_prod]
  have hslice_ae : ∀ s : ℝ,
      (fun x ↦ w₀ (x - g * s)) =ᵐ[volume.restrict A] (R (lpShiftGroup p hp g s w) : ℝ → ℝ) := by
    intro s; have htr := (coeFn_lpShiftGroup p hp g s w).trans
      ((measurePreserving_sub_right volume (g * s)).quasiMeasurePreserving.ae_eq_comp hw_ae)
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae htr.symm)
      (Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) A hA (lpShiftGroup p hp g s w)).symm
  refine ⟨Eventually.of_forall fun s ↦
    (L1.integrable_coeFn (R (lpShiftGroup p hp g s w))).congr (hslice_ae s).symm,
    (integrable_const (‖R‖ * ‖w‖)).mono' hmeas_prod.norm.integral_prod_right'
      (Eventually.of_forall fun s ↦ ?_)⟩; dsimp only [Function.uncurry_apply_pair]
  have hnorm_eq : ∫ x in A, ‖w₀ (x - g * s)‖ = ‖R (lpShiftGroup p hp g s w)‖ := by
    rw [L1.norm_eq_integral_norm]; exact integral_congr_ae ((hslice_ae s).fun_comp norm)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]
  exact (R.le_opNorm _).trans_eq (by rw [norm_lpShiftGroup_apply])

/-- **Bochner–Fubini representation of `lpShiftGroup` orbit integrals** (`1 ≤ p < ∞`, `0 ≤ t`). -/
theorem coeFn_integral_Ioc_lpShiftGroup (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (w : Lp ℝ p (volume : Measure ℝ)) :
    (↑(∫ s in Ioc 0 t, lpShiftGroup p hp g s w) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∫ s in Ioc 0 t, (w : ℝ → ℝ) (x - g * s) := by
  let _ := ht; let w₀ : ℝ → ℝ := (Lp.aestronglyMeasurable w).mk w
  have hw₀_meas : Measurable w₀ := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  have hw_ae : (w : ℝ → ℝ) =ᵐ[volume] w₀ := (Lp.aestronglyMeasurable w).ae_eq_mk
  refine (ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun A _ hA ↦ ?_)
    (fun A _ hA ↦ ?_) (fun A _ hA ↦ ?_)).trans (ae_setIntegral_Ioc_shift_congr hw_ae.symm g t)
  · have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA.ne
    exact ((Lp.memLp _).restrict A).integrable Fact.out
  · exact (integrable_uncurry_shift_on_prod p hp g t w hw₀_meas hw_ae hA).swap.integral_prod_left
  · have hprod := integrable_uncurry_shift_on_prod p hp g t w hw₀_meas hw_ae hA
    have hint_orb : IntegrableOn (fun s ↦ lpShiftGroup p hp g s w) (Ioc 0 t) volume :=
      ((lpShiftGroup p hp g).continuous_orbit w).integrableOn_Ioc
    let I := Set.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := p) (μ := (volume : Measure ℝ)) A hA
    calc ∫ x in A, (↑(∫ s in Ioc 0 t, lpShiftGroup p hp g s w) : ℝ → ℝ) x
        = ∫ s in Ioc 0 t, I (lpShiftGroup p hp g s w) := by
          rw [← Set.setIntegralLp_apply (𝕜 := ℝ) A hA, I.integral_comp_comm hint_orb]
      _ = ∫ s in Ioc 0 t, ∫ x in A, w₀ (x - g * s) :=
          setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
            (Set.setIntegralLp_apply (𝕜 := ℝ) A hA _).trans (integral_congr_ae (ae_restrict_of_ae
              ((coeFn_lpShiftGroup p hp g s w).trans
                ((measurePreserving_sub_right volume (g * s)).quasiMeasurePreserving.ae_eq_comp
                  hw_ae))))
      _ = ∫ x in A, ∫ s in Ioc 0 t, w₀ (x - g * s) := integral_integral_swap hprod

private lemma integral_shift_line_eq {φ : ℝ → ℝ} (g x t : ℝ) :
    ∫ s in (0 : ℝ)..t, (-g) * φ (x - g * s) = ∫ y in x..(x - g * t), φ y := by
  have h1 := intervalIntegral.smul_integral_comp_mul_left (f := fun u ↦ φ (x + u)) (-g)
    (a := (0 : ℝ)) (b := t)
  have h2 := intervalIntegral.integral_comp_add_left φ x (a := -g * 0) (b := -g * t)
  rw [show (fun s : ℝ ↦ (-g) * φ (x - g * s)) = fun s : ℝ ↦ (-g) * φ (x + -g * s) by
      funext s; ring_nf, intervalIntegral.integral_const_mul, ← smul_eq_mul, h1, h2]
  simp [sub_eq_add_neg]

private lemma tendsto_lpShiftGroup_quot_of_hasLocallyACDerivLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ) {f f' : LpR p}
    (hf : HasLocallyACDerivLp p f f') :
    Tendsto (fun t : ℝ ↦ (1 / t) • (lpShiftGroup p hp g t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 (-g • f')) := by
  obtain ⟨F, _, hfF, hFTC⟩ := hf
  refine ((lpShiftGroup p hp g).toSemigroup.tendsto_average_orbit_zero (-g • f')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); congr 1
  rw [show ∫ u in Ioc 0 t, (lpShiftGroup p hp g).toSemigroup.realOperator u (-g • f') =
      ∫ s in Ioc 0 t, lpShiftGroup p hp g s (-g • f') from
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      DFunLike.congr_fun ((lpShiftGroup p hp g).toSemigroup_realOperator_of_nonneg hs.1.le) _]
  apply Lp.ext; have hshift := (coeFn_lpShiftGroup p hp g t f).trans
    ((measurePreserving_sub_right volume (g * t)).quasiMeasurePreserving.ae_eq_comp hfF)
  have hsmul_ae : ((-g • f' : LpR p) : ℝ → ℝ) =ᵐ[volume] fun y ↦ (-g) * (f' : ℝ → ℝ) y :=
    (Lp.coeFn_smul (-g) f').mono fun _ hy ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hy
  filter_upwards [coeFn_integral_Ioc_lpShiftGroup p hp g ht.le (-g • f'),
    ae_setIntegral_Ioc_shift_congr hsmul_ae g t,
    Lp.coeFn_sub (lpShiftGroup p hp g t f) f, hshift, hfF] with x hxR hxC h1 h2 h3
  dsimp only [Pi.sub_apply, Function.comp_apply] at h1 h2 ⊢
  rw [hxR, hxC, ← intervalIntegral.integral_of_le ht.le, integral_shift_line_eq,
    ← hFTC x (x - g * t), h1, h2, h3]

/-- Every `f` satisfying `HasLocallyACDerivLp p f f'` lies in `(lpShiftGroup p hp g).domain`. -/
theorem HasLocallyACDerivLp.mem_lpShiftGroup_domain {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ)
    {f f' : Lp ℝ p (volume : Measure ℝ)} (hf : HasLocallyACDerivLp p f f') :
    f ∈ (lpShiftGroup p hp g).domain := ((lpShiftGroup p hp g).mem_domain_iff_tendsto f).mpr
      ⟨-g • f', tendsto_lpShiftGroup_quot_of_hasLocallyACDerivLp p hp g hf⟩

/-- **Generator evaluation on `L^p(ℝ)`**: `(lpShiftGroup p hp g).generator f = -g • f'`. -/
theorem lpShiftGroup_generator_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ)
    {f f' : Lp ℝ p (volume : Measure ℝ)} (hf : HasLocallyACDerivLp p f f') :
    (lpShiftGroup p hp g).generator ⟨f, by
      rw [StronglyContinuousGroup.generator_domain]; exact hf.mem_lpShiftGroup_domain hp g⟩ =
      -g • f' := (lpShiftGroup p hp g).generator_eq_of_tendsto (hf.mem_lpShiftGroup_domain hp g)
        (tendsto_lpShiftGroup_quot_of_hasLocallyACDerivLp p hp g hf)

private lemma ae_eq_const_of_forall_shift_ae_eq {u : ℝ → ℝ} (hu : Measurable u)
    (hshift : ∀ y : ℝ, (fun x ↦ u (x - y)) =ᵐ[volume] u) : ∃ c : ℝ, u =ᵐ[volume] fun _ ↦ c := by
  have hmeas_set : MeasurableSet {q : ℝ × ℝ | u (q.1 - q.2) = u q.1} :=
    measurableSet_eq_fun (hu.comp (by fun_prop)) (hu.comp measurable_fst)
  obtain ⟨x₀, hx₀⟩ := ((Measure.ae_ae_comm (μ := volume) (ν := volume)
    (p := fun x y ↦ u (x - y) = u x) hmeas_set).mpr (Eventually.of_forall hshift)).exists
  have hmp : MeasurePreserving (fun z : ℝ ↦ x₀ - z) volume volume := by
    have hrew : (fun z : ℝ ↦ x₀ - z) = (fun z : ℝ ↦ x₀ + z) ∘ Neg.neg := by
      funext z; exact sub_eq_add_neg _ _
    rw [hrew]; exact (measurePreserving_add_left volume x₀).comp (Measure.measurePreserving_neg _)
  refine ⟨u x₀, ?_⟩; filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hx₀] with z hz
  dsimp only [Function.comp_apply] at hz; rwa [sub_sub_cancel] at hz

/-- **Exact generator domain characterization on `L^p(ℝ)` (`1 ≤ p < ∞`, `g ≠ 0`)**. -/
theorem mem_lpShiftGroup_domain_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {g : ℝ}
    (hg : g ≠ 0) (f : Lp ℝ p (volume : Measure ℝ)) : f ∈ (lpShiftGroup p hp g).domain ↔
      ∃ f' : Lp ℝ p (volume : Measure ℝ), HasLocallyACDerivLp p f f' := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, hf'⟩ ↦ hf'.mem_lpShiftGroup_domain hp g⟩
  set U := lpShiftGroup p hp g
  let w := U.generator ⟨f, by rw [U.generator_domain]; exact hf⟩; let f' := (-g⁻¹) • w
  have hwf' : w = -g • f' := by simp [f', smul_smul, mul_inv_cancel₀ hg]
  let H : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, (f' : ℝ → ℝ) y
  have hH_sub : ∀ a b : ℝ, H b - H a = ∫ y in a..b, (f' : ℝ → ℝ) y := fun a b ↦
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_coeFn_lp f' 0 b)
      (intervalIntegrable_coeFn_lp f' 0 a)
  have hH_ac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval H a b := fun a b _ ↦ by
    rw [show H = fun x ↦ H a + ∫ y in a..x, (f' : ℝ → ℝ) y by funext x; linarith [hH_sub a x]]
    exact (LipschitzWith.const (H a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((intervalIntegrable_coeFn_lp f' a b).absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc)
  let f₀ : ℝ → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_ae : (f : ℝ → ℝ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  let u : ℝ → ℝ := fun x ↦ f₀ x - H x
  have hu_meas : Measurable u := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable.sub
    (continuous_of_forall_ac hH_ac).measurable
  have hu_nonneg_t : ∀ {t : ℝ}, 0 ≤ t → (fun x ↦ u (x - g * t)) =ᵐ[volume] u := by
    intro t ht; have horbit_eq : U t f - f = ∫ s in Ioc 0 t, lpShiftGroup p hp g s w := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ U.hasDerivAt ⟨f, hf⟩ s) ((U.continuous_orbit w).intervalIntegrable 0 t)
      rw [U.map_zero_apply, intervalIntegral.integral_of_le ht] at hftc; exact hftc.symm
    have hw_ae : (w : ℝ → ℝ) =ᵐ[volume] fun y ↦ (-g) * (f' : ℝ → ℝ) y := by
      rw [hwf']; filter_upwards [Lp.coeFn_smul (-g) f'] with y hy
      simpa only [Pi.smul_apply, smul_eq_mul] using hy
    have hshift := (coeFn_lpShiftGroup p hp g t f).trans
      ((measurePreserving_sub_right volume (g * t)).quasiMeasurePreserving.ae_eq_comp hf₀_ae)
    have hint_ae : ((U t f - f : LpR p) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ ∫ s in Ioc 0 t, (w : ℝ → ℝ) (x - g * s) :=
      horbit_eq ▸ coeFn_integral_Ioc_lpShiftGroup p hp g ht w
    filter_upwards [Lp.coeFn_sub (U t f) f, hshift, hf₀_ae, hint_ae,
      ae_setIntegral_Ioc_shift_congr hw_ae g t] with x h1 h2 h3 hx2 hxC
    dsimp only [Pi.sub_apply, Function.comp_apply, u] at h1 h2 ⊢
    have hH_inc : H (x - g * t) - H x = ∫ s in Ioc 0 t, (w : ℝ → ℝ) (x - g * s) := by
      rw [hxC, ← intervalIntegral.integral_of_le ht, integral_shift_line_eq, ← hH_sub x (x - g * t)]
    linarith
  have hu_all : ∀ y : ℝ, (fun x ↦ u (x - y)) =ᵐ[volume] u := by
    intro y; rcases le_or_gt 0 (y / g) with hy | hy
    · simpa only [mul_div_cancel₀ y hg] using hu_nonneg_t hy
    · have hpos : (fun x ↦ u (x + y)) =ᵐ[volume] u := by
        simpa only [mul_div_cancel₀ (-y) hg, sub_neg_eq_add] using
          hu_nonneg_t (show 0 ≤ (-y) / g by rw [neg_div]; linarith)
      filter_upwards [(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hpos]
        with x hx
      dsimp only [Function.comp_apply] at hx; simpa only [sub_add_cancel] using hx.symm
  obtain ⟨c, hc⟩ := ae_eq_const_of_forall_shift_ae_eq hu_meas hu_all
  refine ⟨f', H + fun _ ↦ c, fun a b hab ↦ (hH_ac a b hab).add
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, fun a b ↦ ?_⟩
  · filter_upwards [hf₀_ae, hc] with x hx1 hx2; dsimp only [u, Pi.add_apply] at hx2 ⊢; linarith
  · simp only [Pi.add_apply, add_sub_add_right_eq_sub, hH_sub]

/-- Specialization of `mem_lpShiftGroup_domain_iff` to positive transport speed `0 < g`. -/
theorem mem_lpShiftGroup_domain_iff_of_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {g : ℝ}
    (hg : 0 < g) (f : Lp ℝ p (volume : Measure ℝ)) : f ∈ (lpShiftGroup p hp g).domain ↔
      ∃ f' : Lp ℝ p (volume : Measure ℝ), HasLocallyACDerivLp p f f' :=
  mem_lpShiftGroup_domain_iff p hp hg.ne' f

/-- **Boundary trace vanishing on `(-∞, 0]`**: a locally AC representative `F` of `f` vanishing
almost everywhere on `(-∞, 0]` satisfies `F x = 0` for every `x ≤ 0`. -/
theorem HasLocallyACDerivLp.eq_zero_of_nonpos {p : ℝ≥0∞} {f : Lp ℝ p (volume : Measure ℝ)}
    {F : ℝ → ℝ} (hAC : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hfF : (f : ℝ → ℝ) =ᵐ[volume] F)
    (hf_nonpos : (f : ℝ → ℝ) =ᵐ[volume.restrict (Iic 0)] 0) {x : ℝ} (hx : x ≤ 0) : F x = 0 :=
  Measure.eqOn_of_ae_eq (Filter.EventuallyEq.trans (ae_restrict_of_ae hfF.symm) hf_nonpos)
    (continuous_of_forall_ac hAC).continuousOn continuousOn_const
    (by rw [interior_Iic, closure_Iio]) hx

/-- Any locally AC representative `F` of `f` vanishing a.e. on `(-∞, 0]` satisfies `F 0 = 0`. -/
theorem HasLocallyACDerivLp.apply_zero_eq_zero {p : ℝ≥0∞} {f : Lp ℝ p (volume : Measure ℝ)}
    {F : ℝ → ℝ} (hAC : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hfF : (f : ℝ → ℝ) =ᵐ[volume] F)
    (hf_nonpos : (f : ℝ → ℝ) =ᵐ[volume.restrict (Iic 0)] 0) : F 0 = 0 :=
  HasLocallyACDerivLp.eq_zero_of_nonpos hAC hfF hf_nonpos le_rfl

private lemma eq_zero_of_integrable_tendsto_atTop {F : ℝ → ℝ} (hF : Integrable F volume)
    {L : ℝ} (hlim : Tendsto F atTop (𝓝 L)) : L = 0 := by
  by_contra hne; have habs_pos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
  have hev : ∀ᶠ x in atTop, |L| / 2 ≤ ‖F x‖ := by
    filter_upwards [Metric.tendsto_nhds.mp hlim (|L| / 2) habs_pos] with x hx
    rw [Real.dist_eq, abs_sub_comm] at hx
    rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub L (F x)]
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev; have hinf : ∫⁻ x in Ioi R, ‖F x‖ₑ = ∞ := by
    refine top_unique <| le_trans (b := ∫⁻ _ in Ioi R, ENNReal.ofReal (|L| / 2)) ?_
      (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_)
    · rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (by positivity)]
    · rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hR x hx.le)
  exact hF.integrableOn.2.ne hinf

private lemma hasLocallyACDerivLp_l1_tail_eq {f f' : LpR 1} {F : ℝ → ℝ}
    (hfF : (f : ℝ → ℝ) =ᵐ[volume] F) (hFTC : ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y) :
    (F 0 + ∫ y in Ioi (0 : ℝ), (f' : ℝ → ℝ) y = 0) ∧
      (F 0 - ∫ y in Iic (0 : ℝ), (f' : ℝ → ℝ) y = 0) ∧
      Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
  have hf'_int : Integrable (f' : ℝ → ℝ) volume := L1.integrable_coeFn f'
  have hF_int : Integrable F volume := (L1.integrable_coeFn f).congr hfF
  have htop : Tendsto F atTop (𝓝 (F 0 + ∫ y in Ioi (0 : ℝ), (f' : ℝ → ℝ) y)) := by
    refine (tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi 0 hf'_int.integrableOn tendsto_id)).congr fun x ↦ ?_
    change F 0 + ∫ y in (0 : ℝ)..x, (f' : ℝ → ℝ) y = F x; linarith [hFTC 0 x]
  have hbot : Tendsto F atBot (𝓝 (F 0 - ∫ y in Iic (0 : ℝ), (f' : ℝ → ℝ) y)) := by
    refine (tendsto_const_nhds.sub
      (intervalIntegral_tendsto_integral_Iic 0 hf'_int.integrableOn tendsto_id)).congr fun x ↦ ?_
    change F 0 - ∫ y in x..(0 : ℝ), (f' : ℝ → ℝ) y = F x; linarith [hFTC x 0]
  have h0top := eq_zero_of_integrable_tendsto_atTop hF_int htop
  have h0bot := eq_zero_of_integrable_tendsto_atTop hF_int.comp_neg
    (hbot.comp tendsto_neg_atTop_atBot); exact ⟨h0top, h0bot, h0top ▸ htop, h0bot ▸ hbot⟩

/-- Any witness `F` of `HasLocallyACDerivLp 1 f f'` vanishes at `+∞`. -/
theorem HasLocallyACDerivLp.tendsto_atTop_zero {f f' : Lp ℝ 1 (volume : Measure ℝ)} {F : ℝ → ℝ}
    (hfF : (f : ℝ → ℝ) =ᵐ[volume] F)
    (hFTC : ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y) : Tendsto F atTop (𝓝 0) :=
  (hasLocallyACDerivLp_l1_tail_eq hfF hFTC).2.2.1

/-- Any witness `F` of `HasLocallyACDerivLp 1 f f'` vanishes at `-∞`. -/
theorem HasLocallyACDerivLp.tendsto_atBot_zero {f f' : Lp ℝ 1 (volume : Measure ℝ)} {F : ℝ → ℝ}
    (hfF : (f : ℝ → ℝ) =ᵐ[volume] F)
    (hFTC : ∀ a b : ℝ, F b - F a = ∫ y in a..b, (f' : ℝ → ℝ) y) : Tendsto F atBot (𝓝 0) :=
  (hasLocallyACDerivLp_l1_tail_eq hfF hFTC).2.2.2

/-- For `f, f' : Lp ℝ 1 volume` with `HasLocallyACDerivLp 1 f f'`, `∫ x, f' x = 0`. -/
theorem HasLocallyACDerivLp.integral_deriv_eq_zero {f f' : Lp ℝ 1 (volume : Measure ℝ)}
    (hf : HasLocallyACDerivLp 1 f f') : ∫ x, (f' : ℝ → ℝ) x = 0 := by
  obtain ⟨F, _, hfF, hFTC⟩ := hf; obtain ⟨hIoi, hIic, -⟩ := hasLocallyACDerivLp_l1_tail_eq hfF hFTC
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (L1.integrable_coeFn f')
  rw [compl_Iic] at hsplit; linarith

/-! ### 3. Spatial scaling/dilation operator on $L^p(\mathbb{R})$ -/

private def mkLpEndCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : LpR p → ℝ → ℝ) (hmem : ∀ f, MemLp (Φ f) p)
    (hadd : ∀ f g, Φ (f + g) =ᵐ[volume] fun x ↦ Φ f x + Φ g x)
    (hsmul : ∀ (r : ℝ) f, Φ (r • f) =ᵐ[volume] fun x ↦ r * Φ f x)
    (C : ℝ) (hbound : ∀ f, (eLpNorm (Φ f) p volume).toReal ≤ C * ‖f‖) : LpR p →L[ℝ] LpR p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (Φ f)
      map_add' := fun f g ↦ by
        apply Lp.ext; filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp (Φ f)) ((hmem g).toLp (Φ g)),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, hadd f g] with x h1 h2 h3 h4 h5
        dsimp only [Pi.add_apply] at h2 ⊢; rw [h1, h2, h3, h4, h5]
      map_smul' := fun r f ↦ by
        apply Lp.ext; filter_upwards [(hmem (r • f)).coeFn_toLp,
          Lp.coeFn_smul r ((hmem f).toLp (Φ f)), (hmem f).coeFn_toLp, hsmul r f] with x h1 h2 h3 h4
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 ⊢; rw [h1, h2, h3, h4] } C
    (fun f ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp]; exact hbound f)

private lemma quasiMeasurePreserving_mul_left_real {α : ℝ} (hα : 0 < α) :
    QuasiMeasurePreserving (fun x : ℝ ↦ α * x) volume volume := ⟨by fun_prop, by
  rw [show (fun x : ℝ ↦ α * x) = fun x : ℝ ↦ α • x from rfl, Measure.map_addHaar_smul volume hα.ne']
  exact Measure.smul_absolutelyContinuous⟩

private lemma eLpNorm_comp_mul_left_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x : ℝ ↦ g (α * x)) p volume =
      ENNReal.ofReal (α ^ (-(1 / p.toReal))) * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmeas_comp : AEStronglyMeasurable (fun x : ℝ ↦ g (α * x)) volume :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left_real hα)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_comp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 α hα.ne')).toMeasurableEquiv
  have hmap : ∫⁻ x : ℝ, ‖g (α * x)‖ₑ ^ p.toReal ∂volume =
      ENNReal.ofReal α⁻¹ * ∫⁻ y : ℝ, ‖g y‖ₑ ^ p.toReal ∂volume := by
    rw [show ∫⁻ x : ℝ, ‖g (α * x)‖ₑ ^ p.toReal ∂volume =
        ∫⁻ y : ℝ, ‖g y‖ₑ ^ p.toReal ∂Measure.map (fun x : ℝ ↦ α • x) volume from
      (lintegral_map_equiv (fun y : ℝ ↦ ‖g y‖ₑ ^ p.toReal) e).symm,
      Measure.map_addHaar_smul volume hα.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hα), lintegral_smul_measure, smul_eq_mul]
  rw [hmap, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hα), Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]

private lemma memLp_scale_real (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (c α : ℝ) (hα : 0 < α)
    (f : LpR p) : MemLp (fun x : ℝ ↦ c * (f : ℝ → ℝ) (α * x)) p volume := by
  refine (?_ : MemLp (fun x : ℝ ↦ (f : ℝ → ℝ) (α * x)) p volume).const_mul c
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out),
    eLpNorm_comp_mul_left_real hp hα (Lp.aestronglyMeasurable f)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)

private lemma norm_scale_real_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (c α : ℝ) (hα : 0 < α)
    (f : LpR p) : (eLpNorm (fun x : ℝ ↦ c * (f : ℝ → ℝ) (α * x)) p volume).toReal =
      |c| * α ^ (-(1 / p.toReal)) * ‖f‖ := by
  have hsmul : (fun x : ℝ ↦ c * (f : ℝ → ℝ) (α * x)) = c • fun x ↦ (f : ℝ → ℝ) (α * x) := rfl
  rw [hsmul, eLpNorm_const_smul, eLpNorm_comp_mul_left_real hp hα (Lp.aestronglyMeasurable f),
    ENNReal.toReal_mul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c), ENNReal.toReal_ofReal (Real.rpow_nonneg hα.le _),
    mul_assoc, ← Lp.norm_def]

/-- Bounded spatial scaling operator `(lpScaleCLM p hp c α hα f) x = c * f (α * x)` on `L^p(ℝ)`. -/
def lpScaleCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (c α : ℝ) (hα : 0 < α) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  mkLpEndCLM (fun f x ↦ c * (f : ℝ → ℝ) (α * x)) (memLp_scale_real p hp c α hα)
    (fun f g ↦ by
      filter_upwards [(quasiMeasurePreserving_mul_left_real hα).ae_eq_comp (Lp.coeFn_add f g)]
        with x hx; dsimp only [Function.comp_apply, Pi.add_apply] at hx; rw [hx, mul_add])
    (fun r f ↦ by
      filter_upwards [(quasiMeasurePreserving_mul_left_real hα).ae_eq_comp (Lp.coeFn_smul r f)]
        with x hx; dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx; rw [hx]
      ring) (|c| * α ^ (-(1 / p.toReal))) (fun f ↦ (norm_scale_real_eq p hp c α hα f).le)

/-- `lpScaleCLM p hp c α hα f` agrees almost everywhere with `x ↦ c * f (α * x)`. -/
theorem coeFn_lpScaleCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (c α : ℝ) (hα : 0 < α)
    (f : Lp ℝ p (volume : Measure ℝ)) :
    (lpScaleCLM p hp c α hα f : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * (f : ℝ → ℝ) (α * x) :=
  (memLp_scale_real p hp c α hα f).coeFn_toLp

/-- Exact vector norm identity `‖lpScaleCLM p hp c α hα f‖ = |c| * α ^ (-(1 / p.toReal)) * ‖f‖`. -/
@[simp, grind =] theorem norm_lpScaleCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (c α : ℝ)
    (hα : 0 < α) (f : Lp ℝ p (volume : Measure ℝ)) :
    ‖lpScaleCLM p hp c α hα f‖ = |c| * α ^ (-(1 / p.toReal)) * ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_lpScaleCLM p hp c α hα f),
    norm_scale_real_eq p hp c α hα f]

/-- Exact operator norm `‖lpScaleCLM p hp c α hα‖ = |c| * α ^ (-(1 / p.toReal))`. -/
@[simp, grind =] theorem norm_lpScaleCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (c α : ℝ)
    (hα : 0 < α) : ‖lpScaleCLM p hp c α hα‖ = |c| * α ^ (-(1 / p.toReal)) := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    (norm_lpScaleCLM_apply p hp c α hα f).le) ?_
  obtain ⟨f, hf⟩ := exists_ne (0 : LpR p); have hle := (lpScaleCLM p hp c α hα).le_opNorm f
  rw [norm_lpScaleCLM_apply] at hle; exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hf)

/-- Specialization of `norm_lpScaleCLM` to `p = 1`: `‖lpScaleCLM 1 _ c α hα‖ = |c| * α⁻¹`. -/
theorem norm_l1ScaleCLM (c α : ℝ) (hα : 0 < α) :
    ‖lpScaleCLM 1 ENNReal.one_ne_top c α hα‖ = |c| * α⁻¹ := by
  rw [norm_lpScaleCLM, ENNReal.toReal_one, div_one, Real.rpow_neg_one]

/-- Change-of-variables mass identity for `lpScaleCLM` on `L¹(ℝ)` (`0 < α`). -/
theorem integral_l1ScaleCLM (c α : ℝ) (hα : 0 < α) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x, (lpScaleCLM 1 ENNReal.one_ne_top c α hα f : ℝ → ℝ) x = c * α⁻¹ * ∫ x, (f : ℝ → ℝ) x := by
  rw [integral_congr_ae (coeFn_lpScaleCLM 1 ENNReal.one_ne_top c α hα f),
    integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hα), mul_assoc]

/-! ### 4. Closed cones, $(-\infty, 0]$-vanishing submodule, and cutoff on $L^p(\mathbb{R})$ -/

/-- The nonnegative cone `{f : Lp ℝ p volume | 0 ≤ f}` on `Lp ℝ p volume`. -/
def lpNonnegCone (p : ℝ≥0∞) : Set (Lp ℝ p (volume : Measure ℝ)) := {f | 0 ≤ f}

theorem lpNonnegCone_def (p : ℝ≥0∞) :
    lpNonnegCone p = {f : Lp ℝ p (volume : Measure ℝ) | 0 ≤ f} := by rw [lpNonnegCone]

@[simp, grind =] theorem mem_lpNonnegCone_iff {p : ℝ≥0∞} (f : Lp ℝ p (volume : Measure ℝ)) :
    f ∈ lpNonnegCone p ↔ 0 ≤ f := by rw [lpNonnegCone, Set.mem_ofPred_eq]

theorem mem_lpNonnegCone_iff_ae {p : ℝ≥0∞} (f : Lp ℝ p (volume : Measure ℝ)) :
    f ∈ lpNonnegCone p ↔ 0 ≤ᵐ[volume] (f : ℝ → ℝ) := by rw [mem_lpNonnegCone_iff, ← Lp.coeFn_nonneg]

/-- The zero function belongs to `lpNonnegCone p`. -/
theorem zero_mem_lpNonnegCone (p : ℝ≥0∞) :
    (0 : Lp ℝ p (volume : Measure ℝ)) ∈ lpNonnegCone p := by rw [mem_lpNonnegCone_iff]

/-- `lpNonnegCone p` is closed in `Lp ℝ p volume`. -/
theorem isClosed_lpNonnegCone (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsClosed (lpNonnegCone p) := by
  rw [lpNonnegCone_def]; exact isClosed_Ici

/-- `lpNonnegCone p` is closed under addition. -/
theorem add_mem_lpNonnegCone {p : ℝ≥0∞} {f g : Lp ℝ p (volume : Measure ℝ)}
    (hf : f ∈ lpNonnegCone p) (hg : g ∈ lpNonnegCone p) : f + g ∈ lpNonnegCone p := by
  rw [mem_lpNonnegCone_iff] at hf hg ⊢; exact add_nonneg hf hg

/-- `lpNonnegCone p` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_lpNonnegCone {p : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    {f : Lp ℝ p (volume : Measure ℝ)} (hf : f ∈ lpNonnegCone p) : r • f ∈ lpNonnegCone p := by
  rw [mem_lpNonnegCone_iff_ae] at hf ⊢; filter_upwards [Lp.coeFn_smul r f, hf] with x hx1 hx2
  dsimp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
  rw [hx1]; exact mul_nonneg hr hx2

/-- `lpNonnegCone p` is convex over `ℝ`. -/
theorem convex_lpNonnegCone (p : ℝ≥0∞) : Convex ℝ (lpNonnegCone p) := fun _ hf _ hg _ _ ha hb _ ↦
  add_mem_lpNonnegCone (smul_mem_lpNonnegCone ha hf) (smul_mem_lpNonnegCone hb hg)

/-- `lpShiftGroup` preserves `lpNonnegCone p` at every real time `t`. -/
theorem lpShiftGroup_mem_lpNonnegCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (g t : ℝ)
    {f : Lp ℝ p (volume : Measure ℝ)} (hf : f ∈ lpNonnegCone p) :
    lpShiftGroup p hp g t f ∈ lpNonnegCone p := by
  rw [mem_lpNonnegCone_iff_ae] at hf ⊢; filter_upwards [coeFn_lpShiftGroup p hp g t f,
    (measurePreserving_sub_right volume (g * t)).quasiMeasurePreserving.tendsto_ae.eventually hf]
    with x hx1 hx2; simpa only [Pi.zero_apply, hx1] using hx2

/-- `lpScaleCLM` preserves `lpNonnegCone p` when `0 ≤ c` and `0 < α`. -/
theorem lpScaleCLM_mem_lpNonnegCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {c α : ℝ}
    (hc : 0 ≤ c) (hα : 0 < α) {f : Lp ℝ p (volume : Measure ℝ)} (hf : f ∈ lpNonnegCone p) :
    lpScaleCLM p hp c α hα f ∈ lpNonnegCone p := by
  rw [mem_lpNonnegCone_iff_ae] at hf ⊢; filter_upwards [coeFn_lpScaleCLM p hp c α hα f,
    (quasiMeasurePreserving_mul_left_real hα).tendsto_ae.eventually hf] with x hx1 hx2
  dsimp only [Pi.zero_apply] at hx2 ⊢; rw [hx1]; exact mul_nonneg hc hx2

/-- Closed submodule of `Lp ℝ p volume` consisting of functions vanishing a.e. on `(-∞, 0]`. -/
def lpSupportIciZeroSubmodule (p : ℝ≥0∞) : Submodule ℝ (Lp ℝ p (volume : Measure ℝ)) where
  carrier := {f | (f : ℝ → ℝ) =ᵐ[volume.restrict (Iic 0)] 0}
  zero_mem' := by rw [Set.mem_ofPred_eq]; exact ae_restrict_of_ae (Lp.coeFn_zero ℝ p volume)
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢; filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g), hf, hg]
      with x hx1 hx2 hx3; dsimp only [Pi.add_apply, Pi.zero_apply] at hx1 hx2 hx3 ⊢
    rw [hx1, hx2, hx3, add_zero]
  smul_mem' r {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢; filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul r f), hf]
      with x hx1 hx2; dsimp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx1 hx2 ⊢
    rw [hx1, hx2, mul_zero]

@[simp, grind =] theorem mem_lpSupportIciZeroSubmodule_iff {p : ℝ≥0∞}
    (f : Lp ℝ p (volume : Measure ℝ)) :
    f ∈ lpSupportIciZeroSubmodule p ↔ (f : ℝ → ℝ) =ᵐ[volume.restrict (Iic 0)] 0 := by
  rw [lpSupportIciZeroSubmodule]; rfl

/-- `lpSupportIciZeroSubmodule p` is closed in `Lp ℝ p volume`. -/
theorem isClosed_lpSupportIciZeroSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (lpSupportIciZeroSubmodule p : Set (Lp ℝ p (volume : Measure ℝ))) := by
  let R := LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) p (Iic 0)
  have heq : (lpSupportIciZeroSubmodule p : Set (LpR p)) = R ⁻¹' {0} := by
    ext f; rw [SetLike.mem_coe, mem_lpSupportIciZeroSubmodule_iff, mem_preimage, mem_singleton_iff,
      Lp.ext_iff]; have hR := LpToLpRestrictCLM_coeFn ℝ (Iic (0 : ℝ)) f
    have h0 := Lp.coeFn_zero ℝ p (volume.restrict (Iic (0 : ℝ)))
    exact ⟨fun hf ↦ hR.trans (hf.trans h0.symm), fun hf ↦ hR.symm.trans (hf.trans h0)⟩
  rw [heq]; exact isClosed_singleton.preimage R.continuous

/-- Right shifts `lpShiftGroup p hp g t` (`0 ≤ g`, `0 ≤ t`) preserve `lpSupportIciZeroSubmodule`. -/
theorem lpShiftGroup_mem_lpSupportIciZeroSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) {f : Lp ℝ p (volume : Measure ℝ)}
    (hf : f ∈ lpSupportIciZeroSubmodule p) :
    lpShiftGroup p hp g t f ∈ lpSupportIciZeroSubmodule p := by
  rw [mem_lpSupportIciZeroSubmodule_iff, EventuallyEq, ae_restrict_iff' measurableSet_Iic]
  have hae : ∀ᵐ y ∂volume, y ≤ 0 → (f : ℝ → ℝ) y = 0 :=
    (ae_restrict_iff' measurableSet_Iic).mp ((mem_lpSupportIciZeroSubmodule_iff f).mp hf)
  filter_upwards [coeFn_lpShiftGroup p hp g t f,
    (measurePreserving_sub_right volume (g * t)).quasiMeasurePreserving.tendsto_ae.eventually hae]
    with x hx1 hx2 hx_le
  rw [hx1]; exact hx2 (by linarith [mem_Iic.mp hx_le, mul_nonneg hg ht])

/-- Dilation `lpScaleCLM p hp c α hα` (`0 < α`) preserves `lpSupportIciZeroSubmodule p`. -/
theorem lpScaleCLM_mem_lpSupportIciZeroSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (c : ℝ) {α : ℝ} (hα : 0 < α) {f : Lp ℝ p (volume : Measure ℝ)}
    (hf : f ∈ lpSupportIciZeroSubmodule p) :
    lpScaleCLM p hp c α hα f ∈ lpSupportIciZeroSubmodule p := by
  rw [mem_lpSupportIciZeroSubmodule_iff, EventuallyEq, ae_restrict_iff' measurableSet_Iic]
  have hae : ∀ᵐ y ∂volume, y ≤ 0 → (f : ℝ → ℝ) y = 0 :=
    (ae_restrict_iff' measurableSet_Iic).mp ((mem_lpSupportIciZeroSubmodule_iff f).mp hf)
  filter_upwards [coeFn_lpScaleCLM p hp c α hα f,
    (quasiMeasurePreserving_mul_left_real hα).tendsto_ae.eventually hae] with x hx1 hx2 hx_le
  rw [hx1, hx2 (mul_nonpos_of_nonneg_of_nonpos hα.le hx_le), mul_zero]; rfl

/-- Bounded projection `f ↦ (Set.Ioi 0).indicator f` on `Lp ℝ p (volume : Measure ℝ)`. -/
def lpZeroNonposCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  mkLpEndCLM (fun f ↦ (Ioi (0 : ℝ)).indicator (f : ℝ → ℝ))
    (fun f ↦ MemLp.indicator measurableSet_Ioi.nullMeasurableSet (Lp.memLp f))
    (fun f g ↦ by
      filter_upwards [Lp.coeFn_add f g] with x hx; dsimp only [Pi.add_apply] at hx
      by_cases h : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h, hx]
      · simp [h])
    (fun r f ↦ by
      filter_upwards [Lp.coeFn_smul r f] with x hx; dsimp only [Pi.smul_apply, smul_eq_mul] at hx
      by_cases h : x ∈ Ioi (0 : ℝ); · rw [indicator_of_mem h, indicator_of_mem h, hx]
      · simp [h]) 1 (fun f ↦ by
      rw [one_mul, Lp.norm_def]; exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le (f : ℝ → ℝ) measurableSet_Ioi.nullMeasurableSet))

/-- `lpZeroNonposCLM p f` agrees almost everywhere with `(Ioi 0).indicator f`. -/
theorem coeFn_lpZeroNonposCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p (volume : Measure ℝ)) :
    (lpZeroNonposCLM p f : ℝ → ℝ) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (f : ℝ → ℝ) :=
  (MemLp.indicator measurableSet_Ioi.nullMeasurableSet (Lp.memLp f)).coeFn_toLp

/-- `lpZeroNonposCLM p` is contractive (`‖lpZeroNonposCLM p‖ ≤ 1`). -/
theorem norm_lpZeroNonposCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖lpZeroNonposCLM p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, Lp.norm_def, eLpNorm_congr_ae (coeFn_lpZeroNonposCLM p f), Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_indicator_le (f : ℝ → ℝ) measurableSet_Ioi.nullMeasurableSet)

/-- `lpZeroNonposCLM p` maps every `f` into `lpSupportIciZeroSubmodule p`. -/
theorem lpZeroNonposCLM_mem_lpSupportIciZeroSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure ℝ)) : lpZeroNonposCLM p f ∈ lpSupportIciZeroSubmodule p := by
  rw [mem_lpSupportIciZeroSubmodule_iff, EventuallyEq, ae_restrict_iff' measurableSet_Iic]
  filter_upwards [coeFn_lpZeroNonposCLM p f] with x hx hx_le
  rw [hx, indicator_of_notMem (not_lt.mpr hx_le)]; rfl

/-- `lpZeroNonposCLM p` preserves nonnegativity (`lpNonnegCone p`). -/
theorem lpZeroNonposCLM_mem_lpNonnegCone {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp ℝ p (volume : Measure ℝ)} (hf : f ∈ lpNonnegCone p) :
    lpZeroNonposCLM p f ∈ lpNonnegCone p := by
  rw [mem_lpNonnegCone_iff_ae] at hf ⊢
  filter_upwards [coeFn_lpZeroNonposCLM p f, hf] with x hx1 hx2
  dsimp only [Pi.zero_apply] at hx2 ⊢; rw [hx1]; exact indicator_nonneg (fun _ _ ↦ hx2) x

/-- `lpZeroNonposCLM p` acts as the identity on `lpSupportIciZeroSubmodule p`. -/
theorem lpZeroNonposCLM_eq_self_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp ℝ p (volume : Measure ℝ)} (hf : f ∈ lpSupportIciZeroSubmodule p) :
    lpZeroNonposCLM p f = f := by
  rw [mem_lpSupportIciZeroSubmodule_iff] at hf; apply Lp.ext
  filter_upwards [coeFn_lpZeroNonposCLM p f, (ae_restrict_iff' measurableSet_Iic).mp hf]
    with x hx1 hx2; dsimp only [Pi.zero_apply] at hx2; rw [hx1]
  rcases lt_or_ge 0 x with hxpos | hxle
  · exact indicator_of_mem hxpos _
  · rw [indicator_of_notMem (not_lt.mpr hxle), hx2 hxle]

@[simp, grind =] theorem lpZeroNonposCLM_idem (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure ℝ)) :
    lpZeroNonposCLM p (lpZeroNonposCLM p f) = lpZeroNonposCLM p f :=
  lpZeroNonposCLM_eq_self_of_mem (lpZeroNonposCLM_mem_lpSupportIciZeroSubmodule p f)

/-! ### 5. Point evaluation and right-shift $C_0$-group on $C_{\mathrm{ub}}(\mathbb{R})$ -/

/-- Canonical Banach space $C_{\mathrm{ub}}(\mathbb{R})$ of bounded uniformly continuous real
functions (`BoundedContinuousFunction.uniformContinuousSubmodule ℝ ℝ ℝ`). -/
abbrev BoundedUniformContinuousFun : Type :=
  BoundedContinuousFunction.uniformContinuousSubmodule ℝ ℝ ℝ

private def bucConstOne : BoundedUniformContinuousFun :=
  ⟨1, (BoundedContinuousFunction.mem_uniformContinuousSubmodule 1).mpr uniformContinuous_const⟩

private lemma norm_bucConstOne : ‖bucConstOne‖ = 1 := norm_one (α := ℝ →ᵇ ℝ)

/-- Standard `Nontrivial` instance on `BoundedUniformContinuousFun`. -/
scoped instance instNontrivialBoundedUniformContinuousFun :
    Nontrivial BoundedUniformContinuousFun :=
  ⟨⟨bucConstOne, 0, fun h ↦ one_ne_zero <| by
    have hn := congrArg norm h; rwa [norm_bucConstOne, norm_zero] at hn⟩⟩

/-- Continuous linear functional evaluating `f : BoundedUniformContinuousFun` at `x : ℝ`. -/
def bucEvalCLM (x : ℝ) : BoundedUniformContinuousFun →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    (BoundedContinuousFunction.uniformContinuousSubmodule ℝ ℝ ℝ).subtypeL

theorem bucEvalCLM_def (x : ℝ) : bucEvalCLM x = (BoundedContinuousFunction.evalCLM ℝ x).comp
    (BoundedContinuousFunction.uniformContinuousSubmodule ℝ ℝ ℝ).subtypeL := by rw [bucEvalCLM]

@[simp, grind =] theorem bucEvalCLM_apply (x : ℝ) (f : BoundedUniformContinuousFun) :
    bucEvalCLM x f = f.val x := by rw [bucEvalCLM]; rfl

/-- Point evaluation on `BoundedUniformContinuousFun` has operator norm at most `1`. -/
theorem norm_bucEvalCLM_le (x : ℝ) : ‖bucEvalCLM x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, bucEvalCLM_apply]; exact f.val.norm_coe_le_norm x

/-- Point evaluation commutes with Bochner integration in `BoundedUniformContinuousFun`. -/
theorem bucEvalCLM_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → BoundedUniformContinuousFun} (hF : Integrable F μ) (x : ℝ) :
    (∫ a, F a ∂μ).val x = ∫ a, (F a).val x ∂μ := by
  simpa only [bucEvalCLM_apply] using ((bucEvalCLM x).integral_comp_comm hF).symm

/-- Point evaluation preserves `HasSum` in `BoundedUniformContinuousFun`. -/
theorem bucEvalCLM_hasSum {ι : Type*} {F : ι → BoundedUniformContinuousFun}
    {f : BoundedUniformContinuousFun} (h : HasSum F f) (x : ℝ) :
    HasSum (fun i ↦ (F i).val x) (f.val x) := by
  simpa only [Function.comp_def, bucEvalCLM_apply] using (bucEvalCLM x).hasSum h

/-- Point evaluation commutes with unconditionally convergent series `tsum`. -/
theorem bucEvalCLM_tsum {ι : Type*} {F : ι → BoundedUniformContinuousFun}
    (h : Summable F) (x : ℝ) : (∑' i, F i).val x = ∑' i, (F i).val x :=
  (bucEvalCLM_hasSum h.hasSum x).tsum_eq.symm

private def bucShiftLI (h : ℝ) :
    BoundedUniformContinuousFun →ₗᵢ[ℝ] BoundedUniformContinuousFun where
  toFun f := ⟨f.val.compContinuous ⟨fun x ↦ x - h, by fun_prop⟩,
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr <|
      ((BoundedContinuousFunction.mem_uniformContinuousSubmodule f.val).mp f.property).comp
        (uniformContinuous_id.sub uniformContinuous_const)⟩
  map_add' _ _ := Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ rfl
  norm_map' f := by
    change ‖f.val.compContinuous ⟨fun x ↦ x - h, _⟩‖ = ‖f.val‖
    refine le_antisymm (f.val.norm_compContinuous_le _) ?_
    calc ‖f.val‖ = ‖(f.val.compContinuous ⟨fun x ↦ x - h, by fun_prop⟩).compContinuous
          ⟨fun x ↦ x + h, by fun_prop⟩‖ := by congr 1; ext x; simp
      _ ≤ ‖f.val.compContinuous ⟨fun x ↦ x - h, by fun_prop⟩‖ :=
          BoundedContinuousFunction.norm_compContinuous_le _ _

/-- Isometric right-shift $C_0$-group `((bucShiftGroup g t f).val) x = f.val (x - g * t)` on
`BoundedUniformContinuousFun`. -/
def bucShiftGroup (g : ℝ) : StronglyContinuousGroup BoundedUniformContinuousFun where
  toFun t := (bucShiftLI (g * t)).toContinuousLinearMap
  map_zero' := by ext f x; change f.val (x - g * 0) = f.val x; simp
  map_add' s t := by
    ext f x; change f.val (x - g * (s + t)) = f.val (x - g * s - g * t); congr 1; ring
  continuousAt_zero' f := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp
      ((BoundedContinuousFunction.mem_uniformContinuousSubmodule f.val).mp f.property)
      (ε / 2) (half_pos hε); have hpos : 0 < |g| + 1 := by positivity
    refine ⟨η / (|g| + 1), div_pos hη hpos, fun {t} ht ↦ ?_⟩; rw [Real.dist_eq, sub_zero] at ht
    have hgt : |g * t| < η := by
      rw [abs_mul]; calc |g| * |t| ≤ (|g| + 1) * |t| := by gcongr; linarith
        _ < (|g| + 1) * (η / (|g| + 1)) := mul_lt_mul_of_pos_left ht hpos
        _ = η := mul_div_cancel₀ η hpos.ne'
    change dist ((bucShiftLI (g * t) f).val) ((bucShiftLI (g * 0) f).val) < ε
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
      (half_lt_self hε)
    have hdx : dist (x - g * t) (x - g * 0) < η := by
      simpa only [Real.dist_eq, mul_zero, sub_zero, sub_sub_cancel_left, abs_neg] using hgt
    exact (huc hdx).le

@[simp, grind =] theorem coe_bucShiftGroup_apply (g t : ℝ) (f : BoundedUniformContinuousFun)
    (x : ℝ) : (bucShiftGroup g t f).val x = f.val (x - g * t) := by rw [bucShiftGroup]; rfl

/-- Each operator of `bucShiftGroup` is an isometry on `BoundedUniformContinuousFun`. -/
@[grind =] theorem norm_bucShiftGroup_apply (g t : ℝ) (f : BoundedUniformContinuousFun) :
    ‖bucShiftGroup g t f‖ = ‖f‖ := (bucShiftLI (g * t)).norm_map f

/-- Every operator in `bucShiftGroup` has exact operator norm `1`. -/
@[simp, grind =] theorem norm_bucShiftGroup (g t : ℝ) : ‖bucShiftGroup g t‖ = 1 :=
  LinearIsometry.norm_toContinuousLinearMap _

/-- `bucShiftGroup` has the isometric two-sided growth bound `(0, 1)`. -/
theorem bucShiftGroup_hasGrowthBound (g : ℝ) : (bucShiftGroup g).HasGrowthBound 0 1 :=
  (bucShiftGroup g).hasGrowthBound_zero_one_iff.mpr fun t ↦ (norm_bucShiftGroup g t).le

/-! ### 6. Exact $C^1_{\mathrm{ub}}(\mathbb{R})$ generator characterization of `bucShiftGroup` -/

private lemma tendsto_bucShiftGroup_quot_of_hasDerivAt (g : ℝ)
    {f f' : BoundedUniformContinuousFun}
    (hf' : ∀ x : ℝ, HasDerivAt (f.val : ℝ → ℝ) (f'.val x) x) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (bucShiftGroup g t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 (-g • f')) := by
  refine ((bucShiftGroup g).toSemigroup.tendsto_average_orbit_zero (-g • f')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); congr 1
  rw [show ∫ u in Ioc 0 t, (bucShiftGroup g).toSemigroup.realOperator u (-g • f') =
      ∫ s in Ioc 0 t, bucShiftGroup g s (-g • f') from
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      DFunLike.congr_fun ((bucShiftGroup g).toSemigroup_realOperator_of_nonneg hs.1.le) _]
  apply Subtype.ext; apply BoundedContinuousFunction.ext; intro x
  rw [bucEvalCLM_integral (((bucShiftGroup g).continuous_orbit (-g • f')).integrableOn_Ioc) x]
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r : ℝ ↦ f.val (x - g * r)) ((-g) * f'.val (x - g * s)) s := by
    intro s _; have hlin : HasDerivAt (fun r : ℝ ↦ x - g * r) (-g) s :=
      (((hasDerivAt_const s x).sub ((hasDerivAt_id s).const_mul g)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (((hf' (x - g * s)).comp s hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (f'.val.continuous.comp (by fun_prop))).intervalIntegrable 0 t)
  rw [mul_zero, sub_zero, intervalIntegral.integral_of_le ht.le] at hftc
  have hsub_val : (bucShiftGroup g t f - f).val x = f.val (x - g * t) - f.val x := by
    change (bucShiftGroup g t f).val x - f.val x = _; rw [coe_bucShiftGroup_apply]
  rw [hsub_val, ← hftc]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; rw [coe_bucShiftGroup_apply]; rfl

/-- Any `f : BoundedUniformContinuousFun` with classical derivative everywhere in
`BoundedUniformContinuousFun` belongs to `(bucShiftGroup g).domain`. -/
theorem mem_bucShiftGroup_domain_of_hasDerivAt (g : ℝ) {f f' : BoundedUniformContinuousFun}
    (hf' : ∀ x : ℝ, HasDerivAt (f.val : ℝ → ℝ) (f'.val x) x) : f ∈ (bucShiftGroup g).domain :=
  ((bucShiftGroup g).mem_domain_iff_tendsto f).mpr
    ⟨-g • f', tendsto_bucShiftGroup_quot_of_hasDerivAt g hf'⟩

/-- **Generator evaluation on `C_{ub}(ℝ)`**: `(bucShiftGroup g).generator` maps `f` to `-g • f'`. -/
theorem bucShiftGroup_generator_apply (g : ℝ) {f f' : BoundedUniformContinuousFun}
    (hf' : ∀ x : ℝ, HasDerivAt (f.val : ℝ → ℝ) (f'.val x) x) :
    (bucShiftGroup g).generator ⟨f, by
      rw [StronglyContinuousGroup.generator_domain]
      exact mem_bucShiftGroup_domain_of_hasDerivAt g hf'⟩ = -g • f' :=
  (bucShiftGroup g).generator_eq_of_tendsto (mem_bucShiftGroup_domain_of_hasDerivAt g hf')
    (tendsto_bucShiftGroup_quot_of_hasDerivAt g hf')

/-- **Exact $C^1_{\mathrm{ub}}(\mathbb{R})$ generator domain characterization (`g ≠ 0`)**. -/
theorem mem_bucShiftGroup_domain_iff {g : ℝ} (hg : g ≠ 0) (f : BoundedUniformContinuousFun) :
    f ∈ (bucShiftGroup g).domain ↔
      ∃ f' : BoundedUniformContinuousFun, ∀ x : ℝ, HasDerivAt (f.val : ℝ → ℝ) (f'.val x) x := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, hf'⟩ ↦ mem_bucShiftGroup_domain_of_hasDerivAt g hf'⟩
  let U := bucShiftGroup g
  let w : BoundedUniformContinuousFun := U.generator ⟨f, by rw [U.generator_domain]; exact hf⟩
  refine ⟨(-g⁻¹) • w, fun x ↦ ?_⟩
  have heval0 : HasDerivAt (fun t : ℝ ↦ f.val (x - g * t)) (w.val x) 0 :=
    ((bucEvalCLM x).hasFDerivAt.comp_hasDerivAt 0 (U.hasDerivAt_zero ⟨f, hf⟩)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ coe_bucShiftGroup_apply g t f x)
  have hcomp := HasDerivAt.comp_of_eq x heval0
    (((hasDerivAt_id x).sub_const x).const_mul (-g⁻¹)) (by simp)
  rw [show ((fun t : ℝ ↦ f.val (x - g * t)) ∘ fun y : ℝ ↦ (-g⁻¹) * (id y - x)) = (f.val : ℝ → ℝ) by
    funext y; dsimp only [Function.comp_apply, id_eq]; congr 1; field_simp [hg]; ring] at hcomp
  exact hcomp.congr_deriv (by change w.val x * (-g⁻¹ * 1) = -g⁻¹ * w.val x; ring)

/-! ### 7. Scaling operator, cones, and half-line norm identity on $C_{\mathrm{ub}}(\mathbb{R})$ -/

/-- Bounded spatial scaling operator `((bucScaleCLM c α f).val) x = c * f.val (α * x)` on
`BoundedUniformContinuousFun` for arbitrary `c, α : ℝ`. -/
def bucScaleCLM (c α : ℝ) : BoundedUniformContinuousFun →L[ℝ] BoundedUniformContinuousFun :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨c • f.val.compContinuous ⟨fun x ↦ α * x, by fun_prop⟩,
        (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr <|
          (((BoundedContinuousFunction.mem_uniformContinuousSubmodule f.val).mp f.property).comp
            (uniformContinuous_id.const_smul α)).const_smul c⟩
      map_add' := fun _ _ ↦ Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by
        simp [mul_left_comm] } |c| (fun f ↦ by
      change ‖c • f.val.compContinuous ⟨fun x ↦ α * x, _⟩‖ ≤ |c| * ‖f.val‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (f.val.norm_compContinuous_le _) (abs_nonneg c))

@[simp, grind =] theorem coe_bucScaleCLM_apply (c α : ℝ) (f : BoundedUniformContinuousFun) (x : ℝ) :
    (bucScaleCLM c α f).val x = c * f.val (α * x) := by rw [bucScaleCLM]; rfl

private lemma norm_bucScaleCLM_le (c α : ℝ) : ‖bucScaleCLM c α‖ ≤ |c| :=
  LinearMap.mkContinuous_norm_le _ (abs_nonneg c) _

/-- When `α ≠ 0`, `bucScaleCLM c α` scales the supremum norm of every `f` by `|c|`. -/
theorem norm_bucScaleCLM_apply {α : ℝ} (c : ℝ) (hα : α ≠ 0) (f : BoundedUniformContinuousFun) :
    ‖bucScaleCLM c α f‖ = |c| * ‖f‖ := by
  refine le_antisymm ((bucScaleCLM c α).le_of_opNorm_le (norm_bucScaleCLM_le c α) f) ?_
  have hinv : bucScaleCLM 1 α⁻¹ (bucScaleCLM c α f) = c • f := by
    apply Subtype.ext; apply BoundedContinuousFunction.ext; intro x
    change 1 * (bucScaleCLM c α f).val (α⁻¹ * x) = c * f.val x
    rw [coe_bucScaleCLM_apply, one_mul, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  calc |c| * ‖f‖ = ‖bucScaleCLM 1 α⁻¹ (bucScaleCLM c α f)‖ := by
          rw [hinv, norm_smul, Real.norm_eq_abs]
    _ ≤ |1| * ‖bucScaleCLM c α f‖ :=
        (bucScaleCLM 1 α⁻¹).le_of_opNorm_le (norm_bucScaleCLM_le 1 α⁻¹) _
    _ = ‖bucScaleCLM c α f‖ := by simp

/-- Exact operator norm `‖bucScaleCLM c α‖ = |c|` on `BoundedUniformContinuousFun`. -/
@[simp, grind =] theorem norm_bucScaleCLM (c α : ℝ) : ‖bucScaleCLM c α‖ = |c| := by
  refine le_antisymm (norm_bucScaleCLM_le c α) ?_
  have hval : |(bucScaleCLM c α bucConstOne).val 0| = |c| := by
    rw [coe_bucScaleCLM_apply]; simp [bucConstOne]
  calc |c| = |(bucScaleCLM c α bucConstOne).val 0| := hval.symm
    _ ≤ ‖bucScaleCLM c α bucConstOne‖ := (bucScaleCLM c α bucConstOne).val.norm_coe_le_norm 0
    _ ≤ ‖bucScaleCLM c α‖ * ‖bucConstOne‖ := (bucScaleCLM c α).le_opNorm bucConstOne
    _ = ‖bucScaleCLM c α‖ := by rw [norm_bucConstOne, mul_one]

/-- Closed convex cone `{f : BoundedUniformContinuousFun | ∀ x : ℝ, 0 ≤ f.val x}`. -/
def bucNonnegCone : Set BoundedUniformContinuousFun := {f | ∀ x : ℝ, 0 ≤ f.val x}

theorem bucNonnegCone_def :
    bucNonnegCone = {f : BoundedUniformContinuousFun | ∀ x : ℝ, 0 ≤ f.val x} := by
  rw [bucNonnegCone]

@[simp, grind =] theorem mem_bucNonnegCone_iff (f : BoundedUniformContinuousFun) :
    f ∈ bucNonnegCone ↔ ∀ x : ℝ, 0 ≤ f.val x := by rw [bucNonnegCone, Set.mem_ofPred_eq]

/-- The zero function belongs to `bucNonnegCone`. -/
theorem zero_mem_bucNonnegCone : (0 : BoundedUniformContinuousFun) ∈ bucNonnegCone :=
  fun _ ↦ le_rfl

/-- `bucNonnegCone` is closed in `BoundedUniformContinuousFun`. -/
theorem isClosed_bucNonnegCone : IsClosed bucNonnegCone := by
  rw [show bucNonnegCone = ⋂ x : ℝ, bucEvalCLM x ⁻¹' Ici 0 by ext f; simp [mem_bucNonnegCone_iff]]
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage (bucEvalCLM x).continuous

/-- `bucNonnegCone` is closed under addition. -/
theorem add_mem_bucNonnegCone {f g : BoundedUniformContinuousFun}
    (hf : f ∈ bucNonnegCone) (hg : g ∈ bucNonnegCone) : f + g ∈ bucNonnegCone :=
  fun x ↦ add_nonneg (hf x) (hg x)

/-- `bucNonnegCone` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_bucNonnegCone {r : ℝ} (hr : 0 ≤ r) {f : BoundedUniformContinuousFun}
    (hf : f ∈ bucNonnegCone) : r • f ∈ bucNonnegCone := fun x ↦ mul_nonneg hr (hf x)

/-- `bucNonnegCone` is convex over `ℝ`. -/
theorem convex_bucNonnegCone : Convex ℝ bucNonnegCone := fun _ hf _ hg _ _ ha hb _ ↦
  add_mem_bucNonnegCone (smul_mem_bucNonnegCone ha hf) (smul_mem_bucNonnegCone hb hg)

/-- `bucShiftGroup` preserves `bucNonnegCone` at every real time `t`. -/
theorem bucShiftGroup_mem_bucNonnegCone (g t : ℝ) {f : BoundedUniformContinuousFun}
    (hf : f ∈ bucNonnegCone) : bucShiftGroup g t f ∈ bucNonnegCone :=
  fun x ↦ by rw [coe_bucShiftGroup_apply]; exact hf (x - g * t)

/-- `bucScaleCLM c α` preserves `bucNonnegCone` when `0 ≤ c`. -/
theorem bucScaleCLM_mem_bucNonnegCone {c : ℝ} (hc : 0 ≤ c) (α : ℝ)
    {f : BoundedUniformContinuousFun} (hf : f ∈ bucNonnegCone) :
    bucScaleCLM c α f ∈ bucNonnegCone :=
  fun x ↦ by rw [coe_bucScaleCLM_apply]; exact mul_nonneg hc (hf (α * x))

/-- Closed submodule of `BoundedUniformContinuousFun` vanishing on `(-∞, 0]`. -/
def bucSupportIciZeroSubmodule : Submodule ℝ BoundedUniformContinuousFun where
  carrier := {f | ∀ x ≤ 0, f.val x = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg x hx := by change f.val x + g.val x = 0; rw [hf x hx, hg x hx, add_zero]
  smul_mem' r {f} hf x hx := by change r * f.val x = 0; rw [hf x hx, mul_zero]

@[simp, grind =] theorem mem_bucSupportIciZeroSubmodule_iff (f : BoundedUniformContinuousFun) :
    f ∈ bucSupportIciZeroSubmodule ↔ ∀ x ≤ 0, f.val x = 0 := by
  rw [bucSupportIciZeroSubmodule]; rfl

/-- By continuity at `0`, vanishing on `(-∞, 0]` is equivalent to vanishing on `(-∞, 0)`. -/
theorem mem_bucSupportIciZeroSubmodule_iff_lt (f : BoundedUniformContinuousFun) :
    f ∈ bucSupportIciZeroSubmodule ↔ ∀ x < 0, f.val x = 0 := by
  rw [mem_bucSupportIciZeroSubmodule_iff]; refine ⟨fun hf x hx ↦ hf x hx.le, fun hf x hx ↦ ?_⟩
  have heq : EqOn (f.val : ℝ → ℝ) 0 (closure (Iio (0 : ℝ))) :=
    EqOn.closure (fun y hy ↦ hf y hy) f.val.continuous continuous_const
  rw [closure_Iio] at heq; exact heq hx

/-- `bucSupportIciZeroSubmodule` is closed in `BoundedUniformContinuousFun`. -/
theorem isClosed_bucSupportIciZeroSubmodule :
    IsClosed (bucSupportIciZeroSubmodule : Set BoundedUniformContinuousFun) := by
  rw [show (bucSupportIciZeroSubmodule : Set BoundedUniformContinuousFun) =
      ⋂ x : {x : ℝ // x ≤ 0}, bucEvalCLM x.val ⁻¹' {0} by
    ext f; simp [mem_bucSupportIciZeroSubmodule_iff]]
  exact isClosed_iInter fun x ↦ isClosed_singleton.preimage (bucEvalCLM x.val).continuous

/-- Every `f ∈ bucSupportIciZeroSubmodule` satisfies `f.val 0 = 0`. -/
theorem apply_zero_of_mem_bucSupportIciZeroSubmodule {f : BoundedUniformContinuousFun}
    (hf : f ∈ bucSupportIciZeroSubmodule) : f.val 0 = 0 :=
  (mem_bucSupportIciZeroSubmodule_iff f).mp hf 0 le_rfl

/-- Right shifts `bucShiftGroup g t` (`0 ≤ g`, `0 ≤ t`) preserve `bucSupportIciZeroSubmodule`. -/
theorem bucShiftGroup_mem_bucSupportIciZeroSubmodule {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    {f : BoundedUniformContinuousFun} (hf : f ∈ bucSupportIciZeroSubmodule) :
    bucShiftGroup g t f ∈ bucSupportIciZeroSubmodule := by
  rw [mem_bucSupportIciZeroSubmodule_iff] at hf ⊢
  intro x hx; rw [coe_bucShiftGroup_apply]; exact hf (x - g * t) (by linarith [mul_nonneg hg ht])

/-- Dilations `bucScaleCLM c α` (`0 ≤ α`) preserve `bucSupportIciZeroSubmodule`. -/
theorem bucScaleCLM_mem_bucSupportIciZeroSubmodule (c : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {f : BoundedUniformContinuousFun} (hf : f ∈ bucSupportIciZeroSubmodule) :
    bucScaleCLM c α f ∈ bucSupportIciZeroSubmodule := by
  rw [mem_bucSupportIciZeroSubmodule_iff] at hf ⊢; intro x hx
  rw [coe_bucScaleCLM_apply, hf (α * x) (mul_nonpos_of_nonneg_of_nonpos hα hx), mul_zero]

/-- The image `(fun x ↦ |f.val x|) '' Set.Ici 0` is nonempty for `f : BoundedUniformContinuousFun`.
-/
theorem nonempty_image_abs_Ici_zero (f : BoundedUniformContinuousFun) :
    ((fun x : ℝ ↦ |f.val x|) '' Ici 0).Nonempty := ⟨|f.val 0|, 0, mem_Ici.mpr le_rfl, rfl⟩

/-- The image `(fun x ↦ |f.val x|) '' Set.Ici 0` is bounded above by `‖f‖`. -/
theorem bddAbove_image_abs_Ici_zero (f : BoundedUniformContinuousFun) :
    BddAbove ((fun x : ℝ ↦ |f.val x|) '' Ici 0) :=
  ⟨‖f‖, by rintro _ ⟨x, _, rfl⟩; exact f.val.norm_coe_le_norm x⟩

/-- **Half-line supremum norm identity**: for `f ∈ bucSupportIciZeroSubmodule`,
`‖f‖ = sSup ((fun x : ℝ ↦ |f.val x|) '' Set.Ici 0)`. -/
theorem norm_eq_sSup_Ici_zero_of_mem_bucSupportIciZeroSubmodule {f : BoundedUniformContinuousFun}
    (hf : f ∈ bucSupportIciZeroSubmodule) :
    ‖f‖ = sSup ((fun x : ℝ ↦ |f.val x|) '' Ici 0) := by
  set S := (fun x : ℝ ↦ |f.val x|) '' Ici 0
  have h0S : 0 ≤ sSup S := (abs_nonneg (f.val 0)).trans
    (le_csSup (bddAbove_image_abs_Ici_zero f) ⟨0, mem_Ici.mpr le_rfl, rfl⟩)
  refine le_antisymm ?_ (csSup_le (nonempty_image_abs_Ici_zero f) <| by
    rintro _ ⟨x, _, rfl⟩; exact f.val.norm_coe_le_norm x)
  change ‖f.val‖ ≤ sSup S; refine (BoundedContinuousFunction.norm_le h0S).mpr fun x ↦ ?_
  rcases le_or_gt 0 x with hx | hx
  · exact le_csSup (bddAbove_image_abs_Ici_zero f) ⟨x, hx, rfl⟩
  · rw [Real.norm_eq_abs, (mem_bucSupportIciZeroSubmodule_iff f).mp hf x hx.le, abs_zero]; exact h0S

end OperatorSemigroup

end
