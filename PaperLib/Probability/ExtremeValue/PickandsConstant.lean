module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.Gaussian.Extreme.PickandsConstant
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.Gaussian.DyadicChaining
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.StochasticProcess.TwoSidedFbm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Pickands Constants for Fractional Brownian Motion

Develops the full first-principles theory of the Pickands window functional
`pickandsConstWindow α T` and the canonical upstream Pickands constant `pickandsConst α`
(from `PaperLib.Probability.Gaussian.Extreme.PickandsConstant`) for Hurst index `H = α / 2`
(`0 < α ≤ 2`) strictly under standard Lean axioms:

* Law independence and stationary-increment shift invariance (`pickandsConstWindow_eq_integral`,
  `pickandsConstWindow_eq_integral_shift`) and layer-cake tail-integral formulas
  (`pickandsConstWindow_eq_one_add_integral`, `pickandsConstWindow_eq_integral_tail`).
* Identification with the upstream finite-horizon functional `pickandsHorizon`
  (`pickandsConstWindow_eq_pickandsHorizon`), subadditivity via Gaussian exponential tilting
  (`pickandsConstWindow_add_le`), infimum representation (`pickandsConst_eq_sInf`), Fekete limit
  (`tendsto_pickandsConstWindow_div`), and strict positivity (`zero_lt_pickandsConst`).
* Exact classical values at `α = 2` (`pickandsConstWindow_two`, complementing upstream
  `pickandsConst_two`) and `α = 1` (`pickandsConstWindow_one_eq_one_add_integral`,
  `pickandsConst_one`).

## References

* J. Pickands III, *Upcrossing probabilities for stationary Gaussian processes*, Trans. Amer.
  Math. Soc. **145** (1969), 51–73.
* M. R. Leadbetter, G. Lindgren, H. Rootzén, *Extremes and Related Properties of Random
  Sequences and Processes*, Springer, 1983.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Amer. Math. Soc., 1996.
* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Finite-dimensional Gaussian law equality, measurability, and exponential tilting -/

private lemma measurable_finset_sup' {ι α : Type*} {s : Finset ι} (hs : s.Nonempty)
    [MeasurableSpace α] {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  rw [show (fun x ↦ s.sup' hs fun i ↦ f i x) = s.sup' hs f from
    funext fun x ↦ (Finset.sup'_apply hs f x).symm]
  exact Finset.measurable_sup' hs hf

private lemma aemeasurable_univ_sup' {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (hne : (Finset.univ : Finset ι).Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ Finset.univ.sup' hne fun i ↦ f i ω) P :=
  (measurable_finset_sup' hne (f := fun i (x : ι → ℝ) ↦ x i)
    fun i _ ↦ measurable_pi_apply i).comp_aemeasurable (AEMeasurable.of_eval hf)

private lemma isGaussianProcess_sum_elim_fbm {ι τ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : τ → Ω → ℝ} (hB : IsGaussianProcess B P) (c : ℝ) (a : τ) (t : ι → τ) :
    IsGaussianProcess (Sum.elim (fun _ : Unit ↦ fun ω ↦ c * B a ω)
      (fun i ω ↦ c * (B (t i) ω - B a ω))) P := by
  classical
  let p (I : Finset τ) (x : I) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) x
  refine hB.of_isGaussianProcess fun u ↦ ?_
  cases u with
  | inl _ =>
    exact ⟨{a}, c • p {a} ⟨a, by simp⟩, fun _ ↦ by simp [p, ContinuousLinearMap.proj_apply]⟩
  | inr i =>
    exact ⟨{t i, a}, c • (p {t i, a} ⟨t i, by simp⟩ - p {t i, a} ⟨a, by simp⟩),
      fun _ ↦ by simp [p, ContinuousLinearMap.proj_apply]⟩

private lemma hasGaussianLaw_eval_finite {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω]
    {P : Measure Ω} {W : κ → Ω → ℝ} (hW : IsGaussianProcess W P) :
    HasGaussianLaw (fun ω k ↦ W k ω) P := by
  have := Fintype.ofFinite κ
  exact (hW.hasGaussianLaw Finset.univ).map_of_measurable
    (ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ↥(Finset.univ : Finset κ) ↦ ℝ) ⟨k, Finset.mem_univ k⟩) (by fun_prop)

private lemma map_eq_of_isGaussianProcess_finite {κ Ω₁ Ω₂ : Type*} [Finite κ]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω₁} {Q : Measure Ω₂}
    {U : κ → Ω₁ → ℝ} {V : κ → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hmean : ∀ k : κ, ∫ ω, U k ω ∂P = ∫ ω, V k ω ∂Q)
    (hcov : ∀ i j : κ, cov[U i, U j; P] = cov[V i, V j; Q]) :
    P.map (fun ω k ↦ U k ω) = Q.map (fun ω k ↦ V k ω) := by
  classical
  have := Fintype.ofFinite κ
  have := hU.isProbabilityMeasure; have := hV.isProbabilityMeasure
  have hUg := hasGaussianLaw_eval_finite hU; have hVg := hasGaussianLaw_eval_finite hV
  have := hUg.isGaussian_map; have := hVg.isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [hUg.charFunDual_map_eq, hVg.charFunDual_map_eq]
  have hdecomp (x : κ → ℝ) : L x = ∑ k : κ, L (Pi.single k 1) * x k := by
    conv_lhs => rw [show x = ∑ k : κ, x k • Pi.single k (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hL_U : (L ∘ fun ω k ↦ U k ω) = fun ω ↦ ∑ i : κ, L (Pi.single i 1) * U i ω :=
    funext fun _ ↦ hdecomp _
  have hL_V : (L ∘ fun ω k ↦ V k ω) = fun ω ↦ ∑ i : κ, L (Pi.single i 1) * V i ω :=
    funext fun _ ↦ hdecomp _
  have hE : ∫ ω, (L ∘ fun ω k ↦ U k ω) ω ∂P = ∫ ω, (L ∘ fun ω k ↦ V k ω) ω ∂Q := by
    rw [hL_U, hL_V,
      integral_finsetSum _ fun i _ ↦ (hU.hasGaussianLaw_eval i).integrable.const_mul _,
      integral_finsetSum _ fun i _ ↦ (hV.hasGaussianLaw_eval i).integrable.const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_const_mul, hmean i]
  have hV_eq : Var[L ∘ fun ω k ↦ U k ω; P] = Var[L ∘ fun ω k ↦ V k ω; Q] := by
    rw [← covariance_self (L.continuous.measurable.comp_aemeasurable hUg.aemeasurable),
      ← covariance_self (L.continuous.measurable.comp_aemeasurable hVg.aemeasurable), hL_U, hL_V,
      covariance_fun_sum_fun_sum (fun i ↦ (hU.hasGaussianLaw_eval i).memLp_two.const_mul _)
        (fun j ↦ (hU.hasGaussianLaw_eval j).memLp_two.const_mul _),
      covariance_fun_sum_fun_sum (fun i ↦ (hV.hasGaussianLaw_eval i).memLp_two.const_mul _)
        (fun j ↦ (hV.hasGaussianLaw_eval j).memLp_two.const_mul _)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right, hcov i j]
  rw [hE, hV_eq]

private lemma lintegral_exp_tilt_gaussianReal (v : ℝ≥0) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ g, ENNReal.ofReal (exp (g - (v : ℝ) / 2)) * h g ∂gaussianReal 0 v =
      ∫⁻ g, h (g + (v : ℝ)) ∂gaussianReal 0 v := by
  have hZ : ∫ x, exp (1 * x) ∂gaussianReal 0 v = exp ((v : ℝ) / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
  have htilt := MeasureTheory.lintegral_tilted (μ := gaussianReal 0 v) (fun g ↦ (1 : ℝ) * g) h
  rw [TauCeti.Probability.gaussianReal_tilted_mul 0 v 1, zero_add, mul_one, hZ,
    show gaussianReal (v : ℝ) v = (gaussianReal 0 v).map (· + (v : ℝ)) by
      rw [gaussianReal_map_add_const, zero_add], lintegral_map hh (by fun_prop)] at htilt
  refine (lintegral_congr fun _ ↦ by rw [exp_sub]).trans ?_
  simpa only [one_mul] using htilt.symm

/-- **Finite-dimensional Gaussian exponential tilting** (`lintegral` form): for a centered
Gaussian family `(G, (X_i)_{i ∈ κ})` and any measurable `F : (κ → ℝ) → ℝ≥0∞`,
`∫⁻ exp (G - Var[G]/2) * F(X) = ∫⁻ F(X + Cov(X, G))`. -/
private lemma lintegral_exp_tilt_gaussian_finite {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℝ} {X : κ → Ω → ℝ}
    (hGX : IsGaussianProcess (Sum.elim (fun _ : Unit ↦ G) X) P)
    (hG0 : ∫ ω, G ω ∂P = 0) {F : (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ENNReal.ofReal (exp (G ω - Var[G; P] / 2)) * F (fun i ↦ X i ω) ∂P =
      ∫⁻ ω, F (fun i ↦ X i ω + cov[X i, G; P]) ∂P := by
  have : IsProbabilityMeasure P := hGX.isProbabilityMeasure
  have hG_law : HasGaussianLaw G P := hGX.hasGaussianLaw_eval (Sum.inl ())
  have hG_map : P.map G = gaussianReal 0 Var[G; P].toNNReal := by
    rw [hG_law.map_eq_gaussianReal, hG0]
  rcases eq_or_lt_of_le (variance_nonneg G P) with hvar0 | hvar_pos
  · have hG_ae : G =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (ae_eq_integral_of_variance_eq_zero hG_law.memLp_two hvar0.symm).mono fun _ hω ↦ by
        simpa [hG0] using hω
    have hcov0 (i : κ) : cov[X i, G; P] = 0 := by
      rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hG_ae, covariance_const_right]
    exact lintegral_congr_ae (hG_ae.mono fun _ hω ↦ by simp [hω, ← hvar0, hcov0])
  · set v : ℝ := Var[G; P]; have hv : Var[G; P] ≠ 0 := hvar_pos.ne'
    let c : κ → ℝ := fun i ↦ cov[X i, G; P] / v
    let R : κ → Ω → ℝ := fun i ω ↦ X i ω - c i * G ω
    have hGR_proc : IsGaussianProcess (Sum.elim (fun _ : Unit ↦ G) R) P := by
      classical
      let p (I : Finset (Unit ⊕ κ)) (x : I) :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) x
      refine hGX.of_isGaussianProcess fun s ↦ ?_
      cases s with
      | inl u => exact ⟨{Sum.inl u}, p {Sum.inl u} ⟨Sum.inl u, by simp⟩, fun _ ↦ rfl⟩
      | inr i =>
        let I : Finset (Unit ⊕ κ) := {Sum.inl (), Sum.inr i}
        exact ⟨I, p I ⟨Sum.inr i, by simp [I]⟩ - c i • p I ⟨Sum.inl (), by simp [I]⟩,
          fun _ ↦ by simp [p, R, ContinuousLinearMap.proj_apply]⟩
    have hGR_law : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ G ω, fun i : κ ↦ R i ω)) P :=
      (hasGaussianLaw_eval_finite hGR_proc).map_of_measurable
        ((ContinuousLinearMap.pi fun u : Unit ↦ ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Unit ⊕ κ ↦ ℝ) (.inl u)).prod
          (ContinuousLinearMap.pi fun i : κ ↦ ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Unit ⊕ κ ↦ ℝ) (.inr i))) (by fun_prop)
    have hind : IndepFun G (fun ω i ↦ R i ω) P := by
      refine (hGR_law.indepFun_of_covariance_eval fun _ i ↦ ?_).comp
        (measurable_pi_apply ()) measurable_id
      change cov[G, fun ω ↦ X i ω - c i * G ω; P] = 0
      have hXi : MemLp (X i) 2 P := (hGX.hasGaussianLaw_eval (Sum.inr i)).memLp_two
      have hGm := hG_law.memLp_two
      rw [covariance_fun_sub_right hGm hXi (hGm.const_mul (c i)),
        covariance_const_mul_right, covariance_self hGm.aemeasurable, covariance_comm]
      dsimp [c, v]; field_simp [hv]; ring
    have hR_meas : AEMeasurable (fun ω i ↦ R i ω) P :=
      (hasGaussianLaw_eval_finite (hGR_proc.comp_right Sum.inr)).aemeasurable
    have hprod_map := (indepFun_iff_map_prod_eq_prod_map_map hG_law.aemeasurable hR_meas).mp hind
    let φ : ℝ × (κ → ℝ) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (exp (p.1 - v / 2)) * F (fun i ↦ p.2 i + c i * p.1)
    let ψ : ℝ × (κ → ℝ) → ℝ≥0∞ := fun p ↦ F (fun i ↦ p.2 i + c i * p.1 + cov[X i, G; P])
    have hφ : Measurable φ :=
      (by fun_prop : Measurable fun p : ℝ × (κ → ℝ) ↦ ENNReal.ofReal (exp (p.1 - v / 2))).mul
        (hF.comp (Measurable.of_eval fun i ↦ by fun_prop))
    have hψ : Measurable ψ := hF.comp (Measurable.of_eval fun i ↦ by fun_prop)
    have h1 := lintegral_map' hφ.aemeasurable (hG_law.aemeasurable.prodMk hR_meas)
    have h2 := lintegral_map' hψ.aemeasurable (hG_law.aemeasurable.prodMk hR_meas)
    rw [hprod_map, lintegral_prod_symm _ hφ.aemeasurable] at h1
    rw [hprod_map, lintegral_prod_symm _ hψ.aemeasurable] at h2
    refine (lintegral_congr fun _ ↦ by dsimp [φ, R]; congr 2; ext i; ring).trans
      (h1.symm.trans ((lintegral_congr fun r ↦ ?_).trans
        (h2.trans (lintegral_congr fun _ ↦ by dsimp [ψ, R]; congr 1; ext i; ring))))
    rw [hG_map]
    have htilt := lintegral_exp_tilt_gaussianReal v.toNNReal
      (h := fun g : ℝ ↦ F (fun i ↦ r i + c i * g))
      (hF.comp (Measurable.of_eval fun i ↦ by fun_prop))
    rw [Real.coe_toNNReal v hvar_pos.le] at htilt; rw [htilt]
    exact lintegral_congr fun _ ↦ by
      dsimp [ψ]; congr 1; ext i; dsimp [c]; field_simp [hv]; ring

/-! ### Canonical Pickands window functional and law independence -/

/-- The drifted fractional Brownian supremum
`sup_{t ∈ [0, T]} (√2 * B(t) - t ^ α)` for `α, T : ℝ` and a process `B : ℝ≥0 → Ω → ℝ`. -/
def pickandsDriftSup {Ω : Type*} (α : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) '' Icc 0 T)

/-- Unapplied definitional formula for `ProbabilityTheory.pickandsDriftSup`. -/
theorem pickandsDriftSup_def {Ω : Type*} :
    @pickandsDriftSup Ω = fun α B T ω ↦
      sSup ((fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) '' Icc 0 T) := by rfl

/-- Evaluation formula for `ProbabilityTheory.pickandsDriftSup`. -/
@[simp, grind =]
theorem pickandsDriftSup_apply {Ω : Type*} (α : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ) (ω : Ω) :
    pickandsDriftSup α B T ω =
      sSup ((fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) '' Icc 0 T) := by rfl

/-- The canonical Pickands window functional
`H_α(T) = E[exp (sup_{t ∈ [0, T]} (√2 B(t) - t ^ α))]` for `0 < α ≤ 2` and `T ≥ 0`, realized
via the canonical continuous fractional Brownian motion from
`exists_continuous_isFractionalBrownianMotion`. Outside `0 < α ≤ 2` it returns `0`; for
`0 < α ≤ 2` and `T < 0` it returns `1`. -/
def pickandsConstWindow (α T : ℝ) : ℝ :=
  if h : 0 < α ∧ α ≤ 2 then
    if 0 ≤ T then
      let hw := exists_continuous_isFractionalBrownianMotion
        (H := α / 2) (by linarith [h.1]) (by linarith [h.2])
      ∫ ω, exp (pickandsDriftSup α hw.choose_spec.choose_spec.choose T ω) ∂hw.choose
    else 1
  else 0

/-- Unapplied definitional formula for `ProbabilityTheory.pickandsConstWindow`. -/
theorem pickandsConstWindow_def :
    pickandsConstWindow = fun α T ↦
      if h : 0 < α ∧ α ≤ 2 then
        if 0 ≤ T then
          let hw := exists_continuous_isFractionalBrownianMotion
            (H := α / 2) (by linarith [h.1]) (by linarith [h.2])
          ∫ ω, exp (pickandsDriftSup α hw.choose_spec.choose_spec.choose T ω) ∂hw.choose
        else 1
      else 0 := by rfl

private lemma continuousOn_pickandsDrift {Ω : Type*} {α : ℝ} (hα : 0 < α)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (B · ω)) (a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) (Icc a b) :=
  ((continuous_const.mul (hcont.comp continuous_real_toNNReal)).sub
    (Real.continuous_rpow_const hα.le)).continuousOn

private lemma continuousOn_pickandsDrift_shift {Ω : Type*} {α : ℝ} (hα : 0 < α)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (B · ω)) (a b : ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ Real.sqrt 2 * (B t.toNNReal ω - B a.toNNReal ω) - (t - a) ^ α) (Icc a b) :=
  ((continuous_const.mul ((hcont.comp continuous_real_toNNReal).sub continuous_const)).sub
    ((Real.continuous_rpow_const hα.le).comp (continuous_id.sub continuous_const))).continuousOn

private lemma sSup_image_Icc_eq_iSup_dyadic_gen {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    sSup (f '' Icc a b) =
      ⨆ m : ℕ, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
        f (dyadicGridPoint a b m j)) := by
  have hbdd : BddAbove (f '' Icc a b) := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  let sup_m (m : ℕ) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ m + 1) ↦ f (dyadicGridPoint a b m j)
  have hle (m : ℕ) : sup_m m ≤ sSup (f '' Icc a b) :=
    Finset.sup'_le _ _ fun j _ ↦ le_csSup hbdd ⟨_, dyadicGridPoint_mem_Icc hab m j, rfl⟩
  have hbdd_sup : BddAbove (range sup_m) := ⟨_, by rintro _ ⟨m, rfl⟩; exact hle m⟩
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr hab).image f) ?_) (ciSup_le hle)
  rintro _ ⟨t, ht, rfl⟩
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    refine le_trans ?_ (le_ciSup hbdd_sup 0)
    simpa only [sup_m, dyadicGridPoint_zero t t 0] using Finset.le_sup'
      (fun j : Fin (2 ^ 0 + 1) ↦ f (dyadicGridPoint t t 0 j))
      (Finset.mem_univ ⟨0, Nat.succ_pos _⟩)
  · rw [Metric.continuousOn_iff] at hf
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hdist⟩ := hf t ht ε hε
    have hsub : 0 < b - a := sub_pos.mpr hab_lt
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ hsub) (by norm_num : (1 / 2 : ℝ) < 1)
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    set u : ℝ := (t - a) / (b - a) * (2 : ℝ) ^ m
    have hu0 : 0 ≤ u := by have := ht.1; positivity
    have hu1 : u ≤ (2 : ℝ) ^ m := by
      simpa [u] using mul_le_mul_of_nonneg_right
        ((div_le_one hsub).mpr (by linarith [ht.2])) h2m.le
    let j : Fin (2 ^ m + 1) :=
      ⟨⌊u⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by exact_mod_cast hu1))⟩
    have hstep : (b - a) / (2 : ℝ) ^ m < δ := by
      rw [one_div, inv_pow, lt_div_iff₀ hsub] at hm; rw [div_lt_iff₀ h2m]
      linarith [show (b - a) = (2 : ℝ) ^ m * ((b - a) * ((2 : ℝ) ^ m)⁻¹) by field_simp [h2m.ne'],
        mul_lt_mul_of_pos_left hm h2m]
    have hdist_j : dist (dyadicGridPoint a b m j) t < δ := by
      rw [Real.dist_eq, dyadicGridPoint_apply,
        show a + (b - a) * (j : ℝ) / (2 : ℝ) ^ m - t =
            ((⌊u⌋₊ : ℝ) - u) * ((b - a) / (2 : ℝ) ^ m) by
          dsimp [j, u]; field_simp [hsub.ne', h2m.ne']; ring,
        abs_mul, abs_of_pos (div_pos hsub h2m)]
      have habs : |(⌊u⌋₊ : ℝ) - u| < 1 :=
        abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one u], by linarith [Nat.floor_le hu0]⟩
      linarith [mul_le_mul_of_nonneg_right habs.le (div_pos hsub h2m).le]
    have hfc := hdist _ (dyadicGridPoint_mem_Icc hab m j) hdist_j
    rw [Real.dist_eq] at hfc
    linarith [(abs_lt.mp hfc).1, (Finset.le_sup' (fun i ↦ f (dyadicGridPoint a b m i))
      (Finset.mem_univ j)).trans (le_ciSup hbdd_sup m)]

private lemma dyadicGridPoint_mono_sup' {a b : ℝ} (f : ℝ → ℝ) :
    Monotone (fun m : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
        f (dyadicGridPoint a b m j))) := monotone_nat_of_le_succ fun m ↦ by
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  let j' : Fin (2 ^ (m + 1) + 1) := ⟨2 * j.val, by have := j.isLt; rw [pow_succ]; omega⟩
  rw [show dyadicGridPoint a b m j = dyadicGridPoint a b (m + 1) j' by
    simp only [dyadicGridPoint_apply, j', Nat.cast_mul, Nat.cast_ofNat, pow_succ]; field_simp]
  exact Finset.le_sup' (fun i ↦ f (dyadicGridPoint a b (m + 1) i)) (Finset.mem_univ j')

private lemma aemeasurable_sSup_dyadic_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX_meas : ∀ t ∈ Icc a b, AEMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b)) :
    AEMeasurable (fun ω ↦ sSup ((fun t ↦ X t ω) '' Icc a b)) P :=
  (AEMeasurable.iSup fun m ↦ aemeasurable_univ_sup' Finset.univ_nonempty
    fun j : Fin (2 ^ m + 1) ↦ hX_meas _ (dyadicGridPoint_mem_Icc hab m j)).congr
    (hcont.mono fun _ hω ↦ (sSup_image_Icc_eq_iSup_dyadic_gen hab hω).symm)

private lemma lintegral_exp_sSup_eq_iSup_dyadic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX_meas : ∀ t ∈ Icc a b, AEMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b)) :
    ∫⁻ ω, ENNReal.ofReal (exp (sSup ((fun t ↦ X t ω) '' Icc a b))) ∂P =
      ⨆ m : ℕ, ∫⁻ ω, ENNReal.ofReal (exp (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (2 ^ m + 1) ↦ X (dyadicGridPoint a b m j) ω))) ∂P := by
  let g (m : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (exp (Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin (2 ^ m + 1) ↦ X (dyadicGridPoint a b m j) ω))
  rw [← lintegral_iSup' (f := g) (fun m ↦
        (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.comp_aemeasurable
          (aemeasurable_univ_sup' Finset.univ_nonempty fun j ↦
            hX_meas _ (dyadicGridPoint_mem_Icc hab m j)))
      (.of_forall fun ω _ _ hm ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (dyadicGridPoint_mono_sup' (fun t ↦ X t ω) hm)))]
  refine lintegral_congr_ae (hcont.mono fun ω hω ↦ ?_)
  dsimp only; rw [sSup_image_Icc_eq_iSup_dyadic_gen hab hω]
  refine tendsto_nhds_unique
    (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
      (tendsto_atTop_ciSup (dyadicGridPoint_mono_sup' (fun t ↦ X t ω)) ?_))
    (tendsto_atTop_iSup fun _ _ hm ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (dyadicGridPoint_mono_sup' (fun t ↦ X t ω) hm)))
  refine ⟨sSup ((fun t ↦ X t ω) '' Icc a b), ?_⟩
  rintro _ ⟨m, rfl⟩
  exact Finset.sup'_le _ _ fun j _ ↦ le_csSup
    (isCompact_Icc.image_of_continuousOn hω).bddAbove ⟨_, dyadicGridPoint_mem_Icc hab m j, rfl⟩

private lemma integral_exp_eq_of_lintegral_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f : Ω₁ → ℝ} {g : Ω₂ → ℝ}
    (hf : Integrable (fun ω ↦ exp (f ω)) P₁) (hg : Integrable (fun ω ↦ exp (g ω)) P₂)
    (h : ∫⁻ ω, ENNReal.ofReal (exp (f ω)) ∂P₁ = ∫⁻ ω, ENNReal.ofReal (exp (g ω)) ∂P₂) :
    ∫ ω, exp (f ω) ∂P₁ = ∫ ω, exp (g ω) ∂P₂ :=
  (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (exp_pos _).le)
    (integral_nonneg fun _ ↦ (exp_pos _).le)).mp <|
    (ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (exp_pos _).le)).trans <|
      h.trans (ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ ↦ (exp_pos _).le)).symm

private lemma integrable_exp_pickandsDriftSup_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun ω ↦ exp (sSup ((fun t : ℝ ↦
      Real.sqrt 2 * (B t.toNNReal ω - B a.toNNReal ω) - (t - a) ^ α) '' Icc a b))) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Y : ℝ → Ω → ℝ := fun t ω ↦ Real.sqrt 2 * (B t.toNNReal ω - B a.toNNReal ω)
  let Z : ℝ → Ω → ℝ := fun t ω ↦ Y t ω - (t - a) ^ α
  have hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Icc a b) :=
    hB.ae_continuous.mono fun _ hω ↦ (continuous_const.mul
      ((hω.comp continuous_real_toNNReal).sub continuous_const)).continuousOn
  have hZ_meas : AEMeasurable (fun ω ↦ sSup ((fun t ↦ Z t ω) '' Icc a b)) P :=
    aemeasurable_sSup_dyadic_Icc hab
      (fun t _ ↦ (((hB.aemeasurable _).sub (hB.aemeasurable _)).const_mul _).sub
        aemeasurable_const)
      (hB.ae_continuous.mono fun _ hω ↦ continuousOn_pickandsDrift_shift hα0 hω a b)
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [show (fun ω ↦ exp (sSup ((fun t ↦ Z t ω) '' Icc a a))) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ by simp [Z, Y, Real.zero_rpow hα0.ne']]; exact integrable_const 1
  · have hY_gp : IsGaussianProcess Y P :=
      (isGaussianProcess_sum_elim_fbm hB.isGaussianProcess (Real.sqrt 2) a.toNNReal
        Real.toNNReal).comp_right Sum.inr
    refine (integrable_exp_sSup_gaussian hY_gp hab_lt (by norm_num : (0 : ℝ) < 2) hα0
      (fun t _ ↦ by
        dsimp only [Y]; rw [integral_const_mul,
          integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
          hB.integral_eval, hB.integral_eval, sub_self, mul_zero])
      hY_cont (fun s hs t ht ↦ by
        rw [show (fun ω ↦ (Y s ω - Y t ω) ^ 2) =
            fun ω ↦ 2 * (B s.toNNReal ω - B t.toNNReal ω) ^ 2 from funext fun ω ↦ by
              dsimp only [Y]; rw [show Real.sqrt 2 * (B s.toNNReal ω - B a.toNNReal ω) -
                  Real.sqrt 2 * (B t.toNNReal ω - B a.toNNReal ω) =
                  Real.sqrt 2 * (B s.toNNReal ω - B t.toNNReal ω) by ring,
                mul_pow, Real.sq_sqrt (by positivity)],
          integral_const_mul, hB.integral_sub_sq (by linarith : α / 2 ≠ 0),
          show 2 * (α / 2) = α by ring,
          Real.coe_toNNReal s (ha.trans hs.1), Real.coe_toNNReal t (ha.trans ht.1), abs_sub_comm])
      1).mono' (Real.continuous_exp.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable ?_
    filter_upwards [hY_cont] with ω hωY
    rw [Real.norm_of_nonneg (exp_pos _).le, one_mul]
    refine exp_le_exp.mpr (csSup_le ((nonempty_Icc.mpr hab).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_)
    dsimp only [Z]
    linarith [Real.rpow_nonneg (sub_nonneg.mpr ht.1) α,
      le_csSup (isCompact_Icc.image_of_continuousOn hωY).bddAbove ⟨t, ht, rfl⟩]

private lemma integrable_exp_pickandsDriftSup {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ exp (pickandsDriftSup α B T ω)) P :=
  (integrable_exp_pickandsDriftSup_shift hα0 hB le_rfl hT).congr <| by
    filter_upwards [hB.eval_zero_ae_eq_zero (by linarith : (0 : ℝ) < α / 2)] with ω hω0
    simp only [pickandsDriftSup_apply, Real.toNNReal_zero, hω0, sub_zero]

private lemma cov_fbm_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα0 : 0 < α) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) {a : ℝ} (ha : 0 ≤ a)
    {s t : ℝ} (hs : a ≤ s) (ht : a ≤ t) :
    cov[fun ω ↦ B s.toNNReal ω - B a.toNNReal ω,
        fun ω ↦ B t.toNNReal ω - B a.toNNReal ω; P] =
      fbmCov (α / 2) (s - a).toNNReal (t - a).toNNReal := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hm (r : ℝ≥0) : MemLp (B r) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  change cov[B s.toNNReal - B a.toNNReal, B t.toNNReal - B a.toNNReal; P] = _
  rw [covariance_sub_left (hm _) (hm _) ((hm _).sub (hm _)),
    covariance_sub_right (hm _) (hm _) (hm _), covariance_sub_right (hm _) (hm _) (hm _),
    hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
  simp only [fbmCov_apply, show 2 * (α / 2) = α by ring,
    Real.coe_toNNReal s (ha.trans hs), Real.coe_toNNReal t (ha.trans ht), Real.coe_toNNReal a ha,
    Real.coe_toNNReal (s - a) (sub_nonneg.mpr hs), Real.coe_toNNReal (t - a) (sub_nonneg.mpr ht),
    sub_self, abs_zero, Real.zero_rpow hα0.ne', show a - s = -(s - a) by ring, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr ht),
    show t - a - (s - a) = t - s by ring]; ring

private lemma cov_sqrt_two_fbm_inc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα0 : 0 < α) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cov[fun ω ↦ Real.sqrt 2 * (B t.toNNReal ω - B s.toNNReal ω),
        fun ω ↦ Real.sqrt 2 * B s.toNNReal ω; P] =
      t ^ α - s ^ α - (t - s) ^ α := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hm (r : ℝ≥0) : MemLp (B r) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sub_left (hm _) (hm _) (hm _), hB.covariance_eval, hB.covariance_eval,
    fbmCov_apply, fbmCov_self (by linarith : α / 2 ≠ 0), show 2 * (α / 2) = α by ring,
    Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs,
    show s - t = -(t - s) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hst),
    ← mul_assoc, Real.mul_self_sqrt (by positivity)]; ring

private lemma integral_exp_pickandsDriftSup_shift_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {α : ℝ} (hα0 : 0 < α) {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsFractionalBrownianMotion (α / 2) B₁ P₁)
    (hB₂ : IsFractionalBrownianMotion (α / 2) B₂ P₂)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ ω, exp (sSup ((fun t : ℝ ↦
        Real.sqrt 2 * (B₁ t.toNNReal ω - B₁ a.toNNReal ω) - (t - a) ^ α) '' Icc a b)) ∂P₁ =
      ∫ ω, exp (pickandsDriftSup α B₂ (b - a) ω) ∂P₂ := by
  refine integral_exp_eq_of_lintegral_eq (integrable_exp_pickandsDriftSup_shift hα0 hB₁ ha hab)
    (integrable_exp_pickandsDriftSup hα0 hB₂ (sub_nonneg.mpr hab)) ?_
  rw [lintegral_exp_sSup_eq_iSup_dyadic
      (X := fun t ω ↦ Real.sqrt 2 * (B₁ t.toNNReal ω - B₁ a.toNNReal ω) - (t - a) ^ α) hab
      (fun t _ ↦ (((hB₁.aemeasurable _).sub (hB₁.aemeasurable _)).const_mul _).sub
        aemeasurable_const)
      (hB₁.ae_continuous.mono fun _ hω ↦ continuousOn_pickandsDrift_shift hα0 hω a b),
    pickandsDriftSup_def, lintegral_exp_sSup_eq_iSup_dyadic
      (X := fun t ω ↦ Real.sqrt 2 * B₂ t.toNNReal ω - t ^ α) (sub_nonneg.mpr hab)
      (fun t _ ↦ ((hB₂.aemeasurable _).const_mul _).sub aemeasurable_const)
      (hB₂.ae_continuous.mono fun _ hω ↦ continuousOn_pickandsDrift hα0 hω 0 (b - a))]
  refine iSup_congr fun m ↦ ?_
  let U : Fin (2 ^ m + 1) → Ω₁ → ℝ := fun j ω ↦
    B₁ (dyadicGridPoint a b m j).toNNReal ω - B₁ a.toNNReal ω
  let V : Fin (2 ^ m + 1) → Ω₂ → ℝ := fun j ω ↦ B₂ (dyadicGridPoint 0 (b - a) m j).toNNReal ω
  have hpt (j : Fin (2 ^ m + 1)) :
      dyadicGridPoint a b m j - a = dyadicGridPoint 0 (b - a) m j := by
    simp only [dyadicGridPoint_apply]; ring
  have hU_gp : IsGaussianProcess U P₁ := by
    have h := (isGaussianProcess_sum_elim_fbm hB₁.isGaussianProcess 1 a.toNNReal
      fun j : Fin (2 ^ m + 1) ↦ (dyadicGridPoint a b m j).toNNReal).comp_right Sum.inr
    rwa [show ((Sum.elim _ _ ∘ Sum.inr) : Fin (2 ^ m + 1) → Ω₁ → ℝ) = U from
      funext fun j ↦ funext fun ω ↦ one_mul _] at h
  have hV_gp : IsGaussianProcess V P₂ :=
    hB₂.isGaussianProcess.comp_right fun j ↦ (dyadicGridPoint 0 (b - a) m j).toNNReal
  have hmap : P₁.map (fun ω j ↦ U j ω) = P₂.map (fun ω j ↦ V j ω) :=
    map_eq_of_isGaussianProcess_finite hU_gp hV_gp (fun j ↦ by
      dsimp [U, V]; rw [integral_sub (hB₁.integrable_eval _) (hB₁.integrable_eval _),
        hB₁.integral_eval, hB₁.integral_eval, hB₂.integral_eval, sub_self])
      (fun i j ↦ by
        dsimp [U, V]; rw [cov_fbm_increment hα0 hB₁ ha (dyadicGridPoint_mem_Icc hab m i).1
          (dyadicGridPoint_mem_Icc hab m j).1, hpt i, hpt j, hB₂.covariance_eval])
  let Φ : (Fin (2 ^ m + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (exp (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ m + 1) ↦
      Real.sqrt 2 * x j - (dyadicGridPoint 0 (b - a) m j) ^ α))
  have hΦ_meas : Measurable Φ :=
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.comp
      (measurable_finset_sup' Finset.univ_nonempty fun j _ ↦ by fun_prop)
  have h1 := lintegral_map' hΦ_meas.aemeasurable (hasGaussianLaw_eval_finite hU_gp).aemeasurable
  have h2 := lintegral_map' hΦ_meas.aemeasurable (hasGaussianLaw_eval_finite hV_gp).aemeasurable
  rw [hmap] at h1
  refine (lintegral_congr fun ω ↦ ?_).trans (h1.symm.trans h2)
  dsimp [Φ, U]; congr 2; exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by rw [hpt j]

/-- **Law independence of `pickandsConstWindow`**: for any probability space `(Ω, P)` and any
fractional Brownian motion `B` of Hurst index `α / 2` (`0 < α ≤ 2`), `pickandsConstWindow α T`
equals `∫ ω, exp (pickandsDriftSup α B T ω) ∂P` for every `0 ≤ T`. -/
theorem pickandsConstWindow_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α T : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hT : 0 ≤ T) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    pickandsConstWindow α T = ∫ ω, exp (pickandsDriftSup α B T ω) ∂P := by
  rw [pickandsConstWindow_def]; simp only [hα0, hα2, and_self, ↓reduceDIte, hT, ↓reduceIte]
  set hw := exists_continuous_isFractionalBrownianMotion (H := α / 2) (by linarith) (by linarith)
  have hB₀ := hw.choose_spec.choose_spec.choose_spec.1
  have hshift := integral_exp_pickandsDriftSup_shift_eq hα0 hB₀ hB le_rfl hT
  rw [sub_zero] at hshift; rw [← hshift]
  refine integral_congr_ae <|
    (hB₀.eval_zero_ae_eq_zero (by linarith : (0 : ℝ) < α / 2)).mono fun ω hω0 ↦ by
      simp only [pickandsDriftSup_apply, Real.toNNReal_zero, hω0, sub_zero]

/-- **Stationary-increment shift invariance of `pickandsConstWindow`**: for any fractional
Brownian motion `B` of Hurst index `α / 2` and `0 ≤ a ≤ b`,
`E[exp (sup_{t ∈ [a, b]} (√2 (B(t) - B(a)) - (t - a) ^ α))] = pickandsConstWindow α (b - a)`. -/
theorem pickandsConstWindow_eq_integral_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α a b : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (ha : 0 ≤ a) (hab : a ≤ b) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    ∫ ω, exp (sSup ((fun t : ℝ ↦
        Real.sqrt 2 * (B t.toNNReal ω - B a.toNNReal ω) - (t - a) ^ α) '' Icc a b)) ∂P =
      pickandsConstWindow α (b - a) := by
  rw [pickandsConstWindow_eq_integral hα0 hα2 (sub_nonneg.mpr hab) hB]
  exact integral_exp_pickandsDriftSup_shift_eq hα0 hB hB ha hab

/-- At `T = 0`, `pickandsConstWindow α 0 = 1` for every `0 < α ≤ 2`. -/
@[simp]
theorem pickandsConstWindow_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    pickandsConstWindow α 0 = 1 := by
  obtain ⟨P, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  rw [pickandsConstWindow_eq_integral hα0 hα2 le_rfl hB,
    integral_congr_ae (g := fun _ ↦ (1 : ℝ))
      ((hB.eval_zero_ae_eq_zero (by linarith : (0 : ℝ) < α / 2)).mono fun ω h ↦ by
        simp [pickandsDriftSup_apply, h, Real.zero_rpow hα0.ne']),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Monotonicity of `T ↦ pickandsConstWindow α T` on `[0, ∞)`. -/
theorem pickandsConstWindow_mono {α T₁ T₂ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) :
    pickandsConstWindow α T₁ ≤ pickandsConstWindow α T₂ := by
  obtain ⟨P, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  rw [pickandsConstWindow_eq_integral hα0 hα2 hT₁ hB,
    pickandsConstWindow_eq_integral hα0 hα2 (hT₁.trans hT) hB]
  refine integral_mono_ae (integrable_exp_pickandsDriftSup hα0 hB hT₁)
    (integrable_exp_pickandsDriftSup hα0 hB (hT₁.trans hT)) <| hB.ae_continuous.mono fun ω hω ↦
      exp_le_exp.mpr (csSup_le_csSup
        (isCompact_Icc.image_of_continuousOn (continuousOn_pickandsDrift hα0 hω 0 T₂)).bddAbove
        ((nonempty_Icc.mpr hT₁).image _) (image_mono (Icc_subset_Icc_right hT)))

/-- Lower bound `1 ≤ pickandsConstWindow α T` for `0 < α ≤ 2` and `0 ≤ T`. -/
theorem one_le_pickandsConstWindow {α T : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hT : 0 ≤ T) :
    1 ≤ pickandsConstWindow α T :=
  (pickandsConstWindow_zero hα0 hα2).symm.trans_le (pickandsConstWindow_mono hα0 hα2 le_rfl hT)

/-! ### Layer-cake tail-integral representations -/

private lemma pickandsDriftSup_nonneg_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α T : ℝ} (hα0 : 0 < α) (hT : 0 ≤ T) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    0 ≤ᵐ[P] pickandsDriftSup α B T := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero (by linarith : (0 : ℝ) < α / 2)]
    with ω hω hω0
  change (0 : ℝ) ≤ pickandsDriftSup α B T ω
  rw [← show Real.sqrt 2 * B (0 : ℝ).toNNReal ω - (0 : ℝ) ^ α = 0 by
    simp [hω0, Real.zero_rpow hα0.ne']]
  exact le_csSup (isCompact_Icc.image_of_continuousOn
    (continuousOn_pickandsDrift hα0 hω 0 T)).bddAbove ⟨0, left_mem_Icc.mpr hT, rfl⟩

private lemma pickandsDriftSup_layercake_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α T : ℝ} (hα0 : 0 < α) (hT : 0 ≤ T) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    IntegrableOn (fun y : ℝ ↦ exp y * P.real {ω | y ≤ pickandsDriftSup α B T ω}) (Ioi 0) volume ∧
      ∫ ω, exp (pickandsDriftSup α B T ω) ∂P =
        1 + ∫ y in Ioi (0 : ℝ), exp y * P.real {ω | y ≤ pickandsDriftSup α B T ω} := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  set M : Ω → ℝ := pickandsDriftSup α B T
  have hM_nn : 0 ≤ᵐ[P] M := pickandsDriftSup_nonneg_ae hα0 hT hB
  have hM_int : Integrable (fun ω ↦ exp (M ω)) P := integrable_exp_pickandsDriftSup hα0 hB hT
  have hM_meas : AEMeasurable M P := by
    simpa [Function.comp_def, Real.log_exp] using
      Real.measurable_log.comp_aemeasurable hM_int.aemeasurable
  have hsub_int : Integrable (fun ω ↦ exp (M ω) - 1) P := hM_int.sub (integrable_const 1)
  have hsub_nn : 0 ≤ᵐ[P] fun ω ↦ exp (M ω) - 1 :=
    hM_nn.mono fun _ hω ↦ sub_nonneg.mpr (Real.one_le_exp hω)
  have hlint := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul P hM_nn hM_meas
    (g := exp) (fun t _ ↦ Real.continuous_exp.intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (exp_pos _).le)
  have htail_nn : ∀ y : ℝ, 0 ≤ exp y * P.real {ω | y ≤ M ω} :=
    fun _ ↦ mul_nonneg (exp_pos _).le measureReal_nonneg
  rw [show ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..M ω, exp t) ∂P =
        ENNReal.ofReal (∫ ω, (exp (M ω) - 1) ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn]
      exact lintegral_congr_ae (hM_nn.mono fun _ _ ↦ by dsimp only; rw [integral_exp, exp_zero]),
    show ∫⁻ t in Ioi (0 : ℝ), P {a | t ≤ M a} * ENNReal.ofReal (exp t) =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp y * P.real {ω | y ≤ M ω}) from
      setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [ENNReal.ofReal_mul (exp_pos y).le, mul_comm, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top P _)]] at hlint
  have htail_int : IntegrableOn (fun y : ℝ ↦ exp y * P.real {ω | y ≤ M ω}) (Ioi 0) volume :=
    ⟨(Real.continuous_exp.measurable.mul (Antitone.measurable
      fun _ _ h ↦ measureReal_mono fun _ hω ↦ h.trans hω)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall htail_nn), ← hlint]
      exact ENNReal.ofReal_lt_top⟩
  refine ⟨htail_int, ?_⟩
  have heq_sub : ∫ ω, (exp (M ω) - 1) ∂P = ∫ y in Ioi (0 : ℝ), exp y * P.real {ω | y ≤ M ω} :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hsub_nn) (integral_nonneg htail_nn)).mp
      (hlint.trans (ofReal_integral_eq_lintegral_ofReal htail_int (.of_forall htail_nn)).symm)
  rw [integral_sub hM_int (integrable_const 1), integral_const, probReal_univ,
    smul_eq_mul, mul_one] at heq_sub; linarith

/-- **Layer-cake representation on `(0, ∞)`**: for any fractional Brownian motion `B` of Hurst
index `α / 2` (`0 < α ≤ 2`) and `0 ≤ T`,
`pickandsConstWindow α T = 1 + ∫ y in Ioi 0, exp y * P.real {y ≤ pickandsDriftSup α B T}`. -/
theorem pickandsConstWindow_eq_one_add_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α T : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hT : 0 ≤ T) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    pickandsConstWindow α T =
      1 + ∫ y in Ioi (0 : ℝ), exp y * P.real {ω | y ≤ pickandsDriftSup α B T ω} :=
  (pickandsConstWindow_eq_integral hα0 hα2 hT hB).trans
    (pickandsDriftSup_layercake_Ioi hα0 hT hB).2

/-- **Two-sided tail-integral representation**: for any fractional Brownian motion `B` of Hurst
index `α / 2` (`0 < α ≤ 2`) and `0 ≤ T`,
`pickandsConstWindow α T = ∫ y : ℝ, exp y * P.real {ω | y ≤ pickandsDriftSup α B T ω}`. -/
theorem pickandsConstWindow_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α T : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hT : 0 ≤ T) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    pickandsConstWindow α T =
      ∫ y : ℝ, exp y * P.real {ω | y ≤ pickandsDriftSup α B T ω} := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  set M : Ω → ℝ := pickandsDriftSup α B T
  have hle_one (y : ℝ) (hy : y ≤ 0) : P.real {ω | y ≤ M ω} = 1 := by
    rw [measureReal_congr (t := Set.univ) ((pickandsDriftSup_nonneg_ae hα0 hT hB).mono fun _ hω ↦
      ⟨fun _ ↦ trivial, fun _ ↦ hy.trans hω⟩), probReal_univ]
  have ⟨hint_Ioi, h_eq⟩ := pickandsDriftSup_layercake_Ioi hα0 hT hB
  rw [pickandsConstWindow_eq_integral hα0 hα2 hT hB, h_eq,
    ← (show ∫ y in Iic (0 : ℝ), exp y * P.real {ω | y ≤ M ω} = 1 by
      rw [setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by rw [hle_one y hy, mul_one],
        integral_exp_Iic_zero]),
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_exp_Iic 0).congr_fun (fun y hy ↦ by rw [hle_one y hy, mul_one])
        measurableSet_Iic) hint_Ioi, Iic_union_Ioi, setIntegral_univ]

/-! ### Subadditivity via exact Gaussian exponential tilting -/

private lemma integrable_exp_pickandsDrift_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α T₁ T₂ : ℝ} (hα0 : 0 < α) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion (α / 2) B P) :
    Integrable (fun ω ↦ exp (sSup ((fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) ''
        Icc T₁ (T₁ + T₂)))) P :=
  (integrable_exp_pickandsDriftSup hα0 hB (by linarith : 0 ≤ T₁ + T₂)).mono'
    (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_sSup_dyadic_Icc
      (X := fun t ω ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) (by linarith : T₁ ≤ T₁ + T₂)
      (fun t _ ↦ ((hB.aemeasurable _).const_mul _).sub aemeasurable_const)
      (hB.ae_continuous.mono fun _ hω ↦
        continuousOn_pickandsDrift hα0 hω T₁ (T₁ + T₂)))).aestronglyMeasurable
    (hB.ae_continuous.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.mpr (csSup_le_csSup
        (isCompact_Icc.image_of_continuousOn
          (continuousOn_pickandsDrift hα0 hω 0 (T₁ + T₂))).bddAbove
        ((nonempty_Icc.mpr (by linarith : T₁ ≤ T₁ + T₂)).image _)
        (image_mono (Icc_subset_Icc_left hT₁))))

private lemma integral_exp_pickandsDrift_Icc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α T₁ T₂ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion (α / 2) B P) :
    ∫ ω, exp (sSup ((fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) ''
        Icc T₁ (T₁ + T₂))) ∂P =
      pickandsConstWindow α T₂ := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hT_le : T₁ ≤ T₁ + T₂ := by linarith
  rw [← show ∫ ω, exp (sSup ((fun t : ℝ ↦
      Real.sqrt 2 * (B t.toNNReal ω - B T₁.toNNReal ω) - (t - T₁) ^ α) '' Icc T₁ (T₁ + T₂))) ∂P =
      pickandsConstWindow α T₂ by
    simpa [add_sub_cancel_left] using pickandsConstWindow_eq_integral_shift hα0 hα2 hT₁ hT_le hB]
  refine integral_exp_eq_of_lintegral_eq (integrable_exp_pickandsDrift_Icc hα0 hT₁ hT₂ hB)
    (integrable_exp_pickandsDriftSup_shift hα0 hB hT₁ hT_le) ?_
  rw [lintegral_exp_sSup_eq_iSup_dyadic
      (X := fun t ω ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) hT_le
      (fun t _ ↦ ((hB.aemeasurable _).const_mul _).sub aemeasurable_const)
      (hB.ae_continuous.mono fun _ hω ↦ continuousOn_pickandsDrift hα0 hω T₁ (T₁ + T₂)),
    lintegral_exp_sSup_eq_iSup_dyadic
      (X := fun t ω ↦ Real.sqrt 2 * (B t.toNNReal ω - B T₁.toNNReal ω) - (t - T₁) ^ α) hT_le
      (fun t _ ↦ (((hB.aemeasurable _).sub (hB.aemeasurable _)).const_mul _).sub
        aemeasurable_const)
      (hB.ae_continuous.mono fun _ hω ↦ continuousOn_pickandsDrift_shift hα0 hω T₁ (T₁ + T₂))]
  refine iSup_congr fun m ↦ ?_
  have hG_var : Var[fun ω ↦ Real.sqrt 2 * B T₁.toNNReal ω; P] = 2 * T₁ ^ α := by
    rw [variance_const_mul, Real.sq_sqrt (by positivity),
      hB.variance_eval (by linarith : α / 2 ≠ 0), show 2 * (α / 2) = α by ring,
      Real.coe_toNNReal T₁ hT₁]
  let F : (Fin (2 ^ m + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (exp (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ m + 1) ↦
      x j - ((dyadicGridPoint T₁ (T₁ + T₂) m j) ^ α - T₁ ^ α)))
  have htilt := lintegral_exp_tilt_gaussian_finite
    (isGaussianProcess_sum_elim_fbm hB.isGaussianProcess (Real.sqrt 2) T₁.toNNReal
      (fun j ↦ (dyadicGridPoint T₁ (T₁ + T₂) m j).toNNReal))
    (by rw [integral_const_mul, hB.integral_eval, mul_zero])
    (F := F) ((ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.comp
      (measurable_finset_sup' Finset.univ_nonempty fun j _ ↦ by fun_prop))
  refine (lintegral_congr fun _ ↦ ?_).trans (htilt.trans (lintegral_congr fun _ ↦ ?_))
  · rw [hG_var, show 2 * T₁ ^ α / 2 = T₁ ^ α by ring]
    dsimp [F]; rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
    congr 2; rw [Finset.add_sup']
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by ring
  · dsimp [F]; congr 2
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    rw [cov_sqrt_two_fbm_inc hα0 hB hT₁ (dyadicGridPoint_mem_Icc hT_le m j).1]; ring

/-- **Subadditivity of `pickandsConstWindow`**: for `0 < α ≤ 2` and `0 ≤ T₁, T₂`,
`pickandsConstWindow α (T₁ + T₂) ≤ pickandsConstWindow α T₁ + pickandsConstWindow α T₂`. -/
theorem pickandsConstWindow_add_le {α T₁ T₂ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    pickandsConstWindow α (T₁ + T₂) ≤ pickandsConstWindow α T₁ + pickandsConstWindow α T₂ := by
  obtain ⟨P, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  have hT_le : T₁ ≤ T₁ + T₂ := by linarith
  have hT_nn : 0 ≤ T₁ + T₂ := by linarith
  rw [pickandsConstWindow_eq_integral hα0 hα2 hT_nn hB,
    pickandsConstWindow_eq_integral hα0 hα2 hT₁ hB,
    ← integral_exp_pickandsDrift_Icc_eq hα0 hα2 hT₁ hT₂ hB,
    ← integral_add (integrable_exp_pickandsDriftSup hα0 hB hT₁)
      (integrable_exp_pickandsDrift_Icc hα0 hT₁ hT₂ hB)]
  refine integral_mono_ae (integrable_exp_pickandsDriftSup hα0 hB hT_nn)
    ((integrable_exp_pickandsDriftSup hα0 hB hT₁).add
      (integrable_exp_pickandsDrift_Icc hα0 hT₁ hT₂ hB)) ?_
  filter_upwards [hB.ae_continuous] with ω hω
  set f : ℝ → ℝ := fun t ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α
  rw [show pickandsDriftSup α B (T₁ + T₂) ω =
      max (pickandsDriftSup α B T₁ ω) (sSup (f '' Icc T₁ (T₁ + T₂))) by
    simp only [pickandsDriftSup_apply, (Icc_union_Icc_eq_Icc hT₁ hT_le).symm, image_union]
    exact csSup_union
      (isCompact_Icc.image_of_continuousOn (continuousOn_pickandsDrift hα0 hω 0 T₁)).bddAbove
      ((nonempty_Icc.mpr hT₁).image f)
      (isCompact_Icc.image_of_continuousOn
        (continuousOn_pickandsDrift hα0 hω T₁ (T₁ + T₂))).bddAbove
      ((nonempty_Icc.mpr hT_le).image f), max_def]
  split_ifs <;> linarith [exp_pos (pickandsDriftSup α B T₁ ω),
    exp_pos (sSup (f '' Icc T₁ (T₁ + T₂)))]

private lemma pickandsConstWindow_nsmul_le {α T : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hT : 0 ≤ T)
    (n : ℕ) (hn : 1 ≤ n) :
    pickandsConstWindow α ((n : ℝ) * T) ≤ (n : ℝ) * pickandsConstWindow α T := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [show (((k + 1 + 1 : ℕ) : ℝ) * T) = ((k + 1 : ℕ) : ℝ) * T + T by push_cast; ring]
      have h1 := pickandsConstWindow_add_le hα0 hα2 (T₁ := ((k + 1 : ℕ) : ℝ) * T)
        (by positivity) hT
      have h2 := ih (Nat.succ_pos k); push_cast at h1 h2 ⊢; linarith

/-! ### Identification with upstream `pickandsConst`, Fekete limit, and strict positivity -/

/-- Identification of `pickandsConstWindow α T` with the canonical upstream finite-horizon
Pickands expectation `pickandsHorizon α T` for `0 < α ≤ 2` and `0 ≤ T`. -/
theorem pickandsConstWindow_eq_pickandsHorizon {α T : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hT : 0 ≤ T) :
    pickandsConstWindow α T = pickandsHorizon α T := by
  obtain ⟨B, hB, hcont⟩ :=
    exists_continuous_isTwoSidedFBM (H := α / 2) (by linarith) (by linarith)
  rw [pickandsConstWindow_eq_integral hα0 hα2 hT hB.isFractionalBrownianMotion_nnreal,
    ← integral_sSup_exp_eq_pickandsHorizon hB hα0 hα2 hT]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  set g : ℝ → ℝ := fun t ↦ Real.sqrt 2 * B t ω - t ^ α
  have hgn : (g '' Icc 0 T).Nonempty := ⟨g 0, 0, ⟨le_rfl, hT⟩, rfl⟩
  have hgc : ContinuousOn g (Icc 0 T) :=
    ((continuous_const.mul (hcont ω)).sub (Real.continuous_rpow_const hα0.le)).continuousOn
  have hgbdd : BddAbove (g '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn hgc).bddAbove
  have hge :
      (fun t : ℝ ↦ Real.sqrt 2 * B (t.toNNReal : ℝ) ω - t ^ α) '' Icc 0 T = g '' Icc 0 T :=
    Set.image_congr fun t ht ↦ by simp [g, Real.coe_toNNReal t ht.1]
  rw [pickandsDriftSup_apply, hge]
  have hbdd_exp : BddAbove ((fun t : ℝ ↦ exp (g t)) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (continuous_exp.comp_continuousOn hgc)).bddAbove
  refine le_antisymm ?_ ?_
  · rw [← Real.exp_log (lt_of_lt_of_le (exp_pos (g 0)) (le_csSup hbdd_exp ⟨0, ⟨le_rfl, hT⟩, rfl⟩))]
    refine Real.exp_le_exp.mpr (csSup_le hgn fun y hy ↦ ?_)
    rcases hy with ⟨t, ht, rfl⟩
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (exp_pos (g 0))
      (le_csSup hbdd_exp ⟨0, ⟨le_rfl, hT⟩, rfl⟩))).mpr (le_csSup hbdd_exp ⟨t, ht, rfl⟩)
  · refine csSup_le ⟨exp (g 0), 0, ⟨le_rfl, hT⟩, rfl⟩ fun y hy ↦ ?_
    rcases hy with ⟨t, ht, rfl⟩
    exact Real.exp_le_exp.mpr (le_csSup hgbdd ⟨t, ht, rfl⟩)

private lemma pickandsConstWindow_div_nonneg (α : ℝ) {T : ℝ} (hT : 0 < T) :
    0 ≤ pickandsConstWindow α T / T := by
  by_cases hα : 0 < α ∧ α ≤ 2
  · exact div_nonneg (zero_le_one.trans (one_le_pickandsConstWindow hα.1 hα.2 hT.le)) hT.le
  · rw [pickandsConstWindow_def]; simp [hα]

private lemma tendsto_pickandsConstWindow_div_sInf {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Tendsto (fun T : ℝ ↦ pickandsConstWindow α T / T) atTop
      (𝓝 (sInf ((fun T : ℝ ↦ pickandsConstWindow α T / T) '' Ioi 0))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hy_lt⟩ := Real.lt_sInf_add_pos
    (⟨_, 1, one_pos, rfl⟩ : ((fun T : ℝ ↦ pickandsConstWindow α T / T) '' Ioi 0).Nonempty)
    (half_pos hε)
  have hT₀_pos : (0 : ℝ) < T₀ := hT₀
  set H₀ : ℝ := pickandsConstWindow α T₀
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le one_pos (one_le_pickandsConstWindow hα0 hα2 hT₀_pos.le)
  set N : ℝ := max T₀ (2 * H₀ / (ε / 2))
  refine ⟨N + T₀, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith [show T₀ ≤ N from le_max_left _ _]
  set k : ℕ := ⌊T / T₀⌋₊
  have hk_le : (k : ℝ) * T₀ ≤ T :=
    (le_div_iff₀ hT₀_pos).mp (Nat.floor_le (div_nonneg hT_pos.le hT₀_pos.le))
  have hT_lt : T < ((k + 1 : ℕ) : ℝ) * T₀ := by
    push_cast; exact (div_lt_iff₀ hT₀_pos).mp (Nat.lt_floor_add_one (T / T₀))
  have hH_le : pickandsConstWindow α T ≤ ((k : ℝ) + 1) * H₀ := by
    have h := (pickandsConstWindow_mono hα0 hα2 hT_pos.le hT_lt.le).trans
      (pickandsConstWindow_nsmul_le hα0 hα2 hT₀_pos.le (k + 1) (Nat.succ_pos k))
    push_cast at h; exact h
  have hdiv_le : pickandsConstWindow α T / T ≤ H₀ / T₀ + H₀ / T := by
    have h1 : pickandsConstWindow α T / T ≤ ((k : ℝ) * H₀ + H₀) / T :=
      div_le_div_of_nonneg_right (by linarith) hT_pos.le
    have h2 : (k : ℝ) * H₀ / T ≤ H₀ / T₀ := by
      rw [div_le_div_iff₀ hT_pos hT₀_pos]; linarith [mul_le_mul_of_nonneg_right hk_le hH₀_pos.le]
    linarith [show ((k : ℝ) * H₀ + H₀) / T = (k : ℝ) * H₀ / T + H₀ / T by ring]
  have hrem : H₀ / T < ε / 2 := by
    rw [div_lt_iff₀ hT_pos]
    have hN2 : 2 * H₀ ≤ N * (ε / 2) := (div_le_iff₀ (half_pos hε)).mp (le_max_right _ _)
    nlinarith [half_pos hε]
  have hle_sInf :
      sInf ((fun T : ℝ ↦ pickandsConstWindow α T / T) '' Ioi 0) ≤
        pickandsConstWindow α T / T :=
    csInf_le ⟨0, fun _ ⟨_, hS, h⟩ ↦ h ▸ pickandsConstWindow_div_nonneg α hS⟩ ⟨T, hT_pos, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_sInf)]
  linarith

/-- Infimum representation of the canonical Pickands constant:
`pickandsConst α = inf_{T > 0} pickandsConstWindow α T / T` for every `α : ℝ`. -/
theorem pickandsConst_eq_sInf (α : ℝ) :
    pickandsConst α = sInf ((fun T : ℝ ↦ pickandsConstWindow α T / T) '' Ioi 0) := by
  by_cases hα : 0 < α ∧ α ≤ 2
  · rw [pickandsConst_def]
    refine ((tendsto_pickandsConstWindow_div_sInf hα.1 hα.2).congr' ?_).limUnder_eq
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [pickandsConstWindow_eq_pickandsHorizon hα.1 hα.2 hT]
  · have hH : ∀ S : ℝ, pickandsHorizon α S = 0 := fun S ↦ by
      rw [pickandsHorizon_def]; exact dite_eq_right fun h ↦ hα ⟨h.1, h.2.1⟩
    have hW : ∀ T : ℝ, pickandsConstWindow α T = 0 := fun T ↦ by
      rw [pickandsConstWindow_def]; exact dite_eq_right hα
    rw [pickandsConst_def, show (fun S : ℝ ↦ pickandsHorizon α S / S) = fun _ ↦ (0 : ℝ) from
        funext fun S ↦ by rw [hH S, zero_div],
      show (fun T : ℝ ↦ pickandsConstWindow α T / T) '' Ioi 0 = {0} from by
        ext y; simp only [mem_image, mem_Ioi, mem_singleton_iff]
        exact ⟨fun ⟨T, _, hT⟩ ↦ by rw [← hT, hW T, zero_div],
          fun hy ↦ ⟨1, one_pos, by rw [hy, hW 1, zero_div]⟩⟩,
      csInf_singleton]
    exact (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq

/-- Nonnegativity `0 ≤ pickandsConst α` for every `α : ℝ`. -/
theorem pickandsConst_nonneg (α : ℝ) : 0 ≤ pickandsConst α := by
  rw [pickandsConst_eq_sInf]
  exact Real.sInf_nonneg fun _ ⟨_, hT, h⟩ ↦ h ▸ pickandsConstWindow_div_nonneg α hT

/-- Infimum bound `pickandsConst α ≤ pickandsConstWindow α T / T` for `0 < T`. -/
theorem pickandsConst_le_div {α T : ℝ} (hT : 0 < T) :
    pickandsConst α ≤ pickandsConstWindow α T / T := by
  rw [pickandsConst_eq_sInf]
  exact csInf_le ⟨0, fun _ ⟨_, hS, h⟩ ↦ h ▸ pickandsConstWindow_div_nonneg α hS⟩ ⟨T, hT, rfl⟩

/-- **Real-variable Fekete subadditive limit theorem for Pickands constants**: for `0 < α ≤ 2`,
`pickandsConstWindow α T / T → pickandsConst α` as `T → ∞`. -/
theorem tendsto_pickandsConstWindow_div {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Tendsto (fun T : ℝ ↦ pickandsConstWindow α T / T) atTop (𝓝 (pickandsConst α)) := by
  rw [pickandsConst_eq_sInf]
  exact tendsto_pickandsConstWindow_div_sInf hα0 hα2

private lemma bonferroni_exp_range {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, exp (a k)) -
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico (j + 1) n, exp (min (a j) (a k)) ≤
      exp ((Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) a) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hne' : (Finset.range (m + 1)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      have hne : (Finset.range (m + 2)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      set M' : ℝ := (Finset.range (m + 1)).sup' hne' a
      have hM_eq : (Finset.range (m + 2)).sup' hne a = max M' (a (m + 1)) := by
        refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_)
          (max_le (Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' a
              (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)))
            (Finset.le_sup' a (Finset.mem_range.mpr (by omega))))
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with rfl | hlt
        · exact le_max_right _ _
        · exact (Finset.le_sup' a (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
      have hsum2 :
          (∑ j ∈ Finset.range (m + 2), ∑ k ∈ Finset.Ico (j + 1) (m + 2), exp (min (a j) (a k))) =
            (∑ j ∈ Finset.range (m + 1),
                ∑ k ∈ Finset.Ico (j + 1) (m + 1), exp (min (a j) (a k))) +
            ∑ j ∈ Finset.range (m + 1), exp (min (a j) (a (m + 1))) := by
        rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦
          Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hj; omega) _
      obtain ⟨j₀, hj₀_mem, hj₀⟩ := Finset.exists_mem_eq_sup' hne' a
      have hcross : exp (min M' (a (m + 1))) ≤
          ∑ j ∈ Finset.range (m + 1), exp (min (a j) (a (m + 1))) := by
        rw [show M' = a j₀ from hj₀]
        exact Finset.single_le_sum (f := fun j ↦ exp (min (a j) (a (m + 1))))
          (fun _ _ ↦ (exp_pos _).le) hj₀_mem
      have hmax_min : exp M' + exp (a (m + 1)) - exp (min M' (a (m + 1))) =
          exp (max M' (a (m + 1))) := by
        rcases le_total M' (a (m + 1)) with h | h
        · rw [min_eq_left h, max_eq_right h]; ring
        · rw [min_eq_right h, max_eq_left h]; ring
      rw [Finset.sum_range_succ, hsum2, hM_eq]; linarith [ih (Nat.succ_pos m)]

private lemma integrable_and_integral_exp_pickandsPoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ exp (Real.sqrt 2 * B s.toNNReal ω - s ^ α)) P ∧
      ∫ ω, exp (Real.sqrt 2 * B s.toNNReal ω - s ^ α) ∂P = 1 := by
  have hlaw := hB.hasLaw_eval (by linarith : α / 2 ≠ 0) s.toNNReal
  have hg := integrable_exp_mul_gaussianReal (μ := 0)
    (v := (((s.toNNReal : ℝ≥0) : ℝ) ^ (2 * (α / 2))).toNNReal) (Real.sqrt 2)
  rw [← hlaw.map_eq] at hg
  have hrew : (fun ω ↦ exp (Real.sqrt 2 * B s.toNNReal ω - s ^ α)) =
      fun ω ↦ exp (-(s ^ α)) * exp (Real.sqrt 2 * B s.toNNReal ω) :=
    funext fun _ ↦ by rw [← exp_add]; congr 1; ring
  refine ⟨by rw [hrew]; exact ((integrable_map_measure hg.aestronglyMeasurable
    hlaw.aemeasurable).mp hg).const_mul _, ?_⟩
  rw [hrew, integral_const_mul, show ∫ ω, exp (Real.sqrt 2 * B s.toNNReal ω) ∂P = exp (s ^ α) by
      change ∫ ω, ((fun z : ℝ ↦ exp (Real.sqrt 2 * z)) ∘ B s.toNNReal) ω ∂P = _
      rw [hlaw.integral_comp (f := fun z : ℝ ↦ exp (Real.sqrt 2 * z)) (by fun_prop)]
      simpa [mgf, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), show 2 * (α / 2) = α by ring,
        Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (Real.rpow_nonneg hs α)] using
        congrFun (mgf_id_gaussianReal (μ := 0)
          (v := (((s.toNNReal : ℝ≥0) : ℝ) ^ (2 * (α / 2))).toNNReal)) (Real.sqrt 2),
    ← exp_add, neg_add_cancel, exp_zero]

private lemma integrable_exp_min_zero_gaussianReal (σ : ℝ) :
    Integrable (fun x : ℝ ↦ exp (min 0 (σ * x - σ ^ 2 / 2))) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun _ ↦ by
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_zero]; exact exp_le_exp.mpr (min_le_left _ _))

private lemma integral_exp_min_zero_gaussianReal (σ : ℝ) (hσ : 0 ≤ σ) :
    ∫ x, exp (min 0 (σ * x - σ ^ 2 / 2)) ∂gaussianReal 0 1 = 2 * gaussianQ (σ / 2) := by
  rw [← integral_add_compl (measurableSet_Ici (a := σ / 2))
    (integrable_exp_min_zero_gaussianReal σ)]
  have h1 : ∫ x in Ici (σ / 2), exp (min 0 (σ * x - σ ^ 2 / 2)) ∂gaussianReal 0 1 =
      gaussianQ (σ / 2) := by
    rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ici fun x (hx : σ / 2 ≤ x) ↦ by
        rw [min_eq_left (by nlinarith), exp_zero],
      setIntegral_const, smul_eq_mul, mul_one, gaussianQ_eq_measureReal_Ioi]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  have h2 : ∫ x in (Ici (σ / 2))ᶜ, exp (min 0 (σ * x - σ ^ 2 / 2)) ∂gaussianReal 0 1 =
      gaussianQ (σ / 2) := by
    rw [compl_Ici, setIntegral_congr_fun (g := fun x ↦ exp (-(σ ^ 2 / 2)) * exp (σ * x))
        measurableSet_Iio fun x (hx : x < σ / 2) ↦ by
          dsimp only; rw [min_eq_right (by nlinarith), ← exp_add]; congr 1; ring,
      integral_const_mul, TauCeti.Probability.setIntegral_exp_mul_gaussianReal 0 1 σ]
    simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
    rw [← mul_assoc, ← exp_add, show -(σ ^ 2 / 2) + σ ^ 2 / 2 = 0 by ring, exp_zero, one_mul,
      gaussianQ_eq_measureReal_Ioi, show gaussianReal σ 1 = (gaussianReal 0 1).map (σ - ·) by
        rw [gaussianReal_map_const_sub, sub_zero],
      Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iio,
      show (σ - ·) ⁻¹' Iio (σ / 2) = Ioi (σ / 2) by
        ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith]
    rfl
  rw [h1, h2, two_mul]

private lemma integral_exp_min_fbm_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα0 : 0 < α) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, exp (min (Real.sqrt 2 * B s.toNNReal ω - s ^ α)
        (Real.sqrt 2 * B t.toNNReal ω - t ^ α)) ∂P =
      2 * gaussianQ (Real.sqrt (2 * (t - s) ^ α) / 2) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  set σ : ℝ := Real.sqrt (2 * (t - s) ^ α)
  have hσ_sq : σ ^ 2 = 2 * (t - s) ^ α := Real.sq_sqrt (by positivity)
  rw [← integral_exp_min_zero_gaussianReal σ (Real.sqrt_nonneg _)]
  refine integral_exp_eq_of_lintegral_eq
    ((integrable_and_integral_exp_pickandsPoint hα0 hB hs).1.mono'
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((((hB.aemeasurable _).const_mul _).sub aemeasurable_const).inf
          (((hB.aemeasurable _).const_mul _).sub aemeasurable_const))).aestronglyMeasurable
      (.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (min_le_left _ _)))
    (integrable_exp_min_zero_gaussianReal σ) ?_
  have hG_var : Var[fun ω ↦ Real.sqrt 2 * B s.toNNReal ω; P] = 2 * s ^ α := by
    rw [variance_const_mul, Real.sq_sqrt (by positivity),
      hB.variance_eval (by linarith : α / 2 ≠ 0), show 2 * (α / 2) = α by ring,
      Real.coe_toNNReal s hs]
  let F : (Unit → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp (min 0 (x () - (t ^ α - s ^ α))))
  have htilt := lintegral_exp_tilt_gaussian_finite
    (isGaussianProcess_sum_elim_fbm hB.isGaussianProcess (Real.sqrt 2) s.toNNReal
      (fun _ ↦ t.toNNReal))
    (by rw [integral_const_mul, hB.integral_eval, mul_zero]) (F := F) (by fun_prop)
  have hX_law : HasLaw (fun ω ↦ Real.sqrt 2 * (B t.toNNReal ω - B s.toNNReal ω))
      (gaussianReal 0 (2 * (t - s) ^ α).toNNReal) P := by
    have hsub := hB.hasLaw_sub (by linarith : α / 2 ≠ 0) s.toNNReal t.toNNReal
    refine ⟨(continuous_const.mul continuous_id).measurable.comp_aemeasurable hsub.aemeasurable,
      ?_⟩
    have hmap : P.map (fun ω ↦ Real.sqrt 2 * (B t.toNNReal ω - B s.toNNReal ω)) =
        (gaussianReal 0 ((|(t.toNNReal : ℝ) - (s.toNNReal : ℝ)| ^
          (2 * (α / 2))).toNNReal)).map (Real.sqrt 2 * ·) := by
      change P.map ((Real.sqrt 2 * ·) ∘ (B t.toNNReal - B s.toNNReal)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsub.aemeasurable, hsub.map_eq]
    rw [hmap, gaussianReal_map_const_mul, mul_zero]; congr 1; ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
      show 2 * (α / 2) = α by ring, Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs,
      abs_of_nonneg (sub_nonneg.mpr hst),
      Real.coe_toNNReal _ (Real.rpow_nonneg (sub_nonneg.mpr hst) α),
      Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (t - s) ^ α)]
  refine (lintegral_congr fun _ ↦ ?_).trans (htilt.trans ?_)
  · rw [hG_var, show 2 * s ^ α / 2 = s ^ α by ring]
    dsimp [F]; rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add, add_min]
    congr 2; congr 1 <;> ring
  · have hm := lintegral_map' (f := fun z : ℝ ↦ ENNReal.ofReal (exp (min 0 (z - σ ^ 2 / 2))))
      (by fun_prop) hX_law.aemeasurable
    rw [hX_law.map_eq] at hm
    refine (lintegral_congr fun _ ↦ ?_).trans (hm.symm.trans ?_)
    · dsimp [F]; rw [cov_sqrt_two_fbm_inc hα0 hB hs hst, hσ_sq]; congr 3; ring
    · rw [show gaussianReal 0 (2 * (t - s) ^ α).toNNReal = (gaussianReal 0 1).map (σ * ·) by
          rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext
          simp only [NNReal.coe_mk, hσ_sq,
            Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (t - s) ^ α)],
        lintegral_map (by fun_prop) (by fun_prop)]

private lemma sum_inv_sq_range_le_two (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases n with _ | k
  · simp
  · suffices h : ∑ m ∈ Finset.range (k + 1), (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        2 - ((k + 1 : ℕ) : ℝ)⁻¹ by linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ by positivity]
    induction k with
    | zero => norm_num
    | succ p ih =>
      rw [Finset.sum_range_succ]; push_cast at ih ⊢
      set x : ℝ := (p : ℝ) + 1; have hx : 0 < x := by positivity
      have hstep : ((x + 1) ^ 2)⁻¹ ≤ x⁻¹ - (x + 1)⁻¹ := by
        rw [inv_sub_inv hx.ne' (by positivity), show x + 1 - x = 1 by ring, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      linarith

/-- **Strict positivity of the Pickands constant**: `0 < pickandsConst α` for `0 < α ≤ 2`. -/
theorem zero_lt_pickandsConst {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) : 0 < pickandsConst α := by
  obtain ⟨P, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  set k : ℕ := Nat.ceil (2 / α)
  have hk_ge : 2 ≤ (k : ℝ) * α := (div_le_iff₀ hα0).mp (Nat.le_ceil (2 / α))
  set C : ℝ := (k.factorial : ℝ) * 4 ^ k
  set δ : ℝ := max 1 ((4 * C) ^ (1 / ((k : ℝ) * α)))
  have hδ_pos : 0 < δ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hδ_pow : 4 * C ≤ δ ^ ((k : ℝ) * α) := by
    have hka : 0 < (k : ℝ) * α := lt_of_lt_of_le (by norm_num) hk_ge
    refine (show 4 * C = ((4 * C) ^ (1 / ((k : ℝ) * α))) ^ ((k : ℝ) * α) by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * C),
        one_div_mul_cancel hka.ne', Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hka.le)
  have htail_bound (m : ℕ) (hm : 1 ≤ m) :
      exp (-(((m : ℝ) * δ) ^ α) / 4) ≤ (1 / 4) * ((m : ℝ) ^ 2)⁻¹ := by
    set u : ℝ := ((m : ℝ) * δ) ^ α / 4
    have hu_pos : 0 < u := by positivity
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hexp_neg : exp (-u) ≤ (k.factorial : ℝ) / u ^ k := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos u) (pow_pos hu_pos k)]
      have h := mul_le_mul_of_nonneg_right
        (Real.pow_div_factorial_le_exp u hu_pos.le k) hfact_pos.le
      rw [div_mul_cancel₀ _ hfact_pos.ne'] at h; linarith
    have hu_pow : u ^ k = ((m : ℝ) ^ ((k : ℝ) * α) * δ ^ ((k : ℝ) * α)) / 4 ^ k := by
      dsimp [u]; rw [div_pow, ← Real.rpow_natCast (((m : ℝ) * δ) ^ α) k,
        ← Real.rpow_mul (by positivity), mul_comm α (k : ℝ),
        Real.mul_rpow (by positivity) hδ_pos.le]
    have hm_pow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ ((k : ℝ) * α) := by
      rw [← Real.rpow_natCast (m : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by simpa using hk_ge)
    rw [show exp (-(((m : ℝ) * δ) ^ α) / 4) = exp (-u) by dsimp [u]; ring_nf]
    refine hexp_neg.trans ?_; rw [hu_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    refine (show (k.factorial : ℝ) * 4 ^ k =
        (1 / 4) * ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) ^ 2 * (4 * C)) by
      dsimp [C]; field_simp [hm_pos.ne']).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul hm_pow hδ_pow (by positivity) (by positivity))
        (by positivity))
  have hlower (n : ℕ) (hn : 1 ≤ n) :
      (1 / 2 : ℝ) * (n : ℝ) ≤ pickandsConstWindow α ((n : ℝ) * δ) := by
    have hnT : 0 ≤ (n : ℝ) * δ := by positivity
    rw [pickandsConstWindow_eq_integral hα0 hα2 hnT hB]
    let a : (ℝ≥0 → ℝ) → ℕ → ℝ := fun ω j ↦
      Real.sqrt 2 * B ((j : ℝ) * δ).toNNReal ω - ((j : ℝ) * δ) ^ α
    have hpt_k (j : ℕ) :=
      integrable_and_integral_exp_pickandsPoint hα0 hB (s := (j : ℝ) * δ) (by positivity)
    have hint_pair (j k : ℕ) : Integrable (fun ω ↦ exp (min (a ω j) (a ω k))) P :=
      (hpt_k j).1.mono' (Real.continuous_exp.measurable.comp_aemeasurable
        ((((hB.aemeasurable _).const_mul _).sub aemeasurable_const).inf
          (((hB.aemeasurable _).const_mul _).sub aemeasurable_const))).aestronglyMeasurable
        (.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (min_le_left _ _))
    have hE_pair (j k : ℕ) (hjk : j < k) :
        ∫ ω, exp (min (a ω j) (a ω k)) ∂P ≤ exp (-((((k - j : ℕ) : ℝ) * δ) ^ α) / 4) := by
      rw [integral_exp_min_fbm_pair hα0 hB (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk.le) hδ_pos.le),
        show (k : ℝ) * δ - (j : ℝ) * δ = ((k - j : ℕ) : ℝ) * δ by rw [Nat.cast_sub hjk.le]; ring]
      refine (mul_le_mul_of_nonneg_left (gaussianQ_le_half_mul_exp_neg_sq_div_two
        (x := Real.sqrt (2 * (((k - j : ℕ) : ℝ) * δ) ^ α) / 2) (by positivity))
        (by positivity)).trans_eq ?_
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring_nf
    have hint_s1 : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, exp (a ω k)) P :=
      integrable_finsetSum _ fun j _ ↦ (hpt_k j).1
    have hint_s2 : Integrable (fun ω ↦ ∑ j ∈ Finset.range n,
        ∑ k ∈ Finset.Ico (j + 1) n, exp (min (a ω j) (a ω k))) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_pair j k
    have hint_le := integral_mono_ae (hint_s1.sub hint_s2)
      (integrable_exp_pickandsDriftSup hα0 hB hnT) <| by
        filter_upwards [hB.ae_continuous] with ω hω
        refine (bonferroni_exp_range hn (a ω)).trans (exp_le_exp.mpr (Finset.sup'_le _ _
          fun j hj ↦ le_csSup (isCompact_Icc.image_of_continuousOn
              (continuousOn_pickandsDrift hα0 hω 0 ((n : ℝ) * δ))).bddAbove
            ⟨(j : ℝ) * δ, ⟨by positivity, mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_range.mp hj).le) hδ_pos.le⟩, rfl⟩))
    simp only [Pi.sub_apply] at hint_le
    rw [integral_sub hint_s1 hint_s2, integral_finsetSum _ fun j _ ↦ (hpt_k j).1,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_pair j k,
      Finset.sum_congr rfl fun j _ ↦ (hpt_k j).2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hint_le
    have hinner (j : ℕ) :
        ∫ ω, (∑ k ∈ Finset.Ico (j + 1) n, exp (min (a ω j) (a ω k))) ∂P ≤ (1 / 2 : ℝ) := by
      rw [integral_finsetSum _ fun k _ ↦ hint_pair j k]
      calc ∑ k ∈ Finset.Ico (j + 1) n, ∫ ω, exp (min (a ω j) (a ω k)) ∂P
          ≤ ∑ k ∈ Finset.Ico (j + 1) n, (1 / 4) * (((k - j : ℕ) : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun k hk ↦
              (hE_pair j k (by have := (Finset.mem_Ico.mp hk).1; omega)).trans
                (htail_bound (k - j) (by have := (Finset.mem_Ico.mp hk).1; omega))
        _ = ∑ m ∈ Finset.range (n - (j + 1)), (1 / 4) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [show j + 1 + m - j = m + 1 by omega]
        _ ≤ 1 / 2 := by rw [← Finset.mul_sum]; linarith [sum_inv_sq_range_le_two (n - (j + 1))]
    have hdouble_le : ∑ j ∈ Finset.range n, ∫ ω,
        (∑ k ∈ Finset.Ico (j + 1) n, exp (min (a ω j) (a ω k))) ∂P ≤ (1 / 2 : ℝ) * (n : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ hinner j).trans_eq (by simp [mul_comm])
    linarith
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * δ)) <| ge_of_tendsto
    ((tendsto_pickandsConstWindow_div hα0 hα2).comp
      (Tendsto.atTop_mul_const hδ_pos tendsto_natCast_atTop_atTop)) <| by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (mul_pos hn_pos hδ_pos)]
    linarith [hlower n hn, show 1 / (2 * δ) * ((n : ℝ) * δ) = (1 / 2 : ℝ) * (n : ℝ) by
      field_simp [hδ_pos.ne']]

/-! ### Exact classical value at `α = 2` (via upstream `pickandsHorizon_two`) -/

/-- **Exact Pickands window formula at `α = 2`**: for every `0 ≤ T`,
`pickandsConstWindow 2 T = 1 + T / Real.sqrt Real.pi`. -/
theorem pickandsConstWindow_two {T : ℝ} (hT : 0 ≤ T) :
    pickandsConstWindow 2 T = 1 + T / Real.sqrt Real.pi := by
  rw [pickandsConstWindow_eq_pickandsHorizon (by norm_num) le_rfl hT, pickandsHorizon_two hT]

/-! ### Exact classical value at `α = 1` (`pickandsConst 1 = 1`) via Laplace determinacy -/

private lemma measure_levelPassageTime_neg_half_eq_exp_mul_pos_half
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a : ℝ} (ha : 0 < a) (S : ℝ≥0) :
    P {ω | levelPassageTime (driftedBrownian (-(1 / 2)) 1 W) a ω ≤ S} =
      ENNReal.ofReal (exp (-a)) *
        P {ω | levelPassageTime (driftedBrownian (1 / 2) 1 W) a ω ≤ S} := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  set τm := levelPassageTime (driftedBrownian (-(1 / 2)) 1 W) a
  set τp := levelPassageTime (driftedBrownian (1 / 2) 1 W) a
  have hτ (μ : ℝ) : Measurable (levelPassageTime (driftedBrownian μ 1 W) a) :=
    measurable_levelPassageTime
      (measurable_driftedBrownian _ _ fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl)
      (fun ω ↦ continuous_driftedBrownian _ _ (hcont ω)) a
  have hτm : Measurable τm := hτ (-(1 / 2)); have hτp : Measurable τp := hτ (1 / 2)
  let μ₁ : Measure ℝ≥0 := (P.restrict {ω | τm ω < ⊤}).map fun ω ↦ (τm ω).untopD 0
  let μ₂ : Measure ℝ≥0 :=
    (exp (-a)).toNNReal • (P.restrict {ω | τp ω < ⊤}).map fun ω ↦ (τp ω).untopD 0
  have : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have : IsFiniteMeasure μ₂ := by dsimp [μ₂]; infer_instance
  have hset := congrArg (fun ν : Measure ℝ≥0 ↦ ν (Iic S)) <|
    TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq (μ := μ₁) (ν := μ₂) fun lam hlam ↦ by
      dsimp [μ₁, μ₂]
      rw [integral_map (hτm.untopD 0).aemeasurable (by fun_prop),
        ← integral_indicator (measurableSet_lt hτm measurable_const),
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (exp_pos _).le,
        integral_map (hτp.untopD 0).aemeasurable (by fun_prop),
        ← integral_indicator (measurableSet_lt hτp measurable_const),
        hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
          hcont h0 (-(1 / 2)) ha hlam,
        hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
          hcont h0 (1 / 2) ha hlam, ← exp_add]
      congr 1; rw [neg_sq]; ring
  dsimp [μ₁, μ₂] at hset
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (exp_pos _).le,
    Measure.map_apply (hτm.untopD 0) measurableSet_Iic,
    Measure.map_apply (hτp.untopD 0) measurableSet_Iic,
    Measure.restrict_apply ((hτm.untopD 0) measurableSet_Iic),
    Measure.restrict_apply ((hτp.untopD 0) measurableSet_Iic)] at hset
  have hpre {τ : Ω → WithTop ℝ≥0} :
      (fun ω ↦ (τ ω).untopD 0) ⁻¹' Iic S ∩ {ω | τ ω < ⊤} = {ω | τ ω ≤ S} := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq]
    rcases eq_or_ne (τ ω) ⊤ with h | h
    · simp only [h, lt_self_iff_false, and_false, false_iff]
      exact not_le.mpr (WithTop.coe_lt_top S)
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
      simp only [← hr, WithTop.untopD_coe, WithTop.coe_lt_top, and_true, WithTop.coe_le_coe]
  rwa [hpre, hpre] at hset

private lemma isFractionalBrownianMotion_half_timeScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    IsFractionalBrownianMotion (1 / 2)
      (fun (t : ℝ≥0) (ω : Ω) ↦ (Real.sqrt 2)⁻¹ * W ((2 : ℝ≥0) * t) ω) P := by
  have hW_fbm := isBrownianReal_iff_isFractionalBrownianMotion_half.mp hW
  exact
    { isGaussianProcess := by
        simpa [Function.comp_def] using
          (hW_fbm.isGaussianProcess.comp_right (fun t : ℝ≥0 ↦ (2 : ℝ≥0) * t)).smul
            (fun _ ↦ (Real.sqrt 2)⁻¹)
      integral_eval := fun t ↦ by rw [integral_const_mul, hW_fbm.integral_eval, mul_zero]
      covariance_eval := fun s t ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right, hW_fbm.covariance_eval,
          fbmCov_half, fbmCov_half, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
          ← mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2), ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt (by positivity), ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
      ae_continuous := hW_fbm.ae_continuous.mono fun _ hω ↦
        continuous_const.mul (hω.comp (continuous_const.mul continuous_id)) }

private lemma processRunningMax_drifted_nonneg {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (μ : ℝ) (S : ℝ≥0) (ω : Ω) :
    0 ≤ processRunningMax (driftedBrownian μ 1 W) S ω := by
  rw [← show driftedBrownian μ 1 W 0 ω = 0 by simp [driftedBrownian_apply, h0 ω]]
  exact le_processRunningMax_of_mem_Icc
    (continuous_driftedBrownian _ _ (hcont ω)) ⟨le_rfl, zero_le⟩

private lemma integrable_processRunningMax_brownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (S : ℝ≥0) :
    Integrable (processRunningMax W S) P := by
  have : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hM0_eq (ω : Ω) :
      processRunningMax W S ω = sSup ((fun t : ℝ ↦ W t.toNNReal ω) '' Icc 0 (S : ℝ)) := by
    rw [processRunningMax_def]; congr 1; ext y; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨(t : ℝ), ⟨t.coe_nonneg, by exact_mod_cast ht.2⟩, by simpa using hy⟩,
      fun ⟨t, ht, hy⟩ ↦ ⟨t.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩, hy⟩⟩
  have hexp_int : Integrable (fun ω ↦ exp (processRunningMax W S ω)) P := by
    rcases eq_or_lt_of_le S.coe_nonneg with hS0 | hS_pos
    · rw [show (fun ω ↦ exp (processRunningMax W S ω)) = fun _ ↦ (1 : ℝ) from
        funext fun ω ↦ by simp [hM0_eq ω, ← hS0, h0 ω]]; exact integrable_const 1
    · have hW_fbm := isBrownianReal_iff_isFractionalBrownianMotion_half.mp hW
      simpa only [Function.comp_apply, one_mul, ← hM0_eq] using
        integrable_exp_sSup_gaussian (hW.isGaussianProcess.comp_right Real.toNNReal)
          hS_pos one_pos one_pos (fun t _ ↦ hW_fbm.integral_eval _)
          (.of_forall fun ω ↦ ((hcont ω).comp continuous_real_toNNReal).continuousOn)
          (fun s hs t ht ↦ by
            simp only [Function.comp_apply]
            rw [hW_fbm.integral_sub_sq (by norm_num), show 2 * (1 / 2 : ℝ) = 1 by norm_num,
              Real.rpow_one, Real.rpow_one, one_mul,
              Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1, abs_sub_comm]) 1
  refine hexp_int.mono' (measurable_processRunningMax hmeas hcont S).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (h0 ω ▸ le_processRunningMax_of_mem_Icc (hcont ω) ⟨le_rfl, zero_le⟩)]
  exact (add_one_le_exp _).trans' (by linarith)

private lemma integrable_processRunningMax_drifted_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (S : ℝ≥0) :
    Integrable (processRunningMax (driftedBrownian (1 / 2) 1 W) S) P := by
  have : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  refine ((integrable_processRunningMax_brownian hW hmeas hcont h0 S).add
    (integrable_const ((S : ℝ) / 2))).mono'
    (measurable_processRunningMax (measurable_driftedBrownian _ _ hmeas)
      (fun ω ↦ continuous_driftedBrownian _ _ (hcont ω)) S).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (processRunningMax_drifted_nonneg hcont h0 (1 / 2) S ω), Pi.add_apply,
    processRunningMax_le_iff (continuous_driftedBrownian _ _ (hcont ω)) S]
  intro t ht; rw [driftedBrownian_apply, one_mul]
  linarith [le_processRunningMax_of_mem_Icc (hcont ω) ht, (by exact_mod_cast ht.2 : (t : ℝ) ≤ S)]

/-- **Exact Pickands window identity at `α = 1`**: for any standard Brownian motion `W` on
`(Ω, P)` with `W 0 = 0` and continuous paths, and every `0 ≤ T`,
`pickandsConstWindow 1 T = 1 + ∫ ω, processRunningMax (driftedBrownian (1/2) 1 W) (2*T) ω ∂P`. -/
theorem pickandsConstWindow_one_eq_one_add_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {T : ℝ} (hT : 0 ≤ T) :
    pickandsConstWindow 1 T =
      1 + ∫ ω, processRunningMax (driftedBrownian (1 / 2) 1 W) (2 * T).toNNReal ω ∂P := by
  have : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hfilt := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    fun t ↦ (hmeas t).stronglyMeasurable
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Real.sqrt 2)⁻¹ * W ((2 : ℝ≥0) * t) ω
  rw [pickandsConstWindow_eq_one_add_integral one_pos (by norm_num) hT
    (isFractionalBrownianMotion_half_timeScale hW)]
  set S : ℝ≥0 := (2 * T).toNNReal
  have hS_coe : (S : ℝ) = 2 * T := Real.coe_toNNReal (2 * T) (by positivity)
  have hsup_eq (ω : Ω) :
      pickandsDriftSup 1 B T ω = processRunningMax (driftedBrownian (-(1 / 2)) 1 W) S ω := by
    rw [pickandsDriftSup_apply, processRunningMax_def]; congr 1; ext y
    simp only [mem_image, mem_Icc]; refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
      refine ⟨(2 * t).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal (by linarith)⟩, ?_⟩
      dsimp only [B]
      rw [driftedBrownian_apply, one_mul, Real.coe_toNNReal _ (by positivity), Real.rpow_one,
        show (2 : ℝ≥0) * t.toNNReal = (2 * t).toNNReal by
          ext; simp [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * t)],
        mul_inv_cancel_left₀ (Real.sqrt_pos.mpr two_pos).ne']; ring
    · rintro ⟨s, ⟨_, hsS⟩, rfl⟩
      have hs_le : (s : ℝ) ≤ 2 * T := by rw [← hS_coe]; exact_mod_cast hsS
      refine ⟨(s : ℝ) / 2, ⟨by positivity, by linarith⟩, ?_⟩
      dsimp only [B]
      rw [driftedBrownian_apply, one_mul, Real.rpow_one,
        show (2 : ℝ≥0) * ((s : ℝ) / 2).toNNReal = s by
          ext; simp [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (s : ℝ) / 2)]; ring,
        mul_inv_cancel_left₀ (Real.sqrt_pos.mpr two_pos).ne']; ring
  set Mp : Ω → ℝ := processRunningMax (driftedBrownian (1 / 2) 1 W) S
  have hset_eq (μ y : ℝ) : {ω | y ≤ processRunningMax (driftedBrownian μ 1 W) S ω} =
      {ω | levelPassageTime (driftedBrownian μ 1 W) y ω ≤ S} :=
    Set.ext fun ω ↦ (levelPassageTime_le_iff_le_processRunningMax
      (continuous_driftedBrownian _ _ (hcont ω)) S y).symm
  congr 1
  rw [setIntegral_congr_fun (g := fun y ↦ P.real {ω | y ≤ Mp ω}) measurableSet_Ioi
    fun y (hy : 0 < y) ↦ by
      dsimp only [Mp]
      rw [show {ω | y ≤ pickandsDriftSup 1 B T ω} =
            {ω | y ≤ processRunningMax (driftedBrownian (-(1 / 2)) 1 W) S ω} from
          Set.ext fun ω ↦ by simp only [mem_ofPred_eq, hsup_eq ω],
        hset_eq (-(1 / 2)) y, hset_eq (1 / 2) y, Measure.real,
        measure_levelPassageTime_neg_half_eq_exp_mul_pos_half hfilt hcont h0 hy S,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, ← mul_assoc, ← exp_add,
        add_neg_cancel, exp_zero, one_mul]; rfl]
  have hMp_int := integrable_processRunningMax_drifted_half hW hmeas hcont h0 S
  exact (hMp_int.integral_eq_integral_meas_le
    (.of_forall fun ω ↦ processRunningMax_drifted_nonneg hcont h0 (1 / 2) S ω)).symm

/-- **Exact Pickands constant at `α = 1`**: `pickandsConst 1 = 1`. -/
theorem pickandsConst_one : pickandsConst 1 = 1 := by
  have hW := isBrownianReal_gluedWienerProcess; have hmeas := measurable_gluedWienerProcess
  have hcont := continuous_gluedWienerProcess; have h0 := gluedWienerProcess_zero
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (hmeas t).stronglyMeasurable
  have hbounds (T : ℝ) (hT : 0 < T) :
      1 + T ≤ pickandsConstWindow 1 T ∧
        pickandsConstWindow 1 T ≤ 1 + T + Real.sqrt (4 * T / Real.pi) := by
    rw [pickandsConstWindow_one_eq_one_add_integral hW hmeas hcont h0 hT.le]
    set S : ℝ≥0 := (2 * T).toNNReal
    have hS_coe : (S : ℝ) = 2 * T := Real.coe_toNNReal (2 * T) (by positivity)
    set Mp := processRunningMax (driftedBrownian (1 / 2) 1 gluedWienerProcess) S
    have hM0_int := integrable_processRunningMax_brownian hW hmeas hcont h0 S
    have hMp_int := integrable_processRunningMax_drifted_half hW hmeas hcont h0 S
    have hW_int : Integrable (gluedWienerProcess S) stdWienerInfinitePi := hW.integrable_eval S
    have hE_lo := integral_mono (hW_int.add (integrable_const T)) hMp_int fun ω ↦ by
      have hmem := le_processRunningMax_of_mem_Icc
        (continuous_driftedBrownian (1 / 2) 1 (hcont ω))
        (right_mem_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ S))
      rw [driftedBrownian_apply, one_mul, hS_coe] at hmem; dsimp [Mp]; linarith
    have hE_hi := integral_mono hMp_int (hM0_int.add (integrable_const T)) fun ω ↦ by
      dsimp [Mp]; rw [processRunningMax_le_iff (continuous_driftedBrownian _ _ (hcont ω)) S]
      intro t ht; rw [driftedBrownian_apply, one_mul]
      linarith [le_processRunningMax_of_mem_Icc (hcont ω) ht,
        (by rw [← hS_coe]; exact_mod_cast ht.2 : (t : ℝ) ≤ 2 * T)]
    simp only [Pi.add_apply] at hE_lo hE_hi
    rw [integral_add hW_int (integrable_const T), hW.integral_eval, zero_add,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hE_lo
    rw [integral_add hM0_int (integrable_const T),
      hfilt.integral_processRunningMax hcont h0 (Real.toNNReal_pos.mpr (by positivity)),
      hS_coe, integral_const, probReal_univ, smul_eq_mul, one_mul,
      show 2 * (2 * T) = 4 * T by ring] at hE_hi
    constructor <;> linarith
  exact tendsto_nhds_unique (tendsto_pickandsConstWindow_div (α := 1) one_pos (by norm_num))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_congr' (f₁ := fun T : ℝ ↦ T⁻¹ + 1) (f₂ := fun T : ℝ ↦ (1 + T) / T)
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
              field_simp [hT.ne'])).mp <| by
        simpa only [zero_add] using
          tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ))))
      ((tendsto_congr'
          (f₁ := fun T : ℝ ↦ T⁻¹ + 1 + Real.sqrt (4 / Real.pi) * (Real.sqrt T)⁻¹)
          (f₂ := fun T : ℝ ↦ (1 + T + Real.sqrt (4 * T / Real.pi)) / T) (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [show 4 * T / Real.pi = (4 / Real.pi) * T by ring, Real.sqrt_mul (by positivity)]
        field_simp [hT.ne', (Real.sqrt_pos.mpr hT).ne']
        ring_nf; rw [Real.sq_sqrt hT.le]; ring)).mp <| by
        simpa only [Function.comp_def, zero_add, mul_zero, add_zero] using
          (tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))).add
            ((tendsto_const_nhds (x := Real.sqrt (4 / Real.pi))).mul
              (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)))
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          exact div_le_div_of_nonneg_right (hbounds T hT).1 hT.le)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          exact div_le_div_of_nonneg_right (hbounds T hT).2 hT.le))

end ProbabilityTheory
