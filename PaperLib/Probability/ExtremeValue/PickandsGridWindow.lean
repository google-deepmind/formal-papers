module

public import PaperLib.Probability.ExtremeValue.PickandsConstant
public import PaperLib.Probability.Gaussian.DyadicChaining

import PaperLib.Probability.ExtremeValue.StationaryGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Discrete Dyadic Pickands Window Functional and Gaussian Coupling

Develops the discrete dyadic Pickands window functional `H_α^{(m)}(S)` together with the
dyadic grid supremum approximation, standard-Gaussian conditioning change of variables, and
finite-dimensional Gaussian maximum Portmanteau bounds used in Pickands's short-interval
extreme-value asymptotics, strictly under standard Lean axioms:

* `dyadicGridPoint_mono_sup`, `exists_dyadic_subinterval`,
  `sSup_image_Icc_eq_iSup_dyadicGridPoint`: monotone dyadic approximation of the supremum of a
  continuous function on a compact interval `[a, b]`.
* `pickandsDriftGridMax` and `pickandsConstWindowGrid`: the level-`m` dyadic grid maximum of
  drifted fractional Brownian motion and its canonical exponential expectation, together with
  almost-sure dominance by `pickandsDriftSup` (`pickandsDriftGridMax_le_pickandsDriftSup_ae`),
  law independence (`pickandsConstWindowGrid_eq_integral`), layer-cake tail-integral
  representation (`pickandsConstWindowGrid_eq_integral_tail`), monotonicity bound
  (`pickandsConstWindowGrid_le`), and convergence to `pickandsConstWindow`
  (`tendsto_pickandsConstWindowGrid`).
* `measureReal_indep_gaussian_change_var`: conditioning an event `(X, Z) ∈ E` on an independent
  standard Gaussian variable `X` with the Pickands change of variables `y = u - w / u`.
* `gaussian_max_drift_portmanteau`: Portmanteau upper and lower tail bounds for maxima of
  converging centered finite-dimensional Gaussian vectors with converging drifts, proved by
  coupling via continuous functional calculus matrix square roots.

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
open scoped ENNReal NNReal Topology Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Auxiliary measurability and finite-dimensional Gaussian law lemmas -/

section Auxiliary

private lemma probReal_le_one_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measurable_finset_sup' {ι α : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · have h : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
        funext fun _ ↦ Finset.sup'_insert ht _
      rw [h]; exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma continuous_finset_sup' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · have h : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
        funext fun _ ↦ Finset.sup'_insert ht _
      rw [h]; exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma aemeasurable_univ_sup' {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (hne : (Finset.univ : Finset ι).Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ Finset.univ.sup' hne (fun i ↦ f i ω)) P :=
  (measurable_finset_sup' hne fun i _ ↦ (continuous_apply i).measurable).comp_aemeasurable
    (AEMeasurable.of_eval hf)

private lemma hasGaussianLaw_eval_finite {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω]
    {P : Measure Ω} {U : κ → Ω → ℝ} (hU : IsGaussianProcess U P) :
    HasGaussianLaw (fun ω (k : κ) ↦ U k ω) P := by
  have := Fintype.ofFinite κ
  let e : (↥(Finset.univ : Finset κ) → ℝ) ≃L[ℝ] (κ → ℝ) :=
    { toFun := fun f k ↦ f ⟨k, Finset.mem_univ k⟩, invFun := fun f k ↦ f k.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_pi fun k ↦
        continuous_apply (⟨k, Finset.mem_univ k⟩ : ↥(Finset.univ : Finset κ)),
      continuous_invFun := continuous_pi fun k ↦ continuous_apply k.val }
  exact (hU.hasGaussianLaw Finset.univ).map_equiv_fun e

private lemma integral_map_eval_apply {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {R : Measure Ω} {W : κ → Ω → ℝ} (hW : IsGaussianProcess W R) (k : κ) :
    (∫ x, id x ∂(R.map (fun ω k ↦ W k ω))) k = ∫ ω, W k ω ∂R := by
  have : IsProbabilityMeasure R := hW.isProbabilityMeasure
  have hWg := hasGaussianLaw_eval_finite hW
  have : IsGaussian (R.map (fun ω k ↦ W k ω)) := hWg.isGaussian_map
  have hpr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).integral_comp_comm
    (IsGaussian.integrable_id (μ := R.map (fun ω k ↦ W k ω)))
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k)
    (∫ x, id x ∂(R.map (fun ω k ↦ W k ω))) = _
  rw [← hpr]; simpa using integral_map hWg.aemeasurable (continuous_apply k).aestronglyMeasurable

private lemma covarianceBilinDual_map_eval {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {R : Measure Ω} {W : κ → Ω → ℝ}
    (hW : IsGaussianProcess W R) (L₁ L₂ : StrongDual ℝ (κ → ℝ)) :
    covarianceBilinDual (R.map (fun ω k ↦ W k ω)) L₁ L₂ =
      ∑ i : κ, ∑ j : κ, L₁ (by classical exact Pi.single i 1) *
        L₂ (by classical exact Pi.single j 1) * cov[W i, W j; R] := by
  classical
  have : IsProbabilityMeasure R := hW.isProbabilityMeasure
  have hWg := hasGaussianLaw_eval_finite hW
  have : IsGaussian (R.map (fun ω k ↦ W k ω)) := hWg.isGaussian_map
  have hdecomp (L : StrongDual ℝ (κ → ℝ)) (x : κ → ℝ) :
      L x = ∑ k : κ, L (Pi.single k 1) * x k := by
    have hx : x = ∑ k : κ, x k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, mul_comm]
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covariance_map L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable
      hWg.aemeasurable,
    show (L₁ ∘ fun ω k ↦ W k ω) = fun ω ↦ ∑ i : κ, L₁ (Pi.single i 1) * W i ω from
      funext fun _ ↦ hdecomp L₁ _,
    show (L₂ ∘ fun ω k ↦ W k ω) = fun ω ↦ ∑ j : κ, L₂ (Pi.single j 1) * W j ω from
      funext fun _ ↦ hdecomp L₂ _,
    covariance_fun_sum_fun_sum (fun i ↦ ((hW.hasGaussianLaw_eval i).memLp_two).const_mul _)
      (fun j ↦ ((hW.hasGaussianLaw_eval j).memLp_two).const_mul _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

private lemma map_eq_of_isGaussianProcess_finite {κ Ω₁ Ω₂ : Type*} [Finite κ]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω₁} {Q : Measure Ω₂}
    {U : κ → Ω₁ → ℝ} {V : κ → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hmean : ∀ k : κ, ∫ ω, U k ω ∂P = ∫ ω, V k ω ∂Q)
    (hcov : ∀ i j : κ, cov[U i, U j; P] = cov[V i, V j; Q]) :
    P.map (fun ω k ↦ U k ω) = Q.map (fun ω k ↦ V k ω) := by
  have := Fintype.ofFinite κ
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  have : IsGaussian (P.map (fun ω k ↦ U k ω)) := (hasGaussianLaw_eval_finite hU).isGaussian_map
  have : IsGaussian (Q.map (fun ω k ↦ V k ω)) := (hasGaussianLaw_eval_finite hV).isGaussian_map
  refine IsGaussian.ext_covarianceBilinDual (funext fun k ↦ by
    rw [integral_map_eval_apply hU k, integral_map_eval_apply hV k, hmean k]) (by
    ext L₁ L₂
    rw [covarianceBilinDual_map_eval hU L₁ L₂, covarianceBilinDual_map_eval hV L₁ L₂]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcov i j])

private lemma measureReal_preimage_eq_of_map_eq {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β] {P : Measure Ω₁} {Q : Measure Ω₂}
    {f : Ω₁ → β} {g : Ω₂ → β} (hf : AEMeasurable f P) (hg : AEMeasurable g Q)
    (hmap : P.map f = Q.map g) {s : Set β} (hs : MeasurableSet s) :
    P.real (f ⁻¹' s) = Q.real (g ⁻¹' s) := by
  rw [Measure.real, Measure.real, ← Measure.map_apply_of_aemeasurable hf hs, hmap,
    Measure.map_apply_of_aemeasurable hg hs]

end Auxiliary

/-! ### Dyadic grid supremum approximation on compact intervals -/

section DyadicApproximation

/-- The level-`m` dyadic grid maximum of any real-valued function `f` on `[a, b]` is monotone
increasing in the dyadic resolution `m`. -/
theorem dyadicGridPoint_mono_sup {a b : ℝ} (f : ℝ → ℝ) :
    Monotone (fun m : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (2 ^ m + 1) ↦ f (dyadicGridPoint a b m j))) :=
  monotone_nat_of_le_succ fun m ↦ Finset.sup'_le _ _ fun j _ ↦ by
    let j' : Fin (2 ^ (m + 1) + 1) := ⟨2 * j.val, by have := j.isLt; rw [pow_succ]; omega⟩
    rw [show dyadicGridPoint a b m j = dyadicGridPoint a b (m + 1) j' by
      simp only [dyadicGridPoint_apply, j', Nat.cast_mul, Nat.cast_ofNat, pow_succ]; field_simp]
    exact Finset.le_sup' (fun i ↦ f (dyadicGridPoint a b (m + 1) i)) (Finset.mem_univ j')

/-- Every point `t ∈ [a, b]` (`a < b`) lies in one of the `2 ^ m` level-`m` dyadic subintervals
of `[a, b]`. -/
theorem exists_dyadic_subinterval {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (m : ℕ) :
    ∃ k : Fin (2 ^ m),
      t ∈ Icc (dyadicGridPoint a b m ⟨k.val, by omega⟩)
        (dyadicGridPoint a b m ⟨k.val + 1, by omega⟩) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  by_cases htb : t = b
  · refine ⟨⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩,
      htb ▸ (dyadicGridPoint_mem_Icc hab.le m _).2, ?_⟩
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hlast : (⟨2 ^ m - 1 + 1, by omega⟩ : Fin (2 ^ m + 1)) =
        ⟨2 ^ m, Nat.lt_succ_self _⟩ := by ext; dsimp; omega
    rw [htb, hlast, dyadicGridPoint_last]
  · set q : ℝ := (t - a) / (b - a) * (2 : ℝ) ^ m
    have hq0 : 0 ≤ q := by have := ht.1; positivity
    have hq_lt : q < (2 : ℝ) ^ m := by
      have hlt : (t - a) / (b - a) < 1 :=
        (div_lt_one hba).mpr (by linarith [lt_of_le_of_ne ht.2 htb])
      simpa [q] using mul_lt_mul_of_pos_right hlt h2m
    have hq_eq : (b - a) * q = (t - a) * (2 : ℝ) ^ m := by dsimp [q]; field_simp [hba.ne']
    refine ⟨⟨⌊q⌋₊, by exact_mod_cast (Nat.floor_le hq0).trans_lt hq_lt⟩, ?_, ?_⟩
    · simp only [dyadicGridPoint_apply]
      rw [← le_sub_iff_add_le', div_le_iff₀ h2m]
      linarith [mul_le_mul_of_nonneg_left (Nat.floor_le hq0) hba.le]
    · simp only [dyadicGridPoint_apply, Nat.cast_add, Nat.cast_one]
      rw [← sub_le_iff_le_add', le_div_iff₀ h2m]
      linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one q).le hba.le]

/-- The supremum of a continuous function `f` on a nonempty compact interval `[a, b]` equals the
supremum over `m : ℕ` of its level-`m` dyadic grid maxima. -/
theorem sSup_image_Icc_eq_iSup_dyadicGridPoint {a b : ℝ} (hab : a ≤ b)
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
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr hab).image f) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_)
    (ciSup_le hle)
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    refine le_trans ?_ (le_ciSup hbdd_sup 0)
    simpa only [sup_m, dyadicGridPoint_zero t t 0] using Finset.le_sup'
      (fun j : Fin (2 ^ 0 + 1) ↦ f (dyadicGridPoint t t 0 j))
      (Finset.mem_univ ⟨0, Nat.succ_pos _⟩)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hf t ht ε hε
    obtain ⟨m, hm⟩ := ((tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) :
      Tendsto (fun m : ℕ ↦ (b - a) / (2 : ℝ) ^ m) atTop (𝓝 0)).eventually (gt_mem_nhds hδ)).exists
    obtain ⟨k, hk⟩ := exists_dyadic_subinterval hab_lt ht m
    set j : Fin (2 ^ m + 1) := ⟨k.val, by omega⟩
    have hdist_j : dist (dyadicGridPoint a b m j) t < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk.1)]
      have hgap : dyadicGridPoint a b m ⟨k.val + 1, by omega⟩ - dyadicGridPoint a b m j =
          (b - a) / (2 : ℝ) ^ m := by
        simp only [j, dyadicGridPoint_apply, Nat.cast_add, Nat.cast_one]; ring
      linarith [hk.2]
    have hfc := hdist _ (dyadicGridPoint_mem_Icc hab m j) hdist_j
    rw [Real.dist_eq] at hfc
    linarith [(abs_lt.mp hfc).1, (Finset.le_sup' (fun i ↦ f (dyadicGridPoint a b m i))
      (Finset.mem_univ j)).trans (le_ciSup hbdd_sup m)]

end DyadicApproximation

/-! ### Discrete dyadic Pickands window functional -/

section DiscretePickandsWindow

/-- The level-`m` dyadic grid maximum of the drifted fractional Brownian motion
`max_{0 ≤ j ≤ 2^m} (√2 B(t_{m, j}) - t_{m, j} ^ α)` on `[0, S]`. -/
def pickandsDriftGridMax {Ω : Type*} (α S : ℝ) (m : ℕ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
    Real.sqrt 2 * B (dyadicGridPoint 0 S m j).toNNReal ω - (dyadicGridPoint 0 S m j) ^ α)

/-- Unapplied definitional formula for `ProbabilityTheory.pickandsDriftGridMax`. -/
theorem pickandsDriftGridMax_def {Ω : Type*} :
    @pickandsDriftGridMax Ω = fun α S m B ω ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
        Real.sqrt 2 * B (dyadicGridPoint 0 S m j).toNNReal ω -
          (dyadicGridPoint 0 S m j) ^ α) := by rfl

/-- Evaluation formula for `ProbabilityTheory.pickandsDriftGridMax`. -/
@[simp, grind =]
theorem pickandsDriftGridMax_apply {Ω : Type*} (α S : ℝ) (m : ℕ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    pickandsDriftGridMax α S m B ω =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
        Real.sqrt 2 * B (dyadicGridPoint 0 S m j).toNNReal ω -
          (dyadicGridPoint 0 S m j) ^ α) := by rfl

/-- The canonical level-`m` discrete dyadic Pickands window functional
`H_α^{(m)}(S) = E[exp (pickandsDriftGridMax α S m B)]` for `0 < α ≤ 2` and `S ≥ 0`,
evaluated on the canonical continuous fractional Brownian motion of Hurst index `α / 2`.
Outside `0 < α ≤ 2` it returns `0`; for `0 < α ≤ 2` and `S < 0` it returns `1`. -/
def pickandsConstWindowGrid (α S : ℝ) (m : ℕ) : ℝ :=
  if h : 0 < α ∧ α ≤ 2 then
    if 0 ≤ S then
      let hw := exists_continuous_isFractionalBrownianMotion
        (H := α / 2) (by linarith [h.1]) (by linarith [h.2])
      ∫ ω, exp (pickandsDriftGridMax α S m hw.choose_spec.choose_spec.choose ω) ∂hw.choose
    else 1
  else 0

/-- Unapplied definitional formula for `ProbabilityTheory.pickandsConstWindowGrid`. -/
theorem pickandsConstWindowGrid_def :
    pickandsConstWindowGrid = fun α S m ↦
      if h : 0 < α ∧ α ≤ 2 then
        if 0 ≤ S then
          let hw := exists_continuous_isFractionalBrownianMotion
            (H := α / 2) (by linarith [h.1]) (by linarith [h.2])
          ∫ ω, exp (pickandsDriftGridMax α S m hw.choose_spec.choose_spec.choose ω) ∂hw.choose
        else 1
      else 0 := by rfl

private lemma integrable_exp_pickandsDriftSup_local {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α S : ℝ} (hα0 : 0 < α) (hS : 0 ≤ S) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    Integrable (fun ω ↦ exp (pickandsDriftSup α B S ω)) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases hS.eq_or_lt with rfl | hS_pos
  · exact (integrable_const (1 : ℝ)).congr
      ((hB.eval_zero_ae_eq_zero (by linarith : (0 : ℝ) < α / 2)).mono fun ω hω0 ↦ by
        simp [pickandsDriftSup_apply, hω0, Real.zero_rpow hα0.ne'])
  · set X : ℝ → Ω → ℝ := fun t ω ↦ Real.sqrt 2 * B t.toNNReal ω
    have hX_gp : IsGaussianProcess X P :=
      hB.isGaussianProcess.of_isGaussianProcess fun t ↦
        ⟨{t.toNNReal}, Real.sqrt 2 • ContinuousLinearMap.proj ⟨_, Finset.mem_singleton_self _⟩,
          fun _ ↦ by simp [X]⟩
    have hX_int := integrable_exp_sSup_gaussian hX_gp hS_pos zero_lt_two hα0
      (fun t _ ↦ by
        change ∫ ω, Real.sqrt 2 * B t.toNNReal ω ∂P = 0
        rw [integral_const_mul, hB.integral_eval, mul_zero])
      (hB.ae_continuous.mono fun _ hω ↦
        (continuous_const.mul (hω.comp continuous_real_toNNReal)).continuousOn)
      (fun s hs t ht ↦ by
        rw [show (fun ω ↦ (X s ω - X t ω) ^ 2) =
              fun ω ↦ 2 * (B s.toNNReal ω - B t.toNNReal ω) ^ 2 from funext fun _ ↦ by
                dsimp [X]; rw [← mul_sub, mul_pow, Real.sq_sqrt zero_le_two],
          integral_const_mul, hB.integral_sub_sq (by linarith) t.toNNReal s.toNNReal,
          Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1, show 2 * (α / 2) = α by ring,
          abs_sub_comm]) 1
    have hmeas : AEMeasurable (fun ω ↦ exp (pickandsDriftSup α B S ω)) P :=
      Real.continuous_exp.measurable.comp_aemeasurable <|
        (AEMeasurable.iSup (f := fun (m : ℕ) ω ↦ pickandsDriftGridMax α S m B ω) fun m ↦
          aemeasurable_univ_sup' Finset.univ_nonempty fun j ↦
            ((hB.aemeasurable _).const_mul _).sub aemeasurable_const).congr
          (hB.ae_continuous.mono fun ω hω ↦ by
            rw [pickandsDriftSup_apply]
            exact (sSup_image_Icc_eq_iSup_dyadicGridPoint hS ((continuous_const.mul
              (hω.comp continuous_real_toNNReal)).sub
              (Real.continuous_rpow_const hα0.le)).continuousOn).symm)
    refine hX_int.mono' hmeas.aestronglyMeasurable (hB.ae_continuous.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, one_mul, pickandsDriftSup_apply]
    refine exp_le_exp.mpr (csSup_le ((nonempty_Icc.mpr hS).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_)
    have hbdd : BddAbove ((fun s : ℝ ↦ X s ω) '' Icc 0 S) := (isCompact_Icc.image_of_continuousOn
      (continuous_const.mul (hω.comp continuous_real_toNNReal)).continuousOn).bddAbove
    have hle_sup : X t ω ≤ sSup ((fun s : ℝ ↦ X s ω) '' Icc 0 S) := le_csSup hbdd ⟨t, ht, rfl⟩
    dsimp [X] at hle_sup; linarith [Real.rpow_nonneg ht.1 α]

/-- Almost surely, the level-`m` dyadic grid maximum of the drifted fractional Brownian motion is
bounded above by the full-interval supremum `pickandsDriftSup α B S`. -/
theorem pickandsDriftGridMax_le_pickandsDriftSup_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α S : ℝ} (hα0 : 0 < α) (hS : 0 ≤ S) (m : ℕ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    ∀ᵐ ω ∂P, pickandsDriftGridMax α S m B ω ≤ pickandsDriftSup α B S ω :=
  hB.ae_continuous.mono fun ω hω ↦ by
    rw [pickandsDriftGridMax_apply, pickandsDriftSup_apply]
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) (Icc 0 S) :=
      ((continuous_const.mul (hω.comp continuous_real_toNNReal)).sub
        (Real.continuous_rpow_const hα0.le)).continuousOn
    exact Finset.sup'_le _ _ fun j _ ↦
      le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
        ⟨dyadicGridPoint 0 S m j, dyadicGridPoint_mem_Icc hS m j, rfl⟩

private lemma integrable_exp_pickandsDriftGridMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α S : ℝ} (hα0 : 0 < α) (hS : 0 ≤ S) (m : ℕ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    Integrable (fun ω ↦ exp (pickandsDriftGridMax α S m B ω)) P :=
  (integrable_exp_pickandsDriftSup_local hα0 hS hB).mono'
    (Real.continuous_exp.measurable.comp_aemeasurable
      (aemeasurable_univ_sup' Finset.univ_nonempty fun j ↦
        ((hB.aemeasurable _).const_mul _).sub aemeasurable_const)).aestronglyMeasurable
    ((pickandsDriftGridMax_le_pickandsDriftSup_ae hα0 hS m hB).mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr hω)

/-- **Law independence of `pickandsConstWindowGrid`**: for any probability space `(Ω, P)` and any
fractional Brownian motion `B` of Hurst index `α / 2` (`0 < α ≤ 2`),
`pickandsConstWindowGrid α S m = ∫ ω, exp (pickandsDriftGridMax α S m B ω) ∂P`. -/
theorem pickandsConstWindowGrid_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α S : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hS : 0 ≤ S) (m : ℕ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    pickandsConstWindowGrid α S m = ∫ ω, exp (pickandsDriftGridMax α S m B ω) ∂P := by
  rw [pickandsConstWindowGrid_def]; simp only [hα0, hα2, and_self, ↓reduceDIte, hS, ↓reduceIte]
  set hw := exists_continuous_isFractionalBrownianMotion (H := α / 2) (by linarith) (by linarith)
  set P₀ := hw.choose
  set B₀ := hw.choose_spec.choose_spec.choose
  have hB₀ := hw.choose_spec.choose_spec.choose_spec.1
  let t : Fin (2 ^ m + 1) → ℝ := dyadicGridPoint 0 S m
  have hU_gp : IsGaussianProcess (fun j ω ↦ B₀ (t j).toNNReal ω) P₀ :=
    hB₀.isGaussianProcess.comp_right (fun j ↦ (t j).toNNReal)
  have hV_gp : IsGaussianProcess (fun j ω ↦ B (t j).toNNReal ω) P :=
    hB.isGaussianProcess.comp_right (fun j ↦ (t j).toNNReal)
  have hmap := map_eq_of_isGaussianProcess_finite hU_gp hV_gp
    (fun j ↦ by rw [hB₀.integral_eval, hB.integral_eval])
    (fun i j ↦ by rw [hB₀.covariance_eval, hB.covariance_eval])
  let Φ : (Fin (2 ^ m + 1) → ℝ) → ℝ := fun x ↦
    exp (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.sqrt 2 * x j - (t j) ^ α))
  have hΦ_cont : Continuous Φ := Real.continuous_exp.comp
    (continuous_finset_sup' Finset.univ_nonempty fun j _ ↦
      (continuous_const.mul (continuous_apply j)).sub continuous_const)
  have h1 := integral_map (hasGaussianLaw_eval_finite hU_gp).aemeasurable
    hΦ_cont.aestronglyMeasurable
  have h2 := integral_map (hasGaussianLaw_eval_finite hV_gp).aemeasurable
    hΦ_cont.aestronglyMeasurable
  rw [hmap] at h1; exact h1.symm.trans h2

/-- **Two-sided tail-integral representation of `pickandsConstWindowGrid`**: for any fractional
Brownian motion `B` of Hurst index `α / 2` (`0 < α ≤ 2`) and `0 ≤ S`,
`pickandsConstWindowGrid α S m =`
`∫ w : ℝ, exp w * P.real {ω | w ≤ pickandsDriftGridMax α S m B ω}`. -/
theorem pickandsConstWindowGrid_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α S : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hS : 0 ≤ S) (m : ℕ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P) :
    pickandsConstWindowGrid α S m =
      ∫ w : ℝ, exp w * P.real {ω | w ≤ pickandsDriftGridMax α S m B ω} := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  set M : Ω → ℝ := pickandsDriftGridMax α S m B
  have hM_nn : 0 ≤ᵐ[P] M :=
    (hB.eval_zero_ae_eq_zero (by linarith : (0 : ℝ) < α / 2)).mono fun ω hω0 ↦ by
      have h0 := Finset.le_sup' (f := fun j : Fin (2 ^ m + 1) ↦
        Real.sqrt 2 * B (dyadicGridPoint 0 S m j).toNNReal ω - (dyadicGridPoint 0 S m j) ^ α)
        (Finset.mem_univ ⟨0, Nat.succ_pos _⟩)
      rw [dyadicGridPoint_zero, Real.toNNReal_zero, hω0, Real.zero_rpow hα0.ne', mul_zero,
        sub_zero] at h0
      exact h0
  have hM_int := integrable_exp_pickandsDriftGridMax hα0 hS m hB
  have hM_meas : AEMeasurable M P := aemeasurable_univ_sup' Finset.univ_nonempty fun j ↦
    ((hB.aemeasurable _).const_mul _).sub aemeasurable_const
  have hsub_int : Integrable (fun ω ↦ exp (M ω) - 1) P := hM_int.sub (integrable_const 1)
  have hsub_nn : 0 ≤ᵐ[P] fun ω ↦ exp (M ω) - 1 :=
    hM_nn.mono fun _ h ↦ sub_nonneg.mpr (one_le_exp h)
  have hlint := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul P hM_nn hM_meas
    (g := exp) (fun t _ ↦ Real.continuous_exp.intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (exp_pos _).le)
  have htail_nn (w : ℝ) : 0 ≤ exp w * P.real {ω | w ≤ M ω} :=
    mul_nonneg (exp_pos _).le measureReal_nonneg
  rw [show ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..M ω, exp t) ∂P =
        ENNReal.ofReal (∫ ω, (exp (M ω) - 1) ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn]
      exact lintegral_congr_ae (hM_nn.mono fun _ _ ↦ by dsimp only; rw [integral_exp, exp_zero]),
    show ∫⁻ t in Ioi (0 : ℝ), P {a | t ≤ M a} * ENNReal.ofReal (exp t) =
        ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (exp w * P.real {ω | w ≤ M ω}) from
      setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        rw [ENNReal.ofReal_mul (exp_pos w).le, mul_comm, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top P _)]] at hlint
  have htail_int : IntegrableOn (fun w : ℝ ↦ exp w * P.real {ω | w ≤ M ω}) (Ioi 0) volume :=
    ⟨(Real.continuous_exp.measurable.mul (Antitone.measurable
      fun _ _ h ↦ measureReal_mono fun _ hω ↦ h.trans hω)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall htail_nn), ← hlint]
      exact ENNReal.ofReal_lt_top⟩
  have heq_sub : ∫ ω, (exp (M ω) - 1) ∂P = ∫ w in Ioi (0 : ℝ), exp w * P.real {ω | w ≤ M ω} :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hsub_nn) (integral_nonneg htail_nn)).mp
      (hlint.trans (ofReal_integral_eq_lintegral_ofReal htail_int (.of_forall htail_nn)).symm)
  have h_eq : ∫ ω, exp (M ω) ∂P = 1 + ∫ w in Ioi (0 : ℝ), exp w * P.real {ω | w ≤ M ω} := by
    rw [integral_sub hM_int (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, mul_one] at heq_sub; linarith
  have hle_one (w : ℝ) (hw : w ≤ 0) : P.real {ω | w ≤ M ω} = 1 := by
    rw [measureReal_congr (t := Set.univ) (hM_nn.mono fun _ hω ↦
      ⟨fun _ ↦ trivial, fun _ ↦ hw.trans hω⟩), probReal_univ]
  rw [pickandsConstWindowGrid_eq_integral hα0 hα2 hS m hB, h_eq,
    ← (show ∫ w in Iic (0 : ℝ), exp w * P.real {ω | w ≤ M ω} = 1 by
      rw [setIntegral_congr_fun measurableSet_Iic fun w hw ↦ by rw [hle_one w hw, mul_one],
        integral_exp_Iic_zero]),
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_exp_Iic 0).congr_fun (fun w hw ↦ by rw [hle_one w hw, mul_one])
        measurableSet_Iic) htail_int, Iic_union_Ioi, setIntegral_univ]

/-- The level-`m` discrete Pickands window functional is bounded above by the continuous
Pickands window functional: `pickandsConstWindowGrid α S m ≤ pickandsConstWindow α S`. -/
theorem pickandsConstWindowGrid_le {α S : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hS : 0 ≤ S) (m : ℕ) :
    pickandsConstWindowGrid α S m ≤ pickandsConstWindow α S := by
  obtain ⟨P, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  rw [pickandsConstWindowGrid_eq_integral hα0 hα2 hS m hB,
    pickandsConstWindow_eq_integral hα0 hα2 hS hB]
  exact integral_mono_ae (integrable_exp_pickandsDriftGridMax hα0 hS m hB)
    (integrable_exp_pickandsDriftSup_local hα0 hS hB)
    ((pickandsDriftGridMax_le_pickandsDriftSup_ae hα0 hS m hB).mono fun _ h ↦ exp_le_exp.mpr h)

/-- **Dyadic approximation of `pickandsConstWindow`**: as `m → ∞`, the level-`m` discrete Pickands
window functional converges to `pickandsConstWindow α S`. -/
theorem tendsto_pickandsConstWindowGrid {α S : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hS : 0 ≤ S) :
    Tendsto (pickandsConstWindowGrid α S) atTop (𝓝 (pickandsConstWindow α S)) := by
  obtain ⟨P, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  rw [show pickandsConstWindowGrid α S = fun m ↦ ∫ ω, exp (pickandsDriftGridMax α S m B ω) ∂P from
      funext fun m ↦ pickandsConstWindowGrid_eq_integral hα0 hα2 hS m hB,
    pickandsConstWindow_eq_integral hα0 hα2 hS hB]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ exp (pickandsDriftSup α B S ω))
    (fun m ↦ (integrable_exp_pickandsDriftGridMax hα0 hS m hB).aestronglyMeasurable)
    (integrable_exp_pickandsDriftSup_local hα0 hS hB)
    (fun m ↦ (pickandsDriftGridMax_le_pickandsDriftSup_ae hα0 hS m hB).mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr hω)
    (hB.ae_continuous.mono fun ω hω ↦ ?_)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) (Icc 0 S) :=
    ((continuous_const.mul (hω.comp continuous_real_toNNReal)).sub
      (Real.continuous_rpow_const hα0.le)).continuousOn
  have hmono : Monotone (fun m : ℕ ↦ pickandsDriftGridMax α S m B ω) :=
    dyadicGridPoint_mono_sup (fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α)
  have hbdd : BddAbove (range fun m : ℕ ↦ pickandsDriftGridMax α S m B ω) :=
    ⟨pickandsDriftSup α B S ω, by
      rintro _ ⟨m, rfl⟩; rw [pickandsDriftSup_apply]
      exact Finset.sup'_le _ _ fun j _ ↦
        le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
          ⟨dyadicGridPoint 0 S m j, dyadicGridPoint_mem_Icc hS m j, rfl⟩⟩
  refine (Real.continuous_exp.tendsto _).comp ?_
  rw [pickandsDriftSup_apply, sSup_image_Icc_eq_iSup_dyadicGridPoint hS hcont]
  exact tendsto_atTop_ciSup hmono hbdd

end DiscretePickandsWindow

/-! ### Standard-Gaussian conditioning and finite-dimensional Portmanteau coupling -/

section ConditioningAndCoupling

/-- **Pickands conditioning change of variables**: for a standard Gaussian random variable `X`
independent of `Z`, a measurable event `E`, and any threshold `u > 0`, substituting
`y = u - w / u` into the conditioning integral over `X` yields
`P((X, Z) ∈ E) = (φ(u) / u) * ∫ w, exp (w - w ^ 2 / (2 u ^ 2)) * P((u - w / u, Z) ∈ E)`. -/
theorem measureReal_indep_gaussian_change_var {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Z : Ω → β}
    (hX : HasLaw X (gaussianReal 0 1) P) (hZ : AEMeasurable Z P) (hInd : IndepFun X Z P)
    {E : Set (ℝ × β)} (hE : MeasurableSet E) {u : ℝ} (hu : 0 < u) :
    P.real {ω | (X ω, Z ω) ∈ E} =
      (gaussianPDFReal 0 1 u / u) *
        ∫ w : ℝ, exp (w - w ^ 2 / (2 * u ^ 2)) * P.real {ω | (u - w / u, Z ω) ∈ E} := by
  have hmap_prod : P.map (fun ω ↦ (X ω, Z ω)) = (gaussianReal 0 1).prod (P.map Z) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ).mp hInd, hX.map_eq]
  have hslice (y : ℝ) : MeasurableSet (Prod.mk y ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hmeas_eq : P {ω | (X ω, Z ω) ∈ E} =
      ∫⁻ y, ENNReal.ofReal (P.real {ω | (y, Z ω) ∈ E}) ∂(gaussianReal 0 1) := by
    calc P {ω | (X ω, Z ω) ∈ E}
        = (P.map (fun ω ↦ (X ω, Z ω))) E :=
            (Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hZ) hE).symm
      _ = ∫⁻ y, (P.map Z) (Prod.mk y ⁻¹' E) ∂(gaussianReal 0 1) := by
            rw [hmap_prod, Measure.prod_apply hE]
      _ = ∫⁻ y, ENNReal.ofReal (P.real {ω | (y, Z ω) ∈ E}) ∂(gaussianReal 0 1) :=
            lintegral_congr fun y ↦ by
              rw [Measure.map_apply_of_aemeasurable hZ (hslice y), Measure.real,
                ENNReal.ofReal_toReal (measure_ne_top P _)]; rfl
  have hphi_meas : Measurable (fun y : ℝ ↦ P.real {ω | (y, Z ω) ∈ E}) := by
    rw [show (fun y : ℝ ↦ P.real {ω | (y, Z ω) ∈ E}) =
        fun y ↦ ((P.map Z) (Prod.mk y ⁻¹' E)).toReal from funext fun y ↦ by
      rw [Measure.map_apply_of_aemeasurable hZ (hslice y)]; rfl]
    exact (measurable_measure_prodMk_left hE).ennreal_toReal
  have hphi_int : Integrable (fun y : ℝ ↦ P.real {ω | (y, Z ω) ∈ E}) (gaussianReal 0 1) :=
    Integrable.of_bound hphi_meas.aestronglyMeasurable 1 (.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact probReal_le_one_local _)
  have hint_y : P.real {ω | (X ω, Z ω) ∈ E} =
      ∫ y : ℝ, gaussianPDFReal 0 1 y * P.real {ω | (y, Z ω) ∈ E} := by
    rw [Measure.real, hmeas_eq,
      ← ofReal_integral_eq_lintegral_ofReal hphi_int (.of_forall fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
      integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl
  let F : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 1 y * P.real {ω | (y, Z ω) ∈ E}
  have hsub : ∫ w : ℝ, F (u - w / u) = u * ∫ y : ℝ, F y := by
    rw [show (fun w : ℝ ↦ F (u - w / u)) = fun w ↦ F ((-u⁻¹) * w + u) from funext fun _ ↦ by
        congr 1; ring,
      Measure.integral_comp_mul_left (fun y ↦ F (y + u)) (-u⁻¹), integral_add_right_eq_self F u]
    simp only [smul_eq_mul, inv_neg, inv_inv, abs_neg, abs_of_pos hu]
  have hpdf (w : ℝ) : gaussianPDFReal 0 1 (u - w / u) =
      gaussianPDFReal 0 1 u * exp (w - w ^ 2 / (2 * u ^ 2)) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hu.ne']; ring
  have hF_rw : ∫ w : ℝ, F (u - w / u) =
      gaussianPDFReal 0 1 u *
        ∫ w : ℝ, exp (w - w ^ 2 / (2 * u ^ 2)) * P.real {ω | (u - w / u, Z ω) ∈ E} := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w ↦ by dsimp only [F]; rw [hpdf w]; ring)
  rw [hint_y, show ∫ y : ℝ, F y = u⁻¹ * ∫ w : ℝ, F (u - w / u) by
    rw [hsub, inv_mul_cancel_left₀ hu.ne'], hF_rw]; ring

private lemma isGaussianProcess_pi_stdGaussian (N : ℕ) :
    IsGaussianProcess (fun (j : Fin N) (g : Fin N → ℝ) ↦ g j)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  set γ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hlaw (j : Fin N) : HasGaussianLaw (fun g : Fin N → ℝ ↦ g j) γ := by
    refine ⟨(measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) j).aemeasurable, ?_⟩
    rw [(measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) j).map_eq]; infer_instance
  exact ⟨fun s ↦ ((iIndepFun_pi fun _ ↦ aemeasurable_id).hasGaussianLaw hlaw).map_fun
    (ContinuousLinearMap.pi fun i : s ↦ ContinuousLinearMap.proj i.val)⟩

private lemma isGaussianProcess_mulVec_pi_stdGaussian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsGaussianProcess (fun (j : Fin N) (g : Fin N → ℝ) ↦ (A *ᵥ g) j)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  refine (isGaussianProcess_pi_stdGaussian N).of_isGaussianProcess fun j ↦ ?_
  let L : (↥(Finset.univ : Finset (Fin N)) → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin N, A j k • ContinuousLinearMap.proj ⟨k, Finset.mem_univ k⟩
  refine ⟨Finset.univ, L, fun g ↦ ?_⟩
  simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]; rfl

private lemma integral_mulVec_pi_stdGaussian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    ∫ g, (A *ᵥ g) j ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) = 0 := by
  set γ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hint (k : Fin N) : Integrable (fun g : Fin N → ℝ ↦ g k) γ :=
    ((isGaussianProcess_pi_stdGaussian N).hasGaussianLaw_eval k).integrable
  have heval (k : Fin N) : ∫ g, g k ∂γ = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) k
    have h1 := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact aestronglyMeasurable_id)
    rw [hmp.map_eq] at h1; simpa using h1.symm
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum _ fun k _ ↦ (hint k).const_mul (A j k)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, heval k, mul_zero]

private lemma covariance_mulVec_pi_stdGaussian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    cov[fun g ↦ (A *ᵥ g) i, fun g ↦ (A *ᵥ g) j;
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 1] = (A * Aᵀ) i j := by
  set γ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hmp_lp (k : Fin N) : MemLp (fun g : Fin N → ℝ ↦ g k) 2 γ :=
    ((isGaussianProcess_pi_stdGaussian N).hasGaussianLaw_eval k).memLp_two
  have hind : iIndepFun (fun (k : Fin N) (g : Fin N → ℝ) ↦ g k) γ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  simp only [Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (fun k ↦ (hmp_lp k).const_mul _)
    (fun l ↦ (hmp_lp l).const_mul _), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hmp_lp k).aemeasurable]
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) k
    have hvar : Var[fun g : Fin N → ℝ ↦ g k; γ] = 1 := by
      have h1 := variance_map (μ := γ) (Y := Function.eval k) (X := id)
        aemeasurable_id hmp.aemeasurable
      change Var[id ∘ Function.eval k; γ] = 1
      rw [← h1, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    rw [hvar, mul_one, Matrix.transpose_apply]
  · intro l _ hlk
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind.indepFun hlk.symm).covariance_eq_zero (hmp_lp k) (hmp_lp l), mul_zero, mul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma posSemidef_covMatrix {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin N → Ω → ℝ} (hX : IsGaussianProcess X P) :
    (Matrix.of fun i j : Fin N ↦ cov[X i, X j; P]).PosSemidef := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, covariance_comm], fun x ↦ ?_⟩
  have hlp (i : Fin N) : MemLp (fun ω ↦ x i * X i ω) 2 P :=
    ((hX.hasGaussianLaw_eval i).memLp_two).const_mul (x i)
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin N, x i * X i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hlp i
  have hcov_eq : star x ⬝ᵥ (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ x =
      Var[fun ω ↦ ∑ i : Fin N, x i * X i ω; P] := by
    rw [← covariance_self hsum_lp.aemeasurable,
      covariance_fun_sum_fun_sum (fun i ↦ hlp i) (fun j ↦ hlp j)]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]; ring
  rw [hcov_eq]; exact variance_nonneg _ _

private lemma portmanteau_ge_lower_bound {G : Type*} [MeasurableSpace G] {γ : Measure G}
    [IsProbabilityMeasure γ] {φ : ℝ → G → ℝ} {φ₀ : G → ℝ}
    (hφ_meas : ∀ u, Measurable (φ u)) (hφ₀_meas : Measurable φ₀)
    (hlim : ∀ g, Tendsto (fun u ↦ φ u g) atTop (𝓝 (φ₀ g))) (y : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u : ℝ in atTop, γ.real {g | y < φ₀ g} - η ≤ γ.real {g | y ≤ φ u g} := by
  let H : ℝ → G → ℝ := fun u ↦ {g' | y < φ₀ g' ∧ y ≤ φ u g'}.indicator (1 : G → ℝ)
  have hA₀ : MeasurableSet {g' | y < φ₀ g'} := measurableSet_lt measurable_const hφ₀_meas
  have hAu (u : ℝ) : MeasurableSet {g' | y ≤ φ u g'} :=
    measurableSet_le measurable_const (hφ_meas u)
  have hH_meas (u : ℝ) : Measurable (H u) := measurable_const.indicator (hA₀.inter (hAu u))
  have htend : Tendsto (fun u ↦ ∫ g, H u g ∂γ) atTop
      (𝓝 (∫ g, ({g' | y < φ₀ g'}.indicator (1 : G → ℝ)) g ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (.of_forall fun u ↦ (hH_meas u).aestronglyMeasurable)
      (.of_forall fun u ↦ .of_forall fun g ↦ by
        dsimp only [H]; by_cases h : y < φ₀ g ∧ y ≤ φ u g <;> simp [h])
      (integrable_const 1) (.of_forall fun g ↦ ?_)
    by_cases hg : y < φ₀ g
    · exact tendsto_const_nhds.congr'
        ((hlim g).eventually (lt_mem_nhds hg) |>.mono fun u hu ↦ by simp [H, hg, hu.le])
    · exact tendsto_const_nhds.congr' (.of_forall fun _ ↦ by simp [H, hg])
  rw [integral_indicator_one hA₀] at htend
  filter_upwards [htend.eventually (lt_mem_nhds (sub_lt_self _ hη))] with u hu
  refine hu.le.trans ?_
  rw [← integral_indicator_one (hAu u)]
  refine integral_mono
    (Integrable.of_bound (hH_meas u).aestronglyMeasurable 1 (.of_forall fun g ↦ by
      dsimp only [H]; by_cases h : y < φ₀ g ∧ y ≤ φ u g <;> simp [h]))
    (Integrable.of_bound (measurable_const.indicator (hAu u)).aestronglyMeasurable 1
      (.of_forall fun g ↦ by by_cases h : y ≤ φ u g <;> simp [h]))
    fun g ↦ by
      dsimp only [H]; by_cases h1 : y < φ₀ g <;> by_cases h2 : y ≤ φ u g <;> simp [h1, h2]

private lemma portmanteau_ge_upper_bound {G : Type*} [MeasurableSpace G] {γ : Measure G}
    [IsProbabilityMeasure γ] {φ : ℝ → G → ℝ} {φ₀ : G → ℝ}
    (hφ_meas : ∀ u, Measurable (φ u)) (hφ₀_meas : Measurable φ₀)
    (hlim : ∀ g, Tendsto (fun u ↦ φ u g) atTop (𝓝 (φ₀ g))) (y : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u : ℝ in atTop, γ.real {g | y ≤ φ u g} ≤ γ.real {g | y ≤ φ₀ g} + η := by
  let K : ℝ → G → ℝ := fun u ↦ {g' | φ₀ g' < y ∧ y ≤ φ u g'}.indicator (1 : G → ℝ)
  have hA₀ : MeasurableSet {g' | y ≤ φ₀ g'} := measurableSet_le measurable_const hφ₀_meas
  have hAu (u : ℝ) : MeasurableSet {g' | y ≤ φ u g'} :=
    measurableSet_le measurable_const (hφ_meas u)
  have hK_meas (u : ℝ) : Measurable (K u) :=
    measurable_const.indicator ((measurableSet_lt hφ₀_meas measurable_const).inter (hAu u))
  have htend : Tendsto (fun u ↦ ∫ g, K u g ∂γ) atTop (𝓝 0) := by
    rw [← integral_zero G ℝ (μ := γ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (.of_forall fun u ↦ (hK_meas u).aestronglyMeasurable)
      (.of_forall fun u ↦ .of_forall fun g ↦ by
        dsimp only [K]; by_cases h : φ₀ g < y ∧ y ≤ φ u g <;> simp [h])
      (integrable_const 1) (.of_forall fun g ↦ ?_)
    by_cases hg : φ₀ g < y
    · exact tendsto_const_nhds.congr'
        ((hlim g).eventually (gt_mem_nhds hg) |>.mono fun u hu ↦ by simp [K, not_le.mpr hu])
    · exact tendsto_const_nhds.congr' (.of_forall fun _ ↦ by simp [K, hg])
  filter_upwards [htend.eventually (gt_mem_nhds hη)] with u hu
  have hint_u : Integrable ({g' | y ≤ φ u g'}.indicator (1 : G → ℝ)) γ :=
    Integrable.of_bound (measurable_const.indicator (hAu u)).aestronglyMeasurable 1
      (.of_forall fun g ↦ by by_cases h : y ≤ φ u g <;> simp [h])
  have hint_0 : Integrable ({g' | y ≤ φ₀ g'}.indicator (1 : G → ℝ)) γ :=
    Integrable.of_bound (measurable_const.indicator hA₀).aestronglyMeasurable 1
      (.of_forall fun g ↦ by by_cases h : y ≤ φ₀ g <;> simp [h])
  have hint_K : Integrable (K u) γ :=
    Integrable.of_bound (hK_meas u).aestronglyMeasurable 1 (.of_forall fun g ↦ by
      dsimp only [K]; by_cases h : φ₀ g < y ∧ y ≤ φ u g <;> simp [h])
  have hle : γ.real {g | y ≤ φ u g} ≤ γ.real {g | y ≤ φ₀ g} + ∫ g, K u g ∂γ := by
    rw [← integral_indicator_one (hAu u), ← integral_indicator_one hA₀,
      ← integral_add hint_0 hint_K]
    refine integral_mono hint_u (hint_0.add hint_K) fun g ↦ ?_
    dsimp only [K]; by_cases h0 : y ≤ φ₀ g
    · by_cases hpu : y ≤ φ u g <;> simp [h0, hpu, not_lt.mpr h0]
    · by_cases hpu : y ≤ φ u g <;> simp [h0, not_le.mp h0, hpu]
  linarith

/-- **Portmanteau tail bounds for converging finite-dimensional centered Gaussian maxima**:
if `(X u)` is a family of centered Gaussian processes indexed by `Fin N` (`NeZero N`) on `(Ω, P)`
and `V` is a centered Gaussian process indexed by `Fin N` on `(ΩB, PB)` whose covariance matrices
converge entrywise as `u → ∞`, and if deterministic drifts `d u j → d₀ j` as `u → ∞`, then for
every threshold `y : ℝ` and every `η > 0`, eventually as `u → ∞`,
`PB.real {ω | y < max_j (V j ω + d₀ j)} - η ≤ P.real {ω | y ≤ max_j (X u j ω + d u j)}` and
`P.real {ω | y ≤ max_j (X u j ω + d u j)} ≤ PB.real {ω | y ≤ max_j (V j ω + d₀ j)} + η`. -/
theorem gaussian_max_drift_portmanteau {Ω ΩB : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩB]
    {P : Measure Ω} {PB : Measure ΩB} {N : ℕ} [NeZero N]
    {X : ℝ → Fin N → Ω → ℝ} {V : Fin N → ΩB → ℝ}
    {d : ℝ → Fin N → ℝ} {d₀ : Fin N → ℝ}
    (hX_gp : ∀ u, IsGaussianProcess (X u) P) (hX_mean : ∀ u j, ∫ ω, X u j ω ∂P = 0)
    (hV_gp : IsGaussianProcess V PB) (hV_mean : ∀ j, ∫ ω, V j ω ∂PB = 0)
    (hcov : ∀ i j, Tendsto (fun u ↦ cov[X u i, X u j; P]) atTop (𝓝 cov[V i, V j; PB]))
    (hd : ∀ j, Tendsto (fun u ↦ d u j) atTop (𝓝 (d₀ j)))
    (y : ℝ) {η : ℝ} (hη : 0 < η) :
    (∀ᶠ u : ℝ in atTop,
      PB.real {ω | y < Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j ω + d₀ j)} - η ≤
        P.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X u j ω + d u j)}) ∧
    (∀ᶠ u : ℝ in atTop,
      P.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X u j ω + d u j)} ≤
        PB.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j ω + d₀ j)} + η) := by
  let Su (u : ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ cov[X u i, X u j; P]
  let S₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ cov[V i, V j; PB]
  have hSu_psd (u : ℝ) : (Su u).PosSemidef := posSemidef_covMatrix (hX_gp u)
  have hS₀_psd : S₀.PosSemidef := posSemidef_covMatrix hV_gp
  have hS_lim : Tendsto Su atTop (𝓝 S₀) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hcov i j
  have hA_lim : Tendsto (fun u ↦ CFC.sqrt (Su u)) atTop (𝓝 (CFC.sqrt S₀)) := by
    simpa using tendsto_cfc_sqrt_of_posSemidef (.of_forall hSu_psd) hS_lim
  let γ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let φ (u : ℝ) (g : Fin N → ℝ) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (CFC.sqrt (Su u) *ᵥ g) j + d u j
  let φ₀ (g : Fin N → ℝ) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (CFC.sqrt S₀ *ᵥ g) j + d₀ j
  have hmap_u (u : ℝ) :
      P.map (fun ω j ↦ X u j ω) = γ.map (fun g j ↦ (CFC.sqrt (Su u) *ᵥ g) j) :=
    map_eq_of_isGaussianProcess_finite (hX_gp u) (isGaussianProcess_mulVec_pi_stdGaussian _)
      (fun j ↦ by rw [hX_mean u j, integral_mulVec_pi_stdGaussian])
      (fun i j ↦ by
        rw [covariance_mulVec_pi_stdGaussian, (hSu_psd u).sqrt_mul_transpose_sqrt]; rfl)
  have hmap_0 : PB.map (fun ω j ↦ V j ω) = γ.map (fun g j ↦ (CFC.sqrt S₀ *ᵥ g) j) :=
    map_eq_of_isGaussianProcess_finite hV_gp (isGaussianProcess_mulVec_pi_stdGaussian _)
      (fun j ↦ by rw [hV_mean j, integral_mulVec_pi_stdGaussian])
      (fun i j ↦ by rw [covariance_mulVec_pi_stdGaussian, hS₀_psd.sqrt_mul_transpose_sqrt]; rfl)
  have hsup_meas (c : Fin N → ℝ) :
      Measurable (fun x : Fin N → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ x j + c j) :=
    measurable_finset_sup' Finset.univ_nonempty fun j _ ↦
      (continuous_apply j).measurable.add measurable_const
  have hmulVec_meas (A : Matrix (Fin N) (Fin N) ℝ) :
      Measurable (fun g : Fin N → ℝ ↦ fun j : Fin N ↦ (A *ᵥ g) j) :=
    Measurable.of_eval fun j ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (continuous_apply k).measurable
  have hEq (u : ℝ) :
      P.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X u j ω + d u j)} =
        γ.real {g | y ≤ φ u g} :=
    measureReal_preimage_eq_of_map_eq
      (hasGaussianLaw_eval_finite (hX_gp u)).aemeasurable
      (hasGaussianLaw_eval_finite (isGaussianProcess_mulVec_pi_stdGaussian _)).aemeasurable
      (hmap_u u) (measurableSet_le (f := fun _ ↦ y) measurable_const (hsup_meas (d u)))
  have hEq0_le :
      PB.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j ω + d₀ j)} =
        γ.real {g | y ≤ φ₀ g} :=
    measureReal_preimage_eq_of_map_eq (hasGaussianLaw_eval_finite hV_gp).aemeasurable
      (hasGaussianLaw_eval_finite (isGaussianProcess_mulVec_pi_stdGaussian _)).aemeasurable
      hmap_0 (measurableSet_le (f := fun _ ↦ y) measurable_const (hsup_meas d₀))
  have hEq0_lt :
      PB.real {ω | y < Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j ω + d₀ j)} =
        γ.real {g | y < φ₀ g} :=
    measureReal_preimage_eq_of_map_eq (hasGaussianLaw_eval_finite hV_gp).aemeasurable
      (hasGaussianLaw_eval_finite (isGaussianProcess_mulVec_pi_stdGaussian _)).aemeasurable
      hmap_0 (measurableSet_lt (f := fun _ ↦ y) measurable_const (hsup_meas d₀))
  have hφ_meas (u : ℝ) : Measurable (φ u) :=
    (hsup_meas (d u)).comp (hmulVec_meas (CFC.sqrt (Su u)))
  have hφ₀_meas : Measurable φ₀ := (hsup_meas d₀).comp (hmulVec_meas (CFC.sqrt S₀))
  have hφ_lim (g : Fin N → ℝ) : Tendsto (fun u ↦ φ u g) atTop (𝓝 (φ₀ g)) := by
    have hcoord (j : Fin N) :
        Tendsto (fun u ↦ (CFC.sqrt (Su u) *ᵥ g) j + d u j) atTop
          (𝓝 ((CFC.sqrt S₀ *ᵥ g) j + d₀ j)) := by
      have hcont : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ ↦ (A *ᵥ g) j) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ((hcont.tendsto _).comp hA_lim).add (hd j)
    exact ((continuous_finset_sup' Finset.univ_nonempty fun j _ ↦
      continuous_apply j).tendsto _).comp (tendsto_pi_nhds.mpr hcoord)
  exact ⟨(portmanteau_ge_lower_bound hφ_meas hφ₀_meas hφ_lim y hη).mono fun u hu ↦ by
      rw [hEq u, hEq0_lt]; exact hu,
    (portmanteau_ge_upper_bound hφ_meas hφ₀_meas hφ_lim y hη).mono fun u hu ↦ by
      rw [hEq u, hEq0_le]; exact hu⟩

end ConditioningAndCoupling

end ProbabilityTheory

end
