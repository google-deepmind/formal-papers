/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskBanach.Inclusion
public import PaperLib.Analysis.Complex.DiskSpace.DirichletIso
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman

/-!
# Analytic Besov Spaces $B_p(\mathbb{D})$ ($1 < p < \infty$) on the Open Unit Disc

Constructs the diagonal Möbius-invariant analytic Besov spaces `PaperLib.Complex.DiskBesovSpace p`
($1 < p < \infty$) on the open unit disc `Metric.ball (0 : ℂ) 1` consisting of holomorphic functions
(normalized to vanish outside the disc) whose complex derivative lies in the weighted Bergman space
$A_{p-2}^p(\mathbb{D})$, equipped with the exact norm
$\|f\|_{B_p} = |f(0)| + \|f'\|_{A_{p-2}^p}$.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Complex.SatisfiesBesovBound`, `PaperLib.Complex.DiskBesovSpace`,
  `PaperLib.Complex.DiskBesovSpace.mkOfDifferentiableOn`,
  `PaperLib.Complex.DiskBesovSpace.derivWeightedBergman`,
  `PaperLib.Complex.DiskBesovSpace.seminorm`,
  `PaperLib.Complex.DiskBesovSpace.ofZeroDerivWeightedBergman`,
  `PaperLib.Complex.DiskBesovSpace.toWithLpLinearMap`,
  `PaperLib.Complex.DiskBesovSpace.toWithLpEquiv`,
  `PaperLib.Complex.DiskBesovSpace.evalCLM`, `PaperLib.Complex.DiskBesovSpace.derivEvalCLM`,
  `PaperLib.Complex.DiskBesovSpace.taylorCoeffCLM`, `PaperLib.Complex.DiskBesovSpace.monomial`,
  `PaperLib.Complex.DiskBesovSpace.toDiskDirichletTwo`,
  `PaperLib.Complex.DiskBesovSpace.ofDiskDirichletTwo`,
  `PaperLib.Complex.DiskBesovSpace.dirichletEquivTwo`.

## Main results

* `PaperLib.Complex.satisfiesBesovBound_iff`, `PaperLib.Complex.SatisfiesBesovBound.congr`,
  `PaperLib.Complex.SatisfiesBesovBound.add`, `PaperLib.Complex.SatisfiesBesovBound.smul`:
  derivative integrability predicate $f' \in L^p(\mathbb{D}, \mathrm{d}A_{p-2})$.
* `PaperLib.Complex.DiskBesovSpace.norm_derivWeightedBergman_eq_seminorm`,
  `PaperLib.Complex.DiskBesovSpace.instCompleteSpace`,
  `PaperLib.Complex.DiskBesovSpace.norm_eq_add_derivWeightedBergman`,
  `PaperLib.Complex.DiskBesovSpace.norm_eq`:
  Banach space structure, exact seminorm and norm formulas, and isometric identification with
  `WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2))`.
* `PaperLib.Complex.DiskBesovSpace.norm_eval_le`,
  `PaperLib.Complex.DiskBesovSpace.instNontrivial`,
  `PaperLib.Complex.DiskBesovSpace.instIsDiskAnalyticBanachSpace`:
  sharp interior evaluation bound, nontriviality, and analytic Banach space instance.
* `PaperLib.Complex.DiskBesovSpace.exists_mem_diskDirichletTwo`,
  `PaperLib.Complex.DiskBesovSpace.exists_mem_diskBesovTwo`,
  `PaperLib.Complex.DiskBesovSpace.dirichletEquivTwo_apply`:
  canonical topological linear isomorphism $B_2(\mathbb{D}) \simeq_L D^2(\mathbb{D})$.

## References

* Jonathan Arazy, Stephen D. Fisher, and Jaak Peetre, *Möbius invariant function spaces*,
  J. Reine Angew. Math. **363** (1985), 110–145. DOI 10.1515/crll.1985.363.110.
* Kehe Zhu, *Analytic Besov spaces*, J. Math. Anal. Appl. **157** (1991), 318–336.
  DOI 10.1016/0022-247x(91)90091-d.
* Kehe Zhu, *Operator Theory in Function Spaces*, Mathematical Surveys and Monographs, vol. 138,
  American Mathematical Society, 2007. DOI 10.1090/surv/138.
* Fangmei Sun, Fangqin Ye, Liuchang Zhou, *A Cesàro-like operator from Besov spaces to some
  spaces of analytic functions*, arXiv:2305.02717 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### Analytic Besov Derivative Integrability Predicate -/

section BesovBound

/-- Predicate asserting that the complex derivative of `f : ℂ → ℂ` belongs to
`L^p(weightedDiskAreaMeasure (p - 2))`. -/
def SatisfiesBesovBound (p : ℝ) (f : ℂ → ℂ) : Prop :=
  MemLp (deriv f) (ENNReal.ofReal p) (weightedDiskAreaMeasure (p - 2))

/-- Characterization of `PaperLib.Complex.SatisfiesBesovBound`. -/
theorem satisfiesBesovBound_iff (p : ℝ) (f : ℂ → ℂ) :
    SatisfiesBesovBound p f ↔
      MemLp (deriv f) (ENNReal.ofReal p) (weightedDiskAreaMeasure (p - 2)) :=
  Iff.rfl

/-- `PaperLib.Complex.SatisfiesBesovBound` is invariant under agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem SatisfiesBesovBound.congr {p : ℝ} {f g : ℂ → ℂ} (hf : SatisfiesBesovBound p f)
    (h : EqOn f g (ball (0 : ℂ) 1)) : SatisfiesBesovBound p g :=
  hf.ae_eq <| (ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun _ hz ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

/-- `PaperLib.Complex.SatisfiesBesovBound` is closed under addition of holomorphic functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem SatisfiesBesovBound.add {p : ℝ} {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hf : SatisfiesBesovBound p f) (hg : SatisfiesBesovBound p g) :
    SatisfiesBesovBound p (f + g) := by
  refine (MeasureTheory.MemLp.add hf hg).ae_eq ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure (p - 2)] with z hz
  have hf' := hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg' := hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  exact (deriv_add hf' hg').symm

/-- `PaperLib.Complex.SatisfiesBesovBound` is closed under complex scalar multiplication of
holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem SatisfiesBesovBound.smul {p : ℝ} (c : ℂ) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : SatisfiesBesovBound p f) :
    SatisfiesBesovBound p (c • f) := by
  refine (hf.const_smul c).ae_eq ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure (p - 2)] with z hz
  have hf' := hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  change c * deriv f z = deriv (fun w ↦ c * f w) z
  exact (deriv_const_mul c hf').symm

end BesovBound

/-! ### Radial Primitive Calculus on the Open Unit Disc -/

section RadialPrimitives

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_of_nonneg ht.1]
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  calc
    t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := hz'

private lemma hasDerivAt_comp_ofReal_mul {f : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hf : HasDerivAt f (deriv f ((t : ℂ) * z)) ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa using (_root_.Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp := ((hf.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
  have hval : ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv f ((t : ℂ) * z)))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv f ((t : ℂ) * z) := by
    simp
  rw [hval] at hcomp
  exact hcomp

private lemma sub_apply_zero_eq_integral_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_ofReal_mul
      (hf.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv f ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hdf : ContinuousOn (deriv f) (ball (0 : ℂ) 1) :=
      (DifferentiableOn.deriv hf isOpen_ball).continuousOn
    exact continuousOn_const.mul
      (hdf.comp (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ real_mul_mem_ball ht hz)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using hftc.symm

private lemma hasDerivAt_radialPrimitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) (g z) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hz_lt_R : ‖z‖ < R := by dsimp only [R]; linarith
  have hmem_nhds : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_lt_R)
  have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    DifferentiableOn.deriv hg isOpen_ball
  let K : Set ℂ := closedBall (0 : ℂ) R
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hg.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hdg.continuousOn.mono hK_sub)
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * g ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ g ((t : ℂ) * w) + (t : ℂ) * w * deriv g ((t : ℂ) * w)
  have htw_mem : ∀ {w : ℂ} {t : ℝ}, w ∈ ball (0 : ℂ) R → t ∈ Icc (0 : ℝ) 1 →
      (t : ℂ) * w ∈ K := fun {w t} hw ht ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, _root_.Complex.norm_of_nonneg ht.1]
    have hw' : ‖w‖ < R := mem_ball_zero_iff.mp hw
    calc
      t * ‖w‖ ≤ 1 * R := mul_le_mul ht.2 hw'.le (norm_nonneg w) zero_le_one
      _ = R := one_mul R
  have hF_cont : ∀ w ∈ ball (0 : ℂ) 1, ContinuousOn (F w) (Icc (0 : ℝ) 1) := fun w hw ↦
    continuousOn_const.mul (hg.continuousOn.comp
      (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ real_mul_mem_ball ht hw)
  have hF'_cont : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun t ht ↦ real_mul_mem_ball ht hz
    have hc1 : ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      hg.continuousOn.comp
        (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn hmap
    have hc2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z * deriv g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      ((_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn).mul
        (hdg.continuousOn.comp
          (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn hmap)
    exact hc1.add hc2
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (F w) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ((hF_cont w hw).mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) 1 := by
    rw [← uIcc_of_le zero_le_one] at hF_cont
    exact (hF_cont z hz).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (hF'_cont.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      ‖F' w t‖ ≤ max M₁ 0 + max M₂ 0 := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have htwK : (t : ℂ) * w ∈ K := htw_mem hw ht_icc
    have htw_le : ‖(t : ℂ) * w‖ ≤ 1 := by
      have : ‖(t : ℂ) * w‖ ≤ R := mem_closedBall_zero_iff.mp htwK
      linarith
    have h1 : ‖g ((t : ℂ) * w)‖ ≤ max M₁ 0 := (hM₁ _ htwK).trans (le_max_left _ _)
    have h2 : ‖deriv g ((t : ℂ) * w)‖ ≤ max M₂ 0 := (hM₂ _ htwK).trans (le_max_left _ _)
    calc
      ‖F' w t‖ ≤ ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w * deriv g ((t : ℂ) * w)‖ := norm_add_le _ _
      _ = ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w‖ * ‖deriv g ((t : ℂ) * w)‖ := by rw [norm_mul]
      _ ≤ max M₁ 0 + 1 * max M₂ 0 :=
        add_le_add h1 (mul_le_mul htw_le h2 (norm_nonneg _) zero_le_one)
      _ = max M₁ 0 + max M₂ 0 := by rw [one_mul]
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' w t) w := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htwB : (t : ℂ) * w ∈ ball (0 : ℂ) 1 := hK_sub (htw_mem hw (Ioc_subset_Icc_self ht))
    have hgtw : HasDerivAt g (deriv g ((t : ℂ) * w)) ((t : ℂ) * w) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds htwB)).hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (t : ℂ)
    have hcomp : HasDerivAt (fun u : ℂ ↦ g ((t : ℂ) * u)) (deriv g ((t : ℂ) * w) * (t : ℂ)) w :=
      hgtw.comp w hlin
    have hmul : HasDerivAt (fun u : ℂ ↦ u * g ((t : ℂ) * u))
        (1 * g ((t : ℂ) * w) + w * (deriv g ((t : ℂ) * w) * (t : ℂ))) w :=
      (hasDerivAt_id' w).mul hcomp
    convert hmul using 1
    dsimp only [F']
    ring
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hmem_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' z t = g z := by
    have ht_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z)) (F' z t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htzB : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ht hz
      have hcomp := hasDerivAt_comp_ofReal_mul
        (hg.differentiableAt (isOpen_ball.mem_nhds htzB)).hasDerivAt
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z))
          (1 * g ((t : ℂ) * z) + (t : ℂ) * (z * deriv g ((t : ℂ) * z))) t :=
        (_root_.Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
      convert hmul using 1
      dsimp only [F']
      ring
    have hint : IntervalIntegrable (F' z) volume (0 : ℝ) 1 := by
      rw [← uIcc_of_le zero_le_one] at hF'_cont
      exact hF'_cont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt ht_deriv hint
    simpa using hftc
  rwa [hval] at hleib

private lemma deriv_indicator_ball_eq {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact indicator_of_mem hw f

end RadialPrimitives

/-! ### The Diagonal Analytic Besov Space `DiskBesovSpace p` -/

/-- The diagonal Möbius-invariant analytic Besov space $B_p(\mathbb{D})$ ($1 < p < \infty$) of
holomorphic functions on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside
`Metric.ball (0 : ℂ) 1`) whose complex derivative lies in `DiskWeightedBergmanSpace p (p - 2)`,
equipped with the exact norm $\|f\|_{B_p} = |f(0)| + \|f'\|_{A_{p-2}^p}$. -/
structure DiskBesovSpace (p : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Analytic Besov derivative integrability `f' ∈ L^p(dA_{p-2})`. -/
  satisfiesBesovBound' : SatisfiesBesovBound p toFun

namespace DiskBesovSpace

section BasicAPI

variable {p : ℝ}

/-- `FunLike` instance viewing an element of `DiskBesovSpace p` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (DiskBesovSpace p) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem toFun_eq_coe (f : DiskBesovSpace p) : f.toFun = f := rfl

/-- Every element of `DiskBesovSpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_eq_zero_of_notMem (f : DiskBesovSpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Two elements of `DiskBesovSpace p` coincide iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskBesovSpace p} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]

/-- Two elements of `DiskBesovSpace p` coincide if they agree on `Metric.ball (0 : ℂ) 1`. -/
theorem ext_on_ball {f g : DiskBesovSpace p} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g :=
  ext h

/-- Every element of `DiskBesovSpace p` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskBesovSpace p) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `DiskBesovSpace p` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskBesovSpace p) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `DiskBesovSpace p` is analytic at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  f.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)

/-- Every element of `DiskBesovSpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskBesovSpace p) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `DiskBesovSpace p` satisfies `SatisfiesBesovBound p f`. -/
theorem satisfiesBesovBound (f : DiskBesovSpace p) : SatisfiesBesovBound p f :=
  f.satisfiesBesovBound'

/-- Construct an element of `DiskBesovSpace p` from any holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `SatisfiesBesovBound p f` by zero extension outside the disc.
-/
def mkOfDifferentiableOn (p : ℝ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : SatisfiesBesovBound p f) : DiskBesovSpace p where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f
  satisfiesBesovBound' := hb.congr fun _ hz ↦ (indicator_of_mem hz f).symm

@[simp, grind =]
theorem mkOfDifferentiableOn_of_mem (p : ℝ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : SatisfiesBesovBound p f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hb z = f z :=
  indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `DiskBesovSpace.mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_of_notMem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : SatisfiesBesovBound p f)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hb z = 0 :=
  indicator_of_notMem hz f

/-- The complex derivative of `f : DiskBesovSpace p` viewed as an element of the weighted Bergman
space `DiskWeightedBergmanSpace p (p - 2)`. -/
def derivWeightedBergman (f : DiskBesovSpace p) : DiskWeightedBergmanSpace p (p - 2) :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn p (p - 2) (deriv f)
    (f.differentiableOn.deriv isOpen_ball) f.satisfiesBesovBound

@[simp, grind =]
theorem derivWeightedBergman_apply_of_mem (f : DiskBesovSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    f.derivWeightedBergman z = deriv f z :=
  indicator_of_mem hz _

/-- Outside `Metric.ball (0 : ℂ) 1`, `f.derivWeightedBergman` vanishes. -/
@[grind =]
theorem derivWeightedBergman_apply_of_notMem (f : DiskBesovSpace p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    f.derivWeightedBergman z = 0 :=
  indicator_of_notMem hz _

/-- The diagonal analytic Besov seminorm
`(∫ z in ball 0 1, ‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure) ^ (1 / p)`. -/
def seminorm (f : DiskBesovSpace p) : ℝ :=
  (∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure) ^ (1 / p)

/-- Radial fundamental theorem of calculus for `f : DiskBesovSpace p`:
`f z - f 0 = ∫ t in (0 : ℝ)..1, z * f.derivWeightedBergman ((t : ℂ) * z)` on `ball 0 1`. -/
theorem sub_apply_zero_eq_integral (f : DiskBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * f.derivWeightedBergman ((t : ℂ) * z) := by
  rw [sub_apply_zero_eq_integral_radial f.differentiableOn hz]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [f.derivWeightedBergman_apply_of_mem (real_mul_mem_ball ht hz)]

/-- Two elements of `DiskBesovSpace p` with the same value at `0` and the same derivative in
`DiskWeightedBergmanSpace p (p - 2)` are equal. -/
theorem ext_of_eval_zero_derivWeightedBergman {f g : DiskBesovSpace p} (h0 : f 0 = g 0)
    (hd : f.derivWeightedBergman = g.derivWeightedBergman) : f = g := by
  ext z hz
  have hf := f.sub_apply_zero_eq_integral hz
  have hg := g.sub_apply_zero_eq_integral hz
  rw [h0, hd] at hf
  exact sub_left_inj.mp (hf.trans hg.symm)

/-- Construct the unique element of `DiskBesovSpace p` with prescribed value `c` at `0` and
prescribed derivative `g : DiskWeightedBergmanSpace p (p - 2)` via radial integration. -/
def ofZeroDerivWeightedBergman (c : ℂ) (g : DiskWeightedBergmanSpace p (p - 2)) :
    DiskBesovSpace p where
  toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z))
  differentiableOn' := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z))
        (ball (0 : ℂ) 1) := fun z hz ↦
      ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add
        c).differentiableAt.differentiableWithinAt
    exact hdiff.congr fun _ hz ↦ indicator_of_mem hz _
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _
  satisfiesBesovBound' := by
    refine g.memLp.ae_eq ?_
    filter_upwards [ae_mem_ball_weightedDiskAreaMeasure (p - 2)] with z hz
    rw [deriv_indicator_ball_eq hz,
      ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c).deriv]

@[simp, grind =]
theorem ofZeroDerivWeightedBergman_apply_of_mem (c : ℂ) (g : DiskWeightedBergmanSpace p (p - 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofZeroDerivWeightedBergman c g z = c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by
  change (ball (0 : ℂ) 1).indicator (fun w ↦ c + ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) z = _
  exact indicator_of_mem hz _

/-- Value of `ofZeroDerivWeightedBergman c g` at the origin equals `c`. -/
@[grind =]
theorem ofZeroDerivWeightedBergman_apply_zero (c : ℂ) (g : DiskWeightedBergmanSpace p (p - 2)) :
    ofZeroDerivWeightedBergman c g 0 = c := by
  simp [ofZeroDerivWeightedBergman_apply_of_mem c g (mem_ball_self zero_lt_one)]

@[simp, grind =]
theorem derivWeightedBergman_ofZeroDerivWeightedBergman (c : ℂ)
    (g : DiskWeightedBergmanSpace p (p - 2)) :
    (ofZeroDerivWeightedBergman c g).derivWeightedBergman = g := by
  ext z hz
  have hfun : (ofZeroDerivWeightedBergman c g : ℂ → ℂ) =
      (ball (0 : ℂ) 1).indicator (fun w ↦ c + ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) :=
    rfl
  rw [derivWeightedBergman_apply_of_mem _ hz, hfun, deriv_indicator_ball_eq hz,
    ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c).deriv]

/-- Zero element of `DiskBesovSpace p`. -/
instance instZero : Zero (DiskBesovSpace p) where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, by
    rw [satisfiesBesovBound_iff]
    exact MemLp.zero.ae_eq (Eventually.of_forall fun z ↦ by simp)⟩

/-- Pointwise addition on `DiskBesovSpace p`. -/
instance instAdd : Add (DiskBesovSpace p) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    f.satisfiesBesovBound.add f.differentiableOn g.differentiableOn g.satisfiesBesovBound⟩

/-- Pointwise negation on `DiskBesovSpace p`. -/
instance instNeg : Neg (DiskBesovSpace p) where
  neg f := ⟨-f, f.differentiableOn.neg,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    by
      have hneg : -(f : ℂ → ℂ) = (-1 : ℂ) • (f : ℂ → ℂ) := by
        funext z; simp
      rw [hneg]
      exact f.satisfiesBesovBound.smul (-1 : ℂ) f.differentiableOn⟩

/-- Pointwise subtraction on `DiskBesovSpace p`. -/
instance instSub : Sub (DiskBesovSpace p) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    by
      have hsub : (f : ℂ → ℂ) - (g : ℂ → ℂ) = (f : ℂ → ℂ) + (-1 : ℂ) • (g : ℂ → ℂ) := by
        funext z; simp [sub_eq_add_neg]
      rw [hsub]
      exact f.satisfiesBesovBound.add f.differentiableOn
        (g.differentiableOn.const_smul (-1 : ℂ))
        (g.satisfiesBesovBound.smul (-1 : ℂ) g.differentiableOn)⟩

/-- Complex scalar multiplication on `DiskBesovSpace p`. -/
instance instSMulComplex : SMul ℂ (DiskBesovSpace p) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    f.satisfiesBesovBound.smul c f.differentiableOn⟩

/-- Real scalar multiplication on `DiskBesovSpace p`. -/
instance instSMulReal : SMul ℝ (DiskBesovSpace p) where
  smul c f := ⟨c • (f : ℂ → ℂ),
    by simpa [_root_.Complex.real_smul] using f.differentiableOn.const_smul (c : ℂ),
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    by
      have hsm : c • (f : ℂ → ℂ) = (c : ℂ) • (f : ℂ → ℂ) := by
        funext z; exact _root_.Complex.real_smul
      rw [hsm]
      exact f.satisfiesBesovBound.smul (c : ℂ) f.differentiableOn⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskBesovSpace p) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : DiskBesovSpace p) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : DiskBesovSpace p) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : DiskBesovSpace p) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskBesovSpace p) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : DiskBesovSpace p) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by change c • f z = _; rw [_root_.Complex.real_smul]

@[simp, grind =] theorem derivWeightedBergman_zero :
    (0 : DiskBesovSpace p).derivWeightedBergman = 0 := by
  ext z hz
  have h0 : ((0 : DiskBesovSpace p) : ℂ → ℂ) = fun _ ↦ 0 := rfl
  rw [derivWeightedBergman_apply_of_mem _ hz, h0]
  simp

@[simp, grind =] theorem derivWeightedBergman_add (f g : DiskBesovSpace p) :
    (f + g).derivWeightedBergman = f.derivWeightedBergman + g.derivWeightedBergman := by
  ext z hz
  have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [derivWeightedBergman_apply_of_mem _ hz, DiskWeightedBergmanSpace.add_apply,
    derivWeightedBergman_apply_of_mem _ hz, derivWeightedBergman_apply_of_mem _ hz]
  exact deriv_add hf hg

@[simp, grind =] theorem derivWeightedBergman_smul (c : ℂ) (f : DiskBesovSpace p) :
    (c • f).derivWeightedBergman = c • f.derivWeightedBergman := by
  ext z hz
  have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [derivWeightedBergman_apply_of_mem _ hz, DiskWeightedBergmanSpace.smul_apply,
    derivWeightedBergman_apply_of_mem _ hz]
  exact deriv_const_mul c hf

/-- `AddCommGroup` structure on `DiskBesovSpace p`. -/
instance instAddCommGroup : AddCommGroup (DiskBesovSpace p) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `DiskBesovSpace p`. -/
instance instModuleComplex : Module ℂ (DiskBesovSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `DiskBesovSpace p`. -/
instance instModuleReal : Module ℝ (DiskBesovSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → DiskBesovSpace p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskBesovSpace p) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- The canonical `ℂ`-linear map `f ↦ (f 0, f.derivWeightedBergman)` into
`WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2))`. -/
@[expose]
def toWithLpLinearMap (p : ℝ) :
    DiskBesovSpace p →ₗ[ℂ] WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2)) where
  toFun f := WithLp.toLp 1 (f 0, f.derivWeightedBergman)
  map_add' f g := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (derivWeightedBergman_add f g)
  map_smul' c f := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (derivWeightedBergman_smul c f)

/-- `toWithLpLinearMap p` is injective. -/
theorem toWithLpLinearMap_injective (p : ℝ) : Function.Injective (toWithLpLinearMap p) := by
  intro f g hfg
  have hpair := congrArg WithLp.ofLp hfg
  exact ext_of_eval_zero_derivWeightedBergman
    (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

end BasicAPI

local instance instFactOneLe (p : ℝ) [Fact (1 < p)] : Fact (1 ≤ p) :=
  ⟨(Fact.out : 1 < p).le⟩

local instance instFactNegOneLtSubTwo (p : ℝ) [Fact (1 < p)] : Fact (-1 < p - 2) :=
  ⟨by linarith [(Fact.out : 1 < p)]⟩

/-! ### Banach Space Structure and Exact Norm Formula ($1 < p < \infty$) -/

section NormedStructure

variable (p : ℝ) [Fact (1 < p)]

private lemma one_lt_p : 1 < p := Fact.out

private lemma p_pos : 0 < p := by linarith [one_lt_p (p := p)]

/-- `NormedAddCommGroup` structure on `DiskBesovSpace p` induced by the canonical map
`f ↦ (f 0, f.derivWeightedBergman)` into `WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2))`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiskBesovSpace p) :=
  NormedAddCommGroup.induced (DiskBesovSpace p)
    (WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2)))
    (toWithLpLinearMap p).toAddMonoidHom (toWithLpLinearMap_injective p)

/-- Complex `NormedSpace` structure on `DiskBesovSpace p`. -/
instance instNormedSpace : NormedSpace ℂ (DiskBesovSpace p) :=
  NormedSpace.induced ℂ (DiskBesovSpace p)
    (WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2))) (toWithLpLinearMap p)

/-- Real `NormedSpace` structure on `DiskBesovSpace p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (DiskBesovSpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskBesovSpace p)

end NormedStructure

section BanachStructure

variable (p : ℝ) [Fact (1 < p)]

/-- The canonical linear isometric equivalence
`DiskBesovSpace p ≃ₗᵢ[ℂ] WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2))`,
mapping `f` to `(f 0, f.derivWeightedBergman)`. -/
@[expose]
def toWithLpEquiv :
    DiskBesovSpace p ≃ₗᵢ[ℂ] WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2)) where
  toLinearMap := toWithLpLinearMap p
  invFun x := ofZeroDerivWeightedBergman x.fst x.snd
  left_inv f := ext_of_eval_zero_derivWeightedBergman
    (ofZeroDerivWeightedBergman_apply_zero _ _)
    (derivWeightedBergman_ofZeroDerivWeightedBergman _ _)
  right_inv x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (ofZeroDerivWeightedBergman_apply_zero _ _)
      (derivWeightedBergman_ofZeroDerivWeightedBergman _ _)
  norm_map' _ := rfl

/-- `DiskBesovSpace p` ($1 < p < \infty$) is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace (DiskBesovSpace p) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      ((toWithLpEquiv p).isometry.uniformContinuous.comp_cauchySeq hf)
    refine ⟨(toWithLpEquiv p).symm u, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      ((toWithLpEquiv p).symm.continuous.tendsto u).comp hu

end BanachStructure

section NormLemmas

variable {p : ℝ}

@[simp, grind =]
theorem toWithLpEquiv_symm_apply (x : WithLp 1 (ℂ × DiskWeightedBergmanSpace p (p - 2)))
    [Fact (1 < p)] :
    (toWithLpEquiv p).symm x = ofZeroDerivWeightedBergman x.fst x.snd :=
  rfl

/-- For `1 < p`, the weighted Bergman norm `‖f.derivWeightedBergman‖` coincides with
`f.seminorm`. -/
theorem norm_derivWeightedBergman_eq_seminorm (f : DiskBesovSpace p) [Fact (1 < p)] :
    ‖f.derivWeightedBergman‖ = f.seminorm := by
  have hp0 : 0 < p := p_pos (p := p)
  have hpow : ‖f.derivWeightedBergman‖ ^ p =
      ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure := by
    rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure]
    have hcompl : ∀ z ∉ ball (0 : ℂ) 1,
        ‖f.derivWeightedBergman z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) = 0 := fun z hz ↦ by
      rw [f.derivWeightedBergman_apply_of_notMem hz, norm_zero, Real.zero_rpow hp0.ne', zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [f.derivWeightedBergman_apply_of_mem hz]
  calc
    ‖f.derivWeightedBergman‖ = (‖f.derivWeightedBergman‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ = f.seminorm := by rw [hpow]; rfl

/-- Nonnegativity of `DiskBesovSpace.seminorm` for `1 < p`. -/
theorem seminorm_nonneg (f : DiskBesovSpace p) [Fact (1 < p)] : 0 ≤ f.seminorm := by
  rw [← norm_derivWeightedBergman_eq_seminorm]
  exact norm_nonneg _

/-- Exact norm formula `‖f‖ = ‖f 0‖ + ‖f.derivWeightedBergman‖` on `DiskBesovSpace p`. -/
theorem norm_eq_add_derivWeightedBergman (f : DiskBesovSpace p) [Fact (1 < p)] :
    ‖f‖ = ‖f 0‖ + ‖f.derivWeightedBergman‖ := by
  change ‖WithLp.toLp 1 (f 0, f.derivWeightedBergman)‖ = _
  rw [WithLp.prod_norm_eq_of_L1]
  rfl

/-- Exact analytic Besov norm formula `‖f‖ = ‖f 0‖ + f.seminorm`. -/
theorem norm_eq (f : DiskBesovSpace p) [Fact (1 < p)] : ‖f‖ = ‖f 0‖ + f.seminorm := by
  rw [norm_eq_add_derivWeightedBergman, norm_derivWeightedBergman_eq_seminorm]

/-- Sharp evaluation bound at the origin: `‖f 0‖ ≤ ‖f‖`. -/
theorem norm_apply_zero_le (f : DiskBesovSpace p) [Fact (1 < p)] : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_eq_add_derivWeightedBergman]
  linarith [norm_nonneg f.derivWeightedBergman]

/-- Sharp derivative bound: `‖f.derivWeightedBergman‖ ≤ ‖f‖`. -/
theorem norm_derivWeightedBergman_le (f : DiskBesovSpace p) [Fact (1 < p)] :
    ‖f.derivWeightedBergman‖ ≤ ‖f‖ := by
  rw [norm_eq_add_derivWeightedBergman]
  linarith [norm_nonneg (f 0)]

/-- Sharp interior point-evaluation bound for `DiskBesovSpace p` ($1 < p < \infty$):
`‖f z‖ ≤ (1 + (p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹) * ‖f‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_le (f : DiskBesovSpace p) [Fact (1 < p)] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + (p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹) * ‖f‖ := by
  have hp0 : 0 < p := p_pos (p := p)
  have hp_sub : 0 < p - 1 := by linarith [one_lt_p (p := p)]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hftc : f z = f 0 + ∫ t in (0 : ℝ)..1, z * f.derivWeightedBergman ((t : ℂ) * z) :=
    eq_add_of_sub_eq' (f.sub_apply_zero_eq_integral hz)
  let C : ℝ := (p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹
  have hint_le : ‖∫ t in (0 : ℝ)..1, z * f.derivWeightedBergman ((t : ℂ) * z)‖ ≤
      C * ‖f.derivWeightedBergman‖ := by
    have hpt : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖z * f.derivWeightedBergman ((t : ℂ) * z)‖ ≤ C * ‖f.derivWeightedBergman‖ := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have htzB : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ht_icc hz
      have htz_norm : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, _root_.Complex.norm_of_nonneg ht_icc.1]
        exact mul_le_of_le_one_left (norm_nonneg z) ht_icc.2
      have hpow : (1 - ‖(t : ℂ) * z‖ ^ 2) ^ (-((p - 2 + 2) / p)) ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
        have hexp : -((p - 2 + 2) / p) = -1 := by
          rw [show p - 2 + 2 = p by ring, div_self hp0.ne']
        rw [hexp, Real.rpow_neg_one]
        exact inv_anti₀ h1z_pos (by nlinarith [norm_nonneg ((t : ℂ) * z), norm_nonneg z])
      have hev := f.derivWeightedBergman.norm_eval_le htzB
      rw [show p - 2 + 1 = p - 1 by ring] at hev
      rw [norm_mul]
      calc
        ‖z‖ * ‖f.derivWeightedBergman ((t : ℂ) * z)‖
            ≤ 1 * ((p - 1) ^ (1 / p) * (1 - ‖(t : ℂ) * z‖ ^ 2) ^ (-((p - 2 + 2) / p)) *
                ‖f.derivWeightedBergman‖) :=
              mul_le_mul hz_lt.le hev (norm_nonneg _) zero_le_one
        _ ≤ C * ‖f.derivWeightedBergman‖ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hp_sub.le _)) (norm_nonneg _)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * ‖f.derivWeightedBergman‖) hpt
  rw [hftc]
  calc
    ‖f 0 + ∫ t in (0 : ℝ)..1, z * f.derivWeightedBergman ((t : ℂ) * z)‖
        ≤ ‖f 0‖ + ‖∫ t in (0 : ℝ)..1, z * f.derivWeightedBergman ((t : ℂ) * z)‖ :=
          norm_add_le _ _
    _ ≤ ‖f‖ + C * ‖f‖ :=
          add_le_add f.norm_apply_zero_le
            (hint_le.trans (mul_le_mul_of_nonneg_left f.norm_derivWeightedBergman_le
              (mul_nonneg (Real.rpow_nonneg hp_sub.le _) (inv_nonneg.mpr h1z_pos.le))))
    _ = (1 + (p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹) * ‖f‖ := by dsimp only [C]; ring

end NormLemmas

/-! ### Continuous Functionals, Basic Elements, and `IsDiskAnalyticBanachSpace` -/

section Functionals

variable (p : ℝ) [Fact (1 < p)]

/-- Bounded point-evaluation functional `f ↦ f z` on `DiskBesovSpace p` ($1 < p < \infty$)
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
@[expose]
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DiskBesovSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 + (p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹) (fun f ↦ f.norm_eval_le hz)

/-- Bounded derivative-evaluation functional `f ↦ deriv f z` on `DiskBesovSpace p`
($1 < p < \infty$) for `z ∈ Metric.ball (0 : ℂ) 1`. -/
@[expose]
def derivEvalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DiskBesovSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ deriv f z
      map_add' := fun f g ↦
        deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
          (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
      map_smul' := fun c f ↦ by
        change deriv (fun w ↦ c * f w) z = c * deriv f z
        exact deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) }
    ((p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹)
    (fun f ↦ by
      have hp0 : 0 < p := p_pos (p := p)
      have hp_sub : 0 < p - 1 := by linarith [one_lt_p (p := p)]
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by
        have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        nlinarith [norm_nonneg z]
      have hev := f.derivWeightedBergman.norm_eval_le hz
      rw [derivWeightedBergman_apply_of_mem _ hz, show p - 2 + 1 = p - 1 by ring,
        show p - 2 + 2 = p by ring, div_self hp0.ne', Real.rpow_neg_one] at hev
      exact hev.trans (mul_le_mul_of_nonneg_left f.norm_derivWeightedBergman_le
        (mul_nonneg (Real.rpow_nonneg hp_sub.le _) (inv_nonneg.mpr h1z_pos.le))))

/-- Bounded `n`-th Taylor coefficient functional `f ↦ (n!)⁻¹ * iteratedDeriv n f 0`
on `DiskBesovSpace p` ($1 < p < \infty$). -/
@[expose]
def taylorCoeffCLM (n : ℕ) : DiskBesovSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        have hfc : ContDiffAt ℂ n f 0 :=
          (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        have hgc : ContDiffAt ℂ n g 0 :=
          (g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n ((f : ℂ → ℂ) + (g : ℂ → ℂ)) 0 = _
        rw [iteratedDeriv_add hfc hgc, mul_add]
      map_smul' := fun c f ↦ by
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z ↦ c * f z) 0 = _
        rw [iteratedDeriv_const_mul_field c, RingHom.id_apply, smul_eq_mul]; ring }
    (match n with
      | 0 => 1
      | k + 1 => (k + 1 : ℝ)⁻¹ * ‖DiskWeightedBergmanSpace.taylorCoeffCLM p (p - 2) k‖)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      cases n with
      | zero =>
        simpa using f.norm_apply_zero_le
      | succ k =>
        have heq : (f.derivWeightedBergman : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
          exact f.derivWeightedBergman_apply_of_mem hw
        have hcoeff : ((k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1) f 0 =
            (k + 1 : ℂ)⁻¹ * DiskWeightedBergmanSpace.taylorCoeffCLM p (p - 2) k
              f.derivWeightedBergman := by
          rw [DiskWeightedBergmanSpace.taylorCoeffCLM_apply, heq.iteratedDeriv_eq,
            ← iteratedDeriv_succ', Nat.factorial_succ]
          push_cast
          have hne : ((k + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          field_simp [hne]
        have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        rw [hcoeff, norm_mul, norm_inv,
          show ‖((k + 1 : ℂ))‖ = (k + 1 : ℝ) from by
            rw [show ((k + 1 : ℂ)) = (((k + 1 : ℝ) : ℂ)) by push_cast; rfl,
              _root_.Complex.norm_of_nonneg hk_pos.le]]
        calc
          (k + 1 : ℝ)⁻¹ * ‖DiskWeightedBergmanSpace.taylorCoeffCLM p (p - 2) k
              f.derivWeightedBergman‖
              ≤ (k + 1 : ℝ)⁻¹ * (‖DiskWeightedBergmanSpace.taylorCoeffCLM p (p - 2) k‖ *
                  ‖f.derivWeightedBergman‖) :=
                mul_le_mul_of_nonneg_left
                  ((DiskWeightedBergmanSpace.taylorCoeffCLM p (p - 2) k).le_opNorm _)
                  (inv_nonneg.mpr hk_pos.le)
          _ ≤ (k + 1 : ℝ)⁻¹ * ‖DiskWeightedBergmanSpace.taylorCoeffCLM p (p - 2) k‖ * ‖f‖ := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left f.norm_derivWeightedBergman_le (norm_nonneg _))
                  (inv_nonneg.mpr hk_pos.le))

end Functionals

section FunctionalLemmas

variable {p : ℝ}

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBesovSpace p) [Fact (1 < p)] :
    evalCLM p z hz f = f z :=
  rfl

@[simp, grind =]
theorem derivEvalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBesovSpace p)
    [Fact (1 < p)] : derivEvalCLM p z hz f = deriv f z :=
  rfl

@[simp, grind =]
theorem taylorCoeffCLM_apply (n : ℕ) (f : DiskBesovSpace p) [Fact (1 < p)] :
    taylorCoeffCLM p n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  rfl

end FunctionalLemmas

section Monomials

variable {p : ℝ}

/-- The analytic monomial $z \mapsto z^n$ in `DiskBesovSpace p` ($1 < p < \infty$). -/
def monomial (hp : 1 < p) (n : ℕ) : DiskBesovSpace p :=
  have : Fact (-1 < p - 2) := ⟨by linarith⟩
  mkOfDifferentiableOn p (fun z ↦ z ^ n) (differentiableOn_pow n) <| by
    rw [satisfiesBesovBound_iff]
    have hderiv : deriv (fun z : ℂ ↦ z ^ n) = fun z : ℂ ↦ (n : ℂ) * z ^ (n - 1) := by
      funext z
      cases n with
      | zero => simp
      | succ k => simp
    rw [hderiv]
    refine MemLp.of_bound ((continuous_const.mul (continuous_pow (n - 1))).aestronglyMeasurable)
      (n : ℝ) ?_
    filter_upwards [ae_norm_lt_one_weightedDiskAreaMeasure (p - 2)] with z hz
    rw [norm_mul, _root_.Complex.norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) (pow_le_one₀ (norm_nonneg z) hz.le)

@[simp, grind =]
theorem monomial_apply_of_mem (hp : 1 < p) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial hp n z = z ^ n :=
  indicator_of_mem hz _

/-- Outside `Metric.ball (0 : ℂ) 1`, `DiskBesovSpace.monomial` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (hp : 1 < p) (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial hp n z = 0 :=
  indicator_of_notMem hz _

/-- `DiskBesovSpace p` ($1 < p < \infty$) is nontrivial (witnessed by `monomial hp 0 ≠ 0`). -/
instance instNontrivial (p : ℝ) [Fact (1 < p)] : Nontrivial (DiskBesovSpace p) :=
  ⟨⟨monomial (Fact.out : 1 < p) 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : DiskBesovSpace p ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- `PaperLib.Complex.DiskBesovSpace p` ($1 < p < \infty$) is an analytic Banach space on the open
unit disc. -/
instance instIsDiskAnalyticBanachSpace (p : ℝ) [Fact (1 < p)] :
    IsDiskAnalyticBanachSpace (DiskBesovSpace p) where
  differentiableOn' := DiskBesovSpace.differentiableOn
  eq_zero_of_notMem' f {_} hz := f.apply_eq_zero_of_notMem hz
  continuous_eval' z hz := (DiskBesovSpace.evalCLM p z hz).continuous
  add_apply' := DiskBesovSpace.add_apply
  smul_apply' := DiskBesovSpace.smul_apply

end Monomials

/-! ### Identification $B_2(\mathbb{D}) \simeq_L D^2(\mathbb{D})$ -/

section IdentificationTwo

local instance instFactOneLtTwo : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩

/-- Every element of `DiskBesovSpace 2` agrees on `Metric.ball (0 : ℂ) 1` with an element of
`DiskDirichletSpace 2`. -/
theorem exists_mem_diskDirichletTwo (f : DiskBesovSpace 2) :
    ∃ g : DiskDirichletSpace 2, ∀ z ∈ ball (0 : ℂ) 1, g z = f z := by
  have hm : MemLp (deriv f) (ENNReal.ofReal 2) diskAreaMeasure := by
    have hb := f.satisfiesBesovBound
    rw [satisfiesBesovBound_iff, show (2 : ℝ) - 2 = 0 by norm_num,
      weightedDiskAreaMeasure_zero] at hb
    exact hb
  exact ⟨DiskDirichletSpace.mkOfDifferentiableOn 2 f f.differentiableOn hm,
    fun _ hz ↦ DiskDirichletSpace.mkOfDifferentiableOn_apply_of_mem 2 f f.differentiableOn hm hz⟩

/-- Every element of `DiskDirichletSpace 2` agrees on `Metric.ball (0 : ℂ) 1` with an element of
`DiskBesovSpace 2`. -/
theorem exists_mem_diskBesovTwo (g : DiskDirichletSpace 2) :
    ∃ f : DiskBesovSpace 2, ∀ z ∈ ball (0 : ℂ) 1, f z = g z := by
  have hb : SatisfiesBesovBound 2 g := by
    rw [satisfiesBesovBound_iff, show (2 : ℝ) - 2 = 0 by norm_num, weightedDiskAreaMeasure_zero]
    refine g.derivBergman.memLp.ae_eq ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    exact (g.deriv_eq_derivBergman hz).symm
  exact ⟨mkOfDifferentiableOn 2 g g.differentiableOn hb,
    fun _ hz ↦ mkOfDifferentiableOn_of_mem 2 g g.differentiableOn hb hz⟩

/-- Canonical bounded `ℂ`-linear embedding `B_2(𝔻) →L[ℂ] D^2(𝔻)`. -/
def toDiskDirichletTwo : DiskBesovSpace 2 →L[ℂ] DiskDirichletSpace 2 :=
  IsDiskAnalyticBanachSpace.inclusionCLM exists_mem_diskDirichletTwo

/-- Canonical bounded `ℂ`-linear embedding `D^2(𝔻) →L[ℂ] B_2(𝔻)`. -/
def ofDiskDirichletTwo : DiskDirichletSpace 2 →L[ℂ] DiskBesovSpace 2 :=
  IsDiskAnalyticBanachSpace.inclusionCLM exists_mem_diskBesovTwo

/-- Canonical topological linear isomorphism $B_2(\mathbb{D}) \simeq_L D^2(\mathbb{D})$. -/
def dirichletEquivTwo : DiskBesovSpace 2 ≃L[ℂ] DiskDirichletSpace 2 :=
  IsDiskAnalyticBanachSpace.inclusionCLE exists_mem_diskDirichletTwo exists_mem_diskBesovTwo

@[simp, grind =]
theorem toDiskDirichletTwo_apply (f : DiskBesovSpace 2) (z : ℂ) :
    toDiskDirichletTwo f z = f z :=
  IsDiskAnalyticBanachSpace.inclusionCLM_apply exists_mem_diskDirichletTwo f z

@[simp, grind =]
theorem ofDiskDirichletTwo_apply (g : DiskDirichletSpace 2) (z : ℂ) :
    ofDiskDirichletTwo g z = g z :=
  IsDiskAnalyticBanachSpace.inclusionCLM_apply exists_mem_diskBesovTwo g z

@[simp, grind =]
theorem dirichletEquivTwo_apply (f : DiskBesovSpace 2) (z : ℂ) :
    dirichletEquivTwo f z = f z :=
  IsDiskAnalyticBanachSpace.inclusionCLE_apply exists_mem_diskDirichletTwo
    exists_mem_diskBesovTwo f z

@[simp, grind =]
theorem dirichletEquivTwo_symm_apply (g : DiskDirichletSpace 2) (z : ℂ) :
    dirichletEquivTwo.symm g z = g z :=
  IsDiskAnalyticBanachSpace.inclusionCLE_symm_apply exists_mem_diskDirichletTwo
    exists_mem_diskBesovTwo g z

end IdentificationTwo

end DiskBesovSpace

end PaperLib.Complex
