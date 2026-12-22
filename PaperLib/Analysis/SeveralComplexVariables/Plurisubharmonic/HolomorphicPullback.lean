module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core
public import PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.Analysis.Complex.LeviForm.RealTrace
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Holomorphic Pullback and Convex Composition of Plurisubharmonic Functions

Develops multivariate convex composition of continuous plurisubharmonic functions, Demailly's smooth
two-variable regularized maximum `Complex.regMaxTwo`, local `C^∞` mollifier approximation of
bounded-below plurisubharmonic functions on finite-dimensional complex normed spaces, the general
holomorphic pullback theorem `Complex.IsPlurisubharmonicOn.comp_differentiableOn` for `EReal`
plurisubharmonic functions, biholomorphic invariance via `Complex.PartialBiholomorphism`, and
non-vacuity and sharpness witnesses.

## Main declarations

* `Complex.IsPlurisubharmonicOn.comp_convexOn_monotone_pi`,
  `Complex.isPlurisubharmonicOn_sum_add_mul_sum_sq`: multivariate convex coordinatewise-monotone
  composition of continuous plurisubharmonic functions and quadratic-sum perturbations.
* `Complex.regMaxTwo`, `Complex.regMaxTwo_def`, `Complex.regMaxTwo_apply`,
  `Complex.contDiff_regMaxTwo`, `Complex.convexOn_regMaxTwo`,
  `Complex.deriv_regMaxTwo_fst_mem_Icc`, `Complex.deriv_regMaxTwo_fst_nonneg`,
  `Complex.deriv_regMaxTwo_snd_mem_Icc`, `Complex.deriv_regMaxTwo_snd_nonneg`,
  `Complex.regMaxTwo_mono`, `Complex.regMaxTwo_eq_fst_of_ge`, `Complex.regMaxTwo_eq_snd_of_le`,
  `Complex.regMaxTwo_eq_max_of_abs_sub_ge`, `Complex.max_le_regMaxTwo`,
  `Complex.regMaxTwo_le_max_add`, `Complex.IsPlurisubharmonicOn.regMaxTwo`: smooth convex
  two-variable regularized maximum and its plurisubharmonic permanence law.
* `Complex.exists_contDiff_isPlurisubharmonicOn_approx_of_bddBelow`: local `C^∞` mollifier
  approximation of bounded-below plurisubharmonic functions on compact subsets of open sets in
  finite-dimensional complex normed spaces.
* `Complex.IsPlurisubharmonicOn.comp_differentiableOn`,
  `Complex.PartialBiholomorphism.isPlurisubharmonicOn_comp_symm_iff`,
  `Complex.PartialBiholomorphism.isStrictlyPlurisubharmonicOn_comp_symm_iff`,
  `Complex.PartialBiholomorphism.isStrictlyPlurisubharmonicNear_comp_symm_iff`: holomorphic pullback
  of general (`EReal`-valued) plurisubharmonic functions and biholomorphic invariance of
  plurisubharmonicity and strict plurisubharmonicity.
* `Complex.isPlurisubharmonicOn_log_norm_sq_sub_one`,
  `Complex.not_isPlurisubharmonicOn_sq_norm_sq_sub_one`: non-vacuity pullback witness and sharpness
  witness showing coordinatewise monotonicity cannot be omitted in convex composition.

## References

* Zbigniew Slodkowski, *Compact pseudoconcave sets*, arXiv:2211.05887 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open ContinuousLinearMap (lsmul)
open scoped ContDiff Convolution ENNReal Topology

namespace Complex

/-! ### Multivariate convex coordinatewise-monotone composition -/

section ConvexComposition

private lemma circleMap_mem_disc_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z v : V) (θ : ℝ) :
    z + circleMap 0 1 θ • v ∈ (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 :=
  mem_image_of_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))

private lemma neZero_volume_restrict_two_pi :
    NeZero (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  ⟨fun h ↦ by
    have h0 := Measure.ext_iff.1 h (Ioc 0 (2 * Real.pi)) measurableSet_Ioc
    simp only [Measure.restrict_apply_self, Real.volume_Ioc, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h0
    linarith [Real.pi_pos]⟩

private lemma average_restrict_two_pi_eq_circleAverage (g : ℂ → ℝ) :
    (⨍ θ, g (circleMap 0 1 θ) ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      Real.circleAverage g 0 1 := by
  rw [Real.circleAverage_eq_intervalAverage, ← uIoc_of_le Real.two_pi_pos.le]

/-- **Multivariate convex coordinatewise-nondecreasing composition.** If `u : ι → V → ℝ` is a
finite family of continuous plurisubharmonic functions on `U` taking `(u i z)_i` into a convex set
`S ⊆ (ι → ℝ)`, and `Φ : (ι → ℝ) → ℝ` is continuous, convex, and coordinatewise nondecreasing on
`S`, then `z ↦ Φ (fun i ↦ u i z)` is continuous and plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.comp_convexOn_monotone_pi {ι V : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {u : ι → V → ℝ} {U : Set V} {S : Set (ι → ℝ)}
    {Φ : (ι → ℝ) → ℝ} (hS : Convex ℝ S) (hΦ_cont : ContinuousOn Φ S) (hΦ_conv : ConvexOn ℝ S Φ)
    (hΦ_mono : ∀ x ∈ S, ∀ y ∈ S, (∀ i, x i ≤ y i) → Φ x ≤ Φ y)
    (hu_cont : ∀ i, ContinuousOn (u i) U)
    (hu_psh : ∀ i, IsPlurisubharmonicOn (fun z ↦ (u i z : EReal)) U)
    (hmaps : ∀ z ∈ U, (fun i ↦ u i z) ∈ S) :
    ContinuousOn (fun z ↦ Φ (fun i ↦ u i z)) U ∧
      IsPlurisubharmonicOn (fun z ↦ (Φ (fun i ↦ u i z) : EReal)) U := by
  let _ := Fintype.ofFinite ι
  have hvec_cont : ContinuousOn (fun z i ↦ u i z) U := continuousOn_pi.2 hu_cont
  have hcomp_cont : ContinuousOn (fun z ↦ Φ (fun i ↦ u i z)) U := hΦ_cont.comp hvec_cont hmaps
  refine ⟨hcomp_cont, (isPlurisubharmonicOn_coe_iff hcomp_cont).2 fun z hz v hD ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : NeZero μ := neZero_volume_restrict_two_pi
  let F : ℝ → ι → ℝ := fun θ i ↦ u i (z + circleMap 0 1 θ • v)
  have hF_cont : Continuous F := continuous_pi fun i ↦
    (hu_cont i).comp_continuous (by fun_prop) fun θ ↦ hD (circleMap_mem_disc_image z v θ)
  have hF_int : Integrable F μ := (hF_cont.intervalIntegrable 0 (2 * Real.pi)).1
  have hΦF_cont : Continuous fun θ ↦ Φ (F θ) := hΦ_cont.comp_continuous hF_cont fun θ ↦
    hmaps _ (hD (circleMap_mem_disc_image z v θ))
  have hΦF_int : Integrable (Φ ∘ F) μ := (hΦF_cont.intervalIntegrable 0 (2 * Real.pi)).1
  let C : Set (ι → ℝ) := convexHull ℝ (F '' Icc (0 : ℝ) (2 * Real.pi))
  have hC_conv : Convex ℝ C := convex_convexHull ℝ _
  have hC_closed : IsClosed C := (isCompact_Icc.image hF_cont).convexHull.isClosed
  have hC_sub_S : C ⊆ S := convexHull_min
    (by rintro _ ⟨θ, _, rfl⟩; exact hmaps _ (hD (circleMap_mem_disc_image z v θ))) hS
  have hF_mem_C : ∀ᵐ θ ∂μ, F θ ∈ C := ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
    subset_convexHull ℝ _ ⟨θ, Ioc_subset_Icc_self hθ, rfl⟩
  have havg_mem_C : (⨍ θ, F θ ∂μ) ∈ C := hC_conv.average_mem hC_closed hF_mem_C hF_int
  have hjensen := (hΦ_conv.subset hC_sub_S hC_conv).map_average_le (hΦ_cont.mono hC_sub_S) hC_closed
    hF_mem_C hF_int hΦF_int
  have hcoord_avg : ∀ i, (⨍ θ, F θ ∂μ) i = Real.circleAverage (fun ζ ↦ u i (z + ζ • v)) 0 1 := by
    intro i
    rw [MeasureTheory.average_eq, Pi.smul_apply, smul_eq_mul,
      ← average_restrict_two_pi_eq_circleAverage, MeasureTheory.average_eq, smul_eq_mul]
    have hproj : (∫ x, F x ∂μ) i = ∫ x, F x i ∂μ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).integral_comp_comm
        hF_int).symm
    have hμ_real : μ.real univ = 2 * Real.pi := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]
    rw [hproj, hμ_real]
  have hcoord_le : ∀ i, u i z ≤ (⨍ θ, F θ ∂μ) i := fun i ↦ by
    rw [hcoord_avg i]
    exact (hu_psh i).le_circleAverage (hu_cont i) hz hD
  have hmono_le : Φ (fun i ↦ u i z) ≤ Φ (⨍ θ, F θ ∂μ) :=
    hΦ_mono _ (hmaps z hz) _ (hC_sub_S havg_mem_C) hcoord_le
  exact hmono_le.trans (hjensen.trans_eq
    (average_restrict_two_pi_eq_circleAverage (fun ζ ↦ Φ (fun i ↦ u i (z + ζ • v)))))

/-- **Quadratic-sum perturbation.** If `u : ι → V → ℝ` is a finite family of continuous
plurisubharmonic functions bounded below by `m₀` on `U`, and `ε > 0` satisfies
`0 ≤ 1 + 2 * ε * m₀`, then `z ↦ (∑ i, u i z) + ε * ∑ i, (u i z) ^ 2` is continuous and
plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_sum_add_mul_sum_sq {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {u : ι → V → ℝ} {U : Set V} {ε m₀ : ℝ}
    (hε : 0 < ε) (hm₀ : 0 ≤ 1 + 2 * ε * m₀) (hu_cont : ∀ i, ContinuousOn (u i) U)
    (hu_psh : ∀ i, IsPlurisubharmonicOn (fun z ↦ (u i z : EReal)) U)
    (hlow : ∀ i, ∀ z ∈ U, m₀ ≤ u i z) :
    ContinuousOn (fun z ↦ (∑ i, u i z) + ε * ∑ i, (u i z) ^ 2) U ∧
      IsPlurisubharmonicOn
        (fun z ↦ (((∑ i, u i z) + ε * ∑ i, (u i z) ^ 2 : ℝ) : EReal)) U := by
  let S : Set (ι → ℝ) := {t : ι → ℝ | ∀ i, m₀ ≤ t i}
  let Φ : (ι → ℝ) → ℝ := fun t ↦ ∑ i, (t i + ε * (t i) ^ 2)
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab i ↦ by
    dsimp [S] at hx hy ⊢
    calc m₀ = a * m₀ + b * m₀ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
  have hΦ_cont : ContinuousOn Φ S := by
    have : Continuous Φ := by fun_prop
    exact this.continuousOn
  have hΦ_conv : ConvexOn ℝ S Φ := by
    refine ⟨hS_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [Φ, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
      have h1 : 0 ≤ a * b * (x i - y i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have ha1 : a * (1 - a) = a * b := by rw [← hab]; ring
      have hb1 : b * (1 - b) = a * b := by rw [← hab]; ring
      nlinarith
    have hmul : ε * (a * x i + b * y i) ^ 2 ≤ ε * (a * (x i) ^ 2 + b * (y i) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hε.le
    linarith
  have hΦ_mono : ∀ x ∈ S, ∀ y ∈ S, (∀ i, x i ≤ y i) → Φ x ≤ Φ y := fun x hx y hy hxy ↦ by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff : (y i + ε * (y i) ^ 2) - (x i + ε * (x i) ^ 2) =
        (y i - x i) * (1 + ε * (x i + y i)) := by ring
    have h1 : 0 ≤ y i - x i := sub_nonneg.2 (hxy i)
    have h2 : 0 ≤ 1 + ε * (x i + y i) := by
      have hsum : 2 * m₀ ≤ x i + y i := by linarith [hx i, hy i]
      nlinarith [mul_le_mul_of_nonneg_left hsum hε.le]
    linarith [mul_nonneg h1 h2]
  have heq : (fun z ↦ (∑ i, u i z) + ε * ∑ i, (u i z) ^ 2) = fun z ↦ Φ (fun i ↦ u i z) := by
    ext z; simp [Φ, Finset.sum_add_distrib, Finset.mul_sum]
  have heq_coe : (fun z ↦ (((∑ i, u i z) + ε * ∑ i, (u i z) ^ 2 : ℝ) : EReal)) =
      fun z ↦ (Φ (fun i ↦ u i z) : EReal) := by
    ext z; exact congrArg (fun r : ℝ ↦ (r : EReal)) (congrFun heq z)
  rw [heq, heq_coe]
  exact IsPlurisubharmonicOn.comp_convexOn_monotone_pi hS_conv hΦ_cont hΦ_conv hΦ_mono hu_cont
    hu_psh fun z hz i ↦ hlow i z hz

end ConvexComposition

/-! ### Smooth two-variable regularized maximum -/

section RegularizedMaxTwo

/-- Smooth two-variable regularized maximum `regMaxTwo δ (t, s) := TauCeti.regMax₂ δ t s`. -/
noncomputable def regMaxTwo (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  TauCeti.regMax₂ δ p.1 p.2

/-- Explicit formula for `Complex.regMaxTwo`. -/
theorem regMaxTwo_def (δ : ℝ) :
    regMaxTwo δ = fun p ↦ TauCeti.regMax₂ δ p.1 p.2 := by
  rfl

/-- Application simplification for `Complex.regMaxTwo`. -/
@[simp, grind =]
theorem regMaxTwo_apply (δ : ℝ) (p : ℝ × ℝ) :
    regMaxTwo δ p = TauCeti.regMax₂ δ p.1 p.2 := by
  rfl

private lemma regMaxTwo_eq_add_regMax (δ t s : ℝ) :
    regMaxTwo δ (t, s) = s + TauCeti.regMax δ (t - s) := by
  rw [regMaxTwo_apply, TauCeti.regMax₂_def]

/-- For every `δ : ℝ`, `Complex.regMaxTwo δ` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_regMaxTwo (δ : ℝ) : ContDiff ℝ ∞ (regMaxTwo δ) := by
  have heq : regMaxTwo δ = fun p : ℝ × ℝ ↦ p.2 + TauCeti.regMax δ (p.1 - p.2) := by
    ext p; exact regMaxTwo_eq_add_regMax δ p.1 p.2
  rw [heq]
  exact contDiff_snd.add ((TauCeti.contDiff_regMax δ).comp (contDiff_fst.sub contDiff_snd))

/-- For `0 < δ`, `Complex.regMaxTwo δ` is convex on `ℝ × ℝ`. -/
theorem convexOn_regMaxTwo {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ univ (regMaxTwo δ) := by
  have h1d : ConvexOn ℝ univ (TauCeti.regMax δ) := by
    have hsm : ContDiff ℝ ∞ (TauCeti.regMax δ) := TauCeti.contDiff_regMax δ
    have hd1 : Differentiable ℝ (TauCeti.regMax δ) := hsm.differentiable (by simp)
    have hd2 : Differentiable ℝ (deriv (TauCeti.regMax δ)) := by
      have h2 := (hsm.of_le (by simp : ((1 + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).iterate_deriv' 1 1
      rw [Function.iterate_one] at h2
      exact h2.differentiable (by simp)
    exact convexOn_univ_of_deriv2_nonneg hd1 hd2 (TauCeti.deriv_deriv_regMax_nonneg hδ)
  let Lsub : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
  let Lsnd : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have hcomp : ConvexOn ℝ univ (TauCeti.regMax δ ∘ Lsub) := by
    simpa using h1d.comp_linearMap Lsub
  have hadd : ConvexOn ℝ univ (fun p ↦ Lsnd p + (TauCeti.regMax δ ∘ Lsub) p) :=
    (Lsnd.convexOn convex_univ).add hcomp
  have heq : (fun p ↦ Lsnd p + (TauCeti.regMax δ ∘ Lsub) p) = regMaxTwo δ := by
    ext p; simp [Lsnd, Lsub, regMaxTwo_apply, TauCeti.regMax₂_def]
  rwa [heq] at hadd

/-- The first partial derivative of `regMaxTwo δ` lies in `[0, 1]`. -/
theorem deriv_regMaxTwo_fst_mem_Icc (δ t s : ℝ) :
    deriv (fun x ↦ regMaxTwo δ (x, s)) t ∈ Set.Icc (0 : ℝ) 1 := by
  have heq : (fun x ↦ regMaxTwo δ (x, s)) = fun x ↦ s + TauCeti.regMax δ (x - s) := by
    ext x; exact regMaxTwo_eq_add_regMax δ x s
  rw [heq]
  have hd : DifferentiableAt ℝ (fun x ↦ TauCeti.regMax δ (x - s)) t :=
    ((TauCeti.contDiff_regMax δ).differentiable (by simp) (t - s)).comp t
      (differentiableAt_id.sub_const s)
  rw [deriv_const_add' (f := fun x ↦ TauCeti.regMax δ (x - s)) s,
    deriv_comp_sub_const (f := TauCeti.regMax δ) s t]
  exact TauCeti.deriv_regMax_mem_Icc δ (t - s)

/-- The first partial derivative of `regMaxTwo δ` is nonnegative. -/
theorem deriv_regMaxTwo_fst_nonneg (δ t s : ℝ) :
    0 ≤ deriv (fun x ↦ regMaxTwo δ (x, s)) t :=
  (deriv_regMaxTwo_fst_mem_Icc δ t s).1

/-- The second partial derivative of `regMaxTwo δ` lies in `[0, 1]`. -/
theorem deriv_regMaxTwo_snd_mem_Icc (δ t s : ℝ) :
    deriv (fun y ↦ regMaxTwo δ (t, y)) s ∈ Set.Icc (0 : ℝ) 1 := by
  have heq : (fun y ↦ regMaxTwo δ (t, y)) = fun y ↦ y + TauCeti.regMax δ (t - y) := by
    ext y; exact regMaxTwo_eq_add_regMax δ t y
  rw [heq]
  have hd : DifferentiableAt ℝ (fun y ↦ TauCeti.regMax δ (t - y)) s :=
    ((TauCeti.contDiff_regMax δ).differentiable (by simp) (t - s)).comp s
      ((differentiableAt_const t).sub differentiableAt_id)
  have hd_id : DifferentiableAt ℝ (fun y : ℝ ↦ y) s := differentiableAt_id
  rw [deriv_fun_add hd_id hd, deriv_id'',
    deriv_comp_const_sub (f := TauCeti.regMax δ) t s]
  have hmem := TauCeti.deriv_regMax_mem_Icc δ (t - s)
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- The second partial derivative of `regMaxTwo δ` is nonnegative. -/
theorem deriv_regMaxTwo_snd_nonneg (δ t s : ℝ) :
    0 ≤ deriv (fun y ↦ regMaxTwo δ (t, y)) s :=
  (deriv_regMaxTwo_snd_mem_Icc δ t s).1

/-- `Complex.regMaxTwo δ` is coordinatewise nondecreasing on `ℝ × ℝ`. -/
theorem regMaxTwo_mono {δ : ℝ} {p q : ℝ × ℝ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    regMaxTwo δ p ≤ regMaxTwo δ q := by
  have hsm : ContDiff ℝ ∞ (regMaxTwo δ) := contDiff_regMaxTwo δ
  have hfst : Monotone fun x ↦ regMaxTwo δ (x, p.2) := by
    refine monotone_of_deriv_nonneg ?_ (fun x ↦ deriv_regMaxTwo_fst_nonneg δ x p.2)
    exact (hsm.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const _))
  have hsnd : Monotone fun y ↦ regMaxTwo δ (q.1, y) := by
    refine monotone_of_deriv_nonneg ?_ (fun y ↦ deriv_regMaxTwo_snd_nonneg δ q.1 y)
    exact (hsm.differentiable (by simp)).comp ((differentiable_const _).prodMk differentiable_id)
  exact (hfst h1).trans (hsnd h2)

/-- When `0 < δ` and `s + δ ≤ t`, `regMaxTwo δ (t, s) = t`. -/
theorem regMaxTwo_eq_fst_of_ge {δ t s : ℝ} (hδ : 0 < δ) (h : s + δ ≤ t) :
    regMaxTwo δ (t, s) = t :=
  TauCeti.regMax₂_eq_left_of_ge hδ h

/-- When `0 < δ` and `t ≤ s - δ`, `regMaxTwo δ (t, s) = s`. -/
theorem regMaxTwo_eq_snd_of_le {δ t s : ℝ} (hδ : 0 < δ) (h : t ≤ s - δ) :
    regMaxTwo δ (t, s) = s :=
  TauCeti.regMax₂_eq_right_of_le hδ h

/-- When `0 < δ` and `δ ≤ |t - s|`, `regMaxTwo δ (t, s) = max t s`. -/
theorem regMaxTwo_eq_max_of_abs_sub_ge {δ t s : ℝ} (hδ : 0 < δ) (h : δ ≤ |t - s|) :
    regMaxTwo δ (t, s) = max t s := by
  rcases le_abs.1 h with hge | hle
  · rw [regMaxTwo_eq_fst_of_ge hδ (by linarith), max_eq_left (by linarith)]
  · rw [regMaxTwo_eq_snd_of_le hδ (by linarith), max_eq_right (by linarith)]

/-- Lower bound: `max t s ≤ regMaxTwo δ (t, s)` when `0 < δ`. -/
theorem max_le_regMaxTwo {δ t s : ℝ} (hδ : 0 < δ) : max t s ≤ regMaxTwo δ (t, s) :=
  TauCeti.max_le_regMax₂ hδ

/-- Upper error bound: `regMaxTwo δ (t, s) ≤ max t s + δ` when `0 < δ`. -/
theorem regMaxTwo_le_max_add {δ t s : ℝ} (hδ : 0 < δ) : regMaxTwo δ (t, s) ≤ max t s + δ :=
  TauCeti.regMax₂_le_max_add hδ

/-- **Smooth regularized maximum of two continuous plurisubharmonic functions.** If `0 < δ` and
`u₁, u₂ : V → ℝ` are continuous and plurisubharmonic on `U`, then `z ↦ regMaxTwo δ (u₁ z, u₂ z)` is
continuous and plurisubharmonic on `U`. -/
theorem IsPlurisubharmonicOn.regMaxTwo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {δ : ℝ} (hδ : 0 < δ) {u₁ u₂ : V → ℝ} {U : Set V} (hu₁_cont : ContinuousOn u₁ U)
    (hu₂_cont : ContinuousOn u₂ U)
    (hu₁_psh : IsPlurisubharmonicOn (fun z ↦ (u₁ z : EReal)) U)
    (hu₂_psh : IsPlurisubharmonicOn (fun z ↦ (u₂ z : EReal)) U) :
    ContinuousOn (fun z ↦ regMaxTwo δ (u₁ z, u₂ z)) U ∧
      IsPlurisubharmonicOn (fun z ↦ (regMaxTwo δ (u₁ z, u₂ z) : EReal)) U := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x ↦ (x 0, x 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Φ : (Fin 2 → ℝ) → ℝ := Complex.regMaxTwo δ ∘ L
  have hL_cont : Continuous L := (continuous_apply 0).prodMk (continuous_apply 1)
  have hΦ_cont : Continuous Φ := (contDiff_regMaxTwo δ).continuous.comp hL_cont
  have hΦ_conv : ConvexOn ℝ univ Φ := by
    simpa using (convexOn_regMaxTwo hδ).comp_linearMap L
  have hΦ_mono : ∀ x ∈ (univ : Set (Fin 2 → ℝ)), ∀ y ∈ (univ : Set (Fin 2 → ℝ)),
      (∀ i, x i ≤ y i) → Φ x ≤ Φ y := fun x _ y _ hxy ↦
    regMaxTwo_mono (hxy 0) (hxy 1)
  let u : Fin 2 → V → ℝ := Fin.cons u₁ (Fin.cons u₂ finZeroElim)
  have hu_cont : ∀ i : Fin 2, ContinuousOn (u i) U := fun i ↦ by
    fin_cases i <;> [exact hu₁_cont; exact hu₂_cont]
  have hu_psh : ∀ i : Fin 2, IsPlurisubharmonicOn (fun z ↦ (u i z : EReal)) U := fun i ↦ by
    fin_cases i <;> [exact hu₁_psh; exact hu₂_psh]
  have hcomp := IsPlurisubharmonicOn.comp_convexOn_monotone_pi convex_univ hΦ_cont.continuousOn
    hΦ_conv hΦ_mono hu_cont hu_psh (fun _ _ ↦ mem_univ _)
  have heq : (fun z ↦ Φ fun i ↦ u i z) = fun z ↦ Complex.regMaxTwo δ (u₁ z, u₂ z) := by
    ext z; simp [Φ, L, u]
  rw [heq] at hcomp
  exact hcomp

end RegularizedMaxTwo

/-! ### Local `C^∞` mollifier approximation of bounded-below PSH functions -/

section LocalMollification

private lemma exists_radial_mollifier_fin (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ κ : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ (∀ y, 0 ≤ κ y) ∧
      (∫ y, κ y ∂(volume : Measure (Fin d → ℂ)) = 1) ∧
      (∀ y, y ∉ closedBall (0 : Fin d → ℂ) r → κ y = 0) ∧
      (∀ θ : ℝ, ∀ y : Fin d → ℂ, κ (circleMap 0 1 θ • y) = κ y) := by
  let q : (Fin d → ℂ) → ℝ := fun y ↦ ∑ j : Fin d, ‖y j‖ ^ 2
  let ρ₀ : (Fin d → ℂ) → ℝ := fun y ↦ expNegInvGlue (r ^ 2 - q y)
  have hρ₀_sm : ContDiff ℝ ∞ ρ₀ := (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j)))
  have hnorm_sq_le : ∀ y : Fin d → ℂ, ‖y‖ ^ 2 ≤ q y := fun y ↦ by
    have h1 : ‖y‖ ≤ Real.sqrt (q y) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k ↦ ‖y k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    exact (pow_le_pow_left₀ (norm_nonneg y) h1 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hρ₀_zero : ∀ y, y ∉ closedBall (0 : Fin d → ℂ) r → ρ₀ y = 0 := fun y hy ↦ by
    have hr_lt : r < ‖y‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hy)
    exact expNegInvGlue.zero_of_nonpos (by nlinarith [hnorm_sq_le y, sq_nonneg ‖y‖])
  have hρ₀_cpt : HasCompactSupport ρ₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) fun y hy ↦ by
      by_contra hnot; exact hy (hρ₀_zero y hnot)
  have hI_pos : 0 < ∫ y, ρ₀ y ∂(volume : Measure (Fin d → ℂ)) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ expNegInvGlue.nonneg _)
      (hρ₀_sm.continuous.integrable_of_hasCompactSupport hρ₀_cpt)]
    exact (isOpen_ne_fun hρ₀_sm.continuous continuous_const).measure_pos volume
      ⟨0, (show 0 < ρ₀ 0 by simpa [ρ₀, q] using expNegInvGlue.pos_of_pos (sq_pos_of_pos hr)).ne'⟩
  let I : ℝ := ∫ y, ρ₀ y ∂(volume : Measure (Fin d → ℂ))
  refine ⟨fun y ↦ I⁻¹ * ρ₀ y, contDiff_const.mul hρ₀_sm, hρ₀_cpt.mul_left,
    fun y ↦ mul_nonneg (inv_nonneg.2 hI_pos.le) (expNegInvGlue.nonneg _),
    by rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne'],
    fun y hy ↦ by simp [hρ₀_zero y hy], fun θ y ↦ ?_⟩
  have hq_rot : q (circleMap 0 1 θ • y) = q y :=
    Finset.sum_congr rfl fun j _ ↦ by simp [circleMap, norm_exp_ofReal_mul_I]
  simp [ρ₀, hq_rot]

private noncomputable def circleRotMeasEquivFin (d : ℕ) (θ : ℝ) :
    (Fin d → ℂ) ≃ᵐ (Fin d → ℂ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun y ↦ circleMap 0 1 θ • y
      invFun := fun y ↦ circleMap 0 1 (-θ) • y
      left_inv := fun y ↦ by ext j; simp [circleMap, ← mul_assoc, ← exp_add]
      right_inv := fun y ↦ by ext j; simp [circleMap, ← mul_assoc, ← exp_add]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

private lemma measurePreserving_circleRotMeasEquivFin (d : ℕ) (θ : ℝ) :
    MeasurePreserving (circleRotMeasEquivFin d θ)
      (volume : Measure (Fin d → ℂ)) (volume : Measure (Fin d → ℂ)) :=
  volume_preserving_pi fun _ : Fin d ↦
    ({ toFun := fun z ↦ circleMap 0 1 θ * z, invFun := fun z ↦ circleMap 0 1 (-θ) * z
       map_add' := fun x y ↦ mul_add _ x y, map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring
       left_inv := fun z ↦ by simp [circleMap, ← mul_assoc, ← exp_add]
       right_inv := fun z ↦ by simp [circleMap, ← mul_assoc, ← exp_add]
       norm_map' := fun z ↦ by simp [circleMap, norm_exp_ofReal_mul_I] } :
      ℂ ≃ₗᵢ[ℝ] ℂ).measurePreserving

private lemma exists_bound_on_compact_of_usc_on_bddBelow {V : Type*} [TopologicalSpace V]
    {Ω K : Set V} {v : V → ℝ} (hv_usc : UpperSemicontinuousOn v Ω) {b₀ : ℝ}
    (hb₀ : ∀ z ∈ Ω, b₀ ≤ v z) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ B : ℝ, ∀ z ∈ K, ‖v z‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, _, hmax⟩ := (hv_usc.mono hKΩ).exists_isMaxOn hne hK
    refine ⟨max |b₀| |v x₀|, fun z hz ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le b₀, le_max_left |b₀| |v x₀|, hb₀ z (hKΩ hz)],
      (isMaxOn_iff.1 hmax z hz).trans ((le_abs_self _).trans (le_max_right |b₀| |v x₀|))⟩

private lemma le_circleAverage_on_open_of_usc_bddBelow {d : ℕ} {Ω : Set (Fin d → ℂ)}
    {v : (Fin d → ℂ) → ℝ} (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω)
    {b₀ : ℝ} (hb₀ : ∀ z ∈ Ω, b₀ ≤ v z) {z w : Fin d → ℂ}
    (hD : (fun ζ : ℂ ↦ z + ζ • w) '' closedBall (0 : ℂ) 1 ⊆ Ω) :
    v z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), v (z + circleMap 0 1 θ • w) := by
  have hv_usc : UpperSemicontinuousOn v Ω := fun x hx y hy ↦ by
    have hev := hv_psh.upperSemicontinuousOn x hx (y : EReal) (EReal.coe_lt_coe_iff.2 hy)
    exact hev.mono fun _ hz ↦ EReal.coe_lt_coe_iff.1 hz
  have hz : z ∈ Ω := hD ⟨0, mem_closedBall_self zero_le_one, by simp⟩
  let D : Set (Fin d → ℂ) := (fun ζ : ℂ ↦ z + ζ • w) '' closedBall (0 : ℂ) 1
  obtain ⟨B, hB⟩ := exists_bound_on_compact_of_usc_on_bddBelow hv_usc hb₀
    ((isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)) hD
  let M : ℝ := max B (v z)
  have hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), v (z + circleMap 0 1 θ • w) ≤ M := fun θ _ ↦
    ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using hB _ (circleMap_mem_disc_image z w θ))).trans
      (le_max_left B (v z))
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hγ_meas : Measurable fun θ : ℝ ↦ v (z + circleMap 0 1 θ • w) := by
    let γ : ℝ → Ω := fun θ ↦ ⟨z + circleMap 0 1 θ • w, hD (circleMap_mem_disc_image z w θ)⟩
    have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
    exact ((upperSemicontinuous_restrict_iff.2 hv_usc).comp hγ).measurable
  have hv_int : Integrable (fun θ : ℝ ↦ v (z + circleMap 0 1 θ • w)) ν :=
    (integrable_const (μ := ν) (c := max B 0)).mono' hγ_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦
        (hB _ (circleMap_mem_disc_image z w θ)).trans (le_max_left B 0))
  have hdef := hv_psh.deficit_lintegral_le hz hD (M := M)
    fun θ hθ ↦ EReal.coe_le_coe_iff.2 (hM_θ θ hθ)
  have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (v (z + circleMap 0 1 θ • w) : EReal)).toENNReal) =
      ENNReal.ofReal (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (M - v (z + circleMap 0 1 θ • w))) := by
    simp_rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrable_const (μ := ν) (c := M)).sub hv_int)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ sub_nonneg.2 (hM_θ θ hθ))).symm
  rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
    ← EReal.coe_sub, EReal.real_coe_toENNReal] at hdef
  have hineq := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (le_max_right B (v z)))).1 hdef
  rw [integral_sub (integrable_const (μ := ν) (c := M)) hv_int, setIntegral_const,
    Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero, smul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at hineq
  linarith

private lemma measurable_indicator_open {d : ℕ} {Ω : Set (Fin d → ℂ)} (hΩ : IsOpen Ω)
    {v : (Fin d → ℂ) → ℝ} (hv_usc : UpperSemicontinuousOn v Ω) :
    Measurable (Ω.indicator v) := by
  classical
  refine measurable_of_Iio fun a ↦ ?_
  have hset : Ω.indicator v ⁻¹' Iio a =
      (Ω ∩ {w ∈ Ω | v w < a}) ∪ (Ωᶜ ∩ {w | (0 : ℝ) < a}) := by
    ext w; by_cases hw : w ∈ Ω <;> simp [hw]
  rw [hset]
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hv_usc a
  have h1 : MeasurableSet (Ω ∩ {w ∈ Ω | v w < a}) := by
    rw [show {w ∈ Ω | v w < a} = Ω ∩ U₀ by rw [← hU₀_eq]; rfl]
    exact (hΩ.inter (hΩ.inter hU₀_open)).measurableSet
  have h2 : MeasurableSet (Ωᶜ ∩ {w : Fin d → ℂ | (0 : ℝ) < a}) := by
    by_cases ha : (0 : ℝ) < a <;> simp [ha, hΩ.measurableSet.compl]
  exact h1.union h2

private lemma integrable_mul_trunc_prod {d : ℕ} {κ vExt : (Fin d → ℂ) → ℝ} {r B₁ : ℝ}
    (hκ_cont : Continuous κ) (hκ_zero : ∀ y, y ∉ closedBall (0 : Fin d → ℂ) r → κ y = 0)
    (hvExt_meas : Measurable vExt) (hvExt_bd : ∀ z, ‖vExt z‖ ≤ max B₁ 0)
    {φ : (Fin d → ℂ) × ℝ → Fin d → ℂ} (hφ_cont : Continuous φ) :
    Integrable (fun p : (Fin d → ℂ) × ℝ ↦ κ p.1 * vExt (φ p))
      ((volume : Measure (Fin d → ℂ)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  obtain ⟨Mκ, hMκ⟩ := (isCompact_closedBall (0 : Fin d → ℂ) r).exists_bound_of_continuousOn
    hκ_cont.continuousOn
  let S_prod : Set ((Fin d → ℂ) × ℝ) := closedBall (0 : Fin d → ℂ) r ×ˢ Set.univ
  have hprod_fin : ((volume : Measure (Fin d → ℂ)).prod ν) S_prod < ⊤ := by
    rw [Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hdom : Integrable (S_prod.indicator fun _ ↦ max Mκ 0 * max B₁ 0)
      ((volume : Measure (Fin d → ℂ)).prod ν) :=
    (integrable_indicator_iff (isClosed_closedBall.measurableSet.prod MeasurableSet.univ)).2
      (integrableOn_const hprod_fin.ne)
  refine hdom.mono' ((hκ_cont.comp continuous_fst).measurable.mul
    (hvExt_meas.comp hφ_cont.measurable)).aestronglyMeasurable (.of_forall fun ⟨y, θ⟩ ↦ ?_)
  by_cases hy : y ∈ closedBall (0 : Fin d → ℂ) r
  · rw [indicator_of_mem (⟨hy, trivial⟩ : (y, θ) ∈ S_prod), norm_mul]
    exact mul_le_mul ((hMκ y hy).trans (le_max_left _ _))
      (hvExt_bd (φ (y, θ))) (norm_nonneg _) (le_max_right _ _)
  · simp [indicator_of_notMem (fun h : (y, θ) ∈ S_prod ↦ hy h.1), hκ_zero y hy]

private lemma exists_contDiff_mollify_fin {d : ℕ} {Ω K : Set (Fin d → ℂ)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {v : (Fin d → ℂ) → ℝ}
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω) {b₀ : ℝ}
    (hb₀ : ∀ z ∈ Ω, b₀ ≤ v z) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ cthickening δ₀ K ⊆ Ω ∧
      ∀ r ∈ Ioo 0 δ₀, ∃ (W : Set (Fin d → ℂ)) (vSm : (Fin d → ℂ) → ℝ),
        IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ ContDiff ℝ ∞ vSm ∧
          IsPlurisubharmonicOn (fun z ↦ (vSm z : EReal)) W ∧
          (∀ z ∈ W, v z ≤ vSm z) ∧
          ∀ z ∈ W, ∀ M : ℝ, (∀ y ∈ closedBall (0 : Fin d → ℂ) r, v (z - y) ≤ M) → vSm z ≤ M := by
  classical
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let δ₀ : ℝ := δ₁ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ₁_pos
  have hδ₀_sub : cthickening δ₀ K ⊆ Ω :=
    (cthickening_mono (by dsimp [δ₀]; linarith) K).trans hδ₁_sub
  refine ⟨δ₀, hδ₀_pos, hδ₀_sub, fun r ⟨hr_pos, _⟩ ↦ ?_⟩
  let W : Set (Fin d → ℂ) := thickening (δ₀ / 2) K
  let K₁ : Set (Fin d → ℂ) := cthickening δ₀ K
  have hW_open : IsOpen W := isOpen_thickening
  have hKW : K ⊆ W := self_subset_thickening (half_pos hδ₀_pos) K
  have hWΩ : W ⊆ Ω := (thickening_subset_cthickening (δ₀ / 2) K).trans
    ((cthickening_mono (by dsimp [δ₀]; linarith) K).trans hδ₀_sub)
  let r_eff : ℝ := min r (δ₀ / 2)
  have hr_eff_pos : 0 < r_eff := lt_min hr_pos (half_pos hδ₀_pos)
  have hv_usc : UpperSemicontinuousOn v Ω := fun x hx y hy ↦ by
    have hev := hv_psh.upperSemicontinuousOn x hx (y : EReal) (EReal.coe_lt_coe_iff.2 hy)
    exact hev.mono fun _ hz ↦ EReal.coe_lt_coe_iff.1 hz
  let vExt : (Fin d → ℂ) → ℝ := K₁.indicator v
  have hvExt_eq : ∀ w ∈ K₁, vExt w = v w := fun w hw ↦ indicator_of_mem hw v
  have hK₁_comp : IsCompact K₁ := hK.cthickening
  have hvExt_meas : Measurable vExt := by
    have heq : vExt = K₁.indicator (Ω.indicator v) := by
      ext w; by_cases hw : w ∈ K₁
      · simp [vExt, indicator_of_mem hw, indicator_of_mem (hδ₀_sub hw)]
      · simp [vExt, indicator_of_notMem hw]
    rw [heq]
    exact (measurable_indicator_open hΩ hv_usc).indicator hK₁_comp.isClosed.measurableSet
  obtain ⟨B₁, hB₁⟩ := exists_bound_on_compact_of_usc_on_bddBelow hv_usc hb₀ hK₁_comp hδ₀_sub
  have hvExt_bd : ∀ w, ‖vExt w‖ ≤ max B₁ 0 := fun w ↦ by
    by_cases hw : w ∈ K₁
    · rw [hvExt_eq w hw]; exact (hB₁ w hw).trans (le_max_left B₁ 0)
    · simp [vExt, indicator_of_notMem hw]
  have hvExt_locInt : LocallyIntegrable vExt (volume : Measure (Fin d → ℂ)) :=
    locallyIntegrable_iff.2 fun S hS ↦
      (integrableOn_const (hs := hS.measure_lt_top.ne) (C := max B₁ 0)).mono'
        hvExt_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem hS.measurableSet fun z _ ↦ hvExt_bd z)
  obtain ⟨κ, hκ_sm, hκ_cpt, hκ_nn, hκ_int, hκ_zero, hκ_rot⟩ :=
    exists_radial_mollifier_fin d hr_eff_pos
  have hκ_intable := hκ_sm.continuous.integrable_of_hasCompactSupport (μ := volume) hκ_cpt
  let vSm : (Fin d → ℂ) → ℝ := κ ⋆[lsmul ℝ ℝ, (volume : Measure (Fin d → ℂ))] vExt
  have hvSm_sm : ContDiff ℝ ∞ vSm := hκ_cpt.contDiff_convolution_left (lsmul ℝ ℝ) hκ_sm hvExt_locInt
  have hvSm_eq : ∀ z, vSm z = ∫ y, κ y * vExt (z - y) ∂(volume : Measure (Fin d → ℂ)) := fun z ↦ by
    simp [vSm, convolution_def]
  have hint_conv (z : Fin d → ℂ) :
      Integrable (fun y ↦ κ y * vExt (z - y)) (volume : Measure (Fin d → ℂ)) := by
    refine (hκ_intable.mul_const (max B₁ 0)).mono'
      (hκ_sm.continuous.measurable.mul
        (hvExt_meas.comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hκ_nn y)]
    exact mul_le_mul_of_nonneg_left (hvExt_bd (z - y)) (hκ_nn y)
  have hshift_K₁ : ∀ z ∈ W, ∀ y ∈ closedBall (0 : Fin d → ℂ) r_eff, z - y ∈ K₁ := fun z hz y hy ↦ by
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hz
    have hdist : dist (z - y) k ≤ δ₀ := by
      calc dist (z - y) k ≤ dist (z - y) z + dist z k := dist_triangle _ _ _
        _ = ‖y‖ + dist z k := by simp [dist_eq_norm]
        _ ≤ δ₀ / 2 + δ₀ / 2 := add_le_add
          ((mem_closedBall_zero_iff.1 hy).trans (min_le_right _ _)) hzk.le
        _ = δ₀ := by ring
    exact mem_cthickening_iff.2 (infEDist_le_edist_of_mem hk |>.trans (by
      simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist))
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  refine ⟨W, vSm, hW_open, hKW, hWΩ, hvSm_sm, ?_, ?_, fun z hz M hM ↦ ?_⟩
  · refine (isPlurisubharmonicOn_coe_iff hvSm_sm.continuous.continuousOn).2 fun z hz w hD ↦ ?_
    let F : (Fin d → ℂ) → ℝ → ℝ := fun y θ ↦ κ y * vExt (z + circleMap 0 1 θ • w - y)
    have hF_int : Integrable (Function.uncurry F) ((volume : Measure (Fin d → ℂ)).prod ν) :=
      integrable_mul_trunc_prod hκ_sm.continuous hκ_zero hvExt_meas hvExt_bd (by fun_prop)
    calc vSm z = ∫ y, κ y * vExt (z - y) ∂(volume : Measure (Fin d → ℂ)) := hvSm_eq z
      _ ≤ ∫ y, (2 * Real.pi)⁻¹ * ∫ θ, F y θ ∂ν ∂(volume : Measure (Fin d → ℂ)) :=
          integral_mono (hint_conv z) (hF_int.integral_prod_left.const_mul _) fun y ↦ by
            by_cases hy : y ∈ closedBall (0 : Fin d → ℂ) r_eff
            · have hD_sub : (fun ζ : ℂ ↦ (z - y) + ζ • w) '' closedBall (0 : ℂ) 1 ⊆ Ω := by
                rintro _ ⟨ζ, hζ, rfl⟩
                have hzy : z + ζ • w - y ∈ K₁ := hshift_K₁ _ (hD ⟨ζ, hζ, rfl⟩) y hy
                dsimp only
                rw [show z - y + ζ • w = z + ζ • w - y by abel]
                exact hδ₀_sub hzy
              have havg := le_circleAverage_on_open_of_usc_bddBelow hv_psh hb₀ hD_sub
              have hfeq : (fun θ : ℝ ↦ F y θ) =
                  fun θ ↦ κ y * v ((z - y) + circleMap 0 1 θ • w) := by
                ext θ
                have hmem : z + circleMap 0 1 θ • w - y ∈ K₁ :=
                  hshift_K₁ _ (hD (circleMap_mem_disc_image z w θ)) y hy
                dsimp only [F]
                rw [hvExt_eq _ hmem,
                  show z + circleMap 0 1 θ • w - y = z - y + circleMap 0 1 θ • w by abel]
              rw [hfeq, integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
                hvExt_eq _ (hshift_K₁ z hz y hy)]
              exact mul_le_mul_of_nonneg_left havg (hκ_nn y)
            · simp [F, hκ_zero y hy]
      _ = (2 * Real.pi)⁻¹ * ∫ θ, ∫ y, F y θ ∂(volume : Measure (Fin d → ℂ)) ∂ν := by
          rw [integral_const_mul, integral_integral_swap hF_int]
      _ = Real.circleAverage (fun ζ ↦ vSm (z + ζ • w)) 0 1 := by
          rw [Real.circleAverage_def, smul_eq_mul,
            intervalIntegral.integral_of_le Real.two_pi_pos.le]
          exact congrArg ((2 * Real.pi)⁻¹ * ·)
            (setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ (hvSm_eq _).symm)
  · intro z hz
    let G : (Fin d → ℂ) → ℝ → ℝ := fun y θ ↦ κ y * vExt (z + circleMap 0 1 θ • (-y))
    have hG_int : Integrable (Function.uncurry G) ((volume : Measure (Fin d → ℂ)).prod ν) :=
      integrable_mul_trunc_prod hκ_sm.continuous hκ_zero hvExt_meas hvExt_bd (by fun_prop)
    have hrot_eq (θ : ℝ) : ∫ y, G y θ ∂(volume : Measure (Fin d → ℂ)) = vSm z := by
      rw [hvSm_eq z, ← (measurePreserving_circleRotMeasEquivFin d θ).integral_comp'
        (g := fun y : Fin d → ℂ ↦ κ y * vExt (z - y))]
      exact integral_congr_ae (.of_forall fun y ↦ by
        change κ y * vExt (z + circleMap 0 1 θ • (-y)) =
          κ (circleMap 0 1 θ • y) * vExt (z - circleMap 0 1 θ • y)
        rw [hκ_rot θ y, smul_neg, ← sub_eq_add_neg])
    calc v z = ∫ y, κ y * v z ∂(volume : Measure (Fin d → ℂ)) := by
          rw [integral_mul_const, hκ_int, one_mul]
      _ ≤ ∫ y, (2 * Real.pi)⁻¹ * ∫ θ, G y θ ∂ν ∂(volume : Measure (Fin d → ℂ)) :=
          integral_mono (hκ_intable.mul_const _) (hG_int.integral_prod_left.const_mul _) fun y ↦ by
            by_cases hy : y ∈ closedBall (0 : Fin d → ℂ) r_eff
            · have hrot_mem (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
                  -(ζ • (-y)) ∈ closedBall (0 : Fin d → ℂ) r_eff := by
                rw [mem_closedBall_zero_iff, norm_neg, norm_smul, norm_neg]
                exact (mul_le_of_le_one_left (norm_nonneg y)
                  (mem_closedBall_zero_iff.1 hζ)).trans (mem_closedBall_zero_iff.1 hy)
              have hD_y : (fun ζ : ℂ ↦ z + ζ • (-y)) '' closedBall (0 : ℂ) 1 ⊆ Ω := by
                rintro _ ⟨ζ, hζ, rfl⟩
                have hmem := hshift_K₁ z hz (-(ζ • (-y))) (hrot_mem ζ hζ)
                rw [sub_neg_eq_add] at hmem
                exact hδ₀_sub hmem
              have havg := le_circleAverage_on_open_of_usc_bddBelow hv_psh hb₀ hD_y
              have hfeq : (fun θ : ℝ ↦ G y θ) = fun θ ↦ κ y * v (z + circleMap 0 1 θ • (-y)) := by
                ext θ
                have hmem := hshift_K₁ z hz (-(circleMap 0 1 θ • (-y)))
                  (hrot_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)))
                rw [sub_neg_eq_add] at hmem
                dsimp only [G]; rw [hvExt_eq _ hmem]
              rw [hfeq, integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc]
              exact mul_le_mul_of_nonneg_left havg (hκ_nn y)
            · simp [G, hκ_zero y hy]
      _ = (2 * Real.pi)⁻¹ * ∫ θ, ∫ y, G y θ ∂(volume : Measure (Fin d → ℂ)) ∂ν := by
          rw [integral_const_mul, integral_integral_swap hG_int]
      _ = vSm z := by
          simp_rw [hrot_eq]
          rw [setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero,
            smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  · rw [hvSm_eq z]
    calc ∫ y, κ y * vExt (z - y) ∂(volume : Measure (Fin d → ℂ))
        ≤ ∫ y, κ y * M ∂(volume : Measure (Fin d → ℂ)) :=
          integral_mono (hint_conv z) (hκ_intable.mul_const _) fun y ↦ by
            by_cases hy : y ∈ closedBall (0 : Fin d → ℂ) r_eff
            · rw [hvExt_eq _ (hshift_K₁ z hz y hy)]
              exact mul_le_mul_of_nonneg_left
                (hM y (closedBall_subset_closedBall (min_le_left _ _) hy)) (hκ_nn y)
            · rw [hκ_zero y hy, zero_mul, zero_mul]
      _ = M := by rw [integral_mul_const, hκ_int, one_mul]

/-- **Local `C^∞` mollifier approximation of bounded-below plurisubharmonic functions.**
Let `V` be a finite-dimensional complex normed space, `K ⊆ Ω ⊆ V` with `Ω` open and `K` compact,
and `v : V → ℝ` bounded below by `b₀` on `Ω` with `z ↦ (v z : EReal)` plurisubharmonic on `Ω`.
Then there exists `δ₀ > 0` with `Metric.cthickening δ₀ K ⊆ Ω` such that for every `r ∈ (0, δ₀)`,
there exist an open neighborhood `W` (`K ⊆ W ⊆ Ω`) and `vSm : V → ℝ` of class `C^∞` and
plurisubharmonic on `W` satisfying `v z ≤ vSm z` on `W` and the local supremum bound
`vSm z ≤ M` whenever `v ≤ M` on `Metric.closedBall z r`. -/
theorem exists_contDiff_isPlurisubharmonicOn_approx_of_bddBelow {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Ω K : Set V}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {v : V → ℝ} {b₀ : ℝ}
    (hb₀ : ∀ z ∈ Ω, b₀ ≤ v z) (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ cthickening δ₀ K ⊆ Ω ∧
      ∀ r ∈ Ioo 0 δ₀, ∃ (W : Set V) (vSm : V → ℝ),
        IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ ContDiff ℝ ∞ vSm ∧
          IsPlurisubharmonicOn (fun z ↦ (vSm z : EReal)) W ∧ (∀ z ∈ W, v z ≤ vSm z) ∧
          ∀ z ∈ W, ∀ M : ℝ, (∀ w ∈ closedBall z r, v w ≤ M) → vSm z ≤ M := by
  let d := Module.finrank ℂ V
  let e : V ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ V).equivFunL
  let C_e : ℝ := ‖(e : V →L[ℂ] (Fin d → ℂ))‖ + 1
  let C_inv : ℝ := ‖(e.symm : (Fin d → ℂ) →L[ℂ] V)‖ + 1
  have hC_e_pos : 0 < C_e := by positivity
  have hC_inv_pos : 0 < C_inv := by positivity
  have he_open : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ
  have he_comp : IsCompact (e '' K) := hK.image e.continuous
  have he_sub : e '' K ⊆ e '' Ω := image_mono hKΩ
  have he_psh : IsPlurisubharmonicOn (fun y ↦ (v (e.symm y) : EReal)) (e '' Ω) := by
    have hp := hv_psh.comp_continuousLinearMap (e.symm : (Fin d → ℂ) →L[ℂ] V)
    have hpre : (e.symm : (Fin d → ℂ) →L[ℂ] V) ⁻¹' Ω = e '' Ω := by
      ext y
      exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rwa [hpre] at hp
  have hb₀' : ∀ y ∈ e '' Ω, b₀ ≤ v (e.symm y) := by
    rintro y ⟨z, hz, rfl⟩; simpa using hb₀ z hz
  obtain ⟨δ_fin, hδ_fin_pos, hδ_fin_sub, happrox⟩ :=
    exists_contDiff_mollify_fin he_open he_comp he_sub he_psh hb₀'
  let δ₀ : ℝ := δ_fin / C_e
  have hδ₀_pos : 0 < δ₀ := div_pos hδ_fin_pos hC_e_pos
  have hcthick : cthickening δ₀ K ⊆ Ω := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · intro z hz
      obtain ⟨k, hk, hinf⟩ := hK.exists_infEDist_eq_edist hKne z
      have hzk : edist z k ≤ ENNReal.ofReal δ₀ := hinf ▸ mem_cthickening_iff.1 hz
      have hed : edist (e z) (e k) ≤ ENNReal.ofReal δ_fin := by
        rw [edist_dist, dist_eq_norm, ← map_sub]
        have hzk' : ‖z - k‖ ≤ δ₀ := by
          rw [edist_dist, dist_eq_norm] at hzk
          exact (ENNReal.ofReal_le_ofReal_iff hδ₀_pos.le).1 hzk
        have hn : ‖e (z - k)‖ ≤ δ_fin := by
          calc ‖e (z - k)‖ ≤ ‖(e : V →L[ℂ] (Fin d → ℂ))‖ * ‖z - k‖ :=
                e.toContinuousLinearMap.le_opNorm _
            _ ≤ C_e * δ₀ := mul_le_mul (by linarith) hzk' (norm_nonneg _) hC_e_pos.le
            _ = δ_fin := by dsimp [δ₀]; field_simp [hC_e_pos.ne']
        exact ENNReal.ofReal_le_ofReal hn
      have hdist_fin : e z ∈ cthickening δ_fin (e '' K) :=
        mem_cthickening_iff.2 ((infEDist_le_edist_of_mem (mem_image_of_mem e hk)).trans hed)
      obtain ⟨w, hw, hew⟩ := hδ_fin_sub hdist_fin
      simpa [e.injective hew] using hw
  refine ⟨δ₀, hδ₀_pos, hcthick, fun r ⟨hr_pos, _⟩ ↦ ?_⟩
  let r' : ℝ := min (r / C_inv) (δ_fin / 2)
  have hr'_mem : r' ∈ Ioo 0 δ_fin := ⟨lt_min (div_pos hr_pos hC_inv_pos) (half_pos hδ_fin_pos),
    (min_le_right _ _).trans_lt (half_lt_self hδ_fin_pos)⟩
  obtain ⟨W_fin, vSm_fin, hW_open, hKW, hWΩ, hvSm_sm, hvSm_psh, hge, hle⟩ := happrox r' hr'_mem
  refine ⟨e ⁻¹' W_fin, fun z ↦ vSm_fin (e z), hW_open.preimage e.continuous,
    fun z hz ↦ hKW ⟨z, hz, rfl⟩, fun z hz ↦ by
      obtain ⟨w, hw, hew⟩ := hWΩ hz; simpa [e.injective hew] using hw,
    hvSm_sm.comp (e.contDiff.restrict_scalars ℝ), ?_, fun z hz ↦ by simpa using hge (e z) hz,
    fun z hz M hM ↦ ?_⟩
  · simpa using hvSm_psh.comp_continuousLinearMap (e : V →L[ℂ] (Fin d → ℂ))
  · refine hle (e z) hz M fun y hy ↦ ?_
    have hw_mem : z - e.symm y ∈ closedBall z r := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      calc ‖e.symm y‖ ≤ ‖(e.symm : (Fin d → ℂ) →L[ℂ] V)‖ * ‖y‖ :=
            e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ C_inv * (r / C_inv) := mul_le_mul (by linarith)
          ((mem_closedBall_zero_iff.1 hy).trans (min_le_left _ _)) (norm_nonneg _) hC_inv_pos.le
        _ = r := by field_simp [hC_inv_pos.ne']
    simpa [map_sub] using hM (z - e.symm y) hw_mem

end LocalMollification

/-! ### General holomorphic pullback and biholomorphic invariance -/

section HolomorphicPullback

private lemma deficit_lintegral_le_of_tendsto_of_bdd {g : ℝ → ℝ} {g₀ b_ub : ℝ}
    {f : ℕ → ℝ → ℝ} {f₀ : ℕ → ℝ} (hf_cont : ∀ k, Continuous (f k))
    (hf_le_ub : ∀ k θ, f k θ ≤ b_ub) (hg₀_le_ub : g₀ ≤ b_ub)
    (hf_avg : ∀ k, f₀ k ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ)
    (hg₀_le_f₀ : ∀ k, g₀ ≤ f₀ k)
    (htend : ∀ θ, Tendsto (fun k ↦ f k θ) atTop (𝓝 (g θ)))
    (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), (g θ : EReal) ≤ (M : EReal)) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ((M : EReal) - (g θ : EReal)).toENNReal) ≤
      ((M : EReal) - (g₀ : EReal)).toENNReal := by
  let M' : ℝ := max M b_ub
  let Δ : ℝ := M' - M
  have hΔ : 0 ≤ Δ := sub_nonneg.2 (le_max_left M b_ub)
  have hb_M' : b_ub ≤ M' := le_max_right M b_ub
  have hg₀_M' : 0 ≤ M' - g₀ := sub_nonneg.2 (hg₀_le_ub.trans hb_M')
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let F : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦ ENNReal.ofReal (M' - f k θ)
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦
    (ENNReal.continuous_ofReal.comp (continuous_const.sub (hf_cont k))).measurable
  have hF_bound : ∀ k, ∫⁻ θ, F k θ ∂ν ≤ ENNReal.ofReal (2 * Real.pi * (M' - g₀)) := fun k ↦ by
    have hint : IntervalIntegrable (fun θ ↦ M' - f k θ) volume 0 (2 * Real.pi) :=
      (continuous_const.sub (hf_cont k)).intervalIntegrable 0 (2 * Real.pi)
    have hnn : ∀ᵐ θ ∂ν, 0 ≤ M' - f k θ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦
        sub_nonneg.2 ((hf_le_ub k θ).trans hb_M')
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have havg1 : g₀ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ :=
      (hg₀_le_f₀ k).trans (hf_avg k)
    have hmul : 2 * Real.pi * g₀ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ := by
      have := mul_le_mul_of_nonneg_left havg1 Real.two_pi_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at this
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hf_cont k).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  have hliminf_le : ∫⁻ θ, liminf (fun k ↦ F k θ) atTop ∂ν ≤
      ENNReal.ofReal (2 * Real.pi * (M' - g₀)) :=
    (MeasureTheory.lintegral_liminf_le hF_meas).trans
      (Filter.liminf_le_of_frequently_le (Eventually.of_forall hF_bound).frequently)
  have hlim_eq : ∀ θ, liminf (fun k ↦ F k θ) atTop = ENNReal.ofReal (M' - g θ) := fun θ ↦
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (htend θ))).liminf_eq
  simp_rw [hlim_eq] at hliminf_le
  have hm_top : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ, ENNReal.ofReal (M' - g θ) ∂ν) ≤ ENNReal.ofReal (M' - g₀) := by
    calc (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ, ENNReal.ofReal (M' - g θ) ∂ν
        ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (2 * Real.pi * (M' - g₀)) :=
          mul_le_mul_of_nonneg_left hliminf_le zero_le
      _ = ENNReal.ofReal (M' - g₀) := by
          rw [ENNReal.ofReal_mul Real.two_pi_pos.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
  have hsplit : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (M' - g θ) = ENNReal.ofReal (M - g θ) + ENNReal.ofReal Δ := fun θ hθ ↦ by
    have hgM : 0 ≤ M - g θ := sub_nonneg.2 (EReal.coe_le_coe_iff.1 (hM θ hθ))
    rw [← ENNReal.ofReal_add hgM hΔ]
    congr 1; dsimp [Δ]; ring
  have hg_sub_meas : Measurable fun θ : ℝ ↦ ENNReal.ofReal (M - g θ) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.sub hg_meas)
  have hsplit_int : (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ, ENNReal.ofReal (M' - g θ) ∂ν =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ((M : EReal) - (g θ : EReal)).toENNReal) +
        ENNReal.ofReal Δ := by
    have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (g θ : EReal)).toENNReal = ENNReal.ofReal (M - g θ) := fun θ _ ↦ by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [setLIntegral_congr_fun measurableSet_Ioc hsplit,
      lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
      mul_add, mul_comm (ENNReal.ofReal Δ), ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_mul, ← setLIntegral_congr_fun measurableSet_Ioc hpt]
  have hrhs_le : ENNReal.ofReal (M' - g₀) ≤
      ((M : EReal) - (g₀ : EReal)).toENNReal + ENNReal.ofReal Δ := by
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    by_cases hMg₀ : g₀ ≤ M
    · rw [← ENNReal.ofReal_add (sub_nonneg.2 hMg₀) hΔ]
      exact ENNReal.ofReal_le_ofReal (by dsimp [Δ]; linarith)
    · have hleΔ : M' - g₀ ≤ Δ := by dsimp [Δ]; linarith
      exact (ENNReal.ofReal_le_ofReal hleΔ).trans le_add_self
  rw [hsplit_int] at hm_top
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hm_top.trans hrhs_le)

private lemma isPlurisubharmonicOn_comp_differentiableOn_of_bddBelow
    {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {v : V → ℝ} {U : Set V} {U₀ : Set W} {f : W → V} {b₀ : ℝ}
    (hU₀ : IsOpen U₀) (hU : IsOpen U) (hb₀ : ∀ x ∈ U, b₀ ≤ v x)
    (hv_psh : IsPlurisubharmonicOn (fun x ↦ (v x : EReal)) U)
    (hf : DifferentiableOn ℂ f U₀) (hmaps : MapsTo f U₀ U) :
    IsPlurisubharmonicOn (fun z ↦ (v (f z) : EReal)) U₀ := by
  classical
  have hv_usc : UpperSemicontinuousOn v U := fun x hx y hy ↦
    (hv_psh.upperSemicontinuousOn x hx (y : EReal) (EReal.coe_lt_coe_iff.2 hy)).mono
      fun _ hz ↦ EReal.coe_lt_coe_iff.1 hz
  have hcomp_usc : UpperSemicontinuousOn (fun z ↦ (v (f z) : EReal)) U₀ :=
    hv_psh.upperSemicontinuousOn.comp hf.continuousOn hmaps
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _, hcomp_usc, fun z _ w hD M hM ↦ ?_⟩
  let γ : ℂ → V := fun ζ ↦ f (z + ζ • w)
  let S : Set ℂ := {ζ : ℂ | z + ζ • w ∈ U₀}
  have hS_open : IsOpen S := hU₀.preimage (by fun_prop)
  have hD_S : closedBall (0 : ℂ) 1 ⊆ S := fun ζ hζ ↦ hD ⟨ζ, hζ, rfl⟩
  have hγ_maps : MapsTo γ S U := fun ζ hζ ↦ hmaps hζ
  have hγ_diff : DifferentiableOn ℂ γ S :=
    hf.comp ((differentiableOn_const z).add (differentiableOn_id.smul_const w)) fun _ hζ ↦ hζ
  let K : Set V := γ '' closedBall (0 : ℂ) 1
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hγ_diff.continuousOn.mono hD_S)
  have hK_sub : K ⊆ U := by rintro _ ⟨ζ, hζ, rfl⟩; exact hγ_maps (hD_S hζ)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub, happrox⟩ :=
    exists_contDiff_isPlurisubharmonicOn_approx_of_bddBelow hU hK hK_sub hb₀ hv_psh
  let K₁ : Set V := cthickening (δ₀ / 2) K
  have hK₁_sub : K₁ ⊆ U := (cthickening_mono (by linarith) K).trans hδ₀_sub
  obtain ⟨B, hB⟩ := exists_bound_on_compact_of_usc_on_bddBelow hv_usc hb₀ hK.cthickening hK₁_sub
  let b_ub : ℝ := max B (v (γ 0))
  let r : ℕ → ℝ := fun k ↦ δ₀ / (2 * ((k : ℝ) + 2))
  have hr_mem : ∀ k : ℕ, r k ∈ Ioo 0 δ₀ := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hr_half : ∀ k : ℕ, r k ≤ δ₀ / 2 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp [r]
    exact div_le_div_of_nonneg_left hδ₀_pos.le (by positivity) (by nlinarith)
  choose W_k vSm_k hW_open hKW hWΩ hvSm_sm hvSm_psh hge hle using
    fun k ↦ happrox (r k) (hr_mem k)
  let f_seq : ℕ → ℝ → ℝ := fun k θ ↦ vSm_k k (γ (circleMap 0 1 θ))
  let f₀_seq : ℕ → ℝ := fun k ↦ vSm_k k (γ 0)
  let g : ℝ → ℝ := fun θ ↦ v (γ (circleMap 0 1 θ))
  have hγ_circle_cont : Continuous fun θ : ℝ ↦ γ (circleMap 0 1 θ) :=
    (hγ_diff.continuousOn.mono hD_S).comp_continuous (by fun_prop)
      fun θ ↦ sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)
  have hf_seq_cont : ∀ k, Continuous (f_seq k) := fun k ↦
    (hvSm_sm k).continuous.comp hγ_circle_cont
  have hf_seq_ub : ∀ k θ, f_seq k θ ≤ b_ub := fun k θ ↦ by
    have hmem_K : γ (circleMap 0 1 θ) ∈ K :=
      ⟨circleMap 0 1 θ, sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ), rfl⟩
    refine hle k _ (hKW k hmem_K) b_ub fun y hy ↦ ?_
    have hy_dist : edist y (γ (circleMap 0 1 θ)) ≤ ENNReal.ofReal (δ₀ / 2) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((mem_closedBall.1 hy).trans (hr_half k))
    have hy_K₁ : y ∈ K₁ := mem_cthickening_iff.2 ((infEDist_le_edist_of_mem hmem_K).trans hy_dist)
    have hy_abs : |v y| ≤ B := by simpa only [Real.norm_eq_abs] using hB y hy_K₁
    exact (le_abs_self (v y)).trans (hy_abs.trans (le_max_left B _))
  have hf_seq_avg : ∀ k, f₀_seq k ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f_seq k θ := fun k ↦ by
    let O : Set ℂ := S ∩ γ ⁻¹' W_k k
    have hO_open : IsOpen O := (hγ_diff.continuousOn).isOpen_inter_preimage hS_open (hW_open k)
    have hD_O : closedBall (0 : ℂ) 1 ⊆ O := fun ζ hζ ↦ ⟨hD_S hζ, hKW k ⟨ζ, hζ, rfl⟩⟩
    have hγ_c2 : ContDiffOn ℂ 2 γ O :=
      ((hγ_diff.mono inter_subset_left).contDiffOn_of_finiteDimensional hO_open)
    have hvγ_c2 : ContDiffOn ℝ 2 (vSm_k k ∘ γ) O :=
      ((hvSm_sm k).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contDiffOn
        (hγ_c2.restrict_scalars ℝ)
    have hvγ_psh : IsPlurisubharmonicOn (fun ζ ↦ (((vSm_k k ∘ γ) ζ : ℝ) : EReal)) O := by
      refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hO_open hvγ_c2).2 fun ζ hζ a ↦ ?_
      have hcomp := TauCeti.leviForm_comp_apply
        ((hvSm_sm k).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
        (hγ_c2.contDiffAt (hO_open.mem_nhds hζ)) a a
      rw [hcomp]
      have hlevi_w := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg (hW_open k)
        ((hvSm_sm k).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn).1
          (hvSm_psh k) (γ ζ) hζ.2 (fderiv ℂ γ ζ a)
      exact hlevi_w
    have havg := hvγ_psh.le_circleAverage hvγ_c2.continuousOn
      (hD_O (mem_closedBall_self zero_le_one)) (v := (1 : ℂ))
      (fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ hD_O (by simpa using hξ))
    simpa [f₀_seq, f_seq, Real.circleAverage_def, smul_eq_mul] using havg
  have hg₀_le_f₀ : ∀ k, v (γ 0) ≤ f₀_seq k := fun k ↦
    hge k (γ 0) (hKW k ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
  have htend : ∀ θ, Tendsto (fun k ↦ f_seq k θ) atTop (𝓝 (g θ)) := fun θ ↦ by
    have hxK : γ (circleMap 0 1 θ) ∈ K :=
      ⟨circleMap 0 1 θ, sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ), rfl⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ, hρ_pos, hρ_lt⟩ := Metric.mem_nhdsWithin_iff.1
      (hv_usc _ (hK_sub hxK) (g θ + ε / 2) (by dsimp [g]; linarith))
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_U⟩ := Metric.isOpen_iff.1 hU _ (hK_sub hxK)
    let ρ' : ℝ := min (ρ / 2) (ρ₀ / 2)
    have hρ'_pos : 0 < ρ' := lt_min (half_pos hρ_pos) (half_pos hρ₀_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt (δ₀ / (2 * ρ'))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hrk_le : r k ≤ ρ' := by
      dsimp [r]
      have hN' : δ₀ / (2 * ρ') < (k : ℝ) + 2 := hN.trans_le (by
        have : (N : ℝ) ≤ k := Nat.cast_le.2 hk; linarith)
      rw [div_lt_iff₀ (by positivity)] at hN'
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hle_k : f_seq k θ ≤ g θ + ε / 2 := by
      refine hle k _ (hKW k hxK) (g θ + ε / 2) fun y hy ↦ ?_
      have hy_dist : dist y (γ (circleMap 0 1 θ)) ≤ ρ' := (mem_closedBall.1 hy).trans hrk_le
      have hy_U : y ∈ U :=
        hρ₀_U (hy_dist.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₀_pos)))
      have hy_rho : dist y (γ (circleMap 0 1 θ)) < ρ :=
        hy_dist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ_pos))
      exact (hρ_lt ⟨by simpa [mem_ball] using hy_rho, hy_U⟩).le
    have hge_k : g θ ≤ f_seq k θ := hge k _ (hKW k hxK)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hg_meas : Measurable g := by
    let γU : ℝ → U := fun θ ↦ ⟨γ (circleMap 0 1 θ), hγ_maps (hD_S
      (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)))⟩
    have hγU : Continuous γU := Continuous.subtype_mk hγ_circle_cont _
    exact ((upperSemicontinuous_restrict_iff.2 hv_usc).comp hγU).measurable
  have hres := deficit_lintegral_le_of_tendsto_of_bdd hf_seq_cont hf_seq_ub (le_max_right B _)
    hf_seq_avg hg₀_le_f₀ htend hg_meas fun θ hθ ↦ by
      simpa [g, γ] using hM θ hθ
  simpa [γ, g] using hres

/-- **Holomorphic pullback of plurisubharmonic functions.** Let `U₀ ⊆ W` and `U ⊆ V` be open
sets in complex normed spaces with `V` finite-dimensional. If `f : W → V` is complex
differentiable on `U₀` mapping `U₀` into `U`, and `u : V → EReal` is plurisubharmonic on `U`, then
`z ↦ u (f z)` is plurisubharmonic on `U₀`. -/
theorem IsPlurisubharmonicOn.comp_differentiableOn
    {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {u : V → EReal} {U : Set V} {U₀ : Set W} {f : W → V}
    (hU₀ : IsOpen U₀) (hU : IsOpen U) (hu : IsPlurisubharmonicOn u U)
    (hf : DifferentiableOn ℂ f U₀) (hmaps : MapsTo f U₀ U) :
    IsPlurisubharmonicOn (fun z ↦ u (f z)) U₀ := by
  let v : ℕ → V → ℝ := fun n x ↦ (u x ⊔ (-(n : ℝ) : EReal)).toReal
  have hv_eq : ∀ n, ∀ x ∈ U, (v n x : EReal) = u x ⊔ (-(n : ℝ) : EReal) := by
    intro n x hx
    refine EReal.coe_toReal ?_ ?_
    · exact (sup_lt_iff.2 ⟨hu.lt_top hx, EReal.coe_lt_top _⟩).ne
    · exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) le_sup_right)
  have hv_psh : ∀ n, IsPlurisubharmonicOn (fun x ↦ (v n x : EReal)) U := fun n ↦
    (hu.sup (isPlurisubharmonicOn_coe_const (-(n : ℝ)) U)).congr fun x hx ↦ (hv_eq n x hx).symm
  have hv_pull : ∀ n, IsPlurisubharmonicOn (fun z ↦ (v n (f z) : EReal)) U₀ := fun n ↦
    isPlurisubharmonicOn_comp_differentiableOn_of_bddBelow (b₀ := -(n : ℝ)) hU₀ hU
      (fun x hx ↦ EReal.coe_le_coe_iff.1 (le_sup_right.trans_eq (hv_eq n x hx).symm))
      (hv_psh n) hf hmaps
  have hv_anti : ∀ n, ∀ z ∈ U₀, (v (n + 1) (f z) : EReal) ≤ (v n (f z) : EReal) := by
    intro n z hz
    rw [hv_eq (n + 1) _ (hmaps hz), hv_eq n _ (hmaps hz)]
    exact sup_le_sup_left (EReal.coe_le_coe_iff.2 (by push_cast; linarith)) _
  have hv_iInf : ∀ z ∈ U₀, (⨅ n : ℕ, (v n (f z) : EReal)) = u (f z) := by
    intro z hz
    refine le_antisymm ?_ (le_iInf fun n ↦ ?_)
    · rcases eq_bot_or_bot_lt (u (f z)) with hbot | hbot
      · rw [hbot]
        refine le_of_not_gt fun hgt ↦ ?_
        have htop : (⨅ n : ℕ, (v n (f z) : EReal)) < ⊤ :=
          (iInf_le (fun k : ℕ ↦ (v k (f z) : EReal)) 0).trans_lt (EReal.coe_lt_top _)
        lift ⨅ n : ℕ, (v n (f z) : EReal) to ℝ using ⟨htop.ne, hgt.ne'⟩ with r hr
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        have hlt : (v n (f z) : EReal) < ⨅ k : ℕ, (v k (f z) : EReal) := by
          rw [← hr, hv_eq n _ (hmaps hz), hbot, bot_sup_eq]
          exact_mod_cast (by linarith : -(n : ℝ) < r)
        exact hlt.not_ge (iInf_le (fun k : ℕ ↦ (v k (f z) : EReal)) n)
      · lift u (f z) to ℝ using ⟨(hu.lt_top (hmaps hz)).ne, hbot.ne'⟩ with r hr
        obtain ⟨n, hn⟩ := exists_nat_ge (-r)
        have hvn : (v n (f z) : EReal) = (r : EReal) := by
          rw [hv_eq n _ (hmaps hz), ← hr, sup_eq_left.2]
          exact_mod_cast (by linarith : -(n : ℝ) ≤ r)
        exact (iInf_le (fun k : ℕ ↦ (v k (f z) : EReal)) n).trans_eq hvn
    · rw [hv_eq n _ (hmaps hz)]; exact le_sup_left
  exact (isPlurisubharmonicOn_iInf_of_antitone hv_pull hv_anti).congr hv_iInf

/-- **Biholomorphic invariance of plurisubharmonicity.** For a `PartialBiholomorphism` `e`
between finite-dimensional complex normed spaces and an open subset `Ω ⊆ e.source`, `u ∘ e.symm`
is plurisubharmonic on `e '' Ω` if and only if `u` is plurisubharmonic on `Ω`. -/
theorem PartialBiholomorphism.isPlurisubharmonicOn_comp_symm_iff
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    (e : PartialBiholomorphism E₁ E₂) {u : E₁ → EReal} {Ω : Set E₁}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ e.source) :
    IsPlurisubharmonicOn (u ∘ e.symm) (e '' Ω) ↔ IsPlurisubharmonicOn u Ω := by
  have heΩ_open : IsOpen (e '' Ω) := by
    simpa using (e.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source hΩ_sub).2 hΩ
  have he_maps : MapsTo e Ω (e '' Ω) := mapsTo_image e Ω
  have he_symm_maps : MapsTo e.symm (e '' Ω) Ω := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [e.left_inv (hΩ_sub hz)] using hz
  constructor
  · intro h
    refine (IsPlurisubharmonicOn.comp_differentiableOn (u := u ∘ e.symm) (f := e)
      hΩ heΩ_open h (e.differentiableOn.mono hΩ_sub) he_maps).congr fun z hz ↦ ?_
    simp [e.left_inv (hΩ_sub hz)]
  · intro hu
    exact IsPlurisubharmonicOn.comp_differentiableOn (u := u) (f := e.symm)
      heΩ_open hΩ hu
      (e.differentiableOn_symm.mono (image_subset_iff.2 fun z hz ↦ e.map_source (hΩ_sub hz)))
      he_symm_maps

private lemma isStrictlyPlurisubharmonicOn_comp_symm_of
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (f : PartialBiholomorphism A B) {ψ : A → EReal} {S : Set A}
    (hS : IsOpen S) (hS_sub : S ⊆ f.source) (hψ : IsStrictlyPlurisubharmonicOn ψ S) :
    IsStrictlyPlurisubharmonicOn (ψ ∘ f.symm) (f '' S) := by
  classical
  rcases hψ with ⟨hψ_psh, ⟨a₀, ha₀, hne⟩, hpert⟩
  refine ⟨(f.isPlurisubharmonicOn_comp_symm_iff hS hS_sub).2 hψ_psh,
    ⟨f a₀, mem_image_of_mem _ ha₀, by simpa [f.left_inv (hS_sub ha₀)] using hne⟩,
    fun θ hθ hcomp hsupp ↦ ?_⟩
  let K : Set B := tsupport θ
  have hK_comp : IsCompact K := hcomp.isCompact
  have hK_sub : K ⊆ f.target := hsupp.trans (by
    rintro _ ⟨a, ha, rfl⟩; exact f.map_source (hS_sub ha))
  let K' : Set A := f.symm '' K
  have hK'_comp : IsCompact K' :=
    hK_comp.image_of_continuousOn (f.differentiableOn_symm.continuousOn.mono hK_sub)
  have hK'_sub : K' ⊆ S := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hsupp hb
    simpa [f.left_inv (hS_sub ha)] using ha
  let θ' : A → ℝ := fun a ↦ if a ∈ S then θ (f a) else 0
  have hθ'_sm : ContDiff ℝ ∞ θ' := by
    refine contDiff_iff_contDiffAt.2 fun a ↦ ?_
    by_cases ha : a ∈ S
    · have hf_sm : ContDiffOn ℂ ∞ f S :=
        (f.differentiableOn.mono hS_sub).contDiffOn_of_finiteDimensional hS
      have hloc : θ' =ᶠ[𝓝 a] fun x ↦ θ (f x) :=
        Filter.mem_of_superset (hS.mem_nhds ha) fun x hx ↦ by simp [θ', hx]
      exact ((hθ.contDiffAt.comp a
        ((hf_sm.restrict_scalars ℝ).contDiffAt (hS.mem_nhds ha)))).congr_of_eventuallyEq hloc
    · have haK' : a ∉ K' := fun h ↦ ha (hK'_sub h)
      have hloc : θ' =ᶠ[𝓝 a] 0 := by
        filter_upwards [hK'_comp.isClosed.isOpen_compl.mem_nhds haK'] with x hx
        by_cases hxS : x ∈ S
        · have hfxK : f x ∉ K := fun h ↦ hx ⟨f x, h, f.left_inv (hS_sub hxS)⟩
          simp [θ', hxS, image_eq_zero_of_notMem_tsupport hfxK]
        · simp [θ', hxS]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  have hθ'_supp_sub : Function.support θ' ⊆ K' := by
    intro a ha
    by_cases haS : a ∈ S
    · have hθ_ne : θ (f a) ≠ 0 := by simpa [θ', haS] using ha
      exact ⟨f a, subset_tsupport θ hθ_ne, f.left_inv (hS_sub haS)⟩
    · exact absurd (by simp [θ', haS] : θ' a = 0) ha
  have hθ'_comp : HasCompactSupport θ' :=
    HasCompactSupport.of_support_subset_isCompact hK'_comp hθ'_supp_sub
  have hθ'_tsupp : tsupport θ' ⊆ S :=
    (closure_minimal hθ'_supp_sub hK'_comp.isClosed).trans hK'_sub
  obtain ⟨ε₀, hε₀, hpert'⟩ := hpert θ' hθ'_sm hθ'_comp hθ'_tsupp
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hpull := (f.isPlurisubharmonicOn_comp_symm_iff hS hS_sub).2 (hpert' ε hε)
  refine hpull.congr ?_
  rintro _ ⟨a, ha, rfl⟩
  simp [θ', f.left_inv (hS_sub ha), ha]

/-- **Biholomorphic invariance of strict plurisubharmonicity.** For a `PartialBiholomorphism` `e`
between finite-dimensional complex normed spaces and an open subset `Ω ⊆ e.source`,
`φ ∘ e.symm` is strictly plurisubharmonic on `e '' Ω` if and only if `φ` is strictly
plurisubharmonic on `Ω`. -/
theorem PartialBiholomorphism.isStrictlyPlurisubharmonicOn_comp_symm_iff
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    (e : PartialBiholomorphism E₁ E₂) {φ : E₁ → EReal} {Ω : Set E₁}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ e.source) :
    IsStrictlyPlurisubharmonicOn (φ ∘ e.symm) (e '' Ω) ↔ IsStrictlyPlurisubharmonicOn φ Ω := by
  have heΩ_open : IsOpen (e '' Ω) := by
    simpa using (e.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source hΩ_sub).2 hΩ
  have heΩ_sub : e '' Ω ⊆ e.symm.source := by
    rw [e.symm_source]
    rintro _ ⟨z, hz, rfl⟩; exact e.map_source (hΩ_sub hz)
  refine ⟨fun h ↦ ?_, fun h ↦ isStrictlyPlurisubharmonicOn_comp_symm_of e hΩ hΩ_sub h⟩
  have h1 := isStrictlyPlurisubharmonicOn_comp_symm_of e.symm heΩ_open heΩ_sub h
  have himg : e.symm '' (e '' Ω) = Ω := by
    ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [e.left_inv (hΩ_sub hw)] using hw
    · intro hz; exact ⟨e z, mem_image_of_mem _ hz, e.left_inv (hΩ_sub hz)⟩
  rw [himg] at h1
  refine h1.congr fun z hz ↦ ?_
  simp [e.left_inv (hΩ_sub hz)]

/-- **Biholomorphic invariance of strict plurisubharmonicity near a point.** -/
theorem PartialBiholomorphism.isStrictlyPlurisubharmonicNear_comp_symm_iff
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    (e : PartialBiholomorphism E₁ E₂) {φ : E₁ → EReal} {Ω : Set E₁}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ e.source) {z : E₁} (hz : z ∈ Ω) :
    IsStrictlyPlurisubharmonicNear (φ ∘ e.symm) (e '' Ω) (e z) ↔
      IsStrictlyPlurisubharmonicNear φ Ω z := by
  have heΩ_open : IsOpen (e '' Ω) := by
    simpa using (e.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source hΩ_sub).2 hΩ
  have heΩ_sub : e '' Ω ⊆ e.symm.source := by
    rw [e.symm_source]
    rintro _ ⟨w, hw, rfl⟩; exact e.map_source (hΩ_sub hw)
  constructor
  · rintro ⟨V, hV_open, hV_conn, hezV, hV_sub, hV_strict⟩
    let U : Set E₁ := e.symm '' V
    have hV_sub_tgt : V ⊆ e.target := (e.symm_source ▸ (hV_sub.trans heΩ_sub))
    have hU_open : IsOpen U := by
      simpa using (e.symm.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source
        (hV_sub.trans heΩ_sub)).2 hV_open
    have hU_conn : IsConnected U :=
      hV_conn.image e.symm (e.differentiableOn_symm.continuousOn.mono hV_sub_tgt)
    have hzU : z ∈ U := ⟨e z, hezV, e.left_inv (hΩ_sub hz)⟩
    have hU_sub : U ⊆ Ω := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hV_sub hw
      simpa [e.left_inv (hΩ_sub hx)] using hx
    have hU_strict : IsStrictlyPlurisubharmonicOn φ U := by
      have h1 := (e.symm.isStrictlyPlurisubharmonicOn_comp_symm_iff hV_open
        (hV_sub.trans heΩ_sub)).2 hV_strict
      exact h1.congr fun x hx ↦ by simp [e.left_inv (hΩ_sub (hU_sub hx))]
    exact ⟨U, hU_open, hU_conn, hzU, hU_sub, hU_strict⟩
  · rintro ⟨U, hU_open, hU_conn, hzU, hU_sub, hU_strict⟩
    let V : Set E₂ := e '' U
    have hV_open : IsOpen V := by
      simpa using (e.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source
        (hU_sub.trans hΩ_sub)).2 hU_open
    have hV_conn : IsConnected V :=
      hU_conn.image e (e.differentiableOn.continuousOn.mono (hU_sub.trans hΩ_sub))
    have hezV : e z ∈ V := mem_image_of_mem _ hzU
    have hV_sub : V ⊆ e '' Ω := image_mono hU_sub
    have hV_strict : IsStrictlyPlurisubharmonicOn (φ ∘ e.symm) V :=
      (e.isStrictlyPlurisubharmonicOn_comp_symm_iff hU_open (hU_sub.trans hΩ_sub)).2 hU_strict
    exact ⟨V, hV_open, hV_conn, hezV, hV_sub, hV_strict⟩

end HolomorphicPullback

/-! ### Non-vacuity pullback witness and convexity-without-monotonicity counterexample -/

section Witnesses

/-- Non-vacuity witness for holomorphic pullback: `z ↦ ENNReal.log (ENNReal.ofReal ‖z ^ 2 - 1‖)`
is plurisubharmonic on `ℂ` as the pullback of `log ‖w‖` under `z ↦ z ^ 2 - 1`. -/
theorem isPlurisubharmonicOn_log_norm_sq_sub_one :
    IsPlurisubharmonicOn (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z ^ 2 - 1‖)) univ := by
  have hlog : IsPlurisubharmonicOn (fun w : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖w‖)) univ := by
    simpa using isPlurisubharmonicOn_log_ofReal_norm (V := ℂ) isOpen_univ
      differentiable_id.differentiableOn
  exact IsPlurisubharmonicOn.comp_differentiableOn
    (u := fun w : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖w‖)) (f := fun z : ℂ ↦ z ^ 2 - 1)
    isOpen_univ isOpen_univ hlog
    (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ z ^ 2 - 1)).differentiableOn
    (mapsTo_univ _ _)

/-- Sharpness witness for convex composition: `(‖z‖ ^ 2 - 1) ^ 2` is not plurisubharmonic on
`ℂ` even though `t ↦ t ^ 2` is convex and `z ↦ ‖z‖ ^ 2 - 1` is continuous plurisubharmonic, because
`t ↦ t ^ 2` fails coordinatewise monotonicity on `[-1, ∞)`. -/
theorem not_isPlurisubharmonicOn_sq_norm_sq_sub_one :
    ¬ IsPlurisubharmonicOn (fun z : ℂ ↦ (((‖z‖ ^ 2 - 1) ^ 2 : ℝ) : EReal)) univ := by
  intro hpsh
  have hcont : Continuous fun z : ℂ ↦ (‖z‖ ^ 2 - 1) ^ 2 := by fun_prop
  have havg := hpsh.le_circleAverage hcont.continuousOn (mem_univ (0 : ℂ)) (v := 1)
    (subset_univ _)
  have hpt : ∀ θ : ℝ, (‖(0 : ℂ) + circleMap 0 1 θ • (1 : ℂ)‖ ^ 2 - 1) ^ 2 = 0 := fun θ ↦ by
    simp [norm_circleMap_zero]
  rw [Real.circleAverage_def] at havg
  simp only [hpt, intervalIntegral.integral_zero, smul_zero] at havg
  norm_num at havg

end Witnesses

end Complex
