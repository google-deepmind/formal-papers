module

public import PaperLib.Analysis.HarmonicAnalysis.Hypergroup.Variety
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm–Liouville Hypergroups and Spectral Characterization

Formalization of Sturm–Liouville hypergroups on `Set.Ici (0 : ℝ)` and their spectral theory:

1. **Even extensions and hemicompactness**: `evenExt`,
   `deriv_evenExt_zero_of_differentiableAt`, `instLocallyCompactSpaceIciZero`, and
   `instHemicompactSpaceIciZero`.
2. **Sturm–Liouville hypergroup axioms**: `SturmLiouvilleHypergroup A` for `A : ℝ → ℝ`.
3. **ODE characterization and spectral uniqueness**: `C²` regularity and Sturm–Liouville ODEs
   (`SturmLiouvilleHypergroup.exponential_contDiff_and_ode`,
   `SturmLiouvilleHypergroup.mSine_contDiff_and_ode`), Grönwall uniqueness
   (`SturmLiouvilleHypergroup.eq_zero_of_sturmLiouville_ode_zero`), and
   `SturmLiouvilleHypergroup.finrank_mSineSubmodule_le_one`.
4. **Cosine hypergroup realization**: `SturmLiouvilleHypergroup.cosine` for `A = 1`.

## Main declarations

* `instLocallyCompactSpaceIciZero`, `instHemicompactSpaceIciZero`, `evenExt`,
  `deriv_evenExt_zero_of_differentiableAt`: topological instances and even extension API.
* `SturmLiouvilleHypergroup`: Sturm–Liouville hypergroups on `Set.Ici (0 : ℝ)`.
* `SturmLiouvilleHypergroup.exponential_contDiff_and_ode`: `C²` regularity and ODE for exponentials.
* `SturmLiouvilleHypergroup.mSine_contDiff_and_ode`: `C²` regularity and ODE for `m`-sines.
* `SturmLiouvilleHypergroup.eq_zero_of_sturmLiouville_ode_zero`: Grönwall uniqueness at `0`.
* `SturmLiouvilleHypergroup.finrank_mSineSubmodule_le_one`: `finrank ≤ 1` for `mSineSubmodule`.
* `SturmLiouvilleHypergroup.cosine`: concrete cosine Sturm–Liouville hypergroup (`A = 1`).

## References

* Żywilla Fechner, Eszter Gselmann, László Székelyhidi, *Moment functions and exponential
  monomials on commutative hypergroups*, arXiv:2104.14295 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Interval

namespace PaperLib

/-- The closed nonnegative half-line `Set.Ici (0 : ℝ)` is locally compact. -/
scoped instance instLocallyCompactSpaceIciZero : LocallyCompactSpace (Set.Ici (0 : ℝ)) :=
  isClosed_Ici.locallyCompactSpace
/-- The closed nonnegative half-line `Set.Ici (0 : ℝ)` is hemicompact (`HemicompactSpace`). -/
scoped instance instHemicompactSpaceIciZero : HemicompactSpace (Set.Ici (0 : ℝ)) :=
  isClosed_Ici.hemicompactSpace
/-- The even extension of `f : Set.Ici (0 : ℝ) → ℂ` to `ℝ`, `x ↦ f ⟨|x|, abs_nonneg x⟩`. -/
@[expose]
noncomputable def evenExt (f : Set.Ici (0 : ℝ) → ℂ) : ℝ → ℂ := fun x ↦ f ⟨|x|, abs_nonneg x⟩
/-- Definitional unfolding of `evenExt`. -/
theorem evenExt_def (f : Set.Ici (0 : ℝ) → ℂ) : evenExt f = fun x ↦ f ⟨|x|, abs_nonneg x⟩ := rfl
/-- Pointwise evaluation of `evenExt`. -/
theorem evenExt_apply (f : Set.Ici (0 : ℝ) → ℂ) (x : ℝ) : evenExt f x = f ⟨|x|, abs_nonneg x⟩ := rfl
@[simp, grind =] theorem evenExt_neg (f : Set.Ici (0 : ℝ) → ℂ) (x : ℝ) :
    evenExt f (-x) = evenExt f x := by simp [evenExt_apply, abs_neg]
@[simp, grind =] theorem evenExt_nonneg (f : Set.Ici (0 : ℝ) → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    evenExt f x = f ⟨x, hx⟩ := by simp [evenExt_apply, abs_of_nonneg hx]
theorem evenExt_nonpos (f : Set.Ici (0 : ℝ) → ℂ) {x : ℝ} (hx : x ≤ 0) :
    evenExt f x = f ⟨-x, neg_nonneg.mpr hx⟩ := by simp [evenExt_apply, abs_of_nonpos hx]
@[simp, grind =] theorem evenExt_coe (f : Set.Ici (0 : ℝ) → ℂ) (x : Set.Ici (0 : ℝ)) :
    evenExt f (x : ℝ) = f x := evenExt_nonneg f x.property
@[simp, grind =] theorem evenExt_zero (x : ℝ) : evenExt (0 : Set.Ici (0 : ℝ) → ℂ) x = 0 := rfl
@[simp, grind =] theorem evenExt_add (f g : Set.Ici (0 : ℝ) → ℂ) (x : ℝ) :
    evenExt (f + g) x = evenExt f x + evenExt g x := rfl
@[simp, grind =] theorem evenExt_sub (f g : Set.Ici (0 : ℝ) → ℂ) (x : ℝ) :
    evenExt (f - g) x = evenExt f x - evenExt g x := rfl
@[simp, grind =] theorem evenExt_smul (c : ℂ) (f : Set.Ici (0 : ℝ) → ℂ) (x : ℝ) :
    evenExt (c • f) x = c * evenExt f x := rfl
/-- Continuity of the even extension of a continuous function on `Set.Ici (0 : ℝ)`. -/
theorem continuous_evenExt {f : Set.Ici (0 : ℝ) → ℂ} (hf : Continuous f) :
    Continuous (evenExt f) := hf.comp (continuous_abs.subtype_mk abs_nonneg)
/-- If `evenExt f` is differentiable at `0`, then its derivative at `0` vanishes. -/
theorem deriv_evenExt_zero_of_differentiableAt {f : Set.Ici (0 : ℝ) → ℂ}
    (hf : DifferentiableAt ℝ (evenExt f) 0) : deriv (evenExt f) 0 = 0 := by
  have h0 : HasDerivAt (evenExt f) (deriv (evenExt f) 0) (-0 : ℝ) := by
    rw [neg_zero]; exact hf.hasDerivAt
  have hcomp : HasDerivAt (evenExt f ∘ Neg.neg) (-(deriv (evenExt f) 0)) 0 := by
    simpa using h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [show evenExt f ∘ Neg.neg = evenExt f from funext (evenExt_neg f)] at hcomp
  exact (mul_eq_zero.mp (by linear_combination hf.hasDerivAt.unique hcomp :
    (2 : ℂ) * deriv (evenExt f) 0 = 0)).resolve_left (by norm_num)
/-- A Sturm–Liouville hypergroup on `Set.Ici (0 : ℝ)` associated to `A : ℝ → ℝ`. -/
structure SturmLiouvilleHypergroup (A : ℝ → ℝ) where
  /-- The underlying commutative hypergroup structure on `Set.Ici (0 : ℝ)`. -/
  toCommHypergroup : CommHypergroup (Set.Ici (0 : ℝ))
  /-- The identity element of the hypergroup is `0`. -/
  idElem_eq : toCommHypergroup.idElem = ⟨0, le_rfl⟩
  /-- The hypergroup involution is the identity map. -/
  inv_eq : toCommHypergroup.inv = id
  /-- Continuity of `A` on `[0, ∞)`. -/
  continuousOn_A : ContinuousOn A (Set.Ici 0)
  /-- Continuous differentiability of `A` on `(0, ∞)`. -/
  contDiffOn_A : ContDiffOn ℝ 1 A (Set.Ioi 0)
  /-- Strict positivity of `A` on `(0, ∞)`. -/
  A_pos : ∀ x : ℝ, 0 < x → 0 < A x
  /-- Existence of the limiting exponent `α₀ = lim_{x → 0⁺} x A'(x) / A(x)`. -/
  tendsto_mul_deriv_div_A :
    ∃ α₀ : ℝ, Filter.Tendsto (fun x : ℝ ↦ x * deriv A x / A x) (𝓝[>] 0) (𝓝 α₀)
  /-- Uniform near-zero monotonicity bound `A t ≤ C * A x` for `0 < t ≤ x ≤ ε`. -/
  A_ratio_bdd_near_zero : ∃ ε > 0, ∃ C > 0, ∀ t x : ℝ, 0 < t → t ≤ x → x ≤ ε → A t ≤ C * A x
  /-- Topological support containment `|x - y| ≤ t ≤ x + y` for point-mass convolutions. -/
  support_conv_subset : ∀ x y t : Set.Ici (0 : ℝ),
    t ∈ (toCommHypergroup.conv x y : Measure (Set.Ici (0 : ℝ))).support →
      |x.val - y.val| ≤ t.val ∧ t.val ≤ x.val + y.val
  /-- Symmetry of convolution pairing against the Haar measure `A(y) dy`. -/
  haar_integral_symm : ∀ (f g : C(Set.Ici (0 : ℝ), ℂ)) (x : Set.Ici (0 : ℝ)) (R : ℝ), 0 < R →
    (∀ y : Set.Ici (0 : ℝ), R ≤ y.val → g y = 0) → ∀ M : ℝ, x.val + R ≤ M →
      ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then @Hypergroup.convEval _ _ _ _ _ _
          toCommHypergroup.toHypergroup g x ⟨y, hy⟩ * f ⟨y, hy⟩ * (A y : ℂ) else 0) =
      ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then @Hypergroup.convEval _ _ _ _ _ _
          toCommHypergroup.toHypergroup f x ⟨y, hy⟩ * g ⟨y, hy⟩ * (A y : ℂ) else 0)
  /-- Smoothness and hyperbolic Sturm–Liouville PDE for test functions `η(t²)`. -/
  hyperbolic_pde_test : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    let U : ℝ × ℝ → ℝ := fun p ↦ ∫ t, η (t.val ^ 2) ∂(toCommHypergroup.conv
      ⟨|p.1|, abs_nonneg p.1⟩ ⟨|p.2|, abs_nonneg p.2⟩ : Measure (Set.Ici (0 : ℝ)))
    ContDiff ℝ 2 U ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      deriv (fun u ↦ deriv (fun v ↦ U (v, y)) u) x +
        (deriv A x / A x) * deriv (fun u ↦ U (u, y)) x =
      deriv (fun v ↦ deriv (fun u ↦ U (x, u)) v) y +
        (deriv A y / A y) * deriv (fun v ↦ U (x, v)) y

namespace SturmLiouvilleHypergroup

section SpectralTheory

private lemma A_nonneg {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ A x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact ge_of_tendsto ((S.continuousOn_A 0 Set.self_mem_Ici).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
      (eventually_mem_nhdsWithin.mono fun t ht ↦ (S.A_pos t ht).le)
  · exact (S.A_pos x hx_pos).le
private lemma differentiableAt_A {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ A x :=
  ((S.contDiffOn_A x hx).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero
private noncomputable def testFun (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) : C(Set.Ici (0 : ℝ), ℂ) :=
  ⟨fun t ↦ (η (t.val ^ 2) : ℂ), Complex.continuous_ofReal.comp
    ((hη.continuous.comp (continuous_pow 2)).comp continuous_subtypeVal)⟩
private noncomputable def testU {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A) (η : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := ∫ t, η (t.val ^ 2) ∂(S.toCommHypergroup.conv ⟨|p.1|, abs_nonneg p.1⟩
      ⟨|p.2|, abs_nonneg p.2⟩ : Measure (Set.Ici (0 : ℝ)))
private lemma ofReal_testU_eq {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (u y : ℝ) : ((testU S η (u, y) : ℝ) : ℂ) =
      @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup
        (testFun η hη) ⟨|u|, abs_nonneg u⟩ ⟨|y|, abs_nonneg y⟩ := by
  rw [@Hypergroup.convEval_def _ _ _ _ _ _ S.toCommHypergroup.toHypergroup]
  exact (integral_complex_ofReal (μ := (S.toCommHypergroup.conv ⟨|u|, abs_nonneg u⟩
    ⟨|y|, abs_nonneg y⟩ : Measure (Set.Ici (0 : ℝ))))).symm
private lemma testU_eq_zero_of_support {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {η : ℝ → ℝ} {R u y : ℝ} (_hR : 0 < R)
    (hη : ∀ t : Set.Ici (0 : ℝ), R ≤ t.val → η (t.val ^ 2) = 0) (hy : |u| + R ≤ y) :
    testU S η (u, y) = 0 := by
  refine integral_eq_zero_of_ae <| (S.toCommHypergroup.ae_mem_support_conv
    ⟨|u|, abs_nonneg u⟩ ⟨|y|, abs_nonneg y⟩).mono fun t ht ↦ ?_
  have hsub := (S.support_conv_subset ⟨|u|, abs_nonneg u⟩ ⟨|y|, abs_nonneg y⟩ t ht).1
  change |(|u| - |y|)| ≤ t.val at hsub
  rw [abs_of_nonneg (by linarith [abs_nonneg u, _hR] : 0 ≤ y), abs_sub_comm] at hsub
  exact hη t (by linarith [(le_abs_self (y - |u|)).trans hsub])
private lemma deriv_testU_snd_zero {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {η : ℝ → ℝ} (hU : ContDiff ℝ 2 (testU S η)) (x : ℝ) :
    deriv (fun v ↦ testU S η (x, v)) 0 = 0 := by
  have hd : DifferentiableAt ℝ (fun v ↦ testU S η (x, v)) 0 :=
    ((hU.of_le (by norm_num)).differentiable one_ne_zero (x, 0)).comp 0
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have h0 : HasDerivAt (fun v ↦ testU S η (x, v)) (deriv (fun v ↦ testU S η (x, v)) 0) (-0) := by
    rw [neg_zero]; exact hd.hasDerivAt
  have hcomp : HasDerivAt ((fun v ↦ testU S η (x, v)) ∘ Neg.neg)
      (-(deriv (fun v ↦ testU S η (x, v)) 0)) 0 := by
    simpa using h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [show (fun v ↦ testU S η (x, v)) ∘ Neg.neg = fun v ↦ testU S η (x, v) from
    (funext fun v ↦ by simp [testU, abs_neg])] at hcomp
  linarith [hd.hasDerivAt.unique hcomp]
private lemma integral_evenExt_eq_dite {A : ℝ → ℝ} (f : Set.Ici (0 : ℝ) → ℂ) (g : ℝ → ℂ)
    {M : ℝ} (hM : 0 ≤ M) :
    (∫ y in (0 : ℝ)..M, if hy : 0 ≤ y then f ⟨y, hy⟩ * g y * (A y : ℂ) else 0) =
      ∫ y in (0 : ℝ)..M, evenExt f y * g y * (A y : ℂ) := by
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hM] at hy; split_ifs with hy0
  · rw [evenExt_nonneg _ hy0]
  · exact absurd hy.1 hy0
private lemma intervalIntegrable_evenExt_mul_bump {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {f : Set.Ici (0 : ℝ) → ℂ} (hf : Continuous f) {η : ℝ → ℝ} (hη : Continuous η) {M : ℝ}
    (hM : 0 ≤ M) :
    IntervalIntegrable (fun y ↦ evenExt f y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) volume 0 M :=
  (Set.uIcc_of_le hM ▸ (((continuous_evenExt hf).continuousOn.mul
    (Complex.continuous_ofReal.comp (hη.comp (continuous_pow 2))).continuousOn).mul
    (Complex.continuous_ofReal.comp_continuousOn
      (S.continuousOn_A.mono Set.Icc_subset_Ici_self)))).intervalIntegrable
private lemma continuous_convEval_left {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    (g : C(Set.Ici (0 : ℝ), ℂ)) (x : Set.Ici (0 : ℝ)) : Continuous (fun z : Set.Ici (0 : ℝ) ↦
      @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup g x z) := by
  simp_rw [@Hypergroup.convEval_def _ _ _ _ _ _ S.toCommHypergroup.toHypergroup]
  exact (S.toCommHypergroup.continuous_integral_conv g).comp (Continuous.prodMk_right x)

private lemma exists_bump_integral_ne_zero {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {m : C(Set.Ici (0 : ℝ), ℂ)} (hm0 : m ⟨0, le_rfl⟩ = 1) :
    ∃ (η : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ 0 < R ∧
      (∀ y : Set.Ici (0 : ℝ), R ≤ y.val → η (y.val ^ 2) = 0) ∧ ∀ M : ℝ, R ≤ M → (∫ y in (0 : ℝ)..M,
        (if hy : 0 ≤ y then m ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)) ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
    ((Complex.continuous_re.comp m.continuous).continuousAt (x := ⟨0, le_rfl⟩)) (1 / 2)
    (by norm_num)
  let R := min (δ / 2) 1; have hR_pos : 0 < R := lt_min (half_pos hδ_pos) zero_lt_one
  let b : ContDiffBump (0 : ℝ) :=
    ⟨R ^ 2 / 16, R ^ 2 / 4, by positivity, by linarith [sq_pos_of_pos hR_pos]⟩
  have hb_zero : ∀ y : Set.Ici (0 : ℝ), R ≤ y.val → (b : ℝ → ℝ) (y.val ^ 2) = 0 := fun y hy ↦ by
    apply b.zero_of_le_dist; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg y.val)]
    change R ^ 2 / 4 ≤ y.val ^ 2; nlinarith [Set.mem_Ici.mp y.property, sq_pos_of_pos hR_pos]
  refine ⟨b, R, b.contDiff, b.hasCompactSupport, hR_pos, hb_zero, fun M hRM ↦ ?_⟩
  have hM0 : 0 ≤ M := hR_pos.le.trans hRM
  rw [integral_evenExt_eq_dite m (fun y ↦ ((b (y ^ 2) : ℝ) : ℂ)) hM0]
  have hm_re_pos : ∀ {y : ℝ} (hy0 : 0 ≤ y), y ≤ R → (1 / 2 : ℝ) < (m ⟨y, hy0⟩).re := by
    intro y hy0 hyR
    have hdist : dist (⟨y, hy0⟩ : Set.Ici (0 : ℝ)) ⟨0, le_rfl⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hy0]
      exact hyR.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hball := hδ_ball hdist; dsimp only [Function.comp_apply] at hball
    rw [Real.dist_eq, hm0, Complex.one_re] at hball; linarith [(abs_lt.mp hball).1]
  have hpos_re : 0 < Complex.reCLM
      (∫ y in (0 : ℝ)..M, evenExt m y * ((b (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) := by
    rw [← Complex.reCLM.intervalIntegral_comp_comm
      (intervalIntegrable_evenExt_mul_bump S m.continuous b.continuous hM0),
      (show (fun y ↦ Complex.reCLM (evenExt m y * ((b (y ^ 2) : ℝ) : ℂ) * (A y : ℂ))) =
        fun y ↦ (evenExt m y).re * b (y ^ 2) * A y from funext fun y ↦ by
          simp [Complex.reCLM_apply])]
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (hR_pos.trans_le hRM) (f := fun _ ↦ (0 : ℝ))
      (g := fun y ↦ (evenExt m y).re * b (y ^ 2) * A y) continuousOn_const
      (((Complex.continuous_re.comp (continuous_evenExt m.continuous)).continuousOn.mul
        (b.continuous.comp (continuous_pow 2)).continuousOn).mul
        (S.continuousOn_A.mono Set.Icc_subset_Ici_self))
      (fun y hy ↦ by
        rcases le_or_gt y R with hyR | hRy
        · rw [evenExt_nonneg _ hy.1.le]; have := hm_re_pos hy.1.le hyR
          exact mul_nonneg (mul_nonneg (by linarith) b.nonneg) (S.A_nonneg hy.1.le)
        · rw [hb_zero ⟨y, hy.1.le⟩ hRy.le]; simp)
      ⟨R / 4, ⟨by positivity, by linarith⟩, by
        rw [evenExt_nonneg _ (by positivity), b.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
            change (R / 4) ^ 2 ≤ R ^ 2 / 16; linarith), mul_one]
        have := hm_re_pos (by positivity) (by linarith : R / 4 ≤ R)
        exact mul_pos (by linarith) (S.A_pos (R / 4) (by positivity))⟩
    simpa only [intervalIntegral.integral_zero] using hlt
  intro h0; rw [h0, map_zero] at hpos_re; exact lt_irrefl 0 hpos_re
private lemma eq_zero_of_forall_bump_integral_eq_zero {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {Φ : Set.Ici (0 : ℝ) → ℂ} (hΦ : Continuous Φ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hint : ∀ (η : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → 0 < R →
      (∀ y : Set.Ici (0 : ℝ), R ≤ y.val → η (y.val ^ 2) = 0) → ∫ y in (0 : ℝ)..(x₀ + R + 1),
        (if hy : 0 ≤ y then Φ ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0) = 0) :
    ∀ y : Set.Ici (0 : ℝ), Φ y = 0 := by
  have hpos : ∀ y₀ : ℝ, 0 < y₀ → evenExt Φ y₀ = 0 := by
    intro y₀ hy₀; by_contra hne
    let L : ℂ →L[ℝ] ℝ := if (evenExt Φ y₀).re ≠ 0 then
        (if 0 < (evenExt Φ y₀).re then Complex.reCLM else -Complex.reCLM)
      else (if 0 < (evenExt Φ y₀).im then Complex.imCLM else -Complex.imCLM)
    have hL_pos : 0 < L (evenExt Φ y₀) := by
      dsimp only [L]; by_cases hre : (evenExt Φ y₀).re = 0
      · have him : (evenExt Φ y₀).im ≠ 0 := fun him0 ↦ hne (Complex.ext hre him0)
        simp only [hre, ne_eq, not_true_eq_false, ↓reduceIte]
        split_ifs with h <;> [exact h; simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) him)]
      · simp only [ne_eq, hre, not_false_eq_true, ↓reduceIte]
        split_ifs with h <;> [exact h; simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hre)]
    have hcontL := L.continuous.comp (continuous_evenExt hΦ)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
      (hcontL.continuousAt (x := y₀)) (L (evenExt Φ y₀) / 2) (half_pos hL_pos)
    let δ := min (δ₀ / 2) (y₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hy₀)
    have hδ_lt : δ < y₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hy₀)
    let r := min (y₀ ^ 2 - (y₀ - δ) ^ 2) ((y₀ + δ) ^ 2 - y₀ ^ 2)
    have hr_pos : 0 < r := lt_min (by nlinarith) (by nlinarith)
    let b : ContDiffBump (y₀ ^ 2) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let R := y₀ + δ
    have hb_out : ∀ y : ℝ, 0 ≤ y → |y - y₀| ≥ δ → b (y ^ 2) = 0 := fun y hy0 hy_dist ↦ by
      apply b.zero_of_le_dist; rw [Real.dist_eq]; rcases le_or_gt y₀ y with hle | hlt
      · have hy_ge : y₀ + δ ≤ y := by linarith [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hsq : (y₀ + δ) ^ 2 ≤ y ^ 2 := by nlinarith
        have hr1 : r ≤ (y₀ + δ) ^ 2 - y₀ ^ 2 := min_le_right _ _
        exact (by linarith : r ≤ y ^ 2 - y₀ ^ 2).trans (le_abs_self _)
      · have hy_le : y ≤ y₀ - δ := by linarith [abs_of_neg (sub_neg.mpr hlt)]
        have hsq : y ^ 2 ≤ (y₀ - δ) ^ 2 := by nlinarith
        have hr2 : r ≤ y₀ ^ 2 - (y₀ - δ) ^ 2 := min_le_left _ _
        rw [abs_sub_comm]; exact (by linarith : r ≤ y₀ ^ 2 - y ^ 2).trans (le_abs_self _)
    have hzero := hint b R b.contDiff b.hasCompactSupport (by linarith) fun y hy ↦ by
      apply hb_out y.val (Set.mem_Ici.mp y.property); rw [abs_of_nonneg (by linarith)]; linarith
    let M := x₀ + R + 1; have hM_pos : 0 < M := by linarith
    rw [integral_evenExt_eq_dite Φ (fun y ↦ ((b (y ^ 2) : ℝ) : ℂ)) hM_pos.le] at hzero
    have hL_eq : ∫ y in (0 : ℝ)..M, L (evenExt Φ y) * b (y ^ 2) * A y = 0 := by
      have h0 : L (∫ y in (0 : ℝ)..M, evenExt Φ y * ((b (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) = 0 := by
        rw [hzero, map_zero]
      rw [← L.intervalIntegral_comp_comm
        (intervalIntegrable_evenExt_mul_bump S hΦ b.continuous hM_pos.le)] at h0
      refine Eq.trans (intervalIntegral.integral_congr fun y _ ↦ ?_) h0
      have hsm : evenExt Φ y * ((b (y ^ 2) : ℝ) : ℂ) * (A y : ℂ) =
          (b (y ^ 2) * A y) • evenExt Φ y := by rw [Complex.real_smul]; push_cast; ring
      rw [hsm, L.map_smul, smul_eq_mul]; ring
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hM_pos
      (f := fun _ ↦ (0 : ℝ)) (g := fun y ↦ L (evenExt Φ y) * b (y ^ 2) * A y)
      continuousOn_const ((hcontL.continuousOn.mul
        (b.continuous.comp (continuous_pow 2)).continuousOn).mul
        (S.continuousOn_A.mono Set.Icc_subset_Ici_self))
      (fun y hy ↦ by
        rcases le_or_gt |y - y₀| δ with hle | hlt
        · have hdy : dist y y₀ < δ₀ := by
            rw [Real.dist_eq]
            exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
          have hball := hδ₀ hdy; rw [Real.dist_eq, abs_sub_comm] at hball
          dsimp only [Function.comp_apply] at hball
          exact mul_nonneg (mul_nonneg (by linarith [(abs_lt.mp hball).2]) b.nonneg)
            (S.A_nonneg hy.1.le)
        · rw [hb_out y hy.1.le hlt.le]; simp)
      ⟨y₀, ⟨hy₀.le, by linarith⟩, by
        rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le), mul_one]
        exact mul_pos hL_pos (S.A_pos y₀ hy₀)⟩
    rw [intervalIntegral.integral_zero, hL_eq] at hlt; exact lt_irrefl 0 hlt
  intro y; rcases (Set.mem_Ici.mp y.property).eq_or_lt with hy_eq | hy_lt
  · rw [show y = ⟨0, le_rfl⟩ from Subtype.ext hy_eq.symm]
    have hc := (continuous_evenExt hΦ).continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, evenExt_nonneg Φ le_rfl] at hc
    exact tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) (Tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun t ht ↦ (hpos t (Set.mem_Ioi.mp ht)).symm)
      tendsto_const_nhds)
  · rw [← evenExt_nonneg Φ hy_lt.le]; exact hpos y.val hy_lt

private noncomputable def partialFst (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ U p (1, 0)
private noncomputable def partialSnd (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ U p (0, 1)
private lemma contDiff_partialFst {U : ℝ × ℝ → ℝ} {n : ℕ∞ω} (hU : ContDiff ℝ (n + 1) U) :
    ContDiff ℝ n (partialFst U) := (hU.fderiv_right (m := n) le_rfl).clm_apply contDiff_const
private lemma contDiff_partialSnd {U : ℝ × ℝ → ℝ} {n : ℕ∞ω} (hU : ContDiff ℝ (n + 1) U) :
    ContDiff ℝ n (partialSnd U) := (hU.fderiv_right (m := n) le_rfl).clm_apply contDiff_const
private lemma hasDerivAt_partialFst {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (u y : ℝ) :
    HasDerivAt (fun v ↦ U (v, y)) (partialFst U (u, y)) u :=
  ((hU.differentiable one_ne_zero (u, y)).hasFDerivAt).comp_hasDerivAt u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
private lemma hasDerivAt_partialSnd {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (u y : ℝ) :
    HasDerivAt (fun v ↦ U (u, v)) (partialSnd U (u, y)) y :=
  ((hU.differentiable one_ne_zero (u, y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y u).prodMk (hasDerivAt_id y))
private lemma deriv_partialFst_fst {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 2 U) (u y : ℝ) :
    deriv (fun v ↦ deriv (fun z ↦ U (z, y)) v) u = partialFst (partialFst U) (u, y) := by
  rw [show (fun v ↦ deriv (fun z ↦ U (z, y)) v) = fun v ↦ partialFst U (v, y) from
    funext fun v ↦ (hasDerivAt_partialFst (hU.of_le (by norm_num)) v y).deriv]
  exact (hasDerivAt_partialFst (contDiff_partialFst (n := 1) hU) u y).deriv
private lemma deriv_partialSnd_snd {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 2 U) (u y : ℝ) :
    deriv (fun v ↦ deriv (fun z ↦ U (u, z)) v) y = partialSnd (partialSnd U) (u, y) := by
  rw [show (fun v ↦ deriv (fun z ↦ U (u, z)) v) = fun v ↦ partialSnd U (u, v) from
    funext fun v ↦ (hasDerivAt_partialSnd (hU.of_le (by norm_num)) u v).deriv]
  exact (hasDerivAt_partialSnd (contDiff_partialSnd (n := 1) hU) u y).deriv
private lemma hasDerivAt_intervalIntegral_of_contDiff1 {V V' : ℝ × ℝ → ℝ}
    (hV_cont : Continuous V) (hV'_cont : Continuous V')
    (hV_diff : ∀ u y : ℝ, HasDerivAt (fun v ↦ V (v, y)) (V' (u, y)) u)
    {M : ℝ} (hM : 0 ≤ M) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 M)) (u₀ : ℝ) :
    HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..M, (V (u, y) : ℂ) * w y)
      (∫ y in (0 : ℝ)..M, (V' (u₀, y) : ℂ) * w y) u₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall u₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hV'_cont.continuousOn
  have hmeas : ∀ (W : ℝ × ℝ → ℝ), Continuous W → ∀ x : ℝ,
      AEStronglyMeasurable (fun y ↦ (W (x, y) : ℂ) * w y) (volume.restrict (Ι 0 M)) :=
    fun W hW x ↦ (((Complex.continuous_ofReal.comp (hW.comp (continuous_const.prodMk
      continuous_id))).continuousOn.mul hw).mono
      (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hM).subset)).aestronglyMeasurable
      measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds u₀ zero_lt_one) (Eventually.of_forall (hmeas V hV_cont))
    (Set.uIcc_of_le hM ▸ ((Complex.continuous_ofReal.comp (hV_cont.comp
      (continuous_const.prodMk continuous_id))).continuousOn.mul hw)).intervalIntegrable
    (hmeas V' hV'_cont u₀) (ae_of_all _ fun y hy x hx ↦ by
      rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right
        (hC (x, y) ⟨hx, (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hM).subset) hy⟩)
        (norm_nonneg _))
    (Set.uIcc_of_le hM ▸ continuousOn_const.mul hw.norm).intervalIntegrable
    (ae_of_all _ fun y _ x _ ↦ (hV_diff x y).ofReal_comp.mul_const (w y))).2
private lemma contDiff_integral_mul_testU {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 2 U)
    {M : ℝ} (hM : 0 ≤ M) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 M)) :
    let G : ℝ → ℂ := fun u ↦ ∫ y in (0 : ℝ)..M, (U (u, y) : ℂ) * w y
    ContDiff ℝ 2 G ∧
    (∀ x : ℝ, deriv G x =
      ∫ y in (0 : ℝ)..M, Complex.ofReal (deriv (fun v ↦ U (v, y)) x) * w y) ∧
    (∀ x : ℝ, deriv (deriv G) x =
      ∫ y in (0 : ℝ)..M,
        Complex.ofReal (deriv (fun v ↦ deriv (fun z ↦ U (z, y)) v) x) * w y) := by
  intro G; have hU₁_cd := contDiff_partialFst (n := 1) hU
  have hU₂_cont := (contDiff_partialFst (n := 0) hU₁_cd).continuous
  let G₁ : ℝ → ℂ := fun u ↦ ∫ y in (0 : ℝ)..M, (partialFst U (u, y) : ℂ) * w y
  let G₂ : ℝ → ℂ := fun u ↦ ∫ y in (0 : ℝ)..M, (partialFst (partialFst U) (u, y) : ℂ) * w y
  have hG_deriv := hasDerivAt_intervalIntegral_of_contDiff1 hU.continuous hU₁_cd.continuous
    (hasDerivAt_partialFst (hU.of_le (by norm_num))) hM hw
  have hG₁_deriv := hasDerivAt_intervalIntegral_of_contDiff1 hU₁_cd.continuous hU₂_cont
    (hasDerivAt_partialFst hU₁_cd) hM hw
  have hG₂_cont : Continuous G₂ := by
    rw [continuous_iff_continuousAt]; intro u₀
    obtain ⟨C, hC⟩ := ((isCompact_closedBall u₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hU₂_cont.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval
      (Eventually.of_forall fun x ↦ (((Complex.continuous_ofReal.comp (hU₂_cont.comp
        (continuous_const.prodMk continuous_id))).continuousOn.mul hw).mono
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hM).subset)).aestronglyMeasurable
        measurableSet_uIoc)
      (Filter.eventually_of_mem (Metric.closedBall_mem_nhds u₀ zero_lt_one) fun x hx ↦
        ae_of_all _ fun y hy ↦ by
          rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right
            (hC (x, y) ⟨hx, (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hM).subset) hy⟩)
            (norm_nonneg _))
      (Set.uIcc_of_le hM ▸ continuousOn_const.mul hw.norm).intervalIntegrable
      (ae_of_all _ fun y _ ↦ ((Complex.continuous_ofReal.comp (hU₂_cont.comp
        (continuous_id.prodMk continuous_const))).mul continuous_const).continuousAt)
  have hG₁_cd : ContDiff ℝ 1 G₁ := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hG₁_deriv x).differentiableAt,
      by rw [show deriv G₁ = G₂ from funext fun x ↦ (hG₁_deriv x).deriv]; exact hG₂_cont⟩
  have hG_cd : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hG_deriv x).differentiableAt, fun h ↦ absurd h (by simp),
      by rw [show deriv G = G₁ from funext fun x ↦ (hG_deriv x).deriv]; exact hG₁_cd⟩
  refine ⟨hG_cd, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [(hG_deriv x).deriv]; exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [(hasDerivAt_partialFst (hU.of_le (by norm_num)) x y).deriv]
  · rw [show deriv G = G₁ from funext fun u ↦ (hG_deriv u).deriv, (hG₁_deriv x).deriv]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [deriv_partialFst_fst hU x y]
private noncomputable def sturmLiouvilleOp {A : ℝ → ℝ} (α₀ : ℝ) (φ : Set.Ici (0 : ℝ) → ℂ)
    (y : Set.Ici (0 : ℝ)) : ℂ :=
  if y.val = 0 then (1 + (α₀ : ℂ)) * deriv (deriv (evenExt φ)) 0
  else deriv (deriv (evenExt φ)) y.val + (deriv A y.val / A y.val : ℂ) * deriv (evenExt φ) y.val
private lemma continuous_sturmLiouvilleOp {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {α₀ : ℝ} (hα₀ : Tendsto (fun x : ℝ ↦ x * deriv A x / A x) (𝓝[>] 0) (𝓝 α₀))
    {φ : Set.Ici (0 : ℝ) → ℂ} (hφ : ContDiff ℝ 2 (evenExt φ)) :
    Continuous (sturmLiouvilleOp (A := A) α₀ φ) := by
  have hd1_cd : ContDiff ℝ 1 (deriv (evenExt φ)) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num))).2.2
  have hd2_cont := hd1_cd.continuous_deriv le_rfl; rw [continuous_iff_continuousAt]; intro y₀
  rcases (Set.mem_Ici.mp y₀.property).eq_or_lt with hy₀ | hy₀
  · rw [show y₀ = ⟨0, le_rfl⟩ from Subtype.ext hy₀.symm]
    have hval0 : sturmLiouvilleOp (A := A) α₀ φ ⟨0, le_rfl⟩ =
        (1 + (α₀ : ℂ)) * deriv (deriv (evenExt φ)) 0 := by simp [sturmLiouvilleOp]
    rw [ContinuousAt, hval0, Metric.tendsto_nhds]; intro ε hε
    have hd1_0 : deriv (evenExt φ) 0 = 0 :=
      deriv_evenExt_zero_of_differentiableAt ((hφ.of_le (by norm_num)).differentiable one_ne_zero 0)
    have hslope : Tendsto (fun t : ℝ ↦ deriv (evenExt φ) t / (t : ℂ)) (𝓝[>] 0)
        (𝓝 (deriv (deriv (evenExt φ)) 0)) :=
      ((hd1_cd.differentiable one_ne_zero 0).hasDerivAt.tendsto_slope.mono_left
        (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).congr' (eventually_mem_nhdsWithin.mono
          fun t _ ↦ by simp only [slope_def_module, sub_zero, hd1_0, Complex.real_smul,
            Complex.ofReal_inv]; ring)
    have hsum_tend : Tendsto (fun t : ℝ ↦ deriv (deriv (evenExt φ)) t +
        ((t * deriv A t / A t : ℝ) : ℂ) * (deriv (evenExt φ) t / (t : ℂ))) (𝓝[>] 0)
        (𝓝 ((1 + (α₀ : ℂ)) * deriv (deriv (evenExt φ)) 0)) := by
      simpa [add_mul, one_mul] using (hd2_cont.continuousAt.mono_left nhdsWithin_le_nhds).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hα₀).mul hslope)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hsum_tend (Metric.ball_mem_nhds _ hε))
    rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    rcases (Set.mem_Ici.mp z.property).eq_or_lt with hz0 | hz_pos
    · rw [show z = ⟨0, le_rfl⟩ from Subtype.ext hz0.symm, hval0, dist_self]; exact hε
    · have hmem := hδ_sub ⟨by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hz_pos] at hz
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hz_pos] using hz, hz_pos⟩
      have hvalz : sturmLiouvilleOp (A := A) α₀ φ z =
          deriv (deriv (evenExt φ)) z.val +
            ((z.val * deriv A z.val / A z.val : ℝ) : ℂ) * (deriv (evenExt φ) z.val /
                (z.val : ℂ)) := by
        dsimp only [sturmLiouvilleOp]; rw [ite_eq_right (fun h ↦ absurd h hz_pos.ne')]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
      rwa [hvalz]
  · refine ContinuousAt.congr_of_eventuallyEq ?_ (by
      filter_upwards [(isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds hy₀] with z hz
      exact ite_eq_right (fun h ↦ absurd h (ne_of_gt hz)))
    have hdA_r : ContinuousAt (fun z : Set.Ici (0 : ℝ) ↦ deriv A z.val) y₀ :=
      ((S.contDiffOn_A.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
        (isOpen_Ioi.mem_nhds hy₀)).comp continuous_subtypeVal.continuousAt
    have hA_r : ContinuousAt (fun z : Set.Ici (0 : ℝ) ↦ A z.val) y₀ :=
      ((S.continuousOn_A.mono Set.Ioi_subset_Ici_self).continuousAt
        (isOpen_Ioi.mem_nhds hy₀)).comp continuous_subtypeVal.continuousAt
    have hdiv_at : ContinuousAt (fun z : Set.Ici (0 : ℝ) ↦ (deriv A z.val / A z.val : ℂ)) y₀ :=
      (Complex.continuous_ofReal.continuousAt.comp hdA_r).div
        (Complex.continuous_ofReal.continuousAt.comp hA_r)
        (Complex.ofReal_ne_zero.mpr (S.A_pos y₀.val hy₀).ne')
    exact (hd2_cont.continuousAt.comp continuous_subtypeVal.continuousAt).add
      (hdiv_at.mul (hd1_cd.continuous.continuousAt.comp continuous_subtypeVal.continuousAt))

private lemma tendsto_intervalIntegral_Ioi_zero {f : ℝ → ℂ} {M : ℝ} (hM : 0 < M)
    (hf : ContinuousOn f (Set.Icc 0 M)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in ε..M, f y) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..M, f y)) := by
  have hcp := intervalIntegral.continuousOn_primitive_interval_left
    (Set.uIcc_of_le hM.le ▸ hf.integrableOn_Icc (μ := volume))
  rw [Set.uIcc_of_le hM.le] at hcp; exact (hcp 0 (Set.left_mem_Icc.mpr hM.le)).mono_left
    (nhdsWithin_mono _ Set.Ioo_subset_Icc_self |>.trans'
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hM)))

private lemma ode_integral_identity {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {α₀ : ℝ} (hα₀ : Tendsto (fun x : ℝ ↦ x * deriv A x / A x) (𝓝[>] 0) (𝓝 α₀))
    {φ : C(Set.Ici (0 : ℝ), ℂ)} (hφ : ContDiff ℝ 2 (evenExt φ))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    {R : ℝ} (hR : 0 < R) (hηR : ∀ y : Set.Ici (0 : ℝ), R ≤ y.val → η (y.val ^ 2) = 0)
    {x : ℝ} (hx : 0 < x) (G : ℝ → ℂ)
    (hG : ∀ u ∈ Set.Ioo (-(x + 1)) (x + 1),
      G u = ∫ y in (0 : ℝ)..(x + R + 1), (testU S η (u, y) : ℂ) * evenExt φ y * (A y : ℂ)) :
    let Lφ : C(Set.Ici (0 : ℝ), ℂ) :=
      ⟨sturmLiouvilleOp (A := A) α₀ φ, continuous_sturmLiouvilleOp S hα₀ hφ⟩
    deriv (deriv G) x + (deriv A x / A x : ℂ) * deriv G x =
      ∫ y in (0 : ℝ)..(x + R + 1),
        (if hy : 0 ≤ y then
          @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup
            Lφ ⟨x, hx.le⟩ ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ)
        else 0) := by
  intro Lφ; let M := x + R + 1; have hM_pos : 0 < M := by linarith
  let U := testU S η; obtain ⟨hU_cd, hpde⟩ := S.hyperbolic_pde_test η hη hηs
  change ContDiff ℝ 2 U at hU_cd
  have hU₁_cd : ContDiff ℝ 1 (partialFst U) := contDiff_partialFst (n := 1) hU_cd
  have hU₂_cont : Continuous (partialFst (partialFst U)) :=
    (contDiff_partialFst (n := 0) hU₁_cd).continuous
  have hV₁_cd : ContDiff ℝ 1 (partialSnd U) := contDiff_partialSnd (n := 1) hU_cd
  let w : ℝ → ℂ := fun y ↦ evenExt φ y * (A y : ℂ)
  have hw_cont : ContinuousOn w (Set.Icc 0 M) := (continuous_evenExt φ.continuous).continuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn (S.continuousOn_A.mono Set.Icc_subset_Ici_self))
  obtain ⟨_, hG₁, hG₂⟩ := contDiff_integral_mul_testU hU_cd hM_pos.le hw_cont
  have hev : G =ᶠ[𝓝 x] fun u ↦ ∫ y in (0 : ℝ)..M, (U (u, y) : ℂ) * w y := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨by linarith, by linarith⟩ : x ∈ Set.Ioo (-(x + 1)) (x + 1))]
      with u hu; simpa [w, mul_assoc] using hG u hu
  rw [hev.deriv.deriv_eq, hev.deriv_eq, hG₂ x, hG₁ x]
  let F₁ : ℝ → ℂ := fun y ↦
    ((partialFst (partialFst U) (x, y) + (deriv A x / A x) * partialFst U (x, y) : ℝ) : ℂ) * w y
  let F₂ : ℝ → ℂ := fun y ↦ (U (x, y) : ℂ) * evenExt Lφ y * (A y : ℂ)
  have hF₁_cont : ContinuousOn F₁ (Set.Icc 0 M) :=
    (Complex.continuous_ofReal.comp ((hU₂_cont.comp (continuous_const.prodMk continuous_id)).add
      (continuous_const.mul (hU₁_cd.continuous.comp
        (continuous_const.prodMk continuous_id))))).continuousOn.mul hw_cont
  have hF₂_cont : ContinuousOn F₂ (Set.Icc 0 M) :=
    ((Complex.continuous_ofReal.comp (hU_cd.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn.mul
      (continuous_evenExt Lφ.continuous).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn (S.continuousOn_A.mono Set.Icc_subset_Ici_self))
  have hcomb :
      (∫ y in (0 : ℝ)..M, Complex.ofReal (deriv (fun v ↦ deriv (fun z ↦ U (z, y)) v) x) * w y) +
        (deriv A x / A x : ℂ) *
          (∫ y in (0 : ℝ)..M, Complex.ofReal (deriv (fun v ↦ U (v, y)) x) * w y) =
      ∫ y in (0 : ℝ)..M, F₁ y := by
    have hI_w : ∀ V : ℝ × ℝ → ℝ, Continuous V →
        IntervalIntegrable (fun y ↦ Complex.ofReal (V (x, y)) * w y) volume 0 M := fun V hV ↦
      (Set.uIcc_of_le hM_pos.le ▸ ((Complex.continuous_ofReal.comp
        (hV.comp (continuous_const.prodMk continuous_id))).continuousOn.mul
        hw_cont)).intervalIntegrable
    rw [show (fun y ↦ Complex.ofReal (deriv (fun v ↦ deriv (fun z ↦ U (z, y)) v) x) * w y) =
        fun y ↦ Complex.ofReal (partialFst (partialFst U) (x, y)) * w y from
          funext fun y ↦ by rw [deriv_partialFst_fst hU_cd x y],
      show (deriv A x / A x : ℂ) *
          (∫ y in (0 : ℝ)..M, Complex.ofReal (deriv (fun v ↦ U (v, y)) x) * w y) =
          ∫ y in (0 : ℝ)..M,
            ((deriv A x / A x : ℝ) : ℂ) * (Complex.ofReal (partialFst U (x, y)) * w y) from by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by
          rw [(hasDerivAt_partialFst (hU_cd.of_le (by norm_num)) x y).deriv]; push_cast; ring,
      ← intervalIntegral.integral_add (hI_w _ hU₂_cont) ((hI_w _ hU₁_cd.continuous).const_mul _)]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      dsimp only [F₁]; change ↑(partialFst (partialFst U) (x, y)) * w y +
        ↑(deriv A x / A x) * (↑(partialFst U (x, y)) * w y) = _; push_cast; ring
  have hF_int : IntervalIntegrable (fun y ↦ F₁ y - F₂ y) volume 0 M :=
    (Set.uIcc_of_le hM_pos.le ▸ (hF₁_cont.sub hF₂_cont)).intervalIntegrable
  let H : ℝ → ℂ := fun y ↦
    (A y : ℂ) * ((partialSnd U (x, y) : ℂ) * evenExt φ y - (U (x, y) : ℂ) * deriv (evenExt φ) y)
  have hd1_cd : ContDiff ℝ 1 (deriv (evenExt φ)) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num))).2.2
  have hH_deriv : ∀ y : ℝ, 0 < y → HasDerivAt H (F₁ y - F₂ y) y := fun y hy ↦ by
    have hW_d := ((hasDerivAt_partialSnd hV₁_cd x y).ofReal_comp.mul
      ((hφ.of_le (by norm_num)).differentiable one_ne_zero y).hasDerivAt).sub
      ((hasDerivAt_partialSnd (hU_cd.of_le (by norm_num)) x y).ofReal_comp.mul
        (hd1_cd.differentiable one_ne_zero y).hasDerivAt)
    refine ((S.differentiableAt_A hy).hasDerivAt.ofReal_comp.mul hW_d).congr_deriv ?_
    have hpde_xy : partialFst (partialFst U) (x, y) + (deriv A x / A x) * partialFst U (x, y) =
        partialSnd (partialSnd U) (x, y) + (deriv A y / A y) * partialSnd U (x, y) := by
      have hp := hpde x y hx hy; dsimp only at hp
      have hu1 := (hasDerivAt_partialFst (hU_cd.of_le (by norm_num)) x y).deriv
      have hu2 := deriv_partialFst_fst hU_cd x y
      have hv1 := (hasDerivAt_partialSnd (hU_cd.of_le (by norm_num)) x y).deriv
      have hv2 := deriv_partialSnd_snd hU_cd x y
      dsimp only [U, testU] at hu1 hu2 hv1 hv2; rw [← hu1, ← hu2, ← hv1, ← hv2]; exact hp
    have hL_val : evenExt Lφ y =
        deriv (deriv (evenExt φ)) y + (deriv A y / A y : ℂ) * deriv (evenExt φ) y := by
      rw [evenExt_nonneg Lφ hy.le]; exact ite_eq_right fun h ↦ absurd h hy.ne'
    dsimp only [F₁, F₂, w]; simp only [Pi.sub_apply, Pi.mul_apply]; rw [hpde_xy, hL_val]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (S.A_pos y hy).ne']; ring
  have hHM : H M = 0 := by
    have hev0 : (fun v ↦ U (x, v)) =ᶠ[𝓝 M] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by linarith : x + R < M)] with v hv
      exact testU_eq_zero_of_support S hR hηR (by
        rw [abs_of_pos hx]; exact le_of_lt (Set.mem_Ioi.mp hv))
    have hVM : partialSnd U (x, M) = 0 := by
      rw [← (hasDerivAt_partialSnd (hU_cd.of_le (by norm_num)) x M).deriv, hev0.deriv_eq,
        deriv_const]
    dsimp only [H]; rw [hev0.eq_of_nhds, hVM]; simp
  have hH_tend : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hzV : partialSnd U (x, 0) = 0 := by
      rw [← (hasDerivAt_partialSnd (hU_cd.of_le (by norm_num)) x 0).deriv]
      exact deriv_testU_snd_zero S hU_cd x
    have hzd : deriv (evenExt φ) 0 = 0 :=
      deriv_evenExt_zero_of_differentiableAt ((hφ.of_le (by norm_num)).differentiable one_ne_zero 0)
    have hV₁_t : Tendsto (fun y : ℝ ↦ (partialSnd U (x, y) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ ↦ (partialSnd U (x, y) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (hV₁_cd.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)).continuousAt
      simpa [ContinuousAt, hzV] using hc.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    have hdφ_t : Tendsto (deriv (evenExt φ)) (𝓝[>] 0) (𝓝 0) := by
      rw [← hzd]; exact hd1_cd.continuous.continuousAt.mono_left nhdsWithin_le_nhds
    simpa [H] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((S.continuousOn_A 0 Set.self_mem_Ici).mono_left
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))).mul
      ((hV₁_t.mul ((continuous_evenExt φ.continuous).continuousAt.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))).sub
        (((Complex.continuous_ofReal.continuousAt.comp (hU_cd.continuous.comp
          ((continuous_const (y := x)).prodMk continuous_id)).continuousAt).mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul hdφ_t))
  have hI_eq_H : (fun ε : ℝ ↦ ∫ y in ε..M, (F₁ y - F₂ y)) =ᶠ[𝓝[>] 0] fun ε ↦ -H ε := by
    filter_upwards [Ioo_mem_nhdsGT hM_pos] with ε hε
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hH_deriv y (by rw [Set.uIcc_of_le hε.2.le] at hy; exact hε.1.trans_le hy.1))
      (hF_int.mono_set (Set.uIcc_subset_uIcc (by
        rw [Set.uIcc_of_le hM_pos.le]; exact ⟨hε.1.le, hε.2.le⟩) Set.right_mem_uIcc)),
      hHM, zero_sub]
  have h0 : ∫ y in (0 : ℝ)..M, (F₁ y - F₂ y) = 0 :=
    tendsto_nhds_unique (tendsto_intervalIntegral_Ioi_zero hM_pos (hF₁_cont.sub hF₂_cont))
      (Tendsto.congr' hI_eq_H.symm (by simpa using hH_tend.neg))
  rw [intervalIntegral.integral_sub (Set.uIcc_of_le hM_pos.le ▸ hF₁_cont).intervalIntegrable
    (Set.uIcc_of_le hM_pos.le ▸ hF₂_cont).intervalIntegrable, sub_eq_zero] at h0
  rw [hcomb, h0]; refine Eq.trans ?_ (S.haar_integral_symm Lφ (testFun η hη) ⟨x, hx.le⟩ R hR
    (fun y hy ↦ by simp [testFun, hηR y hy]) M (by linarith))
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hM_pos.le] at hy; split_ifs with hy0
  · have hx_abs : (⟨x, hx.le⟩ : Set.Ici (0 : ℝ)) = ⟨|x|, abs_nonneg x⟩ :=
      Subtype.ext (abs_of_pos hx).symm
    have hy_abs : (⟨y, hy0⟩ : Set.Ici (0 : ℝ)) = ⟨|y|, abs_nonneg y⟩ :=
      Subtype.ext (abs_of_nonneg hy0).symm
    dsimp only [F₂]
    rw [hx_abs, hy_abs, ← ofReal_testU_eq S hη x y, ← hy_abs, evenExt_nonneg Lφ hy0]
  · exact absurd hy.1 hy0
private lemma haar_symm_testU {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    (φ : C(Set.Ici (0 : ℝ), ℂ)) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {R : ℝ} (hR : 0 < R)
    (hηR : ∀ y : Set.Ici (0 : ℝ), R ≤ y.val → η (y.val ^ 2) = 0) {u M : ℝ} (hu : |u| + R ≤ M) :
    ∫ y in (0 : ℝ)..M, (testU S η (u, y) : ℂ) * evenExt φ y * (A y : ℂ) =
      ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then @Hypergroup.convEval _ _ _ _ _ _
        S.toCommHypergroup.toHypergroup φ ⟨|u|, abs_nonneg u⟩ ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ)
        else 0) := by
  have hM0 : 0 ≤ M := by linarith [abs_nonneg u]
  refine Eq.trans ?_ (S.haar_integral_symm φ (testFun η hη) ⟨|u|, abs_nonneg u⟩ R hR
    (fun y hy ↦ by simp [testFun, hηR y hy]) M hu)
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hM0] at hy; split_ifs with hy0
  · have hy_abs : (⟨y, hy0⟩ : Set.Ici (0 : ℝ)) = ⟨|y|, abs_nonneg y⟩ :=
      Subtype.ext (abs_of_nonneg hy0).symm
    rw [hy_abs, ← ofReal_testU_eq S hη u y, ← hy_abs, evenExt_nonneg _ hy0]
  · exact absurd hy.1 hy0
private lemma contDiff_evenExt_of_testU_rep {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    (φ : C(Set.Ici (0 : ℝ), ℂ)) {η₀ : ℝ → ℝ} (hη₀ : ContDiff ℝ ∞ η₀) (hη₀s : HasCompactSupport η₀)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (c₀ : ℝ → ℂ) (hc_ne : ∀ M : ℝ, R₀ ≤ M → c₀ M ≠ 0)
    (ψ : ℝ → ℝ → ℂ) (hψ : ∀ M : ℝ, ContDiff ℝ 2 (ψ M))
    (hrep : ∀ (M : ℝ), R₀ ≤ M → ∀ u : ℝ, |u| + R₀ ≤ M →
      ∫ y in (0 : ℝ)..M, (testU S η₀ (u, y) : ℂ) * evenExt φ y * (A y : ℂ) =
        c₀ M * evenExt φ u + ψ M u) : ContDiff ℝ 2 (evenExt φ) := by
  rw [contDiff_iff_contDiffAt]; intro x₀; let K := |x₀| + 1; let M := K + R₀
  obtain ⟨hU₀_cd, _⟩ := S.hyperbolic_pde_test η₀ hη₀ hη₀s
  let w : ℝ → ℂ := fun y ↦ evenExt φ y * (A y : ℂ)
  obtain ⟨hG_cd, _, _⟩ := contDiff_integral_mul_testU hU₀_cd (by positivity : 0 ≤ M)
    ((continuous_evenExt φ.continuous).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (S.continuousOn_A.mono Set.Icc_subset_Ici_self)))
  have hcM : c₀ M ≠ 0 := hc_ne M (by linarith [abs_nonneg x₀])
  have heq : evenExt φ =ᶠ[𝓝 x₀]
      fun u ↦ (c₀ M)⁻¹ * ((∫ y in (0 : ℝ)..M, (testU S η₀ (u, y) : ℂ) * w y) - ψ M u) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨by linarith [neg_le_abs x₀], by linarith [le_abs_self x₀]⟩ : x₀ ∈ Set.Ioo (-K) K)]
      with u hu
    have hr : (∫ y in (0 : ℝ)..M, (testU S η₀ (u, y) : ℂ) * w y) = c₀ M * evenExt φ u + ψ M u := by
      simpa [w, mul_assoc] using
        hrep M (by linarith [abs_nonneg x₀]) u (by linarith [(abs_lt.mpr hu).le])
    rw [hr, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hcM, one_mul]
  exact (((hG_cd.sub (hψ M)).const_smul (c₀ M)⁻¹).contDiffAt).congr_of_eventuallyEq heq
private lemma convEval_eq_of_ode_rep {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {α₀ : ℝ} (hα₀ : Tendsto (fun x : ℝ ↦ x * deriv A x / A x) (𝓝[>] 0) (𝓝 α₀))
    {φ : C(Set.Ici (0 : ℝ), ℂ)} (hφ : ContDiff ℝ 2 (evenExt φ))
    (f : Set.Ici (0 : ℝ) → C(Set.Ici (0 : ℝ), ℂ))
    (hf : ∀ (x : ℝ) (hx : 0 < x) (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η) (_hηs : HasCompactSupport η)
      (R : ℝ) (_hR : 0 < R) (_hηR : ∀ y : Set.Ici (0 : ℝ), R ≤ y.val → η (y.val ^ 2) = 0),
      ∃ G : ℝ → ℂ, (∀ u ∈ Set.Ioo (-(x + 1)) (x + 1), G u = ∫ y in (0 : ℝ)..(x + R + 1),
          (testU S η (u, y) : ℂ) * evenExt φ y * (A y : ℂ)) ∧
        deriv (deriv G) x + (deriv A x / A x : ℂ) * deriv G x = ∫ y in (0 : ℝ)..(x + R + 1),
          (if hy : 0 ≤ y then f ⟨x, hx.le⟩ ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)) :
    let Lφ : C(Set.Ici (0 : ℝ), ℂ) :=
      ⟨sturmLiouvilleOp (A := A) α₀ φ, continuous_sturmLiouvilleOp S hα₀ hφ⟩
    ∀ (x : ℝ) (hx : 0 < x) (y : Set.Ici (0 : ℝ)),
      @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup Lφ ⟨x, hx.le⟩ y =
        f ⟨x, hx.le⟩ y := by
  intro Lφ x hx y
  let f₂ : C(Set.Ici (0 : ℝ), ℂ) :=
    ⟨fun z ↦ @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup Lφ ⟨x, hx.le⟩ z,
      continuous_convEval_left S Lφ ⟨x, hx.le⟩⟩
  let Φ : C(Set.Ici (0 : ℝ), ℂ) :=
    ⟨fun z ↦ f ⟨x, hx.le⟩ z - f₂ z, (f ⟨x, hx.le⟩).continuous.sub f₂.continuous⟩
  have hzero := eq_zero_of_forall_bump_integral_eq_zero S Φ.continuous hx.le
    (fun η R hη hηs hR hηR ↦ ?_) y
  · exact (sub_eq_zero.mp hzero).symm
  · let M := x + R + 1; have hM0 : 0 ≤ M := by linarith
    obtain ⟨G, hG, hG_ode⟩ := hf x hx η hη hηs R hR hηR
    have hid := ode_integral_identity S hα₀ hφ hη hηs hR hηR hx G hG
    have hI : ∀ h : C(Set.Ici (0 : ℝ), ℂ),
        IntervalIntegrable (fun y ↦ evenExt h y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) volume 0 M :=
      fun h ↦ intervalIntegrable_evenExt_mul_bump S h.continuous hη.continuous hM0
    rw [integral_evenExt_eq_dite Φ (fun y ↦ ((η (y ^ 2) : ℝ) : ℂ)) hM0,
      show (fun y ↦ evenExt Φ y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) =
        fun y ↦ evenExt (f ⟨x, hx.le⟩) y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ) -
          evenExt f₂ y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ) from
        funext fun y ↦ by simp [Φ, evenExt_apply]; ring,
      intervalIntegral.integral_sub (hI (f ⟨x, hx.le⟩)) (hI f₂),
      ← integral_evenExt_eq_dite (f ⟨x, hx.le⟩) (fun y ↦ ((η (y ^ 2) : ℝ) : ℂ)) hM0,
      ← integral_evenExt_eq_dite f₂ (fun y ↦ ((η (y ^ 2) : ℝ) : ℂ)) hM0]
    have h1 : (∫ y in (0 : ℝ)..M,
          (if hy : 0 ≤ y then f₂ ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)) =
        deriv (deriv G) x + (deriv A x / A x : ℂ) * deriv G x := by dsimp only [f₂]; exact hid.symm
    rw [h1, hG_ode, sub_self]
private lemma eq_const_mul_m_of_convEval_eq {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {m g : C(Set.Ici (0 : ℝ), ℂ)} (hm0 : m ⟨0, le_rfl⟩ = 1)
    (hconv : ∀ (x : ℝ) (hx : 0 < x) (y : Set.Ici (0 : ℝ)),
      @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup g ⟨x, hx.le⟩ y =
        g ⟨x, hx.le⟩ * m y) :
    ∀ (x : ℝ) (hx : 0 < x), g ⟨x, hx.le⟩ = g ⟨0, le_rfl⟩ * evenExt m x := by
  let _ := S.toCommHypergroup; intro x hx
  have hcomm_y : ∀ (y : ℝ) (hy : 0 < y),
      g ⟨x, hx.le⟩ * m ⟨y, hy.le⟩ = g ⟨y, hy.le⟩ * m ⟨x, hx.le⟩ := fun y hy ↦ by
    rw [← hconv x hx ⟨y, hy.le⟩, Hypergroup.convEval_comm g ⟨x, hx.le⟩ ⟨y, hy.le⟩,
      hconv y hy ⟨x, hx.le⟩]
  have hlimL : Tendsto (fun y : ℝ ↦ g ⟨x, hx.le⟩ * evenExt m y) (𝓝[>] 0)
      (𝓝 (g ⟨x, hx.le⟩ * m ⟨0, le_rfl⟩)) := by
    have hc := ((continuous_const (y := g ⟨x, hx.le⟩)).mul
      (continuous_evenExt m.continuous)).tendsto 0
    rw [Pi.mul_apply, evenExt_nonneg m le_rfl] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hlimR : Tendsto (fun y : ℝ ↦ evenExt g y * m ⟨x, hx.le⟩) (𝓝[>] 0)
      (𝓝 (g ⟨0, le_rfl⟩ * m ⟨x, hx.le⟩)) := by
    have hc := ((continuous_evenExt g.continuous).mul
      (continuous_const (y := m ⟨x, hx.le⟩))).tendsto 0
    rw [Pi.mul_apply, evenExt_nonneg g le_rfl] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hev : (fun y : ℝ ↦ g ⟨x, hx.le⟩ * evenExt m y) =ᶠ[𝓝[>] 0]
      fun y : ℝ ↦ evenExt g y * m ⟨x, hx.le⟩ :=
    eventually_mem_nhdsWithin.mono fun y hy ↦ by
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      dsimp only; rw [evenExt_nonneg _ hy0.le, evenExt_nonneg _ hy0.le]; exact hcomm_y y hy0
  have heq0 := tendsto_nhds_unique hlimL (hlimR.congr' hev.symm)
  rwa [hm0, mul_one, ← evenExt_nonneg m hx.le] at heq0
private lemma deriv_linear_comb_sl {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (a b : ℂ) : (∀ x : ℝ, deriv (fun v ↦ a * f v + b * g v) x = a * deriv f x + b * deriv g x) ∧
    (∀ x : ℝ, deriv (deriv (fun v ↦ a * f v + b * g v)) x =
      a * deriv (deriv f) x + b * deriv (deriv g) x) := by
  have hd1 : ∀ x : ℝ, deriv (fun v ↦ a * f v + b * g v) x = a * deriv f x + b * deriv g x :=
    fun x ↦ ((((hf.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt.const_mul a).add
      (((hg.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt.const_mul b)).deriv
  refine ⟨hd1, fun x ↦ ?_⟩
  rw [show deriv (fun v ↦ a * f v + b * g v) = fun u ↦ a * deriv f u + b * deriv g u from
    funext hd1]
  exact (((((contDiff_succ_iff_deriv.mp (hf.of_le (by norm_num))).2.2).differentiable
    one_ne_zero x).hasDerivAt.const_mul a).add
    ((((contDiff_succ_iff_deriv.mp (hg.of_le (by norm_num))).2.2).differentiable
      one_ne_zero x).hasDerivAt.const_mul b)).deriv
/-- Every exponential function `m` on a Sturm–Liouville hypergroup has a `C²` even extension
satisfying `m 0 = 1`, `(evenExt m)' 0 = 0`, and the Sturm–Liouville eigenvalue equation
`(evenExt m)'' x + (A'(x) / A(x)) (evenExt m)' x = lam * evenExt m x` for all `x > 0`. -/
theorem exponential_contDiff_and_ode {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {m : C(Set.Ici (0 : ℝ), ℂ)}
    (hm : @Hypergroup.IsExponential (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup m) :
    ContDiff ℝ 2 (evenExt m) ∧ m ⟨0, le_rfl⟩ = 1 ∧ deriv (evenExt m) 0 = 0 ∧
      ∃ lam : ℂ, ∀ x : ℝ, 0 < x →
        deriv (deriv (evenExt m)) x + (deriv A x / A x : ℂ) * deriv (evenExt m) x =
          lam * evenExt m x := by
  let _ := S.toCommHypergroup
  have hm0 : m ⟨0, le_rfl⟩ = 1 := by rw [← S.idElem_eq]; exact hm.apply_idElem
  obtain ⟨η₀, R₀, hη₀, hη₀_supp, hR₀, hη₀R, hc_ne⟩ := exists_bump_integral_ne_zero S hm0
  let cm : (ℝ → ℝ) → ℝ → ℂ := fun η M ↦
    ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then m ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)
  have hrep_m : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η) (R : ℝ) (_hR : 0 < R)
      (_hηR : ∀ y : Set.Ici (0 : ℝ), R ≤ y.val → η (y.val ^ 2) = 0)
      (M : ℝ) (u : ℝ) (_hu : |u| + R ≤ M),
      ∫ y in (0 : ℝ)..M, (testU S η (u, y) : ℂ) * evenExt m y * (A y : ℂ) =
        cm η M * evenExt m u := fun η hη R hR hηR M u hu ↦ by
    rw [haar_symm_testU S m hη hR hηR hu, mul_comm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith [abs_nonneg u] : 0 ≤ M)] at hy; split_ifs with hy0
    · rw [hm.convEval_eq ⟨|u|, abs_nonneg u⟩ ⟨y, hy0⟩, evenExt_apply m u]; ring
    · exact absurd hy.1 hy0
  have hcontDiff : ContDiff ℝ 2 (evenExt m) :=
    contDiff_evenExt_of_testU_rep S m hη₀ hη₀_supp hR₀ (cm η₀) hc_ne (fun _ _ ↦ 0)
      (fun _ ↦ contDiff_const) fun M _ u hu ↦ by simpa using hrep_m η₀ hη₀ R₀ hR₀ hη₀R M u hu
  have hd0 : deriv (evenExt m) 0 = 0 := deriv_evenExt_zero_of_differentiableAt
    ((hcontDiff.of_le (by norm_num)).differentiable one_ne_zero 0)
  obtain ⟨α₀, hα₀⟩ := S.tendsto_mul_deriv_div_A
  let Lm : C(Set.Ici (0 : ℝ), ℂ) :=
    ⟨sturmLiouvilleOp (A := A) α₀ m, continuous_sturmLiouvilleOp S hα₀ hcontDiff⟩
  have hconv_Lm := convEval_eq_of_ode_rep S hα₀ hcontDiff (fun x ↦ Lm x • m)
    fun x hx η hη _ R hR hηR ↦ by
      let M := x + R + 1
      refine ⟨fun u ↦ cm η M * evenExt m u + 0 * (0 : ℂ), fun u hu ↦ by
        simpa using (hrep_m η hη R hR hηR M u (by linarith [(abs_lt.mpr hu).le])).symm, ?_⟩
      obtain ⟨hd1, hd2⟩ := deriv_linear_comb_sl hcontDiff (contDiff_const (c := (0 : ℂ))) (cm η M) 0
      have hLm_x : Lm ⟨x, hx.le⟩ =
          deriv (deriv (evenExt m)) x + (deriv A x / A x : ℂ) * deriv (evenExt m) x :=
        ite_eq_right fun h ↦ absurd h hx.ne'
      rw [hd2 x, hd1 x]; simp only [zero_mul, add_zero]
      rw [show cm η M * deriv (deriv (evenExt m)) x +
          (deriv A x / A x : ℂ) * (cm η M * deriv (evenExt m) x) = Lm ⟨x, hx.le⟩ * cm η M from by
        rw [hLm_x]; ring]
      dsimp only [cm]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith : 0 ≤ M)] at hy; split_ifs with hy0
      · simp [smul_apply]; ring
      · exact absurd hy.1 hy0
  refine ⟨hcontDiff, hm0, hd0, Lm ⟨0, le_rfl⟩, fun x hx ↦ ?_⟩
  have heq := eq_const_mul_m_of_convEval_eq S hm0 (fun x hx y ↦ by
    simpa [smul_apply] using hconv_Lm x hx y) x hx
  have hLm_x : Lm ⟨x, hx.le⟩ =
      deriv (deriv (evenExt m)) x + (deriv A x / A x : ℂ) * deriv (evenExt m) x :=
    ite_eq_right fun h ↦ absurd h hx.ne'
  rw [← hLm_x]; exact heq
/-- Every `m`-sine `s` associated to an exponential `m` with eigenvalue `lam` on a
Sturm–Liouville hypergroup has a `C²` even extension satisfying `s 0 = 0`, `(evenExt s)' 0 = 0`,
and `(evenExt s)'' x + (A'(x) / A(x)) (evenExt s)' x - lam * evenExt s x = c * evenExt m x`
for all `x > 0`. -/
theorem mSine_contDiff_and_ode {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {m s : C(Set.Ici (0 : ℝ), ℂ)}
    (hm : @Hypergroup.IsExponential (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup m)
    {lam : ℂ} (hlam : ∀ x : ℝ, 0 < x →
      deriv (deriv (evenExt m)) x + (deriv A x / A x : ℂ) * deriv (evenExt m) x = lam * evenExt m x)
    (hs : @Hypergroup.IsMSine (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup m s) :
    ContDiff ℝ 2 (evenExt s) ∧ s ⟨0, le_rfl⟩ = 0 ∧ deriv (evenExt s) 0 = 0 ∧
      ∃ c : ℂ, ∀ x : ℝ, 0 < x → deriv (deriv (evenExt s)) x +
        (deriv A x / A x : ℂ) * deriv (evenExt s) x - lam * evenExt s x = c * evenExt m x := by
  let _ := S.toCommHypergroup; obtain ⟨hm_cd, hm0, _, _, _⟩ := S.exponential_contDiff_and_ode hm
  have hs0 : s ⟨0, le_rfl⟩ = 0 := by rw [← S.idElem_eq]; exact hs.apply_idElem hm
  obtain ⟨η₀, R₀, hη₀, hη₀_supp, hR₀, hη₀R, hc_ne⟩ := exists_bump_integral_ne_zero S hm0
  let cm : (ℝ → ℝ) → ℝ → ℂ := fun η M ↦
    ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then m ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)
  let cs : (ℝ → ℝ) → ℝ → ℂ := fun η M ↦
    ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then s ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)
  have hsum_bump : ∀ (a b : ℂ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M),
      (∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then
        (a • m + b • s) ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)) =
      a * cm η M + b * cs η M := fun a b η hη {M} hM ↦ by
    rw [integral_evenExt_eq_dite (A := A) (⇑(a • m + b • s)) (fun y ↦ ((η (y ^ 2) : ℝ) : ℂ)) hM,
      show (fun y ↦ evenExt (⇑(a • m + b • s)) y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) =
        fun y ↦ a * (evenExt m y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) +
          b * (evenExt s y * ((η (y ^ 2) : ℝ) : ℂ) * (A y : ℂ)) from
        funext fun y ↦ by simp [evenExt_apply]; ring,
      intervalIntegral.integral_add
        ((intervalIntegrable_evenExt_mul_bump S m.continuous hη.continuous hM).const_mul _)
        ((intervalIntegrable_evenExt_mul_bump S s.continuous hη.continuous hM).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [cm, cs]; rw [integral_evenExt_eq_dite m (fun y ↦ ((η (y ^ 2) : ℝ) : ℂ)) hM,
      integral_evenExt_eq_dite s (fun y ↦ ((η (y ^ 2) : ℝ) : ℂ)) hM]
  have hrep_s : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → ∀ (R : ℝ), 0 < R →
      (∀ y : Set.Ici (0 : ℝ), R ≤ y.val → η (y.val ^ 2) = 0) →
      ∀ (M : ℝ) (u : ℝ), |u| + R ≤ M →
      ∫ y in (0 : ℝ)..M, (testU S η (u, y) : ℂ) * evenExt s y * (A y : ℂ) =
        cm η M * evenExt s u + cs η M * evenExt m u := fun η hη R hR hηR M u hu ↦ by
    have hM0 : 0 ≤ M := by linarith [abs_nonneg u]
    rw [haar_symm_testU S s hη hR hηR hu]
    have heq_fn : (∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then
        @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup
          s ⟨|u|, abs_nonneg u⟩ ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0)) =
        ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then
          (evenExt s u • m + evenExt m u • s) ⟨y, hy⟩ * (η (y ^ 2) : ℂ) * (A y : ℂ) else 0) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hM0] at hy; split_ifs with hy0
      · simp [hs ⟨|u|, abs_nonneg u⟩ ⟨y, hy0⟩, evenExt_apply]
      · exact absurd hy.1 hy0
    rw [heq_fn, hsum_bump _ _ η hη hM0]; ring
  have hcontDiff : ContDiff ℝ 2 (evenExt s) :=
    contDiff_evenExt_of_testU_rep S s hη₀ hη₀_supp hR₀ (cm η₀) hc_ne
      (fun M u ↦ cs η₀ M * evenExt m u) (fun M ↦ hm_cd.const_smul (cs η₀ M))
      (fun M _ u hu ↦ hrep_s η₀ hη₀ R₀ hR₀ hη₀R M u hu)
  have hd0 : deriv (evenExt s) 0 = 0 := deriv_evenExt_zero_of_differentiableAt
    ((hcontDiff.of_le (by norm_num)).differentiable one_ne_zero 0)
  obtain ⟨α₀, hα₀⟩ := S.tendsto_mul_deriv_div_A
  let Ls : C(Set.Ici (0 : ℝ), ℂ) :=
    ⟨sturmLiouvilleOp (A := A) α₀ s, continuous_sturmLiouvilleOp S hα₀ hcontDiff⟩
  have hconv_Ls := convEval_eq_of_ode_rep S hα₀ hcontDiff
    (fun x ↦ Ls x • m + (lam * m x) • s) fun x hx η hη _ R hR hηR ↦ by
      let M := x + R + 1
      let G : ℝ → ℂ := fun u ↦ cm η M * evenExt s u + cs η M * evenExt m u
      refine ⟨G, fun u hu ↦ by
        simpa [G] using (hrep_s η hη R hR hηR M u (by linarith [(abs_lt.mpr hu).le])).symm, ?_⟩
      obtain ⟨hd1, hd2⟩ := deriv_linear_comb_sl hcontDiff hm_cd (cm η M) (cs η M)
      have hLs_x : Ls ⟨x, hx.le⟩ =
          deriv (deriv (evenExt s)) x + (deriv A x / A x : ℂ) * deriv (evenExt s) x :=
        ite_eq_right fun h ↦ absurd h hx.ne'
      have hode_m := hlam x hx; rw [evenExt_nonneg m hx.le] at hode_m
      rw [show deriv (deriv G) x + (deriv A x / A x : ℂ) * deriv G x =
          Ls ⟨x, hx.le⟩ * cm η M + (lam * m ⟨x, hx.le⟩) * cs η M from by
        rw [hd2 x, hd1 x, hLs_x]; linear_combination cs η M * hode_m]
      exact (hsum_bump (Ls ⟨x, hx.le⟩) (lam * m ⟨x, hx.le⟩) η hη (by linarith)).symm
  let w : C(Set.Ici (0 : ℝ), ℂ) := Ls - lam • s
  have hconv_w : ∀ (x : ℝ) (hx : 0 < x) (y : Set.Ici (0 : ℝ)),
      @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup w ⟨x, hx.le⟩ y =
        w ⟨x, hx.le⟩ * m y := fun x hx y ↦ by
    rw [show @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup w ⟨x, hx.le⟩ y =
        @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup Ls ⟨x, hx.le⟩ y -
          lam * @Hypergroup.convEval _ _ _ _ _ _ S.toCommHypergroup.toHypergroup s ⟨x, hx.le⟩ y
        from by simp [w, Hypergroup.convEval_sub, Hypergroup.convEval_smul],
      hconv_Ls x hx y, hs ⟨x, hx.le⟩ y]; simp [w]; ring
  refine ⟨hcontDiff, hs0, hd0, w ⟨0, le_rfl⟩, fun x hx ↦ ?_⟩
  have heq := eq_const_mul_m_of_convEval_eq S hm0 hconv_w x hx
  have hw_x : w ⟨x, hx.le⟩ =
      deriv (deriv (evenExt s)) x + (deriv A x / A x : ℂ) * deriv (evenExt s) x -
        lam * evenExt s x := by
    change Ls ⟨x, hx.le⟩ - lam * s ⟨x, hx.le⟩ = _; rw [evenExt_nonneg s hx.le]
    exact congrArg (· - lam * s ⟨x, hx.le⟩) (ite_eq_right fun h ↦ absurd h hx.ne')
  rw [← hw_x]; exact heq
/-- Uniqueness for the singular Sturm–Liouville initial value problem: if `w : ℝ → ℂ` is `C²`,
satisfies `w 0 = 0` and `deriv w 0 = 0`, and solves
`w''(x) + (A'(x) / A(x)) w'(x) - lam * w(x) = 0` for all `x > 0`, then `w x = 0` for all
`x ≥ 0`. -/
theorem eq_zero_of_sturmLiouville_ode_zero {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {w : ℝ → ℂ} {lam : ℂ} (hw : ContDiff ℝ 2 w) (hw0 : w 0 = 0) (hdw0 : deriv w 0 = 0)
    (hode : ∀ x : ℝ, 0 < x →
      deriv (deriv w) x + (deriv A x / A x : ℂ) * deriv w x - lam * w x = 0) :
    ∀ x : ℝ, 0 ≤ x → w x = 0 := by
  intro b hb; rcases hb.eq_or_lt with rfl | hb_pos; · exact hw0
  obtain ⟨ε₀, hε₀, C₀, hC₀, hratio⟩ := S.A_ratio_bdd_near_zero
  let δ := min ε₀ b; have hδ_pos : 0 < δ := lt_min hε₀ hb_pos
  have hA_Icc := S.continuousOn_A.mono (Set.Icc_subset_Ici_self.trans
    (Set.Ici_subset_Ici.mpr hδ_pos.le) : Set.Icc δ b ⊆ Set.Ici 0)
  obtain ⟨zmin, hzmin_mem, hzmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨δ, Set.left_mem_Icc.mpr (min_le_right _ _)⟩ hA_Icc
  obtain ⟨zmax, hzmax_mem, hzmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨δ, Set.left_mem_Icc.mpr (min_le_right _ _)⟩ hA_Icc
  have hmA_pos : 0 < A zmin := S.A_pos zmin (hδ_pos.trans_le hzmin_mem.1)
  let C := max C₀ 1 * (A zmax / A zmin)
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (div_pos (hmA_pos.trans_le (hzmin hzmax_mem)) hmA_pos)
  have hA_bdd : ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ b → A s ≤ C * A t := fun s t hs hst htb ↦ by
    have hM_ge : 1 ≤ A zmax / A zmin := (one_le_div hmA_pos).mpr (hzmin hzmax_mem)
    rcases le_or_gt t δ with htδ | hδt
    · exact (hratio s t hs hst (htδ.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right
        ((le_max_left C₀ 1).trans (le_mul_of_one_le_right (by positivity) hM_ge))
        (S.A_nonneg (hs.le.trans hst)))
    · have hm_le_At : A zmin ≤ A t := hzmin ⟨hδt.le, htb⟩; rcases le_or_gt s δ with hsδ | hδs
      · calc A s ≤ C₀ * A δ := hratio s δ hs hsδ (min_le_left _ _)
          _ ≤ C₀ * A zmax := mul_le_mul_of_nonneg_left
              (hzmax (Set.left_mem_Icc.mpr (min_le_right _ _))) hC₀.le
          _ = C₀ * (A zmax / A zmin) * A zmin := by field_simp [hmA_pos.ne']
          _ ≤ C * A t := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              hm_le_At hmA_pos.le (by positivity)
      · calc A s ≤ A zmax := hzmax ⟨hδs.le, hst.trans htb⟩
          _ = 1 * (A zmax / A zmin) * A zmin := by field_simp [hmA_pos.ne']
          _ ≤ C * A t := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
              hm_le_At hmA_pos.le (by positivity)
  have hd1_cd : ContDiff ℝ 1 (deriv w) :=
    (contDiff_succ_iff_deriv.mp (hw.of_le (by norm_num))).2.2
  have hAw_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s ↦ (A s : ℂ) * deriv w s) (lam * (A t : ℂ) * w t) t := fun t ht ↦ by
    refine (((S.differentiableAt_A ht).hasDerivAt.ofReal_comp).mul
      (hd1_cd.differentiable one_ne_zero t).hasDerivAt).congr_deriv ?_
    have hh : (A t : ℂ) * (deriv (deriv w) t + (deriv A t / A t : ℂ) * deriv w t - lam * w t) = 0 :=
      by rw [hode t ht, mul_zero]
    rw [mul_sub, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (S.A_pos t ht).ne')] at hh
    linear_combination hh
  have hAw_int_eq : ∀ t : ℝ, 0 < t →
      (A t : ℂ) * deriv w t = ∫ s in (0 : ℝ)..t, lam * (A s : ℂ) * w s := fun t ht ↦ by
    have hc : ContinuousOn (fun s : ℝ ↦ lam * (A s : ℂ) * w s) (Set.Icc 0 t) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (S.continuousOn_A.mono Set.Icc_subset_Ici_self))).mul hw.continuous.continuousOn
    have hI : IntervalIntegrable (fun s : ℝ ↦ lam * (A s : ℂ) * w s) volume 0 t :=
      (Set.uIcc_of_le ht.le ▸ hc).intervalIntegrable
    have hdw0' : Tendsto (deriv w) (𝓝[>] 0) (𝓝 0) := by
      rw [← hdw0]; exact hd1_cd.continuous.continuousAt.mono_left nhdsWithin_le_nhds
    have hlim_L : Tendsto (fun ε : ℝ ↦ (A t : ℂ) * deriv w t - (A ε : ℂ) * deriv w ε) (𝓝[>] 0)
        (𝓝 ((A t : ℂ) * deriv w t)) := by
      simpa using tendsto_const_nhds.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((S.continuousOn_A 0 Set.self_mem_Ici).mono_left
          (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))).mul hdw0')
    have hev : (fun ε : ℝ ↦ (A t : ℂ) * deriv w t - (A ε : ℂ) * deriv w ε) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∫ s in ε..t, lam * (A s : ℂ) * w s := by
      filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hAw_deriv s (by
          rw [Set.uIcc_of_le hε.2.le] at hs; exact hε.1.trans_le hs.1))
        (hI.mono_set (Set.uIcc_subset_uIcc (by
          rw [Set.uIcc_of_le ht.le]; exact ⟨hε.1.le, hε.2.le⟩) Set.right_mem_uIcc))).symm
    exact tendsto_nhds_unique hlim_L ((tendsto_intervalIntegral_Ioi_zero ht hc).congr' hev.symm)
  have hdw_le : ∀ t ∈ Set.Icc 0 b, ‖deriv w t‖ ≤ (C * ‖lam‖) * ∫ s in (0 : ℝ)..t, ‖w s‖ := by
    intro t ht; rcases ht.1.eq_or_lt with rfl | ht_pos; · simp [hdw0]
    have hAt_pos : 0 < A t := S.A_pos t ht_pos
    have hnorm : A t * ‖deriv w t‖ ≤ ∫ s in (0 : ℝ)..t, ‖lam * (A s : ℂ) * w s‖ := by
      rw [← Real.norm_of_nonneg hAt_pos.le, ← Complex.norm_real, ← norm_mul, hAw_int_eq t ht_pos]
      exact intervalIntegral.norm_integral_le_integral_norm ht_pos.le
    have hmono : ∫ s in (0 : ℝ)..t, ‖lam * (A s : ℂ) * w s‖ ≤
        (‖lam‖ * (C * A t)) * ∫ s in (0 : ℝ)..t, ‖w s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht_pos.le
        (Set.uIcc_of_le ht_pos.le ▸ ((continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (S.continuousOn_A.mono Set.Icc_subset_Ici_self))).mul
          hw.continuous.continuousOn).norm).intervalIntegrable
        ((continuous_const.mul hw.continuous.norm).intervalIntegrable 0 t) fun s hs ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (S.A_nonneg hs.1)]
      have hAs_le : A s ≤ C * A t := by
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · exact le_of_tendsto ((S.continuousOn_A 0 Set.self_mem_Ici).mono_left
            (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) (by
              filter_upwards [Ioo_mem_nhdsGT ht_pos] with r hr; exact hA_bdd r t hr.1 hr.2.le ht.2)
        · exact hA_bdd s t hs_pos hs.2 ht.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAs_le (norm_nonneg _))
        (norm_nonneg _)
    exact (mul_le_mul_iff_right₀ hAt_pos).mp (hnorm.trans (hmono.trans_eq (by ring)))
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖w s‖
  have hg_cont : Continuous g :=
    intervalIntegral.continuous_primitive (fun a c ↦ hw.continuous.norm.intervalIntegrable a c) 0
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ‖w t‖ t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hw.continuous.norm.intervalIntegrable 0 t)
      (hw.continuous.norm.stronglyMeasurableAtFilter _ _) hw.continuous.norm.continuousAt
  have hg_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → g s ≤ g t := fun {s t} hs hst ↦ by
    have hI : IntervalIntegrable (fun u ↦ ‖w u‖) volume 0 t :=
      hw.continuous.norm.intervalIntegrable 0 t
    have hmem : s ∈ Set.uIcc 0 t := by rw [Set.uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩
    have ha := intervalIntegral.integral_add_adjacent_intervals (hI.mono_set
      (Set.uIcc_subset_uIcc_left hmem)) (hI.mono_set (Set.uIcc_subset_uIcc_right hmem))
    have hnn : 0 ≤ ∫ u in s..t, ‖w u‖ :=
      intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
    dsimp only [g]; linarith
  have hw_le_g : ∀ t ∈ Set.Icc 0 b, ‖w t‖ ≤ (C * ‖lam‖ * b) * g t := fun t ht ↦ by
    have hFTC : w t = ∫ s in (0 : ℝ)..t, deriv w s := by
      simpa [hw0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
        ((hw.of_le (by norm_num)).differentiable one_ne_zero s).hasDerivAt)
        (hd1_cd.continuous.intervalIntegrable 0 t)).symm
    calc ‖w t‖ = ‖∫ s in (0 : ℝ)..t, deriv w s‖ := by rw [hFTC]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖deriv w s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, (C * ‖lam‖) * g t :=
          intervalIntegral.integral_mono_on ht.1 (hd1_cd.continuous.norm.intervalIntegrable 0 t)
            (intervalIntegrable_const (μ := volume)) fun s hs ↦ (hdw_le s
              ⟨hs.1, hs.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left (hg_mono hs.1 hs.2)
              (by positivity))
      _ = (C * ‖lam‖ * t) * g t := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      _ ≤ (C * ‖lam‖ * b) * g t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2
          (by positivity)) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _)
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := g) (f' := fun t ↦ ‖w t‖) (δ := 0) (K := C * ‖lam‖ * b) (ε := 0) (a := 0) (b := b)
    hg_cont.continuousOn (fun t _ r hr ↦ (((hg_deriv t).tendsto_slope.mono_left
      (nhdsWithin_mono _ fun _ hz ↦ ne_of_gt hz)).eventually (gt_mem_nhds hr)).frequently.mono
        fun z hz ↦ by simpa [slope_def_field, div_eq_inv_mul] using hz)
    (by simp [g]) (fun t ht ↦ by simpa using hw_le_g t (Set.Ico_subset_Icc_self ht))
  have hgb0 : g b ≤ 0 := by
    simpa [gronwallBound_ε0_δ0] using hgron b (Set.right_mem_Icc.mpr hb_pos.le)
  exact norm_le_zero_iff.mp ((hw_le_g b (Set.right_mem_Icc.mpr hb_pos.le)).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hgb0))
/-- For every exponential `m` and every variety `V` on a Sturm–Liouville hypergroup, the `m`-sine
subspace `Hypergroup.mSineSubmodule V m` has complex dimension at most `1`. -/
theorem finrank_mSineSubmodule_le_one {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {m : C(Set.Ici (0 : ℝ), ℂ)}
    (hm : @Hypergroup.IsExponential (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup m)
    (V : @Hypergroup.Variety (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup) :
    Module.finrank ℂ (@Hypergroup.mSineSubmodule (Set.Ici (0 : ℝ)) _ _ _ _ _
        S.toCommHypergroup.toHypergroup V m) ≤ 1 := by
  let _ := S.toCommHypergroup; let M := @Hypergroup.mSineSubmodule (Set.Ici (0 : ℝ)) _ _ _ _ _
    S.toCommHypergroup.toHypergroup V m
  change Module.finrank ℂ ↥M ≤ 1; by_cases hbot : M = ⊥
  · rw [hbot, finrank_bot]; exact zero_le_one
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨_, _, _, lam, hlam⟩ := S.exponential_contDiff_and_ode hm
  have hs₀_ms : @Hypergroup.IsMSine (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup m
      s₀ := ((@Hypergroup.mem_mSineSubmodule_iff (Set.Ici (0 : ℝ)) _ _ _ _ _
        S.toCommHypergroup.toHypergroup V m s₀).mp hs₀_mem).2
  obtain ⟨hs₀_cd, hs₀_0, hds₀_0, c₀, hc₀⟩ := S.mSine_contDiff_and_ode hm hlam hs₀_ms
  have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ hs₀_ne (DFunLike.ext _ _ fun t ↦ by
    rw [← evenExt_coe s₀ t]; exact S.eq_zero_of_sturmLiouville_ode_zero hs₀_cd
      (by rw [evenExt_nonneg _ le_rfl, hs₀_0]) hds₀_0
      (fun x hx ↦ by simpa [hc0] using hc₀ x hx) t.val (Set.mem_Ici.mp t.property))
  have hle : M ≤ ℂ ∙ s₀ := fun s hs_mem ↦ by
    have hs_ms : @Hypergroup.IsMSine (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup m
        s := ((@Hypergroup.mem_mSineSubmodule_iff (Set.Ici (0 : ℝ)) _ _ _ _ _
          S.toCommHypergroup.toHypergroup V m s).mp hs_mem).2
    obtain ⟨hs_cd, hs_0, hds_0, c, hc⟩ := S.mSine_contDiff_and_ode hm hlam hs_ms
    obtain ⟨hdw1, hdw2⟩ := deriv_linear_comb_sl hs_cd hs₀_cd c₀ (-c)
    let w : ℝ → ℂ := fun x ↦ c₀ * evenExt s x + -c * evenExt s₀ x
    have hw_zero := S.eq_zero_of_sturmLiouville_ode_zero (w := w) (lam := lam)
      ((contDiff_const.mul hs_cd).add (contDiff_const.mul hs₀_cd))
      (by simp only [w, evenExt_nonneg _ le_rfl, hs_0, hs₀_0, mul_zero, add_zero])
      (by rw [hdw1 0, hds_0, hds₀_0]; ring) (fun x hx ↦ by
        rw [hdw2 x, hdw1 x]; dsimp only [w]; linear_combination c₀ * hc x hx - c * hc₀ x hx)
    rw [Submodule.mem_span_singleton]; refine ⟨c / c₀, DFunLike.ext _ _ fun t ↦ ?_⟩
    have hmul : c₀ * s t = c * s₀ t := by
      have := hw_zero t.val (Set.mem_Ici.mp t.property); dsimp only [w] at this
      rw [evenExt_coe, evenExt_coe] at this; linear_combination this
    simp only [smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hc₀_ne]; linear_combination -hmul
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hs₀_ne).le
end SpectralTheory

section Cosine

private noncomputable def cosineMeasure (x y : Set.Ici (0 : ℝ)) : Measure (Set.Ici (0 : ℝ)) :=
  (1 / 2 : ENNReal) • Measure.dirac ⟨|x.val - y.val|, abs_nonneg _⟩ +
    (1 / 2 : ENNReal) • Measure.dirac ⟨x.val + y.val, add_nonneg x.property y.property⟩
private lemma support_half_dirac_add (a b : Set.Ici (0 : ℝ)) :
    ((1 / 2 : ENNReal) • Measure.dirac a + (1 / 2 : ENNReal) • Measure.dirac b).support =
      {a, b} := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed
      (isClosed_singleton.union isClosed_singleton) ?_) fun t ht ↦ ?_
  · rw [mem_ae_iff]
    have ha : a ∉ ({a, b} : Set (Set.Ici (0 : ℝ)))ᶜ := fun h ↦ h (Or.inl rfl)
    have hb : b ∉ ({a, b} : Set (Set.Ici (0 : ℝ)))ᶜ := fun h ↦ h (Or.inr rfl)
    simp [ha, hb]
  · rw [Measure.mem_support_iff_forall]; intro U hU; obtain ⟨V, hVU, hVo, htV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hVo.measurableSet]
    have hhalf : (0 : ENNReal) < (1 / 2 : ENNReal) := by norm_num
    rcases ht with rfl | rfl
    · rw [Set.indicator_of_mem htV, Pi.one_apply, mul_one]; exact lt_of_lt_of_le hhalf le_self_add
    · rw [Set.indicator_of_mem htV, Pi.one_apply, mul_one]; exact lt_of_lt_of_le hhalf le_add_self
private lemma integral_cosineMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Set.Ici (0 : ℝ) → E) (x y : Set.Ici (0 : ℝ)) :
    ∫ t, h t ∂(cosineMeasure x y) =
      (1 / 2 : ℝ) • h ⟨|x.val - y.val|, abs_nonneg _⟩ +
        (1 / 2 : ℝ) • h ⟨x.val + y.val, add_nonneg x.property y.property⟩ := by
  have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  rw [cosineMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure hhalf)
    ((integrable_dirac (by simp)).smul_measure hhalf), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    show ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) by norm_num]
private lemma cosine_assoc_real {E : Type*} [AddCommMonoid E] (h : ℝ → E) {a b c : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) :
    h |(|a - b| - c)| + h (|a - b| + c) + (h |a + b - c| + h (a + b + c)) =
      h |a - (|b - c|)| + h (a + (|b - c|)) + (h |a - (b + c)| + h (a + (b + c))) := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm b c,
      abs_of_nonneg (sub_nonneg.mpr hbc),
      show |b - a - c| = a + (c - b) from by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring,
      show b - a + c = |a - (b + c)| from by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring,
      show |a + b - c| = |a - (c - b)| from by congr 1; ring,
      show a + b + c = a + (b + c) from add_assoc _ _ _]; abel
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcb),
      show |b - a - c| = |a - (b - c)| from by rw [← abs_neg (a - (b - c))]; congr 1; ring,
      show b - a + c = |a - (b + c)| from by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring,
      show |a + b - c| = a + (b - c) from by rw [abs_of_nonneg (by linarith)]; ring,
      show a + b + c = a + (b + c) from add_assoc _ _ _]; abel
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_sub_comm b c, abs_of_nonneg (sub_nonneg.mpr hbc),
      show |a - b - c| = |a - (b + c)| from by congr 1; ring,
      show a - b + c = a + (c - b) from by ring,
      show |a + b - c| = |a - (c - b)| from by congr 1; ring,
      show a + b + c = a + (b + c) from add_assoc _ _ _]; abel
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hcb),
      show |a - b - c| = |a - (b + c)| from by congr 1; ring,
      show a - b + c = |a - (b - c)| from by rw [abs_of_nonneg (by linarith)]; ring,
      show |a + b - c| = a + (b - c) from by rw [abs_of_nonneg (by linarith)]; ring,
      show a + b + c = a + (b + c) from add_assoc _ _ _]; abel
/-- The cosine convolution on `Set.Ici (0 : ℝ)`: `(1 / 2) δ_{|x - y|} + (1 / 2) δ_{x + y}`. -/
@[expose]
noncomputable def cosineConv (x y : Set.Ici (0 : ℝ)) :
    MeasureTheory.ProbabilityMeasure (Set.Ici (0 : ℝ)) :=
  ⟨(1 / 2 : ENNReal) • Measure.dirac ⟨|x.val - y.val|, abs_nonneg _⟩ +
    (1 / 2 : ENNReal) • Measure.dirac ⟨x.val + y.val, add_nonneg x.property y.property⟩,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩
/-- Definitional unfolding of `SturmLiouvilleHypergroup.cosineConv`. -/
theorem cosineConv_def (x y : Set.Ici (0 : ℝ)) :
    (cosineConv x y : Measure (Set.Ici (0 : ℝ))) =
      (1 / 2 : ENNReal) • Measure.dirac ⟨|x.val - y.val|, abs_nonneg _⟩ +
        (1 / 2 : ENNReal) • Measure.dirac ⟨x.val + y.val, add_nonneg x.property y.property⟩ := rfl
private lemma cosineConv_eq_cosineMeasure (x y : Set.Ici (0 : ℝ)) :
    (cosineConv x y : Measure (Set.Ici (0 : ℝ))) = cosineMeasure x y := rfl
/-- The commutative hypergroup structure underlying the cosine hypergroup on `Set.Ici (0 : ℝ)`. -/
@[expose, instance_reducible]
noncomputable def cosineCommHypergroup : CommHypergroup (Set.Ici (0 : ℝ)) where
  idElem := ⟨0, le_rfl⟩; inv := id; conv := cosineConv
  continuous_inv := continuous_id; inv_inv _ := rfl; inv_idElem := rfl
  conv_idElem_left x := by
    rw [cosineConv_eq_cosineMeasure, cosineMeasure]; have hx0 : 0 ≤ x.val :=
        Set.mem_Ici.mp x.property
    rw [show (⟨|(0 : ℝ) - x.val|, abs_nonneg _⟩ : Set.Ici (0 : ℝ)) = x from by
        ext; simp [abs_of_nonneg hx0],
      show (⟨(0 : ℝ) + x.val, add_nonneg le_rfl hx0⟩ : Set.Ici (0 : ℝ)) = x from by ext; simp,
      ← add_smul, ENNReal.add_halves 1, one_smul]
  conv_idElem_right x := by
    rw [cosineConv_eq_cosineMeasure, cosineMeasure]; have hx0 : 0 ≤ x.val :=
        Set.mem_Ici.mp x.property
    rw [show (⟨|x.val - (0 : ℝ)|, abs_nonneg _⟩ : Set.Ici (0 : ℝ)) = x from by
        ext; simp [abs_of_nonneg hx0],
      show (⟨x.val + (0 : ℝ), add_nonneg hx0 le_rfl⟩ : Set.Ici (0 : ℝ)) = x from by ext; simp,
      ← add_smul, ENNReal.add_halves 1, one_smul]
  isCompact_support_conv x y := by
    rw [cosineConv_eq_cosineMeasure, cosineMeasure, support_half_dirac_add]
    exact (Set.toFinite _).isCompact
  ae_mem_support_conv x y := by
    rw [cosineConv_eq_cosineMeasure, cosineMeasure, support_half_dirac_add, ae_iff]
    let S : Set (Set.Ici (0 : ℝ)) :=
      {⟨|x.val - y.val|, abs_nonneg _⟩, ⟨x.val + y.val, add_nonneg x.property y.property⟩}
    have hms : MeasurableSet (Sᶜ) :=
      (isClosed_singleton.union isClosed_singleton).isOpen_compl.measurableSet
    have ha : (⟨|x.val - y.val|, abs_nonneg _⟩ : Set.Ici (0 : ℝ)) ∉ Sᶜ := fun h ↦ h (Or.inl rfl)
    have hb : (⟨x.val + y.val, add_nonneg x.property y.property⟩ : Set.Ici (0 : ℝ)) ∉ Sᶜ :=
        fun h ↦ h (Or.inr rfl)
    rw [show {t : Set.Ici (0 : ℝ) | ¬t ∈ S} = Sᶜ from rfl]
    simp [Measure.dirac_apply' _ hms, ha, hb]
  support_conv_compact_subset K L hK hL := by
    refine ⟨(fun p : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦ ⟨|p.1.val - p.2.val|, abs_nonneg _⟩) ''
        (K ×ˢ L) ∪ (fun p : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦
          ⟨p.1.val + p.2.val, add_nonneg p.1.property p.2.property⟩) '' (K ×ˢ L),
      ((hK.prod hL).image ((continuous_abs.comp ((continuous_subtypeVal.comp continuous_fst).sub
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk fun _ ↦ abs_nonneg _)).union
      ((hK.prod hL).image (((continuous_subtypeVal.comp continuous_fst).add
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk fun p ↦
          add_nonneg p.1.property p.2.property)), fun x hx y hy t ht ↦ ?_⟩
    rw [cosineConv_eq_cosineMeasure, cosineMeasure, support_half_dirac_add] at ht
    rcases ht with rfl | rfl <;> [exact Or.inl ⟨(x, y), ⟨hx, hy⟩, rfl⟩;
      exact Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩]
  continuous_integral_conv h := by
    rw [show (fun p : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦
        ∫ t, h t ∂(cosineConv p.1 p.2 : Measure (Set.Ici (0 : ℝ)))) = fun p ↦
        ((1 / 2 : ℝ) • h ⟨|p.1.val - p.2.val|, abs_nonneg _⟩ +
          (1 / 2 : ℝ) • h ⟨p.1.val + p.2.val, add_nonneg p.1.property p.2.property⟩) from
      funext fun p ↦ by rw [cosineConv_eq_cosineMeasure]; exact integral_cosineMeasure h p.1 p.2]
    exact ((h.continuous.comp ((continuous_abs.comp ((continuous_subtypeVal.comp
        continuous_fst).sub (continuous_subtypeVal.comp continuous_snd))).subtype_mk
        fun _ ↦ abs_nonneg _)).const_smul (1 / 2 : ℝ)).add
      ((h.continuous.comp (((continuous_subtypeVal.comp continuous_fst).add
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk
        fun p ↦ add_nonneg p.1.property p.2.property)).const_smul (1 / 2 : ℝ))
  conv_assoc_integral h x y z := by
    let h₀ : ℝ → ℂ := fun r ↦ h ⟨max r 0, le_max_right r 0⟩
    have hrw : ∀ a b : Set.Ici (0 : ℝ),
        (∫ t, h t ∂(cosineConv a b : Measure (Set.Ici (0 : ℝ)))) =
          (1 / 2 : ℝ) • h₀ |a.val - b.val| + (1 / 2 : ℝ) • h₀ (a.val + b.val) := fun a b ↦ by
      rw [cosineConv_eq_cosineMeasure, integral_cosineMeasure]
      congr 2 <;> exact congrArg h (Subtype.ext (max_eq_left (by
        first | exact abs_nonneg _ | exact add_nonneg a.property b.property)).symm)
    have hsmul : ∀ (a b c d : ℂ), (1 / 2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) =
        ((1 / 4 : ℝ) • (a + b + (c + d))) := fun a b c d ↦ by
      simp only [Complex.real_smul]; push_cast; ring
    simp_rw [hrw]; rw [cosineConv_eq_cosineMeasure, integral_cosineMeasure,
      cosineConv_eq_cosineMeasure, integral_cosineMeasure]; dsimp only
    rw [hsmul, hsmul, cosine_assoc_real h₀ (Set.mem_Ici.mp x.property) (Set.mem_Ici.mp y.property)
      (Set.mem_Ici.mp z.property)]
  conv_inv x y := by
    simp only [id_eq, Measure.map_id, cosineConv_eq_cosineMeasure]
    rw [cosineMeasure, cosineMeasure,
      show (⟨|x.val - y.val|, abs_nonneg _⟩ : Set.Ici (0 : ℝ)) =
          ⟨|y.val - x.val|, abs_nonneg _⟩ from
        by ext; exact abs_sub_comm x.val y.val,
      show (⟨x.val + y.val, add_nonneg x.property y.property⟩ : Set.Ici (0 : ℝ)) =
        ⟨y.val + x.val, add_nonneg y.property x.property⟩ from by ext; exact add_comm x.val y.val]
  idElem_mem_support_conv_iff x y := by
    rw [cosineConv_eq_cosineMeasure, cosineMeasure, support_half_dirac_add]
    simp only [id_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    have hx0 : 0 ≤ x.val := Set.mem_Ici.mp x.property; have hy0 : 0 ≤ y.val :=
        Set.mem_Ici.mp y.property
    refine ⟨?_, fun hxy ↦ by rw [hxy]; exact Or.inl (by simp)⟩; rintro (h | h)
    · exact sub_eq_zero.mp (abs_eq_zero.mp h.symm)
    · exact (by linarith : x.val = 0).trans (by linarith : y.val = 0).symm
  conv_comm x y := by apply MeasureTheory.ProbabilityMeasure.toMeasure_injective; rw [
      cosineConv_eq_cosineMeasure, cosineConv_eq_cosineMeasure, cosineMeasure, cosineMeasure,
      show (⟨|x.val - y.val|, abs_nonneg _⟩ : Set.Ici (0 : ℝ)) =
          ⟨|y.val - x.val|, abs_nonneg _⟩ from
        by ext; exact abs_sub_comm x.val y.val,
      show (⟨x.val + y.val, add_nonneg x.property y.property⟩ : Set.Ici (0 : ℝ)) =
        ⟨y.val + x.val, add_nonneg y.property x.property⟩ from by ext; exact add_comm x.val y.val]
/-- Convolution evaluation formula for `cosineCommHypergroup`. -/
@[simp, grind =] theorem convEval_cosineCommHypergroup (h : C(Set.Ici (0 : ℝ), ℂ))
    (x y : Set.Ici (0 : ℝ)) :
    @Hypergroup.convEval _ _ _ _ _ _ cosineCommHypergroup.toHypergroup h x y =
      (1 / 2 : ℂ) * (h ⟨|x.val - y.val|, abs_nonneg _⟩ + h ⟨x.val +
          y.val, add_nonneg x.property y.property⟩) := by
  rw [@Hypergroup.convEval_def _ _ _ _ _ _ cosineCommHypergroup.toHypergroup]
  have heq : ((cosineCommHypergroup.conv x y) : Measure (Set.Ici (0 : ℝ))) =
      cosineMeasure x y := cosineConv_eq_cosineMeasure x y
  rw [heq, integral_cosineMeasure, Complex.real_smul, Complex.real_smul]; push_cast; ring
private lemma abs_sub_sq_add_add_sq_symm {E : Type*} (φ : ℝ → E) (x y : ℝ) :
    (fun (p : ℝ × ℝ) ↦ (φ p.1, φ p.2)) (|(|x| - |y|)| ^ 2, (|x| + |y|) ^ 2) =
      if (0 ≤ x ↔ 0 ≤ y) then (φ ((x - y) ^ 2), φ ((x + y) ^ 2))
      else (φ ((x + y) ^ 2), φ ((x - y) ^ 2)) := by
  by_cases h : (0 ≤ x ↔ 0 ≤ y)
  · simp only [h, ↓reduceIte, Prod.mk.injEq, sq_abs]; rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (h.mp hx)]; exact ⟨rfl, rfl⟩
    · have hy : y < 0 := lt_of_not_ge fun hy0 ↦ hx.not_ge (h.mpr hy0)
      rw [abs_of_neg hx, abs_of_neg hy]; exact ⟨congrArg φ (by ring), congrArg φ (by ring)⟩
  · simp only [h, ↓reduceIte, Prod.mk.injEq, sq_abs]; rcases le_or_gt 0 x with hx | hx
    · have hy : y < 0 := lt_of_not_ge fun hy0 ↦ h ⟨fun _ ↦ hy0, fun _ ↦ hx⟩
      rw [abs_of_neg hy, abs_of_nonneg hx]; exact ⟨congrArg φ (by ring), congrArg φ (by ring)⟩
    · have hy : 0 ≤ y := not_lt.mp fun hy0 ↦
        h ⟨fun h0 ↦ absurd h0 hx.not_ge, fun h0 ↦ absurd h0 hy0.not_ge⟩
      rw [abs_of_neg hx, abs_of_nonneg hy]; exact ⟨congrArg φ (by ring), congrArg φ (by ring)⟩
private theorem cosine_support_conv_subset (x y t : Set.Ici (0 : ℝ))
    (ht : t ∈ (cosineCommHypergroup.conv x y : Measure (Set.Ici (0 : ℝ))).support) :
    |x.val - y.val| ≤ t.val ∧ t.val ≤ x.val + y.val := by
  have hx0 : 0 ≤ x.val := Set.mem_Ici.mp x.property; have hy0 : 0 ≤ y.val :=
      Set.mem_Ici.mp y.property
  have hsup : (cosineCommHypergroup.conv x y : Measure (Set.Ici (0 : ℝ))) = cosineMeasure x y :=
    cosineConv_eq_cosineMeasure x y
  rw [hsup, cosineMeasure, support_half_dirac_add] at ht; rcases ht with rfl | rfl
  · exact ⟨le_rfl, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, le_rfl⟩
private lemma intervalIntegral_tail_eq_zero {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : Continuous f) (hzero : ∀ u, b ≤ u → f u = 0) : ∫ u in a..c, f u = ∫ u in a..b, f u := by
  have hI : IntervalIntegrable f volume a c := hf.intervalIntegrable a c
  have hmem : b ∈ Set.uIcc a c := by rw [Set.uIcc_of_le (hab.trans hbc)]; exact ⟨hab, hbc⟩
  have h0 : ∫ u in b..c, f u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun u hu ↦
      (by rw [Set.uIcc_of_le hbc] at hu; exact hzero u hu.1), intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (Set.uIcc_subset_uIcc_left hmem)) (hI.mono_set (Set.uIcc_subset_uIcc_right hmem)),
    h0, add_zero]
private lemma cosine_conv_integral_split (p q : C(Set.Ici (0 : ℝ), ℂ)) (x : Set.Ici (0 : ℝ))
    {M : ℝ} (hM : 0 ≤ M) : (∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then @Hypergroup.convEval _ _ _ _ _ _
      cosineCommHypergroup.toHypergroup p x ⟨y, hy⟩ * q ⟨y, hy⟩ * ((1 : ℝ) : ℂ) else 0)) =
      (1 / 2 : ℂ) * ((∫ y in (0 : ℝ)..M, evenExt p |x.val - y| * evenExt q y) +
        ∫ y in (0 : ℝ)..M, evenExt p (x.val + y) * evenExt q y) := by
  have hx0 : 0 ≤ x.val := Set.mem_Ici.mp x.property
  have hp := continuous_evenExt p.continuous; have hq := continuous_evenExt q.continuous
  have hc : ∀ y ∈ Set.uIcc 0 M, (if hy : 0 ≤ y then @Hypergroup.convEval _ _ _ _ _ _
        cosineCommHypergroup.toHypergroup p x ⟨y, hy⟩ * q ⟨y, hy⟩ * ((1 : ℝ) : ℂ) else 0) =
      (1 / 2 : ℂ) * (evenExt p |x.val - y| * evenExt q y +
        evenExt p (x.val + y) * evenExt q y) := fun y hy ↦ by
    rw [Set.uIcc_of_le hM] at hy; split_ifs with hy0
    · rw [convEval_cosineCommHypergroup, ← evenExt_nonneg p (abs_nonneg _),
        ← evenExt_nonneg p (add_nonneg hx0 hy0), ← evenExt_nonneg q hy0]; push_cast; ring
    · exact absurd hy.1 hy0
  have hi1 : IntervalIntegrable (fun y ↦ evenExt p |x.val - y| * evenExt q y) volume 0 M :=
    ((hp.comp (continuous_abs.comp (continuous_const.sub continuous_id))).mul hq).intervalIntegrable
      _ _
  have hi2 : IntervalIntegrable (fun y ↦ evenExt p (x.val + y) * evenExt q y) volume 0 M :=
    ((hp.comp (continuous_const.add continuous_id)).mul hq).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi1 hi2]
private theorem cosine_haar_integral_symm (f g : C(Set.Ici (0 : ℝ), ℂ)) (x : Set.Ici (0 : ℝ))
    (R : ℝ) (hR : 0 < R) (hg : ∀ y : Set.Ici (0 : ℝ), R ≤ y.val → g y = 0)
    (M : ℝ) (hM : x.val + R ≤ M) :
    ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then @Hypergroup.convEval _ _ _ _ _ _
      cosineCommHypergroup.toHypergroup g x ⟨y, hy⟩ * f ⟨y, hy⟩ * ((1 : ℝ) : ℂ) else 0) =
    ∫ y in (0 : ℝ)..M, (if hy : 0 ≤ y then @Hypergroup.convEval _ _ _ _ _ _
      cosineCommHypergroup.toHypergroup f x ⟨y, hy⟩ * g ⟨y, hy⟩ * ((1 : ℝ) : ℂ) else 0) := by
  have hx0 : 0 ≤ x.val := Set.mem_Ici.mp x.property; have hM0 : 0 ≤ M := by linarith
  have hRM : R ≤ M := by linarith
  have hxM : x.val ≤ M := by linarith
  have hf := continuous_evenExt f.continuous; have hg_c := continuous_evenExt g.continuous
  have hg_zero : ∀ u : ℝ, R ≤ u → evenExt g u = 0 := fun u hu ↦ by
    rw [evenExt_nonneg g (hR.le.trans hu)]; exact hg ⟨u, hR.le.trans hu⟩ hu
  rw [cosine_conv_integral_split g f x hM0, cosine_conv_integral_split f g x hM0,
    intervalIntegral.integral_congr (f := fun y ↦ evenExt f |x.val - y| * evenExt g y)
      (g := fun u ↦ evenExt g u * evenExt f |x.val - u|) fun _ _ ↦ mul_comm _ _,
    intervalIntegral.integral_congr (f := fun y ↦ evenExt f (x.val + y) * evenExt g y)
      (g := fun u ↦ evenExt g u * evenExt f (x.val + u)) fun _ _ ↦ mul_comm _ _]
  congr 1
  have hint_abs : IntervalIntegrable (fun y ↦ evenExt g |x.val - y| * evenExt f y) volume 0 M :=
    ((hg_c.comp (continuous_abs.comp (continuous_const.sub continuous_id))).mul
      hf).intervalIntegrable _ _
  have hmem_x : x.val ∈ Set.uIcc 0 M := by rw [Set.uIcc_of_le hM0]; exact ⟨hx0, hxM⟩
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint_abs.mono_set (Set.uIcc_subset_uIcc_left hmem_x))
    (hint_abs.mono_set (Set.uIcc_subset_uIcc_right hmem_x))).symm
  have hpart1 : ∫ y in (0 : ℝ)..x.val, evenExt g |x.val - y| * evenExt f y =
      ∫ u in (0 : ℝ)..x.val, evenExt g u * evenExt f |x.val - u| := by
    calc ∫ y in (0 : ℝ)..x.val, evenExt g |x.val - y| * evenExt f y
        = ∫ y in (0 : ℝ)..x.val, evenExt g (x.val - y) * evenExt f y :=
            intervalIntegral.integral_congr fun y hy ↦ by
              rw [Set.uIcc_of_le hx0] at hy; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      _ = ∫ u in (0 : ℝ)..x.val, evenExt g u * evenExt f (x.val - u) := by
            simpa [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
              (fun u ↦ evenExt g u * evenExt f (x.val - u)) x.val (a := 0) (b := x.val)
      _ = ∫ u in (0 : ℝ)..x.val, evenExt g u * evenExt f |x.val - u| :=
            intervalIntegral.integral_congr fun u hu ↦ by
              rw [Set.uIcc_of_le hx0] at hu; rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
  have hpart2 : ∫ y in x.val..M, evenExt g |x.val - y| * evenExt f y =
      ∫ u in (0 : ℝ)..M, evenExt g u * evenExt f (x.val + u) := by
    have hsub : ∫ y in x.val..M, evenExt g |x.val - y| * evenExt f y =
        ∫ u in (0 : ℝ)..(M - x.val), evenExt g u * evenExt f (x.val + u) := by
      calc ∫ y in x.val..M, evenExt g |x.val - y| * evenExt f y
          = ∫ y in x.val..M, evenExt g (y - x.val) * evenExt f y :=
              intervalIntegral.integral_congr fun y hy ↦ by
                rw [Set.uIcc_of_le hxM] at hy
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
        _ = ∫ u in (0 : ℝ)..(M - x.val), evenExt g u * evenExt f (x.val + u) := by
              simpa [add_sub_cancel, sub_self, add_comm] using
                intervalIntegral.integral_comp_sub_right
                  (fun u ↦ evenExt g u * evenExt f (x.val + u)) x.val (a := x.val) (b := M)
    have hcont : Continuous (fun u ↦ evenExt g u * evenExt f (x.val + u)) :=
      hg_c.mul (hf.comp (continuous_const.add continuous_id))
    have hzero : ∀ u, R ≤ u → evenExt g u * evenExt f (x.val + u) = 0 :=
      fun u hu ↦ by simp [hg_zero u hu]
    rw [hsub, intervalIntegral_tail_eq_zero hR.le (by linarith) hcont hzero,
      ← intervalIntegral_tail_eq_zero hR.le hRM hcont hzero]
  have hpart3 : ∫ y in (0 : ℝ)..M, evenExt g (x.val + y) * evenExt f y =
      ∫ u in x.val..M, evenExt g u * evenExt f |x.val - u| := by
    have hsub : ∫ y in (0 : ℝ)..M, evenExt g (x.val + y) * evenExt f y =
        ∫ u in x.val..(x.val + M), evenExt g u * evenExt f (u - x.val) := by
      simpa [add_sub_cancel_left, add_zero] using intervalIntegral.integral_comp_add_left
        (fun u ↦ evenExt g u * evenExt f (u - x.val)) x.val (a := 0) (b := M)
    rw [hsub, intervalIntegral_tail_eq_zero hxM (le_add_of_nonneg_left hx0)
      (by fun_prop : Continuous fun u ↦ evenExt g u * evenExt f (u - x.val))
      (fun u hu ↦ by simp [hg_zero u (hRM.trans hu)])]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hxM] at hu; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
  have hint_abs' : IntervalIntegrable (fun u ↦ evenExt g u * evenExt f |x.val - u|) volume 0 M :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hsplit1, hpart1, hpart2, hpart3]
  linear_combination intervalIntegral.integral_add_adjacent_intervals
    (hint_abs'.mono_set (Set.uIcc_subset_uIcc_left hmem_x))
    (hint_abs'.mono_set (Set.uIcc_subset_uIcc_right hmem_x))
private lemma deriv_half_shift_add {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (c₁ c₂ s₁ s₂ b₁ b₂ x : ℝ) :
    deriv (fun t ↦ c₁ * f (s₁ * t + b₁) + c₂ * f (s₂ * t + b₂)) x =
      c₁ * s₁ * deriv f (s₁ * x + b₁) + c₂ * s₂ * deriv f (s₂ * x + b₂) := by
  have hshift (s b : ℝ) : HasDerivAt (fun t ↦ f (s * t + b)) (s * deriv f (s * x + b)) x := by
    simpa only [Function.comp_def, id_eq] using (((hf.differentiable one_ne_zero)
      (s * x + b)).hasDerivAt.comp x (((hasDerivAt_id x).const_mul s).add_const b)).congr_deriv
      (by ring)
  exact ((((hshift s₁ b₁).const_mul c₁).fun_add ((hshift s₂ b₂).const_mul c₂)).congr_deriv
    (by ring)).deriv
private theorem cosine_hyperbolic_pde_test (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) :
    let U : ℝ × ℝ → ℝ := fun p ↦ ∫ t, η (t.val ^ 2) ∂(cosineCommHypergroup.conv
      ⟨|p.1|, abs_nonneg p.1⟩ ⟨|p.2|, abs_nonneg p.2⟩ : Measure (Set.Ici (0 : ℝ)))
    ContDiff ℝ 2 U ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      deriv (fun u ↦ deriv (fun v ↦ U (v, y)) u) x +
        (deriv (fun _ : ℝ ↦ (1 : ℝ)) x / 1) * deriv (fun u ↦ U (u, y)) x =
      deriv (fun v ↦ deriv (fun u ↦ U (x, u)) v) y +
        (deriv (fun _ : ℝ ↦ (1 : ℝ)) y / 1) * deriv (fun v ↦ U (x, v)) y := by
  intro U; let g : ℝ → ℝ := fun z ↦ η (z ^ 2)
  have hg : ContDiff ℝ ∞ g := hη.comp (contDiff_id.pow 2)
  have hU_g : U = fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * g (p.1 - p.2) + (1 / 2 : ℝ) * g (p.1 + p.2) := by
    ext ⟨x, y⟩; change ∫ t, η (t.val ^ 2) ∂(cosineCommHypergroup.conv ⟨|x|, abs_nonneg x⟩
      ⟨|y|, abs_nonneg y⟩ : Measure (Set.Ici (0 : ℝ))) = _
    rw [show (cosineCommHypergroup.conv ⟨|x|, abs_nonneg x⟩ ⟨|y|, abs_nonneg y⟩ :
        Measure (Set.Ici (0 : ℝ))) = cosineMeasure ⟨|x|, abs_nonneg x⟩ ⟨|y|, abs_nonneg y⟩ from rfl,
      integral_cosineMeasure]
    simp only [smul_eq_mul, g]; have hpair := abs_sub_sq_add_add_sq_symm η x y; split_ifs at hpair
    · rw [show |(|x| - |y|)| ^ 2 = (|x| - |y|) ^ 2 from sq_abs _,
        show η ((|x| - |y|) ^ 2) = η ((x - y) ^ 2) from by simpa using congrArg Prod.fst hpair,
        show η ((|x| + |y|) ^ 2) = η ((x + y) ^ 2) from by simpa using congrArg Prod.snd hpair]
    · rw [show |(|x| - |y|)| ^ 2 = (|x| - |y|) ^ 2 from sq_abs _,
        show η ((|x| - |y|) ^ 2) = η ((x + y) ^ 2) from by simpa using congrArg Prod.fst hpair,
        show η ((|x| + |y|) ^ 2) = η ((x - y) ^ 2) from by simpa using congrArg Prod.snd hpair]
      ring
  have hU_cd : ContDiff ℝ 2 U := by
    rw [hU_g]; have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
    exact (contDiff_const.mul (hg2.comp (contDiff_fst.sub contDiff_snd))).add
      (contDiff_const.mul (hg2.comp (contDiff_fst.add contDiff_snd)))
  refine ⟨hU_cd, fun x y _ _ ↦ ?_⟩
  simp only [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 from by ext z; simp,
    Pi.zero_apply, zero_div, zero_mul, add_zero]
  have hg1_cd : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hdg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp (hg.of_le (by simp))).2.2
  have hdu (u : ℝ) : deriv (fun v ↦ U (v, y)) u =
      (1 / 2 : ℝ) * deriv g (u - y) + (1 / 2 : ℝ) * deriv g (u + y) := by
    rw [show (fun v ↦ U (v, y)) = fun v ↦ (1 / 2 : ℝ) * g (1 * v + (-y)) +
        (1 / 2 : ℝ) * g (1 * v + y) from funext fun v ↦ by rw [hU_g]; simp [sub_eq_add_neg],
      deriv_half_shift_add hg1_cd]; simp [sub_eq_add_neg]
  have hdv (v : ℝ) : deriv (fun u ↦ U (x, u)) v =
      -(1 / 2 : ℝ) * deriv g (x - v) + (1 / 2 : ℝ) * deriv g (x + v) := by
    rw [show (fun u ↦ U (x, u)) = fun u ↦ (1 / 2 : ℝ) * g ((-1) * u + x) +
        (1 / 2 : ℝ) * g (1 * u + x) from funext fun u ↦ by simp [hU_g, sub_eq_add_neg, add_comm],
      deriv_half_shift_add hg1_cd]; simp [sub_eq_add_neg, add_comm]
  rw [show (fun u ↦ deriv (fun v ↦ U (v, y)) u) = fun u ↦ (1 / 2 : ℝ) * deriv g (1 * u + (-y)) +
      (1 / 2 : ℝ) * deriv g (1 * u + y) from funext fun u ↦ by rw [hdu u]; simp [sub_eq_add_neg],
    deriv_half_shift_add hdg1, show (fun v ↦ deriv (fun u ↦ U (x, u)) v) =
      fun v ↦ -(1 / 2 : ℝ) * deriv g ((-1) * v + x) + (1 / 2 : ℝ) * deriv g (1 * v + x) from
      funext fun v ↦ by rw [hdv v]; simp [sub_eq_add_neg, add_comm], deriv_half_shift_add hdg1]
  simp [add_comm]
/-- Concrete realization of the cosine Sturm–Liouville hypergroup on `Set.Ici (0 : ℝ)` with
`A(x) = 1` and convolution `(1 / 2) δ_{|x - y|} + (1 / 2) δ_{x + y}`. -/
@[expose] noncomputable def cosine : SturmLiouvilleHypergroup (fun _ : ℝ ↦ (1 : ℝ)) where
  toCommHypergroup := cosineCommHypergroup; idElem_eq := rfl; inv_eq := rfl
  continuousOn_A := continuousOn_const; contDiffOn_A := contDiffOn_const; A_pos _ _ := zero_lt_one
  tendsto_mul_deriv_div_A := ⟨0, by simp⟩
  A_ratio_bdd_near_zero := ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ ↦ by norm_num⟩
  support_conv_subset := by exact cosine_support_conv_subset
  haar_integral_symm := by exact cosine_haar_integral_symm
  hyperbolic_pde_test η hη _ := by exact cosine_hyperbolic_pde_test η hη
/-- On the cosine hypergroup, the constant function `1` is exponential. -/
theorem isExponential_one_cosine : @Hypergroup.IsExponential (Set.Ici (0 : ℝ)) _ _ _ _ _
    cosineCommHypergroup.toHypergroup (1 : C(Set.Ici (0 : ℝ), ℂ)) :=
  ⟨fun h0 ↦ by simpa using DFunLike.congr_fun h0 ⟨0, le_rfl⟩,
    fun x y ↦ by rw [convEval_cosineCommHypergroup]; simp; ring⟩
/-- On the cosine hypergroup, `x ↦ (x : ℂ)^2` is a `1`-sine function. -/
theorem isMSine_one_sq_cosine : @Hypergroup.IsMSine (Set.Ici (0 : ℝ)) _ _ _ _ _
    cosineCommHypergroup.toHypergroup (1 : C(Set.Ici (0 : ℝ), ℂ))
    ⟨fun t : Set.Ici (0 : ℝ) ↦ (t.val : ℂ) ^ 2,
      (Complex.continuous_ofReal.comp continuous_subtypeVal).pow 2⟩ := fun x y ↦ by
  rw [convEval_cosineCommHypergroup]; simp only [ContinuousMap.coe_mk, one_apply, mul_one, one_mul]
  norm_cast; rw [sq_abs]; push_cast; ring
end Cosine
end SturmLiouvilleHypergroup
end PaperLib
