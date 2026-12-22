module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Curvature Sobolev Regularity and the Dirichlet Green Second-Derivative Kernel

This module formalizes curvature-Sobolev and homogeneous Dirichlet curvature regularity on compact
intervals $[a, b]$ ($a < b$), affine boundary homogenization, everywhere relative differentiability,
the Green second-derivative kernel $K_{a,b}$ of $\frac{d^2}{dt^2}$ with homogeneous Dirichlet
boundary conditions, and zero extension from $[a, b]$ to $\mathbb{R}$.

## Main declarations

* Regularity classes & affine homogenization (`def:dc-class`):
  `DirichletCurvature.HasCurvatureSobolev`, `DirichletCurvature.hasCurvatureSobolev_def`,
  `DirichletCurvature.hasCurvatureSobolev_iff`,
  `DirichletCurvature.hasCurvatureSobolev_of_hasDerivWithinAt`,
  `DirichletCurvature.hasCurvatureSobolev_of_contDiffOn`,
  `DirichletCurvature.HasDirichletCurvature`, `DirichletCurvature.hasDirichletCurvature_def`,
  `DirichletCurvature.hasDirichletCurvature_iff`, `DirichletCurvature.affineBoundaryInterp`,
  `DirichletCurvature.hasDirichletCurvature_sub_affineBoundaryInterp`.
* Everywhere relative differentiability & FTC (`lem:dc-boundary-deriv`):
  `DirichletCurvature.ae_deriv_eq_derivWithin_of_ac`,
  `DirichletCurvature.sub_eq_intervalIntegral_derivWithin`,
  `DirichletCurvature.hasDerivWithinAt_derivWithin_of_ac`,
  `DirichletCurvature.derivWithin_sub_eq_intervalIntegral_derivWithin_derivWithin`,
  `DirichletCurvature.derivWithin_add_on_Icc`,
  `DirichletCurvature.derivWithin_derivWithin_add_ae`.
* Green second-derivative kernel & zero extension (`def:dc-green-kernel`):
  `DirichletCurvature.greenSecondKernel`, `DirichletCurvature.greenSecondKernel_symm`,
  `DirichletCurvature.greenSecondKernel_nonpos`, `DirichletCurvature.abs_greenSecondKernel_le`,
  `DirichletCurvature.continuousOn_greenSecondKernel`,
  `DirichletCurvature.memLp_greenSecondKernel`, `DirichletCurvature.greenSecondKernelLp`,
  `DirichletCurvature.zeroExtend`, `DirichletCurvature.derivWithin_zeroExtend_eq`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace DirichletCurvature

/-! ### Section 1: Curvature Sobolev class, Dirichlet class, and affine homogenization -/

section Regularity

/-- A function `F : ℝ → ℝ` has curvature Sobolev regularity on `[a, b]` if `F` and its relative
derivative `derivWithin F (Icc a b)` are absolutely continuous on `[a, b]`, and its iterated
relative second derivative is square-integrable on `[a, b]`. -/
def HasCurvatureSobolev (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval F a b ∧
    AbsolutelyContinuousOnInterval (derivWithin F (Icc a b)) a b ∧
    MemLp (derivWithin (derivWithin F (Icc a b)) (Icc a b)) 2 (volume.restrict (Icc a b))

/-- Definitional unfolding of `HasCurvatureSobolev`. -/
theorem hasCurvatureSobolev_def (a b : ℝ) (F : ℝ → ℝ) :
    HasCurvatureSobolev a b F =
      (AbsolutelyContinuousOnInterval F a b ∧
        AbsolutelyContinuousOnInterval (derivWithin F (Icc a b)) a b ∧
        MemLp (derivWithin (derivWithin F (Icc a b)) (Icc a b)) 2 (volume.restrict (Icc a b))) :=
  rfl

@[simp, grind =]
theorem hasCurvatureSobolev_iff {a b : ℝ} {F : ℝ → ℝ} :
    HasCurvatureSobolev a b F ↔
      AbsolutelyContinuousOnInterval F a b ∧
        AbsolutelyContinuousOnInterval (derivWithin F (Icc a b)) a b ∧
        MemLp (derivWithin (derivWithin F (Icc a b)) (Icc a b)) 2 (volume.restrict (Icc a b)) :=
  Iff.rfl

/-- On `[a, b]`, `deriv f` agrees a.e. with `derivWithin f (Icc a b)`. -/
theorem ae_deriv_eq_derivWithin_of_ac {a b : ℝ} {f : ℝ → ℝ} :
    deriv f =ᵐ[volume.restrict (Icc a b)] derivWithin f (Icc a b) := by
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hx
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm

/-- Fundamental theorem of calculus on `[a, b]` for `derivWithin f (Icc a b)` when `f` is
absolutely continuous on `[a, b]`. -/
theorem sub_eq_intervalIntegral_derivWithin {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {x : ℝ} (hx : x ∈ Icc a b) :
    f x - f a = ∫ t in a..x, derivWithin f (Icc a b) t := by
  have hmono : AbsolutelyContinuousOnInterval f a x :=
    hf.mono (by rw [uIcc_of_le hx.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hx.2)
  rw [← hmono.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hx.1]
  have hne : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t ht hat
  exact (derivWithin_of_mem_nhds
    (Icc_mem_nhds hat.1 (lt_of_le_of_ne (hat.2.trans hx.2) ht))).symm

private lemma hasDerivWithinAt_primitive_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ ∫ t in a..y, g t) (g x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b)
    ((hg_cont.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg_cont x hx)

/-- If `a < b`, `f` is absolutely continuous on `[a, b]`, and `derivWithin f (Icc a b)` is also
absolutely continuous on `[a, b]`, then `f` is differentiable relative to `[a, b]` at every point
`x ∈ [a, b]` (including the endpoints `a` and `b`) with relative derivative
`derivWithin f (Icc a b) x`. -/
theorem hasDerivWithinAt_derivWithin_of_ac {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hf1 : AbsolutelyContinuousOnInterval (derivWithin f (Icc a b)) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt f (derivWithin f (Icc a b) x) (Icc a b) x := by
  have hInt := (hasDerivWithinAt_primitive_Icc (uIcc_of_le hab.le ▸ hf1.continuousOn) hx).const_add
    (f a)
  exact hInt.congr
    (fun y hy ↦ by rw [← sub_eq_intervalIntegral_derivWithin hab hf hy]; abel)
    (by rw [← sub_eq_intervalIntegral_derivWithin hab hf hx]; abel)

/-- Fundamental theorem of calculus for the iterated relative second derivative on `[a, b]` when
`f` and `derivWithin f (Icc a b)` are absolutely continuous on `[a, b]`. -/
theorem derivWithin_sub_eq_intervalIntegral_derivWithin_derivWithin {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf1 : AbsolutelyContinuousOnInterval (derivWithin f (Icc a b)) a b)
    {z : ℝ} (hz : z ∈ Icc a b) :
    derivWithin f (Icc a b) z - derivWithin f (Icc a b) a =
      ∫ s in a..z, derivWithin (derivWithin f (Icc a b)) (Icc a b) s :=
  sub_eq_intervalIntegral_derivWithin hab hf1 hz

/-- Relative derivative on `[a, b]` is additive on functions satisfying `HasCurvatureSobolev`. -/
theorem derivWithin_add_on_Icc {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) (hg : HasCurvatureSobolev a b g)
    {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (f + g) (Icc a b) x =
      derivWithin f (Icc a b) x + derivWithin g (Icc a b) x :=
  ((hasDerivWithinAt_derivWithin_of_ac hab hf.1 hf.2.1 hx).add
    (hasDerivWithinAt_derivWithin_of_ac hab hg.1 hg.2.1 hx)).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Relative derivative on `[a, b]` is homogeneous on functions satisfying `HasCurvatureSobolev`. -/
theorem derivWithin_smul_on_Icc {a b : ℝ} (hab : a < b) (c : ℝ) {f : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (c • f) (Icc a b) x = c * derivWithin f (Icc a b) x :=
  ((hasDerivWithinAt_derivWithin_of_ac hab hf.1 hf.2.1 hx).const_smul c).derivWithin
    (uniqueDiffOn_Icc hab x hx)

/-- Relative derivative on `[a, b]` commutes with negation on `HasCurvatureSobolev` functions. -/
theorem derivWithin_neg_on_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (-f) (Icc a b) x = -derivWithin f (Icc a b) x :=
  (hasDerivWithinAt_derivWithin_of_ac hab hf.1 hf.2.1 hx).neg.derivWithin
    (uniqueDiffOn_Icc hab x hx)

/-- Relative derivative on `[a, b]` commutes with subtraction on `HasCurvatureSobolev` functions. -/
theorem derivWithin_sub_on_Icc {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) (hg : HasCurvatureSobolev a b g)
    {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (f - g) (Icc a b) x =
      derivWithin f (Icc a b) x - derivWithin g (Icc a b) x :=
  ((hasDerivWithinAt_derivWithin_of_ac hab hf.1 hf.2.1 hx).sub
    (hasDerivWithinAt_derivWithin_of_ac hab hg.1 hg.2.1 hx)).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Almost-everywhere additivity of the iterated relative second derivative on `[a, b]` for
`HasCurvatureSobolev` functions. -/
theorem derivWithin_derivWithin_add_ae {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) (hg : HasCurvatureSobolev a b g) :
    derivWithin (derivWithin (f + g) (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)]
      derivWithin (derivWithin f (Icc a b)) (Icc a b) +
        derivWithin (derivWithin g (Icc a b)) (Icc a b) := by
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  have hdiff_f := hf.2.1.ae_differentiableAt
  have hdiff_g := hg.2.1.ae_differentiableAt
  rw [uIcc_of_le hab.le] at hdiff_f hdiff_g
  filter_upwards [hdiff_f, hdiff_g] with x hfx hgx hxoo
  have hcongr : EqOn (derivWithin (f + g) (Icc a b))
      (derivWithin f (Icc a b) + derivWithin g (Icc a b)) (Icc a b) :=
    fun _ hy ↦ derivWithin_add_on_Icc hab hf hg hy
  rw [derivWithin_congr hcongr (hcongr (Ioo_subset_Icc_self hxoo)),
    derivWithin_of_mem_nhds (Icc_mem_nhds hxoo.1 hxoo.2),
    deriv_add (hfx (Ioo_subset_Icc_self hxoo)) (hgx (Ioo_subset_Icc_self hxoo)),
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hxoo.1 hxoo.2),
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hxoo.1 hxoo.2)]
  rfl

/-- Almost-everywhere scalar homogeneity of the iterated relative second derivative on `[a, b]` for
`HasCurvatureSobolev` functions. -/
theorem derivWithin_derivWithin_smul_ae {a b : ℝ} (hab : a < b) (c : ℝ) {f : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) :
    derivWithin (derivWithin (c • f) (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)]
      c • derivWithin (derivWithin f (Icc a b)) (Icc a b) := by
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hxoo
  have hcongr : EqOn (derivWithin (c • f) (Icc a b)) (c • derivWithin f (Icc a b)) (Icc a b) :=
    fun _ hy ↦ derivWithin_smul_on_Icc hab c hf hy
  rw [derivWithin_congr hcongr (hcongr (Ioo_subset_Icc_self hxoo)),
    derivWithin_const_smul_field c (derivWithin f (Icc a b))]
  rfl

/-- Almost-everywhere negation compatibility of the iterated relative second derivative on `[a, b]`
for `HasCurvatureSobolev` functions. -/
theorem derivWithin_derivWithin_neg_ae {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) :
    derivWithin (derivWithin (-f) (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)]
      -derivWithin (derivWithin f (Icc a b)) (Icc a b) := by
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hxoo
  have hcongr : EqOn (derivWithin (-f) (Icc a b)) (-derivWithin f (Icc a b)) (Icc a b) :=
    fun _ hy ↦ derivWithin_neg_on_Icc hab hf hy
  rw [derivWithin_congr hcongr (hcongr (Ioo_subset_Icc_self hxoo)), derivWithin.neg]
  rfl

/-- The zero function belongs to `HasCurvatureSobolev a b`. -/
theorem hasCurvatureSobolev_zero {a b : ℝ} : HasCurvatureSobolev a b 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).congr
      fun _ _ ↦ rfl
  · exact ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).congr
      fun _ _ ↦ by simp [derivWithin_zero]
  · simp only [derivWithin_zero]
    exact MemLp.zero

/-- `HasCurvatureSobolev a b` is closed under addition for `a < b`. -/
theorem hasCurvatureSobolev_add {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) (hg : HasCurvatureSobolev a b g) :
    HasCurvatureSobolev a b (f + g) :=
  ⟨hf.1.add hg.1,
    (hf.2.1.add hg.2.1).congr fun _ hx ↦
      (derivWithin_add_on_Icc hab hf hg (uIcc_of_le hab.le ▸ hx)).symm,
    (hf.2.2.add hg.2.2).ae_eq (derivWithin_derivWithin_add_ae hab hf hg).symm⟩

/-- `HasCurvatureSobolev a b` is closed under negation for `a < b`. -/
theorem hasCurvatureSobolev_neg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) : HasCurvatureSobolev a b (-f) :=
  ⟨hf.1.neg,
    hf.2.1.neg.congr fun _ hx ↦ (derivWithin_neg_on_Icc hab hf (uIcc_of_le hab.le ▸ hx)).symm,
    hf.2.2.neg.ae_eq (derivWithin_derivWithin_neg_ae hab hf).symm⟩

/-- Almost-everywhere subtraction compatibility of the iterated relative second derivative on
`[a, b]` for `HasCurvatureSobolev` functions. -/
theorem derivWithin_derivWithin_sub_ae {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) (hg : HasCurvatureSobolev a b g) :
    derivWithin (derivWithin (f - g) (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)]
      derivWithin (derivWithin f (Icc a b)) (Icc a b) -
        derivWithin (derivWithin g (Icc a b)) (Icc a b) := by
  have hadd := derivWithin_derivWithin_add_ae hab hf (hasCurvatureSobolev_neg hab hg)
  have hneg := derivWithin_derivWithin_neg_ae hab hg
  rw [show f - g = f + -g from sub_eq_add_neg f g]
  filter_upwards [hadd, hneg] with x h1 h2
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h1 h2 ⊢
  linarith

/-- `HasCurvatureSobolev a b` is closed under subtraction for `a < b`. -/
theorem hasCurvatureSobolev_sub {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) (hg : HasCurvatureSobolev a b g) :
    HasCurvatureSobolev a b (f - g) := by
  simpa [sub_eq_add_neg] using hasCurvatureSobolev_add hab hf (hasCurvatureSobolev_neg hab hg)

/-- `HasCurvatureSobolev a b` is closed under scalar multiplication for `a < b`. -/
theorem hasCurvatureSobolev_smul {a b : ℝ} (hab : a < b) (c : ℝ) {f : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) : HasCurvatureSobolev a b (c • f) :=
  ⟨hf.1.const_smul c,
    (hf.2.1.const_smul c).congr fun _ hx ↦
      (derivWithin_smul_on_Icc hab c hf (uIcc_of_le hab.le ▸ hx)).symm,
    (hf.2.2.const_smul c).ae_eq (derivWithin_derivWithin_smul_ae hab c hf).symm⟩

private lemma memLp_two_of_continuousOn_Icc {a b : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) :
    MemLp h 2 (volume.restrict (Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine MemLp.of_bound (hh.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

private lemma ac_of_hasDerivWithinAt_continuousOn {a b : ℝ} (hab : a < b)
    {F F' : ℝ → ℝ} (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (F' x) (Icc a b) x)
    (hF'_cont : ContinuousOn F' (Icc a b)) :
    AbsolutelyContinuousOnInterval F a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont
  let K : NNReal := ⟨max C 0, le_max_right C 0⟩
  have hLip : LipschitzOnWith K F (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hF fun x hx ↦ ?_
    change ‖F' x‖ ≤ (K : ℝ)
    exact (hC x hx).trans (le_max_left C 0)
  exact hLip.absolutelyContinuousOnInterval

/-- Constructor for `HasCurvatureSobolev` from explicit relative first and second derivatives on
`[a, b]`, with continuous second derivative `F''`. -/
theorem hasCurvatureSobolev_of_hasDerivWithinAt {a b : ℝ} (hab : a < b)
    {F F' F'' : ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (F' x) (Icc a b) x)
    (hF' : ∀ x ∈ Icc a b, HasDerivWithinAt F' (F'' x) (Icc a b) x)
    (hF'' : ContinuousOn F'' (Icc a b)) :
    HasCurvatureSobolev a b F := by
  have hEq : EqOn (derivWithin F (Icc a b)) F' (Icc a b) :=
    fun x hx ↦ (hF x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hDF' : ∀ x ∈ Icc a b, HasDerivWithinAt (derivWithin F (Icc a b)) (F'' x) (Icc a b) x :=
    fun x hx ↦ (hF' x hx).congr (fun _ hy ↦ hEq hy) (hEq hx)
  have hD2Eq : EqOn (derivWithin (derivWithin F (Icc a b)) (Icc a b)) F'' (Icc a b) :=
    fun x hx ↦ (hDF' x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  exact ⟨ac_of_hasDerivWithinAt_continuousOn hab hF (fun x hx ↦ (hF' x hx).continuousWithinAt),
    ac_of_hasDerivWithinAt_continuousOn hab hDF' hF'',
    (memLp_two_of_continuousOn_Icc hF'').ae_eq
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun _ hx ↦ (hD2Eq hx).symm))⟩

/-- Smooth constructor for `HasCurvatureSobolev`: any `C²` function on `[a, b]` (`a < b`) satisfies
`HasCurvatureSobolev a b F`. -/
theorem hasCurvatureSobolev_of_contDiffOn {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc a b)) :
    HasCurvatureSobolev a b F := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hDF_cd : ContDiffOn ℝ 1 (derivWithin F (Icc a b)) (Icc a b) :=
    hF.derivWithin hud (by norm_num)
  exact hasCurvatureSobolev_of_hasDerivWithinAt hab
    (fun x hx ↦ (hF.differentiableOn two_ne_zero x hx).hasDerivWithinAt)
    (fun x hx ↦ (hDF_cd.differentiableOn_one x hx).hasDerivWithinAt)
    (hDF_cd.continuousOn_derivWithin hud le_rfl)

/-- Homogeneous Dirichlet curvature class on `[a, b]`: `f a = 0`, `f b = 0`, and
`HasCurvatureSobolev a b f`. -/
def HasDirichletCurvature (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  f a = 0 ∧ f b = 0 ∧ HasCurvatureSobolev a b f

/-- Definitional unfolding of `HasDirichletCurvature`. -/
theorem hasDirichletCurvature_def (a b : ℝ) (f : ℝ → ℝ) :
    HasDirichletCurvature a b f = (f a = 0 ∧ f b = 0 ∧ HasCurvatureSobolev a b f) := rfl

@[simp, grind =]
theorem hasDirichletCurvature_iff {a b : ℝ} {f : ℝ → ℝ} :
    HasDirichletCurvature a b f ↔ f a = 0 ∧ f b = 0 ∧ HasCurvatureSobolev a b f := Iff.rfl

/-- The zero function belongs to `HasDirichletCurvature a b`. -/
theorem hasDirichletCurvature_zero {a b : ℝ} : HasDirichletCurvature a b 0 :=
  ⟨rfl, rfl, hasCurvatureSobolev_zero⟩

/-- `HasDirichletCurvature a b` is closed under addition for `a < b`. -/
theorem hasDirichletCurvature_add {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasDirichletCurvature a b f) (hg : HasDirichletCurvature a b g) :
    HasDirichletCurvature a b (f + g) :=
  ⟨by simp [hf.1, hg.1], by simp [hf.2.1, hg.2.1], hasCurvatureSobolev_add hab hf.2.2 hg.2.2⟩

/-- `HasDirichletCurvature a b` is closed under negation for `a < b`. -/
theorem hasDirichletCurvature_neg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : HasDirichletCurvature a b f) : HasDirichletCurvature a b (-f) :=
  ⟨by simp [hf.1], by simp [hf.2.1], hasCurvatureSobolev_neg hab hf.2.2⟩

/-- `HasDirichletCurvature a b` is closed under subtraction for `a < b`. -/
theorem hasDirichletCurvature_sub {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : HasDirichletCurvature a b f) (hg : HasDirichletCurvature a b g) :
    HasDirichletCurvature a b (f - g) :=
  ⟨by simp [hf.1, hg.1], by simp [hf.2.1, hg.2.1], hasCurvatureSobolev_sub hab hf.2.2 hg.2.2⟩

/-- `HasDirichletCurvature a b` is closed under scalar multiplication for `a < b`. -/
theorem hasDirichletCurvature_smul {a b : ℝ} (hab : a < b) (c : ℝ) {f : ℝ → ℝ}
    (hf : HasDirichletCurvature a b f) : HasDirichletCurvature a b (c • f) :=
  ⟨by simp [hf.1], by simp [hf.2.1], hasCurvatureSobolev_smul hab c hf.2.2⟩

/-- Affine boundary interpolant of `F : ℝ → ℝ` on `[a, b]`. -/
def affineBoundaryInterp (a b : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (F a * (b - t) + F b * (t - a)) / (b - a)

/-- Definitional unfolding of `affineBoundaryInterp`. -/
theorem affineBoundaryInterp_def (a b : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    affineBoundaryInterp a b F t = (F a * (b - t) + F b * (t - a)) / (b - a) := rfl

@[simp]
theorem affineBoundaryInterp_left {a b : ℝ} (hab : a ≠ b) (F : ℝ → ℝ) :
    affineBoundaryInterp a b F a = F a := by
  simp [affineBoundaryInterp, sub_ne_zero.mpr hab.symm]

@[simp]
theorem affineBoundaryInterp_right {a b : ℝ} (hab : a ≠ b) (F : ℝ → ℝ) :
    affineBoundaryInterp a b F b = F b := by
  simp [affineBoundaryInterp, sub_ne_zero.mpr hab.symm]

/-- Classical derivative of `affineBoundaryInterp a b F`. -/
theorem hasDerivAt_affineBoundaryInterp (a b : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (affineBoundaryInterp a b F) ((F b - F a) / (b - a)) t := by
  have h3 : HasDerivAt (fun x ↦ (F a * (b - x) + F b * (x - a)) / (b - a))
      ((F a * (-1) + F b * 1) / (b - a)) t :=
    ((((hasDerivAt_id t).const_sub b).const_mul (F a)).add
      (((hasDerivAt_id t).sub_const a).const_mul (F b))).div_const (b - a)
  rwa [show (fun x ↦ (F a * (b - x) + F b * (x - a)) / (b - a)) = affineBoundaryInterp a b F
    from rfl, show (F a * (-1) + F b * 1) / (b - a) = (F b - F a) / (b - a) by ring] at h3

/-- Relative derivative of `affineBoundaryInterp a b F` on `[a, b]`. -/
theorem derivWithin_affineBoundaryInterp {a b : ℝ} (hab : a < b) (F : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (affineBoundaryInterp a b F) (Icc a b) t = (F b - F a) / (b - a) :=
  (hasDerivAt_affineBoundaryInterp a b F t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t ht)

/-- Iterated relative second derivative of `affineBoundaryInterp a b F` vanishes on `[a, b]`. -/
theorem derivWithin_derivWithin_affineBoundaryInterp_eq_zero {a b : ℝ} (hab : a < b)
    (F : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (derivWithin (affineBoundaryInterp a b F) (Icc a b)) (Icc a b) t = 0 := by
  have hcongr : EqOn (derivWithin (affineBoundaryInterp a b F) (Icc a b))
      (fun _ ↦ (F b - F a) / (b - a)) (Icc a b) :=
    fun _ hy ↦ derivWithin_affineBoundaryInterp hab F hy
  rw [derivWithin_congr hcongr (hcongr ht)]
  exact (hasDerivWithinAt_const t (Icc a b) ((F b - F a) / (b - a))).derivWithin
    (uniqueDiffOn_Icc hab t ht)

/-- `affineBoundaryInterp a b F` belongs to `HasCurvatureSobolev a b` for `a < b`. -/
theorem hasCurvatureSobolev_affineBoundaryInterp {a b : ℝ} (hab : a < b) (F : ℝ → ℝ) :
    HasCurvatureSobolev a b (affineBoundaryInterp a b F) :=
  hasCurvatureSobolev_of_hasDerivWithinAt hab
    (F' := fun _ ↦ (F b - F a) / (b - a)) (F'' := fun _ ↦ (0 : ℝ))
    (fun t _ ↦ (hasDerivAt_affineBoundaryInterp a b F t).hasDerivWithinAt)
    (fun t _ ↦ hasDerivWithinAt_const t (Icc a b) ((F b - F a) / (b - a)))
    continuousOn_const

/-- Subtracting `affineBoundaryInterp a b F` from a `HasCurvatureSobolev a b F` function yields a
function in `HasDirichletCurvature a b` with the exact same `derivWithin²` at every `t ∈ [a, b]`. -/
theorem hasDirichletCurvature_sub_affineBoundaryInterp {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : HasCurvatureSobolev a b F) :
    HasDirichletCurvature a b (F - affineBoundaryInterp a b F) ∧
      ∀ t ∈ Icc a b,
        derivWithin (derivWithin (F - affineBoundaryInterp a b F) (Icc a b)) (Icc a b) t =
          derivWithin (derivWithin F (Icc a b)) (Icc a b) t := by
  have hA := hasCurvatureSobolev_affineBoundaryInterp hab F
  refine ⟨⟨by simp [hab.ne], by simp [hab.ne], hasCurvatureSobolev_sub hab hF hA⟩, fun t ht ↦ ?_⟩
  have hcongr : EqOn (derivWithin (F - affineBoundaryInterp a b F) (Icc a b))
      (fun y ↦ derivWithin F (Icc a b) y - (F b - F a) / (b - a)) (Icc a b) := fun y hy ↦ by
    rw [derivWithin_sub_on_Icc hab hF hA hy, derivWithin_affineBoundaryInterp hab F hy]
  rw [derivWithin_congr hcongr (hcongr ht), derivWithin_sub_const_fun]

end Regularity

/-! ### Section 2: Green second-derivative kernel and zero extension -/

section GreenKernel

/-- Green second-derivative kernel of `-d²/dt²` on `[a, b]` with homogeneous Dirichlet boundary
conditions: `K_{a,b}(y, z) = (a - y)(b - z)/(b - a)` for `a ≤ y ≤ z ≤ b`,
`(a - z)(b - y)/(b - a)` for `a ≤ z < y ≤ b`, and `0` otherwise. -/
def greenSecondKernel (a b y z : ℝ) : ℝ :=
  if a ≤ y ∧ y ≤ b ∧ a ≤ z ∧ z ≤ b then
    if y ≤ z then (a - y) * (b - z) / (b - a)
    else (a - z) * (b - y) / (b - a)
  else 0

/-- Definitional unfolding of `greenSecondKernel`. -/
theorem greenSecondKernel_def (a b y z : ℝ) :
    greenSecondKernel a b y z =
      if a ≤ y ∧ y ≤ b ∧ a ≤ z ∧ z ≤ b then
        if y ≤ z then (a - y) * (b - z) / (b - a)
        else (a - z) * (b - y) / (b - a)
      else 0 := rfl

/-- Symmetry `greenSecondKernel a b y z = greenSecondKernel a b z y`. -/
theorem greenSecondKernel_symm (a b y z : ℝ) :
    greenSecondKernel a b y z = greenSecondKernel a b z y := by
  simp only [greenSecondKernel]
  by_cases hy : a ≤ y ∧ y ≤ b <;> by_cases hz : a ≤ z ∧ z ≤ b
  · simp only [hy, hz, and_self, ↓reduceIte]
    rcases lt_trichotomy y z with hlt | rfl | hgt
    · simp [hlt.le, not_le.mpr hlt]
    · simp
    · simp [not_le.mpr hgt, hgt.le]
  · simp [show ¬(a ≤ y ∧ y ≤ b ∧ a ≤ z ∧ z ≤ b) from fun h ↦ hz ⟨h.2.2.1, h.2.2.2⟩,
      show ¬(a ≤ z ∧ z ≤ b ∧ a ≤ y ∧ y ≤ b) from fun h ↦ hz ⟨h.1, h.2.1⟩]
  · simp [show ¬(a ≤ y ∧ y ≤ b ∧ a ≤ z ∧ z ≤ b) from fun h ↦ hy ⟨h.1, h.2.1⟩,
      show ¬(a ≤ z ∧ z ≤ b ∧ a ≤ y ∧ y ≤ b) from fun h ↦ hy ⟨h.2.2.1, h.2.2.2⟩]
  · simp [show ¬(a ≤ y ∧ y ≤ b ∧ a ≤ z ∧ z ≤ b) from fun h ↦ hy ⟨h.1, h.2.1⟩,
      show ¬(a ≤ z ∧ z ≤ b ∧ a ≤ y ∧ y ≤ b) from fun h ↦ hy ⟨h.2.2.1, h.2.2.2⟩]

/-- Nonpositivity `greenSecondKernel a b y z ≤ 0` for `a ≤ b`. -/
theorem greenSecondKernel_nonpos {a b : ℝ} (hab : a ≤ b) (y z : ℝ) :
    greenSecondKernel a b y z ≤ 0 := by
  simp only [greenSecondKernel]
  split_ifs with h1
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [h1.1]) (by linarith [h1.2.2.2]))
      (sub_nonneg.mpr hab)
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [h1.2.2.1]) (by linarith [h1.2.1]))
      (sub_nonneg.mpr hab)
  · exact le_rfl

@[simp]
theorem greenSecondKernel_left_fst (a b z : ℝ) : greenSecondKernel a b a z = 0 := by
  simp only [greenSecondKernel]
  split_ifs with h1
  · simp
  · linarith [h1.2.2.1]
  · rfl

@[simp]
theorem greenSecondKernel_right_fst (a b z : ℝ) : greenSecondKernel a b b z = 0 := by
  simp only [greenSecondKernel]
  split_ifs with h1 h2
  · simp [le_antisymm h1.2.2.2 h2]
  · simp
  · rfl

@[simp]
theorem greenSecondKernel_left_snd (a b y : ℝ) : greenSecondKernel a b y a = 0 := by
  rw [greenSecondKernel_symm, greenSecondKernel_left_fst]

@[simp]
theorem greenSecondKernel_right_snd (a b y : ℝ) : greenSecondKernel a b y b = 0 := by
  rw [greenSecondKernel_symm, greenSecondKernel_right_fst]

/-- Formula for `greenSecondKernel a b y z` when `a ≤ y ≤ z ≤ b`. -/
theorem greenSecondKernel_eq_of_le {a b y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hyz : y ≤ z) :
    greenSecondKernel a b y z = (a - y) * (b - z) / (b - a) := by
  simp [greenSecondKernel, hy.1, hy.2, hz.1, hz.2, hyz]

/-- Formula for `greenSecondKernel a b y z` when `a ≤ z ≤ y ≤ b`. -/
theorem greenSecondKernel_eq_of_ge {a b y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hzy : z ≤ y) :
    greenSecondKernel a b y z = (a - z) * (b - y) / (b - a) := by
  rw [greenSecondKernel_symm, greenSecondKernel_eq_of_le hz hy hzy]

/-- Uniform bound `|greenSecondKernel a b y z| ≤ b - a` for `a ≤ b`. -/
theorem abs_greenSecondKernel_le {a b : ℝ} (hab : a ≤ b) (y z : ℝ) :
    |greenSecondKernel a b y z| ≤ b - a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [sub_self, greenSecondKernel]
    split_ifs <;> simp
  · rw [abs_of_nonpos (greenSecondKernel_nonpos hab y z)]
    simp only [greenSecondKernel]
    split_ifs with h1
    · rw [show -((a - y) * (b - z) / (b - a)) = (y - a) * (b - z) / (b - a) by ring]
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr
        (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    · rw [show -((a - z) * (b - y) / (b - a)) = (z - a) * (b - y) / (b - a) by ring]
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr
        (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    · simpa using sub_nonneg.mpr hab

/-- `min`/`max` representation of `greenSecondKernel` on `[a, b] × [a, b]`. -/
theorem greenSecondKernel_eq_min_max {a b y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    greenSecondKernel a b y z = (a - min y z) * (b - max y z) / (b - a) := by
  by_cases h : y ≤ z
  · rw [greenSecondKernel_eq_of_le hy hz h, min_eq_left h, max_eq_right h]
  · have hle : z ≤ y := le_of_not_ge h
    rw [greenSecondKernel_eq_of_ge hy hz hle, min_eq_right hle, max_eq_left hle]

/-- Joint continuity of `greenSecondKernel a b` on `[a, b] × [a, b]`. -/
theorem continuousOn_greenSecondKernel (a b : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ greenSecondKernel a b p.1 p.2) (Icc a b ×ˢ Icc a b) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (a - min p.1 p.2) * (b - max p.1 p.2) / (b - a)) := by
    fun_prop
  exact hcont.continuousOn.congr fun _ hp ↦ greenSecondKernel_eq_min_max hp.1 hp.2

/-- Continuity of `z ↦ greenSecondKernel a b y z` on `[a, b]`. -/
theorem continuousOn_greenSecondKernel_snd (a b y : ℝ) :
    ContinuousOn (fun z ↦ greenSecondKernel a b y z) (Icc a b) := by
  by_cases hy : y ∈ Icc a b
  · exact (continuousOn_greenSecondKernel a b).comp
      (Continuous.prodMk_right y).continuousOn (fun _ hz ↦ ⟨hy, hz⟩)
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by
      simp [greenSecondKernel, show ¬(a ≤ y ∧ y ≤ b ∧ _) from fun h ↦ hy ⟨h.1, h.2.1⟩]

/-- Continuity of `y ↦ greenSecondKernel a b y z` on `[a, b]`. -/
theorem continuousOn_greenSecondKernel_fst (a b z : ℝ) :
    ContinuousOn (fun y ↦ greenSecondKernel a b y z) (Icc a b) := by
  simpa only [greenSecondKernel_symm] using continuousOn_greenSecondKernel_snd a b z

/-- `L²([a, b])` integrability of `z ↦ greenSecondKernel a b y z` for `a ≤ b`. -/
theorem memLp_greenSecondKernel {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    MemLp (fun z ↦ greenSecondKernel a b y z) 2 (volume.restrict (Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  refine MemLp.of_bound
    ((continuousOn_greenSecondKernel_snd a b y).aestronglyMeasurable measurableSet_Icc)
    (b - a) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_greenSecondKernel_le hab y z

/-- Interval integrability of `z ↦ greenSecondKernel a b y z` on `a..b`. -/
theorem intervalIntegrable_greenSecondKernel (a b y : ℝ) :
    IntervalIntegrable (fun z ↦ greenSecondKernel a b y z) volume a b := by
  by_cases hab : a ≤ b
  · exact (continuousOn_greenSecondKernel_snd a b y).intervalIntegrable_of_Icc hab
  · have hlt : b < a := lt_of_not_ge hab
    rw [intervalIntegrable_iff, uIoc_of_ge hlt.le]
    have hZero : EqOn (fun z ↦ greenSecondKernel a b y z) (fun _ ↦ 0) (Icc b a) := fun _ _ ↦ by
      simp [greenSecondKernel, show ¬(a ≤ y ∧ y ≤ b ∧ _) from fun h ↦ hlt.not_ge (h.1.trans h.2.1)]
    exact ((continuousOn_const (c := (0 : ℝ))).congr hZero).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self

/-- The `L²([a, b])` equivalence class of the Green second-derivative slice `z ↦ K_{a,b}(y, z)`. -/
def greenSecondKernelLp (a b : ℝ) (hab : a < b) (y : ℝ) :
    Lp ℝ 2 (volume.restrict (Icc a b)) :=
  (memLp_greenSecondKernel hab.le y).toLp (fun z ↦ greenSecondKernel a b y z)

/-- Definitional unfolding of `greenSecondKernelLp`. -/
theorem greenSecondKernelLp_def (a b : ℝ) (hab : a < b) (y : ℝ) :
    greenSecondKernelLp a b hab y =
      (memLp_greenSecondKernel hab.le y).toLp (fun z ↦ greenSecondKernel a b y z) := rfl

/-- Almost-everywhere representation of `greenSecondKernelLp a b hab y` on `[a, b]`. -/
theorem coeFn_greenSecondKernelLp (a b : ℝ) (hab : a < b) (y : ℝ) :
    (greenSecondKernelLp a b hab y : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      fun z ↦ greenSecondKernel a b y z :=
  (memLp_greenSecondKernel hab.le y).coeFn_toLp

/-- Zero extension of a function defined on `Icc a b` to all of `ℝ`. -/
def zeroExtend (a b : ℝ) (f : Icc a b → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Icc a b then f ⟨x, hx⟩ else 0

/-- Definitional unfolding of `zeroExtend`. -/
theorem zeroExtend_def (a b : ℝ) (f : Icc a b → ℝ) (x : ℝ) :
    zeroExtend a b f x = if hx : x ∈ Icc a b then f ⟨x, hx⟩ else 0 := rfl

@[simp, grind =]
theorem zeroExtend_of_mem {a b : ℝ} (f : Icc a b → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    zeroExtend a b f x = f ⟨x, hx⟩ := by simp [zeroExtend, hx]

@[grind =]
theorem zeroExtend_coe {a b : ℝ} (f : Icc a b → ℝ) (x : Icc a b) :
    zeroExtend a b f x = f x := zeroExtend_of_mem f x.property

@[simp, grind =]
theorem zeroExtend_of_notMem {a b : ℝ} (f : Icc a b → ℝ) {x : ℝ} (hx : x ∉ Icc a b) :
    zeroExtend a b f x = 0 := by simp [zeroExtend, hx]

@[simp, grind =]
theorem zeroExtend_zero (a b : ℝ) : zeroExtend a b 0 = 0 := by
  ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]

@[simp, grind =]
theorem zeroExtend_add (a b : ℝ) (f g : Icc a b → ℝ) :
    zeroExtend a b (f + g) = zeroExtend a b f + zeroExtend a b g := by
  ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]

@[simp, grind =]
theorem zeroExtend_sub (a b : ℝ) (f g : Icc a b → ℝ) :
    zeroExtend a b (f - g) = zeroExtend a b f - zeroExtend a b g := by
  ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]

@[simp, grind =]
theorem zeroExtend_neg (a b : ℝ) (f : Icc a b → ℝ) :
    zeroExtend a b (-f) = -zeroExtend a b f := by
  ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]

@[simp, grind =]
theorem zeroExtend_smul (a b c : ℝ) (f : Icc a b → ℝ) :
    zeroExtend a b (c • f) = c • zeroExtend a b f := by
  ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- On `[a, b]`, the relative derivative of `zeroExtend a b (fun x : Icc a b ↦ F x)` agrees with
`derivWithin F (Icc a b)`. -/
@[simp]
theorem derivWithin_zeroExtend_eq {a b : ℝ} (F : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (zeroExtend a b (fun z : Icc a b ↦ F z)) (Icc a b) x =
      derivWithin F (Icc a b) x :=
  derivWithin_congr (fun _ hy ↦ zeroExtend_of_mem (fun z : Icc a b ↦ F z) hy)
    (zeroExtend_of_mem (fun z : Icc a b ↦ F z) hx)

end GreenKernel


end DirichletCurvature
