module

public import PaperLib.Analysis.Sobolev.DirichletCurvature.Defs
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Homogeneous Dirichlet Curvature Hilbert Space and Green Second-Derivative Isometry

This module constructs the homogeneous Dirichlet curvature Hilbert space
`DirichletCurvature.DirichletCurvatureSpace a b hab` ($W([a, b])$ for $a < b$), equips it with
its canonical Mathlib `RKHS` instance (`RKHS.instFunLike` coercion), and proves its pointwise Green
integral representation, inverse Green solution operator `greenSolve`, and surjective linear
isometry `secondDerivEquiv` onto $L^2([a, b])$.

## Main declarations

* Dirichlet curvature Hilbert space (`def:dc-hilbert-space`):
  `DirichletCurvature.DirichletCurvatureSpace`,
  `DirichletCurvature.DirichletCurvatureSpace.deriv1`,
  `DirichletCurvature.DirichletCurvatureSpace.deriv2`,
  `DirichletCurvature.DirichletCurvatureSpace.secondDerivLp`,
  `DirichletCurvature.DirichletCurvatureSpace.ofHasDirichletCurvature`,
  `DirichletCurvature.DirichletCurvatureSpace.inner_eq`,
  `DirichletCurvature.DirichletCurvatureSpace.norm_sq_eq`,
  `DirichletCurvature.DirichletCurvatureSpace.norm_eq`.
* Pointwise Green representation, RKHS evaluation & surjective linear isometry
  (`thm:dc-green-isometry`):
  `DirichletCurvature.DirichletCurvatureSpace.evalCLM`,
  `DirichletCurvature.DirichletCurvatureSpace.evalCLM_def`,
  `DirichletCurvature.DirichletCurvatureSpace.evalCLM_apply`,
  `DirichletCurvature.DirichletCurvatureSpace.instRKHS`,
  `DirichletCurvature.DirichletCurvatureSpace.apply_eq_integral_greenSecondKernel`,
  `DirichletCurvature.DirichletCurvatureSpace.abs_apply_le_norm_mul_norm`,
  `DirichletCurvature.DirichletCurvatureSpace.greenSolve`,
  `DirichletCurvature.DirichletCurvatureSpace.secondDerivLp_greenSolve`,
  `DirichletCurvature.DirichletCurvatureSpace.hasDerivWithinAt_deriv1_greenSolve_of_continuousOn`,
  `DirichletCurvature.DirichletCurvatureSpace.secondDerivEquiv`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace DirichletCurvature

private lemma hasDerivWithinAt_primitive_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ ∫ t in a..y, g t) (g x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b)
    ((hg_cont.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg_cont x hx)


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


/-! ### Section 3: Homogeneous Dirichlet curvature Hilbert space and Green isometry -/

section Space

/-- The homogeneous Dirichlet curvature space $W([a, b])$ for $a < b$, consisting of functions
`[a, b] → ℝ` whose zero extension belongs to `HasDirichletCurvature a b`. -/
structure DirichletCurvatureSpace (a b : ℝ) (hab : a < b) where
  /-- Underlying function on `[a, b]`. -/
  toFun : Icc a b → ℝ
  /-- Homogeneous Dirichlet curvature regularity of the zero extension on `[a, b]`. -/
  hasDirichletCurvature_zeroExtend : HasDirichletCurvature a b (zeroExtend a b toFun)

namespace DirichletCurvatureSpace

variable {a b : ℝ} {hab : a < b}

/-- Injectivity of `DirichletCurvatureSpace.toFun`. -/
theorem toFun_injective :
    Function.Injective (toFun : DirichletCurvatureSpace a b hab → Icc a b → ℝ) :=
  fun f g h ↦ by cases f; cases g; congr

/-- First relative derivative of `f ∈ DirichletCurvatureSpace a b hab` on `[a, b]`. -/
def deriv1 (f : DirichletCurvatureSpace a b hab) : ℝ → ℝ :=
  derivWithin (zeroExtend a b f.toFun) (Icc a b)

/-- Iterated relative second derivative of `f ∈ DirichletCurvatureSpace a b hab` on `[a, b]`. -/
def deriv2 (f : DirichletCurvatureSpace a b hab) : ℝ → ℝ :=
  derivWithin f.deriv1 (Icc a b)

/-- Equivalence class of `f.deriv2` in `L²([a, b])`. -/
def secondDerivLp (f : DirichletCurvatureSpace a b hab) :
    Lp ℝ 2 (volume.restrict (Icc a b)) :=
  f.hasDirichletCurvature_zeroExtend.2.2.2.2.toLp f.deriv2

/-- Almost-everywhere representation of `f.secondDerivLp` on `[a, b]`. -/
theorem coeFn_secondDerivLp (f : DirichletCurvatureSpace a b hab) :
    (f.secondDerivLp : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] f.deriv2 :=
  f.hasDirichletCurvature_zeroExtend.2.2.2.2.coeFn_toLp

private lemma hasCurvatureSobolev_toFun (f : DirichletCurvatureSpace a b hab) :
    HasCurvatureSobolev a b (zeroExtend a b f.toFun) :=
  f.hasDirichletCurvature_zeroExtend.2.2

/-- Zero element of `DirichletCurvatureSpace a b hab`. -/
instance instZero : Zero (DirichletCurvatureSpace a b hab) where
  zero :=
    { toFun := 0
      hasDirichletCurvature_zeroExtend := by
        simpa using hasDirichletCurvature_zero (a := a) (b := b) }

/-- Pointwise addition on `DirichletCurvatureSpace a b hab`. -/
instance instAdd : Add (DirichletCurvatureSpace a b hab) where
  add f g :=
    { toFun := f.toFun + g.toFun
      hasDirichletCurvature_zeroExtend := by
        simpa using hasDirichletCurvature_add hab
          f.hasDirichletCurvature_zeroExtend g.hasDirichletCurvature_zeroExtend }

/-- Pointwise negation on `DirichletCurvatureSpace a b hab`. -/
instance instNeg : Neg (DirichletCurvatureSpace a b hab) where
  neg f :=
    { toFun := -f.toFun
      hasDirichletCurvature_zeroExtend := by
        simpa using hasDirichletCurvature_neg hab f.hasDirichletCurvature_zeroExtend }

/-- Pointwise subtraction on `DirichletCurvatureSpace a b hab`. -/
instance instSub : Sub (DirichletCurvatureSpace a b hab) where
  sub f g :=
    { toFun := f.toFun - g.toFun
      hasDirichletCurvature_zeroExtend := by
        simpa using hasDirichletCurvature_sub hab
          f.hasDirichletCurvature_zeroExtend g.hasDirichletCurvature_zeroExtend }

/-- Real scalar multiplication on `DirichletCurvatureSpace a b hab`. -/
instance instSMulReal : SMul ℝ (DirichletCurvatureSpace a b hab) where
  smul c f :=
    { toFun := c • f.toFun
      hasDirichletCurvature_zeroExtend := by
        simpa using hasDirichletCurvature_smul hab c f.hasDirichletCurvature_zeroExtend }

/-- Natural scalar multiplication on `DirichletCurvatureSpace a b hab`. -/
instance instSMulNat : SMul ℕ (DirichletCurvatureSpace a b hab) where smul n f := (n : ℝ) • f

/-- Integer scalar multiplication on `DirichletCurvatureSpace a b hab`. -/
instance instSMulInt : SMul ℤ (DirichletCurvatureSpace a b hab) where smul n f := (n : ℝ) • f

/-- Additive commutative group structure on `DirichletCurvatureSpace a b hab`. -/
instance instAddCommGroup : AddCommGroup (DirichletCurvatureSpace a b hab) :=
  fast_instance% toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun (f : DirichletCurvatureSpace a b hab) (n : ℕ) ↦ by
      change (n : ℝ) • f.toFun = n • f.toFun; ext x; simp [nsmul_eq_mul])
    (fun (f : DirichletCurvatureSpace a b hab) (n : ℤ) ↦ by
      change (n : ℝ) • f.toFun = n • f.toFun; ext x; simp [zsmul_eq_mul])

/-- Real module structure on `DirichletCurvatureSpace a b hab`. -/
instance instModule : Module ℝ (DirichletCurvatureSpace a b hab) :=
  fast_instance% toFun_injective.module ℝ
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

@[simp]
theorem secondDerivLp_zero : (0 : DirichletCurvatureSpace a b hab).secondDerivLp = 0 := by
  apply Lp.ext
  refine (coeFn_secondDerivLp _).trans
    (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (volume.restrict (Icc a b))).symm)
  filter_upwards with x
  change derivWithin (derivWithin (zeroExtend a b 0) (Icc a b)) (Icc a b) x = 0
  simp [derivWithin_zero]

@[simp]
theorem secondDerivLp_add (f g : DirichletCurvatureSpace a b hab) :
    (f + g).secondDerivLp = f.secondDerivLp + g.secondDerivLp := by
  apply Lp.ext
  have h1 : (f + g).deriv2 =ᵐ[volume.restrict (Icc a b)] f.deriv2 + g.deriv2 := by
    change derivWithin (derivWithin (zeroExtend a b (f.toFun + g.toFun)) (Icc a b))
      (Icc a b) =ᵐ[volume.restrict (Icc a b)] _
    rw [zeroExtend_add]
    exact derivWithin_derivWithin_add_ae hab f.hasCurvatureSobolev_toFun
      g.hasCurvatureSobolev_toFun
  exact (coeFn_secondDerivLp _).trans
    (h1.trans (((coeFn_secondDerivLp f).add (coeFn_secondDerivLp g)).symm.trans
      (Lp.coeFn_add f.secondDerivLp g.secondDerivLp).symm))

@[simp]
theorem secondDerivLp_neg (f : DirichletCurvatureSpace a b hab) :
    (-f).secondDerivLp = -f.secondDerivLp := by
  apply Lp.ext
  have h1 : (-f).deriv2 =ᵐ[volume.restrict (Icc a b)] -f.deriv2 := by
    change derivWithin (derivWithin (zeroExtend a b (-f.toFun)) (Icc a b))
      (Icc a b) =ᵐ[volume.restrict (Icc a b)] _
    rw [zeroExtend_neg]
    exact derivWithin_derivWithin_neg_ae hab f.hasCurvatureSobolev_toFun
  exact (coeFn_secondDerivLp _).trans
    (h1.trans ((coeFn_secondDerivLp f).neg.symm.trans (Lp.coeFn_neg f.secondDerivLp).symm))

@[simp]
theorem secondDerivLp_sub (f g : DirichletCurvatureSpace a b hab) :
    (f - g).secondDerivLp = f.secondDerivLp - g.secondDerivLp := by
  rw [sub_eq_add_neg, secondDerivLp_add, secondDerivLp_neg, ← sub_eq_add_neg]

@[simp]
theorem secondDerivLp_smul (c : ℝ) (f : DirichletCurvatureSpace a b hab) :
    (c • f).secondDerivLp = c • f.secondDerivLp := by
  apply Lp.ext
  have h1 : (c • f).deriv2 =ᵐ[volume.restrict (Icc a b)] c • f.deriv2 := by
    change derivWithin (derivWithin (zeroExtend a b (c • f.toFun)) (Icc a b))
      (Icc a b) =ᵐ[volume.restrict (Icc a b)] _
    rw [zeroExtend_smul]
    exact derivWithin_derivWithin_smul_ae hab c f.hasCurvatureSobolev_toFun
  exact (coeFn_secondDerivLp _).trans
    (h1.trans (((coeFn_secondDerivLp f).const_smul c).symm.trans
      (Lp.coeFn_smul c f.secondDerivLp).symm))

private lemma intervalIntegrable_of_lp (hab : a < b)
    (h : Lp ℝ 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (h : ℝ → ℝ) volume a b := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hi := (Lp.memLp h).integrable one_le_two
  rw [← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc] at hi
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi

private lemma intervalIntegrable_deriv2 (f : DirichletCurvatureSpace a b hab) :
    IntervalIntegrable f.deriv2 volume a b := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hint := f.hasCurvatureSobolev_toFun.2.2.integrable one_le_two
  rw [← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc] at hint
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hint

private lemma intervalIntegral_double_swap {a x : ℝ} (hax : a ≤ x) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x) :
    ∫ t in a..x, ∫ z in a..t, g z = ∫ z in a..x, (x - z) * g z := by
  let H : ℝ → ℝ → ℝ := fun t z ↦ if z ≤ t then g z else 0
  have hint_ax : IntegrableOn g (Ioc a x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp hg
  have hmeas_tri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hH_int : IntegrableOn (Function.uncurry H) (uIoc a x ×ˢ uIoc a x) := by
    rw [uIoc_of_le hax]
    have h_comp : IntegrableOn (fun p : ℝ × ℝ ↦ g p.2) (Ioc a x ×ˢ Ioc a x) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have : IsFiniteMeasure (volume.restrict (Ioc a x)) := Real.isFiniteMeasure_restrict_Ioc _ _
      exact hint_ax.integrable.comp_snd (volume.restrict (Ioc a x))
    rw [show Function.uncurry H = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ g p.2) by
      ext ⟨t, z⟩; simp [H, Set.indicator_apply]]
    exact h_comp.indicator hmeas_tri
  have hL : (∫ t in a..x, ∫ z in a..t, g z) = ∫ t in a..x, ∫ z in a..x, H t z := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le hax] at ht
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le hax,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right ht.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun z hz ↦ ?_)
    by_cases hzt : z ≤ t <;> simp [H, hzt, hz.1]
  have hR : (∫ z in a..x, ∫ t in a..x, H t z) = ∫ z in a..x, (x - z) * g z := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z hz ↦ ?_)
    rw [uIoc_of_le hax] at hz
    rw [intervalIntegral.integral_of_le hax]
    have h_ae : ∀ᵐ t ∂volume, t ∈ Ioc a x →
        H t z = (Ioc z x).indicator (fun _ ↦ g z) t := by
      have hne : ∀ᵐ t : ℝ, t ≠ z := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t htz ht
      rcases lt_or_gt_of_ne htz with hlt | hgt
      · simp [H, hlt.not_ge, Set.indicator_of_notMem (fun h : t ∈ Ioc z x ↦ hlt.not_ge h.1.le)]
      · simp [H, hgt.le, Set.indicator_of_mem (show t ∈ Ioc z x from ⟨hgt, ht.2⟩)]
    rw [setIntegral_congr_ae measurableSet_Ioc h_ae,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hz.1.le),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hz.2]
  rw [hL, MeasureTheory.intervalIntegral_intervalIntegral_swap hH_int, hR]

private lemma f_eq_c_add_double_integral (f : DirichletCurvatureSpace a b hab)
    {x : ℝ} (hx : x ∈ Icc a b) :
    zeroExtend a b f.toFun x =
      (x - a) * f.deriv1 a + ∫ z in a..x, (x - z) * f.deriv2 z := by
  have hftc1 := sub_eq_intervalIntegral_derivWithin hab f.hasCurvatureSobolev_toFun.1 hx
  have ha0 : zeroExtend a b f.toFun a = 0 := f.hasDirichletCurvature_zeroExtend.1
  rw [ha0, sub_zero] at hftc1
  have hsub : ∀ t ∈ Icc a x, f.deriv1 t = f.deriv1 a + ∫ z in a..t, f.deriv2 z := fun t ht ↦ by
    have hftc2 := derivWithin_sub_eq_intervalIntegral_derivWithin_derivWithin hab
      f.hasCurvatureSobolev_toFun.2.1 (Icc_subset_Icc le_rfl hx.2 ht)
    change f.deriv1 t - f.deriv1 a = ∫ z in a..t, f.deriv2 z at hftc2
    linarith
  have hint_ax : IntervalIntegrable f.deriv2 volume a x :=
    (intervalIntegrable_deriv2 f).mono_set
      (by rw [uIcc_of_le hx.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hx.2)
  have h2 : IntervalIntegrable (fun t ↦ ∫ z in a..t, f.deriv2 z) volume a x :=
    (intervalIntegral.continuousOn_primitive_interval' hint_ax left_mem_uIcc).intervalIntegrable
  rw [hftc1, show derivWithin (zeroExtend a b f.toFun) (Icc a b) = f.deriv1 from rfl,
    intervalIntegral.integral_congr (uIcc_of_le hx.1 ▸ hsub),
    intervalIntegral.integral_add intervalIntegrable_const h2,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral_double_swap hx.1 hint_ax]

private lemma greenKernel_integral_combine {a b y : ℝ} (hab : a < b) (hy : y ∈ Icc a b)
    {h : ℝ → ℝ} (h_int_ab : IntervalIntegrable h volume a b) :
    -((y - a) / (b - a) * ∫ z in a..b, (b - z) * h z) + ∫ z in a..y, (y - z) * h z =
      ∫ z in a..b, greenSecondKernel a b y z * h z := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hint_left : IntervalIntegrable (fun z ↦ (b - z) * h z) volume a b :=
    h_int_ab.continuousOn_mul (by fun_prop)
  have hsub_ay : uIcc a y ⊆ uIcc a b := by
    rw [uIcc_of_le hy.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hy.2
  have hsub_yb : uIcc y b ⊆ uIcc a b := by
    rw [uIcc_of_le hy.2, uIcc_of_le hab.le]; exact Icc_subset_Icc hy.1 le_rfl
  have hint_split1 := (hint_left.mono_set hsub_ay).const_mul ((y - a) / (b - a))
  have hint_split2 := (hint_left.mono_set hsub_yb).const_mul ((y - a) / (b - a))
  have hint_yz : IntervalIntegrable (fun z ↦ (y - z) * h z) volume a y :=
    (h_int_ab.mono_set hsub_ay).continuousOn_mul (by fun_prop)
  have hsplit : (y - a) / (b - a) * ∫ z in a..b, (b - z) * h z =
      (∫ z in a..y, (y - a) / (b - a) * ((b - z) * h z)) +
        ∫ z in y..b, (y - a) / (b - a) * ((b - z) * h z) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hint_split1 hint_split2]
  have h1 : (∫ z in a..y, (y - z) * h z) -
      (∫ z in a..y, (y - a) / (b - a) * ((b - z) * h z)) =
      ∫ z in a..y, greenSecondKernel a b y z * h z := by
    rw [← intervalIntegral.integral_sub hint_yz hint_split1]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hy.1] at hz
    rw [greenSecondKernel_eq_of_ge hy (Icc_subset_Icc le_rfl hy.2 hz) hz.2]
    field_simp [hba]; ring
  have h2 : -(∫ z in y..b, (y - a) / (b - a) * ((b - z) * h z)) =
      ∫ z in y..b, greenSecondKernel a b y z * h z := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hy.2] at hz
    rw [greenSecondKernel_eq_of_le hy (Icc_subset_Icc hy.1 le_rfl hz) hz.1]
    field_simp [hba]; ring
  have hint_full : IntervalIntegrable (fun z ↦ greenSecondKernel a b y z * h z) volume a b :=
    h_int_ab.continuousOn_mul (uIcc_of_le hab.le ▸ continuousOn_greenSecondKernel_snd a b y)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_full.mono_set hsub_ay)
    (hint_full.mono_set hsub_yb), hsplit]
  linarith

private lemma toFun_apply_eq_integral_greenSecondKernel (f : DirichletCurvatureSpace a b hab)
    (y : Icc a b) :
    f.toFun y = ∫ z in a..b, greenSecondKernel a b y z * f.deriv2 z := by
  have hb_eq := f_eq_c_add_double_integral f (right_mem_Icc.mpr hab.le)
  have hb0 : zeroExtend a b f.toFun b = 0 := f.hasDirichletCurvature_zeroExtend.2.1
  rw [hb0] at hb_eq
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hc : f.deriv1 a = -((b - a)⁻¹ * ∫ z in a..b, (b - z) * f.deriv2 z) := by
    have h1 : (b - a) * f.deriv1 a = -∫ z in a..b, (b - z) * f.deriv2 z := by linarith
    calc f.deriv1 a = (b - a)⁻¹ * ((b - a) * f.deriv1 a) := by field_simp [hba]
      _ = -((b - a)⁻¹ * ∫ z in a..b, (b - z) * f.deriv2 z) := by rw [h1, mul_neg]
  have hy_eq := f_eq_c_add_double_integral f y.property
  rw [zeroExtend_coe, hc,
    show ((y : ℝ) - a) * -((b - a)⁻¹ * ∫ z in a..b, (b - z) * f.deriv2 z) =
      -(((y : ℝ) - a) / (b - a) * ∫ z in a..b, (b - z) * f.deriv2 z) by ring] at hy_eq
  exact hy_eq.trans (greenKernel_integral_combine hab y.property (intervalIntegrable_deriv2 f))

private lemma toFun_apply_eq_inner_greenSecondKernelLp (f : DirichletCurvatureSpace a b hab)
    (y : Icc a b) :
    f.toFun y = ⟪greenSecondKernelLp a b hab y, f.secondDerivLp⟫_ℝ := by
  rw [toFun_apply_eq_integral_greenSecondKernel f y, L2.inner_def]
  have hcongr : (fun z ↦ ⟪greenSecondKernelLp a b hab y z, f.secondDerivLp z⟫_ℝ)
      =ᵐ[volume.restrict (Icc a b)] fun z ↦ greenSecondKernel a b y z * f.deriv2 z := by
    filter_upwards [coeFn_greenSecondKernelLp a b hab y, coeFn_secondDerivLp f] with z hz1 hz2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hz1, hz2]
  rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

private lemma abs_toFun_apply_le_norm_mul_norm (f : DirichletCurvatureSpace a b hab)
    (y : Icc a b) :
    |f.toFun y| ≤ ‖greenSecondKernelLp a b hab y‖ * ‖f.secondDerivLp‖ := by
  rw [toFun_apply_eq_inner_greenSecondKernelLp f y, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

/-- Injectivity of `secondDerivLp`. -/
theorem secondDerivLp_injective :
    Function.Injective (secondDerivLp (a := a) (b := b) (hab := hab)) := fun f g hfg ↦ by
  refine toFun_injective (funext fun y ↦ ?_)
  rw [toFun_apply_eq_inner_greenSecondKernelLp f y,
    toFun_apply_eq_inner_greenSecondKernelLp g y, hfg]

/-- Inner product core on `DirichletCurvatureSpace a b hab` induced by `secondDerivLp`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (DirichletCurvatureSpace a b hab) where
  inner f g := ⟪f.secondDerivLp, g.secondDerivLp⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg f := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite f hf := secondDerivLp_injective
    ((inner_self_eq_zero.mp hf).trans secondDerivLp_zero.symm)
  add_left f g w := by simp [inner_add_left]
  smul_left f g c := by simp [inner_smul_left]

/-- Normed additive commutative group structure on `DirichletCurvatureSpace a b hab`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DirichletCurvatureSpace a b hab) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `DirichletCurvatureSpace a b hab`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (DirichletCurvatureSpace a b hab) :=
  InnerProductSpace.ofCore innerCore.toCore

/-- Inner product on `DirichletCurvatureSpace a b hab` as the integral of `deriv2` products. -/
theorem inner_eq (f g : DirichletCurvatureSpace a b hab) :
    ⟪f, g⟫_ℝ = ∫ t in a..b, f.deriv2 t * g.deriv2 t := by
  change ⟪f.secondDerivLp, g.secondDerivLp⟫_ℝ = _
  rw [L2.inner_def]
  have hcongr : (fun t ↦ ⟪f.secondDerivLp t, g.secondDerivLp t⟫_ℝ)
      =ᵐ[volume.restrict (Icc a b)] fun t ↦ f.deriv2 t * g.deriv2 t := by
    filter_upwards [coeFn_secondDerivLp f, coeFn_secondDerivLp g] with t hf hg
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hf, hg]
  rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

@[simp]
theorem inner_secondDerivLp (f g : DirichletCurvatureSpace a b hab) :
    ⟪f.secondDerivLp, g.secondDerivLp⟫_ℝ = ⟪f, g⟫_ℝ := rfl

@[simp]
theorem norm_secondDerivLp (f : DirichletCurvatureSpace a b hab) :
    ‖f.secondDerivLp‖ = ‖f‖ := by
  have hsq : ‖f.secondDerivLp‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rfl
  nlinarith [norm_nonneg f.secondDerivLp, norm_nonneg f]

/-- Squared norm on `DirichletCurvatureSpace a b hab` as `∫ t in a..b, (f.deriv2 t) ^ 2`. -/
theorem norm_sq_eq (f : DirichletCurvatureSpace a b hab) :
    ‖f‖ ^ 2 = ∫ t in a..b, (f.deriv2 t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  exact intervalIntegral.integral_congr fun _ _ ↦ (sq _).symm

/-- Norm on `DirichletCurvatureSpace a b hab` as `√(∫ t in a..b, (f.deriv2 t) ^ 2)`. -/
theorem norm_eq (f : DirichletCurvatureSpace a b hab) :
    ‖f‖ = √(∫ t in a..b, (f.deriv2 t) ^ 2) := by
  rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg f)]

/-- Continuous linear point evaluation functional `f ↦ f.toFun y` on
`DirichletCurvatureSpace a b hab` (bounded by `‖greenSecondKernelLp a b hab y‖`). -/
def evalCLM (a b : ℝ) (hab : a < b) (y : Icc a b) : DirichletCurvatureSpace a b hab →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.toFun y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖greenSecondKernelLp a b hab y‖
    fun f ↦ by
      rw [Real.norm_eq_abs, ← norm_secondDerivLp f]
      exact abs_toFun_apply_le_norm_mul_norm f y

/-- **Reproducing kernel Hilbert space structure** on `DirichletCurvatureSpace a b hab` over
`Icc a b`, providing the sole canonical `FunLike` coercion (`RKHS.instFunLike`) satisfying
`⇑f = f.toFun` definitionally. -/
instance instRKHS : RKHS ℝ (DirichletCurvatureSpace a b hab) (Icc a b) ℝ where
  coeCLM := ContinuousLinearMap.pi (evalCLM a b hab)
  coeCLM_injective _ _ h := toFun_injective (funext fun y ↦ congrFun h y)

/-- Definitional unfolding of `evalCLM`. -/
theorem evalCLM_def (a b : ℝ) (hab : a < b) (y : Icc a b) :
    evalCLM a b hab y =
      LinearMap.mkContinuous
        { toFun := fun f ↦ f y
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        ‖greenSecondKernelLp a b hab y‖
        fun f ↦ by
          rw [Real.norm_eq_abs, ← norm_secondDerivLp f]
          exact abs_toFun_apply_le_norm_mul_norm f y := rfl

@[simp]
theorem evalCLM_apply (y : Icc a b) (f : DirichletCurvatureSpace a b hab) :
    evalCLM a b hab y f = f y := rfl

@[simp]
theorem toFun_eq_coe (f : DirichletCurvatureSpace a b hab) : f.toFun = f := rfl

/-- Definitional unfolding of `deriv1`. -/
theorem deriv1_def (f : DirichletCurvatureSpace a b hab) :
    f.deriv1 = derivWithin (zeroExtend a b f) (Icc a b) := rfl

/-- Definitional unfolding of `deriv2`. -/
theorem deriv2_def (f : DirichletCurvatureSpace a b hab) :
    f.deriv2 = derivWithin f.deriv1 (Icc a b) := rfl

/-- Definitional unfolding of `secondDerivLp`. -/
theorem secondDerivLp_def (f : DirichletCurvatureSpace a b hab) :
    f.secondDerivLp = f.hasDirichletCurvature_zeroExtend.2.2.2.2.toLp f.deriv2 := rfl

/-- `zeroExtend a b f` satisfies `HasCurvatureSobolev a b`. -/
theorem hasCurvatureSobolev (f : DirichletCurvatureSpace a b hab) :
    HasCurvatureSobolev a b (zeroExtend a b f) :=
  f.hasDirichletCurvature_zeroExtend.2.2

@[simp]
theorem apply_left (f : DirichletCurvatureSpace a b hab) :
    f ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
  have h := f.hasDirichletCurvature_zeroExtend.1
  rwa [toFun_eq_coe, zeroExtend_of_mem _ (left_mem_Icc.mpr hab.le)] at h

@[simp]
theorem apply_right (f : DirichletCurvatureSpace a b hab) :
    f ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
  have h := f.hasDirichletCurvature_zeroExtend.2.1
  rwa [toFun_eq_coe, zeroExtend_of_mem _ (right_mem_Icc.mpr hab.le)] at h

/-- Construct an element of `DirichletCurvatureSpace a b hab` from a function `f : ℝ → ℝ`
satisfying `HasDirichletCurvature a b f`. -/
def ofHasDirichletCurvature {f : ℝ → ℝ} (hf : HasDirichletCurvature a b f) :
    DirichletCurvatureSpace a b hab where
  toFun x := f x
  hasDirichletCurvature_zeroExtend := by
    have hcongr_u : EqOn (zeroExtend a b fun x : Icc a b ↦ f x) f (uIcc a b) :=
      fun _ hx ↦ zeroExtend_of_mem _ (uIcc_of_le hab.le ▸ hx)
    have hcongr_d : EqOn (derivWithin (zeroExtend a b fun x : Icc a b ↦ f x) (Icc a b))
        (derivWithin f (Icc a b)) (uIcc a b) :=
      fun _ hx ↦ derivWithin_zeroExtend_eq f (uIcc_of_le hab.le ▸ hx)
    refine ⟨by simpa [zeroExtend_of_mem _ (left_mem_Icc.mpr hab.le)] using hf.1,
      by simpa [zeroExtend_of_mem _ (right_mem_Icc.mpr hab.le)] using hf.2.1,
      hf.2.2.1.congr hcongr_u.symm, hf.2.2.2.1.congr hcongr_d.symm, hf.2.2.2.2.ae_eq ?_⟩
    rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact (derivWithin_congr (fun _ hy ↦ derivWithin_zeroExtend_eq f hy)
      (derivWithin_zeroExtend_eq f (Ioo_subset_Icc_self hx))).symm

@[simp]
theorem ofHasDirichletCurvature_apply {f : ℝ → ℝ} (hf : HasDirichletCurvature a b f)
    (x : Icc a b) :
    (ofHasDirichletCurvature (hab := hab) hf) x = f x := rfl

@[simp]
theorem secondDerivLp_ofHasDirichletCurvature {f : ℝ → ℝ} (hf : HasDirichletCurvature a b f) :
    (ofHasDirichletCurvature (hab := hab) hf).secondDerivLp =
      hf.2.2.2.2.toLp (derivWithin (derivWithin f (Icc a b)) (Icc a b)) := by
  apply Lp.ext
  refine (coeFn_secondDerivLp _).trans (EventuallyEq.trans ?_ hf.2.2.2.2.coeFn_toLp.symm)
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hx
  exact derivWithin_congr (fun _ hy ↦ derivWithin_zeroExtend_eq f hy)
    (derivWithin_zeroExtend_eq f (Ioo_subset_Icc_self hx))

/-- **Pointwise Green representation**: for every `f : DirichletCurvatureSpace a b hab` and
`y : Icc a b`, `f y = ∫ z in a..b, greenSecondKernel a b y z * f.deriv2 z`. -/
theorem apply_eq_integral_greenSecondKernel (f : DirichletCurvatureSpace a b hab)
    (y : Icc a b) :
    f y = ∫ z in a..b, greenSecondKernel a b y z * f.deriv2 z :=
  toFun_apply_eq_integral_greenSecondKernel f y

/-- Point evaluation as an `L²([a, b])` inner product against `greenSecondKernelLp`. -/
theorem apply_eq_inner_greenSecondKernelLp (f : DirichletCurvatureSpace a b hab) (y : Icc a b) :
    f y = ⟪greenSecondKernelLp a b hab y, f.secondDerivLp⟫_ℝ :=
  toFun_apply_eq_inner_greenSecondKernelLp f y

/-- **Cauchy–Schwarz pointwise bound**: for every `f : DirichletCurvatureSpace a b hab` and
`y : Icc a b`, `|f y| ≤ ‖greenSecondKernelLp a b hab y‖ * ‖f.secondDerivLp‖`. -/
theorem abs_apply_le_norm_mul_norm (f : DirichletCurvatureSpace a b hab) (y : Icc a b) :
    |f y| ≤ ‖greenSecondKernelLp a b hab y‖ * ‖f.secondDerivLp‖ :=
  abs_toFun_apply_le_norm_mul_norm f y

private lemma greenSolve_hasDerivWithinAt {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (h_int_ab : IntervalIntegrable h volume a b) (y : ℝ) (hy : y ∈ Icc a b) :
    let c : ℝ := -((b - a)⁻¹ * ∫ z in a..b, (b - z) * h z)
    let H1 : ℝ → ℝ := fun t ↦ c + ∫ z in a..t, h z
    let F : ℝ → ℝ := fun u ↦ c * (u - a) + ∫ t in a..u, ∫ z in a..t, h z
    HasDerivWithinAt F (H1 y) (Icc a b) y := by
  intro c H1 F
  have h1 : HasDerivWithinAt (fun u ↦ c * (u - a)) c (Icc a b) y := by
    simpa using (((hasDerivWithinAt_id y (Icc a b)).sub_const a).const_mul c)
  have ha_u : a ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le
  have hprim_cont : ContinuousOn (fun t ↦ ∫ z in a..t, h z) (Icc a b) :=
    (uIcc_of_le hab.le) ▸ (intervalIntegral.continuousOn_primitive_interval' h_int_ab ha_u)
  exact h1.add (hasDerivWithinAt_primitive_Icc hprim_cont hy)

private lemma greenSolve_F_eq_green {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (h_int_ab : IntervalIntegrable h volume a b) {y : ℝ} (hy : y ∈ Icc a b) :
    let c : ℝ := -((b - a)⁻¹ * ∫ z in a..b, (b - z) * h z)
    c * (y - a) + ∫ t in a..y, ∫ z in a..t, h z =
      ∫ z in a..b, greenSecondKernel a b y z * h z := by
  intro c
  have hint_ay : IntervalIntegrable h volume a y :=
    h_int_ab.mono_set (by rw [uIcc_of_le hy.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hy.2)
  rw [intervalIntegral_double_swap hy.1 hint_ay,
    show c * (y - a) = -((y - a) / (b - a) * ∫ z in a..b, (b - z) * h z) by simp [c]; ring]
  exact greenKernel_integral_combine hab hy h_int_ab

private lemma greenSolve_deriv1_eq {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (h_int_ab : IntervalIntegrable h volume a b)
    {g : ℝ → ℝ} (hg : EqOn g (fun y ↦ ∫ z in a..b, greenSecondKernel a b y z * h z) (Icc a b)) :
    EqOn (derivWithin g (Icc a b))
      (fun t ↦ -((b - a)⁻¹ * ∫ z in a..b, (b - z) * h z) + ∫ z in a..t, h z) (Icc a b) :=
  fun y hy ↦ by
    have hcongr_Icc : EqOn g (fun u ↦ -((b - a)⁻¹ * ∫ z in a..b, (b - z) * h z) * (u - a) +
        ∫ t in a..u, ∫ z in a..t, h z) (Icc a b) :=
      fun u hu ↦ (hg hu).trans (greenSolve_F_eq_green hab h_int_ab hu).symm
    rw [derivWithin_congr hcongr_Icc (hcongr_Icc hy)]
    exact (greenSolve_hasDerivWithinAt hab h_int_ab y hy).derivWithin (uniqueDiffOn_Icc hab y hy)

private lemma greenSolve_deriv2_ae {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (h_int_ab : IntervalIntegrable h volume a b)
    (g : ℝ → ℝ) (hg : EqOn g (fun y ↦ ∫ z in a..b, greenSecondKernel a b y z * h z) (Icc a b)) :
    derivWithin (derivWithin g (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)] h := by
  have hD1_eq := greenSolve_deriv1_eq hab h_int_ab hg
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h_int_ab.ae_hasDerivAt_integral] with z hz_int hz_oo
  have hzu : z ∈ uIcc a b := Icc_subset_uIcc (Ioo_subset_Icc_self hz_oo)
  have ha_u : a ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le
  have hH1_deriv : HasDerivAt
      (fun t ↦ -((b - a)⁻¹ * ∫ w in a..b, (b - w) * h w) + ∫ w in a..t, h w) (h z) z := by
    simpa using (hz_int hzu a ha_u).const_add (-((b - a)⁻¹ * ∫ w in a..b, (b - w) * h w))
  rw [derivWithin_congr hD1_eq (hD1_eq (Ioo_subset_Icc_self hz_oo)),
    derivWithin_of_mem_nhds (Icc_mem_nhds hz_oo.1 hz_oo.2), hH1_deriv.deriv]

/-- Homogeneous Dirichlet curvature regularity of the zero-extended Green integral of any
`h ∈ L²([a, b])`. -/
theorem greenSolve_hasDirichletCurvature {a b : ℝ} (hab : a < b)
    (h : Lp ℝ 2 (volume.restrict (Icc a b))) :
    HasDirichletCurvature a b
      (zeroExtend a b fun y : Icc a b ↦ ∫ z in a..b, greenSecondKernel a b y z * h z) := by
  have h_int_ab := intervalIntegrable_of_lp hab h
  let c : ℝ := -((b - a)⁻¹ * ∫ z in a..b, (b - z) * h z)
  let H1 : ℝ → ℝ := fun t ↦ c + ∫ z in a..t, h z
  let F : ℝ → ℝ := fun y ↦ c * (y - a) + ∫ t in a..y, ∫ z in a..t, h z
  have ha_u : a ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le
  have hH1_ac : AbsolutelyContinuousOnInterval H1 a b :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (h_int_ab.absolutelyContinuousOnInterval_intervalIntegral (c := a) ha_u)
  have hH1_cont : ContinuousOn H1 (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hH1_ac.continuousOn
  have hF_ac : AbsolutelyContinuousOnInterval F a b :=
    ac_of_hasDerivWithinAt_continuousOn hab
      (fun y hy ↦ greenSolve_hasDerivWithinAt hab h_int_ab y hy)
      hH1_cont
  have hcongr_Icc :
      EqOn (zeroExtend a b fun y : Icc a b ↦ ∫ z in a..b, greenSecondKernel a b y z * h z)
        F (Icc a b) :=
    fun y hy ↦ (zeroExtend_of_mem _ hy).trans (greenSolve_F_eq_green hab h_int_ab hy).symm
  have hD1_eq := greenSolve_deriv1_eq hab h_int_ab
    (g := zeroExtend a b fun y : Icc a b ↦ ∫ z in a..b, greenSecondKernel a b y z * h z)
    (fun _ hy ↦ zeroExtend_of_mem _ hy)
  have hD2_ae := greenSolve_deriv2_ae hab h_int_ab
    (zeroExtend a b fun y : Icc a b ↦ ∫ z in a..b, greenSecondKernel a b y z * h z)
    (fun _ hy ↦ zeroExtend_of_mem _ hy)
  refine ⟨by simp [zeroExtend_of_mem _ (left_mem_Icc.mpr hab.le)],
    by simp [zeroExtend_of_mem _ (right_mem_Icc.mpr hab.le)],
    hF_ac.congr (by rw [uIcc_of_le hab.le]; exact hcongr_Icc.symm),
    hH1_ac.congr (by rw [uIcc_of_le hab.le]; exact hD1_eq.symm),
    (Lp.memLp h).ae_eq hD2_ae.symm⟩

/-- **Green solution operator**: given `h ∈ L²([a, b])`, returns the function
`y ↦ ∫ z in a..b, greenSecondKernel a b y z * h z` in `DirichletCurvatureSpace a b hab`. -/
def greenSolve (a b : ℝ) (hab : a < b)
    (h : Lp ℝ 2 (volume.restrict (Icc a b))) : DirichletCurvatureSpace a b hab where
  toFun y := ∫ z in a..b, greenSecondKernel a b y z * h z
  hasDirichletCurvature_zeroExtend := greenSolve_hasDirichletCurvature hab h

@[simp]
theorem greenSolve_apply (h : Lp ℝ 2 (volume.restrict (Icc a b))) (y : Icc a b) :
    greenSolve a b hab h y = ∫ z in a..b, greenSecondKernel a b y z * h z := rfl

@[simp]
theorem secondDerivLp_greenSolve (h : Lp ℝ 2 (volume.restrict (Icc a b))) :
    (greenSolve a b hab h).secondDerivLp = h := by
  apply Lp.ext
  exact (coeFn_secondDerivLp (greenSolve a b hab h)).trans
    (greenSolve_deriv2_ae hab (intervalIntegrable_of_lp hab h)
      (zeroExtend a b (greenSolve a b hab h))
      (fun _ hy ↦ by rw [zeroExtend_of_mem _ hy, greenSolve_apply]))

@[simp]
theorem greenSolve_secondDerivLp (f : DirichletCurvatureSpace a b hab) :
    greenSolve a b hab f.secondDerivLp = f :=
  secondDerivLp_injective (secondDerivLp_greenSolve f.secondDerivLp)

/-- If `h ∈ L²([a, b])` agrees a.e. on `[a, b]` with a continuous function `H : ℝ → ℝ`, then the
first relative derivative of `greenSolve a b hab h` has everywhere relative derivative `H z` on
`[a, b]`, so in particular `(greenSolve a b hab h).deriv2 z = H z` for all `z ∈ [a, b]`. -/
theorem hasDerivWithinAt_deriv1_greenSolve_of_continuousOn
    (h : Lp ℝ 2 (volume.restrict (Icc a b))) {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc a b))
    (hH_ae : (h : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] H) :
    (∀ z ∈ Icc a b, HasDerivWithinAt (greenSolve a b hab h).deriv1 (H z) (Icc a b) z) ∧
      ∀ z ∈ Icc a b, (greenSolve a b hab h).deriv2 z = H z := by
  have h_int_ab := intervalIntegrable_of_lp hab h
  have hD1_eq := greenSolve_deriv1_eq hab h_int_ab
    (g := zeroExtend a b (greenSolve a b hab h))
    (fun _ hy ↦ by rw [zeroExtend_of_mem _ hy, greenSolve_apply])
  have hInt_eq : ∀ t ∈ Icc a b, (∫ w in a..t, (h : ℝ → ℝ) w) = ∫ w in a..t, H w := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) hH_ae)
  have hD1_H : EqOn (greenSolve a b hab h).deriv1
      (fun t ↦ -((b - a)⁻¹ * ∫ w in a..b, (b - w) * h w) + ∫ w in a..t, H w) (Icc a b) :=
    fun t ht ↦ (hD1_eq ht).trans (by dsimp only; rw [hInt_eq t ht])
  have hDeriv : ∀ z ∈ Icc a b,
      HasDerivWithinAt (greenSolve a b hab h).deriv1 (H z) (Icc a b) z := fun z hz ↦
    ((hasDerivWithinAt_primitive_Icc hH_cont hz).const_add
      (-((b - a)⁻¹ * ∫ w in a..b, (b - w) * h w))).congr
      (fun t ht ↦ hD1_H ht) (hD1_H hz)
  exact ⟨hDeriv, fun z hz ↦ (hDeriv z hz).derivWithin (uniqueDiffOn_Icc hab z hz)⟩

/-- **Second-derivative linear isometry equivalence**:
`DirichletCurvatureSpace a b hab ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Icc a b))` with inverse
`greenSolve a b hab`. -/
def secondDerivEquiv :
    DirichletCurvatureSpace a b hab ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) where
  toFun := secondDerivLp
  invFun := greenSolve a b hab
  left_inv := greenSolve_secondDerivLp
  right_inv := secondDerivLp_greenSolve
  map_add' := secondDerivLp_add
  map_smul' := secondDerivLp_smul
  norm_map' := norm_secondDerivLp

@[simp]
theorem secondDerivEquiv_apply (f : DirichletCurvatureSpace a b hab) :
    secondDerivEquiv f = f.secondDerivLp := rfl

@[simp]
theorem secondDerivEquiv_symm_apply (h : Lp ℝ 2 (volume.restrict (Icc a b))) :
    (secondDerivEquiv (a := a) (b := b) (hab := hab)).symm h = greenSolve a b hab h := rfl

/-- Completeness of `DirichletCurvatureSpace a b hab` as a real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (DirichletCurvatureSpace a b hab) :=
  (secondDerivEquiv (a := a) (b := b) (hab := hab)).toIsometryEquiv.completeSpace_iff.mpr
    inferInstance

/-- `DirichletCurvatureSpace a b hab` is nontrivial for `a < b`. -/
instance instNontrivial : Nontrivial (DirichletCurvatureSpace a b hab) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let h1 : Lp ℝ 2 (volume.restrict (Icc a b)) :=
    indicatorConstLp (p := 2) (μ := volume.restrict (Icc a b)) (s := Icc a b)
      measurableSet_Icc (measure_ne_top _ _) (1 : ℝ)
  refine ⟨⟨greenSolve a b hab h1, 0, fun h ↦ ?_⟩⟩
  have hlp := congrArg secondDerivLp h
  rw [secondDerivLp_greenSolve, secondDerivLp_zero] at hlp
  have hnorm : ‖h1‖ = 0 := by rw [hlp, norm_zero]
  rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,
    measureReal_restrict_apply_self, Real.volume_real_Icc_of_le hab.le] at hnorm
  simp only [ENNReal.toReal_ofNat, norm_one, one_mul] at hnorm
  have hpos : 0 < (b - a) ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr hab) _
  linarith

end DirichletCurvatureSpace

end Space

end DirichletCurvature
