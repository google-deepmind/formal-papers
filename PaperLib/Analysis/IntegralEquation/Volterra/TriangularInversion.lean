/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Triangular Volterra Inversion and $L^2$ Operator Bounds

This module proves continuous inversion and $L^2(a, b)$ operator norm bounds for scalar triangular
Volterra operators on `MeasureTheory.triangleIcc a b`:

* **Triangular Fubini exchange**: `MeasureTheory.intervalIntegral_triangular_swap` for jointly
  continuous integrands on `triangleIcc c d`.
* **Two-sided continuous Volterra inversion**: mutual inverse formulas between `u ↦ u - V_k u` and
  `w ↦ w + V_l w` (and similarly for upper-triangular operators `V_k^*` and `V_l^*`), where
  `l = MeasureTheory.scalarVolterraResolvent k`.
* **$L^2(a, b)$ operator bounds**: `(1 + M(b - a))` bounds for `I ± V_k` and `I ± V_l^*` in
  `L^2(a, b)`.
* **Non-matching kernels**: `MeasureTheory.exists_not_inverts_volterraLowerIntegral` showing
  that non-matching kernels fail to invert `u ↦ u - V_k u`.

## Main declarations

* `MeasureTheory.intervalIntegral_triangular_swap`.
* `MeasureTheory.eq_add_volterraLowerIntegral_of_eq_sub`,
  `MeasureTheory.eq_sub_volterraLowerIntegral_of_eq_add`,
  `MeasureTheory.eq_add_volterraUpperIntegral_of_eq_sub`,
  `MeasureTheory.eq_sub_volterraUpperIntegral_of_eq_add`.
* `MeasureTheory.integral_sq_sub_volterraLowerIntegral_le`,
  `MeasureTheory.integral_sq_add_volterraLowerIntegral_le`,
  `MeasureTheory.integral_sq_sub_volterraUpperIntegral_le`,
  `MeasureTheory.integral_sq_add_volterraUpperIntegral_le`.
* `MeasureTheory.exists_not_inverts_volterraLowerIntegral`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set intervalIntegral
open scoped Interval Topology

namespace MeasureTheory

/-! ### 1. Triangular Fubini Exchange and Continuous Volterra Inversion -/

section TriangularInversion

private lemma isClosed_triangleIcc' (a b : ℝ) : IsClosed (triangleIcc a b) :=
  (isCompact_triangleIcc a b).isClosed

/-- Triangular Fubini exchange on `triangleIcc c d` (`c ≤ d`) for a jointly continuous kernel
`g : ℝ → ℝ → ℝ`. -/
theorem intervalIntegral_triangular_swap {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry (triangleIcc c d)) :
    (∫ x in c..d, ∫ y in c..x, g x y) = ∫ y in c..d, ∫ x in y..d, g x y := by
  let G : ℝ → ℝ → ℝ := Function.curry ((triangleIcc c d).indicator g.uncurry)
  have hG_int : IntegrableOn G.uncurry (uIoc c d ×ˢ uIoc c d) volume :=
    ((hg.integrableOn_compact (isCompact_triangleIcc c d)).integrable_indicator
      (isClosed_triangleIcc' c d).measurableSet).integrableOn
  have hL : (∫ x in c..d, ∫ y in c..x, g x y) = ∫ x in c..d, ∫ y in c..d, G x y := by
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hcd]
    have hind : ∫ y in Ioc c d, (Ioc c x).indicator (fun y ↦ g x y) y = ∫ y in Ioc c x, g x y := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_comm,
        inter_eq_left.2 (Ioc_subset_Ioc_right hx.2)]
    rw [← hind]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    by_cases hyx : y ≤ x
    · have hmem : (x, y) ∈ triangleIcc c d := mem_triangleIcc.2 ⟨hy.1.le, hyx, hx.2⟩
      simp [G, Set.indicator_of_mem hmem,
        Set.indicator_of_mem (show y ∈ Ioc c x from ⟨hy.1, hyx⟩)]
    · have hnmem : (x, y) ∉ triangleIcc c d := fun h ↦ hyx (mem_triangleIcc.1 h).2.1
      simp [G, Set.indicator_of_notMem hnmem,
        Set.indicator_of_notMem (show y ∉ Ioc c x from fun h ↦ hyx h.2)]
  have hR : (∫ y in c..d, ∫ x in c..d, G x y) = ∫ y in c..d, ∫ x in y..d, g x y := by
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hy.2]
    have hind : ∫ x in Ioc c d, (Ioc y d).indicator (fun x ↦ g x y) x = ∫ x in Ioc y d, g x y := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_comm,
        inter_eq_left.2 (Ioc_subset_Ioc_left hy.1.le)]
    rw [← hind]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [volume.ae_ne y] with x hxy hx
    by_cases hyx : y < x
    · have hmem : (x, y) ∈ triangleIcc c d := mem_triangleIcc.2 ⟨hy.1.le, hyx.le, hx.2⟩
      simp [G, Set.indicator_of_mem hmem,
        Set.indicator_of_mem (show x ∈ Ioc y d from ⟨hyx, hx.2⟩)]
    · have hnmem : (x, y) ∉ triangleIcc c d :=
        fun h ↦ hyx (lt_of_le_of_ne (mem_triangleIcc.1 h).2.1 hxy.symm)
      simp [G, Set.indicator_of_notMem hnmem,
        Set.indicator_of_notMem (show x ∉ Ioc y d from fun h ↦ hyx h.1)]
  exact hL.trans ((intervalIntegral_intervalIntegral_swap hG_int).trans hR)

private lemma symTriangleKernel_eq_of_le' {k : ℝ → ℝ → ℝ} {x y : ℝ} (hyx : y ≤ x) :
    k (max x y) (min x y) = k x y := by
  simp [max_eq_left hyx, min_eq_right hyx]

private lemma continuousOn_symTriangleKernel' {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) :
    ContinuousOn (fun s t ↦ k (max s t) (min s t)).uncurry (Icc a b ×ˢ Icc a b) :=
  hk.comp ((continuous_fst.max continuous_snd).prodMk
    (continuous_fst.min continuous_snd)).continuousOn fun _ hp ↦
    mem_triangleIcc.2 ⟨le_min hp.1.1 hp.2.1, min_le_max, max_le hp.1.2 hp.2.2⟩

private lemma iteratedVolterraKernel_symTriangleKernel (k : ℝ → ℝ → ℝ) (n : ℕ) :
    ∀ s t : ℝ, t ≤ s →
      iteratedVolterraKernel (fun u v ↦ k u v • ContinuousLinearMap.id ℝ ℝ) n s t =
        iteratedVolterraKernel (fun u v ↦ k (max u v) (min u v) • ContinuousLinearMap.id ℝ ℝ)
          n s t := by
  induction n with
  | zero =>
    intro s t hts
    simp [iteratedVolterraKernel_zero, symTriangleKernel_eq_of_le' hts]
  | succ m ih =>
    intro s t hts
    simp only [iteratedVolterraKernel_succ]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hts] at hτ
    simp [symTriangleKernel_eq_of_le' hτ.2, ih τ t hτ.1]

private lemma volterraLowerIntegral_add_comp_eq {A B C : ℝ → ℝ → ℝ} {a b : ℝ}
    (hA : ContinuousOn A.uncurry (triangleIcc a b))
    (hB : ContinuousOn B.uncurry (triangleIcc a b))
    (hC : ContinuousOn C.uncurry (triangleIcc a b))
    (hid : ∀ p ∈ triangleIcc a b, C p.1 p.2 - A p.1 p.2 = ∫ y in p.2..p.1, A p.1 y * B y p.2)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    volterraLowerIntegral A a (fun y ↦ w y + volterraLowerIntegral B a w y) x =
      volterraLowerIntegral C a w x := by
  have hA_sl : ContinuousOn (fun y ↦ A x y) (Icc a x) :=
    hA.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦
      mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩
  have hC_sl : ContinuousOn (fun y ↦ C x y) (Icc a x) :=
    hC.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦
      mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩
  have hw_sub : ContinuousOn w (Icc a x) := hw.mono (Icc_subset_Icc_right hx.2)
  have hBw_cont : ContinuousOn (volterraLowerIntegral B a w) (Icc a x) :=
    (continuousOn_volterraLowerIntegral hB hw).mono (Icc_subset_Icc_right hx.2)
  have h1 : IntervalIntegrable (fun y ↦ A x y * w y) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1 (hA_sl.mul hw_sub)
  have h2 : IntervalIntegrable (fun y ↦ A x y * volterraLowerIntegral B a w y) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1 (hA_sl.mul hBw_cont)
  have hsplit : volterraLowerIntegral A a (fun y ↦ w y + volterraLowerIntegral B a w y) x =
      volterraLowerIntegral A a w x + ∫ y in a..x, A x y * volterraLowerIntegral B a w y := by
    rw [volterraLowerIntegral_apply, volterraLowerIntegral_apply,
      ← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hg : ContinuousOn (Function.uncurry fun y z ↦ A x y * (B y z * w z)) (triangleIcc a x) :=
    (hA.comp (continuousOn_const.prodMk continuousOn_fst) fun _ hp ↦
      mem_triangleIcc.2 ⟨(mem_triangleIcc.1 hp).1.trans (mem_triangleIcc.1 hp).2.1,
        (mem_triangleIcc.1 hp).2.2, hx.2⟩).mul
      ((hB.mono fun _ hp ↦ mem_triangleIcc.2 ⟨(mem_triangleIcc.1 hp).1,
        (mem_triangleIcc.1 hp).2.1, (mem_triangleIcc.1 hp).2.2.trans hx.2⟩).mul
        (hw.comp continuousOn_snd fun _ hp ↦
          ⟨(mem_triangleIcc.1 hp).1,
            (mem_triangleIcc.1 hp).2.1.trans ((mem_triangleIcc.1 hp).2.2.trans hx.2)⟩))
  have hcomp : (∫ y in a..x, A x y * volterraLowerIntegral B a w y) =
      ∫ z in a..x, (C x z - A x z) * w z := by
    have hinner : (∫ y in a..x, A x y * volterraLowerIntegral B a w y) =
        ∫ y in a..x, ∫ z in a..y, A x y * (B y z * w z) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [volterraLowerIntegral_apply, ← intervalIntegral.integral_const_mul]
    rw [hinner, intervalIntegral_triangular_swap hx.1 hg]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hx.1] at hz
    rw [intervalIntegral.integral_congr (fun y _ ↦ (mul_assoc (A x y) (B y z) (w z)).symm),
      intervalIntegral.integral_mul_const, ← hid (x, z) (mem_triangleIcc.2 ⟨hz.1, hz.2, hx.2⟩)]
  have h3 : IntervalIntegrable (fun z ↦ (C x z - A x z) * w z) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1 ((hC_sl.sub hA_sl).mul hw_sub)
  rw [hsplit, hcomp, volterraLowerIntegral_apply, volterraLowerIntegral_apply,
    ← intervalIntegral.integral_add h1 h3]
  exact intervalIntegral.integral_congr fun z _ ↦ by ring

private lemma volterraUpperIntegral_add_comp_eq {A B C : ℝ → ℝ → ℝ} {a b : ℝ}
    (hA : ContinuousOn A.uncurry (triangleIcc a b))
    (hB : ContinuousOn B.uncurry (triangleIcc a b))
    (hC : ContinuousOn C.uncurry (triangleIcc a b))
    (hid : ∀ p ∈ triangleIcc a b, C p.1 p.2 - A p.1 p.2 = ∫ y in p.2..p.1, B p.1 y * A y p.2)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    volterraUpperIntegral A b (fun y ↦ u y + volterraUpperIntegral B b u y) x =
      volterraUpperIntegral C b u x := by
  have hA_sl : ContinuousOn (fun y ↦ A y x) (Icc x b) :=
    hA.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦
      mem_triangleIcc.2 ⟨hx.1, hy.1, hy.2⟩
  have hC_sl : ContinuousOn (fun y ↦ C y x) (Icc x b) :=
    hC.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦
      mem_triangleIcc.2 ⟨hx.1, hy.1, hy.2⟩
  have hu_sub : ContinuousOn u (Icc x b) := hu.mono (Icc_subset_Icc_left hx.1)
  have hBu_cont : ContinuousOn (volterraUpperIntegral B b u) (Icc x b) :=
    (continuousOn_volterraUpperIntegral hB hu).mono (Icc_subset_Icc_left hx.1)
  have h1 : IntervalIntegrable (fun y ↦ A y x * u y) volume x b :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.2 (hA_sl.mul hu_sub)
  have h2 : IntervalIntegrable (fun y ↦ A y x * volterraUpperIntegral B b u y) volume x b :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.2 (hA_sl.mul hBu_cont)
  have hsplit : volterraUpperIntegral A b (fun y ↦ u y + volterraUpperIntegral B b u y) x =
      volterraUpperIntegral A b u x + ∫ y in x..b, A y x * volterraUpperIntegral B b u y := by
    rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply,
      ← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hg : ContinuousOn (Function.uncurry fun z y ↦ B z y * (A y x * u z)) (triangleIcc x b) :=
    (hB.mono fun _ hp ↦ mem_triangleIcc.2 ⟨hx.1.trans (mem_triangleIcc.1 hp).1,
      (mem_triangleIcc.1 hp).2.1, (mem_triangleIcc.1 hp).2.2⟩).mul
      ((hA.comp (continuousOn_snd.prodMk continuousOn_const) fun _ hp ↦
        mem_triangleIcc.2 ⟨hx.1, (mem_triangleIcc.1 hp).1,
          (mem_triangleIcc.1 hp).2.1.trans (mem_triangleIcc.1 hp).2.2⟩).mul
        (hu.comp continuousOn_fst fun _ hp ↦
          ⟨hx.1.trans ((mem_triangleIcc.1 hp).1.trans (mem_triangleIcc.1 hp).2.1),
            (mem_triangleIcc.1 hp).2.2⟩))
  have hcomp : (∫ y in x..b, A y x * volterraUpperIntegral B b u y) =
      ∫ z in x..b, (C z x - A z x) * u z := by
    have hinner : (∫ y in x..b, A y x * volterraUpperIntegral B b u y) =
        ∫ y in x..b, ∫ z in y..b, B z y * (A y x * u z) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [volterraUpperIntegral_apply, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun z _ ↦ by ring
    rw [hinner, ← intervalIntegral_triangular_swap hx.2 hg]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hx.2] at hz
    rw [intervalIntegral.integral_congr (fun y _ ↦ (mul_assoc (B z y) (A y x) (u z)).symm),
      intervalIntegral.integral_mul_const, ← hid (z, x) (mem_triangleIcc.2 ⟨hx.1, hz.1, hz.2⟩)]
  have h3 : IntervalIntegrable (fun z ↦ (C z x - A z x) * u z) volume x b :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.2 ((hC_sl.sub hA_sl).mul hu_sub)
  rw [hsplit, hcomp, volterraUpperIntegral_apply, volterraUpperIntegral_apply,
    ← intervalIntegral.integral_add h1 h3]
  exact intervalIntegral.integral_congr fun z _ ↦ by ring

/-- Continuous Volterra lower-triangular inversion (forward):
if `w = u - volterraLowerIntegral k a u` on `[a, b]`, then
`u = w + volterraLowerIntegral (scalarVolterraResolvent k) a w` on `[a, b]`. -/
theorem eq_add_volterraLowerIntegral_of_eq_sub {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b))
    (heq : ∀ x ∈ Icc a b, w x = u x - volterraLowerIntegral k a u x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    u x = w x + volterraLowerIntegral (scalarVolterraResolvent k) a w x := by
  let K := fun s t ↦ (fun u v ↦ k (max u v) (min u v)) s t • ContinuousLinearMap.id ℝ ℝ
  have hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b) :=
    (continuousOn_symTriangleKernel' hk).smul continuousOn_const
  have hw : ContinuousOn w (Icc a b) :=
    (hu.sub (continuousOn_volterraLowerIntegral hk hu)).congr fun t ht ↦ heq t ht
  have hsol : IsVolterraSecondKindSolutionOn K a b w u := by
    refine ⟨hu, fun t ht ↦ ?_⟩
    rw [heq t ht, volterraOp_apply, volterraLowerIntegral_apply]
    congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le ht.1] at hy
    simp [K, symTriangleKernel_eq_of_le' hy.2]
  have hid := hsol.eq_add_integral_volterraResolventKernel hK hw hx
  rw [hid, volterraLowerIntegral_apply]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.1] at hy
  have hres : scalarVolterraResolvent k x y =
      volterraResolventKernel K x y 1 := by
    simp only [scalarVolterraResolvent_apply, volterraResolventKernel_apply]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simpa [K] using iteratedVolterraKernel_symTriangleKernel k n x y hy.2
  rw [hres]
  simpa [mul_comm] using map_smul (volterraResolventKernel K x y) (w y) (1 : ℝ)

/-- Continuous Volterra lower-triangular inversion (converse):
if `u = w + volterraLowerIntegral (scalarVolterraResolvent k) a w` on `[a, b]`, then
`w = u - volterraLowerIntegral k a u` on `[a, b]`. -/
theorem eq_sub_volterraLowerIntegral_of_eq_add {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {u w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b))
    (heq : ∀ x ∈ Icc a b, u x = w x + volterraLowerIntegral (scalarVolterraResolvent k) a w x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    w x = u x - volterraLowerIntegral k a u x := by
  let l := scalarVolterraResolvent k
  have hl := continuousOn_scalarVolterraResolvent hk
  have hu_congr : volterraLowerIntegral k a u x =
      volterraLowerIntegral k a (fun y ↦ w y + volterraLowerIntegral l a w y) x := by
    rw [volterraLowerIntegral_apply, volterraLowerIntegral_apply]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    rw [heq y ⟨hy.1, hy.2.trans hx.2⟩]
  rw [hu_congr, volterraLowerIntegral_add_comp_eq hk hl hl
    (fun p hp ↦ scalarVolterraResolvent_sub_eq_right hk hp) hw hx, heq x hx]
  ring

/-- Continuous Volterra upper-triangular inversion (forward):
if `w = u - volterraUpperIntegral k b u` on `[a, b]`, then
`u = w + volterraUpperIntegral (scalarVolterraResolvent k) b w` on `[a, b]`. -/
theorem eq_add_volterraUpperIntegral_of_eq_sub {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b))
    (heq : ∀ x ∈ Icc a b, w x = u x - volterraUpperIntegral k b u x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    u x = w x + volterraUpperIntegral (scalarVolterraResolvent k) b w x := by
  let l := scalarVolterraResolvent k
  have hl := continuousOn_scalarVolterraResolvent hk
  have hkn : ContinuousOn (Function.uncurry fun s t ↦ -k s t) (triangleIcc a b) := hk.neg
  have hw_congr : volterraUpperIntegral l b w x =
      volterraUpperIntegral l b
        (fun y ↦ u y + volterraUpperIntegral (fun s t ↦ -k s t) b u y) x := by
    rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2] at hy
    have hneg : volterraUpperIntegral (fun s t ↦ -k s t) b u y =
        -volterraUpperIntegral k b u y := by
      rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply,
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq y ⟨hx.1.trans hy.1, hy.2⟩, hneg, ← sub_eq_add_neg]
  have hid : ∀ p ∈ triangleIcc a b,
      k p.1 p.2 - l p.1 p.2 = ∫ y in p.2..p.1, (-k p.1 y) * l y p.2 := fun p hp ↦ by
    have h1 := scalarVolterraResolvent_sub_eq_right hk hp
    have h2 : (∫ y in p.2..p.1, -k p.1 y * l y p.2) = -∫ y in p.2..p.1, k p.1 y * l y p.2 := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith [h1, h2]
  rw [hw_congr, volterraUpperIntegral_add_comp_eq hl hkn hk hid hu hx, heq x hx]
  ring

/-- Continuous Volterra upper-triangular inversion (converse):
if `u = w + volterraUpperIntegral (scalarVolterraResolvent k) b w` on `[a, b]`, then
`w = u - volterraUpperIntegral k b u` on `[a, b]`. -/
theorem eq_sub_volterraUpperIntegral_of_eq_add {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {u w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b))
    (heq : ∀ x ∈ Icc a b, u x = w x + volterraUpperIntegral (scalarVolterraResolvent k) b w x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    w x = u x - volterraUpperIntegral k b u x := by
  let l := scalarVolterraResolvent k
  have hl := continuousOn_scalarVolterraResolvent hk
  have hu_congr : volterraUpperIntegral k b u x =
      volterraUpperIntegral k b (fun y ↦ w y + volterraUpperIntegral l b w y) x := by
    rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2] at hy
    rw [heq y ⟨hx.1.trans hy.1, hy.2⟩]
  rw [hu_congr, volterraUpperIntegral_add_comp_eq hk hl hl
    (fun p hp ↦ scalarVolterraResolvent_sub_eq_left hk hp) hw hx, heq x hx]
  ring

end TriangularInversion

/-! ### 2. $L^2(a, b)$ Operator Norm Bounds -/

section L2OperatorBounds

private lemma integrableOn_Icc_of_memLp_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    IntegrableOn u (Icc a b) volume := by
  have h1 : IntegrableOn u (Ioo a b) volume := hu.integrable one_le_two
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma integrableOn_mul_continuousOn_Icc' {a b : ℝ} {u g : ℝ → ℝ}
    (hu : IntegrableOn u (Icc a b) volume) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun y ↦ g y * u y) (Icc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact hu.bdd_mul (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

private lemma intervalIntegrable_of_integrableOn_Icc' {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable f volume c d :=
  intervalIntegrable_iff.2 (hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hd)))

private lemma abs_intervalIntegral_le_setIntegral' {c d : ℝ} {f : ℝ → ℝ} {C : ℝ}
    {g : ℝ → ℝ} (hg : IntegrableOn g (uIoc c d) volume)
    (hbound : ∀ y ∈ uIoc c d, |f y| ≤ C * g y) :
    |∫ y in c..d, f y| ≤ C * ∫ y in uIoc c d, g y := by
  have h1 := intervalIntegral.norm_integral_le_abs_integral_norm
    (μ := volume) (a := c) (b := d) (f := f)
  rw [Real.norm_eq_abs] at h1
  have h2 : |∫ y in c..d, ‖f y‖| = ∫ y in uIoc c d, |f y| := by
    rcases le_total c d with hle | hle
    · rw [intervalIntegral.integral_of_le hle, uIoc_of_le hle,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
      simp only [Real.norm_eq_abs]
    · rw [intervalIntegral.integral_of_ge hle, uIoc_of_ge hle, abs_neg,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
      simp only [Real.norm_eq_abs]
  have h3 : ∫ y in uIoc c d, |f y| ≤ ∫ y in uIoc c d, C * g y :=
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hg.const_mul C)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hbound))
  rw [integral_const_mul] at h3
  exact h1.trans (h2 ▸ h3)

private lemma sq_integral_abs_le_length_mul_integral_sq {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    (∫ y in a..b, |u y|) ^ 2 ≤ (b - a) * ∫ y in a..b, u y ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let L : ℝ := b - a
  let J : ℝ := ∫ y in a..b, |u y|
  let I : ℝ := ∫ y in a..b, u y ^ 2
  have hL : 0 < L := sub_pos.2 hlt
  have hu2_int : IntervalIntegrable (fun y ↦ u y ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact MeasureTheory.MemLp.integrable_sq hu
  let t : ℝ := J / L
  have h1 : IntervalIntegrable (fun y ↦ 2 * t * |u y|) volume a b :=
    intervalIntegrable_of_integrableOn_Icc'
      ((integrableOn_Icc_of_memLp_Ioo hu).abs.const_mul (2 * t))
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ t ^ 2) volume a b := intervalIntegrable_const
  have hnonneg : 0 ≤ ∫ y in a..b, (|u y| - t) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hcongr : (∫ y in a..b, (|u y| - t) ^ 2) =
      ∫ y in a..b, (u y ^ 2 - 2 * t * |u y| + t ^ 2) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [sub_sq, sq_abs]
      ring
  have hexp : (∫ y in a..b, (|u y| - t) ^ 2) = I - 2 * t * J + L * t ^ 2 := by
    rw [hcongr, intervalIntegral.integral_add (hu2_int.sub h1) h2,
      intervalIntegral.integral_sub hu2_int h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hexp] at hnonneg
  have hLt : L * t = J := mul_div_cancel₀ J hL.ne'
  have halg : L * (I - 2 * t * J + L * t ^ 2) = L * I - J ^ 2 := by
    calc L * (I - 2 * t * J + L * t ^ 2)
        = L * I - 2 * (L * t) * J + (L * t) ^ 2 := by ring
      _ = L * I - J ^ 2 := by rw [hLt]; ring
  exact sub_nonneg.1 (halg ▸ mul_nonneg hL.le hnonneg)

private lemma integral_sq_add_smul_le_of_bound {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {u V : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hV_cont : ContinuousOn V (Icc a b))
    (hV_bound : ∀ x ∈ Icc a b, |V x| ≤ M * ∫ y in a..b, |u y|)
    (σ : ℝ) (hσ : |σ| = 1) :
    ∫ x in a..b, (u x + σ * V x) ^ 2 ≤ (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2 := by
  let J : ℝ := ∫ y in a..b, |u y|
  let I₂ : ℝ := ∫ x in a..b, u x ^ 2
  have hCS : J ^ 2 ≤ (b - a) * I₂ := sq_integral_abs_le_length_mul_integral_sq hab hu
  have hu_icc := integrableOn_Icc_of_memLp_Ioo hu
  have hu_abs_icc : IntegrableOn (fun y ↦ |u y|) (Icc a b) volume := hu_icc.abs
  have hu2_int : IntervalIntegrable (fun x ↦ u x ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact MeasureTheory.MemLp.integrable_sq hu
  have huV_int : IntervalIntegrable (fun x ↦ 2 * σ * (u x * V x)) volume a b :=
    intervalIntegrable_of_integrableOn_Icc' (((integrableOn_mul_continuousOn_Icc' hu_icc
      hV_cont).const_mul (2 * σ)).congr (Eventually.of_forall fun _ ↦ by ring))
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hV2_int : IntervalIntegrable (fun x ↦ σ ^ 2 * V x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab
      (continuousOn_const.mul (hV_cont.pow 2))
  have hexp : ∫ x in a..b, (u x + σ * V x) ^ 2 =
      I₂ + 2 * σ * (∫ x in a..b, u x * V x) + ∫ x in a..b, V x ^ 2 := by
    have hcongr : (∫ x in a..b, (u x + σ * V x) ^ 2) =
        ∫ x in a..b, (u x ^ 2 + 2 * σ * (u x * V x) + σ ^ 2 * V x ^ 2) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hsq1 : σ ^ 2 = 1 := by rw [← sq_abs σ, hσ, one_pow]
    rw [hcongr, intervalIntegral.integral_add (hu2_int.add huV_int) hV2_int,
      intervalIntegral.integral_add hu2_int huV_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hsq1, one_mul]
  have hcross : 2 * σ * (∫ x in a..b, u x * V x) ≤ 2 * (M * (b - a)) * I₂ := by
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
    have hsub : uIoc a b ⊆ Icc a b := uIoc_of_le hab ▸ Ioc_subset_Icc_self
    have h_abs : |2 * σ * (∫ x in a..b, u x * V x)| ≤ 2 * M * J ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, hσ, mul_one]
      have hle := abs_intervalIntegral_le_setIntegral' (c := a) (d := b)
        (f := fun x ↦ u x * V x) (C := M * J) (hu_abs_icc.mono_set hsub) fun x hx ↦ by
          rw [abs_mul, mul_comm (M * J) |u x|]
          exact mul_le_mul_of_nonneg_left (hV_bound x (hsub hx)) (abs_nonneg _)
      have hJeq : ∫ x in uIoc a b, |u x| = J := by
        rw [uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
      rw [hJeq] at hle
      calc 2 * |∫ x in a..b, u x * V x| ≤ 2 * ((M * J) * J) :=
            mul_le_mul_of_nonneg_left hle two_pos.le
        _ = 2 * M * J ^ 2 := by ring
    calc 2 * σ * (∫ x in a..b, u x * V x)
        ≤ |2 * σ * (∫ x in a..b, u x * V x)| := le_abs_self _
      _ ≤ 2 * M * J ^ 2 := h_abs
      _ ≤ 2 * M * ((b - a) * I₂) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = 2 * (M * (b - a)) * I₂ := by ring
  have hdiag : ∫ x in a..b, V x ^ 2 ≤ (M * (b - a)) ^ 2 * I₂ := by
    have hV2 : ∫ x in a..b, V x ^ 2 ≤ ∫ x in a..b, (M * J) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab (hV_cont.pow 2))
        intervalIntegrable_const fun x hx ↦ ?_
      rw [← sq_abs (V x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hV_bound x hx) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hV2
    calc ∫ x in a..b, V x ^ 2 ≤ (b - a) * (M * J) ^ 2 := hV2
      _ = (b - a) * M ^ 2 * J ^ 2 := by ring
      _ ≤ (b - a) * M ^ 2 * ((b - a) * I₂) :=
          mul_le_mul_of_nonneg_left hCS (mul_nonneg (sub_nonneg.2 hab) (sq_nonneg M))
      _ = (M * (b - a)) ^ 2 * I₂ := by ring
  linarith [hexp, hcross, hdiag, show I₂ + 2 * (M * (b - a)) * I₂ + (M * (b - a)) ^ 2 * I₂ =
    (1 + M * (b - a)) ^ 2 * I₂ by ring]

private lemma abs_volterraLowerIntegral_le {k : ℝ → ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : ∀ p ∈ triangleIcc a b, |k p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Icc a b) volume) {x : ℝ} (hx : x ∈ Icc a b) :
    |volterraLowerIntegral k a u x| ≤ M * ∫ y in a..b, |u y| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (a, a) (mem_triangleIcc.2 ⟨le_rfl, le_rfl, hab⟩))
  have hu_abs : IntegrableOn (fun y ↦ |u y|) (Icc a b) volume := hu.abs
  have hsub : uIoc a x ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.2 hab) hx)
  rw [volterraLowerIntegral_apply]
  have hle := abs_intervalIntegral_le_setIntegral' (c := a) (d := x)
    (f := fun y ↦ k x y * u y) (C := M) (hu_abs.mono_set hsub) fun y hy ↦ by
      rw [uIoc_of_le hx.1] at hy
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hM (x, y) (mem_triangleIcc.2 ⟨hy.1.le, hy.2, hx.2⟩)) (abs_nonneg _)
  have hmono : ∫ y in uIoc a x, |u y| ≤ ∫ y in a..b, |u y| := by
    rw [uIoc_of_le hx.1, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set (hu_abs.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hy ↦ Ioc_subset_Ioc_right hx.2 hy)
  exact hle.trans (mul_le_mul_of_nonneg_left hmono hM0)

private lemma abs_volterraUpperIntegral_le {l : ℝ → ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : ∀ p ∈ triangleIcc a b, |l p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Icc a b) volume) {x : ℝ} (hx : x ∈ Icc a b) :
    |volterraUpperIntegral l b u x| ≤ M * ∫ y in a..b, |u y| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (a, a) (mem_triangleIcc.2 ⟨le_rfl, le_rfl, hab⟩))
  have hu_abs : IntegrableOn (fun y ↦ |u y|) (Icc a b) volume := hu.abs
  have hsub : uIoc x b ⊆ Icc a b :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hx (right_mem_Icc.2 hab))
  rw [volterraUpperIntegral_apply]
  have hle := abs_intervalIntegral_le_setIntegral' (c := x) (d := b)
    (f := fun y ↦ l y x * u y) (C := M) (hu_abs.mono_set hsub) fun y hy ↦ by
      rw [uIoc_of_le hx.2] at hy
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hM (y, x) (mem_triangleIcc.2 ⟨hx.1, hy.1.le, hy.2⟩)) (abs_nonneg _)
  have hmono : ∫ y in uIoc x b, |u y| ≤ ∫ y in a..b, |u y| := by
    rw [uIoc_of_le hx.2, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set (hu_abs.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hy ↦ Ioc_subset_Ioc_left hx.1 hy)
  exact hle.trans (mul_le_mul_of_nonneg_left hmono hM0)

/-- $L^2(a, b)$ operator bound for `u - volterraLowerIntegral k a u`:
`∫ x in a..b, (u x - V_k u x) ^ 2 ≤ (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2`. -/
theorem integral_sq_sub_volterraLowerIntegral_le {k : ℝ → ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hk : ContinuousOn k.uncurry (triangleIcc a b))
    (hM : ∀ p ∈ triangleIcc a b, |k p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    ∫ x in a..b, (u x - volterraLowerIntegral k a u x) ^ 2 ≤
      (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (a, a) (mem_triangleIcc.2 ⟨le_rfl, le_rfl, hab⟩))
  have hu_icc := integrableOn_Icc_of_memLp_Ioo hu
  simpa [sub_eq_add_neg] using integral_sq_add_smul_le_of_bound hab hM0 hu
    (continuousOn_volterraLowerIntegral_of_integrableOn hk hu_icc)
    (fun _ hx ↦ abs_volterraLowerIntegral_le hab hM hu_icc hx) (-1) (by norm_num)

/-- $L^2(a, b)$ operator bound for `u + volterraLowerIntegral k a u`:
`∫ x in a..b, (u x + V_k u x) ^ 2 ≤ (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2`. -/
theorem integral_sq_add_volterraLowerIntegral_le {k : ℝ → ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hk : ContinuousOn k.uncurry (triangleIcc a b))
    (hM : ∀ p ∈ triangleIcc a b, |k p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    ∫ x in a..b, (u x + volterraLowerIntegral k a u x) ^ 2 ≤
      (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (a, a) (mem_triangleIcc.2 ⟨le_rfl, le_rfl, hab⟩))
  have hu_icc := integrableOn_Icc_of_memLp_Ioo hu
  simpa using integral_sq_add_smul_le_of_bound hab hM0 hu
    (continuousOn_volterraLowerIntegral_of_integrableOn hk hu_icc)
    (fun _ hx ↦ abs_volterraLowerIntegral_le hab hM hu_icc hx) 1 (by norm_num)

/-- $L^2(a, b)$ operator bound for `u - volterraUpperIntegral l b u`:
`∫ x in a..b, (u x - V_l^* u x) ^ 2 ≤ (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2`. -/
theorem integral_sq_sub_volterraUpperIntegral_le {l : ℝ → ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hl : ContinuousOn l.uncurry (triangleIcc a b))
    (hM : ∀ p ∈ triangleIcc a b, |l p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    ∫ x in a..b, (u x - volterraUpperIntegral l b u x) ^ 2 ≤
      (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (a, a) (mem_triangleIcc.2 ⟨le_rfl, le_rfl, hab⟩))
  have hu_icc := integrableOn_Icc_of_memLp_Ioo hu
  simpa [sub_eq_add_neg] using integral_sq_add_smul_le_of_bound hab hM0 hu
    (continuousOn_volterraUpperIntegral_of_integrableOn hl hu_icc)
    (fun _ hx ↦ abs_volterraUpperIntegral_le hab hM hu_icc hx) (-1) (by norm_num)

/-- $L^2(a, b)$ operator bound for `u + volterraUpperIntegral l b u`:
`∫ x in a..b, (u x + V_l^* u x) ^ 2 ≤ (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2`. -/
theorem integral_sq_add_volterraUpperIntegral_le {l : ℝ → ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hl : ContinuousOn l.uncurry (triangleIcc a b))
    (hM : ∀ p ∈ triangleIcc a b, |l p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    ∫ x in a..b, (u x + volterraUpperIntegral l b u x) ^ 2 ≤
      (1 + M * (b - a)) ^ 2 * ∫ x in a..b, u x ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (a, a) (mem_triangleIcc.2 ⟨le_rfl, le_rfl, hab⟩))
  have hu_icc := integrableOn_Icc_of_memLp_Ioo hu
  simpa using integral_sq_add_smul_le_of_bound hab hM0 hu
    (continuousOn_volterraUpperIntegral_of_integrableOn hl hu_icc)
    (fun _ hx ↦ abs_volterraUpperIntegral_le hab hM hu_icc hx) 1 (by norm_num)

end L2OperatorBounds

/-! ### 3. Non-Matching Kernels -/

section NonMatchingKernels

/-- For any `a < b`, the map `w ↦ w + volterraLowerIntegral (scalarVolterraResolvent l) a w`
fails to invert `u ↦ u - volterraLowerIntegral k a u` when the kernel `l` does not match `k`. -/
theorem exists_not_inverts_volterraLowerIntegral {a b : ℝ} (hab : a < b) :
    ∃ (k l : ℝ → ℝ → ℝ) (u w : ℝ → ℝ),
      ContinuousOn k.uncurry (triangleIcc a b) ∧
      ContinuousOn l.uncurry (triangleIcc a b) ∧
      ContinuousOn u (Icc a b) ∧
      ContinuousOn w (Icc a b) ∧
      (∀ x ∈ Icc a b, w x = u x - volterraLowerIntegral k a u x) ∧
      ∃ x ∈ Icc a b, u x ≠ w x + volterraLowerIntegral (scalarVolterraResolvent l) a w x := by
  let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let l : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u : ℝ → ℝ := fun _ ↦ 1
  let w : ℝ → ℝ := fun x ↦ 1 - (x - a)
  refine ⟨k, l, u, w, continuousOn_const, continuousOn_const, continuousOn_const, ?_, ?_, ?_⟩
  · exact (continuous_const.sub (continuous_id.sub continuous_const)).continuousOn
  · intro x _
    simp [k, u, w, volterraLowerIntegral_apply]
  · refine ⟨b, right_mem_Icc.2 hab.le, ?_⟩
    have h0 : volterraLowerIntegral (scalarVolterraResolvent l) a w b = 0 := by
      rw [volterraLowerIntegral_apply]
      have hfun : (fun y ↦ scalarVolterraResolvent l b y * w y) = fun _ ↦ 0 := by
        ext y
        change scalarVolterraResolvent (fun _ _ ↦ 0) b y * w y = 0
        rw [scalarVolterraResolvent_const]; ring
      rw [hfun, intervalIntegral.integral_zero]
    rw [h0, add_zero]
    change (1 : ℝ) ≠ 1 - (b - a)
    linarith

end NonMatchingKernels

end MeasureTheory

end
