/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Triangular Domains, Scalar Volterra Resolvents, and Operator Continuity

This module develops the basic theory of scalar triangular Volterra kernels and integral operators
on the closed simplex `MeasureTheory.triangleIcc a b = {(x, y) | a ≤ y ∧ y ≤ x ∧ x ≤ b}`:

* **Triangular domain**: `MeasureTheory.triangleIcc`, convexity, compactness, and `UniqueDiffOn`
  for `a < b`.
* **Scalar Volterra resolvent and triangular operators**: `MeasureTheory.scalarVolterraResolvent`,
  `MeasureTheory.volterraLowerIntegral`, and `MeasureTheory.volterraUpperIntegral`, with
  continuity, two-sided resolvent equations, and exponential kernel bounds assuming continuity
  only on `triangleIcc a b`, together with continuous mapping properties for integrable and
  continuous inputs and the exact constant-kernel formula
  `MeasureTheory.scalarVolterraResolvent_const`.

## Main declarations

* `MeasureTheory.triangleIcc`, `MeasureTheory.triangleIcc_def`, `MeasureTheory.mem_triangleIcc`,
  `MeasureTheory.triangleIcc_eq_empty_of_lt`, `MeasureTheory.triangleIcc_self`,
  `MeasureTheory.triangleIcc_mono`, `MeasureTheory.triangleIcc_subset_prod`,
  `MeasureTheory.diagonal_mem_triangleIcc`, `MeasureTheory.fst_mem_Icc_of_mem_triangleIcc`,
  `MeasureTheory.snd_mem_Icc_of_mem_triangleIcc`,
  `MeasureTheory.snd_mem_Icc_left_of_mem_triangleIcc`, `MeasureTheory.convex_triangleIcc`,
  `MeasureTheory.isClosed_triangleIcc`, `MeasureTheory.isCompact_triangleIcc`,
  `MeasureTheory.measurableSet_triangleIcc`, `MeasureTheory.uniqueDiffOn_triangleIcc`.
* `MeasureTheory.scalarVolterraResolvent`, `MeasureTheory.scalarVolterraResolvent_def`,
  `MeasureTheory.scalarVolterraResolvent_apply`, `MeasureTheory.volterraLowerIntegral`,
  `MeasureTheory.volterraLowerIntegral_def`, `MeasureTheory.volterraLowerIntegral_apply`,
  `MeasureTheory.volterraUpperIntegral`, `MeasureTheory.volterraUpperIntegral_def`,
  `MeasureTheory.volterraUpperIntegral_apply`.
* `MeasureTheory.continuousOn_scalarVolterraResolvent`,
  `MeasureTheory.scalarVolterraResolvent_sub_eq_left`,
  `MeasureTheory.scalarVolterraResolvent_sub_eq_right`,
  `MeasureTheory.abs_scalarVolterraResolvent_le`,
  `MeasureTheory.continuousOn_volterraLowerIntegral_of_integrableOn`,
  `MeasureTheory.continuousOn_volterraLowerIntegral`,
  `MeasureTheory.continuousOn_volterraUpperIntegral_of_integrableOn`,
  `MeasureTheory.continuousOn_volterraUpperIntegral`,
  `MeasureTheory.scalarVolterraResolvent_const`.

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

/-! ### 1. Triangular Domain -/

section TriangularDomain

/-- The closed triangular domain `{(x, y) : a ≤ y ≤ x ≤ b}` in `ℝ × ℝ`. -/
@[expose] def triangleIcc (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}

/-- Definitional expansion of `MeasureTheory.triangleIcc`. -/
theorem triangleIcc_def (a b : ℝ) :
    triangleIcc a b = {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b} := by rfl

/-- Membership characterization for `MeasureTheory.triangleIcc`. -/
@[simp, grind =]
theorem mem_triangleIcc {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ triangleIcc a b ↔ a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b := by
  rw [triangleIcc_def]; rfl

/-- When `b < a`, `triangleIcc a b` is empty. -/
theorem triangleIcc_eq_empty_of_lt {a b : ℝ} (hba : b < a) :
    triangleIcc a b = ∅ := by
  ext p
  simp only [mem_triangleIcc, mem_empty_iff_false, iff_false, not_and]
  intro has hst htb
  linarith

/-- On a singleton interval `[a, a]`, `triangleIcc a a = {(a, a)}`. -/
theorem triangleIcc_self (a : ℝ) :
    triangleIcc a a = {(a, a)} := by
  ext ⟨t, s⟩
  simp only [mem_triangleIcc, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨has, hst, hta⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- Monotonicity of `triangleIcc a b` under widening `[a₁, b₁] ⊆ [a₂, b₂]`. -/
theorem triangleIcc_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    triangleIcc a₁ b₁ ⊆ triangleIcc a₂ b₂ :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨ha.trans h1, h2, h3.trans hb⟩

/-- `triangleIcc a b` is contained in the square `[a, b] × [a, b]`. -/
theorem triangleIcc_subset_prod (a b : ℝ) : triangleIcc a b ⊆ Icc a b ×ˢ Icc a b := by
  rintro ⟨x, y⟩ hxy
  rw [mem_triangleIcc] at hxy
  exact ⟨⟨hxy.1.trans hxy.2.1, hxy.2.2⟩, ⟨hxy.1, hxy.2.1.trans hxy.2.2⟩⟩

/-- Every `(t, t)` with `t ∈ Icc a b` belongs to `triangleIcc a b`. -/
theorem diagonal_mem_triangleIcc {a b t : ℝ} (ht : t ∈ Icc a b) :
    (t, t) ∈ triangleIcc a b :=
  ⟨ht.1, le_rfl, ht.2⟩

/-- First-coordinate interval membership for points in `triangleIcc a b`. -/
theorem fst_mem_Icc_of_mem_triangleIcc {a b t s : ℝ}
    (h : (t, s) ∈ triangleIcc a b) : t ∈ Icc a b :=
  (triangleIcc_subset_prod a b h).1

/-- Second-coordinate interval membership for points in `triangleIcc a b`. -/
theorem snd_mem_Icc_of_mem_triangleIcc {a b t s : ℝ}
    (h : (t, s) ∈ triangleIcc a b) : s ∈ Icc a b :=
  (triangleIcc_subset_prod a b h).2

/-- Slice interval membership `s ∈ Icc a t` for `(t, s) ∈ triangleIcc a b`. -/
theorem snd_mem_Icc_left_of_mem_triangleIcc {a b t s : ℝ}
    (h : (t, s) ∈ triangleIcc a b) : s ∈ Icc a t :=
  ⟨h.1, h.2.1⟩

/-- `triangleIcc a b` is convex in `ℝ × ℝ`. -/
theorem convex_triangleIcc (a b : ℝ) : Convex ℝ (triangleIcc a b) := by
  intro p hp q hq r s hr hs hrs
  rw [mem_triangleIcc] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · have ha : a = r * a + s * a := by linear_combination -a * hrs
    nlinarith [mul_le_mul_of_nonneg_left hp.1 hr, mul_le_mul_of_nonneg_left hq.1 hs]
  · nlinarith [hp.2.1, hq.2.1]
  · have hb : b = r * b + s * b := by linear_combination -b * hrs
    nlinarith [mul_le_mul_of_nonneg_left hp.2.2 hr, mul_le_mul_of_nonneg_left hq.2.2 hs]

/-- `triangleIcc a b` is closed in `ℝ × ℝ`. -/
theorem isClosed_triangleIcc (a b : ℝ) : IsClosed (triangleIcc a b) := by
  have heq : triangleIcc a b =
      {p : ℝ × ℝ | a ≤ p.2} ∩ ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ b}) := by
    ext p; simp [mem_triangleIcc]
  rw [heq]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

/-- `triangleIcc a b` is compact in `ℝ × ℝ`. -/
theorem isCompact_triangleIcc (a b : ℝ) : IsCompact (triangleIcc a b) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_triangleIcc a b) (triangleIcc_subset_prod a b)

/-- `triangleIcc a b` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_triangleIcc (a b : ℝ) : MeasurableSet (triangleIcc a b) :=
  (isClosed_triangleIcc a b).measurableSet

/-- For `a < b`, `triangleIcc a b` has the unique differentiability property. -/
theorem uniqueDiffOn_triangleIcc {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (triangleIcc a b) := by
  let U : Set (ℝ × ℝ) := {p | a < p.2 ∧ p.2 < p.1 ∧ p.1 < b}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
  have hUsub : U ⊆ triangleIcc a b := fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hp0 : ((a + 3 * b) / 4, (3 * a + b) / 4) ∈ U := ⟨by linarith, by linarith, by linarith⟩
  exact uniqueDiffOn_convex (convex_triangleIcc a b) ⟨_, interior_maximal hUsub hUopen hp0⟩

end TriangularDomain

/-! ### 2. Scalar Volterra Resolvent and Triangular Integral Operators -/

section ScalarResolventAndOperators

/-- The scalar Volterra resolvent kernel associated with a scalar kernel `k : ℝ → ℝ → ℝ`,
defined by applying `MeasureTheory.volterraResolventKernel` of `(s, t) ↦ k s t • id` to `1`. -/
def scalarVolterraResolvent (k : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  volterraResolventKernel (fun s t ↦ k s t • ContinuousLinearMap.id ℝ ℝ) x y 1

/-- Function-level definitional equation for `MeasureTheory.scalarVolterraResolvent`. -/
theorem scalarVolterraResolvent_def (k : ℝ → ℝ → ℝ) :
    scalarVolterraResolvent k =
      fun x y ↦
        volterraResolventKernel (fun s t ↦ k s t • ContinuousLinearMap.id ℝ ℝ) x y 1 := by
  rfl

/-- Pointwise evaluation equation for `MeasureTheory.scalarVolterraResolvent`. -/
@[simp, grind =]
theorem scalarVolterraResolvent_apply (k : ℝ → ℝ → ℝ) (x y : ℝ) :
    scalarVolterraResolvent k x y =
      volterraResolventKernel (fun s t ↦ k s t • ContinuousLinearMap.id ℝ ℝ) x y 1 := by
  rfl

/-- The lower-triangular scalar Volterra integral operator `(V_k u)(x) = ∫ y in a..x, k x y * u y`.
-/
def volterraLowerIntegral (k : ℝ → ℝ → ℝ) (a : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in a..x, k x y * u y

/-- Function-level definitional equation for `MeasureTheory.volterraLowerIntegral`. -/
theorem volterraLowerIntegral_def (k : ℝ → ℝ → ℝ) (a : ℝ) (u : ℝ → ℝ) :
    volterraLowerIntegral k a u = fun x ↦ ∫ y in a..x, k x y * u y := by rfl

/-- Pointwise evaluation equation for `MeasureTheory.volterraLowerIntegral`. -/
@[simp, grind =]
theorem volterraLowerIntegral_apply (k : ℝ → ℝ → ℝ) (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    volterraLowerIntegral k a u x = ∫ y in a..x, k x y * u y := by rfl

/-- The upper-triangular scalar Volterra integral operator
`(V_l^* u)(x) = ∫ y in x..b, l y x * u y`. -/
def volterraUpperIntegral (l : ℝ → ℝ → ℝ) (b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in x..b, l y x * u y

/-- Function-level definitional equation for `MeasureTheory.volterraUpperIntegral`. -/
theorem volterraUpperIntegral_def (l : ℝ → ℝ → ℝ) (b : ℝ) (u : ℝ → ℝ) :
    volterraUpperIntegral l b u = fun x ↦ ∫ y in x..b, l y x * u y := by rfl

/-- Pointwise evaluation equation for `MeasureTheory.volterraUpperIntegral`. -/
@[simp, grind =]
theorem volterraUpperIntegral_apply (l : ℝ → ℝ → ℝ) (b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    volterraUpperIntegral l b u x = ∫ y in x..b, l y x * u y := by rfl

private def symTriangleKernel (k : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  k (max x y) (min x y)

private lemma symTriangleKernel_eq_of_le {k : ℝ → ℝ → ℝ} {x y : ℝ} (hyx : y ≤ x) :
    symTriangleKernel k x y = k x y := by
  simp [symTriangleKernel, max_eq_left hyx, min_eq_right hyx]

private lemma max_min_mem_triangleIcc {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (max x y, min x y) ∈ triangleIcc a b :=
  ⟨le_min hx.1 hy.1, min_le_max, max_le hx.2 hy.2⟩

private lemma continuousOn_symTriangleKernel {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) :
    ContinuousOn (symTriangleKernel k).uncurry (Icc a b ×ˢ Icc a b) :=
  hk.comp ((continuous_fst.max continuous_snd).prodMk
    (continuous_fst.min continuous_snd)).continuousOn fun _ hp ↦
    max_min_mem_triangleIcc hp.1 hp.2

private lemma iteratedVolterraKernel_congr_of_le {k₁ k₂ : ℝ → ℝ → ℝ}
    (h : ∀ s t, t ≤ s → k₁ s t = k₂ s t) (n : ℕ) {x y : ℝ} (hyx : y ≤ x) :
    iteratedVolterraKernel (fun s t ↦ k₁ s t • ContinuousLinearMap.id ℝ ℝ) n x y =
      iteratedVolterraKernel (fun s t ↦ k₂ s t • ContinuousLinearMap.id ℝ ℝ) n x y := by
  induction n generalizing x y with
  | zero => simp [iteratedVolterraKernel_zero, h x y hyx]
  | succ n ih =>
    simp only [iteratedVolterraKernel_succ]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hyx] at hτ
    rw [h x τ hτ.2, ih hτ.1]

private lemma scalarVolterraResolvent_eq_symTriangleKernel (k : ℝ → ℝ → ℝ) {x y : ℝ}
    (hyx : y ≤ x) :
    scalarVolterraResolvent k x y = scalarVolterraResolvent (symTriangleKernel k) x y := by
  simp only [scalarVolterraResolvent_apply, volterraResolventKernel_apply]
  congr 1
  exact tsum_congr fun n ↦
    iteratedVolterraKernel_congr_of_le (fun _ _ hts ↦ (symTriangleKernel_eq_of_le hts).symm) n hyx

/-- Joint continuity of `scalarVolterraResolvent k` on `triangleIcc a b` assuming only joint
continuity of `k` on `triangleIcc a b`. -/
theorem continuousOn_scalarVolterraResolvent {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) :
    ContinuousOn (scalarVolterraResolvent k).uncurry (triangleIcc a b) := by
  by_cases hne : (triangleIcc a b).Nonempty
  · obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hne
    rw [mem_triangleIcc] at hxy₀
    have hab : a ≤ b := hxy₀.1.trans (hxy₀.2.1.trans hxy₀.2.2)
    have hK := continuousOn_volterraResolventKernel hab
      (K := fun s t ↦ symTriangleKernel k s t • ContinuousLinearMap.id ℝ ℝ)
      ((continuousOn_symTriangleKernel hk).smul continuousOn_const)
    have hcont : ContinuousOn (scalarVolterraResolvent (symTriangleKernel k)).uncurry
        (Icc a b ×ˢ Icc a b) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hK
    refine (hcont.mono (triangleIcc_subset_prod a b)).congr fun p hp ↦ ?_
    rw [mem_triangleIcc] at hp
    exact scalarVolterraResolvent_eq_symTriangleKernel k hp.2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact continuousOn_empty _

private lemma clm_comp_apply_one (A B : ℝ →L[ℝ] ℝ) : (A ∘L B) 1 = A 1 * B 1 := by
  simpa [ContinuousLinearMap.comp_apply, mul_comm] using map_smul A (B 1) (1 : ℝ)

private lemma scalarVolterraResolvent_sub_aux {k : ℝ → ℝ → ℝ} {a b x y : ℝ}
    (hxy : (x, y) ∈ triangleIcc a b) :
    let K := fun s t ↦ symTriangleKernel k s t • ContinuousLinearMap.id ℝ ℝ
    (volterraResolventKernel K x y - K x y) 1 = scalarVolterraResolvent k x y - k x y := by
  rw [mem_triangleIcc] at hxy
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    symTriangleKernel_eq_of_le hxy.2.1]
  rw [scalarVolterraResolvent_eq_symTriangleKernel k hxy.2.1, scalarVolterraResolvent_apply]

/-- First scalar Volterra resolvent identity on `triangleIcc a b`:
`l(x, y) - k(x, y) = ∫ τ in y..x, l(x, τ) * k(τ, y)`. -/
theorem scalarVolterraResolvent_sub_eq_left {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {x y : ℝ}
    (hxy : (x, y) ∈ triangleIcc a b) :
    scalarVolterraResolvent k x y - k x y =
      ∫ τ in y..x, scalarVolterraResolvent k x τ * k τ y := by
  have hmem := hxy
  rw [mem_triangleIcc] at hxy
  let K := fun s t ↦ symTriangleKernel k s t • ContinuousLinearMap.id ℝ ℝ
  have hKcont : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b) :=
    (continuousOn_symTriangleKernel hk).smul continuousOn_const
  have hid := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1)
    (volterraResolventKernel_sub_eq_integral_comp_left hKcont hxy.1 hxy.2.1 hxy.2.2)
  rw [scalarVolterraResolvent_sub_aux hmem] at hid
  have hint_cont : ContinuousOn (fun τ ↦ volterraResolventKernel K x τ ∘L K τ y) (uIcc y x) := by
    have hab : a ≤ b := hxy.1.trans (hxy.2.1.trans hxy.2.2)
    have hx : x ∈ Icc a b := ⟨hxy.1.trans hxy.2.1, hxy.2.2⟩
    have hy : y ∈ Icc a b := ⟨hxy.1, hxy.2.1.trans hxy.2.2⟩
    have h1 : ContinuousOn (fun τ ↦ volterraResolventKernel K x τ) (Icc a b) :=
      (continuousOn_volterraResolventKernel hab hKcont).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hx, hτ⟩
    have h2 : ContinuousOn (fun τ ↦ K τ y) (Icc a b) :=
      hKcont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hy⟩
    exact (h1.clm_comp h2).mono (uIcc_of_le hxy.2.1 ▸ Icc_subset_Icc hxy.1 hxy.2.2)
  have heval : (∫ τ in y..x, volterraResolventKernel K x τ ∘L K τ y) 1 =
      ∫ τ in y..x, (volterraResolventKernel K x τ ∘L K τ y) 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      hint_cont.intervalIntegrable).symm
  rw [hid, heval]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hxy.2.1] at hτ
  rw [clm_comp_apply_one, scalarVolterraResolvent_eq_symTriangleKernel k hτ.2]
  simp [K, symTriangleKernel_eq_of_le hτ.1]

/-- Second scalar Volterra resolvent identity on `triangleIcc a b`:
`l(x, y) - k(x, y) = ∫ τ in y..x, k(x, τ) * l(τ, y)`. -/
theorem scalarVolterraResolvent_sub_eq_right {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {x y : ℝ}
    (hxy : (x, y) ∈ triangleIcc a b) :
    scalarVolterraResolvent k x y - k x y =
      ∫ τ in y..x, k x τ * scalarVolterraResolvent k τ y := by
  have hmem := hxy
  rw [mem_triangleIcc] at hxy
  let K := fun s t ↦ symTriangleKernel k s t • ContinuousLinearMap.id ℝ ℝ
  have hKcont : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b) :=
    (continuousOn_symTriangleKernel hk).smul continuousOn_const
  have hid := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1)
    (volterraResolventKernel_sub_eq_integral_comp_right hKcont hxy.1 hxy.2.1 hxy.2.2)
  rw [scalarVolterraResolvent_sub_aux hmem] at hid
  have hint_cont : ContinuousOn (fun τ ↦ K x τ ∘L volterraResolventKernel K τ y) (uIcc y x) := by
    have hab : a ≤ b := hxy.1.trans (hxy.2.1.trans hxy.2.2)
    have hx : x ∈ Icc a b := ⟨hxy.1.trans hxy.2.1, hxy.2.2⟩
    have hy : y ∈ Icc a b := ⟨hxy.1, hxy.2.1.trans hxy.2.2⟩
    have h1 : ContinuousOn (fun τ ↦ K x τ) (Icc a b) :=
      hKcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hx, hτ⟩
    have h2 : ContinuousOn (fun τ ↦ volterraResolventKernel K τ y) (Icc a b) :=
      (continuousOn_volterraResolventKernel hab hKcont).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hy⟩
    exact (h1.clm_comp h2).mono (uIcc_of_le hxy.2.1 ▸ Icc_subset_Icc hxy.1 hxy.2.2)
  have heval : (∫ τ in y..x, K x τ ∘L volterraResolventKernel K τ y) 1 =
      ∫ τ in y..x, (K x τ ∘L volterraResolventKernel K τ y) 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      hint_cont.intervalIntegrable).symm
  rw [hid, heval]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hxy.2.1] at hτ
  rw [clm_comp_apply_one, scalarVolterraResolvent_eq_symTriangleKernel k hτ.1]
  simp [K, symTriangleKernel_eq_of_le hτ.2]

/-- Exponential a priori bound for `scalarVolterraResolvent k` on `triangleIcc a b`:
if `|k(x, y)| ≤ K` on `triangleIcc a b`, then `|l(x, y)| ≤ K * exp(K * (x - y))`. -/
theorem abs_scalarVolterraResolvent_le {k : ℝ → ℝ → ℝ} {a b K : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b))
    (hK : ∀ p ∈ triangleIcc a b, |k p.1 p.2| ≤ K)
    {p : ℝ × ℝ} (hp : p ∈ triangleIcc a b) :
    |scalarVolterraResolvent k p.1 p.2| ≤ K * Real.exp (K * (p.1 - p.2)) := by
  rw [mem_triangleIcc] at hp
  have hab : a ≤ b := hp.1.trans (hp.2.1.trans hp.2.2)
  let Ksym := fun s t ↦ symTriangleKernel k s t • ContinuousLinearMap.id ℝ ℝ
  have hKcont : ContinuousOn Ksym.uncurry (Icc a b ×ˢ Icc a b) :=
    (continuousOn_symTriangleKernel hk).smul continuousOn_const
  have hKM : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖Ksym t s‖ ≤ K := fun t ht s hs ↦ by
    have hn : ‖Ksym t s‖ = |symTriangleKernel k t s| := by simp [Ksym, norm_smul, Real.norm_eq_abs]
    rw [hn]
    exact hK _ (max_min_mem_triangleIcc ht hs)
  have hle := norm_volterraResolventKernel_le hab hKcont hKM
    (t := p.1) (s := p.2) ⟨hp.1.trans hp.2.1, hp.2.2⟩ ⟨hp.1, hp.2.1.trans hp.2.2⟩
  rw [abs_of_nonneg (sub_nonneg.2 hp.2.1)] at hle
  rw [scalarVolterraResolvent_eq_symTriangleKernel k hp.2.1, scalarVolterraResolvent_apply]
  calc |volterraResolventKernel Ksym p.1 p.2 1|
      = ‖volterraResolventKernel Ksym p.1 p.2 1‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖volterraResolventKernel Ksym p.1 p.2‖ * ‖(1 : ℝ)‖ :=
        (volterraResolventKernel Ksym p.1 p.2).le_opNorm 1
    _ = ‖volterraResolventKernel Ksym p.1 p.2‖ := by simp
    _ ≤ K * Real.exp (K * (p.1 - p.2)) := hle

private lemma integrableOn_mul_continuousOn_Icc {a b : ℝ} {u g : ℝ → ℝ}
    (hu : IntegrableOn u (Icc a b) volume) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun y ↦ g y * u y) (Icc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact hu.bdd_mul (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

private lemma intervalIntegrable_of_integrableOn_Icc {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable f volume c d :=
  intervalIntegrable_iff.2 (hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hd)))

private lemma abs_intervalIntegral_le_setIntegral {c d : ℝ} {f : ℝ → ℝ} {C : ℝ}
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

private lemma continuousOn_intervalIntegral_kernel_mul {a b c : ℝ} (hc : c ∈ Icc a b)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc a b))
    {u : ℝ → ℝ} (hu : IntegrableOn u (Icc a b) volume) :
    ContinuousOn (fun x ↦ ∫ y in c..x, F x y * u y) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hab : a ≤ b := hc.1.trans hc.2
  have hu_abs : IntegrableOn (fun y ↦ |u y|) (Icc a b) volume := hu.abs
  let U : ℝ := ∫ y in Icc a b, |u y|
  have hU0 : 0 ≤ U := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :
      ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ p ∈ Icc a b ×ˢ Icc a b, |F p.1 p.2| ≤ M₀ :=
    ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
      fun p hp ↦ (hM p hp).trans (le_max_left _ 1)⟩
  have hF_uc := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF)
  obtain ⟨δ₁, hδ₁, hF_dist⟩ := hF_uc (ε / (2 * (U + 1))) (by positivity)
  have hP_cont : ContinuousOn (fun t ↦ ∫ y in a..t, |u y|) (Icc a b) := by
    have h1 := intervalIntegrable_of_integrableOn_Icc hu_abs
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' h1 left_mem_uIcc
  obtain ⟨δ₂, hδ₂, hP_dist⟩ := Metric.continuousOn_iff.1 hP_cont x hx (ε / (2 * M₀)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x' hx' hdist ↦ ?_⟩
  have hint : ∀ x₀ ∈ Icc a b, ∀ d ∈ Icc a b,
      IntervalIntegrable (fun y ↦ F x₀ y * u y) volume c d := fun x₀ hx₀ d hd ↦
    intervalIntegrable_of_integrableOn_Icc (integrableOn_mul_continuousOn_Icc hu
      (hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx₀, hy⟩)) hc hd
  have hsplit : (∫ y in c..x', F x' y * u y) - (∫ y in c..x, F x y * u y) =
      (∫ y in c..x', (F x' y - F x y) * u y) + ∫ y in x..x', F x y * u y := by
    have h1 : (∫ y in c..x', F x' y * u y) - (∫ y in c..x', F x y * u y) =
        ∫ y in c..x', (F x' y - F x y) * u y := by
      rw [← intervalIntegral.integral_sub (hint x' hx' x' hx') (hint x hx x' hx')]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    have h2 := intervalIntegral.integral_interval_sub_left (hint x hx x' hx') (hint x hx x hx)
    linarith
  have hterm1 : |∫ y in c..x', (F x' y - F x y) * u y| ≤ (ε / (2 * (U + 1))) * U := by
    have hsub : uIoc c x' ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hx')
    have hle := abs_intervalIntegral_le_setIntegral (c := c) (d := x')
      (f := fun y ↦ (F x' y - F x y) * u y) (C := ε / (2 * (U + 1)))
      (hu_abs.mono_set hsub) fun y hy ↦ by
        have hd : dist (x', y) (x, y) < δ₁ := by
          simpa [Prod.dist_eq, dist_self] using hdist.trans_le (min_le_left _ _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hF_dist (x', y) ⟨hx', hsub hy⟩ (x, y) ⟨hx, hsub hy⟩ hd).le (abs_nonneg _)
    exact hle.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hu_abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hy ↦ hsub hy))
      (by positivity))
  have hterm2 : |∫ y in x..x', F x y * u y| < ε / 2 := by
    have hsub : uIoc x x' ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hx')
    have hle := abs_intervalIntegral_le_setIntegral (c := x) (d := x')
      (f := fun y ↦ F x y * u y) (C := M₀) (hu_abs.mono_set hsub) fun y hy ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM₀ (x, y) ⟨hx, hsub hy⟩) (abs_nonneg _)
    have hPdiff : (∫ y in a..x', |u y|) - (∫ y in a..x, |u y|) = ∫ y in x..x', |u y| :=
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_Icc hu_abs (left_mem_Icc.2 hab) hx')
        (intervalIntegrable_of_integrableOn_Icc hu_abs (left_mem_Icc.2 hab) hx)
    have hI : ∫ y in uIoc x x', |u y| = |(∫ y in a..x', |u y|) - (∫ y in a..x, |u y|)| := by
      rw [hPdiff]
      rcases le_total x x' with hxx' | hxx'
      · rw [intervalIntegral.integral_of_le hxx', uIoc_of_le hxx',
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)]
      · rw [intervalIntegral.integral_of_ge hxx', uIoc_of_ge hxx', abs_neg,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)]
    have hpd : |(∫ y in a..x', |u y|) - (∫ y in a..x, |u y|)| < ε / (2 * M₀) := by
      simpa [Real.dist_eq] using hP_dist x' hx' (hdist.trans_le (min_le_right _ _))
    rw [hI] at hle
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hpd hM₀_pos).trans_eq (by field_simp))
  have hlt1 : (ε / (2 * (U + 1))) * U < ε / 2 := by
    have : U / (U + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one U)
    calc (ε / (2 * (U + 1))) * U = (ε / 2) * (U / (U + 1)) := by field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left this (half_pos hε)
      _ = ε / 2 := mul_one _
  rw [Real.dist_eq, hsplit]
  exact ((abs_add_le _ _).trans_lt (add_lt_add (hterm1.trans_lt hlt1) hterm2)).trans_eq
    (add_halves ε)

/-- Continuity of `volterraLowerIntegral k a u` on `[a, b]` when `k` is continuous on
`triangleIcc a b` and `u` is integrable on `[a, b]`. -/
theorem continuousOn_volterraLowerIntegral_of_integrableOn {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Icc a b) volume) :
    ContinuousOn (volterraLowerIntegral k a u) (Icc a b) := by
  by_cases hab : a ≤ b
  · refine (continuousOn_intervalIntegral_kernel_mul (left_mem_Icc.2 hab)
      (continuousOn_symTriangleKernel hk) hu).congr fun x hx ↦ ?_
    rw [volterraLowerIntegral_apply]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    rw [symTriangleKernel_eq_of_le hy.2]
  · rw [Icc_eq_empty hab]; exact continuousOn_empty _

/-- Continuity of `volterraLowerIntegral k a u` on `[a, b]` for continuous `u` on `[a, b]` and
`k` continuous on `triangleIcc a b`. -/
theorem continuousOn_volterraLowerIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (volterraLowerIntegral k a u) (Icc a b) :=
  continuousOn_volterraLowerIntegral_of_integrableOn hk (hu.integrableOn_compact isCompact_Icc)

/-- Continuity of `volterraUpperIntegral l b u` on `[a, b]` when `l` is continuous on
`triangleIcc a b` and `u` is integrable on `[a, b]`. -/
theorem continuousOn_volterraUpperIntegral_of_integrableOn {l : ℝ → ℝ → ℝ} {a b : ℝ}
    (hl : ContinuousOn l.uncurry (triangleIcc a b)) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Icc a b) volume) :
    ContinuousOn (volterraUpperIntegral l b u) (Icc a b) := by
  by_cases hab : a ≤ b
  · let F : ℝ → ℝ → ℝ := fun x y ↦ symTriangleKernel l y x
    have hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc a b) :=
      (continuousOn_symTriangleKernel hl).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    refine (continuousOn_intervalIntegral_kernel_mul (right_mem_Icc.2 hab) hF hu).neg.congr
      fun x hx ↦ ?_
    change volterraUpperIntegral l b u x = -(∫ y in b..x, F x y * u y)
    rw [volterraUpperIntegral_apply, intervalIntegral.integral_symm b x, neg_inj]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_ge hx.2] at hy
    simp [F, symTriangleKernel_eq_of_le hy.1]
  · rw [Icc_eq_empty hab]; exact continuousOn_empty _

/-- Continuity of `volterraUpperIntegral l b u` on `[a, b]` for continuous `u` on `[a, b]` and
`l` continuous on `triangleIcc a b`. -/
theorem continuousOn_volterraUpperIntegral {l : ℝ → ℝ → ℝ} {a b : ℝ}
    (hl : ContinuousOn l.uncurry (triangleIcc a b)) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (volterraUpperIntegral l b u) (Icc a b) :=
  continuousOn_volterraUpperIntegral_of_integrableOn hl (hu.integrableOn_compact isCompact_Icc)

/-- Closed-form evaluation of `scalarVolterraResolvent` for a constant kernel `k(x, y) = c`:
`scalarVolterraResolvent (fun _ _ ↦ c) x y = c * Real.exp (c * (x - y))`. -/
theorem scalarVolterraResolvent_const (c x y : ℝ) :
    scalarVolterraResolvent (fun _ _ ↦ c) x y = c * Real.exp (c * (x - y)) := by
  rw [scalarVolterraResolvent_apply, volterraResolventKernel_const_smul_id, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

end ScalarResolventAndOperators

end MeasureTheory

end
