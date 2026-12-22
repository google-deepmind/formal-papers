/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Directional and Radial Continuity of Quasiconcave and Quasiconvex Functions

This module develops directional, radial, and basis criteria for semicontinuity and continuity of
quasiconcave and quasiconvex functions on real vector spaces and topological vector spaces,
following Jean-Pierre Crouzeix, *Continuity and differentiability of quasiconvex functions*, in
*Handbook of Generalized Convexity and Generalized Monotonicity*, pp. 121–149, Springer (2006):

1. **Open-segment characterizations, negation duality, and ray monotonicity**:
   open-segment `min`/`max` characterizations of `QuasiconcaveOn` and `QuasiconvexOn`, `@[simp]`
   negation bridges between `-f` and `f`, global peak/minimum at `0` for even functions, and
   monotonicity along nonnegative rays `Set.Ici 0`.
2. **Line propagation of semicontinuity and continuity on real topological vector spaces**
   (Crouzeix, Proposition 3.8): if `f` is quasiconcave on `E`, `f a < f b`, and `f` is lower
   semicontinuous at `b`, then one-sided semicontinuity of `t ↦ f (a + t • (a - b))` at `0`
   upgrades to ambient semicontinuity at `a`, and line continuity at `0` characterizes continuity
   at `a` when `f` is continuous at `b` (with `QuasiconvexOn` duals).
3. **Finite-dimensional basis and directional continuity characterizations** (Crouzeix,
   Theorem 3.2): on any finite-dimensional Hausdorff real topological vector space, lower
   semicontinuity along the lines of a basis implies lower semicontinuity, every convex set with a
   non-isolated closure point `a` contains an open ray segment from `a`, upper semicontinuity along
   all rays implies upper semicontinuity, and `ContinuousAt f a` holds if and only if
   `t ↦ f (a + t • b)` is continuous at `0` for every `b : E` (with `Fin n → ℝ` and
   `EuclideanSpace ℝ (Fin n)` specializations).
4. **Sharpness and benchmark witnesses**: `(1 + ‖x‖)⁻¹` on `EuclideanSpace ℝ (Fin 2)` separating
   continuous strict quasiconcavity from concavity, together with
   `PaperLib.Convex.strictEpigraphSqIndicator`, `PaperLib.Convex.openQuadrantIndicator`, and
   `PaperLib.Convex.parabolicRidgeIndicator` on `ℝ × ℝ` demonstrating sharpness of each hypothesis.

## Main declarations

* Open segments, negation, and rays: `PaperLib.quasiconcaveOn_iff_open_min_le`,
  `PaperLib.quasiconvexOn_iff_open_le_max`, `PaperLib.Convex.quasiconcaveOn_iff_open_min_le`,
  `PaperLib.Convex.quasiconvexOn_iff_open_le_max`, `PaperLib.quasiconcaveOn_univ_iff_open_min_le`,
  `PaperLib.quasiconvexOn_univ_iff_open_le_max`, `PaperLib.quasiconcaveOn_neg_iff`,
  `PaperLib.quasiconvexOn_neg_iff`, `PaperLib.QuasiconcaveOn.neg`, `PaperLib.QuasiconvexOn.neg`,
  `PaperLib.QuasiconcaveOn.le_map_zero_of_even`, `PaperLib.QuasiconvexOn.map_zero_le_of_even`,
  `PaperLib.QuasiconcaveOn.antitoneOn_smul_Ici`, `PaperLib.QuasiconvexOn.monotoneOn_smul_Ici`,
  `PaperLib.QuasiconcaveOn.antitoneOn_smul_Ici_of_even`,
  `PaperLib.QuasiconvexOn.monotoneOn_smul_Ici_of_even`.
* Line propagation on real TVSs: `PaperLib.QuasiconcaveOn.lowerSemicontinuousAt_of_lt_of_line`,
  `PaperLib.QuasiconcaveOn.upperSemicontinuousAt_of_lt_of_line`,
  `PaperLib.QuasiconcaveOn.continuousAt_of_lt_of_lowerSemicontinuousAt_of_line`,
  `PaperLib.QuasiconcaveOn.continuousAt_of_lt_of_line`,
  `PaperLib.QuasiconcaveOn.continuousAt_iff_line_of_lt`,
  `PaperLib.QuasiconvexOn.upperSemicontinuousAt_of_lt_of_line`,
  `PaperLib.QuasiconvexOn.lowerSemicontinuousAt_of_lt_of_line`,
  `PaperLib.QuasiconvexOn.continuousAt_of_lt_of_upperSemicontinuousAt_of_line`,
  `PaperLib.QuasiconvexOn.continuousAt_of_lt_of_line`,
  `PaperLib.QuasiconvexOn.continuousAt_iff_line_of_lt`.
* Finite-dimensional directional continuity:
  `PaperLib.QuasiconcaveOn.lowerSemicontinuousAt_of_basis_line`,
  `PaperLib.QuasiconvexOn.upperSemicontinuousAt_of_basis_line`,
  `PaperLib.Convex.exists_ray_subset_of_mem_closure`,
  `PaperLib.QuasiconcaveOn.upperSemicontinuousAt_of_forall_ray`,
  `PaperLib.QuasiconvexOn.lowerSemicontinuousAt_of_forall_ray`,
  `PaperLib.QuasiconcaveOn.continuousAt_iff_forall_line`,
  `PaperLib.QuasiconvexOn.continuousAt_iff_forall_line`,
  `PaperLib.QuasiconcaveOn.continuousAt_pi_iff_forall_line`,
  `PaperLib.QuasiconvexOn.continuousAt_pi_iff_forall_line`,
  `PaperLib.QuasiconcaveOn.continuousAt_euclideanSpace_iff_forall_line`,
  `PaperLib.QuasiconvexOn.continuousAt_euclideanSpace_iff_forall_line`.
* Benchmark and sharpness witnesses: `PaperLib.Convex.quasiconcaveOn_inv_one_add_norm`,
  `PaperLib.Convex.strict_open_min_lt_inv_one_add_norm`,
  `PaperLib.Convex.continuous_inv_one_add_norm`, `PaperLib.Convex.not_concaveOn_inv_one_add_norm`,
  `PaperLib.Convex.strictEpigraphSqIndicator`, `PaperLib.Convex.strictEpigraphSqIndicator_def`,
  `PaperLib.Convex.strictEpigraphSqIndicator_apply`,
  `PaperLib.Convex.quasiconcaveOn_strictEpigraphSqIndicator`,
  `PaperLib.Convex.continuousAt_strictEpigraphSqIndicator_one_zero`,
  `PaperLib.Convex.continuousAt_line_strictEpigraphSqIndicator_zero_one_zero`,
  `PaperLib.Convex.strictEpigraphSqIndicator_zero_eq_one_zero`,
  `PaperLib.Convex.not_continuousAt_strictEpigraphSqIndicator_zero`,
  `PaperLib.Convex.openQuadrantIndicator`, `PaperLib.Convex.openQuadrantIndicator_def`,
  `PaperLib.Convex.openQuadrantIndicator_apply`,
  `PaperLib.Convex.quasiconcaveOn_openQuadrantIndicator`,
  `PaperLib.Convex.continuousAt_openQuadrantIndicator_smul_fst`,
  `PaperLib.Convex.continuousAt_openQuadrantIndicator_smul_snd`,
  `PaperLib.Convex.lowerSemicontinuousAt_openQuadrantIndicator_zero`,
  `PaperLib.Convex.not_continuousAt_openQuadrantIndicator_zero`,
  `PaperLib.Convex.parabolicRidgeIndicator`, `PaperLib.Convex.parabolicRidgeIndicator_def`,
  `PaperLib.Convex.parabolicRidgeIndicator_apply`,
  `PaperLib.Convex.continuousAt_parabolicRidgeIndicator_smul`,
  `PaperLib.Convex.not_quasiconcaveOn_parabolicRidgeIndicator`,
  `PaperLib.Convex.not_continuousAt_parabolicRidgeIndicator_zero`.

## References

* Jean-Pierre Crouzeix, "Continuity and differentiability of quasiconvex functions", in
  *Handbook of Generalized Convexity and Generalized Monotonicity*, pp. 121–149, Springer, 2006,
  DOI `10.1007/0-387-23393-8_4`.
* Kenneth J. Arrow and Alain C. Enthoven, "Quasi-Concave Programming", *Econometrica* 29 (1961),
  779–800, DOI `10.2307/1911819`.
* Mordecai Avriel, Walter E. Diewert, Siegfried Schaible, and Israel Zang, *Generalized Concavity*,
  SIAM, 2010, DOI `10.1137/1.9780898719437`.
* Jean-Baptiste Hiriart-Urruty and Claude Lemaréchal, *Fundamentals of Convex Analysis*, Springer,
  2001, DOI `10.1007/978-3-642-56468-0`.
* Javier Cabello Sánchez, Daniel Morales González, *A natural correspondence between
  quasiconcave functions and fuzzy norms*, arXiv:2402.01283 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter OrderDual Set
open scoped RealInnerProductSpace Topology

namespace PaperLib

/-! ### 1. Open-Segment Characterizations, Negation Duality, and Ray Monotonicity -/

section OpenSegment

variable {𝕜 E β : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [LinearOrder β] {s : Set E} {f : E → β}

/-- Open-segment `min` characterization of `QuasiconcaveOn`: `f` is `𝕜`-quasiconcave on `s` if and
only if `s` is `𝕜`-convex and `min (f x) (f y) ≤ f (t • x + (1 - t) • y)` for all `x, y ∈ s` and
all `0 < t < 1`. -/
theorem quasiconcaveOn_iff_open_min_le :
    QuasiconcaveOn 𝕜 s f ↔
      Convex 𝕜 s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, 0 < t → t < 1 →
        min (f x) (f y) ≤ f (t • x + (1 - t) • y) := by
  rw [quasiconcaveOn_iff_min_le]
  refine and_congr_right fun _ ↦
    ⟨fun h x hx y hy t ht0 ht1 ↦ h hx hy ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1),
      fun h x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simp
    · rw [eq_sub_of_add_eq' hab]
      exact h hx hy ha_pos (hab ▸ lt_add_of_pos_right a hb_pos)

/-- Open-segment `max` characterization of `QuasiconvexOn`: `f` is `𝕜`-quasiconvex on `s` if and
only if `s` is `𝕜`-convex and `f (t • x + (1 - t) • y) ≤ max (f x) (f y)` for all `x, y ∈ s` and
all `0 < t < 1`. -/
theorem quasiconvexOn_iff_open_le_max :
    QuasiconvexOn 𝕜 s f ↔
      Convex 𝕜 s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤ max (f x) (f y) :=
  quasiconcaveOn_iff_open_min_le (β := βᵒᵈ)

/-- On a convex set `s`, `QuasiconcaveOn 𝕜 s f` holds if and only if
`min (f x) (f y) ≤ f (t • x + (1 - t) • y)` for all `x, y ∈ s` and all `0 < t < 1`. -/
theorem Convex.quasiconcaveOn_iff_open_min_le (hs : Convex 𝕜 s) :
    QuasiconcaveOn 𝕜 s f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, 0 < t → t < 1 →
        min (f x) (f y) ≤ f (t • x + (1 - t) • y) := by
  rw [PaperLib.quasiconcaveOn_iff_open_min_le, and_iff_right hs]

/-- On a convex set `s`, `QuasiconvexOn 𝕜 s f` holds if and only if
`f (t • x + (1 - t) • y) ≤ max (f x) (f y)` for all `x, y ∈ s` and all `0 < t < 1`. -/
theorem Convex.quasiconvexOn_iff_open_le_max (hs : Convex 𝕜 s) :
    QuasiconvexOn 𝕜 s f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤ max (f x) (f y) := by
  rw [PaperLib.quasiconvexOn_iff_open_le_max, and_iff_right hs]

/-- Global open-segment characterization of `QuasiconcaveOn` on `Set.univ`. -/
theorem quasiconcaveOn_univ_iff_open_min_le :
    QuasiconcaveOn 𝕜 Set.univ f ↔
      ∀ x y : E, ∀ t : 𝕜, 0 < t → t < 1 → min (f x) (f y) ≤ f (t • x + (1 - t) • y) := by
  rw [PaperLib.Convex.quasiconcaveOn_iff_open_min_le convex_univ]; simp

/-- Global open-segment characterization of `QuasiconvexOn` on `Set.univ`. -/
theorem quasiconvexOn_univ_iff_open_le_max :
    QuasiconvexOn 𝕜 Set.univ f ↔
      ∀ x y : E, ∀ t : 𝕜, 0 < t → t < 1 → f (t • x + (1 - t) • y) ≤ max (f x) (f y) := by
  rw [PaperLib.Convex.quasiconvexOn_iff_open_le_max convex_univ]; simp

end OpenSegment

section NegationDuality

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] {s : Set E} {f : E → β}

/-- A negated function `-f` is quasiconcave on `s` if and only if `f` is quasiconvex on `s`. -/
@[simp] theorem quasiconcaveOn_neg_iff : QuasiconcaveOn 𝕜 s (-f) ↔ QuasiconvexOn 𝕜 s f := by
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · convert h (-r) using 1; ext x; simp [neg_le_neg_iff]
  · convert h (-r) using 1; ext x; simp [le_neg]

/-- A negated function `-f` is quasiconvex on `s` if and only if `f` is quasiconcave on `s`. -/
@[simp] theorem quasiconvexOn_neg_iff : QuasiconvexOn 𝕜 s (-f) ↔ QuasiconcaveOn 𝕜 s f := by
  rw [← quasiconcaveOn_neg_iff, neg_neg]

/-- Negating a quasiconcave function yields a quasiconvex function. -/
theorem QuasiconcaveOn.neg (hf : QuasiconcaveOn 𝕜 s f) : QuasiconvexOn 𝕜 s (-f) :=
  quasiconvexOn_neg_iff.mpr hf

/-- Negating a quasiconvex function yields a quasiconcave function. -/
theorem QuasiconvexOn.neg (hf : QuasiconvexOn 𝕜 s f) : QuasiconcaveOn 𝕜 s (-f) :=
  quasiconcaveOn_neg_iff.mpr hf

end NegationDuality

section RayMonotonicity

variable {E β : Type*} [AddCommGroup E] [Module ℝ E] [LinearOrder β] {f : E → β}

/-- An even function that is quasiconcave on the whole space attains its global maximum at `0`. -/
theorem QuasiconcaveOn.le_map_zero_of_even (hf : QuasiconcaveOn ℝ Set.univ f)
    (heven : ∀ x : E, f (-x) = f x) (x : E) : f x ≤ f 0 := by
  have hmid := (quasiconcaveOn_iff_min_le.mp hf).2 (mem_univ x) (mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by module
  rwa [heven x, min_self, h0] at hmid

/-- An even function that is quasiconvex on the whole space attains its global minimum at `0`. -/
theorem QuasiconvexOn.map_zero_le_of_even (hf : QuasiconvexOn ℝ Set.univ f)
    (heven : ∀ x : E, f (-x) = f x) (x : E) : f 0 ≤ f x :=
  QuasiconcaveOn.le_map_zero_of_even hf.dual heven x

/-- If `f` is quasiconcave on `E` and attains its global maximum at `0`, then `t ↦ f (t • x)` is
antitone on `[0, ∞)` for every direction `x : E`. -/
theorem QuasiconcaveOn.antitoneOn_smul_Ici (hf : QuasiconcaveOn ℝ Set.univ f)
    (h0 : ∀ x : E, f x ≤ f 0) (x : E) : AntitoneOn (fun t : ℝ ↦ f (t • x)) (Set.Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · rw [le_antisymm hst hs]
  · have hv0 : 0 ≤ s / t := div_nonneg hs ht_pos.le
    have hu0 : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hst)
    have hcomb : (1 - s / t) • (0 : E) + (s / t) • (t • x) = s • x := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ s ht_pos.ne']
    have hmin := (quasiconcaveOn_iff_min_le.mp hf).2 (mem_univ 0) (mem_univ (t • x))
      hu0 hv0 (sub_add_cancel 1 (s / t))
    rwa [hcomb, min_eq_right (h0 (t • x))] at hmin

/-- If `f` is quasiconvex on `E` and attains its global minimum at `0`, then `t ↦ f (t • x)` is
monotone on `[0, ∞)` for every direction `x : E`. -/
theorem QuasiconvexOn.monotoneOn_smul_Ici (hf : QuasiconvexOn ℝ Set.univ f)
    (h0 : ∀ x : E, f 0 ≤ f x) (x : E) : MonotoneOn (fun t : ℝ ↦ f (t • x)) (Set.Ici 0) :=
  QuasiconcaveOn.antitoneOn_smul_Ici hf.dual h0 x

/-- An even function that is quasiconcave on `E` is antitone along every nonnegative ray. -/
theorem QuasiconcaveOn.antitoneOn_smul_Ici_of_even (hf : QuasiconcaveOn ℝ Set.univ f)
    (heven : ∀ x : E, f (-x) = f x) (x : E) : AntitoneOn (fun t : ℝ ↦ f (t • x)) (Set.Ici 0) :=
  QuasiconcaveOn.antitoneOn_smul_Ici hf (QuasiconcaveOn.le_map_zero_of_even hf heven) x

/-- An even function that is quasiconvex on `E` is monotone along every nonnegative ray. -/
theorem QuasiconvexOn.monotoneOn_smul_Ici_of_even (hf : QuasiconvexOn ℝ Set.univ f)
    (heven : ∀ x : E, f (-x) = f x) (x : E) : MonotoneOn (fun t : ℝ ↦ f (t • x)) (Set.Ici 0) :=
  QuasiconvexOn.monotoneOn_smul_Ici hf (QuasiconvexOn.map_zero_le_of_even hf heven) x

end RayMonotonicity

/-! ### 2. Line Propagation of Semicontinuity and Continuity on Real TVSs -/

section LinePropagation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- On any real topological vector space, if `f` is quasiconcave on `E`, `f a < f b`, `f` is lower
semicontinuous at `b`, and `t ↦ f (a + t • (a - b))` is lower semicontinuous within `(0, ∞)` at
`0`, then `f` is lower semicontinuous at `a`. -/
theorem QuasiconcaveOn.lowerSemicontinuousAt_of_lt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconcaveOn ℝ Set.univ f) (hab : f a < f b) (hb : LowerSemicontinuousAt f b)
    (hline : LowerSemicontinuousWithinAt (fun t : ℝ ↦ f (a + t • (a - b))) (Set.Ioi 0) 0) :
    LowerSemicontinuousAt f a := by
  intro c hc
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hline c (by simpa using hc)))
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hcδ : c < f (a + δ • (a - b)) := by
    refine hr (y := δ) ?_ hδ_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact half_lt_self hr_pos
  let Φ : E → E := fun x ↦ b + ((1 + δ) / δ) • (x - a)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_ev : ∀ᶠ x in 𝓝 a, c < f (Φ x) :=
    (hΦ_cont.tendsto' a b (by simp [Φ])).eventually (hb c (hc.trans hab))
  filter_upwards [hΦ_ev] with x hΦx
  have h1δ_pos : 0 < 1 + δ := by linarith
  let u : ℝ := 1 / (1 + δ)
  let v : ℝ := δ / (1 + δ)
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have huv : u + v = 1 := by dsimp [u, v]; field_simp [h1δ_pos.ne']
  have hcomb : u • (a + δ • (a - b)) + v • Φ x = x := by
    have hv_eq : u * δ = v := by dsimp [u, v]; ring
    have hmul_one : v * ((1 + δ) / δ) = 1 := by
      dsimp [v]; field_simp [hδ_pos.ne', h1δ_pos.ne']
    calc
      u • (a + δ • (a - b)) + v • Φ x
          = u • a + (u * δ) • (a - b) + v • b + (v * ((1 + δ) / δ)) • (x - a) := by
            simp only [Φ, smul_add, smul_smul]; abel
      _ = u • a + v • (a - b) + v • b + (1 : ℝ) • (x - a) := by rw [hv_eq, hmul_one]
      _ = (u + v) • a + (x - a) := by rw [one_smul, smul_sub, add_smul]; abel
      _ = x := by rw [huv, one_smul, add_sub_cancel]
  have hmin :=
    (quasiconcaveOn_iff_min_le.mp hf).2 (mem_univ (a + δ • (a - b))) (mem_univ (Φ x)) hu hv huv
  rw [hcomb] at hmin
  exact (lt_min hcδ hΦx).trans_le hmin

/-- On any real topological vector space, if `f` is quasiconcave on `E`, `f a < f b`, `f` is lower
semicontinuous at `b`, and `t ↦ f (a + t • (a - b))` is upper semicontinuous within `(-∞, 0)` at
`0`, then `f` is upper semicontinuous at `a`. -/
theorem QuasiconcaveOn.upperSemicontinuousAt_of_lt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconcaveOn ℝ Set.univ f) (hab : f a < f b) (hb : LowerSemicontinuousAt f b)
    (hline : UpperSemicontinuousWithinAt (fun t : ℝ ↦ f (a + t • (a - b))) (Set.Iio 0) 0) :
    UpperSemicontinuousAt f a := by
  intro c hc
  let c' : ℝ := min c ((f a + f b) / 2)
  have hc'_gt : f a < c' := lt_min hc (by linarith)
  have hc'_lt : c' < f b := (min_le_right c ((f a + f b) / 2)).trans_lt (by linarith)
  have hc'_le : c' ≤ c := min_le_left c ((f a + f b) / 2)
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hline c' (by simpa using hc'_gt)))
  let η : ℝ := min (r / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (by norm_num)
  have hη_lt_one : η < 1 := (min_le_right (r / 2) (1 / 2)).trans_lt (by norm_num)
  let d : E := a + (-η) • (a - b)
  have hfd : f d < c' := by
    refine hr (y := -η) ?_ (neg_lt_zero.mpr hη_pos)
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]
    exact (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)
  let Ψ : E → E := fun x ↦ b + ((1 - η) / η) • (a - x)
  have hΨ_cont : Continuous Ψ := by fun_prop
  have hΨ_ev : ∀ᶠ x in 𝓝 a, c' < f (Ψ x) :=
    (hΨ_cont.tendsto' a b (by simp [Ψ])).eventually (hb c' hc'_lt)
  filter_upwards [hΨ_ev] with x hΨx
  have hfx_lt : f x < c' := by
    by_contra! hge
    have hmul : η * ((1 - η) / η) = 1 - η := by field_simp [hη_pos.ne']
    have hcomb : (1 - η) • x + η • Ψ x = d := by
      calc
        (1 - η) • x + η • Ψ x
            = (1 - η) • x + η • b + (η * ((1 - η) / η)) • (a - x) := by
              simp only [Ψ, smul_add, smul_smul]; abel
        _ = (1 - η) • x + η • b + (1 - η) • (a - x) := by rw [hmul]
        _ = d := by simp only [d, sub_smul, smul_sub, neg_smul, one_smul]; abel
    have hmin := (quasiconcaveOn_iff_min_le.mp hf).2 (mem_univ x) (mem_univ (Ψ x))
      (sub_nonneg.mpr hη_lt_one.le) hη_pos.le (sub_add_cancel 1 η)
    rw [hcomb] at hmin
    exact not_lt_of_ge ((le_min hge hΨx.le).trans hmin) hfd
  exact hfx_lt.trans_le hc'_le

/-- On any real topological vector space, if `f` is quasiconcave on `E`, `f a < f b`, `f` is lower
semicontinuous at `b`, and `t ↦ f (a + t • (a - b))` is continuous at `0`, then `f` is continuous
at `a`. -/
theorem QuasiconcaveOn.continuousAt_of_lt_of_lowerSemicontinuousAt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconcaveOn ℝ Set.univ f) (hab : f a < f b) (hb : LowerSemicontinuousAt f b)
    (hline : ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0) :
    ContinuousAt f a :=
  continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨QuasiconcaveOn.lowerSemicontinuousAt_of_lt_of_line hf hab hb
        (hline.lowerSemicontinuousAt.semicontinuousWithinAt (Set.Ioi 0)),
      QuasiconcaveOn.upperSemicontinuousAt_of_lt_of_line hf hab hb
        (hline.upperSemicontinuousAt.semicontinuousWithinAt (Set.Iio 0))⟩

/-- On any real topological vector space, if `f` is quasiconcave on `E`, `f a < f b`, `f` is
continuous at `b`, and `t ↦ f (a + t • (a - b))` is continuous at `0`, then `f` is continuous at
`a`. -/
theorem QuasiconcaveOn.continuousAt_of_lt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconcaveOn ℝ Set.univ f) (hab : f a < f b) (hb : ContinuousAt f b)
    (hline : ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0) :
    ContinuousAt f a :=
  QuasiconcaveOn.continuousAt_of_lt_of_lowerSemicontinuousAt_of_line hf hab
    hb.lowerSemicontinuousAt hline

/-- On any real topological vector space, if `f` is quasiconcave on `E`, `f a < f b`, and `f` is
continuous at `b`, then `f` is continuous at `a` if and only if `t ↦ f (a + t • (a - b))` is
continuous at `0`. -/
theorem QuasiconcaveOn.continuousAt_iff_line_of_lt {f : E → ℝ} {a b : E}
    (hf : QuasiconcaveOn ℝ Set.univ f) (hab : f a < f b) (hb : ContinuousAt f b) :
    ContinuousAt f a ↔ ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0 := by
  refine ⟨fun ha ↦ ?_, QuasiconcaveOn.continuousAt_of_lt_of_line hf hab hb⟩
  have hcurve : Continuous (fun t : ℝ ↦ a + t • (a - b)) := by fun_prop
  have ha' : ContinuousAt f (a + (0 : ℝ) • (a - b)) := by simpa using ha
  exact ContinuousAt.comp (f := fun t : ℝ ↦ a + t • (a - b)) ha' hcurve.continuousAt

/-- Dual line propagation of upper semicontinuity for quasiconvex functions when `f b < f a`. -/
theorem QuasiconvexOn.upperSemicontinuousAt_of_lt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconvexOn ℝ Set.univ f) (hba : f b < f a) (hb : UpperSemicontinuousAt f b)
    (hline : UpperSemicontinuousWithinAt (fun t : ℝ ↦ f (a + t • (a - b))) (Set.Ioi 0) 0) :
    UpperSemicontinuousAt f a := by
  rw [← lowerSemicontinuousAt_neg_iff]
  exact QuasiconcaveOn.lowerSemicontinuousAt_of_lt_of_line (QuasiconvexOn.neg hf) (neg_lt_neg hba)
    (lowerSemicontinuousAt_neg_iff.mpr hb) (lowerSemicontinuousWithinAt_neg_iff.mpr hline)

/-- Dual line propagation of lower semicontinuity for quasiconvex functions when `f b < f a`. -/
theorem QuasiconvexOn.lowerSemicontinuousAt_of_lt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconvexOn ℝ Set.univ f) (hba : f b < f a) (hb : UpperSemicontinuousAt f b)
    (hline : LowerSemicontinuousWithinAt (fun t : ℝ ↦ f (a + t • (a - b))) (Set.Iio 0) 0) :
    LowerSemicontinuousAt f a := by
  rw [← upperSemicontinuousAt_neg_iff]
  exact QuasiconcaveOn.upperSemicontinuousAt_of_lt_of_line (QuasiconvexOn.neg hf) (neg_lt_neg hba)
    (lowerSemicontinuousAt_neg_iff.mpr hb) (upperSemicontinuousWithinAt_neg_iff.mpr hline)

/-- On any real topological vector space, if `f` is quasiconvex on `E`, `f b < f a`, `f` is upper
semicontinuous at `b`, and `t ↦ f (a + t • (a - b))` is continuous at `0`, then `f` is continuous
at `a`. -/
theorem QuasiconvexOn.continuousAt_of_lt_of_upperSemicontinuousAt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconvexOn ℝ Set.univ f) (hba : f b < f a) (hb : UpperSemicontinuousAt f b)
    (hline : ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0) :
    ContinuousAt f a := by
  rw [← continuousAt_neg_iff]
  exact QuasiconcaveOn.continuousAt_of_lt_of_lowerSemicontinuousAt_of_line (QuasiconvexOn.neg hf)
    (neg_lt_neg hba) (lowerSemicontinuousAt_neg_iff.mpr hb) hline.neg

/-- On any real topological vector space, if `f` is quasiconvex on `E`, `f b < f a`, `f` is
continuous at `b`, and `t ↦ f (a + t • (a - b))` is continuous at `0`, then `f` is continuous at
`a`. -/
theorem QuasiconvexOn.continuousAt_of_lt_of_line {f : E → ℝ} {a b : E}
    (hf : QuasiconvexOn ℝ Set.univ f) (hba : f b < f a) (hb : ContinuousAt f b)
    (hline : ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0) :
    ContinuousAt f a :=
  QuasiconvexOn.continuousAt_of_lt_of_upperSemicontinuousAt_of_line hf hba
    hb.upperSemicontinuousAt hline

/-- On any real topological vector space, if `f` is quasiconvex on `E`, `f b < f a`, and `f` is
continuous at `b`, then `f` is continuous at `a` if and only if `t ↦ f (a + t • (a - b))` is
continuous at `0`. -/
theorem QuasiconvexOn.continuousAt_iff_line_of_lt {f : E → ℝ} {a b : E}
    (hf : QuasiconvexOn ℝ Set.univ f) (hba : f b < f a) (hb : ContinuousAt f b) :
    ContinuousAt f a ↔ ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0 := by
  rw [← continuousAt_neg_iff,
    QuasiconcaveOn.continuousAt_iff_line_of_lt (QuasiconvexOn.neg hf) (neg_lt_neg hba) hb.neg]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

end LinePropagation

/-! ### 3. Finite-Dimensional Directional and Basis Continuity Characterizations -/

section FiniteDimensional

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional Hausdorff real topological vector space, if `f` is quasiconcave on `E`
and `t ↦ f (a + t • v i)` is lower semicontinuous at `0` for every element of an `ℝ`-basis `v`,
then `f` is lower semicontinuous at `a`. -/
theorem QuasiconcaveOn.lowerSemicontinuousAt_of_basis_line {ι : Type*} {f : E → ℝ} {a : E}
    (hf : QuasiconcaveOn ℝ Set.univ f) (v : Module.Basis ι ℝ E)
    (hv : ∀ i, LowerSemicontinuousAt (fun t : ℝ ↦ f (a + t • v i)) 0) :
    LowerSemicontinuousAt f a := by
  classical
  have hfin : Finite ι := Module.Finite.finite_basis v
  let _ : Fintype ι := Fintype.ofFinite ι
  intro c hc
  set U : Set E := {z : E | c < f (a + z)}
  have hU_conv : Convex ℝ U := by simpa [U] using (hf.convex_gt c).translate_preimage_right a
  have h0U : (0 : E) ∈ U := by simpa [U] using hc
  have hδ_ex : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ δ • v i ∈ U ∧ (-δ) • v i ∈ U := fun i ↦ by
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hv i c (by simpa using hc))
    refine ⟨r / 2, half_pos hr_pos, hr ?_, hr ?_⟩ <;>
      · rw [Real.dist_eq, sub_zero]; try rw [abs_neg]
        rw [abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos
  choose δ hδ_pos hδ_mem hδ_neg_mem using hδ_ex
  let L : E ≃L[ℝ] ι → ℝ := v.equivFunL
  let φ : E → ℝ := fun x ↦ ∑ i : ι, |L (x - a) i| / δ i
  have hφ_cont : Continuous φ := by fun_prop
  have hφa : φ a < 1 := by simp [φ]
  filter_upwards [(isOpen_Iio.preimage hφ_cont).mem_nhds hφa] with x hx
  let z : E := x - a
  let α : ι → ℝ := L z
  have hz_sum : ∑ i : ι, |α i| / δ i ≤ 1 := le_of_lt hx
  let W : Option ι → ℝ := fun o ↦
    match o with
    | none => 1 - ∑ i : ι, |α i| / δ i
    | some i => |α i| / δ i
  let P : Option ι → E := fun o ↦
    match o with
    | none => 0
    | some i => if 0 ≤ α i then δ i • v i else (-δ i) • v i
  have hW_nonneg : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ W o := by
    rintro (_ | i) _
    · exact sub_nonneg.mpr hz_sum
    · exact div_nonneg (abs_nonneg _) (hδ_pos i).le
  have hW_sum : ∑ o : Option ι, W o = 1 := by rw [Fintype.sum_option]; exact sub_add_cancel 1 _
  have hP_mem : ∀ o ∈ (Finset.univ : Finset (Option ι)), P o ∈ U := by
    rintro (_ | i) _
    · exact h0U
    · change (if 0 ≤ α i then δ i • v i else (-δ i) • v i) ∈ U
      split_ifs
      · exact hδ_mem i
      · exact hδ_neg_mem i
  have hWP_eq : ∑ o : Option ι, W o • P o = z := by
    rw [Fintype.sum_option]
    change (1 - ∑ i : ι, |α i| / δ i) • (0 : E) +
      ∑ i : ι, (|α i| / δ i) • (if 0 ≤ α i then δ i • v i else (-δ i) • v i) = z
    rw [smul_zero, zero_add]
    have hterm : ∀ i : ι,
        (|α i| / δ i) • (if 0 ≤ α i then δ i • v i else (-δ i) • v i) = α i • v i := by
      intro i
      split_ifs with hsign
      · rw [abs_of_nonneg hsign, smul_smul, div_mul_cancel₀ _ (hδ_pos i).ne']
      · push Not at hsign
        rw [abs_of_neg hsign, smul_smul]
        have hmul : -α i / δ i * -δ i = α i := by field_simp [(hδ_pos i).ne']
        rw [hmul]
    simp_rw [hterm]
    exact v.sum_equivFun z
  have hzU : z ∈ U := hWP_eq ▸ hU_conv.sum_mem hW_nonneg hW_sum hP_mem
  simpa [U, z] using hzU

/-- Dual basis-line criterion for upper semicontinuity of quasiconvex functions on a
finite-dimensional Hausdorff real topological vector space. -/
theorem QuasiconvexOn.upperSemicontinuousAt_of_basis_line {ι : Type*} {f : E → ℝ} {a : E}
    (hf : QuasiconvexOn ℝ Set.univ f) (v : Module.Basis ι ℝ E)
    (hv : ∀ i, UpperSemicontinuousAt (fun t : ℝ ↦ f (a + t • v i)) 0) :
    UpperSemicontinuousAt f a := by
  rw [← lowerSemicontinuousAt_neg_iff]
  exact QuasiconcaveOn.lowerSemicontinuousAt_of_basis_line (QuasiconvexOn.neg hf) v fun i ↦
    lowerSemicontinuousAt_neg_iff.mpr (hv i)

/-- In a finite-dimensional Hausdorff real topological vector space, if `C` is convex,
`a ∈ closure C`, and `C \ {a}` is nonempty, then there exists a nonzero direction `d` such that
`a + t • d ∈ C` for every `t ∈ (0, 1)`. -/
theorem Convex.exists_ray_subset_of_mem_closure {C : Set E} {a : E}
    (hC : Convex ℝ C) (ha : a ∈ closure C) (hne : (C \ {a}).Nonempty) :
    ∃ d : E, d ≠ 0 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, a + t • d ∈ C := by
  let C₀ : Set E := (Homeomorph.addLeft a) ⁻¹' C
  have hC₀_conv : Convex ℝ C₀ := hC.translate_preimage_right a
  have h0_cl : (0 : E) ∈ closure C₀ := by
    rw [← (Homeomorph.addLeft a).preimage_closure]
    change a + 0 ∈ closure C
    simpa using ha
  obtain ⟨y₀, hy₀C, hy₀a⟩ := hne
  let z₀ : E := y₀ - a
  have hz₀_mem : z₀ ∈ C₀ := by change a + (y₀ - a) ∈ C; simpa [add_sub_cancel] using hy₀C
  have hz₀_ne : z₀ ≠ 0 := sub_ne_zero.mpr hy₀a
  let V : Submodule ℝ E := Submodule.span ℝ C₀
  let S : Set V := ((↑) : V → E) ⁻¹' C₀
  have hS_conv : Convex ℝ S := hC₀_conv.linear_preimage V.subtype
  have hS_img : ((↑) : V → E) '' S = C₀ := by
    ext x
    simp only [S, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Submodule.subset_span hx, hx⟩⟩
  have h0S_cl : (0 : V) ∈ closure S := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    change (0 : E) ∈ closure (((↑) : V → E) '' S)
    rwa [hS_img]
  let v₀ : V := ⟨z₀, Submodule.subset_span hz₀_mem⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hz₀_ne (congrArg Subtype.val h)
  have hS_span : Submodule.span ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_span : (v : E) ∈ Submodule.span ℝ (V.subtype '' S) := by
      simp [V.coe_subtype, hS_img]
    rw [← Submodule.map_span V.subtype S] at hv_span
    obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv_span
    exact Subtype.ext huv ▸ hu
  let k : ℕ := Module.finrank ℝ V
  let e : V ≃L[ℝ] Fin k → ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let K : Set (Fin k → ℝ) := e '' S
  have hK_conv : Convex ℝ K := hS_conv.linear_image e.toLinearMap
  have h0K_cl : (0 : Fin k → ℝ) ∈ closure K :=
    image_closure_subset_closure_image e.continuous ⟨0, h0S_cl, map_zero e⟩
  let w₀ : Fin k → ℝ := e v₀
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ hv₀_ne (e.injective (h.trans (map_zero e).symm))
  have hK_span : Submodule.span ℝ K = ⊤ := by
    rw [show K = e.toLinearMap '' S from rfl, ← Submodule.map_span, hS_span,
      Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  have hK_aff : affineSpan ℝ K = ⊤ := by
    have hA_closed : IsClosed (affineSpan ℝ K : Set (Fin k → ℝ)) :=
      (affineSpan ℝ K).isClosed_of_finiteDimensional
    have h0A : (0 : Fin k → ℝ) ∈ affineSpan ℝ K :=
      (hA_closed.closure_subset_iff.mpr (subset_affineSpan ℝ K)) h0K_cl
    have hdir : (affineSpan ℝ K).direction = ⊤ := by
      rw [eq_top_iff, ← hK_span, Submodule.span_le]
      intro w hw
      simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hw) h0A
    rw [eq_top_iff]
    intro x _
    have hx_dir : x -ᵥ (0 : Fin k → ℝ) ∈ (affineSpan ℝ K).direction := by rw [hdir]; trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx_dir h0A
  obtain ⟨p, hp_int⟩ := hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hK_aff
  by_cases hp0 : p = 0
  · subst hp0
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let q : Fin k → ℝ := (r / (2 * ‖w₀‖)) • w₀
    have hq_ne : q ≠ 0 := smul_ne_zero (by positivity) hw₀_ne
    let dV : V := e.symm q
    have hedV : e dV = q := e.apply_symm_apply q
    refine ⟨(dV : E), ?_, ?_⟩
    · intro hd0
      have hdV0 : dV = 0 := Subtype.ext (by simpa using hd0)
      exact hq_ne (hedV.symm.trans (by rw [hdV0, map_zero]))
    · intro t ht
      have htq_mem : t • q ∈ K := by
        refine hr_ball ?_
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        have hq_norm : ‖q‖ = r / 2 := by
          dsimp [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp [hw₀_norm_pos.ne']
        rw [hq_norm]; nlinarith [ht.2, hr_pos]
      obtain ⟨u, huS, hu_eq⟩ := htq_mem
      have hu_dV : u = t • dV := e.injective (by rw [hu_eq, map_smul, hedV])
      have htdV_mem : t • dV ∈ S := hu_dV ▸ huS
      exact htdV_mem
  · let dV : V := e.symm p
    have hedV : e dV = p := e.apply_symm_apply p
    refine ⟨(dV : E), ?_, ?_⟩
    · intro hd0
      have hdV0 : dV = 0 := Subtype.ext (by simpa using hd0)
      exact hp0 (hedV.symm.trans (by rw [hdV0, map_zero]))
    · intro t ht
      have htp_int : t • p ∈ interior K := by
        simpa using hK_conv.combo_interior_closure_mem_interior hp_int h0K_cl ht.1
          (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
      obtain ⟨u, huS, hu_eq⟩ := interior_subset htp_int
      have hu_dV : u = t • dV := e.injective (by rw [hu_eq, map_smul, hedV])
      have htdV_mem : t • dV ∈ S := hu_dV ▸ huS
      exact htdV_mem

/-- On a finite-dimensional Hausdorff real topological vector space, if `f` is quasiconcave on `E`
and `t ↦ f (a + t • b)` is upper semicontinuous within `(0, ∞)` at `0` for every direction `b : E`,
then `f` is upper semicontinuous at `a`. -/
theorem QuasiconcaveOn.upperSemicontinuousAt_of_forall_ray {f : E → ℝ} {a : E}
    (hf : QuasiconcaveOn ℝ Set.univ f)
    (hray : ∀ b : E, UpperSemicontinuousWithinAt (fun t : ℝ ↦ f (a + t • b)) (Set.Ioi 0) 0) :
    UpperSemicontinuousAt f a := by
  intro c hc
  let c' : ℝ := (f a + c) / 2
  have hc'_gt : f a < c' := by dsimp [c']; linarith
  have hc'_lt : c' < c := by dsimp [c']; linarith
  let C : Set E := {x : E | c' ≤ f x}
  have hC_conv : Convex ℝ C := by simpa [C] using hf c'
  have ha_not_C : a ∉ C := not_le.mpr hc'_gt
  have ha_not_cl : a ∉ closure C := by
    intro ha_cl
    have hC_ne : C.Nonempty := by
      by_contra h_emp
      rw [not_nonempty_iff_eq_empty.mp h_emp, closure_empty] at ha_cl
      exact ha_cl
    obtain ⟨y, hyC⟩ := hC_ne
    have hne : (C \ {a}).Nonempty := ⟨y, hyC, fun hya ↦ ha_not_C (hya ▸ hyC)⟩
    obtain ⟨d, _, hd_ray⟩ := Convex.exists_ray_subset_of_mem_closure hC_conv ha_cl hne
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hray d c' (by simpa using hc'_gt)))
    let t₀ : ℝ := min (r / 2) (1 / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr_pos) (by norm_num)
    have ht₀_lt_one : t₀ < 1 := (min_le_right (r / 2) (1 / 2)).trans_lt (by norm_num)
    have ht₀_lt_c' : f (a + t₀ • d) < c' := by
      refine hr (y := t₀) ?_ ht₀_pos
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)
    exact not_le_of_gt ht₀_lt_c' (hd_ray t₀ ⟨ht₀_pos, ht₀_lt_one⟩)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ha_not_cl] with x hx
  exact (lt_of_not_ge fun hxC ↦ hx (subset_closure hxC)).trans hc'_lt

/-- Dual all-ray criterion for lower semicontinuity of quasiconvex functions on a
finite-dimensional Hausdorff real topological vector space. -/
theorem QuasiconvexOn.lowerSemicontinuousAt_of_forall_ray {f : E → ℝ} {a : E}
    (hf : QuasiconvexOn ℝ Set.univ f)
    (hray : ∀ b : E, LowerSemicontinuousWithinAt (fun t : ℝ ↦ f (a + t • b)) (Set.Ioi 0) 0) :
    LowerSemicontinuousAt f a := by
  rw [← upperSemicontinuousAt_neg_iff]
  exact QuasiconcaveOn.upperSemicontinuousAt_of_forall_ray (QuasiconvexOn.neg hf) fun b ↦
    upperSemicontinuousWithinAt_neg_iff.mpr (hray b)

/-- On a finite-dimensional Hausdorff real topological vector space, a quasiconcave function
`f : E → ℝ` is continuous at `a` if and only if `t ↦ f (a + t • b)` is continuous at `0` for every
direction `b : E`. -/
theorem QuasiconcaveOn.continuousAt_iff_forall_line {f : E → ℝ} {a : E}
    (hf : QuasiconcaveOn ℝ Set.univ f) :
    ContinuousAt f a ↔ ∀ b : E, ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 := by
  refine ⟨fun ha b ↦ ?_, fun hline ↦ ?_⟩
  · have hcurve : Continuous (fun t : ℝ ↦ a + t • b) := by fun_prop
    have ha' : ContinuousAt f (a + (0 : ℝ) • b) := by simpa using ha
    exact ContinuousAt.comp (f := fun t : ℝ ↦ a + t • b) ha' hcurve.continuousAt
  · let v := Module.Basis.ofVectorSpace ℝ E
    exact continuousAt_iff_lower_upperSemicontinuousAt.mpr
      ⟨QuasiconcaveOn.lowerSemicontinuousAt_of_basis_line hf v fun i ↦
          (hline (v i)).lowerSemicontinuousAt,
        QuasiconcaveOn.upperSemicontinuousAt_of_forall_ray hf fun b ↦
          (hline b).upperSemicontinuousAt.semicontinuousWithinAt (Set.Ioi 0)⟩

/-- On a finite-dimensional Hausdorff real topological vector space, a quasiconvex function
`f : E → ℝ` is continuous at `a` if and only if `t ↦ f (a + t • b)` is continuous at `0` for every
direction `b : E`. -/
theorem QuasiconvexOn.continuousAt_iff_forall_line {f : E → ℝ} {a : E}
    (hf : QuasiconvexOn ℝ Set.univ f) :
    ContinuousAt f a ↔ ∀ b : E, ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 := by
  rw [← continuousAt_neg_iff, QuasiconcaveOn.continuousAt_iff_forall_line (QuasiconvexOn.neg hf)]
  exact forall_congr' fun b ↦ ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

end FiniteDimensional

section ConcreteSpaces

/-- Directional characterization of continuity for quasiconcave functions on `Fin n → ℝ`. -/
theorem QuasiconcaveOn.continuousAt_pi_iff_forall_line {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a : Fin n → ℝ} (hf : QuasiconcaveOn ℝ Set.univ f) :
    ContinuousAt f a ↔ ∀ b : Fin n → ℝ, ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 :=
  QuasiconcaveOn.continuousAt_iff_forall_line hf

/-- Directional characterization of continuity for quasiconvex functions on `Fin n → ℝ`. -/
theorem QuasiconvexOn.continuousAt_pi_iff_forall_line {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a : Fin n → ℝ} (hf : QuasiconvexOn ℝ Set.univ f) :
    ContinuousAt f a ↔ ∀ b : Fin n → ℝ, ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 :=
  QuasiconvexOn.continuousAt_iff_forall_line hf

/-- Directional characterization of continuity for quasiconcave functions on
`EuclideanSpace ℝ (Fin n)`. -/
theorem QuasiconcaveOn.continuousAt_euclideanSpace_iff_forall_line {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : QuasiconcaveOn ℝ Set.univ f) : ContinuousAt f a ↔
      ∀ b : EuclideanSpace ℝ (Fin n), ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 :=
  QuasiconcaveOn.continuousAt_iff_forall_line hf

/-- Directional characterization of continuity for quasiconvex functions on
`EuclideanSpace ℝ (Fin n)`. -/
theorem QuasiconvexOn.continuousAt_euclideanSpace_iff_forall_line {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : QuasiconvexOn ℝ Set.univ f) : ContinuousAt f a ↔
      ∀ b : EuclideanSpace ℝ (Fin n), ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 :=
  QuasiconvexOn.continuousAt_iff_forall_line hf

end ConcreteSpaces

/-! ### 4. Sharpness and Benchmark Witnesses -/

namespace Convex
noncomputable section

private lemma quasiconcaveOn_ite_one_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {P : E → Prop} [DecidablePred P] (hP : Convex ℝ {x : E | P x}) :
    QuasiconcaveOn ℝ Set.univ (fun x ↦ if P x then (1 : ℝ) else 0) := fun r ↦ by
  by_cases hr0 : r ≤ 0
  · convert convex_univ (𝕜 := ℝ) (E := E) using 1
    ext x; simp only [mem_ofPred_eq, mem_univ, true_and, iff_true]; split_ifs <;> linarith
  · push Not at hr0
    by_cases hr1 : r ≤ 1
    · convert hP using 1
      ext x; simp only [mem_ofPred_eq, mem_univ, true_and]
      split_ifs with hx
      · exact ⟨fun _ ↦ hx, fun _ ↦ hr1⟩
      · exact ⟨fun h ↦ False.elim (not_le_of_gt hr0 h), fun h ↦ False.elim (hx h)⟩
    · push Not at hr1
      convert convex_empty (𝕜 := ℝ) (E := E) using 1
      ext x
      simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false]
      split_ifs <;> linarith

private lemma not_continuousAt_of_zero_of_forall_pos {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {a : E} (ha : f a = 0)
    (hex : ∀ r : ℝ, 0 < r → ∃ x : E, dist x a < r ∧ f x = 1) :
    ¬ ContinuousAt f a := by
  intro hcont
  have hev : ∀ᶠ x in 𝓝 a, f x < 1 / 2 :=
    hcont.eventually (Iio_mem_nhds (by linarith : f a < 1 / 2))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨x, hx_dist, hx_val⟩ := hex r hr_pos
  linarith [hr hx_dist]

/-- The radial decay profile `x ↦ 1 / (1 + ‖x‖)` on `EuclideanSpace ℝ (Fin 2)` is quasiconcave on
`Set.univ`. -/
theorem quasiconcaveOn_inv_one_add_norm :
    QuasiconcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / (1 + ‖x‖)) := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ max ‖x‖ ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max ‖x‖ ‖y‖ + b * max ‖x‖ ‖y‖ := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
      _ = max ‖x‖ ‖y‖ := by rw [← add_mul, hab, one_mul]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact (min_le_right _ _).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith [max_eq_right hxy]))
  · exact (min_le_left _ _).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith [max_eq_left hyx]))

/-- Strict open-segment quasiconcavity of `x ↦ 1 / (1 + ‖x‖)` on `EuclideanSpace ℝ (Fin 2)`:
for any distinct points `x ≠ y` and `t ∈ (0, 1)`, `min (g x) (g y) < g (t • x + (1 - t) • y)`. -/
theorem strict_open_min_lt_inv_one_add_norm {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    min ((1 : ℝ) / (1 + ‖x‖)) ((1 : ℝ) / (1 + ‖y‖)) <
      (1 : ℝ) / (1 + ‖t • x + (1 - t) • y‖) := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hpara : ‖t • x + (1 - t) • y‖ ^ 2 + t * (1 - t) * ‖x - y‖ ^ 2 =
      t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos ht1, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hpos3 : 0 < t * (1 - t) * ‖x - y‖ ^ 2 := mul_pos (mul_pos ht0 ht1) hdiff_pos
  rcases le_total ‖x‖ ‖y‖ with hxy_norm | hyx_norm
  · have hsq_le : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg] using hxy_norm)
    have ht_le : t * ‖x‖ ^ 2 ≤ t * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_le ht0.le
    have hsq_lt : ‖t • x + (1 - t) • y‖ ^ 2 < ‖y‖ ^ 2 := by linarith
    have hnorm_lt : ‖t • x + (1 - t) • y‖ < ‖y‖ := by nlinarith [norm_nonneg y]
    exact (min_le_right _ _).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  · have hsq_le : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg] using hyx_norm)
    have ht1_le : (1 - t) * ‖y‖ ^ 2 ≤ (1 - t) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le ht1.le
    have hsq_lt : ‖t • x + (1 - t) • y‖ ^ 2 < ‖x‖ ^ 2 := by linarith
    have hnorm_lt : ‖t • x + (1 - t) • y‖ < ‖x‖ := by nlinarith [norm_nonneg x]
    exact (min_le_left _ _).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- The radial decay profile `x ↦ 1 / (1 + ‖x‖)` on `EuclideanSpace ℝ (Fin 2)` is continuous. -/
theorem continuous_inv_one_add_norm :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / (1 + ‖x‖)) :=
  continuous_const.div (continuous_const.add continuous_norm) fun x ↦ by positivity

/-- The radial decay profile `x ↦ 1 / (1 + ‖x‖)` on `EuclideanSpace ℝ (Fin 2)` is not concave on
`Set.univ`. -/
theorem not_concaveOn_inv_one_add_norm :
    ¬ ConcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / (1 + ‖x‖)) := by
  intro hconc
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu₀_norm : ‖u₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • u₀
  have he₀_norm : ‖e₀‖ = 2 := by rw [norm_smul, hu₀_norm, Real.norm_eq_abs]; norm_num
  have hmid_norm : ‖(1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • e₀‖ = 1 := by
    rw [smul_zero, zero_add, norm_smul, he₀_norm, Real.norm_eq_abs]; norm_num
  have hineq := hconc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (mem_univ e₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  rw [norm_zero, he₀_norm, hmid_norm] at hineq
  norm_num at hineq

/-- Indicator of the strict parabolic epigraph `{p : ℝ × ℝ | p.1 ^ 2 < p.2}`. -/
@[expose] def strictEpigraphSqIndicator (p : ℝ × ℝ) : ℝ := if p.1 ^ 2 < p.2 then 1 else 0

/-- Definitional expansion of `PaperLib.Convex.strictEpigraphSqIndicator`. -/
theorem strictEpigraphSqIndicator_def :
    strictEpigraphSqIndicator = fun p : ℝ × ℝ ↦ if p.1 ^ 2 < p.2 then 1 else 0 := rfl

@[simp, grind =] theorem strictEpigraphSqIndicator_apply (p : ℝ × ℝ) :
    strictEpigraphSqIndicator p = if p.1 ^ 2 < p.2 then 1 else 0 := rfl

/-- `PaperLib.Convex.strictEpigraphSqIndicator` is quasiconcave on `ℝ × ℝ`. -/
theorem quasiconcaveOn_strictEpigraphSqIndicator :
    QuasiconcaveOn ℝ Set.univ strictEpigraphSqIndicator := by
  refine quasiconcaveOn_ite_one_zero fun p hp q hq u v hu hv huv ↦ ?_
  change (u * p.1 + v * q.1) ^ 2 < u * p.2 + v * q.2
  change p.1 ^ 2 < p.2 at hp; change q.1 ^ 2 < q.2 at hq
  have hdiff : u * p.1 ^ 2 + v * q.1 ^ 2 - (u * p.1 + v * q.1) ^ 2 = u * v * (p.1 - q.1) ^ 2 := by
    calc
      u * p.1 ^ 2 + v * q.1 ^ 2 - (u * p.1 + v * q.1) ^ 2
          = (u + v) * (u * p.1 ^ 2 + v * q.1 ^ 2) - (u * p.1 + v * q.1) ^ 2 := by rw [huv, one_mul]
      _ = u * v * (p.1 - q.1) ^ 2 := by ring
  have hsq : (u * p.1 + v * q.1) ^ 2 ≤ u * p.1 ^ 2 + v * q.1 ^ 2 := by
    nlinarith [sq_nonneg (p.1 - q.1), mul_nonneg hu hv]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv; subst huv; exact hsq.trans_lt (by simpa using hq)
  · exact hsq.trans_lt
      (by linarith [mul_le_mul_of_nonneg_left hq.le hv, mul_lt_mul_of_pos_left hp hu_pos])

/-- `PaperLib.Convex.strictEpigraphSqIndicator` is continuous at `(1, 0)`. -/
theorem continuousAt_strictEpigraphSqIndicator_one_zero :
    ContinuousAt strictEpigraphSqIndicator (1, 0) := by
  have hopen : IsOpen {p : ℝ × ℝ | p.2 < p.1 ^ 2} := isOpen_lt continuous_snd (continuous_fst.pow 2)
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.2 < p.1 ^ 2} := by norm_num
  refine (continuousAt_const (y := (0 : ℝ))).congr ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact (ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_gt hp h)).symm

/-- The restriction of `PaperLib.Convex.strictEpigraphSqIndicator` to the line joining `(0, 0)` and
`(1, 0)` is continuous at `0`. -/
theorem continuousAt_line_strictEpigraphSqIndicator_zero_one_zero :
    ContinuousAt (fun t : ℝ ↦ strictEpigraphSqIndicator ((0, 0) + t • ((0, 0) - (1, 0)))) 0 := by
  have hzero : (fun t : ℝ ↦ strictEpigraphSqIndicator ((0, 0) + t • ((0, 0) - (1, 0)))) =
      fun _ ↦ 0 := by
    ext t
    simp only [strictEpigraphSqIndicator_apply, Prod.mk_sub_mk, sub_zero, zero_sub, Prod.smul_mk,
      smul_eq_mul, mul_neg, mul_one, mul_zero, Prod.mk_add_mk, zero_add]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge (sq_nonneg (-t)) h)
  rw [hzero]; exact continuousAt_const

/-- `PaperLib.Convex.strictEpigraphSqIndicator` takes equal values at `(0, 0)` and `(1, 0)`,
showing that `f a < f b` cannot be weakened to `f a ≤ f b` in
`PaperLib.QuasiconcaveOn.continuousAt_of_lt_of_line`. -/
theorem strictEpigraphSqIndicator_zero_eq_one_zero :
    strictEpigraphSqIndicator (0, 0) = strictEpigraphSqIndicator (1, 0) := by
  norm_num [strictEpigraphSqIndicator_apply]

/-- `PaperLib.Convex.strictEpigraphSqIndicator` is discontinuous at `(0, 0)`. -/
theorem not_continuousAt_strictEpigraphSqIndicator_zero :
    ¬ ContinuousAt strictEpigraphSqIndicator (0, 0) := by
  refine not_continuousAt_of_zero_of_forall_pos (by norm_num [strictEpigraphSqIndicator_apply])
    fun r hr_pos ↦ ⟨(0, r / 2), ?_, by simp [strictEpigraphSqIndicator_apply, half_pos hr_pos]⟩
  rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos),
    max_eq_right (half_pos hr_pos).le]
  exact half_lt_self hr_pos

/-- Indicator of the open positive quadrant `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}`. -/
@[expose] def openQuadrantIndicator (p : ℝ × ℝ) : ℝ := if 0 < p.1 ∧ 0 < p.2 then 1 else 0

/-- Definitional expansion of `PaperLib.Convex.openQuadrantIndicator`. -/
theorem openQuadrantIndicator_def :
    openQuadrantIndicator = fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then 1 else 0 := rfl

@[simp, grind =] theorem openQuadrantIndicator_apply (p : ℝ × ℝ) :
    openQuadrantIndicator p = if 0 < p.1 ∧ 0 < p.2 then 1 else 0 := rfl

/-- `PaperLib.Convex.openQuadrantIndicator` is quasiconcave on `ℝ × ℝ`. -/
theorem quasiconcaveOn_openQuadrantIndicator :
    QuasiconcaveOn ℝ Set.univ openQuadrantIndicator := by
  refine quasiconcaveOn_ite_one_zero fun p hp q hq u v hu hv huv ↦ ?_
  change 0 < u * p.1 + v * q.1 ∧ 0 < u * p.2 + v * q.2
  change 0 < p.1 ∧ 0 < p.2 at hp; change 0 < q.1 ∧ 0 < q.2 at hq
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv; subst huv; simpa using hq
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos hu_pos hp.1) (mul_nonneg hv hq.1.le),
      add_pos_of_pos_of_nonneg (mul_pos hu_pos hp.2) (mul_nonneg hv hq.2.le)⟩

/-- `PaperLib.Convex.openQuadrantIndicator` is continuous along the first coordinate axis at `0`. -/
theorem continuousAt_openQuadrantIndicator_smul_fst :
    ContinuousAt (fun t : ℝ ↦ openQuadrantIndicator (t • (1, 0))) 0 := by
  rw [show (fun t : ℝ ↦ openQuadrantIndicator (t • (1, 0))) = fun _ ↦ 0 by ext; simp]
  exact continuousAt_const

/-- `PaperLib.Convex.openQuadrantIndicator` is continuous along the second coordinate axis at
`0`. -/
theorem continuousAt_openQuadrantIndicator_smul_snd :
    ContinuousAt (fun t : ℝ ↦ openQuadrantIndicator (t • (0, 1))) 0 := by
  rw [show (fun t : ℝ ↦ openQuadrantIndicator (t • (0, 1))) = fun _ ↦ 0 by ext; simp]
  exact continuousAt_const

/-- `PaperLib.Convex.openQuadrantIndicator` is lower semicontinuous at `(0, 0)`. -/
theorem lowerSemicontinuousAt_openQuadrantIndicator_zero :
    LowerSemicontinuousAt openQuadrantIndicator (0, 0) := by
  refine QuasiconcaveOn.lowerSemicontinuousAt_of_basis_line quasiconcaveOn_openQuadrantIndicator
    (Module.Basis.finTwoProd ℝ) fun i ↦ ?_
  fin_cases i
  · simpa using continuousAt_openQuadrantIndicator_smul_fst.lowerSemicontinuousAt
  · simpa using continuousAt_openQuadrantIndicator_smul_snd.lowerSemicontinuousAt

/-- `PaperLib.Convex.openQuadrantIndicator` is discontinuous at `(0, 0)`, showing that continuity
along a basis does not imply ambient continuity for quasiconcave functions. -/
theorem not_continuousAt_openQuadrantIndicator_zero :
    ¬ ContinuousAt openQuadrantIndicator (0, 0) := by
  refine not_continuousAt_of_zero_of_forall_pos (by simp [openQuadrantIndicator_apply])
    fun r hr_pos ↦ ⟨(r / 2, r / 2), ?_, by simp [openQuadrantIndicator_apply, half_pos hr_pos]⟩
  rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos), max_self]
  exact half_lt_self hr_pos

/-- Indicator of the punctured parabolic ridge `{p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 = p.1 ^ 2}`. -/
@[expose] def parabolicRidgeIndicator (p : ℝ × ℝ) : ℝ :=
  if p.1 ≠ 0 ∧ p.2 = p.1 ^ 2 then 1 else 0

/-- Definitional expansion of `PaperLib.Convex.parabolicRidgeIndicator`. -/
theorem parabolicRidgeIndicator_def :
    parabolicRidgeIndicator = fun p : ℝ × ℝ ↦ if p.1 ≠ 0 ∧ p.2 = p.1 ^ 2 then 1 else 0 := rfl

@[simp, grind =] theorem parabolicRidgeIndicator_apply (p : ℝ × ℝ) :
    parabolicRidgeIndicator p = if p.1 ≠ 0 ∧ p.2 = p.1 ^ 2 then 1 else 0 := rfl

/-- `PaperLib.Convex.parabolicRidgeIndicator` is continuous at `0` along every line `t ↦ t • b`
through the origin. -/
theorem continuousAt_parabolicRidgeIndicator_smul (b : ℝ × ℝ) :
    ContinuousAt (fun t : ℝ ↦ parabolicRidgeIndicator (t • b)) 0 := by
  by_cases hb1 : b.1 = 0
  · rw [show (fun t : ℝ ↦ parabolicRidgeIndicator (t • b)) = fun _ ↦ 0 by ext; simp [hb1]]
    exact continuousAt_const
  · by_cases hb2 : b.2 = 0
    · have hzero : (fun t : ℝ ↦ parabolicRidgeIndicator (t • b)) = fun _ ↦ 0 := by
        ext t; rw [parabolicRidgeIndicator_apply]; refine ite_eq_right_iff.mpr ?_
        rintro ⟨htb1, hsq⟩
        change t * b.1 ≠ 0 at htb1; change t * b.2 = (t * b.1) ^ 2 at hsq
        rw [hb2, mul_zero] at hsq; exact False.elim (pow_ne_zero 2 htb1 hsq.symm)
      rw [hzero]; exact continuousAt_const
    · have hrad : 0 < |b.2| / b.1 ^ 2 := div_pos (abs_pos.mpr hb2) (sq_pos_of_ne_zero hb1)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [parabolicRidgeIndicator_apply]; refine (ite_eq_right_iff.mpr ?_).symm
      rintro ⟨htb1, hsq⟩
      change t * b.1 ≠ 0 at htb1; change t * b.2 = (t * b.1) ^ 2 at hsq
      have hb2_eq : b.2 = t * b.1 ^ 2 := mul_left_cancel₀ (left_ne_zero_of_mul htb1) (by linarith)
      have hge : |b.2| / b.1 ^ 2 ≤ |t| := by
        rw [hb2_eq, abs_mul, abs_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb1)]
      exact False.elim (not_lt_of_ge hge ht)

/-- `PaperLib.Convex.parabolicRidgeIndicator` is not quasiconcave on `ℝ × ℝ`. -/
theorem not_quasiconcaveOn_parabolicRidgeIndicator :
    ¬ QuasiconcaveOn ℝ Set.univ parabolicRidgeIndicator := by
  intro hqc
  have hmin := (quasiconcaveOn_iff_min_le.mp hqc).2 (mem_univ ((1 : ℝ), (1 : ℝ)))
    (mem_univ ((-1 : ℝ), (1 : ℝ))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (1 : ℝ)) = (0, 1) by
    ext <;> norm_num] at hmin
  norm_num [parabolicRidgeIndicator_apply] at hmin

/-- `PaperLib.Convex.parabolicRidgeIndicator` is discontinuous at `(0, 0)`, showing that
`QuasiconcaveOn` is essential in `PaperLib.QuasiconcaveOn.continuousAt_iff_forall_line`. -/
theorem not_continuousAt_parabolicRidgeIndicator_zero :
    ¬ ContinuousAt parabolicRidgeIndicator (0, 0) := by
  refine not_continuousAt_of_zero_of_forall_pos (by simp [parabolicRidgeIndicator_apply]) ?_
  intro r hr_pos
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right (r / 2) (1 / 2)).trans_lt (by norm_num)
  refine ⟨(δ, δ ^ 2), ?_, by simp [parabolicRidgeIndicator_apply, hδ_pos.ne']⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hδ_pos,
    abs_of_pos (sq_pos_of_pos hδ_pos), max_eq_left (by nlinarith)]
  exact (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos)

end
end Convex
end PaperLib
