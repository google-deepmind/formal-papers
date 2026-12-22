/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NormedSpace.BregmanDistance
public import PaperLib.Analysis.NormedSpace.UniformSmoothness

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Uniform.Rpow

/-!
# Uniformly Convex Squared-Norm Inequalities and Lyapunov Functionals

This module develops Xu's $N$-term uniform convexity inequality for the squared norm on uniformly
convex real spaces, together with the generalized-projection Lyapunov functional
$\phi(x, y) = \|x\|^2 - 2\langle x, Jy \rangle + \|y\|^2$ on smooth real spaces, its dual
$N$-term convex-combination inequality on uniformly smooth spaces, convergence $\|x_i - y_i\| \to 0$
from $\phi(x_i, y_i) \to 0$ on bounded families in smooth uniformly convex spaces, Hilbert-space
specializations, and concrete witnesses on $\mathbb{R}$ and $\ell^\infty_2$.

## Main declarations

* `PaperLib.NormedSpace.exists_convex_sum_norm_sq_add_mul_le`,
  `PaperLib.NormedSpace.exists_convex_sum_norm_sq_add_mul_le_of_fin_lt`: Xu's $N$-term uniform
  convexity inequality for convex combinations in closed balls of a uniformly convex real space,
  with a continuous, strictly increasing, convex gauge function vanishing at `0`.
* `PaperLib.NormedSpace.lyapunovFunctional`: the Lyapunov functional
  $\phi(x, y) = \|x\|^2 - 2\langle x, Jy \rangle + \|y\|^2$ on smooth real seminormed spaces,
  together with `PaperLib.NormedSpace.lyapunovFunctional_def`,
  `PaperLib.NormedSpace.lyapunovFunctional_self`,
  `PaperLib.NormedSpace.lyapunovFunctional_eq_two_mul_bregmanDist`,
  `PaperLib.NormedSpace.lyapunovFunctional_nonneg`,
  `PaperLib.NormedSpace.sub_norm_sq_le_lyapunovFunctional`,
  `PaperLib.NormedSpace.lyapunovFunctional_le_add_norm_sq`,
  `PaperLib.NormedSpace.lyapunovFunctional_three_point`,
  `PaperLib.NormedSpace.lyapunovFunctional_zero_left`,
  `PaperLib.NormedSpace.lyapunovFunctional_zero_right`,
  `PaperLib.NormedSpace.continuous_lyapunovFunctional_left`,
  `PaperLib.NormedSpace.continuous_lyapunovFunctional_right`,
  `PaperLib.NormedSpace.tendsto_lyapunovFunctional`,
  `PaperLib.NormedSpace.tendsto_lyapunovFunctional_of_tendsto_dualityMap`, and
  `PaperLib.NormedSpace.lyapunovFunctional_le_of_dualityMap_eq_sum`.
* `PaperLib.NormedSpace.exists_convex_lyapunovFunctional_sum_le`: $N$-term strict convexity
  improvement for $\phi(p, \cdot)$ under convex combinations in the dual of a uniformly smooth
  real normed space.
* `PaperLib.NormedSpace.exists_strictMono_lyapunovFunctional_le`,
  `PaperLib.NormedSpace.tendsto_sub_zero_of_tendsto_lyapunovFunctional_zero_filter`,
  `PaperLib.NormedSpace.tendsto_sub_zero_of_tendsto_lyapunovFunctional_zero`: quantitative lower
  bound for $2\phi(x, y)$ in smooth uniformly convex spaces and norm-difference convergence from
  $\phi(x_i, y_i) \to 0$ under one-sided boundedness.
* `PaperLib.InnerProductSpace.lyapunovFunctional_eq`,
  `PaperLib.NormedSpace.lyapunovFunctional_real`, `PaperLib.NormedSpace.norm_sq_sum_le_real`,
  `PaperLib.NormedSpace.not_exists_pos_convex_sum_norm_sq_pi_fin_two`: inner-product specialization,
  positive witness on $\mathbb{R}$, and sharpness counterexample on $\ell^\infty_2$.

## References

* H.-K. Xu, *Inequalities in Banach spaces with applications*, Nonlinear Anal. **16** (1991),
  no. 12, 1127–1138.
* F. E. Browder, *Multi-valued monotone nonlinear mappings and duality mappings in Banach spaces*,
  Trans. Amer. Math. Soc. **118** (1965), 338–351.
* A. Beurling and A. E. Livingston, *A theorem on duality mappings in Banach spaces*, Ark. Mat.
  **4** (1962), no. 5, 405–411.
* J. Li, *The generalized projection operator on reflexive Banach spaces and its applications*,
  J. Math. Anal. Appl. **306** (2005), no. 1, 55–71.
* I. Cioranescu, *Geometry of Banach Spaces, Duality Mappings and Nonlinear Problems*, Springer,
  1990.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, Mathematical Surveys and Monographs, vol. 49, AMS, 2013.
* Markjoe O. Uba, *A viscosity-Halpern hybrid scheme for countable families of equilibrium and
  variational inequality problems*, arXiv:2606.03088 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology
open _root_.NormedSpace

namespace PaperLib

namespace NormedSpace

/-! ### Xu's $N$-term uniform convexity inequality -/

section XuInequality

private lemma norm_half_add_sq_le {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (u v : E) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have h1 : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (‖u‖ + ‖v‖) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_add_le u v) zero_le_two
  have h2 : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ ((‖u‖ + ‖v‖) / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ((‖u‖ + ‖v‖) / 2) ^ 2 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  exact h2.trans h3

private noncomputable def xuModulus (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (r s : ℝ) : ℝ :=
  sInf (insert (r ^ 2) {d | ∃ u v : E, ‖u‖ ≤ r ∧ ‖v‖ ≤ r ∧ s ≤ ‖u - v‖ ∧
    d = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2})

private lemma xuModulus_bddBelow (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (r s : ℝ) :
    BddBelow (insert (r ^ 2) {d | ∃ u v : E, ‖u‖ ≤ r ∧ ‖v‖ ≤ r ∧ s ≤ ‖u - v‖ ∧
      d = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2}) := by
  refine ⟨0, ?_⟩
  rintro d (rfl | ⟨u, v, -, -, -, rfl⟩)
  · exact sq_nonneg r
  · exact sub_nonneg.mpr (norm_half_add_sq_le u v)

private lemma xuModulus_nonneg (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (r s : ℝ) : 0 ≤ xuModulus E r s :=
  le_csInf (insert_nonempty _ _) fun d hd ↦ by
    rcases hd with rfl | ⟨u, v, -, -, -, rfl⟩
    · exact sq_nonneg r
    · exact sub_nonneg.mpr (norm_half_add_sq_le u v)

private lemma xuModulus_zero {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : xuModulus E r 0 = 0 := by
  refine le_antisymm ?_ (xuModulus_nonneg E r 0)
  refine csInf_le (xuModulus_bddBelow E r 0) (mem_insert_of_mem _ ⟨0, 0, ?_, ?_, ?_, ?_⟩)
  · simp [hr.le]
  · simp [hr.le]
  · simp
  · simp

private lemma monotone_xuModulus (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (r : ℝ) : Monotone (xuModulus E r) := by
  intro s₁ s₂ hs
  refine le_csInf (insert_nonempty _ _) fun d hd ↦ ?_
  refine csInf_le (xuModulus_bddBelow E r s₁) ?_
  rcases hd with rfl | ⟨u, v, hu, hv, huv, rfl⟩
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨u, v, hu, hv, hs.trans huv, rfl⟩

private lemma xuModulus_le_midpoint_deficit {E : Type*} [SeminormedAddCommGroup E]
    [_root_.NormedSpace ℝ E] {r : ℝ} {u v : E} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    xuModulus E r ‖u - v‖ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 :=
  csInf_le (xuModulus_bddBelow E r ‖u - v‖)
    (mem_insert_of_mem _ ⟨u, v, hu, hv, le_rfl, rfl⟩)

private lemma xuModulus_pos {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    [UniformConvexSpace E] {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < xuModulus E r s := by
  have hη : 0 < s ^ 2 / (2 * r ^ 2) := by positivity
  obtain ⟨δ, hδ, huc⟩ := TauCeti.exists_forall_norm_add_rpow_le (E := E) one_lt_two hη
  set c : ℝ := min (r ^ 2) (δ * s ^ 2 / 4)
  have hc : 0 < c := lt_min (sq_pos_of_pos hr) (by positivity)
  refine hc.trans_le (le_csInf (insert_nonempty _ _) ?_)
  rintro d (rfl | ⟨u, v, hu, hv, huv, rfl⟩)
  · exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    have hu2 : ‖u‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
    have hv2 : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
    have hsep : s ^ 2 / (2 * r ^ 2) * (‖u‖ ^ (2 : ℝ) + ‖v‖ ^ (2 : ℝ)) ≤ ‖u - v‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
      have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2 * r ^ 2 := by linarith
      have hs2 : s ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ hs.le huv 2
      have hmul := mul_le_mul_of_nonneg_left hsum hη.le
      have hcancel : s ^ 2 / (2 * r ^ 2) * (2 * r ^ 2) = s ^ 2 := by field_simp [hr.ne']
      linarith
    have hbound := huc u v hsep
    rw [Real.rpow_two, Real.rpow_two, Real.rpow_two,
      show (2 : ℝ) - 1 = (1 : ℝ) by norm_num, Real.rpow_one] at hbound
    have hmid : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = ‖u + v‖ ^ 2 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hlower : s ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have htri : s ≤ ‖u‖ + ‖v‖ := huv.trans (norm_sub_le u v)
      have hsq : s ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ hs.le htri 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    nlinarith

private lemma convexOn_norm_sq {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] :
    ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) := by
  simpa using TauCeti.convexOn_mul_norm_sq_add (E := E) convex_univ zero_le_two 0

private lemma xu_two_term {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r : ℝ} {u v : E} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖t • u + (1 - t) • v‖ ^ 2 ≤
      t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 - 2 * t * (1 - t) * xuModulus E r ‖u - v‖ := by
  have hhalf_le : ∀ {x y : E} {s : ℝ}, ‖x‖ ≤ r → ‖y‖ ≤ r → 0 ≤ s → s ≤ 1 / 2 →
      ‖s • x + (1 - s) • y‖ ^ 2 ≤
        s * ‖x‖ ^ 2 + (1 - s) * ‖y‖ ^ 2 - 2 * s * (1 - s) * xuModulus E r ‖x - y‖ := by
    intro x y s hx hy hs0 hs1
    have hcomb : s • x + (1 - s) • y = (2 * s) • ((1 / 2 : ℝ) • (x + y)) + (1 - 2 * s) • y := by
      rw [smul_add, smul_add, smul_smul, smul_smul, show 2 * s * (1 / 2 : ℝ) = s by ring]
      module
    have h2s : 0 ≤ 2 * s := by linarith
    have h12s : 0 ≤ 1 - 2 * s := by linarith
    have hconv := (convexOn_norm_sq (E := E)).2 (mem_univ ((1 / 2 : ℝ) • (x + y)))
      (mem_univ y) h2s h12s (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hcomb] at hconv
    have hdef := xuModulus_le_midpoint_deficit hx hy
    have hnn := xuModulus_nonneg E r ‖x - y‖
    have hgap : 2 * s * (1 - s) ≤ 2 * s := by nlinarith [sq_nonneg s]
    nlinarith [mul_le_mul_of_nonneg_right hgap hnn]
  rcases le_total t (1 / 2) with ht_half | ht_half
  · exact hhalf_le hu hv ht.1 ht_half
  · have hs := hhalf_le hv hu (sub_nonneg.mpr ht.2) (by linarith)
    rw [norm_sub_rev] at hs
    have hcomm : (1 - t) • v + (1 - (1 - t)) • u = t • u + (1 - t) • v := by
      rw [sub_sub_cancel, add_comm]
    rw [hcomm] at hs
    linarith

private lemma xu_sum_term {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r : ℝ} {N : ℕ} {x : Fin N → E} {w : Fin N → ℝ}
    (hx : ∀ k, ‖x k‖ ≤ r) (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    {i j : Fin N} (hij : i ≠ j) :
    ‖∑ k, w k • x k‖ ^ 2 ≤
      ∑ k, w k * ‖x k‖ ^ 2 - w i * w j * xuModulus E r ‖x i - x j‖ := by
  let s : Finset (Fin N) := {i, j}
  let t : Finset (Fin N) := Finset.univ \ s
  have hsum_w : w i + w j + ∑ k ∈ t, w k = 1 := by
    have hs := Finset.sum_sdiff (f := w) (Finset.subset_univ s)
    rw [Finset.sum_pair hij, add_comm] at hs
    exact hs.trans hw_sum
  have hsum_x : (w i • x i + w j • x j) + ∑ k ∈ t, w k • x k = ∑ k, w k • x k := by
    have hs := Finset.sum_sdiff (f := fun k ↦ w k • x k) (Finset.subset_univ s)
    rw [Finset.sum_pair hij, add_comm] at hs
    exact hs
  have hsum_sq : (w i * ‖x i‖ ^ 2 + w j * ‖x j‖ ^ 2) + ∑ k ∈ t, w k * ‖x k‖ ^ 2 =
      ∑ k, w k * ‖x k‖ ^ 2 := by
    have hs := Finset.sum_sdiff (f := fun k ↦ w k * ‖x k‖ ^ 2) (Finset.subset_univ s)
    rw [Finset.sum_pair hij, add_comm] at hs
    exact hs
  set W : ℝ := w i + w j
  have hW_nonneg : 0 ≤ W := add_nonneg (hw_nonneg i) (hw_nonneg j)
  rcases eq_or_lt_of_le hW_nonneg with hW0 | hW_pos
  · have hwi : w i = 0 := by linarith [hw_nonneg i, hw_nonneg j]
    have hconv := (convexOn_norm_sq (E := E)).map_sum_le (t := Finset.univ)
      (fun k _ ↦ hw_nonneg k) hw_sum (fun k _ ↦ mem_univ (x k))
    simpa [hwi, smul_eq_mul] using hconv
  · have ht_nonneg : 0 ≤ ∑ k ∈ t, w k := Finset.sum_nonneg fun k _ ↦ hw_nonneg k
    let u : E := (w i / W) • x i + (w j / W) • x j
    have hWu : W • u = w i • x i + w j • x j := by
      simp only [u, smul_add, smul_smul, mul_div_cancel₀ _ hW_pos.ne']
    have h2 := xu_two_term (hx i) (hx j) (t := w i / W)
      ⟨div_nonneg (hw_nonneg i) hW_nonneg, div_le_one_of_le₀ (by linarith [hw_nonneg j]) hW_nonneg⟩
    have h1sub : 1 - w i / W = w j / W := by
      field_simp [hW_pos.ne']
      simp [W]
    rw [h1sub] at h2
    have hWu_sq : W * ‖u‖ ^ 2 ≤
        w i * ‖x i‖ ^ 2 + w j * ‖x j‖ ^ 2 - w i * w j * xuModulus E r ‖x i - x j‖ := by
      have hmul := mul_le_mul_of_nonneg_left h2 hW_nonneg
      have ha : W * (w i / W * ‖x i‖ ^ 2 + w j / W * ‖x j‖ ^ 2 -
          2 * (w i / W) * (w j / W) * xuModulus E r ‖x i - x j‖) =
          w i * ‖x i‖ ^ 2 + w j * ‖x j‖ ^ 2 -
            (2 / W) * (w i * w j * xuModulus E r ‖x i - x j‖) := by
        field_simp [hW_pos.ne']
      have hcoef : 1 ≤ 2 / W := by
        rw [one_le_div hW_pos]
        linarith
      have hterm_nn : 0 ≤ w i * w j * xuModulus E r ‖x i - x j‖ :=
        mul_nonneg (mul_nonneg (hw_nonneg i) (hw_nonneg j)) (xuModulus_nonneg E r _)
      have hge : w i * w j * xuModulus E r ‖x i - x j‖ ≤
          (2 / W) * (w i * w j * xuModulus E r ‖x i - x j‖) :=
        le_mul_of_one_le_left hterm_nn hcoef
      change W * ‖u‖ ^ 2 ≤ _ at hmul
      linarith
    have hconv := (convexOn_norm_sq (E := E)).map_add_sum_le
      (fun k _ ↦ hw_nonneg k) hsum_w (fun k _ ↦ mem_univ (x k)) hW_nonneg (mem_univ u)
    simp only [smul_eq_mul] at hconv
    rw [hWu, hsum_x] at hconv
    linarith

private noncomputable def xuRegSlope (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (r s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ 2 * r then min s (xuModulus E r s / (2 * r))
  else min (2 * r) (xuModulus E r (2 * r) / (2 * r)) + (s - 2 * r)

private lemma xuRegSlope_of_nonpos {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r s : ℝ} (hs : s ≤ 0) : xuRegSlope E r s = 0 := by
  simp [xuRegSlope, hs]

private lemma xuRegSlope_of_pos_le {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r s : ℝ} (hs0 : 0 < s) (hsr : s ≤ 2 * r) :
    xuRegSlope E r s = min s (xuModulus E r s / (2 * r)) := by
  simp [xuRegSlope, hs0.not_ge, hsr]

private lemma xuRegSlope_of_gt {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r s : ℝ} (hr : 0 < r) (hsr : 2 * r < s) :
    xuRegSlope E r s = min (2 * r) (xuModulus E r (2 * r) / (2 * r)) + (s - 2 * r) := by
  have hs0 : 0 < s := by linarith
  simp [xuRegSlope, hs0.not_ge, hsr.not_ge]

private lemma monotone_xuRegSlope {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : Monotone (xuRegSlope E r) := by
  intro s₁ s₂ hs
  have h2r : 0 < 2 * r := by positivity
  have hnn : ∀ s, 0 ≤ xuModulus E r s / (2 * r) := fun s ↦
    div_nonneg (xuModulus_nonneg E r s) h2r.le
  rcases le_or_gt s₁ 0 with h1 | h1
  · rw [xuRegSlope_of_nonpos h1]
    rcases le_or_gt s₂ 0 with h2 | h2
    · rw [xuRegSlope_of_nonpos h2]
    · rcases le_or_gt s₂ (2 * r) with h2r' | h2r'
      · rw [xuRegSlope_of_pos_le h2 h2r']
        exact le_min h2.le (hnn s₂)
      · rw [xuRegSlope_of_gt hr h2r']
        exact add_nonneg (le_min h2r.le (hnn (2 * r))) (by linarith)
  · have h2 : 0 < s₂ := h1.trans_le hs
    rcases le_or_gt s₁ (2 * r) with h1r | h1r
    · rw [xuRegSlope_of_pos_le h1 h1r]
      rcases le_or_gt s₂ (2 * r) with h2r' | h2r'
      · rw [xuRegSlope_of_pos_le h2 h2r']
        exact min_le_min hs (div_le_div_of_nonneg_right (monotone_xuModulus E r hs) h2r.le)
      · rw [xuRegSlope_of_gt hr h2r']
        have h1m : min s₁ (xuModulus E r s₁ / (2 * r)) ≤
            min (2 * r) (xuModulus E r (2 * r) / (2 * r)) :=
          min_le_min h1r (div_le_div_of_nonneg_right (monotone_xuModulus E r h1r) h2r.le)
        linarith
    · have h2r' : 2 * r < s₂ := h1r.trans_le hs
      rw [xuRegSlope_of_gt hr h1r, xuRegSlope_of_gt hr h2r']
      linarith

private lemma xuRegSlope_nonneg {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ xuRegSlope E r s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [xuRegSlope_of_nonpos hs]
  · rw [← xuRegSlope_of_nonpos (E := E) (r := r) le_rfl]
    exact monotone_xuRegSlope hr hs.le

private lemma xuRegSlope_pos {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    [UniformConvexSpace E] {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < xuRegSlope E r s := by
  have h2r : 0 < 2 * r := by positivity
  rcases le_or_gt s (2 * r) with hsr | hsr
  · rw [xuRegSlope_of_pos_le hs hsr]
    exact lt_min hs (div_pos (xuModulus_pos hr hs) h2r)
  · rw [xuRegSlope_of_gt hr hsr]
    have hle : 0 ≤ min (2 * r) (xuModulus E r (2 * r) / (2 * r)) :=
      le_min h2r.le (div_nonneg (xuModulus_nonneg E r (2 * r)) h2r.le)
    linarith

private lemma xuRegSlope_le_div {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r s : ℝ} (hs0 : 0 < s) (hsr : s ≤ 2 * r) :
    xuRegSlope E r s ≤ xuModulus E r s / (2 * r) := by
  rw [xuRegSlope_of_pos_le hs0 hsr]
  exact min_le_right _ _

private noncomputable def xuReg (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (r t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, xuRegSlope E r s

private lemma continuous_xuReg {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : Continuous (xuReg E r) :=
  intervalIntegral.continuous_primitive (fun _ _ ↦ (monotone_xuRegSlope hr).intervalIntegrable) 0

private lemma xuReg_zero (E : Type*) [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] (r : ℝ) :
    xuReg E r 0 = 0 := by
  simp [xuReg]

private lemma strictMonoOn_xuReg {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    [UniformConvexSpace E] {r : ℝ} (hr : 0 < r) : StrictMonoOn (xuReg E r) (Set.Ici 0) := by
  intro a ha b _hb hab
  have hmono := monotone_xuRegSlope (E := E) hr
  have hint : ∀ u v, IntervalIntegrable (xuRegSlope E r) MeasureTheory.volume u v :=
    fun _ _ ↦ hmono.intervalIntegrable
  have hdiff : xuReg E r b - xuReg E r a = ∫ s in a..b, xuRegSlope E r s := by
    dsimp only [xuReg]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)]
  let m : ℝ := (a + b) / 2
  have hm : m = (a + b) / 2 := rfl
  have ham : a ≤ m := by linarith [hm]
  have hmb : m ≤ b := by linarith [hm]
  have hm_pos : 0 < m := by
    have ha0 : 0 ≤ a := ha
    linarith [hm]
  have hsplit : ∫ s in a..b, xuRegSlope E r s =
      (∫ s in a..m, xuRegSlope E r s) + (∫ s in m..b, xuRegSlope E r s) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint a m) (hint m b)).symm
  have hleft : 0 ≤ ∫ s in a..m, xuRegSlope E r s := by
    have h0 : (∫ _ in a..m, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    exact intervalIntegral.integral_mono_on ham intervalIntegrable_const (hint a m)
      fun s _ ↦ xuRegSlope_nonneg hr s
  have hright : (b - m) * xuRegSlope E r m ≤ ∫ s in m..b, xuRegSlope E r s := by
    have hc : ∫ _ in m..b, xuRegSlope E r m = (b - m) * xuRegSlope E r m := by
      simp [smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on hmb intervalIntegrable_const (hint m b)
      fun s hs ↦ hmono hs.1
  have hpos : 0 < (b - m) * xuRegSlope E r m :=
    mul_pos (by linarith [hm]) (xuRegSlope_pos hr hm_pos)
  linarith

private lemma convexOn_xuReg {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : ConvexOn ℝ (Set.Ici 0) (xuReg E r) := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {a b c} _ _ hab hbc ↦ ?_
  have hmono := monotone_xuRegSlope (E := E) hr
  have hint : ∀ u v, IntervalIntegrable (xuRegSlope E r) MeasureTheory.volume u v :=
    fun _ _ ↦ hmono.intervalIntegrable
  have hab_eq : xuReg E r b - xuReg E r a = ∫ s in a..b, xuRegSlope E r s := by
    dsimp only [xuReg]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)]
  have hbc_eq : xuReg E r c - xuReg E r b = ∫ s in b..c, xuRegSlope E r s := by
    dsimp only [xuReg]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 b) (hint b c)]
  have h1 : xuReg E r b - xuReg E r a ≤ xuRegSlope E r b * (b - a) := by
    have hc : ∫ _ in a..b, xuRegSlope E r b = xuRegSlope E r b * (b - a) := by
      simp [smul_eq_mul, mul_comm]
    rw [hab_eq, ← hc]
    exact intervalIntegral.integral_mono_on hab.le (hint a b) intervalIntegrable_const
      fun s hs ↦ hmono hs.2
  have h2 : xuRegSlope E r b * (c - b) ≤ xuReg E r c - xuReg E r b := by
    have hc : ∫ _ in b..c, xuRegSlope E r b = xuRegSlope E r b * (c - b) := by
      simp [smul_eq_mul, mul_comm]
    rw [hbc_eq, ← hc]
    exact intervalIntegral.integral_mono_on hbc.le intervalIntegrable_const (hint b c)
      fun s hs ↦ hmono hs.1
  have h1' : (xuReg E r b - xuReg E r a) / (b - a) ≤ xuRegSlope E r b :=
    (div_le_iff₀ (sub_pos.mpr hab)).mpr h1
  have h2' : xuRegSlope E r b ≤ (xuReg E r c - xuReg E r b) / (c - b) :=
    (le_div_iff₀ (sub_pos.mpr hbc)).mpr h2
  exact h1'.trans h2'

private lemma xuReg_le_xuModulus {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t ≤ 2 * r) :
    xuReg E r t ≤ xuModulus E r t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [xuReg_zero, xuModulus_zero hr]
  · have hmono := monotone_xuRegSlope (E := E) hr
    have hint : IntervalIntegrable (xuRegSlope E r) MeasureTheory.volume 0 t :=
      hmono.intervalIntegrable
    have hle_int : xuReg E r t ≤ t * xuRegSlope E r t := by
      have hc : ∫ _ in (0 : ℝ)..t, xuRegSlope E r t = t * xuRegSlope E r t := by
        simp [smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on ht0 hint intervalIntegrable_const
        fun s hs ↦ hmono hs.2
    have hslope := xuRegSlope_le_div (E := E) ht_pos htr
    have h2r : 0 < 2 * r := by positivity
    have hmul : t * xuRegSlope E r t ≤ (t / (2 * r)) * xuModulus E r t := by
      have := mul_le_mul_of_nonneg_left hslope ht0
      linarith [show t * (xuModulus E r t / (2 * r)) = t / (2 * r) * xuModulus E r t by ring]
    have hfrac : t / (2 * r) ≤ 1 := (div_le_one h2r).mpr htr
    have hmod_nn : 0 ≤ xuModulus E r t := xuModulus_nonneg E r t
    exact hle_int.trans (hmul.trans (mul_le_of_le_one_left hmod_nn hfrac))

/-- **Xu's $N$-term uniform convexity inequality**: in a uniformly convex real seminormed space `E`,
for every radius `r > 0`, there exists a continuous, strictly increasing, convex function
`g : ℝ → ℝ` on `[0, ∞)` with `g 0 = 0`, `0 ≤ g t` for `0 ≤ t`, and `0 < g t` for `0 < t`, such
that for every `N : ℕ`, every family `x : Fin N → E` in the closed ball of radius `r`, every
convex weight family `w : Fin N → ℝ` (`0 ≤ w k`, `∑ k, w k = 1`), and any distinct indices
`i ≠ j`,
`‖∑ k, w k • x k‖ ^ 2 ≤ ∑ k, w k * ‖x k‖ ^ 2 - w i * w j * g ‖x i - x j‖`. -/
theorem exists_convex_sum_norm_sq_add_mul_le
    {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [UniformConvexSpace E]
    {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Ici 0) ∧
      StrictMonoOn g (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) g ∧
      g 0 = 0 ∧
      (∀ t, 0 ≤ t → 0 ≤ g t) ∧
      (∀ t, 0 < t → 0 < g t) ∧
      ∀ (N : ℕ) (x : Fin N → E) (w : Fin N → ℝ),
        (∀ k, ‖x k‖ ≤ r) → (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        ∀ (i j : Fin N), i ≠ j →
          ‖∑ k, w k • x k‖ ^ 2 ≤ ∑ k, w k * ‖x k‖ ^ 2 - w i * w j * g ‖x i - x j‖ := by
  refine ⟨xuReg E r, (continuous_xuReg hr).continuousOn, strictMonoOn_xuReg hr,
    convexOn_xuReg hr, xuReg_zero E r, ?_, ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [xuReg_zero]
    · exact ((xuReg_zero E r) ▸ strictMonoOn_xuReg hr (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht)
        ht_pos).le
  · intro t ht
    exact (xuReg_zero E r) ▸ strictMonoOn_xuReg hr (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  · intro N x w hx hw_nonneg hw_sum i j hij
    have hsum := xu_sum_term hx hw_nonneg hw_sum hij
    have hdist : ‖x i - x j‖ ≤ 2 * r :=
      (norm_sub_le (x i) (x j)).trans (by linarith [hx i, hx j])
    have hg_le : xuReg E r ‖x i - x j‖ ≤ xuModulus E r ‖x i - x j‖ :=
      xuReg_le_xuModulus hr (norm_nonneg _) hdist
    have hw_nn : 0 ≤ w i * w j := mul_nonneg (hw_nonneg i) (hw_nonneg j)
    nlinarith [mul_le_mul_of_nonneg_left hg_le hw_nn]

/-- **Xu's $N$-term uniform convexity inequality on `[0, 2r)`**: for any fixed `r > 0`, points
`x : Fin N → E` in the closed ball of radius `r`, positive weights `w : Fin N → ℝ` summing to `1`,
there exists a continuous, strictly increasing, convex function `g : ℝ → ℝ` on `[0, 2 * r)` taking
nonnegative values with `g 0 = 0` such that for all `i < j`,
`‖∑ k, w k • x k‖ ^ 2 ≤ ∑ k, w k * ‖x k‖ ^ 2 - w i * w j * g ‖x i - x j‖`. -/
theorem exists_convex_sum_norm_sq_add_mul_le_of_fin_lt
    {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [UniformConvexSpace E]
    {r : ℝ} (hr : 0 < r) (N : ℕ) (x : Fin N → E) (w : Fin N → ℝ)
    (hx : ∀ k, ‖x k‖ ≤ r) (hw : ∀ k, 0 < w k) (hw_sum : ∑ k, w k = 1) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Ico 0 (2 * r)) ∧
      StrictMonoOn g (Set.Ico 0 (2 * r)) ∧
      ConvexOn ℝ (Set.Ico 0 (2 * r)) g ∧
      g 0 = 0 ∧
      (∀ t ∈ Set.Ico 0 (2 * r), 0 ≤ g t) ∧
      ∀ (i j : Fin N), i < j →
        ‖∑ k, w k • x k‖ ^ 2 ≤ ∑ k, w k * ‖x k‖ ^ 2 - w i * w j * g ‖x i - x j‖ := by
  obtain ⟨g, hg_cont, hg_mono, hg_conv, hg0, hg_nn, _, hg_ineq⟩ :=
    exists_convex_sum_norm_sq_add_mul_le (E := E) hr
  refine ⟨g, hg_cont.mono Ico_subset_Ici_self, hg_mono.mono Ico_subset_Ici_self,
    hg_conv.subset Ico_subset_Ici_self (convex_Ico 0 (2 * r)), hg0,
    fun t ht ↦ hg_nn t ht.1, fun i j hij ↦
      hg_ineq N x w hx (fun k ↦ (hw k).le) hw_sum i j hij.ne⟩

end XuInequality

/-! ### Lyapunov functional on smooth normed spaces -/

section Lyapunov

variable {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]

/-- The **Lyapunov functional** on a smooth real seminormed space, given by
`lyapunovFunctional x y = ‖x‖ ^ 2 - 2 * dualityMap ℝ y x + ‖y‖ ^ 2`. -/
noncomputable def lyapunovFunctional (x y : E) : ℝ :=
  ‖x‖ ^ 2 - 2 * dualityMap ℝ y x + ‖y‖ ^ 2

/-- Defining formula for `PaperLib.NormedSpace.lyapunovFunctional`. -/
theorem lyapunovFunctional_def (x y : E) :
    lyapunovFunctional x y = ‖x‖ ^ 2 - 2 * dualityMap ℝ y x + ‖y‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem lyapunovFunctional_self (x : E) : lyapunovFunctional x x = 0 := by
  simp only [lyapunovFunctional_def, dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- The Lyapunov functional equals twice the `2`-Bregman distance:
`lyapunovFunctional x y = 2 * bregmanDist 2 x y`. -/
theorem lyapunovFunctional_eq_two_mul_bregmanDist (x y : E) :
    lyapunovFunctional x y = 2 * bregmanDist 2 x y := by
  simp only [lyapunovFunctional_def, bregmanDist_def, dualityMapP_two, map_sub,
    dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq, Real.rpow_two]
  ring

/-- The Lyapunov functional is nonnegative on every smooth real seminormed space. -/
theorem lyapunovFunctional_nonneg (x y : E) : 0 ≤ lyapunovFunctional x y := by
  rw [lyapunovFunctional_eq_two_mul_bregmanDist]
  exact mul_nonneg zero_le_two (bregmanDist_nonneg one_lt_two x y)

/-- Lower norm bound for the Lyapunov functional:
`(‖x‖ - ‖y‖) ^ 2 ≤ lyapunovFunctional x y`. -/
theorem sub_norm_sq_le_lyapunovFunctional (x y : E) :
    (‖x‖ - ‖y‖) ^ 2 ≤ lyapunovFunctional x y := by
  rw [lyapunovFunctional_def]
  have hle : dualityMap ℝ y x ≤ ‖y‖ * ‖x‖ := by
    calc
      dualityMap ℝ y x ≤ ‖dualityMap ℝ y x‖ := le_abs_self _
      _ ≤ ‖dualityMap ℝ y‖ * ‖x‖ := (dualityMap ℝ y).le_opNorm x
      _ = ‖y‖ * ‖x‖ := by rw [norm_dualityMap]
  nlinarith

/-- Upper norm bound for the Lyapunov functional:
`lyapunovFunctional x y ≤ (‖x‖ + ‖y‖) ^ 2`. -/
theorem lyapunovFunctional_le_add_norm_sq (x y : E) :
    lyapunovFunctional x y ≤ (‖x‖ + ‖y‖) ^ 2 := by
  rw [lyapunovFunctional_def]
  have hge : -(‖y‖ * ‖x‖) ≤ dualityMap ℝ y x := by
    have hle : -dualityMap ℝ y x ≤ ‖y‖ * ‖x‖ := by
      calc
        -dualityMap ℝ y x ≤ |dualityMap ℝ y x| := neg_le_abs _
        _ = ‖dualityMap ℝ y x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖dualityMap ℝ y‖ * ‖x‖ := (dualityMap ℝ y).le_opNorm x
        _ = ‖y‖ * ‖x‖ := by rw [norm_dualityMap]
    linarith
  nlinarith

/-- **Three-point identity** for the Lyapunov functional on a smooth real seminormed space. -/
theorem lyapunovFunctional_three_point (x y z : E) :
    lyapunovFunctional x y + lyapunovFunctional y z - lyapunovFunctional x z =
      2 * (dualityMap ℝ z - dualityMap ℝ y) (x - y) := by
  simp only [lyapunovFunctional_def, sub_apply, map_sub, dualityMap_apply_self,
    RCLike.ofReal_real_eq_id, id_eq]
  ring

@[simp]
theorem lyapunovFunctional_zero_left (y : E) : lyapunovFunctional 0 y = ‖y‖ ^ 2 := by
  simp [lyapunovFunctional_def]

@[simp]
theorem lyapunovFunctional_zero_right (x : E) : lyapunovFunctional x 0 = ‖x‖ ^ 2 := by
  simp [lyapunovFunctional_def]

/-- `x ↦ lyapunovFunctional x y` is continuous on every smooth real seminormed space. -/
theorem continuous_lyapunovFunctional_left (y : E) :
    Continuous (fun x : E ↦ lyapunovFunctional x y) := by
  have hfun : (fun x : E ↦ lyapunovFunctional x y) = fun x : E ↦ 2 * bregmanDist 2 x y := by
    ext x
    exact lyapunovFunctional_eq_two_mul_bregmanDist x y
  rw [hfun]
  exact continuous_const.mul (continuous_bregmanDist_left one_lt_two y)

/-- `y ↦ lyapunovFunctional x y` is continuous on every smooth real seminormed space. -/
theorem continuous_lyapunovFunctional_right (x : E) :
    Continuous (fun y : E ↦ lyapunovFunctional x y) := by
  have hfun : (fun y : E ↦ lyapunovFunctional x y) = fun y : E ↦ 2 * bregmanDist 2 x y := by
    ext y
    exact lyapunovFunctional_eq_two_mul_bregmanDist x y
  rw [hfun]
  exact continuous_const.mul (continuous_bregmanDist_right one_lt_two x)

/-- Joint filter convergence of `lyapunovFunctional`: if `x i → a` and `y i → b` along a filter
`l` on a smooth real seminormed space, then
`lyapunovFunctional (x i) (y i) → lyapunovFunctional a b`. -/
theorem tendsto_lyapunovFunctional {ι : Type*} {l : Filter ι} {x y : ι → E} {a b : E}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i ↦ lyapunovFunctional (x i) (y i)) l (𝓝 (lyapunovFunctional a b)) := by
  have h1 : Tendsto (fun i ↦ ‖x i‖ ^ 2) l (𝓝 (‖a‖ ^ 2)) := hx.norm.pow 2
  have h2 : Tendsto (fun i ↦ ‖y i‖ ^ 2) l (𝓝 (‖b‖ ^ 2)) := hy.norm.pow 2
  have h3a : Tendsto (fun i ↦ dualityMap ℝ (y i) (x i - a)) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i ↦ ‖y i‖ * ‖x i - a‖) (fun i ↦ ?_) ?_
    · calc
        ‖dualityMap ℝ (y i) (x i - a)‖ ≤ ‖dualityMap ℝ (y i)‖ * ‖x i - a‖ :=
          (dualityMap ℝ (y i)).le_opNorm (x i - a)
        _ = ‖y i‖ * ‖x i - a‖ := by rw [norm_dualityMap]
    · have hsub : Tendsto (fun i ↦ ‖x i - a‖) l (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hx)
      simpa using hy.norm.mul hsub
  have h3b : Tendsto (fun i ↦ dualityMap ℝ (y i) a) l (𝓝 (dualityMap ℝ b a)) := by
    have hcont : Continuous (fun y : E ↦ dualityMap ℝ y a) := by
      simpa only [dualityMapP_two] using continuous_dualityMapP_eval one_lt_two a
    exact (hcont.tendsto b).comp hy
  have h3 : Tendsto (fun i ↦ dualityMap ℝ (y i) (x i)) l (𝓝 (dualityMap ℝ b a)) := by
    have hsum : Tendsto (fun i ↦ dualityMap ℝ (y i) (x i - a) + dualityMap ℝ (y i) a) l
        (𝓝 (0 + dualityMap ℝ b a)) := h3a.add h3b
    rw [zero_add] at hsum
    refine hsum.congr fun i ↦ ?_
    rw [← map_add, sub_add_cancel]
  have hcomb := (h1.sub (h3.const_mul 2)).add h2
  refine hcomb.congr fun i ↦ ?_
  exact (lyapunovFunctional_def (x i) (y i)).symm

/-- If `x i → a` in `E` and `dualityMap ℝ (y i) → dualityMap ℝ b` in `StrongDual ℝ E`, then
`lyapunovFunctional (x i) (y i) → lyapunovFunctional a b`. -/
theorem tendsto_lyapunovFunctional_of_tendsto_dualityMap {ι : Type*} {l : Filter ι}
    {x y : ι → E} {a b : E} (hx : Tendsto x l (𝓝 a))
    (hy : Tendsto (fun i ↦ dualityMap ℝ (y i)) l (𝓝 (dualityMap ℝ b))) :
    Tendsto (fun i ↦ lyapunovFunctional (x i) (y i)) l (𝓝 (lyapunovFunctional a b)) := by
  have h1 : Tendsto (fun i ↦ ‖x i‖ ^ 2) l (𝓝 (‖a‖ ^ 2)) := hx.norm.pow 2
  have h2 : Tendsto (fun i ↦ ‖y i‖ ^ 2) l (𝓝 (‖b‖ ^ 2)) := by
    have hnorm : Tendsto (fun i ↦ ‖dualityMap ℝ (y i)‖ ^ 2) l (𝓝 (‖dualityMap ℝ b‖ ^ 2)) :=
      hy.norm.pow 2
    simpa only [norm_dualityMap] using hnorm
  have h3 : Tendsto (fun i ↦ dualityMap ℝ (y i) (x i)) l (𝓝 (dualityMap ℝ b a)) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (dualityMap ℝ b, a)).comp
      (hy.prodMk_nhds hx)
  have hcomb := (h1.sub (h3.const_mul 2)).add h2
  refine hcomb.congr fun i ↦ ?_
  exact (lyapunovFunctional_def (x i) (y i)).symm

/-- **Dual convexity of `lyapunovFunctional`**: if `dualityMap ℝ y = ∑ k, w k • dualityMap ℝ (z k)`
with nonnegative weights summing to `1`, then
`lyapunovFunctional p y ≤ ∑ k, w k * lyapunovFunctional p (z k)`. -/
theorem lyapunovFunctional_le_of_dualityMap_eq_sum {ι : Type*} [Fintype ι] (p : E) {y : E}
    {z : ι → E} {w : ι → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (hy : dualityMap ℝ y = ∑ k, w k • dualityMap ℝ (z k)) :
    lyapunovFunctional p y ≤ ∑ k, w k * lyapunovFunctional p (z k) := by
  have hsq : ‖y‖ ^ 2 ≤ ∑ k, w k * ‖z k‖ ^ 2 := by
    have hconv := (convexOn_norm_sq (E := StrongDual ℝ E)).map_sum_le (t := Finset.univ)
      (fun k _ ↦ hw_nonneg k) hw_sum (fun k _ ↦ mem_univ (dualityMap ℝ (z k)))
    simp only [← hy, norm_dualityMap, smul_eq_mul] at hconv
    exact hconv
  have hp_sum : ‖p‖ ^ 2 = ∑ k, w k * ‖p‖ ^ 2 := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have heval : dualityMap ℝ y p = ∑ k, w k * dualityMap ℝ (z k) p := by
    rw [hy, FunLike.coe_sum, Finset.sum_apply]
    simp [smul_eq_mul]
  have hrhs : ∑ k, w k * lyapunovFunctional p (z k) =
      ∑ k, w k * ‖p‖ ^ 2 - 2 * ∑ k, w k * dualityMap ℝ (z k) p + ∑ k, w k * ‖z k‖ ^ 2 := by
    simp_rw [lyapunovFunctional_def, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [lyapunovFunctional_def, hp_sum, heval, hrhs]
  linarith

end Lyapunov

section UniformlySmooth

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsUniformlySmooth E]

/-- **Dual $N$-term uniform convexity inequality for the Lyapunov functional**: in a uniformly
smooth real normed space `E`, for every radius `r > 0`, there exists a continuous, strictly
increasing, convex function `g : ℝ → ℝ` on `[0, ∞)` with `g 0 = 0`, `0 ≤ g t` for `0 ≤ t`, and
`0 < g t` for `0 < t`, such that whenever `y : E` and `z : Fin N → E` satisfy
`dualityMap ℝ y = ∑ k, w k • dualityMap ℝ (z k)` with `‖z k‖ ≤ r`, `0 ≤ w k`, `∑ k, w k = 1`,
and `i ≠ j`,
`lyapunovFunctional p y ≤ ∑ k, w k * lyapunovFunctional p (z k) -
w i * w j * g ‖dualityMap ℝ (z i) - dualityMap ℝ (z j)‖`. -/
theorem exists_convex_lyapunovFunctional_sum_le {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Ici 0) ∧
      StrictMonoOn g (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) g ∧
      g 0 = 0 ∧
      (∀ t, 0 ≤ t → 0 ≤ g t) ∧
      (∀ t, 0 < t → 0 < g t) ∧
      ∀ (N : ℕ) (p y : E) (z : Fin N → E) (w : Fin N → ℝ),
        (∀ k, ‖z k‖ ≤ r) → (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        dualityMap ℝ y = ∑ k, w k • dualityMap ℝ (z k) →
        ∀ (i j : Fin N), i ≠ j →
          lyapunovFunctional p y ≤
            ∑ k, w k * lyapunovFunctional p (z k) -
              w i * w j * g ‖dualityMap ℝ (z i) - dualityMap ℝ (z j)‖ := by
  have : UniformConvexSpace (StrongDual ℝ E) :=
    (isUniformlySmooth_iff_uniformConvexSpace_strongDual (𝕜 := ℝ) (E := E)).mp inferInstance
  obtain ⟨g, hg_cont, hg_mono, hg_conv, hg0, hg_nn, hg_pos, hg_ineq⟩ :=
    exists_convex_sum_norm_sq_add_mul_le (E := StrongDual ℝ E) hr
  refine ⟨g, hg_cont, hg_mono, hg_conv, hg0, hg_nn, hg_pos,
    fun N p y z w hz hw_nonneg hw_sum hy i j hij ↦ ?_⟩
  have hdual := hg_ineq N (fun k ↦ dualityMap ℝ (z k)) w
    (fun k ↦ by simpa [norm_dualityMap] using hz k) hw_nonneg hw_sum i j hij
  simp only [← hy, norm_dualityMap] at hdual
  have hp_sum : ‖p‖ ^ 2 = ∑ k, w k * ‖p‖ ^ 2 := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have heval : dualityMap ℝ y p = ∑ k, w k * dualityMap ℝ (z k) p := by
    rw [hy, FunLike.coe_sum, Finset.sum_apply]
    simp [smul_eq_mul]
  have hrhs : ∑ k, w k * lyapunovFunctional p (z k) =
      ∑ k, w k * ‖p‖ ^ 2 - 2 * ∑ k, w k * dualityMap ℝ (z k) p + ∑ k, w k * ‖z k‖ ^ 2 := by
    simp_rw [lyapunovFunctional_def, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [lyapunovFunctional_def, hp_sum, heval, hrhs]
  linarith

end UniformlySmooth

/-! ### Quantitative lower bound and `φ → 0` convergence -/

section PhiToZero

variable {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]
  [UniformConvexSpace E]

/-- On a smooth uniformly convex real seminormed space, for every `r > 0`, there exists a
continuous, strictly increasing, convex function `g : ℝ → ℝ` on `[0, ∞)` with `g 0 = 0`,
`0 ≤ g t` for `0 ≤ t`, and `0 < g t` for `0 < t`, such that
`g ‖x - y‖ ≤ 2 * lyapunovFunctional x y` for all `x, y` in the closed ball of radius `r`. -/
theorem exists_strictMono_lyapunovFunctional_le {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Ici 0) ∧
      StrictMonoOn g (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) g ∧
      g 0 = 0 ∧
      (∀ t, 0 ≤ t → 0 ≤ g t) ∧
      (∀ t, 0 < t → 0 < g t) ∧
      ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → g ‖x - y‖ ≤ 2 * lyapunovFunctional x y := by
  obtain ⟨g, hg_cont, hg_mono, hg_conv, hg0, hg_nn, hg_pos, hg_ineq⟩ :=
    exists_convex_sum_norm_sq_add_mul_le (E := E) hr
  refine ⟨g, hg_cont, hg_mono, hg_conv, hg0, hg_nn, hg_pos, fun x y hx hy ↦ ?_⟩
  let u : Fin 2 → E := ![x, y]
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hxu := hg_ineq 2 u w
    (fun k ↦ by fin_cases k <;> simp [u, hx, hy])
    (fun k ↦ by fin_cases k <;> simp [w])
    (by simp [w, Fin.sum_univ_two]; norm_num)
    0 1 (by decide)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, u, w] at hxu
  let z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz_pair : dualityMap ℝ y z = (1 / 2 : ℝ) * dualityMap ℝ y x + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    simp only [z, map_add, map_smul, smul_eq_mul, dualityMap_apply_self,
      RCLike.ofReal_real_eq_id, id_eq]
  have hz_le : dualityMap ℝ y z ≤ ‖y‖ * ‖z‖ := by
    calc
      dualityMap ℝ y z ≤ ‖dualityMap ℝ y z‖ := le_abs_self _
      _ ≤ ‖dualityMap ℝ y‖ * ‖z‖ := (dualityMap ℝ y).le_opNorm z
      _ = ‖y‖ * ‖z‖ := by rw [norm_dualityMap]
  have hz_sq : dualityMap ℝ y x ≤ ‖z‖ ^ 2 := by
    have hprod : 2 * (‖y‖ * ‖z‖) ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖y‖ - ‖z‖)]
    linarith
  change ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 ≤ _ at hxu
  rw [lyapunovFunctional_def]
  linarith

/-- If `x` or `y` is eventually bounded along a filter `l` and `lyapunovFunctional (x i) (y i)`
converges to `0` along `l`, then `‖x i - y i‖` converges to `0` along `l`. -/
theorem tendsto_sub_zero_of_tendsto_lyapunovFunctional_zero_filter
    {ι : Type*} {l : Filter ι} {x y : ι → E}
    (hbdd : (∃ R, ∀ᶠ i in l, ‖x i‖ ≤ R) ∨ (∃ R, ∀ᶠ i in l, ‖y i‖ ≤ R))
    (hphi : Tendsto (fun i ↦ lyapunovFunctional (x i) (y i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖x i - y i‖) l (𝓝 0) := by
  have hev_phi : ∀ᶠ i in l, lyapunovFunctional (x i) (y i) < 1 :=
    hphi.eventually (Iio_mem_nhds one_pos)
  have hev_diff : ∀ᶠ i in l, |‖x i‖ - ‖y i‖| ≤ 1 := by
    filter_upwards [hev_phi] with i hi
    have hsub := (sub_norm_sq_le_lyapunovFunctional (x i) (y i)).trans hi.le
    rw [← sq_abs] at hsub
    simpa using hsub
  obtain ⟨r, hr, hev_ball⟩ : ∃ r > 0, ∀ᶠ i in l, ‖x i‖ ≤ r ∧ ‖y i‖ ≤ r := by
    rcases hbdd with ⟨R, hR⟩ | ⟨R, hR⟩
    · refine ⟨max R 0 + 1, by positivity, ?_⟩
      filter_upwards [hR, hev_diff] with i hx hdiff
      have hy := (abs_le.mp hdiff).1
      have hmax : R ≤ max R 0 := le_max_left R 0
      exact ⟨by linarith, by linarith⟩
    · refine ⟨max R 0 + 1, by positivity, ?_⟩
      filter_upwards [hR, hev_diff] with i hy hdiff
      have hx := (abs_le.mp hdiff).2
      have hmax : R ≤ max R 0 := le_max_left R 0
      exact ⟨by linarith, by linarith⟩
  obtain ⟨g, _, hg_mono, _, _, hg_nn, hg_pos, hg_ineq⟩ :=
    exists_strictMono_lyapunovFunctional_le (E := E) hr
  have hg_tendsto : Tendsto (fun i ↦ g ‖x i - y i‖) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hphi.const_mul 2)
      (Eventually.of_forall fun i ↦ hg_nn _ (norm_nonneg _)) ?_
    filter_upwards [hev_ball] with i hi
    exact hg_ineq (x i) (y i) hi.1 hi.2
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hg_tendsto.eventually (Iio_mem_nhds (hg_pos ε hε))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra! hge
  have hle : g ε ≤ g ‖x i - y i‖ :=
    hg_mono.monotoneOn (mem_Ici.mpr hε.le) (mem_Ici.mpr (norm_nonneg _)) hge
  exact hi.not_ge hle

/-- Sequential specialization of `tendsto_sub_zero_of_tendsto_lyapunovFunctional_zero_filter`:
if one of `x, y : ℕ → E` is bounded and `lyapunovFunctional (x n) (y n) → 0`, then
`‖x n - y n‖ → 0`. -/
theorem tendsto_sub_zero_of_tendsto_lyapunovFunctional_zero {x y : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range x) ∨ Bornology.IsBounded (Set.range y))
    (hphi : Tendsto (fun n ↦ lyapunovFunctional (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  refine tendsto_sub_zero_of_tendsto_lyapunovFunctional_zero_filter ?_ hphi
  rcases hbdd with hx | hy
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx
    exact Or.inl ⟨R, Eventually.of_forall fun n ↦ hR (x n) (mem_range_self n)⟩
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hy
    exact Or.inr ⟨R, Eventually.of_forall fun n ↦ hR (y n) (mem_range_self n)⟩

end PhiToZero

end NormedSpace

/-! ### Inner product space specialization -/

namespace InnerProductSpace

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [_root_.InnerProductSpace ℝ H]

/-- In a real inner product space, the Lyapunov functional equals the squared norm distance:
`PaperLib.NormedSpace.lyapunovFunctional x y = ‖x - y‖ ^ 2`. -/
theorem lyapunovFunctional_eq (x y : H) :
    NormedSpace.lyapunovFunctional x y = ‖x - y‖ ^ 2 := by
  rw [NormedSpace.lyapunovFunctional_eq_two_mul_bregmanDist,
    _root_.InnerProductSpace.bregmanDist_two_eq]
  ring

end Seminormed

end InnerProductSpace

/-! ### Positive witness and sharpness counterexample -/

namespace NormedSpace

/-- On `ℝ`, the Lyapunov functional equals `(x - y) ^ 2`. -/
theorem lyapunovFunctional_real (x y : ℝ) : lyapunovFunctional x y = (x - y) ^ 2 := by
  rw [InnerProductSpace.lyapunovFunctional_eq, Real.norm_eq_abs, sq_abs]

/-- Positive witness on `ℝ`: Xu's $N$-term squared-norm inequality holds explicitly with the
quadratic gauge `g t = t ^ 2` for every weight family summing to `1` and all radii. -/
theorem norm_sq_sum_le_real (N : ℕ) (x : Fin N → ℝ) (w : Fin N → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1) {i j : Fin N} (hij : i ≠ j) :
    ‖∑ k, w k • x k‖ ^ 2 ≤ ∑ k, w k * ‖x k‖ ^ 2 - w i * w j * ‖x i - x j‖ ^ 2 := by
  have hid : ∑ a : Fin N, ∑ b : Fin N, w a * w b * (x a - x b) ^ 2 =
      2 * (∑ k, w k * x k ^ 2 - (∑ k, w k * x k) ^ 2) := by
    calc
      ∑ a : Fin N, ∑ b : Fin N, w a * w b * (x a - x b) ^ 2
          = ∑ a : Fin N, ∑ b : Fin N,
              (w a * x a ^ 2 * w b - 2 * ((w a * x a) * (w b * x b)) + w a * (w b * x b ^ 2)) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            ring
      _ = (∑ a : Fin N, (w a * x a ^ 2) * ∑ b : Fin N, w b) -
            2 * ((∑ a : Fin N, w a * x a) * ∑ b : Fin N, w b * x b) +
            (∑ a : Fin N, w a) * (∑ b : Fin N, w b * x b ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = 2 * (∑ k, w k * x k ^ 2 - (∑ k, w k * x k) ^ 2) := by
          simp_rw [hw_sum, mul_one, one_mul]
          ring
  let f : Fin N × Fin N → ℝ := fun p ↦ w p.1 * w p.2 * (x p.1 - x p.2) ^ 2
  have hf_nn : ∀ p ∈ Finset.univ ×ˢ Finset.univ, 0 ≤ f p := fun p _ ↦
    mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) (sq_nonneg _)
  have hne : ((i, j) : Fin N × Fin N) ≠ (j, i) := by
    intro h
    exact hij (Prod.ext_iff.mp h).1
  have hsub : ({(i, j), (j, i)} : Finset (Fin N × Fin N)) ⊆ Finset.univ ×ˢ Finset.univ := by
    intro p _
    simp
  have hle_prod := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hf_nn p hp
  rw [Finset.sum_pair hne, Finset.sum_product] at hle_prod
  simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hle_prod ⊢
  linarith

/-- Negative sharpness witness on `Fin 2 → ℝ` with the supremum norm: no function `g : ℝ → ℝ`
strictly positive on `(0, ∞)` can satisfy the midpoint squared-norm deficit inequality on the closed
unit ball, since `x = ![1, 1]` and `y = ![1, -1]` satisfy `‖x‖ = 1`, `‖y‖ = 1`, `‖x - y‖ = 2`,
and `‖(1 / 2) • x + (1 / 2) • y‖ ^ 2 = 1 = (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2`. -/
theorem not_exists_pos_convex_sum_norm_sq_pi_fin_two :
    ¬ ∃ g : ℝ → ℝ, (∀ t, 0 < t → 0 < g t) ∧
      ∀ x y : Fin 2 → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 -
            (1 / 2 : ℝ) * (1 / 2 : ℝ) * g ‖x - y‖ := by
  rintro ⟨g, hg_pos, hg_ineq⟩
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [x]
  have hy : ‖y‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [y]
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = ![1, 0] := by
    ext i
    fin_cases i
    · simp [x, y]; norm_num
    · simp [x, y]
  have hmid_norm : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ = 1 := by
    rw [hmid]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
  have hdiff : x - y = ![0, 2] := by
    ext i
    fin_cases i
    · simp [x, y]
    · simp [x, y]; norm_num
  have hdiff_norm : ‖x - y‖ = 2 := by
    rw [hdiff]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_two]
      intro i
      fin_cases i <;> simp
    · have h1 := norm_le_pi_norm (![0, 2] : Fin 2 → ℝ) 1
      simpa using h1
  have hineq := hg_ineq x y hx hy
  rw [hmid_norm, hdiff_norm] at hineq
  have hg2 : 0 < g 2 := hg_pos 2 zero_lt_two
  have hx1 : ‖x‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hy1 : ‖y‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg y) hy 2
  linarith

end NormedSpace

end PaperLib
