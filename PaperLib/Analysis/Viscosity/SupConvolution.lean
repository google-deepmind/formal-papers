/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.Semijet
public import TauCeti.Analysis.Convex.Alexandrov

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Sup-Convolution, Inf-Convolution, Semiconvexity, and Jensen's Lemma

Quadratic sup-convolution and inf-convolution of bounded functions on real inner product spaces,
together with their semiconvexity, local Lipschitz regularity, pointwise approximation, magic
semijet transfer properties, and Jensen's measure-theoretic lemma for semiconvex functions.

## Main declarations

* `TauCeti.PDE.supConvOn`, `TauCeti.PDE.infConvOn` with `_def`, negation duality, pointwise
  bounds, attainment on compact sets, displacement bounds, and convergence as $\varepsilon \to 0^+$.
* `TauCeti.PDE.convexOn_supConvOn_add_sq` and `TauCeti.PDE.concaveOn_infConvOn_sub_sq`: global
  $(1 / \varepsilon)$-semiconvexity of `supConvOn` and $(1 / \varepsilon)$-semiconcavity of
  `infConvOn`.
* `TauCeti.PDE.lipschitzOnWith_supConvOn` and `TauCeti.PDE.lipschitzOnWith_infConvOn`: explicit
  local Lipschitz regularity on bounded subsets.
* `TauCeti.PDE.mem_upperSemijet_of_supConvOn` and `TauCeti.PDE.mem_lowerSemijet_of_infConvOn`:
  the magic semijet transfer identities (`y = x + ε • p`, `(p, X) ∈ upperSemijet U u y`, and
  `-(1 / ε) • id ≤ X`, plus exact duals for `infConvOn`).
* `TauCeti.PDE.perturbedMaximizers`, `TauCeti.PDE.jensen_lemma_measure_pos`,
  `TauCeti.PDE.jensen_lemma_inter_measure_pos`, and `TauCeti.PDE.jensen_lemma_alexandrov`:
  Jensen's measure-theoretic lemma on finite-dimensional real inner product spaces with Haar
  measure, combining the Lipschitz slope-map argument with Alexandrov's theorem.
* Non-vacuity witnesses on $\mathbb{R}$.

## References

* Frida Fejne, *On the comparison principle for a nonlocal infinity Laplacian*, arXiv:2501.04506
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped Gradient NNReal Pointwise

namespace TauCeti.PDE

/-! ### Section 1: Quadratic Sup-Convolution and Inf-Convolution -/

section SupInfConvNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic sup-convolution of `u` over `s` with parameter `ε > 0`:
$u^\varepsilon(x) = \sup_{y \in s} \bigl(u(y) - \frac{1}{2\varepsilon}\|x - y\|^2\bigr)$. -/
def supConvOn (s : Set E) (u : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  sSup ((fun y ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) '' s)

/-- Quadratic inf-convolution of `v` over `s` with parameter `ε > 0`, defined by exact negation
duality $v_\varepsilon(x) = -(-v)^\varepsilon(x)$. -/
def infConvOn (s : Set E) (v : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  -supConvOn s (-v) ε x

/-- Definitional unfolding of `supConvOn`. -/
theorem supConvOn_def (s : Set E) (u : E → ℝ) (ε : ℝ) (x : E) :
    supConvOn s u ε x = sSup ((fun y ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) '' s) := by
  rw [supConvOn]

/-- Definitional unfolding of `infConvOn`. -/
theorem infConvOn_def (s : Set E) (v : E → ℝ) (ε : ℝ) (x : E) :
    infConvOn s v ε x = -supConvOn s (-v) ε x := by
  rw [infConvOn]

@[simp, grind =]
theorem neg_supConvOn_neg (s : Set E) (v : E → ℝ) (ε : ℝ) (x : E) :
    -supConvOn s (-v) ε x = infConvOn s v ε x :=
  (infConvOn_def s v ε x).symm

@[simp, grind =]
theorem neg_infConvOn_neg (s : Set E) (u : E → ℝ) (ε : ℝ) (x : E) :
    -infConvOn s (-u) ε x = supConvOn s u ε x := by
  rw [infConvOn_def, neg_neg, neg_neg]

/-- `infConvOn` equals the infimum of $v(y) + \frac{1}{2\varepsilon}\|x - y\|^2$ over $y \in s$. -/
theorem infConvOn_eq_sInf (s : Set E) (v : E → ℝ) (ε : ℝ) (x : E) :
    infConvOn s v ε x = sInf ((fun y ↦ v y + ‖x - y‖ ^ 2 / (2 * ε)) '' s) := by
  rw [infConvOn_def, supConvOn_def]
  have himg : (fun y ↦ (-v) y - ‖x - y‖ ^ 2 / (2 * ε)) '' s =
      -((fun y ↦ v y + ‖x - y‖ ^ 2 / (2 * ε)) '' s) := by
    ext r
    simp only [mem_image, Set.mem_neg, Pi.neg_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by ring⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨y, hy, by linarith⟩
  rw [himg, Real.sSup_neg, neg_neg]

private lemma bddAbove_supConvOn_image {s : Set E} {u : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y ∈ s, u y ≤ M) (x : E) :
    BddAbove ((fun y ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) '' s) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hq : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  linarith [hM y hy]

/-- Every term $u(y) - \frac{1}{2\varepsilon}\|x - y\|^2$ for $y \in s$ is bounded above by
`supConvOn s u ε x` when `u` is bounded above on `s` and `ε > 0`. -/
theorem sub_sq_le_supConvOn {s : Set E} {u : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y ∈ s, u y ≤ M) {x y : E} (hy : y ∈ s) :
    u y - ‖x - y‖ ^ 2 / (2 * ε) ≤ supConvOn s u ε x := by
  rw [supConvOn_def]
  exact le_csSup (bddAbove_supConvOn_image hε hM x) ⟨y, hy, rfl⟩

/-- `u x ≤ supConvOn s u ε x` for `x ∈ s` when `u` is bounded above on `s` and `ε > 0`. -/
theorem le_supConvOn {s : Set E} {u : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y ∈ s, u y ≤ M) {x : E} (hx : x ∈ s) :
    u x ≤ supConvOn s u ε x := by
  simpa using sub_sq_le_supConvOn hε hM (x := x) hx

/-- `supConvOn s u ε x` is bounded above by any upper bound `M` of `u` on a nonempty set `s`. -/
theorem supConvOn_le_of_bdd {s : Set E} (hs : s.Nonempty) {u : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y ∈ s, u y ≤ M) (x : E) :
    supConvOn s u ε x ≤ M := by
  rw [supConvOn_def]
  refine csSup_le (hs.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hq : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  linarith [hM y hy]

/-- Every term $v(y) + \frac{1}{2\varepsilon}\|x - y\|^2$ for $y \in s$ bounds `infConvOn s v ε x`
above when `v` is bounded below on `s` and `ε > 0`. -/
theorem infConvOn_le_add_sq {s : Set E} {v : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y ∈ s, M ≤ v y) {x y : E} (hy : y ∈ s) :
    infConvOn s v ε x ≤ v y + ‖x - y‖ ^ 2 / (2 * ε) := by
  rw [infConvOn_def]
  have h := sub_sq_le_supConvOn (u := -v) (M := -M) hε
    (fun z hz ↦ neg_le_neg (hM z hz)) (x := x) hy
  simp only [Pi.neg_apply] at h
  linarith

/-- `infConvOn s v ε x ≤ v x` for `x ∈ s` when `v` is bounded below on `s` and `ε > 0`. -/
theorem infConvOn_le {s : Set E} {v : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y ∈ s, M ≤ v y) {x : E} (hx : x ∈ s) :
    infConvOn s v ε x ≤ v x := by
  simpa using infConvOn_le_add_sq hε hM (x := x) hx

/-- `infConvOn s v ε x` is bounded below by any lower bound `M` of `v` on a nonempty set `s`. -/
theorem le_infConvOn_of_bdd {s : Set E} (hs : s.Nonempty) {v : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ y ∈ s, M ≤ v y) (x : E) :
    M ≤ infConvOn s v ε x := by
  rw [infConvOn_def]
  have h := supConvOn_le_of_bdd hs (u := -v) (M := -M) hε (fun z hz ↦ neg_le_neg (hM z hz)) x
  linarith

/-- **Attainment of sup-convolution**: if `s` is compact and nonempty and `u` is continuous on `s`,
then for every `x : E` and `ε : ℝ` there exists `y ∈ s` attaining `supConvOn s u ε x`. -/
theorem exists_mem_eq_supConvOn {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) {u : E → ℝ}
    (hu : ContinuousOn u s) (ε : ℝ) (x : E) :
    ∃ y ∈ s, supConvOn s u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε) := by
  have hcont : ContinuousOn (fun y ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) s :=
    hu.sub ((((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * ε)).continuousOn)
  obtain ⟨y, hy, hmax⟩ := hs.exists_isMaxOn hne hcont
  refine ⟨y, hy, ?_⟩
  rw [supConvOn_def]
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hmax hz
  · refine le_csSup ⟨u y - ‖x - y‖ ^ 2 / (2 * ε), ?_⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz

/-- **Attainment of inf-convolution**: if `s` is compact and nonempty and `v` is continuous on `s`,
then for every `x : E` and `ε : ℝ` there exists `y ∈ s` attaining `infConvOn s v ε x`. -/
theorem exists_mem_eq_infConvOn {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) {v : E → ℝ}
    (hv : ContinuousOn v s) (ε : ℝ) (x : E) :
    ∃ y ∈ s, infConvOn s v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε) := by
  obtain ⟨y, hy, heq⟩ := exists_mem_eq_supConvOn hs hne hv.neg ε x
  refine ⟨y, hy, ?_⟩
  rw [infConvOn_def, heq]
  simp only [Pi.neg_apply]
  ring

/-- **Displacement bound for sup-convolution**: if `|u| ≤ M` on `s`, `x ∈ s`, `y ∈ s`, and `y`
attains `supConvOn s u ε x`, then `‖x - y‖ ≤ √(4 * ε * M)`. -/
theorem norm_sub_le_sqrt_of_eq_supConvOn {s : Set E} {u : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ z ∈ s, |u z| ≤ M) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (heq : supConvOn s u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε)) :
    ‖x - y‖ ≤ Real.sqrt (4 * ε * M) := by
  have hle : u x ≤ u y - ‖x - y‖ ^ 2 / (2 * ε) := by
    rw [← heq]
    exact le_supConvOn hε (fun z hz ↦ (abs_le.mp (hM z hz)).2) hx
  have hux := (abs_le.mp (hM x hx)).1
  have huy := (abs_le.mp (hM y hy)).2
  have hdiv : ‖x - y‖ ^ 2 / (2 * ε) ≤ 2 * M := by linarith
  have hsq : ‖x - y‖ ^ 2 ≤ 4 * ε * M := by
    have h2ε : (0 : ℝ) < 2 * ε := by positivity
    have hmul := (div_le_iff₀ h2ε).mp hdiv
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Displacement bound for inf-convolution**: if `|v| ≤ M` on `s`, `x ∈ s`, `y ∈ s`, and `y`
attains `infConvOn s v ε x`, then `‖x - y‖ ≤ √(4 * ε * M)`. -/
theorem norm_sub_le_sqrt_of_eq_infConvOn {s : Set E} {v : E → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ z ∈ s, |v z| ≤ M) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (heq : infConvOn s v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε)) :
    ‖x - y‖ ≤ Real.sqrt (4 * ε * M) := by
  refine norm_sub_le_sqrt_of_eq_supConvOn (u := -v) hε
    (fun z hz ↦ by simpa using hM z hz) hx hy ?_
  rw [infConvOn_def] at heq
  simp only [Pi.neg_apply]
  linarith

/-- **Pointwise convergence of sup-convolution**: if `u` is bounded on `s` and continuous at `x ∈ s`
within `s`, then `supConvOn s u ε x → u x` as `ε → 0⁺`. -/
theorem tendsto_supConvOn {s : Set E} {u : E → ℝ} {M : ℝ} (hM : ∀ z ∈ s, |u z| ≤ M)
    {x : E} (hx : x ∈ s) (hcont : ContinuousWithinAt u s x) :
    Tendsto (fun ε ↦ supConvOn s u ε x) (𝓝[>] 0) (𝓝 (u x)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (u x)).trans (hM x hx)
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.mp hcont (η / 2) (by positivity)
  have hbound_pos : 0 < δ ^ 2 / (4 * (M + 1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hbound_pos] with ε hε
  have hε0 : 0 < ε := hε.1
  have hlower : u x ≤ supConvOn s u ε x :=
    le_supConvOn hε0 (fun z hz ↦ (abs_le.mp (hM z hz)).2) hx
  have hupper : supConvOn s u ε x ≤ u x + η / 2 := by
    rw [supConvOn_def]
    have hne : s.Nonempty := ⟨x, hx⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hxy : dist y x < δ
    · have hclose := hδu hy hxy
      rw [Real.dist_eq] at hclose
      have hq : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
      linarith [(abs_lt.mp hclose).2]
    · push Not at hxy
      have hnorm : δ ≤ ‖x - y‖ := by
        rwa [dist_comm, dist_eq_norm] at hxy
      have hsq : δ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
      have h2ε : (0 : ℝ) < 2 * ε := by positivity
      have hpen : 2 * (M + 1) ≤ ‖x - y‖ ^ 2 / (2 * ε) := by
        rw [le_div_iff₀ h2ε]
        have hlt := (lt_div_iff₀ (show (0 : ℝ) < 4 * (M + 1) by positivity)).mp hε.2
        linarith
      have hux := (abs_le.mp (hM x hx)).1
      have huy := (abs_le.mp (hM y hy)).2
      linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

/-- **Pointwise convergence of inf-convolution**: if `v` is bounded on `s` and continuous at `x ∈ s`
within `s`, then `infConvOn s v ε x → v x` as `ε → 0⁺`. -/
theorem tendsto_infConvOn {s : Set E} {v : E → ℝ} {M : ℝ} (hM : ∀ z ∈ s, |v z| ≤ M)
    {x : E} (hx : x ∈ s) (hcont : ContinuousWithinAt v s x) :
    Tendsto (fun ε ↦ infConvOn s v ε x) (𝓝[>] 0) (𝓝 (v x)) := by
  have h := (tendsto_supConvOn (u := -v) (fun z hz ↦ by simpa using hM z hz) hx hcont.neg).neg
  simpa only [neg_supConvOn_neg, Pi.neg_apply, neg_neg] using h

/-- **Local Lipschitz regularity of sup-convolution**: if `s` and `t` are subsets of `E` with
`s.Nonempty`, `u` is bounded above on `s`, and `‖x - y‖ ≤ R` for all `x ∈ t`, `y ∈ s`, then
`supConvOn s u ε` is `(R / ε)`-Lipschitz on `t`. -/
theorem lipschitzOnWith_supConvOn {s t : Set E} (hs : s.Nonempty) {u : E → ℝ} {ε M R : ℝ}
    (hε : 0 < ε) (hM : ∀ y ∈ s, u y ≤ M) (hR : 0 ≤ R)
    (hdist : ∀ x ∈ t, ∀ y ∈ s, ‖x - y‖ ≤ R) :
    LipschitzOnWith (R / ε).toNNReal (supConvOn s u ε) t := by
  have oneside : ∀ x₁ ∈ t, ∀ x₂ ∈ t,
      supConvOn s u ε x₁ - supConvOn s u ε x₂ ≤ (R / ε) * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hsup : supConvOn s u ε x₁ ≤ supConvOn s u ε x₂ + (R / ε) * ‖x₁ - x₂‖ := by
      rw [supConvOn_def]
      refine csSup_le (hs.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h2 := sub_sq_le_supConvOn hε hM (x := x₂) hy
      have hdiff : ‖x₂ - y‖ ^ 2 - ‖x₁ - y‖ ^ 2 ≤ 2 * R * ‖x₁ - x₂‖ := by
        have htri : ‖x₂ - y‖ - ‖x₁ - y‖ ≤ ‖x₁ - x₂‖ := by
          have h := norm_sub_norm_le (x₂ - y) (x₁ - y)
          rw [sub_sub_sub_cancel_right, norm_sub_rev x₂ x₁] at h
          exact h
        have hsum : ‖x₂ - y‖ + ‖x₁ - y‖ ≤ 2 * R := by
          linarith [hdist x₁ hx₁ y hy, hdist x₂ hx₂ y hy]
        have hsum0 : 0 ≤ ‖x₂ - y‖ + ‖x₁ - y‖ := by positivity
        nlinarith [norm_nonneg (x₁ - x₂)]
      have hdiv : ‖x₂ - y‖ ^ 2 / (2 * ε) - ‖x₁ - y‖ ^ 2 / (2 * ε) ≤ (R / ε) * ‖x₁ - x₂‖ := by
        rw [← sub_div, div_le_iff₀ (show (0 : ℝ) < 2 * ε by positivity)]
        have hrhs : (R / ε) * ‖x₁ - x₂‖ * (2 * ε) = 2 * R * ‖x₁ - x₂‖ := by
          field_simp [hε.ne']
        linarith
      linarith
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨oneside x₁ hx₁ x₂ hx₂, by rw [norm_sub_rev]; exact oneside x₂ hx₂ x₁ hx₁⟩

/-- **Local Lipschitz regularity of inf-convolution**: if `s` and `t` are subsets of `E` with
`s.Nonempty`, `v` is bounded below on `s`, and `‖x - y‖ ≤ R` for all `x ∈ t`, `y ∈ s`, then
`infConvOn s v ε` is `(R / ε)`-Lipschitz on `t`. -/
theorem lipschitzOnWith_infConvOn {s t : Set E} (hs : s.Nonempty) {v : E → ℝ} {ε M R : ℝ}
    (hε : 0 < ε) (hM : ∀ y ∈ s, M ≤ v y) (hR : 0 ≤ R)
    (hdist : ∀ x ∈ t, ∀ y ∈ s, ‖x - y‖ ≤ R) :
    LipschitzOnWith (R / ε).toNNReal (infConvOn s v ε) t := by
  have h := lipschitzOnWith_supConvOn hs (u := -v) (M := -M) hε
    (fun y hy ↦ neg_le_neg (hM y hy)) hR hdist
  have hfun : infConvOn s v ε = -(supConvOn s (-v) ε) := funext fun x ↦ infConvOn_def s v ε x
  rw [hfun]
  simpa using h.neg

/-- `supConvOn s u ε` is continuous on all of `E` whenever `s` is nonempty and bounded and `u` is
bounded above on `s`. -/
theorem continuous_supConvOn {s : Set E} (hs : s.Nonempty) (hbdd : IsBounded s) {u : E → ℝ}
    {ε M : ℝ} (hε : 0 < ε) (hM : ∀ y ∈ s, u y ≤ M) :
    Continuous (supConvOn s u ε) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall x₀
  have hR : 0 ≤ max r 0 + 1 := by positivity
  have hlip := lipschitzOnWith_supConvOn (t := ball x₀ 1) hs hε hM hR fun x hx y hy ↦ by
    have h1 : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
    have h2 : ‖y - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hr hy
    have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - x₀) (y - x₀)
    linarith [le_max_left r 0]
  exact hlip.continuousOn.continuousAt (ball_mem_nhds x₀ zero_lt_one)

/-- `infConvOn s v ε` is continuous on all of `E` whenever `s` is nonempty and bounded and `v` is
bounded below on `s`. -/
theorem continuous_infConvOn {s : Set E} (hs : s.Nonempty) (hbdd : IsBounded s) {v : E → ℝ}
    {ε M : ℝ} (hε : 0 < ε) (hM : ∀ y ∈ s, M ≤ v y) :
    Continuous (infConvOn s v ε) := by
  have hfun : infConvOn s v ε = -(supConvOn s (-v) ε) := funext fun x ↦ infConvOn_def s v ε x
  rw [hfun]
  exact (continuous_supConvOn hs hbdd hε (fun y hy ↦ neg_le_neg (hM y hy))).neg

end SupInfConvNormed

section SupInfConvInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Global semiconvexity of sup-convolution**: for any nonempty `s`, bounded-above `u` on `s`,
and `ε > 0`, the function $x \mapsto u^\varepsilon(x) + \frac{1}{2\varepsilon}\|x\|^2$ is convex
on all of `E`. -/
theorem convexOn_supConvOn_add_sq {s : Set E} (hs : s.Nonempty) {u : E → ℝ} {ε M : ℝ}
    (hε : 0 < ε) (hM : ∀ y ∈ s, u y ≤ M) :
    ConvexOn ℝ univ (fun x ↦ supConvOn s u ε x + ‖x‖ ^ 2 / (2 * ε)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have haff : ∀ y ∈ s, ∀ z : E,
      (u y - ‖z - y‖ ^ 2 / (2 * ε)) + ‖z‖ ^ 2 / (2 * ε) =
        u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, z⟫_ℝ / ε := fun y _ z ↦ by
    have hexp : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪y, z⟫_ℝ + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hexp]
    field_simp [hε.ne']
    ring
  have hstep : ∀ y ∈ s,
      u y - ‖(a • x₁ + b • x₂) - y‖ ^ 2 / (2 * ε) + ‖a • x₁ + b • x₂‖ ^ 2 / (2 * ε) ≤
        a * (supConvOn s u ε x₁ + ‖x₁‖ ^ 2 / (2 * ε)) +
          b * (supConvOn s u ε x₂ + ‖x₂‖ ^ 2 / (2 * ε)) := fun y hy ↦ by
    have h1 := sub_sq_le_supConvOn hε hM (x := x₁) hy
    have h2 := sub_sq_le_supConvOn hε hM (x := x₂) hy
    have h1' : u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x₁⟫_ℝ / ε ≤
        supConvOn s u ε x₁ + ‖x₁‖ ^ 2 / (2 * ε) := by
      linarith [haff y hy x₁]
    have h2' : u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x₂⟫_ℝ / ε ≤
        supConvOn s u ε x₂ + ‖x₂‖ ^ 2 / (2 * ε) := by
      linarith [haff y hy x₂]
    rw [haff y hy (a • x₁ + b • x₂), inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hlin : u y - ‖y‖ ^ 2 / (2 * ε) + (a * ⟪y, x₁⟫_ℝ + b * ⟪y, x₂⟫_ℝ) / ε =
        a * (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x₁⟫_ℝ / ε) +
          b * (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x₂⟫_ℝ / ε) := by
      have hcomb : a * (u y - ‖y‖ ^ 2 / (2 * ε)) + b * (u y - ‖y‖ ^ 2 / (2 * ε)) =
          u y - ‖y‖ ^ 2 / (2 * ε) := by
        rw [← add_mul, hab, one_mul]
      linarith [show (a * ⟪y, x₁⟫_ℝ + b * ⟪y, x₂⟫_ℝ) / ε =
        a * (⟪y, x₁⟫_ℝ / ε) + b * (⟪y, x₂⟫_ℝ / ε) by ring]
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left h1' ha) (mul_le_mul_of_nonneg_left h2' hb)
  have hsup : supConvOn s u ε (a • x₁ + b • x₂) ≤
      a * (supConvOn s u ε x₁ + ‖x₁‖ ^ 2 / (2 * ε)) +
        b * (supConvOn s u ε x₂ + ‖x₂‖ ^ 2 / (2 * ε)) -
        ‖a • x₁ + b • x₂‖ ^ 2 / (2 * ε) := by
    rw [supConvOn_def]
    refine csSup_le (hs.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [hstep y hy]
  simpa only [smul_eq_mul] using le_sub_iff_add_le.mp hsup

/-- **Global semiconcavity of inf-convolution**: for any nonempty `s`, bounded-below `v` on `s`,
and `ε > 0`, the function $x \mapsto v_\varepsilon(x) - \frac{1}{2\varepsilon}\|x\|^2$ is concave
on all of `E`. -/
theorem concaveOn_infConvOn_sub_sq {s : Set E} (hs : s.Nonempty) {v : E → ℝ} {ε M : ℝ}
    (hε : 0 < ε) (hM : ∀ y ∈ s, M ≤ v y) :
    ConcaveOn ℝ univ (fun x ↦ infConvOn s v ε x - ‖x‖ ^ 2 / (2 * ε)) := by
  have h := (convexOn_supConvOn_add_sq hs (u := -v) (M := -M) hε
    (fun y hy ↦ neg_le_neg (hM y hy))).neg
  convert h using 1
  ext x
  simp only [Pi.neg_apply, infConvOn_def]
  ring

/-! ### Section 2: Magic Semijet Property of Sup-Convolution and Inf-Convolution -/

private lemma tendsto_ray_nhdsGT (x v : E) :
    Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Magic property of sup-convolution**: if `u` is bounded above on `s`, `U ⊆ s` is open,
`x ∈ U`, `y ∈ U` attains `supConvOn s u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε)`, and
`(p, X) ∈ upperSemijet U (supConvOn s u ε) x`, then:
1. $y = x + \varepsilon p$,
2. $(p, X) \in J^{2,+}_U u(y)$, and
3. $-(1 / \varepsilon)\,\mathrm{id}_E \le X$ in the Loewner order, i.e.
   $-\frac{1}{\varepsilon}\|v\|^2 \le \langle X v, v\rangle$ for all $v \in E$. -/
theorem mem_upperSemijet_of_supConvOn {s U : Set E} (hU : IsOpen U) (hUs : U ⊆ s)
    {u : E → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : ∀ z ∈ s, u z ≤ M) {x y p : E}
    {X : E →L[ℝ] E} (hy : y ∈ U) (heq : supConvOn s u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε))
    (hjet : (p, X) ∈ upperSemijet U (supConvOn s u ε) x) :
    y = x + ε • p ∧ (p, X) ∈ upperSemijet U u y ∧
      ∀ v : E, -(1 / ε) * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ := by
  rw [mem_upperSemijet_iff] at hjet
  rcases hjet with ⟨hxU, hXsymm, hbound⟩
  have hbound_nhds : ∀ η > 0, ∀ᶠ z in 𝓝 x,
      supConvOn s u ε z ≤ supConvOn s u ε x + ⟪p, z - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ + η * ‖z - x‖ ^ 2 := fun η hη ↦ by
    have h := hbound η hη
    rwa [hU.nhdsWithin_eq hxU] at h
  -- First, compare the upper semijet bound with the quadratic lower barrier at `y`.
  have hquad : ∀ η > 0, ∀ᶠ z in 𝓝 x,
      0 ≤ ⟪p - (1 / ε) • (y - x), z - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ + (1 / (2 * ε) + η) * ‖z - x‖ ^ 2 := fun η hη ↦ by
    filter_upwards [hbound_nhds η hη] with z hz
    have hlow := sub_sq_le_supConvOn hε hM (x := z) (hUs hy)
    have hexp : ‖z - y‖ ^ 2 - ‖x - y‖ ^ 2 =
        ‖z - x‖ ^ 2 - 2 * ⟪y - x, z - x⟫_ℝ := by
      have hsplit : z - y = (z - x) - (y - x) := by abel
      rw [hsplit, norm_sub_sq_real, norm_sub_rev x y, real_inner_comm (z - x)]
      ring
    have hsub : -(‖z - y‖ ^ 2 / (2 * ε)) + ‖x - y‖ ^ 2 / (2 * ε) =
        ⟪(1 / ε) • (y - x), z - x⟫_ℝ - ‖z - x‖ ^ 2 / (2 * ε) := by
      rw [real_inner_smul_left]
      have hfrac : -(‖z - y‖ ^ 2 / (2 * ε)) + ‖x - y‖ ^ 2 / (2 * ε) =
          -(‖z - y‖ ^ 2 - ‖x - y‖ ^ 2) / (2 * ε) := by ring
      rw [hfrac, hexp]
      field_simp [hε.ne']
      ring
    rw [inner_sub_left]
    linarith [show 1 / (2 * ε) * ‖z - x‖ ^ 2 = ‖z - x‖ ^ 2 / (2 * ε) by ring]
  -- Deduce `p = (1 / ε) • (y - x)` along rays `z = x + t • v`.
  have hp_eq : p = (1 / ε) • (y - x) := by
    have hle0 : ∀ v : E, 0 ≤ ⟪p - (1 / ε) • (y - x), v⟫_ℝ := fun v ↦ by
      have hray := tendsto_ray_nhdsGT x v
      set c : ℝ := (1 / 2 : ℝ) * ⟪X v, v⟫_ℝ + (1 / (2 * ε) + 1) * ‖v‖ ^ 2
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪p - (1 / ε) • (y - x), v⟫_ℝ + t * c := by
        filter_upwards [self_mem_nhdsWithin, hray.eventually (hquad 1 one_pos)] with t ht htz
        have ht0 : 0 < t := ht
        simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at htz
        have hfac : 0 ≤ t * (⟪p - (1 / ε) • (y - x), v⟫_ℝ + t * c) := by
          simp only [c]
          linarith
        exact nonneg_of_mul_nonneg_right hfac ht0
      have hcont_lin : Continuous (fun t : ℝ ↦ ⟪p - (1 / ε) • (y - x), v⟫_ℝ + t * c) := by
        fun_prop
      have hlim : Tendsto (fun t : ℝ ↦ ⟪p - (1 / ε) • (y - x), v⟫_ℝ + t * c) (𝓝[>] 0)
          (𝓝 ⟪p - (1 / ε) • (y - x), v⟫_ℝ) := by
        simpa using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim hev
    have hzero : p - (1 / ε) • (y - x) = 0 := by
      have h1 := hle0 (-(p - (1 / ε) • (y - x)))
      rw [inner_neg_right, real_inner_self_eq_norm_sq] at h1
      have hnorm0 : ‖p - (1 / ε) • (y - x)‖ = 0 := by
        nlinarith [norm_nonneg (p - (1 / ε) • (y - x))]
      exact norm_eq_zero.mp hnorm0
    exact sub_eq_zero.mp hzero
  have hy_eq : y = x + ε • p := by
    rw [hp_eq, smul_smul, mul_one_div_cancel hε.ne', one_smul, add_sub_cancel]
  -- Deduce `-(1 / ε) * ‖v‖ ^ 2 ≤ ⟪X v, v⟫` along rays `z = x + t • v`.
  have hloewner : ∀ v : E, -(1 / ε) * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ := fun v ↦ by
    have hfor_eta : ∀ η > 0, -(1 / ε) * ‖v‖ ^ 2 - 2 * η * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ := fun η hη ↦ by
      have hray := tendsto_ray_nhdsGT x v
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          0 ≤ (1 / 2 : ℝ) * ⟪X v, v⟫_ℝ + (1 / (2 * ε) + η) * ‖v‖ ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, hray.eventually (hquad η hη)] with t ht htz
        have ht0 : 0 < t := ht
        rw [hp_eq, sub_self, inner_zero_left, zero_add] at htz
        simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at htz
        have hfac : 0 ≤ t ^ 2 * ((1 / 2 : ℝ) * ⟪X v, v⟫_ℝ + (1 / (2 * ε) + η) * ‖v‖ ^ 2) := by
          linarith
        exact nonneg_of_mul_nonneg_right hfac (sq_pos_of_pos ht0)
      obtain ⟨_, ht⟩ := hev.exists
      have hhalf : (1 / (2 * ε) + η) * ‖v‖ ^ 2 =
          (1 / 2 : ℝ) * ((1 / ε) * ‖v‖ ^ 2) + η * ‖v‖ ^ 2 := by ring
      linarith
    by_contra hlt
    push Not at hlt
    by_cases hv : v = 0
    · simp [hv] at hlt
    · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      set η : ℝ := (-(1 / ε) * ‖v‖ ^ 2 - ⟪X v, v⟫_ℝ) / (4 * ‖v‖ ^ 2)
      have hη : 0 < η := div_pos (by linarith) (by positivity)
      have hcontra := hfor_eta η hη
      have hmul : 2 * η * ‖v‖ ^ 2 = (-(1 / ε) * ‖v‖ ^ 2 - ⟪X v, v⟫_ℝ) / 2 := by
        simp only [η]
        field_simp [hv2.ne']
        ring
      linarith
  -- Finally, transfer `(p, X)` to `upperSemijet U u y` via the shift `z = x + (w - y)`.
  have hjet_y : (p, X) ∈ upperSemijet U u y := by
    rw [mem_upperSemijet_iff]
    refine ⟨hy, hXsymm, fun η hη ↦ ?_⟩
    rw [hU.nhdsWithin_eq hy]
    have hshift_cont : Continuous (fun w : E ↦ x + (w - y)) := by fun_prop
    have hshift : Tendsto (fun w : E ↦ x + (w - y)) (𝓝 y) (𝓝 x) := by
      simpa using hshift_cont.tendsto y
    filter_upwards [hU.mem_nhds hy, hshift.eventually (hbound_nhds η hη)] with w hwU hwz
    have hlow : u w - ‖x - y‖ ^ 2 / (2 * ε) ≤ supConvOn s u ε (x + (w - y)) := by
      have h := sub_sq_le_supConvOn hε hM (x := x + (w - y)) (hUs hwU)
      have hdiff : x + (w - y) - w = x - y := by abel
      rwa [hdiff] at h
    have hsub : x + (w - y) - x = w - y := by abel
    rw [hsub, heq] at hwz
    linarith
  exact ⟨hy_eq, hjet_y, hloewner⟩

/-- **Magic property of inf-convolution**: if `v` is bounded below on `s`, `U ⊆ s` is open,
`x ∈ U`, `y ∈ U` attains `infConvOn s v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε)`, and
`(p, X) ∈ lowerSemijet U (infConvOn s v ε) x`, then:
1. $y = x - \varepsilon p$,
2. $(p, X) \in J^{2,-}_U v(y)$, and
3. $X \le (1 / \varepsilon)\,\mathrm{id}_E$ in the Loewner order, i.e.
   $\langle X w, w\rangle \le \frac{1}{\varepsilon}\|w\|^2$ for all $w \in E$. -/
theorem mem_lowerSemijet_of_infConvOn {s U : Set E} (hU : IsOpen U) (hUs : U ⊆ s)
    {v : E → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : ∀ z ∈ s, M ≤ v z) {x y p : E}
    {X : E →L[ℝ] E} (hy : y ∈ U) (heq : infConvOn s v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε))
    (hjet : (p, X) ∈ lowerSemijet U (infConvOn s v ε) x) :
    y = x - ε • p ∧ (p, X) ∈ lowerSemijet U v y ∧
      ∀ w : E, ⟪X w, w⟫_ℝ ≤ (1 / ε) * ‖w‖ ^ 2 := by
  have heq' : supConvOn s (-v) ε x = (-v) y - ‖x - y‖ ^ 2 / (2 * ε) := by
    rw [infConvOn_def] at heq
    simp only [Pi.neg_apply]
    linarith
  have hjet' : (-p, -X) ∈ upperSemijet U (supConvOn s (-v) ε) x := by
    have h := mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hjet
    have hfun : -(infConvOn s v ε) = supConvOn s (-v) ε := by
      ext z
      rw [Pi.neg_apply, infConvOn_def, neg_neg]
    rwa [hfun] at h
  obtain ⟨hy_eq, hmem, hloew⟩ := mem_upperSemijet_of_supConvOn hU hUs hε
    (fun z hz ↦ neg_le_neg (hM z hz)) hy heq' hjet'
  refine ⟨?_, mem_lowerSemijet_iff_neg_mem_upperSemijet.mpr hmem, fun w ↦ ?_⟩
  · rw [hy_eq, smul_neg, sub_eq_add_neg]
  · have hw := hloew w
    simp only [_root_.neg_apply, inner_neg_left] at hw
    linarith

end SupInfConvInner

/-! ### Section 3: Jensen's Lemma for Semiconvex Functions -/

section PerturbedMaximizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of points $x \in B(x_0, r)$ at which some linear perturbation
$y \mapsto u(y) + \langle p, y \rangle$ with $\|p\| \le \delta$ attains a maximum on
$\overline{B}(x_0, r)$. -/
def perturbedMaximizers (u : E → ℝ) (x₀ : E) (r δ : ℝ) : Set E :=
  {x ∈ ball x₀ r | ∃ p ∈ closedBall (0 : E) δ,
    ∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ}

/-- Definitional unfolding of `perturbedMaximizers`. -/
theorem perturbedMaximizers_def (u : E → ℝ) (x₀ : E) (r δ : ℝ) :
    perturbedMaximizers u x₀ r δ =
      {x ∈ ball x₀ r | ∃ p ∈ closedBall (0 : E) δ,
        ∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ} := by
  rw [perturbedMaximizers]

@[simp, grind =]
theorem mem_perturbedMaximizers_iff {u : E → ℝ} {x₀ : E} {r δ : ℝ} {x : E} :
    x ∈ perturbedMaximizers u x₀ r δ ↔
      x ∈ ball x₀ r ∧ ∃ p ∈ closedBall (0 : E) δ,
        ∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ := by
  rw [perturbedMaximizers_def]; rfl

/-- If $w(x) = u(x) + \frac{C}{2}\|x\|^2$ is convex on `E` and $u + \langle p, \cdot \rangle$
attains a maximum on $\overline{B}(x_0, r)$ at an interior point $x \in B(x_0, r)$, then
$q = C x - p$ is the unique global subgradient of $w$ at $x$. -/
private lemma subgradient_eq_of_isMaxOn_ball {u : E → ℝ} {C : ℝ}
    {x₀ x p q : E} {r : ℝ} (hx : x ∈ ball x₀ r)
    (hmax : ∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ)
    (hq : ∀ y : E, u x + (C / 2) * ‖x‖ ^ 2 + ⟪y - x, q⟫_ℝ ≤ u y + (C / 2) * ‖y‖ ^ 2) :
    q = C • x - p := by
  have hball_nhds : closedBall x₀ r ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hle0 : ∀ v : E, ⟪v, q - (C • x - p)⟫_ℝ ≤ 0 := fun v ↦ by
    have hray := tendsto_ray_nhdsGT x v
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v, q - (C • x - p)⟫_ℝ ≤ t * ((C / 2) * ‖v‖ ^ 2) := by
      filter_upwards [self_mem_nhdsWithin, hray.eventually hball_nhds] with t ht htz
      have ht0 : 0 < t := ht
      have h1 := hq (x + t • v)
      have h2 := hmax (x + t • v) htz
      have hnorm : (C / 2) * ‖x + t • v‖ ^ 2 - (C / 2) * ‖x‖ ^ 2 =
          t * (C * ⟪v, x⟫_ℝ) + t * (t * ((C / 2) * ‖v‖ ^ 2)) := by
        have hsq : ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪v, x⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht0, mul_pow, real_inner_comm x v]
          ring
        rw [hsq]
        ring
      have hp_inner : ⟪p, x + t • v⟫_ℝ - ⟪p, x⟫_ℝ = t * ⟪v, p⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_comm p v]
        ring
      have hq_inner : ⟪x + t • v - x, q⟫_ℝ = t * ⟪v, q⟫_ℝ := by
        rw [add_sub_cancel_left, real_inner_smul_left]
      have hsub : t * ⟪v, q - (C • x - p)⟫_ℝ =
          t * ⟪v, q⟫_ℝ - t * (C * ⟪v, x⟫_ℝ) + t * ⟪v, p⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right, real_inner_smul_right]
        ring
      have hcomb : t * ⟪v, q - (C • x - p)⟫_ℝ ≤ t * (t * ((C / 2) * ‖v‖ ^ 2)) := by
        linarith
      exact le_of_mul_le_mul_left hcomb ht0
    have hcont_t : Continuous (fun t : ℝ ↦ t * ((C / 2) * ‖v‖ ^ 2)) := by fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ t * ((C / 2) * ‖v‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont_t.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  have h0 : q - (C • x - p) = 0 := by
    have hnorm := hle0 (q - (C • x - p))
    rw [real_inner_self_eq_norm_sq] at hnorm
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (q - (C • x - p))])
  exact sub_eq_zero.mp h0

/-- The quadratic function $x \mapsto \frac{1}{2}\|x\|^2$ is convex on `E`. -/
private lemma convexOn_half_norm_sq : ConvexOn ℝ univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have ha2 : a = a * (a + b) := by rw [hab, mul_one]
    have hb2 : b = b * (a + b) := by rw [hab, mul_one]
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  have h3 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (a • x + b • y)]
  simp only [smul_eq_mul]
  linarith

end PerturbedMaximizers

section JensenLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact local Lipschitz estimate for the slope map on perturbed maximizers: if $x_1, x_2 \in
B(x_0, r / 4)$ and $\|p_1\|, \|p_2\| \le C r / 8$, then the test point
$z = x_1 + C^{-1}(q_2 - q_1)$ lies inside $\overline{B}(x_0, r)$, yielding the sharp inequality
$\|q_2 - q_1\| \le C \|x_2 - x_1\|$ and hence $\|p_2 - p_1\| \le 2 C \|x_2 - x_1\|$. -/
private lemma norm_sub_le_two_mul_of_perturbedMaximizers {u : E → ℝ} {C : ℝ} (hC : 0 < C)
    (hconv : ConvexOn ℝ univ (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2))
    {x₀ x₁ x₂ p₁ p₂ : E} {r : ℝ} (hr : 0 < r)
    (hx₁ : x₁ ∈ ball x₀ (r / 4)) (hx₂ : x₂ ∈ ball x₀ (r / 4))
    (hp₁ : ‖p₁‖ ≤ C * r / 8) (hp₂ : ‖p₂‖ ≤ C * r / 8)
    (hmax₁ : ∀ y ∈ closedBall x₀ r, u y + ⟪p₁, y⟫_ℝ ≤ u x₁ + ⟪p₁, x₁⟫_ℝ)
    (hmax₂ : ∀ y ∈ closedBall x₀ r, u y + ⟪p₂, y⟫_ℝ ≤ u x₂ + ⟪p₂, x₂⟫_ℝ) :
    ‖p₂ - p₁‖ ≤ 2 * C * ‖x₂ - x₁‖ := by
  set w : E → ℝ := fun x ↦ u x + (C / 2) * ‖x‖ ^ 2
  set q₁ : E := C • x₁ - p₁
  set q₂ : E := C • x₂ - p₂
  have hball_sub : ball x₀ (r / 4) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hsub₁ : ∀ y : E, w x₁ + ⟪y - x₁, q₁⟫_ℝ ≤ w y := by
    obtain ⟨q, hq⟩ := hconv.exists_forall_add_inner_le isOpen_univ (mem_univ x₁)
    have hq_eq : q = q₁ := subgradient_eq_of_isMaxOn_ball (hball_sub hx₁) hmax₁
      (fun y ↦ hq y (mem_univ y))
    simpa [hq_eq, w] using fun y ↦ hq y (mem_univ y)
  have hsub₂ : ∀ y : E, w x₂ + ⟪y - x₂, q₂⟫_ℝ ≤ w y := by
    obtain ⟨q, hq⟩ := hconv.exists_forall_add_inner_le isOpen_univ (mem_univ x₂)
    have hq_eq : q = q₂ := subgradient_eq_of_isMaxOn_ball (hball_sub hx₂) hmax₂
      (fun y ↦ hq y (mem_univ y))
    simpa [hq_eq, w] using fun y ↦ hq y (mem_univ y)
  -- Quadratic upper barriers for `w` at `x₁` and `x₂` on `closedBall x₀ r`.
  have hup : ∀ {x p : E},
      (∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ) →
      ∀ y ∈ closedBall x₀ r,
        w y ≤ w x + ⟪C • x - p, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := fun {x p} hmax y hy ↦ by
    have hnorm : (C / 2) * ‖y‖ ^ 2 - (C / 2) * ‖x‖ ^ 2 =
        C * ⟪x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := by
      have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        have h : y = x + (y - x) := by abel
        conv_lhs => rw [h]
        rw [norm_add_sq_real]
      rw [hsq]
      ring
    have hm := hmax y hy
    have hinner : ⟪C • x - p, y - x⟫_ℝ = C * ⟪x, y - x⟫_ℝ - ⟪p, y⟫_ℝ + ⟪p, x⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, inner_sub_right p y x]
      ring
    simp only [w]
    linarith
  -- Check that `z = x₁ + (1 / C) • (q₂ - q₁)` lies in `closedBall x₀ r`.
  set z : E := x₁ + (1 / C) • (q₂ - q₁)
  have hz : z ∈ closedBall x₀ r := by
    rw [mem_closedBall, dist_eq_norm]
    have hx₁d : ‖x₁ - x₀‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hx₁
    have hx₂d : ‖x₂ - x₀‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hx₂
    have hqdiff : q₂ - q₁ = C • (x₂ - x₁) - (p₂ - p₁) := by
      simp only [q₁, q₂, smul_sub]
      abel
    have hstep : ‖(1 / C) • (q₂ - q₁)‖ ≤ 3 * r / 4 := by
      rw [hqdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hC)]
      have h1 : ‖C • (x₂ - x₁) - (p₂ - p₁)‖ ≤ C * ‖x₂ - x₁‖ + (‖p₂‖ + ‖p₁‖) := by
        calc ‖C • (x₂ - x₁) - (p₂ - p₁)‖
            ≤ ‖C • (x₂ - x₁)‖ + ‖p₂ - p₁‖ := norm_sub_le _ _
          _ ≤ C * ‖x₂ - x₁‖ + (‖p₂‖ + ‖p₁‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC]
              linarith [norm_sub_le p₂ p₁]
      have hx12 : ‖x₂ - x₁‖ ≤ r / 2 := by
        have htri : ‖x₂ - x₁‖ ≤ ‖x₂ - x₀‖ + ‖x₁ - x₀‖ := by
          simpa [sub_sub_sub_cancel_right] using norm_sub_le (x₂ - x₀) (x₁ - x₀)
        linarith
      have hbound : C * ‖x₂ - x₁‖ + (‖p₂‖ + ‖p₁‖) ≤ C * (3 * r / 4) := by nlinarith
      calc (1 / C) * ‖C • (x₂ - x₁) - (p₂ - p₁)‖
          ≤ (1 / C) * (C * (3 * r / 4)) :=
            mul_le_mul_of_nonneg_left (h1.trans hbound) (by positivity)
        _ = 3 * r / 4 := by field_simp [hC.ne']
    have htri : ‖z - x₀‖ ≤ ‖x₁ - x₀‖ + ‖(1 / C) • (q₂ - q₁)‖ := by
      simpa [z, add_sub_right_comm] using norm_add_le (x₁ - x₀) ((1 / C) • (q₂ - q₁))
    linarith
  -- Combine `w x₂ + ⟪z - x₂, q₂⟫ ≤ w z ≤ w x₁ + ⟪q₁, z - x₁⟫ + (C/2)‖z - x₁‖²` and `hup hmax₂ x₁`.
  have hlow_z := hsub₂ z
  have hup_z : w z ≤ w x₁ + ⟪q₁, z - x₁⟫_ℝ + (C / 2) * ‖z - x₁‖ ^ 2 := hup hmax₁ z hz
  have hup_x₁ : w x₁ ≤ w x₂ + ⟪q₂, x₁ - x₂⟫_ℝ + (C / 2) * ‖x₁ - x₂‖ ^ 2 :=
    hup hmax₂ x₁ (ball_subset_closedBall (hball_sub hx₁))
  have hz_x₁ : z - x₁ = (1 / C) • (q₂ - q₁) := add_sub_cancel_left x₁ _
  have hz_x₂ : z - x₂ = (z - x₁) + (x₁ - x₂) := by abel
  have hinner_diff : ⟪z - x₂, q₂⟫_ℝ - ⟪q₁, z - x₁⟫_ℝ =
      (1 / C) * ‖q₂ - q₁‖ ^ 2 + ⟪q₂, x₁ - x₂⟫_ℝ := by
    rw [hz_x₂, inner_add_left, real_inner_comm q₂ (z - x₁), real_inner_comm q₂ (x₁ - x₂),
      add_sub_right_comm, ← inner_sub_left, hz_x₁, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hnorm_z : (C / 2) * ‖z - x₁‖ ^ 2 = (1 / (2 * C)) * ‖q₂ - q₁‖ ^ 2 := by
    rw [hz_x₁, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hC), mul_pow]
    field_simp [hC.ne']
  have hq_sq : ‖q₂ - q₁‖ ^ 2 ≤ (C * ‖x₂ - x₁‖) ^ 2 := by
    have hhalf_q : (1 / C) * ‖q₂ - q₁‖ ^ 2 - (1 / (2 * C)) * ‖q₂ - q₁‖ ^ 2 =
        (1 / (2 * C)) * ‖q₂ - q₁‖ ^ 2 := by ring
    have hcomb : (1 / (2 * C)) * ‖q₂ - q₁‖ ^ 2 ≤ (C / 2) * ‖x₁ - x₂‖ ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 2 * C by positivity)
    have hlhs : 2 * C * ((1 / (2 * C)) * ‖q₂ - q₁‖ ^ 2) = ‖q₂ - q₁‖ ^ 2 := by
      field_simp [hC.ne']
    have hrhs : 2 * C * ((C / 2) * ‖x₁ - x₂‖ ^ 2) = (C * ‖x₂ - x₁‖) ^ 2 := by
      rw [norm_sub_rev]
      ring
    linarith
  have hq_le : ‖q₂ - q₁‖ ≤ C * ‖x₂ - x₁‖ := by
    have hnonneg : 0 ≤ C * ‖x₂ - x₁‖ := mul_nonneg hC.le (norm_nonneg _)
    nlinarith [norm_nonneg (q₂ - q₁)]
  have hp_eq : p₂ - p₁ = C • (x₂ - x₁) - (q₂ - q₁) := by
    simp only [q₁, q₂, smul_sub]
    abel
  calc ‖p₂ - p₁‖
      = ‖C • (x₂ - x₁) - (q₂ - q₁)‖ := by rw [hp_eq]
    _ ≤ ‖C • (x₂ - x₁)‖ + ‖q₂ - q₁‖ := norm_sub_le _ _
    _ = C * ‖x₂ - x₁‖ + ‖q₂ - q₁‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC]
    _ ≤ 2 * C * ‖x₂ - x₁‖ := by linarith

/-- For a continuous function `u` with a strict maximum on `closedBall x₀ r` at `x₀`, every
sufficiently small linear perturbation `u + ⟪p, ·⟫` attains its maximum on `closedBall x₀ r`
inside the strictly smaller ball `ball x₀ (r / 4)`. -/
private lemma exists_delta_perturbedMaximizers {u : E → ℝ} (hu_cont : Continuous u)
    {x₀ : E} {r δ cap : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hcap : 0 < cap)
    (hmax : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → u x < u x₀) :
    ∃ δ₀ > 0, δ₀ ≤ δ ∧ δ₀ ≤ cap ∧
      ∀ p ∈ ball (0 : E) δ₀, ∃ x ∈ ball x₀ (r / 4),
        ∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ := by
  set A : Set E := closedBall x₀ r \ ball x₀ (r / 4)
  by_cases hA : A.Nonempty
  · have hA_comp : IsCompact A := (isCompact_closedBall x₀ r).diff isOpen_ball
    obtain ⟨y₁, hy₁A, hy₁max⟩ := hA_comp.exists_isMaxOn hA hu_cont.continuousOn
    have hy₁_ne : y₁ ≠ x₀ := fun heq ↦ hy₁A.2
      (by simpa [heq, mem_ball, dist_self] using (by positivity : (0 : ℝ) < r / 4))
    set m : ℝ := u x₀ - u y₁
    have hm : 0 < m := sub_pos.mpr (hmax y₁ hy₁A.1 hy₁_ne)
    set δ₀ : ℝ := min (min δ cap) (m / (2 * r))
    refine ⟨δ₀, lt_min (lt_min hδ hcap) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), fun p hp ↦ ?_⟩
    have hcont_p : ContinuousOn (fun y ↦ u y + ⟪p, y⟫_ℝ) (closedBall x₀ r) :=
      (hu_cont.add (innerSL ℝ p).continuous).continuousOn
    obtain ⟨x, hx, hxmax⟩ :=
      (isCompact_closedBall x₀ r).exists_isMaxOn ⟨x₀, mem_closedBall_self hr.le⟩ hcont_p
    refine ⟨x, ?_, fun y hy ↦ hxmax hy⟩
    by_contra hxA
    have hux : u x ≤ u y₁ := hy₁max ⟨hx, hxA⟩
    have hpx : ⟪p, x - x₀⟫_ℝ ≤ ‖p‖ * r :=
      (real_inner_le_norm p (x - x₀)).trans (mul_le_mul_of_nonneg_left
        (by simpa [mem_closedBall, dist_eq_norm] using hx) (norm_nonneg p))
    have hp_lt : ‖p‖ < m / (2 * r) :=
      (by simpa [mem_ball, dist_zero_right] using hp : ‖p‖ < δ₀).trans_le (min_le_right _ _)
    have hpr : ‖p‖ * r < m / 2 := by
      have hmul := mul_lt_mul_of_pos_right hp_lt hr
      have hcancel : m / (2 * r) * r = m / 2 := by field_simp [hr.ne']
      linarith
    have hx0 : u x₀ + ⟪p, x₀⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ := hxmax (mem_closedBall_self hr.le)
    have hsub_inner : ⟪p, x⟫_ℝ - ⟪p, x₀⟫_ℝ = ⟪p, x - x₀⟫_ℝ := (inner_sub_right p x x₀).symm
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    refine ⟨min δ cap, lt_min hδ hcap, min_le_left _ _, min_le_right _ _, fun p _ ↦ ?_⟩
    have hcont_p : ContinuousOn (fun y ↦ u y + ⟪p, y⟫_ℝ) (closedBall x₀ r) :=
      (hu_cont.add (innerSL ℝ p).continuous).continuousOn
    obtain ⟨x, hx, hxmax⟩ :=
      (isCompact_closedBall x₀ r).exists_isMaxOn ⟨x₀, mem_closedBall_self hr.le⟩ hcont_p
    refine ⟨x, ?_, fun y hy ↦ hxmax hy⟩
    by_contra hxA
    have : x ∈ A := ⟨hx, hxA⟩
    rwa [hA] at this

/-- Gradient of $z \mapsto \frac{C}{2}\|z\|^2$ at `x` is `C • x`. -/
private lemma hasGradientAt_half_mul_norm_sq (C : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ (C / 2) * ‖z‖ ^ 2) (C • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (C / 2)
  have hfun : (fun z : E ↦ (C / 2) * ⟪id z, id z⟫_ℝ) = (fun z : E ↦ (C / 2) * ‖z‖ ^ 2) :=
    funext fun z ↦ congrArg ((C / 2) * ·) (real_inner_self_eq_norm_sq z)
  rw [hfun] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, id_eq]
  rw [real_inner_comm x v]
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **Jensen's Lemma (positive Haar measure of perturbed maximizers)**: let `E` be a
finite-dimensional real inner product space with an additive Haar measure `μ`, let `C ≥ 0`, and
suppose $x \mapsto u(x) + \frac{C}{2}\|x\|^2$ is convex on `E`. If `u` attains a strict maximum on
$\overline{B}(x_0, r)$ ($r > 0$) at $x_0$, then for every $\delta > 0$, the set
`perturbedMaximizers u x₀ r δ` has strictly positive Haar measure. -/
theorem jensen_lemma_measure_pos {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hconv : ConvexOn ℝ univ (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2))
    {x₀ : E} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hmax : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → u x < u x₀) :
    0 < μ (perturbedMaximizers u x₀ r δ) := by
  set C' : ℝ := C + 1
  have hC' : 0 < C' := by positivity
  have hconv' : ConvexOn ℝ univ (fun x ↦ u x + (C' / 2) * ‖x‖ ^ 2) := by
    convert hconv.add (convexOn_half_norm_sq (E := E)) using 1
    ext x
    simp only [Pi.add_apply, C']
    ring
  have hu_cont : Continuous u := by
    have hsub := hconv'.locallyLipschitz.continuous.sub
      (show Continuous (fun x : E ↦ (C' / 2) * ‖x‖ ^ 2) by fun_prop)
    convert hsub using 1
    ext x
    simp
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le_δ, hδ₀_le_C, hδ₀_in⟩ :=
    exists_delta_perturbedMaximizers hu_cont hr hδ (by positivity : (0 : ℝ) < C' * r / 8) hmax
  set K₀ : Set E :=
    {x ∈ ball x₀ (r / 4) | ∃ p ∈ ball (0 : E) δ₀,
      ∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ}
  have hK₀_sub : K₀ ⊆ perturbedMaximizers u x₀ r δ := by
    rintro x ⟨hx, p, hp, hpx⟩
    rw [mem_perturbedMaximizers_iff]
    refine ⟨ball_subset_ball (by linarith) hx, p, ?_, hpx⟩
    exact mem_closedBall_zero_iff.mpr
      ((by simpa [mem_ball, dist_zero_right] using hp : ‖p‖ < δ₀).le.trans hδ₀_le_δ)
  classical
  let P : E → E := fun x ↦
    if hx : ∃ p ∈ ball (0 : E) δ₀,
        ∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ
    then hx.choose else 0
  have hP_spec : ∀ x ∈ K₀, P x ∈ ball (0 : E) δ₀ ∧
      ∀ y ∈ closedBall x₀ r, u y + ⟪P x, y⟫_ℝ ≤ u x + ⟪P x, x⟫_ℝ := fun x hx ↦ by
    have hPx : P x = hx.2.choose := by simp only [P, hx.2, ↓reduceDIte]
    rw [hPx]
    exact hx.2.choose_spec
  have hP_lip : LipschitzOnWith (2 * C').toNNReal P K₀ := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, norm_sub_rev (P x₁),
      norm_sub_rev x₁]
    have hp₁_norm : ‖P x₁‖ ≤ C' * r / 8 :=
      (by simpa [mem_ball, dist_zero_right] using (hP_spec x₁ hx₁).1 : ‖P x₁‖ < δ₀).le.trans
        hδ₀_le_C
    have hp₂_norm : ‖P x₂‖ ≤ C' * r / 8 :=
      (by simpa [mem_ball, dist_zero_right] using (hP_spec x₂ hx₂).1 : ‖P x₂‖ < δ₀).le.trans
        hδ₀_le_C
    exact norm_sub_le_two_mul_of_perturbedMaximizers hC' hconv' hr hx₁.1 hx₂.1
      hp₁_norm hp₂_norm (hP_spec x₁ hx₁).2 (hP_spec x₂ hx₂).2
  have hball_sub_img : ball (0 : E) δ₀ ⊆ P '' K₀ := fun p hp ↦ by
    obtain ⟨x, hx_ball, hxmax⟩ := hδ₀_in p hp
    have hxK₀ : x ∈ K₀ := ⟨hx_ball, p, hp, hxmax⟩
    refine ⟨x, hxK₀, ?_⟩
    obtain ⟨q, hq⟩ := hconv'.exists_forall_add_inner_le isOpen_univ (mem_univ x)
    have hq1 := subgradient_eq_of_isMaxOn_ball (ball_subset_ball (by linarith) hx_ball)
      hxmax (fun y ↦ hq y (mem_univ y))
    have hq2 := subgradient_eq_of_isMaxOn_ball (ball_subset_ball (by linarith) hx_ball)
      (hP_spec x hxK₀).2 (fun y ↦ hq y (mem_univ y))
    exact sub_right_inj.mp (hq2.symm.trans hq1)
  have hK₀_pos : 0 < μ K₀ := by
    by_contra hnot
    have himg0 : μ (P '' K₀) = 0 :=
      hP_lip.addHaar_image_eq_zero μ μ le_rfl (nonpos_iff_eq_zero.mp (not_lt.mp hnot))
    have hle : μ (ball (0 : E) δ₀) ≤ μ (P '' K₀) := measure_mono hball_sub_img
    rw [himg0] at hle
    exact (measure_ball_pos μ 0 hδ₀_pos).not_ge hle
  exact hK₀_pos.trans_le (measure_mono hK₀_sub)

/-- **Jensen's Lemma with full-measure intersection**: under the hypotheses of
`jensen_lemma_measure_pos`, for any set `S : Set E` whose complement is `μ`-null, the intersection
`perturbedMaximizers u x₀ r δ ∩ S` still has strictly positive Haar measure. -/
theorem jensen_lemma_inter_measure_pos {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hconv : ConvexOn ℝ univ (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2))
    {x₀ : E} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hmax : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → u x < u x₀)
    {S : Set E} (hS : μ Sᶜ = 0) :
    0 < μ (perturbedMaximizers u x₀ r δ ∩ S) := by
  have hpos := jensen_lemma_measure_pos (μ := μ) hC hconv hr hδ hmax
  have hsub : perturbedMaximizers u x₀ r δ ⊆ (perturbedMaximizers u x₀ r δ ∩ S) ∪ Sᶜ :=
    fun x hx ↦ by by_cases hxS : x ∈ S; exacts [Or.inl ⟨hx, hxS⟩, Or.inr hxS]
  have hle : μ (perturbedMaximizers u x₀ r δ) ≤
      μ (perturbedMaximizers u x₀ r δ ∩ S) + μ Sᶜ :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [hS, add_zero] at hle
  exact hpos.trans_le hle

/-- **Jensen's Lemma with Alexandrov second-order differentiability**: under the hypotheses of
`jensen_lemma_measure_pos`, there exist `x ∈ ball x₀ r`, `p ∈ closedBall 0 δ`, and a positive
symmetric operator `A : E →L[ℝ] E` such that:
1. $y \mapsto u(y) + \langle p, y \rangle$ attains its maximum on $\overline{B}(x_0, r)$ at `x`;
2. `u` is differentiable at `x` with $\nabla u(x) = -p$;
3. $w(y) = u(y) + \frac{C}{2}\|y\|^2$ has the Alexandrov second-order Taylor expansion with Hessian
   `A` at `x`; and
4. the symmetric operator $X = A - C\,\mathrm{id}_E$ satisfies
   $(-p, X) \in J^{2,+}_{B(x_0, r)} u(x) \cap J^{2,-}_{B(x_0, r)} u(x)$ and $X \le 0$. -/
theorem jensen_lemma_alexandrov {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hconv : ConvexOn ℝ univ (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2))
    {x₀ : E} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hmax : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → u x < u x₀) :
    ∃ x ∈ ball x₀ r, ∃ p ∈ closedBall (0 : E) δ,
      (∀ y ∈ closedBall x₀ r, u y + ⟪p, y⟫_ℝ ≤ u x + ⟪p, x⟫_ℝ) ∧
      DifferentiableAt ℝ u x ∧ ∇ u x = -p ∧
      ∃ A : E →L[ℝ] E, A.IsPositive ∧
        (fun y ↦ (u y + (C / 2) * ‖y‖ ^ 2) - (u x + (C / 2) * ‖x‖ ^ 2) -
            ⟪∇ (fun z ↦ u z + (C / 2) * ‖z‖ ^ 2) x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
          =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) ∧
        (-p, A - C • ContinuousLinearMap.id ℝ E) ∈ upperSemijet (ball x₀ r) u x ∧
        (-p, A - C • ContinuousLinearMap.id ℝ E) ∈ lowerSemijet (ball x₀ r) u x ∧
        ∀ v : E, ⟪(A - C • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ ≤ 0 := by
  set w : E → ℝ := fun z ↦ u z + (C / 2) * ‖z‖ ^ 2
  set S : Set E :=
    {x | DifferentiableAt ℝ w x ∧ ∃! A : E →L[ℝ] E, A.IsPositive ∧
      (fun y ↦ w y - w x - ⟪∇ w x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
        =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)}
  have hS_null : μ Sᶜ = 0 := ae_iff.mp <| by
    filter_upwards [hconv.ae_existsUnique_isPositive_isLittleO (μ := μ)] with x hx
    exact hx (mem_univ x)
  have hpos := jensen_lemma_inter_measure_pos (μ := μ) hC hconv hr hδ hmax hS_null
  obtain ⟨x, ⟨hx_pm, hdw, A, ⟨hApos, hAlittleO⟩, -⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
  rw [mem_perturbedMaximizers_iff] at hx_pm
  rcases hx_pm with ⟨hx_ball, p, hp_ball, hxmax⟩
  have hq_grad := hasGradientAt_half_mul_norm_sq C x
  have hdu : DifferentiableAt ℝ u x := by
    have h := hdw.sub hq_grad.differentiableAt
    rwa [show (w - fun z : E ↦ (C / 2) * ‖z‖ ^ 2) = u by ext z; simp [w]] at h
  have hgrad_u : ∇ u x = -p := by
    have hloc : IsLocalMax (fun y : E ↦ u y + ⟪p, y⟫_ℝ) x := by
      filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy
      exact hxmax y (ball_subset_closedBall hy)
    have hlin : HasFDerivAt (fun y : E ↦ ⟪p, y⟫_ℝ) (InnerProductSpace.toDual ℝ E p) x :=
      (innerSL ℝ p).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [InnerProductSpace.toDual_apply_apply])
    have htot : HasFDerivAt (fun y : E ↦ u y + ⟪p, y⟫_ℝ)
        (InnerProductSpace.toDual ℝ E (∇ u x + p)) x :=
      ((hasGradientAt_iff_hasFDerivAt.mp hdu.hasGradientAt).add hlin).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
    have hsum0 : ∇ u x + p = 0 :=
      (InnerProductSpace.toDual ℝ E).injective (by simpa using hloc.hasFDerivAt_eq_zero htot)
    exact eq_neg_of_add_eq_zero_left hsum0
  have hgrad_w : ∇ w x = C • x - p := by
    have hw_f : HasFDerivAt w (InnerProductSpace.toDual ℝ E (∇ u x + C • x)) x :=
      ((hasGradientAt_iff_hasFDerivAt.mp hdu.hasGradientAt).add
        (hasGradientAt_iff_hasFDerivAt.mp hq_grad)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
    rw [(hasGradientAt_iff_hasFDerivAt.mpr hw_f).gradient, hgrad_u]
    abel
  set X : E →L[ℝ] E := A - C • ContinuousLinearMap.id ℝ E
  have hXsymm : X.IsSymmetric := by
    have hCid : (C • ContinuousLinearMap.id ℝ E).IsSymmetric := fun v₁ v₂ ↦ by
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
    simpa [X, ContinuousLinearMap.toLinearMap_sub] using hApos.isSymmetric.sub hCid
  have hrem_eq : ∀ y : E,
      u y - u x - ⟪-p, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ =
        w y - w x - ⟪∇ w x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2 := fun y ↦ by
    have hnorm : (C / 2) * ‖y‖ ^ 2 - (C / 2) * ‖x‖ ^ 2 =
        C * ⟪x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := by
      have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        conv_lhs => rw [show y = x + (y - x) by abel]
        rw [norm_add_sq_real]
      rw [hsq]
      ring
    have hXeval : ⟪X (y - x), y - x⟫_ℝ = ⟪A (y - x), y - x⟫_ℝ - C * ‖y - x‖ ^ 2 := by
      rw [show X (y - x) = A (y - x) - C • (y - x) by simp [X], inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hweval : ⟪∇ w x, y - x⟫_ℝ = C * ⟪x, y - x⟫_ℝ - ⟪p, y - x⟫_ℝ := by
      rw [hgrad_w, inner_sub_left, real_inner_smul_left]
    simp only [w, inner_neg_left, hXeval, hweval]
    linarith
  have hupper : (-p, X) ∈ upperSemijet (ball x₀ r) u x := by
    rw [mem_upperSemijet_iff]
    refine ⟨hx_ball, hXsymm, fun η hη ↦ ?_⟩
    rw [isOpen_ball.nhdsWithin_eq hx_ball]
    filter_upwards [hAlittleO.bound hη] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖), ← hrem_eq y] at hy
    linarith [(abs_le.mp hy).2]
  have hlower : (-p, X) ∈ lowerSemijet (ball x₀ r) u x := by
    rw [mem_lowerSemijet_iff]
    refine ⟨hx_ball, hXsymm, fun η hη ↦ ?_⟩
    rw [isOpen_ball.nhdsWithin_eq hx_ball]
    filter_upwards [hAlittleO.bound hη] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖), ← hrem_eq y] at hy
    linarith [(abs_le.mp hy).1]
  have hXle0 : ∀ v : E, ⟪X v, v⟫_ℝ ≤ 0 := fun v ↦ by
    have hfor_eta : ∀ η > 0, ⟪X v, v⟫_ℝ ≤ 2 * η * ‖v‖ ^ 2 := fun η hη ↦ by
      have hray := tendsto_ray_nhdsGT x v
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) * ⟪X v, v⟫_ℝ ≤ η * ‖v‖ ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, hray.eventually (isOpen_ball.mem_nhds hx_ball),
          hray.eventually (hAlittleO.bound hη)] with t ht htb htl
        have ht0 : 0 < t := ht
        have hm := hxmax (x + t • v) (ball_subset_closedBall htb)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x + t • v - x‖),
          ← hrem_eq (x + t • v)] at htl
        have h1 := (abs_le.mp htl).1
        simp only [add_sub_cancel_left, inner_neg_left, inner_add_right, real_inner_smul_right,
          map_smul, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          mul_pow] at h1 hm
        exact le_of_mul_le_mul_left (by linarith :
          t ^ 2 * ((1 / 2 : ℝ) * ⟪X v, v⟫_ℝ) ≤ t ^ 2 * (η * ‖v‖ ^ 2)) (sq_pos_of_pos ht0)
      obtain ⟨_, ht⟩ := hev.exists
      linarith
    by_contra hgt
    push Not at hgt
    by_cases hv : v = 0
    · simp [hv] at hgt
    · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      set η : ℝ := ⟪X v, v⟫_ℝ / (4 * ‖v‖ ^ 2)
      have hcontra := hfor_eta η (div_pos hgt (by positivity))
      have hmul : 2 * η * ‖v‖ ^ 2 = ⟪X v, v⟫_ℝ / 2 := by simp only [η]; field_simp [hv2.ne']; ring
      linarith
  exact ⟨x, hx_ball, p, hp_ball, hxmax, hdu, hgrad_u, A, hApos, hAlittleO, hupper, hlower, hXle0⟩

end JensenLemma

/-! ### Section 4: Non-Vacuity Witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity witness for `supConvOn`: on `[-1, 1] ⊆ ℝ` with `u(x) = -|x|`,
`supConvOn [-1, 1] (-|·|) 1 0 = 0` and `supConvOn [-1, 1] (-|·|) 1 1 = -1/2`. -/
theorem supConvOn_neg_abs_zero_and_one :
    supConvOn (Icc (-1 : ℝ) 1) (fun x ↦ -|x|) 1 0 = 0 ∧
      supConvOn (Icc (-1 : ℝ) 1) (fun x ↦ -|x|) 1 1 = -(1 / 2 : ℝ) := by
  have hM : ∀ y ∈ Icc (-1 : ℝ) 1, -|y| ≤ (0 : ℝ) := fun y _ ↦ by linarith [abs_nonneg y]
  have hne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  constructor
  · refine le_antisymm ?_ ?_
    · exact supConvOn_le_of_bdd hne one_pos hM 0
    · have h := le_supConvOn (s := Icc (-1 : ℝ) 1) (u := fun x ↦ -|x|) (ε := 1) one_pos hM
        (x := 0) (by norm_num)
      simpa using h
  · refine le_antisymm ?_ ?_
    · rw [supConvOn_def]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hy0 : 0 ≤ y
      · rw [abs_of_nonneg hy0]
        nlinarith
      · push Not at hy0
        rw [abs_of_neg hy0]
        nlinarith
    · have h := sub_sq_le_supConvOn (s := Icc (-1 : ℝ) 1) (u := fun x ↦ -|x|) (ε := 1) one_pos
        hM (x := 1) (y := 0) (by norm_num)
      norm_num at h
      linarith

/-- Non-vacuity witness for `perturbedMaximizers` and `jensen_lemma_measure_pos`: for the smooth
strictly concave quadratic `u(x) = -x ^ 2` on `ℝ`, `0` belongs to `perturbedMaximizers u 0 1 1`,
and `volume (perturbedMaximizers u 0 1 1) > 0`. -/
theorem witness_jensen_lemma_real :
    (0 : ℝ) ∈ perturbedMaximizers (fun x : ℝ ↦ -x ^ 2) 0 1 1 ∧
      0 < MeasureTheory.volume (perturbedMaximizers (fun x : ℝ ↦ -x ^ 2) 0 1 1) := by
  have hconv : ConvexOn ℝ univ (fun x : ℝ ↦ -x ^ 2 + (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
    have hfun : (fun x : ℝ ↦ -x ^ 2 + (2 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun]
    exact convexOn_const 0 convex_univ
  refine ⟨?_, ?_⟩
  · rw [mem_perturbedMaximizers_iff]
    refine ⟨by simp, 0, by simp, fun y _ ↦ ?_⟩
    simp only [inner_zero_left, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Left.neg_nonpos_iff]
    exact sq_nonneg y
  · exact jensen_lemma_measure_pos (μ := MeasureTheory.volume) (C := 2) (by norm_num) hconv
      one_pos one_pos (fun x _ hx ↦ by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
          Left.neg_neg_iff]
        exact sq_pos_of_ne_zero hx)

end Witnesses

end TauCeti.PDE
