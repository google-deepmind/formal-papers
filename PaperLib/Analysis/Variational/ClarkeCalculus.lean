/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Clarke Directional Derivatives, Generalized Gradients, and Lebourg's Mean Value Theorem

Clarke's nonsmooth first-order differential calculus for locally Lipschitz real-valued functions
defined on open subsets of real seminormed and normed spaces:

1. **Clarke generalized directional derivative (`TauCeti.clarkeDirDeriv`)**: real upper limit
   `Filter.limsup` of `(Φ (w + t • u) - Φ w) / t` along `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`, with
   `IsBoundedUnder`/`IsCoboundedUnder` guards, `sInf` formula, reflection, boundedness,
   positive homogeneity, subadditivity, convexity, and directional Lipschitz continuity.
2. **Joint upper semicontinuity and smooth coincidence**: Clarke's Proposition 2.1.1 establishing
   joint upper semicontinuity of `(x, u) ↦ clarkeDirDeriv Φ x u` on `D ×ˢ Set.univ`, and
   coincidence with `fderiv ℝ Φ x u` under `HasStrictFDerivAt` or `ContDiffAt ℝ 1`.
3. **Clarke generalized gradient (`TauCeti.clarkeSubdiff`)**: closedness, convexity, dual-norm
   boundedness, nonemptiness, Hahn–Banach support realization, Fermat's rule, and calculus rules.
4. **Lebourg's Mean Value Theorem (`TauCeti.lebourg_mvt`)**: mean value equality along segments in
   open sets for locally Lipschitz functionals, together with its scalar directional corollary.
5. **Non-vacuity and sharpness witnesses**: exact computation for `abs` at `0` versus `t ↦ t ^ 2`,
   failure of continuity of `clarkeDirDeriv abs` at `(0, 1)`, and failure of
   `LocallyLipschitzOn` for `t ↦ √|t|`.

## Main declarations

* `TauCeti.clarkeDirDeriv`, `TauCeti.clarkeDirDeriv_def`, `TauCeti.clarkeDirDeriv_eq_sInf`,
  `TauCeti.clarkeDirDeriv_neg_left`, `TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith`,
  `TauCeti.clarkeDirDeriv_smul_nonneg`, `TauCeti.clarkeDirDeriv_add_le`,
  `TauCeti.convexOn_clarkeDirDeriv`, `TauCeti.continuous_clarkeDirDeriv`,
  `TauCeti.eventually_clarkeDirDeriv_lt`, `TauCeti.upperSemicontinuousOn_clarkeDirDeriv`,
  `TauCeti.clarkeDirDeriv_eq_of_hasStrictFDerivAt`,
  `TauCeti.clarkeDirDeriv_eq_fderiv_of_contDiffAt`.
* `TauCeti.clarkeSubdiff`, `TauCeti.mem_clarkeSubdiff_iff`, `TauCeti.isClosed_clarkeSubdiff`,
  `TauCeti.convex_clarkeSubdiff`, `TauCeti.isBounded_clarkeSubdiff`,
  `TauCeti.exists_mem_clarkeSubdiff_apply_eq`, `TauCeti.nonempty_clarkeSubdiff`,
  `TauCeti.clarkeDirDeriv_eq_sSup_clarkeSubdiff`, `TauCeti.lebourg_mvt`, `TauCeti.lebourg_mvt_le`,
  `TauCeti.lebourg_mvt_of_convex`.
* `TauCeti.clarkeSubdiff_abs_zero`, `TauCeti.not_continuousAt_clarkeDirDeriv_abs_zero_one`,
  `TauCeti.clarkeSubdiff_sq`, `TauCeti.not_locallyLipschitzOn_sqrt_abs`.

## References

* Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, *Optimization Conditions and Decomposable
  Algorithms for Convertible Nonconvex Optimization*, arXiv:2202.07316 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal Pointwise

namespace TauCeti

/-! ### Clarke generalized directional derivative and algebraic symmetries -/

section Defs

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- The Clarke generalized directional derivative `Φ⁰(x; u)` of `Φ : X → ℝ` at `x : X` in
direction `u : X`, defined as the real upper limit of `(Φ (w + t • u) - Φ w) / t` along
`𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
def clarkeDirDeriv (Φ : X → ℝ) (x u : X) : ℝ :=
  Filter.limsup (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2)
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))

/-- Definitional formula for `TauCeti.clarkeDirDeriv`. -/
theorem clarkeDirDeriv_def (Φ : X → ℝ) (x u : X) :
    clarkeDirDeriv Φ x u =
      Filter.limsup (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2)
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := rfl

/-- Characterization of `TauCeti.clarkeDirDeriv` as the `sInf` of eventual upper bounds on the
difference quotient along `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem clarkeDirDeriv_eq_sInf (Φ : X → ℝ) (x u : X) :
    clarkeDirDeriv Φ x u =
      sInf {a : ℝ | ∀ᶠ p : X × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (Φ (p.1 + p.2 • u) - Φ p.1) / p.2 ≤ a} :=
  Filter.limsup_eq

/-- In direction `0`, the Clarke generalized directional derivative vanishes everywhere. -/
@[simp, grind =]
theorem clarkeDirDeriv_zero_right (Φ : X → ℝ) (x : X) : clarkeDirDeriv Φ x 0 = 0 := by
  simp [clarkeDirDeriv_def]

/-- The Clarke generalized directional derivative of the zero function vanishes everywhere. -/
@[simp, grind =]
theorem clarkeDirDeriv_zero_left (x u : X) : clarkeDirDeriv (0 : X → ℝ) x u = 0 := by
  simp [clarkeDirDeriv_def]

/-- The Clarke generalized directional derivative of a constant function vanishes everywhere. -/
@[simp]
theorem clarkeDirDeriv_const (c : ℝ) (x u : X) : clarkeDirDeriv (fun _ : X ↦ c) x u = 0 := by
  simp [clarkeDirDeriv_def]

end Defs

section TopologicalGroup

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

private lemma tendsto_clarke_shear (x u : X) :
    Tendsto (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
  refine Tendsto.prodMk ?_ tendsto_snd
  have hcont : Continuous (fun p : X × ℝ ↦ p.1 + p.2 • u) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hlim : Tendsto (fun p : X × ℝ ↦ p.1 + p.2 • u) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    simpa using hcont.tendsto (x, (0 : ℝ))
  exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)

private lemma map_clarke_shear (x u : X) :
    Filter.map (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) =
      𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
  refine le_antisymm (tendsto_clarke_shear x u) ?_
  calc 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)
      = Filter.map id (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := Filter.map_id.symm
    _ = Filter.map (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.2))
          (Filter.map (fun p : X × ℝ ↦ (p.1 + p.2 • (-u), p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))) := by
        rw [Filter.map_map]; congr 1; ext p <;> simp [smul_neg]
    _ ≤ _ := Filter.map_mono (tendsto_clarke_shear x (-u))

/-- Reflection symmetry of Clarke directional derivatives: `(-Φ)⁰(x; u) = Φ⁰(x; -u)`. -/
theorem clarkeDirDeriv_neg_left (Φ : X → ℝ) (x u : X) :
    clarkeDirDeriv (-Φ) x u = clarkeDirDeriv Φ x (-u) := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  have hfun : (fun p : X × ℝ ↦ ((-Φ) (p.1 + p.2 • u) - (-Φ) p.1) / p.2) =
      (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • (-u)) - Φ q.1) / q.2) ∘
        (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.2)) := by
    ext p; dsimp only [Function.comp_apply]
    rw [show p.1 + p.2 • u + p.2 • (-u) = p.1 by rw [smul_neg, add_neg_cancel_right]]
    change (-Φ (p.1 + p.2 • u) - -Φ p.1) / p.2 = _; ring
  rw [hfun]
  change Filter.limsup (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • (-u)) - Φ q.1) / q.2)
      ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.2))) = _
  rw [map_clarke_shear x u]

/-- Pointwise-negation form of `clarkeDirDeriv_neg_left`. -/
theorem clarkeDirDeriv_neg_fun (Φ : X → ℝ) (x u : X) :
    clarkeDirDeriv (fun y ↦ -Φ y) x u = clarkeDirDeriv Φ x (-u) :=
  clarkeDirDeriv_neg_left Φ x u

end TopologicalGroup

/-! ### Local Lipschitz bounds, boundedness, and sublinearity -/

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Extract a metric ball inside `D` centered at `x ∈ D` on which `Φ` is Lipschitz, when `D` is
open and `Φ` is locally Lipschitz on `D`. -/
theorem exists_lipschitzOnWith_ball_of_locallyLipschitzOn {D : Set X} {Φ : X → ℝ}
    (hD : IsOpen D) (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) :
    ∃ K : ℝ≥0, ∃ r > (0 : ℝ), Metric.ball x r ⊆ D ∧ LipschitzOnWith K Φ (Metric.ball x r) := by
  obtain ⟨K, U, hU, hlip⟩ := hΦ hx
  rw [hD.nhdsWithin_eq hx] at hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hD.mem_nhds hx))
  exact ⟨K, r, hr, hball.trans inter_subset_right, hlip.mono (hball.trans inter_subset_left)⟩

private lemma eventually_abs_diff_quotient_le_of_lipschitzOnWith {K : ℝ≥0} {U : Set X}
    {Φ : X → ℝ} {x : X} (hU : U ∈ 𝓝 x) (hlip : LipschitzOnWith K Φ U) (u : X) :
    ∀ᶠ p : X × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      |(Φ (p.1 + p.2 • u) - Φ p.1) / p.2| ≤ (K : ℝ) * ‖u‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr))
    (Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < 2 * (‖u‖ + 1))))] with p ⟨hy, ht₀, ht₁⟩
  have hyt_mem : p.1 + p.2 • u ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, show p.1 + p.2 • u - x = p.2 • u + (p.1 - x) by abel]
    have htu : ‖p.2 • u‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht₀.le]
      calc p.2 * ‖u‖ ≤ p.2 * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
        _ < (r / (2 * (‖u‖ + 1))) * (‖u‖ + 1) := mul_lt_mul_of_pos_right ht₁ (by positivity)
        _ = r / 2 := by field_simp
    exact (norm_add_le _ _).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using add_lt_add htu hy)
  rw [abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀]
  have hdist := hlip.dist_le_mul _ hyt_mem _
    (hball (Metric.ball_subset_ball (half_le_self hr.le) hy))
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht₀.le] at hdist
  linarith

private lemma isBoundedUnder_le_of_lipschitzOnWith {K : ℝ≥0} {U : Set X} {Φ : X → ℝ} {x : X}
    (hU : U ∈ 𝓝 x) (hlip : LipschitzOnWith K Φ U) (u : X) :
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·)
      (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2) :=
  ⟨(K : ℝ) * ‖u‖, (eventually_abs_diff_quotient_le_of_lipschitzOnWith hU hlip u).mono
    fun _ hp ↦ (abs_le.1 hp).2⟩

private lemma isBoundedUnder_ge_of_lipschitzOnWith {K : ℝ≥0} {U : Set X} {Φ : X → ℝ} {x : X}
    (hU : U ∈ 𝓝 x) (hlip : LipschitzOnWith K Φ U) (u : X) :
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·)
      (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2) :=
  ⟨-((K : ℝ) * ‖u‖), (eventually_abs_diff_quotient_le_of_lipschitzOnWith hU hlip u).mono
    fun _ hp ↦ (abs_le.1 hp).1⟩

/-- Under `IsOpen D` and `LocallyLipschitzOn D Φ`, difference quotients at `x ∈ D` are bounded
above along `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem isBoundedUnder_le_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·)
      (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2) :=
  let ⟨_, _, hr, _, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  isBoundedUnder_le_of_lipschitzOnWith (Metric.ball_mem_nhds x hr) hlip u

/-- Under `IsOpen D` and `LocallyLipschitzOn D Φ`, difference quotients at `x ∈ D` are bounded
below along `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem isBoundedUnder_ge_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·)
      (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2) :=
  let ⟨_, _, hr, _, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  isBoundedUnder_ge_of_lipschitzOnWith (Metric.ball_mem_nhds x hr) hlip u

/-- Under `IsOpen D` and `LocallyLipschitzOn D Φ`, difference quotients at `x ∈ D` are cobounded
above along `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem isCoboundedUnder_le_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2) :=
  (isBoundedUnder_ge_clarkeDirDeriv hD hΦ hx u).isCoboundedUnder_le

/-- Under `IsOpen D` and `LocallyLipschitzOn D Φ`, the set of eventual upper bounds defining
`clarkeDirDeriv Φ x u` is bounded below and nonempty. -/
theorem bddBelow_and_nonempty_clarkeDirDeriv_upperBounds {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    BddBelow {a : ℝ | ∀ᶠ p : X × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (Φ (p.1 + p.2 • u) - Φ p.1) / p.2 ≤ a} ∧
      ({a : ℝ | ∀ᶠ p : X × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (Φ (p.1 + p.2 • u) - Φ p.1) / p.2 ≤ a}).Nonempty :=
  ⟨isCoboundedUnder_le_clarkeDirDeriv hD hΦ hx u, isBoundedUnder_le_clarkeDirDeriv hD hΦ hx u⟩

/-- Quantitative Lipschitz bound `|clarkeDirDeriv Φ x u| ≤ K * ‖u‖` whenever `Φ` is `K`-Lipschitz
on a neighborhood `U ∈ 𝓝 x`. -/
theorem abs_clarkeDirDeriv_le_of_lipschitzOnWith {K : ℝ≥0} {U : Set X} {Φ : X → ℝ} {x : X}
    (hU : U ∈ 𝓝 x) (hlip : LipschitzOnWith K Φ U) (u : X) :
    |clarkeDirDeriv Φ x u| ≤ (K : ℝ) * ‖u‖ := by
  have hbd := eventually_abs_diff_quotient_le_of_lipschitzOnWith hU hlip u
  refine abs_le.2 ⟨Filter.le_limsup_of_frequently_le
      ((hbd.mono fun _ hp ↦ (abs_le.1 hp).1).frequently)
      (isBoundedUnder_le_of_lipschitzOnWith hU hlip u),
    Filter.limsup_le_of_le (isBoundedUnder_ge_of_lipschitzOnWith hU hlip u).isCoboundedUnder_le
      (hbd.mono fun _ hp ↦ (abs_le.1 hp).2)⟩

/-- Existence of a local Lipschitz bound `|clarkeDirDeriv Φ x u| ≤ K * ‖u‖` at `x ∈ D` when `D` is
open and `Φ` is locally Lipschitz on `D`. -/
theorem exists_bound_abs_clarkeDirDeriv_le {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : X, |clarkeDirDeriv Φ x u| ≤ K * ‖u‖ :=
  let ⟨K, _, hr, _, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  ⟨K, K.coe_nonneg, abs_clarkeDirDeriv_le_of_lipschitzOnWith (Metric.ball_mem_nhds x hr) hlip⟩

omit [NormedSpace ℝ X] in
private lemma map_scale_nhds_prod (x : X) {c : ℝ} (hc : 0 < c) :
    Filter.map (fun p : X × ℝ ↦ (p.1, c * p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) =
      𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
  have hscale : ∀ {a : ℝ}, 0 < a →
      Tendsto (fun p : X × ℝ ↦ (p.1, a * p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    fun {a} ha ↦ tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨by
      have hcont : Continuous (fun p : X × ℝ ↦ a * p.2) := continuous_const.mul continuous_snd
      have hlim : Tendsto (fun p : X × ℝ ↦ a * p.2) (𝓝 (x, (0 : ℝ))) (𝓝 (0 : ℝ)) := by
        simpa using hcont.tendsto (x, (0 : ℝ))
      exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds),
      by filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
          with p hp; exact mul_pos ha hp.2⟩)
  refine le_antisymm (hscale hc) ?_
  calc 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)
      = Filter.map id (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := Filter.map_id.symm
    _ = Filter.map (fun p : X × ℝ ↦ (p.1, c * p.2))
          (Filter.map (fun p : X × ℝ ↦ (p.1, c⁻¹ * p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))) := by
        rw [Filter.map_map]; congr 1; ext p <;> simp [hc.ne']
    _ ≤ _ := Filter.map_mono (hscale (inv_pos.2 hc))

/-- Positive homogeneity of `clarkeDirDeriv` in the direction argument for `0 < c`. -/
theorem clarkeDirDeriv_smul_of_pos {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) {c : ℝ} (hc : 0 < c) :
    clarkeDirDeriv Φ x (c • u) = c * clarkeDirDeriv Φ x u := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  have hq : (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • (c • u)) - Φ p.1) / p.2) =
      fun p : X × ℝ ↦ c * ((Φ (p.1 + (c * p.2) • u) - Φ p.1) / (c * p.2)) := by
    ext p; rw [smul_smul, mul_comm p.2 c, mul_div_assoc', mul_div_mul_left _ _ hc.ne']
  have hb : (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·)
      (fun p : X × ℝ ↦ (Φ (p.1 + (c * p.2) • u) - Φ p.1) / (c * p.2)) := by
    change ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (p.1, c * p.2))).IsBoundedUnder (· ≤ ·)
      (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • u) - Φ q.1) / q.2)
    rw [map_scale_nhds_prod x hc]; exact isBoundedUnder_le_clarkeDirDeriv hD hΦ hx u
  have hcb : (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun p : X × ℝ ↦ (Φ (p.1 + (c * p.2) • u) - Φ p.1) / (c * p.2)) := by
    change ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (p.1, c * p.2))).IsCoboundedUnder (· ≤ ·)
      (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • u) - Φ q.1) / q.2)
    rw [map_scale_nhds_prod x hc]; exact isCoboundedUnder_le_clarkeDirDeriv hD hΦ hx u
  rw [hq]
  change Filter.limsup (fun y : ℝ ↦ c * y) ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map
    (fun p : X × ℝ ↦ (Φ (p.1 + (c * p.2) • u) - Φ p.1) / (c * p.2))) = _
  rw [(Monotone.map_limsSup_of_continuousAt
    (F := (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map
      (fun p : X × ℝ ↦ (Φ (p.1 + (c * p.2) • u) - Φ p.1) / (c * p.2)))
    (f := fun y : ℝ ↦ c * y) (fun _ _ hy ↦ mul_le_mul_of_nonneg_left hy hc.le)
    (continuous_const_mul c).continuousAt hb hcb).symm]
  congr 1
  change Filter.limsup (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • u) - Φ q.1) / q.2)
      ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (p.1, c * p.2))) = _
  rw [map_scale_nhds_prod x hc]

/-- Nonnegative homogeneity of `clarkeDirDeriv` in the direction argument for `0 ≤ c`. -/
theorem clarkeDirDeriv_smul_nonneg {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) {c : ℝ} (hc : 0 ≤ c) :
    clarkeDirDeriv Φ x (c • u) = c * clarkeDirDeriv Φ x u :=
  hc.eq_or_lt.elim (fun h ↦ by subst h; simp) (clarkeDirDeriv_smul_of_pos hD hΦ hx u)

/-- Directional subadditivity of `clarkeDirDeriv`:
`clarkeDirDeriv Φ x (u + v) ≤ clarkeDirDeriv Φ x u + clarkeDirDeriv Φ x v`. -/
theorem clarkeDirDeriv_add_le {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u v : X) :
    clarkeDirDeriv Φ x (u + v) ≤ clarkeDirDeriv Φ x u + clarkeDirDeriv Φ x v := by
  let q₁ : X × ℝ → ℝ := fun p ↦ (Φ ((p.1 + p.2 • v) + p.2 • u) - Φ (p.1 + p.2 • v)) / p.2
  let q₂ : X × ℝ → ℝ := fun p ↦ (Φ (p.1 + p.2 • v) - Φ p.1) / p.2
  have hdecomp : (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • (u + v)) - Φ p.1) / p.2) = q₁ + q₂ := by
    ext p; dsimp only [Pi.add_apply, q₁, q₂]
    rw [smul_add, ← add_assoc, add_right_comm p.1 (p.2 • u) (p.2 • v)]; ring
  have hq₁_le : (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) q₁ := by
    change ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (p.1 + p.2 • v, p.2))).IsBoundedUnder
      (· ≤ ·) (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • u) - Φ q.1) / q.2)
    rw [map_clarke_shear x v]; exact isBoundedUnder_le_clarkeDirDeriv hD hΦ hx u
  have hq₁_ge : (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) q₁ := by
    change ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (p.1 + p.2 • v, p.2))).IsBoundedUnder
      (· ≥ ·) (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • u) - Φ q.1) / q.2)
    rw [map_clarke_shear x v]; exact isBoundedUnder_ge_clarkeDirDeriv hD hΦ hx u
  have hq₁_lim : Filter.limsup q₁ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = clarkeDirDeriv Φ x u := by
    change Filter.limsup (fun q : X × ℝ ↦ (Φ (q.1 + q.2 • u) - Φ q.1) / q.2)
        ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (p.1 + p.2 • v, p.2))) = _
    rw [map_clarke_shear x v, clarkeDirDeriv_def]
  rw [clarkeDirDeriv_def, hdecomp, clarkeDirDeriv_def, clarkeDirDeriv_def]
  exact (_root_.limsup_add_le hq₁_ge hq₁_le (isCoboundedUnder_le_clarkeDirDeriv hD hΦ hx v)
    (isBoundedUnder_le_clarkeDirDeriv hD hΦ hx v)).trans_eq (by rw [hq₁_lim, clarkeDirDeriv_def])

/-- Convexity of `u ↦ clarkeDirDeriv Φ x u` on `Set.univ` for `x ∈ D`. -/
theorem convexOn_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) :
    ConvexOn ℝ Set.univ (clarkeDirDeriv Φ x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  calc clarkeDirDeriv Φ x (a • u + b • v)
      ≤ clarkeDirDeriv Φ x (a • u) + clarkeDirDeriv Φ x (b • v) :=
        clarkeDirDeriv_add_le hD hΦ hx (a • u) (b • v)
    _ = a • clarkeDirDeriv Φ x u + b • clarkeDirDeriv Φ x v := by
        rw [clarkeDirDeriv_smul_nonneg hD hΦ hx u ha, clarkeDirDeriv_smul_nonneg hD hΦ hx v hb,
          smul_eq_mul, smul_eq_mul]

/-- Directional `K`-Lipschitz continuity of `u ↦ clarkeDirDeriv Φ x u` when `Φ` is `K`-Lipschitz
on a neighborhood `U ∈ 𝓝 x` inside an open set `D`. -/
theorem abs_clarkeDirDeriv_sub_le_of_lipschitzOnWith {D U : Set X} {Φ : X → ℝ} {K : ℝ≥0} {x : X}
    (hD : IsOpen D) (hΦ : LocallyLipschitzOn D Φ) (hx : x ∈ D) (hU : U ∈ 𝓝 x)
    (hlip : LipschitzOnWith K Φ U) (u v : X) :
    |clarkeDirDeriv Φ x u - clarkeDirDeriv Φ x v| ≤ (K : ℝ) * ‖u - v‖ := by
  have hone : ∀ a b : X,
      clarkeDirDeriv Φ x a - clarkeDirDeriv Φ x b ≤ (K : ℝ) * ‖a - b‖ := fun a b ↦ by
    have hadd := clarkeDirDeriv_add_le hD hΦ hx (a - b) b; rw [sub_add_cancel] at hadd
    linarith [(le_abs_self _).trans (abs_clarkeDirDeriv_le_of_lipschitzOnWith hU hlip (a - b))]
  exact abs_sub_le_iff.2 ⟨hone u v, norm_sub_rev u v ▸ hone v u⟩

/-- Continuity of `u ↦ clarkeDirDeriv Φ x u` for `x ∈ D` when `D` is open and `Φ` is locally
Lipschitz on `D`. -/
theorem continuous_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) : Continuous (clarkeDirDeriv Φ x) := by
  obtain ⟨K, _, hr, _, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  exact (LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_clarkeDirDeriv_sub_le_of_lipschitzOnWith hD hΦ hx
      (Metric.ball_mem_nhds x hr) hlip u v).continuous

/-- Subadditivity of `clarkeDirDeriv` in the function argument:
`(Φ + Ψ)⁰(x; u) ≤ Φ⁰(x; u) + Ψ⁰(x; u)`. -/
theorem clarkeDirDeriv_add_fun_le {D : Set X} {Φ Ψ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) (hΨ : LocallyLipschitzOn D Ψ) {x : X} (hx : x ∈ D) (u : X) :
    clarkeDirDeriv (Φ + Ψ) x u ≤ clarkeDirDeriv Φ x u + clarkeDirDeriv Ψ x u := by
  have hdecomp : (fun p : X × ℝ ↦ ((Φ + Ψ) (p.1 + p.2 • u) - (Φ + Ψ) p.1) / p.2) =
      (fun p ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2) +
        (fun p ↦ (Ψ (p.1 + p.2 • u) - Ψ p.1) / p.2) := by
    ext p; dsimp only [Pi.add_apply]; ring
  rw [clarkeDirDeriv_def, hdecomp, clarkeDirDeriv_def, clarkeDirDeriv_def]
  exact _root_.limsup_add_le (isBoundedUnder_ge_clarkeDirDeriv hD hΦ hx u)
    (isBoundedUnder_le_clarkeDirDeriv hD hΦ hx u)
    (isCoboundedUnder_le_clarkeDirDeriv hD hΨ hx u)
    (isBoundedUnder_le_clarkeDirDeriv hD hΨ hx u)

/-- Nonnegative scalar homogeneity in the function argument: `(c • Φ)⁰(x; u) = c * Φ⁰(x; u)`
for `0 ≤ c`. -/
theorem clarkeDirDeriv_smul_fun_of_nonneg {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) {c : ℝ} (hc : 0 ≤ c) (u : X) :
    clarkeDirDeriv (c • Φ) x u = c * clarkeDirDeriv Φ x u := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [show ((0 : ℝ) • Φ) = 0 from zero_smul ℝ Φ]
  · rw [clarkeDirDeriv_def, clarkeDirDeriv_def,
      show (fun p : X × ℝ ↦ ((c • Φ) (p.1 + p.2 • u) - (c • Φ) p.1) / p.2) =
        fun p : X × ℝ ↦ c * ((Φ (p.1 + p.2 • u) - Φ p.1) / p.2) by
          ext p; change (c * Φ (p.1 + p.2 • u) - c * Φ p.1) / p.2 = _; ring]
    exact (Monotone.map_limsSup_of_continuousAt
      (F := (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2))
      (f := fun y : ℝ ↦ c * y) (fun _ _ hy ↦ mul_le_mul_of_nonneg_left hy hc_pos.le)
      (continuous_const_mul c).continuousAt (isBoundedUnder_le_clarkeDirDeriv hD hΦ hx u)
      (isCoboundedUnder_le_clarkeDirDeriv hD hΦ hx u)).symm

end Seminormed

/-! ### Joint upper semicontinuity (Clarke Proposition 2.1.1) and smooth coincidence -/

section SemicontinuityAndSmooth

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Joint upper semicontinuity (Clarke Proposition 2.1.1), filter form:** if `D` is open,
`Φ` is locally Lipschitz on `D`, `x ∈ D`, and `clarkeDirDeriv Φ x u < r`, then
`clarkeDirDeriv Φ w v < r` holds eventually for `(w, v)` near `(x, u)`. -/
theorem eventually_clarkeDirDeriv_lt {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x u : X} (hx : x ∈ D) {r : ℝ}
    (hr : clarkeDirDeriv Φ x u < r) :
    ∀ᶠ p : X × X in 𝓝 (x, u), clarkeDirDeriv Φ p.1 p.2 < r := by
  obtain ⟨K, R, hR, hballD, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  let r' : ℝ := (clarkeDirDeriv Φ x u + r) / 2
  have hlt1 : clarkeDirDeriv Φ x u < r' := by dsimp [r']; linarith
  have hlt2 : r' < r := by dsimp [r']; linarith
  have hev := Filter.eventually_lt_of_limsup_lt hlt1 (isBoundedUnder_le_clarkeDirDeriv hD hΦ hx u)
  rw [Filter.eventually_prod_iff] at hev
  rcases hev with ⟨P, hP, Q, hQ, hPQ⟩
  obtain ⟨δ, hδ, hPball⟩ := Metric.mem_nhds_iff.1 hP
  obtain ⟨η, hη, hQball⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hQ
  let δ₀ : ℝ := min δ (R / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hR)
  let ε : ℝ := (r - r') / (2 * ((K : ℝ) + 1))
  have hε : 0 < ε := div_pos (sub_pos.2 hlt2) (by positivity)
  have hKε : r' + (K : ℝ) * ε < r := by
    have hmul : (K : ℝ) * ε ≤ (r - r') / 2 := by
      dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [K.coe_nonneg, sub_pos.2 hlt2]
    linarith
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hδ₀))
    (Metric.ball_mem_nhds u hε)] with p ⟨hw, hv⟩
  have hwD : p.1 ∈ D := hballD <| Metric.ball_subset_ball
    (by dsimp [δ₀]; linarith [min_le_right δ (R / 2)]) hw
  have hquot_le : ∀ᶠ q : X × ℝ in 𝓝 p.1 ×ˢ 𝓝[>] (0 : ℝ),
      (Φ (q.1 + q.2 • p.2) - Φ q.1) / q.2 ≤ r' + (K : ℝ) * ε := by
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds p.1 (half_pos hδ₀))
      (Ioo_mem_nhdsGT (lt_min hη (div_pos hR (by positivity : 0 < 4 * (‖p.2‖ + ‖u‖ + 1)))))]
      with q ⟨hyw, ht₀, ht₁⟩
    have hy_δ₀ : q.1 ∈ Metric.ball x δ₀ := Metric.mem_ball.2 <| by
      linarith [dist_triangle q.1 p.1 x, Metric.mem_ball.1 hyw, Metric.mem_ball.1 hw]
    have ht_step : ∀ v : X, ‖v‖ ≤ ‖p.2‖ + ‖u‖ → q.1 + q.2 • v ∈ Metric.ball x R := fun v hv_le ↦ by
      rw [Metric.mem_ball, dist_eq_norm, show q.1 + q.2 • v - x = (q.1 - x) + q.2 • v by abel]
      have h1 : ‖q.1 - x‖ < R / 2 := by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy_δ₀).trans_le (min_le_right δ (R / 2))
      have h2 : ‖q.2 • v‖ < R / 4 := by
        rw [norm_smul, Real.norm_of_nonneg ht₀.le]
        have ht_bd : q.2 < R / (4 * (‖p.2‖ + ‖u‖ + 1)) := ht₁.trans_le (min_le_right _ _)
        calc q.2 * ‖v‖ ≤ q.2 * (‖p.2‖ + ‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
          _ < (R / (4 * (‖p.2‖ + ‖u‖ + 1))) * (‖p.2‖ + ‖u‖ + 1) :=
              mul_lt_mul_of_pos_right ht_bd (by positivity)
          _ = R / 4 := by field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hfirst : (Φ (q.1 + q.2 • u) - Φ q.1) / q.2 < r' := hPQ
      (hPball (Metric.ball_subset_ball (min_le_left δ (R / 2)) hy_δ₀))
      (hQball ⟨ht₀, ht₁.trans_le (min_le_left _ _)⟩)
    have hsecond : |Φ (q.1 + q.2 • p.2) - Φ (q.1 + q.2 • u)| / q.2 ≤ (K : ℝ) * ε := by
      have hdist := hlip.dist_le_mul _ (ht_step p.2 (by linarith [norm_nonneg u]))
        _ (ht_step u (by linarith [norm_nonneg p.2]))
      rw [Real.dist_eq, dist_eq_norm,
        show (q.1 + q.2 • p.2) - (q.1 + q.2 • u) = q.2 • (p.2 - u) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg ht₀.le] at hdist
      have hv_norm : ‖p.2 - u‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      rw [div_le_iff₀ ht₀]
      calc |Φ (q.1 + q.2 • p.2) - Φ (q.1 + q.2 • u)| ≤ (K : ℝ) * (q.2 * ‖p.2 - u‖) := hdist
        _ ≤ (K : ℝ) * (q.2 * ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm.le ht₀.le) K.coe_nonneg
        _ = (K : ℝ) * ε * q.2 := by ring
    have hsplit : (Φ (q.1 + q.2 • p.2) - Φ q.1) / q.2 = (Φ (q.1 + q.2 • u) - Φ q.1) / q.2 +
        (Φ (q.1 + q.2 • p.2) - Φ (q.1 + q.2 • u)) / q.2 := by ring
    rw [hsplit]; linarith [(div_le_div_of_nonneg_right (le_abs_self _) ht₀.le).trans hsecond]
  exact (Filter.limsup_le_of_le (isCoboundedUnder_le_clarkeDirDeriv hD hΦ hwD p.2)
    hquot_le).trans_lt hKε

/-- **Joint upper semicontinuity at `(x, u)`** (`x ∈ D`) when `D` is open and `Φ` is locally
Lipschitz on `D`. -/
theorem upperSemicontinuousAt_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    UpperSemicontinuousAt (fun p : X × X ↦ clarkeDirDeriv Φ p.1 p.2) (x, u) :=
  fun _ hr ↦ eventually_clarkeDirDeriv_lt hD hΦ hx hr

/-- **Joint upper semicontinuity on `D ×ˢ Set.univ`** (Clarke Proposition 2.1.1) when `D` is open
and `Φ` is locally Lipschitz on `D`. -/
theorem upperSemicontinuousOn_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) :
    UpperSemicontinuousOn (fun p : X × X ↦ clarkeDirDeriv Φ p.1 p.2) (D ×ˢ Set.univ) :=
  fun p hp ↦
    (upperSemicontinuousAt_clarkeDirDeriv hD hΦ hp.1 p.2).upperSemicontinuousWithinAt _

/-- Upper semicontinuity of `x ↦ clarkeDirDeriv Φ x u` on an open set `D` where `Φ` is locally
Lipschitz. -/
theorem upperSemicontinuousOn_clarkeDirDeriv_left {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) (u : X) :
    UpperSemicontinuousOn (fun x ↦ clarkeDirDeriv Φ x u) D := by
  intro x hx _ hr
  have hcont : ContinuousAt (fun w : X ↦ (w, u)) x := by fun_prop
  exact eventually_nhdsWithin_of_eventually_nhds
    (hcont.tendsto.eventually (eventually_clarkeDirDeriv_lt hD hΦ hx hr))

/-- **Strict differentiability coincidence**: if `Φ` has strict Fréchet derivative `f'` at `x`,
then `clarkeDirDeriv Φ x u = f' u` for every direction `u`. -/
theorem clarkeDirDeriv_eq_of_hasStrictFDerivAt {Φ : X → ℝ} {f' : X →L[ℝ] ℝ} {x : X}
    (hf : HasStrictFDerivAt Φ f' x) (u : X) :
    clarkeDirDeriv Φ x u = f' u := by
  have hlim : Tendsto (fun p : X × ℝ ↦ (Φ (p.1 + p.2 • u) - Φ p.1) / p.2)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (f' u)) := Metric.tendsto_nhds.2 fun δ hδ ↦ by
    let ε : ℝ := δ / (2 * (‖u‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hcont : Continuous (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.1)) :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
    have h0 : Tendsto (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.1)) (𝓝 (x, (0 : ℝ))) (𝓝 (x, x)) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    have hψ : Tendsto (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.1))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) :=
      h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    filter_upwards [hψ.eventually (hf.isLittleO.bound hε),
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hbd hp_pos
    have ht_pos : 0 < p.2 := hp_pos.2
    change ‖Φ (p.1 + p.2 • u) - Φ p.1 - f' (p.1 + p.2 • u - p.1)‖ ≤
      ε * ‖p.1 + p.2 • u - p.1‖ at hbd
    rw [add_sub_cancel_left, f'.map_smul, smul_eq_mul, Real.norm_eq_abs,
      norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
    rw [Real.dist_eq, show (Φ (p.1 + p.2 • u) - Φ p.1) / p.2 - f' u =
      (Φ (p.1 + p.2 • u) - Φ p.1 - p.2 * f' u) / p.2 by field_simp, abs_div, abs_of_pos ht_pos]
    exact ((div_le_div_of_nonneg_right hbd ht_pos.le).trans_eq (by field_simp)).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith : ‖u‖ ≤ ‖u‖ + 1) hε.le).trans_lt
        (by dsimp [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
            exact half_lt_self hδ))
  exact hlim.limsup_eq

/-- **Smooth coincidence (`C¹` case)**: if `Φ` is `C¹` at `x` in a real normed space, then
`clarkeDirDeriv Φ x u = fderiv ℝ Φ x u` for every direction `u`. -/
theorem clarkeDirDeriv_eq_fderiv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} {x : E} (hΦ : ContDiffAt ℝ 1 Φ x) (u : E) :
    clarkeDirDeriv Φ x u = fderiv ℝ Φ x u :=
  clarkeDirDeriv_eq_of_hasStrictFDerivAt (hΦ.hasStrictFDerivAt_fderiv one_ne_zero) u

end SemicontinuityAndSmooth

/-! ### Clarke generalized gradient, Hahn–Banach duality, and Lebourg's Mean Value Theorem -/

section SubdifferentialAndLebourg

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Clarke generalized gradient (generalized subdifferential) `∂_C Φ(x)` of `Φ : X → ℝ` at `x`,
consisting of all continuous linear functionals `ζ : X →L[ℝ] ℝ` satisfying
`ζ u ≤ clarkeDirDeriv Φ x u` for every `u : X`. -/
def clarkeSubdiff (Φ : X → ℝ) (x : X) : Set (X →L[ℝ] ℝ) :=
  {ζ | ∀ u : X, ζ u ≤ clarkeDirDeriv Φ x u}

/-- Definitional formula for `TauCeti.clarkeSubdiff`. -/
theorem clarkeSubdiff_def (Φ : X → ℝ) (x : X) :
    clarkeSubdiff Φ x = {ζ | ∀ u : X, ζ u ≤ clarkeDirDeriv Φ x u} := rfl

/-- Membership characterization for `TauCeti.clarkeSubdiff`. -/
@[simp, grind =]
theorem mem_clarkeSubdiff_iff {Φ : X → ℝ} {x : X} {ζ : X →L[ℝ] ℝ} :
    ζ ∈ clarkeSubdiff Φ x ↔ ∀ u : X, ζ u ≤ clarkeDirDeriv Φ x u := Iff.rfl

/-- At every point `x : X`, `clarkeSubdiff Φ x` is closed in `X →L[ℝ] ℝ`. -/
theorem isClosed_clarkeSubdiff (Φ : X → ℝ) (x : X) : IsClosed (clarkeSubdiff Φ x) := by
  rw [show clarkeSubdiff Φ x = ⋂ u : X, {ζ : X →L[ℝ] ℝ | ζ u ≤ clarkeDirDeriv Φ x u} by ext; simp]
  exact isClosed_iInter fun u ↦
    isClosed_le (ContinuousLinearMap.apply ℝ ℝ u).continuous continuous_const

/-- At every point `x : X`, `clarkeSubdiff Φ x` is convex. -/
theorem convex_clarkeSubdiff (Φ : X → ℝ) (x : X) : Convex ℝ (clarkeSubdiff Φ x) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab u
  have hr : clarkeDirDeriv Φ x u = a * clarkeDirDeriv Φ x u + b * clarkeDirDeriv Φ x u := by
    rw [← add_mul, hab, one_mul]
  change a * ζ₁ u + b * ζ₂ u ≤ clarkeDirDeriv Φ x u
  nlinarith [mul_le_mul_of_nonneg_left (hζ₁ u) ha, mul_le_mul_of_nonneg_left (hζ₂ u) hb]

/-- Dual-norm bound: if `Φ` is `K`-Lipschitz on a neighborhood `U ∈ 𝓝 x`, then every
`ζ ∈ clarkeSubdiff Φ x` has operator norm `‖ζ‖ ≤ K`. -/
theorem norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith {K : ℝ≥0} {U : Set X} {Φ : X → ℝ} {x : X}
    (hU : U ∈ 𝓝 x) (hlip : LipschitzOnWith K Φ U) {ζ : X →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff Φ x) : ‖ζ‖ ≤ K := by
  refine ζ.opNorm_le_bound K.coe_nonneg fun u ↦ ?_
  have hbd : ∀ v : X, ζ v ≤ (K : ℝ) * ‖v‖ := fun v ↦
    (hζ v).trans ((le_abs_self _).trans (abs_clarkeDirDeriv_le_of_lipschitzOnWith hU hlip v))
  have hneg := hbd (-u); rw [ζ.map_neg, norm_neg] at hneg
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hbd u⟩

/-- Boundedness of `clarkeSubdiff Φ x` when `D` is open, `Φ` is locally Lipschitz on `D`, and
`x ∈ D`. -/
theorem isBounded_clarkeSubdiff {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) :
    Bornology.IsBounded (clarkeSubdiff Φ x) := by
  obtain ⟨K, _, hr, _, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  rw [Metric.isBounded_iff_subset_closedBall (0 : X →L[ℝ] ℝ)]
  exact ⟨K, fun ζ hζ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using
    norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (Metric.ball_mem_nhds x hr) hlip hζ⟩

private lemma exists_clarkeSubdiff_of_linearPMap {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (f₀ : X →ₗ.[ℝ] ℝ)
    (hf₀ : ∀ u : f₀.domain, f₀ u ≤ clarkeDirDeriv Φ x u) :
    ∃ ζ ∈ clarkeSubdiff Φ x, ∀ u : f₀.domain, ζ u = f₀ u := by
  obtain ⟨K, _, hr, _, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f₀ (clarkeDirDeriv Φ x)
    (fun c hc v ↦ clarkeDirDeriv_smul_of_pos hD hΦ hx v hc) (clarkeDirDeriv_add_le hD hΦ hx) hf₀
  have hg_bd : ∀ v : X, ‖g v‖ ≤ (K : ℝ) * ‖v‖ := fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hpos := (hg_le v).trans ((le_abs_self _).trans
      (abs_clarkeDirDeriv_le_of_lipschitzOnWith (Metric.ball_mem_nhds x hr) hlip v))
    have hneg := (hg_le (-v)).trans ((le_abs_self _).trans
      (abs_clarkeDirDeriv_le_of_lipschitzOnWith (Metric.ball_mem_nhds x hr) hlip (-v)))
    rw [g.map_neg, norm_neg] at hneg; exact ⟨by linarith, hpos⟩
  exact ⟨g.mkContinuous K hg_bd, fun v ↦ hg_le v, fun u ↦ hg_ext u⟩

private lemma mul_le_clarkeDirDeriv_smul {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) {u : X} {s : ℝ}
    (hpos : s ≤ clarkeDirDeriv Φ x u) (hneg : -s ≤ clarkeDirDeriv Φ x (-u)) (c : ℝ) :
    c * s ≤ clarkeDirDeriv Φ x (c • u) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · calc c * s = (-c) * (-s) := by ring
      _ ≤ (-c) * clarkeDirDeriv Φ x (-u) := mul_le_mul_of_nonneg_left hneg (neg_pos.2 hc).le
      _ = clarkeDirDeriv Φ x ((-c) • (-u)) :=
          (clarkeDirDeriv_smul_of_pos hD hΦ hx (-u) (neg_pos.2 hc)).symm
      _ = clarkeDirDeriv Φ x (c • u) := by rw [neg_smul, smul_neg, neg_neg]
  · simp
  · exact (mul_le_mul_of_nonneg_left hpos hc.le).trans_eq
      (clarkeDirDeriv_smul_of_pos hD hΦ hx u hc).symm

/-- **Hahn–Banach support identity**: if `D` is open, `Φ` is locally Lipschitz on `D`, and
`x ∈ D`, then for every direction `u : X` there exists `ζ ∈ clarkeSubdiff Φ x` achieving
`ζ u = clarkeDirDeriv Φ x u`. -/
theorem exists_mem_clarkeSubdiff_apply_eq {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    ∃ ζ ∈ clarkeSubdiff Φ x, ζ u = clarkeDirDeriv Φ x u := by
  let f₀ : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' u (clarkeDirDeriv Φ x u) fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc_ne
    · simp
    · simp [(smul_eq_zero.1 hc).resolve_left hc_ne]
  have hf₀ : ∀ v : f₀.domain, f₀ v ≤ clarkeDirDeriv Φ x v := by
    rintro ⟨v, hv⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
    have hneg : -clarkeDirDeriv Φ x u ≤ clarkeDirDeriv Φ x (-u) := by
      have hadd := clarkeDirDeriv_add_le hD hΦ hx u (-u)
      rw [add_neg_cancel, clarkeDirDeriv_zero_right] at hadd; linarith
    exact mul_le_clarkeDirDeriv_smul hD hΦ hx le_rfl hneg c
  obtain ⟨ζ, hζ, hext⟩ := exists_clarkeSubdiff_of_linearPMap hD hΦ hx f₀ hf₀
  exact ⟨ζ, hζ, (hext ⟨u, Submodule.mem_span_singleton_self u⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)⟩

/-- **Nonemptiness of the Clarke generalized gradient** at `x ∈ D` when `D` is open and `Φ` is
locally Lipschitz on `D`. -/
theorem nonempty_clarkeSubdiff {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) : (clarkeSubdiff Φ x).Nonempty :=
  let ⟨ζ, hζ, _⟩ := exists_mem_clarkeSubdiff_apply_eq hD hΦ hx 0
  ⟨ζ, hζ⟩

/-- Support-function greatest-value characterization of `clarkeDirDeriv` over `clarkeSubdiff`. -/
theorem isGreatest_eval_clarkeSubdiff {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    IsGreatest ((fun ζ : X →L[ℝ] ℝ ↦ ζ u) '' clarkeSubdiff Φ x) (clarkeDirDeriv Φ x u) := by
  obtain ⟨ζ, hζ, hζu⟩ := exists_mem_clarkeSubdiff_apply_eq hD hΦ hx u
  refine ⟨⟨ζ, hζ, hζu⟩, ?_⟩
  rintro _ ⟨ζ', hζ', rfl⟩
  exact hζ' u

/-- Support-function `sSup` representation of `clarkeDirDeriv` over `clarkeSubdiff`. -/
theorem clarkeDirDeriv_eq_sSup_clarkeSubdiff {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    clarkeDirDeriv Φ x u = sSup ((fun ζ : X →L[ℝ] ℝ ↦ ζ u) '' clarkeSubdiff Φ x) :=
  (isGreatest_eval_clarkeSubdiff hD hΦ hx u).csSup_eq.symm

/-- Reflection symmetry of the Clarke generalized gradient:
`clarkeSubdiff (-Φ) x = -clarkeSubdiff Φ x`. -/
theorem clarkeSubdiff_neg (Φ : X → ℝ) (x : X) :
    clarkeSubdiff (-Φ) x = -clarkeSubdiff Φ x := by
  ext ζ
  simp only [mem_clarkeSubdiff_iff, Set.mem_neg, FunLike.coe_neg, Pi.neg_apply,
    clarkeDirDeriv_neg_left]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · simpa using h (-u)
  · simpa using h (-u)

/-- Scalar rule for `clarkeSubdiff` when `D` is open, `Φ` is locally Lipschitz on `D`, and
`x ∈ D`. -/
theorem clarkeSubdiff_smul {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (c : ℝ) :
    clarkeSubdiff (c • Φ) x = c • clarkeSubdiff Φ x := by
  have hpos_eq : ∀ {a : ℝ}, 0 < a → clarkeSubdiff (a • Φ) x = a • clarkeSubdiff Φ x :=
    fun {a} ha ↦ by
      ext ζ; rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', mem_clarkeSubdiff_iff,
        mem_clarkeSubdiff_iff]
      refine ⟨fun h u ↦ (mul_le_mul_of_nonneg_left ((h u).trans_eq
        (clarkeDirDeriv_smul_fun_of_nonneg hD hΦ hx ha.le u)) (inv_pos.2 ha).le).trans_eq
        (inv_mul_cancel_left₀ ha.ne' _), fun h u ↦ by
        rw [clarkeDirDeriv_smul_fun_of_nonneg hD hΦ hx ha.le u]
        exact (mul_inv_cancel_left₀ ha.ne' (ζ u)).symm.trans_le
          (mul_le_mul_of_nonneg_left (h u) ha.le)⟩
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show c • Φ = -((-c) • Φ) by rw [neg_smul, neg_neg], clarkeSubdiff_neg,
      hpos_eq (neg_pos.2 hc)]
    ext ζ; rw [Set.mem_neg, Set.mem_smul_set_iff_inv_smul_mem₀ (neg_pos.2 hc).ne',
      Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne,
      show (-c)⁻¹ • (-ζ) = c⁻¹ • ζ by rw [smul_neg, inv_neg, neg_smul, neg_neg]]
  · have hzero : clarkeSubdiff (0 : X → ℝ) x = {(0 : X →L[ℝ] ℝ)} := by
      ext ζ; simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_zero_left, Set.mem_singleton_iff,
        ContinuousLinearMap.ext_iff, zero_apply]
      exact ⟨fun h u ↦ le_antisymm (h u)
        (by have h' := h (-u); rw [ζ.map_neg] at h'; linarith), fun h u ↦ by simp [h u]⟩
    rw [show (0 : ℝ) • Φ = 0 from zero_smul ℝ Φ, hzero]
    exact (Set.zero_smul_set (nonempty_clarkeSubdiff hD hΦ hx)).symm
  · exact hpos_eq hc

/-- Singleton collapse of `clarkeSubdiff` at a strict Fréchet differentiability point. -/
theorem clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt {Φ : X → ℝ} {f' : X →L[ℝ] ℝ} {x : X}
    (hf : HasStrictFDerivAt Φ f' x) : clarkeSubdiff Φ x = {f'} := by
  ext ζ; simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_eq_of_hasStrictFDerivAt hf,
    mem_singleton_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun u ↦ ?_, fun h u ↦ by simp [h]⟩
  have h1 := h u; have h2 := h (-u); rw [ζ.map_neg, f'.map_neg] at h2; linarith

/-- Singleton collapse of `clarkeSubdiff` at a `C¹` point. -/
theorem clarkeSubdiff_eq_singleton_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} {x : E} (hΦ : ContDiffAt ℝ 1 Φ x) :
    clarkeSubdiff Φ x = {fderiv ℝ Φ x} :=
  clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt (hΦ.hasStrictFDerivAt_fderiv one_ne_zero)

private lemma eventually_abs_diff_quotient_slice {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |(Φ (x + t • u) - Φ x) / t| ≤ M := by
  obtain ⟨K, _, hr, _, hlip⟩ := exists_lipschitzOnWith_ball_of_locallyLipschitzOn hD hΦ hx
  exact ⟨(K : ℝ) * ‖u‖, ((tendsto_const_nhds (x := x)).prodMk tendsto_id).eventually
    (eventually_abs_diff_quotient_le_of_lipschitzOnWith (Metric.ball_mem_nhds x hr) hlip u)⟩

private lemma isBoundedUnder_le_slice_of_ball {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (Φ (x + t • u) - Φ x) / t) :=
  let ⟨M, hM⟩ := eventually_abs_diff_quotient_slice hD hΦ hx u
  ⟨M, hM.mono fun _ ht ↦ (abs_le.1 ht).2⟩

private lemma limsup_slice_le_clarkeDirDeriv {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (u : X) :
    Filter.limsup (fun t : ℝ ↦ (Φ (x + t • u) - Φ x) / t) (𝓝[>] (0 : ℝ)) ≤
      clarkeDirDeriv Φ x u := by
  obtain ⟨M, hM⟩ := eventually_abs_diff_quotient_slice hD hΦ hx u
  have hcob : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun t : ℝ ↦ (Φ (x + t • u) - Φ x) / t) :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := -M)
      (hM.mono fun _ ht ↦ (abs_le.1 ht).1).frequently
  rw [clarkeDirDeriv_def]
  exact Filter.limsup_le_limsup_of_le ((tendsto_const_nhds (x := x)).prodMk tendsto_id)
    hcob (isBoundedUnder_le_clarkeDirDeriv hD hΦ hx u)

/-- **Fermat's rule (local minimum)**: if `D` is open, `Φ` is locally Lipschitz on `D`, `x ∈ D`,
and `IsLocalMin Φ x`, then `0 ∈ clarkeSubdiff Φ x`. -/
theorem zero_mem_clarkeSubdiff_of_isLocalMin {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (hmin : IsLocalMin Φ x) :
    (0 : X →L[ℝ] ℝ) ∈ clarkeSubdiff Φ x := by
  intro u; rw [zero_apply]
  have ht_tend : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have ht_cont : ContinuousAt (fun t : ℝ ↦ x + t • u) 0 := by fun_prop
    simpa using ht_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (Φ (x + t • u) - Φ x) / t := by
    filter_upwards [ht_tend.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hp
    exact div_nonneg (sub_nonneg.2 ht) hp.le
  exact (Filter.le_limsup_of_frequently_le hnonneg.frequently
    (isBoundedUnder_le_slice_of_ball hD hΦ hx u)).trans
    (limsup_slice_le_clarkeDirDeriv hD hΦ hx u)

/-- **Fermat's rule (local maximum)**: if `D` is open, `Φ` is locally Lipschitz on `D`, `x ∈ D`,
and `IsLocalMax Φ x`, then `0 ∈ clarkeSubdiff Φ x`. -/
theorem zero_mem_clarkeSubdiff_of_isLocalMax {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (hmax : IsLocalMax Φ x) :
    (0 : X →L[ℝ] ℝ) ∈ clarkeSubdiff Φ x := by
  have hneg : (0 : X →L[ℝ] ℝ) ∈ clarkeSubdiff (-Φ) x :=
    zero_mem_clarkeSubdiff_of_isLocalMin hD (fun y hy ↦ let ⟨K, U, hU, hlip⟩ := hΦ hy
      ⟨K, U, hU, fun a ha b hb ↦ by simpa [edist_neg_neg] using hlip ha hb⟩) hx hmax.neg
  rwa [clarkeSubdiff_neg, Set.mem_neg, neg_zero] at hneg

/-- **Fermat's rule (local extremum)**: if `D` is open, `Φ` is locally Lipschitz on `D`, `x ∈ D`,
and `IsLocalExtr Φ x`, then `0 ∈ clarkeSubdiff Φ x`. -/
theorem zero_mem_clarkeSubdiff_of_isLocalExtr {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x : X} (hx : x ∈ D) (hextr : IsLocalExtr Φ x) :
    (0 : X →L[ℝ] ℝ) ∈ clarkeSubdiff Φ x :=
  hextr.elim (zero_mem_clarkeSubdiff_of_isLocalMin hD hΦ hx)
    (zero_mem_clarkeSubdiff_of_isLocalMax hD hΦ hx)

private lemma exists_clarkeSubdiff_of_isLocalMin_line {D : Set X} {Φ : X → ℝ} (hD : IsOpen D)
    (hΦ : LocallyLipschitzOn D Φ) {x y : X} (hxy : x ≠ y) {τ : ℝ} (hzD : x + τ • (y - x) ∈ D)
    (hmin : IsLocalMin (fun t : ℝ ↦ Φ (x + t • (y - x)) - t * (Φ y - Φ x)) τ) :
    ∃ ζ ∈ clarkeSubdiff Φ (x + τ • (y - x)), Φ y - Φ x = ζ (y - x) := by
  set z : X := x + τ • (y - x)
  have hdir : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (Φ y - Φ x) ≤ clarkeDirDeriv Φ z (s • (y - x)) := fun s _ ↦ by
    have ht_tend : Tendsto (fun h : ℝ ↦ τ + h * s) (𝓝[>] (0 : ℝ)) (𝓝 τ) := by
      have ht_cont : ContinuousAt (fun h : ℝ ↦ τ + h * s) 0 := by fun_prop
      simpa using ht_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hnonneg : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
        s * (Φ y - Φ x) ≤ (Φ (z + h • (s • (y - x))) - Φ z) / h := by
      filter_upwards [ht_tend.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh hp
      rw [show z + h • (s • (y - x)) = x + (τ + h * s) • (y - x) by
        dsimp [z]; rw [add_smul, mul_smul, add_assoc], le_div_iff₀ (show 0 < h from hp)]
      change Φ z - τ * (Φ y - Φ x) ≤ _ at hh; nlinarith
    exact (Filter.le_limsup_of_frequently_le hnonneg.frequently
      (isBoundedUnder_le_slice_of_ball hD hΦ hzD (s • (y - x)))).trans
      (limsup_slice_le_clarkeDirDeriv hD hΦ hzD (s • (y - x)))
  let f₀ : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (y - x) (Φ y - Φ x) (sub_ne_zero.2 hxy.symm)
  have hf₀ : ∀ u : f₀.domain, f₀ u ≤ clarkeDirDeriv Φ z u := by
    rintro ⟨u, hu⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [show f₀ ⟨c • (y - x), hu⟩ = c * (Φ y - Φ x) by
      simpa [f₀, smul_eq_mul] using LinearPMap.mkSpanSingleton'_apply (y - x) (Φ y - Φ x) _ c hu]
    exact mul_le_clarkeDirDeriv_smul hD hΦ hzD (by simpa using hdir 1 (Or.inl rfl))
      (by simpa using hdir (-1) (Or.inr rfl)) c
  obtain ⟨ζ, hζ, hext⟩ := exists_clarkeSubdiff_of_linearPMap hD hΦ hzD f₀ hf₀
  exact ⟨ζ, hζ, ((hext ⟨y - x, Submodule.mem_span_singleton_self _⟩).trans
    (LinearPMap.mkSpanSingleton_apply ℝ ℝ (sub_ne_zero.2 hxy.symm) (Φ y - Φ x))).symm⟩

/-- **Lebourg's Mean Value Theorem**: if `D` is open, `Φ` is locally Lipschitz on `D`, and
`segment ℝ x y ⊆ D` with `x ≠ y`, then there exist `τ ∈ Ioo (0 : ℝ) 1` and
`ζ ∈ clarkeSubdiff Φ (x + τ • (y - x))` such that `Φ y - Φ x = ζ (y - x)`. -/
theorem lebourg_mvt {D : Set X} {Φ : X → ℝ} (hD : IsOpen D) (hΦ : LocallyLipschitzOn D Φ)
    {x y : X} (hseg : segment ℝ x y ⊆ D) (hxy : x ≠ y) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ ζ ∈ clarkeSubdiff Φ (x + τ • (y - x)),
      Φ y - Φ x = ζ (y - x) := by
  let γ : ℝ → X := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := fun t ↦ Φ (γ t) - t * (Φ y - Φ x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x y := fun t ht ↦
    segment_eq_image' ℝ x y ▸ ⟨t, ht, rfl⟩
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) := ContinuousOn.sub
    (fun t ht ↦ (hΦ.continuousOn.continuousAt (hD.mem_nhds (hseg (hγ_mem t ht)))).comp
      (by fun_prop : Continuous γ).continuousAt |>.continuousWithinAt)
    (continuous_id.mul continuous_const).continuousOn
  have hψ01 : ψ 0 = ψ 1 := by simp [ψ, γ]
  obtain ⟨τ₁, hτ₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hψ_cont
  obtain ⟨τ₂, hτ₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hψ_cont
  have hextr : ∃ τ ∈ Ioo (0 : ℝ) 1, IsLocalMin ψ τ ∨ IsLocalMax ψ τ := by
    by_cases h₁ : τ₁ ∈ Ioo (0 : ℝ) 1
    · exact ⟨τ₁, h₁, Or.inl (hmin₁.isLocalMin (Icc_mem_nhds h₁.1 h₁.2))⟩
    by_cases h₂ : τ₂ ∈ Ioo (0 : ℝ) 1
    · exact ⟨τ₂, h₂, Or.inr (hmax₂.isLocalMax (Icc_mem_nhds h₂.1 h₂.2))⟩
    have hbd : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → τ ∉ Ioo (0 : ℝ) 1 → ψ τ = ψ 0 := fun hτ hnot ↦
      hτ.1.eq_or_lt.elim (fun h ↦ h ▸ rfl) fun hp ↦ by
        rw [le_antisymm hτ.2 (not_lt.1 fun hlt ↦ hnot ⟨hp, hlt⟩), hψ01]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact (hbd hτ₂ h₂ ▸ hmax₂ ⟨by norm_num, by norm_num⟩).trans (hbd hτ₁ h₁ ▸ hmin₁ ht)
  obtain ⟨τ, hτ, hloc⟩ := hextr
  have hzD : γ τ ∈ D := hseg (hγ_mem τ ⟨hτ.1.le, hτ.2.le⟩)
  rcases hloc with hmin | hmax
  · exact ⟨τ, hτ, exists_clarkeSubdiff_of_isLocalMin_line hD hΦ hxy hzD hmin⟩
  · have hΦ_neg : LocallyLipschitzOn D (-Φ) := fun z hz ↦ let ⟨K, U, hU, hlip⟩ := hΦ hz
      ⟨K, U, hU, fun a ha b hb ↦ by simpa [edist_neg_neg] using hlip ha hb⟩
    have hmin_neg : IsLocalMin (fun t : ℝ ↦ (-Φ) (γ t) - t * ((-Φ) y - (-Φ) x)) τ := by
      filter_upwards [hmax] with t (ht : ψ t ≤ ψ τ)
      change -Φ (γ τ) - τ * (-Φ y - -Φ x) ≤ -Φ (γ t) - t * (-Φ y - -Φ x)
      dsimp only [ψ] at ht; linarith
    obtain ⟨ζ', hζ', heq'⟩ := exists_clarkeSubdiff_of_isLocalMin_line hD hΦ_neg hxy hzD hmin_neg
    rw [clarkeSubdiff_neg, Set.mem_neg] at hζ'; refine ⟨τ, hτ, -ζ', hζ', ?_⟩
    change Φ y - Φ x = -(ζ' (y - x)); change -Φ y - -Φ x = ζ' (y - x) at heq'; linarith

/-- **Scalar Lebourg Mean Value inequality**: under `IsOpen D`, `LocallyLipschitzOn D Φ`,
`segment ℝ x y ⊆ D`, and `x ≠ y`, there exists `τ ∈ Ioo (0 : ℝ) 1` with
`Φ y - Φ x ≤ clarkeDirDeriv Φ (x + τ • (y - x)) (y - x)`. -/
theorem lebourg_mvt_le {D : Set X} {Φ : X → ℝ} (hD : IsOpen D) (hΦ : LocallyLipschitzOn D Φ)
    {x y : X} (hseg : segment ℝ x y ⊆ D) (hxy : x ≠ y) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, Φ y - Φ x ≤ clarkeDirDeriv Φ (x + τ • (y - x)) (y - x) :=
  let ⟨τ, hτ, _, hζ, heq⟩ := lebourg_mvt hD hΦ hseg hxy
  ⟨τ, hτ, heq ▸ hζ (y - x)⟩

/-- Convex-domain specialization of `TauCeti.lebourg_mvt`. -/
theorem lebourg_mvt_of_convex {D : Set X} {Φ : X → ℝ} (hD : IsOpen D) (hD_conv : Convex ℝ D)
    (hΦ : LocallyLipschitzOn D Φ) {x y : X} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ ζ ∈ clarkeSubdiff Φ (x + τ • (y - x)), Φ y - Φ x = ζ (y - x) :=
  lebourg_mvt hD hΦ (hD_conv.segment_subset hx hy) hxy

end SubdifferentialAndLebourg

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma lipschitzWith_one_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub a b

/-- Exact Clarke directional derivative of `abs : ℝ → ℝ` at `0`: `(abs)⁰(0; u) = |u|`. -/
theorem clarkeDirDeriv_abs_zero (u : ℝ) : clarkeDirDeriv abs 0 u = |u| := by
  have hle : clarkeDirDeriv abs 0 u ≤ |u| := by
    simpa using (le_abs_self _).trans (abs_clarkeDirDeriv_le_of_lipschitzOnWith (x := (0 : ℝ))
      (U := Set.univ) univ_mem lipschitzWith_one_abs.lipschitzOnWith u)
  have hslice_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (|(0 : ℝ) + t • u| - |(0 : ℝ)|) / t = |u| :=
    Filter.Eventually.mono (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun t ht ↦ by
      rw [zero_add, abs_zero, sub_zero, smul_eq_mul, abs_mul, abs_of_pos ht,
        mul_div_cancel_left₀ _ ht.ne']
  exact le_antisymm hle <| (tendsto_const_nhds.congr'
    (hslice_eq.mono fun _ h ↦ h.symm)).limsup_eq.symm.trans_le
    (limsup_slice_le_clarkeDirDeriv isOpen_univ
      lipschitzWith_one_abs.locallyLipschitz.locallyLipschitzOn (mem_univ 0) u)

/-- Exact Clarke generalized gradient of `abs : ℝ → ℝ` at `0`: `∂_C |·|(0) = [-1, 1]`. -/
theorem clarkeSubdiff_abs_zero :
    clarkeSubdiff abs 0 = {ζ : ℝ →L[ℝ] ℝ | ζ 1 ∈ Icc (-1) 1} := by
  ext ζ; rw [mem_clarkeSubdiff_iff, Set.mem_ofPred_eq, mem_Icc]; simp only [clarkeDirDeriv_abs_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ u ↦ ?_⟩
  · have h1 := h 1; have hm1 := h (-1)
    rw [ζ.map_neg, abs_neg, abs_one] at hm1; rw [abs_one] at h1; exact ⟨by linarith, h1⟩
  · rw [show ζ u = u * ζ 1 by simpa [smul_eq_mul] using ζ.map_smul u (1 : ℝ)]
    rcases le_or_gt 0 u with hu | hu <;> [rw [abs_of_nonneg hu]; rw [abs_of_neg hu]] <;> nlinarith

/-- Non-vacuity and nontriviality of `clarkeSubdiff abs 0`. -/
theorem nontrivial_clarkeSubdiff_abs_zero : (clarkeSubdiff abs (0 : ℝ)).Nontrivial := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, by simp [clarkeSubdiff_abs_zero],
    -ContinuousLinearMap.id ℝ ℝ, by simp [clarkeSubdiff_abs_zero], fun heq ↦ ?_⟩
  have h1 := DFunLike.congr_fun heq (1 : ℝ); simp at h1; norm_num at h1

/-- Sharpness witness for Clarke Proposition 2.1.1: `(x, u) ↦ clarkeDirDeriv abs x u` is
upper semicontinuous on `ℝ × ℝ`, yet fails to be continuous at `(0, 1)`. -/
theorem not_continuousAt_clarkeDirDeriv_abs_zero_one :
    ¬ ContinuousAt (fun p : ℝ × ℝ ↦ clarkeDirDeriv abs p.1 p.2) (0, 1) := by
  intro hcont
  have hev := hcont.tendsto.eventually
    (by simp only [clarkeDirDeriv_abs_zero, abs_one]; exact lt_mem_nhds zero_lt_one)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  rcases hev with ⟨P, hP, Q, hQ, hPQ⟩
  obtain ⟨δ, hδ, hPball⟩ := Metric.mem_nhds_iff.1 hP
  have hxP : P (-(δ / 2)) := hPball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hstrict : HasStrictFDerivAt abs (-ContinuousLinearMap.id ℝ ℝ) (-(δ / 2)) :=
    (hasStrictFDerivAt_id (-(δ / 2))).neg.congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds (neg_lt_zero.2 (half_pos hδ)))
        fun _ (ht : _ < 0) ↦ (abs_of_neg ht).symm)
  have hneg1 : clarkeDirDeriv abs (-(δ / 2)) 1 = -1 := by
    simpa using clarkeDirDeriv_eq_of_hasStrictFDerivAt hstrict 1
  have hpos := hPQ hxP (mem_of_mem_nhds hQ); linarith

/-- Smooth contrast with `abs`: `clarkeDirDeriv (fun t : ℝ ↦ t ^ 2) x u = 2 * x * u`. -/
theorem clarkeDirDeriv_sq (x u : ℝ) :
    clarkeDirDeriv (fun t : ℝ ↦ t ^ 2) x u = 2 * x * u := by
  rw [clarkeDirDeriv_eq_of_hasStrictFDerivAt (hasStrictDerivAt_pow 2 x).hasStrictFDerivAt u]
  simp [smul_eq_mul]; ring

/-- Smooth singleton collapse for `fun t : ℝ ↦ t ^ 2` at every `x : ℝ`. -/
theorem clarkeSubdiff_sq (x : ℝ) :
    clarkeSubdiff (fun t : ℝ ↦ t ^ 2) x = {fderiv ℝ (fun t : ℝ ↦ t ^ 2) x} := by
  have hd := (hasStrictDerivAt_pow 2 x).hasStrictFDerivAt
  rw [clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt hd, hd.hasFDerivAt.fderiv]

/-- Sharpness witness for `LocallyLipschitzOn`: `t ↦ Real.sqrt |t|` is continuous on `ℝ`, yet
fails to be locally Lipschitz on `Set.univ`. -/
theorem not_locallyLipschitzOn_sqrt_abs :
    ¬ LocallyLipschitzOn Set.univ (fun t : ℝ ↦ Real.sqrt |t|) := by
  intro hloc
  obtain ⟨K, U, hU, hlip⟩ := hloc (mem_univ (0 : ℝ))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (nhdsWithin_univ (0 : ℝ) ▸ hU)
  let t : ℝ := min (r / 2) (1 / (2 * ((K : ℝ) + 1) ^ 2))
  have ht_pos : 0 < t := lt_min (half_pos hr) (by positivity)
  have htU : t ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hdist := hlip.dist_le_mul t htU 0 (mem_of_mem_nhds (nhdsWithin_univ (0 : ℝ) ▸ hU))
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_zero, Real.sqrt_zero, sub_zero,
    abs_of_pos ht_pos, abs_of_nonneg (Real.sqrt_nonneg _)] at hdist
  have hsq : t ≤ ((K : ℝ) + 1) ^ 2 * t ^ 2 := by
    calc t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht_pos.le).symm
      _ ≤ (((K : ℝ) + 1) * t) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg t]) (hdist.trans (by nlinarith))
      _ = ((K : ℝ) + 1) ^ 2 * t ^ 2 := mul_pow _ _ 2
  have h2 : ((K : ℝ) + 1) ^ 2 * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans_eq (by field_simp)
  nlinarith

end Witnesses

end TauCeti
