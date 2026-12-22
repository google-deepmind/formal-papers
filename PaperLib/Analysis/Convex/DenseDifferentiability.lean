/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Local Lipschitzness and Generic Differentiability of Convex Functions

Convex real-valued functions on general real normed spaces enjoy strong first-order regularity:
any local upper bound on an open ball propagates via the convex midpoint inequality to a symmetric
two-sided bound and local Lipschitz continuity, without finite-dimensionality assumptions.

Combining local Lipschitz continuity and one-sided directional-derivative calculus with Baire's
category theorem yields the two classical generic differentiability theorems in Banach spaces:

1. **Mazur's generic Gâteaux differentiability theorem**
   (`ConvexOn.exists_isGδ_dense_gateauxDifferentiableAt`,
   `ConvexOn.exists_isGδ_dense_unique_subdifferential`): on a separable real Banach space, every
   continuous convex function is Gâteaux differentiable (equivalently, has a singleton
   subdifferential) on a dense `Gδ` set.
2. **Asplund's generic Fréchet differentiability theorem**
   (`ConvexOn.exists_isGδ_dense_differentiableAt`): on a real Banach space whose strong dual is
   separable, every continuous convex function is Fréchet differentiable on a dense `Gδ` set,
   proved via Kadec–Asplund Fréchet-smooth renorming and the Borwein–Preiss smooth variational
   principle.

## Main declarations

* `ConvexOn.lipschitzOnWith_half_ball_of_bddAbove`, `ConvexOn.locallyLipschitz_of_bddAbove`,
  `ConvexOn.continuousAt_of_bddAbove`, `ConvexOn.locallyLipschitz_of_exists_bddAbove`,
  `ConvexOn.continuous_of_exists_bddAbove`, `ConvexOn.locallyLipschitz_of_continuous`,
  `ConvexOn.exists_lipschitzOnWith_closedBall_of_continuous`: local Lipschitzness and continuity
  of convex functions on arbitrary real normed spaces from local upper bounds or continuity.
* `ConvexOn.countable_not_differentiableAt_real`: a convex function `ℝ → ℝ` is differentiable off
  a countable set.
* `ConvexOn.exists_isGδ_dense_gateauxDifferentiableAt` and
  `ConvexOn.exists_isGδ_dense_unique_subdifferential`: Mazur's generic Gâteaux differentiability
  theorem and singleton-subdifferential corollary on separable Banach spaces.
* `ConvexOn.nonempty_subdifferential_coe`, `ConvexOn.opNorm_subdifferential_le_of_lipschitzOn`,
  and `ConvexOn.exists_isGδ_dense_differentiableAt`: subdifferential nonemptiness, operator-norm
  bounds from local Lipschitzness, and Asplund's generic Fréchet differentiability theorem on
  Banach spaces with separable strong dual.
* `ConvexOn.exists_isGδ_dense_differentiableAt_abs_and_not_zero`,
  `ConvexOn.exists_lipschitzOnWith_abs_ball`,
  `ConvexOn.exists_isGδ_dense_differentiableAt_norm_fin2_and_not_zero`, and
  `ConvexOn.exists_isGδ_dense_unique_subdifferential_norm_fin2_and_nonsingleton_zero`:
  concrete witnesses separating generic differentiability from singular points on `ℝ` and
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Amos Uderzo, *Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion
  Constraints*, arXiv:2412.04155 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology Metric
open scoped NNReal

namespace ConvexOn

/-! ### Local Lipschitzness and continuity from local upper bounds -/

section LocalLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

private lemma lipschitzOnWith_half_ball_of_bddAbove (hf : ConvexOn ℝ Set.univ f)
    {x₀ : E} {r M : ℝ} (hr : 0 < r) (hM : ∀ y ∈ Metric.ball x₀ r, f y ≤ M) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball x₀ (r / 2)) := by
  let B : ℝ := max M (M - 2 * f x₀)
  have hB : ∀ a : E, dist a x₀ < r → |f a| ≤ B := fun a ha ↦ by
    let z : E := (2 : ℝ) • x₀ - a
    have hz_ball : z ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z - x₀ = -(a - x₀) := by dsimp [z]; module
      rw [hdiff, norm_neg, ← dist_eq_norm]
      exact ha
    have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • z = x₀ := by dsimp [z]; module
    have hconv := hf.2 (mem_univ a) (mem_univ z)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
    have hfa : f a ≤ M := hM a ha
    have hfz : f z ≤ M := hM z hz_ball
    exact abs_le.mpr ⟨by linarith [le_max_right M (M - 2 * f x₀)], hfa.trans (le_max_left _ _)⟩
  have hsub : ConvexOn ℝ (Metric.ball x₀ r) f := hf.subset (subset_univ _) (convex_ball x₀ r)
  have hlip := hsub.lipschitzOnWith_of_abs_le (ε := r / 2) (half_pos hr) hB
  rw [show r - r / 2 = r / 2 by ring] at hlip
  exact ⟨_, hlip⟩

/-- A convex function bounded above on `Metric.ball x₀ r` (`0 < r`) in any real normed space is
Lipschitz on `Metric.ball x₀ (r / 4)`. -/
theorem locallyLipschitz_of_bddAbove (hf : ConvexOn ℝ Set.univ f) {x₀ : E} {r M : ℝ}
    (hr : 0 < r) (hM : ∀ y ∈ Metric.ball x₀ r, f y ≤ M) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball x₀ (r / 4)) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_half_ball_of_bddAbove hf hr hM
  exact ⟨K, hK.mono (Metric.ball_subset_ball (by linarith))⟩

/-- A convex function bounded above on `Metric.ball x₀ r` (`0 < r`) in any real normed space is
continuous at `x₀`. -/
theorem continuousAt_of_bddAbove (hf : ConvexOn ℝ Set.univ f) {x₀ : E} {r M : ℝ}
    (hr : 0 < r) (hM : ∀ y ∈ Metric.ball x₀ r, f y ≤ M) : ContinuousAt f x₀ := by
  obtain ⟨K, hK⟩ := hf.locallyLipschitz_of_bddAbove hr hM
  exact hK.continuousOn.continuousAt (Metric.ball_mem_nhds x₀ (by positivity))

/-- A convex function on a real normed space bounded above on some nonempty open ball is
locally Lipschitz everywhere. -/
theorem locallyLipschitz_of_exists_bddAbove (hf : ConvexOn ℝ Set.univ f) {x₀ : E} {r M : ℝ}
    (hr : 0 < r) (hM : ∀ y ∈ Metric.ball x₀ r, f y ≤ M) : LocallyLipschitz f := by
  have hcont : ContinuousAt f x₀ := hf.continuousAt_of_bddAbove hr hM
  have htfae : LocallyLipschitzOn Set.univ f ↔ ∃ y ∈ (Set.univ : Set E), ContinuousAt f y :=
    (hf.continuousOn_tfae isOpen_univ ⟨x₀, mem_univ x₀⟩).out 1 3
  exact locallyLipschitzOn_univ.mp (htfae.mpr ⟨x₀, mem_univ x₀, hcont⟩)

/-- A convex function on a real normed space bounded above on some nonempty open ball is
continuous everywhere. -/
theorem continuous_of_exists_bddAbove (hf : ConvexOn ℝ Set.univ f) {x₀ : E} {r M : ℝ}
    (hr : 0 < r) (hM : ∀ y ∈ Metric.ball x₀ r, f y ≤ M) : Continuous f :=
  (hf.locallyLipschitz_of_exists_bddAbove hr hM).continuous

/-- Every continuous convex function on a real normed space is locally Lipschitz. -/
theorem locallyLipschitz_of_continuous (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    LocallyLipschitz f :=
  locallyLipschitzOn_univ.mp
    ((hf.locallyLipschitzOn_iff_continuousOn isOpen_univ).mpr hcont.continuousOn)

/-- Every continuous convex function on a real normed space is Lipschitz on a closed ball of
positive radius around every point. -/
theorem exists_lipschitzOnWith_closedBall_of_continuous (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (x₀ : E) :
    ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall x₀ r) := by
  obtain ⟨K, t, ht, hKt⟩ := hf.locallyLipschitz_of_continuous hcont x₀
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨R / 2, half_pos hR, K, hKt.mono ?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hRt

end LocalLipschitz

/-! ### Mazur's generic Gâteaux differentiability theorem -/

section Mazur

/-- A convex function `g : ℝ → ℝ` is differentiable outside a countable subset of `ℝ`. -/
theorem countable_not_differentiableAt_real {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    {s : ℝ | ¬ DifferentiableAt ℝ g s}.Countable := by
  classical
  let S : Set ℝ := {s : ℝ | ¬ DifferentiableAt ℝ g s}
  have hlt : ∀ s ∈ S, derivWithin g (Iio s) s < derivWithin g (Ioi s) s := fun s hs ↦ by
    have hle :=
      hg.leftDeriv_le_rightDeriv_of_mem_interior (by simp : s ∈ interior (Set.univ : Set ℝ))
    refine lt_of_le_of_ne hle fun heq ↦ hs ?_
    have hl : HasDerivWithinAt g (derivWithin g (Ioi s) s) (Iio s) s :=
      heq ▸ hg.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
    have hr : HasDerivWithinAt g (derivWithin g (Ioi s) s) (Ioi s) s :=
      hg.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
    have hu : HasDerivWithinAt g (derivWithin g (Ioi s) s) ((Set.univ : Set ℝ) \ {s}) s := by
      have hset : Iio s ∪ Ioi s = (Set.univ : Set ℝ) \ {s} := by
        ext t
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and, ne_iff_lt_or_gt]
      exact hset ▸ hl.union hr
    exact (hasDerivWithinAt_univ.mp (hasDerivWithinAt_sdiff_singleton.mp hu)).differentiableAt
  have hrat : ∀ s : S, ∃ q : ℚ,
      derivWithin g (Iio s.val) s.val < (q : ℝ) ∧ (q : ℝ) < derivWithin g (Ioi s.val) s.val :=
    fun s ↦ exists_rat_btwn (hlt s.val s.property)
  let φ : S → ℚ := fun s ↦ (hrat s).choose
  have hinj : Function.Injective φ := fun s₁ s₂ hq ↦ by
    by_contra hne
    have hval : s₁.val ≠ s₂.val := fun h ↦ hne (Subtype.ext h)
    have horder : ∀ a b : S, a.val < b.val → (φ a : ℝ) < (φ b : ℝ) := fun a b hab ↦ by
      have ha : (φ a : ℝ) < derivWithin g (Ioi a.val) a.val := (hrat a).choose_spec.2
      have hb : derivWithin g (Iio b.val) b.val < (φ b : ℝ) := (hrat b).choose_spec.1
      have h1 : derivWithin g (Ioi a.val) a.val ≤ slope g a.val b.val :=
        hg.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ b.val) hab
      have h2 : slope g a.val b.val ≤ derivWithin g (Iio b.val) b.val :=
        hg.slope_le_leftDeriv_of_mem_interior (mem_univ a.val) (by simp) hab
      linarith
    rcases lt_or_gt_of_ne hval with h12 | h21
    · have := horder s₁ s₂ h12; rw [hq] at this; exact lt_irrefl _ this
    · have := horder s₂ s₁ h21; rw [hq] at this; exact lt_irrefl _ this
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma exists_differentiableAt_real_ball {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {δ : ℝ} (hδ : 0 < δ) : ∃ s ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ g s := by
  by_contra hnone
  push Not at hnone
  have hsub : Ioo (-δ) δ ⊆ {s : ℝ | ¬ DifferentiableAt ℝ g s} := fun s hs ↦
    hnone s (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
  have hcnt :=
    Cardinal.Real.Ioo_countable_iff.mp ((countable_not_differentiableAt_real hg).mono hsub)
  linarith

private lemma convexOn_line {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x₀ v : E) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ f (x₀ + s • v)) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : x₀ + (a • s₁ + b • s₂) • v = a • (x₀ + s₁ • v) + b • (x₀ + s₂ • v) := by
    calc x₀ + (a • s₁ + b • s₂) • v
        = (a + b) • x₀ + (a * s₁ + b * s₂) • v := by rw [hab, one_smul]; rfl
      _ = a • (x₀ + s₁ • v) + b • (x₀ + s₂ • v) := by module
  dsimp only
  rw [hpt]
  exact hf.2 (mem_univ _) (mem_univ _) ha hb hab

/-- **Mazur's generic Gâteaux differentiability theorem**: on a separable real Banach space, every
continuous convex function is Gâteaux differentiable on a dense `Gδ` subset. -/
theorem exists_isGδ_dense_gateauxDifferentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    ∃ S : Set E, IsGδ S ∧ Dense S ∧ S ⊆ {x : E | GateauxDifferentiableAt ℝ f x} := by
  obtain ⟨v, hv_dense⟩ := TopologicalSpace.exists_dense_seq E
  let U : ℕ × ℕ → Set E := fun p ↦ {x : E | ∃ t : ℝ, 0 < t ∧
    (f (x + t • v p.1) + f (x - t • v p.1) - 2 * f x) / t < 1 / ((p.2 : ℝ) + 1)}
  have hU_open : ∀ p : ℕ × ℕ, IsOpen (U p) := fun p ↦ by
    have heq : U p = ⋃ (t : {t : ℝ // 0 < t}),
        {x : E | (f (x + t.val • v p.1) + f (x - t.val • v p.1) - 2 * f x) / t.val <
          1 / ((p.2 : ℝ) + 1)} := by
      ext x
      simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [heq]
    refine isOpen_iUnion fun t ↦ isOpen_lt ?_ continuous_const
    exact (((hcont.comp (continuous_id.add continuous_const)).add
      (hcont.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul hcont)).div_const t.val
  have hU_dense : ∀ p : ℕ × ℕ, Dense (U p) := fun p ↦ by
    rw [Metric.dense_iff]
    intro x₀ r hr
    let δ : ℝ := r / (‖v p.1‖ + 1)
    have hδ : 0 < δ := div_pos hr (by positivity)
    let g : ℝ → ℝ := fun s ↦ f (x₀ + s • v p.1)
    obtain ⟨s, hs_ball, hs_diff⟩ :=
      exists_differentiableAt_real_ball (convexOn_line hf x₀ (v p.1)) hδ
    let y : E := x₀ + s • v p.1
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hynorm : y - x₀ = s • v p.1 := by dsimp [y]; abel
      rw [hynorm, norm_smul, Real.norm_eq_abs]
      have hs_abs : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
      have h1 : |s| * ‖v p.1‖ ≤ |s| * (‖v p.1‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
      have h2 : |s| * (‖v p.1‖ + 1) < r :=
        (lt_div_iff₀ (by positivity : 0 < ‖v p.1‖ + 1)).mp hs_abs
      linarith
    have hd : HasDerivAt g (deriv g s) s := hs_diff.hasDerivAt
    have hlim_pos : Tendsto (fun t : ℝ ↦ (f (y + t • v p.1) - f y) / t) (𝓝[>] 0)
        (𝓝 (deriv g s)) := by
      refine hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only [g, y]
      rw [smul_eq_mul, inv_mul_eq_div, add_assoc, ← add_smul]
    have hlim_neg : Tendsto (fun t : ℝ ↦ (f (y - t • v p.1) - f y) / t) (𝓝[>] 0)
        (𝓝 (-deriv g s)) := by
      have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.2
          ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
           by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using neg_lt_zero.2 ht⟩
      refine (hd.tendsto_slope_zero_left.comp hneg).neg.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_apply, g, y]
      rw [← sub_eq_add_neg s t, sub_smul, ← add_sub_assoc, smul_eq_mul, inv_neg, neg_mul,
        neg_neg, inv_mul_eq_div]
    have hlim_symm : Tendsto (fun t : ℝ ↦ (f (y + t • v p.1) + f (y - t • v p.1) - 2 * f y) / t)
        (𝓝[>] 0) (𝓝 0) := by
      have hsum := hlim_pos.add hlim_neg
      rw [add_neg_cancel] at hsum
      refine hsum.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only; ring
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < t ∧ (f (y + t • v p.1) + f (y - t • v p.1) - 2 * f y) / t < 1 / ((p.2 : ℝ) + 1) :=
      Filter.inter_mem self_mem_nhdsWithin (hlim_symm.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨t, ht_pos, ht_lt⟩ := hev.exists
    exact ⟨y, hy_ball, ⟨t, ht_pos, ht_lt⟩⟩
  let S : Set E := ⋂ p : ℕ × ℕ, U p
  refine ⟨S, IsGδ.iInter_of_isOpen hU_open, dense_iInter_of_isOpen hU_open hU_dense, fun x hx ↦ ?_⟩
  have hdir_eq_v : ∀ n : ℕ,
      TauCeti.leftDirDerivOn f Set.univ x (v n) =
        TauCeti.rightDirDerivOn f Set.univ x (v n) := by
    intro n
    refine le_antisymm
      (TauCeti.leftDirDerivOn_le_rightDirDerivOn hf ⟨1, zero_lt_one, mem_univ _⟩
        ⟨1, zero_lt_one, mem_univ _⟩) ?_
    rw [← sub_nonpos]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ht_pos, ht_lt⟩ := (Set.mem_iInter.mp hx) (n, m)
    have hr := TauCeti.rightDirDerivOn_le_secant (S := Set.univ) (x := x) hf (u := v n)
      ⟨1, zero_lt_one, mem_univ _⟩ ht_pos (mem_univ _)
    have hl := TauCeti.secant_le_leftDirDerivOn (S := Set.univ) (x := x) hf (u := v n)
      ⟨1, zero_lt_one, mem_univ _⟩ ht_pos (mem_univ _)
    have hcomb :
        TauCeti.rightDirDerivOn f Set.univ x (v n) -
          TauCeti.leftDirDerivOn f Set.univ x (v n) ≤
        (f (x + t • v n) + f (x - t • v n) - 2 * f x) / t := by
      have h1 : (f (x + t • v n) - f x) / t - (f x - f (x - t • v n)) / t =
          (f (x + t • v n) + f (x - t • v n) - 2 * f x) / t := by ring
      linarith
    linarith [hcomb.trans_lt ht_lt, hm]
  have hleft_cont : Continuous (TauCeti.leftDirDerivOn f Set.univ x) :=
    TauCeti.continuous_leftDirDerivOn (S := Set.univ) hf (by simp) hcont.continuousAt
  have hright_cont : Continuous (TauCeti.rightDirDerivOn f Set.univ x) :=
    TauCeti.continuous_rightDirDerivOn (S := Set.univ) hf (by simp) hcont.continuousAt
  have hdir_eq : TauCeti.leftDirDerivOn f Set.univ x = TauCeti.rightDirDerivOn f Set.univ x :=
    hv_dense.equalizer hleft_cont hright_cont (funext hdir_eq_v)
  have hrad : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ (Set.univ : Set E) :=
    fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩
  let ℓ : StrongDual ℝ E :=
    { toFun := TauCeti.rightDirDerivOn f Set.univ x
      map_add' := fun u w ↦ by
        have hle := TauCeti.rightDirDerivOn_add_le hf hrad u w
        have hge := TauCeti.leftDirDerivOn_add_ge hf hrad u w
        have h1 := congrFun hdir_eq u
        have h2 := congrFun hdir_eq w
        have h12 := congrFun hdir_eq (u + w)
        linarith
      map_smul' := fun c u ↦ by
        rcases le_total 0 c with hc | hc
        · exact TauCeti.rightDirDerivOn_smul_of_nonneg f (mem_univ x) u hc
        · have hneg : c • u = (-c) • (-u) := by rw [smul_neg, neg_smul, neg_neg]
          have hpos : 0 ≤ -c := neg_nonneg.mpr hc
          have hdu := congrFun hdir_eq u
          have hrev : TauCeti.rightDirDerivOn f Set.univ x (-u) =
              -TauCeti.rightDirDerivOn f Set.univ x u := by
            rw [← hdu, TauCeti.leftDirDerivOn_eq_neg_rightDirDerivOn_neg, neg_neg]
          rw [hneg, TauCeti.rightDirDerivOn_smul_of_nonneg f (mem_univ x) (-u) hpos, hrev]
          simp only [RingHom.id_apply, smul_eq_mul]
          ring
      cont := hright_cont }
  refine ⟨ℓ, hasGateauxDerivAt_iff.mpr fun u ↦ ?_⟩
  have hl_eq : TauCeti.leftDirDerivOn f Set.univ x u = ℓ u := congrFun hdir_eq u
  exact TauCeti.hasLineDerivAt_of_leftDirDerivOn_eq_rightDirDerivOn (S := Set.univ) hf
    (by simp) hl_eq rfl

/-- At a continuity point of a convex function `f : E → ℝ` on a real topological vector space,
Gâteaux differentiability at `x` is equivalent to uniqueness of the continuous linear subgradient
at `x`. -/
theorem gateauxDifferentiableAt_iff_existsUnique_subdifferential {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : E} (hcont : ContinuousAt f x) :
    GateauxDifferentiableAt ℝ f x ↔
      ∃! ℓ : StrongDual ℝ E,
        ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x := by
  constructor
  · rintro ⟨ℓ₀, hℓ₀⟩
    have hsing : TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x =
        {ℓ₀} :=
      ((TauCeti.subdifferential_coe_eq_singleton_tfae hf hcont ℓ₀).out 1 3).mpr
        (hasGateauxDerivAt_iff.mp hℓ₀)
    exact ⟨ℓ₀, by simp [hsing], fun ℓ hℓ ↦ by simpa [hsing] using hℓ⟩
  · rintro ⟨ℓ₀, hℓ₀, huniq⟩
    have hsing : TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x =
        {ℓ₀} := by
      ext ℓ
      exact ⟨fun h ↦ huniq ℓ h, fun h ↦ (mem_singleton_iff.mp h) ▸ hℓ₀⟩
    exact ⟨ℓ₀, hasGateauxDerivAt_iff.mpr
      (((TauCeti.subdifferential_coe_eq_singleton_tfae hf hcont ℓ₀).out 1 3).mp hsing)⟩

/-- Corollary of Mazur's theorem: on a separable real Banach space, every continuous convex
function admits a dense `Gδ` set on which its subdifferential is a singleton. -/
theorem exists_isGδ_dense_unique_subdifferential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    ∃ S : Set E, IsGδ S ∧ Dense S ∧ ∀ x ∈ S, ∃! ℓ : StrongDual ℝ E,
      ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x := by
  obtain ⟨S, hS_gd, hS_dense, hS_sub⟩ := hf.exists_isGδ_dense_gateauxDifferentiableAt hcont
  refine ⟨S, hS_gd, hS_dense, fun x hx ↦ ?_⟩
  exact (hf.gateauxDifferentiableAt_iff_existsUnique_subdifferential hcont.continuousAt).mp
    (hS_sub hx)

end Mazur

/-! ### Asplund's generic Fréchet differentiability theorem -/

section Asplund

/-- A convex function `f : E → ℝ` continuous at `x` has nonempty subdifferential at `x`. -/
theorem nonempty_subdifferential_coe {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E} (hcont : ContinuousAt f x) :
    (TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x).Nonempty := by
  classical
  simpa using TauCeti.nonempty_subdifferential_ite (S := Set.univ) hf
    (by simp : x ∈ interior (Set.univ : Set E)) hcont

private lemma differentiableAt_of_subdifferential_osc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    {x : E}
    (hosc : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ y₁ ∈ Metric.ball x δ, ∀ y₂ ∈ Metric.ball x δ,
        ∀ ℓ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) y₁,
        ∀ ℓ₂ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) y₂,
          ‖ℓ₁ - ℓ₂‖ ≤ 1 / ((m : ℝ) + 1)) :
    DifferentiableAt ℝ f x := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hf.nonempty_subdifferential_coe hcont.continuousAt
  refine ⟨ℓ₀, hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ, hball⟩ := hosc m
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨ℓ, hℓ⟩ := hf.nonempty_subdifferential_coe (hcont.continuousAt (x := y))
  have hlo : f x + ℓ₀ (y - x) ≤ f y := by
    simpa using (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip f).mp hℓ₀ y
  have hhi : f y + ℓ (x - y) ≤ f x := by
    simpa using (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip f).mp hℓ x
  have hhi' : f y - f x ≤ ℓ (y - x) := by
    have hneg : ℓ (x - y) = -ℓ (y - x) := by rw [← neg_sub y x, map_neg]
    linarith
  have hnonneg : 0 ≤ f y - f x - ℓ₀ (y - x) := by linarith
  have hsub : f y - f x - ℓ₀ (y - x) ≤ (ℓ - ℓ₀) (y - x) := by
    rw [sub_apply]; linarith
  have hnorm_diff : ‖ℓ - ℓ₀‖ ≤ ε :=
    (hball y hy x (Metric.mem_ball_self hδ) ℓ hℓ ℓ₀ hℓ₀).trans hm.le
  have hbound : (ℓ - ℓ₀) (y - x) ≤ ε * ‖y - x‖ :=
    (le_abs_self _).trans <| (Real.norm_eq_abs _ ▸ (ℓ - ℓ₀).le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _))
  rw [Real.norm_of_nonneg hnonneg]
  exact hsub.trans hbound

private lemma lowerSemicontinuous_ite_neg {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} (hcont : Continuous f) {s : Set E} [DecidablePred (· ∈ s)] (hs : IsClosed s) :
    LowerSemicontinuous (fun y : E ↦ if y ∈ s then ((-f y : ℝ) : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  cases a with
  | bot =>
    have heq : (fun y : E ↦
        if y ∈ s then ((-f y : ℝ) : EReal) else ⊤) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> simp
    rw [heq]; exact isClosed_empty
  | top =>
    have heq : (fun y : E ↦
        if y ∈ s then ((-f y : ℝ) : EReal) else ⊤) ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext y; simp
    rw [heq]; exact isClosed_univ
  | coe c =>
    have heq : (fun y : E ↦
        if y ∈ s then ((-f y : ℝ) : EReal) else ⊤) ⁻¹' Set.Iic (c : EReal) =
        s ∩ {y : E | -f y ≤ c} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hy : y ∈ s
      · split_ifs
        rw [EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
      · split_ifs
        simp [hy]
    rw [heq]
    exact hs.inter (isClosed_le hcont.neg continuous_const)

private lemma opNorm_subdifferential_le_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E} {r' : ℝ} {K : ℝ≥0}
    (hlip : LipschitzOnWith K f (Metric.closedBall x₀ r')) {y : E} (hy : y ∈ Metric.ball x₀ r')
    {ℓ : StrongDual ℝ E}
    (hℓ : ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) y) :
    ‖ℓ‖ ≤ K := by
  have hs : 0 < r' - dist y x₀ := sub_pos.mpr (Metric.mem_ball.mp hy)
  refine ContinuousLinearMap.opNorm_le_bound ℓ K.coe_nonneg fun v ↦ ?_
  have hone_side : ∀ u : E, ℓ u ≤ (K : ℝ) * ‖u‖ := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let t : ℝ := ((r' - dist y x₀) / 2) / ‖u‖
      have ht_pos : 0 < t := div_pos (half_pos hs) hu_pos
      have hyt_ball : y + t • u ∈ Metric.closedBall x₀ r' := by
        rw [Metric.mem_closedBall]
        have htri : dist (y + t • u) x₀ ≤ dist (y + t • u) y + dist y x₀ :=
          dist_triangle _ _ _
        have hstep : dist (y + t • u) y = (r' - dist y x₀) / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
          dsimp [t]; field_simp [hu_pos.ne']
        linarith
      have hy_ball : y ∈ Metric.closedBall x₀ r' := Metric.ball_subset_closedBall hy
      have hsub := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip f).mp hℓ
        (y + t • u)
      simp only [add_sub_cancel_left, map_smul, LinearMap.smul_apply, LinearMap.flip_apply,
        topDualPairing_apply, smul_eq_mul] at hsub
      have hdiff : f (y + t • u) - f y ≤ (K : ℝ) * (t * ‖u‖) := by
        have h1 : dist (f (y + t • u)) (f y) ≤ (K : ℝ) * dist (y + t • u) y :=
          hlip.dist_le_mul (y + t • u) hyt_ball y hy_ball
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at h1
        exact (le_abs_self _).trans h1
      have hmul : t * ℓ u ≤ t * ((K : ℝ) * ‖u‖) := by linarith
      exact le_of_mul_le_mul_left hmul ht_pos
  rw [Real.norm_eq_abs, abs_le]
  have hneg : -ℓ v = ℓ (-v) := (map_neg ℓ v).symm
  refine ⟨?_, hone_side v⟩
  have h1 := hone_side (-v)
  rw [norm_neg, ← hneg] at h1
  linarith

/-- **Asplund's generic Fréchet differentiability theorem**: on a real Banach space whose strong
dual is separable, every continuous convex function is Fréchet differentiable on a dense `Gδ`
subset. -/
theorem exists_isGδ_dense_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    ∃ S : Set E, IsGδ S ∧ Dense S ∧ S ⊆ {x : E | DifferentiableAt ℝ f x} := by
  let W : ℕ → Set E := fun m ↦ {x : E | ∃ δ : ℝ, 0 < δ ∧
    ∀ y₁ ∈ Metric.ball x δ, ∀ y₂ ∈ Metric.ball x δ,
      ∀ ℓ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) y₁,
      ∀ ℓ₂ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) y₂,
        ‖ℓ₁ - ℓ₂‖ ≤ 1 / ((m : ℝ) + 1)}
  have hW_open : ∀ m : ℕ, IsOpen (W m) := fun m ↦ by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := hx
    refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
    have hδ' : 0 < δ - dist x' x := sub_pos.mpr (Metric.mem_ball.mp hx')
    refine ⟨δ - dist x' x, hδ', fun y₁ hy₁ y₂ hy₂ ↦ hball y₁ ?_ y₂ ?_⟩
    · exact Metric.mem_ball.mpr ((dist_triangle y₁ x' x).trans_lt (by
        have := Metric.mem_ball.mp hy₁; linarith))
    · exact Metric.mem_ball.mpr ((dist_triangle y₂ x' x).trans_lt (by
        have := Metric.mem_ball.mp hy₂; linarith))
  have hW_dense : ∀ m : ℕ, Dense (W m) := fun m ↦ by
    rw [Metric.dense_iff]
    intro x₀ r hr
    classical
    obtain ⟨r₁, hr₁, K, hlip⟩ := hf.exists_lipschitzOnWith_closedBall_of_continuous hcont x₀
    let r' : ℝ := min (r / 2) r₁
    have hr' : 0 < r' := lt_min (half_pos hr) hr₁
    have hlip' : LipschitzOnWith K f (Metric.closedBall x₀ r') :=
      hlip.mono (Metric.closedBall_subset_closedBall (min_le_right _ _))
    let Φ : E → EReal :=
      fun y ↦ if y ∈ Metric.closedBall x₀ r' then ((-f y : ℝ) : EReal) else ⊤
    have hΦ_lsc : LowerSemicontinuous Φ :=
      lowerSemicontinuous_ite_neg hcont Metric.isClosed_closedBall
    have hdist_fx : ∀ y ∈ Metric.closedBall x₀ r', |f y - f x₀| ≤ (K : ℝ) * r' := fun y hy ↦ by
      have h1 : dist (f y) (f x₀) ≤ (K : ℝ) * dist y x₀ :=
        hlip'.dist_le_mul y hy x₀ (Metric.mem_closedBall_self hr'.le)
      rw [Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) K.coe_nonneg)
    have hΦ_bdd : ∃ m₀ : ℝ, ∀ y : E, (m₀ : EReal) ≤ Φ y := by
      refine ⟨-(f x₀ + (K : ℝ) * r'), fun y ↦ ?_⟩
      dsimp only [Φ]
      split_ifs with hy
      · rw [EReal.coe_le_coe_iff]
        linarith [(abs_le.mp (hdist_fx y hy)).2]
      · exact le_top
    let ε : ℝ := (K : ℝ) * r' + 1
    have hε : 0 < ε := by positivity
    have hx₀_top : Φ x₀ ≠ ⊤ := by
      dsimp only [Φ]
      split_ifs with hx₀
      · exact EReal.coe_ne_top _
      · exact absurd (Metric.mem_closedBall_self hr'.le) hx₀
    have hΦ_min : ∀ y : E, Φ x₀ ≤ Φ y + (ε : EReal) := fun y ↦ by
      dsimp only [Φ]
      split_ifs with hx₀ hy
      · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [(abs_le.mp (hdist_fx y hy)).2]
      · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      · exact absurd (Metric.mem_closedBall_self hr'.le) hx₀
      · exact absurd (Metric.mem_closedBall_self hr'.le) hx₀
    obtain ⟨N, c₁, c₂, hc₁, hc₂, hN_equiv, hN_zero, hN_smul, hN_add, _, hN_sq_diff⟩ :=
      VariationalAnalysis.exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual (Y := E)
    have hN_neg : ∀ y : E, N (-y) = N y := fun y ↦ by
      rw [show -y = (-1 : ℝ) • y by simp, hN_smul, abs_neg, abs_one, one_mul]
    let lam : ℝ := c₁ * r' / 2
    have hlam : 0 < lam := by positivity
    obtain ⟨yBar, ψ, g, hyBar_N, _, _, hyBar_min, hψ_deriv, _⟩ :=
      VariationalAnalysis.exists_borwein_preiss_min hc₁ hc₂ hN_equiv hN_zero hN_neg hN_add
        hN_sq_diff hΦ_lsc hΦ_bdd hε hlam hx₀_top hΦ_min
    have hyBar_dist : ‖yBar - x₀‖ ≤ r' / 2 := by
      have h1 : c₁ * ‖yBar - x₀‖ ≤ c₁ * (r' / 2) := (hN_equiv (yBar - x₀)).1.trans (by
        simpa [lam, mul_div_assoc] using hyBar_N)
      exact le_of_mul_le_mul_left h1 hc₁
    have hyBar_ball : yBar ∈ Metric.ball x₀ r' := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hyBar_r : yBar ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : r' ≤ r / 2 := min_le_left _ _
      linarith
    have hmin_real : ∀ y ∈ Metric.closedBall x₀ r', f y - f yBar ≤ ψ y - ψ yBar := fun y hy ↦ by
      have hle := hyBar_min y
      have hyBar_c : yBar ∈ Metric.closedBall x₀ r' := Metric.ball_subset_closedBall hyBar_ball
      dsimp only [Φ] at hle
      split_ifs at hle
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      linarith
    let η : ℝ := 1 / (8 * ((m : ℝ) + 1))
    have hη : 0 < η := by positivity
    obtain ⟨ρ₁, hρ₁, hψ_o⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hasFDerivAt_iff_isLittleO.mp hψ_deriv).bound hη)
    let ρ : ℝ := min (ρ₁ / 2) (r' / 2)
    have hρ : 0 < ρ := lt_min (half_pos hρ₁) (half_pos hr')
    have hf_upper : ∀ w : E, ‖w‖ ≤ ρ → f (yBar + w) - f yBar ≤ g w + η * ρ := fun w hw ↦ by
      have hyw_ρ₁ : yBar + w ∈ Metric.ball yBar ρ₁ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₁))
      have hyw_r' : yBar + w ∈ Metric.closedBall x₀ r' := by
        rw [Metric.mem_closedBall]
        have htri : dist (yBar + w) x₀ ≤ dist (yBar + w) yBar + dist yBar x₀ :=
          dist_triangle _ _ _
        have hdw : dist (yBar + w) yBar ≤ r' / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hw.trans (min_le_right _ _)
        have hdy : dist yBar x₀ ≤ r' / 2 := by simpa [dist_eq_norm] using hyBar_dist
        linarith
      have hψ_bd := hψ_o (yBar + w) hyw_ρ₁
      rw [add_sub_cancel_left, Real.norm_eq_abs] at hψ_bd
      have hψ_le := (le_abs_self _).trans hψ_bd
      have hf_le := hmin_real (yBar + w) hyw_r'
      have hηw : η * ‖w‖ ≤ η * ρ := mul_le_mul_of_nonneg_left hw hη.le
      linarith
    let δ : ℝ := min (r' / 2) (ρ * η / (2 * ((K : ℝ) + 1)))
    have hδ : 0 < δ := lt_min (half_pos hr') (by positivity)
    have hclose_g : ∀ y₁ ∈ Metric.ball yBar δ,
        ∀ ℓ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) y₁,
        ‖ℓ₁ - g‖ ≤ 2 * η := fun y₁ hy₁ ↦ fun ℓ₁ hℓ₁ ↦ by
      have hy₁_ball : y₁ ∈ Metric.ball x₀ r' := by
        rw [Metric.mem_ball]
        have htri : dist y₁ x₀ ≤ dist y₁ yBar + dist yBar x₀ := dist_triangle _ _ _
        have h1 : dist y₁ yBar < δ := Metric.mem_ball.mp hy₁
        have h2 : δ ≤ r' / 2 := min_le_left _ _
        have h3 : dist yBar x₀ ≤ r' / 2 := by simpa [dist_eq_norm] using hyBar_dist
        linarith
      have hℓ₁_norm : ‖ℓ₁‖ ≤ K := opNorm_subdifferential_le_of_lipschitzOn hlip' hy₁_ball hℓ₁
      have h_dist_y₁ : ‖yBar - y₁‖ < δ := by
        rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hy₁
      have hf_diff_y₁ : f yBar - f y₁ ≤ (K : ℝ) * δ := by
        have h1 : dist (f yBar) (f y₁) ≤ (K : ℝ) * dist yBar y₁ :=
          hlip'.dist_le_mul yBar (Metric.ball_subset_closedBall hyBar_ball) y₁
            (Metric.ball_subset_closedBall hy₁_ball)
        rw [Real.dist_eq, dist_eq_norm] at h1
        exact (le_abs_self _).trans
          (h1.trans (mul_le_mul_of_nonneg_left h_dist_y₁.le K.coe_nonneg))
      have hℓ_diff_y₁ : -ℓ₁ (yBar - y₁) ≤ (K : ℝ) * δ := by
        have h1 := (Real.norm_eq_abs _ ▸ ℓ₁.le_opNorm (yBar - y₁)).trans
          (mul_le_mul hℓ₁_norm h_dist_y₁.le (norm_nonneg _) K.coe_nonneg)
        exact (neg_le_abs _).trans h1
      have hδ_bound : 2 * ((K : ℝ) + 1) * δ ≤ ρ * η := by
        have h1 : δ ≤ ρ * η / (2 * ((K : ℝ) + 1)) := min_le_right _ _
        exact (le_div_iff₀' (by positivity : 0 < 2 * ((K : ℝ) + 1))).mp h1
      have htest : ∀ w : E, ‖w‖ = ρ → (ℓ₁ - g) w ≤ 2 * η * ρ := fun w hw ↦ by
        have hsub := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip f).mp hℓ₁
          (yBar + w)
        simp only [topDualPairing_apply, LinearMap.flip_apply] at hsub
        have hlin : ℓ₁ (yBar + w - y₁) = ℓ₁ w + ℓ₁ (yBar - y₁) := by
          rw [show yBar + w - y₁ = w + (yBar - y₁) by abel, map_add]
        rw [hlin] at hsub
        have hup := hf_upper w hw.le
        rw [sub_apply]
        nlinarith
      refine ContinuousLinearMap.opNorm_le_bound (ℓ₁ - g) (by positivity) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let c : ℝ := ρ / ‖v‖
        have hc_pos : 0 < c := div_pos hρ hv_pos
        let w : E := c • v
        have hw_norm : ‖w‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
          dsimp [c]; field_simp [hv_pos.ne']
        have hpos_v : (ℓ₁ - g) v ≤ 2 * η * ‖v‖ := by
          have h1 := htest w hw_norm
          rw [map_smul, smul_eq_mul] at h1
          have hmul : c * (ℓ₁ - g) v ≤ c * (2 * η * ‖v‖) := by
            have heq : c * (2 * η * ‖v‖) = 2 * η * ρ := by
              dsimp [c]; field_simp [hv_pos.ne']
            linarith
          exact le_of_mul_le_mul_left hmul hc_pos
        have hneg_v : -((ℓ₁ - g) v) ≤ 2 * η * ‖v‖ := by
          have hw_neg : ‖-w‖ = ρ := by rw [norm_neg, hw_norm]
          have h1 := htest (-w) hw_neg
          rw [map_neg, map_smul, smul_eq_mul] at h1
          have hmul : c * (-((ℓ₁ - g) v)) ≤ c * (2 * η * ‖v‖) := by
            have heq : c * (2 * η * ‖v‖) = 2 * η * ρ := by
              dsimp [c]; field_simp [hv_pos.ne']
            linarith
          exact le_of_mul_le_mul_left hmul hc_pos
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, hpos_v⟩
    refine ⟨yBar, hyBar_r, ⟨δ, hδ, fun y₁ hy₁ y₂ hy₂ ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_⟩⟩
    have h1 := hclose_g y₁ hy₁ ℓ₁ hℓ₁
    have h2 := hclose_g y₂ hy₂ ℓ₂ hℓ₂
    have htri : ‖ℓ₁ - ℓ₂‖ ≤ ‖ℓ₁ - g‖ + ‖ℓ₂ - g‖ := by
      rw [show ℓ₁ - ℓ₂ = (ℓ₁ - g) - (ℓ₂ - g) by abel]
      exact norm_sub_le _ _
    have h4η : 4 * η ≤ 1 / ((m : ℝ) + 1) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc 4 * η = (1 / 2) * (1 / ((m : ℝ) + 1)) := by dsimp [η]; field_simp; norm_num
        _ ≤ 1 * (1 / ((m : ℝ) + 1)) := by gcongr; norm_num
        _ = 1 / ((m : ℝ) + 1) := one_mul _
    linarith
  let S : Set E := ⋂ m : ℕ, W m
  refine ⟨S, IsGδ.iInter_of_isOpen hW_open, dense_iInter_of_isOpen hW_open hW_dense, fun x hx ↦ ?_⟩
  exact differentiableAt_of_subdifferential_osc hf hcont (Set.mem_iInter.mp hx)

/-- **Asplund's generic Fréchet differentiability theorem** under a single local upper bound: if a
convex function on a real Banach space with separable strong dual is bounded above on some nonempty
open ball, it is Fréchet differentiable on a dense `Gδ` subset. -/
theorem exists_isGδ_dense_differentiableAt_of_bddAbove {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : E} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ y ∈ Metric.ball x₀ r, f y ≤ M) :
    ∃ S : Set E, IsGδ S ∧ Dense S ∧ S ⊆ {x : E | DifferentiableAt ℝ f x} :=
  hf.exists_isGδ_dense_differentiableAt (hf.continuous_of_exists_bddAbove hr hM)

end Asplund

/-! ### Concrete witnesses and non-differentiability separation -/

section Witnesses

private lemma convexOn_abs_univ : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩

/-- Witness on `ℝ`: `abs : ℝ → ℝ` is convex and Lipschitz on `Metric.ball 0 1` by local upper
boundedness on `Metric.ball 0 4`, admits a dense `Gδ` set of Fréchet differentiability points,
and fails to be differentiable at `0`. -/
theorem exists_isGδ_dense_differentiableAt_abs_and_not_zero :
    (∃ S : Set ℝ, IsGδ S ∧ Dense S ∧ S ⊆ {x : ℝ | DifferentiableAt ℝ (abs : ℝ → ℝ) x}) ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨convexOn_abs_univ.exists_isGδ_dense_differentiableAt continuous_abs,
    not_differentiableAt_abs_zero⟩

/-- Quantitative local-Lipschitz witness on `ℝ`: `abs` is bounded above by `4` on `Metric.ball 0 4`,
so `ConvexOn.locallyLipschitz_of_bddAbove` yields a Lipschitz constant on `Metric.ball 0 1`. -/
theorem exists_lipschitzOnWith_abs_ball :
    ∃ K : ℝ≥0, LipschitzOnWith K (abs : ℝ → ℝ) (Metric.ball (0 : ℝ) 1) := by
  have hbd : ∀ y ∈ Metric.ball (0 : ℝ) 4, |y| ≤ 4 := fun y hy ↦ by
    simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
  simpa using convexOn_abs_univ.locallyLipschitz_of_bddAbove (by norm_num : (0 : ℝ) < 4) hbd

/-- Witness on `EuclideanSpace ℝ (Fin 2)`: the Euclidean norm admits a dense `Gδ` set of Fréchet
differentiability points via Asplund's theorem, is differentiable at every nonzero vector, and
fails to be differentiable at `0`. -/
theorem exists_isGδ_dense_differentiableAt_norm_fin2_and_not_zero :
    (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsGδ S ∧ Dense S ∧
        S ⊆ {x : EuclideanSpace ℝ (Fin 2) |
          DifferentiableAt ℝ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x}) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
        DifferentiableAt ℝ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
      ¬ DifferentiableAt ℝ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) 0 := by
  refine ⟨convexOn_univ_norm.exists_isGδ_dense_differentiableAt continuous_norm,
    fun x hx ↦ differentiableAt_id.norm ℝ hx, not_differentiableAt_norm_zero _⟩

/-- Witness on `EuclideanSpace ℝ (Fin 2)` separating Mazur's generic singleton-subdifferential
locus from the multi-valued subdifferential at the origin. -/
theorem exists_isGδ_dense_unique_subdifferential_norm_fin2_and_nonsingleton_zero :
    (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsGδ S ∧ Dense S ∧ ∀ x ∈ S,
        ∃! ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
          ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
            (fun z ↦ (‖z‖ : EReal)) x) ∧
      ∃ ℓ₁ ℓ₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
        ℓ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
          (fun z ↦ (‖z‖ : EReal)) 0 ∧
        ℓ₂ ∈ TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
          (fun z ↦ (‖z‖ : EReal)) 0 ∧
        ℓ₁ ≠ ℓ₂ := by
  obtain ⟨_, ℓ₁, ℓ₂, _, _, hℓ₁, hℓ₂, _, _, hne, _⟩ :=
    TauCeti.exists_norm_leftDirDeriv_lt_rightDirDeriv_and_nonsingleton_subdifferential
      (F := EuclideanSpace ℝ (Fin 2))
  exact ⟨convexOn_univ_norm.exists_isGδ_dense_unique_subdifferential continuous_norm,
    ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, hne⟩⟩

end Witnesses

end ConvexOn
