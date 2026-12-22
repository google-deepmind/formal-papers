/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import PaperLib.Optimization.VariationalAnalysis.AsplundSumRule
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Hilbert-Space Mordukhovich Subdifferentials and Norm-Weak Graph Closedness

Primal Fréchet and sequential Mordukhovich subdifferentials and normal cones on real inner product
and Hilbert spaces, Riesz equivalence with weak-* analytic $\varepsilon$-subgradients, first-order
calculus, Lipschitz nonemptiness, and norm-weak sequential graph closedness:

1. **Primal definitions & normal-cone geometry**: `hilbertFrechetSubdiff`,
   `hilbertFrechetSubdiffReal`, `hilbertMordukhovichSubdiff`, `hilbertMordukhovichSubdiffReal`,
   `hilbertFrechetNormalCone`, `hilbertMordukhovichNormalCone`, indicator identity, and convex
   normal-cone agreement with `convexNormalCone`.
2. **Riesz equivalence**: `mem_hilbertMordukhovichSubdiff_iff_toDual` via smooth square-root
   regularization and the Borwein–Preiss variational principle, plus real and normal-cone forms.
3. **Calculus & Lipschitz bounds**: Fréchet and strict-derivative singletons, `C¹` and
   strict-derivative perturbations, proximal and constant-shift rules, `Real.exp` composition,
   Lipschitz norm bounds, and nonemptiness.
4. **Norm-weak closed graph & witnesses**: sequential closedness along norm-convergent points and
   weakly convergent subgradients/normals, plus `[Nontrivial H]` separation and sharpness witnesses.

## Main declarations

- `VariationalAnalysis.hilbertFrechetSubdiff`, `VariationalAnalysis.hilbertFrechetSubdiffReal`,
  `VariationalAnalysis.hilbertMordukhovichSubdiff`,
  `VariationalAnalysis.hilbertMordukhovichSubdiffReal`,
  `VariationalAnalysis.hilbertFrechetNormalCone`,
  `VariationalAnalysis.hilbertMordukhovichNormalCone`.
- `VariationalAnalysis.hilbertMordukhovichSubdiff_charIndicator_eq_hilbertMordukhovichNormalCone`,
  `VariationalAnalysis.hilbertMordukhovichNormalCone_eq_hilbertFrechetNormalCone_of_convex`,
  `VariationalAnalysis.hilbertMordukhovichNormalCone_eq_convexNormalCone`.
- `VariationalAnalysis.mem_hilbertMordukhovichSubdiff_iff_toDual`,
  `VariationalAnalysis.mem_hilbertMordukhovichSubdiffReal_iff_toDual`,
  `VariationalAnalysis.mem_hilbertMordukhovichNormalCone_iff_toDual`,
  `VariationalAnalysis.mem_hilbertMordukhovichNormalCone_iff_toDual_of_isClosed`.
- `VariationalAnalysis.HasFDerivAt.hilbertFrechetSubdiffReal_eq_singleton`,
  `VariationalAnalysis.HasStrictFDerivAt.hilbertMordukhovichSubdiffReal_eq_singleton`,
  `VariationalAnalysis.hilbertMordukhovichSubdiffReal_add_eq_of_hasFDerivAt_nhds`,
  `VariationalAnalysis.hilbertMordukhovichSubdiffReal_add_eq_of_hasStrictFDerivAt`,
  `VariationalAnalysis.hilbertMordukhovichSubdiffReal_add_half_mul_norm_sub_sq`,
  `VariationalAnalysis.hilbertMordukhovichSubdiffReal_exp_comp`,
  `VariationalAnalysis.norm_le_of_mem_hilbertMordukhovichSubdiffReal`,
  `VariationalAnalysis.nonempty_hilbertMordukhovichSubdiffReal_of_lipschitzOnWith`.
- `VariationalAnalysis.mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak`,
  `VariationalAnalysis.mem_hilbertMordukhovichNormalCone_of_tendsto_norm_weak_convex`.

## References

* G. C. Bento, J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, P. R. Silva Filho, *A Refined
  Proximal Algorithm for Nonconvex Multiobjective Optimization in Hilbert Spaces*,
  arXiv:2403.09922 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

section PrivateHelpers

private lemma innerSL_inj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h1 := DFunLike.congr_fun hxy (x - y)
  simp only [innerSL_apply_apply] at h1
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

private lemma toDual_eq_innerSL' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl

private lemma innerSL_toDual_symm' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL', LinearIsometryEquiv.apply_symm_apply]

private lemma tendsto_toWeakSpace_of_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ (φ.continuous.tendsto x).comp hu

private lemma tendsto_toWeakSpace_add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℕ → E} {x y : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E y))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n + v n)) atTop (𝓝 (toWeakSpace ℝ E (x + y))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ by
    simpa only [map_add] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu φ).add
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hv φ)

private lemma tendsto_toWeakSpace_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℕ → ℝ} {c₀ : ℝ} {u : ℕ → E} {x : E} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (c n • u n)) atTop (𝓝 (toWeakSpace ℝ E (c₀ • x))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ by
    simpa only [map_smul, smul_eq_mul] using
      hc.mul (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu φ)

private lemma tendsto_weakDual_iff_forall_eval {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {η : ℕ → StrongDual ℝ X} {ξ : StrongDual ℝ X} :
    Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 (WeakDual.toStrongDual.symm ξ)) ↔
      ∀ z : X, Tendsto (fun n ↦ η n z) atTop (𝓝 (ξ z)) :=
  (Topology.IsInducing.induced _).tendsto_nhds_iff.trans tendsto_pi_nhds

private lemma tendsto_toWeakSpace_iff_weakDual_toDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H} {w : H} :
    Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w)) ↔
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H (v n))) atTop
        (𝓝 (WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H w))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto, tendsto_weakDual_iff_forall_eval]
  refine ⟨fun h z ↦ by simpa [toDual_eq_innerSL', real_inner_comm] using h (innerSL ℝ z),
    fun h φ ↦ ?_⟩
  let z : H := (InnerProductSpace.toDual ℝ H).symm φ
  have hz : ∀ y : H, φ y = (InnerProductSpace.toDual ℝ H y) z := fun y ↦ by
    rw [← innerSL_toDual_symm' φ, toDual_eq_innerSL', innerSL_apply_apply, innerSL_apply_apply]
    exact real_inner_comm y z
  simpa [hz] using h z

private lemma tendsto_of_dist_lt_inv_succ {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / (k + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at hbc ⊢; intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hbc (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 : dist (a k) (b k) < ε / 2 := (hab k).trans_le
    ((by have : K₁ ≤ k := (le_max_left _ _).trans hk; gcongr : (1 : ℝ) / (k + 1) ≤ _).trans hK₁.le)
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add h1 (hK₂ k ((le_max_right _ _).trans hk))).trans_eq (add_halves ε))

private lemma inner_sub_nonpos_of_tendsto_norm_weak {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : ℕ → H} {x w y : H} (hu : Tendsto u atTop (𝓝 x))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w)))
    (hle : ∀ n, ⟪v n, y - u n⟫_ℝ ≤ 0) : ⟪w, y - x⟫_ℝ ≤ 0 := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    hweak.isBounded_range_of_toWeakSpace
  have hvn : ∀ n, ‖v n‖ ≤ C := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (mem_range_self n)
  have h1 : Tendsto (fun n ↦ ⟪v n, y - x⟫_ℝ) atTop (𝓝 ⟪w, y - x⟫_ℝ) := by
    have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak (innerSL ℝ (y - x))
    change Tendsto (fun n ↦ ⟪y - x, v n⟫_ℝ) atTop (𝓝 ⟪y - x, w⟫_ℝ) at hev
    rw [real_inner_comm w (y - x)] at hev
    exact hev.congr fun n ↦ real_inner_comm (v n) (y - x)
  have h2 : Tendsto (fun n ↦ ⟪v n, x - u n⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun n ↦ (norm_inner_le_norm (v n) (x - u n)).trans
        (mul_le_mul_of_nonneg_right (hvn n) (norm_nonneg _)))
      (by simpa using (((tendsto_const_nhds (x := x)).sub hu).norm).const_mul C)
  have hlim : Tendsto (fun n ↦ ⟪v n, y - u n⟫_ℝ) atTop (𝓝 ⟪w, y - x⟫_ℝ) := by
    have hsum := h1.add h2; rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by rw [← inner_add_right, sub_add_sub_cancel]
  exact le_of_tendsto' hlim hle

end PrivateHelpers

/-! ### Primal Hilbert-Space Subdifferentials and Normal Cones -/

section PrimalDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Primal Fréchet subdifferential `{v : H | innerSL ℝ v ∈ frechetSubdiff f x}`. -/
def hilbertFrechetSubdiff (f : H → EReal) (x : H) : Set H :=
  {v : H | innerSL ℝ v ∈ frechetSubdiff f x}

theorem hilbertFrechetSubdiff_def (f : H → EReal) (x : H) :
    hilbertFrechetSubdiff f x = {v : H | innerSL ℝ v ∈ frechetSubdiff f x} := rfl

@[simp, grind =] theorem mem_hilbertFrechetSubdiff_iff {f : H → EReal} {x v : H} :
    v ∈ hilbertFrechetSubdiff f x ↔ innerSL ℝ v ∈ frechetSubdiff f x := Iff.rfl

/-- Inner-product neighborhood characterization of `VariationalAnalysis.hilbertFrechetSubdiff`. -/
theorem mem_hilbertFrechetSubdiff_iff_eventually {f : H → EReal} {x v : H} :
    v ∈ hilbertFrechetSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  rw [mem_hilbertFrechetSubdiff_iff, mem_frechetSubdiff_iff]; rfl

/-- Where `f x = ⊥`, `hilbertFrechetSubdiff f x` is empty. -/
theorem hilbertFrechetSubdiff_of_eq_bot {f : H → EReal} {x : H} (hx : f x = ⊥) :
    hilbertFrechetSubdiff f x = ∅ := by
  simp [hilbertFrechetSubdiff_def, frechetSubdiff_of_eq_bot hx]

/-- Where `f x = ⊤`, `hilbertFrechetSubdiff f x` is empty. -/
theorem hilbertFrechetSubdiff_of_eq_top {f : H → EReal} {x : H} (hx : f x = ⊤) :
    hilbertFrechetSubdiff f x = ∅ := by
  simp [hilbertFrechetSubdiff_def, frechetSubdiff_of_eq_top hx]

/-- Primal Fréchet subdifferential of a real-valued function `f : H → ℝ` at `x : H`. -/
def hilbertFrechetSubdiffReal (f : H → ℝ) (x : H) : Set H :=
  hilbertFrechetSubdiff (fun z ↦ (f z : EReal)) x

theorem hilbertFrechetSubdiffReal_def (f : H → ℝ) (x : H) :
    hilbertFrechetSubdiffReal f x = hilbertFrechetSubdiff (fun z ↦ (f z : EReal)) x := rfl

@[simp, grind =] theorem mem_hilbertFrechetSubdiffReal_iff {f : H → ℝ} {x v : H} :
    v ∈ hilbertFrechetSubdiffReal f x ↔ innerSL ℝ v ∈ frechetSubdiff (fun z ↦ (f z : EReal)) x :=
  Iff.rfl

/-- Inner-product neighborhood characterization of `hilbertFrechetSubdiffReal`. -/
theorem mem_hilbertFrechetSubdiffReal_iff_eventually {f : H → ℝ} {x v : H} :
    v ∈ hilbertFrechetSubdiffReal f x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, f x + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ f y := by
  rw [mem_hilbertFrechetSubdiffReal_iff, mem_frechetSubdiff_coe_iff]; rfl

/-- Primal Mordukhovich subdifferential of `f : H → EReal` at `x : H`: weak sequential limits of
primal Fréchet subgradients along `u n → x` with `f (u n) → f x`. -/
def hilbertMordukhovichSubdiff (f : H → EReal) (x : H) : Set H :=
  {w : H | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ (u : ℕ → H) (v : ℕ → H),
    (∀ n, v n ∈ hilbertFrechetSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w))}

theorem hilbertMordukhovichSubdiff_def (f : H → EReal) (x : H) :
    hilbertMordukhovichSubdiff f x =
      {w : H | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ (u : ℕ → H) (v : ℕ → H),
        (∀ n, v n ∈ hilbertFrechetSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
          Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w))} := rfl

@[simp, grind =] theorem mem_hilbertMordukhovichSubdiff_iff {f : H → EReal} {x w : H} :
    w ∈ hilbertMordukhovichSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ (u : ℕ → H) (v : ℕ → H),
        (∀ n, v n ∈ hilbertFrechetSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
          Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w)) := Iff.rfl

/-- Where `f x = ⊥`, `hilbertMordukhovichSubdiff f x` is empty. -/
theorem hilbertMordukhovichSubdiff_of_eq_bot {f : H → EReal} {x : H} (hx : f x = ⊥) :
    hilbertMordukhovichSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hw ↦ hw.1 hx

/-- Where `f x = ⊤`, `hilbertMordukhovichSubdiff f x` is empty. -/
theorem hilbertMordukhovichSubdiff_of_eq_top {f : H → EReal} {x : H} (hx : f x = ⊤) :
    hilbertMordukhovichSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hw ↦ hw.2.1 hx

/-- Primal Mordukhovich subdifferential of a real-valued function `f : H → ℝ` at `x : H`. -/
def hilbertMordukhovichSubdiffReal (f : H → ℝ) (x : H) : Set H :=
  hilbertMordukhovichSubdiff (fun z ↦ (f z : EReal)) x

theorem hilbertMordukhovichSubdiffReal_def (f : H → ℝ) (x : H) :
    hilbertMordukhovichSubdiffReal f x = hilbertMordukhovichSubdiff (fun z ↦ (f z : EReal)) x :=
  rfl

@[simp, grind =] theorem mem_hilbertMordukhovichSubdiffReal_iff {f : H → ℝ} {x w : H} :
    w ∈ hilbertMordukhovichSubdiffReal f x ↔
      ∃ (u : ℕ → H) (v : ℕ → H),
        (∀ n, v n ∈ hilbertFrechetSubdiffReal f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
          Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w)) := by
  rw [hilbertMordukhovichSubdiffReal_def, mem_hilbertMordukhovichSubdiff_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and,
    EReal.tendsto_coe, hilbertFrechetSubdiffReal_def]

/-- Primal Fréchet normal cone `{v : H | innerSL ℝ v ∈ frechetNormalCone S x}`. -/
def hilbertFrechetNormalCone (S : Set H) (x : H) : Set H :=
  {v : H | innerSL ℝ v ∈ frechetNormalCone S x}

theorem hilbertFrechetNormalCone_def (S : Set H) (x : H) :
    hilbertFrechetNormalCone S x = {v : H | innerSL ℝ v ∈ frechetNormalCone S x} := rfl

@[simp, grind =] theorem mem_hilbertFrechetNormalCone_iff {S : Set H} {x v : H} :
    v ∈ hilbertFrechetNormalCone S x ↔ innerSL ℝ v ∈ frechetNormalCone S x := Iff.rfl

/-- Inner-product neighborhood characterization of `hilbertFrechetNormalCone`. -/
theorem mem_hilbertFrechetNormalCone_iff_eventually {S : Set H} {x v : H} :
    v ∈ hilbertFrechetNormalCone S x ↔
      x ∈ S ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ⟪v, y - x⟫_ℝ ≤ ε * ‖y - x‖ := by
  rw [mem_hilbertFrechetNormalCone_iff, mem_frechetNormalCone_iff]; rfl

/-- Outside `S`, `hilbertFrechetNormalCone S x` is empty. -/
theorem hilbertFrechetNormalCone_of_notMem {S : Set H} {x : H} (hx : x ∉ S) :
    hilbertFrechetNormalCone S x = ∅ := by
  simp [hilbertFrechetNormalCone_def, frechetNormalCone_of_notMem hx]

/-- Primal Mordukhovich normal cone to `S : Set H` at `x : H`: weak sequential limits of primal
Fréchet normals along `S ∋ u n → x`. -/
def hilbertMordukhovichNormalCone (S : Set H) (x : H) : Set H :=
  {w : H | x ∈ S ∧ ∃ (u : ℕ → H) (v : ℕ → H),
    (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧
      (∀ n, v n ∈ hilbertFrechetNormalCone S (u n)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w))}

theorem hilbertMordukhovichNormalCone_def (S : Set H) (x : H) :
    hilbertMordukhovichNormalCone S x =
      {w : H | x ∈ S ∧ ∃ (u : ℕ → H) (v : ℕ → H),
        (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧
          (∀ n, v n ∈ hilbertFrechetNormalCone S (u n)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w))} := rfl

@[simp, grind =] theorem mem_hilbertMordukhovichNormalCone_iff {S : Set H} {x w : H} :
    w ∈ hilbertMordukhovichNormalCone S x ↔
      x ∈ S ∧ ∃ (u : ℕ → H) (v : ℕ → H),
        (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧
          (∀ n, v n ∈ hilbertFrechetNormalCone S (u n)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H w)) := Iff.rfl

/-- Outside `S`, `hilbertMordukhovichNormalCone S x` is empty. -/
theorem hilbertMordukhovichNormalCone_of_notMem {S : Set H} {x : H} (hx : x ∉ S) :
    hilbertMordukhovichNormalCone S x = ∅ := eq_empty_of_forall_notMem fun _ hw ↦ hx hw.1

/-! ### Fundamental Inclusions, Cone Scaling, Indicator Identity, and Convex Exactness -/

/-- At every point `x : H`, `hilbertFrechetSubdiff f x` is convex. -/
theorem convex_hilbertFrechetSubdiff (f : H → EReal) (x : H) :
    Convex ℝ (hilbertFrechetSubdiff f x) :=
  (convex_frechetSubdiff f x).linear_preimage (innerSL ℝ).toLinearMap

/-- At every point `x : H`, `hilbertFrechetSubdiff f x` is norm-closed in `H`. -/
theorem isClosed_hilbertFrechetSubdiff (f : H → EReal) (x : H) :
    IsClosed (hilbertFrechetSubdiff f x) :=
  (isClosed_frechetSubdiff f x).preimage (innerSL ℝ).continuous

/-- At every point `x : H`, `hilbertFrechetNormalCone S x` is convex. -/
theorem convex_hilbertFrechetNormalCone (S : Set H) (x : H) :
    Convex ℝ (hilbertFrechetNormalCone S x) :=
  (convex_frechetNormalCone S x).linear_preimage (innerSL ℝ).toLinearMap

/-- At every point `x : H`, `hilbertFrechetNormalCone S x` is norm-closed in `H`. -/
theorem isClosed_hilbertFrechetNormalCone (S : Set H) (x : H) :
    IsClosed (hilbertFrechetNormalCone S x) :=
  (isClosed_frechetNormalCone S x).preimage (innerSL ℝ).continuous

/-- `0 ∈ hilbertFrechetNormalCone S x` if and only if `x ∈ S`. -/
@[grind =] theorem zero_mem_hilbertFrechetNormalCone_iff {S : Set H} {x : H} :
    (0 : H) ∈ hilbertFrechetNormalCone S x ↔ x ∈ S := by
  rw [mem_hilbertFrechetNormalCone_iff, map_zero, zero_mem_frechetNormalCone_iff]

/-- `hilbertFrechetNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_hilbertFrechetNormalCone {S : Set H} {x v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ hilbertFrechetNormalCone S x) : c • v ∈ hilbertFrechetNormalCone S x := by
  rw [mem_hilbertFrechetNormalCone_iff, map_smul]; exact smul_mem_frechetNormalCone hc hv

/-- Every primal Fréchet subgradient belongs to `hilbertMordukhovichSubdiff f x`. -/
theorem hilbertFrechetSubdiff_subset_hilbertMordukhovichSubdiff (f : H → EReal) (x : H) :
    hilbertFrechetSubdiff f x ⊆ hilbertMordukhovichSubdiff f x := fun v hv ↦
  ⟨hv.1, hv.2.1, fun _ ↦ x, fun _ ↦ v, fun _ ↦ hv, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds⟩

/-- Every primal Fréchet subgradient of `f : H → ℝ` belongs to
`hilbertMordukhovichSubdiffReal f x`. -/
theorem hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal (f : H → ℝ) (x : H) :
    hilbertFrechetSubdiffReal f x ⊆ hilbertMordukhovichSubdiffReal f x :=
  hilbertFrechetSubdiff_subset_hilbertMordukhovichSubdiff (fun z ↦ (f z : EReal)) x

/-- Every primal Fréchet normal belongs to `hilbertMordukhovichNormalCone S x`. -/
theorem hilbertFrechetNormalCone_subset_hilbertMordukhovichNormalCone (S : Set H) (x : H) :
    hilbertFrechetNormalCone S x ⊆ hilbertMordukhovichNormalCone S x := fun v hv ↦
  ⟨hv.1, fun _ ↦ x, fun _ ↦ v, fun _ ↦ hv.1, tendsto_const_nhds, fun _ ↦ hv, tendsto_const_nhds⟩

/-- Local Fermat rule for `hilbertFrechetSubdiff` at finite local minimizers. -/
theorem zero_mem_hilbertFrechetSubdiff_of_isLocalMin {f : H → EReal} {x : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hmin : IsLocalMin f x) :
    (0 : H) ∈ hilbertFrechetSubdiff f x := by
  rw [mem_hilbertFrechetSubdiff_iff, map_zero]
  exact zero_mem_frechetSubdiff_of_isLocalMin hbot htop hmin

/-- Local Fermat rule for `hilbertMordukhovichSubdiff` at finite local minimizers. -/
theorem zero_mem_hilbertMordukhovichSubdiff_of_isLocalMin {f : H → EReal} {x : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hmin : IsLocalMin f x) :
    (0 : H) ∈ hilbertMordukhovichSubdiff f x :=
  hilbertFrechetSubdiff_subset_hilbertMordukhovichSubdiff f x
    (zero_mem_hilbertFrechetSubdiff_of_isLocalMin hbot htop hmin)

/-- Local Fermat rule for `hilbertFrechetSubdiffReal` at local minimizers. -/
theorem zero_mem_hilbertFrechetSubdiffReal_of_isLocalMin {f : H → ℝ} {x : H}
    (hmin : IsLocalMin f x) : (0 : H) ∈ hilbertFrechetSubdiffReal f x :=
  zero_mem_hilbertFrechetSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (Filter.Eventually.mono hmin fun _ h ↦ EReal.coe_le_coe_iff.2 h)

/-- Local Fermat rule for `hilbertMordukhovichSubdiffReal` at local minimizers. -/
theorem zero_mem_hilbertMordukhovichSubdiffReal_of_isLocalMin {f : H → ℝ} {x : H}
    (hmin : IsLocalMin f x) : (0 : H) ∈ hilbertMordukhovichSubdiffReal f x :=
  hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal f x
    (zero_mem_hilbertFrechetSubdiffReal_of_isLocalMin hmin)

/-- `0 ∈ hilbertMordukhovichNormalCone S x` if and only if `x ∈ S`. -/
@[grind =] theorem zero_mem_hilbertMordukhovichNormalCone_iff {S : Set H} {x : H} :
    (0 : H) ∈ hilbertMordukhovichNormalCone S x ↔ x ∈ S :=
  ⟨fun h ↦ h.1, fun hx ↦ hilbertFrechetNormalCone_subset_hilbertMordukhovichNormalCone S x
    (zero_mem_hilbertFrechetNormalCone_iff.2 hx)⟩

/-- `hilbertMordukhovichNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_hilbertMordukhovichNormalCone {S : Set H} {x w : H} {c : ℝ} (hc : 0 ≤ c)
    (hw : w ∈ hilbertMordukhovichNormalCone S x) : c • w ∈ hilbertMordukhovichNormalCone S x := by
  rcases hw with ⟨hx, u, v, huS, hu, hv, hweak⟩
  exact ⟨hx, u, fun n ↦ c • v n, huS, hu, fun n ↦ smul_mem_hilbertFrechetNormalCone hc (hv n),
    tendsto_toWeakSpace_smul tendsto_const_nhds hweak⟩

/-- Exact identification of `hilbertFrechetSubdiff (charIndicator S) x` with
`hilbertFrechetNormalCone S x`. -/
theorem hilbertFrechetSubdiff_charIndicator_eq_hilbertFrechetNormalCone (S : Set H) (x : H) :
    hilbertFrechetSubdiff (charIndicator S) x = hilbertFrechetNormalCone S x := by
  ext v; exact mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone

/-- **Indicator normal-cone equality**:
`hilbertMordukhovichSubdiff (charIndicator S) x = hilbertMordukhovichNormalCone S x`. -/
theorem hilbertMordukhovichSubdiff_charIndicator_eq_hilbertMordukhovichNormalCone
    (S : Set H) (x : H) :
    hilbertMordukhovichSubdiff (charIndicator S) x = hilbertMordukhovichNormalCone S x := by
  by_cases hx : x ∈ S
  · ext w; rw [mem_hilbertMordukhovichSubdiff_iff, mem_hilbertMordukhovichNormalCone_iff]
    simp only [charIndicator_of_mem hx, hx, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
      EReal.zero_ne_top, true_and, hilbertFrechetSubdiff_charIndicator_eq_hilbertFrechetNormalCone]
    exact exists₂_congr fun u v ↦ ⟨fun ⟨hv, hu, _, hw⟩ ↦ ⟨fun n ↦ (hv n).1, hu, hv, hw⟩,
      fun ⟨huS, hu, hv, hw⟩ ↦ ⟨hv, hu,
        tendsto_const_nhds.congr fun n ↦ (charIndicator_of_mem (huS n)).symm, hw⟩⟩
  · rw [hilbertMordukhovichSubdiff_of_eq_top (charIndicator_of_notMem hx),
      hilbertMordukhovichNormalCone_of_notMem hx]

/-- For convex `S : Set H` and `x ∈ S`, `v ∈ hilbertFrechetNormalCone S x` iff
`∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0`. -/
theorem mem_hilbertFrechetNormalCone_iff_of_convex {S : Set H} {x v : H} (hS : Convex ℝ S)
    (hx : x ∈ S) : v ∈ hilbertFrechetNormalCone S x ↔ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0 :=
  mem_frechetNormalCone_iff_of_convex hS hx

/-- For convex `S : Set H`, `hilbertFrechetNormalCone S x = convexNormalCone S x`. -/
theorem hilbertFrechetNormalCone_eq_convexNormalCone {S : Set H} (hS : Convex ℝ S) (x : H) :
    hilbertFrechetNormalCone S x = convexNormalCone S x := by
  by_cases hx : x ∈ S
  · ext v; simp [mem_hilbertFrechetNormalCone_iff_of_convex hS hx, hx]
  · rw [hilbertFrechetNormalCone_of_notMem hx, convexNormalCone_of_notMem hx]

/-- **Convex normal-cone agreement**: for any convex set `S : Set H`,
`hilbertMordukhovichNormalCone S x = hilbertFrechetNormalCone S x`. -/
theorem hilbertMordukhovichNormalCone_eq_hilbertFrechetNormalCone_of_convex {S : Set H}
    (hS : Convex ℝ S) (x : H) :
    hilbertMordukhovichNormalCone S x = hilbertFrechetNormalCone S x := by
  refine Subset.antisymm ?_ (hilbertFrechetNormalCone_subset_hilbertMordukhovichNormalCone S x)
  by_cases hx : x ∈ S
  · rintro w ⟨-, u, v, huS, hu, hv, hweak⟩
    exact (mem_hilbertFrechetNormalCone_iff_of_convex hS hx).2 fun y hy ↦
      inner_sub_nonpos_of_tendsto_norm_weak hu hweak fun n ↦
        (mem_hilbertFrechetNormalCone_iff_of_convex hS (huS n)).1 (hv n) y hy
  · simp [hilbertMordukhovichNormalCone_of_notMem hx, hilbertFrechetNormalCone_of_notMem hx]

/-- For convex `S : Set H`, `hilbertMordukhovichNormalCone S x = convexNormalCone S x`. -/
theorem hilbertMordukhovichNormalCone_eq_convexNormalCone {S : Set H} (hS : Convex ℝ S) (x : H) :
    hilbertMordukhovichNormalCone S x = convexNormalCone S x := by
  rw [hilbertMordukhovichNormalCone_eq_hilbertFrechetNormalCone_of_convex hS x,
    hilbertFrechetNormalCone_eq_convexNormalCone hS x]

/-- For convex `S : Set H` and `x ∈ S`, `w ∈ hilbertMordukhovichNormalCone S x` iff
`∀ y ∈ S, ⟪w, y - x⟫_ℝ ≤ 0`. -/
theorem mem_hilbertMordukhovichNormalCone_iff_of_convex {S : Set H} {x w : H} (hS : Convex ℝ S)
    (hx : x ∈ S) : w ∈ hilbertMordukhovichNormalCone S x ↔ ∀ y ∈ S, ⟪w, y - x⟫_ℝ ≤ 0 := by
  rw [hilbertMordukhovichNormalCone_eq_hilbertFrechetNormalCone_of_convex hS x,
    mem_hilbertFrechetNormalCone_iff_of_convex hS hx]

end PrimalDefs

/-! ### Equivalence with Weak-* Mordukhovich Subdifferential and Normal Cone -/

section RieszEquivalence

private lemma hasFDerivAt_sqrt_norm_sub_sq_add_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u₀ y : H) {γ : ℝ} (hγ : 0 < γ) :
    let s : H → ℝ := fun z ↦ Real.sqrt (‖z - u₀‖ ^ 2 + γ ^ 2)
    HasFDerivAt s (innerSL ℝ ((s y)⁻¹ • (y - u₀))) y ∧ ‖(s y)⁻¹ • (y - u₀)‖ ≤ 1 := by
  intro s
  have hpos : 0 < ‖y - u₀‖ ^ 2 + γ ^ 2 := by positivity
  have hsy_pos : 0 < s y := Real.sqrt_pos.2 hpos
  have hsq : HasFDerivAt (fun z : H ↦ ‖z - u₀‖ ^ 2 + γ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (y - u₀))) y :=
    (((hasStrictFDerivAt_norm_sq (y - u₀)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const u₀)).add_const (γ ^ 2)).congr_fderiv <| by
      ext d; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_smul_left,
        nsmul_eq_mul, Nat.cast_ofNat]
  refine ⟨(hsq.sqrt hpos.ne').congr_fderiv ?_, ?_⟩
  · ext d; simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul, s]
    field_simp [hsy_pos.ne']
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsy_pos.le), inv_mul_le_iff₀ hsy_pos, mul_one]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg γ])

private lemma lsc_closedBall_add_coe {X : Type*} [TopologicalSpace X] {B : Set X}
    [∀ y, Decidable (y ∈ B)] (hB : IsClosed B) {f : X → EReal} {h : X → ℝ}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_lsc : ∀ z ∈ B, LowerSemicontinuousAt f z) (hh : Continuous h) :
    LowerSemicontinuous (fun y ↦ if y ∈ B then f y + (h y : EReal) else ⊤) := fun z a ha ↦ by
  dsimp only at ha
  by_cases hz : z ∈ B
  · simp only [hz, ↓reduceIte] at ha
    obtain ⟨b, m, σ, hσ, hab, hmf, hbm⟩ :
        ∃ b m σ : ℝ, 0 < σ ∧ a < (b : EReal) ∧ (m : EReal) < f z ∧ b ≤ m + h z - σ := by
      cases hfz : f z with
      | bot => exact False.elim (hf_bot z hfz)
      | top =>
        obtain ⟨b, hab⟩ : ∃ b : ℝ, a < (b : EReal) := by
          cases a using EReal.rec with
          | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
          | top => exact False.elim (not_top_lt (by rwa [hfz, EReal.top_add_coe] at ha))
          | coe a₀ => exact ⟨a₀ + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
        exact ⟨b, b - h z + 1, 1, zero_lt_one, hab, EReal.coe_lt_top _, by linarith⟩
      | coe rz =>
        rw [hfz, ← EReal.coe_add] at ha
        obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < rz + h z := by
          cases a using EReal.rec with
          | bot => exact ⟨rz + h z - 1, EReal.bot_lt_coe _, by linarith⟩
          | top => exact False.elim (not_top_lt ha)
          | coe a₀ =>
            have ha₀ := EReal.coe_lt_coe_iff.1 ha
            exact ⟨(a₀ + (rz + h z)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
        let σ := (rz + h z - b) / 3
        exact ⟨b, rz - σ, σ, by dsimp [σ]; linarith, hab,
          EReal.coe_lt_coe_iff.2 (by dsimp [σ]; linarith), by dsimp [σ]; linarith⟩
    filter_upwards [hf_lsc z hz _ hmf,
      hh.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self (h z) hσ))] with y hyf hyh
    split_ifs with hy
    · refine hab.trans ?_
      cases hfy : f y with
      | bot => exact False.elim (hf_bot y hfy)
      | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top b
      | coe r =>
        rw [hfy, gt_iff_lt, EReal.coe_lt_coe_iff] at hyf
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        have : h z - σ < h y := hyh; linarith
    · exact hab.trans (EReal.coe_lt_top b)
  · simp only [hz, ↓reduceIte] at ha
    filter_upwards [hB.isOpen_compl.mem_nhds hz] with y (hy : y ∉ B)
    simp only [hy, ↓reduceIte]; exact ha

private lemma exists_frechet_approx_of_analyticEpsSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf_bot : ∀ z, f z ≠ ⊥)
    {u₀ : H} {ε₀ δ R : ℝ} {η₀ : StrongDual ℝ H} (hε₀ : 0 ≤ ε₀) (hδ : 0 < δ) (hR : 0 < R)
    (hlsc : ∀ z ∈ Metric.closedBall u₀ (R / 4), LowerSemicontinuousAt f z)
    (hmem : η₀ ∈ analyticEpsSubdiff ε₀ f u₀) :
    ∃ (u' v' : H), v' ∈ hilbertFrechetSubdiff f u' ∧ dist u' u₀ < δ ∧
      |(f u').toReal - (f u₀).toReal| < 2 * δ ∧
      ‖v' - (InnerProductSpace.toDual ℝ H).symm η₀‖ ≤ ε₀ + δ := by
  classical
  let τ : ℝ := δ / 2
  have hτ : 0 < τ := half_pos hδ
  have hετ : 0 < ε₀ + τ := add_pos_of_nonneg_of_pos hε₀ hτ
  rcases mem_analyticEpsSubdiff_iff.1 hmem with ⟨_, hu_bot, hu_top, hineq⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (hineq τ hτ)
  have hu_lsc : LowerSemicontinuousAt f u₀ := hlsc u₀ (Metric.mem_closedBall_self (by positivity))
  have hlt_u : (((f u₀).toReal - δ / 2 : ℝ) : EReal) < f u₀ := by
    conv_rhs => rw [← EReal.coe_toReal hu_top hu_bot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (hu_lsc _ hlt_u)
  let r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (min (R / 4) ((δ / 2) / (‖η₀‖ + 1)))
  have hr : 0 < r := lt_min (lt_min (half_pos hr₁) (half_pos hr₂))
    (lt_min (by positivity) (div_pos (half_pos hδ) (by positivity)))
  have hr_lt_r₁ : r < r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
  have hr_lt_r₂ : r < r₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)
  have hr_le_R4 : r ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_δ : r ≤ (δ / 2) / (‖η₀‖ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let B : Set H := Metric.closedBall u₀ r
  let εBP : ℝ := min (δ / 2) (3 * r * δ / 128)
  have hεBP : 0 < εBP := lt_min (half_pos hδ) (by positivity)
  let γ : ℝ := εBP / (ε₀ + τ)
  have hγ : 0 < γ := div_pos hεBP hετ
  let s : H → ℝ := fun y ↦ Real.sqrt (‖y - u₀‖ ^ 2 + γ ^ 2)
  let h : H → ℝ := fun y ↦ -(η₀ (y - u₀)) + (ε₀ + τ) * s y
  have hh_cont : Continuous h :=
    (((η₀.continuous.comp (continuous_id.sub continuous_const)).neg).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).add
          continuous_const))))
  let Φ : H → EReal := fun y ↦ if y ∈ B then f y + (h y : EReal) else ⊤
  have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedBall_add_coe Metric.isClosed_closedBall hf_bot
    (fun z hz ↦ hlsc z (Metric.closedBall_subset_closedBall hr_le_R4 hz)) hh_cont
  have hΦ_lb : ∀ y : H, ((f u₀).toReal : EReal) ≤ Φ y := fun y ↦ by
    dsimp only [Φ]; split_ifs with hy
    · have hy1 := hball₁ ((Metric.mem_closedBall.1 hy).trans_lt hr_lt_r₁)
      have hns : ‖y - u₀‖ ≤ s y := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg γ])
      cases hfy : f y with
      | bot => exact False.elim (hf_bot y hfy)
      | top => rw [EReal.top_add_coe]; exact le_top
      | coe ry =>
        rw [hfy, EReal.coe_le_coe_iff] at hy1
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        dsimp only [h]; nlinarith [mul_le_mul_of_nonneg_left hns hετ.le]
    · exact le_top
  have hΦ_u₀ : Φ u₀ = (((f u₀).toReal + εBP : ℝ) : EReal) := by
    have huB : u₀ ∈ B := Metric.mem_closedBall_self hr.le
    have hhu : h u₀ = εBP := by simp [h, s, Real.sqrt_sq hγ.le, γ, mul_div_cancel₀ εBP hετ.ne']
    simp only [Φ, huB, ↓reduceIte, hhu]
    conv_lhs => rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_add]
  obtain ⟨u', ψ, g, hu'_dist, _, hΦ_le, hΦ_opt, hψ_deriv, hg_norm⟩ :=
    exists_borwein_preiss_min zero_lt_one zero_lt_one
      (N := fun z : H ↦ ‖z‖) (fun z ↦ ⟨by simp, by simp⟩) norm_zero norm_neg norm_add_le
      (fun z ↦ (hasStrictFDerivAt_norm_sq z).differentiableAt) hΦ_lsc ⟨(f u₀).toReal, hΦ_lb⟩
      hεBP (half_pos hr) (by rw [hΦ_u₀]; exact EReal.coe_ne_top _)
      (fun y ↦ by rw [hΦ_u₀, EReal.coe_add]; exact add_le_add (hΦ_lb y) le_rfl)
  have hu'_lt_r : dist u' u₀ < r := by rw [dist_eq_norm]; exact hu'_dist.trans_lt (half_lt_self hr)
  have hu'_B : u' ∈ B := Metric.mem_closedBall.2 hu'_lt_r.le
  have hfu'_top : f u' ≠ ⊤ := fun htop' ↦ by
    simp only [Φ, hu'_B, ↓reduceIte, htop', EReal.top_add_coe, hΦ_u₀] at hΦ_le
    exact absurd hΦ_le (not_le_of_gt (EReal.coe_lt_top _))
  have hfu'_bot : f u' ≠ ⊥ := hf_bot u'
  have hfu'_lower : (f u₀).toReal - δ / 2 ≤ (f u').toReal := by
    have h2 := hball₂ (hu'_lt_r.trans hr_lt_r₂); dsimp only at h2
    rw [← EReal.coe_toReal hfu'_top hfu'_bot, gt_iff_lt, EReal.coe_lt_coe_iff] at h2; exact h2.le
  have hfu'_upper : (f u').toReal ≤ (f u₀).toReal + δ := by
    simp only [Φ, hu'_B, ↓reduceIte, hΦ_u₀] at hΦ_le
    rw [← EReal.coe_toReal hfu'_top hfu'_bot, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hΦ_le
    have h_s_nn : 0 ≤ (ε₀ + τ) * s u' := mul_nonneg hετ.le (Real.sqrt_nonneg _)
    have h_eta_bd : |η₀ (u' - u₀)| ≤ ‖η₀‖ * r :=
      ((Real.norm_eq_abs _).symm.le.trans (η₀.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hu'_lt_r.le) (norm_nonneg _))
    have hr_eta : ‖η₀‖ * r ≤ δ / 2 :=
      (mul_le_mul (by linarith) hr_le_δ hr.le (by positivity)).trans_eq
        (mul_div_cancel₀ (δ / 2) (by positivity))
    have hεBP_le : εBP ≤ δ / 2 := min_le_left _ _
    dsimp only [h] at hΦ_le; linarith [(abs_le.1 h_eta_bd).2]
  have hloc_min : IsLocalMin (fun y ↦ f y + ((h y + ψ y : ℝ) : EReal)) u' := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hu'_lt_r)] with y hy
    have hyB : y ∈ B := Metric.ball_subset_closedBall hy
    have hopt := hΦ_opt y
    simp only [Φ, hu'_B, hyB, ↓reduceIte] at hopt
    rwa [add_assoc, ← EReal.coe_add, add_assoc (f y), ← EReal.coe_add] at hopt
  obtain ⟨hs_deriv, hds_norm⟩ := hasFDerivAt_sqrt_norm_sub_sq_add_sq u₀ u' hγ
  have hh_deriv : HasFDerivAt (fun y ↦ h y + ψ y)
      (-η₀ + (ε₀ + τ) • innerSL ℝ ((s u')⁻¹ • (u' - u₀)) + g) u' := by
    have h1 : HasFDerivAt (fun y ↦ -(η₀ (y - u₀))) (-η₀) u' :=
      ((η₀.hasFDerivAt.comp u' ((hasFDerivAt_id u').sub_const u₀)).neg).congr_fderiv (by ext d; rfl)
    exact (h1.add (hs_deriv.const_mul (ε₀ + τ))).add hψ_deriv
  have h0_mem : (0 : StrongDual ℝ H) ∈
      frechetSubdiff (fun y ↦ f y + ((h y + ψ y : ℝ) : EReal)) u' :=
    zero_mem_frechetSubdiff_of_isLocalMin
      (by rw [← EReal.coe_toReal hfu'_top hfu'_bot, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [← EReal.coe_toReal hfu'_top hfu'_bot, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      hloc_min
  let η' : StrongDual ℝ H := η₀ - (ε₀ + τ) • innerSL ℝ ((s u')⁻¹ • (u' - u₀)) - g
  have hη'_mem : η' ∈ frechetSubdiff f u' := by
    convert (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hh_deriv).1 h0_mem using 1
    dsimp [η']; abel
  let v' : H := (InnerProductSpace.toDual ℝ H).symm η'
  have hg_le : ‖g‖ ≤ τ := hg_norm.trans <| by
    have hle : εBP ≤ 3 * r * δ / 128 := min_le_right _ _
    rw [div_le_iff₀ (by positivity : 0 < 3 * (r / 2))]; dsimp [τ]; linarith
  have hnorm_diff : ‖v' - (InnerProductSpace.toDual ℝ H).symm η₀‖ ≤ ε₀ + δ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map,
      show η' - η₀ = -((ε₀ + τ) • innerSL ℝ ((s u')⁻¹ • (u' - u₀)) + g) by dsimp [η']; abel,
      norm_neg]
    calc ‖(ε₀ + τ) • innerSL ℝ ((s u')⁻¹ • (u' - u₀)) + g‖
        ≤ (ε₀ + τ) * ‖(s u')⁻¹ • (u' - u₀)‖ + ‖g‖ := by
          simpa only [norm_smul, Real.norm_of_nonneg hετ.le, innerSL_apply_norm] using
            norm_add_le ((ε₀ + τ) • innerSL ℝ ((s u')⁻¹ • (u' - u₀))) g
      _ ≤ (ε₀ + τ) * 1 + τ := add_le_add (mul_le_mul_of_nonneg_left hds_norm hετ.le) hg_le
      _ = ε₀ + δ := by dsimp [τ]; ring
  have hr_lt_δ : r < δ := hr_le_δ.trans_lt
    ((div_le_self (half_pos hδ).le (by linarith [norm_nonneg η₀])).trans_lt (half_lt_self hδ))
  exact ⟨u', v', by rwa [mem_hilbertFrechetSubdiff_iff, innerSL_toDual_symm'],
    hu'_lt_r.trans hr_lt_δ, abs_lt.2 ⟨by linarith, by linarith⟩, hnorm_diff⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every primal Mordukhovich subgradient maps via `InnerProductSpace.toDual ℝ H` into the weak-*
`mordukhovichSubdiff`. -/
theorem toDual_mem_mordukhovichSubdiff_of_mem_hilbertMordukhovichSubdiff {f : H → EReal}
    {x w : H} (hw : w ∈ hilbertMordukhovichSubdiff f x) :
    InnerProductSpace.toDual ℝ H w ∈ mordukhovichSubdiff f x := by
  rcases hw with ⟨hbot, htop, u, v, hv, hu, hfu, hweak⟩
  exact ⟨hbot, htop, u, fun _ ↦ 0, fun n ↦ InnerProductSpace.toDual ℝ H (v n),
    fun _ ↦ le_rfl, tendsto_const_nhds, hu, hfu,
    fun n ↦ by simpa [analyticEpsSubdiff_zero_eq_frechetSubdiff, toDual_eq_innerSL'] using hv n,
    tendsto_toWeakSpace_iff_weakDual_toDual.1 hweak⟩

/-- **Riesz equivalence for `hilbertMordukhovichSubdiff`**: in a complete real Hilbert space `H`,
for any `f : H → EReal` avoiding `⊥` that is lower semicontinuous near `x`,
`w ∈ hilbertMordukhovichSubdiff f x ↔ InnerProductSpace.toDual ℝ H w ∈ mordukhovichSubdiff f x`. -/
theorem mem_hilbertMordukhovichSubdiff_iff_toDual {f : H → EReal} {x w : H}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_lsc : ∀ᶠ z in 𝓝 x, LowerSemicontinuousAt f z) :
    w ∈ hilbertMordukhovichSubdiff f x ↔
      InnerProductSpace.toDual ℝ H w ∈ mordukhovichSubdiff f x := by
  refine ⟨toDual_mem_mordukhovichSubdiff_of_mem_hilbertMordukhovichSubdiff, fun hξ ↦ ?_⟩
  rcases mem_mordukhovichSubdiff_iff.1 hξ with
    ⟨hfx_bot, hfx_top, u₀, ε₀, η₀, hε₀_nn, hε₀, hu₀, hfu₀, hmem₀, hweak₀⟩
  obtain ⟨R, hR, hball_lsc⟩ := Metric.eventually_nhds_iff.1 hf_lsc
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hu₀ (R / 2) (half_pos hR)
  have hstep : ∀ n : ℕ, ∃ (u' v' : H),
      v' ∈ hilbertFrechetSubdiff f u' ∧ dist u' (u₀ (n + N₀)) < 1 / ((n : ℝ) + 1) ∧
      |(f u').toReal - (f (u₀ (n + N₀))).toReal| < 2 * (1 / ((n : ℝ) + 1)) ∧
      ‖v' - (InnerProductSpace.toDual ℝ H).symm (η₀ (n + N₀))‖ ≤
        ε₀ (n + N₀) + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_frechet_approx_of_analyticEpsSubdiff hf_bot (hε₀_nn _) (by positivity) hR
      (fun z hz ↦ hball_lsc <| by
        linarith [Metric.mem_closedBall.1 hz, dist_triangle z (u₀ (n + N₀)) x,
          hN₀ (n + N₀) (Nat.le_add_left N₀ n)])
      (hmem₀ (n + N₀))
  choose u' v' hv' hu'_dist hfu'_dist hv'_diff using hstep
  have hsh := tendsto_add_atTop_nat N₀
  have hu'_lim : Tendsto u' atTop (𝓝 x) := tendsto_of_dist_lt_inv_succ hu'_dist (hu₀.comp hsh)
  have hfu'_lim : Tendsto (fun n ↦ f (u' n)) atTop (𝓝 (f x)) := by
    have hreal_u := ((EReal.tendsto_toReal hfx_top hfx_bot).comp hfu₀).comp hsh
    have hdiff0 : Tendsto (fun n ↦ (f (u' n)).toReal - (f (u₀ (n + N₀))).toReal) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ (Real.norm_eq_abs _).trans_le (hfu'_dist n).le)
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    have hcoe := (continuous_coe_real_ereal.tendsto (f x).toReal).comp
      (by simpa using hdiff0.add hreal_u : Tendsto (fun n ↦ (f (u' n)).toReal) atTop _)
    rw [EReal.coe_toReal hfx_top hfx_bot] at hcoe
    exact hcoe.congr fun n ↦ EReal.coe_toReal (hv' n).2.1 (hv' n).1
  have hv'_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (v' n)) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    let z : ℕ → H := fun n ↦ (InnerProductSpace.toDual ℝ H).symm (η₀ (n + N₀))
    have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (𝓝 (toWeakSpace ℝ H w)) := by
      rw [tendsto_toWeakSpace_iff_weakDual_toDual]
      simpa [z, Function.comp_def] using hweak₀.comp hsh
    have hdiff_norm : Tendsto (fun n ↦ v' n - z n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hv'_diff
        (by simpa using (hε₀.comp hsh).add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [sub_add_cancel] using
      tendsto_toWeakSpace_add (tendsto_toWeakSpace_of_norm hdiff_norm) hz_weak
  exact ⟨hfx_bot, hfx_top, u', v', hv', hu'_lim, hfu'_lim, hv'_weak⟩

/-- **Riesz equivalence for `hilbertMordukhovichSubdiffReal`**: in a complete real Hilbert space
`H`, if `f : H → ℝ` is lower semicontinuous near `x`, then
`w ∈ hilbertMordukhovichSubdiffReal f x ↔
  InnerProductSpace.toDual ℝ H w ∈ mordukhovichSubdiffReal f x`. -/
theorem mem_hilbertMordukhovichSubdiffReal_iff_toDual {f : H → ℝ} {x w : H}
    (hf_lsc : ∀ᶠ z in 𝓝 x, LowerSemicontinuousAt f z) :
    w ∈ hilbertMordukhovichSubdiffReal f x ↔
      InnerProductSpace.toDual ℝ H w ∈ mordukhovichSubdiffReal f x := by
  refine mem_hilbertMordukhovichSubdiff_iff_toDual (fun _ ↦ EReal.coe_ne_bot _)
    (hf_lsc.mono fun z hz a ha ↦ ?_)
  cases a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_top_lt ha)
  | coe a₀ => exact (hz a₀ (EReal.coe_lt_coe_iff.1 ha)).mono fun _ hy ↦ EReal.coe_lt_coe_iff.2 hy

/-- Riesz equivalence for `hilbertMordukhovichSubdiffReal` when `f` is continuous near `x`. -/
theorem mem_hilbertMordukhovichSubdiffReal_iff_toDual_of_continuousAt {f : H → ℝ} {x w : H}
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z) :
    w ∈ hilbertMordukhovichSubdiffReal f x ↔
      InnerProductSpace.toDual ℝ H w ∈ mordukhovichSubdiffReal f x :=
  mem_hilbertMordukhovichSubdiffReal_iff_toDual (hf.mono fun _ hz ↦ hz.lowerSemicontinuousAt)

/-- **Riesz equivalence for `hilbertMordukhovichNormalCone`** on locally closed sets `S`. -/
theorem mem_hilbertMordukhovichNormalCone_iff_toDual {S : Set H} {x w : H}
    (hS : ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall x r)) :
    w ∈ hilbertMordukhovichNormalCone S x ↔
      InnerProductSpace.toDual ℝ H w ∈ mordukhovichNormalCone S x := by
  obtain ⟨r, hr, hS_closed⟩ := hS
  rw [← hilbertMordukhovichSubdiff_charIndicator_eq_hilbertMordukhovichNormalCone,
    mordukhovichNormalCone_def]
  refine mem_hilbertMordukhovichSubdiff_iff_toDual (charIndicator_ne_bot S) ?_
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz a ha
  by_cases hzS : z ∈ S
  · rw [charIndicator_of_mem hzS] at ha
    exact Eventually.of_forall fun y ↦ ha.trans_le <| by
      by_cases hy : y ∈ S <;> simp [charIndicator_of_mem, charIndicator_of_notMem, hy]
  · filter_upwards [hS_closed.isOpen_compl.mem_nhds (fun h ↦ hzS h.1),
      Metric.isOpen_ball.mem_nhds hz] with y hy_compl hy_ball
    rw [charIndicator_of_notMem hzS] at ha
    rwa [charIndicator_of_notMem (fun hy ↦ hy_compl ⟨hy, Metric.ball_subset_closedBall hy_ball⟩)]

/-- **Riesz equivalence for `hilbertMordukhovichNormalCone`** on closed sets `S : Set H`. -/
theorem mem_hilbertMordukhovichNormalCone_iff_toDual_of_isClosed {S : Set H} {x w : H}
    (hS : IsClosed S) :
    w ∈ hilbertMordukhovichNormalCone S x ↔
      InnerProductSpace.toDual ℝ H w ∈ mordukhovichNormalCone S x :=
  mem_hilbertMordukhovichNormalCone_iff_toDual
    ⟨1, zero_lt_one, hS.inter Metric.isClosed_closedBall⟩

end RieszEquivalence

/-! ### First-Order Calculus, Smooth Perturbations, Exponential Rule, and Lipschitz Bounds -/

section SmoothAndExpCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `HasFDerivAt f (innerSL ℝ g) x`, then `hilbertFrechetSubdiffReal f x = {g}`. -/
theorem _root_.HasFDerivAt.hilbertFrechetSubdiffReal_eq_singleton {f : H → ℝ} {g x : H}
    (hf : HasFDerivAt f (innerSL ℝ g) x) : hilbertFrechetSubdiffReal f x = {g} := by
  ext v; rw [mem_hilbertFrechetSubdiffReal_iff, hf.frechetSubdiff_coe_eq_singleton,
    mem_singleton_iff, mem_singleton_iff]; exact innerSL_inj.eq_iff

/-- If `HasFDerivAt f (innerSL ℝ g) x`, then `g ∈ hilbertMordukhovichSubdiffReal f x`. -/
theorem _root_.HasFDerivAt.mem_hilbertMordukhovichSubdiffReal {f : H → ℝ} {g x : H}
    (hf : HasFDerivAt f (innerSL ℝ g) x) : g ∈ hilbertMordukhovichSubdiffReal f x :=
  hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal f x <| by
    rw [hf.hilbertFrechetSubdiffReal_eq_singleton]; rfl

/-- If `HasStrictFDerivAt f (innerSL ℝ g) x`, then `hilbertMordukhovichSubdiffReal f x = {g}`. -/
theorem _root_.HasStrictFDerivAt.hilbertMordukhovichSubdiffReal_eq_singleton {f : H → ℝ} {g x : H}
    (hf : HasStrictFDerivAt f (innerSL ℝ g) x) : hilbertMordukhovichSubdiffReal f x = {g} := by
  refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2
    hf.hasFDerivAt.mem_hilbertMordukhovichSubdiffReal)
  rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨u, v, hv, hu, _, hweak⟩
  have hv_lim : Tendsto v atTop (𝓝 g) := Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound (by positivity : 0 < ε / 4))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hun : u n ∈ Metric.ball x δ := hN n hn
    have hle : ∀ d : H, ⟪v n - g, d⟫_ℝ ≤ (ε / 2) * ‖d‖ := fun d ↦ by
      by_cases hd : d = 0
      · simp [hd]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
        obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hun)
        obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
          ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 (hv n)) (ε / 4) (by positivity))
        let t : ℝ := min r₁ r₂ / (2 * ‖d‖)
        have ht : 0 < t := div_pos (lt_min hr₁ hr₂) (by positivity)
        have htd : ‖t • d‖ < min r₁ r₂ := by
          rw [norm_smul, Real.norm_of_nonneg ht.le,
            show t * ‖d‖ = min r₁ r₂ / 2 by dsimp [t]; field_simp]
          exact half_lt_self (lt_min hr₁ hr₂)
        have hy_ball : u n + t • d ∈ Metric.ball x δ := hb₁ (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact htd.trans_le (min_le_left _ _))
        have hy_sub := hb₂ (y := u n + t • d) (by
          rw [dist_eq_norm, add_sub_cancel_left]; exact htd.trans_le (min_le_right _ _))
        have hstrict : |f (u n + t • d) - f (u n) - ⟪g, u n + t • d - u n⟫_ℝ| ≤
            (ε / 4) * ‖u n + t • d - u n‖ := by
          have hp : (u n + t • d, u n) ∈ Metric.ball (x, x) δ := by
            rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hy_ball hun
          simpa [Real.norm_eq_abs] using hball hp
        rw [add_sub_cancel_left, inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht.le] at hy_sub hstrict
        exact (mul_le_mul_iff_right₀ ht).1 (by rw [inner_sub_left]; linarith [(abs_le.1 hstrict).2])
    have hself := hle (v n - g); rw [real_inner_self_eq_norm_sq] at hself; rw [dist_eq_norm]
    by_cases h0 : v n - g = 0
    · rw [h0, norm_zero]; exact hε
    · have : 0 < ‖v n - g‖ := norm_pos_iff.2 h0; have : ‖v n - g‖ ≤ ε / 2 := by nlinarith
      linarith
  rw [mem_singleton_iff]
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hweak (tendsto_toWeakSpace_of_norm hv_lim))

/-- If `f : H → ℝ` has Fréchet gradient `gradf` near `x` continuous at `x` with `gradf x = g`, then
`hilbertMordukhovichSubdiffReal f x = {g}`. -/
theorem hilbertMordukhovichSubdiffReal_eq_singleton_of_hasFDerivAt_nhds {f : H → ℝ}
    {gradf : H → H} {g x : H} (hf : ∀ᶠ z in 𝓝 x, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hcont : ContinuousAt gradf x) (hg : gradf x = g) :
    hilbertMordukhovichSubdiffReal f x = {g} := by
  refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2
    (hg ▸ hf.self_of_nhds : HasFDerivAt f (innerSL ℝ g) x).mem_hilbertMordukhovichSubdiffReal)
  rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨u, v, hv, hu, _, hweak⟩
  have hev : ∀ᶠ n in atTop, v n = gradf (u n) := (hu.eventually hf).mono fun n hn ↦
    mem_singleton_iff.1 (hn.hilbertFrechetSubdiffReal_eq_singleton ▸ hv n)
  have hv_lim : Tendsto v atTop (𝓝 g) := by
    rw [← hg]; exact (hcont.tendsto.comp hu).congr' (hev.mono fun _ hn ↦ hn.symm)
  rw [mem_singleton_iff]
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hweak (tendsto_toWeakSpace_of_norm hv_lim))

private lemma hilbertMordukhovichSubdiff_add_coe_subset_of_hasFDerivAt_nhds {f : H → EReal}
    {φ : H → ℝ} {gradφ : H → H} {x : H}
    (hφ : ∀ᶠ z in 𝓝 x, HasFDerivAt φ (innerSL ℝ (gradφ z)) z) (hcont : ContinuousAt gradφ x) :
    hilbertMordukhovichSubdiff (fun z ↦ f z + (φ z : EReal)) x ⊆
      hilbertMordukhovichSubdiff f x + {gradφ x} := by
  rintro w ⟨hbot_sum, htop_sum, u, v, hv, hu, hval, hweak⟩
  have hfx_bot : f x ≠ ⊥ := fun h ↦ hbot_sum (by simp [h])
  have hfx_top : f x ≠ ⊤ := fun h ↦ htop_sum (by simp [h])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hφ)
  let u' : ℕ → H := fun n ↦ u (n + N)
  let v' : ℕ → H := fun n ↦ v (n + N) - gradφ (u (n + N))
  have hv'_mem : ∀ n, v' n ∈ hilbertFrechetSubdiff f (u' n) := fun n ↦ by
    rw [mem_hilbertFrechetSubdiff_iff, map_sub]
    exact (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hN (n + N) (Nat.le_add_left N n))).1
      (hv (n + N))
  have hu'_lim : Tendsto u' atTop (𝓝 x) := hu.comp (tendsto_add_atTop_nat N)
  have hfu'_lim : Tendsto (fun n ↦ f (u' n)) atTop (𝓝 (f x)) := by
    have hval' : Tendsto (fun n ↦ f (u' n) + (φ (u' n) : EReal)) atTop
        (𝓝 (f x + (φ x : EReal))) := hval.comp (tendsto_add_atTop_nat N)
    have hsum_real : Tendsto (fun n ↦ (f (u' n) + (φ (u' n) : EReal)).toReal) atTop
        (𝓝 ((f x).toReal + φ x)) := by
      have h1 : Tendsto (fun n ↦ (f (u' n) + (φ (u' n) : EReal)).toReal) atTop
          (𝓝 (f x + (φ x : EReal)).toReal) :=
        (EReal.tendsto_toReal htop_sum hbot_sum).comp hval'
      rwa [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add, EReal.toReal_coe] at h1
    have hreal : Tendsto (fun n ↦ (f (u' n)).toReal) atTop (𝓝 (f x).toReal) := by
      have hsub := hsum_real.sub (hφ.self_of_nhds.continuousAt.tendsto.comp hu'_lim)
      rw [add_sub_cancel_right] at hsub
      exact hsub.congr fun n ↦ by
        dsimp only [Function.comp_apply]
        conv_lhs => rw [← EReal.coe_toReal (hv'_mem n).2.1 (hv'_mem n).1, ← EReal.coe_add,
          EReal.toReal_coe, add_sub_cancel_right]
    have hcoe := (continuous_coe_real_ereal.tendsto (f x).toReal).comp hreal
    rw [EReal.coe_toReal hfx_top hfx_bot] at hcoe
    exact hcoe.congr fun n ↦ EReal.coe_toReal (hv'_mem n).2.1 (hv'_mem n).1
  have hv'_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (v' n)) atTop
      (𝓝 (toWeakSpace ℝ H (w - gradφ x))) := by
    simpa [v', u', sub_eq_add_neg] using tendsto_toWeakSpace_add
      (hweak.comp (tendsto_add_atTop_nat N))
      (tendsto_toWeakSpace_of_norm ((hcont.tendsto.comp hu'_lim).neg))
  exact Set.mem_add.2 ⟨w - gradφ x,
    ⟨hfx_bot, hfx_top, u', v', hv'_mem, hu'_lim, hfu'_lim, hv'_weak⟩, gradφ x, rfl,
    sub_add_cancel w (gradφ x)⟩

/-- **Extended-real `C¹` smooth perturbation rule** for `hilbertMordukhovichSubdiff`. -/
theorem hilbertMordukhovichSubdiff_add_coe_eq_of_hasFDerivAt_nhds (f : H → EReal)
    {φ : H → ℝ} {gradφ : H → H} {g x : H}
    (hφ : ∀ᶠ z in 𝓝 x, HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hcont : ContinuousAt gradφ x) (hg : gradφ x = g) :
    hilbertMordukhovichSubdiff (fun z ↦ f z + (φ z : EReal)) x =
      hilbertMordukhovichSubdiff f x + {g} := by
  subst hg
  refine Subset.antisymm (hilbertMordukhovichSubdiff_add_coe_subset_of_hasFDerivAt_nhds hφ hcont) ?_
  rintro _ ⟨w₀, hw₀, _, rfl, rfl⟩
  have hneg : ∀ᶠ z in 𝓝 x, HasFDerivAt (-φ) (innerSL ℝ (-gradφ z)) z :=
    hφ.mono fun z hz ↦ by convert hz.neg using 1; ext d; simp
  have hf_eq : f = fun z ↦ (f z + (φ z : EReal)) + ((-φ) z : EReal) := funext fun z ↦ by
    cases f z with
    | bot => simp
    | top => simp
    | coe a => dsimp only [Pi.neg_apply]; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hmem := hilbertMordukhovichSubdiff_add_coe_subset_of_hasFDerivAt_nhds
    (f := fun z ↦ f z + (φ z : EReal)) hneg hcont.neg (by rwa [← hf_eq])
  rcases Set.mem_add.1 hmem with ⟨w₁, hw₁, _, rfl, hw_eq⟩
  have hw₁_eq : w₁ = w₀ + gradφ x := by have : w₀ = w₁ + -gradφ x := hw_eq.symm; rw [this]; abel
  dsimp only; rwa [← hw₁_eq]

/-- **`C¹` smooth perturbation rule** for `hilbertMordukhovichSubdiffReal` (pointwise sum form). -/
theorem hilbertMordukhovichSubdiffReal_add_eq_of_hasFDerivAt_nhds (f : H → ℝ)
    {φ : H → ℝ} {gradφ : H → H} {g x : H}
    (hφ : ∀ᶠ z in 𝓝 x, HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hcont : ContinuousAt gradφ x) (hg : gradφ x = g) :
    hilbertMordukhovichSubdiffReal (fun z ↦ f z + φ z) x =
      hilbertMordukhovichSubdiffReal f x + {g} := by
  simpa only [hilbertMordukhovichSubdiffReal_def, EReal.coe_add] using
    hilbertMordukhovichSubdiff_add_coe_eq_of_hasFDerivAt_nhds (fun z ↦ (f z : EReal)) hφ hcont hg

/-- **`C¹` smooth perturbation rule** for `hilbertMordukhovichSubdiffReal` (image form). -/
theorem hilbertMordukhovichSubdiffReal_add_eq_image_of_hasFDerivAt_nhds (f : H → ℝ)
    {φ : H → ℝ} {gradφ : H → H} {g x : H}
    (hφ : ∀ᶠ z in 𝓝 x, HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hcont : ContinuousAt gradφ x) (hg : gradφ x = g) :
    hilbertMordukhovichSubdiffReal (fun z ↦ f z + φ z) x =
      (· + g) '' hilbertMordukhovichSubdiffReal f x := by
  rw [hilbertMordukhovichSubdiffReal_add_eq_of_hasFDerivAt_nhds f hφ hcont hg, add_singleton]

/-- **Quadratic proximal perturbation rule**:
`hilbertMordukhovichSubdiffReal (fun z ↦ f z + (c / 2) * ‖z - x₀‖ ^ 2) x =
  hilbertMordukhovichSubdiffReal f x + {c • (x - x₀)}`. -/
theorem hilbertMordukhovichSubdiffReal_add_half_mul_norm_sub_sq (f : H → ℝ) (c : ℝ) (x₀ x : H) :
    hilbertMordukhovichSubdiffReal (fun z ↦ f z + (c / 2) * ‖z - x₀‖ ^ 2) x =
      hilbertMordukhovichSubdiffReal f x + {c • (x - x₀)} := by
  refine hilbertMordukhovichSubdiffReal_add_eq_of_hasFDerivAt_nhds f
    (gradφ := fun z ↦ c • (z - x₀)) (Eventually.of_forall fun z ↦ ?_)
    ((continuous_id.sub continuous_const).const_smul c).continuousAt rfl
  exact ((((hasStrictFDerivAt_norm_sq (z - x₀)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const x₀)).const_mul (c / 2))).congr_fderiv <| by
    ext d; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring

/-- **Constant subtraction invariance**:
`hilbertMordukhovichSubdiffReal (fun z ↦ f z - c) x = hilbertMordukhovichSubdiffReal f x`. -/
@[simp] theorem hilbertMordukhovichSubdiffReal_sub_const (f : H → ℝ) (c : ℝ) (x : H) :
    hilbertMordukhovichSubdiffReal (fun z ↦ f z - c) x = hilbertMordukhovichSubdiffReal f x := by
  have h := hilbertMordukhovichSubdiffReal_add_eq_of_hasFDerivAt_nhds f (φ := fun _ ↦ -c)
    (gradφ := fun _ ↦ 0) (g := 0) (x := x)
    (Eventually.of_forall fun z ↦ by rw [map_zero]; exact hasFDerivAt_const (-c) z)
    continuousAt_const rfl
  simpa [sub_eq_add_neg] using h

/-- **Exponential outer composition rule for `hilbertFrechetSubdiffReal`**. -/
theorem hilbertFrechetSubdiffReal_exp_comp (f : H → ℝ) (x : H) :
    hilbertFrechetSubdiffReal (fun z ↦ Real.exp (f z)) x =
      Real.exp (f x) • hilbertFrechetSubdiffReal f x := by
  let E₀ : ℝ := Real.exp (f x)
  have hE₀ : 0 < E₀ := Real.exp_pos (f x)
  ext w; constructor
  · intro hw
    let v : H := E₀⁻¹ • w
    suffices hv : v ∈ hilbertFrechetSubdiffReal f x from
      ⟨v, hv, by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hE₀.ne', one_smul]⟩
    rw [mem_hilbertFrechetSubdiffReal_iff_eventually]; intro ε hε
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    let M : ℝ := ‖v‖ + ε' + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let τ : ℝ := (ε / 2) / M
    have hτ : 0 < τ := div_pos (half_pos hε) hM
    have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    obtain ⟨δ, hδ, hlog_ball⟩ := Metric.eventually_nhds_iff.1 (hlog_deriv.isLittleO.bound hτ)
    let r₀ : ℝ := min (1 / 2) δ / M
    have hr₀ : 0 < r₀ := div_pos (lt_min (by norm_num) hδ) hM
    filter_upwards [(mem_hilbertFrechetSubdiffReal_iff_eventually.1 hw) (E₀ * ε') (by positivity),
      Metric.ball_mem_nhds x hr₀] with y hy_exp hy_ball
    have hyx_lt : ‖y - x‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    let z : ℝ := ⟪v, y - x⟫_ℝ - ε' * ‖y - x‖
    have hz_abs : |z| ≤ (‖v‖ + ε') * ‖y - x‖ := by
      dsimp [z]
      exact (abs_sub _ _).trans ((add_le_add (abs_real_inner_le_norm v (y - x))
        (by rw [abs_of_nonneg (mul_nonneg hε'.le (norm_nonneg _))])).trans_eq (by ring))
    have hz_lt_min : |z| < min (1 / 2) δ := by
      calc |z| ≤ (‖v‖ + ε') * ‖y - x‖ := hz_abs
        _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
        _ < M * r₀ := mul_lt_mul_of_pos_left hyx_lt hM
        _ = min (1 / 2) δ := by dsimp [r₀]; exact mul_div_cancel₀ _ hM.ne'
    have hz_pos : 0 < 1 + z := by
      have : |z| < 1 / 2 := hz_lt_min.trans_le (min_le_left _ _); linarith [(abs_lt.1 this).1]
    have hexp_ineq : 1 + z ≤ Real.exp (f y - f x) := by
      have hdiv := (div_le_div_iff_of_pos_right hE₀).2 hy_exp
      have hvw : ⟪w, y - x⟫_ℝ = E₀ * ⟪v, y - x⟫_ℝ := by
        dsimp [v]; rw [real_inner_smul_left]; field_simp [hE₀.ne']
      have heq_div : (E₀ + ⟪w, y - x⟫_ℝ - E₀ * ε' * ‖y - x‖) / E₀ = 1 + z := by
        dsimp [z]; rw [hvw]; field_simp [hE₀.ne']; ring
      rw [Real.exp_sub]; dsimp [E₀] at heq_div hdiv ⊢; linarith
    have hlog_le : Real.log (1 + z) ≤ f y - f x := by
      simpa [Real.log_exp] using Real.log_le_log hz_pos hexp_ineq
    have hlog_lb : z - τ * |z| ≤ Real.log (1 + z) := by
      have h1 := hlog_ball (y := z) (by
        rw [Real.dist_eq, sub_zero]; exact hz_lt_min.trans_le (min_le_right _ _))
      simp only [add_zero, Real.log_one, sub_zero, Real.norm_eq_abs, smul_eq_mul, mul_one] at h1
      linarith [(abs_le.1 h1).1]
    have hτz : τ * |z| ≤ (ε / 2) * ‖y - x‖ := by
      calc τ * |z| ≤ τ * (M * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left
              (hz_abs.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)))
              hτ.le
        _ = (ε / 2) * ‖y - x‖ := by dsimp [τ]; field_simp [hM.ne']
    dsimp [z, ε'] at hlog_lb ⊢; linarith
  · rintro ⟨v, hv, rfl⟩
    rw [mem_hilbertFrechetSubdiffReal_iff_eventually]; intro ε hε
    filter_upwards [(mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv)
      (ε / E₀) (div_pos hε hE₀)] with y hy
    have hmul := mul_le_mul_of_nonneg_left
      (show ⟪v, y - x⟫_ℝ - (ε / E₀) * ‖y - x‖ ≤ f y - f x by linarith) hE₀.le
    have hcancel : E₀ * (⟪v, y - x⟫_ℝ - (ε / E₀) * ‖y - x‖) = ⟪E₀ • v, y - x⟫_ℝ - ε * ‖y - x‖ := by
      rw [real_inner_smul_left]; field_simp [hE₀.ne']
    have hconv : E₀ + E₀ * (f y - f x) ≤ Real.exp (f y) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f y - f x)) hE₀.le
      have heq : E₀ * Real.exp (f y - f x) = Real.exp (f y) := by
        dsimp [E₀]; rw [← Real.exp_add, add_sub_cancel]
      linarith
    dsimp [E₀] at hcancel hconv hmul ⊢; linarith

/-- **Exponential outer composition rule for `hilbertMordukhovichSubdiffReal`**:
`hilbertMordukhovichSubdiffReal (fun z ↦ Real.exp (f z)) x =
  Real.exp (f x) • hilbertMordukhovichSubdiffReal f x`. -/
theorem hilbertMordukhovichSubdiffReal_exp_comp (f : H → ℝ) (x : H) :
    hilbertMordukhovichSubdiffReal (fun z ↦ Real.exp (f z)) x =
      Real.exp (f x) • hilbertMordukhovichSubdiffReal f x := by
  let E₀ : ℝ := Real.exp (f x)
  have hE₀ : 0 < E₀ := Real.exp_pos (f x)
  ext w; constructor
  · intro hw
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨u, v, hv, hu, hexp_u, hweak⟩
    have hv' : ∀ n, (Real.exp (f (u n)))⁻¹ • v n ∈ hilbertFrechetSubdiffReal f (u n) := fun n ↦ by
      have hmem := hv n; rw [hilbertFrechetSubdiffReal_exp_comp] at hmem
      rcases hmem with ⟨v₀, hv₀, hv_eq⟩
      rwa [show (Real.exp (f (u n)))⁻¹ • v n = v₀ by
        rw [← hv_eq, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]]
    have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) := by
      have hlog := (Real.continuousAt_log hE₀.ne').tendsto.comp hexp_u
      rw [show Real.log E₀ = f x from Real.log_exp (f x)] at hlog
      exact hlog.congr fun n ↦ Real.log_exp (f (u n))
    exact ⟨E₀⁻¹ • w, mem_hilbertMordukhovichSubdiffReal_iff.2 ⟨u, _, hv', hu, hfu,
      tendsto_toWeakSpace_smul (hexp_u.inv₀ hE₀.ne') hweak⟩,
      by dsimp [E₀]; rw [smul_smul, mul_inv_cancel₀ hE₀.ne', one_smul]⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw₀ with ⟨u, v₀, hv₀, hu, hfu, hweak⟩
    refine mem_hilbertMordukhovichSubdiffReal_iff.2 ⟨u, fun n ↦ Real.exp (f (u n)) • v₀ n,
      fun n ↦ ?_, hu, (Real.continuous_exp.tendsto (f x)).comp hfu,
      tendsto_toWeakSpace_smul ((Real.continuous_exp.tendsto (f x)).comp hfu) hweak⟩
    rw [hilbertFrechetSubdiffReal_exp_comp]; exact smul_mem_smul_set (hv₀ n)

/-- Norm bound on `hilbertFrechetSubdiffReal` for locally `K`-Lipschitz functions. -/
theorem norm_le_of_mem_hilbertFrechetSubdiffReal {f : H → ℝ} {K : ℝ≥0} {s : Set H} {x v : H}
    (hs : s ∈ 𝓝 x) (hLip : LipschitzOnWith K f s) (hv : v ∈ hilbertFrechetSubdiffReal f x) :
    ‖v‖ ≤ (K : ℝ) := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
      ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv) δ hδ)
    let t : ℝ := min r₁ r₂ / (2 * ‖v‖)
    have ht : 0 < t := div_pos (lt_min hr₁ hr₂) (by positivity)
    have htv : ‖t • v‖ < min r₁ r₂ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le,
        show t * ‖v‖ = min r₁ r₂ / 2 by dsimp [t]; field_simp]
      exact half_lt_self (lt_min hr₁ hr₂)
    have hys : x + t • v ∈ s := hb₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact htv.trans_le (min_le_left _ _))
    have hsub := hb₂ (y := x + t • v) (by
      rw [dist_eq_norm, add_sub_cancel_left]; exact htv.trans_le (min_le_right _ _))
    have hlip := (le_abs_self _).trans (by
      simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le] using
        hLip.dist_le_mul (x + t • v) hys x (mem_of_mem_nhds hs))
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht.le] at hsub
    exact (mul_le_mul_iff_right₀ (mul_pos ht hv_pos)).1 (by nlinarith)

/-- **Lipschitz norm bound for `hilbertMordukhovichSubdiffReal`**: if `f : H → ℝ` is `K`-Lipschitz
on `s ∈ 𝓝 x`, then `‖w‖ ≤ K` for every `w ∈ hilbertMordukhovichSubdiffReal f x`. -/
theorem norm_le_of_mem_hilbertMordukhovichSubdiffReal {f : H → ℝ} {K : ℝ≥0} {s : Set H} {x w : H}
    (hs : s ∈ 𝓝 x) (hLip : LipschitzOnWith K f s)
    (hw : w ∈ hilbertMordukhovichSubdiffReal f x) : ‖w‖ ≤ (K : ℝ) := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨u, v, hv, hu, _, hweak⟩
    have hev_bd : ∀ᶠ n in atTop, ⟪w, v n⟫_ℝ ≤ ‖w‖ * (K : ℝ) :=
      (hu.eventually (interior_mem_nhds.2 hs)).mono fun n hn ↦
        (real_inner_le_norm w (v n)).trans (mul_le_mul_of_nonneg_left
          (norm_le_of_mem_hilbertFrechetSubdiffReal
            (Filter.mem_of_superset (isOpen_interior.mem_nhds hn) interior_subset) hLip (hv n))
          hw_pos.le)
    have hlim : Tendsto (fun n ↦ ⟪w, v n⟫_ℝ) atTop (𝓝 (‖w‖ ^ 2)) := by
      simpa [real_inner_self_eq_norm_sq] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak (innerSL ℝ w)
    have : ‖w‖ ^ 2 ≤ ‖w‖ * (K : ℝ) := le_of_tendsto hlim hev_bd
    nlinarith

end SmoothAndExpCalculus

section CompleteHilbertCalculus

private lemma mem_mordukhovichSubdiffReal_add_of_hasStrictFDerivAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f φ : X → ℝ} {L : StrongDual ℝ X} {x : X}
    {ξ : StrongDual ℝ X} (hφ : HasStrictFDerivAt φ L x) (hξ : ξ ∈ mordukhovichSubdiffReal f x) :
    ξ + L ∈ mordukhovichSubdiffReal (fun z ↦ f z + φ z) x := by
  rcases mem_mordukhovichSubdiffReal_iff.1 hξ with ⟨u, ε, η, hε0, hε, hu, hfu, hmem, hweak⟩
  have hstep : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      η m + L ∈ analyticEpsSubdiff (ε m + 1 / ((k : ℝ) + 1))
        (fun z ↦ ((f z + φ z : ℝ) : EReal)) (u m) := fun k ↦ by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hφ.isLittleO.bound hk)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hu r hr
    let m : ℕ := max k M
    have hum : u m ∈ Metric.ball x r := hM m (le_max_right k M)
    refine ⟨m, le_max_left k M, mem_analyticEpsSubdiff_coe_iff.2
      ⟨add_nonneg (hε0 m) hk.le, fun τ hτ ↦ ?_⟩⟩
    filter_upwards [(mem_analyticEpsSubdiff_coe_iff.1 (hmem m)).2 τ hτ,
      Metric.isOpen_ball.mem_nhds hum] with y hy_f hy_ball
    have hφ_ineq : |φ y - φ (u m) - L (y - u m)| ≤ (1 / ((k : ℝ) + 1)) * ‖y - u m‖ := by
      have hp : (y, u m) ∈ Metric.ball (x, x) r := by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hy_ball hum
      simpa [Real.norm_eq_abs] using hball hp
    change f (u m) + φ (u m) + (η m (y - u m) + L (y - u m)) -
      (ε m + 1 / ((k : ℝ) + 1) + τ) * ‖y - u m‖ ≤ f y + φ y
    linarith [(abs_le.1 hφ_ineq).1]
  choose idx hidx_ge hidx_mem using hstep
  have hidx : Tendsto idx atTop atTop := tendsto_atTop_mono hidx_ge tendsto_id
  refine mem_mordukhovichSubdiffReal_iff.2
    ⟨fun k ↦ u (idx k), fun k ↦ ε (idx k) + 1 / ((k : ℝ) + 1), fun k ↦ η (idx k) + L,
      fun k ↦ add_nonneg (hε0 (idx k)) (by positivity),
      by simpa using (hε.comp hidx).add tendsto_one_div_add_atTop_nhds_zero_nat, hu.comp hidx,
      (hfu.comp hidx).add (hφ.hasFDerivAt.continuousAt.tendsto.comp (hu.comp hidx)), hidx_mem, ?_⟩
  rw [tendsto_weakDual_iff_forall_eval] at hweak ⊢
  exact fun z ↦ ((hweak z).comp hidx).add tendsto_const_nhds

private lemma continuousAt_nhds_of_hasStrictFDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → ℝ} {L : StrongDual ℝ X} {x : X} (hφ : HasStrictFDerivAt φ L x) :
    ∀ᶠ z in 𝓝 x, ContinuousAt φ z := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hφ.isLittleO.bound zero_lt_one)
  have hlip : LipschitzOnWith (Real.toNNReal (‖L‖ + 1)) φ (Metric.ball x r) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
      have hp : (y, z) ∈ Metric.ball (x, x) r := by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hy hz
      have h1 : |φ y - φ z - L (y - z)| ≤ ‖y - z‖ := by
        simpa [one_mul, Real.norm_eq_abs] using hball hp
      have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
      have h3 : |φ y - φ z| ≤ |φ y - φ z - L (y - z)| + |L (y - z)| := by
        simpa [sub_add_cancel] using abs_add_le (φ y - φ z - L (y - z)) (L (y - z))
      linarith
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  exact hlip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Strict-derivative smooth perturbation rule** in a complete real Hilbert space `H`. -/
theorem hilbertMordukhovichSubdiffReal_add_eq_of_hasStrictFDerivAt {f φ : H → ℝ} {g x : H}
    (hf_lsc : ∀ᶠ z in 𝓝 x, LowerSemicontinuousAt f z) (hφ : HasStrictFDerivAt φ (innerSL ℝ g) x) :
    hilbertMordukhovichSubdiffReal (fun z ↦ f z + φ z) x =
      hilbertMordukhovichSubdiffReal f x + {g} := by
  have hsum_lsc : ∀ᶠ z in 𝓝 x, LowerSemicontinuousAt (fun y ↦ f y + φ y) z :=
    (hf_lsc.and (continuousAt_nhds_of_hasStrictFDerivAt hφ)).mono fun z ⟨hzf, hzφ⟩ ↦
      hzf.add hzφ.lowerSemicontinuousAt
  ext w; rw [mem_hilbertMordukhovichSubdiffReal_iff_toDual hsum_lsc]; constructor
  · intro hw
    have hsub := mem_mordukhovichSubdiffReal_add_of_hasStrictFDerivAt hφ.neg hw
    rw [show (fun z ↦ f z + φ z + (-φ) z) = f from funext fun z ↦ by simp,
      ← toDual_eq_innerSL', ← map_neg, ← map_add] at hsub
    exact Set.mem_add.2 ⟨w + -g, (mem_hilbertMordukhovichSubdiffReal_iff_toDual hf_lsc).2 hsub,
      g, rfl, by abel⟩
  · rintro ⟨w₀, hw₀, _, rfl, rfl⟩
    rw [map_add, toDual_eq_innerSL']
    exact mem_mordukhovichSubdiffReal_add_of_hasStrictFDerivAt hφ
      ((mem_hilbertMordukhovichSubdiffReal_iff_toDual hf_lsc).1 hw₀)

/-- **Nonemptiness of `hilbertMordukhovichSubdiffReal` for locally Lipschitz functions**. -/
theorem nonempty_hilbertMordukhovichSubdiffReal_of_lipschitzOnWith {f : H → ℝ} {K : ℝ≥0}
    {s : Set H} {x : H} (hs : s ∈ 𝓝 x) (hLip : LipschitzOnWith K f s) :
    (hilbertMordukhovichSubdiffReal f x).Nonempty := by
  have hmin : IsLocalMinOn f ({x} : Set H) x :=
    eventually_nhdsWithin_iff.2 (Eventually.of_forall fun z hz ↦ by rw [mem_singleton_iff.1 hz])
  have h0 := zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_lipschitzOnWith
    isAsplundSpace_of_hilbert (mem_singleton x) hmin hs hLip
    ⟨1, zero_lt_one, isClosed_singleton.inter Metric.isClosed_closedBall⟩
  rcases Set.mem_add.1 h0 with ⟨ξ, hξ, _, _, _⟩
  have hf_cont : ∀ᶠ z in 𝓝 x, ContinuousAt f z :=
    Filter.Eventually.mono (interior_mem_nhds.2 hs) fun z hz ↦
      hLip.continuousOn.continuousAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ξ, ?_⟩
  rwa [mem_hilbertMordukhovichSubdiffReal_iff_toDual_of_continuousAt hf_cont,
    LinearIsometryEquiv.apply_symm_apply]

end CompleteHilbertCalculus

/-! ### Norm-Weak Sequential Closed Graph Theorem -/

section NormWeakClosedGraph

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let e := InnerProductSpace.toDual ℝ H
  let x : H := e.symm (Φ.comp e.toLinearIsometry.toContinuousLinearMap)
  have hx : e x = Φ.comp e.toLinearIsometry.toContinuousLinearMap := e.apply_symm_apply _
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  change f x = Φ f
  conv_lhs => rw [← e.apply_symm_apply f]
  change ⟪e.symm f, x⟫_ℝ = Φ f
  rw [real_inner_comm]
  change (e x) (e.symm f) = Φ f
  rw [hx]; exact congrArg Φ (e.apply_symm_apply f)

/-- Every closed ball in a complete real Hilbert space `H` is weakly compact. -/
theorem isCompact_toWeakSpace_closedBall_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) (r : ℝ) :
    IsCompact (toWeakSpace ℝ H '' Metric.closedBall x r) :=
  TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_hilbert x r

/-- In a complete real Hilbert space `H`, `toWeakSpace ℝ H '' (Metric.closedBall x r ∩ Y)` is
metrizable for any norm-closed, convex, norm-separable set `Y`. -/
theorem metrizableSpace_toWeakSpace_closedBall_inter_of_isSeparable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) (r : ℝ)
    {Y : Set H} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hY_sep : TopologicalSpace.IsSeparable Y) :
    TopologicalSpace.MetrizableSpace (toWeakSpace ℝ H '' (Metric.closedBall x r ∩ Y)) :=
  TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact
    (hY_sep.mono inter_subset_right)
    (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert (Metric.isClosed_closedBall.inter hY_closed)
      ((convex_closedBall x r).inter hY_conv)
      (Metric.isBounded_closedBall.subset inter_subset_left))

/-- **Norm-weak sequential closed graph theorem for `hilbertMordukhovichSubdiffReal`**: in a
complete real Hilbert space `H`, if `f : H → ℝ` is `K`-Lipschitz on `s ∈ 𝓝 x`, `xSeq → x` in norm,
`wSeq k ∈ hilbertMordukhovichSubdiffReal f (xSeq k)` for all `k`, and `wSeq ⇀ w` weakly in `H`,
then `w ∈ hilbertMordukhovichSubdiffReal f x`. -/
theorem mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {K : ℝ≥0}
    {s : Set H} {x w : H} {xSeq wSeq : ℕ → H} (hs : s ∈ 𝓝 x) (hLip : LipschitzOnWith K f s)
    (hxSeq : Tendsto xSeq atTop (𝓝 x))
    (hwSeq : ∀ k, wSeq k ∈ hilbertMordukhovichSubdiffReal f (xSeq k))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (wSeq k)) atTop (𝓝 (toWeakSpace ℝ H w))) :
    w ∈ hilbertMordukhovichSubdiffReal f x := by
  obtain ⟨R, hR, hball_s⟩ := Metric.mem_nhds_iff.1 hs
  have hLipB : LipschitzOnWith K f (Metric.ball x R) := hLip.mono hball_s
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hxSeq (R / 2) (half_pos hR)
  let x' : ℕ → H := fun k ↦ xSeq (k + K₀)
  let w' : ℕ → H := fun k ↦ wSeq (k + K₀)
  have hx' : Tendsto x' atTop (𝓝 x) := hxSeq.comp (tendsto_add_atTop_nat K₀)
  have hx'_ball : ∀ k, x' k ∈ Metric.ball x (R / 2) := fun k ↦ hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hw'_mem : ∀ k, w' k ∈ hilbertMordukhovichSubdiffReal f (x' k) := fun k ↦ hwSeq (k + K₀)
  have hw'_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (w' k)) atTop (𝓝 (toWeakSpace ℝ H w)) :=
    hweak.comp (tendsto_add_atTop_nat K₀)
  have hw'_norm : ∀ k, ‖w' k‖ ≤ (K : ℝ) := fun k ↦ norm_le_of_mem_hilbertMordukhovichSubdiffReal
    (Metric.isOpen_ball.mem_nhds ((hx'_ball k).trans (half_lt_self hR))) hLipB (hw'_mem k)
  have hw_norm : ‖w‖ ≤ (K : ℝ) := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hlim : Tendsto (fun k ↦ ⟪w, w' k⟫_ℝ) atTop (𝓝 (‖w‖ ^ 2)) := by
        simpa [real_inner_self_eq_norm_sq] using
          TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw'_weak (innerSL ℝ w)
      have : ‖w‖ ^ 2 ≤ ‖w‖ * (K : ℝ) := le_of_tendsto' hlim fun k ↦
        (real_inner_le_norm w (w' k)).trans (mul_le_mul_of_nonneg_left (hw'_norm k) hw_pos.le)
      nlinarith
  have hinner : ∀ k : ℕ, ∃ (u v : ℕ → H),
      (∀ n, u n ∈ Metric.ball x R) ∧ (∀ n, v n ∈ hilbertFrechetSubdiffReal f (u n)) ∧
      (∀ n, ‖v n‖ ≤ (K : ℝ)) ∧ Tendsto u atTop (𝓝 (x' k)) ∧
      Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f (x' k))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H (w' k))) := fun k ↦ by
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 (hw'_mem k) with ⟨u₀, v₀, hv₀, hu₀, hfu₀, hw₀⟩
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
      (hu₀.eventually (Metric.isOpen_ball.mem_nhds ((hx'_ball k).trans (half_lt_self hR))))
    exact ⟨fun n ↦ u₀ (n + M₀), fun n ↦ v₀ (n + M₀),
      fun n ↦ hM₀ (n + M₀) (Nat.le_add_left M₀ n), fun n ↦ hv₀ (n + M₀),
      fun n ↦ norm_le_of_mem_hilbertFrechetSubdiffReal
        (Metric.isOpen_ball.mem_nhds (hM₀ (n + M₀) (Nat.le_add_left M₀ n))) hLipB (hv₀ (n + M₀)),
      hu₀.comp (tendsto_add_atTop_nat M₀), hfu₀.comp (tendsto_add_atTop_nat M₀),
      hw₀.comp (tendsto_add_atTop_nat M₀)⟩
  choose u v hu_ball hv_mem hv_norm hu_lim hfu_lim hv_weak using hinner
  let enumVec : ℕ ⊕ (ℕ × ℕ) ⊕ Unit → H
    | Sum.inl k => w' k
    | Sum.inr (Sum.inl p) => v p.1 p.2
    | Sum.inr (Sum.inr ()) => w
  let M : Set H := Metric.closedBall (0 : H) (K : ℝ) ∩ closure (Submodule.span ℝ (range enumVec))
  have hM_sep : TopologicalSpace.IsSeparable M :=
    (countable_range enumVec).isSeparable.span.closure.mono inter_subset_right
  have hM_compact : IsCompact (toWeakSpace ℝ H '' M) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert (Metric.isClosed_closedBall.inter isClosed_closure)
      ((convex_closedBall 0 (K : ℝ)).inter (Submodule.span ℝ (range enumVec)).convex.closure)
      (Metric.isBounded_closedBall.subset inter_subset_left)
  have hw_M : w ∈ M := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm,
    subset_closure (Submodule.subset_span ⟨Sum.inr (Sum.inr ()), rfl⟩)⟩
  have hv_M : ∀ k n, v k n ∈ M := fun k n ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm k n,
      subset_closure (Submodule.subset_span ⟨Sum.inr (Sum.inl (k, n)), rfl⟩)⟩
  obtain ⟨φ, _, hφ_inj⟩ := hM_sep.exists_seq_dual_injOn ℝ
  let W := toWeakSpace ℝ H '' M
  have : CompactSpace W := isCompact_iff_compactSpace.mp hM_compact
  let Φ : W → (ℕ → ℝ) := fun z i ↦ φ i ((toWeakSpace ℝ H).symm z.val)
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦
    (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ H) (φ i)).comp continuous_subtypeVal
  have hΦ_emb : Topology.IsClosedEmbedding Φ := hΦ_cont.isClosedEmbedding <| by
    rintro ⟨_, x₁, hx₁, rfl⟩ ⟨_, x₂, hx₂, rfl⟩ h_eq
    exact Subtype.ext (congrArg (toWeakSpace ℝ H)
      (hφ_inj hx₁ hx₂ (funext fun i ↦ by simpa [Φ] using congrFun h_eq i)))
  have hdiag : ∀ k : ℕ, ∃ N : ℕ, dist (u k N) (x' k) < 1 / ((k : ℝ) + 1) ∧
      dist (f (u k N)) (f (x' k)) < 1 / ((k : ℝ) + 1) ∧
      ∀ i ≤ k, |φ i (v k N) - φ i (w' k)| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev₁ := eventually_atTop.2 (Metric.tendsto_atTop.1 (hu_lim k) _ hk)
    have hev₂ := eventually_atTop.2 (Metric.tendsto_atTop.1 (hfu_lim k) _ hk)
    have hev₃ : ∀ i ∈ Finset.range (k + 1),
        ∀ᶠ n in atTop, |φ i (v k n) - φ i (w' k)| < 1 / ((k : ℝ) + 1) := fun i _ ↦
      (eventually_atTop.2 (Metric.tendsto_atTop.1
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 (hv_weak k) (φ i)) _ hk)).mono
        fun _ hn ↦ by rwa [Real.dist_eq] at hn
    obtain ⟨N, hN₁, hN₂, hN₃⟩ :=
      (hev₁.and (hev₂.and ((Filter.eventually_all_finset (Finset.range (k + 1))).2 hev₃))).exists
    exact ⟨N, hN₁, hN₂, fun i hi ↦ hN₃ i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
  choose N hNu hNfu hNφ using hdiag
  have hfx' : Tendsto (fun k ↦ f (x' k)) atTop (𝓝 (f x)) :=
    (hLipB.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).tendsto.comp hx'
  have zW_lim : Tendsto
      (fun k ↦ (⟨toWeakSpace ℝ H (v k (N k)), mem_image_of_mem _ (hv_M k (N k))⟩ : W))
      atTop (𝓝 ⟨toWeakSpace ℝ H w, mem_image_of_mem _ hw_M⟩) := by
    rw [hΦ_emb.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]; intro i
    have hdiff0 : Tendsto (fun k ↦ φ i (v k (N k)) - φ i (w' k)) atTop (𝓝 0) :=
      Metric.tendsto_atTop.2 fun ε hε ↦ by
        obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hε
        refine ⟨max i K₁, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, sub_zero]
        refine (hNφ k i ((le_max_left _ _).trans hk)).trans_le (le_trans ?_ hK₁.le)
        have : K₁ ≤ k := (le_max_right _ _).trans hk; gcongr
    simpa [Φ] using hdiff0.add
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw'_weak (φ i))
  exact mem_hilbertMordukhovichSubdiffReal_iff.2
    ⟨fun k ↦ u k (N k), fun k ↦ v k (N k), fun k ↦ hv_mem k (N k),
      tendsto_of_dist_lt_inv_succ hNu hx', tendsto_of_dist_lt_inv_succ hNfu hfx',
      (continuous_subtypeVal.tendsto _).comp zW_lim⟩

/-- **Norm-weak sequential closed graph theorem for `hilbertMordukhovichNormalCone` on closed
convex sets**. -/
theorem mem_hilbertMordukhovichNormalCone_of_tendsto_norm_weak_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} {x w : H} {xSeq wSeq : ℕ → H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hxS : ∀ k, xSeq k ∈ S)
    (hxSeq : Tendsto xSeq atTop (𝓝 x))
    (hwSeq : ∀ k, wSeq k ∈ hilbertMordukhovichNormalCone S (xSeq k))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (wSeq k)) atTop (𝓝 (toWeakSpace ℝ H w))) :
    w ∈ hilbertMordukhovichNormalCone S x :=
  (mem_hilbertMordukhovichNormalCone_iff_of_convex hS_conv
    (hS_closed.mem_of_tendsto hxSeq (Eventually.of_forall hxS))).2 fun y hy ↦
    inner_sub_nonpos_of_tendsto_norm_weak hxSeq hweak fun k ↦
      (mem_hilbertMordukhovichNormalCone_iff_of_convex hS_conv (hxS k)).1 (hwSeq k) y hy

end NormWeakClosedGraph

/-! ### `[Nontrivial H]` Separation and Sharpness Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On `[Nontrivial H]`, `hilbertFrechetSubdiffReal (fun z ↦ -‖z‖) 0 = ∅`. -/
theorem hilbertFrechetSubdiffReal_neg_norm_zero [Nontrivial H] :
    hilbertFrechetSubdiffReal (fun z : H ↦ -‖z‖) 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv ↦ ?_
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
  let u : H := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv) (1 / 4) (by norm_num))
  let t : ℝ := r / 2
  have ht : 0 < t := half_pos hr
  have hpos := hball (y := t • u) (by
    rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one]
    exact half_lt_self hr)
  have hneg := hball (y := -(t • u)) (by
    rw [dist_eq_norm, sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one]
    exact half_lt_self hr)
  simp only [norm_zero, neg_zero, sub_zero, zero_add, norm_neg, inner_neg_right, inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one] at hpos hneg
  linarith

/-- For any unit vector `u : H` (`‖u‖ = 1`), `-u ∈ hilbertMordukhovichSubdiffReal (fun z ↦ -‖z‖) 0`.
-/
theorem neg_mem_hilbertMordukhovichSubdiffReal_neg_norm_zero {u : H} (hu : ‖u‖ = 1) :
    -u ∈ hilbertMordukhovichSubdiffReal (fun z : H ↦ -‖z‖) 0 := by
  let uSeq : ℕ → H := fun n ↦ (1 / ((n : ℝ) + 1)) • u
  have huSeq_mem : ∀ n, -u ∈ hilbertFrechetSubdiffReal (fun z : H ↦ -‖z‖) (uSeq n) := fun n ↦ by
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hun_norm : ‖uSeq n‖ = 1 / ((n : ℝ) + 1) := by
      rw [norm_smul, Real.norm_of_nonneg hn_pos.le, hu, mul_one]
    have hsq_pos : 0 < ‖uSeq n‖ ^ 2 := by rw [hun_norm]; positivity
    have hderiv : HasFDerivAt (fun z : H ↦ -‖z‖) (innerSL ℝ (-u)) (uSeq n) := by
      have h1 := (hasStrictFDerivAt_norm_sq (uSeq n)).hasFDerivAt.sqrt hsq_pos.ne' |>.fun_neg
      have hfun : (fun z : H ↦ -Real.sqrt (‖z‖ ^ 2)) = fun z : H ↦ -‖z‖ :=
        funext fun z ↦ by rw [Real.sqrt_sq (norm_nonneg z)]
      rw [hfun] at h1
      refine h1.congr_fderiv ?_
      ext d
      simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply,
        innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      rw [Real.sqrt_sq (norm_nonneg (uSeq n)), hun_norm, inner_neg_left,
        show ⟪uSeq n, d⟫_ℝ = (1 / ((n : ℝ) + 1)) * ⟪u, d⟫_ℝ from real_inner_smul_left _ _ _]
      field_simp [hn_pos.ne']
    rw [hderiv.hilbertFrechetSubdiffReal_eq_singleton]; rfl
  have huSeq_lim : Tendsto uSeq atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u
    rwa [zero_smul] at h1
  exact mem_hilbertMordukhovichSubdiffReal_iff.2
    ⟨uSeq, fun _ ↦ -u, huSeq_mem, huSeq_lim,
      (continuous_norm.neg.tendsto 0).comp huSeq_lim, tendsto_const_nhds⟩

variable (H) in
/-- Positive and separation witness on `[Nontrivial H]`: `f z = -‖z‖` is `1`-Lipschitz, has empty
Fréchet subdifferential at `0`, and admits a nonzero vector in
`hilbertMordukhovichSubdiffReal f 0`. -/
theorem exists_nontrivial_hilbertMordukhovichSubdiffReal_strict_superset [Nontrivial H] :
    ∃ (f : H → ℝ) (w : H), LipschitzWith 1 f ∧ hilbertFrechetSubdiffReal f 0 = ∅ ∧
      w ≠ 0 ∧ w ∈ hilbertMordukhovichSubdiffReal f 0 := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
  let u : H := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
  have hlip : LipschitzWith 1 (fun z : H ↦ -‖z‖) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul,
      show -‖x‖ - -‖y‖ = -(‖x‖ - ‖y‖) by ring, abs_neg]
    exact abs_norm_sub_norm_le x y
  refine ⟨fun z ↦ -‖z‖, -u, hlip, hilbertFrechetSubdiffReal_neg_norm_zero, fun h0 ↦ ?_,
    neg_mem_hilbertMordukhovichSubdiffReal_neg_norm_zero hu_norm⟩
  have : ‖-u‖ = 0 := by rw [h0, norm_zero]
  rw [norm_neg, hu_norm] at this; exact one_ne_zero this

/-- For every `x : H`, `hilbertMordukhovichSubdiffReal (fun z ↦ ‖z‖ ^ 2) x = {(2 : ℝ) • x}`. -/
theorem hilbertMordukhovichSubdiffReal_norm_sq (x : H) :
    hilbertMordukhovichSubdiffReal (fun z : H ↦ ‖z‖ ^ 2) x = {(2 : ℝ) • x} := by
  have h : HasStrictFDerivAt (fun z : H ↦ ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
    convert hasStrictFDerivAt_norm_sq x using 1; ext v; simp
  exact h.hilbertMordukhovichSubdiffReal_eq_singleton

variable (H) in
/-- Negative witness on `[Nontrivial H]`: there exist a smooth function `f : H → ℝ` and `x ≠ 0`
such that `0 ∉ hilbertMordukhovichSubdiffReal f x`. -/
theorem exists_nontrivial_not_mem_hilbertMordukhovichSubdiffReal [Nontrivial H] :
    ∃ (f : H → ℝ) (x : H), x ≠ 0 ∧ (0 : H) ∉ hilbertMordukhovichSubdiffReal f x := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨fun z ↦ ‖z‖ ^ 2, x, hx, ?_⟩
  rw [hilbertMordukhovichSubdiffReal_norm_sq, mem_singleton_iff, eq_comm, smul_eq_zero]
  exact not_or_intro two_ne_zero hx

end Witnesses

end VariationalAnalysis
