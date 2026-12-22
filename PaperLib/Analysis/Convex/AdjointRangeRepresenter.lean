/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.LocallyConvex.WeakSpace.RestrictScalars
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Convex Variational Existence and Adjoint-Range Representer Theorems

General Hilbert-space convex variational theory and geometric Hahn–Banach adjoint-range representer
theorems over any `RCLike` scalar field `𝕜`, without finite-dimensionality of the observation space.

## Main declarations

* `InnerProductSpace.isCompact_toWeakSpace_closedBall`: weak compactness of closed Hilbert balls.
* `IsCoordWeaklyContinuous`, `isCoordWeaklyContinuous_def`, `isCoordWeaklyContinuous_iff`,
  `IsCoordWeaklyContinuous.continuous_update`,
  `Continuous.isCoordWeaklyContinuous_of_finiteDimensional`: coordinatewise weak continuity.
* `ConvexOn.continuous_of_bddAbove_nhds`, `ConvexOn.continuous_prod_of_separately_continuous`,
  `ConvexOn.continuous_of_separately_continuous_pi`,
  `ConvexOn.continuous_of_isCoordWeaklyContinuous`: automatic joint continuity of convex
  functionals via Baire category.
* `StrictConvexOn.strictMonoOn_of_monotoneOn`, `StrictConvexOn.comp_norm_hilbert`: strict
  monotonicity and strict convexity of radial penalties on Hilbert spaces.
* `existsUnique_isMinOn_convex_regularized`, `mem_range_adjoint_of_isMinOn_convex_regularized`,
  `existsUnique_isMinOn_and_mem_range_adjoint`, `existsUnique_isMinOn_and_eq_sum_adjoint`:
  existence, uniqueness, and adjoint-range representation of global minimizers.
* `exists_nontrivial_adjoint_range_representer_witness`,
  `not_isCoordWeaklyContinuous_norm_sq_lp`: non-vacuity and infinite-dimensional sharpness
  witnesses.
-/

public section

open Filter Function Metric Set Topology
open scoped InnerProductSpace ENNReal

/-! ### Weak compactness of closed balls in Hilbert spaces -/

namespace InnerProductSpace

/-- Every closed ball in a complete inner product space over an `RCLike` field is compact in the
weak topology `WeakSpace 𝕜 H`. -/
theorem isCompact_toWeakSpace_closedBall {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (x : H) (r : ℝ) :
    IsCompact (toWeakSpace 𝕜 H '' Metric.closedBall x r) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact TauCeti.isCompact_toWeakSpace_closedBall
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace x r

end InnerProductSpace

/-! ### Coordinatewise weak continuity -/

section CoordWeaklyContinuous

variable {ι : Type*} [DecidableEq ι] (𝕜 : Type*) [RCLike 𝕜]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A real-valued functional `Q : (ι → Y) → ℝ` is coordinatewise weakly continuous if, for every
coordinate `i : ι` and every basepoint `u : ι → Y`, the slice
`y ↦ Q (Function.update u i y)` is continuous for the weak topology `WeakSpace 𝕜 Y`. -/
def IsCoordWeaklyContinuous (Q : (ι → Y) → ℝ) : Prop :=
  ∀ (i : ι) (u : ι → Y),
    Continuous (fun y : WeakSpace 𝕜 Y ↦ Q (Function.update u i ((toWeakSpace 𝕜 Y).symm y)))

/-- Definitional characterization of `IsCoordWeaklyContinuous`. -/
theorem isCoordWeaklyContinuous_def (Q : (ι → Y) → ℝ) :
    IsCoordWeaklyContinuous 𝕜 Q ↔
      ∀ (i : ι) (u : ι → Y),
        Continuous (fun y : WeakSpace 𝕜 Y ↦ Q (Function.update u i ((toWeakSpace 𝕜 Y).symm y))) :=
  Iff.rfl

/-- Simp characterization of `IsCoordWeaklyContinuous`. -/
@[simp, grind =]
theorem isCoordWeaklyContinuous_iff {Q : (ι → Y) → ℝ} :
    IsCoordWeaklyContinuous 𝕜 Q ↔
      ∀ (i : ι) (u : ι → Y),
        Continuous (fun y : WeakSpace 𝕜 Y ↦ Q (Function.update u i ((toWeakSpace 𝕜 Y).symm y))) :=
  Iff.rfl

/-- A coordinatewise weakly continuous functional is norm-continuous in each coordinate. -/
theorem IsCoordWeaklyContinuous.continuous_update {Q : (ι → Y) → ℝ}
    (hQ : IsCoordWeaklyContinuous 𝕜 Q) (i : ι) (u : ι → Y) :
    Continuous (fun y : Y ↦ Q (Function.update u i y)) :=
  ((hQ i u).comp (toWeakSpaceCLM 𝕜 Y).continuous).congr fun y ↦ by
    simp only [Function.comp_apply, toWeakSpaceCLM_apply, LinearEquiv.symm_apply_apply]

/-- Constant functionals are coordinatewise weakly continuous. -/
theorem isCoordWeaklyContinuous_const (c : ℝ) :
    IsCoordWeaklyContinuous (ι := ι) (Y := Y) 𝕜 (fun _ ↦ c) := fun _ _ ↦ continuous_const

/-- The sum of two coordinatewise weakly continuous functionals is coordinatewise weakly
continuous. -/
theorem IsCoordWeaklyContinuous.add {Q₁ Q₂ : (ι → Y) → ℝ}
    (h₁ : IsCoordWeaklyContinuous 𝕜 Q₁) (h₂ : IsCoordWeaklyContinuous 𝕜 Q₂) :
    IsCoordWeaklyContinuous 𝕜 (fun u ↦ Q₁ u + Q₂ u) := fun i u ↦ (h₁ i u).add (h₂ i u)

/-- A scalar multiple of a coordinatewise weakly continuous functional is coordinatewise weakly
continuous. -/
theorem IsCoordWeaklyContinuous.const_mul {Q : (ι → Y) → ℝ}
    (hQ : IsCoordWeaklyContinuous 𝕜 Q) (c : ℝ) :
    IsCoordWeaklyContinuous 𝕜 (fun u ↦ c * Q u) := fun i u ↦ continuous_const.mul (hQ i u)

private lemma continuous_toWeakSpace_symm_of_finiteDimensional [FiniteDimensional 𝕜 Y] :
    Continuous ((toWeakSpace 𝕜 Y).symm : WeakSpace 𝕜 Y → Y) := by
  let b := Module.finBasis 𝕜 Y
  have hcoord : ∀ j,
      Continuous (fun w : WeakSpace 𝕜 Y ↦ b.equivFun ((toWeakSpace 𝕜 Y).symm w) j) := fun j ↦
    continuous_iff_continuousAt.mpr fun w ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (by simpa only [LinearEquiv.apply_symm_apply] using
          (continuous_id' : Continuous (fun v : WeakSpace 𝕜 Y ↦ v)).tendsto w))
        (b.coord j).toContinuousLinearMap
  exact ((LinearMap.continuous_of_finiteDimensional b.equivFun.symm.toLinearMap).comp
    (continuous_pi hcoord)).congr fun w ↦ by simp

/-- On a finite-dimensional normed space `Y` over `𝕜`, norm continuity of `Q : (ι → Y) → ℝ` implies
coordinatewise weak continuity. -/
theorem Continuous.isCoordWeaklyContinuous_of_finiteDimensional [FiniteDimensional 𝕜 Y]
    {Q : (ι → Y) → ℝ} (hQ : Continuous Q) :
    IsCoordWeaklyContinuous 𝕜 Q := fun i u ↦
  hQ.comp ((show Continuous (fun y : Y ↦ Function.update u i y) from continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simpa only [Function.update_self] using (continuous_id' : Continuous (fun y : Y ↦ y))
    · simp [Function.update_of_ne hji, continuous_const]).comp
      (continuous_toWeakSpace_symm_of_finiteDimensional 𝕜))

end CoordWeaklyContinuous

/-! ### Continuity of convex functionals from local upper bounds and separate continuity -/

namespace ConvexOn

private lemma continuousAt_of_forall_ball_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E} {δ M : ℝ} (hδ : 0 < δ)
    (hM : ∀ y ∈ Metric.ball x δ, f y ≤ M) : ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C : ℝ := M - f x
  have hC : 0 ≤ C := sub_nonneg.mpr (hM x (Metric.mem_ball_self hδ))
  set t : ℝ := min 1 (ε / (2 * (C + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
  have htC : t * C < ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hC).trans_lt
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)
  refine ⟨t * δ, mul_pos ht_pos hδ, fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hinv_lt : t⁻¹ * ‖z - x‖ < δ := (inv_mul_lt_iff₀ ht_pos).mpr (by rwa [dist_eq_norm] at hz)
  have hupper : f z - f x < ε := by
    have hw₁ : f (x + t⁻¹ • (z - x)) ≤ M := hM _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos)]; exact hinv_lt)
    have hcomb : (1 - t) • x + t • (x + t⁻¹ • (z - x)) = z := by
      simp only [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, sub_smul]; abel
    have hconv := @hf.2 x (mem_univ x) (x + t⁻¹ • (z - x)) (mem_univ _) (1 - t) t
      (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (by ring)
    rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv; nlinarith
  have hlower : -ε < f z - f x := by
    have hw₂ : f (x - t⁻¹ • (z - x)) ≤ M := hM _ (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]; exact hinv_lt)
    have h1t : 0 < 1 + t := by linarith
    have hcomb : (1 / (1 + t)) • z + (t / (1 + t)) • (x - t⁻¹ • (z - x)) = x := by
      have hsum : (1 / (1 + t)) + (t / (1 + t)) = 1 := by field_simp
      have hzero : (1 / (1 + t)) - (t / (1 + t)) * t⁻¹ = 0 := by field_simp [ht_pos.ne']; ring
      have h1 : (1 / (1 + t)) • z + (t / (1 + t)) • (x - t⁻¹ • (z - x)) =
          ((1 / (1 + t)) + (t / (1 + t))) • x +
            ((1 / (1 + t)) - (t / (1 + t)) * t⁻¹) • (z - x) := by
        rw [smul_sub, smul_smul, add_smul, sub_smul, smul_sub, smul_sub]; abel
      rw [h1, hsum, hzero, one_smul, zero_smul, add_zero]
    have hconv := @hf.2 z (mem_univ z) (x - t⁻¹ • (z - x)) (mem_univ _) (1 / (1 + t)) (t / (1 + t))
      (div_nonneg zero_le_one h1t.le) (div_nonneg ht_pos.le h1t.le) (by field_simp)
    rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv h1t.le
    have hlhs : (1 + t) * (1 / (1 + t) * f z + t / (1 + t) * f (x - t⁻¹ • (z - x))) =
        f z + t * f (x - t⁻¹ • (z - x)) := by field_simp [h1t.ne']
    nlinarith
  exact ⟨hlower, hupper⟩

/-- A convex real-valued functional on a real normed space that is bounded above on a neighborhood
of some point `x₀` is continuous everywhere. -/
theorem continuous_of_bddAbove_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : ∃ x₀ : E, ∃ U ∈ 𝓝 x₀, BddAbove (f '' U)) : Continuous f := by
  obtain ⟨x₀, U, hU, M, hM⟩ := hbdd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine continuous_iff_continuousAt.mpr fun x ↦
    hf.continuousAt_of_forall_ball_le (δ := r / 2)
      (M := (1 / 2 : ℝ) * f ((2 : ℝ) • x - x₀) + (1 / 2 : ℝ) * M) (half_pos hr) fun z hz ↦ ?_
  have hwM : f (x₀ + (2 : ℝ) • (z - x)) ≤ M := hM ⟨_, hball (by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_ofNat]; linarith), rfl⟩
  have hcomb : (1 / 2 : ℝ) • ((2 : ℝ) • x - x₀) + (1 / 2 : ℝ) • (x₀ + (2 : ℝ) • (z - x)) = z := by
    simp only [smul_sub, smul_add, smul_smul]; norm_num; abel
  have hconv := @hf.2 ((2 : ℝ) • x - x₀) (mem_univ _) (x₀ + (2 : ℝ) • (z - x)) (mem_univ _)
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv; linarith

/-- A convex real-valued functional on the product `E × F` of a real Banach space `E` and a real
normed space `F` that is separately continuous in each variable is jointly continuous. -/
theorem continuous_prod_of_separately_continuous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : E × F → ℝ} (hQ : ConvexOn ℝ Set.univ Q)
    (hE : ∀ y : F, Continuous (fun x : E ↦ Q (x, y)))
    (hF : ∀ x : E, Continuous (fun y : F ↦ Q (x, y))) : Continuous Q := by
  let A : ℕ × ℕ → Set E := fun p ↦
    {x : E | ∀ y ∈ Metric.closedBall (0 : F) (1 / ((p.1 : ℝ) + 1)), Q (x, y) ≤ (p.2 : ℝ)}
  have hclosed : ∀ p : ℕ × ℕ, IsClosed (A p) := fun p ↦ by
    have hEq : A p = ⋂ y ∈ Metric.closedBall (0 : F) (1 / ((p.1 : ℝ) + 1)),
        {x : E | Q (x, y) ≤ (p.2 : ℝ)} := by ext x; simp [A]
    rw [hEq]; exact isClosed_biInter fun y _ ↦ isClosed_le (hE y) continuous_const
  have hcover : (⋃ p : ℕ × ℕ, A p) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hF x).continuousAt 1 zero_lt_one
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨n, hn⟩ := exists_nat_ge (Q (x, 0) + 1)
    refine ⟨(k, n), fun y hy ↦ ?_⟩
    have hdist : |Q (x, y) - Q (x, 0)| < 1 := by
      simpa [Real.dist_eq] using hball ((Metric.mem_closedBall.mp hy).trans_lt hk)
    linarith [(abs_lt.mp hdist).2]
  obtain ⟨p, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  refine hQ.continuous_of_bddAbove_nhds ⟨(x₀, 0),
    A p ×ˢ Metric.closedBall (0 : F) (1 / ((p.1 : ℝ) + 1)), ?_, p.2, ?_⟩
  · exact prod_mem_nhds (mem_interior_iff_mem_nhds.mp hx₀)
      (Metric.closedBall_mem_nhds 0 (by positivity))
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact hx y hy

private lemma continuous_of_separately_continuous_fin {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    ∀ {n : ℕ} {Q : (Fin n → Y) → ℝ}, ConvexOn ℝ Set.univ Q →
      (∀ (i : Fin n) (u : Fin n → Y), Continuous (fun y : Y ↦ Q (Function.update u i y))) →
      Continuous Q
  | 0, _, _, _ => continuous_of_discreteTopology
  | n + 1, Q, hQ_conv, hQ_sep => by
    let cons : Y × (Fin n → Y) → (Fin (n + 1) → Y) := fun p ↦ Fin.cons p.1 p.2
    have hcons_lin : ∀ (a b : ℝ) p q, cons (a • p + b • q) = a • cons p + b • cons q :=
      fun _ _ _ _ ↦ by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    have hQ'_conv : ConvexOn ℝ Set.univ (fun p ↦ Q (cons p)) :=
      ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
        simpa only [hcons_lin] using hQ_conv.2 (mem_univ (cons p)) (mem_univ (cons q)) ha hb hab⟩
    have hE : ∀ v : Fin n → Y, Continuous (fun y : Y ↦ Q (cons (y, v))) := fun v ↦
      (hQ_sep 0 (cons (0, v))).congr fun y ↦ congrArg Q (by
        ext j; refine Fin.cases (by simp [cons]) (fun _ ↦ by simp [cons]) j)
    have hF : ∀ y : Y, Continuous (fun v : Fin n → Y ↦ Q (cons (y, v))) := fun y ↦
      continuous_of_separately_continuous_fin (n := n)
        ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ by
          have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
          have hlin : cons (y, a • v₁ + b • v₂) = a • cons (y, v₁) + b • cons (y, v₂) := by
            ext j; refine Fin.cases (by simp [cons, hy]) (fun _ ↦ rfl) j
          simpa only [hlin] using hQ_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
        fun i v ↦ (hQ_sep i.succ (cons (y, v))).congr fun w ↦ congrArg Q (by
          ext j; refine Fin.cases (by simp [cons, Function.update_of_ne (Fin.succ_ne_zero i).symm])
            (fun k ↦ by
              by_cases hki : k = i
              · subst hki; simp [cons]
              · simp [cons, Function.update_of_ne hki,
                  Function.update_of_ne (fun h ↦ hki (Fin.succ_injective _ h))]) j)
    exact ((hQ'_conv.continuous_prod_of_separately_continuous hE hF).comp
      ((continuous_apply 0).prodMk (continuous_pi fun k ↦ continuous_apply k.succ))).congr
      fun u ↦ congrArg Q (by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j)

/-- A convex real-valued functional on a finite product `ι → Y` of real Banach spaces that is
separately continuous in each coordinate is jointly continuous. -/
theorem continuous_of_separately_continuous_pi {ι Y : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {Q : (ι → Y) → ℝ}
    (hQ : ConvexOn ℝ Set.univ Q)
    (hsep : ∀ (i : ι) (u : ι → Y), Continuous (fun y : Y ↦ Q (Function.update u i y))) :
    Continuous Q := by
  have : Fintype ι := Fintype.ofFinite ι
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : (Fin (Fintype.card ι) → Y) → (ι → Y) := fun v i ↦ v (σ i)
  refine ((continuous_of_separately_continuous_fin (Q := fun v ↦ Q (e v))
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ hQ.2 (mem_univ (e u)) (mem_univ (e v)) ha hb hab⟩
    fun j v ↦ (hsep (σ.symm j) (e v)).congr fun y ↦ congrArg Q (by
      ext i; by_cases hi : i = σ.symm j
      · subst hi; simp [e]
      · simp [e, Function.update_of_ne hi,
          Function.update_of_ne (fun h ↦ hi (σ.symm_apply_eq.mpr h.symm).symm)])).comp
    (continuous_pi fun j ↦ continuous_apply (σ.symm j))).congr
    fun u ↦ congrArg Q (by ext i; simp [e])

/-- A convex real-valued functional on a finite product `ι → Y` of Banach spaces over an `RCLike`
field `𝕜` that is coordinatewise weakly continuous is jointly norm-continuous. -/
theorem continuous_of_isCoordWeaklyContinuous {ι 𝕜 Y : Type*} [Finite ι] [DecidableEq ι]
    [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q : (ι → Y) → ℝ} (hQ : ConvexOn ℝ Set.univ Q) (hweak : IsCoordWeaklyContinuous 𝕜 Q) :
    Continuous Q :=
  hQ.continuous_of_separately_continuous_pi fun i u ↦ hweak.continuous_update 𝕜 i u

end ConvexOn

/-! ### Strict monotonicity and strict convexity of radial penalties on Hilbert spaces -/

namespace StrictConvexOn

/-- A monotone strictly convex real function on `[a, ∞)` is strictly increasing on `[a, ∞)`. -/
theorem strictMonoOn_of_monotoneOn {a : ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ (Set.Ici a) φ) (hmono : MonotoneOn φ (Set.Ici a)) :
    StrictMonoOn φ (Set.Ici a) := by
  intro x hx y hy hxy
  have hle : φ x ≤ φ ((x + y) / 2) :=
    hmono hx (by rw [mem_Ici] at hx hy ⊢; linarith) (by linarith)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (x + y) / 2 := by simp only [smul_eq_mul]; ring
  have hsc := hφ.2 hx hy hxy.ne (by positivity : (0 : ℝ) < 1 / 2)
    (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hmid] at hsc; simp only [smul_eq_mul] at hsc; linarith

/-- On an inner product space over an `RCLike` field, composing a strictly increasing strictly
convex function `φ` on `[0, ∞)` with the norm yields a strictly convex functional on `H`. -/
theorem comp_norm_hilbert {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] {φ : ℝ → ℝ}
    (hφ_sc : StrictConvexOn ℝ (Set.Ici 0) φ) (hφ_mono : StrictMonoOn φ (Set.Ici 0)) :
    StrictConvexOn ℝ Set.univ (fun f : H ↦ φ ‖f‖) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le])
  have hab_nonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ :=
    add_nonneg (mul_nonneg ha.le (norm_nonneg x)) (mul_nonneg hb.le (norm_nonneg y))
  rcases htri.lt_or_eq with hlt | heq
  · exact (hφ_mono (norm_nonneg _) hab_nonneg hlt).trans_le <| by
      simpa only [smul_eq_mul] using
        hφ_sc.convexOn.2 (norm_nonneg x) (norm_nonneg y) ha.le hb.le hab
  · have hneq : ‖x‖ ≠ ‖y‖ := by
      intro hnorm_eq
      have hsq : ‖a • x + b • y‖ ^ 2 = (a * ‖x‖ + b * ‖y‖) ^ 2 := congrArg (· ^ 2) heq
      rw [norm_add_sq (𝕜 := 𝕜), norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, ← algebraMap_smul 𝕜 a x, ← algebraMap_smul 𝕜 b y,
        inner_smul_left, inner_smul_right] at hsq
      have hre : RCLike.re ((starRingEnd 𝕜) (algebraMap ℝ 𝕜 a) * (algebraMap ℝ 𝕜 b * ⟪x, y⟫_𝕜)) =
          a * b * RCLike.re ⟪x, y⟫_𝕜 := by
        simp only [RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, ← mul_assoc,
          ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
      rw [hre] at hsq
      have hinner : RCLike.re ⟪x, y⟫_𝕜 = ‖x‖ * ‖y‖ := by
        have hab_pos : 0 < a * b := mul_pos ha hb; nlinarith
      have hdiff : ‖x - y‖ ^ 2 = 0 := by rw [norm_sub_sq (𝕜 := 𝕜), hinner, hnorm_eq]; ring
      exact hxy (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
    change φ ‖a • x + b • y‖ < a * φ ‖x‖ + b * φ ‖y‖
    rw [heq]
    simpa only [smul_eq_mul] using hφ_sc.2 (norm_nonneg x) (norm_nonneg y) hneq ha hb hab

end StrictConvexOn

/-! ### Existence, uniqueness, and Hahn–Banach adjoint-range representer theorems -/

section Representer

private lemma convexOn_comp_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ) (hφ_mono : MonotoneOn φ (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (fun f : E ↦ φ ‖f‖) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hab0 : 0 ≤ a * ‖x‖ + b * ‖y‖ :=
      add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))
    exact (hφ_mono (norm_nonneg _) hab0 htri).trans <| by
      simpa only [smul_eq_mul] using hφ_conv.2 (norm_nonneg x) (norm_nonneg y) ha hb hab⟩

private lemma convexOn_comp_clm {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] (L : E →L[𝕜] F) {Q : F → ℝ}
    (hQ : ConvexOn ℝ Set.univ Q) : ConvexOn ℝ Set.univ (fun x : E ↦ Q (L x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hlin : L (a • x + b • y) = a • L x + b • L y := by
      rw [map_add, ← algebraMap_smul 𝕜 a x, ← algebraMap_smul 𝕜 b y, map_smul, map_smul,
        algebraMap_smul 𝕜 a (L x), algebraMap_smul 𝕜 b (L y)]
    simpa only [hlin] using hQ.2 (mem_univ (L x)) (mem_univ (L y)) ha hb hab⟩

/-- **Existence and uniqueness for convex regularized variational problems.** Let `T : H →L[𝕜] Z`
be a bounded linear operator from a complete inner product space `H` over `𝕜` to a normed space
`Z`, let `Q : Z → ℝ` be convex, continuous, and bounded below, let `lam > 0`, and let `φ : ℝ → ℝ`
be monotone, strictly convex on `[0, ∞)`, and coercive (`φ r → +∞` as `r → +∞`). Then the
regularized functional `f ↦ Q (T f) + lam * φ ‖f‖` attains a unique global minimum on `H`. -/
theorem existsUnique_isMinOn_convex_regularized {𝕜 H Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedSpace ℝ Z]
    [IsScalarTower ℝ 𝕜 Z] (T : H →L[𝕜] Z) {Q : Z → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ Q) (hQ_cont : Continuous Q) (hQ_bdd : BddBelow (Set.range Q))
    {lam : ℝ} (hlam : 0 < lam) {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_sc : StrictConvexOn ℝ (Set.Ici 0) φ)
    (hφ_coerc : Tendsto φ atTop atTop) :
    ∃! f₀ : H, IsMinOn (fun f : H ↦ Q (T f) + lam * φ ‖f‖) Set.univ f₀ := by
  let J : H → ℝ := fun f ↦ Q (T f) + lam * φ ‖f‖
  have hpen_sc : StrictConvexOn ℝ Set.univ (fun f : H ↦ lam * φ ‖f‖) := by
    have h1 := hφ_sc.comp_norm_hilbert (𝕜 := 𝕜) (H := H)
      (hφ_sc.strictMonoOn_of_monotoneOn hφ_mono)
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlt := h1.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢; nlinarith
  have hJ_sc : StrictConvexOn ℝ Set.univ J :=
    (convexOn_comp_clm T hQ_conv).add_strictConvexOn hpen_sc
  have hJ_cont : Continuous J :=
    (hQ_cont.comp T.continuous).add (continuous_const.mul
      ((hφ_sc.convexOn.continuousOn_Ici_of_monotoneOn hφ_mono).comp_continuous
        continuous_norm fun _ ↦ norm_nonneg _))
  have hJ_wlsc : LowerSemicontinuous (fun u : WeakSpace 𝕜 H ↦ J ((toWeakSpace 𝕜 H).symm u)) :=
    hJ_sc.convexOn.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      hJ_cont.lowerSemicontinuous
  obtain ⟨M, hM⟩ := hQ_bdd
  obtain ⟨R₀, hR₀⟩ := (tendsto_atTop_atTop.mp hφ_coerc) ((J 0 - M) / lam + 1)
  set R : ℝ := max 0 R₀
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hcoerc : ∀ f : H, R < ‖f‖ → J 0 < J f := fun f hf ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hR₀ ‖f‖ ((le_max_right 0 R₀).trans hf.le)) hlam.le
    have hsimpl : lam * ((J 0 - M) / lam + 1) = J 0 - M + lam := by field_simp [hlam.ne']
    have hQf : M ≤ Q (T f) := hM ⟨T f, rfl⟩
    change J 0 < Q (T f) + lam * φ ‖f‖; linarith
  let K : Set (WeakSpace 𝕜 H) := toWeakSpace 𝕜 H '' Metric.closedBall (0 : H) R
  have hK_ne : K.Nonempty := ⟨toWeakSpace 𝕜 H 0, 0, Metric.mem_closedBall_self hR_nonneg, rfl⟩
  obtain ⟨u₀, ⟨f₀, _, rfl⟩, hu₀_min⟩ :=
    (hJ_wlsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne
      (InnerProductSpace.isCompact_toWeakSpace_closedBall 0 R)
  have hf₀_min : IsMinOn J Set.univ f₀ := fun f _ ↦ by
    change J f₀ ≤ J f
    by_cases hf : ‖f‖ ≤ R
    · have h := hu₀_min ⟨f, by simpa [Metric.mem_closedBall, dist_zero_right] using hf, rfl⟩
      simpa only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] using h
    · push Not at hf
      have hf₀0 : J f₀ ≤ J 0 := by
        simpa only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] using
          hu₀_min ⟨0, Metric.mem_closedBall_self hR_nonneg, rfl⟩
      exact hf₀0.trans (hcoerc f hf).le
  refine ⟨f₀, hf₀_min, fun f₁ hf₁_min ↦ ?_⟩
  by_contra hne
  have hhalf : J ((1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₀) <
      (1 / 2 : ℝ) * J f₁ + (1 / 2 : ℝ) * J f₀ := by
    simpa only [smul_eq_mul] using
      hJ_sc.2 (mem_univ f₁) (mem_univ f₀) hne (by positivity) (by positivity) (by norm_num)
  have h1 : J f₀ ≤ J f₁ := hf₀_min (mem_univ f₁)
  have h2 : J f₁ ≤ J f₀ := hf₁_min (mem_univ f₀)
  have h3 : J f₀ ≤ J ((1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₀) := hf₀_min (mem_univ _)
  linarith

/-- **Hahn–Banach adjoint-range representer theorem.** Let `T : H →L[𝕜] Z` be a bounded linear
operator between complete inner product spaces over `𝕜`, let `Q : Z → ℝ` be convex and continuous,
let `lam > 0`, and let `φ : ℝ → ℝ` be convex and strictly increasing on `[0, ∞)`. Then every
global minimizer `f₀ : H` of `f ↦ Q (T f) + lam * φ ‖f‖` lies in
`LinearMap.range T.adjoint.toLinearMap`. -/
theorem mem_range_adjoint_of_isMinOn_convex_regularized {𝕜 H Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [NormedSpace ℝ Z]
    [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z] (T : H →L[𝕜] Z) {Q : Z → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ Q) (hQ_cont : Continuous Q)
    {lam : ℝ} (hlam : 0 < lam) {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    {f₀ : H} (hf₀ : IsMinOn (fun f : H ↦ Q (T f) + lam * φ ‖f‖) Set.univ f₀) :
    f₀ ∈ LinearMap.range T.adjoint.toLinearMap := by
  set m : ℝ := Q (T f₀) + lam * φ ‖f₀‖
  let A : Set (Z × ℝ) := {p | Q p.1 + p.2 < m}
  let B : Set (Z × ℝ) := {p | ∃ f : H, p.1 = T f ∧ lam * φ ‖f‖ ≤ p.2}
  have hA_open : IsOpen A :=
    isOpen_lt ((hQ_cont.comp continuous_fst).add continuous_snd) continuous_const
  have hA_conv : Convex ℝ A := fun p hp q hq a b ha hb hab ↦ by
    have hQp := hQ_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    have hp' : Q p.1 + p.2 < m := hp; have hq' : Q q.1 + q.2 < m := hq
    change Q (a • p.1 + b • q.1) + (a * p.2 + b * q.2) < m
    simp only [smul_eq_mul] at hQp
    have hcomb : a * (Q p.1 + p.2) + b * (Q q.1 + q.2) < m := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · linarith [mul_lt_mul_of_pos_left hp' ha', mul_le_mul_of_nonneg_left hq'.le hb,
          show a * m + b * m = m by rw [← add_mul, hab, one_mul]]
    linarith
  have hpen_conv : ConvexOn ℝ Set.univ (fun f : H ↦ lam * φ ‖f‖) :=
    (convexOn_comp_norm hφ_conv hφ_mono.monotoneOn).smul hlam.le
  have hB_conv : Convex ℝ B := by
    rintro p ⟨f₁, hf₁, hle₁⟩ q ⟨f₂, hf₂, hle₂⟩ a b ha hb hab
    refine ⟨a • f₁ + b • f₂, ?_, ?_⟩
    · change a • p.1 + b • q.1 = T (a • f₁ + b • f₂)
      rw [map_add, ← algebraMap_smul 𝕜 a f₁, ← algebraMap_smul 𝕜 b f₂, map_smul, map_smul,
        algebraMap_smul 𝕜 a (T f₁), algebraMap_smul 𝕜 b (T f₂), hf₁, hf₂]
    · have hconv := hpen_conv.2 (mem_univ f₁) (mem_univ f₂) ha hb hab
      change lam * φ ‖a • f₁ + b • f₂‖ ≤ a * p.2 + b * q.2
      simp only [smul_eq_mul] at hconv; nlinarith
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun p hpA ⟨f, hf1, hf2⟩ ↦ by
    have hmin : m ≤ Q (T f) + lam * φ ‖f‖ := hf₀ (mem_univ f)
    have hpA' : Q p.1 + p.2 < m := hpA; rw [hf1] at hpA'; linarith
  obtain ⟨L, c, hLA, hLB⟩ := geometric_hahn_banach_open hA_conv hA_open hB_conv hdisj
  let ψ : StrongDual ℝ Z := L.comp (ContinuousLinearMap.inl ℝ Z ℝ)
  set α : ℝ := L (0, 1)
  have hL_split : ∀ (z : Z) (t : ℝ), L (z, t) = ψ z + α * t := fun z t ↦ by
    have hdecomp : (z, t) = (z, (0 : ℝ)) + t • ((0 : Z), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]; rfl
  have hLB₀ : c ≤ ψ (T f₀) + α * (lam * φ ‖f₀‖) := by
    simpa only [hL_split] using hLB (T f₀, lam * φ ‖f₀‖) ⟨f₀, rfl, le_rfl⟩
  have hLA_eps : ∀ ε : ℝ, 0 < ε → ψ (T f₀) + α * (lam * φ ‖f₀‖ - ε) < c := fun ε hε ↦ by
    simpa only [hL_split] using hLA (T f₀, lam * φ ‖f₀‖ - ε) (by change Q (T f₀) + _ < m; linarith)
  have hα_pos : 0 < α := by have := hLA_eps 1 zero_lt_one; linarith
  have hL_eq : ψ (T f₀) + α * (lam * φ ‖f₀‖) ≤ c := le_of_forall_pos_lt_add fun δ hδ ↦ by
    have := hLA_eps (δ / α) (div_pos hδ hα_pos)
    have : α * (δ / α) = δ := mul_div_cancel₀ δ hα_pos.ne'; linarith
  let ψ' : StrongDual ℝ Z := (-α⁻¹) • ψ
  let w : Z := (InnerProductSpace.toDual 𝕜 Z).symm (ψ'.extendRCLike (𝕜 := 𝕜))
  let v : H := T.adjoint w
  have hopt : ∀ f : H,
      lam * φ ‖f₀‖ - RCLike.re ⟪v, f₀⟫_𝕜 ≤ lam * φ ‖f‖ - RCLike.re ⟪v, f⟫_𝕜 := fun f ↦ by
    have hcmp : ψ (T f₀) + α * (lam * φ ‖f₀‖) ≤ ψ (T f) + α * (lam * φ ‖f‖) :=
      hL_eq.trans (by simpa only [hL_split] using hLB (T f, lam * φ ‖f‖) ⟨f, rfl, le_rfl⟩)
    have hinner_eq : ∀ g : H, RCLike.re ⟪v, g⟫_𝕜 = -α⁻¹ * ψ (T g) := fun g ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h := DFunLike.congr_fun
        ((InnerProductSpace.toDual 𝕜 Z).apply_symm_apply (ψ'.extendRCLike (𝕜 := 𝕜))) (T g)
      have hre : RCLike.re ⟪w, T g⟫_𝕜 = RCLike.re ((ψ'.extendRCLike (𝕜 := 𝕜)) (T g)) := by
        simpa only [InnerProductSpace.toDual_apply_apply] using congrArg RCLike.re h
      rw [hre]; simp [ψ']
    rw [hinner_eq f₀, hinner_eq f]
    have hdiv := mul_le_mul_of_nonneg_left hcmp (inv_pos.mpr hα_pos).le
    have hcancel : α⁻¹ * α = 1 := inv_mul_cancel₀ hα_pos.ne'
    rw [mul_add, ← mul_assoc, hcancel, one_mul, mul_add, ← mul_assoc, hcancel, one_mul] at hdiv
    linarith
  by_cases hv : v = 0
  · have h0 := hopt 0
    simp only [hv, inner_zero_left, map_zero, sub_zero, norm_zero] at h0
    have hnorm0 : ‖f₀‖ = 0 := by
      by_contra hne
      exact not_lt_of_ge (le_of_mul_le_mul_left h0 hlam) (hφ_mono (le_refl 0) (norm_nonneg f₀)
        (lt_of_le_of_ne (norm_nonneg f₀) (Ne.symm hne)))
    exact ⟨0, by rw [map_zero, norm_eq_zero.mp hnorm0]⟩
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set r : ℝ := ‖f₀‖ / ‖v‖
    have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg f₀) hv_pos.le
    let f₁ : H := (r : 𝕜) • v
    have hf₁_norm : ‖f₁‖ = ‖f₀‖ := by
      simp only [f₁, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hr_nonneg, r]
      exact div_mul_cancel₀ ‖f₀‖ hv_pos.ne'
    have hf₁_inner : RCLike.re ⟪v, f₁⟫_𝕜 = ‖f₀‖ * ‖v‖ := by
      simp only [f₁, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re, r]; field_simp [hv_pos.ne']
    have hcs : ‖f₀‖ * ‖v‖ ≤ RCLike.re ⟪v, f₀⟫_𝕜 := by
      have h1 := hopt f₁; rw [hf₁_norm, hf₁_inner] at h1; linarith
    have hdiff_sq : ‖f₀ - f₁‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hf₁_norm]
      have hcross : RCLike.re ⟪f₀, f₁⟫_𝕜 = r * RCLike.re ⟪v, f₀⟫_𝕜 := by
        rw [← inner_conj_symm f₀ f₁, RCLike.conj_re]
        simp only [f₁, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      have hmul : r * (‖f₀‖ * ‖v‖) = ‖f₀‖ ^ 2 := by dsimp only [r]; field_simp [hv_pos.ne']
      rw [hcross]; nlinarith
    have hf₀_eq : f₀ = f₁ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))))
    exact ⟨(r : 𝕜) • w, by change T.adjoint ((r : 𝕜) • w) = f₀; rw [map_smul, hf₀_eq]⟩

/-- **Combined existence, uniqueness, and adjoint-range representer theorem.** Under the hypotheses
of `existsUnique_isMinOn_convex_regularized` with a complete inner product codomain `Z`, there
exists a unique global minimizer `f₀ : H` of `f ↦ Q (T f) + lam * φ ‖f‖`, and `f₀` lies in
`LinearMap.range T.adjoint.toLinearMap`. -/
theorem existsUnique_isMinOn_and_mem_range_adjoint {𝕜 H Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [NormedSpace ℝ Z]
    [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z] (T : H →L[𝕜] Z) {Q : Z → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ Q) (hQ_cont : Continuous Q) (hQ_bdd : BddBelow (Set.range Q))
    {lam : ℝ} (hlam : 0 < lam) {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_sc : StrictConvexOn ℝ (Set.Ici 0) φ)
    (hφ_coerc : Tendsto φ atTop atTop) :
    ∃! f₀ : H, IsMinOn (fun f : H ↦ Q (T f) + lam * φ ‖f‖) Set.univ f₀ ∧
      f₀ ∈ LinearMap.range T.adjoint.toLinearMap := by
  obtain ⟨f₀, hf₀_min, hf₀_uniq⟩ :=
    existsUnique_isMinOn_convex_regularized T hQ_conv hQ_cont hQ_bdd hlam hφ_mono hφ_sc hφ_coerc
  exact ⟨f₀, ⟨hf₀_min, mem_range_adjoint_of_isMinOn_convex_regularized T hQ_conv hQ_cont hlam
    hφ_sc.convexOn (hφ_sc.strictMonoOn_of_monotoneOn hφ_mono) hf₀_min⟩,
    fun f₁ ⟨hf₁_min, _⟩ ↦ hf₀_uniq f₁ hf₁_min⟩

/-- **Finite-product adjoint-range representer theorem.** Let `T : ι → (H →L[𝕜] Y)` be a finite
family of bounded linear operators between complete inner product spaces over `𝕜`, let
`Q : (ι → Y) → ℝ` be convex, coordinatewise weakly continuous, and bounded below, let `lam > 0`,
and let `φ : ℝ → ℝ` be monotone, strictly convex on `[0, ∞)`, and coercive. Then the regularized
functional `f ↦ Q (fun i ↦ T i f) + lam * φ ‖f‖` admits a unique global minimizer `f₀ : H`, and
`f₀` has the finite adjoint-sum representation `f₀ = ∑ i, (T i).adjoint (c i)` for some
`c : ι → Y`. -/
theorem existsUnique_isMinOn_and_eq_sum_adjoint {ι 𝕜 H Y : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
    [IsScalarTower ℝ 𝕜 H] [CompleteSpace H] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] (T : ι → (H →L[𝕜] Y))
    {Q : (ι → Y) → ℝ} (hQ_conv : ConvexOn ℝ Set.univ Q) (hQ_weak : IsCoordWeaklyContinuous 𝕜 Q)
    (hQ_bdd : BddBelow (Set.range Q)) {lam : ℝ} (hlam : 0 < lam) {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_sc : StrictConvexOn ℝ (Set.Ici 0) φ)
    (hφ_coerc : Tendsto φ atTop atTop) :
    ∃! f₀ : H, IsMinOn (fun f : H ↦ Q (fun i ↦ T i f) + lam * φ ‖f‖) Set.univ f₀ ∧
      ∃ c : ι → Y, f₀ = ∑ i, (T i).adjoint (c i) := by
  have hQ_cont : Continuous Q := hQ_conv.continuous_of_isCoordWeaklyContinuous hQ_weak
  let e : PiLp 2 (fun _ : ι ↦ Y) ≃L[𝕜] (ι → Y) := PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ Y)
  let Tprod : H →L[𝕜] PiLp 2 (fun _ : ι ↦ Y) :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi T)
  have hQlp_conv : ConvexOn ℝ Set.univ (fun w : PiLp 2 (fun _ : ι ↦ Y) ↦ Q (e w)) :=
    convexOn_comp_clm e.toContinuousLinearMap hQ_conv
  have hQlp_bdd : BddBelow (Set.range (fun w : PiLp 2 (fun _ : ι ↦ Y) ↦ Q (e w))) := by
    obtain ⟨M, hM⟩ := hQ_bdd; exact ⟨M, by rintro _ ⟨w, rfl⟩; exact hM ⟨e w, rfl⟩⟩
  have hfun_eq : (fun f : H ↦ Q (e (Tprod f)) + lam * φ ‖f‖) =
      (fun f : H ↦ Q (fun i ↦ T i f) + lam * φ ‖f‖) := by ext f; simp [Tprod]
  have hadj : ∀ w : PiLp 2 (fun _ : ι ↦ Y), Tprod.adjoint w = ∑ i, (T i).adjoint (e w i) := fun w ↦
    ext_inner_right 𝕜 fun f ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  obtain ⟨f₀, ⟨hf₀_min, ⟨w, hw⟩⟩, hf₀_uniq⟩ :=
    existsUnique_isMinOn_and_mem_range_adjoint Tprod hQlp_conv (hQ_cont.comp e.continuous)
      hQlp_bdd hlam hφ_mono hφ_sc hφ_coerc
  rw [hfun_eq] at hf₀_min
  refine ⟨f₀, ⟨hf₀_min, ⟨fun i ↦ e w i, ?_⟩⟩, fun f₁ ⟨hf₁_min, _⟩ ↦ ?_⟩
  · change Tprod.adjoint w = f₀ at hw; rw [← hw, hadj w]
  · exact hf₀_uniq f₁ ⟨hfun_eq.symm ▸ hf₁_min,
      mem_range_adjoint_of_isMinOn_convex_regularized Tprod hQlp_conv (hQ_cont.comp e.continuous)
        hlam hφ_sc.convexOn (hφ_sc.strictMonoOn_of_monotoneOn hφ_mono) (hfun_eq.symm ▸ hf₁_min)⟩

end Representer

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma strictConvexOn_sq_Ici : StrictConvexOn ℝ (Set.Ici 0) (fun r : ℝ ↦ r ^ 2) :=
  ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    nlinarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]⟩

private lemma monotoneOn_sq_Ici : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Set.Ici 0) :=
  fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 2

/-- Nontrivial witness for `existsUnique_isMinOn_and_mem_range_adjoint` on
`EuclideanSpace ℝ (Fin 2)`: `Q z = ‖z - e₀‖²` with `T = id`, `lam = 1`, `φ r = r²` has a unique
nonzero minimizer in `LinearMap.range T.adjoint.toLinearMap`. -/
theorem exists_nontrivial_adjoint_range_representer_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (T : H →L[ℝ] H) (Q : H → ℝ) (f₀ : H),
      f₀ ≠ 0 ∧ ConvexOn ℝ Set.univ Q ∧ Continuous Q ∧ BddBelow (Set.range Q) ∧
      IsMinOn (fun f : H ↦ Q (T f) + 1 * ‖f‖ ^ 2) Set.univ f₀ ∧
      f₀ ∈ LinearMap.range T.adjoint.toLinearMap := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e₀ : H := (EuclideanSpace.basisFun (Fin 2) ℝ) 0
  let Q : H → ℝ := fun z ↦ ‖z - e₀‖ ^ 2
  have hQ_conv : ConvexOn ℝ Set.univ Q :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h : a • x + b • y - e₀ = a • (x - e₀) + b • (y - e₀) := by
        have he : a • e₀ + b • e₀ = e₀ := by rw [← add_smul, hab, one_smul]
        nth_rw 1 [← he]; rw [smul_sub, smul_sub]; abel
      simpa only [Q, h] using (convexOn_comp_norm (E := H) strictConvexOn_sq_Ici.convexOn
        monotoneOn_sq_Ici).2 (mem_univ (x - e₀)) (mem_univ (y - e₀)) ha hb hab⟩
  have hQ_cont : Continuous Q := (continuous_id.sub continuous_const).norm.pow 2
  have hQ_bdd : BddBelow (Set.range Q) := ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩
  obtain ⟨f₀, ⟨hf₀_min, hf₀_mem⟩, _⟩ :=
    existsUnique_isMinOn_and_mem_range_adjoint (ContinuousLinearMap.id ℝ H) hQ_conv hQ_cont
      hQ_bdd zero_lt_one monotoneOn_sq_Ici strictConvexOn_sq_Ici (tendsto_pow_atTop (by norm_num))
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hle : Q 0 + 1 * ‖(0 : H)‖ ^ 2 ≤ Q ((1 / 2 : ℝ) • e₀) + 1 * ‖(1 / 2 : ℝ) • e₀‖ ^ 2 := by
      simpa only [Set.mem_ofPred_eq, h0, ContinuousLinearMap.id_apply] using
        hf₀_min (mem_univ ((1 / 2 : ℝ) • e₀))
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    have hsub : ‖(1 / 2 : ℝ) • e₀ - e₀‖ = 1 / 2 := by
      rw [show (1 / 2 : ℝ) • e₀ - e₀ = (-(1 / 2 : ℝ)) • e₀ by module, norm_smul, he₀]; norm_num
    have hhalf : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀]; norm_num
    simp only [Q, zero_sub, norm_neg, he₀, hsub, hhalf, norm_zero] at hle; norm_num at hle
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousLinearMap.id ℝ H, Q, f₀, hf₀_ne, hQ_conv, hQ_cont, hQ_bdd, hf₀_min, hf₀_mem⟩

/-- Sharpness witness in infinite dimension: on `ℓ²(ℕ, ℂ)`, the norm-squared functional
`Q u = ‖u 0‖ ^ 2` on `Fin 1 → lp (fun _ : ℕ ↦ ℂ) 2` is convex and norm-continuous, yet not
coordinatewise weakly continuous. -/
theorem not_isCoordWeaklyContinuous_norm_sq_lp :
    let Y := lp (fun _ : ℕ ↦ ℂ) 2
    let Q : (Fin 1 → Y) → ℝ := fun u ↦ ‖u 0‖ ^ 2
    ConvexOn ℝ Set.univ Q ∧ Continuous Q ∧ ¬ IsCoordWeaklyContinuous ℂ Q := by
  intro Y Q
  have hQ_conv : ConvexOn ℝ Set.univ Q :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
      (convexOn_comp_norm (E := Y) strictConvexOn_sq_Ici.convexOn monotoneOn_sq_Ici).2
        (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab⟩
  refine ⟨hQ_conv, ((continuous_apply 0).norm).pow 2, fun hweak ↦ ?_⟩
  let e : ℕ → Y := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_weak : Tendsto (fun n ↦ toWeakSpace ℂ Y (e n)) atTop (𝓝 (toWeakSpace ℂ Y 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    let y : Y := (InnerProductSpace.toDual ℂ Y).symm φ
    have hφ_eq : ∀ n, φ (e n) = starRingEnd ℂ (y n) := fun n ↦ by
      have h1 : ⟪y, e n⟫_ℂ = φ (e n) := by
        simpa only [InnerProductSpace.toDual_apply_apply] using
          DFunLike.congr_fun ((InnerProductSpace.toDual ℂ Y).apply_symm_apply φ) (e n)
      rw [← h1, lp.inner_eq_tsum, tsum_eq_single n]
      · simp [e, lp.single_apply]
      · intro k hkn; simp [e, lp.single_apply, hkn]
    simp_rw [hφ_eq, map_zero]
    have hsum : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
      have hmem := lp.memℓp y
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem; simpa using hmem
    have hnorm0 : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by
      have hsq0 : Tendsto (fun n : ℕ ↦ ‖y n‖ ^ 2) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa only [Function.comp_def, map_zero] using
      (Complex.continuous_conj.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)
  have hlim : Tendsto (fun n ↦ Q (Function.update (0 : Fin 1 → Y) 0 (e n))) atTop (𝓝 (Q 0)) := by
    have h0 : Function.update (0 : Fin 1 → Y) 0 0 = 0 := by ext j; simp
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply, h0] using
      ((hweak 0 0).tendsto (toWeakSpace ℂ Y 0)).comp he_weak
  have hval : ∀ n, Q (Function.update (0 : Fin 1 → Y) 0 (e n)) = 1 := fun n ↦ by
    simp only [Q, e, Function.update_self]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; simp
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [hval, Q, Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

end Witnesses
