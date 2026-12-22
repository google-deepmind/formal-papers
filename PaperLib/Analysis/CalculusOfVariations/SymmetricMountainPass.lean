/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.BorsukGenus
public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Rabinowitz Symmetric Mountain Pass Theorem

This module proves the Rabinowitz Symmetric Mountain Pass Theorem for even $C^1$ functionals on
infinite-dimensional real Banach spaces, completely under standard Lean axioms without Banach
ordinary differential
equation flows or deformation lemmas.

The proof combines:
- the Borsuk odd-map theorem and Krasnoselskii genus from
  `PaperLib.Analysis.CalculusOfVariations.BorsukGenus`,
- the two-parameter Ekeland variational principle from `PaperLib.Analysis.Variational.Ekeland`,
- symmetrized partition-of-unity tent pseudogradient vector fields and steepest-descent path
  deformations from `PaperLib.Analysis.CalculusOfVariations.MountainPass`.

## Main declarations

- `TauCeti.oddBoundaryMapSpace`, `TauCeti.isClosed_oddBoundaryMapSpace`,
  `TauCeti.self_mem_oddBoundaryMapSpace`: the closed complete metric space of continuous odd maps on
  a closed ball in a finite-dimensional subspace agreeing with the inclusion on the boundary sphere.
- `TauCeti.exists_mem_of_finrank_lt_krasnoselskiiGenus`: genus intersection theorem showing that a
  set of Krasnoselskii genus strictly exceeding `Module.finrank ℝ E₁` intersects any closed
  algebraic complement `E₂`.
- `TauCeti.exists_odd_tent_pseudogradient`: symmetrized partition-of-unity odd tent pseudogradient
  vector field for an even $C^1$ functional along an odd continuous map.
- `TauCeti.rabinowitz_symmetricMountainPass`: full Rabinowitz Symmetric Mountain Pass Theorem on an
  infinite-dimensional real Banach space with a finite-dimensional/closed-complement splitting
  `E = E₁ ⊕ E₂`, yielding a sequence of critical points with unbounded positive critical values
  (assuming only levelwise Palais--Smale at positive levels).
- `TauCeti.symmetricMountainPass_of_sphere_barrier`: direct specialization to `E₁ = ⊥`, `E₂ = ⊤`
  with a full-sphere barrier `∀ u : E, ‖u‖ = ρ → α ≤ φ u` and global Palais--Smale condition.
- `TauCeti.exists_symmetricMountainPass_barrier_witness`: domain-authentic witness on `ℓ²(ℕ, ℝ)`
  confirming infinite-dimensionality and realization of the sphere barrier, evenness, and
  finite-dimensional negative-growth geometry.

## References

* Mengqiu Shao, *Global existence and multiplicity of solutions for logarithmic Schr\"{o}dinger
  equations on graphs*, arXiv:2405.08257 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Module Set Topology

namespace TauCeti

open PaperLib.Analysis.CalculusOfVariations

/-! ### Odd boundary-value maps on finite-dimensional closed balls -/

section OddBoundaryMapSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical continuous inclusion `Metric.closedBall (0 : V) R → E` of a closed ball inside a
subspace `V` into the ambient normed space `E`. -/
def closedBallInclusion (V : Submodule ℝ E) (R : ℝ) : C(closedBall (0 : V) R, E) where
  toFun x := (x.val : E)
  continuous_toFun := continuous_subtypeVal.comp continuous_subtypeVal

/-- Definitional equality for the underlying function of `TauCeti.closedBallInclusion`. -/
theorem closedBallInclusion_def (V : Submodule ℝ E) (R : ℝ) :
    (closedBallInclusion V R : closedBall (0 : V) R → E) = fun x ↦ (x.val : E) := rfl

@[simp, grind =] theorem closedBallInclusion_apply (V : Submodule ℝ E) (R : ℝ)
    (x : closedBall (0 : V) R) : closedBallInclusion V R x = (x.val : E) := rfl

/-- The negation involution on a closed ball `Metric.closedBall (0 : V) R`. -/
def negClosedBall (V : Submodule ℝ E) (R : ℝ) (x : closedBall (0 : V) R) :
    closedBall (0 : V) R :=
  ⟨-x.val, by simpa only [mem_closedBall_zero_iff, norm_neg] using x.property⟩

/-- Definitional equality for `TauCeti.negClosedBall`. -/
theorem negClosedBall_def (V : Submodule ℝ E) (R : ℝ) (x : closedBall (0 : V) R) :
    (negClosedBall V R x : V) = -x.val := rfl

@[simp, grind =] theorem coe_negClosedBall (V : Submodule ℝ E) (R : ℝ)
    (x : closedBall (0 : V) R) : (negClosedBall V R x : V) = -x.val := rfl

@[simp] theorem negClosedBall_negClosedBall (V : Submodule ℝ E) (R : ℝ)
    (x : closedBall (0 : V) R) : negClosedBall V R (negClosedBall V R x) = x :=
  Subtype.ext (neg_neg x.val)

/-- `TauCeti.negClosedBall` is continuous. -/
theorem continuous_negClosedBall (V : Submodule ℝ E) (R : ℝ) : Continuous (negClosedBall V R) :=
  (continuous_subtypeVal.neg).subtype_mk _

/-- The space of continuous odd maps `γ : C(Metric.closedBall (0 : V) R, E)` that agree with the
canonical inclusion `x ↦ (x : E)` on the boundary sphere `‖x‖ = R`. -/
def oddBoundaryMapSpace (V : Submodule ℝ E) (R : ℝ) : Set C(closedBall (0 : V) R, E) :=
  {γ | (∀ x, γ (negClosedBall V R x) = -γ x) ∧ ∀ x, ‖x.val‖ = R → γ x = (x.val : E)}

/-- Definitional equality for `TauCeti.oddBoundaryMapSpace`. -/
theorem oddBoundaryMapSpace_def (V : Submodule ℝ E) (R : ℝ) :
    oddBoundaryMapSpace V R =
      {γ : C(closedBall (0 : V) R, E) |
        (∀ x, γ (negClosedBall V R x) = -γ x) ∧ ∀ x, ‖x.val‖ = R → γ x = (x.val : E)} := rfl

@[simp, grind =] theorem mem_oddBoundaryMapSpace_iff {V : Submodule ℝ E} {R : ℝ}
    {γ : C(closedBall (0 : V) R, E)} :
    γ ∈ oddBoundaryMapSpace V R ↔
      (∀ x, γ (negClosedBall V R x) = -γ x) ∧ ∀ x, ‖x.val‖ = R → γ x = (x.val : E) := Iff.rfl

/-- The canonical inclusion belongs to `TauCeti.oddBoundaryMapSpace V R`. -/
theorem self_mem_oddBoundaryMapSpace (V : Submodule ℝ E) (R : ℝ) :
    closedBallInclusion V R ∈ oddBoundaryMapSpace V R := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `TauCeti.oddBoundaryMapSpace V R` is always nonempty. -/
theorem nonempty_oddBoundaryMapSpace (V : Submodule ℝ E) (R : ℝ) :
    (oddBoundaryMapSpace V R).Nonempty :=
  ⟨closedBallInclusion V R, self_mem_oddBoundaryMapSpace V R⟩

/-- `TauCeti.oddBoundaryMapSpace V R` is closed in `C(Metric.closedBall (0 : V) R, E)`. -/
theorem isClosed_oddBoundaryMapSpace (V : Submodule ℝ E) (R : ℝ) :
    IsClosed (oddBoundaryMapSpace V R) := by
  have heq : oddBoundaryMapSpace V R =
      (⋂ x : closedBall (0 : V) R,
        {γ : C(closedBall (0 : V) R, E) | γ (negClosedBall V R x) = -γ x}) ∩
      (⋂ x : closedBall (0 : V) R, ⋂ _ : ‖x.val‖ = R,
        {γ : C(closedBall (0 : V) R, E) | γ x = (x.val : E)}) := by ext γ; simp
  rw [heq]
  exact (isClosed_iInter fun x ↦
      isClosed_eq (continuous_eval_const (negClosedBall V R x)) (continuous_eval_const x).neg).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_eval_const x) continuous_const)

/-- Perturbing an admissible odd map by `t • W` for an odd continuous map `W` vanishing on the
boundary sphere stays inside `TauCeti.oddBoundaryMapSpace V R`. -/
theorem add_smul_mem_oddBoundaryMapSpace {V : Submodule ℝ E} {R : ℝ}
    {γ W : C(closedBall (0 : V) R, E)} (hγ : γ ∈ oddBoundaryMapSpace V R)
    (hW_odd : ∀ x, W (negClosedBall V R x) = -W x) (hW_bdry : ∀ x, ‖x.val‖ = R → W x = 0)
    (t : ℝ) :
    γ + t • W ∈ oddBoundaryMapSpace V R :=
  ⟨fun x ↦ by simp [hγ.1 x, hW_odd x, smul_neg]; abel,
    fun x hx ↦ by simp [hγ.2 x hx, hW_bdry x hx]⟩

/-- Every odd map `γ ∈ TauCeti.oddBoundaryMapSpace V R` vanishes at `0` (when `0 ≤ R`). -/
theorem map_zero_of_mem_oddBoundaryMapSpace {V : Submodule ℝ E} {R : ℝ} (hR : 0 ≤ R)
    {γ : C(closedBall (0 : V) R, E)} (hγ : γ ∈ oddBoundaryMapSpace V R) :
    γ ⟨0, mem_closedBall_self hR⟩ = 0 := by
  have hneg : negClosedBall V R ⟨0, mem_closedBall_self hR⟩ = ⟨0, mem_closedBall_self hR⟩ :=
    Subtype.ext neg_zero
  have heq : γ ⟨0, mem_closedBall_self hR⟩ = -γ ⟨0, mem_closedBall_self hR⟩ := by
    simpa only [hneg] using hγ.1 ⟨0, mem_closedBall_self hR⟩
  have h2 : (2 : ℝ) • γ ⟨0, mem_closedBall_self hR⟩ = 0 := by
    rw [two_smul]; nth_rw 1 [heq]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end OddBoundaryMapSpace

/-! ### Subspace chains, genus intersection, and odd tent pseudogradients -/

section GenusAndPseudogradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Genus intersection with a finite-codimensional closed complement.** If `E₁, E₂` are algebraic
complements in `E` with `FiniteDimensional ℝ E₁` and `IsClosed (E₂ : Set E)`, then any subset
`A ⊆ E` with `(Module.finrank ℝ E₁ : ℕ∞) < krasnoselskiiGenus A` intersects `E₂`. -/
theorem exists_mem_of_finrank_lt_krasnoselskiiGenus {E₁ E₂ : Submodule ℝ E}
    [FiniteDimensional ℝ E₁] (hcompl : IsCompl E₁ E₂) (hE₂_closed : IsClosed (E₂ : Set E))
    {A : Set E} (hgen : (Module.finrank ℝ E₁ : ℕ∞) < krasnoselskiiGenus A) :
    ∃ y ∈ A, y ∈ E₂ := by
  by_contra! hdisj
  have htop : Submodule.IsTopCompl E₁ E₂ :=
    (Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hcompl.symm hE₂_closed).symm
  let π₁ : E →L[ℝ] E₁ := E₁.projectionOntoL E₂ htop
  let e : E₁ ≃L[ℝ] (Fin (Module.finrank ℝ E₁) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hodd : HasOddNonzeroMap A (Module.finrank ℝ E₁) := by
    rw [hasOddNonzeroMap_iff]
    refine ⟨fun x ↦ e (π₁ x), (e.continuous.comp π₁.continuous).continuousOn,
      fun x _ ↦ by simp, fun x hx h0 ↦ ?_⟩
    have hπ0 : π₁ x = 0 := e.injective (by simpa only [map_zero] using h0)
    exact hdisj x hx ((Submodule.projectionOntoL_apply_eq_zero_iff htop).mp hπ0)
  exact hgen.not_ge (krasnoselskiiGenus_le_natCast_iff.mpr hodd)

/-- An infinite-dimensional real normed space admits a sequence `V : ℕ → Submodule ℝ E` of
finite-dimensional subspaces with `Module.finrank ℝ (V m) = m`. -/
private theorem exists_finrank_subspace_chain (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ V : ℕ → Submodule ℝ E,
      (∀ m, FiniteDimensional ℝ (V m)) ∧ (∀ m, Module.finrank ℝ (V m) = m) := by
  have hstep (W : Submodule ℝ E) (hW : FiniteDimensional ℝ W) :
      ∃ W' : Submodule ℝ E, FiniteDimensional ℝ W' ∧
        Module.finrank ℝ W' = Module.finrank ℝ W + 1 := by
    have hne : W ≠ ⊤ := fun htop ↦ hinf <| by
      have : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ hW
      exact (Submodule.topEquiv (R := ℝ) (M := E)).finiteDimensional
    obtain ⟨v, hv⟩ : ∃ v : E, v ∉ W := by
      by_contra! hall; exact hne (Submodule.eq_top_iff'.mpr hall)
    have hdisj : Disjoint W (ℝ ∙ v) := by
      rw [Submodule.disjoint_span_singleton]; intro hmem; exact (hv hmem).elim
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
    have hne_v : v ≠ 0 := fun h0 ↦ hv (h0.symm ▸ W.zero_mem)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne_v] at hdim
    exact ⟨W ⊔ (ℝ ∙ v), inferInstance, hdim⟩
  have hrec (m : ℕ) : ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ Module.finrank ℝ W = m := by
    induction m with
    | zero => exact ⟨⊥, inferInstance, finrank_bot ℝ E⟩
    | succ m ih =>
      obtain ⟨W, hW_fin, hW_dim⟩ := ih
      obtain ⟨W', hW'_fin, hW'_dim⟩ := hstep W hW_fin
      exact ⟨W', hW'_fin, hW'_dim.trans (by rw [hW_dim])⟩
  choose V hV_fin hV_dim using hrec
  exact ⟨V, hV_fin, hV_dim⟩

/-- The Fréchet derivative of an even differentiable functional `φ : E → ℝ` is odd:
`fderiv ℝ φ (-u) (-v) = fderiv ℝ φ u v`. -/
private theorem fderiv_even_neg_apply {φ : E → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_even : ∀ x, φ (-x) = φ x) (u v : E) :
    fderiv ℝ φ (-u) (-v) = fderiv ℝ φ u v := by
  have hcomp :
      HasFDerivAt (fun x ↦ φ (-x)) ((fderiv ℝ φ (-u)).comp (-ContinuousLinearMap.id ℝ E)) u :=
    (hφ_diff (-u)).hasFDerivAt.comp u (hasFDerivAt_id u).neg
  rw [show (fun x ↦ φ (-x)) = φ from funext hφ_even] at hcomp
  simpa using (DFunLike.congr_fun hcomp.fderiv v).symm

/-- **Symmetrized odd tent pseudogradient lemma.** Given a subspace `V`, radius `R`, an even $C^1$
functional `φ : E → ℝ`, `γ ∈ TauCeti.oddBoundaryMapSpace V R`, and a compact symmetric subset
`A ⊆ closedBall (0 : V) R` disjoint from `‖x‖ = R` with `m < ‖fderiv ℝ φ (γ x)‖` on `A` (`m > 0`),
there exists an odd continuous `W : C(closedBall (0 : V) R, E)` vanishing on `‖x‖ = R` such that
`‖W x‖ ≤ 1`, `fderiv ℝ φ (γ x) (W x) ≤ 0` everywhere, and `fderiv ℝ φ (γ x) (W x) ≤ -m` on `A`. -/
theorem exists_odd_tent_pseudogradient {V : Submodule ℝ E} {R : ℝ} {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ x, φ (-x) = φ x) {γ : C(closedBall (0 : V) R, E)}
    (hγ : γ ∈ oddBoundaryMapSpace V R) {A : Set (closedBall (0 : V) R)} (hA : IsCompact A)
    (hA_symm : ∀ x ∈ A, negClosedBall V R x ∈ A)
    (hA_disj : Disjoint A {x : closedBall (0 : V) R | ‖x.val‖ = R})
    {m : ℝ} (hm : 0 < m) (hnorm : ∀ x ∈ A, m < ‖fderiv ℝ φ (γ x)‖) :
    ∃ W : C(closedBall (0 : V) R, E),
      (∀ x, W (negClosedBall V R x) = -W x) ∧ (∀ x, ‖x.val‖ = R → W x = 0) ∧
      (∀ x, ‖W x‖ ≤ 1) ∧ (∀ x, fderiv ℝ φ (γ x) (W x) ≤ 0) ∧
      ∀ x ∈ A, fderiv ℝ φ (γ x) (W x) ≤ -m := by
  let K₀ : Set (closedBall (0 : V) R) := {x | ‖x.val‖ = R}
  obtain ⟨W₀, hW₀_K₀, hW₀_norm, hW₀_desc, hW₀_steep⟩ := exists_tent_pseudogradient
    (isClosed_eq continuous_subtypeVal.norm continuous_const) hA hA_disj
    ((hφ.continuous_fderiv one_ne_zero).comp γ.continuous) hm hnorm
  let W : C(closedBall (0 : V) R, E) :=
    ⟨fun x ↦ (2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x)),
      continuous_const.smul (W₀.continuous.sub (W₀.continuous.comp (continuous_negClosedBall V R)))⟩
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hneg_deriv (x : closedBall (0 : V) R) :
      fderiv ℝ φ (γ x) (-W₀ (negClosedBall V R x)) =
        fderiv ℝ φ (γ (negClosedBall V R x)) (W₀ (negClosedBall V R x)) := by
    rw [hγ.1 x]
    exact (fderiv_even_neg_apply hdiff hφ_even (γ x) (-W₀ (negClosedBall V R x))).symm.trans
      (by simp)
  have hderiv_W (x : closedBall (0 : V) R) :
      fderiv ℝ φ (γ x) (W x) =
        (2⁻¹ : ℝ) * (fderiv ℝ φ (γ x) (W₀ x) +
          fderiv ℝ φ (γ (negClosedBall V R x)) (W₀ (negClosedBall V R x))) := by
    change fderiv ℝ φ (γ x) ((2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x))) = _
    rw [map_smul, sub_eq_add_neg, map_add, hneg_deriv x, smul_eq_mul]
  refine ⟨W, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · change (2⁻¹ : ℝ) • (W₀ (negClosedBall V R x) - W₀ (negClosedBall V R (negClosedBall V R x))) =
      -((2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x)))
    rw [negClosedBall_negClosedBall, ← smul_neg, neg_sub]
  · change (2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x)) = 0
    have hneg_bdry : negClosedBall V R x ∈ K₀ := by change ‖-x.val‖ = R; rwa [norm_neg]
    rw [hW₀_K₀ x hx, hW₀_K₀ _ hneg_bdry, sub_self, smul_zero]
  · change ‖(2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x))‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    linarith [norm_sub_le (W₀ x) (W₀ (negClosedBall V R x)), hW₀_norm x,
      hW₀_norm (negClosedBall V R x)]
  · dsimp only [Function.comp_apply] at hW₀_desc
    rw [hderiv_W x]; linarith [hW₀_desc x, hW₀_desc (negClosedBall V R x)]
  · dsimp only [Function.comp_apply] at hW₀_steep
    rw [hderiv_W x]; linarith [hW₀_steep x hx, hW₀_steep (negClosedBall V R x) (hA_symm x hx)]

end GenusAndPseudogradient

/-! ### Palais--Smale critical-set compactness and minimax machinery -/

section MinimaxMachinery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under `IsPalaisSmaleAt φ c`, the critical set `K_c = {u | φ u = c ∧ fderiv ℝ φ u = 0}` is
compact. -/
private theorem isCompact_criticalSet_of_isPalaisSmaleAt {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {c : ℝ} (hps : IsPalaisSmaleAt φ c) :
    IsCompact {u : E | φ u = c ∧ fderiv ℝ φ u = 0} := by
  rw [isCompact_iff_isSeqCompact]; intro u hu
  have hps_seq : IsPalaisSmaleSeqAt φ c u := isPalaisSmaleSeqAt_iff.mpr
    ⟨by rw [show (φ ∘ u) = fun _ ↦ c from funext fun n ↦ (hu n).1]; exact tendsto_const_nhds,
      by rw [show (fun n ↦ ‖fderiv ℝ φ (u n)‖) = fun _ ↦ 0 from
        funext fun n ↦ by simp [(hu n).2]]; exact tendsto_const_nhds⟩
  obtain ⟨x₀, σ, hσ, hlim⟩ := hps u hps_seq
  have hφx₀ : φ x₀ = c := tendsto_nhds_unique ((hφ.continuous.tendsto x₀).comp hlim)
    (hps_seq.tendsto_apply.comp hσ.tendsto_atTop)
  have hdfx₀ : fderiv ℝ φ x₀ = 0 :=
    tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).tendsto x₀).comp hlim)
      (hps_seq.tendsto_fderiv.comp hσ.tendsto_atTop)
  exact ⟨x₀, ⟨hφx₀, hdfx₀⟩, σ, hσ, hlim⟩

/-- Under `IsPalaisSmaleAt φ c`, outside a `d₀`-thickening of `K_c`, `‖fderiv ℝ φ x‖` is bounded
away from `0` on a band `|φ x - c| ≤ δ₁`. -/
private theorem exists_gradient_lower_bound_away_from_criticalSet {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {c : ℝ} (hps : IsPalaisSmaleAt φ c) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ δ₁ > 0, ∃ μ > 0, ∀ x : E,
      x ∉ thickening d₀ {u : E | φ u = c ∧ fderiv ℝ φ u = 0} →
      |φ x - c| ≤ δ₁ → μ ≤ ‖fderiv ℝ φ x‖ := by
  let K : Set E := {u : E | φ u = c ∧ fderiv ℝ φ u = 0}
  by_contra! hno
  choose u hu_out hu_val hu_df using fun n : ℕ ↦
    hno (((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity)) (((n : ℝ) + 1)⁻¹)
      (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hps_seq : IsPalaisSmaleSeqAt φ c u := isPalaisSmaleSeqAt_iff.mpr
    ⟨tendsto_iff_dist_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
          (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_df n).le)⟩
  obtain ⟨x₀, σ, hσ, hlim⟩ := hps u hps_seq
  have hx₀K : x₀ ∈ K :=
    ⟨tendsto_nhds_unique ((hφ.continuous.tendsto x₀).comp hlim)
        (hps_seq.tendsto_apply.comp hσ.tendsto_atTop),
      tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).tendsto x₀).comp hlim)
        (hps_seq.tendsto_fderiv.comp hσ.tendsto_atTop)⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim d₀ hd₀
  exact hu_out (σ N) (mem_thickening_iff.mpr ⟨x₀, hx₀K, hN N le_rfl⟩)

/-- An admissible Rabinowitz minimax family element at index `j`: an image `γ '' (D_m \ Y)` where
`m ≥ j`, `γ ∈ oddBoundaryMapSpace (V m) (R m)`, and `Y ⊆ V m` is open, symmetric, avoids `0` in its
closure, and satisfies `krasnoselskiiGenus (closure Y) ≤ m - j`. -/
private def RabinowitzAdmissible (V : ℕ → Submodule ℝ E) (R : ℕ → ℝ) (j : ℕ) (A : Set E) : Prop :=
  ∃ (m : ℕ) (γ : C(closedBall (0 : V m) (R m), E)) (Y : Set (V m)),
    j ≤ m ∧ γ ∈ oddBoundaryMapSpace (V m) (R m) ∧
    IsOpen Y ∧ IsSymmetric Y ∧ (0 : V m) ∉ closure Y ∧
    krasnoselskiiGenus (closure Y) ≤ ((m - j : ℕ) : ℕ∞) ∧
    A = γ '' {x : closedBall (0 : V m) (R m) | x.val ∉ Y}

/-- Monotonicity of `RabinowitzAdmissible`: higher index `j₂ ≥ j₁` gives a smaller family. -/
private theorem rabinowitzAdmissible_mono {V : ℕ → Submodule ℝ E} {R : ℕ → ℝ} {j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) {A : Set E} (hA : RabinowitzAdmissible V R j₂ A) :
    RabinowitzAdmissible V R j₁ A := by
  obtain ⟨m, γ, Y, hjm, hγ, hY_open, hY_symm, hY_0, hY_gen, rfl⟩ := hA
  refine ⟨m, γ, Y, hj.trans hjm, hγ, hY_open, hY_symm, hY_0, ?_, rfl⟩
  exact hY_gen.trans (Nat.cast_le.mpr (Nat.sub_le_sub_left hj m))

/-- Every `RabinowitzAdmissible V R j` family is nonempty (`m = j`, `γ = inclusion`, `Y = ∅`). -/
private theorem exists_rabinowitzAdmissible (V : ℕ → Submodule ℝ E) (R : ℕ → ℝ) (j : ℕ) :
    ∃ A : Set E, RabinowitzAdmissible V R j A :=
  ⟨closedBallInclusion (V j) (R j) '' {x : closedBall (0 : V j) (R j) | x.val ∉ (∅ : Set (V j))},
    j, closedBallInclusion (V j) (R j), ∅, le_rfl, self_mem_oddBoundaryMapSpace (V j) (R j),
    isOpen_empty, isSymmetric_empty, by simp, by simp, rfl⟩

/-- Extend a continuous odd map on `closedBall (0 : V) R` by `0` outside the closed ball; on any
symmetric subset `S ⊆ closedBall (0 : V) R` this preserves continuity and oddness and maps `S`
into `γ '' {x | x.1 ∈ S}`. -/
private noncomputable def closedBallOddExt {V : Submodule ℝ E} {R : ℝ}
    (γ : C(closedBall (0 : V) R, E)) (v : V) : E := by
  classical exact if hv : v ∈ closedBall (0 : V) R then γ ⟨v, hv⟩ else 0

private lemma closedBallOddExt_apply {V : Submodule ℝ E} {R : ℝ}
    (γ : C(closedBall (0 : V) R, E)) {v : V} (hv : v ∈ closedBall (0 : V) R) :
    closedBallOddExt γ v = γ ⟨v, hv⟩ := by
  classical simp only [closedBallOddExt, dite_eq_left_of_eq_true (eq_true hv)]

private lemma continuousOn_closedBallOddExt {V : Submodule ℝ E} {R : ℝ}
    (γ : C(closedBall (0 : V) R, E)) {S : Set V} (hS : S ⊆ closedBall (0 : V) R) :
    ContinuousOn (closedBallOddExt γ) S := by
  rw [Metric.continuousOn_iff]; intro v hv ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp γ.continuous ⟨v, hS hv⟩ ε hε
  refine ⟨δ, hδ_pos, fun w hw hdist ↦ ?_⟩
  rw [closedBallOddExt_apply γ (hS hv), closedBallOddExt_apply γ (hS hw)]
  exact hδ ⟨w, hS hw⟩ hdist

private lemma closedBallOddExt_neg {V : Submodule ℝ E} {R : ℝ}
    {γ : C(closedBall (0 : V) R, E)} (hγ : γ ∈ oddBoundaryMapSpace V R)
    {v : V} (hv : v ∈ closedBall (0 : V) R) :
    closedBallOddExt γ (-v) = -closedBallOddExt γ v := by
  have hnv : -v ∈ closedBall (0 : V) R := by simpa only [mem_closedBall_zero_iff, norm_neg] using hv
  rw [closedBallOddExt_apply γ hv, closedBallOddExt_apply γ hnv]
  exact hγ.1 ⟨v, hv⟩

/-- **Geometric intersection bound for Rabinowitz minimax sets.** If `E₁ ⊕ E₂ = E` with
`FiniteDimensional ℝ E₁`, `IsClosed (E₂ : Set E)`, `Module.finrank ℝ E₁ < j`, `0 < ρ < R m` for all
`m`, and `Module.finrank ℝ (V m) = m`, then every `A` satisfying `RabinowitzAdmissible V R j A`
contains a point `y ∈ A ∩ E₂` with `‖y‖ = ρ`. -/
private theorem exists_mem_inter_sphere_of_rabinowitzAdmissible
    {E₁ E₂ : Submodule ℝ E} [FiniteDimensional ℝ E₁] (hcompl : IsCompl E₁ E₂)
    (hE₂_closed : IsClosed (E₂ : Set E)) {V : ℕ → Submodule ℝ E}
    (hV_fin : ∀ m, FiniteDimensional ℝ (V m)) (hV_dim : ∀ m, Module.finrank ℝ (V m) = m)
    {R : ℕ → ℝ} {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ∀ m, ρ < R m)
    {j : ℕ} (hj : Module.finrank ℝ E₁ < j) {A : Set E} (hA : RabinowitzAdmissible V R j A) :
    ∃ y ∈ A, y ∈ E₂ ∧ ‖y‖ = ρ := by
  obtain ⟨m, γ, Y, hjm, hγ, hY_open, hY_symm, _, hY_gen, rfl⟩ := hA
  have : FiniteDimensional ℝ (V m) := hV_fin m
  have hRm_pos : 0 < R m := hρ_pos.trans (hρ_lt m)
  let U : Set (V m) := {v : V m | ∃ hv : v ∈ closedBall (0 : V m) (R m), ‖γ ⟨v, hv⟩‖ < ρ}
  have hU_sub_ball : U ⊆ ball (0 : V m) (R m) := by
    rintro v ⟨hv, hlt⟩; rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) fun heq ↦ ?_
    have hbdry : γ ⟨v, hv⟩ = (v : E) := hγ.2 ⟨v, hv⟩ heq
    have hnv : ‖(v : E)‖ = ‖v‖ := rfl
    rw [hbdry, hnv, heq] at hlt; exact (hρ_lt m).not_gt hlt
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]; rintro v ⟨hv_cb, hv_lt⟩
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
      Metric.isOpen_iff.mp isOpen_ball v (hU_sub_ball ⟨hv_cb, hv_lt⟩)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
      Metric.eventually_nhds_iff.mp (γ.continuous.norm.continuousAt.eventually (gt_mem_nhds hv_lt))
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun w hw ↦ ?_⟩
    have hw_cb : w ∈ closedBall (0 : V m) (R m) :=
      ball_subset_closedBall (hr₁_ball (Metric.ball_subset_ball (min_le_left _ _) hw))
    exact ⟨hw_cb, hr₂ (y := ⟨w, hw_cb⟩) ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))⟩
  have hU_symm : IsSymmetric U := by
    rintro v ⟨hv, hlt⟩
    have hnv : -v ∈ closedBall (0 : V m) (R m) := by
      simpa only [mem_closedBall_zero_iff, norm_neg] using hv
    refine ⟨hnv, ?_⟩
    have heq : (⟨-v, hnv⟩ : closedBall (0 : V m) (R m)) = negClosedBall (V m) (R m) ⟨v, hv⟩ := rfl
    rw [heq, hγ.1 ⟨v, hv⟩, norm_neg]; exact hlt
  have h0U : (0 : V m) ∈ U := ⟨mem_closedBall_self hRm_pos.le, by
    rw [map_zero_of_mem_oddBoundaryMapSpace hRm_pos.le hγ, norm_zero]; exact hρ_pos⟩
  have hfr_sub_cb : frontier U ⊆ closedBall (0 : V m) (R m) :=
    frontier_subset_closure.trans ((closure_mono hU_sub_ball).trans closure_ball_subset_closedBall)
  have hfr_norm : ∀ v (hv : v ∈ frontier U), ‖γ ⟨v, hfr_sub_cb hv⟩‖ = ρ := by
    intro v hv; have hv_cb := hfr_sub_cb hv
    have hnotU : v ∉ U := by simpa only [hU_open.interior_eq] using hv.2
    have hge : ρ ≤ ‖γ ⟨v, hv_cb⟩‖ := by by_contra hlt; exact hnotU ⟨hv_cb, not_le.mp hlt⟩
    have hle : ‖γ ⟨v, hv_cb⟩‖ ≤ ρ := by
      by_contra hgt; have hgt' : ρ < ‖γ ⟨v, hv_cb⟩‖ := not_le.mp hgt
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
        (γ.continuous.norm.continuousAt.eventually (lt_mem_nhds hgt'))
      obtain ⟨w, ⟨hw_cb, hw_lt⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hv.1 r hr_pos
      linarith [hr (y := ⟨w, hw_cb⟩) (by rwa [dist_comm])]
    exact le_antisymm hle hge
  have hgen_fr : (m : ℕ∞) ≤ krasnoselskiiGenus (frontier U) := by
    have hlb := finrank_le_krasnoselskiiGenus_frontier hU_open (isBounded_ball.subset hU_sub_ball)
      hU_symm h0U
    rwa [hV_dim m] at hlb
  have hgen_split : krasnoselskiiGenus (frontier U) ≤
      krasnoselskiiGenus (frontier U \ Y) + krasnoselskiiGenus (closure Y) := by
    have hsub : frontier U ⊆ (frontier U \ Y) ∪ closure Y := fun v hv ↦
      (em (v ∈ Y)).elim (fun hY ↦ Or.inr (subset_closure hY)) fun hY ↦ Or.inl ⟨hv, hY⟩
    exact (krasnoselskiiGenus_mono hsub).trans
      (krasnoselskiiGenus_union_le (isClosed_frontier.sdiff hY_open) isClosed_closure
        (hU_symm.frontier.sdiff hY_symm) hY_symm.closure)
  have hgen_diff : (j : ℕ∞) ≤ krasnoselskiiGenus (frontier U \ Y) := by
    by_contra hlt; have hlt' := not_le.mp hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hlt'.trans (ENat.natCast_lt_top j)).ne
    rw [← hk, Nat.cast_lt] at hlt'
    have hsum_le : (m : ℕ∞) ≤ ((k + (m - j) : ℕ) : ℕ∞) :=
      calc (m : ℕ∞) ≤ krasnoselskiiGenus (frontier U) := hgen_fr
        _ ≤ krasnoselskiiGenus (frontier U \ Y) + krasnoselskiiGenus (closure Y) := hgen_split
        _ ≤ (k : ℕ∞) + ((m - j : ℕ) : ℕ∞) := by rw [hk]; exact add_le_add_right hY_gen _
        _ = ((k + (m - j) : ℕ) : ℕ∞) := (Nat.cast_add k (m - j)).symm
    have hnat : m ≤ k + (m - j) := Nat.cast_le.mp hsum_le; omega
  have hsub_cb : frontier U \ Y ⊆ closedBall (0 : V m) (R m) := sdiff_subset.trans hfr_sub_cb
  have hgen_img : (Module.finrank ℝ E₁ : ℕ∞) <
      krasnoselskiiGenus (closedBallOddExt γ '' (frontier U \ Y)) :=
    (Nat.cast_lt.mpr hj).trans_le <| hgen_diff.trans <| krasnoselskiiGenus_le_image
      (continuousOn_closedBallOddExt γ hsub_cb) fun v hv ↦ closedBallOddExt_neg hγ (hsub_cb hv)
  obtain ⟨y, ⟨v, hv, rfl⟩, hyE₂⟩ :=
    exists_mem_of_finrank_lt_krasnoselskiiGenus hcompl hE₂_closed hgen_img
  have hy_eq : closedBallOddExt γ v = γ ⟨v, hfr_sub_cb hv.1⟩ :=
    closedBallOddExt_apply γ (hfr_sub_cb hv.1)
  exact ⟨closedBallOddExt γ v, by rw [hy_eq]; exact ⟨⟨v, hfr_sub_cb hv.1⟩, hv.2, rfl⟩,
    hyE₂, by rw [hy_eq]; exact hfr_norm v hv.1⟩

/-- The `j`-th Rabinowitz minimax value `b_j = inf_{A ∈ Γ_j} sup_{x ∈ A} φ(x)`. -/
private noncomputable def rabinowitzLevel (V : ℕ → Submodule ℝ E) (R : ℕ → ℝ) (φ : E → ℝ)
    (j : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ A : Set E, RabinowitzAdmissible V R j A ∧ t = sSup (φ '' A)}

/-- Every admissible set `A` is compact (as the continuous image of `D_m \ Y`), hence `φ '' A` is
bounded above when `φ` is continuous. -/
private theorem bddAbove_image_of_rabinowitzAdmissible {V : ℕ → Submodule ℝ E}
    (hV_fin : ∀ m, FiniteDimensional ℝ (V m)) {R : ℕ → ℝ} {φ : E → ℝ} (hφ : Continuous φ)
    {j : ℕ} {A : Set E} (hA : RabinowitzAdmissible V R j A) : BddAbove (φ '' A) := by
  obtain ⟨m, γ, Y, _, _, hY_open, _, _, _, rfl⟩ := hA
  have : FiniteDimensional ℝ (V m) := hV_fin m
  have : ProperSpace (V m) := FiniteDimensional.proper ℝ (V m)
  have : CompactSpace (closedBall (0 : V m) (R m)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V m) (R m))
  have hK_closed : IsClosed {x : closedBall (0 : V m) (R m) | x.val ∉ Y} :=
    (hY_open.preimage continuous_subtypeVal).isClosed_compl
  exact ((hK_closed.isCompact.image γ.continuous).image hφ).bddAbove

/-- For `j > Module.finrank ℝ E₁`, every admissible set `A` has `α ≤ sSup (φ '' A)`. -/
private theorem alpha_le_sSup_of_rabinowitzAdmissible
    {E₁ E₂ : Submodule ℝ E} [FiniteDimensional ℝ E₁] (hcompl : IsCompl E₁ E₂)
    (hE₂_closed : IsClosed (E₂ : Set E)) {V : ℕ → Submodule ℝ E}
    (hV_fin : ∀ m, FiniteDimensional ℝ (V m)) (hV_dim : ∀ m, Module.finrank ℝ (V m) = m)
    {R : ℕ → ℝ} {ρ α : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ∀ m, ρ < R m)
    {φ : E → ℝ} (hφ : Continuous φ) (hbarrier : ∀ u ∈ E₂, ‖u‖ = ρ → α ≤ φ u)
    {j : ℕ} (hj : Module.finrank ℝ E₁ < j) {A : Set E} (hA : RabinowitzAdmissible V R j A) :
    α ≤ sSup (φ '' A) := by
  obtain ⟨y, hyA, hyE₂, hynorm⟩ := exists_mem_inter_sphere_of_rabinowitzAdmissible hcompl hE₂_closed
    hV_fin hV_dim hρ_pos hρ_lt hj hA
  exact (hbarrier y hyE₂ hynorm).trans
    (le_csSup (bddAbove_image_of_rabinowitzAdmissible hV_fin hφ hA) (mem_image_of_mem φ hyA))

/-- For `j > Module.finrank ℝ E₁`, the set of suprema defining `rabinowitzLevel` is bounded below by
`α` and nonempty, so `α ≤ rabinowitzLevel V R φ j`. -/
private theorem bddBelow_rabinowitzLevel_set
    {E₁ E₂ : Submodule ℝ E} [FiniteDimensional ℝ E₁] (hcompl : IsCompl E₁ E₂)
    (hE₂_closed : IsClosed (E₂ : Set E)) {V : ℕ → Submodule ℝ E}
    (hV_fin : ∀ m, FiniteDimensional ℝ (V m)) (hV_dim : ∀ m, Module.finrank ℝ (V m) = m)
    {R : ℕ → ℝ} {ρ α : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ∀ m, ρ < R m)
    {φ : E → ℝ} (hφ : Continuous φ) (hbarrier : ∀ u ∈ E₂, ‖u‖ = ρ → α ≤ φ u)
    {j : ℕ} (hj : Module.finrank ℝ E₁ < j) :
    BddBelow {t : ℝ | ∃ A : Set E, RabinowitzAdmissible V R j A ∧ t = sSup (φ '' A)} ∧
      α ≤ rabinowitzLevel V R φ j := by
  have hle : ∀ t ∈ {t : ℝ | ∃ A : Set E, RabinowitzAdmissible V R j A ∧ t = sSup (φ '' A)},
      α ≤ t := by
    rintro _ ⟨A, hA, rfl⟩
    exact alpha_le_sSup_of_rabinowitzAdmissible hcompl hE₂_closed hV_fin hV_dim hρ_pos hρ_lt hφ
      hbarrier hj hA
  obtain ⟨A₀, hA₀⟩ := exists_rabinowitzAdmissible V R j
  exact ⟨⟨α, hle⟩, le_csInf ⟨sSup (φ '' A₀), A₀, hA₀, rfl⟩ hle⟩

/-- Monotonicity of the Rabinowitz minimax levels `b_{j₁} ≤ b_{j₂}` for `k₁ < j₁ ≤ j₂`. -/
private theorem rabinowitzLevel_mono
    {E₁ E₂ : Submodule ℝ E} [FiniteDimensional ℝ E₁] (hcompl : IsCompl E₁ E₂)
    (hE₂_closed : IsClosed (E₂ : Set E)) {V : ℕ → Submodule ℝ E}
    (hV_fin : ∀ m, FiniteDimensional ℝ (V m)) (hV_dim : ∀ m, Module.finrank ℝ (V m) = m)
    {R : ℕ → ℝ} {ρ α : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ∀ m, ρ < R m)
    {φ : E → ℝ} (hφ : Continuous φ) (hbarrier : ∀ u ∈ E₂, ‖u‖ = ρ → α ≤ φ u)
    {j₁ j₂ : ℕ} (hj₁ : Module.finrank ℝ E₁ < j₁) (hjj : j₁ ≤ j₂) :
    rabinowitzLevel V R φ j₁ ≤ rabinowitzLevel V R φ j₂ := by
  obtain ⟨hbdd, _⟩ := bddBelow_rabinowitzLevel_set hcompl hE₂_closed hV_fin hV_dim hρ_pos hρ_lt hφ
    hbarrier hj₁
  obtain ⟨A₂, hA₂⟩ := exists_rabinowitzAdmissible V R j₂
  refine csInf_le_csInf hbdd ⟨sSup (φ '' A₂), A₂, hA₂, rfl⟩ ?_
  rintro t ⟨A, hA, rfl⟩; exact ⟨A, rabinowitzAdmissible_mono hjj hA, rfl⟩

/-- **Core Symmetric Ekeland Contradiction Lemma (Deformation-Free).**
For `c ≥ α > 0` with `IsPalaisSmaleAt φ c`, let `r` be the finite Krasnoselskii genus of the
critical set `K_c = {u | φ u = c ∧ fderiv ℝ φ u = 0}`. Then there exists `η > 0` such that no
index `j > Module.finrank ℝ E₁` satisfies both `c - η ≤ rabinowitzLevel V R φ j` and
`rabinowitzLevel V R φ (j + r) ≤ c`. -/
private theorem not_rabinowitzLevel_in_band_of_genus [CompleteSpace E]
    {E₁ E₂ : Submodule ℝ E} [FiniteDimensional ℝ E₁] (hcompl : IsCompl E₁ E₂)
    (hE₂_closed : IsClosed (E₂ : Set E)) {V : ℕ → Submodule ℝ E}
    (hV_fin : ∀ m, FiniteDimensional ℝ (V m)) (hV_dim : ∀ m, Module.finrank ℝ (V m) = m)
    {R : ℕ → ℝ} {ρ α : ℝ} (hρ_pos : 0 < ρ) (hα_pos : 0 < α) (hρ_lt : ∀ m, ρ < R m)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ x, φ (-x) = φ x) (hφ_zero : φ 0 = 0)
    (hneg_bdry : ∀ m, ∀ x ∈ V m, R m ≤ ‖x‖ → φ x ≤ 0)
    (hbarrier : ∀ u ∈ E₂, ‖u‖ = ρ → α ≤ φ u)
    {c : ℝ} (hc_ge : α ≤ c) (hps : IsPalaisSmaleAt φ c) :
    ∃ (r : ℕ) (η : ℝ), 0 < η ∧
      krasnoselskiiGenus {u : E | φ u = c ∧ fderiv ℝ φ u = 0} = (r : ℕ∞) ∧
      ∀ j : ℕ, Module.finrank ℝ E₁ < j →
        ¬ (c - η ≤ rabinowitzLevel V R φ j ∧ rabinowitzLevel V R φ (j + r) ≤ c) := by
  let Kc : Set E := {u : E | φ u = c ∧ fderiv ℝ φ u = 0}
  have hc_pos : 0 < c := hα_pos.trans_le hc_ge
  have hKc_comp : IsCompact Kc := isCompact_criticalSet_of_isPalaisSmaleAt hφ hps
  have hKc_symm : IsSymmetric Kc := fun u ⟨hφu, hdfu⟩ ↦ ⟨by rw [hφ_even u]; exact hφu, by
    ext v; have h1 := fderiv_even_neg_apply (hφ.differentiable one_ne_zero) hφ_even u (-v)
    simp only [neg_neg, hdfu, zero_apply] at h1; exact h1⟩
  have h0_not_Kc : (0 : E) ∉ Kc := fun h ↦ hc_pos.ne (hφ_zero.symm.trans h.1)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp
    (krasnoselskiiGenus_lt_top_of_isCompact hKc_comp h0_not_Kc).ne
  obtain ⟨dN, hdN_pos, hN_open, hN_symm, h0_not_clN, hN_gen⟩ :=
    exists_isOpen_superset_krasnoselskiiGenus_eq hKc_comp hKc_symm h0_not_Kc
  let d₀ : ℝ := dN / 2; have hd₀_pos : 0 < d₀ := half_pos hdN_pos
  have h2d₀ : 2 * d₀ = dN := by ring
  let N : Set E := thickening (2 * d₀) Kc
  have hN_eq : N = thickening dN Kc := by simp only [N, h2d₀]
  obtain ⟨δ₁, hδ₁_pos, μ, hμ_pos, hgrad⟩ :=
    exists_gradient_lower_bound_away_from_criticalSet hφ hps hd₀_pos
  let δ : ℝ := min (μ / 2) (Real.sqrt (min (δ₁ / 2) (α / 2)))
  have hδ_pos : 0 < δ :=
    lt_min (by positivity) (Real.sqrt_pos.mpr (lt_min (by positivity) (by positivity)))
  have hδ_le_half_μ : δ ≤ μ / 2 := min_le_left _ _
  have hδ_sq_le : δ ^ 2 ≤ min (δ₁ / 2) (α / 2) :=
    (sq_le_sq' (by linarith [Real.sqrt_nonneg (min (δ₁ / 2) (α / 2))]) (min_le_right _ _)).trans_eq
      (Real.sq_sqrt (le_min (by positivity) (by positivity)))
  have hδ_sq_δ₁ : δ ^ 2 ≤ δ₁ / 2 := hδ_sq_le.trans (min_le_left _ _)
  have hδ_sq_α : δ ^ 2 ≤ α / 2 := hδ_sq_le.trans (min_le_right _ _)
  let η : ℝ := min (min (δ₁ / 4) (α / 4)) (d₀ * δ / 4)
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨r, η, hη_pos, hr.symm, fun j hj ⟨hbj_ge, hbjr_le⟩ ↦ ?_⟩
  have hη_δ₁ : η ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_α : η ≤ α / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_dδ : η ≤ d₀ * δ / 4 := min_le_right _ _
  have hne_jr :
      {t : ℝ | ∃ A : Set E, RabinowitzAdmissible V R (j + r) A ∧ t = sSup (φ '' A)}.Nonempty :=
    let ⟨A, hA⟩ := exists_rabinowitzAdmissible V R (j + r); ⟨sSup (φ '' A), A, hA, rfl⟩
  obtain ⟨_, ⟨A₀, hA₀, rfl⟩, hA₀_lt⟩ := exists_lt_of_csInf_lt hne_jr
    (lt_add_of_pos_right (rabinowitzLevel V R φ (j + r)) hη_pos)
  obtain ⟨m, γ₀, Y₀, hjrm, hγ₀, hY₀_open, hY₀_symm, h0_not_clY₀, hY₀_gen, rfl⟩ := hA₀
  have : FiniteDimensional ℝ (V m) := hV_fin m
  have : ProperSpace (V m) := FiniteDimensional.proper ℝ (V m)
  have hRm_pos : 0 < R m := hρ_pos.trans (hρ_lt m)
  have : CompactSpace (closedBall (0 : V m) (R m)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V m) (R m))
  let Y₁ : Set (V m) := {v : V m | ∃ hv : v ∈ ball (0 : V m) (R m),
    γ₀ ⟨v, ball_subset_closedBall hv⟩ ∈ N}
  have hY₁_open : IsOpen Y₁ := by
    rw [Metric.isOpen_iff]; rintro v ⟨hv_ball, hvN⟩
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp isOpen_ball v hv_ball
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
      (γ₀.continuous.continuousAt.eventually ((hN_eq ▸ hN_open).mem_nhds hvN))
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun w hw ↦ ?_⟩
    have hw_ball : w ∈ ball (0 : V m) (R m) := hr₁ (Metric.ball_subset_ball (min_le_left _ _) hw)
    exact ⟨hw_ball, hr₂ (y := ⟨w, ball_subset_closedBall hw_ball⟩)
      ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))⟩
  have hY₁_symm : IsSymmetric Y₁ := by
    rintro v ⟨hv_ball, hvN⟩
    have hnv : -v ∈ ball (0 : V m) (R m) := by simpa [mem_ball_zero_iff, norm_neg] using hv_ball
    refine ⟨hnv, ?_⟩
    have heq : (⟨-v, ball_subset_closedBall hnv⟩ : closedBall (0 : V m) (R m)) =
        negClosedBall (V m) (R m) ⟨v, ball_subset_closedBall hv_ball⟩ := rfl
    rw [heq, hγ₀.1]; exact (hN_eq ▸ hN_symm) _ hvN
  have hclY₁_sub : closure Y₁ ⊆ closedBall (0 : V m) (R m) :=
    (closure_mono (s := Y₁) (t := ball (0 : V m) (R m)) fun _ h ↦ h.1).trans
      closure_ball_subset_closedBall
  have hclY₁_img : ∀ v (hv : v ∈ closure Y₁), γ₀ ⟨v, hclY₁_sub hv⟩ ∈ closure N := by
    intro v hv; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuous_iff.mp γ₀.continuous ⟨v, hclY₁_sub hv⟩ ε hε
    obtain ⟨w, ⟨hw_ball, hwN⟩, hdist⟩ := Metric.mem_closure_iff.mp hv δ' hδ'_pos
    refine ⟨γ₀ ⟨w, ball_subset_closedBall hw_ball⟩, hwN, ?_⟩
    rw [dist_comm]; exact hδ' ⟨w, ball_subset_closedBall hw_ball⟩ (by rwa [dist_comm])
  have h0_not_clY₁ : (0 : V m) ∉ closure Y₁ := fun h0 ↦ by
    have hmem := hclY₁_img 0 h0
    rw [map_zero_of_mem_oddBoundaryMapSpace hRm_pos.le hγ₀] at hmem
    exact (hN_eq ▸ h0_not_clN) hmem
  have hclY₁_gen : krasnoselskiiGenus (closure Y₁) ≤ (r : ℕ∞) := by
    have hg_img : closedBallOddExt γ₀ '' closure Y₁ ⊆ closure N := by
      rintro _ ⟨v, hv, rfl⟩; rw [closedBallOddExt_apply γ₀ (hclY₁_sub hv)]; exact hclY₁_img v hv
    calc krasnoselskiiGenus (closure Y₁)
      _ ≤ krasnoselskiiGenus (closedBallOddExt γ₀ '' closure Y₁) :=
        krasnoselskiiGenus_le_image (continuousOn_closedBallOddExt γ₀ hclY₁_sub)
          fun v hv ↦ closedBallOddExt_neg hγ₀ (hclY₁_sub hv)
      _ ≤ krasnoselskiiGenus (closure N) := krasnoselskiiGenus_mono hg_img
      _ = (r : ℕ∞) := by rw [hN_eq, hN_gen, ← hr]
  let Ytilde : Set (V m) := Y₀ ∪ Y₁
  have hYt_open : IsOpen Ytilde := hY₀_open.union hY₁_open
  have hYt_symm : IsSymmetric Ytilde := hY₀_symm.union hY₁_symm
  have h0_not_clYt : (0 : V m) ∉ closure Ytilde := by
    rw [closure_union]; exact fun h0 ↦ h0.elim h0_not_clY₀ h0_not_clY₁
  have hYt_gen : krasnoselskiiGenus (closure Ytilde) ≤ ((m - j : ℕ) : ℕ∞) := by
    rw [closure_union]
    calc krasnoselskiiGenus (closure Y₀ ∪ closure Y₁)
      _ ≤ krasnoselskiiGenus (closure Y₀) + krasnoselskiiGenus (closure Y₁) :=
        krasnoselskiiGenus_union_le isClosed_closure isClosed_closure
          hY₀_symm.closure hY₁_symm.closure
      _ ≤ ((m - (j + r) : ℕ) : ℕ∞) + (r : ℕ∞) := add_le_add hY₀_gen hclY₁_gen
      _ = (((m - (j + r)) + r : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ = ((m - j : ℕ) : ℕ∞) := by congr 1; omega
  let K : Set (closedBall (0 : V m) (R m)) := {x | x.val ∉ Ytilde}
  have hK_closed : IsClosed K := (hYt_open.preimage continuous_subtypeVal).isClosed_compl
  have hK_comp : IsCompact K := hK_closed.isCompact
  have hK_symm : ∀ x ∈ K, negClosedBall (V m) (R m) x ∈ K := fun x hx hmem ↦
    hx (by simpa using hYt_symm (-x.val) hmem)
  have hK_adm : ∀ γ ∈ oddBoundaryMapSpace (V m) (R m), RabinowitzAdmissible V R j (γ '' K) :=
    fun γ hγ ↦ ⟨m, γ, Ytilde, by omega, hγ, hYt_open, hYt_symm, h0_not_clYt, hYt_gen, rfl⟩
  have hK_nonempty : K.Nonempty := by
    obtain ⟨_, ⟨x, hxK, _⟩, _, _⟩ :=
      exists_mem_inter_sphere_of_rabinowitzAdmissible hcompl hE₂_closed
        hV_fin hV_dim hρ_pos hρ_lt hj (hK_adm γ₀ hγ₀)
    exact ⟨x, hxK⟩
  let Ψ : C(closedBall (0 : V m) (R m), E) → ℝ := fun γ ↦ sSup (φ '' (γ '' K))
  have hΨ_cont : Continuous Ψ := by
    have hcomp : Continuous (fun p : C(closedBall (0 : V m) (R m), E) × closedBall (0 : V m) (R m) ↦
        φ (p.1 p.2)) := hφ.continuous.comp continuous_eval
    have hcs := hK_comp.continuous_sSup
      (f := fun (γ : C(closedBall (0 : V m) (R m), E)) (x : closedBall (0 : V m) (R m)) ↦ φ (γ x))
      hcomp
    have heq : (fun (γ : C(closedBall (0 : V m) (R m), E)) ↦ sSup ((fun x ↦ φ (γ x)) '' K)) = Ψ :=
      funext fun γ ↦ by simp only [Ψ, Set.image_image]
    rwa [heq] at hcs
  have hΨ_ge : ∀ γ ∈ oddBoundaryMapSpace (V m) (R m), rabinowitzLevel V R φ j ≤ Ψ γ := fun γ hγ ↦
    csInf_le (bddBelow_rabinowitzLevel_set hcompl hE₂_closed hV_fin hV_dim hρ_pos hρ_lt
      hφ.continuous hbarrier hj).1 ⟨γ '' K, hK_adm γ hγ, rfl⟩
  have hΨ_bdd : BddBelow (Ψ '' oddBoundaryMapSpace (V m) (R m)) :=
    ⟨rabinowitzLevel V R φ j, by rintro _ ⟨γ, hγ, rfl⟩; exact hΨ_ge γ hγ⟩
  have hΨ_inf_ge : rabinowitzLevel V R φ j ≤ sInf (Ψ '' oddBoundaryMapSpace (V m) (R m)) :=
    le_csInf ((nonempty_oddBoundaryMapSpace (V m) (R m)).image Ψ)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact hΨ_ge γ hγ)
  have hΨ_γ₀_le : Ψ γ₀ ≤ c + η := by
    have hle := csSup_le_csSup (bddAbove_image_of_rabinowitzAdmissible hV_fin hφ.continuous
        ⟨m, γ₀, Y₀, hjrm, hγ₀, hY₀_open, hY₀_symm, h0_not_clY₀, hY₀_gen, rfl⟩)
      ((hK_nonempty.image γ₀).image φ) (image_mono (image_mono fun _ hx hx₀ ↦ hx (Or.inl hx₀)))
    linarith
  let ε_ek : ℝ := 2 * η; have hε_ek_pos : 0 < ε_ek := by positivity
  obtain ⟨γ_star, hγ_star_mem, hval_star, hdist_star, hek_strict⟩ :=
    ekeland_on_isClosed (isClosed_oddBoundaryMapSpace (V m) (R m))
      (hΨ_cont.lowerSemicontinuous.lowerSemicontinuousOn _) hΨ_bdd hε_ek_pos hd₀_pos hγ₀
      (by dsimp only [ε_ek]; linarith)
  have hΨ_star_le : Ψ γ_star ≤ c + η := by
    have : 0 ≤ (ε_ek / d₀) * dist γ_star γ₀ := by positivity
    linarith
  have hΨ_star_ge : c - η ≤ Ψ γ_star := hbj_ge.trans (hΨ_ge γ_star hγ_star_mem)
  let A_star : Set (closedBall (0 : V m) (R m)) := {x ∈ K | Ψ γ_star - δ ^ 2 ≤ φ (γ_star x)}
  have hA_star_closed : IsClosed A_star :=
    hK_closed.inter (isClosed_le continuous_const (hφ.continuous.comp γ_star.continuous))
  have hA_star_symm : ∀ x ∈ A_star, negClosedBall (V m) (R m) x ∈ A_star := fun x ⟨hxK, hxval⟩ ↦
    ⟨hK_symm x hxK, by rw [hγ_star_mem.1 x, hφ_even (γ_star x)]; exact hxval⟩
  have hA_star_disj : Disjoint A_star {x : closedBall (0 : V m) (R m) | ‖x.val‖ = R m} := by
    rw [disjoint_left]; intro x ⟨_, hxval⟩ hbdry; have hbdry' : ‖x.val‖ = R m := hbdry
    have hφx : φ (γ_star x) ≤ 0 := by
      rw [hγ_star_mem.2 x hbdry']
      exact hneg_bdry m (x.val : E) x.val.property (by change R m ≤ ‖x.val‖; exact hbdry'.ge)
    linarith
  have hA_star_grad : ∀ x ∈ A_star, (3 / 2) * δ < ‖fderiv ℝ φ (γ_star x)‖ := by
    intro x ⟨hxK, hxval⟩
    have hx_ball : x.val ∈ ball (0 : V m) (R m) := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.property) fun heq ↦
        (disjoint_left.mp hA_star_disj ⟨hxK, hxval⟩) heq
    have hγ_star_out : γ_star x ∉ thickening d₀ Kc := by
      intro hmem; obtain ⟨z, hzKc, hdist_z⟩ := mem_thickening_iff.mp hmem
      have hdist_pt : dist (γ_star x) (γ₀ x) ≤ d₀ :=
        (ContinuousMap.dist_apply_le_dist x).trans hdist_star
      have hdist_tri : dist (γ₀ x) z < 2 * d₀ := by
        calc dist (γ₀ x) z ≤ dist (γ₀ x) (γ_star x) + dist (γ_star x) z := dist_triangle _ _ _
          _ = dist (γ_star x) (γ₀ x) + dist (γ_star x) z := by rw [dist_comm]
          _ < d₀ + d₀ := add_lt_add_of_le_of_lt hdist_pt hdist_z
          _ = 2 * d₀ := by ring
      exact hxK (Or.inr ⟨hx_ball, mem_thickening_iff.mpr ⟨z, hzKc, hdist_tri⟩⟩)
    have hφ_le : φ (γ_star x) ≤ Ψ γ_star :=
      le_csSup (bddAbove_image_of_rabinowitzAdmissible hV_fin hφ.continuous
        (hK_adm γ_star hγ_star_mem)) (mem_image_of_mem φ (mem_image_of_mem γ_star hxK))
    have hμ_le : μ ≤ ‖fderiv ℝ φ (γ_star x)‖ :=
      hgrad (γ_star x) hγ_star_out (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith
  obtain ⟨W, hW_odd, hW_bdry, hW_norm, hW_desc, hW_steep⟩ :=
    exists_odd_tent_pseudogradient hφ hφ_even hγ_star_mem hA_star_closed.isCompact hA_star_symm
      hA_star_disj (by positivity) hA_star_grad
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := hK_nonempty.to_subtype
  let inclK : C(K, closedBall (0 : V m) (R m)) := ⟨Subtype.val, continuous_subtypeVal⟩
  let γ_K : C(K, E) := γ_star.comp inclK; let W_K : C(K, E) := W.comp inclK
  have hpathSup_eq (γ : C(closedBall (0 : V m) (R m), E)) :
      pathSupremum φ (γ.comp inclK) = Ψ γ := by
    rw [pathSupremum_def]; congr 1; ext y; simp [inclK, Set.mem_range, Set.mem_image]
  obtain ⟨t, ht_pos, ht_deform⟩ := exists_pathSupremum_add_smul_le hφ hδ_pos (γ₀ := γ_K) (W := W_K)
    (fun w ↦ hW_desc w.val) (fun w hw ↦ by
      rw [hpathSup_eq γ_star] at hw
      have hst : fderiv ℝ φ (γ_K w) (W_K w) ≤ -((3 / 2) * δ) := hW_steep w.val ⟨w.property, hw⟩
      linarith)
  have hcomp_eq : (γ_star + t • W).comp inclK = γ_K + t • W_K := by ext w; rfl
  rw [← hcomp_eq, hpathSup_eq (γ_star + t • W), hpathSup_eq γ_star] at ht_deform
  have hγ₁_mem : γ_star + t • W ∈ oddBoundaryMapSpace (V m) (R m) :=
    add_smul_mem_oddBoundaryMapSpace hγ_star_mem hW_odd hW_bdry t
  have hdist_le : dist (γ_star + t • W) γ_star ≤ t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact mul_le_of_le_one_right ht_pos.le ((ContinuousMap.norm_le W zero_le_one).mpr hW_norm)
  have hslope_le : ε_ek / d₀ ≤ δ / 2 := by rw [div_le_iff₀ hd₀_pos]; dsimp only [ε_ek]; linarith
  have hek_le : Ψ γ_star ≤ Ψ (γ_star + t • W) + (ε_ek / d₀) * dist (γ_star + t • W) γ_star := by
    rcases eq_or_ne (γ_star + t • W) γ_star with heq | hne
    · rw [heq]; simp
    · exact (hek_strict (γ_star + t • W) hγ₁_mem hne).le
  have hmul : (ε_ek / d₀) * dist (γ_star + t • W) γ_star ≤ (δ / 2) * t :=
    calc (ε_ek / d₀) * dist (γ_star + t • W) γ_star
      _ ≤ (ε_ek / d₀) * t := mul_le_mul_of_nonneg_left hdist_le (by positivity)
      _ ≤ (δ / 2) * t := mul_le_mul_of_nonneg_right hslope_le ht_pos.le
  nlinarith

end MinimaxMachinery

/-! ### Main Rabinowitz Symmetric Mountain Pass theorems -/

section SymmetricMountainPass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Rabinowitz Symmetric Mountain Pass Theorem.**
Let `E` be an infinite-dimensional real Banach space with a decomposition `E = E₁ ⊕ E₂`, where
`E₁` is finite-dimensional and `E₂` is closed. Let `φ : E → ℝ` be an even $C^1$ functional with
`φ 0 = 0` satisfying:
- levelwise Palais--Smale compactness `IsPalaisSmaleAt φ c` at every positive level `c > 0`,
- a geometric sphere barrier on `E₂`: there exist `ρ > 0` and `α > 0` such that `α ≤ φ u` for all
  `u ∈ E₂` with `‖u‖ = ρ`,
- nonpositivity at infinity on every finite-dimensional subspace `W`: there exists `R > 0` such
  that `φ u ≤ 0` for all `u ∈ W` with `R ≤ ‖u‖`.

Then `φ` possesses a sequence of critical points `u : ℕ → E` with strictly positive critical values
diverging to `+∞` (`∀ n, fderiv ℝ φ (u n) = 0 ∧ α ≤ φ (u n)` and
`Tendsto (fun n ↦ φ (u n)) atTop atTop`). -/
theorem rabinowitz_symmetricMountainPass
    (hinf : ¬ FiniteDimensional ℝ E)
    {E₁ E₂ : Submodule ℝ E} [FiniteDimensional ℝ E₁] (hcompl : IsCompl E₁ E₂)
    (hE₂_closed : IsClosed (E₂ : Set E))
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ x, φ (-x) = φ x) (hφ_zero : φ 0 = 0)
    (hps : ∀ c > 0, IsPalaisSmaleAt φ c)
    {ρ α : ℝ} (hρ_pos : 0 < ρ) (hα_pos : 0 < α)
    (hbarrier : ∀ u ∈ E₂, ‖u‖ = ρ → α ≤ φ u)
    (hfin_neg : ∀ W : Submodule ℝ E, FiniteDimensional ℝ W →
      ∃ R > 0, ∀ u ∈ W, R ≤ ‖u‖ → φ u ≤ 0) :
    ∃ u : ℕ → E, (∀ n, fderiv ℝ φ (u n) = 0) ∧ (∀ n, α ≤ φ (u n)) ∧
      Tendsto (fun n ↦ φ (u n)) atTop atTop := by
  obtain ⟨V, hV_fin, hV_dim⟩ := exists_finrank_subspace_chain (E := E) hinf
  have hR_ex (m : ℕ) : ∃ r : ℝ, ρ < r ∧ ∀ x ∈ V m, r ≤ ‖x‖ → φ x ≤ 0 := by
    obtain ⟨R₀, _, hR₀⟩ := hfin_neg (V m) (hV_fin m)
    exact ⟨max R₀ (ρ + 1), lt_of_lt_of_le (lt_add_one ρ) (le_max_right _ _),
      fun x hx hnorm ↦ hR₀ x hx ((le_max_left R₀ (ρ + 1)).trans hnorm)⟩
  choose R hρ_lt hneg_bdry using hR_ex
  let k₁ : ℕ := Module.finrank ℝ E₁
  let b : ℕ → ℝ := fun n ↦ rabinowitzLevel V R φ (k₁ + 1 + n)
  have hb_ge (n : ℕ) : α ≤ b n :=
    (bddBelow_rabinowitzLevel_set hcompl hE₂_closed hV_fin hV_dim hρ_pos hρ_lt hφ.continuous
      hbarrier (by omega : k₁ < k₁ + 1 + n)).2
  have hb_mono : Monotone b := fun n₁ n₂ hn ↦
    rabinowitzLevel_mono hcompl hE₂_closed hV_fin hV_dim hρ_pos hρ_lt hφ.continuous hbarrier
      (by omega : k₁ < k₁ + 1 + n₁) (by omega)
  have hb_crit (n : ℕ) : ∃ u : E, fderiv ℝ φ u = 0 ∧ φ u = b n := by
    by_contra! hno
    obtain ⟨r, η, hη_pos, hgen_r, hcontra⟩ := not_rabinowitzLevel_in_band_of_genus hcompl hE₂_closed
      hV_fin hV_dim hρ_pos hα_pos hρ_lt hφ hφ_even hφ_zero hneg_bdry hbarrier
      (hb_ge n) (hps (b n) (hα_pos.trans_le (hb_ge n)))
    have hemp : {u : E | φ u = b n ∧ fderiv ℝ φ u = 0} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hval hdf; exact hno u hdf hval
    rw [hemp, krasnoselskiiGenus_empty] at hgen_r
    have hr0 : r = 0 := Nat.cast_injective (hgen_r.symm : ((r : ℕ∞) = (0 : ℕ)))
    subst hr0
    exact hcontra (k₁ + 1 + n) (by omega) ⟨by linarith, by simp [b]⟩
  have hb_tendsto : Tendsto b atTop atTop := by
    by_contra hnot
    have hbdd : BddAbove (range b) := by
      by_contra hnot_bdd
      refine hnot (Filter.tendsto_atTop.mpr fun M ↦ ?_)
      have hex : ∃ n : ℕ, M ≤ b n := by
        by_contra! hlt; exact hnot_bdd ⟨M, forall_mem_range.mpr fun n ↦ (hlt n).le⟩
      obtain ⟨N, hN⟩ := hex
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN.trans (hb_mono hn)⟩
    let c : ℝ := ⨆ n, b n
    have hc_ge : α ≤ c := (hb_ge 0).trans (le_ciSup hbdd 0)
    have hlim : Tendsto b atTop (𝓝 c) := tendsto_atTop_ciSup hb_mono hbdd
    obtain ⟨r, η, hη_pos, _, hcontra⟩ := not_rabinowitzLevel_in_band_of_genus hcompl hE₂_closed
      hV_fin hV_dim hρ_pos hα_pos hρ_lt hφ hφ_even hφ_zero hneg_bdry hbarrier
      hc_ge (hps c (hα_pos.trans_le hc_ge))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim η hη_pos
    have hN_ge : c - η ≤ b N := by
      have hdist := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hdist; linarith
    have hNr_le : rabinowitzLevel V R φ (k₁ + 1 + N + r) ≤ c := by
      have heq : k₁ + 1 + N + r = k₁ + 1 + (N + r) := by omega
      rw [heq]; exact le_ciSup hbdd (N + r)
    exact hcontra (k₁ + 1 + N) (by omega) ⟨hN_ge, hNr_le⟩
  choose u hu_crit hu_val using hb_crit
  refine ⟨u, hu_crit, fun n ↦ by rw [hu_val n]; exact hb_ge n, ?_⟩
  simpa only [hu_val] using hb_tendsto

/-- **Rabinowitz Symmetric Mountain Pass Theorem (full-sphere barrier specialization).**
Specialization of `TauCeti.rabinowitz_symmetricMountainPass` to `E₁ = ⊥`, `E₂ = ⊤`, where the
geometric barrier holds on the entire sphere `‖u‖ = ρ` and `φ` satisfies the global Palais--Smale
condition `TauCeti.IsPalaisSmale φ`. -/
theorem symmetricMountainPass_of_sphere_barrier
    (hinf : ¬ FiniteDimensional ℝ E)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ x, φ (-x) = φ x) (hφ_zero : φ 0 = 0)
    (hps : IsPalaisSmale φ)
    {ρ α : ℝ} (hρ_pos : 0 < ρ) (hα_pos : 0 < α)
    (hbarrier : ∀ u : E, ‖u‖ = ρ → α ≤ φ u)
    (hfin_neg : ∀ W : Submodule ℝ E, FiniteDimensional ℝ W →
      ∃ R > 0, ∀ u ∈ W, R ≤ ‖u‖ → φ u ≤ 0) :
    ∃ u : ℕ → E, (∀ n, fderiv ℝ φ (u n) = 0) ∧ (∀ n, α ≤ φ (u n)) ∧
      Tendsto (fun n ↦ φ (u n)) atTop atTop :=
  rabinowitz_symmetricMountainPass hinf (E₁ := ⊥) (E₂ := ⊤) isCompl_bot_top isClosed_univ hφ
    hφ_even hφ_zero (fun c _ ↦ hps.isPalaisSmaleAt c) hρ_pos hα_pos
    (fun u _ hu ↦ hbarrier u hu) hfin_neg

end SymmetricMountainPass

/-! ### Domain-authentic non-vacuity witness on `ℓ²(ℕ, ℝ)` -/

section Witness

/-- On the infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)`, the even smooth functional
`φ(u) = (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4` satisfies `φ 0 = 0`, the unit-sphere barrier
`∀ u, ‖u‖ = 1 → 1 / 4 ≤ φ u`, and the finite-dimensional negative-growth condition on every
subspace `W`, confirming non-vacuity of the geometric hypotheses of
`TauCeti.rabinowitz_symmetricMountainPass` and `TauCeti.symmetricMountainPass_of_sphere_barrier`. -/
theorem exists_symmetricMountainPass_barrier_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let φ : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖u‖ ^ 4
    ¬ FiniteDimensional ℝ E ∧
      ContDiff ℝ 1 φ ∧ (∀ u, φ (-u) = φ u) ∧ φ 0 = 0 ∧
      (∀ u : E, ‖u‖ = 1 → (1 / 4 : ℝ) ≤ φ u) ∧
      (∀ W : Submodule ℝ E, FiniteDimensional ℝ W →
        ∃ R > 0, ∀ u ∈ W, R ≤ ‖u‖ → φ u ≤ 0) := by
  intro E φ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hfin
    have hsum_eval : ∀ (t : Finset ℕ) (g : ℕ → ℝ) (i : ℕ),
        (∑ j ∈ t, g j • lp.single (2 : ENNReal) j (1 : ℝ) : E) i =
          ∑ j ∈ t, g j * (lp.single (2 : ENNReal) j (1 : ℝ) : E) i := by
      intro t g i
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a • lp.single (2 : ENNReal) a (1 : ℝ) +
          ∑ j ∈ t, g j • lp.single (2 : ENNReal) j (1 : ℝ) : E) i = _
        rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    have hlin : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (2 : ENNReal) n (1 : ℝ)) := by
      refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_
      have hval := congrArg (fun f : E ↦ (f : ℕ → ℝ) i) hsum
      rw [hsum_eval s g i, FunLike.coe_zero, Pi.zero_apply] at hval
      have hsingle : ∀ j ∈ s, g j * (lp.single (2 : ENNReal) j (1 : ℝ) : E) i =
          if j = i then g i else 0 := fun j _ ↦ by
        split_ifs with hji
        · subst hji; simp
        · simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hji)]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' s i] at hval
      simpa [hi] using hval
    have hfin_nat : Finite ℕ := hlin.finite
    exact not_finite ℕ
  · have hsq : ContDiff ℝ 1 (fun u : E ↦ ‖u‖ ^ 2) := by
      have : (fun u : E ↦ ‖u‖ ^ 2) = fun u : E ↦ @inner ℝ E _ u u :=
        funext fun u ↦ (real_inner_self_eq_norm_sq u).symm
      rw [this]; exact (contDiff_id.inner ℝ contDiff_id).of_le le_top
    have hquad : ContDiff ℝ 1 (fun u : E ↦ ‖u‖ ^ 4) := by
      have : (fun u : E ↦ ‖u‖ ^ 4) = fun u : E ↦ (‖u‖ ^ 2) ^ 2 := funext fun u ↦ by ring
      rw [this]; exact hsq.pow 2
    exact (contDiff_const (c := (1 / 2 : ℝ)).mul hsq).sub
      (contDiff_const (c := (1 / 4 : ℝ)).mul hquad)
  · intro u; simp [φ]
  · simp [φ]
  · intro u hu; simp [φ, hu]; norm_num
  · intro W _
    refine ⟨2, two_pos, fun u _ hu ↦ ?_⟩
    dsimp only [φ]
    have hsq_ge : (4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith
    have h4 : ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
    nlinarith

end Witness

end TauCeti
