/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear Convex Tikhonov Regularization: Attainment and Moreau Preservation

Foundational Hilbert- and Banach-space infrastructure for nonlinear convex Tikhonov regularization:

1. **Minimizer sets and minimum-norm minimizers**: `ConvexTikhonov.argminSet`, closedness under
   lower semicontinuity (`ConvexTikhonov.isClosed_argminSet`), convexity under convex real epigraph
   (`ConvexTikhonov.convex_argminSet`), and the canonical minimum-norm minimizer
   `ConvexTikhonov.minNormArgmin` selected via the Hilbert projection theorem
   (`exists_norm_eq_iInf_of_complete_convex` at `0`), with variational inner-product and norm
   characterizations (`ConvexTikhonov.inner_minNormArgmin_sub_nonneg`,
   `ConvexTikhonov.eq_minNormArgmin_of_norm_le`, `ConvexTikhonov.eq_minNormArgmin_iff`,
   `ConvexTikhonov.minNormArgmin_eq_of_singleton`).
2. **Banach-space strong convexity attainment**:
`ConvexTikhonov.strongConvexOn_bddBelow_of_continuous` and
   `ConvexTikhonov.strongConvexOn_existsUnique_isMinOn_of_continuous` on arbitrary real Banach
   spaces
   `[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]` without finite-dimensionality or
   inner-product assumptions, together with
   `ConvexTikhonov.strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn_univ`
   and `ConvexTikhonov.strongConvexOn_tendsto_of_tendsto_isMinOn`.
3. **Moreau–Yosida minimizer preservation**:
   `ConvexTikhonov.isMinOn_moreauEnvelope_iff_mem_argminSet`,
   `ConvexTikhonov.argminSet_coe_moreauEnvelope`,
   `ConvexTikhonov.moreauEnvelope_eq_toReal_of_mem_argminSet`, and
   `ConvexTikhonov.minNormArgmin_coe_moreauEnvelope`.
4. **Tikhonov regularized points and values**: `ConvexTikhonov.tikhonovPoint` and
   `ConvexTikhonov.tikhonovValue`, including totalized behavior for `ε ≤ 0`
   (`ConvexTikhonov.tikhonovPoint_of_nonpos`, `ConvexTikhonov.tikhonovValue_of_nonpos`) and
   finite-energy, strong quadratic minimality, subdifferential, and smooth gradient
   characterizations for `0 < ε` (`ConvexTikhonov.apply_tikhonovPoint_ne_top`,
   `ConvexTikhonov.tikhonovValue_eq_toReal_add_half_mul_norm_sq`,
   `ConvexTikhonov.tikhonovValue_add_half_mul_norm_sub_sq_le`,
   `ConvexTikhonov.tikhonovValue_le_toReal_add_half_mul_norm_sq`,
   `ConvexTikhonov.neg_smul_tikhonovPoint_mem_subdifferential`,
   `ConvexTikhonov.grad_add_smul_tikhonovPoint_eq_zero`,
   `ConvexTikhonov.eq_tikhonovPoint_of_grad_add_smul_eq_zero`).
5. **Non-vacuity and selection witnesses**: explicit quadratic Tikhonov formula on Hilbert spaces
   (`ConvexTikhonov.tikhonovPoint_half_norm_sub_sq`,
   `ConvexTikhonov.tikhonovValue_half_norm_sub_sq`,
   `ConvexTikhonov.exists_nontrivial_tikhonovPoint_half_norm_sub_sq`) and a 2D non-unique minimizer
   selection witness on `EuclideanSpace ℝ (Fin 2)`
   (`ConvexTikhonov.minNormArgmin_twoDimSumSubOneSq`,
   `ConvexTikhonov.tikhonovPoint_twoDimSumSubOneSq`).

## Main declarations

* `ConvexTikhonov.argminSet`, `ConvexTikhonov.argminSet_def`, `ConvexTikhonov.mem_argminSet_iff`,
  `ConvexTikhonov.mem_argminSet_iff_isMinOn`, `ConvexTikhonov.mem_argminSet_coe_iff`,
  `ConvexTikhonov.argminSet_eq_sublevel`, `ConvexTikhonov.isClosed_argminSet`,
  `ConvexTikhonov.isComplete_argminSet`, `ConvexTikhonov.convex_argminSet`,
  `ConvexTikhonov.apply_le_of_mem_argminSet`, `ConvexTikhonov.apply_eq_of_mem_argminSet`,
  `ConvexTikhonov.apply_ne_top_of_mem_argminSet`.
* `ConvexTikhonov.minNormArgmin`, `ConvexTikhonov.minNormArgmin_def`,
  `ConvexTikhonov.minNormArgmin_mem`, `ConvexTikhonov.norm_minNormArgmin_eq_iInf`,
  `ConvexTikhonov.norm_minNormArgmin_le`, `ConvexTikhonov.inner_minNormArgmin_sub_nonneg`,
  `ConvexTikhonov.eq_minNormArgmin_of_norm_le`, `ConvexTikhonov.eq_minNormArgmin_iff`,
  `ConvexTikhonov.eq_minNormArgmin_iff_inner_nonneg`, `ConvexTikhonov.minNormArgmin_congr`,
  `ConvexTikhonov.minNormArgmin_eq_of_singleton`.
* `ConvexTikhonov.strongConvexOn_bddBelow_of_continuous`,
  `ConvexTikhonov.strongConvexOn_existsUnique_isMinOn_of_continuous`,
  `ConvexTikhonov.strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn_univ`,
  `ConvexTikhonov.strongConvexOn_tendsto_of_tendsto_isMinOn`.
* `ConvexTikhonov.isMinOn_moreauEnvelope_iff_mem_argminSet`,
  `ConvexTikhonov.argminSet_coe_moreauEnvelope`,
  `ConvexTikhonov.moreauEnvelope_eq_toReal_of_mem_argminSet`,
  `ConvexTikhonov.minNormArgmin_coe_moreauEnvelope`.
* `ConvexTikhonov.tikhonovPoint`, `ConvexTikhonov.tikhonovValue`,
  `ConvexTikhonov.tikhonovPoint_def`, `ConvexTikhonov.tikhonovValue_def`,
  `ConvexTikhonov.tikhonovPoint_of_nonpos`, `ConvexTikhonov.tikhonovValue_of_nonpos`,
  `ConvexTikhonov.tikhonovValue_of_nonpos_eq_toReal`,
  `ConvexTikhonov.tikhonovPoint_of_nonpos_eq_zero`, `ConvexTikhonov.apply_tikhonovPoint_ne_top`,
  `ConvexTikhonov.tikhonovValue_eq_toReal_add_half_mul_norm_sq`,
  `ConvexTikhonov.tikhonovValue_add_half_mul_norm_sub_sq_le`,
  `ConvexTikhonov.tikhonovValue_le_toReal_add_half_mul_norm_sq`,
  `ConvexTikhonov.apply_tikhonovPoint_add_half_mul_norm_sq_le`,
  `ConvexTikhonov.tikhonovPoint_isMinOn`, `ConvexTikhonov.eq_tikhonovPoint_iff_isMinOn`,
  `ConvexTikhonov.neg_smul_tikhonovPoint_mem_subdifferential`,
  `ConvexTikhonov.eq_tikhonovPoint_iff_neg_smul_mem_subdifferential`,
  `ConvexTikhonov.grad_add_smul_tikhonovPoint_eq_zero`,
  `ConvexTikhonov.eq_tikhonovPoint_of_grad_add_smul_eq_zero`,
  `ConvexTikhonov.eq_tikhonovPoint_iff_grad_add_smul_eq_zero`.
* `ConvexTikhonov.tikhonovPoint_half_norm_sub_sq`,
  `ConvexTikhonov.tikhonovValue_half_norm_sub_sq`,
  `ConvexTikhonov.exists_nontrivial_tikhonovPoint_half_norm_sub_sq`,
  `ConvexTikhonov.minNormArgmin_twoDimSumSubOneSq`,
  `ConvexTikhonov.tikhonovPoint_twoDimSumSubOneSq`.

## References

* Hedy Attouch, Aicha Balhag, Zaki Chbani, Hassan Riahi, *Damped inertial dynamics with
  vanishing Tikhonov regularization: strong asymptotic convergence towards the minimum norm
  solution*, arXiv:2108.00203 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace ConvexTikhonov

/-! ### Global minimizer sets -/

section ArgminSet

variable {E : Type*}

/-- The global minimizer set `{x | ∀ y, φ x ≤ φ y}` of an extended-real functional `φ : E → EReal`.
-/
def argminSet (φ : E → EReal) : Set E := {x | ∀ y, φ x ≤ φ y}

/-- Defining formula for `ConvexTikhonov.argminSet`. -/
theorem argminSet_def (φ : E → EReal) : argminSet φ = {x | ∀ y, φ x ≤ φ y} := rfl

/-- Pointwise membership characterization of `ConvexTikhonov.argminSet`. -/
@[simp, grind =]
theorem mem_argminSet_iff {φ : E → EReal} {x : E} : x ∈ argminSet φ ↔ ∀ y, φ x ≤ φ y := Iff.rfl

/-- Equivalence between `x ∈ argminSet φ` and `IsMinOn φ Set.univ x`. -/
theorem mem_argminSet_iff_isMinOn {φ : E → EReal} {x : E} :
    x ∈ argminSet φ ↔ IsMinOn φ Set.univ x := by
  rw [mem_argminSet_iff, isMinOn_univ_iff]

/-- Equivalence between `x ∈ argminSet (fun y ↦ (f y : EReal))` and `IsMinOn f Set.univ x` for a
real-valued function `f : E → ℝ`. -/
theorem mem_argminSet_coe_iff {f : E → ℝ} {x : E} :
    x ∈ argminSet (fun y ↦ (f y : EReal)) ↔ IsMinOn f Set.univ x := by
  simp only [mem_argminSet_iff, EReal.coe_le_coe_iff, isMinOn_univ_iff]

/-- Pointwise optimality bound at a member of `argminSet φ`. -/
theorem apply_le_of_mem_argminSet {φ : E → EReal} {x : E} (hx : x ∈ argminSet φ) (y : E) :
    φ x ≤ φ y :=
  hx y

/-- All members of `argminSet φ` attain the same value of `φ`. -/
theorem apply_eq_of_mem_argminSet {φ : E → EReal} {x y : E} (hx : x ∈ argminSet φ)
    (hy : y ∈ argminSet φ) : φ x = φ y :=
  le_antisymm (hx y) (hy x)

/-- For a proper functional `φ`, any global minimizer `x ∈ argminSet φ` has finite value
`φ x ≠ ⊤`. -/
theorem apply_ne_top_of_mem_argminSet {φ : E → EReal} (hφ : IsProper φ) {x : E}
    (hx : x ∈ argminSet φ) : φ x ≠ ⊤ :=
  let ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  ne_top_of_le_ne_top hx₀ (hx x₀)

/-- Sublevel representation `argminSet φ = {x | φ x ≤ ⨅ y, φ y}`. -/
theorem argminSet_eq_sublevel (φ : E → EReal) : argminSet φ = {x | φ x ≤ ⨅ y, φ y} := by
  ext x
  simp only [mem_argminSet_iff, mem_ofPred_eq, le_iInf_iff]

/-- The global minimizer set `argminSet φ` is closed whenever `φ` is lower semicontinuous. -/
theorem isClosed_argminSet [TopologicalSpace E] {φ : E → EReal} (hlsc : LowerSemicontinuous φ) :
    IsClosed (argminSet φ) := by
  rw [argminSet_eq_sublevel]
  exact hlsc.isClosed_preimage (⨅ y, φ y)

/-- In any complete uniform space, `argminSet φ` is complete whenever `φ` is lower semicontinuous.
-/
theorem isComplete_argminSet [UniformSpace E] [CompleteSpace E] {φ : E → EReal}
    (hlsc : LowerSemicontinuous φ) : IsComplete (argminSet φ) :=
  (isClosed_argminSet hlsc).isComplete

/-- The global minimizer set `argminSet φ` is convex whenever `φ` has convex real epigraph. -/
theorem convex_argminSet [AddCommMonoid E] [Module ℝ E] {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) : Convex ℝ (argminSet φ) := by
  rw [argminSet_eq_sublevel]
  exact convex_sublevel_of_convex_epigraph hconv (⨅ y, φ y)

end ArgminSet

/-! ### Minimum-norm minimizers in inner product spaces -/

section MinNormArgmin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The canonical minimum-norm global minimizer of `φ : H → EReal`, defined via the Hilbert
projection theorem (`exists_norm_eq_iInf_of_complete_convex` onto `argminSet φ` from `0`) when
`argminSet φ` is nonempty, complete, and convex, and defaulting to `0` otherwise. -/
def minNormArgmin (φ : H → EReal) : H :=
  @dite H ((argminSet φ).Nonempty ∧ IsComplete (argminSet φ) ∧ Convex ℝ (argminSet φ))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0))
    (fun _ ↦ 0)

/-- Defining `dite` formula for `ConvexTikhonov.minNormArgmin`. -/
theorem minNormArgmin_def (φ : H → EReal) :
    minNormArgmin φ = @dite H
      ((argminSet φ).Nonempty ∧ IsComplete (argminSet φ) ∧ Convex ℝ (argminSet φ))
      (Classical.propDecidable _)
      (fun h ↦ Classical.choose (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0))
      (fun _ ↦ 0) :=
  rfl

private lemma minNormArgmin_spec {φ : H → EReal} (hne : (argminSet φ).Nonempty)
    (hcomp : IsComplete (argminSet φ)) (hconv : Convex ℝ (argminSet φ)) :
    minNormArgmin φ ∈ argminSet φ ∧
      ‖0 - minNormArgmin φ‖ = ⨅ w : argminSet φ, ‖0 - (w : H)‖ := by
  have h : (argminSet φ).Nonempty ∧ IsComplete (argminSet φ) ∧ Convex ℝ (argminSet φ) :=
    ⟨hne, hcomp, hconv⟩
  rw [minNormArgmin_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1 h.2.2 0)

/-- When `argminSet φ` is nonempty, complete, and convex, `minNormArgmin φ` belongs to
`argminSet φ`. -/
theorem minNormArgmin_mem {φ : H → EReal} (hne : (argminSet φ).Nonempty)
    (hcomp : IsComplete (argminSet φ)) (hconv : Convex ℝ (argminSet φ)) :
    minNormArgmin φ ∈ argminSet φ :=
  (minNormArgmin_spec hne hcomp hconv).1

/-- When `argminSet φ` is nonempty, complete, and convex, `‖minNormArgmin φ‖` equals the infimal
norm over `argminSet φ`. -/
theorem norm_minNormArgmin_eq_iInf {φ : H → EReal} (hne : (argminSet φ).Nonempty)
    (hcomp : IsComplete (argminSet φ)) (hconv : Convex ℝ (argminSet φ)) :
    ‖minNormArgmin φ‖ = ⨅ w : argminSet φ, ‖(w : H)‖ := by
  simpa only [zero_sub, norm_neg] using (minNormArgmin_spec hne hcomp hconv).2

/-- Minimality in norm: for any `y ∈ argminSet φ`, `‖minNormArgmin φ‖ ≤ ‖y‖` whenever
`argminSet φ` is complete and convex. -/
theorem norm_minNormArgmin_le {φ : H → EReal} (hcomp : IsComplete (argminSet φ))
    (hconv : Convex ℝ (argminSet φ)) {y : H} (hy : y ∈ argminSet φ) :
    ‖minNormArgmin φ‖ ≤ ‖y‖ := by
  have hne : (argminSet φ).Nonempty := ⟨y, hy⟩
  rw [norm_minNormArgmin_eq_iInf hne hcomp hconv]
  exact ciInf_le (f := fun w : argminSet φ ↦ ‖(w : H)‖)
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg (w : H)⟩ ⟨y, hy⟩

/-- Variational inequality for the minimum-norm minimizer: for every `y ∈ argminSet φ`,
`0 ≤ ⟪minNormArgmin φ, y - minNormArgmin φ⟫` whenever `argminSet φ` is complete and convex. -/
theorem inner_minNormArgmin_sub_nonneg {φ : H → EReal} (hcomp : IsComplete (argminSet φ))
    (hconv : Convex ℝ (argminSet φ)) {y : H} (hy : y ∈ argminSet φ) :
    0 ≤ ⟪minNormArgmin φ, y - minNormArgmin φ⟫ := by
  have hne : (argminSet φ).Nonempty := ⟨y, hy⟩
  have hspec := minNormArgmin_spec hne hcomp hconv
  have hle := (norm_eq_iInf_iff_real_inner_le_zero hconv hspec.1).1 hspec.2 y hy
  rw [zero_sub, inner_neg_left] at hle
  linarith

/-- Uniqueness of the minimum-norm minimizer: any `x ∈ argminSet φ` satisfying
`‖x‖ ≤ ‖minNormArgmin φ‖` equals `minNormArgmin φ` whenever `argminSet φ` is complete and convex.
-/
theorem eq_minNormArgmin_of_norm_le {φ : H → EReal} (hcomp : IsComplete (argminSet φ))
    (hconv : Convex ℝ (argminSet φ)) {x : H} (hx : x ∈ argminSet φ)
    (hle : ‖x‖ ≤ ‖minNormArgmin φ‖) : x = minNormArgmin φ := by
  set p := minNormArgmin φ
  have hvi := inner_minNormArgmin_sub_nonneg hcomp hconv hx
  have hsq : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪p, x⟫ + ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm x p]
  have hinner_eq : ⟪p, x⟫ = ⟪p, p⟫ + ⟪p, x - p⟫ := by
    rw [← inner_add_right, add_sub_cancel]
  have hpsq : ⟪p, p⟫ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
  have hnorm_sq : ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
  have hdiff_nonpos : ‖x - p‖ ^ 2 ≤ 0 := by linarith
  have hdiff0 : ‖x - p‖ = 0 := by nlinarith [norm_nonneg (x - p)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hdiff0)

/-- Norm-minimality characterization of `minNormArgmin φ`: `x = minNormArgmin φ` if and only if
`x ∈ argminSet φ` and `‖x‖ ≤ ‖y‖` for all `y ∈ argminSet φ`. -/
theorem eq_minNormArgmin_iff {φ : H → EReal} (hne : (argminSet φ).Nonempty)
    (hcomp : IsComplete (argminSet φ)) (hconv : Convex ℝ (argminSet φ)) {x : H} :
    x = minNormArgmin φ ↔ x ∈ argminSet φ ∧ ∀ y ∈ argminSet φ, ‖x‖ ≤ ‖y‖ := by
  refine ⟨fun hx ↦ hx ▸ ⟨minNormArgmin_mem hne hcomp hconv,
    fun y hy ↦ norm_minNormArgmin_le hcomp hconv hy⟩, fun ⟨hx, hmin⟩ ↦ ?_⟩
  exact eq_minNormArgmin_of_norm_le hcomp hconv hx (hmin _ (minNormArgmin_mem hne hcomp hconv))

/-- Variational-inequality characterization of `minNormArgmin φ`: `x = minNormArgmin φ` if and only
if `x ∈ argminSet φ` and `0 ≤ ⟪x, y - x⟫` for all `y ∈ argminSet φ`. -/
theorem eq_minNormArgmin_iff_inner_nonneg {φ : H → EReal} (hne : (argminSet φ).Nonempty)
    (hcomp : IsComplete (argminSet φ)) (hconv : Convex ℝ (argminSet φ)) {x : H} :
    x = minNormArgmin φ ↔ x ∈ argminSet φ ∧ ∀ y ∈ argminSet φ, 0 ≤ ⟪x, y - x⟫ := by
  refine ⟨fun hx ↦ hx ▸ ⟨minNormArgmin_mem hne hcomp hconv,
    fun y hy ↦ inner_minNormArgmin_sub_nonneg hcomp hconv hy⟩, fun ⟨hx, hvi⟩ ↦ ?_⟩
  refine eq_minNormArgmin_of_norm_le hcomp hconv hx ?_
  set p := minNormArgmin φ
  have hp_mem : p ∈ argminSet φ := minNormArgmin_mem hne hcomp hconv
  have hxy := hvi p hp_mem
  have hsq : ‖x - p‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪x, p - x⟫ - ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have hle_sq : ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 := by linarith [sq_nonneg ‖x - p‖]
  nlinarith [norm_nonneg x, norm_nonneg p]

/-- Congruence of `minNormArgmin`: functionals with identical minimizer sets share the same
minimum-norm minimizer. -/
theorem minNormArgmin_congr {φ ψ : H → EReal} (h : argminSet φ = argminSet ψ) :
    minNormArgmin φ = minNormArgmin ψ := by
  have key : ∀ S₁ S₂ : Set H, S₁ = S₂ →
      @dite H (S₁.Nonempty ∧ IsComplete S₁ ∧ Convex ℝ S₁) (Classical.propDecidable _)
        (fun hs ↦ Classical.choose (exists_norm_eq_iInf_of_complete_convex hs.1 hs.2.1 hs.2.2 0))
        (fun _ ↦ 0) =
      @dite H (S₂.Nonempty ∧ IsComplete S₂ ∧ Convex ℝ S₂) (Classical.propDecidable _)
        (fun hs ↦ Classical.choose (exists_norm_eq_iInf_of_complete_convex hs.1 hs.2.1 hs.2.2 0))
        (fun _ ↦ 0) := by
    intro S₁ S₂ hS
    subst hS
    rfl
  rw [minNormArgmin_def, minNormArgmin_def]
  exact key (argminSet φ) (argminSet ψ) h

/-- When `argminSet φ = {xStar}` is a singleton, `minNormArgmin φ = xStar` (without requiring
completeness of `H`). -/
theorem minNormArgmin_eq_of_singleton {φ : H → EReal} {xStar : H}
    (harg : argminSet φ = {xStar}) : minNormArgmin φ = xStar := by
  have hne : (argminSet φ).Nonempty := by rw [harg]; exact singleton_nonempty xStar
  have hcomp : IsComplete (argminSet φ) := by rw [harg]; exact isCompact_singleton.isComplete
  have hconv : Convex ℝ (argminSet φ) := by rw [harg]; exact convex_singleton xStar
  have hmem : minNormArgmin φ ∈ argminSet φ := minNormArgmin_mem hne hcomp hconv
  rwa [harg, mem_singleton_iff] at hmem

end MinNormArgmin

/-! ### Strong convexity attainment in arbitrary real Banach spaces -/

section BanachStrongConvex

private lemma strongConvexOn_quadratic_lower_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℝ} {f : E → ℝ} (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hc : ContinuousAt f 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : E, f 0 - 1 + m / 2 * ‖x‖ ^ 2 - B * ‖x‖ ≤ f x := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδ_lt : δ < r := half_lt_self hr
  have hnear : ∀ z : E, ‖z‖ ≤ δ → f 0 - 1 ≤ f z := fun z hz ↦ by
    have hd : dist z 0 < r := by simpa only [dist_zero_right] using hz.trans_lt hδ_lt
    have hfz := hball hd
    rw [Real.dist_eq, abs_lt] at hfz
    linarith
  set B : ℝ := m * δ / 2 + 1 / δ
  have hB : 0 < B := by positivity
  refine ⟨B, hB, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ δ
  · have hquad_nonpos : m / 2 * ‖x‖ ^ 2 - B * ‖x‖ ≤ 0 := by
      have hfac : m / 2 * ‖x‖ ^ 2 - B * ‖x‖ = ‖x‖ * (m / 2 * (‖x‖ - δ) - 1 / δ) := by
        dsimp only [B]; ring
      rw [hfac]
      refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg x) ?_
      have h1 : m / 2 * (‖x‖ - δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
      have h2 : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
      linarith
    linarith [hnear x hx]
  · push Not at hx
    have hxpos : 0 < ‖x‖ := hδ.trans hx
    set t : ℝ := δ / ‖x‖
    have ht0 : 0 < t := div_pos hδ hxpos
    have ht1 : t < 1 := (div_lt_one hxpos).mpr hx
    have htx_norm : ‖t • x‖ = δ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, div_mul_cancel₀ _ hxpos.ne']
    have hftx : f 0 - 1 ≤ f (t • x) := hnear (t • x) htx_norm.le
    have hconv := hf.2 (mem_univ (0 : E)) (mem_univ x) (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_zero, zero_add, smul_eq_mul, zero_sub, norm_neg] at hconv
    have htx_sq : t ^ 2 * (m / 2 * ‖x‖ ^ 2) = m / 2 * δ ^ 2 := by
      dsimp only [t]
      field_simp
    have hB_mul : t * B * ‖x‖ = m / 2 * δ ^ 2 + 1 := by
      dsimp only [t, B]
      field_simp
    have hmul : t * (f 0 - 1 + m / 2 * ‖x‖ ^ 2 - B * ‖x‖) ≤ t * f x := by
      have hid : t * (f 0 - 1 + m / 2 * ‖x‖ ^ 2 - B * ‖x‖) =
          (t * f 0 - 1) - t + (t * (m / 2 * ‖x‖ ^ 2) - m / 2 * δ ^ 2) := by
        linarith [hB_mul]
      rw [hid, ← htx_sq]
      linarith
    exact le_of_mul_le_mul_left hmul ht0

/-- **Boundedness below of continuous strongly convex functions** on any real normed vector space
`E` (without finite-dimensionality or inner-product assumptions): if `0 < m`, `f` is `m`-strongly
convex on `Set.univ`, and `f` is continuous, then `BddBelow (Set.range f)`. -/
theorem strongConvexOn_bddBelow_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℝ} {f : E → ℝ} (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hc : Continuous f) : BddBelow (Set.range f) := by
  obtain ⟨B, -, hlb⟩ := strongConvexOn_quadratic_lower_bound hm hf hc.continuousAt
  refine ⟨f 0 - 1 - B ^ 2 / (2 * m), ?_⟩
  rintro _ ⟨x, rfl⟩
  have hcomp : 0 ≤ m / 2 * (‖x‖ - B / m) ^ 2 := by positivity
  have hsq : m / 2 * (‖x‖ - B / m) ^ 2 = m / 2 * ‖x‖ ^ 2 - B * ‖x‖ + B ^ 2 / (2 * m) := by
    field_simp; ring
  linarith [hlb x]

/-- **Quadratic growth at a global minimizer** of an `m`-strongly convex function on `Set.univ`
in an arbitrary real normed vector space `E`. -/
theorem strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn_univ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ m f) {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    m / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * (m / 2 * ‖x - xStar‖ ^ 2) ≤ f x - f xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hf.2 (mem_univ xStar) (mem_univ x) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hmin_y : f xStar ≤ f ((1 - t) • xStar + t • x) := hmin (mem_univ _)
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hconv
    have hmul : t * ((1 - t) * (m / 2 * ‖x - xStar‖ ^ 2)) ≤ t * (f x - f xStar) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (m / 2 * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (m / 2 * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- Every minimizing sequence `u` (`f (u n) → f xStar`) for a global minimizer `xStar` of an
`m`-strongly convex function (`0 < m`) on `Set.univ` converges in norm to `xStar`. -/
theorem strongConvexOn_tendsto_of_tendsto_isMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℝ} {f : E → ℝ} (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) {u : ℕ → E}
    (hu : Tendsto (f ∘ u) atTop (𝓝 (f xStar))) : Tendsto u atTop (𝓝 xStar) :=
  tendsto_of_quadratic_growth hm (fun x _ ↦ strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn_univ
  hf hmin x)
    (fun _ ↦ mem_univ _) hu

/-- **Banach-space attainment and uniqueness for continuous strongly convex functions**: on any
complete real normed vector space `E` (without finite-dimensionality or inner-product assumptions),
every continuous `m`-strongly convex function `f : E → ℝ` (`0 < m`) attains a unique global
minimizer on `Set.univ`. -/
theorem strongConvexOn_existsUnique_isMinOn_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℝ} {f : E → ℝ} (hm : 0 < m)
    (hf : StrongConvexOn Set.univ m f) (hc : Continuous f) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  have hbdd : BddBelow (Set.range f) := strongConvexOn_bddBelow_of_continuous hm hf hc
  set α : ℝ := sInf (Set.range f)
  have hle_all (x : E) : α ≤ f x := csInf_le hbdd (mem_range_self x)
  have hex (n : ℕ) : ∃ w : E, f w < α + 1 / ((n : ℝ) + 1) := by
    by_contra! hge
    have hle_inf : α + 1 / ((n : ℝ) + 1) ≤ α :=
      le_csInf (Set.range_nonempty f) (by rintro _ ⟨w, rfl⟩; exact hge w)
    linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
  choose w hw using hex
  have hmid (i j : ℕ) :
      m / 8 * ‖w i - w j‖ ^ 2 ≤ 1 / 2 * (f (w i) - α) + 1 / 2 * (f (w j) - α) := by
    have hconv := hf.2 (mem_univ (w i)) (mem_univ (w j))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_le : α ≤ f ((1 / 2 : ℝ) • w i + (1 / 2 : ℝ) • w j) := hle_all _
    simp only [smul_eq_mul] at hconv
    linarith
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (m * ε ^ 2))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hi' : 1 / ((i : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hi 1)
    have hj' : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    have hbound : m / 8 * ‖w i - w j‖ ^ 2 < 1 / ((N : ℝ) + 1) := by
      have hi1 := hw i
      have hj1 := hw j
      linarith [hmid i j]
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlt_sq : 8 / (m * ((N : ℝ) + 1)) < ε ^ 2 := by
      have hN' : 8 < N * (m * ε ^ 2) := (div_lt_iff₀ (by positivity)).1 hN
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    have hmul_sq : ‖w i - w j‖ ^ 2 < 8 / (m * ((N : ℝ) + 1)) := by
      have hmul8 := mul_lt_mul_of_pos_left hbound (by positivity : 0 < 8 / m)
      have hlhs : 8 / m * (m / 8 * ‖w i - w j‖ ^ 2) = ‖w i - w j‖ ^ 2 := by field_simp
      have hrhs : 8 / m * (1 / ((N : ℝ) + 1)) = 8 / (m * ((N : ℝ) + 1)) := by field_simp
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hmul_sq.trans hlt_sq)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hf_lim1 : Tendsto (fun n ↦ f (w n)) atTop (𝓝 (f xStar)) :=
    hc.continuousAt.tendsto.comp hxStar
  have hf_lim2 : Tendsto (fun n ↦ f (w n)) atTop (𝓝 α) := by
    have hupp : Tendsto (fun n : ℕ ↦ α + 1 / ((n : ℝ) + 1)) atTop (𝓝 α) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun n ↦ hle_all (w n)) (fun n ↦ (hw n).le)
  have hval : f xStar = α := tendsto_nhds_unique hf_lim1 hf_lim2
  have hmin : IsMinOn f Set.univ xStar := isMinOn_univ_iff.2 fun z ↦ hval ▸ hle_all z
  refine ⟨xStar, hmin, fun y hy ↦ ?_⟩
  have hquad := strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn_univ hf hmin y
  have hy_le : f y ≤ f xStar := hy (mem_univ xStar)
  have hsq_nonpos : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖y - xStar‖ = 0 := by nlinarith [norm_nonneg (y - xStar)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

end BanachStrongConvex

/-! ### Moreau–Yosida preservation of minimizers and minimum-norm minimizers -/

section MoreauPreservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {θ : ℝ≥0}

/-- **Moreau–Yosida envelope value on `argminSet φ`**: for proper lower semicontinuous `φ` with
convex real epigraph and `0 < θ`, `moreauEnvelope φ θ x = (φ x).toReal` at every
`x ∈ argminSet φ`. -/
theorem moreauEnvelope_eq_toReal_of_mem_argminSet (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hθ : 0 < θ)
    {x : H} (hx : x ∈ argminSet φ) : moreauEnvelope φ θ x = (φ x).toReal := by
  have hp : proximalMap φ θ x = x :=
    (proximalMap_eq_self_iff_forall_le hφ hconv hlsc hθ x).2 (mem_argminSet_iff.1 hx)
  rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hθ x, hp, sub_self, norm_zero]
  ring

/-- **Moreau–Yosida minimizer preservation**: for proper lower semicontinuous `φ` with convex real
epigraph and `0 < θ`, `x` globally minimizes `moreauEnvelope φ θ` if and only if
`x ∈ argminSet φ`. -/
theorem isMinOn_moreauEnvelope_iff_mem_argminSet (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hθ : 0 < θ)
    (x : H) : IsMinOn (moreauEnvelope φ θ) Set.univ x ↔ x ∈ argminSet φ := by
  have hθ' : (0 : ℝ) < θ := NNReal.coe_pos.2 hθ
  constructor
  · intro hmin
    set p := proximalMap φ θ x
    have hle_p : moreauEnvelope φ θ x ≤ moreauEnvelope φ θ p := hmin (mem_univ p)
    have hp_ub : moreauEnvelope φ θ p ≤ (φ p).toReal := by
      have h := moreauEnvelope_le_toReal_add_div hφ hconv hlsc hθ p
        (apply_proximalMap_ne_top hφ hconv hlsc hθ x)
      simpa only [p, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, add_zero] using h
    have hx_eq := moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hθ x
    have hdiv_nonpos : ‖x - p‖ ^ 2 / (2 * (θ : ℝ)) ≤ 0 := by linarith
    have hsq_nonpos : ‖x - p‖ ^ 2 ≤ 0 :=
      by nlinarith [div_mul_cancel₀ (‖x - p‖ ^ 2) (by positivity : (2 * (θ : ℝ)) ≠ 0)]
    have hxp : x = p := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - p)]))
    exact mem_argminSet_iff.2 ((proximalMap_eq_self_iff_forall_le hφ hconv hlsc hθ x).1 hxp.symm)
  · intro hx
    rw [isMinOn_univ_iff]
    intro y
    have hy_top : φ (proximalMap φ θ y) ≠ ⊤ := apply_proximalMap_ne_top hφ hconv hlsc hθ y
    have hx_le : (φ x).toReal ≤ (φ (proximalMap φ θ y)).toReal :=
      EReal.toReal_le_toReal (hx (proximalMap φ θ y)) (hφ.ne_bot x) hy_top
    rw [moreauEnvelope_eq_toReal_of_mem_argminSet hφ hconv hlsc hθ hx,
      moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hθ y]
    linarith [(by positivity : 0 ≤ ‖y - proximalMap φ θ y‖ ^ 2 / (2 * (θ : ℝ)))]

/-- **Equality of global minimizer sets under Moreau–Yosida smoothing**:
`argminSet (fun x ↦ (moreauEnvelope φ θ x : EReal)) = argminSet φ`. -/
theorem argminSet_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hθ : 0 < θ) :
    argminSet (fun x ↦ (moreauEnvelope φ θ x : EReal)) = argminSet φ := by
  ext x
  rw [mem_argminSet_coe_iff, isMinOn_moreauEnvelope_iff_mem_argminSet hφ hconv hlsc hθ x]

/-- **Preservation of the minimum-norm minimizer under Moreau–Yosida smoothing**:
`minNormArgmin (fun x ↦ (moreauEnvelope φ θ x : EReal)) = minNormArgmin φ`. -/
theorem minNormArgmin_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hθ : 0 < θ) :
    minNormArgmin (fun x ↦ (moreauEnvelope φ θ x : EReal)) = minNormArgmin φ :=
  minNormArgmin_congr (argminSet_coe_moreauEnvelope hφ hconv hlsc hθ)

end MoreauPreservation

/-! ### Tikhonov regularized points and values -/

section TikhonovDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The *Tikhonov regularized point* `x_ε(φ) = proximalMap φ ε⁻¹.toNNReal 0` minimizing
`y ↦ φ y + (ε / 2) * ‖y‖ ^ 2` for `ε > 0` (and falling back to `proximalMap φ 0 0` when
`ε ≤ 0`). -/
def tikhonovPoint (φ : H → EReal) (ε : ℝ) : H := proximalMap φ ε⁻¹.toNNReal 0

/-- Defining formula for `ConvexTikhonov.tikhonovPoint`. -/
theorem tikhonovPoint_def (φ : H → EReal) (ε : ℝ) :
    tikhonovPoint φ ε = proximalMap φ ε⁻¹.toNNReal 0 := rfl

/-- The *Tikhonov regularized value* `v_ε(φ) = moreauEnvelope φ ε⁻¹.toNNReal 0`, equal to
`inf_y (φ y + (ε / 2) * ‖y‖ ^ 2)` for `ε > 0` (and falling back to `moreauEnvelope φ 0 0` when
`ε ≤ 0`). -/
def tikhonovValue (φ : H → EReal) (ε : ℝ) : ℝ := moreauEnvelope φ ε⁻¹.toNNReal 0

/-- Defining formula for `ConvexTikhonov.tikhonovValue`. -/
theorem tikhonovValue_def (φ : H → EReal) (ε : ℝ) :
    tikhonovValue φ ε = moreauEnvelope φ ε⁻¹.toNNReal 0 := rfl

/-- Totalized fallback of `tikhonovPoint` for nonpositive parameters `ε ≤ 0`. -/
theorem tikhonovPoint_of_nonpos (φ : H → EReal) {ε : ℝ} (hε : ε ≤ 0) :
    tikhonovPoint φ ε = proximalMap φ 0 0 := by
  rw [tikhonovPoint_def, Real.toNNReal_of_nonpos (inv_nonpos.2 hε)]

/-- Totalized fallback of `tikhonovValue` for nonpositive parameters `ε ≤ 0`. -/
theorem tikhonovValue_of_nonpos (φ : H → EReal) {ε : ℝ} (hε : ε ≤ 0) :
    tikhonovValue φ ε = moreauEnvelope φ 0 0 := by
  rw [tikhonovValue_def, Real.toNNReal_of_nonpos (inv_nonpos.2 hε)]

/-- Evaluation of `tikhonovPoint` at `ε = 0`. -/
@[simp, grind =]
theorem tikhonovPoint_zero (φ : H → EReal) : tikhonovPoint φ 0 = proximalMap φ 0 0 :=
  tikhonovPoint_of_nonpos φ le_rfl

/-- Evaluation of `tikhonovValue` at `ε = 0`. -/
@[simp, grind =]
theorem tikhonovValue_zero (φ : H → EReal) : tikhonovValue φ 0 = moreauEnvelope φ 0 0 :=
  tikhonovValue_of_nonpos φ le_rfl

/-- For `ε ≤ 0` and any `φ : H → EReal` avoiding `⊥`, `tikhonovValue φ ε = (φ 0).toReal`. -/
theorem tikhonovValue_of_nonpos_eq_toReal {φ : H → EReal} (hbot : ∀ y, φ y ≠ ⊥) {ε : ℝ}
    (hε : ε ≤ 0) : tikhonovValue φ ε = (φ 0).toReal := by
  rw [tikhonovValue_of_nonpos φ hε, moreauEnvelope_def]
  have hmy : moreauYosida φ 0 0 = φ 0 := by
    refine le_antisymm (moreauYosida_le_self φ 0 0) (le_moreauYosida_iff.2 fun y _ ↦ ?_)
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hed : edist (0 : H) y ≠ 0 := by simpa [eq_comm] using hy0
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed),
        EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot y)]
      exact le_top
  rw [hmy]

/-- For `ε ≤ 0`, `∀ y, φ y ≠ ⊥`, and `φ 0 ≠ ⊤`, `tikhonovPoint φ ε = 0`. -/
theorem tikhonovPoint_of_nonpos_eq_zero {φ : H → EReal} (hbot : ∀ y, φ y ≠ ⊥) (h0 : φ 0 ≠ ⊤)
    {ε : ℝ} (hε : ε ≤ 0) : tikhonovPoint φ ε = 0 := by
  rw [tikhonovPoint_of_nonpos φ hε]
  have hres : moreauYosidaResolvent φ 0 (0 : H) = {0} := by
    ext y
    rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    constructor
    · intro hy
      by_contra hne
      have hed : edist (0 : H) y ≠ 0 := by simpa [eq_comm] using hne
      have hle := hy 0
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed), edist_self,
        zero_pow two_ne_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero,
        EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot y)] at hle
      exact h0 (top_le_iff.1 hle)
    · intro hy z
      rw [mem_singleton_iff] at hy
      subst hy
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hed : edist (0 : H) z ≠ 0 := by simpa [eq_comm] using hz0
        rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed),
          EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot z)]
        exact le_top
  have hmem := proximalMap_mem_of_nonempty (φ := φ) (τ := 0) (x := (0 : H))
    (by rw [hres]; exact singleton_nonempty 0)
  rwa [hres, mem_singleton_iff] at hmem

end TikhonovDefs

section TikhonovVariational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

private lemma tikhonov_step_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε⁻¹.toNNReal :=
  Real.toNNReal_pos.2 (inv_pos.2 hε)

private lemma tikhonov_step_coe {ε : ℝ} (hε : 0 < ε) : (ε⁻¹.toNNReal : ℝ) = ε⁻¹ :=
  Real.coe_toNNReal ε⁻¹ (inv_pos.2 hε).le

private lemma tikhonov_div_two_mul_step {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    a / (2 * (ε⁻¹.toNNReal : ℝ)) = ε / 2 * a := by
  rw [tikhonov_step_coe hε]
  field_simp

/-- For proper lower semicontinuous `φ` with convex real epigraph and `0 < ε`, `φ` is finite (not
`⊤`) at `tikhonovPoint φ ε`. -/
theorem apply_tikhonovPoint_ne_top (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) : φ (tikhonovPoint φ ε) ≠ ⊤ :=
  apply_proximalMap_ne_top hφ hconv hlsc (tikhonov_step_pos hε) 0

/-- Attainment identity for `tikhonovValue`:
`tikhonovValue φ ε = (φ (tikhonovPoint φ ε)).toReal + ε / 2 * ‖tikhonovPoint φ ε‖ ^ 2`. -/
theorem tikhonovValue_eq_toReal_add_half_mul_norm_sq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) :
    tikhonovValue φ ε = (φ (tikhonovPoint φ ε)).toReal + ε / 2 * ‖tikhonovPoint φ ε‖ ^ 2 := by
  rw [tikhonovValue_def, tikhonovPoint_def,
    moreauEnvelope_eq_toReal_add_div hφ hconv hlsc (tikhonov_step_pos hε) 0,
    zero_sub, norm_neg, tikhonov_div_two_mul_step hε]

/-- Strong quadratic minimality inequality for `tikhonovValue`: for `0 < ε` and `φ z ≠ ⊤`,
`tikhonovValue φ ε + ε / 2 * ‖z - tikhonovPoint φ ε‖ ^ 2 ≤ (φ z).toReal + ε / 2 * ‖z‖ ^ 2`. -/
theorem tikhonovValue_add_half_mul_norm_sub_sq_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) {z : H} (hz : φ z ≠ ⊤) :
    tikhonovValue φ ε + ε / 2 * ‖z - tikhonovPoint φ ε‖ ^ 2 ≤
      (φ z).toReal + ε / 2 * ‖z‖ ^ 2 := by
  have h := moreauEnvelope_add_div_le_toReal_add_div hφ hconv hlsc (tikhonov_step_pos hε) 0 hz
  rw [zero_sub, norm_neg, tikhonov_div_two_mul_step hε, tikhonov_div_two_mul_step hε] at h
  exact h

/-- Upper bound for `tikhonovValue` against any point `z` with `φ z ≠ ⊤`:
`tikhonovValue φ ε ≤ (φ z).toReal + ε / 2 * ‖z‖ ^ 2`. -/
theorem tikhonovValue_le_toReal_add_half_mul_norm_sq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) {z : H} (hz : φ z ≠ ⊤) :
    tikhonovValue φ ε ≤ (φ z).toReal + ε / 2 * ‖z‖ ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans
    (tikhonovValue_add_half_mul_norm_sub_sq_le hφ hconv hlsc hε hz)

/-- Extended-real minimality inequality at `tikhonovPoint φ ε` for `0 < ε`. -/
theorem apply_tikhonovPoint_add_half_mul_norm_sq_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) (z : H) :
    φ (tikhonovPoint φ ε) + ((ε / 2 * ‖tikhonovPoint φ ε‖ ^ 2 : ℝ) : EReal) ≤
      φ z + ((ε / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · rw [hz, EReal.top_add_coe]; exact le_top
  have hp_top := apply_tikhonovPoint_ne_top hφ hconv hlsc hε
  rw [← EReal.coe_toReal hp_top (hφ.ne_bot _), ← EReal.coe_toReal hz (hφ.ne_bot z),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε]
  exact tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε hz

/-- `tikhonovPoint φ ε` globally minimizes `z ↦ φ z + ((ε / 2 * ‖z‖ ^ 2 : ℝ) : EReal)` on
`Set.univ`. -/
theorem tikhonovPoint_isMinOn (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) :
    IsMinOn (fun z ↦ φ z + ((ε / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) Set.univ (tikhonovPoint φ ε) :=
  isMinOn_univ_iff.2 (apply_tikhonovPoint_add_half_mul_norm_sq_le hφ hconv hlsc hε)

/-- Variational characterization of `tikhonovPoint φ ε` for `0 < ε`. -/
theorem eq_tikhonovPoint_iff_isMinOn (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) {p : H} :
    p = tikhonovPoint φ ε ↔
      IsMinOn (fun z ↦ φ z + ((ε / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) Set.univ p := by
  rw [tikhonovPoint_def,
    eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc (tikhonov_step_pos hε),
    mem_moreauYosidaResolvent_iff_isMinOn]
  have hfun : (fun z ↦ φ z + ((edist (0 : H) z ^ 2 / (2 * ε⁻¹.toNNReal) : ℝ≥0∞) : EReal)) =
      fun z ↦ φ z + ((ε / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z
    rw [coe_edist_sq_div_eq_coe_dist_sq_div (tikhonov_step_pos hε), dist_zero_left,
      tikhonov_div_two_mul_step hε]
  rw [hfun]

/-- **Subdifferential optimality of `tikhonovPoint φ ε`**: for `0 < ε`,
`-(ε • tikhonovPoint φ ε) ∈ subdifferential (innerₗ H) φ (tikhonovPoint φ ε)`. -/
theorem neg_smul_tikhonovPoint_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) :
    -(ε • tikhonovPoint φ ε) ∈ subdifferential (innerₗ H) φ (tikhonovPoint φ ε) := by
  have h := smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc (tikhonov_step_pos hε) 0
  rw [tikhonov_step_coe hε, inv_inv, zero_sub, smul_neg] at h
  exact h

/-- Subdifferential equivalence for `tikhonovPoint φ ε`: for `0 < ε`, `p = tikhonovPoint φ ε` if
and only if `-(ε • p) ∈ subdifferential (innerₗ H) φ p`. -/
theorem eq_tikhonovPoint_iff_neg_smul_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {ε : ℝ}
    (hε : 0 < ε) {p : H} :
    p = tikhonovPoint φ ε ↔ -(ε • p) ∈ subdifferential (innerₗ H) φ p := by
  rw [tikhonovPoint_def,
    eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc (tikhonov_step_pos hε),
    mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv (tikhonov_step_pos hε),
    tikhonov_step_coe hε, inv_inv, zero_sub, smul_neg]

end TikhonovVariational

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {v x : H} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]

section SmoothConvexTikhonov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isProper_and_epigraph_of_hasGradientAt {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) :
    IsProper (fun y ↦ (f y : EReal)) ∧
      Convex ℝ {p : H × ℝ | ((f p.1 : ℝ) : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun y ↦ (f y : EReal)) := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  refine ⟨isProper_coe f, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hcomb := hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hcomb
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma grad_add_smul_eq_zero_of_mem_subdifferential {f : H → ℝ} {g : H → H}
    (hg : ∀ x, HasGradientAt f (g x) x) {p y : H}
    (hy : y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) p) : g p = y := by
  have hmem := (mem_subdifferential_coe_iff (innerₗ H) f).1 hy
  have hinner (v : H) : ⟪g p - y, v⟫ = 0 := by
    have hdir : HasDerivAt (fun t : ℝ ↦ f (p + t • v)) ⟪g p, v⟫ 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have hfd : HasFDerivAt f (innerSL ℝ (g p)) (p + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt_innerSL.1 (hg p)
      simpa only [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt 0 hpath
    have hloc : IsLocalMin (fun t : ℝ ↦ f (p + t • v) - t * ⟪y, v⟫) 0 :=
      Eventually.of_forall fun t ↦ by
        have hstep := hmem (p + t • v)
        have hcomm : ⟪v, y⟫ = ⟪y, v⟫ := real_inner_comm y v
        simp only [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, hcomm] at hstep
        simp only [zero_smul, add_zero, zero_mul, sub_zero]
        linarith
    have hd : HasDerivAt (fun t : ℝ ↦ f (p + t • v) - t * ⟪y, v⟫) (⟪g p, v⟫ - ⟪y, v⟫) 0 := by
      simpa only [id_eq, one_mul] using hdir.fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪y, v⟫)
    have h0 := hloc.hasDerivAt_eq_zero hd
    rwa [inner_sub_left]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hinner (g p - y)))

/-- **First-order gradient equation at the Tikhonov point**: for a globally convex differentiable
function `f : H → ℝ` with gradient `g` and `0 < ε`,
`g (tikhonovPoint (fun y ↦ (f y : EReal)) ε) + ε • tikhonovPoint (fun y ↦ (f y : EReal)) ε = 0`.
-/
theorem grad_add_smul_tikhonovPoint_eq_zero {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) {ε : ℝ} (hε : 0 < ε) :
    g (tikhonovPoint (fun y ↦ (f y : EReal)) ε) +
      ε • tikhonovPoint (fun y ↦ (f y : EReal)) ε = 0 := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_of_hasGradientAt hf hg
  have hsub := neg_smul_tikhonovPoint_mem_subdifferential hprop hconv hlsc hε
  have hgp := grad_add_smul_eq_zero_of_mem_subdifferential hg hsub
  rw [hgp, neg_add_cancel]

/-- **Uniqueness from the Tikhonov gradient equation**: if `f : H → ℝ` is convex with gradient `g`
everywhere, `0 < ε`, and `g p + ε • p = 0`, then `p = tikhonovPoint (fun y ↦ (f y : EReal)) ε`. -/
theorem eq_tikhonovPoint_of_grad_add_smul_eq_zero {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) {ε : ℝ} (hε : 0 < ε)
    {p : H} (hp : g p + ε • p = 0) : p = tikhonovPoint (fun y ↦ (f y : EReal)) ε := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_of_hasGradientAt hf hg
  refine (eq_tikhonovPoint_iff_neg_smul_mem_subdifferential hprop hconv hlsc hε).2 ?_
  rw [mem_subdifferential_coe_iff]
  have hgp : -(ε • p) = g p := by rw [← eq_neg_iff_add_eq_zero.2 hp]
  intro z
  rw [hgp, innerₗ_apply_apply, real_inner_comm]
  exact hf.add_inner_le_of_hasFDerivAt (hasGradientAt_iff_hasFDerivAt_innerSL.1 (hg p)) z

/-- Equivalence between `p = tikhonovPoint (fun y ↦ (f y : EReal)) ε` and `g p + ε • p = 0` for a
convex differentiable function `f : H → ℝ` with gradient `g` and `0 < ε`. -/
theorem eq_tikhonovPoint_iff_grad_add_smul_eq_zero {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) {ε : ℝ} (hε : 0 < ε)
    {p : H} : p = tikhonovPoint (fun y ↦ (f y : EReal)) ε ↔ g p + ε • p = 0 :=
  ⟨fun h ↦ h ▸ grad_add_smul_tikhonovPoint_eq_zero hf hg hε,
    eq_tikhonovPoint_of_grad_add_smul_eq_zero hf hg hε⟩

end SmoothConvexTikhonov

/-! ### Non-vacuity and minimum-norm selection witnesses -/

section Witnesses

section HilbertQuadraticWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma convexOn_half_norm_sub_sq (x₀ : H) :
    ConvexOn ℝ Set.univ (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2) := by
  have hbase : ConvexOn ℝ Set.univ (fun x : H ↦ 1 / 2 * ‖x‖ ^ 2) :=
    (strongConvexOn_half_mul_norm_sq (E := H) 1).convexOn (fun _ ↦ by positivity)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hbase.2 (mem_univ (x - x₀)) (mem_univ (y - x₀)) ha hb hab
  have hid : a • (x - x₀) + b • (y - x₀) = (a • x + b • y) - x₀ := by
    calc a • (x - x₀) + b • (y - x₀)
        = (a • x + b • y) - (a + b) • x₀ := by module
      _ = (a • x + b • y) - x₀ := by rw [hab, one_smul]
  simpa only [hid] using h

variable [CompleteSpace H]

private lemma hasGradientAt_half_norm_sub_sq (x₀ x : H) :
    HasGradientAt (fun y : H ↦ 1 / 2 * ‖y - x₀‖ ^ 2) (x - x₀) x := by
  have hshift : HasFDerivAt (fun y : H ↦ y - x₀) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hsq : HasFDerivAt (fun y : H ↦ 1 / 2 * ‖y - x₀‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 • innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ H))) x := by
    have h := ((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hshift).const_mul
      (1 / 2 : ℝ)
    convert h using 1
    simp [one_div]
  have hfd : HasFDerivAt (fun y : H ↦ 1 / 2 * ‖y - x₀‖ ^ 2) (innerSL ℝ (x - x₀)) x := by
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]
    ring
  exact hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd

/-- **Explicit Hilbert quadratic Tikhonov point**: for `f(x) = (1 / 2) * ‖x - x₀‖ ^ 2` and
`0 < ε`, `tikhonovPoint (fun x ↦ (f x : EReal)) ε = (1 + ε)⁻¹ • x₀`. -/
theorem tikhonovPoint_half_norm_sub_sq (x₀ : H) {ε : ℝ} (hε : 0 < ε) :
    tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε = (1 + ε)⁻¹ • x₀ := by
  symm
  refine eq_tikhonovPoint_of_grad_add_smul_eq_zero (convexOn_half_norm_sub_sq x₀)
    (hasGradientAt_half_norm_sub_sq x₀) hε ?_
  have h1e : 1 + ε ≠ 0 := (by linarith : 0 < 1 + ε).ne'
  calc ((1 + ε)⁻¹ • x₀ - x₀) + ε • ((1 + ε)⁻¹ • x₀)
      = ((1 + ε)⁻¹ * (1 + ε) - 1) • x₀ := by module
    _ = 0 := by rw [inv_mul_cancel₀ h1e, sub_self, zero_smul]

/-- **Explicit Hilbert quadratic Tikhonov value**: for `f(x) = (1 / 2) * ‖x - x₀‖ ^ 2` and
`0 < ε`, `tikhonovValue (fun x ↦ (f x : EReal)) ε = ε / (2 * (1 + ε)) * ‖x₀‖ ^ 2`. -/
theorem tikhonovValue_half_norm_sub_sq (x₀ : H) {ε : ℝ} (hε : 0 < ε) :
    tikhonovValue (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε =
      ε / (2 * (1 + ε)) * ‖x₀‖ ^ 2 := by
  have hconv_base := convexOn_half_norm_sub_sq x₀
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_of_hasGradientAt hconv_base
    (hasGradientAt_half_norm_sub_sq x₀)
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hprop hconv hlsc hε,
    tikhonovPoint_half_norm_sub_sq x₀ hε, EReal.toReal_coe]
  have h1e : 0 < 1 + ε := by linarith
  have hsub : (1 + ε)⁻¹ • x₀ - x₀ = (-ε * (1 + ε)⁻¹) • x₀ := by
    calc (1 + ε)⁻¹ • x₀ - x₀
        = ((1 + ε)⁻¹ - 1) • x₀ := by module
      _ = (-ε * (1 + ε)⁻¹) • x₀ := by
          congr 1
          field_simp [h1e.ne']
          ring
  rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 h1e.le),
    mul_pow, mul_pow, sq_abs]
  field_simp [h1e.ne']
  ring

/-- **Active non-vacuity witness on nontrivial Hilbert spaces**: for any `0 < ε`, there exists
`x₀ ≠ 0` such that the Tikhonov point of `x ↦ (1 / 2) * ‖x - x₀‖ ^ 2` equals `(1 + ε)⁻¹ • x₀`,
is strictly between `0` and `x₀` in norm, and attains
`tikhonovValue = ε / (2 * (1 + ε)) * ‖x₀‖ ^ 2`. -/
theorem exists_nontrivial_tikhonovPoint_half_norm_sub_sq [Nontrivial H] {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : H, x₀ ≠ 0 ∧
      tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε = (1 + ε)⁻¹ • x₀ ∧
      tikhonovValue (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε =
        ε / (2 * (1 + ε)) * ‖x₀‖ ^ 2 ∧
      tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε ≠ 0 ∧
      tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε ≠ x₀ ∧
      ‖tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε‖ < ‖x₀‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have h1e : 0 < 1 + ε := by linarith
  have hinv_pos : 0 < (1 + ε)⁻¹ := inv_pos.2 h1e
  have hinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨x₀, hx₀, tikhonovPoint_half_norm_sub_sq x₀ hε,
    tikhonovValue_half_norm_sub_sq x₀ hε, ?_, ?_, ?_⟩
  · rw [tikhonovPoint_half_norm_sub_sq x₀ hε]
    exact smul_ne_zero hinv_pos.ne' hx₀
  · rw [tikhonovPoint_half_norm_sub_sq x₀ hε]
    intro heq
    have hzero : ((1 + ε)⁻¹ - 1) • x₀ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hx₀ ((smul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hinv_lt.ne))
  · rw [tikhonovPoint_half_norm_sub_sq x₀ hε, norm_smul, Real.norm_of_nonneg hinv_pos.le]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 hx₀) hinv_lt

end HilbertQuadraticWitness

section TwoDimSelectionWitness

private lemma twoDimSumSubOneSq_argminSet :
    argminSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 1} := by
  ext x
  rw [mem_argminSet_coe_iff, isMinOn_univ_iff, mem_ofPred_eq]
  constructor
  · intro hmin
    have htest := hmin (WithLp.toLp 2 ![1, 0])
    have h0 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
    have h1 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
    rw [h0, h1] at htest
    have hsq : (x 0 + x 1 - 1) ^ 2 ≤ 0 := by linarith
    have hz : x 0 + x 1 - 1 = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
    linarith
  · intro hx y
    rw [hx]
    have hnonneg : 0 ≤ (y 0 + y 1 - 1) ^ 2 / 2 := by positivity
    linarith

private lemma convexOn_twoDimSumSubOneSq :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1 - 1) ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid : a * x 0 + b * y 0 + (a * x 1 + b * y 1) - 1 =
      a * (x 0 + x 1 - 1) + b * (y 0 + y 1 - 1) := by
    calc a * x 0 + b * y 0 + (a * x 1 + b * y 1) - 1
        = a * (x 0 + x 1) + b * (y 0 + y 1) - (a + b) := by rw [hab]; ring
      _ = a * (x 0 + x 1 - 1) + b * (y 0 + y 1 - 1) := by ring
  rw [hid]
  have hdiff : a * (x 0 + x 1 - 1) ^ 2 + b * (y 0 + y 1 - 1) ^ 2 -
      (a * (x 0 + x 1 - 1) + b * (y 0 + y 1 - 1)) ^ 2 =
      a * b * ((x 0 + x 1 - 1) - (y 0 + y 1 - 1)) ^ 2 := by
    conv_lhs =>
      rw [← mul_one (a * (x 0 + x 1 - 1) ^ 2), ← mul_one (b * (y 0 + y 1 - 1) ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg ((x 0 + x 1 - 1) - (y 0 + y 1 - 1)), mul_nonneg ha hb]

private lemma hasGradientAt_twoDimSumSubOneSq (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 + z 1 - 1) ^ 2 / 2)
      (WithLp.toLp 2 ![x 0 + x 1 - 1, x 0 + x 1 - 1]) x := by
  set p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  set p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 (v : EuclideanSpace ℝ (Fin 2)) : p0 v = v 0 := by simp [p0]
  have hp1 (v : EuclideanSpace ℝ (Fin 2)) : p1 v = v 1 := by simp [p1]
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1 - 1) (p0 + p1) x :=
    ((p0.hasFDerivAt (x := x)).add (p1.hasFDerivAt (x := x))).sub_const 1
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 + z 1 - 1) ^ 2 / 2)
      ((x 0 + x 1 - 1) • (p0 + p1)) x := by
    have h := (hlin.pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1
    · ext z; ring
    · ext v; simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, hp0, hp1]; ring
  have hinner : ((x 0 + x 1 - 1) • (p0 + p1)) =
      innerSL ℝ (WithLp.toLp 2 ![x 0 + x 1 - 1, x 0 + x 1 - 1]) := by
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul, hp0, hp1, innerSL_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [hinner] at hsq
  exact hasGradientAt_iff_hasFDerivAt_innerSL.2 hsq

/-- **Two-dimensional non-unique minimizer selection witness**: on `EuclideanSpace ℝ (Fin 2)`, the
convex degenerate objective `f(x) = (x 0 + x 1 - 1) ^ 2 / 2` admits `(1, 0)` as a global minimizer,
while `minNormArgmin` selects the unique minimum-norm minimizer `(1 / 2, 1 / 2) ≠ (1, 0)`. -/
theorem minNormArgmin_twoDimSumSubOneSq :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      argminSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)) ∧
    minNormArgmin (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)) =
      WithLp.toLp 2 ![1 / 2, 1 / 2] ∧
    minNormArgmin (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)) ≠
      WithLp.toLp 2 ![1, 0] := by
  set φ : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun x ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)
  set xAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hxAlt_mem : xAlt ∈ argminSet φ := by
    rw [twoDimSumSubOneSq_argminSet, mem_ofPred_eq]
    norm_num [xAlt]
  have hxStar_mem : xStar ∈ argminSet φ := by
    rw [twoDimSumSubOneSq_argminSet, mem_ofPred_eq]
    norm_num [xStar]
  obtain ⟨-, hconv_epi, hlsc⟩ := isProper_and_epigraph_of_hasGradientAt
    convexOn_twoDimSumSubOneSq hasGradientAt_twoDimSumSubOneSq
  have hcomp : IsComplete (argminSet φ) := isComplete_argminSet hlsc
  have hconv : Convex ℝ (argminSet φ) := convex_argminSet hconv_epi
  have hmin_norm : ∀ y ∈ argminSet φ, ‖xStar‖ ≤ ‖y‖ := fun y hy ↦ by
    rw [twoDimSumSubOneSq_argminSet, mem_ofPred_eq] at hy
    have hnorm_sq : ‖xStar‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : y 0 ^ 2 + y 1 ^ 2 = ((y 0 + y 1) ^ 2 + (y 0 - y 1) ^ 2) / 2 := by ring
      rw [hid, hy]
      nlinarith [sq_nonneg (y 0 - y 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y) hnorm_sq
  have hxStar_eq : minNormArgmin φ = xStar :=
    ((eq_minNormArgmin_iff ⟨xStar, hxStar_mem⟩ hcomp hconv).2 ⟨hxStar_mem, hmin_norm⟩).symm
  have hne : minNormArgmin φ ≠ xAlt := by
    rw [hxStar_eq]
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    norm_num [xStar, xAlt] at h0
  exact ⟨hxAlt_mem, hxStar_eq, hne⟩

/-- Explicit Tikhonov point formula on the 2D non-unique minimizer witness for `0 < ε`:
`tikhonovPoint φ ε = ((2 + ε)⁻¹, (2 + ε)⁻¹)`. -/
theorem tikhonovPoint_twoDimSumSubOneSq {ε : ℝ} (hε : 0 < ε) :
    tikhonovPoint (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)) ε =
      WithLp.toLp 2 ![(2 + ε)⁻¹, (2 + ε)⁻¹] := by
  symm
  refine eq_tikhonovPoint_of_grad_add_smul_eq_zero convexOn_twoDimSumSubOneSq
    hasGradientAt_twoDimSumSubOneSq hε ?_
  have h2e : 2 + ε ≠ 0 := by linarith
  ext i
  fin_cases i <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    field_simp [h2e]
    ring

end TwoDimSelectionWitness

end Witnesses

end ConvexTikhonov

end
