/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.ShapiroLopatinskii
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Bornology.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.ODE.GreenIntegral

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.Inhomogeneous
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Hyperbolic Linear Systems, Block-Diagonal Similarity, Green Integrals, and Stability

Real spectral hyperbolicity, real block-diagonal similarity, whole-line Green integral bounded
uniqueness and recurrence preservation, and uniform (asymptotic) stability for linear ODEs
`x'(t) = A (x t) + g t`, built on `TauCeti`, `PaperLib.Analysis.ODE.Observability`, and
`PaperLib.Analysis.EllipticBoundarySystems.ShapiroLopatinskii`.

## Main declarations

* `ContinuousLinearMap.IsHurwitzStable`, `ContinuousLinearMap.IsHurwitzStable.exists_exp_decay`,
  `ContinuousLinearMap.IsSpectrallyHyperbolic.exists_dichotomy`, and non-vacuity witnesses
  (reusing `ContinuousLinearMap.IsSpectrallyHyperbolic`).
* `Matrix.IsSpectrallyHyperbolic`, `Matrix.charpoly_toEuclideanCLM`, similarity invariance, and
  `Matrix.IsSpectrallyHyperbolic.exists_blockDiagonal_similarity`.
* `ODE.IsLinearSol`, `ODE.IsUniformlyStable`, `ODE.IsUniformlyAsymptoticallyStable`,
  `ODE.IsBohrAlmostPeriodic`, `ODE.IsQuasiPeriodic`, Green integral bounds, bounded uniqueness,
  recurrence preservation, Hurwitz uniform asymptotic stability, and eigenvalue instability.
-/

public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped NNReal ENNReal

/-! ### Global Linear ODEs and Solution Algebra -/

namespace ODE

section LinearSolDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A curve `x : ℝ → E` solves `x'(t) = A (x t) + g t` globally on `ℝ`. -/
def IsLinearSol (A : E →L[ℝ] E) (g x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A (x t) + g t) t

/-- Definitional unfolding of `ODE.IsLinearSol`. -/
theorem isLinearSol_def (A : E →L[ℝ] E) (g x : ℝ → E) :
    IsLinearSol A g x = (∀ t : ℝ, HasDerivAt x (A (x t) + g t) t) := by rfl

/-- Characterization of `ODE.IsLinearSol`. -/
@[grind =] theorem isLinearSol_iff {A : E →L[ℝ] E} {g x : ℝ → E} :
    IsLinearSol A g x ↔ ∀ t : ℝ, HasDerivAt x (A (x t) + g t) t := by rfl

/-- The zero curve always solves the homogeneous linear ODE `x' = A x`. -/
@[simp] theorem isLinearSol_zero_zero (A : E →L[ℝ] E) : IsLinearSol A 0 0 := fun t ↦ by
  change HasDerivAt (fun _ : ℝ ↦ (0 : E)) (A 0 + 0) t
  simpa only [map_zero, add_zero] using hasDerivAt_const t (0 : E)

/-- Uniform Lyapunov stability of a solution `x` of `x' = A x + g`. -/
def IsUniformlyStable (A : E →L[ℝ] E) (g x : ℝ → E) : Prop :=
  IsLinearSol A g x ∧ ∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, ∀ y : ℝ → E,
    IsLinearSol A g y → ‖y t₀ - x t₀‖ < δ → ∀ t ≥ t₀, ‖y t - x t‖ < ε

/-- Definitional unfolding of `ODE.IsUniformlyStable`. -/
theorem isUniformlyStable_def (A : E →L[ℝ] E) (g x : ℝ → E) :
    IsUniformlyStable A g x = (IsLinearSol A g x ∧ ∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, ∀ y : ℝ → E,
      IsLinearSol A g y → ‖y t₀ - x t₀‖ < δ → ∀ t ≥ t₀, ‖y t - x t‖ < ε) := by rfl

/-- Characterization of `ODE.IsUniformlyStable`. -/
@[grind =] theorem isUniformlyStable_iff {A : E →L[ℝ] E} {g x : ℝ → E} :
    IsUniformlyStable A g x ↔ IsLinearSol A g x ∧ ∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, ∀ y : ℝ → E,
      IsLinearSol A g y → ‖y t₀ - x t₀‖ < δ → ∀ t ≥ t₀, ‖y t - x t‖ < ε := by rfl

/-- Uniform asymptotic stability of a solution `x` of `x' = A x + g`. -/
def IsUniformlyAsymptoticallyStable (A : E →L[ℝ] E) (g x : ℝ → E) : Prop :=
  IsUniformlyStable A g x ∧ ∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₀ : ℝ, ∀ y : ℝ → E,
    IsLinearSol A g y → ‖y t₀ - x t₀‖ < δ₀ → ∀ t ≥ t₀ + T, ‖y t - x t‖ < ε

/-- Definitional unfolding of `ODE.IsUniformlyAsymptoticallyStable`. -/
theorem isUniformlyAsymptoticallyStable_def (A : E →L[ℝ] E) (g x : ℝ → E) :
    IsUniformlyAsymptoticallyStable A g x = (IsUniformlyStable A g x ∧ ∃ δ₀ > 0, ∀ ε > 0,
      ∃ T ≥ 0, ∀ t₀ : ℝ, ∀ y : ℝ → E, IsLinearSol A g y → ‖y t₀ - x t₀‖ < δ₀ →
        ∀ t ≥ t₀ + T, ‖y t - x t‖ < ε) := by rfl

/-- Characterization of `ODE.IsUniformlyAsymptoticallyStable`. -/
@[grind =] theorem isUniformlyAsymptoticallyStable_iff {A : E →L[ℝ] E} {g x : ℝ → E} :
    IsUniformlyAsymptoticallyStable A g x ↔ IsUniformlyStable A g x ∧ ∃ δ₀ > 0, ∀ ε > 0,
      ∃ T ≥ 0, ∀ t₀ : ℝ, ∀ y : ℝ → E, IsLinearSol A g y → ‖y t₀ - x t₀‖ < δ₀ →
        ∀ t ≥ t₀ + T, ‖y t - x t‖ < ε := by rfl

/-- A global solution of a linear ODE is continuous on `ℝ`. -/
theorem IsLinearSol.continuous {A : E →L[ℝ] E} {g x : ℝ → E} (hx : IsLinearSol A g x) :
    Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt

/-- The difference of two solutions of `x' = A x + g` solves `h' = A h`. -/
theorem IsLinearSol.sub_hom {A : E →L[ℝ] E} {g x y : ℝ → E}
    (hx : IsLinearSol A g x) (hy : IsLinearSol A g y) : IsLinearSol A 0 (y - x) := fun t ↦
  ((hy t).sub (hx t)).congr_deriv
    (by simp only [Pi.sub_apply, Pi.zero_apply, map_sub, add_zero]; abel)

/-- Adding a homogeneous solution `h` to a solution `x` of `x' = A x + g` yields a solution. -/
theorem IsLinearSol.add_hom {A : E →L[ℝ] E} {g x h : ℝ → E}
    (hx : IsLinearSol A g x) (hh : IsLinearSol A 0 h) : IsLinearSol A g (x + h) := fun t ↦
  ((hx t).add (hh t)).congr_deriv
    (by simp only [Pi.add_apply, Pi.zero_apply, map_add, add_zero]; abel)

/-- Time-translation equivariance of autonomous linear ODE solutions. -/
theorem IsLinearSol.shift {A : E →L[ℝ] E} {g x : ℝ → E} (hx : IsLinearSol A g x) (τ : ℝ) :
    IsLinearSol A (fun t ↦ g (t + τ)) (fun t ↦ x (t + τ)) := fun t ↦ by
  simpa only [Function.comp_def, id_eq, one_smul] using
    (hx (t + τ)).scomp t ((hasDerivAt_id t).add_const τ)

/-- Conjugation by `L : E ≃L[ℝ] F` transports solutions of `x' = A x + g` equivalently. -/
theorem IsLinearSol.comp_continuousLinearEquiv {A : E →L[ℝ] E} {g x : ℝ → E} (L : E ≃L[ℝ] F) :
    IsLinearSol A g x ↔
      IsLinearSol ((L : E →L[ℝ] F).comp (A.comp (L.symm : F →L[ℝ] E))) (L ∘ g) (L ∘ x) :=
  ⟨fun hx t ↦ by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, map_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
      (L : E →L[ℝ] F).hasFDerivAt.comp_hasDerivAt t (hx t),
   fun hy t ↦ by
    have h := (L.symm : F →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t (hy t)
    rw [show (L.symm : F →L[ℝ] E) ∘ (L ∘ x) = x from funext fun _ ↦ by simp] at h
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, map_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h⟩

/-- Every global solution of `h' = A h` on a Banach space satisfies
`h t = exp ((t - t₀) • A) (h t₀)`. -/
theorem eq_exp_smul_of_isLinearSol_zero [CompleteSpace E] {A : E →L[ℝ] E} {h : ℝ → E}
    (hh : IsLinearSol A 0 h) (t t₀ : ℝ) : h t = exp ((t - t₀) • A) (h t₀) := by
  let c : E := exp ((-t₀) • A) (h t₀); let u : ℝ → E := fun s ↦ exp (s • A) c
  have hu_eq (s : ℝ) : u s = exp ((s - t₀) • A) (h t₀) := by
    simp only [u, c, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  have hu : IsLinearSol A 0 u := fun s ↦ by
    simpa only [u, Pi.zero_apply, add_zero, map_zero, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s c)
  obtain ⟨_, _, hv⟩ := A.existsUnique_hasDerivAt_add (f := 0) continuous_const (h t₀) t₀
  rw [← hu_eq t]
  exact congrFun ((hv h ⟨rfl, hh⟩).trans (hv u ⟨by simp [hu_eq], hu⟩).symm) t

/-- Existence and uniqueness of a global solution to `x' = A x + g` with `x t₀ = x₀`. -/
theorem existsUnique_isLinearSol_at [CompleteSpace E] (A : E →L[ℝ] E) {g : ℝ → E}
    (hg : Continuous g) (x₀ : E) (t₀ : ℝ) :
    ∃! x : ℝ → E, x t₀ = x₀ ∧ IsLinearSol A g x := A.existsUnique_hasDerivAt_add hg x₀ t₀

end LinearSolDefs

section RecurrenceDefs

/-- A function `f : ℝ → E` is **Bohr almost-periodic** if it is continuous and its `ε`-almost
periods are relatively dense in `ℝ` for every `ε > 0`. -/
def IsBohrAlmostPeriodic {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  Continuous f ∧ ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L), ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ ε

/-- Definitional unfolding of `ODE.IsBohrAlmostPeriodic`. -/
theorem isBohrAlmostPeriodic_def {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    IsBohrAlmostPeriodic f = (Continuous f ∧ ∀ ε > 0, ∃ L > 0, ∀ a : ℝ,
      ∃ τ ∈ Icc a (a + L), ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ ε) := by rfl

/-- Characterization of `ODE.IsBohrAlmostPeriodic`. -/
@[grind =] theorem isBohrAlmostPeriodic_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    IsBohrAlmostPeriodic f ↔ Continuous f ∧ ∀ ε > 0, ∃ L > 0, ∀ a : ℝ,
      ∃ τ ∈ Icc a (a + L), ∀ t : ℝ, ‖f (t + τ) - f t‖ ≤ ε := by rfl

/-- Constant functions are Bohr almost-periodic. -/
@[simp] theorem isBohrAlmostPeriodic_const {E : Type*} [NormedAddCommGroup E] (c : E) :
    IsBohrAlmostPeriodic (fun _ : ℝ ↦ c) :=
  ⟨continuous_const, fun _ hε ↦
    ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, by simpa using hε.le⟩⟩⟩

/-- A function `f : ℝ → E` is **quasi-periodic** if `f t = F (fun i ↦ ω i * t)` for a continuous
`1`-periodic-in-each-coordinate function `F : (Fin k → ℝ) → E`. -/
def IsQuasiPeriodic {E : Type*} [TopologicalSpace E] (f : ℝ → E) : Prop :=
  ∃ (k : ℕ) (ω : Fin k → ℝ) (F : (Fin k → ℝ) → E), Continuous F ∧
    (∀ (x : Fin k → ℝ) (i : Fin k), F (x + Pi.single i 1) = F x) ∧
    ∀ t : ℝ, f t = F (fun i ↦ ω i * t)

/-- Definitional unfolding of `ODE.IsQuasiPeriodic`. -/
theorem isQuasiPeriodic_def {E : Type*} [TopologicalSpace E] (f : ℝ → E) :
    IsQuasiPeriodic f = (∃ (k : ℕ) (ω : Fin k → ℝ) (F : (Fin k → ℝ) → E), Continuous F ∧
      (∀ (x : Fin k → ℝ) (i : Fin k), F (x + Pi.single i 1) = F x) ∧
      ∀ t : ℝ, f t = F (fun i ↦ ω i * t)) := by rfl

/-- Characterization of `ODE.IsQuasiPeriodic`. -/
@[grind =] theorem isQuasiPeriodic_iff {E : Type*} [TopologicalSpace E] {f : ℝ → E} :
    IsQuasiPeriodic f ↔ ∃ (k : ℕ) (ω : Fin k → ℝ) (F : (Fin k → ℝ) → E), Continuous F ∧
      (∀ (x : Fin k → ℝ) (i : Fin k), F (x + Pi.single i 1) = F x) ∧
      ∀ t : ℝ, f t = F (fun i ↦ ω i * t) := by rfl

/-- Constant functions are quasi-periodic. -/
@[simp] theorem isQuasiPeriodic_const {E : Type*} [TopologicalSpace E] (c : E) :
    IsQuasiPeriodic (fun _ : ℝ ↦ c) :=
  ⟨0, Fin.elim0, fun _ ↦ c, continuous_const, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every Bohr almost-periodic function has bounded range. -/
theorem IsBohrAlmostPeriodic.isBounded_range {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IsBohrAlmostPeriodic f) : Bornology.IsBounded (range f) := by
  obtain ⟨L, _, hrel⟩ := hf.2 1 one_pos
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image hf.1).isBounded.subset_closedBall (0 : E)
  refine isBounded_iff_forall_norm_le.2 ⟨M + 1, ?_⟩
  rintro _ ⟨t, rfl⟩; obtain ⟨τ, hτ, hdist⟩ := hrel (-t)
  have hftτ : ‖f (t + τ)‖ ≤ M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hM ⟨t + τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩
  exact (show ‖f t‖ ≤ ‖f (t + τ)‖ + ‖f (t + τ) - f t‖ by
    simpa only [sub_sub_cancel] using norm_sub_le (f (t + τ)) (f (t + τ) - f t)).trans
    (add_le_add hftτ (hdist t))

/-- Every quasi-periodic function is continuous. -/
theorem IsQuasiPeriodic.continuous {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : IsQuasiPeriodic f) : Continuous f := by
  obtain ⟨_, _, F, hF, _, hf_eq⟩ := hf
  exact (hF.comp (continuous_pi fun _ ↦ continuous_const.mul continuous_id)).congr
    fun t ↦ (hf_eq t).symm

private lemma periodic_pi_int_shift {E : Type*} {k : ℕ} {F : (Fin k → ℝ) → E}
    (hF : ∀ (x : Fin k → ℝ) (i : Fin k), F (x + Pi.single i 1) = F x)
    (x : Fin k → ℝ) (n : Fin k → ℤ) : F (fun i ↦ x i + (n i : ℝ)) = F x := by
  have hcoord (y : Fin k → ℝ) (i : Fin k) (m : ℤ) : F (y + Pi.single i (m : ℝ)) = F y := by
    induction m using Int.induction_on with
    | zero => simp
    | succ a ih =>
      rw [show y + Pi.single i (((a : ℤ) + 1 : ℤ) : ℝ) =
        (y + Pi.single i ((a : ℤ) : ℝ)) + Pi.single i 1 by
          ext j; by_cases hj : j = i <;> simp [hj, add_assoc], hF, ih]
    | pred a ih =>
      rw [← ih, ← hF (y + Pi.single i _) i]; congr 1
      ext j; by_cases hj : j = i
      · subst hj; push_cast; simp only [Pi.add_apply, Pi.single_eq_same]; ring
      · simp [hj]
  have hsum : ∀ (s : Finset (Fin k)) (y : Fin k → ℝ),
      F (y + ∑ i ∈ s, Pi.single i (n i : ℝ)) = F y := fun s ↦ by
    classical
    refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih y ↦ ?_
    rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, hcoord, ih]
  rw [show (fun i ↦ x i + (n i : ℝ)) = x + ∑ i ∈ Finset.univ, Pi.single i (n i : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply], hsum]

private lemma exists_norm_le_of_periodic_pi {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {F : (Fin k → ℝ) → E} (hF_cont : Continuous F)
    (hF_per : ∀ (x : Fin k → ℝ) (i : Fin k), F (x + Pi.single i 1) = F x) :
    ∃ M : ℝ, ∀ x : Fin k → ℝ, ‖F x‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    hF_cont).isBounded.subset_closedBall 0
  refine ⟨M, fun x ↦ ?_⟩; rw [← periodic_pi_int_shift hF_per x (fun i ↦ -⌊x i⌋)]
  have hu : (fun i ↦ x i + ((-⌊x i⌋ : ℤ) : ℝ)) ∈ Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1 := fun i _ ↦ by
    change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
    rw [show x i + ((-⌊x i⌋ : ℤ) : ℝ) = Int.fract (x i) by simp [Int.fract, sub_eq_add_neg]]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hM ⟨_, hu, rfl⟩

private lemma dist_pi_add_right {k : ℕ} (x y c : Fin k → ℝ) :
    dist (fun i ↦ x i + c i) (fun i ↦ y i + c i) = dist x y :=
  le_antisymm
    ((dist_pi_le_iff dist_nonneg).2 fun i ↦ by simpa [Real.dist_eq] using dist_le_pi_dist x y i)
    ((dist_pi_le_iff dist_nonneg).2 fun i ↦ by
      simpa [Real.dist_eq] using dist_le_pi_dist (fun j ↦ x j + c j) (fun j ↦ y j + c j) i)

private lemma uniformContinuous_of_periodic_pi {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {F : (Fin k → ℝ) → E} (hF_cont : Continuous F)
    (hF_per : ∀ (x : Fin k → ℝ) (i : Fin k), F (x + Pi.single i 1) = F x) :
    UniformContinuous F := by
  let K : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Icc (-1 : ℝ) 2
  obtain huc := Metric.uniformContinuousOn_iff.1
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous
      hF_cont.continuousOn)
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδF⟩ := huc ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun x y hxy ↦ ?_⟩
  let n : Fin k → ℤ := fun i ↦ -⌊x i⌋
  have hfr (i : Fin k) : x i + (n i : ℝ) = Int.fract (x i) := by simp [n, Int.fract, sub_eq_add_neg]
  rw [← periodic_pi_int_shift hF_per x n, ← periodic_pi_int_shift hF_per y n]
  refine hδF _ (fun i _ ↦ ⟨by linarith [hfr i, Int.fract_nonneg (x i)],
    by linarith [hfr i, Int.fract_lt_one (x i)]⟩) _ (fun i _ ↦ ?_) (by
      rw [dist_pi_add_right x y (fun i ↦ (n i : ℝ))]; exact hxy.trans_le (min_le_left _ _))
  have hd := abs_lt.1 (show |y i - x i| < 1 / 2 by
    rw [← Real.dist_eq, dist_comm]
    exact (dist_le_pi_dist x y i).trans_lt (hxy.trans_le (min_le_right _ _)))
  exact ⟨by linarith [hfr i, Int.fract_nonneg (x i)], by linarith [hfr i, Int.fract_lt_one (x i)]⟩

/-- Every quasi-periodic function into a normed group has bounded range. -/
theorem IsQuasiPeriodic.isBounded_range {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IsQuasiPeriodic f) : Bornology.IsBounded (range f) := by
  obtain ⟨_, _, F, hF_cont, hF_per, hf_eq⟩ := hf
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic_pi hF_cont hF_per
  exact isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨t, rfl⟩; rw [hf_eq t]; exact hM _⟩

end RecurrenceDefs

end ODE

/-! ### Hyperbolic and Hurwitz-Stable Operators and Matrices -/

namespace ContinuousLinearMap

section HyperbolicHurwitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bounded operator on a finite-dimensional real space is **Hurwitz stable** if every complex
root of its characteristic polynomial has strictly negative real part. -/
def IsHurwitzStable (A : E →L[ℝ] E) : Prop :=
  ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0

/-- Definitional unfolding of `ContinuousLinearMap.IsHurwitzStable`. -/
theorem isHurwitzStable_def (A : E →L[ℝ] E) :
    IsHurwitzStable A = (∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0) := by rfl

/-- Characterization of `ContinuousLinearMap.IsHurwitzStable`. -/
@[grind =] theorem isHurwitzStable_iff {A : E →L[ℝ] E} :
    IsHurwitzStable A ↔ ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0 := by rfl

/-- Every Hurwitz-stable operator is spectrally hyperbolic. -/
theorem IsHurwitzStable.isSpectrallyHyperbolic {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) :
    A.IsSpectrallyHyperbolic :=
  fun z hz ↦ ne_of_lt (hA z hz)

/-- **Exponential operator-norm decay for Hurwitz-stable operators.** -/
theorem IsHurwitzStable.exists_exp_decay {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • A)‖ ≤ K * Real.exp (-α * t) :=
  A.exists_norm_exp_smul_le_of_aeval_eq_zero (coe_injective (by
    rw [toLinearMap_aeval, toLinearMap_zero]; exact LinearMap.aeval_self_charpoly _)) hA

/-- **Exponential dichotomy for spectrally hyperbolic operators.** -/
theorem IsSpectrallyHyperbolic.exists_dichotomy {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute A P ∧ ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :=
  A.exists_projection_exponential_bounds_of_charpoly hA

/-- `-id` is Hurwitz stable on every finite-dimensional real normed space. -/
theorem isHurwitzStable_neg_id : (-(ContinuousLinearMap.id ℝ E)).IsHurwitzStable := fun z hz ↦ by
  rw [show ((-(ContinuousLinearMap.id ℝ E) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
    (0 : Module.End ℝ E) - (1 : ℝ) • (1 : Module.End ℝ E) by ext; simp,
    LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero] at hz
  simp only [Polynomial.pow_comp, Polynomial.X_comp, map_pow, map_add, aeval_X, map_one,
    pow_eq_zero_iff'] at hz
  rw [eq_neg_of_add_eq_zero_left hz.1]; norm_num

/-- `-id` is spectrally hyperbolic on every finite-dimensional real normed space. -/
theorem isSpectrallyHyperbolic_neg_id : (-(ContinuousLinearMap.id ℝ E)).IsSpectrallyHyperbolic :=
  isHurwitzStable_neg_id.isSpectrallyHyperbolic

/-- `id` is spectrally hyperbolic on every finite-dimensional real normed space. -/
theorem isSpectrallyHyperbolic_id : (ContinuousLinearMap.id ℝ E).IsSpectrallyHyperbolic :=
  fun z hz ↦ by
    change aeval z (1 : Module.End ℝ E).charpoly = 0 at hz
    rw [LinearMap.charpoly_one, map_pow, map_sub, aeval_X, map_one, pow_eq_zero_iff'] at hz
    rw [sub_eq_zero.1 hz.1]; norm_num

/-- `id` is not Hurwitz stable on any nontrivial finite-dimensional real normed space. -/
theorem not_isHurwitzStable_id [Nontrivial E] : ¬ (ContinuousLinearMap.id ℝ E).IsHurwitzStable :=
  fun h ↦ by
    have hlt := h 1 (by
      change aeval (1 : ℂ) (1 : Module.End ℝ E).charpoly = 0
      rw [LinearMap.charpoly_one, map_pow, map_sub, aeval_X, map_one, sub_self,
        zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne'])
    norm_num at hlt

/-- The zero operator is not spectrally hyperbolic on any nontrivial finite-dimensional real normed
space. -/
theorem not_isSpectrallyHyperbolic_zero [Nontrivial E] :
    ¬ (0 : E →L[ℝ] E).IsSpectrallyHyperbolic := fun h ↦
  h 0 (by
    change aeval (0 : ℂ) (0 : Module.End ℝ E).charpoly = 0
    rw [LinearMap.charpoly_zero, map_pow, aeval_X,
      zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne']) (by norm_num)

end HyperbolicHurwitz

end ContinuousLinearMap

namespace Matrix

section MatrixHyperbolic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix is **spectrally hyperbolic** if no complex root of its characteristic
polynomial lies on the imaginary axis. -/
def IsSpectrallyHyperbolic (A : Matrix ι ι ℝ) : Prop :=
  ∀ z : ℂ, aeval z A.charpoly = 0 → z.re ≠ 0

/-- Definitional unfolding of `Matrix.IsSpectrallyHyperbolic`. -/
theorem isSpectrallyHyperbolic_def (A : Matrix ι ι ℝ) :
    IsSpectrallyHyperbolic A = (∀ z : ℂ, aeval z A.charpoly = 0 → z.re ≠ 0) := by rfl

/-- Characterization of `Matrix.IsSpectrallyHyperbolic`. -/
@[grind =] theorem isSpectrallyHyperbolic_iff {A : Matrix ι ι ℝ} :
    IsSpectrallyHyperbolic A ↔ ∀ z : ℂ, aeval z A.charpoly = 0 → z.re ≠ 0 := by rfl

/-- Every Hurwitz-stable real matrix is spectrally hyperbolic. -/
theorem IsHurwitzStable.isSpectrallyHyperbolic {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) :
    A.IsSpectrallyHyperbolic := fun z hz ↦ ne_of_lt (isHurwitzStable_iff.1 hA z hz)

/-- The continuous linear map induced by `A` on `EuclideanSpace ℝ ι` has characteristic polynomial
`A.charpoly`. -/
@[simp] theorem charpoly_toEuclideanCLM (A : Matrix ι ι ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly =
      A.charpoly := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix _ b,
    show LinearMap.toMatrix b b (toEuclideanCLM (𝕜 := ℝ) A : _ →ₗ[ℝ] _) = A by
      ext i j; simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]]

/-- A real matrix is spectrally hyperbolic iff its Euclidean operator is spectrally hyperbolic. -/
@[simp] theorem isSpectrallyHyperbolic_toEuclideanCLM_iff (A : Matrix ι ι ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) A).IsSpectrallyHyperbolic ↔ A.IsSpectrallyHyperbolic := by
  simp only [ContinuousLinearMap.isSpectrallyHyperbolic_iff, isSpectrallyHyperbolic_iff,
    charpoly_toEuclideanCLM]

/-- A real matrix is Hurwitz stable iff its Euclidean operator is Hurwitz stable. -/
@[simp] theorem isHurwitzStable_toEuclideanCLM_iff (A : Matrix ι ι ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) A).IsHurwitzStable ↔ A.IsHurwitzStable := by
  simp only [ContinuousLinearMap.isHurwitzStable_iff, isHurwitzStable_iff, charpoly_toEuclideanCLM]

private lemma charpoly_inv_mul_mul {A B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * A * B).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm (B⁻¹ * A) B, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 hB), Matrix.one_mul]

/-- Spectral hyperbolicity of a real matrix is invariant under similarity `A ↦ B⁻¹ * A * B`. -/
theorem isSpectrallyHyperbolic_conj_iff {A B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * A * B).IsSpectrallyHyperbolic ↔ A.IsSpectrallyHyperbolic := by
  simp only [isSpectrallyHyperbolic_iff, charpoly_inv_mul_mul hB]

/-- Hurwitz stability of a real matrix is invariant under similarity `A ↦ B⁻¹ * A * B`. -/
theorem isHurwitzStable_conj_iff {A B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * A * B).IsHurwitzStable ↔ A.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, charpoly_inv_mul_mul hB]

end MatrixHyperbolic

section BlockDiagonalSimilarity

private lemma isHurwitzStable_of_forward_exp_decay {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ → (Fin d → ℝ),
      (∀ s, HasDerivAt y (M *ᵥ y s) s) → ‖y t‖ ≤ K * Real.exp (-α * t) * ‖y 0‖) :
    M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  let u : Fin d → ℝ := fun i ↦ (v i).re; let w : Fin d → ℝ := fun i ↦ (v i).im
  have hMu : M *ᵥ u = z.re • u - z.im • w := by
    ext i; simpa [u, w, mulVec, dotProduct] using congrArg Complex.re (congrFun hmv i)
  have hMw : M *ᵥ w = z.im • u + z.re • w := by
    ext i; simpa [u, w, mulVec, dotProduct, add_comm] using congrArg Complex.im (congrFun hmv i)
  let sol (a b : Fin d → ℝ) : ℝ → Fin d → ℝ := fun t ↦
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b)
  have hsol (a b : Fin d → ℝ) (ha : M *ᵥ a = z.re • a - z.im • b)
      (hb : M *ᵥ b = z.im • a + z.re • b) (s : ℝ) : HasDerivAt (sol a b) (M *ᵥ sol a b s) s := by
    have de := (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul z.re)
    have dc := (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul z.im)
    have ds := (Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul z.im)
    refine (de.smul ((dc.smul_const a).sub (ds.smul_const b))).congr_deriv ?_
    dsimp only [sol]; rw [mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, ha, hb]
    ext i; simp only [Function.comp_def, id_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have huw_pos : 0 < ‖u‖ + ‖w‖ := by
    by_contra hle; push Not at hle
    have hu0 : u = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg w]) (norm_nonneg u))
    have hw0 : w = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg u]) (norm_nonneg w))
    exact hv (funext fun i ↦ Complex.ext (congrFun hu0 i) (congrFun hw0 i))
  by_contra hge; push Not at hge
  have hpos : 0 < z.re + α := by linarith
  set t : ℝ := (2 * K) / (z.re + α)
  have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have h1 : ‖sol u w t‖ ≤ K * Real.exp (-α * t) * ‖u‖ := by
    simpa [sol] using hdecay t ht (sol u w) (hsol u w hMu hMw)
  have h2 : ‖sol w (-u) t‖ ≤ K * Real.exp (-α * t) * ‖w‖ := by
    simpa [sol] using hdecay t ht (sol w (-u))
      (hsol w (-u) (by simp [hMw, sub_neg_eq_add, add_comm])
        (by rw [mulVec_neg, hMu, smul_neg]; abel))
  have hcomb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x : Fin d → ℝ)
      (hx : a • sol u w t + b • sol w (-u) t = Real.exp (z.re * t) • x) :
      Real.exp (z.re * t) * ‖x‖ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖w‖) := by
    calc Real.exp (z.re * t) * ‖x‖ = ‖a • sol u w t + b • sol w (-u) t‖ := by
          rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ |a| * ‖sol u w t‖ + |b| * ‖sol w (-u) t‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using
            norm_add_le (a • sol u w t) (b • sol w (-u) t)
      _ ≤ 1 * ‖sol u w t‖ + 1 * ‖sol w (-u) t‖ := by gcongr
      _ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖w‖) := by linarith
  have hnu := hcomb (Real.cos (z.im * t)) (Real.sin (z.im * t))
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) u (by
      ext i; simp only [sol, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * u i * Real.cos_sq_add_sin_sq (z.im * t))
  have hnw := hcomb (-Real.sin (z.im * t)) (Real.cos (z.im * t))
    (by simpa using Real.abs_sin_le_one _) (Real.abs_cos_le_one _) w (by
      ext i; simp only [sol, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * w i * Real.cos_sq_add_sin_sq (z.im * t))
  have hdiv : Real.exp (z.re * t) ≤ 2 * K * Real.exp (-α * t) :=
    le_of_mul_le_mul_right (by linarith : Real.exp (z.re * t) * (‖u‖ + ‖w‖) ≤
      2 * K * Real.exp (-α * t) * (‖u‖ + ‖w‖)) huw_pos
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (α * t)).le
  rw [← Real.exp_add, show z.re * t + α * t = (z.re + α) * t by ring, mul_div_cancel₀ _ hpos.ne',
    mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp (2 * K)]

private lemma isHurwitzStable_toMatrix_of_subspace_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d : ℕ} {T : E →L[ℝ] E} {W : Submodule ℝ E}
    (hW : ∀ x ∈ W, (T : E →ₗ[ℝ] E) x ∈ W) (bW : Module.Basis (Fin d) ℝ W)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ∀ w : W,
      ‖exp (t • T) (w : E)‖ ≤ K * Real.exp (-α * t) * ‖(w : E)‖) :
    (LinearMap.toMatrix bW bW ((T : E →ₗ[ℝ] E).restrict hW)).IsHurwitzStable := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis bW
  let M := LinearMap.toMatrix bW bW ((T : E →ₗ[ℝ] E).restrict hW)
  let eW : (Fin d → ℝ) ≃L[ℝ] W := bW.equivFun.symm.toContinuousLinearEquiv
  let C : ℝ := ‖(eW : (Fin d → ℝ) →L[ℝ] W)‖; let C' : ℝ := ‖(eW.symm : W →L[ℝ] (Fin d → ℝ))‖
  refine isHurwitzStable_of_forward_exp_decay (K := C' * K * C) (α := α) (by positivity) hα
    fun t ht y hy ↦ ?_
  have hT_eW (v : Fin d → ℝ) : T (eW v : E) = (eW (M *ᵥ v) : E) := by
    have hev (w : Fin d → ℝ) : bW.equivFun (eW w) = w := bW.equivFun.apply_symm_apply w
    change ((T : E →ₗ[ℝ] E).restrict hW (eW v) : E) = (eW (M *ᵥ v) : E)
    refine congrArg Subtype.val (bW.equivFun.injective ?_)
    have hrepr := LinearMap.toMatrix_mulVec_repr bW bW ((T : E →ₗ[ℝ] E).restrict hW) (eW v)
    change M *ᵥ bW.equivFun (eW v) = bW.equivFun (((T : E →ₗ[ℝ] E).restrict hW) (eW v)) at hrepr
    rw [hev (M *ᵥ v), ← hrepr, hev v]
  have hx_sol : ODE.IsLinearSol T 0 (fun s ↦ (eW (y s) : E)) := fun s ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, ContinuousLinearEquiv.coe_coe, Pi.zero_apply, add_zero, hT_eW] using
      (W.subtypeL.comp (eW : (Fin d → ℝ) →L[ℝ] W)).hasFDerivAt.comp_hasDerivAt s (hy s)
  calc ‖y t‖ ≤ C' * ‖(eW (y t) : E)‖ := by
        change ‖y t‖ ≤ C' * ‖eW (y t)‖
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
          ContinuousLinearMap.le_opNorm (eW.symm : W →L[ℝ] (Fin d → ℝ)) (eW (y t))
    _ ≤ C' * (K * Real.exp (-α * t) * ‖(eW (y 0) : E)‖) := by
        rw [show (eW (y t) : E) = exp (t • T) (eW (y 0) : E) by
          simpa only [sub_zero] using ODE.eq_exp_smul_of_isLinearSol_zero hx_sol t 0]
        exact mul_le_mul_of_nonneg_left (hdecay t ht (eW (y 0))) (norm_nonneg _)
    _ ≤ C' * (K * Real.exp (-α * t) * (C * ‖y 0‖)) := by
        gcongr; exact ContinuousLinearMap.le_opNorm (eW : (Fin d → ℝ) →L[ℝ] W) (y 0)
    _ = C' * K * C * Real.exp (-α * t) * ‖y 0‖ := by ring

/-- **Real block-diagonal similarity for spectrally hyperbolic matrices.** Every real spectrally
hyperbolic `m × m` matrix `A` is similar over `ℝ` to
`(Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm` with `B₁` and `-B₂` Hurwitz stable. -/
theorem IsSpectrallyHyperbolic.exists_blockDiagonal_similarity {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSpectrallyHyperbolic) :
    ∃ (k : ℕ) (e : Fin m ≃ Fin k ⊕ Fin (m - k)) (B : Matrix (Fin m) (Fin m) ℝ)
      (B₁ : Matrix (Fin k) (Fin k) ℝ) (B₂ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ),
      k ≤ m ∧ B.det ≠ 0 ∧
      B⁻¹ * A * B = (Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm ∧
      B₁.IsHurwitzStable ∧ (-B₂).IsHurwitzStable := by
  let L := toEuclideanCLM (𝕜 := ℝ) A
  obtain ⟨P, hP, hLP, K, α, _, hα, hs, hu⟩ :=
    ((isSpectrallyHyperbolic_toEuclideanCLM_iff A).2 hA).exists_dichotomy
  let S := LinearMap.range P.toLinearMap; let U := LinearMap.ker P.toLinearMap
  have hP_idem (x : EuclideanSpace ℝ (Fin m)) : P (P x) = P x := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x
  have hLP_apply (x : EuclideanSpace ℝ (Fin m)) : L (P x) = P (L x) := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hLP.eq x
  have hcompl : IsCompl S U := by
    refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
    · rintro _ ⟨y, rfl⟩ hxU; change P (P y) = 0 at hxU; rwa [hP_idem] at hxU
    · rw [← add_sub_cancel (P x) x]
      exact Submodule.add_mem_sup ⟨x, rfl⟩
        (show P (x - P x) = 0 by rw [map_sub, hP_idem, sub_self])
  let k : ℕ := Module.finrank ℝ S
  have hdim_add : k + Module.finrank ℝ U = m := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, finrank_euclideanSpace_fin]
  have hk_le : k ≤ m := by omega
  let e : Fin m ≃ Fin k ⊕ Fin (m - k) :=
    (finCongr (Nat.add_sub_of_le hk_le).symm).trans finSumFinEquiv.symm
  let bS := Module.finBasis ℝ S
  let bU := (Module.finBasis ℝ U).reindex (finCongr (show Module.finrank ℝ U = m - k by omega))
  let eSU := Submodule.prodEquivOfIsCompl S U hcompl
  let bSU := (bS.prod bU).map eSU; let b := bSU.reindex e.symm
  let b₀ := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hS_inv : ∀ x ∈ S, (L : _ →ₗ[ℝ] _) x ∈ S := by
    rintro _ ⟨y, rfl⟩; exact ⟨L y, (hLP_apply y).symm⟩
  have hU_inv : ∀ x ∈ U, (L : _ →ₗ[ℝ] _) x ∈ U := fun x hx ↦
    show P (L x) = 0 by rw [← hLP_apply, show P x = 0 from hx, map_zero]
  let B₁ := LinearMap.toMatrix bS bS ((L : _ →ₗ[ℝ] _).restrict hS_inv)
  let B₂ := LinearMap.toMatrix bU bU ((L : _ →ₗ[ℝ] _).restrict hU_inv)
  let B := b₀.toMatrix b
  have hB_inv_mul : b.toMatrix b₀ * B = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b b₀
  have hB_det : B.det ≠ 0 := fun hdet ↦
    zero_ne_one (by simpa [Matrix.det_mul, hdet] using congrArg Matrix.det hB_inv_mul : (0 : ℝ) = 1)
  have hbSU_mat : LinearMap.toMatrix bSU bSU (L : _ →ₗ[ℝ] _) = Matrix.fromBlocks B₁ 0 0 B₂ := by
    ext i j; cases j with
    | inl j =>
      rw [LinearMap.toMatrix_apply, show (L : _ →ₗ[ℝ] _) (bSU (Sum.inl j)) =
        eSU ((L : _ →ₗ[ℝ] _).restrict hS_inv (bS j), 0) by
          simp [bSU, eSU, Submodule.coe_prodEquivOfIsCompl']]
      cases i <;> simp [bSU, B₁, Matrix.fromBlocks, LinearMap.toMatrix_apply]
    | inr j =>
      rw [LinearMap.toMatrix_apply, show (L : _ →ₗ[ℝ] _) (bSU (Sum.inr j)) =
        eSU (0, (L : _ →ₗ[ℝ] _).restrict hU_inv (bU j)) by
          simp [bSU, eSU, Submodule.coe_prodEquivOfIsCompl']]
      cases i <;> simp [bSU, B₂, Matrix.fromBlocks, LinearMap.toMatrix_apply]
  have hblock : B⁻¹ * A * B = (Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm := by
    rw [Matrix.inv_eq_left_inv hB_inv_mul,
      show A = LinearMap.toMatrix b₀ b₀ (L : _ →ₗ[ℝ] _) by
        ext i j; simp [b₀, L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]]
    change b.toMatrix b₀ * LinearMap.toMatrix b₀ b₀ (L : _ →ₗ[ℝ] _) * b₀.toMatrix b = _
    rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b₀ b,
      ← LinearMap.toMatrix_id_eq_basis_toMatrix b b₀,
      ← LinearMap.toMatrix_comp b₀ b₀ b LinearMap.id (L : _ →ₗ[ℝ] _),
      ← LinearMap.toMatrix_comp b b₀ b (LinearMap.id ∘ₗ (L : _ →ₗ[ℝ] _)) LinearMap.id,
      LinearMap.id_comp, LinearMap.comp_id, ← hbSU_mat]
    ext i j; simp [b, LinearMap.toMatrix_apply]
  have hB₁ : B₁.IsHurwitzStable :=
    isHurwitzStable_toMatrix_of_subspace_decay hS_inv bS K.coe_nonneg (NNReal.coe_pos.2 hα)
      fun t ht w ↦ by
        obtain ⟨y, hy⟩ := w.property
        simpa [show P (w : EuclideanSpace ℝ (Fin m)) = w by rw [← hy]; exact hP_idem y] using
          hs t ht (w : EuclideanSpace ℝ (Fin m))
  have hU_neg : ∀ x ∈ U, (-L).toLinearMap x ∈ U := fun x hx ↦ U.neg_mem (hU_inv x hx)
  have hB₂ : (-B₂).IsHurwitzStable := by
    rw [show -B₂ = LinearMap.toMatrix bU bU ((-L).toLinearMap.restrict hU_neg) by
      rw [← map_neg (LinearMap.toMatrix bU bU)]
      exact congrArg (LinearMap.toMatrix bU bU) (LinearMap.ext fun _ ↦ Subtype.ext (by simp))]
    refine isHurwitzStable_toMatrix_of_subspace_decay hU_neg bU K.coe_nonneg (NNReal.coe_pos.2 hα)
      fun t ht w ↦ ?_
    simpa only [show (w : EuclideanSpace ℝ (Fin m)) - P (w : EuclideanSpace ℝ (Fin m)) = w by
      rw [show P (w : EuclideanSpace ℝ (Fin m)) = 0 from w.property, sub_zero],
      smul_neg, neg_smul, mul_neg, neg_mul] using
      hu (-t) (by linarith) (w : EuclideanSpace ℝ (Fin m))
  exact ⟨k, e, B, B₁, B₂, hk_le, hB_det, hblock, hB₁, hB₂⟩

end BlockDiagonalSimilarity

end Matrix

/-! ### Green Integral Bounds, Uniqueness, Recurrence, and Stability -/

namespace ODE

section GreenIntegralTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-translation equivariance of the whole-line Green integral. -/
@[simp] theorem greenIntegral_comp_add_right (A P : E →L[ℝ] E) (g : ℝ → E) (t τ : ℝ) :
    A.greenIntegral P (fun s ↦ g (s + τ)) t = A.greenIntegral P g (t + τ) := by
  rw [ContinuousLinearMap.greenIntegral_def, ContinuousLinearMap.greenIntegral_def]
  have hshift (s s' : Set ℝ) (hs : s' = (fun r : ℝ ↦ r + τ) ⁻¹' s) (f : ℝ → E) :
      (∫ x in s', exp ((t - x) • A) (f (x + τ))) = ∫ u in s, exp (((t + τ) - u) • A) (f u) := by
    rw [hs]
    simpa only [add_sub_add_right_eq_sub] using
      (measurePreserving_add_right volume τ).setIntegral_preimage_emb
        (measurableEmbedding_addRight τ) (fun u ↦ exp (((t + τ) - u) • A) (f u)) s
  rw [hshift (Iic (t + τ)) (Iic t) (by ext; simp) (fun u ↦ P (g u)),
    hshift (Ioi (t + τ)) (Ioi t) (by ext; simp) (fun u ↦ g u - P (g u))]

/-- The Green integral preserves `T`-periodicity of the forcing term. -/
theorem periodic_greenIntegral (A P : E →L[ℝ] E) {g : ℝ → E} {T : ℝ}
    (hg : Function.Periodic g T) : Function.Periodic (A.greenIntegral P g) T := fun t ↦ by
  rw [← greenIntegral_comp_add_right]
  exact congrArg (fun f ↦ A.greenIntegral P f t) (funext hg)

section Dichotomy

variable {A P : E →L[ℝ] E} {K α : ℝ≥0}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
  (hα : 0 < α)
include hs hu hα

/-- **Pointwise bound for the Green integral.** -/
theorem norm_greenIntegral_le {M : ℝ} {g : ℝ → E} (hgM : ∀ s : ℝ, ‖g s‖ ≤ M) (t : ℝ) :
    ‖A.greenIntegral P g t‖ ≤ (2 * (K : ℝ) / (α : ℝ)) * M := by
  have hM : 0 ≤ M := (norm_nonneg (g 0)).trans (hgM 0)
  have hker := (lintegral_sub_left_eq_self
    (fun x ↦ ENNReal.ofReal ((K : ℝ) * Real.exp (-((α : ℝ) * |x|)))) t).trans
    (TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs (NNReal.coe_pos.2 hα) K)
  have hmono : (∫⁻ s, ENNReal.ofReal ((K : ℝ) * Real.exp (-((α : ℝ) * |t - s|))) * ‖g s‖ₑ) ≤
      ∫⁻ s, ENNReal.ofReal ((K : ℝ) * Real.exp (-((α : ℝ) * |t - s|))) * ENNReal.ofReal M :=
    lintegral_mono fun s ↦ by gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgM s)
  have hen : ‖A.greenIntegral P g t‖ₑ ≤ ENNReal.ofReal ((2 * (K : ℝ) / (α : ℝ)) * M) :=
    (A.enorm_greenIntegral_le hs hu g t).trans <| hmono.trans_eq <| by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hker,
        ← ENNReal.ofReal_mul (by positivity)]
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen

/-- Under an exponential dichotomy, the Green integral of a bounded forcing term is bounded. -/
theorem isBounded_range_greenIntegral {g : ℝ → E} (hg_bdd : Bornology.IsBounded (range g)) :
    Bornology.IsBounded (range (A.greenIntegral P g)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  exact isBounded_iff_forall_norm_le.2 ⟨(2 * (K : ℝ) / (α : ℝ)) * M, by
    rintro _ ⟨t, rfl⟩; exact norm_greenIntegral_le hs hu hα (fun s ↦ hM (g s) ⟨s, rfl⟩) t⟩

/-- Under an exponential dichotomy on a Banach space, `A.greenIntegral P g` solves
`x' = A x + g`. -/
theorem isLinearSol_greenIntegral [CompleteSpace E] {g : ℝ → E}
    (hg : Continuous g) (hg_bdd : Bornology.IsBounded (range g)) :
    IsLinearSol A g (A.greenIntegral P g) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  exact fun t ↦ A.hasDerivAt_greenIntegral hs hu hα hg (fun s ↦ hM (g s) ⟨s, rfl⟩) t

/-- **Uniqueness of bounded homogeneous solutions under an exponential dichotomy.** -/
theorem eq_zero_of_isLinearSol_zero_of_bdd [CompleteSpace E] {h : ℝ → E} (hAP : Commute A P)
    (hh : IsLinearSol A 0 h) (hbdd : Bornology.IsBounded (range h)) : h = 0 := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hcomm (r : ℝ) (v : E) : P (exp (r • A) v) = exp (r • A) (P v) := by
    simpa only [mul_apply_eq_comp] using (DFunLike.congr_fun ((hAP.smul_left r).exp_left.eq) v).symm
  have htend : Tendsto (fun s : ℝ ↦ (K : ℝ) * Real.exp (-(α : ℝ) * s) * M) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, zero_mul] using
      ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.2 (NNReal.coe_pos.2 hα)))).const_mul (K : ℝ)).mul_const M
  funext t
  have hP0 : P (h t) = 0 := norm_eq_zero.1 <| le_antisymm (ge_of_tendsto htend <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs0
    rw [show h t = exp (s • A) (h (t - s)) by
      simpa only [sub_sub_cancel] using eq_exp_smul_of_isLinearSol_zero hh t (t - s), hcomm]
    exact (hs s hs0 _).trans (by gcongr; exact hM _ ⟨t - s, rfl⟩)) (norm_nonneg _)
  have hQ0 : h t - P (h t) = 0 := norm_eq_zero.1 <| le_antisymm (ge_of_tendsto htend <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs0
    rw [show h t = exp ((-s) • A) (h (t + s)) by
      simpa only [sub_add_cancel_left] using eq_exp_smul_of_isLinearSol_zero hh t (t + s),
      hcomm, ← map_sub]
    refine (hu (-s) (by linarith) _).trans ?_
    rw [mul_neg, neg_mul]; gcongr; exact hM _ ⟨t + s, rfl⟩) (norm_nonneg _)
  simpa only [Pi.zero_apply, hP0, sub_zero] using hQ0

/-- Under an exponential dichotomy with commuting `P`, any globally bounded solution of
`x' = A x + g` equals `A.greenIntegral P g`. -/
theorem eq_greenIntegral_of_isLinearSol_of_bdd [CompleteSpace E] {g x : ℝ → E} (hAP : Commute A P)
    (hg : Continuous g) (hg_bdd : Bornology.IsBounded (range g))
    (hx : IsLinearSol A g x) (hx_bdd : Bornology.IsBounded (range x)) :
    x = A.greenIntegral P g := by
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hx_bdd
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_greenIntegral hs hu hα hg_bdd)
  refine sub_eq_zero.1 (eq_zero_of_isLinearSol_zero_of_bdd hs hu hα hAP
    ((isLinearSol_greenIntegral hs hu hα hg hg_bdd).sub_hom hx)
    (isBounded_iff_forall_norm_le.2 ⟨M₁ + M₂, by
      rintro _ ⟨t, rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add (hM₁ _ ⟨t, rfl⟩) (hM₂ _ ⟨t, rfl⟩))⟩))

/-- **Unique bounded solution under an exponential dichotomy.** -/
theorem existsUnique_bdd_isLinearSol_of_dichotomy [CompleteSpace E] {g : ℝ → E} (hAP : Commute A P)
    (hg : Continuous g) (hg_bdd : Bornology.IsBounded (range g)) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Bornology.IsBounded (range x) :=
  ⟨A.greenIntegral P g,
    ⟨isLinearSol_greenIntegral hs hu hα hg hg_bdd, isBounded_range_greenIntegral hs hu hα hg_bdd⟩,
    fun _ hx ↦ eq_greenIntegral_of_isLinearSol_of_bdd hs hu hα hAP hg hg_bdd hx.1 hx.2⟩

/-- Under an exponential dichotomy on a Banach space, the Green integral preserves Bohr
almost-periodicity. -/
theorem isBohrAlmostPeriodic_greenIntegral [CompleteSpace E] {g : ℝ → E}
    (hg : IsBohrAlmostPeriodic g) : IsBohrAlmostPeriodic (A.greenIntegral P g) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hg.isBounded_range
  have hgM (s : ℝ) : ‖g s‖ ≤ M := hM (g s) ⟨s, rfl⟩
  refine ⟨A.continuous_greenIntegral hs hu hα hg.1 hgM, fun ε hε ↦ ?_⟩
  let C : ℝ := 2 * (K : ℝ) / (α : ℝ); have hC : 0 ≤ C := by positivity
  obtain ⟨L, hL, hrel⟩ := hg.2 (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨L, hL, fun a ↦ ?_⟩; obtain ⟨τ, hτ, hdist⟩ := hrel a
  refine ⟨τ, hτ, fun t ↦ ?_⟩
  have hcont : Continuous fun s ↦ g (s + τ) := hg.1.comp (continuous_id.add continuous_const)
  rw [← greenIntegral_comp_add_right,
    ← A.greenIntegral_sub hs hu hα hcont (fun s ↦ hgM (s + τ)) hg.1 hgM t]
  exact (norm_greenIntegral_le hs hu hα hdist t).trans
    (by change C * (ε / (C + 1)) ≤ ε; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith)

/-- Under an exponential dichotomy on a Banach space, the Green integral preserves
quasi-periodicity. -/
theorem isQuasiPeriodic_greenIntegral [CompleteSpace E] {g : ℝ → E}
    (hg : IsQuasiPeriodic g) : IsQuasiPeriodic (A.greenIntegral P g) := by
  obtain ⟨k, ω, F, hF_cont, hF_per, hg_eq⟩ := hg
  have hF_uc := Metric.uniformContinuous_iff.1 (uniformContinuous_of_periodic_pi hF_cont hF_per)
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic_pi hF_cont hF_per
  let G : (Fin k → ℝ) → E := fun y ↦ A.greenIntegral P (fun s ↦ F (fun i ↦ y i + ω i * s)) 0
  have hG_cont : Continuous G := Metric.continuous_iff.2 fun y ε hε ↦ by
    let C : ℝ := 2 * (K : ℝ) / (α : ℝ); have hC : 0 ≤ C := by positivity
    obtain ⟨δ, hδ, hδF⟩ := hF_uc (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun z hzy ↦ ?_⟩
    have hcont (w : Fin k → ℝ) : Continuous fun s : ℝ ↦ F (fun i ↦ w i + ω i * s) :=
      hF_cont.comp (continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul continuous_id))
    rw [dist_eq_norm, show G z - G y =
      A.greenIntegral P (fun s ↦ F (fun i ↦ z i + ω i * s) - F (fun i ↦ y i + ω i * s)) 0 from
      (A.greenIntegral_sub hs hu hα (hcont z) (fun _ ↦ hM _) (hcont y) (fun _ ↦ hM _) 0).symm]
    refine (norm_greenIntegral_le hs hu hα (M := ε / (C + 1)) (fun s ↦ ?_) 0).trans_lt
      (by change C * (ε / (C + 1)) < ε; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith)
    rw [← dist_eq_norm]; exact (hδF (by rwa [dist_pi_add_right z y (fun i ↦ ω i * s)])).le
  have hG_per : ∀ (y : Fin k → ℝ) (i : Fin k), G (y + Pi.single i 1) = G y := fun y i ↦ by
    dsimp only [G]; congr 1; funext s
    rw [show (fun j ↦ (y + Pi.single i (1 : ℝ) : Fin k → ℝ) j + ω j * s) =
      (fun j ↦ y j + ω j * s) + Pi.single i 1 by ext j; simp only [Pi.add_apply]; ring, hF_per]
  refine ⟨k, ω, G, hG_cont, hG_per, fun t ↦ ?_⟩
  rw [show A.greenIntegral P g t = A.greenIntegral P (fun s ↦ g (s + t)) 0 by
    simpa only [zero_add] using (greenIntegral_comp_add_right A P g 0 t).symm]
  dsimp only [G]; congr 1; funext s; rw [hg_eq (s + t)]; congr 1; ext i; ring

end Dichotomy

section HyperbolicUniqueness

variable [FiniteDimensional ℝ E]

/-- **Unique bounded solution for spectrally hyperbolic linear systems.** -/
theorem existsUnique_bdd_isLinearSol_of_isSpectrallyHyperbolic {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {g : ℝ → E} (hg : Continuous g)
    (hg_bdd : Bornology.IsBounded (range g)) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Bornology.IsBounded (range x) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨_, _, hAP, _, _, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact existsUnique_bdd_isLinearSol_of_dichotomy hs hu hα hAP hg hg_bdd

private lemma existsUnique_bdd_of_isSpectrallyHyperbolic_prop {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {g : ℝ → E} {Q : (ℝ → E) → Prop} (hg : Continuous g)
    (hg_bdd : Bornology.IsBounded (range g))
    (hQ : ∀ (P : E →L[ℝ] E) (K α : ℝ≥0),
      (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) →
      (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) →
      0 < α → Q (A.greenIntegral P g)) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Bornology.IsBounded (range x) ∧ Q x := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, K, α, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact ⟨A.greenIntegral P g,
    ⟨isLinearSol_greenIntegral hs hu hα hg hg_bdd,
      isBounded_range_greenIntegral hs hu hα hg_bdd, hQ P K α hs hu hα⟩,
    fun _ hx ↦ eq_greenIntegral_of_isLinearSol_of_bdd hs hu hα hAP hg hg_bdd hx.1 hx.2.1⟩

/-- For spectrally hyperbolic `A` and continuous bounded `T`-periodic `g`, the unique bounded
solution is `T`-periodic. -/
theorem existsUnique_bdd_isLinearSol_periodic_of_isSpectrallyHyperbolic {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {g : ℝ → E} {T : ℝ} (hg : Continuous g)
    (hg_bdd : Bornology.IsBounded (range g)) (hg_per : Function.Periodic g T) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Bornology.IsBounded (range x) ∧ Function.Periodic x T :=
  existsUnique_bdd_of_isSpectrallyHyperbolic_prop hA hg hg_bdd fun P _ _ _ _ _ ↦
    periodic_greenIntegral A P hg_per

/-- For spectrally hyperbolic `A` and Bohr almost-periodic `g`, the unique bounded solution is Bohr
almost-periodic. -/
theorem existsUnique_bdd_isLinearSol_isBohrAlmostPeriodic_of_isSpectrallyHyperbolic {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {g : ℝ → E} (hg : IsBohrAlmostPeriodic g) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Bornology.IsBounded (range x) ∧ IsBohrAlmostPeriodic x := by
  have := FiniteDimensional.completeSpace ℝ E
  exact existsUnique_bdd_of_isSpectrallyHyperbolic_prop hA hg.1 hg.isBounded_range
    fun _ _ _ hs hu hα ↦ isBohrAlmostPeriodic_greenIntegral hs hu hα hg

/-- For spectrally hyperbolic `A` and quasi-periodic `g`, the unique bounded solution is
quasi-periodic. -/
theorem existsUnique_bdd_isLinearSol_isQuasiPeriodic_of_isSpectrallyHyperbolic {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {g : ℝ → E} (hg : IsQuasiPeriodic g) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Bornology.IsBounded (range x) ∧ IsQuasiPeriodic x := by
  have := FiniteDimensional.completeSpace ℝ E
  exact existsUnique_bdd_of_isSpectrallyHyperbolic_prop hA hg.continuous hg.isBounded_range
    fun _ _ _ hs hu hα ↦ isQuasiPeriodic_greenIntegral hs hu hα hg

end HyperbolicUniqueness

end GreenIntegralTheory

/-! ### Uniform Asymptotic Stability and Instability -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniform asymptotic stability of Hurwitz-stable linear ODEs.** -/
theorem isUniformlyAsymptoticallyStable_of_isHurwitzStable [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) {g x : ℝ → E} (hx : IsLinearSol A g x) :
    IsUniformlyAsymptoticallyStable A g x := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_exp_decay
  have hdiff (t₀ t : ℝ) (y : ℝ → E) (hy : IsLinearSol A g y) (hle : t₀ ≤ t) :
      ‖y t - x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀ - x t₀‖ := by
    rw [show y t - x t = exp ((t - t₀) • A) (y t₀ - x t₀) from
      eq_exp_smul_of_isLinearSol_zero (hx.sub_hom hy) t t₀]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hdecay (t - t₀) (sub_nonneg.2 hle)) (norm_nonneg _))
  refine ⟨⟨hx, fun ε hε ↦ ⟨ε / K, div_pos hε hK, fun t₀ y hy hlt t ht ↦ ?_⟩⟩, 1, one_pos,
    fun ε hε ↦ ⟨max 0 (Real.log (K / ε) / α), le_max_left _ _, fun t₀ y hy hlt t ht ↦ ?_⟩⟩
  · have hexp_le : Real.exp (-α * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc ‖y t - x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀ - x t₀‖ := hdiff t₀ t y hy ht
      _ ≤ K * 1 * ‖y t₀ - x t₀‖ := by gcongr
      _ < ε := by rw [mul_one]; exact (lt_div_iff₀' hK).1 hlt
  · have ht₀ : t₀ ≤ t := by linarith [le_max_left (0 : ℝ) (Real.log (K / ε) / α)]
    have hlog : Real.log (K / ε) ≤ α * (t - t₀) := by
      linarith [(div_le_iff₀ hα).1 (show Real.log (K / ε) / α ≤ t - t₀ by
        linarith [le_max_right (0 : ℝ) (Real.log (K / ε) / α)])]
    have hexp_le : Real.exp (-α * (t - t₀)) ≤ ε / K :=
      (Real.exp_le_exp.2 (show -α * (t - t₀) ≤ -Real.log (K / ε) by linarith)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (div_pos hK hε), inv_div])
    calc ‖y t - x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀ - x t₀‖ := hdiff t₀ t y hy ht₀
      _ < K * Real.exp (-α * (t - t₀)) * 1 := (mul_lt_mul_iff_right₀ (by positivity)).2 hlt
      _ ≤ ε := by rw [mul_one]; exact (le_div_iff₀' hK).1 hexp_le

/-- Every global solution of a Hurwitz-stable linear ODE is uniformly stable. -/
theorem isUniformlyStable_of_isHurwitzStable [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) {g x : ℝ → E} (hx : IsLinearSol A g x) :
    IsUniformlyStable A g x :=
  (isUniformlyAsymptoticallyStable_of_isHurwitzStable hA hx).1

/-- **Quantitative Lyapunov instability at every initial time.** A strictly positive real
eigenvalue forces arbitrarily close perturbations to reach distance `≥ 1` in forward time. -/
theorem not_lyapunov_stable_at_of_exists_pos_eigenvalue {A : E →L[ℝ] E} {g x : ℝ → E}
    (hx : IsLinearSol A g x) (heig : ∃ (lam : ℝ) (v : E), 0 < lam ∧ v ≠ 0 ∧ A v = lam • v)
    (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ → E, IsLinearSol A g y ∧ ‖y t₀ - x t₀‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t - x t‖ := by
  obtain ⟨lam, v, hlam, hv, hAv⟩ := heig
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let c : ℝ := δ / (2 * ‖v‖); have hc : 0 < c := by positivity
  let h : ℝ → E := fun s ↦ (c * Real.exp (lam * (s - t₀))) • v
  have hh : IsLinearSol A 0 h := fun s ↦ by
    refine ((((Real.hasDerivAt_exp (lam * (s - t₀))).comp s
      (((hasDerivAt_id s).sub_const t₀).const_mul lam)).const_mul c).smul_const v).congr_deriv ?_
    simp only [h, Pi.zero_apply, add_zero, map_smul, hAv, smul_smul]; congr 1; ring
  set t : ℝ := t₀ + max 0 (Real.log (2 / δ) / lam)
  refine ⟨x + h, hx.add_hom hh, ?_, t,
    by linarith [le_max_left (0 : ℝ) (Real.log (2 / δ) / lam)], ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left, h, sub_self, mul_zero, Real.exp_zero, mul_one,
      norm_smul, Real.norm_of_nonneg hc.le]
    linarith [show c * ‖v‖ = δ / 2 by dsimp only [c]; field_simp]
  · simp only [Pi.add_apply, add_sub_cancel_left, h, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)]
    have hexp : 2 / δ ≤ Real.exp (lam * (t - t₀)) := (Real.exp_log (by positivity)).symm.trans_le
      (Real.exp_le_exp.2 (by linarith [(div_le_iff₀ hlam).1 (show Real.log (2 / δ) / lam ≤ t - t₀ by
        linarith [le_max_right (0 : ℝ) (Real.log (2 / δ) / lam)])]))
    rw [show c * Real.exp (lam * (t - t₀)) * ‖v‖ = (δ / 2) * Real.exp (lam * (t - t₀)) by
      dsimp only [c]; field_simp]
    linarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ δ / 2),
      show (δ / 2) * (2 / δ) = 1 by field_simp]

/-- If `A : E →L[ℝ] E` has a strictly positive real eigenvalue, no curve `x` is a uniformly stable
solution of `x' = A x + g`. -/
theorem not_isUniformlyStable_of_exists_pos_eigenvalue {A : E →L[ℝ] E}
    (heig : ∃ (lam : ℝ) (v : E), 0 < lam ∧ v ≠ 0 ∧ A v = lam • v) (g x : ℝ → E) :
    ¬ IsUniformlyStable A g x := fun hstab ↦ by
  obtain ⟨δ, hδ, hstab'⟩ := hstab.2 1 one_pos
  obtain ⟨y, hy, hy0, t, ht, hge⟩ :=
    not_lyapunov_stable_at_of_exists_pos_eigenvalue hstab.1 heig 0 hδ
  linarith [hstab' 0 y hy hy0 t ht]

end Stability

end ODE
