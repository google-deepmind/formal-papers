/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Defs.Sequences
public import PaperLib.Analysis.Sobolev.Duality.Basic

import PaperLib.Analysis.Sobolev.WkpReflexive
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.Sets.Opens

/-!
# Vector-Valued First-Order Sobolev Spaces, Reflexivity, Poincaré, and Local Regularity

This module constructs vector-valued first-order Sobolev spaces `W^{1,p}(Ω; ℝ^N)`,
`W^{1,p}_0(Ω; ℝ^N)`, and `W^{1,p}_{loc}(Ω; ℝ^N)` on an open subset `Ω ⊆ E` of a real inner
product space `E` equipped with an additive Haar measure `μ` (with `[FiniteDimensional ℝ E]` and
`[BorelSpace E]` for zero-boundary, reflexivity, Poincaré, and local uniqueness results), directly
on top of `TauCeti.W1p`, `TauCeti.w1p0Submodule`, and `TauCeti.HasWeakFDerivOn`. All results are
proved under standard Lean axioms.

To match the standard Euclidean and Frobenius norms in the calculus of variations, `W1pVec` is
defined as the `ℓ²` finite product `PiLp 2 (fun _ : Fin N ↦ W1p mu Omega p)`, while its value and
gradient projections land in `Lp (EuclideanSpace ℝ (Fin N)) p (mu.restrict Omega)` and
`Lp (PiLp 2 (fun _ : Fin N ↦ E)) p (mu.restrict Omega)`, respectively. When `E = ℝ^n`, the
gradient fiber `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))` carries the exact Euclidean
Frobenius norm `(∑ α, ∑ i, |z α i|²)¹⁄²`.

## Main definitions

* `PaperLib.W1pVec`, `PaperLib.w1p0VecSubmodule`, `PaperLib.W1p0Vec`: vector-valued Sobolev spaces
  `W^{1,p}(Ω; ℝ^N)` and zero-boundary closed submodules `W^{1,p}_0(Ω; ℝ^N)`.
* `PaperLib.W1pVec.valueL`, `PaperLib.W1pVec.value`, `PaperLib.W1pVec.gradientL`,
  `PaperLib.W1pVec.gradient`: continuous linear value and weak-gradient projections into `Lp` spaces
  with Euclidean and Frobenius fibers.
* `PaperLib.MemLpLocOn`, `PaperLib.HasWeakGradOn`, `PaperLib.MemW1pLoc`: local `L^p` membership,
  weak gradients on open sets, and local vector-valued Sobolev spaces `W^{1,p}_{loc}(Ω, μ; ℝ^N)`.

## Main results

* `PaperLib.mem_w1p0VecSubmodule_iff`, `PaperLib.W1pVec.ext`, `PaperLib.W1pVec.ext_value`,
  `PaperLib.W1pVec.norm_value_coord_le`, `PaperLib.W1pVec.norm_gradient_coord_le`,
  `PaperLib.W1pVec.norm_sq_eq_norm_value_sq_add_norm_gradient_sq`: zero-boundary membership,
  extensionality, component bounds, and the `p = 2` Hilbert energy identity.
* `PaperLib.W1pVec.surjective_inclusionInDoubleDual`,
  `PaperLib.W1p0Vec.surjective_inclusionInDoubleDual`,
  `PaperLib.W1pVec.isCompact_closure_toWeakSpace`,
  `PaperLib.W1pVec.exists_subseq_tendsto_toWeakSpace`,
  `PaperLib.W1p0Vec.isCompact_closure_toWeakSpace`,
  `PaperLib.W1p0Vec.exists_subseq_tendsto_toWeakSpace`,
  `PaperLib.W1pVec.isWeakSeqClosed_add_w1p0VecSubmodule`,
  `PaperLib.W1pVec.mem_add_w1p0VecSubmodule_of_tendsto_toWeakSpace`,
  `PaperLib.W1pVec.tendsto_toWeakSpace_gradient`, `PaperLib.W1pVec.tendsto_toWeakSpace_value`:
  Milman–Pettis reflexivity, weak sequential compactness for `1 < p < ∞`, Mazur weak sequential
  closedness of affine Dirichlet classes, and weak continuity of values and weak gradients.
* `PaperLib.W1pVec.norm_value_coord_le_mul_norm_gradient_of_subset_ball`,
  `PaperLib.W1pVec.norm_le_mul_norm_gradient_of_subset_ball`,
  `PaperLib.W1pVec.eq_zero_of_gradient_eq_zero_of_subset_ball`,
  `PaperLib.W1pVec.exists_poincare_const_of_isBounded`,
  `PaperLib.W1pVec.eq_zero_of_gradient_eq_zero_of_isBounded`: vector-valued Poincaré
  inequalities and zero-gradient uniqueness on `w1p0VecSubmodule` over balls and bounded open
  domains (`n > 0`).
* `PaperLib.HasWeakGradOn.ae_eq`, `PaperLib.MemLpLocOn.memLp_of_isCompact_closure`,
  `PaperLib.MemLpLocOn.locallyIntegrableOn`, `PaperLib.memW1pLoc_of_contDiffOn`,
  `PaperLib.W1pVec.memW1pLoc`, `PaperLib.HasWeakGradOn.exists_w1pVec_of_isCompact_closure`,
  `PaperLib.MemW1pLoc.exists_w1pVec_of_isCompact_closure`, `PaperLib.memW1pLoc_iff_forall_w1pVec`:
  a.e. uniqueness of weak gradients, local integrability, `C¹` and `W^{1,p}` embeddings, and
  restriction/gluing characterization of `W^{1,p}_{loc}` on relatively compact subdomains.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010 (DOI: `10.1007/978-0-387-70914-7`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010 (DOI: `10.1090/gsm/019`).
* V. Maz'ya, *Sobolev Spaces*, 2nd ed., Springer, 2011 (DOI: `10.1007/978-3-642-15564-2`).
* W. P. Ziemer, *Weakly Differentiable Functions*, Springer, 1989
  (DOI: `10.1007/978-1-4612-1015-3`).
* Menita Carozza, Filomena De Filippis, Raffaella Giova, Francesco Leonetti, *Energy
  approximation for some double phase functionals*, arXiv:2501.06499 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

open TauCeti
open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Private `PiLp 2` helpers -/

section Helpers

private def piLpSingleL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) (α : Fin N) : F →L[ℝ] PiLp 2 (fun _ : Fin N ↦ F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ F) α)

private lemma ae_eval_sum_piLpSingle {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {N : ℕ} (g : Fin N → Lp F p ν) :
    ∀ᵐ x ∂ν, ∀ β : Fin N,
      (∑ α : Fin N, ((piLpSingleL N α).compLpL p ν (g α))) x β = g β x := by
  have hcoord : ∀ α : Fin N,
      ((piLpSingleL N α).compLpL p ν (g α)) =ᵐ[ν] fun x ↦ PiLp.single 2 α (g α x) := fun α ↦ by
    filter_upwards [(piLpSingleL N α).coeFn_compLpL (g α)] with x hx; rw [hx]; rfl
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun α : Fin N ↦ (piLpSingleL N α).compLpL p ν (g α)),
    ae_all_iff.mpr hcoord] with x hsum hcoords β
  rw [hsum]
  have hsingle : ∀ s : Finset (Fin N),
      (∑ α ∈ s, (piLpSingleL N α).compLpL p ν (g α) x) β =
        ∑ α ∈ s, (PiLp.single 2 α (g α x) : PiLp 2 (fun _ : Fin N ↦ F)) β := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha, hcoords a]
  rw [hsingle Finset.univ]
  have hite : ∀ α : Fin N,
      (PiLp.single 2 α (g α x) : PiLp 2 (fun _ : Fin N ↦ F)) β =
        if β = α then g α x else 0 := fun α ↦ by
    by_cases h : β = α
    · subst h; simp
    · simp [h]
  simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma norm_sq_lp_piLp {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {ν : Measure E} {N : ℕ} {G : Lp (PiLp 2 (fun _ : Fin N ↦ F)) 2 ν} {g : Fin N → Lp F 2 ν}
    (h : ∀ᵐ x ∂ν, ∀ α : Fin N, G x α = g α x) : ‖G‖ ^ 2 = ∑ α : Fin N, ‖g α‖ ^ 2 := by
  have hint (α : Fin N) : Integrable (fun x ↦ ‖g α x‖ ^ 2) ν := (Lp.memLp (g α)).norm.integrable_sq
  rw [← Lp.integral_norm_sq_eq_norm_sq G]
  simp_rw [← Lp.integral_norm_sq_eq_norm_sq (g _)]
  rw [← integral_finsetSum Finset.univ (fun α _ ↦ hint α)]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  dsimp only
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hx α]

end Helpers

/-! ### Vector-valued Sobolev spaces `W1pVec` and `w1p0VecSubmodule` -/

section SpaceDefs

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section GeneralOpen

variable [OpensMeasurableSpace E]

/-- First-order vector-valued Sobolev space `W^{1,p}(Ω; ℝ^N)`, realized as the `ℓ²` finite product
`PiLp 2 (fun _ : Fin N ↦ W1p mu Omega p)` so that its Hilbert/Banach norm is the Euclidean
sum-of-squares norm across vector components. -/
abbrev W1pVec (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ W1p mu Omega p)

variable {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {N : ℕ}

/-- Continuous linear value projection `W^{1,p}(Ω; ℝ^N) →L[ℝ] L^p(Ω, μ; ℝ^N)`. -/
def W1pVec.valueL :
    W1pVec mu Omega p N →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) p (mu.restrict Omega) :=
  ∑ α : Fin N,
    ((((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) α)).compLpL p
        (mu.restrict Omega)).comp W1p.value).comp
      (PiLp.proj 2 (fun _ : Fin N ↦ W1p mu Omega p) α)

/-- Explicit finite-sum formula for `W1pVec.valueL`. -/
theorem W1pVec.valueL_def :
    W1pVec.valueL (mu := mu) (Omega := Omega) (p := p) (N := N) =
      ∑ α : Fin N,
        ((((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) α)).compLpL p
            (mu.restrict Omega)).comp W1p.value).comp
          (PiLp.proj 2 (fun _ : Fin N ↦ W1p mu Omega p) α) := by rfl

/-- The `L^p(Ω, μ; ℝ^N)` value component of a vector-valued Sobolev function. -/
def W1pVec.value (u : W1pVec mu Omega p N) :
    Lp (EuclideanSpace ℝ (Fin N)) p (mu.restrict Omega) := W1pVec.valueL u

/-- Definitional equation for `W1pVec.value`. -/
theorem W1pVec.value_def (u : W1pVec mu Omega p N) : W1pVec.value u = W1pVec.valueL u := by rfl

@[simp] theorem W1pVec.valueL_apply (u : W1pVec mu Omega p N) :
    W1pVec.valueL u = W1pVec.value u := by rfl

/-- Continuous linear weak-gradient projection
`W^{1,p}(Ω; ℝ^N) →L[ℝ] L^p(Ω, μ; ℓ²(Fin N, E))`, landing in the Euclidean/Frobenius fiber
`PiLp 2 (fun _ : Fin N ↦ E)`. -/
def W1pVec.gradientL :
    W1pVec mu Omega p N →L[ℝ] Lp (PiLp 2 (fun _ : Fin N ↦ E)) p (mu.restrict Omega) :=
  ∑ α : Fin N,
    ((((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) α)).compLpL p
        (mu.restrict Omega)).comp W1p.gradient).comp
      (PiLp.proj 2 (fun _ : Fin N ↦ W1p mu Omega p) α)

/-- Explicit finite-sum formula for `W1pVec.gradientL`. -/
theorem W1pVec.gradientL_def :
    W1pVec.gradientL (E := E) (mu := mu) (Omega := Omega) (p := p) (N := N) =
      ∑ α : Fin N,
        ((((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) α)).compLpL p
            (mu.restrict Omega)).comp W1p.gradient).comp
          (PiLp.proj 2 (fun _ : Fin N ↦ W1p mu Omega p) α) := by rfl

/-- The `L^p(Ω, μ; ℓ²(Fin N, E))` weak-gradient component of a vector-valued Sobolev function. -/
def W1pVec.gradient (u : W1pVec mu Omega p N) :
    Lp (PiLp 2 (fun _ : Fin N ↦ E)) p (mu.restrict Omega) := W1pVec.gradientL (E := E) u

/-- Definitional equation for `W1pVec.gradient`. -/
theorem W1pVec.gradient_def (u : W1pVec mu Omega p N) :
    W1pVec.gradient u = W1pVec.gradientL (E := E) u := by rfl

@[simp] theorem W1pVec.gradientL_apply (u : W1pVec mu Omega p N) :
    W1pVec.gradientL (E := E) u = W1pVec.gradient u := by rfl

theorem W1pVec.value_apply_ae (u : W1pVec mu Omega p N) :
    ∀ᵐ x ∂mu.restrict Omega, ∀ α : Fin N, W1pVec.value u x α = W1p.value (u α) x := by
  simpa [W1pVec.value, W1pVec.valueL, piLpSingleL] using
    ae_eval_sum_piLpSingle (fun α : Fin N ↦ W1p.value (u α))

theorem W1pVec.gradient_apply_ae (u : W1pVec mu Omega p N) :
    ∀ᵐ x ∂mu.restrict Omega, ∀ α : Fin N, W1pVec.gradient u x α = W1p.gradient (u α) x := by
  simpa [W1pVec.gradient, W1pVec.gradientL, piLpSingleL] using
    ae_eval_sum_piLpSingle (fun α : Fin N ↦ W1p.gradient (u α))

@[simp] theorem W1pVec.value_add (u v : W1pVec mu Omega p N) :
    W1pVec.value (u + v) = W1pVec.value u + W1pVec.value v := map_add W1pVec.valueL u v

@[simp] theorem W1pVec.value_sub (u v : W1pVec mu Omega p N) :
    W1pVec.value (u - v) = W1pVec.value u - W1pVec.value v := map_sub W1pVec.valueL u v

@[simp] theorem W1pVec.value_neg (u : W1pVec mu Omega p N) :
    W1pVec.value (-u) = -W1pVec.value u := map_neg W1pVec.valueL u

@[simp] theorem W1pVec.value_smul (c : ℝ) (u : W1pVec mu Omega p N) :
    W1pVec.value (c • u) = c • W1pVec.value u := map_smul W1pVec.valueL c u

@[simp] theorem W1pVec.value_zero :
    W1pVec.value (0 : W1pVec mu Omega p N) = 0 := map_zero W1pVec.valueL

@[simp] theorem W1pVec.gradient_add (u v : W1pVec mu Omega p N) :
    W1pVec.gradient (u + v) = W1pVec.gradient u + W1pVec.gradient v :=
  map_add (W1pVec.gradientL (E := E)) u v

@[simp] theorem W1pVec.gradient_sub (u v : W1pVec mu Omega p N) :
    W1pVec.gradient (u - v) = W1pVec.gradient u - W1pVec.gradient v :=
  map_sub (W1pVec.gradientL (E := E)) u v

@[simp] theorem W1pVec.gradient_neg (u : W1pVec mu Omega p N) :
    W1pVec.gradient (-u) = -W1pVec.gradient u := map_neg (W1pVec.gradientL (E := E)) u

@[simp] theorem W1pVec.gradient_smul (c : ℝ) (u : W1pVec mu Omega p N) :
    W1pVec.gradient (c • u) = c • W1pVec.gradient u :=
  map_smul (W1pVec.gradientL (E := E)) c u

@[simp] theorem W1pVec.gradient_zero :
    W1pVec.gradient (0 : W1pVec mu Omega p N) = 0 := map_zero (W1pVec.gradientL (E := E))

/-- Two elements of `W1pVec` are equal when their `L^p` value and weak-gradient components agree.
-/
theorem W1pVec.ext {u v : W1pVec mu Omega p N} (hvalue : W1pVec.value u = W1pVec.value v)
    (hgradient : W1pVec.gradient u = W1pVec.gradient v) : u = v := by
  have hv_ae : W1pVec.value u =ᵐ[mu.restrict Omega] W1pVec.value v := Lp.ext_iff.mp hvalue
  have hg_ae : W1pVec.gradient u =ᵐ[mu.restrict Omega] W1pVec.gradient v := Lp.ext_iff.mp hgradient
  refine PiLp.ext fun α ↦ W1p.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [hv_ae, W1pVec.value_apply_ae u, W1pVec.value_apply_ae v] with x hx hu hv
    rw [← hu α, ← hv α, hx]
  · filter_upwards [hg_ae, W1pVec.gradient_apply_ae u, W1pVec.gradient_apply_ae v] with x hx hu hv
    rw [← hu α, ← hv α, hx]

/-- Each scalar component value norm is bounded by the `L^p(Ω; ℝ^N)` norm of `W1pVec.value u`. -/
theorem W1pVec.norm_value_coord_le (u : W1pVec mu Omega p N) (α : Fin N) :
    ‖W1p.value (u α)‖ ≤ ‖W1pVec.value u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [W1pVec.value_apply_ae u] with x hx
  rw [← hx α]; exact PiLp.norm_apply_le (W1pVec.value u x) α

/-- Each scalar component weak-gradient norm is bounded by the `L^p` Frobenius norm of
`W1pVec.gradient u`. -/
theorem W1pVec.norm_gradient_coord_le (u : W1pVec mu Omega p N) (α : Fin N) :
    ‖W1p.gradient (u α)‖ ≤ ‖W1pVec.gradient u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [W1pVec.gradient_apply_ae u] with x hx
  rw [← hx α]; exact PiLp.norm_apply_le (W1pVec.gradient u x) α

/-- At exponent `p = 2`, the squared `L²` norm of `W1pVec.value u` is the sum of squared component
value norms. -/
theorem W1pVec.norm_value_sq_eq (u : W1pVec mu Omega 2 N) :
    ‖W1pVec.value u‖ ^ 2 = ∑ α : Fin N, ‖W1p.value (u α)‖ ^ 2 :=
  norm_sq_lp_piLp (W1pVec.value_apply_ae u)

/-- At exponent `p = 2`, the squared `L²` Frobenius norm of `W1pVec.gradient u` is the sum of
squared component gradient norms. -/
theorem W1pVec.norm_gradient_sq_eq (u : W1pVec mu Omega 2 N) :
    ‖W1pVec.gradient u‖ ^ 2 = ∑ α : Fin N, ‖W1p.gradient (u α)‖ ^ 2 :=
  norm_sq_lp_piLp (W1pVec.gradient_apply_ae u)

/-- At exponent `p = 2`, `‖u‖² = ‖W1pVec.value u‖² + ‖W1pVec.gradient u‖²`. -/
theorem W1pVec.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : W1pVec mu Omega 2 N) :
    ‖u‖ ^ 2 = ‖W1pVec.value u‖ ^ 2 + ‖W1pVec.gradient u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, W1pVec.norm_value_sq_eq, W1pVec.norm_gradient_sq_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u α)

/-- Weak convergence in `W^{1,p}(Ω; ℝ^N)` implies weak convergence of the weak gradients in
`L^p(Ω, μ; ℓ²(Fin N, E))`. -/
theorem W1pVec.tendsto_toWeakSpace_gradient {ι : Type*} {l : Filter ι}
    {v : ι → W1pVec mu Omega p N} {u : W1pVec mu Omega p N}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ (W1pVec mu Omega p N) (v k)) l
      (𝓝 (toWeakSpace ℝ (W1pVec mu Omega p N) u))) :
    Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (PiLp 2 (fun _ : Fin N ↦ E)) p (mu.restrict Omega)) (W1pVec.gradient (v k))) l
      (𝓝 (toWeakSpace ℝ
        (Lp (PiLp 2 (fun _ : Fin N ↦ E)) p (mu.restrict Omega)) (W1pVec.gradient u))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hv ⊢
  intro ℓ
  simpa only [← W1pVec.gradientL_apply, ContinuousLinearMap.comp_apply] using
    hv (ℓ.comp (W1pVec.gradientL (E := E)))

/-- Weak convergence in `W^{1,p}(Ω; ℝ^N)` implies weak convergence of the `L^p(Ω, μ; ℝ^N)` values.
-/
theorem W1pVec.tendsto_toWeakSpace_value {ι : Type*} {l : Filter ι}
    {v : ι → W1pVec mu Omega p N} {u : W1pVec mu Omega p N}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ (W1pVec mu Omega p N) (v k)) l
      (𝓝 (toWeakSpace ℝ (W1pVec mu Omega p N) u))) :
    Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (EuclideanSpace ℝ (Fin N)) p (mu.restrict Omega)) (W1pVec.value (v k))) l
      (𝓝 (toWeakSpace ℝ
        (Lp (EuclideanSpace ℝ (Fin N)) p (mu.restrict Omega)) (W1pVec.value u))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hv ⊢
  intro ℓ
  simpa only [← W1pVec.valueL_apply, ContinuousLinearMap.comp_apply] using
    hv (ℓ.comp W1pVec.valueL)

end GeneralOpen

section ZeroBoundaryDef

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The zero-boundary vector Sobolev space `W^{1,p}_0(Ω; ℝ^N)` as a closed submodule of
`W1pVec mu Omega p N`, consisting of vector fields whose components all lie in `w1p0Submodule`. -/
def w1p0VecSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (N : ℕ) : ClosedSubmodule ℝ (W1pVec mu Omega p N) :=
  ⨅ α : Fin N, (w1p0Submodule mu Omega p).comap (PiLp.proj 2 (fun _ : Fin N ↦ W1p mu Omega p) α)

/-- Definitional formula for `w1p0VecSubmodule`. -/
theorem w1p0VecSubmodule_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    w1p0VecSubmodule mu Omega p N =
      ⨅ α : Fin N, (w1p0Submodule mu Omega p).comap
        (PiLp.proj 2 (fun _ : Fin N ↦ W1p mu Omega p) α) := by rfl

/-- The zero-boundary vector Sobolev space `W^{1,p}_0(Ω; ℝ^N)`. -/
abbrev W1p0Vec (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (N : ℕ) := (w1p0VecSubmodule mu Omega p N).toSubmodule

end ZeroBoundaryDef

section ZeroBoundaryAPI

variable [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}

/-- Shortcut normed-group instance for `W1p0Vec`. -/
instance instNormedAddCommGroupW1p0Vec : NormedAddCommGroup (W1p0Vec mu Omega p N) := inferInstance

/-- Shortcut real normed-space instance for `W1p0Vec`. -/
instance instNormedSpaceW1p0Vec : NormedSpace ℝ (W1p0Vec mu Omega p N) := inferInstance

/-- `W^{1,p}_0(Ω; ℝ^N)` is complete as a closed submodule of `W^{1,p}(Ω; ℝ^N)`. -/
instance instCompleteSpaceW1p0Vec : CompleteSpace (W1p0Vec mu Omega p N) :=
  (w1p0VecSubmodule mu Omega p N).isClosed.completeSpace_coe

@[grind =] theorem mem_w1p0VecSubmodule_iff {u : W1pVec mu Omega p N} :
    u ∈ w1p0VecSubmodule mu Omega p N ↔ ∀ α : Fin N, u α ∈ w1p0Submodule mu Omega p := by
  simp only [w1p0VecSubmodule, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap, PiLp.proj_apply]

/-- Two elements of `W1pVec` are equal when their `L^p(Ω; ℝ^N)` values are equal, since weak
gradients are uniquely determined almost everywhere by the values. -/
theorem W1pVec.ext_value {u v : W1pVec mu Omega p N}
    (hvalue : W1pVec.value u = W1pVec.value v) : u = v := by
  have hv_ae : W1pVec.value u =ᵐ[mu.restrict Omega] W1pVec.value v := Lp.ext_iff.mp hvalue
  refine PiLp.ext fun α ↦ W1p.ext_value (Lp.ext ?_)
  filter_upwards [hv_ae, W1pVec.value_apply_ae u, W1pVec.value_apply_ae v] with x hx hu hv
  rw [← hu α, ← hv α, hx]

end ZeroBoundaryAPI

end SpaceDefs

/-! ### Reflexivity, weak sequential compactness, and weak closedness -/

section ReflexivityAndWeak

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}

/-- Milman–Pettis reflexivity of `W^{1,p}(Ω; ℝ^N)` for `1 < p < ∞`: the canonical evaluation map
into the continuous bidual is surjective. -/
theorem W1pVec.surjective_inclusionInDoubleDual (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1pVec mu Omega p N)) := by
  have h1 := W1p.surjective_inclusionInDoubleDual (mu := mu) (Omega := Omega) hp hp_top
  have hpi : ∀ k : ℕ, Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Fin k → W1p mu Omega p)) := fun k ↦ by
    induction k with
    | zero =>
      intro Φ; refine ⟨0, ContinuousLinearMap.ext fun f ↦ ?_⟩
      have hf : f = 0 := ContinuousLinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero, zero_apply]
      simp [hf]
    | succ k ih =>
      exact (Fin.consEquivL ℝ (fun _ : Fin (k + 1) ↦
        W1p mu Omega p)).surjective_inclusionInDoubleDual_iff.mp
        (Prod.surjective_inclusionInDoubleDual h1 ih)
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N ↦ W1p mu Omega p)).surjective_inclusionInDoubleDual_iff.mpr (hpi N)

/-- Milman–Pettis reflexivity of `W^{1,p}_0(Ω; ℝ^N)` for `1 < p < ∞`: the canonical evaluation map
into the continuous bidual is surjective. -/
theorem W1p0Vec.surjective_inclusionInDoubleDual (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p0Vec mu Omega p N)) :=
  (w1p0VecSubmodule mu Omega p N).toSubmodule.surjective_inclusionInDoubleDual
    (w1p0VecSubmodule mu Omega p N).isClosed (W1pVec.surjective_inclusionInDoubleDual hp hp_top)

/-- Every norm-bounded subset of `W^{1,p}(Ω; ℝ^N)` (`1 < p < ∞`) has weakly compact closure. -/
theorem W1pVec.isCompact_closure_toWeakSpace (hp : 1 < p) (hp_top : p ≠ ∞)
    {s : Set (W1pVec mu Omega p N)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (W1pVec mu Omega p N) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (W1pVec.surjective_inclusionInDoubleDual hp hp_top) hs

/-- Weak sequential compactness of `W^{1,p}(Ω; ℝ^N)` (`1 < p < ∞`): every norm-bounded sequence
admits a weakly convergent subsequence in `W^{1,p}(Ω; ℝ^N)`. -/
theorem W1pVec.exists_subseq_tendsto_toWeakSpace (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → W1pVec mu Omega p N} (hu : IsBounded (range u)) :
    ∃ x : W1pVec mu Omega p N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec mu Omega p N) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1pVec mu Omega p N) x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := W1pVec mu Omega p N)
    (W1pVec.isCompact_closure_toWeakSpace hp hp_top hu) (fun n ↦ mem_range_self n)

/-- Every norm-bounded subset of `W^{1,p}_0(Ω; ℝ^N)` (`1 < p < ∞`) has weakly compact closure. -/
theorem W1p0Vec.isCompact_closure_toWeakSpace (hp : 1 < p) (hp_top : p ≠ ∞)
    {s : Set (W1p0Vec mu Omega p N)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (W1p0Vec mu Omega p N) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded (𝕜 := ℝ) (E := W1p0Vec mu Omega p N)
    (W1p0Vec.surjective_inclusionInDoubleDual hp hp_top) hs

/-- Weak sequential compactness of `W^{1,p}_0(Ω; ℝ^N)` (`1 < p < ∞`): every norm-bounded sequence
admits a weakly convergent subsequence in `W^{1,p}_0(Ω; ℝ^N)`. -/
theorem W1p0Vec.exists_subseq_tendsto_toWeakSpace (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → W1p0Vec mu Omega p N} (hu : IsBounded (range u)) :
    ∃ x : W1p0Vec mu Omega p N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p0Vec mu Omega p N) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0Vec mu Omega p N) x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := W1p0Vec mu Omega p N)
    (W1p0Vec.isCompact_closure_toWeakSpace hp hp_top hu) (fun n ↦ mem_range_self n)

/-- The affine Dirichlet subspace `{v ∈ W^{1,p}(Ω; ℝ^N) | v - u ∈ W^{1,p}_0(Ω; ℝ^N)}` is
norm-closed. -/
theorem W1pVec.isClosed_add_w1p0VecSubmodule (u : W1pVec mu Omega p N) :
    IsClosed {v : W1pVec mu Omega p N | v - u ∈ w1p0VecSubmodule mu Omega p N} :=
  (w1p0VecSubmodule mu Omega p N).isClosed.preimage (continuous_id.sub continuous_const)

/-- The affine Dirichlet subspace `{v ∈ W^{1,p}(Ω; ℝ^N) | v - u ∈ W^{1,p}_0(Ω; ℝ^N)}` is convex. -/
theorem W1pVec.convex_add_w1p0VecSubmodule (u : W1pVec mu Omega p N) :
    Convex ℝ {v : W1pVec mu Omega p N | v - u ∈ w1p0VecSubmodule mu Omega p N} := by
  intro v₁ hv₁ v₂ hv₂ a b _ _ hab
  have heq : a • v₁ + b • v₂ - u = a • (v₁ - u) + b • (v₂ - u) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [mem_ofPred_eq, heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a hv₁) (Submodule.smul_mem _ b hv₂)

/-- The affine Dirichlet subspace `{v ∈ W^{1,p}(Ω; ℝ^N) | v - u ∈ W^{1,p}_0(Ω; ℝ^N)}` is
sequentially weakly closed by Mazur's lemma. -/
theorem W1pVec.isWeakSeqClosed_add_w1p0VecSubmodule (u : W1pVec mu Omega p N) :
    IsSeqClosed (toWeakSpace ℝ (W1pVec mu Omega p N) ''
      {v : W1pVec mu Omega p N | v - u ∈ w1p0VecSubmodule mu Omega p N}) :=
  TauCeti.isSeqClosed_toWeakSpace_image_iff.2 fun _ _ hv hlim ↦
    (W1pVec.convex_add_w1p0VecSubmodule u).mem_of_tendsto_weak
      (W1pVec.isClosed_add_w1p0VecSubmodule u) hv hlim

/-- A weak sequential limit of functions in `u + W^{1,p}_0(Ω; ℝ^N)` remains in
`u + W^{1,p}_0(Ω; ℝ^N)`. -/
theorem W1pVec.mem_add_w1p0VecSubmodule_of_tendsto_toWeakSpace {u : W1pVec mu Omega p N}
    {v : ℕ → W1pVec mu Omega p N} {w : W1pVec mu Omega p N}
    (hv : ∀ k, v k - u ∈ w1p0VecSubmodule mu Omega p N)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (W1pVec mu Omega p N) (v k)) atTop
      (𝓝 (toWeakSpace ℝ (W1pVec mu Omega p N) w))) :
    w - u ∈ w1p0VecSubmodule mu Omega p N :=
  TauCeti.isSeqClosed_toWeakSpace_image_iff.1
    (W1pVec.isWeakSeqClosed_add_w1p0VecSubmodule u) hv hlim

end ReflexivityAndWeak

/-! ### Vector Poincaré inequality on `w1p0VecSubmodule` -/

section Poincare

variable {n N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Coordinatewise vector Poincaré inequality on a ball**: if `n > 0` and `Ω ⊆ B(c, R)`, then
every `w ∈ W^{1,p}_0(Ω; ℝ^N)` satisfies `‖(w α).value‖_p ≤ 2R ‖∇(w α)‖_p` for each component
`α : Fin N`. -/
theorem W1pVec.norm_value_coord_le_mul_norm_gradient_of_subset_ball (hn : 0 < n)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball c R)
    {w : W1pVec volume Omega p N} (hw : w ∈ w1p0VecSubmodule volume Omega p N) (α : Fin N) :
    ‖W1p.value (w α)‖ ≤ 2 * R * ‖W1p.gradient (w α)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hOmega
    ((mem_w1p0VecSubmodule_iff.mp hw) α)

/-- **Vector Poincaré inequality on a ball (full `W^{1,p}` norm)**: if `n > 0` and `Ω ⊆ B(c, R)`,
then every `w ∈ W^{1,p}_0(Ω; ℝ^N)` satisfies `‖w‖ ≤ √N (2R + 1) ‖W1pVec.gradient w‖` for every
`1 ≤ p ≤ ∞`. -/
theorem W1pVec.norm_le_mul_norm_gradient_of_subset_ball (hn : 0 < n)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball c R)
    {w : W1pVec volume Omega p N} (hw : w ∈ w1p0VecSubmodule volume Omega p N) :
    ‖w‖ ≤ Real.sqrt N * (2 * R + 1) * ‖W1pVec.gradient w‖ := by
  rcases lt_or_ge R 0 with hR | hR
  · have hempty : (Omega : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx ↦ (Metric.ball_eq_empty.mpr hR.le).subset (hOmega hx)
    have hlp_zero : ∀ {F : Type} [NormedAddCommGroup F]
        (f : Lp F p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))), f = 0 := by
      intro F _ f; apply Lp.ext
      rw [Filter.EventuallyEq, ae_restrict_iff' Omega.isOpen.measurableSet]
      exact Filter.Eventually.of_forall fun _ hx ↦ False.elim (by rw [hempty] at hx; exact hx)
    have hw0 : w = 0 := PiLp.ext fun α ↦ W1p.ext
      ((hlp_zero (F := ℝ) _).trans (hlp_zero (F := ℝ) _).symm)
      ((hlp_zero (F := EuclideanSpace ℝ (Fin n)) _).trans
        (hlp_zero (F := EuclideanSpace ℝ (Fin n)) _).symm)
    simp [hw0]
  · have h2R : 0 ≤ 2 * R + 1 := by linarith
    have hcoord (α : Fin N) : ‖w α‖ ≤ (2 * R + 1) * ‖W1pVec.gradient w‖ := by
      have h1 := W1p.norm_le_norm_value_add_norm_gradient (w α)
      have h2 := W1pVec.norm_value_coord_le_mul_norm_gradient_of_subset_ball hn hOmega hw α
      have h3 := W1pVec.norm_gradient_coord_le w α
      calc ‖w α‖ ≤ ‖W1p.value (w α)‖ + ‖W1p.gradient (w α)‖ := h1
        _ ≤ 2 * R * ‖W1p.gradient (w α)‖ + ‖W1p.gradient (w α)‖ := by gcongr
        _ = (2 * R + 1) * ‖W1p.gradient (w α)‖ := by ring
        _ ≤ (2 * R + 1) * ‖W1pVec.gradient w‖ := by gcongr
    have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt N * (2 * R + 1) * ‖W1pVec.gradient w‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ α : Fin N, ‖w α‖ ^ 2
          ≤ ∑ _α : Fin N, ((2 * R + 1) * ‖W1pVec.gradient w‖) ^ 2 :=
            Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord α) 2
        _ = (Real.sqrt N * (2 * R + 1) * ‖W1pVec.gradient w‖) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    exact le_of_sq_le_sq hsq (by positivity)

/-- **Zero-gradient uniqueness on `w1p0VecSubmodule` on a ball**: if `n > 0` and `Ω ⊆ B(c, R)`,
then any `w ∈ W^{1,p}_0(Ω; ℝ^N)` with `W1pVec.gradient w = 0` vanishes identically. -/
theorem W1pVec.eq_zero_of_gradient_eq_zero_of_subset_ball (hn : 0 < n)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball c R)
    {w : W1pVec volume Omega p N} (hw : w ∈ w1p0VecSubmodule volume Omega p N)
    (hgrad : W1pVec.gradient w = 0) : w = 0 := by
  have hle := W1pVec.norm_le_mul_norm_gradient_of_subset_ball hn hOmega hw
  rw [hgrad, norm_zero, mul_zero] at hle; exact norm_le_zero_iff.mp hle

/-- **Vector Poincaré inequality on a bounded domain**: if `n > 0` and `Ω ⊆ ℝ^n` is bounded, then
there exists `C > 0` such that `‖w‖ ≤ C * ‖W1pVec.gradient w‖` for every
`w ∈ W^{1,p}_0(Ω; ℝ^N)`. -/
theorem W1pVec.exists_poincare_const_of_isBounded (hn : 0 < n)
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ w ∈ w1p0VecSubmodule volume Omega p N, ‖w‖ ≤ C * ‖W1pVec.gradient w‖ := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 1
  refine ⟨max (Real.sqrt N * (2 * R + 1)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun w hw ↦ (W1pVec.norm_le_mul_norm_gradient_of_subset_ball hn
      (hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))) hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- **Zero-gradient uniqueness on `w1p0VecSubmodule` on a bounded domain**: if `n > 0` and
`Ω ⊆ ℝ^n` is bounded, then any `w ∈ W^{1,p}_0(Ω; ℝ^N)` with `W1pVec.gradient w = 0` vanishes
identically. -/
theorem W1pVec.eq_zero_of_gradient_eq_zero_of_isBounded (hn : 0 < n)
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {w : W1pVec volume Omega p N} (hw : w ∈ w1p0VecSubmodule volume Omega p N)
    (hgrad : W1pVec.gradient w = 0) : w = 0 := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  exact W1pVec.eq_zero_of_gradient_eq_zero_of_subset_ball hn hR hw hgrad

end Poincare

/-! ### Local vector-valued Sobolev spaces `MemLpLocOn`, `HasWeakGradOn`, `MemW1pLoc` -/

section LocalSobolev

section MemLpLocOnSec

variable {E F G : Type*} [MeasurableSpace E] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedAddCommGroup G]
  {μ ν : Measure E} {p q : ℝ≥0∞} {U V : Set E} {f g : E → F}

/-- Local `L^p` membership on `U ⊆ E` relative to `μ`: `f` belongs to `L^p(K, μ)` on every compact
subset `K ⊆ U`. -/
def MemLpLocOn (μ : Measure E) (p : ℝ≥0∞) (U : Set E) (f : E → F) : Prop :=
  ∀ K : Set E, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K)

/-- Definitional characterization of `MemLpLocOn`. -/
theorem memLpLocOn_def (μ : Measure E) (p : ℝ≥0∞) (U : Set E) (f : E → F) :
    MemLpLocOn μ p U f ↔
      ∀ K : Set E, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K) := Iff.rfl

@[grind =] theorem memLpLocOn_iff :
    MemLpLocOn μ p U f ↔
      ∀ K : Set E, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K) := Iff.rfl

theorem MemLpLocOn.mono_set (hf : MemLpLocOn μ p U f) (hVU : V ⊆ U) : MemLpLocOn μ p V f :=
  fun K hK hc ↦ hf K (hK.trans hVU) hc

theorem MemLpLocOn.mono_measure (hf : MemLpLocOn μ p U f) (hνμ : ν ≤ μ) : MemLpLocOn ν p U f :=
  fun K hK hc ↦ (hf K hK hc).mono_measure (Measure.restrict_mono le_rfl hνμ)

theorem MemLpLocOn.mono_exponent [IsFiniteMeasureOnCompacts μ] (hf : MemLpLocOn μ p U f)
    (hqp : q ≤ p) : MemLpLocOn μ q U f := fun K hK hc ↦ by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact (hf K hK hc).mono_exponent hqp

theorem MemLpLocOn.congr_ae (hf : MemLpLocOn μ p U f) (hfg : f =ᵐ[μ.restrict U] g) :
    MemLpLocOn μ p U g :=
  fun K hK hc ↦ (hf K hK hc).ae_eq (ae_mono (Measure.restrict_mono hK le_rfl) hfg)

/-- Local `L^p` membership on `U` yields global `L^p` membership on any set `W` whose closure is
compact and contained in `U`. -/
theorem MemLpLocOn.memLp_of_isCompact_closure (hf : MemLpLocOn μ p U f) {W : Set E}
    (hWc : IsCompact (closure W)) (hWU : closure W ⊆ U) : MemLp f p (μ.restrict W) :=
  (hf (closure W) hWU hWc).mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem memLpLocOn_of_memLp (hf : MemLp f p (μ.restrict U)) :
    MemLpLocOn μ p U f := fun _ hK _ ↦ hf.mono_measure (Measure.restrict_mono hK le_rfl)

/-- A locally `L^p` function on a locally closed set is locally integrable when `1 ≤ p` and `μ` is
finite on compact sets. -/
theorem MemLpLocOn.locallyIntegrableOn [LocallyCompactSpace E] [IsFiniteMeasureOnCompacts μ]
    (hf : MemLpLocOn μ p U f) (hp : 1 ≤ p) (hU : IsLocallyClosed U) :
    LocallyIntegrableOn f U μ :=
  (locallyIntegrableOn_iff hU).2 fun K hK hc ↦
    memLp_one_iff_integrable.1 ((hf.mono_exponent hp) K hK hc)

@[simp] theorem memLpLocOn_zero : MemLpLocOn μ p U (0 : E → F) := fun _ _ _ ↦ MemLp.zero

theorem MemLpLocOn.add (hf : MemLpLocOn μ p U f) (hg : MemLpLocOn μ p U g) :
    MemLpLocOn μ p U (f + g) := fun K hK hc ↦ (hf K hK hc).add (hg K hK hc)

theorem MemLpLocOn.neg (hf : MemLpLocOn μ p U f) : MemLpLocOn μ p U (-f) :=
  fun K hK hc ↦ (hf K hK hc).neg

theorem MemLpLocOn.sub (hf : MemLpLocOn μ p U f) (hg : MemLpLocOn μ p U g) :
    MemLpLocOn μ p U (f - g) := fun K hK hc ↦ (hf K hK hc).sub (hg K hK hc)

theorem MemLpLocOn.const_smul [NormedSpace ℝ F] (hf : MemLpLocOn μ p U f) (c : ℝ) :
    MemLpLocOn μ p U (c • f) := fun K hK hc ↦ (hf K hK hc).const_smul c

theorem MemLpLocOn.clm_comp [NormedSpace ℝ F] [NormedSpace ℝ G] (hf : MemLpLocOn μ p U f)
    (A : F →L[ℝ] G) : MemLpLocOn μ p U (fun x ↦ A (f x)) :=
  fun K hK hc ↦ A.comp_memLp' (hf K hK hc)

theorem memLpLocOn_of_continuousOn [T2Space E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts μ] (hf : ContinuousOn f U) : MemLpLocOn μ p U f :=
  fun _ hK hc ↦ (hf.mono hK).memLp_restrict_of_subset_isCompact
    hc hc.isClosed.measurableSet subset_rfl p

@[simp] theorem memLpLocOn_const [T2Space E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts μ] (c : F) : MemLpLocOn μ p U (fun _ ↦ c) :=
  memLpLocOn_of_continuousOn continuousOn_const

theorem memLpLocOn_piLp_iff {ι : Type*} [Fintype ι] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] {h : E → PiLp q H} :
    MemLpLocOn μ p U h ↔ ∀ i, MemLpLocOn μ p U (fun x ↦ h x i) := by
  simp only [memLpLocOn_iff, memLp_piLp_iff]
  exact ⟨fun hf i K hK hc ↦ hf K hK hc i, fun hf K hK hc i ↦ hf i K hK hc⟩

end MemLpLocOnSec

section HasWeakGradAndMemW1pLoc

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ} {μ : Measure E} {Ω Ω' : Opens E}

/-- `HasWeakGradOn μ Ω u Du` expresses that `Du : E → PiLp 2 (fun _ : Fin N ↦ E)` is the weak
gradient field of `u : E → EuclideanSpace ℝ (Fin N)` on `Ω` relative to `μ`, i.e., each component
`x ↦ u x α` has weak Fréchet derivative `x ↦ innerSL ℝ (Du x α)` on `Ω`. -/
def HasWeakGradOn (μ : Measure E) (Ω : Opens E) (u : E → EuclideanSpace ℝ (Fin N))
    (Du : E → PiLp 2 (fun _ : Fin N ↦ E)) : Prop :=
  ∀ α : Fin N, HasWeakFDerivOn μ Ω (fun x ↦ u x α) (fun x ↦ innerSL ℝ (Du x α))

/-- Definitional characterization of `HasWeakGradOn`. -/
theorem hasWeakGradOn_def (μ : Measure E) (Ω : Opens E) (u : E → EuclideanSpace ℝ (Fin N))
    (Du : E → PiLp 2 (fun _ : Fin N ↦ E)) :
    HasWeakGradOn μ Ω u Du ↔
      ∀ α : Fin N, HasWeakFDerivOn μ Ω (fun x ↦ u x α) (fun x ↦ innerSL ℝ (Du x α)) := Iff.rfl

@[grind =] theorem hasWeakGradOn_iff {u : E → EuclideanSpace ℝ (Fin N)}
    {Du : E → PiLp 2 (fun _ : Fin N ↦ E)} :
    HasWeakGradOn μ Ω u Du ↔
      ∀ α : Fin N, HasWeakFDerivOn μ Ω (fun x ↦ u x α) (fun x ↦ innerSL ℝ (Du x α)) := Iff.rfl

theorem HasWeakGradOn.hasWeakFDerivOn {u : E → EuclideanSpace ℝ (Fin N)}
    {Du : E → PiLp 2 (fun _ : Fin N ↦ E)} (h : HasWeakGradOn μ Ω u Du) (α : Fin N) :
    HasWeakFDerivOn μ Ω (fun x ↦ u x α) (fun x ↦ innerSL ℝ (Du x α)) := h α

theorem HasWeakGradOn.mono {u : E → EuclideanSpace ℝ (Fin N)}
    {Du : E → PiLp 2 (fun _ : Fin N ↦ E)} (h : HasWeakGradOn μ Ω u Du) (hΩ : Ω' ≤ Ω) :
    HasWeakGradOn μ Ω' u Du := fun α ↦ (h α).mono hΩ

theorem HasWeakGradOn.congr_ae {u v : E → EuclideanSpace ℝ (Fin N)}
    {Du : E → PiLp 2 (fun _ : Fin N ↦ E)} (h : HasWeakGradOn μ Ω u Du)
    (huv : u =ᵐ[μ.restrict Ω] v) : HasWeakGradOn μ Ω v Du := fun α ↦
  (h α).congr_ae (huv.mono fun _ hx ↦ congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z α) hx)

theorem HasWeakGradOn.congr_ae_deriv {u : E → EuclideanSpace ℝ (Fin N)}
    {Du Dv : E → PiLp 2 (fun _ : Fin N ↦ E)} (h : HasWeakGradOn μ Ω u Du)
    (hD : Du =ᵐ[μ.restrict Ω] Dv) : HasWeakGradOn μ Ω u Dv :=
  fun α ↦ (h α).congr_ae_deriv (hD.mono fun _ hx ↦ by simp only [hx])

/-- Almost-everywhere uniqueness of weak gradients on `Ω`. -/
theorem HasWeakGradOn.ae_eq [FiniteDimensional ℝ E] [BorelSpace E]
    {u : E → EuclideanSpace ℝ (Fin N)} {Du₁ Du₂ : E → PiLp 2 (fun _ : Fin N ↦ E)}
    (h₁ : HasWeakGradOn μ Ω u Du₁) (h₂ : HasWeakGradOn μ Ω u Du₂) :
    Du₁ =ᵐ[μ.restrict Ω] Du₂ := by
  have hcoord : ∀ α : Fin N, (fun x ↦ Du₁ x α) =ᵐ[μ.restrict Ω] (fun x ↦ Du₂ x α) := fun α ↦ by
    filter_upwards [(h₁ α).ae_eq (h₂ α)] with x hx; exact innerSL_inj.mp hx
  filter_upwards [ae_all_iff.mpr hcoord] with x hx; exact PiLp.ext hx

@[simp] theorem hasWeakGradOn_zero :
    HasWeakGradOn μ Ω (0 : E → EuclideanSpace ℝ (Fin N)) 0 := fun _ ↦ by
  convert hasWeakFDerivOn_zero (μ := μ) (Ω := Ω) (E := E) (F := ℝ) using 1 <;> (funext x; simp)

theorem HasWeakGradOn.const_smul {u : E → EuclideanSpace ℝ (Fin N)}
    {Du : E → PiLp 2 (fun _ : Fin N ↦ E)} (h : HasWeakGradOn μ Ω u Du) (c : ℝ) :
    HasWeakGradOn μ Ω (c • u) (c • Du) := fun α ↦ by
  convert (h α).const_smul c using 1
  · funext x; simp [smul_eq_mul]
  · funext x; simp [PiLp.smul_apply, map_smul]

theorem HasWeakGradOn.neg {u : E → EuclideanSpace ℝ (Fin N)}
    {Du : E → PiLp 2 (fun _ : Fin N ↦ E)} (h : HasWeakGradOn μ Ω u Du) :
    HasWeakGradOn μ Ω (-u) (-Du) := fun α ↦ by
  convert (h α).neg using 1 <;> (funext x; simp)

section LinearWeakGrad
variable [OpensMeasurableSpace E]
theorem HasWeakGradOn.add {u₁ u₂ : E → EuclideanSpace ℝ (Fin N)}
    {Du₁ Du₂ : E → PiLp 2 (fun _ : Fin N ↦ E)}
    (h₁ : HasWeakGradOn μ Ω u₁ Du₁) (h₂ : HasWeakGradOn μ Ω u₂ Du₂) :
    HasWeakGradOn μ Ω (u₁ + u₂) (Du₁ + Du₂) := fun α ↦ by
  convert (h₁ α).add (h₂ α) using 1 <;> (funext x; simp)

theorem HasWeakGradOn.sub {u₁ u₂ : E → EuclideanSpace ℝ (Fin N)}
    {Du₁ Du₂ : E → PiLp 2 (fun _ : Fin N ↦ E)}
    (h₁ : HasWeakGradOn μ Ω u₁ Du₁) (h₂ : HasWeakGradOn μ Ω u₂ Du₂) :
    HasWeakGradOn μ Ω (u₁ - u₂) (Du₁ - Du₂) := fun α ↦ by
  convert (h₁ α).sub (h₂ α) using 1 <;> (funext x; simp)
end LinearWeakGrad

/-- A `C¹` vector-valued map on `Ω` has weak gradient given componentwise by its classical
gradients. -/
theorem hasWeakGradOn_of_contDiffOn [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    {u : E → EuclideanSpace ℝ (Fin N)} (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakGradOn μ Ω u (fun x ↦ WithLp.toLp 2 (fun α ↦ ∇ (fun y ↦ u y α) x)) := fun α ↦ by
  have hc : ContDiffOn ℝ 1 (fun y ↦ u y α) Ω := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) α).contDiff.comp_contDiffOn hu
  exact hasWeakFDerivOn_gradient_of_contDiffOn hc

/-- Local vector-valued Sobolev space `W^{1,p}_{loc}(Ω, μ; ℝ^N)`: `u` is locally `L^p` on `Ω`
and admits a weak gradient field `Du` on `Ω` which is also locally `L^p` on `Ω`. -/
def MemW1pLoc (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞)
    (u : E → EuclideanSpace ℝ (Fin N)) : Prop :=
  MemLpLocOn μ p Ω u ∧
    ∃ Du : E → PiLp 2 (fun _ : Fin N ↦ E), HasWeakGradOn μ Ω u Du ∧ MemLpLocOn μ p Ω Du

/-- Definitional characterization of `MemW1pLoc`. -/
theorem memW1pLoc_def (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞)
    (u : E → EuclideanSpace ℝ (Fin N)) :
    MemW1pLoc μ Ω p u ↔
      MemLpLocOn μ p Ω u ∧
        ∃ Du : E → PiLp 2 (fun _ : Fin N ↦ E), HasWeakGradOn μ Ω u Du ∧ MemLpLocOn μ p Ω Du :=
  Iff.rfl

@[grind =] theorem memW1pLoc_iff {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)} :
    MemW1pLoc μ Ω p u ↔
      MemLpLocOn μ p Ω u ∧
        ∃ Du : E → PiLp 2 (fun _ : Fin N ↦ E), HasWeakGradOn μ Ω u Du ∧ MemLpLocOn μ p Ω Du :=
  Iff.rfl

theorem MemW1pLoc.memLpLocOn {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) : MemLpLocOn μ p Ω u := hu.1

theorem MemW1pLoc.exists_hasWeakGradOn {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) :
    ∃ Du : E → PiLp 2 (fun _ : Fin N ↦ E), HasWeakGradOn μ Ω u Du ∧ MemLpLocOn μ p Ω Du := hu.2

/-- Every weak gradient of a function in `W^{1,p}_{loc}(Ω, μ; ℝ^N)` is locally `L^p` on `Ω`. -/
theorem MemW1pLoc.memLpLocOn_of_hasWeakGradOn [FiniteDimensional ℝ E] [BorelSpace E]
    {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)} (hu : MemW1pLoc μ Ω p u)
    {Du : E → PiLp 2 (fun _ : Fin N ↦ E)} (hD : HasWeakGradOn μ Ω u Du) :
    MemLpLocOn μ p Ω Du := by
  obtain ⟨Du', hD', hD'p⟩ := hu.exists_hasWeakGradOn; exact hD'p.congr_ae (hD'.ae_eq hD)

theorem MemW1pLoc.mono {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) (hΩ : Ω' ≤ Ω) : MemW1pLoc μ Ω' p u :=
  let ⟨hLp, Du, hD, hDLp⟩ := hu; ⟨hLp.mono_set hΩ, Du, hD.mono hΩ, hDLp.mono_set hΩ⟩

theorem MemW1pLoc.mono_exponent [IsFiniteMeasureOnCompacts μ] {p q : ℝ≥0∞}
    {u : E → EuclideanSpace ℝ (Fin N)} (hu : MemW1pLoc μ Ω p u) (hqp : q ≤ p) :
    MemW1pLoc μ Ω q u :=
  let ⟨hLp, Du, hD, hDLp⟩ := hu; ⟨hLp.mono_exponent hqp, Du, hD, hDLp.mono_exponent hqp⟩

theorem MemW1pLoc.congr_ae {p : ℝ≥0∞} {u v : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) (huv : u =ᵐ[μ.restrict Ω] v) : MemW1pLoc μ Ω p v :=
  let ⟨hLp, Du, hD, hDLp⟩ := hu; ⟨hLp.congr_ae huv, Du, hD.congr_ae huv, hDLp⟩

@[simp] theorem memW1pLoc_zero {p : ℝ≥0∞} :
    MemW1pLoc μ Ω p (0 : E → EuclideanSpace ℝ (Fin N)) :=
  ⟨memLpLocOn_zero, 0, hasWeakGradOn_zero, memLpLocOn_zero⟩

theorem MemW1pLoc.const_smul {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) (c : ℝ) : MemW1pLoc μ Ω p (c • u) :=
  let ⟨hLp, Du, hD, hDLp⟩ := hu; ⟨hLp.const_smul c, c • Du, hD.const_smul c, hDLp.const_smul c⟩

theorem MemW1pLoc.neg {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) : MemW1pLoc μ Ω p (-u) :=
  let ⟨hLp, Du, hD, hDLp⟩ := hu; ⟨hLp.neg, -Du, hD.neg, hDLp.neg⟩

section LinearMemW1pLoc
variable [OpensMeasurableSpace E]
theorem MemW1pLoc.add {p : ℝ≥0∞} {u v : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) (hv : MemW1pLoc μ Ω p v) : MemW1pLoc μ Ω p (u + v) :=
  let ⟨huLp, Du, hDu, hDuLp⟩ := hu; let ⟨hvLp, Dv, hDv, hDvLp⟩ := hv
  ⟨huLp.add hvLp, Du + Dv, hDu.add hDv, hDuLp.add hDvLp⟩

theorem MemW1pLoc.sub {p : ℝ≥0∞} {u v : E → EuclideanSpace ℝ (Fin N)}
    (hu : MemW1pLoc μ Ω p u) (hv : MemW1pLoc μ Ω p v) : MemW1pLoc μ Ω p (u - v) :=
  let ⟨huLp, Du, hDu, hDuLp⟩ := hu; let ⟨hvLp, Dv, hDv, hDvLp⟩ := hv
  ⟨huLp.sub hvLp, Du - Dv, hDu.sub hDv, hDuLp.sub hDvLp⟩
end LinearMemW1pLoc

/-- A `C¹` vector-valued function on `Ω` belongs to `W^{1,p}_{loc}(Ω, μ; ℝ^N)` for every
exponent `p` and every additive Haar measure `μ`. -/
theorem memW1pLoc_of_contDiffOn [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ (Fin N)} (hu : ContDiffOn ℝ 1 u Ω) :
    MemW1pLoc μ Ω p u := by
  refine ⟨memLpLocOn_of_continuousOn hu.continuousOn,
    fun x ↦ WithLp.toLp 2 (fun α ↦ ∇ (fun y ↦ u y α) x), hasWeakGradOn_of_contDiffOn hu, ?_⟩
  rw [memLpLocOn_piLp_iff]
  intro α
  have hc : ContDiffOn ℝ 1 (fun y ↦ u y α) Ω := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) α).contDiff.comp_contDiffOn hu
  exact memLpLocOn_of_continuousOn ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hc.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl))

section RestrictionBridge

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every element of `W1pVec μ Ω p N` has a representative in `W^{1,p}_{loc}(Ω, μ; ℝ^N)`. -/
theorem W1pVec.memW1pLoc (u : W1pVec μ Ω p N) : MemW1pLoc μ Ω p (W1pVec.value u) := by
  refine ⟨memLpLocOn_of_memLp (Lp.memLp (W1pVec.value u)), W1pVec.gradient u, fun α ↦ ?_,
    memLpLocOn_of_memLp (Lp.memLp (W1pVec.gradient u))⟩
  have hval : (fun x ↦ W1pVec.value u x α) =ᵐ[μ.restrict Ω] W1p.value (u α) :=
    (W1pVec.value_apply_ae u).mono fun x hx ↦ hx α
  have hgrad : (fun x ↦ innerSL ℝ (W1pVec.gradient u x α)) =ᵐ[μ.restrict Ω]
      (fun x ↦ innerSL ℝ (W1p.gradient (u α) x)) :=
    (W1pVec.gradient_apply_ae u).mono fun x hx ↦ congrArg (innerSL ℝ) (hx α)
  exact ((W1p.hasWeakFDerivOn (u α)).congr_ae hval.symm).congr_ae_deriv hgrad.symm

/-- **Restriction of a locally Sobolev pair to a relatively compact open subdomain**: if `(u, Du)`
is locally `L^p` on `Ω` and satisfies `HasWeakGradOn μ Ω u Du`, then on every open `W` with compact
closure `closure W ⊆ Ω`, there exists `v ∈ W^{1,p}(W, μ; ℝ^N)` whose value and weak gradient
agree almost everywhere on `W` with `u` and `Du`. -/
theorem HasWeakGradOn.exists_w1pVec_of_isCompact_closure
    {u : E → EuclideanSpace ℝ (Fin N)} {Du : E → PiLp 2 (fun _ : Fin N ↦ E)}
    (hu : MemLpLocOn μ p Ω u) (hDu : MemLpLocOn μ p Ω Du)
    (hgrad : HasWeakGradOn μ Ω u Du) {W : Opens E}
    (hWc : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    ∃ v : W1pVec μ W p N,
      W1pVec.value v =ᵐ[μ.restrict W] u ∧ W1pVec.gradient v =ᵐ[μ.restrict W] Du := by
  have huc := memLp_piLp_iff.mp (hu.memLp_of_isCompact_closure hWc hWΩ)
  have hDuc := memLp_piLp_iff.mp (hDu.memLp_of_isCompact_closure hWc hWΩ)
  have hweak (α : Fin N) : HasWeakFDerivOn μ W ((huc α).toLp _)
      (fun x ↦ innerSL ℝ (((hDuc α).toLp _) x)) :=
    (((hgrad α).mono (subset_closure.trans hWΩ)).congr_ae
      (huc α).coeFn_toLp.symm).congr_ae_deriv
      ((hDuc α).coeFn_toLp.mono fun _ hx ↦ by simp only [hx])
  let v : W1pVec μ W p N :=
    WithLp.toLp 2 (fun α ↦ W1p.mk ((huc α).toLp _) ((hDuc α).toLp _) (hweak α))
  refine ⟨v, ?_, ?_⟩
  · have hcoord : ∀ α : Fin N, (fun x ↦ W1pVec.value v x α) =ᵐ[μ.restrict W] (fun x ↦ u x α) :=
      fun α ↦ by
        filter_upwards [W1pVec.value_apply_ae v, (huc α).coeFn_toLp] with x hx1 hx2
        rw [hx1 α, PiLp.toLp_apply, W1p.value_mk, hx2]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx; exact PiLp.ext hx
  · have hcoord : ∀ α : Fin N,
        (fun x ↦ W1pVec.gradient v x α) =ᵐ[μ.restrict W] (fun x ↦ Du x α) := fun α ↦ by
      filter_upwards [W1pVec.gradient_apply_ae v, (hDuc α).coeFn_toLp] with x hx1 hx2
      rw [hx1 α, PiLp.toLp_apply, W1p.gradient_mk, hx2]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx; exact PiLp.ext hx

/-- **Restriction of a `W^{1,p}_{loc}` function to a relatively compact subdomain**. -/
theorem MemW1pLoc.exists_w1pVec_of_isCompact_closure
    {u : E → EuclideanSpace ℝ (Fin N)} (hu : MemW1pLoc μ Ω p u)
    {W : Opens E} (hWc : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    ∃ Du : E → PiLp 2 (fun _ : Fin N ↦ E), ∃ v : W1pVec μ W p N,
      HasWeakGradOn μ Ω u Du ∧ MemLpLocOn μ p Ω Du ∧
      W1pVec.value v =ᵐ[μ.restrict W] u ∧ W1pVec.gradient v =ᵐ[μ.restrict W] Du := by
  obtain ⟨Du, hD, hDLp⟩ := hu.exists_hasWeakGradOn
  obtain ⟨v, hv, hDv⟩ := hD.exists_w1pVec_of_isCompact_closure hu.memLpLocOn hDLp hWc hWΩ
  exact ⟨Du, v, hD, hDLp, hv, hDv⟩

/-- **Characterization of `W^{1,p}_{loc}` by relatively compact restrictions**: a vector-valued
function `u : E → ℝ^N` belongs to `W^{1,p}_{loc}(Ω, μ; ℝ^N)` if and only if its restriction to
every open `W` with compact `closure W ⊆ Ω` is represented by an element of `W^{1,p}(W, μ; ℝ^N)`.
-/
theorem memW1pLoc_iff_forall_w1pVec {u : E → EuclideanSpace ℝ (Fin N)} :
    MemW1pLoc μ Ω p u ↔
      ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
        ∃ v : W1pVec μ W p N, W1pVec.value v =ᵐ[μ.restrict W] u := by
  constructor
  · intro hu W hWc hWΩ
    obtain ⟨_, v, _, _, hv, _⟩ := hu.exists_w1pVec_of_isCompact_closure hWc hWΩ
    exact ⟨v, hv⟩
  · intro h
    have hcover : ∀ K : Set E, K ⊆ Ω → IsCompact K → ∃ W : Opens E, K ⊆ W ∧ W ≤ Ω ∧
        ∃ v : W1pVec μ W p N, W1pVec.value v =ᵐ[μ.restrict W] u := fun K hKΩ hK ↦ by
      obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
      exact ⟨W, hKW, subset_closure.trans hWΩ, h W hWc hWΩ⟩
    have hex_grad : ∀ α : Fin N, ∃ Dα : E → E →L[ℝ] ℝ,
        HasWeakFDerivOn μ Ω (fun x ↦ u x α) Dα := fun α ↦ by
      refine exists_hasWeakFDerivOn_iff_locally.2 fun x hx ↦ ?_
      obtain ⟨W, hxW, -, v, hv⟩ := hcover {x} (singleton_subset_iff.2 hx) isCompact_singleton
      have hvα : (fun y ↦ W1p.value (v α) y) =ᵐ[μ.restrict W] (fun y ↦ u y α) := by
        filter_upwards [W1pVec.value_apply_ae v, hv] with y hy1 hy2; rw [← hy1 α, hy2]
      exact ⟨W, hxW rfl, _, (W1p.hasWeakFDerivOn (v α)).congr_ae hvα⟩
    choose Dα hDα using hex_grad
    let Du : E → PiLp 2 (fun _ : Fin N ↦ E) :=
      fun x ↦ WithLp.toLp 2 (fun α ↦ (InnerProductSpace.toDual ℝ E).symm (Dα α x))
    have hDu : HasWeakGradOn μ Ω u Du := fun α ↦
      (hDα α).congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by ext y; simp [Du])
    refine ⟨memLpLocOn_iff.2 fun K hKΩ hK ↦ ?_, Du, hDu, memLpLocOn_iff.2 fun K hKΩ hK ↦ ?_⟩
    · obtain ⟨W, hKW, -, v, hv⟩ := hcover K hKΩ hK
      have hmono := Measure.restrict_mono (μ := μ) hKW le_rfl
      exact ((Lp.memLp (W1pVec.value v)).mono_measure hmono).ae_eq (ae_mono hmono hv)
    · obtain ⟨W, hKW, hWΩ, v, hv⟩ := hcover K hKΩ hK
      have hmono := Measure.restrict_mono (μ := μ) hKW le_rfl
      have hv_grad : HasWeakGradOn μ W u (W1pVec.gradient v) := fun α ↦ by
        have hval : (fun x ↦ W1p.value (v α) x) =ᵐ[μ.restrict W] (fun x ↦ u x α) := by
          filter_upwards [W1pVec.value_apply_ae v, hv] with x hx1 hx2; rw [← hx1 α, hx2]
        have hgr : (fun x ↦ innerSL ℝ (W1pVec.gradient v x α)) =ᵐ[μ.restrict W]
            (fun x ↦ innerSL ℝ (W1p.gradient (v α) x)) :=
          (W1pVec.gradient_apply_ae v).mono fun x hx ↦ congrArg (innerSL ℝ) (hx α)
        exact ((W1p.hasWeakFDerivOn (v α)).congr_ae hval).congr_ae_deriv hgr.symm
      exact ((Lp.memLp (W1pVec.gradient v)).mono_measure hmono).ae_eq
        (ae_mono hmono (hv_grad.ae_eq (hDu.mono hWΩ)))

end RestrictionBridge

end HasWeakGradAndMemW1pLoc

end LocalSobolev

/-! ### Concrete nontrivial witnesses on the unit ball in `ℝ²` -/

section Witness

/-- Concrete domain `B(0, 1) ⊆ ℝ²` used to verify non-vacuity of `MemW1pLoc`, `W1pVec`, and
`w1p0VecSubmodule`. -/
private def vectorUnitBallR2 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The coordinate identity map `x ↦ x` on `B(0, 1) ⊆ ℝ²` belongs to `MemW1pLoc` and admits a
nontrivial `W1pVec` representative with nonzero weak gradient, while `w1p0VecSubmodule` also admits
a nonzero vector field with nonzero gradient satisfying Poincaré. -/
private theorem exists_nontrivial_vectorSobolev_witnesses (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemW1pLoc volume vectorUnitBallR2 p (id : EuclideanSpace ℝ (Fin 2) → _) ∧
      (∃ u : W1pVec volume vectorUnitBallR2 p 2,
        W1pVec.value u =ᵐ[volume.restrict (vectorUnitBallR2 : Set _)] id ∧
          W1pVec.gradient u ≠ 0) ∧
      (∃ w : W1pVec volume vectorUnitBallR2 p 2,
        w ∈ w1p0VecSubmodule volume vectorUnitBallR2 p 2 ∧ w ≠ 0 ∧ W1pVec.gradient w ≠ 0) := by
  have hmem : MemW1pLoc volume vectorUnitBallR2 p (id : EuclideanSpace ℝ (Fin 2) → _) :=
    memW1pLoc_of_contDiffOn contDiff_id.contDiffOn
  let I₂ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (fun α ↦ EuclideanSpace.single α (1 : ℝ))
  have hgrad_id : HasWeakGradOn volume ⊤ (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ I₂) := by
    refine (hasWeakGradOn_of_contDiffOn contDiff_id.contDiffOn).congr_ae_deriv
      (Filter.Eventually.of_forall fun x ↦ PiLp.ext fun α ↦ ?_)
    have hgrad_proj : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y α) x =
        EuclideanSpace.single α (1 : ℝ) := by
      refine (hasGradientAt_iff_hasFDerivAt.2
        ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.congr_fderiv ?_)).gradient
      ext v; simp [EuclideanSpace.inner_single_left]
    simp [I₂]
  obtain ⟨u, hu_val, hu_grad⟩ := hgrad_id.exists_w1pVec_of_isCompact_closure
    (p := p) (memLpLocOn_of_continuousOn continuous_id.continuousOn) (memLpLocOn_const I₂)
    (W := vectorUnitBallR2) Metric.isBounded_ball.isCompact_closure (subset_univ _)
  have hu_grad_ne : W1pVec.gradient u ≠ 0 := fun hg0 ↦ by
    have hcontra : ∀ᵐ _ ∂volume.restrict (vectorUnitBallR2 : Set (EuclideanSpace ℝ (Fin 2))),
        I₂ = 0 := by
      filter_upwards [hu_grad, hg0 ▸ Lp.coeFn_zero _ p _] with x hx1 hx2
      rw [← hx1, hx2, Pi.zero_apply]
    have hm_pos : volume (vectorUnitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
      (vectorUnitBallR2.isOpen.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    have hpt : I₂ = 0 := by
      by_contra hne0
      have hAE : ∀ᵐ _ ∂volume.restrict (vectorUnitBallR2 : Set (EuclideanSpace ℝ (Fin 2))),
          False := hcontra.mono fun _ hx ↦ hne0 hx
      rw [ae_iff] at hAE
      simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hAE
      exact hm_pos hAE
    have h0 := congrArg (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ z 0 0) hpt
    simp [I₂] at h0
  obtain ⟨w₀, hw₀_ne⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := vectorUnitBallR2)
    (p := p) ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let w : W1pVec volume vectorUnitBallR2 p 2 := WithLp.toLp 2 (fun _ ↦ (w₀ : W1p volume _ p))
  have hw_mem : w ∈ w1p0VecSubmodule volume vectorUnitBallR2 p 2 :=
    mem_w1p0VecSubmodule_iff.mpr fun _ ↦ w₀.property
  have hw_ne : w ≠ 0 := fun h0 ↦ hw₀_ne <| by
    have : (w₀ : W1p volume vectorUnitBallR2 p) = 0 := by
      simpa [w] using congrArg (fun z : W1pVec volume vectorUnitBallR2 p 2 ↦ z 0) h0
    rw [this, map_zero]
  exact ⟨hmem, ⟨u, hu_val, hu_grad_ne⟩, ⟨w, hw_mem, hw_ne, fun hg0 ↦ hw_ne <|
    W1pVec.eq_zero_of_gradient_eq_zero_of_subset_ball (by norm_num) (c := 0) (R := 1)
      subset_rfl hw_mem hg0⟩⟩

end Witness

end PaperLib
