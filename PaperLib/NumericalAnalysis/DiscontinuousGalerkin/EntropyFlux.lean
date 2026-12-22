module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multi-Dimensional Entropy Fluxes, Uniformly Convex Entropies, and Lax–Friedrichs Brackets

Reusable Layer 3 infrastructure for entropy-stable Discontinuous Galerkin (DG) discretizations of
multi-dimensional hyperbolic conservation laws over real normed and inner product spaces.

## Main declarations

- **Normal fluxes**: `normalFlux`, `normalEntropyFlux`, `hasFDerivAt_normalFlux`,
  `differentiableAt_normalFlux`, `fderiv_normalFlux`, `contDiffOn_normalFlux`,
  `hasFDerivAt_normalEntropyFlux`, `differentiableAt_normalEntropyFlux`,
  `fderiv_normalEntropyFlux`, `isSystemEntropyPairOn_normalFlux`,
  `isSystemEntropyPairOn_normalFlux_of_neZero`, `norm_fderiv_normalFlux_le`,
  `norm_normalFlux_sub_le`, `norm_flux_component_sub_le`.
- **Uniformly convex entropies**: `IsUniformlyConvexEntropyOn`, `isUniformlyConvexEntropyOn_iff`,
  `IsUniformlyConvexEntropyOn.norm_fderiv_fderiv_le`,
  `IsUniformlyConvexEntropyOn.norm_fderiv_sub_le`,
  `IsUniformlyConvexEntropyOn.bregmanDivergence_ge`,
  `IsUniformlyConvexEntropyOn.bregmanDivergence_le`,
  `IsUniformlyConvexEntropyOn.strongConvexOn`, `IsUniformlyConvexEntropyOn.convexOn`.
- **Relative & Lax–Friedrichs entropy fluxes**: `relativeEntropyFlux`,
  `abs_relativeEntropyFlux_le`, `abs_relativeEntropyFlux_le_bregman`,
  `abs_relativeEntropyFlux_le_half_alpha_bregman`, `laxFriedrichsEntropyFlux`,
  `laxFriedrichsEntropyFlux_conservation`, `laxFriedrichsEntropyFlux_normal_conservation`,
  `laxFriedrichsEntropyFlux_relative_split`, `laxFriedrichs_entropy_bracket_add_bounds`,
  `laxFriedrichs_entropy_bracket_sub_bounds`, `abs_laxFriedrichsEntropyFlux_sub_le`,
  `norm_sq_laxFriedrichsFlux_sub_le`.
- **Witnesses**: `isUniformlyConvexEntropyOn_half_norm_sq`,
  `isSystemEntropyPairOn_smul_half_norm_sq`, `not_isUniformlyConvexEntropyOn_neg_half_norm_sq`.

## References

* Andrew Giuliani, *A two-dimensional stabilized discontinuous Galerkin method on curvilinear
  embedded boundary grids*, arXiv:2102.01857 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### Multi-dimensional normal fluxes and directional bounds -/

section NormalFluxAlgebra

section AddCommMonoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {d : ℕ}

/-- Multi-dimensional normal physical flux $\sum_{r=1}^d n_r f_r(u)$ in direction
`n : EuclideanSpace ℝ (Fin d)`. -/
def normalFlux (f : Fin d → E → E) (n : EuclideanSpace ℝ (Fin d)) (u : E) : E :=
  ∑ r : Fin d, n r • f r u

theorem normalFlux_def (f : Fin d → E → E) (n : EuclideanSpace ℝ (Fin d)) (u : E) :
    normalFlux f n u = ∑ r : Fin d, n r • f r u := rfl

@[simp, grind =]
theorem normalFlux_zero (f : Fin d → E → E) (u : E) : normalFlux f 0 u = 0 := by
  simp [normalFlux_def]

theorem normalFlux_add (f : Fin d → E → E) (n₁ n₂ : EuclideanSpace ℝ (Fin d)) (u : E) :
    normalFlux f (n₁ + n₂) u = normalFlux f n₁ u + normalFlux f n₂ u := by
  simp only [normalFlux_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

theorem normalFlux_smul (f : Fin d → E → E) (c : ℝ) (n : EuclideanSpace ℝ (Fin d)) (u : E) :
    normalFlux f (c • n) u = c • normalFlux f n u := by
  simp only [normalFlux_def, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

@[simp, grind =]
theorem normalFlux_single (f : Fin d → E → E) (r : Fin d) (u : E) :
    normalFlux f (EuclideanSpace.single r (1 : ℝ)) u = f r u := by
  classical
  simp [normalFlux_def, EuclideanSpace.single, PiLp.single_apply]
end AddCommMonoid

section AddCommGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}

@[simp, grind =]
theorem normalFlux_neg (f : Fin d → E → E) (n : EuclideanSpace ℝ (Fin d)) (u : E) :
    normalFlux f (-n) u = -normalFlux f n u := by
  simp only [normalFlux_def, PiLp.neg_apply, neg_smul, Finset.sum_neg_distrib]
end AddCommGroup

section ScalarEntropyFlux
variable {E : Type*} {d : ℕ}

/-- Multi-dimensional normal scalar entropy flux $\sum_{r=1}^d n_r Q_r(u)$ in direction
`n : EuclideanSpace ℝ (Fin d)`. -/
def normalEntropyFlux (Q : Fin d → E → ℝ) (n : EuclideanSpace ℝ (Fin d)) (u : E) : ℝ :=
  ∑ r : Fin d, n r * Q r u

theorem normalEntropyFlux_def (Q : Fin d → E → ℝ) (n : EuclideanSpace ℝ (Fin d)) (u : E) :
    normalEntropyFlux Q n u = ∑ r : Fin d, n r * Q r u := rfl

@[simp, grind =]
theorem normalEntropyFlux_zero (Q : Fin d → E → ℝ) (u : E) : normalEntropyFlux Q 0 u = 0 := by
  simp [normalEntropyFlux_def]

@[simp, grind =]
theorem normalEntropyFlux_neg (Q : Fin d → E → ℝ) (n : EuclideanSpace ℝ (Fin d)) (u : E) :
    normalEntropyFlux Q (-n) u = -normalEntropyFlux Q n u := by
  simp only [normalEntropyFlux_def, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem normalEntropyFlux_add (Q : Fin d → E → ℝ) (n₁ n₂ : EuclideanSpace ℝ (Fin d)) (u : E) :
    normalEntropyFlux Q (n₁ + n₂) u =
      normalEntropyFlux Q n₁ u + normalEntropyFlux Q n₂ u := by
  simp only [normalEntropyFlux_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

theorem normalEntropyFlux_smul (Q : Fin d → E → ℝ) (c : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (u : E) : normalEntropyFlux Q (c • n) u = c * normalEntropyFlux Q n u := by
  simp only [normalEntropyFlux_def, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem normalEntropyFlux_single (Q : Fin d → E → ℝ) (r : Fin d) (u : E) :
    normalEntropyFlux Q (EuclideanSpace.single r (1 : ℝ)) u = Q r u := by
  classical
  simp [normalEntropyFlux_def, EuclideanSpace.single, PiLp.single_apply]
end ScalarEntropyFlux

end NormalFluxAlgebra

section NormalFluxCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Fréchet derivative of `normalFlux f n` from componentwise Fréchet derivatives. -/
theorem hasFDerivAt_normalFlux {f : Fin d → E → E} {f' : Fin d → E →L[ℝ] E}
    (n : EuclideanSpace ℝ (Fin d)) {u : E} (hf : ∀ r : Fin d, HasFDerivAt (f r) (f' r) u) :
    HasFDerivAt (normalFlux f n) (∑ r : Fin d, n r • f' r) u :=
  HasFDerivAt.fun_sum fun r _ ↦ (hf r).const_smul (n r)

/-- Fréchet differentiability of `normalFlux f n` from componentwise differentiability. -/
theorem differentiableAt_normalFlux {f : Fin d → E → E} (n : EuclideanSpace ℝ (Fin d)) {u : E}
    (hf : ∀ r : Fin d, DifferentiableAt ℝ (f r) u) :
    DifferentiableAt ℝ (normalFlux f n) u :=
  (hasFDerivAt_normalFlux n fun r ↦ (hf r).hasFDerivAt).differentiableAt

/-- Explicit Fréchet derivative formula for `normalFlux f n`. -/
theorem fderiv_normalFlux {f : Fin d → E → E} (n : EuclideanSpace ℝ (Fin d)) {u : E}
    (hf : ∀ r : Fin d, DifferentiableAt ℝ (f r) u) :
    fderiv ℝ (normalFlux f n) u = ∑ r : Fin d, n r • fderiv ℝ (f r) u :=
  (hasFDerivAt_normalFlux n fun r ↦ (hf r).hasFDerivAt).fderiv

/-- Smoothness (`ContDiffOn`) of `normalFlux f n` from componentwise smoothness. -/
theorem contDiffOn_normalFlux {m : WithTop ℕ∞} {U : Set E} {f : Fin d → E → E}
    (n : EuclideanSpace ℝ (Fin d)) (hf : ∀ r : Fin d, ContDiffOn ℝ m (f r) U) :
    ContDiffOn ℝ m (normalFlux f n) U :=
  ContDiffOn.sum fun r _ ↦ contDiffOn_const.smul (hf r)

/-- Fréchet derivative of `normalEntropyFlux Q n` from componentwise Fréchet derivatives. -/
theorem hasFDerivAt_normalEntropyFlux {Q : Fin d → E → ℝ} {Q' : Fin d → E →L[ℝ] ℝ}
    (n : EuclideanSpace ℝ (Fin d)) {u : E} (hQ : ∀ r : Fin d, HasFDerivAt (Q r) (Q' r) u) :
    HasFDerivAt (normalEntropyFlux Q n) (∑ r : Fin d, n r • Q' r) u :=
  HasFDerivAt.fun_sum fun r _ ↦ (hQ r).const_smul (n r)

/-- Fréchet differentiability of `normalEntropyFlux Q n` from componentwise differentiability. -/
theorem differentiableAt_normalEntropyFlux {Q : Fin d → E → ℝ} (n : EuclideanSpace ℝ (Fin d))
    {u : E} (hQ : ∀ r : Fin d, DifferentiableAt ℝ (Q r) u) :
    DifferentiableAt ℝ (normalEntropyFlux Q n) u :=
  (hasFDerivAt_normalEntropyFlux n fun r ↦ (hQ r).hasFDerivAt).differentiableAt

/-- Explicit Fréchet derivative formula for `normalEntropyFlux Q n`. -/
theorem fderiv_normalEntropyFlux {Q : Fin d → E → ℝ} (n : EuclideanSpace ℝ (Fin d)) {u : E}
    (hQ : ∀ r : Fin d, DifferentiableAt ℝ (Q r) u) :
    fderiv ℝ (normalEntropyFlux Q n) u = ∑ r : Fin d, n r • fderiv ℝ (Q r) u :=
  (hasFDerivAt_normalEntropyFlux n fun r ↦ (hQ r).hasFDerivAt).fderiv

/-- Linear combinations of componentwise entropy--entropy flux pairs along `n` form a first-order
entropy--entropy flux pair on `U`. The differentiability hypothesis on `η` covers `d = 0`. -/
theorem isSystemEntropyPairOn_normalFlux {U : Set E} {f : Fin d → E → E} {η : E → ℝ}
    {Q : Fin d → E → ℝ} (n : EuclideanSpace ℝ (Fin d))
    (hη : ∀ u ∈ U, DifferentiableAt ℝ η u)
    (hpair : ∀ r : Fin d, MeasureTheory.IsSystemEntropyPairOn U (f r) η (Q r)) :
    MeasureTheory.IsSystemEntropyPairOn U (normalFlux f n) η (normalEntropyFlux Q n) := by
  rw [MeasureTheory.isSystemEntropyPairOn_iff]
  intro u hu
  have hf : ∀ r, DifferentiableAt ℝ (f r) u := fun r ↦ (hpair r).differentiableAt_flux hu
  have hQ : ∀ r, DifferentiableAt ℝ (Q r) u := fun r ↦ (hpair r).differentiableAt_entropyFlux hu
  refine ⟨differentiableAt_normalFlux n hf, hη u hu, differentiableAt_normalEntropyFlux n hQ,
    fun v ↦ ?_⟩
  rw [fderiv_normalEntropyFlux n hQ, fderiv_normalFlux n hf]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ congrArg (n r * ·) ((hpair r).fderiv_entropyFlux_eq hu v)

/-- In positive spatial dimension `[NeZero d]`, componentwise entropy--entropy flux compatibility
alone implies compatibility of `(normalFlux f n, normalEntropyFlux Q n)`. -/
theorem isSystemEntropyPairOn_normalFlux_of_neZero [NeZero d] {U : Set E} {f : Fin d → E → E}
    {η : E → ℝ} {Q : Fin d → E → ℝ} (n : EuclideanSpace ℝ (Fin d))
    (hpair : ∀ r : Fin d, MeasureTheory.IsSystemEntropyPairOn U (f r) η (Q r)) :
    MeasureTheory.IsSystemEntropyPairOn U (normalFlux f n) η (normalEntropyFlux Q n) :=
  isSystemEntropyPairOn_normalFlux n
    (fun _ hu ↦ (hpair (0 : Fin d)).differentiableAt_entropy hu) hpair

/-- Cauchy–Schwarz directional Jacobian bound: if `∑ r, ‖Df_r(u)‖^2 ≤ L^2` (`0 ≤ L`) and
`‖n‖ ≤ 1`, then `‖fderiv ℝ (normalFlux f n) u‖ ≤ L`. -/
theorem norm_fderiv_normalFlux_le {f : Fin d → E → E} {n : EuclideanSpace ℝ (Fin d)}
    {u : E} {L : ℝ} (hf : ∀ r : Fin d, DifferentiableAt ℝ (f r) u) (hL0 : 0 ≤ L)
    (hL : ∑ r : Fin d, ‖fderiv ℝ (f r) u‖ ^ 2 ≤ L ^ 2) (hn : ‖n‖ ≤ 1) :
    ‖fderiv ℝ (normalFlux f n) u‖ ≤ L := by
  rw [fderiv_normalFlux n hf]
  have htri : ‖∑ r : Fin d, n r • fderiv ℝ (f r) u‖ ≤
      ∑ r : Fin d, |n r| * ‖fderiv ℝ (f r) u‖ :=
    (norm_sum_le _ _).trans_eq <|
      Finset.sum_congr rfl fun r _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun r : Fin d ↦ |n r|) (fun r ↦ ‖fderiv ℝ (f r) u‖)
  have hn_sq : ∑ r : Fin d, |n r| ^ 2 ≤ 1 := by
    have heq : ∑ r : Fin d, |n r| ^ 2 = ‖n‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun r _ ↦ sq_abs (n r)
    rw [heq]
    nlinarith [norm_nonneg n]
  have hsum_sq_nn : 0 ≤ ∑ r : Fin d, ‖fderiv ℝ (f r) u‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hsum_nn : 0 ≤ ∑ r : Fin d, |n r| * ‖fderiv ℝ (f r) u‖ :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hle : ∑ r : Fin d, |n r| * ‖fderiv ℝ (f r) u‖ ≤ L := by nlinarith
  exact htri.trans hle

/-- Directional Lipschitz bound for `normalFlux f n` on a convex subset `B ⊆ U` of an open set `U`
under a uniform Jacobian bound `∑ r, ‖Df_r(u)‖^2 ≤ L^2` and `‖n‖ ≤ 1`. -/
theorem norm_normalFlux_sub_le {U B : Set E} {f : Fin d → E → E} {n : EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {w v : E} (hB : Convex ℝ B) (hU : IsOpen U) (hBU : B ⊆ U)
    (hf : ∀ r : Fin d, DifferentiableOn ℝ (f r) U) (hL0 : 0 ≤ L)
    (hL : ∀ u ∈ B, ∑ r : Fin d, ‖fderiv ℝ (f r) u‖ ^ 2 ≤ L ^ 2) (hn : ‖n‖ ≤ 1)
    (hw : w ∈ B) (hv : v ∈ B) :
    ‖normalFlux f n w - normalFlux f n v‖ ≤ L * ‖w - v‖ := by
  have hdiff : ∀ u ∈ B, ∀ r : Fin d, DifferentiableAt ℝ (f r) u := fun u hu r ↦
    (hf r).differentiableAt (hU.mem_nhds (hBU hu))
  exact hB.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu ↦ differentiableAt_normalFlux n (hdiff u hu))
    (fun u hu ↦ norm_fderiv_normalFlux_le (hdiff u hu) hL0 (hL u hu) hn) hv hw

/-- Componentwise Lipschitz bound `‖f r w - f r v‖ ≤ L * ‖w - v‖` on a convex set `B ⊆ U` under
the uniform Jacobian bound `∑ r, ‖Df_r(u)‖^2 ≤ L^2`. -/
theorem norm_flux_component_sub_le {U B : Set E} {f : Fin d → E → E} {L : ℝ} {w v : E}
    (hB : Convex ℝ B) (hU : IsOpen U) (hBU : B ⊆ U)
    (hf : ∀ r : Fin d, DifferentiableOn ℝ (f r) U) (hL0 : 0 ≤ L)
    (hL : ∀ u ∈ B, ∑ r : Fin d, ‖fderiv ℝ (f r) u‖ ^ 2 ≤ L ^ 2) (r : Fin d)
    (hw : w ∈ B) (hv : v ∈ B) :
    ‖f r w - f r v‖ ≤ L * ‖w - v‖ := by
  have hn : ‖EuclideanSpace.single r (1 : ℝ)‖ ≤ 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  simpa only [normalFlux_single] using norm_normalFlux_sub_le hB hU hBU hf hL0 hL hn hw hv

end NormalFluxCalculus

/-! ### Uniformly convex $C^2$ entropies and Bregman quadratic bounds -/

section UniformlyConvexEntropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly convex $C^2$ entropy predicate on a convex subset `B ⊆ U` of an open set `U`:
`η` is $C^2$ on `U`, `0 < μ ≤ ν`, and the second Fréchet derivative satisfies
`μ * ‖z‖^2 ≤ D²η(v)(z, z) ≤ ν * ‖z‖^2` for every `v ∈ B` and `z : E`. -/
def IsUniformlyConvexEntropyOn (U B : Set E) (η : E → ℝ) (μ ν : ℝ) : Prop :=
  IsOpen U ∧ Convex ℝ B ∧ B ⊆ U ∧ ContDiffOn ℝ 2 η U ∧ 0 < μ ∧ μ ≤ ν ∧
    ∀ v ∈ B, ∀ z : E,
      μ * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ η) v z z ∧
        fderiv ℝ (fderiv ℝ η) v z z ≤ ν * ‖z‖ ^ 2

@[simp, grind =]
theorem isUniformlyConvexEntropyOn_iff (U B : Set E) (η : E → ℝ) (μ ν : ℝ) :
    IsUniformlyConvexEntropyOn U B η μ ν ↔
      IsOpen U ∧ Convex ℝ B ∧ B ⊆ U ∧ ContDiffOn ℝ 2 η U ∧ 0 < μ ∧ μ ≤ ν ∧
        ∀ v ∈ B, ∀ z : E,
          μ * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ η) v z z ∧
            fderiv ℝ (fderiv ℝ η) v z z ≤ ν * ‖z‖ ^ 2 := Iff.rfl

namespace IsUniformlyConvexEntropyOn

variable {U B : Set E} {η : E → ℝ} {μ ν : ℝ}

theorem isOpen (h : IsUniformlyConvexEntropyOn U B η μ ν) : IsOpen U := h.1

theorem convex (h : IsUniformlyConvexEntropyOn U B η μ ν) : Convex ℝ B := h.2.1

theorem subset (h : IsUniformlyConvexEntropyOn U B η μ ν) : B ⊆ U := h.2.2.1

theorem contDiffOn (h : IsUniformlyConvexEntropyOn U B η μ ν) : ContDiffOn ℝ 2 η U :=
  h.2.2.2.1

theorem mu_pos (h : IsUniformlyConvexEntropyOn U B η μ ν) : 0 < μ := h.2.2.2.2.1

theorem mu_le_nu (h : IsUniformlyConvexEntropyOn U B η μ ν) : μ ≤ ν := h.2.2.2.2.2.1

theorem nu_pos (h : IsUniformlyConvexEntropyOn U B η μ ν) : 0 < ν :=
  h.mu_pos.trans_le h.mu_le_nu

theorem hessian_lower (h : IsUniformlyConvexEntropyOn U B η μ ν) {v : E} (hv : v ∈ B) (z : E) :
    μ * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ η) v z z := (h.2.2.2.2.2.2 v hv z).1

theorem hessian_upper (h : IsUniformlyConvexEntropyOn U B η μ ν) {v : E} (hv : v ∈ B) (z : E) :
    fderiv ℝ (fderiv ℝ η) v z z ≤ ν * ‖z‖ ^ 2 := (h.2.2.2.2.2.2 v hv z).2

theorem differentiableAt (h : IsUniformlyConvexEntropyOn U B η μ ν) {v : E} (hv : v ∈ B) :
    DifferentiableAt ℝ η v :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.subset hv))).differentiableAt two_ne_zero

theorem fderiv_differentiableAt (h : IsUniformlyConvexEntropyOn U B η μ ν) {v : E}
    (hv : v ∈ B) : DifferentiableAt ℝ (fderiv ℝ η) v :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.subset hv))).fderiv_right
    (m := (1 : ℕ∞)) (by norm_num)).differentiableAt one_ne_zero

theorem one_le_condRatio (h : IsUniformlyConvexEntropyOn U B η μ ν) : 1 ≤ ν / μ :=
  (one_le_div h.mu_pos).mpr h.mu_le_nu

/-- Operator-norm bound `‖fderiv ℝ (fderiv ℝ η) v‖ ≤ ν` for every `v ∈ B`, deduced from Schwarz
symmetry of the second Fréchet derivative and Cauchy–Schwarz for positive semidefinite symmetric
bilinear forms. -/
theorem norm_fderiv_fderiv_le (h : IsUniformlyConvexEntropyOn U B η μ ν) {v : E} (hv : v ∈ B) :
    ‖fderiv ℝ (fderiv ℝ η) v‖ ≤ ν := by
  have hsym : ∀ x y : E, fderiv ℝ (fderiv ℝ η) v x y = fderiv ℝ (fderiv ℝ η) v y x :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.subset hv))).isSymmSndFDerivAt
      (by simp)).eq
  set H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ η) v
  have hnn : ∀ z : E, 0 ≤ H z z := fun z ↦
    (mul_nonneg h.mu_pos.le (sq_nonneg ‖z‖)).trans (h.hessian_lower hv z)
  have hbilin : ∀ x y : E, |H x y| ≤ ν * ‖x‖ * ‖y‖ := fun x y ↦ by
    set a : ℝ := H y y
    set b : ℝ := H x y
    set c : ℝ := H x x
    have ha : 0 ≤ a := hnn y
    have hquad : ∀ s t : ℝ, 0 ≤ s ^ 2 * c + 2 * s * t * b + t ^ 2 * a := fun s t ↦ by
      have h0 : 0 ≤ H (s • x + t • y) (s • x + t • y) := hnn (s • x + t • y)
      have hexp :
          H (s • x + t • y) (s • x + t • y) = s ^ 2 * c + 2 * s * t * b + t ^ 2 * a := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym y x]
        dsimp only [a, b, c]
        ring
      linarith
    have hcs : b ^ 2 ≤ c * a := by
      by_cases ha0 : a = 0
      · have hb0 : b = 0 := by
          by_contra hb
          have hbad := hquad 1 (-(c + 1) / (2 * b))
          rw [ha0] at hbad
          have hsimp : (1 : ℝ) ^ 2 * c + 2 * 1 * (-(c + 1) / (2 * b)) * b +
              (-(c + 1) / (2 * b)) ^ 2 * 0 = -1 := by field_simp [hb]; ring
          linarith
        simp [hb0, ha0]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hstep := hquad a (-b)
        nlinarith [show a ^ 2 * c + 2 * a * (-b) * b + (-b) ^ 2 * a = a * (c * a - b ^ 2) by ring]
    have hca : c * a ≤ (ν * ‖x‖ * ‖y‖) ^ 2 := by
      have hmul := mul_le_mul (h.hessian_upper hv x) (h.hessian_upper hv y) ha
        (mul_nonneg h.nu_pos.le (sq_nonneg ‖x‖))
      calc c * a ≤ (ν * ‖x‖ ^ 2) * (ν * ‖y‖ ^ 2) := hmul
        _ = (ν * ‖x‖ * ‖y‖) ^ 2 := by ring
    exact abs_le_of_sq_le_sq (hcs.trans hca)
      (mul_nonneg (mul_nonneg h.nu_pos.le (norm_nonneg x)) (norm_nonneg y))
  refine ContinuousLinearMap.opNorm_le_bound H h.nu_pos.le fun x ↦
    ContinuousLinearMap.opNorm_le_bound (H x) (mul_nonneg h.nu_pos.le (norm_nonneg x)) fun y ↦ ?_
  rw [Real.norm_eq_abs]; exact hbilin x y

/-- Lipschitz continuity of `fderiv ℝ η` on `B` with constant `ν`. -/
theorem norm_fderiv_sub_le (h : IsUniformlyConvexEntropyOn U B η μ ν) {w v : E}
    (hw : w ∈ B) (hv : v ∈ B) :
    ‖fderiv ℝ η w - fderiv ℝ η v‖ ≤ ν * ‖w - v‖ :=
  h.convex.norm_image_sub_le_of_norm_fderiv_le (fun _ hu ↦ h.fderiv_differentiableAt hu)
    (fun _ hu ↦ h.norm_fderiv_fderiv_le hu) hv hw

private lemma fderiv_mono (h : IsUniformlyConvexEntropyOn U B η μ ν) {w v : E}
    (hw : w ∈ B) (hv : v ∈ B) :
    μ * ‖w - v‖ ^ 2 ≤ (fderiv ℝ η w - fderiv ℝ η v) (w - v) := by
  let γ : ℝ → E := AffineMap.lineMap v w
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) B := h.convex.mapsTo_lineMap hv hw
  let φ : ℝ → ℝ := fun t ↦ fderiv ℝ η (γ t) (w - v) - μ * t * ‖w - v‖ ^ 2
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (fderiv ℝ (fderiv ℝ η) (γ t) (w - v) (w - v) - μ * ‖w - v‖ ^ 2)
        (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hcomp := (h.fderiv_differentiableAt (hmaps ht)).hasFDerivAt.hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap hmaps
    have heval :=
      (ContinuousLinearMap.apply ℝ ℝ (w - v)).hasFDerivAt.comp_hasDerivWithinAt t hcomp
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * s * ‖w - v‖ ^ 2) (μ * ‖w - v‖ ^ 2) t := by
      convert (hasDerivAt_id t).const_mul (μ * ‖w - v‖ ^ 2) using 1
      · ext s; simp [id]; ring
      · ring
    exact heval.sub hlin.hasDerivWithinAt
  have hmono : MonotoneOn φ (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ sub_nonneg.mpr (h.hessian_lower (hmaps (interior_subset ht)) (w - v)))
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [φ, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_apply] at h01 ⊢
  linarith

/-- Every uniformly convex $C^2$ entropy on `B` is `μ`-strongly convex on `B`. -/
theorem strongConvexOn (h : IsUniformlyConvexEntropyOn U B η μ ν) : StrongConvexOn B μ η :=
  (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt h.convex
    (fun _ hu ↦ (h.differentiableAt hu).hasFDerivAt.hasFDerivWithinAt)).mpr
    (fun _ hw _ hv ↦ h.fderiv_mono hw hv)

/-- Every uniformly convex $C^2$ entropy on `B` is convex on `B`. -/
theorem convexOn (h : IsUniformlyConvexEntropyOn U B η μ ν) : ConvexOn ℝ B η :=
  (convexOn_iff_fderiv_mono_of_hasFDerivWithinAt h.convex
    (fun _ hu ↦ (h.differentiableAt hu).hasFDerivAt.hasFDerivWithinAt)).mpr
    (fun w hw v hv ↦ (mul_nonneg h.mu_pos.le (sq_nonneg ‖w - v‖)).trans (h.fderiv_mono hw hv))

/-- Lower quadratic Bregman bound `(μ / 2) * ‖w - v‖^2 ≤ bregmanDivergence η w v` on `B`. -/
theorem bregmanDivergence_ge (h : IsUniformlyConvexEntropyOn U B η μ ν) {w v : E}
    (hw : w ∈ B) (hv : v ∈ B) :
    (μ / 2) * ‖w - v‖ ^ 2 ≤ bregmanDivergence η w v := by
  have htan := (strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt h.convex
    (fun _ hu ↦ (h.differentiableAt hu).hasFDerivAt.hasFDerivWithinAt)).mp h.strongConvexOn
    w hw v hv
  rw [bregmanDivergence_def]; linarith

/-- Upper quadratic Bregman bound `bregmanDivergence η w v ≤ (ν / 2) * ‖w - v‖^2` on `B`. -/
theorem bregmanDivergence_le (h : IsUniformlyConvexEntropyOn U B η μ ν) {w v : E}
    (hw : w ∈ B) (hv : v ∈ B) :
    bregmanDivergence η w v ≤ (ν / 2) * ‖w - v‖ ^ 2 := by
  rw [bregmanDivergence_def]
  exact (abs_le.mp (abs_sub_sub_fderiv_le_of_norm_sub_le h.convex
    (fun _ hu ↦ (h.differentiableAt hu).hasFDerivAt.hasFDerivWithinAt)
    (fun _ hx _ hy ↦ h.norm_fderiv_sub_le hx hy) hw hv)).2

end IsUniformlyConvexEntropyOn
end UniformlyConvexEntropy

/-! ### Relative entropy flux and Lax–Friedrichs numerical entropy flux -/

section RelativeAndLaxFriedrichsEntropyFlux

section RelativeEntropyFluxDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relative entropy flux $q(w) - q(v) - D\eta(v)(f(w) - f(v))$ associated to an entropy `η`,
entropy flux `q`, and physical flux `f`. -/
noncomputable def relativeEntropyFlux (η q : E → ℝ) (f : E → E) (w v : E) : ℝ :=
  q w - q v - fderiv ℝ η v (f w - f v)

theorem relativeEntropyFlux_def (η q : E → ℝ) (f : E → E) (w v : E) :
    relativeEntropyFlux η q f w v = q w - q v - fderiv ℝ η v (f w - f v) := rfl

@[simp, grind =]
theorem relativeEntropyFlux_self (η q : E → ℝ) (f : E → E) (v : E) :
    relativeEntropyFlux η q f v v = 0 := by
  simp [relativeEntropyFlux_def]

/-- Negating both the physical flux and entropy flux negates `relativeEntropyFlux`. -/
theorem relativeEntropyFlux_neg (η q : E → ℝ) (f : E → E) (w v : E) :
    relativeEntropyFlux η (fun u ↦ -q u) (fun u ↦ -f u) w v =
      -relativeEntropyFlux η q f w v := by
  rw [relativeEntropyFlux_def, relativeEntropyFlux_def,
    show -f w - -f v = -(f w - f v) by abel, map_neg]
  ring

/-- Quadratic bound on `relativeEntropyFlux`: if `η` is a uniformly convex $C^2$ entropy on
`B ⊆ U` with upper Hessian constant `ν`, `(η, q)` is a first-order entropy pair for `f` on `U`,
and `‖fderiv ℝ f u‖ ≤ L` on `B`, then `|relativeEntropyFlux η q f w v| ≤ (ν * L / 2) * ‖w - v‖^2`
for all `w, v ∈ B`. -/
theorem abs_relativeEntropyFlux_le {U B : Set E} {η q : E → ℝ} {f : E → E} {μ ν L : ℝ}
    {w v : E} (hη : IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η q)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hw : w ∈ B) (hv : v ∈ B) :
    |relativeEntropyFlux η q f w v| ≤ (ν * L / 2) * ‖w - v‖ ^ 2 := by
  let γ : ℝ → E := AffineMap.lineMap v w
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) B := hη.convex.mapsTo_lineMap hv hw
  let ψ : ℝ → ℝ := fun t ↦ relativeEntropyFlux η q f (γ t) v
  let ψ' : ℝ → ℝ := fun t ↦
    (fderiv ℝ η (γ t) - fderiv ℝ η v) (fderiv ℝ f (γ t) (w - v))
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ (ψ' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hu : γ t ∈ U := hη.subset (hmaps ht)
    have hq_d := (((hpair.differentiableAt_entropyFlux hu).hasFDerivAt.hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap hmaps).sub_const (q v)
    have hf_d := (((hpair.differentiableAt_flux hu).hasFDerivAt.hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap hmaps).sub_const (f v)
    have hsub := hq_d.sub ((fderiv ℝ η v).hasFDerivAt.comp_hasDerivWithinAt t hf_d)
    rwa [show fderiv ℝ q (γ t) (w - v) - fderiv ℝ η v (fderiv ℝ f (γ t) (w - v)) = ψ' t by
      rw [hpair.fderiv_entropyFlux_eq hu (w - v)]; rfl] at hsub
  set C : ℝ := ν * L * ‖w - v‖ ^ 2
  have hψ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, |ψ' t| ≤ C * t := fun t ht ↦ by
    have hnorm_sub : ‖γ t - v‖ = t * ‖w - v‖ := by
      rw [show γ t - v = t • (w - v) by simp only [γ, AffineMap.lineMap_apply_module]; module,
        norm_smul, Real.norm_of_nonneg ht.1]
    have h1 :
        |ψ' t| ≤ ‖fderiv ℝ η (γ t) - fderiv ℝ η v‖ * ‖fderiv ℝ f (γ t) (w - v)‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖fderiv ℝ η (γ t) - fderiv ℝ η v‖ ≤ ν * (t * ‖w - v‖) := by
      simpa only [hnorm_sub] using hη.norm_fderiv_sub_le (hmaps ht) hv
    have h3 : ‖fderiv ℝ f (γ t) (w - v)‖ ≤ L * ‖w - v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hL (γ t) (hmaps ht)) (norm_nonneg _))
    calc |ψ' t| ≤ (ν * (t * ‖w - v‖)) * (L * ‖w - v‖) :=
          h1.trans (mul_le_mul h2 h3 (norm_nonneg _)
            (mul_nonneg hη.nu_pos.le (mul_nonneg ht.1 (norm_nonneg _))))
      _ = C * t := by dsimp only [C]; ring
  have hq_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (C / 2) * s ^ 2) (C * t) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul (C / 2)) using 1; push_cast; ring
  have hmono_sub : MonotoneOn (fun t ↦ (C / 2) * t ^ 2 - ψ t) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hq_d t).hasDerivWithinAt.sub (hψ_deriv t ht)).continuousWithinAt)
      (fun t ht ↦ ((hq_d t).hasDerivWithinAt.sub (hψ_deriv t (interior_subset ht))).mono
        interior_subset)
      (fun t ht ↦ by linarith [(abs_le.mp (hψ'_bound t (interior_subset ht))).2])
  have hmono_add : MonotoneOn (fun t ↦ (C / 2) * t ^ 2 + ψ t) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hq_d t).hasDerivWithinAt.add (hψ_deriv t ht)).continuousWithinAt)
      (fun t ht ↦ ((hq_d t).hasDerivWithinAt.add (hψ_deriv t (interior_subset ht))).mono
        interior_subset)
      (fun t ht ↦ by linarith [(abs_le.mp (hψ'_bound t (interior_subset ht))).1])
  have h1 := hmono_sub (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h2 := hmono_add (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    relativeEntropyFlux_self] at h1 h2
  have hC_half : C / 2 = (ν * L / 2) * ‖w - v‖ ^ 2 := by dsimp only [C]; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Relative entropy flux bound in terms of the Bregman divergence:
`|relativeEntropyFlux η q f w v| ≤ (ν / μ) * L * bregmanDivergence η w v`. -/
theorem abs_relativeEntropyFlux_le_bregman {U B : Set E} {η q : E → ℝ} {f : E → E}
    {μ ν L : ℝ} {w v : E} (hη : IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η q)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hw : w ∈ B) (hv : v ∈ B) :
    |relativeEntropyFlux η q f w v| ≤ (ν / μ) * L * bregmanDivergence η w v := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL w hw)
  have hquad := abs_relativeEntropyFlux_le hη hpair hL hw hv
  have hmul := mul_le_mul_of_nonneg_left (hη.bregmanDivergence_ge hw hv)
    (mul_nonneg (div_nonneg hη.nu_pos.le hη.mu_pos.le) hL0)
  have hEq : (ν / μ) * L * ((μ / 2) * ‖w - v‖ ^ 2) = (ν * L / 2) * ‖w - v‖ ^ 2 := by
    have hμ0 : μ ≠ 0 := hη.mu_pos.ne'; field_simp [hμ0]
  linarith

/-- Dissipation-dominated relative entropy flux bound: whenever `2 * (ν / μ) * L ≤ α`,
`|relativeEntropyFlux η q f w v| ≤ (α / 2) * bregmanDivergence η w v`. -/
theorem abs_relativeEntropyFlux_le_half_alpha_bregman {U B : Set E} {η q : E → ℝ} {f : E → E}
    {μ ν L α : ℝ} {w v : E} (hη : IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η q)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hα : 2 * (ν / μ) * L ≤ α)
    (hw : w ∈ B) (hv : v ∈ B) :
    |relativeEntropyFlux η q f w v| ≤ (α / 2) * bregmanDivergence η w v := by
  have hbreg_nn : 0 ≤ bregmanDivergence η w v :=
    (mul_nonneg (div_nonneg hη.mu_pos.le (by norm_num)) (sq_nonneg ‖w - v‖)).trans
      (hη.bregmanDivergence_ge hw hv)
  exact (abs_relativeEntropyFlux_le_bregman hη hpair hL hw hv).trans
    (mul_le_mul_of_nonneg_right (by linarith) hbreg_nn)
end RelativeEntropyFluxDef

section LaxFriedrichsEntropyFluxBasic
variable {E : Type*}

/-- Scalar Lax–Friedrichs numerical entropy flux
`Q_LF(w, v) = (1 / 2) * (q w + q v) - (α / 2) * (η v - η w)`. -/
noncomputable def laxFriedrichsEntropyFlux (η q : E → ℝ) (α : ℝ) (w v : E) : ℝ :=
  (1 / 2 : ℝ) * (q w + q v) - (α / 2) * (η v - η w)

theorem laxFriedrichsEntropyFlux_def (η q : E → ℝ) (α : ℝ) (w v : E) :
    laxFriedrichsEntropyFlux η q α w v =
      (1 / 2 : ℝ) * (q w + q v) - (α / 2) * (η v - η w) := rfl

@[simp, grind =]
theorem laxFriedrichsEntropyFlux_self (η q : E → ℝ) (α : ℝ) (u : E) :
    laxFriedrichsEntropyFlux η q α u u = q u := by
  rw [laxFriedrichsEntropyFlux_def]; ring

/-- Interface conservation of `laxFriedrichsEntropyFlux`: reversing the entropy flux sign and
swapping interface states negates the numerical entropy flux. -/
theorem laxFriedrichsEntropyFlux_conservation (η q : E → ℝ) (α : ℝ) (w v : E) :
    laxFriedrichsEntropyFlux η q α w v +
      laxFriedrichsEntropyFlux η (fun u ↦ -q u) α v w = 0 := by
  rw [laxFriedrichsEntropyFlux_def, laxFriedrichsEntropyFlux_def]; ring

/-- Multi-dimensional interface conservation for `laxFriedrichsEntropyFlux` evaluated on opposite
outward normal directions `n` and `-n`. -/
theorem laxFriedrichsEntropyFlux_normal_conservation {d : ℕ} (η : E → ℝ)
    (Q : Fin d → E → ℝ) (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) (w v : E) :
    laxFriedrichsEntropyFlux η (normalEntropyFlux Q n) α w v +
      laxFriedrichsEntropyFlux η (normalEntropyFlux Q (-n)) α v w = 0 := by
  rw [show normalEntropyFlux Q (-n) = fun u ↦ -normalEntropyFlux Q n u from
    funext fun u ↦ normalEntropyFlux_neg Q n u]
  exact laxFriedrichsEntropyFlux_conservation η (normalEntropyFlux Q n) α w v
end LaxFriedrichsEntropyFluxBasic

section LaxFriedrichsEntropyFluxAnalysis
variable {E : Type*} [NormedAddCommGroup E]

/-- Lipschitz continuity of `laxFriedrichsEntropyFlux` inherited from pointwise Lipschitz bounds on
`q` and `η`. -/
theorem abs_laxFriedrichsEntropyFlux_sub_le {η q : E → ℝ} {α Lq Lη : ℝ}
    {w₁ w₂ v₁ v₂ : E}
    (hq₁ : |q w₁ - q v₁| ≤ Lq * ‖w₁ - v₁‖)
    (hq₂ : |q w₂ - q v₂| ≤ Lq * ‖w₂ - v₂‖)
    (hη₁ : |η w₁ - η v₁| ≤ Lη * ‖w₁ - v₁‖)
    (hη₂ : |η w₂ - η v₂| ≤ Lη * ‖w₂ - v₂‖) :
    |laxFriedrichsEntropyFlux η q α w₁ w₂ - laxFriedrichsEntropyFlux η q α v₁ v₂| ≤
      ((Lq + |α| * Lη) / 2) * (‖w₁ - v₁‖ + ‖w₂ - v₂‖) := by
  rw [show laxFriedrichsEntropyFlux η q α w₁ w₂ - laxFriedrichsEntropyFlux η q α v₁ v₂ =
      (1 / 2 : ℝ) * ((q w₁ - q v₁) + (q w₂ - q v₂)) +
        (-(α / 2)) * ((η w₂ - η v₂) - (η w₁ - η v₁)) by
    rw [laxFriedrichsEntropyFlux_def, laxFriedrichsEntropyFlux_def]; ring]
  have htri := abs_add_le ((1 / 2 : ℝ) * ((q w₁ - q v₁) + (q w₂ - q v₂)))
    ((-(α / 2)) * ((η w₂ - η v₂) - (η w₁ - η v₁)))
  simp only [abs_mul, abs_neg, abs_div, abs_one,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  have h1 : |(q w₁ - q v₁) + (q w₂ - q v₂)| ≤ Lq * ‖w₁ - v₁‖ + Lq * ‖w₂ - v₂‖ :=
    (abs_add_le _ _).trans (add_le_add hq₁ hq₂)
  have h2 : |(η w₂ - η v₂) - (η w₁ - η v₁)| ≤ Lη * ‖w₂ - v₂‖ + Lη * ‖w₁ - v₁‖ :=
    (abs_sub _ _).trans (add_le_add hη₂ hη₁)
  calc |(1 / 2 : ℝ) * ((q w₁ - q v₁) + (q w₂ - q v₂)) +
          (-(α / 2)) * ((η w₂ - η v₂) - (η w₁ - η v₁))|
      ≤ (1 / 2 : ℝ) * |(q w₁ - q v₁) + (q w₂ - q v₂)| +
          (|α| / 2) * |(η w₂ - η v₂) - (η w₁ - η v₁)| := htri
    _ ≤ (1 / 2 : ℝ) * (Lq * ‖w₁ - v₁‖ + Lq * ‖w₂ - v₂‖) +
          (|α| / 2) * (Lη * ‖w₂ - v₂‖ + Lη * ‖w₁ - v₁‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg α) (by norm_num)))
    _ = ((Lq + |α| * Lη) / 2) * (‖w₁ - v₁‖ + ‖w₂ - v₂‖) := by ring
end LaxFriedrichsEntropyFluxAnalysis

section LaxFriedrichsEntropyBrackets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact relative-entropy splitting of the Lax–Friedrichs numerical entropy flux against a
reference state `v`: the relative numerical entropy flux decomposes into the difference of the
two symmetric dissipation--flux brackets in `w₁` and `w₂`. -/
theorem laxFriedrichsEntropyFlux_relative_split (η q : E → ℝ) (f : E → E) (α : ℝ)
    (w₁ w₂ v : E) :
    laxFriedrichsEntropyFlux η q α w₁ w₂ - q v -
        fderiv ℝ η v (FiniteVolume.laxFriedrichsFlux f α w₁ w₂ - f v) =
      (1 / 2 : ℝ) * (α * bregmanDivergence η w₁ v + relativeEntropyFlux η q f w₁ v) -
        (1 / 2 : ℝ) * (α * bregmanDivergence η w₂ v - relativeEntropyFlux η q f w₂ v) := by
  have hflux : FiniteVolume.laxFriedrichsFlux f α w₁ w₂ - f v =
      (1 / 2 : ℝ) • ((f w₁ - f v) + (f w₂ - f v) - α • ((w₂ - v) - (w₁ - v))) := by
    rw [FiniteVolume.laxFriedrichsFlux_def]; module
  rw [hflux, laxFriedrichsEntropyFlux_def, bregmanDivergence_def, bregmanDivergence_def,
    relativeEntropyFlux_def, relativeEntropyFlux_def]
  simp only [map_smul, map_sub, map_add, smul_eq_mul]
  ring

private lemma laxFriedrichs_bracket_bounds_aux {α μ ν D ψ nsq : ℝ}
    (hα : 0 ≤ α) (hge : (μ / 2) * nsq ≤ D) (hle : D ≤ (ν / 2) * nsq)
    (hψ : |ψ| ≤ (α / 2) * D) :
    (α * μ / 8) * nsq ≤ (1 / 2 : ℝ) * (α * D + ψ) ∧
      (1 / 2 : ℝ) * (α * D + ψ) ≤ (3 * α * ν / 8) * nsq := by
  have habs := abs_le.mp hψ
  have h1 : (α / 4) * ((μ / 2) * nsq) ≤ (α / 4) * D :=
    mul_le_mul_of_nonneg_left hge (by linarith)
  have h2 : (3 * α / 4) * D ≤ (3 * α / 4) * ((ν / 2) * nsq) :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Two-sided quadratic bounds on the additive Lax–Friedrichs relative-entropy bracket
`(1 / 2) * (α * D_η(w, v) + ψ(w, v))` under `2 * (ν / μ) * L ≤ α`. -/
theorem laxFriedrichs_entropy_bracket_add_bounds {U B : Set E} {η q : E → ℝ} {f : E → E}
    {μ ν L α : ℝ} {w v : E} (hη : IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η q)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hα : 2 * (ν / μ) * L ≤ α)
    (hw : w ∈ B) (hv : v ∈ B) :
    (α * μ / 8) * ‖w - v‖ ^ 2 ≤
        (1 / 2 : ℝ) * (α * bregmanDivergence η w v + relativeEntropyFlux η q f w v) ∧
      (1 / 2 : ℝ) * (α * bregmanDivergence η w v + relativeEntropyFlux η q f w v) ≤
        (3 * α * ν / 8) * ‖w - v‖ ^ 2 := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL w hw)
  have hα_nn : 0 ≤ α :=
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hη.nu_pos.le hη.mu_pos.le)) hL0).trans hα
  exact laxFriedrichs_bracket_bounds_aux hα_nn (hη.bregmanDivergence_ge hw hv)
    (hη.bregmanDivergence_le hw hv)
    (abs_relativeEntropyFlux_le_half_alpha_bregman hη hpair hL hα hw hv)

/-- Two-sided quadratic bounds on the subtractive Lax–Friedrichs relative-entropy bracket
`(1 / 2) * (α * D_η(w, v) - ψ(w, v))` under `2 * (ν / μ) * L ≤ α`. -/
theorem laxFriedrichs_entropy_bracket_sub_bounds {U B : Set E} {η q : E → ℝ} {f : E → E}
    {μ ν L α : ℝ} {w v : E} (hη : IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η q)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hα : 2 * (ν / μ) * L ≤ α)
    (hw : w ∈ B) (hv : v ∈ B) :
    (α * μ / 8) * ‖w - v‖ ^ 2 ≤
        (1 / 2 : ℝ) * (α * bregmanDivergence η w v - relativeEntropyFlux η q f w v) ∧
      (1 / 2 : ℝ) * (α * bregmanDivergence η w v - relativeEntropyFlux η q f w v) ≤
        (3 * α * ν / 8) * ‖w - v‖ ^ 2 := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL w hw)
  have hα_nn : 0 ≤ α :=
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hη.nu_pos.le hη.mu_pos.le)) hL0).trans hα
  simpa only [sub_eq_add_neg] using laxFriedrichs_bracket_bounds_aux hα_nn
    (hη.bregmanDivergence_ge hw hv) (hη.bregmanDivergence_le hw hv)
    (by rw [abs_neg]; exact abs_relativeEntropyFlux_le_half_alpha_bregman hη hpair hL hα hw hv)

/-- Quadratic stability bound for the global Lax–Friedrichs numerical flux difference: whenever
`0 ≤ L`, `2 * L ≤ α`, and `f` satisfies pointwise `L`-Lipschitz bounds at `w₁, w₂` relative to
`v`, `‖F_LF(w₁, w₂) - f(v)‖^2 ≤ (9 * α^2 / 8) * (‖w₁ - v‖^2 + ‖w₂ - v‖^2)`. -/
theorem norm_sq_laxFriedrichsFlux_sub_le {f : E → E} {L α : ℝ} {w₁ w₂ v : E}
    (hL0 : 0 ≤ L) (hα : 2 * L ≤ α)
    (hw₁ : ‖f w₁ - f v‖ ≤ L * ‖w₁ - v‖) (hw₂ : ‖f w₂ - f v‖ ≤ L * ‖w₂ - v‖) :
    ‖FiniteVolume.laxFriedrichsFlux f α w₁ w₂ - f v‖ ^ 2 ≤
      (9 * α ^ 2 / 8) * (‖w₁ - v‖ ^ 2 + ‖w₂ - v‖ ^ 2) := by
  have hα_nn : 0 ≤ α := by linarith
  have hnorm : ‖FiniteVolume.laxFriedrichsFlux f α w₁ w₂ - f v‖ ≤
      (3 * α / 4) * (‖w₁ - v‖ + ‖w₂ - v‖) := by
    rw [show FiniteVolume.laxFriedrichsFlux f α w₁ w₂ - f v =
        (1 / 2 : ℝ) • (((f w₁ - f v) + (f w₂ - f v)) + (α • (w₁ - v) - α • (w₂ - v))) by
      rw [FiniteVolume.laxFriedrichsFlux_def]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have htri1 := norm_add_le ((f w₁ - f v) + (f w₂ - f v)) (α • (w₁ - v) - α • (w₂ - v))
    have htri2 := norm_add_le (f w₁ - f v) (f w₂ - f v)
    have htri3 := norm_sub_le (α • (w₁ - v)) (α • (w₂ - v))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_nn] at htri3
    nlinarith [norm_nonneg (w₁ - v), norm_nonneg (w₂ - v)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have ham : (‖w₁ - v‖ + ‖w₂ - v‖) ^ 2 ≤ 2 * (‖w₁ - v‖ ^ 2 + ‖w₂ - v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖w₁ - v‖ - ‖w₂ - v‖)]
  calc ‖FiniteVolume.laxFriedrichsFlux f α w₁ w₂ - f v‖ ^ 2
      ≤ ((3 * α / 4) * (‖w₁ - v‖ + ‖w₂ - v‖)) ^ 2 := hsq
    _ = (9 * α ^ 2 / 16) * (‖w₁ - v‖ + ‖w₂ - v‖) ^ 2 := by ring
    _ ≤ (9 * α ^ 2 / 16) * (2 * (‖w₁ - v‖ ^ 2 + ‖w₂ - v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left ham (by positivity)
    _ = (9 * α ^ 2 / 8) * (‖w₁ - v‖ ^ 2 + ‖w₂ - v‖ ^ 2) := by ring
end LaxFriedrichsEntropyBrackets

end RelativeAndLaxFriedrichsEntropyFlux

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive non-vacuity witness: the squared-norm energy `u ↦ (1 / 2) * ‖u‖^2` on any real
inner product space `E` is a uniformly convex $C^2$ entropy on `Set.univ` with `μ = ν = 1`. -/
theorem isUniformlyConvexEntropyOn_half_norm_sq :
    IsUniformlyConvexEntropyOn (Set.univ : Set E) Set.univ
      (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) 1 1 := by
  have hcd : ContDiffOn ℝ 2 (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Set.univ := by
    rw [show (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) = fun u : E ↦ (1 / 2 : ℝ) * ⟪u, u⟫_ℝ from
      funext fun u ↦ by rw [real_inner_self_eq_norm_sq]]
    exact contDiffOn_const.mul (contDiff_id.inner ℝ contDiff_id).contDiffOn
  have hf1 : fderiv ℝ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) = fun y ↦ innerSL ℝ y :=
    funext fun y ↦ (hasFDerivAt_half_norm_sq y).fderiv
  refine ⟨isOpen_univ, convex_univ, Subset.rfl, hcd, zero_lt_one, le_rfl, fun v _ z ↦ ?_⟩
  rw [hf1, (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.fderiv,
    show (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) z z = ‖z‖ ^ 2 from real_inner_self_eq_norm_sq z, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Positive entropy-pair witness: for every scalar advection speed `c : ℝ`, the linear flux
`u ↦ c • u` and energy `(u ↦ (1 / 2) * ‖u‖^2, u ↦ c * ((1 / 2) * ‖u‖^2))` form a first-order
entropy--entropy flux pair on `Set.univ`. -/
theorem isSystemEntropyPairOn_smul_half_norm_sq (c : ℝ) :
    MeasureTheory.IsSystemEntropyPairOn (Set.univ : Set E) (fun u : E ↦ c • u)
      (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun u : E ↦ c * ((1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
  rw [MeasureTheory.isSystemEntropyPairOn_iff]
  intro u _
  have hf : HasFDerivAt (fun x : E ↦ c • x) (c • ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).const_smul c
  have hη := hasFDerivAt_half_norm_sq u
  have hq : HasFDerivAt (fun x : E ↦ c * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) (c • innerSL ℝ u) u :=
    hη.const_smul c
  refine ⟨hf.differentiableAt, hη.differentiableAt, hq.differentiableAt, fun v ↦ ?_⟩
  rw [hq.fderiv, hη.fderiv, hf.fderiv]
  simp only [smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_right, smul_eq_mul]

/-- Negative sharpness witness: on any nontrivial real inner product space `E`, the concave
quadratic potential `u ↦ -((1 / 2) * ‖u‖^2)` is never a uniformly convex entropy on `Set.univ`
for any `μ, ν : ℝ`. -/
theorem not_isUniformlyConvexEntropyOn_neg_half_norm_sq [Nontrivial E] (μ ν : ℝ) :
    ¬ IsUniformlyConvexEntropyOn (Set.univ : Set E) Set.univ
      (fun u : E ↦ -((1 / 2 : ℝ) * ‖u‖ ^ 2)) μ ν := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  have hf1 : fderiv ℝ (fun u : E ↦ -((1 / 2 : ℝ) * ‖u‖ ^ 2)) = fun y ↦ (-innerSL ℝ) y :=
    funext fun y ↦ (hasFDerivAt_half_norm_sq y).neg.fderiv
  have hlow := h.hessian_lower (Set.mem_univ (0 : E)) z
  rw [hf1, (-innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.fderiv,
    show (-innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) z z = -(‖z‖ ^ 2) by
      rw [neg_apply]; exact congrArg Neg.neg (real_inner_self_eq_norm_sq z)] at hlow
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  nlinarith [h.mu_pos]
end Witnesses

end NumericalAnalysis.DiscontinuousGalerkin
