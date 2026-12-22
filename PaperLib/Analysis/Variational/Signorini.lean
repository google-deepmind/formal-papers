/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Analysis.Variational.BilinearVariationalInequality

import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Frictionless Signorini Contact Elasticity via Hilbert Variational Inequalities

This module formalizes the weak variational inequality formulation and unconditional well-posedness
of the frictionless Signorini unilateral contact problem in isotropic linear elasticity over bounded
Lipschitz domains `Ω ⊆ ℝ^d` (`0 < d`), combining the clamped first Korn inequality and
mixed-Dirichlet Hooke–Lamé coercivity from
`PaperLib.Analysis.EllipticBoundarySystems.KornElasticity` with the abstract bilinear
Lions–Stampacchia theory from `PaperLib.Analysis.Variational.BilinearVariationalInequality`:

1. **Normal boundary trace operator (`PaperLib.PDE.normalBoundaryTraceL`)**: for a bounded Lipschitz
   domain `Ω ⊆ ℝ^d` (`0 < d`), boundary subset `Γ`, and measurable vector field `ν : ℝ^d → ℝ^d`
   uniformly bounded on `Γ` (`∀ x ∈ Γ, ‖ν x‖ ≤ M`), constructs the bounded linear normal trace map
   `SobolevH1Vec Ω →L[ℝ] Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict Γ)` sending `u` to
   `x ↦ ⟪(tr_Γ u)(x), ν(x)⟫_ℝ` with sharp componentwise-trace operator norm bound `≤ M`.
2. **Signorini unilateral contact sets (`PaperLib.PDE.signoriniAdmissibleSet`,
   `PaperLib.PDE.signoriniCone`)**: defines the admissible displacement subset of `H¹_{Γ₁}(Ω; ℝ^d)`
   satisfying the non-penetration inequality `(tr_{Γ₃} u) · ν ≤ g_a` almost everywhere on `Γ₃` for
   an arbitrary gap function `g_a : ℝ^d → ℝ` (requiring no integrability or measurability of `g_a`).
   Proves norm closedness via convergence in measure and a.e. subsequence extraction, convexity, and
   nonemptiness whenever `0 ≤ g_a` a.e. on `Γ₃`.
3. **Unconditional Signorini elasticity well-posedness, discretization, and stability**: proves
   existence and uniqueness of solutions to the Signorini elasticity variational inequality
   (`PaperLib.PDE.existsUnique_signoriniElasticity`,
   `PaperLib.PDE.existsUnique_signoriniElasticity_clamped`), equivalence with constrained Dirichlet
   elastic energy minimization (`PaperLib.PDE.signoriniElasticity_iff_isMinOn_dirichletEnergy`),
   conforming Galerkin discrete well-posedness (`PaperLib.PDE.existsUnique_signoriniDiscrete`), and
   two-solution monotonicity and Lipschitz continuous dependence on forcing
   (`PaperLib.PDE.signorini_energy_sub_le`, `PaperLib.PDE.signorini_diff_le`), all unconditionally
   under standard Lean axioms.
4. **Non-degenerate two-dimensional unit-ball witness (`B(0, 1) ⊆ ℝ²`)**: splits `∂B(0, 1)` into
   the left clamping semicircle `Γ₁ = {x ∈ S¹ | x₀ ≤ 0}` and right contact semicircle
   `Γ₃ = {x ∈ S¹ | 0 < x₀}` with outward unit normal `ν(x) = x` and gap `g_a = 1`, proves
   `σ_∂(Γ₁) > 0`, constructs explicit `W¹'²` fields establishing
   `{0} ⊊ signoriniAdmissibleSet ⊊ mixedDirichletSubmodule`, and instantiates
   `existsUnique_signoriniElasticity` with a provably nonzero forced contact displacement.

## Main definitions

* `PaperLib.PDE.normalDotLpL`: pointwise inner-product contraction on vector `L²` boundary fields.
* `PaperLib.PDE.normalBoundaryTraceL`: bounded linear normal boundary trace operator
  `H¹(Ω; ℝ^d) →L[ℝ] L²(Γ, σ_∂ ⌞ Γ)`.
* `PaperLib.PDE.signoriniAdmissibleSet`: admissible Signorini displacement set in `SobolevH1Vec Ω`.
* `PaperLib.PDE.signoriniCone`: admissible Signorini contact set inside `MixedDirichletH1Vec`.

## Main results

* `PaperLib.PDE.isFiniteMeasure_euclideanSurfaceMeasure_restrict`,
  `PaperLib.PDE.normalDotLpL_apply_ae`, `PaperLib.PDE.norm_normalDotLpL_le`,
  `PaperLib.PDE.normalBoundaryTraceL_apply_ae`, `PaperLib.PDE.normalBoundaryTraceL_apply_ae_inner`,
  `PaperLib.PDE.norm_normalBoundaryTraceL_apply_le`, `PaperLib.PDE.norm_normalBoundaryTraceL_le`,
  `PaperLib.PDE.normalBoundaryTraceL_ae_eq_of_continuousOn`: surface measure finiteness and normal
  boundary trace API.
* `PaperLib.PDE.mem_signoriniAdmissibleSet_iff`, `PaperLib.PDE.mem_signoriniCone_iff`,
  `PaperLib.PDE.isClosed_signoriniAdmissibleSet`, `PaperLib.PDE.isClosed_signoriniCone`,
  `PaperLib.PDE.convex_signoriniAdmissibleSet`, `PaperLib.PDE.convex_signoriniCone`,
  `PaperLib.PDE.zero_mem_signoriniAdmissibleSet`, `PaperLib.PDE.zero_mem_signoriniCone`,
  `PaperLib.PDE.smul_mem_signoriniCone_zero_of_nonneg`: topological and convex cone properties.
* `PaperLib.PDE.existsUnique_signoriniElasticity_clamped`,
  `PaperLib.PDE.existsUnique_signoriniElasticity`,
  `PaperLib.PDE.signoriniElasticity_iff_isMinOn_dirichletEnergy`,
  `PaperLib.PDE.existsUnique_signoriniDiscrete`,
  `PaperLib.PDE.signorini_energy_sub_le`, `PaperLib.PDE.signorini_diff_le`: unconditional
  well-posedness, energy minimization equivalence, conforming Galerkin discretization, and
  Lipschitz continuous dependence.
* `PaperLib.PDE.signoriniUnitBall_outwardNormal`,
  `PaperLib.PDE.signoriniUnitBall_surfaceMeasure_gamma1_pos`,
  `PaperLib.PDE.signoriniUnitBall_admissible_nonempty_nontrivial_strict`,
  `PaperLib.PDE.signoriniUnitBall_existsUnique_solvable`: concrete 2D unit-ball contact witness.

## References

* J.-L. Lions and G. Stampacchia, *Variational inequalities*, Comm. Pure Appl. Math. **20**
  (1967), no. 3, 493–519, DOI `10.1002/cpa.3160200302`.
* L. A. Caffarelli, *Further regularity for the Signorini problem*, Comm. Partial Differential
  Equations **4** (1979), no. 9, 1067–1075, DOI `10.1080/03605307908820119`.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Classics in Applied Mathematics **31**, SIAM, 2000,
  DOI `10.1137/1.9780898719451`.
* F. Ben Belgacem and Y. Renard, *Hybrid finite element methods for the Signorini problem*,
  Math. Comp. **72** (2003), no. 243, 1117–1145, DOI `10.1090/s0025-5718-03-01490-x`.
* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, DOI `10.1007/b97544`.
* Tameem Almani, Kundan Kumar, *Fixed stress splitting approach for contact problems in a porous
  medium*, arXiv:2407.13459 (2024) (source licensed under CC BY 4.0).

## Tags

Signorini contact problem, linear elasticity, normal boundary trace, variational inequality
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
  PaperLib.VariationalInequality
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.PDE

/-! ### Section 1: Finite Surface Measure and Normal Boundary Trace Operator -/

section NormalBoundaryTrace

/-- On any bounded Lipschitz domain `Ω ⊆ ℝ^d` and any boundary subset `Γ ⊆ ℝ^d`, the restricted
Euclidean surface measure `(euclideanSurfaceMeasure Ω).restrict Γ` is finite. -/
theorem isFiniteMeasure_euclideanSurfaceMeasure_restrict {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsFiniteMeasure ((euclideanSurfaceMeasure Ω).restrict Γ) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  calc euclideanSurfaceMeasure Ω Γ
      ≤ euclideanSurfaceMeasure Ω univ := measure_mono (subset_univ _)
    _ = euclideanSurfaceMeasure Ω (frontier Ω) := by
        rw [euclideanSurfaceMeasure_univ,
          euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    _ < ⊤ := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ

private lemma ae_restrict_norm_le_of_measurable {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν_meas : Measurable ν)
    {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M) :
    ∀ᵐ x ∂σ.restrict Γ, ‖ν x‖ ≤ M := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ¬ ‖ν x‖ ≤ M} :=
    (measurableSet_le hν_meas.norm measurable_const).compl
  rw [Measure.restrict_apply hmeas]
  have hempty : {x : EuclideanSpace ℝ (Fin d) | ¬ ‖ν x‖ ≤ M} ∩ Γ = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hx hmem ↦ hx (hν_bdd x hmem)
  rw [hempty, measure_empty]

private lemma memLp_normalDot {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν_meas : Measurable ν)
    {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M)
    (g : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (σ.restrict Γ))) :
    MemLp (fun x ↦ ∑ i : Fin d, g i x * ν x i) 2 (σ.restrict Γ) := by
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  have hmeas_i : AEStronglyMeasurable (fun x ↦ g i x * ν x i) (σ.restrict Γ) :=
    (Lp.aestronglyMeasurable (g i)).mul
      (((PiLp.continuous_apply 2 _ i).measurable.comp hν_meas).aestronglyMeasurable)
  have hbound_i : ∀ᵐ x ∂σ.restrict Γ, ‖g i x * ν x i‖ ≤ max M 0 * ‖g i x‖ := by
    filter_upwards [ae_restrict_norm_le_of_measurable σ Γ hν_meas hν_bdd] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hcoord : |ν x i| ≤ ‖ν x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ν x) i
    calc |g i x| * |ν x i|
        ≤ |g i x| * ‖ν x‖ := mul_le_mul_of_nonneg_left hcoord (abs_nonneg _)
      _ ≤ |g i x| * max M 0 := mul_le_mul_of_nonneg_left (hx.trans (le_max_left M 0)) (abs_nonneg _)
      _ = max M 0 * |g i x| := mul_comm _ _
  exact (Lp.memLp (g i)).of_le_mul hmeas_i hbound_i

private lemma norm_normalDotFun_le {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν_meas : Measurable ν)
    {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M)
    (g : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (σ.restrict Γ))) :
    ‖(memLp_normalDot σ Γ hν_meas hν_bdd g).toLp _‖ ≤ max M 0 * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_right M 0) (norm_nonneg g))
  rw [MemLp.norm_toLp_sq]
  have hae : (fun x ↦ ‖∑ i : Fin d, g i x * ν x i‖ ^ 2) ≤ᵐ[σ.restrict Γ]
      fun x ↦ (max M 0) ^ 2 * ∑ i : Fin d, ‖g i x‖ ^ 2 := by
    filter_upwards [ae_restrict_norm_le_of_measurable σ Γ hν_meas hν_bdd] with x hx
    have hcs : (∑ i : Fin d, g i x * ν x i) ^ 2 ≤
        (∑ i : Fin d, (g i x) ^ 2) * (∑ i : Fin d, (ν x i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ g i x) (fun i ↦ ν x i)
    have hνsq : ∑ i : Fin d, (ν x i) ^ 2 ≤ (max M 0) ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_max_left M 0)) 2
    have hgsq : ∑ i : Fin d, (g i x) ^ 2 = ∑ i : Fin d, ‖g i x‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [Real.norm_eq_abs, sq_abs]
    calc (∑ i : Fin d, g i x * ν x i) ^ 2
        ≤ (∑ i : Fin d, (g i x) ^ 2) * (∑ i : Fin d, (ν x i) ^ 2) := hcs
      _ ≤ (∑ i : Fin d, (g i x) ^ 2) * (max M 0) ^ 2 :=
          mul_le_mul_of_nonneg_left hνsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (max M 0) ^ 2 * ∑ i : Fin d, ‖g i x‖ ^ 2 := by rw [hgsq, mul_comm]
  have hintL : Integrable (fun x ↦ ‖∑ i : Fin d, g i x * ν x i‖ ^ 2) (σ.restrict Γ) :=
    (memLp_normalDot σ Γ hν_meas hν_bdd g).norm.integrable_sq
  have hintR_each : ∀ i : Fin d, Integrable (fun x ↦ ‖g i x‖ ^ 2) (σ.restrict Γ) := fun i ↦
    (Lp.memLp (g i)).norm.integrable_sq
  have hintR : Integrable (fun x ↦ (max M 0) ^ 2 * ∑ i : Fin d, ‖g i x‖ ^ 2) (σ.restrict Γ) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hintR_each i).const_mul ((max M 0) ^ 2)
  calc ∫ x, ‖∑ i : Fin d, g i x * ν x i‖ ^ 2 ∂σ.restrict Γ
      ≤ ∫ x, (max M 0) ^ 2 * ∑ i : Fin d, ‖g i x‖ ^ 2 ∂σ.restrict Γ :=
        integral_mono_ae hintL hintR hae
    _ = (max M 0) ^ 2 * ∫ x, ∑ i : Fin d, ‖g i x‖ ^ 2 ∂σ.restrict Γ :=
        integral_const_mul _ _
    _ = (max M 0) ^ 2 * ∑ i : Fin d, ∫ x, ‖g i x‖ ^ 2 ∂σ.restrict Γ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hintR_each i]
    _ = (max M 0) ^ 2 * ∑ i : Fin d, ‖g i‖ ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Lp.integral_norm_sq_eq_norm_sq (g i)
    _ = (max M 0) ^ 2 * ‖g‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    _ = (max M 0 * ‖g‖) ^ 2 := by ring

/-- Pointwise inner-product contraction operator `PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (σ.restrict Γ))
→L[ℝ] Lp ℝ 2 (σ.restrict Γ)` pairing a vector `L²` boundary field `g` with a bounded measurable
vector field `ν`. -/
def normalDotLpL {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (σ.restrict Γ)) →L[ℝ] Lp ℝ 2 (σ.restrict Γ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_normalDot σ Γ hν_meas hν_bdd g).toLp _
      map_add' := fun g h ↦ Lp.ext <| by
        filter_upwards [(memLp_normalDot σ Γ hν_meas hν_bdd (g + h)).coeFn_toLp,
          Lp.coeFn_add ((memLp_normalDot σ Γ hν_meas hν_bdd g).toLp _)
            ((memLp_normalDot σ Γ hν_meas hν_bdd h).toLp _),
          (memLp_normalDot σ Γ hν_meas hν_bdd g).coeFn_toLp,
          (memLp_normalDot σ Γ hν_meas hν_bdd h).coeFn_toLp,
          ae_all_iff.mpr fun i : Fin d ↦ Lp.coeFn_add (g i) (h i)]
          with x hsum_gh hadd hg hh hcomp
        rw [hsum_gh, hadd, Pi.add_apply, hg, hh, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (g + h) i = g i + h i from rfl, hcomp i, Pi.add_apply, add_mul]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(memLp_normalDot σ Γ hν_meas hν_bdd (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_normalDot σ Γ hν_meas hν_bdd g).toLp _),
          (memLp_normalDot σ Γ hν_meas hν_bdd g).coeFn_toLp,
          ae_all_iff.mpr fun i : Fin d ↦ Lp.coeFn_smul c (g i)]
          with x hcg hsmul hg hcomp
        rw [hcg, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (c • g) i = c • g i from rfl, hcomp i, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (max M 0) (norm_normalDotFun_le σ Γ hν_meas hν_bdd)

/-- Almost everywhere for `σ.restrict Γ`, `normalDotLpL σ Γ ν hν_meas hν_bdd g` equals
`x ↦ ∑ i : Fin d, g i x * ν x i`. -/
theorem normalDotLpL_apply_ae {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M)
    (g : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (σ.restrict Γ))) :
    normalDotLpL σ Γ ν hν_meas hν_bdd g =ᵐ[σ.restrict Γ] fun x ↦ ∑ i : Fin d, g i x * ν x i :=
  MemLp.coeFn_toLp (memLp_normalDot σ Γ hν_meas hν_bdd g)

/-- The operator norm of `PaperLib.PDE.normalDotLpL` is at most `M` when `0 ≤ M`. -/
theorem norm_normalDotLpL_le {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hM : 0 ≤ M) (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M) :
    ‖normalDotLpL σ Γ ν hν_meas hν_bdd‖ ≤ M := by
  rw [normalDotLpL]
  simpa only [max_eq_left hM] using
    LinearMap.mkContinuous_norm_le _ (le_max_right M 0) (norm_normalDotFun_le σ Γ hν_meas hν_bdd)

/-- **Normal boundary trace operator** `u ↦ ⟪tr_Γ(u), ν⟫_ℝ : H¹(Ω; ℝ^d) →L[ℝ] L²(Γ, σ_∂ ⌞ Γ)`
on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) for a measurable vector field `ν` uniformly
bounded by `M` on `Γ`. -/
def normalBoundaryTraceL {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M) :
    SobolevH1Vec Ω →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
  (normalDotLpL (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    Γ ν hν_meas hν_bdd).comp (vecPartialBoundaryTraceL hd hΩ Γ)

/-- Definitional unfolding of `PaperLib.PDE.normalBoundaryTraceL`. -/
theorem normalBoundaryTraceL_def {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M) :
    normalBoundaryTraceL hd hΩ Γ ν hν_meas hν_bdd =
      (normalDotLpL (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
        Γ ν hν_meas hν_bdd).comp (vecPartialBoundaryTraceL hd hΩ Γ) := by
  rfl

/-- Almost everywhere on `Γ` with respect to `σ_∂ ⌞ Γ`, `normalBoundaryTraceL` evaluates as the
coordinatewise dot product `∑ i, partialBoundaryTraceL hd hΩ Γ (u i) x * ν x i`. -/
theorem normalBoundaryTraceL_apply_ae {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M)
    (u : SobolevH1Vec Ω) :
    normalBoundaryTraceL hd hΩ Γ ν hν_meas hν_bdd u =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ ∑ i : Fin d, partialBoundaryTraceL hd hΩ Γ (u i) x * ν x i := by
  rw [normalBoundaryTraceL_def, ContinuousLinearMap.comp_apply]
  filter_upwards [normalDotLpL_apply_ae
    (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) Γ ν hν_meas hν_bdd
    (vecPartialBoundaryTraceL hd hΩ Γ u)] with x hx
  simpa only [vecPartialBoundaryTraceL_apply] using hx

/-- Almost everywhere on `Γ` with respect to `σ_∂ ⌞ Γ`, `normalBoundaryTraceL` equals the
Euclidean inner product `⟪(tr_Γ u)(x), ν(x)⟫_ℝ`. -/
theorem normalBoundaryTraceL_apply_ae_inner {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M)
    (u : SobolevH1Vec Ω) :
    normalBoundaryTraceL hd hΩ Γ ν hν_meas hν_bdd u =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ ⟪WithLp.toLp 2 (fun i : Fin d ↦ partialBoundaryTraceL hd hΩ Γ (u i) x), ν x⟫_ℝ := by
  filter_upwards [normalBoundaryTraceL_apply_ae hd hΩ Γ ν hν_meas hν_bdd u] with x hx
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Pointwise norm bound `‖normalBoundaryTraceL ... u‖ ≤ M * ‖vecPartialBoundaryTraceL hd hΩ Γ u‖`
for `0 ≤ M`. -/
theorem norm_normalBoundaryTraceL_apply_le {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hM : 0 ≤ M) (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M)
    (u : SobolevH1Vec Ω) :
    ‖normalBoundaryTraceL hd hΩ Γ ν hν_meas hν_bdd u‖ ≤
      M * ‖vecPartialBoundaryTraceL hd hΩ Γ u‖ := by
  rw [normalBoundaryTraceL_def, ContinuousLinearMap.comp_apply]
  have hop := (normalDotLpL (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    Γ ν hν_meas hν_bdd).le_opNorm (vecPartialBoundaryTraceL hd hΩ Γ u)
  exact hop.trans (mul_le_mul_of_nonneg_right
    (norm_normalDotLpL_le _ Γ ν hν_meas hM hν_bdd) (norm_nonneg _))

/-- Operator norm bound `‖normalBoundaryTraceL ...‖ ≤ M * ‖vecPartialBoundaryTraceL hd hΩ Γ‖`
for `0 ≤ M`. -/
theorem norm_normalBoundaryTraceL_le {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hM : 0 ≤ M) (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M) :
    ‖normalBoundaryTraceL hd hΩ Γ ν hν_meas hν_bdd‖ ≤
      M * ‖vecPartialBoundaryTraceL hd hΩ Γ‖ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hM (norm_nonneg (vecPartialBoundaryTraceL hd hΩ Γ))) fun u ↦
      ((norm_normalBoundaryTraceL_apply_le hd hΩ Γ ν hν_meas hM hν_bdd u).trans
        (mul_le_mul_of_nonneg_left ((vecPartialBoundaryTraceL hd hΩ Γ).le_opNorm u) hM)).trans_eq
        (mul_assoc _ _ _).symm

/-- If a vector field `u ∈ H¹(Ω; ℝ^d)` agrees componentwise a.e. on `Ω` with a continuous field
`f` on `closure Ω`, then `normalBoundaryTraceL` equals `x ↦ ⟪f x, ν x⟫_ℝ` a.e. on `Γ`. -/
theorem normalBoundaryTraceL_ae_eq_of_continuousOn {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ, ‖ν x‖ ≤ M)
    {u : SobolevH1Vec Ω} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : ∀ i : Fin d,
      W1p.value (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ f x i) :
    normalBoundaryTraceL hd hΩ Γ ν hν_meas hν_bdd u =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ ⟪f x, ν x⟫_ℝ := by
  have hcomp : ∀ i : Fin d,
      partialBoundaryTraceL hd hΩ Γ (u i) =ᵐ[
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
        fun x ↦ f x i := fun i ↦ by
    have hcont_i : ContinuousOn (fun x ↦ f x i) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousOn.comp hf (mapsTo_univ _ _)
    exact (partialBoundaryTraceL_ae_eq hd hΩ Γ (u i)).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hcont_i (hu i)))
  filter_upwards [normalBoundaryTraceL_apply_ae hd hΩ Γ ν hν_meas hν_bdd u,
    ae_all_iff.mpr hcomp] with x hx hx_comp
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx_comp i, mul_comm]

end NormalBoundaryTrace

/-! ### Section 2: Signorini Contact Admissible Sets and Cone Properties -/

section SignoriniAdmissible

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
  (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ M)
  (g_a : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Admissible displacement set in `SobolevH1Vec Ω` for frictionless Signorini contact with
Dirichlet clamping on `Γ₁` and unilateral normal non-penetration `(tr_{Γ₃} u) · ν ≤ g_a` a.e. on
`Γ₃` (requiring no measurability or integrability of the gap function `g_a`). -/
def signoriniAdmissibleSet : Set (SobolevH1Vec Ω) :=
  {u : SobolevH1Vec Ω |
    u ∈ mixedDirichletSubmodule hd hΩ Γ₁ ∧
    ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃),
      normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd u x ≤ g_a x}

/-- Definitional unfolding of `PaperLib.PDE.signoriniAdmissibleSet`. -/
lemma signoriniAdmissibleSet_def :
    signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a =
      {u : SobolevH1Vec Ω |
        u ∈ mixedDirichletSubmodule hd hΩ Γ₁ ∧
        ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃),
          normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd u x ≤ g_a x} := by
  rfl

/-- Membership characterization of `PaperLib.PDE.signoriniAdmissibleSet`. -/
@[grind =]
lemma mem_signoriniAdmissibleSet_iff (u : SobolevH1Vec Ω) :
    u ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a ↔
      u ∈ mixedDirichletSubmodule hd hΩ Γ₁ ∧
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃),
        normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd u x ≤ g_a x := by
  rfl

/-- Admissible Signorini contact set inside the clamped Hilbert space
`MixedDirichletH1Vec hd hΩ Γ₁`. -/
def signoriniCone : Set (MixedDirichletH1Vec hd hΩ Γ₁) :=
  {u : MixedDirichletH1Vec hd hΩ Γ₁ |
    (u : SobolevH1Vec Ω) ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a}

/-- Definitional unfolding of `PaperLib.PDE.signoriniCone`. -/
lemma signoriniCone_def :
    signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a =
      {u : MixedDirichletH1Vec hd hΩ Γ₁ |
        (u : SobolevH1Vec Ω) ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a} := by
  rfl

/-- Membership characterization of `PaperLib.PDE.signoriniCone`. -/
@[simp, grind =]
lemma mem_signoriniCone_iff (u : MixedDirichletH1Vec hd hΩ Γ₁) :
    u ∈ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a ↔
      (u : SobolevH1Vec Ω) ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a := by
  rfl

/-- **Norm closedness of `signoriniAdmissibleSet`**: proved via `L² →` convergence in measure and
a.e. subsequence extraction, requiring no measurability or integrability of `g_a`. -/
theorem isClosed_signoriniAdmissibleSet :
    IsClosed (signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) := by
  refine isSeqClosed_iff_isClosed.mp fun u u₀ hu hlim ↦ ?_
  have hu₀_dir : u₀ ∈ mixedDirichletSubmodule hd hΩ Γ₁ :=
    (isClosed_mixedDirichletSubmodule hd hΩ Γ₁).mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ (hu n).1)
  let T := normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd
  have hT_lim : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) :=
    (T.continuous.tendsto u₀).comp hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_lim).exists_seq_tendsto_ae
  have hφ_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃),
      ∀ k, T (u (φ k)) x ≤ g_a x :=
    ae_all_iff.mpr fun k ↦ (hu (φ k)).2
  refine ⟨hu₀_dir, ?_⟩
  filter_upwards [hφ_ae, hφ_le] with x hx_lim hx_le
  exact le_of_tendsto hx_lim (Eventually.of_forall hx_le)

/-- **Norm closedness of `signoriniCone`** in `MixedDirichletH1Vec hd hΩ Γ₁`. -/
theorem isClosed_signoriniCone :
    IsClosed (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) :=
  (isClosed_signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a).preimage
    continuous_subtypeVal

/-- **Convexity of `signoriniAdmissibleSet`** in `SobolevH1Vec Ω`. -/
theorem convex_signoriniAdmissibleSet :
    Convex ℝ (signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) := by
  intro u hu v hv a b ha hb hab
  refine ⟨(mixedDirichletSubmodule hd hΩ Γ₁).convex hu.1 hv.1 ha hb hab, ?_⟩
  let T := normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd
  have hlin : T (a • u + b • v) = a • T u + b • T v := by rw [map_add, map_smul, map_smul]
  rw [show normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd (a • u + b • v) = a • T u + b • T v
    from hlin]
  filter_upwards [Lp.coeFn_add (a • T u) (b • T v), Lp.coeFn_smul a (T u),
    Lp.coeFn_smul b (T v), hu.2, hv.2] with x hadd hxa hxb hux hvx
  rw [hadd, Pi.add_apply, hxa, hxb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * T u x + b * T v x
      ≤ a * g_a x + b * g_a x :=
        add_le_add (mul_le_mul_of_nonneg_left hux ha) (mul_le_mul_of_nonneg_left hvx hb)
    _ = (a + b) * g_a x := by ring
    _ = g_a x := by rw [hab, one_mul]

/-- **Convexity of `signoriniCone`** in `MixedDirichletH1Vec hd hΩ Γ₁`. -/
theorem convex_signoriniCone :
    Convex ℝ (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) :=
  fun _ hu _ hv _ _ ha hb hab ↦
    convex_signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a hu hv ha hb hab

/-- Whenever `0 ≤ g_a` a.e. on `Γ₃`, `0` belongs to `signoriniAdmissibleSet`. -/
theorem zero_mem_signoriniAdmissibleSet
    (hg : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃), 0 ≤ g_a x) :
    (0 : SobolevH1Vec Ω) ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a := by
  refine ⟨(mixedDirichletSubmodule hd hΩ Γ₁).zero_mem, ?_⟩
  have hzero : (normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd (0 : SobolevH1Vec Ω) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [hzero, hg] with x hx hgx
  rwa [hx, Pi.zero_apply]

/-- Whenever `0 ≤ g_a` a.e. on `Γ₃`, `0` belongs to `signoriniCone`. -/
theorem zero_mem_signoriniCone
    (hg : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃), 0 ≤ g_a x) :
    (0 : MixedDirichletH1Vec hd hΩ Γ₁) ∈ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a :=
  zero_mem_signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a hg

/-- When the contact gap vanishes (`g_a = 0`), `signoriniCone` is closed under nonnegative scalar
multiplication. -/
theorem smul_mem_signoriniCone_zero_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    {u : MixedDirichletH1Vec hd hΩ Γ₁}
    (hu : u ∈ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd (fun _ ↦ 0)) :
    c • u ∈ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd (fun _ ↦ 0) := by
  rw [mem_signoriniCone_iff, mem_signoriniAdmissibleSet_iff]
  refine ⟨(c • u).property, ?_⟩
  let T := normalBoundaryTraceL hd hΩ Γ₃ ν hν_meas hν_bdd
  have hsm : T (c • (u : SobolevH1Vec Ω)) = c • T (u : SobolevH1Vec Ω) := map_smul T c _
  change ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃),
    T (c • (u : SobolevH1Vec Ω)) x ≤ 0
  rw [hsm]
  filter_upwards [Lp.coeFn_smul c (T (u : SobolevH1Vec Ω)), hu.2] with x hxs hux
  rw [hxs, Pi.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc hux

end SignoriniAdmissible

/-! ### Section 3: Unconditional Signorini Elasticity Well-Posedness and Stability -/

section SignoriniWellPosedness

/-- **Unconditional Signorini Contact Elasticity Well-Posedness (Clamped Hilbert Form)**: on any
connected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), measurable clamping subset `Γ₁ ⊆ ∂Ω` of
positive surface measure `σ_∂(Γ₁) > 0`, contact boundary `Γ₃`, bounded measurable normal field `ν`,
nonnegative gap `0 ≤ g_a` a.e. on `Γ₃`, thermodynamic Lamé moduli `G > 0` and `2 G + d λ > 0`, and
any forcing `ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)`, there exists a unique
`u : MixedDirichletH1Vec hd hΩ Γ₁` solving `IsBilinVISolution (clampedElasticBilin ...)
(signoriniCone ...) ℓ u`. -/
theorem existsUnique_signoriniElasticity_clamped {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ M)
    {g_a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃), 0 ≤ g_a x)
    {G lam : ℝ} (hG : 0 < G) (hbulk : 0 < 2 * G + (d : ℝ) * lam)
    (ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)) :
    ∃! u : MixedDirichletH1Vec hd hΩ Γ₁,
      IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam)
        (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) ℓ u :=
  existsUnique_isBilinVISolution_of_isCoercive
    (isCoercive_clampedElasticBilin hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos hG hbulk)
    ⟨0, zero_mem_signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a hg_nonneg⟩
    (isClosed_signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a)
    (convex_signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a)
    ℓ

private lemma existsUnique_ambient_of_existsUnique_submodule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {B : E →L[ℝ] E →L[ℝ] ℝ} {BW : W →L[ℝ] W →L[ℝ] ℝ}
    (hBW : ∀ u v : W, BW u v = B (u : E) (v : E))
    {K : Set E} (hKW : K ⊆ (W : Set E)) {ℓ : StrongDual ℝ W}
    (hex : ∃! u : W, IsBilinVISolution BW {u : W | (u : E) ∈ K} ℓ u) :
    ∃! u ∈ K, ∀ v ∈ K, ∀ hvu : v - u ∈ W, ℓ ⟨v - u, hvu⟩ ≤ B u (v - u) := by
  obtain ⟨u, hu, huniq⟩ := hex
  refine ⟨(u : E), ⟨hu.mem, fun v hv hvu ↦ ?_⟩, fun w ⟨hw_mem, hw_ineq⟩ ↦ ?_⟩
  · have hineq := hu.ineq (v := (⟨v, hKW hv⟩ : W)) hv
    have hsub_eq : ((⟨v, hKW hv⟩ : W) - u) = (⟨v - (u : E), hvu⟩ : W) :=
      Subtype.ext (Submodule.coe_sub W _ _)
    rw [hsub_eq, hBW] at hineq
    exact hineq
  · have hw_sol : IsBilinVISolution BW {u : W | (u : E) ∈ K} ℓ (⟨w, hKW hw_mem⟩ : W) := by
      refine isBilinVISolution_iff.mpr ⟨hw_mem, fun v hv ↦ ?_⟩
      have hsub_mem : (v : E) - w ∈ W := W.sub_mem (hKW hv) (hKW hw_mem)
      have hsub_eq : (v - (⟨w, hKW hw_mem⟩ : W)) = (⟨(v : E) - w, hsub_mem⟩ : W) :=
        Subtype.ext (Submodule.coe_sub W _ _)
      rw [hsub_eq, hBW]
      exact hw_ineq (v : E) hv hsub_mem
    exact congrArg Subtype.val (huniq (⟨w, hKW hw_mem⟩ : W) hw_sol)

/-- **Unconditional Signorini Contact Elasticity Well-Posedness (`SobolevH1Vec` Form)**: under the
hypotheses of `existsUnique_signoriniElasticity_clamped`, there exists a unique displacement
`u ∈ signoriniAdmissibleSet ...` satisfying `ℓ ⟨v - u, hvu⟩ ≤ isotropicElasticBilin G lam u (v - u)`
for every `v ∈ signoriniAdmissibleSet ...`. -/
theorem existsUnique_signoriniElasticity {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ M)
    {g_a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃), 0 ≤ g_a x)
    {G lam : ℝ} (hG : 0 < G) (hbulk : 0 < 2 * G + (d : ℝ) * lam)
    (ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)) :
    ∃! u ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a,
      ∀ v ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a,
        ∀ hvu : v - u ∈ mixedDirichletSubmodule hd hΩ Γ₁,
          ℓ ⟨v - u, hvu⟩ ≤ isotropicElasticBilin G lam u (v - u) :=
  existsUnique_ambient_of_existsUnique_submodule
    (clampedElasticBilin_apply hd hΩ Γ₁ G lam)
    (fun _ hu ↦ ((mem_signoriniAdmissibleSet_iff ..).mp hu).1)
    (existsUnique_signoriniElasticity_clamped hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
      Γ₃ ν hν_meas hν_bdd hg_nonneg hG hbulk ℓ)

/-- **Energy minimization equivalence for frictionless Signorini elasticity**: for thermodynamic
Lamé parameters `G > 0` and `2 G + d λ > 0` on a connected bounded Lipschitz domain with
`σ_∂(Γ₁) > 0`, `u` solves the Signorini variational inequality if and only if `u ∈ signoriniCone`
minimizes the Hooke–Lamé elastic potential energy
`(clampedElasticBilin hd hΩ Γ₁ G lam).dirichletEnergy ℓ` over `signoriniCone`. -/
theorem signoriniElasticity_iff_isMinOn_dirichletEnergy {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ M)
    (g_a : EuclideanSpace ℝ (Fin d) → ℝ)
    {G lam : ℝ} (hG : 0 < G) (hbulk : 0 < 2 * G + (d : ℝ) * lam)
    (ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)) (u : MixedDirichletH1Vec hd hΩ Γ₁) :
    IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam)
        (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) ℓ u ↔
      u ∈ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a ∧
        IsMinOn ((clampedElasticBilin hd hΩ Γ₁ G lam).dirichletEnergy ℓ)
          (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) u :=
  isBilinVISolution_iff_isMinOn_dirichletEnergy
    (clampedElasticBilin_symm hd hΩ Γ₁ G lam)
    (isCoercive_clampedElasticBilin hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos hG hbulk).apply_self_nonneg
    (convex_signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) ℓ u

/-- **Conforming Galerkin discrete Signorini well-posedness**: for any nonempty closed convex
discrete admissible cone `K_h ⊆ signoriniCone ...` inside `MixedDirichletH1Vec hd hΩ Γ₁`, there
exists a unique discrete solution `u_h` of the Signorini variational inequality on `K_h`, and its
ambient embedding lies in `signoriniAdmissibleSet`. -/
theorem existsUnique_signoriniDiscrete {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ M)
    (g_a : EuclideanSpace ℝ (Fin d) → ℝ)
    {K_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    (hne : K_h.Nonempty) (hclosed : IsClosed K_h) (hconv : Convex ℝ K_h)
    (hsub : K_h ⊆ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a)
    {G lam : ℝ} (hG : 0 < G) (hbulk : 0 < 2 * G + (d : ℝ) * lam)
    (ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)) :
    ∃! u_h : MixedDirichletH1Vec hd hΩ Γ₁,
      IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam) K_h ℓ u_h ∧
        (u_h : SobolevH1Vec Ω) ∈ signoriniAdmissibleSet hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a := by
  obtain ⟨u_h, hu_h, huniq⟩ := existsUnique_isBilinVISolution_of_isCoercive
    (isCoercive_clampedElasticBilin hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos hG hbulk)
    hne hclosed hconv ℓ
  exact ⟨u_h, ⟨hu_h, hsub hu_h.mem⟩, fun v hv ↦ huniq v hv.1⟩

/-- **Signorini energy-monotonicity estimate**: any two Signorini solutions `u₁, u₂` for forcings
`ℓ₁, ℓ₂` satisfy `clampedElasticBilin ... (u₁ - u₂) (u₁ - u₂) ≤ (ℓ₁ - ℓ₂) (u₁ - u₂)`. -/
theorem signorini_energy_sub_le {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hν_meas : Measurable ν} {M : ℝ} {hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ M}
    {g_a : EuclideanSpace ℝ (Fin d) → ℝ} {G lam : ℝ}
    {ℓ₁ ℓ₂ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hu₁ : IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam)
      (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) ℓ₁ u₁)
    (hu₂ : IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam)
      (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) ℓ₂ u₂) :
    clampedElasticBilin hd hΩ Γ₁ G lam (u₁ - u₂) (u₁ - u₂) ≤ (ℓ₁ - ℓ₂) (u₁ - u₂) :=
  bilin_sub_le_of_isBilinVISolution hu₁ hu₂

/-- **Lipschitz stability of Signorini contact solutions**: there exists a uniform constant `C > 0`
(depending only on `Ω, Γ₁, G, λ`, independent of `Γ₃, ν, g_a, ℓ₁, ℓ₂`) such that any two
Signorini solutions `u₁, u₂` corresponding to forcings `ℓ₁, ℓ₂` satisfy
`‖u₁ - u₂‖ ≤ C * ‖ℓ₁ - ℓ₂‖`. -/
theorem signorini_diff_le {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    {G lam : ℝ} (hG : 0 < G) (hbulk : 0 < 2 * G + (d : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Γ₃ : Set (EuclideanSpace ℝ (Fin d))}
        {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        (hν_meas : Measurable ν) {M : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ M)
        (g_a : EuclideanSpace ℝ (Fin d) → ℝ)
        {ℓ₁ ℓ₂ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
        {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁},
        IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam)
          (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) ℓ₁ u₁ →
        IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam)
          (signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a) ℓ₂ u₂ →
        ‖u₁ - u₂‖ ≤ C * ‖ℓ₁ - ℓ₂‖ :=
  (exists_norm_sub_le_of_isCoercive
    (isCoercive_clampedElasticBilin hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos hG hbulk)).imp
    fun _ hC ↦ ⟨hC.1, fun {_ _} _ {_} _ _ {_ _ _ _} hu₁ hu₂ ↦ hC.2 hu₁ hu₂⟩

end SignoriniWellPosedness

/-! ### Section 4: Concrete Non-Degenerate 2D Unit-Ball Witness (`B(0, 1) ⊆ ℝ²`) -/

section UnitBallWitness

private abbrev signoriniUnitBall : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1, isOpen_ball⟩

private abbrev signoriniUnitBallGamma1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ sphere 0 1 | x 0 ≤ 0}

private abbrev signoriniUnitBallGamma3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ sphere 0 1 | 0 < x 0}

private lemma isBoundedLipschitzDomain_signoriniUnitBall :
    IsBoundedLipschitzDomain (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
    0).isBoundedLipschitzDomain

private lemma measurableSet_signoriniUnitBallGamma1 : MeasurableSet signoriniUnitBallGamma1 :=
  (isClosed_sphere.inter
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const)).measurableSet

private lemma signoriniUnitBallGamma1_subset_frontier :
    signoriniUnitBallGamma1 ⊆ frontier (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  change x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rw [frontier_ball 0 one_ne_zero]
  exact hx.1

/-- On the 2D unit ball `B(0, 1) ⊆ ℝ²`, the identity map `x ↦ x` is the outward unit normal field
along `∂B(0, 1)`. -/
theorem signoriniUnitBall_outwardNormal :
    IsBoundaryOutwardNormal (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) id := by
  simpa using isBoundaryOutwardNormal_ball (d := 2) one_pos (0 : EuclideanSpace ℝ (Fin 2))

/-- On the 2D unit ball `B(0, 1) ⊆ ℝ²`, the closed left semicircle
`Γ₁ = {x ∈ sphere 0 1 | x 0 ≤ 0}` has strictly positive surface measure `σ_∂(Γ₁) > 0`. -/
theorem signoriniUnitBall_surfaceMeasure_gamma1_pos :
    0 < euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      {x ∈ sphere 0 1 | x 0 ≤ 0} := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hGamma1_zero :
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) signoriniUnitBallGamma1 = 0 := by
    have hsub := signoriniUnitBallGamma1_subset_frontier
    have happ := euclideanSurfaceMeasure_apply (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      measurableSet_signoriniUnitBallGamma1
    rw [show signoriniUnitBallGamma1 ∩ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        signoriniUnitBallGamma1 from inter_eq_left.mpr hsub] at happ
    exact happ.symm.trans hzero
  have hneg_zero :
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (Neg.neg '' signoriniUnitBallGamma1) = 0 := by
    rw [(isometry_neg :
      Isometry (Neg.neg : EuclideanSpace ℝ (Fin 2) → _)).euclideanHausdorffMeasure_image,
      hGamma1_zero]
  have hcov : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
      signoriniUnitBallGamma1 ∪ (Neg.neg '' signoriniUnitBallGamma1) := by
    intro x hx
    rw [frontier_ball 0 one_ne_zero] at hx
    rcases le_or_gt (x 0) 0 with hx0 | hx0
    · exact Or.inl ⟨hx, hx0⟩
    · refine Or.inr ⟨-x, ⟨?_, ?_⟩, neg_neg x⟩
      · simpa [mem_sphere_zero_iff_norm] using hx
      · simp only [PiLp.neg_apply, neg_nonpos]; exact hx0.le
  have hfr_zero : euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0 := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    exact measure_mono_null hcov
      (le_antisymm ((measure_union_le _ _).trans (by rw [hGamma1_zero, hneg_zero, add_zero]))
        zero_le)
  exact (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    isBoundedLipschitzDomain_signoriniUnitBall ⟨0, mem_ball_self one_pos⟩).ne' hfr_zero

private noncomputable def unitBallPosX0W1p : W1p volume signoriniUnitBall 2 :=
  W1p.posPart ENNReal.ofNat_ne_top (coordW1pBall (1 : ℝ) (0 : Fin 2))

private lemma value_unitBallPosX0W1p_ae :
    W1p.value unitBallPosX0W1p =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      fun x ↦ max (x 0) 0 := by
  rw [unitBallPosX0W1p, W1p.value_posPart]
  filter_upwards [Lp.coeFn_posPart (W1p.value (coordW1pBall (1 : ℝ) (0 : Fin 2))),
    value_coordW1pBall_ae (1 : ℝ) (0 : Fin 2)] with x hx1 hx2
  rw [hx1, hx2]

private noncomputable def unitBallSignoriniWitnessVec : SobolevH1Vec signoriniUnitBall :=
  WithLp.toLp 2 ![unitBallPosX0W1p, (0 : W1p volume signoriniUnitBall 2)]

private lemma unitBallSignoriniWitnessVec_ne_zero : unitBallSignoriniWitnessVec ≠ 0 := by
  intro h0
  have hcomp : unitBallPosX0W1p = 0 := congrArg (fun v : SobolevH1Vec signoriniUnitBall ↦ v 0) h0
  have hae0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (x 0) 0) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] 0 := by
    have hv0 : W1p.value unitBallPosX0W1p = 0 := by
      rw [hcomp, map_zero]
    have hval := value_unitBallPosX0W1p_ae
    rw [hv0] at hval
    exact hval.symm.trans (Lp.coeFn_zero ℝ 2 _)
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | 0 < x 0}
  have hU_open : IsOpen U :=
    isOpen_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (![1 / 2, 0] : Fin 2 → ℝ), ?_, by change (0 : ℝ) < 1 / 2; norm_num⟩
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 / 2 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2
    norm_num
  have hU_pos : 0 < volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) U := by
    rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr inter_subset_left]
    exact hU_open.measure_pos volume hU_ne
  have hU_zero : volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) U = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0)
    have hpos : (0 : ℝ) < max (x 0) 0 := lt_max_of_lt_left hx.2
    simpa only [mem_ofPred_eq, Pi.zero_apply] using hpos.ne'
  exact hU_pos.ne' hU_zero

private lemma unitBallSignoriniWitnessVec_mem_dirichlet
    (hLip : IsBoundedLipschitzDomain (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2)))) :
    unitBallSignoriniWitnessVec ∈ mixedDirichletSubmodule zero_lt_two
      hLip signoriniUnitBallGamma1 := by
  rw [mem_mixedDirichletSubmodule_iff]
  refine PiLp.ext fun i ↦ ?_
  rw [vecPartialBoundaryTraceL_apply]
  fin_cases i
  · refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (x 0) 0)
        (closure (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.max continuous_const).continuousOn
    have h0 : unitBallSignoriniWitnessVec 0 = unitBallPosX0W1p := rfl
    have htr := (partialBoundaryTraceL_ae_eq zero_lt_two hLip signoriniUnitBallGamma1
      unitBallPosX0W1p).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two
        hLip hcont value_unitBallPosX0W1p_ae))
    filter_upwards [htr, ae_restrict_mem measurableSet_signoriniUnitBallGamma1] with x hx hxG
    rw [show unitBallSignoriniWitnessVec ⟨0, by norm_num⟩ = unitBallPosX0W1p from h0, hx,
      max_eq_right hxG.2]
    rfl
  · have h1 : unitBallSignoriniWitnessVec 1 = 0 := rfl
    dsimp only [Fin.isValue]
    change partialBoundaryTraceL zero_lt_two hLip signoriniUnitBallGamma1
      (unitBallSignoriniWitnessVec ⟨1, by norm_num⟩) = 0
    rw [show unitBallSignoriniWitnessVec ⟨1, by norm_num⟩ = 0 from h1, map_zero]

private lemma unitBallSignoriniWitnessVec_normalTrace_ae
    (hLip : IsBoundedLipschitzDomain (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2))))
    {M : ℝ} (hν_bdd : ∀ x ∈ signoriniUnitBallGamma3, ‖(id : EuclideanSpace ℝ (Fin 2) → _) x‖ ≤ M) :
    normalBoundaryTraceL zero_lt_two hLip
      signoriniUnitBallGamma3 id measurable_id hν_bdd
      unitBallSignoriniWitnessVec =ᵐ[
        (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).restrict
          signoriniUnitBallGamma3]
      fun x ↦ x 0 ^ 2 := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ max (x 0) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hf_cont : ContinuousOn f
      (closure (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.max continuous_const).smul
      continuous_const).continuousOn
  have hfu : ∀ i : Fin 2, W1p.value (unitBallSignoriniWitnessVec i) =ᵐ[
      volume.restrict (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ f x i := by
    intro i
    fin_cases i
    · have h0 : unitBallSignoriniWitnessVec 0 = unitBallPosX0W1p := rfl
      dsimp only [Fin.isValue]
      rw [show unitBallSignoriniWitnessVec ⟨0, by norm_num⟩ = unitBallPosX0W1p from h0]
      filter_upwards [value_unitBallPosX0W1p_ae] with x hx
      rw [hx]
      simp [f]
    · have h1 : unitBallSignoriniWitnessVec 1 = 0 := rfl
      dsimp only [Fin.isValue]
      rw [show unitBallSignoriniWitnessVec ⟨1, by norm_num⟩ = 0 from h1, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))] with x hx
      rw [hx]
      simp [f]
  have htr := normalBoundaryTraceL_ae_eq_of_continuousOn zero_lt_two
    hLip signoriniUnitBallGamma3 id measurable_id hν_bdd hf_cont hfu
  have hGamma3_meas : MeasurableSet signoriniUnitBallGamma3 :=
    isClosed_sphere.measurableSet.inter
      (measurableSet_lt measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
  filter_upwards [htr, ae_restrict_mem hGamma3_meas] with x hx hxG
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, f, PiLp.smul_apply,
    PiLp.single_apply, ite_true, ite_false, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    add_zero, id_eq, max_eq_left hxG.2.le, sq]

private lemma sphere_two_cap_pos :
    0 < (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
      {x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | (3 / 5 : ℝ) < x 0} := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ sphere 0 1 | (3 / 5 : ℝ) < x 0}
  rw [pos_iff_ne_zero]
  intro hA0
  let rot : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
      invFun := fun x ↦ WithLp.toLp 2 ![x 1, -x 0]
      left_inv := fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      right_inv := fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by
        fin_cases i
        · change -(x 1 + y 1) = -x 1 + -y 1; ring
        · change x 0 + y 0 = x 0 + y 0; rfl
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by
        fin_cases i
        · change -(c * x 1) = c * -x 1; ring
        · change c * x 0 = c * x 0; rfl
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        change (-x 1) ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2
        ring }
  have h1 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (Neg.neg '' A) = 0 := by
    rw [(isometry_neg :
      Isometry (Neg.neg : EuclideanSpace ℝ (Fin 2) → _)).euclideanHausdorffMeasure_image, hA0]
  have h2 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (rot '' A) = 0 := by
    rw [rot.isometry.euclideanHausdorffMeasure_image, hA0]
  have h3 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (rot.symm '' A) = 0 := by
    rw [rot.symm.isometry.euclideanHausdorffMeasure_image, hA0]
  have hcov : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
      A ∪ (Neg.neg '' A) ∪ (rot '' A) ∪ (rot.symm '' A) := by
    intro x hx
    rw [frontier_ball 0 one_ne_zero] at hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have hn : ‖x‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp hx, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
    by_cases h0p : (3 / 5 : ℝ) < x 0
    · exact Or.inl (Or.inl (Or.inl ⟨hx, h0p⟩))
    · by_cases h0n : (3 / 5 : ℝ) < -x 0
      · exact Or.inl (Or.inl (Or.inr ⟨-x, ⟨by simpa [mem_sphere_zero_iff_norm] using hx, h0n⟩,
          neg_neg x⟩))
      · by_cases h1p : (3 / 5 : ℝ) < x 1
        · refine Or.inl (Or.inr ⟨rot.symm x, ⟨?_, ?_⟩, rot.apply_symm_apply x⟩)
          · simpa [mem_sphere_zero_iff_norm] using hx
          · change (3 / 5 : ℝ) < x 1; exact h1p
        · by_cases h1n : (3 / 5 : ℝ) < -x 1
          · refine Or.inr ⟨rot x, ⟨?_, ?_⟩, rot.symm_apply_apply x⟩
            · simpa [mem_sphere_zero_iff_norm] using hx
            · change (3 / 5 : ℝ) < -x 1; exact h1n
          · exfalso
            have hx0_abs : |x 0| ≤ 3 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hx1_abs : |x 1| ≤ 3 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hx0_sq : x 0 ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
              rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx0_abs 2
            have hx1_sq : x 1 ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
              rw [← sq_abs (x 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hx1_abs 2
            linarith
  have hfr_zero : euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0 := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    have hU1 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (A ∪ (Neg.neg '' A)) = 0 :=
      le_antisymm ((measure_union_le A (Neg.neg '' A)).trans (by rw [hA0, h1, add_zero])) zero_le
    have hU2 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (A ∪ (Neg.neg '' A) ∪ (rot '' A)) = 0 :=
      le_antisymm ((measure_union_le _ (rot '' A)).trans (by rw [hU1, h2, add_zero])) zero_le
    have hunion : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (A ∪ (Neg.neg '' A) ∪ (rot '' A) ∪ (rot.symm '' A)) = 0 :=
      le_antisymm ((measure_union_le _ (rot.symm '' A)).trans (by rw [hU2, h3, add_zero])) zero_le
    exact measure_mono_null hcov hunion
  exact (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    isBoundedLipschitzDomain_signoriniUnitBall ⟨0, mem_ball_self one_pos⟩).ne' hfr_zero

private lemma unitBallSignoriniWitnessVec_mem_admissible
    (hLip : IsBoundedLipschitzDomain (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2))))
    {M : ℝ} (hν_bdd : ∀ x ∈ signoriniUnitBallGamma3, ‖(id : EuclideanSpace ℝ (Fin 2) → _) x‖ ≤ M) :
    unitBallSignoriniWitnessVec ∈
      signoriniAdmissibleSet zero_lt_two hLip signoriniUnitBallGamma1 signoriniUnitBallGamma3
        id measurable_id hν_bdd (fun _ ↦ 1) := by
  refine ⟨unitBallSignoriniWitnessVec_mem_dirichlet hLip, ?_⟩
  have hGamma3_meas : MeasurableSet signoriniUnitBallGamma3 :=
    isClosed_sphere.measurableSet.inter
      (measurableSet_lt measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
  filter_upwards [unitBallSignoriniWitnessVec_normalTrace_ae hLip hν_bdd,
    ae_restrict_mem hGamma3_meas] with x hx hxG
  rw [hx]
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxG.1
  have hx0_le : |x 0| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hx_norm] using PiLp.norm_apply_le x (0 : Fin 2)
  rw [← sq_abs (x 0)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hx0_le 2).trans_eq (one_pow 2)

/-- **Non-triviality and strict inclusion witness on `B(0, 1) ⊆ ℝ²`**: with clamping on
`Γ₁ = {x ∈ sphere 0 1 | x 0 ≤ 0}`, contact on `Γ₃ = {x ∈ sphere 0 1 | 0 < x 0}`, outward normal
`ν(x) = x`, and gap `g_a = 1`, `signoriniAdmissibleSet` contains a nonzero field `u₀` (so it is
not `{0}`) while `mixedDirichletSubmodule` contains a field `v₀` violating `v_ν ≤ 1` on `Γ₃` (so
`signoriniAdmissibleSet ⊊ mixedDirichletSubmodule`). -/
theorem signoriniUnitBall_admissible_nonempty_nontrivial_strict :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    let Γ₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ sphere 0 1 | x 0 ≤ 0}
    let Γ₃ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ sphere 0 1 | 0 < x 0}
    let hν_bdd : ∀ x ∈ Γ₃, ‖(id : EuclideanSpace ℝ (Fin 2) → _) x‖ ≤ (1 : ℝ) :=
      fun x hx ↦ by simpa [mem_sphere_zero_iff_norm] using hx.1.le
    ∃ u₀ v₀ : SobolevH1Vec Ω,
      u₀ ≠ 0 ∧
      u₀ ∈ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd (fun _ ↦ 1) ∧
      v₀ ∈ mixedDirichletSubmodule zero_lt_two hLip Γ₁ ∧
      v₀ ∉ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd (fun _ ↦ 1) := by
  intro Ω hLip Γ₁ Γ₃ hν_bdd
  let u₀ : SobolevH1Vec Ω := unitBallSignoriniWitnessVec
  let v₀ : SobolevH1Vec Ω := (4 : ℝ) • u₀
  have hu₀_dir : u₀ ∈ mixedDirichletSubmodule zero_lt_two hLip Γ₁ :=
    unitBallSignoriniWitnessVec_mem_dirichlet hLip
  have hu₀_adm : u₀ ∈ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd
      (fun _ ↦ 1) :=
    unitBallSignoriniWitnessVec_mem_admissible hLip hν_bdd
  have hv₀_dir : v₀ ∈ mixedDirichletSubmodule zero_lt_two hLip Γ₁ :=
    (mixedDirichletSubmodule zero_lt_two hLip Γ₁).smul_mem 4 hu₀_dir
  have hv₀_not_adm :
      v₀ ∉ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd (fun _ ↦ 1) := by
    intro hv₀
    let T := normalBoundaryTraceL zero_lt_two hLip Γ₃ id measurable_id hν_bdd
    have hsm : T v₀ = (4 : ℝ) • T u₀ := map_smul T 4 u₀
    have hae_v₀ : T v₀ =ᵐ[(euclideanSurfaceMeasure (ball 0 1)).restrict Γ₃]
        fun x ↦ 4 * x 0 ^ 2 := by
      rw [hsm]
      filter_upwards [Lp.coeFn_smul (4 : ℝ) (T u₀),
        unitBallSignoriniWitnessVec_normalTrace_ae hLip hν_bdd] with x hxs hxu
      rw [hxs, Pi.smul_apply, smul_eq_mul, hxu]
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ sphere 0 1 | (3 / 5 : ℝ) < x 0}
    have hA_sub : A ⊆ Γ₃ := fun x ⟨hxs, hx0⟩ ↦ ⟨hxs, by linarith⟩
    have hA_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (ball 0 1)).restrict A), 4 * x 0 ^ 2 ≤ 1 := by
      have hae_sub := ae_restrict_of_ae_restrict_of_subset hA_sub hv₀.2
      have hae_v₀_A := ae_restrict_of_ae_restrict_of_subset hA_sub hae_v₀
      filter_upwards [hae_sub, hae_v₀_A] with x h1 h2
      rwa [← h2]
    have hA_meas : MeasurableSet A :=
      isClosed_sphere.measurableSet.inter
        (measurableSet_lt measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
    have hA_null_res : (euclideanSurfaceMeasure (ball 0 1)).restrict A univ = 0 := by
      rw [Measure.restrict_apply_univ]
      have hA_eq : (euclideanSurfaceMeasure (ball 0 1)).restrict A A = 0 := by
        refine le_antisymm ?_ zero_le
        calc (euclideanSurfaceMeasure (ball 0 1)).restrict A A
            ≤ (euclideanSurfaceMeasure (ball 0 1)).restrict A
                {x | ¬ 4 * x 0 ^ 2 ≤ (1 : ℝ)} :=
              measure_mono fun x ⟨_, hx0⟩ ↦ by
                simp only [mem_ofPred_eq, not_le]
                nlinarith
          _ = 0 := ae_iff.mp hA_le
      rwa [Measure.restrict_apply_self] at hA_eq
    have hA_zero : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) A = 0 := by
      have h1 := hA_null_res
      rw [Measure.restrict_apply_univ, euclideanSurfaceMeasure_apply _ hA_meas] at h1
      have hA_fr : A ⊆ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        intro x hx
        rw [frontier_ball 0 one_ne_zero]
        exact hx.1
      rwa [inter_eq_left.mpr hA_fr] at h1
    exact sphere_two_cap_pos.ne' hA_zero
  exact ⟨u₀, v₀, unitBallSignoriniWitnessVec_ne_zero, hu₀_adm, hv₀_dir, hv₀_not_adm⟩

private lemma unitBall_forall_sol_aux
    (hLip : IsBoundedLipschitzDomain (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2))))
    (hν_bdd : ∀ x ∈ signoriniUnitBallGamma3,
      ‖(id : EuclideanSpace ℝ (Fin 2) → _) x‖ ≤ (1 : ℝ))
    {G lam : ℝ} (hG : 0 < G) (hbulk : 0 < 2 * G + 2 * lam)
    (ℓ : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hLip signoriniUnitBallGamma1)) :
    ∃! u ∈ signoriniAdmissibleSet zero_lt_two hLip signoriniUnitBallGamma1
        signoriniUnitBallGamma3 id measurable_id hν_bdd (fun _ ↦ 1),
      ∀ v ∈ signoriniAdmissibleSet zero_lt_two hLip signoriniUnitBallGamma1
          signoriniUnitBallGamma3 id measurable_id hν_bdd (fun _ ↦ 1),
        ∀ hvu : v - u ∈ mixedDirichletSubmodule zero_lt_two hLip signoriniUnitBallGamma1,
          ℓ ⟨v - u, hvu⟩ ≤ isotropicElasticBilin G lam u (v - u) := by
  have hconn : IsConnected (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball 0 1).isConnected ⟨0, mem_ball_self one_pos⟩
  have hg : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2)))).restrict signoriniUnitBallGamma3),
      (0 : ℝ) ≤ 1 :=
    Eventually.of_forall fun _ ↦ zero_le_one
  exact existsUnique_signoriniElasticity zero_lt_two hLip hconn
    measurableSet_signoriniUnitBallGamma1 signoriniUnitBallGamma1_subset_frontier
    signoriniUnitBall_surfaceMeasure_gamma1_pos signoriniUnitBallGamma3 id measurable_id hν_bdd hg
    hG (by exact_mod_cast hbulk) ℓ

private lemma exists_nonzero_of_existsUnique_ambient_vi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {B : E →L[ℝ] E →L[ℝ] ℝ} {K : Set E}
    (hKW : K ⊆ (W : Set E)) (hB0 : ∀ v : E, B 0 v = 0)
    {u₀ : E} (hu₀_K : u₀ ∈ K) (hu₀_ne : u₀ ≠ 0)
    (hsol : ∀ ℓ : StrongDual ℝ W,
      ∃! u ∈ K, ∀ v ∈ K, ∀ hvu : v - u ∈ W, ℓ ⟨v - u, hvu⟩ ≤ B u (v - u)) :
    ∃ ℓ : StrongDual ℝ W,
      ∃ u ∈ K, u ≠ 0 ∧ ∀ v ∈ K, ∀ hvu : v - u ∈ W, ℓ ⟨v - u, hvu⟩ ≤ B u (v - u) := by
  let ℓ₀ : StrongDual ℝ W := (innerSL ℝ u₀).comp W.subtypeL
  obtain ⟨u, ⟨hu_K, hu_vi⟩, -⟩ := hsol ℓ₀
  refine ⟨ℓ₀, u, hu_K, ?_, hu_vi⟩
  intro hu0
  subst hu0
  have hu₀_sub_W : u₀ - 0 ∈ W := by rw [sub_zero]; exact hKW hu₀_K
  have htest := hu_vi u₀ hu₀_K hu₀_sub_W
  have hval : ℓ₀ ⟨u₀ - 0, hu₀_sub_W⟩ = ‖u₀‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.coe_mk,
      innerSL_apply_apply, sub_zero, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  rw [hval, hB0] at htest
  linarith

private lemma unitBall_nonzero_sol_aux
    (hLip : IsBoundedLipschitzDomain (signoriniUnitBall : Set (EuclideanSpace ℝ (Fin 2))))
    (hν_bdd : ∀ x ∈ signoriniUnitBallGamma3,
      ‖(id : EuclideanSpace ℝ (Fin 2) → _) x‖ ≤ (1 : ℝ)) :
    ∃ ℓ : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hLip signoriniUnitBallGamma1),
      ∃ u ∈ signoriniAdmissibleSet zero_lt_two hLip signoriniUnitBallGamma1
          signoriniUnitBallGamma3 id measurable_id hν_bdd (fun _ ↦ 1),
        u ≠ 0 ∧
        ∀ v ∈ signoriniAdmissibleSet zero_lt_two hLip signoriniUnitBallGamma1
            signoriniUnitBallGamma3 id measurable_id hν_bdd (fun _ ↦ 1),
          ∀ hvu : v - u ∈ mixedDirichletSubmodule zero_lt_two hLip signoriniUnitBallGamma1,
            ℓ ⟨v - u, hvu⟩ ≤ isotropicElasticBilin 1 1 u (v - u) :=
  exists_nonzero_of_existsUnique_ambient_vi
    (fun _ hu ↦ ((mem_signoriniAdmissibleSet_iff ..).mp hu).1)
    (fun v ↦ by simp)
    (unitBallSignoriniWitnessVec_mem_admissible hLip hν_bdd)
    unitBallSignoriniWitnessVec_ne_zero
    (fun ℓ ↦ unitBall_forall_sol_aux hLip hν_bdd one_pos (by norm_num) ℓ)

/-- **Instantiation of `existsUnique_signoriniElasticity` on `B(0, 1) ⊆ ℝ²`**: for any
thermodynamic Lamé moduli `G > 0` and `2 G + 2 λ > 0`, the mixed Dirichlet–Signorini contact
problem on `B(0, 1)` with clamping on `Γ₁ = {x ∈ sphere 0 1 | x 0 ≤ 0}`, contact on
`Γ₃ = {x ∈ sphere 0 1 | 0 < x 0}`, outward normal `ν(x) = x`, and unit gap `g_a = 1` admits a
unique solution for every forcing `ℓ`, and there exists an explicit forcing yielding a nonzero
contact displacement `u ≠ 0`. -/
theorem signoriniUnitBall_existsUnique_solvable :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    let Γ₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ sphere 0 1 | x 0 ≤ 0}
    let Γ₃ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ sphere 0 1 | 0 < x 0}
    let hν_bdd : ∀ x ∈ Γ₃, ‖(id : EuclideanSpace ℝ (Fin 2) → _) x‖ ≤ (1 : ℝ) :=
      fun x hx ↦ by simpa [mem_sphere_zero_iff_norm] using hx.1.le
    (∀ {G lam : ℝ}, 0 < G → 0 < 2 * G + 2 * lam →
      ∀ ℓ : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hLip Γ₁),
        ∃! u ∈ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd
            (fun _ ↦ 1),
          ∀ v ∈ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd
              (fun _ ↦ 1),
            ∀ hvu : v - u ∈ mixedDirichletSubmodule zero_lt_two hLip Γ₁,
              ℓ ⟨v - u, hvu⟩ ≤ isotropicElasticBilin G lam u (v - u)) ∧
      ∃ ℓ : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hLip Γ₁),
        ∃ u ∈ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd (fun _ ↦ 1),
          u ≠ 0 ∧
          ∀ v ∈ signoriniAdmissibleSet zero_lt_two hLip Γ₁ Γ₃ id measurable_id hν_bdd
              (fun _ ↦ 1),
            ∀ hvu : v - u ∈ mixedDirichletSubmodule zero_lt_two hLip Γ₁,
              ℓ ⟨v - u, hvu⟩ ≤ isotropicElasticBilin 1 1 u (v - u) := by
  intro Ω hLip Γ₁ Γ₃ hν_bdd
  exact ⟨fun hG hbulk ℓ ↦ unitBall_forall_sol_aux hLip hν_bdd hG hbulk ℓ,
    unitBall_nonzero_sol_aux hLip hν_bdd⟩

end UnitBallWitness

end PaperLib.PDE

end
