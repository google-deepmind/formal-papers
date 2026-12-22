module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.Flow
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Compact Invariant Zero Loci, Global Flows, Limit Cycles, and Planar Equilibria

When a $C^1$ vector field $v : \mathbb{R}^n \to \mathbb{R}^n$ on Euclidean space
`EuclideanSpace ℝ (Fin n)` admits a $C^1$ scalar function $F : \mathbb{R}^n \to \mathbb{R}$ and a
continuous cofactor $K : \mathbb{R}^n \to \mathbb{R}$ satisfying
$\mathrm{d}F_x(v(x)) = K(x) F(x)$, trajectories starting on the zero locus
$S = \{x \in \mathbb{R}^n \mid F(x) = 0\}$ remain in $S$ on their entire open convex time domain.
When $S$ is compact, truncating $v$ outside a neighborhood of $S$ yields unique global integral
curves on $\mathbb{R}$ for all initial points in $S$ and a bundled continuous flow on $S$.

We formulate equilibria, global integral curves in $S$, periodic orbits, limit cycles, and orbital
stability predicates intrinsically on `EuclideanSpace ℝ (Fin n)`, bridge them to the induced flow
on $S$, prove the periodic orbit criterion for $L$-periodic $C^1$ immersions tangent to $v$, and
establish the Dumortier–Llibre–Artés determinant–trace classification and degenerate trichotomy for
planar equilibria.

## Main declarations

* `PaperLib.Dynamics.apply_eq_exp_integral_mul_of_fderiv_eq_mul`,
  `PaperLib.Dynamics.apply_eq_zero_of_fderiv_eq_mul_of_hasDerivAt`,
  `PaperLib.Dynamics.apply_eq_zero_of_fderiv_eq_mul_global`,
  `PaperLib.Dynamics.existsUnique_global_integral_curve_of_isCompact_zeroLocus`,
  `PaperLib.Dynamics.compactZeroLocusFlow`,
  `PaperLib.Dynamics.coe_compactZeroLocusFlow_apply`,
  `PaperLib.Dynamics.hasDerivAt_coe_compactZeroLocusFlow`,
  `PaperLib.Dynamics.deriv_coe_compactZeroLocusFlow`,
  `PaperLib.Dynamics.eq_compactZeroLocusFlow`,
  `PaperLib.Dynamics.forall_compactZeroLocusFlow_eq_self_iff`:
  integrating-factor trajectory invariance on open convex intervals, global existence and ambient
  uniqueness on compact cofactor-invariant zero loci, and the induced bundled flow on $S$.
* `PaperLib.Dynamics.IsSingularPt`, `PaperLib.Dynamics.singularPtSet`,
  `PaperLib.Dynamics.IsGlobalIntegralCurveIn`, `PaperLib.Dynamics.IsPeriodicOrbitIn`,
  `PaperLib.Dynamics.IsPeriodicOrbitIn.nonempty`,
  `PaperLib.Dynamics.IsPeriodicOrbitIn.forall_ne_zero`,
  `PaperLib.Dynamics.IsLimitCycleIn`, `PaperLib.Dynamics.IsOrbitallyStableIn`,
  `PaperLib.Dynamics.IsOrbitallyAsymptoticallyStableIn`,
  `PaperLib.Dynamics.IsOrbitallyUnstableIn`,
  `PaperLib.Dynamics.isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow`,
  `PaperLib.Dynamics.existsUnique_isGlobalIntegralCurveIn_zeroLocus`,
  `PaperLib.Dynamics.isPeriodicOrbitIn_zeroLocus_iff_compactZeroLocusFlow`,
  `PaperLib.Dynamics.isOrbitallyStableIn_zeroLocus_iff_compactZeroLocusFlow`,
  `PaperLib.Dynamics.isOrbitallyAsymptoticallyStableIn_zeroLocus_iff_compactZeroLocusFlow`:
  equilibria, periodic orbits, limit cycles, orbital stability predicates, and flow equivalences.
* `PaperLib.Dynamics.isPeriodicOrbitIn_range_iff_forall_ne_zero`: periodic orbit characterization
  for $L$-periodic $C^1$ immersions everywhere tangent to $v$ in a compact cofactor-invariant zero
  locus.
* `PaperLib.Dynamics.planarFieldJacobian`, `PaperLib.Dynamics.planarDiv`,
  `PaperLib.Dynamics.planarComplexCharPoly`, `PaperLib.Dynamics.IsHyperbolicPlanarEq`,
  `PaperLib.Dynamics.IsSemiHyperbolicPlanarEq`, `PaperLib.Dynamics.IsNilpotentPlanarEq`,
  `PaperLib.Dynamics.IsLinearlyZeroPlanarEq`, `PaperLib.Dynamics.planarComplexCharPoly_eq`,
  `PaperLib.Dynamics.isRoot_zero_planarComplexCharPoly_iff`,
  `PaperLib.Dynamics.isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero`,
  `PaperLib.Dynamics.isNilpotentPlanarEq_iff_det_eq_zero_and_planarDiv_eq_zero_and_ne_zero`,
  `PaperLib.Dynamics.not_isHyperbolicPlanarEq_of_det_eq_zero`,
  `PaperLib.Dynamics.planar_equilibrium_degenerate_trichotomy`: planar Jacobian matrix, divergence,
  complex characteristic polynomial, guarded equilibrium types, and the determinant–trace
  classification and degenerate trichotomy.
* `PaperLib.Dynamics.planarCirclePoly`, `PaperLib.Dynamics.planarRotationField`,
  `PaperLib.Dynamics.planarUnitCircleImmersion`,
  `PaperLib.Dynamics.isCompact_zeroLocus_planarCirclePoly`,
  `PaperLib.Dynamics.isPeriodicOrbitIn_planarRotationField_unitCircle`,
  `PaperLib.Dynamics.planarHyperbolicField`, `PaperLib.Dynamics.planarSemiHyperbolicField`,
  `PaperLib.Dynamics.planarNilpotentField`, `PaperLib.Dynamics.planarLinearlyZeroField`,
  `PaperLib.Dynamics.isHyperbolicPlanarEq_planarHyperbolicField_zero`,
  `PaperLib.Dynamics.isSemiHyperbolicPlanarEq_planarSemiHyperbolicField_zero`,
  `PaperLib.Dynamics.isNilpotentPlanarEq_planarNilpotentField_zero`,
  `PaperLib.Dynamics.isLinearlyZeroPlanarEq_planarLinearlyZeroField_zero`: concrete Euclidean
  benchmark witnesses.

## References

* F. Dumortier, J. Llibre, and J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Universitext, Springer, 2006, DOI `10.1007/978-3-540-32902-2`.
* Y.-Q. Ye, *Theory of Limit Cycles*, Translations of Mathematical Monographs, American
  Mathematical Society, 2009, DOI `10.1090/mmono/066`.
* L. Perko, *Differential Equations and Dynamical Systems*, Texts in Applied Mathematics,
  Springer, 2001, DOI `10.1007/978-1-4613-0003-8`.
* Supriyo Jana, *Characterization and dynamics of certain classes of polynomial vector fields on
  the torus*, arXiv:2401.07843 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace PaperLib.Dynamics

/-! ### 1. Trajectory invariance and global flows on compact cofactor-invariant zero loci -/

section ZeroLocusFlow

variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {F K : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Integrating-factor evolution law along an integral curve on an open convex time interval: if
`F` is $C^1$, `K` is continuous, and `fderiv ℝ F x (v x) = K x * F x` everywhere, then any curve
`γ` solving `γ' = v ∘ γ` on an open convex set `I ⊆ ℝ` satisfies
`F (γ t) = exp (∫ s in t₀..t, K (γ s)) * F (γ t₀)` for all `t₀, t ∈ I`. -/
theorem apply_eq_exp_integral_mul_of_fderiv_eq_mul (hF : ContDiff ℝ 1 F) (hK : Continuous K)
    (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ t ∈ I, HasDerivAt γ (v (γ t)) t) {t : ℝ} (ht : t ∈ I) :
    F (γ t) = Real.exp (∫ s in t₀..t, K (γ s)) * F (γ t₀) := by
  have hκ_cont : ContinuousOn (fun s ↦ K (γ s)) I :=
    hK.comp_continuousOn fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  let A : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, K (γ u)
  let w : ℝ → ℝ := fun s ↦ Real.exp (-A s) * F (γ s)
  have hw_deriv : ∀ s ∈ I, HasDerivAt w 0 s := by
    intro s hs
    have hsub : uIcc t₀ s ⊆ I := hI_conv.ordConnected.uIcc_subset ht₀ hs
    have hint : IntervalIntegrable (fun u ↦ K (γ u)) MeasureTheory.volume t₀ s :=
      (hκ_cont.mono hsub).intervalIntegrable
    have hκ_at : ContinuousAt (fun u ↦ K (γ u)) s :=
      hK.continuousAt.comp (hγ s hs).continuousAt
    have hA : HasDerivAt A (K (γ s)) s :=
      intervalIntegral.integral_hasDerivAt_right hint
        (hκ_cont.stronglyMeasurableAtFilter hI_open s hs) hκ_at
    have hFγ : HasDerivAt (fun u ↦ F (γ u)) (K (γ s) * F (γ s)) s := by
      have hdF := (hF.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s hs)
      simpa [Function.comp_def, hcof (γ s)] using hdF
    exact (hA.neg.exp.mul hFγ).congr_deriv (by ring)
  have hw_diff : DifferentiableOn ℝ w I :=
    fun s hs ↦ (hw_deriv s hs).differentiableAt.differentiableWithinAt
  have hconst : w t = w t₀ :=
    hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected hw_diff
      (fun s hs ↦ (hw_deriv s hs).deriv) ht ht₀
  have hAt₀ : A t₀ = 0 := intervalIntegral.integral_same
  have hwt₀ : w t₀ = F (γ t₀) := by simp [w, hAt₀]
  have hwt : Real.exp (A t) * w t = F (γ t) := by
    simp only [w, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [← hwt, hconst, hwt₀]

/-- Trajectory invariance for a cofactor-invariant real zero locus (without compactness): if `F` is
$C^1$, `K` is continuous, and `fderiv ℝ F x (v x) = K x * F x` for all `x`, then any curve `γ`
solving `γ' = v ∘ γ` on an open convex set `I ⊆ ℝ` with `F (γ t₀) = 0` at some `t₀ ∈ I` satisfies
`F (γ t) = 0` for every `t ∈ I`. -/
theorem apply_eq_zero_of_fderiv_eq_mul_of_hasDerivAt (hF : ContDiff ℝ 1 F) (hK : Continuous K)
    (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ t ∈ I, HasDerivAt γ (v (γ t)) t) (hγ₀ : F (γ t₀) = 0) {t : ℝ} (ht : t ∈ I) :
    F (γ t) = 0 := by
  rw [apply_eq_exp_integral_mul_of_fderiv_eq_mul hF hK hcof hI_open hI_conv ht₀ hγ ht, hγ₀,
    mul_zero]

/-- Global-time trajectory invariance for a cofactor-invariant real zero locus: if `γ` solves
`γ' = v ∘ γ` on all of `ℝ` and `F (γ t₀) = 0`, then `F (γ t) = 0` for all `t : ℝ`. -/
theorem apply_eq_zero_of_fderiv_eq_mul_global (hF : ContDiff ℝ 1 F) (hK : Continuous K)
    (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x) {t₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) (hγ₀ : F (γ t₀) = 0) (t : ℝ) :
    F (γ t) = 0 :=
  apply_eq_zero_of_fderiv_eq_mul_of_hasDerivAt hF hK hcof isOpen_univ convex_univ (mem_univ t₀)
    (fun s _ ↦ hγ s) hγ₀ (mem_univ t)

private theorem exists_lipschitz_truncation_zeroLocus (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ≥0)
      (hw : LipschitzWith L w),
      (∀ x ∈ {y : EuclideanSpace ℝ (Fin n) | F y = 0}, w x = v x) ∧
        IsInvariant (TauCeti.flowOfLipschitz w hw) {y : EuclideanSpace ℝ (Fin n) | F y = 0} := by
  obtain ⟨ψ, hψ, -, hψ_one, hψ_cpt, -⟩ := hS.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ ψ y • v y
  let K' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ y * K y
  obtain ⟨L, hw_lip⟩ :=
    ((hψ.of_le (by simp)).smul hv).lipschitzWith_of_hasCompactSupport hψ_cpt.smul_right one_ne_zero
  have hw_eq : ∀ x ∈ {y : EuclideanSpace ℝ (Fin n) | F y = 0}, w x = v x := fun x hx ↦ by
    have hx1 : ψ x = 1 := interior_subset (hψ_one hx)
    simp [w, hx1]
  have hcof' : ∀ y, fderiv ℝ F y (w y) = K' y * F y := fun y ↦ by
    simp only [w, K', map_smul, smul_eq_mul, hcof y]; ring
  refine ⟨w, L, hw_lip, hw_eq, fun t x hx ↦ ?_⟩
  have hγ0 : F (TauCeti.flowOfLipschitz w hw_lip 0 x) = 0 := by
    rw [Flow.map_zero_apply]; exact hx
  exact apply_eq_zero_of_fderiv_eq_mul_global hF (hψ.continuous.mul hK) hcof'
    (TauCeti.hasDerivAt_flowOfLipschitz hw_lip x) hγ0 t

/-- The global continuous flow induced on a compact cofactor-invariant real zero locus
`{x : EuclideanSpace ℝ (Fin n) | F x = 0}` by a $C^1$ ambient vector field `v`. -/
noncomputable def compactZeroLocusFlow (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    Flow ℝ {x : EuclideanSpace ℝ (Fin n) | F x = 0} :=
  let h := exists_lipschitz_truncation_zeroLocus hv hF hK hcof hS
  (TauCeti.flowOfLipschitz h.choose h.choose_spec.choose_spec.choose).restrict
    h.choose_spec.choose_spec.choose_spec.2

/-- Time-zero identity for `compactZeroLocusFlow` viewed in `EuclideanSpace ℝ (Fin n)`. -/
@[grind =]
theorem coe_compactZeroLocusFlow_zero (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    (x : {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    ((compactZeroLocusFlow hv hF hK hcof hS 0 x :
      {x : EuclideanSpace ℝ (Fin n) | F x = 0}) : EuclideanSpace ℝ (Fin n)) = x := by
  rw [Flow.map_zero_apply]

/-- Semigroup flow law for `compactZeroLocusFlow` viewed in `EuclideanSpace ℝ (Fin n)`. -/
theorem coe_compactZeroLocusFlow_add (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0}) (s t : ℝ)
    (x : {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    ((compactZeroLocusFlow hv hF hK hcof hS (s + t) x :
      {x : EuclideanSpace ℝ (Fin n) | F x = 0}) : EuclideanSpace ℝ (Fin n)) =
      (compactZeroLocusFlow hv hF hK hcof hS s
        (compactZeroLocusFlow hv hF hK hcof hS t x) : EuclideanSpace ℝ (Fin n)) := by
  rw [Flow.map_add]

/-- Every point along a `compactZeroLocusFlow` trajectory remains in `{x | F x = 0}`. -/
theorem apply_coe_compactZeroLocusFlow (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0}) (t : ℝ)
    (x : {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    F (compactZeroLocusFlow hv hF hK hcof hS t x : EuclideanSpace ℝ (Fin n)) = 0 :=
  (compactZeroLocusFlow hv hF hK hcof hS t x).property

/-- Every trajectory of `compactZeroLocusFlow`, viewed in `EuclideanSpace ℝ (Fin n)`, solves the
autonomous differential equation `γ' = v ∘ γ` for all `t : ℝ`. -/
theorem hasDerivAt_coe_compactZeroLocusFlow (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    (x : {x : EuclideanSpace ℝ (Fin n) | F x = 0}) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (compactZeroLocusFlow hv hF hK hcof hS s x : EuclideanSpace ℝ (Fin n)))
      (v (compactZeroLocusFlow hv hF hK hcof hS t x)) t := by
  let h := exists_lipschitz_truncation_zeroLocus hv hF hK hcof hS
  let hw := h.choose_spec.choose_spec.choose
  have hw_eq := h.choose_spec.choose_spec.choose_spec.1
  have h_inv := h.choose_spec.choose_spec.choose_spec.2
  change HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz h.choose hw s x.val)
    (v (TauCeti.flowOfLipschitz h.choose hw t x.val)) t
  rw [← hw_eq _ (h_inv t x.property)]
  exact TauCeti.hasDerivAt_flowOfLipschitz hw x.val t

/-- The time derivative of any trajectory of `compactZeroLocusFlow` equals `v` evaluated along the
trajectory. -/
theorem deriv_coe_compactZeroLocusFlow (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    (x : {x : EuclideanSpace ℝ (Fin n) | F x = 0}) (t : ℝ) :
    deriv (fun s ↦ (compactZeroLocusFlow hv hF hK hcof hS s x : EuclideanSpace ℝ (Fin n))) t =
      v (compactZeroLocusFlow hv hF hK hcof hS t x) :=
  (hasDerivAt_coe_compactZeroLocusFlow hv hF hK hcof hS x t).deriv

/-- Every ambient global solution `γ : ℝ → EuclideanSpace ℝ (Fin n)` of `γ' = v ∘ γ` starting on
the compact zero locus `{x | F x = 0}` coincides with the trajectory of `compactZeroLocusFlow`. -/
theorem eq_compactZeroLocusFlow (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    (hγ₀ : γ 0 ∈ {x : EuclideanSpace ℝ (Fin n) | F x = 0}) (t : ℝ) :
    γ t = (compactZeroLocusFlow hv hF hK hcof hS t ⟨γ 0, hγ₀⟩ : EuclideanSpace ℝ (Fin n)) := by
  let h := exists_lipschitz_truncation_zeroLocus hv hF hK hcof hS
  let hw := h.choose_spec.choose_spec.choose
  have hw_eq := h.choose_spec.choose_spec.choose_spec.1
  have hγw : ∀ s, HasDerivAt γ (h.choose (γ s)) s := fun s ↦ by
    rw [hw_eq (γ s) (apply_eq_zero_of_fderiv_eq_mul_global hF hK hcof hγ hγ₀ s)]
    exact hγ s
  exact TauCeti.eq_flowOfLipschitz hw hγw t

/-- Global existence, ambient uniqueness, and zero-locus invariance on a compact cofactor-invariant
zero locus: for every `x ∈ {x | F x = 0}`, there exists a unique curve
`γ : ℝ → EuclideanSpace ℝ (Fin n)` satisfying `γ 0 = x` and `∀ t, HasDerivAt γ (v (γ t)) t`;
moreover, every such curve satisfies `∀ t, F (γ t) = 0`. -/
theorem existsUnique_global_integral_curve_of_isCompact_zeroLocus (hv : ContDiff ℝ 1 v)
    (hF : ContDiff ℝ 1 F) (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    (∃! γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n),
        γ 0 = x → (∀ t, HasDerivAt γ (v (γ t)) t) → ∀ t, F (γ t) = 0 := by
  refine ⟨⟨fun t ↦ (compactZeroLocusFlow hv hF hK hcof hS t ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)),
    ⟨coe_compactZeroLocusFlow_zero hv hF hK hcof hS ⟨x, hx⟩,
      hasDerivAt_coe_compactZeroLocusFlow hv hF hK hcof hS ⟨x, hx⟩⟩, ?_⟩,
    fun γ hγ0 hγ t ↦ apply_eq_zero_of_fderiv_eq_mul_global hF hK hcof hγ (hγ0.symm ▸ hx) t⟩
  rintro β ⟨hβ0, hβ⟩
  funext t
  have hβ_eq := eq_compactZeroLocusFlow hv hF hK hcof hS hβ (hβ0.symm ▸ hx) t
  have hpt : (⟨β 0, hβ0.symm ▸ hx⟩ : {y : EuclideanSpace ℝ (Fin n) | F y = 0}) = ⟨x, hx⟩ :=
    Subtype.ext hβ0
  rwa [hpt] at hβ_eq

/-- Evaluating `compactZeroLocusFlow` at `(t, x)` coincides in `EuclideanSpace ℝ (Fin n)` with the
unique ambient global integral curve starting at `x`. -/
theorem coe_compactZeroLocusFlow_apply (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0}) (t : ℝ)
    (x : {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    ((compactZeroLocusFlow hv hF hK hcof hS t x :
      {x : EuclideanSpace ℝ (Fin n) | F x = 0}) : EuclideanSpace ℝ (Fin n)) =
      (existsUnique_global_integral_curve_of_isCompact_zeroLocus hv hF hK hcof hS
        x.property).1.choose
        t := by
  obtain ⟨h0, hderiv⟩ :=
    (existsUnique_global_integral_curve_of_isCompact_zeroLocus hv hF hK hcof hS
      x.property).1.choose_spec.1
  have heq := eq_compactZeroLocusFlow hv hF hK hcof hS hderiv (h0.symm ▸ x.property) t
  have hpt : (⟨_, h0.symm ▸ x.property⟩ : {y : EuclideanSpace ℝ (Fin n) | F y = 0}) = x :=
    Subtype.ext h0
  rw [hpt] at heq
  exact heq.symm

/-- The rest points of `compactZeroLocusFlow` are precisely the equilibria of `v` in the zero
locus `{x | F x = 0}`. -/
theorem forall_compactZeroLocusFlow_eq_self_iff (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    (x : {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    (∀ t, compactZeroLocusFlow hv hF hK hcof hS t x = x) ↔ v x = 0 := by
  refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · have h1 := hasDerivAt_coe_compactZeroLocusFlow hv hF hK hcof hS x 0
    have h2 : HasDerivAt
        (fun s ↦ (compactZeroLocusFlow hv hF hK hcof hS s x : EuclideanSpace ℝ (Fin n))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (x : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq
        (.of_forall fun s ↦ congrArg Subtype.val (h s))
    have h3 := h1.unique h2
    rwa [h 0] at h3
  · apply Subtype.ext
    have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (x : EuclideanSpace ℝ (Fin n)))
        (v ((fun _ : ℝ ↦ (x : EuclideanSpace ℝ (Fin n))) s)) s := fun s ↦ by
      simpa [h] using hasDerivAt_const s (x : EuclideanSpace ℝ (Fin n))
    exact (eq_compactZeroLocusFlow hv hF hK hcof hS hconst x.property t).symm

end ZeroLocusFlow

/-! ### 2. Equilibria, periodic orbits, limit cycles, and orbital stability -/

section PeriodicOrbitsAndStability

variable {n : ℕ}

/-- A point `p ∈ ℝⁿ` is an equilibrium (singular point) of `v` if `v p = 0`. -/
def IsSingularPt (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  v p = 0

theorem isSingularPt_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : IsSingularPt v p = (v p = 0) := by rfl

@[simp, grind =]
theorem isSingularPt_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n)} : IsSingularPt v p ↔ v p = 0 := by rfl

/-- The set `{p ∈ ℝⁿ | v p = 0}` of equilibria (singular points) of `v`. -/
def singularPtSet (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | v p = 0}

theorem singularPtSet_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    singularPtSet v = {p | v p = 0} := by rfl

@[simp, grind =]
theorem mem_singularPtSet_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n)} : p ∈ singularPtSet v ↔ v p = 0 := by rfl

theorem mem_singularPtSet_iff_isSingularPt
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ singularPtSet v ↔ IsSingularPt v p := by rfl

/-- A curve `γ : ℝ → ℝⁿ` is a global integral curve of `v` in `S` starting at `x₀` if `γ 0 = x₀`,
`γ t ∈ S` for all `t : ℝ`, and `γ' t = v (γ t)` for all `t : ℝ`. -/
def IsGlobalIntegralCurveIn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  γ 0 = x₀ ∧ (∀ t, γ t ∈ S) ∧ ∀ t, HasDerivAt γ (v (γ t)) t

theorem isGlobalIntegralCurveIn_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsGlobalIntegralCurveIn v S x₀ γ =
      (γ 0 = x₀ ∧ (∀ t, γ t ∈ S) ∧ ∀ t, HasDerivAt γ (v (γ t)) t) := by rfl

@[grind =]
theorem isGlobalIntegralCurveIn_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsGlobalIntegralCurveIn v S x₀ γ ↔
      γ 0 = x₀ ∧ (∀ t, γ t ∈ S) ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by rfl

/-- A subset `Γ ⊆ S` is a periodic orbit of `v` in `S` if `Γ = range γ` for a global integral
curve `γ` of `v` in `S` starting at a non-equilibrium point `x₀ ∈ S` with `γ T = x₀` for some
period `T > 0`. -/
def IsPeriodicOrbitIn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Γ ⊆ S ∧ ∃ x₀ ∈ S, ∃ T > 0, v x₀ ≠ 0 ∧
    ∃ γ, IsGlobalIntegralCurveIn v S x₀ γ ∧ γ T = x₀ ∧ Γ = Set.range γ

theorem isPeriodicOrbitIn_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsPeriodicOrbitIn v S Γ =
      (Γ ⊆ S ∧ ∃ x₀ ∈ S, ∃ T > 0, v x₀ ≠ 0 ∧
        ∃ γ, IsGlobalIntegralCurveIn v S x₀ γ ∧ γ T = x₀ ∧ Γ = Set.range γ) := by rfl

@[grind =]
theorem isPeriodicOrbitIn_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsPeriodicOrbitIn v S Γ ↔
      Γ ⊆ S ∧ ∃ x₀ ∈ S, ∃ T > 0, v x₀ ≠ 0 ∧
        ∃ γ, IsGlobalIntegralCurveIn v S x₀ γ ∧ γ T = x₀ ∧ Γ = Set.range γ := by rfl

theorem IsPeriodicOrbitIn.subset {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsPeriodicOrbitIn v S Γ) : Γ ⊆ S :=
  hΓ.1

/-- Every periodic orbit is nonempty, ensuring `Metric.infDist · Γ` is the genuine Euclidean
point-to-set distance rather than a default value on the empty set. -/
theorem IsPeriodicOrbitIn.nonempty {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsPeriodicOrbitIn v S Γ) : Γ.Nonempty := by
  obtain ⟨_, _, _, _, _, _, γ, _, _, rfl⟩ := hΓ
  exact Set.range_nonempty γ

/-- A periodic orbit `Γ` in `S` is a limit cycle in `S` if it is isolated among periodic orbits in
`S` with respect to the Euclidean distance `Metric.infDist · Γ`. -/
def IsLimitCycleIn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsPeriodicOrbitIn v S Γ ∧ ∃ δ > 0, ∀ Γ', IsPeriodicOrbitIn v S Γ' →
    (∀ x ∈ Γ', Metric.infDist x Γ < δ) → Γ' = Γ

theorem isLimitCycleIn_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsLimitCycleIn v S Γ =
      (IsPeriodicOrbitIn v S Γ ∧ ∃ δ > 0, ∀ Γ', IsPeriodicOrbitIn v S Γ' →
        (∀ x ∈ Γ', Metric.infDist x Γ < δ) → Γ' = Γ) := by rfl

@[grind =]
theorem isLimitCycleIn_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsLimitCycleIn v S Γ ↔
      IsPeriodicOrbitIn v S Γ ∧ ∃ δ > 0, ∀ Γ', IsPeriodicOrbitIn v S Γ' →
        (∀ x ∈ Γ', Metric.infDist x Γ < δ) → Γ' = Γ := by rfl

theorem IsLimitCycleIn.isPeriodicOrbitIn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} (h : IsLimitCycleIn v S Γ) :
    IsPeriodicOrbitIn v S Γ := h.1

/-- A periodic orbit `Γ` of `v` in `S` is orbitally stable in `S` if trajectories in `S` starting
sufficiently close to `Γ` remain arbitrarily close to `Γ` for all forward times `t ≥ 0`. -/
def IsOrbitallyStableIn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsPeriodicOrbitIn v S Γ ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, Metric.infDist x Γ < δ →
    ∀ γ, IsGlobalIntegralCurveIn v S x γ → ∀ t ≥ 0, Metric.infDist (γ t) Γ < ε

theorem isOrbitallyStableIn_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsOrbitallyStableIn v S Γ =
      (IsPeriodicOrbitIn v S Γ ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, Metric.infDist x Γ < δ →
        ∀ γ, IsGlobalIntegralCurveIn v S x γ → ∀ t ≥ 0, Metric.infDist (γ t) Γ < ε) := by rfl

@[grind =]
theorem isOrbitallyStableIn_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsOrbitallyStableIn v S Γ ↔
      IsPeriodicOrbitIn v S Γ ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, Metric.infDist x Γ < δ →
        ∀ γ, IsGlobalIntegralCurveIn v S x γ → ∀ t ≥ 0, Metric.infDist (γ t) Γ < ε := by rfl

theorem IsOrbitallyStableIn.isPeriodicOrbitIn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} (h : IsOrbitallyStableIn v S Γ) :
    IsPeriodicOrbitIn v S Γ := h.1

/-- A periodic orbit `Γ` of `v` in `S` is orbitally asymptotically stable in `S` if it is orbitally
stable in `S` and trajectories in `S` starting within some neighborhood of `Γ` satisfy
`Metric.infDist (γ t) Γ → 0` as `t → +∞`. -/
def IsOrbitallyAsymptoticallyStableIn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOrbitallyStableIn v S Γ ∧ ∃ δ₀ > 0, ∀ x ∈ S, Metric.infDist x Γ < δ₀ →
    ∀ γ, IsGlobalIntegralCurveIn v S x γ →
      Tendsto (fun t ↦ Metric.infDist (γ t) Γ) atTop (𝓝 0)

theorem isOrbitallyAsymptoticallyStableIn_def
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsOrbitallyAsymptoticallyStableIn v S Γ =
      (IsOrbitallyStableIn v S Γ ∧ ∃ δ₀ > 0, ∀ x ∈ S, Metric.infDist x Γ < δ₀ →
        ∀ γ, IsGlobalIntegralCurveIn v S x γ →
          Tendsto (fun t ↦ Metric.infDist (γ t) Γ) atTop (𝓝 0)) := by rfl

@[grind =]
theorem isOrbitallyAsymptoticallyStableIn_iff
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsOrbitallyAsymptoticallyStableIn v S Γ ↔
      IsOrbitallyStableIn v S Γ ∧ ∃ δ₀ > 0, ∀ x ∈ S, Metric.infDist x Γ < δ₀ →
        ∀ γ, IsGlobalIntegralCurveIn v S x γ →
          Tendsto (fun t ↦ Metric.infDist (γ t) Γ) atTop (𝓝 0) := by rfl

theorem IsOrbitallyAsymptoticallyStableIn.isOrbitallyStableIn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} (h : IsOrbitallyAsymptoticallyStableIn v S Γ) :
    IsOrbitallyStableIn v S Γ := h.1

/-- A periodic orbit `Γ` of `v` in `S` is orbitally unstable in `S` if it is not orbitally stable
in `S`. -/
def IsOrbitallyUnstableIn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsPeriodicOrbitIn v S Γ ∧ ¬ IsOrbitallyStableIn v S Γ

theorem isOrbitallyUnstableIn_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsOrbitallyUnstableIn v S Γ = (IsPeriodicOrbitIn v S Γ ∧ ¬ IsOrbitallyStableIn v S Γ) := by
  rfl

@[simp, grind =]
theorem isOrbitallyUnstableIn_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsOrbitallyUnstableIn v S Γ ↔ IsPeriodicOrbitIn v S Γ ∧ ¬ IsOrbitallyStableIn v S Γ := by rfl

theorem IsOrbitallyUnstableIn.isPeriodicOrbitIn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S Γ : Set (EuclideanSpace ℝ (Fin n))} (h : IsOrbitallyUnstableIn v S Γ) :
    IsPeriodicOrbitIn v S Γ := h.1

section FlowBridge

variable {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {F K : EuclideanSpace ℝ (Fin n) → ℝ}

/-- On a compact cofactor-invariant zero locus `{x | F x = 0}`, global integral curves starting at
`x₀ ∈ {x | F x = 0}` are precisely the trajectories of `compactZeroLocusFlow`. -/
theorem isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow (hv : ContDiff ℝ 1 v)
    (hF : ContDiff ℝ 1 F) (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsGlobalIntegralCurveIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} x₀ γ ↔
      ∀ t, γ t =
        (compactZeroLocusFlow hv hF hK hcof hS t ⟨x₀, hx₀⟩ : EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun ⟨hγ0, _, hγ⟩ t ↦ ?_, fun h ↦ ?_⟩
  · have heq := eq_compactZeroLocusFlow hv hF hK hcof hS hγ (hγ0.symm ▸ hx₀) t
    have hpt : (⟨γ 0, hγ0.symm ▸ hx₀⟩ : {y : EuclideanSpace ℝ (Fin n) | F y = 0}) = ⟨x₀, hx₀⟩ :=
      Subtype.ext hγ0
    rwa [hpt] at heq
  · rw [funext h, isGlobalIntegralCurveIn_iff]
    exact ⟨coe_compactZeroLocusFlow_zero hv hF hK hcof hS ⟨x₀, hx₀⟩,
      fun t ↦ (compactZeroLocusFlow hv hF hK hcof hS t ⟨x₀, hx₀⟩).property,
      hasDerivAt_coe_compactZeroLocusFlow hv hF hK hcof hS ⟨x₀, hx₀⟩⟩

/-- Every point of a compact cofactor-invariant zero locus admits a unique global integral curve in
that zero locus. -/
theorem existsUnique_isGlobalIntegralCurveIn_zeroLocus (hv : ContDiff ℝ 1 v)
    (hF : ContDiff ℝ 1 F) (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ {x : EuclideanSpace ℝ (Fin n) | F x = 0}) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsGlobalIntegralCurveIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} x₀ γ :=
  ⟨fun t ↦ (compactZeroLocusFlow hv hF hK hcof hS t ⟨x₀, hx₀⟩ : EuclideanSpace ℝ (Fin n)),
    (isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx₀).mpr
      fun _ ↦ rfl,
    fun _ hβ ↦ funext
      ((isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx₀).mp hβ)⟩

/-- On a compact cofactor-invariant zero locus, no equilibrium of `v` can lie on a periodic orbit
of `v`. -/
theorem IsPeriodicOrbitIn.forall_ne_zero (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F)
    (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsPeriodicOrbitIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} Γ) :
    ∀ x ∈ Γ, v x ≠ 0 := by
  obtain ⟨_, x₀, hx₀, _, _, hvx₀, γ, hγ, _, rfl⟩ := hΓ
  rintro _ ⟨t₁, rfl⟩ hvt₁
  let φ := compactZeroLocusFlow hv hF hK hcof hS
  have hγ_eq :=
    (isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx₀).mp hγ
  have hrest : ∀ s, φ s (φ t₁ ⟨x₀, hx₀⟩) = φ t₁ ⟨x₀, hx₀⟩ :=
    (forall_compactZeroLocusFlow_eq_self_iff hv hF hK hcof hS (φ t₁ ⟨x₀, hx₀⟩)).mpr
      (by rwa [← hγ_eq t₁])
  have hx₀_eq : (φ t₁ ⟨x₀, hx₀⟩ : EuclideanSpace ℝ (Fin n)) = x₀ := by
    have hstep := hrest (-t₁)
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at hstep
    exact congrArg Subtype.val hstep.symm
  rw [hγ_eq t₁, hx₀_eq] at hvt₁
  exact hvx₀ hvt₁

/-- Equivalence between `IsPeriodicOrbitIn` on `{x | F x = 0}` and closed non-stationary orbits
`Subtype.val '' Flow.orbit φ ⟨x₀, hx₀⟩` of `φ := compactZeroLocusFlow hv hF hK hcof hS`. -/
theorem isPeriodicOrbitIn_zeroLocus_iff_compactZeroLocusFlow (hv : ContDiff ℝ 1 v)
    (hF : ContDiff ℝ 1 F) (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsPeriodicOrbitIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} Γ ↔
      let φ := compactZeroLocusFlow hv hF hK hcof hS
      ∃ x₀, ∃ hx₀ : x₀ ∈ {x : EuclideanSpace ℝ (Fin n) | F x = 0}, ∃ T > 0,
        v x₀ ≠ 0 ∧ φ T ⟨x₀, hx₀⟩ = ⟨x₀, hx₀⟩ ∧ Γ = Subtype.val '' Flow.orbit φ ⟨x₀, hx₀⟩ := by
  dsimp only
  let φ := compactZeroLocusFlow hv hF hK hcof hS
  refine ⟨fun ⟨_, x₀, hx₀, T, hT, hvx₀, γ, hγ, hγT, hΓ_eq⟩ ↦ ?_,
    fun ⟨x₀, hx₀, T, hT, hvx₀, hφT, hΓ_eq⟩ ↦ ?_⟩
  · have hγ_φ :=
      (isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx₀).mp hγ
    refine ⟨x₀, hx₀, T, hT, hvx₀, Subtype.ext (by rw [← hγ_φ T, hγT]), ?_⟩
    rw [hΓ_eq, Flow.orbit_eq_range]
    ext y
    simp [hγ_φ]
  · refine ⟨?_, x₀, hx₀, T, hT, hvx₀, fun t ↦ (φ t ⟨x₀, hx₀⟩ : EuclideanSpace ℝ (Fin n)),
      (isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx₀).mpr
        fun _ ↦ rfl,
      congrArg Subtype.val hφT, ?_⟩
    · rw [hΓ_eq]
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    · rw [hΓ_eq, Flow.orbit_eq_range]
      ext y
      simp [φ]

/-- Equivalence between `IsOrbitallyStableIn` on `{x | F x = 0}` and forward orbital stability
expressed directly via `φ := compactZeroLocusFlow hv hF hK hcof hS`. -/
theorem isOrbitallyStableIn_zeroLocus_iff_compactZeroLocusFlow (hv : ContDiff ℝ 1 v)
    (hF : ContDiff ℝ 1 F) (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsOrbitallyStableIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} Γ ↔
      let φ := compactZeroLocusFlow hv hF hK hcof hS
      IsPeriodicOrbitIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} Γ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x (hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | F x = 0}),
          Metric.infDist x Γ < δ → ∀ t ≥ 0,
            Metric.infDist (φ t ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) Γ < ε := by
  dsimp only
  let φ := compactZeroLocusFlow hv hF hK hcof hS
  rw [isOrbitallyStableIn_def]
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx hdist t ht ↦ hstab x hx hdist
      (fun s ↦ (φ s ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)))
      ((isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx).mpr
        fun _ ↦ rfl) t ht⟩
  · obtain ⟨δ, hδ, hstab⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hdist γ hγ t ht ↦ ?_⟩
    rw [(isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx).mp hγ t]
    exact hstab x hx hdist t ht

/-- Equivalence between `IsOrbitallyAsymptoticallyStableIn` on `{x | F x = 0}` and orbital
asymptotic stability expressed directly via `φ := compactZeroLocusFlow hv hF hK hcof hS`. -/
theorem isOrbitallyAsymptoticallyStableIn_zeroLocus_iff_compactZeroLocusFlow (hv : ContDiff ℝ 1 v)
    (hF : ContDiff ℝ 1 F) (hK : Continuous K) (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsOrbitallyAsymptoticallyStableIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} Γ ↔
      let φ := compactZeroLocusFlow hv hF hK hcof hS
      IsOrbitallyStableIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} Γ ∧
        ∃ δ₀ > 0, ∀ x (hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | F x = 0}),
          Metric.infDist x Γ < δ₀ →
            Tendsto (fun t ↦ Metric.infDist (φ t ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) Γ)
              atTop (𝓝 0) := by
  dsimp only
  let φ := compactZeroLocusFlow hv hF hK hcof hS
  rw [isOrbitallyAsymptoticallyStableIn_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨δ₀, hδ₀, hatt⟩ ↦ ?_, fun ⟨δ₀, hδ₀, hatt⟩ ↦ ?_⟩
  · exact ⟨δ₀, hδ₀, fun x hx hdist ↦ hatt x hx hdist
      (fun s ↦ (φ s ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)))
      ((isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx).mpr
        fun _ ↦ rfl)⟩
  · refine ⟨δ₀, hδ₀, fun x hx hdist γ hγ ↦ ?_⟩
    have hγ_φ :=
      (isGlobalIntegralCurveIn_zeroLocus_iff_compactZeroLocusFlow hv hF hK hcof hS hx).mp hγ
    simpa [funext hγ_φ] using hatt x hx hdist

end FlowBridge

/-! ### 3. Periodic orbit criterion for immersed tangent periodic curves -/

private theorem forall_pos_of_continuous_ne_zero {ω : ℝ → ℝ} (hcont : Continuous ω)
    (hne : ∀ θ, ω θ ≠ 0) (h0 : 0 < ω 0) (θ : ℝ) : 0 < ω θ := by
  rcases lt_or_gt_of_ne (hne θ) with hlt | hgt
  · exfalso
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ θ) (mem_univ 0)
      hcont.continuousOn ⟨hlt.le, h0.le⟩
    exact hne s hs
  · exact hgt

private theorem isPeriodicOrbitIn_range_of_pos_angularSpeed
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ContDiff ℝ 1 c)
    {L : ℝ} (hL : 0 < L) (hper : Function.Periodic c L) (hrange : Set.range c ⊆ S)
    {ω : ℝ → ℝ} (hω_cont : Continuous ω) (hω_per : Function.Periodic ω L)
    (hω_pos : ∀ θ, 0 < ω θ) (htan : ∀ θ, v (c θ) = ω θ • deriv c θ)
    (hv0 : v (c 0) ≠ 0) :
    IsPeriodicOrbitIn v S (Set.range c) := by
  obtain ⟨θ_max, -, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hω_cont.continuousOn
  let M : ℝ := ω θ_max
  have hM_pos : 0 < M := hω_pos θ_max
  have hω_le : ∀ θ : ℝ, ω θ ≤ M := fun θ ↦ by
    let r : ℝ := Int.fract (θ / L) * L
    have hr_mem : r ∈ Icc 0 L :=
      ⟨mul_nonneg (Int.fract_nonneg _) hL.le,
        mul_le_of_le_one_left hL.le (Int.fract_lt_one _).le⟩
    have hdecomp : r + ⌊θ / L⌋ * L = θ := by
      calc
        Int.fract (θ / L) * L + ⌊θ / L⌋ * L = (Int.fract (θ / L) + ⌊θ / L⌋) * L := by ring
        _ = (θ / L) * L := by rw [Int.fract_add_floor]
        _ = θ := div_mul_cancel₀ θ hL.ne'
    rw [← hdecomp, hω_per.int_mul ⌊θ / L⌋ r]
    exact hmax hr_mem
  have hinv_ge : ∀ θ : ℝ, M⁻¹ ≤ (ω θ)⁻¹ := fun θ ↦ inv_anti₀ (hω_pos θ) (hω_le θ)
  have hinv_cont : Continuous fun s ↦ (ω s)⁻¹ := hω_cont.inv₀ fun θ ↦ (hω_pos θ).ne'
  let τ : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, (ω s)⁻¹
  have hτ_deriv : ∀ θ : ℝ, HasDerivAt τ (ω θ)⁻¹ θ :=
    fun θ ↦ (hinv_cont.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hτ_zero : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_cont : Continuous τ :=
    Differentiable.continuous fun θ ↦ (hτ_deriv θ).differentiableAt
  have hτ_mono : StrictMono τ :=
    strictMono_of_deriv_pos fun θ ↦ by
      rw [(hτ_deriv θ).deriv]; exact inv_pos.mpr (hω_pos θ)
  have hτ_surj : Function.Surjective τ := fun y ↦ by
    let B : ℝ := |y| * M
    have hB_nonneg : 0 ≤ B := mul_nonneg (abs_nonneg y) hM_pos.le
    have hBM : B * M⁻¹ = |y| := mul_inv_cancel_right₀ hM_pos.ne' |y|
    have h_upper : y ≤ τ B := by
      have hmono := intervalIntegral.integral_mono_on hB_nonneg
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hinv_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 B) fun s _ ↦ hinv_ge s
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hBM] at hmono
      exact (le_abs_self y).trans hmono
    have h_lower : τ (-B) ≤ y := by
      have hmono := intervalIntegral.integral_mono_on (neg_nonpos.mpr hB_nonneg)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hinv_cont.intervalIntegrable (μ := MeasureTheory.volume) (-B) 0) fun s _ ↦ hinv_ge s
      simp only [intervalIntegral.integral_const, zero_sub, neg_neg, smul_eq_mul, hBM] at hmono
      have hsymm : τ (-B) = -∫ s in (-B)..0, (ω s)⁻¹ := intervalIntegral.integral_symm (-B) 0
      exact (hsymm ▸ neg_le_neg hmono).trans (neg_abs_le y)
    obtain ⟨θ, _, hθy⟩ := intermediate_value_Icc (by linarith) hτ_cont.continuousOn
      ⟨h_lower, h_upper⟩
    exact ⟨θ, hθy⟩
  let e : ℝ ≃o ℝ := hτ_mono.orderIsoOfSurjective τ hτ_surj
  have he_symm_zero : e.symm 0 = 0 := by
    have h0 : e 0 = 0 := hτ_zero
    simpa [h0] using e.symm_apply_apply 0
  have he_symm_deriv : ∀ t : ℝ, HasDerivAt e.symm (ω (e.symm t)) t := fun t ↦ by
    have hd := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hτ_deriv (e.symm t)) (inv_ne_zero (hω_pos (e.symm t)).ne')
      (Eventually.of_forall fun u ↦ e.apply_symm_apply u)
    rwa [inv_inv] at hd
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c (e.symm t)
  have hγ_curve : IsGlobalIntegralCurveIn v S (c 0) γ := by
    refine ⟨by simp [γ, he_symm_zero], fun t ↦ hrange ⟨e.symm t, rfl⟩, fun t ↦ ?_⟩
    have hc_deriv := (hc.differentiable one_ne_zero (e.symm t)).hasDerivAt
    simpa only [γ, Function.comp_def, ← htan (e.symm t)] using hc_deriv.scomp t (he_symm_deriv t)
  have hγT : γ (τ L) = c 0 := by
    change c (e.symm (e L)) = c 0
    rw [e.symm_apply_apply L]; simpa using hper 0
  exact ⟨hrange, c 0, hrange ⟨0, rfl⟩, τ L, hτ_zero ▸ hτ_mono hL, hv0, γ, hγ_curve, hγT,
    (e.symm.surjective.range_comp c).symm⟩

/-- Periodic orbit criterion for immersed tangent periodic curves: if `c : ℝ → ℝⁿ` is an
`L`-periodic ($L > 0$) $C^1$ immersion with `range c ⊆ {x | F x = 0}` everywhere tangent to `v`
(`v (c θ) = ω θ • deriv c θ`), then `range c` is a periodic orbit of `v` in `{x | F x = 0}` if and
only if `v` has no equilibria on `range c`. -/
theorem isPeriodicOrbitIn_range_iff_forall_ne_zero
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 1 v) (hF : ContDiff ℝ 1 F) (hK : Continuous K)
    (hcof : ∀ x, fderiv ℝ F x (v x) = K x * F x)
    (hS : IsCompact {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ContDiff ℝ 1 c) (himm : ∀ θ, deriv c θ ≠ 0)
    {L : ℝ} (hL : 0 < L) (hper : Function.Periodic c L)
    (hrange : Set.range c ⊆ {x : EuclideanSpace ℝ (Fin n) | F x = 0})
    (htan : ∃ ω : ℝ → ℝ, ∀ θ, v (c θ) = ω θ • deriv c θ) :
    IsPeriodicOrbitIn v {x : EuclideanSpace ℝ (Fin n) | F x = 0} (Set.range c) ↔
      ∀ x ∈ Set.range c, v x ≠ 0 := by
  refine ⟨fun hC ↦ hC.forall_ne_zero hv hF hK hcof hS, fun hnz ↦ ?_⟩
  obtain ⟨ω₀, hω₀⟩ := htan
  have hnorm_sq_ne : ∀ θ : ℝ, ‖deriv c θ‖ ^ 2 ≠ 0 :=
    fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (himm θ))
  have hω₀_eq : ∀ θ : ℝ, ω₀ θ = inner ℝ (v (c θ)) (deriv c θ) / ‖deriv c θ‖ ^ 2 := fun θ ↦ by
    rw [hω₀ θ, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (hnorm_sq_ne θ)]
  have hc'_cont : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hω₀_cont : Continuous ω₀ := by
    rw [funext hω₀_eq]
    exact ((hv.continuous.comp hc.continuous).inner hc'_cont).div
      (hc'_cont.norm.pow 2) hnorm_sq_ne
  have hc'_per : Function.Periodic (deriv c) L := fun θ ↦ by
    have hd : HasDerivAt (fun s ↦ c (s + L)) (deriv c (θ + L)) θ := by
      simpa using (hc.differentiable one_ne_zero (θ + L)).hasDerivAt.comp_add_const θ L
    rw [funext hper] at hd
    exact hd.deriv.symm
  have hω₀_per : Function.Periodic ω₀ L := fun θ ↦ by
    rw [hω₀_eq (θ + L), hω₀_eq θ, hper θ, hc'_per θ]
  have hω₀_ne : ∀ θ : ℝ, ω₀ θ ≠ 0 := fun θ hzero ↦
    hnz (c θ) ⟨θ, rfl⟩ (by rw [hω₀ θ, hzero, zero_smul])
  rcases lt_or_gt_of_ne (hω₀_ne 0) with hneg0 | hpos0
  · let c' : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ c (-θ)
    let ω' : ℝ → ℝ := fun θ ↦ -ω₀ (-θ)
    have hper' : Function.Periodic c' L := fun θ ↦ by
      change c (-(θ + L)) = c (-θ); rw [neg_add', hper.sub_eq]
    have hrange_eq : Set.range c' = Set.range c := (Equiv.neg ℝ).surjective.range_comp c
    have hω'_cont : Continuous ω' := (hω₀_cont.comp continuous_neg).neg
    have hω'_per : Function.Periodic ω' L := fun θ ↦ by
      change -ω₀ (-(θ + L)) = -ω₀ (-θ); rw [neg_add', hω₀_per.sub_eq]
    have hω'_pos : ∀ θ : ℝ, 0 < ω' θ :=
      forall_pos_of_continuous_ne_zero hω'_cont (fun θ ↦ neg_ne_zero.mpr (hω₀_ne (-θ)))
        (by simpa [ω'] using hneg0)
    have htan' : ∀ θ : ℝ, v (c' θ) = ω' θ • deriv c' θ := fun θ ↦ by
      have hd_neg : deriv c' θ = -deriv c (-θ) := by
        have hd : HasDerivAt c' (-deriv c (-θ)) θ := by
          simpa [c', Function.comp_def] using
            (hc.differentiable one_ne_zero (-θ)).hasDerivAt.scomp θ (hasDerivAt_neg θ)
        exact hd.deriv
      rw [hd_neg]; change v (c (-θ)) = (-ω₀ (-θ)) • (-deriv c (-θ))
      rw [smul_neg, neg_smul, neg_neg, hω₀ (-θ)]
    rw [← hrange_eq]
    exact isPeriodicOrbitIn_range_of_pos_angularSpeed (hc.comp contDiff_neg) hL hper'
      (hrange_eq.symm ▸ hrange) hω'_cont hω'_per hω'_pos htan'
      (by simpa [c'] using hnz (c 0) ⟨0, rfl⟩)
  · exact isPeriodicOrbitIn_range_of_pos_angularSpeed hc hL hper hrange hω₀_cont hω₀_per
      (forall_pos_of_continuous_ne_zero hω₀_cont hω₀_ne hpos0) hω₀ (hnz (c 0) ⟨0, rfl⟩)

end PeriodicOrbitsAndStability

/-! ### 4. Planar Jacobian, divergence, and degenerate equilibrium trichotomy -/

section PlanarEquilibria

variable (𝒳 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (p : EuclideanSpace ℝ (Fin 2))

/-- The $2 \times 2$ real Jacobian matrix $J_p(\mathcal{X}) \in M_2(\mathbb{R})$ representing the
Fréchet derivative `fderiv ℝ 𝒳 p` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarFieldJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ 𝒳 p (EuclideanSpace.single j 1)).ofLp i

theorem planarFieldJacobian_def :
    planarFieldJacobian 𝒳 p =
      Matrix.of fun i j ↦ (fderiv ℝ 𝒳 p (EuclideanSpace.single j 1)).ofLp i := by rfl

@[simp, grind =]
theorem planarFieldJacobian_apply (i j : Fin 2) :
    planarFieldJacobian 𝒳 p i j = (fderiv ℝ 𝒳 p (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- The divergence $\mathrm{div}\, \mathcal{X}(p) := \mathrm{tr}\, J_p(\mathcal{X})$ of a planar
vector field at `p`. -/
noncomputable def planarDiv : ℝ :=
  (planarFieldJacobian 𝒳 p).trace

theorem planarDiv_def : planarDiv 𝒳 p = (planarFieldJacobian 𝒳 p).trace := by rfl

@[simp, grind =]
theorem planarDiv_apply : planarDiv 𝒳 p = (planarFieldJacobian 𝒳 p).trace := by rfl

/-- The complex characteristic polynomial $\chi_{J_p(\mathcal{X})}(\lambda) \in \mathbb{C}[\lambda]$
of the scalar-extended planar Jacobian matrix at `p`. -/
noncomputable def planarComplexCharPoly : Polynomial ℂ :=
  ((planarFieldJacobian 𝒳 p).map (algebraMap ℝ ℂ)).charpoly

theorem planarComplexCharPoly_def :
    planarComplexCharPoly 𝒳 p = ((planarFieldJacobian 𝒳 p).map (algebraMap ℝ ℂ)).charpoly := by
  rfl

/-- A point `p ∈ ℝ²` is a hyperbolic equilibrium of `𝒳` if `𝒳` is differentiable at `p`,
`𝒳 p = 0`, and every complex root of `planarComplexCharPoly 𝒳 p` has nonzero real part. -/
def IsHyperbolicPlanarEq : Prop :=
  DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
    ∀ z : ℂ, (planarComplexCharPoly 𝒳 p).IsRoot z → z.re ≠ 0

theorem isHyperbolicPlanarEq_def :
    IsHyperbolicPlanarEq 𝒳 p =
      (DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        ∀ z : ℂ, (planarComplexCharPoly 𝒳 p).IsRoot z → z.re ≠ 0) := by rfl

@[grind =]
theorem isHyperbolicPlanarEq_iff {𝒳 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsHyperbolicPlanarEq 𝒳 p ↔
      DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        ∀ z : ℂ, (planarComplexCharPoly 𝒳 p).IsRoot z → z.re ≠ 0 := by rfl

/-- A point `p ∈ ℝ²` is a semi-hyperbolic equilibrium of `𝒳` if `𝒳` is differentiable at `p`,
`𝒳 p = 0`, `0` is a root of `planarComplexCharPoly 𝒳 p`, and there exists a nonzero complex root
of `planarComplexCharPoly 𝒳 p`. -/
def IsSemiHyperbolicPlanarEq : Prop :=
  DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
    (planarComplexCharPoly 𝒳 p).IsRoot 0 ∧
    ∃ μ : ℂ, μ ≠ 0 ∧ (planarComplexCharPoly 𝒳 p).IsRoot μ

theorem isSemiHyperbolicPlanarEq_def :
    IsSemiHyperbolicPlanarEq 𝒳 p =
      (DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        (planarComplexCharPoly 𝒳 p).IsRoot 0 ∧
        ∃ μ : ℂ, μ ≠ 0 ∧ (planarComplexCharPoly 𝒳 p).IsRoot μ) := by rfl

@[grind =]
theorem isSemiHyperbolicPlanarEq_iff {𝒳 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsSemiHyperbolicPlanarEq 𝒳 p ↔
      DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        (planarComplexCharPoly 𝒳 p).IsRoot 0 ∧
        ∃ μ : ℂ, μ ≠ 0 ∧ (planarComplexCharPoly 𝒳 p).IsRoot μ := by rfl

/-- A point `p ∈ ℝ²` is a nilpotent equilibrium of `𝒳` if `𝒳` is differentiable at `p`,
`𝒳 p = 0`, every complex root of `planarComplexCharPoly 𝒳 p` equals `0`, and
`planarFieldJacobian 𝒳 p ≠ 0`. -/
def IsNilpotentPlanarEq : Prop :=
  DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
    (∀ μ : ℂ, (planarComplexCharPoly 𝒳 p).IsRoot μ → μ = 0) ∧
    planarFieldJacobian 𝒳 p ≠ 0

theorem isNilpotentPlanarEq_def :
    IsNilpotentPlanarEq 𝒳 p =
      (DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        (∀ μ : ℂ, (planarComplexCharPoly 𝒳 p).IsRoot μ → μ = 0) ∧
        planarFieldJacobian 𝒳 p ≠ 0) := by rfl

@[grind =]
theorem isNilpotentPlanarEq_iff {𝒳 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsNilpotentPlanarEq 𝒳 p ↔
      DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        (∀ μ : ℂ, (planarComplexCharPoly 𝒳 p).IsRoot μ → μ = 0) ∧
        planarFieldJacobian 𝒳 p ≠ 0 := by rfl

/-- A point `p ∈ ℝ²` is a linearly zero equilibrium of `𝒳` if `𝒳` is differentiable at `p`,
`𝒳 p = 0`, and `planarFieldJacobian 𝒳 p = 0`. -/
def IsLinearlyZeroPlanarEq : Prop :=
  DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧ planarFieldJacobian 𝒳 p = 0

theorem isLinearlyZeroPlanarEq_def :
    IsLinearlyZeroPlanarEq 𝒳 p =
      (DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧ planarFieldJacobian 𝒳 p = 0) := by rfl

@[grind =]
theorem isLinearlyZeroPlanarEq_iff {𝒳 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsLinearlyZeroPlanarEq 𝒳 p ↔
      DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧ planarFieldJacobian 𝒳 p = 0 := by rfl

/-- Explicit quadratic expansion
$\chi_J(\lambda) = \lambda^2 - (\mathrm{tr}\, J)\lambda + \mathrm{det}\, J$ of the complex
characteristic polynomial of `planarFieldJacobian 𝒳 p`. -/
theorem planarComplexCharPoly_eq :
    planarComplexCharPoly 𝒳 p =
      Polynomial.X ^ 2 - Polynomial.C ((planarFieldJacobian 𝒳 p).trace : ℂ) * Polynomial.X +
        Polynomial.C ((planarFieldJacobian 𝒳 p).det : ℂ) := by
  rw [planarComplexCharPoly_def, Matrix.charpoly_fin_two]
  have htr : ((planarFieldJacobian 𝒳 p).map (algebraMap ℝ ℂ)).trace =
      ((planarFieldJacobian 𝒳 p).trace : ℂ) := by simp [Matrix.trace]
  have hdet : ((planarFieldJacobian 𝒳 p).map (algebraMap ℝ ℂ)).det =
      ((planarFieldJacobian 𝒳 p).det : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) (planarFieldJacobian 𝒳 p)).symm
  rw [htr, hdet]

/-- Zero is a complex eigenvalue of `planarFieldJacobian 𝒳 p` if and only if
`(planarFieldJacobian 𝒳 p).det = 0`. -/
@[grind =]
theorem isRoot_zero_planarComplexCharPoly_iff :
    (planarComplexCharPoly 𝒳 p).IsRoot 0 ↔ (planarFieldJacobian 𝒳 p).det = 0 := by
  rw [planarComplexCharPoly_eq]; simp

end PlanarEquilibria

section PlanarEquilibriaClassification

variable {𝒳 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {p : EuclideanSpace ℝ (Fin 2)}

/-- Determinant–trace criterion for semi-hyperbolic planar equilibria: `p` is semi-hyperbolic if
and only if `𝒳` is differentiable at `p`, `𝒳 p = 0`, `(planarFieldJacobian 𝒳 p).det = 0`, and
`planarDiv 𝒳 p ≠ 0`. -/
theorem isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero :
    IsSemiHyperbolicPlanarEq 𝒳 p ↔
      DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        (planarFieldJacobian 𝒳 p).det = 0 ∧ planarDiv 𝒳 p ≠ 0 := by
  rw [isSemiHyperbolicPlanarEq_def, isRoot_zero_planarComplexCharPoly_iff, planarDiv_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hdet ↦ ?_
  constructor
  · rintro ⟨μ, hμ_ne, hμ_root⟩
    rw [planarComplexCharPoly_eq, hdet, Polynomial.IsRoot.def] at hμ_root
    simp only [Complex.ofReal_zero, map_zero, add_zero, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hμ_root
    have hfac : μ * (μ - ((planarFieldJacobian 𝒳 p).trace : ℂ)) = 0 := by
      linear_combination hμ_root
    rcases mul_eq_zero.mp hfac with rfl | hsub
    · exact absurd rfl hμ_ne
    · intro htr
      apply hμ_ne
      rwa [htr, Complex.ofReal_zero, sub_zero] at hsub
  · intro htr
    refine ⟨((planarFieldJacobian 𝒳 p).trace : ℂ), Complex.ofReal_ne_zero.mpr htr, ?_⟩
    rw [planarComplexCharPoly_eq, hdet, Polynomial.IsRoot.def]
    simp only [Complex.ofReal_zero, map_zero, add_zero, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    ring

/-- Determinant–trace criterion for nilpotent planar equilibria: `p` is nilpotent if and only if
`𝒳` is differentiable at `p`, `𝒳 p = 0`, `(planarFieldJacobian 𝒳 p).det = 0`,
`planarDiv 𝒳 p = 0`, and `planarFieldJacobian 𝒳 p ≠ 0`. -/
theorem isNilpotentPlanarEq_iff_det_eq_zero_and_planarDiv_eq_zero_and_ne_zero :
    IsNilpotentPlanarEq 𝒳 p ↔
      DifferentiableAt ℝ 𝒳 p ∧ 𝒳 p = 0 ∧
        (planarFieldJacobian 𝒳 p).det = 0 ∧ planarDiv 𝒳 p = 0 ∧
        planarFieldJacobian 𝒳 p ≠ 0 := by
  rw [isNilpotentPlanarEq_def, planarDiv_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hall, hJ_ne⟩
    have hdeg : (planarComplexCharPoly 𝒳 p).degree ≠ 0 := by
      rw [planarComplexCharPoly_def, Matrix.charpoly_degree_eq_dim]; decide
    obtain ⟨μ₀, hμ₀⟩ := IsAlgClosed.exists_root (planarComplexCharPoly 𝒳 p) hdeg
    rw [hall μ₀ hμ₀, isRoot_zero_planarComplexCharPoly_iff] at hμ₀
    have htr_root : (planarComplexCharPoly 𝒳 p).IsRoot ((planarFieldJacobian 𝒳 p).trace : ℂ) := by
      rw [planarComplexCharPoly_eq, hμ₀, Polynomial.IsRoot.def]
      simp only [Complex.ofReal_zero, map_zero, add_zero, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    exact ⟨hμ₀, Complex.ofReal_eq_zero.mp (hall _ htr_root), hJ_ne⟩
  · rintro ⟨hdet, htr, hJ_ne⟩
    refine ⟨fun μ hμ ↦ ?_, hJ_ne⟩
    rw [planarComplexCharPoly_eq, hdet, htr, Polynomial.IsRoot.def] at hμ
    simpa only [Complex.ofReal_zero, map_zero, zero_mul, sub_zero, add_zero,
      Polynomial.eval_pow, Polynomial.eval_X, sq_eq_zero_iff] using hμ

/-- Any planar point with `(planarFieldJacobian 𝒳 p).det = 0` has `0` as a complex eigenvalue and
therefore is not a hyperbolic planar equilibrium. -/
theorem not_isHyperbolicPlanarEq_of_det_eq_zero (hdet : (planarFieldJacobian 𝒳 p).det = 0) :
    ¬ IsHyperbolicPlanarEq 𝒳 p := by
  rintro ⟨_, _, hhyp⟩
  exact hhyp 0 ((isRoot_zero_planarComplexCharPoly_iff 𝒳 p).mpr hdet) Complex.zero_re

/-- A semi-hyperbolic planar equilibrium is not nilpotent. -/
theorem IsSemiHyperbolicPlanarEq.not_isNilpotentPlanarEq (h : IsSemiHyperbolicPlanarEq 𝒳 p) :
    ¬ IsNilpotentPlanarEq 𝒳 p := by
  rw [isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero] at h
  rw [isNilpotentPlanarEq_iff_det_eq_zero_and_planarDiv_eq_zero_and_ne_zero]
  rintro ⟨_, _, _, hdiv0, _⟩
  exact h.2.2.2 hdiv0

/-- A semi-hyperbolic planar equilibrium is not linearly zero. -/
theorem IsSemiHyperbolicPlanarEq.not_isLinearlyZeroPlanarEq (h : IsSemiHyperbolicPlanarEq 𝒳 p) :
    ¬ IsLinearlyZeroPlanarEq 𝒳 p := by
  rw [isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero] at h
  rintro ⟨_, _, hJ0⟩
  apply h.2.2.2
  simp [hJ0]

/-- A nilpotent planar equilibrium is not linearly zero. -/
theorem IsNilpotentPlanarEq.not_isLinearlyZeroPlanarEq (h : IsNilpotentPlanarEq 𝒳 p) :
    ¬ IsLinearlyZeroPlanarEq 𝒳 p := by
  rintro ⟨_, _, hJ0⟩
  exact h.2.2.2 hJ0

/-- Degenerate planar equilibrium trichotomy: at a differentiable equilibrium `p` (`𝒳 p = 0`) with
`(planarFieldJacobian 𝒳 p).det = 0`, `p` is not hyperbolic, and `p` satisfies the mutually
exclusive three-way disjunction of being semi-hyperbolic, nilpotent, or linearly zero. -/
theorem planar_equilibrium_degenerate_trichotomy (hd : DifferentiableAt ℝ 𝒳 p) (hp : 𝒳 p = 0)
    (hdet : (planarFieldJacobian 𝒳 p).det = 0) :
    ¬ IsHyperbolicPlanarEq 𝒳 p ∧
      (IsSemiHyperbolicPlanarEq 𝒳 p ∨ IsNilpotentPlanarEq 𝒳 p ∨ IsLinearlyZeroPlanarEq 𝒳 p) ∧
      ¬ (IsSemiHyperbolicPlanarEq 𝒳 p ∧ IsNilpotentPlanarEq 𝒳 p) ∧
      ¬ (IsSemiHyperbolicPlanarEq 𝒳 p ∧ IsLinearlyZeroPlanarEq 𝒳 p) ∧
      ¬ (IsNilpotentPlanarEq 𝒳 p ∧ IsLinearlyZeroPlanarEq 𝒳 p) := by
  refine ⟨not_isHyperbolicPlanarEq_of_det_eq_zero hdet, ?_,
    fun ⟨h1, h2⟩ ↦ h1.not_isNilpotentPlanarEq h2,
    fun ⟨h1, h2⟩ ↦ h1.not_isLinearlyZeroPlanarEq h2,
    fun ⟨h1, h2⟩ ↦ h1.not_isLinearlyZeroPlanarEq h2⟩
  by_cases hdiv : planarDiv 𝒳 p = 0
  · by_cases hJ : planarFieldJacobian 𝒳 p = 0
    · exact Or.inr (Or.inr ⟨hd, hp, hJ⟩)
    · exact Or.inr (Or.inl
        (isNilpotentPlanarEq_iff_det_eq_zero_and_planarDiv_eq_zero_and_ne_zero.mpr
          ⟨hd, hp, hdet, hdiv, hJ⟩))
  · exact Or.inl
      (isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero.mpr ⟨hd, hp, hdet, hdiv⟩)

end PlanarEquilibriaClassification

/-! ### 5. Euclidean benchmark non-vacuity witnesses -/

section Witnesses

private abbrev planarProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private theorem hasFDerivAt_planarCoord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) (planarProj i) p :=
  (planarProj i).hasFDerivAt

private theorem contDiff_planarCoord {m : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) :=
  (planarProj i).contDiff

private theorem hasFDerivAt_mkPlanar {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h₁ : HasFDerivAt f₁ L₁ p) (h₂ : HasFDerivAt f₂ L₂ p) :
    HasFDerivAt
      (fun x ↦ f₁ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        f₂ x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (L₁.smulRight (EuclideanSpace.single 0 1) + L₂.smulRight (EuclideanSpace.single 1 1)) p :=
  (h₁.smul_const (EuclideanSpace.single 0 1)).add (h₂.smul_const (EuclideanSpace.single 1 1))

private theorem planarFieldJacobian_of_hasFDerivAt
    {𝒳 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L₁ L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h𝒳 : HasFDerivAt 𝒳
      (L₁.smulRight (EuclideanSpace.single 0 1) + L₂.smulRight (EuclideanSpace.single 1 1)) p) :
    planarFieldJacobian 𝒳 p =
      Matrix.of ![![L₁ (EuclideanSpace.single 0 1), L₁ (EuclideanSpace.single 1 1)],
        ![L₂ (EuclideanSpace.single 0 1), L₂ (EuclideanSpace.single 1 1)]] := by
  ext i j
  rw [planarFieldJacobian_apply, h𝒳.fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- The planar unit-circle defining polynomial $F(x_0, x_1) = x_0^2 + x_1^2 - 1$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarCirclePoly (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1

@[simp, grind =]
theorem planarCirclePoly_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarCirclePoly x = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 := by rfl

/-- The planar rotational vector field $v(x_0, x_1) = (-x_1, x_0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRotationField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-x.ofLp 1) • EuclideanSpace.single 0 1 + x.ofLp 0 • EuclideanSpace.single 1 1

@[simp, grind =]
theorem planarRotationField_ofLp_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (planarRotationField x).ofLp 0 = -x.ofLp 1 := by simp [planarRotationField]

@[simp, grind =]
theorem planarRotationField_ofLp_one (x : EuclideanSpace ℝ (Fin 2)) :
    (planarRotationField x).ofLp 1 = x.ofLp 0 := by simp [planarRotationField]

/-- The canonical $2\pi$-periodic immersion $\theta \mapsto (\cos \theta, \sin \theta)$ into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarUnitCircleImmersion (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1

@[simp, grind =]
theorem planarUnitCircleImmersion_ofLp_zero (θ : ℝ) :
    (planarUnitCircleImmersion θ).ofLp 0 = Real.cos θ := by simp [planarUnitCircleImmersion]

@[simp, grind =]
theorem planarUnitCircleImmersion_ofLp_one (θ : ℝ) :
    (planarUnitCircleImmersion θ).ofLp 1 = Real.sin θ := by simp [planarUnitCircleImmersion]

/-- The zero locus `{x | planarCirclePoly x = 0}` coincides with the Euclidean unit sphere
`Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem zeroLocus_planarCirclePoly_eq_sphere :
    {x : EuclideanSpace ℝ (Fin 2) | planarCirclePoly x = 0} =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  simp only [mem_ofPred_eq, planarCirclePoly_apply, Metric.mem_sphere, dist_zero_right]
  have hnorm : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  constructor
  · intro h
    exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by linarith)
  · intro h
    rw [h, one_pow] at hnorm
    linarith

/-- The planar unit circle `{x | planarCirclePoly x = 0}` is compact in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_zeroLocus_planarCirclePoly :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | planarCirclePoly x = 0} := by
  rw [zeroLocus_planarCirclePoly_eq_sphere]
  exact isCompact_sphere 0 1

/-- First-integral / zero-cofactor invariance identity for `planarCirclePoly` along
`planarRotationField`. -/
theorem fderiv_planarCirclePoly_planarRotationField (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ planarCirclePoly x (planarRotationField x) = 0 * planarCirclePoly x := by
  have hd : HasFDerivAt planarCirclePoly
      ((2 * x.ofLp 0) • planarProj 0 + (2 * x.ofLp 1) • planarProj 1) x := by
    unfold planarCirclePoly
    have h0 := (hasFDerivAt_planarCoord 0 x).pow 2
    have h1 := (hasFDerivAt_planarCoord 1 x).pow 2
    refine ((h0.fun_add h1).sub_const (1 : ℝ)).congr_fderiv ?_
    ext y
    simp [planarProj]
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, planarProj, PiLp.proj_apply, smul_eq_mul, zero_mul,
    planarRotationField_ofLp_zero, planarRotationField_ofLp_one]
  ring

/-- The range of `planarUnitCircleImmersion` (`θ ↦ (cos θ, sin θ)`) equals the unit-circle zero
locus `{x | planarCirclePoly x = 0}`. -/
theorem range_planarUnitCircleImmersion_eq_zeroLocus :
    Set.range planarUnitCircleImmersion =
      {x : EuclideanSpace ℝ (Fin 2) | planarCirclePoly x = 0} := by
  ext x
  simp only [mem_range, mem_ofPred_eq, planarCirclePoly_apply]
  constructor
  · rintro ⟨θ, rfl⟩
    simp [Real.cos_sq_add_sin_sq]
  · intro hx
    let z : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩
    have hnorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        linarith
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using hsq)
    refine ⟨z.arg, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, planarUnitCircleImmersion_ofLp_zero]
      have hcos := Complex.cos_arg (x := z)
        (by intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm)
      rwa [hnorm, div_one] at hcos
    · simp only [Fin.mk_one, planarUnitCircleImmersion_ofLp_one]
      have hsin := Complex.sin_arg z
      rwa [hnorm, div_one] at hsin

/-- Benchmark witness: the compact unit circle `{x | x₀² + x₁² - 1 = 0}` is a periodic orbit of
the rotational vector field `x ↦ (-x₁, x₀)`, established via the $2\pi$-periodic immersion
`θ ↦ (cos θ, sin θ)` and `isPeriodicOrbitIn_range_iff_forall_ne_zero`. -/
theorem isPeriodicOrbitIn_planarRotationField_unitCircle :
    IsPeriodicOrbitIn planarRotationField
      {x : EuclideanSpace ℝ (Fin 2) | planarCirclePoly x = 0}
      {x : EuclideanSpace ℝ (Fin 2) | planarCirclePoly x = 0} := by
  have hv_cd : ContDiff ℝ 1 planarRotationField :=
    ((contDiff_planarCoord 1).neg.smul contDiff_const).add
      ((contDiff_planarCoord 0).smul contDiff_const)
  have hF_cd : ContDiff ℝ 1 planarCirclePoly :=
    (((contDiff_planarCoord 0).pow 2).add ((contDiff_planarCoord 1).pow 2)).sub contDiff_const
  have hc_cd : ContDiff ℝ 1 planarUnitCircleImmersion :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hc_deriv : ∀ θ : ℝ, deriv planarUnitCircleImmersion θ =
      (-Real.sin θ) • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1 :=
    fun θ ↦ (((Real.hasDerivAt_cos θ).smul_const (EuclideanSpace.single 0 1)).add
      ((Real.hasDerivAt_sin θ).smul_const (EuclideanSpace.single 1 1))).deriv
  have himm : ∀ θ : ℝ, deriv planarUnitCircleImmersion θ ≠ 0 := by
    intro θ hzero
    have h0 : -Real.sin θ = 0 := by
      simpa [hc_deriv θ] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) hzero
    have h1 : Real.cos θ = 0 := by
      simpa [hc_deriv θ] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) hzero
    have hs0 : Real.sin θ = 0 := neg_eq_zero.mp h0
    have hcs := Real.cos_sq_add_sin_sq θ
    rw [h1, hs0] at hcs
    norm_num at hcs
  have hper : Function.Periodic planarUnitCircleImmersion (2 * Real.pi) := fun θ ↦ by
    simp [planarUnitCircleImmersion, Real.cos_periodic θ, Real.sin_periodic θ]
  have htan : ∃ ω : ℝ → ℝ, ∀ θ, planarRotationField (planarUnitCircleImmersion θ) =
      ω θ • deriv planarUnitCircleImmersion θ := by
    refine ⟨fun _ ↦ 1, fun θ ↦ ?_⟩
    rw [one_smul, hc_deriv θ]
    ext i
    fin_cases i <;> simp
  have hcrit := (isPeriodicOrbitIn_range_iff_forall_ne_zero hv_cd hF_cd continuous_const
    fderiv_planarCirclePoly_planarRotationField isCompact_zeroLocus_planarCirclePoly
    hc_cd himm Real.two_pi_pos hper range_planarUnitCircleImmersion_eq_zeroLocus.le htan).mpr
  rw [range_planarUnitCircleImmersion_eq_zeroLocus] at hcrit
  apply hcrit
  intro x hx hvx
  have hx0 : x.ofLp 0 = 0 := by
    simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) hvx
  have hx1 : x.ofLp 1 = 0 := by
    simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) hvx
  have hc_eq : planarCirclePoly x = 0 := hx
  rw [planarCirclePoly_apply, hx0, hx1] at hc_eq
  norm_num at hc_eq

/-- Planar linear saddle vector field $x \mapsto (-x_0, x_1)$ witnessing a hyperbolic planar
equilibrium at `0`. -/
noncomputable def planarHyperbolicField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (-x.ofLp 0) • EuclideanSpace.single 0 1 + x.ofLp 1 • EuclideanSpace.single 1 1

/-- Planar vector field $x \mapsto (x_0, 0)$ witnessing a semi-hyperbolic planar equilibrium at
`0`. -/
noncomputable def planarSemiHyperbolicField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x.ofLp 0 • EuclideanSpace.single 0 1

/-- Planar shear vector field $x \mapsto (x_1, 0)$ witnessing a nilpotent planar equilibrium at
`0`. -/
noncomputable def planarNilpotentField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x.ofLp 1 • EuclideanSpace.single 0 1

/-- Planar purely quadratic vector field $x \mapsto (x_0^2, x_1^2)$ witnessing a linearly zero
planar equilibrium at `0`. -/
noncomputable def planarLinearlyZeroField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (x.ofLp 0 ^ 2) • EuclideanSpace.single 0 1 + (x.ofLp 1 ^ 2) • EuclideanSpace.single 1 1

/-- The origin `0` is a hyperbolic equilibrium of `planarHyperbolicField` (`x ↦ (-x₀, x₁)`). -/
theorem isHyperbolicPlanarEq_planarHyperbolicField_zero :
    IsHyperbolicPlanarEq planarHyperbolicField 0 := by
  have hd : HasFDerivAt planarHyperbolicField
      ((-planarProj 0).smulRight (EuclideanSpace.single 0 1) +
        (planarProj 1).smulRight (EuclideanSpace.single 1 1)) 0 := by
    unfold planarHyperbolicField
    exact hasFDerivAt_mkPlanar (hasFDerivAt_planarCoord 0 0).neg (hasFDerivAt_planarCoord 1 0)
  have hJ := planarFieldJacobian_of_hasFDerivAt hd
  refine ⟨hd.differentiableAt, by simp [planarHyperbolicField], fun z hz ↦ ?_⟩
  have htr : (planarFieldJacobian planarHyperbolicField 0).trace = 0 := by
    rw [hJ, Matrix.trace_fin_two_of]; simp [planarProj]
  have hdet : (planarFieldJacobian planarHyperbolicField 0).det = -1 := by
    rw [hJ, Matrix.det_fin_two_of]; simp [planarProj]
  rw [planarComplexCharPoly_eq, htr, hdet, Polynomial.IsRoot.def] at hz
  simp only [Complex.ofReal_zero, map_zero, zero_mul, sub_zero, Complex.ofReal_neg,
    Complex.ofReal_one, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hz
  have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1]; exact one_ne_zero
  · rw [add_eq_zero_iff_eq_neg.mp h2]; norm_num

/-- The origin `0` is a semi-hyperbolic equilibrium of `planarSemiHyperbolicField`
(`x ↦ (x₀, 0)`). -/
theorem isSemiHyperbolicPlanarEq_planarSemiHyperbolicField_zero :
    IsSemiHyperbolicPlanarEq planarSemiHyperbolicField 0 := by
  have hd : HasFDerivAt planarSemiHyperbolicField
      ((planarProj 0).smulRight (EuclideanSpace.single 0 1)) 0 := by
    unfold planarSemiHyperbolicField
    exact (hasFDerivAt_planarCoord 0 0).smul_const (EuclideanSpace.single 0 1)
  rw [isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero]
  refine ⟨hd.differentiableAt, by simp [planarSemiHyperbolicField], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [planarFieldJacobian_apply, hd.fderiv, planarProj]
  · rw [planarDiv_def, Matrix.trace_fin_two]
    simp [planarFieldJacobian_apply, hd.fderiv, planarProj]

/-- The origin `0` is a nilpotent equilibrium of `planarNilpotentField` (`x ↦ (x₁, 0)`). -/
theorem isNilpotentPlanarEq_planarNilpotentField_zero :
    IsNilpotentPlanarEq planarNilpotentField 0 := by
  have hd : HasFDerivAt planarNilpotentField
      ((planarProj 1).smulRight (EuclideanSpace.single 0 1)) 0 := by
    unfold planarNilpotentField
    exact (hasFDerivAt_planarCoord 1 0).smul_const (EuclideanSpace.single 0 1)
  rw [isNilpotentPlanarEq_iff_det_eq_zero_and_planarDiv_eq_zero_and_ne_zero]
  refine ⟨hd.differentiableAt, by simp [planarNilpotentField], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [planarFieldJacobian_apply, hd.fderiv, planarProj]
  · rw [planarDiv_def, Matrix.trace_fin_two]
    simp [planarFieldJacobian_apply, hd.fderiv, planarProj]
  · intro hzero
    have h01 : planarFieldJacobian planarNilpotentField 0 0 1 = 0 := by rw [hzero]; rfl
    simp [planarFieldJacobian_apply, hd.fderiv, planarProj] at h01

/-- The origin `0` is a linearly zero equilibrium of `planarLinearlyZeroField`
(`x ↦ (x₀², x₁²)`). -/
theorem isLinearlyZeroPlanarEq_planarLinearlyZeroField_zero :
    IsLinearlyZeroPlanarEq planarLinearlyZeroField 0 := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_planarCoord 0 0).pow 2
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_planarCoord 1 0).pow 2
  have hd : HasFDerivAt planarLinearlyZeroField
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)) 0 := by
    unfold planarLinearlyZeroField
    exact hasFDerivAt_mkPlanar h0 h1
  have hJ := planarFieldJacobian_of_hasFDerivAt hd
  refine ⟨hd.differentiableAt, by simp [planarLinearlyZeroField], ?_⟩
  rw [hJ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Witnesses

end PaperLib.Dynamics
