module

public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Zero-to-Node Split Spectral Deferred Correction and Preconditioners

Right-endpoint Legendre–Gauss–Radau quadrature on `[0, 1]` and unified classical collocation
Butcher tableaus (`gaussCollocation`, `radauRightCollocation`, `lobattoCollocation`), zero-to-node
preconditioned Richardson spectral deferred correction (SDC) and its lower-triangular Gauss–Seidel
nodal equivalence, fast-wave slow-wave (FWSW) `(Q_Δ^imp, Q_Δ^exp)` split SDC with unconditional
matrix-level consistency, strict-lower slow-matrix necessity, and unique forward-substitution
solvability, together with standard SDC preconditioners (`IE`, `EE`, Weiser `LU`, `MIN-SR-NS`,
`MIN-SR-FLEX`) and their exact nilpotent iteration properties.

## Main declarations

* `Quadrature.gaussRadauRightUnitNodes`, `Quadrature.gaussRadauRightUnitRule`,
  `Quadrature.strictMono_gaussRadauRightUnitNodes`,
  `Quadrature.injective_gaussRadauRightUnitNodes`,
  `Quadrature.gaussRadauRightUnitNodes_mem_Ioc`, `Quadrature.gaussRadauRightUnitNodes_last`,
  `Quadrature.isExactOfDegree_gaussRadauRightUnitRule`,
  `Quadrature.gaussRadauRightUnitRule_eq_interpolatoryUnitRule`,
  `Quadrature.isPositive_gaussRadauRightUnitRule`,
  `Quadrature.weightNorm_gaussRadauRightUnitRule`,
  `Quadrature.gaussLegendreUnitNodes_last_lt_one`,
  `Quadrature.gaussLegendreUnitNodes_last_ne_one`: right-endpoint Gauss–Radau quadrature on
  `[0, 1]` and endpoint separation from Gauss–Legendre nodes.
* `ButcherTableau.radauRightCollocation`, `ButcherTableau.lobattoCollocation`,
  `ButcherTableau.radauRightCollocation_hasStageOrder`,
  `ButcherTableau.radauRightCollocation_hasQuadratureOrder`,
  `ButcherTableau.radauRightCollocation_isStifflyAccurate`,
  `ButcherTableau.radauRightCollocation_zero_eq_backwardEuler`,
  `ButcherTableau.lobattoCollocation_hasStageOrder`,
  `ButcherTableau.lobattoCollocation_hasQuadratureOrder`,
  `ButcherTableau.lobattoCollocation_isStifflyAccurate`,
  `ButcherTableau.not_gaussCollocation_zero_isStifflyAccurate`: unified stage order, quadrature
  order, and stiff accuracy of Gauss–Radau and Gauss–Lobatto collocation tableaus.
* `SpectralDeferredCorrection.IsCollocationSol`, `SpectralDeferredCorrection.richardsonSweep`,
  `SpectralDeferredCorrection.richardsonSweep_eq`,
  `SpectralDeferredCorrection.richardsonSweep_eq_self_iff`,
  `SpectralDeferredCorrection.preconditionedRichardson_iff`,
  `SpectralDeferredCorrection.preconditionedSweep_nodal_iff`,
  `SpectralDeferredCorrection.preconditionedSweep_explicit_iff`: zero-to-node collocation
  equations, preconditioned Richardson cancellation, and Gauss–Seidel nodal equivalence.
* `SpectralDeferredCorrection.IsSplitMatrixSweep`,
  `SpectralDeferredCorrection.isSplitMatrixSweep_self_iff`,
  `SpectralDeferredCorrection.IsFWSWNodalSweep`,
  `SpectralDeferredCorrection.isFWSWNodalSweep_iff_isSplitMatrixSweep`,
  `SpectralDeferredCorrection.isFWSWNodalSweep_self_iff_isCollocationSol`,
  `SpectralDeferredCorrection.isFWSWNodalSweep_self_iff_of_lower`,
  `SpectralDeferredCorrection.not_isFWSWNodalSweep_self_of_isCollocationSol`,
  `SpectralDeferredCorrection.fwswNodalSweep`,
  `SpectralDeferredCorrection.isFWSWNodalSweep_fwswNodalSweep`,
  `SpectralDeferredCorrection.isFWSWNodalSweep_iff_eq_fwswNodalSweep`,
  `SpectralDeferredCorrection.existsUnique_isFWSWNodalSweep`,
  `SpectralDeferredCorrection.collocationReadout`: general `(Q_Δ^imp, Q_Δ^exp)` split and FWSW
  nodal SDC sweeps, slow-diagonal stationary obstruction, and unique forward solvability.
* `SpectralDeferredCorrection.qDeltaIE`, `SpectralDeferredCorrection.sum_qDeltaIE`,
  `SpectralDeferredCorrection.qDeltaEE`, `SpectralDeferredCorrection.pow_qDeltaEE_eq_zero`,
  `SpectralDeferredCorrection.sum_qDeltaEE_of_pos`, `SpectralDeferredCorrection.IsWeiserLU`,
  `SpectralDeferredCorrection.qDeltaLU`,
  `SpectralDeferredCorrection.IsWeiserLU.pow_one_sub_inv_mul_eq_zero`,
  `SpectralDeferredCorrection.exists_isWeiserLU_radauRightCollocation_one`,
  `SpectralDeferredCorrection.not_isUnit_of_isWeiserLU_lobattoCollocation`,
  `SpectralDeferredCorrection.qDeltaMinSRNS`,
  `SpectralDeferredCorrection.collocation_matrix_sub_qDeltaMinSRNS_fin_one`,
  `SpectralDeferredCorrection.sq_collocation_matrix_sub_qDeltaMinSRNS_fin_two`,
  `SpectralDeferredCorrection.qDeltaMinSRFlex`,
  `SpectralDeferredCorrection.diagonal_inv_mul_collocation_mulVec_vandermonde`,
  `SpectralDeferredCorrection.prod_one_sub_qDeltaMinSRFlex_inv_mul_collocation`: Euler, Weiser
  transpose-LU, and Čaklović–Lunet–Götschel–Ruprecht minimal-spectral-radius preconditioners and
  their non-stiff and stiff-limit nilpotency theorems.

## References

* Alex Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, et al., *Fast-wave
  slow-wave spectral deferred correction methods applied to the compressible Euler equations*,
  arXiv:2505.15985 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Matrix

/-! ### 1. Unit-Interval Gauss–Radau Quadrature and Classical Collocation Tableaus -/

namespace Quadrature

/-- The `M + 1` right-endpoint Legendre–Gauss–Radau nodes in `(0, 1]`, obtained by rescaling
`Quadrature.flgrNode (M + 1)` from `(-1, 1]` via `x ↦ (x + 1) / 2`. -/
noncomputable def gaussRadauRightUnitNodes (M : ℕ) : Fin (M + 1) → ℝ :=
  fun j ↦ (flgrNode (M + 1) j + 1) / 2

theorem gaussRadauRightUnitNodes_def (M : ℕ) :
    gaussRadauRightUnitNodes M = fun j ↦ (flgrNode (M + 1) j + 1) / 2 := rfl

@[simp, grind =] theorem gaussRadauRightUnitNodes_apply (M : ℕ) (j : Fin (M + 1)) :
    gaussRadauRightUnitNodes M j = (flgrNode (M + 1) j + 1) / 2 := rfl

/-- The `(M + 1)`-point right-endpoint Legendre–Gauss–Radau unit quadrature rule on `[0, 1]`, with
nodes `gaussRadauRightUnitNodes M` and rescaled weights `(1 / 2) * flgrWeight (M + 1) i`. -/
noncomputable def gaussRadauRightUnitRule (M : ℕ) : UnitRule (M + 1) where
  nodes := gaussRadauRightUnitNodes M
  weights i := (1 / 2 : ℝ) * flgrWeight (M + 1) i

theorem gaussRadauRightUnitRule_def (M : ℕ) :
    gaussRadauRightUnitRule M =
      ⟨gaussRadauRightUnitNodes M, fun i ↦ (1 / 2 : ℝ) * flgrWeight (M + 1) i⟩ := rfl

@[simp, grind =] theorem gaussRadauRightUnitRule_nodes (M : ℕ) :
    (gaussRadauRightUnitRule M).nodes = gaussRadauRightUnitNodes M := rfl

@[simp, grind =] theorem gaussRadauRightUnitRule_weights (M : ℕ) (i : Fin (M + 1)) :
    (gaussRadauRightUnitRule M).weights i = (1 / 2 : ℝ) * flgrWeight (M + 1) i := rfl

/-- The right-endpoint Gauss–Radau unit nodes are strictly increasing. -/
theorem strictMono_gaussRadauRightUnitNodes (M : ℕ) :
    StrictMono (gaussRadauRightUnitNodes M) := fun _ _ hij ↦ by
  simp only [gaussRadauRightUnitNodes_apply]; linarith [strictMono_flgrNode (M + 1) hij]

/-- The right-endpoint Gauss–Radau unit nodes are pairwise distinct. -/
theorem injective_gaussRadauRightUnitNodes (M : ℕ) :
    Function.Injective (gaussRadauRightUnitNodes M) :=
  (strictMono_gaussRadauRightUnitNodes M).injective

/-- Every right-endpoint Gauss–Radau unit node lies in the half-open unit interval `(0, 1]`. -/
theorem gaussRadauRightUnitNodes_mem_Ioc (M : ℕ) (j : Fin (M + 1)) :
    gaussRadauRightUnitNodes M j ∈ Set.Ioc (0 : ℝ) 1 := by
  have hj := flgrNode_mem_Ioc (M + 1) j
  exact ⟨by simp [gaussRadauRightUnitNodes_apply]; linarith [hj.1],
    by simp [gaussRadauRightUnitNodes_apply]; linarith [hj.2]⟩

/-- Every right-endpoint Gauss–Radau unit node lies in `[0, 1]`. -/
theorem gaussRadauRightUnitNodes_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    gaussRadauRightUnitNodes M j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (gaussRadauRightUnitNodes_mem_Ioc M j)

/-- Every right-endpoint Gauss–Radau unit node is strictly positive, hence nonzero. -/
theorem gaussRadauRightUnitNodes_ne_zero (M : ℕ) (j : Fin (M + 1)) :
    gaussRadauRightUnitNodes M j ≠ 0 :=
  (gaussRadauRightUnitNodes_mem_Ioc M j).1.ne'

/-- The final right-endpoint Gauss–Radau unit node equals `1`. -/
@[grind =] theorem gaussRadauRightUnitNodes_last (M : ℕ) :
    gaussRadauRightUnitNodes M (Fin.last M) = 1 := by
  rw [gaussRadauRightUnitNodes_apply, flgrNode_last]; norm_num

/-- All nodes of `gaussRadauRightUnitRule M` lie in `[0, 1]`. -/
theorem isInUnitInterval_gaussRadauRightUnitRule (M : ℕ) :
    (gaussRadauRightUnitRule M).IsInUnitInterval :=
  (UnitRule.isInUnitInterval_iff _).mpr (gaussRadauRightUnitNodes_mem_Icc M)

/-- Every quadrature weight of `gaussRadauRightUnitRule M` is strictly positive. -/
theorem isPositive_gaussRadauRightUnitRule (M : ℕ) :
    (gaussRadauRightUnitRule M).IsPositive :=
  (UnitRule.isPositive_iff _).mpr fun i ↦ by
    rw [gaussRadauRightUnitRule_weights]; exact mul_pos (by norm_num) (flgrWeight_pos (M + 1) i)

/-- **Right Gauss–Radau polynomial exactness on `[0, 1]`**: the `(M + 1)`-point rule
`gaussRadauRightUnitRule M` integrates every polynomial of degree at most `2 * M` exactly over
`[0, 1]`. -/
theorem isExactOfDegree_gaussRadauRightUnitRule (M : ℕ) :
    (gaussRadauRightUnitRule M).IsExactOfDegree (2 * M) := by
  rw [UnitRule.isExactOfDegree_iff]
  intro p hp
  let aff : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)
  let q : ℝ[X] := p.comp aff
  have haff_deg : aff.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
  have hq_deg : q.natDegree ≤ 2 * M :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans (by simpa using hp)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval ((x + 1) / 2) := fun x ↦ by
    simp only [q, aff, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; ring_nf
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ p.eval t) (c := (1 / 2 : ℝ)) (by norm_num) (1 / 2 : ℝ)
  have ha : (1 / 2 : ℝ) * (-1 : ℝ) + 1 / 2 = 0 := by norm_num
  have hb : (1 / 2 : ℝ) * (1 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [ha, hb, smul_eq_mul] at hcomp
  have hint : ∫ t in (0 : ℝ)..1, p.eval t = (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, q.eval x := by
    have hcongr : (∫ x in (-1 : ℝ)..1, q.eval x) =
        ∫ x in (-1 : ℝ)..1, p.eval ((1 / 2 : ℝ) * x + 1 / 2) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hq_eval x]; congr 1; ring
    rw [hcongr, hcomp]; ring
  rw [hint, integral_poly_eq_sum_flgrWeight M hq_deg, UnitRule.eval_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [gaussRadauRightUnitRule_weights, gaussRadauRightUnitRule_nodes,
      gaussRadauRightUnitNodes_apply, hq_eval, smul_eq_mul, mul_assoc]

/-- `gaussRadauRightUnitRule M` coincides with the interpolatory unit quadrature rule on
`gaussRadauRightUnitNodes M`. -/
theorem gaussRadauRightUnitRule_eq_interpolatoryUnitRule (M : ℕ) :
    gaussRadauRightUnitRule M = interpolatoryUnitRule (gaussRadauRightUnitNodes M) :=
  eq_interpolatoryUnitRule_of_isExactOfDegree (injective_gaussRadauRightUnitNodes M)
    ((isExactOfDegree_gaussRadauRightUnitRule M).mono (by omega))

/-- The `ℓ¹` weight norm of `gaussRadauRightUnitRule M` equals `1`. -/
@[grind =] theorem weightNorm_gaussRadauRightUnitRule (M : ℕ) :
    (gaussRadauRightUnitRule M).weightNorm = 1 :=
  UnitRule.weightNorm_eq_one_of_isPositive (isPositive_gaussRadauRightUnitRule M)
    (isExactOfDegree_gaussRadauRightUnitRule M)

/-- The final `(M + 1)`-point Gauss–Legendre node on `[0, 1]` is strictly less than `1`. -/
theorem gaussLegendreUnitNodes_last_lt_one (M : ℕ) :
    gaussLegendreUnitNodes M (Fin.last M) < 1 :=
  (gaussLegendreUnitNodes_mem_Ioo M (Fin.last M)).2

/-- The final `(M + 1)`-point Gauss–Legendre node on `[0, 1]` is distinct from `1`. -/
theorem gaussLegendreUnitNodes_last_ne_one (M : ℕ) :
    gaussLegendreUnitNodes M (Fin.last M) ≠ 1 :=
  (gaussLegendreUnitNodes_last_lt_one M).ne

end Quadrature

namespace ButcherTableau

/-- The `(M + 1)`-stage right Gauss–Radau (Radau IIA) collocation Runge–Kutta Butcher tableau
generated by `Quadrature.gaussRadauRightUnitNodes M`. -/
noncomputable def radauRightCollocation (M : ℕ) : ButcherTableau (M + 1) :=
  collocation (Quadrature.gaussRadauRightUnitNodes M)

theorem radauRightCollocation_def (M : ℕ) :
    radauRightCollocation M = collocation (Quadrature.gaussRadauRightUnitNodes M) := rfl

@[simp, grind =] theorem radauRightCollocation_matrix_apply (M : ℕ) (m r : Fin (M + 1)) :
    (radauRightCollocation M).matrix m r =
      ∫ τ in (0 : ℝ)..Quadrature.gaussRadauRightUnitNodes M m,
        (Lagrange.basis Finset.univ (Quadrature.gaussRadauRightUnitNodes M) r).eval τ := rfl

@[simp, grind =] theorem radauRightCollocation_weights_apply (M : ℕ) (r : Fin (M + 1)) :
    (radauRightCollocation M).weights r =
      ∫ τ in (0 : ℝ)..1,
        (Lagrange.basis Finset.univ (Quadrature.gaussRadauRightUnitNodes M) r).eval τ := rfl

@[simp, grind =] theorem radauRightCollocation_nodes_apply (M : ℕ) (m : Fin (M + 1)) :
    (radauRightCollocation M).nodes m = Quadrature.gaussRadauRightUnitNodes M m := rfl

/-- The weights of `radauRightCollocation M` coincide with those of
`Quadrature.gaussRadauRightUnitRule M`. -/
theorem radauRightCollocation_weights_eq_gaussRadauRightUnitRule (M : ℕ) :
    (radauRightCollocation M).weights = (Quadrature.gaussRadauRightUnitRule M).weights := by
  rw [radauRightCollocation_def, collocation_weights_eq_interpolatoryUnitRule,
    ← Quadrature.gaussRadauRightUnitRule_eq_interpolatoryUnitRule]

/-- Every quadrature weight of `radauRightCollocation M` is strictly positive. -/
theorem radauRightCollocation_weights_pos (M : ℕ) (r : Fin (M + 1)) :
    0 < (radauRightCollocation M).weights r := by
  rw [radauRightCollocation_weights_eq_gaussRadauRightUnitRule]
  exact (Quadrature.UnitRule.isPositive_iff _).mp
    (Quadrature.isPositive_gaussRadauRightUnitRule M) r

/-- The `ℓ¹` weight norm of `radauRightCollocation M` equals `1`. -/
@[simp, grind =] theorem radauRightCollocation_weightNorm (M : ℕ) :
    (radauRightCollocation M).weightNorm = 1 := by
  rw [radauRightCollocation_def, collocation_weightNorm_eq_interpolatoryUnitRule,
    ← Quadrature.gaussRadauRightUnitRule_eq_interpolatoryUnitRule,
    Quadrature.weightNorm_gaussRadauRightUnitRule]

/-- Every `(M + 1)`-stage right Gauss–Radau collocation tableau satisfies stage order `C(M + 1)`. -/
theorem radauRightCollocation_hasStageOrder (M : ℕ) :
    (radauRightCollocation M).HasStageOrder (M + 1) :=
  collocation_hasStageOrder (Quadrature.injective_gaussRadauRightUnitNodes M)

/-- Every right Gauss–Radau collocation tableau is node-consistent. -/
theorem radauRightCollocation_isNodeConsistent (M : ℕ) :
    (radauRightCollocation M).IsNodeConsistent :=
  collocation_isNodeConsistent (Quadrature.injective_gaussRadauRightUnitNodes M)

/-- Every `(M + 1)`-stage right Gauss–Radau collocation tableau satisfies quadrature order
`B(2M + 1)`. -/
theorem radauRightCollocation_hasQuadratureOrder (M : ℕ) :
    (radauRightCollocation M).HasQuadratureOrder (2 * M + 1) := by
  refine collocation_hasQuadratureOrder ?_
  rw [← Quadrature.gaussRadauRightUnitRule_eq_interpolatoryUnitRule]
  exact Quadrature.isExactOfDegree_gaussRadauRightUnitRule M

/-- Every `(M + 1)`-stage right Gauss–Radau collocation tableau is stiffly accurate. -/
theorem radauRightCollocation_isStifflyAccurate (M : ℕ) :
    (radauRightCollocation M).IsStifflyAccurate :=
  collocation_isStifflyAccurate_of_last_eq_one (Quadrature.gaussRadauRightUnitNodes_last M)

/-- The `1`-stage right Gauss–Radau collocation tableau (`M = 0`) coincides with
`backwardEulerTableau`. -/
theorem radauRightCollocation_zero_eq_backwardEuler :
    radauRightCollocation 0 = backwardEulerTableau := by
  have hbasis : Lagrange.basis Finset.univ (Quadrature.gaussRadauRightUnitNodes 0) 0 = 1 := by
    rw [Lagrange.basis]; simp
  have hnode0 : Quadrature.gaussRadauRightUnitNodes 0 0 = 1 :=
    Quadrature.gaussRadauRightUnitNodes_last 0
  ext m r
  · rw [Fin.eq_zero m, Fin.eq_zero r, radauRightCollocation_matrix_apply, hnode0, hbasis,
      backwardEulerTableau_matrix_apply]; simp
  · rw [Fin.eq_zero m, radauRightCollocation_weights_apply, hbasis,
      backwardEulerTableau_weights_apply]; simp
  · rw [Fin.eq_zero m, radauRightCollocation_nodes_apply, hnode0, backwardEulerTableau_nodes_apply]

/-- The `(M + 1)`-stage Gauss–Lobatto–Legendre (Lobatto IIIA) collocation Runge–Kutta Butcher
tableau generated by `Quadrature.gaussLobattoUnitNodes M`. -/
noncomputable def lobattoCollocation (M : ℕ) : ButcherTableau (M + 1) :=
  collocation (Quadrature.gaussLobattoUnitNodes M)

theorem lobattoCollocation_def (M : ℕ) :
    lobattoCollocation M = collocation (Quadrature.gaussLobattoUnitNodes M) := rfl

@[simp, grind =] theorem lobattoCollocation_matrix_apply (M : ℕ) (m r : Fin (M + 1)) :
    (lobattoCollocation M).matrix m r =
      ∫ τ in (0 : ℝ)..Quadrature.gaussLobattoUnitNodes M m,
        (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes M) r).eval τ := rfl

@[simp, grind =] theorem lobattoCollocation_weights_apply (M : ℕ) (r : Fin (M + 1)) :
    (lobattoCollocation M).weights r =
      ∫ τ in (0 : ℝ)..1,
        (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes M) r).eval τ := rfl

@[simp, grind =] theorem lobattoCollocation_nodes_apply (M : ℕ) (m : Fin (M + 1)) :
    (lobattoCollocation M).nodes m = Quadrature.gaussLobattoUnitNodes M m := rfl

/-- The weights of `lobattoCollocation M` coincide with those of
`Quadrature.gaussLobattoUnitRule M`. -/
theorem lobattoCollocation_weights_eq_gaussLobattoUnitRule (M : ℕ) :
    (lobattoCollocation M).weights = (Quadrature.gaussLobattoUnitRule M).weights :=
  collocation_weights_eq_interpolatoryUnitRule (Quadrature.gaussLobattoUnitNodes M)

/-- For `1 ≤ M`, every quadrature weight of `lobattoCollocation M` is strictly positive. -/
theorem lobattoCollocation_weights_pos {M : ℕ} (hM : 1 ≤ M) (r : Fin (M + 1)) :
    0 < (lobattoCollocation M).weights r := by
  rw [lobattoCollocation_weights_eq_gaussLobattoUnitRule]
  exact (Quadrature.UnitRule.isPositive_iff _).mp (Quadrature.isPositive_gaussLobattoUnitRule hM) r

/-- For `1 ≤ M`, the `ℓ¹` weight norm of `lobattoCollocation M` equals `1`. -/
theorem lobattoCollocation_weightNorm {M : ℕ} (hM : 1 ≤ M) :
    (lobattoCollocation M).weightNorm = 1 := by
  rw [lobattoCollocation_def, collocation_weightNorm_eq_interpolatoryUnitRule,
    ← Quadrature.gaussLobattoUnitRule_def, Quadrature.weightNorm_gaussLobattoUnitRule hM]

/-- The initial row of `lobattoCollocation M` vanishes identically since `ξ_0 = 0`. -/
@[grind =] theorem lobattoCollocation_matrix_zero_row (M : ℕ) (r : Fin (M + 1)) :
    (lobattoCollocation M).matrix 0 r = 0 :=
  collocation_matrix_of_node_zero (Quadrature.gaussLobattoUnitNodes_zero M) r

/-- Every `(M + 1)`-stage Gauss–Lobatto collocation tableau satisfies stage order `C(M + 1)`. -/
theorem lobattoCollocation_hasStageOrder (M : ℕ) :
    (lobattoCollocation M).HasStageOrder (M + 1) :=
  collocation_hasStageOrder (Quadrature.injective_gaussLobattoUnitNodes M)

/-- Every Gauss–Lobatto collocation tableau is node-consistent. -/
theorem lobattoCollocation_isNodeConsistent (M : ℕ) :
    (lobattoCollocation M).IsNodeConsistent :=
  collocation_isNodeConsistent (Quadrature.injective_gaussLobattoUnitNodes M)

/-- For `1 ≤ M`, the `(M + 1)`-stage Gauss–Lobatto collocation tableau satisfies quadrature order
`B(2M)`. -/
theorem lobattoCollocation_hasQuadratureOrder {M : ℕ} (hM : 1 ≤ M) :
    (lobattoCollocation M).HasQuadratureOrder (2 * M) := by
  have hdeg :
      (Quadrature.interpolatoryUnitRule (Quadrature.gaussLobattoUnitNodes M)).IsExactOfDegree
        (2 * M - 1) := by
    rw [← Quadrature.gaussLobattoUnitRule_def]
    exact Quadrature.isExactOfDegree_gaussLobattoUnitRule hM
  have hadd : 2 * M - 1 + 1 = 2 * M := by omega
  simpa [hadd] using collocation_hasQuadratureOrder hdeg

/-- For `1 ≤ M`, the `(M + 1)`-stage Gauss–Lobatto collocation tableau is stiffly accurate. -/
theorem lobattoCollocation_isStifflyAccurate {M : ℕ} (hM : 1 ≤ M) :
    (lobattoCollocation M).IsStifflyAccurate :=
  collocation_isStifflyAccurate_of_last_eq_one (Quadrature.gaussLobattoUnitNodes_last hM)

/-- Unlike Radau and Lobatto collocation, `1`-stage Gauss–Legendre collocation (`M = 0`) is not
stiffly accurate. -/
theorem not_gaussCollocation_zero_isStifflyAccurate :
    ¬ (gaussCollocation 0).IsStifflyAccurate := by
  rw [gaussCollocation_zero_eq_implicitMidpoint]
  exact not_implicitMidpointTableau_isStifflyAccurate

end ButcherTableau

/-! ### 2. Zero-to-Node Preconditioned Richardson SDC and Gauss–Seidel Sweeps -/

namespace SpectralDeferredCorrection

section TriangularSumHelpers

variable {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma sum_fin_lt_eq_sum_filter {α : Type*} [AddCommMonoid α]
    (m : Fin N) (g : Fin N → α) :
    (∑ j : Fin m.val, g ⟨j.val, lt_trans j.isLt m.isLt⟩) =
      ∑ j ∈ Finset.univ.filter (· < m), g j := by
  refine Finset.sum_bij (fun j _ ↦ ⟨j.val, lt_trans j.isLt m.isLt⟩) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
  · intro j hj; exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma sum_eq_diag_add_filter_lt_of_lower {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j : Fin N, i < j → A i j = 0) (m : Fin N) (v : Fin N → E) :
    (∑ j : Fin N, A m j • v j) =
      A m m • v m + ∑ j ∈ Finset.univ.filter (· < m), A m j • v j := by
  have hsub : (∑ j : Fin N, A m j • v j) =
      ∑ j ∈ Finset.univ.filter (· ≤ m), A m j • v j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hlt : m < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [hA m j hlt, zero_smul]
  have hpart : Finset.univ.filter (· ≤ m) = insert m (Finset.univ.filter (· < m)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [hsub, hpart, Finset.sum_insert (by simp)]

private lemma sum_eq_filter_lt_of_strictlyLower {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j : Fin N, i ≤ j → A i j = 0) (m : Fin N) (v : Fin N → E) :
    (∑ j : Fin N, A m j • v j) =
      ∑ j ∈ Finset.univ.filter (· < m), A m j • v j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hle : m ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [hA m j hle, zero_smul]

end TriangularSumHelpers

private lemma eq_iff_of_sub_eq {G : Type*} [AddCommGroup G] {a b c d : G}
    (h : a - b = c - d) : (a = b) ↔ (c = d) := by
  rw [← sub_eq_zero (a := a), ← sub_eq_zero (a := c), h]

section PreconditionedRichardson

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Zero-to-node collocation equation on a real module `E`: `X : Fin N → E` satisfies
`X m - dt • ∑ j, Q m j • f (X j) = x₀` at every node `m : Fin N`. -/
def IsCollocationSol (Q : Matrix (Fin N) (Fin N) ℝ) (f : E → E) (dt : ℝ) (x₀ : E)
    (X : Fin N → E) : Prop :=
  ∀ m : Fin N, X m - dt • ∑ j : Fin N, Q m j • f (X j) = x₀

theorem isCollocationSol_def (Q : Matrix (Fin N) (Fin N) ℝ) (f : E → E) (dt : ℝ) (x₀ : E)
    (X : Fin N → E) :
    IsCollocationSol Q f dt x₀ X =
      ∀ m : Fin N, X m - dt • ∑ j : Fin N, Q m j • f (X j) = x₀ := rfl

@[simp, grind =] theorem isCollocationSol_iff {Q : Matrix (Fin N) (Fin N) ℝ} {f : E → E} {dt : ℝ}
    {x₀ : E} {X : Fin N → E} :
    IsCollocationSol Q f dt x₀ X ↔
      ∀ m : Fin N, X m - dt • ∑ j : Fin N, Q m j • f (X j) = x₀ := Iff.rfl

/-- For any Runge–Kutta Butcher tableau `T`, `IsCollocationSol T.matrix` is equivalent to
`T.IsStageSolution`. -/
theorem isCollocationSol_iff_isStageSolution (T : ButcherTableau N) (f : E → E) (dt : ℝ)
    (x₀ : E) (X : Fin N → E) :
    IsCollocationSol T.matrix f dt x₀ X ↔ T.IsStageSolution f dt x₀ X := by
  rw [isCollocationSol_iff, ButcherTableau.isStageSolution_iff_forall]
  exact forall_congr' fun _ ↦ by rw [sub_eq_iff_eq_add, add_comm, eq_comm]

/-- Unpreconditioned Richardson sweep `m ↦ X m + (x₀ - (X m - dt • ∑ j, Q m j • f (X j)))`
for the zero-to-node collocation equation. -/
def richardsonSweep (Q : Matrix (Fin N) (Fin N) ℝ) (f : E → E) (dt : ℝ) (x₀ : E)
    (X : Fin N → E) : Fin N → E :=
  fun m ↦ X m + (x₀ - (X m - dt • ∑ j : Fin N, Q m j • f (X j)))

theorem richardsonSweep_def (Q : Matrix (Fin N) (Fin N) ℝ) (f : E → E) (dt : ℝ) (x₀ : E)
    (X : Fin N → E) :
    richardsonSweep Q f dt x₀ X =
      fun m ↦ X m + (x₀ - (X m - dt • ∑ j : Fin N, Q m j • f (X j))) := rfl

@[simp, grind =] theorem richardsonSweep_apply (Q : Matrix (Fin N) (Fin N) ℝ) (f : E → E) (dt : ℝ)
    (x₀ : E) (X : Fin N → E) (m : Fin N) :
    richardsonSweep Q f dt x₀ X m =
      X m + (x₀ - (X m - dt • ∑ j : Fin N, Q m j • f (X j))) := rfl

/-- The unpreconditioned Richardson sweep simplifies to the Picard quadrature map
`fun m ↦ x₀ + dt • ∑ j, Q m j • f (X j)`. -/
theorem richardsonSweep_eq (Q : Matrix (Fin N) (Fin N) ℝ) (f : E → E) (dt : ℝ) (x₀ : E)
    (X : Fin N → E) :
    richardsonSweep Q f dt x₀ X = fun m ↦ x₀ + dt • ∑ j : Fin N, Q m j • f (X j) := by
  funext m; rw [richardsonSweep_apply]; abel

/-- Fixed points of `richardsonSweep Q f dt x₀` are precisely the solutions of
`IsCollocationSol Q f dt x₀`. -/
theorem richardsonSweep_eq_self_iff (Q : Matrix (Fin N) (Fin N) ℝ) (f : E → E) (dt : ℝ)
    (x₀ : E) (X : Fin N → E) :
    richardsonSweep Q f dt x₀ X = X ↔ IsCollocationSol Q f dt x₀ X := by
  rw [richardsonSweep_eq, funext_iff, isCollocationSol_iff]
  exact forall_congr' fun _ ↦ by rw [sub_eq_iff_eq_add, add_comm, eq_comm]

/-- **Nonlinear preconditioned Richardson identity**: for any nonlinear `f : E → E` and any
preconditioner matrix `QDelta`, the defect-correction update cancels `X m` identically to yield
`x₀ + dt • ∑ j, (Q m j - QDelta m j) • f (X j)` on the right-hand side. -/
theorem preconditionedRichardson_iff (Q QDelta : Matrix (Fin N) (Fin N) ℝ) (f : E → E)
    (dt : ℝ) (x₀ : E) (X X_next : Fin N → E) (m : Fin N) :
    (X_next m - dt • ∑ j : Fin N, QDelta m j • f (X_next j) =
        (X m - dt • ∑ j : Fin N, QDelta m j • f (X j)) +
          (x₀ - (X m - dt • ∑ j : Fin N, Q m j • f (X j)))) ↔
      (X_next m - dt • ∑ j : Fin N, QDelta m j • f (X_next j) =
        x₀ + dt • ∑ j : Fin N, (Q m j - QDelta m j) • f (X j)) := by
  refine eq_iff_of_sub_eq ?_
  simp_rw [sub_smul, Finset.sum_sub_distrib, smul_sub]
  abel

/-- **Lower-triangular zero-to-node Gauss–Seidel equivalence**: when `QDelta` is lower triangular
(`QDelta.BlockTriangular OrderDual.toDual`), the preconditioned Richardson equation at node `m` is
equivalent to the sequential Gauss–Seidel nodal equation isolating
`(dt * QDelta m m) • f (X_next m)` on the left and strictly earlier updated nodes `j < m` on the
right. -/
theorem preconditionedSweep_nodal_iff {Q QDelta : Matrix (Fin N) (Fin N) ℝ}
    (hQDelta : QDelta.BlockTriangular OrderDual.toDual) (f : E → E) (dt : ℝ) (x₀ : E)
    (X X_next : Fin N → E) (m : Fin N) :
    (X_next m - dt • ∑ j : Fin N, QDelta m j • f (X_next j) =
        x₀ + dt • ∑ j : Fin N, (Q m j - QDelta m j) • f (X j)) ↔
      (X_next m - (dt * QDelta m m) • f (X_next m) =
        x₀ + dt • ∑ j ∈ Finset.univ.filter (· < m), QDelta m j • f (X_next j) +
          dt • ∑ j : Fin N, (Q m j - QDelta m j) • f (X j)) := by
  have hlow : ∀ i j : Fin N, i < j → QDelta i j = 0 := fun _ _ hij ↦ hQDelta hij
  rw [sum_eq_diag_add_filter_lt_of_lower hlow m (fun j ↦ f (X_next j)), smul_add, smul_smul]
  exact eq_iff_of_sub_eq (by abel)

/-- When `QDelta` is strictly lower triangular (`∀ i j, i ≤ j → QDelta i j = 0`), its diagonal
entries vanish and the zero-to-node preconditioned sweep reduces to a purely explicit forward
substitution. -/
theorem preconditionedSweep_explicit_iff {Q QDelta : Matrix (Fin N) (Fin N) ℝ}
    (hQDelta : ∀ i j : Fin N, i ≤ j → QDelta i j = 0) (f : E → E) (dt : ℝ) (x₀ : E)
    (X X_next : Fin N → E) (m : Fin N) :
    QDelta m m = 0 ∧
      ((X_next m - dt • ∑ j : Fin N, QDelta m j • f (X_next j) =
          x₀ + dt • ∑ j : Fin N, (Q m j - QDelta m j) • f (X j)) ↔
        (X_next m =
          x₀ + dt • ∑ j ∈ Finset.univ.filter (· < m), QDelta m j • f (X_next j) +
            dt • ∑ j : Fin N, (Q m j - QDelta m j) • f (X j))) := by
  have hdiag : QDelta m m = 0 := hQDelta m m le_rfl
  have hbt : QDelta.BlockTriangular OrderDual.toDual := fun i j hij ↦ hQDelta i j (le_of_lt hij)
  refine ⟨hdiag, ?_⟩
  rw [preconditionedSweep_nodal_iff hbt f dt x₀ X X_next m, hdiag, mul_zero, zero_smul, sub_zero]

end PreconditionedRichardson

/-! ### 3. Fast-Wave Slow-Wave `(Q_Δ^imp, Q_Δ^exp)` Split Zero-to-Node SDC -/

section SplitFWSW

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Matrix-level split SDC sweep relation for `x' = F(x) + S(x)` with fast preconditioner `QImp`
and slow preconditioner `QExp`. -/
def IsSplitMatrixSweep (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E) (dt : ℝ)
    (x₀ : E) (X X_next : Fin N → E) : Prop :=
  ∀ m : Fin N,
    X_next m - dt • ∑ j : Fin N, QImp m j • F (X_next j) -
        dt • ∑ j : Fin N, QExp m j • S (X_next j) =
      x₀ + dt • ∑ j : Fin N, (Q m j - QImp m j) • F (X j) +
        dt • ∑ j : Fin N, (Q m j - QExp m j) • S (X j)

theorem isSplitMatrixSweep_def (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E)
    (dt : ℝ) (x₀ : E) (X X_next : Fin N → E) :
    IsSplitMatrixSweep Q QImp QExp F S dt x₀ X X_next =
      ∀ m : Fin N,
        X_next m - dt • ∑ j : Fin N, QImp m j • F (X_next j) -
            dt • ∑ j : Fin N, QExp m j • S (X_next j) =
          x₀ + dt • ∑ j : Fin N, (Q m j - QImp m j) • F (X j) +
            dt • ∑ j : Fin N, (Q m j - QExp m j) • S (X j) := rfl

@[simp, grind =] theorem isSplitMatrixSweep_iff {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    {F S : E → E} {dt : ℝ} {x₀ : E} {X X_next : Fin N → E} :
    IsSplitMatrixSweep Q QImp QExp F S dt x₀ X X_next ↔
      ∀ m : Fin N,
        X_next m - dt • ∑ j : Fin N, QImp m j • F (X_next j) -
            dt • ∑ j : Fin N, QExp m j • S (X_next j) =
          x₀ + dt • ∑ j : Fin N, (Q m j - QImp m j) • F (X j) +
            dt • ∑ j : Fin N, (Q m j - QExp m j) • S (X j) := Iff.rfl

/-- **Unconditional split fixed-point consistency**: for completely arbitrary matrices
`QImp, QExp`, `X` is a fixed point of `IsSplitMatrixSweep` if and only if `X` solves the additive
zero-to-node collocation equation `IsCollocationSol Q (fun x ↦ F x + S x) dt x₀ X`. -/
theorem isSplitMatrixSweep_self_iff (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E)
    (dt : ℝ) (x₀ : E) (X : Fin N → E) :
    IsSplitMatrixSweep Q QImp QExp F S dt x₀ X X ↔
      IsCollocationSol Q (fun x ↦ F x + S x) dt x₀ X := by
  rw [isSplitMatrixSweep_iff, isCollocationSol_iff]
  refine forall_congr' fun m ↦ eq_iff_of_sub_eq ?_
  simp_rw [smul_add, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
  abel

/-- Semi-implicit fast-wave slow-wave (FWSW) zero-to-node nodal sweep relation, solving implicitly
only in the diagonal fast term `(dt * QImp m m) • F (X_next m)` while accumulating strictly earlier
nodes `j < m` explicitly for both `F` and `S`. -/
def IsFWSWNodalSweep (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E) (dt : ℝ)
    (x₀ : E) (X X_next : Fin N → E) : Prop :=
  ∀ m : Fin N,
    X_next m - (dt * QImp m m) • F (X_next m) =
      x₀ + dt • ∑ j ∈ Finset.univ.filter (· < m),
          (QImp m j • F (X_next j) + QExp m j • S (X_next j)) +
        dt • ∑ j : Fin N,
          ((Q m j - QImp m j) • F (X j) + (Q m j - QExp m j) • S (X j))

theorem isFWSWNodalSweep_def (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E)
    (dt : ℝ) (x₀ : E) (X X_next : Fin N → E) :
    IsFWSWNodalSweep Q QImp QExp F S dt x₀ X X_next =
      ∀ m : Fin N,
        X_next m - (dt * QImp m m) • F (X_next m) =
          x₀ + dt • ∑ j ∈ Finset.univ.filter (· < m),
              (QImp m j • F (X_next j) + QExp m j • S (X_next j)) +
            dt • ∑ j : Fin N,
              ((Q m j - QImp m j) • F (X j) + (Q m j - QExp m j) • S (X j)) := rfl

@[simp, grind =] theorem isFWSWNodalSweep_iff {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    {F S : E → E} {dt : ℝ} {x₀ : E} {X X_next : Fin N → E} :
    IsFWSWNodalSweep Q QImp QExp F S dt x₀ X X_next ↔
      ∀ m : Fin N,
        X_next m - (dt * QImp m m) • F (X_next m) =
          x₀ + dt • ∑ j ∈ Finset.univ.filter (· < m),
              (QImp m j • F (X_next j) + QExp m j • S (X_next j)) +
            dt • ∑ j : Fin N,
              ((Q m j - QImp m j) • F (X j) + (Q m j - QExp m j) • S (X j)) := Iff.rfl

/-- **FWSW nodal / split matrix equivalence**: when `QImp` is lower triangular
(`∀ i j, i < j → QImp i j = 0`) and `QExp` is strictly lower triangular
(`∀ i j, i ≤ j → QExp i j = 0`), `IsFWSWNodalSweep` is equivalent to `IsSplitMatrixSweep`. -/
theorem isFWSWNodalSweep_iff_isSplitMatrixSweep {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    (hImp : ∀ i j : Fin N, i < j → QImp i j = 0)
    (hExp : ∀ i j : Fin N, i ≤ j → QExp i j = 0)
    (F S : E → E) (dt : ℝ) (x₀ : E) (X X_next : Fin N → E) :
    IsFWSWNodalSweep Q QImp QExp F S dt x₀ X X_next ↔
      IsSplitMatrixSweep Q QImp QExp F S dt x₀ X X_next := by
  rw [isFWSWNodalSweep_iff, isSplitMatrixSweep_iff]
  refine forall_congr' fun m ↦ ?_
  rw [sum_eq_diag_add_filter_lt_of_lower hImp m (fun j ↦ F (X_next j)),
    sum_eq_filter_lt_of_strictlyLower hExp m (fun j ↦ S (X_next j)),
    Finset.sum_add_distrib, Finset.sum_add_distrib, smul_add, smul_add, smul_add, smul_smul]
  exact eq_iff_of_sub_eq (by abel)

/-- **FWSW fixed-point consistency**: when `QImp` is lower triangular and `QExp` is strictly lower
triangular, stationary points of `IsFWSWNodalSweep` coincide with solutions of the additive
zero-to-node collocation equation `IsCollocationSol Q (fun x ↦ F x + S x) dt x₀`. -/
theorem isFWSWNodalSweep_self_iff_isCollocationSol {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    (hImp : ∀ i j : Fin N, i < j → QImp i j = 0)
    (hExp : ∀ i j : Fin N, i ≤ j → QExp i j = 0)
    (F S : E → E) (dt : ℝ) (x₀ : E) (X : Fin N → E) :
    IsFWSWNodalSweep Q QImp QExp F S dt x₀ X X ↔
      IsCollocationSol Q (fun x ↦ F x + S x) dt x₀ X := by
  rw [isFWSWNodalSweep_iff_isSplitMatrixSweep hImp hExp, isSplitMatrixSweep_self_iff]

/-- **Stationary defect of `IsFWSWNodalSweep` under a nonzero slow diagonal**: when both `QImp` and
`QExp` are lower triangular (`∀ i j, i < j → 0`), a stationary point `X` of `IsFWSWNodalSweep`
satisfies the shifted equation
`X m - dt • ∑ j, Q m j • (F (X j) + S (X j)) = x₀ - (dt * QExp m m) • S (X m)` at every node `m`. -/
theorem isFWSWNodalSweep_self_iff_of_lower {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    (hImp : ∀ i j : Fin N, i < j → QImp i j = 0)
    (hExp : ∀ i j : Fin N, i < j → QExp i j = 0)
    (F S : E → E) (dt : ℝ) (x₀ : E) (X : Fin N → E) :
    IsFWSWNodalSweep Q QImp QExp F S dt x₀ X X ↔
      ∀ m : Fin N,
        X m - dt • ∑ j : Fin N, Q m j • (F (X j) + S (X j)) =
          x₀ - (dt * QExp m m) • S (X m) := by
  rw [isFWSWNodalSweep_iff]
  refine forall_congr' fun m ↦ ?_
  have hImpSum := sum_eq_diag_add_filter_lt_of_lower hImp m (fun j ↦ F (X j))
  have hExpSum := sum_eq_diag_add_filter_lt_of_lower hExp m (fun j ↦ S (X j))
  simp_rw [smul_add, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
  rw [hImpSum, hExpSum, smul_add, smul_add, smul_smul, smul_smul]
  exact eq_iff_of_sub_eq (by abel)

/-- **Sharpness / slow-diagonal obstruction**: when `QImp` and `QExp` are lower triangular, if
`dt ≠ 0`, `QExp m m ≠ 0`, and `S (X m) ≠ 0` at some node `m`, then no collocation solution `X` can
be a stationary point of `IsFWSWNodalSweep`. -/
theorem not_isFWSWNodalSweep_self_of_isCollocationSol {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    (hImp : ∀ i j : Fin N, i < j → QImp i j = 0)
    (hExp : ∀ i j : Fin N, i < j → QExp i j = 0)
    {F S : E → E} {dt : ℝ} {x₀ : E} {X : Fin N → E} {m : Fin N}
    (hdt : dt ≠ 0) (hDiag : QExp m m ≠ 0) (hS : S (X m) ≠ 0)
    (hCol : IsCollocationSol Q (fun x ↦ F x + S x) dt x₀ X) :
    ¬ IsFWSWNodalSweep Q QImp QExp F S dt x₀ X X := by
  intro hSweep
  have hm := (isFWSWNodalSweep_self_iff_of_lower hImp hExp F S dt x₀ X).mp hSweep m
  rw [isCollocationSol_iff.mp hCol m] at hm
  have hzero : (dt * QExp m m) • S (X m) = 0 := by
    have hsub : x₀ - (x₀ - (dt * QExp m m) • S (X m)) = x₀ - x₀ :=
      congrArg (x₀ - ·) hm.symm
    simpa using hsub
  exact (smul_eq_zero.mp hzero).elim (mul_ne_zero hdt hDiag) hS

/-- Recursive forward-substitution sweep map for `IsFWSWNodalSweep` given nodal solvers
`solveNode : Fin N → E → E` for `x - (dt * QImp m m) • F x = rhs`. -/
def fwswNodalSweep (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E)
    (solveNode : Fin N → E → E) (dt : ℝ) (x₀ : E) (X : Fin N → E) (m : Fin N) : E :=
  solveNode m
    (x₀ + dt • ∑ j : Fin m.val,
        (QImp m ⟨j.val, lt_trans j.isLt m.isLt⟩ •
            F (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X
              ⟨j.val, lt_trans j.isLt m.isLt⟩) +
          QExp m ⟨j.val, lt_trans j.isLt m.isLt⟩ •
            S (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X
              ⟨j.val, lt_trans j.isLt m.isLt⟩)) +
      dt • ∑ j : Fin N,
        ((Q m j - QImp m j) • F (X j) + (Q m j - QExp m j) • S (X j)))
termination_by m.val

theorem fwswNodalSweep_def (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E)
    (solveNode : Fin N → E → E) (dt : ℝ) (x₀ : E) (X : Fin N → E) :
    fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X = fun m ↦
      solveNode m
        (x₀ + dt • ∑ j ∈ Finset.univ.filter (· < m),
            (QImp m j • F (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X j) +
              QExp m j • S (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X j)) +
          dt • ∑ j : Fin N,
            ((Q m j - QImp m j) • F (X j) + (Q m j - QExp m j) • S (X j))) := by
  funext m
  conv_lhs => rw [fwswNodalSweep]
  rw [sum_fin_lt_eq_sum_filter m
    (fun k ↦ QImp m k • F (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X k) +
      QExp m k • S (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X k))]

@[grind =] theorem fwswNodalSweep_apply (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ) (F S : E → E)
    (solveNode : Fin N → E → E) (dt : ℝ) (x₀ : E) (X : Fin N → E) (m : Fin N) :
    fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X m =
      solveNode m
        (x₀ + dt • ∑ j ∈ Finset.univ.filter (· < m),
            (QImp m j • F (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X j) +
              QExp m j • S (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X j)) +
          dt • ∑ j : Fin N,
            ((Q m j - QImp m j) • F (X j) + (Q m j - QExp m j) • S (X j))) :=
  congrFun (fwswNodalSweep_def Q QImp QExp F S solveNode dt x₀ X) m

@[simp, grind =] theorem fwswNodalSweep_zero [NeZero N] (Q QImp QExp : Matrix (Fin N) (Fin N) ℝ)
    (F S : E → E) (solveNode : Fin N → E → E) (dt : ℝ) (x₀ : E) (X : Fin N → E) :
    fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X 0 =
      solveNode 0
        (x₀ + dt • ∑ j : Fin N,
          ((Q 0 j - QImp 0 j) • F (X j) + (Q 0 j - QExp 0 j) • S (X j))) := by
  rw [fwswNodalSweep_apply]
  have hemp : Finset.univ.filter (· < (0 : Fin N)) = ∅ := by ext j; simp
  rw [hemp, Finset.sum_empty, smul_zero, add_zero]

/-- Whenever `solveNode m` solves `x - (dt * QImp m m) • F x = rhs` at every node `m`,
`fwswNodalSweep` satisfies `IsFWSWNodalSweep`. -/
theorem isFWSWNodalSweep_fwswNodalSweep {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    {F S : E → E} {solveNode : Fin N → E → E} {dt : ℝ}
    (hSolve : ∀ (m : Fin N) (rhs x : E),
      x - (dt * QImp m m) • F x = rhs ↔ x = solveNode m rhs)
    (x₀ : E) (X : Fin N → E) :
    IsFWSWNodalSweep Q QImp QExp F S dt x₀ X
      (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X) :=
  isFWSWNodalSweep_iff.mpr fun m ↦
    (hSolve m _ _).mpr (fwswNodalSweep_apply Q QImp QExp F S solveNode dt x₀ X m)

/-- **Characterization and uniqueness of the FWSW forward-substitution sweep**: under exact nodal
solvers `solveNode`, `Y` satisfies `IsFWSWNodalSweep ... X Y` if and only if
`Y = fwswNodalSweep ... X`. -/
theorem isFWSWNodalSweep_iff_eq_fwswNodalSweep {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    {F S : E → E} {solveNode : Fin N → E → E} {dt : ℝ}
    (hSolve : ∀ (m : Fin N) (rhs x : E),
      x - (dt * QImp m m) • F x = rhs ↔ x = solveNode m rhs)
    (x₀ : E) (X Y : Fin N → E) :
    IsFWSWNodalSweep Q QImp QExp F S dt x₀ X Y ↔
      Y = fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X := by
  refine ⟨fun hY ↦ ?_, fun hEq ↦ hEq ▸ isFWSWNodalSweep_fwswNodalSweep hSolve x₀ X⟩
  funext m
  obtain ⟨k, hk⟩ := m
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let idx : Fin N := ⟨k, hk⟩
    have hm := (hSolve idx _ (Y idx)).mp (isFWSWNodalSweep_iff.mp hY idx)
    rw [hm, fwswNodalSweep_apply]
    congr 1
    have hsum :
        (∑ j ∈ Finset.univ.filter (· < idx), (QImp idx j • F (Y j) + QExp idx j • S (Y j))) =
          ∑ j ∈ Finset.univ.filter (· < idx),
            (QImp idx j • F (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X j) +
              QExp idx j • S (fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X j)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ih j.val (Finset.mem_filter.mp hj).2 j.isLt]
    rw [hsum]

/-- Existence and uniqueness (`∃!`) of the next nodal iterate of `IsFWSWNodalSweep` given unique
nodal solvers. -/
theorem existsUnique_isFWSWNodalSweep {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    {F S : E → E} {solveNode : Fin N → E → E} {dt : ℝ}
    (hSolve : ∀ (m : Fin N) (rhs x : E),
      x - (dt * QImp m m) • F x = rhs ↔ x = solveNode m rhs)
    (x₀ : E) (X : Fin N → E) :
    ∃! Y : Fin N → E, IsFWSWNodalSweep Q QImp QExp F S dt x₀ X Y :=
  ⟨fwswNodalSweep Q QImp QExp F S solveNode dt x₀ X,
    isFWSWNodalSweep_fwswNodalSweep hSolve x₀ X,
    fun _ hY ↦ (isFWSWNodalSweep_iff_eq_fwswNodalSweep hSolve x₀ X _).mp hY⟩

/-- Final split collocation quadrature readout `x₀ + dt • ∑ j, weights j • (F (X j) + S (X j))`. -/
def collocationReadout (weights : Fin N → ℝ) (F S : E → E) (dt : ℝ) (x₀ : E)
    (X : Fin N → E) : E :=
  x₀ + dt • ∑ j : Fin N, weights j • (F (X j) + S (X j))

theorem collocationReadout_def (weights : Fin N → ℝ) (F S : E → E) (dt : ℝ) :
    collocationReadout weights F S dt =
      fun x₀ X ↦ x₀ + dt • ∑ j : Fin N, weights j • (F (X j) + S (X j)) := rfl

@[simp, grind =] theorem collocationReadout_apply (weights : Fin N → ℝ) (F S : E → E) (dt : ℝ)
    (x₀ : E) (X : Fin N → E) :
    collocationReadout weights F S dt x₀ X =
      x₀ + dt • ∑ j : Fin N, weights j • (F (X j) + S (X j)) := rfl

/-- For a Runge–Kutta Butcher tableau `T`, `collocationReadout T.weights F S dt` coincides with
`T.stageOut (fun x ↦ F x + S x) dt`. -/
theorem collocationReadout_eq_stageOut (T : ButcherTableau N) (F S : E → E) (dt : ℝ) (x₀ : E)
    (X : Fin N → E) :
    collocationReadout T.weights F S dt x₀ X = T.stageOut (fun x ↦ F x + S x) dt x₀ X := by
  rw [collocationReadout_apply, ButcherTableau.stageOut_apply]

/-- For a stiffly accurate `(M + 1)`-stage Butcher tableau `T`, the split collocation readout of
any collocation solution coincides with the final stage `X (Fin.last M)`. -/
theorem collocationReadout_eq_last_of_isStifflyAccurate {M : ℕ} {T : ButcherTableau (M + 1)}
    {F S : E → E} {dt : ℝ} {x₀ : E} {X : Fin (M + 1) → E}
    (hSA : T.IsStifflyAccurate)
    (hCol : IsCollocationSol T.matrix (fun x ↦ F x + S x) dt x₀ X) :
    collocationReadout T.weights F S dt x₀ X = X (Fin.last M) := by
  rw [collocationReadout_eq_stageOut]
  exact T.stageOut_eq_last_of_isStageSolution hSA
    ((isCollocationSol_iff_isStageSolution T _ dt x₀ X).mp hCol)

end SplitFWSW

/-! ### 4. Standard SDC Preconditioners (`IE`, `EE`, Weiser `LU`, `MIN-SR-NS`, `MIN-SR-FLEX`) -/

section EulerPreconditioners

/-- Zero-to-node implicit Euler (`IE`) preconditioner matrix on `Fin N`: lower triangular with
subinterval-width entries `ξ 0` at `j = 0` and `ξ j - ξ (j - 1)` for `1 ≤ j ≤ m`. -/
def qDeltaIE {N : ℕ} (ξ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m j ↦
    if j ≤ m then
      if j.val = 0 then ξ j else ξ j - ξ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    else 0

theorem qDeltaIE_def {N : ℕ} (ξ : Fin N → ℝ) :
    qDeltaIE ξ = Matrix.of fun m j ↦
      if j ≤ m then
        if j.val = 0 then ξ j
        else ξ j - ξ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      else 0 := rfl

@[simp, grind =] theorem qDeltaIE_apply {N : ℕ} (ξ : Fin N → ℝ) (m j : Fin N) :
    qDeltaIE ξ m j =
      if j ≤ m then
        if j.val = 0 then ξ j
        else ξ j - ξ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      else 0 := rfl

/-- Above the diagonal (`m < j`), `qDeltaIE ξ m j = 0`. -/
theorem qDeltaIE_apply_of_lt {N : ℕ} (ξ : Fin N → ℝ) {m j : Fin N} (hmj : m < j) :
    qDeltaIE ξ m j = 0 := by
  simp [qDeltaIE_apply, not_le_of_gt hmj]

/-- `qDeltaIE ξ` is lower triangular (`BlockTriangular OrderDual.toDual`). -/
theorem isLowerTriangular_qDeltaIE {N : ℕ} (ξ : Fin N → ℝ) :
    (qDeltaIE ξ).BlockTriangular OrderDual.toDual :=
  fun _ _ hmj ↦ qDeltaIE_apply_of_lt ξ hmj

/-- **Telescoping row sum of `qDeltaIE`**: for every node `m : Fin N`,
`∑ j, qDeltaIE ξ m j = ξ m`. -/
theorem sum_qDeltaIE {N : ℕ} (ξ : Fin N → ℝ) (m : Fin N) :
    ∑ j : Fin N, qDeltaIE ξ m j = ξ m := by
  have hfilter : (∑ j : Fin N, qDeltaIE ξ m j) =
      ∑ j ∈ Finset.univ.filter (· ≤ m), qDeltaIE ξ m j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    exact qDeltaIE_apply_of_lt ξ
      (lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  let g : ℕ → ℝ := fun r ↦ if r = 0 then 0 else if hr : r - 1 < N then ξ ⟨r - 1, hr⟩ else 0
  have hrange : (∑ j ∈ Finset.univ.filter (· ≤ m), qDeltaIE ξ m j) =
      ∑ r ∈ Finset.range (m.val + 1), (g (r + 1) - g r) := by
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    · intro i _ j _ hij; exact Fin.ext hij
    · intro r hr
      have hr_le : r ≤ m.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ⟨⟨r, Nat.lt_of_le_of_lt hr_le m.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_le⟩, rfl⟩
    · intro j hj
      have hle : j ≤ m := (Finset.mem_filter.mp hj).2
      have hj_prev : j.val - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
      simp only [qDeltaIE_apply, hle, ↓reduceIte, g, Nat.add_one_ne_zero, Nat.add_sub_cancel,
        j.isLt, hj_prev, ↓reduceDIte, Fin.eta]
      by_cases hj0 : j.val = 0 <;> simp [hj0]
  rw [hfilter, hrange, Finset.sum_range_sub g (m.val + 1)]
  simp [g, m.isLt]

/-- Zero-to-node explicit Euler (`EE`) preconditioner matrix on `Fin N`: strictly lower triangular
with entries `ξ (j + 1) - ξ j` for `j < m` and `0` for `m ≤ j`. -/
def qDeltaEE {N : ℕ} (ξ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m j ↦
    if hjm : j < m then ξ ⟨j.val + 1, by omega⟩ - ξ j else 0

theorem qDeltaEE_def {N : ℕ} (ξ : Fin N → ℝ) :
    qDeltaEE ξ = Matrix.of fun m j ↦
      if hjm : j < m then ξ ⟨j.val + 1, by omega⟩ - ξ j else 0 := rfl

@[simp, grind =] theorem qDeltaEE_apply {N : ℕ} (ξ : Fin N → ℝ) (m j : Fin N) :
    qDeltaEE ξ m j = if hjm : j < m then ξ ⟨j.val + 1, by omega⟩ - ξ j else 0 := rfl

/-- On and above the diagonal (`m ≤ j`), `qDeltaEE ξ m j = 0`. -/
theorem qDeltaEE_apply_of_le {N : ℕ} (ξ : Fin N → ℝ) {m j : Fin N} (hmj : m ≤ j) :
    qDeltaEE ξ m j = 0 := by
  simp [qDeltaEE_apply, not_lt_of_ge hmj]

/-- Every diagonal entry of `qDeltaEE ξ` vanishes. -/
@[grind =] theorem qDeltaEE_diag {N : ℕ} (ξ : Fin N → ℝ) (m : Fin N) :
    qDeltaEE ξ m m = 0 :=
  qDeltaEE_apply_of_le ξ le_rfl

/-- `qDeltaEE ξ` is strictly lower triangular (`StrictBlockTriangular OrderDual.toDual`). -/
theorem isStrictlyLowerTriangular_qDeltaEE {N : ℕ} (ξ : Fin N → ℝ) :
    (qDeltaEE ξ).StrictBlockTriangular OrderDual.toDual := by
  intro m j hnot
  rw [OrderDual.toDual_le_toDual] at hnot
  exact qDeltaEE_apply_of_le ξ hnot

/-- `qDeltaEE ξ` is lower triangular (`BlockTriangular OrderDual.toDual`). -/
theorem isLowerTriangular_qDeltaEE {N : ℕ} (ξ : Fin N → ℝ) :
    (qDeltaEE ξ).BlockTriangular OrderDual.toDual :=
  (isStrictlyLowerTriangular_qDeltaEE ξ).blockTriangular

/-- **Nilpotency of `qDeltaEE`**: `qDeltaEE ξ ^ N = 0`. -/
theorem pow_qDeltaEE_eq_zero {N : ℕ} (ξ : Fin N → ℝ) :
    qDeltaEE ξ ^ N = 0 := by
  simpa using Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le (isStrictlyLowerTriangular_qDeltaEE ξ)

/-- **Telescoping row sum of `qDeltaEE`**: for `0 < m.val`,
`∑ j, qDeltaEE ξ m j = ξ m - ξ ⟨0, by omega⟩`. -/
theorem sum_qDeltaEE_of_pos {N : ℕ} (ξ : Fin N → ℝ) {m : Fin N} (hm : 0 < m.val) :
    ∑ j : Fin N, qDeltaEE ξ m j = ξ m - ξ ⟨0, by omega⟩ := by
  have hfilter : (∑ j : Fin N, qDeltaEE ξ m j) =
      ∑ j ∈ Finset.univ.filter (· < m), qDeltaEE ξ m j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    exact qDeltaEE_apply_of_le ξ
      (le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  let g : ℕ → ℝ := fun r ↦ if hr : r < N then ξ ⟨r, hr⟩ else 0
  have hrange : (∑ j ∈ Finset.univ.filter (· < m), qDeltaEE ξ m j) =
      ∑ r ∈ Finset.range m.val, (g (r + 1) - g r) := by
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro i _ j _ hij; exact Fin.ext hij
    · intro r hr
      have hr_lt : r < m.val := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_trans hr_lt m.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, rfl⟩
    · intro j hj
      have hlt : j < m := (Finset.mem_filter.mp hj).2
      have hj1 : j.val + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) m.isLt
      simp [qDeltaEE_apply, hlt, g, j.isLt, hj1]
  have h0N : 0 < N := lt_trans hm m.isLt
  rw [hfilter, hrange, Finset.sum_range_sub g m.val]
  simp [g, m.isLt, h0N]

end EulerPreconditioners

section WeiserLU

/-- Weiser's (2015) unpivoted transpose-LU factorization relation `Qᵀ = L * U`, where `L` is unit
lower triangular and `U` is upper triangular (`BlockTriangular id`). -/
def IsWeiserLU {N : ℕ} (Q L U : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  L.IsUnitLowerTriangular ∧ U.BlockTriangular id ∧ Qᵀ = L * U

theorem isWeiserLU_def {N : ℕ} (Q L U : Matrix (Fin N) (Fin N) ℝ) :
    IsWeiserLU Q L U = (L.IsUnitLowerTriangular ∧ U.BlockTriangular id ∧ Qᵀ = L * U) := rfl

@[simp, grind =] theorem isWeiserLU_iff {N : ℕ} {Q L U : Matrix (Fin N) (Fin N) ℝ} :
    IsWeiserLU Q L U ↔ L.IsUnitLowerTriangular ∧ U.BlockTriangular id ∧ Qᵀ = L * U := Iff.rfl

/-- Weiser's `LU` preconditioner matrix `Q_Δ^LU := Uᵀ`. -/
def qDeltaLU {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ := Uᵀ

theorem qDeltaLU_def {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) : qDeltaLU U = Uᵀ := rfl

@[simp, grind =] theorem qDeltaLU_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    qDeltaLU U i j = U j i := rfl

/-- Whenever `U` is upper triangular, `qDeltaLU U` is lower triangular
(`BlockTriangular OrderDual.toDual`). -/
theorem isLowerTriangular_qDeltaLU {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U.BlockTriangular id) :
    (qDeltaLU U).BlockTriangular OrderDual.toDual :=
  fun i j hij ↦ by rw [qDeltaLU_apply]; exact hU hij

/-- Transposing `Qᵀ = L * U` yields `Q = qDeltaLU U * Lᵀ`. -/
theorem IsWeiserLU.eq_qDeltaLU_mul_transpose {N : ℕ} {Q L U : Matrix (Fin N) (Fin N) ℝ}
    (h : IsWeiserLU Q L U) :
    Q = qDeltaLU U * Lᵀ := by
  have hT := congrArg Matrix.transpose h.2.2
  rwa [Matrix.transpose_transpose, Matrix.transpose_mul, ← qDeltaLU_def] at hT

/-- For an upper-triangular real matrix `U`, `IsUnit U` holds if and only if every diagonal pivot
`U i i` is nonzero. -/
theorem isUnit_upper_iff_forall_diag_ne_zero {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U.BlockTriangular id) :
    IsUnit U ↔ ∀ i : Fin N, U i i ≠ 0 := by
  rw [hU.isUnit_iff_forall_isUnit_diag]
  exact forall_congr' fun _ ↦ isUnit_iff_ne_zero

/-- `qDeltaLU U` is invertible (`IsUnit`) if and only if `U` is invertible. -/
theorem isUnit_qDeltaLU_iff {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ} :
    IsUnit (qDeltaLU U) ↔ IsUnit U := by
  rw [qDeltaLU_def, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_transpose]

/-- Under `IsWeiserLU Q L U` and `IsUnit U`, `qDeltaLU U` is invertible. -/
theorem IsWeiserLU.isUnit_qDeltaLU {N : ℕ} {Q L U : Matrix (Fin N) (Fin N) ℝ}
    (_ : IsWeiserLU Q L U) (hU : IsUnit U) :
    IsUnit (qDeltaLU U) :=
  isUnit_qDeltaLU_iff.mpr hU

/-- **Weiser stiff-limit iteration matrix identity**: under `IsWeiserLU Q L U` and `IsUnit U`,
`1 - (qDeltaLU U)⁻¹ * Q = 1 - Lᵀ`. -/
theorem IsWeiserLU.one_sub_inv_mul_eq {N : ℕ} {Q L U : Matrix (Fin N) (Fin N) ℝ}
    (h : IsWeiserLU Q L U) (hU : IsUnit U) :
    1 - (qDeltaLU U)⁻¹ * Q = 1 - Lᵀ := by
  have hdet : IsUnit (qDeltaLU U).det :=
    (Matrix.isUnit_iff_isUnit_det (qDeltaLU U)).mp (isUnit_qDeltaLU_iff.mpr hU)
  rw [h.eq_qDeltaLU_mul_transpose, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mul]

/-- **Strict upper triangularity of the Weiser stiff-limit iteration matrix**: under
`IsWeiserLU Q L U` and `IsUnit U`, `1 - (qDeltaLU U)⁻¹ * Q` is strictly upper triangular. -/
theorem IsWeiserLU.isStrictlyUpperTriangular_one_sub_inv_mul {N : ℕ}
    {Q L U : Matrix (Fin N) (Fin N) ℝ} (h : IsWeiserLU Q L U) (hU : IsUnit U) :
    (1 - (qDeltaLU U)⁻¹ * Q).IsStrictlyUpperTriangular := by
  rw [h.one_sub_inv_mul_eq hU]
  intro i j hji
  change j ≤ i at hji
  rw [Matrix.sub_apply, Matrix.transpose_apply]
  rcases eq_or_lt_of_le hji with rfl | hlt
  · rw [Matrix.one_apply_eq, h.1.apply_diag, sub_self]
  · rw [Matrix.one_apply_ne hlt.ne', h.1.apply_of_lt hlt, sub_self]

/-- **Stiff-limit nilpotency of Weiser's `LU` preconditioner**: under `IsWeiserLU Q L U` and
`IsUnit U`, `(1 - (qDeltaLU U)⁻¹ * Q) ^ N = 0`. -/
theorem IsWeiserLU.pow_one_sub_inv_mul_eq_zero {N : ℕ} {Q L U : Matrix (Fin N) (Fin N) ℝ}
    (h : IsWeiserLU Q L U) (hU : IsUnit U) :
    (1 - (qDeltaLU U)⁻¹ * Q) ^ N = 0 := by
  simpa using Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le
    (h.isStrictlyUpperTriangular_one_sub_inv_mul hU)

/-- **Concrete intended-domain Weiser `LU` witness on 2-stage Radau IIA (`M = 1`)**: the
2-stage right Gauss–Radau collocation matrix `(ButcherTableau.radauRightCollocation 1).matrix`
admits the explicit invertible Weiser `LU` factorization `L = [[1, 0], [-1/5, 1]]`,
`U = [[5/12, 3/4], [0, 2/5]]`. -/
theorem exists_isWeiserLU_radauRightCollocation_one :
    ∃ L U : Matrix (Fin 2) (Fin 2) ℝ,
      IsWeiserLU (ButcherTableau.radauRightCollocation 1).matrix L U ∧ IsUnit U := by
  let Q := (ButcherTableau.radauRightCollocation 1).matrix
  have hξ0 : Quadrature.gaussRadauRightUnitNodes 1 0 = 1 / 3 := by
    rw [Quadrature.gaussRadauRightUnitNodes_apply, Quadrature.flgrNode_two.1]; norm_num
  have hξ1 : Quadrature.gaussRadauRightUnitNodes 1 1 = 1 :=
    Quadrature.gaussRadauRightUnitNodes_last 1
  have hstage := ButcherTableau.hasStageOrder_iff.mp
    (ButcherTableau.radauRightCollocation_hasStageOrder 1)
  have h01 : Q 0 0 + Q 0 1 = 1 / 3 := by
    have h := hstage 0 1 le_rfl (by omega)
    rw [Fin.sum_univ_two] at h
    simp only [ButcherTableau.radauRightCollocation_nodes_apply, hξ0] at h
    norm_num at h; exact h
  have h02 : Q 0 0 * (1 / 3) + Q 0 1 * 1 = (1 / 3 : ℝ) ^ 2 / 2 := by
    have h := hstage 0 2 (by omega) le_rfl
    rw [Fin.sum_univ_two] at h
    simp only [ButcherTableau.radauRightCollocation_nodes_apply, hξ0, hξ1] at h
    linarith
  have h11 : Q 1 0 + Q 1 1 = 1 := by
    have h := hstage 1 1 le_rfl (by omega)
    rw [Fin.sum_univ_two] at h
    simp only [ButcherTableau.radauRightCollocation_nodes_apply, hξ1] at h
    norm_num at h; exact h
  have h12 : Q 1 0 * (1 / 3) + Q 1 1 * 1 = (1 : ℝ) ^ 2 / 2 := by
    have h := hstage 1 2 (by omega) le_rfl
    rw [Fin.sum_univ_two] at h
    simp only [ButcherTableau.radauRightCollocation_nodes_apply, hξ0, hξ1] at h
    linarith
  have hQ : Q 0 0 = 5 / 12 ∧ Q 0 1 = -1 / 12 ∧ Q 1 0 = 3 / 4 ∧ Q 1 1 = 1 / 4 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 / 5 else 0
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 5 / 12 else if i = 0 ∧ j = 1 then 3 / 4
    else if i = 1 ∧ j = 1 then 2 / 5 else 0
  have hU_up : U.BlockTriangular id := fun i j hij ↦ by
    change j < i at hij; fin_cases i <;> fin_cases j <;> simp_all [U]
  refine ⟨L, U, ⟨⟨?_, ?_⟩, hU_up, ?_⟩, (isUnit_upper_iff_forall_diag_ne_zero hU_up).mpr ?_⟩
  · intro i j hij; change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all [L]
  · intro i; fin_cases i <;> simp [L]
  · ext i j
    change Q j i = ∑ k : Fin 2, L i k * U k j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [L, U] <;> linarith [hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2]
  · intro i; fin_cases i <;> norm_num [U]

/-- **Sharpness of `IsUnit U` in Weiser's `LU` preconditioner**: for every `M : ℕ`, any Weiser
`LU` factorization of `(ButcherTableau.lobattoCollocation M).matrix` has singular upper factor `U`
(`¬ IsUnit U`) because the initial Lobatto node `ξ_0 = 0` forces row `0` of `Q` to vanish. -/
theorem not_isUnit_of_isWeiserLU_lobattoCollocation {M : ℕ}
    {L U : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (h : IsWeiserLU (ButcherTableau.lobattoCollocation M).matrix L U) :
    ¬ IsUnit U := by
  intro hU
  have hdetQ : (ButcherTableau.lobattoCollocation M).matrix.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 0 (ButcherTableau.lobattoCollocation_matrix_zero_row M)
  have hdetQT : (ButcherTableau.lobattoCollocation M).matrixᵀ.det = U.det := by
    rw [h.2.2, Matrix.det_mul, Matrix.det_of_isUnitLowerTriangular h.1, one_mul]
  rw [Matrix.det_transpose, hdetQ] at hdetQT
  exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).ne_zero hdetQT.symm

end WeiserLU

section MinimalSpectralRadius

/-- Čaklović–Lunet–Götschel–Ruprecht (2025) non-stiff minimal-spectral-radius diagonal
preconditioner `MIN-SR-NS`: `diag(ξ_0 / N, ..., ξ_{N - 1} / N)`. -/
noncomputable def qDeltaMinSRNS {N : ℕ} (ξ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ ξ i / (N : ℝ)

theorem qDeltaMinSRNS_def {N : ℕ} (ξ : Fin N → ℝ) :
    qDeltaMinSRNS ξ = Matrix.diagonal fun i ↦ ξ i / (N : ℝ) := rfl

@[simp, grind =] theorem qDeltaMinSRNS_apply {N : ℕ} (ξ : Fin N → ℝ) (i j : Fin N) :
    qDeltaMinSRNS ξ i j = if i = j then ξ i / (N : ℝ) else 0 := by
  rw [qDeltaMinSRNS_def, Matrix.diagonal_apply]

/-- Diagonal entry of `qDeltaMinSRNS ξ` at node `i`. -/
@[grind =] theorem qDeltaMinSRNS_diag {N : ℕ} (ξ : Fin N → ℝ) (i : Fin N) :
    qDeltaMinSRNS ξ i i = ξ i / (N : ℝ) := by
  simp [qDeltaMinSRNS_apply]

/-- Off-diagonal entries of `qDeltaMinSRNS ξ` vanish (`i ≠ j`). -/
theorem qDeltaMinSRNS_apply_of_ne {N : ℕ} (ξ : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    qDeltaMinSRNS ξ i j = 0 := by
  simp [qDeltaMinSRNS_apply, hij]

/-- `qDeltaMinSRNS ξ` is lower triangular (since diagonal). -/
theorem isLowerTriangular_qDeltaMinSRNS {N : ℕ} (ξ : Fin N → ℝ) :
    (qDeltaMinSRNS ξ).BlockTriangular OrderDual.toDual :=
  fun i j hij ↦ qDeltaMinSRNS_apply_of_ne ξ (show i < j from hij).ne

/-- Trace of `qDeltaMinSRNS ξ`: `Matrix.trace (qDeltaMinSRNS ξ) = (∑ i, ξ i) / N`. -/
theorem trace_qDeltaMinSRNS {N : ℕ} (ξ : Fin N → ℝ) :
    Matrix.trace (qDeltaMinSRNS ξ) = (∑ i : Fin N, ξ i) / (N : ℝ) := by
  simp [Matrix.trace, Finset.sum_div]

/-- **1-stage non-stiff exactness of `MIN-SR-NS`**: for every `ξ : Fin 1 → ℝ`,
`(ButcherTableau.collocation ξ).matrix - qDeltaMinSRNS ξ = 0`. -/
theorem collocation_matrix_sub_qDeltaMinSRNS_fin_one (ξ : Fin 1 → ℝ) :
    (ButcherTableau.collocation ξ).matrix - qDeltaMinSRNS ξ = 0 := by
  have hinj : Function.Injective ξ := Function.injective_of_subsingleton ξ
  have hcons := (ButcherTableau.collocation_isNodeConsistent hinj) 0
  rw [Fin.sum_univ_one, ButcherTableau.collocation_nodes_apply] at hcons
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.sub_apply, Matrix.zero_apply, ← hcons,
    qDeltaMinSRNS_diag, Nat.cast_one, div_one, sub_self]

/-- **2-stage non-stiff nilpotency of `MIN-SR-NS`**: for any injective `ξ : Fin 2 → ℝ`
(`ξ 0 ≠ ξ 1`), the non-stiff error propagation matrix
`(ButcherTableau.collocation ξ).matrix - qDeltaMinSRNS ξ` is 2-step nilpotent:
`((ButcherTableau.collocation ξ).matrix - qDeltaMinSRNS ξ) ^ 2 = 0`. -/
theorem sq_collocation_matrix_sub_qDeltaMinSRNS_fin_two {ξ : Fin 2 → ℝ}
    (hξ : Function.Injective ξ) :
    ((ButcherTableau.collocation ξ).matrix - qDeltaMinSRNS ξ) ^ 2 = 0 := by
  set Q := (ButcherTableau.collocation ξ).matrix
  have hne : ξ 1 - ξ 0 ≠ 0 := sub_ne_zero.mpr (hξ.ne (by decide))
  have hstage := ButcherTableau.hasStageOrder_iff.mp (ButcherTableau.collocation_hasStageOrder hξ)
  have h01 : Q 0 0 + Q 0 1 = ξ 0 := by
    simpa [Q, Fin.sum_univ_two] using hstage 0 1 le_rfl (by omega)
  have h02 : Q 0 0 * ξ 0 + Q 0 1 * ξ 1 = ξ 0 ^ 2 / 2 := by
    simpa [Q, Fin.sum_univ_two, div_eq_mul_inv] using hstage 0 2 (by omega) le_rfl
  have h11 : Q 1 0 + Q 1 1 = ξ 1 := by
    simpa [Q, Fin.sum_univ_two] using hstage 1 1 le_rfl (by omega)
  have h12 : Q 1 0 * ξ 0 + Q 1 1 * ξ 1 = ξ 1 ^ 2 / 2 := by
    simpa [Q, Fin.sum_univ_two, div_eq_mul_inv] using hstage 1 2 (by omega) le_rfl
  have hQ00 : (ξ 1 - ξ 0) * (Q 0 0 - ξ 0 / 2) = ξ 0 * ξ 1 / 2 := by
    linear_combination h01 * ξ 1 - h02
  have hQ01 : (ξ 1 - ξ 0) * Q 0 1 = -(ξ 0 ^ 2) / 2 := by
    linear_combination h02 - h01 * ξ 0
  have hQ10 : (ξ 1 - ξ 0) * Q 1 0 = ξ 1 ^ 2 / 2 := by
    linear_combination h11 * ξ 1 - h12
  have hQ11 : (ξ 1 - ξ 0) * (Q 1 1 - ξ 1 / 2) = -(ξ 0 * ξ 1) / 2 := by
    linear_combination h12 - h11 * ξ 0
  have hprod : ∀ x y z w : ℝ,
      (ξ 1 - ξ 0) ^ 2 * (x * y + z * w) =
        ((ξ 1 - ξ 0) * x) * ((ξ 1 - ξ 0) * y) + ((ξ 1 - ξ 0) * z) * ((ξ 1 - ξ 0) * w) :=
    fun _ _ _ _ ↦ by ring
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  rw [mul_zero, hprod]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, qDeltaMinSRNS_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, Nat.cast_ofNat, sub_zero]
  · rw [hQ00, hQ01, hQ10]; ring
  · rw [hQ00, hQ01, hQ11]; ring
  · rw [hQ10, hQ00, hQ11]; ring
  · rw [hQ10, hQ01, hQ11]; ring

/-- Čaklović–Lunet–Götschel–Ruprecht (2025) sweep-dependent stiff-limit minimal-spectral-radius
diagonal preconditioner `MIN-SR-FLEX`: `diag(ξ_0 / k, ..., ξ_{N - 1} / k)` at sweep index `k`. -/
noncomputable def qDeltaMinSRFlex {N : ℕ} (ξ : Fin N → ℝ) (k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ ξ i / (k : ℝ)

theorem qDeltaMinSRFlex_def {N : ℕ} (ξ : Fin N → ℝ) (k : ℕ) :
    qDeltaMinSRFlex ξ k = Matrix.diagonal fun i ↦ ξ i / (k : ℝ) := rfl

@[simp, grind =] theorem qDeltaMinSRFlex_apply {N : ℕ} (ξ : Fin N → ℝ) (k : ℕ) (i j : Fin N) :
    qDeltaMinSRFlex ξ k i j = if i = j then ξ i / (k : ℝ) else 0 := by
  rw [qDeltaMinSRFlex_def, Matrix.diagonal_apply]

/-- At `k = N`, `qDeltaMinSRFlex ξ N` coincides with `qDeltaMinSRNS ξ`. -/
theorem qDeltaMinSRFlex_card_eq_qDeltaMinSRNS {N : ℕ} (ξ : Fin N → ℝ) :
    qDeltaMinSRFlex ξ N = qDeltaMinSRNS ξ := rfl

/-- `qDeltaMinSRFlex ξ k` on `Fin (M + 1)` is invertible (`IsUnit`) if and only if `k ≠ 0` and
every node `ξ i` is nonzero. -/
theorem isUnit_qDeltaMinSRFlex_iff {M : ℕ} (ξ : Fin (M + 1) → ℝ) (k : ℕ) :
    IsUnit (qDeltaMinSRFlex ξ k) ↔ k ≠ 0 ∧ ∀ i : Fin (M + 1), ξ i ≠ 0 := by
  rw [qDeltaMinSRFlex_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp_rw [isUnit_iff_ne_zero]
  constructor
  · intro h
    have hk0 : (k : ℝ) ≠ 0 := fun hk ↦ h 0 (by rw [hk, div_zero])
    exact ⟨Nat.cast_ne_zero.mp hk0, fun i hi ↦ h i (by rw [hi, zero_div])⟩
  · rintro ⟨hk, hξ⟩ i
    exact div_ne_zero (hξ i) (Nat.cast_ne_zero.mpr hk)

/-- Explicit inverse of `qDeltaMinSRFlex ξ k` when `k ≠ 0` and all nodes `ξ i` are nonzero. -/
theorem inv_qDeltaMinSRFlex {N : ℕ} {ξ : Fin N → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hξ0 : ∀ i : Fin N, ξ i ≠ 0) :
    (qDeltaMinSRFlex ξ k)⁻¹ = (k : ℝ) • Matrix.diagonal fun i ↦ (ξ i)⁻¹ := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  refine Matrix.inv_eq_right_inv ?_
  rw [qDeltaMinSRFlex_def, Matrix.mul_smul, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
    field_simp [hkR, hξ0 i]
  · simp [hij]

/-- **Vandermonde eigenstructure of `diag(ξ)⁻¹ Q_coll(ξ)`**: for any injective nodes
`ξ : Fin (M + 1) → ℝ` with `∀ i, ξ i ≠ 0` and any `r : Fin (M + 1)`, the monomial Vandermonde
vector `fun i ↦ ξ i ^ (r : ℕ)` is an exact eigenvector of
`Matrix.diagonal (fun i ↦ (ξ i)⁻¹) * (ButcherTableau.collocation ξ).matrix` with eigenvalue
`((r : ℝ) + 1)⁻¹`. -/
theorem diagonal_inv_mul_collocation_mulVec_vandermonde {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξ0 : ∀ i : Fin (M + 1), ξ i ≠ 0) (r : Fin (M + 1)) :
    (Matrix.diagonal (fun i ↦ (ξ i)⁻¹) * (ButcherTableau.collocation ξ).matrix) *ᵥ
        (fun i ↦ ξ i ^ (r : ℕ)) =
      ((r : ℝ) + 1)⁻¹ • (fun i ↦ ξ i ^ (r : ℕ)) := by
  have hstage := ButcherTableau.hasStageOrder_iff.mp (ButcherTableau.collocation_hasStageOrder hξ)
  funext m
  have hm := hstage m (r.val + 1) (Nat.succ_pos _) r.isLt
  simp only [Nat.add_sub_cancel, ButcherTableau.collocation_nodes_apply, Nat.cast_add,
    Nat.cast_one] at hm
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul]
  have hpull :
      (∑ j : Fin (M + 1), (ξ m)⁻¹ * (ButcherTableau.collocation ξ).matrix m j * ξ j ^ (r : ℕ)) =
        (ξ m)⁻¹ * ∑ j : Fin (M + 1), (ButcherTableau.collocation ξ).matrix m j * ξ j ^ (r : ℕ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, hm, pow_succ']
  have hr_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hm_ne : ξ m ≠ 0 := hξ0 m
  field_simp [hr_ne, hm_ne]

private lemma commute_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (a b : ℝ) :
    Commute (1 - a • B) (1 - b • B) := by
  change (1 - a • B) * (1 - b • B) = (1 - b • B) * (1 - a • B)
  simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm a b]; abel

private lemma exists_mul_eq_list_prod_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) :
    ∀ (L : List ℝ) {c : ℝ}, c ∈ L →
      ∃ P : Matrix n n ℝ, (L.map fun a ↦ 1 - a • B).prod = P * (1 - c • B)
  | [], _, hc => nomatch hc
  | a :: tail, c, hc => by
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hc with rfl | htail
    · have hcomm : Commute (1 - c • B) (tail.map fun b ↦ 1 - b • B).prod :=
        Commute.list_prod_right _ _ fun m hm ↦ by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp hm
          exact commute_one_sub_smul B c b
      exact ⟨(tail.map fun b ↦ 1 - b • B).prod, hcomm.eq⟩
    · obtain ⟨P', hP'⟩ := exists_mul_eq_list_prod_one_sub_smul B tail htail
      exact ⟨(1 - a • B) * P', by rw [hP', Matrix.mul_assoc]⟩

/-- **Exact `(M + 1)`-sweep stiff-limit nilpotency of `MIN-SR-FLEX`**: for every `M : ℕ` and every
injective node tuple `ξ : Fin (M + 1) → ℝ` with `∀ i, ξ i ≠ 0`, the product of the `M + 1`
stiff-limit sweep iteration matrices `1 - (qDeltaMinSRFlex ξ (r.val + 1))⁻¹ * Q_coll(ξ)` vanishes
identically. -/
theorem prod_one_sub_qDeltaMinSRFlex_inv_mul_collocation {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξ0 : ∀ i : Fin (M + 1), ξ i ≠ 0) :
    (List.ofFn fun r : Fin (M + 1) ↦
      1 - (qDeltaMinSRFlex ξ (r.val + 1))⁻¹ * (ButcherTableau.collocation ξ).matrix).prod = 0 := by
  let Q := (ButcherTableau.collocation ξ).matrix
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.diagonal (fun i ↦ (ξ i)⁻¹) * Q
  let L : List ℝ := (List.finRange (M + 1)).map fun r : Fin (M + 1) ↦ ((r : ℝ) + 1)
  let P_prod : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := (L.map fun a ↦ 1 - a • B).prod
  have hprod_eq :
      (List.ofFn fun r : Fin (M + 1) ↦ 1 - (qDeltaMinSRFlex ξ (r.val + 1))⁻¹ * Q).prod =
        P_prod := by
    rw [List.ofFn_eq_map]
    dsimp only [P_prod, L]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    rw [Function.comp_apply, inv_qDeltaMinSRFlex (Nat.add_one_ne_zero r.val) hξ0, Matrix.smul_mul]
    simp [B]
  rw [hprod_eq]
  have hann : ∀ r : Fin (M + 1), P_prod *ᵥ (fun i ↦ ξ i ^ (r : ℕ)) = 0 := fun r ↦ by
    have hmem : ((r : ℝ) + 1) ∈ L := List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    obtain ⟨P, hP⟩ := exists_mul_eq_list_prod_one_sub_smul B L hmem
    have heig := diagonal_inv_mul_collocation_mulVec_vandermonde hξ hξ0 r
    have hker : (1 - ((r : ℝ) + 1) • B) *ᵥ (fun i ↦ ξ i ^ (r : ℕ)) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig, smul_smul,
        mul_inv_cancel₀ (by positivity : (r : ℝ) + 1 ≠ 0), one_smul, sub_self]
    change (L.map fun a ↦ 1 - a • B).prod *ᵥ (fun i ↦ ξ i ^ (r : ℕ)) = 0
    rw [hP, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  let V : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.vandermonde ξ
  have hPV : P_prod * V = 0 := by
    ext m r
    have hm := congrFun (hann r) m
    simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hm
  have hdet : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hξ).isUnit
  calc
    P_prod = P_prod * 1 := (Matrix.mul_one P_prod).symm
    _ = P_prod * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv V hdet]
    _ = (P_prod * V) * V⁻¹ := (Matrix.mul_assoc P_prod V V⁻¹).symm
    _ = 0 * V⁻¹ := by rw [hPV]
    _ = 0 := Matrix.zero_mul V⁻¹

/-- Unconditional `(M + 1)`-sweep stiff-limit nilpotency of `MIN-SR-FLEX` on `(M + 1)`-point
Gauss–Legendre collocation nodes. -/
theorem prod_one_sub_qDeltaMinSRFlex_gaussCollocation (M : ℕ) :
    (List.ofFn fun r : Fin (M + 1) ↦
      1 - (qDeltaMinSRFlex (Quadrature.gaussLegendreUnitNodes M) (r.val + 1))⁻¹ *
        (ButcherTableau.gaussCollocation M).matrix).prod = 0 :=
  prod_one_sub_qDeltaMinSRFlex_inv_mul_collocation
    (Quadrature.injective_gaussLegendreUnitNodes M)
    (fun i ↦ (Quadrature.gaussLegendreUnitNodes_mem_Ioo M i).1.ne')

/-- Unconditional `(M + 1)`-sweep stiff-limit nilpotency of `MIN-SR-FLEX` on `(M + 1)`-point right
Gauss–Radau collocation nodes. -/
theorem prod_one_sub_qDeltaMinSRFlex_radauRightCollocation (M : ℕ) :
    (List.ofFn fun r : Fin (M + 1) ↦
      1 - (qDeltaMinSRFlex (Quadrature.gaussRadauRightUnitNodes M) (r.val + 1))⁻¹ *
        (ButcherTableau.radauRightCollocation M).matrix).prod = 0 :=
  prod_one_sub_qDeltaMinSRFlex_inv_mul_collocation
    (Quadrature.injective_gaussRadauRightUnitNodes M)
    (Quadrature.gaussRadauRightUnitNodes_ne_zero M)

end MinimalSpectralRadius

end SpectralDeferredCorrection
