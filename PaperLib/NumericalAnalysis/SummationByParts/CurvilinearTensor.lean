module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-Degree Gauss–Lobatto SBP Operators and Curvilinear Tensor-Product Flux Differencing

Reusable Layer 3 infrastructure for general-degree Gauss–Lobatto–Legendre (GLL) and Gauss–Legendre
(GL) collocation operators on `[-1, 1]`, `d`-dimensional tensor-product quadrature inner products,
curvilinear discrete contravariant metric identities, metric-averaged split-form flux differencing,
and Bassi–Rebay (BR1) viscous interface trace cancellation:

1. **Reference GLL/GL nodes and general-degree GLL FSBP theorem**: `gllRefNodes`, `glRefNodes`,
   `glRefWeights`, `gllDiffMatrix`, `polySubmodule`, `glRefWeights_pos`, `sum_glRefWeights`,
   `glRefWeights_exact`, `gllRefWeights_exact`, `gllDiffMatrix_mulVec_eval_poly`,
   `gll_sbp_identity`, `isFSBPOperator_gll`.
2. **`d`-dimensional tensor-product discrete inner product**: `tensorWeight`, `tensorInner`,
   `tensorScalarInner`, `tensorWeight_pos`, `sum_tensorWeight`, bilinearity,
   `tensorInner_self_nonneg`, `tensorInner_self_eq_zero_iff`, `sum_filter_eq_sum_of_eq_zero`,
   `tensorInner_fin3`.
3. **Curvilinear contravariant metric identities and split-form flux differencing**: `tensorDiff`,
   `SatisfiesMetricIdentities`, `curvilinearFluxDiffDir`, `curvilinearFluxDiff`,
   `curvilinearFluxDiff_const_eq_zero`, `tensorInner_one_curvilinearFluxDiff`,
   `tensorInner_curvilinearFluxDiff_eq_boundary`,
   `tensorInner_curvilinearFluxDiff_eq_sbpBoundaryOp`, `tensorInner_curvilinearFluxDiff_eq_faces`.
4. **Bassi–Rebay (BR1) viscous interface trace cancellation**: `br1_interface_cancellation`.
5. **Non-vacuity and sharpness witnesses**: `gll_sbp_identity_one`, `gll_sbp_identity_two`,
   `isFSBPOperator_gll_two`, `gllRefNodes_two_one`, `shearMetric2D`,
   `satisfiesMetricIdentities_shear2D`, `curvilinearFluxDiff_shear2D_const_eq_zero`, `badMetric1D`,
   `not_satisfiesMetricIdentities_badMetric1D`, `curvilinearFluxDiff_const_ne_zero_of_badMetric1D`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `gllRefNodes`, `glRefNodes`, `glRefWeights`,
  `glRefWeights_pos`, `sum_glRefWeights`, `glRefWeights_exact`, `gllRefWeights_exact`,
  `gllDiffMatrix`, `gllDiffMatrix_mulVec_eval_poly`, `polySubmodule`, `gll_sbp_identity`,
  `isFSBPOperator_gll`, `tensorWeight`, `tensorWeight_pos`, `sum_tensorWeight`, `tensorInner`,
  `tensorScalarInner`, `tensorInner_symm`, `tensorInner_self_nonneg`,
  `tensorInner_self_eq_zero_iff`, `sum_filter_eq_sum_of_eq_zero`, `tensorInner_fin3`, `tensorDiff`,
  `SatisfiesMetricIdentities`, `curvilinearFluxDiffDir`, `curvilinearFluxDiff`,
  `curvilinearFluxDiff_const_eq_zero`, `tensorInner_one_curvilinearFluxDiff`,
  `tensorInner_curvilinearFluxDiff_eq_boundary`,
  `tensorInner_curvilinearFluxDiff_eq_sbpBoundaryOp`,
  `tensorInner_curvilinearFluxDiff_eq_faces`, `br1_interface_cancellation`,
  `gll_sbp_identity_one`, `gll_sbp_identity_two`, `isFSBPOperator_gll_two`, `gllRefNodes_two_one`,
  `shearMetric2D`, `satisfiesMetricIdentities_shear2D`,
  `curvilinearFluxDiff_shear2D_const_eq_zero`, `badMetric1D`,
  `not_satisfiesMetricIdentities_badMetric1D`, `curvilinearFluxDiff_const_ne_zero_of_badMetric1D`.

## References

* Valentin Carlier, Florent Renac, *Invariant domain preserving high-order spectral
  discontinuous approximations of hyperbolic systems*, arXiv:2203.05452 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix Polynomial

/-! ### 1. Reference GLL and GL Nodes/Weights on `[-1, 1]` and General-Degree GLL SBP Theorem -/

section ReferenceGLLAndGL

/-- Reference `(P + 1)`-point Gauss–Lobatto–Legendre (GLL) nodes on `[-1, 1]`. -/
noncomputable def gllRefNodes (P : ℕ) : Fin (P + 1) → ℝ :=
  DiscontinuousGalerkin.gllPhysNodes (-1) 1 P

theorem gllRefNodes_def (P : ℕ) : gllRefNodes P = DiscontinuousGalerkin.gllPhysNodes (-1) 1 P := rfl

@[grind =]
theorem gllRefNodes_apply (P : ℕ) (i : Fin (P + 1)) :
    gllRefNodes P i = DiscontinuousGalerkin.gllPhysNodes (-1) 1 P i := rfl

/-- The initial reference GLL node on `[-1, 1]` is `-1`. -/
@[simp, grind =]
theorem gllRefNodes_zero (P : ℕ) : gllRefNodes P 0 = -1 :=
  DiscontinuousGalerkin.gllPhysNodes_zero (-1) 1 P

/-- For `1 ≤ P`, the final reference GLL node on `[-1, 1]` is `1`. -/
theorem gllRefNodes_last {P : ℕ} (hP : 1 ≤ P) : gllRefNodes P (Fin.last P) = 1 :=
  DiscontinuousGalerkin.gllPhysNodes_last (-1) 1 hP

/-- For `1 ≤ P`, the reference GLL nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_gllRefNodes {P : ℕ} (hP : 1 ≤ P) : StrictMono (gllRefNodes P) :=
  DiscontinuousGalerkin.strictMono_gllPhysNodes (by norm_num) hP

/-- For every `P : ℕ`, the reference GLL nodes on `[-1, 1]` are pairwise distinct. -/
theorem injective_gllRefNodes (P : ℕ) : Function.Injective (gllRefNodes P) :=
  DiscontinuousGalerkin.injective_gllPhysNodes (by norm_num) P

/-- Every reference GLL node lies in `[-1, 1]`. -/
theorem gllRefNodes_mem_Icc (P : ℕ) (i : Fin (P + 1)) : gllRefNodes P i ∈ Set.Icc (-1 : ℝ) 1 :=
  DiscontinuousGalerkin.gllPhysNodes_mem_Icc (by norm_num) P i

/-- For `1 ≤ P`, `gllRefNodes P` forms a closed grid on `[-1, 1]`. -/
theorem isClosedGrid_gllRefNodes {P : ℕ} (hP : 1 ≤ P) : IsClosedGrid (-1) 1 (gllRefNodes P) :=
  ⟨by omega, strictMono_gllRefNodes hP, gllRefNodes_zero P, gllRefNodes_last hP⟩

/-- Reference `(P + 1)`-point Gauss–Legendre (GL) nodes on `(-1, 1)`. -/
noncomputable def glRefNodes (P : ℕ) (i : Fin (P + 1)) : ℝ :=
  DiscontinuousGalerkin.affineFromUnit (-1) 1 (Quadrature.gaussLegendreUnitNodes P i)

theorem glRefNodes_def (P : ℕ) : glRefNodes P =
    fun i ↦ DiscontinuousGalerkin.affineFromUnit (-1) 1 (Quadrature.gaussLegendreUnitNodes P i) :=
  rfl

@[simp, grind =]
theorem glRefNodes_apply (P : ℕ) (i : Fin (P + 1)) : glRefNodes P i =
    DiscontinuousGalerkin.affineFromUnit (-1) 1 (Quadrature.gaussLegendreUnitNodes P i) := rfl

/-- The reference GL nodes on `(-1, 1)` are strictly increasing for every `P : ℕ`. -/
theorem strictMono_glRefNodes (P : ℕ) : StrictMono (glRefNodes P) :=
  (DiscontinuousGalerkin.strictMono_affineFromUnit (by norm_num)).comp
    (Quadrature.strictMono_gaussLegendreUnitNodes P)

/-- The reference GL nodes on `(-1, 1)` are pairwise distinct for every `P : ℕ`. -/
theorem injective_glRefNodes (P : ℕ) : Function.Injective (glRefNodes P) :=
  (strictMono_glRefNodes P).injective

/-- Every reference GL node lies strictly inside the open interval `(-1, 1)`. -/
theorem glRefNodes_mem_Ioo (P : ℕ) (i : Fin (P + 1)) : glRefNodes P i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo P i
  rw [glRefNodes_apply, DiscontinuousGalerkin.affineFromUnit_apply]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Reference `(P + 1)`-point Gauss–Legendre quadrature weights on `[-1, 1]`. -/
noncomputable def glRefWeights (P : ℕ) (i : Fin (P + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule P).weights i

theorem glRefWeights_def (P : ℕ) :
    glRefWeights P = fun i ↦ 2 * (Quadrature.gaussLegendreUnitRule P).weights i := rfl

@[simp, grind =]
theorem glRefWeights_apply (P : ℕ) (i : Fin (P + 1)) :
    glRefWeights P i = 2 * (Quadrature.gaussLegendreUnitRule P).weights i := rfl

/-- Every reference Gauss–Legendre quadrature weight on `[-1, 1]` is strictly positive. -/
theorem glRefWeights_pos (P : ℕ) (i : Fin (P + 1)) : 0 < glRefWeights P i :=
  mul_pos two_pos (Quadrature.isPositive_gaussLegendreUnitRule P i)

/-- The reference Gauss–Legendre quadrature weights on `[-1, 1]` sum to `2`. -/
theorem sum_glRefWeights (P : ℕ) : ∑ i : Fin (P + 1), glRefWeights P i = 2 := by
  simp_rw [glRefWeights_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule P).sum_weights, mul_one]

private lemma exact_ref_of_unitRule {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    ∑ i : Fin n, (2 * Q.weights i) *
        q.eval (DiscontinuousGalerkin.affineFromUnit (-1) 1 (Q.nodes i)) =
      ∫ ξ in (-1 : ℝ)..1, q.eval ξ := by
  let qUnit : ℝ[X] := q.comp (Polynomial.C (-1 : ℝ) + Polynomial.C (2 : ℝ) * Polynomial.X)
  have hlin : (Polynomial.C (-1 : ℝ) + Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_; rw [Polynomial.natDegree_C]
    exact max_le (Nat.zero_le 1) (Polynomial.natDegree_mul_le.trans (by simp))
  have hqUnit_deg : qUnit.natDegree ≤ d := (Polynomial.natDegree_comp_le.trans
    (by simpa using Nat.mul_le_mul_left q.natDegree hlin)).trans hq
  have hexact := hQ qUnit hqUnit_deg; rw [Quadrature.UnitRule.eval_apply] at hexact
  simp_rw [smul_eq_mul, qUnit, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hexact
  have hint := intervalIntegral.smul_integral_comp_add_mul (f := fun ξ : ℝ ↦ q.eval ξ)
    (a := (0 : ℝ)) (b := 1) (2 : ℝ) (-1 : ℝ)
  have h0 : (-1 : ℝ) + 2 * 0 = -1 := by norm_num
  have h1 : (-1 : ℝ) + 2 * 1 = 1 := by norm_num
  rw [h0, h1, smul_eq_mul] at hint; rw [← hint, ← hexact, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [DiscontinuousGalerkin.affineFromUnit_apply]; ring_nf

/-- **Gauss–Legendre polynomial quadrature exactness on `[-1, 1]`** (`q.natDegree ≤ 2 * P + 1`). -/
theorem glRefWeights_exact (P : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ 2 * P + 1) :
    ∑ i : Fin (P + 1), glRefWeights P i * q.eval (glRefNodes P i) =
      ∫ ξ in (-1 : ℝ)..1, q.eval ξ :=
  exact_ref_of_unitRule (Quadrature.isExactOfDegree_gaussLegendreUnitRule P) hq

/-- **General-degree GLL polynomial quadrature exactness on `[-1, 1]`** (`q.natDegree ≤ 2*P - 1`).
-/
theorem gllRefWeights_exact {P : ℕ} (hP : 1 ≤ P) {q : ℝ[X]} (hq : q.natDegree ≤ 2 * P - 1) :
    ∑ i : Fin (P + 1), DiscontinuousGalerkin.gllRefWeights P i * q.eval (gllRefNodes P i) =
      ∫ ξ in (-1 : ℝ)..1, q.eval ξ :=
  exact_ref_of_unitRule (Quadrature.isExactOfDegree_gaussLobattoUnitRule hP) hq

/-- Reference `(P + 1) × (P + 1)` GLL nodal differentiation matrix on `[-1, 1]`. -/
noncomputable def gllDiffMatrix (P : ℕ) : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  DiscontinuousGalerkin.diffMatrix1D (gllRefNodes P)

theorem gllDiffMatrix_def (P : ℕ) :
    gllDiffMatrix P = DiscontinuousGalerkin.diffMatrix1D (gllRefNodes P) := rfl

@[simp, grind =]
theorem gllDiffMatrix_apply (P : ℕ) (i j : Fin (P + 1)) : gllDiffMatrix P i j =
    (Lagrange.basis Finset.univ (gllRefNodes P) j).derivative.eval (gllRefNodes P i) := rfl

/-- Every row of `gllDiffMatrix P` sums to `0`. -/
theorem sum_gllDiffMatrix_row (P : ℕ) (i : Fin (P + 1)) :
    ∑ j : Fin (P + 1), gllDiffMatrix P i j = 0 :=
  DiscontinuousGalerkin.sum_diffMatrix1D_row (injective_gllRefNodes P) i

/-- **Polynomial differentiation exactness of `gllDiffMatrix P`** (`p.natDegree ≤ P`). -/
theorem gllDiffMatrix_mulVec_eval_poly {P : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ P) :
    (gllDiffMatrix P).mulVec (fun i ↦ p.eval (gllRefNodes P i)) =
      fun i ↦ p.derivative.eval (gllRefNodes P i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (P + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp := Lagrange.eq_interpolate (injective_gllRefNodes P).injOn hdeg
  ext i
  have hderiv := congrArg (fun r : ℝ[X] ↦ r.derivative.eval (gllRefNodes P i)) hinterp
  rw [Lagrange.interpolate_apply, map_sum, Polynomial.eval_finsetSum] at hderiv
  rw [hderiv, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, gllDiffMatrix_apply,
    mul_comm]

/-- Submodule `𝒫_P ≤ (ℝ → ℝ)` of real polynomial functions of degree at most `P`. -/
noncomputable def polySubmodule (P : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  (Polynomial.degreeLE ℝ P).map
    ({ toFun := fun p t ↦ p.eval t, map_add' := fun p q ↦ by ext t; exact Polynomial.eval_add,
       map_smul' := fun c p ↦ by ext t; simp } : ℝ[X] →ₗ[ℝ] (ℝ → ℝ))

theorem polySubmodule_def (P : ℕ) : polySubmodule P = (Polynomial.degreeLE ℝ P).map
    ({ toFun := fun p t ↦ p.eval t, map_add' := fun p q ↦ by ext t; exact Polynomial.eval_add,
       map_smul' := fun c p ↦ by ext t; simp } : ℝ[X] →ₗ[ℝ] (ℝ → ℝ)) := rfl

@[simp, grind =]
theorem mem_polySubmodule_iff (P : ℕ) (u : ℝ → ℝ) :
    u ∈ polySubmodule P ↔ ∃ p : ℝ[X], p.natDegree ≤ P ∧ (fun t ↦ p.eval t) = u := by
  rw [polySubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, hpu⟩ ↦ ⟨p, Polynomial.natDegree_le_iff_degree_le.mpr
    (Polynomial.mem_degreeLE.mp hp), hpu⟩,
    fun ⟨p, hp, hpu⟩ ↦ ⟨p, Polynomial.mem_degreeLE.mpr
      (Polynomial.natDegree_le_iff_degree_le.mp hp), hpu⟩⟩

/-- Constant functions belong to `polySubmodule P` for every `P : ℕ`. -/
theorem const_mem_polySubmodule (P : ℕ) (c : ℝ) : (fun _ : ℝ ↦ c) ∈ polySubmodule P :=
  (mem_polySubmodule_iff P _).mpr ⟨Polynomial.C c, by simp, by ext t; simp⟩

/-- The identity function `t ↦ t` belongs to `polySubmodule P` whenever `1 ≤ P`. -/
theorem id_mem_polySubmodule {P : ℕ} (hP : 1 ≤ P) : (fun t : ℝ ↦ t) ∈ polySubmodule P :=
  (mem_polySubmodule_iff P _).mpr ⟨Polynomial.X, Polynomial.natDegree_X_le.trans hP, by ext t; simp⟩

/-- Monotonicity of `polySubmodule` in the polynomial degree `P ≤ Q`. -/
theorem polySubmodule_mono {P Q : ℕ} (hPQ : P ≤ Q) : polySubmodule P ≤ polySubmodule Q := by
  intro u hu; rw [mem_polySubmodule_iff] at hu ⊢
  obtain ⟨p, hp, rfl⟩ := hu; exact ⟨p, hp.trans hPQ, rfl⟩

/-- **General-degree Gauss–Lobatto–Legendre summation-by-parts identity** (`1 ≤ P`). -/
theorem gll_sbp_identity {P : ℕ} (hP : 1 ≤ P) :
    stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights P) (gllDiffMatrix P) +
        (stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights P) (gllDiffMatrix P))ᵀ =
      sbpBoundaryOp (P + 1) := by
  have hP2 : 2 ≤ P + 1 := by omega
  have hinj : Set.InjOn (gllRefNodes P) (Finset.univ : Finset (Fin (P + 1))) :=
    (injective_gllRefNodes P).injOn
  have hbasis_deg : ∀ m : Fin (P + 1),
      (Lagrange.basis Finset.univ (gllRefNodes P) m).natDegree ≤ P := fun m ↦ by
    have hd := Lagrange.degree_basis hinj (Finset.mem_univ m)
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
    exact Polynomial.natDegree_le_iff_degree_le.mpr hd.le
  ext j k
  rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply]
  set ℓj : ℝ[X] := Lagrange.basis Finset.univ (gllRefNodes P) j
  set ℓk : ℝ[X] := Lagrange.basis Finset.univ (gllRefNodes P) k
  have hdeg_prod : (ℓj * ℓk).derivative.natDegree ≤ 2 * P - 1 := by
    have hmul : (ℓj * ℓk).natDegree ≤ P + P :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hbasis_deg j) (hbasis_deg k))
    have hder := Polynomial.natDegree_derivative_le (ℓj * ℓk); omega
  have hkronecker : DiscontinuousGalerkin.gllRefWeights P j * gllDiffMatrix P j k +
      DiscontinuousGalerkin.gllRefWeights P k * gllDiffMatrix P k j =
      ∑ i : Fin (P + 1), DiscontinuousGalerkin.gllRefWeights P i *
        (ℓj * ℓk).derivative.eval (gllRefNodes P i) := by
    have hsingle : ∀ (a : Fin (P + 1)) (q : ℝ[X]),
        ∑ i : Fin (P + 1), DiscontinuousGalerkin.gllRefWeights P i *
            ((Lagrange.basis Finset.univ (gllRefNodes P) a).eval (gllRefNodes P i) *
              q.eval (gllRefNodes P i)) =
          DiscontinuousGalerkin.gllRefWeights P a * q.eval (gllRefNodes P a) := fun a q ↦ by
      rw [Finset.sum_eq_single a]
      · rw [Lagrange.eval_basis_self hinj (Finset.mem_univ a), one_mul]
      · intro i _ hia
        rw [Lagrange.eval_basis_of_ne hia.symm (Finset.mem_univ i), zero_mul, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    have h1 := hsingle j ℓk.derivative; have h2 := hsingle k ℓj.derivative
    change _ = DiscontinuousGalerkin.gllRefWeights P j * gllDiffMatrix P j k at h1
    change _ = DiscontinuousGalerkin.gllRefWeights P k * gllDiffMatrix P k j at h2
    rw [← h1, ← h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    ring
  rw [hkronecker, gllRefWeights_exact hP hdeg_prod]
  have hftc : ∫ ξ in (-1 : ℝ)..1, (ℓj * ℓk).derivative.eval ξ =
      (ℓj * ℓk).eval 1 - (ℓj * ℓk).eval (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ (ℓj * ℓk).hasDerivAt ξ)
      ((continuous_iff_continuousAt.mpr fun ξ ↦
        ((ℓj * ℓk).derivative.hasDerivAt ξ).continuousAt).intervalIntegrable (-1) 1)
  rw [hftc, ← gllRefNodes_zero P, ← gllRefNodes_last hP, Polynomial.eval_mul, Polynomial.eval_mul,
    sbpBoundaryOp_apply_of_two_le hP2]
  have h0_ne_last : (0 : Fin (P + 1)) ≠ Fin.last P := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j = 0
    · subst hj0
      rw [Lagrange.eval_basis_self hinj (Finset.mem_univ 0),
        Lagrange.eval_basis_of_ne h0_ne_last (Finset.mem_univ (Fin.last P))]; simp
    · by_cases hjl : j = Fin.last P
      · subst hjl
        rw [Lagrange.eval_basis_self hinj (Finset.mem_univ (Fin.last P)),
          Lagrange.eval_basis_of_ne h0_ne_last.symm (Finset.mem_univ 0)]
        have hP0 : P ≠ 0 := by omega
        simp [hP0]
      · rw [Lagrange.eval_basis_of_ne hj0 (Finset.mem_univ 0),
          Lagrange.eval_basis_of_ne hjl (Finset.mem_univ (Fin.last P))]
        simp [show j.val ≠ 0 from fun h ↦ hj0 (Fin.ext h), show j.val ≠ P from fun h ↦ hjl
            (Fin.ext h)]
  · have hend : ∀ e : Fin (P + 1), ℓj.eval (gllRefNodes P e) * ℓk.eval (gllRefNodes P e) = 0 :=
      fun e ↦ by
        by_cases hje : j = e
        · subst hje; rw [Lagrange.eval_basis_of_ne (Ne.symm hjk) (Finset.mem_univ _), mul_zero]
        · rw [Lagrange.eval_basis_of_ne hje (Finset.mem_univ _), zero_mul]
    rw [hend (Fin.last P), hend 0, sub_zero]; simp [hjk]

/-- **General-degree Gauss–Lobatto–Legendre FSBP operator theorem** (`1 ≤ P`). -/
theorem isFSBPOperator_gll {P : ℕ} (hP : 1 ≤ P) :
    IsFSBPOperator (polySubmodule P) (gllRefNodes P)
      (DiscontinuousGalerkin.gllRefWeights P) (gllDiffMatrix P) := by
  refine ⟨?_, DiscontinuousGalerkin.gllRefWeights_pos hP, gll_sbp_identity hP⟩
  intro u hu; obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff P u).mp hu
  rw [nodalEval_def, gllDiffMatrix_mulVec_eval_poly hp]
  ext i; rw [nodalDeriv_apply, (p.hasDerivAt (gllRefNodes P i)).deriv]

end ReferenceGLLAndGL

/-! ### 2. `d`-Dimensional Tensor-Product Discrete Inner Product -/

section TensorInnerProduct

/-- `d`-dimensional tensor-product quadrature weight `∏ α : Fin d, ω (idx α)`. -/
def tensorWeight {d N : ℕ} (ω : Fin N → ℝ) (idx : Fin d → Fin N) : ℝ := ∏ α : Fin d, ω (idx α)

theorem tensorWeight_def {d N : ℕ} (ω : Fin N → ℝ) :
    tensorWeight (d := d) ω = fun idx ↦ ∏ α : Fin d, ω (idx α) := rfl

@[simp, grind =]
theorem tensorWeight_apply {d N : ℕ} (ω : Fin N → ℝ) (idx : Fin d → Fin N) :
    tensorWeight ω idx = ∏ α : Fin d, ω (idx α) := rfl

/-- When all 1D weights `ω i` are nonnegative, every tensor weight is nonnegative. -/
theorem tensorWeight_nonneg {d N : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) (idx : Fin d → Fin N) :
    0 ≤ tensorWeight ω idx := Finset.prod_nonneg fun α _ ↦ hω (idx α)

/-- When all 1D weights `ω i` are strictly positive, every tensor weight is strictly positive. -/
theorem tensorWeight_pos {d N : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i) (idx : Fin d → Fin N) :
    0 < tensorWeight ω idx := Finset.prod_pos fun α _ ↦ hω (idx α)

/-- Coordinate factorization of `tensorWeight ω idx` isolating axis `α : Fin d`. -/
theorem tensorWeight_eq_mul_prod_erase {d N : ℕ} (ω : Fin N → ℝ) (α : Fin d)
    (idx : Fin d → Fin N) :
    tensorWeight ω idx = ω (idx α) * ∏ β ∈ Finset.univ.erase α, ω (idx β) := by
  rw [tensorWeight_apply,
    ← Finset.mul_prod_erase Finset.univ (fun β ↦ ω (idx β)) (Finset.mem_univ α)]

/-- The sum of all `d`-dimensional tensor-product weights equals `(∑ i, ω i) ^ d`. -/
theorem sum_tensorWeight {d N : ℕ} (ω : Fin N → ℝ) :
    ∑ idx : Fin d → Fin N, tensorWeight ω idx = (∑ i : Fin N, ω i) ^ d :=
  (Fintype.sum_pow ω d).symm

/-- `d`-dimensional tensor-product discrete inner product on `Fin m → ℝ`-valued grid functions. -/
def tensorInner {d N m : ℕ} (ω : Fin N → ℝ) (a b : (Fin d → Fin N) → (Fin m → ℝ)) : ℝ :=
  ∑ idx : Fin d → Fin N, tensorWeight ω idx * (a idx ⬝ᵥ b idx)

theorem tensorInner_def {d N m : ℕ} (ω : Fin N → ℝ) (a b : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω a b = ∑ idx : Fin d → Fin N, tensorWeight ω idx * (a idx ⬝ᵥ b idx) := rfl

/-- Scalar `d`-dimensional tensor-product discrete inner product. -/
def tensorScalarInner {d N : ℕ} (ω : Fin N → ℝ) (a b : (Fin d → Fin N) → ℝ) : ℝ :=
  ∑ idx : Fin d → Fin N, tensorWeight ω idx * (a idx * b idx)

theorem tensorScalarInner_def {d N : ℕ} (ω : Fin N → ℝ) (a b : (Fin d → Fin N) → ℝ) :
    tensorScalarInner ω a b = ∑ idx : Fin d → Fin N, tensorWeight ω idx * (a idx * b idx) := rfl

/-- Bridge expressing `tensorScalarInner` as `tensorInner` on `Fin 1 → ℝ`. -/
theorem tensorScalarInner_eq_tensorInner {d N : ℕ} (ω : Fin N → ℝ) (a b : (Fin d → Fin N) → ℝ) :
    tensorScalarInner ω a b =
      tensorInner ω (fun idx (_ : Fin 1) ↦ a idx) (fun idx (_ : Fin 1) ↦ b idx) := by
  simp [tensorScalarInner_def, tensorInner_def, dotProduct]

/-- Symmetry of `tensorInner`. -/
theorem tensorInner_symm {d N m : ℕ} (ω : Fin N → ℝ) (a b : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω a b = tensorInner ω b a :=
  Finset.sum_congr rfl fun idx _ ↦ by rw [dotProduct_comm]

/-- Symmetry of `tensorScalarInner`. -/
theorem tensorScalarInner_symm {d N : ℕ} (ω : Fin N → ℝ) (a b : (Fin d → Fin N) → ℝ) :
    tensorScalarInner ω a b = tensorScalarInner ω b a :=
  Finset.sum_congr rfl fun idx _ ↦ by ring

@[simp, grind =]
theorem tensorInner_zero_left {d N m : ℕ} (ω : Fin N → ℝ) (b : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω 0 b = 0 := by simp [tensorInner_def]

@[simp, grind =]
theorem tensorInner_zero_right {d N m : ℕ} (ω : Fin N → ℝ) (a : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω a 0 = 0 := by simp [tensorInner_def]

/-- Left additivity of `tensorInner`. -/
theorem tensorInner_add_left {d N m : ℕ} (ω : Fin N → ℝ)
    (a₁ a₂ b : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω (a₁ + a₂) b = tensorInner ω a₁ b + tensorInner ω a₂ b := by
  simp only [tensorInner_def, Pi.add_apply, add_dotProduct, mul_add, Finset.sum_add_distrib]

/-- Right additivity of `tensorInner`. -/
theorem tensorInner_add_right {d N m : ℕ} (ω : Fin N → ℝ)
    (a b₁ b₂ : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω a (b₁ + b₂) = tensorInner ω a b₁ + tensorInner ω a b₂ := by
  simp only [tensorInner_def, Pi.add_apply, dotProduct_add, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `tensorInner`. -/
theorem tensorInner_smul_left {d N m : ℕ} (ω : Fin N → ℝ) (c : ℝ)
    (a b : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω (c • a) b = c * tensorInner ω a b := by
  simp only [tensorInner_def, Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Right scalar linearity of `tensorInner`. -/
theorem tensorInner_smul_right {d N m : ℕ} (ω : Fin N → ℝ) (c : ℝ)
    (a b : (Fin d → Fin N) → (Fin m → ℝ)) :
    tensorInner ω a (c • b) = c * tensorInner ω a b := by
  simp only [tensorInner_def, Pi.smul_apply, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Left additivity of `tensorScalarInner`. -/
theorem tensorScalarInner_add_left {d N : ℕ} (ω : Fin N → ℝ) (a₁ a₂ b : (Fin d → Fin N) → ℝ) :
    tensorScalarInner ω (a₁ + a₂) b = tensorScalarInner ω a₁ b + tensorScalarInner ω a₂ b := by
  simp only [tensorScalarInner_def, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- Right additivity of `tensorScalarInner`. -/
theorem tensorScalarInner_add_right {d N : ℕ} (ω : Fin N → ℝ) (a b₁ b₂ : (Fin d → Fin N) → ℝ) :
    tensorScalarInner ω a (b₁ + b₂) = tensorScalarInner ω a b₁ + tensorScalarInner ω a b₂ := by
  simp only [tensorScalarInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `tensorScalarInner`. -/
theorem tensorScalarInner_smul_left {d N : ℕ} (ω : Fin N → ℝ) (c : ℝ) (a b : (Fin d → Fin N) → ℝ) :
    tensorScalarInner ω (c • a) b = c * tensorScalarInner ω a b := by
  simp only [tensorScalarInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Right scalar linearity of `tensorScalarInner`. -/
theorem tensorScalarInner_smul_right {d N : ℕ} (ω : Fin N → ℝ) (c : ℝ)
    (a b : (Fin d → Fin N) → ℝ) :
    tensorScalarInner ω a (c • b) = c * tensorScalarInner ω a b := by
  simp only [tensorScalarInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Nonnegativity of `tensorInner ω a a` for nonnegative 1D weights `ω`. -/
theorem tensorInner_self_nonneg {d N m : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (a : (Fin d → Fin N) → (Fin m → ℝ)) : 0 ≤ tensorInner ω a a :=
  Finset.sum_nonneg fun idx _ ↦ mul_nonneg (tensorWeight_nonneg hω idx)
    (Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (a idx c))

/-- Nonnegativity of `tensorScalarInner ω a a` for nonnegative 1D weights `ω`. -/
theorem tensorScalarInner_self_nonneg {d N : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (a : (Fin d → Fin N) → ℝ) : 0 ≤ tensorScalarInner ω a a :=
  Finset.sum_nonneg fun idx _ ↦ mul_nonneg (tensorWeight_nonneg hω idx) (mul_self_nonneg (a idx))

/-- Positive definiteness of `tensorInner ω a a` when all 1D weights `ω i` are strictly positive. -/
theorem tensorInner_self_eq_zero_iff {d N m : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i)
    (a : (Fin d → Fin N) → (Fin m → ℝ)) : tensorInner ω a a = 0 ↔ a = 0 := by
  have hnn : ∀ idx : Fin d → Fin N, 0 ≤ tensorWeight ω idx * (a idx ⬝ᵥ a idx) := fun idx ↦
    mul_nonneg (tensorWeight_pos hω idx).le (Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (a idx c))
  rw [tensorInner_def, Finset.sum_eq_zero_iff_of_nonneg (fun idx _ ↦ hnn idx)]
  refine ⟨fun h ↦ funext fun idx ↦ funext fun c ↦ ?_, fun h ↦ by subst h; simp⟩
  have hdot : a idx ⬝ᵥ a idx = 0 :=
    (mul_eq_zero.mp (h idx (Finset.mem_univ idx))).resolve_left (tensorWeight_pos hω idx).ne'
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ mul_self_nonneg (a idx r))] at hdot
  exact mul_self_eq_zero.mp (hdot c (Finset.mem_univ c))

/-- Subset restriction identity: restricting a sum to `s.filter p` preserves its value whenever the
summand vanishes outside `p`. -/
theorem sum_filter_eq_sum_of_eq_zero {ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    (p : ι → Prop) [DecidablePred p] (g : ι → M) (hzero : ∀ x ∈ s, ¬ p x → g x = 0) :
    ∑ x ∈ s.filter p, g x = ∑ x ∈ s, g x := by
  rw [← Finset.sum_filter_add_sum_filter_not s p g,
    Finset.sum_eq_zero (fun x hx ↦ hzero x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2),
    add_zero]

/-- Explicit 3D specialization of `tensorInner` as a nested triple sum on `Fin 3 → Fin N`. -/
theorem tensorInner_fin3 {N m : ℕ} (ω : Fin N → ℝ) (a b : (Fin 3 → Fin N) → (Fin m → ℝ)) :
    tensorInner ω a b =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ω i * ω j * ω k * (a ![i, j, k] ⬝ᵥ b ![i, j, k]) := by
  rw [tensorInner_def, ← (Fin.consEquiv (fun _ : Fin 3 ↦ Fin N)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ Fin N)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (Fin.consEquiv (fun _ : Fin 1 ↦ Fin N)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_unique]
  have htuple : Fin.cons i (Fin.cons j (Fin.cons k (default : Fin 0 → Fin N))) = ![i, j, k] := by
    ext α; fin_cases α <;> rfl
  rw [Fin.consEquiv_apply, Fin.consEquiv_apply, Fin.consEquiv_apply, htuple, tensorWeight_apply,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rfl

end TensorInnerProduct

/-! ### 3. Curvilinear Contravariant Metric Identities and Split-Form Flux Differencing -/

section CurvilinearFluxDifferencing

/-- One-dimensional discrete directional derivative along reference coordinate axis `α : Fin d`. -/
def tensorDiff {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (α : Fin d)
    (g : (Fin d → Fin N) → ℝ) (idx : Fin d → Fin N) : ℝ :=
  ∑ r : Fin N, D (idx α) r * g (Function.update idx α r)

theorem tensorDiff_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (α : Fin d)
    (g : (Fin d → Fin N) → ℝ) :
    tensorDiff D α g = fun idx ↦ ∑ r : Fin N, D (idx α) r * g (Function.update idx α r) := rfl

@[simp, grind =]
theorem tensorDiff_apply {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (α : Fin d)
    (g : (Fin d → Fin N) → ℝ) (idx : Fin d → Fin N) :
    tensorDiff D α g idx = ∑ r : Fin N, D (idx α) r * g (Function.update idx α r) := rfl

/-- Additivity of `tensorDiff` in the grid function `g`. -/
theorem tensorDiff_add {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (α : Fin d)
    (g₁ g₂ : (Fin d → Fin N) → ℝ) (idx : Fin d → Fin N) :
    tensorDiff D α (g₁ + g₂) idx = tensorDiff D α g₁ idx + tensorDiff D α g₂ idx := by
  simp only [tensorDiff_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `tensorDiff` in the grid function `g`. -/
theorem tensorDiff_smul {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (α : Fin d) (c : ℝ)
    (g : (Fin d → Fin N) → ℝ) (idx : Fin d → Fin N) :
    tensorDiff D α (c • g) idx = c * tensorDiff D α g idx := by
  simp only [tensorDiff_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- When every row of `D` sums to zero, `tensorDiff D α` annihilates constant grid functions. -/
theorem tensorDiff_const {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ r : Fin N, D i r = 0) (α : Fin d) (c : ℝ) (idx : Fin d → Fin N) :
    tensorDiff D α (fun _ ↦ c) idx = 0 := by
  rw [tensorDiff_apply, ← Finset.sum_mul, hD (idx α), zero_mul]

/-- Discrete contravariant metric identities `∑ α : Fin d, tensorDiff D α (Ja α l) idx = 0`. -/
def SatisfiesMetricIdentities {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) : Prop :=
  ∀ (l : Fin d) (idx : Fin d → Fin N), ∑ α : Fin d, tensorDiff D α (Ja α l) idx = 0

theorem satisfiesMetricIdentities_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) :
    SatisfiesMetricIdentities D Ja =
      (∀ (l : Fin d) (idx : Fin d → Fin N), ∑ α : Fin d, tensorDiff D α (Ja α l) idx = 0) := rfl

@[simp, grind =]
theorem satisfiesMetricIdentities_iff {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) :
    SatisfiesMetricIdentities D Ja ↔
      ∀ (l : Fin d) (idx : Fin d → Fin N), ∑ α : Fin d, tensorDiff D α (Ja α l) idx = 0 := Iff.rfl

/-- Any spatially constant contravariant metric satisfies `SatisfiesMetricIdentities` whenever `D`
has zero row sums. -/
theorem satisfiesMetricIdentities_const {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ r : Fin N, D i r = 0) (M : Fin d → Fin d → ℝ) :
    SatisfiesMetricIdentities D (fun α l _ ↦ M α l) := fun l idx ↦
  Finset.sum_eq_zero fun α _ ↦ tensorDiff_const hD α (M α l) idx

/-- Metric-averaged curvilinear split-form flux-differencing derivative along axis `α : Fin d`. -/
noncomputable def curvilinearFluxDiffDir {d N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ)
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : Fin d) (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) : Fin m → ℝ :=
  fun c ↦ 2 * ∑ r : Fin N, D (idx α) r *
    ∑ l : Fin d, ((Ja α l idx + Ja α l (Function.update idx α r)) / 2) *
      Fnum l (q idx) (q (Function.update idx α r)) c

theorem curvilinearFluxDiffDir_def {d N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ)
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : Fin d) (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) :
    curvilinearFluxDiffDir D Ja Fnum α q idx =
      fun c ↦ 2 * ∑ r : Fin N, D (idx α) r *
        ∑ l : Fin d, ((Ja α l idx + Ja α l (Function.update idx α r)) / 2) *
          Fnum l (q idx) (q (Function.update idx α r)) c := rfl

@[simp, grind =]
theorem curvilinearFluxDiffDir_apply {d N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ)
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : Fin d) (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) (c : Fin m) :
    curvilinearFluxDiffDir D Ja Fnum α q idx c =
      2 * ∑ r : Fin N, D (idx α) r *
        ∑ l : Fin d, ((Ja α l idx + Ja α l (Function.update idx α r)) / 2) *
          Fnum l (q idx) (q (Function.update idx α r)) c := rfl

/-- Simplified cancellation of the factor `2` and `/ 2` in `curvilinearFluxDiffDir`. -/
theorem curvilinearFluxDiffDir_eq_sum {d N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ)
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : Fin d) (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) (c : Fin m) :
    curvilinearFluxDiffDir D Ja Fnum α q idx c =
      ∑ r : Fin N, D (idx α) r *
        ∑ l : Fin d, (Ja α l idx + Ja α l (Function.update idx α r)) *
          Fnum l (q idx) (q (Function.update idx α r)) c := by
  rw [curvilinearFluxDiffDir_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Total curvilinear split-form flux-differencing divergence. -/
noncomputable def curvilinearFluxDiff {d N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ)
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) : Fin m → ℝ :=
  ∑ α : Fin d, curvilinearFluxDiffDir D Ja Fnum α q idx

theorem curvilinearFluxDiff_def {d N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ)
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin d → Fin N) → (Fin m → ℝ)) :
    curvilinearFluxDiff D Ja Fnum q =
      fun idx ↦ ∑ α : Fin d, curvilinearFluxDiffDir D Ja Fnum α q idx := rfl

@[simp, grind =]
theorem curvilinearFluxDiff_apply {d N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ)
    (Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) (c : Fin m) :
    curvilinearFluxDiff D Ja Fnum q idx c =
      ∑ α : Fin d, curvilinearFluxDiffDir D Ja Fnum α q idx c := by
  simp [curvilinearFluxDiff_def]

/-- **Free-stream preservation**: if each `Fnum l` is consistent with `f l` on `Ω`, `q₀ ∈ Ω`, `D`
has zero row sums, and `SatisfiesMetricIdentities D Ja`, then `curvilinearFluxDiff` vanishes on
`fun _ ↦ q₀`. -/
theorem curvilinearFluxDiff_const_eq_zero {d N m : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ} {Ω : Set (Fin m → ℝ)}
    {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {q₀ : Fin m → ℝ}
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l)) (hq₀ : q₀ ∈ Ω)
    (hD : ∀ i : Fin N, ∑ r : Fin N, D i r = 0) (hmetric : SatisfiesMetricIdentities D Ja) :
    curvilinearFluxDiff D Ja Fnum (fun _ ↦ q₀) = 0 := by
  ext idx c; rw [Pi.zero_apply, curvilinearFluxDiff_apply]
  have hdir : ∀ α : Fin d, curvilinearFluxDiffDir D Ja Fnum α (fun _ ↦ q₀) idx c =
      ∑ l : Fin d, f l q₀ c * tensorDiff D α (Ja α l) idx := fun α ↦ by
    rw [curvilinearFluxDiffDir_eq_sum]; simp_rw [(hcons _).apply hq₀, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 :
        ∑ r : Fin N, D (idx α) r * ((Ja α l idx + Ja α l (Function.update idx α r)) * f l q₀ c) =
          f l q₀ c *
            ∑ r : Fin N, D (idx α) r * (Ja α l idx + Ja α l (Function.update idx α r)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 : ∑ r : Fin N, D (idx α) r * (Ja α l idx + Ja α l (Function.update idx α r)) =
        (∑ r : Fin N, D (idx α) r) * Ja α l idx + tensorDiff D α (Ja α l) idx := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, tensorDiff_apply]
    rw [h1, h2, hD (idx α), zero_mul, zero_add]
  simp_rw [hdir]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.mul_sum, hmetric l idx, mul_zero]

private def sliceIdx {d N : ℕ} (α : Fin d) (j : {β : Fin d // β ≠ α} → Fin N) (s : Fin N) :
    Fin d → Fin N := (Equiv.funSplitAt α (Fin N)).symm (s, j)

private lemma sum_pi_split_axis {d N : ℕ} (α : Fin d) (G : (Fin d → Fin N) → ℝ) :
    ∑ idx : Fin d → Fin N, G idx =
      ∑ j : ({β : Fin d // β ≠ α} → Fin N), ∑ s : Fin N, G (sliceIdx α j s) := by
  rw [← (Equiv.funSplitAt α (Fin N)).symm.sum_comp, Fintype.sum_prod_type_right]; rfl

@[simp]
private lemma sliceIdx_self {d N : ℕ} (α : Fin d) (j : {β : Fin d // β ≠ α} → Fin N) (s : Fin N) :
    sliceIdx α j s α = s := by simp [sliceIdx, Equiv.funSplitAt, Equiv.piSplitAt]

@[simp]
private lemma update_sliceIdx {d N : ℕ} (α : Fin d) (j : {β : Fin d // β ≠ α} → Fin N)
    (s r : Fin N) : Function.update (sliceIdx α j s) α r = sliceIdx α j r := by
  ext β; by_cases hβ : β = α <;> simp [sliceIdx, Equiv.funSplitAt, Equiv.piSplitAt, hβ]

private lemma prod_erase_sliceIdx {d N : ℕ} (ω : Fin N → ℝ) (α : Fin d)
    (j : {β : Fin d // β ≠ α} → Fin N) (s : Fin N) :
    (∏ β ∈ Finset.univ.erase α, ω (sliceIdx α j s β)) = ∏ β : {β : Fin d // β ≠ α}, ω (j β) := by
  rw [← Finset.prod_coe_sort (Finset.univ.erase α)]
  exact Fintype.prod_equiv
    { toFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
      invFun := fun y ↦ ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ y.val⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun x ↦ by
    simp [sliceIdx, Equiv.funSplitAt, Equiv.piSplitAt, (Finset.mem_erase.mp x.property).1]

private lemma tensorWeight_sliceIdx {d N : ℕ} (ω : Fin N → ℝ) (α : Fin d)
    (j : {β : Fin d // β ≠ α} → Fin N) (s : Fin N) :
    tensorWeight ω (sliceIdx α j s) = ω s * ∏ β : {β : Fin d // β ≠ α}, ω (j β) := by
  rw [tensorWeight_eq_mul_prod_erase ω α, sliceIdx_self, prod_erase_sliceIdx]

private lemma sum_sbp_symm_quad {N : ℕ} {ω b : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = Matrix.diagonal b)
    {Φ : Fin N → Fin N → ℝ} (hsym : ∀ s r, Φ s r = Φ r s) :
    ∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Φ s r =
      ∑ s : Fin N, (1 / 2 : ℝ) * (b s * Φ s s) := by
  have hswap : ∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Φ s r =
      ∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D r s * Φ s r := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hsym r s]
  have hadd : (∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Φ s r) +
      (∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D r s * Φ s r) =
      2 * ∑ s : Fin N, (1 / 2 : ℝ) * (b s * Φ s s) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single s]
    · have hss := congr_fun (congr_fun hsbp s) s
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at hss
      linear_combination Φ s s * hss
    · intro r _ hrs; have hsr := congr_fun (congr_fun hsbp s) r
      simp only [Matrix.add_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply_ne _ hrs.symm] at hsr
      linear_combination Φ s r * hsr
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  linarith [hswap, hadd]

/-- **Discrete conservation of curvilinear split-form flux differencing** under diagonal-norm SBP
and consistent symmetric two-point fluxes. -/
theorem tensorInner_one_curvilinearFluxDiff {d N m : ℕ} {ω b : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {q : (Fin d → Fin N) → (Fin m → ℝ)}
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = Matrix.diagonal b)
    (hcons : ∀ l, IsConsistentFlux Ω (f l) (Fnum l))
    (hsym : ∀ l, IsSymmetricFlux Ω (Fnum l)) (hq : ∀ idx, q idx ∈ Ω) (c : Fin m) :
    ∑ idx : Fin d → Fin N, tensorWeight ω idx * curvilinearFluxDiff D Ja Fnum q idx c =
      ∑ α : Fin d, ∑ idx : Fin d → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * b (idx α) *
          (∑ l : Fin d, Ja α l idx * f l (q idx) c) := by
  conv_lhs => arg 2; ext idx; rw [curvilinearFluxDiff_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [sum_pi_split_axis α, sum_pi_split_axis α]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let Φ : Fin N → Fin N → ℝ := fun s r ↦ ∑ l : Fin d,
    (Ja α l (sliceIdx α j s) + Ja α l (sliceIdx α j r)) *
      Fnum l (q (sliceIdx α j s)) (q (sliceIdx α j r)) c
  have hΦ_symm : ∀ s r, Φ s r = Φ r s := fun s r ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [add_comm (Ja α l (sliceIdx α j s)),
      (hsym l).apply (hq (sliceIdx α j s)) (hq (sliceIdx α j r))]
  have hLHS : ∑ s : Fin N, tensorWeight ω (sliceIdx α j s) *
      curvilinearFluxDiffDir D Ja Fnum α q (sliceIdx α j s) c =
      (∏ β : {β : Fin d // β ≠ α}, ω (j β)) *
        ∑ s : Fin N, ∑ r : Fin N, stiffnessMatrix ω D s r * Φ s r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [tensorWeight_sliceIdx, curvilinearFluxDiffDir_eq_sum, sliceIdx_self]
    simp only [update_sliceIdx]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [stiffnessMatrix_apply]; ring
  rw [hLHS, sum_sbp_symm_quad hsbp hΦ_symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [prod_erase_sliceIdx, sliceIdx_self]
  simp only [Φ, (hcons _).apply (hq (sliceIdx α j s)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma oneDim_metric_entropy_line {N m : ℕ} {ω b : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {fl : (Fin m → ℝ) → (Fin m → ℝ)} {Fl : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnuml : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = Matrix.diagonal b)
    (hD : ∀ i : Fin N, ∑ r : Fin N, D i r = 0) (hEC : IsEntropyConservativeFlux Ω fl Fl w Fnuml)
    (met : Fin N → ℝ) (qLine : Fin N → Fin m → ℝ) (hq : ∀ s, qLine s ∈ Ω) :
    ∑ s : Fin N, ∑ r : Fin N,
        stiffnessMatrix ω D s r * (met s + met r) * (w (qLine s) ⬝ᵥ Fnuml (qLine s) (qLine r)) =
      (∑ s : Fin N, b s * (met s * Fl (qLine s))) +
        ∑ s : Fin N, ω s * fluxPotential fl Fl w (qLine s) * (∑ r : Fin N, D s r * met r) := by
  let Q := stiffnessMatrix ω D
  let ψ : Fin N → ℝ := fun s ↦ fluxPotential fl Fl w (qLine s)
  have hQ_sbp : ∀ s r : Fin N, Q s r + Q r s = if s = r then b s else 0 := fun s r ↦ by
    simpa [Q, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using
      congr_fun (congr_fun hsbp s) r
  have hQ_row : ∀ s : Fin N, ∑ r : Fin N, Q s r = 0 := fun s ↦ by
    simp_rw [Q, stiffnessMatrix_apply, ← Finset.mul_sum, hD s, mul_zero]
  have hdiff : (∑ s : Fin N, ∑ r : Fin N,
        Q s r * (met s + met r) * (w (qLine s) ⬝ᵥ Fnuml (qLine s) (qLine r))) -
      (∑ s : Fin N, ∑ r : Fin N,
        Q r s * (met s + met r) * (w (qLine s) ⬝ᵥ Fnuml (qLine s) (qLine r))) =
      ∑ s : Fin N, ∑ r : Fin N, Q s r * (met s + met r) * (ψ s - ψ r) := by
    have hswap : ∑ s : Fin N, ∑ r : Fin N,
          Q r s * (met s + met r) * (w (qLine s) ⬝ᵥ Fnuml (qLine s) (qLine r)) =
        ∑ s : Fin N, ∑ r : Fin N,
          Q s r * (met s + met r) * (w (qLine r) ⬝ᵥ Fnuml (qLine s) (qLine r)) := by
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [add_comm (met r) (met s), hEC.isSymmetric.apply (hq r) (hq s)]
    rw [hswap, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← mul_sub, ← sub_dotProduct, hEC.tadmor_eq (hq s) (hq r)]
  have hsum : (∑ s : Fin N, ∑ r : Fin N,
        Q s r * (met s + met r) * (w (qLine s) ⬝ᵥ Fnuml (qLine s) (qLine r))) +
      (∑ s : Fin N, ∑ r : Fin N,
        Q r s * (met s + met r) * (w (qLine s) ⬝ᵥ Fnuml (qLine s) (qLine r))) =
      2 * ∑ s : Fin N, b s * met s * (w (qLine s) ⬝ᵥ fl (qLine s)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single s]
    · have hss := hQ_sbp s s
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hss
      rw [hEC.isConsistent.apply (hq s)]
      linear_combination (met s + met s) * (w (qLine s) ⬝ᵥ fl (qLine s)) * hss
    · intro r _ hrs; have hsr := hQ_sbp s r
      rw [ite_eq_right_iff.mpr (fun h ↦ (hrs h.symm).elim)] at hsr
      linear_combination (met s + met r) * (w (qLine s) ⬝ᵥ Fnuml (qLine s) (qLine r)) * hsr
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  have hpsi_quad : ∑ s : Fin N, ∑ r : Fin N, Q s r * (met s + met r) * (ψ s - ψ r) =
      -2 * (∑ s : Fin N, b s * met s * ψ s) +
        2 * ∑ s : Fin N, ω s * ψ s * (∑ r : Fin N, D s r * met r) := by
    have hsplit_s : ∀ s : Fin N, ∑ r : Fin N, Q s r * (met s + met r) * (ψ s - ψ r) =
        (∑ r : Fin N, Q s r * (met s * ψ s)) + (∑ r : Fin N, Q s r * (met r * ψ s)) +
          ((∑ r : Fin N, Q r s * (met s * ψ r)) + (∑ r : Fin N, Q r s * (met r * ψ r)) -
            ∑ r : Fin N, (if s = r then b s else 0) * ((met s + met r) * ψ r)) := fun s ↦ by
      have hinner : ∀ r : Fin N, Q s r * (met s + met r) * (ψ s - ψ r) =
          (Q s r * (met s * ψ s) + Q s r * (met r * ψ s)) +
            ((Q r s * (met s * ψ r) + Q r s * (met r * ψ r)) -
              (if s = r then b s else 0) * ((met s + met r) * ψ r)) := fun r ↦ by
        linear_combination -((met s + met r) * ψ r) * hQ_sbp s r
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    simp_rw [hsplit_s]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have ht1 : ∑ s : Fin N, ∑ r : Fin N, Q s r * (met s * ψ s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [← Finset.sum_mul, hQ_row s, zero_mul]
    have ht2 : ∑ s : Fin N, ∑ r : Fin N, Q s r * (met r * ψ s) =
        ∑ s : Fin N, ω s * ψ s * (∑ r : Fin N, D s r * met r) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
          simp only [Q, stiffnessMatrix_apply]; ring
    have ht3 : ∑ s : Fin N, ∑ r : Fin N, Q r s * (met s * ψ r) =
        ∑ s : Fin N, ω s * ψ s * (∑ r : Fin N, D s r * met r) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
          simp only [Q, stiffnessMatrix_apply]; ring
    have ht4 : ∑ s : Fin N, ∑ r : Fin N, Q r s * (met r * ψ r) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun r _ ↦ by
        rw [← Finset.sum_mul, hQ_row r, zero_mul]
    have ht5 : ∑ s : Fin N, ∑ r : Fin N, (if s = r then b s else 0) * ((met s + met r) * ψ r) =
        2 * ∑ s : Fin N, b s * met s * ψ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro r _ hrs; simp [hrs.symm]
      · intro hmem; exact absurd (Finset.mem_univ s) hmem
    linarith [ht1, ht2, ht3, ht4, ht5]
  have hF : (∑ s : Fin N, b s * met s * (w (qLine s) ⬝ᵥ fl (qLine s))) -
      (∑ s : Fin N, b s * met s * ψ s) = ∑ s : Fin N, b s * (met s * Fl (qLine s)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by
      linear_combination (b s * met s) * dotProduct_sub_fluxPotential fl Fl w (qLine s)
  linarith [hdiff, hsum, hpsi_quad, hF]

/-- **Gassner–Winters–Kopriva curvilinear volume entropy telescoping**: under diagonal-norm SBP,
zero row sums, `SatisfiesMetricIdentities D Ja`, and entropy-conservative `Fnum l`, the volume
entropy pairing telescopes strictly to the discrete boundary entropy-flux sum. -/
theorem tensorInner_curvilinearFluxDiff_eq_boundary {d N m : ℕ} {ω b : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {F : Fin d → (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {q : (Fin d → Fin N) → (Fin m → ℝ)}
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = Matrix.diagonal b)
    (hD : ∀ i : Fin N, ∑ r : Fin N, D i r = 0) (hmetric : SatisfiesMetricIdentities D Ja)
    (hEC : ∀ l, IsEntropyConservativeFlux Ω (f l) (F l) w (Fnum l)) (hq : ∀ idx, q idx ∈ Ω) :
    tensorInner ω (fun idx ↦ w (q idx)) (curvilinearFluxDiff D Ja Fnum q) =
      ∑ α : Fin d, ∑ idx : Fin d → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * b (idx α) *
          (∑ l : Fin d, Ja α l idx * F l (q idx)) := by
  have hdir_eq : ∀ α : Fin d,
      tensorInner ω (fun idx ↦ w (q idx)) (curvilinearFluxDiffDir D Ja Fnum α q) =
        (∑ idx : Fin d → Fin N, (∏ β ∈ Finset.univ.erase α, ω (idx β)) * b (idx α) *
            (∑ l : Fin d, Ja α l idx * F l (q idx))) +
          ∑ l : Fin d, ∑ idx : Fin d → Fin N,
            tensorWeight ω idx * fluxPotential (f l) (F l) w (q idx) *
              tensorDiff D α (Ja α l) idx := fun α ↦ by
    rw [tensorInner_def]
    have hpoint : ∀ idx : Fin d → Fin N,
        tensorWeight ω idx * (w (q idx) ⬝ᵥ curvilinearFluxDiffDir D Ja Fnum α q idx) =
          ∑ l : Fin d, tensorWeight ω idx *
            ∑ r : Fin N, D (idx α) r * (Ja α l idx + Ja α l (Function.update idx α r)) *
              (w (q idx) ⬝ᵥ Fnum l (q idx) (q (Function.update idx α r))) := fun idx ↦ by
      calc
        tensorWeight ω idx * (w (q idx) ⬝ᵥ curvilinearFluxDiffDir D Ja Fnum α q idx)
          = ∑ c : Fin m, ∑ r : Fin N, ∑ l : Fin d,
              tensorWeight ω idx * w (q idx) c * D (idx α) r *
                (Ja α l idx + Ja α l (Function.update idx α r)) *
                Fnum l (q idx) (q (Function.update idx α r)) c := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [curvilinearFluxDiffDir_eq_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l : Fin d, tensorWeight ω idx *
              ∑ r : Fin N, D (idx α) r * (Ja α l idx + Ja α l (Function.update idx α r)) *
                (w (q idx) ⬝ᵥ Fnum l (q idx) (q (Function.update idx α r))) := by
            rw [Finset.sum_comm]
            refine ((Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hpoint]; rw [Finset.sum_comm]
    have hper_l : ∀ l : Fin d,
        (∑ idx : Fin d → Fin N, tensorWeight ω idx *
            ∑ r : Fin N, D (idx α) r * (Ja α l idx + Ja α l (Function.update idx α r)) *
              (w (q idx) ⬝ᵥ Fnum l (q idx) (q (Function.update idx α r)))) =
          (∑ idx : Fin d → Fin N, (∏ β ∈ Finset.univ.erase α, ω (idx β)) * b (idx α) *
              (Ja α l idx * F l (q idx))) +
            ∑ idx : Fin d → Fin N, tensorWeight ω idx * fluxPotential (f l) (F l) w (q idx) *
              tensorDiff D α (Ja α l) idx := fun l ↦ by
      rw [sum_pi_split_axis α, sum_pi_split_axis α, sum_pi_split_axis α, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlineLHS : (∑ s : Fin N, tensorWeight ω (sliceIdx α j s) *
          ∑ r : Fin N, D (sliceIdx α j s α) r *
            (Ja α l (sliceIdx α j s) + Ja α l (Function.update (sliceIdx α j s) α r)) *
            (w (q (sliceIdx α j s)) ⬝ᵥ
              Fnum l (q (sliceIdx α j s)) (q (Function.update (sliceIdx α j s) α r)))) =
          (∏ β : {β : Fin d // β ≠ α}, ω (j β)) * ∑ s : Fin N, ∑ r : Fin N,
            stiffnessMatrix ω D s r * (Ja α l (sliceIdx α j s) + Ja α l (sliceIdx α j r)) *
              (w (q (sliceIdx α j s)) ⬝ᵥ Fnum l (q (sliceIdx α j s)) (q (sliceIdx α j r))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [tensorWeight_sliceIdx, sliceIdx_self]
        simp only [update_sliceIdx]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [stiffnessMatrix_apply]; ring
      rw [hlineLHS, oneDim_metric_entropy_line hsbp hD (hEC l)
        (fun s ↦ Ja α l (sliceIdx α j s)) (fun s ↦ q (sliceIdx α j s))
        (fun s ↦ hq (sliceIdx α j s)), mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun s _ ↦ by rw [prod_erase_sliceIdx, sliceIdx_self]; ring
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [tensorWeight_sliceIdx, tensorDiff_apply, sliceIdx_self]
        simp only [update_sliceIdx]; ring
    simp_rw [hper_l, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [← Finset.mul_sum]
  have hsum_dir : tensorInner ω (fun idx ↦ w (q idx)) (curvilinearFluxDiff D Ja Fnum q) =
      ∑ α : Fin d, tensorInner ω (fun idx ↦ w (q idx)) (curvilinearFluxDiffDir D Ja Fnum α q) := by
    simp only [tensorInner_def, curvilinearFluxDiff_def, dotProduct_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum_dir]; simp_rw [hdir_eq, Finset.sum_add_distrib]
  have hvanish : (∑ α : Fin d, ∑ l : Fin d, ∑ idx : Fin d → Fin N,
      tensorWeight ω idx * fluxPotential (f l) (F l) w (q idx) * tensorDiff D α (Ja α l) idx) =
      0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun idx _ ↦ by rw [← Finset.mul_sum, hmetric l idx, mul_zero]
  rw [hvanish, add_zero]

/-- Specialization of `tensorInner_curvilinearFluxDiff_eq_boundary` to `sbpBoundaryOp N` (`2 ≤ N`).
-/
theorem tensorInner_curvilinearFluxDiff_eq_sbpBoundaryOp {d N m : ℕ} {ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {F : Fin d → (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {q : (Fin d → Fin N) → (Fin m → ℝ)}
    (hN : 2 ≤ N) (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = sbpBoundaryOp N)
    (hD : ∀ i : Fin N, ∑ r : Fin N, D i r = 0) (hmetric : SatisfiesMetricIdentities D Ja)
    (hEC : ∀ l, IsEntropyConservativeFlux Ω (f l) (F l) w (Fnum l)) (hq : ∀ idx, q idx ∈ Ω) :
    tensorInner ω (fun idx ↦ w (q idx)) (curvilinearFluxDiff D Ja Fnum q) =
      ∑ α : Fin d, ∑ idx : Fin d → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) *
          (∑ l : Fin d, Ja α l idx * F l (q idx)) := by
  have hsbp_diag : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ =
      Matrix.diagonal (fun i : Fin N ↦ sbpBoundaryOp N i i) := by
    rw [hsbp, sbpBoundaryOp_eq_diagonal hN]; ext i j; simp [Matrix.diagonal_apply]
  exact tensorInner_curvilinearFluxDiff_eq_boundary hsbp_diag hD hmetric hEC hq

/-- Explicit `+1` at `Fin.last P` minus `-1` at `0` face formula on `N = P + 1` nodes (`1 ≤ P`). -/
theorem tensorInner_curvilinearFluxDiff_eq_faces {d P m : ℕ} {ω : Fin (P + 1) → ℝ}
    {D : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ} {Ja : Fin d → Fin d → (Fin d → Fin (P + 1)) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {F : Fin d → (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {q : (Fin d → Fin (P + 1)) → (Fin m → ℝ)} (hP : 1 ≤ P)
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = sbpBoundaryOp (P + 1))
    (hD : ∀ i : Fin (P + 1), ∑ r : Fin (P + 1), D i r = 0)
    (hmetric : SatisfiesMetricIdentities D Ja)
    (hEC : ∀ l, IsEntropyConservativeFlux Ω (f l) (F l) w (Fnum l)) (hq : ∀ idx, q idx ∈ Ω) :
    tensorInner ω (fun idx ↦ w (q idx)) (curvilinearFluxDiff D Ja Fnum q) =
      ∑ α : Fin d, ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin (P + 1) ↦ idx α = 0),
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((∑ l : Fin d, Ja α l (Function.update idx α (Fin.last P)) *
              F l (q (Function.update idx α (Fin.last P)))) -
            (∑ l : Fin d, Ja α l (Function.update idx α 0) *
              F l (q (Function.update idx α 0)))) := by
  have hN : 2 ≤ P + 1 := by omega
  have h0_ne_last : (0 : Fin (P + 1)) ≠ Fin.last P := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  rw [tensorInner_curvilinearFluxDiff_eq_sbpBoundaryOp hN hsbp hD hmetric hEC hq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_filter, sum_pi_split_axis α, sum_pi_split_axis α]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hLHS : (∑ s : Fin (P + 1), (∏ β ∈ Finset.univ.erase α, ω (sliceIdx α j s β)) *
        sbpBoundaryOp (P + 1) (sliceIdx α j s α) (sliceIdx α j s α) *
        (∑ l : Fin d, Ja α l (sliceIdx α j s) * F l (q (sliceIdx α j s)))) =
      (∏ β : {β : Fin d // β ≠ α}, ω (j β)) *
        ((∑ l : Fin d, Ja α l (sliceIdx α j (Fin.last P)) * F l (q (sliceIdx α j (Fin.last P)))) -
          (∑ l : Fin d, Ja α l (sliceIdx α j 0) * F l (q (sliceIdx α j 0)))) := by
    rw [Finset.sum_eq_add (0 : Fin (P + 1)) (Fin.last P) h0_ne_last]
    · have hb0 : sbpBoundaryOp (P + 1) 0 0 = -1 := sbpBoundaryOp_apply_zero_zero hN
      have hbl : sbpBoundaryOp (P + 1) (Fin.last P) (Fin.last P) = 1 :=
        sbpBoundaryOp_apply_last_last hN
      rw [prod_erase_sliceIdx, prod_erase_sliceIdx, sliceIdx_self, sliceIdx_self, hb0, hbl]; ring
    · intro s _ ⟨hs0, hsl⟩
      have hs0' : 0 < s.val := Nat.pos_of_ne_zero fun h ↦ hs0 (Fin.ext h)
      have hsl' : s.val < P := lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) fun h ↦ hsl (Fin.ext h)
      rw [sliceIdx_self, sbpBoundaryOp_apply_interior hN hs0' (by omega), mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hRHS : (∑ s : Fin (P + 1), if sliceIdx α j s α = 0 then
        (∏ β ∈ Finset.univ.erase α, ω (sliceIdx α j s β)) *
          ((∑ l : Fin d, Ja α l (Function.update (sliceIdx α j s) α (Fin.last P)) *
              F l (q (Function.update (sliceIdx α j s) α (Fin.last P)))) -
            (∑ l : Fin d, Ja α l (Function.update (sliceIdx α j s) α 0) *
              F l (q (Function.update (sliceIdx α j s) α 0)))) else 0) =
      (∏ β : {β : Fin d // β ≠ α}, ω (j β)) *
        ((∑ l : Fin d, Ja α l (sliceIdx α j (Fin.last P)) * F l (q (sliceIdx α j (Fin.last P)))) -
          (∑ l : Fin d, Ja α l (sliceIdx α j 0) * F l (q (sliceIdx α j 0)))) := by
    rw [Finset.sum_eq_single (0 : Fin (P + 1))]
    · rw [sliceIdx_self, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), prod_erase_sliceIdx,
        update_sliceIdx, update_sliceIdx]
    · intro s _ hs0; rw [sliceIdx_self, ite_eq_right_iff.mpr (fun h ↦ (hs0 h).elim)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hLHS, hRHS]

end CurvilinearFluxDifferencing

/-! ### 4. BR1 Viscous Interface Trace Cancellation -/

section BR1Interface

/-- **Bassi–Rebay (BR1) viscous interface trace cancellation**: arithmetic-mean traces
`wStar = (1 / 2) • (wL + wR)` and `FvStar = (1 / 2) • (FvL + FvR)` yield zero net interface viscous
entropy production. -/
theorem br1_interface_cancellation {m : ℕ} (wL wR FvL FvR : Fin m → ℝ) :
    let wStar := (1 / 2 : ℝ) • (wL + wR)
    let FvStar := (1 / 2 : ℝ) • (FvL + FvR)
    (wL ⬝ᵥ FvStar - (wL - wStar) ⬝ᵥ FvL) + (-wR ⬝ᵥ FvStar + (wR - wStar) ⬝ᵥ FvR) = 0 := by
  dsimp only
  simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun c _ ↦ by ring

end BR1Interface

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Explicit `P = 1` (2-node Lobatto) witness for `gll_sbp_identity`. -/
theorem gll_sbp_identity_one :
    stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights 1) (gllDiffMatrix 1) +
        (stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights 1) (gllDiffMatrix 1))ᵀ =
      sbpBoundaryOp 2 := gll_sbp_identity le_rfl

/-- Explicit `P = 2` (3-node Simpson–Lobatto) witness for `gll_sbp_identity`. -/
theorem gll_sbp_identity_two :
    stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2) +
        (stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2))ᵀ =
      sbpBoundaryOp 3 := gll_sbp_identity (by decide)

/-- Explicit `P = 2` (3-node Simpson–Lobatto) FSBP witness for `isFSBPOperator_gll`. -/
theorem isFSBPOperator_gll_two : IsFSBPOperator (polySubmodule 2) (gllRefNodes 2)
    (DiscontinuousGalerkin.gllRefWeights 2) (gllDiffMatrix 2) := isFSBPOperator_gll (by decide)

/-- The interior node of the 3-node (`P = 2`) reference GLL grid on `[-1, 1]` is `0`. -/
theorem gllRefNodes_two_one : gllRefNodes 2 1 = 0 := by
  let Q : ℝ[X] := Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 4 -
    Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2
  have hQ : Q.natDegree ≤ 4 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by simp))
      ((Polynomial.natDegree_mul_le.trans (by simp) : _ ≤ 2).trans (by decide)))
  have hdeg : Q.derivative.natDegree ≤ 2 * 2 - 1 :=
    (Polynomial.natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hQ 1)
  have hex := gllRefWeights_exact (P := 2) (by decide) hdeg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ Q.hasDerivAt ξ)
    ((continuous_iff_continuousAt.mpr fun ξ ↦
      (Q.derivative.hasDerivAt ξ).continuousAt).intervalIntegrable (-1) 1),
    Fin.sum_univ_three, show (2 : Fin 3) = Fin.last 2 from rfl] at hex
  have hQ' : ∀ x : ℝ, Q.derivative.eval x = x * (x ^ 2 - 1) := fun x ↦ by
    simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow]; simp; ring
  simp only [Q, hQ', gllRefNodes_zero 2, gllRefNodes_last (P := 2) (by decide),
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X] at hex
  have hprod : gllRefNodes 2 1 * (gllRefNodes 2 1 ^ 2 - 1) = 0 :=
    (mul_eq_zero.mp (show DiscontinuousGalerkin.gllRefWeights 2 1 *
      (gllRefNodes 2 1 * (gllRefNodes 2 1 ^ 2 - 1)) = 0 by linarith)).resolve_left
      (DiscontinuousGalerkin.gllRefWeights_pos (N := 2) (by decide) 1).ne'
  have hlt1 : gllRefNodes 2 1 < 1 := gllRefNodes_last (P := 2) (by decide) ▸
    strictMono_gllRefNodes (by decide) (by decide : (1 : Fin 3) < Fin.last 2)
  have hgt0 : -1 < gllRefNodes 2 1 := gllRefNodes_zero 2 ▸
    strictMono_gllRefNodes (by decide) (by decide : (0 : Fin 3) < 1)
  exact (mul_eq_zero.mp hprod).resolve_right (by nlinarith)

/-- Spatially varying 2D divergence-free contravariant metric witness on `Fin 2 → Fin 2`. -/
noncomputable def shearMetric2D (α l : Fin 2) (idx : Fin 2 → Fin 2) : ℝ :=
  if l = 0 then (if α = 0 then gllRefNodes 1 (idx 1) else -gllRefNodes 1 (idx 0)) else 0

theorem shearMetric2D_def (α l : Fin 2) (idx : Fin 2 → Fin 2) : shearMetric2D α l idx =
    if l = 0 then (if α = 0 then gllRefNodes 1 (idx 1) else -gllRefNodes 1 (idx 0)) else 0 := rfl

/-- `shearMetric2D` is genuinely non-constant across the 2D tensor grid. -/
theorem shearMetric2D_nonconst : shearMetric2D 0 0 ![0, 0] ≠ shearMetric2D 0 0 ![0, 1] := by
  simp only [shearMetric2D_def, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    gllRefNodes_zero 1, show gllRefNodes 1 1 = 1 from gllRefNodes_last (P := 1) le_rfl]
  norm_num

/-- `shearMetric2D` satisfies `SatisfiesMetricIdentities (gllDiffMatrix 1) shearMetric2D`. -/
theorem satisfiesMetricIdentities_shear2D :
    SatisfiesMetricIdentities (gllDiffMatrix 1) shearMetric2D := by
  intro l idx; fin_cases l <;> rw [Fin.sum_univ_two]
  · have h0 : tensorDiff (gllDiffMatrix 1) 0 (shearMetric2D 0 0) idx = 0 := by
      rw [tensorDiff_apply]
      simp_rw [show ∀ r : Fin 2, shearMetric2D 0 0 (Function.update idx 0 r) =
        gllRefNodes 1 (idx 1) from fun r ↦ by simp [shearMetric2D_def],
        ← Finset.sum_mul, sum_gllDiffMatrix_row 1 (idx 0), zero_mul]
    have h1 : tensorDiff (gllDiffMatrix 1) 1 (shearMetric2D 1 0) idx = 0 := by
      rw [tensorDiff_apply]
      simp_rw [show ∀ r : Fin 2, shearMetric2D 1 0 (Function.update idx 1 r) =
        -gllRefNodes 1 (idx 0) from fun r ↦ by simp [shearMetric2D_def],
        ← Finset.sum_mul, sum_gllDiffMatrix_row 1 (idx 1), zero_mul]
    change tensorDiff (gllDiffMatrix 1) 0 (shearMetric2D 0 0) idx +
      tensorDiff (gllDiffMatrix 1) 1 (shearMetric2D 1 0) idx = 0
    rw [h0, h1, add_zero]
  · change tensorDiff (gllDiffMatrix 1) 0 (shearMetric2D 0 1) idx +
      tensorDiff (gllDiffMatrix 1) 1 (shearMetric2D 1 1) idx = 0
    rw [show shearMetric2D 0 1 = fun _ ↦ 0 by ext; simp [shearMetric2D_def],
      show shearMetric2D 1 1 = fun _ ↦ 0 by ext; simp [shearMetric2D_def],
      tensorDiff_const (sum_gllDiffMatrix_row 1), tensorDiff_const (sum_gllDiffMatrix_row 1),
      add_zero]

/-- Explicit free-stream preservation witness on `shearMetric2D` with quadratic Burgers flux. -/
theorem curvilinearFluxDiff_shear2D_const_eq_zero (q₀ : Fin 1 → ℝ) :
    curvilinearFluxDiff (gllDiffMatrix 1) shearMetric2D
      (fun _ ↦ burgersECFlux) (fun _ ↦ q₀) = 0 :=
  curvilinearFluxDiff_const_eq_zero (f := fun _ ↦ burgersFlux)
    (fun _ ↦ isEntropyConservativeFlux_burgersECFlux.isConsistent) (Set.mem_univ q₀)
    (sum_gllDiffMatrix_row 1) satisfiesMetricIdentities_shear2D

/-- 1D metric field violating `SatisfiesMetricIdentities`: `0` at node `0` and `1` at node `1`. -/
def badMetric1D : Fin 1 → Fin 1 → (Fin 1 → Fin 2) → ℝ :=
  fun _ _ idx ↦ if idx 0 = 0 then 0 else 1

theorem badMetric1D_def (α l : Fin 1) (idx : Fin 1 → Fin 2) :
    badMetric1D α l idx = if idx 0 = 0 then 0 else 1 := rfl

private lemma gllDiffMatrix_one_zero_one : gllDiffMatrix 1 0 1 = 1 / 2 := by
  have hm := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) 0
  have hrow := sum_gllDiffMatrix_row 1 0; rw [Fin.sum_univ_two] at hrow
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_X, Polynomial.derivative_X,
    Polynomial.eval_one] at hm
  have hlast : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) le_rfl
  rw [Fin.sum_univ_two, gllRefNodes_zero, hlast] at hm; linarith

/-- `badMetric1D` violates `SatisfiesMetricIdentities (gllDiffMatrix 1) badMetric1D`. -/
theorem not_satisfiesMetricIdentities_badMetric1D :
    ¬ SatisfiesMetricIdentities (gllDiffMatrix 1) badMetric1D := by
  intro h; have h0 := h 0 (fun _ ↦ 0)
  rw [Fintype.sum_unique, Fin.default_eq_zero, tensorDiff_apply, Fin.sum_univ_two,
    show badMetric1D 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 0) = 0 by
      simp [badMetric1D_def],
    show badMetric1D 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 1) = 1 by
      simp [badMetric1D_def],
    mul_zero, zero_add, mul_one, gllDiffMatrix_one_zero_one] at h0
  norm_num at h0

/-- **Sharpness counterexample for free-stream preservation**: when `SatisfiesMetricIdentities`
fails (`badMetric1D`), `curvilinearFluxDiff` is nonzero on a uniform state! -/
theorem curvilinearFluxDiff_const_ne_zero_of_badMetric1D (q₀ : Fin 1 → ℝ) :
    curvilinearFluxDiff (gllDiffMatrix 1) badMetric1D
      (fun _ ↦ arithmeticMeanFlux (fun _ : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))))
      (fun _ ↦ q₀) ≠ 0 := by
  intro hzero; have hval := congr_fun (congr_fun hzero (fun _ ↦ 0)) 0
  simp only [Pi.zero_apply, curvilinearFluxDiff_apply, Fintype.sum_unique, Fin.default_eq_zero,
    curvilinearFluxDiffDir_eq_sum, arithmeticMeanFlux_apply] at hval
  rw [Fin.sum_univ_two,
    show badMetric1D 0 0 (fun _ ↦ 0) = 0 by simp [badMetric1D_def],
    show badMetric1D 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 0) = 0 by
      simp [badMetric1D_def],
    show badMetric1D 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 1) = 1 by
      simp [badMetric1D_def]] at hval
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, gllDiffMatrix_one_zero_one] at hval
  norm_num at hval

end Witnesses

end NumericalAnalysis.SummationByParts
