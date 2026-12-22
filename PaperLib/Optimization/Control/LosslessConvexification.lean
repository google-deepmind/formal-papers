module

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Control.Controllability.Steering
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lossless Convexification for Sphere Quadratics and Annulus Controls

This module formalizes two foundational pillars of lossless convexification in deterministic
optimal control over $\mathbb{R}$:

1. **Unit-sphere / quaternion quadratic keep-out convexification (Kim–Mesbahi)**:
   diagonal-shift equivalence on the unit sphere $q \cdot q = 1$
   (`Dynamics.dotProduct_mulVec_add_smul_one_le_iff`), the sharp spectral threshold
   `Dynamics.posSemidef_add_smul_one_iff` and `Dynamics.posSemidef_add_smul_one_of_le_eigenvalues`
   characterizing $(M + \mu I) \succeq 0$ via `Matrix.IsHermitian.eigenvalues`, unconditional
   existence of a nonnegative stabilizing shift `Dynamics.exists_nonneg_posSemidef_add_smul_one`,
   convexity of positive semidefinite quadratic sublevel sets
   `Dynamics.convex_setOf_dotProduct_mulVec_le`, and the indefinite `Fin 2` nonconvexity sharpness
   witness `Dynamics.not_convex_setOf_indefinite_fin2`.
2. **Annulus control convexification and Pontryagin boundary saturation (Açıkmeşe–Ploen)**:
   nonconvexity of the thrust annulus `Dynamics.thrustAnnulus` versus convexity, closedness, and
   finite-dimensional compactness of the lifted second-order cone control set
   `Dynamics.liftedThrustCone` (bridged to `ProperCone.secondOrderCone`), pointwise Hamiltonian
   boundary saturation and direction recovery (`Dynamics.norm_eq_of_isMinOn_liftedThrustCone`)
   with bang-bang magnitude criteria, real-analytic
   controllability nonvanishing (`Dynamics.finite_zeros_adjoint_switching_of_isControllable`),
   the continuous-time LTI lossless convexification recovery and optimality-equivalence theorems
   (`Dynamics.losslessConvexification_lti_of_isControllable`,
   `Dynamics.losslessConvexification_bolza_equivalence`,
   `Dynamics.losslessConvexification_pontryagin_optimal_of_pos`), a concrete double-integrator
   powered-descent witness (`Dynamics.pdgDoubleIntegrator_lossless_witness`), and the $\eta = 0$
   sharpness counterexample (`Dynamics.adjoint_zero_sharpness_witness`).

## Main declarations

- `Dynamics.dotProduct_mulVec_add_smul_one`, `Dynamics.dotProduct_mulVec_add_smul_one_le_iff`,
  `Dynamics.posSemidef_add_smul_one_iff`, `Dynamics.posSemidef_add_smul_one_of_le_eigenvalues`,
  `Dynamics.exists_nonneg_posSemidef_add_smul_one`, `Dynamics.convex_setOf_dotProduct_mulVec_le`,
  `Dynamics.not_convex_setOf_indefinite_fin2`.
- `Dynamics.thrustAnnulus`, `Dynamics.thrustAnnulus_def`, `Dynamics.mem_thrustAnnulus_iff`,
  `Dynamics.liftedThrustCone`, `Dynamics.liftedThrustCone_def`, `Dynamics.mem_liftedThrustCone_iff`,
  `Dynamics.mem_liftedThrustCone_iff_mem_secondOrderCone`,
  `Dynamics.mem_thrustAnnulus_iff_mem_liftedThrustCone`, `Dynamics.mem_thrustAnnulus_of_norm_eq`,
  `Dynamics.not_convex_thrustAnnulus`, `Dynamics.convex_liftedThrustCone`,
  `Dynamics.isClosed_liftedThrustCone`, `Dynamics.isCompact_liftedThrustCone`,
  `Dynamics.norm_eq_of_isMinOn_liftedThrustCone`,
  `Dynamics.eq_ρMax_of_isMinOn_liftedThrustCone_of_lt`,
  `Dynamics.eq_ρMin_of_isMinOn_liftedThrustCone_of_gt`.
- `Dynamics.finite_zeros_adjoint_switching_of_isControllable`,
  `Dynamics.isPiecewiseAdmissibleProcess_liftedThrustCone_of_thrustAnnulus`,
  `Dynamics.losslessConvexification_lti_of_isControllable`,
  `Dynamics.losslessConvexification_bolza_equivalence`,
  `Dynamics.losslessConvexification_pontryagin_optimal_of_pos`.
- `Dynamics.pdgDoubleIntegrator_lossless_witness`, `Dynamics.adjoint_zero_sharpness_witness`.

## References

* Danylo Malyuta, Yue Yu, Purnanand Elango, Behçet Açıkmeşe, *Advances in Trajectory
  Optimization for Space Vehicle Control*, arXiv:2108.02335 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Matrix MeasureTheory Set

namespace Dynamics

/-! ### 1. Unit-sphere quadratic keep-out convexification -/

section SphereQuadraticConvexification

/-- Diagonal-shift identity for real quadratic forms:
`q ⬝ᵥ ((M + μ • 1) *ᵥ q) = q ⬝ᵥ (M *ᵥ q) + μ * (q ⬝ᵥ q)`. -/
theorem dotProduct_mulVec_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (μ : ℝ) (q : n → ℝ) :
    q ⬝ᵥ ((M + μ • (1 : Matrix n n ℝ)) *ᵥ q) = q ⬝ᵥ (M *ᵥ q) + μ * (q ⬝ᵥ q) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- On the unit sphere `q ⬝ᵥ q = 1`, the quadratic inequality `q ⬝ᵥ (M *ᵥ q) ≤ 0` is equivalent
to the diagonally shifted inequality `q ⬝ᵥ ((M + μ • 1) *ᵥ q) ≤ μ` for every `μ : ℝ`. -/
theorem dotProduct_mulVec_add_smul_one_le_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (μ : ℝ) {q : n → ℝ} (hq : q ⬝ᵥ q = 1) :
    q ⬝ᵥ (M *ᵥ q) ≤ 0 ↔ q ⬝ᵥ ((M + μ • (1 : Matrix n n ℝ)) *ᵥ q) ≤ μ := by
  rw [dotProduct_mulVec_add_smul_one, hq, mul_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sharp spectral criterion for diagonal-shift positive semidefiniteness: for a real Hermitian
(symmetric) matrix `M`, `M + μ • 1` is positive semidefinite if and only if `-μ ≤ hM.eigenvalues i`
for all `i : n`. -/
theorem posSemidef_add_smul_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    (M + μ • (1 : Matrix n n ℝ)).PosSemidef ↔ ∀ i : n, -μ ≤ hM.eigenvalues i := by
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal (fun i ↦ hM.eigenvalues i + μ)
  have hspec : M + μ • (1 : Matrix n n ℝ) = U * D * Uᴴ := by
    have hM_eq : M = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary
        (diagonal hM.eigenvalues) := by
      simpa [Function.comp_def] using hM.spectral_theorem
    have hD_eq : D = diagonal hM.eigenvalues + μ • (1 : Matrix n n ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    calc
      M + μ • (1 : Matrix n n ℝ)
          = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary
              (diagonal hM.eigenvalues) +
            μ • Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary 1 := by
        conv_lhs => lhs; rw [hM_eq]
        rw [map_one]
      _ = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary
            (diagonal hM.eigenvalues + μ • (1 : Matrix n n ℝ)) := by
        rw [← map_smul, ← map_add]
      _ = U * D * Uᴴ := by
        rw [← hD_eq, Unitary.conjStarAlgAut_apply]
        simp [U, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hD_psd : D.PosSemidef := by
      have hconj := h.conjTranspose_mul_mul_same U
      have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
      have hD_eq : Uᴴ * (M + μ • (1 : Matrix n n ℝ)) * U = D := by
        rw [hspec]
        calc
          Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = 1 * D * 1 := by rw [hU1]
          _ = D := by simp
      rwa [hD_eq] at hconj
    have hle := posSemidef_diagonal_iff.mp hD_psd i
    linarith
  · have hD_psd : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by linarith [h i]
    rw [hspec]
    exact hD_psd.mul_mul_conjTranspose_same U

/-- Sufficient spectral criterion for diagonal-shift positive semidefiniteness: if
`-μ ≤ hM.eigenvalues i` for all `i : n`, then `(M + μ • 1).PosSemidef`. -/
theorem posSemidef_add_smul_one_of_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {μ : ℝ} (hμ : ∀ i : n, -μ ≤ hM.eigenvalues i) :
    (M + μ • (1 : Matrix n n ℝ)).PosSemidef :=
  (posSemidef_add_smul_one_iff hM μ).mpr hμ

/-- Every real symmetric matrix `M : Matrix n n ℝ` admits a nonnegative scalar shift `μ ≥ 0` such
that `M + μ • 1` is positive semidefinite. -/
theorem exists_nonneg_posSemidef_add_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (M + μ • (1 : Matrix n n ℝ)).PosSemidef := by
  have := Fintype.ofFinite n
  have hMh : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, le_rfl, posSemidef_add_smul_one_of_le_eigenvalues hMh fun i ↦ isEmptyElim i⟩
  · let μ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ -hMh.eigenvalues i)
    refine ⟨μ, le_max_left _ _, posSemidef_add_smul_one_of_le_eigenvalues hMh fun i ↦ ?_⟩
    have hle : -hMh.eigenvalues i ≤ μ :=
      (Finset.le_sup' (fun j ↦ -hMh.eigenvalues j) (Finset.mem_univ i)).trans (le_max_right _ _)
    linarith

/-- Every quadratic sublevel set `{q : n → ℝ | q ⬝ᵥ (P *ᵥ q) ≤ μ}` of a positive semidefinite
matrix `P : Matrix n n ℝ` is convex. -/
theorem convex_setOf_dotProduct_mulVec_le {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (μ : ℝ) :
    Convex ℝ {q : n → ℝ | q ⬝ᵥ (P *ᵥ q) ≤ μ} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
  have hPsymm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hsymm_pair : q₁ ⬝ᵥ (P *ᵥ q₂) = q₂ ⬝ᵥ (P *ᵥ q₁) := by
    rw [dotProduct_mulVec, ← hPsymm.eq, vecMul_transpose, dotProduct_comm, hPsymm.eq]
  have hdiff_nonneg : 0 ≤ (q₁ - q₂) ⬝ᵥ (P *ᵥ (q₁ - q₂)) := by
    simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (q₁ - q₂)
  have hexpand : (a • q₁ + b • q₂) ⬝ᵥ (P *ᵥ (a • q₁ + b • q₂)) =
      a ^ 2 * (q₁ ⬝ᵥ (P *ᵥ q₁)) + 2 * (a * b) * (q₁ ⬝ᵥ (P *ᵥ q₂)) +
        b ^ 2 * (q₂ ⬝ᵥ (P *ᵥ q₂)) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hsymm_pair]
    ring
  have hdiff_eq : (q₁ - q₂) ⬝ᵥ (P *ᵥ (q₁ - q₂)) =
      q₁ ⬝ᵥ (P *ᵥ q₁) - 2 * (q₁ ⬝ᵥ (P *ᵥ q₂)) + q₂ ⬝ᵥ (P *ᵥ q₂) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm_pair]
    ring
  have ha_sq : a = a ^ 2 + a * b := by nlinarith [hab]
  have hb_sq : b = a * b + b ^ 2 := by nlinarith [hab]
  have hcomb : (a • q₁ + b • q₂) ⬝ᵥ (P *ᵥ (a • q₁ + b • q₂)) =
      a * (q₁ ⬝ᵥ (P *ᵥ q₁)) + b * (q₂ ⬝ᵥ (P *ᵥ q₂)) -
        (a * b) * ((q₁ - q₂) ⬝ᵥ (P *ᵥ (q₁ - q₂))) := by
    rw [hexpand, hdiff_eq]
    calc
      a ^ 2 * (q₁ ⬝ᵥ (P *ᵥ q₁)) + 2 * (a * b) * (q₁ ⬝ᵥ (P *ᵥ q₂)) +
          b ^ 2 * (q₂ ⬝ᵥ (P *ᵥ q₂))
          = (a ^ 2 + a * b) * (q₁ ⬝ᵥ (P *ᵥ q₁)) + (a * b + b ^ 2) * (q₂ ⬝ᵥ (P *ᵥ q₂)) -
              (a * b) * (q₁ ⬝ᵥ (P *ᵥ q₁) - 2 * (q₁ ⬝ᵥ (P *ᵥ q₂)) + q₂ ⬝ᵥ (P *ᵥ q₂)) := by
        ring
      _ = _ := by rw [← ha_sq, ← hb_sq]
  have hgap : 0 ≤ (a * b) * ((q₁ - q₂) ⬝ᵥ (P *ᵥ (q₁ - q₂))) :=
    mul_nonneg (mul_nonneg ha hb) hdiff_nonneg
  nlinarith

/-- Sharpness witness for indefinite matrices on `Fin 2`: for `M = diagonal ![1, -1]`, both the
raw sublevel set `{q | q ⬝ᵥ M *ᵥ q ≤ 0}` and its unit-sphere intersection fail to be convex,
whereas shifting by `μ = 1 ≥ 0` yields `(M + 1 • 1).PosSemidef` and a convex shifted sublevel set.
-/
theorem not_convex_setOf_indefinite_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else -1
    M.IsSymm ∧
      ¬ Convex ℝ {q : Fin 2 → ℝ | q ⬝ᵥ (M *ᵥ q) ≤ 0} ∧
      ¬ Convex ℝ {q : Fin 2 → ℝ | q ⬝ᵥ q = 1 ∧ q ⬝ᵥ (M *ᵥ q) ≤ 0} ∧
      ∃ μ : ℝ, 0 ≤ μ ∧ (M + μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        Convex ℝ {q : Fin 2 → ℝ |
          q ⬝ᵥ ((M + μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ q) ≤ μ} := by
  intro M
  have hMsymm : M.IsSymm := Matrix.isSymm_diagonal _
  let q₁ : Fin 2 → ℝ := fun _ ↦ 1 / √2
  let q₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / √2 else -(1 / √2)
  have hinv2 : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hq₁_norm : q₁ ⬝ᵥ q₁ = 1 := by
    simp only [q₁, dotProduct, Fin.sum_univ_two, hinv2]
    norm_num
  have hq₂_norm : q₂ ⬝ᵥ q₂ = 1 := by
    simp only [q₂, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      neg_mul_neg, hinv2]
    norm_num
  have hq₁_le : q₁ ⬝ᵥ (M *ᵥ q₁) ≤ 0 := by
    simp only [M, q₁, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    norm_num
  have hq₂_le : q₂ ⬝ᵥ (M *ᵥ q₂) ≤ 0 := by
    simp only [M, q₂, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    norm_num
  have hmid_gt : 0 < ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂) ⬝ᵥ
      (M *ᵥ ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂)) := by
    simp only [M, q₁, q₂, mulVec_diagonal, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hq_mid : ((1 / 2 : ℝ) * (1 / √2) + (1 / 2 : ℝ) * (1 / √2)) *
        (1 * ((1 / 2 : ℝ) * (1 / √2) + (1 / 2 : ℝ) * (1 / √2))) +
        ((1 / 2 : ℝ) * (1 / √2) + (1 / 2 : ℝ) * -(1 / √2)) *
          (-1 * ((1 / 2 : ℝ) * (1 / √2) + (1 / 2 : ℝ) * -(1 / √2))) =
        (1 / √2) * (1 / √2) := by ring
    rw [hq_mid, hinv2]
    norm_num
  have hnc1 : ¬ Convex ℝ {q : Fin 2 → ℝ | q ⬝ᵥ (M *ᵥ q) ≤ 0} := by
    intro hconv
    have hmem := hconv (a := 1 / 2) (b := 1 / 2) hq₁_le hq₂_le (by norm_num) (by norm_num)
      (by norm_num)
    simp only [Set.mem_ofPred_eq] at hmem
    linarith
  have hnc2 : ¬ Convex ℝ {q : Fin 2 → ℝ | q ⬝ᵥ q = 1 ∧ q ⬝ᵥ (M *ᵥ q) ≤ 0} := by
    intro hconv
    have hmem := hconv (a := 1 / 2) (b := 1 / 2) ⟨hq₁_norm, hq₁_le⟩ ⟨hq₂_norm, hq₂_le⟩
      (by norm_num) (by norm_num) (by norm_num)
    simp only [Set.mem_ofPred_eq] at hmem
    linarith [hmem.2]
  have hpsd1 : (M + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have heq : M + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
      norm_num
    rw [heq, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  exact ⟨hMsymm, hnc1, hnc2, 1, zero_le_one, hpsd1, convex_setOf_dotProduct_mulVec_le hpsd1 1⟩

end SphereQuadraticConvexification

/-! ### 2. Annulus control sets, lifted second-order cone, and boundary saturation -/

section AnnulusAndLiftedCone

/-- The nonconvex norm annulus `{u : H | ρMin ≤ ‖u‖ ∧ ‖u‖ ≤ ρMax}` representing nonzero-minimum
thrust bounds. -/
def thrustAnnulus (H : Type*) [NormedAddCommGroup H] (ρMin ρMax : ℝ) : Set H :=
  {u | ρMin ≤ ‖u‖ ∧ ‖u‖ ≤ ρMax}

/-- Definitional unfolding of `Dynamics.thrustAnnulus`. -/
lemma thrustAnnulus_def (H : Type*) [NormedAddCommGroup H] (ρMin ρMax : ℝ) :
    thrustAnnulus H ρMin ρMax = {u | ρMin ≤ ‖u‖ ∧ ‖u‖ ≤ ρMax} := rfl

/-- Membership characterization for `Dynamics.thrustAnnulus`. -/
@[simp, grind =]
lemma mem_thrustAnnulus_iff {H : Type*} [NormedAddCommGroup H] {ρMin ρMax : ℝ} {u : H} :
    u ∈ thrustAnnulus H ρMin ρMax ↔ ρMin ≤ ‖u‖ ∧ ‖u‖ ≤ ρMax := Iff.rfl

/-- The convex second-order cone lifting `{p : H × ℝ | ‖p.1‖ ≤ p.2 ∧ ρMin ≤ p.2 ∧ p.2 ≤ ρMax}`
of `Dynamics.thrustAnnulus`. -/
def liftedThrustCone (H : Type*) [NormedAddCommGroup H] (ρMin ρMax : ℝ) : Set (H × ℝ) :=
  {p | ‖p.1‖ ≤ p.2 ∧ ρMin ≤ p.2 ∧ p.2 ≤ ρMax}

/-- Definitional unfolding of `Dynamics.liftedThrustCone`. -/
lemma liftedThrustCone_def (H : Type*) [NormedAddCommGroup H] (ρMin ρMax : ℝ) :
    liftedThrustCone H ρMin ρMax = {p | ‖p.1‖ ≤ p.2 ∧ ρMin ≤ p.2 ∧ p.2 ≤ ρMax} := rfl

/-- Membership characterization for `Dynamics.liftedThrustCone`. -/
@[simp, grind =]
lemma mem_liftedThrustCone_iff {H : Type*} [NormedAddCommGroup H] {ρMin ρMax : ℝ} {p : H × ℝ} :
    p ∈ liftedThrustCone H ρMin ρMax ↔ ‖p.1‖ ≤ p.2 ∧ ρMin ≤ p.2 ∧ p.2 ≤ ρMax := Iff.rfl

/-- Bridge characterizing `Dynamics.liftedThrustCone` via `ProperCone.secondOrderCone`. -/
lemma mem_liftedThrustCone_iff_mem_secondOrderCone {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ρMin ρMax : ℝ} {p : H × ℝ} :
    p ∈ liftedThrustCone H ρMin ρMax ↔
      WithLp.toLp 2 (p.2, p.1) ∈ ProperCone.secondOrderCone H ∧ ρMin ≤ p.2 ∧ p.2 ≤ ρMax := by
  rw [mem_liftedThrustCone_iff, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd,
    WithLp.toLp_fst]

/-- Exact lifting correspondence: `u` belongs to `thrustAnnulus` if and only if `(u, ‖u‖)` belongs
to `liftedThrustCone`. -/
lemma mem_thrustAnnulus_iff_mem_liftedThrustCone {H : Type*} [NormedAddCommGroup H]
    {ρMin ρMax : ℝ} {u : H} :
    u ∈ thrustAnnulus H ρMin ρMax ↔ (u, ‖u‖) ∈ liftedThrustCone H ρMin ρMax := by
  simp

/-- Boundary saturation recovery: if `(u, σ) ∈ liftedThrustCone H ρMin ρMax` and `‖u‖ = σ`, then
`u ∈ thrustAnnulus H ρMin ρMax`. -/
lemma mem_thrustAnnulus_of_norm_eq {H : Type*} [NormedAddCommGroup H] {ρMin ρMax : ℝ}
    {u : H} {σ : ℝ} (hmem : (u, σ) ∈ liftedThrustCone H ρMin ρMax) (heq : ‖u‖ = σ) :
    u ∈ thrustAnnulus H ρMin ρMax := by
  rw [mem_liftedThrustCone_iff] at hmem
  rw [mem_thrustAnnulus_iff, heq]
  exact hmem.2

/-- Nonconvexity of the thrust annulus over any nontrivial real normed space whenever
`0 < ρMin ≤ ρMax`. -/
theorem not_convex_thrustAnnulus {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Nontrivial H] {ρMin ρMax : ℝ} (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) :
    ¬ Convex ℝ (thrustAnnulus H ρMin ρMax) := by
  intro hconv
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : H := (ρMin / ‖v‖) • v
  have hu_norm : ‖u‖ = ρMin := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρMin.le hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  have hu_mem : u ∈ thrustAnnulus H ρMin ρMax := ⟨hu_norm.ge, hu_norm.le.trans hρ⟩
  have hnu_mem : -u ∈ thrustAnnulus H ρMin ρMax := by
    rw [mem_thrustAnnulus_iff, norm_neg, hu_norm]
    exact ⟨le_rfl, hρ⟩
  have hmid := hconv hu_mem hnu_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hzero : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by
    rw [smul_neg, ← sub_eq_add_neg, sub_self]
  rw [hzero, mem_thrustAnnulus_iff, norm_zero] at hmid
  linarith

/-- Convexity of the lifted second-order cone control set `Dynamics.liftedThrustCone` over any real
normed space. -/
theorem convex_liftedThrustCone (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ρMin ρMax : ℝ) :
    Convex ℝ (liftedThrustCone H ρMin ρMax) := by
  let L : H × ℝ →ₗ[ℝ] WithLp 2 (ℝ × H) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.2, p.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpre : liftedThrustCone H ρMin ρMax =
      (L ⁻¹' (ProperCone.secondOrderCone H : Set (WithLp 2 (ℝ × H)))) ∩
        (Prod.snd ⁻¹' Set.Icc ρMin ρMax) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
      mem_liftedThrustCone_iff_mem_secondOrderCone]
    rfl
  rw [hpre]
  exact ((ProperCone.secondOrderCone H).convex.linear_preimage L).inter
    ((convex_Icc ρMin ρMax).linear_preimage (LinearMap.snd ℝ H ℝ))

/-- Closedness of `Dynamics.liftedThrustCone` over any real normed additive commutative group. -/
theorem isClosed_liftedThrustCone (H : Type*) [NormedAddCommGroup H] (ρMin ρMax : ℝ) :
    IsClosed (liftedThrustCone H ρMin ρMax) := by
  have heq : liftedThrustCone H ρMin ρMax =
      {p : H × ℝ | ‖p.1‖ ≤ p.2} ∩ (Prod.snd ⁻¹' Set.Icc ρMin ρMax) := by
    ext p
    simp [mem_liftedThrustCone_iff]
  rw [heq]
  exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_snd).inter
    (isClosed_Icc.preimage continuous_snd)

/-- Compactness of `Dynamics.liftedThrustCone` over any finite-dimensional real normed space. -/
theorem isCompact_liftedThrustCone (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (ρMin ρMax : ℝ) :
    IsCompact (liftedThrustCone H ρMin ρMax) := by
  refine ((isCompact_closedBall (0 : H) (max 0 ρMax)).prod
      (isCompact_Icc (a := ρMin) (b := ρMax))).of_isClosed_subset
    (isClosed_liftedThrustCone H ρMin ρMax) fun p hp ↦ ?_
  rw [mem_liftedThrustCone_iff] at hp
  exact ⟨Metric.mem_closedBall.mpr (by simpa using hp.1.trans (hp.2.2.trans (le_max_right 0 ρMax))),
    hp.2⟩

/-- **Pointwise Hamiltonian boundary saturation**: if `w ≠ 0` in a real inner product space `H`,
then every minimizer `(u, σ)` of `p ↦ inner ℝ w p.1 + p₀ * p.2` on `liftedThrustCone H ρMin ρMax`
saturates the cone boundary `‖u‖ = σ` and satisfies `u = -(σ / ‖w‖) • w`. -/
theorem norm_eq_of_isMinOn_liftedThrustCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρMin ρMax p₀ : ℝ} {w u : H} {σ : ℝ} (hw : w ≠ 0)
    (hmem : (u, σ) ∈ liftedThrustCone H ρMin ρMax)
    (hmin : IsMinOn (fun p : H × ℝ ↦ inner ℝ w p.1 + p₀ * p.2)
      (liftedThrustCone H ρMin ρMax) (u, σ)) :
    ‖u‖ = σ ∧ u = -(σ / ‖w‖) • w := by
  rw [mem_liftedThrustCone_iff] at hmem
  have hσ_nonneg : 0 ≤ σ := (norm_nonneg u).trans hmem.1
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u_dir : H := -(σ / ‖w‖) • w
  have hu_dir_norm : ‖u_dir‖ = σ := by
    dsimp only [u_dir]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hσ_nonneg,
      abs_of_pos hw_pos, div_mul_cancel₀ _ hw_pos.ne']
  have hu_dir_mem : (u_dir, σ) ∈ liftedThrustCone H ρMin ρMax :=
    ⟨hu_dir_norm.le, hmem.2⟩
  have hle : inner ℝ w u + p₀ * σ ≤ inner ℝ w u_dir + p₀ * σ := hmin hu_dir_mem
  have hinner_dir : inner ℝ w u_dir = -(σ * ‖w‖) := by
    simp only [u_dir, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hw_pos.ne']
  have hinner_le : inner ℝ w u ≤ -(σ * ‖w‖) := by linarith [hle, hinner_dir]
  have hcs : -(‖w‖ * ‖u‖) ≤ inner ℝ w u := (abs_le.mp (abs_real_inner_le_norm w u)).1
  have hle_norm : -(σ * ‖w‖) ≤ -(‖w‖ * ‖u‖) := by nlinarith [hmem.1, hw_pos]
  have hinner_eq : inner ℝ w u = -(σ * ‖w‖) := by linarith
  have hnorm_mul : ‖w‖ * ‖u‖ = ‖w‖ * σ := by linarith
  have hnorm_eq : ‖u‖ = σ := mul_left_cancel₀ hw_pos.ne' hnorm_mul
  have hsq_zero : ‖u - u_dir‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm_eq, hu_dir_norm]
    have hinner_u_dir : inner ℝ u u_dir = σ ^ 2 := by
      rw [real_inner_comm]
      simp only [u_dir, neg_smul, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      rw [hinner_eq]
      field_simp [hw_pos.ne']
    rw [hinner_u_dir]
    ring
  have hu_eq : u = u_dir := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  exact ⟨hnorm_eq, hu_eq⟩

/-- In the high-adjoint-gain regime `p₀ < ‖w‖`, any minimizer `(u, σ)` of `⟪w, u⟫ + p₀ * σ` on
`liftedThrustCone H ρMin ρMax` attains maximum thrust `σ = ρMax`. -/
theorem eq_ρMax_of_isMinOn_liftedThrustCone_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρMin ρMax p₀ : ℝ} {w u : H} {σ : ℝ} (hw : w ≠ 0)
    (hmem : (u, σ) ∈ liftedThrustCone H ρMin ρMax)
    (hmin : IsMinOn (fun p : H × ℝ ↦ inner ℝ w p.1 + p₀ * p.2)
      (liftedThrustCone H ρMin ρMax) (u, σ))
    (hlt : p₀ < ‖w‖) :
    σ = ρMax := by
  have ⟨_, hu_eq⟩ := norm_eq_of_isMinOn_liftedThrustCone hw hmem hmin
  rw [mem_liftedThrustCone_iff] at hmem
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hρMax_nonneg : 0 ≤ ρMax := ((norm_nonneg u).trans hmem.1).trans hmem.2.2
  let uMax : H := -(ρMax / ‖w‖) • w
  have huMax_norm : ‖uMax‖ = ρMax := by
    dsimp only [uMax]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hρMax_nonneg,
      abs_of_pos hw_pos, div_mul_cancel₀ _ hw_pos.ne']
  have huMax_mem : (uMax, ρMax) ∈ liftedThrustCone H ρMin ρMax :=
    ⟨huMax_norm.le, hmem.2.1.trans hmem.2.2, le_rfl⟩
  have hle : inner ℝ w u + p₀ * σ ≤ inner ℝ w uMax + p₀ * ρMax := hmin huMax_mem
  have h1 : inner ℝ w u = -(σ * ‖w‖) := by
    rw [hu_eq, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hw_pos.ne']
  have h2 : inner ℝ w uMax = -(ρMax * ‖w‖) := by
    simp only [uMax, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hw_pos.ne']
  rw [h1, h2] at hle
  have hdiff : (‖w‖ - p₀) * (ρMax - σ) ≤ 0 := by linarith
  by_contra hne
  have hpos : 0 < (‖w‖ - p₀) * (ρMax - σ) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (lt_of_le_of_ne hmem.2.2 hne))
  linarith

/-- In the low-adjoint-gain regime `‖w‖ < p₀` with `0 ≤ ρMin`, any minimizer `(u, σ)` of
`⟪w, u⟫ + p₀ * σ` on `liftedThrustCone H ρMin ρMax` attains minimum thrust `σ = ρMin`. -/
theorem eq_ρMin_of_isMinOn_liftedThrustCone_of_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρMin ρMax p₀ : ℝ} (hρMin : 0 ≤ ρMin) {w u : H} {σ : ℝ}
    (hw : w ≠ 0) (hmem : (u, σ) ∈ liftedThrustCone H ρMin ρMax)
    (hmin : IsMinOn (fun p : H × ℝ ↦ inner ℝ w p.1 + p₀ * p.2)
      (liftedThrustCone H ρMin ρMax) (u, σ))
    (hgt : ‖w‖ < p₀) :
    σ = ρMin := by
  have ⟨_, hu_eq⟩ := norm_eq_of_isMinOn_liftedThrustCone hw hmem hmin
  rw [mem_liftedThrustCone_iff] at hmem
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let uMin : H := -(ρMin / ‖w‖) • w
  have huMin_norm : ‖uMin‖ = ρMin := by
    dsimp only [uMin]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hρMin,
      abs_of_pos hw_pos, div_mul_cancel₀ _ hw_pos.ne']
  have huMin_mem : (uMin, ρMin) ∈ liftedThrustCone H ρMin ρMax :=
    ⟨huMin_norm.le, le_rfl, hmem.2.1.trans hmem.2.2⟩
  have hle : inner ℝ w u + p₀ * σ ≤ inner ℝ w uMin + p₀ * ρMin := hmin huMin_mem
  have h1 : inner ℝ w u = -(σ * ‖w‖) := by
    rw [hu_eq, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hw_pos.ne']
  have h2 : inner ℝ w uMin = -(ρMin * ‖w‖) := by
    simp only [uMin, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hw_pos.ne']
  rw [h1, h2] at hle
  have hdiff : (p₀ - ‖w‖) * (σ - ρMin) ≤ 0 := by linarith
  by_contra hne
  have hpos : 0 < (p₀ - ‖w‖) * (σ - ρMin) :=
    mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (lt_of_le_of_ne hmem.2.1 (Ne.symm hne)))
  linarith

end AnnulusAndLiftedCone

/-! ### 3. Analytic controllability nonvanishing and LTI lossless convexification -/

section LosslessConvexificationLTI

private lemma analyticOnNhd_adjoint_switching {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (η : n → ℝ) (b : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η)) Set.univ := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix n n ℝ →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun X ↦ Bᵀ *ᵥ (X *ᵥ η)
      map_add' := fun X Y ↦ by simp [add_mulVec, mulVec_add]
      map_smul' := fun c X ↦ by simp [smul_mulVec, mulVec_smul] }
  open scoped Matrix.Norms.Operator in
  let Lc : Matrix n n ℝ →L[ℝ] (m → ℝ) := L.toContinuousLinearMap
  intro t _
  have harg : AnalyticAt ℝ (fun s : ℝ ↦ (b - s) • Aᵀ) t :=
    (analyticAt_const.sub analyticAt_id).smul analyticAt_const
  open scoped Matrix.Norms.Operator in
  have hexp : AnalyticAt ℝ (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ) ((b - t) • Aᵀ) :=
    NormedSpace.exp_analytic ((b - t) • Aᵀ)
  have h1 : AnalyticAt ℝ (fun s : ℝ ↦ NormedSpace.exp ((b - s) • Aᵀ)) t :=
    hexp.comp (f := fun s : ℝ ↦ (b - s) • Aᵀ) harg
  exact (Lc.analyticAt _).comp (f := fun s : ℝ ↦ NormedSpace.exp ((b - s) • Aᵀ)) h1

/-- **Real-analytic controllability nonvanishing**: if `(A, B)` is Kalman controllable over `ℝ` and
`η ≠ 0`, then the adjoint switching function `t ↦ Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η)`
vanishes at only finitely many points in any compact interval `[a, b]`. -/
theorem finite_zeros_adjoint_switching_of_isControllable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : Matrix.IsControllable A B)
    {η : n → ℝ} (hη : η ≠ 0) (a b : ℝ) :
    ({t ∈ Set.Icc a b | Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) = 0}).Finite := by
  let f : ℝ → (m → ℝ) := fun t ↦ Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η)
  have hf_an : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_adjoint_switching A B η b
  rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hne
  · have hW : (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1).PosDef :=
      Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl zero_lt_one
        continuousOn_const (fun _ _ ↦ zero_le_one) ⟨1 / 2, by norm_num, zero_lt_one⟩
    have hquad : η ⬝ᵥ (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1 *ᵥ η) = 0 := by
      rw [Matrix.dotProduct_weightedControllabilityGramian_mulVec A B zero_le_one
        continuousOn_const η]
      have hterm : ∀ s : ℝ, Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η) = 0 := fun s ↦ by
        have hs := hzero (Set.mem_univ (b + s))
        simpa [f] using hs
      simp only [hterm, dotProduct_zero, mul_zero, intervalIntegral.integral_zero]
    have hpos : 0 < η ⬝ᵥ (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1 *ᵥ η) := by
      simpa [star_trivial] using hW.dotProduct_mulVec_pos hη
    linarith
  · have hcod : {t : ℝ | f t ≠ 0} ∈ Filter.codiscreteWithin (Set.Icc a b) :=
      Filter.codiscreteWithin_mono (Set.subset_univ (Set.Icc a b)) hne
    have hfin : (Set.Icc a b \ {t : ℝ | f t ≠ 0}).Finite :=
      isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hcod
    have heq : {t ∈ Set.Icc a b | f t = 0} = Set.Icc a b \ {t : ℝ | f t ≠ 0} := by
      ext t
      simp
    simpa only [f] using heq ▸ hfin

/-- Every `thrustAnnulus`-admissible LTI process `(x, u)` lifts to a `liftedThrustCone`-admissible
process `(x, fun t ↦ (u t, ‖u t‖))` with identical trajectory and identical Bolza cost. -/
theorem isPiecewiseAdmissibleProcess_liftedThrustCone_of_thrustAnnulus {n m : Type*} [Fintype n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {g : ℝ → EuclideanSpace ℝ n}
    {ρMin ρMax a b : ℝ} {x₀ : EuclideanSpace ℝ n} {x : ℝ → EuclideanSpace ℝ n}
    {u : ℝ → EuclideanSpace ℝ m}
    (hadm : IsPiecewiseAdmissibleProcess
      (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.ofLp) + g t) (fun _ _ v ↦ ‖v‖)
      (thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x u) :
    IsPiecewiseAdmissibleProcess
      (fun t z (q : EuclideanSpace ℝ m × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x
      (fun t ↦ (u t, ‖u t‖)) := by
  obtain ⟨hx₀, hx_cont, hu_mem, hf_int, hL_int, F, hdx⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hadm
  exact isPiecewiseAdmissibleProcess_iff.mpr
    ⟨hx₀, hx_cont, fun t ht ↦ mem_thrustAnnulus_iff_mem_liftedThrustCone.mp (hu_mem t ht),
      hf_int, hL_int, F, hdx⟩

private lemma exists_unit_vector_of_isControllable_of_ne_zero {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) {η : n → ℝ} (hη : η ≠ 0) :
    ∃ e₀ : EuclideanSpace ℝ m, ‖e₀‖ = 1 := by
  classical
  have hm : Nonempty m := by
    by_contra hm_empty
    rw [not_nonempty_iff] at hm_empty
    have hreach : Matrix.reachableSubmodule A B = ⊥ := by
      rw [Matrix.reachableSubmodule_def, eq_bot_iff]
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨v, rfl⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0]
    have htop : (⊤ : Submodule ℝ (n → ℝ)) = ⊥ := by
      rw [← Matrix.isControllable_iff.mp hctrl, hreach]
    have hη_mem : η ∈ (⊤ : Submodule ℝ (n → ℝ)) := Submodule.mem_top
    rw [htop, Submodule.mem_bot] at hη_mem
    exact hη hη_mem
  obtain ⟨j₀⟩ := hm
  refine ⟨PiLp.single 2 j₀ (1 : ℝ), ?_⟩
  rw [PiLp.norm_single, norm_one]

private lemma inner_withLp_mulVec {n m : Type*} [Fintype n] [Fintype m] (B : Matrix n m ℝ)
    (p : n → ℝ) (u : EuclideanSpace ℝ m) :
    inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 (B *ᵥ u.ofLp)) =
      inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ p)) u := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_mulVec, ← vecMul_transpose, dotProduct_comm]

/-- **Continuous-time LTI lossless convexification recovery theorem**: for a Kalman controllable
pair `(A, B)`, drift `g`, and relaxed `liftedThrustCone`-admissible process `(x_star, (u_star,
σ_star))` minimizing the Pontryagin control Hamiltonian `⟪Bᵀ *ᵥ p t, u⟫ + p₀ * σ` on
`(a, b)` (`a ≤ b`) along `p t = exp ((b - t) • Aᵀ) *ᵥ η` with `η ≠ 0`, boundary saturation
`‖u_star t‖ = σ_star t` holds off the finite switching-zero set `Z`, and modifying `u_star` on at
most `Z ∪ {a, b}` yields a `thrustAnnulus`-admissible process `(x_star, u_feas)` with identical
trajectory `x_star` and identical fuel cost `∫ t in a..b, ‖u_feas t‖ = ∫ t in a..b, σ_star t`. -/
theorem losslessConvexification_lti_of_isControllable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : Matrix.IsControllable A B)
    (g : ℝ → EuclideanSpace ℝ n) {ρMin ρMax a b : ℝ} (hab : a ≤ b) {x₀ : EuclideanSpace ℝ n}
    {x_star : ℝ → EuclideanSpace ℝ n} {u_star : ℝ → EuclideanSpace ℝ m} {σ_star : ℝ → ℝ}
    (hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ m × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x_star
      (fun t ↦ (u_star t, σ_star t)))
    (p₀ : ℝ) {η : n → ℝ} (hη : η ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo a b,
      IsMinOn (fun q : EuclideanSpace ℝ m × ℝ ↦
          inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η))) q.1 + p₀ * q.2)
        (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) (u_star t, σ_star t)) :
    ({t ∈ Set.Icc a b | Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) = 0}).Finite ∧
      (∀ t ∈ Set.Ioo a b, Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) ≠ 0 →
        ‖u_star t‖ = σ_star t ∧ u_star t ∈ thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax) ∧
      ∃ u_feas : ℝ → EuclideanSpace ℝ m,
        (∀ t ∈ Set.Ioo a b, Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) ≠ 0 →
          u_feas t = u_star t) ∧
        ({t ∈ Set.Icc a b | u_feas t ≠ u_star t}).Finite ∧
        IsPiecewiseAdmissibleProcess
          (fun t x u ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + g t)
          (fun _ _ u ↦ ‖u‖) (thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x_star u_feas ∧
        (∀ t ∈ Set.Icc a b, ‖u_feas t‖ = σ_star t) ∧
        (∫ t in a..b, ‖u_feas t‖) = ∫ t in a..b, σ_star t := by
  classical
  let Z : Set ℝ := {t ∈ Set.Icc a b | Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) = 0}
  have hZ_fin : Z.Finite := finite_zeros_adjoint_switching_of_isControllable hctrl hη a b
  obtain ⟨hx₀, hx_cont, hq_mem, hf_int, hσ_int, F_star, hdx_star⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hadm_star
  have hsat : ∀ t ∈ Set.Ioo a b, Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) ≠ 0 →
      ‖u_star t‖ = σ_star t ∧ u_star t ∈ thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax := by
    intro t ht hw_ne
    let w : EuclideanSpace ℝ m :=
      WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η))
    have hw_ne' : w ≠ 0 := by
      intro hw0
      apply hw_ne
      exact congrArg WithLp.ofLp hw0
    have hq_t := hq_mem t (Ioo_subset_Icc_self ht)
    have hnorm := (norm_eq_of_isMinOn_liftedThrustCone hw_ne' hq_t (hmin t ht)).1
    exact ⟨hnorm, mem_thrustAnnulus_of_norm_eq hq_t hnorm⟩
  obtain ⟨e₀, he₀⟩ := exists_unit_vector_of_isControllable_of_ne_zero hctrl hη
  let S : Set ℝ := Z ∪ {a, b}
  have hS_fin : S.Finite := hZ_fin.union ((Set.finite_singleton b).insert a)
  let F_S : Finset ℝ := hS_fin.toFinset
  let u_feas : ℝ → EuclideanSpace ℝ m :=
    fun t ↦ if t ∈ Set.Ioo a b \ Z then u_star t else σ_star t • e₀
  have hu_feas_eq : ∀ t ∈ Set.Ioo a b, Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) ≠ 0 →
      u_feas t = u_star t := by
    intro t ht hw
    have ht_notZ : t ∉ Z := fun hmem ↦ hw hmem.2
    simp only [u_feas, Set.mem_sdiff, ht, ht_notZ, not_false_eq_true, and_self, ↓reduceIte]
  have hu_feas_diff_sub : {t ∈ Set.Icc a b | u_feas t ≠ u_star t} ⊆ S := by
    intro t ⟨ht_Icc, hne⟩
    by_contra ht_notS
    have hnotZ : t ∉ Z := fun h ↦ ht_notS (Or.inl h)
    have hne_a : t ≠ a := fun h ↦ ht_notS (Or.inr (Or.inl h))
    have hne_b : t ≠ b := fun h ↦ ht_notS (Or.inr (Or.inr h))
    have ht_Ioo : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne ht_Icc.1 hne_a.symm, lt_of_le_of_ne ht_Icc.2 hne_b⟩
    exact hne (by simp only [u_feas, Set.mem_sdiff, ht_Ioo, hnotZ, not_false_eq_true, and_self,
      ↓reduceIte])
  have hu_feas_diff_fin : ({t ∈ Set.Icc a b | u_feas t ≠ u_star t}).Finite :=
    hS_fin.subset hu_feas_diff_sub
  have hu_feas_norm : ∀ t ∈ Set.Icc a b, ‖u_feas t‖ = σ_star t := by
    intro t ht
    have hq_t := mem_liftedThrustCone_iff.mp (hq_mem t ht)
    have hσ_nonneg : 0 ≤ σ_star t := (norm_nonneg (u_star t)).trans hq_t.1
    by_cases hmem : t ∈ Set.Ioo a b \ Z
    · have hw_ne : Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) ≠ 0 :=
        fun h0 ↦ hmem.2 ⟨ht, h0⟩
      rw [show u_feas t = u_star t from by simp only [u_feas, hmem, ↓reduceIte]]
      exact (hsat t hmem.1 hw_ne).1
    · rw [show u_feas t = σ_star t • e₀ from by simp only [u_feas, hmem, ↓reduceIte],
        norm_smul, Real.norm_of_nonneg hσ_nonneg, he₀, mul_one]
  have hu_feas_mem : ∀ t ∈ Set.Icc a b,
      u_feas t ∈ thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax := fun t ht ↦ by
    have hq_t := mem_liftedThrustCone_iff.mp (hq_mem t ht)
    rw [mem_thrustAnnulus_iff, hu_feas_norm t ht]
    exact hq_t.2
  have hnot_FS : ∀ᵐ t ∂volume, t ∉ (F_S : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using F_S.finite_toSet.measure_zero volume
  have hf_feas_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (A *ᵥ (x_star t).ofLp + B *ᵥ (u_feas t).ofLp) + g t)
      volume a b := by
    refine hf_int.congr_ae ?_
    rw [Set.uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hnot_FS] with t ht_notFS ht_Ioc
    have ht_Icc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht_Ioc
    have ht_notS : t ∉ S := fun hmem ↦ ht_notFS (hS_fin.mem_toFinset.mpr hmem)
    have ht_notZ : t ∉ Z := fun h ↦ ht_notS (Or.inl h)
    have hne_a : t ≠ a := fun h ↦ ht_notS (Or.inr (Or.inl h))
    have hne_b : t ≠ b := fun h ↦ ht_notS (Or.inr (Or.inr h))
    have ht_Ioo : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne ht_Icc.1 hne_a.symm, lt_of_le_of_ne ht_Icc.2 hne_b⟩
    rw [show u_feas t = u_star t from by
      simp only [u_feas, Set.mem_sdiff, ht_Ioo, ht_notZ, not_false_eq_true, and_self, ↓reduceIte]]
  have hnorm_int : IntervalIntegrable (fun t ↦ ‖u_feas t‖) volume a b := by
    refine hσ_int.congr ?_
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    exact (hu_feas_norm t (Set.Ioc_subset_Icc_self ht)).symm
  have hdx_feas : ∀ t ∈ Set.Ioo a b \ ((F_star ∪ F_S : Finset ℝ) : Set ℝ),
      HasDerivAt x_star (WithLp.toLp 2 (A *ᵥ (x_star t).ofLp + B *ᵥ (u_feas t).ofLp) + g t) t := by
    intro t ht
    have ht_Fstar : t ∉ (F_star : Set ℝ) :=
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_S h))
    have ht_FS : t ∉ (F_S : Set ℝ) :=
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F_star h))
    have ht_notZ : t ∉ Z := fun h ↦ ht_FS (hS_fin.mem_toFinset.mpr (Or.inl h))
    rw [show u_feas t = u_star t from by
      simp only [u_feas, Set.mem_sdiff, ht.1, ht_notZ, not_false_eq_true, and_self, ↓reduceIte]]
    exact hdx_star t ⟨ht.1, ht_Fstar⟩
  have hint_eq : (∫ t in a..b, ‖u_feas t‖) = ∫ t in a..b, σ_star t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    exact hu_feas_norm t ht
  exact ⟨hZ_fin, hsat, u_feas, hu_feas_eq, hu_feas_diff_fin,
    isPiecewiseAdmissibleProcess_iff.mpr
      ⟨hx₀, hx_cont, hu_feas_mem, hf_feas_int, hnorm_int, F_star ∪ F_S, hdx_feas⟩,
    hu_feas_norm, hint_eq⟩

/-- **Bolza optimality equivalence under lossless convexification**: under the hypotheses of
`Dynamics.losslessConvexification_lti_of_isControllable`, if `(x_star, (u_star, σ_star))` minimizes
the relaxed Bolza cost over all `liftedThrustCone`-admissible processes reaching `S_term`, then the
recovered process `(x_star, u_feas)` globally minimizes the original nonconvex annulus-constrained
Bolza cost over `S_term`, with identical trajectory and identical optimal value. -/
theorem losslessConvexification_bolza_equivalence {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : Matrix.IsControllable A B)
    (g : ℝ → EuclideanSpace ℝ n) (Φ : EuclideanSpace ℝ n → ℝ) (S_term : Set (EuclideanSpace ℝ n))
    {ρMin ρMax a b : ℝ} (hab : a ≤ b) {x₀ : EuclideanSpace ℝ n}
    {x_star : ℝ → EuclideanSpace ℝ n} {u_star : ℝ → EuclideanSpace ℝ m} {σ_star : ℝ → ℝ}
    (hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ m × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x_star
      (fun t ↦ (u_star t, σ_star t)))
    (p₀ : ℝ) {η : n → ℝ} (hη : η ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo a b,
      IsMinOn (fun q : EuclideanSpace ℝ m × ℝ ↦
          inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η))) q.1 + p₀ * q.2)
        (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) (u_star t, σ_star t))
    (hopt_rel : ∀ (x : ℝ → EuclideanSpace ℝ n) (q : ℝ → EuclideanSpace ℝ m × ℝ),
      IsPiecewiseAdmissibleProcess
        (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.1.ofLp) + g t) (fun _ _ v ↦ v.2)
        (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x q →
      x b ∈ S_term →
      bolzaCost (fun _ _ (v : EuclideanSpace ℝ m × ℝ) ↦ v.2) Φ a b x_star
          (fun t ↦ (u_star t, σ_star t)) ≤
        bolzaCost (fun _ _ (v : EuclideanSpace ℝ m × ℝ) ↦ v.2) Φ a b x q) :
    ∃ u_feas : ℝ → EuclideanSpace ℝ m,
      IsPiecewiseAdmissibleProcess
        (fun t x u ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + g t)
        (fun _ _ u ↦ ‖u‖) (thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x_star u_feas ∧
      bolzaCost (fun _ _ (u : EuclideanSpace ℝ m) ↦ ‖u‖) Φ a b x_star u_feas =
        bolzaCost (fun _ _ (q : EuclideanSpace ℝ m × ℝ) ↦ q.2) Φ a b x_star
          (fun t ↦ (u_star t, σ_star t)) ∧
      ∀ (x : ℝ → EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m),
        IsPiecewiseAdmissibleProcess
          (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.ofLp) + g t)
          (fun _ _ v ↦ ‖v‖) (thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x u →
        x b ∈ S_term →
        bolzaCost (fun _ _ (v : EuclideanSpace ℝ m) ↦ ‖v‖) Φ a b x_star u_feas ≤
          bolzaCost (fun _ _ (v : EuclideanSpace ℝ m) ↦ ‖v‖) Φ a b x u := by
  obtain ⟨-, -, u_feas, -, -, hadm_feas, -, hint_eq⟩ :=
    losslessConvexification_lti_of_isControllable hctrl g hab hadm_star p₀ hη hmin
  refine ⟨u_feas, hadm_feas, ?_, fun x u hadm hterm ↦ ?_⟩
  · simp only [bolzaCost_apply, hint_eq]
  · have hcost_eq : bolzaCost (fun _ _ (v : EuclideanSpace ℝ m) ↦ ‖v‖) Φ a b x_star u_feas =
        bolzaCost (fun _ _ (q : EuclideanSpace ℝ m × ℝ) ↦ q.2) Φ a b x_star
          (fun t ↦ (u_star t, σ_star t)) := by
      simp only [bolzaCost_apply, hint_eq]
    rw [hcost_eq]
    exact hopt_rel x (fun t ↦ (u t, ‖u t‖))
      (isPiecewiseAdmissibleProcess_liftedThrustCone_of_thrustAnnulus hadm) hterm

/-- **Normal Pontryagin global optimality for fixed-endpoint lossless convexification**: whenever
`0 < p₀` and `x_star b = x_ref`, the Pontryagin Hamiltonian minimization condition in
`Dynamics.losslessConvexification_lti_of_isControllable` automatically certifies via
Mangasarian–Pontryagin sufficiency that the recovered `thrustAnnulus`-feasible process
`(x_star, u_feas)` globally minimizes `bolzaCost` and total fuel `∫ t in a..b, ‖u t‖` among all
`thrustAnnulus`-admissible processes steering `x₀` to `x_ref`. -/
theorem losslessConvexification_pontryagin_optimal_of_pos {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (g : ℝ → EuclideanSpace ℝ n) (Φ : EuclideanSpace ℝ n → ℝ)
    {ρMin ρMax a b : ℝ} (hab : a ≤ b) {x₀ x_ref : EuclideanSpace ℝ n}
    {x_star : ℝ → EuclideanSpace ℝ n} {u_star : ℝ → EuclideanSpace ℝ m} {σ_star : ℝ → ℝ}
    (hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ m × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x_star
      (fun t ↦ (u_star t, σ_star t)))
    (hterm_star : x_star b = x_ref) {p₀ : ℝ} (hp₀ : 0 < p₀) {η : n → ℝ} (hη : η ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo a b,
      IsMinOn (fun q : EuclideanSpace ℝ m × ℝ ↦
          inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η))) q.1 + p₀ * q.2)
        (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax) (u_star t, σ_star t)) :
    ∃ u_feas : ℝ → EuclideanSpace ℝ m,
      IsPiecewiseAdmissibleProcess
        (fun t x u ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + g t)
        (fun _ _ u ↦ ‖u‖) (thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x_star u_feas ∧
      (∫ t in a..b, ‖u_feas t‖) = (∫ t in a..b, σ_star t) ∧
      ∀ (x : ℝ → EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m),
        IsPiecewiseAdmissibleProcess
          (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.ofLp) + g t)
          (fun _ _ v ↦ ‖v‖) (thrustAnnulus (EuclideanSpace ℝ m) ρMin ρMax) a b x₀ x u →
        x b = x_ref →
        (∫ t in a..b, ‖u_feas t‖) ≤ (∫ t in a..b, ‖u t‖) ∧
        bolzaCost (fun _ _ (v : EuclideanSpace ℝ m) ↦ ‖v‖) Φ a b x_star u_feas ≤
          bolzaCost (fun _ _ (v : EuclideanSpace ℝ m) ↦ ‖v‖) Φ a b x u := by
  let f_rel : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m × ℝ → EuclideanSpace ℝ n :=
    fun t x q ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t
  let L_rel : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m × ℝ → ℝ := fun _ _ q ↦ q.2
  let p_norm : ℝ → EuclideanSpace ℝ n :=
    fun t ↦ p₀⁻¹ • WithLp.toLp 2 (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η)
  let p'_norm : ℝ → EuclideanSpace ℝ n :=
    fun t ↦ -(p₀⁻¹ • WithLp.toLp 2 ((Aᵀ * NormedSpace.exp ((b - t) • Aᵀ)) *ᵥ η))
  have hp_deriv : ∀ t : ℝ, HasDerivAt p_norm (p'_norm t) t := by
    intro t
    have h1 := (Matrix.hasDerivAt_exp_smul_mulVec Aᵀ η (b - t)).scomp t
      ((hasDerivAt_id t).const_sub b)
    let toLpCLM : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
      (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap.toContinuousLinearMap
    have h2 := toLpCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h3 := HasDerivAt.const_smul p₀⁻¹ h2
    refine h3.congr_deriv ?_
    change p₀⁻¹ • WithLp.toLp 2 ((-1 : ℝ) • ((Aᵀ * NormedSpace.exp ((b - t) • Aᵀ)) *ᵥ η)) =
      p'_norm t
    simp only [p'_norm, neg_one_smul]
    ext i
    simp
  have hp_cont : ContinuousOn p_norm (Set.Icc a b) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt).continuousOn
  have hp'_cont : Continuous p'_norm := by
    have h_exp : Continuous fun t : ℝ ↦ NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η := by
      refine continuous_pi fun i ↦ ?_
      change Continuous fun t : ℝ ↦ ∑ j : n, NormedSpace.exp ((b - t) • Aᵀ) i j * η j
      open scoped Matrix.Norms.Operator in
      have hM : Continuous fun t : ℝ ↦ NormedSpace.exp ((b - t) • Aᵀ) :=
        NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact (((continuous_apply j).comp
        (continuous_apply i : Continuous fun X : Matrix n n ℝ ↦ X i)).comp hM).mul continuous_const
    have hAexp : Continuous fun t : ℝ ↦ (Aᵀ * NormedSpace.exp ((b - t) • Aᵀ)) *ᵥ η := by
      simp_rw [← Matrix.mulVec_mulVec]
      exact Aᵀ.mulVecLin.toContinuousLinearMap.continuous.comp h_exp
    exact (((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      hAexp).const_smul p₀⁻¹).neg
  have hp'_int : IntervalIntegrable p'_norm volume a b := hp'_cont.intervalIntegrable a b
  have hmin_norm : ∀ t ∈ Set.Ioo a b, ∀ q ∈ liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax,
      pontryaginHamiltonian f_rel L_rel t (x_star t) (p_norm t) (u_star t, σ_star t) ≤
        pontryaginHamiltonian f_rel L_rel t (x_star t) (p_norm t) q := by
    intro t ht q hq
    have hq_min := hmin t ht hq
    dsimp only at hq_min
    have hrew (v : EuclideanSpace ℝ m × ℝ) :
        pontryaginHamiltonian f_rel L_rel t (x_star t) (p_norm t) v =
          p₀⁻¹ * (inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η))) v.1 +
              p₀ * v.2) +
            inner ℝ (p_norm t) (WithLp.toLp 2 (A *ᵥ (x_star t).ofLp) + g t) := by
      rw [pontryaginHamiltonian_apply]
      dsimp only [f_rel, L_rel]
      have hsplit : WithLp.toLp 2 (A *ᵥ (x_star t).ofLp + B *ᵥ v.1.ofLp) + g t =
          (WithLp.toLp 2 (A *ᵥ (x_star t).ofLp) + g t) + WithLp.toLp 2 (B *ᵥ v.1.ofLp) := by
        ext i; simp; ring
      rw [hsplit, inner_add_right]
      have hB_inner : inner ℝ (p_norm t) (WithLp.toLp 2 (B *ᵥ v.1.ofLp)) =
          p₀⁻¹ * inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η))) v.1 := by
        dsimp only [p_norm]
        rw [real_inner_smul_left, inner_withLp_mulVec]
      rw [hB_inner]
      have hp₀_mul : p₀⁻¹ * (p₀ * v.2) = v.2 := inv_mul_cancel_left₀ hp₀.ne' v.2
      rw [mul_add, hp₀_mul]
      ring
    rw [hrew (u_star t, σ_star t), hrew q]
    have hmul := mul_le_mul_of_nonneg_left hq_min (inv_nonneg.mpr hp₀.le)
    linarith
  have hadj_norm : ∀ t ∈ Set.Ioo a b, ∀ (y : EuclideanSpace ℝ n),
      ∀ q ∈ liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax,
      -inner ℝ (p'_norm t) (y - x_star t) ≤
        pontryaginHamiltonian f_rel L_rel t y (p_norm t) q -
          pontryaginHamiltonian f_rel L_rel t (x_star t) (p_norm t) q := by
    intro t _ y q _
    simp only [pontryaginHamiltonian_apply, f_rel, L_rel]
    have hdiff : (WithLp.toLp 2 (A *ᵥ y.ofLp + B *ᵥ q.1.ofLp) + g t) -
        (WithLp.toLp 2 (A *ᵥ (x_star t).ofLp + B *ᵥ q.1.ofLp) + g t) =
        WithLp.toLp 2 (A *ᵥ (y.ofLp - (x_star t).ofLp)) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, mulVec_sub, Pi.sub_apply, Pi.add_apply]
      ring
    rw [add_sub_add_left_eq_sub, ← inner_sub_right, hdiff]
    have hlhs : -inner ℝ (p'_norm t) (y - x_star t) =
        inner ℝ (p_norm t) (WithLp.toLp 2 (A *ᵥ (y.ofLp - (x_star t).ofLp))) := by
      dsimp only [p'_norm, p_norm]
      rw [inner_neg_left, neg_neg, real_inner_smul_left, real_inner_smul_left]
      congr 1
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact hlhs.le
  have hopt_rel : ∀ (x : ℝ → EuclideanSpace ℝ n) (q : ℝ → EuclideanSpace ℝ m × ℝ),
      IsPiecewiseAdmissibleProcess f_rel L_rel (liftedThrustCone (EuclideanSpace ℝ m) ρMin ρMax)
        a b x₀ x q →
      x b = x_ref →
      bolzaCost L_rel Φ a b x_star (fun t ↦ (u_star t, σ_star t)) ≤
        bolzaCost L_rel Φ a b x q := fun x q hadm hterm ↦
    bolzaCost_le_of_pontryagin_fixed_endpoint hab hadm_star hterm_star (F_p := ∅)
      hp_cont hp'_int (fun t _ ↦ hp_deriv t) hmin_norm hadj_norm hadm hterm
  obtain ⟨u_feas, hadm_feas, hcost_eq, hbolza_opt⟩ :=
    losslessConvexification_bolza_equivalence hctrl g Φ {x_ref} hab hadm_star p₀ hη hmin
      fun x q hadm hx ↦ hopt_rel x q hadm (by simpa using hx)
  refine ⟨u_feas, hadm_feas, ?_, fun x u hadm hx ↦ ?_⟩
  · have hΦ : bolzaCost (fun _ _ (v : EuclideanSpace ℝ m) ↦ ‖v‖) Φ a b x_star u_feas =
        (∫ t in a..b, ‖u_feas t‖) + Φ (x_star b) := bolzaCost_apply _ _ _ _ _ _
    have hΦ' : bolzaCost L_rel Φ a b x_star (fun t ↦ (u_star t, σ_star t)) =
        (∫ t in a..b, σ_star t) + Φ (x_star b) := bolzaCost_apply _ _ _ _ _ _
    linarith [hcost_eq, hΦ, hΦ']
  · have hbol := hbolza_opt x u hadm (by simpa using hx)
    refine ⟨?_, hbol⟩
    simp only [bolzaCost_apply, hx, hterm_star] at hbol
    linarith

end LosslessConvexificationLTI

/-! ### 4. Double-integrator PDG positive witness and `η = 0` sharpness counterexample -/

section Witnesses

private noncomputable def pdgXStar (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then
      if t ≤ 1 / 2 then t ^ 2 / 2
      else if t ≤ 1 then t / 2 - 1 / 8
      else if t ≤ 3 / 2 then 3 / 8 + (t - 1) / 2 - (t - 1) ^ 2
      else 3 / 8 - (t - 3 / 2) / 2 - 3 / 2 * (t - 3 / 2) ^ 2
    else
      if t ≤ 1 / 2 then t
      else if t ≤ 1 then 1 / 2
      else if t ≤ 3 / 2 then 5 / 2 - 2 * t
      else 4 - 3 * t

private noncomputable def pdgUStar (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦
    if t < 1 / 2 then 2
    else if t < 1 then 1
    else if t = 1 then 0
    else if t ≤ 3 / 2 then -1
    else -2

private noncomputable def pdgSigmaStar (t : ℝ) : ℝ :=
  if t < 1 / 2 then 2
  else if t ≤ 3 / 2 then 1
  else 2

private lemma continuousOn_pdgXStar : ContinuousOn pdgXStar (Set.Icc 0 2) := by
  refine ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ ?_)).continuousOn
  fin_cases i
  · change Continuous fun t : ℝ ↦
      if t ≤ 1 / 2 then t ^ 2 / 2
      else if t ≤ 1 then t / 2 - 1 / 8
      else if t ≤ 3 / 2 then 3 / 8 + (t - 1) / 2 - (t - 1) ^ 2
      else 3 / 8 - (t - 3 / 2) / 2 - 3 / 2 * (t - 3 / 2) ^ 2
    refine Continuous.if_le ?_ (Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_id
      continuous_const fun t ht ↦ by rw [ht]; norm_num) continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num) continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num
    all_goals fun_prop
  · change Continuous fun t : ℝ ↦
      if t ≤ 1 / 2 then t
      else if t ≤ 1 then 1 / 2
      else if t ≤ 3 / 2 then 5 / 2 - 2 * t
      else 4 - 3 * t
    refine Continuous.if_le ?_ (Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_id
      continuous_const fun t ht ↦ by rw [ht]; norm_num) continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num) continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num
    all_goals fun_prop

private lemma pdg_switching_eq (t : ℝ) :
    singleInputFinTwoᵀ *ᵥ
        (NormedSpace.exp ((2 - t) • shiftMatrixFinTwoᵀ) *ᵥ ![(-2 : ℝ), 2]) =
      ![2 * (t - 1)] := by
  have hsq : shiftMatrixFinTwoᵀ ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, shiftMatrixFinTwo_apply]
  have hexp : NormedSpace.exp ((2 - t) • shiftMatrixFinTwoᵀ) =
      1 + (2 - t) • shiftMatrixFinTwoᵀ := by
    have hvan : ∀ i : ℕ, i ∉ Finset.range 2 →
        (Nat.factorial i : ℝ)⁻¹ • ((2 - t) • shiftMatrixFinTwoᵀ) ^ i = 0 := by
      intro i hi
      have hge : 2 ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
      rw [smul_pow, ← Nat.sub_add_cancel hge, pow_add shiftMatrixFinTwoᵀ, hsq, mul_zero,
        smul_zero, smul_zero]
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2) fun i hi ↦ by
      simpa [NormedSpace.expSeries_apply_eq] using hvan i hi]
    simp [Finset.sum_range_succ]
  rw [hexp]
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, shiftMatrixFinTwo_apply,
    singleInputFinTwo_apply]
  ring

private lemma pdgXStar_p1 {s : ℝ} (hs : s ≤ 1 / 2) :
    (pdgXStar s).ofLp 0 = s ^ 2 / 2 ∧ (pdgXStar s).ofLp 1 = s := by
  dsimp only [pdgXStar]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  exact ⟨ite_eq_left hs, ite_eq_left hs⟩

private lemma pdgXStar_p2 {s : ℝ} (h1 : 1 / 2 < s) (h2 : s ≤ 1) :
    (pdgXStar s).ofLp 0 = s / 2 - 1 / 8 ∧ (pdgXStar s).ofLp 1 = 1 / 2 := by
  dsimp only [pdgXStar]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h1), ite_eq_left h2, ite_eq_left h2]
  exact ⟨rfl, rfl⟩

private lemma pdgXStar_p3 {s : ℝ} (h1 : 1 < s) (h2 : s ≤ 3 / 2) :
    (pdgXStar s).ofLp 0 = 3 / 8 + (s - 1) / 2 - (s - 1) ^ 2 ∧
      (pdgXStar s).ofLp 1 = 5 / 2 - 2 * s := by
  have hn1 : ¬ s ≤ 1 / 2 := by linarith
  have hn2 : ¬ s ≤ 1 := not_le.mpr h1
  dsimp only [pdgXStar]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left h2, ite_eq_right hn1, ite_eq_right hn2,
    ite_eq_left h2]
  exact ⟨rfl, rfl⟩

private lemma pdgXStar_p4 {s : ℝ} (h : 3 / 2 < s) :
    (pdgXStar s).ofLp 0 = 3 / 8 - (s - 3 / 2) / 2 - 3 / 2 * (s - 3 / 2) ^ 2 ∧
      (pdgXStar s).ofLp 1 = 4 - 3 * s := by
  have hn1 : ¬ s ≤ 1 / 2 := by linarith
  have hn2 : ¬ s ≤ 1 := by linarith
  have hn3 : ¬ s ≤ 3 / 2 := not_le.mpr h
  dsimp only [pdgXStar]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn1, ite_eq_right hn2,
    ite_eq_right hn3]
  exact ⟨rfl, rfl⟩

private lemma pdgUStar_p1 {s : ℝ} (hs : s < 1 / 2) : (pdgUStar s).ofLp 0 = 2 := by
  dsimp only [pdgUStar]; exact ite_eq_left hs

private lemma pdgUStar_p2 {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s < 1) : (pdgUStar s).ofLp 0 = 1 := by
  dsimp only [pdgUStar]; rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h2]

private lemma pdgUStar_p3 {s : ℝ} (h1 : 1 < s) (h2 : s ≤ 3 / 2) : (pdgUStar s).ofLp 0 = -1 := by
  dsimp only [pdgUStar]
  rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne',
    ite_eq_left h2]

private lemma pdgUStar_p4 {s : ℝ} (h : 3 / 2 < s) : (pdgUStar s).ofLp 0 = -2 := by
  dsimp only [pdgUStar]
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (not_le.mpr h)]

private lemma pdg_hasDerivAt_comp {t : ℝ} {U : Set ℝ} (hU : IsOpen U) (htU : t ∈ U)
    {f₀ f₁ : ℝ → ℝ} {d₀ d₁ : ℝ}
    (hf₀ : ∀ s ∈ U, (pdgXStar s).ofLp 0 = f₀ s)
    (hf₁ : ∀ s ∈ U, (pdgXStar s).ofLp 1 = f₁ s)
    (hd₀ : HasDerivAt f₀ d₀ t) (hd₁ : HasDerivAt f₁ d₁ t)
    (hm₀ : d₀ = (pdgXStar t).ofLp 1)
    (hm₁ : d₁ = (pdgUStar t).ofLp 0 - 1) :
    HasDerivAt pdgXStar
      (WithLp.toLp 2 (shiftMatrixFinTwo *ᵥ (pdgXStar t).ofLp +
          singleInputFinTwo *ᵥ (pdgUStar t).ofLp) + WithLp.toLp 2 ![0, -1]) t := by
  have hev₀ : (fun s ↦ (pdgXStar s).ofLp 0) =ᶠ[nhds t] f₀ :=
    Filter.eventually_of_mem (hU.mem_nhds htU) hf₀
  have hev₁ : (fun s ↦ (pdgXStar s).ofLp 1) =ᶠ[nhds t] f₁ :=
    Filter.eventually_of_mem (hU.mem_nhds htU) hf₁
  have hpi : ∀ i : Fin 2, HasDerivAt (fun s ↦ (pdgXStar s).ofLp i)
      ((WithLp.toLp 2 (shiftMatrixFinTwo *ᵥ (pdgXStar t).ofLp +
        singleInputFinTwo *ᵥ (pdgUStar t).ofLp) + WithLp.toLp 2 ![0, -1]).ofLp i) t := by
    intro i
    fin_cases i
    · refine (hd₀.congr_of_eventuallyEq hev₀).congr_deriv ?_
      rw [hm₀]
      simp [Matrix.mulVec, dotProduct, shiftMatrixFinTwo_apply, singleInputFinTwo_apply]
    · refine (hd₁.congr_of_eventuallyEq hev₁).congr_deriv ?_
      rw [hm₁]
      simp [Matrix.mulVec, dotProduct, shiftMatrixFinTwo_apply, singleInputFinTwo_apply]
      ring
  have hfun : HasDerivAt (fun s ↦ (pdgXStar s).ofLp)
      ((WithLp.toLp 2 (shiftMatrixFinTwo *ᵥ (pdgXStar t).ofLp +
        singleInputFinTwo *ᵥ (pdgUStar t).ofLp) + WithLp.toLp 2 ![0, -1]).ofLp) t :=
    hasDerivAt_pi.mpr hpi
  have hmap :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toContinuousLinearMap).hasFDerivAt
      (x := (pdgXStar t).ofLp)
  exact hmap.comp_hasDerivAt t hfun

private lemma pdg_hasDerivAt (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2 \ ({1 / 2, 1, 3 / 2} : Set ℝ)) :
    HasDerivAt pdgXStar
      (WithLp.toLp 2 (shiftMatrixFinTwo *ᵥ (pdgXStar t).ofLp +
          singleInputFinTwo *ᵥ (pdgUStar t).ofLp) +
        WithLp.toLp 2 ![0, -1]) t := by
  have ht1 : t ≠ 1 / 2 := fun h ↦ ht.2 (by simp [h])
  have ht2 : t ≠ 1 := fun h ↦ ht.2 (by simp [h])
  have ht3 : t ≠ 3 / 2 := fun h ↦ ht.2 (by simp [h])
  rcases lt_or_gt_of_ne ht1 with h1 | h1
  · refine pdg_hasDerivAt_comp isOpen_Iio h1
      (fun s hs ↦ (pdgXStar_p1 (Set.mem_Iio.mp hs).le).1)
      (fun s hs ↦ (pdgXStar_p1 (Set.mem_Iio.mp hs).le).2)
      (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp))
      (hasDerivAt_id t) (pdgXStar_p1 h1.le).2.symm (by rw [pdgUStar_p1 h1]; norm_num)
  · rcases lt_or_gt_of_ne ht2 with h2 | h2
    · refine pdg_hasDerivAt_comp isOpen_Ioo ⟨h1, h2⟩
        (fun s hs ↦ (pdgXStar_p2 hs.1 hs.2.le).1)
        (fun s hs ↦ (pdgXStar_p2 hs.1 hs.2.le).2)
        (((hasDerivAt_id t).div_const 2).sub_const (1 / 8 : ℝ))
        (hasDerivAt_const t (1 / 2 : ℝ))
        (pdgXStar_p2 h1 h2.le).2.symm (by rw [pdgUStar_p2 h1.le h2]; norm_num)
    · rcases lt_or_gt_of_ne ht3 with h3 | h3
      · have hd0 : HasDerivAt (fun s : ℝ ↦ 3 / 8 + (s - 1) / 2 - (s - 1) ^ 2)
            (5 / 2 - 2 * t) t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
          have hlin : HasDerivAt (fun s : ℝ ↦ 3 / 8 + (s - 1) / 2) (1 / 2) t :=
            ((hasDerivAt_const t (3 / 8 : ℝ)).add (hsub.div_const 2)).congr_deriv (by simp)
          have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
            simpa [Function.comp_def] using (hasDerivAt_pow 2 (t - 1)).scomp t hsub
          exact (hlin.sub hsq).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun s : ℝ ↦ 5 / 2 - 2 * s) (-2) t := by
          have h := (hasDerivAt_const t (5 / 2 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
          exact h.congr_deriv (by simp)
        refine pdg_hasDerivAt_comp isOpen_Ioo ⟨h2, h3⟩
          (fun s hs ↦ (pdgXStar_p3 hs.1 hs.2.le).1)
          (fun s hs ↦ (pdgXStar_p3 hs.1 hs.2.le).2)
          hd0 hd1 (pdgXStar_p3 h2 h3.le).2.symm (by rw [pdgUStar_p3 h2 h3.le]; norm_num)
      · have hd0 : HasDerivAt (fun s : ℝ ↦ 3 / 8 - (s - 3 / 2) / 2 - 3 / 2 * (s - 3 / 2) ^ 2)
            (4 - 3 * t) t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ s - 3 / 2) 1 t := (hasDerivAt_id t).sub_const (3 / 2)
          have hlin : HasDerivAt (fun s : ℝ ↦ 3 / 8 - (s - 3 / 2) / 2) (-(1 / 2)) t :=
            ((hasDerivAt_const t (3 / 8 : ℝ)).sub (hsub.div_const 2)).congr_deriv (by ring)
          have hsq : HasDerivAt (fun s : ℝ ↦ 3 / 2 * (s - 3 / 2) ^ 2)
              (3 / 2 * (2 * (t - 3 / 2))) t := by
            have h := (hasDerivAt_pow 2 (t - 3 / 2)).scomp t hsub
            simpa [Function.comp_def] using h.const_mul (3 / 2 : ℝ)
          exact (hlin.sub hsq).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun s : ℝ ↦ 4 - 3 * s) (-3) t := by
          have h := (hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_id t).const_mul 3)
          exact h.congr_deriv (by simp)
        refine pdg_hasDerivAt_comp isOpen_Ioi h3
          (fun s hs ↦ (pdgXStar_p4 (Set.mem_Ioi.mp hs)).1)
          (fun s hs ↦ (pdgXStar_p4 (Set.mem_Ioi.mp hs)).2)
          hd0 hd1 (pdgXStar_p4 h3).2.symm (by rw [pdgUStar_p4 h3]; norm_num)

private lemma intervalIntegrable_piecewise_const_0_2 {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {c₁ c₂ c₃ c₄ : E}
    (h1 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), f t = c₁)
    (h2 : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, f t = c₂)
    (h3 : ∀ t ∈ Set.Ioo (1 : ℝ) (3 / 2), f t = c₃)
    (h4 : ∀ t ∈ Set.Ioo (3 / 2 : ℝ) 2, f t = c₄) :
    IntervalIntegrable f volume 0 2 := by
  have hint (a b : ℝ) (hab : a ≤ b) (c : E) (hc : ∀ t ∈ Set.Ioo a b, f t = c) :
      IntervalIntegrable f volume a b := by
    refine (intervalIntegrable_const (c := c)).congr_ae ?_
    rw [Set.uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hne : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff]
    filter_upwards [hne] with t ht hIoc
    exact (hc t ⟨hIoc.1, hIoc.2.lt_of_ne ht⟩).symm
  exact (((hint 0 (1 / 2) (by norm_num) c₁ h1).trans
      (hint (1 / 2) 1 (by norm_num) c₂ h2)).trans
      (hint 1 (3 / 2) (by norm_num) c₃ h3)).trans
      (hint (3 / 2) 2 (by norm_num) c₄ h4)

private lemma pdg_integral_sigma :
    IntervalIntegrable pdgSigmaStar volume 0 2 ∧ (∫ t in (0 : ℝ)..2, pdgSigmaStar t) = 3 := by
  have hint_sub (a b : ℝ) (hab : a ≤ b) (c : ℝ) (hc : ∀ t ∈ Set.Ioo a b, pdgSigmaStar t = c) :
      IntervalIntegrable pdgSigmaStar volume a b ∧ (∫ t in a..b, pdgSigmaStar t) = (b - a) * c := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → c = pdgSigmaStar t := by
      rw [Set.uIoc_of_le hab]
      have hne : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff]
      filter_upwards [hne] with t ht hIoc
      exact (hc t ⟨hIoc.1, hIoc.2.lt_of_ne ht⟩).symm
    refine ⟨(intervalIntegrable_const (c := c)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr hae), ?_⟩
    rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  have p1 := hint_sub 0 (1 / 2) (by norm_num) 2 fun t ht ↦ by
    dsimp only [pdgSigmaStar]; exact ite_eq_left ht.2
  have p2 := hint_sub (1 / 2) (3 / 2) (by norm_num) 1 fun t ht ↦ by
    dsimp only [pdgSigmaStar]; rw [ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2.le]
  have p3 := hint_sub (3 / 2) 2 (by norm_num) 2 fun t ht ↦ by
    dsimp only [pdgSigmaStar]
    rw [ite_eq_right (by linarith [ht.1]), ite_eq_right (not_le.mpr ht.1)]
  refine ⟨(p1.1.trans p2.1).trans p3.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (p1.1.trans p2.1) p3.1,
    ← intervalIntegral.integral_add_adjacent_intervals p1.1 p2.1, p1.2, p2.2, p3.2]
  norm_num

/-- **Double-integrator powered-descent positive witness**: on `[0, 2]` with `(shiftMatrixFinTwo,
singleInputFinTwo)` and downward gravity `![0, -1]`, there exist a relaxed `liftedThrustCone`-
admissible process `(x_star, (u_star, σ_star))` satisfying Pontryagin minimization for `p₀ = 1`
and `η = ![-2, 2]` with interior slack `‖u_star 1‖ < σ_star 1` at `t = 1`, and an exact
`thrustAnnulus`-feasible control `u_feas` with identical trajectory `x_star` achieving minimum fuel
cost `3` among all `thrustAnnulus`-admissible controls steering `0` to `!₂[-1/4, -2]`. -/
theorem pdgDoubleIntegrator_lossless_witness :
    let A := shiftMatrixFinTwo
    let B := singleInputFinTwo
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, -1]
    let x_ref : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 4 : ℝ), -2]
    Matrix.IsControllable A B ∧
      ∃ (x_star : ℝ → EuclideanSpace ℝ (Fin 2)) (u_star : ℝ → EuclideanSpace ℝ (Fin 1))
        (σ_star : ℝ → ℝ) (u_feas : ℝ → EuclideanSpace ℝ (Fin 1)),
        x_star 2 = x_ref ∧
        ‖u_star 1‖ < σ_star 1 ∧
        IsPiecewiseAdmissibleProcess
          (fun t x q ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
          (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 1)) 1 2) 0 2 0 x_star
          (fun t ↦ (u_star t, σ_star t)) ∧
        IsPiecewiseAdmissibleProcess
          (fun t x u ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + g t)
          (fun _ _ u ↦ ‖u‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 1)) 1 2) 0 2 0 x_star
          u_feas ∧
        (∫ t in (0 : ℝ)..2, ‖u_feas t‖) = 3 ∧
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 1)),
          IsPiecewiseAdmissibleProcess
            (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.ofLp) + g t)
            (fun _ _ v ↦ ‖v‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 1)) 1 2) 0 2 0 x u →
          x 2 = x_ref →
          (3 : ℝ) ≤ ∫ t in (0 : ℝ)..2, ‖u t‖ := by
  intro A B g x_ref
  have hnorm_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v.ofLp 0| := fun v ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hx0 : pdgXStar 0 = 0 := by
    ext i
    fin_cases i <;> simp [pdgXStar]
  have hx2 : pdgXStar 2 = x_ref := by
    ext i
    fin_cases i <;> simp [pdgXStar, x_ref] <;> norm_num
  have hslack : ‖pdgUStar 1‖ < pdgSigmaStar 1 := by
    rw [hnorm_fin1]
    simp only [pdgUStar, pdgSigmaStar, WithLp.ofLp_toLp]
    norm_num
  have hmem_cone : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      (pdgUStar t, pdgSigmaStar t) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 1)) 1 2 := by
    intro t _
    rw [mem_liftedThrustCone_iff, hnorm_fin1]
    simp only [pdgUStar, pdgSigmaStar, WithLp.ofLp_toLp]
    split_ifs <;> norm_num
  have hA_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (A *ᵥ (pdgXStar t).ofLp) + g t) volume 0 2 := by
    let toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let ofLpCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    exact (ContinuousOn.add
      (toLpCLM.continuous.comp_continuousOn
        (A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
          (ofLpCLM.continuous.comp_continuousOn continuousOn_pdgXStar)))
      continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hB_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (B *ᵥ (pdgUStar t).ofLp)) volume 0 2 := by
    refine intervalIntegrable_piecewise_const_0_2
      (c₁ := WithLp.toLp 2 (B *ᵥ ![2]))
      (c₂ := WithLp.toLp 2 (B *ᵥ ![1]))
      (c₃ := WithLp.toLp 2 (B *ᵥ ![-1]))
      (c₄ := WithLp.toLp 2 (B *ᵥ ![-2])) ?_ ?_ ?_ ?_
    · intro t ht; congr 2; ext i; fin_cases i; dsimp
      exact pdgUStar_p1 ht.2
    · intro t ht; congr 2; ext i; fin_cases i; dsimp
      exact pdgUStar_p2 ht.1.le ht.2
    · intro t ht; congr 2; ext i; fin_cases i; dsimp
      exact pdgUStar_p3 ht.1 ht.2.le
    · intro t ht; congr 2; ext i; fin_cases i; dsimp
      exact pdgUStar_p4 ht.1
  have hf_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (A *ᵥ (pdgXStar t).ofLp + B *ᵥ (pdgUStar t).ofLp) + g t)
      volume 0 2 := by
    refine (hA_int.add hB_int).congr fun t _ ↦ ?_
    ext i
    simp only [PiLp.add_apply, Pi.add_apply]
    ring
  have hdx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 2 \ ({1 / 2, 1, 3 / 2} : Finset ℝ),
      HasDerivAt pdgXStar
        (WithLp.toLp 2 (A *ᵥ (pdgXStar t).ofLp + B *ᵥ (pdgUStar t, pdgSigmaStar t).1.ofLp) + g t)
        t := fun t ht ↦ pdg_hasDerivAt t (by simpa using ht)
  have hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ (Fin 1) × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 1)) 1 2) 0 2 0 pdgXStar
      (fun t ↦ (pdgUStar t, pdgSigmaStar t)) :=
    isPiecewiseAdmissibleProcess_iff.mpr
      ⟨hx0, continuousOn_pdgXStar, hmem_cone, hf_int, pdg_integral_sigma.1, {1 / 2, 1, 3 / 2},
        hdx_deriv⟩
  let η : Fin 2 → ℝ := ![(-2 : ℝ), 2]
  have hη : η ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [η] at h
  have hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 2,
      IsMinOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((2 - t) • Aᵀ) *ᵥ η))) q.1 +
            (1 : ℝ) * q.2)
        (liftedThrustCone (EuclideanSpace ℝ (Fin 1)) 1 2) (pdgUStar t, pdgSigmaStar t) := by
    intro t _ q hq
    rw [mem_liftedThrustCone_iff, hnorm_fin1] at hq
    have hq_abs : -(q.2) ≤ q.1.ofLp 0 ∧ q.1.ofLp 0 ≤ q.2 := abs_le.mp hq.1
    change inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((2 - t) • Aᵀ) *ᵥ η))) (pdgUStar t) +
        (1 : ℝ) * pdgSigmaStar t ≤
      inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((2 - t) • Aᵀ) *ᵥ η))) q.1 +
        (1 : ℝ) * q.2
    have hw (v : EuclideanSpace ℝ (Fin 1)) :
        inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((2 - t) • Aᵀ) *ᵥ η))) v =
          2 * (t - 1) * v.ofLp 0 := by
      rw [pdg_switching_eq t]
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, mul_comm]
    rw [hw (pdgUStar t), hw q.1, one_mul, one_mul]
    by_cases h1 : t < 1 / 2
    · rw [pdgUStar_p1 h1]
      have hsig : pdgSigmaStar t = 2 := by dsimp only [pdgSigmaStar]; exact ite_eq_left h1
      rw [hsig]
      have pA : (2 * t - 1) * (2 - q.2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have pB : 2 * (t - 1) * (q.2 - q.1.ofLp 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    · by_cases h2 : t < 1
      · rw [pdgUStar_p2 (not_lt.mp h1) h2]
        have hsig : pdgSigmaStar t = 1 := by
          dsimp only [pdgSigmaStar]; rw [ite_eq_right h1, ite_eq_left (by linarith)]
        rw [hsig]
        have pA : (2 * t - 1) * (q.2 - 1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        have pB : 2 * (t - 1) * (q.2 - q.1.ofLp 0) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      · by_cases h3 : t = 1
        · subst h3
          have hu0 : (pdgUStar 1).ofLp 0 = 0 := by dsimp only [pdgUStar]; norm_num
          have hsig : pdgSigmaStar 1 = 1 := by dsimp only [pdgSigmaStar]; norm_num
          rw [hu0, hsig]
          linarith [hq.2.1]
        · have hgt1 : 1 < t := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
          by_cases h4 : t ≤ 3 / 2
          · rw [pdgUStar_p3 hgt1 h4]
            have hsig : pdgSigmaStar t = 1 := by
              dsimp only [pdgSigmaStar]; rw [ite_eq_right h1, ite_eq_left h4]
            rw [hsig]
            have pA : (3 - 2 * t) * (q.2 - 1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
            have pB : 2 * (t - 1) * (q.1.ofLp 0 + q.2) ≥ 0 :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          · have hgt32 : 3 / 2 < t := not_le.mp h4
            rw [pdgUStar_p4 hgt32]
            have hsig : pdgSigmaStar t = 2 := by
              dsimp only [pdgSigmaStar]; rw [ite_eq_right h1, ite_eq_right h4]
            rw [hsig]
            have pA : (3 - 2 * t) * (2 - q.2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            have pB : 2 * (t - 1) * (q.1.ofLp 0 + q.2) ≥ 0 :=
              mul_nonneg (by linarith) (by linarith)
            linarith
  obtain ⟨u_feas, hadm_feas, hint_eq, hopt⟩ :=
    losslessConvexification_pontryagin_optimal_of_pos isControllable_shiftMatrixFinTwo g
      (fun _ ↦ (0 : ℝ)) (by norm_num) hadm_star hx2 zero_lt_one hη hmin
  have hfuel3 : (∫ t in (0 : ℝ)..2, ‖u_feas t‖) = 3 :=
    hint_eq.trans pdg_integral_sigma.2
  refine ⟨isControllable_shiftMatrixFinTwo, pdgXStar, pdgUStar, pdgSigmaStar, u_feas,
    hx2, hslack, hadm_star, hadm_feas, hfuel3, fun x u hadm hx ↦ ?_⟩
  have hle := (hopt x u hadm hx).1
  linarith

/-- **Sharpness counterexample for `η ≠ 0`**: for the controllable double integrator
`(shiftMatrixFinTwo, singleInputFinTwo)` on `[0, 1]` with `g = 0`, `ρMin = 1`, `ρMax = 2`,
`p₀ = 1 > 0`, and `η = 0`, the switching-zero set is the entire infinite interval `[0, 1]`, and the
constant relaxed process `(x ≡ 0, u ≡ 0, σ ≡ 1)` minimizes the Pontryagin Hamiltonian everywhere on
`[0, 1]` yet fails boundary saturation and `thrustAnnulus` feasibility at every point. -/
theorem adjoint_zero_sharpness_witness :
    let A := shiftMatrixFinTwo
    let B := singleInputFinTwo
    let η : Fin 2 → ℝ := 0
    Matrix.IsControllable A B ∧
      ({t ∈ Set.Icc (0 : ℝ) 1 | Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ η) = 0}).Infinite ∧
      IsPiecewiseAdmissibleProcess
        (fun (_ : ℝ) x (q : EuclideanSpace ℝ (Fin 1) × ℝ) ↦
          WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp))
        (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 1)) 1 2) 0 1 0
        (fun _ ↦ 0) (fun _ ↦ ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
            inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ η))) q.1 +
              (1 : ℝ) * q.2)
          (liftedThrustCone (EuclideanSpace ℝ (Fin 1)) 1 2)
          ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < (1 : ℝ) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) ∉ thrustAnnulus (EuclideanSpace ℝ (Fin 1)) 1 2 := by
  refine ⟨isControllable_shiftMatrixFinTwo, ?_, ?_, ?_, ?_⟩
  · have heq : {t ∈ Set.Icc (0 : ℝ) 1 |
        singleInputFinTwoᵀ *ᵥ
          (NormedSpace.exp ((1 - t) • shiftMatrixFinTwoᵀ) *ᵥ (0 : Fin 2 → ℝ)) = 0} =
        Set.Icc (0 : ℝ) 1 := by
      ext t
      simp
    rw [heq]
    exact Set.Icc_infinite zero_lt_one
  · refine isPiecewiseAdmissibleProcess_iff.mpr ⟨rfl, continuousOn_const, fun _ _ ↦ ?_,
      ?_, intervalIntegrable_const, ∅, fun t _ ↦ ?_⟩
    · simp
    · simp
    · simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  · intro t _ q hq
    simp only [mulVec_zero, show (WithLp.toLp 2 (0 : Fin 1 → ℝ)) = 0 from rfl,
      inner_zero_left, zero_add, one_mul]
    exact (mem_liftedThrustCone_iff.mp hq).2.1
  · intro t _
    simp [norm_zero]

end Witnesses

end Dynamics
