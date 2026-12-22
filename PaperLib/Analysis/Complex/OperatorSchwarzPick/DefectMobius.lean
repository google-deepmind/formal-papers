module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Defect Operators and the Potapov–Halmos Möbius Transform

This module develops the Hilbert-space defect operator calculus, the Potapov–Halmos Möbius
transformation on the closed operator unit ball, and the finite-horizon Toeplitz contraction
bound for operator-valued Schur functions on the open unit disk `Metric.ball (0 : ℂ) 1`.

## Main declarations

- **Defect operators**: `ContinuousLinearMap.rightDefectOp`, `ContinuousLinearMap.codefectOp`,
  `ContinuousLinearMap.rightDefectOp_def`, `ContinuousLinearMap.codefectOp_def`,
  `ContinuousLinearMap.rightDefectOp_neg`, `ContinuousLinearMap.codefectOp_neg`,
  `ContinuousLinearMap.rightDefectOp_nonneg`, `ContinuousLinearMap.codefectOp_nonneg`,
  `ContinuousLinearMap.isSelfAdjoint_rightDefectOp`, `ContinuousLinearMap.isSelfAdjoint_codefectOp`,
  `ContinuousLinearMap.rightDefectOp_mul_self`, `ContinuousLinearMap.codefectOp_mul_self`,
  `ContinuousLinearMap.norm_rightDefectOp_le_one`, `ContinuousLinearMap.norm_codefectOp_le_one`,
  `ContinuousLinearMap.norm_rightDefectOp_eq`, `ContinuousLinearMap.norm_codefectOp_eq`,
  `ContinuousLinearMap.mul_rightDefectOp_eq_codefectOp_mul`,
  `ContinuousLinearMap.isUnit_one_sub_star_mul`, `ContinuousLinearMap.isUnit_one_sub_mul_star`,
  `ContinuousLinearMap.isUnit_rightDefectOp_of_norm_lt_one`,
  `ContinuousLinearMap.isUnit_codefectOp_of_norm_lt_one`.
- **Potapov–Halmos Möbius transform**: `ContinuousLinearMap.defectMobius`,
  `ContinuousLinearMap.defectMobius_def`, `ContinuousLinearMap.defectMobius_self`,
  `ContinuousLinearMap.defectMobius_zero_left`, `ContinuousLinearMap.defectMobius_zero_right`,
  `ContinuousLinearMap.one_sub_star_mul_defectMobius`,
  `ContinuousLinearMap.norm_defectMobius_le_one`, `ContinuousLinearMap.norm_defectMobius_lt_one`,
  `ContinuousLinearMap.defectMobius_neg_defectMobius`,
  `ContinuousLinearMap.differentiableOn_defectMobius_comp`.
- **Finite-horizon Toeplitz contraction**: `ContinuousLinearMap.isUnit_one_add_mul_star`,
  `ContinuousLinearMap.differentiableOn_defectQuot`,
  `ContinuousLinearMap.norm_taylorCoeff_defectQuot_le_one`.

## References

* Goutam Haldar, Kawsar Ali, Sujoy Majumder, Dilip Chandra Pramanik, *Bohr-type inequalities for
  certain integral transforms of operator-valued analytic functions on shifted disc*,
  arXiv:2610.05194 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Metric Filter Topology
open scoped InnerProductSpace ComplexOrder NNReal

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Defect operators -/

/-- The right defect operator `D_T = (1 - T^* T)^{1/2}` of a bounded linear operator `T` on a
complex Hilbert space, defined via the continuous functional calculus. -/
noncomputable def rightDefectOp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (1 - star T * T)

/-- The left defect operator `D_{T^*} = (1 - T T^*)^{1/2}` of a bounded linear operator `T` on a
complex Hilbert space, defined via the continuous functional calculus. -/
noncomputable def codefectOp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (1 - T * star T)

/-- Definitional unfolding lemma for the right defect operator `rightDefectOp T`. -/
@[grind =]
theorem rightDefectOp_def (T : H →L[ℂ] H) : rightDefectOp T = CFC.sqrt (1 - star T * T) := rfl

/-- Definitional unfolding lemma for the left defect operator `codefectOp T`. -/
@[grind =]
theorem codefectOp_def (T : H →L[ℂ] H) : codefectOp T = CFC.sqrt (1 - T * star T) := rfl

/-- Negating an operator leaves its right defect operator unchanged. -/
@[simp]
theorem rightDefectOp_neg (T : H →L[ℂ] H) : rightDefectOp (-T) = rightDefectOp T := by
  simp [rightDefectOp]

/-- Negating an operator leaves its left defect operator unchanged. -/
@[simp]
theorem codefectOp_neg (T : H →L[ℂ] H) : codefectOp (-T) = codefectOp T := by
  simp [codefectOp]

/-- The right defect operator `D_T` is positive semidefinite. -/
theorem rightDefectOp_nonneg (T : H →L[ℂ] H) : 0 ≤ rightDefectOp T :=
  CFC.sqrt_nonneg _

/-- The left defect operator `D_{T^*}` is positive semidefinite. -/
theorem codefectOp_nonneg (T : H →L[ℂ] H) : 0 ≤ codefectOp T :=
  CFC.sqrt_nonneg _

/-- The right defect operator `D_T` is self-adjoint. -/
theorem isSelfAdjoint_rightDefectOp (T : H →L[ℂ] H) : IsSelfAdjoint (rightDefectOp T) :=
  (rightDefectOp_nonneg T).isSelfAdjoint

/-- The left defect operator `D_{T^*}` is self-adjoint. -/
theorem isSelfAdjoint_codefectOp (T : H →L[ℂ] H) : IsSelfAdjoint (codefectOp T) :=
  (codefectOp_nonneg T).isSelfAdjoint

private theorem re_inner_one_sub_star_mul (T : H →L[ℂ] H) (x : H) :
    ⟪(1 - star T * T) x, x⟫_ℂ = ((‖x‖ ^ 2 - ‖T x‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪x - adjoint T (T x), x⟫_ℂ = _
  rw [inner_sub_left, adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  norm_cast

private theorem one_sub_star_mul_nonneg {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ 1 - star T * T := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro x
  have hle : ‖T x‖ ≤ ‖x‖ := (T.le_of_opNorm_le hT x).trans_eq (one_mul _)
  have hdiff : 0 ≤ ‖x‖ ^ 2 - ‖T x‖ ^ 2 := sub_nonneg.mpr (by gcongr)
  rw [re_inner_one_sub_star_mul, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, hdiff⟩

private theorem one_sub_mul_star_nonneg {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ 1 - T * star T := by
  have hstar : ‖star T‖ ≤ 1 := by simpa using hT
  simpa using one_sub_star_mul_nonneg hstar

/-- For any contraction `T`, `D_T^2 = 1 - T^* T`. -/
theorem rightDefectOp_mul_self {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    rightDefectOp T * rightDefectOp T = 1 - star T * T :=
  CFC.sqrt_mul_sqrt_self _ (one_sub_star_mul_nonneg hT)

/-- For any contraction `T`, `D_{T^*}^2 = 1 - T T^*`. -/
theorem codefectOp_mul_self {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    codefectOp T * codefectOp T = 1 - T * star T :=
  CFC.sqrt_mul_sqrt_self _ (one_sub_mul_star_nonneg hT)

/-- The right defect operator of a contraction has operator norm at most `1`. -/
theorem norm_rightDefectOp_le_one {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) : ‖rightDefectOp T‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖rightDefectOp T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : ‖rightDefectOp T x‖ ^ 2 = (⟪(rightDefectOp T * rightDefectOp T) x, x⟫_ℂ).re := by
      have hself :
          ((‖rightDefectOp T x‖ ^ 2 : ℝ) : ℂ) = ⟪rightDefectOp T x, rightDefectOp T x⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      have hsymm :
          ⟪rightDefectOp T x, rightDefectOp T x⟫_ℂ = ⟪(rightDefectOp T * rightDefectOp T) x, x⟫_ℂ :=
        ((isSelfAdjoint_rightDefectOp T).isSymmetric (rightDefectOp T x) x).symm
      rw [hsymm] at hself
      have hre := congrArg Complex.re hself
      rw [Complex.ofReal_re] at hre
      exact hre
    rw [h1, rightDefectOp_mul_self hT, re_inner_one_sub_star_mul, Complex.ofReal_re]
    exact sub_le_self _ (sq_nonneg _)
  simpa using (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

/-- The left defect operator of a contraction has operator norm at most `1`. -/
theorem norm_codefectOp_le_one {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) : ‖codefectOp T‖ ≤ 1 := by
  have hstar : ‖star T‖ ≤ 1 := by simpa using hT
  simpa [rightDefectOp, codefectOp] using norm_rightDefectOp_le_one hstar

/-- For any contraction `T`, `‖D_T‖ = √‖1 - T^* T‖`. -/
theorem norm_rightDefectOp_eq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    ‖rightDefectOp T‖ = √‖1 - star T * T‖ := by
  have hmul : ‖rightDefectOp T‖ * ‖rightDefectOp T‖ = ‖1 - star T * T‖ := by
    calc
      ‖rightDefectOp T‖ * ‖rightDefectOp T‖ = ‖star (rightDefectOp T) * rightDefectOp T‖ :=
        (CStarRing.norm_star_mul_self).symm
      _ = ‖rightDefectOp T * rightDefectOp T‖ := by rw [(isSelfAdjoint_rightDefectOp T).star_eq]
      _ = ‖1 - star T * T‖ := by rw [rightDefectOp_mul_self hT]
  rw [← hmul, Real.sqrt_mul_self (norm_nonneg _)]

/-- For any contraction `T`, `‖D_{T^*}‖ = √‖1 - T T^*‖`. -/
theorem norm_codefectOp_eq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    ‖codefectOp T‖ = √‖1 - T * star T‖ := by
  have hstar : ‖star T‖ ≤ 1 := by simpa using hT
  simpa [rightDefectOp, codefectOp] using norm_rightDefectOp_eq hstar

/-! ### Block operator intertwining for defect operators -/

private noncomputable def blockOp (A B C D : H →L[ℂ] H) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm :
      (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
    ((A ∘L ContinuousLinearMap.fst ℂ H H + B ∘L ContinuousLinearMap.snd ℂ H H).prod
      (C ∘L ContinuousLinearMap.fst ℂ H H + D ∘L ContinuousLinearMap.snd ℂ H H)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H :
      WithLp 2 (H × H) →L[ℂ] (H × H))

omit [CompleteSpace H] in
@[simp]
private theorem blockOp_apply (A B C D : H →L[ℂ] H) (x y : H) :
    blockOp A B C D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (A x + B y, C x + D y) :=
  rfl

omit [CompleteSpace H] in
private theorem blockOp_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : H →L[ℂ] H) :
    blockOp A₁ B₁ C₁ D₁ * blockOp A₂ B₂ C₂ D₂ =
      blockOp (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext p
  · obtain ⟨x, y⟩ := p
    simp [blockOp_apply, add_assoc, add_left_comm]

omit [CompleteSpace H] in
private theorem blockOp_diag_nonneg {A D : H →L[ℂ] H} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ blockOp A 0 0 D := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  rintro ⟨x, y⟩
  have hA' := (isPositive_iff_complex A).mp (nonneg_iff_isPositive.mp hA) x
  have hD' := (isPositive_iff_complex D).mp (nonneg_iff_isPositive.mp hD) y
  have hinner : ⟪blockOp A 0 0 D (WithLp.toLp 2 (x, y)), WithLp.toLp 2 (x, y)⟫_ℂ =
      ⟪A x, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
    simp [blockOp_apply, WithLp.prod_inner_apply]
  rw [hinner]
  refine ⟨?_, ?_⟩
  · simp only [map_add, Complex.ofReal_add, hA'.1, hD'.1]
  · simp only [map_add]
    exact add_nonneg hA'.2 hD'.2

/-- The defect intertwining relation `T D_T = D_{T^*} T` for any bounded operator `T`. -/
theorem mul_rightDefectOp_eq_codefectOp_mul (T : H →L[ℂ] H) :
    T * rightDefectOp T = codefectOp T * T := by
  by_cases hT : ‖T‖ ≤ 1
  · let J : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp 0 (star T) T 0
    let S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      blockOp (rightDefectOp T) 0 0 (codefectOp T)
    let M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      blockOp (1 - star T * T) 0 0 (1 - T * star T)
    have hM_nonneg : 0 ≤ M :=
      blockOp_diag_nonneg (one_sub_star_mul_nonneg hT) (one_sub_mul_star_nonneg hT)
    have hS_nonneg : 0 ≤ S :=
      blockOp_diag_nonneg (rightDefectOp_nonneg T) (codefectOp_nonneg T)
    have hSS : S * S = M := by
      simp only [S, M, blockOp_mul, mul_zero, add_zero, zero_mul, zero_add,
        rightDefectOp_mul_self hT, codefectOp_mul_self hT]
    have hS_eq : S = cfcₙ Real.sqrt M := by
      rw [← CFC.sqrt_eq_real_sqrt M hM_nonneg, CFC.sqrt_unique hSS hS_nonneg]
    have hcomm : Commute M J := by
      rw [commute_iff_eq]
      simp only [M, J, blockOp_mul, mul_zero, add_zero, zero_mul, zero_add]
      congr 1
      · noncomm_ring
      · noncomm_ring
    have hSJ : S * J = J * S := by
      rw [hS_eq]
      exact (hcomm.cfcₙ_real Real.sqrt).eq
    ext x
    have hx := congrArg (fun p : WithLp 2 (H × H) ↦ (WithLp.ofLp p).2)
      (DFunLike.congr_fun hSJ (WithLp.toLp 2 (x, 0)))
    simpa [S, J, blockOp_apply] using hx.symm
  · have h1 : ¬ (0 ≤ 1 - star T * T) := by
      intro hpos
      apply hT
      refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hx := ((isPositive_iff_complex _).mp (nonneg_iff_isPositive.mp hpos) x).2
      rw [re_inner_one_sub_star_mul, RCLike.re_to_complex, Complex.ofReal_re] at hx
      have hsq : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := sub_nonneg.mp hx
      simpa using (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2
    have h2 : ¬ (0 ≤ 1 - T * star T) := by
      intro hpos
      apply hT
      have hstar : ‖star T‖ ≤ 1 := by
        refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
        have hx := ((isPositive_iff_complex _).mp (nonneg_iff_isPositive.mp hpos) x).2
        have hx' : 0 ≤ (⟪(1 - star (star T) * star T) x, x⟫_ℂ).re := by
          simpa using hx
        rw [re_inner_one_sub_star_mul, Complex.ofReal_re] at hx'
        have hsq : ‖star T x‖ ^ 2 ≤ ‖x‖ ^ 2 := sub_nonneg.mp hx'
        simpa using (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2
      simpa using hstar
    simp [rightDefectOp, codefectOp, CFC.sqrt_of_not_nonneg h1, CFC.sqrt_of_not_nonneg h2]

/-! ### Invertibility for strict contractions and Potapov–Halmos Möbius transform -/

/-- If `‖C‖ < 1` and `‖T‖ ≤ 1`, then `1 - C^* T` is invertible in `H →L[ℂ] H`. -/
theorem isUnit_one_sub_star_mul {C T : H →L[ℂ] H} (hC : ‖C‖ < 1) (hT : ‖T‖ ≤ 1) :
    IsUnit (1 - star C * T) := by
  have hnorm : ‖star C * T‖ < 1 := by
    calc
      ‖star C * T‖ ≤ ‖star C‖ * ‖T‖ := opNorm_comp_le _ _
      _ = ‖C‖ * ‖T‖ := by rw [norm_star]
      _ ≤ ‖C‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg C)
      _ < 1 := by simpa using hC
  exact (Units.oneSub (star C * T) hnorm).isUnit

/-- If `‖C‖ < 1` and `‖T‖ ≤ 1`, then `1 - C T^*` is invertible in `H →L[ℂ] H`. -/
theorem isUnit_one_sub_mul_star {C T : H →L[ℂ] H} (hC : ‖C‖ < 1) (hT : ‖T‖ ≤ 1) :
    IsUnit (1 - C * star T) := by
  have hnorm : ‖C * star T‖ < 1 := by
    calc
      ‖C * star T‖ ≤ ‖C‖ * ‖star T‖ := opNorm_comp_le _ _
      _ = ‖C‖ * ‖T‖ := by rw [norm_star]
      _ ≤ ‖C‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg C)
      _ < 1 := by simpa using hC
  exact (Units.oneSub (C * star T) hnorm).isUnit

/-- The right defect operator `D_C` of a strict contraction `C` (`‖C‖ < 1`) is invertible. -/
theorem isUnit_rightDefectOp_of_norm_lt_one {C : H →L[ℂ] H} (hC : ‖C‖ < 1) :
    IsUnit (rightDefectOp C) := by
  have hu : IsUnit (rightDefectOp C * rightDefectOp C) := by
    rw [rightDefectOp_mul_self hC.le]
    exact isUnit_one_sub_star_mul hC hC.le
  exact ((Commute.refl (rightDefectOp C)).isUnit_mul_iff.mp hu).1

/-- The left defect operator `D_{C^*}` of a strict contraction `C` (`‖C‖ < 1`) is invertible. -/
theorem isUnit_codefectOp_of_norm_lt_one {C : H →L[ℂ] H} (hC : ‖C‖ < 1) :
    IsUnit (codefectOp C) := by
  have hu : IsUnit (codefectOp C * codefectOp C) := by
    rw [codefectOp_mul_self hC.le]
    exact isUnit_one_sub_mul_star hC hC.le
  exact ((Commute.refl (codefectOp C)).isUnit_mul_iff.mp hu).1

/-- The Potapov–Halmos Möbius transformation on the closed operator unit ball centered at a strict
contraction `C`:
`Ψ_C(T) = D_{C^*}^{-1} (T - C) (1 - C^* T)^{-1} D_C`. -/
noncomputable def defectMobius (C T : H →L[ℂ] H) : H →L[ℂ] H :=
  Ring.inverse (codefectOp C) * (T - C) * Ring.inverse (1 - star C * T) * rightDefectOp C

/-- Definitional unfolding lemma for `defectMobius`. -/
@[grind =]
theorem defectMobius_def (C T : H →L[ℂ] H) :
    defectMobius C T =
      Ring.inverse (codefectOp C) * (T - C) * Ring.inverse (1 - star C * T) * rightDefectOp C :=
  rfl

/-- Evaluating the Potapov–Halmos Möbius transform at its center `C` yields `0`. -/
@[simp]
theorem defectMobius_self (C : H →L[ℂ] H) : defectMobius C C = 0 := by
  simp [defectMobius]

/-- Centered at `0`, the Potapov–Halmos Möbius transform reduces to the identity. -/
@[simp]
theorem defectMobius_zero_left (T : H →L[ℂ] H) : defectMobius 0 T = T := by
  simp [defectMobius, rightDefectOp, codefectOp, CFC.sqrt_one]

/-- Evaluating `defectMobius C` at `0` yields `-C` whenever `‖C‖ < 1`. -/
@[simp]
theorem defectMobius_zero_right {C : H →L[ℂ] H} (hC : ‖C‖ < 1) :
    defectMobius C 0 = -C := by
  obtain ⟨u, hu⟩ := isUnit_codefectOp_of_norm_lt_one hC
  have hinter : (u : H →L[ℂ] H) * C = C * rightDefectOp C := by
    rw [hu]
    exact (mul_rightDefectOp_eq_codefectOp_mul C).symm
  rw [defectMobius, zero_sub, mul_zero, sub_zero, Ring.inverse_one, mul_one,
    ← hu, Ring.inverse_unit, mul_neg, neg_mul, mul_assoc, ← hinter, ← mul_assoc]
  simp

/-- The Potapov–Halmos defect identity:
`1 - Ψ_C(T)^* Ψ_C(T) = D_C (1 - T^* C)^{-1} (1 - T^* T) (1 - C^* T)^{-1} D_C`. -/
theorem one_sub_star_mul_defectMobius {C T : H →L[ℂ] H} (hC : ‖C‖ < 1) (hT : ‖T‖ ≤ 1) :
    1 - star (defectMobius C T) * defectMobius C T =
      rightDefectOp C * Ring.inverse (1 - star T * C) * (1 - star T * T) *
        Ring.inverse (1 - star C * T) * rightDefectOp C := by
  obtain ⟨u, hu⟩ := isUnit_codefectOp_of_norm_lt_one hC
  obtain ⟨v, hv⟩ := isUnit_rightDefectOp_of_norm_lt_one hC
  obtain ⟨w, hw⟩ := isUnit_one_sub_star_mul hC hT
  let ui : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  let vi : H →L[ℂ] H := (v⁻¹ : (H →L[ℂ] H)ˣ)
  let wi : H →L[ℂ] H := (w⁻¹ : (H →L[ℂ] H)ˣ)
  have hui_def : ui = Ring.inverse (u : H →L[ℂ] H) := (Ring.inverse_unit u).symm
  have hvi_def : vi = Ring.inverse (v : H →L[ℂ] H) := (Ring.inverse_unit v).symm
  have hwi_def : wi = Ring.inverse (w : H →L[ℂ] H) := (Ring.inverse_unit w).symm
  have hu_star : star (u : H →L[ℂ] H) = u := hu ▸ (isSelfAdjoint_codefectOp C).star_eq
  have hv_star : star (v : H →L[ℂ] H) = v := hv ▸ (isSelfAdjoint_rightDefectOp C).star_eq
  have hui_star : star ui = ui := by rw [hui_def, ← Ring.inverse_star, hu_star]
  have hvi_star : star vi = vi := by rw [hvi_def, ← Ring.inverse_star, hv_star]
  have hw_star_inv : Ring.inverse (1 - star T * C) = star wi := by
    have hsw : star (w : H →L[ℂ] H) = 1 - star T * C := by
      rw [hw]
      simp [star_sub, star_mul]
    rw [← hsw, Ring.inverse_star, ← hwi_def]
  have hCCs : (1 - C * star C) = (u : H →L[ℂ] H) * u :=
    hu.symm ▸ (codefectOp_mul_self hC.le).symm
  have hCsC : (1 - star C * C) = (v : H →L[ℂ] H) * v :=
    hv.symm ▸ (rightDefectOp_mul_self hC.le).symm
  have hinter : (u : H →L[ℂ] H) * C = C * v := by
    rw [hu, hv]
    exact (mul_rightDefectOp_eq_codefectOp_mul C).symm
  have hinter_inv : ui * C = C * vi := by
    calc
      ui * C = ui * (C * v) * vi := by simp [vi, mul_assoc]
      _ = ui * (u * C) * vi := by rw [hinter]
      _ = C * vi := by simp [ui]
  let A : H →L[ℂ] H := ui * ui
  let B : H →L[ℂ] H := vi * vi
  have hAC : A * C = C * B := by
    calc
      A * C = ui * (ui * C) := by simp [A, mul_assoc]
      _ = ui * (C * vi) := by rw [hinter_inv]
      _ = (ui * C) * vi := by simp only [mul_assoc]
      _ = C * B := by rw [hinter_inv]; simp [B, mul_assoc]
  have hCsA : star C * A = B * star C := by
    have hstar := congrArg star hAC
    have hA_star : star A = A := by simp [A, star_mul, hui_star]
    have hB_star : star B = B := by simp [B, star_mul, hvi_star]
    simpa [star_mul, hA_star, hB_star] using hstar
  have hCBsC : C * B * star C = A - 1 := by
    rw [← hAC, mul_assoc A C (star C)]
    have hCCs' : C * star C = 1 - (u : H →L[ℂ] H) * u := by
      rw [← hCCs]
      abel
    rw [hCCs', mul_sub, mul_one]
    simp [A, ui, mul_assoc]
  have hCsAC : star C * A * C = B - 1 := by
    rw [hCsA, mul_assoc B (star C) C]
    have hCsC' : star C * C = 1 - (v : H →L[ℂ] H) * v := by
      rw [← hCsC]
      abel
    rw [hCsC', mul_sub, mul_one]
    simp [B, vi, mul_assoc]
  have hmid :
      (1 - star T * C) * B * (1 - star C * T) - (star T - star C) * A * (T - C) =
        1 - star T * T := by
    have h1 : (1 - star T * C) * B * (1 - star C * T) =
        B - star T * (C * B) - (B * star C) * T + star T * (C * B * star C) * T := by
      noncomm_ring
    have h2 : (star T - star C) * A * (T - C) =
        star T * A * T - star T * (A * C) - (star C * A) * T + star C * A * C := by
      noncomm_ring
    rw [h1, h2, hCBsC, hCsAC, ← hAC, ← hCsA]
    simp only [mul_assoc]
    noncomm_ring
  have hpsi : defectMobius C T = ui * (T - C) * wi * v := by
    rw [defectMobius, ← hu, ← hv, ← hw, ← hui_def, ← hwi_def]
  have hpsi_star : star (defectMobius C T) =
      (v : H →L[ℂ] H) * star wi * (star T - star C) * ui := by
    rw [hpsi]
    simp only [star_mul, star_sub, hv_star, hui_star, mul_assoc]
  rw [hw_star_inv, hpsi_star, hpsi]
  have hvw : (1 - star C * T) * wi = 1 := by
    rw [← hw]
    simp [wi]
  have hvw_left : star wi * (1 - star T * C) = 1 := by
    simpa [star_mul, star_sub] using congrArg star hvw
  have hleft :
      (v : H →L[ℂ] H) * star wi *
        ((1 - star T * C) * B * (1 - star C * T) - (star T - star C) * A * (T - C)) *
        wi * v =
      1 - (v : H →L[ℂ] H) * star wi * (star T - star C) * ui *
        (ui * (T - C) * wi * v) := by
    rw [mul_sub, sub_mul, sub_mul]
    have hterm1 :
        (v : H →L[ℂ] H) * star wi * ((1 - star T * C) * B * (1 - star C * T)) * wi * v = 1 := by
      calc
        (v : H →L[ℂ] H) * star wi * ((1 - star T * C) * B * (1 - star C * T)) * wi * v
          = v * (star wi * (1 - star T * C)) * B * ((1 - star C * T) * wi) * v := by
            simp only [mul_assoc]
        _ = v * 1 * B * 1 * v := by rw [hvw_left, hvw]
        _ = 1 := by simp [B, vi]
    have hterm2 :
        (v : H →L[ℂ] H) * star wi * ((star T - star C) * A * (T - C)) * wi * v =
        (v : H →L[ℂ] H) * star wi * (star T - star C) * ui * (ui * (T - C) * wi * v) := by
      simp [A, mul_assoc]
    rw [hterm1, hterm2]
  rw [← hleft, hmid, ← hv, ← hw, ← hwi_def]

private theorem norm_sq_sub_defectMobius_sq {C T : H →L[ℂ] H} (hC : ‖C‖ < 1) (hT : ‖T‖ ≤ 1)
    (x : H) :
    let y : H := (Ring.inverse (1 - star C * T) * rightDefectOp C) x
    ‖x‖ ^ 2 - ‖defectMobius C T x‖ ^ 2 = ‖y‖ ^ 2 - ‖T y‖ ^ 2 := by
  intro y
  have hy_star : star (Ring.inverse (1 - star C * T) * rightDefectOp C) =
      rightDefectOp C * Ring.inverse (1 - star T * C) := by
    rw [star_mul, (isSelfAdjoint_rightDefectOp C).star_eq, ← Ring.inverse_star]
    simp [star_sub, star_mul]
  have h1 : ‖x‖ ^ 2 - ‖defectMobius C T x‖ ^ 2 =
      (⟪(1 - star (defectMobius C T) * defectMobius C T) x, x⟫_ℂ).re := by
    rw [re_inner_one_sub_star_mul, Complex.ofReal_re]
  rw [h1, one_sub_star_mul_defectMobius hC hT]
  have hassoc :
      rightDefectOp C * Ring.inverse (1 - star T * C) * (1 - star T * T) *
        Ring.inverse (1 - star C * T) * rightDefectOp C =
      star (Ring.inverse (1 - star C * T) * rightDefectOp C) *
        ((1 - star T * T) * (Ring.inverse (1 - star C * T) * rightDefectOp C)) := by
    rw [hy_star]
    simp only [mul_assoc]
  rw [hassoc]
  change (⟪adjoint (Ring.inverse (1 - star C * T) * rightDefectOp C)
    ((1 - star T * T) y), x⟫_ℂ).re = _
  rw [adjoint_inner_left]
  change (⟪(1 - star T * T) y, y⟫_ℂ).re = _
  rw [re_inner_one_sub_star_mul, Complex.ofReal_re]

/-- The Potapov–Halmos Möbius transform maps the closed unit ball into the closed unit ball. -/
theorem norm_defectMobius_le_one {C T : H →L[ℂ] H} (hC : ‖C‖ < 1) (hT : ‖T‖ ≤ 1) :
    ‖defectMobius C T‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  let y : H := (Ring.inverse (1 - star C * T) * rightDefectOp C) x
  have hdiff : ‖x‖ ^ 2 - ‖defectMobius C T x‖ ^ 2 = ‖y‖ ^ 2 - ‖T y‖ ^ 2 :=
    norm_sq_sub_defectMobius_sq hC hT x
  have hTy : ‖T y‖ ≤ ‖y‖ := (T.le_of_opNorm_le hT y).trans_eq (one_mul _)
  have hysq : ‖T y‖ ^ 2 ≤ ‖y‖ ^ 2 := by gcongr
  have hsq : ‖defectMobius C T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  simpa using (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

/-- The Potapov–Halmos Möbius transform maps the open unit ball into the open unit ball. -/
theorem norm_defectMobius_lt_one {C T : H →L[ℂ] H} (hC : ‖C‖ < 1) (hT : ‖T‖ < 1) :
    ‖defectMobius C T‖ < 1 := by
  obtain ⟨v, hv⟩ := isUnit_rightDefectOp_of_norm_lt_one hC
  obtain ⟨w, hw⟩ := isUnit_one_sub_star_mul hC hT.le
  let K : H →L[ℂ] H := ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (w : H →L[ℂ] H)
  let M : ℝ := ‖K‖ + 1
  have hM_pos : 0 < M := by positivity
  have hM_ge : 1 ≤ M := le_add_of_nonneg_left (norm_nonneg K)
  have hT_sq : ‖T‖ ^ 2 < 1 := by
    have h0 : 0 ≤ ‖T‖ := norm_nonneg T
    nlinarith
  let δ : ℝ := (1 - ‖T‖ ^ 2) / M ^ 2
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hT_sq) (sq_pos_of_pos hM_pos)
  have hδ_le : δ ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hM_pos)]
    have hM_sq : 1 ≤ M ^ 2 := by nlinarith
    linarith [sq_nonneg ‖T‖]
  let c : ℝ := √(1 - δ)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_lt : c < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hbound : ‖defectMobius C T‖ ≤ c := by
    refine opNorm_le_bound _ hc_nonneg fun x ↦ ?_
    let y : H := (Ring.inverse (1 - star C * T) * rightDefectOp C) x
    have hdiff : ‖x‖ ^ 2 - ‖defectMobius C T x‖ ^ 2 = ‖y‖ ^ 2 - ‖T y‖ ^ 2 :=
      norm_sq_sub_defectMobius_sq hC hT.le x
    have hcomp : K * (Ring.inverse (1 - star C * T) * rightDefectOp C) = 1 := by
      change (((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (w : H →L[ℂ] H)) *
        (Ring.inverse (1 - star C * T) * rightDefectOp C) = 1
      rw [← hv, ← hw, Ring.inverse_unit]
      simp [mul_assoc]
    have hxy : K y = x := by
      change K ((Ring.inverse (1 - star C * T) * rightDefectOp C) x) = x
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hcomp,
        one_apply_eq_self]
    have hx_le : ‖x‖ ≤ M * ‖y‖ := by
      calc
        ‖x‖ = ‖K y‖ := by rw [hxy]
        _ ≤ ‖K‖ * ‖y‖ := le_opNorm K y
        _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (norm_nonneg y)
    have hdiv_le : ‖x‖ ^ 2 / M ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
      have hx_sq : ‖x‖ ^ 2 ≤ (M * ‖y‖) ^ 2 := by gcongr
      linarith
    have hTy_le : ‖T y‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖y‖ ^ 2 := by
      have h1 : ‖T y‖ ≤ ‖T‖ * ‖y‖ := le_opNorm T y
      have h2 : ‖T y‖ ^ 2 ≤ (‖T‖ * ‖y‖) ^ 2 := by gcongr
      linarith
    have hdiff_ge : δ * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖T y‖ ^ 2 := by
      calc
        δ * ‖x‖ ^ 2 = (1 - ‖T‖ ^ 2) * (‖x‖ ^ 2 / M ^ 2) := by ring
        _ ≤ (1 - ‖T‖ ^ 2) * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hdiv_le (sub_nonneg.mpr hT_sq.le)
        _ = ‖y‖ ^ 2 - ‖T‖ ^ 2 * ‖y‖ ^ 2 := by ring
        _ ≤ ‖y‖ ^ 2 - ‖T y‖ ^ 2 := by linarith
    have hsq : ‖defectMobius C T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hδ_le)]
      linarith
    simpa [abs_of_nonneg (mul_nonneg hc_nonneg (norm_nonneg x))] using
      (abs_le_of_sq_le_sq' hsq (mul_nonneg hc_nonneg (norm_nonneg x))).2
  exact hbound.trans_lt hc_lt

/-- The involution identity `Ψ_{-C}(Ψ_C(T)) = T` for any strict contraction `C` and contraction
`T`. -/
theorem defectMobius_neg_defectMobius {C T : H →L[ℂ] H} (hC : ‖C‖ < 1) (hT : ‖T‖ ≤ 1) :
    defectMobius (-C) (defectMobius C T) = T := by
  obtain ⟨u, hu⟩ := isUnit_codefectOp_of_norm_lt_one hC
  obtain ⟨v, hv⟩ := isUnit_rightDefectOp_of_norm_lt_one hC
  obtain ⟨w, hw⟩ := isUnit_one_sub_star_mul hC hT
  let ui : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  let vi : H →L[ℂ] H := (v⁻¹ : (H →L[ℂ] H)ˣ)
  let wi : H →L[ℂ] H := (w⁻¹ : (H →L[ℂ] H)ˣ)
  have hui_def : ui = Ring.inverse (u : H →L[ℂ] H) := (Ring.inverse_unit u).symm
  have hvi_def : vi = Ring.inverse (v : H →L[ℂ] H) := (Ring.inverse_unit v).symm
  have hwi_def : wi = Ring.inverse (w : H →L[ℂ] H) := (Ring.inverse_unit w).symm
  have hCCs : (1 - C * star C) = (u : H →L[ℂ] H) * u :=
    hu.symm ▸ (codefectOp_mul_self hC.le).symm
  have hCsC : (1 - star C * C) = (v : H →L[ℂ] H) * v :=
    hv.symm ▸ (rightDefectOp_mul_self hC.le).symm
  have hinter : (u : H →L[ℂ] H) * C = C * v := by
    rw [hu, hv]
    exact (mul_rightDefectOp_eq_codefectOp_mul C).symm
  have hinter_star : star C * (u : H →L[ℂ] H) = v * star C := by
    have hstar := congrArg star hinter
    have hu_star : star (u : H →L[ℂ] H) = u := hu ▸ (isSelfAdjoint_codefectOp C).star_eq
    have hv_star : star (v : H →L[ℂ] H) = v := hv ▸ (isSelfAdjoint_rightDefectOp C).star_eq
    simpa [star_mul, hu_star, hv_star] using hstar
  have hinter_inv : ui * C = C * vi := by
    calc
      ui * C = ui * (C * v) * vi := by simp [vi, mul_assoc]
      _ = ui * (u * C) * vi := by rw [hinter]
      _ = C * vi := by simp [ui]
  have hCs_inv : star C * ui = vi * star C := by
    calc
      star C * ui = (vi * v) * star C * ui := by simp [vi]
      _ = vi * (v * star C) * ui := by simp only [mul_assoc]
      _ = vi * (star C * u) * ui := by rw [← hinter_star]
      _ = vi * star C := by simp [ui, mul_assoc]
  let W : H →L[ℂ] H := ui * (T - C) * wi * v
  have hW : defectMobius C T = W := by
    rw [defectMobius, ← hu, ← hv, ← hw, ← hui_def, ← hwi_def]
  have hW_add : W + C = (u : H →L[ℂ] H) * T * wi * v := by
    have hC_eq : C = ui * (C * (1 - star C * T)) * wi * v := by
      calc
        C = (C * vi) * 1 * v := by simp [vi, mul_assoc]
        _ = (ui * C) * ((1 - star C * T) * wi) * v := by rw [hinter_inv, ← hw]; simp [wi]
        _ = ui * (C * (1 - star C * T)) * wi * v := by simp only [mul_assoc]
    calc
      W + C = ui * (T - C) * wi * v + ui * (C * (1 - star C * T)) * wi * v :=
        congrArg (W + ·) hC_eq
      _ = ui * ((T - C) + C * (1 - star C * T)) * wi * v := by noncomm_ring
      _ = ui * ((1 - C * star C) * T) * wi * v := by
        congr 3
        noncomm_ring
      _ = ui * (u * u * T) * wi * v := by rw [hCCs]
      _ = (u : H →L[ℂ] H) * T * wi * v := by simp [ui, mul_assoc]
  have h_one_add : 1 + star C * W = (v : H →L[ℂ] H) * wi * v := by
    have hone_eq : (1 : H →L[ℂ] H) = vi * (1 - star C * T) * wi * v := by
      calc
        (1 : H →L[ℂ] H) = vi * 1 * v := by simp [vi]
        _ = vi * ((1 - star C * T) * wi) * v := by rw [← hw]; simp [wi]
        _ = vi * (1 - star C * T) * wi * v := by simp only [mul_assoc]
    have hCsW : star C * W = vi * (star C * (T - C)) * wi * v := by
      calc
        star C * (ui * (T - C) * wi * v)
          = (star C * ui) * (T - C) * wi * v := by simp only [mul_assoc]
        _ = vi * (star C * (T - C)) * wi * v := by rw [hCs_inv]; simp only [mul_assoc]
    calc
      1 + star C * W
        = vi * (1 - star C * T) * wi * v + vi * (star C * (T - C)) * wi * v := by
          nth_rw 1 [hone_eq]
          rw [hCsW]
      _ = vi * ((1 - star C * T) + star C * (T - C)) * wi * v := by noncomm_ring
      _ = vi * (1 - star C * C) * wi * v := by
        congr 3
        noncomm_ring
      _ = vi * (v * v) * wi * v := by rw [hCsC]
      _ = (v : H →L[ℂ] H) * wi * v := by simp [vi, mul_assoc]
  have h_inv : Ring.inverse (1 + star C * W) = vi * w * vi := by
    have hunit : (v : H →L[ℂ] H) * wi * v = ↑(v * w⁻¹ * v) := by simp [wi]
    rw [h_one_add, hunit, Ring.inverse_unit]
    simp [vi, mul_assoc]
  rw [defectMobius, rightDefectOp_neg, codefectOp_neg, sub_neg_eq_add, star_neg, neg_mul,
    sub_neg_eq_add, hW, h_inv, ← hu, ← hv, ← hui_def, hW_add]
  simp [ui, vi, wi, mul_assoc]

/-- Holomorphicity of `z ↦ Ψ_C(B(z))` on the open unit disc for any holomorphic contraction-valued
function `B : 𝔻 → 𝔹(H)` and strict contraction `C`. -/
theorem differentiableOn_defectMobius_comp {C : H →L[ℂ] H} (hC : ‖C‖ < 1)
    {B : ℂ → H →L[ℂ] H} (hB : DifferentiableOn ℂ B (Metric.ball (0 : ℂ) 1))
    (hB_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖B z‖ ≤ 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ defectMobius C (B z)) (Metric.ball (0 : ℂ) 1) := by
  simp_rw [defectMobius_def]
  refine (((DifferentiableOn.const_mul (hB.sub_const C) _).mul ?_).mul_const _)
  refine DifferentiableOn.inverse (DifferentiableOn.const_sub (hB.const_mul (star C)) 1) ?_
  intro z hz
  exact isUnit_one_sub_star_mul hC (hB_norm z hz)

/-! ### Finite-horizon Toeplitz contraction for the defect quotient -/

/-- If `‖F w‖ ≤ 1` and `‖C‖ < 1`, then `1 + F(w) C^*` is invertible in `H →L[ℂ] H`. -/
theorem isUnit_one_add_mul_star {F : ℂ → H →L[ℂ] H}
    (hF_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1)
    {C : H →L[ℂ] H} (hC : ‖C‖ < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    IsUnit (1 + F w * star C) := by
  have hnorm : ‖-(F w * star C)‖ < 1 := by
    rw [norm_neg]
    calc
      ‖F w * star C‖ ≤ ‖F w‖ * ‖star C‖ := opNorm_comp_le _ _
      _ = ‖F w‖ * ‖C‖ := by rw [norm_star]
      _ ≤ 1 * ‖C‖ := mul_le_mul_of_nonneg_right (hF_norm w hw) (norm_nonneg C)
      _ < 1 := by simpa using hC
  simpa [sub_neg_eq_add] using (Units.oneSub (-(F w * star C)) hnorm).isUnit

/-- Holomorphicity of the Anderson–Rovnyak defect quotient
`w ↦ (1 + F(w) C^*)^{-1} F(w)` on the open unit disc. -/
theorem differentiableOn_defectQuot {F : ℂ → H →L[ℂ] H}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hF_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1)
    {C : H →L[ℂ] H} (hC : ‖C‖ < 1) :
    DifferentiableOn ℂ (fun w : ℂ ↦ Ring.inverse (1 + F w * star C) * F w)
      (Metric.ball (0 : ℂ) 1) := by
  refine (DifferentiableOn.inverse ?_ fun w hw ↦ isUnit_one_add_mul_star hF_norm hC hw).mul hF
  exact (hF.mul_const (star C)).const_add 1

private theorem iteratedDeriv_clm_apply {F : ℂ → H →L[ℂ] H} {s : Set ℂ} (hs : IsOpen s)
    (hF : DifferentiableOn ℂ F s) (v : H) (n : ℕ) :
    ∀ w ∈ s, iteratedDeriv n (fun z ↦ F z v) w = iteratedDeriv n F w v := by
  induction n generalizing F with
  | zero =>
    intro w _
    simp
  | succ n ih =>
    intro w hw
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun z ↦ F z v) =ᶠ[𝓝 w] fun z ↦ deriv F z v := by
      filter_upwards [hs.mem_nhds hw] with z hz
      have hdz : DifferentiableAt ℂ F z := (hF z hz).differentiableAt (hs.mem_nhds hz)
      simpa using (hdz.hasDerivAt.clm_apply (hasDerivAt_const z v)).deriv
    rw [hev.iteratedDeriv_eq n]
    exact ih (hF.deriv hs) w hw

private theorem iteratedDeriv_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (g : ι → ℂ → E) {n : ℕ} {w : ℂ}
    (hg : ∀ i ∈ s, ContDiffAt ℂ n (g i) w) :
    iteratedDeriv n (fun z ↦ ∑ i ∈ s, g i z) w = ∑ i ∈ s, iteratedDeriv n (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_cd : ContDiffAt ℂ n (g a) w := hg a (Finset.mem_insert_self a s)
    have hs_cd : ContDiffAt ℂ n (fun z ↦ ∑ i ∈ s, g i z) w :=
      ContDiffAt.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [iteratedDeriv_fun_add ha_cd hs_cd, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

omit [CompleteSpace H] in
private theorem circleMap_zpow_integral (r : ℝ) (hr : 0 < r) (k : ℤ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 r θ ^ k) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hci := TauCeti.circleIntegral_sub_zpow_sub_one_smul (fun _ : ℂ ↦ (1 : ℂ)) 0 hr.ne' k
  simp only [sub_zero, smul_eq_mul, mul_one] at hci
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk1 : k - 1 ≠ -1 := fun h ↦ hk (by omega)
    have hzero : (∮ z in C(0, r), (z - 0) ^ (k - 1)) = 0 :=
      circleIntegral.integral_sub_zpow_of_ne hk1 0 0 r
    simp only [sub_zero] at hzero
    rw [hzero, eq_comm, mul_eq_zero] at hci
    rcases hci with hI | hint
    · exact False.elim (Complex.I_ne_zero hI)
    · simp [hk, hint]

omit [CompleteSpace H] in
private theorem star_circleMap_zero_pow (r : ℝ) (hr : r ≠ 0) (θ : ℝ) (n : ℕ) :
    star (circleMap 0 r θ) ^ n =
      ((r ^ (2 * n) : ℝ) : ℂ) * circleMap 0 r θ ^ (-(n : ℤ)) := by
  have hmul : circleMap 0 r θ * star (circleMap 0 r θ) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]
  have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr
  have hstar : star (circleMap 0 r θ) = ((r ^ 2 : ℝ) : ℂ) * (circleMap 0 r θ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hne).mpr (by simpa [mul_comm] using hmul)
  rw [hstar, mul_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 n, inv_pow, zpow_neg,
    zpow_natCast]

private noncomputable def trigSum (r : ℝ) {N : ℕ} (e : Fin N → ℕ) (u : Fin N → H) (θ : ℝ) : H :=
  ∑ j : Fin N, circleMap 0 r θ ^ e j • u j

omit [CompleteSpace H] in
private theorem continuous_trigSum (r : ℝ) {N : ℕ} (e : Fin N → ℕ) (u : Fin N → H) :
    Continuous (trigSum r e u) := by
  unfold trigSum
  fun_prop

private theorem trigSum_inner_integral (r : ℝ) (hr : r ≠ 0) {N : ℕ} (e : Fin N → ℕ)
    (u : Fin N → H) {g : ℝ → H} (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪trigSum r e u θ, g θ⟫_ℂ) =
      ∑ j : Fin N, ((r ^ (2 * e j) : ℝ) : ℂ) *
        ⟪u j, ∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 r θ ^ (-(e j : ℤ)) • g θ⟫_ℂ := by
  have hpt : ∀ θ : ℝ, ⟪trigSum r e u θ, g θ⟫_ℂ =
      ∑ j : Fin N, ((r ^ (2 * e j) : ℝ) : ℂ) *
        ⟪u j, circleMap 0 r θ ^ (-(e j : ℤ)) • g θ⟫_ℂ := by
    intro θ
    simp only [trigSum, sum_inner, inner_smul_left, ← Complex.star_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_pow, star_circleMap_zero_pow r hr θ (e j), inner_smul_right, mul_assoc]
  simp_rw [hpt]
  have hzpow : ∀ j : Fin N, Continuous (fun θ ↦ circleMap 0 r θ ^ (-(e j : ℤ))) :=
    fun j ↦ (continuous_circleMap 0 r).zpow₀ (-(e j : ℤ)) (fun θ ↦ Or.inl (circleMap_ne_center hr))
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun θ ↦ ((r ^ (2 * e j) : ℝ) : ℂ) *
        ⟪u j, circleMap 0 r θ ^ (-(e j : ℤ)) • g θ⟫_ℂ) MeasureTheory.volume 0 (2 * Real.pi) := by
    intro j _
    exact (continuous_const.mul (Continuous.inner continuous_const
      ((hzpow j).smul hg))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hint_g : IntervalIntegrable (fun θ ↦ circleMap 0 r θ ^ (-(e j : ℤ)) • g θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hzpow j).smul hg).intervalIntegrable _ _
  have hcomm := (innerSL ℂ (u j)).intervalIntegral_comp_comm hint_g
  simp only [innerSL_apply_apply] at hcomm
  exact hcomm

private theorem trigSum_normSq_integral (r : ℝ) (hr : 0 < r) {N : ℕ} {e : Fin N → ℕ}
    (he : Function.Injective e) (u : Fin N → H) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪trigSum r e u θ, trigSum r e u θ⟫_ℂ) =
      (2 * Real.pi : ℂ) * ∑ j : Fin N, ((r ^ (2 * e j) * ‖u j‖ ^ 2 : ℝ) : ℂ) := by
  rw [trigSum_inner_integral r hr.ne' e u (continuous_trigSum r e u)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmode : (∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 r θ ^ (-(e j : ℤ)) • trigSum r e u θ) =
      (2 * Real.pi : ℂ) • u j := by
    have hpt : ∀ θ : ℝ, circleMap 0 r θ ^ (-(e j : ℤ)) • trigSum r e u θ =
        ∑ k : Fin N, circleMap 0 r θ ^ ((e k : ℤ) - (e j : ℤ)) • u k := by
      intro θ
      simp only [trigSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, ← zpow_natCast, ← zpow_add₀ (circleMap_ne_center hr.ne'), neg_add_eq_sub]
    simp_rw [hpt]
    have hzpow : ∀ k : Fin N,
        Continuous (fun θ ↦ circleMap 0 r θ ^ ((e k : ℤ) - (e j : ℤ))) :=
      fun k ↦ (continuous_circleMap 0 r).zpow₀ _ (fun θ ↦ Or.inl (circleMap_ne_center hr.ne'))
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        IntervalIntegrable (fun θ ↦ circleMap 0 r θ ^ ((e k : ℤ) - (e j : ℤ)) • u k)
          MeasureTheory.volume 0 (2 * Real.pi) :=
      fun k _ ↦ ((hzpow k).smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hint_k]
    have hterm : ∀ k : Fin N,
        (∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 r θ ^ ((e k : ℤ) - (e j : ℤ)) • u k) =
          if k = j then (2 * Real.pi : ℂ) • u j else 0 := by
      intro k
      have hint_s : IntervalIntegrable (fun θ ↦ circleMap 0 r θ ^ ((e k : ℤ) - (e j : ℤ)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (hzpow k).intervalIntegrable _ _
      rw [intervalIntegral.integral_smul_const, circleMap_zpow_integral r hr]
      by_cases hkj : k = j
      · subst hkj
        simp
      · have hne_z : (e k : ℤ) - (e j : ℤ) ≠ 0 := by
          intro hsub
          exact hkj (he (Int.ofNat.inj (sub_eq_zero.mp hsub)))
        simp [hkj, hne_z]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hmode, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hreal : r ^ (2 * e j) * (2 * Real.pi * ‖u j‖ ^ 2) =
      2 * Real.pi * (r ^ (2 * e j) * ‖u j‖ ^ 2) := by ring
  have hcast := congrArg (fun t : ℝ ↦ (t : ℂ)) hreal
  simpa [Complex.coe_algebraMap, mul_assoc] using hcast

omit [CompleteSpace H] in
private theorem norm_sub_sq_complex (u v : H) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪v, u⟫_ℂ).re + ‖v‖ ^ 2 := by
  have hu : ((‖u - v‖ ^ 2 : ℝ) : ℂ) = ⟪u - v, u - v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [inner_sub_sub_self, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hu
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow] at hu
  have hre := congrArg Complex.re hu
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hre
  have hsymm : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) u v
  rw [hsymm] at hre
  linarith

private theorem bessel_trigSum_le (r : ℝ) (hr : 0 < r) (m : ℕ) (v : Fin m → H)
    {qθ : ℝ → H} (hqθ : Continuous qθ)
    (hcoeff : ∀ j : Fin m,
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        circleMap 0 r θ ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) • qθ θ) = (2 * Real.pi : ℂ) • v j) :
    (2 * Real.pi) * ∑ j : Fin m, r ^ (2 * ((j : ℕ) + 1)) * ‖v j‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖qθ θ‖ ^ 2 := by
  let e : Fin m → ℕ := fun j ↦ (j : ℕ) + 1
  have he : Function.Injective e := fun j₁ j₂ h ↦ Fin.ext (Nat.succ.inj h)
  let S : ℝ → H := trigSum r e v
  have hS : Continuous S := continuous_trigSum r e v
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖qθ θ - S θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ sq_nonneg _
  have hpt : ∀ θ : ℝ, ‖qθ θ - S θ‖ ^ 2 =
      ‖qθ θ‖ ^ 2 - 2 * (⟪S θ, qθ θ⟫_ℂ).re + ‖S θ‖ ^ 2 :=
    fun θ ↦ norm_sub_sq_complex (qθ θ) (S θ)
  have hint_q : IntervalIntegrable (fun θ ↦ ‖qθ θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hqθ.norm.pow 2).intervalIntegrable _ _
  have hint_re : IntervalIntegrable (fun θ ↦ (⟪S θ, qθ θ⟫_ℂ).re)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_re.comp (Continuous.inner hS hqθ)).intervalIntegrable _ _
  have hint_S : IntervalIntegrable (fun θ ↦ ‖S θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hS.norm.pow 2).intervalIntegrable _ _
  simp_rw [hpt] at hnonneg
  rw [intervalIntegral.integral_add (hint_q.sub (hint_re.const_mul 2)) hint_S,
    intervalIntegral.integral_sub hint_q (hint_re.const_mul 2),
    intervalIntegral.integral_const_mul] at hnonneg
  have hcross_c : (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪S θ, qθ θ⟫_ℂ) =
      (((2 * Real.pi * ∑ j : Fin m, r ^ (2 * e j) * ‖v j‖ ^ 2 : ℝ)) : ℂ) := by
    rw [trigSum_inner_integral r hr.ne' e v hqθ]
    have hsum : (∑ j : Fin m, ((r ^ (2 * e j) : ℝ) : ℂ) *
        ⟪v j, ∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 r θ ^ (-(e j : ℤ)) • qθ θ⟫_ℂ) =
        (2 * Real.pi : ℂ) * ∑ j : Fin m, ((r ^ (2 * e j) * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoeff j, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hreal : r ^ (2 * e j) * (2 * Real.pi * ‖v j‖ ^ 2) =
          2 * Real.pi * (r ^ (2 * e j) * ‖v j‖ ^ 2) := by ring
      have hcast := congrArg (fun t : ℝ ↦ (t : ℂ)) hreal
      simpa [Complex.coe_algebraMap, mul_assoc] using hcast
    rw [hsum]
    push_cast
    rfl
  have hcross : (∫ θ in (0 : ℝ)..2 * Real.pi, (⟪S θ, qθ θ⟫_ℂ).re) =
      (2 * Real.pi) * ∑ j : Fin m, r ^ (2 * e j) * ‖v j‖ ^ 2 := by
    have hint_c : IntervalIntegrable (fun θ ↦ ⟪S θ, qθ θ⟫_ℂ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.inner hS hqθ).intervalIntegrable _ _
    change (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.reCLM ⟪S θ, qθ θ⟫_ℂ) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm hint_c]
    have hre := congrArg Complex.re hcross_c
    rw [Complex.ofReal_re] at hre
    exact hre
  have hS_norm_c : (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪S θ, S θ⟫_ℂ) =
      (((2 * Real.pi * ∑ j : Fin m, r ^ (2 * e j) * ‖v j‖ ^ 2 : ℝ)) : ℂ) := by
    rw [trigSum_normSq_integral r hr he v]
    push_cast
    rfl
  have hS_norm : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖S θ‖ ^ 2) =
      (2 * Real.pi) * ∑ j : Fin m, r ^ (2 * e j) * ‖v j‖ ^ 2 := by
    have hpt_S : ∀ θ : ℝ, ‖S θ‖ ^ 2 = (⟪S θ, S θ⟫_ℂ).re := by
      intro θ
      have hself : ((‖S θ‖ ^ 2 : ℝ) : ℂ) = ⟪S θ, S θ⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      have hre := congrArg Complex.re hself
      rw [Complex.ofReal_re] at hre
      exact hre
    simp_rw [hpt_S]
    have hint_c : IntervalIntegrable (fun θ ↦ ⟪S θ, S θ⟫_ℂ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.inner hS hS).intervalIntegrable _ _
    change (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.reCLM ⟪S θ, S θ⟫_ℂ) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm hint_c]
    have hre := congrArg Complex.re hS_norm_c
    rw [Complex.ofReal_re] at hre
    exact hre
  rw [hcross, hS_norm] at hnonneg
  linarith

private theorem cauchy_taylorCoeff_eq_circleIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {q : ℂ → E}
    (hq : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      circleMap 0 r θ ^ (-(k : ℤ)) • q (circleMap 0 r θ)) =
      (2 * Real.pi : ℂ) • ((k.factorial : ℂ)⁻¹ • iteratedDeriv k q 0) := by
  have hcb : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hci_q : CircleIntegrable q 0 r :=
    (hq.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcb)).circleIntegrable hr0.le
  have hderiv_ball : ∀ m : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      iteratedDeriv m q w =
        (m.factorial : ℂ) • (2 * Real.pi * Complex.I)⁻¹ •
          ∮ z in C(0, r), (z - w) ^ (-(m + 1 : ℤ)) • q z := by
    intro m
    induction m with
    | zero =>
      intro w hw
      have hc := (hq.mono hcb).circleIntegral_sub_inv_smul hw
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      rw [iteratedDeriv_zero]
      simp only [Nat.factorial_zero, Nat.cast_one, one_smul, Nat.cast_zero, zero_add, zpow_neg_one,
        hc, smul_smul, inv_mul_cancel₀ hne]
    | succ m ih =>
      intro w hw
      simp_rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m q =ᶠ[𝓝 w] fun u : ℂ ↦
          (m.factorial : ℂ) • (2 * Real.pi * Complex.I)⁻¹ •
            ∮ z in C(0, r), (z - u) ^ (-(m + 1 : ℤ)) • q z :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) ih
      rw [hev.deriv_eq]
      have hw_sphere : w ∉ Metric.sphere (0 : ℂ) |r| := by
        rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hr0]
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hw.ne
      have hd_int := hasDerivAt_circleIntegral_sub_zpow_smul hci_q hw_sphere (n := -(m + 1 : ℤ))
      have hd_full := (hd_int.const_smul ((2 * Real.pi * Complex.I)⁻¹)).const_smul
        (m.factorial : ℂ)
      change HasDerivAt (fun u : ℂ ↦ (m.factorial : ℂ) • (2 * Real.pi * Complex.I)⁻¹ •
        ∮ z in C(0, r), (z - u) ^ (-(m + 1 : ℤ)) • q z) _ w at hd_full
      rw [hd_full.deriv]
      have hexp : (-(m + 1 : ℤ) - 1) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
      have hneg : (-((-(m + 1 : ℤ) : ℤ) : ℂ)) = ((m + 1 : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hexp, hneg, smul_comm ((2 * Real.pi * Complex.I)⁻¹) ((m + 1 : ℕ) : ℂ),
        ← smul_assoc (m.factorial : ℂ), smul_eq_mul, ← Nat.cast_mul, Nat.factorial_succ m,
        mul_comm]
  have h0 := hderiv_ball k 0 (Metric.mem_ball_self hr0)
  have hcircle := TauCeti.circleIntegral_sub_zpow_sub_one_smul q 0 hr0.ne' (-(k : ℤ))
  have hexp0 : (-(k : ℤ) - 1) = -(k + 1 : ℤ) := by omega
  rw [hexp0] at hcircle
  rw [h0, hcircle, smul_smul, smul_smul, smul_smul, smul_smul]
  have hcoef : (2 * Real.pi : ℂ) * (k.factorial : ℂ)⁻¹ * (k.factorial : ℂ) *
      (2 * Real.pi * Complex.I)⁻¹ * Complex.I = 1 := by
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp
  rw [hcoef, one_smul]

/-- **Anderson–Rovnyak defect-quotient Taylor bound**: if `F : 𝔻 → 𝔹(H)` is holomorphic on the
open unit disc with `F(0) = 0` and `‖C‖ < 1`, then every Taylor coefficient of
`w ↦ (1 + F(w) C^*)^{-1} F(w)` at the origin has operator norm at most `1`. -/
theorem norm_taylorCoeff_defectQuot_le_one
    {F : ℂ → H →L[ℂ] H} (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hF_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1) (hF0 : F 0 = 0)
    {C : H →L[ℂ] H} (hC : ‖C‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖(m.factorial : ℂ)⁻¹ •
        iteratedDeriv m (fun w : ℂ ↦ Ring.inverse (1 + F w * star C) * F w) 0‖ ≤ 1 := by
  let G : ℂ → H →L[ℂ] H := fun w ↦ Ring.inverse (1 + F w * star C) * F w
  have hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_defectQuot hF hF_norm hC
  have hG0 : G 0 = 0 := by simp [G, hF0]
  let Fcoeff : ℕ → H →L[ℂ] H := fun k ↦ (k.factorial : ℂ)⁻¹ • iteratedDeriv k F 0
  let Gcoeff : ℕ → H →L[ℂ] H := fun k ↦ (k.factorial : ℂ)⁻¹ • iteratedDeriv k G 0
  have hFcoeff0 : Fcoeff 0 = 0 := by simp [Fcoeff, hF0]
  have hGcoeff0 : Gcoeff 0 = 0 := by simp [Gcoeff, hG0]
  have hF_cd : ContDiffOn ℂ ⊤ F (Metric.ball (0 : ℂ) 1) := hF.contDiffOn isOpen_ball
  have hG_cd : ContDiffOn ℂ ⊤ G (Metric.ball (0 : ℂ) 1) := hG.contDiffOn isOpen_ball
  have hball0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 zero_lt_one
  have hrec : ∀ j : ℕ, Gcoeff (j + 1) =
      Fcoeff (j + 1) - ∑ r ∈ Finset.range j, Fcoeff (j - r) * star C * Gcoeff (r + 1) := by
    intro j
    set k := j + 1
    have heq : (fun w : ℂ ↦ G w + F w * (star C * G w)) =ᶠ[𝓝 (0 : ℂ)] F := by
      filter_upwards [hball0] with w hw
      obtain ⟨u, hu⟩ := isUnit_one_add_mul_star hF_norm hC hw
      calc
        G w + F w * (star C * G w)
          = (1 + F w * star C) * (Ring.inverse (1 + F w * star C) * F w) := by
              dsimp [G]
              noncomm_ring
        _ = (u : H →L[ℂ] H) * Ring.inverse (u : H →L[ℂ] H) * F w := by rw [hu, mul_assoc]
        _ = F w := by simp
    have hF_at : ∀ n : ℕ, ContDiffAt ℂ n F 0 :=
      fun n ↦ (hF_cd.of_le le_top).contDiffAt hball0
    have hG_at : ∀ n : ℕ, ContDiffAt ℂ n G 0 :=
      fun n ↦ (hG_cd.of_le le_top).contDiffAt hball0
    have hderiv_eq : iteratedDeriv k F 0 =
        iteratedDeriv k G 0 +
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℂ) • (iteratedDeriv i F 0 * (star C * iteratedDeriv (k - i) G 0)) := by
      rw [← heq.iteratedDeriv_eq k]
      have hCG_at : ContDiffAt ℂ k (fun w ↦ star C * G w) 0 :=
        contDiffAt_const.mul (hG_at k)
      rw [iteratedDeriv_fun_add (hG_at k) ((hF_at k).mul hCG_at)]
      congr 1
      rw [iteratedDeriv_fun_mul (hF_at k) hCG_at]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hCG_deriv : iteratedDeriv (k - i) (fun w ↦ star C * G w) 0 =
          star C * iteratedDeriv (k - i) G 0 :=
        iteratedDeriv_const_mul (star C) (hG_at (k - i))
      rw [hCG_deriv, mul_assoc (k.choose i : H →L[ℂ] H), ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℂ]
    have hcoeff_sum : Fcoeff k =
        Gcoeff k + ∑ i ∈ Finset.range (k + 1), Fcoeff i * star C * Gcoeff (k - i) := by
      dsimp [Fcoeff, Gcoeff]
      rw [hderiv_eq, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hbinom : (k.factorial : ℂ)⁻¹ * (k.choose i : ℂ) =
          (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹ := by
        rw [Nat.cast_choose (K := ℂ) hi_le]
        have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hki0 : ((k - i).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
        field_simp
      rw [smul_smul, hbinom, mul_comm (i.factorial : ℂ)⁻¹, ← smul_smul]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    have htrim : (∑ i ∈ Finset.range (j + 2), Fcoeff i * star C * Gcoeff (j + 1 - i)) =
        ∑ r ∈ Finset.range j, Fcoeff (j - r) * star C * Gcoeff (r + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, hGcoeff0, mul_zero, add_zero, hFcoeff0, zero_mul]
      rw [← Finset.sum_range_reflect (fun r ↦ Fcoeff (j - r) * star C * Gcoeff (r + 1)) j]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < j := Finset.mem_range.mp hr
      have h1 : j + 1 - (r + 1) = j - r := by omega
      have h2 : j - (j - 1 - r) = r + 1 := by omega
      have h3 : j - 1 - r + 1 = j - r := by omega
      rw [h1, h2, h3]
    change Fcoeff (j + 1) = Gcoeff (j + 1) +
      ∑ i ∈ Finset.range (j + 2), Fcoeff i * star C * Gcoeff (j + 1 - i) at hcoeff_sum
    rw [htrim] at hcoeff_sum
    exact eq_sub_of_add_eq hcoeff_sum.symm
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let ξ : Fin m → H := fun i ↦ if (i : ℕ) = 0 then x else -(star C (Gcoeff i x))
  let v : Fin m → H := fun j ↦ Gcoeff ((j : ℕ) + 1) x
  have hv_sum : ∀ j : Fin m,
      v j = ∑ i : Fin m, if (i : ℕ) ≤ j then Fcoeff ((j : ℕ) + 1 - i) (ξ i) else 0 := by
    intro j
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ if i ≤ (j : ℕ) then
        Fcoeff ((j : ℕ) + 1 - i) (if i = 0 then x else -(star C (Gcoeff i x))) else 0) m]
    have hsplit : (∑ i ∈ Finset.range m, if i ≤ (j : ℕ) then
        Fcoeff ((j : ℕ) + 1 - i) (if i = 0 then x else -(star C (Gcoeff i x))) else 0) =
        ∑ i ∈ Finset.range ((j : ℕ) + 1),
          Fcoeff ((j : ℕ) + 1 - i) (if i = 0 then x else -(star C (Gcoeff i x))) := by
      have hj_le : (j : ℕ) + 1 ≤ m := j.isLt
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter (fun i ↦ i ≤ (j : ℕ)) (Finset.range m) =
          Finset.range ((j : ℕ) + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
    rw [hsplit, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.sub_zero]
    have htail : (∑ r ∈ Finset.range (j : ℕ),
        Fcoeff ((j : ℕ) + 1 - (r + 1))
          (if r + 1 = 0 then x else -(star C (Gcoeff (r + 1) x)))) =
        -∑ r ∈ Finset.range (j : ℕ), (Fcoeff ((j : ℕ) - r) * star C * Gcoeff (r + 1)) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub : (j : ℕ) + 1 - (r + 1) = (j : ℕ) - r := by omega
      simp [hsub, map_neg]
    rw [htail, add_comm, ← sub_eq_add_neg, ← sum_apply, ← sub_apply, ← hrec (j : ℕ)]
  let q : ℂ → H := fun w ↦ F w (∑ i : Fin m, w ^ (i : ℕ) • ξ i)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) 1) := by
    refine hF.clm_apply (Differentiable.differentiableOn ?_)
    fun_prop
  have hq_coeff : ∀ j : Fin m,
      (((j : ℕ) + 1).factorial : ℂ)⁻¹ • iteratedDeriv ((j : ℕ) + 1) q 0 = v j := by
    intro j
    set k := (j : ℕ) + 1
    have hq_eq : q = fun w ↦ ∑ i : Fin m, ((w ^ (i : ℕ) • (1 : H →L[ℂ] H)) * F w) (ξ i) := by
      ext w
      simp [q, map_sum, map_smul]
    rw [hq_eq]
    have hterm_cd : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ContDiffAt ℂ k (fun w : ℂ ↦ ((w ^ (i : ℕ) • (1 : H →L[ℂ] H)) * F w) (ξ i)) 0 := by
      intro i _
      refine ContDiffAt.clm_apply ?_ contDiffAt_const
      exact ((by fun_prop : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ (i : ℕ)) 0).smul_const
        (1 : H →L[ℂ] H)).mul ((hF_cd.of_le le_top).contDiffAt hball0)
    rw [iteratedDeriv_finset_sum Finset.univ _ hterm_cd, Finset.smul_sum, hv_sum j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm_diff : DifferentiableOn ℂ
        (fun w : ℂ ↦ (w ^ (i : ℕ) • (1 : H →L[ℂ] H)) * F w) (Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.mul (Differentiable.differentiableOn ?_) hF
      fun_prop
    rw [iteratedDeriv_clm_apply isOpen_ball hterm_diff (ξ i) k 0
      (Metric.mem_ball_self zero_lt_one)]
    have hpow_cd : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ (i : ℕ) • (1 : H →L[ℂ] H)) 0 :=
      (by fun_prop : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ (i : ℕ)) 0).smul_const (1 : H →L[ℂ] H)
    have hmul := iteratedDeriv_fun_mul hpow_cd ((hF_cd.of_le le_top).contDiffAt hball0)
    rw [hmul]
    have hpow_deriv : ∀ a : ℕ,
        iteratedDeriv a (fun w : ℂ ↦ w ^ (i : ℕ) • (1 : H →L[ℂ] H)) 0 =
          (if a = (i : ℕ) then ((i : ℕ).factorial : ℂ) else 0) • (1 : H →L[ℂ] H) := by
      intro a
      rw [iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℂ a (fun w : ℂ ↦ w ^ (i : ℕ)) 0)
        (1 : H →L[ℂ] H), iteratedDeriv_fun_pow_zero]
      simp only [apply_ite Nat.cast, Nat.cast_zero]
    simp_rw [hpow_deriv]
    by_cases hij : (i : ℕ) ≤ k
    · have hij_mem : (i : ℕ) ∈ Finset.range (k + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hij)
      have hsingle : (∑ a ∈ Finset.range (k + 1),
          (k.choose a : H →L[ℂ] H) *
            ((if a = (i : ℕ) then ((i : ℕ).factorial : ℂ) else 0) • (1 : H →L[ℂ] H)) *
            iteratedDeriv (k - a) F 0) =
          ((k.choose (i : ℕ) : ℂ) * ((i : ℕ).factorial : ℂ)) •
            iteratedDeriv (k - (i : ℕ)) F 0 := by
        rw [Finset.sum_eq_single (i : ℕ)]
        · simp only [ite_true, smul_mul_assoc, one_mul, ← nsmul_eq_mul,
            ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        · intro a _ hai
          simp [hai]
        · intro h
          exact False.elim (h hij_mem)
      rw [hsingle, smul_apply, smul_apply, smul_smul]
      have hbinom : (k.factorial : ℂ)⁻¹ * ((k.choose (i : ℕ) : ℂ) * ((i : ℕ).factorial : ℂ)) =
          ((k - (i : ℕ)).factorial : ℂ)⁻¹ := by
        rw [Nat.cast_choose (K := ℂ) hij]
        have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hi0 : ((i : ℕ).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i : ℕ))
        have hki0 : ((k - (i : ℕ)).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - (i : ℕ)))
        field_simp
      rw [hbinom]
      dsimp only [k, Fcoeff]
      by_cases hij' : (i : ℕ) ≤ (j : ℕ)
      · simp [hij']
      · have hik : (j : ℕ) + 1 - (i : ℕ) = 0 := by omega
        have hF0' : iteratedDeriv 0 F 0 = 0 := by simpa using hF0
        simp [hij', hik, hF0']
    · have hik_not_mem : (i : ℕ) ∉ Finset.range (k + 1) := by
        rw [Finset.mem_range]
        omega
      have hzero : (∑ a ∈ Finset.range (k + 1),
          (k.choose a : H →L[ℂ] H) *
            ((if a = (i : ℕ) then ((i : ℕ).factorial : ℂ) else 0) • (1 : H →L[ℂ] H)) *
            iteratedDeriv (k - a) F 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hai : a ≠ (i : ℕ) := fun h ↦ hik_not_mem (h ▸ ha)
        simp [hai]
      rw [hzero, zero_apply, smul_zero]
      have hij' : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
      simp [hij']
  have hpoly_r : ∀ r : ℝ, 0 < r → r < 1 →
      (∑ j : Fin m, r ^ (2 * ((j : ℕ) + 1)) * ‖v j‖ ^ 2) ≤
        ∑ i : Fin m, r ^ (2 * (i : ℕ)) * ‖ξ i‖ ^ 2 := by
    intro r hr0 hr1
    have hq_cont : Continuous (fun θ : ℝ ↦ q (circleMap 0 r θ)) := by
      refine hq_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ ?_
      rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr0]
      exact hr1
    have hbessel := bessel_trigSum_le r hr0 m v hq_cont fun j ↦ by
      rw [cauchy_taylorCoeff_eq_circleIntegral hq_diff hr0 hr1 ((j : ℕ) + 1), hq_coeff j]
    have hp_cont : Continuous (trigSum r Fin.val ξ) := continuous_trigSum r Fin.val ξ
    have hpt_norm : ∀ θ : ℝ, ‖q (circleMap 0 r θ)‖ ^ 2 ≤ ‖trigSum r Fin.val ξ θ‖ ^ 2 := by
      intro θ
      have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr0]
        exact hr1
      have hle : ‖q (circleMap 0 r θ)‖ ≤ ‖trigSum r Fin.val ξ θ‖ := by
        calc
          ‖q (circleMap 0 r θ)‖
            ≤ ‖F (circleMap 0 r θ)‖ * ‖∑ i : Fin m, circleMap 0 r θ ^ (i : ℕ) • ξ i‖ :=
              le_opNorm _ _
          _ ≤ 1 * ‖trigSum r Fin.val ξ θ‖ :=
              mul_le_mul_of_nonneg_right (hF_norm _ hmem) (norm_nonneg _)
          _ = ‖trigSum r Fin.val ξ θ‖ := one_mul _
      gcongr
    have hint_q : IntervalIntegrable (fun θ ↦ ‖q (circleMap 0 r θ)‖ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hq_cont.norm.pow 2).intervalIntegrable _ _
    have hint_p : IntervalIntegrable (fun θ ↦ ‖trigSum r Fin.val ξ θ‖ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hp_cont.norm.pow 2).intervalIntegrable _ _
    have hint_le : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖q (circleMap 0 r θ)‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖trigSum r Fin.val ξ θ‖ ^ 2 :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_q hint_p fun θ _ ↦ hpt_norm θ
    have hp_c : (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪trigSum r Fin.val ξ θ, trigSum r Fin.val ξ θ⟫_ℂ) =
        (((2 * Real.pi * ∑ i : Fin m, r ^ (2 * (i : ℕ)) * ‖ξ i‖ ^ 2 : ℝ)) : ℂ) := by
      rw [trigSum_normSq_integral r hr0 Fin.val_injective ξ]
      push_cast
      rfl
    have hp_val : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖trigSum r Fin.val ξ θ‖ ^ 2) =
        (2 * Real.pi) * ∑ i : Fin m, r ^ (2 * (i : ℕ)) * ‖ξ i‖ ^ 2 := by
      have hpt_p : ∀ θ : ℝ, ‖trigSum r Fin.val ξ θ‖ ^ 2 =
          (⟪trigSum r Fin.val ξ θ, trigSum r Fin.val ξ θ⟫_ℂ).re := by
        intro θ
        have hself : ((‖trigSum r Fin.val ξ θ‖ ^ 2 : ℝ) : ℂ) =
            ⟪trigSum r Fin.val ξ θ, trigSum r Fin.val ξ θ⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        have hre := congrArg Complex.re hself
        rw [Complex.ofReal_re] at hre
        exact hre
      simp_rw [hpt_p]
      have hint_c : IntervalIntegrable (fun θ ↦ ⟪trigSum r Fin.val ξ θ, trigSum r Fin.val ξ θ⟫_ℂ)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (Continuous.inner hp_cont hp_cont).intervalIntegrable _ _
      change (∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.reCLM ⟪trigSum r Fin.val ξ θ, trigSum r Fin.val ξ θ⟫_ℂ) = _
      rw [Complex.reCLM.intervalIntegral_comp_comm hint_c]
      have hre := congrArg Complex.re hp_c
      rw [Complex.ofReal_re] at hre
      exact hre
    have h2pi_le : (2 * Real.pi) * ∑ j : Fin m, r ^ (2 * ((j : ℕ) + 1)) * ‖v j‖ ^ 2 ≤
        (2 * Real.pi) * ∑ i : Fin m, r ^ (2 * (i : ℕ)) * ‖ξ i‖ ^ 2 :=
      hbessel.trans (hint_le.trans_eq hp_val)
    exact le_of_mul_le_mul_left h2pi_le Real.two_pi_pos
  have hpoly_one : (∑ j : Fin m, ‖v j‖ ^ 2) ≤ ∑ i : Fin m, ‖ξ i‖ ^ 2 := by
    let lhs : ℝ → ℝ := fun r ↦ ∑ j : Fin m, r ^ (2 * ((j : ℕ) + 1)) * ‖v j‖ ^ 2
    let rhs : ℝ → ℝ := fun r ↦ ∑ i : Fin m, r ^ (2 * (i : ℕ)) * ‖ξ i‖ ^ 2
    have hlhs_cont : Continuous lhs := by
      unfold lhs
      fun_prop
    have hrhs_cont : Continuous rhs := by
      unfold rhs
      fun_prop
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), lhs r ≤ rhs r := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hpoly_r r hr.1 hr.2
    have hle := le_of_tendsto_of_tendsto hlhs_cont.continuousWithinAt
      hrhs_cont.continuousWithinAt hev
    simpa [lhs, rhs] using hle
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hlhs_split : (∑ j : Fin (m' + 1), ‖v j‖ ^ 2) =
      (∑ j : Fin m', ‖v j.castSucc‖ ^ 2) + ‖v (Fin.last m')‖ ^ 2 :=
    Fin.sum_univ_castSucc (fun j : Fin (m' + 1) ↦ ‖v j‖ ^ 2)
  have hrhs_split : (∑ i : Fin (m' + 1), ‖ξ i‖ ^ 2) =
      ‖ξ 0‖ ^ 2 + ∑ j : Fin m', ‖ξ j.succ‖ ^ 2 :=
    Fin.sum_univ_succ (fun i : Fin (m' + 1) ↦ ‖ξ i‖ ^ 2)
  have htail_le : (∑ j : Fin m', ‖ξ j.succ‖ ^ 2) ≤ ∑ j : Fin m', ‖v j.castSucc‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hξj : ξ j.succ = -(star C (v j.castSucc)) := by
      simp [ξ, v]
    rw [hξj, norm_neg]
    have hnorm_le : ‖star C (v j.castSucc)‖ ≤ ‖v j.castSucc‖ := by
      calc
        ‖star C (v j.castSucc)‖ ≤ ‖star C‖ * ‖v j.castSucc‖ := le_opNorm _ _
        _ = ‖C‖ * ‖v j.castSucc‖ := by rw [norm_star]
        _ ≤ 1 * ‖v j.castSucc‖ := mul_le_mul_of_nonneg_right hC.le (norm_nonneg _)
        _ = ‖v j.castSucc‖ := one_mul _
    gcongr
  have hξ0 : ‖ξ 0‖ ^ 2 = ‖x‖ ^ 2 := by simp [ξ]
  have hlast_sq : ‖v (Fin.last m')‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  have hlast : ‖v (Fin.last m')‖ ≤ ‖x‖ :=
    (abs_le_of_sq_le_sq' hlast_sq (norm_nonneg x)).2
  change ‖((m' + 1).factorial : ℂ)⁻¹ • (iteratedDeriv (m' + 1) G 0) x‖ ≤ ‖x‖
  exact hlast

end ContinuousLinearMap
