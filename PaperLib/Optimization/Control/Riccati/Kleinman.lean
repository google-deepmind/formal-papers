/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence

import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Continuous-Time Stabilizability, Detectability, and Kleinman Iteration

This module develops continuous-time Hurwitz stabilizability and detectability aliases consolidated
onto `Matrix.IsContinuousStabilizable` and `Matrix.IsContinuousDetectable`, the Lyapunov stability
criterion under Hurwitz detectability, Kleinman's Newton–Lyapunov iteration for the continuous-time
algebraic Riccati equation (CARE), and general existence, uniqueness, and positive-definiteness
theorems on canonical real `Matrix` carriers (including empty index types):

1. **Hurwitz stabilizability and detectability**: `Matrix.IsHurwitzStabilizable` and
   `Matrix.IsHurwitzDetectable` as definitional abbreviations of `Matrix.IsContinuousStabilizable`
   and `Matrix.IsContinuousDetectable`, with additive/subtractive and transpose dual
   characterizations and automatic stabilizability/detectability for Hurwitz-stable or
   square-invertible systems.
2. **Detectability Lyapunov criterion**:
   `Matrix.isHurwitzStable_of_lyapunov_of_isHurwitzDetectable`, deducing Hurwitz stability of `A`
   from `Aᵀ * P + P * A = -(Cᵀ * C + G)` with `P, G ≥ 0` and Hurwitz detectability of `(A, C)`.
3. **Kleinman Newton–Lyapunov step and convergence**: continuous Lyapunov equation solving via
   `Matrix.infiniteControllabilityGramian` (`Matrix.kleinmanLyapunov`), the exact algebraic
   Kleinman step identity (`Matrix.careClosedLoop_lyapunov_sub_eq`,
   `Matrix.kleinman_next_lyapunov_eq`), closed-loop Hurwitz stability and Loewner antitone descent
   of the Kleinman sequence (`Matrix.kleinmanGainIter`, `Matrix.kleinmanIter`), Loewner-antitone
   convergence (`Matrix.tendsto_dotProduct_mulVec_of_posSemidef_antitone`,
   `Matrix.exists_tendsto_of_posSemidef_antitone`), and convergence to a stabilizing CARE solution
   (`Matrix.kleinmanLim`, `Matrix.tendsto_kleinmanIter`, `Matrix.tendsto_kleinmanGainIter`,
   `Matrix.isStabilizingCARE_kleinmanLim`), factored onto the unified Kleinman–Newton theory in
   `PaperLib.Optimization.Control.Riccati.ContinuousExistence`.
4. **Existence, uniqueness, and positive definiteness**:
   `Matrix.existsUnique_isStabilizingCARE_of_factored`, `Matrix.existsUnique_isStabilizingCARE`,
   `Matrix.posDef_of_isStabilizingCARE_of_posDef`, and
   `Matrix.existsUnique_isStabilizingCARE_and_posDef_of_posDef`.
5. **Nontrivial `Fin 2` existence and sharpness witnesses**: an unstable open-loop `Fin 2` system
   with rank-1 input admitting a unique stabilizing CARE solution, alongside detectability-failure
   (`Q = 0`) and stabilizability-failure (`B = 0`) sharpness counterexamples.

All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.IsHurwitzStabilizable`, `Matrix.isHurwitzStabilizable_def`,
  `Matrix.isHurwitzStabilizable_iff`, `Matrix.isHurwitzStabilizable_iff_exists_add`,
  `Matrix.IsHurwitzStable.isHurwitzStabilizable`, `Matrix.isHurwitzStabilizable_of_isUnit_right`.
* `Matrix.IsHurwitzDetectable`, `Matrix.isHurwitzDetectable_def`, `Matrix.isHurwitzDetectable_iff`,
  `Matrix.isHurwitzDetectable_iff_exists_sub`, `Matrix.isHurwitzDetectable_iff_exists_add`,
  `Matrix.IsHurwitzStable.isHurwitzDetectable`, `Matrix.isHurwitzDetectable_of_isUnit_right`,
  `Matrix.isHurwitzDetectable_iff_isHurwitzStabilizable_transpose`,
  `Matrix.isHurwitzStabilizable_iff_isHurwitzDetectable_transpose`.
* `Matrix.isHurwitzStable_of_lyapunov_of_isHurwitzDetectable`.
* `Matrix.isSymm_cfc_sqrt`, `Matrix.PosSemidef.transpose_cfc_sqrt_mul_cfc_sqrt`,
  `Matrix.kleinmanLyapunov`, `Matrix.kleinmanLyapunov_def`, `Matrix.isSymm_kleinmanLyapunov`,
  `Matrix.posSemidef_kleinmanLyapunov`, `Matrix.kleinmanLyapunov_lyapunov_eq`,
  `Matrix.eq_kleinmanLyapunov_of_lyapunov_eq`, `Matrix.existsUnique_lyapunov_eq_of_isHurwitzStable`,
  `Matrix.careClosedLoop_lyapunov_sub_eq`, `Matrix.kleinman_next_lyapunov_eq`,
  `Matrix.isHurwitzStable_careGain_of_lyapunov`, `Matrix.kleinmanGainIter`,
  `Matrix.kleinmanGainIter_zero`, `Matrix.kleinmanGainIter_succ`, `Matrix.kleinmanIter`,
  `Matrix.kleinmanIter_def`, `Matrix.kleinmanIter_zero`, `Matrix.kleinmanIter_succ`,
  `Matrix.isSymm_kleinmanIter`, `Matrix.posSemidef_kleinmanIter`,
  `Matrix.isHurwitzStable_kleinmanGainIter`, `Matrix.kleinmanIter_lyapunov_eq`,
  `Matrix.posSemidef_kleinmanIter_sub_succ`,
  `Matrix.tendsto_dotProduct_mulVec_of_posSemidef_antitone`,
  `Matrix.exists_tendsto_of_posSemidef_antitone`, `Matrix.kleinmanLim`, `Matrix.kleinmanLim_def`,
  `Matrix.tendsto_kleinmanIter`, `Matrix.tendsto_kleinmanGainIter`, `Matrix.posSemidef_kleinmanLim`,
  `Matrix.isStabilizingCARE_kleinmanLim`.
* `Matrix.existsUnique_isStabilizingCARE_of_factored`, `Matrix.existsUnique_isStabilizingCARE`,
  `Matrix.posDef_of_isStabilizingCARE_of_posDef`,
  `Matrix.existsUnique_isStabilizingCARE_and_posDef_of_posDef`.
* `Matrix.kleinmanWitnessAFinTwo`, `Matrix.kleinmanWitnessAFinTwo_def`,
  `Matrix.kleinmanWitnessAFinTwo_apply`, `Matrix.kleinmanWitnessBFinTwo`,
  `Matrix.kleinmanWitnessBFinTwo_def`, `Matrix.kleinmanWitnessBFinTwo_apply`,
  `Matrix.not_isHurwitzStable_kleinmanWitnessAFinTwo`,
  `Matrix.isHurwitzStabilizable_kleinmanWitness_fin_two`,
  `Matrix.existsUnique_isStabilizingCARE_kleinmanWitness_fin_two`,
  `Matrix.not_isHurwitzDetectable_one_zero_fin_two`,
  `Matrix.exists_two_posSemidef_isContinuousARE_zero_fin_two`,
  `Matrix.not_isHurwitzStabilizable_one_zero_fin_two`,
  `Matrix.not_exists_isStabilizingCARE_zero_input_fin_two`.

## References

* D. L. Kleinman, *On an Iterative Technique for Riccati Equation Computations*, IEEE Transactions
  on Automatic Control 13 (1968), 114–115, DOI: 10.1109/TAC.1968.1098829.
* W. M. Wonham, *On a Matrix Riccati Equation of Stochastic Control*, SIAM Journal on Control
  6 (1968), 681–697, DOI: 10.1137/0306044.
* H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser Basel, 2003, DOI: 10.1007/978-3-0348-8081-7.
* Mario Sperl, Luca Saluzzi, Dante Kalise, Lars Grüne, *Separable Approximations of Optimal
  Value Functions and Their Representation by Neural Networks*, arXiv:2502.08559 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Continuous-Time Hurwitz Stabilizability and Detectability -/

section HurwitzStabilizableDetectable

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- A real linear matrix pair `(A, B)` is **Hurwitz stabilizable** if it is continuously
stabilizable (`Matrix.IsContinuousStabilizable`), equivalently if there exists a state-feedback
gain `K : Matrix m n ℝ` such that `A - B * K` is Hurwitz stable. -/
abbrev IsHurwitzStabilizable [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  IsContinuousStabilizable A B

/-- Definitional unfolding of `Matrix.IsHurwitzStabilizable`. -/
theorem isHurwitzStabilizable_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    A.IsHurwitzStabilizable B = ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable :=
  propext isContinuousStabilizable_iff_exists_sub

/-- Characterization of `Matrix.IsHurwitzStabilizable`. -/
theorem isHurwitzStabilizable_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    A.IsHurwitzStabilizable B ↔ ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable :=
  isContinuousStabilizable_iff_exists_sub

/-- `(A, B)` is Hurwitz stabilizable if and only if `(A + B * F).IsHurwitzStable` for some
`F : Matrix m n ℝ`. -/
theorem isHurwitzStabilizable_iff_exists_add [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    A.IsHurwitzStabilizable B ↔ ∃ F : Matrix m n ℝ, (A + B * F).IsHurwitzStable :=
  isContinuousStabilizable_iff

/-- Every Hurwitz-stable matrix `A` makes `(A, B)` Hurwitz stabilizable via zero feedback
`K = 0`. -/
theorem IsHurwitzStable.isHurwitzStabilizable [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) : A.IsHurwitzStabilizable B :=
  hA.isContinuousStabilizable B

/-- If `B : Matrix n n ℝ` is invertible (`IsUnit B`), then `(A, B)` is Hurwitz stabilizable via
`K = B⁻¹ * (A + 1)`. -/
theorem isHurwitzStabilizable_of_isUnit_right (A : Matrix n n ℝ) {B : Matrix n n ℝ}
    (hB : IsUnit B) : A.IsHurwitzStabilizable B :=
  isContinuousStabilizable_of_isUnit_right A hB

/-- A real linear matrix pair `(A, C)` is **Hurwitz detectable** if it is continuously detectable
(`Matrix.IsContinuousDetectable`), equivalently if the dual pair `(Aᵀ, Cᵀ)` is Hurwitz
stabilizable. -/
abbrev IsHurwitzDetectable [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  IsContinuousDetectable A C

/-- Definitional unfolding of `Matrix.IsHurwitzDetectable`. -/
theorem isHurwitzDetectable_def [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    A.IsHurwitzDetectable C = Aᵀ.IsHurwitzStabilizable Cᵀ :=
  propext isContinuousDetectable_iff_isContinuousStabilizable_transpose

/-- Characterization of `Matrix.IsHurwitzDetectable`. -/
theorem isHurwitzDetectable_iff [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    A.IsHurwitzDetectable C ↔ Aᵀ.IsHurwitzStabilizable Cᵀ :=
  isContinuousDetectable_iff_isContinuousStabilizable_transpose

/-- `(A, C)` is Hurwitz detectable if and only if there exists an output-injection gain
`L : Matrix n p ℝ` such that `(A - L * C).IsHurwitzStable`. -/
theorem isHurwitzDetectable_iff_exists_sub [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    A.IsHurwitzDetectable C ↔ ∃ L : Matrix n p ℝ, (A - L * C).IsHurwitzStable :=
  isContinuousDetectable_iff_exists_sub

/-- `(A, C)` is Hurwitz detectable if and only if `(A + L * C).IsHurwitzStable` for some
`L : Matrix n p ℝ`. -/
theorem isHurwitzDetectable_iff_exists_add [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    A.IsHurwitzDetectable C ↔ ∃ L : Matrix n p ℝ, (A + L * C).IsHurwitzStable :=
  isContinuousDetectable_iff

/-- Every Hurwitz-stable matrix `A` makes `(A, C)` Hurwitz detectable via zero output injection
`L = 0`. -/
theorem IsHurwitzStable.isHurwitzDetectable [Fintype p] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) : A.IsHurwitzDetectable C :=
  hA.isContinuousDetectable C

/-- If `C : Matrix n n ℝ` is invertible (`IsUnit C`), then `(A, C)` is Hurwitz detectable. -/
theorem isHurwitzDetectable_of_isUnit_right (A : Matrix n n ℝ) {C : Matrix n n ℝ}
    (hC : IsUnit C) : A.IsHurwitzDetectable C :=
  isContinuousDetectable_of_isUnit_right A hC

/-- Hurwitz detectability of `(A, C)` is equivalent to Hurwitz stabilizability of `(Aᵀ, Cᵀ)`. -/
theorem isHurwitzDetectable_iff_isHurwitzStabilizable_transpose [Fintype p] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} : A.IsHurwitzDetectable C ↔ Aᵀ.IsHurwitzStabilizable Cᵀ :=
  isContinuousDetectable_iff_isContinuousStabilizable_transpose

/-- Hurwitz stabilizability of `(A, B)` is equivalent to Hurwitz detectability of `(Aᵀ, Bᵀ)`. -/
theorem isHurwitzStabilizable_iff_isHurwitzDetectable_transpose [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} : A.IsHurwitzStabilizable B ↔ Aᵀ.IsHurwitzDetectable Bᵀ :=
  isContinuousStabilizable_iff_isContinuousDetectable_transpose

end HurwitzStabilizableDetectable

/-! ### 2. Hurwitz Detectability Lyapunov Stability Criterion -/

section DetectableLyapunovCriterion

/-- **Hurwitz detectability Lyapunov stability criterion**: if `(A, C)` is Hurwitz detectable,
`P` and `G` are positive semidefinite, and `Aᵀ * P + P * A = -(Cᵀ * C + G)`, then `A` is Hurwitz
stable. -/
theorem isHurwitzStable_of_lyapunov_of_isHurwitzDetectable {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] {A P G : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hDet : A.IsHurwitzDetectable C) (hP : P.PosSemidef) (hG : G.PosSemidef)
    (hLyap : Aᵀ * P + P * A = -(Cᵀ * C + G)) : A.IsHurwitzStable :=
  isHurwitzStable_of_posSemidef_lyapunov_of_isContinuousDetectable hP
    (by rw [hLyap, neg_neg, add_sub_cancel_left]; exact hG) hDet

end DetectableLyapunovCriterion

/-! ### 3. Kleinman Newton–Lyapunov Step and Convergence -/

section PrivateKleinmanHelpers

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

end PrivateKleinmanHelpers

section MatrixSqrtHelpers

/-- For any real square matrix `Q`, its continuous functional-calculus square root
`cfc Real.sqrt Q` is symmetric. -/
theorem isSymm_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) :
    (cfc Real.sqrt Q).IsSymm := by
  rw [IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc Real.sqrt Q)).isHermitian.eq

/-- For any positive-semidefinite real matrix `Q`, `(cfc Real.sqrt Q)ᵀ * cfc Real.sqrt Q = Q`. -/
theorem PosSemidef.transpose_cfc_sqrt_mul_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (cfc Real.sqrt Q)ᵀ * cfc Real.sqrt Q = Q := by
  rw [(isSymm_cfc_sqrt Q).eq]
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ Q) := Q.finite_real_spectrum.continuousOn _
  rw [← cfc_mul Real.sqrt Real.sqrt Q hcont hcont]
  have hspec : ∀ t ∈ spectrum ℝ Q, Real.sqrt t * Real.sqrt t = t := fun t ht ↦ by
    obtain ⟨i, rfl⟩ := (hQ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht :
      t ∈ Set.range hQ.isHermitian.eigenvalues)
    exact Real.mul_self_sqrt (hQ.eigenvalues_nonneg i)
  rw [cfc_congr hspec, cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint]

end MatrixSqrtHelpers

section KleinmanLyapunovSolver

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The **Kleinman Lyapunov solution** `P` solving `(A - B * K)ᵀ * P + P * (A - B * K) =
-(Q + Kᵀ * R * K)`, constructed via `Matrix.infiniteControllabilityGramian` on `(A - B * K)ᵀ`
and the functional-calculus square root of `Q + Kᵀ * R * K`. -/
@[expose] noncomputable def kleinmanLyapunov (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  infiniteControllabilityGramian (A - B * K)ᵀ (cfc Real.sqrt (Q + Kᵀ * R * K))

/-- Definitional unfolding of `Matrix.kleinmanLyapunov`. -/
theorem kleinmanLyapunov_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    kleinmanLyapunov A B Q R K =
      infiniteControllabilityGramian (A - B * K)ᵀ (cfc Real.sqrt (Q + Kᵀ * R * K)) := rfl

/-- Symmetry of `Matrix.kleinmanLyapunov`. -/
theorem isSymm_kleinmanLyapunov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : (kleinmanLyapunov A B Q R K).IsSymm :=
  isSymm_infiniteControllabilityGramian _ _

/-- Positive semidefiniteness of `Matrix.kleinmanLyapunov`. -/
theorem posSemidef_kleinmanLyapunov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : (kleinmanLyapunov A B Q R K).PosSemidef :=
  posSemidef_infiniteControllabilityGramian _ _

/-- **Lyapunov equation for `Matrix.kleinmanLyapunov`**: if `A - B * K` is Hurwitz stable,
`Q.PosSemidef`, and `R.PosSemidef`, then `P := kleinmanLyapunov A B Q R K` satisfies
`(A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)`. -/
theorem kleinmanLyapunov_lyapunov_eq {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hK : (A - B * K).IsHurwitzStable) (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) :
    (A - B * K)ᵀ * kleinmanLyapunov A B Q R K + kleinmanLyapunov A B Q R K * (A - B * K) =
      -(Q + Kᵀ * R * K) := by
  let S : Matrix n n ℝ := Q + Kᵀ * R * K
  have hS : S.PosSemidef := hQ.add (posSemidef_transpose_mul_mul K hR)
  have hfac : cfc Real.sqrt S * (cfc Real.sqrt S)ᵀ = S := by
    simpa only [(isSymm_cfc_sqrt S).eq] using hS.transpose_cfc_sqrt_mul_cfc_sqrt
  have hgram := hK.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (cfc Real.sqrt S)
  rw [Matrix.transpose_transpose, hfac] at hgram
  exact hgram

/-- Uniqueness of the continuous Lyapunov solution `Matrix.kleinmanLyapunov`. -/
theorem eq_kleinmanLyapunov_of_lyapunov_eq {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ} (hK : (A - B * K).IsHurwitzStable)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hP : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)) :
    P = kleinmanLyapunov A B Q R K :=
  hK.transpose.eq_of_mul_add_mul_transpose_eq <| by
    simpa only [Matrix.transpose_transpose] using
      hP.trans (kleinmanLyapunov_lyapunov_eq hK hQ hR).symm

/-- **Unique solvability of the Kleinman Lyapunov equation**: given `(A - B * K).IsHurwitzStable`,
`Q.PosSemidef`, and `R.PosSemidef`, there exists a unique `P` solving
`(A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)`. -/
theorem existsUnique_lyapunov_eq_of_isHurwitzStable {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ} (hK : (A - B * K).IsHurwitzStable)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    ∃! P : Matrix n n ℝ, (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K) :=
  ⟨kleinmanLyapunov A B Q R K, kleinmanLyapunov_lyapunov_eq hK hQ hR,
    fun _ hP ↦ eq_kleinmanLyapunov_of_lyapunov_eq hK hQ hR hP⟩

end KleinmanLyapunovSolver

section KleinmanStepIdentity

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Exact algebraic Kleinman step identity**: for symmetric `P`, positive definite `R`, and
`K' := careGain B R P`, shifting the closed-loop gain from `K` to `K'` changes the Lyapunov
operator by `Kᵀ * R * K - K'ᵀ * R * K' - (K - K')ᵀ * R * (K - K')`. -/
theorem careClosedLoop_lyapunov_sub_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (K : Matrix m n ℝ) (hR : R.PosDef) (hP : P.IsSymm) :
    let K' := careGain B R P
    (A - B * K')ᵀ * P + P * (A - B * K') =
      (A - B * K)ᵀ * P + P * (A - B * K) +
        (Kᵀ * R * K - K'ᵀ * R * K' - (K - K')ᵀ * R * (K - K')) := by
  intro K'
  have h1 := lyapunov_feedback_eq_careResidual_add_sq A B 0 K hR hP
  have h2 := lyapunov_careClosedLoop_eq_careResidual A B 0 hR hP
  rw [careClosedLoop_def, add_zero] at h2
  rw [add_zero, ← h2] at h1
  change (A - B * K)ᵀ * P + P * (A - B * K) + Kᵀ * R * K =
    (A - B * K')ᵀ * P + P * (A - B * K') + K'ᵀ * R * K' + (K - K')ᵀ * R * (K - K') at h1
  apply eq_of_sub_eq_zero
  calc
    (A - B * K')ᵀ * P + P * (A - B * K') -
        ((A - B * K)ᵀ * P + P * (A - B * K) +
          (Kᵀ * R * K - K'ᵀ * R * K' - (K - K')ᵀ * R * (K - K')))
        = ((A - B * K')ᵀ * P + P * (A - B * K') + K'ᵀ * R * K' + (K - K')ᵀ * R * (K - K')) -
            ((A - B * K)ᵀ * P + P * (A - B * K) + Kᵀ * R * K) := by abel
    _ = 0 := sub_eq_zero.mpr h1.symm

/-- **Kleinman updated Lyapunov identity**: if `P` is symmetric, `R.PosDef`, and
`(A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)`, then `K' := careGain B R P`
satisfies `(A - B * K')ᵀ * P + P * (A - B * K') = -(Q + K'ᵀ * R * K' + (K - K')ᵀ * R * (K - K'))`.
-/
theorem kleinman_next_lyapunov_eq {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hR : R.PosDef) (hP : P.IsSymm)
    (hLyap : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)) :
    let K' := careGain B R P
    (A - B * K')ᵀ * P + P * (A - B * K') =
      -(Q + K'ᵀ * R * K' + (K - K')ᵀ * R * (K - K')) := by
  intro K'
  rw [careClosedLoop_lyapunov_sub_eq A B K hR hP, hLyap]
  abel

/-- **Closed-loop Hurwitz stability of the Kleinman update**: if `(A, C)` is Hurwitz detectable,
`R.PosDef`, `P.PosSemidef`, and `(A - B * K)ᵀ * P + P * (A - B * K) = -(Cᵀ * C + Kᵀ * R * K)`,
then `A - B * careGain B R P` is Hurwitz stable. -/
theorem isHurwitzStable_careGain_of_lyapunov [DecidableEq n] [Fintype p] {A P : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hDet : A.IsHurwitzDetectable C) (hP : P.PosSemidef)
    (hLyap : (A - B * K)ᵀ * P + P * (A - B * K) = -(Cᵀ * C + Kᵀ * R * K)) :
    (A - B * careGain B R P).IsHurwitzStable :=
  kleinman_step_isHurwitzStable hR hDet hP (by rw [hLyap]; abel)

end KleinmanStepIdentity

section KleinmanIteration

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The sequence of **Kleinman feedback gains** `K_k` starting from `K₀`, defined recursively by
`K_0 = K₀` and `K_{k+1} = careGain B R (kleinmanLyapunov A B Q R K_k)`. -/
@[expose] noncomputable def kleinmanGainIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => K₀
  | k + 1 => careGain B R (kleinmanLyapunov A B Q R (kleinmanGainIter A B Q R K₀ k))

/-- Base value of `Matrix.kleinmanGainIter`. -/
@[simp, grind =]
theorem kleinmanGainIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : kleinmanGainIter A B Q R K₀ 0 = K₀ := rfl

/-- The sequence of **Kleinman Riccati iterates** `P_k = kleinmanLyapunov A B Q R (K_k)`. -/
@[expose] noncomputable def kleinmanIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : Matrix n n ℝ :=
  kleinmanLyapunov A B Q R (kleinmanGainIter A B Q R K₀ k)

/-- Definitional unfolding of `Matrix.kleinmanIter`. -/
theorem kleinmanIter_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanIter A B Q R K₀ k = kleinmanLyapunov A B Q R (kleinmanGainIter A B Q R K₀ k) := rfl

/-- Recursive step `kleinmanGainIter A B Q R K₀ (k + 1) = careGain B R (kleinmanIter ... k)`. -/
@[simp, grind =]
theorem kleinmanGainIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanGainIter A B Q R K₀ (k + 1) = careGain B R (kleinmanIter A B Q R K₀ k) := rfl

/-- Zero-th Kleinman iterate. -/
@[simp, grind =]
theorem kleinmanIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanIter A B Q R K₀ 0 = kleinmanLyapunov A B Q R K₀ := rfl

/-- Successor Kleinman iterate. -/
@[simp, grind =]
theorem kleinmanIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanIter A B Q R K₀ (k + 1) =
      kleinmanLyapunov A B Q R (careGain B R (kleinmanIter A B Q R K₀ k)) := rfl

/-- Symmetry of every Kleinman iterate `kleinmanIter A B Q R K₀ k`. -/
theorem isSymm_kleinmanIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : (kleinmanIter A B Q R K₀ k).IsSymm :=
  isSymm_kleinmanLyapunov _ _ _ _ _

/-- Positive semidefiniteness of every Kleinman iterate `kleinmanIter A B Q R K₀ k`. -/
theorem posSemidef_kleinmanIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : (kleinmanIter A B Q R K₀ k).PosSemidef :=
  posSemidef_kleinmanLyapunov _ _ _ _ _

private lemma kleinmanIter_convergence [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    (∀ k, (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k).IsHurwitzStable) ∧
      (∀ k, (kleinmanIter A B (Cᵀ * C) R K₀ k).PosSemidef) ∧
      (∀ k, (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k)ᵀ *
          kleinmanIter A B (Cᵀ * C) R K₀ k +
          kleinmanIter A B (Cᵀ * C) R K₀ k *
            (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k) +
          Cᵀ * C + (kleinmanGainIter A B (Cᵀ * C) R K₀ k)ᵀ * R *
            kleinmanGainIter A B (Cᵀ * C) R K₀ k = 0) ∧
      (∀ k, (kleinmanIter A B (Cᵀ * C) R K₀ k -
        kleinmanIter A B (Cᵀ * C) R K₀ (k + 1)).PosSemidef) ∧
      ∃ Pstar : Matrix n n ℝ, Pstar.PosSemidef ∧ IsStabilizingCARE A B R (Cᵀ * C) Pstar ∧
        Tendsto (kleinmanIter A B (Cᵀ * C) R K₀) atTop (𝓝 Pstar) ∧
        Tendsto (kleinmanGainIter A B (Cᵀ * C) R K₀) atTop (𝓝 (careGain B R Pstar)) :=
  kleinman_seq_convergence hR hDet hK₀ (fun _ ↦ rfl) fun k hk ↦
    ⟨posSemidef_kleinmanIter _ _ _ _ _ k, by
      have hlyap := kleinmanLyapunov_lyapunov_eq hk (posSemidef_transpose_mul_self C) hR.posSemidef
      rw [← kleinmanIter_def] at hlyap
      rw [hlyap]
      abel⟩

/-- **Closed-loop Hurwitz stability along Kleinman iteration**: under `R.PosDef`,
`A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`, every closed-loop matrix
`A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k` is Hurwitz stable. -/
theorem isHurwitzStable_kleinmanGainIter [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k).IsHurwitzStable :=
  (kleinmanIter_convergence hR hDet hK₀).1 k

/-- **Lyapunov equation along Kleinman iteration**: under `R.PosDef`, `A.IsHurwitzDetectable C`,
and `(A - B * K₀).IsHurwitzStable`, `P_k := kleinmanIter A B (Cᵀ * C) R K₀ k` solves
`(A - B * K_k)ᵀ * P_k + P_k * (A - B * K_k) = -(Cᵀ * C + K_kᵀ * R * K_k)`. -/
theorem kleinmanIter_lyapunov_eq [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k)ᵀ * kleinmanIter A B (Cᵀ * C) R K₀ k +
        kleinmanIter A B (Cᵀ * C) R K₀ k * (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k) =
      -(Cᵀ * C + (kleinmanGainIter A B (Cᵀ * C) R K₀ k)ᵀ * R *
        kleinmanGainIter A B (Cᵀ * C) R K₀ k) :=
  kleinmanLyapunov_lyapunov_eq (isHurwitzStable_kleinmanGainIter hR hDet hK₀ k)
    (posSemidef_transpose_mul_self C) hR.posSemidef

/-- **Loewner antitone descent of Kleinman iterates**: under `R.PosDef`, `A.IsHurwitzDetectable C`,
and `(A - B * K₀).IsHurwitzStable`, `(P_k - P_{k+1}).PosSemidef` holds for every `k : ℕ`. -/
theorem posSemidef_kleinmanIter_sub_succ [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (kleinmanIter A B (Cᵀ * C) R K₀ k - kleinmanIter A B (Cᵀ * C) R K₀ (k + 1)).PosSemidef :=
  (kleinmanIter_convergence hR hDet hK₀).2.2.2.1 k

end KleinmanIteration

section LoewnerAntitoneConvergence

/-- For any Loewner-antitone sequence of positive semidefinite matrices `P`, each quadratic form
`k ↦ x ⬝ᵥ (P k *ᵥ x)` converges to its infimum `⨅ k, x ⬝ᵥ (P k *ᵥ x)`. -/
theorem tendsto_dotProduct_mulVec_of_posSemidef_antitone {n : Type*} [Fintype n]
    {P : ℕ → Matrix n n ℝ} (hP_psd : ∀ k, (P k).PosSemidef)
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) (x : n → ℝ) :
    Tendsto (fun k ↦ x ⬝ᵥ (P k *ᵥ x)) atTop (𝓝 (⨅ k, x ⬝ᵥ (P k *ᵥ x))) := by
  refine tendsto_atTop_ciInf ?_ ⟨0, ?_⟩
  · refine antitone_nat_of_succ_le fun k ↦ ?_
    have hsub : 0 ≤ x ⬝ᵥ ((P k - P (k + 1)) *ᵥ x) := by
      simpa [star_trivial] using (hanti k).dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
    exact hsub
  · rintro _ ⟨k, rfl⟩
    simpa [star_trivial] using (hP_psd k).dotProduct_mulVec_nonneg x

/-- **Loewner-antitone matrix convergence**: any sequence `P : ℕ → Matrix n n ℝ` of positive
semidefinite matrices with `(P k - P (k + 1)).PosSemidef` for all `k` converges entrywise to a
positive semidefinite limit `P_inf : Matrix n n ℝ`. -/
theorem exists_tendsto_of_posSemidef_antitone {n : Type*} [Finite n]
    {P : ℕ → Matrix n n ℝ} (hP_psd : ∀ k, (P k).PosSemidef)
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) :
    ∃ P_inf : Matrix n n ℝ, P_inf.PosSemidef ∧ Tendsto P atTop (𝓝 P_inf) := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨P_inf, hlim, -, hpsd⟩ :=
    exists_tendsto_of_posSemidef_antitone_bddBelow hanti (L := 0) (by simpa using hP_psd)
  exact ⟨P_inf, by simpa using hpsd, hlim⟩

end LoewnerAntitoneConvergence

section KleinmanConvergence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Entrywise limit candidate for the Kleinman iteration `kleinmanIter A B Q R K₀`, defined as
`Filter.limUnder Filter.atTop (kleinmanIter A B Q R K₀)`. -/
@[expose] noncomputable def kleinmanLim (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : Matrix n n ℝ :=
  Filter.limUnder atTop (kleinmanIter A B Q R K₀)

/-- Definitional unfolding of `Matrix.kleinmanLim`. -/
theorem kleinmanLim_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanLim A B Q R K₀ = Filter.limUnder atTop (kleinmanIter A B Q R K₀) := rfl

/-- Under `R.PosDef`, `A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`, the
Kleinman iterates `kleinmanIter A B (Cᵀ * C) R K₀` converge entrywise to
`kleinmanLim A B (Cᵀ * C) R K₀`. -/
theorem tendsto_kleinmanIter [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef) (hDet : A.IsHurwitzDetectable C)
    (hK₀ : (A - B * K₀).IsHurwitzStable) :
    Tendsto (kleinmanIter A B (Cᵀ * C) R K₀) atTop
      (𝓝 (kleinmanLim A B (Cᵀ * C) R K₀)) := by
  obtain ⟨Pstar, -, -, hlim, -⟩ := (kleinmanIter_convergence hR hDet hK₀).2.2.2.2
  rwa [kleinmanLim_def, hlim.limUnder_eq]

/-- Under `R.PosDef`, `A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`, the
Kleinman feedback gains `kleinmanGainIter A B (Cᵀ * C) R K₀` converge entrywise to
`careGain B R (kleinmanLim A B (Cᵀ * C) R K₀)`. -/
theorem tendsto_kleinmanGainIter [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    Tendsto (kleinmanGainIter A B (Cᵀ * C) R K₀) atTop
      (𝓝 (careGain B R (kleinmanLim A B (Cᵀ * C) R K₀))) := by
  obtain ⟨Pstar, -, -, hlim, hlimK⟩ := (kleinmanIter_convergence hR hDet hK₀).2.2.2.2
  rwa [kleinmanLim_def, hlim.limUnder_eq]

/-- The Kleinman limit `kleinmanLim A B (Cᵀ * C) R K₀` is positive semidefinite under
`R.PosDef`, `A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`. -/
theorem posSemidef_kleinmanLim [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    (kleinmanLim A B (Cᵀ * C) R K₀).PosSemidef := by
  obtain ⟨Pstar, hpsd, -, hlim, -⟩ := (kleinmanIter_convergence hR hDet hK₀).2.2.2.2
  rwa [kleinmanLim_def, hlim.limUnder_eq]

/-- **Kleinman convergence to the stabilizing CARE solution**: under `R.PosDef`,
`A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`, the Kleinman limit
`kleinmanLim A B (Cᵀ * C) R K₀` satisfies `IsStabilizingCARE A B R (Cᵀ * C)`. -/
theorem isStabilizingCARE_kleinmanLim [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    IsStabilizingCARE A B R (Cᵀ * C) (kleinmanLim A B (Cᵀ * C) R K₀) := by
  obtain ⟨Pstar, -, hstab, hlim, -⟩ := (kleinmanIter_convergence hR hDet hK₀).2.2.2.2
  rwa [kleinmanLim_def, hlim.limUnder_eq]

end KleinmanConvergence

/-! ### 4. Main CARE Existence, Uniqueness, and Positive Definiteness -/

section MainExistenceUniqueness

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Existence and uniqueness of the stabilizing CARE solution (factored cost `Q = Cᵀ * C`)**:
if `R.PosDef`, `(A, B)` is Hurwitz stabilizable, and `(A, C)` is Hurwitz detectable, then there
exists a unique `P : Matrix n n ℝ` satisfying `IsStabilizingCARE A B R (Cᵀ * C) P`. -/
theorem existsUnique_isStabilizingCARE_of_factored [Fintype p] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    (hStab : A.IsHurwitzStabilizable B) (hDet : A.IsHurwitzDetectable C) :
    ∃! P : Matrix n n ℝ, IsStabilizingCARE A B R (Cᵀ * C) P := by
  obtain ⟨K₀, hK₀⟩ := isHurwitzStabilizable_iff.mp hStab
  exact ⟨kleinmanLim A B (Cᵀ * C) R K₀, isStabilizingCARE_kleinmanLim hR hDet hK₀,
    fun _ hP ↦ eq_of_isStabilizingCARE hR.isHermitian.isSymm hP
      (isStabilizingCARE_kleinmanLim hR hDet hK₀)⟩

/-- **Existence and uniqueness of the stabilizing CARE solution (general PSD `Q`)**: if
`Q.PosSemidef`, `R.PosDef`, `(A, B)` is Hurwitz stabilizable, and `(A, cfc Real.sqrt Q)` is Hurwitz
detectable, then there exists a unique `P : Matrix n n ℝ` satisfying `IsStabilizingCARE A B R Q P`.
-/
theorem existsUnique_isStabilizingCARE {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hStab : A.IsHurwitzStabilizable B)
    (hDet : A.IsHurwitzDetectable (cfc Real.sqrt Q)) :
    ∃! P : Matrix n n ℝ, IsStabilizingCARE A B R Q P := by
  have hfac : (cfc Real.sqrt Q)ᵀ * cfc Real.sqrt Q = Q := hQ.transpose_cfc_sqrt_mul_cfc_sqrt
  simpa only [hfac] using existsUnique_isStabilizingCARE_of_factored hR hStab hDet

/-- **Positive definiteness of stabilizing CARE solutions when `Q.PosDef`**: if `Q.PosDef` and
`R.PosDef`, then any stabilizing CARE solution `P` of `(A, B, R, Q)` is strictly positive definite.
-/
theorem posDef_of_isStabilizingCARE_of_posDef {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : IsStabilizingCARE A B R Q P) : P.PosDef := by
  obtain ⟨⟨hPsymm, hres⟩, hcl⟩ := isStabilizingCARE_iff.mp hP
  set K := careGain B R P
  have hLyap : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K) := by
    have hcl_eq := lyapunov_careClosedLoop_eq_careResidual A B Q hR hPsymm
    rw [hres, careClosedLoop_def] at hcl_eq
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hcl_eq)
  have hRHS_pos : (Q + Kᵀ * R * K).PosDef :=
    hQ.add_posSemidef (posSemidef_transpose_mul_mul K hR.posSemidef)
  rw [careClosedLoop_def] at hcl
  have hP_psd : P.PosSemidef := hcl.posSemidef_of_lyapunov_nonpos hPsymm <| by
    rw [hLyap, neg_neg]
    exact hRHS_pos.posSemidef
  refine PosDef.of_dotProduct_mulVec_pos hP_psd.isHermitian fun v hv ↦ ?_
  have hv_nn : 0 ≤ star v ⬝ᵥ (P *ᵥ v) := hP_psd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hv_nn fun hv0 ↦ hv ?_
  have hPv : P *ᵥ v = 0 := hP_psd.dotProduct_mulVec_zero_iff.mp hv0.symm
  have hvP : v ᵥ* P = 0 := by
    rw [← Matrix.mulVec_transpose, hPsymm.eq, hPv]
  have hLyap_quad : v ⬝ᵥ (((A - B * K)ᵀ * P + P * (A - B * K)) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v (A - B * K)ᵀ (P *ᵥ v), hPv, dotProduct_zero,
      Matrix.dotProduct_mulVec v P ((A - B * K) *ᵥ v), hvP, zero_dotProduct, add_zero]
  rw [hLyap, Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at hLyap_quad
  by_contra hv_ne
  have hpos : 0 < v ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ v) := by
    simpa [star_trivial] using hRHS_pos.dotProduct_mulVec_pos hv_ne
  exact hpos.ne' hLyap_quad

/-- **Positive-definite CARE existence and uniqueness corollary**: if `Q.PosDef`, `R.PosDef`, and
`(A, B)` is Hurwitz stabilizable, then there exists a unique stabilizing CARE solution for
`(A, B, R, Q)`, and every stabilizing CARE solution is strictly positive definite. -/
theorem existsUnique_isStabilizingCARE_and_posDef_of_posDef {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hStab : A.IsHurwitzStabilizable B) :
    (∃! P : Matrix n n ℝ, IsStabilizingCARE A B R Q P) ∧
      ∀ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P → P.PosDef := by
  let S_Q := cfc Real.sqrt Q
  have hSQ_sq : S_Q * S_Q = Q := by
    simpa only [(isSymm_cfc_sqrt Q).eq] using hQ.posSemidef.transpose_cfc_sqrt_mul_cfc_sqrt
  have hSQ_det : S_Q.det ≠ 0 := fun h0 ↦ by
    have hpos : 0 < Q.det := hQ.det_pos
    rw [← hSQ_sq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hSQ_unit : IsUnit S_Q :=
    (Matrix.isUnit_iff_isUnit_det S_Q).mpr (isUnit_iff_ne_zero.mpr hSQ_det)
  exact ⟨existsUnique_isStabilizingCARE hQ.posSemidef hR hStab
      (isHurwitzDetectable_of_isUnit_right A hSQ_unit),
    fun _ hP ↦ posDef_of_isStabilizingCARE_of_posDef hQ hR hP⟩

end MainExistenceUniqueness

/-! ### 5. Nontrivial `Fin 2` Existence and Sharpness Witnesses -/

section FinTwoWitnesses

/-- Unstable open-loop diagonal matrix `diag(1, -1)` on `Fin 2`. -/
@[expose] def kleinmanWitnessAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Definitional unfolding of `Matrix.kleinmanWitnessAFinTwo`. -/
theorem kleinmanWitnessAFinTwo_def :
    kleinmanWitnessAFinTwo = Matrix.diagonal ![1, -1] := rfl

/-- Entrywise evaluation of `Matrix.kleinmanWitnessAFinTwo`. -/
@[simp, grind =]
lemma kleinmanWitnessAFinTwo_apply (i j : Fin 2) :
    kleinmanWitnessAFinTwo i j = Matrix.diagonal ![1, -1] i j := rfl

/-- Rank-1 control input matrix `[[1], [0]]` on `Fin 2 × Fin 1`. -/
@[expose] def kleinmanWitnessBFinTwo : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 1, 0 => 0

/-- Definitional unfolding of `Matrix.kleinmanWitnessBFinTwo`. -/
theorem kleinmanWitnessBFinTwo_def :
    kleinmanWitnessBFinTwo = Matrix.of fun | 0, 0 => 1 | 1, 0 => 0 := rfl

/-- Entrywise evaluation of `Matrix.kleinmanWitnessBFinTwo`. -/
@[simp, grind =]
lemma kleinmanWitnessBFinTwo_apply (i : Fin 2) (j : Fin 1) :
    kleinmanWitnessBFinTwo i j = (Matrix.of fun | 0, 0 => 1 | 1, 0 => 0) i j := rfl

/-- `kleinmanWitnessAFinTwo` is not Hurwitz stable. -/
theorem not_isHurwitzStable_kleinmanWitnessAFinTwo :
    ¬ kleinmanWitnessAFinTwo.IsHurwitzStable := by
  rw [kleinmanWitnessAFinTwo_def, isHurwitzStable_diagonal_iff]
  intro h
  have h0 : (1 : ℝ) < 0 := by simpa using h 0
  linarith

/-- `(kleinmanWitnessAFinTwo, kleinmanWitnessBFinTwo)` is Hurwitz stabilizable via
`K₀ = [[2, 0]]`. -/
theorem isHurwitzStabilizable_kleinmanWitness_fin_two :
    kleinmanWitnessAFinTwo.IsHurwitzStabilizable kleinmanWitnessBFinTwo := by
  rw [isHurwitzStabilizable_iff]
  let K₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 2 | 0, 1 => 0
  refine ⟨K₀, ?_⟩
  have hcl :
      kleinmanWitnessAFinTwo - kleinmanWitnessBFinTwo * K₀ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K₀, kleinmanWitnessAFinTwo_def, kleinmanWitnessBFinTwo_def, Matrix.mul_apply]
    norm_num
  rw [hcl]
  exact isHurwitzStable_neg_one

/-- **Positive unstable rank-1 `Fin 2` witness**: `(kleinmanWitnessAFinTwo, kleinmanWitnessBFinTwo,
1, 1)` admits a unique stabilizing CARE solution. -/
theorem existsUnique_isStabilizingCARE_kleinmanWitness_fin_two :
    ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
      IsStabilizingCARE kleinmanWitnessAFinTwo kleinmanWitnessBFinTwo 1 1 P :=
  (existsUnique_isStabilizingCARE_and_posDef_of_posDef PosDef.one PosDef.one
    isHurwitzStabilizable_kleinmanWitness_fin_two).1

/-- **Detectability failure sharpness witness**: `(1, 0)` on `Fin 2` is not Hurwitz detectable. -/
theorem not_isHurwitzDetectable_one_zero_fin_two :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzDetectable (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isHurwitzDetectable_iff_exists_sub]
  rintro ⟨L, hL⟩
  rw [Matrix.mul_zero, sub_zero] at hL
  exact not_isHurwitzStable_one hL

/-- **Detectability failure non-uniqueness witness**: for `A = 1, B = 1, R = 1, Q = 0` on `Fin 2`,
both `0` and `(2 : ℝ) • 1` are positive semidefinite `IsContinuousARE` solutions, so uniqueness of
PSD `IsContinuousARE` solutions fails. -/
theorem exists_two_posSemidef_isContinuousARE_zero_fin_two :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 ∧
      IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
        ((2 : ℝ) • 1) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (2 : ℝ) • 1 ∧
      ¬ ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosSemidef ∧
          IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 P := by
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h 0 0)⟩⟩
  have hP2_psd : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    (PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  have hcare0 : IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 := by
    refine ⟨isSymm_zero, ?_⟩
    rw [careResidual_def]
    simp
  have hcare2 : IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ((2 : ℝ) • 1) := by
    refine ⟨isSymm_one.smul 2, ?_⟩
    rw [careResidual_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hne : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (2 : ℝ) • 1 := fun h ↦ by
    have h00 : (0 : ℝ) = 2 := by simpa using congr_fun₂ h 0 0
    norm_num at h00
  refine ⟨hnt, PosSemidef.zero, hP2_psd, hcare0, hcare2, hne, ?_⟩
  rintro ⟨P, -, huniq⟩
  have h0_eq : (0 : Matrix (Fin 2) (Fin 2) ℝ) = P := huniq 0 ⟨PosSemidef.zero, hcare0⟩
  have h2_eq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = P := huniq ((2 : ℝ) • 1) ⟨hP2_psd, hcare2⟩
  exact hne (h0_eq.trans h2_eq.symm)

/-- **Stabilizability failure sharpness witness**: `(1, 0)` on `Fin 2 × Fin 1` is not Hurwitz
stabilizable. -/
theorem not_isHurwitzStabilizable_one_zero_fin_two :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStabilizable (0 : Matrix (Fin 2) (Fin 1) ℝ) := by
  rw [isHurwitzStabilizable_iff]
  rintro ⟨K, hK⟩
  rw [Matrix.zero_mul, sub_zero] at hK
  exact not_isHurwitzStable_one hK

/-- **Stabilizability failure non-existence witness**: for `A = 1, B = 0, Q = 1, R = 1` on `Fin 2`,
no stabilizing CARE solution exists. -/
theorem not_exists_isStabilizingCARE_zero_input_fin_two :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      IsStabilizingCARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 P := by
  rintro ⟨P, hP⟩
  have hstab := (isStabilizingCARE_iff.mp hP).2
  rw [careClosedLoop_def, Matrix.zero_mul, sub_zero] at hstab
  exact not_isHurwitzStable_one hstab

end FinTwoWitnesses

end Matrix
