module

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.DiscreteH2.Transfer
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Optimization.Control.DiscreteH2.PinvSpectral
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.InvariantTube.QuadraticRiccati
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Discrete-Time LQR Semidefinite Program and DARE Equivalence

This module establishes the exact bridge between discrete-time infinite-horizon linear-quadratic
regulation (LQR), Stein-inequality semidefinite programs (SDPs), closed-loop $\mathcal{H}_2$
transfer norms, and the stabilizing discrete-time algebraic Riccati equation (DARE) over
$\mathbb{R}$, handling empty state or input index types (`IsEmpty n`, `IsEmpty m`) uniformly:

1. **Stein inequality stability and Gramian domination**: positive-definite Stein slack
   `steinLinearMap M P - Q₀ ≥ 0` implies Schur stability of `M` and Loewner domination of
   `steinSeries M Q₀` by `P`, with specialized closed-loop forms for `P - 1 ≥ 0` and
   `P - A_cl * P * A_clᵀ - 1 ≥ 0`.
2. **Discrete-time LQR SDP predicate and trace cost**: `PaperLib.Matrix.IsLqrSdpFeasible A B P K`
   certifying `P - 1 ≥ 0` and `P - (A + B * K) * P * (A + B * K)ᵀ - 1 ≥ 0`, together with the
   trace objective `PaperLib.Matrix.lqrTraceCost Q R P K = (Q * P + Kᵀ * R * K * P).trace`,
   nonnegativity, scaling, Gramian feasibility, and closed-loop stabilizability equivalence.
3. **DARE equivalence, global optimality, and uniqueness**: identification of the closed-loop
   $\mathcal{H}_2$ norm with `PaperLib.Matrix.lqrTraceCost` on controllability Gramians, Joseph
   completion-of-squares excess formula around a stabilizing DARE solution `X`, existence and
   uniqueness of stabilizing DARE solutions for `Q.PosDef`, global optimality and uniqueness of
   `(P⋆, K⋆)` for the LQR SDP and closed-loop $\mathcal{H}_2$ synthesis, and equivalence between
   nonemptiness of the LQR SDP feasible set and stabilizability of `(A, B)`.
4. **Concrete `Fin 2` witnesses**: the golden-ratio stabilizing LQR SDP witness on `Fin 2`
   and an unstabilizable empty-feasible-set witness `((2 : ℝ) • 1, 0)`.

## Main definitions

- `PaperLib.Matrix.IsLqrSdpFeasible`: feasibility predicate for the discrete-time LQR SDP.
- `PaperLib.Matrix.lqrTraceCost`: trace cost functional `(Q * P + Kᵀ * R * K * P).trace`.

## Main results

- `PaperLib.Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_posDef`,
  `PaperLib.Matrix.posSemidef_sub_steinSeries_of_posSemidef_steinLinearMap_sub`,
  `PaperLib.Matrix.posDef_of_one_sub_posSemidef`,
  `PaperLib.Matrix.isSchurStable_of_lyap_ineq_ge_one`.
- `PaperLib.Matrix.isLqrSdpFeasible_def`, `PaperLib.Matrix.isLqrSdpFeasible_iff`,
  `PaperLib.Matrix.IsLqrSdpFeasible.posDef`, `PaperLib.Matrix.IsLqrSdpFeasible.isSchurStable`,
  `PaperLib.Matrix.IsLqrSdpFeasible.posSemidef_sub_gramian`,
  `PaperLib.Matrix.isLqrSdpFeasible_gramian`, `PaperLib.Matrix.IsLqrSdpFeasible.smul`,
  `PaperLib.Matrix.lqrTraceCost_def`, `PaperLib.Matrix.lqrTraceCost_eq_trace_mul`,
  `PaperLib.Matrix.lqrTraceCost_nonneg`, `PaperLib.Matrix.lqrTraceCost_smul`,
  `PaperLib.Matrix.exists_isSchurStable_add_iff_isStabilizable`.
- `PaperLib.Matrix.discreteH2NormSq_closedLoop_eq_lqrTraceCost`,
  `PaperLib.Matrix.lqrTraceCost_eq_dare_add_excess`,
  `PaperLib.Matrix.isLqrSdpFeasible_isStabilizingDARE`,
  `PaperLib.Matrix.eq_of_lqrTraceCost_eq_dare`,
  `PaperLib.Matrix.isMinOn_lqrSdp_iff`,
  `PaperLib.Matrix.isMinOn_discreteH2NormSq_iff`,
  `PaperLib.Matrix.nonempty_isLqrSdpFeasible_iff_isStabilizable`,
  `PaperLib.Matrix.existsUnique_isMinOn_lqrSdp_of_nonempty`.
- `PaperLib.Matrix.not_nonempty_isLqrSdpFeasible_fin_two`.

## References

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, `doi:10.1137/1.9781611970777`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
- J. C. Willems, *Dissipative dynamical systems part I: General theory*, Arch. Rational Mech.
  Anal. 45 (1972), 321–351, `doi:10.1007/bf00276493`.
- J. C. Willems, *Dissipative dynamical systems part II: Linear systems with quadratic supply
  rates*, Arch. Rational Mech. Anal. 45 (1972), 352–393, `doi:10.1007/bf00276494`.
* Florian Dörfler, Pietro Tesi, Claudio De Persis, *On the Certainty-Equivalence Approach to
  Direct Data-Driven LQR Design*, arXiv:2109.06643 (2021) (source licensed under CC BY 4.0).

## Tags

discrete-time control, LQR, semidefinite programming, DARE, Stein inequality, Schur stability,
H2 norm
-/

public section

open Filter _root_.Matrix
open scoped Topology Matrix MatrixOrder

namespace PaperLib.Matrix

/-! ### 1. Stein inequality stability and Gramian domination -/

section SteinDomination

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `P` is positive semidefinite, `Q₀` is positive definite, and `steinLinearMap M P - Q₀` is
positive semidefinite, then `M` is Schur stable. -/
theorem isSchurStable_of_posSemidef_steinLinearMap_sub_posDef
    {M P Q₀ : Matrix n n ℝ} (hP : P.PosSemidef) (hQ₀ : Q₀.PosDef)
    (hsub : (steinLinearMap M P - Q₀).PosSemidef) :
    M.IsSchurStable := by
  by_cases hne : Nonempty n
  · let c : ℝ := hQ₀.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hc_pos : 0 < c := PosDef.eigenvalues₀_last_pos hQ₀
    have hc_le : (Q₀ - c • (1 : Matrix n n ℝ)).PosSemidef :=
      PosDef.eigenvalues₀_last_smul_one_le hQ₀
    let C : Matrix n n ℝ := √c • (1 : Matrix n n ℝ)
    have hCTC : Cᵀ * C = c • (1 : Matrix n n ℝ) := by
      rw [transpose_smul, transpose_one, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul,
        _root_.Matrix.one_mul, smul_smul, Real.mul_self_sqrt hc_pos.le]
    have hstein : (steinLinearMap M P - Cᵀ * C).PosSemidef := by
      have hdecomp : steinLinearMap M P - Cᵀ * C =
          (steinLinearMap M P - Q₀) + (Q₀ - c • (1 : Matrix n n ℝ)) := by
        rw [hCTC]
        abel
      rw [hdecomp]
      exact hsub.add hc_le
    have hdet : IsDetectable M C := by
      rw [isDetectable_iff]
      refine ⟨(√c)⁻¹ • M, ?_⟩
      have hsqrt_ne : √c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
      have hLC : ((√c)⁻¹ • M) * C = M := by
        dsimp only [C]
        rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, smul_smul,
          inv_mul_cancel₀ hsqrt_ne, one_smul]
      rw [hLC, sub_self]
      exact isSchurStable_zero
    exact isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable hP hstein hdet
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact isSchurStable_of_isEmpty M

/-- If `M` is Schur stable and `steinLinearMap M P - Q₀` is positive semidefinite, then
`P - steinSeries M Q₀` is positive semidefinite. -/
theorem posSemidef_sub_steinSeries_of_posSemidef_steinLinearMap_sub
    {M P Q₀ : Matrix n n ℝ} (hM : M.IsSchurStable)
    (hsub : (steinLinearMap M P - Q₀).PosSemidef) :
    (P - steinSeries M Q₀).PosSemidef := by
  have hmap : steinLinearMap M (P - steinSeries M Q₀) = steinLinearMap M P - Q₀ := by
    rw [map_sub, hM.steinLinearMap_steinSeries Q₀]
  have heq : P - steinSeries M Q₀ = steinSeries M (steinLinearMap M P - Q₀) :=
    hM.eq_steinSeries_of_steinLinearMap_eq hmap
  rw [heq]
  exact hM.posSemidef_steinSeries hsub

omit [Fintype n] in
/-- If `(P - 1).PosSemidef`, then `P.PosDef`. -/
theorem posDef_of_one_sub_posSemidef {P : Matrix n n ℝ} (hP : (P - 1).PosSemidef) :
    P.PosDef :=
  posDef_of_posDef_of_posSemidef_sub PosDef.one hP

/-- If `(P - 1).PosSemidef` and `(P - A_cl * P * A_clᵀ - 1).PosSemidef`, then `A_cl` is Schur
stable and `P` dominates the closed-loop controllability Gramian `steinSeries A_clᵀ 1` in the
Loewner order. -/
theorem isSchurStable_of_lyap_ineq_ge_one {A_cl P : Matrix n n ℝ}
    (hP : (P - 1).PosSemidef)
    (hineq : (P - A_cl * P * A_clᵀ - 1).PosSemidef) :
    A_cl.IsSchurStable ∧ (P - steinSeries A_clᵀ 1).PosSemidef := by
  have hP_pos : P.PosDef := posDef_of_one_sub_posSemidef hP
  have hstein : (steinLinearMap A_clᵀ P - 1).PosSemidef := by
    simpa only [steinLinearMap_apply, transpose_transpose] using hineq
  have hAt : A_clᵀ.IsSchurStable :=
    isSchurStable_of_posSemidef_steinLinearMap_sub_posDef hP_pos.posSemidef PosDef.one hstein
  exact ⟨isSchurStable_transpose_iff.mp hAt,
    posSemidef_sub_steinSeries_of_posSemidef_steinLinearMap_sub hAt hstein⟩

end SteinDomination

/-! ### 2. Discrete-time LQR SDP predicate and trace cost -/

section LqrSdpDefs

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Feasibility predicate for the discrete-time LQR semidefinite program: a pair `(P, K)` is
feasible for `(A, B)` if `P ≥ 1` and `P - (A + B * K) * P * (A + B * K)ᵀ ≥ 1` in the Loewner
order. -/
def IsLqrSdpFeasible (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ)
    (K : Matrix m n ℝ) : Prop :=
  (P - 1).PosSemidef ∧ (P - (A + B * K) * P * (A + B * K)ᵀ - 1).PosSemidef

/-- Definitional unfolding of `PaperLib.Matrix.IsLqrSdpFeasible`. -/
theorem isLqrSdpFeasible_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ)
    (K : Matrix m n ℝ) :
    IsLqrSdpFeasible A B P K =
      ((P - 1).PosSemidef ∧ (P - (A + B * K) * P * (A + B * K)ᵀ - 1).PosSemidef) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsLqrSdpFeasible`: `P - 1` and
`P - (A + B * K) * P * (A + B * K)ᵀ - 1` are positive semidefinite. -/
@[grind =]
theorem isLqrSdpFeasible_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    {K : Matrix m n ℝ} :
    IsLqrSdpFeasible A B P K ↔
      (P - 1).PosSemidef ∧ (P - (A + B * K) * P * (A + B * K)ᵀ - 1).PosSemidef := by
  rfl

/-- Every LQR-SDP feasible certificate `P` is positive definite. -/
theorem IsLqrSdpFeasible.posDef {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsLqrSdpFeasible A B P K) :
    P.PosDef :=
  posDef_of_one_sub_posSemidef (isLqrSdpFeasible_iff.mp h).1

/-- Every LQR-SDP feasible pair `(P, K)` has Schur-stable closed-loop matrix `A + B * K`. -/
theorem IsLqrSdpFeasible.isSchurStable {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsLqrSdpFeasible A B P K) :
    (A + B * K).IsSchurStable :=
  let ⟨h1, h2⟩ := isLqrSdpFeasible_iff.mp h
  (isSchurStable_of_lyap_ineq_ge_one h1 h2).1

/-- Every LQR-SDP feasible certificate `P` dominates the closed-loop controllability Gramian
`steinSeries (A + B * K)ᵀ 1` in the Loewner order. -/
theorem IsLqrSdpFeasible.posSemidef_sub_gramian {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {P : Matrix n n ℝ} {K : Matrix m n ℝ} (h : IsLqrSdpFeasible A B P K) :
    (P - steinSeries (A + B * K)ᵀ 1).PosSemidef :=
  let ⟨h1, h2⟩ := isLqrSdpFeasible_iff.mp h
  (isSchurStable_of_lyap_ineq_ge_one h1 h2).2

/-- Whenever `A + B * K` is Schur stable, the controllability Gramian `steinSeries (A + B * K)ᵀ 1`
together with `K` is LQR-SDP feasible. -/
theorem isLqrSdpFeasible_gramian {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    (hK : (A + B * K).IsSchurStable) :
    IsLqrSdpFeasible A B (steinSeries (A + B * K)ᵀ 1) K := by
  rw [isLqrSdpFeasible_iff]
  refine ⟨hK.transpose.posSemidef_steinSeries_sub_self PosDef.one.posSemidef, ?_⟩
  have hstein := hK.transpose.steinLinearMap_steinSeries (1 : Matrix n n ℝ)
  rw [steinLinearMap_apply, transpose_transpose] at hstein
  rw [hstein, sub_self]
  exact PosSemidef.zero

/-- Positive scaling by `c ≥ 1` preserves LQR-SDP feasibility. -/
theorem IsLqrSdpFeasible.smul {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    {K : Matrix m n ℝ} {c : ℝ} (hc : 1 ≤ c) (h : IsLqrSdpFeasible A B P K) :
    IsLqrSdpFeasible A B (c • P) K := by
  rw [isLqrSdpFeasible_iff] at h ⊢
  rcases h with ⟨hP1, hP2⟩
  have hc0 : 0 ≤ c := by linarith
  have h1 : c • P - 1 = c • (P - 1) + (c - 1) • (1 : Matrix n n ℝ) := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have h2 : c • P - (A + B * K) * (c • P) * (A + B * K)ᵀ - 1 =
      c • (P - (A + B * K) * P * (A + B * K)ᵀ - 1) + (c - 1) • (1 : Matrix n n ℝ) := by
    rw [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul, smul_sub, smul_sub, sub_smul, one_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (hP1.smul hc0).add (PosSemidef.one.smul (sub_nonneg.mpr hc))
  · rw [h2]
    exact (hP2.smul hc0).add (PosSemidef.one.smul (sub_nonneg.mpr hc))

/-- Stabilizability of `(A, B)` is equivalent to existence of a feedback matrix `K` making
`A + B * K` Schur stable. -/
theorem exists_isSchurStable_add_iff_isStabilizable {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (∃ K : Matrix m n ℝ, (A + B * K).IsSchurStable) ↔ IsStabilizable A B := by
  rw [isStabilizable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨-K, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨-K, ?_⟩⟩
  · simpa [_root_.Matrix.mul_neg, sub_neg_eq_add] using hK
  · simpa [_root_.Matrix.mul_neg, ← sub_eq_add_neg] using hK

/-- The LQR SDP feasible set for `(A, B)` is nonempty if and only if `(A, B)` is stabilizable. -/
theorem nonempty_isLqrSdpFeasible_iff_isStabilizable {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (∃ P K, IsLqrSdpFeasible A B P K) ↔ IsStabilizable A B := by
  rw [← exists_isSchurStable_add_iff_isStabilizable]
  refine ⟨fun ⟨_, K, h⟩ ↦ ⟨K, h.isSchurStable⟩, fun ⟨K, hK⟩ ↦ ?_⟩
  exact ⟨steinSeries (A + B * K)ᵀ 1, K, isLqrSdpFeasible_gramian hK⟩

end LqrSdpDefs

section LqrTraceCost

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Trace cost functional `(Q * P + Kᵀ * R * K * P).trace` of the discrete-time LQR SDP. -/
def lqrTraceCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (K : Matrix m n ℝ) : ℝ :=
  (Q * P + Kᵀ * R * K * P).trace

/-- Definitional unfolding of `PaperLib.Matrix.lqrTraceCost`. -/
theorem lqrTraceCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (K : Matrix m n ℝ) :
    lqrTraceCost Q R P K = (Q * P + Kᵀ * R * K * P).trace := by
  rfl

/-- Factored form `lqrTraceCost Q R P K = ((Q + Kᵀ * R * K) * P).trace`. -/
theorem lqrTraceCost_eq_trace_mul (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (K : Matrix m n ℝ) :
    lqrTraceCost Q R P K = ((Q + Kᵀ * R * K) * P).trace := by
  rw [lqrTraceCost_def, _root_.Matrix.add_mul, trace_add]

/-- Nonnegativity of `PaperLib.Matrix.lqrTraceCost` when `Q`, `R`, and `P` are positive
semidefinite. -/
theorem lqrTraceCost_nonneg {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (K : Matrix m n ℝ) (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ lqrTraceCost Q R P K := by
  rw [lqrTraceCost_eq_trace_mul]
  have hKRK : (Kᵀ * R * K).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hR.conjTranspose_mul_mul_same K
  exact (hQ.add hKRK).trace_mul_nonneg hP

/-- Linearity of `PaperLib.Matrix.lqrTraceCost` under scalar multiplication of `P`. -/
@[simp, grind =]
theorem lqrTraceCost_smul (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ℝ) (P : Matrix n n ℝ)
    (K : Matrix m n ℝ) :
    lqrTraceCost Q R (c • P) K = c * lqrTraceCost Q R P K := by
  rw [lqrTraceCost_def, lqrTraceCost_def, _root_.Matrix.mul_smul, _root_.Matrix.mul_smul,
    ← smul_add, trace_smul, smul_eq_mul]

end LqrTraceCost

/-! ### 3. DARE equivalence, global optimality, and uniqueness -/

section DareEquivalence

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma posSemidef_transpose_mul_mul_real {k l : Type*} [Fintype l]
    (M : Matrix l k ℝ) {S : Matrix l l ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M
end DareEquivalence

section H2CostBridge

local instance instNonUnitalCFCMatrixReal {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Along any Schur-stable closed-loop gain `K` with controllability Gramian
`P = steinSeries (A + B * K)ᵀ 1`, the squared $\mathcal{H}_2$ norm of the closed-loop transfer
matrix from isotropic unit disturbance input `1` to performance output
`fromRows (CFC.sqrt Q) (CFC.sqrt R * K)` equals `lqrTraceCost Q R P K`. -/
theorem discreteH2NormSq_closedLoop_eq_lqrTraceCost {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hK : (A + B * K).IsSchurStable)
    (hP : P = steinSeries (A + B * K)ᵀ 1) :
    discreteH2NormSq (A + B * K) (1 : Matrix n n ℝ) (fromRows (CFC.sqrt Q) (CFC.sqrt R * K)) =
      lqrTraceCost Q R P K := by
  let CK : Matrix (n ⊕ m) n ℝ := fromRows (CFC.sqrt Q) (CFC.sqrt R * K)
  have hQ_sqrt : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have h := hQ.posSemidef.sqrt_mul_transpose_sqrt
    have hsymm : (CFC.sqrt Q).IsSymm := by
      rw [← isHermitian_iff_isSymm]
      exact (_root_.Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian
    simpa only [hsymm.eq] using h
  have hR_sqrt : (CFC.sqrt R)ᵀ * CFC.sqrt R = R := by
    have h := hR.posSemidef.sqrt_mul_transpose_sqrt
    have hsymm : (CFC.sqrt R).IsSymm := by
      rw [← isHermitian_iff_isSymm]
      exact (_root_.Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian
    simpa only [hsymm.eq] using h
  have hCK : CKᵀ * CK = Q + Kᵀ * R * K := by
    dsimp only [CK]
    rw [transpose_fromRows, fromCols_mul_fromRows, hQ_sqrt, transpose_mul,
      _root_.Matrix.mul_assoc Kᵀ, ← _root_.Matrix.mul_assoc (CFC.sqrt R)ᵀ, hR_sqrt,
      ← _root_.Matrix.mul_assoc]
  rw [IsSchurStable.discreteH2NormSq_eq_trace_mul_steinSeries_transpose hK (1 : Matrix n n ℝ) CK,
    transpose_one, _root_.Matrix.mul_one, ← hP, hCK, lqrTraceCost_eq_trace_mul]

end H2CostBridge

section DareEquivalence

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **DARE completion-of-squares cost gap identity**: for `Q.PosSemidef`, `R.PosDef`, any
stabilizing DARE solution `X`, and any Schur-stable closed-loop gain `K` with Gramian
`P = steinSeries (A + B * K)ᵀ 1`,
`lqrTraceCost Q R P K = X.trace +`
`((K + lqrGain A B R X)ᵀ * lqrControlHessian B R X * (K + lqrGain A B R X) * P).trace`. -/
theorem lqrTraceCost_eq_dare_add_excess {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X P : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hX : IsStabilizingDARE A B Q R X)
    (hK : (A + B * K).IsSchurStable) (hP : P = steinSeries (A + B * K)ᵀ 1) :
    lqrTraceCost Q R P K =
      X.trace +
        ((K + lqrGain A B R X)ᵀ * lqrControlHessian B R X * (K + lqrGain A B R X) * P).trace := by
  obtain ⟨hX_psd, hdare, -⟩ := isStabilizingDARE_iff.mp hX
  let A_cl : Matrix n n ℝ := A + B * K
  let Ktil : Matrix m n ℝ := -K
  have hA_cl_eq : A - B * Ktil = A_cl := by
    dsimp only [Ktil, A_cl]
    rw [_root_.Matrix.mul_neg, sub_neg_eq_add]
  have hj := lqr_matrix_joseph_completion_of_squares A B hQ hR hX_psd Ktil
  rw [hdare, hA_cl_eq] at hj
  have hKtil_T : Ktilᵀ * R * Ktil = Kᵀ * R * K := by
    simp only [Ktil, transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg]
  have hKdiff : Ktil - lqrGain A B R X = -(K + lqrGain A B R X) := by
    dsimp only [Ktil]
    abel
  rw [hKtil_T, hKdiff, transpose_neg] at hj
  simp only [_root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg] at hj
  let E : Matrix n n ℝ :=
    (K + lqrGain A B R X)ᵀ * lqrControlHessian B R X * (K + lqrGain A B R X)
  have hE_eq : Q + Kᵀ * R * K = steinLinearMap A_cl X + E := by
    rw [steinLinearMap_apply]
    dsimp only [E]
    calc Q + Kᵀ * R * K = (Q + Kᵀ * R * K + A_clᵀ * X * A_cl) - A_clᵀ * X * A_cl := by abel
      _ = X - A_clᵀ * X * A_cl + E := by rw [hj]; dsimp only [E]; abel
  have htrace_stein : (steinLinearMap A_cl X * P).trace = X.trace := by
    have hcyc : (A_clᵀ * X * A_cl * P).trace = (X * (A_cl * P * A_clᵀ)).trace := by
      rw [_root_.Matrix.mul_assoc A_clᵀ X A_cl, _root_.Matrix.mul_assoc A_clᵀ (X * A_cl) P,
        trace_mul_comm A_clᵀ (X * A_cl * P), _root_.Matrix.mul_assoc X A_cl P,
        _root_.Matrix.mul_assoc X (A_cl * P) A_clᵀ]
    rw [steinLinearMap_apply, _root_.Matrix.sub_mul, trace_sub, hcyc, ← trace_sub,
      ← _root_.Matrix.mul_sub, hP]
    have hstein1 := hK.transpose.steinLinearMap_steinSeries (1 : Matrix n n ℝ)
    rw [steinLinearMap_apply, transpose_transpose] at hstein1
    rw [hstein1, _root_.Matrix.mul_one]
  rw [lqrTraceCost_eq_trace_mul, hE_eq, _root_.Matrix.add_mul, trace_add, htrace_stein]

/-- Every stabilizing DARE solution `X` yields an LQR-SDP feasible pair `(P⋆, K⋆)` with
`K⋆ = -lqrGain A B R X` and `P⋆ = steinSeries (A + B * K⋆)ᵀ 1` achieving
`lqrTraceCost Q R P⋆ K⋆ = X.trace`. -/
theorem isLqrSdpFeasible_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hX : IsStabilizingDARE A B Q R X) :
    let Kstar : Matrix m n ℝ := -lqrGain A B R X
    let Pstar : Matrix n n ℝ := steinSeries (A + B * Kstar)ᵀ 1
    IsLqrSdpFeasible A B Pstar Kstar ∧ lqrTraceCost Q R Pstar Kstar = X.trace := by
  intro Kstar Pstar
  obtain ⟨-, -, hA_stab⟩ := isStabilizingDARE_iff.mp hX
  have hK_stab : (A + B * Kstar).IsSchurStable := by
    simpa only [Kstar, _root_.Matrix.mul_neg, ← sub_eq_add_neg] using hA_stab
  have hfeas : IsLqrSdpFeasible A B Pstar Kstar := isLqrSdpFeasible_gramian hK_stab
  have hcost := lqrTraceCost_eq_dare_add_excess hQ hR hX hK_stab (P := Pstar) rfl
  have hzero : Kstar + lqrGain A B R X = 0 := by simp [Kstar]
  rw [hzero, transpose_zero, _root_.Matrix.zero_mul, _root_.Matrix.zero_mul,
    _root_.Matrix.zero_mul, trace_zero, add_zero] at hcost
  exact ⟨hfeas, hcost⟩

private lemma posSemidef_sub_gramian_mul_trace_gap {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X P : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hX : IsStabilizingDARE A B Q R X)
    (hfeas : IsLqrSdpFeasible A B P K) :
    let PK := steinSeries (A + B * K)ᵀ 1
    let S := lqrControlHessian B R X
    lqrTraceCost Q R P K - X.trace =
      ((Q + Kᵀ * R * K) * (P - PK)).trace +
        ((K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X) * PK).trace ∧
      0 ≤ ((Q + Kᵀ * R * K) * (P - PK)).trace ∧
      0 ≤ ((K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X) * PK).trace := by
  intro PK S
  have hK_stab : (A + B * K).IsSchurStable := hfeas.isSchurStable
  have hP_dom : (P - PK).PosSemidef := hfeas.posSemidef_sub_gramian
  have hPK_psd : PK.PosSemidef := hK_stab.transpose.posSemidef_steinSeries PosDef.one.posSemidef
  have hX_psd : X.PosSemidef := (isStabilizingDARE_iff.mp hX).1
  have hS_pos : S.PosDef := posDef_lqrControlHessian B hR hX_psd
  have hQKRK_psd : (Q + Kᵀ * R * K).PosSemidef :=
    hQ.add (posSemidef_transpose_mul_mul_real K hR.posSemidef)
  have hE_psd : ((K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X)).PosSemidef :=
    posSemidef_transpose_mul_mul_real (K + lqrGain A B R X) hS_pos.posSemidef
  have hsplit : lqrTraceCost Q R P K =
      ((Q + Kᵀ * R * K) * (P - PK)).trace + lqrTraceCost Q R PK K := by
    rw [lqrTraceCost_eq_trace_mul, lqrTraceCost_eq_trace_mul, _root_.Matrix.mul_sub, trace_sub]
    ring
  have hexcess := lqrTraceCost_eq_dare_add_excess hQ hR hX hK_stab (P := PK) rfl
  refine ⟨?_, hQKRK_psd.trace_mul_nonneg hP_dom, hE_psd.trace_mul_nonneg hPK_psd⟩
  linarith

/-- **DARE lower bound and equality characterization for the LQR SDP**: for `Q.PosDef`,
`R.PosDef`, a stabilizing DARE solution `X`, and any LQR-SDP feasible pair `(P, K)`, we have
`X.trace ≤ lqrTraceCost Q R P K`, with equality if and only if
`P = steinSeries (A + B * (-lqrGain A B R X))ᵀ 1` and `K = -lqrGain A B R X`. -/
theorem eq_of_lqrTraceCost_eq_dare {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X P : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsStabilizingDARE A B Q R X)
    (hfeas : IsLqrSdpFeasible A B P K) :
    X.trace ≤ lqrTraceCost Q R P K ∧
      (lqrTraceCost Q R P K = X.trace ↔
        P = steinSeries (A + B * (-lqrGain A B R X))ᵀ 1 ∧ K = -lqrGain A B R X) := by
  let PK := steinSeries (A + B * K)ᵀ 1
  let S := lqrControlHessian B R X
  obtain ⟨hgap, h1_nn, h2_nn⟩ :=
    posSemidef_sub_gramian_mul_trace_gap hQ.posSemidef hR hX hfeas
  have hle : X.trace ≤ lqrTraceCost Q R P K := by linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨hP_eq, hK_eq⟩ ↦ ?_⟩⟩
  · have h1_zero : ((Q + Kᵀ * R * K) * (P - PK)).trace = 0 := by linarith
    have h2_zero : ((K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X) * PK).trace = 0 := by
      linarith
    have hX_psd : X.PosSemidef := (isStabilizingDARE_iff.mp hX).1
    have hS_pos : S.PosDef := posDef_lqrControlHessian B hR hX_psd
    have hE_psd : ((K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X)).PosSemidef :=
      posSemidef_transpose_mul_mul_real (K + lqrGain A B R X) hS_pos.posSemidef
    have hPK_pos : PK.PosDef := hfeas.isSchurStable.transpose.posDef_steinSeries PosDef.one
    have hE_PK_zero : ((K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X)) * PK = 0 :=
      (hE_psd.trace_mul_eq_zero_iff hPK_pos.posSemidef).mp h2_zero
    have hPK_det : IsUnit PK.det := (isUnit_iff_isUnit_det PK).mp hPK_pos.isUnit
    have hE_zero : (K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X) = 0 := by
      calc (K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X)
          = ((K + lqrGain A B R X)ᵀ * S * (K + lqrGain A B R X) * PK) * PK⁻¹ := by
            rw [_root_.Matrix.mul_assoc _ PK PK⁻¹, _root_.Matrix.mul_nonsing_inv PK hPK_det,
              _root_.Matrix.mul_one]
        _ = 0 := by rw [hE_PK_zero, _root_.Matrix.zero_mul]
    have hK_eq : K = -lqrGain A B R X := by
      have hquad : ∀ x : n → ℝ,
          ((K + lqrGain A B R X) *ᵥ x) ⬝ᵥ (S *ᵥ ((K + lqrGain A B R X) *ᵥ x)) = 0 := by
        intro x
        have hx := congrArg (fun M : Matrix n n ℝ ↦ x ⬝ᵥ (M *ᵥ x)) hE_zero
        rw [_root_.Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec x (K + lqrGain A B R X)ᵀ _, vecMul_transpose,
          zero_mulVec, dotProduct_zero] at hx
        exact hx
      have hcol : ∀ j : n, (K + lqrGain A B R X) *ᵥ (Pi.single j (1 : ℝ)) = 0 := fun j ↦ by
        have hSv : S *ᵥ ((K + lqrGain A B R X) *ᵥ Pi.single j 1) = 0 :=
          hS_pos.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hquad (Pi.single j 1))
        exact hS_pos.mulVec_injective (by simpa using hSv)
      have hKadd_zero : K + lqrGain A B R X = 0 := by
        ext i j
        have h := congrFun (hcol j) i
        simpa [mulVec_single] using h
      exact eq_neg_of_add_eq_zero_left hKadd_zero
    have hM_pos : (Q + Kᵀ * R * K).PosDef :=
      hQ.add_posSemidef (posSemidef_transpose_mul_mul_real K hR.posSemidef)
    have hM_P_zero : (Q + Kᵀ * R * K) * (P - PK) = 0 :=
      (hM_pos.posSemidef.trace_mul_eq_zero_iff hfeas.posSemidef_sub_gramian).mp h1_zero
    have hM_det : IsUnit (Q + Kᵀ * R * K).det :=
      (isUnit_iff_isUnit_det (Q + Kᵀ * R * K)).mp hM_pos.isUnit
    have hP_sub : P - PK = 0 := by
      calc P - PK = (Q + Kᵀ * R * K)⁻¹ * ((Q + Kᵀ * R * K) * (P - PK)) := by
            rw [← _root_.Matrix.mul_assoc, _root_.Matrix.nonsing_inv_mul _ hM_det,
              _root_.Matrix.one_mul]
        _ = 0 := by rw [hM_P_zero, _root_.Matrix.mul_zero]
    have hP_eq_PK : P = PK := sub_eq_zero.mp hP_sub
    refine ⟨?_, hK_eq⟩
    rw [hP_eq_PK]
    dsimp only [PK]
    rw [hK_eq]
  · rw [hP_eq, hK_eq]
    exact (isLqrSdpFeasible_isStabilizingDARE hQ.posSemidef hR hX).2

/-- **Global optimality characterization for the LQR SDP**: for `Q.PosDef`, `R.PosDef`, and a
stabilizing DARE solution `X`, a pair `(P, K)` is LQR-SDP feasible and minimizes `lqrTraceCost Q R`
over `{x | IsLqrSdpFeasible A B x.1 x.2}` if and only if
`P = steinSeries (A + B * (-lqrGain A B R X))ᵀ 1` and `K = -lqrGain A B R X`. -/
theorem isMinOn_lqrSdp_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X P : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsStabilizingDARE A B Q R X) :
    (IsLqrSdpFeasible A B P K ∧
      IsMinOn (fun x : Matrix n n ℝ × Matrix m n ℝ ↦ lqrTraceCost Q R x.1 x.2)
        {x | IsLqrSdpFeasible A B x.1 x.2} (P, K)) ↔
      P = steinSeries (A + B * (-lqrGain A B R X))ᵀ 1 ∧ K = -lqrGain A B R X := by
  obtain ⟨hfeas_star, hcost_star⟩ := isLqrSdpFeasible_isStabilizingDARE hQ.posSemidef hR hX
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨hP, hK⟩ ↦ ?_⟩
  · have hle_star : lqrTraceCost Q R P K ≤ X.trace := by
      have h := hmin (show (steinSeries (A + B * (-lqrGain A B R X))ᵀ 1, -lqrGain A B R X) ∈
        {x | IsLqrSdpFeasible A B x.1 x.2} from hfeas_star)
      change lqrTraceCost Q R P K ≤ lqrTraceCost Q R _ _ at h
      rwa [hcost_star] at h
    have heq_star : lqrTraceCost Q R P K = X.trace :=
      le_antisymm hle_star (eq_of_lqrTraceCost_eq_dare hQ hR hX hfeas).1
    exact (eq_of_lqrTraceCost_eq_dare hQ hR hX hfeas).2.mp heq_star
  · subst hP hK
    refine ⟨hfeas_star, fun x hx ↦ ?_⟩
    change lqrTraceCost Q R _ _ ≤ lqrTraceCost Q R x.1 x.2
    rw [hcost_star]
    exact (eq_of_lqrTraceCost_eq_dare hQ hR hX hx).1

/-- **Global optimality characterization for closed-loop $\mathcal{H}_2$ state-feedback synthesis**:
for `Q.PosDef`, `R.PosDef`, and a stabilizing DARE solution `X`, a gain `K` is stabilizing and
minimizes `K' ↦ discreteH2NormSq (A + B * K') 1 (fromRows (CFC.sqrt Q) (CFC.sqrt R * K'))` over
`{K' | (A + B * K').IsSchurStable}` if and only if `K = -lqrGain A B R X`. -/
theorem isMinOn_discreteH2NormSq_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsStabilizingDARE A B Q R X) :
    ((A + B * K).IsSchurStable ∧
      IsMinOn
        (fun K' : Matrix m n ℝ ↦
          discreteH2NormSq (A + B * K') (1 : Matrix n n ℝ)
            (fromRows (CFC.sqrt Q) (CFC.sqrt R * K')))
        {K' | (A + B * K').IsSchurStable} K) ↔
      K = -lqrGain A B R X := by
  let Kstar : Matrix m n ℝ := -lqrGain A B R X
  let Pstar : Matrix n n ℝ := steinSeries (A + B * Kstar)ᵀ 1
  obtain ⟨-, -, hA_stab⟩ := isStabilizingDARE_iff.mp hX
  have hKstar_stab : (A + B * Kstar).IsSchurStable := by
    simpa only [Kstar, _root_.Matrix.mul_neg, ← sub_eq_add_neg] using hA_stab
  have hcost_star : lqrTraceCost Q R Pstar Kstar = X.trace :=
    (isLqrSdpFeasible_isStabilizingDARE hQ.posSemidef hR hX).2
  have hh2_star :
      discreteH2NormSq (A + B * Kstar) (1 : Matrix n n ℝ)
          (fromRows (CFC.sqrt Q) (CFC.sqrt R * Kstar)) = X.trace := by
    rw [discreteH2NormSq_closedLoop_eq_lqrTraceCost (P := Pstar) hQ hR hKstar_stab rfl, hcost_star]
  refine ⟨fun ⟨hK_stab, hmin⟩ ↦ ?_, fun hK ↦ ?_⟩
  · have hh2_le :
        discreteH2NormSq (A + B * K) (1 : Matrix n n ℝ)
            (fromRows (CFC.sqrt Q) (CFC.sqrt R * K)) ≤ X.trace := by
      have h := hmin hKstar_stab
      change discreteH2NormSq (A + B * K) (1 : Matrix n n ℝ)
          (fromRows (CFC.sqrt Q) (CFC.sqrt R * K)) ≤
        discreteH2NormSq (A + B * Kstar) (1 : Matrix n n ℝ)
          (fromRows (CFC.sqrt Q) (CFC.sqrt R * Kstar)) at h
      rwa [hh2_star] at h
    let PK : Matrix n n ℝ := steinSeries (A + B * K)ᵀ 1
    have hPK_cost_eq :
        lqrTraceCost Q R PK K =
          discreteH2NormSq (A + B * K) (1 : Matrix n n ℝ)
            (fromRows (CFC.sqrt Q) (CFC.sqrt R * K)) :=
      (discreteH2NormSq_closedLoop_eq_lqrTraceCost (P := PK) hQ hR hK_stab rfl).symm
    have hfeas_K : IsLqrSdpFeasible A B PK K := isLqrSdpFeasible_gramian hK_stab
    have hge : X.trace ≤ lqrTraceCost Q R PK K :=
      (eq_of_lqrTraceCost_eq_dare hQ hR hX hfeas_K).1
    have heq : lqrTraceCost Q R PK K = X.trace := le_antisymm (hPK_cost_eq ▸ hh2_le) hge
    exact ((eq_of_lqrTraceCost_eq_dare hQ hR hX hfeas_K).2.mp heq).2
  · rw [hK]
    refine ⟨hKstar_stab, fun K' hK' ↦ ?_⟩
    change discreteH2NormSq (A + B * Kstar) (1 : Matrix n n ℝ)
        (fromRows (CFC.sqrt Q) (CFC.sqrt R * Kstar)) ≤
      discreteH2NormSq (A + B * K') (1 : Matrix n n ℝ) (fromRows (CFC.sqrt Q) (CFC.sqrt R * K'))
    rw [hh2_star, discreteH2NormSq_closedLoop_eq_lqrTraceCost
      (P := steinSeries (A + B * K')ᵀ 1) hQ hR hK' rfl]
    exact (eq_of_lqrTraceCost_eq_dare hQ hR hX (isLqrSdpFeasible_gramian hK')).1

omit [DecidableEq m] in
/-- Whenever the LQR SDP feasible set for `(A, B)` is nonempty and `Q.PosDef`, `R.PosDef`, there
exists a unique feasible global minimizer `(P, K)`, and any feasible global minimizer satisfies
`IsLqrSdpFeasible A B P K`, `(A + B * K).IsSchurStable`, and `P = steinSeries (A + B * K)ᵀ 1`. -/
theorem existsUnique_isMinOn_lqrSdp_of_nonempty {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hne : ∃ P₀ K₀, IsLqrSdpFeasible A B P₀ K₀) (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃! p : Matrix n n ℝ × Matrix m n ℝ,
      IsLqrSdpFeasible A B p.1 p.2 ∧
        IsMinOn (fun x : Matrix n n ℝ × Matrix m n ℝ ↦ lqrTraceCost Q R x.1 x.2)
          {x | IsLqrSdpFeasible A B x.1 x.2} p) ∧
      ∀ P K, IsLqrSdpFeasible A B P K →
        IsMinOn (fun x : Matrix n n ℝ × Matrix m n ℝ ↦ lqrTraceCost Q R x.1 x.2)
          {x | IsLqrSdpFeasible A B x.1 x.2} (P, K) →
        IsLqrSdpFeasible A B P K ∧ (A + B * K).IsSchurStable ∧
          P = steinSeries (A + B * K)ᵀ 1 := by
  classical
  have hstab : IsStabilizable A B := nonempty_isLqrSdpFeasible_iff_isStabilizable.mp hne
  obtain ⟨X, hX, -⟩ := existsUnique_isStabilizingDARE_of_posDef hQ hR hstab
  let Kstar : Matrix m n ℝ := -lqrGain A B R X
  let Pstar : Matrix n n ℝ := steinSeries (A + B * Kstar)ᵀ 1
  refine ⟨⟨(Pstar, Kstar), (isMinOn_lqrSdp_iff hQ hR hX).mpr ⟨rfl, rfl⟩, fun p hp ↦ ?_⟩, ?_⟩
  · rcases p with ⟨P, K⟩
    obtain ⟨hP, hK⟩ := (isMinOn_lqrSdp_iff hQ hR hX).mp hp
    exact Prod.ext hP hK
  · intro P K hfeas hmin
    obtain ⟨hP, hK⟩ := (isMinOn_lqrSdp_iff hQ hR hX).mp ⟨hfeas, hmin⟩
    refine ⟨hfeas, hfeas.isSchurStable, ?_⟩
    rw [hP, hK]

end DareEquivalence

/-! ### 4. Concrete `Fin 2` witnesses -/

section FinTwoWitnesses

/-- **Golden-ratio stabilizable LQR SDP witness on `Fin 2`**: for `(A, B, Q, R) = (1, 1, 1, 1)`,
let `φ = (1 + √5) / 2`. Then `P_dare = φ • 1` is the stabilizing DARE solution, `K⋆ = (1 - φ) • 1`
and `P⋆ = ((5 + 3 * √5) / 10) • 1` form the unique feasible LQR SDP minimizer with optimal cost
`2 * φ`, while the deadbeat pair `(1, -1)` is feasible with strictly larger cost `4 > 2 * φ` and the
scaled certificate `(2 • P⋆, K⋆)` is feasible with cost `4 * φ > 2 * φ`. -/
private theorem lqrSdp_goldenRatio_fin_two_witness :
    let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let φ : ℝ := (1 + √5) / 2
    let P_dare : Matrix (Fin 2) (Fin 2) ℝ := φ • One2
    let Kstar : Matrix (Fin 2) (Fin 2) ℝ := (1 - φ) • One2
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := ((5 + 3 * √5) / 10) • One2
    IsStabilizingDARE One2 One2 One2 One2 P_dare ∧
      Kstar = -lqrGain One2 One2 One2 P_dare ∧
      Pstar = steinSeries (One2 + One2 * Kstar)ᵀ 1 ∧
      IsLqrSdpFeasible One2 One2 Pstar Kstar ∧
      lqrTraceCost One2 One2 Pstar Kstar = 2 * φ ∧
      (∀ P K, (IsLqrSdpFeasible One2 One2 P K ∧
        IsMinOn (fun x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
            lqrTraceCost One2 One2 x.1 x.2)
          {x | IsLqrSdpFeasible One2 One2 x.1 x.2} (P, K)) ↔
        P = Pstar ∧ K = Kstar) ∧
      IsLqrSdpFeasible One2 One2 One2 (-One2) ∧
      lqrTraceCost One2 One2 One2 (-One2) = 4 ∧
      2 * φ < 4 ∧
      IsLqrSdpFeasible One2 One2 ((2 : ℝ) • Pstar) Kstar ∧
      lqrTraceCost One2 One2 ((2 : ℝ) • Pstar) Kstar = 4 * φ := by
  intro One2 φ P_dare Kstar Pstar
  have hsqrt_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith
  have h1φ_ne : 1 + φ ≠ 0 := by
    have hpos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
    dsimp only [φ]
    linarith
  have h1φ_inv : (1 + φ)⁻¹ * φ = φ - 1 := by
    field_simp [h1φ_ne]
    linarith
  have hX : IsStabilizingDARE One2 One2 One2 One2 P_dare :=
    isStabilizingDARE_goldenRatio_smul_one_fin_two
  let : Invertible (1 + φ) := invertibleOfNonzero h1φ_ne
  have hS : lqrControlHessian One2 One2 P_dare = (1 + φ) • One2 := by
    rw [lqrControlHessian_def]
    simp only [P_dare, One2, transpose_one, _root_.Matrix.one_mul, _root_.Matrix.mul_one,
      add_smul, one_smul]
  have hgain : lqrGain One2 One2 One2 P_dare = (φ - 1) • One2 := by
    rw [lqrGain_def, hS, _root_.Matrix.inv_smul One2 (1 + φ) (by simp [One2]), inv_one,
      invOf_eq_inv]
    simp only [P_dare, One2, transpose_one, _root_.Matrix.mul_one, _root_.Matrix.mul_smul,
      smul_smul, mul_comm φ, h1φ_inv]
  have hKstar_eq : Kstar = -lqrGain One2 One2 One2 P_dare := by
    rw [hgain, ← neg_smul, neg_sub]
  have hAcl : One2 + One2 * Kstar = (2 - φ) • One2 := by
    dsimp only [Kstar]
    rw [_root_.Matrix.one_mul]
    calc One2 + (1 - φ) • One2
        = (1 : ℝ) • One2 + (1 - φ) • One2 := by rw [one_smul]
      _ = (1 + (1 - φ)) • One2 := (add_smul _ _ _).symm
      _ = (2 - φ) • One2 := by congr 1; ring
  have hAcl_stab : (One2 + One2 * Kstar).IsSchurStable := by
    have hstab := (isStabilizingDARE_iff.mp hX).2.2
    rw [hKstar_eq, _root_.Matrix.mul_neg, ← sub_eq_add_neg]
    exact hstab
  have hcoeff_sq : 1 - (2 - φ) ^ 2 = (5 + 3 * √5)⁻¹ * 10 := by
    dsimp only [φ]
    have hne : (5 + 3 * √5 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [hsqrt_sq]
  have hPstar_eq : Pstar = steinSeries (One2 + One2 * Kstar)ᵀ 1 := by
    refine hAcl_stab.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
    rw [steinLinearMap_apply, transpose_transpose, hAcl, transpose_smul]
    dsimp only [Pstar, One2]
    rw [transpose_one, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul,
      _root_.Matrix.mul_one, smul_smul, smul_smul, ← sub_smul]
    have hval : (5 + 3 * √5) / 10 - (2 - φ) * (2 - φ) * ((5 + 3 * √5) / 10) = 1 := by
      have hne : (5 + 3 * √5 : ℝ) ≠ 0 := by positivity
      have heq : (5 + 3 * √5) / 10 * (1 - (2 - φ) ^ 2) = 1 := by
        rw [hcoeff_sq]
        field_simp [hne]
      linarith
    rw [hval, one_smul]
  have hfeas_star : IsLqrSdpFeasible One2 One2 Pstar Kstar := by
    rw [hPstar_eq]
    exact isLqrSdpFeasible_gramian hAcl_stab
  have hcost_star : lqrTraceCost One2 One2 Pstar Kstar = 2 * φ := by
    have hcost := (isLqrSdpFeasible_isStabilizingDARE PosDef.one.posSemidef PosDef.one hX).2
    rw [← hKstar_eq, ← hPstar_eq] at hcost
    rw [hcost]
    dsimp only [P_dare, One2]
    simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have hmin_iff :
      ∀ P K, (IsLqrSdpFeasible One2 One2 P K ∧
        IsMinOn (fun x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
            lqrTraceCost One2 One2 x.1 x.2)
          {x | IsLqrSdpFeasible One2 One2 x.1 x.2} (P, K)) ↔
        P = Pstar ∧ K = Kstar := by
    intro P K
    rw [isMinOn_lqrSdp_iff PosDef.one PosDef.one hX, ← hKstar_eq, ← hPstar_eq]
  have hdeadbeat_feas : IsLqrSdpFeasible One2 One2 One2 (-One2) := by
    rw [isLqrSdpFeasible_iff]
    refine ⟨?_, ?_⟩
    · rw [sub_self]
      exact PosSemidef.zero
    · have hzero : One2 + One2 * (-One2) = 0 := by
        rw [_root_.Matrix.mul_neg, _root_.Matrix.mul_one, add_neg_cancel]
      rw [hzero, _root_.Matrix.zero_mul, _root_.Matrix.zero_mul, sub_zero, sub_self]
      exact PosSemidef.zero
  have hdeadbeat_cost : lqrTraceCost One2 One2 One2 (-One2) = 4 := by
    rw [lqrTraceCost_def]
    simp only [One2, _root_.Matrix.one_mul, transpose_neg, transpose_one, _root_.Matrix.neg_mul,
      _root_.Matrix.mul_neg, neg_neg, trace_add, trace_one, Fintype.card_fin]
    norm_num
  have hlt : 2 * φ < 4 := by
    have hsqrt_lt : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [φ]
    linarith
  have htwo_feas : IsLqrSdpFeasible One2 One2 ((2 : ℝ) • Pstar) Kstar :=
    hfeas_star.smul (c := (2 : ℝ)) (by norm_num)
  have htwo_cost : lqrTraceCost One2 One2 ((2 : ℝ) • Pstar) Kstar = 4 * φ := by
    rw [lqrTraceCost_smul, hcost_star]
    ring
  exact ⟨hX, hKstar_eq, hPstar_eq, hfeas_star, hcost_star, hmin_iff, hdeadbeat_feas,
    hdeadbeat_cost, hlt, htwo_feas, htwo_cost⟩

/-- **Empty feasible set witness on `Fin 2`**: for `A = (2 : ℝ) • 1` and `B = 0`, `(A, B)` is not
stabilizable and admits no LQR-SDP feasible pair `(P, K)`. -/
theorem not_nonempty_isLqrSdpFeasible_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    ¬ IsStabilizable A B ∧ ¬ ∃ P K, IsLqrSdpFeasible A B P K := by
  intro A B
  have hnot_stab : ¬ IsStabilizable A B := by
    rw [isStabilizable_iff]
    rintro ⟨K, hK⟩
    rw [_root_.Matrix.zero_mul, sub_zero, isSchurStable_iff] at hK
    have h00 : Tendsto (fun k : ℕ ↦ (A ^ k) 0 0) atTop (𝓝 0) := by
      have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 :=
        (continuous_apply 0).comp (continuous_apply 0)
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hK
    have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 0) :=
      h00.congr fun k ↦ by simp [A, smul_pow]
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' h2 fun _ ↦ one_le_pow₀ (by norm_num)
    norm_num at hle
  exact ⟨hnot_stab, fun hne ↦ hnot_stab (nonempty_isLqrSdpFeasible_iff_isStabilizable.mp hne)⟩

end FinTwoWitnesses

end PaperLib.Matrix
