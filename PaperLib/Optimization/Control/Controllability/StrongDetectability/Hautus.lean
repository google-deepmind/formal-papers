/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Controllability.StrongDetectability.Basic

import Mathlib.Algebra.Order.Star.Real
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.Optimization.Control.DiscreteLyapunov.PBH
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Hautus's Strong Detectability Equivalence and Concrete `Fin 2` Witnesses

This module constructs an order-`|n|` Schur-stable causal strong estimator from Hautus's
rank-matching and minimum-phase conditions, proves the full four-way `List.TFAE` equivalence of
Hautus's strong detectability theorem, and provides explicit `Fin 2` witnesses separating rank
matching, minimum phase, and strong detectability. All results are proved unconditionally under
standard Lean axioms.

## Main results

- `Matrix.exists_isStrongEstimator_of_isRankMatching_and_isMinimumPhase`: constructs an order-`|n|`
  strong estimator with `P = 1` from `IsRankMatching B C D` and `IsMinimumPhase A B C D`.
- `Matrix.hasStrongEstimator_iff_isStronglyDetectable`: equivalence between existence of a strong
  estimator and intrinsic strong detectability.
- `Matrix.isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase`: equivalence between strong
  detectability and the rank-matching and minimum-phase conditions.
- `Matrix.hasStrongEstimator_iff_isRankMatching_and_isMinimumPhase`: equivalence between strong
  estimator existence and rank matching plus minimum phase.
- `Matrix.strongDetectability_tfae`: four-way `List.TFAE` summary of Hautus's theorem.
- `Matrix.exists_isStronglyDetectable_unstable_fin_two`,
  `Matrix.exists_not_isRankMatching_fin_two`,
  `Matrix.exists_isRankMatching_not_isMinimumPhase_fin_two`: concrete `Fin 2` positive and
  separation witnesses.

## References

- M. L. J. Hautus, *Strong detectability and observers*, Linear Algebra and its Applications 50
  (1983), 353–368, doi:10.1016/0024-3795(83)90061-7.
- T. Kailath, *Linear Systems*, Prentice-Hall, Englewood Cliffs, NJ, 1980.
- J. Zabczyk, *Mathematical Control Theory*, 2nd ed., Birkhäuser Boston, 2020,
  doi:10.1007/978-0-8176-4733-9.
* He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, et al., *Identifiability
  Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs*,
  arXiv:2209.07104 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Hautus's observer construction and four-way equivalence -/

section HautusEquivalence

variable {n q p : Type*} [Fintype n] [Fintype q]

private lemma isDetectable_reducedPair [Fintype p] [DecidableEq p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {E₀ L₀ : Matrix n p ℝ} (hE₀B : E₀ * (C * B) + L₀ * D = B) (hE₀D : E₀ * D = 0)
    (hmp : IsMinimumPhase A B C D) :
    let W : Matrix (p ⊕ p) (q ⊕ q) ℝ := fromBlocks (C * B) D D 0
    IsDetectable ((1 - E₀ * C) * A - L₀ * C)
      ((1 - W * Matrix.pinv W) * fromRows (C * A) C) := by
  dsimp only
  let W : Matrix (p ⊕ p) (q ⊕ q) ℝ := fromBlocks (C * B) D D 0
  let PiW : Matrix (p ⊕ p) (p ⊕ p) ℝ := 1 - W * Matrix.pinv W
  let A₀ : Matrix n n ℝ := (1 - E₀ * C) * A - L₀ * C
  let C₀ : Matrix (p ⊕ p) n ℝ := PiW * fromRows (C * A) C
  rw [isDetectable_iff_pbh]
  intro z v hz hAv hCv
  let Aℂ := A.map Complex.ofRealHom
  let Bℂ := B.map Complex.ofRealHom
  let Cℂ := C.map Complex.ofRealHom
  let Dℂ := D.map Complex.ofRealHom
  let E₀ℂ := E₀.map Complex.ofRealHom
  let L₀ℂ := L₀.map Complex.ofRealHom
  let Wℂ := W.map Complex.ofRealHom
  let Wpinvℂ := (Matrix.pinv W).map Complex.ofRealHom
  -- Step 1: Complexify `C₀ *ᵥ v = 0` to express `[C A; C] *ᵥ v` in the range of `Wℂ`.
  have hPi_map : PiW.map Complex.ofRealHom = 1 - Wℂ * Wpinvℂ := by
    simp only [PiW, Wℂ, Wpinvℂ, Matrix.map_sub _ (fun _ _ ↦ map_sub _ _ _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul]
  have hC₀_map : C₀.map Complex.ofRealHom =
      (PiW.map Complex.ofRealHom) * fromRows (Cℂ * Aℂ) Cℂ := by
    simp only [C₀, Cℂ, Aℂ, Matrix.map_mul, Matrix.fromRows_map]
  rw [hC₀_map, hPi_map, ← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at hCv
  let y : p ⊕ p → ℂ := fromRows (Cℂ * Aℂ) Cℂ *ᵥ v
  let d_pair : q ⊕ q → ℂ := Wpinvℂ *ᵥ y
  have hy_eq : y = Wℂ *ᵥ d_pair := by
    dsimp only [y, d_pair]
    simpa only [Matrix.mul_assoc, mulVec_mulVec] using hCv
  -- Step 2: Split `d_pair` into `w` and `w₂` satisfying the Rosenbrock kernel equations.
  let w : q → ℂ := -(d_pair ∘ Sum.inl)
  let w₂ : q → ℂ := d_pair ∘ Sum.inr
  have hWℂ : Wℂ = fromBlocks (Cℂ * Bℂ) Dℂ Dℂ 0 := by
    simp only [Wℂ, W, Cℂ, Bℂ, Dℂ, Matrix.fromBlocks_map, Matrix.map_mul,
      Matrix.map_zero _ (map_zero _)]
  have hCw : Cℂ *ᵥ v + Dℂ *ᵥ w = 0 := by
    ext i
    have hi := congrFun hy_eq (Sum.inr i)
    rw [hWℂ, fromBlocks_mulVec] at hi
    simp only [y, fromRows_mulVec, Sum.elim_inr, zero_mulVec, add_zero] at hi
    have hneg : (Dℂ *ᵥ w) i = -(Dℂ *ᵥ (d_pair ∘ Sum.inl)) i := by
      simp [w, mulVec_neg]
    simp only [Pi.add_apply, Pi.zero_apply, hneg]
    linear_combination hi
  have hCAw : Cℂ *ᵥ (Aℂ *ᵥ v + Bℂ *ᵥ w) = Dℂ *ᵥ w₂ := by
    ext i
    have hi := congrFun hy_eq (Sum.inl i)
    rw [hWℂ, fromBlocks_mulVec] at hi
    simp only [y, fromRows_mulVec, Sum.elim_inl, Pi.add_apply] at hi
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
    have hneg : ((Cℂ * Bℂ) *ᵥ w) i = -((Cℂ * Bℂ) *ᵥ (d_pair ∘ Sum.inl)) i := by
      simp [w, mulVec_neg]
    simp only [Pi.add_apply, hneg]
    linear_combination hi
  -- Step 3: Lift the real rank-matching identities and conclude `v = 0` from minimum phase.
  have hE₀Dℂ : E₀ℂ * Dℂ = 0 := by
    rw [← Matrix.map_mul, hE₀D, Matrix.map_zero _ (map_zero _)]
  have hE₀Bℂ : E₀ℂ * (Cℂ * Bℂ) + L₀ℂ * Dℂ = Bℂ := by
    calc E₀ℂ * (Cℂ * Bℂ) + L₀ℂ * Dℂ
        = (E₀ * (C * B)).map Complex.ofRealHom + (L₀ * D).map Complex.ofRealHom := by
            simp only [E₀ℂ, Cℂ, Bℂ, L₀ℂ, Dℂ, Matrix.map_mul]
      _ = (E₀ * (C * B) + L₀ * D).map Complex.ofRealHom :=
            (Matrix.map_add _ (fun _ _ ↦ map_add _ _ _) _ _).symm
      _ = Bℂ := by rw [hE₀B]
  have hA₀_map : A₀.map Complex.ofRealHom = (1 - E₀ℂ * Cℂ) * Aℂ - L₀ℂ * Cℂ := by
    simp only [A₀, Aℂ, Cℂ, E₀ℂ, L₀ℂ, Matrix.map_sub _ (fun _ _ ↦ map_sub _ _ _),
      Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hA₀_map] at hAv
  have htop : (z • (1 : Matrix n n ℂ) - Aℂ) *ᵥ v - Bℂ *ᵥ w = 0 := by
    have hz_eq : z • v = Aℂ *ᵥ v - E₀ℂ *ᵥ (Cℂ *ᵥ (Aℂ *ᵥ v)) - L₀ℂ *ᵥ (Cℂ *ᵥ v) := by
      rw [← hAv, sub_mulVec, Matrix.sub_mul, Matrix.one_mul, sub_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hE₀_zero : E₀ℂ *ᵥ (Cℂ *ᵥ (Aℂ *ᵥ v + Bℂ *ᵥ w)) = 0 := by
      rw [hCAw, mulVec_mulVec, hE₀Dℂ, zero_mulVec]
    have hBv : Bℂ *ᵥ w = E₀ℂ *ᵥ (Cℂ *ᵥ (Bℂ *ᵥ w)) + L₀ℂ *ᵥ (Dℂ *ᵥ w) := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← add_mulVec, hE₀Bℂ]
    rw [sub_mulVec, smul_mulVec, one_mulVec, hz_eq, hBv]
    have hE_split : E₀ℂ *ᵥ (Cℂ *ᵥ (Aℂ *ᵥ v)) + E₀ℂ *ᵥ (Cℂ *ᵥ (Bℂ *ᵥ w)) = 0 := by
      rw [← mulVec_add, ← mulVec_add, hE₀_zero]
    have hL_split : L₀ℂ *ᵥ (Cℂ *ᵥ v) + L₀ℂ *ᵥ (Dℂ *ᵥ w) = 0 := by
      rw [← mulVec_add, hCw, mulVec_zero]
    ext i
    have he := congrFun hE_split i
    have hl := congrFun hL_split i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at he hl ⊢
    linear_combination -he - hl
  exact isMinimumPhase_iff_forall_ker_fst_eq_zero.mp hmp z hz v w htop hCw

/-- Construction of an order-`|n|` strong estimator from `IsRankMatching` and `IsMinimumPhase`. -/
theorem exists_isStrongEstimator_of_isRankMatching_and_isMinimumPhase [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hrm : IsRankMatching B C D) (hmp : IsMinimumPhase A B C D) :
    ∃ (N : Matrix n n ℝ) (L : Matrix n p ℝ) (E : Matrix n p ℝ),
      IsStrongEstimator A B C D N L 1 E := by
  classical
  -- Step 1: Extract `(E₀, L₀)` and verify PBH detectability of `(A₀, C₀)`.
  obtain ⟨E₀, L₀, hE₀B, hE₀D⟩ := isRankMatching_iff_exists_mul_eq.mp hrm
  let W : Matrix (p ⊕ p) (q ⊕ q) ℝ := fromBlocks (C * B) D D 0
  let PiW : Matrix (p ⊕ p) (p ⊕ p) ℝ := 1 - W * Matrix.pinv W
  have hPiW : PiW * W = 0 := by
    dsimp only [PiW]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  let A₀ : Matrix n n ℝ := (1 - E₀ * C) * A - L₀ * C
  let C₀ : Matrix (p ⊕ p) n ℝ := PiW * fromRows (C * A) C
  have hdet₀ : IsDetectable A₀ C₀ := isDetectable_reducedPair hE₀B hE₀D hmp
  -- Step 2: Stabilize `(A₀, C₀)` via `J` and split `J * PiW` into `[K₁, K₂]` annihilating `W`.
  obtain ⟨J, hJ⟩ := isDetectable_iff.mp hdet₀
  let K : Matrix n (p ⊕ p) ℝ := J * PiW
  let K₁ : Matrix n p ℝ := K.toCols₁
  let K₂ : Matrix n p ℝ := K.toCols₂
  have hK_eq : K = fromCols K₁ K₂ := (fromCols_toCols K).symm
  have hKW : K * W = 0 := by
    dsimp only [K]
    rw [Matrix.mul_assoc, hPiW, Matrix.mul_zero]
  have hK₁D : K₁ * D = 0 := by
    ext i j
    have hij := congrFun (congrFun hKW i) (Sum.inr j)
    rw [hK_eq] at hij
    simpa [W, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero] using hij
  have hK₁₂ : K₁ * (C * B) + K₂ * D = 0 := by
    ext i j
    have hij := congrFun (congrFun hKW i) (Sum.inl j)
    rw [hK_eq] at hij
    simpa [W, fromCols_mul_fromBlocks] using hij
  -- Step 3: Assemble `(N, L, 1, E)` and verify the Luenberger–Hautus observer equations.
  let E : Matrix n p ℝ := E₀ + K₁
  let L_raw : Matrix n p ℝ := L₀ + K₂
  let T : Matrix n n ℝ := 1 - E * C
  let N : Matrix n n ℝ := A₀ - J * C₀
  let L : Matrix n p ℝ := L_raw + N * E
  refine ⟨N, L, E, isStrongEstimator_of_observer_eq T hJ ?_ ?_ ?_ ?_⟩
  · dsimp only [E]
    rw [Matrix.add_mul, hE₀D, hK₁D, add_zero]
  · dsimp only [T]
    rw [Matrix.one_mul, sub_add_cancel]
  · have hJC₀ : J * C₀ = K₁ * (C * A) + K₂ * C := by
      calc J * C₀ = (J * PiW) * fromRows (C * A) C := by rw [Matrix.mul_assoc]
        _ = fromCols K₁ K₂ * fromRows (C * A) C := by rw [← hK_eq]
        _ = K₁ * (C * A) + K₂ * C := fromCols_mul_fromRows K₁ K₂ (C * A) C
    have hN_eq : N = T * A - L_raw * C := by
      dsimp only [N, A₀, T, E, L_raw]
      rw [hJC₀]
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc]
      abel
    have hNT : N * T + L * C = N + L_raw * C := by
      dsimp only [T, L]
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [hNT, hN_eq, sub_add_cancel]
  · have hED : E * D = 0 := by
      dsimp only [E]; rw [Matrix.add_mul, hE₀D, hK₁D, add_zero]
    calc L * D = L_raw * D + N * (E * D) := by rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = L₀ * D + K₂ * D := by rw [hED, Matrix.mul_zero, add_zero, Matrix.add_mul]
      _ = (B - E₀ * (C * B)) + (-(K₁ * (C * B))) := by
            have h1 : L₀ * D = B - E₀ * (C * B) := eq_sub_of_add_eq' hE₀B
            have h2 : K₂ * D = -(K₁ * (C * B)) := eq_neg_of_add_eq_zero_right hK₁₂
            rw [h1, h2]
      _ = (1 - (E₀ + K₁) * C) * B := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc]
            abel
      _ = T * B := rfl

/-- **Hautus's strong detectability theorem, part (i)**: a discrete-time LTI system `(A, B, C, D)`
admits a strong estimator if and only if it is strongly detectable. -/
theorem hasStrongEstimator_iff_isStronglyDetectable [Fintype p] {A : Matrix n n ℝ}
    {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    HasStrongEstimator A B C D ↔ IsStronglyDetectable A B C D := by
  classical
  constructor
  · rintro ⟨_, _, _, _, _, hest⟩
    exact isStronglyDetectable_of_isStrongEstimator hest
  · intro hsd
    have hrm : IsRankMatching B C D := isRankMatching_iff_ker_le.mpr hsd.1
    have hmp : IsMinimumPhase A B C D := isMinimumPhase_of_zero_output_tendsto hsd.2
    obtain ⟨N, L, E, hN_stab, hconv⟩ :=
      exists_isStrongEstimator_of_isRankMatching_and_isMinimumPhase hrm hmp
    let e := Fintype.equivFin n
    let N' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := N.submatrix e.symm e.symm
    let L' : Matrix (Fin (Fintype.card n)) p ℝ := L.submatrix e.symm id
    let P' : Matrix n (Fin (Fintype.card n)) ℝ := (1 : Matrix n n ℝ).submatrix id e.symm
    refine ⟨Fintype.card n, N', L', P', E, isSchurStable_submatrix_equiv e.symm hN_stab,
      fun x₀ z₀ d ↦ ?_⟩
    let y := linearOutput A B C D x₀ d
    have hz_eq : ∀ k : ℕ, controlTrajectory N' L' z₀ y k =
        (controlTrajectory N L (z₀ ∘ e) y k) ∘ e.symm := by
      intro k
      induction k with
      | zero => ext j; simp
      | succ k ih =>
        rw [controlTrajectory_succ, controlTrajectory_succ, ih]
        ext j
        simp only [Function.comp_apply, Pi.add_apply, N', L', mulVec, dotProduct, submatrix_apply,
          id_eq]
        congr 1
        exact Equiv.sum_comp e.symm (fun x ↦ N (e.symm j) x * controlTrajectory N L (z₀ ∘ e) y k x)
    have hP'_mul : ∀ w : n → ℝ, P' *ᵥ (w ∘ e.symm) = w := fun w ↦ by
      ext i
      simp only [P', mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply,
        Matrix.one_apply]
      exact (Equiv.sum_comp e.symm (fun x ↦ (if i = x then (1 : ℝ) else 0) * w x)).trans
        (by simp)
    refine (hconv x₀ (z₀ ∘ e) d).congr fun k ↦ ?_
    change linearObserverEstimate N L 1 E (z₀ ∘ e) y k - controlTrajectory A B x₀ d k =
      linearObserverEstimate N' L' P' E z₀ y k - controlTrajectory A B x₀ d k
    rw [linearObserverEstimate_apply, linearObserverEstimate_apply, hz_eq k, hP'_mul, one_mulVec]

/-- **Hautus's strong detectability theorem, part (ii)**: a discrete-time LTI system `(A, B, C, D)`
is strongly detectable if and only if it satisfies the rank-matching and minimum-phase conditions.
-/
theorem isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase [Finite p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsStronglyDetectable A B C D ↔ IsRankMatching B C D ∧ IsMinimumPhase A B C D := by
  classical
  have := Fintype.ofFinite p
  constructor
  · intro hsd
    exact ⟨isRankMatching_iff_ker_le.mpr hsd.1, isMinimumPhase_of_zero_output_tendsto hsd.2⟩
  · rintro ⟨hrm, hmp⟩
    obtain ⟨N, L, E, hest⟩ :=
      exists_isStrongEstimator_of_isRankMatching_and_isMinimumPhase hrm hmp
    exact isStronglyDetectable_of_isStrongEstimator hest

/-- Combined form of Hautus's theorem: `(A, B, C, D)` has a strong estimator if and only if it
satisfies the rank-matching and minimum-phase conditions. -/
theorem hasStrongEstimator_iff_isRankMatching_and_isMinimumPhase [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    HasStrongEstimator A B C D ↔ IsRankMatching B C D ∧ IsMinimumPhase A B C D :=
  hasStrongEstimator_iff_isStronglyDetectable.trans
    isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase

/-- Four-way `List.TFAE` equivalence summarizing Hautus's strong detectability theorem:
1. existence of a Schur-stable causal strong estimator (`HasStrongEstimator`);
2. existence of a state-dimension-`n` Schur-stable causal strong estimator with `P = 1`;
3. intrinsic trajectory strong detectability (`IsStronglyDetectable`);
4. rank matching and minimum phase (`IsRankMatching B C D ∧ IsMinimumPhase A B C D`). -/
theorem strongDetectability_tfae [Fintype p] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    List.TFAE [
      HasStrongEstimator A B C D,
      ∃ (N : Matrix n n ℝ) (L : Matrix n p ℝ) (E : Matrix n p ℝ),
        IsStrongEstimator A B C D N L 1 E,
      IsStronglyDetectable A B C D,
      IsRankMatching B C D ∧ IsMinimumPhase A B C D] := by
  tfae_have 1 ↔ 3 := hasStrongEstimator_iff_isStronglyDetectable
  tfae_have 3 ↔ 4 := isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase
  tfae_have 4 → 2 := fun h ↦ exists_isStrongEstimator_of_isRankMatching_and_isMinimumPhase h.1 h.2
  tfae_have 2 → 3 := fun ⟨_, _, _, h⟩ ↦ isStronglyDetectable_of_isStrongEstimator h
  tfae_finish

end HautusEquivalence

/-! ### 2. Concrete `Fin 2` positive and separation witnesses -/

section FinTwoWitnesses

/-- **Positive `Fin 2` witness**: an unstable system with nonzero unknown input matrices `B` and
`D` (`A = diag(2, 0)`, `B = (0, 1)ᵀ`, `C = I₂`, `D = (1, 0)ᵀ`) that satisfies rank matching and
minimum phase and therefore admits a strong estimator. -/
theorem exists_isStronglyDetectable_unstable_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ A.IsSchurStable ∧ B ≠ 0 ∧ D ≠ 0 ∧
        IsStronglyDetectable A B C D ∧ HasStrongEstimator A B C D := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hA_unstab : ¬ A.IsSchurStable := by
    rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    push Not
    refine ⟨2, ?_, by norm_num⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Pi.single 0 1, fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hB_ne : B ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 1) 0; simp [B] at this
  have hD_ne : D ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [D] at this
  have hrm : IsRankMatching B C D := by
    rw [isRankMatching_iff_ker_le]
    intro d₀ _ hD0 _
    have hd0 : d₀ 0 = 0 := by simpa [D, mulVec, dotProduct] using congrFun hD0 0
    ext i; fin_cases i <;> simp [B, hd0, mulVec, dotProduct]
  have hmp : IsMinimumPhase A B C D := by
    rw [isMinimumPhase_iff_forall_ker_fst_eq_zero]
    intro z _ u v htop hbot
    have hu1 : u 1 = 0 := by
      simpa [C, D, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hbot 1
    have hv0 : v 0 = 0 := by
      have h1 := congrFun htop 1
      simpa [A, B, hu1, mulVec, dotProduct, Fin.sum_univ_two] using h1
    have hu0 : u 0 = 0 := by
      have h0 := congrFun hbot 0
      simpa [C, D, hv0, mulVec, dotProduct, Fin.sum_univ_two] using h0
    ext i; fin_cases i <;> [exact hu0; exact hu1]
  have hsd : IsStronglyDetectable A B C D :=
    isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase.mpr ⟨hrm, hmp⟩
  exact ⟨A, B, C, D, hA_unstab, hB_ne, hD_ne, hsd,
    hasStrongEstimator_iff_isStronglyDetectable.mpr hsd⟩

/-- **Negative `Fin 2` witness failing rank matching**: the two-step delay chain
`A = [[0, 0], [1, 0]]`, `B = (1, 0)ᵀ`, `C = (0, 1)`, `D = 0` is minimum phase (all invariant zeros
absent) yet fails `IsRankMatching`, hence is not strongly detectable and admits no causal strong
estimator. -/
theorem exists_not_isRankMatching_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ),
      IsMinimumPhase A B C D ∧ ¬ IsRankMatching B C D ∧
        ¬ IsStronglyDetectable A B C D ∧ ¬ HasStrongEstimator A B C D := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hmp : IsMinimumPhase A B C D := by
    rw [isMinimumPhase_iff_forall_ker_fst_eq_zero]
    intro z _ u v htop hbot
    have hu1 : u 1 = 0 := by
      simpa [C, D, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hbot 0
    have hu0 : u 0 = 0 := by
      have h1 := congrFun htop 1
      simpa [A, B, hu1, mulVec, dotProduct, Fin.sum_univ_two] using h1
    ext i; fin_cases i <;> [exact hu0; exact hu1]
  have hnrm : ¬ IsRankMatching B C D := by
    rw [isRankMatching_iff_ker_le]
    push Not
    refine ⟨fun _ ↦ 1, 0, by simp [D], ?_, ?_⟩
    · ext i; fin_cases i
      simp [C, B, D, Matrix.mul_apply, mulVec, dotProduct]
    · intro h0
      have h := congrFun h0 0
      simp [B, mulVec, dotProduct] at h
  have hnsd : ¬ IsStronglyDetectable A B C D := fun h ↦
    hnrm (isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase.mp h).1
  exact ⟨A, B, C, D, hmp, hnrm, hnsd,
    fun h ↦ hnsd (hasStrongEstimator_iff_isStronglyDetectable.mp h)⟩

/-- **Negative `Fin 2` witness satisfying rank matching yet failing minimum phase**:
`A = diag(2, 0)`, `B = (0, 1)ᵀ`, `C = (0, 1)`, `D = 0` satisfies `IsRankMatching` yet has an
unstable unobservable mode at `z = 2`, so it fails `IsMinimumPhase` and strong detectability. -/
theorem exists_isRankMatching_not_isMinimumPhase_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ),
      IsRankMatching B C D ∧ ¬ IsMinimumPhase A B C D ∧
        ¬ IsStronglyDetectable A B C D ∧ ¬ HasStrongEstimator A B C D := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hrm : IsRankMatching B C D := by
    rw [isRankMatching_iff_ker_le]
    intro d₀ _ _ hCBD
    have hd0 : d₀ 0 = 0 := by
      simpa [C, B, D, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hCBD 0
    ext i; fin_cases i <;> simp [B, hd0, mulVec, dotProduct]
  have hnmp : ¬ IsMinimumPhase A B C D := by
    rw [isMinimumPhase_iff_forall_ker_fst_eq_zero]
    push Not
    refine ⟨2, by norm_num, Pi.single 0 1, 0, ?_, ?_, fun h0 ↦ by simpa using congrFun h0 0⟩
    · ext i; fin_cases i <;> simp [A, B]
    · ext i; fin_cases i; simp [C, D]
  have hnsd : ¬ IsStronglyDetectable A B C D := fun h ↦
    hnmp (isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase.mp h).2
  exact ⟨A, B, C, D, hrm, hnmp, hnsd,
    fun h ↦ hnsd (hasStrongEstimator_iff_isStronglyDetectable.mp h)⟩

end FinTwoWitnesses

end Matrix
