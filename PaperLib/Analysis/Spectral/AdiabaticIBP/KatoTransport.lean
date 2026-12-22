/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Projection Partitions, Kato Parallel Transport, and Discrete Commutator Inverses

Domain-agnostic Banach- and Hilbert-space infrastructure for finite idempotent projection
partitions, real-time Kato parallel transport, intertwining, Hilbert-space unitarity, adiabatic
dynamical-phase factorization, the algebraic discrete scalar-block commutator inverse, and explicit
`EuclideanSpace ℂ (Fin 2)` positive and negative witnesses.

## Main declarations

* Projection partitions & Kato parallel transport: `ContinuousLinearMap.IsProjectionPartition`,
  `ContinuousLinearMap.binaryPartition`, `ContinuousLinearMap.IsOffDiagonal`,
  `ContinuousLinearMap.half_sum_doubleCommutator_eq`, `ContinuousLinearMap.katoGenerator`,
  `ContinuousLinearMap.katoPropagator`, `ContinuousLinearMap.katoGenerator_comm_eq_derivWithin`,
  `ContinuousLinearMap.katoPropagator_intertwines`,
  `ContinuousLinearMap.katoPropagator_mem_unitary`,
  `ContinuousLinearMap.adiabaticPropagator_eq_katoPropagator_mul`.
* Discrete scalar-block commutator inverse: `ContinuousLinearMap.discreteCommutatorInv`,
  `ContinuousLinearMap.isOffDiagonal_discreteCommutatorInv`,
  `ContinuousLinearMap.mul_discreteCommutatorInv_sub`,
  `ContinuousLinearMap.mul_discreteCommutatorInv_doubleComm_sub`,
  `ContinuousLinearMap.contDiffOn_discreteCommutatorInv`.
* Witnesses on `EuclideanSpace ℂ (Fin 2)`:
  `ContinuousLinearMap.coordProjFinTwo`, `ContinuousLinearMap.swapFinTwo`,
  `ContinuousLinearMap.isProjectionPartition_coordProjFinTwo`,
  `ContinuousLinearMap.isOffDiagonal_swapFinTwo`,
  `ContinuousLinearMap.not_isProjectionPartition_const_one_finTwo`,
  `ContinuousLinearMap.not_isOffDiagonal_one_coordProjFinTwo`.

## References

* Arthur Braida, Elie Bermot, Simon Apers, *Log-concavity and tunneling: adiabatic quantum
  optimization for convex functions (with a spike)*, arXiv:2606.23614 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter intervalIntegral MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Interval Real

namespace ContinuousLinearMap

/-! ### Smooth Projection Partitions and Real-Time Kato Parallel Transport -/

section ProjectionPartition

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {ι : Type*}

/-- A finite family `P : ι → Z →L[ℂ] Z` of bounded linear endomorphisms is a **projection
partition** if its members are pairwise orthogonal idempotents summing to `1`. -/
structure IsProjectionPartition [Fintype ι] (P : ι → Z →L[ℂ] Z) : Prop where
  /-- Each `P j` is idempotent. -/
  mul_self : ∀ j, P j * P j = P j
  /-- Distinct projections `P j` and `P k` are mutually orthogonal. -/
  mul_eq_zero_of_ne : ∀ ⦃j k⦄, j ≠ k → P j * P k = 0
  /-- The projections resolve the identity. -/
  sum_eq_one : ∑ j, P j = 1

/-- Unfolding characterization of `ContinuousLinearMap.IsProjectionPartition`. -/
@[simp, grind =]
theorem isProjectionPartition_iff [Fintype ι] {P : ι → Z →L[ℂ] Z} :
    IsProjectionPartition P ↔
      (∀ j, P j * P j = P j) ∧ (∀ j k, j ≠ k → P j * P k = 0) ∧ ∑ j, P j = 1 :=
  ⟨fun h ↦ ⟨h.mul_self, fun _ _ hjk ↦ h.mul_eq_zero_of_ne hjk, h.sum_eq_one⟩, fun h ↦ ⟨h.1, fun _
      _ hjk ↦ h.2.1 _ _ hjk, h.2.2⟩⟩

/-- Definition lemma for `ContinuousLinearMap.IsProjectionPartition`. -/
theorem IsProjectionPartition.def [Fintype ι] {P : ι → Z →L[ℂ] Z} :
    IsProjectionPartition P ↔
      (∀ j, P j * P j = P j) ∧ (∀ j k, j ≠ k → P j * P k = 0) ∧ ∑ j, P j = 1 :=
  isProjectionPartition_iff

/-- Binary `Fin 2`-indexed family `(Q, 1 - Q)` associated with an operator `Q`. -/
def binaryPartition (Q : Z →L[ℂ] Z) : Fin 2 → Z →L[ℂ] Z := ![Q, 1 - Q]

/-- Unfolding of `ContinuousLinearMap.binaryPartition`. -/
theorem binaryPartition_def (Q : Z →L[ℂ] Z) : binaryPartition Q = ![Q, 1 - Q] := by rfl

@[simp, grind =]
theorem binaryPartition_zero (Q : Z →L[ℂ] Z) : binaryPartition Q 0 = Q := by rfl

@[simp, grind =]
theorem binaryPartition_one (Q : Z →L[ℂ] Z) : binaryPartition Q 1 = 1 - Q := by rfl

/-- For any idempotent `Q` (`Q * Q = Q`), `binaryPartition Q = ![Q, 1 - Q]` is a projection
partition. -/
theorem isProjectionPartition_binaryPartition {Q : Z →L[ℂ] Z} (hQ : Q * Q = Q) :
    IsProjectionPartition (binaryPartition Q) where
  mul_self j := by
    fin_cases j
    · exact hQ
    · change (1 - Q) * (1 - Q) = 1 - Q; rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, hQ]; abel
  mul_eq_zero_of_ne j k hjk := by
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · change Q * (1 - Q) = 0; rw [mul_sub, mul_one, hQ, sub_self]
    · change (1 - Q) * Q = 0; rw [sub_mul, one_mul, hQ, sub_self]
    · exact (hjk rfl).elim
  sum_eq_one := by rw [Fin.sum_univ_two, binaryPartition_zero, binaryPartition_one]; abel

/-- An operator `B : Z →L[ℂ] Z` is **off-diagonal** with respect to `P : ι → Z →L[ℂ] Z` if
`P j * B * P j = 0` for every `j`. -/
def IsOffDiagonal (P : ι → Z →L[ℂ] Z) (B : Z →L[ℂ] Z) : Prop := ∀ j, P j * B * P j = 0

/-- Unfolding lemma for `ContinuousLinearMap.IsOffDiagonal`. -/
theorem isOffDiagonal_def (P : ι → Z →L[ℂ] Z) (B : Z →L[ℂ] Z) :
    IsOffDiagonal P B = ∀ j, P j * B * P j = 0 := by rfl

@[simp, grind =]
theorem isOffDiagonal_iff {P : ι → Z →L[ℂ] Z} {B : Z →L[ℂ] Z} :
    IsOffDiagonal P B ↔ ∀ j, P j * B * P j = 0 := by rfl

/-- **Universal off-diagonal double-commutator identity.** For any projection partition `P` and
any off-diagonal operator `B`, `(1 / 2) • ∑ j, [[B, P j], P j] = B`. -/
theorem half_sum_doubleCommutator_eq [Fintype ι] {P : ι → Z →L[ℂ] Z}
    (hP : IsProjectionPartition P) {B : Z →L[ℂ] Z} (hB : IsOffDiagonal P B) :
    (1 / 2 : ℂ) • ∑ j, ((B * P j - P j * B) * P j - P j * (B * P j - P j * B)) = B := by
  have hterm : ∀ j, (B * P j - P j * B) * P j - P j * (B * P j - P j * B) =
      B * P j + P j * B := fun j ↦ by
    calc (B * P j - P j * B) * P j - P j * (B * P j - P j * B)
        = B * (P j * P j) - P j * B * P j - (P j * B * P j - (P j * P j) * B) := by
            simp only [sub_mul, mul_sub, mul_assoc]
      _ = B * P j + P j * B := by rw [hP.mul_self j, hB j]; abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hP.sum_eq_one,
    mul_one, one_mul, ← two_smul ℂ B, smul_smul]; norm_num

/-- Leibniz identity `Q' = Q' * Q + Q * Q'` for a path of idempotents `Q` on a set with unique
derivatives. -/
theorem hasDerivWithinAt_idem_eq {Q : ℝ → Z →L[ℂ] Z} {Q' : Z →L[ℂ] Z} {S : Set ℝ} {t : ℝ}
    (hu : UniqueDiffWithinAt ℝ S t) (hS : ∀ s ∈ S, Q s * Q s = Q s) (ht : t ∈ S)
    (hd : HasDerivWithinAt Q Q' S t) :
    Q' = Q' * Q t + Q t * Q' :=
  ((hd.congr (fun s hs ↦ hS s hs) (hS t ht)).derivWithin hu).symm.trans
    ((hd.mul hd).derivWithin hu)

/-- Diagonal vanishing `Q t * Q' * Q t = 0` for the derivative of an idempotent path. -/
theorem mul_hasDerivWithinAt_idem_mul_eq_zero {Q : ℝ → Z →L[ℂ] Z} {Q' : Z →L[ℂ] Z} {S : Set ℝ}
    {t : ℝ} (hu : UniqueDiffWithinAt ℝ S t) (hS : ∀ s ∈ S, Q s * Q s = Q s) (ht : t ∈ S)
    (hd : HasDerivWithinAt Q Q' S t) :
    Q t * Q' * Q t = 0 := by
  have h2 : Q t * Q' * Q t + Q t * Q' * Q t = Q t * Q' * Q t := by
    calc Q t * Q' * Q t + Q t * Q' * Q t
        = Q t * Q' * (Q t * Q t) + (Q t * Q t) * Q' * Q t := by rw [hS t ht]
      _ = Q t * (Q' * Q t + Q t * Q') * Q t := by simp only [mul_add, add_mul, mul_assoc]
      _ = Q t * Q' * Q t := by rw [← hasDerivWithinAt_idem_eq hu hS ht hd]
  simpa using sub_eq_zero.mpr h2

/-- Full-derivative diagonal vanishing `Q t * Q' * Q t = 0` for an idempotent path. -/
theorem mul_hasDerivAt_idem_mul_eq_zero {Q : ℝ → Z →L[ℂ] Z} {Q' : Z →L[ℂ] Z} {t : ℝ}
    (hQ : ∀ s, Q s * Q s = Q s) (hd : HasDerivAt Q Q' t) :
    Q t * Q' * Q t = 0 :=
  mul_hasDerivWithinAt_idem_mul_eq_zero uniqueDiffWithinAt_univ (fun s _ ↦ hQ s) (mem_univ t)
    hd.hasDerivWithinAt

/-- Diagonal vanishing `Q t * derivWithin Q (Icc a b) t * Q t = 0` for a differentiable idempotent
path on `[a, b]` (`a < b`). -/
theorem mul_derivWithin_idem_mul_eq_zero {Q : ℝ → Z →L[ℂ] Z} {a b t : ℝ} (hab : a < b)
    (hQ : ∀ s ∈ Icc a b, Q s * Q s = Q s) (ht : t ∈ Icc a b)
    (hd : DifferentiableWithinAt ℝ Q (Icc a b) t) :
    Q t * derivWithin Q (Icc a b) t * Q t = 0 :=
  mul_hasDerivWithinAt_idem_mul_eq_zero (uniqueDiffOn_Icc hab t ht) hQ ht hd.hasDerivWithinAt

/-- The **Kato parallel-transport generator** `∑ j, P_j'(t) P_j(t)` on `[a, b]`. -/
def katoGenerator [Fintype ι] (P : ι → ℝ → Z →L[ℂ] Z) (a b t : ℝ) : Z →L[ℂ] Z :=
  ∑ j, derivWithin (P j) (Icc a b) t * P j t

/-- Unfolding lemma for `ContinuousLinearMap.katoGenerator`. -/
theorem katoGenerator_def [Fintype ι] (P : ι → ℝ → Z →L[ℂ] Z) (a b t : ℝ) :
    katoGenerator P a b t = ∑ j, derivWithin (P j) (Icc a b) t * P j t := by rfl

/-- For the binary partition `![Q, 1 - Q]` of an idempotent path `Q` on `[a, b]` (`a < b`), the
Kato generator equals the commutator `[Q'(t), Q(t)] = Q'(t) * Q(t) - Q(t) * Q'(t)`. -/
theorem katoGenerator_binaryPartition {Q : ℝ → Z →L[ℂ] Z} {a b t : ℝ} (hab : a < b)
    (hQ : ∀ s ∈ Icc a b, Q s * Q s = Q s) (ht : t ∈ Icc a b)
    (hd : DifferentiableWithinAt ℝ Q (Icc a b) t) :
    katoGenerator (fun j s ↦ binaryPartition (Q s) j) a b t =
      derivWithin Q (Icc a b) t * Q t - Q t * derivWithin Q (Icc a b) t := by
  have hu := uniqueDiffOn_Icc hab t ht
  have hd1 : HasDerivWithinAt (fun s ↦ 1 - Q s) (-derivWithin Q (Icc a b) t) (Icc a b) t :=
    hd.hasDerivWithinAt.const_sub 1
  have hleib := hasDerivWithinAt_idem_eq hu hQ ht hd.hasDerivWithinAt
  rw [katoGenerator_def, Fin.sum_univ_two]
  change derivWithin Q (Icc a b) t * Q t +
      derivWithin (fun s ↦ 1 - Q s) (Icc a b) t * (1 - Q t) = _
  rw [hd1.derivWithin hu, mul_sub, mul_one, neg_mul, sub_neg_eq_add]
  calc derivWithin Q (Icc a b) t * Q t +
        (-derivWithin Q (Icc a b) t + derivWithin Q (Icc a b) t * Q t)
      = derivWithin Q (Icc a b) t * Q t +
          (-(derivWithin Q (Icc a b) t * Q t + Q t * derivWithin Q (Icc a b) t) +
            derivWithin Q (Icc a b) t * Q t) := by nth_rw 2 [hleib]
    _ = derivWithin Q (Icc a b) t * Q t - Q t * derivWithin Q (Icc a b) t := by abel

/-- Skew-product formula `katoGenerator P a b t = - ∑ j, P j t * P_j'(t)`. -/
theorem katoGenerator_eq_neg_sum_mul_derivWithin [Fintype ι] {P : ι → ℝ → Z →L[ℂ] Z}
    {a b t : ℝ} (hab : a < b) (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s))
    (ht : t ∈ Icc a b) (hd : ∀ j, DifferentiableWithinAt ℝ (P j) (Icc a b) t) :
    katoGenerator P a b t = -∑ j, P j t * derivWithin (P j) (Icc a b) t := by
  have hu := uniqueDiffOn_Icc hab t ht
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j, P j s)
      (∑ j, derivWithin (P j) (Icc a b) t) (Icc a b) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ (hd j).hasDerivWithinAt
  have hconst : HasDerivWithinAt (fun s ↦ ∑ j, P j s) 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) (1 : Z →L[ℂ] Z)).congr
      (fun s hs ↦ (hP s hs).sum_eq_one) (hP t ht).sum_eq_one
  have hsum0 : ∑ j, derivWithin (P j) (Icc a b) t = 0 :=
    (hsum.derivWithin hu).symm.trans (hconst.derivWithin hu)
  have hleib : ∀ j, derivWithin (P j) (Icc a b) t =
      derivWithin (P j) (Icc a b) t * P j t + P j t * derivWithin (P j) (Icc a b) t := fun j ↦
    hasDerivWithinAt_idem_eq hu (fun s hs ↦ (hP s hs).mul_self j) ht (hd j).hasDerivWithinAt
  refine eq_neg_of_add_eq_zero_left ?_
  rw [katoGenerator_def, ← Finset.sum_add_distrib]; simpa [← hleib] using hsum0

/-- Right-multiplication of `katoGenerator` by `P j t` collapses to `P_j'(t) * P j t`. -/
theorem katoGenerator_mul_proj [Fintype ι] {P : ι → ℝ → Z →L[ℂ] Z} {a b t : ℝ}
    (hP : IsProjectionPartition (fun j ↦ P j t)) (j : ι) :
    katoGenerator P a b t * P j t = derivWithin (P j) (Icc a b) t * P j t := by
  classical
  rw [katoGenerator_def, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, hP.mul_self j]
  · intro k _ hkj; rw [mul_assoc, hP.mul_eq_zero_of_ne hkj, mul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Left-multiplication of `katoGenerator` by `P j t` collapses to `- P j t * P_j'(t)`. -/
theorem proj_mul_katoGenerator [Fintype ι] {P : ι → ℝ → Z →L[ℂ] Z} {a b t : ℝ} (hab : a < b)
    (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s)) (ht : t ∈ Icc a b)
    (hd : ∀ k, DifferentiableWithinAt ℝ (P k) (Icc a b) t) (j : ι) :
    P j t * katoGenerator P a b t = -(P j t * derivWithin (P j) (Icc a b) t) := by
  classical
  rw [katoGenerator_eq_neg_sum_mul_derivWithin hab hP ht hd, mul_neg, Finset.mul_sum]; congr 1
  rw [Finset.sum_eq_single j]
  · rw [← mul_assoc, (hP t ht).mul_self j]
  · intro k _ hkj; rw [← mul_assoc, (hP t ht).mul_eq_zero_of_ne hkj.symm, zero_mul]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- **Off-diagonality of the Kato generator:** `P j t * K t * P j t = 0` for every `j`. -/
theorem isOffDiagonal_katoGenerator [Fintype ι] {P : ι → ℝ → Z →L[ℂ] Z} {a b t : ℝ}
    (hab : a < b) (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s)) (ht : t ∈ Icc a b)
    (hd : ∀ j, DifferentiableWithinAt ℝ (P j) (Icc a b) t) :
    IsOffDiagonal (fun j ↦ P j t) (katoGenerator P a b t) := fun j ↦ by
  rw [mul_assoc, katoGenerator_mul_proj (hP t ht) j, ← mul_assoc]
  exact mul_derivWithin_idem_mul_eq_zero hab (fun s hs ↦ (hP s hs).mul_self j) ht (hd j)

/-- **Fundamental Kato commutator identity:** `[K(t), P_j(t)] = P_j'(t)` on `[a, b]`. -/
theorem katoGenerator_comm_eq_derivWithin [Fintype ι] {P : ι → ℝ → Z →L[ℂ] Z} {a b t : ℝ}
    (hab : a < b) (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s)) (ht : t ∈ Icc a b)
    (hd : ∀ k, DifferentiableWithinAt ℝ (P k) (Icc a b) t) (j : ι) :
    katoGenerator P a b t * P j t - P j t * katoGenerator P a b t =
      derivWithin (P j) (Icc a b) t := by
  rw [katoGenerator_mul_proj (hP t ht) j, proj_mul_katoGenerator hab hP ht hd j, sub_neg_eq_add]
  exact (hasDerivWithinAt_idem_eq (uniqueDiffOn_Icc hab t ht)
    (fun s hs ↦ (hP s hs).mul_self j) ht (hd j).hasDerivWithinAt).symm

end ProjectionPartition

section KatoParallelTransport

private lemma eq_of_hasDerivWithinAt_zero_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b s t : ℝ}
    (hf : ∀ r ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : f t = f s := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ ↦ norm_zero.le) hs ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

private lemma contDiffOn_linearPropagator_extendIcc_left_nat {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {a b : ℝ} (hab : a < b) {M : ℝ → B}
    {m : ℕ} (hM : ContDiffOn ℝ m M (Icc a b)) (s : ℝ) :
    ContDiffOn ℝ m (fun t ↦ linearPropagator (extendIcc a b hab.le M) t s) (Icc a b) := by
  induction m with
  | zero =>
    exact contDiffOn_zero.mpr <| ((continuous_linearPropagator
      (continuous_extendIcc_of_continuousOn hab.le hM.continuousOn)).comp
        (continuous_id.prodMk continuous_const)).continuousOn
  | succ m ih =>
    have hd : ∀ t ∈ Icc a b, HasDerivWithinAt
        (fun τ ↦ linearPropagator (extendIcc a b hab.le M) τ s)
        (M t * linearPropagator (extendIcc a b hab.le M) t s) (Icc a b) t :=
      fun _ ht ↦ hasDerivWithinAt_linearPropagator_extendIcc_left hab.le hM.continuousOn ht s
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
    exact ((hM.of_le (by exact_mod_cast Nat.le_succ m)).mul
      (ih (hM.of_le (by exact_mod_cast Nat.le_succ m)))).congr
        fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)

private lemma contDiffOn_linearPropagator_extendIcc_right_nat {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {a b : ℝ} (hab : a < b) {M : ℝ → B}
    {m : ℕ} (hM : ContDiffOn ℝ m M (Icc a b)) (t : ℝ) :
    ContDiffOn ℝ m (fun s ↦ linearPropagator (extendIcc a b hab.le M) t s) (Icc a b) := by
  induction m with
  | zero =>
    exact contDiffOn_zero.mpr <| ((continuous_linearPropagator
      (continuous_extendIcc_of_continuousOn hab.le hM.continuousOn)).comp
        (continuous_const.prodMk continuous_id)).continuousOn
  | succ m ih =>
    have hd : ∀ s ∈ Icc a b, HasDerivWithinAt
        (fun σ ↦ linearPropagator (extendIcc a b hab.le M) t σ)
        (-(linearPropagator (extendIcc a b hab.le M) t s * M s)) (Icc a b) s :=
      fun _ hs ↦ hasDerivWithinAt_linearPropagator_extendIcc_right hab.le hM.continuousOn t hs
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun s hs ↦ (hd s hs).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
    exact ((ih (hM.of_le (by exact_mod_cast Nat.le_succ m))).mul
      (hM.of_le (by exact_mod_cast Nat.le_succ m))).neg.congr
        fun s hs ↦ (hd s hs).derivWithin (uniqueDiffOn_Icc hab s hs)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {ι : Type*} [Fintype ι]

/-- The **real-time Kato parallel-transport propagator** `W_P(t, s)` on `[a, b]` (`a ≤ b`),
defined as the two-parameter Dyson propagator of `extendIcc a b hab (katoGenerator P a b)`. -/
def katoPropagator (P : ι → ℝ → Z →L[ℂ] Z) (a b : ℝ) (hab : a ≤ b) (t s : ℝ) : Z →L[ℂ] Z :=
  linearPropagator (extendIcc a b hab (katoGenerator P a b)) t s

/-- Unfolding lemma for `ContinuousLinearMap.katoPropagator`. -/
theorem katoPropagator_def (P : ι → ℝ → Z →L[ℂ] Z) (a b : ℝ) (hab : a ≤ b) (t s : ℝ) :
    katoPropagator P a b hab t s =
      linearPropagator (extendIcc a b hab (katoGenerator P a b)) t s := by rfl

/-- If each `P j` is `C^{m + 1}` on `[a, b]` (`a < b`), then `katoGenerator P a b` is `C^m` on
`[a, b]`. -/
theorem contDiffOn_katoGenerator {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    {m : WithTop ℕ∞} (hP : ∀ j, ContDiffOn ℝ (m + 1) (P j) (Icc a b)) :
    ContDiffOn ℝ m (katoGenerator P a b) (Icc a b) :=
  ContDiffOn.sum fun j _ ↦ ((hP j).derivWithin (uniqueDiffOn_Icc hab) le_rfl).mul
    ((hP j).of_le le_self_add)

/-- Continuity of `katoGenerator P a b` on `[a, b]` when each `P j` is `C^1` on `[a, b]`. -/
theorem continuousOn_katoGenerator {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    (hP : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) :
    ContinuousOn (katoGenerator P a b) (Icc a b) :=
  (contDiffOn_katoGenerator hab (m := 0) (by simpa using hP)).continuousOn

private lemma continuous_extendIcc_katoGenerator {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ}
    (hab : a ≤ b) (hP : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) :
    Continuous (extendIcc a b hab (katoGenerator P a b)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact continuous_extendIcc_of_continuousOn le_rfl (by simp [continuousOn_singleton])
  · exact continuous_extendIcc_of_continuousOn hab (continuousOn_katoGenerator hlt hP)

variable [CompleteSpace Z]

/-- Identity at coinciding times: `katoPropagator P a b hab s s = 1`. -/
@[simp]
theorem katoPropagator_self {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a ≤ b)
    (hP : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (s : ℝ) :
    katoPropagator P a b hab s s = 1 :=
  linearPropagator_self (continuous_extendIcc_katoGenerator hab hP) s

/-- Chapman–Kolmogorov cocycle identity for `katoPropagator`. -/
theorem katoPropagator_mul_katoPropagator {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a ≤ b)
    (hP : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (t r s : ℝ) :
    katoPropagator P a b hab t r * katoPropagator P a b hab r s =
      katoPropagator P a b hab t s :=
  linearPropagator_mul_linearPropagator (continuous_extendIcc_katoGenerator hab hP) t r s

/-- Two-sided inverse identity `W(t, s) * W(s, t) = 1` for `katoPropagator`. -/
theorem katoPropagator_mul_swap {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a ≤ b)
    (hP : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (t s : ℝ) :
    katoPropagator P a b hab t s * katoPropagator P a b hab s t = 1 :=
  linearPropagator_mul_swap (continuous_extendIcc_katoGenerator hab hP) t s

/-- Forward differential equation `∂_t W(t, s) = K(t) * W(t, s)` within `[a, b]`. -/
theorem hasDerivWithinAt_katoPropagator_left {P : ι → ℝ → Z →L[ℂ] Z} {a b t : ℝ} (hab : a < b)
    (hP : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (ht : t ∈ Icc a b) (s : ℝ) :
    HasDerivWithinAt (fun τ ↦ katoPropagator P a b hab.le τ s)
      (katoGenerator P a b t * katoPropagator P a b hab.le t s) (Icc a b) t :=
  hasDerivWithinAt_linearPropagator_extendIcc_left hab.le (continuousOn_katoGenerator hab hP) ht s

/-- Backward differential equation `∂_s W(t, s) = - W(t, s) * K(s)` within `[a, b]`. -/
theorem hasDerivWithinAt_katoPropagator_right {P : ι → ℝ → Z →L[ℂ] Z} {a b s : ℝ} (hab : a < b)
    (hP : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (t : ℝ) (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun σ ↦ katoPropagator P a b hab.le t σ)
      (-(katoPropagator P a b hab.le t s * katoGenerator P a b s)) (Icc a b) s :=
  hasDerivWithinAt_linearPropagator_extendIcc_right hab.le (continuousOn_katoGenerator hab hP) t hs

/-- `C^m` (in particular `C^∞` when `m = ⊤`) regularity of `t ↦ katoPropagator P a b hab.le t s`
on `[a, b]` when each `P j` is `C^{m + 1}` on `[a, b]`. -/
theorem contDiffOn_katoPropagator_left {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    {m : ℕ∞} (hP : ∀ j, ContDiffOn ℝ (m + 1) (P j) (Icc a b)) (s : ℝ) :
    ContDiffOn ℝ m (fun t ↦ katoPropagator P a b hab.le t s) (Icc a b) := by
  rw [contDiffOn_iff_forall_nat_le]; intro k hk
  exact contDiffOn_linearPropagator_extendIcc_left_nat hab
    ((contDiffOn_katoGenerator hab hP).of_le (by exact_mod_cast hk)) s

/-- `C^m` (in particular `C^∞` when `m = ⊤`) regularity of `s ↦ katoPropagator P a b hab.le t s`
on `[a, b]` when each `P j` is `C^{m + 1}` on `[a, b]`. -/
theorem contDiffOn_katoPropagator_right {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    {m : ℕ∞} (hP : ∀ j, ContDiffOn ℝ (m + 1) (P j) (Icc a b)) (t : ℝ) :
    ContDiffOn ℝ m (fun s ↦ katoPropagator P a b hab.le t s) (Icc a b) := by
  rw [contDiffOn_iff_forall_nat_le]; intro k hk
  exact contDiffOn_linearPropagator_extendIcc_right_nat hab
    ((contDiffOn_katoGenerator hab hP).of_le (by exact_mod_cast hk)) t

/-- **Kato's Intertwining Theorem.** For any `C^1` projection partition `P` on `[a, b]`, the Kato
propagator intertwines the projections: `W(t, s) * P j s = P j t * W(t, s)` for all
`s, t ∈ [a, b]`. -/
theorem katoPropagator_intertwines {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a ≤ b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun k ↦ P k r))
    (hP_reg : ∀ k, ContDiffOn ℝ 1 (P k) (Icc a b))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (j : ι) :
    katoPropagator P a b hab t s * P j s = P j t * katoPropagator P a b hab t s := by
  rcases hab.eq_or_lt with heq | hlt
  · subst heq
    rw [le_antisymm ht.2 ht.1, le_antisymm hs.2 hs.1, katoPropagator_self le_rfl hP_reg,
      one_mul, mul_one]
  · let ψ : ℝ → Z →L[ℂ] Z :=
      fun r ↦ katoPropagator P a b hab t r * P j r * katoPropagator P a b hab r s
    have hderiv : ∀ r ∈ Icc a b, HasDerivWithinAt ψ 0 (Icc a b) r := fun r hr ↦ by
      have hdPj := ((hP_reg j).differentiableOn one_ne_zero r hr).hasDerivWithinAt
      have hd1 := hasDerivWithinAt_katoPropagator_right hlt hP_reg t hr
      have hd2 := hasDerivWithinAt_katoPropagator_left hlt hP_reg hr s
      have hcomm := katoGenerator_comm_eq_derivWithin hlt hP_part hr
        (fun k ↦ (hP_reg k).differentiableOn one_ne_zero r hr) j
      refine ((hd1.mul hdPj).mul hd2).congr_deriv ?_
      calc (-(katoPropagator P a b hab t r * katoGenerator P a b r) * P j r +
              katoPropagator P a b hab t r * derivWithin (P j) (Icc a b) r) *
              katoPropagator P a b hab r s +
            katoPropagator P a b hab t r * P j r *
              (katoGenerator P a b r * katoPropagator P a b hab r s)
          = katoPropagator P a b hab t r *
              (-(katoGenerator P a b r * P j r - P j r * katoGenerator P a b r) +
                derivWithin (P j) (Icc a b) r) *
              katoPropagator P a b hab r s := by
            simp only [neg_mul, add_mul, mul_add, sub_mul, mul_sub, mul_neg, mul_assoc]; abel
        _ = 0 := by rw [hcomm, neg_add_cancel, mul_zero, zero_mul]
    simpa only [ψ, katoPropagator_self hab hP_reg, one_mul, mul_one] using
      (eq_of_hasDerivWithinAt_zero_Icc hderiv hs ht).symm

/-- **Adiabatic Intertwining and Dynamical-Phase Factorization.** If `G(t)` commutes with every
`P j t` on `[a, b]` (`a < b`), then for any scalar `c : ℂ` (e.g. `c = ε⁻¹`), the propagator
`Y(t, s)` of `c • G + K` factors as `W(t, a) * Φ(t, s) * W(a, s)`, where `Φ` is the propagator of
`t ↦ c • (W(a, t) * G(t) * W(t, a))` and commutes with `P j a`, so `Y` intertwines `P j`. -/
theorem adiabaticPropagator_eq_katoPropagator_mul {P : ι → ℝ → Z →L[ℂ] Z}
    {G : ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun k ↦ P k r))
    (hP_reg : ∀ k, ContDiffOn ℝ 1 (P k) (Icc a b))
    (hG_cont : ContinuousOn G (Icc a b))
    (hG_comm : ∀ r ∈ Icc a b, ∀ k, G r * P k r = P k r * G r)
    (c : ℂ) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (j : ι) :
    let W := katoPropagator P a b hab.le
    let Gtilde : ℝ → Z →L[ℂ] Z := fun r ↦ W a r * G r * W r a
    let Φ := linearPropagator (extendIcc a b hab.le (fun r ↦ c • Gtilde r))
    let Y := linearPropagator (extendIcc a b hab.le (fun r ↦ c • G r + katoGenerator P a b r))
    Y t s = W t a * Φ t s * W a s ∧
      Φ t s * P j a = P j a * Φ t s ∧
      Y t s * P j s = P j t * Y t s := by
  intro W Gtilde Φ Y
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hW_cont_r : ContinuousOn (fun r ↦ W a r) (Icc a b) :=
    (contDiffOn_katoPropagator_right hab (m := 0) (by simpa using hP_reg) a).continuousOn
  have hW_cont_l : ContinuousOn (fun r ↦ W r a) (Icc a b) :=
    (contDiffOn_katoPropagator_left hab (m := 0) (by simpa using hP_reg) a).continuousOn
  have hGt_cont : ContinuousOn (fun r ↦ c • Gtilde r) (Icc a b) :=
    ((hW_cont_r.mul hG_cont).mul hW_cont_l).const_smul c
  have hYK_cont : ContinuousOn (fun r ↦ c • G r + katoGenerator P a b r) (Icc a b) :=
    (hG_cont.const_smul c).add (continuousOn_katoGenerator hab hP_reg)
  have hGt_comm : ∀ r ∈ Icc a b, Gtilde r * P j a = P j a * Gtilde r := fun r hr ↦ by
    have h1 : W r a * P j a = P j r * W r a :=
      katoPropagator_intertwines hab.le hP_part hP_reg hr ha j
    have h2 : W a r * P j r = P j a * W a r :=
      katoPropagator_intertwines hab.le hP_part hP_reg ha hr j
    calc W a r * G r * W r a * P j a
        = W a r * G r * (W r a * P j a) := by rw [mul_assoc]
      _ = W a r * (G r * P j r) * W r a := by rw [h1]; simp only [mul_assoc]
      _ = (W a r * P j r) * G r * W r a := by rw [hG_comm r hr j]; simp only [mul_assoc]
      _ = P j a * (W a r * G r * W r a) := by rw [h2]; simp only [mul_assoc]
  have hΦ_comm : Φ t s * P j a = P j a * Φ t s := by
    let χ : ℝ → Z →L[ℂ] Z := fun r ↦ Φ t r * P j a * Φ r s
    have hdχ : ∀ r ∈ Icc a b, HasDerivWithinAt χ 0 (Icc a b) r := fun r hr ↦ by
      have hd1 := hasDerivWithinAt_linearPropagator_extendIcc_right hab.le hGt_cont t hr
      have hd2 := hasDerivWithinAt_linearPropagator_extendIcc_left hab.le hGt_cont hr s
      refine ((hd1.mul_const (P j a)).mul hd2).congr_deriv ?_
      simp only [neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [← mul_assoc (Gtilde r) (P j a), hGt_comm r hr, mul_assoc]; abel
    have hself := continuous_extendIcc_of_continuousOn hab.le hGt_cont
    simpa only [χ, Φ, linearPropagator_self hself, one_mul, mul_one] using
      (eq_of_hasDerivWithinAt_zero_Icc hdχ hs ht).symm
  have hfac : Y t s = W t a * Φ t s * W a s := by
    let Zf : ℝ → Z →L[ℂ] Z := fun r ↦ Y s r * (W r a * Φ r s * W a s)
    have hdZf : ∀ r ∈ Icc a b, HasDerivWithinAt Zf 0 (Icc a b) r := fun r hr ↦ by
      have hdY := hasDerivWithinAt_linearPropagator_extendIcc_right hab.le hYK_cont s hr
      have hdW := hasDerivWithinAt_katoPropagator_left hab hP_reg hr a
      have hdΦ := hasDerivWithinAt_linearPropagator_extendIcc_left hab.le hGt_cont hr s
      have hdZ1 : HasDerivWithinAt (fun r ↦ W r a * Φ r s * W a s)
          ((c • G r + katoGenerator P a b r) * (W r a * Φ r s * W a s)) (Icc a b) r := by
        refine ((hdW.mul hdΦ).mul_const (W a s)).congr_deriv ?_
        have hWW : W r a * W a r = 1 := katoPropagator_mul_swap hab.le hP_reg r a
        calc (katoGenerator P a b r * W r a * Φ r s + W r a * (c • Gtilde r * Φ r s)) * W a s
            = katoGenerator P a b r * (W r a * Φ r s * W a s) +
                c • ((W r a * W a r) * G r * W r a * Φ r s * W a s) := by
              simp only [Gtilde, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
          _ = (c • G r + katoGenerator P a b r) * (W r a * Φ r s * W a s) := by
              rw [hWW, one_mul]; simp only [add_mul, smul_mul_assoc, mul_assoc]; abel
      exact (hdY.mul hdZ1).congr_deriv (by simp only [neg_mul, mul_assoc, neg_add_cancel])
    have hYself := continuous_extendIcc_of_continuousOn hab.le hYK_cont
    have hΦself := continuous_extendIcc_of_continuousOn hab.le hGt_cont
    have h1 : Y s t * (W t a * Φ t s * W a s) = 1 := by
      rw [show Y s t * (W t a * Φ t s * W a s) = Zf t from rfl,
        eq_of_hasDerivWithinAt_zero_Icc hdZf hs ht]
      simp only [Zf, Y, Φ, W, linearPropagator_self hYself, linearPropagator_self hΦself,
        mul_one, katoPropagator_mul_swap hab.le hP_reg s a]
    calc Y t s = Y t s * (Y s t * (W t a * Φ t s * W a s)) := by rw [h1, mul_one]
      _ = (Y t s * Y s t) * (W t a * Φ t s * W a s) := by rw [← mul_assoc]
      _ = W t a * Φ t s * W a s := by rw [linearPropagator_mul_swap hYself t s, one_mul]
  refine ⟨hfac, hΦ_comm, ?_⟩
  have hWa : W a s * P j s = P j a * W a s :=
    katoPropagator_intertwines hab.le hP_part hP_reg ha hs j
  have hWt : W t a * P j a = P j t * W t a :=
    katoPropagator_intertwines hab.le hP_part hP_reg ht ha j
  calc Y t s * P j s
      = W t a * Φ t s * (W a s * P j s) := by rw [hfac, mul_assoc]
    _ = W t a * (Φ t s * P j a) * W a s := by rw [hWa]; simp only [mul_assoc]
    _ = (W t a * P j a) * Φ t s * W a s := by rw [hΦ_comm]; simp only [mul_assoc]
    _ = P j t * Y t s := by rw [hWt, hfac]; simp only [mul_assoc]

/-- **Scalar-block dynamical phase evaluation.** If `G(t) * P j t = g t • P j t` on `[a, b]`,
then `Φ(t, s) * P j a = Complex.exp (c * ∫ u in s..t, g u) • P j a` for `s, t ∈ [a, b]`. -/
theorem dynamicalPhasePropagator_mul_proj_eq_exp {P : ι → ℝ → Z →L[ℂ] Z}
    {G : ℝ → Z →L[ℂ] Z} {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun k ↦ P k r))
    (hP_reg : ∀ k, ContDiffOn ℝ 1 (P k) (Icc a b))
    (hG_cont : ContinuousOn G (Icc a b))
    (hG_comm : ∀ r ∈ Icc a b, ∀ k, G r * P k r = P k r * G r)
    (hg_cont : ContinuousOn g (Icc a b))
    {j : ι} (hG_scalar : ∀ r ∈ Icc a b, G r * P j r = g r • P j r)
    (c : ℂ) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    let W := katoPropagator P a b hab.le
    let Φ := linearPropagator (extendIcc a b hab.le (fun r ↦ c • (W a r * G r * W r a)))
    Φ t s * P j a = Complex.exp (c * ∫ u in s..t, g u) • P j a := by
  intro W Φ
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hW_cont_r : ContinuousOn (fun r ↦ W a r) (Icc a b) :=
    (contDiffOn_katoPropagator_right hab (m := 0) (by simpa using hP_reg) a).continuousOn
  have hW_cont_l : ContinuousOn (fun r ↦ W r a) (Icc a b) :=
    (contDiffOn_katoPropagator_left hab (m := 0) (by simpa using hP_reg) a).continuousOn
  have hGt_cont : ContinuousOn (fun r ↦ c • (W a r * G r * W r a)) (Icc a b) :=
    ((hW_cont_r.mul hG_cont).mul hW_cont_l).const_smul c
  have hg_ext := continuous_extendIcc_of_continuousOn hab.le hg_cont
  let φ : ℝ → ℂ := fun r ↦ ∫ u in s..r, extendIcc a b hab.le g u
  let ψ : ℝ → Z →L[ℂ] Z := fun r ↦ Complex.exp (-(c * φ r)) • (Φ r s * P j a)
  have hdψ : ∀ r ∈ Icc a b, HasDerivWithinAt ψ 0 (Icc a b) r := fun r hr ↦ by
    have hdφ : HasDerivWithinAt φ (g r) (Icc a b) r := by
      simpa only [extendIcc_of_mem hab.le g hr] using
        (hg_ext.integral_hasStrictDerivAt s r).hasDerivAt.hasDerivWithinAt (s := Icc a b)
    have hdexp : HasDerivWithinAt (fun r ↦ Complex.exp (-(c * φ r)))
        (Complex.exp (-(c * φ r)) * (-(c * g r))) (Icc a b) r :=
      ((hdφ.const_mul c).neg).cexp
    have hdΦ : HasDerivWithinAt (fun r ↦ Φ r s * P j a)
        ((c * g r) • (Φ r s * P j a)) (Icc a b) r := by
      have hcomm : Φ r s * P j a = P j a * Φ r s :=
        (adiabaticPropagator_eq_katoPropagator_mul hab hP_part hP_reg hG_cont
          hG_comm c hr hs j).2.1
      have h1 : W r a * P j a = P j r * W r a :=
        katoPropagator_intertwines hab.le hP_part hP_reg hr ha j
      have h2 : W a r * P j r = P j a * W a r :=
        katoPropagator_intertwines hab.le hP_part hP_reg ha hr j
      have hscal : W a r * G r * W r a * P j a = g r • P j a := by
        calc W a r * G r * W r a * P j a
            = W a r * (G r * P j r) * W r a := by
              rw [mul_assoc _ (W r a), h1]; simp only [mul_assoc]
          _ = g r • ((W a r * P j r) * W r a) := by
              rw [hG_scalar r hr, mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = g r • P j a := by
              rw [h2, mul_assoc, show W a r * W r a = 1 from
                katoPropagator_mul_swap hab.le hP_reg a r, mul_one]
      refine ((hasDerivWithinAt_linearPropagator_extendIcc_left hab.le hGt_cont hr s).mul_const
        (P j a)).congr_deriv ?_
      rw [mul_assoc, hcomm, smul_mul_assoc, ← mul_assoc _ (P j a), hscal, smul_mul_assoc,
        smul_smul]
    exact (hdexp.smul hdΦ).congr_deriv (by rw [smul_smul, mul_neg, neg_smul, add_neg_cancel])
  have heq := eq_of_hasDerivWithinAt_zero_Icc hdψ hs ht
  have hself := continuous_extendIcc_of_continuousOn hab.le hGt_cont
  have hφt : φ t = ∫ u in s..t, g u := intervalIntegral.integral_congr fun u hu ↦
    extendIcc_of_mem hab.le g ((ordConnected_Icc.uIcc_subset hs ht) hu)
  have h0 : ψ s = P j a := by
    simp only [ψ, φ, intervalIntegral.integral_same, mul_zero, neg_zero, Complex.exp_zero,
      one_smul, Φ, linearPropagator_self hself, one_mul]
  calc Φ t s * P j a
      = Complex.exp (c * φ t) • ψ t := by
          simp only [ψ, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    _ = Complex.exp (c * ∫ u in s..t, g u) • P j a := by rw [heq, h0, hφt]

/-- **Full scalar-block dynamical phase expansion.** When `G(t) * P j t = g j t • P j t` holds for
every `j`, `Φ(t, s) = ∑ j, Complex.exp (c * ∫ u in s..t, g j u) • P j a`. -/
theorem dynamicalPhasePropagator_eq_sum_exp {P : ι → ℝ → Z →L[ℂ] Z}
    {G : ℝ → Z →L[ℂ] Z} {g : ι → ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun k ↦ P k r))
    (hP_reg : ∀ k, ContDiffOn ℝ 1 (P k) (Icc a b))
    (hG_cont : ContinuousOn G (Icc a b))
    (hG_comm : ∀ r ∈ Icc a b, ∀ k, G r * P k r = P k r * G r)
    (hg_cont : ∀ k, ContinuousOn (g k) (Icc a b))
    (hG_scalar : ∀ k, ∀ r ∈ Icc a b, G r * P k r = g k r • P k r)
    (c : ℂ) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    let W := katoPropagator P a b hab.le
    linearPropagator (extendIcc a b hab.le (fun r ↦ c • (W a r * G r * W r a))) t s =
      ∑ j, Complex.exp (c * ∫ u in s..t, g j u) • P j a := by
  intro W
  calc linearPropagator (extendIcc a b hab.le (fun r ↦ c • (W a r * G r * W r a))) t s
      = linearPropagator (extendIcc a b hab.le (fun r ↦ c • (W a r * G r * W r a))) t s *
          ∑ j, P j a := by rw [(hP_part a (left_mem_Icc.mpr hab.le)).sum_eq_one, mul_one]
    _ = ∑ j, linearPropagator (extendIcc a b hab.le (fun r ↦ c • (W a r * G r * W r a))) t s *
          P j a := Finset.mul_sum _ _ _
    _ = ∑ j, Complex.exp (c * ∫ u in s..t, g j u) • P j a := Finset.sum_congr rfl fun j _ ↦
        dynamicalPhasePropagator_mul_proj_eq_exp hab hP_part hP_reg hG_cont hG_comm
          (hg_cont j) (hG_scalar j) c ht hs

end KatoParallelTransport

section KatoHilbertUnitarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

/-- On a complex Hilbert space, if each `P j` is self-adjoint on `[a, b]` (`a < b`), then the Kato
generator is skew-adjoint (`star (K t) = - K t`) on `[a, b]`. -/
theorem star_katoGenerator_eq_neg {P : ι → ℝ → H →L[ℂ] H} {a b t : ℝ} (hab : a < b)
    (hP_part : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s))
    (hP_sa : ∀ s ∈ Icc a b, ∀ j, IsSelfAdjoint (P j s))
    (ht : t ∈ Icc a b) (hd : ∀ j, DifferentiableWithinAt ℝ (P j) (Icc a b) t) :
    star (katoGenerator P a b t) = -katoGenerator P a b t := by
  have hu := uniqueDiffOn_Icc hab t ht
  have hterm : ∀ j, star (derivWithin (P j) (Icc a b) t * P j t) =
      P j t * derivWithin (P j) (Icc a b) t := fun j ↦ by
    have hst : HasDerivWithinAt (P j) (star (derivWithin (P j) (Icc a b) t)) (Icc a b) t :=
      (hd j).hasDerivWithinAt.star.congr (fun s hs ↦ (hP_sa s hs j).star_eq.symm)
        (hP_sa t ht j).star_eq.symm
    rw [star_mul, (hP_sa t ht j).star_eq, (hst.derivWithin hu).symm]
  calc star (katoGenerator P a b t)
      = ∑ j, star (derivWithin (P j) (Icc a b) t * P j t) := by rw [katoGenerator_def, star_sum]
    _ = ∑ j, P j t * derivWithin (P j) (Icc a b) t := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = -katoGenerator P a b t := by
        rw [katoGenerator_eq_neg_sum_mul_derivWithin hab hP_part ht hd, neg_neg]

/-- **Unitarity of Kato parallel transport on Hilbert spaces.** If each `P j t` is self-adjoint on
`[a, b]` (`a < b`), then `katoPropagator P a b hab.le t s` lies in `unitary (H →L[ℂ] H)`. -/
theorem katoPropagator_mem_unitary {P : ι → ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a < b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun j ↦ P j r))
    (hP_sa : ∀ r ∈ Icc a b, ∀ j, IsSelfAdjoint (P j r))
    (hP_reg : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (t s : ℝ) :
    katoPropagator P a b hab.le t s ∈ unitary (H →L[ℂ] H) := by
  let Kext := extendIcc a b hab.le (katoGenerator P a b)
  have hK_cont : Continuous Kext := continuous_extendIcc_katoGenerator hab.le hP_reg
  have hskew : ∀ r, star (Kext r) = -Kext r := fun r ↦ by
    dsimp only [Kext]; rw [extendIcc_apply]
    exact star_katoGenerator_eq_neg hab hP_part hP_sa (Set.projIcc a b hab.le r).property
      fun j ↦ (hP_reg j).differentiableOn one_ne_zero _ (Set.projIcc a b hab.le r).property
  have hright : dysonSeries (-Kext) s ∈ unitary (H →L[ℂ] H) :=
    dysonSeries_mem_unitary hK_cont.neg (fun r ↦ by simp [hskew r]) s
  have hleft : dysonSeriesLeft Kext t ∈ unitary (H →L[ℂ] H) := by
    have hmem_t : dysonSeries (-Kext) t ∈ unitary (H →L[ℂ] H) :=
      dysonSeries_mem_unitary hK_cont.neg (fun r ↦ by simp [hskew r]) t
    have hstar_eq : star (dysonSeries (-Kext) t) = dysonSeriesLeft Kext t := by
      calc star (dysonSeries (-Kext) t)
          = star (dysonSeries (-Kext) t) * (dysonSeries (-Kext) t * dysonSeriesLeft Kext t) := by
              rw [dysonSeries_neg_mul_dysonSeriesLeft hK_cont t, mul_one]
        _ = (star (dysonSeries (-Kext) t) * dysonSeries (-Kext) t) * dysonSeriesLeft Kext t := by
              rw [mul_assoc]
        _ = dysonSeriesLeft Kext t := by rw [Unitary.star_mul_self_of_mem hmem_t, one_mul]
    exact hstar_eq ▸ Unitary.star_mem hmem_t
  rw [katoPropagator_def, linearPropagator_def]
  exact Submonoid.mul_mem _ hleft hright

/-- Adjoint-swap identity `adjoint (W(t, s)) = W(s, t)` on Hilbert spaces. -/
theorem katoPropagator_adjoint {P : ι → ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a < b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun j ↦ P j r))
    (hP_sa : ∀ r ∈ Icc a b, ∀ j, IsSelfAdjoint (P j r))
    (hP_reg : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (t s : ℝ) :
    (katoPropagator P a b hab.le t s).adjoint = katoPropagator P a b hab.le s t := by
  have hu := katoPropagator_mem_unitary hab hP_part hP_sa hP_reg t s
  change star (katoPropagator P a b hab.le t s) = katoPropagator P a b hab.le s t
  calc star (katoPropagator P a b hab.le t s)
      = star (katoPropagator P a b hab.le t s) *
          (katoPropagator P a b hab.le t s * katoPropagator P a b hab.le s t) := by
            rw [katoPropagator_mul_swap hab.le hP_reg t s, mul_one]
    _ = (star (katoPropagator P a b hab.le t s) * katoPropagator P a b hab.le t s) *
          katoPropagator P a b hab.le s t := by rw [mul_assoc]
    _ = katoPropagator P a b hab.le s t := by rw [Unitary.star_mul_self_of_mem hu, one_mul]

/-- Operator-norm bound `‖W(t, s)‖ ≤ 1` for self-adjoint projection partitions on Hilbert space. -/
theorem norm_katoPropagator_le_one {P : ι → ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a < b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun j ↦ P j r))
    (hP_sa : ∀ r ∈ Icc a b, ∀ j, IsSelfAdjoint (P j r))
    (hP_reg : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (t s : ℝ) :
    ‖katoPropagator P a b hab.le t s‖ ≤ 1 := by
  have hu := katoPropagator_mem_unitary hab hP_part hP_sa hP_reg t s
  exact opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, norm_map_of_mem_unitary hu x]

/-- Exact unit operator norm `‖W(t, s)‖ = 1` on a nontrivial Hilbert space. -/
theorem norm_katoPropagator_eq_one [Nontrivial H] {P : ι → ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a < b)
    (hP_part : ∀ r ∈ Icc a b, IsProjectionPartition (fun j ↦ P j r))
    (hP_sa : ∀ r ∈ Icc a b, ∀ j, IsSelfAdjoint (P j r))
    (hP_reg : ∀ j, ContDiffOn ℝ 1 (P j) (Icc a b)) (t s : ℝ) :
    ‖katoPropagator P a b hab.le t s‖ = 1 := by
  refine le_antisymm (norm_katoPropagator_le_one hab hP_part hP_sa hP_reg t s) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hu := katoPropagator_mem_unitary hab hP_part hP_sa hP_reg t s
  have hle := (katoPropagator P a b hab.le t s).le_opNorm x
  rw [norm_map_of_mem_unitary hu x] at hle
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx)).mp hle

end KatoHilbertUnitarity

/-! ### Algebraic Discrete Scalar-Block Commutator Inverse -/

section DiscreteCommutatorInv

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {ι : Type*} [Fintype ι]

/-- The **discrete scalar-block commutator inverse**
`∑ k ≠ j, (g k - g j)⁻¹ • (P j * B * P k + P k * B * P j)` associated with a finite projection
family `P : ι → Z →L[ℂ] Z` and scalar eigenvalues `g : ι → ℂ`. -/
def discreteCommutatorInv (P : ι → Z →L[ℂ] Z) (g : ι → ℂ) (j : ι) (B : Z →L[ℂ] Z) : Z →L[ℂ] Z :=
  ∑ k ∈ @Finset.erase ι (Classical.decEq ι) Finset.univ j,
    (g k - g j)⁻¹ • (P j * B * P k + P k * B * P j)

/-- Unfolding lemma for `ContinuousLinearMap.discreteCommutatorInv`. -/
theorem discreteCommutatorInv_def [inst : DecidableEq ι] (P : ι → Z →L[ℂ] Z) (g : ι → ℂ) (j : ι)
    (B : Z →L[ℂ] Z) :
    discreteCommutatorInv P g j B =
      ∑ k ∈ Finset.univ.erase j, (g k - g j)⁻¹ • (P j * B * P k + P k * B * P j) := by
  unfold discreteCommutatorInv; rw [Subsingleton.elim (Classical.decEq ι) inst]

@[simp]
theorem discreteCommutatorInv_zero (P : ι → Z →L[ℂ] Z) (g : ι → ℂ) (j : ι) :
    discreteCommutatorInv P g j 0 = 0 := by classical simp [discreteCommutatorInv_def]

/-- Additivity of `ContinuousLinearMap.discreteCommutatorInv` in `B`. -/
theorem discreteCommutatorInv_add (P : ι → Z →L[ℂ] Z) (g : ι → ℂ) (j : ι) (B₁ B₂ : Z →L[ℂ] Z) :
    discreteCommutatorInv P g j (B₁ + B₂) =
      discreteCommutatorInv P g j B₁ + discreteCommutatorInv P g j B₂ := by
  classical
  rw [discreteCommutatorInv_def, discreteCommutatorInv_def, discreteCommutatorInv_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_add]; congr 1; simp only [mul_add, add_mul]; abel

/-- Scalar homogeneity of `ContinuousLinearMap.discreteCommutatorInv` in `B`. -/
theorem discreteCommutatorInv_smul (P : ι → Z →L[ℂ] Z) (g : ι → ℂ) (j : ι) (c : ℂ)
    (B : Z →L[ℂ] Z) :
    discreteCommutatorInv P g j (c • B) = c • discreteCommutatorInv P g j B := by
  classical
  rw [discreteCommutatorInv_def, discreteCommutatorInv_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]; rw [smul_comm]

/-- Triangle-inequality operator-norm bound for `ContinuousLinearMap.discreteCommutatorInv`. -/
theorem norm_discreteCommutatorInv_le [DecidableEq ι] (P : ι → Z →L[ℂ] Z) (g : ι → ℂ) (j : ι)
    (B : Z →L[ℂ] Z) :
    ‖discreteCommutatorInv P g j B‖ ≤
      ∑ k ∈ Finset.univ.erase j, ‖g k - g j‖⁻¹ * 2 * ‖P j‖ * ‖P k‖ * ‖B‖ := by
  rw [discreteCommutatorInv_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, norm_inv]
  have h1 := ((P j * B).opNorm_comp_le (P k)).trans
    (mul_le_mul_of_nonneg_right ((P j).opNorm_comp_le B) (norm_nonneg _))
  have h2 := ((P k * B).opNorm_comp_le (P j)).trans
    (mul_le_mul_of_nonneg_right ((P k).opNorm_comp_le B) (norm_nonneg _))
  have hsum : ‖P j * B * P k + P k * B * P j‖ ≤ 2 * ‖P j‖ * ‖P k‖ * ‖B‖ :=
    (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by ring)

/-- **Off-diagonality of `discreteCommutatorInv`.** For any projection partition `P`,
`discreteCommutatorInv P g j B` is off-diagonal with respect to `P`. -/
theorem isOffDiagonal_discreteCommutatorInv {P : ι → Z →L[ℂ] Z} (hP : IsProjectionPartition P)
    (g : ι → ℂ) (j : ι) (B : Z →L[ℂ] Z) :
    IsOffDiagonal P (discreteCommutatorInv P g j B) := fun m ↦ by
  classical
  rw [discreteCommutatorInv_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  by_cases hmj : m = j
  · subst hmj
    have h1 : P m * (P m * B * P k) * P m = P m * P m * B * (P k * P m) := by simp only [mul_assoc]
    have h2 : P m * (P k * B * P m) * P m = (P m * P k) * B * P m * P m := by simp only [mul_assoc]
    rw [h1, h2, hP.mul_eq_zero_of_ne hkj, hP.mul_eq_zero_of_ne hkj.symm]; simp
  · have h1 : P m * (P j * B * P k) * P m = (P m * P j) * B * P k * P m := by simp only [mul_assoc]
    have h2 : P m * (P k * B * P j) * P m = P m * P k * B * (P j * P m) := by simp only [mul_assoc]
    rw [h1, h2, hP.mul_eq_zero_of_ne hmj, hP.mul_eq_zero_of_ne (Ne.symm hmj)]; simp

/-- **Algebraic discrete Sylvester commutator identity.** If `P` is a projection partition,
`G = ∑ k, g k • P k`, and `g k ≠ g j` for all `k ≠ j`, then
`G * discreteCommutatorInv P g j B - discreteCommutatorInv P g j B * G = B * P j - P j * B`. -/
theorem mul_discreteCommutatorInv_sub {P : ι → Z →L[ℂ] Z} (hP : IsProjectionPartition P)
    {g : ι → ℂ} {j : ι} (hgap : ∀ k, k ≠ j → g k ≠ g j) (B : Z →L[ℂ] Z) :
    let G := ∑ k, g k • P k
    G * discreteCommutatorInv P g j B - discreteCommutatorInv P g j B * G =
      B * P j - P j * B := by
  classical
  intro G
  have hGP : ∀ m, G * P m = g m • P m := fun m ↦ by
    dsimp only [G]; rw [Finset.sum_mul, Finset.sum_eq_single m]
    · rw [smul_mul_assoc, hP.mul_self m]
    · intro k _ hkm; rw [smul_mul_assoc, hP.mul_eq_zero_of_ne hkm, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hPG : ∀ m, P m * G = g m • P m := fun m ↦ by
    dsimp only [G]; rw [Finset.mul_sum, Finset.sum_eq_single m]
    · rw [mul_smul_comm, hP.mul_self m]
    · intro k _ hkm; rw [mul_smul_comm, hP.mul_eq_zero_of_ne hkm.symm, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hterm : ∀ k ∈ Finset.univ.erase j,
      G * ((g k - g j)⁻¹ • (P j * B * P k + P k * B * P j)) -
        ((g k - g j)⁻¹ • (P j * B * P k + P k * B * P j)) * G =
      P k * B * P j - P j * B * P k := fun k hk ↦ by
    have hne : g k - g j ≠ 0 := sub_ne_zero.mpr (hgap k (Finset.mem_erase.mp hk).1)
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    have h1 : G * (P j * B * P k) = g j • (P j * B * P k) := by
      rw [← mul_assoc, ← mul_assoc, hGP j, smul_mul_assoc, smul_mul_assoc]
    have h2 : G * (P k * B * P j) = g k • (P k * B * P j) := by
      rw [← mul_assoc, ← mul_assoc, hGP k, smul_mul_assoc, smul_mul_assoc]
    have h3 : P j * B * P k * G = g k • (P j * B * P k) := by
      rw [mul_assoc (P j * B), hPG k, mul_smul_comm]
    have h4 : P k * B * P j * G = g j • (P k * B * P j) := by
      rw [mul_assoc (P k * B), hPG j, mul_smul_comm]
    have hmod : g j • (P j * B * P k) + g k • (P k * B * P j) -
        (g k • (P j * B * P k) + g j • (P k * B * P j)) =
        (g k - g j) • (P k * B * P j - P j * B * P k) := by
      simp only [sub_smul, smul_sub]; abel
    rw [h1, h2, h3, h4, ← smul_sub, hmod, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have herase : ∑ k ∈ Finset.univ.erase j, P k = 1 - P j :=
    eq_sub_of_add_eq' ((Finset.add_sum_erase Finset.univ P (Finset.mem_univ j)).trans hP.sum_eq_one)
  rw [discreteCommutatorInv_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, herase]
  simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel

/-- **Double-commutator Sylvester identity for `discreteCommutatorInv`.** Applying
`discreteCommutatorInv P g j` to `B * P j - P j * B` solves the double-commutator equation
`G * R_j - R_j * G = (B * P j - P j * B) * P j - P j * (B * P j - P j * B)`. -/
theorem mul_discreteCommutatorInv_doubleComm_sub {P : ι → Z →L[ℂ] Z}
    (hP : IsProjectionPartition P) {g : ι → ℂ} {j : ι}
    (hgap : ∀ k, k ≠ j → g k ≠ g j) (B : Z →L[ℂ] Z) :
    let G := ∑ k, g k • P k
    let R := discreteCommutatorInv P g j (B * P j - P j * B)
    G * R - R * G = (B * P j - P j * B) * P j - P j * (B * P j - P j * B) :=
  mul_discreteCommutatorInv_sub hP hgap (B * P j - P j * B)

/-- **`C^m` smoothness of `discreteCommutatorInv` along gapped parameter families.** If `P k`, `B`
are `ContDiffOn ℝ m` on `s ⊆ ℝ` and `g k` are `ContDiffOn ℝ m` on `s` with `g k t ≠ g j t` for all
`t ∈ s` and `k ≠ j`, then `t ↦ discreteCommutatorInv (fun k ↦ P k t) (fun k ↦ g k t) j (B t)` is
`ContDiffOn ℝ m` on `s`. -/
theorem contDiffOn_discreteCommutatorInv {P : ι → ℝ → Z →L[ℂ] Z} {g : ι → ℝ → ℂ} {j : ι}
    {B : ℝ → Z →L[ℂ] Z} {s : Set ℝ} {m : WithTop ℕ∞}
    (hP : ∀ k, ContDiffOn ℝ m (P k) s) (hg : ∀ k, ContDiffOn ℝ m (g k) s)
    (hB : ContDiffOn ℝ m B s) (hgap : ∀ t ∈ s, ∀ k, k ≠ j → g k t ≠ g j t) :
    ContDiffOn ℝ m (fun t ↦ discreteCommutatorInv (fun k ↦ P k t) (fun k ↦ g k t) j (B t)) s := by
  classical
  simp_rw [discreteCommutatorInv_def]
  refine ContDiffOn.sum fun k hk ↦ ?_
  have hinv : ContDiffOn ℝ m (fun t ↦ (g k t - g j t)⁻¹) s :=
    ((hg k).sub (hg j)).inv fun t ht ↦ sub_ne_zero.mpr (hgap t ht k (Finset.mem_erase.mp hk).1)
  exact hinv.smul (((hP j).mul hB |>.mul (hP k)).add ((hP k).mul hB |>.mul (hP j)))

end DiscreteCommutatorInv

/-! ### Nontrivial Positive and Negative Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Coordinate orthogonal projection `P_i(v) = v_i e_i` on `EuclideanSpace ℂ (Fin 2)`. -/
def coordProjFinTwo (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight (EuclideanSpace.single i (1 : ℂ))

/-- Unfolding lemma for `ContinuousLinearMap.coordProjFinTwo`. -/
theorem coordProjFinTwo_def (i : Fin 2) :
    coordProjFinTwo i =
      (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight (EuclideanSpace.single i (1 : ℂ)) := by rfl

@[simp, grind =]
theorem coordProjFinTwo_apply (i k : Fin 2) (v : EuclideanSpace ℂ (Fin 2)) :
    coordProjFinTwo i v k = if k = i then v i else 0 := by
  simp [coordProjFinTwo_def, PiLp.smul_apply, EuclideanSpace.single]

/-- Off-diagonal coordinate-swap operator `S(v_0, v_1) = (v_1, v_0)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def swapFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))

/-- Unfolding lemma for `ContinuousLinearMap.swapFinTwo`. -/
theorem swapFinTwo_def :
    swapFinTwo =
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by rfl

@[simp, grind =]
theorem swapFinTwo_apply_zero (v : EuclideanSpace ℂ (Fin 2)) : swapFinTwo v 0 = v 1 := by
  simp [swapFinTwo_def, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

@[simp, grind =]
theorem swapFinTwo_apply_one (v : EuclideanSpace ℂ (Fin 2)) : swapFinTwo v 1 = v 0 := by
  simp [swapFinTwo_def, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

/-- Both coordinate projections `coordProjFinTwo 0` and `coordProjFinTwo 1` are nonzero. -/
theorem coordProjFinTwo_ne_zero (i : Fin 2) : coordProjFinTwo i ≠ 0 := fun h ↦ by
  have hi := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single i (1 : ℂ)) i) h
  simp [EuclideanSpace.single] at hi

/-- **Positive witness for `IsProjectionPartition`:** the coordinate projections `coordProjFinTwo`
on `EuclideanSpace ℂ (Fin 2)` form a projection partition with both projections nonzero. -/
theorem isProjectionPartition_coordProjFinTwo :
    IsProjectionPartition coordProjFinTwo ∧
      coordProjFinTwo 0 ≠ 0 ∧ coordProjFinTwo 1 ≠ 0 := by
  refine ⟨⟨fun j ↦ ?_, fun j k hjk ↦ ?_, ?_⟩, coordProjFinTwo_ne_zero 0, coordProjFinTwo_ne_zero 1⟩
  · ext v m; fin_cases j <;> fin_cases m <;> simp
  · ext v m; fin_cases j <;> fin_cases k <;> first | exact (hjk rfl).elim | (fin_cases m <;> simp)
  · ext v m; rw [Fin.sum_univ_two]; fin_cases m <;> simp

/-- **Positive witness for `IsOffDiagonal`:** the nonzero swap operator `swapFinTwo` on
`EuclideanSpace ℂ (Fin 2)` is off-diagonal with respect to `coordProjFinTwo`. -/
theorem isOffDiagonal_swapFinTwo :
    IsOffDiagonal coordProjFinTwo swapFinTwo ∧ swapFinTwo ≠ 0 := by
  refine ⟨fun j ↦ ?_, fun h ↦ ?_⟩
  · ext v m; fin_cases j <;> fin_cases m <;> simp
  · have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0) h
    simp [EuclideanSpace.single] at h0

/-- **Negative witness for `IsProjectionPartition`:** the constant pair `(1, 1)` on
`EuclideanSpace ℂ (Fin 2)` fails `IsProjectionPartition`. -/
theorem not_isProjectionPartition_const_one_finTwo :
    ¬ IsProjectionPartition
      (fun _ : Fin 2 ↦ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := fun h ↦ by
  have h01 := h.mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1)
  rw [mul_one] at h01
  have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) h01
  simp [EuclideanSpace.single] at hv

/-- **Negative witness for `IsOffDiagonal`:** the identity operator `1` on
`EuclideanSpace ℂ (Fin 2)` fails `IsOffDiagonal` with respect to `coordProjFinTwo`. -/
theorem not_isOffDiagonal_one_coordProjFinTwo :
    ¬ IsOffDiagonal coordProjFinTwo
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := fun h ↦ by
  have h0 := h 0
  rw [mul_one, (isProjectionPartition_coordProjFinTwo.1).mul_self 0] at h0
  exact coordProjFinTwo_ne_zero 0 h0

end Witnesses

end ContinuousLinearMap

end
