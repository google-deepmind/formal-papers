/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SpectralSmoothness.Basic

import PaperLib.Analysis.Matrix.SpectralSmoothness.SmoothKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Šilhavý's Recursive Commutator Estimate and Compact-Support $C^p$ Spectral Transfer

Proves Šilhavý's homogeneous order-$r$ Fréchet derivative estimate for $S_n$-invariant $C^\infty$
spectral functions under standard Lean axioms via Givens-commutator divided-difference integrals,
and combines it with $S_n$-symmetrized mollification to prove finite-$C^p$ smoothness of
`g₀ ∘ selfAdjointEigenvalues` for compactly supported $S_n$-invariant $g_0 \in C^p$.

## Main results
- `PaperLib.Matrix.contDiff_comp_selfAdjointEigenvalues_of_hasCompactSupport`: finite-$C^p$
  smoothness of `g₀ ∘ selfAdjointEigenvalues` for compactly supported $S_n$-invariant $g_0 \in C^p$.

## References
- M. Šilhavý, "Differentiability properties of isotropic functions", *Duke Math. J.* 104(3) (2000),
  367–373 (DOI: `10.1215/s0012-7094-00-10431-0`).
- J. Sylvester, "On the differentiability of $O(n)$ invariant functions of symmetric matrices",
  *Duke Math. J.* 52(2) (1985), 475–483 (DOI: `10.1215/s0012-7094-85-05223-8`).
-/

public section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace PaperLib.Matrix

/-! ### Section 1: Ambient Flat Lifting, Diagonalization, and Givens Rotations -/

private noncomputable def symPartCLM (n : ℕ) :
    (Fin n × Fin n → ℝ) →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) where
  toFun Z := ⟨Matrix.of fun i j ↦ (2 : ℝ)⁻¹ * (Z (i, j) + Z (j, i)),
    isSelfAdjoint_iff.mpr <| by ext i j; simp [add_comm]⟩
  map_add' Z₁ Z₂ := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (2 : ℝ)⁻¹ * ((Z₁ (i, j) + Z₂ (i, j)) + (Z₁ (j, i) + Z₂ (j, i))) =
      (2 : ℝ)⁻¹ * (Z₁ (i, j) + Z₁ (j, i)) + (2 : ℝ)⁻¹ * (Z₂ (i, j) + Z₂ (j, i))
    ring
  map_smul' r Z := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (2 : ℝ)⁻¹ * (r * Z (i, j) + r * Z (j, i)) =
      r * ((2 : ℝ)⁻¹ * (Z (i, j) + Z (j, i)))
    ring
  cont := Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.of_apply]
    exact continuous_const.mul ((continuous_apply (i, j)).add (continuous_apply (j, i)))) _

@[simp]
private lemma symPartCLM_apply {n : ℕ} (Z : Fin n × Fin n → ℝ) (i j : Fin n) :
    (symPartCLM n Z : Matrix (Fin n) (Fin n) ℝ) i j =
      (2 : ℝ)⁻¹ * (Z (i, j) + Z (j, i)) := rfl

private noncomputable def toFlatCLM (n : ℕ) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Fin n × Fin n → ℝ) where
  toFun A p := (A : Matrix (Fin n) (Fin n) ℝ) p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun p ↦
    (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtypeVal)

@[simp]
private lemma toFlatCLM_apply {n : ℕ} (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) (i j : Fin n) :
    toFlatCLM n A (i, j) = (A : Matrix (Fin n) (Fin n) ℝ) i j := rfl

private lemma symPartCLM_toFlatCLM {n : ℕ} (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    symPartCLM n (toFlatCLM n A) = A := by
  have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = A := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      isSelfAdjoint_iff.mp A.property
  apply Subtype.ext; ext i j
  have hij : (A : Matrix (Fin n) (Fin n) ℝ) j i = (A : Matrix (Fin n) (Fin n) ℝ) i j :=
    congr_fun₂ hA i j
  simp only [symPartCLM_apply, toFlatCLM_apply, hij]; ring

private noncomputable def diagFlatCLM (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a p ↦ if p.1 = p.2 then a p.1 else 0
      map_add' := fun a b ↦ by ext p; dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r a ↦ by
        ext p; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring }

private lemma symPartCLM_diagFlatCLM {n : ℕ} (a : Fin n → ℝ) :
    symPartCLM n (diagFlatCLM n a) = diagSelfAdjointCLM n a := by
  apply Subtype.ext; ext i j
  simp only [symPartCLM_apply, diagFlatCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, coe_diagSelfAdjointCLM, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst i; simp; ring
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [hij, hji]

private noncomputable def liftedSpectral {n : ℕ} (h : (Fin n → ℝ) → ℝ) :
    (Fin n × Fin n → ℝ) → ℝ :=
  (h ∘ selfAdjointEigenvalues) ∘ symPartCLM n

private lemma contDiff_top_liftedSpectral {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x)
    (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (liftedSpectral h) :=
  (contDiff_top_comp_selfAdjointEigenvalues h_perm hh).comp (symPartCLM n).contDiff

private lemma liftedSpectral_diagFlatCLM {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x) (a : Fin n → ℝ) :
    liftedSpectral h (diagFlatCLM n a) = h a := by
  let σa : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ a)
  have hant : Antitone (a ∘ σa) :=
    fun _ _ hij ↦ Tuple.monotone_sort (OrderDual.toDual ∘ a) hij
  dsimp only [liftedSpectral, Function.comp_apply]
  rw [symPartCLM_diagFlatCLM, ← selfAdjointEigenvalues_diagSelfAdjointCLM_perm σa a,
    selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone hant, h_perm σa a]

private noncomputable def conjFlatCLM (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n × Fin n → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z p ↦ ∑ k : Fin n, ∑ l : Fin n, U p.1 k * Z (k, l) * U p.2 l
      map_add' := fun Z₁ Z₂ ↦ by
        ext p; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Z ↦ by
        ext p; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }

private lemma symPartCLM_conjFlatCLM {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Z : Fin n × Fin n → ℝ) :
    (symPartCLM n (conjFlatCLM n U Z) : Matrix (Fin n) (Fin n) ℝ) =
      U * (symPartCLM n Z : Matrix (Fin n) (Fin n) ℝ) * Uᵀ := by
  ext i j
  simp only [symPartCLM_apply, conjFlatCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun l k ↦ U i k * ((2 : ℝ)⁻¹ * (Z (k, l) + Z (l, k))) * U j l)]
  have hswap : ∑ k : Fin n, ∑ l : Fin n, U j k * Z (k, l) * U i l =
      ∑ k : Fin n, ∑ l : Fin n, U i k * Z (l, k) * U j l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma liftedSpectral_conjFlatCLM {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hUtU : Uᵀ * U = 1) (h : (Fin n → ℝ) → ℝ) (Z : Fin n × Fin n → ℝ) :
    liftedSpectral h (conjFlatCLM n U Z) = liftedSpectral h Z := by
  dsimp only [liftedSpectral, Function.comp_apply]; congr 1
  rw [selfAdjointEigenvalues_eq_iff_charpoly_eq, symPartCLM_conjFlatCLM,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]

private lemma norm_conjFlatCLM_le {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hUtU : Uᵀ * U = 1) :
    ‖conjFlatCLM n U‖ ≤ (n : ℝ) ^ 2 := by
  have hentry (i k : Fin n) : |U i k| ≤ 1 := by
    have hcol : ∑ m : Fin n, U m k ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congr_fun₂ hUtU k k
    have hsq : U i k ^ 2 ≤ 1 := hcol ▸ Finset.single_le_sum (fun m _ ↦ sq_nonneg (U m k))
      (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro p
  calc ‖conjFlatCLM n U Z p‖
      = |∑ k : Fin n, ∑ l : Fin n, U p.1 k * Z (k, l) * U p.2 l| := Real.norm_eq_abs _
    _ ≤ ∑ k : Fin n, ∑ l : Fin n, |U p.1 k * Z (k, l) * U p.2 l| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _k : Fin n, ∑ _l : Fin n, ‖Z‖ :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_mul]
          have hz : |Z (k, l)| ≤ ‖Z‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm Z (k, l)
          calc |U p.1 k| * |Z (k, l)| * |U p.2 l|
              ≤ 1 * ‖Z‖ * 1 := mul_le_mul (mul_le_mul (hentry p.1 k) hz (abs_nonneg _)
                zero_le_one) (hentry p.2 l) (abs_nonneg _) (by positivity)
            _ = ‖Z‖ := by ring
    _ = (n : ℝ) ^ 2 * ‖Z‖ := by simp [sq, mul_assoc]

private lemma exists_orth_diag_selfAdjoint {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      (A : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (selfAdjointEigenvalues A) * Uᵀ := by
  let hA := isHermitian_iff_isSelfAdjoint.mpr A.property
  let W : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hWWt : W * Wᵀ = 1 := by
    simpa [W, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hWtW : Wᵀ * W = 1 := by
    simpa [W, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let d := hA.eigenvalues
  let σ : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ d)
  let P : Matrix (Fin n) (Fin n) ℝ := σ⁻¹.permMatrix ℝ
  have hPPt : P * Pᵀ = 1 := by
    dsimp only [P]; rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hPtP : Pᵀ * P = 1 := by
    dsimp only [P]; rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  have hPdiag : P * Matrix.diagonal (d ∘ σ) * Pᵀ = Matrix.diagonal d := by
    dsimp only [P]; rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j; simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.Perm.inv_def]
    by_cases hij : i = j <;> simp [hij]
  have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  have hspecR : (A : Matrix (Fin n) (Fin n) ℝ) = W * Matrix.diagonal d * Wᵀ := by
    simpa [W, star_eq_conjTranspose, Function.comp_def, Matrix.mul_assoc] using hspec
  have hWP_eq : (A : Matrix (Fin n) (Fin n) ℝ) =
      (W * P) * Matrix.diagonal (d ∘ σ) * (W * P)ᵀ := by
    rw [hspecR, ← hPdiag, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hWPtWP : (W * P)ᵀ * (W * P) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWtW, Matrix.one_mul, hPtP]
  have hant : Antitone (d ∘ σ) := fun _ _ hij ↦ Tuple.monotone_sort (OrderDual.toDual ∘ d) hij
  have heig : selfAdjointEigenvalues A = d ∘ σ :=
    ((selfAdjointEigenvalues_eq_iff_charpoly_eq A (diagSelfAdjointCLM n (d ∘ σ))).mpr (by
      rw [hWP_eq, coe_diagSelfAdjointCLM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        hWPtWP, Matrix.one_mul])).trans
      (selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone hant)
  refine ⟨W * P, ?_, hWPtWP, by rw [heig]; exact hWP_eq⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPPt, Matrix.one_mul, hWWt]

private def projPQ {n : ℕ} (p q : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j ∧ (i = p ∨ i = q) then 1 else 0

private def skewPQ {n : ℕ} (p q : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = p ∧ j = q then 1 else if i = q ∧ j = p then -1 else 0

private noncomputable def givensRot {n : ℕ} (p q : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.cos t - 1) • projPQ p q + Real.sin t • skewPQ p q

private lemma givensRot_transpose_mul {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (t : ℝ) :
    (givensRot p q t)ᵀ * givensRot p q t = 1 := by
  have hPt : (projPQ p q)ᵀ = projPQ p q := by
    ext i j; simp only [Matrix.transpose_apply, projPQ, Matrix.of_apply]
    by_cases hij : i = j
    · subst i; simp
    · simp [hij, Ne.symm hij]
  have hWt : (skewPQ p q)ᵀ = -skewPQ p q := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPQ, Matrix.of_apply]
    by_cases h1 : j = p ∧ i = q
    · rcases h1 with ⟨rfl, rfl⟩; simp [hpq.symm]
    · by_cases h2 : j = q ∧ i = p
      · rcases h2 with ⟨rfl, rfl⟩; simp [hpq]
      · have h1' : ¬ (i = p ∧ j = q) := fun ⟨h3, h4⟩ ↦ h2 ⟨h4, h3⟩
        have h2' : ¬ (i = q ∧ j = p) := fun ⟨h3, h4⟩ ↦ h1 ⟨h4, h3⟩
        simp [h1, h2, h1', h2']
  have hP2 : projPQ p q * projPQ p q = projPQ p q := by
    ext i j; rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [projPQ, hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hij : i = j
    · subst i; by_cases hip : j = p ∨ j = q <;> simp [projPQ, hip]
    · simp [projPQ, hij]
  have hPW : projPQ p q * skewPQ p q = skewPQ p q := by
    ext i j; rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [projPQ, hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases h1 : i = p ∧ j = q
    · rcases h1 with ⟨rfl, rfl⟩; simp [projPQ, skewPQ]
    · by_cases h2 : i = q ∧ j = p
      · rcases h2 with ⟨rfl, rfl⟩; simp [projPQ, skewPQ, hpq.symm]
      · simp [projPQ, skewPQ, h1, h2]
  have hWP : skewPQ p q * projPQ p q = skewPQ p q := by
    ext i j; rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [projPQ, hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases h1 : i = p ∧ j = q
    · rcases h1 with ⟨rfl, rfl⟩; simp [projPQ, skewPQ]
    · by_cases h2 : i = q ∧ j = p
      · rcases h2 with ⟨rfl, rfl⟩; simp [projPQ, skewPQ, hpq.symm]
      · simp [projPQ, skewPQ, h1, h2]
  have hW2 : skewPQ p q * skewPQ p q = -projPQ p q := by
    ext i j; rw [Matrix.mul_apply]
    by_cases hip : i = p
    · subst i
      rw [Finset.sum_eq_single q (fun k _ hk ↦ by simp [skewPQ, hk, hpq])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      by_cases hjp : p = j
      · subst j; simp [skewPQ, projPQ, hpq.symm]
      · have hjp' : j ≠ p := fun h ↦ hjp h.symm
        simp [skewPQ, projPQ, hjp, hjp', hpq.symm]
    · by_cases hiq : i = q
      · subst i
        rw [Finset.sum_eq_single p (fun k _ hk ↦ by simp [skewPQ, hpq.symm, hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hjq : q = j
        · subst j; simp [skewPQ, projPQ, hpq]
        · have hjq' : j ≠ q := fun h ↦ hjq h.symm
          simp [skewPQ, projPQ, hjq, hjq', hpq, hpq.symm]
      · rw [Finset.sum_eq_zero fun k _ ↦ by simp [skewPQ, hip, hiq]]
        simp [projPQ, hip, hiq]
  dsimp only [givensRot]
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_smul, hPt, hWt, smul_neg]
  set c := Real.cos t - 1; set s := Real.sin t
  have htrig : 2 * c + c ^ 2 + s ^ 2 = 0 := by
    dsimp only [c, s]; linarith [Real.cos_sq_add_sin_sq t]
  have hmul : (1 + c • projPQ p q + -(s • skewPQ p q)) *
      (1 + c • projPQ p q + s • skewPQ p q) =
      (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * c + c ^ 2 + s ^ 2) • projPQ p q := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_smul, Matrix.smul_mul, hP2, hPW, hWP, hW2, smul_neg, neg_neg]
    ext a b; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hmul, htrig, zero_smul, add_zero]

/-! ### Section 2: Givens-Commutator Identity and Divided-Difference Integral -/

private def commSkewFlat {n : ℕ} (p q : Fin n) (B : Fin n × Fin n → ℝ) : Fin n × Fin n → ℝ :=
  fun ij ↦ ∑ k : Fin n, (skewPQ p q ij.1 k * B (k, ij.2) - B (ij.1, k) * skewPQ p q k ij.2)

private lemma norm_commSkewFlat_le {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (B : Fin n × Fin n → ℝ) :
    ‖commSkewFlat p q B‖ ≤ 2 * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro ⟨i, j⟩
  have h1 : |∑ k : Fin n, skewPQ p q i k * B (k, j)| ≤ ‖B‖ := by
    by_cases hip : i = p
    · subst i; rw [Finset.sum_eq_single q (fun k _ hk ↦ by simp [skewPQ, hk, hpq])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [skewPQ, Matrix.of_apply, and_self, ↓reduceIte, one_mul]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm B (q, j)
    · by_cases hiq : i = q
      · subst i; rw [Finset.sum_eq_single p (fun k _ hk ↦ by simp [skewPQ, hip, hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [skewPQ, Matrix.of_apply, hip, false_and, ↓reduceIte, and_self, neg_one_mul,
          abs_neg]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm B (p, j)
      · rw [Finset.sum_eq_zero fun k _ ↦ by simp [skewPQ, hip, hiq], abs_zero]
        exact norm_nonneg B
  have h2 : |∑ k : Fin n, B (i, k) * skewPQ p q k j| ≤ ‖B‖ := by
    by_cases hjq : j = q
    · subst j; rw [Finset.sum_eq_single p (fun k _ hk ↦ by simp [skewPQ, hk, hpq.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [skewPQ, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm B (i, p)
    · by_cases hjp : j = p
      · subst j; rw [Finset.sum_eq_single q (fun k _ hk ↦ by simp [skewPQ, hjq, hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [skewPQ, Matrix.of_apply, hjq, and_false, ↓reduceIte, and_self, mul_neg_one,
          abs_neg]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm B (i, q)
      · rw [Finset.sum_eq_zero fun k _ ↦ by simp [skewPQ, hjq, hjp], abs_zero]
        exact norm_nonneg B
  change ‖∑ k : Fin n, (skewPQ p q i k * B (k, j) - B (i, k) * skewPQ p q k j)‖ ≤ 2 * ‖B‖
  rw [Finset.sum_sub_distrib, Real.norm_eq_abs]
  linarith [abs_sub (∑ k : Fin n, skewPQ p q i k * B (k, j))
    (∑ k : Fin n, B (i, k) * skewPQ p q k j)]

private def singleFlat {n : ℕ} (pq : Fin n × Fin n) : Fin n × Fin n → ℝ :=
  fun ij ↦ if ij = pq then 1 else 0

private def symBasisPQ {n : ℕ} (p q : Fin n) : Fin n × Fin n → ℝ :=
  singleFlat (p, q) + singleFlat (q, p)

private def unitVec {n : ℕ} (p : Fin n) : Fin n → ℝ :=
  fun k ↦ if k = p then 1 else 0

private lemma norm_unitVec_le_one {n : ℕ} (p : Fin n) : ‖unitVec p‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
  dsimp only [unitVec]; split_ifs <;> norm_num

private def coordPiCLM {n : ℕ} (k : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply k

private lemma commSkewFlat_diagFlatCLM {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (a : Fin n → ℝ) :
    commSkewFlat p q (diagFlatCLM n a) = (a q - a p) • symBasisPQ p q := by
  ext ⟨i, j⟩
  simp only [commSkewFlat, diagFlatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, symBasisPQ, singleFlat, smul_eq_mul]
  rw [Finset.sum_sub_distrib]
  have hs1 : ∑ k : Fin n, skewPQ p q i k * (if k = j then a k else 0) =
      skewPQ p q i j * a j := by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hs2 : ∑ k : Fin n, (if i = k then a i else 0) * skewPQ p q k j =
      a i * skewPQ p q i j := by
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  rw [hs1, hs2]
  by_cases h1 : (i, j) = (p, q)
  · rcases Prod.mk.inj h1 with ⟨hi, hj⟩; subst i; subst j
    have hne : (p, q) ≠ (q, p) := fun h ↦ hpq (Prod.mk.inj h).1
    simp [skewPQ, hne]
  · by_cases h2 : (i, j) = (q, p)
    · rcases Prod.mk.inj h2 with ⟨hi, hj⟩; subst i; subst j
      have hne : (q, p) ≠ (p, q) := fun h ↦ hpq (Prod.mk.inj h).2
      simp [skewPQ, hpq.symm, hne]; ring
    · have h1' : ¬ (i = p ∧ j = q) := fun ⟨hi, hj⟩ ↦ h1 (Prod.ext hi hj)
      have h2' : ¬ (i = q ∧ j = p) := fun ⟨hi, hj⟩ ↦ h2 (Prod.ext hi hj)
      simp [skewPQ, h1, h2, h1', h2']

private lemma hasDerivAt_conjFlat_givensRot {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (Z : Fin n × Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ conjFlatCLM n (givensRot p q t) Z) (commSkewFlat p q Z) 0 := by
  rw [hasDerivAt_pi]; intro ⟨i, j⟩
  have hWt : ∀ a b, skewPQ p q b a = -skewPQ p q a b := fun a b ↦ by
    simp only [skewPQ, Matrix.of_apply]
    by_cases h1 : b = p ∧ a = q
    · rcases h1 with ⟨rfl, rfl⟩; simp [hpq.symm]
    · by_cases h2 : b = q ∧ a = p
      · rcases h2 with ⟨rfl, rfl⟩; simp [hpq]
      · have h1' : ¬ (a = p ∧ b = q) := fun ⟨h3, h4⟩ ↦ h2 ⟨h4, h3⟩
        have h2' : ¬ (a = q ∧ b = p) := fun ⟨h3, h4⟩ ↦ h1 ⟨h4, h3⟩
        simp [h1, h2, h1', h2']
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos t - 1) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).sub_const 1
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hfac (a b : Fin n) :
      HasDerivAt (fun t : ℝ ↦ givensRot p q t a b) (skewPQ p q a b) 0 := by
    have hd := ((hcos.smul_const (projPQ p q a b)).const_add
      ((1 : Matrix (Fin n) (Fin n) ℝ) a b)).add (hsin.smul_const (skewPQ p q a b))
    rwa [zero_smul, one_smul, zero_add] at hd
  have hterm (k l : Fin n) :
      HasDerivAt (fun t : ℝ ↦ givensRot p q t i k * Z (k, l) * givensRot p q t j l)
        (skewPQ p q i k * Z (k, l) * (1 : Matrix (Fin n) (Fin n) ℝ) j l +
          (1 : Matrix (Fin n) (Fin n) ℝ) i k * Z (k, l) * skewPQ p q j l) 0 := by
    have hg0 (a b : Fin n) : givensRot p q 0 a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
      simp [givensRot]
    have hd := ((hfac i k).smul_const (Z (k, l))).fun_smul (hfac j l)
    simp only [smul_eq_mul, hg0] at hd
    rwa [add_comm] at hd
  have hsum : HasDerivAt (fun t : ℝ ↦ conjFlatCLM n (givensRot p q t) Z (i, j))
      (∑ k : Fin n, ∑ l : Fin n,
        (skewPQ p q i k * Z (k, l) * (1 : Matrix (Fin n) (Fin n) ℝ) j l +
          (1 : Matrix (Fin n) (Fin n) ℝ) i k * Z (k, l) * skewPQ p q j l)) 0 :=
    show HasDerivAt (fun t : ℝ ↦ ∑ k : Fin n, ∑ l : Fin n,
        givensRot p q t i k * Z (k, l) * givensRot p q t j l) _ 0 from
      HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ hterm k l
  convert hsum using 1
  simp only [commSkewFlat, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin n, ∑ l : Fin n,
      skewPQ p q i k * Z (k, l) * (1 : Matrix (Fin n) (Fin n) ℝ) j l =
      ∑ k : Fin n, skewPQ p q i k * Z (k, j) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [Matrix.one_apply_ne (Ne.symm hl)])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hs2 : ∑ k : Fin n, ∑ l : Fin n,
      (1 : Matrix (Fin n) (Fin n) ℝ) i k * Z (k, l) * skewPQ p q j l =
      -(∑ l : Fin n, Z (i, l) * skewPQ p q l j) := by
    rw [Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [Matrix.one_apply_ne (Ne.symm hk)]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.one_apply_eq, one_mul, hWt l j]; ring
  rw [hs1, hs2, sub_eq_add_neg]

private lemma conjFlatCLM_givensRot_zero {n : ℕ} (p q : Fin n) (Z : Fin n × Fin n → ℝ) :
    conjFlatCLM n (givensRot p q 0) Z = Z := by
  ext ⟨i, j⟩
  simp only [conjFlatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    givensRot, Real.cos_zero, sub_self, zero_smul, add_zero, Real.sin_zero]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [Matrix.one_apply_ne (Ne.symm hk)]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [Matrix.one_apply_ne (Ne.symm hl)])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

private lemma silhavy_commutator_mul_eq {n r : ℕ} {h : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x)
    (hh : ContDiff ℝ ∞ h) {p q : Fin n} (hpq : p ≠ q)
    (B : Fin r → (Fin n × Fin n → ℝ)) (a : Fin n → ℝ) :
    (a p - a q) *
      (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n a))
        (Fin.cons (symBasisPQ p q) B) =
    ∑ m : Fin r, (iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n a))
      (Function.update B m (commSkewFlat p q (B m))) := by
  let F := liftedSpectral h
  have hF : ContDiff ℝ ∞ F := contDiff_top_liftedSpectral h_perm hh
  let aCurve (t : ℝ) := iteratedFDeriv ℝ r F (conjFlatCLM n (givensRot p q t) (diagFlatCLM n a))
  let bCurve (i : Fin r) (t : ℝ) := conjFlatCLM n (givensRot p q t) (B i)
  have hconst (t : ℝ) : aCurve t (fun i ↦ bCurve i t) =
      (iteratedFDeriv ℝ r F (diagFlatCLM n a)) B := by
    have hcomp : F ∘ conjFlatCLM n (givensRot p q t) = F :=
      funext (liftedSpectral_conjFlatCLM (givensRot_transpose_mul hpq t) h)
    have hit := (conjFlatCLM n (givensRot p q t)).iteratedFDeriv_comp_right hF
      (diagFlatCLM n a) (i := r) (by simp)
    rw [hcomp] at hit
    exact (congr_arg (fun M ↦ M B) hit).symm
  have ha0 : conjFlatCLM n (givensRot p q 0) (diagFlatCLM n a) = diagFlatCLM n a :=
    conjFlatCLM_givensRot_zero p q (diagFlatCLM n a)
  have hb0 (i : Fin r) : bCurve i 0 = B i := conjFlatCLM_givensRot_zero p q (B i)
  have hD_iter : HasFDerivAt (iteratedFDeriv ℝ r F)
      (fderiv ℝ (iteratedFDeriv ℝ r F) (diagFlatCLM n a))
      (conjFlatCLM n (givensRot p q 0) (diagFlatCLM n a)) := by
    rw [ha0]
    exact ((hF.iteratedFDeriv_right (m := ∞) (i := r) (by simp)).differentiable
      (by simp) (diagFlatCLM n a)).hasFDerivAt
  have ha_deriv : HasDerivAt aCurve
      (fderiv ℝ (iteratedFDeriv ℝ r F) (diagFlatCLM n a)
        ((a q - a p) • symBasisPQ p q)) 0 := by
    have h1 := hD_iter.comp_hasDerivAt 0 (hasDerivAt_conjFlat_givensRot hpq (diagFlatCLM n a))
    rwa [commSkewFlat_diagFlatCLM hpq a] at h1
  have hb_deriv (i : Fin r) : HasDerivAt (bCurve i) (commSkewFlat p q (B i)) 0 :=
    hasDerivAt_conjFlat_givensRot hpq (B i)
  have hcomp_fderiv := HasFDerivAt.linear_multilinear_comp ha_deriv.hasFDerivAt
    (fun i ↦ (hb_deriv i).hasFDerivAt)
    (ContinuousLinearMap.id ℝ ((Fin n × Fin n → ℝ) [×r]→L[ℝ] ℝ))
  have hzero_fderiv : HasFDerivAt (fun t : ℝ ↦ aCurve t (fun i ↦ bCurve i t))
      (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa only [hconst] using hasFDerivAt_const (𝕜 := ℝ)
      ((iteratedFDeriv ℝ r F (diagFlatCLM n a)) B) (0 : ℝ)
  have heq_zero := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp_fderiv.unique hzero_fderiv)
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, zero_apply,
    ContinuousLinearMap.flipMultilinear_apply_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, aCurve, ha0, hb0,
    ContinuousMultilinearMap.toContinuousLinearMap_apply] at heq_zero
  have hm0 : fderiv ℝ (iteratedFDeriv ℝ r F) (diagFlatCLM n a)
      ((a q - a p) • symBasisPQ p q) B =
      (a q - a p) * (iteratedFDeriv ℝ (r + 1) F (diagFlatCLM n a))
        (Fin.cons (symBasisPQ p q) B) := by
    rw [map_smul, smul_apply, smul_eq_mul,
      iteratedFDeriv_succ_apply_left (Fin.cons (symBasisPQ p q) B)]
    simp
  rw [hm0] at heq_zero
  linarith

private noncomputable def interpCLM {n : ℕ} (p q : Fin n) (t : ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a k ↦ if k = p then a q + t * (a p - a q) else a k
      map_add' := fun a b ↦ by ext k; dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r a ↦ by
        ext k; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring }

private lemma contDiff_interpCLM_uncurry {n : ℕ} (p q : Fin n) :
    ContDiff ℝ ∞ (fun pair : (Fin n → ℝ) × ℝ ↦ interpCLM p q pair.2 pair.1) := by
  rw [contDiff_pi]; intro k
  simp only [interpCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · exact ((coordPiCLM q).contDiff.comp contDiff_fst).add <|
      contDiff_snd.mul (((coordPiCLM p).contDiff.comp contDiff_fst).sub
        ((coordPiCLM q).contDiff.comp contDiff_fst))
  · exact (coordPiCLM k).contDiff.comp contDiff_fst

private lemma norm_interpCLM_le_one {n : ℕ} (p q : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖interpCLM p q t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg a)]; intro k
  simp only [interpCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hkp
  · have hap : |a p| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a p
    have haq : |a q| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a q
    rw [Real.norm_eq_abs, show a q + t * (a p - a q) = t * a p + (1 - t) * a q by ring]
    calc |t * a p + (1 - t) * a q|
        ≤ |t * a p| + |(1 - t) * a q| := abs_add_le _ _
      _ = t * |a p| + (1 - t) * |a q| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
      _ ≤ t * ‖a‖ + (1 - t) * ‖a‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hap ht0)
            (mul_le_mul_of_nonneg_left haq (sub_nonneg.mpr ht1))
      _ = ‖a‖ := by ring
  · exact norm_le_pi_norm a k

private lemma silhavy_offDiag_integral_eq {n r : ℕ} {h : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x)
    (hh : ContDiff ℝ ∞ h) {p q : Fin n} (hpq : p ≠ q)
    (B : Fin r → (Fin n × Fin n → ℝ)) (a : Fin n → ℝ) :
    let ψ : (Fin n → ℝ) → ℝ := fun y ↦
      ∑ m : Fin r, (iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n y))
        (Function.update B m (commSkewFlat p q (B m)))
    (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n a))
        (Fin.cons (symBasisPQ p q) B) =
      ∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ ψ (interpCLM p q t a) (unitVec p) := by
  intro ψ
  have hF : ContDiff ℝ ∞ (liftedSpectral h) := contDiff_top_liftedSpectral h_perm hh
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    ContDiff.sum fun m _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ Fin n × Fin n → ℝ) ℝ
        (Function.update B m (commSkewFlat p q (B m)))).contDiff.comp <|
        (hF.iteratedFDeriv_right (m := ∞) (i := r) (by simp)).comp (diagFlatCLM n).contDiff
  have hcont_int : Continuous (fun pair : (Fin n → ℝ) × ℝ ↦
      fderiv ℝ ψ (interpCLM p q pair.2 pair.1) (unitVec p)) :=
    (ContinuousLinearMap.apply ℝ ℝ (unitVec p)).continuous.comp
      ((hψ_smooth.continuous_fderiv (by simp)).comp (contDiff_interpCLM_uncurry p q).continuous)
  have hftc_all (y : Fin n → ℝ) :
      (y p - y q) * (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y))
          (Fin.cons (symBasisPQ p q) B) =
        (y p - y q) * ∫ t in Set.Ioc (0 : ℝ) 1,
          fderiv ℝ ψ (interpCLM p q t y) (unitVec p) := by
    rw [silhavy_commutator_mul_eq h_perm hh hpq B y]
    have hψ0 : ψ (interpCLM p q 0 y) = 0 := by
      have heq_pq : interpCLM p q 0 y p = interpCLM p q 0 y q := by
        simp [interpCLM, hpq.symm]
      have hid := silhavy_commutator_mul_eq h_perm hh hpq B (interpCLM p q 0 y)
      rw [heq_pq, sub_self, zero_mul] at hid
      exact hid.symm
    have hψ1 : interpCLM p q 1 y = y := by
      ext k; simp only [interpCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases hk : k = p
      · subst k; simp
      · simp [hk]
    have hpath (t : ℝ) : HasDerivAt (fun u : ℝ ↦ interpCLM p q u y)
        ((y p - y q) • unitVec p) t := by
      rw [hasDerivAt_pi]; intro k
      simp only [interpCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, smul_eq_mul, unitVec]
      by_cases hk : k = p
      · subst k; simp only [↓reduceIte, mul_one]
        simpa using ((hasDerivAt_id t).mul_const (y p - y q)).const_add (y q)
      · simp only [hk, ↓reduceIte, mul_zero]
        exact hasDerivAt_const t (y k)
    have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ ψ (interpCLM p q u y))
        ((y p - y q) * fderiv ℝ ψ (interpCLM p q t y) (unitVec p)) t := by
      have hc := ((hψ_smooth.differentiable (by simp) (interpCLM p q t y)).hasFDerivAt
        ).comp_hasDerivAt t (hpath t)
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using hc
    have hcont_deriv : Continuous (fun t : ℝ ↦
        (y p - y q) * fderiv ℝ ψ (interpCLM p q t y) (unitVec p)) :=
      continuous_const.mul (hcont_int.comp (continuous_const.prodMk continuous_id))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont_deriv.intervalIntegrable 0 1)
    rw [hψ1, hψ0, sub_zero, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one] at hint
    exact hint.symm
  have h_of_ne : ∀ y : Fin n → ℝ, y p ≠ y q →
      (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y))
          (Fin.cons (symBasisPQ p q) B) =
        ∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ ψ (interpCLM p q t y) (unitVec p) :=
    fun y hne ↦ mul_left_cancel₀ (sub_ne_zero.mpr hne) (hftc_all y)
  by_cases hapq : a p ≠ a q
  · exact h_of_ne a hapq
  · push Not at hapq
    let seq (k : ℕ) : Fin n → ℝ := a + ((k : ℝ) + 1)⁻¹ • unitVec p
    have hseq_ne (k : ℕ) : seq k p ≠ seq k q := by
      simp only [seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec, ↓reduceIte,
        hpq.symm, mul_one, mul_zero, add_zero, hapq, ne_eq, add_eq_left, inv_eq_zero]
      positivity
    have hseq_tend : Tendsto seq atTop (𝓝 a) := by
      rw [tendsto_pi_nhds]; intro k
      simp only [seq, Pi.add_apply, Pi.smul_apply]
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (h0.smul_const (unitVec p k))
    let evCons := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + 1) ↦ Fin n × Fin n → ℝ) ℝ
      (Fin.cons (symBasisPQ p q) B)
    have hcont_lhs : Continuous (fun y : Fin n → ℝ ↦
        (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y))
          (Fin.cons (symBasisPQ p q) B)) :=
      evCons.continuous.comp <|
        ((hF.iteratedFDeriv_right (m := ∞) (i := r + 1) (by simp)).comp
          (diagFlatCLM n).contDiff).continuous
    have hcont_rhs : Continuous (fun y : Fin n → ℝ ↦
        ∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ ψ (interpCLM p q t y) (unitVec p)) := by
      rw [continuous_iff_continuousAt]; intro y₀
      obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ 1 |>.prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        hcont_int.continuousOn
      refine MeasureTheory.continuousAt_of_dominated
        (Eventually.of_forall fun y ↦ (hcont_int.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.mono (Metric.ball_mem_nhds y₀ one_pos) fun y hy ↦
          Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun t ht ↦
            hM (y, t) ⟨Metric.ball_subset_closedBall hy, Set.Ioc_subset_Icc_self ht⟩)
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ M) (Set.Icc 0 1)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun t ↦ (hcont_int.comp
          (continuous_id.prodMk continuous_const)).continuousAt)
    exact tendsto_nhds_unique
      ((hcont_lhs.tendsto a).comp hseq_tend)
      (((hcont_rhs.tendsto a).comp hseq_tend).congr fun k ↦ (h_of_ne (seq k) (hseq_ne k)).symm)

/-! ### Section 3: Inductive Diagonal Estimate and Global Homogeneous Bound -/

private lemma iteratedFDeriv_finset_sum {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Finset α) (k : ℕ) (f : α → E → F) (hf : ∀ x ∈ u, ContDiff ℝ k (f x)) (a : E) :
    iteratedFDeriv ℝ k (fun y ↦ ∑ x ∈ u, f x y) a =
      ∑ x ∈ u, iteratedFDeriv ℝ k (f x) a := by
  classical
  induction u using Finset.cons_induction with
  | empty =>
    cases k with
    | zero => ext m; simp
    | succ k' => simp
  | cons x u hxu ihu =>
    simp only [Finset.sum_cons]
    have hfx : ContDiff ℝ k (f x) := hf x (Finset.mem_cons_self x u)
    have hfu : ContDiff ℝ k (fun y ↦ ∑ x' ∈ u, f x' y) :=
      ContDiff.sum fun x' hx' ↦ hf x' (Finset.mem_cons_of_mem hx')
    change iteratedFDeriv ℝ k (f x + fun y ↦ ∑ x' ∈ u, f x' y) a = _
    rw [iteratedFDeriv_add_apply hfx.contDiffAt hfu.contDiffAt,
      ihu (fun x' hx' ↦ hf x' (Finset.mem_cons_of_mem hx'))]

private lemma iteratedFDeriv_skew_zero {n r : ℕ} (h : (Fin n → ℝ) → ℝ)
    {S : Fin n × Fin n → ℝ} (hS : symPartCLM n S = 0)
    (Y : Fin n × Fin n → ℝ) (B : Fin r → (Fin n × Fin n → ℝ)) :
    (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) Y) (Fin.cons S B) = 0 := by
  have hconst : ∀ t : ℝ, iteratedFDeriv ℝ r (liftedSpectral h) (Y + t • S) =
      iteratedFDeriv ℝ r (liftedSpectral h) Y := fun t ↦ by
    have hshift : (fun Z ↦ liftedSpectral h (Z + t • S)) = liftedSpectral h := by
      ext Z; dsimp only [liftedSpectral, Function.comp_apply]
      rw [map_add, map_smul, hS, smul_zero, add_zero]
    rw [← iteratedFDeriv_comp_add_right, hshift]
  rw [iteratedFDeriv_succ_apply_left (Fin.cons S B)]
  simp only [Fin.cons_zero, Fin.tail_cons]
  by_cases hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r (liftedSpectral h)) Y
  · have hp : HasDerivAt (fun t : ℝ ↦ Y + t • S) S 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const S).const_add Y
    have hdiff0 : HasFDerivAt (iteratedFDeriv ℝ r (liftedSpectral h))
        (fderiv ℝ (iteratedFDeriv ℝ r (liftedSpectral h)) Y) (Y + (0 : ℝ) • S) := by
      simpa using hdiff.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ r (liftedSpectral h) (Y + t • S))
        (fderiv ℝ (iteratedFDeriv ℝ r (liftedSpectral h)) Y S) 0 :=
      hdiff0.comp_hasDerivAt 0 hp
    have h0 : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ r (liftedSpectral h) (Y + t • S)) 0 0 := by
      simpa only [hconst] using hasDerivAt_const (0 : ℝ) (iteratedFDeriv ℝ r (liftedSpectral h) Y)
    rw [hline.unique h0]; rfl
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl

private lemma decomp_flat {n : ℕ} (B₀ : Fin n × Fin n → ℝ) :
    let Bskew : Fin n × Fin n → ℝ := fun ij ↦ (2 : ℝ)⁻¹ * (B₀ ij - B₀ (ij.2, ij.1))
    B₀ = Bskew + diagFlatCLM n (fun i ↦ B₀ (i, i)) +
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        ((4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p))) • symBasisPQ p q ∧
    symPartCLM n Bskew = 0 := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [Pi.add_apply, diagFlatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symBasisPQ, singleFlat]
    by_cases hij : i = j
    · subst i
      have h0 : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          (4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p)) *
            ((if (j, j) = (p, q) then (1 : ℝ) else 0) +
              (if (j, j) = (q, p) then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ by
          have hne1 : (j, j) ≠ (p, q) := fun h ↦
            (Finset.ne_of_mem_erase hq) ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
          have hne2 : (j, j) ≠ (q, p) := fun h ↦
            (Finset.ne_of_mem_erase hq) ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
          simp [hne1, hne2]
      rw [h0]; simp
    · have hne_ij : i ≠ j := hij
      have hne_ji : j ≠ i := fun h ↦ hij h.symm
      simp only [hne_ij, ↓reduceIte, add_zero]
      have hsum : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          (4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p)) *
            ((if (i, j) = (p, q) then (1 : ℝ) else 0) +
              (if (i, j) = (q, p) then 1 else 0)) =
          (2 : ℝ)⁻¹ * (B₀ (i, j) + B₀ (j, i)) := by
        have hp_term (p : Fin n) : ∑ q ∈ Finset.univ.erase p,
            (4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p)) *
              ((if (i, j) = (p, q) then (1 : ℝ) else 0) +
                (if (i, j) = (q, p) then 1 else 0)) =
            if p = i then (4 : ℝ)⁻¹ * (B₀ (i, j) + B₀ (j, i))
            else if p = j then (4 : ℝ)⁻¹ * (B₀ (j, i) + B₀ (i, j)) else 0 := by
          by_cases hpi : p = i
          · subst p
            rw [Finset.sum_eq_single j (fun q _ hqj ↦ by
              have h1 : (i, j) ≠ (i, q) := fun h ↦ hqj (Prod.mk.inj h).2.symm
              have h2 : (i, j) ≠ (q, i) := fun h ↦ hne_ji (Prod.mk.inj h).2
              simp [h1, h2])
              (fun h ↦ (h (Finset.mem_erase.mpr ⟨hne_ji, Finset.mem_univ j⟩)).elim)]
            have hne : (i, j) ≠ (j, i) := fun h ↦ hne_ij (Prod.mk.inj h).1
            simp [hne]
          · by_cases hpj : p = j
            · subst p
              rw [Finset.sum_eq_single i (fun q _ hqi ↦ by
                have h1 : (i, j) ≠ (j, q) := fun h ↦ hne_ij (Prod.mk.inj h).1
                have h2 : (i, j) ≠ (q, j) := fun h ↦ hqi (Prod.mk.inj h).1.symm
                simp [h1, h2])
                (fun h ↦ (h (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ i⟩)).elim)]
              have hne : (i, j) ≠ (j, i) := fun h ↦ hne_ij (Prod.mk.inj h).1
              simp [hpi, hne]
            · simp only [hpi, hpj, ↓reduceIte]
              exact Finset.sum_eq_zero fun q _ ↦ by
                have h1 : (i, j) ≠ (p, q) := fun h ↦ hpi (Prod.mk.inj h).1.symm
                have h2 : (i, j) ≠ (q, p) := fun h ↦ hpj (Prod.mk.inj h).2.symm
                simp [h1, h2]
        simp_rw [hp_term]
        rw [Finset.sum_eq_add i j hne_ij (fun p _ hp ↦ by simp [hp.1, hp.2])
          (fun h ↦ (h (Finset.mem_univ i)).elim) (fun h ↦ (h (Finset.mem_univ j)).elim)]
        simp only [↓reduceIte, hne_ji]; ring
      rw [hsum]; ring
  · apply Subtype.ext; ext i j
    simp only [symPartCLM_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]; ring

private lemma continuous_ftaylor_param
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ → E₂ → F} (hf : ContDiff ℝ ∞ f.uncurry) (x : E₁) (i : ℕ) :
    Continuous (fun y : E₂ ↦ ftaylorSeries ℝ (fun z ↦ f z y) x i) := by
  have heq : (fun y : E₂ ↦ ftaylorSeries ℝ (fun z ↦ f z y) x i) =
      fun y ↦ (iteratedFDeriv ℝ i f.uncurry (x, y)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ E₁ E₂) := by
    ext y m
    have hcomp : (fun z : E₁ ↦ f z y) =
        (fun w : E₁ × E₂ ↦ f.uncurry (w + (0, y))) ∘
          ContinuousLinearMap.inl ℝ E₁ E₂ := funext fun z ↦ by simp [uncurry]
    have hshift : ContDiff ℝ ∞ (fun w : E₁ × E₂ ↦ f.uncurry (w + (0, y))) :=
      hf.comp (contDiff_id.add contDiff_const)
    change (iteratedFDeriv ℝ i (fun z ↦ f z y) x) m = _
    rw [hcomp, (ContinuousLinearMap.inl ℝ E₁ E₂).iteratedFDeriv_comp_right hshift x (by simp),
      iteratedFDeriv_comp_add_right]; simp
  rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp <|
    (hf.continuous_iteratedFDeriv (mod_cast le_top)).comp (continuous_const.prodMk continuous_id)

private lemma norm_iteratedFDeriv_fderiv_apply_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) (s : ℕ) (a : E) :
    ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ f y v) a‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (s + 1) f a‖ := by
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hcomp : (fun y ↦ fderiv ℝ f y v) = ev ∘ fderiv ℝ f := rfl
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [hcomp]
  calc ‖iteratedFDeriv ℝ s (ev ∘ fderiv ℝ f) a‖
      ≤ ‖ev‖ * ‖iteratedFDeriv ℝ s (fderiv ℝ f) a‖ :=
        ev.norm_iteratedFDeriv_comp_left (hdf.contDiffAt (x := a)) (by simp)
    _ = ‖ev‖ * ‖iteratedFDeriv ℝ (s + 1) f a‖ := by rw [norm_iteratedFDeriv_fderiv]
    _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (s + 1) f a‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
          fun L ↦ by rw [mul_comm]; exact L.le_opNorm v) (norm_nonneg _)

private lemma exists_diag_iteratedFDeriv_bound (n r : ℕ) :
    ∃ K : ℕ → ℝ, (∀ s, 0 ≤ K s) ∧
      ∀ (h : (Fin n → ℝ) → ℝ),
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x) →
        ContDiff ℝ ∞ h →
        ∀ (s : ℕ) {M : ℝ}, 0 ≤ M → (∀ y, ‖iteratedFDeriv ℝ (r + s) h y‖ ≤ M) →
        ∀ (B : Fin r → (Fin n × Fin n → ℝ)) (a : Fin n → ℝ),
          ‖iteratedFDeriv ℝ s
            (fun y : Fin n → ℝ ↦
              (iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n y)) B) a‖ ≤
            K s * M * ∏ j : Fin r, ‖B j‖ := by
  induction r with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun h h_perm _ s M _ hM B a ↦ ?_⟩
    have heq : (fun y : Fin n → ℝ ↦
        (iteratedFDeriv ℝ 0 (liftedSpectral h) (diagFlatCLM n y)) B) = h := by
      ext y; simp [iteratedFDeriv_zero_apply, liftedSpectral_diagFlatCLM h_perm]
    rw [heq, one_mul, Fin.prod_univ_zero, mul_one]
    have h0s := hM a; rw [zero_add] at h0s; exact h0s
  | succ r ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨fun s ↦ (1 + (n : ℝ) ^ 2 * (r : ℝ)) * K (s + 1),
      fun s ↦ mul_nonneg (by positivity) (hK0 (s + 1)),
      fun h h_perm hh s M hM0 hM B a ↦ ?_⟩
    have hF : ContDiff ℝ ∞ (liftedSpectral h) := contDiff_top_liftedSpectral h_perm hh
    let B₀ := B 0
    let Btail : Fin r → (Fin n × Fin n → ℝ) := Fin.tail B
    have hB_eq : Fin.cons B₀ Btail = B := Fin.cons_self_tail B
    have hprod_tail : ‖B₀‖ * ∏ j : Fin r, ‖Btail j‖ = ∏ j : Fin (r + 1), ‖B j‖ := by
      rw [← hB_eq, Fin.prod_univ_succ]; rfl
    have hM' : ∀ y, ‖iteratedFDeriv ℝ (r + (s + 1)) h y‖ ≤ M := fun y ↦ by
      have hidx : r + (s + 1) = r + 1 + s := by omega
      rw [hidx]; exact hM y
    let evB := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ Fin n × Fin n → ℝ) ℝ Btail
    let φdiag : (Fin n → ℝ) → ℝ := (evB ∘ iteratedFDeriv ℝ r (liftedSpectral h)) ∘ diagFlatCLM n
    have hφdiag_smooth : ContDiff ℝ ∞ φdiag :=
      evB.contDiff.comp <|
        (hF.iteratedFDeriv_right (m := ∞) (i := r) (by simp)).comp (diagFlatCLM n).contDiff
    let cDiag : Fin n → ℝ := fun i ↦ B₀ (i, i)
    have hcDiag_norm : ‖cDiag‖ ≤ ‖B₀‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg B₀)]; intro i
      exact norm_le_pi_norm B₀ (i, i)
    have hdiag_eq (y : Fin n → ℝ) :
        (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y))
            (Fin.cons (diagFlatCLM n cDiag) Btail) =
          fderiv ℝ φdiag y cDiag := by
      have hd_iter : HasFDerivAt (iteratedFDeriv ℝ r (liftedSpectral h))
          (fderiv ℝ (iteratedFDeriv ℝ r (liftedSpectral h)) (diagFlatCLM n y))
          (diagFlatCLM n y) :=
        ((hF.iteratedFDeriv_right (m := ∞) (i := r) (by simp)).differentiable (by simp)
          (diagFlatCLM n y)).hasFDerivAt
      have hd1 : HasFDerivAt φdiag
          ((evB.comp (fderiv ℝ (iteratedFDeriv ℝ r (liftedSpectral h))
            (diagFlatCLM n y))).comp (diagFlatCLM n)) y :=
        (evB.hasFDerivAt.comp (diagFlatCLM n y) hd_iter).comp y (diagFlatCLM n).hasFDerivAt
      rw [hd1.fderiv, iteratedFDeriv_succ_apply_left (Fin.cons (diagFlatCLM n cDiag) Btail)]
      rfl
    have hdiag_bound :
        ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ φdiag y cDiag) a‖ ≤
          K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖ := by
      calc ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ φdiag y cDiag) a‖
          ≤ ‖cDiag‖ * ‖iteratedFDeriv ℝ (s + 1) φdiag a‖ :=
            norm_iteratedFDeriv_fderiv_apply_le hφdiag_smooth cDiag s a
        _ ≤ ‖B₀‖ * (K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖) :=
            mul_le_mul hcDiag_norm (hK h h_perm hh (s + 1) hM0 hM' Btail a)
              (norm_nonneg _) (norm_nonneg B₀)
        _ = K (s + 1) * M * (‖B₀‖ * ∏ j : Fin r, ‖Btail j‖) := by ring
        _ = K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖ := by rw [hprod_tail]
    have hoff_bound (p : Fin n) (q : Fin n) (hpq : q ≠ p) :
        ‖iteratedFDeriv ℝ s (fun y : Fin n → ℝ ↦
          ((4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p))) *
            (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y))
              (Fin.cons (symBasisPQ p q) Btail)) a‖ ≤
          (r : ℝ) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖ := by
      let term (m : Fin r) (y : Fin n → ℝ) : ℝ :=
        (iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n y))
          (Function.update Btail m (commSkewFlat p q (Btail m)))
      have hterm_smooth (m : Fin r) : ContDiff ℝ ∞ (term m) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ Fin n × Fin n → ℝ) ℝ
          (Function.update Btail m (commSkewFlat p q (Btail m)))).contDiff.comp <|
          (hF.iteratedFDeriv_right (m := ∞) (i := r) (by simp)).comp (diagFlatCLM n).contDiff
      let ψ : (Fin n → ℝ) → ℝ := fun y ↦ ∑ m : Fin r, term m y
      have hψ_smooth : ContDiff ℝ ∞ ψ := ContDiff.sum fun m _ ↦ hterm_smooth m
      let gInt (y : Fin n → ℝ) (t : ℝ) : ℝ :=
        fderiv ℝ ψ (interpCLM p q t y) (unitVec p)
      have hgInt_smooth : ContDiff ℝ ∞ gInt.uncurry :=
        (ContinuousLinearMap.apply ℝ ℝ (unitVec p)).contDiff.comp <|
          (hψ_smooth.fderiv_right (by simp)).comp (contDiff_interpCLM_uncurry p q)
      let compNorm (i : ℕ) (p_1 : (Fin n → ℝ) × ℝ) : ℝ :=
        ‖(iteratedFDeriv ℝ i gInt.uncurry p_1).compContinuousLinearMap
          (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)‖
      have hcompNorm_cont (i : ℕ) : Continuous (compNorm i) :=
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)).continuous.comp
          (hgInt_smooth.continuous_iteratedFDeriv (by simp))).norm
      let sumNorm (p_1 : (Fin n → ℝ) × ℝ) : ℝ :=
        ∑ i ∈ Finset.range (s + 1), compNorm i p_1
      have hsumNorm_cont : Continuous sumNorm := by
        have hind : ∀ u : Finset ℕ, Continuous (fun p_1 ↦ ∑ i ∈ u, compNorm i p_1) := by
          intro u; induction u using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert i u hiu ihu =>
            simp only [Finset.sum_insert hiu]; exact (hcompNorm_cont i).add ihu
        exact hind (Finset.range (s + 1))
      obtain ⟨C_loc, hC_loc⟩ := (isCompact_closedBall a 1 |>.prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        hsumNorm_cont.continuousOn
      have hloc_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Metric.ball a 1,
          ∀ (i : ℕ), (i : ℕ∞ω) ≤ (s : ℕ∞ω) →
            ‖ftaylorSeries ℝ (fun z ↦ gInt z t) y i‖ ≤ max C_loc 0 := by
        intro t ht y hy i hi
        have his : i ∈ Finset.range (s + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hi))
        have heq_ft : ftaylorSeries ℝ (fun z ↦ gInt z t) y i =
            (iteratedFDeriv ℝ i gInt.uncurry (y, t)).compContinuousLinearMap
              (fun _ ↦ ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) := by
          ext v
          have hcomp : (fun z ↦ gInt z t) =
              (fun w : (Fin n → ℝ) × ℝ ↦ gInt.uncurry (w + (0, t))) ∘
                ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ := funext fun _ ↦ by simp [uncurry]
          have hsh : ContDiff ℝ ∞ (fun w : (Fin n → ℝ) × ℝ ↦ gInt.uncurry (w + (0, t))) :=
            hgInt_smooth.comp (contDiff_id.add contDiff_const)
          change (iteratedFDeriv ℝ i (fun z ↦ gInt z t) y) v = _
          rw [hcomp, (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ).iteratedFDeriv_comp_right hsh y
            (by simp), iteratedFDeriv_comp_add_right]; simp
        rw [heq_ft]
        have hnonneg : 0 ≤ sumNorm (y, t) := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hle_sum : compNorm i (y, t) ≤ sumNorm (y, t) :=
          Finset.single_le_sum (f := fun j ↦ compNorm j (y, t)) (fun _ _ ↦ norm_nonneg _) his
        have hle_C : sumNorm (y, t) ≤ C_loc := by
          simpa only [Real.norm_of_nonneg hnonneg] using
            hC_loc (y, t) ⟨Metric.ball_subset_closedBall hy, Set.Ioc_subset_Icc_self ht⟩
        exact (hle_sum.trans hle_C).trans (le_max_left _ _)
      have htaylor : HasFTaylorSeriesUpToOn (s : ℕ∞ω)
          (fun y : Fin n → ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, gInt y t)
          (fun y i ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ftaylorSeries ℝ (fun z ↦ gInt z t) y i)
          (Metric.ball a 1) :=
        hasFTaylorSeriesUpToOn_integral_of_le_bound Metric.isOpen_ball
          (bound := fun _ _ ↦ max C_loc 0)
          (fun y _ i _ ↦ (continuous_ftaylor_param hgInt_smooth y i).aestronglyMeasurable)
          (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioc) hloc_bound)
          (fun _ _ ↦ (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ max C_loc 0)
            (Set.Icc 0 1)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Eventually.of_forall fun t ↦
            ((hgInt_smooth.comp (contDiff_id.prodMk (contDiff_const (c := t)))).ftaylorSeries.of_le
              (m := (s : ℕ∞ω)) (by simp)).hasFTaylorSeriesUpToOn (s := Metric.ball a 1))
      have hint_deriv_eq :
          iteratedFDeriv ℝ s (fun y : Fin n → ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, gInt y t) a =
            ∫ t in Set.Ioc (0 : ℝ) 1, iteratedFDeriv ℝ s (fun z ↦ gInt z t) a := by
        rw [← iteratedFDerivWithin_of_isOpen s Metric.isOpen_ball (Metric.mem_ball_self one_pos)]
        exact (htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := s) le_rfl
          Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self one_pos)).symm
      have hgInt_t_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ s (fun z ↦ gInt z t) a‖ ≤
            2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖ := by
        intro t ht
        let h_inner (w : Fin n → ℝ) : ℝ := fderiv ℝ ψ w (unitVec p)
        have hh_inner_smooth : ContDiff ℝ ∞ h_inner :=
          (ContinuousLinearMap.apply ℝ ℝ (unitVec p)).contDiff.comp
            (hψ_smooth.fderiv_right (by simp))
        have hcomp_t : (fun z ↦ gInt z t) = h_inner ∘ interpCLM p q t := rfl
        rw [hcomp_t, (interpCLM p q t).iteratedFDeriv_comp_right hh_inner_smooth a (by simp)]
        have hnorm_L : ∏ _ : Fin s, ‖interpCLM p q t‖ ≤ 1 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) (norm_interpCLM_le_one p q ht.1.le ht.2)
        have hψ_s1 (z : Fin n → ℝ) :
            ‖iteratedFDeriv ℝ (s + 1) ψ z‖ ≤
              2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖ := by
          rw [iteratedFDeriv_finset_sum Finset.univ (s + 1) term
            (fun m _ ↦ (hterm_smooth m).of_le (by simp)) z]
          refine (norm_sum_le _ _).trans ?_
          have hterm_bound (m : Fin r) :
              ‖iteratedFDeriv ℝ (s + 1) (term m) z‖ ≤
                2 * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖ := by
            refine (hK h h_perm hh (s + 1) hM0 hM'
              (Function.update Btail m (commSkewFlat p q (Btail m))) z).trans ?_
            have hprod_upd : ∏ j : Fin r,
                ‖Function.update Btail m (commSkewFlat p q (Btail m)) j‖ ≤
                2 * ∏ j : Fin r, ‖Btail j‖ := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m), Function.update_self,
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
              have herase : ∏ j ∈ Finset.univ.erase m,
                  ‖Function.update Btail m (commSkewFlat p q (Btail m)) j‖ =
                  ∏ j ∈ Finset.univ.erase m, ‖Btail j‖ :=
                Finset.prod_congr rfl fun j hj ↦ by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [herase, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (norm_commSkewFlat_le hpq.symm (Btail m))
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            calc K (s + 1) * M * ∏ j : Fin r,
                  ‖Function.update Btail m (commSkewFlat p q (Btail m)) j‖
                ≤ K (s + 1) * M * (2 * ∏ j : Fin r, ‖Btail j‖) :=
                  mul_le_mul_of_nonneg_left hprod_upd (mul_nonneg (hK0 (s + 1)) hM0)
              _ = 2 * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖ := by ring
          calc ∑ m : Fin r, ‖iteratedFDeriv ℝ (s + 1) (term m) z‖
              ≤ ∑ _m : Fin r, (2 * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖) :=
                Finset.sum_le_sum fun m _ ↦ hterm_bound m
            _ = 2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖ := by simp; ring
        calc ‖(iteratedFDeriv ℝ s h_inner (interpCLM p q t a)).compContinuousLinearMap
              (fun _ ↦ interpCLM p q t)‖
            ≤ ‖iteratedFDeriv ℝ s h_inner (interpCLM p q t a)‖ *
                ∏ _ : Fin s, ‖interpCLM p q t‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖iteratedFDeriv ℝ s h_inner (interpCLM p q t a)‖ * 1 :=
              mul_le_mul_of_nonneg_left hnorm_L (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ s h_inner (interpCLM p q t a)‖ := mul_one _
          _ ≤ ‖unitVec p‖ * ‖iteratedFDeriv ℝ (s + 1) ψ (interpCLM p q t a)‖ :=
              norm_iteratedFDeriv_fderiv_apply_le hψ_smooth (unitVec p) s _
          _ ≤ 1 * (2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖) :=
              mul_le_mul (norm_unitVec_le_one p) (hψ_s1 _) (norm_nonneg _) zero_le_one
          _ = 2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖ := one_mul _
      have coeff_le : |(4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p))| ≤ 2⁻¹ * ‖B₀‖ := by
        have h1 : |B₀ (p, q)| ≤ ‖B₀‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm B₀ (p, q)
        have h2 : |B₀ (q, p)| ≤ ‖B₀‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm B₀ (q, p)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4⁻¹)]
        linarith [abs_add_le (B₀ (p, q)) (B₀ (q, p))]
      have heq_int : (fun y : Fin n → ℝ ↦
          ((4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p))) *
            (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y))
              (Fin.cons (symBasisPQ p q) Btail)) =
          ((4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p))) •
            fun y ↦ ∫ t in Set.Ioc (0 : ℝ) 1, gInt y t := by
        ext y; simp only [Pi.smul_apply, smul_eq_mul]
        rw [silhavy_offDiag_integral_eq h_perm hh hpq.symm Btail y]
      have hint_smooth : ContDiffOn ℝ s
          (fun y : Fin n → ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, gInt y t) (Metric.ball a 1) :=
        htaylor.contDiffOn
      rw [heq_int, iteratedFDeriv_const_smul_apply
        (hint_smooth.contDiffAt (Metric.ball_mem_nhds a one_pos)), norm_smul, Real.norm_eq_abs,
        hint_deriv_eq]
      have hint_norm : ‖∫ t in Set.Ioc (0 : ℝ) 1, iteratedFDeriv ℝ s (fun z ↦ gInt z t) a‖ ≤
          2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖ :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans <|
          (setIntegral_mono_on
            (((continuous_ftaylor_param hgInt_smooth a s).norm.continuousOn
              ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            ((continuousOn_const : ContinuousOn
              (fun _ : ℝ ↦ 2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖)
              (Set.Icc 0 1)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            measurableSet_Ioc
            fun t ht ↦ hgInt_t_bound t ht).trans (by simp)
      calc |(4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p))| *
            ‖∫ t in Set.Ioc (0 : ℝ) 1, iteratedFDeriv ℝ s (fun z ↦ gInt z t) a‖
          ≤ (2⁻¹ * ‖B₀‖) * (2 * (r : ℝ) * K (s + 1) * M * ∏ j : Fin r, ‖Btail j‖) :=
            mul_le_mul coeff_le hint_norm (norm_nonneg _)
              (mul_nonneg (by positivity) (norm_nonneg B₀))
        _ = (r : ℝ) * K (s + 1) * M * (‖B₀‖ * ∏ j : Fin r, ‖Btail j‖) := by ring
        _ = (r : ℝ) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖ := by rw [hprod_tail]
    obtain ⟨hB₀_dec, hBskew⟩ := decomp_flat B₀
    let termPQ (p q : Fin n) (y : Fin n → ℝ) : ℝ :=
      ((4 : ℝ)⁻¹ * (B₀ (p, q) + B₀ (q, p))) *
        (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y))
          (Fin.cons (symBasisPQ p q) Btail)
    have htermPQ_smooth (p q : Fin n) : ContDiff ℝ s (termPQ p q) := by
      let evPQ := ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (r + 1) ↦ Fin n × Fin n → ℝ) ℝ (Fin.cons (symBasisPQ p q) Btail)
      exact (contDiff_const.mul (evPQ.contDiff.comp <|
        (hF.iteratedFDeriv_right (m := ∞) (i := r + 1) (by simp)).comp
          (diagFlatCLM n).contDiff)).of_le (by simp)
    have htotal_eq (y : Fin n → ℝ) :
        (iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y)) B =
          fderiv ℝ φdiag y cDiag +
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, termPQ p q y := by
      let M_y := iteratedFDeriv ℝ (r + 1) (liftedSpectral h) (diagFlatCLM n y)
      change M_y B = _
      rw [← hB_eq]
      have hcons_eq (X : Fin n × Fin n → ℝ) :
          Fin.cons X Btail =
            Function.update (α := Fin (r + 1)) (β := fun _ ↦ Fin n × Fin n → ℝ)
              (Fin.cons B₀ Btail) 0 X := by
        ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp
      let L0 : (Fin n × Fin n → ℝ) →L[ℝ] ℝ := M_y.toContinuousLinearMap (Fin.cons B₀ Btail) 0
      have hL0_apply (X : Fin n × Fin n → ℝ) : L0 X = M_y (Fin.cons X Btail) := by
        simp [L0, ← hcons_eq X]
      rw [← hL0_apply B₀, hB₀_dec, map_add, map_add, hL0_apply, hL0_apply,
        iteratedFDeriv_skew_zero h hBskew, zero_add, hdiag_eq]
      congr 1
      rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, smul_eq_mul, hL0_apply]
    have hsum_iter_off :
        iteratedFDeriv ℝ s (fun y : Fin n → ℝ ↦
          fderiv ℝ φdiag y cDiag +
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, termPQ p q y) a =
        iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ φdiag y cDiag) a +
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, iteratedFDeriv ℝ s (termPQ p q) a := by
      have h1 : ContDiff ℝ s (fun y ↦ fderiv ℝ φdiag y cDiag) :=
        (ContinuousLinearMap.apply ℝ ℝ cDiag).contDiff.comp
          (hφdiag_smooth.fderiv_right (m := (s : ℕ∞ω)) (by simp))
      have h2 : ContDiff ℝ s (fun y ↦ ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, termPQ p q y) :=
        ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ htermPQ_smooth p q
      change iteratedFDeriv ℝ s ((fun y ↦ fderiv ℝ φdiag y cDiag) +
        fun y ↦ ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, termPQ p q y) a = _
      rw [iteratedFDeriv_add_apply h1.contDiffAt h2.contDiffAt]
      congr 1
      rw [iteratedFDeriv_finset_sum Finset.univ s
        (fun p y ↦ ∑ q ∈ Finset.univ.erase p, termPQ p q y)
        (fun p _ ↦ ContDiff.sum fun q _ ↦ htermPQ_smooth p q) a]
      exact Finset.sum_congr rfl fun p _ ↦
        iteratedFDeriv_finset_sum (Finset.univ.erase p) s (termPQ p)
          (fun q _ ↦ htermPQ_smooth p q) a
    rw [funext htotal_eq, hsum_iter_off]
    refine (norm_add_le _ _).trans ?_
    have hoff_total :
        ‖∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, iteratedFDeriv ℝ s (termPQ p q) a‖ ≤
          (n : ℝ) ^ 2 * ((r : ℝ) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p : Fin n, ‖∑ q ∈ Finset.univ.erase p, iteratedFDeriv ℝ s (termPQ p q) a‖
          ≤ ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
              ((r : ℝ) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖) :=
            Finset.sum_le_sum fun p _ ↦ (norm_sum_le _ _).trans <|
              Finset.sum_le_sum fun q hq ↦ hoff_bound p q (Finset.ne_of_mem_erase hq)
        _ ≤ ∑ _p : Fin n, (n : ℝ) * ((r : ℝ) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖) :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.univ.erase p).card : ℝ) ≤ n := by
                exact_mod_cast (Finset.card_le_univ (Finset.univ.erase p)).trans_eq
                  (Fintype.card_fin n)
              exact mul_le_mul_of_nonneg_right hc
                (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (hK0 (s + 1))) hM0)
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        _ = (n : ℝ) ^ 2 * ((r : ℝ) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖) := by
            simp [sq]; ring
    calc ‖iteratedFDeriv ℝ s (fun y ↦ fderiv ℝ φdiag y cDiag) a‖ +
          ‖∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, iteratedFDeriv ℝ s (termPQ p q) a‖
        ≤ K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖ +
            (n : ℝ) ^ 2 * ((r : ℝ) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖) :=
          add_le_add hdiag_bound hoff_total
      _ = (1 + (n : ℝ) ^ 2 * (r : ℝ)) * K (s + 1) * M * ∏ j : Fin (r + 1), ‖B j‖ := by ring

private lemma exists_liftedSpectral_iteratedFDeriv_bound (n r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : (Fin n → ℝ) → ℝ),
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), h (x ∘ σ) = h x) →
        ContDiff ℝ ∞ h →
        ∀ {M : ℝ}, 0 ≤ M → (∀ y, ‖iteratedFDeriv ℝ r h y‖ ≤ M) →
        ∀ Z : Fin n × Fin n → ℝ,
          ‖iteratedFDeriv ℝ r (liftedSpectral h) Z‖ ≤ C * M := by
  obtain ⟨K, hK0, hK⟩ := exists_diag_iteratedFDeriv_bound n r
  refine ⟨K 0 * ((n : ℝ) ^ 2) ^ r, mul_nonneg (hK0 0) (by positivity),
    fun h h_perm hh M hM0 hM Z ↦ ?_⟩
  have hF : ContDiff ℝ ∞ (liftedSpectral h) := contDiff_top_liftedSpectral h_perm hh
  obtain ⟨U, hUUt, hUtU, hZ_eq⟩ := exists_orth_diag_selfAdjoint (symPartCLM n Z)
  let a := selfAdjointEigenvalues (symPartCLM n Z)
  let Zsym := conjFlatCLM n U (diagFlatCLM n a)
  let Zskew := Z - Zsym
  have hsym_Zsym : symPartCLM n Zsym = symPartCLM n Z := by
    apply Subtype.ext
    rw [symPartCLM_conjFlatCLM, symPartCLM_diagFlatCLM, coe_diagSelfAdjointCLM, ← hZ_eq]
  have hsym_skew : symPartCLM n Zskew = 0 := by
    simp only [Zskew, map_sub, hsym_Zsym, sub_self]
  have hshift_eq : iteratedFDeriv ℝ r (liftedSpectral h) Z =
      iteratedFDeriv ℝ r (liftedSpectral h) Zsym := by
    have hZ_split : Z = Zsym + Zskew := by simp [Zskew]
    have hinv : (fun Y ↦ liftedSpectral h (Y + Zskew)) = liftedSpectral h := by
      ext Y; dsimp only [liftedSpectral, Function.comp_apply]
      rw [map_add, hsym_skew, add_zero]
    rw [hZ_split, ← iteratedFDeriv_comp_add_right, hinv]
  have hUt_Zsym : conjFlatCLM n Uᵀ Zsym = diagFlatCLM n a := by
    have hsym_conj : ∀ (V : Matrix (Fin n) (Fin n) ℝ) (W : Fin n × Fin n → ℝ),
        (∀ i j, W (i, j) = W (j, i)) →
        ∀ i j, conjFlatCLM n V W (i, j) = conjFlatCLM n V W (j, i) := by
      intro V W hW i j
      simp only [conjFlatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hW l k]; ring
    have hdiag_sym : ∀ i j, diagFlatCLM n a (i, j) = diagFlatCLM n a (j, i) := fun i j ↦ by
      simp only [diagFlatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hij : i = j
      · subst i; simp
      · simp [hij, Ne.symm hij]
    have hUtZ_sym := hsym_conj Uᵀ Zsym (hsym_conj U (diagFlatCLM n a) hdiag_sym)
    have hsym_eq : (symPartCLM n (conjFlatCLM n Uᵀ Zsym) : Matrix (Fin n) (Fin n) ℝ) =
        (symPartCLM n (diagFlatCLM n a) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [symPartCLM_conjFlatCLM, Matrix.transpose_transpose, hsym_Zsym, hZ_eq,
        symPartCLM_diagFlatCLM, coe_diagSelfAdjointCLM]
      calc Uᵀ * (U * Matrix.diagonal a * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal a * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal a := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    ext ⟨i, j⟩
    have hij := congr_fun₂ hsym_eq i j
    simp only [symPartCLM_apply, hUtZ_sym j i, hdiag_sym j i] at hij
    linarith
  have hcomp_Ut : liftedSpectral h ∘ conjFlatCLM n Uᵀ = liftedSpectral h :=
    funext (liftedSpectral_conjFlatCLM (by rw [Matrix.transpose_transpose]; exact hUUt) h)
  have hiter_Ut : iteratedFDeriv ℝ r (liftedSpectral h) Zsym =
      (iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n a)).compContinuousLinearMap
        (fun _ ↦ conjFlatCLM n Uᵀ) := by
    have hit := (conjFlatCLM n Uᵀ).iteratedFDeriv_comp_right hF Zsym (i := r) (by simp)
    rwa [hcomp_Ut, hUt_Zsym] at hit
  have hdiag_norm : ‖iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n a)‖ ≤ K 0 * M := by
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (hK0 0) hM0) fun B ↦ ?_
    have hb := hK h h_perm hh 0 hM0 (by simpa using hM) B a
    simpa only [norm_iteratedFDeriv_zero] using hb
  have hUt_norm : ∏ _ : Fin r, ‖conjFlatCLM n Uᵀ‖ ≤ ((n : ℝ) ^ 2) ^ r := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_conjFlatCLM_le (by rw [Matrix.transpose_transpose]; exact hUUt)) r
  rw [hshift_eq, hiter_Ut]
  calc ‖(iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n a)).compContinuousLinearMap
          (fun _ ↦ conjFlatCLM n Uᵀ)‖
      ≤ ‖iteratedFDeriv ℝ r (liftedSpectral h) (diagFlatCLM n a)‖ *
          ∏ _ : Fin r, ‖conjFlatCLM n Uᵀ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (K 0 * M) * ((n : ℝ) ^ 2) ^ r :=
        mul_le_mul hdiag_norm hUt_norm (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (hK0 0) hM0)
    _ = K 0 * ((n : ℝ) ^ 2) ^ r * M := by ring

/-! ### Section 4: Uniform-Cauchy $C^p$ Limit and $S_n$-Symmetrized Mollification -/

private lemma tendstoUniformly_of_cauchy_zero {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℕ → X → Y} {F₀ : X → Y}
    (hlim : ∀ x, Tendsto (fun m ↦ F m x) atTop (𝓝 (F₀ x)))
    (hcauchy0 : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m₁ ≥ N, ∀ m₂ ≥ N, ∀ x : X,
      ‖iteratedFDeriv ℝ 0 (F m₁) x - iteratedFDeriv ℝ 0 (F m₂) x‖ < ε) :
    TendstoUniformly F F₀ atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ := hcauchy0 (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun m₁ hm₁ x ↦ ?_⟩
  have hdist_le : ∀ m₂ ≥ N, dist (F m₂ x) (F m₁ x) ≤ ε / 2 := fun m₂ hm₂ ↦ by
    rw [dist_eq_norm]
    have h0 := hN m₂ hm₂ m₁ hm₁ x
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h0
    exact h0.le
  exact lt_of_le_of_lt
    (le_of_tendsto ((hlim x).dist tendsto_const_nhds)
      (Filter.eventually_atTop.mpr ⟨N, hdist_le⟩))
    (half_lt_self hε)

private lemma contDiff_of_uniform_cauchy_iteratedFDeriv.{u} :
    ∀ (p : ℕ) {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {F : ℕ → X → Y} {F₀ : X → Y},
      (∀ m, ContDiff ℝ p (F m)) →
      (∀ x, Tendsto (fun m ↦ F m x) atTop (𝓝 (F₀ x))) →
      (∀ k ≤ p, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m₁ ≥ N, ∀ m₂ ≥ N, ∀ x : X,
        ‖iteratedFDeriv ℝ k (F m₁) x - iteratedFDeriv ℝ k (F m₂) x‖ < ε) →
      ContDiff ℝ p F₀
  | 0, X, Y, _, _, _, _, _, F, F₀, hF, hlim, hcauchy =>
    contDiff_zero.mpr <|
      (tendstoUniformly_of_cauchy_zero hlim (hcauchy 0 le_rfl)).continuous
        (Eventually.of_forall fun m ↦ (hF m).continuous).frequently
  | p + 1, X, Y, _, _, _, _, _, F, F₀, hF, hlim, hcauchy => by
    let G (m : ℕ) (x : X) : X →L[ℝ] Y := fderiv ℝ (F m) x
    have hG_diff (m : ℕ) : ContDiff ℝ p (G m) :=
      (hF m).fderiv_right (m := p) (by exact_mod_cast le_rfl)
    have hG_cauchy : ∀ j ≤ p, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m₁ ≥ N, ∀ m₂ ≥ N, ∀ x : X,
        ‖iteratedFDeriv ℝ j (G m₁) x - iteratedFDeriv ℝ j (G m₂) x‖ < ε := by
      intro j hj ε hε
      obtain ⟨N, hN⟩ := hcauchy (j + 1) (Nat.add_le_add_right hj 1) ε hε
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ x ↦ ?_⟩
      have hsub_G : G m₁ - G m₂ = fderiv ℝ (F m₁ - F m₂) :=
        funext fun z ↦ (fderiv_sub ((hF m₁).differentiable (by simp) z)
          ((hF m₂).differentiable (by simp) z)).symm
      have heq1 : iteratedFDeriv ℝ j (G m₁) x - iteratedFDeriv ℝ j (G m₂) x =
          iteratedFDeriv ℝ j (fderiv ℝ (F m₁ - F m₂)) x := by
        rw [← hsub_G, ← iteratedFDeriv_sub_apply
          ((hG_diff m₁).contDiffAt.of_le (by exact_mod_cast hj))
          ((hG_diff m₂).contDiffAt.of_le (by exact_mod_cast hj))]
      have heq2 : iteratedFDeriv ℝ (j + 1) (F m₁ - F m₂) x =
          iteratedFDeriv ℝ (j + 1) (F m₁) x - iteratedFDeriv ℝ (j + 1) (F m₂) x :=
        iteratedFDeriv_sub_apply
          ((hF m₁).contDiffAt.of_le (by exact_mod_cast Nat.add_le_add_right hj 1))
          ((hF m₂).contDiffAt.of_le (by exact_mod_cast Nat.add_le_add_right hj 1))
      rw [heq1, norm_iteratedFDeriv_fderiv, heq2]
      exact hN m₁ hm₁ m₂ hm₂ x
    have hG_conv (x : X) : ∃ g₀ : X →L[ℝ] Y, Tendsto (fun m ↦ G m x) atTop (𝓝 g₀) := by
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨N, hN⟩ := hG_cauchy 0 (Nat.zero_le p) ε hε
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
      rw [dist_eq_norm]
      have h0 := hN m₁ hm₁ m₂ hm₂ x
      rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h0
    choose G₀ hG₀_lim using hG_conv
    have hG_unif : TendstoUniformly G G₀ atTop :=
      tendstoUniformly_of_cauchy_zero hG₀_lim (hG_cauchy 0 (Nat.zero_le p))
    have hG₀_diff : ContDiff ℝ p G₀ :=
      contDiff_of_uniform_cauchy_iteratedFDeriv p hG_diff hG₀_lim hG_cauchy
    have hF₀_hasFDeriv : ∀ x : X, HasFDerivAt F₀ (G₀ x) x :=
      hasFDerivAt_of_tendstoUniformly hG_unif
        (fun m x ↦ ((hF m).differentiable (by simp) x).hasFDerivAt) hlim
    have hF₀_fderiv_eq : fderiv ℝ F₀ = G₀ := funext fun x ↦ (hF₀_hasFDeriv x).fderiv
    have hsucc : ContDiff ℝ ((p : ℕ∞ω) + 1) F₀ :=
      contDiff_succ_iff_fderiv.mpr ⟨fun x ↦ (hF₀_hasFDeriv x).differentiableAt,
        fun hω ↦ by simp at hω, hF₀_fderiv_eq ▸ hG₀_diff⟩
    exact_mod_cast hsucc

private noncomputable def permPiCLM {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun x := x ∘ σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (σ i)

private lemma norm_permPiCLM_le_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ‖permPiCLM σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]; intro i
    exact norm_le_pi_norm x (σ i)

/-- **Compact-support finite-$C^p$ symmetric spectral smoothness**: for $n, p \in \mathbb{N}$ and
every compactly supported $S_n$-invariant function $g_0 \in C^p(\mathbb{R}^n, \mathbb{R})$, the
spectral composition `g₀ ∘ selfAdjointEigenvalues` belongs to
$C^p(\mathcal{S}_n(\mathbb{R}), \mathbb{R})$. -/
theorem contDiff_comp_selfAdjointEigenvalues_of_hasCompactSupport {n p : ℕ}
    {g₀ : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), g₀ (x ∘ σ) = g₀ x)
    (hg₀ : ContDiff ℝ p g₀) (hsupp : HasCompactSupport g₀) :
    ContDiff ℝ p (g₀ ∘ selfAdjointEigenvalues (n := n)) := by
  obtain ⟨rawSeq, _, _, _, hraw_smooth, hraw_tend⟩ :=
    ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
      (N := (p : ℕ∞)) hg₀ hsupp isOpen_univ (Set.subset_univ _)
  let gSym (m : ℕ) (x : Fin n → ℝ) : ℝ :=
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), rawSeq m (x ∘ σ)
  have hgSym_perm (m : ℕ) (τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
      gSym m (x ∘ τ) = gSym m x := by
    dsimp only [gSym]; congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ rfl
  have hgSym_smooth (m : ℕ) : ContDiff ℝ ∞ (gSym m) :=
    contDiff_const.mul (ContDiff.sum fun σ _ ↦ (hraw_smooth m).1.comp (permPiCLM σ).contDiff)
  have hgSym_tend : ∀ k ≤ p,
      TendstoUniformly (fun m ↦ iteratedFDeriv ℝ k (gSym m))
        (iteratedFDeriv ℝ k g₀) atTop := by
    intro k hk
    have hg₀_k : ContDiff ℝ k g₀ := hg₀.of_le (by exact_mod_cast hk)
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp (hraw_tend k (by exact_mod_cast hk)) ε hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm x ↦ ?_⟩
    have hraw_k : ContDiff ℝ k (rawSeq m) := (hraw_smooth m).1.of_le (by simp)
    have hrg : ContDiff ℝ k (rawSeq m - g₀) := hraw_k.sub hg₀_k
    rw [dist_eq_norm]
    have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    have hg₀_avg : g₀ = fun y ↦ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), g₀ (permPiCLM σ y) := by
      ext y; have hsum : ∑ σ : Equiv.Perm (Fin n), g₀ (permPiCLM σ y) =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * g₀ y := by
        simp [permPiCLM, h_perm]
      rw [hsum, inv_mul_cancel_left₀ hcard_pos.ne']
    have hdiff_eq : gSym m - g₀ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
        fun y ↦ ∑ σ : Equiv.Perm (Fin n), ((rawSeq m - g₀) ∘ permPiCLM σ) y := by
      ext y; conv_lhs => rw [Pi.sub_apply, hg₀_avg]
      simp only [gSym, permPiCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, Function.comp_apply, Pi.sub_apply, smul_eq_mul,
        ← mul_sub, ← Finset.sum_sub_distrib]
    have hsub_iter : iteratedFDeriv ℝ k g₀ x - iteratedFDeriv ℝ k (gSym m) x =
        -(iteratedFDeriv ℝ k (gSym m - g₀) x) := by
      rw [iteratedFDeriv_sub_apply ((hgSym_smooth m).contDiffAt.of_le (by simp))
        hg₀_k.contDiffAt, neg_sub]
    rw [hsub_iter, norm_neg, hdiff_eq]
    have hsum_cd : ContDiff ℝ k
        (fun y ↦ ∑ σ : Equiv.Perm (Fin n), ((rawSeq m - g₀) ∘ permPiCLM σ) y) :=
      ContDiff.sum fun σ _ ↦ hrg.comp (permPiCLM σ).contDiff
    rw [iteratedFDeriv_const_smul_apply hsum_cd.contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le),
      iteratedFDeriv_finset_sum Finset.univ k (fun σ ↦ (rawSeq m - g₀) ∘ permPiCLM σ)
        (fun σ _ ↦ hrg.comp (permPiCLM σ).contDiff) x]
    have hterm_lt (σ : Equiv.Perm (Fin n)) :
        ‖iteratedFDeriv ℝ k ((rawSeq m - g₀) ∘ permPiCLM σ) x‖ < ε := by
      rw [(permPiCLM σ).iteratedFDeriv_comp_right hrg x le_rfl]
      have hprod1 : ∏ _ : Fin k, ‖permPiCLM σ‖ ≤ 1 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (norm_permPiCLM_le_one σ)
      have h1 : ‖(iteratedFDeriv ℝ k (rawSeq m - g₀) (permPiCLM σ x)).compContinuousLinearMap
          (fun _ ↦ permPiCLM σ)‖ ≤ ‖iteratedFDeriv ℝ k (rawSeq m - g₀) (permPiCLM σ x)‖ := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        calc ‖iteratedFDeriv ℝ k (rawSeq m - g₀) (permPiCLM σ x)‖ * ∏ _ : Fin k, ‖permPiCLM σ‖
            ≤ ‖iteratedFDeriv ℝ k (rawSeq m - g₀) (permPiCLM σ x)‖ * 1 :=
              mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ k (rawSeq m - g₀) (permPiCLM σ x)‖ := mul_one _
      refine lt_of_le_of_lt h1 ?_
      rw [iteratedFDeriv_sub_apply hraw_k.contDiffAt hg₀_k.contDiffAt, ← dist_eq_norm, dist_comm]
      exact hN m hm (permPiCLM σ x)
    have hsum_lt : ‖∑ σ : Equiv.Perm (Fin n),
        iteratedFDeriv ℝ k ((rawSeq m - g₀) ∘ permPiCLM σ) x‖ <
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ε := by
      calc ‖∑ σ : Equiv.Perm (Fin n), iteratedFDeriv ℝ k ((rawSeq m - g₀) ∘ permPiCLM σ) x‖
          ≤ ∑ σ : Equiv.Perm (Fin n),
              ‖iteratedFDeriv ℝ k ((rawSeq m - g₀) ∘ permPiCLM σ) x‖ := norm_sum_le _ _
        _ < ∑ _σ : Equiv.Perm (Fin n), ε :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hterm_lt σ
        _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ε := by simp
    calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ‖∑ σ : Equiv.Perm (Fin n), iteratedFDeriv ℝ k ((rawSeq m - g₀) ∘ permPiCLM σ) x‖
        < (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ε) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
      _ = ε := inv_mul_cancel_left₀ hcard_pos.ne' ε
  have hlifted_diff : ContDiff ℝ p (liftedSpectral g₀) := by
    refine contDiff_of_uniform_cauchy_iteratedFDeriv p
      (F := fun m ↦ liftedSpectral (gSym m))
      (fun m ↦ (contDiff_top_liftedSpectral (hgSym_perm m) (hgSym_smooth m)).of_le (by simp))
      (fun Z ↦ ?_)
      (fun k hk ε hε ↦ ?_)
    · have h0 := (hgSym_tend 0 (Nat.zero_le p)).tendsto_at
        (selfAdjointEigenvalues (symPartCLM n Z))
      rw [Metric.tendsto_atTop] at h0 ⊢
      intro δ hδ; obtain ⟨N, hN⟩ := h0 δ hδ
      refine ⟨N, fun m hm ↦ ?_⟩
      have hd := hN m hm
      rwa [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
        Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map,
        ← dist_eq_norm] at hd
    · obtain ⟨C, hC0, hC⟩ := exists_liftedSpectral_iteratedFDeriv_bound n k
      let η : ℝ := ε / (2 * (C + 1))
      have hη : 0 < η := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp (hgSym_tend k hk) (η / 2) (half_pos hη))
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ Z ↦ ?_⟩
      have hiter_sub : iteratedFDeriv ℝ k (liftedSpectral (gSym m₁)) Z -
          iteratedFDeriv ℝ k (liftedSpectral (gSym m₂)) Z =
          iteratedFDeriv ℝ k (liftedSpectral (gSym m₁ - gSym m₂)) Z :=
        (iteratedFDeriv_sub_apply
          ((contDiff_top_liftedSpectral (hgSym_perm m₁) (hgSym_smooth m₁)).contDiffAt.of_le
            (by simp))
          ((contDiff_top_liftedSpectral (hgSym_perm m₂) (hgSym_smooth m₂)).contDiffAt.of_le
            (by simp))).symm
      have hdiff_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
          (gSym m₁ - gSym m₂) (x ∘ σ) = (gSym m₁ - gSym m₂) x := by
        simp [hgSym_perm m₁ σ x, hgSym_perm m₂ σ x]
      have hdiff_bound (y : Fin n → ℝ) :
          ‖iteratedFDeriv ℝ k (gSym m₁ - gSym m₂) y‖ ≤ η := by
        rw [iteratedFDeriv_sub_apply ((hgSym_smooth m₁).contDiffAt.of_le (by simp))
          ((hgSym_smooth m₂).contDiffAt.of_le (by simp)), ← dist_eq_norm]
        linarith [dist_triangle_left (iteratedFDeriv ℝ k (gSym m₁) y)
          (iteratedFDeriv ℝ k (gSym m₂) y) (iteratedFDeriv ℝ k g₀ y),
          hN m₁ hm₁ y, hN m₂ hm₂ y]
      rw [hiter_sub]
      calc ‖iteratedFDeriv ℝ k (liftedSpectral (gSym m₁ - gSym m₂)) Z‖
          ≤ C * η := hC (gSym m₁ - gSym m₂) hdiff_perm
              ((hgSym_smooth m₁).sub (hgSym_smooth m₂)) hη.le hdiff_bound Z
        _ ≤ (C + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
        _ = ε / 2 := by dsimp [η]; field_simp
        _ < ε := half_lt_self hε
  have hcomp_eq : g₀ ∘ selfAdjointEigenvalues (n := n) =
      liftedSpectral g₀ ∘ toFlatCLM n := by
    ext A; simp only [Function.comp_apply, liftedSpectral, symPartCLM_toFlatCLM]
  rw [hcomp_eq]
  exact hlifted_diff.comp (toFlatCLM n).contDiff

end PaperLib.Matrix
