/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Viscosity.Semijet

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Ordered Eigenvalue Operators, Rank-One Spectra, Radial $C^2$ Calculus, and Truncated Laplacians

Spectral and radial-calculus toolkit for degenerate elliptic viscosity PDEs.

## References

* Isabeau Birindelli, Giulio Galise, Hitoshi Ishii, *Balance between degenerate elliptic
  operators and coercive Hamiltonians*, arXiv:2608.02198 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open ContinuousLinearMap (adjoint)
open Filter InnerProductSpace Metric Set TauCeti TauCeti.PDE Topology
open scoped Gradient Matrix
namespace Viscosity

/-! ### Section 1: Self-Adjoint Part and Nondecreasing Eigenvalues -/
section SymmPart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isSymmetric_selfAdjointPart (X : E →L[ℝ] E) :
    ((selfAdjointPart ℝ X : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (selfAdjointPart ℝ X).prop

@[simp, grind =] theorem inner_selfAdjointPart_self (X : E →L[ℝ] E) (v : E) :
    ⟪(selfAdjointPart ℝ X : E →L[ℝ] E) v, v⟫_ℝ = ⟪X v, v⟫_ℝ := by
  simp only [selfAdjointPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, invOf_eq_inv,
    smul_apply, add_apply, real_inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm v (X v)]
  ring

theorem norm_selfAdjointPart_le (X : E →L[ℝ] E) :
    ‖(selfAdjointPart ℝ X : E →L[ℝ] E)‖ ≤ ‖X‖ := by
  rw [selfAdjointPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, invOf_eq_inv, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  linarith [norm_add_le X (adjoint X), adjoint.norm_map X]
end SymmPart

section OrderedEig
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {N : ℕ} (hn : Module.finrank ℝ E = N)

/-- The `i`-th eigenvalue of `(selfAdjointPart ℝ X : E →L[ℝ] E)` in nondecreasing order. -/
def orderedEig (i : Fin N) (X : E →L[ℝ] E) : ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (selfAdjointPart ℝ X).prop).eigenvalues hn i.rev

theorem orderedEig_def (i : Fin N) (X : E →L[ℝ] E) :
    orderedEig hn i X =
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (selfAdjointPart ℝ X).prop).eigenvalues hn i.rev := by
  rw [orderedEig]

theorem orderedEig_eq_of_isSymmetric (i : Fin N) {X : E →L[ℝ] E} (hX : X.IsSymmetric) :
    orderedEig hn i X = hX.eigenvalues hn i.rev :=
  congrFun (LinearMap.IsSymmetric.eigenvalues_congr
    (congrArg ContinuousLinearMap.toLinearMap
      (IsSelfAdjoint.coe_selfAdjointPart_apply ℝ
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hX))) _ hX hn) i.rev

@[simp, grind =] theorem orderedEig_selfAdjointPart (i : Fin N) (X : E →L[ℝ] E) :
    orderedEig hn i (selfAdjointPart ℝ X : E →L[ℝ] E) = orderedEig hn i X :=
  orderedEig_eq_of_isSymmetric hn i (isSymmetric_selfAdjointPart X)

theorem orderedEig_eq_of_eigenbasis {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (w : OrthonormalBasis (Fin N) ℝ E) {μ : Fin N → ℝ} (hμ : Monotone μ)
    (hw : ∀ j : Fin N, X (w j) = μ j • w j) (i : Fin N) : orderedEig hn i X = μ i := by
  rw [orderedEig_eq_of_isSymmetric hn i hX]
  simpa only [Fin.rev_rev] using congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hX hn
    (w.reindex Fin.revPerm).toBasis (μ := fun j ↦ μ j.rev)
    (fun _ _ h ↦ hμ (Fin.rev_le_rev.mpr h))
    (fun j ↦ by
      simpa only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply, Fin.revPerm_symm,
        Fin.revPerm_apply, ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id_eq] using
        hw j.rev)) i.rev

private lemma apply_selfAdjointPart_eigenvectorBasis (X : E →L[ℝ] E) (j : Fin N) :
    (selfAdjointPart ℝ X : E →L[ℝ] E) ((isSymmetric_selfAdjointPart X).eigenvectorBasis hn j) =
      (isSymmetric_selfAdjointPart X).eigenvalues hn j •
        (isSymmetric_selfAdjointPart X).eigenvectorBasis hn j := by
  simpa only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id_eq] using
    (isSymmetric_selfAdjointPart X).apply_eigenvectorBasis hn j

theorem orderedEig_monotone_index {i j : Fin N} (hij : i ≤ j) (X : E →L[ℝ] E) :
    orderedEig hn i X ≤ orderedEig hn j X :=
  (isSymmetric_selfAdjointPart X).eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)

theorem orderedEig_mono_of_isSymmetric (i : Fin N) {X Y : E →L[ℝ] E} (hX : X.IsSymmetric)
    (hY : Y.IsSymmetric) (h : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    orderedEig hn i X ≤ orderedEig hn i Y := by
  rw [orderedEig_eq_of_isSymmetric hn i hX, orderedEig_eq_of_isSymmetric hn i hY]
  exact LinearMap.IsSymmetric.eigenvalue_mono hX hY hn (fun v ↦ by simpa using h v) i.rev

theorem orderedEig_mono (i : Fin N) {X Y : E →L[ℝ] E} (h : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    orderedEig hn i X ≤ orderedEig hn i Y := by
  rw [← orderedEig_selfAdjointPart hn i X, ← orderedEig_selfAdjointPart hn i Y]
  exact orderedEig_mono_of_isSymmetric hn i
    (isSymmetric_selfAdjointPart X) (isSymmetric_selfAdjointPart Y)
    (fun v ↦ by rw [inner_selfAdjointPart_self, inner_selfAdjointPart_self]; exact h v)

theorem orderedEig_smul_nonneg (i : Fin N) {t : ℝ} (ht : 0 ≤ t) (X : E →L[ℝ] E) :
    orderedEig hn i (t • X) = t * orderedEig hn i X := by
  rw [← orderedEig_selfAdjointPart hn i (t • X)]
  exact orderedEig_eq_of_eigenbasis hn (isSymmetric_selfAdjointPart (t • X))
    (((isSymmetric_selfAdjointPart X).eigenvectorBasis hn).reindex Fin.revPerm)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left (orderedEig_monotone_index hn h X) ht)
    (fun j ↦ by
      simp [-selfAdjointPart_apply_coe, apply_selfAdjointPart_eigenvectorBasis, orderedEig_def,
        mul_smul]) i

theorem orderedEig_neg (i : Fin N) (X : E →L[ℝ] E) :
    orderedEig hn i (-X) = -orderedEig hn i.rev X := by
  rw [← orderedEig_selfAdjointPart hn i (-X)]
  simpa only [orderedEig_def, isSymmetric_selfAdjointPart, Fin.rev_rev] using
    orderedEig_eq_of_eigenbasis hn
      (isSymmetric_selfAdjointPart (-X)) ((isSymmetric_selfAdjointPart X).eigenvectorBasis hn)
      (fun _ _ h ↦ neg_le_neg ((isSymmetric_selfAdjointPart X).eigenvalues_antitone hn h))
      (fun j ↦ by simp [-selfAdjointPart_apply_coe, apply_selfAdjointPart_eigenvectorBasis]) i

theorem abs_orderedEig_sub_le_norm (i : Fin N) (X Y : E →L[ℝ] E) :
    |orderedEig hn i X - orderedEig hn i Y| ≤ ‖X - Y‖ := by
  have h := LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm
    (isSymmetric_selfAdjointPart X) (isSymmetric_selfAdjointPart Y) hn i.rev
  rw [show (selfAdjointPart ℝ X : E →L[ℝ] E) - (selfAdjointPart ℝ Y : E →L[ℝ] E) =
      (selfAdjointPart ℝ (X - Y) : E →L[ℝ] E) by rw [map_sub]; rfl] at h
  exact h.trans (norm_selfAdjointPart_le (X - Y))

theorem continuous_orderedEig (i : Fin N) : Continuous (orderedEig hn i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun X Y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_orderedEig_sub_le_norm hn i X Y).continuous

@[simp, grind =] theorem orderedEig_smul_id (i : Fin N) (c : ℝ) :
    orderedEig hn i (c • ContinuousLinearMap.id ℝ E) = c := by
  have hsym : ((c • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    fun v w ↦ by simp [real_inner_smul_left, real_inner_smul_right]
  exact orderedEig_eq_of_eigenbasis hn hsym
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hn)) monotone_const (fun _ ↦ by simp) i

@[simp, grind =] theorem orderedEig_zero (i : Fin N) : orderedEig hn i (0 : E →L[ℝ] E) = 0 := by
  simpa using orderedEig_smul_id hn i 0

@[simp, grind =] theorem orderedEig_id (i : Fin N) :
    orderedEig hn i (ContinuousLinearMap.id ℝ E) = 1 := by simpa using orderedEig_smul_id hn i 1

theorem orderedEig_add_smul_id (i : Fin N) (X : E →L[ℝ] E) (c : ℝ) :
    orderedEig hn i (X + c • ContinuousLinearMap.id ℝ E) = orderedEig hn i X + c := by
  have hid : (selfAdjointPart ℝ (ContinuousLinearMap.id ℝ E) : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E :=
    IsSelfAdjoint.coe_selfAdjointPart_apply ℝ
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl)
  rw [← orderedEig_selfAdjointPart hn i]
  exact orderedEig_eq_of_eigenbasis hn (isSymmetric_selfAdjointPart _)
    (((isSymmetric_selfAdjointPart X).eigenvectorBasis hn).reindex Fin.revPerm)
    (fun _ _ h ↦ add_le_add_left (orderedEig_monotone_index hn h X) c)
    (fun j ↦ by
      simp [-selfAdjointPart_apply_coe, hid, apply_selfAdjointPart_eigenvectorBasis, add_smul,
        orderedEig_def]) i

/-- Orthogonal invariance of `orderedEig` under conjugation by a linear isometry equivalence. -/
theorem orderedEig_conj_linearIsometryEquiv (i : Fin N) (U : E ≃ₗᵢ[ℝ] E) (X : E →L[ℝ] E) :
    orderedEig hn i (U.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap) = orderedEig hn i X := by
  let u := U.toLinearIsometry.toContinuousLinearMap
  let u' := U.symm.toLinearIsometry.toContinuousLinearMap
  set S := u ∘L (selfAdjointPart ℝ X : E →L[ℝ] E) ∘L u'
  have hq : ∀ v, ⟪(u ∘L X ∘L u') v, v⟫_ℝ = ⟪S v, v⟫_ℝ := fun v ↦ by
    simp [-selfAdjointPart_apply_coe, S, u, u', U.inner_map_eq_flip]
  rw [le_antisymm (orderedEig_mono hn i fun v ↦ (hq v).le) (orderedEig_mono hn i fun v ↦ (hq v).ge)]
  have hS : S.IsSymmetric := fun v w ↦ by
    have hs : ⟪(selfAdjointPart ℝ X : E →L[ℝ] E) (U.symm v), U.symm w⟫_ℝ =
        ⟪U.symm v, (selfAdjointPart ℝ X : E →L[ℝ] E) (U.symm w)⟫_ℝ :=
      isSymmetric_selfAdjointPart X _ _
    simp only [S, u, u', ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [U.inner_map_eq_flip, hs, ← U.inner_map_map, U.apply_symm_apply]
  exact orderedEig_eq_of_eigenbasis hn hS
    ((((isSymmetric_selfAdjointPart X).eigenvectorBasis hn).map U).reindex Fin.revPerm)
    (fun _ _ h ↦ orderedEig_monotone_index hn h X)
    (fun j ↦ by
      simp [-selfAdjointPart_apply_coe, S, u, u', apply_selfAdjointPart_eigenvectorBasis,
        orderedEig_def]) i

private lemma fin_last_rev (hN : 0 < N) :
    (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).rev = ⟨0, hN⟩ := by ext; simp [Fin.val_rev]; omega

theorem orderedEig_last_ge_rayleigh (hN : 0 < N) (X : E →L[ℝ] E) {v : E} (hv : ‖v‖ = 1) :
    ⟪X v, v⟫_ℝ ≤ orderedEig hn ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ X := by
  rw [← inner_selfAdjointPart_self X v, orderedEig_def, fin_last_rev hN]
  simpa [hv] using (isSymmetric_selfAdjointPart X).re_inner_apply_self_le_of_mem_spanIndices hn
    (s := Set.univ) (c := (isSymmetric_selfAdjointPart X).eigenvalues hn ⟨0, hN⟩)
    (fun _ _ ↦ (isSymmetric_selfAdjointPart X).eigenvalues_antitone hn
      (Fin.le_def.mpr (Nat.zero_le _)))
    (by simp) (x := v)

theorem orderedEig_zero_le_rayleigh (hN : 0 < N) (X : E →L[ℝ] E) {v : E} (hv : ‖v‖ = 1) :
    orderedEig hn ⟨0, hN⟩ X ≤ ⟪X v, v⟫_ℝ := by
  have h := orderedEig_last_ge_rayleigh hn hN (-X) hv
  rw [orderedEig_neg, fin_last_rev hN, neg_apply, inner_neg_left] at h; linarith

theorem orderedEig_last_le_of_rayleigh (hN : 0 < N) (X : E →L[ℝ] E) {c : ℝ}
    (hc : ∀ v : E, ‖v‖ = 1 → ⟪X v, v⟫_ℝ ≤ c) :
    orderedEig hn ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ X ≤ c := by
  set v := (isSymmetric_selfAdjointPart X).eigenvectorBasis hn ⟨0, hN⟩
  have hv : ‖v‖ = 1 := ((isSymmetric_selfAdjointPart X).eigenvectorBasis hn).orthonormal.1 ⟨0, hN⟩
  have hval : ⟪X v, v⟫_ℝ = orderedEig hn ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ X := by
    rw [← inner_selfAdjointPart_self X v, orderedEig_def, fin_last_rev hN,
      apply_selfAdjointPart_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  rw [← hval]; exact hc v hv

theorem orderedEig_zero_ge_of_rayleigh (hN : 0 < N) (X : E →L[ℝ] E) {c : ℝ}
    (hc : ∀ v : E, ‖v‖ = 1 → c ≤ ⟪X v, v⟫_ℝ) : c ≤ orderedEig hn ⟨0, hN⟩ X := by
  have h := orderedEig_last_le_of_rayleigh hn hN (-X) (c := -c) fun v hv ↦ by
    rw [neg_apply, inner_neg_left]; linarith [hc v hv]
  rw [orderedEig_neg, fin_last_rev hN] at h; linarith

theorem isDegenerateElliptic_neg_orderedEig (i : Fin N) :
    IsDegenerateElliptic (fun (_ : E) (_ : ℝ) (_ : E) (X : E →L[ℝ] E) ↦ -orderedEig hn i X) :=
  isDegenerateElliptic_iff.mpr fun _ _ _ _ _ hX hY hle ↦
    neg_le_neg (orderedEig_mono_of_isSymmetric hn i hX hY hle)

theorem orderedEig_toEuclideanCLM {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (i : Fin N) :
    orderedEig finrank_euclideanSpace_fin i A.toEuclideanLin.toContinuousLinearMap =
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm i) := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [orderedEig_eq_of_isSymmetric finrank_euclideanSpace_fin i hsym,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀,
    show (Fin.cast (Fintype.card_fin N).symm i).rev =
      Fin.cast (Fintype.card_fin N).symm i.rev by ext; simp [Fin.val_rev]]
  exact LinearMap.IsSymmetric.eigenvalues_cast hsym finrank_euclideanSpace_fin
    finrank_euclideanSpace (Fintype.card_fin N).symm i.rev

/-! ### Section 2: Rank-One and Block-Diagonal Operator Spectra -/

/-- Closed-form nondecreasing spectrum of `a • id + (b - a) • symmRankOne e` for `‖e‖ = 1`. -/
theorem orderedEig_rankOne {e : E} (he : ‖e‖ = 1) (a b : ℝ) (i : Fin N) :
    orderedEig hn i (a • ContinuousLinearMap.id ℝ E + (b - a) • symmRankOne e) =
      if b ≤ a then (if i.val = 0 then b else a) else (if i.val + 1 = N then b else a) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ zero_ne_one <| by
    have : Subsingleton E := Module.finrank_zero_iff.mp (hn.trans h0)
    rwa [Subsingleton.elim e 0, norm_zero] at he
  set X := a • ContinuousLinearMap.id ℝ E + (b - a) • symmRankOne e
  have hX : X.IsSymmetric := fun v w ↦ by
    simpa [X, ContinuousLinearMap.coe_coe, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] using congrArg (a * ⟪v, w⟫_ℝ + (b - a) * ·)
        (isSymmetric_symmRankOne e v w)
  set idx : Fin N := if b ≤ a then ⟨0, hN⟩ else ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set μ : Fin N → ℝ := fun j ↦ if j = idx then b else a
  have hμ : Monotone μ := fun j k hjk ↦ by
    have := Fin.le_def.mp hjk; have := k.isLt; by_cases hba : b ≤ a
    · simp only [μ, idx, hba, ite_true, Fin.ext_iff]; split_ifs <;> first | rfl | exact hba | omega
    · simp only [μ, idx, hba, ite_false, Fin.ext_iff]
      split_ifs <;> first | rfl | exact le_of_not_ge hba | omega
  have horth : Orthonormal ℝ (({idx} : Set (Fin N)).domRestrict (fun _ : Fin N ↦ e)) :=
    ⟨fun _ ↦ he, fun j k h ↦ (h (Subtype.ext ((Set.mem_singleton_iff.mp j.property).trans
      (Set.mem_singleton_iff.mp k.property).symm))).elim⟩
  obtain ⟨w, hw_idx⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [hn, Fintype.card_fin])
  have hwe : w idx = e := hw_idx idx (Set.mem_singleton idx)
  rw [orderedEig_eq_of_eigenbasis hn hX w hμ (fun j ↦ by
    by_cases hj : j = idx
    · subst hj; simp [X, μ, hwe, he, ← add_smul]
    · simp [X, μ, hj, show ⟪e, w j⟫_ℝ = 0 by rw [← hwe]; exact w.orthonormal.2 (Ne.symm hj)]) i]
  by_cases hba : b ≤ a
  · simp [μ, idx, hba, Fin.ext_iff]
  · have := i.isLt
    simp only [μ, idx, hba, ite_false, Fin.ext_iff, show (i.val = N - 1) ↔ (i.val + 1 = N) by omega]

theorem orderedEig_rankOne_eq_min (hN : 2 ≤ N) {e : E} (he : ‖e‖ = 1) (a b : ℝ) :
    orderedEig hn ⟨0, by omega⟩ (a • ContinuousLinearMap.id ℝ E + (b - a) • symmRankOne e) =
      min a b := by
  rw [orderedEig_rankOne hn he a b]; by_cases hba : b ≤ a
  · simp [hba]
  · simp [hba, show (0 : ℕ) + 1 ≠ N by omega, min_eq_left (le_of_not_ge hba)]

theorem orderedEig_rankOne_eq_max (hN : 2 ≤ N) {e : E} (he : ‖e‖ = 1) (a b : ℝ) :
    orderedEig hn ⟨N - 1, by omega⟩ (a • ContinuousLinearMap.id ℝ E + (b - a) • symmRankOne e) =
      max a b := by
  rw [orderedEig_rankOne hn he a b]; by_cases hba : b ≤ a
  · simp [hba, show N - 1 ≠ 0 by omega]
  · simp [hba, show N - 1 + 1 = N by omega, max_eq_right (le_of_not_ge hba)]

theorem orderedEig_rankOne_eq_of_lt_of_lt {e : E} (he : ‖e‖ = 1) (a b : ℝ) {i : Fin N}
    (hi0 : 0 < i.val) (hiN : i.val + 1 < N) :
    orderedEig hn i (a • ContinuousLinearMap.id ℝ E + (b - a) • symmRankOne e) = a := by
  rw [orderedEig_rankOne hn he a b]; split_ifs <;> first | rfl | omega

theorem orderedEig_rankOne_le_of_lt {e : E} (he : ‖e‖ = 1) (a b : ℝ) {i : Fin N}
    (hiN : i.val + 1 < N) :
    orderedEig hn i (a • ContinuousLinearMap.id ℝ E + (b - a) • symmRankOne e) ≤ a := by
  rw [orderedEig_rankOne hn he a b]; split_ifs with hba <;> first | exact hba | exact le_rfl | omega

theorem orderedEig_rankOne_oneDim (hn1 : Module.finrank ℝ E = 1) {e : E} (he : ‖e‖ = 1)
    (a b : ℝ) (i : Fin 1) :
    orderedEig hn1 i (a • ContinuousLinearMap.id ℝ E + (b - a) • symmRankOne e) = b := by
  rw [orderedEig_rankOne hn1 he a b]; have := congrArg Fin.val (Fin.eq_zero i)
  split_ifs <;> first | rfl | omega

/-- Block-diagonal top-eigenvalue criterion for symmetric operators. -/
theorem orderedEig_last_eq_of_eigenvector_ge_orth (hN : 0 < N) {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    {e : E} (he : ‖e‖ = 1) {b M : ℝ} (hXe : X e = b • e)
    (horth : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ⟪X v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) (hMb : M ≤ b) :
    orderedEig hn ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ X = b := by
  refine le_antisymm (orderedEig_last_le_of_rayleigh hn hN X fun u hu ↦ ?_) ?_
  · set t := ⟪u, e⟫_ℝ; set v := u - t • e
    have hve : ⟪v, e⟫_ℝ = 0 := by simp [v, t, inner_sub_left, real_inner_smul_left, he]
    have hev : ⟪e, v⟫_ℝ = 0 := (real_inner_comm v e).trans hve
    have hnorm : t ^ 2 + ‖v‖ ^ 2 = 1 := by
      have h1 : ‖t • e + v‖ ^ 2 = 1 := by simp [v, hu]
      rw [norm_add_sq_real, real_inner_smul_left, hev, norm_smul, Real.norm_eq_abs, he, mul_one,
        sq_abs] at h1; linarith
    have hexpand : ⟪X u, u⟫_ℝ = b * t ^ 2 + ⟪X v, v⟫_ℝ := by
      have hXve : ⟪X v, e⟫_ℝ = 0 := by
        rw [show ⟪X v, e⟫_ℝ = ⟪v, X e⟫_ℝ from hX v e, hXe, real_inner_smul_right, hve, mul_zero]
      conv_lhs => rw [show u = t • e + v by simp [v]]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hXve, hXe, hev, real_inner_self_eq_norm_sq, he, mul_zero]; ring
    have hvle := (horth v hve).trans (mul_le_mul_of_nonneg_right hMb (sq_nonneg _))
    rw [hexpand]; linarith [show b * t ^ 2 + b * ‖v‖ ^ 2 = b by rw [← mul_add, hnorm, mul_one]]
  · have hray := orderedEig_last_ge_rayleigh hn hN X he
    rw [hXe, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at hray; linarith

/-! ### Section 3: Truncated Laplacians -/
/-- Lower `k`-truncated Laplacian $\mathcal{P}_k^-(X) = \sum_{i < k} \lambda_i(X)$. -/
def truncLaplaceMinus (k : ℕ) (X : E →L[ℝ] E) : ℝ := ∑ i : Fin N with i.val < k, orderedEig hn i X

/-- Upper `k`-truncated Laplacian $\mathcal{P}_k^+(X) = \sum_{i \ge N - k} \lambda_i(X)$. -/
def truncLaplacePlus (k : ℕ) (X : E →L[ℝ] E) : ℝ :=
    ∑ i : Fin N with N - k ≤ i.val, orderedEig hn i X

theorem truncLaplaceMinus_def (k : ℕ) (X : E →L[ℝ] E) :
    truncLaplaceMinus hn k X = ∑ i : Fin N with i.val < k, orderedEig hn i X := by
  rw [truncLaplaceMinus]

theorem truncLaplacePlus_def (k : ℕ) (X : E →L[ℝ] E) :
    truncLaplacePlus hn k X = ∑ i : Fin N with N - k ≤ i.val, orderedEig hn i X := by
  rw [truncLaplacePlus]

@[simp, grind =] theorem truncLaplaceMinus_zero (X : E →L[ℝ] E) : truncLaplaceMinus hn 0 X = 0 := by
  simp [truncLaplaceMinus_def]

@[simp, grind =] theorem truncLaplacePlus_zero (X : E →L[ℝ] E) : truncLaplacePlus hn 0 X = 0 := by
  rw [truncLaplacePlus_def]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero] at hi; omega

theorem truncLaplaceMinus_mono (k : ℕ) {X Y : E →L[ℝ] E} (h : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    truncLaplaceMinus hn k X ≤ truncLaplaceMinus hn k Y :=
  Finset.sum_le_sum fun i _ ↦ orderedEig_mono hn i h

theorem truncLaplacePlus_mono (k : ℕ) {X Y : E →L[ℝ] E} (h : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    truncLaplacePlus hn k X ≤ truncLaplacePlus hn k Y :=
  Finset.sum_le_sum fun i _ ↦ orderedEig_mono hn i h

theorem truncLaplaceMinus_smul_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (X : E →L[ℝ] E) :
    truncLaplaceMinus hn k (t • X) = t * truncLaplaceMinus hn k X := by
  simp only [truncLaplaceMinus_def, orderedEig_smul_nonneg hn _ ht, Finset.mul_sum]

theorem truncLaplacePlus_smul_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (X : E →L[ℝ] E) :
    truncLaplacePlus hn k (t • X) = t * truncLaplacePlus hn k X := by
  simp only [truncLaplacePlus_def, orderedEig_smul_nonneg hn _ ht, Finset.mul_sum]

theorem truncLaplaceMinus_neg (k : ℕ) (X : E →L[ℝ] E) :
    truncLaplaceMinus hn k (-X) = -truncLaplacePlus hn k X := by
  rw [truncLaplaceMinus_def, truncLaplacePlus_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩) (fun i _ ↦ orderedEig_neg hn i X)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢; omega

theorem truncLaplacePlus_neg (k : ℕ) (X : E →L[ℝ] E) :
    truncLaplacePlus hn k (-X) = -truncLaplaceMinus hn k X := by
  have h := truncLaplaceMinus_neg hn k (-X); rw [neg_neg] at h; linarith

theorem truncLaplaceMinus_le_truncLaplacePlus (k : ℕ) (X : E →L[ℝ] E) :
    truncLaplaceMinus hn k X ≤ truncLaplacePlus hn k X := by
  rw [truncLaplaceMinus_def, truncLaplacePlus_def]; by_cases hk : k ≤ N
  · have hbi : ∀ (d : ℕ) (hd : d ≤ N - k),
        (∑ j : Fin N with d ≤ j.val ∧ j.val < d + k, orderedEig hn j X) =
          ∑ i : Fin k, orderedEig hn ⟨i.val + d, by have := i.isLt; omega⟩ X := fun d hd ↦
      (Finset.sum_bij (fun (i : Fin k) _ ↦ (⟨i.val + d, by have := i.isLt; omega⟩ : Fin N))
        (fun i _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := i.isLt
          omega)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj ↦ ⟨⟨j.val - d, by simp at hj; omega⟩, Finset.mem_univ _,
          Fin.ext (by simp at hj; dsimp; omega)⟩) (fun _ _ ↦ rfl)).symm
    rw [show (Finset.univ.filter fun i : Fin N ↦ i.val < k) =
        Finset.univ.filter fun i : Fin N ↦ 0 ≤ i.val ∧ i.val < 0 + k by ext; simp,
      hbi 0 (Nat.zero_le _), show (Finset.univ.filter fun j : Fin N ↦ N - k ≤ j.val) =
        Finset.univ.filter fun j : Fin N ↦ N - k ≤ j.val ∧ j.val < (N - k) + k by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, hbi (N - k) le_rfl]
    exact Finset.sum_le_sum fun _ _ ↦ orderedEig_monotone_index hn (by simp [Fin.le_def]) X
  · exact le_of_eq (Finset.sum_congr (by ext; simp; omega) fun _ _ ↦ rfl)

theorem abs_truncLaplaceMinus_sub_le (k : ℕ) (X Y : E →L[ℝ] E) :
    |truncLaplaceMinus hn k X - truncLaplaceMinus hn k Y| ≤ (k : ℝ) * ‖X - Y‖ := by
  have hcard : (Finset.univ.filter fun i : Fin N ↦ i.val < k).card ≤ k :=
    (Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simpa using hi) (fun _ _ _ _ h ↦ Fin.ext h)).trans (Finset.card_range k).le
  rw [truncLaplaceMinus_def, truncLaplaceMinus_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    abs_orderedEig_sub_le_norm hn i X Y).trans ?_)
  simpa [nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (norm_nonneg (X - Y))

theorem abs_truncLaplacePlus_sub_le (k : ℕ) (X Y : E →L[ℝ] E) :
    |truncLaplacePlus hn k X - truncLaplacePlus hn k Y| ≤ (k : ℝ) * ‖X - Y‖ := by
  have h := abs_truncLaplaceMinus_sub_le hn k (-X) (-Y)
  rw [truncLaplaceMinus_neg, truncLaplaceMinus_neg, neg_sub_neg, abs_sub_comm,
    show (-X) - (-Y) = -(X - Y) by abel, norm_neg] at h; exact h

theorem continuous_truncLaplaceMinus (k : ℕ) : Continuous (truncLaplaceMinus hn k) :=
  (LipschitzWith.of_dist_le_mul (K := k) fun X Y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_truncLaplaceMinus_sub_le hn k X Y).continuous

theorem continuous_truncLaplacePlus (k : ℕ) : Continuous (truncLaplacePlus hn k) :=
  (LipschitzWith.of_dist_le_mul (K := k) fun X Y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_truncLaplacePlus_sub_le hn k X Y).continuous

theorem isDegenerateElliptic_neg_truncLaplaceMinus (k : ℕ) :
    IsDegenerateElliptic
      (fun (_ : E) (_ : ℝ) (_ : E) (X : E →L[ℝ] E) ↦ -truncLaplaceMinus hn k X) :=
  isDegenerateElliptic_iff.mpr fun _ _ _ _ _ _ _ hle ↦ neg_le_neg (truncLaplaceMinus_mono hn k hle)

theorem isDegenerateElliptic_neg_truncLaplacePlus (k : ℕ) :
    IsDegenerateElliptic
      (fun (_ : E) (_ : ℝ) (_ : E) (X : E →L[ℝ] E) ↦ -truncLaplacePlus hn k X) :=
  isDegenerateElliptic_iff.mpr fun _ _ _ _ _ _ _ hle ↦ neg_le_neg (truncLaplacePlus_mono hn k hle)
end OrderedEig

/-! ### Section 4: Radial $C^2$ Calculus -/

section RadialRegularity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away from `y₀`, `z ↦ U ‖z - y₀‖` inherits `ContDiffAt` regularity of any order `n`. -/
theorem contDiffAt_radial {n : WithTop ℕ∞} {U : ℝ → ℝ} {x y₀ : E} (hx : x ≠ y₀)
    (hU : ContDiffAt ℝ n U ‖x - y₀‖) : ContDiffAt ℝ n (fun z ↦ U ‖z - y₀‖) x :=
  hU.comp x ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx))

private lemma differentiableAt_deriv_of_contDiffAt {U : ℝ → ℝ} {r : ℝ} (hU : ContDiffAt ℝ 2 U r) :
    DifferentiableAt ℝ (deriv U) r := by
  rw [show deriv U = fun s ↦ fderiv ℝ U s 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))

private lemma hasFDerivAt_norm_sub_of_ne {x y₀ : E} (hx : x ≠ y₀) :
    HasFDerivAt (fun z : E ↦ ‖z - y₀‖) (‖x - y₀‖⁻¹ • innerSL ℝ (x - y₀)) x := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hx)).comp x ((hasFDerivAt_id x).sub_const y₀)

private lemma hasFDerivAt_radialGradient_of_ne {U : ℝ → ℝ} {x y₀ : E} (hx : x ≠ y₀)
    (hU : ContDiffAt ℝ 2 U ‖x - y₀‖) :
    HasFDerivAt (fun z : E ↦ (deriv U ‖z - y₀‖ / ‖z - y₀‖) • (z - y₀))
      ((deriv U ‖x - y₀‖ / ‖x - y₀‖) • ContinuousLinearMap.id ℝ E +
        (deriv (deriv U) ‖x - y₀‖ - deriv U ‖x - y₀‖ / ‖x - y₀‖) •
          symmRankOne (‖x - y₀‖⁻¹ • (x - y₀))) x := by
  set r : ℝ := ‖x - y₀‖; have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hg : HasDerivAt (fun s : ℝ ↦ deriv U s / s)
      ((deriv (deriv U) r * r - deriv U r * 1) / r ^ 2) r :=
    (differentiableAt_deriv_of_contDiffAt hU).hasDerivAt.div (hasDerivAt_id r) hr
  have hcomp : HasFDerivAt (fun z : E ↦ deriv U ‖z - y₀‖ / ‖z - y₀‖)
      (((deriv (deriv U) r * r - deriv U r * 1) / r ^ 2) • (r⁻¹ • innerSL ℝ (x - y₀))) x := by
    simpa only [Function.comp_def] using hg.comp_hasFDerivAt x (hasFDerivAt_norm_sub_of_ne hx)
  refine (hcomp.smul ((hasFDerivAt_id x).sub_const y₀)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, symmRankOne_apply, real_inner_smul_left,
    smul_smul, smul_eq_mul]
  congr 1; congr 1
  change (deriv (deriv U) r * r - deriv U r * 1) / r ^ 2 * r⁻¹ * ⟪x - y₀, v⟫_ℝ =
    (deriv (deriv U) r - deriv U r / r) * (r⁻¹ * ⟪x - y₀, v⟫_ℝ * r⁻¹); field_simp [hr]

private lemma tendsto_deriv_div_self {U : ℝ → ℝ} (hU : ContDiffAt ℝ 2 U 0) (hU0 : deriv U 0 = 0) :
    Tendsto (fun r : ℝ ↦ deriv U r / r) (𝓝[≠] 0) (𝓝 (deriv (deriv U) 0)) :=
  (hasDerivAt_iff_tendsto_slope.mp (differentiableAt_deriv_of_contDiffAt hU).hasDerivAt).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by simp [slope_def_field, hU0])

private lemma hasFDerivAt_even_radial_zero {U : ℝ → ℝ} {y₀ : E} (hU : ContDiffAt ℝ 2 U 0)
    (hU0 : deriv U 0 = 0) : HasFDerivAt (fun z : E ↦ U ‖z - y₀‖) (0 : E →L[ℝ] ℝ) y₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [add_sub_cancel_left, sub_self, norm_zero, zero_apply, sub_zero]
  have hU_o : (fun r : ℝ ↦ U r - U 0) =o[𝓝 0] (fun r : ℝ ↦ r) := by
    simpa [hU0] using hasFDerivAt_iff_isLittleO_nhds_zero.mp
      ((hU.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt)
  exact Asymptotics.isLittleO_norm_right.mp (hU_o.comp_tendsto
    (by simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : E))).tendsto))

private lemma hasFDerivAt_radialGradient_zero {U : ℝ → ℝ} {y₀ : E} (hU : ContDiffAt ℝ 2 U 0)
    (hU0 : deriv U 0 = 0) :
    HasFDerivAt (fun z : E ↦ (deriv U ‖z - y₀‖ / ‖z - y₀‖) • (z - y₀))
      ((deriv (deriv U) 0) • ContinuousLinearMap.id ℝ E) y₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [add_sub_cancel_left, sub_self, norm_zero, div_zero, zero_smul, sub_zero, smul_apply,
    ContinuousLinearMap.id_apply, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨η, hη, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_deriv_div_self hU hU0) c hc
  filter_upwards [ball_mem_nhds (0 : E) hη] with h hh
  by_cases hh0 : h = 0
  · simp [hh0]
  · have h1 := (hbd (norm_ne_zero_iff.mpr hh0) (by simpa [mem_ball, dist_eq_norm] using hh)).le
    rw [Real.dist_eq] at h1; rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

private lemma hasDerivAt_evenOdd {f : ℝ → ℝ} {R σ : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℝ f (Ico 0 R)) (hf0 : f 0 = σ * f 0)
    (hL : -(σ * derivWithin f (Ico 0 R) 0) = derivWithin f (Ico 0 R) 0) :
    ∀ t ∈ Ioo (-R) R, HasDerivAt (fun s ↦ if 0 ≤ s then f s else σ * f (-s))
      (if 0 ≤ t then derivWithin f (Ico 0 R) t else (-σ) * derivWithin f (Ico 0 R) (-t)) t := by
  set f' := derivWithin f (Ico 0 R); intro t ht; rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hm : -t ∈ Ioo 0 R := ⟨neg_pos.mpr hneg, by linarith [ht.1]⟩
    have hc := (((hf (-t) ⟨hm.1.le, hm.2⟩).hasDerivWithinAt.hasDerivAt
      (Ico_mem_nhds hm.1 hm.2)).comp t (hasDerivAt_neg t)).const_mul σ
    rw [show σ * (f' (-t) * -1) = (-σ) * f' (-t) by ring] at hc
    simpa [not_le.mpr hneg] using hc.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun _ h ↦ by simp [not_le.mpr h])
  · have h0' := (hf 0 ⟨le_rfl, hR⟩).hasDerivWithinAt.mono_of_mem_nhdsWithin
      (show Ico 0 R ∈ 𝓝[Ici (0 : ℝ)] 0 from
        mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR, fun _ h ↦ ⟨h.2, h.1⟩⟩)
    have hr : HasDerivWithinAt (fun s ↦ if 0 ≤ s then f s else σ * f (-s)) (f' 0) (Ici 0) 0 :=
      h0'.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin
        fun _ h ↦ by simp [Set.mem_Ici.mp h]) (by simp)
    have hl : HasDerivWithinAt (fun s ↦ if 0 ≤ s then f s else σ * f (-s)) (f' 0) (Iic 0) 0 := by
      have hc := ((by simpa using h0' : HasDerivWithinAt f (f' 0) (Ici 0) (-0)).comp 0
        (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun _ h ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp h)))).const_mul σ
      rw [show σ * (f' 0 * -1) = f' 0 by linarith] at hc
      refine hc.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ ?_)
        (by simpa using hf0)
      rcases eq_or_lt_of_le (Set.mem_Iic.mp h) with rfl | hlt
      · simpa using hf0
      · simp [not_le.mpr hlt]
    have hu := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu; simpa using hu
  · simpa [hpos.le] using ((hf t ⟨hpos.le, ht.2⟩).hasDerivWithinAt.hasDerivAt
      (Ico_mem_nhds hpos ht.2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun _ h ↦ by simp [h.le])

/-- Even $C^2$ extension of a profile `U` that is $C^2$ on `[0, R)` with `U'_+(0) = 0`. -/
theorem contDiffOn_comp_abs_of_contDiffOn_Ico {U : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hU : ContDiffOn ℝ 2 U (Ico 0 R)) (hU0 : derivWithin U (Ici 0) 0 = 0) :
    ContDiffOn ℝ 2 (fun t ↦ U |t|) (Ioo (-R) R) ∧ deriv (fun t ↦ U |t|) 0 = 0 ∧
      deriv (deriv (fun t ↦ U |t|)) 0 = derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 := by
  have hs := uniqueDiffOn_Ico (0 : ℝ) R; set U₁ := derivWithin U (Ico 0 R)
  set U₂ := derivWithin U₁ (Ico 0 R); have hU₁_cd := hU.derivWithin hs (m := 1) (by norm_num)
  have hU₂_cont := (hU₁_cd.derivWithin hs (m := 0) (by norm_num)).continuousOn
  have hset : ∀ {t : ℝ}, t < R → (Ico (0 : ℝ) R : Set ℝ) =ᶠ[𝓝 t] Ici 0 := fun ht ↦
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ h ↦
      ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', Set.mem_Iio.mp h⟩⟩
  have hU₁_eq : U₁ =ᶠ[𝓝[Ici (0 : ℝ)] 0] derivWithin U (Ici 0) :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)) fun _ ht ↦
      derivWithin_congr_set (hset ht)
  have hU₁_0 : U₁ 0 = 0 := (hU₁_eq.self_of_nhdsWithin le_rfl).trans hU0
  have hU₂_0 : U₂ 0 = derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 :=
    (derivWithin_congr_set (hset hR)).trans
      (hU₁_eq.derivWithin_eq (hU₁_eq.self_of_nhdsWithin le_rfl))
  have habs : ∀ (g : ℝ → ℝ) (t : ℝ), g |t| = if 0 ≤ t then g t else g (-t) := fun g t ↦
    if ht : 0 ≤ t then by simp [ht, abs_of_nonneg ht]
    else by simp [ht, abs_of_neg (lt_of_not_ge ht)]
  have hV_d := hasDerivAt_evenOdd (σ := 1) hR (hU.differentiableOn (by norm_num)) (by simp)
    (by simp [U₁, hU₁_0])
  have hV₁_d := hasDerivAt_evenOdd (σ := -1) hR (hU₁_cd.differentiableOn one_ne_zero)
    (by simp [U₁, hU₁_0]) (by simp)
  rw [show (fun s ↦ if 0 ≤ s then U s else 1 * U (-s)) = fun t ↦ U |t| from
    funext fun t ↦ by simp [habs U t]] at hV_d
  have hV_cd : ContDiffOn ℝ 2 (fun t ↦ U |t|) (Ioo (-R) R) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun t ht ↦ (hV_d t ht).differentiableAt.differentiableWithinAt, by simp,
      ContDiffOn.congr ?_ fun t ht ↦ by rw [derivWithin_of_isOpen isOpen_Ioo ht, (hV_d t ht).deriv]⟩
    rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun t ht ↦ (hV₁_d t ht).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr (hU₂_cont.comp continuous_abs.continuousOn
        fun t (ht : t ∈ Ioo (-R) R) ↦ ⟨abs_nonneg t, abs_lt.mpr ⟨ht.1, ht.2⟩⟩)).congr
        fun t ht ↦ by rw [derivWithin_of_isOpen isOpen_Ioo ht, (hV₁_d t ht).deriv]; simp [habs]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
  have hev : deriv (fun t ↦ U |t|) =ᶠ[𝓝 0] fun t ↦ if 0 ≤ t then U₁ t else (-1) * U₁ (-t) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun t ht ↦ (hV_d t ht).deriv
  exact ⟨hV_cd, (hV_d 0 h0_mem).deriv.trans (by simpa [U₁] using hU₁_0),
    by rw [hev.deriv_eq, (hV₁_d 0 h0_mem).deriv]; simpa [U₂] using hU₂_0⟩

theorem exists_even_contDiffOn_of_contDiffOn_Ico {U : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hU : ContDiffOn ℝ 2 U (Ico 0 R)) (hU0 : derivWithin U (Ici 0) 0 = 0) :
    ∃ V : ℝ → ℝ, ContDiffOn ℝ 2 V (Ioo (-R) R) ∧ (∀ t, V (-t) = V t) ∧ (∀ t ≥ 0, V t = U t) ∧
      deriv V 0 = 0 ∧ deriv (deriv V) 0 = derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 := by
  obtain ⟨hcd, hd1, hd2⟩ := contDiffOn_comp_abs_of_contDiffOn_Ico hR hU hU0
  exact ⟨fun t ↦ U |t|, hcd, fun _ ↦ by simp, fun _ ht ↦ by simp [abs_of_nonneg ht], hd1, hd2⟩
end RadialRegularity
section RadialCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient, gradient norm, and Hessian operator of `z ↦ U ‖z - y₀‖` away from `y₀`. -/
theorem hasGradientAt_radial {U : ℝ → ℝ} {U' : ℝ} {x y₀ : E} (hx : x ≠ y₀)
    (hU : HasDerivAt U U' ‖x - y₀‖) :
    HasGradientAt (fun z ↦ U ‖z - y₀‖) ((U' / ‖x - y₀‖) • (x - y₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hU.comp_hasFDerivAt x (hasFDerivAt_norm_sub_of_ne hx)).congr_fderiv ?_
  ext v; simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]; ring

theorem gradient_radial {U : ℝ → ℝ} {x y₀ : E} (hx : x ≠ y₀) (hU : DifferentiableAt ℝ U ‖x - y₀‖) :
    ∇ (fun z ↦ U ‖z - y₀‖) x = (deriv U ‖x - y₀‖ / ‖x - y₀‖) • (x - y₀) :=
  (hasGradientAt_radial hx hU.hasDerivAt).gradient

theorem norm_gradient_radial {U : ℝ → ℝ} {x y₀ : E} (hx : x ≠ y₀)
    (hU : DifferentiableAt ℝ U ‖x - y₀‖) : ‖∇ (fun z ↦ U ‖z - y₀‖) x‖ = |deriv U ‖x - y₀‖| := by
  rw [gradient_radial hx hU, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]

theorem hessianOperator_radial {U : ℝ → ℝ} {x y₀ : E} (hx : x ≠ y₀)
    (hU : ContDiffAt ℝ 2 U ‖x - y₀‖) :
    hessianOperator (fun z ↦ U ‖z - y₀‖) x =
      (deriv U ‖x - y₀‖ / ‖x - y₀‖) • ContinuousLinearMap.id ℝ E +
        (deriv (deriv U) ‖x - y₀‖ - deriv U ‖x - y₀‖ / ‖x - y₀‖) •
          symmRankOne (‖x - y₀‖⁻¹ • (x - y₀)) := by
  rw [← fderiv_gradient]
  have hev : ∇ (fun z ↦ U ‖z - y₀‖) =ᶠ[𝓝 x] fun z ↦ (deriv U ‖z - y₀‖ / ‖z - y₀‖) • (z - y₀) := by
    filter_upwards [(isOpen_ne (x := y₀)).mem_nhds hx,
      (continuous_id.sub continuous_const).norm.continuousAt.tendsto
        ((hU.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num))] with z hz hUz
    exact gradient_radial hz hUz
  exact ((hasFDerivAt_radialGradient_of_ne hx hU).congr_of_eventuallyEq hev).fderiv

/-- Radial `z ↦ U ‖z - y₀‖` with `ContDiffAt ℝ 2 U 0` and `deriv U 0 = 0` is $C^2$ at `y₀`. -/
theorem contDiffAt_even_radial_zero {U : ℝ → ℝ} {y₀ : E} (hU : ContDiffAt ℝ 2 U 0)
    (hU0 : deriv U 0 = 0) : ContDiffAt ℝ 2 (fun z ↦ U ‖z - y₀‖) y₀ := by
  classical
  let I := ContinuousLinearMap.id ℝ E; set d2 := deriv (deriv U); set a := d2 0
  set g : E → E := fun z ↦ (deriv U ‖z - y₀‖ / ‖z - y₀‖) • (z - y₀)
  set H : E → E →L[ℝ] E := fun z ↦ if z = y₀ then a • I else (deriv U ‖z - y₀‖ / ‖z - y₀‖) • I +
    (d2 ‖z - y₀‖ - deriv U ‖z - y₀‖ / ‖z - y₀‖) • symmRankOne (‖z - y₀‖⁻¹ • (z - y₀))
  obtain ⟨δ, hδ, hU_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hU.eventually (by simp))
  let B := ball y₀ δ
  have hU'' := ((ContDiffOn.deriv_of_isOpen (fun s hs ↦ (hU_ball s hs).contDiffWithinAt) isOpen_ball
    (m := 1) (by norm_num)).deriv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
  have hmem : ∀ z ∈ B, ‖z - y₀‖ ∈ ball (0 : ℝ) δ := fun z hz ↦ by
    simpa [B, mem_ball, dist_eq_norm] using hz
  have hf_d : ∀ z ∈ B, HasFDerivAt (fun w ↦ U ‖w - y₀‖) (innerSL ℝ (g z)) z := fun z hz ↦ by
    by_cases hzy : z = y₀
    · subst hzy; simpa [g] using hasFDerivAt_even_radial_zero hU hU0
    · exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_radial hzy
        ((hU_ball _ (hmem z hz)).differentiableAt (by norm_num)).hasDerivAt)
  have hg_d : ∀ z ∈ B, HasFDerivAt g (H z) z := fun z hz ↦ by
    by_cases hzy : z = y₀
    · subst hzy; simpa [H, I, d2, a] using hasFDerivAt_radialGradient_zero hU hU0
    · simpa [H, I, d2, hzy] using hasFDerivAt_radialGradient_of_ne hzy (hU_ball _ (hmem z hz))
  have hH_cont : ContinuousOn H B := fun z hz ↦ by
    by_cases hzy : z = y₀
    · subst hzy; refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
      obtain ⟨η₁, hη₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_deriv_div_self hU hU0)
        (ε / 3) (by positivity)
      obtain ⟨η₂, hη₂, h2⟩ := Metric.continuousAt_iff.mp ((hU'' 0 (mem_ball_self hδ)).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ))) (ε / 3) (by positivity)
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun w hw ↦ ?_⟩; by_cases hwz : w = z
      · simpa [hwz] using hε
      · set r := ‖w - z‖; have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwz)
        have h1' := h1 hr (by simpa [r, dist_eq_norm] using lt_of_lt_of_le hw (min_le_left _ _))
        have h2' := h2 (x := r) (by simpa [r, dist_eq_norm] using hw.trans_le (min_le_right _ _))
        have hrank : ‖symmRankOne (r⁻¹ • (w - z))‖ = 1 := by
          rw [norm_symmRankOne, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
            inv_mul_cancel₀ hr, one_pow]
        rw [dist_eq_norm, show H w - H z = (deriv U r / r - a) • I +
          (d2 r - deriv U r / r) • symmRankOne (r⁻¹ • (w - z)) by
            simp only [H, r, hwz, ite_false, ite_true, sub_smul]; abel]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hrank, mul_one]
        rw [Real.dist_eq] at h1' h2'
        have htri := abs_sub_le (d2 r) a (deriv U r / r); rw [abs_sub_comm a] at htri
        linarith [mul_le_of_le_one_right (abs_nonneg (deriv U r / r - a))
          (ContinuousLinearMap.opNorm_le_bound I zero_le_one fun _ ↦ by simp [I])]
    · have hne : B ∩ {w : E | w ≠ y₀} ∈ 𝓝 z :=
        (isOpen_ball.inter (isOpen_ne (x := y₀))).mem_nhds ⟨hz, hzy⟩
      have hg_cd : ContDiffAt ℝ 1 g z :=
        ((toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp z
          ((contDiffAt_radial hzy (hU_ball _ (hmem z hz))).fderiv_right
            (by norm_num))).congr_of_eventuallyEq (Filter.eventually_of_mem hne fun w hw ↦
              (gradient_radial hw.2 ((hU_ball _ (hmem w hw.1)).differentiableAt
                (by norm_num))).symm)
      exact ((hg_cd.fderiv_right (m := 0) (by norm_num)).continuousAt.congr
        (Filter.eventually_of_mem hne fun w hw ↦ (hg_d w hw.1).fderiv)).continuousWithinAt
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fun z ↦ innerSL ℝ (g z), ⟨B, ball_mem_nhds y₀ hδ, hf_d⟩,
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.contDiffAt.comp y₀
      (contDiffAt_one_iff.mpr ⟨H, B, ball_mem_nhds y₀ hδ, hH_cont, hg_d⟩)⟩

theorem gradient_even_radial_zero {U : ℝ → ℝ} {y₀ : E} (hU : ContDiffAt ℝ 2 U 0)
    (hU0 : deriv U 0 = 0) : ∇ (fun z ↦ U ‖z - y₀‖) y₀ = 0 := by
  rw [gradient, (hasFDerivAt_even_radial_zero hU hU0).fderiv, map_zero]

theorem hessianOperator_even_radial_zero {U : ℝ → ℝ} {y₀ : E} (hU : ContDiffAt ℝ 2 U 0)
    (hU0 : deriv U 0 = 0) :
    hessianOperator (fun z ↦ U ‖z - y₀‖) y₀ = (deriv (deriv U) 0) • ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_gradient]
  have hnt : Tendsto (fun z : E ↦ ‖z - y₀‖) (𝓝 y₀) (𝓝 0) := by
    simpa using ((continuousAt_id (x := y₀)).sub (continuousAt_const (y := y₀))).norm.tendsto
  have hev : ∇ (fun z ↦ U ‖z - y₀‖) =ᶠ[𝓝 y₀] fun z ↦ (deriv U ‖z - y₀‖ / ‖z - y₀‖) • (z - y₀) := by
    filter_upwards [hnt ((hU.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt
      (by norm_num))] with z hUz
    by_cases hzy : z = y₀
    · subst hzy; simpa using gradient_even_radial_zero hU hU0
    · exact gradient_radial hzy hUz
  exact ((hasFDerivAt_radialGradient_zero hU hU0).congr_of_eventuallyEq hev).fderiv

theorem contDiffOn_radial_ball {U : ℝ → ℝ} {y₀ : E} {R : ℝ} (hR : 0 < R)
    (hU : ContDiffOn ℝ 2 U (Ico 0 R)) (hU0 : derivWithin U (Ici 0) 0 = 0) :
    ContDiffOn ℝ 2 (fun z ↦ U ‖z - y₀‖) (ball y₀ R) := by
  obtain ⟨hV_cd, hV0, _⟩ := contDiffOn_comp_abs_of_contDiffOn_Ico hR hU hU0
  rw [show (fun z : E ↦ U ‖z - y₀‖) = fun z : E ↦ U |‖z - y₀‖| from
    funext fun _ ↦ by simp [abs_norm]]
  intro z hz; by_cases hzy : z = y₀
  · subst hzy
    exact (contDiffAt_even_radial_zero (hV_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR⟩))
      hV0).contDiffWithinAt
  · have hrz : ‖z - y₀‖ ∈ Ioo (-R) R :=
      ⟨by linarith [norm_nonneg (z - y₀)], by simpa [mem_ball, dist_eq_norm] using hz⟩
    exact (contDiffAt_radial hzy (hV_cd.contDiffAt (isOpen_Ioo.mem_nhds hrz))).contDiffWithinAt

theorem contDiffAt_radial_origin {U : ℝ → ℝ} {y₀ : E} (hU : ContDiffOn ℝ 2 U (Ici 0))
    (hU0 : derivWithin U (Ici 0) 0 = 0) : ContDiffAt ℝ 2 (fun z ↦ U ‖z - y₀‖) y₀ :=
  (contDiffOn_radial_ball zero_lt_one (hU.mono Ico_subset_Ici_self) hU0).contDiffAt
    (ball_mem_nhds y₀ zero_lt_one)
end RadialCalculus

/-! ### Section 5: Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 3)` -/
section Witnesses
/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for `diag(-1, 2, 5)`. -/
theorem orderedEig_witness_diagonal :
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (Matrix.diagonal (![(-1 : ℝ), 2, 5])).toEuclideanLin.toContinuousLinearMap
    orderedEig finrank_euclideanSpace_fin 0 D = -1 ∧ orderedEig finrank_euclideanSpace_fin 1 D = 2 ∧
      orderedEig finrank_euclideanSpace_fin 2 D = 5 ∧
      truncLaplaceMinus finrank_euclideanSpace_fin 2 D = 1 ∧
      truncLaplacePlus finrank_euclideanSpace_fin 2 D = 7 := by
  intro D; set d : Fin 3 → ℝ := ![(-1 : ℝ), 2, 5]
  have hA : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  have hm : Monotone d := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  have he : ∀ i : Fin 3, orderedEig finrank_euclideanSpace_fin i D = d i := fun i ↦ by
    rw [orderedEig_toEuclideanCLM hA i, Matrix.IsHermitian.eigenvaluesInc_diagonal hm hA]; rfl
  exact ⟨he 0, he 1, he 2,
    by rw [truncLaplaceMinus_def, Finset.sum_filter, Fin.sum_univ_three]; simp [he, d]; norm_num,
    by rw [truncLaplacePlus_def, Finset.sum_filter, Fin.sum_univ_three]; simp [he, d]; norm_num⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for `id + 3 • (e₀ ⊗ e₀)`. -/
theorem orderedEig_witness_rankOne :
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let X : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (1 : ℝ) • ContinuousLinearMap.id ℝ _ + ((4 : ℝ) - 1) • symmRankOne e
    orderedEig finrank_euclideanSpace_fin 0 X = 1 ∧ orderedEig finrank_euclideanSpace_fin 1 X = 1 ∧
      orderedEig finrank_euclideanSpace_fin 2 X = 4 := by
  intro e X; let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  have he : ‖e‖ = 1 := by simp [e]
  exact ⟨by simpa [X] using orderedEig_rankOne_eq_min hn (by omega) he 1 4,
    orderedEig_rankOne_eq_of_lt_of_lt hn he 1 4 (i := 1) (by decide) (by decide),
    by simpa [X] using orderedEig_rankOne_eq_max hn (by omega) he 1 4⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for `x ↦ ‖x‖ ^ 2 / 2`. -/
theorem orderedEig_witness_radial_quadratic :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (2 : ℝ)
    ContDiffAt ℝ 2 u x₀ ∧ ∇ u x₀ = x₀ ∧ hessianOperator u x₀ = ContinuousLinearMap.id ℝ _ ∧
      ContDiffAt ℝ 2 u 0 ∧ ∇ u 0 = 0 ∧ hessianOperator u 0 = ContinuousLinearMap.id ℝ _ ∧
      ∀ i : Fin 3, orderedEig finrank_euclideanSpace_fin i (hessianOperator u x₀) = 1 := by
  intro u x₀; set U : ℝ → ℝ := fun r ↦ r ^ 2 / 2
  have hu : u = fun z ↦ U ‖z - 0‖ := funext fun z ↦ by simp [u, U]
  have hU : ContDiff ℝ 2 U := (contDiff_id.pow 2).div_const 2
  have hd1 : ∀ r : ℝ, deriv U r = r := fun r ↦
    (by simpa [U] using (hasDerivAt_pow 2 r).div_const 2 : HasDerivAt U r r).deriv
  have hd2 : ∀ r : ℝ, deriv (deriv U) r = 1 := fun r ↦ by
    rw [show deriv U = id from funext hd1]; exact deriv_id r
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    simpa [x₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have hnr : ‖x₀ - 0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₀)
  have hhess : hessianOperator u x₀ = ContinuousLinearMap.id ℝ _ := by
    rw [hu, hessianOperator_radial hx₀ hU.contDiffAt, hd1, hd2, div_self hnr]; simp
  exact ⟨by rw [hu]; exact contDiffAt_radial hx₀ hU.contDiffAt,
    by rw [hu, gradient_radial hx₀ (hU.differentiable (by norm_num) _), hd1, div_self hnr]; simp,
    hhess, by rw [hu]; exact contDiffAt_even_radial_zero hU.contDiffAt (by simp [hd1]),
    by rw [hu]; exact gradient_even_radial_zero hU.contDiffAt (by simp [hd1]),
    by rw [hu, hessianOperator_even_radial_zero hU.contDiffAt (by simp [hd1]), hd2]; simp,
    fun i ↦ by rw [hhess, orderedEig_id]⟩
end Witnesses
end Viscosity
end
