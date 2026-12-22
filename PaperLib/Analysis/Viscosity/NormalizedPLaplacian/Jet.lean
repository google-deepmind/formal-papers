/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Normalized $p$-Laplace Jet Symbols, Extremal Eigenvalues, and Differential Operators

Foundational operator theory for the normalized $p$-Laplacian $\Delta_p^N$ ($1 \le p \le \infty$)
on real inner product spaces:
1. **Extremal Rayleigh eigenvalues & sorted spectrum**: `symmMinEigenvalue`, `symmMaxEigenvalue`,
   Rayleigh bounds, compactness attainment on `Metric.sphere 0 1`, negation/scaling/Loewner/
   Lipschitz/isometry-invariance properties, and `sortedSymmEigenvalues`.
2. **Normalized $p$-Laplace jet & differential operators**: `normPLaplaceJet`,
   `upperNormPLaplaceJet`, `lowerNormPLaplaceJet`, `normPLaplacian`, `upperNormPLaplacian`,
   `lowerNormPLaplacian`, sorted-eigenvalue sum formulas at $q = 0$, divergence and
   `classicalPLaplacian` bridges, convex decomposition, limit at $\infty$, duality, scaling,
   envelopes, Loewner monotonicity ($1 \le p$), continuity away from $q = 0$, and equivariance.

## Main declarations

* `TauCeti.PDE.symmMinEigenvalue`, `TauCeti.PDE.symmMaxEigenvalue`,
  `TauCeti.PDE.sortedSymmEigenvalues`.
* `TauCeti.PDE.normPLaplaceJet`, `TauCeti.PDE.upperNormPLaplaceJet`,
  `TauCeti.PDE.lowerNormPLaplaceJet`.
* `TauCeti.PDE.normPLaplacian`, `TauCeti.PDE.upperNormPLaplacian`,
  `TauCeti.PDE.lowerNormPLaplacian`.

## References

* Lucio Cadeddu, Antonio Greco, Benyam Mebrate, *Non-autonomous overdetermined problems for the
  normalized p-Laplacian*, arXiv:2209.04625 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace

namespace TauCeti.PDE


section ExtremalRayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum Rayleigh quotient of `X : E →L[ℝ] E` on `Metric.sphere 0 1`. -/
def symmMinEigenvalue (X : E →L[ℝ] E) : ℝ :=
  sInf ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere 0 1)

/-- Maximum Rayleigh quotient of `X : E →L[ℝ] E` on `Metric.sphere 0 1`. -/
def symmMaxEigenvalue (X : E →L[ℝ] E) : ℝ :=
  sSup ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere 0 1)

theorem symmMinEigenvalue_def (X : E →L[ℝ] E) :
    symmMinEigenvalue X = sInf ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere 0 1) := by
  rw [symmMinEigenvalue]

theorem symmMaxEigenvalue_def (X : E →L[ℝ] E) :
    symmMaxEigenvalue X = sSup ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere 0 1) := by
  rw [symmMaxEigenvalue]

private lemma abs_inner_le_opNorm_sphere (X : E →L[ℝ] E) {v : E}
    (hv : v ∈ Metric.sphere (0 : E) 1) : |⟪X v, v⟫_ℝ| ≤ ‖X‖ := by
  have hnv : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  calc |⟪X v, v⟫_ℝ| ≤ ‖X v‖ * ‖v‖ := abs_real_inner_le_norm (X v) v
    _ ≤ ‖X‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (X.le_opNorm v) (norm_nonneg v)
    _ = ‖X‖ := by rw [hnv, mul_one, mul_one]

private lemma bddBelow_rayleighSphere (X : E →L[ℝ] E) :
    BddBelow ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere (0 : E) 1) :=
  ⟨-‖X‖, fun _ ⟨_, hv, hr⟩ ↦ hr ▸ (abs_le.mp (abs_inner_le_opNorm_sphere X hv)).1⟩

private lemma bddAbove_rayleighSphere (X : E →L[ℝ] E) :
    BddAbove ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere (0 : E) 1) :=
  ⟨‖X‖, fun _ ⟨_, hv, hr⟩ ↦ hr ▸ (abs_le.mp (abs_inner_le_opNorm_sphere X hv)).2⟩

private lemma sphere_image_nonempty [Nontrivial E] (X : E →L[ℝ] E) :
    ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere (0 : E) 1).Nonempty :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).image _

/-- Rayleigh bounds on `Metric.sphere 0 1` and on all of `E`. -/
theorem symmMinEigenvalue_le_inner_of_mem_sphere (X : E →L[ℝ] E) {v : E}
    (hv : v ∈ Metric.sphere (0 : E) 1) : symmMinEigenvalue X ≤ ⟪X v, v⟫_ℝ := by
  rw [symmMinEigenvalue_def]; exact csInf_le (bddBelow_rayleighSphere X) ⟨v, hv, rfl⟩

theorem inner_le_symmMaxEigenvalue_of_mem_sphere (X : E →L[ℝ] E) {v : E}
    (hv : v ∈ Metric.sphere (0 : E) 1) : ⟪X v, v⟫_ℝ ≤ symmMaxEigenvalue X := by
  rw [symmMaxEigenvalue_def]; exact le_csSup (bddAbove_rayleighSphere X) ⟨v, hv, rfl⟩

theorem symmMinEigenvalue_mul_norm_sq_le (X : E →L[ℝ] E) (v : E) :
    symmMinEigenvalue X * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ := by
  by_cases hv : v = 0; · simp [hv]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle := symmMinEigenvalue_le_inner_of_mem_sphere X (by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne'] :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans_eq (by field_simp [hnv.ne'])

/-- Negation duality of `symmMinEigenvalue` and `symmMaxEigenvalue`. -/
@[simp, grind =]
theorem symmMinEigenvalue_neg (X : E →L[ℝ] E) : symmMinEigenvalue (-X) = -symmMaxEigenvalue X := by
  rw [symmMinEigenvalue_def, symmMaxEigenvalue_def, ← Real.sInf_neg]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_neg, neg_apply, inner_neg_left]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, by linarith⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, by linarith⟩⟩

@[simp, grind =]
theorem symmMaxEigenvalue_neg (X : E →L[ℝ] E) : symmMaxEigenvalue (-X) = -symmMinEigenvalue X := by
  have h := symmMinEigenvalue_neg (-X); rw [neg_neg] at h; linarith

theorem inner_le_symmMaxEigenvalue_mul_norm_sq (X : E →L[ℝ] E) (v : E) :
    ⟪X v, v⟫_ℝ ≤ symmMaxEigenvalue X * ‖v‖ ^ 2 := by
  have h := symmMinEigenvalue_mul_norm_sq_le (-X) v
  rw [symmMinEigenvalue_neg, neg_apply, inner_neg_left] at h; linarith

theorem symmMinEigenvalue_le_symmMaxEigenvalue [Nontrivial E] (X : E →L[ℝ] E) :
    symmMinEigenvalue X ≤ symmMaxEigenvalue X := by
  rw [symmMinEigenvalue_def, symmMaxEigenvalue_def]
  exact csInf_le_csSup (sphere_image_nonempty X) (bddBelow_rayleighSphere X)
    (bddAbove_rayleighSphere X)

/-- Evaluation on `0` and `c • ContinuousLinearMap.id ℝ E`. -/
@[simp, grind =]
theorem symmMinEigenvalue_zero : symmMinEigenvalue (0 : E →L[ℝ] E) = 0 := by
  rw [symmMinEigenvalue_def]; by_cases hE : Nontrivial E
  · obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1) |>.mpr zero_le_one
    exact le_antisymm (csInf_le (bddBelow_rayleighSphere 0) ⟨v, hv, by simp⟩)
      (le_csInf (sphere_image_nonempty 0) fun _ ⟨_, _, hw⟩ ↦ by simp [← hw])
  · rw [not_nontrivial_iff_subsingleton] at hE
    simp [show Metric.sphere (0 : E) 1 = ∅ from by ext x; simp [Subsingleton.elim x 0]]

@[simp, grind =]
theorem symmMaxEigenvalue_zero : symmMaxEigenvalue (0 : E →L[ℝ] E) = 0 := by
  have h := symmMinEigenvalue_neg (0 : E →L[ℝ] E); rw [neg_zero, symmMinEigenvalue_zero] at h
  linarith

private lemma rayleigh_image_smul_id [Nontrivial E] (c : ℝ) :
    (fun v : E ↦ ⟪(c • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ) '' Metric.sphere 0 1 = {c} := by
  ext r; constructor
  · rintro ⟨v, hv, rfl⟩
    simp [smul_apply, real_inner_smul_left,
      (by simpa [Metric.mem_sphere, dist_zero_right] using hv : ‖v‖ = 1)]
  · rintro rfl; obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1) |>.mpr
      zero_le_one
    exact ⟨v, hv, by simp [smul_apply, real_inner_smul_left,
      (by simpa [Metric.mem_sphere, dist_zero_right] using hv : ‖v‖ = 1)]⟩

@[simp, grind =]
theorem symmMinEigenvalue_smul_id [Nontrivial E] (c : ℝ) :
    symmMinEigenvalue (c • ContinuousLinearMap.id ℝ E) = c := by
  rw [symmMinEigenvalue_def, rayleigh_image_smul_id c, csInf_singleton]

@[simp, grind =]
theorem symmMaxEigenvalue_smul_id [Nontrivial E] (c : ℝ) :
    symmMaxEigenvalue (c • ContinuousLinearMap.id ℝ E) = c := by
  rw [symmMaxEigenvalue_def, rayleigh_image_smul_id c, csSup_singleton]

/-- Positive homogeneity of `symmMinEigenvalue` and `symmMaxEigenvalue` for `0 ≤ c`. -/
theorem symmMinEigenvalue_smul_of_nonneg (X : E →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c) :
    symmMinEigenvalue (c • X) = c * symmMinEigenvalue X := by
  rcases hc.eq_or_lt with rfl | hpos; · simp
  by_cases hE : Nontrivial E
  · refine le_antisymm ?_ (by
      rw [symmMinEigenvalue_def]; refine le_csInf (sphere_image_nonempty _) ?_
      rintro _ ⟨v, hv, rfl⟩; simp only [smul_apply, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (symmMinEigenvalue_le_inner_of_mem_sphere X hv) hpos.le)
    · have hle : c⁻¹ * symmMinEigenvalue (c • X) ≤ symmMinEigenvalue X := by
        rw [symmMinEigenvalue_def]; refine le_csInf (sphere_image_nonempty X) ?_
        rintro _ ⟨v, hv, rfl⟩
        have h1 := symmMinEigenvalue_le_inner_of_mem_sphere (c • X) hv
        simp only [smul_apply, real_inner_smul_left] at h1
        exact (mul_le_mul_iff_right₀ hpos).mp <| by
          calc c * (c⁻¹ * symmMinEigenvalue (c • X)) = symmMinEigenvalue (c • X) := by
                field_simp [hpos.ne']
            _ ≤ c * ⟪X v, v⟫_ℝ := h1
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  · rw [not_nontrivial_iff_subsingleton] at hE
    simp [symmMinEigenvalue_def,
      show Metric.sphere (0 : E) 1 = ∅ from by ext x; simp [Subsingleton.elim x 0]]

theorem symmMaxEigenvalue_smul_of_nonneg (X : E →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c) :
    symmMaxEigenvalue (c • X) = c * symmMaxEigenvalue X := by
  have h := symmMinEigenvalue_smul_of_nonneg (-X) hc
  rw [smul_neg, symmMinEigenvalue_neg, symmMinEigenvalue_neg] at h; linarith

/-- Loewner monotonicity of `symmMinEigenvalue` and `symmMaxEigenvalue`. -/
theorem symmEigenvalues_le_of_loewner [Nontrivial E] {X Y : E →L[ℝ] E}
    (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    symmMinEigenvalue X ≤ symmMinEigenvalue Y ∧ symmMaxEigenvalue X ≤ symmMaxEigenvalue Y := by
  refine ⟨?_, ?_⟩
  · rw [symmMinEigenvalue_def]; refine le_csInf (sphere_image_nonempty Y) ?_
    rintro _ ⟨v, hv, rfl⟩; exact (symmMinEigenvalue_le_inner_of_mem_sphere X hv).trans (hXY v)
  · rw [symmMaxEigenvalue_def]; refine csSup_le (sphere_image_nonempty X) ?_
    rintro _ ⟨v, hv, rfl⟩; exact (hXY v).trans (inner_le_symmMaxEigenvalue_of_mem_sphere Y hv)

/-- Operator-norm Lipschitz bounds and continuity for extremal eigenvalues. -/
theorem abs_symmMinEigenvalue_sub_le (X Y : E →L[ℝ] E) :
    |symmMinEigenvalue X - symmMinEigenvalue Y| ≤ ‖X - Y‖ := by
  by_cases hE : Nontrivial E
  · have hhalf : ∀ A B : E →L[ℝ] E, symmMinEigenvalue A - symmMinEigenvalue B ≤ ‖A - B‖ :=
      fun A B ↦ by
        have hle : symmMinEigenvalue A - ‖A - B‖ ≤ symmMinEigenvalue B := by
          rw [symmMinEigenvalue_def]; refine le_csInf (sphere_image_nonempty B) ?_
          rintro _ ⟨v, hv, rfl⟩
          have h1 := symmMinEigenvalue_le_inner_of_mem_sphere A hv
          have h2 := (abs_le.mp (abs_inner_le_opNorm_sphere (A - B) hv)).2
          simp only [sub_apply, inner_sub_left] at h2
          exact sub_le_iff_le_add.mpr (by linarith : symmMinEigenvalue A ≤ ⟪B v, v⟫_ℝ + ‖A - B‖)
        linarith
    exact abs_le.mpr ⟨by have := hhalf Y X; rw [norm_sub_rev] at this; linarith, hhalf X Y⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    simp [symmMinEigenvalue_def,
      show Metric.sphere (0 : E) 1 = ∅ from by ext x; simp [Subsingleton.elim x 0]]

theorem abs_symmMaxEigenvalue_sub_le (X Y : E →L[ℝ] E) :
    |symmMaxEigenvalue X - symmMaxEigenvalue Y| ≤ ‖X - Y‖ := by
  have h := abs_symmMinEigenvalue_sub_le (-X) (-Y)
  rw [symmMinEigenvalue_neg, symmMinEigenvalue_neg,
    show -symmMaxEigenvalue X - -symmMaxEigenvalue Y =
      -(symmMaxEigenvalue X - symmMaxEigenvalue Y) by ring,
    abs_neg, show -X - -Y = -(X - Y) by abel, norm_neg] at h; exact h

@[fun_prop]
theorem continuous_symmMinEigenvalue : Continuous (symmMinEigenvalue : (E →L[ℝ] E) → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun X Y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_symmMinEigenvalue_sub_le X Y).continuous

@[fun_prop]
theorem continuous_symmMaxEigenvalue : Continuous (symmMaxEigenvalue : (E →L[ℝ] E) → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun X Y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_symmMaxEigenvalue_sub_le X Y).continuous

private lemma rayleigh_image_conj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (X : E →L[ℝ] E) :
    (fun v : E ↦
        ⟪((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) v, v⟫_ℝ) '' Metric.sphere 0 1 =
      (fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere 0 1 := by
  ext r; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨T v, by simpa [Metric.mem_sphere, dist_zero_right] using hv,
      by simp [LinearIsometryEquiv.inner_map_eq_flip]⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨T.symm w, by simpa [Metric.mem_sphere, dist_zero_right] using hw,
      by simp [LinearIsometryEquiv.inner_map_eq_flip]⟩

/-- Linear-isometry conjugation invariance of `symmMinEigenvalue` and `symmMaxEigenvalue`. -/
theorem symmMinEigenvalue_conj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (X : E →L[ℝ] E) :
    symmMinEigenvalue ((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) = symmMinEigenvalue X := by
  rw [symmMinEigenvalue_def, symmMinEigenvalue_def, rayleigh_image_conj_linearIsometryEquiv]

theorem symmMaxEigenvalue_conj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (X : E →L[ℝ] E) :
    symmMaxEigenvalue ((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) = symmMaxEigenvalue X := by
  rw [symmMaxEigenvalue_def, symmMaxEigenvalue_def, rayleigh_image_conj_linearIsometryEquiv]

end ExtremalRayleigh

section SortedSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compactness attainment of `symmMinEigenvalue X` and `symmMaxEigenvalue X` on `sphere 0 1`. -/
theorem exists_mem_sphere_inner_eq_symmMinEigenvalue [Nontrivial E] (X : E →L[ℝ] E) :
    ∃ v ∈ Metric.sphere (0 : E) 1, ⟪X v, v⟫_ℝ = symmMinEigenvalue X := by
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (by fun_prop : Continuous fun v ↦ ⟪X v, v⟫_ℝ).continuousOn
  refine ⟨v, hv, le_antisymm ?_ (symmMinEigenvalue_le_inner_of_mem_sphere X hv)⟩
  rw [symmMinEigenvalue_def]
  exact le_csInf (sphere_image_nonempty X) fun _ ⟨_, hw, h⟩ ↦ h ▸ hmin hw

theorem exists_mem_sphere_inner_eq_symmMaxEigenvalue [Nontrivial E] (X : E →L[ℝ] E) :
    ∃ v ∈ Metric.sphere (0 : E) 1, ⟪X v, v⟫_ℝ = symmMaxEigenvalue X := by
  obtain ⟨v, hv, hmin⟩ := exists_mem_sphere_inner_eq_symmMinEigenvalue (-X)
  rw [symmMinEigenvalue_neg, neg_apply, inner_neg_left] at hmin; exact ⟨v, hv, by linarith⟩

/-- Sorted eigenvalues of a symmetric operator `X : E →L[ℝ] E` in nondecreasing order. -/
def sortedSymmEigenvalues {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (i : Fin (Module.finrank ℝ E)) : ℝ := hX.eigenvalues rfl i.rev

theorem sortedSymmEigenvalues_def {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (i : Fin (Module.finrank ℝ E)) :
    sortedSymmEigenvalues hX i = hX.eigenvalues rfl i.rev := by rw [sortedSymmEigenvalues]

theorem monotone_sortedSymmEigenvalues {X : E →L[ℝ] E} (hX : X.IsSymmetric) :
    Monotone (sortedSymmEigenvalues hX) := fun _ _ hij ↦ by
  rw [sortedSymmEigenvalues_def, sortedSymmEigenvalues_def]
  exact hX.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hij)

theorem sum_sortedSymmEigenvalues {X : E →L[ℝ] E} (hX : X.IsSymmetric) :
    ∑ i, sortedSymmEigenvalues hX i = LinearMap.trace ℝ E X.toLinearMap := by
  simp_rw [sortedSymmEigenvalues_def]
  change ∑ i, hX.eigenvalues rfl (Fin.revPerm i) = LinearMap.trace ℝ E X.toLinearMap
  rw [Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (Module.finrank ℝ E))) (hX.eigenvalues rfl)]
  exact (hX.trace_eq_sum_eigenvalues rfl).symm

private lemma inner_eq_sum_eigenvalues_mul_repr_sq {X : E →L[ℝ] E} (hX : X.IsSymmetric) (v : E) :
    let b := hX.eigenvectorBasis rfl
    ⟪X v, v⟫_ℝ = ∑ i, hX.eigenvalues rfl i * (b.repr v i) ^ 2 := by
  intro b
  have hXv : X v = ∑ i, (b.repr v i * hX.eigenvalues rfl i) • b i := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : X.toLinearMap (b i) = hX.eigenvalues rfl i • b i := hX.apply_eigenvectorBasis rfl i
    change b.repr v i • X.toLinearMap (b i) = _; rw [heig, smul_smul]
  rw [hXv, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, ← b.repr_apply_apply v i]; ring

omit [FiniteDimensional ℝ E] in
private lemma sum_repr_sq_eq_one_of_mem_sphere {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {v : E} (hv : v ∈ Metric.sphere (0 : E) 1) :
    ∑ i, (b.repr v i) ^ 2 = 1 := by
  have hnv : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hrepr : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [b.repr.norm_map v]
  rw [hnv, one_pow, EuclideanSpace.norm_sq_eq] at hrepr
  simpa [Real.norm_eq_abs, sq_abs] using hrepr

private lemma rayleigh_eigenvectorBasis_apply {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (j : Fin (Module.finrank ℝ E)) :
    let b := hX.eigenvectorBasis rfl
    b j.rev ∈ Metric.sphere (0 : E) 1 ∧ ⟪X (b j.rev), b j.rev⟫_ℝ = sortedSymmEigenvalues hX j := by
  intro b; refine ⟨by rw [Metric.mem_sphere, dist_zero_right, b.orthonormal.1 j.rev], ?_⟩
  have heig : X (b j.rev) = hX.eigenvalues rfl j.rev • b j.rev :=
    hX.apply_eigenvectorBasis rfl j.rev
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 j.rev,
    one_pow, mul_one, sortedSymmEigenvalues_def]

/-- First and last sorted eigenvalues equal `symmMinEigenvalue X` and `symmMaxEigenvalue X`. -/
theorem sortedSymmEigenvalues_zero {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (hn : 0 < Module.finrank ℝ E) :
    sortedSymmEigenvalues hX ⟨0, hn⟩ = symmMinEigenvalue X := by
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set b := hX.eigenvectorBasis rfl; set i₀ : Fin (Module.finrank ℝ E) := ⟨0, hn⟩
  obtain ⟨hmem, hval⟩ := rayleigh_eigenvectorBasis_apply hX i₀
  refine le_antisymm ?_ (hval ▸ symmMinEigenvalue_le_inner_of_mem_sphere X hmem)
  rw [symmMinEigenvalue_def]; refine le_csInf (sphere_image_nonempty X) ?_
  rintro _ ⟨v, hv, rfl⟩; dsimp only; rw [inner_eq_sum_eigenvalues_mul_repr_sq hX v]
  have hle : ∀ i, sortedSymmEigenvalues hX i₀ ≤ hX.eigenvalues rfl i := fun i ↦ by
    rw [sortedSymmEigenvalues_def]
    exact hX.eigenvalues_antitone rfl (by
      change i.val ≤ i₀.rev.val; rw [Fin.val_rev]; have := i.isLt; dsimp [i₀]; omega)
  calc sortedSymmEigenvalues hX i₀
      = ∑ i, sortedSymmEigenvalues hX i₀ * (b.repr v i) ^ 2 := by
        rw [← Finset.mul_sum, sum_repr_sq_eq_one_of_mem_sphere b hv, mul_one]
    _ ≤ ∑ i, hX.eigenvalues rfl i * (b.repr v i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)

theorem sortedSymmEigenvalues_last {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (hn : 0 < Module.finrank ℝ E) :
    sortedSymmEigenvalues hX ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ =
      symmMaxEigenvalue X := by
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set b := hX.eigenvectorBasis rfl
  set i₁ : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩
  have hirev : i₁.rev = ⟨0, hn⟩ := Fin.ext (by simp [Fin.val_rev, i₁]; omega)
  obtain ⟨hmem, hval⟩ := rayleigh_eigenvectorBasis_apply hX i₁
  refine le_antisymm (hval ▸ inner_le_symmMaxEigenvalue_of_mem_sphere X hmem) ?_
  rw [symmMaxEigenvalue_def]; refine csSup_le (sphere_image_nonempty X) ?_
  rintro _ ⟨v, hv, rfl⟩; dsimp only; rw [inner_eq_sum_eigenvalues_mul_repr_sq hX v]
  have hle : ∀ i, hX.eigenvalues rfl i ≤ sortedSymmEigenvalues hX i₁ := fun i ↦ by
    rw [sortedSymmEigenvalues_def, hirev]; exact hX.eigenvalues_antitone rfl (Fin.zero_le i)
  calc ∑ i, hX.eigenvalues rfl i * (b.repr v i) ^ 2
      ≤ ∑ i, sortedSymmEigenvalues hX i₁ * (b.repr v i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
    _ = sortedSymmEigenvalues hX i₁ := by
        rw [← Finset.mul_sum, sum_repr_sq_eq_one_of_mem_sphere b hv, mul_one]

end SortedSpectrum

/-! ### Section 2: Normalized `p`-Laplace Jet and Differential Operators -/

section JetOperatorsGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized $p$-Laplace jet symbol $\Delta_p^N(q, X)$ (guarded by `0` at `q = 0`). -/
def normPLaplaceJet (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) : ℝ := by
  classical exact if p = ⊤ then if q = 0 then 0 else ⟪X q, q⟫_ℝ / ‖q‖ ^ 2
  else ((p.toReal - 2) / p.toReal) * (if q = 0 then 0 else ⟪X q, q⟫_ℝ / ‖q‖ ^ 2) +
    (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap

/-- Upper and lower semicontinuous envelopes of `normPLaplaceJet` across `q = 0`. -/
def upperNormPLaplaceJet (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) : ℝ := by
  classical exact if q = 0 then
    if p = ⊤ then symmMaxEigenvalue X
    else if p ≤ 2 then ((p.toReal - 2) / p.toReal) * symmMinEigenvalue X +
      (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap
    else ((p.toReal - 2) / p.toReal) * symmMaxEigenvalue X +
      (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap
  else normPLaplaceJet p q X

/-- Lower semicontinuous envelope of `normPLaplaceJet` across `q = 0`. -/
def lowerNormPLaplaceJet (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) : ℝ := by
  classical exact if q = 0 then
    if p = ⊤ then symmMinEigenvalue X
    else if p ≤ 2 then ((p.toReal - 2) / p.toReal) * symmMaxEigenvalue X +
      (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap
    else ((p.toReal - 2) / p.toReal) * symmMinEigenvalue X +
      (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap
  else normPLaplaceJet p q X

theorem normPLaplaceJet_def (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    normPLaplaceJet p q X =
      if p = ⊤ then @ite _ (q = 0) (Classical.propDecidable _) 0 (⟪X q, q⟫_ℝ / ‖q‖ ^ 2)
      else ((p.toReal - 2) / p.toReal) *
          @ite _ (q = 0) (Classical.propDecidable _) 0 (⟪X q, q⟫_ℝ / ‖q‖ ^ 2) +
        (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap := by classical rw [normPLaplaceJet]

theorem upperNormPLaplaceJet_def (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    upperNormPLaplaceJet p q X =
      @ite _ (q = 0) (Classical.propDecidable _)
        (if p = ⊤ then symmMaxEigenvalue X
        else if p ≤ 2 then ((p.toReal - 2) / p.toReal) * symmMinEigenvalue X +
          (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap
        else ((p.toReal - 2) / p.toReal) * symmMaxEigenvalue X +
          (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap)
        (normPLaplaceJet p q X) := by classical rw [upperNormPLaplaceJet]

theorem lowerNormPLaplaceJet_def (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    lowerNormPLaplaceJet p q X =
      @ite _ (q = 0) (Classical.propDecidable _)
        (if p = ⊤ then symmMinEigenvalue X
        else if p ≤ 2 then ((p.toReal - 2) / p.toReal) * symmMaxEigenvalue X +
          (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap
        else ((p.toReal - 2) / p.toReal) * symmMinEigenvalue X +
          (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap)
        (normPLaplaceJet p q X) := by classical rw [lowerNormPLaplaceJet]

theorem upperNormPLaplaceJet_of_ne_zero (p : ℝ≥0∞) {q : E} (hq : q ≠ 0) (X : E →L[ℝ] E) :
    upperNormPLaplaceJet p q X = normPLaplaceJet p q X := by
  classical rw [upperNormPLaplaceJet_def]; simp [hq]

theorem lowerNormPLaplaceJet_of_ne_zero (p : ℝ≥0∞) {q : E} (hq : q ≠ 0) (X : E →L[ℝ] E) :
    lowerNormPLaplaceJet p q X = normPLaplaceJet p q X := by
  classical rw [lowerNormPLaplaceJet_def]; simp [hq]

/-- Negation oddness and duality of the normalized $p$-Laplace jet operators. -/
@[simp, grind =]
theorem normPLaplaceJet_neg (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    normPLaplaceJet p (-q) (-X) = -normPLaplaceJet p q X := by
  classical
  have htr : LinearMap.trace ℝ E (-X).toLinearMap = -LinearMap.trace ℝ E X.toLinearMap := by
    change LinearMap.trace ℝ E (-X.toLinearMap) = _; rw [map_neg]
  rw [normPLaplaceJet_def, normPLaplaceJet_def, htr]
  by_cases hp : p = ⊤ <;> by_cases hq : q = 0 <;> simp [hp, hq] <;> ring

@[simp, grind =]
theorem upperNormPLaplaceJet_neg (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    upperNormPLaplaceJet p (-q) (-X) = -lowerNormPLaplaceJet p q X := by
  classical by_cases hq : q = 0
  · subst hq
    have htr : LinearMap.trace ℝ E (-X).toLinearMap = -LinearMap.trace ℝ E X.toLinearMap := by
      change LinearMap.trace ℝ E (-X.toLinearMap) = _; rw [map_neg]
    rw [neg_zero, upperNormPLaplaceJet_def, lowerNormPLaplaceJet_def, htr]
    by_cases hp : p = ⊤ <;> by_cases hp2 : p ≤ 2 <;> simp [hp, hp2] <;> ring
  · rw [upperNormPLaplaceJet_of_ne_zero p (neg_ne_zero.mpr hq),
      lowerNormPLaplaceJet_of_ne_zero p hq, normPLaplaceJet_neg]

@[simp, grind =]
theorem lowerNormPLaplaceJet_neg (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    lowerNormPLaplaceJet p (-q) (-X) = -upperNormPLaplaceJet p q X := by
  have h := upperNormPLaplaceJet_neg p (-q) (-X); rw [neg_neg, neg_neg] at h; linarith

/-- Positive homogeneity of the normalized $p$-Laplace jet operators. -/
theorem normPLaplaceJet_smul_of_pos (p : ℝ≥0∞) {c : ℝ} (hc : 0 < c) (q : E) (X : E →L[ℝ] E) :
    normPLaplaceJet p (c • q) (c • X) = c * normPLaplaceJet p q X := by
  classical
  have htr : LinearMap.trace ℝ E (c • X).toLinearMap = c * LinearMap.trace ℝ E X.toLinearMap := by
    change LinearMap.trace ℝ E (c • X.toLinearMap) = _; rw [map_smul, smul_eq_mul]
  rw [normPLaplaceJet_def, normPLaplaceJet_def, htr]
  by_cases hq : q = 0; · subst hq; by_cases hp : p = ⊤ <;> simp [hp]; ring
  have hcq : c • q ≠ 0 := smul_ne_zero hc.ne' hq
  have hray : ⟪(c • X) (c • q), c • q⟫_ℝ / ‖c • q‖ ^ 2 = c * (⟪X q, q⟫_ℝ / ‖q‖ ^ 2) := by
    simp only [smul_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg hc.le, mul_pow]; field_simp [hc.ne']
  by_cases hp : p = ⊤ <;> simp only [hp, hq, hcq, ↓reduceIte]
  · exact hray
  · rw [hray]; ring

theorem upperNormPLaplaceJet_smul_of_pos (p : ℝ≥0∞) {c : ℝ} (hc : 0 < c) (q : E)
    (X : E →L[ℝ] E) :
    upperNormPLaplaceJet p (c • q) (c • X) = c * upperNormPLaplaceJet p q X := by
  classical by_cases hq : q = 0
  · subst hq
    have htr : LinearMap.trace ℝ E (c • X).toLinearMap = c * LinearMap.trace ℝ E X.toLinearMap := by
      change LinearMap.trace ℝ E (c • X.toLinearMap) = _; rw [map_smul, smul_eq_mul]
    rw [smul_zero, upperNormPLaplaceJet_def, upperNormPLaplaceJet_def,
      symmMinEigenvalue_smul_of_nonneg X hc.le, symmMaxEigenvalue_smul_of_nonneg X hc.le, htr]
    by_cases hp : p = ⊤ <;> by_cases hp2 : p ≤ 2 <;> simp [hp, hp2] <;> ring
  · rw [upperNormPLaplaceJet_of_ne_zero p (smul_ne_zero hc.ne' hq),
      upperNormPLaplaceJet_of_ne_zero p hq, normPLaplaceJet_smul_of_pos p hc q X]

theorem lowerNormPLaplaceJet_smul_of_pos (p : ℝ≥0∞) {c : ℝ} (hc : 0 < c) (q : E)
    (X : E →L[ℝ] E) :
    lowerNormPLaplaceJet p (c • q) (c • X) = c * lowerNormPLaplaceJet p q X := by
  have h := upperNormPLaplaceJet_smul_of_pos p hc (-q) (-X)
  rw [smul_neg, smul_neg, upperNormPLaplaceJet_neg, upperNormPLaplaceJet_neg] at h; linarith

/-- Envelope bounds across `q = 0`. -/
theorem upperNormPLaplaceJet_le_zero (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    upperNormPLaplaceJet p q X ≤ upperNormPLaplaceJet p 0 X := by
  classical by_cases hq : q = 0; · subst hq; exact le_rfl
  rw [upperNormPLaplaceJet_of_ne_zero p hq, normPLaplaceJet_def, upperNormPLaplaceJet_def]
  have hnq : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have hmin := (le_div_iff₀ hnq).mpr (symmMinEigenvalue_mul_norm_sq_le X q)
  have hmax := (div_le_iff₀ hnq).mpr (inner_le_symmMaxEigenvalue_mul_norm_sq X q)
  by_cases hp_top : p = ⊤; · simp [hp_top, hq, hmax]
  by_cases hp2 : p ≤ 2
  · have hc : (p.toReal - 2) / p.toReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (by simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp2))
      ENNReal.toReal_nonneg
    simp only [hp_top, hp2, hq, ↓reduceIte]; linarith [mul_le_mul_of_nonpos_left hmin hc]
  · have hc : 0 ≤ (p.toReal - 2) / p.toReal := div_nonneg (sub_nonneg.mpr
      (by simpa using ENNReal.toReal_mono hp_top (not_le.mp hp2).le)) ENNReal.toReal_nonneg
    simp only [hp_top, hp2, hq, ↓reduceIte]; linarith [mul_le_mul_of_nonneg_left hmax hc]

theorem lowerNormPLaplaceJet_zero_le (p : ℝ≥0∞) (q : E) (X : E →L[ℝ] E) :
    lowerNormPLaplaceJet p 0 X ≤ lowerNormPLaplaceJet p q X := by
  have h := upperNormPLaplaceJet_le_zero p (-q) (-X)
  have h0 : upperNormPLaplaceJet p 0 (-X) = -lowerNormPLaplaceJet p 0 X := by
    simpa only [neg_zero] using upperNormPLaplaceJet_neg p 0 X
  rw [upperNormPLaplaceJet_neg, h0] at h; linarith

/-- Limit of `normPLaplaceJet p q X` as `p → ⊤` in `ℝ≥0∞`. -/
theorem tendsto_normPLaplaceJet_top (q : E) (X : E →L[ℝ] E) :
    Tendsto (fun p : ℝ≥0∞ ↦ normPLaplaceJet p q X) (𝓝 ⊤) (𝓝 (normPLaplaceJet ⊤ q X)) := by
  classical
  set a : ℝ := if q = 0 then 0 else ⟪X q, q⟫_ℝ / ‖q‖ ^ 2
  set t : ℝ := LinearMap.trace ℝ E X.toLinearMap
  have h_inv : Tendsto (fun p : ℝ≥0∞ ↦ 1 / p.toReal) (𝓝 ⊤) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [ENNReal.tendsto_nhds_top_iff_nat.mp tendsto_id (n + 1)] with p hp
    rcases eq_or_ne p ⊤ with rfl | hp_top; · simpa [Real.dist_eq] using hε
    have hgt : ((n : ℝ) + 1) < p.toReal := by
      have h1 := ENNReal.toReal_strict_mono hp_top (by simpa using hp : ((n + 1 : ℕ) : ℝ≥0∞) < p)
      rwa [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at h1
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr (lt_trans (by positivity) hgt))]
    exact (one_div_lt_one_div_of_lt (by positivity) hgt).trans hn
  have hlin : Tendsto (fun p : ℝ≥0∞ ↦ a + (1 / p.toReal) * (t - 2 * a)) (𝓝 ⊤) (𝓝 a) := by
    simpa using tendsto_const_nhds.add (h_inv.mul tendsto_const_nhds)
  have hp_ne0 : ∀ᶠ p : ℝ≥0∞ in 𝓝 ⊤, p ≠ 0 :=
    (ENNReal.tendsto_nhds_top_iff_nat.mp tendsto_id 1).mono fun p hp h0 ↦ by simp [h0] at hp
  rw [normPLaplaceJet_def]; simp only [↓reduceIte]
  change Tendsto (fun p : ℝ≥0∞ ↦ normPLaplaceJet p q X) (𝓝 ⊤) (𝓝 a)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlin ε hε, hp_ne0] with p hp hp0
  rw [normPLaplaceJet_def]; by_cases hp_top : p = ⊤
  · subst hp_top; simpa [a, Real.dist_eq] using hε
  · have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp_top).ne'
    have heq : ((p.toReal - 2) / p.toReal) * a + (1 / p.toReal) * t =
        a + (1 / p.toReal) * (t - 2 * a) := by field_simp [hpr]; ring
    have ha : @ite _ (q = 0) (Classical.propDecidable _) 0 (⟪X q, q⟫_ℝ / ‖q‖ ^ 2) = a := rfl
    simp only [hp_top, ↓reduceIte]; change dist (((p.toReal - 2) / p.toReal) *
      @ite _ (q = 0) (Classical.propDecidable _) 0 (⟪X q, q⟫_ℝ / ‖q‖ ^ 2) +
        1 / p.toReal * t) a < ε
    rw [ha, heq]; exact hp

private lemma trace_conj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (X : E →L[ℝ] E) :
    LinearMap.trace ℝ E ((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)).toLinearMap =
      LinearMap.trace ℝ E X.toLinearMap := by
  change LinearMap.trace ℝ E ((T.symm : E →L[ℝ] E).toLinearMap *
    (X.toLinearMap * (T : E →L[ℝ] E).toLinearMap)) = _
  rw [LinearMap.trace_mul_comm, mul_assoc]
  have hTT : (T : E →L[ℝ] E).toLinearMap * (T.symm : E →L[ℝ] E).toLinearMap = 1 := by
    ext v; simp
  rw [hTT, mul_one]

/-- Linear-isometry conjugation invariance of the jet operators. -/
theorem normPLaplaceJet_conj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (p : ℝ≥0∞) (q : E)
    (X : E →L[ℝ] E) :
    normPLaplaceJet p (T.symm q) ((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) =
      normPLaplaceJet p q X := by
  classical rw [normPLaplaceJet_def, normPLaplaceJet_def, trace_conj_linearIsometryEquiv]
  have hray : ⟪((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) (T.symm q),
        T.symm q⟫_ℝ / ‖T.symm q‖ ^ 2 = ⟪X q, q⟫_ℝ / ‖q‖ ^ 2 := by
    simp [LinearIsometryEquiv.inner_map_eq_flip]
  by_cases hp : p = ⊤ <;> by_cases hqz : q = 0
  · simp [hp, hqz]
  · simp [hp, hqz, T.symm.map_eq_zero_iff]
  · simp [hp, hqz]
  · simp only [hp, hqz, T.symm.map_eq_zero_iff, ↓reduceIte]; rw [hray]

theorem upperNormPLaplaceJet_conj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (p : ℝ≥0∞) (q : E)
    (X : E →L[ℝ] E) :
    upperNormPLaplaceJet p (T.symm q) ((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) =
      upperNormPLaplaceJet p q X := by
  classical by_cases hq : q = 0
  · subst hq; rw [map_zero, upperNormPLaplaceJet_def, upperNormPLaplaceJet_def]
    simp only [↓reduceIte]
    rw [symmMinEigenvalue_conj_linearIsometryEquiv, symmMaxEigenvalue_conj_linearIsometryEquiv,
      trace_conj_linearIsometryEquiv]
  · rw [upperNormPLaplaceJet_of_ne_zero p (mt T.symm.map_eq_zero_iff.mp hq),
      upperNormPLaplaceJet_of_ne_zero p hq, normPLaplaceJet_conj_linearIsometryEquiv]

theorem lowerNormPLaplaceJet_conj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (p : ℝ≥0∞) (q : E)
    (X : E →L[ℝ] E) :
    lowerNormPLaplaceJet p (T.symm q) ((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) =
      lowerNormPLaplaceJet p q X := by
  have h := upperNormPLaplaceJet_conj_linearIsometryEquiv T p (-q) (-X)
  have heq : (T.symm : E →L[ℝ] E) ∘L (-X) ∘L (T : E →L[ℝ] E) =
      -((T.symm : E →L[ℝ] E) ∘L X ∘L (T : E →L[ℝ] E)) := by ext v; simp
  rw [map_neg, heq, upperNormPLaplaceJet_neg, upperNormPLaplaceJet_neg] at h; linarith

end JetOperatorsGeneral

section DifferentialOperatorsComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normalized $p$-Laplace differential operator and its upper/lower envelopes on `φ : E → ℝ`. -/
def normPLaplacian (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) : ℝ :=
  normPLaplaceJet p (∇ φ x₀) (hessianOperator φ x₀)

/-- Upper semicontinuous normalized $p$-Laplace differential operator on `φ : E → ℝ`. -/
def upperNormPLaplacian (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) : ℝ :=
  upperNormPLaplaceJet p (∇ φ x₀) (hessianOperator φ x₀)

/-- Lower semicontinuous normalized $p$-Laplace differential operator on `φ : E → ℝ`. -/
def lowerNormPLaplacian (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) : ℝ :=
  lowerNormPLaplaceJet p (∇ φ x₀) (hessianOperator φ x₀)

theorem normPLaplacian_def (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) :
    normPLaplacian p φ x₀ = normPLaplaceJet p (∇ φ x₀) (hessianOperator φ x₀) := by
  rw [normPLaplacian]

theorem upperNormPLaplacian_def (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) :
    upperNormPLaplacian p φ x₀ = upperNormPLaplaceJet p (∇ φ x₀) (hessianOperator φ x₀) := by
  rw [upperNormPLaplacian]

theorem lowerNormPLaplacian_def (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) :
    lowerNormPLaplacian p φ x₀ = lowerNormPLaplaceJet p (∇ φ x₀) (hessianOperator φ x₀) := by
  rw [lowerNormPLaplacian]

theorem upperNormPLaplacian_of_gradient_ne_zero (p : ℝ≥0∞) {φ : E → ℝ} {x₀ : E}
    (hgrad : ∇ φ x₀ ≠ 0) : upperNormPLaplacian p φ x₀ = normPLaplacian p φ x₀ := by
  rw [upperNormPLaplacian_def, normPLaplacian_def, upperNormPLaplaceJet_of_ne_zero p hgrad]

theorem lowerNormPLaplacian_of_gradient_ne_zero (p : ℝ≥0∞) {φ : E → ℝ} {x₀ : E}
    (hgrad : ∇ φ x₀ ≠ 0) : lowerNormPLaplacian p φ x₀ = normPLaplacian p φ x₀ := by
  rw [lowerNormPLaplacian_def, normPLaplacian_def, lowerNormPLaplaceJet_of_ne_zero p hgrad]

private lemma p_toReal_ne_zero {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) : p.toReal ≠ 0 :=
  (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top).ne'

/-- Bridges for `normPLaplacian`: $\infty$-Laplacian, convex decomposition, and $p \to \infty$. -/
theorem normPLaplacian_top_eq (φ : E → ℝ) (x₀ : E) :
    normPLaplacian ⊤ φ x₀ = ‖∇ φ x₀‖ ^ (-2 : ℝ) * infinityLaplacian φ x₀ := by
  classical rw [normPLaplacian_def, normPLaplaceJet_def, infinityLaplacian_def]
  by_cases hg : ∇ φ x₀ = 0; · simp [hg]
  · simp [hg, Real.rpow_neg (norm_nonneg _), div_eq_inv_mul]

theorem normPLaplacian_top_eq_div {φ : E → ℝ} {x₀ : E} (hgrad : ∇ φ x₀ ≠ 0) :
    normPLaplacian ⊤ φ x₀ = ⟪hessianOperator φ x₀ (∇ φ x₀), ∇ φ x₀⟫_ℝ / ‖∇ φ x₀‖ ^ 2 := by
  classical rw [normPLaplacian_def, normPLaplaceJet_def]; simp [hgrad]

theorem normPLaplacian_eq_convex_comb {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : E → ℝ) (x₀ : E) :
    normPLaplacian p φ x₀ =
      ((p.toReal - 1) / p.toReal) * normPLaplacian ⊤ φ x₀ +
        (1 / p.toReal) * normPLaplacian 1 φ x₀ := by
  classical have hpr : p.toReal ≠ 0 := p_toReal_ne_zero hp1 hp_top
  rw [normPLaplacian_def, normPLaplacian_def, normPLaplacian_def,
    normPLaplaceJet_def, normPLaplaceJet_def, normPLaplaceJet_def]
  simp only [hp_top, ↓reduceIte, (by norm_num : (1 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_one]
  field_simp [hpr]; ring

theorem tendsto_normPLaplacian_top (φ : E → ℝ) (x₀ : E) :
    Tendsto (fun p : ℝ≥0∞ ↦ normPLaplacian p φ x₀) (𝓝 ⊤) (𝓝 (normPLaplacian ⊤ φ x₀)) := by
  simp only [normPLaplacian_def]; exact tendsto_normPLaplaceJet_top (∇ φ x₀) (hessianOperator φ x₀)

private lemma hessianOperator_neg' (φ : E → ℝ) (x₀ : E) :
    hessianOperator (-φ) x₀ = -hessianOperator φ x₀ := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]

private lemma hessianOperator_add_const' (φ : E → ℝ) (c : ℝ) (x₀ : E) :
    hessianOperator (fun y ↦ φ y + c) x₀ = hessianOperator φ x₀ := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun y ↦ φ y + c) = ∇ φ from funext fun _ ↦ by simp [gradient, fderiv_add_const]]

private lemma hessianOperator_const_smul' (c : ℝ) (φ : E → ℝ) (x₀ : E) :
    hessianOperator (c • φ) x₀ = c • hessianOperator φ x₀ := by
  have hgrad : ∇ (c • φ) = c • ∇ φ := funext fun y ↦ by
    simpa [RCLike.conj_to_real] using TauCeti.gradient_const_smul (f := φ) (x := y) c
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (E := E) (F := E) (R := ℝ) (f := ∇ φ) c) x₀

@[simp, grind =]
theorem upperNormPLaplacian_neg (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) :
    upperNormPLaplacian p (-φ) x₀ = -lowerNormPLaplacian p φ x₀ := by
  rw [upperNormPLaplacian_def, lowerNormPLaplacian_def, TauCeti.gradient_neg, hessianOperator_neg',
    upperNormPLaplaceJet_neg]

@[simp, grind =]
theorem lowerNormPLaplacian_neg (p : ℝ≥0∞) (φ : E → ℝ) (x₀ : E) :
    lowerNormPLaplacian p (-φ) x₀ = -upperNormPLaplacian p φ x₀ := by
  rw [lowerNormPLaplacian_def, upperNormPLaplacian_def, TauCeti.gradient_neg, hessianOperator_neg',
    lowerNormPLaplaceJet_neg]

@[simp]
theorem normPLaplacian_add_const (p : ℝ≥0∞) (φ : E → ℝ) (c : ℝ) (x₀ : E) :
    normPLaplacian p (fun y ↦ φ y + c) x₀ = normPLaplacian p φ x₀ := by
  rw [normPLaplacian_def, normPLaplacian_def, show ∇ (fun y ↦ φ y + c) x₀ = ∇ φ x₀ by
    simp [gradient, fderiv_add_const], hessianOperator_add_const']

@[simp]
theorem upperNormPLaplacian_add_const (p : ℝ≥0∞) (φ : E → ℝ) (c : ℝ) (x₀ : E) :
    upperNormPLaplacian p (fun y ↦ φ y + c) x₀ = upperNormPLaplacian p φ x₀ := by
  rw [upperNormPLaplacian_def, upperNormPLaplacian_def, show ∇ (fun y ↦ φ y + c) x₀ = ∇ φ x₀ by
    simp [gradient, fderiv_add_const], hessianOperator_add_const']

@[simp]
theorem lowerNormPLaplacian_add_const (p : ℝ≥0∞) (φ : E → ℝ) (c : ℝ) (x₀ : E) :
    lowerNormPLaplacian p (fun y ↦ φ y + c) x₀ = lowerNormPLaplacian p φ x₀ := by
  rw [lowerNormPLaplacian_def, lowerNormPLaplacian_def, show ∇ (fun y ↦ φ y + c) x₀ = ∇ φ x₀ by
    simp [gradient, fderiv_add_const], hessianOperator_add_const']

@[simp]
theorem upperNormPLaplacian_const (p : ℝ≥0∞) (c : ℝ) (x₀ : E) :
    upperNormPLaplacian p (fun _ : E ↦ c) x₀ = 0 := by
  classical
  have hg : ∇ (fun _ : E ↦ c) x₀ = 0 := by simp [gradient]
  have hh : hessianOperator (fun _ : E ↦ c) x₀ = 0 := by
    rw [← TauCeti.fderiv_gradient, show ∇ (fun _ : E ↦ c) = fun _ ↦ 0 from funext fun _ ↦ by
      simp [gradient]]; simp
  rw [upperNormPLaplacian_def, upperNormPLaplaceJet_def, hg, hh]
  by_cases hp : p = ⊤ <;> by_cases hp2 : p ≤ 2 <;> simp [hp, hp2]

@[simp]
theorem lowerNormPLaplacian_const (p : ℝ≥0∞) (c : ℝ) (x₀ : E) :
    lowerNormPLaplacian p (fun _ : E ↦ c) x₀ = 0 := by
  have h := upperNormPLaplacian_neg p (fun _ : E ↦ c) x₀
  change upperNormPLaplacian p (fun _ : E ↦ -c) x₀ = -lowerNormPLaplacian p (fun _ : E ↦ c) x₀ at h
  rw [upperNormPLaplacian_const] at h; linarith

theorem upperNormPLaplacian_smul_of_pos (p : ℝ≥0∞) {c : ℝ} (hc : 0 < c) (φ : E → ℝ) (x₀ : E) :
    upperNormPLaplacian p (c • φ) x₀ = c * upperNormPLaplacian p φ x₀ := by
  have hgrad : ∇ (c • φ) x₀ = c • ∇ φ x₀ := by
    simpa [RCLike.conj_to_real] using TauCeti.gradient_const_smul (f := φ) (x := x₀) c
  rw [upperNormPLaplacian_def, upperNormPLaplacian_def, hgrad, hessianOperator_const_smul',
    upperNormPLaplaceJet_smul_of_pos p hc]

theorem lowerNormPLaplacian_smul_of_pos (p : ℝ≥0∞) {c : ℝ} (hc : 0 < c) (φ : E → ℝ) (x₀ : E) :
    lowerNormPLaplacian p (c • φ) x₀ = c * lowerNormPLaplacian p φ x₀ := by
  have h := upperNormPLaplacian_smul_of_pos p hc (-φ) x₀
  rw [smul_neg, upperNormPLaplacian_neg, upperNormPLaplacian_neg] at h; linarith

private lemma hessianOperator_comp_linearIsometryEquiv_right (T : E ≃ₗᵢ[ℝ] E) (φ : E → ℝ)
    (x₀ : E) :
    hessianOperator (φ ∘ T) x₀ =
      (T.symm : E →L[ℝ] E) ∘L hessianOperator φ (T x₀) ∘L (T : E →L[ℝ] E) := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hgrad : ∇ (φ ∘ T) =
      ⇑T.symm.toContinuousLinearEquiv ∘ (fun y ↦ ∇ φ (T.toContinuousLinearEquiv y)) :=
    funext fun y ↦ TauCeti.gradient_comp_linearIsometryEquiv_right T φ y
  rw [hgrad, T.symm.toContinuousLinearEquiv.comp_fderiv]
  exact congrArg ((T.symm : E →L[ℝ] E).comp)
    (ContinuousLinearEquiv.comp_right_fderiv (f := ∇ φ) T.toContinuousLinearEquiv)

theorem upperNormPLaplacian_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (p : ℝ≥0∞) (φ : E → ℝ)
    (x₀ : E) :
    upperNormPLaplacian p (φ ∘ T) x₀ = upperNormPLaplacian p φ (T x₀) := by
  rw [upperNormPLaplacian_def, upperNormPLaplacian_def,
    TauCeti.gradient_comp_linearIsometryEquiv_right T φ x₀,
    hessianOperator_comp_linearIsometryEquiv_right T φ x₀,
    upperNormPLaplaceJet_conj_linearIsometryEquiv]

theorem lowerNormPLaplacian_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (p : ℝ≥0∞) (φ : E → ℝ)
    (x₀ : E) :
    lowerNormPLaplacian p (φ ∘ T) x₀ = lowerNormPLaplacian p φ (T x₀) := by
  rw [lowerNormPLaplacian_def, lowerNormPLaplacian_def,
    TauCeti.gradient_comp_linearIsometryEquiv_right T φ x₀,
    hessianOperator_comp_linearIsometryEquiv_right T φ x₀,
    lowerNormPLaplaceJet_conj_linearIsometryEquiv]

end DifferentialOperatorsComplete

section JetOperatorsFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma zero_jet_eigenvalue_sum_aux {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) (i₀ : Fin (Module.finrank ℝ E)) :
    ((p.toReal - 2) / p.toReal) * sortedSymmEigenvalues hX i₀ +
        (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap =
      ((p.toReal - 1) / p.toReal) * sortedSymmEigenvalues hX i₀ +
        (1 / p.toReal) * ∑ i ∈ Finset.univ.erase i₀, sortedSymmEigenvalues hX i := by
  have hpr := p_toReal_ne_zero hp1 hp_top
  rw [← sum_sortedSymmEigenvalues hX,
    ← Finset.add_sum_erase Finset.univ (sortedSymmEigenvalues hX) (Finset.mem_univ i₀)]
  field_simp [hpr]; ring

/-- Sorted-eigenvalue sum formulas at `q = 0` for `1 ≤ p ≤ 2`, `2 < p < ⊤`, and `p = ⊤`. -/
theorem upperNormPLaplaceJet_zero_of_le_two {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) (hn : 0 < Module.finrank ℝ E) :
    upperNormPLaplaceJet p 0 X =
      ((p.toReal - 1) / p.toReal) * sortedSymmEigenvalues hX ⟨0, hn⟩ +
        (1 / p.toReal) * ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, sortedSymmEigenvalues hX i := by
  classical have hp_top : p ≠ ⊤ := (hp2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  rw [upperNormPLaplaceJet_def]
  simp only [hp_top, hp2, ↓reduceIte, ← sortedSymmEigenvalues_zero hX hn]
  exact zero_jet_eigenvalue_sum_aux hp1 hp_top hX ⟨0, hn⟩

theorem lowerNormPLaplaceJet_zero_of_le_two {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) (hn : 0 < Module.finrank ℝ E) :
    lowerNormPLaplaceJet p 0 X =
      ((p.toReal - 1) / p.toReal) *
          sortedSymmEigenvalues hX ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ +
        (1 / p.toReal) *
          ∑ i ∈ Finset.univ.erase ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩,
            sortedSymmEigenvalues hX i := by
  classical have hp_top : p ≠ ⊤ := (hp2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  rw [lowerNormPLaplaceJet_def]
  simp only [hp_top, hp2, ↓reduceIte, ← sortedSymmEigenvalues_last hX hn]
  exact zero_jet_eigenvalue_sum_aux hp1 hp_top hX _

theorem upperNormPLaplaceJet_zero_of_two_lt {p : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ⊤)
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) (hn : 0 < Module.finrank ℝ E) :
    upperNormPLaplaceJet p 0 X =
      ((p.toReal - 1) / p.toReal) *
          sortedSymmEigenvalues hX ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ +
        (1 / p.toReal) *
          ∑ i ∈ Finset.univ.erase ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩,
            sortedSymmEigenvalues hX i := by
  classical rw [upperNormPLaplaceJet_def]
  simp only [hp_top, hp2.not_ge, ↓reduceIte, ← sortedSymmEigenvalues_last hX hn]
  exact zero_jet_eigenvalue_sum_aux (le_trans (by norm_num) hp2.le) hp_top hX _

theorem lowerNormPLaplaceJet_zero_of_two_lt {p : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ⊤)
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) (hn : 0 < Module.finrank ℝ E) :
    lowerNormPLaplaceJet p 0 X =
      ((p.toReal - 1) / p.toReal) * sortedSymmEigenvalues hX ⟨0, hn⟩ +
        (1 / p.toReal) * ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, sortedSymmEigenvalues hX i := by
  classical rw [lowerNormPLaplaceJet_def]
  simp only [hp_top, hp2.not_ge, ↓reduceIte, ← sortedSymmEigenvalues_zero hX hn]
  exact zero_jet_eigenvalue_sum_aux (le_trans (by norm_num) hp2.le) hp_top hX ⟨0, hn⟩

theorem upperNormPLaplaceJet_zero_top {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (hn : 0 < Module.finrank ℝ E) :
    upperNormPLaplaceJet ⊤ 0 X =
      sortedSymmEigenvalues hX ⟨Module.finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  classical rw [upperNormPLaplaceJet_def]; simp [sortedSymmEigenvalues_last hX hn]

theorem lowerNormPLaplaceJet_zero_top {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (hn : 0 < Module.finrank ℝ E) :
    lowerNormPLaplaceJet ⊤ 0 X = sortedSymmEigenvalues hX ⟨0, hn⟩ := by
  classical rw [lowerNormPLaplaceJet_def]; simp [sortedSymmEigenvalues_zero hX hn]

/-- Bridge between `normPLaplacian`, `classicalPLaplacian`, and divergence of
`‖∇ φ‖ ^ (p.toReal - 2) • ∇ φ` away from critical points for `1 ≤ p < ∞`. -/
theorem normPLaplacian_eq_mul_classicalPLaplacian {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {φ : E → ℝ} {x₀ : E} (hgrad : ∇ φ x₀ ≠ 0) :
    normPLaplacian p φ x₀ =
      (1 / p.toReal) * ‖∇ φ x₀‖ ^ (2 - p.toReal) * classicalPLaplacian p.toReal φ x₀ := by
  classical
  have hpr := p_toReal_ne_zero hp1 hp_top; have hgn : 0 < ‖∇ φ x₀‖ := norm_pos_iff.mpr hgrad
  rw [normPLaplacian_def, normPLaplaceJet_def, classicalPLaplacian_eq_trace_add,
    infinityLaplacian_def]; simp only [hp_top, hgrad, ↓reduceIte]
  have hp2 : ‖∇ φ x₀‖ ^ (2 - p.toReal) * ‖∇ φ x₀‖ ^ (p.toReal - 2) = 1 := by
    rw [← Real.rpow_add hgn]; simp
  have hp4 : ‖∇ φ x₀‖ ^ (2 - p.toReal) * ‖∇ φ x₀‖ ^ (p.toReal - 4) = (‖∇ φ x₀‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hgn, show (2 - p.toReal) + (p.toReal - 4) = (-2 : ℝ) by ring,
      Real.rpow_neg hgn.le, Real.rpow_two]
  calc ((p.toReal - 2) / p.toReal) * (⟪hessianOperator φ x₀ (∇ φ x₀), ∇ φ x₀⟫_ℝ / ‖∇ φ x₀‖ ^ 2) +
        (1 / p.toReal) * LinearMap.trace ℝ E (hessianOperator φ x₀).toLinearMap
      = (1 / p.toReal) * (1 * LinearMap.trace ℝ E (hessianOperator φ x₀).toLinearMap +
          (p.toReal - 2) * (‖∇ φ x₀‖ ^ 2)⁻¹ * ⟪hessianOperator φ x₀ (∇ φ x₀), ∇ φ x₀⟫_ℝ) := by
          field_simp [hpr]; ring
    _ = _ := by rw [← hp2, ← hp4]; ring

theorem trace_fderiv_norm_rpow_smul_gradient {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) (hgrad : ∇ φ x₀ ≠ 0) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ ‖∇ φ y‖ ^ (p.toReal - 2) • ∇ φ y) x₀).toLinearMap =
      classicalPLaplacian p.toReal φ x₀ := by
  have _ := p_toReal_ne_zero hp1 hp_top; set g := ∇ φ; set H := hessianOperator φ x₀
  have hnorm_fd : HasFDerivAt (fun y : E ↦ ‖g y‖ ^ (p.toReal - 2))
      (((p.toReal - 2) * ‖g x₀‖ ^ (p.toReal - 4)) • ((innerSL ℝ (g x₀)).comp H)) x₀ := by
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (p.toReal - 2) hgrad).comp x₀
      hφ.hasFDerivAt_gradient).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      show p.toReal - 2 - 2 = p.toReal - 4 by ring, H]
  have hflux_fd := hnorm_fd.smul hφ.hasFDerivAt_gradient
  change HasFDerivAt (fun y ↦ ‖∇ φ y‖ ^ (p.toReal - 2) • ∇ φ y) _ x₀ at hflux_fd
  rw [hflux_fd.fderiv]
  have hlin : (‖g x₀‖ ^ (p.toReal - 2) • H +
      (((p.toReal - 2) * ‖g x₀‖ ^ (p.toReal - 4)) • ((innerSL ℝ (g x₀)).comp H)).smulRight
        (g x₀) : E →L[ℝ] E).toLinearMap =
      ‖g x₀‖ ^ (p.toReal - 2) • H.toLinearMap + ((p.toReal - 2) * ‖g x₀‖ ^ (p.toReal - 4)) •
        (((innerSL ℝ (g x₀)).comp H : E →L[ℝ] ℝ).toLinearMap.smulRight (g x₀)) := by
    ext v; simp [smul_smul]
  rw [hlin, map_add, map_smul, map_smul, LinearMap.trace_smulRight]
  simp only [smul_eq_mul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm (g x₀) (H (g x₀)),
    classicalPLaplacian_eq_trace_add, infinityLaplacian_def, g, H]

theorem normPLaplacian_eq_mul_trace_fderiv {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) (hgrad : ∇ φ x₀ ≠ 0) :
    normPLaplacian p φ x₀ =
      (1 / p.toReal) * ‖∇ φ x₀‖ ^ (2 - p.toReal) *
        LinearMap.trace ℝ E
          (fderiv ℝ (fun y ↦ ‖∇ φ y‖ ^ (p.toReal - 2) • ∇ φ y) x₀).toLinearMap := by
  rw [trace_fderiv_norm_rpow_smul_gradient hp1 hp_top hφ hgrad]
  exact normPLaplacian_eq_mul_classicalPLaplacian hp1 hp_top hgrad

private lemma inner_unit_le_trace_of_nonneg {Z : E →L[ℝ] E}
    (hZ : ∀ v : E, 0 ≤ ⟪Z v, v⟫_ℝ) {u : E} (hu : ‖u‖ = 1) :
    ⟪Z u, u⟫_ℝ ≤ LinearMap.trace ℝ E Z.toLinearMap := by
  classical let b := stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ
  let vfam : Fin (Module.finrank ℝ (ℝ ∙ u)ᗮ) ⊕ Unit → E := Sum.elim (fun i ↦ (b i : E)) (fun _ ↦ u)
  have hon : Orthonormal ℝ vfam := by
    rw [orthonormal_iff_ite]; rintro (i | _) (j | _)
    · simpa [vfam] using orthonormal_iff_ite.mp b.orthonormal i j
    · simp [vfam, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp
        (b i).property, real_inner_comm]
    · simp [vfam, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (b j).property]
    · simp [vfam, hu]
  have hsp : (Submodule.span ℝ (Set.range vfam))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_orthogonal] at hw
    have hwo : w ∈ (ℝ ∙ u)ᗮ := (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      (hw u (Submodule.subset_span ⟨Sum.inr (), rfl⟩))
    have hwz : (⟨w, hwo⟩ : (ℝ ∙ u)ᗮ) = 0 := by
      rw [← b.sum_repr ⟨w, hwo⟩]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbi := hw (b i : E) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      simp [OrthonormalBasis.repr_apply_apply, hbi]
    exact congrArg Subtype.val hwz
  let B := OrthonormalBasis.mkOfOrthogonalEqBot hon hsp
  rw [LinearMap.trace_eq_sum_inner Z.toLinearMap B, Fintype.sum_sum_type]
  have htan : 0 ≤ ∑ i, ⟪B (Sum.inl i), Z.toLinearMap (B (Sum.inl i))⟫_ℝ :=
    Finset.sum_nonneg fun i _ ↦ by rw [real_inner_comm]; exact hZ _
  have hrad : ∑ _u : Unit, ⟪B (Sum.inr _u), Z.toLinearMap (B (Sum.inr _u))⟫_ℝ = ⟪Z u, u⟫_ℝ := by
    simp [B, vfam, real_inner_comm]
  linarith

private lemma normPLaplaceJet_mono {p : ℝ≥0∞} (hp1 : 1 ≤ p) (q : E) {X Y : E →L[ℝ] E}
    (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    normPLaplaceJet p q X ≤ normPLaplaceJet p q Y := by
  classical
  have hZ : ∀ v : E, 0 ≤ ⟪(Y - X) v, v⟫_ℝ := fun v ↦ by
    simp only [sub_apply, inner_sub_left]; linarith [hXY v]
  by_cases hq : q = 0
  · subst hq; by_cases hp_top : p = ⊤; · simp [normPLaplaceJet_def, hp_top]
    have _ := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
    rw [normPLaplaceJet_def, normPLaplaceJet_def]
    simp only [hp_top, ↓reduceIte, mul_zero, zero_add]
    have htr : LinearMap.trace ℝ E X.toLinearMap ≤ LinearMap.trace ℝ E Y.toLinearMap := by
      let b := stdOrthonormalBasis ℝ E
      rw [LinearMap.trace_eq_sum_inner X.toLinearMap b,
        LinearMap.trace_eq_sum_inner Y.toLinearMap b]
      exact Finset.sum_le_sum fun i _ ↦ by
        change ⟪b i, X (b i)⟫_ℝ ≤ ⟪b i, Y (b i)⟫_ℝ; simpa [real_inner_comm] using hXY (b i)
    exact mul_le_mul_of_nonneg_left htr (by positivity)
  · have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq; let u : E := ‖q‖⁻¹ • q
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnq.le), inv_mul_cancel₀ hnq.ne']
    have hray_eq : ∀ A : E →L[ℝ] E, ⟪A q, q⟫_ℝ / ‖q‖ ^ 2 = ⟪A u, u⟫_ℝ := fun A ↦ by
      simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp [hnq.ne']
    by_cases hp_top : p = ⊤; · simp [normPLaplaceJet_def, hp_top, hq, hray_eq, hXY u]
    have hp_pos := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
    have h1le : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    rw [normPLaplaceJet_def, normPLaplaceJet_def]; simp only [hp_top, hq, ↓reduceIte, hray_eq]
    rw [← sub_nonneg (a := _ + _)]
    have htr_sub : LinearMap.trace ℝ E (Y - X).toLinearMap =
        LinearMap.trace ℝ E Y.toLinearMap - LinearMap.trace ℝ E X.toLinearMap := by
      change LinearMap.trace ℝ E (Y.toLinearMap - X.toLinearMap) = _; rw [map_sub]
    have hid : ((p.toReal - 2) / p.toReal) * ⟪Y u, u⟫_ℝ +
          (1 / p.toReal) * LinearMap.trace ℝ E Y.toLinearMap -
        (((p.toReal - 2) / p.toReal) * ⟪X u, u⟫_ℝ +
          (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap) =
        ((p.toReal - 1) / p.toReal) * ⟪(Y - X) u, u⟫_ℝ +
          (1 / p.toReal) * (LinearMap.trace ℝ E (Y - X).toLinearMap - ⟪(Y - X) u, u⟫_ℝ) := by
      rw [htr_sub]; simp only [sub_apply, inner_sub_left]; field_simp [hp_pos.ne']; ring
    rw [hid]
    exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr h1le) hp_pos.le) (hZ u))
      (mul_nonneg (one_div_nonneg.mpr hp_pos.le)
        (sub_nonneg.mpr (inner_unit_le_trace_of_nonneg hZ hu_norm)))

private lemma upperNormPLaplaceJet_zero_mono_aux {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {X Y : E →L[ℝ] E} (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) {v : E}
    (hv : v ∈ Metric.sphere (0 : E) 1) (heq : upperNormPLaplaceJet p 0 X = normPLaplaceJet p v X) :
    upperNormPLaplaceJet p 0 X ≤ upperNormPLaplaceJet p 0 Y := by
  have hv0 : v ≠ 0 := by intro hz; rw [hz, Metric.mem_sphere, dist_self] at hv; norm_num at hv
  rw [heq]; calc normPLaplaceJet p v X ≤ normPLaplaceJet p v Y := normPLaplaceJet_mono hp1 v hXY
    _ = upperNormPLaplaceJet p v Y := (upperNormPLaplaceJet_of_ne_zero p hv0 Y).symm
    _ ≤ upperNormPLaplaceJet p 0 Y := upperNormPLaplaceJet_le_zero p v Y

/-- Loewner monotonicity of `upperNormPLaplaceJet` and `lowerNormPLaplaceJet` for `1 ≤ p`. -/
theorem upperNormPLaplaceJet_mono [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (q : E)
    {X Y : E →L[ℝ] E} (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    upperNormPLaplaceJet p q X ≤ upperNormPLaplaceJet p q Y := by
  classical by_cases hq : q = 0
  · subst hq; by_cases hp_top : p = ⊤
    · rw [upperNormPLaplaceJet_def, upperNormPLaplaceJet_def]
      simp [hp_top, (symmEigenvalues_le_of_loewner hXY).2]
    · by_cases hp2 : p ≤ 2
      · obtain ⟨v, hv, hveq⟩ := exists_mem_sphere_inner_eq_symmMinEigenvalue X
        have hv0 : v ≠ 0 := by intro hz; rw [hz, Metric.mem_sphere, dist_self] at hv; norm_num at hv
        have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
        refine upperNormPLaplaceJet_zero_mono_aux hp1 hXY hv ?_
        rw [upperNormPLaplaceJet_def]; simp only [hp_top, hp2, ↓reduceIte]
        rw [normPLaplaceJet_def]; simp only [hp_top, hv0, ↓reduceIte, hveq, hv1, one_pow, div_one]
      · obtain ⟨v, hv, hveq⟩ := exists_mem_sphere_inner_eq_symmMaxEigenvalue X
        have hv0 : v ≠ 0 := by intro hz; rw [hz, Metric.mem_sphere, dist_self] at hv; norm_num at hv
        have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
        refine upperNormPLaplaceJet_zero_mono_aux hp1 hXY hv ?_
        rw [upperNormPLaplaceJet_def]; simp only [hp_top, hp2, ↓reduceIte]
        rw [normPLaplaceJet_def]; simp only [hp_top, hv0, ↓reduceIte, hveq, hv1, one_pow, div_one]
  · rw [upperNormPLaplaceJet_of_ne_zero p hq, upperNormPLaplaceJet_of_ne_zero p hq]
    exact normPLaplaceJet_mono hp1 q hXY

theorem lowerNormPLaplaceJet_mono [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (q : E)
    {X Y : E →L[ℝ] E} (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    lowerNormPLaplaceJet p q X ≤ lowerNormPLaplaceJet p q Y := by
  have h := upperNormPLaplaceJet_mono hp1 (-q) (X := -Y) (Y := -X) fun v ↦ by
    simp only [neg_apply, inner_neg_left]; linarith [hXY v]
  rw [upperNormPLaplaceJet_neg, upperNormPLaplaceJet_neg] at h; linarith

/-- Continuity of `normPLaplaceJet` away from `q = 0`, and continuity in `X` of the envelopes. -/
theorem continuousAt_normPLaplaceJet (p : ℝ≥0∞) {q₀ : E} (hq₀ : q₀ ≠ 0) (X₀ : E →L[ℝ] E) :
    ContinuousAt (fun z : E × (E →L[ℝ] E) ↦ normPLaplaceJet p z.1 z.2) (q₀, X₀) := by
  classical let b := stdOrthonormalBasis ℝ E
  have hray : ContinuousAt (fun z : E × (E →L[ℝ] E) ↦ ⟪z.2 z.1, z.1⟫_ℝ / ‖z.1‖ ^ 2) (q₀, X₀) :=
    (((continuous_snd.clm_apply continuous_fst).inner continuous_fst).continuousAt).div
      (continuous_fst.norm.pow 2).continuousAt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀))
  have htr : ContinuousAt (fun z : E × (E →L[ℝ] E) ↦ LinearMap.trace ℝ E z.2.toLinearMap)
      (q₀, X₀) := by
    rw [show (fun z : E × (E →L[ℝ] E) ↦ LinearMap.trace ℝ E z.2.toLinearMap) =
        fun z ↦ ∑ i, ⟪b i, z.2 (b i)⟫_ℝ from
      funext fun z ↦ LinearMap.trace_eq_sum_inner z.2.toLinearMap b]
    exact Continuous.continuousAt (by fun_prop)
  have hev : ∀ᶠ z : E × (E →L[ℝ] E) in 𝓝 (q₀, X₀), z.1 ≠ 0 :=
    (isOpen_ne.preimage continuous_fst).mem_nhds hq₀
  by_cases hp : p = ⊤
  · exact hray.congr (hev.mono fun z hz ↦ by
      change _ = normPLaplaceJet p z.1 z.2; rw [normPLaplaceJet_def]; simp [hp, hz])
  · exact ((continuousAt_const (y := (p.toReal - 2) / p.toReal)).mul hray |>.add
      ((continuousAt_const (y := 1 / p.toReal)).mul htr)).congr (hev.mono fun z hz ↦ by
      change _ = normPLaplaceJet p z.1 z.2; rw [normPLaplaceJet_def]; simp [hp, hz])

theorem continuous_upperNormPLaplaceJet_snd (p : ℝ≥0∞) (q : E) :
    Continuous (fun X : E →L[ℝ] E ↦ upperNormPLaplaceJet p q X) := by
  classical by_cases hq : q = 0
  · subst hq; let b := stdOrthonormalBasis ℝ E
    have htr : Continuous (fun X : E →L[ℝ] E ↦ LinearMap.trace ℝ E X.toLinearMap) := by
      rw [show (fun X : E →L[ℝ] E ↦ LinearMap.trace ℝ E X.toLinearMap) =
          fun X ↦ ∑ i, ⟪b i, X (b i)⟫_ℝ from
        funext fun X ↦ LinearMap.trace_eq_sum_inner X.toLinearMap b]; fun_prop
    have heq : (fun X : E →L[ℝ] E ↦ upperNormPLaplaceJet p 0 X) =
        if p = ⊤ then symmMaxEigenvalue
        else if p ≤ 2 then fun X ↦ ((p.toReal - 2) / p.toReal) * symmMinEigenvalue X +
          (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap
        else fun X ↦ ((p.toReal - 2) / p.toReal) * symmMaxEigenvalue X +
          (1 / p.toReal) * LinearMap.trace ℝ E X.toLinearMap := by
      funext X; rw [upperNormPLaplaceJet_def]; split_ifs <;> simp_all
    rw [heq]; split_ifs
    · exact continuous_symmMaxEigenvalue
    · exact (continuous_const.mul continuous_symmMinEigenvalue).add (continuous_const.mul htr)
    · exact (continuous_const.mul continuous_symmMaxEigenvalue).add (continuous_const.mul htr)
  · rw [continuous_iff_continuousAt]; intro X₀
    rw [show (fun X : E →L[ℝ] E ↦ upperNormPLaplaceJet p q X) =
        fun X ↦ normPLaplaceJet p q X from funext fun X ↦ upperNormPLaplaceJet_of_ne_zero p hq X]
    exact (continuousAt_normPLaplaceJet p hq X₀).comp (continuousAt_const.prodMk continuousAt_id)

theorem continuous_lowerNormPLaplaceJet_snd (p : ℝ≥0∞) (q : E) :
    Continuous (fun X : E →L[ℝ] E ↦ lowerNormPLaplaceJet p q X) := by
  rw [show (fun X : E →L[ℝ] E ↦ lowerNormPLaplaceJet p q X) =
      fun X ↦ -upperNormPLaplaceJet p (-q) (-X) from
    funext fun X ↦ by rw [upperNormPLaplaceJet_neg]; ring]
  exact ((continuous_upperNormPLaplaceJet_snd p (-q)).comp continuous_neg).neg

end JetOperatorsFiniteDim

end TauCeti.PDE
