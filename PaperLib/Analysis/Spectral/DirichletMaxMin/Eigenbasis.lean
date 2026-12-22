/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
public import PaperLib.Analysis.StokesOseenExterior.BoxIntegralRepresentation
public import PaperLib.Geometry.Convex.DifferenceBody

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Set.Card
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Eigenbasis Spectral Characterization, Box Enumeration, and Domain Symmetries

Eigenbasis characterization of the variational max-min Dirichlet eigenvalues
`TauCeti.PDE.dirichletVariationalEigenvalue`, monotone enumeration and pigeonhole eigenvalue
bounds on open coordinate boxes `TauCeti.PDE.openBox`, closed coordinate boxes
`TauCeti.PDE.closedBox`, and scaling, translation, and coordinate-permutation invariance of
variational Dirichlet eigenvalues.

## Main declarations

* `Spectral.mul_dirichletL2NormSq_le_dirichletEnergy_of_ortho`,
  `Spectral.dirichletVariationalEigenvalue_eq_of_hilbertBasis`: Bessel–Parseval orthogonal
  complement lower bound and identification `λ_{k+1}(Ω) = κ_k` for any `L²(Ω)`-orthonormal
  weak Dirichlet eigenbasis with nondecreasing eigenvalues.
* `Spectral.exists_monotone_equiv_openBoxDirichletEigenvalue`,
  `Spectral.dirichletVariationalEigenvalue_openBox_eq_of_monotone`: monotone `ℕ`-enumeration
  of `openBoxDirichletEigenvalue a b` and identification with `dirichletVariationalEigenvalue`
  for every nondecreasing enumeration.
* `Spectral.dirichletVariationalEigenvalue_openBox_le_of_finset`,
  `Spectral.dirichletVariationalEigenvalue_openBox_le_sup'`,
  `Spectral.lt_dirichletVariationalEigenvalue_openBox_of_finset`,
  `Spectral.le_dirichletVariationalEigenvalue_openBox_of_finset`: finite-set pigeonhole
  upper and lower bounds on box Dirichlet eigenvalues.
* `Spectral.isCompact_closedBox`, `Spectral.convex_closedBox`,
  `Spectral.nonempty_closedBox_iff`, `Spectral.opensInterior_closedBox_eq`,
  `Spectral.isConvexBody_closedBox`, `Spectral.closedBox_add_closedBox`,
  `Spectral.smul_closedBox_of_nonneg`: convexity, compactness, interior, convex-body structure,
  and Minkowski operations on canonical `TauCeti.PDE.closedBox`.
* `Spectral.scaledOpen`, `Spectral.scaledOpen_def`, `Spectral.coe_scaledOpen`,
  `Spectral.mem_scaledOpen_iff`, `Spectral.coe_scaledOpen_eq_smul`,
  `Spectral.opensInterior_smul`, `Spectral.dirichletVariationalEigenvalue_scaledOpen`,
  `Spectral.dirichletVariationalEigenvalue_interior_smul`: dilation of open sets and
  `t⁻²` homogeneity of variational Dirichlet eigenvalues.
* `Spectral.translatedOpen`, `Spectral.translatedOpen_def`, `Spectral.coe_translatedOpen`,
  `Spectral.mem_translatedOpen_iff`, `Spectral.opensInterior_vadd`,
  `Spectral.dirichletVariationalEigenvalue_translatedOpen`,
  `Spectral.dirichletVariationalEigenvalue_interior_vadd`: translation of open sets and
  translation invariance of variational Dirichlet eigenvalues.
* `Spectral.permOpen`, `Spectral.permOpen_def`, `Spectral.coe_permOpen`,
  `Spectral.mem_permOpen_iff`, `Spectral.permOpen_openBox`,
  `Spectral.permOpen_symm_openBox`, `Spectral.dirichletVariationalEigenvalue_permOpen`,
  `Spectral.dirichletVariationalEigenvalue_openBox_comp_equiv`: coordinate permutation of
  open sets and permutation invariance of variational Dirichlet eigenvalues.

## References

* Trí Minh Lê, Khai-Hoan Nguyen-Dang, *Impossibility of a nontrivial Brunn--Minkowski inequality
  for higher Dirichlet eigenvalue*, arXiv:2607.04418 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open Filter _root_.MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise Real Topology

/-! ### Abstract Max-Min Helpers -/

section AbstractMaxMinHelpers

private def subspaceInf {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V → ℝ) (E : Submodule ℝ V) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R u = r}

private def maxMinVal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V → ℝ) (n : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ (F : V →ₗ[ℝ] (Fin (n - 1) → ℝ)),
    (LinearMap.ker F : Set V).Nontrivial ∧ subspaceInf R (LinearMap.ker F) = m}

private theorem subspaceRayleighInf_eq_subspaceInf {d : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (E : Submodule ℝ (W1p0 volume Omega 2)) :
    subspaceRayleighInf E = subspaceInf dirichletRayleighQuotient E := by
  rw [subspaceRayleighInf_def]; rfl

private theorem dirichletVariationalEigenvalue_eq_maxMinVal {d : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue Omega n =
      maxMinVal (dirichletRayleighQuotient (Omega := Omega)) n := by
  rw [dirichletVariationalEigenvalue_def]
  simp only [subspaceRayleighInf_eq_subspaceInf]
  rfl

private theorem maxMinVal_eq_of_bounds {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R : V → ℝ} (hR : ∀ u, 0 ≤ R u) {k : ℕ} {κ : ℝ}
    {L : Submodule ℝ V} [FiniteDimensional ℝ L] (hrank : Module.finrank ℝ L = k + 1)
    (hL : ∀ u ∈ L, u ≠ 0 → R u ≤ κ)
    (F : V →ₗ[ℝ] (Fin k → ℝ)) (hker : (LinearMap.ker F : Set V).Nontrivial)
    (hF : ∀ v ∈ LinearMap.ker F, v ≠ 0 → κ ≤ R v) :
    maxMinVal R (k + 1) = κ := by
  have hinter : ∀ G : V →ₗ[ℝ] (Fin k → ℝ), ∃ u ∈ L, u ≠ 0 ∧ u ∈ LinearMap.ker G := by
    intro G
    let G' : L →ₗ[ℝ] (Fin k → ℝ) := G.comp L.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker G'
    have hrg : Module.finrank ℝ (LinearMap.range G') ≤ k :=
      (Submodule.finrank_le _).trans_eq (by simp)
    have hnt_ker : Nontrivial (LinearMap.ker G') :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨⟨⟨u, huL⟩, huG⟩, hune⟩ := exists_ne (0 : LinearMap.ker G')
    exact ⟨u, huL, fun h ↦ hune (Subtype.ext (Subtype.ext h)),
      by simpa [G', LinearMap.mem_ker] using huG⟩
  have hsub_le : ∀ (E : Submodule ℝ V) {u : V}, u ∈ E → u ≠ 0 → subspaceInf R E ≤ R u :=
    fun E _ huE hu0 ↦ csInf_le ⟨0, fun _ ⟨v, _, _, hv⟩ ↦ hv ▸ hR v⟩ ⟨_, huE, hu0, rfl⟩
  have hlow : κ ≤ subspaceInf R (LinearMap.ker F) := by
    obtain ⟨w, hw, hw0⟩ := hker.exists_ne 0
    exact le_csInf ⟨R w, w, hw, hw0, rfl⟩ fun _ ⟨v, hv, hv0, hrv⟩ ↦ hrv ▸ hF v hv hv0
  rw [maxMinVal]
  have hbdd : BddAbove {m : ℝ | ∃ (G : V →ₗ[ℝ] (Fin ((k + 1) - 1) → ℝ)),
      (LinearMap.ker G : Set V).Nontrivial ∧ subspaceInf R (LinearMap.ker G) = m} := by
    refine ⟨κ, fun _ ⟨G, _, hG⟩ ↦ hG ▸ ?_⟩
    obtain ⟨u, huL, hu0, huG⟩ := hinter G
    exact (hsub_le _ huG hu0).trans (hL u huL hu0)
  exact le_antisymm
    (csSup_le ⟨subspaceInf R (LinearMap.ker F), F, hker, rfl⟩ fun _ ⟨G, _, hG⟩ ↦
      hG ▸ let ⟨u, huL, hu0, huG⟩ := hinter G; (hsub_le _ huG hu0).trans (hL u huL hu0))
    (hlow.trans (le_csSup hbdd ⟨F, hker, rfl⟩))

private theorem subspaceInf_map_linearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {R₁ : V₁ → ℝ} {R₂ : V₂ → ℝ}
    (e : V₁ ≃ₗ[ℝ] V₂) {c : ℝ} (hc : 0 ≤ c) (hR : ∀ u, R₂ (e u) = c * R₁ u)
    (E : Submodule ℝ V₁) :
    subspaceInf R₂ (E.map e.toLinearMap) = c * subspaceInf R₁ E := by
  rw [subspaceInf, subspaceInf]
  have hset : {r : ℝ | ∃ v ∈ E.map e.toLinearMap, v ≠ 0 ∧ R₂ v = r} =
      c • {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R₁ u = r} := by
    ext r
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, Set.mem_smul_set, smul_eq_mul,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, hv, rfl⟩
      exact ⟨R₁ u, ⟨u, hu, fun h ↦ hv (by simp [h]), rfl⟩, (hR u).symm⟩
    · rintro ⟨_, ⟨u, hu, hu0, rfl⟩, rfl⟩
      exact ⟨e u, ⟨u, hu, rfl⟩, fun h ↦ hu0 (e.injective (h.trans (map_zero e).symm)), hR u⟩
  rw [hset, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

private theorem ker_comp_symm_eq_map {V₁ V₂ W : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W] [Module ℝ W]
    (e : V₁ ≃ₗ[ℝ] V₂) (G : V₁ →ₗ[ℝ] W) :
    LinearMap.ker (G.comp e.symm.toLinearMap) = (LinearMap.ker G).map e.toLinearMap := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply,
    Submodule.mem_map]
  exact ⟨fun h ↦ ⟨e.symm v, h, e.apply_symm_apply v⟩, fun ⟨u, hu, huv⟩ ↦ by simpa [← huv] using hu⟩

private theorem maxMinVal_map_linearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {R₁ : V₁ → ℝ} {R₂ : V₂ → ℝ}
    (e : V₁ ≃ₗ[ℝ] V₂) {c : ℝ} (hc : 0 ≤ c) (hR : ∀ u, R₂ (e u) = c * R₁ u) (n : ℕ) :
    maxMinVal R₂ n = c * maxMinVal R₁ n := by
  rw [maxMinVal, maxMinVal]
  have hset : {m : ℝ | ∃ (F : V₂ →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set V₂).Nontrivial ∧ subspaceInf R₂ (LinearMap.ker F) = m} =
      c • {m : ℝ | ∃ (G : V₁ →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker G : Set V₁).Nontrivial ∧ subspaceInf R₁ (LinearMap.ker G) = m} := by
    ext m
    simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨F, ⟨v₁, hv₁, v₂, hv₂, hvne⟩, rfl⟩
      let G := F.comp e.toLinearMap
      have hker : LinearMap.ker F = (LinearMap.ker G).map e.toLinearMap := by
        rw [← ker_comp_symm_eq_map e G]; congr 1; ext v; simp [G]
      have hntG : (LinearMap.ker G : Set V₁).Nontrivial :=
        ⟨e.symm v₁, by simpa [G] using hv₁, e.symm v₂, by simpa [G] using hv₂,
          fun h ↦ hvne (e.symm.injective h)⟩
      exact ⟨subspaceInf R₁ (LinearMap.ker G), ⟨G, hntG, rfl⟩,
        by rw [hker, subspaceInf_map_linearEquiv e hc hR]⟩
    · rintro ⟨_, ⟨G, ⟨u₁, hu₁, u₂, hu₂, hune⟩, rfl⟩, rfl⟩
      let F := G.comp e.symm.toLinearMap
      have hker : LinearMap.ker F = (LinearMap.ker G).map e.toLinearMap :=
        ker_comp_symm_eq_map e G
      have hntF : (LinearMap.ker F : Set V₂).Nontrivial :=
        ⟨e u₁, by simpa [F] using hu₁, e u₂, by simpa [F] using hu₂,
          fun h ↦ hune (e.injective h)⟩
      exact ⟨F, hntF, by rw [hker, subspaceInf_map_linearEquiv e hc hR]⟩
  rw [hset, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

end AbstractMaxMinHelpers

/-! ### Eigenbasis Characterization of Variational Dirichlet Eigenvalues -/

section EigenbasisCharacterization

private theorem orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private theorem dirichletBilin_sub_left {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u v w : W1p0 volume Omega 2) :
    dirichletBilin (u - v) w = dirichletBilin u w - dirichletBilin v w := by
  rw [sub_eq_add_neg, dirichletBilin_add_left, dirichletBilin_neg_left, sub_eq_add_neg]

private theorem dirichletBilin_sub_right {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u v w : W1p0 volume Omega 2) :
    dirichletBilin u (v - w) = dirichletBilin u v - dirichletBilin u w := by
  rw [sub_eq_add_neg, dirichletBilin_add_right, dirichletBilin_neg_right, sub_eq_add_neg]

private theorem dirichletBilin_sum_left {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → W1p0 volume Omega 2) (w : W1p0 volume Omega 2) :
    dirichletBilin (∑ j ∈ s, f j) w = ∑ j ∈ s, dirichletBilin (f j) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, dirichletBilin_def, Submodule.coe_zero,
      map_zero, inner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dirichletBilin_add_left, ih, Finset.sum_insert ha]

private theorem dirichletBilin_sum_right {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (u : W1p0 volume Omega 2) (f : ι → W1p0 volume Omega 2) :
    dirichletBilin u (∑ j ∈ s, f j) = ∑ j ∈ s, dirichletBilin u (f j) := by
  rw [dirichletBilin_comm, dirichletBilin_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ dirichletBilin_comm _ _

private theorem dirichletL2Inner_zero_right {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p0 volume Omega 2) :
    dirichletL2Inner u 0 = 0 := by
  rw [← zero_smul ℝ u, dirichletL2Inner_smul_right, zero_mul]

private theorem dirichletL2Inner_sum_right {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (u : W1p0 volume Omega 2) (f : ι → W1p0 volume Omega 2) :
    dirichletL2Inner u (∑ j ∈ s, f j) = ∑ j ∈ s, dirichletL2Inner u (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, dirichletL2Inner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dirichletL2Inner_add_right, ih, Finset.sum_insert ha]

private theorem dirichletL2Inner_sum_left {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → W1p0 volume Omega 2) (w : W1p0 volume Omega 2) :
    dirichletL2Inner (∑ j ∈ s, f j) w = ∑ j ∈ s, dirichletL2Inner (f j) w := by
  rw [dirichletL2Inner_comm, dirichletL2Inner_sum_right]
  exact Finset.sum_congr rfl fun j _ ↦ dirichletL2Inner_comm _ _

private theorem dirichletL2NormSq_sum_smul_orthonormal {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {Φ : Fin m → W1p0 volume Omega 2}
    (horth : ∀ i j, dirichletL2Inner (Φ i) (Φ j) = if i = j then 1 else 0)
    (c : Fin m → ℝ) :
    dirichletL2NormSq (∑ j, c j • Φ j) = ∑ j, c j ^ 2 := by
  rw [← dirichletL2Inner_self, dirichletL2Inner_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dirichletL2Inner_smul_left, dirichletL2Inner_sum_right, Finset.sum_eq_single j
    (fun i _ hij ↦ by
      rw [dirichletL2Inner_smul_right, horth j i, ite_eq_right hij.symm, mul_zero])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]
  rw [dirichletL2Inner_smul_right, horth j j, ite_eq_left rfl]
  ring

private theorem dirichletEnergy_sum_smul_eigen {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {Φ : Fin m → W1p0 volume Omega 2} {μ : Fin m → ℝ}
    (hbilin : ∀ i j, dirichletBilin (Φ i) (Φ j) = if i = j then μ i else 0)
    (c : Fin m → ℝ) :
    dirichletEnergy (∑ j, c j • Φ j) = ∑ j, c j ^ 2 * μ j := by
  rw [← dirichletBilin_self, dirichletBilin_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dirichletBilin_smul_left, dirichletBilin_sum_right, Finset.sum_eq_single j
    (fun i _ hij ↦ by
      rw [dirichletBilin_smul_right, hbilin j i, ite_eq_right hij.symm, mul_zero])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]
  rw [dirichletBilin_smul_right, hbilin j j, ite_eq_left rfl]
  ring

/-- **Bessel–Parseval lower bound on orthogonal complements**: if `(basis, eigvec, κ)` is an
`L²(Ω)`-orthonormal weak Dirichlet eigenbasis with nondecreasing eigenvalues `κ`, then any
`v ∈ W^{1,2}_0(Ω)` orthogonal to `eigvec 0, …, eigvec (k - 1)` satisfies
`κ k * dirichletL2NormSq v ≤ dirichletEnergy v`. -/
theorem mul_dirichletL2NormSq_le_dirichletEnergy_of_ortho
    {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {κ : ℕ → ℝ} {eigvec : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone κ)
    (hval : ∀ j, W1p.value (eigvec j : W1p volume Omega 2) = basis j)
    (heig : ∀ j (v : W1p0 volume Omega 2),
      dirichletBilin (eigvec j) v = κ j * dirichletL2Inner (eigvec j) v)
    (k : ℕ) (v : W1p0 volume Omega 2)
    (hortho : ∀ i < k, dirichletL2Inner (eigvec i) v = 0) :
    κ k * dirichletL2NormSq v ≤ dirichletEnergy v := by
  let c : ℕ → ℝ := fun j ↦ basis.repr (W1p.value (v : W1p volume Omega 2)) j
  have hc_eq (j : ℕ) : c j = dirichletL2Inner (eigvec j) v := by
    dsimp only [c]
    rw [basis.repr_apply_apply, ← hval j, ← dirichletL2Inner_def]
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 ≤ dirichletEnergy v := by
    let sN : W1p0 volume Omega 2 := ∑ j ∈ Finset.range N, c j • eigvec j
    have hnn : 0 ≤ dirichletBilin (v - sN) (v - sN) := by
      rw [dirichletBilin_self]; exact dirichletEnergy_nonneg _
    have hae (i j : ℕ) :
        dirichletBilin (eigvec i) (eigvec j) = if i = j then κ i else 0 := by
      rw [heig i (eigvec j), dirichletL2Inner_def, hval i, hval j,
        orthonormal_inner_eq_ite basis.orthonormal i j]
      split_ifs <;> ring
    have hsNv : dirichletBilin sN v = ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 := by
      simp only [sN, dirichletBilin_sum_left, dirichletBilin_smul_left, heig, ← hc_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hvsN : dirichletBilin v sN = ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 := by
      rw [dirichletBilin_comm, hsNv]
    have hsNsN : dirichletBilin sN sN = ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 := by
      simp only [sN, dirichletBilin_sum_left, dirichletBilin_sum_right, dirichletBilin_smul_left,
        dirichletBilin_smul_right, hae]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hinner : (∑ x ∈ Finset.range N, c x * if x = j then κ x else 0) = c j * κ j := by
        rw [Finset.sum_eq_single j (fun x _ hxj ↦ by rw [ite_eq_right hxj, mul_zero])
          (fun h ↦ (h hj).elim), ite_eq_left rfl]
      rw [hinner]; ring
    have hexp : dirichletBilin (v - sN) (v - sN) =
        dirichletEnergy v - ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 := by
      rw [dirichletBilin_sub_left, dirichletBilin_sub_right, dirichletBilin_sub_right,
        dirichletBilin_self, hvsN, hsNv, hsNsN]
      ring
    linarith
  have hpartial (N : ℕ) : κ k * ∑ j ∈ Finset.range N, (c j) ^ 2 ≤ dirichletEnergy v := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · have hcj : c j = 0 := by rw [hc_eq, hortho j hjk]
      simp [hcj]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hparseval : HasSum (fun j : ℕ ↦ (c j) ^ 2) (dirichletL2NormSq v) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (basis.repr (W1p.value (v : W1p volume Omega 2)))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map, ← dirichletL2NormSq_def] at h
    exact h.congr_fun fun j ↦ by simp [c, Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (κ k)) (Eventually.of_forall hpartial)

/-- **Eigenbasis characterization of `dirichletVariationalEigenvalue`**: if `(basis, eigvec, κ)` is
an `L²(Ω)`-orthonormal weak Dirichlet eigenbasis with nondecreasing eigenvalues `κ`, then
`dirichletVariationalEigenvalue Ω (k + 1) = κ k` for every `k : ℕ`. -/
theorem dirichletVariationalEigenvalue_eq_of_hilbertBasis
    {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {κ : ℕ → ℝ} {eigvec : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone κ)
    (hval : ∀ j, W1p.value (eigvec j : W1p volume Omega 2) = basis j)
    (heig : ∀ j (v : W1p0 volume Omega 2),
      dirichletBilin (eigvec j) v = κ j * dirichletL2Inner (eigvec j) v)
    (k : ℕ) :
    dirichletVariationalEigenvalue Omega (k + 1) = κ k := by
  have hortho (i j : ℕ) : dirichletL2Inner (eigvec i) (eigvec j) = if i = j then 1 else 0 := by
    rw [dirichletL2Inner_def, hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  have hne (j : ℕ) : eigvec j ≠ 0 :=
    dirichletL2NormSq_pos_iff.1
      (by rw [← dirichletL2Inner_self, hortho j j, ite_eq_left rfl]; norm_num)
  let Φ : Fin (k + 1) → W1p0 volume Omega 2 := fun i ↦ eigvec i.val
  have horth_fin : ∀ i j : Fin (k + 1),
      dirichletL2Inner (Φ i) (Φ j) = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [Φ]
    rw [hortho i.val j.val]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hij, ite_eq_right (Fin.val_ne_of_ne hij)]
  have hbilin_fin : ∀ i j : Fin (k + 1),
      dirichletBilin (Φ i) (Φ j) = if i = j then κ i.val else 0 := fun i j ↦ by
    dsimp only [Φ]
    rw [heig i.val (eigvec j.val), hortho i.val j.val]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hij, ite_eq_right (Fin.val_ne_of_ne hij), mul_zero]
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : dirichletL2Inner (Φ i) (∑ j : Fin (k + 1), c j • Φ j) = 0 := by
      rw [hc, dirichletL2Inner_zero_right]
    rw [dirichletL2Inner_sum_right] at h0
    have hsum : (∑ j : Fin (k + 1), dirichletL2Inner (Φ i) (c j • Φ j)) = c i := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [dirichletL2Inner_smul_right, horth_fin i j, ite_eq_right hji.symm, mul_zero])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      rw [dirichletL2Inner_smul_right, horth_fin i i, ite_eq_left rfl, mul_one]
    exact hsum.symm.trans h0
  let L : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have hfin : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hrank : Module.finrank ℝ L = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hL_bound : ∀ u ∈ L, u ≠ 0 → dirichletRayleighQuotient u ≤ κ k := by
    intro u huL hu0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huL
    have hL2 := dirichletL2NormSq_sum_smul_orthonormal horth_fin c
    have hEn := dirichletEnergy_sum_smul_eigen hbilin_fin c
    rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hu0), hEn, hL2,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm (κ k)]
    exact mul_le_mul_of_nonneg_left (hmono (Nat.lt_succ_iff.1 j.isLt)) (sq_nonneg _)
  let F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v i ↦ dirichletL2Inner (eigvec i.val) v
      map_add' := fun u v ↦ by ext i; exact dirichletL2Inner_add_right _ u v
      map_smul' := fun r v ↦ by ext i; exact dirichletL2Inner_smul_right r _ v }
  have hker_k : eigvec k ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]; ext i
    exact (hortho i.val k).trans (ite_eq_right i.isLt.ne)
  have hker_nt : (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial :=
    ⟨eigvec k, hker_k, 0, (LinearMap.ker F).zero_mem, hne k⟩
  rw [dirichletVariationalEigenvalue_eq_maxMinVal]
  refine maxMinVal_eq_of_bounds dirichletRayleighQuotient_nonneg hrank hL_bound F hker_nt
    fun v hv hv0 ↦ ?_
  rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hv0)]
  refine mul_dirichletL2NormSq_le_dirichletEnergy_of_ortho hmono hval heig k v fun i hi ↦ ?_
  exact congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩

end EigenbasisCharacterization

/-! ### Box Dirichlet Eigenvalues, Monotone Enumeration, and Pigeonhole Bounds -/

section BoxSpectrum

/-- Existence of a monotone `ℕ`-enumeration of the Dirichlet eigenvalues on `openBox a b`
agreeing with `dirichletVariationalEigenvalue (openBox a b)`. -/
theorem exists_monotone_equiv_openBoxDirichletEigenvalue {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ e : ℕ ≃ (Fin d → ℕ),
      Monotone (openBoxDirichletEigenvalue a b ∘ e) ∧
      Tendsto (openBoxDirichletEigenvalue a b ∘ e) atTop atTop ∧
      ∀ k, dirichletVariationalEigenvalue (openBox a b) (k + 1) =
        openBoxDirichletEigenvalue a b (e k) := by
  have : Nonempty (Fin d) := ⟨0⟩
  obtain ⟨e, B, hmono, htendsto, hB, -⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  choose u hu_val hu_eig using fun n ↦ exists_w1p0_openBoxSineHilbertBasis hab (e n)
  have hu_val' : ∀ n, W1p.value (u n : W1p volume (openBox a b) 2) = B n :=
    fun n ↦ (hu_val n).trans (hB n).symm
  have hu_eig' : ∀ n (v : W1p0 volume (openBox a b) 2),
      dirichletBilin (u n) v =
        (openBoxDirichletEigenvalue a b ∘ e) n * dirichletL2Inner (u n) v := by
    intro n v
    rw [dirichletBilin_eq_energyFormH1, hu_eig n v, dirichletL2Inner_def, Function.comp_apply]
  exact ⟨e, hmono, htendsto,
    dirichletVariationalEigenvalue_eq_of_hilbertBasis hmono hu_val' hu_eig'⟩

private theorem le_iff_succ_le_ncard_of_monotone {h : ℕ → ℝ} (hh : Monotone h)
    {r : ℝ} (hfin : {n : ℕ | h n ≤ r}.Finite) (k : ℕ) :
    h k ≤ r ↔ k + 1 ≤ {n : ℕ | h n ≤ r}.ncard := by
  constructor
  · intro hk
    have hsub : (Finset.range (k + 1) : Set ℕ) ⊆ {n : ℕ | h n ≤ r} := fun j hj ↦
      (hh (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans hk
    have hle := Set.ncard_le_ncard hsub hfin
    rwa [Set.ncard_coe_finset, Finset.card_range] at hle
  · intro hcard
    by_contra hnot
    have hsub : {n : ℕ | h n ≤ r} ⊆ (Finset.range k : Set ℕ) := fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hkn
      exact hnot ((hh (not_lt.1 hkn)).trans hn)
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    simp only [Set.ncard_coe_finset, Finset.card_range] at hle
    omega

/-- Any nondecreasing enumeration `e : ℕ ≃ (Fin d → ℕ)` of `openBoxDirichletEigenvalue a b`
computes `dirichletVariationalEigenvalue (openBox a b) (k + 1)` as
`openBoxDirichletEigenvalue a b (e k)`. -/
theorem dirichletVariationalEigenvalue_openBox_eq_of_monotone {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (e : ℕ ≃ (Fin d → ℕ))
    (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (k : ℕ) :
    dirichletVariationalEigenvalue (openBox a b) (k + 1) =
      openBoxDirichletEigenvalue a b (e k) := by
  obtain ⟨e₀, hmono₀, -, heq₀⟩ := exists_monotone_equiv_openBoxDirichletEigenvalue hab
  rw [heq₀ k]
  let f : ℕ → ℝ := openBoxDirichletEigenvalue a b ∘ e₀
  let g : ℕ → ℝ := openBoxDirichletEigenvalue a b ∘ e
  have hncard (r : ℝ) : {n : ℕ | f n ≤ r}.ncard = {n : ℕ | g n ≤ r}.ncard := by
    let T : Set (Fin d → ℕ) := {m | openBoxDirichletEigenvalue a b m ≤ r}
    have hf_eq : {n : ℕ | f n ≤ r} = e₀.symm '' T := by
      ext n; simp [f, T]
    have hg_eq : {n : ℕ | g n ≤ r} = e.symm '' T := by
      ext n; simp [g, T]
    rw [hf_eq, hg_eq, Set.ncard_image_of_injective T e₀.symm.injective,
      Set.ncard_image_of_injective T e.symm.injective]
  have hiff (r : ℝ) : f k ≤ r ↔ g k ≤ r := by
    have hfinT := finite_setOf_openBoxDirichletEigenvalue_le hab r
    have hfinf : {n : ℕ | f n ≤ r}.Finite := hfinT.preimage e₀.injective.injOn
    have hfing : {n : ℕ | g n ≤ r}.Finite := hfinT.preimage e.injective.injOn
    rw [le_iff_succ_le_ncard_of_monotone hmono₀ hfinf k,
      le_iff_succ_le_ncard_of_monotone hmono hfing k, hncard r]
  exact le_antisymm ((hiff (g k)).2 le_rfl) ((hiff (f k)).1 le_rfl)

/-- Pigeonhole upper bound on box Dirichlet eigenvalues: if `S : Finset (Fin d → ℕ)` has
`k + 1 ≤ S.card` and every `m ∈ S` has box eigenvalue `≤ M`, then
`dirichletVariationalEigenvalue (openBox a b) (k + 1) ≤ M`. -/
theorem dirichletVariationalEigenvalue_openBox_le_of_finset {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {S : Finset (Fin d → ℕ)} {k : ℕ}
    (hcard : k + 1 ≤ S.card) {M : ℝ}
    (hM : ∀ m ∈ S, openBoxDirichletEigenvalue a b m ≤ M) :
    dirichletVariationalEigenvalue (openBox a b) (k + 1) ≤ M := by
  obtain ⟨e, hmono, -, heq⟩ := exists_monotone_equiv_openBoxDirichletEigenvalue hab
  let T : Finset ℕ := S.map e.symm.toEmbedding
  have hnot : ¬ (T ⊆ Finset.range k) := fun hsub ↦ by
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
    rw [Finset.card_map] at hle
    omega
  obtain ⟨j, hjT, hjrange⟩ := Finset.not_subset.1 hnot
  obtain ⟨m, hmS, rfl⟩ := Finset.mem_map.1 hjT
  have hkj : k ≤ e.symm m := not_lt.1 (by simpa [Finset.mem_range] using hjrange)
  calc dirichletVariationalEigenvalue (openBox a b) (k + 1)
      = openBoxDirichletEigenvalue a b (e k) := heq k
    _ ≤ openBoxDirichletEigenvalue a b (e (e.symm m)) := hmono hkj
    _ = openBoxDirichletEigenvalue a b m := by rw [e.apply_symm_apply]
    _ ≤ M := hM m hmS

/-- `Finset.sup'` form of `dirichletVariationalEigenvalue_openBox_le_of_finset`. -/
theorem dirichletVariationalEigenvalue_openBox_le_sup' {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {S : Finset (Fin d → ℕ)} {k : ℕ}
    (hcard : k + 1 ≤ S.card) :
    dirichletVariationalEigenvalue (openBox a b) (k + 1) ≤
      S.sup' (Finset.card_pos.1 (by omega)) (openBoxDirichletEigenvalue a b) :=
  dirichletVariationalEigenvalue_openBox_le_of_finset hab hcard
    (fun _ hm ↦ Finset.le_sup' (openBoxDirichletEigenvalue a b) hm)

private theorem exists_le_notMem_of_finset_card_le {α : Type*} (e : ℕ ≃ α)
    {S : Finset α} {k : ℕ} (hcard : S.card ≤ k) :
    ∃ j ≤ k, e j ∉ S := by
  let T : Finset ℕ := S.map e.symm.toEmbedding
  have hnot : ¬ (Finset.range (k + 1) ⊆ T) := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, Finset.card_map] at hle
    omega
  obtain ⟨j, hjrange, hjT⟩ := Finset.not_subset.1 hnot
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hjrange), fun hej ↦ hjT ?_⟩
  exact Finset.mem_map.2 ⟨e j, hej, e.symm_apply_apply j⟩

/-- Strict pigeonhole lower bound on box Dirichlet eigenvalues: if `S : Finset (Fin d → ℕ)` has
`S.card ≤ k` and every `m ∉ S` has box eigenvalue `> M`, then
`M < dirichletVariationalEigenvalue (openBox a b) (k + 1)`. -/
theorem lt_dirichletVariationalEigenvalue_openBox_of_finset {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {S : Finset (Fin d → ℕ)} {k : ℕ}
    (hcard : S.card ≤ k) {M : ℝ}
    (hM : ∀ m ∉ S, M < openBoxDirichletEigenvalue a b m) :
    M < dirichletVariationalEigenvalue (openBox a b) (k + 1) := by
  obtain ⟨e, hmono, -, heq⟩ := exists_monotone_equiv_openBoxDirichletEigenvalue hab
  obtain ⟨j, hjk, hjS⟩ := exists_le_notMem_of_finset_card_le e hcard
  calc M < openBoxDirichletEigenvalue a b (e j) := hM (e j) hjS
    _ ≤ openBoxDirichletEigenvalue a b (e k) := hmono hjk
    _ = dirichletVariationalEigenvalue (openBox a b) (k + 1) := (heq k).symm

/-- Non-strict pigeonhole lower bound on box Dirichlet eigenvalues: if `S : Finset (Fin d → ℕ)` has
`S.card ≤ k` and every `m ∉ S` has box eigenvalue `≥ M`, then
`M ≤ dirichletVariationalEigenvalue (openBox a b) (k + 1)`. -/
theorem le_dirichletVariationalEigenvalue_openBox_of_finset {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {S : Finset (Fin d → ℕ)} {k : ℕ}
    (hcard : S.card ≤ k) {M : ℝ}
    (hM : ∀ m ∉ S, M ≤ openBoxDirichletEigenvalue a b m) :
    M ≤ dirichletVariationalEigenvalue (openBox a b) (k + 1) := by
  obtain ⟨e, hmono, -, heq⟩ := exists_monotone_equiv_openBoxDirichletEigenvalue hab
  obtain ⟨j, hjk, hjS⟩ := exists_le_notMem_of_finset_card_le e hcard
  calc M ≤ openBoxDirichletEigenvalue a b (e j) := hM (e j) hjS
    _ ≤ openBoxDirichletEigenvalue a b (e k) := hmono hjk
    _ = dirichletVariationalEigenvalue (openBox a b) (k + 1) := (heq k).symm

end BoxSpectrum

/-! ### Closed Boxes, Dilation Scaling, Translation, and Coordinate Permutation -/

section DomainTransformations

/-- Every closed coordinate box `TauCeti.PDE.closedBox a b` in `EuclideanSpace ℝ (Fin d)` is
compact. -/
theorem isCompact_closedBox {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact (closedBox a b) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : closedBox a b = e ⁻¹' Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) := by
    ext x
    simp only [mem_closedBox, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
    rfl
  rw [hpre]
  exact e.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Every closed coordinate box `TauCeti.PDE.closedBox a b` is convex. -/
theorem convex_closedBox {d : ℕ} (a b : Fin d → ℝ) : Convex ℝ (closedBox a b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_closedBox] at hx hy ⊢
  intro i
  change a i ≤ u * x i + v * y i ∧ u * x i + v * y i ≤ b i
  constructor
  · calc a i = u * a i + v * a i := by rw [← add_mul, huv, one_mul]
      _ ≤ u * x i + v * y i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).1 hu)
            (mul_le_mul_of_nonneg_left (hy i).1 hv)
  · calc u * x i + v * y i ≤ u * b i + v * b i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 hu)
            (mul_le_mul_of_nonneg_left (hy i).2 hv)
      _ = b i := by rw [← add_mul, huv, one_mul]

/-- `TauCeti.PDE.closedBox a b` is nonempty iff `a i ≤ b i` for every coordinate `i`. -/
theorem nonempty_closedBox_iff {d : ℕ} (a b : Fin d → ℝ) :
    (closedBox a b).Nonempty ↔ ∀ i, a i ≤ b i :=
  ⟨fun ⟨_, hx⟩ i ↦ (mem_closedBox.1 hx i).1.trans (mem_closedBox.1 hx i).2,
    fun hab ↦ ⟨WithLp.toLp 2 a, mem_closedBox.2 fun i ↦ ⟨le_rfl, hab i⟩⟩⟩

/-- The topological interior of `TauCeti.PDE.closedBox a b` as an `Opens` equals
`TauCeti.PDE.openBox a b`. -/
theorem opensInterior_closedBox_eq {d : ℕ} (a b : Fin d → ℝ) :
    Opens.interior (closedBox a b) = openBox a b := by
  ext x
  change x ∈ Opens.interior (closedBox a b) ↔ x ∈ openBox a b
  rw [Opens.mem_interior, mem_openBox_iff]
  constructor
  · intro hx i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    have hplus : x + (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ closedBox a b := by
      refine hball (Metric.mem_ball.2 ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), EuclideanSpace.orthonormal_single.1 i, mul_one]
      exact half_lt_self hr
    have hminus : x - (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ closedBox a b := by
      refine hball (Metric.mem_ball.2 ?_)
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), EuclideanSpace.orthonormal_single.1 i, mul_one]
      exact half_lt_self hr
    have h1 := mem_closedBox.1 hminus i
    have h2 := mem_closedBox.1 hplus i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ite_true, mul_one] at h1 h2
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  · intro hx
    have hsub : (openBox a b : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBox a b := fun y hy ↦
      mem_closedBox.2 fun i ↦
        ⟨((mem_openBox_iff a b y).1 hy i).1.le, ((mem_openBox_iff a b y).1 hy i).2.le⟩
    exact interior_maximal hsub (openBox a b).isOpen ((mem_openBox_iff a b x).2 hx)

/-- When `a i < b i` for all `i`, `TauCeti.PDE.closedBox a b` is a full-dimensional convex
body. -/
theorem isConvexBody_closedBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    Convex.IsConvexBody (closedBox a b) := by
  refine Convex.isConvexBody_iff.2 ⟨convex_closedBox a b, isCompact_closedBox a b, ?_⟩
  have hint : interior (closedBox a b) = (openBox a b : Set (EuclideanSpace ℝ (Fin d))) :=
    congrArg SetLike.coe (opensInterior_closedBox_eq a b)
  rw [hint]
  exact (nonempty_openBox_iff a b).2 hab

/-- Minkowski sum of two nonempty closed coordinate boxes `TauCeti.PDE.closedBox`. -/
theorem closedBox_add_closedBox {d : ℕ} {a₁ b₁ a₂ b₂ : Fin d → ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    closedBox a₁ b₁ + closedBox a₂ b₂ = closedBox (a₁ + a₂) (b₁ + b₂) := by
  ext z
  simp only [Set.mem_add, mem_closedBox, Pi.add_apply]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ i
    exact ⟨add_le_add (hx i).1 (hy i).1, add_le_add (hx i).2 (hy i).2⟩
  · intro hz
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ max (a₁ i) (z i - b₂ i)
    refine ⟨x, fun i ↦ ⟨le_max_left _ _, max_le (h₁ i) (by linarith [(hz i).2])⟩,
      z - x, fun i ↦ ⟨?_, ?_⟩, add_sub_cancel x z⟩
    · change a₂ i ≤ z i - max (a₁ i) (z i - b₂ i)
      exact le_sub_comm.1 (max_le (by linarith [(hz i).1]) (by linarith [h₂ i]))
    · change z i - max (a₁ i) (z i - b₂ i) ≤ b₂ i
      exact sub_le_comm.1 (le_max_right _ _)

/-- Nonnegative scalar dilation of a nonempty closed coordinate box `TauCeti.PDE.closedBox`. -/
theorem smul_closedBox_of_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {a b : Fin d → ℝ}
    (hab : a ≤ b) :
    t • closedBox a b = closedBox (t • a) (t • b) := by
  obtain rfl | ht_pos := ht.eq_or_lt
  · rw [zero_smul_set ((nonempty_closedBox_iff a b).2 hab)]
    ext x
    simp only [mem_closedBox, Pi.zero_apply, zero_smul]
    exact ⟨fun h i ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩,
      fun h ↦ by ext i; exact le_antisymm (h i).2 (h i).1⟩
  · ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', mem_closedBox, mem_closedBox]
    refine forall_congr' fun i ↦ ?_
    change a i ≤ t⁻¹ * z i ∧ t⁻¹ * z i ≤ b i ↔ t * a i ≤ z i ∧ z i ≤ t * b i
    rw [le_inv_mul_iff₀ ht_pos, inv_mul_le_iff₀ ht_pos]

/-- Scalar dilation `t • Ω = {x | t⁻¹ • x ∈ Ω}` of an open set in `EuclideanSpace ℝ (Fin d)`. -/
def scaledOpen {d : ℕ} (t : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x | t⁻¹ • x ∈ Omega}, Omega.isOpen.preimage (continuous_const_smul t⁻¹)⟩

/-- Definitional expansion of `Spectral.scaledOpen`. -/
theorem scaledOpen_def {d : ℕ} (t : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    scaledOpen t Omega =
      ⟨{x | t⁻¹ • x ∈ Omega}, Omega.isOpen.preimage (continuous_const_smul t⁻¹)⟩ := by rfl

/-- Carrier set of `Spectral.scaledOpen`. -/
@[simp, grind =]
theorem coe_scaledOpen {d : ℕ} (t : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    (scaledOpen t Omega : Set (EuclideanSpace ℝ (Fin d))) = {x | t⁻¹ • x ∈ Omega} := by rfl

/-- Membership characterization for `Spectral.scaledOpen`. -/
@[simp, grind =]
theorem mem_scaledOpen_iff {d : ℕ} (t : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ scaledOpen t Omega ↔ t⁻¹ • x ∈ Omega := by exact Iff.rfl

/-- For `t ≠ 0`, `(scaledOpen t Ω : Set _) = t • (Ω : Set _)`. -/
theorem coe_scaledOpen_eq_smul {d : ℕ} {t : ℝ} (ht : t ≠ 0)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    (scaledOpen t Omega : Set (EuclideanSpace ℝ (Fin d))) =
      t • (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  rw [coe_scaledOpen, Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ ht, SetLike.mem_coe]

/-- For `t ≠ 0`, `Opens.interior (t • K) = scaledOpen t (Opens.interior K)`. -/
theorem opensInterior_smul {d : ℕ} {t : ℝ} (ht : t ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    Opens.interior (t • K) = scaledOpen t (Opens.interior K) := by
  ext x
  change x ∈ Opens.interior (t • K) ↔ x ∈ scaledOpen t (Opens.interior K)
  rw [Opens.mem_interior, mem_scaledOpen_iff, Opens.mem_interior]
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero t ht
  have himg : t • K = h '' K := (Set.image_smul).symm
  rw [himg, ← h.image_interior]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, h, inv_smul_smul₀ ht] using hy,
    fun hx ↦ ⟨t⁻¹ • x, hx, by simp [h, smul_inv_smul₀ ht]⟩⟩

private theorem dirichletVariationalEigenvalue_of_linearEquiv {d : ℕ}
    {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (e : W1p0 volume Omega₁ 2 ≃ₗ[ℝ] W1p0 volume Omega₂ 2)
    {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ u, dirichletRayleighQuotient (e u) = c * dirichletRayleighQuotient u) (n : ℕ) :
    dirichletVariationalEigenvalue Omega₂ n = c * dirichletVariationalEigenvalue Omega₁ n := by
  rw [dirichletVariationalEigenvalue_eq_maxMinVal, dirichletVariationalEigenvalue_eq_maxMinVal]
  exact maxMinVal_map_linearEquiv e hc hR n

private theorem scale_diffOn (d : ℕ) (t : ℝ) (U : Opens (EuclideanSpace ℝ (Fin d))) :
    DifferentiableOn ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) U :=
  (differentiable_id.const_smul t⁻¹).differentiableOn

private theorem scale_injOn {d : ℕ} {t : ℝ} (ht : 0 < t) (U : Opens (EuclideanSpace ℝ (Fin d))) :
    InjOn (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) U :=
  fun _ _ _ _ h ↦ by simpa [ht.ne'] using congrArg (t • ·) h

private theorem scale_mapsTo {d : ℕ} (t : ℝ) (U V : Opens (EuclideanSpace ℝ (Fin d)))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = (fun x ↦ t⁻¹ • x) ⁻¹' V) :
    MapsTo (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) U V :=
  fun _ hx ↦ by rw [← Set.mem_preimage, ← hUV]; exact hx

private theorem scale_fderiv {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • y) x =
      t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  ((hasFDerivAt_id x).const_smul t⁻¹).fderiv

private theorem scale_norm_fderiv {d : ℕ} {t : ℝ} (ht : 0 < t)
    (U : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ x ∈ (U : Set _),
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • y) x‖ ≤ t⁻¹ := fun x _ ↦ by
  rw [scale_fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
  exact mul_le_of_le_one_right (inv_pos.2 ht).le ContinuousLinearMap.norm_id_le

private theorem scale_det {d : ℕ} {t : ℝ} (ht : 0 < t) (U : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ x ∈ (U : Set _),
      (t⁻¹) ^ d ≤ |(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • y) x).det| := fun x _ ↦ by
  rw [scale_fderiv]
  change (t⁻¹) ^ d ≤ |(t⁻¹ • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin d))).det|
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos (inv_pos.2 ht) d)]

private def scaleW1pL {d : ℕ} {t : ℝ} (ht : 0 < t)
    (U V : Opens (EuclideanSpace ℝ (Fin d)))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = (fun x ↦ t⁻¹ • x) ⁻¹' V) :
    W1p volume V 2 →L[ℝ] W1p volume U 2 :=
  W1p.compL (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) ENNReal.ofNat_ne_top
    (scale_diffOn d t U) (scale_injOn ht U) (scale_mapsTo t U V hUV)
    (scale_norm_fderiv ht U) (pow_pos (inv_pos.2 ht) d) (scale_det ht U)

private def scaleW1p0 {d : ℕ} {t : ℝ} (ht : 0 < t)
    (U V : Opens (EuclideanSpace ℝ (Fin d)))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = (fun x ↦ t⁻¹ • x) ⁻¹' V) :
    W1p0 volume V 2 →ₗ[ℝ] W1p0 volume U 2 :=
  { toFun := fun u ↦ ⟨scaleW1pL ht U V hUV u.val,
      W1p.compL_mem_w1p0Submodule (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x)
        ENNReal.ofNat_ne_top (scale_diffOn d t U) (scale_injOn ht U) (scale_mapsTo t U V hUV)
        (scale_norm_fderiv ht U) (pow_pos (inv_pos.2 ht) d) (scale_det ht U)
        (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')).isProperMap hUV u.property⟩
    map_add' := fun u v ↦ Subtype.ext ((scaleW1pL ht U V hUV).map_add u.val v.val)
    map_smul' := fun r u ↦ Subtype.ext ((scaleW1pL ht U V hUV).map_smul r u.val) }

private theorem value_scaleW1p0_ae {d : ℕ} {t : ℝ} (ht : 0 < t)
    (U V : Opens (EuclideanSpace ℝ (Fin d)))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = (fun x ↦ t⁻¹ • x) ⁻¹' V)
    (u : W1p0 volume V 2) :
    W1p.value (scaleW1p0 ht U V hUV u : W1p volume U 2) =ᵐ[volume.restrict U]
      fun x ↦ W1p.value (u : W1p volume V 2) (t⁻¹ • x) :=
  W1p.value_compL_ae (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) ENNReal.ofNat_ne_top
    (scale_diffOn d t U) (scale_injOn ht U) (scale_mapsTo t U V hUV)
    (scale_norm_fderiv ht U) (pow_pos (inv_pos.2 ht) d) (scale_det ht U) u.val

private theorem gradient_scaleW1p0_ae {d : ℕ} {t : ℝ} (ht : 0 < t)
    (U V : Opens (EuclideanSpace ℝ (Fin d)))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = (fun x ↦ t⁻¹ • x) ⁻¹' V)
    (u : W1p0 volume V 2) :
    W1p.gradient (scaleW1p0 ht U V hUV u : W1p volume U 2) =ᵐ[volume.restrict U]
      fun x ↦ t⁻¹ • W1p.gradient (u : W1p volume V 2) (t⁻¹ • x) := by
  have hgrad := W1p.gradient_compL_ae (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x)
    ENNReal.ofNat_ne_top (scale_diffOn d t U) (scale_injOn ht U) (scale_mapsTo t U V hUV)
    (scale_norm_fderiv ht U) (pow_pos (inv_pos.2 ht) d) (scale_det ht U) u.val
  filter_upwards [hgrad] with x hx
  change W1p.gradient (scaleW1pL ht U V hUV u.val) x = _
  rw [scaleW1pL]
  rw [hx, scale_fderiv, map_smul, ContinuousLinearMap.adjoint_id]
  rfl

private def scaleW1p0Equiv {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p0 volume Omega 2 ≃ₗ[ℝ] W1p0 volume (scaledOpen t Omega) 2 :=
  have hUV : (scaledOpen t Omega : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ t⁻¹ • x) ⁻¹' Omega := rfl
  have hVU : (Omega : Set (EuclideanSpace ℝ (Fin d))) =
      (fun y ↦ (t⁻¹)⁻¹ • y) ⁻¹' scaledOpen t Omega := by
    ext y
    change y ∈ Omega ↔ (t⁻¹)⁻¹ • y ∈ scaledOpen t Omega
    rw [mem_scaledOpen_iff, inv_inv, inv_smul_smul₀ ht.ne']
  { toFun := scaleW1p0 ht (scaledOpen t Omega) Omega hUV
    invFun := scaleW1p0 (inv_pos.2 ht) Omega (scaledOpen t Omega) hVU
    map_add' := (scaleW1p0 ht (scaledOpen t Omega) Omega hUV).map_add
    map_smul' := (scaleW1p0 ht (scaledOpen t Omega) Omega hUV).map_smul
    left_inv := fun u ↦ Subtype.ext (W1p.compL_compL_of_leftInvOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (t⁻¹)⁻¹ • y)
      ENNReal.ofNat_ne_top (scale_diffOn d t⁻¹ Omega)
      (scale_injOn (inv_pos.2 ht) Omega)
      (scale_mapsTo t⁻¹ Omega (scaledOpen t Omega) hVU)
      (scale_norm_fderiv (inv_pos.2 ht) Omega) (pow_pos (inv_pos.2 (inv_pos.2 ht)) d)
      (scale_det (inv_pos.2 ht) Omega)
      (scale_diffOn d t (scaledOpen t Omega)) (scale_injOn ht (scaledOpen t Omega))
      (scale_mapsTo t (scaledOpen t Omega) Omega hUV)
      (scale_norm_fderiv ht (scaledOpen t Omega)) (pow_pos (inv_pos.2 ht) d)
      (scale_det ht (scaledOpen t Omega))
      (fun y _ ↦ by dsimp only; rw [inv_inv, inv_smul_smul₀ ht.ne']) u.val)
    right_inv := fun v ↦ Subtype.ext (W1p.compL_compL_of_leftInvOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x)
      ENNReal.ofNat_ne_top (scale_diffOn d t (scaledOpen t Omega))
      (scale_injOn ht (scaledOpen t Omega))
      (scale_mapsTo t (scaledOpen t Omega) Omega hUV)
      (scale_norm_fderiv ht (scaledOpen t Omega)) (pow_pos (inv_pos.2 ht) d)
      (scale_det ht (scaledOpen t Omega))
      (scale_diffOn d t⁻¹ Omega) (scale_injOn (inv_pos.2 ht) Omega)
      (scale_mapsTo t⁻¹ Omega (scaledOpen t Omega) hVU)
      (scale_norm_fderiv (inv_pos.2 ht) Omega) (pow_pos (inv_pos.2 (inv_pos.2 ht)) d)
      (scale_det (inv_pos.2 ht) Omega)
      (fun x _ ↦ by dsimp only; rw [inv_inv, smul_inv_smul₀ ht.ne']) v.val) }

private theorem scaleW1p0Equiv_apply {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume Omega 2) :
    scaleW1p0Equiv ht Omega u = scaleW1p0 ht (scaledOpen t Omega) Omega rfl u := by
  simp only [scaleW1p0Equiv]; rfl

private theorem setIntegral_comp_inv_smul_scaledOpen {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (scaledOpen t Omega : Set (EuclideanSpace ℝ (Fin d))), f (t⁻¹ • x) =
      t ^ d * ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin d))), f y := by
  rw [Measure.setIntegral_comp_smul volume f (scaledOpen t Omega : Set _) (inv_ne_zero ht.ne'),
    coe_scaledOpen_eq_smul ht.ne', smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ht d), smul_eq_mul]

private theorem dirichletL2NormSq_scaleW1p0 {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume Omega 2) :
    dirichletL2NormSq (scaleW1p0 ht (scaledOpen t Omega) Omega rfl u) =
      t ^ d * dirichletL2NormSq u := by
  rw [dirichletL2NormSq_eq_setIntegral (scaleW1p0 ht (scaledOpen t Omega) Omega rfl u),
    dirichletL2NormSq_eq_setIntegral u]
  have hcongr : ∫ x in (scaledOpen t Omega : Set _),
      (W1p.value (scaleW1p0 ht (scaledOpen t Omega) Omega rfl u :
        W1p volume (scaledOpen t Omega) 2) x) ^ 2 =
      ∫ x in (scaledOpen t Omega : Set _),
        (W1p.value (u : W1p volume Omega 2) (t⁻¹ • x)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [value_scaleW1p0_ae ht (scaledOpen t Omega) Omega rfl u] with x hx
    rw [hx]
  rw [hcongr, setIntegral_comp_inv_smul_scaledOpen ht Omega
    (fun y ↦ (W1p.value (u : W1p volume Omega 2) y) ^ 2)]

private theorem dirichletEnergy_scaleW1p0 {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume Omega 2) :
    dirichletEnergy (scaleW1p0 ht (scaledOpen t Omega) Omega rfl u) =
      (t⁻¹) ^ 2 * (t ^ d * dirichletEnergy u) := by
  rw [dirichletEnergy_eq_setIntegral (scaleW1p0 ht (scaledOpen t Omega) Omega rfl u),
    dirichletEnergy_eq_setIntegral u]
  have hcongr : ∫ x in (scaledOpen t Omega : Set _),
      ‖W1p.gradient (scaleW1p0 ht (scaledOpen t Omega) Omega rfl u :
        W1p volume (scaledOpen t Omega) 2) x‖ ^ 2 =
      (t⁻¹) ^ 2 * ∫ x in (scaledOpen t Omega : Set _),
        ‖W1p.gradient (u : W1p volume Omega 2) (t⁻¹ • x)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gradient_scaleW1p0_ae ht (scaledOpen t Omega) Omega rfl u] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), mul_pow]
  rw [hcongr, setIntegral_comp_inv_smul_scaledOpen ht Omega
    (fun y ↦ ‖W1p.gradient (u : W1p volume Omega 2) y‖ ^ 2)]

/-- **Dilation scaling of variational Dirichlet eigenvalues**: for `0 < t`,
`dirichletVariationalEigenvalue (scaledOpen t Ω) n` equals
`t ^ (-2 : ℝ) * dirichletVariationalEigenvalue Ω n`. -/
theorem dirichletVariationalEigenvalue_scaledOpen {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue (scaledOpen t Omega) n =
      t ^ (-2 : ℝ) * dirichletVariationalEigenvalue Omega n := by
  refine dirichletVariationalEigenvalue_of_linearEquiv (scaleW1p0Equiv ht Omega)
    (Real.rpow_pos_of_pos ht (-2)).le (fun u ↦ ?_) n
  rw [scaleW1p0Equiv_apply, dirichletRayleighQuotient_def, dirichletRayleighQuotient_def,
    dirichletEnergy_scaleW1p0 ht Omega u, dirichletL2NormSq_scaleW1p0 ht Omega u,
    mul_div_assoc, mul_div_mul_left _ _ (pow_pos ht d).ne',
    show (t⁻¹) ^ 2 = t ^ (-2 : ℝ) by rw [Real.rpow_neg ht.le 2, Real.rpow_two, inv_pow]]

/-- **Dilation scaling on set interiors**: for `0 < t`,
`dirichletVariationalEigenvalue (Opens.interior (t • K)) n` equals
`t ^ (-2 : ℝ) * dirichletVariationalEigenvalue (Opens.interior K) n`. -/
theorem dirichletVariationalEigenvalue_interior_smul {d : ℕ} {t : ℝ} (ht : 0 < t)
    (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue (Opens.interior (t • K)) n =
      t ^ (-2 : ℝ) * dirichletVariationalEigenvalue (Opens.interior K) n := by
  rw [opensInterior_smul ht.ne' K, dirichletVariationalEigenvalue_scaledOpen ht]

private def affineIsoW1p0 {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d)))
    (h12 : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' Omega₂) :
    W1p0 volume Omega₂ 2 →ₗ[ℝ] W1p0 volume Omega₁ 2 :=
  { toFun := fun u ↦ ⟨W1p.compAffineIsometryEquivL (p := 2) g h12 u.val,
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule g h12 u.property⟩
    map_add' := fun u v ↦
      Subtype.ext ((W1p.compAffineIsometryEquivL (p := 2) g h12).map_add u.val v.val)
    map_smul' := fun r u ↦
      Subtype.ext ((W1p.compAffineIsometryEquivL (p := 2) g h12).map_smul r u.val) }

private def affineIsoW1p0Equiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d)))
    (h12 : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' Omega₂) :
    W1p0 volume Omega₂ 2 ≃ₗ[ℝ] W1p0 volume Omega₁ 2 :=
  have h21 : (Omega₂ : Set (EuclideanSpace ℝ (Fin d))) = g.symm ⁻¹' Omega₁ := by
    ext x; rw [Set.mem_preimage, h12, Set.mem_preimage, g.apply_symm_apply]
  { toFun := affineIsoW1p0 g Omega₁ Omega₂ h12
    invFun := affineIsoW1p0 g.symm Omega₂ Omega₁ h21
    map_add' := (affineIsoW1p0 g Omega₁ Omega₂ h12).map_add
    map_smul' := (affineIsoW1p0 g Omega₁ Omega₂ h12).map_smul
    left_inv := fun u ↦
      Subtype.ext (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g h12 h21 u.val)
    right_inv := fun v ↦
      Subtype.ext (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm h21 h12
          v.val) }

private theorem dirichletL2NormSq_affineIsoW1p0 {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d)))
    (h12 : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' Omega₂)
    (u : W1p0 volume Omega₂ 2) :
    dirichletL2NormSq (affineIsoW1p0 g Omega₁ Omega₂ h12 u) = dirichletL2NormSq u := by
  rw [dirichletL2NormSq_eq_setIntegral (affineIsoW1p0 g Omega₁ Omega₂ h12 u),
    dirichletL2NormSq_eq_setIntegral u]
  have hcongr : ∫ x in (Omega₁ : Set _),
      (W1p.value (affineIsoW1p0 g Omega₁ Omega₂ h12 u : W1p volume Omega₁ 2) x) ^ 2 =
      ∫ x in g ⁻¹' (Omega₂ : Set _), (W1p.value (u : W1p volume Omega₂ 2) (g x)) ^ 2 := by
    rw [← h12]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae g h12 u.val] with x hx
    change (W1p.value (W1p.compAffineIsometryEquivL (p := 2) g h12 u.val) x) ^ 2 = _
    rw [hx]
  rw [hcongr]
  exact g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
    (fun y ↦ (W1p.value (u : W1p volume Omega₂ 2) y) ^ 2) (Omega₂ : Set _)

private theorem dirichletEnergy_affineIsoW1p0 {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d)))
    (h12 : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' Omega₂)
    (u : W1p0 volume Omega₂ 2) :
    dirichletEnergy (affineIsoW1p0 g Omega₁ Omega₂ h12 u) = dirichletEnergy u := by
  rw [dirichletEnergy_eq_setIntegral (affineIsoW1p0 g Omega₁ Omega₂ h12 u),
    dirichletEnergy_eq_setIntegral u]
  have hcongr : ∫ x in (Omega₁ : Set _),
      ‖W1p.gradient (affineIsoW1p0 g Omega₁ Omega₂ h12 u : W1p volume Omega₁ 2) x‖ ^ 2 =
      ∫ x in g ⁻¹' (Omega₂ : Set _), ‖W1p.gradient (u : W1p volume Omega₂ 2) (g x)‖ ^ 2 := by
    rw [← h12]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae g h12 u.val] with x hx
    change ‖W1p.gradient (W1p.compAffineIsometryEquivL (p := 2) g h12 u.val) x‖ ^ 2 = _
    rw [hx, LinearIsometryEquiv.norm_map]
  rw [hcongr]
  exact g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
    (fun y ↦ ‖W1p.gradient (u : W1p volume Omega₂ 2) y‖ ^ 2) (Omega₂ : Set _)

private theorem dirichletVariationalEigenvalue_of_affineIsometryEquiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d)))
    (h12 : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' Omega₂) (n : ℕ) :
    dirichletVariationalEigenvalue Omega₁ n = dirichletVariationalEigenvalue Omega₂ n := by
  refine (dirichletVariationalEigenvalue_of_linearEquiv (affineIsoW1p0Equiv g Omega₁ Omega₂ h12)
    zero_le_one (fun u ↦ ?_) n).trans (one_mul _)
  change dirichletRayleighQuotient (affineIsoW1p0 g Omega₁ Omega₂ h12 u) =
    1 * dirichletRayleighQuotient u
  rw [dirichletRayleighQuotient_def, dirichletRayleighQuotient_def,
    dirichletEnergy_affineIsoW1p0 g Omega₁ Omega₂ h12 u,
    dirichletL2NormSq_affineIsoW1p0 g Omega₁ Omega₂ h12 u, one_mul]

/-- Spatial translation `v +ᵥ Ω = {x | x - v ∈ Ω}` of an open set in `EuclideanSpace ℝ (Fin d)`.
-/
def translatedOpen {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x | x - v ∈ Omega}, Omega.isOpen.preimage (continuous_id.sub continuous_const)⟩

/-- Definitional expansion of `Spectral.translatedOpen`. -/
theorem translatedOpen_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    translatedOpen v Omega =
      ⟨{x | x - v ∈ Omega}, Omega.isOpen.preimage (continuous_id.sub continuous_const)⟩ := by rfl

/-- Carrier set of `Spectral.translatedOpen`. -/
@[simp, grind =]
theorem coe_translatedOpen {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    (translatedOpen v Omega : Set (EuclideanSpace ℝ (Fin d))) = {x | x - v ∈ Omega} := by rfl

/-- Membership characterization for `Spectral.translatedOpen`. -/
@[simp, grind =]
theorem mem_translatedOpen_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ translatedOpen v Omega ↔ x - v ∈ Omega := by exact Iff.rfl

/-- `Opens.interior (v +ᵥ K) = translatedOpen v (Opens.interior K)`. -/
theorem opensInterior_vadd {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    Opens.interior (v +ᵥ K) = translatedOpen v (Opens.interior K) := by
  ext x
  change x ∈ Opens.interior (v +ᵥ K) ↔ x ∈ translatedOpen v (Opens.interior K)
  rw [Opens.mem_interior, mem_translatedOpen_iff, Opens.mem_interior]
  have himg : v +ᵥ K = (Homeomorph.addLeft v) '' K := (Set.image_vadd).symm
  rw [himg, ← (Homeomorph.addLeft v).image_interior]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨x - v, hx, by simp⟩⟩

/-- **Translation invariance of variational Dirichlet eigenvalues**:
`dirichletVariationalEigenvalue (translatedOpen v Ω) n = dirichletVariationalEigenvalue Ω n`. -/
theorem dirichletVariationalEigenvalue_translatedOpen {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (Omega : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue (translatedOpen v Omega) n =
      dirichletVariationalEigenvalue Omega n := by
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineIsometryEquiv.vaddConst ℝ (-v)
  have h12 : (translatedOpen v Omega : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' Omega := by
    ext x
    rw [coe_translatedOpen, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    change x - v ∈ Omega ↔ x + -v ∈ Omega
    rw [sub_eq_add_neg]
  exact dirichletVariationalEigenvalue_of_affineIsometryEquiv g (translatedOpen v Omega) Omega h12 n

/-- **Translation invariance on set interiors**:
`dirichletVariationalEigenvalue (Opens.interior (v +ᵥ K)) n` equals
`dirichletVariationalEigenvalue (Opens.interior K) n`. -/
theorem dirichletVariationalEigenvalue_interior_vadd {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue (Opens.interior (v +ᵥ K)) n =
      dirichletVariationalEigenvalue (Opens.interior K) n := by
  rw [opensInterior_vadd v K, dirichletVariationalEigenvalue_translatedOpen]

private def permLinearIsometry {d : ℕ} (σ : Fin d ≃ Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ x (σ i)
  have hnorm (x : EuclideanSpace ℝ (Fin d)) : ‖f x‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact le_of_eq (σ.sum_comp fun i ↦ ‖x i‖ ^ 2)
  have hnorm_inv (x : EuclideanSpace ℝ (Fin d)) :
      ‖WithLp.toLp 2 (fun i ↦ x (σ.symm i))‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact le_of_eq (σ.symm.sum_comp fun i ↦ ‖x i‖ ^ 2)
  LinearIsometryEquiv.ofBounds
    { toFun := f
      invFun := fun x ↦ WithLp.toLp 2 fun i ↦ x (σ.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; simp [f]
      right_inv := fun x ↦ by ext i; simp [f] } hnorm hnorm_inv

/-- Coordinate-permuted open set `{x | (i ↦ x (σ i)) ∈ Ω}` in `EuclideanSpace ℝ (Fin d)`. -/
def permOpen {d : ℕ} (σ : Fin d ≃ Fin d) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x | WithLp.toLp 2 (fun i ↦ x (σ i)) ∈ Omega},
    Omega.isOpen.preimage ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (σ i)))⟩

/-- Definitional expansion of `Spectral.permOpen`. -/
theorem permOpen_def {d : ℕ} (σ : Fin d ≃ Fin d) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    permOpen σ Omega =
      ⟨{x | WithLp.toLp 2 (fun i ↦ x (σ i)) ∈ Omega},
        Omega.isOpen.preimage ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (σ i)))⟩ := by rfl

/-- Carrier set of `Spectral.permOpen`. -/
@[simp, grind =]
theorem coe_permOpen {d : ℕ} (σ : Fin d ≃ Fin d) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    (permOpen σ Omega : Set (EuclideanSpace ℝ (Fin d))) =
      {x | WithLp.toLp 2 (fun i ↦ x (σ i)) ∈ Omega} := by rfl

/-- Membership characterization for `Spectral.permOpen`. -/
@[simp, grind =]
theorem mem_permOpen_iff {d : ℕ} (σ : Fin d ≃ Fin d) (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ permOpen σ Omega ↔ WithLp.toLp 2 (fun i ↦ x (σ i)) ∈ Omega := by exact Iff.rfl

/-- Coordinate permutation of an open box:
`permOpen σ (openBox a b) = openBox (a ∘ σ.symm) (b ∘ σ.symm)`. -/
theorem permOpen_openBox {d : ℕ} (σ : Fin d ≃ Fin d) (a b : Fin d → ℝ) :
    permOpen σ (openBox a b) = openBox (a ∘ σ.symm) (b ∘ σ.symm) := by
  ext x
  change x ∈ permOpen σ (openBox a b) ↔ x ∈ openBox (a ∘ σ.symm) (b ∘ σ.symm)
  rw [mem_permOpen_iff, mem_openBox_iff, mem_openBox_iff]
  exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ by simpa using h (σ i)⟩

/-- Coordinate permutation of an open box by `σ.symm`:
`permOpen σ.symm (openBox a b) = openBox (a ∘ σ) (b ∘ σ)`. -/
theorem permOpen_symm_openBox {d : ℕ} (σ : Fin d ≃ Fin d) (a b : Fin d → ℝ) :
    permOpen σ.symm (openBox a b) = openBox (a ∘ σ) (b ∘ σ) := by
  simpa using permOpen_openBox σ.symm a b

/-- **Coordinate-permutation invariance of variational Dirichlet eigenvalues**:
`dirichletVariationalEigenvalue (permOpen σ Ω) n = dirichletVariationalEigenvalue Ω n`. -/
theorem dirichletVariationalEigenvalue_permOpen {d : ℕ} (σ : Fin d ≃ Fin d)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue (permOpen σ Omega) n =
      dirichletVariationalEigenvalue Omega n := by
  have h12 : (permOpen σ Omega : Set (EuclideanSpace ℝ (Fin d))) =
      (permLinearIsometry σ).toAffineIsometryEquiv ⁻¹' Omega := by
    ext x; rfl
  exact dirichletVariationalEigenvalue_of_affineIsometryEquiv
    (permLinearIsometry σ).toAffineIsometryEquiv (permOpen σ Omega) Omega h12 n

/-- **Coordinate-permutation invariance on open boxes**:
`dirichletVariationalEigenvalue (openBox (a ∘ σ) (b ∘ σ)) n` equals
`dirichletVariationalEigenvalue (openBox a b) n`. -/
theorem dirichletVariationalEigenvalue_openBox_comp_equiv {d : ℕ} (σ : Fin d ≃ Fin d)
    (a b : Fin d → ℝ) (n : ℕ) :
    dirichletVariationalEigenvalue (openBox (a ∘ σ) (b ∘ σ)) n =
      dirichletVariationalEigenvalue (openBox a b) n := by
  rw [← permOpen_symm_openBox σ a b, dirichletVariationalEigenvalue_permOpen]

end DomainTransformations

end Spectral

end
