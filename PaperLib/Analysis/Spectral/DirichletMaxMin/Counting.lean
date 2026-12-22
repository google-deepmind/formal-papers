/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Variational Dirichlet Counting Function, Hilbert Eigenbasis, and Box Spectra

Develops the non-strict variational Dirichlet eigenvalue counting function
`N_Ω(λ) = #{k ≥ 1 | λ_k(Ω) ≤ λ}`, general Hilbert-eigenbasis identification for the Courant–Fischer
max-min eigenvalues `dirichletVariationalEigenvalue`, discrete spectral properties on bounded
nonempty open domains, and the exact lattice-ellipsoid spectrum, Pólya upper bound, and planar
quarter-ellipse lower bound on open coordinate boxes.

## Main declarations

* `TauCeti.PDE.dirichletCountingLe`, `TauCeti.PDE.dirichletCountingLe_def`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_bot`, `TauCeti.PDE.dirichletCountingLe_bot`,
  `TauCeti.PDE.dirichletCountingLe_eq_zero_of_neg`: non-strict Dirichlet eigenvalue counting
  function and empty-domain / negative-threshold evaluations.
* `TauCeti.PDE.setOf_dirichletVariationalEigenvalue_le_eq_Icc`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe`,
  `TauCeti.PDE.lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt`,
  `TauCeti.PDE.dirichletCountingLe_mono`, `TauCeti.PDE.dirichletCountingLe_mono_domain`,
  `TauCeti.PDE.le_dirichletCountingLe_self`,
  `TauCeti.PDE.dirichletCountingLe_eigenvalue_eq_iff_lt_succ`: initial-segment characterization,
  threshold equivalence, monotonicity, cluster lower bound, and simplicity criterion.
* `TauCeti.PDE.mul_dirichletL2NormSq_le_dirichletEnergy_of_ortho`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_and_counting_of_hilbertBasis`: Bessel–Parseval
  orthogonal-complement bound and general Hilbert-eigenbasis identification of eigenvalues,
  counting function, and multiplicities.
* `TauCeti.PDE.exists_dirichlet_hilbertBasis_of_isBounded`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_one_pos_of_isBounded`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded`,
  `TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_atTop_of_isBounded`,
  `TauCeti.PDE.finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded`,
  `TauCeti.PDE.dirichletCountingLe_eq_zero_of_nonpos_of_isBounded`,
  `TauCeti.PDE.isDirichletEigenvalue_laplacian_iff_exists_dirichletVariationalEigenvalue`:
  discrete variational Dirichlet spectrum on bounded open subsets of `ℝ^d` (`d ≥ 1`).
* `TauCeti.PDE.boxDomain_eq_openBox`, `TauCeti.PDE.volume_real_openBox`,
  `TauCeti.PDE.boxSineHilbertBasis`, `TauCeti.PDE.dirichletCountingLe_openBox_eq_ncard`,
  `TauCeti.PDE.ncard_dirichletVariationalEigenvalue_openBox_eq`,
  `TauCeti.PDE.dirichletCountingLe_openBox_le_weyl`,
  `TauCeti.PDE.sub_sqrt_le_dirichletCountingLe_openBox_two`: exact open-box sine Hilbert basis,
  lattice-ellipsoid counting and multiplicity formulas, Pólya's upper bound in arbitrary dimension,
  planar quarter-ellipse lower bound, and unit-square spectral benchmarks.

## References

* Eldar Sultanow, Andreas Hatziiliou, *Hearing the Sides: Recovering a Planar Rectangle from
  Eigenvalues*, arXiv:2511.23047 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter InnerProductSpace _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Non-Strict Counting Function and Threshold Characterizations -/

section CountingThresholds

/-- The non-strict variational Dirichlet eigenvalue counting function
`N_Ω(λ) = #{k ∈ ℕ | 1 ≤ k ∧ λ_k(Ω) ≤ λ}`. -/
def dirichletCountingLe {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) : ℕ :=
  {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam}.ncard

/-- Definitional unfolding of `dirichletCountingLe`. -/
theorem dirichletCountingLe_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCountingLe Omega lam =
      {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam}.ncard := by rfl

private theorem subsingleton_w1p0_bot {d : ℕ} :
    Subsingleton (W1p0 volume (⊥ : Opens (EuclideanSpace ℝ (Fin d))) 2) :=
  ⟨fun u v ↦ Subtype.ext <| W1p.ext_value <| Lp.ext <| by
    rw [ae_eq_bot.2 (by simp)]; exact Filter.eventually_bot⟩

/-- On the empty open set `⊥`, every variational max-min Dirichlet eigenvalue vanishes. -/
@[simp, grind =]
theorem dirichletVariationalEigenvalue_bot {d : ℕ} (k : ℕ) :
    dirichletVariationalEigenvalue (⊥ : Opens (EuclideanSpace ℝ (Fin d))) k = 0 := by
  rw [dirichletVariationalEigenvalue_def]
  have := subsingleton_w1p0_bot (d := d)
  have hempty : {m : ℝ | ∃ (F : W1p0 volume (⊥ : Opens (EuclideanSpace ℝ (Fin d))) 2 →ₗ[ℝ]
      (Fin (k - 1) → ℝ)),
      (LinearMap.ker F : Set (W1p0 volume (⊥ : Opens (EuclideanSpace ℝ (Fin d))) 2)).Nontrivial ∧
      subspaceRayleighInf (LinearMap.ker F) = m} = ∅ := by
    ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨x, _, y, _, hxy⟩, _⟩; exact hxy (Subsingleton.elim x y)
  rw [hempty, Real.sSup_empty]

/-- On the empty open set `⊥`, `dirichletCountingLe ⊥ lam = 0` for every `lam ∈ ℝ`. -/
@[simp, grind =]
theorem dirichletCountingLe_bot {d : ℕ} (lam : ℝ) :
    dirichletCountingLe (⊥ : Opens (EuclideanSpace ℝ (Fin d))) lam = 0 := by
  rw [dirichletCountingLe_def]; simp_rw [dirichletVariationalEigenvalue_bot]
  rcases lt_or_ge lam 0 with hlam | hlam
  · rw [show {k : ℕ | 1 ≤ k ∧ (0 : ℝ) ≤ lam} = ∅ by ext; simp [hlam.not_ge], Set.ncard_empty]
  · rw [show {k : ℕ | 1 ≤ k ∧ (0 : ℝ) ≤ lam} = Set.Ici 1 by ext; simp [hlam]]
    exact (Set.Ici_infinite 1).ncard

/-- For every negative threshold `lam < 0`, `dirichletCountingLe Omega lam = 0`. -/
theorem dirichletCountingLe_eq_zero_of_neg {d : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) {lam : ℝ} (hlam : lam < 0) :
    dirichletCountingLe Omega lam = 0 := by
  rw [dirichletCountingLe_def, show {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam} =
    ∅ from eq_empty_of_forall_notMem fun k hk ↦
      (hlam.trans_le (dirichletVariationalEigenvalue_nonneg Omega k)).not_ge hk.2, Set.ncard_empty]

/-- Whenever the sublevel set `{k ≥ 1 | λ_k(Ω) ≤ λ}` on a nonempty open set `Ω` is finite, it
equals the initial interval `Set.Icc 1 (dirichletCountingLe Ω λ)`. -/
theorem setOf_dirichletVariationalEigenvalue_le_eq_Icc {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {lam : ℝ}
    (hfin : {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam}.Finite) :
    {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam} =
      Set.Icc 1 (dirichletCountingLe Omega lam) := by
  set S : Set ℕ := {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam}
  have hdown : ∀ {j k : ℕ}, 1 ≤ j → j ≤ k → k ∈ S → j ∈ S := fun hj hjk hk ↦
    ⟨hj, (dirichletVariationalEigenvalue_mono hne hjk).trans hk.2⟩
  ext k; simp only [Set.mem_Icc, dirichletCountingLe_def]
  change k ∈ S ↔ 1 ≤ k ∧ k ≤ S.ncard
  refine ⟨fun hk ↦ ⟨hk.1, ?_⟩, fun ⟨hk1, hkle⟩ ↦ ?_⟩
  · have hcard := Set.ncard_le_ncard (fun j (hj : j ∈ Set.Icc 1 k) ↦ hdown hj.1 hj.2 hk) hfin
    have hIcc : (Set.Icc 1 k).ncard = k := by
      rw [← Finset.coe_Icc 1 k, Set.ncard_coe_finset, Nat.card_Icc]; omega
    omega
  · by_contra hnot
    have hsub : S ⊆ Set.Icc 1 (k - 1) := fun j hj ↦
      ⟨hj.1, by by_contra hlt; exact hnot (hdown hk1 (by omega) hj)⟩
    have hcard := Set.ncard_le_ncard hsub (Set.finite_Icc 1 (k - 1))
    have hIcc : (Set.Icc 1 (k - 1)).ncard = k - 1 := by
      rw [← Finset.coe_Icc 1 (k - 1), Set.ncard_coe_finset, Nat.card_Icc]; omega
    omega

/-- Initial-segment threshold equivalence: for `k ≥ 1` on nonempty `Ω` with finite sublevel set at
`lam`, `λ_k(Ω) ≤ lam ↔ k ≤ N_Ω(lam)`. -/
theorem dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {lam : ℝ}
    (hfin : {j : ℕ | 1 ≤ j ∧ dirichletVariationalEigenvalue Omega j ≤ lam}.Finite)
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletVariationalEigenvalue Omega k ≤ lam ↔ k ≤ dirichletCountingLe Omega lam := by
  have hmem : k ∈ {j : ℕ | 1 ≤ j ∧ dirichletVariationalEigenvalue Omega j ≤ lam} ↔
      k ∈ Set.Icc 1 (dirichletCountingLe Omega lam) := by
    rw [setOf_dirichletVariationalEigenvalue_le_eq_Icc hne hfin]
  simpa only [mem_ofPred_eq, Set.mem_Icc, hk, true_and] using hmem

/-- Contrapositive strict threshold equivalence: for `k ≥ 1` on nonempty `Ω` with finite sublevel
set at `lam`, `lam < λ_k(Ω) ↔ N_Ω(lam) < k`. -/
theorem lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {lam : ℝ}
    (hfin : {j : ℕ | 1 ≤ j ∧ dirichletVariationalEigenvalue Omega j ≤ lam}.Finite)
    {k : ℕ} (hk : 1 ≤ k) :
    lam < dirichletVariationalEigenvalue Omega k ↔ dirichletCountingLe Omega lam < k := by
  rw [← not_le, dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne hfin hk, not_le]

/-- Monotonicity of `dirichletCountingLe` in the spectral threshold `lam`. -/
theorem dirichletCountingLe_mono {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {lam₁ lam₂ : ℝ}
    (hfin : {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam₂}.Finite)
    (h : lam₁ ≤ lam₂) :
    dirichletCountingLe Omega lam₁ ≤ dirichletCountingLe Omega lam₂ := by
  rw [dirichletCountingLe_def, dirichletCountingLe_def]
  exact Set.ncard_le_ncard (fun _ hk ↦ ⟨hk.1, hk.2.trans h⟩) hfin

/-- Domain monotonicity of `dirichletCountingLe`: if `Ω₁ ⊆ Ω₂` with `Ω₁` nonempty and the sublevel
set on `Ω₂` at `lam` is finite, then `N_{Ω₁}(lam) ≤ N_{Ω₂}(lam)`. -/
theorem dirichletCountingLe_mono_domain {d : ℕ}
    {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Omega₁ ≤ Omega₂) (hne₁ : (Omega₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ}
    (hfin₂ : {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega₂ k ≤ lam}.Finite) :
    dirichletCountingLe Omega₁ lam ≤ dirichletCountingLe Omega₂ lam := by
  rw [dirichletCountingLe_def, dirichletCountingLe_def]
  exact Set.ncard_le_ncard
    (fun k hk ↦ ⟨hk.1, (dirichletVariationalEigenvalue_anti_domain hsub hne₁ k).trans hk.2⟩) hfin₂

/-- Cluster lower bound: for `k ≥ 1` on nonempty `Ω` with finite sublevel set at `λ_k(Ω)`,
`k ≤ N_Ω(λ_k(Ω))`. -/
theorem le_dirichletCountingLe_self {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {k : ℕ} (hk : 1 ≤ k)
    (hfin : {j : ℕ | 1 ≤ j ∧
      dirichletVariationalEigenvalue Omega j ≤ dirichletVariationalEigenvalue Omega k}.Finite) :
    k ≤ dirichletCountingLe Omega (dirichletVariationalEigenvalue Omega k) :=
  (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne hfin hk).mp le_rfl

/-- Spectral gap / simplicity criterion at index `k ≥ 1`: on nonempty `Ω` with finite sublevel set
at `λ_{k+1}(Ω)`, `N_Ω(λ_k(Ω)) = k` if and only if `λ_k(Ω) < λ_{k+1}(Ω)`. -/
theorem dirichletCountingLe_eigenvalue_eq_iff_lt_succ {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {k : ℕ} (hk : 1 ≤ k)
    (hfin : {j : ℕ | 1 ≤ j ∧
      dirichletVariationalEigenvalue Omega j ≤
        dirichletVariationalEigenvalue Omega (k + 1)}.Finite) :
    dirichletCountingLe Omega (dirichletVariationalEigenvalue Omega k) = k ↔
      dirichletVariationalEigenvalue Omega k < dirichletVariationalEigenvalue Omega (k + 1) := by
  have hfin_k : {j : ℕ | 1 ≤ j ∧
      dirichletVariationalEigenvalue Omega j ≤ dirichletVariationalEigenvalue Omega k}.Finite :=
    hfin.subset fun _ hj ↦
      ⟨hj.1, hj.2.trans (dirichletVariationalEigenvalue_mono hne (Nat.le_succ k))⟩
  have hge := le_dirichletCountingLe_self hne hk hfin_k
  have hlt :=
    lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt hne hfin_k (by omega : 1 ≤ k + 1)
  rw [hlt]; omega

end CountingThresholds

/-! ### General Hilbert-Eigenbasis Identification and Bounded-Domain Spectrum -/

section HilbertEigenbasis

private theorem orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private theorem dirichletBilin_sum_left {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → W1p0 volume Omega 2) (v : W1p0 volume Omega 2) :
    dirichletBilin (∑ i ∈ s, f i) v = ∑ i ∈ s, dirichletBilin (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      ← zero_smul ℝ (0 : W1p0 volume Omega 2), dirichletBilin_smul_left, zero_mul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, dirichletBilin_add_left, ih, Finset.sum_insert ha]

private theorem dirichletBilin_sum_right {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (u : W1p0 volume Omega 2) (s : Finset ι) (f : ι → W1p0 volume Omega 2) :
    dirichletBilin u (∑ i ∈ s, f i) = ∑ i ∈ s, dirichletBilin u (f i) := by
  rw [dirichletBilin_comm, dirichletBilin_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ dirichletBilin_comm _ _

private theorem dirichletL2Inner_sum_left {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (f : ι → W1p0 volume Omega 2) (v : W1p0 volume Omega 2) :
    dirichletL2Inner (∑ i ∈ s, f i) v = ∑ i ∈ s, dirichletL2Inner (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      ← zero_smul ℝ (0 : W1p0 volume Omega 2), dirichletL2Inner_smul_left, zero_mul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, dirichletL2Inner_add_left, ih, Finset.sum_insert ha]

private theorem norm_sq_map_sub {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : V →ₗ[ℝ] H) (u v : V) :
    ‖L (u - v)‖ ^ 2 = ‖L u‖ ^ 2 - 2 * ⟪L v, L u⟫_ℝ + ‖L v‖ ^ 2 := by
  rw [map_sub, norm_sub_sq_real, real_inner_comm]

private theorem dirichletEnergy_sub_eq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p0 volume Omega 2) :
    dirichletEnergy (u - v) =
      dirichletEnergy u - 2 * dirichletBilin v u + dirichletEnergy v := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, ← dirichletEnergy_def, ← dirichletBilin_def] using
    norm_sq_map_sub ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
      (w1p0Submodule volume Omega 2).toSubmodule.subtype) u v

private theorem exists_nonzero_mem_inter_ker_w1p0 {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {L : Submodule ℝ (W1p0 volume Omega 2)} [FiniteDimensional ℝ L]
    {m : ℕ} (hm : m < Module.finrank ℝ L) (F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ u ∈ L, u ≠ 0 ∧ u ∈ LinearMap.ker F := by
  let G : L →ₗ[ℝ] (Fin m → ℝ) := F.comp L.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker G
  have hrg : Module.finrank ℝ (LinearMap.range G) ≤ m :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨⟨u, huL⟩, huG⟩, hune⟩ := exists_ne (0 : LinearMap.ker G)
  exact ⟨u, huL, fun h ↦ hune (Subtype.ext (Subtype.ext h)),
    by simpa [G, LinearMap.mem_ker] using huG⟩

private theorem upper_and_bddAbove_of_orthonormal_eigenfamily {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {Φ : Fin (k + 1) → W1p0 volume Omega 2} {ν : Fin (k + 1) → ℝ} {M : ℝ} (hM : ∀ i, ν i ≤ M)
    (hortho : ∀ i j, dirichletL2Inner (Φ i) (Φ j) = if i = j then 1 else 0)
    (heig : ∀ i j, dirichletBilin (Φ i) (Φ j) = if i = j then ν i else 0) :
    dirichletVariationalEigenvalue Omega (k + 1) ≤ M ∧
      BddAbove {m : ℝ | ∃ (F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin k → ℝ)),
        (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial ∧
        subspaceRayleighInf (LinearMap.ker F) = m} := by
  have hli : LinearIndependent ℝ Φ :=
    linearIndependent_of_almostOrthonormalL2 (ε₀ := 0) le_rfl (by simp) fun i j ↦ by
      rw [hortho i j, sub_self, abs_zero]
  let L : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hrank : Module.finrank ℝ L = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hray_le : ∀ u ∈ L, u ≠ 0 → dirichletRayleighQuotient u ≤ M := fun u huL hu0 ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huL
    have hL2 : dirichletL2NormSq (∑ i : Fin (k + 1), c i • Φ i) = ∑ i, (c i) ^ 2 := by
      rw [← dirichletL2Inner_self, dirichletL2Inner_sum_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dirichletL2Inner_smul_left, dirichletL2Inner_comm, dirichletL2Inner_sum_left,
        Finset.sum_eq_single i
          (fun j _ hji ↦ by rw [dirichletL2Inner_smul_left, hortho j i, ite_eq_right hji, mul_zero])
          (fun h ↦ (h (Finset.mem_univ i)).elim),
        dirichletL2Inner_smul_left, hortho i i, ite_eq_left rfl, mul_one, sq]
    have hEn : dirichletEnergy (∑ i : Fin (k + 1), c i • Φ i) = ∑ i, ν i * (c i) ^ 2 := by
      rw [← dirichletBilin_self, dirichletBilin_sum_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dirichletBilin_smul_left, dirichletBilin_sum_right,
        Finset.sum_eq_single i
          (fun j _ hji ↦ by
            rw [dirichletBilin_smul_right, heig i j, ite_eq_right hji.symm, mul_zero])
          (fun h ↦ (h (Finset.mem_univ i)).elim),
        dirichletBilin_smul_right, heig i i, ite_eq_left rfl]; ring
    rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hu0),
      hEn, hL2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
  refine ⟨dirichletVariationalEigenvalue_le_of_finrank (by omega : 1 ≤ k + 1) hrank hray_le,
    ⟨M, ?_⟩⟩
  rintro _ ⟨F, _, rfl⟩
  obtain ⟨u, huL, hu0, huF⟩ := exists_nonzero_mem_inter_ker_w1p0 (L := L) (by omega) F
  exact (subspaceRayleighInf_le huF hu0).trans (hray_le u huL hu0)

/-- **Bessel–Parseval lower bound on orthogonal complements in `W^{1,2}_0(Ω)`**: if `(basis, μ,
eigvec)` is an `L²(Ω)`-orthonormal `W^{1,2}_0(Ω)` eigenbasis with nondecreasing eigenvalues `μ`,
then every `v ∈ W^{1,2}_0(Ω)` orthogonal in `L²(Ω)` to `basis 0, …, basis (k - 1)` satisfies
`μ k * dirichletL2NormSq v ≤ dirichletEnergy v`. -/
theorem mul_dirichletL2NormSq_le_dirichletEnergy_of_ortho {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone μ)
    (hval : ∀ j, W1p.value (eigvec j : W1p volume Omega 2) = basis j)
    (heig : ∀ j (v : W1p0 volume Omega 2),
      dirichletBilin (eigvec j) v = μ j * dirichletL2Inner (eigvec j) v)
    (k : ℕ) (v : W1p0 volume Omega 2)
    (hortho : ∀ i < k, ⟪basis i, W1p.value (v : W1p volume Omega 2)⟫_ℝ = 0) :
    μ k * dirichletL2NormSq v ≤ dirichletEnergy v := by
  let c : ℕ → ℝ := fun j ↦ basis.repr (W1p.value (v : W1p volume Omega 2)) j
  have hc_eq (j : ℕ) : c j = ⟪basis j, W1p.value (v : W1p volume Omega 2)⟫_ℝ :=
    basis.repr_apply_apply _ j
  have hae (i j : ℕ) : dirichletBilin (eigvec i) (eigvec j) = if i = j then μ i else 0 := by
    rw [heig i (eigvec j), dirichletL2Inner_def, hval i, hval j,
      orthonormal_inner_eq_ite basis.orthonormal i j]; split_ifs <;> ring
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 ≤ dirichletEnergy v := by
    have hsNv : dirichletBilin (∑ j ∈ Finset.range N, c j • eigvec j) v =
        ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      rw [dirichletBilin_sum_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dirichletBilin_smul_left, heig j v, dirichletL2Inner_def, hval j, ← hc_eq j]; ring
    have hsNsN : dirichletEnergy (∑ j ∈ Finset.range N, c j • eigvec j) =
        ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      rw [← dirichletBilin_self, dirichletBilin_sum_left]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [dirichletBilin_smul_left, dirichletBilin_sum_right,
        Finset.sum_congr rfl fun x _ ↦ dirichletBilin_smul_right (c x) (eigvec j) (eigvec x),
        Finset.sum_eq_single j
          (fun x _ hxj ↦ by rw [hae j x, ite_eq_right hxj.symm, mul_zero])
          (fun h ↦ (h hj).elim), hae j j, ite_eq_left rfl]; ring
    have hnn := dirichletEnergy_nonneg (v - ∑ j ∈ Finset.range N, c j • eigvec j)
    rw [dirichletEnergy_sub_eq, hsNv, hsNsN] at hnn; linarith
  have hpartial (N : ℕ) : μ k * ∑ j ∈ Finset.range N, (c j) ^ 2 ≤ dirichletEnergy v := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · simp [hc_eq, hortho j hjk]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hparseval : HasSum (fun j : ℕ ↦ (c j) ^ 2) (dirichletL2NormSq v) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (basis.repr (W1p.value (v : W1p volume Omega 2)))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map, ← dirichletL2NormSq_def] at h
    exact h.congr_fun fun j ↦ by simp [c, Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (μ k)) (Eventually.of_forall hpartial)

/-- **General Hilbert-eigenbasis identification**: if `(basis, μ, eigvec)` is an `L²(Ω)`-orthonormal
`W^{1,2}_0(Ω)` eigenbasis with nondecreasing divergent eigenvalues `μ`, then
`dirichletVariationalEigenvalue Ω (k + 1) = μ k` for all `k ∈ ℕ`, every sublevel set is finite,
`dirichletCountingLe Ω lam = {j | μ j ≤ lam}.ncard`, and the variational multiplicity of every
`r ∈ ℝ` equals `{j | μ j = r}.ncard`. -/
theorem dirichletVariationalEigenvalue_and_counting_of_hilbertBasis {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone μ) (htend : Tendsto μ atTop atTop)
    (hval : ∀ j, W1p.value (eigvec j : W1p volume Omega 2) = basis j)
    (heig : ∀ j (v : W1p0 volume Omega 2),
      dirichletBilin (eigvec j) v = μ j * dirichletL2Inner (eigvec j) v) :
    (∀ k, dirichletVariationalEigenvalue Omega (k + 1) = μ k) ∧
    (∀ lam, {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam}.Finite) ∧
    (∀ lam, dirichletCountingLe Omega lam = {j : ℕ | μ j ≤ lam}.ncard) ∧
    (∀ r, {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k = r}.ncard =
      {j : ℕ | μ j = r}.ncard) := by
  have hortho_inner (i j : ℕ) : dirichletL2Inner (eigvec i) (eigvec j) = if i = j then 1 else 0 :=
    by rw [dirichletL2Inner_def, hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  have heig_bilin (i j : ℕ) : dirichletBilin (eigvec i) (eigvec j) = if i = j then μ i else 0 := by
    rw [heig i (eigvec j), hortho_inner i j]; split_ifs <;> ring
  have heq_eig : ∀ k, dirichletVariationalEigenvalue Omega (k + 1) = μ k := fun k ↦ by
    obtain ⟨hup, hbdd⟩ := upper_and_bddAbove_of_orthonormal_eigenfamily
      (Φ := fun i : Fin (k + 1) ↦ eigvec i.val) (ν := fun i : Fin (k + 1) ↦ μ i.val)
      (M := μ k) (fun i ↦ hmono (Nat.lt_succ_iff.mp i.isLt))
      (fun i j ↦ by simpa only [Fin.ext_iff] using hortho_inner i.val j.val)
      (fun i j ↦ by simpa only [Fin.ext_iff] using heig_bilin i.val j.val)
    refine le_antisymm hup ?_
    rw [dirichletVariationalEigenvalue_def, Nat.add_sub_cancel]
    let F₀ : W1p0 volume Omega 2 →ₗ[ℝ] (Fin k → ℝ) :=
      LinearMap.pi fun i : Fin k ↦ (innerSL ℝ (basis i.val)).toLinearMap.comp
        (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap
    have heigk_ne : eigvec k ≠ 0 := fun h0 ↦ by
      have h1 : ‖basis k‖ = 1 := basis.orthonormal.1 k
      rw [← hval k, ← W1p0.valueL_apply, h0, map_zero, norm_zero] at h1; norm_num at h1
    have heigk_ker : eigvec k ∈ LinearMap.ker F₀ := LinearMap.mem_ker.mpr <| funext fun i ↦ by
      simp only [F₀, LinearMap.pi_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
        Function.comp_apply, W1p0.valueL_apply, innerSL_apply_apply, Pi.zero_apply, hval k]
      exact basis.orthonormal.2 (ne_of_lt i.isLt)
    have hker_nt : (LinearMap.ker F₀ : Set (W1p0 volume Omega 2)).Nontrivial :=
      ⟨eigvec k, heigk_ker, 0, (LinearMap.ker F₀).zero_mem, heigk_ne⟩
    refine (le_subspaceRayleighInf hker_nt fun v hvF hv0 ↦ ?_).trans
      (le_csSup hbdd ⟨F₀, hker_nt, rfl⟩)
    rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hv0)]
    refine mul_dirichletL2NormSq_le_dirichletEnergy_of_ortho hmono hval heig k v fun i hi ↦ ?_
    simpa only [F₀, LinearMap.pi_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
      Function.comp_apply, W1p0.valueL_apply, innerSL_apply_apply, Pi.zero_apply] using
      congrFun (LinearMap.mem_ker.mp hvF) ⟨i, hi⟩
  have himg_pred (P : ℝ → Prop) :
      {k : ℕ | 1 ≤ k ∧ P (dirichletVariationalEigenvalue Omega k)} =
        (· + 1) '' {j : ℕ | P (μ j)} := by
    ext k; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hk1, hkP⟩ ↦ ⟨k - 1, ?_, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ ?_⟩
    · have hk_eq : (k - 1) + 1 = k := by omega
      rwa [← heq_eig (k - 1), hk_eq]
    · subst hjk; exact ⟨by omega, by rwa [heq_eig j]⟩
  have hfin_μ (lam : ℝ) : {j : ℕ | μ j ≤ lam}.Finite := by
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp htend (lam + 1)).exists_forall_of_atTop
    refine (Set.finite_Iio M).subset fun j (hj : μ j ≤ lam) ↦ ?_
    by_contra hge; rw [Set.mem_Iio] at hge; linarith [hj, hM j (not_lt.mp hge)]
  exact ⟨heq_eig,
    fun lam ↦ by rw [himg_pred (· ≤ lam)]; exact (hfin_μ lam).image (· + 1),
    fun lam ↦ by rw [dirichletCountingLe_def, himg_pred (· ≤ lam),
      Set.ncard_image_of_injective _ (add_left_injective 1)],
    fun r ↦ by rw [himg_pred (· = r), Set.ncard_image_of_injective _ (add_left_injective 1)]⟩

/-- **Existence of a variational Dirichlet eigenbasis on bounded domains**: on any nonempty bounded
open set `Ω ⊆ ℝ^d` (`d ≥ 1`), there exist an `L²(Ω)`-orthonormal Hilbert basis `basis`, a strictly
positive nondecreasing divergent sequence `μ`, and weak eigenfunctions `eigvec : ℕ → W^{1,2}_0(Ω)`
satisfying `dirichletVariationalEigenvalue Ω (k + 1) = μ k` and exhausting the weak Dirichlet
eigenvalues of `-Δ`. -/
theorem exists_dirichlet_hilbertBasis_of_isBounded {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
      (μ : ℕ → ℝ) (eigvec : ℕ → W1p0 volume Omega 2),
      0 < μ 0 ∧ Monotone μ ∧ Tendsto μ atTop atTop ∧
      (∀ k, W1p.value (eigvec k : W1p volume Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        dirichletBilin (eigvec k) v = μ k * dirichletL2Inner (eigvec k) v) ∧
      (∀ k, dirichletVariationalEigenvalue Omega (k + 1) = μ k) ∧
      ∀ r : ℝ, IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 r ↔ ∃ k, μ k = r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hbd hne).elim
    fun basis h ↦ h.elim fun μ h ↦ h.elim fun eigvec h ↦ ?_
  have heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      dirichletBilin (eigvec k) v = μ k * dirichletL2Inner (eigvec k) v := fun k v ↦ by
    rw [dirichletBilin_eq_energyFormH1, dirichletL2Inner_def]; exact h.2.2.2.2.2.1 k v
  exact ⟨basis, μ, eigvec, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, heig,
    (dirichletVariationalEigenvalue_and_counting_of_hilbertBasis h.2.1 h.2.2.1 h.2.2.2.2.1 heig).1,
    h.2.2.2.2.2.2⟩

/-- On any nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), the first variational Dirichlet
eigenvalue is strictly positive. -/
theorem dirichletVariationalEigenvalue_one_pos_of_isBounded {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < dirichletVariationalEigenvalue Omega 1 := by
  obtain ⟨_, _, _, hpos0, _, _, _, _, hcf, _⟩ := exists_dirichlet_hilbertBasis_of_isBounded hbd hne
  simpa only [zero_add, hcf 0] using hpos0

/-- On any nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), every variational Dirichlet eigenvalue
`λ_k(Ω)` (`k ≥ 1`) is strictly positive. -/
theorem dirichletVariationalEigenvalue_pos_of_isBounded {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    0 < dirichletVariationalEigenvalue Omega k :=
  (dirichletVariationalEigenvalue_one_pos_of_isBounded hbd hne).trans_le
    (dirichletVariationalEigenvalue_mono hne hk)

/-- On any nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `dirichletVariationalEigenvalue Ω k → ∞`
as `k → ∞`. -/
theorem tendsto_dirichletVariationalEigenvalue_atTop_of_isBounded {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Tendsto (dirichletVariationalEigenvalue Omega) atTop atTop := by
  obtain ⟨_, _, _, _, _, htend, _, _, hcf, _⟩ := exists_dirichlet_hilbertBasis_of_isBounded hbd hne
  rw [tendsto_atTop_atTop] at htend ⊢
  intro b; obtain ⟨M, hM⟩ := htend b
  refine ⟨M + 1, fun k hk ↦ ?_⟩
  have hk_eq : (k - 1) + 1 = k := by omega
  rw [← hk_eq, hcf (k - 1)]; exact hM (k - 1) (by omega)

/-- On any nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), only finitely many variational Dirichlet
eigenvalues lie at or below any threshold `lam`. -/
theorem finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (lam : ℝ) :
    {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤ lam}.Finite := by
  obtain ⟨_, _, _, _, hmono, htend, hval, heig, _, _⟩ :=
    exists_dirichlet_hilbertBasis_of_isBounded hbd hne
  exact (dirichletVariationalEigenvalue_and_counting_of_hilbertBasis hmono htend hval heig).2.1 lam

/-- On any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `dirichletCountingLe Ω lam = 0` whenever
`lam ≤ 0`. -/
theorem dirichletCountingLe_eq_zero_of_nonpos_of_isBounded {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) {lam : ℝ} (hlam : lam ≤ 0) :
    dirichletCountingLe Omega lam = 0 := by
  rcases (Omega : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hempty | hne
  · have hbot : Omega = ⊥ := Opens.ext hempty
    rw [hbot, dirichletCountingLe_bot]
  · rw [dirichletCountingLe_def, show {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Omega k ≤
      lam} = ∅ from eq_empty_of_forall_notMem fun k hk ↦
        (hlam.trans_lt (dirichletVariationalEigenvalue_pos_of_isBounded hbd hne hk.1)).not_ge hk.2,
      Set.ncard_empty]

/-- On any nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `r` is a weak Dirichlet eigenvalue of
`-Δ` if and only if `r = dirichletVariationalEigenvalue Ω k` for some `k ≥ 1`. -/
theorem isDirichletEigenvalue_laplacian_iff_exists_dirichletVariationalEigenvalue {d : ℕ}
    [NeZero d] {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (r : ℝ) :
    IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 r ↔
      ∃ k ≥ 1, dirichletVariationalEigenvalue Omega k = r := by
  obtain ⟨_, _, _, _, _, _, _, _, hcf, hiff⟩ := exists_dirichlet_hilbertBasis_of_isBounded hbd hne
  rw [hiff r]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j + 1, by omega, (hcf j).trans hj⟩, fun ⟨k, hk1, hk⟩ ↦ ⟨k - 1, ?_⟩⟩
  have hk_eq : (k - 1) + 1 = k := by omega
  rw [← hcf (k - 1), hk_eq, hk]

end HilbertEigenbasis

/-! ### Exact Open-Box Variational Spectrum, Pólya Upper Bound, and Planar Lower Bound -/

section OpenBoxVariationalSpectrum

/-- `TauCeti.PDE.boxDomain` coincides with `TauCeti.PDE.openBox` on `EuclideanSpace ℝ (Fin d)`. -/
theorem boxDomain_eq_openBox {d : ℕ} (a b : Fin d → ℝ) :
    boxDomain a b = openBox a b := by ext x; simp [Set.mem_Ioo]

/-- Real-valued Lebesgue volume of an open coordinate box `∏ᵢ (aᵢ, bᵢ)` when `aᵢ ≤ bᵢ`. -/
theorem volume_real_openBox {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    (volume (openBox a b : Set (EuclideanSpace ℝ ι))).toReal = ∏ i : ι, (b i - a i) := by
  rw [volume_openBox hab,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hab i))]

private def posModeEquiv (d : ℕ) : {m : Fin d → ℕ // ∀ i, 0 < m i} ≃ (Fin d → ℕ) where
  toFun m i := m.val i - 1
  invFun k := ⟨fun i ↦ k i + 1, fun _ ↦ Nat.succ_pos _⟩
  left_inv m := Subtype.ext (funext fun i ↦ Nat.sub_add_cancel (m.property i))
  right_inv _ := funext fun _ ↦ rfl

/-- Orthonormal Hilbert basis of `L²(∏ᵢ (aᵢ, bᵢ))` indexed by positive mode tuples
`{m : Fin d → ℕ // ∀ i, 0 < m i}`, given by the normalized product Dirichlet sine modes. -/
def boxSineHilbertBasis {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    HilbertBasis {m : Fin d → ℕ // ∀ i, 0 < m i} ℝ
      (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))) :=
  HilbertBasis.mk
    ((openBoxSineHilbertBasis hab).orthonormal.comp (posModeEquiv d) (posModeEquiv d).injective)
    (by rw [(posModeEquiv d).surjective.range_comp, (openBoxSineHilbertBasis hab).dense_span])

/-- Evaluation of `boxSineHilbertBasis` in terms of `openBoxSineModeLp`. -/
@[simp, grind =]
theorem boxSineHilbertBasis_apply {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (m : {m : Fin d → ℕ // ∀ i, 0 < m i}) :
    boxSineHilbertBasis hab m = openBoxSineModeLp hab (fun i ↦ m.val i - 1) := by
  simp [boxSineHilbertBasis, posModeEquiv]

/-- Almost-everywhere representative of `boxSineHilbertBasis hab m`: it agrees with
`normalizedBoxSineMode a b m.1` on `openBox a b`. -/
theorem coeFn_boxSineHilbertBasis {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (m : {m : Fin d → ℕ // ∀ i, 0 < m i}) :
    ⇑(boxSineHilbertBasis hab m) =ᵐ[volume.restrict
      (openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
      normalizedBoxSineMode a b m.val := by
  rw [boxSineHilbertBasis_apply]
  have hm_eq : (fun i : Fin d ↦ (m.val i - 1) + 1) = m.val :=
    funext fun i ↦ Nat.sub_add_cancel (m.property i)
  simpa only [hm_eq] using coeFn_openBoxSineModeLp hab (fun i ↦ m.val i - 1)

/-- Every mode of `boxSineHilbertBasis hab` is the `L²`-value of a weak Dirichlet eigenfunction in
`W^{1,2}_0(openBox a b)` with eigenvalue `∑ i, (mᵢ π / (bᵢ - aᵢ))²`. -/
theorem exists_w1p0_boxSineHilbertBasis {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (m : {m : Fin d → ℕ // ∀ i, 0 < m i}) :
    ∃ u : W1p0 volume (openBox a b) 2,
      W1p.value (u : W1p volume (openBox a b) 2) = boxSineHilbertBasis hab m ∧
      ∀ v : W1p0 volume (openBox a b) 2,
        dirichletBilin u v =
          (∑ i : Fin d, ((m.val i : ℝ) * Real.pi / (b i - a i)) ^ 2) * dirichletL2Inner u v := by
  obtain ⟨u, hval, heig⟩ := exists_w1p0_openBoxSineHilbertBasis hab (fun i ↦ m.val i - 1)
  refine ⟨u, by rw [boxSineHilbertBasis_apply, ← openBoxSineHilbertBasis_apply]; exact hval,
    fun v ↦ ?_⟩
  rw [dirichletBilin_eq_energyFormH1, dirichletL2Inner_def, heig v, openBoxDirichletEigenvalue_def]
  exact congrArg (· * _)
    (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.sub_add_cancel (m.property i)])

private theorem exists_nat_enumeration_openBox {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    ∃ (e : ℕ ≃ (Fin d → ℕ)),
      (∀ lam : ℝ, dirichletCountingLe (openBox a b) lam =
        {j : ℕ | openBoxDirichletEigenvalue a b (e j) ≤ lam}.ncard) ∧
      (∀ r : ℝ, {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue (openBox a b) k = r}.ncard =
        {j : ℕ | openBoxDirichletEigenvalue a b (e j) = r}.ncard) := by
  obtain ⟨e, B, hmono, htend, hB, _⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  have hex (j : ℕ) := exists_w1p0_openBoxSineHilbertBasis hab (e j)
  let eigvec : ℕ → W1p0 volume (openBox a b) 2 := fun j ↦ (hex j).choose
  have hval : ∀ j, W1p.value (eigvec j : W1p volume (openBox a b) 2) = B j :=
    fun j ↦ ((hex j).choose_spec.1).trans (hB j).symm
  have heig : ∀ j (v : W1p0 volume (openBox a b) 2),
      dirichletBilin (eigvec j) v =
        (openBoxDirichletEigenvalue a b ∘ e) j * dirichletL2Inner (eigvec j) v := fun j v ↦ by
    rw [dirichletBilin_eq_energyFormH1, dirichletL2Inner_def]; exact (hex j).choose_spec.2 v
  have hres := dirichletVariationalEigenvalue_and_counting_of_hilbertBasis hmono htend hval heig
  exact ⟨e, hres.2.2.1, hres.2.2.2⟩

private theorem ncard_openBox_pred_eq {d : ℕ} {a b : Fin d → ℝ}
    (e : ℕ ≃ (Fin d → ℕ)) (P : ℝ → Prop) :
    {j : ℕ | P (openBoxDirichletEigenvalue a b (e j))}.ncard =
      {m : Fin d → ℕ | (∀ i, 0 < m i) ∧
        P (∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2)}.ncard := by
  let Φ : ℕ → (Fin d → ℕ) := fun j i ↦ e j i + 1
  have hΦ_inj : Function.Injective Φ := fun _ _ h ↦
    e.injective (funext fun i ↦ Nat.succ.inj (congrFun h i))
  have himg : Φ '' {j : ℕ | P (openBoxDirichletEigenvalue a b (e j))} =
      {m : Fin d → ℕ | (∀ i, 0 < m i) ∧
        P (∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2)} := by
    ext m; simp only [mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, hjm⟩ ↦ ?_, fun ⟨hm_pos, hmP⟩ ↦ ⟨e.symm (fun i ↦ m i - 1), ?_, ?_⟩⟩
    · subst hjm; rw [openBoxDirichletEigenvalue_def] at hj; exact ⟨fun _ ↦ Nat.succ_pos _, hj⟩
    · rw [openBoxDirichletEigenvalue_def, e.apply_symm_apply]
      rwa [Finset.sum_congr rfl fun i _ ↦ by rw [Nat.sub_add_cancel (hm_pos i)]]
    · ext i; dsimp only [Φ]; rw [e.apply_symm_apply]; exact Nat.sub_add_cancel (hm_pos i)
  rw [← himg, Set.ncard_image_of_injective _ hΦ_inj]

/-- **Exact lattice-ellipsoid counting formula on an open coordinate box**: for `d ≥ 1` and
`aᵢ < bᵢ`, `dirichletCountingLe (openBox a b) lam` equals the number of positive multi-indices
`m ∈ ℕ_{≥ 1}^d` satisfying `∑ᵢ (mᵢ π / (bᵢ - aᵢ))² ≤ lam`. -/
theorem dirichletCountingLe_openBox_eq_ncard {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (lam : ℝ) :
    dirichletCountingLe (openBox a b) lam =
      {m : Fin d → ℕ | (∀ i, 0 < m i) ∧
        ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2 ≤ lam}.ncard := by
  obtain ⟨e, hcnt, _⟩ := exists_nat_enumeration_openBox hab
  rw [hcnt lam, ncard_openBox_pred_eq e (· ≤ lam)]

/-- **Exact eigenvalue multiplicity formula on an open coordinate box**: for `d ≥ 1` and
`aᵢ < bᵢ`, the multiplicity `{k ≥ 1 | λ_k(openBox a b) = r}.ncard` equals the number of positive
multi-indices `m ∈ ℕ_{≥ 1}^d` satisfying `∑ᵢ (mᵢ π / (bᵢ - aᵢ))² = r`. -/
theorem ncard_dirichletVariationalEigenvalue_openBox_eq {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (r : ℝ) :
    {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue (openBox a b) k = r}.ncard =
      {m : Fin d → ℕ | (∀ i, 0 < m i) ∧
        ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2 = r}.ncard := by
  obtain ⟨e, _, hmult⟩ := exists_nat_enumeration_openBox hab
  rw [hmult r, ncard_openBox_pred_eq e (· = r)]

private def signReflect {d : ℕ} (ε : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ WithLp.toLp 2 fun i ↦ if ε i then y i else -y i
  have hnorm (y : EuclideanSpace ℝ (Fin d)) : ‖f y‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; split_ifs <;> simp)
  LinearIsometryEquiv.ofBounds
    { toFun := f, invFun := f
      map_add' := fun _ _ ↦ by ext i; dsimp [f]; split_ifs <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; dsimp [f]; split_ifs <;> simp
      left_inv := fun _ ↦ by ext i; dsimp [f]; split_ifs <;> simp
      right_inv := fun _ ↦ by ext i; dsimp [f]; split_ifs <;> simp } hnorm hnorm

private theorem volume_ball_inter_posOrthant (d : ℕ) (R : ℝ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ {y | ∀ i, 0 < y i}) *
        (2 ^ d : ℝ≥0∞) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  let P : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ {y | ∀ i, 0 < y i}
  have hP_open : IsOpen P := Metric.isOpen_ball.inter <| by
    rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < y i} =
      ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | 0 < y i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  let O : (Fin d → Bool) → Set (EuclideanSpace ℝ (Fin d)) := fun ε ↦ signReflect ε ⁻¹' P
  have hO_meas (ε : Fin d → Bool) : MeasurableSet (O ε) :=
    hP_open.measurableSet.preimage (signReflect ε).continuous.measurable
  have hO_vol (ε : Fin d → Bool) : volume (O ε) = volume P :=
    (signReflect ε).measurePreserving.measure_preimage hP_open.measurableSet.nullMeasurableSet
  have hO_disj : Pairwise fun ε₁ ε₂ ↦ Disjoint (O ε₁) (O ε₂) := fun ε₁ ε₂ hne ↦
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      have ⟨i, hi⟩ : ∃ i, ε₁ i ≠ ε₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have h1 : 0 < (if ε₁ i then y i else -y i) := hy1.2 i
      have h2 : 0 < (if ε₂ i then y i else -y i) := hy2.2 i
      cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i
      · exact hi (hε₁.trans hε₂.symm)
      · rw [hε₁] at h1; rw [hε₂] at h2; simp at h1 h2; linarith
      · rw [hε₁] at h1; rw [hε₂] at h2; simp at h1 h2; linarith
      · exact hi (hε₁.trans hε₂.symm)
  have hO_sub : (⋃ ε : Fin d → Bool, O ε) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    fun y hy ↦ by
      obtain ⟨ε, hε⟩ := mem_iUnion.mp hy
      have hnorm : ‖signReflect ε y‖ < R := by simpa [mem_ball_zero_iff] using hε.1
      rwa [(signReflect ε).norm_map, ← mem_ball_zero_iff] at hnorm
  have hhyp_null (i : Fin d) : volume {y : EuclideanSpace ℝ (Fin d) | y i = 0} = 0 :=
    Measure.addHaar_submodule volume
      (LinearMap.ker (EuclideanSpace.proj i).toLinearMap) fun htop ↦ by
        have hmem : EuclideanSpace.single i (1 : ℝ) ∈
            LinearMap.ker (EuclideanSpace.proj i).toLinearMap := htop ▸ trivial
        simp [LinearMap.mem_ker] at hmem
  have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      (⋃ ε : Fin d → Bool, O ε) ∪ ⋃ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | y i = 0} :=
    fun y hy ↦ by
      by_cases hzero : ∃ i : Fin d, y i = 0
      · obtain ⟨i, hi⟩ := hzero; exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
      · push Not at hzero
        refine Or.inl (mem_iUnion.mpr ⟨fun i ↦ decide (0 < y i),
          by simpa [mem_ball_zero_iff, (signReflect _).norm_map] using hy, fun i ↦ ?_⟩)
        change 0 < (if decide (0 < y i) then y i else -y i)
        by_cases hpos : 0 < y i
        · simp [hpos]
        · simp [hpos, lt_of_le_of_ne (not_lt.mp hpos) (hzero i)]
  have hunion_vol : volume (⋃ ε : Fin d → Bool, O ε) = volume P * (2 ^ d : ℝ≥0∞) := by
    rw [measure_iUnion hO_disj hO_meas, tsum_fintype]; simp_rw [hO_vol]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]; norm_cast
  rw [← hunion_vol]
  exact le_antisymm (measure_mono hO_sub) ((measure_mono hcover).trans
    ((measure_union_le _ _).trans (by rw [measure_iUnion_null hhyp_null, add_zero])))

private theorem finite_posLatticeEllipsoid {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (lam : ℝ) :
    {m : Fin d → ℕ | (∀ i, 0 < m i) ∧
      ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2 ≤ lam}.Finite := by
  refine ((finite_setOf_openBoxDirichletEigenvalue_le hab lam).image
      (fun (k : Fin d → ℕ) i ↦ k i + 1)).subset fun m ⟨hm_pos, hm_le⟩ ↦
    ⟨fun i ↦ m i - 1, ?_, funext fun i ↦ Nat.sub_add_cancel (hm_pos i)⟩
  rw [mem_ofPred_eq, openBoxDirichletEigenvalue_def]
  rwa [Finset.sum_congr rfl fun i _ ↦ by rw [Nat.sub_add_cancel (hm_pos i)]]

/-- **Pólya's upper bound on open coordinate boxes**: for `d ≥ 1`, `aᵢ < bᵢ`, and `0 ≤ lam`,
`N_{openBox a b}(lam) ≤ (ω_d · Vol(openBox a b) / (2π)^d) · lam^{d/2}`. -/
theorem dirichletCountingLe_openBox_le_weyl {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {lam : ℝ} (hlam : 0 ≤ lam) :
    (dirichletCountingLe (openBox a b) lam : ℝ) ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (volume (openBox a b : Set (EuclideanSpace ℝ (Fin d)))).toReal /
        (2 * Real.pi) ^ d * lam ^ ((d : ℝ) / 2) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [dirichletCountingLe_eq_zero_of_nonpos_of_isBounded (isBounded_openBox a b) le_rfl,
      Nat.cast_zero]; positivity
  set R : ℝ := Real.sqrt lam
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hlam_pos
  have hR_sq : R ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  have hfin := finite_posLatticeEllipsoid hab lam
  set F : Finset (Fin d → ℕ) := hfin.toFinset
  have hcard : F.card = dirichletCountingLe (openBox a b) lam := by
    rw [dirichletCountingLe_openBox_eq_ncard hab lam, ← Set.ncard_coe_finset F,
      Set.Finite.coe_toFinset]
  let cell : (Fin d → ℕ) → Opens (EuclideanSpace ℝ (Fin d)) := fun m ↦
    openBox (fun i ↦ ((m i - 1 : ℕ) : ℝ) * Real.pi / (b i - a i))
      (fun i ↦ (m i : ℝ) * Real.pi / (b i - a i))
  have hcell_vol : ∀ m ∈ F, volume (cell m : Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (∏ i : Fin d, (Real.pi / (b i - a i))) := fun m hm ↦ by
    have hm' := (Set.Finite.mem_toFinset hfin).mp hm
    have hle : ∀ i : Fin d, ((m i - 1 : ℕ) : ℝ) * Real.pi / (b i - a i) ≤
        (m i : ℝ) * Real.pi / (b i - a i) := fun i ↦ by
      have : 0 < b i - a i := sub_pos.2 (hab i); gcongr; omega
    rw [volume_openBox hle]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hm1 : ((m i : ℝ) - ((m i - 1 : ℕ) : ℝ)) = 1 := by
      have hcast : ((m i - 1 + 1 : ℕ) : ℝ) = (m i : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (hm'.1 i)
      push_cast at hcast; linarith
    calc (m i : ℝ) * Real.pi / (b i - a i) - ((m i - 1 : ℕ) : ℝ) * Real.pi / (b i - a i)
        = ((m i : ℝ) - ((m i - 1 : ℕ) : ℝ)) * Real.pi / (b i - a i) := by ring
      _ = Real.pi / (b i - a i) := by rw [hm1, one_mul]
  have hcell_sub : ∀ m ∈ F, (cell m : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ {y | ∀ i, 0 < y i} := fun m hm y hy ↦ by
    have hm' := (Set.Finite.mem_toFinset hfin).mp hm
    have hy' := (mem_openBox_iff _ _ y).mp hy
    have hy_pos : ∀ i, 0 < y i := fun i ↦ by
      have : 0 < b i - a i := sub_pos.2 (hab i); exact lt_of_le_of_lt (by positivity) (hy' i).1
    refine ⟨mem_ball_zero_iff.mpr ?_, hy_pos⟩
    have hsq_lt : ‖y‖ ^ 2 < R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hR_sq]
      refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_).trans_le hm'.2
      rw [Real.norm_eq_abs, sq_abs]; have : 0 < b i - a i := sub_pos.2 (hab i)
      exact (sq_lt_sq₀ (hy_pos i).le (by positivity)).mpr (hy' i).2
    nlinarith [norm_nonneg y]
  have hcell_disj : Set.PairwiseDisjoint (F : Set (Fin d → ℕ))
      (fun m ↦ (cell m : Set (EuclideanSpace ℝ (Fin d)))) := fun m₁ _ m₂ _ hne ↦
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      have hy1' := (mem_openBox_iff _ _ y).mp hy1; have hy2' := (mem_openBox_iff _ _ y).mp hy2
      have ⟨i, hi⟩ : ∃ i, m₁ i ≠ m₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have : 0 < b i - a i := sub_pos.2 (hab i)
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle_m : (m₁ i : ℝ) ≤ ((m₂ i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hlt
        have hle_y : (m₁ i : ℝ) * Real.pi / (b i - a i) ≤
            ((m₂ i - 1 : ℕ) : ℝ) * Real.pi / (b i - a i) := by gcongr
        linarith [(hy1' i).2, (hy2' i).1, hle_y]
      · have hle_m : (m₂ i : ℝ) ≤ ((m₁ i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hgt
        have hle_y : (m₂ i : ℝ) * Real.pi / (b i - a i) ≤
            ((m₁ i - 1 : ℕ) : ℝ) * Real.pi / (b i - a i) := by gcongr
        linarith [(hy2' i).2, (hy1' i).1, hle_y]
  have hpack : (F.card : ℝ≥0∞) * ENNReal.ofReal (∏ i : Fin d, (Real.pi / (b i - a i))) *
      (2 ^ d : ℝ≥0∞) ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rw [← volume_ball_inter_posOrthant d R]
    have hsub_vol : (F.card : ℝ≥0∞) * ENNReal.ofReal (∏ i : Fin d, (Real.pi / (b i - a i))) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ {y | ∀ i, 0 < y i}) := by
      rw [← show volume (⋃ m ∈ F, (cell m : Set (EuclideanSpace ℝ (Fin d)))) =
        (F.card : ℝ≥0∞) * ENNReal.ofReal (∏ i : Fin d, (Real.pi / (b i - a i))) by
        rw [measure_biUnion_finset hcell_disj (fun m _ ↦ (cell m).isOpen.measurableSet),
          Finset.sum_congr rfl hcell_vol, Finset.sum_const, nsmul_eq_mul]]
      exact measure_mono (iUnion₂_subset hcell_sub)
    gcongr
  have hball_R : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
      ENNReal.ofReal (R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow hR_pos.le]
  have htoReal := ENNReal.toReal_mono isBounded_ball.measure_lt_top.ne hpack
  have hprod_pos : 0 < ∏ i : Fin d, (Real.pi / (b i - a i)) :=
    Finset.prod_pos fun i _ ↦ div_pos Real.pi_pos (sub_pos.2 (hab i))
  have hvolQ_pos : 0 < ∏ i : Fin d, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.2 (hab i)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, hcard,
    ENNReal.toReal_ofReal hprod_pos.le, show ((2 ^ d : ℝ≥0∞)).toReal = (2 : ℝ) ^ d by simp,
    hball_R, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le d)] at htoReal
  rw [volume_real_openBox (fun i ↦ (hab i).le)]
  have hpow_lam : R ^ d = lam ^ ((d : ℝ) / 2) := by
    dsimp only [R]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul hlam_pos.le]
    congr 1; ring
  have hprod_eq : (∏ i : Fin d, (Real.pi / (b i - a i))) * (2 : ℝ) ^ d =
      (2 * Real.pi) ^ d / (∏ i : Fin d, (b i - a i)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, mul_pow]; ring
  rw [mul_assoc, hprod_eq, hpow_lam] at htoReal
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (2 * Real.pi) ^ d)]
  have hmul := mul_le_mul_of_nonneg_right htoReal hvolQ_pos.le
  have hsimp : (dirichletCountingLe (openBox a b) lam : ℝ) *
      ((2 * Real.pi) ^ d / ∏ i : Fin d, (b i - a i)) * (∏ i : Fin d, (b i - a i)) =
      (dirichletCountingLe (openBox a b) lam : ℝ) * (2 * Real.pi) ^ d := by
    field_simp [hvolQ_pos.ne']
  have hcomm : lam ^ ((d : ℝ) / 2) *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * (∏ i : Fin d, (b i - a i)) =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
      (∏ i : Fin d, (b i - a i)) * lam ^ ((d : ℝ) / 2) := by ring
  linarith [hmul, hsimp, hcomm]

private theorem volume_closedBox {d : ℕ} {c e : Fin d → ℝ} (hce : ∀ i, c i ≤ e i) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (c i) (e i)} =
      ENNReal.ofReal (∏ i : Fin d, (e i - c i)) := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (univ.pi fun i ↦ Set.Icc (c i) (e i)) =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (c i) (e i)} :=
    Set.ext fun _ ↦ ⟨fun h i ↦ h i (Set.mem_univ i), fun h i _ ↦ h i⟩
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp_rw [Real.volume_Icc]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.2 (hce i)]

/-- **Planar quarter-ellipse lower bound on open rectangles**: for `a₀ < b₀`, `a₁ < b₁`, and
`0 ≤ lam`,
`((b₀ - a₀)(b₁ - a₁) / (4π)) lam - ((b₀ - a₀ + b₁ - a₁) / π) √lam ≤ N_{(a₀,b₀)×(a₁,b₁)}(lam)`. -/
theorem sub_sqrt_le_dirichletCountingLe_openBox_two {a b : Fin 2 → ℝ}
    (hab : ∀ i : Fin 2, a i < b i) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((b 0 - a 0) * (b 1 - a 1)) / (4 * Real.pi) * lam -
        ((b 0 - a 0) + (b 1 - a 1)) / Real.pi * Real.sqrt lam ≤
      (dirichletCountingLe (openBox a b) lam : ℝ) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [mul_zero, Real.sqrt_zero, sub_zero]; exact Nat.cast_nonneg _
  set R : ℝ := Real.sqrt lam
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hlam_pos
  have hR_sq : R ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  set L₀ : ℝ := b 0 - a 0; set L₁ : ℝ := b 1 - a 1
  have hL₀ : 0 < L₀ := sub_pos.2 (hab 0); have hL₁ : 0 < L₁ := sub_pos.2 (hab 1)
  have hfin := finite_posLatticeEllipsoid hab lam
  set F : Finset (Fin 2 → ℕ) := hfin.toFinset
  have hcard : F.card = dirichletCountingLe (openBox a b) lam := by
    rw [dirichletCountingLe_openBox_eq_ncard hab lam, ← Set.ncard_coe_finset F,
      Set.Finite.coe_toFinset]
  let P : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∩ {y | ∀ i, 0 < y i}
  let strip₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | ∀ i : Fin 2, y i ∈ Set.Icc (![0, 0] i) (![Real.pi / L₀, R] i)}
  let strip₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | ∀ i : Fin 2, y i ∈ Set.Icc (![0, 0] i) (![R, Real.pi / L₁] i)}
  let cbox : (Fin 2 → ℕ) → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦
    {y | ∀ i : Fin 2, y i ∈ Set.Icc ((m i : ℝ) * Real.pi / (b i - a i))
      (((m i + 1 : ℕ) : ℝ) * Real.pi / (b i - a i))}
  have hcover : P ⊆ (strip₀ ∪ strip₁) ∪ ⋃ m ∈ F, cbox m := fun y ⟨hy_ball, hy_pos⟩ ↦ by
    rw [mem_ball_zero_iff] at hy_ball
    have hy_norm_sq : (y 0) ^ 2 + (y 1) ^ 2 < R ^ 2 := by
      have hsq : ‖y‖ ^ 2 < R ^ 2 := (sq_lt_sq₀ (norm_nonneg y) hR_pos.le).mpr hy_ball
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at hsq
    have hy0_le : y 0 ≤ R := by nlinarith [sq_nonneg (y 1), hR_pos]
    have hy1_le : y 1 ≤ R := by nlinarith [sq_nonneg (y 0), hR_pos]
    by_cases h0 : y 0 < Real.pi / L₀
    · exact Or.inl (Or.inl fun i ↦ by fin_cases i; exacts [⟨(hy_pos 0).le, h0.le⟩,
        ⟨(hy_pos 1).le, hy1_le⟩])
    · by_cases h1 : y 1 < Real.pi / L₁
      · exact Or.inl (Or.inr fun i ↦ by fin_cases i; exacts [⟨(hy_pos 0).le, hy0_le⟩,
          ⟨(hy_pos 1).le, h1.le⟩])
      · push Not at h0 h1
        let m : Fin 2 → ℕ := fun i ↦ Nat.floor (y i * (b i - a i) / Real.pi)
        have hm_pos : ∀ i : Fin 2, 0 < m i := fun i ↦ Nat.lt_of_lt_of_le zero_lt_one <|
          Nat.le_floor <| by
            rw [Nat.cast_one, le_div_iff₀ Real.pi_pos, one_mul]
            fin_cases i; exacts [(div_le_iff₀ hL₀).mp h0, (div_le_iff₀ hL₁).mp h1]
        have hm_Icc : ∀ i : Fin 2, y i ∈ Set.Icc ((m i : ℝ) * Real.pi / (b i - a i))
            (((m i + 1 : ℕ) : ℝ) * Real.pi / (b i - a i)) := fun i ↦ by
          have hba : 0 < b i - a i := sub_pos.2 (hab i)
          have hnn : 0 ≤ y i * (b i - a i) / Real.pi := by have := hy_pos i; positivity
          refine ⟨(div_le_iff₀ hba).mpr ((le_div_iff₀ Real.pi_pos).mp (Nat.floor_le hnn)),
            (le_div_iff₀ hba).mpr ?_⟩
          rw [show (((m i + 1 : ℕ) : ℝ)) = (m i : ℝ) + 1 by push_cast; ring]
          exact (div_le_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one _).le
        have hm_sum : ∑ i : Fin 2, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2 ≤ lam := by
          rw [Fin.sum_univ_two, ← hR_sq]
          have := (sq_le_sq₀ (by positivity) (hy_pos 0).le).mpr (hm_Icc 0).1
          have := (sq_le_sq₀ (by positivity) (hy_pos 1).le).mpr (hm_Icc 1).1
          linarith
        exact Or.inr (mem_iUnion₂.mpr ⟨m, (Set.Finite.mem_toFinset hfin).mpr ⟨hm_pos, hm_sum⟩,
          hm_Icc⟩)
  have hvol_P : volume P = ENNReal.ofReal (Real.pi * lam / 4) := by
    have h4 := volume_ball_inter_posOrthant 2 R
    have hball2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) =
        ENNReal.ofReal (Real.pi * lam) := by
      have hGamma2 : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by
        rw [show ((2 : ℕ) / 2 + 1 : ℝ) = 1 + 1 by norm_num,
          Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [EuclideanSpace.volume_ball, Fintype.card_fin, hGamma2, div_one,
        Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hR_pos.le 2,
        ← ENNReal.ofReal_mul (sq_nonneg R), hR_sq, mul_comm]
    have hrew : ENNReal.ofReal (Real.pi * lam) =
        ENNReal.ofReal (Real.pi * lam / 4) * (2 ^ 2 : ℝ≥0∞) := by
      rw [show (2 ^ 2 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [hball2, hrew] at h4
    exact (ENNReal.mul_left_inj (by norm_num) (by norm_num)).mp h4
  have hvol_s0 : volume strip₀ = ENNReal.ofReal ((Real.pi / L₀) * R) := by
    rw [volume_closedBox (fun i ↦ by fin_cases i <;> dsimp <;> positivity), Fin.prod_univ_two]; simp
  have hvol_s1 : volume strip₁ = ENNReal.ofReal (R * (Real.pi / L₁)) := by
    rw [volume_closedBox (fun i ↦ by fin_cases i <;> dsimp <;> positivity), Fin.prod_univ_two]; simp
  have hvol_cb (m : Fin 2 → ℕ) :
      volume (cbox m) = ENNReal.ofReal ((Real.pi / L₀) * (Real.pi / L₁)) := by
    have hle : ∀ i : Fin 2, (m i : ℝ) * Real.pi / (b i - a i) ≤
        ((m i + 1 : ℕ) : ℝ) * Real.pi / (b i - a i) := fun i ↦ by
      have : 0 < b i - a i := sub_pos.2 (hab i); gcongr; omega
    rw [volume_closedBox hle, Fin.prod_univ_two]
    have hd (i : Fin 2) : ((m i + 1 : ℕ) : ℝ) * Real.pi / (b i - a i) -
        (m i : ℝ) * Real.pi / (b i - a i) = Real.pi / (b i - a i) := by push_cast; ring
    rw [hd 0, hd 1]
  have hmeas_le : volume P ≤ volume strip₀ + volume strip₁ +
      (F.card : ℝ≥0∞) * ENNReal.ofReal ((Real.pi / L₀) * (Real.pi / L₁)) :=
    (measure_mono hcover).trans <| (measure_union_le _ _).trans <|
      add_le_add (measure_union_le _ _) <| (measure_biUnion_finset_le F cbox).trans <| by
        rw [Finset.sum_congr rfl fun m _ ↦ hvol_cb m, Finset.sum_const, nsmul_eq_mul]
  rw [hvol_P, hvol_s0, hvol_s1, show (F.card : ℝ≥0∞) = ENNReal.ofReal (F.card : ℝ) by simp,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), hcard] at hmeas_le
  have hmul := mul_le_mul_of_nonneg_left hmeas_le
    (div_nonneg (mul_nonneg hL₀.le hL₁.le) (sq_nonneg Real.pi))
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hL₀_ne : L₀ ≠ 0 := hL₀.ne'; have hL₁_ne : L₁ ≠ 0 := hL₁.ne'
  have hLHS : L₀ * L₁ / Real.pi ^ 2 * (Real.pi * lam / 4) = L₀ * L₁ / (4 * Real.pi) * lam := by
    field_simp
  have hRHS : L₀ * L₁ / Real.pi ^ 2 *
      (Real.pi / L₀ * R + R * (Real.pi / L₁) +
        (dirichletCountingLe (openBox a b) lam : ℝ) * (Real.pi / L₀ * (Real.pi / L₁))) =
      (L₀ + L₁) / Real.pi * R + (dirichletCountingLe (openBox a b) lam : ℝ) := by field_simp; ring
  linarith [hmul, hLHS, hRHS]

/-! ### Unit-Square Spectral Benchmarks -/

private theorem unitSquare_sum_eq (m : Fin 2 → ℕ) :
    ∑ i : Fin 2, ((m i : ℝ) * Real.pi /
      ((fun _ : Fin 2 ↦ (1 : ℝ)) i - (fun _ : Fin 2 ↦ (0 : ℝ)) i)) ^ 2 =
      ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) * Real.pi ^ 2 := by
  rw [Fin.sum_univ_two]; simp only [sub_zero, div_one]; ring

private theorem isBounded_unitSquareDomain :
    IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [unitSquareDomain_def]; exact isBounded_openBox _ _

private theorem nonempty_unitSquareDomain :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  rw [unitSquareDomain_def, nonempty_openBox_iff]; exact fun _ ↦ zero_lt_one

/-- Negative/sharpness witness on `(0, 1)²`: no variational Dirichlet eigenvalue lies at or below
`π²`. -/
theorem dirichletCountingLe_unitSquareDomain_pi_sq :
    dirichletCountingLe unitSquareDomain (Real.pi ^ 2) = 0 := by
  rw [unitSquareDomain_def,
    dirichletCountingLe_openBox_eq_ncard (fun _ : Fin 2 ↦ zero_lt_one) (Real.pi ^ 2)]
  have hempty : {m : Fin 2 → ℕ | (∀ i, 0 < m i) ∧
      ∑ i : Fin 2, ((m i : ℝ) * Real.pi /
        ((fun _ : Fin 2 ↦ (1 : ℝ)) i - (fun _ : Fin 2 ↦ (0 : ℝ)) i)) ^ 2 ≤ Real.pi ^ 2} = ∅ :=
    eq_empty_of_forall_notMem fun m ⟨hm, hle⟩ ↦ by
      rw [unitSquare_sum_eq] at hle
      have hm0 : (1 : ℝ) ≤ m 0 := Nat.one_le_cast.2 (hm 0)
      have hm1 : (1 : ℝ) ≤ m 1 := Nat.one_le_cast.2 (hm 1)
      have hge2 : (2 : ℝ) ≤ (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos Real.pi_pos]
  rw [hempty, Set.ncard_empty]

/-- Concrete counting benchmark on `(0, 1)²`: `dirichletCountingLe unitSquareDomain (2π²) = 1`. -/
theorem dirichletCountingLe_unitSquareDomain_two_pi_sq :
    dirichletCountingLe unitSquareDomain (2 * Real.pi ^ 2) = 1 := by
  rw [unitSquareDomain_def,
    dirichletCountingLe_openBox_eq_ncard (fun _ : Fin 2 ↦ zero_lt_one) (2 * Real.pi ^ 2)]
  have hset : {m : Fin 2 → ℕ | (∀ i, 0 < m i) ∧
      ∑ i : Fin 2, ((m i : ℝ) * Real.pi /
        ((fun _ : Fin 2 ↦ (1 : ℝ)) i - (fun _ : Fin 2 ↦ (0 : ℝ)) i)) ^ 2 ≤ 2 * Real.pi ^ 2} =
      {![1, 1]} := by
    ext m; simp only [mem_ofPred_eq, mem_singleton_iff]; rw [unitSquare_sum_eq]
    refine ⟨fun ⟨hm, hle⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hnat : m 0 ^ 2 + m 1 ^ 2 ≤ 2 := by
        exact_mod_cast le_of_mul_le_mul_right hle (sq_pos_of_pos Real.pi_pos)
      have := hm 0; have := hm 1
      have h0 : m 0 = 1 := by nlinarith
      have h1 : m 1 = 1 := by nlinarith
      ext i; fin_cases i <;> simp [h0, h1]
    · subst h; refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_pow]
      linarith [sq_nonneg Real.pi]
  rw [hset, Set.ncard_singleton]

/-- Concrete counting benchmark on `(0, 1)²`: `dirichletCountingLe unitSquareDomain (5π²) = 3`,
counting the modes `(1, 1)`, `(1, 2)`, and `(2, 1)`. -/
theorem dirichletCountingLe_unitSquareDomain_five_pi_sq :
    dirichletCountingLe unitSquareDomain (5 * Real.pi ^ 2) = 3 := by
  rw [unitSquareDomain_def,
    dirichletCountingLe_openBox_eq_ncard (fun _ : Fin 2 ↦ zero_lt_one) (5 * Real.pi ^ 2)]
  let S : Finset (Fin 2 → ℕ) := {![1, 1], ![1, 2], ![2, 1]}
  have hset : {m : Fin 2 → ℕ | (∀ i, 0 < m i) ∧
      ∑ i : Fin 2, ((m i : ℝ) * Real.pi /
        ((fun _ : Fin 2 ↦ (1 : ℝ)) i - (fun _ : Fin 2 ↦ (0 : ℝ)) i)) ^ 2 ≤ 5 * Real.pi ^ 2} =
      (S : Set (Fin 2 → ℕ)) := by
    ext m; simp only [mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, S]; rw [unitSquare_sum_eq]
    refine ⟨fun ⟨hm, hle⟩ ↦ ?_, ?_⟩
    · have hnat : m 0 ^ 2 + m 1 ^ 2 ≤ 5 := by
        exact_mod_cast le_of_mul_le_mul_right hle (sq_pos_of_pos Real.pi_pos)
      have := hm 0; have := hm 1
      have : m 0 ≤ 2 := by nlinarith
      have : m 1 ≤ 2 := by nlinarith
      rcases (show m 0 = 1 ∨ m 0 = 2 by omega) with h0 | h0 <;>
        rcases (show m 1 = 1 ∨ m 1 = 2 by omega) with h1 | h1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1]))
      · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [h0, h1]))
      · exfalso; rw [h0, h1] at hnat; norm_num at hnat
    · rintro (rfl | rfl | rfl) <;> refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
          one_pow] <;> nlinarith [sq_nonneg Real.pi]
  rw [hset, Set.ncard_coe_finset]
  have h12 : (![1, 1] : Fin 2 → ℕ) ≠ ![1, 2] := fun h ↦ by simpa using congrFun h 1
  have h13 : (![1, 1] : Fin 2 → ℕ) ≠ ![2, 1] := fun h ↦ by simpa using congrFun h 0
  have h23 : (![1, 2] : Fin 2 → ℕ) ≠ ![2, 1] := fun h ↦ by simpa using congrFun h 0
  simp [S, h12, h13, h23]

/-- First variational Dirichlet eigenvalue of `(0, 1)²`: `λ₁((0, 1)²) = 2π²`. -/
theorem dirichletVariationalEigenvalue_unitSquareDomain_one :
    dirichletVariationalEigenvalue unitSquareDomain 1 = 2 * Real.pi ^ 2 := by
  rw [unitSquareDomain_def, ← boxDomain_eq_openBox,
    dirichletVariationalEigenvalue_box_one (fun _ : Fin 2 ↦ zero_lt_one), Fin.sum_univ_two]
  simp only [sub_zero, div_one]; ring

private theorem dirichletCountingLe_unitSquareDomain_le_one_of_lt {lam : ℝ}
    (hlam : lam < 5 * Real.pi ^ 2) :
    dirichletCountingLe unitSquareDomain lam ≤ 1 := by
  rw [unitSquareDomain_def,
    dirichletCountingLe_openBox_eq_ncard (fun _ : Fin 2 ↦ zero_lt_one) lam]
  have hsub : {m : Fin 2 → ℕ | (∀ i, 0 < m i) ∧
      ∑ i : Fin 2, ((m i : ℝ) * Real.pi /
        ((fun _ : Fin 2 ↦ (1 : ℝ)) i - (fun _ : Fin 2 ↦ (0 : ℝ)) i)) ^ 2 ≤ lam} ⊆
      ({![1, 1]} : Set (Fin 2 → ℕ)) := by
    rintro m ⟨hm, hle⟩
    rw [mem_singleton_iff]; rw [unitSquare_sum_eq] at hle
    have hnat : m 0 ^ 2 + m 1 ^ 2 < 5 := by
      exact_mod_cast lt_of_mul_lt_mul_right (hle.trans_lt hlam) (sq_nonneg Real.pi)
    have := hm 0; have := hm 1
    have h0 : m 0 = 1 := by nlinarith
    have h1 : m 1 = 1 := by nlinarith
    ext i; fin_cases i <;> simp [h0, h1]
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- Second variational Dirichlet eigenvalue of `(0, 1)²`: `λ₂((0, 1)²) = 5π²`. -/
theorem dirichletVariationalEigenvalue_unitSquareDomain_two :
    dirichletVariationalEigenvalue unitSquareDomain 2 = 5 * Real.pi ^ 2 := by
  have hle3 : dirichletVariationalEigenvalue unitSquareDomain 3 ≤ 5 * Real.pi ^ 2 := by
    rw [dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe nonempty_unitSquareDomain
      (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded isBounded_unitSquareDomain
        nonempty_unitSquareDomain _) (by omega : 1 ≤ 3),
      dirichletCountingLe_unitSquareDomain_five_pi_sq]
  refine le_antisymm
    ((dirichletVariationalEigenvalue_mono nonempty_unitSquareDomain (by omega : 2 ≤ 3)).trans hle3)
    ?_
  by_contra hlt; push Not at hlt
  have hge2 := le_dirichletCountingLe_self nonempty_unitSquareDomain (by omega : 1 ≤ 2)
    (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded isBounded_unitSquareDomain
      nonempty_unitSquareDomain _)
  have hle1 := dirichletCountingLe_unitSquareDomain_le_one_of_lt hlt
  omega

/-- Third variational Dirichlet eigenvalue of `(0, 1)²`: `λ₃((0, 1)²) = 5π²` (degenerate double
eigenvalue with `λ₂((0, 1)²)`). -/
theorem dirichletVariationalEigenvalue_unitSquareDomain_three :
    dirichletVariationalEigenvalue unitSquareDomain 3 = 5 * Real.pi ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe nonempty_unitSquareDomain
      (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded isBounded_unitSquareDomain
        nonempty_unitSquareDomain _) (by omega : 1 ≤ 3),
      dirichletCountingLe_unitSquareDomain_five_pi_sq]
  · rw [← dirichletVariationalEigenvalue_unitSquareDomain_two]
    exact dirichletVariationalEigenvalue_mono nonempty_unitSquareDomain (by omega : 2 ≤ 3)

end OpenBoxVariationalSpectrum

end TauCeti.PDE
