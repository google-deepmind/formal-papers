/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Scaling

import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dirichlet–Neumann Bracketing, Pólya's Conjecture, and Congruent Open Tilings

Variational comparison between the Dirichlet and Neumann Laplacians on open subsets of `ℝ^d`,
disjoint-domain Dirichlet counting superadditivity and Neumann counting subadditivity, Pólya's
conjecture for the Dirichlet Laplacian (`PDE.SatisfiesPolyaDirichlet`,
`PDE.PolyaDirichletConjecture`) together with frequency/eigenvalue reformulations and Euclidean
isometry/dilation invariance, congruent open tilings (`PDE.IsCongruentOpenTiling`), Pólya tiling
inheritance, and domain-authentic witnesses.

## Main declarations

* `PDE.neumannEigenvalue_le_dirichletVariationalEigenvalue`,
  `PDE.dirichletCountingLe_le_neumannCountingLe`,
  `PDE.sum_dirichletCountingLe_le_of_pairwiseDisjoint`,
  `PDE.neumannCountingLe_le_sum_of_pairwiseDisjoint`
* `PDE.SatisfiesPolyaDirichlet`, `PDE.PolyaDirichletConjecture`,
  `PDE.satisfiesPolyaDirichlet_def`, `PDE.satisfiesPolyaDirichlet_iff`,
  `PDE.polyaDirichletConjecture_def`, `PDE.polyaDirichletConjecture_iff`
* `PDE.satisfiesPolyaDirichlet_iff_sq`, `PDE.satisfiesPolyaNeumann_iff_sq`,
  `PDE.satisfiesPolyaDirichlet_iff_eigenvalue`,
  `PDE.satisfiesPolyaNeumann_iff_eigenvalue`,
  `PDE.satisfiesPolyaDirichlet_mapOpen`, `PDE.satisfiesPolyaDirichlet_scaleOpen`,
  `PDE.satisfiesPolyaNeumann_mapOpen`, `PDE.satisfiesPolyaNeumann_scaleOpen`
* `PDE.IsCongruentOpenTiling`,
  `PDE.isCongruentOpenTiling_def`, `PDE.isCongruentOpenTiling_iff`,
  `PDE.IsCongruentOpenTiling.volume_real_eq`,
  `PDE.SatisfiesPolyaDirichlet.of_isCongruentOpenTiling`,
  `PDE.SatisfiesPolyaNeumann.of_isCongruentOpenTiling`,
  `PDE.strict_polyaDirichlet_of_isCongruentOpenTiling`,
  `PDE.strict_polyaNeumann_of_isCongruentOpenTiling`
* Witnesses: `PDE.satisfiesPolyaDirichlet_bot`,
  `PDE.isCongruentOpenTiling_intervalDomain_zero_two`,
  `PDE.not_isCongruentOpenTiling_intervalDomain_zero_three`

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace PDE

open Bornology Filter _root_.MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

private abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Dirichlet–Neumann Comparison & Disjoint-Tiling Bracketing -/

section Bracketing

private def dirichletFormBilin {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    LinearMap.BilinForm ℝ (W1p0 volume Ω 2) :=
  LinearMap.mk₂ ℝ dirichletBilin dirichletBilin_add_left dirichletBilin_smul_left
    dirichletBilin_add_right dirichletBilin_smul_right

private def dirichletL2FormBilin {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    LinearMap.BilinForm ℝ (W1p0 volume Ω 2) :=
  LinearMap.mk₂ ℝ dirichletL2Inner dirichletL2Inner_add_left dirichletL2Inner_smul_left
    dirichletL2Inner_add_right dirichletL2Inner_smul_right

@[simp]
private theorem dirichletFormBilin_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : W1p0 volume Ω 2) : dirichletFormBilin Ω u v = dirichletBilin u v := rfl

@[simp]
private theorem dirichletL2FormBilin_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : W1p0 volume Ω 2) : dirichletL2FormBilin Ω u v = dirichletL2Inner u v := rfl

private theorem orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private theorem fintype_ortho_norms_and_li {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {Ω : Opens (Eucl d)} {Φ : ι → W1p0 volume Ω 2} {μ : ι → ℝ}
    (hortho_L2 : ∀ p q, dirichletL2FormBilin Ω (Φ p) (Φ q) = if p = q then 1 else 0)
    (hortho_En : ∀ p q, dirichletFormBilin Ω (Φ p) (Φ q) = if p = q then μ p else 0) :
    (∀ c : ι → ℝ, dirichletL2NormSq (∑ p, c p • Φ p) = ∑ p, (c p) ^ 2) ∧
    (∀ c : ι → ℝ, dirichletEnergy (∑ p, c p • Φ p) = ∑ p, μ p * (c p) ^ 2) ∧
    LinearIndependent ℝ Φ := by
  have hL2 (c : ι → ℝ) : dirichletL2NormSq (∑ p, c p • Φ p) = ∑ p, (c p) ^ 2 := by
    rw [← dirichletL2Inner_self, ← dirichletL2FormBilin_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hortho_L2]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by rw [ite_eq_right hqp, mul_zero])
      (fun h ↦ (h (Finset.mem_univ p)).elim), ite_eq_left rfl, mul_one, sq]
  have hEn (c : ι → ℝ) : dirichletEnergy (∑ p, c p • Φ p) = ∑ p, μ p * (c p) ^ 2 := by
    rw [← dirichletBilin_self, ← dirichletFormBilin_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hortho_En]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by rw [ite_eq_right hqp, mul_zero])
      (fun h ↦ (h (Finset.mem_univ p)).elim), ite_eq_left rfl]; ring
  refine ⟨hL2, hEn, Fintype.linearIndependent_iff.mpr fun c hc p ↦ ?_⟩
  have h0 := hL2 c
  rw [hc, ← dirichletL2Inner_self, dirichletL2Inner_def, Submodule.coe_zero,
    map_zero, inner_zero_left] at h0
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _).mp h0.symm p (Finset.mem_univ p))

private theorem polarization_of_norm_sq {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (T : U →+ V) {B₁ : U → U → ℝ} {B₂ : V → V → ℝ} {Q₁ : U → ℝ} {Q₂ : V → ℝ}
    (hself₁ : ∀ u, B₁ u u = Q₁ u) (hself₂ : ∀ v, B₂ v v = Q₂ v)
    (hcomm₁ : ∀ u v, B₁ u v = B₁ v u) (hcomm₂ : ∀ x y, B₂ x y = B₂ y x)
    (haddL₁ : ∀ u v w, B₁ (u + v) w = B₁ u w + B₁ v w)
    (haddR₁ : ∀ u v w, B₁ u (v + w) = B₁ u v + B₁ u w)
    (haddL₂ : ∀ x y z, B₂ (x + y) z = B₂ x z + B₂ y z)
    (haddR₂ : ∀ x y z, B₂ x (y + z) = B₂ x y + B₂ x z)
    (hQ : ∀ u, Q₂ (T u) = Q₁ u) (u v : U) :
    B₂ (T u) (T v) = B₁ u v := by
  have h1 := hQ (u + v); have h2 := hQ u; have h3 := hQ v
  rw [map_add, ← hself₂, ← hself₁, haddL₂, haddR₂, haddR₂, haddL₁, haddR₁, haddR₁,
    hself₂, hself₂, hself₁, hself₁, hcomm₂ (T v) (T u), hcomm₁ v u, h2, h3] at h1
  linarith

variable {d : ℕ}

/-- **Dirichlet–Neumann eigenvalue comparison**: `μ_k(Ω) ≤ λ_{k+1}(Ω)` on bounded open domains. -/
theorem neumannEigenvalue_le_dirichletVariationalEigenvalue (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    neumannEigenvalue Ω k ≤ dirichletVariationalEigenvalue Ω (k + 1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨basis, κ, eigvec, _, hmono, _, hval, heig, hid, _⟩ :=
    exists_dirichlet_hilbertBasis_of_isBounded hb hne
  rw [hid k]
  let ψ : Fin (k + 1) → W1p volume Ω 2 := fun i ↦ (eigvec i.val : W1p volume Ω 2)
  obtain ⟨hL2₀, hEn₀, hli₀⟩ := fintype_ortho_norms_and_li
    (Φ := fun i : Fin (k + 1) ↦ eigvec i.val) (μ := fun i ↦ κ i.val)
    (fun i j ↦ by
      rw [dirichletL2FormBilin_apply, dirichletL2Inner_def, hval i.val, hval j.val,
        orthonormal_inner_eq_ite basis.orthonormal i.val j.val]; simp [Fin.ext_iff])
    (fun i j ↦ by
      rw [dirichletFormBilin_apply, heig i.val, dirichletL2Inner_def, hval i.val, hval j.val,
        orthonormal_inner_eq_ite basis.orthonormal i.val j.val]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Fin.val_ne_of_ne hij])
  have hli : LinearIndependent ℝ ψ := hli₀.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range ψ)
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range ψ)
  have hdim : Module.finrank ℝ W = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine neumannEigenvalue_le_of_finrank (W := W) hdim fun u hu _ ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hcoe : ∑ i : Fin (k + 1), c i • ψ i =
      ((∑ i, c i • eigvec i.val : W1p0 volume Ω 2) : W1p volume Ω 2) := by simp [ψ]
  rw [hcoe, ← dirichletEnergy_def, ← dirichletL2NormSq_def, hEn₀ c, hL2₀ c, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hmono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)

/-- **Dirichlet–Neumann non-strict counting comparison**: `N^{D,≤}_Ω(λ) ≤ N^{N,≤}_Ω(λ)`. -/
theorem dirichletCountingLe_le_neumannCountingLe (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    dirichletCountingLe Ω lam ≤ neumannCountingLe Ω lam := by
  rw [dirichletCountingLe_eq_setOf_succ, neumannCountingLe_def]
  exact Set.ncard_le_ncard
    (fun k (hk : dirichletVariationalEigenvalue Ω (k + 1) ≤ lam) ↦
      (neumannEigenvalue_le_dirichletVariationalEigenvalue hd hne hb k).trans hk)
    (finite_setOf_neumannEigenvalue_le hd hne hK lam)

private theorem extendByZeroL_ortho_of_disjoint
    {Ω U₁ U₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (h₁ : U₁ ≤ Ω) (h₂ : U₂ ≤ Ω)
    (hdisj : Disjoint (U₁ : Set (EuclideanSpace ℝ (Fin d))) (U₂ : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume U₁ 2) (v : W1p0 volume U₂ 2) :
    dirichletL2Inner (W1p0.extendByZeroL h₁ u) (W1p0.extendByZeroL h₂ v) = 0 ∧
      dirichletBilin (W1p0.extendByZeroL h₁ u) (W1p0.extendByZeroL h₂ v) = 0 := by
  have hu_val := coeFn_extendByZeroLpₗᵢ ℝ U₁.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr h₁) (W1p.value (u : W1p volume U₁ 2))
  have hv_val := coeFn_extendByZeroLpₗᵢ ℝ U₂.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr h₂) (W1p.value (v : W1p volume U₂ 2))
  have hu_grad := coeFn_extendByZeroLpₗᵢ ℝ U₁.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr h₁) (W1p.gradient (u : W1p volume U₁ 2))
  have hv_grad := coeFn_extendByZeroLpₗᵢ ℝ U₂.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr h₂) (W1p.gradient (v : W1p volume U₂ 2))
  constructor
  · rw [dirichletL2Inner_eq_setIntegral, W1p0.value_extendByZeroL, W1p0.value_extendByZeroL]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu_val, hv_val] with x hx₁ hx₂
    change _ = (0 : ℝ); rw [hx₁, hx₂]
    by_cases hxU₁ : x ∈ (U₁ : Set _)
    · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxU₁), mul_zero]
    · rw [Set.indicator_of_notMem hxU₁, zero_mul]
  · rw [dirichletBilin_eq_setIntegral, W1p0.gradient_extendByZeroL, W1p0.gradient_extendByZeroL]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu_grad, hv_grad] with x hx₁ hx₂
    change _ = (0 : ℝ); rw [hx₁, hx₂]
    by_cases hxU₁ : x ∈ (U₁ : Set _)
    · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxU₁), inner_zero_right]
    · rw [Set.indicator_of_notMem hxU₁, inner_zero_left]

private theorem extendByZeroL_preserve_forms
    {Ω U : Opens (EuclideanSpace ℝ (Fin d))} (h : U ≤ Ω) (u v : W1p0 volume U 2) :
    dirichletL2Inner (W1p0.extendByZeroL h u) (W1p0.extendByZeroL h v) = dirichletL2Inner u v ∧
      dirichletBilin (W1p0.extendByZeroL h u) (W1p0.extendByZeroL h v) = dirichletBilin u v :=
  ⟨polarization_of_norm_sq (W1p0.extendByZeroL h).toAddMonoidHom
      dirichletL2Inner_self dirichletL2Inner_self dirichletL2Inner_comm dirichletL2Inner_comm
      dirichletL2Inner_add_left dirichletL2Inner_add_right
      dirichletL2Inner_add_left dirichletL2Inner_add_right
      (fun w ↦ (dirichletL2NormSq_def _).trans
        ((congrArg (· ^ 2) (W1p0.norm_value_extendByZeroL (mu := volume) (p := 2) h w)).trans
          (dirichletL2NormSq_def w).symm)) u v,
   polarization_of_norm_sq (W1p0.extendByZeroL h).toAddMonoidHom
      dirichletBilin_self dirichletBilin_self dirichletBilin_comm dirichletBilin_comm
      dirichletBilin_add_left dirichletBilin_add_right
      dirichletBilin_add_left dirichletBilin_add_right
      (fun w ↦ (dirichletEnergy_def _).trans
        ((congrArg (· ^ 2) (W1p0.norm_gradient_extendByZeroL (mu := volume) (p := 2) h w)).trans
          (dirichletEnergy_def w).symm)) u v⟩

/-- **Disjoint-domain Dirichlet counting superadditivity**:
`∑ i, N^{D,≤}_{Ω_i}(λ) ≤ N^{D,≤}_Ω(λ)` for pairwise-disjoint nonempty open `Ω_i ⊆ Ω`. -/
theorem sum_dirichletCountingLe_le_of_pairwiseDisjoint (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {m : ℕ} (sub : Fin m → Opens (EuclideanSpace ℝ (Fin d))) (hsub : ∀ i, sub i ≤ Ω)
    (hne_sub : ∀ i, (sub i : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hdisj : Pairwise fun i j ↦
      Disjoint (sub i : Set (EuclideanSpace ℝ (Fin d))) (sub j : Set (EuclideanSpace ℝ (Fin d))))
    (lam : ℝ) :
    ∑ i : Fin m, dirichletCountingLe (sub i) lam ≤ dirichletCountingLe Ω lam := by
  classical
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hneΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    (hne_sub ⟨0, Nat.pos_of_ne_zero hm0⟩).mono (SetLike.coe_subset_coe.mpr (hsub _))
  have hb_sub (i : Fin m) : IsBounded (sub i : Set (EuclideanSpace ℝ (Fin d))) :=
    hb.subset (SetLike.coe_subset_coe.mpr (hsub i))
  set N : Fin m → ℕ := fun i ↦ dirichletCountingLe (sub i) lam
  set S : ℕ := ∑ i : Fin m, N i
  by_cases hsum0 : S = 0
  · change S ≤ dirichletCountingLe Ω lam; rw [hsum0]; exact Nat.zero_le _
  have : NeZero d := ⟨by omega⟩
  have hsum_pos : 1 ≤ S := Nat.pos_of_ne_zero hsum0
  choose basis κ eigvec _ _ _ hval heig hid _ using
    fun i : Fin m ↦ exists_dirichlet_hilbertBasis_of_isBounded (hb_sub i) (hne_sub i)
  let Idx := Σ i : Fin m, Fin (N i)
  let Ψ : Idx → W1p0 volume Ω 2 := fun p ↦ W1p0.extendByZeroL (hsub p.1) (eigvec p.1 p.2.val)
  have hκ_le (p : Idx) : κ p.1 p.2.val ≤ lam := by
    have hfin := finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded
      (hb_sub p.1) (hne_sub p.1) lam
    rw [← hid p.1 p.2.val,
      dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe (hne_sub p.1) hfin (by omega)]
    exact p.2.isLt
  have hortho_L2 (p q : Idx) : dirichletL2FormBilin Ω (Ψ p) (Ψ q) = if p = q then 1 else 0 := by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    rw [dirichletL2FormBilin_apply]
    by_cases hij : i₁ = i₂
    · subst hij
      rw [(extendByZeroL_preserve_forms (hsub i₁) _ _).1, dirichletL2Inner_def, hval i₁ j₁.val,
        hval i₁ j₂.val, orthonormal_inner_eq_ite (basis i₁).orthonormal j₁.val j₂.val]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hne_sig : (⟨i₁, j₁⟩ : Idx) ≠ ⟨i₁, j₂⟩ :=
          fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [ite_eq_right (Fin.val_ne_of_ne hj), ite_eq_right hne_sig]
    · have hne_sig : (⟨i₁, j₁⟩ : Idx) ≠ ⟨i₂, j₂⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      rw [ite_eq_right hne_sig]
      exact (extendByZeroL_ortho_of_disjoint (hsub i₁) (hsub i₂) (hdisj hij) _ _).1
  have hortho_En (p q : Idx) :
      dirichletFormBilin Ω (Ψ p) (Ψ q) = if p = q then κ p.1 p.2.val else 0 := by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    rw [dirichletFormBilin_apply]
    by_cases hij : i₁ = i₂
    · subst hij
      rw [(extendByZeroL_preserve_forms (hsub i₁) _ _).2, heig i₁ j₁.val (eigvec i₁ j₂.val),
        dirichletL2Inner_def, hval i₁ j₁.val, hval i₁ j₂.val,
        orthonormal_inner_eq_ite (basis i₁).orthonormal j₁.val j₂.val]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hne_sig : (⟨i₁, j₁⟩ : Idx) ≠ ⟨i₁, j₂⟩ :=
          fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [ite_eq_right (Fin.val_ne_of_ne hj), mul_zero, ite_eq_right hne_sig]
    · have hne_sig : (⟨i₁, j₁⟩ : Idx) ≠ ⟨i₂, j₂⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      rw [ite_eq_right hne_sig]
      exact (extendByZeroL_ortho_of_disjoint (hsub i₁) (hsub i₂) (hdisj hij) _ _).2
  obtain ⟨hL2, hEn, hli⟩ := fintype_ortho_norms_and_li hortho_L2 hortho_En
  let L : Submodule ℝ (W1p0 volume Ω 2) := Submodule.span ℝ (Set.range Ψ)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Ψ)
  have hrank : Module.finrank ℝ L = S := by rw [finrank_span_eq_card hli]; simp [Idx, S]
  have hRay : ∀ u ∈ L, u ≠ 0 → dirichletRayleighQuotient u ≤ lam := by
    intro u huL hu0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huL
    rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.mpr hu0),
      hEn c, hL2 c, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hκ_le p) (sq_nonneg _)
  have heig_le := dirichletVariationalEigenvalue_le_of_finrank hsum_pos hrank hRay
  have hfinΩ := finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hb hneΩ lam
  exact (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hneΩ hfinΩ hsum_pos).mp
    heig_le

/-- **Disjoint-tiling Neumann counting subadditivity**: `N^{N,≤}_Ω(λ) ≤ ∑ i, N^{N,≤}_{Ω_i}(λ)`
for pairwise-disjoint nonempty open `Ω_i ⊆ Ω` covering `Ω` up to measure zero. -/
theorem neumannCountingLe_le_sum_of_pairwiseDisjoint (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {m : ℕ} (sub : Fin m → Opens (EuclideanSpace ℝ (Fin d))) (hsub : ∀ i, sub i ≤ Ω)
    (hne_sub : ∀ i, (sub i : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hK_sub : ∀ i, IsCompactOperator (W1p.value (mu := volume) (Omega := sub i) (p := 2)))
    (hdisj : Pairwise fun i j ↦
      Disjoint (sub i : Set (EuclideanSpace ℝ (Fin d))) (sub j : Set (EuclideanSpace ℝ (Fin d))))
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ i : Fin m, (sub i : Set (EuclideanSpace ℝ (Fin d)))) = 0) (lam : ℝ) :
    neumannCountingLe Ω lam ≤ ∑ i : Fin m, neumannCountingLe (sub i) lam := by
  by_cases hlam_neg : lam < 0
  · have h0 : neumannCountingLe Ω lam = 0 := by
      rw [neumannCountingLe_def]
      have hempty : {k : ℕ | neumannEigenvalue Ω k ≤ lam} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hlam_neg.trans_le (neumannEigenvalue_nonneg Ω k)
      rw [hempty, Set.ncard_empty]
    rw [h0]; exact Nat.zero_le _
  have hlam_nn : 0 ≤ lam := not_lt.mp hlam_neg
  have hgap_i (i : Fin m) : ∃ ε > 0,
      neumannCounting (sub i) (lam + ε) = neumannCountingLe (sub i) lam := by
    have hgt : lam < neumannEigenvalue (sub i) (neumannCountingLe (sub i) lam) := by
      by_contra hle
      have h := (neumannEigenvalue_le_iff hd (hne_sub i) (hK_sub i)
        (neumannCountingLe (sub i) lam) lam).mp (not_lt.mp hle)
      omega
    set δ : ℝ := (neumannEigenvalue (sub i) (neumannCountingLe (sub i) lam) - lam) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    refine ⟨δ, hδ_pos, le_antisymm ?_ ?_⟩
    · by_contra hgt_cnt; push Not at hgt_cnt
      have hlt := (neumannEigenvalue_lt_iff hd (hne_sub i) (hK_sub i)
        (neumannCountingLe (sub i) lam) (lam + δ)).mpr hgt_cnt
      dsimp only [δ] at hlt; linarith
    · rw [neumannCounting_eq_ncard hd (hne_sub i) (hK_sub i), neumannCountingLe_def]
      exact Set.ncard_le_ncard
        (fun _ (hk : neumannEigenvalue (sub i) _ ≤ lam) ↦
          lt_of_le_of_lt hk (lt_add_of_pos_right _ hδ_pos))
        (finite_setOf_neumannEigenvalue_lt hd (hne_sub i) (hK_sub i) _)
  choose ε hε_pos hε_eq using hgap_i
  by_cases hm0 : m = 0
  · subst hm0
    have hvol0 : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by simpa using hnull
    exact absurd hvol0 (Ω.isOpen.measure_pos volume hne).ne'
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, by simp⟩
  set ε₀ : ℝ := (Finset.univ.image ε).min' (hne_fin.image ε)
  have hε₀_pos : 0 < ε₀ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne_fin.image ε))
    linarith [hε_pos i]
  have hε₀_le (i : Fin m) : ε₀ ≤ ε i :=
    Finset.min'_le _ (ε i) (Finset.mem_image_of_mem ε (Finset.mem_univ i))
  calc neumannCountingLe Ω lam
      ≤ neumannCounting Ω (lam + ε₀) := by
        rw [neumannCountingLe_def, neumannCounting_eq_ncard hd hne hK (lam + ε₀)]
        exact Set.ncard_le_ncard
          (fun _ (hk : neumannEigenvalue Ω _ ≤ lam) ↦
            lt_of_le_of_lt hk (lt_add_of_pos_right _ hε₀_pos))
          (finite_setOf_neumannEigenvalue_lt hd hne hK (lam + ε₀))
    _ ≤ ∑ i : Fin m, neumannCounting (sub i) (lam + ε₀) :=
        neumannCounting_le_sum_of_pairwiseDisjoint hd sub hK_sub hsub hdisj hnull (by linarith)
    _ ≤ ∑ i : Fin m, neumannCounting (sub i) (lam + ε i) :=
        Finset.sum_le_sum fun i _ ↦
          neumannCounting_mono hd (hne_sub i) (hK_sub i) (by linarith [hε₀_le i])
    _ = ∑ i : Fin m, neumannCountingLe (sub i) lam :=
        Finset.sum_congr rfl fun i _ ↦ hε_eq i

end Bracketing

/-! ### Section 2: Pólya's Conjecture for the Dirichlet Laplacian & Congruent Open Tilings -/

section PolyaAndTiling

private theorem volume_mapOpen_eq {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    volume (mapOpen e Ω : Set (EuclideanSpace ℝ (Fin d))) =
      volume (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hpre : e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (mapOpen e Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (e.toEquiv.image_eq_preimage_symm _).symm
  rw [← hpre, e.symm.measurePreserving.measure_preimage Ω.isOpen.measurableSet.nullMeasurableSet]

private theorem volume_real_mapOpen_eq {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    volume.real (mapOpen e Ω : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  simp only [Measure.real, volume_mapOpen_eq]

private theorem volume_real_scaleOpen_eq {d : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    volume.real (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin d))) =
      a ^ d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have himg : (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin d))) =
      a • (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [coe_scaleOpen, Set.mem_smul_set]
  have hv := Measure.addHaar_smul volume a (Ω : Set (EuclideanSpace ℝ (Fin d)))
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (pow_pos ha d)] at hv
  rw [Measure.real, Measure.real, himg, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha.le d)]

/-- Object-wise Pólya inequality for the Dirichlet Laplacian:
`∀ λ ≥ 0, N^{D,≤}_Ω(λ) ≤ L_{0, d} |Ω| λ^{d/2}`. -/
def SatisfiesPolyaDirichlet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ lam : ℝ, 0 ≤ lam →
    (dirichletCountingLe Ω lam : ℝ) ≤
      semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        lam ^ ((d : ℝ) / 2)

/-- Definitional unfolding of `SatisfiesPolyaDirichlet`. -/
theorem satisfiesPolyaDirichlet_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaDirichlet Ω =
      (∀ lam : ℝ, 0 ≤ lam →
        (dirichletCountingLe Ω lam : ℝ) ≤
          semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
            lam ^ ((d : ℝ) / 2)) := rfl

@[simp, grind =]
theorem satisfiesPolyaDirichlet_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaDirichlet Ω ↔
      ∀ lam : ℝ, 0 ≤ lam →
        (dirichletCountingLe Ω lam : ℝ) ≤
          semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
            lam ^ ((d : ℝ) / 2) := Iff.rfl

/-- **Pólya's Conjecture for the Dirichlet Laplacian** in dimension `d`. -/
def PolyaDirichletConjecture (d : ℕ) : Prop :=
  ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
    (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
    SatisfiesPolyaDirichlet Ω

/-- Definitional unfolding of `PolyaDirichletConjecture`. -/
theorem polyaDirichletConjecture_def (d : ℕ) :
    PolyaDirichletConjecture d =
      (∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        SatisfiesPolyaDirichlet Ω) := rfl

@[simp, grind =]
theorem polyaDirichletConjecture_iff (d : ℕ) :
    PolyaDirichletConjecture d ↔
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        SatisfiesPolyaDirichlet Ω := Iff.rfl

/-- Frequency-parameter (`μ²` with `μ ≥ 0`) reformulation of `SatisfiesPolyaDirichlet`. -/
theorem satisfiesPolyaDirichlet_iff_sq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaDirichlet Ω ↔
      ∀ mu : ℝ, 0 ≤ mu →
        (dirichletCountingLe Ω (mu ^ 2) : ℝ) ≤
          semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * mu ^ d := by
  have hpow (mu : ℝ) (hmu : 0 ≤ mu) : (mu ^ 2) ^ ((d : ℝ) / 2) = mu ^ d := by
    rw [← Real.rpow_natCast mu 2, ← Real.rpow_mul hmu,
      show (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine ⟨fun h mu hmu ↦ by simpa only [hpow mu hmu] using h (mu ^ 2) (sq_nonneg mu),
    fun h lam hlam ↦ ?_⟩
  have h1 := h (Real.sqrt lam) (Real.sqrt_nonneg lam)
  rwa [Real.sq_sqrt hlam, ← hpow (Real.sqrt lam) (Real.sqrt_nonneg lam), Real.sq_sqrt hlam] at h1

/-- Frequency-parameter (`μ²` with `μ ≥ 0`) reformulation of `SatisfiesPolyaNeumann`. -/
theorem satisfiesPolyaNeumann_iff_sq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaNeumann Ω ↔
      ∀ mu : ℝ, 0 ≤ mu →
        semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * mu ^ d ≤
          (neumannCountingLe Ω (mu ^ 2) : ℝ) := by
  have hpow (mu : ℝ) (hmu : 0 ≤ mu) : (mu ^ 2) ^ ((d : ℝ) / 2) = mu ^ d := by
    rw [← Real.rpow_natCast mu 2, ← Real.rpow_mul hmu,
      show (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine ⟨fun h mu hmu ↦ by simpa only [hpow mu hmu] using h (mu ^ 2) (sq_nonneg mu),
    fun h lam hlam ↦ ?_⟩
  have h1 := h (Real.sqrt lam) (Real.sqrt_nonneg lam)
  rwa [Real.sq_sqrt hlam, ← hpow (Real.sqrt lam) (Real.sqrt_nonneg lam), Real.sq_sqrt hlam] at h1

/-- **Eigenvalue reformulation of `SatisfiesPolyaDirichlet`** on bounded open domains (`1 ≤ d`). -/
theorem satisfiesPolyaDirichlet_iff_eigenvalue {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SatisfiesPolyaDirichlet Ω ↔
      ∀ n : ℕ, 1 ≤ n →
        ((n : ℝ) / (semiclassicalConst 0 d *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ ((2 : ℝ) / d) ≤
          dirichletVariationalEigenvalue Ω n := by
  have hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  have hc_pos : 0 < semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    mul_pos (semiclassicalConst_pos le_rfl d) hV_pos
  have hα_pos : 0 < (d : ℝ) / 2 := by positivity
  rw [satisfiesPolyaDirichlet_iff,
    dirichletCountingLe_power_upper_bound_iff hd hne hb hc_pos hα_pos]
  simp only [show (1 : ℝ) / ((d : ℝ) / 2) = (2 : ℝ) / d by field_simp]

/-- **Eigenvalue reformulation of `SatisfiesPolyaNeumann`** on bounded open domains (`1 ≤ d`). -/
theorem satisfiesPolyaNeumann_iff_eigenvalue {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) :
    SatisfiesPolyaNeumann Ω ↔
      ∀ n : ℕ, 1 ≤ n →
        neumannEigenvalue Ω n ≤
          ((n : ℝ) / (semiclassicalConst 0 d *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ ((2 : ℝ) / d) := by
  have hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  have hc_pos : 0 < semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    mul_pos (semiclassicalConst_pos le_rfl d) hV_pos
  have hα_pos : 0 < (d : ℝ) / 2 := by positivity
  rw [satisfiesPolyaNeumann_iff,
    neumannCountingLe_power_lower_bound_iff hd hne hb.measure_lt_top hK hc_pos hα_pos]
  simp only [show (1 : ℝ) / ((d : ℝ) / 2) = (2 : ℝ) / d by field_simp]

/-- Rigid isometry invariance of `SatisfiesPolyaDirichlet`. -/
@[grind =]
theorem satisfiesPolyaDirichlet_mapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaDirichlet (mapOpen e Ω) ↔ SatisfiesPolyaDirichlet Ω := by
  simp only [satisfiesPolyaDirichlet_iff, dirichletCountingLe_mapOpen, volume_real_mapOpen_eq]

/-- Rigid isometry invariance of `SatisfiesPolyaNeumann`. -/
@[grind =]
theorem satisfiesPolyaNeumann_mapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaNeumann (mapOpen e Ω) ↔ SatisfiesPolyaNeumann Ω := by
  simp only [satisfiesPolyaNeumann_iff, neumannCountingLe_mapOpen, volume_real_mapOpen_eq]

private theorem weylTerm_scaleOpen {d : ℕ} {a : ℝ} (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {lam : ℝ} (hlam : 0 ≤ lam) :
    semiclassicalConst 0 d * volume.real (scaleOpen a ha Ω : Set (Eucl d)) *
      lam ^ ((d : ℝ) / 2) =
      semiclassicalConst 0 d * volume.real (Ω : Set (Eucl d)) *
        (a ^ 2 * lam) ^ ((d : ℝ) / 2) := by
  rw [volume_real_scaleOpen_eq, Real.mul_rpow (sq_nonneg a) hlam, ← Real.rpow_natCast a 2,
    ← Real.rpow_mul ha.le, show (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring,
    Real.rpow_natCast]; ring

/-- Scaling invariance of `SatisfiesPolyaDirichlet` under positive dilations `a > 0`. -/
theorem satisfiesPolyaDirichlet_scaleOpen {d : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaDirichlet (scaleOpen a ha Ω) ↔ SatisfiesPolyaDirichlet Ω :=
  ⟨fun h lam hlam ↦ by
      have h1 := h (lam / a ^ 2) (div_nonneg hlam (sq_nonneg a))
      rwa [dirichletCountingLe_scaleOpen, weylTerm_scaleOpen ha Ω (div_nonneg hlam (sq_nonneg a)),
        mul_div_cancel₀ _ (sq_pos_of_pos ha).ne'] at h1,
    fun h lam hlam ↦ by
      rw [dirichletCountingLe_scaleOpen, weylTerm_scaleOpen ha Ω hlam]
      exact h (a ^ 2 * lam) (mul_nonneg (sq_nonneg a) hlam)⟩

/-- Scaling invariance of `SatisfiesPolyaNeumann` under positive dilations `a > 0`. -/
theorem satisfiesPolyaNeumann_scaleOpen {d : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaNeumann (scaleOpen a ha Ω) ↔ SatisfiesPolyaNeumann Ω :=
  ⟨fun h lam hlam ↦ by
      have h1 := h (lam / a ^ 2) (div_nonneg hlam (sq_nonneg a))
      rwa [neumannCountingLe_scaleOpen, weylTerm_scaleOpen ha Ω (div_nonneg hlam (sq_nonneg a)),
        mul_div_cancel₀ _ (sq_pos_of_pos ha).ne'] at h1,
    fun h lam hlam ↦ by
      rw [neumannCountingLe_scaleOpen, weylTerm_scaleOpen ha Ω hlam]
      exact h (a ^ 2 * lam) (mul_nonneg (sq_nonneg a) hlam)⟩

/-- **Congruent open tiling** of `Ω` by `ℓ ≥ 1` pairwise-disjoint isometric copies of `Ω'` covering
`Ω` up to Lebesgue measure zero. -/
def IsCongruentOpenTiling {d : ℕ} (Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ ∃ g : Fin ℓ → (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)),
    (∀ i, mapOpen (g i) Ω' ≤ Ω) ∧
    (Pairwise fun i j ↦ Disjoint (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d)))
      (mapOpen (g j) Ω' : Set (EuclideanSpace ℝ (Fin d)))) ∧
    volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ i : Fin ℓ, (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d)))) = 0

/-- Definitional unfolding of `IsCongruentOpenTiling`. -/
theorem isCongruentOpenTiling_def {d : ℕ} (Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))) (ℓ : ℕ) :
    IsCongruentOpenTiling Ω' Ω ℓ =
      (1 ≤ ℓ ∧ ∃ g : Fin ℓ → (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)),
        (∀ i, mapOpen (g i) Ω' ≤ Ω) ∧
        (Pairwise fun i j ↦ Disjoint (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d)))
          (mapOpen (g j) Ω' : Set (EuclideanSpace ℝ (Fin d)))) ∧
        volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
          ⋃ i : Fin ℓ, (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d)))) = 0) := rfl

@[simp, grind =]
theorem isCongruentOpenTiling_iff {d : ℕ} (Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))) (ℓ : ℕ) :
    IsCongruentOpenTiling Ω' Ω ℓ ↔
      1 ≤ ℓ ∧ ∃ g : Fin ℓ → (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)),
        (∀ i, mapOpen (g i) Ω' ≤ Ω) ∧
        (Pairwise fun i j ↦ Disjoint (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d)))
          (mapOpen (g j) Ω' : Set (EuclideanSpace ℝ (Fin d)))) ∧
        volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
          ⋃ i : Fin ℓ, (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d)))) = 0 := Iff.rfl

/-- Measure additivity of a congruent open tiling: `|Ω| = ℓ |Ω'|` when `Ω` has finite measure. -/
theorem IsCongruentOpenTiling.volume_real_eq {d : ℕ}
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (htil : IsCongruentOpenTiling Ω' Ω ℓ)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) :
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (ℓ : ℝ) * volume.real (Ω' : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨_, g, hsub, hdisj, hnull⟩ := htil
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ i : Fin ℓ, (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d)))
  have hU_sub : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Set.iUnion_subset fun i ↦ SetLike.coe_subset_coe.mpr (hsub i)
  have hvol_Ω : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) = volume U := by
    refine le_antisymm ?_ (measure_mono hU_sub)
    calc volume (Ω : Set (EuclideanSpace ℝ (Fin d)))
        ≤ volume U + volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ U) := by
          conv_lhs => rw [(union_sdiff_cancel hU_sub).symm]
          exact measure_union_le U _
      _ = volume U := by rw [hnull, add_zero]
  have hvol_U : volume U =
      ∑ i : Fin ℓ, volume (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [show U = ⋃ i ∈ (Finset.univ : Finset (Fin ℓ)),
      (mapOpen (g i) Ω' : Set (EuclideanSpace ℝ (Fin d))) by simp [U]]
    exact measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
      fun i _ ↦ (mapOpen (g i) Ω').isOpen.measurableSet
  rw [Measure.real, Measure.real, hvol_Ω, hvol_U, ENNReal.toReal_sum fun i _ ↦
    ne_top_of_le_ne_top hfin (measure_mono (SetLike.coe_subset_coe.mpr (hsub i)))]
  simp only [volume_mapOpen_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem IsCongruentOpenTiling.mul_dirichletCountingLe_le {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (Eucl d)} {ℓ : ℕ} (hne' : (Ω' : Set (Eucl d)).Nonempty)
    (hb : IsBounded (Ω : Set (Eucl d))) (htil : IsCongruentOpenTiling Ω' Ω ℓ) (lam : ℝ) :
    (ℓ : ℝ) * (dirichletCountingLe Ω' lam : ℝ) ≤ (dirichletCountingLe Ω lam : ℝ) := by
  obtain ⟨_, g, hsub, hdisj, _⟩ := htil
  have hnat := sum_dirichletCountingLe_le_of_pairwiseDisjoint hd hb (fun i ↦ mapOpen (g i) Ω')
    hsub (fun i ↦ by rw [coe_mapOpen]; exact hne'.image _) hdisj lam
  simp only [dirichletCountingLe_mapOpen, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hnat
  exact_mod_cast hnat

private theorem IsCongruentOpenTiling.neumannCountingLe_le_mul {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (Eucl d)} {ℓ : ℕ} (hne' : (Ω' : Set (Eucl d)).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    (hK' : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω') (p := 2)))
    (htil : IsCongruentOpenTiling Ω' Ω ℓ) (lam : ℝ) :
    (neumannCountingLe Ω lam : ℝ) ≤ (ℓ : ℝ) * (neumannCountingLe Ω' lam : ℝ) := by
  obtain ⟨hℓ, g, hsub, hdisj, hnull⟩ := htil
  have hne_i (i : Fin ℓ) : (mapOpen (g i) Ω' : Set (Eucl d)).Nonempty := by
    rw [coe_mapOpen]; exact hne'.image _
  have hnat := neumannCountingLe_le_sum_of_pairwiseDisjoint hd
    ((hne_i ⟨0, hℓ⟩).mono (SetLike.coe_subset_coe.mpr (hsub ⟨0, hℓ⟩))) hK
    (fun i ↦ mapOpen (g i) Ω') hsub hne_i
    (fun i ↦ isCompactOperator_valueL_mapOpen (g i) hK') hdisj hnull lam
  simp only [neumannCountingLe_mapOpen, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hnat
  exact_mod_cast hnat

/-- **Dirichlet Pólya tiling inheritance**: if a bounded open set `Ω ⊆ ℝ^d` (`1 ≤ d`) satisfies
`SatisfiesPolyaDirichlet Ω` and admits a congruent open tiling by `ℓ` isometric copies of `Ω'`,
then `SatisfiesPolyaDirichlet Ω'`. -/
theorem SatisfiesPolyaDirichlet.of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hP : SatisfiesPolyaDirichlet Ω) (htil : IsCongruentOpenTiling Ω' Ω ℓ) :
    SatisfiesPolyaDirichlet Ω' := by
  by_cases hne' : (Ω' : Set (Eucl d)).Nonempty
  · intro lam hlam
    have hP_lam := hP lam hlam; rw [htil.volume_real_eq hb.measure_lt_top.ne] at hP_lam
    exact le_of_mul_le_mul_left ((htil.mul_dirichletCountingLe_le hd hne' hb lam).trans
      (hP_lam.trans_eq (by ring))) (Nat.cast_pos.mpr htil.1)
  · rw [Set.not_nonempty_iff_eq_empty] at hne'
    have hbot : Ω' = ⊥ := Opens.ext hne'; subst hbot
    obtain ⟨_, g, _, _, hnull⟩ := htil
    have hvol0 : volume (Ω : Set (Eucl d)) = 0 := by simpa [coe_mapOpen] using hnull
    have hemptyΩ : (Ω : Set (Eucl d)) = ∅ := by_contra fun hneΩ ↦
      (Ω.isOpen.measure_pos volume (Set.ne_empty_iff_nonempty.mp hneΩ)).ne' hvol0
    rwa [← (Opens.ext hemptyΩ : Ω = ⊥)]

/-- **Strict Dirichlet Pólya tiling inheritance** across congruent open tilings (`1 ≤ d`). -/
theorem strict_polyaDirichlet_of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hne' : (Ω' : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hstrict : ∀ lam > 0, (dirichletCountingLe Ω lam : ℝ) <
      semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        lam ^ ((d : ℝ) / 2))
    (htil : IsCongruentOpenTiling Ω' Ω ℓ) :
    ∀ lam > 0, (dirichletCountingLe Ω' lam : ℝ) <
      semiclassicalConst 0 d * volume.real (Ω' : Set (EuclideanSpace ℝ (Fin d))) *
        lam ^ ((d : ℝ) / 2) := fun lam hlam ↦ by
  have hs := hstrict lam hlam; rw [htil.volume_real_eq hb.measure_lt_top.ne] at hs
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (htil.mul_dirichletCountingLe_le hd hne' hb lam)
    (hs.trans_eq (by ring))) (Nat.cast_nonneg ℓ)

/-- **Neumann Pólya tiling inheritance**: if a bounded open set `Ω ⊆ ℝ^d` (`1 ≤ d`) with compact
Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)` satisfies `SatisfiesPolyaNeumann Ω` and admits a congruent
open tiling by `ℓ` isometric copies of a nonempty open set `Ω'` with compact embedding
`W^{1,2}(Ω') ↪ L²(Ω')`, then `SatisfiesPolyaNeumann Ω'`. -/
theorem SatisfiesPolyaNeumann.of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hne' : (Ω' : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    (hK' : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω') (p := 2)))
    (hP : SatisfiesPolyaNeumann Ω) (htil : IsCongruentOpenTiling Ω' Ω ℓ) :
    SatisfiesPolyaNeumann Ω' := fun lam hlam ↦ by
  have hP_lam := hP lam hlam; rw [htil.volume_real_eq hb.measure_lt_top.ne] at hP_lam
  exact le_of_mul_le_mul_left (((le_of_eq (by ring)).trans hP_lam).trans
    (htil.neumannCountingLe_le_mul hd hne' hK hK' lam)) (Nat.cast_pos.mpr htil.1)

/-- **Strict Neumann Pólya tiling inheritance** across congruent open tilings (`1 ≤ d`). -/
theorem strict_polyaNeumann_of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hne' : (Ω' : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    (hK' : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω') (p := 2)))
    (hstrict : ∀ lam > 0,
      semiclassicalConst 0 d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        lam ^ ((d : ℝ) / 2) < (neumannCountingLe Ω lam : ℝ))
    (htil : IsCongruentOpenTiling Ω' Ω ℓ) :
    ∀ lam > 0,
      semiclassicalConst 0 d * volume.real (Ω' : Set (EuclideanSpace ℝ (Fin d))) *
        lam ^ ((d : ℝ) / 2) < (neumannCountingLe Ω' lam : ℝ) := fun lam hlam ↦ by
  have hs := hstrict lam hlam; rw [htil.volume_real_eq hb.measure_lt_top.ne] at hs
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le ((le_of_eq (by ring)).trans_lt hs)
    (htil.neumannCountingLe_le_mul hd hne' hK hK' lam)) (Nat.cast_nonneg ℓ)

end PolyaAndTiling

/-! ### Section 3: Domain-Authentic Pólya and Tiling Witnesses -/

section PolyaWitnesses

/-- Boundary witness: the empty open set satisfies `SatisfiesPolyaDirichlet` in any dimension. -/
theorem satisfiesPolyaDirichlet_bot {d : ℕ} :
    SatisfiesPolyaDirichlet (⊥ : Opens (EuclideanSpace ℝ (Fin d))) := by
  intro lam _
  have hv0 : volume.real ((⊥ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = 0 := by simp [Measure.real]
  rw [dirichletCountingLe_bot, hv0, mul_zero, zero_mul, Nat.cast_zero]

/-- Positive witness: `(0, 1)` tiles `(0, 2)` by `2` translated copies up to `{1}`. -/
theorem isCongruentOpenTiling_intervalDomain_zero_two :
    IsCongruentOpenTiling (intervalDomain 0 1) (intervalDomain 0 2) 2 := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : Fin 2 → (EuclideanSpace ℝ (Fin 1) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 1)) := fun i ↦
    if i = 0 then AffineIsometryEquiv.refl ℝ _ else AffineIsometryEquiv.vaddConst ℝ e1
  have hmap0 : (mapOpen (g 0) (intervalDomain 0 1) : Set (EuclideanSpace ℝ (Fin 1))) =
      (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by ext x; simp [coe_mapOpen, g]
  have hmap1 : (mapOpen (g 1) (intervalDomain 0 1) : Set (EuclideanSpace ℝ (Fin 1))) =
      (intervalDomain 1 2 : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x
    simp only [coe_mapOpen, Set.mem_image, SetLike.mem_coe, mem_intervalDomain, g,
      one_ne_zero, ↓reduceIte, AffineIsometryEquiv.coe_vaddConst, vadd_eq_add]
    have he1 : e1 0 = 1 := by simp [e1]
    refine ⟨by rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩; simp only [PiLp.add_apply, he1]
               exact ⟨by linarith, by linarith⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨x - e1,
        by simp only [PiLp.sub_apply, he1]; exact ⟨by linarith, by linarith⟩, by abel⟩⟩
  refine ⟨by omega, g, ?_, ?_, ?_⟩
  · intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [← SetLike.coe_subset_coe, hmap0]; intro x hx
      rw [SetLike.mem_coe, mem_intervalDomain] at hx ⊢; exact ⟨hx.1, by linarith [hx.2]⟩
    · rw [← SetLike.coe_subset_coe, hmap1]; intro x hx
      rw [SetLike.mem_coe, mem_intervalDomain] at hx ⊢; exact ⟨by linarith [hx.1], hx.2⟩
  · intro i j hij
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (hij rfl).elim
    · rw [hmap0, hmap1, Set.disjoint_left]
      intro x hx0 hx1; rw [SetLike.mem_coe, mem_intervalDomain] at hx0 hx1; linarith [hx0.2, hx1.1]
    · rw [hmap1, hmap0, Set.disjoint_left]
      intro x hx1 hx0; rw [SetLike.mem_coe, mem_intervalDomain] at hx0 hx1; linarith [hx0.2, hx1.1]
    · exact (hij rfl).elim
  · have hunion : (⋃ i : Fin 2, (mapOpen (g i) (intervalDomain 0 1) :
        Set (EuclideanSpace ℝ (Fin 1)))) =
        (intervalDomain 0 1 : Set _) ∪ (intervalDomain 1 2 : Set _) := by
      ext x; simp only [Set.mem_iUnion, Fin.exists_fin_two, hmap0, hmap1, Set.mem_union]
    have hdiff_sub : ((intervalDomain 0 2 : Set _) \
        ⋃ i : Fin 2, (mapOpen (g i) (intervalDomain 0 1) : Set _)) ⊆ {e1} := by
      intro x ⟨hx, hnot⟩
      rw [hunion, Set.mem_union, not_or, SetLike.mem_coe, SetLike.mem_coe,
        mem_intervalDomain, mem_intervalDomain] at hnot
      rw [SetLike.mem_coe, mem_intervalDomain] at hx
      have hx_eq : x 0 = 1 := by
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact hnot.1 ⟨hx.1, hlt⟩
        · exact hnot.2 ⟨hgt, hx.2⟩
      rw [Set.mem_singleton_iff]; ext k; fin_cases k; simpa [e1] using hx_eq
    exact measure_mono_null hdiff_sub (by simp)

/-- Negative witness: `(0, 1)` does not tile `(0, 3)` with `2` copies (`3 ≠ 2 * 1`). -/
theorem not_isCongruentOpenTiling_intervalDomain_zero_three :
    ¬ IsCongruentOpenTiling (intervalDomain 0 1) (intervalDomain 0 3) 2 := by
  intro htil
  have hvol := htil.volume_real_eq isBounded_intervalDomain.measure_lt_top.ne
  have hvol_int (b : ℝ) (hb : 0 ≤ b) :
      volume.real (intervalDomain 0 b : Set (EuclideanSpace ℝ (Fin 1))) = b := by
    let φ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun t ↦ EuclideanSpace.single 0 t
        invFun := fun x ↦ x 0
        map_add' := fun s t ↦ by ext i; fin_cases i; simp
        map_smul' := fun c t ↦ by ext i; fin_cases i; simp
        left_inv := fun t ↦ by simp
        right_inv := fun x ↦ by ext i; fin_cases i; simp
        norm_map' := fun t ↦ by simp }
    have hmp : MeasurePreserving φ volume volume := φ.measurePreserving
    have hpre : φ ⁻¹' (intervalDomain 0 b : Set (EuclideanSpace ℝ (Fin 1))) = Set.Ioo 0 b := by
      ext t; simp [φ]
    have hv : volume (intervalDomain 0 b : Set (EuclideanSpace ℝ (Fin 1))) =
        volume (Set.Ioo 0 b) := by
      rw [← hmp.measure_preimage (intervalDomain 0 b).isOpen.measurableSet.nullMeasurableSet, hpre]
    rw [Measure.real, hv, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hb]
  rw [hvol_int 3 (by norm_num), hvol_int 1 zero_le_one] at hvol
  norm_num at hvol

end PolyaWitnesses

end PDE

end
