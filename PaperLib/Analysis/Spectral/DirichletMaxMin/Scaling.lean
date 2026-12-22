/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting
public import PaperLib.Analysis.Spectral.NeumannSpectrum.ConvexCounting
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Strict Dirichlet Counting, Neumann Eigenbasis Compactness, and Geometric Scaling

Spectral counting and geometric transformation properties for variational Dirichlet and Neumann
Laplacians on open subsets `Ω ⊆ ℝ^d`:

1. **Strict Dirichlet counting (`PDE.dirichletCounting`) and indexing bridges**: strict sublevel
   counting `N^D_Ω(λ) = #{k ∈ ℕ | λ_{k+1}(Ω) < λ}`, 0-to-1 index bridges with
   `TauCeti.PDE.dirichletCountingLe`, finiteness, monotonicity, and strict-vs-nonstrict comparison.
2. **Neumann Hilbert-eigenbasis compactness**
   (`PDE.isCompactOperator_valueL_of_neumann_hilbertBasis`): compactness of the Sobolev embedding
   `W^{1,2}(Ω) ↪ L²(Ω)` deduced directly from any monotone divergent weak Neumann orthonormal
   eigenbasis via finite-rank spectral projections.
3. **Power-law counting-eigenvalue equivalences**: general equivalences between power-law counting
   bounds (`c * λ^α`) and variational eigenvalue bounds (`(n / c)^{1/α}`) for both Dirichlet and
   Neumann Laplacians.
4. **Rigid Euclidean isometry (`mapOpen`) and dilation (`scaleOpen`) laws**: invariance under
   `EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)` and `a > 0` scaling laws for
   `dirichletVariationalEigenvalue`, `dirichletCounting`, `dirichletCountingLe`, and
   `neumannCountingLe`, together with unit-interval counting witnesses.

## Main declarations

* `PDE.dirichletCounting`, `PDE.dirichletCounting_def`,
  `PDE.dirichletCounting_eq_setOf_one_le`, `PDE.dirichletCountingLe_eq_setOf_succ`,
  `PDE.finite_setOf_dirichletVariationalEigenvalue_lt`,
  `PDE.dirichletCounting_le_dirichletCountingLe`, `PDE.dirichletCounting_mono`
* `PDE.isCompactOperator_valueL_of_neumann_hilbertBasis`
* `PDE.dirichletCountingLe_power_upper_bound_iff`,
  `PDE.neumannCountingLe_power_lower_bound_iff`
* `PDE.dirichletVariationalEigenvalue_mapOpen`, `PDE.dirichletCounting_mapOpen`,
  `PDE.dirichletCountingLe_mapOpen`, `PDE.neumannCountingLe_mapOpen`,
  `PDE.dirichletVariationalEigenvalue_scaleOpen`, `PDE.dirichletCounting_scaleOpen`,
  `PDE.dirichletCountingLe_scaleOpen`, `PDE.neumannCountingLe_scaleOpen`
* Witnesses: `PDE.one_le_dirichletCountingLe_intervalDomain_zero_one`,
  `PDE.dirichletCounting_intervalDomain_zero_one`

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

/-! ### Section 1: Strict Dirichlet Eigenvalue Counting and Index Bridges -/

section CountingDefs

variable {d : ℕ}

/-- Strict variational Dirichlet counting function `N^D_Ω(λ) = #{k ∈ ℕ | λ_{k+1}(Ω) < λ}`. -/
def dirichletCounting (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) : ℕ :=
  ({k : ℕ | dirichletVariationalEigenvalue Ω (k + 1) < lam}).ncard

/-- Definitional unfolding of `PDE.dirichletCounting`. -/
theorem dirichletCounting_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCounting Ω lam =
      ({k : ℕ | dirichletVariationalEigenvalue Ω (k + 1) < lam}).ncard := rfl

/-- Rewrite of `PDE.dirichletCounting` over `1`-indexed eigenvalue indices `n ≥ 1`. -/
theorem dirichletCounting_eq_setOf_one_le (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCounting Ω lam =
      ({n : ℕ | 1 ≤ n ∧ dirichletVariationalEigenvalue Ω n < lam}).ncard := by
  have hinj : Function.Injective (fun k : ℕ ↦ k + 1) := fun _ _ h ↦ Nat.add_right_cancel h
  rw [dirichletCounting_def, ← Set.ncard_image_of_injective _ hinj]
  congr 1; ext n; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨k, hk, rfl⟩; exact ⟨by omega, hk⟩, fun ⟨hn, hlt⟩ ↦ ⟨n - 1, ?_, by omega⟩⟩
  rwa [Nat.sub_add_cancel hn]

/-- Rewrite of `TauCeti.PDE.dirichletCountingLe` over `0`-indexed shifted eigenvalue indices
`k + 1`. -/
theorem dirichletCountingLe_eq_setOf_succ (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCountingLe Ω lam =
      ({k : ℕ | dirichletVariationalEigenvalue Ω (k + 1) ≤ lam}).ncard := by
  have hinj : Function.Injective (fun k : ℕ ↦ k + 1) := fun _ _ h ↦ Nat.add_right_cancel h
  symm
  rw [dirichletCountingLe_def, ← Set.ncard_image_of_injective _ hinj]
  congr 1; ext n; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨k, hk, rfl⟩; exact ⟨by omega, hk⟩, fun ⟨hn, hle⟩ ↦ ⟨n - 1, ?_, by omega⟩⟩
  rwa [Nat.sub_add_cancel hn]

/-- Strict Dirichlet sublevel sets `{k : ℕ | λ_{k+1}(Ω) < λ}` are finite on nonempty bounded open
domains (`1 ≤ d`). -/
theorem finite_setOf_dirichletVariationalEigenvalue_lt (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam : ℝ) :
    {k : ℕ | dirichletVariationalEigenvalue Ω (k + 1) < lam}.Finite := by
  have : NeZero d := ⟨by omega⟩
  have hfin := finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hb hne lam
  have hpre : ((· + 1) ⁻¹' {n : ℕ | 1 ≤ n ∧ dirichletVariationalEigenvalue Ω n ≤ lam}).Finite :=
    hfin.preimage (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
  exact hpre.subset fun k (hk : dirichletVariationalEigenvalue Ω (k + 1) < lam) ↦
    show 1 ≤ k + 1 ∧ dirichletVariationalEigenvalue Ω (k + 1) ≤ lam from ⟨by omega, hk.le⟩

/-- Comparison `N^D_Ω(λ) ≤ N^{D,≤}_Ω(λ)` on nonempty bounded open domains (`1 ≤ d`). -/
theorem dirichletCounting_le_dirichletCountingLe (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam : ℝ) :
    dirichletCounting Ω lam ≤ dirichletCountingLe Ω lam := by
  have : NeZero d := ⟨by omega⟩
  rw [dirichletCounting_eq_setOf_one_le, dirichletCountingLe_def]
  exact Set.ncard_le_ncard (fun _ ⟨hn, hk⟩ ↦ ⟨hn, hk.le⟩)
    (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hb hne lam)

/-- Monotonicity of `PDE.dirichletCounting` in `λ` on nonempty bounded open domains (`1 ≤ d`). -/
theorem dirichletCounting_mono (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    dirichletCounting Ω lam₁ ≤ dirichletCounting Ω lam₂ :=
  Set.ncard_le_ncard (fun _ (hk : _ < lam₁) ↦ lt_of_lt_of_le hk h)
    (finite_setOf_dirichletVariationalEigenvalue_lt hd hne hb lam₂)

end CountingDefs

/-! ### Section 2: Neumann Hilbert-Eigenbasis Compactness & Power-Law Counting Equivalences -/

section CompactnessAndPowerLaw

private theorem orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private theorem bilinForm_sub_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : LinearMap.BilinForm ℝ V) (hsym : ∀ x y, a x y = a y x)
    {e : ℕ → V} {μ c : ℕ → ℝ} (v : V) (N : ℕ)
    (hae : ∀ i j, a (e i) (e j) = if i = j then μ i else 0)
    (hev : ∀ k, a (e k) v = μ k * c k) :
    a (v - ∑ k ∈ Finset.range N, c k • e k) (v - ∑ k ∈ Finset.range N, c k • e k) =
      a v v - ∑ k ∈ Finset.range N, μ k * (c k) ^ 2 := by
  let sN := ∑ k ∈ Finset.range N, c k • e k
  have hsNv : a sN v = ∑ k ∈ Finset.range N, μ k * (c k) ^ 2 := by
    simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hev]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsNsN : a sN sN = ∑ k ∈ Finset.range N, μ k * (c k) ^ 2 := by
    simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hae]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk]) (fun h ↦ (h hk).elim)]; simp; ring
  change a (v - sN) (v - sN) = _
  simp only [map_sub, LinearMap.sub_apply, hsym v sN, hsNv, hsNsN]; ring

/-- **Neumann Hilbert-eigenbasis compactness criterion**: a monotone divergent weak Neumann
orthonormal eigenbasis implies compactness of `W^{1,2}(Ω) ↪ L²(Ω)`. -/
theorem isCompactOperator_valueL_of_neumann_hilbertBasis {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ν : ℕ → ℝ} (hν_nn : ∀ k, 0 ≤ ν k) (hmono : Monotone ν) (htend : Tendsto ν atTop atTop)
    {eigvec : ℕ → W1p volume Ω 2} (hval : ∀ k, W1p.value (eigvec k) = basis k)
    (heig : ∀ k (w : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec k) w = ν k * neumannL2Bilin Ω (eigvec k) w) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  let P : ℕ → H →L[ℝ] H := fun N ↦
    ∑ k ∈ Finset.range N, (innerSL ℝ (basis k)).smulRight (basis k)
  let R : ℕ → W1p volume Ω 2 →L[ℝ] H := fun N ↦
    (P N).comp (W1p.value (mu := volume) (Omega := Ω) (p := 2))
  have hR_compact (N : ℕ) : IsCompactOperator (R N) := by
    have hsub : LinearMap.range (R N : W1p volume Ω 2 →ₗ[ℝ] H) ≤
        Submodule.span ℝ (basis '' (Finset.range N : Set ℕ)) := by
      rintro _ ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have : Module.Finite ℝ (Submodule.span ℝ (basis '' (Finset.range N : Set ℕ))) :=
      Module.Finite.span_of_finite ℝ ((Finset.finite_toSet _).image basis)
    have hfin_range : Module.Finite ℝ (LinearMap.range (R N : W1p volume Ω 2 →ₗ[ℝ] H)) :=
      Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin_range)
  have hnorm_le (N : ℕ) (hνN : 0 < ν N) :
      ‖W1p.value (mu := volume) (Omega := Ω) (p := 2) - R N‖ ≤ (Real.sqrt (ν N))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let sN : W1p volume Ω 2 := ∑ k ∈ Finset.range N, ⟪basis k, W1p.value v⟫_ℝ • eigvec k
    have hval_sN : W1p.value sN = ∑ k ∈ Finset.range N, ⟪basis k, W1p.value v⟫_ℝ • basis k := by
      simp only [sN, map_sum, map_smul, hval]
    have hval_diff : (W1p.value (mu := volume) (Omega := Ω) (p := 2) - R N) v =
        W1p.value (v - sN) := by
      simp only [sub_apply, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [map_sub, hval_sN]
    have hortho (i : ℕ) (hi : i < N) : ⟪basis i, W1p.value (v - sN)⟫_ℝ = 0 := by
      rw [← hval_diff]
      simp only [sub_apply, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_sub_right, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i
        (fun k _ hki ↦ by rw [basis.orthonormal.2 (Ne.symm hki), mul_zero])
        (fun h ↦ (h (Finset.mem_range.mpr hi)).elim),
        real_inner_self_eq_norm_sq, basis.orthonormal.1 i, one_pow, mul_one, sub_self]
    have hlow := mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig N (v - sN) hortho
    have hgrad_le : ‖W1p.gradient (v - sN)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖W1p.gradient (v - sN)‖ ^ 2 =
          ‖W1p.gradient v‖ ^ 2 - ∑ k ∈ Finset.range N, ν k * ⟪basis k, W1p.value v⟫_ℝ ^ 2 := by
        have hexp := bilinForm_sub_sum_smul (neumannDirichletBilin Ω)
          (neumannDirichletBilin_symm Ω).eq
          (e := eigvec) (μ := ν) (c := fun k ↦ ⟪basis k, W1p.value v⟫_ℝ) v N
          (fun i j ↦ by
            rw [heig i (eigvec j), neumannL2Bilin_apply, hval i, hval j,
              orthonormal_inner_eq_ite basis.orthonormal i j]; split_ifs <;> ring)
          (fun k ↦ by rw [heig k v, neumannL2Bilin_apply, hval k])
        simpa only [neumannDirichletBilin_self, sN] using hexp
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ν k * ⟪basis k, W1p.value v⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_nn k) (sq_nonneg _)
      have hv_sq : ‖W1p.gradient v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith [sq_nonneg ‖W1p.value v‖]
      linarith
    have hsq : ‖W1p.value (v - sN)‖ ^ 2 ≤ ((Real.sqrt (ν N))⁻¹ * ‖v‖) ^ 2 :=
      ((le_div_iff₀' hνN).mpr (hlow.trans hgrad_le)).trans_eq
        (by rw [mul_pow, inv_pow, Real.sq_sqrt hνN.le, div_eq_inv_mul])
    rw [hval_diff]; exact le_of_sq_le_sq hsq (by positivity)
  have htend_R : Tendsto R atTop (𝓝 (W1p.value (mu := volume) (Omega := Ω) (p := 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htend))
    filter_upwards [tendsto_atTop.mp htend 1] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev]; exact hnorm_le N (by linarith)
  exact isCompactOperator_of_tendsto htend_R (.of_forall hR_compact)

/-- **Power-law upper-bound equivalence for `dirichletCountingLe`** (`c > 0`, `α > 0`). -/
theorem dirichletCountingLe_power_upper_bound_iff {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    (∀ lam : ℝ, 0 ≤ lam → (dirichletCountingLe Ω lam : ℝ) ≤ c * lam ^ α) ↔
      (∀ n : ℕ, 1 ≤ n → ((n : ℝ) / c) ^ (1 / α) ≤ dirichletVariationalEigenvalue Ω n) := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · intro hbd n hn
    have hlam_nn := dirichletVariationalEigenvalue_nonneg Ω n
    have hfin := finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hb hne
      (dirichletVariationalEigenvalue Ω n)
    have hn_le := (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne hfin hn).mp
      le_rfl
    have hcast := (Nat.cast_le.mpr hn_le).trans (hbd _ hlam_nn)
    have hdiv : (n : ℝ) / c ≤ (dirichletVariationalEigenvalue Ω n) ^ α :=
      (div_le_iff₀ hc).mpr (by linarith)
    calc ((n : ℝ) / c) ^ (1 / α)
        ≤ ((dirichletVariationalEigenvalue Ω n) ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hc.le) hdiv (by positivity)
      _ = dirichletVariationalEigenvalue Ω n := by
          rw [← Real.rpow_mul hlam_nn, mul_one_div_cancel hα.ne', Real.rpow_one]
  · intro heig lam hlam
    by_cases hN0 : dirichletCountingLe Ω lam = 0
    · rw [hN0, Nat.cast_zero]; exact mul_nonneg hc.le (Real.rpow_nonneg hlam α)
    set N : ℕ := dirichletCountingLe Ω lam
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hfin := finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hb hne lam
    have hle_lam : dirichletVariationalEigenvalue Ω N ≤ lam :=
      (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne hfin hN1).mpr le_rfl
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg N) hc.le) _)
      ((heig N hN1).trans hle_lam) hα.le
    rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg N) hc.le), one_div_mul_cancel hα.ne',
      Real.rpow_one, div_le_iff₀ hc, mul_comm] at hpow
    exact hpow

/-- **Power-law lower-bound equivalence for `neumannCountingLe`** (`c > 0`, `α > 0`). -/
theorem neumannCountingLe_power_lower_bound_iff {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    (∀ lam : ℝ, 0 ≤ lam → c * lam ^ α ≤ (neumannCountingLe Ω lam : ℝ)) ↔
      (∀ n : ℕ, 1 ≤ n → neumannEigenvalue Ω n ≤ ((n : ℝ) / c) ^ (1 / α)) := by
  refine ⟨fun hbd n _ ↦ neumannEigenvalue_le_of_countingLe_lower_bound hd hne hK hc hα hbd n,
    fun heig lam hlam ↦ ?_⟩
  set l : ℕ := Nat.floor (c * lam ^ α)
  have hlt : c * lam ^ α < (l : ℝ) + 1 := Nat.lt_floor_add_one (c * lam ^ α)
  have hμ_le : neumannEigenvalue Ω l ≤ lam := by
    by_cases hl0 : l = 0
    · rw [hl0, neumannEigenvalue_zero_eq_zero hne hfin]; exact hlam
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hfl : (l : ℝ) ≤ c * lam ^ α :=
        Nat.floor_le (mul_nonneg hc.le (Real.rpow_nonneg hlam α))
      have hdiv : (l : ℝ) / c ≤ lam ^ α := (div_le_iff₀ hc).mpr (by linarith)
      refine (heig l hl1).trans ?_
      calc ((l : ℝ) / c) ^ (1 / α)
          ≤ (lam ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg l) hc.le) hdiv (by positivity)
        _ = lam := by rw [← Real.rpow_mul hlam, mul_one_div_cancel hα.ne', Real.rpow_one]
  have hcast : ((l + 1 : ℕ) : ℝ) ≤ (neumannCountingLe Ω lam : ℝ) :=
    Nat.cast_le.mpr ((neumannEigenvalue_le_iff hd hne hK l lam).mp hμ_le)
  push_cast at hcast; linarith

end CompactnessAndPowerLaw

/-! ### Section 3: Isometry (`mapOpen`) and Dilation (`scaleOpen`) Invariance -/

section IsometryAndScaling

private theorem abstractMaxMin_eq_of_linearEquiv_smul {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {R₁ : V₁ → ℝ} {R₂ : V₂ → ℝ} (T : V₁ ≃ₗ[ℝ] V₂) {c : ℝ} (hc : 0 < c)
    (hR : ∀ u : V₁, R₁ u = c * R₂ (T u)) (n : ℕ) :
    sSup {m : ℝ | ∃ (F : V₁ →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set V₁).Nontrivial ∧
      sInf {r : ℝ | ∃ u ∈ LinearMap.ker F, u ≠ 0 ∧ R₁ u = r} = m} =
    c * sSup {m : ℝ | ∃ (G : V₂ →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker G : Set V₂).Nontrivial ∧
      sInf {r : ℝ | ∃ v ∈ LinearMap.ker G, v ≠ 0 ∧ R₂ v = r} = m} := by
  have hsub (E : Submodule ℝ V₁) :
      sInf {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R₁ u = r} =
        c * sInf {r : ℝ | ∃ v ∈ E.map T.toLinearMap, v ≠ 0 ∧ R₂ v = r} := by
    have hset : {r : ℝ | ∃ u ∈ E, u ≠ 0 ∧ R₁ u = r} =
        c • {r : ℝ | ∃ v ∈ E.map T.toLinearMap, v ≠ 0 ∧ R₂ v = r} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, Submodule.mem_map]
      exact ⟨by rintro ⟨u, huE, hu0, rfl⟩; exact ⟨R₂ (T u), ⟨T u, ⟨u, huE, rfl⟩,
          fun h ↦ hu0 (T.injective (h.trans (map_zero T).symm)), rfl⟩, (hR u).symm⟩,
        by rintro ⟨_, ⟨v, ⟨u, huE, rfl⟩, hv0, rfl⟩, rfl⟩
           exact ⟨u, huE, fun h ↦ hv0 (h ▸ map_zero T.toLinearMap), hR u⟩⟩
    rw [hset, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  have hsup :
      {m : ℝ | ∃ (F : V₁ →ₗ[ℝ] (Fin (n - 1) → ℝ)), (LinearMap.ker F : Set V₁).Nontrivial ∧
        sInf {r : ℝ | ∃ u ∈ LinearMap.ker F, u ≠ 0 ∧ R₁ u = r} = m} =
      c • {m : ℝ | ∃ (G : V₂ →ₗ[ℝ] (Fin (n - 1) → ℝ)), (LinearMap.ker G : Set V₂).Nontrivial ∧
        sInf {r : ℝ | ∃ v ∈ LinearMap.ker G, v ≠ 0 ∧ R₂ v = r} = m} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, hnt, rfl⟩
      let G : V₂ →ₗ[ℝ] (Fin (n - 1) → ℝ) := F.comp T.symm.toLinearMap
      have hmap : (LinearMap.ker F).map T.toLinearMap = LinearMap.ker G := by
        ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, G, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        exact ⟨by rintro ⟨u, hu, rfl⟩; rw [T.symm_apply_apply]; exact hu,
          fun hv ↦ ⟨T.symm v, hv, T.apply_symm_apply v⟩⟩
      obtain ⟨u, huF, hu0⟩ := hnt.exists_ne 0
      exact ⟨_, ⟨G, ⟨T u, hmap ▸ Submodule.mem_map_of_mem huF, 0, (LinearMap.ker G).zero_mem,
        fun h ↦ hu0 (T.injective (h.trans (map_zero T).symm))⟩, rfl⟩,
        by rw [hsub (LinearMap.ker F), hmap]⟩
    · rintro ⟨_, ⟨G, hntG, rfl⟩, rfl⟩
      let F : V₁ →ₗ[ℝ] (Fin (n - 1) → ℝ) := G.comp T.toLinearMap
      have hmap : (LinearMap.ker F).map T.toLinearMap = LinearMap.ker G := by
        ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, F, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu,
          fun hv ↦ ⟨T.symm v, by rw [T.apply_symm_apply]; exact hv, T.apply_symm_apply v⟩⟩
      obtain ⟨v, hvG, hv0⟩ := hntG.exists_ne 0
      have hvF : T.symm v ∈ LinearMap.ker F := by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            T.apply_symm_apply]
        exact LinearMap.mem_ker.mp hvG
      exact ⟨F, ⟨T.symm v, hvF, 0, (LinearMap.ker F).zero_mem,
        fun h ↦ hv0 (T.symm.injective (h.trans (map_zero T.symm).symm))⟩,
        by rw [hsub (LinearMap.ker F), hmap]⟩
  rw [hsup, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

variable {d : ℕ}

private theorem dirichletVariationalEigenvalue_eq_of_linearEquiv_smul {Ω₁ Ω₂ : Opens (Eucl d)}
    (T : W1p0 volume Ω₁ 2 ≃ₗ[ℝ] W1p0 volume Ω₂ 2) {c : ℝ} (hc : 0 < c)
    (hR : ∀ u : W1p0 volume Ω₁ 2,
      dirichletRayleighQuotient u = c * dirichletRayleighQuotient (T u)) (n : ℕ) :
    dirichletVariationalEigenvalue Ω₁ n = c * dirichletVariationalEigenvalue Ω₂ n := by
  simp only [dirichletVariationalEigenvalue_def, subspaceRayleighInf_def]
  exact abstractMaxMin_eq_of_linearEquiv_smul T hc hR n

private def mapOpenPullW1p0 (e : Eucl d ≃ᵃⁱ[ℝ] Eucl d) (Ω : Opens (Eucl d)) :
    W1p0 volume (mapOpen e Ω) 2 →ₗ[ℝ] W1p0 volume Ω 2 where
  toFun u := ⟨W1p.compAffineIsometryEquivL e (e.injective.preimage_image _).symm u.val,
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e (e.injective.preimage_image _).symm u.property⟩
  map_add' u₁ u₂ := Subtype.ext (map_add _ u₁.val u₂.val)
  map_smul' c u := Subtype.ext (map_smul _ c u.val)

private def mapOpenPushW1p0 (e : Eucl d ≃ᵃⁱ[ℝ] Eucl d) (Ω : Opens (Eucl d)) :
    W1p0 volume Ω 2 →ₗ[ℝ] W1p0 volume (mapOpen e Ω) 2 where
  toFun v := ⟨W1p.compAffineIsometryEquivL e.symm (e.toEquiv.image_eq_preimage_symm _) v.val,
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.symm
        (e.toEquiv.image_eq_preimage_symm _) v.property⟩
  map_add' v₁ v₂ := Subtype.ext (map_add _ v₁.val v₂.val)
  map_smul' c v := Subtype.ext (map_smul _ c v.val)

private def mapOpenW1p0Equiv (e : Eucl d ≃ᵃⁱ[ℝ] Eucl d) (Ω : Opens (Eucl d)) :
    W1p0 volume (mapOpen e Ω) 2 ≃ₗ[ℝ] W1p0 volume Ω 2 :=
  LinearEquiv.ofLinearMap (mapOpenPullW1p0 e Ω) (mapOpenPushW1p0 e Ω)
    (LinearMap.ext fun v ↦ Subtype.ext (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      e.symm (e.toEquiv.image_eq_preimage_symm _) (e.injective.preimage_image _).symm v.val))
    (LinearMap.ext fun u ↦ Subtype.ext (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      e (e.injective.preimage_image _).symm (e.toEquiv.image_eq_preimage_symm _) u.val))

private theorem coe_mapOpenW1p0Equiv (e : Eucl d ≃ᵃⁱ[ℝ] Eucl d) (Ω : Opens (Eucl d))
    (u : W1p0 volume (mapOpen e Ω) 2) :
    ((mapOpenW1p0Equiv e Ω u : W1p0 volume Ω 2) : W1p volume Ω 2) =
      W1p.compAffineIsometryEquivL e (e.injective.preimage_image _).symm u.val := rfl

private theorem w1p_mapOpen_norms_eq (e : Eucl d ≃ᵃⁱ[ℝ] Eucl d) {Ω Ω' : Opens (Eucl d)}
    (hpre : (Ω : Set (Eucl d)) = e ⁻¹' (Ω' : Set (Eucl d))) (u : W1p volume Ω' 2) :
    ‖W1p.gradient (W1p.compAffineIsometryEquivL e hpre u)‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 ∧
      ‖W1p.value (W1p.compAffineIsometryEquivL e hpre u)‖ ^ 2 = ‖W1p.value u‖ ^ 2 := by
  have hgrad := W1p.gradient_compAffineIsometryEquivL_ae (p := 2) e hpre u
  have hval := W1p.value_compAffineIsometryEquivL_ae (p := 2) e hpre u
  have hint (f : Eucl d → ℝ) : ∫ x in (Ω : Set (Eucl d)), f (e x) =
      ∫ y in (Ω' : Set (Eucl d)), f y := by
    rw [hpre, e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding f _]
  refine ⟨?_, ?_⟩
  · rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← hint (fun y ↦ ‖W1p.gradient u y‖ ^ 2)]
    exact integral_congr_ae (hgrad.mono fun x hx ↦ by
      dsimp only; rw [hx, e.linearIsometryEquiv.symm.norm_map])
  · rw [← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_value_sq_eq_norm_value_sq,
      ← hint (fun y ↦ (W1p.value u y) ^ 2)]
    exact integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])

private theorem div_eq_of_eq {g₁ g₂ v₁ v₂ : ℝ} (hg : g₂ = g₁) (hv : v₂ = v₁) :
    g₁ / v₁ = g₂ / v₂ := by rw [hg, hv]

private theorem div_eq_inv_sq_mul_of_scale {a c g₁ g₂ v₁ v₂ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hg : c * g₂ = a ^ 2 * g₁) (hv : c * v₂ = v₁) :
    g₁ / v₁ = (a ^ 2)⁻¹ * (g₂ / v₂) := by
  have hg' : g₁ = (a ^ 2)⁻¹ * (c * g₂) := by rw [hg, inv_mul_cancel_left₀ (sq_pos_of_pos ha).ne']
  rw [hg', ← hv, mul_div_assoc, mul_div_mul_left _ _ hc.ne']

private theorem dirichletRayleighQuotient_eq_of_norms {Ω₁ Ω₂ : Opens (Eucl d)}
    {u : W1p0 volume Ω₁ 2} {v : W1p0 volume Ω₂ 2}
    (hg : ‖W1p.gradient (v : W1p volume Ω₂ 2)‖ ^ 2 = ‖W1p.gradient (u : W1p volume Ω₁ 2)‖ ^ 2)
    (hv : ‖W1p.value (v : W1p volume Ω₂ 2)‖ ^ 2 = ‖W1p.value (u : W1p volume Ω₁ 2)‖ ^ 2) :
    dirichletRayleighQuotient u = dirichletRayleighQuotient v :=
  (dirichletRayleighQuotient_def u).trans ((congrArg₂ (· / ·) (dirichletEnergy_def u)
    (dirichletL2NormSq_def u)).trans ((div_eq_of_eq hg hv).trans ((congrArg₂ (· / ·)
      (dirichletEnergy_def v).symm (dirichletL2NormSq_def v).symm).trans
      (dirichletRayleighQuotient_def v).symm)))

private theorem dirichletRayleighQuotient_eq_inv_sq_mul_of_norms {Ω₁ Ω₂ : Opens (Eucl d)}
    {a : ℝ} (ha : 0 < a) {u : W1p0 volume Ω₁ 2} {v : W1p0 volume Ω₂ 2}
    (hg : a ^ d * ‖W1p.gradient (v : W1p volume Ω₂ 2)‖ ^ 2 =
      a ^ 2 * ‖W1p.gradient (u : W1p volume Ω₁ 2)‖ ^ 2)
    (hv : a ^ d * ‖W1p.value (v : W1p volume Ω₂ 2)‖ ^ 2 =
      ‖W1p.value (u : W1p volume Ω₁ 2)‖ ^ 2) :
    dirichletRayleighQuotient u = (a ^ 2)⁻¹ * dirichletRayleighQuotient v :=
  (dirichletRayleighQuotient_def u).trans ((congrArg₂ (· / ·) (dirichletEnergy_def u)
    (dirichletL2NormSq_def u)).trans ((div_eq_inv_sq_mul_of_scale ha (pow_pos ha d) hg hv).trans
    (congrArg ((a ^ 2)⁻¹ * ·) ((congrArg₂ (· / ·) (dirichletEnergy_def v).symm
      (dirichletL2NormSq_def v).symm).trans (dirichletRayleighQuotient_def v).symm))))

/-- Rigid isometry invariance of variational max-min Dirichlet eigenvalues. -/
@[simp, grind =]
theorem dirichletVariationalEigenvalue_mapOpen
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue (mapOpen e Ω) n = dirichletVariationalEigenvalue Ω n := by
  refine (dirichletVariationalEigenvalue_eq_of_linearEquiv_smul (mapOpenW1p0Equiv e Ω) one_pos
    (fun u ↦ ?_) n).trans (one_mul _)
  obtain ⟨hg, hv⟩ := w1p_mapOpen_norms_eq e (e.injective.preimage_image _).symm u.val
  rw [one_mul]
  exact dirichletRayleighQuotient_eq_of_norms
    ((congrArg (fun z ↦ ‖W1p.gradient z‖ ^ 2) (coe_mapOpenW1p0Equiv e Ω u)).trans hg)
    ((congrArg (fun z ↦ ‖W1p.value z‖ ^ 2) (coe_mapOpenW1p0Equiv e Ω u)).trans hv)

/-- Rigid isometry invariance of the strict Dirichlet counting function. -/
@[simp, grind =]
theorem dirichletCounting_mapOpen
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCounting (mapOpen e Ω) lam = dirichletCounting Ω lam := by
  simp only [dirichletCounting_def, dirichletVariationalEigenvalue_mapOpen]

/-- Rigid isometry invariance of the non-strict Dirichlet counting function. -/
@[simp, grind =]
theorem dirichletCountingLe_mapOpen
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCountingLe (mapOpen e Ω) lam = dirichletCountingLe Ω lam := by
  simp only [dirichletCountingLe_def, dirichletVariationalEigenvalue_mapOpen]

/-- Rigid isometry invariance of the non-strict Neumann counting function. -/
@[simp, grind =]
theorem neumannCountingLe_mapOpen
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    neumannCountingLe (mapOpen e Ω) lam = neumannCountingLe Ω lam := by
  simp only [neumannCountingLe_def, neumannEigenvalue_mapOpen]

private def smulCLMDir (a : ℝ) : Eucl d →L[ℝ] Eucl d := a • ContinuousLinearMap.id ℝ (Eucl d)

private theorem fderiv_smul_eq_dir (a : ℝ) (x : Eucl d) :
    fderiv ℝ (fun y : Eucl d ↦ a • y) x = smulCLMDir a := (smulCLMDir a).hasFDerivAt.fderiv

private theorem norm_fderiv_smul_le_dir {a : ℝ} (ha : 0 < a) (x : Eucl d) :
    ‖fderiv ℝ (fun y : Eucl d ↦ a • y) x‖ ≤ a := by
  rw [fderiv_smul_eq_dir, smulCLMDir, norm_smul, Real.norm_of_nonneg ha.le]
  exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le

private theorem abs_det_fderiv_smul_dir {a : ℝ} (ha : 0 < a) (x : Eucl d) :
    a ^ d ≤ |(fderiv ℝ (fun y : Eucl d ↦ a • y) x).det| := by
  rw [fderiv_smul_eq_dir, smulCLMDir, ContinuousLinearMap.det]
  have hcoe : ((a • ContinuousLinearMap.id ℝ (Eucl d) : Eucl d →L[ℝ] Eucl d) :
      Eucl d →ₗ[ℝ] Eucl d) = a • LinearMap.id := rfl
  rw [hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (pow_pos ha d)]

private def scalePullLDir (a : ℝ) (ha : 0 < a) (Ω : Opens (Eucl d)) :
    W1p volume (scaleOpen a ha Ω) 2 →L[ℝ] W1p volume Ω 2 :=
  W1p.compL (U := Ω) (V := scaleOpen a ha Ω) (fun x : Eucl d ↦ a • x) ENNReal.ofNat_ne_top
    (smulCLMDir a).differentiable.differentiableOn ((smul_right_injective _ ha.ne').injOn)
    (fun _ hx ↦ ⟨_, hx, rfl⟩) (fun x _ ↦ norm_fderiv_smul_le_dir ha x)
    (pow_pos ha d) (fun x _ ↦ abs_det_fderiv_smul_dir ha x)

private def scalePushLDir (a : ℝ) (ha : 0 < a) (Ω : Opens (Eucl d)) :
    W1p volume Ω 2 →L[ℝ] W1p volume (scaleOpen a ha Ω) 2 :=
  W1p.compL (U := scaleOpen a ha Ω) (V := Ω) (fun y : Eucl d ↦ a⁻¹ • y) ENNReal.ofNat_ne_top
    (smulCLMDir a⁻¹).differentiable.differentiableOn
    ((smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
    (by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
    (fun y _ ↦ norm_fderiv_smul_le_dir (inv_pos.mpr ha) y)
    (pow_pos (inv_pos.mpr ha) d) (fun y _ ↦ abs_det_fderiv_smul_dir (inv_pos.mpr ha) y)

private def scalePullW1p0 (a : ℝ) (ha : 0 < a) (Ω : Opens (Eucl d)) :
    W1p0 volume (scaleOpen a ha Ω) 2 →ₗ[ℝ] W1p0 volume Ω 2 where
  toFun u := ⟨scalePullLDir a ha Ω u.val,
    W1p.compL_mem_w1p0Submodule_of_leftInvOn (Ψ := fun y ↦ a⁻¹ • y) (U := Ω) (V := scaleOpen a ha Ω)
      (Φ := fun x ↦ a • x) (hp := ENNReal.ofNat_ne_top)
      (hΦ := (smulCLMDir a).differentiable.differentiableOn)
      (hinj := (smul_right_injective _ ha.ne').injOn) (hmaps := fun _ hx ↦ ⟨_, hx, rfl⟩)
      (hL := fun x _ ↦ norm_fderiv_smul_le_dir ha x) (hc := pow_pos ha d)
      (hdet := fun x _ ↦ abs_det_fderiv_smul_dir ha x) (smulCLMDir a⁻¹).continuous.continuousOn
      (by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (fun x _ ↦ inv_smul_smul₀ ha.ne' x) u.property⟩
  map_add' u₁ u₂ := Subtype.ext (map_add _ u₁.val u₂.val)
  map_smul' c u := Subtype.ext (map_smul _ c u.val)

private def scalePushW1p0 (a : ℝ) (ha : 0 < a) (Ω : Opens (Eucl d)) :
    W1p0 volume Ω 2 →ₗ[ℝ] W1p0 volume (scaleOpen a ha Ω) 2 where
  toFun v := ⟨scalePushLDir a ha Ω v.val,
    W1p.compL_mem_w1p0Submodule_of_leftInvOn (Ψ := fun x ↦ a • x) (U := scaleOpen a ha Ω) (V := Ω)
      (Φ := fun y ↦ a⁻¹ • y) (hp := ENNReal.ofNat_ne_top)
      (hΦ := (smulCLMDir a⁻¹).differentiable.differentiableOn)
      (hinj := (smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
      (hmaps := by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (hL := fun y _ ↦ norm_fderiv_smul_le_dir (inv_pos.mpr ha) y)
      (hc := pow_pos (inv_pos.mpr ha) d)
      (hdet := fun y _ ↦ abs_det_fderiv_smul_dir (inv_pos.mpr ha) y)
      (smulCLMDir a).continuous.continuousOn (fun _ hx ↦ ⟨_, hx, rfl⟩)
      (fun y _ ↦ smul_inv_smul₀ ha.ne' y) v.property⟩
  map_add' v₁ v₂ := Subtype.ext (map_add _ v₁.val v₂.val)
  map_smul' c v := Subtype.ext (map_smul _ c v.val)

private def scaleOpenW1p0Equiv (a : ℝ) (ha : 0 < a) (Ω : Opens (Eucl d)) :
    W1p0 volume (scaleOpen a ha Ω) 2 ≃ₗ[ℝ] W1p0 volume Ω 2 :=
  LinearEquiv.ofLinearMap (scalePullW1p0 a ha Ω) (scalePushW1p0 a ha Ω)
    (LinearMap.ext fun v ↦ Subtype.ext (W1p.compL_compL_of_leftInvOn (U := Ω)
      (V := scaleOpen a ha Ω) (Φ := fun x ↦ a • x) (Ψ := fun y ↦ a⁻¹ • y)
      (hp := ENNReal.ofNat_ne_top) (hΦ := (smulCLMDir a).differentiable.differentiableOn)
      (hinj := (smul_right_injective _ ha.ne').injOn) (hmaps := fun _ hx ↦ ⟨_, hx, rfl⟩)
      (hL := fun x _ ↦ norm_fderiv_smul_le_dir ha x) (hc := pow_pos ha d)
      (hdet := fun x _ ↦ abs_det_fderiv_smul_dir ha x)
      (hΨ := (smulCLMDir a⁻¹).differentiable.differentiableOn)
      (hΨinj := (smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
      (hΨmaps := by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (hΨL := fun y _ ↦ norm_fderiv_smul_le_dir (inv_pos.mpr ha) y)
      (hc' := pow_pos (inv_pos.mpr ha) d)
      (hΨdet := fun y _ ↦ abs_det_fderiv_smul_dir (inv_pos.mpr ha) y)
      (fun x _ ↦ inv_smul_smul₀ ha.ne' x) v.val))
    (LinearMap.ext fun u ↦ Subtype.ext (W1p.compL_compL_of_leftInvOn (U := scaleOpen a ha Ω)
      (V := Ω) (Φ := fun y ↦ a⁻¹ • y) (Ψ := fun x ↦ a • x) (hp := ENNReal.ofNat_ne_top)
      (hΦ := (smulCLMDir a⁻¹).differentiable.differentiableOn)
      (hinj := (smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
      (hmaps := by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (hL := fun y _ ↦ norm_fderiv_smul_le_dir (inv_pos.mpr ha) y)
      (hc := pow_pos (inv_pos.mpr ha) d)
      (hdet := fun y _ ↦ abs_det_fderiv_smul_dir (inv_pos.mpr ha) y)
      (hΨ := (smulCLMDir a).differentiable.differentiableOn)
      (hΨinj := (smul_right_injective _ ha.ne').injOn) (hΨmaps := fun _ hx ↦ ⟨_, hx, rfl⟩)
      (hΨL := fun x _ ↦ norm_fderiv_smul_le_dir ha x) (hc' := pow_pos ha d)
      (hΨdet := fun x _ ↦ abs_det_fderiv_smul_dir ha x)
      (fun y _ ↦ smul_inv_smul₀ ha.ne' y) u.val))

private theorem coe_scaleOpenW1p0Equiv (a : ℝ) (ha : 0 < a) (Ω : Opens (Eucl d))
    (u : W1p0 volume (scaleOpen a ha Ω) 2) :
    ((scaleOpenW1p0Equiv a ha Ω u : W1p0 volume Ω 2) : W1p volume Ω 2) =
      scalePullLDir a ha Ω u.val := rfl

private theorem w1p_scaleOpen_norms_eq (a : ℝ) (ha : 0 < a) (Ω : Opens (Eucl d))
    (u : W1p volume (scaleOpen a ha Ω) 2) :
    a ^ d * ‖W1p.gradient (scalePullLDir a ha Ω u)‖ ^ 2 = a ^ 2 * ‖W1p.gradient u‖ ^ 2 ∧
      a ^ d * ‖W1p.value (scalePullLDir a ha Ω u)‖ ^ 2 = ‖W1p.value u‖ ^ 2 := by
  have hscale_int (f : Eucl d → ℝ) :
      a ^ d * ∫ x in (Ω : Set (Eucl d)), f (a • x) =
        ∫ y in (scaleOpen a ha Ω : Set (Eucl d)), f y := by
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun y ↦ (scaleOpen a ha Ω : Set (Eucl d)).indicator f y) a (hR := ha.le)
    rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsmul
    have hpre : (fun x ↦ (scaleOpen a ha Ω : Set _).indicator f (a • x)) =
        (Ω : Set _).indicator (fun x ↦ f (a • x)) := by
      funext x; by_cases hx : x ∈ (Ω : Set _)
      · have hax : a • x ∈ (scaleOpen a ha Ω : Set _) := ⟨x, hx, rfl⟩
        rw [Set.indicator_of_mem hax, Set.indicator_of_mem hx]
      · have hax : a • x ∉ (scaleOpen a ha Ω : Set _) := by
          rintro ⟨z, hz, hzx⟩; exact hx ((smul_right_injective _ ha.ne' hzx) ▸ hz)
        rw [Set.indicator_of_notMem hax, Set.indicator_of_notMem hx]
    rw [hpre, integral_indicator Ω.isOpen.measurableSet,
      integral_indicator (scaleOpen a ha Ω).isOpen.measurableSet] at hsmul
    have hpow : a ^ d ≠ 0 := (pow_pos ha d).ne'
    calc a ^ d * ∫ x in (Ω : Set _), f (a • x)
        = a ^ d * ((a ^ d)⁻¹ * ∫ y in (scaleOpen a ha Ω : Set _), f y) := by rw [hsmul]
      _ = ∫ y in (scaleOpen a ha Ω : Set _), f y := by field_simp [hpow]
  have hgrad_ae : W1p.gradient (scalePullLDir a ha Ω u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ a • W1p.gradient u (a • x) := by
    have h := W1p.gradient_compL_ae (U := Ω) (V := scaleOpen a ha Ω) (fun x : Eucl d ↦ a • x)
      ENNReal.ofNat_ne_top (smulCLMDir a).differentiable.differentiableOn
      ((smul_right_injective _ ha.ne').injOn) (fun _ hx ↦ ⟨_, hx, rfl⟩)
      (fun x _ ↦ norm_fderiv_smul_le_dir ha x) (pow_pos ha d)
      (fun x _ ↦ abs_det_fderiv_smul_dir ha x) u
    filter_upwards [h] with x hx
    rw [scalePullLDir, hx, fderiv_smul_eq_dir, smulCLMDir, map_smul,
      ContinuousLinearMap.adjoint_id, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
  have hval_ae : W1p.value (scalePullLDir a ha Ω u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.value u (a • x) :=
    W1p.value_compL_ae (U := Ω) (V := scaleOpen a ha Ω) _ _ _ _ _ _ _ _ u
  refine ⟨?_, ?_⟩
  · rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have heq : ∫ x in (Ω : Set _), ‖W1p.gradient (scalePullLDir a ha Ω u) x‖ ^ 2 =
        a ^ 2 * ∫ x in (Ω : Set _), ‖W1p.gradient u (a • x)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hgrad_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, norm_smul, Real.norm_of_nonneg ha.le, mul_pow])
    rw [heq, mul_left_comm, hscale_int (fun y ↦ ‖W1p.gradient u y‖ ^ 2)]
  · rw [← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_value_sq_eq_norm_value_sq]
    have heq : ∫ x in (Ω : Set _), (W1p.value (scalePullLDir a ha Ω u) x) ^ 2 =
        ∫ x in (Ω : Set _), (W1p.value u (a • x)) ^ 2 :=
      integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq, hscale_int (fun y ↦ (W1p.value u y) ^ 2)]

/-- Scaling law for variational max-min Dirichlet eigenvalues: `λ_n(a Ω) = λ_n(Ω) / a²`. -/
theorem dirichletVariationalEigenvalue_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    dirichletVariationalEigenvalue (scaleOpen a ha Ω) n =
      dirichletVariationalEigenvalue Ω n / a ^ 2 := by
  rw [div_eq_inv_mul]
  refine dirichletVariationalEigenvalue_eq_of_linearEquiv_smul (scaleOpenW1p0Equiv a ha Ω)
    (inv_pos.mpr (sq_pos_of_pos ha)) (fun u ↦ ?_) n
  obtain ⟨hg, hv⟩ := w1p_scaleOpen_norms_eq a ha Ω u.val
  exact dirichletRayleighQuotient_eq_inv_sq_mul_of_norms ha
    ((congrArg (fun z ↦ a ^ d * ‖W1p.gradient z‖ ^ 2) (coe_scaleOpenW1p0Equiv a ha Ω u)).trans hg)
    ((congrArg (fun z ↦ a ^ d * ‖W1p.value z‖ ^ 2) (coe_scaleOpenW1p0Equiv a ha Ω u)).trans hv)

/-- Scaling law for the strict Dirichlet counting function: `N^D_{a Ω}(λ) = N^D_Ω(a² λ)`. -/
theorem dirichletCounting_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCounting (scaleOpen a ha Ω) lam = dirichletCounting Ω (a ^ 2 * lam) := by
  rw [dirichletCounting_def, dirichletCounting_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, dirichletVariationalEigenvalue_scaleOpen,
    div_lt_iff₀ (sq_pos_of_pos ha), mul_comm]

/-- Scaling law for the non-strict Dirichlet counting function:
`N^{D,≤}_{a Ω}(λ) = N^{D,≤}_Ω(a² λ)`. -/
theorem dirichletCountingLe_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletCountingLe (scaleOpen a ha Ω) lam = dirichletCountingLe Ω (a ^ 2 * lam) := by
  rw [dirichletCountingLe_def, dirichletCountingLe_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, dirichletVariationalEigenvalue_scaleOpen,
    div_le_iff₀ (sq_pos_of_pos ha), mul_comm]

/-- Scaling law for the non-strict Neumann counting function:
`N^{N,≤}_{a Ω}(λ) = N^{N,≤}_Ω(a² λ)`. -/
theorem neumannCountingLe_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    neumannCountingLe (scaleOpen a ha Ω) lam = neumannCountingLe Ω (a ^ 2 * lam) := by
  rw [neumannCountingLe_def, neumannCountingLe_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, neumannEigenvalue_scaleOpen,
    div_le_iff₀ (sq_pos_of_pos ha), mul_comm]

end IsometryAndScaling

/-! ### Section 4: Unit-Interval Counting Witnesses -/

section CountingWitnesses

/-- Non-degenerate witness on `(0, 1) ⊆ ℝ¹`: `1 ≤ N^{D,≤}_{(0,1)}(π²)`. -/
theorem one_le_dirichletCountingLe_intervalDomain_zero_one :
    1 ≤ dirichletCountingLe (intervalDomain 0 1) (Real.pi ^ 2) := by
  have hne := nonempty_intervalDomain_iff.mpr (zero_lt_one : (0 : ℝ) < 1)
  have hfin := finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded
    isBounded_intervalDomain hne (Real.pi ^ 2)
  rw [← dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne hfin le_rfl,
    dirichletVariationalEigenvalue_intervalDomain_zero_one]

/-- Strict-vs-nonstrict separation witness on `(0, 1) ⊆ ℝ¹`: `N^D_{(0,1)}(π²) = 0`. -/
theorem dirichletCounting_intervalDomain_zero_one :
    dirichletCounting (intervalDomain 0 1) (Real.pi ^ 2) = 0 := by
  have hne := nonempty_intervalDomain_iff.mpr (zero_lt_one : (0 : ℝ) < 1)
  rw [dirichletCounting_def]
  have hempty : {k : ℕ |
      dirichletVariationalEigenvalue (intervalDomain 0 1) (k + 1) < Real.pi ^ 2} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    calc Real.pi ^ 2
        = dirichletVariationalEigenvalue (intervalDomain 0 1) 1 :=
          dirichletVariationalEigenvalue_intervalDomain_zero_one.symm
      _ ≤ dirichletVariationalEigenvalue (intervalDomain 0 1) (k + 1) :=
          dirichletVariationalEigenvalue_mono hne (by omega)
  rw [hempty, Set.ncard_empty]

end CountingWitnesses

end PDE

end
