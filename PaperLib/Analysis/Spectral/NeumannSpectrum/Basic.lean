/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.VariationalInertia
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.MinMax
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Variational Neumann Laplacian Spectrum and Counting Function

Variational spectral theory for the Neumann Laplacian on open subsets `Ω ⊆ ℝ^n` formulated
directly on the Sobolev Hilbert space `W^{1,2}(Ω) = TauCeti.W1p volume Ω 2`, using the
Courant–Fischer min-max eigenvalues and negative inertia index from
`PaperLib.Analysis.Spectral.VariationalInertia` and the compact coercive spectral sequence from
`TauCeti.Analysis.InnerProductSpace.Variational.Spectrum`.

## Main declarations

* `TauCeti.PDE.neumannDirichletBilin`, `TauCeti.PDE.neumannL2Bilin`: the Dirichlet and `L²`
  bilinear forms on `W^{1,2}(Ω)`.
* `TauCeti.PDE.neumannEigenvalue`, `TauCeti.PDE.neumannCounting`: the `0`-indexed Courant–Fischer
  Neumann eigenvalues `μ_k(Ω)` and counting function `N^N_Ω(λ)`.
* `TauCeti.PDE.mul_norm_value_sq_le_norm_gradient_sq_of_ortho`,
  `TauCeti.PDE.neumannEigenvalue_and_counting_of_hilbertBasis`: Bessel–Parseval orthogonal
  complement lower bound and identification of variational eigenvalues and counting function from
  any `L²(Ω)`-orthonormal Neumann eigenbasis.
* `TauCeti.PDE.exists_neumann_hilbertBasis`: existence of an orthonormal `L²(Ω)` Neumann
  eigenbasis with monotone divergent eigenvalues coinciding with `neumannEigenvalue Ω` when
  `W^{1,2}(Ω) ↪ L²(Ω)` is compact.
* `TauCeti.PDE.neumannEigenvalue_nonneg`, `TauCeti.PDE.monotone_neumannEigenvalue`,
  `TauCeti.PDE.tendsto_neumannEigenvalue_atTop`, `TauCeti.PDE.neumannEigenvalue_zero_eq_zero`,
  `TauCeti.PDE.one_le_neumannCounting_of_pos`, `TauCeti.PDE.finite_setOf_neumannEigenvalue_lt`,
  `TauCeti.PDE.neumannCounting_eq_ncard`, `TauCeti.PDE.neumannCounting_mono`,
  `TauCeti.PDE.neumannCounting_ge_of_finrank`, `TauCeti.PDE.neumannEigenvalue_le_of_finrank`,
  `TauCeti.PDE.neumannEigenvalue_lt_iff`: core spectral and counting characterizations.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Variational Bilinear Forms, Eigenvalues, and Counting Function -/

section Definitions

variable {n : ℕ}

/-- The Neumann Dirichlet bilinear form `(u, v) ↦ ⟪∇u, ∇v⟫_{L²(Ω)}` on `W^{1,2}(Ω)`. -/
def neumannDirichletBilin (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    LinearMap.BilinForm ℝ (W1p volume Ω 2) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪W1p.gradient u, W1p.gradient v⟫_ℝ)
    (fun u₁ u₂ v ↦ by
      simp only [map_add, inner_add_left])
    (fun c u v ↦ by
      simp only [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      simp only [map_add, inner_add_right])
    (fun c u v ↦ by
      simp only [map_smul, real_inner_smul_right, smul_eq_mul])

/-- The `L²(Ω)` bilinear form `(u, v) ↦ ⟪u, v⟫_{L²(Ω)}` on `W^{1,2}(Ω)`. -/
def neumannL2Bilin (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    LinearMap.BilinForm ℝ (W1p volume Ω 2) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪W1p.value u, W1p.value v⟫_ℝ)
    (fun u₁ u₂ v ↦ by
      simp only [map_add, inner_add_left])
    (fun c u v ↦ by
      simp only [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      simp only [map_add, inner_add_right])
    (fun c u v ↦ by
      simp only [map_smul, real_inner_smul_right, smul_eq_mul])

/-- The `k`-th variational Neumann eigenvalue `μ_k(Ω)` (`0`-indexed, so `μ_0(Ω) = 0 ≤ μ_1(Ω) ≤ ⋯`
on domains of finite volume), defined via the Courant–Fischer min-max formula on `W^{1,2}(Ω)`. -/
def neumannEigenvalue (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ℝ :=
  LinearMap.BilinForm.courantFischer (neumannDirichletBilin Ω) (neumannL2Bilin Ω) ⊤ k

/-- The variational Neumann eigenvalue counting function `N^N_Ω(λ)`, defined as the negative inertia
index of the shifted quadratic form `u ↦ ‖∇u‖²_{L²(Ω)} - λ ‖u‖²_{L²(Ω)}` on `W^{1,2}(Ω)`. -/
def neumannCounting (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) : ℕ :=
  LinearMap.BilinForm.negInertiaIndex (neumannDirichletBilin Ω - lam • neumannL2Bilin Ω) ⊤

@[simp, grind =]
theorem neumannDirichletBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : W1p volume Ω 2) :
    neumannDirichletBilin Ω u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ :=
  rfl

@[simp, grind =]
theorem neumannL2Bilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u v : W1p volume Ω 2) :
    neumannL2Bilin Ω u v = ⟪W1p.value u, W1p.value v⟫_ℝ :=
  rfl

theorem neumannEigenvalue_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    neumannEigenvalue Ω k =
      LinearMap.BilinForm.courantFischer (neumannDirichletBilin Ω) (neumannL2Bilin Ω) ⊤ k :=
  rfl

theorem neumannCounting_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    neumannCounting Ω lam =
      LinearMap.BilinForm.negInertiaIndex (neumannDirichletBilin Ω - lam • neumannL2Bilin Ω) ⊤ :=
  rfl

/-- Diagonal evaluation of the Neumann Dirichlet bilinear form: `a_Ω(u, u) = ‖∇u‖²_{L²(Ω)}`. -/
theorem neumannDirichletBilin_self (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume Ω 2) :
    neumannDirichletBilin Ω u u = ‖W1p.gradient u‖ ^ 2 := by
  rw [neumannDirichletBilin_apply, real_inner_self_eq_norm_sq]

/-- Diagonal evaluation of the `L²(Ω)` bilinear form: `b_Ω(u, u) = ‖u‖²_{L²(Ω)}`. -/
theorem neumannL2Bilin_self (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume Ω 2) :
    neumannL2Bilin Ω u u = ‖W1p.value u‖ ^ 2 := by
  rw [neumannL2Bilin_apply, real_inner_self_eq_norm_sq]

/-- Symmetry of the Neumann Dirichlet bilinear form `a_Ω`. -/
theorem neumannDirichletBilin_symm (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (neumannDirichletBilin Ω).IsSymm :=
  ⟨fun _ _ ↦ by rw [neumannDirichletBilin_apply, neumannDirichletBilin_apply, real_inner_comm]⟩

/-- Symmetry of the `L²(Ω)` bilinear form `b_Ω`. -/
theorem neumannL2Bilin_symm (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (neumannL2Bilin Ω).IsSymm :=
  ⟨fun _ _ ↦ by rw [neumannL2Bilin_apply, neumannL2Bilin_apply, real_inner_comm]⟩

/-- Strict positive definiteness of the `L²(Ω)` bilinear form on all of `W^{1,2}(Ω)`. -/
theorem neumannL2Bilin_isPosDefOn_top (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (neumannL2Bilin Ω).IsPosDefOn ⊤ := by
  intro u _ hu
  rw [neumannL2Bilin_self]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hu (W1p.ext_value ?_))
  simpa using h0

/-- Every variational Neumann eigenvalue is nonnegative. -/
theorem neumannEigenvalue_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    0 ≤ neumannEigenvalue Ω k := by
  rw [neumannEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨W, _, _, _, rfl⟩
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine Real.sSup_nonneg ?_
  rintro q ⟨u, _, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_def, neumannDirichletBilin_self, neumannL2Bilin_self]
  positivity

/-- Subspace upper bound for Courant–Fischer Neumann eigenvalues: if `W ≤ W^{1,2}(Ω)` has
dimension `k + 1` and `‖∇u‖² ≤ C ‖u‖²` on `W`, then `μ_k(Ω) ≤ C`. -/
theorem neumannEigenvalue_le_of_finrank {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : Submodule ℝ (W1p volume Ω 2)} [Module.Finite ℝ W] {k : ℕ}
    (hdim : Module.finrank ℝ W = k + 1) {C : ℝ}
    (hW : ∀ u ∈ W, u ≠ 0 → ‖W1p.gradient u‖ ^ 2 ≤ C * ‖W1p.value u‖ ^ 2) :
    neumannEigenvalue Ω k ≤ C := by
  rw [neumannEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  have hbdd : BddBelow ((neumannDirichletBilin Ω).courantFischerSet (neumannL2Bilin Ω) ⊤ k) := by
    refine ⟨0, ?_⟩
    rintro r ⟨U, _, _, _, rfl⟩
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    refine Real.sSup_nonneg ?_
    rintro q ⟨u, _, rfl⟩
    rw [LinearMap.BilinForm.rayleighQuotient_def, neumannDirichletBilin_self, neumannL2Bilin_self]
    positivity
  have hmem : (neumannDirichletBilin Ω).subspaceRayleighSup (neumannL2Bilin Ω) W ∈
      (neumannDirichletBilin Ω).courantFischerSet (neumannL2Bilin Ω) ⊤ k :=
    ⟨W, ⟨le_top, inferInstance, hdim⟩, rfl⟩
  refine (csInf_le hbdd hmem).trans ?_
  obtain ⟨u₀, hu₀W, hu₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine csSup_le ⟨_, u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩ ?_
  rintro r ⟨u, ⟨huW, hune⟩, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_le_iff (neumannL2Bilin_isPosDefOn_top Ω u trivial hune),
    neumannDirichletBilin_self, neumannL2Bilin_self]
  exact hW u huW hune

/-- On a nonempty open set `Ω` of finite volume, the lowest Neumann eigenvalue is `μ_0(Ω) = 0`. -/
theorem neumannEigenvalue_zero_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :
    neumannEigenvalue Ω 0 = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  let c₁ : W1p volume Ω 2 := W1p.const 1
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    have hval : (W1p.value c₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        0 := by
      rw [h0, map_zero]
      exact Lp.coeFn_zero _ _ _
    have h1 := Lp.coeFn_const (2 : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (1 : ℝ)
    have h10 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 : ℝ) = 0 := by
      filter_upwards [h1, hval] with x hx1 hx0
      rw [W1p.value_const] at hx0
      exact hx1.symm.trans hx0
    have hpos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measure_pos volume hne
    rw [ae_iff] at h10
    have hmeas : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) Set.univ = 0 := by
      simpa using h10
    rw [Measure.restrict_apply_univ] at hmeas
    exact hpos.ne' hmeas
  refine le_antisymm ?_ (neumannEigenvalue_nonneg Ω 0)
  have hdim : Module.finrank ℝ (Submodule.span ℝ {c₁}) = 0 + 1 := finrank_span_singleton hc₁_ne
  refine neumannEigenvalue_le_of_finrank (W := Submodule.span ℝ {c₁}) hdim fun u hu _ ↦ ?_
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_smul, show W1p.gradient c₁ = 0 from W1p.gradient_const 1, smul_zero, norm_zero]
  simp

end Definitions

/-! ### Section 2: Discrete Spectrum, Eigenbasis, and Counting Characterization -/

section DiscreteSpectrum

variable {n : ℕ}

private theorem orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

/-- **Bessel–Parseval lower bound on orthogonal complements**: if `(basis, eigvec, μ)` is an
`L²(Ω)`-orthonormal Neumann eigenbasis with monotone eigenvalues `μ`, then any `v ∈ W^{1,2}(Ω)`
orthogonal to `basis 0, …, basis (k - 1)` satisfies `μ k * ‖v‖²_{L²} ≤ ‖∇v‖²_{L²}`. -/
theorem mul_norm_value_sq_le_norm_gradient_sq_of_ortho
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → W1p volume Ω 2}
    (hmono : Monotone μ)
    (hval : ∀ j, W1p.value (eigvec j) = basis j)
    (heig : ∀ j (v : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec j) v = μ j * neumannL2Bilin Ω (eigvec j) v)
    (k : ℕ) (v : W1p volume Ω 2)
    (hortho : ∀ i < k, ⟪basis i, W1p.value v⟫_ℝ = 0) :
    μ k * ‖W1p.value v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 := by
  have h := TauCeti.mul_norm_sq_le_re_apply_self_of_forall_inner_eq_zero
    (B := neumannDirichletBilin Ω)
    (J := (W1p.value (mu := volume) (Omega := Ω) (p := 2)).toLinearMap)
    (u := eigvec) (kappa := μ) (c := μ k)
    (fun u w ↦ (neumannDirichletBilin_symm Ω).eq u w)
    (fun w ↦ by rw [RCLike.re_to_real, neumannDirichletBilin_self]; positivity)
    basis hval
    (fun j w ↦ heig j w)
    (fun j hj ↦ hortho j (lt_of_not_ge fun hkj ↦ hj.not_ge (hmono hkj)))
  rwa [RCLike.re_to_real, neumannDirichletBilin_self] at h

/-- Monotone downward-closed finite subsets of `ℕ` are initial segments `Set.Iio N`. -/
private theorem setOf_lt_eq_Iio_ncard {μ : ℕ → ℝ} {lam : ℝ} (hmono : Monotone μ)
    (hfin : {k : ℕ | μ k < lam}.Finite) :
    {k : ℕ | μ k < lam} = Set.Iio ({k : ℕ | μ k < lam}.ncard) := by
  set S : Set ℕ := {k : ℕ | μ k < lam}
  set N : ℕ := S.ncard
  have hdown : ∀ {a b : ℕ}, a ≤ b → b ∈ S → a ∈ S := fun hab hb ↦ (hmono hab).trans_lt hb
  have hmem_iff : ∀ k : ℕ, k ∈ S ↔ k < N := by
    intro k
    constructor
    · intro hk
      have hsub : Set.Iic k ⊆ S := fun j hj ↦ hdown hj hk
      have hcard := Set.ncard_le_ncard hsub hfin
      have hIic : (Set.Iic k).ncard = k + 1 := by
        rw [← Finset.coe_Iic k, Set.ncard_coe_finset, Nat.card_Iic]
      omega
    · intro hk
      by_contra hnot
      have hsub : S ⊆ Set.Iio k := fun j hj ↦ by
        by_contra hjk
        exact hnot (hdown (not_lt.mp hjk) hj)
      have hcard := Set.ncard_le_ncard hsub (Set.finite_Iio k)
      have hIio : (Set.Iio k).ncard = k := by
        rw [← Finset.coe_range k, Set.ncard_coe_finset, Finset.card_range]
      omega
  ext k
  exact hmem_iff k

/-- For any open set `Ω`, if `W^{1,2}(Ω)` admits an `L²(Ω)`-orthonormal Neumann eigenbasis with
monotone divergent eigenvalues `μ`, then `μ` coincides with `neumannEigenvalue Ω` and
`neumannCounting Ω lam` equals `{k | μ k < lam}.ncard`. -/
theorem neumannEigenvalue_and_counting_of_hilbertBasis
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → W1p volume Ω 2}
    (hmono : Monotone μ) (htend : Tendsto μ atTop atTop)
    (hval : ∀ j, W1p.value (eigvec j) = basis j)
    (heig : ∀ j (v : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec j) v = μ j * neumannL2Bilin Ω (eigvec j) v) :
    (∀ k, neumannEigenvalue Ω k = μ k) ∧
      ∀ lam : ℝ,
        BddAbove ((neumannDirichletBilin Ω - lam • neumannL2Bilin Ω).negDefDims ⊤) ∧
        neumannCounting Ω lam = ({k : ℕ | μ k < lam}).ncard := by
  have hcomp := mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig
  have hortho (i j : ℕ) : neumannL2Bilin Ω (eigvec i) (eigvec j) = if i = j then 1 else 0 := by
    rw [neumannL2Bilin_apply, hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  have heig_val : ∀ k, neumannEigenvalue Ω k = μ k := fun k ↦ by
    rw [neumannEigenvalue_def]
    refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
      (neumannL2Bilin_isPosDefOn_top Ω) (e := fun i : Fin (k + 1) ↦ eigvec i.val)
      (μ := fun i : Fin (k + 1) ↦ μ i.val) (fun _ _ hij ↦ hmono hij)
      (fun i ↦ ⟨trivial, fun v _ ↦ heig i.val v⟩)
      (fun i j ↦ by simpa [Fin.ext_iff] using hortho i.val j.val)
      (fun v _ hv ↦ ?_)
    rw [neumannL2Bilin_self, neumannDirichletBilin_self]
    exact hcomp k v fun i hi ↦ by
      have h := hv ⟨i, hi⟩
      rwa [neumannL2Bilin_apply, hval] at h
  refine ⟨heig_val, fun lam ↦ ?_⟩
  have hfin : {k : ℕ | μ k < lam}.Finite := by
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp htend lam).exists_forall_of_atTop
    exact (Set.finite_Iio M).subset fun k hk ↦ by
      by_contra hge
      exact (not_le_of_gt hk) (hM k (not_lt.mp hge))
  have hIio := setOf_lt_eq_Iio_ncard hmono hfin
  set N : ℕ := ({k : ℕ | μ k < lam}).ncard
  have hlt_iff (k : ℕ) : μ k < lam ↔ k < N := by
    change k ∈ {j : ℕ | μ j < lam} ↔ k ∈ Set.Iio N
    rw [hIio]
  have hcomp_neg : ∀ v ∈ (⊤ : Submodule ℝ (W1p volume Ω 2)),
      (∀ i : Fin N, neumannL2Bilin Ω (eigvec i.val) v = 0) →
      0 ≤ (neumannDirichletBilin Ω - lam • neumannL2Bilin Ω) v v := by
    intro v _ hv
    have hge : lam ≤ μ N := not_lt.mp fun h ↦ (lt_irrefl N) ((hlt_iff N).mp h)
    have hlow := hcomp N v fun i hi ↦ by
      have h := hv ⟨i, hi⟩
      rwa [neumannL2Bilin_apply, hval] at h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      neumannDirichletBilin_self, neumannL2Bilin_self]
    nlinarith [sq_nonneg ‖W1p.value v‖]
  have hbdd : BddAbove ((neumannDirichletBilin Ω - lam • neumannL2Bilin Ω).negDefDims ⊤) :=
    LinearMap.BilinForm.bddAbove_negDefDims_of_forall_le N fun W hW _ hNeg ↦
      LinearMap.BilinForm.finrank_le_of_isNegDefOn_of_nonneg_on_ortho (b := neumannL2Bilin Ω)
        (e := fun i : Fin N ↦ eigvec i.val) hcomp_neg hW hNeg
  have hcnt : neumannCounting Ω lam = N := by
    rw [neumannCounting_def]
    refine LinearMap.BilinForm.negInertiaIndex_eq_of_b_orthonormal_neg_eigenvecs
      (b := neumannL2Bilin Ω) (e := fun i : Fin N ↦ eigvec i.val)
      (μ := fun i : Fin N ↦ μ i.val - lam)
      (fun i ↦ ⟨trivial, fun v _ ↦ by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, heig i.val v]
        ring⟩)
      (fun i ↦ sub_neg.mpr ((hlt_iff i.val).mpr i.isLt))
      (fun i j ↦ by simpa [Fin.ext_iff] using hortho i.val j.val)
      hcomp_neg
  exact ⟨hbdd, hcnt⟩

/-- **Discrete variational Neumann spectrum and orthonormal eigenbasis**: on any nonempty open set
`Ω ⊆ ℝ^n` (`1 ≤ n`) with compact embedding `W^{1,2}(Ω) ↪ L²(Ω)`, there exist an `ℕ`-indexed
orthonormal Hilbert basis `basis` of `L²(Ω)`, monotone divergent nonnegative eigenvalues `μ`, and
eigenfunctions `eigvec : ℕ → W^{1,2}(Ω)` whose values are `basis` and whose eigenvalues coincide
with `neumannEigenvalue Ω`. -/
theorem exists_neumann_hilbertBasis (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (μ : ℕ → ℝ) (eigvec : ℕ → W1p volume Ω 2),
      (∀ k, 0 ≤ μ k) ∧
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ k, W1p.value (eigvec k) = basis k) ∧
      (∀ (k : ℕ) (v : W1p volume Ω 2),
        neumannDirichletBilin Ω (eigvec k) v = μ k * neumannL2Bilin Ω (eigvec k) v) ∧
      ∀ k, μ k = neumannEigenvalue Ω k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdense : DenseRange (W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).mono <| by
      rintro _ ⟨w, rfl⟩
      exact ⟨(w : W1p volume Ω 2), (W1p0.valueL_apply w).symm⟩
  have hinf :
      ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
    intro hfin
    have hinj : Function.Injective (W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
      fun _ _ h ↦ W1p.ext_value h
    exact W1p.not_finiteDimensional (mu := volume) (Omega := Ω) (p := 2) hne
      (Module.Finite.of_injective
        (W1p.value (mu := volume) (Omega := Ω) (p := 2)).toLinearMap hinj)
  obtain ⟨basis, kappa, eigvec, hmono_k, htend_k, _, hval, heig_k, -⟩ :=
    (isCoercive_neumannForm Ω one_pos).exists_hilbertBasis_nat_monotone
      hK hdense (neumannForm_symm Ω 1) hinf
  let μ : ℕ → ℝ := fun k ↦ kappa k - 1
  have heig : ∀ (k : ℕ) (v : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec k) v = μ k * neumannL2Bilin Ω (eigvec k) v := by
    intro k v
    have h := heig_k k v
    simp only [neumannForm_apply, one_mul] at h
    simp only [neumannDirichletBilin_apply, neumannL2Bilin_apply, μ]
    linarith
  have hnn : ∀ k, 0 ≤ μ k := fun k ↦ by
    have h := heig k (eigvec k)
    rw [neumannDirichletBilin_self, neumannL2Bilin_self, hval k, basis.orthonormal.1 k, one_pow,
      mul_one] at h
    exact h ▸ sq_nonneg _
  have hmono : Monotone μ := fun i j hij ↦ sub_le_sub_right (hmono_k hij) 1
  have htend : Tendsto μ atTop atTop :=
    htend_k.atTop_add tendsto_const_nhds
  obtain ⟨hcf, -⟩ := neumannEigenvalue_and_counting_of_hilbertBasis hmono htend hval heig
  exact ⟨basis, μ, eigvec, hnn, hmono, htend, hval, heig, fun k ↦ (hcf k).symm⟩

/-- Variational Neumann eigenvalues are nondecreasing on nonempty domains with compact
`W^{1,2} ↪ L²` embedding. -/
theorem monotone_neumannEigenvalue (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) :
    Monotone (neumannEigenvalue Ω) := by
  obtain ⟨_, μ, _, _, hmono, _, _, _, hμ⟩ := exists_neumann_hilbertBasis hn hne hK
  intro i j hij
  rw [← hμ i, ← hμ j]
  exact hmono hij

/-- Variational Neumann eigenvalues diverge to `+∞` on nonempty domains with compact
`W^{1,2} ↪ L²` embedding. -/
theorem tendsto_neumannEigenvalue_atTop (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) :
    Tendsto (neumannEigenvalue Ω) atTop atTop := by
  obtain ⟨_, μ, _, _, _, htend, _, _, hμ⟩ := exists_neumann_hilbertBasis hn hne hK
  exact htend.congr hμ

/-- Only finitely many Neumann eigenvalues lie strictly below any threshold `λ`. -/
theorem finite_setOf_neumannEigenvalue_lt (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    {k : ℕ | neumannEigenvalue Ω k < lam}.Finite := by
  obtain ⟨M, hM⟩ :=
    (tendsto_atTop.mp (tendsto_neumannEigenvalue_atTop hn hne hK) lam).exists_forall_of_atTop
  exact (Set.finite_Iio M).subset fun k hk ↦ by
    by_contra hge
    exact (not_le_of_gt hk) (hM k (not_lt.mp hge))

/-- The Neumann counting function equals the number of Neumann eigenvalues strictly below `λ`. -/
theorem neumannCounting_eq_ncard (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    neumannCounting Ω lam = ({k : ℕ | neumannEigenvalue Ω k < lam}).ncard := by
  obtain ⟨basis, μ, eigvec, _, hmono, htend, hval, heig, hμ⟩ :=
    exists_neumann_hilbertBasis hn hne hK
  have h := (neumannEigenvalue_and_counting_of_hilbertBasis hmono htend hval heig).2 lam
  simpa only [← hμ] using h.2

/-- Boundedness of `negDefDims` for the shifted Neumann quadratic form. -/
private theorem bddAbove_neumannNegDefDims (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    BddAbove ((neumannDirichletBilin Ω - lam • neumannL2Bilin Ω).negDefDims ⊤) := by
  obtain ⟨basis, μ, eigvec, _, hmono, htend, hval, heig, _⟩ :=
    exists_neumann_hilbertBasis hn hne hK
  exact ((neumannEigenvalue_and_counting_of_hilbertBasis hmono htend hval heig).2 lam).1

/-- Monotonicity of the Neumann counting function in the spectral threshold `λ`. -/
theorem neumannCounting_mono (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    neumannCounting Ω lam₁ ≤ neumannCounting Ω lam₂ := by
  rw [neumannCounting_eq_ncard hn hne hK lam₁, neumannCounting_eq_ncard hn hne hK lam₂]
  exact Set.ncard_le_ncard (fun _ hk ↦ lt_of_lt_of_le hk h)
    (finite_setOf_neumannEigenvalue_lt hn hne hK lam₂)

/-- Variational lower bound for the Neumann counting function from a finite-dimensional test
subspace on which `‖∇u‖² < λ ‖u‖²`. -/
theorem neumannCounting_ge_of_finrank (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {lam : ℝ} {W : Submodule ℝ (W1p volume Ω 2)} [Module.Finite ℝ W]
    (hW : ∀ u ∈ W, u ≠ 0 → ‖W1p.gradient u‖ ^ 2 < lam * ‖W1p.value u‖ ^ 2) :
    Module.finrank ℝ W ≤ neumannCounting Ω lam := by
  rw [neumannCounting_def]
  refine LinearMap.BilinForm.finrank_le_negInertiaIndex
    (bddAbove_neumannNegDefDims hn hne hK lam) le_top fun u hu hune ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    neumannDirichletBilin_self, neumannL2Bilin_self]
  linarith [hW u hu hune]

/-- Equivalence `μ_k(Ω) < λ ↔ k + 1 ≤ N^N_Ω(λ)`. -/
theorem neumannEigenvalue_lt_iff (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    (k : ℕ) (lam : ℝ) :
    neumannEigenvalue Ω k < lam ↔ k + 1 ≤ neumannCounting Ω lam := by
  rw [neumannCounting_eq_ncard hn hne hK lam]
  set N : ℕ := ({j : ℕ | neumannEigenvalue Ω j < lam}).ncard
  have hIio : {j : ℕ | neumannEigenvalue Ω j < lam} = Set.Iio N :=
    setOf_lt_eq_Iio_ncard (monotone_neumannEigenvalue hn hne hK)
      (finite_setOf_neumannEigenvalue_lt hn hne hK lam)
  change k ∈ {j : ℕ | neumannEigenvalue Ω j < lam} ↔ k + 1 ≤ N
  rw [hIio, Set.mem_Iio]
  omega

/-- On a nonempty finite-volume domain with compact `W^{1,2} ↪ L²` embedding, `1 ≤ N^N_Ω(λ)` for
every `λ > 0`. -/
theorem one_le_neumannCounting_of_pos (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {lam : ℝ} (hlam : 0 < lam) :
    1 ≤ neumannCounting Ω lam := by
  rw [← neumannEigenvalue_lt_iff hn hne hK 0 lam, neumannEigenvalue_zero_eq_zero hne hfin]
  exact hlam

end DiscreteSpectrum

end TauCeti.PDE
