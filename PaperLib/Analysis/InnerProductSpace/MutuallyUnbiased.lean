/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Mutually Unbiased Bases and Hermitian Angles in Inner Product Spaces

Domain-agnostic theory of mutually unbiased orthonormal bases (MUBs) and Hermitian angles in inner
product spaces:

1. **Mutually unbiased bases** (`OrthonormalBasis.IsMutuallyUnbiased`,
   `OrthonormalBasis.IsMutuallyUnbiasedFamily`, `OrthonormalBasis.IsCompleteMUB`):
   constant-overlap characterization `‖⟪e i, f j⟫_𝕜‖ = 1 / √(Fintype.card ι₁)`, equivalence with
   minimal mutual coherence `e.mutualCoherence f = 1 / √(Fintype.card ι₁)`, unitary/reindexing/phase
   invariance, and the $d + 1$ cardinality upper bound `Fintype.card α ≤ Module.finrank ℂ E + 1`
   for complex spaces of dimension `d ≥ 2` via traceless Hermitian projections.
2. **Hermitian angles between vectors** (`InnerProductGeometry.hermitianRealAngle`,
   `InnerProductGeometry.hermitianAngle`, `InnerProductGeometry.complexLineProj`,
   `InnerProductGeometry.hermitianPhaseAngle`):
   real Euclidean angle $\alpha$, Hermitian angle $\theta$ (proved equal to the minimum real angle
   between complex lines), orthogonal complex-line projection $P_v w$, phase angle $\psi$, and the
   product-of-cosines identity `cos α = cos θ * cos ψ`.
3. **Concrete witnesses on `EuclideanSpace ℂ (Fin 2)`**:
   the standard, Hadamard, and Pauli-$Y$ bases forming a complete MUB system of $3$ bases,
   irreflexivity / $d = 1$ sharpness, and a generic pair of unit vectors attaining
   $(\alpha, \theta, \psi) = (\pi/3, \pi/4, \pi/4)$.

## Main declarations

* `OrthonormalBasis.IsMutuallyUnbiased`: predicate that `‖⟪b₁ i, b₂ j⟫_𝕜‖` is constant in `i, j`.
* `OrthonormalBasis.isMutuallyUnbiased_iff_norm_inner_eq`: equivalence with
  `∀ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ = 1 / √(Fintype.card ι₁)`.
* `OrthonormalBasis.isMutuallyUnbiased_iff_mutualCoherence_eq`: equivalence with attaining the
  Welch lower bound `b₁.mutualCoherence b₂ = 1 / √(Fintype.card ι₁)`.
* `OrthonormalBasis.IsMutuallyUnbiasedFamily`, `OrthonormalBasis.IsCompleteMUB`:
  pairwise mutually unbiased families and complete systems of cardinality `finrank 𝕜 E + 1`.
* `OrthonormalBasis.IsMutuallyUnbiasedFamily.card_le_finrank_add_one`:
  cardinality bound `Fintype.card α ≤ Module.finrank ℂ E + 1` for `2 ≤ Module.finrank ℂ E`.
* `InnerProductGeometry.hermitianRealAngle`, `InnerProductGeometry.hermitianAngle`,
  `InnerProductGeometry.complexLineProj`, `InnerProductGeometry.hermitianPhaseAngle`.
* `InnerProductGeometry.hermitianAngle_le_hermitianRealAngle_smul`,
  `InnerProductGeometry.exists_hermitianRealAngle_smul_eq_hermitianAngle`,
  `InnerProductGeometry.cos_hermitianRealAngle_eq_cos_mul_cos`.
* `OrthonormalBasis.pauliYBasisTwo`, `OrthonormalBasis.completeMUBTwo`,
  `OrthonormalBasis.isCompleteMUB_completeMUBTwo`.

## References

* Mikhail G. Katz, *Mutually unbiased bases via complex projective trigonometry*,
  arXiv:2405.20873 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Real Matrix

/-! ### Part 1: Mutually Unbiased Orthonormal Bases -/

namespace OrthonormalBasis

section Basic

variable {𝕜 E ι₁ ι₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι₁] [Fintype ι₂]

/-- Two finite orthonormal bases `b₁` and `b₂` of `E` are *mutually unbiased* if the modulus
`‖⟪b₁ i, b₂ j⟫_𝕜‖` is independent of `i` and `j`. -/
def IsMutuallyUnbiased (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) : Prop :=
  ∃ c : ℝ, ∀ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ = c

/-- Definitional unfolding of `OrthonormalBasis.IsMutuallyUnbiased`. -/
theorem isMutuallyUnbiased_def (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.IsMutuallyUnbiased b₂ ↔ ∃ c : ℝ, ∀ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ = c :=
  Iff.rfl

/-- Mutual unbiasedness is symmetric. -/
theorem IsMutuallyUnbiased.symm {b₁ : OrthonormalBasis ι₁ 𝕜 E} {b₂ : OrthonormalBasis ι₂ 𝕜 E}
    (h : b₁.IsMutuallyUnbiased b₂) : b₂.IsMutuallyUnbiased b₁ := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun j i ↦ ?_⟩
  rw [norm_inner_symm]
  exact hc i j

/-- Symmetry equivalence for `OrthonormalBasis.IsMutuallyUnbiased`. -/
theorem isMutuallyUnbiased_comm (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.IsMutuallyUnbiased b₂ ↔ b₂.IsMutuallyUnbiased b₁ :=
  ⟨IsMutuallyUnbiased.symm, IsMutuallyUnbiased.symm⟩

/-- For a nonempty index type, the constant overlap between mutually unbiased bases equals
`1 / √(Fintype.card ι₁)`. -/
theorem IsMutuallyUnbiased.norm_inner_eq [Nonempty ι₁] {b₁ : OrthonormalBasis ι₁ 𝕜 E}
    {b₂ : OrthonormalBasis ι₂ 𝕜 E} (h : b₁.IsMutuallyUnbiased b₂) (i : ι₁) (j : ι₂) :
    ‖⟪b₁ i, b₂ j⟫_𝕜‖ = 1 / Real.sqrt (Fintype.card ι₁) := by
  rcases h with ⟨c, hc⟩
  have hc_nonneg : 0 ≤ c := by
    rw [← hc i j]
    exact norm_nonneg _
  have hparseval : ∑ k : ι₁, ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2 = 1 := by
    have h1 := b₁.sum_sq_norm_inner_right (b₂ j)
    rw [b₂.orthonormal.1 j, one_pow] at h1
    exact h1
  have hsum : (Fintype.card ι₁ : ℝ) * c ^ 2 = 1 := by
    calc
      (Fintype.card ι₁ : ℝ) * c ^ 2 = ∑ _k : ι₁, c ^ 2 := by simp
      _ = ∑ k : ι₁, ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by rw [hc k j]
      _ = 1 := hparseval
  have hcard_pos : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : c ^ 2 = (1 / Real.sqrt (Fintype.card ι₁)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hcard_pos.le]
    field_simp [hcard_pos.ne']
    linarith
  have hc_eq : c = 1 / Real.sqrt (Fintype.card ι₁) := by
    nlinarith [sq_nonneg (c - 1 / Real.sqrt (Fintype.card ι₁)),
      Real.sqrt_nonneg (Fintype.card ι₁ : ℝ),
      div_nonneg zero_le_one (Real.sqrt_nonneg (Fintype.card ι₁ : ℝ))]
  rw [hc i j, hc_eq]

/-- Characterization of mutual unbiasedness by exact constant overlap `1 / √(Fintype.card ι₁)`. -/
theorem isMutuallyUnbiased_iff_norm_inner_eq [Nonempty ι₁]
    (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.IsMutuallyUnbiased b₂ ↔ ∀ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ = 1 / Real.sqrt (Fintype.card ι₁) :=
  ⟨fun h i j ↦ h.norm_inner_eq i j, fun h ↦ ⟨1 / Real.sqrt (Fintype.card ι₁), h⟩⟩

/-- Characterization of mutual unbiasedness in terms of `Module.finrank 𝕜 E`. -/
theorem isMutuallyUnbiased_iff_norm_inner_eq_finrank [Nonempty ι₁]
    (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.IsMutuallyUnbiased b₂ ↔ ∀ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ = 1 / Real.sqrt (Module.finrank 𝕜 E) := by
  have hdim : Module.finrank 𝕜 E = Fintype.card ι₁ := Module.finrank_eq_card_basis b₁.toBasis
  rw [hdim, isMutuallyUnbiased_iff_norm_inner_eq]

/-- An orthonormal basis in dimension `≥ 2` is never mutually unbiased with itself. -/
theorem not_isMutuallyUnbiased_self [Nontrivial ι₁] (b : OrthonormalBasis ι₁ 𝕜 E) :
    ¬ b.IsMutuallyUnbiased b := by
  intro h
  rcases exists_pair_ne ι₁ with ⟨i, j, hij⟩
  have h1 := h.norm_inner_eq i i
  have h2 := h.norm_inner_eq i j
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
  rw [b.orthonormal.2 hij] at h2
  simp at h1 h2
  have hlt : 1 < Fintype.card ι₁ := Fintype.one_lt_card
  omega

/-- Two orthonormal bases are mutually unbiased if and only if their mutual coherence attains the
Welch lower bound `1 / √(Fintype.card ι₁)`. -/
theorem isMutuallyUnbiased_iff_mutualCoherence_eq [Nonempty ι₁] [Nonempty ι₂]
    (b₁ : OrthonormalBasis ι₁ 𝕜 E) (b₂ : OrthonormalBasis ι₂ 𝕜 E) :
    b₁.IsMutuallyUnbiased b₂ ↔ b₁.mutualCoherence b₂ = 1 / Real.sqrt (Fintype.card ι₁) := by
  constructor
  · intro h
    apply le_antisymm
    · rw [b₁.mutualCoherence_le_iff b₂]
      intro i j
      exact (h.norm_inner_eq i j).le
    · exact b₁.one_div_sqrt_card_le_mutualCoherence b₂
  · intro hμ
    rw [isMutuallyUnbiased_iff_norm_inner_eq]
    have hcard_pos : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
    have hle : ∀ i j, ‖⟪b₁ i, b₂ j⟫_𝕜‖ ≤ 1 / Real.sqrt (Fintype.card ι₁) := fun i j ↦ by
      rw [← hμ]
      exact b₁.norm_inner_le_mutualCoherence b₂ i j
    intro i j
    have hsq_le : ∀ k : ι₁, ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2 ≤ (1 / (Fintype.card ι₁ : ℝ)) := fun k ↦ by
      have hk := hle k j
      have h1 : ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2 ≤ (1 / Real.sqrt (Fintype.card ι₁)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hk 2
      rwa [div_pow, one_pow, Real.sq_sqrt hcard_pos.le] at h1
    have hsum_zero :
        ∑ k : ι₁, ((1 / (Fintype.card ι₁ : ℝ)) - ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hparseval : ∑ k : ι₁, ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2 = 1 := by
        have h1 := b₁.sum_sq_norm_inner_right (b₂ j)
        rw [b₂.orthonormal.1 j, one_pow] at h1
        exact h1
      rw [hparseval]
      field_simp [hcard_pos.ne']
      ring
    have hterm_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hsq_le k)).mp
        hsum_zero i (Finset.mem_univ i)
    have hsq_eq : ‖⟪b₁ i, b₂ j⟫_𝕜‖ ^ 2 = (1 / Real.sqrt (Fintype.card ι₁)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hcard_pos.le]
      linarith
    have hnonneg : 0 ≤ 1 / Real.sqrt (Fintype.card ι₁) :=
      div_nonneg zero_le_one (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (‖⟪b₁ i, b₂ j⟫_𝕜‖ - 1 / Real.sqrt (Fintype.card ι₁)),
      norm_nonneg ⟪b₁ i, b₂ j⟫_𝕜]

/-- Linear isometry equivalences preserve mutual unbiasedness. -/
theorem IsMutuallyUnbiased.map {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    {b₁ : OrthonormalBasis ι₁ 𝕜 E} {b₂ : OrthonormalBasis ι₂ 𝕜 E}
    (h : b₁.IsMutuallyUnbiased b₂) (U : E ≃ₗᵢ[𝕜] E') :
    (b₁.map U).IsMutuallyUnbiased (b₂.map U) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun i j ↦ ?_⟩
  simp only [OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_map]
  exact hc i j

/-- Reindexing either orthonormal basis preserves mutual unbiasedness. -/
theorem IsMutuallyUnbiased.reindex {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    {b₁ : OrthonormalBasis ι₁ 𝕜 E} {b₂ : OrthonormalBasis ι₂ 𝕜 E}
    (h : b₁.IsMutuallyUnbiased b₂) (e₁ : ι₁ ≃ ι₁') (e₂ : ι₂ ≃ ι₂') :
    (b₁.reindex e₁).IsMutuallyUnbiased (b₂.reindex e₂) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun i j ↦ ?_⟩
  simp only [OrthonormalBasis.reindex_apply]
  exact hc (e₁.symm i) (e₂.symm j)

/-- Unimodular per-vector phase shifts preserve mutual unbiasedness. -/
theorem IsMutuallyUnbiased.phaseShift {b₁ : OrthonormalBasis ι₁ 𝕜 E} {b₂ : OrthonormalBasis ι₂ 𝕜 E}
    {b₁' : OrthonormalBasis ι₁ 𝕜 E} (h : b₁.IsMutuallyUnbiased b₂)
    (u : ι₁ → 𝕜) (hu : ∀ i, ‖u i‖ = 1) (hb₁' : ∀ i, b₁' i = u i • b₁ i) :
    b₁'.IsMutuallyUnbiased b₂ := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun i j ↦ ?_⟩
  rw [hb₁' i, inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]
  exact hc i j

end Basic

section Families

variable {𝕜 E ι α : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι]

/-- A family of orthonormal bases is a *mutually unbiased family* if every pair of distinct
members is mutually unbiased. -/
def IsMutuallyUnbiasedFamily (B : α → OrthonormalBasis ι 𝕜 E) : Prop :=
  Pairwise fun a b ↦ (B a).IsMutuallyUnbiased (B b)

/-- Definitional unfolding of `OrthonormalBasis.IsMutuallyUnbiasedFamily`. -/
theorem isMutuallyUnbiasedFamily_def (B : α → OrthonormalBasis ι 𝕜 E) :
    IsMutuallyUnbiasedFamily B ↔ Pairwise fun a b ↦ (B a).IsMutuallyUnbiased (B b) :=
  Iff.rfl

/-- A finite mutually unbiased family of orthonormal bases is *complete* if its cardinality equals
`Module.finrank 𝕜 E + 1`. -/
def IsCompleteMUB [Fintype α] (B : α → OrthonormalBasis ι 𝕜 E) : Prop :=
  IsMutuallyUnbiasedFamily B ∧ Fintype.card α = Module.finrank 𝕜 E + 1

/-- Definitional unfolding of `OrthonormalBasis.IsCompleteMUB`. -/
theorem isCompleteMUB_def [Fintype α] (B : α → OrthonormalBasis ι 𝕜 E) :
    IsCompleteMUB B ↔
      IsMutuallyUnbiasedFamily B ∧ Fintype.card α = Module.finrank 𝕜 E + 1 :=
  Iff.rfl

/-- Linear isometry equivalences preserve mutually unbiased families. -/
theorem IsMutuallyUnbiasedFamily.map {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    {B : α → OrthonormalBasis ι 𝕜 E} (hB : IsMutuallyUnbiasedFamily B) (U : E ≃ₗᵢ[𝕜] E') :
    IsMutuallyUnbiasedFamily (fun a ↦ (B a).map U) :=
  fun _ _ hab ↦ (hB hab).map U

/-- Linear isometry equivalences preserve complete MUB systems. -/
theorem IsCompleteMUB.map [Fintype α] {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    {B : α → OrthonormalBasis ι 𝕜 E} (hB : IsCompleteMUB B) (U : E ≃ₗᵢ[𝕜] E') :
    IsCompleteMUB (fun a ↦ (B a).map U) :=
  ⟨hB.1.map U, by rw [hB.2, U.toLinearEquiv.finrank_eq]⟩

end Families

section CardinalityBound

variable {E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [Fintype ι] [Fintype α]

/-- Real submodule of Hermitian `ι × ι` complex matrices. -/
private def hermitianSubmodule (κ : Type*) : Submodule ℝ (Matrix κ κ ℂ) where
  carrier := {M | M.IsHermitian}
  add_mem' := fun hA hB ↦ hA.add hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' := fun r M hM ↦ by
    change (r • M)ᴴ = r • M
    rw [Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- Real submodule of traceless Hermitian `ι × ι` complex matrices. -/
private def tracelessHermitianSubmodule (κ : Type*) [Fintype κ] :
    Submodule ℝ (Matrix κ κ ℂ) where
  carrier := {M | M.IsHermitian ∧ M.trace = 0}
  add_mem' := fun ⟨hA, htA⟩ ⟨hB, htB⟩ ↦ ⟨hA.add hB, by simp [htA, htB]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, by simp⟩
  smul_mem' := fun r M ⟨hM, htM⟩ ↦
    ⟨by
        change (r • M)ᴴ = r • M
        rw [Matrix.conjTranspose_smul, star_trivial, hM.eq],
      by simp [Matrix.trace_smul, htM]⟩

/-- Real dimension of the space of Hermitian `ι × ι` complex matrices equals `(card ι) ^ 2`. -/
private lemma finrank_hermitianSubmodule (κ : Type*) [Fintype κ] :
    Module.finrank ℝ (hermitianSubmodule κ) = Fintype.card κ ^ 2 := by
  have hcomplex : Module.finrank ℂ (Matrix κ κ ℂ) = Fintype.card κ ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  have hreal : Module.finrank ℝ (Matrix κ κ ℂ) = 2 * Fintype.card κ ^ 2 := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ (Matrix κ κ ℂ)
    rw [Complex.finrank_real_complex, hcomplex] at hmul
    exact hmul.symm
  let e : Matrix κ κ ℂ ≃ₗ[ℝ] (hermitianSubmodule κ × hermitianSubmodule κ) :=
    { toFun := fun M ↦
        (⟨(2 : ℝ)⁻¹ • (M + Mᴴ), by
            change ((2 : ℝ)⁻¹ • (M + Mᴴ))ᴴ = _
            rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
              Matrix.conjTranspose_conjTranspose, add_comm]⟩,
         ⟨(2 : ℝ)⁻¹ • ((-Complex.I) • (M - Mᴴ)), by
            change ((2 : ℝ)⁻¹ • ((-Complex.I) • (M - Mᴴ)))ᴴ = _
            rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Complex.star_def,
              map_neg, Complex.conj_I, neg_neg, ← neg_sub M Mᴴ, smul_neg, ← neg_smul]⟩)
      map_add' := fun M N ↦ by
        ext i j
        · simp [smul_add, add_add_add_comm]
        · simp only [Prod.snd_add, Submodule.coe_add, Matrix.conjTranspose_add, Matrix.add_apply,
            Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
          ring
      map_smul' := fun r M ↦ by
        ext i j <;>
        · simp only [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply, Prod.smul_fst,
            Prod.smul_snd, Submodule.coe_smul_of_tower, Matrix.smul_apply, Matrix.add_apply,
            Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
          ring
      invFun := fun p ↦ (p.1 : Matrix κ κ ℂ) + Complex.I • (p.2 : Matrix κ κ ℂ)
      left_inv := fun M ↦ by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul,
          smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
        have h2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
        linear_combination
          M i j * h2 - (2 : ℂ)⁻¹ * (M i j - Mᴴ i j) * Complex.I_sq
      right_inv := fun ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ ↦ by
        have hA' : Aᴴ = A := hA
        have hB' : Bᴴ = B := hB
        have h2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
        ext i j
        · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA', hB',
            Complex.star_def, Complex.conj_I, Matrix.add_apply, Matrix.smul_apply,
            Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
          linear_combination A i j * h2
        · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA', hB',
            Complex.star_def, Complex.conj_I, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
          linear_combination B i j * h2 - (2 : ℂ)⁻¹ * (2 * B i j) * Complex.I_sq }
  have hprod := e.finrank_eq
  rw [Module.finrank_prod, hreal] at hprod
  omega

/-- Real dimension of traceless Hermitian `ι × ι` complex matrices equals `(card ι) ^ 2 - 1`
for nonempty `ι`. -/
private lemma finrank_tracelessHermitianSubmodule (κ : Type*) [Fintype κ] [Nonempty κ] :
    Module.finrank ℝ (tracelessHermitianSubmodule κ) = Fintype.card κ ^ 2 - 1 := by
  classical
  let trMap : hermitianSubmodule κ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M : Matrix κ κ ℂ).trace.re
      map_add' := fun M N ↦ by simp
      map_smul' := fun r M ↦ by simp [Matrix.trace_smul] }
  have hsurj : Function.Surjective trMap := by
    intro r
    have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨⟨((r / Fintype.card κ : ℝ) • (1 : Matrix κ κ ℂ)), ?_⟩, ?_⟩
    · change (((r / Fintype.card κ : ℝ) • (1 : Matrix κ κ ℂ))ᴴ = _)
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    · simp only [trMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul, Matrix.trace_one,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.natCast_re]
      exact div_mul_cancel₀ r hcard_ne
  have hker_eq :
      Module.finrank ℝ (LinearMap.ker trMap) =
        Module.finrank ℝ (tracelessHermitianSubmodule κ) := by
    let e : LinearMap.ker trMap ≃ₗ[ℝ] tracelessHermitianSubmodule κ :=
      { toFun := fun ⟨⟨M, hM⟩, htr⟩ ↦
          ⟨M, hM, by
            have hre : M.trace.re = 0 := htr
            have him : M.trace.im = 0 := by
              have hconj : star M.trace = M.trace := by
                rw [← Matrix.trace_conjTranspose, hM.eq]
              have := congrArg Complex.im hconj
              simp only [Complex.star_def, Complex.conj_im] at this
              linarith
            exact Complex.ext hre him⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun ⟨M, hM, htr⟩ ↦ ⟨⟨M, hM⟩, by change M.trace.re = 0; simp [htr]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  have hnull := LinearMap.finrank_range_add_finrank_ker trMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_hermitianSubmodule, hker_eq] at hnull
  omega

/-- Rank-one orthogonal projection matrix associated to a vector `v` in an orthonormal basis
`e0`. -/
private noncomputable def basisProjMatrix (e0 : OrthonormalBasis ι ℂ E) (v : E) :
    Matrix ι ι ℂ :=
  Matrix.of fun r s ↦ e0.repr v r * conj (e0.repr v s)

private lemma basisProjMatrix_isHermitian (e0 : OrthonormalBasis ι ℂ E) (v : E) :
    (basisProjMatrix e0 v).IsHermitian := by
  ext r s
  simp [basisProjMatrix, Matrix.conjTranspose_apply, mul_comm]

private lemma basisProjMatrix_trace (e0 : OrthonormalBasis ι ℂ E) (v : E) :
    (basisProjMatrix e0 v).trace = (‖v‖ ^ 2 : ℝ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, basisProjMatrix, Matrix.of_apply]
  have hsum : ∑ i : ι, e0.repr v i * conj (e0.repr v i) =
      ((∑ i : ι, ‖e0.repr v i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hsum]
  congr 1
  have hsq : ‖e0.repr v‖ ^ 2 = ∑ i : ι, ‖e0.repr v i‖ ^ 2 := EuclideanSpace.norm_sq_eq (e0.repr v)
  rw [e0.repr.norm_map] at hsq
  exact hsq.symm

private lemma basisProjMatrix_mul_trace (e0 : OrthonormalBasis ι ℂ E) (v w : E) :
    (basisProjMatrix e0 v * basisProjMatrix e0 w).trace = (‖⟪v, w⟫_ℂ‖ ^ 2 : ℝ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, basisProjMatrix, Matrix.of_apply]
  have h1 :
      ∑ i : ι, ∑ j : ι, e0.repr v i * conj (e0.repr v j) * (e0.repr w j * conj (e0.repr w i)) =
        (∑ i : ι, conj (e0.repr w i) * e0.repr v i) *
          (∑ j : ι, conj (e0.repr v j) * e0.repr w j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1]
  have hi1 : ∑ i : ι, conj (e0.repr w i) * e0.repr v i = ⟪w, v⟫_ℂ := by
    rw [← e0.repr.inner_map_map w v, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hi2 : ∑ j : ι, conj (e0.repr v j) * e0.repr w j = ⟪v, w⟫_ℂ := by
    rw [← e0.repr.inner_map_map v w, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [hi1, hi2, ← inner_conj_symm w v, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma basisProjMatrix_mulVec_repr (e0 : OrthonormalBasis ι ℂ E) (v w : E) :
    (basisProjMatrix e0 v).mulVec (e0.repr w) = ⟪v, w⟫_ℂ • (e0.repr v : ι → ℂ) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, basisProjMatrix, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  have h1 : ∑ s : ι, e0.repr v r * conj (e0.repr v s) * e0.repr w s =
      e0.repr v r * ∑ s : ι, conj (e0.repr v s) * e0.repr w s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h1, mul_comm]
  congr 1
  rw [← e0.repr.inner_map_map v w, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [mul_comm]

/-- A mutually unbiased family of orthonormal bases in a complex inner product space of dimension
`d ≥ 2` has cardinality at most `d + 1`. -/
theorem IsMutuallyUnbiasedFamily.card_le_finrank_add_one
    {B : α → OrthonormalBasis ι ℂ E} (hB : IsMutuallyUnbiasedFamily B)
    (hd : 2 ≤ Module.finrank ℂ E) :
    Fintype.card α ≤ Module.finrank ℂ E + 1 := by
  classical
  by_cases hα : IsEmpty α
  · simp
  rw [not_isEmpty_iff] at hα
  obtain ⟨a₀⟩ := hα
  let e0 : OrthonormalBasis ι ℂ E := B a₀
  have hdim : Module.finrank ℂ E = Fintype.card ι := Module.finrank_eq_card_basis e0.toBasis
  have hcard_ge : 2 ≤ Fintype.card ι := hdim ▸ hd
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  let ι' := {i : ι // i ≠ i₀}
  have hcard_ι' : Fintype.card ι' = Fintype.card ι - 1 := by
    simp [ι']
  let dR : ℝ := Fintype.card ι
  have hdR_pos : 0 < dR := Nat.cast_pos.mpr Fintype.card_pos
  let Q : α → ι → Matrix ι ι ℂ := fun a i ↦
    basisProjMatrix e0 (B a i) - (dR⁻¹ : ℝ) • (1 : Matrix ι ι ℂ)
  have hQ_mem : ∀ a i, Q a i ∈ tracelessHermitianSubmodule ι := by
    intro a i
    refine ⟨?_, ?_⟩
    · change (basisProjMatrix e0 (B a i) - (dR⁻¹ : ℝ) • (1 : Matrix ι ι ℂ))ᴴ = _
      rw [Matrix.conjTranspose_sub, (basisProjMatrix_isHermitian e0 (B a i)).eq,
        Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    · rw [Matrix.trace_sub, basisProjMatrix_trace, (B a).orthonormal.1 i, one_pow,
        Matrix.trace_smul, Matrix.trace_one]
      have hdC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [dR, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_one]
      field_simp [hdC]
      ring
  let Qsub : α × ι' → tracelessHermitianSubmodule ι := fun p ↦ ⟨Q p.1 p.2.val, hQ_mem p.1 p.2.val⟩
  have hQ_orth : ∀ a b, a ≠ b → ∀ i j, (Q a i * Q b j).trace = 0 := by
    intro a b hab i j
    have hinner : ‖⟪B a i, B b j⟫_ℂ‖ ^ 2 = dR⁻¹ := by
      have h1 := (hB hab).norm_inner_eq i j
      rw [h1, div_pow, one_pow, Real.sq_sqrt hdR_pos.le, one_div]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      basisProjMatrix_mul_trace, basisProjMatrix_trace, (B a).orthonormal.1 i,
      (B b).orthonormal.1 j, one_pow, Matrix.trace_one, hinner]
    have hdC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [dR, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_one]
    field_simp [hdC]
    ring
  have hlin : LinearIndependent ℝ Qsub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let X : α → Matrix ι ι ℂ := fun a ↦ ∑ i : ι', c (a, i) • Q a i.val
    have hX_sum : ∑ a : α, X a = 0 := by
      have h1 : (∑ p : α × ι', c p • Qsub p : Matrix ι ι ℂ) = 0 := by
        simpa using congrArg Subtype.val hc
      rw [Fintype.sum_prod_type] at h1
      simpa [X, Qsub] using h1
    have hX_herm : ∀ a, (X a).IsHermitian := fun a ↦ by
      have hmem : X a ∈ tracelessHermitianSubmodule ι :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hQ_mem a i.val)
      exact hmem.1
    have hX_orth : ∀ a b, a ≠ b → (X a * X b).trace = 0 := by
      intro a b hab
      simp only [X, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hQ_orth a b hab j.val i.val, smul_zero, smul_zero]
    have htr_sq_sum : ∑ a : α, (X a * X a).trace.re = 0 := by
      have h0 : ((∑ a : α, X a) * (∑ b : α, X b)).trace = 0 := by
        rw [hX_sum, Matrix.zero_mul, Matrix.trace_zero]
      rw [Finset.sum_mul, Matrix.trace_sum] at h0
      have hdiag : ∑ a : α, (X a * ∑ b : α, X b).trace = ∑ a : α, (X a * X a).trace := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single a]
        · intro b _ hba
          exact hX_orth a b (Ne.symm hba)
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hdiag] at h0
      have hre := congrArg Complex.re h0
      simpa using hre
    have hX_sq_re : ∀ a : α, (X a * X a).trace.re = ∑ r : ι, ∑ s : ι, ‖X a r s‖ ^ 2 := by
      intro a
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsr : X a s r = conj (X a r s) := by
        have := congrFun (congrFun (hX_herm a).eq s) r
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hsr, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hX_zero : ∀ a : α, X a = 0 := by
      intro a
      have hnonneg : ∀ b ∈ (Finset.univ : Finset α), 0 ≤ (X b * X b).trace.re := fun b _ ↦ by
        rw [hX_sq_re b]
        exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg _
      have ha_zero : (X a * X a).trace.re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htr_sq_sum a (Finset.mem_univ a)
      rw [hX_sq_re a] at ha_zero
      ext r s
      have hr : ∑ s' : ι, ‖X a r s'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
          Finset.sum_nonneg fun s' _ ↦ sq_nonneg _).mp ha_zero r (Finset.mem_univ r)
      have hs : ‖X a r s‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ sq_nonneg _).mp hr s (Finset.mem_univ s)
      simpa using hs
    intro ⟨a, ⟨i, hi⟩⟩
    let cbar : ℝ := dR⁻¹ * ∑ j : ι', c (a, j)
    have hXa_apply : ∀ k : ι,
        (X a).mulVec (e0.repr (B a k)) =
          (((if hk : k ≠ i₀ then c (a, ⟨k, hk⟩) else 0) - cbar : ℝ) : ℂ) •
            (e0.repr (B a k) : ι → ℂ) := by
      intro k
      have hsum_mulVec : (X a).mulVec (e0.repr (B a k)) =
          ∑ j : ι', c (a, j) • ((Q a j.val).mulVec (e0.repr (B a k))) := by
        simp only [X, Matrix.sum_mulVec, Matrix.smul_mulVec]
      rw [hsum_mulVec]
      have hQ_mulVec : ∀ j : ι',
          (Q a j.val).mulVec (e0.repr (B a k)) =
            ⟪B a j.val, B a k⟫_ℂ • (e0.repr (B a j.val) : ι → ℂ) -
              (dR⁻¹ : ℝ) • (e0.repr (B a k) : ι → ℂ) := by
        intro j
        simp only [Q, Matrix.sub_mulVec, basisProjMatrix_mulVec_repr, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      simp_rw [hQ_mulVec, smul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j : ι', c (a, j) • (⟪B a j.val, B a k⟫_ℂ • (e0.repr (B a j.val) : ι → ℂ)) =
          ((if hk : k ≠ i₀ then c (a, ⟨k, hk⟩) else 0 : ℝ) : ℂ) •
            (e0.repr (B a k) : ι → ℂ) := by
        split_ifs with hk
        · rw [Finset.sum_eq_single (⟨k, hk⟩ : ι')]
          · have hkk : ⟪B a k, B a k⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, (B a).orthonormal.1 k]
              simp
            rw [hkk, one_smul]
            ext r
            simp [Complex.real_smul]
          · intro j _ hjk
            have hne : j.val ≠ k := fun h ↦ hjk (Subtype.ext h)
            rw [(B a).orthonormal.2 hne, zero_smul, smul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [Complex.ofReal_zero, zero_smul]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.val ≠ k := fun h ↦ j.property (h.trans (not_not.mp hk))
          rw [(B a).orthonormal.2 hne, zero_smul, smul_zero]
      have h2 : ∑ j : ι', c (a, j) • ((dR⁻¹ : ℝ) • (e0.repr (B a k) : ι → ℂ)) =
          (cbar : ℂ) • (e0.repr (B a k) : ι → ℂ) := by
        ext r
        simp only [cbar, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, ← sub_smul, Complex.ofReal_sub]
    have hcoeff_zero : ∀ k : ι,
        (if hk : k ≠ i₀ then c (a, ⟨k, hk⟩) else 0) - cbar = 0 := by
      intro k
      have h0 := hXa_apply k
      rw [hX_zero a, Matrix.zero_mulVec] at h0
      have hne : (e0.repr (B a k) : ι → ℂ) ≠ 0 := by
        intro hz
        have hnorm : ‖e0.repr (B a k)‖ = 1 := by
          rw [e0.repr.norm_map, (B a).orthonormal.1 k]
        have hzero : e0.repr (B a k) = 0 := by
          ext r
          exact congrFun hz r
        rw [hzero, norm_zero] at hnorm
        norm_num at hnorm
      have hsc : (((if hk : k ≠ i₀ then c (a, ⟨k, hk⟩) else 0) - cbar : ℝ) : ℂ) = 0 := by
        by_contra hsc
        exact hne ((smul_eq_zero.mp h0.symm).resolve_left hsc)
      exact_mod_cast hsc
    have hcbar : cbar = 0 := by
      simpa using hcoeff_zero i₀
    have hci := hcoeff_zero i
    split_ifs at hci
    linarith
  have hle_finrank : Fintype.card (α × ι') ≤ Module.finrank ℝ (tracelessHermitianSubmodule ι) :=
    hlin.fintype_card_le_finrank
  rw [Fintype.card_prod, hcard_ι', finrank_tracelessHermitianSubmodule] at hle_finrank
  have hfactor : Fintype.card ι ^ 2 - 1 = (Fintype.card ι + 1) * (Fintype.card ι - 1) := by
    zify [show 1 ≤ Fintype.card ι by omega, show 1 ≤ Fintype.card ι ^ 2 by nlinarith]
    ring
  rw [hfactor] at hle_finrank
  have hpos : 0 < Fintype.card ι - 1 := by omega
  have hres := Nat.le_of_mul_le_mul_right hle_finrank hpos
  rwa [hdim]

/-- Sharpness of `2 ≤ Module.finrank ℂ E` in `card_le_finrank_add_one`: in dimension `1`,
arbitrarily large constant families of orthonormal bases are mutually unbiased. -/
theorem isMutuallyUnbiasedFamily_finOne_unbounded (n : ℕ) :
    IsMutuallyUnbiasedFamily (fun _ : Fin n ↦ EuclideanSpace.basisFun (Fin 1) ℂ) := by
  intro _ _ _
  refine ⟨1, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j
  simp [EuclideanSpace.basisFun_apply]

end CardinalityBound

end OrthonormalBasis

/-! ### Part 2: Hermitian Angles Between Unit Vectors -/

namespace InnerProductGeometry

section HermitianAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real (Euclidean) angle `α(v, w) ∈ [0, π]` between two vectors in a complex inner product
space, computed using the underlying real inner product `Re ⟪v, w⟫_ℂ`. -/
noncomputable def hermitianRealAngle (v w : E) : ℝ :=
  @InnerProductGeometry.angle E _ (InnerProductSpace.complexToReal (G := E)) v w

/-- Definitional unfolding of `InnerProductGeometry.hermitianRealAngle`. -/
theorem hermitianRealAngle_def (v w : E) :
    hermitianRealAngle v w =
      @InnerProductGeometry.angle E _ (InnerProductSpace.complexToReal (G := E)) v w :=
  rfl

/-- The Hermitian (holomorphic) angle `θ(v, w) = arccos (‖⟪v, w⟫_ℂ‖ / (‖v‖ * ‖w‖)) ∈ [0, π / 2]`
between the complex lines spanned by `v` and `w`. -/
noncomputable def hermitianAngle (v w : E) : ℝ :=
  Real.arccos (‖⟪v, w⟫_ℂ‖ / (‖v‖ * ‖w‖))

/-- Definitional unfolding of `InnerProductGeometry.hermitianAngle`. -/
theorem hermitianAngle_def (v w : E) :
    hermitianAngle v w = Real.arccos (‖⟪v, w⟫_ℂ‖ / (‖v‖ * ‖w‖)) :=
  rfl

/-- The orthogonal projection `P_v w = (⟪v, w⟫_ℂ / ‖v‖ ^ 2) • v` of `w` onto the complex line
spanned by `v`. -/
noncomputable def complexLineProj (v w : E) : E :=
  (⟪v, w⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v

/-- Definitional unfolding of `InnerProductGeometry.complexLineProj`. -/
theorem complexLineProj_def (v w : E) :
    complexLineProj v w = (⟪v, w⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v :=
  rfl

/-- For a unit vector `v`, `complexLineProj v w = ⟪v, w⟫_ℂ • v`. -/
@[simp, grind =]
theorem complexLineProj_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) (w : E) :
    complexLineProj v w = ⟪v, w⟫_ℂ • v := by
  simp [complexLineProj_def, hv]

/-- The phase angle `ψ(v, w) ∈ [0, π]` between `v` and its complex-line projection `P_v w`. -/
noncomputable def hermitianPhaseAngle (v w : E) : ℝ :=
  hermitianRealAngle v (complexLineProj v w)

/-- Definitional unfolding of `InnerProductGeometry.hermitianPhaseAngle`. -/
theorem hermitianPhaseAngle_def (v w : E) :
    hermitianPhaseAngle v w = hermitianRealAngle v (complexLineProj v w) :=
  rfl

/-- Range `hermitianRealAngle v w ∈ [0, π]`. -/
theorem hermitianRealAngle_mem_Icc (v w : E) :
    hermitianRealAngle v w ∈ Set.Icc 0 Real.pi := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal (G := E)
  exact ⟨InnerProductGeometry.angle_nonneg v w, InnerProductGeometry.angle_le_pi v w⟩

/-- Range `hermitianAngle v w ∈ [0, π / 2]`. -/
theorem hermitianAngle_mem_Icc (v w : E) :
    hermitianAngle v w ∈ Set.Icc 0 (Real.pi / 2) := by
  rw [hermitianAngle_def]
  exact ⟨Real.arccos_nonneg _,
    Real.arccos_le_pi_div_two.mpr
      (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

/-- Range `hermitianPhaseAngle v w ∈ [0, π]`. -/
theorem hermitianPhaseAngle_mem_Icc (v w : E) :
    hermitianPhaseAngle v w ∈ Set.Icc 0 Real.pi :=
  hermitianRealAngle_mem_Icc v (complexLineProj v w)

/-- Formula for `hermitianRealAngle v w` in terms of `Re ⟪v, w⟫_ℂ`. -/
theorem hermitianRealAngle_eq_arccos (v w : E) :
    hermitianRealAngle v w = Real.arccos ((⟪v, w⟫_ℂ).re / (‖v‖ * ‖w‖)) := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal (G := E)
  change InnerProductGeometry.angle v w = _
  rw [InnerProductGeometry.angle]
  rfl

/-- Cosine of the real angle between unit vectors equals `Re ⟪v, w⟫_ℂ`. -/
@[simp, grind =]
theorem cos_hermitianRealAngle {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.cos (hermitianRealAngle v w) = (⟪v, w⟫_ℂ).re := by
  rw [hermitianRealAngle_eq_arccos, hv, hw, mul_one, div_one]
  have h := Complex.abs_re_le_norm ⟪v, w⟫_ℂ
  have hcs := norm_inner_le_norm (𝕜 := ℂ) v w
  rw [hv, hw, mul_one] at hcs
  have hle := abs_le.mp (h.trans hcs)
  exact Real.cos_arccos hle.1 hle.2

/-- Formula for `hermitianAngle` of unit vectors: `θ(v, w) = arccos ‖⟪v, w⟫_ℂ‖`. -/
theorem hermitianAngle_of_norm_eq_one {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    hermitianAngle v w = Real.arccos ‖⟪v, w⟫_ℂ‖ := by
  simp [hermitianAngle_def, hv, hw]

/-- Cosine of the Hermitian angle between unit vectors equals `‖⟪v, w⟫_ℂ‖`. -/
@[simp, grind =]
theorem cos_hermitianAngle {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.cos (hermitianAngle v w) = ‖⟪v, w⟫_ℂ‖ := by
  rw [hermitianAngle_of_norm_eq_one hv hw]
  apply Real.cos_arccos
  · linarith [norm_nonneg ⟪v, w⟫_ℂ]
  · simpa [hv, hw] using norm_inner_le_norm (𝕜 := ℂ) v w

/-- Explicit formula for `hermitianPhaseAngle v w` in terms of `Re ⟪v, w⟫_ℂ / ‖⟪v, w⟫_ℂ‖`. -/
theorem hermitianPhaseAngle_eq_arccos {v : E} (hv : v ≠ 0) (w : E) :
    hermitianPhaseAngle v w = Real.arccos ((⟪v, w⟫_ℂ).re / ‖⟪v, w⟫_ℂ‖) := by
  rw [hermitianPhaseAngle_def, hermitianRealAngle_eq_arccos, complexLineProj_def]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner : (⟪v, (⟪v, w⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v⟫_ℂ).re = (⟪v, w⟫_ℂ).re := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hne : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hvn.ne')
    have hmul : ⟪v, w⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, w⟫_ℂ :=
      div_mul_cancel₀ _ hne
    simpa [Complex.ofReal_pow] using congrArg Complex.re hmul
  have hnorm : ‖v‖ * ‖(⟪v, w⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v‖ = ‖⟪v, w⟫_ℂ‖ := by
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖v‖)]
    field_simp [hvn.ne']
  rw [hinner, hnorm]

/-- Cosine of the phase angle when `v ≠ 0` and `⟪v, w⟫_ℂ ≠ 0`. -/
theorem cos_hermitianPhaseAngle {v w : E} (hv : v ≠ 0) (hvw : ⟪v, w⟫_ℂ ≠ 0) :
    Real.cos (hermitianPhaseAngle v w) = (⟪v, w⟫_ℂ).re / ‖⟪v, w⟫_ℂ‖ := by
  rw [hermitianPhaseAngle_eq_arccos hv w]
  have hpos : 0 < ‖⟪v, w⟫_ℂ‖ := norm_pos_iff.mpr hvw
  have habs := Complex.abs_re_le_norm ⟪v, w⟫_ℂ
  apply Real.cos_arccos
  · rw [le_div_iff₀ hpos]
    linarith [abs_le.mp habs]
  · rw [div_le_iff₀ hpos]
    linarith [abs_le.mp habs]

/-- Symmetry of `hermitianRealAngle`. -/
theorem hermitianRealAngle_symm (v w : E) :
    hermitianRealAngle v w = hermitianRealAngle w v := by
  rw [hermitianRealAngle_eq_arccos, hermitianRealAngle_eq_arccos, ← inner_conj_symm w v,
    Complex.conj_re, mul_comm ‖v‖ ‖w‖]

/-- Symmetry of `hermitianAngle`. -/
theorem hermitianAngle_symm (v w : E) :
    hermitianAngle v w = hermitianAngle w v := by
  rw [hermitianAngle_def, hermitianAngle_def, norm_inner_symm, mul_comm ‖v‖ ‖w‖]

/-- Symmetry of `hermitianPhaseAngle` for nonzero vectors. -/
theorem hermitianPhaseAngle_symm {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) :
    hermitianPhaseAngle v w = hermitianPhaseAngle w v := by
  rw [hermitianPhaseAngle_eq_arccos hv w, hermitianPhaseAngle_eq_arccos hw v,
    ← inner_conj_symm w v, Complex.conj_re, Complex.norm_conj]

/-- `hermitianAngle v w` is at most the real angle between any nonzero complex multiples of `v`
and `w`. -/
theorem hermitianAngle_le_hermitianRealAngle_smul (v w : E) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    hermitianAngle v w ≤ hermitianRealAngle (z₁ • v) (z₂ • w) := by
  rw [hermitianAngle_def, hermitianRealAngle_eq_arccos]
  apply Real.arccos_le_arccos
  have h1 : (⟪z₁ • v, z₂ • w⟫_ℂ).re / (‖z₁ • v‖ * ‖z₂ • w‖) ≤
      ‖⟪z₁ • v, z₂ • w⟫_ℂ‖ / (‖z₁ • v‖ * ‖z₂ • w‖) :=
    div_le_div_of_nonneg_right (Complex.re_le_norm _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine h1.trans_eq ?_
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
    norm_smul, norm_smul]
  have h1' : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.mpr hz₁
  have h2' : ‖z₂‖ ≠ 0 := norm_ne_zero_iff.mpr hz₂
  by_cases hvw : ‖v‖ * ‖w‖ = 0
  · have hden : ‖z₁‖ * ‖v‖ * (‖z₂‖ * ‖w‖) = 0 := by
      calc
        ‖z₁‖ * ‖v‖ * (‖z₂‖ * ‖w‖) = (‖z₁‖ * ‖z₂‖) * (‖v‖ * ‖w‖) := by ring
        _ = 0 := by rw [hvw, mul_zero]
    rw [hvw, hden, div_zero, div_zero]
  · field_simp [h1', h2']

/-- `hermitianAngle v w` is attained as the real angle `hermitianRealAngle v (z • w)` for a
suitable nonzero complex scalar `z`. -/
theorem exists_hermitianRealAngle_smul_eq_hermitianAngle (v w : E) :
    ∃ z : ℂ, z ≠ 0 ∧ hermitianRealAngle v (z • w) = hermitianAngle v w := by
  by_cases h : ⟪v, w⟫_ℂ = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [hermitianRealAngle_eq_arccos, hermitianAngle_def, h]
  · refine ⟨conj ⟪v, w⟫_ℂ, map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr h, ?_⟩
    rw [hermitianRealAngle_eq_arccos, hermitianAngle_def, inner_smul_right, norm_smul,
      Complex.norm_conj]
    have hprod : (conj ⟪v, w⟫_ℂ * ⟪v, w⟫_ℂ).re = ‖⟪v, w⟫_ℂ‖ ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hprod]
    congr 1
    have hn : ‖⟪v, w⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.mpr h
    by_cases hvw : ‖v‖ * ‖w‖ = 0
    · have h1 : ‖v‖ * (‖⟪v, w⟫_ℂ‖ * ‖w‖) = 0 := by
        rw [← mul_assoc, mul_comm ‖v‖, mul_assoc, hvw, mul_zero]
      simp [hvw, h1]
    · field_simp [hn]

/-- The product-of-cosines identity `cos α(v, w) = cos θ(v, w) * cos ψ(v, w)` (equation (2.1))
for any pair of unit vectors `v, w`. -/
theorem cos_hermitianRealAngle_eq_cos_mul_cos {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.cos (hermitianRealAngle v w) =
      Real.cos (hermitianAngle v w) * Real.cos (hermitianPhaseAngle v w) := by
  rw [cos_hermitianRealAngle hv hw, cos_hermitianAngle hv hw]
  by_cases hvw : ⟪v, w⟫_ℂ = 0
  · simp [hvw]
  · have hv0 : v ≠ 0 := by
      intro h; rw [h, norm_zero] at hv; norm_num at hv
    rw [cos_hermitianPhaseAngle hv0 hvw]
    have hn : ‖⟪v, w⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.mpr hvw
    field_simp [hn]

/-- For `w = exp (I * φ) • v` with `‖v‖ = 1`, the Hermitian angle vanishes and
`α = ψ = arccos (cos φ)`. -/
theorem hermitianAngle_exp_smul_self {v : E} (hv : ‖v‖ = 1) (φ : ℝ) :
    hermitianAngle v (Complex.exp (Complex.I * φ) • v) = 0 ∧
      hermitianRealAngle v (Complex.exp (Complex.I * φ) • v) = Real.arccos (Real.cos φ) ∧
      hermitianPhaseAngle v (Complex.exp (Complex.I * φ) • v) = Real.arccos (Real.cos φ) := by
  have hnorm_exp : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hw : ‖Complex.exp (Complex.I * φ) • v‖ = 1 := by
    rw [norm_smul, hnorm_exp, hv, one_mul]
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hinner : ⟪v, Complex.exp (Complex.I * φ) • v⟫_ℂ = Complex.exp (Complex.I * φ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp
  have hre : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [hermitianAngle_of_norm_eq_one hv hw, hinner, hnorm_exp, Real.arccos_one]
  · rw [hermitianRealAngle_eq_arccos, hv, hw, mul_one, div_one, hinner, hre]
  · rw [hermitianPhaseAngle_eq_arccos hv0, hinner, hnorm_exp, div_one, hre]

/-- If `⟪v, w⟫_ℂ` is a positive real number and `v ≠ 0`, then `hermitianPhaseAngle v w = 0`. -/
theorem hermitianPhaseAngle_of_inner_real_pos {v w : E} (hv : v ≠ 0)
    (him : (⟪v, w⟫_ℂ).im = 0) (hre : 0 < (⟪v, w⟫_ℂ).re) :
    hermitianPhaseAngle v w = 0 := by
  rw [hermitianPhaseAngle_eq_arccos hv w]
  have hnorm : ‖⟪v, w⟫_ℂ‖ = (⟪v, w⟫_ℂ).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, him]
    simpa [sq] using Real.sqrt_sq hre.le
  rw [hnorm, div_self hre.ne', Real.arccos_one]

/-- If `⟪v, w⟫_ℂ` is a negative real number and `v ≠ 0`, then `hermitianPhaseAngle v w = π`. -/
theorem hermitianPhaseAngle_of_inner_real_neg {v w : E} (hv : v ≠ 0)
    (him : (⟪v, w⟫_ℂ).im = 0) (hre : (⟪v, w⟫_ℂ).re < 0) :
    hermitianPhaseAngle v w = Real.pi := by
  rw [hermitianPhaseAngle_eq_arccos hv w]
  have hnorm : ‖⟪v, w⟫_ℂ‖ = -(⟪v, w⟫_ℂ).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, him]
    simpa [sq, abs_of_neg hre] using Real.sqrt_sq_eq_abs (⟪v, w⟫_ℂ).re
  rw [hnorm, div_neg, div_self hre.ne, Real.arccos_neg_one]

end HermitianAngles

end InnerProductGeometry

/-! ### Part 3: Concrete Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

namespace OrthonormalBasis

/-- The Pauli-$Y$ orthonormal basis `((1/√2)(1, i), (1/√2)(1, -i))` of
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def pauliYBasisTwo : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦
    WithLp.toLp 2 fun j : Fin 2 ↦
      if j = 0 then (Real.sqrt 2 : ℂ)⁻¹
      else if i = 0 then Complex.I * (Real.sqrt 2 : ℂ)⁻¹
      else -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsq : ‖v i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;>
          simp [v, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] <;>
          norm_num
      nlinarith [norm_nonneg (v i)]
    · have hconj : conj (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [map_inv₀, Complex.conj_ofReal]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [v, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, ite_true, ite_false, one_ne_zero, RCLike.inner_apply, map_mul,
          Complex.conj_I, hconj]
        linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * Complex.I_sq
      · simp only [v, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, ite_true, ite_false, one_ne_zero, RCLike.inner_apply, map_mul,
          Complex.conj_I, hconj, map_neg]
        linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * Complex.I_sq
      · exact absurd rfl hij
  (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv)

/-- Evaluation of `pauliYBasisTwo 0`. -/
@[simp]
theorem pauliYBasisTwo_apply_zero :
    pauliYBasisTwo 0 =
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹] := by
  ext j
  fin_cases j <;> simp [pauliYBasisTwo]

/-- Evaluation of `pauliYBasisTwo 1`. -/
@[simp]
theorem pauliYBasisTwo_apply_one :
    pauliYBasisTwo 1 =
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)] := by
  ext j
  fin_cases j <;> simp [pauliYBasisTwo]

/-- The standard complete system of `3` mutually unbiased bases in `EuclideanSpace ℂ (Fin 2)`:
standard basis, Hadamard basis, and Pauli-$Y$ basis. -/
noncomputable def completeMUBTwo :
    Fin 3 → OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ![EuclideanSpace.basisFun (Fin 2) ℂ, hadamardBasisTwo, pauliYBasisTwo]

/-- `completeMUBTwo` is a complete system of `3 = 2 + 1` mutually unbiased bases in `ℂ²`. -/
theorem isCompleteMUB_completeMUBTwo : IsCompleteMUB completeMUBTwo := by
  refine ⟨?_, by simp⟩
  have h01 : (EuclideanSpace.basisFun (Fin 2) ℂ).IsMutuallyUnbiased hadamardBasisTwo := by
    rw [isMutuallyUnbiased_iff_mutualCoherence_eq]
    simpa [one_div] using mutualCoherence_basisFun_hadamardBasisTwo
  have h02 : (EuclideanSpace.basisFun (Fin 2) ℂ).IsMutuallyUnbiased pauliYBasisTwo := by
    rw [isMutuallyUnbiased_iff_norm_inner_eq]
    intro i j
    rw [EuclideanSpace.basisFun_inner]
    fin_cases i <;> fin_cases j <;>
      simp [one_div]
  have h12 : hadamardBasisTwo.IsMutuallyUnbiased pauliYBasisTwo := by
    rw [isMutuallyUnbiased_iff_norm_inner_eq]
    intro i j
    have hconj : conj (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h1pI : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      norm_num
    have h1mI : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      norm_num
    have hsqrt_inv : (Real.sqrt 2) / 2 = 1 / Real.sqrt 2 := by
      have hpos : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hpos]
      norm_num
    fin_cases i <;> fin_cases j
    · have hinner : ⟪hadamardBasisTwo 0, pauliYBasisTwo 0⟫_ℂ = ((1 : ℂ) + Complex.I) / 2 := by
        simp only [hadamardBasisTwo_apply_zero, pauliYBasisTwo_apply_zero, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, hconj]
        calc
          _ = ((1 : ℂ) + Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = ((1 : ℂ) + Complex.I) / 2 := by rw [hsq, div_eq_mul_inv]
      change ‖⟪hadamardBasisTwo 0, pauliYBasisTwo 0⟫_ℂ‖ = 1 / Real.sqrt 2
      rw [hinner, norm_div, h1pI, Complex.norm_ofNat, hsqrt_inv]
    · have hinner : ⟪hadamardBasisTwo 0, pauliYBasisTwo 1⟫_ℂ = ((1 : ℂ) - Complex.I) / 2 := by
        simp only [hadamardBasisTwo_apply_zero, pauliYBasisTwo_apply_one, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, hconj]
        calc
          _ = ((1 : ℂ) - Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = ((1 : ℂ) - Complex.I) / 2 := by rw [hsq, div_eq_mul_inv]
      change ‖⟪hadamardBasisTwo 0, pauliYBasisTwo 1⟫_ℂ‖ = 1 / Real.sqrt 2
      rw [hinner, norm_div, h1mI, Complex.norm_ofNat, hsqrt_inv]
    · have hinner : ⟪hadamardBasisTwo 1, pauliYBasisTwo 0⟫_ℂ = ((1 : ℂ) - Complex.I) / 2 := by
        simp only [hadamardBasisTwo_apply_one, pauliYBasisTwo_apply_zero, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, map_neg, hconj]
        calc
          _ = ((1 : ℂ) - Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = ((1 : ℂ) - Complex.I) / 2 := by rw [hsq, div_eq_mul_inv]
      change ‖⟪hadamardBasisTwo 1, pauliYBasisTwo 0⟫_ℂ‖ = 1 / Real.sqrt 2
      rw [hinner, norm_div, h1mI, Complex.norm_ofNat, hsqrt_inv]
    · have hinner : ⟪hadamardBasisTwo 1, pauliYBasisTwo 1⟫_ℂ = ((1 : ℂ) + Complex.I) / 2 := by
        simp only [hadamardBasisTwo_apply_one, pauliYBasisTwo_apply_one, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, map_neg, hconj]
        calc
          _ = ((1 : ℂ) + Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = ((1 : ℂ) + Complex.I) / 2 := by rw [hsq, div_eq_mul_inv]
      change ‖⟪hadamardBasisTwo 1, pauliYBasisTwo 1⟫_ℂ‖ = 1 / Real.sqrt 2
      rw [hinner, norm_div, h1pI, Complex.norm_ofNat, hsqrt_inv]
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact h01
  · exact h02
  · exact h01.symm
  · exact absurd rfl hab
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact absurd rfl hab

end OrthonormalBasis

namespace InnerProductGeometry

/-- Concrete witness in `ℂ²` where `α = π / 3`, `θ = π / 4`, and `ψ = π / 4` are all strictly
between `0` and `π / 2`. -/
theorem hermitianAngles_witness_finTwo :
    ∃ v w : EuclideanSpace ℂ (Fin 2),
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
        hermitianRealAngle v w = Real.pi / 3 ∧
        hermitianAngle v w = Real.pi / 4 ∧
        hermitianPhaseAngle v w = Real.pi / 4 := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((1 : ℂ) + Complex.I) / 2, (Real.sqrt 2 : ℂ) / 2]
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_two]
  have hw : ‖w‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have h1 : ‖((1 : ℂ) + Complex.I) / 2‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_div, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_ofNat, div_pow]
      norm_num
    have h2 : ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        Complex.norm_ofNat, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]
    norm_num
  have hinner : ⟪v, w⟫_ℂ = ((1 : ℂ) + Complex.I) / 2 := by
    simp [v, w, PiLp.inner_apply, Fin.sum_univ_two]
  have hre : (⟪v, w⟫_ℂ).re = 1 / 2 := by
    rw [hinner]
    norm_num
  have hnorm : ‖⟪v, w⟫_ℂ‖ = Real.sqrt 2 / 2 := by
    rw [hinner, norm_div, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_ofNat]
    norm_num
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; norm_num at hv
  refine ⟨v, w, hv, hw, ?_, ?_, ?_⟩
  · rw [hermitianRealAngle_eq_arccos, hv, hw, mul_one, div_one, hre, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  · rw [hermitianAngle_of_norm_eq_one hv hw, hnorm, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  · rw [hermitianPhaseAngle_eq_arccos hv0, hre, hnorm]
    have hdiv : (1 / 2 : ℝ) / (Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by
      have hpos : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hpos]
      norm_num
    rw [hdiv, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

end InnerProductGeometry
