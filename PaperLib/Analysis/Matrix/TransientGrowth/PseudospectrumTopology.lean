/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic

import PaperLib.Analysis.Matrix.TransientGrowth.NormalPseudospectrum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.ConnectedComponents

/-!
# Algebraic Symmetries, Normal Disk Identity, and Connected Components of Matrix Pseudospectra

For square complex matrices $A \in M_{n \times n}(\mathbb{C})$ equipped with the Euclidean
$\ell^2$ operator norm $\|\cdot\|_{2 \to 2}$, this module establishes the algebraic, geometric,
and topological structure of `Matrix.pseudospectrum` under standard Lean axioms (following
Trefethen--Embree, *Spectra and Pseudospectra*):

- **Algebraic symmetries**: conjugate-transpose reflection
  $\Lambda_\varepsilon(A^*) = \overline{\Lambda_\varepsilon(A)}$, scalar-identity translation
  $\Lambda_\varepsilon(A + h I) = h + \Lambda_\varepsilon(A)$, nonzero scaling homogeneity
  $\Lambda_{|h|\varepsilon}(h A) = h \Lambda_\varepsilon(A)$, and block-diagonal additivity
  $\Lambda_\varepsilon(\mathrm{diag}(A_1, A_2)) = \Lambda_\varepsilon(A_1) \cup
  \Lambda_\varepsilon(A_2)$.
- **Normal matrix disk identity**: $\bigcup_{\mu \in \sigma(A)} B(\mu, \varepsilon) \subseteq
  \Lambda_\varepsilon(A)$ in general, with equality when `[IsStarNormal A]` and $\varepsilon > 0$.
- **Topology, resolvent maximum principle, and connected components**: openness, boundedness, and
  nonemptiness of $\Lambda_\varepsilon(A)$; complex differentiability and boundary maximum
  principle for $z \mapsto (z I - A)^{-1}$ away from $\sigma(A)$; existence of an eigenvalue in
  every connected component of $\Lambda_\varepsilon(A)$; the component-count bound
  $|\pi_0(\Lambda_\varepsilon(A))| \le n$; and $2 \times 2$ diagonal witnesses for splitting vs.
  coalescence.

## Main declarations

- `Matrix.pseudospectrum_conjTranspose`, `Matrix.pseudospectrum_add_smul_one`,
  `Matrix.pseudospectrum_smul`, `Matrix.pseudospectrum_neg`, `Matrix.pseudospectrum_two_smul`,
  `Matrix.pseudospectrum_fromBlocks_zero`.
- `Matrix.biUnion_ball_spectrum_subset_pseudospectrum`, `Matrix.pseudospectrum_diagonal`,
  `Matrix.pseudospectrum_eq_biUnion_ball_of_isStarNormal`.
- `Matrix.isOpen_pseudospectrum`, `Matrix.isBounded_pseudospectrum`,
  `Matrix.nonempty_pseudospectrum`, `Matrix.differentiableAt_inv_smul_one_sub`,
  `Matrix.exists_mem_frontier_isMaxOn_l2_opNorm_inv_smul_one_sub`.
- `Matrix.exists_mem_spectrum_connectedComponentIn_pseudospectrum`,
  `Matrix.ncard_spectrum_le_card`, `Matrix.ncard_connectedComponents_pseudospectrum_le`.
- `Matrix.ncard_connectedComponents_pseudospectrum_diagonal_pair_eq_two`,
  `Matrix.isConnected_pseudospectrum_diagonal_pair`,
  `Matrix.ncard_connectedComponents_pseudospectrum_diagonal_pair_eq_one`,
  `Matrix.pseudospectrum_diagonal_zero_four_splitting`.

## References

* Michele Benzi, Daniele La Pegna, Paolo Maria Mariano, *Spectra and pseudospectra in the
  evaluation of material stability in phase field schemes*, arXiv:2410.20570 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Metric Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Algebraic Symmetries of the Pseudospectrum -/

section Symmetries

private lemma mem_spectrum_conjTranspose_iff (M : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ Mᴴ ↔ star z ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  change IsUnit (algebraMap ℂ (Matrix ι ι ℂ) z - star M) ↔
    IsUnit (algebraMap ℂ (Matrix ι ι ℂ) (star z) - M)
  rw [← isUnit_star]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugate-transpose reflection of the $\varepsilon$-pseudospectrum:
`Aᴴ.pseudospectrum ε = star '' A.pseudospectrum ε`. -/
@[simp]
theorem pseudospectrum_conjTranspose (A : Matrix ι ι ℂ) (ε : ℝ) :
    Aᴴ.pseudospectrum ε = star '' A.pseudospectrum ε := by
  ext z
  simp only [mem_pseudospectrum_iff_exists_add_spectrum, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨E, hE, hz⟩
    have hEq : (A + Eᴴ)ᴴ = Aᴴ + E := by simp
    exact ⟨star z, ⟨Eᴴ, by simpa only [← star_eq_conjTranspose, norm_star] using hE,
      (mem_spectrum_conjTranspose_iff (A + Eᴴ) z).mp (hEq.symm ▸ hz)⟩, star_star z⟩
  · rintro ⟨w, ⟨E, hE, hw⟩, rfl⟩
    refine ⟨Eᴴ, by simpa only [← star_eq_conjTranspose, norm_star] using hE, ?_⟩
    rwa [← conjTranspose_add, mem_spectrum_conjTranspose_iff, star_star]

/-- Scalar-identity translation covariance of the $\varepsilon$-pseudospectrum:
`(A + h • 1).pseudospectrum ε = (h + ·) '' A.pseudospectrum ε`. -/
theorem pseudospectrum_add_smul_one (A : Matrix ι ι ℂ) (h : ℂ) (ε : ℝ) :
    (A + h • 1).pseudospectrum ε = (h + ·) '' A.pseudospectrum ε := by
  ext z
  simp only [mem_pseudospectrum_iff_exists_add_spectrum, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨E, hE, hz⟩
    refine ⟨z - h, ⟨E, hE, ?_⟩, by ring⟩
    have heq : (z - h) • (1 : Matrix ι ι ℂ) - (A + E) = z • 1 - (A + h • 1 + E) := by
      rw [sub_smul]; abel
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
      ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
  · rintro ⟨w, ⟨E, hE, hw⟩, rfl⟩
    refine ⟨E, hE, ?_⟩
    have heq : (h + w) • (1 : Matrix ι ι ℂ) - (A + h • 1 + E) = w • 1 - (A + E) := by
      rw [add_smul]; abel
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
      ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]

private lemma mem_spectrum_smul_iff {h : ℂ} (hh : h ≠ 0) (M : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ (h • M) ↔ h⁻¹ * z ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, not_iff_not]
  have heq : z • (1 : Matrix ι ι ℂ) - h • M =
      algebraMap ℂ (Matrix ι ι ℂ) h * ((h⁻¹ * z) • 1 - M) := by
    rw [← Algebra.smul_def, smul_sub, smul_smul, mul_inv_cancel_left₀ hh z]
  rw [heq]
  exact (hh.isUnit.map (algebraMap ℂ (Matrix ι ι ℂ))).mul_left_iff

/-- Scaling homogeneity of the pseudospectrum under multiplication by a nonzero scalar `h : ℂ`:
`(h • A).pseudospectrum (‖h‖ * ε) = (h * ·) '' A.pseudospectrum ε`. -/
theorem pseudospectrum_smul {h : ℂ} (hh : h ≠ 0) (A : Matrix ι ι ℂ) (ε : ℝ) :
    (h • A).pseudospectrum (‖h‖ * ε) = (h * ·) '' A.pseudospectrum ε := by
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  ext z
  simp only [mem_pseudospectrum_iff_exists_add_spectrum, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, hz⟩
    refine ⟨h⁻¹ * z, ⟨h⁻¹ • F, ?_, ?_⟩, mul_inv_cancel_left₀ hh z⟩
    · rw [norm_smul, norm_inv]
      exact (inv_mul_lt_iff₀ hh_pos).mpr hF
    · have hadd : h • A + F = h • (A + h⁻¹ • F) := by rw [smul_add, smul_inv_smul₀ hh]
      rwa [hadd, mem_spectrum_smul_iff hh] at hz
  · rintro ⟨w, ⟨E, hE, hw⟩, rfl⟩
    refine ⟨h • E, by rw [norm_smul]; exact mul_lt_mul_of_pos_left hE hh_pos, ?_⟩
    rwa [← smul_add, mem_spectrum_smul_iff hh, inv_mul_cancel_left₀ hh]

/-- Negation symmetry of the $\varepsilon$-pseudospectrum:
`(-A).pseudospectrum ε = Neg.neg '' A.pseudospectrum ε`. -/
@[simp]
theorem pseudospectrum_neg (A : Matrix ι ι ℂ) (ε : ℝ) :
    (-A).pseudospectrum ε = Neg.neg '' A.pseudospectrum ε := by
  simpa using pseudospectrum_smul (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0) A ε

/-- Factor-of-two scaling identity for the $\varepsilon$-pseudospectrum:
`((2 : ℂ) • A).pseudospectrum ε = ((2 : ℂ) * ·) '' A.pseudospectrum (ε / 2)`. -/
theorem pseudospectrum_two_smul (A : Matrix ι ι ℂ) (ε : ℝ) :
    ((2 : ℂ) • A).pseudospectrum ε = ((2 : ℂ) * ·) '' A.pseudospectrum (ε / 2) := by
  have h := pseudospectrum_smul (two_ne_zero : (2 : ℂ) ≠ 0) A (ε / 2)
  have hnorm : ‖(2 : ℂ)‖ * (ε / 2) = ε := by rw [Complex.norm_ofNat]; ring
  rwa [hnorm] at h

private def fstEuclidean {κ : Type*} (x : EuclideanSpace ℂ (ι ⊕ κ)) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (x.ofLp ∘ Sum.inl)

private def sndEuclidean {κ : Type*} (x : EuclideanSpace ℂ (ι ⊕ κ)) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (x.ofLp ∘ Sum.inr)

private def inlEuclidean (κ : Type*) (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim u.ofLp 0)

private def inrEuclidean (ι : Type*) {κ : Type*} (v : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim 0 v.ofLp)

omit [DecidableEq ι] in
private lemma norm_sq_sum_euclidean {κ : Type*} [Fintype κ] (x : EuclideanSpace ℂ (ι ⊕ κ)) :
    ‖x‖ ^ 2 = ‖fstEuclidean x‖ ^ 2 + ‖sndEuclidean x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]; rfl

private lemma fstEuclidean_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B₁ : Matrix ι ι ℂ) (B₂ : Matrix κ κ ℂ) (x : EuclideanSpace ℂ (ι ⊕ κ)) :
    fstEuclidean ((Matrix.fromBlocks B₁ 0 0 B₂).toEuclideanLin x) =
      B₁.toEuclideanLin (fstEuclidean x) := by
  apply WithLp.ofLp_injective 2; ext i
  simp [fstEuclidean, toEuclideanLin, toLpLin_apply, Matrix.fromBlocks_mulVec]

private lemma sndEuclidean_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B₁ : Matrix ι ι ℂ) (B₂ : Matrix κ κ ℂ) (x : EuclideanSpace ℂ (ι ⊕ κ)) :
    sndEuclidean ((Matrix.fromBlocks B₁ 0 0 B₂).toEuclideanLin x) =
      B₂.toEuclideanLin (sndEuclidean x) := by
  apply WithLp.ofLp_injective 2; ext k
  simp [sndEuclidean, toEuclideanLin, toLpLin_apply, Matrix.fromBlocks_mulVec]

private lemma exists_norm_one_of_lt_mul {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℂ) (x : EuclideanSpace ℂ α) {ε : ℝ} (h : ‖B.toEuclideanLin x‖ < ε * ‖x‖) :
    ∃ u : EuclideanSpace ℂ α, ‖u‖ = 1 ∧ ‖B.toEuclideanLin u‖ < ε := by
  have hx_pos : 0 < ‖x‖ := by
    by_contra! hle; rw [le_antisymm hle (norm_nonneg _), mul_zero] at h
    exact (norm_nonneg _).not_gt h
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      inv_mul_cancel₀ hx_pos.ne']
  · rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact (inv_mul_lt_iff₀ hx_pos).mpr (mul_comm ε _ ▸ h)

/-- Block-diagonal additivity of the $\varepsilon$-pseudospectrum:
`(Matrix.fromBlocks A₁ 0 0 A₂).pseudospectrum ε = A₁.pseudospectrum ε ∪ A₂.pseudospectrum ε`. -/
@[simp]
theorem pseudospectrum_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A₁ : Matrix ι ι ℂ) (A₂ : Matrix κ κ ℂ) (ε : ℝ) :
    (Matrix.fromBlocks A₁ 0 0 A₂).pseudospectrum ε =
      A₁.pseudospectrum ε ∪ A₂.pseudospectrum ε := by
  ext z
  have hblk : z • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) - Matrix.fromBlocks A₁ 0 0 A₂ =
      Matrix.fromBlocks (z • 1 - A₁) 0 0 (z • 1 - A₂) := by
    ext (i | k) (j | l) <;> simp [Matrix.one_apply]
  simp only [mem_union, mem_pseudospectrum_iff_exists_norm_one]
  constructor
  · rintro ⟨hε, x, hx1, hxlt⟩
    set B₁ := z • (1 : Matrix ι ι ℂ) - A₁
    set B₂ := z • (1 : Matrix κ κ ℂ) - A₂
    rw [hblk] at hxlt
    have hx_sum : ‖fstEuclidean x‖ ^ 2 + ‖sndEuclidean x‖ ^ 2 = 1 := by
      rw [← norm_sq_sum_euclidean, hx1, one_pow]
    have hy_sum : ‖B₁.toEuclideanLin (fstEuclidean x)‖ ^ 2 +
        ‖B₂.toEuclideanLin (sndEuclidean x)‖ ^ 2 < ε ^ 2 := by
      have hsq := pow_lt_pow_left₀ hxlt (norm_nonneg _) (by decide : 2 ≠ 0)
      rwa [norm_sq_sum_euclidean, fstEuclidean_fromBlocks_zero,
        sndEuclidean_fromBlocks_zero] at hsq
    have hsplit : ‖B₁.toEuclideanLin (fstEuclidean x)‖ < ε * ‖fstEuclidean x‖ ∨
        ‖B₂.toEuclideanLin (sndEuclidean x)‖ < ε * ‖sndEuclidean x‖ := by
      by_contra! hge
      nlinarith [pow_le_pow_left₀ (by positivity) hge.1 2,
        pow_le_pow_left₀ (by positivity) hge.2 2]
    rcases hsplit with hlt1 | hlt2
    · exact Or.inl ⟨hε, exists_norm_one_of_lt_mul B₁ (fstEuclidean x) hlt1⟩
    · exact Or.inr ⟨hε, exists_norm_one_of_lt_mul B₂ (sndEuclidean x) hlt2⟩
  · rintro (⟨hε, u, hu1, hult⟩ | ⟨hε, v, hv1, hvlt⟩)
    · have hfst : fstEuclidean (inlEuclidean κ u) = u := WithLp.ofLp_injective 2 rfl
      have hsnd : sndEuclidean (inlEuclidean κ u) = 0 := WithLp.ofLp_injective 2 rfl
      have h1 : ‖inlEuclidean κ u‖ ^ 2 = 1 ^ 2 := by
        rw [norm_sq_sum_euclidean, hfst, hsnd, hu1, norm_zero]; ring
      have hsq : ‖(Matrix.fromBlocks (z • 1 - A₁) 0 0 (z • 1 - A₂)).toEuclideanLin
          (inlEuclidean κ u)‖ ^ 2 = ‖(z • 1 - A₁).toEuclideanLin u‖ ^ 2 := by
        rw [norm_sq_sum_euclidean, fstEuclidean_fromBlocks_zero, sndEuclidean_fromBlocks_zero,
          hfst, hsnd, map_zero, norm_zero]; ring
      refine ⟨hε, inlEuclidean κ u, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1, ?_⟩
      rwa [hblk, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
    · have hfst : fstEuclidean (inrEuclidean ι v) = 0 := WithLp.ofLp_injective 2 rfl
      have hsnd : sndEuclidean (inrEuclidean ι v) = v := WithLp.ofLp_injective 2 rfl
      have h1 : ‖inrEuclidean ι v‖ ^ 2 = 1 ^ 2 := by
        rw [norm_sq_sum_euclidean, hfst, hsnd, hv1, norm_zero]; ring
      have hsq : ‖(Matrix.fromBlocks (z • 1 - A₁) 0 0 (z • 1 - A₂)).toEuclideanLin
          (inrEuclidean ι v)‖ ^ 2 = ‖(z • 1 - A₂).toEuclideanLin v‖ ^ 2 := by
        rw [norm_sq_sum_euclidean, fstEuclidean_fromBlocks_zero, sndEuclidean_fromBlocks_zero,
          hfst, hsnd, map_zero, norm_zero]; ring
      refine ⟨hε, inrEuclidean ι v, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1, ?_⟩
      rwa [hblk, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

end Symmetries

/-! ### Open-Disk Inclusion and Normal Matrix Characterization -/

section NormalDisk

/-- For every complex square matrix `A` and every `ε : ℝ`, the union of open `ε`-balls centered at
the eigenvalues of `A` is contained in `A.pseudospectrum ε`. -/
theorem biUnion_ball_spectrum_subset_pseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    (⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε) ⊆ A.pseudospectrum ε := by
  rw [← spectrum_add_ball_eq_biUnion_ball]
  exact spectrum_add_ball_subset_pseudospectrum A ε

/-- For `0 < ε`, the $\varepsilon$-pseudospectrum of a diagonal complex matrix `diagonal d` is the
union of the open disks `Metric.ball (d i) ε`. -/
theorem pseudospectrum_diagonal (d : ι → ℂ) {ε : ℝ} (hε : 0 < ε) :
    (diagonal d).pseudospectrum ε = ⋃ i : ι, Metric.ball (d i) ε := by
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · rcases mem_pseudospectrum_iff_exists_norm_one.mp hz with ⟨_, x, hx1, hxlt⟩
    by_contra hnot
    simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt] at hnot
    have hdiag : z • (1 : Matrix ι ι ℂ) - diagonal d = diagonal (fun i ↦ z - d i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hsq_act : ‖(z • (1 : Matrix ι ι ℂ) - diagonal d).toEuclideanLin x‖ ^ 2 =
        ∑ i : ι, ‖z - d i‖ ^ 2 * ‖x.ofLp i‖ ^ 2 := by
      rw [hdiag, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [toEuclideanLin, toLpLin_apply, mulVec_diagonal, mul_pow]
    have hsq_lt := hsq_act ▸ pow_lt_pow_left₀ hxlt (norm_nonneg _) (by decide : 2 ≠ 0)
    have hx_sq : ∑ i : ι, ‖x.ofLp i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx1, one_pow]
    have hle : ∑ i : ι, ε ^ 2 * ‖x.ofLp i‖ ^ 2 ≤ ∑ i : ι, ‖z - d i‖ ^ 2 * ‖x.ofLp i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le (hnot i) 2) (sq_nonneg _)
    rw [← Finset.mul_sum, hx_sq, mul_one] at hle
    exact hsq_lt.not_ge hle
  · rcases mem_iUnion.mp hz with ⟨i, hi⟩
    exact biUnion_ball_spectrum_subset_pseudospectrum (diagonal d) ε <|
      mem_iUnion₂.mpr ⟨d i, by rw [spectrum_diagonal]; exact mem_range_self i, hi⟩

/-- For a normal complex matrix `A` (`[IsStarNormal A]`) and `0 < ε`, the open
$\varepsilon$-pseudospectrum equals the union of open `ε`-disks centered at `spectrum ℂ A`. -/
theorem pseudospectrum_eq_biUnion_ball_of_isStarNormal (A : Matrix ι ι ℂ) [IsStarNormal A]
    {ε : ℝ} (hε : 0 < ε) :
    A.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε := by
  let _ := hε
  rw [pseudospectrum_eq_spectrum_add_ball_of_isStarNormal, spectrum_add_ball_eq_biUnion_ball]

end NormalDisk

/-! ### Topological Properties, Resolvent Maximum Principle, and Connected Components -/

section TopologyAndComponents

/-- The $\varepsilon$-pseudospectrum `A.pseudospectrum ε` is an open subset of `ℂ` for every
`ε : ℝ`. -/
theorem isOpen_pseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    IsOpen (A.pseudospectrum ε) := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [pseudospectrum_of_nonpos A hε]; exact isOpen_empty
  · have heq : A.pseudospectrum ε =
        ⋃ (x : EuclideanSpace ℂ ι) (_ : ‖x‖ = 1),
          {z : ℂ | ‖z • x - A.toEuclideanLin x‖ < ε} := by
      ext z
      simp only [mem_pseudospectrum_iff_exists_norm_one, hε, true_and, mem_iUnion,
        Set.mem_ofPred_eq, exists_prop]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin,
        toLpLin_one, LinearMap.id_apply]
    rw [heq]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦
      isOpen_lt ((continuous_id.smul continuous_const).sub continuous_const).norm continuous_const

/-- The $\varepsilon$-pseudospectrum `A.pseudospectrum ε` is bounded in `ℂ` for every `ε : ℝ`. -/
theorem isBounded_pseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    IsBounded (A.pseudospectrum ε) :=
  (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ‖A‖ + ε)).subset fun _ hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_of_mem_pseudospectrum hz

/-- On a nonempty index type, `A.pseudospectrum ε` is nonempty whenever `0 < ε`. -/
theorem nonempty_pseudospectrum [Nonempty ι] (A : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    (A.pseudospectrum ε).Nonempty :=
  (by simpa [toComplex_complex] using nonempty_spectrum_toComplex A :
    (spectrum ℂ A).Nonempty).mono (spectrum_subset_pseudospectrum A hε)

/-- Away from `spectrum ℂ A`, the matrix resolvent `w ↦ (w • 1 - A)⁻¹` is complex-differentiable
in `Matrix ι ι ℂ`. -/
theorem differentiableAt_inv_smul_one_sub (A : Matrix ι ι ℂ) {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹) z := by
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
  have hinv : DifferentiableAt ℂ (fun w : ℂ ↦ Ring.inverse (w • (1 : Matrix ι ι ℂ) - A)) z :=
    ((differentiableAt_id.smul_const (1 : Matrix ι ι ℂ)).sub_const A).inverse hunit
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hinv

/-- **Boundary maximum principle for the Euclidean resolvent norm**: on any nonempty bounded set
`U ⊆ ℂ` whose closure is disjoint from `spectrum ℂ A`, the resolvent norm
`z ↦ ‖(z • 1 - A)⁻¹‖` on `closure U` attains its maximum on `frontier U`. -/
theorem exists_mem_frontier_isMaxOn_l2_opNorm_inv_smul_one_sub (A : Matrix ι ι ℂ) {U : Set ℂ}
    (hb : IsBounded U) (hne : U.Nonempty) (hdisj : Disjoint (closure U) (spectrum ℂ A)) :
    ∃ w ∈ frontier U,
      IsMaxOn (fun z : ℂ ↦ ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) (closure U) w := by
  have hd_cl : DifferentiableOn ℂ (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - A)⁻¹) (closure U) :=
    fun _ hz ↦ (differentiableAt_inv_smul_one_sub A
      (hdisj.notMem_of_mem_left hz)).differentiableWithinAt
  exact Complex.exists_mem_frontier_isMaxOn_norm hb hne hd_cl.diffContOnCl

/-- **Connected-component eigenvalue theorem for matrix pseudospectra**: every connected component
of `A.pseudospectrum ε` contains at least one eigenvalue `μ ∈ spectrum ℂ A`. -/
theorem exists_mem_spectrum_connectedComponentIn_pseudospectrum (A : Matrix ι ι ℂ) {ε : ℝ}
    {z : ℂ} (hz : z ∈ A.pseudospectrum ε) :
    ∃ μ ∈ spectrum ℂ A, μ ∈ connectedComponentIn (A.pseudospectrum ε) z := by
  set Ω : Set ℂ := A.pseudospectrum ε
  set U : Set ℂ := connectedComponentIn Ω z
  have hε : 0 < ε := (mem_pseudospectrum_iff.mp hz).1
  have hΩ_open : IsOpen Ω := isOpen_pseudospectrum A ε
  have hU_open : IsOpen U := hΩ_open.connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hU_bdd : IsBounded U :=
    (isBounded_pseudospectrum A ε).subset (connectedComponentIn_subset Ω z)
  have hfr : frontier U ⊆ Ωᶜ := TauCeti.frontier_connectedComponentIn_subset_compl hΩ_open z
  by_contra! hno
  have hdisj : Disjoint (closure U) (spectrum ℂ A) := by
    rw [Set.disjoint_left]
    intro μ hμ_cl hμ_spec
    have hμΩ : μ ∈ Ω := spectrum_subset_pseudospectrum A hε hμ_spec
    rw [closure_eq_interior_union_frontier, hU_open.interior_eq] at hμ_cl
    exact hμ_cl.elim (hno μ hμ_spec) fun hμ_fr ↦ hfr hμ_fr hμΩ
  have hz_res : ε⁻¹ < ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
    (mem_pseudospectrum_iff.mp hz).2.resolve_left
      (hdisj.notMem_of_mem_left (subset_closure hzU))
  obtain ⟨w, hw_fr, hw_max⟩ :=
    exists_mem_frontier_isMaxOn_l2_opNorm_inv_smul_one_sub A hU_bdd ⟨z, hzU⟩ hdisj
  exact hfr hw_fr <| mem_pseudospectrum_iff.mpr
    ⟨hε, Or.inr (hz_res.trans_le (hw_max (subset_closure hzU)))⟩

/-- The number of distinct eigenvalues of `A : Matrix ι ι ℂ` is at most `Fintype.card ι`. -/
theorem ncard_spectrum_le_card (A : Matrix ι ι ℂ) :
    (spectrum ℂ A).ncard ≤ Fintype.card ι := by
  let S : Finset ℂ := A.charpoly.roots.toFinset
  have hspec_eq : spectrum ℂ A = (S : Set ℂ) := by
    ext z
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic A).ne_zero,
      Polynomial.IsRoot.def, mem_spectrum_iff_charpoly_eval_eq_zero]
  rw [hspec_eq, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans <|
    (Polynomial.card_roots' _).trans_eq (Matrix.charpoly_natDegree_eq_dim A)

/-- **Connected-component count bound**: `A.pseudospectrum ε` has at most `Fintype.card ι`
connected components. -/
theorem ncard_connectedComponents_pseudospectrum_le (A : Matrix ι ι ℂ) (ε : ℝ) :
    (connectedComponentIn (A.pseudospectrum ε) '' A.pseudospectrum ε).ncard ≤ Fintype.card ι := by
  classical
  set Ω : Set ℂ := A.pseudospectrum ε
  set 𝒞 : Set (Set ℂ) := connectedComponentIn Ω '' Ω
  let φ : Set ℂ → ℂ := fun C ↦
    if h : ∃ μ ∈ spectrum ℂ A, μ ∈ C then Classical.choose h else 0
  have hmem : ∀ C ∈ 𝒞, φ C ∈ spectrum ℂ A ∧ φ C ∈ C := by
    rintro _ ⟨z, hz, rfl⟩
    have hex : ∃ μ ∈ spectrum ℂ A, μ ∈ connectedComponentIn Ω z :=
      exists_mem_spectrum_connectedComponentIn_pseudospectrum A hz
    simp only [φ, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hinj : Set.InjOn φ 𝒞 := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    exact (connectedComponentIn_eq (hmem _ ⟨z₁, hz₁, rfl⟩).2).trans
      (connectedComponentIn_eq (heq ▸ (hmem _ ⟨z₂, hz₂, rfl⟩).2)).symm
  exact (Set.ncard_le_ncard_of_injOn φ (fun C hC ↦ (hmem C hC).1) hinj
    (Matrix.finite_spectrum A)).trans (ncard_spectrum_le_card A)

end TopologyAndComponents

/-! ### Component Splitting vs. Coalescence for $2 \times 2$ Diagonal Matrices -/

section PairDichotomy

private lemma pseudospectrum_diagonal_fin_two_eq (μ₁ μ₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (diagonal ![μ₁, μ₂]).pseudospectrum ε = Metric.ball μ₁ ε ∪ Metric.ball μ₂ ε := by
  rw [pseudospectrum_diagonal ![μ₁, μ₂] hε]; ext z; simp [Fin.exists_fin_two]

private lemma connectedComponentIn_ball_union_left {μ₁ μ₂ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hdisj : Disjoint (Metric.ball μ₁ ε) (Metric.ball μ₂ ε)) :
    connectedComponentIn (Metric.ball μ₁ ε ∪ Metric.ball μ₂ ε) μ₁ = Metric.ball μ₁ ε :=
  Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      Metric.isOpen_ball Metric.isOpen_ball hdisj (connectedComponentIn_subset _ _)
      ⟨μ₁, mem_connectedComponentIn (Or.inl (Metric.mem_ball_self hε)), Metric.mem_ball_self hε⟩)
    ((convex_ball μ₁ ε).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hε) subset_union_left)

/-- For a $2 \times 2$ diagonal matrix `diagonal ![μ₁, μ₂]` with `0 < ε` and `2 * ε ≤ dist μ₁ μ₂`,
the open $\varepsilon$-pseudospectrum splits into `2` disjoint connected components
(`Metric.ball μ₁ ε` and `Metric.ball μ₂ ε`), attaining `Fintype.card (Fin 2) = 2`. -/
theorem ncard_connectedComponents_pseudospectrum_diagonal_pair_eq_two {μ₁ μ₂ : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hdist : 2 * ε ≤ dist μ₁ μ₂) :
    (connectedComponentIn ((diagonal ![μ₁, μ₂]).pseudospectrum ε) ''
      (diagonal ![μ₁, μ₂]).pseudospectrum ε).ncard = 2 := by
  set Ω : Set ℂ := (diagonal ![μ₁, μ₂]).pseudospectrum ε
  have hΩ : Ω = Metric.ball μ₁ ε ∪ Metric.ball μ₂ ε :=
    pseudospectrum_diagonal_fin_two_eq μ₁ μ₂ hε
  have hdisj : Disjoint (Metric.ball μ₁ ε) (Metric.ball μ₂ ε) :=
    Metric.ball_disjoint_ball (by linarith)
  have hcomp₁ : connectedComponentIn Ω μ₁ = Metric.ball μ₁ ε :=
    hΩ ▸ connectedComponentIn_ball_union_left hε hdisj
  have hcomp₂ : connectedComponentIn Ω μ₂ = Metric.ball μ₂ ε := by
    rw [hΩ, union_comm]; exact connectedComponentIn_ball_union_left hε hdisj.symm
  have himg : connectedComponentIn Ω '' Ω = {Metric.ball μ₁ ε, Metric.ball μ₂ ε} := by
    ext C
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨z, hz, hC⟩ ↦ ?_, fun hC ↦ ?_⟩
    · rcases hΩ ▸ hz with hz₁ | hz₂
      · exact Or.inl <| hC ▸ (connectedComponentIn_eq (hcomp₁ ▸ hz₁)).symm.trans hcomp₁
      · exact Or.inr <| hC ▸ (connectedComponentIn_eq (hcomp₂ ▸ hz₂)).symm.trans hcomp₂
    · rcases hC with rfl | rfl
      · exact ⟨μ₁, hΩ ▸ Or.inl (Metric.mem_ball_self hε), hcomp₁⟩
      · exact ⟨μ₂, hΩ ▸ Or.inr (Metric.mem_ball_self hε), hcomp₂⟩
  have hne : Metric.ball μ₁ ε ≠ Metric.ball μ₂ ε := fun heq ↦
    hdisj.notMem_of_mem_left (Metric.mem_ball_self hε) (heq ▸ Metric.mem_ball_self hε)
  rw [himg, Set.ncard_pair hne]

/-- For `diagonal ![μ₁, μ₂]` with `dist μ₁ μ₂ < 2 * ε`, the two open eigenvalue disks overlap at
`(μ₁ + μ₂) / 2` and `(diagonal ![μ₁, μ₂]).pseudospectrum ε` is connected. -/
theorem isConnected_pseudospectrum_diagonal_pair {μ₁ μ₂ : ℂ} {ε : ℝ}
    (hdist : dist μ₁ μ₂ < 2 * ε) :
    IsConnected ((diagonal ![μ₁, μ₂]).pseudospectrum ε) := by
  have hε : 0 < ε := by linarith [dist_nonneg (x := μ₁) (y := μ₂)]
  rw [pseudospectrum_diagonal_fin_two_eq μ₁ μ₂ hε]
  let m : ℂ := (2 : ℂ)⁻¹ * (μ₁ + μ₂)
  have hm₁ : m ∈ Metric.ball μ₁ ε := by
    rw [Metric.mem_ball, dist_eq_norm, show m - μ₁ = (2 : ℂ)⁻¹ * (μ₂ - μ₁) by simp [m]; ring,
      norm_mul, norm_inv, Complex.norm_ofNat]
    have hd : ‖μ₂ - μ₁‖ < 2 * ε := by rw [← dist_eq_norm, dist_comm]; exact hdist
    linarith
  have hm₂ : m ∈ Metric.ball μ₂ ε := by
    rw [Metric.mem_ball, dist_eq_norm, show m - μ₂ = (2 : ℂ)⁻¹ * (μ₁ - μ₂) by simp [m]; ring,
      norm_mul, norm_inv, Complex.norm_ofNat]
    have hd : ‖μ₁ - μ₂‖ < 2 * ε := by rwa [← dist_eq_norm]
    linarith
  exact ⟨⟨m, Or.inl hm₁⟩, IsPreconnected.union m hm₁ hm₂
    (convex_ball μ₁ ε).isPreconnected (convex_ball μ₂ ε).isPreconnected⟩

/-- When `dist μ₁ μ₂ < 2 * ε`, `(diagonal ![μ₁, μ₂]).pseudospectrum ε` has `1` connected
component. -/
theorem ncard_connectedComponents_pseudospectrum_diagonal_pair_eq_one {μ₁ μ₂ : ℂ} {ε : ℝ}
    (hdist : dist μ₁ μ₂ < 2 * ε) :
    (connectedComponentIn ((diagonal ![μ₁, μ₂]).pseudospectrum ε) ''
      (diagonal ![μ₁, μ₂]).pseudospectrum ε).ncard = 1 := by
  set Ω : Set ℂ := (diagonal ![μ₁, μ₂]).pseudospectrum ε
  have hconn : IsConnected Ω := isConnected_pseudospectrum_diagonal_pair hdist
  have himg : connectedComponentIn Ω '' Ω = {Ω} := by
    ext C; simp only [mem_image, mem_singleton_iff]
    refine ⟨fun ⟨z, hz, hC⟩ ↦ hC ▸ hconn.isPreconnected.connectedComponentIn hz, fun hC ↦ ?_⟩
    obtain ⟨z, hz⟩ := hconn.nonempty
    exact ⟨z, hz, hC ▸ hconn.isPreconnected.connectedComponentIn hz⟩
  rw [himg, Set.ncard_singleton]

/-- Concrete $2 \times 2$ witness `diagonal ![0, 4]`: at `ε = 1` the pseudospectrum has `2`
connected components (attaining `Fintype.card (Fin 2)`), whereas at `ε = 3` the two disks coalesce
into `1` connected component. -/
theorem pseudospectrum_diagonal_zero_four_splitting :
    (connectedComponentIn ((diagonal ![(0 : ℂ), 4]).pseudospectrum 1) ''
      (diagonal ![(0 : ℂ), 4]).pseudospectrum 1).ncard = 2 ∧
    IsConnected ((diagonal ![(0 : ℂ), 4]).pseudospectrum 3) ∧
    (connectedComponentIn ((diagonal ![(0 : ℂ), 4]).pseudospectrum 3) ''
      (diagonal ![(0 : ℂ), 4]).pseudospectrum 3).ncard = 1 := by
  have hdist04 : dist (0 : ℂ) 4 = 4 := by rw [dist_zero_left]; norm_num
  exact ⟨ncard_connectedComponents_pseudospectrum_diagonal_pair_eq_two zero_lt_one
      (by linarith [hdist04]),
    isConnected_pseudospectrum_diagonal_pair (by linarith [hdist04]),
    ncard_connectedComponents_pseudospectrum_diagonal_pair_eq_one (by linarith [hdist04])⟩

end PairDichotomy

end Matrix
